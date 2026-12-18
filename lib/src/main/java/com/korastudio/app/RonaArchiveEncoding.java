package com.korastudio.app;

import android.content.Context;
import android.net.Uri;
import android.os.Build;
import android.os.ParcelFileDescriptor;
import android.os.StatFs;

import org.json.JSONArray;
import org.json.JSONObject;

import java.io.BufferedInputStream;
import java.io.ByteArrayInputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.PushbackInputStream;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.channels.FileChannel;
import java.nio.charset.Charset;
import java.nio.charset.CharsetDecoder;
import java.nio.charset.CodingErrorAction;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Enumeration;
import java.util.List;
import java.util.Locale;
import java.util.zip.CRC32;
import java.util.zip.Inflater;
import java.util.zip.InflaterInputStream;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;
import java.util.zip.ZipInputStream;

/**
 * Pure archive extraction (ZIP/ZIP64 multi-charset) and CP949/Shift_JIS/GBK Mojibake filename recovery utilities.
 */
public final class RonaArchiveEncoding {
    public static final long MAX_MEDIA_VAULT_ARCHIVE_BYTES = 0L; // unlimited for media vault

    public interface UriMetaResolver {
        File resolveDirectFile(Context ctx, Uri uri);
        long queryDisplaySize(Context ctx, Uri uri);
    }

    private RonaArchiveEncoding() {}

    public static void ensureNoMediaFile(File dir, boolean recursive) {
        if (dir == null) return;
        if (!dir.exists()) {
            //noinspection ResultOfMethodCallIgnored
            dir.mkdirs();
        }
        if (!dir.isDirectory()) return;
        File nomedia = new File(dir, ".nomedia");
        try {
            if (!nomedia.exists()) {
                //noinspection ResultOfMethodCallIgnored
                nomedia.createNewFile();
            }
        } catch (Throwable ignored) {}
        if (recursive) {
            File[] children = dir.listFiles();
            if (children != null) {
                for (File c : children) {
                    if (c.isDirectory() && !c.getName().startsWith(".")) {
                        ensureNoMediaFile(c, true);
                    }
                }
            }
        }
    }

    public static void deleteDirContents(File dir) {
        if (dir == null || !dir.isDirectory()) return;
        File[] children = dir.listFiles();
        if (children == null) return;
        for (File child : children) {
            if (child.isDirectory()) {
                deleteDirContents(child);
            }
            //noinspection ResultOfMethodCallIgnored
            child.delete();
        }
    }

    public static void unzipSafely(File zipFile, File destDir) throws IOException {
        File canonicalDest = destDir.getCanonicalFile();
        String destPrefix = canonicalDest.getPath() + File.separator;
        final int MAX_OTA_ZIP_ENTRIES = 20_000;
        final long MAX_OTA_ZIP_BYTES = 512L * 1024L * 1024L;
        int entryCount = 0;
        long totalWritten = 0L;
        byte[] buf = new byte[16384];
        try (ZipInputStream zis = new ZipInputStream(new BufferedInputStream(new FileInputStream(zipFile)))) {
            ZipEntry entry;
            while ((entry = zis.getNextEntry()) != null) {
                if (++entryCount > MAX_OTA_ZIP_ENTRIES) {
                    throw new IOException("ZIP 엔트리 수가 허용 상한을 초과했습니다.");
                }
                String name = entry.getName();
                if (name == null || name.isEmpty()) continue;
                File outFile = new File(canonicalDest, name).getCanonicalFile();
                if (!outFile.getPath().startsWith(destPrefix) && !outFile.equals(canonicalDest)) {
                    throw new IOException("잘못된 ZIP 경로가 감지되었습니다: " + name);
                }
                if (entry.isDirectory()) {
                    outFile.mkdirs();
                } else {
                    File parent = outFile.getParentFile();
                    if (parent != null && !parent.exists()) {
                        parent.mkdirs();
                    }
                    try (FileOutputStream fos = new FileOutputStream(outFile)) {
                        int len;
                        while ((len = zis.read(buf)) > 0) {
                            totalWritten += len;
                            if (totalWritten > MAX_OTA_ZIP_BYTES) {
                                throw new IOException("ZIP 압축 해제 용량이 허용 상한(512MB)을 초과했습니다.");
                            }
                            fos.write(buf, 0, len);
                        }
                    }
                }
                zis.closeEntry();
            }
        }
    }


    public static void extractZipFile(File zipFile, File destDir) throws IOException {
        if (zipFile != null && zipFile.length() > MAX_RPG_GAME_ARCHIVE_BYTES) {
            double sizeGb = zipFile.length() / (1024.0 * 1024.0 * 1024.0);
            throw new IOException(String.format(Locale.US, "게임 압축 파일 용량(%.2f GB)이 최대 허용 용량(5 GB)을 초과합니다.", sizeGb));
        }
        Charset[] defaultCharsets = buildZipCandidateCharsets("auto");
        boolean preferChannel64 = zipFile != null && zipFile.length() >= 1800L * 1024L * 1024L;
        if (preferChannel64) {
            try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(zipFile, "r")) {
                extractZipUsingChannel64(raf.getChannel(), destDir, defaultCharsets);
                return;
            } catch (IOException channelErr) {
                if (isFatalArchiveExtractionError(channelErr)) throw channelErr;
            }
        }
        try {
            extractZipUsingZipFile(zipFile, destDir, defaultCharsets);
            return;
        } catch (Throwable zipFileErr) {
            if (zipFileErr instanceof IOException && isFatalArchiveExtractionError((IOException) zipFileErr)) {
                throw (IOException) zipFileErr;
            }
            if (!preferChannel64) {
                try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(zipFile, "r")) {
                    extractZipUsingChannel64(raf.getChannel(), destDir, defaultCharsets);
                    return;
                } catch (IOException channelErr) {
                    if (isFatalArchiveExtractionError(channelErr)) throw channelErr;
                }
            }
        }
        deleteDirContents(destDir);
        destDir.mkdirs();
        File canonicalDest = destDir.getCanonicalFile();
        String destPrefix = canonicalDest.getPath() + File.separator;
        byte[] buf = new byte[65536];
        final int MAX_GAME_ZIP_ENTRIES = 100_000;
        int extractedEntries = 0;
        final long maxExtractedBytes = MAX_RPG_GAME_EXTRACTED_BYTES;
        long totalExtractedBytes = 0L;
        try (ZipInputStream zis = new ZipInputStream(new BufferedInputStream(new FileInputStream(zipFile), 65536))) {
            ZipEntry entry;
            while ((entry = zis.getNextEntry()) != null) {
                if (++extractedEntries > MAX_GAME_ZIP_ENTRIES) {
                    throw new IOException("ZIP 엔트리 수가 허용 상한을 초과했습니다.");
                }
                String rawName = entry.getName();
                if (rawName == null || rawName.isEmpty()) continue;
                String normName = rawName.replace('\\', '/');
                while (normName.startsWith("/")) normName = normName.substring(1);
                if (normName.isEmpty() || normName.contains("../")) {
                    zis.closeEntry();
                    continue;
                }
                File outFile = new File(canonicalDest, normName).getCanonicalFile();
                if (!outFile.getPath().startsWith(destPrefix) && !outFile.equals(canonicalDest)) {
                    throw new IOException("잘못된 압축 경로가 감지되었습니다: " + normName);
                }
                if (entry.isDirectory() || normName.endsWith("/")) {
                    outFile.mkdirs();
                } else {
                    File parent = outFile.getParentFile();
                    if (parent != null && !parent.exists()) parent.mkdirs();
                    try (FileOutputStream fos = new FileOutputStream(outFile)) {
                        int len;
                        while ((len = zis.read(buf)) > 0) {
                            totalExtractedBytes += len;
                            if (maxExtractedBytes > 0L && totalExtractedBytes > maxExtractedBytes) {
                                throw new IOException("ZIP 압축 해제 용량이 허용 상한(16GB)을 초과했습니다.");
                            }
                            fos.write(buf, 0, len);
                        }
                    }
                }
                zis.closeEntry();
            }
        }
    }

    public static int readUint32Le(byte[] b, int off) {
        return (b[off] & 0xFF)
            | ((b[off + 1] & 0xFF) << 8)
            | ((b[off + 2] & 0xFF) << 16)
            | ((b[off + 3] & 0xFF) << 24);
    }


    public static Charset[] buildZipCandidateCharsets(String preferredCharset) {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
            List<Charset> list = new ArrayList<>();
            if (preferredCharset != null && !preferredCharset.isEmpty() && !"auto".equalsIgnoreCase(preferredCharset)) {
                try { list.add(Charset.forName(preferredCharset)); } catch (Exception ignored) {}
            }
            if (!list.contains(StandardCharsets.UTF_8)) list.add(StandardCharsets.UTF_8);
            for (String csName : new String[] { "x-windows-949", "MS932", "GBK", "Big5", "EUC-KR", "ISO-8859-1" }) {
                try {
                    Charset c = Charset.forName(csName);
                    if (!list.contains(c)) list.add(c);
                } catch (Exception ignored) {}
            }
            return list.toArray(new Charset[0]);
        }
        return new Charset[] { StandardCharsets.UTF_8 };
    }

    public static final long MAX_RPG_GAME_ARCHIVE_BYTES = 5L * 1024L * 1024L * 1024L; // 5 GB (games only)
    public static final long MAX_RPG_GAME_EXTRACTED_BYTES = 16L * 1024L * 1024L * 1024L; // 16 GB (games only)

    private static int readUint16Le(byte[] b, int off) {
        return (b[off] & 0xFF) | ((b[off + 1] & 0xFF) << 8);
    }

    private static long readUint32LeLong(byte[] b, int off) {
        return readUint32Le(b, off) & 0xFFFFFFFFL;
    }

    private static long readInt64Le(byte[] b, int off) {
        long lo = readUint32Le(b, off) & 0xFFFFFFFFL;
        long hi = readUint32Le(b, off + 4) & 0xFFFFFFFFL;
        return (hi << 32) | lo;
    }

    private static int readChannelAt(java.nio.channels.FileChannel ch, long pos, byte[] dst, int off, int len) throws IOException {
        ByteBuffer bb = ByteBuffer.wrap(dst, off, len);
        int total = 0;
        while (total < len) {
            int n = ch.read(bb, pos + total);
            if (n <= 0) break;
            total += n;
        }
        return total;
    }

    private static String parseUnicodePathExtra(byte[] buf, int extraStart, int extraLen, byte[] rawName) {
        if (buf == null || rawName == null || extraLen < 9) return null;
        int ex = extraStart;
        int exEnd = Math.min(buf.length, extraStart + extraLen);
        while (ex + 4 <= exEnd) {
            int headerId = readUint16Le(buf, ex);
            int dataLen = readUint16Le(buf, ex + 2);
            int dataPos = ex + 4;
            if (dataPos + dataLen > exEnd) break;
            if (headerId == 0x7075 && dataLen > 5 && (buf[dataPos] & 0xFF) == 1) {
                long expectedCrc = readUint32LeLong(buf, dataPos + 1);
                CRC32 crc = new CRC32();
                crc.update(rawName);
                if (crc.getValue() == expectedCrc) {
                    return new String(buf, dataPos + 5, dataLen - 5, StandardCharsets.UTF_8);
                }
            }
            ex = dataPos + dataLen;
        }
        return null;
    }

    private static boolean canDecodeStrictly(byte[] bytes, Charset cs) {
        try {
            CharsetDecoder dec = cs.newDecoder()
                .onMalformedInput(CodingErrorAction.REPORT)
                .onUnmappableCharacter(CodingErrorAction.REPORT);
            dec.decode(ByteBuffer.wrap(bytes));
            return true;
        } catch (Throwable ignored) {
            return false;
        }
    }

    private static String decodeZipEntryName(
        byte[] rawName,
        boolean utf8Flag,
        String unicodePath,
        Charset chosenCharset,
        Charset[] candidateCharsets
    ) {
        if (unicodePath != null && !unicodePath.isEmpty()) return unicodePath;
        if (rawName == null || rawName.length == 0) return "";
        if (utf8Flag && canDecodeStrictly(rawName, StandardCharsets.UTF_8)) {
            return new String(rawName, StandardCharsets.UTF_8);
        }
        if (chosenCharset != null && canDecodeStrictly(rawName, chosenCharset)) {
            return new String(rawName, chosenCharset);
        }
        if (candidateCharsets != null) {
            for (Charset cs : candidateCharsets) {
                if (cs != null && canDecodeStrictly(rawName, cs)) {
                    return new String(rawName, cs);
                }
            }
        }
        return new String(rawName, chosenCharset != null ? chosenCharset : StandardCharsets.ISO_8859_1);
    }

    private static String sanitizeZipEntryPath(String rawName) {
        if (rawName == null || rawName.isEmpty()) return "";
        StringBuilder cleaned = new StringBuilder(rawName.length());
        for (int i = 0; i < rawName.length(); i++) {
            char ch = rawName.charAt(i);
            if (ch == '\0' || ch < 0x20) continue;
            cleaned.append(ch == '\\' ? '/' : ch);
        }
        String norm = cleaned.toString();
        boolean trailingSlash = norm.endsWith("/");
        String[] parts = norm.split("/");
        List<String> safeParts = new ArrayList<>();
        for (String p : parts) {
            if (p.isEmpty() || ".".equals(p)) continue;
            if ("..".equals(p)) return "";
            safeParts.add(p);
        }
        if (safeParts.isEmpty()) return "";
        StringBuilder out = new StringBuilder();
        for (int i = 0; i < safeParts.size(); i++) {
            if (i > 0) out.append('/');
            out.append(safeParts.get(i));
        }
        if (trailingSlash) out.append('/');
        return out.toString();
    }

    private static final class Zip64CdEntry {
        final byte[] rawName;
        final String unicodePath;
        final boolean utf8Flag;
        final int method;
        final long compSize;
        final long uncompSize;
        final long localHeaderOffset;

        Zip64CdEntry(byte[] rawName, String unicodePath, boolean utf8Flag, int method, long compSize, long uncompSize, long localHeaderOffset) {
            this.rawName = rawName;
            this.unicodePath = unicodePath;
            this.utf8Flag = utf8Flag;
            this.method = method;
            this.compSize = compSize;
            this.uncompSize = uncompSize;
            this.localHeaderOffset = localHeaderOffset;
        }
    }

    private static boolean isFatalArchiveExtractionError(IOException err) {
        if (err == null) return false;
        String msg = err.getMessage();
        if (msg == null) return false;
        String lower = msg.toLowerCase(Locale.ROOT);
        return lower.contains("enospc")
            || lower.contains("no space")
            || msg.contains("저장 공간이 부족")
            || msg.contains("최대 허용 용량")
            || msg.contains("허용 상한")
            || msg.contains("잘못된 압축 경로")
            || msg.contains("7z 압축")
            || msg.contains("RAR 압축")
            || msg.contains("암호화된 ZIP")
            || msg.contains("지원하지 않는 ZIP 압축 방식");
    }

    private static void checkMagicBytesForUnsupportedArchive(byte[] head, int len) throws IOException {
        if (head == null || len < 4) return;
        if (len >= 6
                && (head[0] & 0xFF) == 0x37 && (head[1] & 0xFF) == 0x7A
                && (head[2] & 0xFF) == 0xBC && (head[3] & 0xFF) == 0xAF
                && (head[4] & 0xFF) == 0x27 && (head[5] & 0xFF) == 0x1C) {
            throw new IOException("7z 압축 파일은 직접 해제를 지원하지 않습니다. 압축을 풀어 [폴더 추가]로 등록하거나 .zip으로 다시 압축해 주세요.");
        }
        if ((head[0] & 0xFF) == 0x52 && (head[1] & 0xFF) == 0x61
                && (head[2] & 0xFF) == 0x72 && (head[3] & 0xFF) == 0x21) {
            throw new IOException("RAR 압축 파일은 직접 해제를 지원하지 않습니다. 압축을 풀어 [폴더 추가]로 등록하거나 .zip으로 다시 압축해 주세요.");
        }
    }

    private static void checkDiskSpaceForExtraction(File destDir, long requiredBytes) throws IOException {
        if (destDir == null || requiredBytes <= 0L) return;
        try {
            File probe = destDir;
            while (probe != null && !probe.exists()) {
                probe = probe.getParentFile();
            }
            if (probe == null) return;
            StatFs stat = new StatFs(probe.getAbsolutePath());
            long availBytes = stat.getAvailableBytes();
            long marginBytes = 128L * 1024L * 1024L;
            long requiredWithMargin = requiredBytes > (Long.MAX_VALUE - marginBytes)
                ? Long.MAX_VALUE
                : (requiredBytes + marginBytes);
            if (availBytes > 0L && availBytes < requiredWithMargin) {
                double availGb = availBytes / (1024.0 * 1024.0 * 1024.0);
                double needGb = requiredWithMargin / (1024.0 * 1024.0 * 1024.0);
                throw new IOException(String.format(
                    Locale.US,
                    "기기 저장 공간이 부족합니다 (여유 %.2f GB / 압축 해제 필요 약 %.2f GB). 여유 공간을 확보하거나 압축을 풀어 [폴더 추가]로 바로 실행해 주세요.",
                    availGb,
                    needGb
                ));
            }
        } catch (IOException io) {
            throw io;
        } catch (Throwable ignored) {
            // Skip pre-check if StatFs is unavailable
        }
    }

    /**
     * Pure 64-bit FileChannel ZIP / ZIP64 random-access extractor (supports up to 5 GB directly from File or SAF FD).
     */
    private static void extractZipUsingChannel64(java.nio.channels.FileChannel ch, File destDir, Charset[] charsets) throws IOException {
        extractZipUsingChannel64(ch, destDir, charsets, MAX_RPG_GAME_ARCHIVE_BYTES, MAX_RPG_GAME_EXTRACTED_BYTES, "게임");
    }

    /** maxArchiveBytes / maxExtractedBytes <= 0 means unlimited (media vault). */
    private static void extractZipUsingChannel64(
        java.nio.channels.FileChannel ch,
        File destDir,
        Charset[] charsets,
        long maxArchiveBytes,
        long maxExtractedBytes,
        String archiveLabel
    ) throws IOException {
        long fileSize = ch.size();
        if (fileSize < 22L) {
            throw new IOException("유효한 ZIP 파일이 아닙니다 (크기 부족).");
        }
        if (maxArchiveBytes > 0L && fileSize > maxArchiveBytes) {
            double sizeGb = fileSize / (1024.0 * 1024.0 * 1024.0);
            double limitGb = maxArchiveBytes / (1024.0 * 1024.0 * 1024.0);
            String label = (archiveLabel != null && !archiveLabel.isEmpty()) ? archiveLabel : "압축";
            throw new IOException(String.format(Locale.US, "%s 압축 파일 용량(%.2f GB)이 최대 허용 용량(%.0f GB)을 초과합니다. 압축을 풀어 [폴더 추가]로 등록해 주세요.", label, sizeGb, limitGb));
        }

        byte[] headSig = new byte[8];
        int headRead = readChannelAt(ch, 0L, headSig, 0, Math.min(8, (int) Math.min(fileSize, 8L)));
        checkMagicBytesForUnsupportedArchive(headSig, headRead);

        int tailLen = (int) Math.min(fileSize, 65558L);
        byte[] tail = new byte[tailLen];
        if (readChannelAt(ch, fileSize - tailLen, tail, 0, tailLen) < 22) {
            throw new IOException("ZIP 끝부분(EOCD)을 읽을 수 없습니다.");
        }

        int eocdRel = -1;
        int fallbackEocdRel = -1;
        for (int i = tailLen - 22; i >= 0; i--) {
            if (readUint32LeLong(tail, i) == 0x06054b50L) {
                int commentLen = readUint16Le(tail, i + 20);
                if (i + 22 + commentLen == tailLen) {
                    eocdRel = i;
                    break;
                }
                if (fallbackEocdRel < 0) {
                    long candSize = readUint32LeLong(tail, i + 12);
                    long candOffset = readUint32LeLong(tail, i + 16);
                    if (candSize == 0xFFFFFFFFL || candOffset == 0xFFFFFFFFL
                            || (candSize > 0L && candOffset + candSize <= fileSize)) {
                        fallbackEocdRel = i;
                    }
                }
            }
        }
        if (eocdRel < 0) eocdRel = fallbackEocdRel;
        if (eocdRel < 0) {
            throw new IOException("ZIP 중앙 디렉터리(EOCD)를 찾을 수 없습니다.");
        }

        long eocdAbsOffset = (fileSize - tailLen) + eocdRel;
        long cdSize = readUint32LeLong(tail, eocdRel + 12);
        long cdOffset = readUint32LeLong(tail, eocdRel + 16);
        long zip64EocdAbsOffset = -1L;

        int locatorRel = eocdRel - 20;
        if (locatorRel < 0 || readUint32LeLong(tail, locatorRel) != 0x07064b50L) {
            locatorRel = -1;
            for (int i = Math.min(eocdRel - 20, tailLen - 20); i >= 0; i--) {
                if (readUint32LeLong(tail, i) == 0x07064b50L) {
                    locatorRel = i;
                    break;
                }
            }
        }
        if (locatorRel >= 0) {
            long zip64EocdOffset = readInt64Le(tail, locatorRel + 8);
            if (zip64EocdOffset >= 0L && zip64EocdOffset + 56L <= fileSize) {
                byte[] z64 = new byte[56];
                if (readChannelAt(ch, zip64EocdOffset, z64, 0, 56) == 56 && readUint32LeLong(z64, 0) == 0x06064b50L) {
                    zip64EocdAbsOffset = zip64EocdOffset;
                    cdSize = readInt64Le(z64, 40);
                    cdOffset = readInt64Le(z64, 48);
                }
            }
        }

        // Detect prepended SFX / prefix offset if Central Directory signature is shifted
        long baseOffset = 0L;
        if (cdSize > 0L && cdSize <= fileSize) {
            long expectedCdOffset = (zip64EocdAbsOffset >= 0L ? zip64EocdAbsOffset : eocdAbsOffset) - cdSize;
            long delta = expectedCdOffset - cdOffset;
            if (delta > 0L && expectedCdOffset >= 0L && expectedCdOffset + 4L <= fileSize) {
                byte[] probe = new byte[4];
                boolean sigAtRaw = cdOffset >= 0L && cdOffset + 4L <= fileSize
                    && readChannelAt(ch, cdOffset, probe, 0, 4) == 4
                    && readUint32LeLong(probe, 0) == 0x02014b50L;
                if (!sigAtRaw
                        && readChannelAt(ch, expectedCdOffset, probe, 0, 4) == 4
                        && readUint32LeLong(probe, 0) == 0x02014b50L) {
                    baseOffset = delta;
                    cdOffset = expectedCdOffset;
                }
            }
        }

        if (cdOffset < 0L || cdSize <= 0L || cdOffset + cdSize > fileSize || cdSize > 256L * 1024L * 1024L) {
            throw new IOException("ZIP64 중앙 디렉터리 크기가 유효하지 않습니다.");
        }

        byte[] cdBuf = new byte[(int) cdSize];
        if (readChannelAt(ch, cdOffset, cdBuf, 0, cdBuf.length) < cdBuf.length) {
            throw new IOException("ZIP 중앙 디렉터리를 끝까지 읽지 못했습니다.");
        }

        List<Zip64CdEntry> parsedEntries = new ArrayList<>();
        long totalUncompBytes = 0L;
        int pos = 0;
        // Do NOT cap at 16-bit EOCD totalEntries (which wraps at 65,535 in large multi-GB games!)
        while (pos + 46 <= cdBuf.length) {
            if (readUint32LeLong(cdBuf, pos) != 0x02014b50L) break;
            if (parsedEntries.size() >= 100_000) {
                throw new IOException("ZIP 엔트리 수가 허용 상한을 초과했습니다.");
            }
            int flags = readUint16Le(cdBuf, pos + 8);
            int method = readUint16Le(cdBuf, pos + 10);
            long compSize = readUint32LeLong(cdBuf, pos + 20);
            long uncompSize = readUint32LeLong(cdBuf, pos + 24);
            int nameLen = readUint16Le(cdBuf, pos + 28);
            int extraLen = readUint16Le(cdBuf, pos + 30);
            int commentLen = readUint16Le(cdBuf, pos + 32);
            long localHeaderOffset = readUint32LeLong(cdBuf, pos + 42);

            int nameStart = pos + 46;
            int extraStart = nameStart + nameLen;
            int nextPos = extraStart + extraLen + commentLen;
            if (nextPos > cdBuf.length) break;

            if (compSize == 0xFFFFFFFFL || uncompSize == 0xFFFFFFFFL || localHeaderOffset == 0xFFFFFFFFL) {
                int ex = extraStart;
                int exEnd = extraStart + extraLen;
                while (ex + 4 <= exEnd) {
                    int headerId = readUint16Le(cdBuf, ex);
                    int dataLen = readUint16Le(cdBuf, ex + 2);
                    int dataPos = ex + 4;
                    if (dataPos + dataLen > exEnd) break;
                    if (headerId == 0x0001) {
                        int needed = (uncompSize == 0xFFFFFFFFL ? 8 : 0)
                            + (compSize == 0xFFFFFFFFL ? 8 : 0)
                            + (localHeaderOffset == 0xFFFFFFFFL ? 8 : 0);
                        if (dataLen >= 24 && needed < 24) {
                            // Some Windows/Korean packers always write all 3 64-bit fields unconditionally
                            uncompSize = readInt64Le(cdBuf, dataPos);
                            compSize = readInt64Le(cdBuf, dataPos + 8);
                            localHeaderOffset = readInt64Le(cdBuf, dataPos + 16);
                        } else {
                            int cursor = dataPos;
                            if (uncompSize == 0xFFFFFFFFL && cursor + 8 <= dataPos + dataLen) {
                                uncompSize = readInt64Le(cdBuf, cursor);
                                cursor += 8;
                            }
                            if (compSize == 0xFFFFFFFFL && cursor + 8 <= dataPos + dataLen) {
                                compSize = readInt64Le(cdBuf, cursor);
                                cursor += 8;
                            }
                            if (localHeaderOffset == 0xFFFFFFFFL && cursor + 8 <= dataPos + dataLen) {
                                localHeaderOffset = readInt64Le(cdBuf, cursor);
                            }
                        }
                        break;
                    }
                    ex = dataPos + dataLen;
                }
            }

            if (uncompSize > 0L) {
                totalUncompBytes += uncompSize;
            }
            byte[] rawName = Arrays.copyOfRange(cdBuf, nameStart, extraStart);
            String unicodePath = parseUnicodePathExtra(cdBuf, extraStart, extraLen, rawName);
            parsedEntries.add(new Zip64CdEntry(rawName, unicodePath, (flags & 0x0800) != 0, method, compSize, uncompSize, localHeaderOffset + baseOffset));
            pos = nextPos;
        }

        if (parsedEntries.isEmpty()) {
            throw new IOException("ZIP 안에 추출할 항목이 없습니다.");
        }

        checkDiskSpaceForExtraction(destDir, totalUncompBytes);

        // Choose first charset that strictly decodes all legacy (non-UTF8, non-0x7075) entry names
        Charset chosenCharset = null;
        for (Charset cs : charsets) {
            if (cs == null) continue;
            boolean ok = true;
            for (Zip64CdEntry e : parsedEntries) {
                if (e.utf8Flag || e.unicodePath != null) continue;
                if (!canDecodeStrictly(e.rawName, cs)) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                chosenCharset = cs;
                break;
            }
        }
        if (chosenCharset == null) {
            chosenCharset = charsets.length > 0 ? charsets[0] : StandardCharsets.UTF_8;
        }

        deleteDirContents(destDir);
        destDir.mkdirs();
        ensureNoMediaFile(destDir, false);
        File canonicalDest = destDir.getCanonicalFile();
        String destPrefix = canonicalDest.getPath() + File.separator;
        byte[] lfhBuf = new byte[30];
        byte[] inBuf = new byte[131072];
        byte[] outBuf = new byte[131072];
        final byte[] dummyZero = new byte[] { 0 };

        final int MAX_GAME_ZIP_ENTRIES = 100_000;
        int extractedEntries = 0;
        long totalExtractedBytes = 0L;

        for (Zip64CdEntry e : parsedEntries) {
            if (++extractedEntries > MAX_GAME_ZIP_ENTRIES) {
                throw new IOException("ZIP 엔트리 수가 허용 상한을 초과했습니다.");
            }
            String decodedName = decodeZipEntryName(e.rawName, e.utf8Flag, e.unicodePath, chosenCharset, charsets);
            String normName = sanitizeZipEntryPath(decodedName);
            if (normName.isEmpty()) continue;

            File outFile = new File(canonicalDest, normName).getCanonicalFile();
            if (!outFile.getPath().startsWith(destPrefix) && !outFile.equals(canonicalDest)) {
                continue;
            }
            if (normName.endsWith("/")) {
                outFile.mkdirs();
                continue;
            }
            if (outFile.isDirectory()) {
                continue;
            }
            File parent = outFile.getParentFile();
            if (parent != null && !parent.exists()) parent.mkdirs();

            if (e.localHeaderOffset < 0L || e.localHeaderOffset + 30L > fileSize) continue;
            if (readChannelAt(ch, e.localHeaderOffset, lfhBuf, 0, 30) < 30 || readUint32LeLong(lfhBuf, 0) != 0x04034b50L) {
                throw new IOException("ZIP 로컬 헤더가 손상되었습니다: " + normName);
            }
            int lfhNameLen = readUint16Le(lfhBuf, 26);
            int lfhExtraLen = readUint16Le(lfhBuf, 28);
            long dataStart = e.localHeaderOffset + 30L + lfhNameLen + lfhExtraLen;
            long availFromStart = fileSize - dataStart;
            if (availFromStart < 0L || (e.compSize > 0L && e.compSize > availFromStart)) {
                throw new IOException("ZIP 항목 데이터가 파일 범위를 벗어났습니다: " + normName);
            }

            if (e.uncompSize == 0L && e.compSize == 0L) {
                try (FileOutputStream fos = new FileOutputStream(outFile)) {
                    // empty file
                }
            } else if (e.method == 0) {
                try (FileOutputStream fos = new FileOutputStream(outFile)) {
                    long readPos = dataStart;
                    long remaining = e.uncompSize > 0L ? e.uncompSize : e.compSize;
                    if (remaining > availFromStart) remaining = availFromStart;
                    while (remaining > 0L) {
                        int chunk = (int) Math.min(inBuf.length, remaining);
                        int got = readChannelAt(ch, readPos, inBuf, 0, chunk);
                        if (got <= 0) break;
                        totalExtractedBytes += got;
                        if (maxExtractedBytes > 0L && totalExtractedBytes > maxExtractedBytes) {
                            throw new IOException("ZIP 압축 해제 용량이 허용 상한(16GB)을 초과했습니다.");
                        }
                        fos.write(inBuf, 0, got);
                        readPos += got;
                        remaining -= got;
                    }
                }
            } else if (e.method == 8) {
                java.util.zip.Inflater inflater = new java.util.zip.Inflater(true);
                boolean dummyFed = false;
                int zeroSpin = 0;
                try (FileOutputStream fos = new FileOutputStream(outFile)) {
                    long readPos = dataStart;
                    // If CD compSize is 0 despite uncompSize > 0 (corrupt CD), stream until DEFLATE finishes
                    long remaining = e.compSize > 0L ? e.compSize : availFromStart;
                    while (!inflater.finished()) {
                        if (inflater.needsInput()) {
                            if (remaining > 0L) {
                                int chunk = (int) Math.min(inBuf.length, remaining);
                                int got = readChannelAt(ch, readPos, inBuf, 0, chunk);
                                if (got <= 0) {
                                    if (!dummyFed) {
                                        dummyFed = true;
                                        inflater.setInput(dummyZero, 0, 1);
                                    } else {
                                        break;
                                    }
                                } else {
                                    readPos += got;
                                    remaining -= got;
                                    inflater.setInput(inBuf, 0, got);
                                }
                            } else if (!dummyFed) {
                                // Java/Android native zlib requires one trailing dummy byte for nowrap=true streams
                                dummyFed = true;
                                inflater.setInput(dummyZero, 0, 1);
                            } else {
                                break;
                            }
                        }
                        int produced = inflater.inflate(outBuf);
                        if (produced > 0) {
                            zeroSpin = 0;
                            totalExtractedBytes += produced;
                            if (maxExtractedBytes > 0L && totalExtractedBytes > maxExtractedBytes) {
                                throw new IOException("ZIP 압축 해제 용량이 허용 상한(16GB)을 초과했습니다.");
                            }
                            fos.write(outBuf, 0, produced);
                        } else if (inflater.needsDictionary()) {
                            throw new IOException("암호화된 ZIP 항목은 지원하지 않습니다: " + normName);
                        } else if (remaining <= 0L && dummyFed && inflater.needsInput()) {
                            break;
                        } else if (!inflater.needsInput() && ++zeroSpin > 16) {
                            break;
                        }
                    }
                } catch (java.util.zip.DataFormatException dfe) {
                    throw new IOException("ZIP 압축 해제 데이터 오류(" + normName + "): " + dfe.getMessage(), dfe);
                } finally {
                    inflater.end();
                }
            } else {
                throw new IOException("지원하지 않는 ZIP 압축 방식(method " + e.method + "): " + normName);
            }
        }
    }

    private static int readFullyOrEof(InputStream in, byte[] buf, int len) throws IOException {
        int total = 0;
        while (total < len) {
            int n = in.read(buf, total, len - total);
            if (n < 0) break;
            total += n;
        }
        return total;
    }

    private static boolean isZipStreamRecordSig(long sig) {
        return sig == 0x04034b50L // Local File Header
            || sig == 0x02014b50L // Central Directory Header
            || sig == 0x06054b50L // EOCD
            || sig == 0x06064b50L // ZIP64 EOCD
            || sig == 0x07064b50L; // ZIP64 EOCD Locator
    }

    private static void skipDataDescriptor64(PushbackInputStream pbin) throws IOException {
        byte[] peek = new byte[28];
        int got = readFullyOrEof(pbin, peek, 28);
        if (got < 4) return;
        long sig0 = readUint32LeLong(peek, 0);
        int[] offsets = (sig0 == 0x08074b50L)
            ? new int[] { 24, 16, 20, 12 }
            : new int[] { 12, 20, 16, 24, 0 };
        for (int off : offsets) {
            if (off + 4 <= got && isZipStreamRecordSig(readUint32LeLong(peek, off))) {
                pbin.unread(peek, off, got - off);
                return;
            }
        }
        // Fallback: scan byte-by-byte within peek window for next PK record signature
        for (int off = 4; off + 4 <= got; off++) {
            if (isZipStreamRecordSig(readUint32LeLong(peek, off))) {
                pbin.unread(peek, off, got - off);
                return;
            }
        }
    }

    /**
     * Pure 64-bit streaming ZIP/ZIP64 extractor (fallback when Central Directory is inaccessible or non-seekable).
     * Immune to Android ZipInputStream's "invalid entry size" bug on ZIP64 Data Descriptors & 32-bit wrapped LFH sizes,
     * and immune to ZipFile's strict "invalid CEN header (bad entry name)" errors.
     */
    private static void extractZipStreaming64(InputStream rawIn, File destDir, Charset[] charsets) throws IOException {
        extractZipStreaming64(rawIn, destDir, charsets, MAX_RPG_GAME_EXTRACTED_BYTES);
    }

    private static void extractZipStreaming64(InputStream rawIn, File destDir, Charset[] charsets, long maxExtractedBytes) throws IOException {
        deleteDirContents(destDir);
        destDir.mkdirs();
        ensureNoMediaFile(destDir, false);
        File canonicalDest = destDir.getCanonicalFile();
        String destPrefix = canonicalDest.getPath() + File.separator;

        byte[] inBuf = new byte[131072];
        byte[] outBuf = new byte[131072];
        final byte[] dummyZero = new byte[] { 0 };
        PushbackInputStream pbin = new PushbackInputStream(new BufferedInputStream(rawIn, 131072), inBuf.length + 64);

        byte[] sigBuf = new byte[4];
        byte[] lfhRest = new byte[26];
        final int MAX_GAME_ZIP_ENTRIES = 100_000;
        int scannedEntries = 0;
        int extractedCount = 0;
        long totalExtractedBytes = 0L;

        while (true) {
            int sigRead = readFullyOrEof(pbin, sigBuf, 4);
            if (sigRead < 4) break;
            long sig = readUint32LeLong(sigBuf, 0);
            if (sig == 0x02014b50L || sig == 0x06054b50L || sig == 0x06064b50L || sig == 0x07064b50L) {
                break; // Reached Central Directory / EOCD cleanly
            }
            if (sig == 0x08074b50L) {
                pbin.unread(sigBuf, 0, 4);
                skipDataDescriptor64(pbin);
                continue;
            }
            if (sig != 0x04034b50L) {
                if (extractedCount > 0) break;
                throw new IOException("유효한 ZIP 로컬 헤더를 찾을 수 없습니다 (sig=0x" + Long.toHexString(sig) + ")");
            }

            if (readFullyOrEof(pbin, lfhRest, 26) < 26) {
                throw new IOException("ZIP 로컬 헤더가 중간에 끊어졌습니다.");
            }
            int flags = readUint16Le(lfhRest, 2);
            int method = readUint16Le(lfhRest, 4);
            long compSize = readUint32LeLong(lfhRest, 14);
            long uncompSize = readUint32LeLong(lfhRest, 18);
            int nameLen = readUint16Le(lfhRest, 22);
            int extraLen = readUint16Le(lfhRest, 24);

            byte[] rawName = new byte[nameLen];
            if (nameLen > 0 && readFullyOrEof(pbin, rawName, nameLen) < nameLen) {
                throw new IOException("ZIP 파일명을 끝까지 읽지 못했습니다.");
            }
            byte[] extra = new byte[extraLen];
            if (extraLen > 0 && readFullyOrEof(pbin, extra, extraLen) < extraLen) {
                throw new IOException("ZIP 확장 필드를 끝까지 읽지 못했습니다.");
            }

            if (compSize == 0xFFFFFFFFL || uncompSize == 0xFFFFFFFFL) {
                int ex = 0;
                while (ex + 4 <= extraLen) {
                    int headerId = readUint16Le(extra, ex);
                    int dataLen = readUint16Le(extra, ex + 2);
                    int dataPos = ex + 4;
                    if (dataPos + dataLen > extraLen) break;
                    if (headerId == 0x0001) {
                        int cursor = dataPos;
                        if (uncompSize == 0xFFFFFFFFL && cursor + 8 <= dataPos + dataLen) {
                            uncompSize = readInt64Le(extra, cursor);
                            cursor += 8;
                        }
                        if (compSize == 0xFFFFFFFFL && cursor + 8 <= dataPos + dataLen) {
                            compSize = readInt64Le(extra, cursor);
                        }
                        break;
                    }
                    ex = dataPos + dataLen;
                }
            }

            String unicodePath = parseUnicodePathExtra(extra, 0, extraLen, rawName);
            String decodedName = decodeZipEntryName(rawName, (flags & 0x0800) != 0, unicodePath, null, charsets);
            String normName = sanitizeZipEntryPath(decodedName);
            if (++scannedEntries > MAX_GAME_ZIP_ENTRIES) {
                throw new IOException("ZIP 엔트리 수가 허용 상한을 초과했습니다.");
            }
            boolean hasDataDescriptor = (flags & 0x0008) != 0;

            File outFile = null;
            boolean isDirEntry = normName.isEmpty() || normName.endsWith("/");
            if (!normName.isEmpty()) {
                File candidate = new File(canonicalDest, normName).getCanonicalFile();
                if (candidate.getPath().startsWith(destPrefix) || candidate.equals(canonicalDest)) {
                    if (isDirEntry) {
                        candidate.mkdirs();
                    } else if (!candidate.isDirectory()) {
                        File parent = candidate.getParentFile();
                        if (parent != null && !parent.exists()) parent.mkdirs();
                        outFile = candidate;
                    }
                }
            }

            if (method == 0) {
                long remaining = uncompSize > 0L ? uncompSize : compSize;
                if (outFile != null) {
                    try (FileOutputStream fos = new FileOutputStream(outFile)) {
                        while (remaining > 0L) {
                            int chunk = (int) Math.min(inBuf.length, remaining);
                            int got = pbin.read(inBuf, 0, chunk);
                            if (got <= 0) break;
                            totalExtractedBytes += got;
                            if (maxExtractedBytes > 0L && totalExtractedBytes > maxExtractedBytes) {
                                throw new IOException("ZIP 압축 해제 용량이 허용 상한(16GB)을 초과했습니다.");
                            }
                            fos.write(inBuf, 0, got);
                            remaining -= got;
                        }
                    }
                } else {
                    while (remaining > 0L) {
                        int chunk = (int) Math.min(inBuf.length, remaining);
                        int got = pbin.read(inBuf, 0, chunk);
                        if (got <= 0) break;
                        remaining -= got;
                    }
                }
                if (hasDataDescriptor) {
                    skipDataDescriptor64(pbin);
                }
                extractedCount++;
            } else if (method == 8) {
                java.util.zip.Inflater inflater = new java.util.zip.Inflater(true);
                boolean dummyFed = false;
                int lastChunkLen = 0;
                int zeroSpin = 0;
                FileOutputStream fos = outFile != null ? new FileOutputStream(outFile) : null;
                try {
                    while (!inflater.finished()) {
                        if (inflater.needsInput()) {
                            int got = pbin.read(inBuf, 0, inBuf.length);
                            if (got <= 0) {
                                if (!dummyFed) {
                                    dummyFed = true;
                                    inflater.setInput(dummyZero, 0, 1);
                                } else {
                                    break;
                                }
                            } else {
                                lastChunkLen = got;
                                inflater.setInput(inBuf, 0, got);
                            }
                        }
                        int produced = inflater.inflate(outBuf);
                        if (produced > 0) {
                            zeroSpin = 0;
                            totalExtractedBytes += produced;
                            if (maxExtractedBytes > 0L && totalExtractedBytes > maxExtractedBytes) {
                                throw new IOException("ZIP 압축 해제 용량이 허용 상한(16GB)을 초과했습니다.");
                            }
                            if (fos != null) fos.write(outBuf, 0, produced);
                        } else if (inflater.needsDictionary()) {
                            throw new IOException("암호화된 ZIP 항목은 지원하지 않습니다: " + normName);
                        } else if (dummyFed && inflater.needsInput()) {
                            break;
                        } else if (!inflater.needsInput() && ++zeroSpin > 16) {
                            break;
                        }
                    }
                    if (!dummyFed) {
                        int unused = inflater.getRemaining();
                        if (unused > 0 && unused <= lastChunkLen) {
                            pbin.unread(inBuf, lastChunkLen - unused, unused);
                        }
                    }
                } catch (java.util.zip.DataFormatException dfe) {
                    throw new IOException("ZIP 스트림 압축 해제 오류(" + normName + "): " + dfe.getMessage(), dfe);
                } finally {
                    inflater.end();
                    if (fos != null) {
                        try { fos.close(); } catch (Exception ignored) {}
                    }
                }
                if (hasDataDescriptor) {
                    skipDataDescriptor64(pbin);
                }
                extractedCount++;
            } else {
                throw new IOException("지원하지 않는 ZIP 압축 방식(method " + method + "): " + normName);
            }
        }

        if (extractedCount == 0) {
            throw new IOException("ZIP 스트림에서 추출할 항목을 찾지 못했습니다.");
        }
    }

    /**
     * Extracts a ZIP archive via java.util.zip.ZipFile (Central Directory + ZIP64 + up to 5 GB safe).
     * Tries all candidate charsets on CEN bad entry name / charset errors so Korean CP949 / Shift-JIS / GBK archives work cleanly.
     */
    private static void extractZipUsingZipFile(File zipFile, File destDir, Charset[] charsets) throws IOException {
        extractZipUsingZipFile(zipFile, destDir, charsets, MAX_RPG_GAME_EXTRACTED_BYTES);
    }

    private static void extractZipUsingZipFile(File zipFile, File destDir, Charset[] charsets, long maxExtractedBytes) throws IOException {
        IOException lastIo = null;
        for (Charset cs : charsets) {
            ZipFile zf = null;
            try {
                zf = Build.VERSION.SDK_INT >= Build.VERSION_CODES.N
                    ? new ZipFile(zipFile, cs)
                    : new ZipFile(zipFile);

                // Pass 1: Validate filenames under this charset before writing any files to disk
                if (StandardCharsets.UTF_8.equals(cs)) {
                    Enumeration<? extends ZipEntry> scan = zf.entries();
                    while (scan.hasMoreElements()) {
                        ZipEntry entry = scan.nextElement();
                        String rawName = entry.getName();
                        if (rawName != null && rawName.indexOf('\uFFFD') >= 0) {
                            throw new IllegalArgumentException("ZIP entry name contains U+FFFD under UTF-8");
                        }
                    }
                }

                // Pass 2: Extract entries safely using Central Directory metadata (handles ZIP64 & up to 5 GB)
                deleteDirContents(destDir);
                destDir.mkdirs();
                ensureNoMediaFile(destDir, false);
                File canonicalDest = destDir.getCanonicalFile();
                String destPrefix = canonicalDest.getPath() + File.separator;
                byte[] buf = new byte[131072];
                final int MAX_GAME_ZIP_ENTRIES = 100_000;
                        int extractedEntries = 0;
                long totalExtractedBytes = 0L;
                Enumeration<? extends ZipEntry> entries = zf.entries();
                while (entries.hasMoreElements()) {
                    if (++extractedEntries > MAX_GAME_ZIP_ENTRIES) {
                        throw new IOException("ZIP 엔트리 수가 허용 상한을 초과했습니다.");
                    }
                    ZipEntry entry = entries.nextElement();
                    String normName = sanitizeZipEntryPath(entry.getName());
                    if (normName.isEmpty()) continue;
                    File outFile = new File(canonicalDest, normName).getCanonicalFile();
                    if (!outFile.getPath().startsWith(destPrefix) && !outFile.equals(canonicalDest)) {
                        continue;
                    }
                    if (entry.isDirectory() || normName.endsWith("/")) {
                        outFile.mkdirs();
                    } else {
                        if (outFile.isDirectory()) continue;
                        File parent = outFile.getParentFile();
                        if (parent != null && !parent.exists()) parent.mkdirs();
                        try (InputStream eis = zf.getInputStream(entry);
                             FileOutputStream fos = new FileOutputStream(outFile)) {
                            int len;
                            while ((len = eis.read(buf)) > 0) {
                                totalExtractedBytes += len;
                                if (maxExtractedBytes > 0L && totalExtractedBytes > maxExtractedBytes) {
                                    throw new IOException("ZIP 압축 해제 용량이 허용 상한(16GB)을 초과했습니다.");
                                }
                                fos.write(buf, 0, len);
                            }
                        }
                    }
                }
                return;
            } catch (IllegalArgumentException charsetErr) {
                lastIo = new IOException("ZIP 파일명 인코딩 변환 실패: " + charsetErr.getMessage());
            } catch (IOException ioErr) {
                lastIo = ioErr;
                boolean isFatalDiskErr = isFatalArchiveExtractionError(ioErr) || (ioErr instanceof java.io.FileNotFoundException);
                String errMsg = ioErr.getMessage() != null ? ioErr.getMessage().toLowerCase(Locale.ROOT) : "";
                boolean isNameOrCharsetErr = errMsg.contains("bad entry name") || errMsg.contains("malformed") || errMsg.contains("cen");
                if (isFatalDiskErr || (!isNameOrCharsetErr && !StandardCharsets.UTF_8.equals(cs))) {
                    break;
                }
            } catch (Throwable runtimeErr) {
                lastIo = new IOException("ZipFile 처리 오류: " + runtimeErr.getMessage(), runtimeErr);
                break;
            } finally {
                if (zf != null) {
                    try { zf.close(); } catch (Exception ignored) {}
                }
            }
        }
        if (lastIo != null) throw lastIo;
    }


    public static void unzipRpgMakerStream(Context ctx, Uri uri, File destDir, String preferredCharset, UriMetaResolver resolver) throws IOException {
        unzipArchiveStreamWithLimit(ctx, uri, destDir, preferredCharset, MAX_RPG_GAME_ARCHIVE_BYTES, "게임", resolver);
    }

    public static void unzipArchiveStreamWithLimit(
        Context ctx,
        Uri uri,
        File destDir,
        String preferredCharset,
        long maxArchiveBytes,
        String archiveLabel,
        UriMetaResolver resolver
    ) throws IOException {
        Charset[] charsets = buildZipCandidateCharsets(preferredCharset);
        final long maxExtractedBytes = maxArchiveBytes > 0L ? MAX_RPG_GAME_EXTRACTED_BYTES : 0L;

        // 0. Check archive size against ceiling & detect unsupported .7z/.rar early
        File directFile = null;
        try {
            if (resolver != null) {
                File f = resolver.resolveDirectFile(ctx, uri);
                if (f != null && f.isFile() && f.canRead() && f.length() > 0L) {
                    directFile = f;
                }
            }
        } catch (Throwable ignored) {}

        long archiveBytes = directFile != null ? directFile.length() : (resolver != null ? resolver.queryDisplaySize(ctx, uri) : -1L);
        if (maxArchiveBytes > 0L && archiveBytes > maxArchiveBytes) {
            double sizeGb = archiveBytes / (1024.0 * 1024.0 * 1024.0);
            double limitGb = maxArchiveBytes / (1024.0 * 1024.0 * 1024.0);
            throw new IOException(String.format(Locale.US, "%s 압축 파일 용량(%.2f GB)이 최대 허용 용량(%.0f GB)을 초과합니다.", archiveLabel, sizeGb, limitGb));
        }

        // Quick magic byte check for .7z / .rar before doing any heavy work
        try (InputStream headIn = directFile != null ? new FileInputStream(directFile) : ctx.getContentResolver().openInputStream(uri)) {
            if (headIn != null) {
                byte[] sig = new byte[8];
                int n = headIn.read(sig);
                checkMagicBytesForUnsupportedArchive(sig, n);
            }
        } catch (IOException io) {
            if (isFatalArchiveExtractionError(io)) throw io;
        }

        IOException channel64Err = null;
        IOException zipFileErr = null;

        // 1A. Direct local file path: zero temp copy! Always try pure 64-bit FileChannel FIRST
        // (immune to Android 14+ ZipPathValidator, strict CEN bad entry name crashes, and 2 GB/ZIP64 quirks).
        if (directFile != null) {
            try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(directFile, "r")) {
                extractZipUsingChannel64(raf.getChannel(), destDir, charsets, maxArchiveBytes, maxExtractedBytes, archiveLabel);
                return;
            } catch (IOException e) {
                if (isFatalArchiveExtractionError(e)) throw e;
                channel64Err = e;
            }
            try {
                extractZipUsingZipFile(directFile, destDir, charsets, maxExtractedBytes);
                return;
            } catch (IOException e) {
                if (isFatalArchiveExtractionError(e)) throw e;
                zipFileErr = e;
            }
        } else {
            // 1B. Zero-copy SAF FileDescriptor path: seek directly via 64-bit FileChannel (avoids copying 2.9~5 GB to cacheDir!)
            try (ParcelFileDescriptor pfd = ctx.getContentResolver().openFileDescriptor(uri, "r")) {
                if (pfd != null) {
                    try (FileInputStream fis = new FileInputStream(pfd.getFileDescriptor())) {
                        extractZipUsingChannel64(fis.getChannel(), destDir, charsets, maxArchiveBytes, maxExtractedBytes, archiveLabel);
                        return;
                    }
                }
            } catch (IOException fdErr) {
                if (isFatalArchiveExtractionError(fdErr)) throw fdErr;
                channel64Err = fdErr;
            } catch (Throwable ignored) {
                // Non-seekable FD -> fall through to cache copy / streaming
            }

            // 1C. Non-seekable virtual URI fallback: check space, copy once to cache, and extract with 64-bit channel / ZipFile
            File tempZip = null;
            try {
                File cacheRoot = ctx.getExternalCacheDir() != null ? ctx.getExternalCacheDir() : ctx.getCacheDir();
                if (archiveBytes > 0L) {
                    try {
                        checkDiskSpaceForExtraction(cacheRoot, archiveBytes);
                    } catch (IOException spaceErr) {
                        if (maxArchiveBytes > 0L) throw spaceErr;
                        // Unlimited (media) import: cache cannot hold a temp copy -> stream directly (zero temp copy).
                        throw new IOException("임시 복사 공간 부족: 스트리밍 해제로 전환");
                    }
                }
                tempZip = new File(cacheRoot, "kora_zip_import_" + System.currentTimeMillis() + ".zip");
                try (InputStream rawIn = ctx.getContentResolver().openInputStream(uri)) {
                    if (rawIn == null) {
                        throw new IOException("ZIP 파일 스트림을 열 수 없습니다.");
                    }
                    try (FileOutputStream fos = new FileOutputStream(tempZip)) {
                        byte[] copyBuf = new byte[131072];
                        long copied = 0L;
                        int n;
                        while ((n = rawIn.read(copyBuf)) > 0) {
                            copied += n;
                            if (maxArchiveBytes > 0L && copied > maxArchiveBytes) {
                                double limitGb = maxArchiveBytes / (1024.0 * 1024.0 * 1024.0);
                                throw new IOException(String.format(Locale.US, "%s 압축 파일 용량이 최대 허용 용량(%.0f GB)을 초과합니다.", archiveLabel, limitGb));
                            }
                            fos.write(copyBuf, 0, n);
                        }
                    }
                }
                try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(tempZip, "r")) {
                    extractZipUsingChannel64(raf.getChannel(), destDir, charsets, maxArchiveBytes, maxExtractedBytes, archiveLabel);
                    return;
                } catch (IOException e) {
                    if (isFatalArchiveExtractionError(e)) throw e;
                    channel64Err = e;
                }
                try {
                    extractZipUsingZipFile(tempZip, destDir, charsets, maxExtractedBytes);
                    return;
                } catch (IOException e) {
                    if (isFatalArchiveExtractionError(e)) throw e;
                    zipFileErr = e;
                }
            } catch (IOException e) {
                if (isFatalArchiveExtractionError(e)) throw e;
                if (channel64Err == null) channel64Err = e;
            } finally {
                if (tempZip != null && tempZip.exists()) {
                    try { tempZip.delete(); } catch (Throwable ignored) {}
                }
            }
        }

        // 2. Pure 64-bit streaming fallback (replaces Android ZipInputStream; handles ZIP64 Data Descriptors & broken CEN/LFH sizes)
        IOException streamErr = null;
        if (maxArchiveBytes <= 0L && archiveBytes > 0L) {
            // Unlimited import: fail fast on real free space instead of a fixed cap.
            checkDiskSpaceForExtraction(destDir, archiveBytes);
        }
        try (InputStream rawIn = directFile != null ? new FileInputStream(directFile) : ctx.getContentResolver().openInputStream(uri)) {
            if (rawIn == null) {
                throw new IOException("ZIP 파일 스트림을 열 수 없습니다.");
            }
            extractZipStreaming64(rawIn, destDir, charsets, maxExtractedBytes);
            return;
        } catch (IOException e) {
            streamErr = e;
        }

        IOException primaryErr = channel64Err != null ? channel64Err : zipFileErr;
        if (primaryErr != null && streamErr != null && primaryErr != streamErr) {
            String primaryMsg = primaryErr.getMessage() != null ? primaryErr.getMessage() : primaryErr.toString();
            String fallbackMsg = streamErr.getMessage() != null ? streamErr.getMessage() : streamErr.toString();
            throw new IOException(primaryMsg + " (스트림 폴백: " + fallbackMsg + ")", primaryErr);
        }
        if (streamErr != null) throw streamErr;
        if (primaryErr != null) throw primaryErr;
    }


    public static boolean isAsciiOnly(String s) {
        for (int i = 0; i < s.length(); i++) {
            if (s.charAt(i) > 0x7F) return false;
        }
        return true;
    }

    public static boolean containsCjkOrHangul(String s) {
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if ((c >= 0x3040 && c <= 0x30FF) // Hiragana / Katakana
                || (c >= 0x4E00 && c <= 0x9FFF) // CJK Unified Ideographs
                || (c >= 0xAC00 && c <= 0xD7AF)) { // Hangul Syllables
                return true;
            }
        }
        return false;
    }

    public static String tryRecoverMojibakeName(String name, Charset targetCharset) {
        if (name == null || name.isEmpty() || isAsciiOnly(name)) return null;
        // Try recovering Latin-1 (ISO-8859-1) or Windows-1252 or EUC-KR mis-decoded filenames into targetCharset
        String[] wrongCharsets = new String[] { "ISO-8859-1", "windows-1252", "IBM437", "EUC-KR", "x-windows-949" };
        for (String wrongCsName : wrongCharsets) {
            if (wrongCsName.equalsIgnoreCase(targetCharset.name())) continue;
            try {
                Charset wrongCs = Charset.forName(wrongCsName);
                // Check if name can be cleanly encoded back to raw bytes in wrongCs
                byte[] raw = name.getBytes(wrongCs);
                String roundTrip = new String(raw, wrongCs);
                if (!name.equals(roundTrip)) continue;
                String candidate = new String(raw, targetCharset);
                if (candidate.equals(name) || candidate.contains("\uFFFD") || candidate.contains("/") || candidate.contains("\\")) {
                    continue;
                }
                if (containsCjkOrHangul(candidate)) {
                    return candidate;
                }
            } catch (Exception ignored) {
                // try next
            }
        }
        return null;
    }

    public static void repairMojibakeRecursive(
        File dir,
        Charset targetCharset,
        boolean dryRun,
        int[] stats,
        JSONArray samples
    ) {
        if (dir == null || !dir.isDirectory()) return;
        File[] children = dir.listFiles();
        if (children == null) return;
        // Depth-first: fix children before renaming parent directories
        for (File child : children) {
            if (child.isDirectory()) {
                repairMojibakeRecursive(child, targetCharset, dryRun, stats, samples);
            }
        }
        // Re-list after child fixes
        children = dir.listFiles();
        if (children == null) return;
        for (File child : children) {
            stats[0]++;
            String origName = child.getName();
            String fixed = tryRecoverMojibakeName(origName, targetCharset);
            if (fixed != null && !fixed.equals(origName)) {
                File targetFile = new File(dir, fixed);
                if (!targetFile.exists()) {
                    boolean ok = dryRun || child.renameTo(targetFile);
                    if (ok) {
                        stats[1]++;
                        if (samples.length() < 30) {
                            JSONObject s = new JSONObject();
                            try {
                                s.put("before", origName);
                                s.put("after", fixed);
                                samples.put(s);
                            } catch (org.json.JSONException ignored) {}
                        }
                    }
                }
            }
        }
    }

}
