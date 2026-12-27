# Cryptographic Timestamp Proof — paper_polya_initial_ranks_high_dimension (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_polya_initial_ranks_high_dimension (v2)`
- **Proof Package Generated:** `2026-12-27 06:50:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `76e696afd887835151b3994ef082b55a2ae191ac507fa47ecf3fbc1cf054f9a4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 06:50:21 UTC** (signed by DigiCert, serial `0x8AA92CFBA4338E84BF0B28C1094D4ACC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 06:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `polya_initial_ranks_high_dimension_v2.pdf` | 527,924 | `dca3e0f48fa2193e10845e71e43c0bb34f13457f1d7ae165c3c177dedd5639ca` |
| `polya_initial_ranks_high_dimension_v2.tex` | 89,956 | `c48affca69a189da6abaf6ee9502d3ac4d73195346532ffc1d958b371f5231b1` |
| `polya_initial_ranks_high_dimension_v2_source.zip` | 33,435 | `7c9e47062ae7a7be8147c6c54d1c3b037eb99c61fa63f47bf73248cd4eab5ce2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `76e696afd887835151b3994ef082b55a2ae191ac507fa47ecf3fbc1cf054f9a4`) at **`2026-12-27 06:50:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `polya_initial_ranks_high_dimension_v2.pdf.tsr` certifies `polya_initial_ranks_high_dimension_v2.pdf` (SHA-256 `dca3e0f48fa2193e10845e71e43c0bb34f13457f1d7ae165c3c177dedd5639ca`) at **`2026-12-27 06:50:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `76e696afd887835151b3994ef082b55a2ae191ac507fa47ecf3fbc1cf054f9a4`) — **Pending Bitcoin confirmation — submitted 2026-12-27 06:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `polya_initial_ranks_high_dimension_v2.pdf.ots` certifies `polya_initial_ranks_high_dimension_v2.pdf` (SHA-256 `dca3e0f48fa2193e10845e71e43c0bb34f13457f1d7ae165c3c177dedd5639ca`) — **Pending Bitcoin confirmation — submitted 2026-12-27 06:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25677791
- **GitHub:** https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25677791`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_polya_initial_ranks_high_dimension`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_polya_initial_ranks_high_dimension (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `polya_initial_ranks_high_dimension_v2.pdf` and `polya_initial_ranks_high_dimension_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
