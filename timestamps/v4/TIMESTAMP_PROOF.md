# Cryptographic Timestamp Proof — paper_geometric-breuil-mezard-potentially-crystalline (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_geometric-breuil-mezard-potentially-crystalline (v4)`
- **Proof Package Generated:** `2026-12-27 09:20:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7f0c0c7da41c1c56967a44008ceeceae820d4c45aba48a94109629539b7d72a4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:20:21 UTC** (signed by DigiCert, serial `0x19973CB168524FE8CFC3E11F83D4C26C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `geometric_breuil_mezard_potentially_crystalline_v4.pdf` | 451,187 | `0e2a9d221ef41e324dc97b67a9e2514944287a8020c6d9bef7cda2add2deab85` |
| `geometric_breuil_mezard_potentially_crystalline_v4.tex` | 63,855 | `b8be40cdef13452175deeecd96babc383ad20ffb4ee31d6dc4604e194931f17a` |
| `geometric_breuil_mezard_potentially_crystalline_v4_source.zip` | 22,347 | `92a19e6857dc9a12b5b961a36b2e862e6b1ac2259deb1e24c0d79a5c89ebb363` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7f0c0c7da41c1c56967a44008ceeceae820d4c45aba48a94109629539b7d72a4`) at **`2026-12-27 09:20:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `geometric_breuil_mezard_potentially_crystalline_v4.pdf.tsr` certifies `geometric_breuil_mezard_potentially_crystalline_v4.pdf` (SHA-256 `0e2a9d221ef41e324dc97b67a9e2514944287a8020c6d9bef7cda2add2deab85`) at **`2026-12-27 09:20:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7f0c0c7da41c1c56967a44008ceeceae820d4c45aba48a94109629539b7d72a4`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `geometric_breuil_mezard_potentially_crystalline_v4.pdf.ots` certifies `geometric_breuil_mezard_potentially_crystalline_v4.pdf` (SHA-256 `0e2a9d221ef41e324dc97b67a9e2514944287a8020c6d9bef7cda2add2deab85`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680276
- **GitHub:** https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680276`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_geometric-breuil-mezard-potentially-crystalline (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `geometric_breuil_mezard_potentially_crystalline_v4.pdf` and `geometric_breuil_mezard_potentially_crystalline_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
