# Cryptographic Timestamp Proof — paper_geometric-breuil-mezard-potentially-crystalline (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_geometric-breuil-mezard-potentially-crystalline (v3)`
- **Proof Package Generated:** `2026-12-24 14:12:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `de4157e868cf1ceca9c89689f89baa93e361aa4b764543340e5d47e83887b325`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 14:12:13 UTC** (signed by DigiCert, serial `0xE9DC413CD76B1747A39196D73A09041B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 14:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `geometric_breuil_mezard_potentially_crystalline_v3.pdf` | 450,464 | `fe819050ec0eeaee1389af53777ead8355873b2f9929d3ff96f35bbc56ae4024` |
| `geometric_breuil_mezard_potentially_crystalline_v3.tex` | 63,339 | `9098b90b82a12c6d7c00c2545dc3857a9fa1f87e6476d58ded2128ab82d85bf6` |
| `geometric_breuil_mezard_potentially_crystalline_v3_source.zip` | 22,233 | `6216fe280d34fec5dba3718d2e0188ec9052d1863be4b3c60de270228c503420` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `de4157e868cf1ceca9c89689f89baa93e361aa4b764543340e5d47e83887b325`) at **`2026-12-24 14:12:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `geometric_breuil_mezard_potentially_crystalline_v3.pdf.tsr` certifies `geometric_breuil_mezard_potentially_crystalline_v3.pdf` (SHA-256 `fe819050ec0eeaee1389af53777ead8355873b2f9929d3ff96f35bbc56ae4024`) at **`2026-12-24 14:12:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `de4157e868cf1ceca9c89689f89baa93e361aa4b764543340e5d47e83887b325`) — **Pending Bitcoin confirmation — submitted 2026-12-24 14:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `geometric_breuil_mezard_potentially_crystalline_v3.pdf.ots` certifies `geometric_breuil_mezard_potentially_crystalline_v3.pdf` (SHA-256 `fe819050ec0eeaee1389af53777ead8355873b2f9929d3ff96f35bbc56ae4024`) — **Pending Bitcoin confirmation — submitted 2026-12-24 14:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25603145
- **GitHub:** https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25603145`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_geometric-breuil-mezard-potentially-crystalline`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `geometric_breuil_mezard_potentially_crystalline_v3.pdf` and `geometric_breuil_mezard_potentially_crystalline_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
