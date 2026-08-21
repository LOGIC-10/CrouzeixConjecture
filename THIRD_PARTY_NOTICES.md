# Third-party notices

This file records the third-party dependency boundary for the archival
release. The project license grants rights only to material for which the
project's licensor has authority to grant those rights.

## Vendored source

### RMT4

- Upstream: <https://github.com/YaelDillies/RMT4>
- Pinned revision: `69a9efe77e912647d651aa7368856955b24dca2f`
- License: Apache License 2.0
- Local location: `Lean/RMT4/`

The upstream author and license files, plus the record of local compatibility
changes, are preserved in that directory.

## Downloaded build dependencies

### Mathlib

- Upstream: <https://github.com/leanprover-community/mathlib4>
- Pinned revision: `8f9d9cff6bd728b17a24e163c9402775d9e6a365`
- License: Apache License 2.0

Mathlib is downloaded by Lake and is not included in the project archive.

### jinshanmu/CrouzeixConjecture

- Upstream: <https://github.com/jinshanmu/CrouzeixConjecture>
- Pinned revision: `f9d5c8d39bece41ceedf6346ef50ad1fb393260e`
- License at the pinned revision: no license file was published

This dependency is downloaded by Lake and is not included in the project
archive. The Luo endpoint does not invoke its constant-2 endpoint theorem, but
does reuse documented lower-level declarations from the pinned package. No
rights in that dependency are granted by this repository's Apache License.
Under GitHub's standard copyright guidance, source without an explicit license
remains subject to its copyright holder's permission.

### Lean 4

- Upstream: <https://github.com/leanprover/lean4>
- Toolchain: `v4.28.0`
- License: Apache License 2.0

Lean is installed through the pinned toolchain and is not included in the
project archive.

## Numerical dependencies

The numerical verification environment downloads NumPy and SciPy at the
versions pinned in `requirements.txt`. They are not included in this archive
and retain their upstream BSD licenses.

## Research references

Bibliographic references and links identify independent scholarly works. They
do not imply that those works are redistributed or relicensed here.
