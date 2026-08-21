#!/bin/sh
set -eu

script_dir=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$script_dir"

# Keep elaboration deterministic and memory-bounded. Lake and Lean share this
# worker pool, so one worker also prevents overlapping module elaborations.
LEAN_NUM_THREADS=1
LC_ALL=C
TZ=UTC
export LEAN_NUM_THREADS LC_ALL TZ

expected_manuscript_sha256='9ea8adcda6fd3c57161457c69edea68794ac1560a85cfd8e1e2280c9e015b7d9'
manuscript=''
for candidate in \
  '../paper/crouzeix_theorem_proof.tex' \
  '../PublicRelease/paper/crouzeix_theorem_proof.tex'
do
  if [ -f "$candidate" ]; then
    manuscript=$candidate
    break
  fi
done

if [ -n "$manuscript" ]; then
  if command -v sha256sum >/dev/null 2>&1; then
    actual_manuscript_sha256=$(sha256sum "$manuscript" | awk '{print $1}')
  elif command -v shasum >/dev/null 2>&1; then
    actual_manuscript_sha256=$(shasum -a 256 "$manuscript" | awk '{print $1}')
  else
    echo 'No SHA-256 implementation found (expected sha256sum or shasum).' >&2
    exit 1
  fi

  if [ "$actual_manuscript_sha256" != "$expected_manuscript_sha256" ]; then
    echo "Manuscript SHA-256 mismatch: $manuscript" >&2
    echo "expected: $expected_manuscript_sha256" >&2
    echo "actual:   $actual_manuscript_sha256" >&2
    exit 1
  fi
  echo "Verified manuscript SHA-256: $actual_manuscript_sha256"
else
  echo 'Manuscript source not present; skipped local SHA-256 check.'
fi

forbidden_pattern='\b(sorry|admit)\b|^[[:space:]]*axiom\b|\bunsafe\b|\bnative_decide\b'

if command -v rg >/dev/null 2>&1; then
  forbidden_output=$(rg -n "$forbidden_pattern" \
    --glob '*.lean' \
    --glob '!.lake/**' \
    --glob '!.git/**' \
    --glob '!deps/**' \
    --glob '!**/deps/**' \
    . || true)
else
  forbidden_output=$(find . -type d \
      \( -name .lake -o -name .git -o -name deps \) -prune -o \
      -type f -name '*.lean' -exec grep -En \
      '(^|[^[:alnum:]_])(sorry|admit|unsafe|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*axiom([^[:alnum:]_]|$)' \
      {} + || true)
fi

if [ -n "$forbidden_output" ]; then
  printf '%s\n' "$forbidden_output"
  echo 'Forbidden placeholder or trust escape found.' >&2
  exit 1
fi
echo 'Verified: no forbidden Lean placeholders or trust escapes.'

# The manifest and toolchain are committed. Rehashing avoids relying on stale
# source timestamps while the single worker makes the build serial.
lake --rehash build
lake env lean AxiomAudit.lean
