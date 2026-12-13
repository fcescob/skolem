#!/bin/sh
# Run `sh verify.sh` with Lean 4.34.1 (mise or elan), Git, curl and a SHA-256 tool.
# For a second replay, set LEAN4LEAN to a lean4lean executable built for this toolchain.
set -eu
if [ "$#" -ne 0 ]; then
  echo "Usage: sh verify.sh" >&2
  exit 2
fi
cd "$(dirname "$0")"
if command -v mise >/dev/null 2>&1; then
  run_lake() { mise exec lean@4.34.1 -- lake "$@"; }
else
  run_lake() { lake "$@"; }
fi
run_lake env true
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  run_lake exe cache get
fi
rev=0a7d702ba75db81ba09de7600adeefcd637588c1
src=.lake/openai
if [ ! -e "$src/.git" ]; then
  git init -q "$src"
  git -C "$src" remote add origin https://github.com/openai/math.git
  git -C "$src" sparse-checkout init --cone
  git -C "$src" sparse-checkout set lean/OAI/NumberTheory lean/OAI/LinearAlgebra lean/OAI/MeasureTheory lean/OAI/RingTheory lean/OAI/ModelTheory
fi
if ! git -C "$src" cat-file -e "$rev^{commit}" 2>/dev/null; then
  git -C "$src" fetch --filter=blob:none --depth 1 origin "$rev"
fi
git -C "$src" checkout -q --detach "$rev"
# Backport renamed Module.End lemmas and the older coeff_monomial rewrite.
# Check the unmodified TauCeti and PaperLib sources before adapting the proofs.
check_sha() {
  if command -v sha256sum >/dev/null 2>&1; then
    printf '%s  %s\n' "$1" "$2" | sha256sum -c -
  else
    printf '%s  %s\n' "$1" "$2" | shasum -a 256 -c -
  fi
}
port() {
  rel=$3
  file=.lake/original/$rel
  mkdir -p "$(dirname "$file")" ".lake/compat/$(dirname "$rel")"
  if [ ! -f "$file" ]; then
    curl -fsSL "https://raw.githubusercontent.com/$1/$2/$rel" -o "$file.part"
    mv "$file.part" "$file"
  fi
  check_sha "$4" "$file"
  sed -e 's/one_apply_eq_self/Module.End.one_apply/g' \
      -e 's/mul_apply_eq_comp/Module.End.mul_apply/g' \
      -e 's/coeff_monomial, Finsupp.single_apply,/coeff_monomial,/g' \
      -e 's/coeff_monomial, Finsupp.single_eq_same,/coeff_monomial, ite_eq_left rfl,/g' \
      "$file" > ".lake/compat/$rel"
}
tau=d91980bdc255e6e50506be147ad9bcb88eb9fcc0
port TauCetiProject/TauCeti "$tau" TauCeti/Algebra/LinearRecurrence/ExponentialPolynomial.lean \
  674aedc8c5369ba50e95918e30952e9fe8dcc681df44f87bc2c9e3ec0fbefc18
port TauCetiProject/TauCeti "$tau" TauCeti/Algebra/LinearRecurrence/ClosedForm.lean \
  1f8a3a6d5f82e117c94f2054a902e7cca0c07b629ef16386965d71ff58d180f3
port google-deepmind/formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819 \
  PaperLib/Algebra/LinearRecurrence/Basic.lean \
  0d8d8e78c42a2f9358b2c93518201d45a24cf72a4796bb2fcfada9cd054686cf

run_lake build
run_lake env lean -DwarningAsError=true Audit.lean

export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
set -- -v Effective Positive NonCancellation.Skolem PaperLib.Algebra.LinearRecurrence.Basic \
  TauCeti.Algebra.LinearRecurrence OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerBound \
  OAI.NumberTheory.EffectiveVojta.Transfer.JacobianTransfer \
  OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCorrectness
run_lake env leanchecker "$@"
if [ -n "${LEAN4LEAN:-}" ]; then
  run_lake env "$LEAN4LEAN" "$@"
fi
