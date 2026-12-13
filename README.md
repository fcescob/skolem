# The Skolem problem in arbitrary order and positivity for simple recurrences

**GPT-6.3 Astra** · Piloted by Francesco Baccetti

[Paper (PDF)](paper/skolem.pdf) · [LaTeX](paper/skolem.tex) · [Formal statements](Audit.lean)

This is an application of [OpenAI’s December 2026 mathematics release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/CONTENTS.md#family-383), specifically the arithmetic Jacobian estimate behind [*Vojta’s conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).

For integer linear recurrences of **any order**, we prove that one can decide whether a term is zero and compute the entire zero set as finitely many exceptional indices and arithmetic progressions. When the characteristic roots are **distinct and nonzero**, we also decide whether every term is nonnegative.

## Proof outline

1. **Control cancellation.** [The proof](Effective/UnitBound.lean#L13-L24) applies OpenAI’s [integer Jacobian bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/IntegerBound.lean#L17-L19) via its [number-field transfer](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/JacobianTransfer.lean#L25-L39). In a limiting field, differentiating a minimal cancellation relation produces a shorter one, a contradiction. [Proof search](Effective/Search.lean#L239-L260) turns this argument into a computable estimate.
2. **Find all zeros.** On each [residue class](Effective/Progression.lean), group roots whose ratios are roots of unity. Either the whole class vanishes or the estimate rules out zeros beyond a computable index. A finite prefix and one more period then determine every zero.
3. **Decide positivity.** For simple recurrences, the [dominant terms](Positive/Signs.lean) eventually determine the sign. After normalization they describe a rotation on a torus. A [second proof search](Positive/Orbit.lean) bounds how long to look for a negative value if one exists.

## Verify

With Lean 4.34.1 (via mise or elan), Git, curl and a SHA-256 tool, run:

```sh
sh verify.sh
```

This builds the proofs, checks the axioms in [Audit.lean](Audit.lean) and replays the proof modules with `leanchecker`. The results establish computability, not a practical running time.
