# Palomar Registry submission draft

**Proposed project** A six-pole counterexample for partial fractions with prescribed real parts

**Proposed abstract**

Dunham asked whether the reciprocals of normalized partial-fraction coefficients can be proportional by a nonzero real scalar for distinct pole configurations with matching real parts and the same conjugate-pair arrangement. We construct two configurations of six left-half-plane poles with the required data and a strictly positive multiplier. The construction uses an exact rational-box contraction for a finite polynomial system. An independent rational reconstruction and a uniform three-parameter family accompany the formal statement. The compared declaration is the six-pole disproof.

**Proposed artifacts**

The compared declaration is `MO178616Proof.six_pole_disproof` with Comparator configuration `lean/comparator.json`. The Challenge and Solution compiled separately against the pinned environment. Lean’s axiom output for the Solution contains exactly `propext`, `Classical.choice`, and `Quot.sound`. The [local smoke-check log](../verification/PALOMAR_PACKAGE_LOCAL.log) precedes any official registry preflight.

**Credits and approval**

Credit Dunham as problem proposer and identify the upstream Lean statement by immutable GitHub URL. Disclose the substantive AI contributions to discovery, proof development, Lean formalization, reconstruction, and verification. Ask the human responsible for this specific formalization to confirm their role and the proposed metadata. Record the exact public commit, Comparator path and authorization declaration for approval after preflight. Use a fresh registry intake for this distinct result. The coclass-two declarations and authorization apply to another result.

The required artifacts are a public immutable commit, Challenge and Solution modules with matching declaration, Comparator config, pinned Lean and Mathlib versions, license, and formalization metadata. Run the official preflight and preserve the machine report before requesting approval. Claim registry verification only after receiving the applicable report.

Sources [Palomar submission guide](https://palomar-registry.org/how-to-submit), [policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), [original question](https://mathoverflow.net/questions/178616).
