# Six-pole partial-fraction counterexample

Two distinct configurations of six conjugate-paired pole parameters in the open left half-plane have identical corresponding real parts and proportional normalized partial-fraction coefficients. This answers [Dunham's MathOverflow question](https://mathoverflow.net/questions/178616) in both its original and updated formulations.

The witness is defined by a rational box and a contraction proof. Exact arithmetic verifies the certificate. A second certificate gives a three-parameter family of collisions after fixing the overall scale. Collisions require at least four poles, and the four- and five-pole cases remain open in this work.

- [Manuscript PDF](manuscript/main.pdf) and [LaTeX source](manuscript/main.tex)
- [Reproducibility instructions](REPRODUCIBILITY.md) and [verification logs](verification/)
- [Statement and literature audit](LITERATURE_AUDIT.md)
- [Pinned Lean proof](lefttosolve/proofs/mo-178616.lean.txt) and [official local checker verdict](verification/LEFT_TO_SOLVE_CHECK.json)
- [Platform submission drafts](submission/) and [AI contributions](AI_CONTRIBUTIONS.md)

The local Left to Solve checker accepted the pinned submission artifact. The standalone Lean 4.36.0 project in `lean/` proves the same result for Palomar preflight. Independent human mathematical review and scholarly priority assessment are pending.
