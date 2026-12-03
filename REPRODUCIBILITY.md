# Reproducibility

Run the following commands from the repository root with Python 3.10 or later. The scripts use only the standard library. Run Python with assertions enabled, as in the commands below.

    python3 certificate/replay_direct_multiplier.py
    python3 certificate/mo178616_certificate.py
    python3 certificate/review_sparse_polynomials.py
    python3 certificate/family_certificate.py

The first program solves for the ratio as a sixth coordinate and checks rational derivative bounds from products of affine factors. The second reconstructs the five-height system using polynomial ratios and interval differentiation. The third independently expands the five-height system into sparse polynomials and evaluates its derivative on the whole box. The fourth extends the five-height certificate uniformly to a three-parameter rational box. The Python programs verify finite rational inequalities. The [manuscript](manuscript/main.pdf) proves existence from those inequalities using contraction on a closed box.

The optional bounded lower-pole investigation uses these commands.

    python3 certificate/exact_moment_search.py 40 p4
    python3 certificate/exact_moment_search.py 15 real5
    python3 certificate/exact_moment_search.py 11 real6

No witness was found in these finite searches. The primitive first pole configurations are bounded in integer coordinates up to positive dilation. The search does not exhaust arbitrary real or rational starts.

Compile the PDF with Tectonic, with the usual TeX packages available in its bundle.

    tectonic --outdir manuscript manuscript/main.tex

## Lean verification

The Palomar module project pins Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The exact Left to Solve artifact was separately checked on Lean 4.33.1.

```sh
cd lean
lake exe cache get
lake build Solution Challenge
```

The public comparison target is `MO178616Proof.six_pole_disproof` in
`comparator.json`. The challenge states the common target. The solution uses
the exact bound evaluator, the closed-ball contraction, and the coefficient
bridge, with no extra axioms. The platform-specific combined file imports the
upstream statement. To replay the Left to Solve verifier, place the combined
file at `proofs/mo-178616.lean` in the upstream checkout and run
`tools/check.sh` with the Formal Conjectures pin specified in
`verification/ELIGIBILITY_AND_PRIOR_ART.md`.
