# Statement and literature audit

## Exact statement

The original question asks whether the numerator obtained by moving the poles while retaining the normalized partial-fraction coefficients must be nonconstant. The update asks for a common nonzero real ratio between inverse-normalized coefficients. If \(C_i(S)=\sigma C_i(T)\), the numerator in the first formulation is the nonzero constant \(\sigma^{-1}\). The certified lists have three pairwise distinct negative block real parts, three positive heights in each list, the same indexed real parts and distinct squared poles within each list. [Original question](https://mathoverflow.net/questions/178616)

The LeftToSolve comparison uses the exact inverse-coefficient formula and the same admissibility conditions at \(p=6,m=3\). The source audited for this comparison is pinned to commit `e8c17d4f4cc0c658d7a01f050a63b1711bdb75ee`. The problem statement's SHA-256 is `cc52f51e1f021bcd3fdda097671b6b206a074c030319b3ff6916f234ad1c4ba2`. [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/e8c17d4f4cc0c658d7a01f050a63b1711bdb75ee/statements/mo-178616.lean)

## Literature comparison

Francis Y. Chin's 1977 paper studies algorithms for expanding and reconstructing rational-function representations. Its publisher abstract gives operation counts in terms of pole number and multiplicity. This is relevant computational background. An inverse algorithm for known pole locations and coefficients does not give injectivity when the available pole data are only real parts. The audit examined the publisher abstract and metadata. [SIAM article](https://doi.org/10.1137/0206040)

Y. Ma, Y. Yu and Y. Wang's 2014 paper develops recursive algorithms for partial-fraction expansion. It supplies coefficient computation methods given factorization data. Its computational setting does not establish the fixed-real-part uniqueness claim. [Wiley article](https://doi.org/10.1155/2014/895036)

The exact source question, title searches, and searches for the fixed-real-part normalized-coefficient variant did not locate an earlier matching six-pole collision in the materials examined. This is preliminary search evidence. A thorough priority audit and independent human mathematical review are outstanding. Four- and five-pole minimality remains open in the present work.

For the priority search against recent isoresidual-fibration and fixed-point multiplier literature, the exact pinned source, and the competing PR check, see the [expanded prior-art and eligibility audit](verification/ELIGIBILITY_AND_PRIOR_ART.md).
