# Integer Factorization

**Binary images and combined operators on the middle Johnson scheme.** The paper gives an explicit description of the images and binary ranks of shifted-binomial intersection matrices. Two counterexamples show which conclusions for one matrix fail for a sum or a pair. No faster integer-factorization algorithm follows from these matrix results. The manuscript identifies the outstanding historical comparisons.

[Manuscript](middle-johnson-rank-release.pdf) · [Editable LaTeX](middle-johnson-rank-release.tex) · [Exact finite checks](middle-johnson-rank-checks.py)

**Two-cut rank obstructions for crossing tensors on binary and cyclic groups.** For binary labels, the paper proves a lower bound on the sum of the geometric means of two matrix ranks over every translation-invariant XOR decomposition. For odd prime-power labels it relates the number of Fourier defects to the rank of the matrix defining the crossing. A further theorem bounds both complete cuts when even cyclic kernels have a common period. These results exclude a family of proposed constructions for factoring.

[Manuscript](crossing-obstructions.pdf) · [Editable LaTeX](crossing-obstructions.tex) · [Exact finite checks](crossing-obstruction-checks.py)

**Constructive rank certificates for affine matrix pencils.** A deterministic algorithm finds a base-field point and a lower bound valid over every field extension. For a pencil in $s$ parameters its reported rank is at most $(s+1)^2$ times the certified lower bound. The paper also gives applications to paired tensor ranks. [PDF](affine-minrank.pdf) · [LaTeX](affine-minrank.tex) · [Finite checks](affine-minrank-checks.py).

**Factoring reductions for parity coefficients of unary theta series.** The paper recovers the factors of a semiprime from specified parity coefficients at the same composite index. It bounds the number of queries and the additional computation. The cost of evaluating the requested coefficients remains open. [PDF](factoring-arithmetic.pdf) · [LaTeX](factoring-arithmetic.tex) · [Finite checks](factoring-arithmetic-check.py).

**Rank obstructions for fixed local tensor spaces and bilinear phase observations.** Two rank bounds treat a product of fixed local two-dimensional spaces and a finite-field model with bilinear observations. The first permits coefficients that couple all sites. The application to capped frames states its extra assumptions explicitly. [PDF](local-tensor-rank-obstructions.pdf) · [LaTeX](local-tensor-rank-obstructions.tex) · [Finite checks](local-rank-checks.py).

The [480-tensor St16 table and replay](st16-480-tensors.zip) recover the finite artifact discussed in the affine MinRank paper. The original masks regenerate a 3,932,160-byte table matching the digest recorded in §303, with seven finite rank witnesses. The growing-frame prerequisites of §454 remain conditional.

## Finite rank and carry calculations

[Reproduction programs and mathematical notes](rank-and-carry-checks.zip). The programs recover the two-sided affine comparison for the existing 480 tensors, a separate carrier obstruction, determinant-gcd tests, finite Pfaffian repair tests, and carry-rank checks across 288 matrices. The notes distinguish computed finite obstructions from bounds that still depend on an unrecovered enumeration. No factoring speedup follows from these tests.
