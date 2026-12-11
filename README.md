# Integer Factorization

**Finite rank obstructions for St16.** The paper defines the 119-dimensional projected dictionary, explains the checksum-matched 45,016-mask table and 92,343-pair compatibility test, exhibits a lift attaining gap rank 111, and gives the formal Plücker exclusion over fields of characteristic two. [Read the PDF](st16-finite-obstructions.pdf) · [LaTeX](st16-finite-obstructions.tex).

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

## The complete saved St16 mask table and compatibility test

[Mask table, verifier and format](st16-section319-recovered.zip) · [Compatible-pair checker, measured rank histogram and attaining witness](st16-section319-join.zip) · [The 480 input tensors](st16-480-tensors.zip).

The recovered stream contains 45,016 sorted nonzero 119-bit masks. Its 765,272 bytes reproduce the SHA-256 fingerprint in the historical record: `50910254511b3f22d26065b4f713762565d361862bfc61ea1af46368aff5cbd4`. The verifier calculates each listed rank from the tensors and checks all 25 histogram bins.

The compatible-pair replay found 29,153 shared quotient keys and 92,343 ordered pairs. The minimum full gap rank was **111**, attained by two pairs. The archive supplies a 480-bit coefficient lift; its physical ranks are 145 and 146. A direct rank calculation from the original tensors also reproduces the witness. The minimum is over the recovered lists. Exhaustion of all possible low-rank masks still relies on the historical enumeration, whose 67,108,863 fibres were not rerun. This updates the missing-table status in the earlier rank-and-carry notes.

## A formal Plücker certificate over fields of characteristic two

[Explicit 1,491-relation identity, input coordinates, verifier and derivation](st16-plucker-certificate.zip). On ten coordinate addresses the selected Plücker quadrics sum to the polynomial x₀² after substitution of the full St16 parameterization. The verification retains the formal square coefficients. Setting x₀ = 1 excludes a decomposable four-form in the specified affine coset over every extension field of characteristic two. This is an independently derived certificate for the recorded obstruction. The support of the earlier 3,773-relation certificate was not recovered.

These are finite St16 calculations. They establish neither a general factoring complexity bound nor a factoring algorithm.
