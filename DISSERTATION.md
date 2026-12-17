# The Lowest Eigenvalue of Sierpiński-Gasket Graph Laplacians: Schur Recursion, Convergence and a Quadratic Root-Shift Law

## Research dissertation

**Author:** Evgeny Zaprudnov  
**Research group:** RFT-SIRM  
**Version:** 1.0  
**Date:** 17 December 2026

---

## Abstract

This dissertation studies the signless Laplacian Q = D + A of the finite Sierpiński-gasket graphs and its signed realization, which is obtained from Q by a diagonal gauge transformation. Eliminating the interior vertices reduces the spectral problem at the bottom of the spectrum to a recursion for two rational functions of the spectral parameter. For every level N ≥ 6 the least eigenvalue λ_N is the unique root of an explicit characteristic in a rational interval of width 2·10⁻³⁶. The sequence λ_N increases to a limit λ_∞ in that interval, and its increments obey an exact quadratic asymptotic law. These statements are formalized in Lean 4. Numerical values, finite-level moment computations and an exploratory application are reported separately and are not part of the theorems.

**Keywords:** Sierpiński gasket; signless Laplacian; Schur complement; spectral recursion; least eigenvalue; signed graphs; Lean 4.

---

## 1. Scope and status of the results

| Statement | Status |
|---|---|
| The signed and signless matrices are conjugate and have the same spectrum | Lean theorem |
| Every real eigenvalue of the signed matrix is at least 1, at every level | Lean theorem |
| For N ≥ 6 the least eigenvalue is the root selected by the Schur recursion | Lean theorem |
| λ_N converges to a limit in [L, U] | Lean theorem |
| δ_{n+1}/δ_n² tends to −A_∞/(2λ_∞) | Lean theorem |
| Decimal expansions of λ_N and of the limiting ratio | Numerical |
| Tenth-moment recurrence for a signed-flux representative | Exact finite computations, no all-level proof |
| Selection of mass indices and physical interpretation | Not established |

No closed form for λ_∞ is claimed, and no identification with an operator defined outside this repository.

## 2. The graphs and the operators

The level-0 graph is a triangle. Level m + 1 consists of three translates of level m, glued pairwise at corner points. The level-m graph has 3^m triangular faces, 3^(m+1) edges and (3^(m+1) + 3)/2 vertices. In the Lean development a vertex is a pair (i, j) of natural numbers, and the faces are generated recursively from words in three letters.

Let D be the degree matrix and A the adjacency matrix. The **signless Laplacian** is

```math
Q_N = D_N + A_N,
\qquad
\langle x, Q_N x\rangle = \sum_{uv\in E_N} (x_u+x_v)^2 .
```

Let G_N be the diagonal matrix with entries (−1)^j at the vertex (i, j). The **signed matrix** is

```math
H_N = G_N\, Q_N\, G_N .
```

It has the same diagonal as Q_N; the entry of an edge uv is (−1)^(j_u + j_v). Since G_N² = I, the two matrices have the same spectrum (**sgSignedLaplacianMatrix_eq_gauge_conj**). Every eigenvalue satisfies

```math
\mu \ge 1
```

at every level (**sgSignedLaplacianMatrix_eigenvalue_ge_one**).

## 3. The boundary response and its recursion

### 3.1 Elimination of the interior

Fix a real number λ. Solving (Q_N − λ)x = 0 at all vertices except the three corners expresses the remaining three equations through the corner values z. By the symmetry of the triangle this boundary response has the form

```math
(\text{flux})_c = a_N(\lambda)\, z_c + b_N(\lambda) \sum_{c'\ne c} z_{c'} .
```

At level 0 one has a_0 = 2 − λ and b_0 = 1.

### 3.2 One gluing step

Three copies of level N are glued at three midpoints. Each midpoint belongs to two copies, and the spectral term −λ must be counted once. The block of the three midpoints therefore equals

```math
(2a+\lambda)\,I + b\,(J-I),
```

where J is the all-ones matrix. Its eigenvalues are c = 2a + λ − b, with multiplicity two, and c + 3b. Eliminating the midpoints gives

```math
a' = a-\frac{2b^2\,(c+b)}{c\,(c+3b)},
\qquad
b' = -\,\frac{b^2\,(c-b)}{c\,(c+3b)},
\qquad
c = 2a+\lambda-b .
```

The theorem **sgCornerResponse_trajectory_bootstrap** states that for λ in [L, U] these scalar iterates are the boundary response of the actual recursively assembled matrices, at every level.

### 3.3 The characteristic of the constant channel

Put

```math
F_N(\lambda) = a_N(\lambda) + 2\,b_N(\lambda).
```

If F_N(λ) = 0, the constant corner vector has zero flux, so its interior extension is an eigenvector of Q_N with eigenvalue λ. At such a point one step of the recursion gives

```math
F_{N+1}(\lambda) = -\,\frac{2b_N\,(c_N+5b_N)}{c_N+3b_N}.
```

## 4. The least eigenvalue and its limit

Define the exact rationals

```math
L=\frac{1309128920280813421888623088170810187}{10^{36}},
\qquad
U=\frac{1309128920280813421888623088170810189}{10^{36}} .
```

**Theorem 4.1.** For every N ≥ 6:

1. F_N has exactly one root λ_N in [L, U];
2. λ_N is the least eigenvalue of Q_N, and therefore of H_N.

**Theorem 4.2.** The sequence λ_N is strictly increasing and converges to a number λ_∞ in [L, U], which is a root of the limit of the characteristics F_N.

Lean declarations: **schurBootstrapA1Root_unique**, **sgChosenRoot_isLeast**, **schurBootstrapA1AtLevel_rootSequence_strictMono**, **sgLeastEigenvalue_converges**, **sgSignedLeastEigenvalue_converges**, **schurBootstrapA1AtLevel_rootLimit_is_root**.

Existence of a root in the interval and its identification with the bottom of the spectrum use exact rational bounds at level 6, propagation of these bounds through the recursion, and a positivity (inertia) argument for the eliminated blocks.

## 5. The quadratic root-shift law

Let F be the limit of F_N, and G the limit of the derivatives of F_N with respect to λ. On the open interval (L, U) Lean proves that F′ = G and that G is differentiable (**schurBootstrapA1AtLevel_limit_second_order_regularity**). On [L, U] one has G(λ) < −1/2 (**schurDerivativeDiagonal_limit_lt_neg_half**).

For n ≥ 0 write

```math
\lambda_n' = \lambda_{6+n},
\qquad
\delta_n = \lambda_{n+1}'-\lambda_n',
\qquad
A_\infty = G(\lambda_\infty).
```

**Theorem 5.1.**

```math
\boxed{
\lim_{n\to\infty}\frac{\delta_{n+1}}{\delta_n^{2}}
= -\,\frac{A_\infty}{2\,\lambda_\infty}
}
```

Lean declaration: **schurBootstrapA1AtLevel_rootSequence_quadratic_shift_tendsto**.

By the bound on G and λ_∞ ≤ U the limit is positive. The increments are therefore squared, up to a bounded factor, at each new level.

**Heuristic picture.** The coupling b_N is very small on [L, U], and the recursion for b is quadratic in b. The distance from λ_N to the next root is governed by F_{N+1}(λ_N), which is of the order of b_N. Squaring of b then appears as squaring of the increments. This paragraph explains the mechanism and is not part of the proof.

## 6. Numerical observations

These values are reproducible computations and not certified digits of the limit.

- The least eigenvalue of the level-9 graph agrees with λ_∞ to all digits permitted by the enclosure; its computed decimal begins 1.3091289202808134.
- The ratios δ_{n+1}/δ_n² computed at higher levels are approximately 0.49395.

The record is in **computational/spectral_gap_theta_2pi/PRECISION_RECORD.md**.

## 7. A separate operator: tenth moments of a signed flux

This section concerns L_m = D_m − A_{s,m}, where the signs are one fixed GF(2) solution of prescribed parities around the holes of the gasket. This operator differs from H_N of Section 2, and the results depend on the chosen representative. Set

```math
\Delta^{(10)}_m=\mathrm{Tr}\,L_{\pi,m}^{10}-\mathrm{Tr}\,L_{0,m}^{10}.
```

Exact integer computations for m ≤ 10 give Δ_m − 3Δ_{m−1} = 12,387,360 for 4 ≤ m ≤ 10. For masks that vary the generations, one correction polynomial fits all 1,008 transitions from level 3 to level 9. Neither relation is proved for all levels, and neither is formalized in Lean. Details are in **docs/higher-moments-z2.md**.

## 8. The exploratory application

An earlier branch of the project asked whether spectral constructions on the gasket could select the integer labels used in a mass-fit model. The protocols, null ensembles and their limitations are preserved in **docs/selection-protocol.md** and **docs/protocol-ledger.md**. No independent selection rule was established. No statement of Sections 2 to 5 depends on this application, and they provide no evidence for it.

## 9. Formalization and reproducibility

The spectral theorems are in **PhiGenesis/SpectralGap/**, 24 Lean source files with about 20,000 lines. The sources under **PhiGenesis/** contain no `sorry`, `admit`, `native_decide` or project-specific `axiom`. The toolchain and Mathlib revision are pinned by the repository, and the build is run by its Lean workflow.

```bash
lake build
```

| Step | Module |
|---|---|
| Gasket, faces and matrices | **RecursiveSierpinskiFaces**, **SignedLaplacianMatrix** |
| Schur algebra and gluing | **SchurGlueAlgebra**, **SchurSlots**, **SchurGlueRows** |
| Boundary response | **SchurBridge**, **SchurCornerResponse**, **SchurCornerTrajectory** |
| Bounds and inertia | **SchurBoundary**, **SchurSpectralBounds**, **SchurInertiaStep**, **SchurLambdaMin** |
| Least eigenvalue and transfer | **SchurEigenvalue**, **SchurSignedTransfer** |
| Derivatives and the quadratic law | **SchurDerivTrajectory**, **SchurDerivativeBounds**, **SchurDerivativeConvergence** |

## 10. Open questions

1. An effective bound for |δ_{n+1}/δ_n² − c| at finite n, where c is the limit of Theorem 5.1.
2. A sharper certified enclosure, or an analytic characterization, of λ_∞ and c.
3. The complete exceptional set of spectral decimation for this corner convention.
4. An exact identification with the external operator denoted θ = 2π.
5. A proof of the tenth-moment recurrence of Section 7 for all levels.

## 11. Conclusion

The bottom of the spectrum of this family of gasket operators is described exactly: a two-component rational recursion selects the least eigenvalue at every level from six on, the eigenvalues increase to a limit enclosed to within 2·10⁻³⁶, and the approach is quadratic with an explicit coefficient expressed through the limiting derivative. The remaining questions concern effective and analytic descriptions of these constants.

## Relation to the other parts of the programme

This work is one of the four repositories listed in the README. The operators of **Evgeny-Theorem** carry SU(2) connections and are different objects. No result here is used there, and no result there is used here.

## References

1. M. Fukushima and T. Shima, *On a spectral analysis for the Sierpinski gasket*, Potential Analysis 1 (1992), 1–35.
2. R. Rammal and G. Toulouse, *Random walks on fractal structures and percolation clusters*, Journal de Physique Lettres 44 (1983), 13–22.
3. [Phi-Genesis repository](https://github.com/RFT-SIRM/Phi-Genesis).

## Use of AI tools

The research was carried out within the author’s RFT–SIRM framework. General-purpose large language model assistants were used during development as aids for writing code, for proof engineering in Lean, and for drafting and editing text. The validity of every Lean proof is checked by the Lean kernel; the author reviewed the results and takes full responsibility for the content of this document.
