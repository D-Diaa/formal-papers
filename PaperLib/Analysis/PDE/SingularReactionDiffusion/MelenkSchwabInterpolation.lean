/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.CurvilinearSBL

import PaperLib.Meta.Megatheorem

/-!
# Melenk--Schwab Curvilinear Spectral Boundary Layer $W^{1,\infty}$ Approximation

States the canonical curvilinear Spectral Boundary Layer ($hp$-FEM) polynomial interpolation and
pullback decomposition pillar of J. M. Melenk and C. Schwab (1998, *SIAM J. Numer. Anal.*
**35**(4), 1520--1557, Section 3.2 Lemmas 3.6--3.10 and Theorem 3.12; J. M. Melenk, 2002,
*Lecture Notes in Mathematics* **1796**, Springer, Theorem 3.4.8) on admissible real-analytic
curvilinear quadrilateral meshes, together with `@[megatheorem_corollary]` projections:

1. **`PaperLib.PDE.melenkSchwab_curvilinear_sbl_interpolation`**:
   - **Part (a)** (*Global $W^{1,\infty}$ / energy approximation*, Melenk--Schwab 1998,
     Theorem 3.12; Melenk 2002, Theorem 3.4.8): on any admissible curvilinear quadrilateral mesh
     `(M1)`--`(M3)` with real-analytic reaction-diffusion data `(b, f)`, there exist
     `λ₀, λ₁, C, β > 0` such that every smooth classical BVP solution `u` admits a two-regime
     conforming approximant in $\mathcal{S}_0^p(\Delta_{\mathrm{BL}}(\lambda, p))$ with uniform
     pointwise plus `ε`-weighted physical-gradient error bounded by
     $C p^2 (\ln p + 1)^2 e^{-\beta p \lambda}$ whenever $\lambda \in (0, \lambda_0]$ and
     $\lambda p \ge \lambda_1$.
   - **Part (b)** (*Curvilinear pullback smooth and boundary-layer decomposition*, Melenk--Schwab
     1998, Section 3.2, Lemmas 3.6--3.10): every smooth classical BVP solution `u` decomposes on
     $\overline{\Omega}$ as $u = w_\varepsilon + U_\varepsilon^{\mathrm{BL}} + r_\varepsilon$,
     where $U_\varepsilon^{\mathrm{BL}}$ vanishes on all interior elements and on the inner edge
     $x = 1$ of every boundary element, $w_\varepsilon \circ M_i$ satisfies
     $\varepsilon$-uniform Cauchy factorial bounds on $[0, 1]^2$,
     $v_k := U_\varepsilon^{\mathrm{BL}} \circ M_k$ satisfies stretched analyticity and
     exponential decay at an existential rate $\kappa \in (0, 1]$ on $[0, 1]^2$, and
     $|r_\varepsilon| + |\nabla r_\varepsilon| \le C_r e^{-\gamma_r / \varepsilon}$ on
     $\overline{\Omega}$ with $r_\varepsilon = 0$ on $\partial\Omega$.
2. **`PaperLib.PDE.melenkSchwab_curvilinear_w1inf_approx`** and
   **`PaperLib.PDE.melenkSchwab_curvilinear_pullback_decomposition`**: `@[megatheorem_corollary]`
   interfaces separating the global $W^{1,\infty}$ interpolation bound and the curvilinear pullback
   decomposition.

## Main definitions

* `PaperLib.PDE.sblElemW1InfErrBound`: uniform pointwise plus `ε`-weighted physical-gradient
  error bound on a reference subset for a curvilinear element map.
* `PaperLib.PDE.HasCurvilinearSBLW1InfApprox`: global $W^{1,\infty}$ / energy two-regime SBL
  interpolation property (Melenk--Schwab 1998, Theorem 3.12).
* `PaperLib.PDE.HasCurvilinearPullbackDecomp`: curvilinear pullback smooth and boundary-layer
  decomposition property (Melenk--Schwab 1998, Section 3.2, Lemmas 3.6--3.10).

## Main results

* `PaperLib.PDE.sblElemW1InfErrBound_empty`, `PaperLib.PDE.sblElemW1InfErrBound.mono`,
  `PaperLib.PDE.sblElemW1InfErrBound_zero`, `PaperLib.PDE.sblElemW1InfErrBound.abs_sub_le`
* `PaperLib.PDE.melenkSchwab_curvilinear_sbl_interpolation`
* `PaperLib.PDE.melenkSchwab_curvilinear_w1inf_approx`
* `PaperLib.PDE.melenkSchwab_curvilinear_pullback_decomposition`

## References

* J. M. Melenk and C. Schwab (1998), *hp FEM for reaction-diffusion equations I: Robust
  exponential convergence*, *SIAM J. Numer. Anal.* **35**, no. 4, 1520--1557, Section 3.2
  (Lemmas 3.6--3.10) and Theorem 3.12, DOI `10.1137/s0036142997317602`.
* J. M. Melenk (2002), *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics **1796**, Springer-Verlag, Berlin, Theorem 3.4.8, ISBN `978-3-540-44201-1`,
  DOI `10.1007/b84212`.

## Tags

singular perturbation, reaction-diffusion, hp-FEM, spectral boundary layer, curvilinear mesh
-/

public section

noncomputable section

namespace PaperLib.PDE

open Set
open scoped ContDiff

/-- Pointwise plus $\varepsilon$-weighted physical-gradient $W^{1,\infty}$ approximation bound
$\|(u \circ M) - q\|_{L^\infty(S)} + \varepsilon \|(D M)^{-T} \nabla_{\mathrm{ref}}(u \circ M
- q)\|_{L^\infty(S)} \le B$ on a reference subset $S \subseteq [0, 1]^2$. -/
@[expose]
def sblElemW1InfErrBound (M : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ)
    (q : MvPolynomial (Fin 2) ℝ) (ε B : ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ pt ∈ S,
    let g := planarInvJacGrad (planarJacMatrix M pt)⁻¹
      (planarPartialX (u ∘ M) pt.1 pt.2 - evalBivarPoly (bivarPDerivX q) pt.1 pt.2)
      (planarPartialY (u ∘ M) pt.1 pt.2 - evalBivarPoly (bivarPDerivY q) pt.1 pt.2)
    |(u ∘ M) pt - evalBivarPoly q pt.1 pt.2| + ε * Real.sqrt (g.1 ^ 2 + g.2 ^ 2) ≤ B

/-- Vacuous elementwise $W^{1,\infty}$ bound on the empty reference set. -/
@[simp]
theorem sblElemW1InfErrBound_empty (M : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ → ℝ)
    (q : MvPolynomial (Fin 2) ℝ) (ε B : ℝ) :
    sblElemW1InfErrBound M u q ε B ∅ := by
  simp [sblElemW1InfErrBound]

/-- Monotonicity of `sblElemW1InfErrBound` in the error threshold and subset inclusion. -/
@[gcongr]
theorem sblElemW1InfErrBound.mono {M : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ}
    {q : MvPolynomial (Fin 2) ℝ} {ε B₁ B₂ : ℝ} {S₁ S₂ : Set (ℝ × ℝ)}
    (hB : B₁ ≤ B₂) (hS : S₂ ⊆ S₁) (h : sblElemW1InfErrBound M u q ε B₁ S₁) :
    sblElemW1InfErrBound M u q ε B₂ S₂ :=
  fun pt hpt ↦ (h pt (hS hpt)).trans hB

/-- Zero function and zero polynomial satisfy `sblElemW1InfErrBound` for any nonnegative bound. -/
theorem sblElemW1InfErrBound_zero (M : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (S : Set (ℝ × ℝ)) :
    sblElemW1InfErrBound M 0 0 ε B S := by
  intro pt _
  have hx : planarPartialX (0 : ℝ × ℝ → ℝ) pt.1 pt.2 = 0 := by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) pt.1 = 0
    simp
  have hy : planarPartialY (0 : ℝ × ℝ → ℝ) pt.1 pt.2 = 0 := by
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) pt.2 = 0
    simp
  simpa [sblElemW1InfErrBound, hx, hy] using hB

/-- Pointwise $L^\infty$ bound extracted from `sblElemW1InfErrBound` when `0 ≤ ε`. -/
theorem sblElemW1InfErrBound.abs_sub_le {M : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ}
    {q : MvPolynomial (Fin 2) ℝ} {ε B : ℝ} {S : Set (ℝ × ℝ)} (hε : 0 ≤ ε)
    (h : sblElemW1InfErrBound M u q ε B S) {pt : ℝ × ℝ} (hpt : pt ∈ S) :
    |(u ∘ M) pt - evalBivarPoly q pt.1 pt.2| ≤ B :=
  le_trans (le_add_of_nonneg_right (mul_nonneg hε (Real.sqrt_nonneg _))) (h pt hpt)

/-- Two-regime conforming Spectral Boundary Layer $W^{1,\infty}$ approximation property on a
curvilinear quadrilateral mesh `(M_i)` for reaction-diffusion data `(b, f)`. -/
@[expose]
def HasCurvilinearSBLW1InfApprox {n n_int : ℕ} (Ω : Set (ℝ × ℝ))
    (elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ) (b f : ℝ × ℝ → ℝ) : Prop :=
  ∃ lam₀ > 0, ∃ lam₁ > 0, ∃ C > 0, ∃ β > 0,
    ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p : ℕ, 1 ≤ p →
      ∀ lam ∈ Ioc (0 : ℝ) lam₀, lam₁ ≤ lam * (p : ℝ) →
      ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
        SatisfiesReactionDiffusionBVP2D Ω ε b f u →
        ∃ (qNeed qReg : Fin n → MvPolynomial (Fin 2) ℝ)
          (qInt : Fin n_int → MvPolynomial (Fin 2) ℝ) (u_h : ℝ × ℝ → ℝ),
          IsConformingSBLZeroRep2D elemMap lam p ε qNeed qReg qInt u_h ∧
          let ξ := sblSplitCoord lam p ε
          let B := C * (p : ℝ) ^ 2 * (Real.log (p : ℝ) + 1) ^ 2 *
            Real.exp (-β * (p : ℝ) * lam)
          (∀ k : Fin n, sblElemW1InfErrBound (elemMap (Fin.castAdd n_int k)) u (qNeed k) ε B
            (Icc (0 : ℝ) ξ ×ˢ Icc (0 : ℝ) 1)) ∧
          (∀ k : Fin n, sblElemW1InfErrBound (elemMap (Fin.castAdd n_int k)) u (qReg k) ε B
            (Icc ξ 1 ×ˢ Icc (0 : ℝ) 1)) ∧
          (∀ j : Fin n_int, sblElemW1InfErrBound (elemMap (Fin.natAdd n j)) u (qInt j) ε B
            refUnitSquare2D)

/-- Curvilinear pullback smooth, stretched-analytic boundary-layer, and exponentially small
Dirichlet remainder decomposition property on a curvilinear quadrilateral mesh `(M_i)` for
reaction-diffusion data `(b, f)`. -/
@[expose]
def HasCurvilinearPullbackDecomp {n n_int : ℕ} (Ω : Set (ℝ × ℝ))
    (elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ) (b f : ℝ × ℝ → ℝ) : Prop :=
  ∃ d₀ ∈ Ioc (0 : ℝ) 1, ∃ κ ∈ Ioc (0 : ℝ) 1,
    ∃ C_w > 0, ∃ γ_w > 0, ∃ C_v > 0, ∃ γ_v > 0, ∃ C_r > 0, ∃ γ_r > 0,
    ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u → SatisfiesReactionDiffusionBVP2D Ω ε b f u →
      ∃ w_ε UBL_ε r_ε : ℝ × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) w_ε ∧ ContDiff ℝ (⊤ : ℕ∞) UBL_ε ∧ ContDiff ℝ (⊤ : ℕ∞) r_ε ∧
        (∀ x ∈ closure Ω, u x = w_ε x + UBL_ε x + r_ε x) ∧
        SatisfiesPlanarDirichletBC Ω r_ε ∧
        (∀ j : Fin n_int, ∀ pt ∈ refUnitSquare2D,
          UBL_ε (elemMap (Fin.natAdd n j) pt) = 0) ∧
        (∀ k : Fin n, ∀ y ∈ Icc (0 : ℝ) 1,
          UBL_ε (elemMap (Fin.castAdd n_int k) (1, y)) = 0) ∧
        (∀ i : Fin (n + n_int), ∀ α₁ α₂ : ℕ, ∀ pt ∈ refUnitSquare2D,
          |planarIteratedPartial α₁ α₂ (w_ε ∘ elemMap i) pt.1 pt.2| ≤
            C_w * γ_w ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
        (∀ k : Fin n,
          let v_k : ℝ × ℝ → ℝ := UBL_ε ∘ elemMap (Fin.castAdd n_int k)
          (∀ ξ ∈ Ioo (0 : ℝ) d₀, ∀ α₁ α₂ : ℕ, ∀ pt ∈ refUnitSquare2D,
            |planarIteratedPartial α₁ α₂ (fun q : ℝ × ℝ ↦ v_k (q.1 * ξ, q.2)) pt.1 pt.2| ≤
              C_v * γ_v ^ (α₁ + α₂) *
                max (((α₁ + α₂ : ℕ) : ℝ) + 1) (ξ / ε) ^ (α₁ + α₂)) ∧
          (∀ pt ∈ refUnitSquare2D,
            |v_k pt| ≤ C_v * Real.exp (-κ * pt.1 / ε) ∧
            Real.sqrt ((planarPartialX v_k pt.1 pt.2) ^ 2 +
              (planarPartialY v_k pt.1 pt.2) ^ 2) ≤
              C_v * ε⁻¹ * Real.exp (-κ * pt.1 / ε))) ∧
        (∀ x ∈ closure Ω,
          |r_ε x| + Real.sqrt ((planarPartialX r_ε x.1 x.2) ^ 2 +
            (planarPartialY r_ε x.1 x.2) ^ 2) ≤ C_r * Real.exp (-γ_r / ε))

/-- **Melenk--Schwab curvilinear Spectral Boundary Layer $W^{1,\infty}$ interpolation and pullback
decomposition** (J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust
exponential convergence*, *SIAM J. Numer. Anal.* **35** (1998), no. 4, 1520--1557, Section 3.2,
Lemmas 3.6--3.10 and Theorem 3.12, DOI `10.1137/s0036142997317602`; J. M. Melenk, *hp-Finite
Element Methods for Singular Perturbations*, Lecture Notes in Mathematics, vol. 1796, Springer,
2002, Theorem 3.4.8, ISBN `978-3-540-44201-1`, DOI `10.1007/b84212`). -/
megatheorem melenkSchwab_curvilinear_sbl_interpolation
    {n n_int : ℕ} {Ω : Set (ℝ × ℝ)} {elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ}
    (hmesh : IsAdmissibleCurvilinearQuadMesh2D n n_int Ω elemMap)
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f) :
    HasCurvilinearSBLW1InfApprox Ω elemMap b f ∧
      HasCurvilinearPullbackDecomp Ω elemMap b f

/-- **Global $W^{1,\infty}$ / energy approximation on curvilinear SBL meshes**: on any admissible
curvilinear quadrilateral mesh with real-analytic reaction-diffusion data $(b, f)$, every smooth
classical BVP solution admits a two-regime conforming SBL approximant achieving exponential decay in
$L^\infty + \varepsilon W^{1,\infty}$ (Melenk--Schwab 1998, Theorem 3.12,
DOI `10.1137/s0036142997317602`; Melenk 2002, Theorem 3.4.8, DOI `10.1007/b84212`). -/
@[megatheorem_corollary]
theorem melenkSchwab_curvilinear_w1inf_approx
    {n n_int : ℕ} {Ω : Set (ℝ × ℝ)} {elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ}
    (hmesh : IsAdmissibleCurvilinearQuadMesh2D n n_int Ω elemMap)
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f) :
    HasCurvilinearSBLW1InfApprox Ω elemMap b f :=
  (melenkSchwab_curvilinear_sbl_interpolation hmesh hbf).1

/-- **Curvilinear pullback smooth and boundary-layer decomposition on admissible meshes**: every
smooth classical BVP solution decomposes into a coarse real-analytic part, a boundary-layer part
supported on boundary elements with stretched derivative and decay bounds, and an exponentially
small smooth Dirichlet remainder (Melenk--Schwab 1998, Section 3.2, Lemmas 3.6--3.10,
DOI `10.1137/s0036142997317602`). -/
@[megatheorem_corollary]
theorem melenkSchwab_curvilinear_pullback_decomposition
    {n n_int : ℕ} {Ω : Set (ℝ × ℝ)} {elemMap : Fin (n + n_int) → ℝ × ℝ → ℝ × ℝ}
    (hmesh : IsAdmissibleCurvilinearQuadMesh2D n n_int Ω elemMap)
    {b f : ℝ × ℝ → ℝ} (hbf : IsAnalyticReactionDiffusion2D Ω b f) :
    HasCurvilinearPullbackDecomp Ω elemMap b f :=
  (melenkSchwab_curvilinear_sbl_interpolation hmesh hbf).2

end PaperLib.PDE
