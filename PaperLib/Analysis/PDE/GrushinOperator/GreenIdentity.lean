module

public import PaperLib.Analysis.PDE.GrushinOperator.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Green Identities, Picone's Inequality, Cutoffs, and Liouville Bounds for the Grushin Operator

On `EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)` with degeneracy parameter `0 ≤ s`,
because the degenerate weight `‖x‖ ^ (2 * s)` in `Δ_s = Δ_x + ‖x‖ ^ (2 * s) Δ_y` is independent of
`y` and continuous across `{x = 0}`, Euclidean integration by parts on slices lifts via Fubini's
theorem to exact global Green identities against compactly supported test functions without growth
or decay hypotheses at infinity.

This file proves Green's first and second identities for `Δ_s`, Picone's inequality, the exact
power-test integration-by-parts identity for `u ^ ((1 - q) / 2) * φ` (`q ≠ 0`), smooth rescaled
box and annular cutoff families with uniform `C / R ^ 2` Grushin energy and Laplacian bounds, and
the whole-space nonexistence of bounded `C²` functions satisfying `Δ_s u ≥ ε > 0` when
`0 < N₁ + N₂`.

## Main results

* `PaperLib.PDE.integral_grushinInner_eq_neg_integral_mul_grushinLaplacian`: Green's first identity
  `∫ z, grushinInner s u φ z = -∫ z, φ z * grushinLaplacian s u z`.
* `PaperLib.PDE.integral_grushinLaplacian_mul_eq`: Green's second identity (formal symmetry)
  `∫ z, grushinLaplacian s u z * φ z = ∫ z, u z * grushinLaplacian s φ z`.
* `PaperLib.PDE.integral_neg_div_grushinLaplacian_mul_sq_le`: Picone's inequality
  `∫ z, (-grushinLaplacian s φ z / φ z) * (γ z) ^ 2 ≤ ∫ z, grushinGradSq s γ z` for positive `C²`
  profiles `φ` and compactly supported `C¹` test functions `γ`.
* `PaperLib.PDE.integral_grushinGradSq_rpow_mul_eq`: exact power-test Green identity expanding
  `∫ z, grushinGradSq s (fun w ↦ (u w) ^ ((1 - q) / 2) * φ w) z` for `q ≠ 0`.
* `PaperLib.PDE.exists_grushinBox_cutoff`: smooth Grushin box cutoffs `φ_R(z) = ψ(δ_{R⁻¹}(z))`
  supported in `grushinBox N₁ N₂ s (2 * R)` with `C / R ^ 2` bounds on `|∇_s φ_R|²`,
  `|Δ_s φ_R|`, and `|Δ_s(φ_R²)|`.
* `PaperLib.PDE.exists_grushinAnnulus_cutoff`: smooth Grushin annular cutoffs
  `η_R(z) = χ(δ_{2 / R}(z))` equal to `1` on `grushinBox N₁ N₂ s (2 * R) \ grushinBox N₁ N₂ s R`
  with `R / 2 ≤ grushinGauge s z` on `support η_R` and `|∇_s η_R|² ≤ C / R ^ 2`.
* `PaperLib.PDE.not_exists_bdd_grushinLaplacian_ge_pos`: whole-space nonexistence of bounded `C²`
  functions satisfying `ε ≤ grushinLaplacian s u z` when `0 < N₁ + N₂`, `0 ≤ s`, and `0 < ε`.

## References

* L. D'Ambrosio and S. Lucente, *Nonlinear Liouville theorems for Grushin and Tricomi operators*,
  J. Differential Equations 193 (2003), DOI: `10.1016/s0022-0396(03)00138-4`.
* B. Franchi, C. E. Gutiérrez, and R. L. Wheeden, *Weighted Sobolev-Poincaré inequalities for
  Grushin type operators*, Comm. Partial Differential Equations 19 (1994), DOI:
  `10.1080/03605309408821025`.
* L. D'Ambrosio, *Hardy inequalities related to Grushin type operators*, Proc. Amer. Math. Soc. 132
  (2004), DOI: `10.1090/s0002-9939-03-07232-0`.
* M. Bramanti, *An Invitation to Hypoelliptic Operators and Hörmander's Vector Fields*,
  SpringerBriefs in Mathematics, Springer, Cham, 2014, DOI: `10.1007/978-3-319-02087-7`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Slice compact-support and continuity helpers -/

private theorem hasCompactSupport_fst_slice {N₁ N₂ : ℕ}
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hφ : HasCompactSupport φ) (y : EuclideanSpace ℝ (Fin N₂)) :
    HasCompactSupport (fun x ↦ φ (x, y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.image continuous_fst) ?_
  intro x hx
  exact ⟨(x, y), subset_tsupport φ hx, rfl⟩

private theorem hasCompactSupport_snd_slice {N₁ N₂ : ℕ}
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hφ : HasCompactSupport φ) (x : EuclideanSpace ℝ (Fin N₁)) :
    HasCompactSupport (fun y ↦ φ (x, y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.image continuous_snd) ?_
  intro y hy
  exact ⟨(x, y), subset_tsupport φ hy, rfl⟩

private theorem continuous_laplacian_fst_of_contDiff {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      Δ (fun x ↦ u (x, z.2)) z.1) := by
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hud : Differentiable ℝ u := (hu.of_le one_le_two).differentiable one_ne_zero
  have hu1d : Differentiable ℝ (fderiv ℝ u) := hu1.differentiable one_ne_zero
  let inlL := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N₁)) (EuclideanSpace ℝ (Fin N₂))
  let compInl : ((EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin N₁) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip inlL
  have hfun : (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      Δ (fun x ↦ u (x, z.2)) z.1) =
      fun z ↦ TauCeti.traceL (compInl.comp ((fderiv ℝ (fderiv ℝ u) z).comp inlL)) := by
    funext z
    rw [TauCeti.laplacian_eq_traceL]
    congr 1
    have hf1 : fderiv ℝ (fun x ↦ u (x, z.2)) = fun x ↦ compInl (fderiv ℝ u (x, z.2)) := by
      ext x v
      have hcomp := (hud (x, z.2)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x z.2)
      exact DFunLike.congr_fun hcomp.fderiv v
    have hf2 : HasFDerivAt (fun x ↦ compInl (fderiv ℝ u (x, z.2)))
        (compInl.comp ((fderiv ℝ (fderiv ℝ u) z).comp inlL)) z.1 :=
      compInl.hasFDerivAt.comp z.1
        ((hu1d z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2))
    rw [hf1, hf2.fderiv]
  rw [hfun]
  have hcont := hu1.continuous_fderiv one_ne_zero
  exact TauCeti.traceL.continuous.comp
    (continuous_const.clm_comp (hcont.clm_comp continuous_const))

/-! ### Green's first and second identities -/

/-- **Green's first identity for the Grushin operator.** For `0 ≤ s`, a `C²` function `u`, and a
compactly supported `C¹` function `φ`,
`∫ z, grushinInner s u φ z = -∫ z, φ z * grushinLaplacian s u z`. -/
theorem integral_grushinInner_eq_neg_integral_mul_grushinLaplacian {N₁ N₂ : ℕ} {s : ℝ}
    {u φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ z, grushinInner s u φ z = -∫ z, φ z * grushinLaplacian s u z := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  let A : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ ⟪∇ (fun x ↦ u (x, z.2)) z.1, ∇ (fun x ↦ φ (x, z.2)) z.1⟫_ℝ
  let B : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ ‖z.1‖ ^ (2 * s) * ⟪∇ (fun y ↦ u (z.1, y)) z.2, ∇ (fun y ↦ φ (z.1, y)) z.2⟫_ℝ
  let C : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ φ z * Δ (fun x ↦ u (x, z.2)) z.1
  let D : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ φ z * (‖z.1‖ ^ (2 * s) * Δ (fun y ↦ u (z.1, y)) z.2)
  have hcontA : Continuous A := by
    have hEq : A = fun z ↦ ⟪(grushinGrad 0 u z).1, (grushinGrad 0 φ z).1⟫_ℝ := by
      funext z
      simp [A, grushinGrad_fst]
    rw [hEq]
    exact (continuous_fst.comp (continuous_grushinGrad le_rfl hu1)).inner
      (continuous_fst.comp (continuous_grushinGrad le_rfl hφ))
  have hsuppA : HasCompactSupport A := by
    refine (hasCompactSupport_grushinGrad 0 hφc).mono' fun z hz ↦ ?_
    by_contra hnot
    have h0 : grushinGrad 0 φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
    have h1 : (grushinGrad 0 φ z).1 = 0 := congrArg Prod.fst h0
    rw [grushinGrad_fst] at h1
    rw [Function.mem_support] at hz
    dsimp [A] at hz
    rw [h1, inner_zero_right] at hz
    exact hz rfl
  have hIntA : Integrable A := hcontA.integrable_of_hasCompactSupport hsuppA
  have hIntInner : Integrable (grushinInner s u φ) :=
    (continuous_grushinInner hs hu1 hφ).integrable_of_hasCompactSupport
      (hasCompactSupport_grushinInner_right s u hφc)
  have hB_eq : B = fun z ↦ grushinInner s u φ z - A z := by
    funext z
    simp [B, A, grushinInner_def]
  have hIntB : Integrable B := by
    rw [hB_eq]
    exact hIntInner.sub hIntA
  have hIntC : Integrable C :=
    (hφ.continuous.mul (continuous_laplacian_fst_of_contDiff hu)).integrable_of_hasCompactSupport
      hφc.mul_right
  have hIntProd : Integrable (fun z ↦ φ z * grushinLaplacian s u z) :=
    (hφ.continuous.mul (continuous_grushinLaplacian hs hu)).integrable_of_hasCompactSupport
      hφc.mul_right
  have hD_eq : D = fun z ↦ φ z * grushinLaplacian s u z - C z := by
    funext z
    simp [D, C, grushinLaplacian_def, mul_add]
  have hIntD : Integrable D := by
    rw [hD_eq]
    exact hIntProd.sub hIntC
  have hAC : ∫ z, A z = -∫ z, C z := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hIntA, integral_prod_symm _ hIntC,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have huy : ContDiff ℝ 2 (fun x ↦ u (x, y)) :=
      hu.comp (contDiff_id.prodMk contDiff_const)
    have hφy : ContDiff ℝ 1 (fun x ↦ φ (x, y)) :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    exact TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian huy hφy
      (hasCompactSupport_fst_slice hφc y)
  have hBD : ∫ z, B z = -∫ z, D z := by
    rw [Measure.volume_eq_prod, integral_prod _ hIntB, integral_prod _ hIntD, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hux : ContDiff ℝ 2 (fun y ↦ u (x, y)) :=
      hu.comp (contDiff_const.prodMk contDiff_id)
    have hφx : ContDiff ℝ 1 (fun y ↦ φ (x, y)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
      hux hφx (hasCompactSupport_snd_slice hφc x)
    calc
      ∫ y, B (x, y)
        = ‖x‖ ^ (2 * s) * ∫ y, ⟪∇ (fun y' ↦ u (x, y')) y, ∇ (fun y' ↦ φ (x, y')) y⟫_ℝ := by
          dsimp [B]
          exact integral_const_mul _ _
      _ = ‖x‖ ^ (2 * s) * (-∫ y, φ (x, y) * Δ (fun y' ↦ u (x, y')) y) := by rw [hibp]
      _ = -∫ y, D (x, y) := by
          rw [mul_neg, ← integral_const_mul]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp [D]
          ring
  have hAB_sum : grushinInner s u φ = fun z ↦ A z + B z := by
    funext z
    exact grushinInner_def s u φ z
  have hCD_sum : (fun z ↦ φ z * grushinLaplacian s u z) = fun z ↦ C z + D z := by
    funext z
    simp [C, D, grushinLaplacian_def, mul_add]
  rw [hAB_sum, hCD_sum, integral_add hIntA hIntB, integral_add hIntC hIntD, hAC, hBD, neg_add]

private theorem integral_grushinLaplacian_eq_zero_of_hasCompactSupport {N₁ N₂ : ℕ} {s : ℝ}
    {ψ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, grushinLaplacian s ψ z = 0 := by
  let X : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ Δ (fun x ↦ ψ (x, z.2)) z.1
  let Y : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ ‖z.1‖ ^ (2 * s) * Δ (fun y ↦ ψ (z.1, y)) z.2
  have hsuppX : HasCompactSupport X := by
    refine hψc.mono' fun z hz ↦ ?_
    by_contra hnot
    have h0 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hslice : (fun x ↦ ψ (x, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ (0 : ℝ) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually h0
    exact hz (by simpa [X] using (laplacian_congr_nhds hslice).eq_of_nhds)
  have hIntX : Integrable X :=
    (continuous_laplacian_fst_of_contDiff hψ).integrable_of_hasCompactSupport hsuppX
  have hIntAll : Integrable (grushinLaplacian s ψ) :=
    (continuous_grushinLaplacian hs hψ).integrable_of_hasCompactSupport
      (hasCompactSupport_grushinLaplacian s hψc)
  have hY_eq : Y = fun z ↦ grushinLaplacian s ψ z - X z := by
    funext z
    simp [Y, X, grushinLaplacian_def]
  have hIntY : Integrable Y := by
    rw [hY_eq]
    exact hIntAll.sub hIntX
  have hX0 : ∫ z, X z = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hIntX]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    have hψy : ContDiff ℝ 2 (fun x ↦ ψ (x, y)) :=
      hψ.comp (contDiff_id.prodMk contDiff_const)
    dsimp [X]
    exact TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (μ := volume) hψy
      (hasCompactSupport_fst_slice hψc y)
  have hY0 : ∫ z, Y z = 0 := by
    rw [Measure.volume_eq_prod, integral_prod _ hIntY]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    have hψx : ContDiff ℝ 2 (fun y ↦ ψ (x, y)) :=
      hψ.comp (contDiff_const.prodMk contDiff_id)
    dsimp [Y]
    rw [integral_const_mul,
      TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (μ := volume) hψx
        (hasCompactSupport_snd_slice hψc x),
      mul_zero]
  have hsum : grushinLaplacian s ψ = fun z ↦ X z + Y z :=
    funext (grushinLaplacian_def s ψ)
  rw [hsum, integral_add hIntX hIntY, hX0, hY0, add_zero]

/-- **Green's second identity for the Grushin operator.** For `0 ≤ s`, a `C²` function `u`, and a
compactly supported `C²` function `φ`,
`∫ z, grushinLaplacian s u z * φ z = ∫ z, u z * grushinLaplacian s φ z`. -/
theorem integral_grushinLaplacian_mul_eq {N₁ N₂ : ℕ} {s : ℝ}
    {u φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ z, grushinLaplacian s u z * φ z = ∫ z, u z * grushinLaplacian s φ z := by
  have h0 := integral_grushinLaplacian_eq_zero_of_hasCompactSupport hs (hu.mul hφ) hφc.mul_left
  have hexp : grushinLaplacian s (fun w ↦ u w * φ w) =
      fun z ↦ (u z * grushinLaplacian s φ z + 2 * grushinInner s u φ z) +
        φ z * grushinLaplacian s u z := by
    funext z
    rw [grushinLaplacian_mul hu.contDiffAt hφ.contDiffAt, add_assoc]
  have hInt1 : Integrable (fun z ↦ u z * grushinLaplacian s φ z) :=
    (hu.continuous.mul (continuous_grushinLaplacian hs hφ)).integrable_of_hasCompactSupport
      (hasCompactSupport_grushinLaplacian s hφc).mul_left
  have hInt2 : Integrable (fun z ↦ 2 * grushinInner s u φ z) :=
    ((continuous_grushinInner hs (hu.of_le one_le_two) (hφ.of_le one_le_two)).const_mul 2)
      |>.integrable_of_hasCompactSupport
        ((hasCompactSupport_grushinInner_right s u hφc).comp_left (mul_zero 2))
  have hInt3 : Integrable (fun z ↦ φ z * grushinLaplacian s u z) :=
    (hφ.continuous.mul (continuous_grushinLaplacian hs hu)).integrable_of_hasCompactSupport
      hφc.mul_right
  have hInt12 : Integrable (fun z ↦ u z * grushinLaplacian s φ z + 2 * grushinInner s u φ z) :=
    hInt1.add hInt2
  have hexp_int : ∫ z, grushinLaplacian s (fun w ↦ u w * φ w) z =
      ∫ z, ((u z * grushinLaplacian s φ z + 2 * grushinInner s u φ z) +
        φ z * grushinLaplacian s u z) := by
    rw [hexp]
  rw [hexp_int, integral_add hInt12 hInt3, integral_add hInt1 hInt2,
    integral_const_mul, integral_grushinInner_eq_neg_integral_mul_grushinLaplacian hs hu
      (hφ.of_le one_le_two) hφc] at h0
  have hcomm : ∫ z, grushinLaplacian s u z * φ z = ∫ z, φ z * grushinLaplacian s u z := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
  linarith

/-! ### Picone's inequality and exact power-test Green identity -/

/-- **Picone's inequality for the Grushin operator.** For `0 ≤ s`, a strictly positive `C²`
profile `φ`, and a compactly supported `C¹` function `γ`,
`∫ z, (-grushinLaplacian s φ z / φ z) * (γ z) ^ 2 ≤ ∫ z, grushinGradSq s γ z`. -/
theorem integral_neg_div_grushinLaplacian_mul_sq_le {N₁ N₂ : ℕ} {s : ℝ}
    {φ γ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ z, 0 < φ z)
    (hγ : ContDiff ℝ 1 γ) (hγc : HasCompactSupport γ) :
    ∫ z, (-grushinLaplacian s φ z / φ z) * (γ z) ^ 2 ≤ ∫ z, grushinGradSq s γ z := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  let ψ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ (γ z) ^ 2 * (φ z) ^ (-1 : ℝ)
  have hφ_rpow : ContDiff ℝ 1 (fun z ↦ (φ z) ^ (-1 : ℝ)) :=
    hφ1.rpow_const_of_ne fun z ↦ (hφ_pos z).ne'
  have hψ : ContDiff ℝ 1 ψ := (hγ.pow 2).mul hφ_rpow
  have hψc : HasCompactSupport ψ := by
    have hEq : ψ = fun z ↦ γ z * (γ z * (φ z) ^ (-1 : ℝ)) := by
      funext z
      dsimp [ψ]
      ring
    rw [hEq]
    exact hγc.mul_right
  have hibp := integral_grushinInner_eq_neg_integral_mul_grushinLaplacian hs hφ hψ hψc
  have hlhs : ∫ z, (-grushinLaplacian s φ z / φ z) * (γ z) ^ 2 = ∫ z, grushinInner s φ ψ z := by
    rw [hibp, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [ψ]
    rw [Real.rpow_neg_one]
    ring
  rw [hlhs]
  have hIntL : Integrable (grushinInner s φ ψ) :=
    (continuous_grushinInner hs hφ1 hψ).integrable_of_hasCompactSupport
      (hasCompactSupport_grushinInner_right s φ hψc)
  have hIntR : Integrable (grushinGradSq s γ) :=
    (continuous_grushinGradSq hs hγ).integrable_of_hasCompactSupport
      (hasCompactSupport_grushinGradSq s hγc)
  refine integral_mono hIntL hIntR fun z ↦ ?_
  have hdφ : DifferentiableAt ℝ φ z := hφ1.differentiable one_ne_zero z
  have hdγ : DifferentiableAt ℝ γ z := hγ.differentiable one_ne_zero z
  have hdγ2 : DifferentiableAt ℝ (fun w ↦ (γ w) ^ 2) z :=
    (hγ.pow 2).differentiable one_ne_zero z
  have hdφinv : DifferentiableAt ℝ (fun w ↦ (φ w) ^ (-1 : ℝ)) z :=
    hφ_rpow.differentiable one_ne_zero z
  have hinner_γ2 : grushinInner s φ (fun w ↦ (γ w) ^ 2) z = 2 * γ z * grushinInner s φ γ z := by
    have hsq : (fun w ↦ (γ w) ^ 2) = fun w ↦ γ w * γ w := funext fun w ↦ sq (γ w)
    rw [hsq, grushinInner_mul_right φ hdγ hdγ]
    ring
  have hinner_inv :
      grushinInner s φ (fun w ↦ (φ w) ^ (-1 : ℝ)) z =
        -(φ z) ^ (-2 : ℝ) * grushinGradSq s φ z := by
    rw [grushinInner_comm, grushinInner_rpow_pos φ hdφ (hφ_pos z),
      grushinInner_self_eq_grushinGradSq]
    have hexp : (-1 : ℝ) - 1 = -2 := by norm_num
    rw [hexp]
    ring
  have hexpand : grushinInner s φ ψ z =
      2 * (γ z / φ z) * grushinInner s φ γ z - (γ z / φ z) ^ 2 * grushinGradSq s φ z := by
    dsimp [ψ]
    rw [grushinInner_mul_right φ hdγ2 hdφinv, hinner_inv, hinner_γ2, Real.rpow_neg_one]
    have hpow2 : (φ z) ^ (-2 : ℝ) = ((φ z) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (hφ_pos z).le, Real.rpow_natCast]
    rw [hpow2]
    field_simp [(hφ_pos z).ne']
    ring
  rw [hexpand]
  by_cases ht : γ z / φ z = 0
  · rw [ht]
    simpa using grushinGradSq_nonneg s γ z
  · set t := γ z / φ z
    have ht_abs : 0 < |t| := abs_pos.mpr ht
    have hcs := two_mul_abs_grushinInner_le (s := s) (u := φ) (v := γ) (z := z) ht_abs
    have habs : 2 * t * grushinInner s φ γ z ≤ 2 * (|t| * |grushinInner s φ γ z|) := by
      have := le_abs_self (t * grushinInner s φ γ z)
      rw [abs_mul] at this
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcs (abs_nonneg t)
    have htsq : |t| * (|t| * grushinGradSq s φ z) = t ^ 2 * grushinGradSq s φ z := by
      rw [← mul_assoc, ← sq, sq_abs]
    have htinv : |t| * (|t|⁻¹ * grushinGradSq s γ z) = grushinGradSq s γ z := by
      rw [← mul_assoc, mul_inv_cancel₀ ht_abs.ne', one_mul]
    linarith

/-- **Exact power-test Green identity for the Grushin operator.** For `0 ≤ s`, `q ≠ 0`, a strictly
positive `C²` function `u`, and a compactly supported `C²` function `φ`,
`∫ |∇_s (u ^ ((1 - q) / 2) * φ)|²` expands into weighted integrals of `Δ_s u * u ^ (-q) * φ²`,
`u ^ (1 - q) * |∇_s φ|²`, and `u ^ (1 - q) * Δ_s(φ²)`. -/
theorem integral_grushinGradSq_rpow_mul_eq {N₁ N₂ : ℕ} {s q : ℝ}
    {u φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hq : q ≠ 0) (hu : ContDiff ℝ 2 u) (hu_pos : ∀ z, 0 < u z)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ z, grushinGradSq s (fun w ↦ (u w) ^ ((1 - q) / 2) * φ w) z =
      ((1 - q) ^ 2 / (4 * q)) * (∫ z, grushinLaplacian s u z * (u z) ^ (-q) * (φ z) ^ 2) +
        (∫ z, (u z) ^ (1 - q) * grushinGradSq s φ z) -
        ((1 + q) / (4 * q)) * ∫ z, (u z) ^ (1 - q) * grushinLaplacian s (fun w ↦ (φ w) ^ 2) z := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  set β : ℝ := (1 - q) / 2
  let φ2 : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ := fun w ↦ (φ w) ^ 2
  have hφ2 : ContDiff ℝ 2 φ2 := hφ.pow 2
  have hφ2_1 : ContDiff ℝ 1 φ2 := hφ2.of_le one_le_two
  have hφ2c : HasCompactSupport φ2 := by
    have hEq : φ2 = fun w ↦ φ w * φ w := funext fun w ↦ sq (φ w)
    rw [hEq]
    exact hφc.mul_right
  have hur : ∀ p : ℝ, ContDiff ℝ 2 (fun w ↦ (u w) ^ p) :=
    fun p ↦ hu.rpow_const_of_ne fun z ↦ (hu_pos z).ne'
  -- Key integrability witnesses
  let T₁ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ (u z) ^ (1 - q) * grushinGradSq s φ z
  let T₂ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ (u z) ^ (-q) * grushinInner s u φ2 z
  let T₃ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ (u z) ^ (-q - 1) * (φ z) ^ 2 * grushinGradSq s u z
  have hIntT₁ : Integrable T₁ :=
    ((hur (1 - q)).continuous.mul (continuous_grushinGradSq hs hφ1)).integrable_of_hasCompactSupport
      (hasCompactSupport_grushinGradSq s hφc).mul_left
  have hIntT₂ : Integrable T₂ :=
    ((hur (-q)).continuous.mul (continuous_grushinInner hs hu1 hφ2_1))
      |>.integrable_of_hasCompactSupport (hasCompactSupport_grushinInner_right s u hφ2c).mul_left
  have hIntT₃ : Integrable T₃ := by
    have hsupp : HasCompactSupport T₃ := by
      have hEq : T₃ = fun z ↦ φ2 z * ((u z) ^ (-q - 1) * grushinGradSq s u z) := by
        funext z
        dsimp [T₃, φ2]
        ring
      rw [hEq]
      exact hφ2c.mul_right
    exact (((hur (-q - 1)).continuous.mul hφ2.continuous).mul
      (continuous_grushinGradSq hs hu1)).integrable_of_hasCompactSupport hsupp
  -- Pointwise expansion of |∇_s (u^β φ)|²
  have hpt : grushinGradSq s (fun w ↦ (u w) ^ β * φ w) =
      fun z ↦ (T₁ z + ((1 - q) / 2) * T₂ z) + ((1 - q) ^ 2 / 4) * T₃ z := by
    funext z
    have hdu : DifferentiableAt ℝ u z := hu1.differentiable one_ne_zero z
    have hdφ : DifferentiableAt ℝ φ z := hφ1.differentiable one_ne_zero z
    have hduβ : DifferentiableAt ℝ (fun w ↦ (u w) ^ β) z :=
      (hur β).of_le one_le_two |>.differentiable one_ne_zero z
    rw [grushinGradSq_mul hduβ hdφ, grushinInner_rpow_pos φ hdu (hu_pos z),
      grushinGradSq_rpow_pos hdu (hu_pos z)]
    have hφ2_inner : grushinInner s u φ2 z = 2 * φ z * grushinInner s u φ z := by
      have hsq : φ2 = fun w ↦ φ w * φ w := funext fun w ↦ sq (φ w)
      rw [hsq, grushinInner_mul_right u hdφ hdφ]
      ring
    have hp1 : ((u z) ^ β) ^ 2 = (u z) ^ (1 - q) := by
      rw [← Real.rpow_natCast ((u z) ^ β) 2, ← Real.rpow_mul (hu_pos z).le]
      congr 1
      dsimp [β]
      ring
    have hp2 : (u z) ^ β * (u z) ^ (β - 1) = (u z) ^ (-q) := by
      rw [← Real.rpow_add (hu_pos z)]
      congr 1
      dsimp [β]
      ring
    have hp3 : (u z) ^ (2 * (β - 1)) = (u z) ^ (-q - 1) := by
      congr 1
      dsimp [β]
      ring
    dsimp [T₁, T₂, T₃]
    rw [hp1, hp3, hφ2_inner]
    calc
      (u z) ^ (1 - q) * grushinGradSq s φ z +
          2 * (u z) ^ β * φ z * (β * (u z) ^ (β - 1) * grushinInner s u φ z) +
          (φ z) ^ 2 * (β ^ 2 * (u z) ^ (-q - 1) * grushinGradSq s u z)
        = (u z) ^ (1 - q) * grushinGradSq s φ z +
          2 * β * ((u z) ^ β * (u z) ^ (β - 1)) * (φ z * grushinInner s u φ z) +
          β ^ 2 * ((u z) ^ (-q - 1) * (φ z) ^ 2 * grushinGradSq s u z) := by ring
      _ = ((u z) ^ (1 - q) * grushinGradSq s φ z +
          (1 - q) / 2 * ((u z) ^ (-q) * (2 * φ z * grushinInner s u φ z))) +
          (1 - q) ^ 2 / 4 * ((u z) ^ (-q - 1) * (φ z) ^ 2 * grushinGradSq s u z) := by
        rw [hp2]
        dsimp [β]
        ring
  -- First integration by parts with ψ₁ = u ^ (-q) * φ²
  let ψ₁ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun w ↦ (u w) ^ (-q) * φ2 w
  have hψ₁ : ContDiff ℝ 1 ψ₁ := ((hur (-q)).of_le one_le_two).mul hφ2_1
  have hψ₁c : HasCompactSupport ψ₁ := hφ2c.mul_left
  have hibp1 := integral_grushinInner_eq_neg_integral_mul_grushinLaplacian hs hu hψ₁ hψ₁c
  have hψ₁_exp : grushinInner s u ψ₁ = fun z ↦ T₂ z - q * T₃ z := by
    funext z
    have hdu : DifferentiableAt ℝ u z := hu1.differentiable one_ne_zero z
    have hduq : DifferentiableAt ℝ (fun w ↦ (u w) ^ (-q)) z :=
      ((hur (-q)).of_le one_le_two).differentiable one_ne_zero z
    have hdφ2 : DifferentiableAt ℝ φ2 z := hφ2_1.differentiable one_ne_zero z
    dsimp [ψ₁, T₂, T₃]
    rw [grushinInner_mul_right u hduq hdφ2, grushinInner_comm s u (fun w ↦ (u w) ^ (-q)),
      grushinInner_rpow_pos u hdu (hu_pos z), grushinInner_self_eq_grushinGradSq]
    dsimp [φ2]
    ring
  rw [hψ₁_exp, integral_sub hIntT₂ (hIntT₃.const_mul q), integral_const_mul] at hibp1
  have hrhs1 : ∫ z, ψ₁ z * grushinLaplacian s u z =
      ∫ z, grushinLaplacian s u z * (u z) ^ (-q) * (φ z) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [ψ₁, φ2]
    ring
  rw [hrhs1] at hibp1
  -- Second integration by parts with v₂ = u ^ (1 - q) and φ2 = φ²
  let v₂ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ := fun w ↦ (u w) ^ (1 - q)
  have hv₂ : ContDiff ℝ 2 v₂ := hur (1 - q)
  have hibp2 : ∫ z, grushinInner s v₂ φ2 z = -∫ z, v₂ z * grushinLaplacian s φ2 z := by
    rw [integral_grushinInner_eq_neg_integral_mul_grushinLaplacian hs hv₂ hφ2_1 hφ2c]
    congr 1
    calc
      ∫ z, φ2 z * grushinLaplacian s v₂ z
        = ∫ z, grushinLaplacian s v₂ z * φ2 z :=
          integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
      _ = ∫ z, v₂ z * grushinLaplacian s φ2 z :=
          integral_grushinLaplacian_mul_eq hs hv₂ hφ2 hφ2c
  have hv₂_exp : grushinInner s v₂ φ2 = fun z ↦ (1 - q) * T₂ z := by
    funext z
    have hdu : DifferentiableAt ℝ u z := hu1.differentiable one_ne_zero z
    dsimp [v₂, T₂]
    rw [grushinInner_rpow_pos φ2 hdu (hu_pos z)]
    have hexp : 1 - q - 1 = -q := by ring
    rw [hexp]
    ring
  rw [hv₂_exp, integral_const_mul] at hibp2
  -- Assemble the algebraic identity
  have hIntT12 : Integrable (fun z ↦ T₁ z + ((1 - q) / 2) * T₂ z) :=
    hIntT₁.add (hIntT₂.const_mul _)
  have hpt_int : ∫ z, grushinGradSq s (fun w ↦ (u w) ^ β * φ w) z =
      ∫ z, ((T₁ z + ((1 - q) / 2) * T₂ z) + ((1 - q) ^ 2 / 4) * T₃ z) := by
    rw [hpt]
  rw [hpt_int, integral_add hIntT12 (hIntT₃.const_mul _),
    integral_add hIntT₁ (hIntT₂.const_mul _), integral_const_mul, integral_const_mul]
  set J₁ := ∫ z, grushinLaplacian s u z * (u z) ^ (-q) * (φ z) ^ 2
  set J₂ := ∫ z, T₁ z
  set J₃ := ∫ z, v₂ z * grushinLaplacian s φ2 z
  set M := ∫ z, T₂ z
  set K := ∫ z, T₃ z
  have hK : q * K = M + J₁ := by linarith [hibp1]
  have hM : (1 - q) * M = -J₃ := hibp2
  have h4q : (4 : ℝ) * q ≠ 0 := mul_ne_zero (by norm_num) hq
  apply mul_left_cancel₀ h4q
  calc
    4 * q * ((J₂ + (1 - q) / 2 * M) + (1 - q) ^ 2 / 4 * K)
      = 4 * q * J₂ + 2 * q * ((1 - q) * M) + (1 - q) ^ 2 * (q * K) := by ring
    _ = 4 * q * J₂ + 2 * q * (-J₃) + (1 - q) ^ 2 * (M + J₁) := by rw [hM, hK]
    _ = (1 - q) ^ 2 * J₁ + 4 * q * J₂ - 2 * q * J₃ + (1 - q) * ((1 - q) * M) := by ring
    _ = (1 - q) ^ 2 * J₁ + 4 * q * J₂ - 2 * q * J₃ + (1 - q) * (-J₃) := by rw [hM]
    _ = 4 * q * (((1 - q) ^ 2 / (4 * q)) * J₁ + J₂ - ((1 + q) / (4 * q)) * J₃) := by
        field_simp [hq]
        ring

/-! ### Smooth box and annular Grushin cutoffs -/

/-- **Smooth Grushin box cutoff family.** For `0 ≤ s`, there exist `ψ ∈ C^∞_c` and `C > 0` such
that `0 ≤ ψ ≤ 1`, `ψ = 1` on `grushinBox N₁ N₂ s 1`, `support ψ ⊆ grushinBox N₁ N₂ s 2`, and
for every `0 < R`, the rescaled cutoff `φ_R(z) = ψ(grushinDilate s R⁻¹ z)` satisfies
`grushinGradSq s φ_R ≤ C / R ^ 2`, `|grushinLaplacian s φ_R| ≤ C / R ^ 2`, and
`|grushinLaplacian s (φ_R ^ 2)| ≤ C / R ^ 2`. -/
theorem exists_grushinBox_cutoff {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∃ (ψ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ) (C : ℝ),
      0 < C ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
        (∀ z ∈ grushinBox N₁ N₂ s 1, ψ z = 1) ∧
        Function.support ψ ⊆ grushinBox N₁ N₂ s 2 ∧
        ∀ R : ℝ, 0 < R →
          let φ := fun z ↦ ψ (grushinDilate s R⁻¹ z)
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
            (∀ z ∈ grushinBox N₁ N₂ s R, φ z = 1) ∧
            Function.support φ ⊆ grushinBox N₁ N₂ s (2 * R) ∧
            (∀ z, grushinGradSq s φ z ≤ C / R ^ 2) ∧
            (∀ z, |grushinLaplacian s φ z| ≤ C / R ^ 2) ∧
            ∀ z, |grushinLaplacian s (fun w ↦ (φ w) ^ 2) z| ≤ C / R ^ 2 := by
  have h2s : (1 : ℝ) < (2 : ℝ) ^ (1 + s) := by
    have hle : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (1 + s) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_one] at hle
    linarith
  let b₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N₁)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N₂)) := ⟨1, (2 : ℝ) ^ (1 + s), zero_lt_one, h2s⟩
  let ψ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun z ↦ b₁ z.1 * b₂ z.2
  have hψ : ContDiff ℝ ∞ ψ :=
    (b₁.contDiff.comp contDiff_fst).mul (b₂.contDiff.comp contDiff_snd)
  have hψ_supp_eq : Function.support ψ = grushinBox N₁ N₂ s 2 := by
    ext z
    change b₁ z.1 * b₂ z.2 ≠ 0 ↔ z ∈ grushinBox N₁ N₂ s 2
    rw [mul_ne_zero_iff, ← Function.mem_support, ← Function.mem_support,
      b₁.support_eq, b₂.support_eq, mem_ball_zero_iff, mem_ball_zero_iff, mem_grushinBox]
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N₁)) 2).prod
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N₂)) ((2 : ℝ) ^ (1 + s)))) ?_
    rw [hψ_supp_eq, grushinBox_def]
    exact Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hψ_bounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z ↦
    ⟨mul_nonneg b₁.nonneg b₂.nonneg,
      (mul_le_of_le_one_left b₂.nonneg b₁.le_one).trans b₂.le_one⟩
  have hψ_one : ∀ z ∈ grushinBox N₁ N₂ s 1, ψ z = 1 := by
    intro z hz
    rw [mem_grushinBox, Real.one_rpow] at hz
    dsimp [ψ]
    rw [b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.1.le),
      b₂.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.2.le), mul_one]
  -- Global upper bounds at unit scale from continuity + compact support
  obtain ⟨C₁, hC₁⟩ := (continuous_grushinGradSq hs (hψ.of_le (by simp)))
    |>.bounded_above_of_compact_support (hasCompactSupport_grushinGradSq s hψc)
  obtain ⟨C₂, hC₂⟩ := (continuous_grushinLaplacian hs (hψ.of_le (by simp)))
    |>.bounded_above_of_compact_support (hasCompactSupport_grushinLaplacian s hψc)
  have hψ2 : ContDiff ℝ ∞ (fun w ↦ (ψ w) ^ 2) := hψ.pow 2
  have hψ2c : HasCompactSupport (fun w ↦ (ψ w) ^ 2) := by
    have hEq : (fun w ↦ (ψ w) ^ 2) = fun w ↦ ψ w * ψ w := funext fun w ↦ sq (ψ w)
    rw [hEq]
    exact hψc.mul_right
  obtain ⟨C₃, hC₃⟩ := (continuous_grushinLaplacian hs (hψ2.of_le (by simp)))
    |>.bounded_above_of_compact_support (hasCompactSupport_grushinLaplacian s hψ2c)
  set C := max 1 (max C₁ (max C₂ C₃))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₁_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂_le : C₂ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₃_le : C₃ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨ψ, C, hC_pos, hψ, hψc, hψ_bounds, hψ_one, hψ_supp_eq.subset, ?_⟩
  intro R hR
  dsimp only
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  have hφ_eq_cle : (fun z ↦ ψ (grushinDilate s R⁻¹ z)) = ψ ∘ (grushinDilateCLE s hR).symm := by
    funext z
    rw [Function.comp_apply, grushinDilateCLE_symm_apply]
  refine ⟨?_, ?_, fun z ↦ hψ_bounds _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ_eq_cle]
    exact hψ.comp (grushinDilateCLE s hR).symm.contDiff
  · rw [hφ_eq_cle]
    exact hψc.comp_homeomorph (grushinDilateCLE s hR).symm.toHomeomorph
  · intro z hz
    apply hψ_one
    have himg := image_grushinDilate_grushinBox (N₁ := N₁) (N₂ := N₂) (s := s) hRinv hR
    rw [inv_mul_cancel₀ hR.ne'] at himg
    rw [← himg]
    exact ⟨z, hz, rfl⟩
  · intro z hz
    rw [Function.mem_support] at hz
    have hw : grushinDilate s R⁻¹ z ∈ grushinBox N₁ N₂ s 2 := by
      rw [← hψ_supp_eq]
      exact hz
    have himg := image_grushinDilate_grushinBox (N₁ := N₁) (N₂ := N₂) (s := s) hR zero_lt_two
    rw [mul_comm R 2] at himg
    rw [← himg]
    refine ⟨grushinDilate s R⁻¹ z, hw, ?_⟩
    simpa using (grushinDilateCLE s hR).apply_symm_apply z
  · intro z
    rw [grushinGradSq_comp_grushinDilate hRinv ψ z, inv_pow, div_eq_mul_inv, mul_comm]
    have hb : grushinGradSq s ψ (grushinDilate s R⁻¹ z) ≤ C :=
      (((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hC₁ _)).trans hC₁_le
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  · intro z
    rw [grushinLaplacian_comp_grushinDilate hRinv ψ z, abs_mul, abs_of_pos (pow_pos hRinv 2),
      inv_pow, div_eq_mul_inv, mul_comm]
    have hb : |grushinLaplacian s ψ (grushinDilate s R⁻¹ z)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (hC₂ _).trans hC₂_le
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  · intro z
    change |grushinLaplacian s (fun w ↦ (fun p ↦ (ψ p) ^ 2) (grushinDilate s R⁻¹ w)) z| ≤ C / R ^ 2
    rw [grushinLaplacian_comp_grushinDilate hRinv (fun p ↦ (ψ p) ^ 2) z, abs_mul,
      abs_of_pos (pow_pos hRinv 2), inv_pow, div_eq_mul_inv, mul_comm]
    have hb : |grushinLaplacian s (fun p ↦ (ψ p) ^ 2) (grushinDilate s R⁻¹ z)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (hC₃ _).trans hC₃_le
    exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- **Smooth Grushin annular cutoff family.** For `0 ≤ s`, there exist `χ ∈ C^∞_c` and `C > 0`
such that for every `0 < R`, `η_R(z) = χ(grushinDilate s (2 / R) z)` satisfies `0 ≤ η_R ≤ 1`,
`η_R = 1` on `grushinBox N₁ N₂ s (2 * R) \ grushinBox N₁ N₂ s R`,
`support η_R ⊆ grushinBox N₁ N₂ s (4 * R)`, `R / 2 ≤ grushinGauge s z` on `support η_R`, and
`grushinGradSq s η_R z ≤ C / R ^ 2`. -/
theorem exists_grushinAnnulus_cutoff {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∃ (χ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ) (C : ℝ),
      0 < C ∧ ∀ R : ℝ, 0 < R →
        let η := fun z ↦ χ (grushinDilate s (2 / R) z)
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
          (∀ z, z ∈ grushinBox N₁ N₂ s (2 * R) \ grushinBox N₁ N₂ s R → η z = 1) ∧
          Function.support η ⊆ grushinBox N₁ N₂ s (4 * R) ∧
          (∀ z ∈ Function.support η, R / 2 ≤ grushinGauge s z) ∧
          ∀ z, grushinGradSq s η z ≤ C / R ^ 2 := by
  obtain ⟨ψ, _, _, hψ, _hψc, hψ_bounds, hψ_one, hψ_supp, hψ_scale⟩ :=
    exists_grushinBox_cutoff (N₁ := N₁) (N₂ := N₂) hs
  obtain ⟨hψ4, hψ4c, hψ4_bounds, hψ4_one, hψ4_supp, -, -, -⟩ := hψ_scale 4 (by norm_num)
  let ψOut : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun w ↦ ψ (grushinDilate s (4 : ℝ)⁻¹ w)
  let χ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ :=
    fun w ↦ ψOut w * (1 - ψ w)
  have hχ : ContDiff ℝ ∞ χ := hψ4.mul (contDiff_const.sub hψ)
  have hχc : HasCompactSupport χ := hψ4c.mul_right
  have hχ_bounds : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1 := fun w ↦
    ⟨mul_nonneg (hψ4_bounds w).1 (sub_nonneg.mpr (hψ_bounds w).2),
      (mul_le_of_le_one_left (sub_nonneg.mpr (hψ_bounds w).2) (hψ4_bounds w).2).trans
        (sub_le_self 1 (hψ_bounds w).1)⟩
  obtain ⟨M, hM⟩ := (continuous_grushinGradSq hs (hχ.of_le (by simp)))
    |>.bounded_above_of_compact_support (hasCompactSupport_grushinGradSq s hχc)
  set C := max 1 (4 * M)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h4M_le : 4 * M ≤ C := le_max_right _ _
  refine ⟨χ, C, hC_pos, ?_⟩
  intro R hR
  dsimp only
  have h2R : 0 < 2 / R := div_pos zero_lt_two hR
  have hR2 : 0 < R / 2 := div_pos hR zero_lt_two
  have hη_eq_cle : (fun z ↦ χ (grushinDilate s (2 / R) z)) = χ ∘ grushinDilateCLE s h2R := by
    funext z
    simp [grushinDilateCLE_apply]
  refine ⟨?_, ?_, fun z ↦ hχ_bounds _, ?_, ?_, ?_, ?_⟩
  · rw [hη_eq_cle]
    exact hχ.comp (grushinDilateCLE s h2R).contDiff
  · rw [hη_eq_cle]
    exact hχc.comp_homeomorph (grushinDilateCLE s h2R).toHomeomorph
  · rintro z ⟨hz_in, hz_out⟩
    set w := grushinDilate s (2 / R) z
    have hw_in : w ∈ grushinBox N₁ N₂ s 4 := by
      have himg := image_grushinDilate_grushinBox (N₁ := N₁) (N₂ := N₂) (s := s)
        h2R (mul_pos zero_lt_two hR)
      have hmul : (2 / R) * (2 * R) = 4 := by field_simp [hR.ne']; ring
      rw [hmul] at himg
      rw [← himg]
      exact ⟨z, hz_in, rfl⟩
    have hw_out : w ∉ grushinBox N₁ N₂ s 2 := by
      intro hw2
      apply hz_out
      have himg := image_grushinDilate_grushinBox (N₁ := N₁) (N₂ := N₂) (s := s) hR2 zero_lt_two
      have hmul : (R / 2) * 2 = R := by ring
      rw [hmul] at himg
      rw [← himg]
      refine ⟨w, hw2, ?_⟩
      have hinv : (2 / R)⁻¹ = R / 2 := inv_div 2 R
      rw [← hinv]
      simpa using (grushinDilateCLE s h2R).symm_apply_apply z
    have h1 : ψOut w = 1 := hψ4_one w hw_in
    have h0 : ψ w = 0 := notMem_support.mp fun hmem ↦ hw_out (hψ_supp hmem)
    change ψOut w * (1 - ψ w) = 1
    rw [h1, h0]
    ring
  · intro z hz
    rw [Function.mem_support] at hz
    set w := grushinDilate s (2 / R) z
    have hw_supp : w ∈ Function.support ψOut := by
      rw [Function.mem_support]
      intro h0
      exact hz (by change ψOut w * (1 - ψ w) = 0; rw [h0, zero_mul])
    have hw8 : w ∈ grushinBox N₁ N₂ s 8 := by
      simpa [show (2 : ℝ) * 4 = 8 by norm_num] using hψ4_supp hw_supp
    have himg := image_grushinDilate_grushinBox (N₁ := N₁) (N₂ := N₂) (s := s)
      hR2 (by norm_num : (0 : ℝ) < 8)
    have hmul : (R / 2) * 8 = 4 * R := by ring
    rw [hmul] at himg
    rw [← himg]
    refine ⟨w, hw8, ?_⟩
    have hinv : (2 / R)⁻¹ = R / 2 := inv_div 2 R
    rw [← hinv]
    simpa using (grushinDilateCLE s h2R).symm_apply_apply z
  · intro z hz
    rw [Function.mem_support] at hz
    set w := grushinDilate s (2 / R) z
    have hw_not1 : w ∉ grushinBox N₁ N₂ s 1 := by
      intro hw1
      have h1 : ψ w = 1 := hψ_one w hw1
      exact hz (by change ψOut w * (1 - ψ w) = 0; rw [h1, sub_self, mul_zero])
    have hgauge_w : 1 ≤ grushinGauge s w :=
      le_grushinGauge_of_notMem_grushinBox hs zero_le_one hw_not1
    rw [grushinGauge_grushinDilate hs h2R.le z] at hgauge_w
    exact (div_le_iff₀ zero_lt_two).mpr (by
      have := mul_le_mul_of_nonneg_left hgauge_w hR.le
      have hcancel : R * (2 / R * grushinGauge s z) = grushinGauge s z * 2 := by
        field_simp [hR.ne']
      linarith)
  · intro z
    rw [grushinGradSq_comp_grushinDilate h2R χ z]
    have h1 : (2 / R) ^ 2 * grushinGradSq s χ (grushinDilate s (2 / R) z) ≤
        (2 / R) ^ 2 * M :=
      mul_le_mul_of_nonneg_left
        (((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hM _)) (sq_nonneg _)
    have h2 : (2 / R) ^ 2 * M = (4 * M) / R ^ 2 := by ring
    exact h1.trans (h2.trans_le (div_le_div_of_nonneg_right h4M_le (sq_nonneg R)))

/-! ### Whole-space nonexistence of bounded uniformly strict subsolutions -/

/-- **Whole-space Liouville theorem for strict Grushin subsolutions.** When `0 < N₁ + N₂`,
`0 ≤ s`, and `0 < ε`, there is no bounded `C²` function `u` on `ℝ^{N₁} × ℝ^{N₂}` satisfying
`∀ z, ε ≤ grushinLaplacian s u z`. -/
theorem not_exists_bdd_grushinLaplacian_ge_pos {N₁ N₂ : ℕ} {s ε : ℝ}
    (hN : 0 < N₁ + N₂) (hs : 0 ≤ s) (hε : 0 < ε) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ,
      ContDiff ℝ 2 u ∧ BddBelow (Set.range u) ∧ BddAbove (Set.range u) ∧
        ∀ z, ε ≤ grushinLaplacian s u z := by
  rintro ⟨u, hu, hbelow, habove, hsub⟩
  obtain ⟨a, ha⟩ := hbelow
  obtain ⟨b, hb⟩ := habove
  set M : ℝ := max (|a|) (|b|)
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hu_abs : ∀ z, |u z| ≤ M := fun z ↦ by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have := ha ⟨z, rfl⟩
      have hle : -|a| ≤ a := neg_abs_le a
      have hm : |a| ≤ M := le_max_left _ _
      linarith
    · have := hb ⟨z, rfl⟩
      have hle : b ≤ |b| := le_abs_self b
      have hm : |b| ≤ M := le_max_right _ _
      linarith
  obtain ⟨ψ, C, hC_pos, _, _, _, _, _, hcutoff⟩ := exists_grushinBox_cutoff (N₁ := N₁) (N₂ := N₂) hs
  set Ns := grushinHomogeneousDim N₁ N₂ s
  have hNs_pos : 0 < Ns := grushinHomogeneousDim_pos hN hs
  have h3Ns_gt : 1 < (3 : ℝ) ^ Ns := Real.one_lt_rpow (by norm_num) hNs_pos
  have h3Ns_sub : 0 < (3 : ℝ) ^ Ns - 1 := sub_pos.mpr h3Ns_gt
  set K : ℝ := (M + 1) * C * ((3 : ℝ) ^ Ns - 1)
  have _hK_pos : 0 < K := by positivity
  set R : ℝ := Real.sqrt (K / ε) + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨hφ, hφc, hφ_bounds, hφ_one, hφ_supp, -, hφ_lap, -⟩ := hcutoff R hR_pos
  let φ := fun z ↦ ψ (grushinDilate s R⁻¹ z)
  have hgreen : ∫ z, grushinLaplacian s u z * φ z = ∫ z, u z * grushinLaplacian s φ z :=
    integral_grushinLaplacian_mul_eq hs hu (hφ.of_le (by simp)) hφc
  -- Lower bound on LHS over grushinBox N₁ N₂ s R
  have hmeasR : MeasurableSet (grushinBox N₁ N₂ s R) := (isOpen_grushinBox N₁ N₂ s R).measurableSet
  have hvolR_lt : volume (grushinBox N₁ N₂ s R) < ⊤ := by
    rw [grushinBox_def, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hIntLHS : Integrable (fun z ↦ grushinLaplacian s u z * φ z) :=
    ((continuous_grushinLaplacian hs hu).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have hlhs_ge : ε * (volume.real (grushinBox N₁ N₂ s 1) * R ^ Ns) ≤
      ∫ z, grushinLaplacian s u z * φ z := by
    rw [← volume_real_grushinBox_eq hR_pos, mul_comm ε, ← smul_eq_mul,
      ← integral_indicator_const ε hmeasR]
    refine integral_mono
      ((integrableOn_const hvolR_lt.ne).integrable_indicator hmeasR) hIntLHS fun z ↦ ?_
    by_cases hz : z ∈ grushinBox N₁ N₂ s R
    · have hφz : φ z = 1 := hφ_one z hz
      rw [Set.indicator_of_mem hz, hφz, mul_one]
      exact hsub z
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (hε.le.trans (hsub z)) (hφ_bounds z).1
  -- Upper bound on RHS localized to annulus grushinBox (3 * R) \ grushinBox R
  let A_R := grushinBox N₁ N₂ s (3 * R) \ grushinBox N₁ N₂ s R
  have hmeas3R : MeasurableSet (grushinBox N₁ N₂ s (3 * R)) :=
    (isOpen_grushinBox N₁ N₂ s (3 * R)).measurableSet
  have hmeasA : MeasurableSet A_R := hmeas3R.diff hmeasR
  have hvol3R_lt : volume (grushinBox N₁ N₂ s (3 * R)) < ⊤ := by
    rw [grushinBox_def, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hvolA_lt : volume A_R < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hvol3R_lt
  have hlap_zero_in : ∀ z ∈ grushinBox N₁ N₂ s R, grushinLaplacian s φ z = 0 := by
    intro z hz
    have hev : φ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_grushinBox N₁ N₂ s R).mem_nhds hz) hφ_one
    have hx : (fun x ↦ φ (x, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ (1 : ℝ) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hev
    have hy : (fun y ↦ φ (z.1, y)) =ᶠ[𝓝 z.2] fun _ ↦ (1 : ℝ) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hev
    rw [grushinLaplacian_def, (laplacian_congr_nhds hx).eq_of_nhds,
      (laplacian_congr_nhds hy).eq_of_nhds]
    simp
  have hlap_zero_out : ∀ z, z ∉ grushinBox N₁ N₂ s (3 * R) → grushinLaplacian s φ z = 0 := by
    intro z hz3
    have hclosed : Disjoint (closedBall (0 : EuclideanSpace ℝ (Fin N₁)) (2 * R) ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin N₂)) ((2 * R) ^ (1 + s))) {z} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨hx, hy⟩
      apply hz3
      rw [mem_grushinBox]
      rw [mem_closedBall_zero_iff] at hx hy
      have h23 : 2 * R < 3 * R := by linarith
      have h23s : (2 * R) ^ (1 + s) < (3 * R) ^ (1 + s) :=
        Real.rpow_lt_rpow (by positivity) h23 (by positivity)
      exact ⟨hx.trans_lt h23, hy.trans_lt h23s⟩
    have hz_not_tsupp : z ∉ tsupport φ := by
      intro hmem
      have hsub_cl : tsupport φ ⊆ closedBall 0 (2 * R) ×ˢ closedBall 0 ((2 * R) ^ (1 + s)) := by
        refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_closedBall)
        refine hφ_supp.trans ?_
        rw [grushinBox_def]
        exact Set.prod_mono ball_subset_closedBall ball_subset_closedBall
      exact Set.disjoint_singleton_right.mp hclosed (hsub_cl hmem)
    have hev : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_not_tsupp
    have hx : (fun x ↦ φ (x, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ (0 : ℝ) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hev
    have hy : (fun y ↦ φ (z.1, y)) =ᶠ[𝓝 z.2] fun _ ↦ (0 : ℝ) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hev
    rw [grushinLaplacian_def, (laplacian_congr_nhds hx).eq_of_nhds,
      (laplacian_congr_nhds hy).eq_of_nhds]
    simp
  have hIntRHS : Integrable (fun z ↦ u z * grushinLaplacian s φ z) :=
    (hu.continuous.mul (continuous_grushinLaplacian hs (hφ.of_le (by simp))))
      |>.integrable_of_hasCompactSupport (hasCompactSupport_grushinLaplacian s hφc).mul_left
  have hrhs_le : ∫ z, u z * grushinLaplacian s φ z ≤
      (M * (C / R ^ 2)) * volume.real A_R := by
    rw [mul_comm _ (volume.real A_R), ← smul_eq_mul,
      ← integral_indicator_const (M * (C / R ^ 2)) hmeasA]
    refine integral_mono hIntRHS
      ((integrableOn_const hvolA_lt.ne).integrable_indicator hmeasA) fun z ↦ ?_
    by_cases hzA : z ∈ A_R
    · rw [Set.indicator_of_mem hzA]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul (hu_abs z) (hφ_lap z) (abs_nonneg _) hM_nonneg)
    · rw [Set.indicator_of_notMem hzA]
      by_cases hz3 : z ∈ grushinBox N₁ N₂ s (3 * R)
      · have hzR : z ∈ grushinBox N₁ N₂ s R := by
          by_contra hnotR
          exact hzA ⟨hz3, hnotR⟩
        rw [hlap_zero_in z hzR, mul_zero]
      · rw [hlap_zero_out z hz3, mul_zero]
  have hsub_box : grushinBox N₁ N₂ s R ⊆ grushinBox N₁ N₂ s (3 * R) :=
    grushinBox_subset_grushinBox hs hR_pos.le (by linarith)
  have hvolA_eq : volume.real A_R =
      ((3 : ℝ) ^ Ns - 1) * (volume.real (grushinBox N₁ N₂ s 1) * R ^ Ns) := by
    rw [measureReal_sdiff hsub_box hmeasR hvol3R_lt.ne,
      volume_real_grushinBox_eq (mul_pos (by norm_num) hR_pos),
      volume_real_grushinBox_eq hR_pos, Real.mul_rpow (by norm_num) hR_pos.le]
    ring
  rw [hvolA_eq] at hrhs_le
  have hVpos : 0 < volume.real (grushinBox N₁ N₂ s 1) * R ^ Ns :=
    mul_pos (volume_real_grushinBox_pos zero_lt_one) (Real.rpow_pos_of_pos hR_pos _)
  have hineq : ε ≤ M * (C / R ^ 2) * ((3 : ℝ) ^ Ns - 1) := by
    have hcomb : ε * (volume.real (grushinBox N₁ N₂ s 1) * R ^ Ns) ≤
        (M * (C / R ^ 2) * ((3 : ℝ) ^ Ns - 1)) *
          (volume.real (grushinBox N₁ N₂ s 1) * R ^ Ns) := by
      linarith [hlhs_ge, hgreen, hrhs_le]
    exact le_of_mul_le_mul_right hcomb hVpos
  have hR2_le : ε * R ^ 2 ≤ M * C * ((3 : ℝ) ^ Ns - 1) := by
    have := mul_le_mul_of_nonneg_right hineq (sq_nonneg R)
    have hsimp : M * (C / R ^ 2) * ((3 : ℝ) ^ Ns - 1) * R ^ 2 = M * C * ((3 : ℝ) ^ Ns - 1) := by
      field_simp [hR_pos.ne']
    linarith
  have hR2_gt : K < ε * R ^ 2 := by
    have hsq : K / ε < R ^ 2 := by
      dsimp [R]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (K / ε) := Real.sqrt_nonneg _
      have hsq_eq : (Real.sqrt (K / ε)) ^ 2 = K / ε := Real.sq_sqrt (by positivity)
      nlinarith
    have := (div_lt_iff₀ hε).mp hsq
    linarith
  have hMC_le_K : M * C * ((3 : ℝ) ^ Ns - 1) ≤ K := by
    dsimp [K]
    nlinarith [mul_pos hC_pos h3Ns_sub]
  linarith

end PaperLib.PDE
