/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeBootstrap

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Holder.Integral
import TauCeti.Analysis.Holder.Interpolation

/-!
# Linear Elliptic `C^{m, α} → C^{m+2, α}` Regularity Bootstrapping

This module proves higher regularity bootstrapping for linear elliptic PDEs on Euclidean open sets:
1. Uniform difference-quotient Hölder bounds (`holderOnWith_diffQuot_of_holderOnWith_fderiv`) and
   the unified difference-quotient interior Schauder regularity step
   (`exists_holderOnWith_iteratedFDeriv_two_of_diffQuot`).
2. Local `C^{2, α}` patching (`isCkHolderOn_two_of_locally_c2alpha`) and the linear elliptic
   `C^{m, α} → C^{m+2, α}` regularity bootstrap (`isCkHolderOn_add_two_of_linear_elliptic`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace TauCeti.MongeAmpere

/-! ### Section 1: Difference-Quotient Interior Schauder Regularity -/

section DiffQuotSchauder

/-- **Uniform difference-quotient Hölder estimate**: if `g` is `C¹` on an open set `U` containing
`closedBall x₀ (2 * R)` and its directional derivative `x ↦ fderiv ℝ g x e` is bounded by `M` and
`(K, α)`-Hölder on `closedBall x₀ (2 * R)`, then for every `h ≠ 0` with `|h| ≤ R` and `‖e‖ ≤ 1`,
the difference quotient `Δ_h g x := h⁻¹ • (g (x + h • e) - g x)` satisfies:
1. FTC integral representation `Δ_h g x = ∫ s in 0..1, fderiv ℝ g (x + (s * h) • e) e`;
2. uniform `C⁰` bound `‖Δ_h g x‖ ≤ M` on `closedBall x₀ R`;
3. uniform `(K, α)`-Hölder bound on `closedBall x₀ R` independent of `h`. -/
theorem holderOnWith_diffQuot_of_holderOnWith_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) {x₀ e : E} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall x₀ (2 * R) ⊆ U) (he : ‖e‖ ≤ 1)
    {α : ℝ≥0} {M : ℝ} {K : ℝ≥0} {g : E → F}
    (hg : ContDiffOn ℝ 1 g U)
    (hbdd : ∀ x ∈ closedBall x₀ (2 * R), ‖fderiv ℝ g x e‖ ≤ M)
    (hhol : HolderOnWith K α (fun x ↦ fderiv ℝ g x e) (closedBall x₀ (2 * R)))
    {h : ℝ} (hh0 : h ≠ 0) (hh : |h| ≤ R) :
    let Δg : E → F := fun x ↦ h⁻¹ • (g (x + h • e) - g x)
    (∀ x ∈ closedBall x₀ R, Δg x = ∫ s in (0 : ℝ)..1, fderiv ℝ g (x + (s * h) • e) e) ∧
    (∀ x ∈ closedBall x₀ R, ‖Δg x‖ ≤ M) ∧
    HolderOnWith K α Δg (closedBall x₀ R) := by
  intro Δg
  have hmem (x : E) (hx : x ∈ closedBall x₀ R) (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      x + (s * h) • e ∈ closedBall x₀ (2 * R) := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [mem_closedBall] at hx ⊢
    calc dist (x + (s * h) • e) x₀
        ≤ dist (x + (s * h) • e) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖(s * h) • e‖ + dist x x₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = |s * h| * ‖e‖ + dist x x₀ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 * R) * 1 + R := by
            have habs : |s * h| ≤ 1 * R := by
              rw [abs_mul, abs_of_nonneg hs.1]
              exact mul_le_mul hs.2 hh (abs_nonneg h) zero_le_one
            gcongr
      _ = 2 * R := by ring
  have hftc : ∀ x ∈ closedBall x₀ R,
      Δg x = ∫ s in (0 : ℝ)..1, fderiv ℝ g (x + (s * h) • e) e := by
    intro x hx
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ g (x + (t * h) • e))
          (h • fderiv ℝ g (x + (s * h) • e) e) s := by
      intro s hs
      have hpath : HasDerivAt (fun t : ℝ ↦ x + (t * h) • e) (h • e) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * h) h s := by
          simpa using (hasDerivAt_id s).mul_const h
        simpa using (h1.smul_const e).const_add x
      have hdg : HasFDerivAt g (fderiv ℝ g (x + (s * h) • e)) (x + (s * h) • e) :=
        ((hg.contDiffAt (hU.mem_nhds (hsub (hmem x hx s hs)))).differentiableAt
          (by norm_num)).hasFDerivAt
      simpa [map_smul, Function.comp_def] using hdg.comp_hasDerivAt s hpath
    have hcont : ContinuousOn (fun s : ℝ ↦ h • fderiv ℝ g (x + (s * h) • e) e)
        (Set.uIcc (0 : ℝ) 1) := by
      have hfd_cont : ContinuousOn (fun y ↦ fderiv ℝ g y e) U :=
        ((hg.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.clm_apply continuousOn_const)
      have hpath_cont : Continuous (fun s : ℝ ↦ x + (s * h) • e) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact continuousOn_const.smul
        (hfd_cont.comp hpath_cont.continuousOn fun s hs ↦ hsub (hmem x hx s hs))
    have hint : IntervalIntegrable (fun s : ℝ ↦ h • fderiv ℝ g (x + (s * h) • e) e) volume 0 1 :=
      hcont.intervalIntegrable
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, zero_mul, zero_smul, add_zero] at heq
    have hsmul_int : (∫ s in (0 : ℝ)..1, h • fderiv ℝ g (x + (s * h) • e) e) =
        h • ∫ s in (0 : ℝ)..1, fderiv ℝ g (x + (s * h) • e) e :=
      intervalIntegral.integral_smul h _
    rw [hsmul_int] at heq
    dsimp only [Δg]
    rw [← heq, inv_smul_smul₀ hh0]
  have hΔ_bdd : ∀ x ∈ closedBall x₀ R, ‖Δg x‖ ≤ M := by
    intro x hx
    rw [hftc x hx]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (f := fun s ↦ fderiv ℝ g (x + (s * h) • e) e) fun s hs ↦
        hbdd _ (hmem x hx s (Set.uIoc_subset_uIcc hs))
    simpa [abs_of_nonneg zero_le_one] using h1
  have hΔ_hol : HolderOnWith K α Δg (closedBall x₀ R) := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    rw [dist_eq_norm, hftc x hx, hftc y hy]
    have hint_pt (z : E) (hz : z ∈ closedBall x₀ R) :
        IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ g (z + (s * h) • e) e) volume 0 1 := by
      have hfd_cont : ContinuousOn (fun w ↦ fderiv ℝ g w e) U :=
        ((hg.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.clm_apply continuousOn_const)
      have hpath_cont : Continuous (fun s : ℝ ↦ z + (s * h) • e) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact (hfd_cont.comp hpath_cont.continuousOn
        fun s hs ↦ hsub (hmem z hz s hs)).intervalIntegrable
    rw [← intervalIntegral.integral_sub (hint_pt x hx) (hint_pt y hy)]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖fderiv ℝ g (x + (s * h) • e) e - fderiv ℝ g (y + (s * h) • e) e‖ ≤
          (K : ℝ) * dist x y ^ (α : ℝ) := by
      intro s hs
      have h1 := (holderOnWith_iff_dist_le.mp hhol)
        (x + (s * h) • e) (hmem x hx s (Set.uIoc_subset_uIcc hs))
        (y + (s * h) • e) (hmem y hy s (Set.uIoc_subset_uIcc hs))
      simpa [dist_eq_norm] using h1
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simpa [abs_of_nonneg zero_le_one] using h2
  exact ⟨hftc, hΔ_bdd, hΔ_hol⟩

/-- Second Fréchet derivative of a translated/scaled difference quotient
`w_h(y) = h⁻¹ * (u (y + h • e) - u y)`. -/
private theorem fderiv_fderiv_diffQuot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {e : E} {h : ℝ} {x : E} (hx : x ∈ U) (hxh : x + h • e ∈ U) :
    let w : E → ℝ := fun y ↦ h⁻¹ * (u (y + h • e) - u y)
    fderiv ℝ (fderiv ℝ w) x =
      h⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + h • e) - fderiv ℝ (fderiv ℝ u) x) := by
  intro w
  have hshift_cd : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y + h • e ∈ U := by
    have h1 : U ∈ 𝓝 x := hU.mem_nhds hx
    have h2 : (fun y ↦ y + h • e) ⁻¹' U ∈ 𝓝 x :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hxh)
    filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, hy2⟩
  have hfd1 : ∀ᶠ y in 𝓝 x,
      fderiv ℝ w y = h⁻¹ • (fderiv ℝ u (y + h • e) - fderiv ℝ u y) := by
    filter_upwards [hshift_cd] with y ⟨hy1, hy2⟩
    have hd1 : HasFDerivAt (fun z ↦ u (z + h • e)) (fderiv ℝ u (y + h • e)) y := by
      have hdu := ((hu.contDiffAt (hU.mem_nhds hy2)).differentiableAt (by norm_num)).hasFDerivAt
      simpa [Function.comp_def] using hdu.comp y ((hasFDerivAt_id y).add_const (h • e))
    have hd2 : HasFDerivAt u (fderiv ℝ u y) y :=
      ((hu.contDiffAt (hU.mem_nhds hy1)).differentiableAt (by norm_num)).hasFDerivAt
    exact ((hd1.sub hd2).const_mul h⁻¹).fderiv
  rw [Filter.EventuallyEq.fderiv_eq hfd1]
  have hdd1 : HasFDerivAt (fun z ↦ fderiv ℝ u (z + h • e))
      (fderiv ℝ (fderiv ℝ u) (x + h • e)) x := by
    have hdu2 := (hu.contDiffAt (hU.mem_nhds hxh)).hasFDerivAt_fderiv le_rfl
    simpa [Function.comp_def] using hdu2.comp x ((hasFDerivAt_id x).add_const (h • e))
  have hdd2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    (hu.contDiffAt (hU.mem_nhds hx)).hasFDerivAt_fderiv le_rfl
  exact ((hdd1.sub hdd2).const_smul h⁻¹).fderiv

/-- **Unified difference-quotient interior Schauder regularity step**:
if `u` is `C^{2, α}` on `ball x₀ (2 * R)` and for every small `0 < |h| < δ` the difference quotient
`w_h(y) = h⁻¹ * (u (y + h • e) - u y)` satisfies a uniformly elliptic PDE with uniform `α`-Hölder
coefficients and uniform `α`-Hölder right-hand side on `ball x₀ R`, then the directional derivative
`x ↦ fderiv ℝ u x e` is `C^{2, α}` on `ball x₀ (R / 4)`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_of_diffQuot
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {x₀ e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ ≤ 1)
    {R δ lam Lam M₁ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R / 4) (hM₁ : 0 ≤ M₁)
    {Ka Kf : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball x₀ (2 * R)))
    (hgrad : ∀ x ∈ closedBall x₀ ((3 / 2) * R), ‖fderiv ℝ u x‖ ≤ M₁)
    (hhol_u : ∀ ρ < 2 * R, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ))
    (hpde : ∀ h : ℝ, 0 < |h| → |h| < δ →
      ∃ a_h : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        UniformlyEllipticOn (ball x₀ R) a_h lam Lam ∧
        (∀ i j, HolderOnWith Ka α (fun x ↦ a_h x i j) (ball x₀ R)) ∧
        HolderOnWith Kf α
          (fun x ↦ ∑ i, ∑ j, a_h x i j •
            fderiv ℝ (fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • e) - u y))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ R)) :
    ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ u x e) (ball x₀ (R / 4)) ∧
      ∃ H : ℝ≥0, HolderOnWith H α
        (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x e)) (ball x₀ (R / 4)) := by
  have hα_le1 : α ≤ 1 := hα1.le
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have h2r : 2 * r = R := by dsimp only [r]; ring
  obtain ⟨C_sch, hC_sch_nn, hSch⟩ := exists_holderOnWith_iteratedFDeriv_two_closedBall_dim hd hα hα1
    lam Lam (Ka * (r ^ (α : ℝ)).toNNReal)
  set H_sch : ℝ≥0 := (C_sch * (r ^ (-(2 + (α : ℝ))) * M₁.toNNReal + Kf)).toNNReal
  -- Define the sequence of step sizes `h_k = (δ / 2) / (k + 1) → 0`.
  let hseq : ℕ → ℝ := fun k ↦ (δ / 2) / ((k : ℝ) + 1)
  have hh_pos (k : ℕ) : 0 < hseq k := div_pos (half_pos hδ) (by positivity)
  have hh_lt (k : ℕ) : |hseq k| < δ := by
    rw [abs_of_pos (hh_pos k)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (δ / 2) / ((k : ℝ) + 1)
        ≤ (δ / 2) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hk1
      _ = δ / 2 := div_one _
      _ < δ := half_lt_self hδ
  have hh_tendsto : Tendsto hseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k y ↦ (hseq k)⁻¹ * (u (y + hseq k • e) - u y)
  have hshift_mem (k : ℕ) {ρ : ℝ} (hρ : ρ ≤ (3 / 2) * R) {x : EuclideanSpace ℝ (Fin d)}
      (hx : x ∈ closedBall x₀ ρ) : x + hseq k • e ∈ ball x₀ (2 * R) := by
    rw [mem_closedBall] at hx
    rw [mem_ball]
    calc dist (x + hseq k • e) x₀
        ≤ dist (x + hseq k • e) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖hseq k • e‖ + dist x x₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = |hseq k| * ‖e‖ + dist x x₀ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ δ * 1 + ρ := by gcongr; exact (hh_lt k).le
      _ < 2 * R := by linarith
  have hw_cd2 (k : ℕ) : ContDiffOn ℝ 2 (w k) (ball x₀ R) := by
    have hshift : ContDiffOn ℝ 2 (fun y ↦ u (y + hseq k • e)) (ball x₀ R) :=
      hu.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy ↦
        hshift_mem k (by linarith) (ball_subset_closedBall hy)
    have hbase : ContDiffOn ℝ 2 u (ball x₀ R) := hu.mono (ball_subset_ball (by linarith))
    exact contDiffOn_const.mul (hshift.sub hbase)
  have hw_c0 (k : ℕ) : ∀ x ∈ ball x₀ R, |w k x| ≤ M₁ := by
    intro x hx
    have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        x + (s * hseq k) • e ∈ closedBall x₀ ((3 / 2) * R) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [mem_closedBall]
      have hx' : dist x x₀ < R := mem_ball.mp hx
      calc dist (x + (s * hseq k) • e) x₀
          ≤ dist (x + (s * hseq k) • e) x + dist x x₀ := dist_triangle _ _ _
        _ = |s * hseq k| * ‖e‖ + dist x x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ (1 * δ) * 1 + R := by
              have habs : |s * hseq k| ≤ 1 * δ := by
                rw [abs_mul, abs_of_nonneg hs.1]
                exact mul_le_mul hs.2 (hh_lt k).le (abs_nonneg _) zero_le_one
              gcongr
        _ ≤ (3 / 2) * R := by linarith
    have hconv : Convex ℝ (closedBall x₀ ((3 / 2) * R)) := convex_closedBall _ _
    have hdiff_cl : ∀ z ∈ closedBall x₀ ((3 / 2) * R), DifferentiableAt ℝ u z := fun z hz ↦
      (hu.contDiffAt (isOpen_ball.mem_nhds
        ((closedBall_subset_ball (by linarith : (3 / 2) * R < 2 * R)) hz))).differentiableAt
        (by norm_num)
    have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff_cl hgrad
      (mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith)))
      (by simpa using hseg 1 (Set.right_mem_uIcc))
    rw [Real.norm_eq_abs] at hlip
    have hdist_step : ‖x + hseq k • e - x‖ ≤ hseq k := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos k)]
      exact mul_le_of_le_one_right (hh_pos k).le he
    dsimp only [w]
    rw [abs_mul, abs_inv, abs_of_pos (hh_pos k)]
    calc (hseq k)⁻¹ * |u (x + hseq k • e) - u x|
        ≤ (hseq k)⁻¹ * (M₁ * ‖x + hseq k • e - x‖) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (hh_pos k).le)
      _ ≤ (hseq k)⁻¹ * (M₁ * hseq k) := by gcongr
      _ = M₁ := by field_simp [(hh_pos k).ne']
  have hw_local_hol (k : ℕ) : ∀ ρ < R, ∃ V : ℝ≥0,
      HolderOnWith V α (iteratedFDeriv ℝ 2 (w k)) (closedBall x₀ ρ) := by
    intro ρ hρ
    obtain ⟨V, hV⟩ := hhol_u (ρ + δ) (by linarith)
    have hV2 := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hV
    refine ⟨((hseq k)⁻¹.toNNReal) * (V + V),
      (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mp ?_⟩
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have hsub_rho : closedBall x₀ ρ ⊆ ball x₀ (2 * R) :=
      closedBall_subset_ball (by linarith)
    have hx_sh : x + hseq k • e ∈ closedBall x₀ (ρ + δ) := by
      rw [mem_closedBall] at hx ⊢
      calc dist (x + hseq k • e) x₀ ≤ dist (x + hseq k • e) x + dist x x₀ := dist_triangle _ _ _
        _ = |hseq k| * ‖e‖ + dist x x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ δ * 1 + ρ := by gcongr; exact (hh_lt k).le
        _ = ρ + δ := by ring
    have hy_sh : y + hseq k • e ∈ closedBall x₀ (ρ + δ) := by
      rw [mem_closedBall] at hy ⊢
      calc dist (y + hseq k • e) x₀ ≤ dist (y + hseq k • e) y + dist y x₀ := dist_triangle _ _ _
        _ = |hseq k| * ‖e‖ + dist y x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ δ * 1 + ρ := by gcongr; exact (hh_lt k).le
        _ = ρ + δ := by ring
    have hdx := fderiv_fderiv_diffQuot isOpen_ball hu (hsub_rho hx)
      (closedBall_subset_ball (by linarith) hx_sh)
    have hdy := fderiv_fderiv_diffQuot isOpen_ball hu (hsub_rho hy)
      (closedBall_subset_ball (by linarith) hy_sh)
    dsimp only [w] at hdx hdy ⊢
    rw [dist_eq_norm, hdx, hdy, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hh_pos k)]
    have h1 := (holderOnWith_iff_dist_le.mp hV2)
      (x + hseq k • e) hx_sh (y + hseq k • e) hy_sh
    have h2 := (holderOnWith_iff_dist_le.mp hV2)
      x (closedBall_subset_closedBall (by linarith) hx)
      y (closedBall_subset_closedBall (by linarith) hy)
    rw [dist_eq_norm] at h1 h2
    have hdist_sh : dist (x + hseq k • e) (y + hseq k • e) = dist x y := by simp [dist_eq_norm]
    rw [hdist_sh] at h1
    have htri : ‖(fderiv ℝ (fderiv ℝ u) (x + hseq k • e) - fderiv ℝ (fderiv ℝ u) x) -
          (fderiv ℝ (fderiv ℝ u) (y + hseq k • e) - fderiv ℝ (fderiv ℝ u) y)‖ ≤
        ‖fderiv ℝ (fderiv ℝ u) (x + hseq k • e) - fderiv ℝ (fderiv ℝ u) (y + hseq k • e)‖ +
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by
      have heq : (fderiv ℝ (fderiv ℝ u) (x + hseq k • e) - fderiv ℝ (fderiv ℝ u) x) -
          (fderiv ℝ (fderiv ℝ u) (y + hseq k • e) - fderiv ℝ (fderiv ℝ u) y) =
        (fderiv ℝ (fderiv ℝ u) (x + hseq k • e) - fderiv ℝ (fderiv ℝ u) (y + hseq k • e)) -
          (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) := by abel
      rw [heq]
      exact norm_sub_le _ _
    rw [NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal _ (inv_nonneg.mpr (hh_pos k).le),
      mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) (inv_nonneg.mpr (hh_pos k).le)
  -- Apply the scaled interior Schauder estimate to every `w k` on `closedBall x₀ (R / 2)`.
  have hw_hol (k : ℕ) :
      HolderOnWith H_sch α (iteratedFDeriv ℝ 2 (w k)) (closedBall x₀ r) := by
    obtain ⟨a_h, hellip, ha_hol, hrhs_hol⟩ :=
      hpde (hseq k) (by rw [abs_of_pos (hh_pos k)]; exact hh_pos k) (hh_lt k)
    have hKa_r : (Ka : ℝ) * r ^ (α : ℝ) ≤ (Ka * (r ^ (α : ℝ)).toNNReal : ℝ≥0) := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    have hsch_k := hSch hr (h2r.symm ▸ hellip) (h2r.symm ▸ ha_hol)
      (by exact_mod_cast hKa_r) (h2r.symm ▸ hw_cd2 k)
      (fun x hx ↦ by
        rw [Real.coe_toNNReal M₁ hM₁]
        exact hw_c0 k x (h2r ▸ hx))
      (fun ρ hρ ↦ hw_local_hol k ρ (h2r ▸ hρ))
      (h2r.symm ▸ hrhs_hol)
    exact hsch_k
  -- Interpolate uniform `C¹` and `C²` bounds on `closedBall x₀ (R / 4)` with `ε = R / 8`.
  set ε : ℝ := R / 8
  have hε : 0 < ε := by positivity
  set M_tot : ℝ := max M₁ (max (M₁ / ε + H_sch * ε ^ (1 + (α : ℝ)))
    (2 * M₁ / ε ^ 2 + 3 * H_sch * ε ^ (α : ℝ)))
  have hM_tot_nn : 0 ≤ M_tot := le_trans hM₁ (le_max_left _ _)
  have hw_C2 (k : ℕ) : ∀ x ∈ closedBall x₀ (R / 4),
      |w k x| ≤ M_tot ∧ ‖fderiv ℝ (w k) x‖ ≤ M_tot ∧ ‖iteratedFDeriv ℝ 2 (w k) x‖ ≤ M_tot := by
    intro x hx
    have hx_ball : x ∈ ball x₀ R := closedBall_subset_ball (by linarith) hx
    have hball_2e : closedBall x (2 * ε) ⊆ closedBall x₀ r := fun y hy ↦ by
      rw [mem_closedBall] at hx hy ⊢
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ ≤ 2 * ε + R / 4 := add_le_add hy hx
        _ = r := by simp [ε, r]; ring
    have hball_e : closedBall x ε ⊆ closedBall x₀ r :=
      (closedBall_subset_closedBall (by linarith)).trans hball_2e
    have hM_on : ∀ y ∈ closedBall x₀ r, ‖w k y‖ ≤ M₁ := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact hw_c0 k y (closedBall_subset_ball (by simp [r]; linarith) hy)
    have h0 : |w k x| ≤ M_tot := (hw_c0 k x hx_ball).trans (le_max_left _ _)
    have h1 : ‖fderiv ℝ (w k) x‖ ≤ M_tot := by
      have := (hw_hol k).norm_fderiv_le_of_contDiffOn isOpen_ball (hw_cd2 k)
        (closedBall_subset_ball (by simp [r]; linarith)) hM_on hε hball_e
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 : ‖iteratedFDeriv ℝ 2 (w k) x‖ ≤ M_tot := by
      have := (hw_hol k).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball (hw_cd2 k)
        (closedBall_subset_ball (by simp [r]; linarith)) hM_on hε hball_2e
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨h0, h1, h2⟩
  -- Extract a `C²`-convergent subsequence on `closedBall x₀ (R / 4)`.
  obtain ⟨φ, v₀, _, _, hφ_mono, hlim0, _, _, hv₀_cd2, _, _, hv₀_hol⟩ :=
    exists_subseq_c2_tendsto_of_c2alpha_bound isOpen_ball (by positivity : 0 < R / 4)
      (closedBall_subset_ball (by linarith)) hα hα_le1 hM_tot_nn hw_cd2 hw_C2
      (fun k ↦ (hw_hol k).mono (closedBall_subset_closedBall (by simp [r]; linarith)))
  -- Identify the limit `v₀` with `x ↦ fderiv ℝ u x e` on `ball x₀ (R / 4)`.
  have hv₀_eq : EqOn v₀ (fun x ↦ fderiv ℝ u x e) (ball x₀ (R / 4)) := by
    intro x hx
    have hpt1 : Tendsto (fun k ↦ w (φ k) x) atTop (𝓝 (v₀ x)) :=
      hlim0.tendsto_at (ball_subset_closedBall hx)
    have hpt2 : Tendsto (fun k ↦ w (φ k) x) atTop (𝓝 (fderiv ℝ u x e)) := by
      have hdu : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e) := by
        simpa using ((hu.contDiffAt (isOpen_ball.mem_nhds
          (ball_subset_ball (by linarith) hx))).differentiableAt (by norm_num)).hasFDerivAt
      have hpath : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hcomp : HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (fderiv ℝ u x e) 0 := by
        simpa [Function.comp_def] using hdu.comp_hasDerivAt 0 hpath
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
      have hh_sub : Tendsto (fun k ↦ hseq (φ k)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hh_tendsto.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall fun k ↦ (hh_pos (φ k)).ne')
      simpa [w, smul_eq_mul, Function.comp_def] using hslope.comp hh_sub
    exact tendsto_nhds_unique hpt1 hpt2
  have hcd2_dir : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ u x e) (ball x₀ (R / 4)) :=
    hv₀_cd2.congr hv₀_eq.symm
  have hhol_dir : HolderOnWith H_sch α (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x e))
      (ball x₀ (R / 4)) := by
    rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two] at hv₀_hol ⊢
    refine holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_
    have hev_x : v₀ =ᶠ[𝓝 x] (fun z ↦ fderiv ℝ u z e) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀ (R / 4), isOpen_ball.mem_nhds hx, hv₀_eq⟩
    have hev_y : v₀ =ᶠ[𝓝 y] (fun z ↦ fderiv ℝ u z e) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀ (R / 4), isOpen_ball.mem_nhds hy, hv₀_eq⟩
    have h2x : fderiv ℝ (fderiv ℝ v₀) x = fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z e)) x :=
      hev_x.fderiv.fderiv_eq
    have h2y : fderiv ℝ (fderiv ℝ v₀) y = fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z e)) y :=
      hev_y.fderiv.fderiv_eq
    rw [← h2x, ← h2y]
    exact (holderOnWith_iff_dist_le.mp hv₀_hol) x hx y hy
  exact ⟨hcd2_dir, H_sch, hhol_dir⟩

end DiffQuotSchauder

/-! ### Section 2: Linear Elliptic `C^{m, α} → C^{m+2, α}` Bootstrap -/

section LinearEllipticBootstrap

/-- Local `C^{2, α}` on balls around every point of an open set `U` patches to
`IsCkHolderOn α U 2`. -/
theorem isCkHolderOn_two_of_locally_c2alpha
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hloc : ∀ x₀ ∈ U, ∃ r > 0, ball x₀ r ⊆ U ∧ ContDiffOn ℝ 2 f (ball x₀ r) ∧
      ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ 2 f) (ball x₀ r)) :
    IsCkHolderOn α U 2 f := by
  have hcd2 : ContDiffOn ℝ 2 f U := fun x hx ↦ by
    obtain ⟨r, hr, _, hcd, _⟩ := hloc x hx
    exact (hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffWithinAt
  refine isCkHolderOn_two_of_contDiffOn_two_holder hU hcd2 fun K hK hKc ↦ ?_
  have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 f) K := by
    have hcontU : ContinuousOn (iteratedFDeriv ℝ 2 f) U := by
      have h := hcd2.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hU.uniqueDiffOn
      exact h.congr fun x hx ↦ (iteratedFDerivWithin_of_isOpen 2 hU hx).symm
    exact hcontU.mono hK
  refine exists_holderOnWith_of_locally_holder hKc hcont2 fun x hx ↦ ?_
  obtain ⟨r, hr, _, _, H, hH⟩ := hloc x (hK hx)
  exact ⟨r, hr, H, hH.mono inter_subset_right⟩

/-- Helper: product of two bounded `α`-Hölder real functions on a set `s` is `α`-Hölder. -/
private theorem holderOnWith_mul_of_bdd {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {α Cf Cg : ℝ≥0} {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) {f g : X → ℝ}
    (hf : HolderOnWith Cf α f s) (hg : HolderOnWith Cg α g s)
    (hbf : ∀ x ∈ s, |f x| ≤ Mf) (hbg : ∀ x ∈ s, |g x| ≤ Mg) :
    HolderOnWith (Mf.toNNReal * Cg + Mg.toNNReal * Cf) α (fun x ↦ f x * g x) s := by
  rw [holderOnWith_iff_dist_le] at hf hg ⊢
  intro x hx y hy
  have h1 := hf x hx y hy
  have h2 := hg x hx y hy
  rw [Real.dist_eq] at h1 h2 ⊢
  have heq : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [heq]
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Mf * ((Cg : ℝ) * dist x y ^ (α : ℝ)) + ((Cf : ℝ) * dist x y ^ (α : ℝ)) * Mg := by
          gcongr
          · exact hbf x hx
          · exact hbg y hy
    _ = ((Mf.toNNReal * Cg + Mg.toNNReal * Cf : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
            Real.coe_toNNReal Mf hMf, Real.coe_toNNReal Mg hMg]
          ring

/-- Helper: base step `C^{2, α} → C^{3, α}` of the linear elliptic bootstrap via difference
quotients. -/
private theorem isCkHolderOn_three_of_linear_elliptic
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hellip : ∀ x₀ ∈ U, ∃ r > 0, ∃ lam Lam : ℝ, ball x₀ r ⊆ U ∧
      UniformlyEllipticOn (ball x₀ r) a lam Lam)
    {f u : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : ∀ i j, IsCkHolderOn α U 1 (fun x ↦ a x i j))
    (hf : IsCkHolderOn α U 1 f)
    (hu : IsCkHolderOn α U 2 u)
    (hpde : ∀ x ∈ U, ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) :
    IsCkHolderOn α U 3 u := by
  have hα_le1 : α ≤ 1 := hα1.le
  refine isCkHolderOn_succ_of_basis_fderiv hU hα hα_le1 (isCkHolderOn_succ.mp hu).1 fun k ↦ ?_
  refine isCkHolderOn_two_of_locally_c2alpha hU fun x₀ hx₀ ↦ ?_
  obtain ⟨r₀, hr₀, lam, Lam, hr₀_sub, hellip_r₀⟩ := hellip x₀ hx₀
  set R : ℝ := r₀ / 3
  have hR : 0 < R := by positivity
  have hcl2R_sub : closedBall x₀ (2 * R) ⊆ U :=
    (closedBall_subset_ball (by simp [R]; linarith)).trans hr₀_sub
  have hball2R_sub : ball x₀ (2 * R) ⊆ U := ball_subset_closedBall.trans hcl2R_sub
  have hcl2R_comp : IsCompact (closedBall x₀ (2 * R)) := isCompact_closedBall _ _
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have he_norm : ‖e‖ ≤ 1 := by
    have h1 : ‖e‖ = 1 := by simp [e]
    exact h1.le
  -- Extract uniform bounds on `closedBall x₀ (2 * R)` for `a, ∂_k a, f, ∂_k f, Du, D²u`.
  have hu_cd2 : ContDiffOn ℝ 2 u U := hu.contDiffOn hU
  have hgrad_cont : ContinuousOn (fderiv ℝ u) (closedBall x₀ (2 * R)) :=
    (hu_cd2.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn.mono hcl2R_sub
  obtain ⟨M₁_raw, hM₁_raw⟩ := hcl2R_comp.exists_bound_of_continuousOn hgrad_cont
  set M₁ : ℝ := max M₁_raw 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hgrad_bdd : ∀ x ∈ closedBall x₀ ((3 / 2) * R), ‖fderiv ℝ u x‖ ≤ M₁ := fun x hx ↦
    (hM₁_raw x (closedBall_subset_closedBall (by linarith) hx)).trans (le_max_left _ _)
  have hhol_u_ball : ∀ ρ < 2 * R, ∃ V : ℝ≥0,
      HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ) := by
    intro ρ hρ
    have hKsub : closedBall x₀ ρ ⊆ U := (closedBall_subset_ball hρ).trans hball2R_sub
    have hKcomp : IsCompact (closedBall x₀ ρ) := isCompact_closedBall _ _
    have hentry (i j : Fin d) : ∃ C : ℝ≥0,
        HolderOnWith C α (fun x ↦ fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (closedBall x₀ ρ) := by
      obtain ⟨C, hC⟩ := (isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp
        ((isCkHolderOn_succ.mp hu).2 (EuclideanSpace.single j 1))).2
          (EuclideanSpace.single i 1))).2 _ hKsub hKcomp
      refine ⟨C, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
      have hcongr (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ U) :
          fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1)) z
              (EuclideanSpace.single i 1) := by
        have hhas : HasFDerivAt (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1))
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
              (fderiv ℝ (fderiv ℝ u) z)) z := by
          simpa [Function.comp_def] using
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp z
              ((hu_cd2.contDiffAt (hU.mem_nhds hz)).hasFDerivAt_fderiv le_rfl)
        rw [hhas.fderiv]
        rfl
      rw [hcongr x (hKsub hx), hcongr y (hKsub hy)]
      exact (holderOnWith_iff_dist_le.mp hC) x hx y hy
    choose Cij hCij using hentry
    refine ⟨(∑ i : Fin d, ∑ j : Fin d, Cij i j),
      (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mp ?_⟩
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext p; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hw : w = ∑ j : Fin d, w j • EuclideanSpace.single j (1 : ℝ) := by
      ext p; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hexp : (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) v w =
        ∑ i : Fin d, ∑ j : Fin d, v i * w j *
          (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_apply]
      ring
    rw [hexp]
    have hvi (i : Fin d) : |v i| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hwj (j : Fin d) : |w j| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
    calc ‖∑ i : Fin d, ∑ j : Fin d, v i * w j *
            (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            ‖v i * w j * (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) -
              fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
            ‖v‖ * ‖w‖ * ((Cij i j : ℝ) * dist x y ^ (α : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hij := (holderOnWith_iff_dist_le.mp (hCij i j)) x hx y hy
          rw [Real.dist_eq] at hij
          gcongr
          · exact hvi i
          · exact hwj j
      _ = ((∑ i : Fin d, ∑ j : Fin d, Cij i j : ℝ≥0) : ℝ) *
            dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
          push_cast
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- Uniform `α`-Hölder constant `Ka` for `a_{ij}` on `ball x₀ R`.
  have ha_hol_each (i j : Fin d) :
      ∃ C : ℝ≥0, HolderOnWith C α (fun x ↦ a x i j) (closedBall x₀ (2 * R)) :=
    (isCkHolderOn_zero.mp ((ha i j).of_succ hU hα hα_le1)).2 _ hcl2R_sub hcl2R_comp
  choose Ka_ij hKa_ij using ha_hol_each
  set Ka : ℝ≥0 := ∑ i : Fin d, ∑ j : Fin d, Ka_ij i j
  have ha_hol_unif (i j : Fin d) : HolderOnWith Ka α (fun x ↦ a x i j) (ball x₀ R) :=
    ((hKa_ij i j).mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (ε₁ := R) (ε₂ := 2 * R) (by linarith)))).mono_const <| by
        refine le_trans (Finset.single_le_sum (f := fun j ↦ Ka_ij i j)
          (fun _ _ ↦ zero_le) (Finset.mem_univ j)) ?_
        exact Finset.single_le_sum (f := fun i ↦ ∑ j, Ka_ij i j)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  -- Uniform bounds for `∂_k f` and `∂_k a_{ij}` on `closedBall x₀ (2 * R)`.
  obtain ⟨Kf_der, hKf_der⟩ :=
    (isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp hf).2 e)).2 _ hcl2R_sub hcl2R_comp
  obtain ⟨Mf_raw, hMf_raw⟩ := hcl2R_comp.exists_bound_of_continuousOn
    ((isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp hf).2 e)).1.mono hcl2R_sub)
  have ha_der_hol_each (i j : Fin d) :
      ∃ C : ℝ≥0, HolderOnWith C α (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x e)
        (closedBall x₀ (2 * R)) :=
    (isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp (ha i j)).2 e)).2 _ hcl2R_sub hcl2R_comp
  choose Ka_der hKa_der using ha_der_hol_each
  have ha_der_bdd_each (i j : Fin d) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall x₀ (2 * R),
        ‖fderiv ℝ (fun y ↦ a y i j) x e‖ ≤ M := by
    obtain ⟨M, hM⟩ := hcl2R_comp.exists_bound_of_continuousOn
      ((isCkHolderOn_zero.mp ((isCkHolderOn_succ.mp (ha i j)).2 e)).1.mono hcl2R_sub)
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose Ma_der hMa_der_nn hMa_der using ha_der_bdd_each
  -- Uniform `C⁰` and `α`-Hölder bounds on `D²u e_i e_j` on `closedBall x₀ ((3 / 2) * R)`.
  obtain ⟨V_u, hV_u⟩ := hhol_u_ball ((3 / 2) * R) (by linarith)
  have hV_u2 := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hV_u
  have hd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall x₀ ((3 / 2) * R)) :=
    ((hu_cd2.fderiv_of_isOpen hU (m := 1) (by norm_num)).fderiv_of_isOpen hU (m := 0)
      (by norm_num)).continuousOn.mono
      ((closedBall_subset_closedBall (by linarith)).trans hcl2R_sub)
  obtain ⟨Md2_raw, hMd2_raw⟩ :=
    (isCompact_closedBall x₀ ((3 / 2) * R)).exists_bound_of_continuousOn hd2_cont
  set Md2 : ℝ := max Md2_raw 0
  have hMd2_nn : 0 ≤ Md2 := le_max_right _ _
  set Kf_tot : ℝ≥0 :=
    Kf_der + ∑ i : Fin d, ∑ j : Fin d,
      ((Ma_der i j).toNNReal * V_u + Md2.toNNReal * Ka_der i j)
  have hellip_R : UniformlyEllipticOn (ball x₀ R) a lam Lam := by
    obtain ⟨h1, h2, h3⟩ := TauCeti.PDE.uniformlyEllipticOn_iff.mp hellip_r₀
    exact TauCeti.PDE.uniformlyEllipticOn_iff.mpr
      ⟨h1, h2, fun {x} hx ↦ h3 (ball_subset_ball (by dsimp only [R]; linarith) hx)⟩
  -- Apply the difference-quotient Schauder step with `δ = R / 4`.
  have hres := exists_holderOnWith_iteratedFDeriv_two_of_diffQuot hd hα hα1 he_norm hR
    (by positivity : 0 < R / 4) le_rfl hM₁_nn
    (hu_cd2.mono hball2R_sub) hgrad_bdd hhol_u_ball
    (Ka := Ka) (Kf := Kf_tot) fun h hh0 hh_lt ↦ by
      refine ⟨a, hellip_R, ha_hol_unif, ?_⟩
      have hh_ne : h ≠ 0 := abs_pos.mp hh0
      have hh_leR : |h| ≤ R := hh_lt.le.trans (by linarith)
      have hΔf := holderOnWith_diffQuot_of_holderOnWith_fderiv hU hR hcl2R_sub he_norm
        (isCkHolderOn_succ.mp hf).1 hMf_raw hKf_der hh_ne hh_leR
      have hΔa (i j : Fin d) :=
        holderOnWith_diffQuot_of_holderOnWith_fderiv hU hR hcl2R_sub he_norm
          (isCkHolderOn_succ.mp (ha i j)).1 (hMa_der i j) (hKa_der i j)
          hh_ne hh_leR
      have hrhs_eq : EqOn
          (fun x ↦ ∑ i, ∑ j, a x i j •
            fderiv ℝ (fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • e) - u y))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (fun x ↦ h⁻¹ * (f (x + h • e) - f x) -
            ∑ i, ∑ j, (h⁻¹ * (a (x + h • e) i j - a x i j)) *
              fderiv ℝ (fderiv ℝ u) (x + h • e)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (ball x₀ R) := by
        intro x hx
        have hx_U : x ∈ U := hball2R_sub (ball_subset_ball (by linarith) hx)
        have hxh_cl : x + h • e ∈ closedBall x₀ ((3 / 2) * R) := by
          rw [mem_closedBall]
          calc dist (x + h • e) x₀ ≤ dist (x + h • e) x + dist x x₀ := dist_triangle _ _ _
            _ = |h| * ‖e‖ + dist x x₀ := by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            _ ≤ (R / 4) * 1 + R := by gcongr; exact (mem_ball.mp hx).le
            _ ≤ (3 / 2) * R := by linarith
        have hxh_U : x + h • e ∈ U :=
          hcl2R_sub (closedBall_subset_closedBall (by linarith) hxh_cl)
        have hd2_dq := fderiv_fderiv_diffQuot hU hu_cd2 hx_U hxh_U
        have hpde1 := hpde x hx_U
        have hpde2 := hpde (x + h • e) hxh_U
        simp only [smul_eq_mul, hd2_dq, smul_apply, sub_apply]
        have hlin : ∑ i, ∑ j, a x i j *
            (h⁻¹ * (fderiv ℝ (fderiv ℝ u) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              fderiv ℝ (fderiv ℝ u) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
          h⁻¹ * (∑ i, ∑ j, a (x + h • e) i j *
            fderiv ℝ (fderiv ℝ u) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            ∑ i, ∑ j, a x i j *
              fderiv ℝ (fderiv ℝ u) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          ∑ i, ∑ j, (h⁻¹ * (a (x + h • e) i j - a x i j)) *
            fderiv ℝ (fderiv ℝ u) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hlin, hpde1, hpde2]
      have hterm_hol (i j : Fin d) :
          HolderOnWith ((Ma_der i j).toNNReal * V_u + Md2.toNNReal * Ka_der i j) α
            (fun x ↦ (h⁻¹ * (a (x + h • e) i j - a x i j)) *
              fderiv ℝ (fderiv ℝ u) (x + h • e)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
            (ball x₀ R) := by
        have hshift_hol : HolderOnWith V_u α
            (fun x ↦ fderiv ℝ (fderiv ℝ u) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ R) := by
          rw [holderOnWith_iff_dist_le]
          intro x hx y hy
          have hx_cl : x + h • e ∈ closedBall x₀ ((3 / 2) * R) := by
            rw [mem_closedBall]
            calc dist (x + h • e) x₀ ≤ dist (x + h • e) x + dist x x₀ := dist_triangle _ _ _
              _ = |h| * ‖e‖ + dist x x₀ := by
                    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              _ ≤ (R / 4) * 1 + R := by gcongr; exact (mem_ball.mp hx).le
              _ ≤ (3 / 2) * R := by linarith
          have hy_cl : y + h • e ∈ closedBall x₀ ((3 / 2) * R) := by
            rw [mem_closedBall]
            calc dist (y + h • e) x₀ ≤ dist (y + h • e) y + dist y x₀ := dist_triangle _ _ _
              _ = |h| * ‖e‖ + dist y x₀ := by
                    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              _ ≤ (R / 4) * 1 + R := by gcongr; exact (mem_ball.mp hy).le
              _ ≤ (3 / 2) * R := by linarith
          have h1 := (holderOnWith_iff_dist_le.mp hV_u2) _ hx_cl _ hy_cl
          rw [dist_eq_norm] at h1
          have hds : dist (x + h • e) (y + h • e) = dist x y := by simp [dist_eq_norm]
          rw [hds] at h1
          rw [Real.dist_eq]
          have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
          have he2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
          have hsub : fderiv ℝ (fderiv ℝ u) (x + h • e)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              fderiv ℝ (fderiv ℝ u) (y + h • e)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            (fderiv ℝ (fderiv ℝ u) (x + h • e) - fderiv ℝ (fderiv ℝ u) (y + h • e))
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
          rw [hsub, ← Real.norm_eq_abs]
          calc ‖(fderiv ℝ (fderiv ℝ u) (x + h • e) - fderiv ℝ (fderiv ℝ u) (y + h • e))
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
              ≤ ‖(fderiv ℝ (fderiv ℝ u) (x + h • e) - fderiv ℝ (fderiv ℝ u) (y + h • e))
                  (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ u) (x + h • e) - fderiv ℝ (fderiv ℝ u) (y + h • e)‖ *
                  ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖fderiv ℝ (fderiv ℝ u) (x + h • e) - fderiv ℝ (fderiv ℝ u) (y + h • e)‖ := by
                  rw [he1, he2, mul_one, mul_one]
            _ ≤ (V_u : ℝ) * dist x y ^ (α : ℝ) := h1
        have hshift_bdd : ∀ x ∈ ball x₀ R,
            |fderiv ℝ (fderiv ℝ u) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ Md2 := by
          intro x hx
          have hx_cl : x + h • e ∈ closedBall x₀ ((3 / 2) * R) := by
            rw [mem_closedBall]
            calc dist (x + h • e) x₀ ≤ dist (x + h • e) x + dist x x₀ := dist_triangle _ _ _
              _ = |h| * ‖e‖ + dist x x₀ := by
                    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              _ ≤ (R / 4) * 1 + R := by gcongr; exact (mem_ball.mp hx).le
              _ ≤ (3 / 2) * R := by linarith
          have he1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
          have he2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ (fderiv ℝ u) (x + h • e)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
              ≤ ‖fderiv ℝ (fderiv ℝ u) (x + h • e) (EuclideanSpace.single i 1)‖ *
                  ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ u) (x + h • e)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
                  ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖fderiv ℝ (fderiv ℝ u) (x + h • e)‖ := by rw [he1, he2, mul_one, mul_one]
            _ ≤ Md2 := (hMd2_raw _ hx_cl).trans (le_max_left _ _)
        exact holderOnWith_mul_of_bdd (hMa_der_nn i j) hMd2_nn
          ((hΔa i j).2.2.mono ball_subset_closedBall) hshift_hol
          (fun x hx ↦ by simpa [Real.norm_eq_abs] using (hΔa i j).2.1 x (ball_subset_closedBall hx))
          hshift_bdd
      have hsum_hol : HolderOnWith
          (∑ i : Fin d, ∑ j : Fin d, ((Ma_der i j).toNNReal * V_u + Md2.toNNReal * Ka_der i j))
          α
          (fun x ↦ ∑ i, ∑ j, (h⁻¹ * (a (x + h • e) i j - a x i j)) *
            fderiv ℝ (fderiv ℝ u) (x + h • e)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (ball x₀ R) :=
        holderOnWith_finset_sum_real Finset.univ _ _ fun i _ ↦
          holderOnWith_finset_sum_real Finset.univ _ _ fun j _ ↦ hterm_hol i j
      have hsub_hol : HolderOnWith Kf_tot α
          (fun x ↦ h⁻¹ * (f (x + h • e) - f x) -
            ∑ i, ∑ j, (h⁻¹ * (a (x + h • e) i j - a x i j)) *
              fderiv ℝ (fderiv ℝ u) (x + h • e)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (ball x₀ R) :=
        holderOnWith_sub_real (hΔf.2.2.mono ball_subset_closedBall) hsum_hol
      exact holderOnWith_iff_dist_le.mpr fun x hx y hy ↦
        (congrArg₂ dist (hrhs_eq hx) (hrhs_eq hy)).trans_le
          ((holderOnWith_iff_dist_le.mp hsub_hol) x hx y hy)
  exact ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hball2R_sub, hres⟩

/-- **Linear elliptic `C^{m, α} → C^{m+2, α}` regularity bootstrap**:
if `u ∈ IsCkHolderOn α U 2` solves a locally uniformly elliptic non-divergence PDE
`∑ i j, a_{ij}(x) ∂_i ∂_j u(x) = f(x)` with coefficients `a_{ij}` and right-hand side `f` in
`IsCkHolderOn α U m` (`0 < α < 1`), then `u ∈ IsCkHolderOn α U (m + 2)`. -/
theorem isCkHolderOn_add_two_of_linear_elliptic
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hellip : ∀ x₀ ∈ U, ∃ r > 0, ∃ lam Lam : ℝ, ball x₀ r ⊆ U ∧
      UniformlyEllipticOn (ball x₀ r) a lam Lam) :
    ∀ {m : ℕ} {f u : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ i j, IsCkHolderOn α U m (fun x ↦ a x i j)) →
      IsCkHolderOn α U m f →
      IsCkHolderOn α U 2 u →
      (∀ x ∈ U, ∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f x) →
      IsCkHolderOn α U (m + 2) u := by
  have hα_le1 : α ≤ 1 := hα1.le
  intro m
  induction m with
  | zero =>
    intro f u _ _ hu _
    exact hu
  | succ m ih =>
    cases m with
    | zero =>
      intro f u ha hf hu hpde
      exact isCkHolderOn_three_of_linear_elliptic hd hα hα1 hU hellip ha hf hu hpde
    | succ m =>
      -- Inductive step `m + 2`: differentiate the PDE classically in direction `e_k`.
      intro f u ha hf hu hpde
      have hu_prev : IsCkHolderOn α U (m + 1 + 2) u :=
        ih (fun i j ↦ (ha i j).of_succ hU hα hα_le1) (hf.of_succ hU hα hα_le1) hu hpde
      have hu_cd3 : ContDiffOn ℝ 3 u U :=
        (hu_prev.of_le hU hα hα_le1 (by omega : (3 : ℕ) ≤ m + 1 + 2)).contDiffOn hU
      have hu_cd2 : ContDiffOn ℝ 2 u U := hu_cd3.of_le (by norm_num)
      refine isCkHolderOn_succ_of_basis_fderiv hU hα hα_le1 (isCkHolderOn_succ.mp hu).1 fun k ↦ ?_
      set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
      -- Show `∂_k u` satisfies the differentiated linear elliptic PDE on `U`.
      have hderiv_pde : ∀ x ∈ U,
          ∑ i, ∑ j, a x i j *
            fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            fderiv ℝ f x e -
              ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x e *
                fderiv ℝ (fderiv ℝ u) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        intro x hx
        have hLHS_diff (i j : Fin d) :
            HasFDerivAt
              (fun y ↦ a y i j * fderiv ℝ (fderiv ℝ u) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
              ((a x i j) • fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x +
                (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)) • fderiv ℝ (fun y ↦ a y i j) x) x := by
          have hda : DifferentiableAt ℝ (fun y ↦ a y i j) x :=
            ((isCkHolderOn_succ.mp (ha i j)).1.contDiffAt (hU.mem_nhds hx)).differentiableAt
              (by norm_num)
          have hdu2 : DifferentiableAt ℝ
              (fun y ↦ fderiv ℝ (fderiv ℝ u) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x := by
            have hcd1_d2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) U :=
              (hu_cd3.fderiv_of_isOpen hU (m := 2) (by norm_num)).fderiv_of_isOpen hU (m := 1)
                (by norm_num)
            have hcd1_ij : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ (fderiv ℝ u) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) U :=
              (hcd1_d2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
            exact (hcd1_ij.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
          exact hda.hasFDerivAt.mul hdu2.hasFDerivAt
        have hsum_has : HasFDerivAt
            (fun y ↦ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
            (∑ i : Fin d, ∑ j : Fin d,
              ((a x i j) • fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x +
                (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)) • fderiv ℝ (fun y ↦ a y i j) x)) x :=
          HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hLHS_diff i j
        have hev : (fun y ↦ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 x] f :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hpde⟩
        have hf_eq : fderiv ℝ f x = ∑ i : Fin d, ∑ j : Fin d,
            ((a x i j) • fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x +
              (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) • fderiv ℝ (fun y ↦ a y i j) x) := by
          rw [← hev.fderiv_eq, hsum_has.fderiv]
        have hval := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L e) hf_eq
        simp only [sum_apply, add_apply, smul_apply, smul_eq_mul] at hval
        -- Commute third derivative `∂_e (∂_i ∂_j u) = ∂_i ∂_j (∂_e u)` for `C³` `u`.
        have hcomm (i j : Fin d) :
            fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x e =
              fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          have hcd3_at : ContDiffAt ℝ 3 u x := hu_cd3.contDiffAt (hU.mem_nhds hx)
          have hcd2_at : ContDiffAt ℝ 2 (fderiv ℝ u) x :=
            hcd3_at.fderiv_right (m := 2) (by norm_num)
          have hsymm_u (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U)
              (v w : EuclideanSpace ℝ (Fin d)) :
              fderiv ℝ (fderiv ℝ u) y v w = fderiv ℝ (fderiv ℝ u) y w v :=
            (hu_cd2.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by norm_num) v w
          have h3_lhs : HasFDerivAt
              (fun y ↦ fderiv ℝ (fderiv ℝ u) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
              ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
                ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
                  (EuclideanSpace.single i (1 : ℝ))).comp
                  (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := by
            have h3 := hcd2_at.hasFDerivAt_fderiv le_rfl
            have h2 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
              (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x h3
            have h1 := (ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x h2
            simpa [Function.comp_def] using h1
          have h3_rhs_aux : ∀ᶠ y in 𝓝 x,
              fderiv ℝ (fun z ↦ fderiv ℝ u z e) y =
                (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) y) := by
            filter_upwards [hU.mem_nhds hx] with y hy
            have h : HasFDerivAt (fun z ↦ fderiv ℝ u z e)
                ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) y)) y := by
              simpa [Function.comp_def] using
                (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp y
                  ((hu_cd2.contDiffAt (hU.mem_nhds hy)).hasFDerivAt_fderiv le_rfl)
            exact h.fderiv
          have h3_rhs : HasFDerivAt (fderiv ℝ (fun z ↦ fderiv ℝ u z e))
              (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
                  (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ℝ)
                  (ContinuousLinearMap.apply ℝ ℝ e)).comp
                (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) x := by
            have h3 := hcd2_at.hasFDerivAt_fderiv le_rfl
            have h4 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ℝ)
              (ContinuousLinearMap.apply ℝ ℝ e)).hasFDerivAt.comp x h3
            exact h4.congr_of_eventuallyEq h3_rhs_aux
          rw [h3_lhs.fderiv, h3_rhs.fderiv]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            ContinuousLinearMap.compL_apply]
          have hsymm_12 :
              fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x e (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1) e
                (EuclideanSpace.single j 1) := by
            have h := hcd2_at.isSymmSndFDerivAt (by norm_num) e (EuclideanSpace.single i 1)
            exact congrArg
              (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) h
          have hsymm_23 :
              fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1) e
                (EuclideanSpace.single j 1) =
              fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) e := by
            have heq_fn : (fun y ↦ fderiv ℝ (fderiv ℝ u) y e (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
                fun y ↦ fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1) e := by
              filter_upwards [hU.mem_nhds hx] with y hy
              exact hsymm_u y hy e (EuclideanSpace.single j 1)
            have hL : HasFDerivAt
                (fun y ↦ fderiv ℝ (fderiv ℝ u) y e (EuclideanSpace.single j 1))
                ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
                  ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) e).comp
                    (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := by
              simpa [Function.comp_def] using
                (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
                  ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
                    e).hasFDerivAt.comp x (hcd2_at.hasFDerivAt_fderiv le_rfl))
            have hR : HasFDerivAt
                (fun y ↦ fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1) e)
                ((ContinuousLinearMap.apply ℝ ℝ e).comp
                  ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
                    (EuclideanSpace.single j (1 : ℝ))).comp
                    (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := by
              simpa [Function.comp_def] using
                (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x
                  ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
                    (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
                    (hcd2_at.hasFDerivAt_fderiv le_rfl))
            have hder_eq : fderiv ℝ
                (fun y ↦ fderiv ℝ (fderiv ℝ u) y e (EuclideanSpace.single j 1)) x =
              fderiv ℝ
                (fun y ↦ fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1) e) x :=
              heq_fn.fderiv_eq
            rw [hL.fderiv, hR.fderiv] at hder_eq
            simpa using congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
              L (EuclideanSpace.single i 1)) hder_eq
          rw [hsymm_12, hsymm_23]
        have hval' : fderiv ℝ f x e =
            ∑ i : Fin d, ∑ j : Fin d,
              (a x i j * fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y e)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            ∑ i : Fin d, ∑ j : Fin d,
              (fderiv ℝ (fun y ↦ a y i j) x e *
                fderiv ℝ (fderiv ℝ u) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
          rw [hval, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcomm i j]
          ring
        linarith
      -- Apply the induction hypothesis at order `m + 1` to `∂_k u`.
      have hrhs_reg : IsCkHolderOn α U (m + 1)
          (fun x ↦ fderiv ℝ f x e -
            ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x e *
              fderiv ℝ (fderiv ℝ u) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        refine ((isCkHolderOn_succ.mp hf).2 e).sub hU
          (IsCkHolderOn.finset_sum hU hα hα_le1 Finset.univ fun i _ ↦
            IsCkHolderOn.finset_sum hU hα hα_le1 Finset.univ fun j _ ↦ ?_)
        have hd2_reg : IsCkHolderOn α U (m + 1)
            (fun x ↦ fderiv ℝ (fderiv ℝ u) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
          refine ((isCkHolderOn_succ.mp
            ((isCkHolderOn_succ.mp hu_prev).2 (EuclideanSpace.single j 1))).2
              (EuclideanSpace.single i 1)).congr hU fun x hx ↦ ?_
          have h : HasFDerivAt (fun w ↦ fderiv ℝ u w (EuclideanSpace.single j 1))
              ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
                (fderiv ℝ (fderiv ℝ u) x)) x := by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
                ((hu_cd2.contDiffAt (hU.mem_nhds hx)).hasFDerivAt_fderiv le_rfl)
          dsimp only
          rw [h.fderiv]
          rfl
        exact ((isCkHolderOn_succ.mp (ha i j)).2 e).mul hU hα hα_le1 hd2_reg
      exact ih (fun i j ↦ (ha i j).of_succ hU hα hα_le1) hrhs_reg
        (((isCkHolderOn_succ.mp hu_prev).2 e).of_le hU hα hα_le1 (by omega)) hderiv_pde

end LinearEllipticBootstrap

end TauCeti.MongeAmpere

end
