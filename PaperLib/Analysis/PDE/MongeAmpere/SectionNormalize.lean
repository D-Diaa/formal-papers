module

public import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers
public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Unimodular Affine Section Normalization and `L^q` Right-Hand Side Scaling

This module provides two (under standard Lean axioms) normalization tools for strictly interior
Monge–Ampère sections
`S_u(y, h)` (`closure S_u(y, h) ⊆ Ω`):

1. **Unimodular affine normalization** (`mongeAmpere_interior_section_normalize`): there exist
   universal radii `0 < r₁ ≤ r₂` depending only on `n, lam, Lam` such that every strictly interior
   section `S_u(y, h)` admits a unimodular continuous linear equivalence `A` (`det A = 1`) with
   `ball 0 r₁ ⊆ (mongeAmpereSectionMap y h A) ⁻¹' S_u(y, h) ⊆ ball 0 r₂`.
2. **Operator norm control** (`opNorm_le_of_ball_subset_section`): if `ball y ρ ⊆ S_u(y, h)`,
   then `‖A‖ ≤ r₂ * √h / ρ`.
3. **General `L^q` scaling** (`mongeAmpereSectionRHS_memLp_and_eLpNorm_lq`): for all `1 ≤ q < ⊤`,
   `‖f'‖_{L^q(T⁻¹ S)} = h ^ (1 - n / (2 q)) * ‖f‖_{L^q(S)}`.

## Main declarations

* `TauCeti.PDE.mongeAmpere_interior_section_normalize`
* `TauCeti.PDE.opNorm_le_of_ball_subset_section`
* `TauCeti.PDE.mongeAmpereSectionRHS_memLp_and_eLpNorm_lq`
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

section Helpers

/-- Linear reflection flipping coordinate `0` in `EuclideanSpace ℝ (Fin n)` (`n > 0`):
an isometry of determinant `-1`. -/
private def coordZeroFlip {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let i₀ : Fin n := ⟨0, hn⟩
  let fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ if i = i₀ then -x i else x i)
  let lm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fn
      map_add' := fun x y ↦ by
        ext i; simp only [fn, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i; simp only [fn, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
  let leq : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := lm
      invFun := fn
      left_inv := fun x ↦ by
        ext i; simp only [lm, fn]; change (if i = i₀ then -(if i = i₀ then -x i else x i)
          else if i = i₀ then -x i else x i) = x i; split_ifs <;> simp
      right_inv := fun x ↦ by
        ext i; simp only [lm, fn]; change (if i = i₀ then -(if i = i₀ then -x i else x i)
          else if i = i₀ then -x i else x i) = x i; split_ifs <;> simp }
  leq.toContinuousLinearEquiv

private lemma coordZeroFlip_norm {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordZeroFlip hn x‖ = ‖x‖ := by
  have hsq : ‖coordZeroFlip hn x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(if i = ⟨0, hn⟩ then -x i else x i)‖ ^ 2 = ‖x i‖ ^ 2
    split_ifs <;> simp
  nlinarith [norm_nonneg (coordZeroFlip hn x), norm_nonneg x]

private lemma coordZeroFlip_det {n : ℕ} (hn : 0 < n) :
    (coordZeroFlip hn).toLinearMap.det = -1 := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (coordZeroFlip hn).toLinearMap =
      Matrix.diagonal (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (-1 : ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (if i = ⟨0, hn⟩ then -(EuclideanSpace.single j (1 : ℝ) i) else
      EuclideanSpace.single j (1 : ℝ) i) = _
    by_cases hij : i = j
    · subst hij
      simp only [EuclideanSpace.single, PiLp.single_apply, ite_true]
    · simp only [EuclideanSpace.single, PiLp.single_apply, hij, ite_false, neg_zero, ite_self]
  rw [hmat, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  simp only [ite_true]
  have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
      (if i = ⟨0, hn⟩ then (-1 : ℝ) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [hrest, mul_one]

/-- Subtracting an affine function leaves the Monge–Ampère determinant unchanged. -/
private lemma mongeAmpereDet_sub_affine_norm {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (v₀ : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    mongeAmpereDet (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) x = mongeAmpereDet u x := by
  have hfd_eq : fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ u w - innerSL ℝ v₀ := by
    filter_upwards [hΩ.mem_nhds hx] with w hw
    have hdu : DifferentiableAt ℝ u w :=
      (hu_cd.contDiffAt (hΩ.mem_nhds hw)).differentiableAt two_ne_zero
    have hdL : HasFDerivAt (fun z ↦ ⟪v₀, z⟫_ℝ + c₀) (innerSL ℝ v₀) w :=
      (innerSL ℝ v₀).hasFDerivAt.add_const c₀
    rw [fderiv_fun_sub hdu hdL.differentiableAt, hdL.fderiv]
  have hfd2_eq : fderiv ℝ (fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀))) x =
      fderiv ℝ (fderiv ℝ u) x := by
    rw [hfd_eq.fderiv_eq]
    have hdfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [fderiv_fun_sub hdfu (differentiableAt_const _), fderiv_const_apply, sub_zero]
  rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian]
  congr 1
  ext i j
  rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hfd2_eq]

/-- Supporting tangent-plane lower bound for a convex `C²` function on an open set `Ω`. -/
private lemma supporting_gradient_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ∀ x ∈ Ω, u y + ⟪∇ u y, x - y⟫_ℝ ≤ u x := fun x hx ↦ by
  have hdiff : DifferentiableAt ℝ u y :=
    (hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero
  have hderiv : HasDerivAt (fun r : ℝ ↦ u (y + r • (x - y))) ⟪∇ u y, x - y⟫_ℝ 0 := by
    have hline : HasDerivAt (fun r : ℝ ↦ y + r • (x - y)) (x - y) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - y)).const_add y
    have hfd0 : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (∇ u y))
        (y + (0 : ℝ) • (x - y)) := by
      simpa using hdiff.hasGradientAt.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hfd0.comp_hasDerivAt 0 hline
  have hlim : Tendsto (fun r : ℝ ↦ (u (y + r • (x - y)) - u y) / r) (𝓝[>] 0)
      (𝓝 ⟪∇ u y, x - y⟫_ℝ) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hle : ⟪∇ u y, x - y⟫_ℝ ≤ u x - u y := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hcomb : y + r • (x - y) = (1 - r) • y + r • x := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hu_conv.2 hy hx (show (0 : ℝ) ≤ 1 - r by linarith [hr.2]) hr.1.le (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    rw [div_le_iff₀ hr.1]
    linarith
  linarith

end Helpers

section Normalization

/-- **Unimodular affine normalization of strictly interior Monge–Ampère sections**:
given `n ≥ 1` and `0 < lam ≤ Lam`, there exist universal radii `0 < r₁ ≤ r₂` such that for
every bounded open convex `Ω`, every convex `u ∈ C²(Ω)` with `lam ≤ det D² u ≤ Lam`, every
`y ∈ Ω`, and every `h > 0` with `closure (S_u(y, h)) ⊆ Ω`, there exists a unimodular continuous
linear equivalence `A` (`A.toLinearMap.det = 1`) such that
`ball 0 r₁ ⊆ (mongeAmpereSectionMap y h A) ⁻¹' S_u(y, h) ⊆ ball 0 r₂`. -/
theorem mongeAmpere_interior_section_normalize {n : ℕ} (hn : 0 < n)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (r₁ r₂ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {y : EuclideanSpace ℝ (Fin n)} {h : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        y ∈ Ω → 0 < h →
        let S := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
        closure S ⊆ Ω →
        ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          A.toLinearMap.det = 1 ∧
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ mongeAmpereSectionMap y h A ⁻¹' S ∧
          mongeAmpereSectionMap y h A ⁻¹' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  obtain ⟨r₀, hr₀_pos, hnorm⟩ :=
    TauCeti.exists_affineEquiv_ball_subset_image_subset_ball (EuclideanSpace ℝ (Fin n))
  obtain ⟨C_eng, hC_eng⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume
      (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨C_lo, hC_lo⟩ :=
    TauCeti.exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure volume
      (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨C_hi, hC_hi⟩ :=
    TauCeti.exists_mul_measure_convexSection_sq_le_mul_ofReal_pow volume
      (E := EuclideanSpace ℝ (Fin n))
  let t₀ : ℝ := lam / (2 * ((C_eng : ℝ) + 1) * Lam)
  have ht₀_pos : 0 < t₀ := by positivity
  let r_cen : ℝ := (t₀ / (1 + t₀)) * r₀
  have hr_cen_pos : 0 < r_cen := by positivity
  -- Positive finite ball volumes in `EuclideanSpace ℝ (Fin n)`.
  let V_lo : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r_cen)).toReal
  let V_hi : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 2)).toReal
  have hV_lo_pos : 0 < V_lo :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr_cen_pos).ne' measure_ball_lt_top.ne
  have hV_hi_pos : 0 < V_hi :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 two_pos).ne' measure_ball_lt_top.ne
  -- Universal bounds on `s = |det L|^(1/n) * √h`.
  let K_lo : ℝ := ((C_lo : ℝ) + 1) * Lam
  have hK_lo_pos : 0 < K_lo := by positivity
  let K_hi : ℝ := ((C_hi : ℝ) + 1) / lam
  have hK_hi_pos : 0 < K_hi := by positivity
  let c_s : ℝ := (V_lo / Real.sqrt K_hi) ^ (n : ℝ)⁻¹
  let C_s : ℝ := (V_hi * Real.sqrt K_lo) ^ (n : ℝ)⁻¹
  have hc_s_pos : 0 < c_s := Real.rpow_pos_of_pos (by positivity) _
  have hC_s_pos : 0 < C_s := Real.rpow_pos_of_pos (by positivity) _
  let r₁ : ℝ := min (r_cen / C_s) (2 / c_s)
  let r₂ : ℝ := max (r_cen / C_s) (2 / c_s)
  refine ⟨r₁, r₂, lt_min (by positivity) (by positivity), min_le_max,
    fun {Ω u y h} hΩo hΩb hΩc hu_cd hu_conv hdet hy hh hclS ↦ ?_⟩
  classical
  set ℓy : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)
  set S := TauCeti.convexSection Ω u y ℓy h
  have hu_c : ContinuousOn u Ω := hu_cd.continuousOn
  have hS_open : IsOpen S :=
    TauCeti.isOpen_convexSection hΩo hu_c ℓy.continuous_of_finiteDimensional
  have hS_sub : S ⊆ Ω := TauCeti.convexSection_subset
  have hS_bdd : Bornology.IsBounded S := hΩb.subset hS_sub
  have hS_conv : Convex ℝ S := TauCeti.convex_convexSection hu_conv
  have hy_S : y ∈ S := TauCeti.mem_convexSection_iff.mpr ⟨hy, by simp [hh]⟩
  have hsupp : ∀ x ∈ Ω, u y + (ℓy x - ℓy y) ≤ u x := fun x hx ↦ by
    have := supporting_gradient_le hΩo hu_cd hu_conv hy x hx
    simpa [ℓy, inner_sub_right] using this
  -- Step 1: Affine normalization `ball 0 r₀ ⊆ T₀ '' S ⊆ ball 0 1`.
  obtain ⟨T₀, hT₀_lo, hT₀_hi⟩ := hnorm S hS_conv hS_bdd ⟨y, hS_open.interior_eq.symm ▸ hy_S⟩
  -- Step 2: Centering at `y` via chord balance `y + t₀ • (y - z) ∈ S`.
  have hbal : ∀ z ∈ S, y + t₀ • (y - z) ∈ S := by
    set v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ u w - (u y + ⟪∇ u y, w - y⟫_ℝ) - h
    have hv₀_cd : ContDiffOn ℝ 2 v₀ S := by
      have heq : v₀ = fun w ↦ u w - (⟪∇ u y, w⟫_ℝ + (u y - ⟪∇ u y, y⟫_ℝ + h)) := by
        ext w; simp only [v₀, inner_sub_right]; ring
      rw [heq]
      have haff : ContDiff ℝ 2 (fun w ↦ ⟪∇ u y, w⟫_ℝ + (u y - ⟪∇ u y, y⟫_ℝ + h)) :=
        ((innerSL ℝ (∇ u y)).contDiff.of_le le_top).add contDiff_const
      exact (hu_cd.mono hS_sub).sub haff.contDiffOn
    have hv₀_conv : ConvexOn ℝ S v₀ := by
      have heq : v₀ = fun w ↦ u w + (-ℓy) w + (ℓy y - u y - h) := by
        ext w; simp only [v₀, ℓy, LinearMap.neg_apply, innerₗ_apply_apply, inner_sub_right]; ring
      rw [heq]
      exact TauCeti.convexOn_convexSection_add_linearMap hu_conv (-ℓy) (ℓy y - u y - h)
    have hv₀_c : ContinuousOn v₀ (closure S) := by
      have heq : v₀ = fun w ↦ u w + (-ℓy) w + (ℓy y - u y - h) := by
        ext w; simp only [v₀, ℓy, LinearMap.neg_apply, innerₗ_apply_apply, inner_sub_right]; ring
      rw [heq]
      exact TauCeti.continuousOn_closure_convexSection_add_linearMap hu_c
        (-ℓy).continuous_of_finiteDimensional hclS (ℓy y - u y - h)
    have hv₀_fr : ∀ z ∈ frontier S, v₀ z = 0 := fun z hz ↦ by
      have h := TauCeti.eq_of_mem_frontier_convexSection hΩo hu_c
        ℓy.continuous_of_finiteDimensional hclS hz
      simp only [v₀, ℓy, innerₗ_apply_apply, inner_sub_right] at h ⊢; linarith
    have hv₀_det : ∀ x ∈ S, lam ≤ mongeAmpereDet v₀ x ∧ mongeAmpereDet v₀ x ≤ Lam := fun x hx ↦ by
      have heq : v₀ = fun w ↦ u w - (⟪∇ u y, w⟫_ℝ + (u y - ⟪∇ u y, y⟫_ℝ + h)) := by
        ext w; simp only [v₀, inner_sub_right]; ring
      rw [heq, mongeAmpereDet_sub_affine_norm hΩo hu_cd _ _ (hS_sub hx)]
      exact hdet x (hS_sub hx)
    obtain ⟨hMA_lo, hMA_hi⟩ := ln_maMeas_bds_of_det_bds hS_open hv₀_cd hv₀_conv
      hlam.le hLam.le hv₀_det
    have hMA_hi_S : TauCeti.mongeAmpereMeasure volume
        (fun w ↦ if w ∈ S then (v₀ w : EReal) else ⊤) S ≤ Lam.toNNReal * volume S := by
      simpa [Measure.restrict_apply_self] using Measure.le_iff'.1 hMA_hi S
    have hlt : (C_eng : ℝ) * (Lam.toNNReal : ℝ) * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀ <
        (lam.toNNReal : ℝ) * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Real.coe_toNNReal Lam hLam.le, Real.coe_toNNReal lam hlam.le]
      have h1 : (C_eng : ℝ) * Lam * t₀ < lam := by
        have hsimp : (C_eng : ℝ) * Lam * t₀ =
            ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * lam := by
          simp only [t₀]; field_simp [hLam.ne', (show (C_eng : ℝ) + 1 ≠ 0 by positivity)]
        rw [hsimp]
        have hfrac : (C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [C_eng.coe_nonneg]
        nlinarith
      calc (C_eng : ℝ) * Lam * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀
          = ((C_eng : ℝ) * Lam * t₀) * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by ring
        _ < lam * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
            mul_lt_mul_of_pos_right h1 (pow_pos hh _)
    intro z hz
    exact hC_eng S v₀ lam.toNNReal Lam.toNNReal h h hS_open hS_bdd hv₀_conv hv₀_c hv₀_fr
      (fun w hw ↦ by
        have := supporting_gradient_le hΩo hu_cd hu_conv hy w (hS_sub hw)
        simp only [v₀]; linarith)
      hMA_lo hMA_hi_S y hy_S hh.le (by simp [v₀]) z hz t₀ ht₀_pos.le hlt
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    T₀.linear.toContinuousLinearEquiv
  have hL_apply : ∀ z, L (z - y) = T₀ z - T₀ y := fun z ↦ by
    change T₀.linear (z - y) = T₀ z - T₀ y
    exact T₀.toAffineMap.linear_apply_vsub z y
  have hS_cen_lo : ball (0 : EuclideanSpace ℝ (Fin n)) r_cen ⊆ (fun z ↦ L (z - y)) '' S := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    obtain ⟨x₀, hx₀_S, hx₀_eq⟩ := hT₀_lo (mem_ball_self hr₀_pos)
    set z₁ := y + t₀ • (y - x₀)
    have hz₁_S : z₁ ∈ S := hbal x₀ hx₀_S
    set w := ((1 + t₀) / t₀) • v
    have hw_ball : w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hv (show 0 < (1 + t₀) / t₀ by positivity)
      have hsimp : (1 + t₀) / t₀ * r_cen = r₀ := by
        simp only [r_cen]; field_simp [ht₀_pos.ne', (show (1 + t₀ : ℝ) ≠ 0 by positivity)]
      linarith
    obtain ⟨x₂, hx₂_S, hx₂_eq⟩ := hT₀_lo hw_ball
    set a₁ : ℝ := 1 / (1 + t₀)
    set a₂ : ℝ := t₀ / (1 + t₀)
    have hsum : a₁ + a₂ = 1 := by
      simp only [a₁, a₂]; field_simp [show (1 + t₀ : ℝ) ≠ 0 by positivity]
    set z := a₁ • z₁ + a₂ • x₂
    have hz_S : z ∈ S := hS_conv hz₁_S hx₂_S (by positivity) (by positivity) hsum
    refine ⟨z, hz_S, ?_⟩
    have hTz₁ : T₀ z₁ = (1 + t₀) • T₀ y := by
      have hlin : T₀ z₁ - T₀ y = t₀ • (T₀ y - T₀ x₀) := by
        have h1 : z₁ - y = t₀ • (y - x₀) := by simp [z₁]
        rw [← hL_apply, h1, map_smul,
          show L (y - x₀) = T₀ y - T₀ x₀ from T₀.toAffineMap.linear_apply_vsub y x₀]
      rw [hx₀_eq, sub_zero] at hlin
      calc T₀ z₁ = (T₀ z₁ - T₀ y) + T₀ y := (sub_add_cancel _ _).symm
        _ = t₀ • T₀ y + T₀ y := by rw [hlin]
        _ = (1 + t₀) • T₀ y := by rw [add_smul, one_smul, add_comm]
    have hTz : T₀ z = T₀ y + v := by
      have haff : T₀ z = a₁ • T₀ z₁ + a₂ • T₀ x₂ := by
        have h1 : z = AffineMap.lineMap z₁ x₂ a₂ := by
          rw [AffineMap.lineMap_apply_module]
          have ha1 : 1 - a₂ = a₁ := by linarith [hsum]
          rw [ha1]
        rw [h1, AffineEquiv.apply_lineMap, AffineMap.lineMap_apply_module]
        have ha1 : 1 - a₂ = a₁ := by linarith [hsum]
        rw [ha1]
      rw [haff, hTz₁, hx₂_eq, smul_smul, smul_smul]
      have h1 : a₁ * (1 + t₀) = 1 := by
        simp only [a₁]; field_simp [show (1 + t₀ : ℝ) ≠ 0 by positivity]
      have h2 : a₂ * ((1 + t₀) / t₀) = 1 := by
        simp only [a₂]; field_simp [ht₀_pos.ne', (show (1 + t₀ : ℝ) ≠ 0 by positivity)]
      rw [h1, h2, one_smul, one_smul]
    dsimp only
    rw [hL_apply, hTz, add_sub_cancel_left]
  have hS_cen_hi : (fun z ↦ L (z - y)) '' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hL_apply, mem_ball_zero_iff]
    have hz1 : ‖T₀ z‖ < 1 := by simpa using hT₀_hi (mem_image_of_mem T₀ hz)
    have hy1 : ‖T₀ y‖ < 1 := by simpa using hT₀_hi (mem_image_of_mem T₀ hy_S)
    linarith [norm_sub_le (T₀ z) (T₀ y)]
  -- Step 3: Two-sided volume comparison gives universal bounds `c_s ≤ |det L|^(1/n) * √h ≤ C_s`.
  set d : ℝ := |L.toLinearMap.det|
  have hd_pos : 0 < d := abs_pos.mpr fun h0 ↦ by
    have h1 : L.toLinearMap.det * L.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id by
        ext v; simp, LinearMap.det_id]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hvol_eq : volume ((fun z ↦ L (z - y)) '' S) = ENNReal.ofReal d * volume S := by
    have hcomp : (fun z ↦ L (z - y)) '' S = L.toLinearMap '' ((fun z ↦ z - y) '' S) := by
      ext w; simp [Set.mem_image]
    have hshift : (fun z ↦ z - y) '' S = (fun w ↦ w + y) ⁻¹' S := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [sub_add_cancel] using hz
      · intro hw; exact ⟨w + y, hw, add_sub_cancel_right w y⟩
    rw [hcomp, Measure.addHaar_image_linearMap volume L.toLinearMap, hshift,
      measure_preimage_add_right]
  have hS_vol_pos : 0 < volume S := hS_open.measure_pos volume ⟨y, hy_S⟩
  have hS_vol_lt : volume S < ⊤ := hS_bdd.measure_lt_top
  have hvol_lo_ball : ENNReal.ofReal V_lo ≤ ENNReal.ofReal d * volume S := by
    rw [← hvol_eq, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact measure_mono hS_cen_lo
  have hvol_hi_ball : ENNReal.ofReal d * volume S ≤ ENNReal.ofReal V_hi := by
    rw [← hvol_eq, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact measure_mono hS_cen_hi
  obtain ⟨hMA_u_lo, hMA_u_hi⟩ := ln_maMeas_bds_of_det_bds hΩo hu_cd hu_conv
    hlam.le hLam.le hdet
  have hvolS_sq_lo : h ^ n ≤ K_lo * (volume S).toReal ^ 2 := by
    have h1 := hC_lo Ω u y ℓy h hΩo hu_conv hy hS_bdd hclS
    have hMA_S : TauCeti.mongeAmpereMeasure volume
        (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) S ≤ Lam.toNNReal * volume S := by
      have hm := Measure.le_iff'.1 hMA_u_hi S
      rwa [smul_apply, smul_eq_mul, Measure.restrict_apply hS_open.measurableSet,
        inter_eq_left.mpr hS_sub] at hm
    have h2 : ENNReal.ofReal h ^ n ≤
        ENNReal.ofReal K_lo * (volume S) ^ 2 := by
      rw [finrank_euclideanSpace_fin] at h1
      calc ENNReal.ofReal h ^ n
          ≤ C_lo * volume S * (Lam.toNNReal * volume S) := h1.trans (by gcongr)
        _ = (C_lo * Lam.toNNReal : ℝ≥0∞) * volume S ^ 2 := by ring
        _ ≤ ENNReal.ofReal K_lo * volume S ^ 2 := by
            gcongr
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul C_lo.coe_nonneg, Real.coe_toNNReal Lam hLam.le]
            exact ENNReal.ofReal_le_ofReal (by simp only [K_lo]; nlinarith)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hS_vol_lt.ne)) h2
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hK_lo_pos.le, ENNReal.toReal_pow] at h3
    exact h3
  have hvolS_sq_hi : (volume S).toReal ^ 2 ≤ K_hi * h ^ n := by
    have h1 := hC_hi Ω u y ℓy h lam.toNNReal hΩo hu_conv hsupp hS_bdd hclS hMA_u_lo
    rw [finrank_euclideanSpace_fin] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, Real.coe_toNNReal lam hlam.le,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le] at h2
    have h3 : (volume S).toReal ^ 2 ≤ ((C_hi : ℝ) / lam) * h ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith
    have h4 : (C_hi : ℝ) / lam ≤ K_hi := by
      simp only [K_hi]; exact div_le_div_of_nonneg_right (by linarith) hlam.le
    exact h3.trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg hh.le n))
  have hS_toReal_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_vol_pos.ne' hS_vol_lt.ne
  have hvol_toReal_lo : V_lo ≤ d * (volume S).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_vol_lt.ne) hvol_lo_ball
    rwa [ENNReal.toReal_ofReal hV_lo_pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hd_pos.le] at h
  have hvol_toReal_hi : d * (volume S).toReal ≤ V_hi := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_hi_ball
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd_pos.le,
      ENNReal.toReal_ofReal hV_hi_pos.le] at h
  have hS_hi_sqrt : (volume S).toReal ≤ Real.sqrt K_hi * (Real.sqrt h) ^ n := by
    have h1 : (volume S).toReal ^ 2 ≤ (Real.sqrt K_hi * (Real.sqrt h) ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_hi_pos.le, ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt hh.le]
      exact hvolS_sq_hi
    nlinarith [hS_toReal_pos, show 0 ≤ Real.sqrt K_hi * (Real.sqrt h) ^ n by positivity]
  have hS_lo_sqrt : (Real.sqrt h) ^ n ≤ Real.sqrt K_lo * (volume S).toReal := by
    have h1 : ((Real.sqrt h) ^ n) ^ 2 ≤ (Real.sqrt K_lo * (volume S).toReal) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_lo_pos.le, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hh.le]
      exact hvolS_sq_lo
    nlinarith [show 0 ≤ (Real.sqrt h) ^ n by positivity,
      show 0 ≤ Real.sqrt K_lo * (volume S).toReal by positivity]
  set s : ℝ := d ^ (n : ℝ)⁻¹ * Real.sqrt h
  have hs_pos : 0 < s := by positivity
  have hs_pow : s ^ n = d * (Real.sqrt h) ^ n := by
    simp only [s, mul_pow, Real.rpow_inv_natCast_pow hd_pos.le hn.ne']
  have hs_lo : c_s ≤ s := by
    have h1 : V_lo / Real.sqrt K_hi ≤ s ^ n := by
      rw [hs_pow, div_le_iff₀ (Real.sqrt_pos.mpr hK_hi_pos)]
      have hm := mul_le_mul_of_nonneg_left hS_hi_sqrt hd_pos.le
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
    rwa [← Real.rpow_natCast s n, ← Real.rpow_mul hs_pos.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one] at h2
  have hs_hi : s ≤ C_s := by
    have h1 : s ^ n ≤ V_hi * Real.sqrt K_lo := by
      rw [hs_pow]
      have hm := mul_le_mul_of_nonneg_left hS_lo_sqrt hd_pos.le
      have h2 := mul_le_mul_of_nonneg_right hvol_toReal_hi (Real.sqrt_nonneg K_lo)
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
    rwa [← Real.rpow_natCast s n, ← Real.rpow_mul hs_pos.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one] at h2
  -- Step 4: Rescale `L` to unimodular `A` (`det A = 1`).
  set scale : ℝ := d ^ (-(n : ℝ)⁻¹)
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos hd_pos _
  let A₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 scale hscale_pos.ne'))
  have hA₀_det : |A₀.toLinearMap.det| = 1 := by
    have hlm : A₀.toLinearMap = scale • L.toLinearMap := by ext v; simp [A₀]
    rw [hlm, LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, abs_mul,
      abs_of_pos (pow_pos hscale_pos n)]
    have hsp : scale ^ n = d⁻¹ := by
      simp only [scale, Real.rpow_neg hd_pos.le, inv_pow,
        Real.rpow_inv_natCast_pow hd_pos.le hn.ne']
    rw [hsp]; exact inv_mul_cancel₀ hd_pos.ne'
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    if 0 ≤ A₀.toLinearMap.det then A₀ else A₀.trans (coordZeroFlip hn)
  have hA_det : A.toLinearMap.det = 1 := by
    by_cases hpos : 0 ≤ A₀.toLinearMap.det
    · simp only [A, hpos, ite_true]
      rwa [abs_of_nonneg hpos] at hA₀_det
    · simp only [A, hpos, ite_false]
      have hcomp : (A₀.trans (coordZeroFlip hn)).toLinearMap =
          (coordZeroFlip hn).toLinearMap.comp A₀.toLinearMap := by ext v; simp
      rw [hcomp, LinearMap.det_comp, coordZeroFlip_det hn]
      have hneg : A₀.toLinearMap.det = -1 := by
        rw [abs_of_neg (lt_of_not_ge hpos)] at hA₀_det; linarith
      rw [hneg]; ring
  have hA₀_apply : ∀ v, A₀ v = scale • L v := fun _ ↦ rfl
  have hA_norm : ∀ v, ‖(Real.sqrt h)⁻¹ • A v‖ = s⁻¹ * ‖L v‖ := fun v ↦ by
    have hAv : ‖A v‖ = scale * ‖L v‖ := by
      by_cases hpos : 0 ≤ A₀.toLinearMap.det
      · simp only [A, hpos, ite_true, hA₀_apply, norm_smul, Real.norm_of_nonneg hscale_pos.le]
      · simp only [A, hpos, ite_false, ContinuousLinearEquiv.trans_apply, coordZeroFlip_norm,
          hA₀_apply, norm_smul, Real.norm_of_nonneg hscale_pos.le]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h)), hAv, ← mul_assoc]
    congr 1
    simp only [s, scale, Real.rpow_neg hd_pos.le, mul_inv]
    ring
  have hA_bij_img : (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S =
      mongeAmpereSectionMap y h A ⁻¹' S :=
    image_normalizingMap_eq_preimage_sectionMap y hh A S
  refine ⟨A, hA_det, ?_, ?_⟩
  · rw [← hA_bij_img]
    intro w hw
    rw [mem_ball_zero_iff] at hw
    -- Pull back `w` through the orthogonal/sign factor `±I` to get `u_w` with `‖u_w‖ < r_cen`.
    let Q : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      if 0 ≤ A₀.toLinearMap.det then ContinuousLinearEquiv.refl ℝ _ else coordZeroFlip hn
    have hQ_norm : ∀ x, ‖Q x‖ = ‖x‖ := fun x ↦ by
      by_cases hpos : 0 ≤ A₀.toLinearMap.det
      · simp [Q, hpos]
      · simp [Q, hpos, coordZeroFlip_norm]
    have hA_eq_Q : ∀ x, (Real.sqrt h)⁻¹ • A x = s⁻¹ • Q (L x) := fun x ↦ by
      have hsc : (Real.sqrt h)⁻¹ * scale = s⁻¹ := by
        simp only [s, scale, Real.rpow_neg hd_pos.le, mul_inv]; ring
      by_cases hpos : 0 ≤ A₀.toLinearMap.det
      · simp only [A, Q, hpos, ite_true, hA₀_apply, ContinuousLinearEquiv.refl_apply,
          smul_smul, hsc]
      · simp only [A, Q, hpos, ite_false, ContinuousLinearEquiv.trans_apply, hA₀_apply,
          map_smul, smul_smul, hsc]
    set u_w := s • Q.symm w
    have hu_w_ball : u_w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_cen := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hQsym : ‖Q.symm w‖ = ‖w‖ := by
        have := hQ_norm (Q.symm w); simpa using this.symm
      rw [hQsym]
      have hlt : ‖w‖ < r_cen / C_s := hw.trans_le (min_le_left _ _)
      calc s * ‖w‖ ≤ C_s * ‖w‖ := mul_le_mul_of_nonneg_right hs_hi (norm_nonneg _)
        _ < C_s * (r_cen / C_s) := mul_lt_mul_of_pos_left hlt hC_s_pos
        _ = r_cen := mul_div_cancel₀ r_cen hC_s_pos.ne'
    obtain ⟨z, hz_S, hz_eq⟩ := hS_cen_lo hu_w_ball
    refine ⟨z, hz_S, ?_⟩
    dsimp only at hz_eq ⊢
    rw [hA_eq_Q, hz_eq]
    simp [u_w, map_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne']
  · rw [← hA_bij_img]
    rintro _ ⟨z, hz_S, rfl⟩
    rw [mem_ball_zero_iff, hA_norm]
    have hLz : ‖L (z - y)‖ < 2 := by
      have := hS_cen_hi (mem_image_of_mem (fun w ↦ L (w - y)) hz_S)
      simpa [mem_ball_zero_iff] using this
    have hinv_le : s⁻¹ ≤ c_s⁻¹ := (inv_le_inv₀ hs_pos hc_s_pos).mpr hs_lo
    calc s⁻¹ * ‖L (z - y)‖ < s⁻¹ * 2 := mul_lt_mul_of_pos_left hLz (inv_pos.mpr hs_pos)
      _ ≤ c_s⁻¹ * 2 := mul_le_mul_of_nonneg_right hinv_le zero_le_two
      _ = 2 / c_s := by rw [div_eq_inv_mul]
      _ ≤ r₂ := le_max_right _ _

/-- **Operator norm bound from an inscribed Euclidean ball**: if `ball y ρ ⊆ S` (`0 < ρ`) and
`(mongeAmpereSectionMap y h A) ⁻¹' S ⊆ ball 0 r₂`, then `‖A‖ ≤ r₂ * √h / ρ`. -/
theorem opNorm_le_of_ball_subset_section {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} {h ρ r₂ : ℝ}
    (hh : 0 < h) (hρ : 0 < ρ) (hr₂ : 0 ≤ r₂)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hball : ball y ρ ⊆ S)
    (hsub : mongeAmpereSectionMap y h A ⁻¹' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂) :
    ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ r₂ * Real.sqrt h / ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    suffices hle : ∀ t ∈ Ioo (0 : ℝ) ρ, t * ‖A v‖ ≤ r₂ * Real.sqrt h * ‖v‖ by
      have hρle : ρ * ‖A v‖ ≤ r₂ * Real.sqrt h * ‖v‖ := by
        refine le_of_tendsto (f := fun t : ℝ ↦ t * ‖A v‖) (x := 𝓝[<] ρ) ?_ ?_
        · exact (tendsto_id.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT hρ] with t ht
          exact hle t ht
      rw [div_mul_eq_mul_div, le_div_iff₀' hρ]
      exact hρle
    intro t ht
    set z := y + (t / ‖v‖) • v
    have hz_S : z ∈ S := by
      refine hball ?_
      have ht_nn : 0 ≤ t / ‖v‖ := div_nonneg ht.1.le hv_pos.le
      rw [mem_ball, dist_eq_norm, show z - y = (t / ‖v‖) • v by simp [z], norm_smul,
        Real.norm_of_nonneg ht_nn, div_mul_cancel₀ t hv_pos.ne']
      exact ht.2
    have hmem : (Real.sqrt h)⁻¹ • A (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
      refine hsub ?_
      rw [← image_normalizingMap_eq_preimage_sectionMap y hh A S]
      exact ⟨z, hz_S, rfl⟩
    have hc_nn : 0 ≤ (Real.sqrt h)⁻¹ * (t / ‖v‖) := by
      have ht_nn : 0 ≤ t / ‖v‖ := div_nonneg ht.1.le hv_pos.le
      positivity
    rw [mem_ball_zero_iff, show z - y = (t / ‖v‖) • v by simp [z], map_smul, smul_smul, norm_smul,
      Real.norm_of_nonneg hc_nn] at hmem
    have hmul := mul_lt_mul_of_pos_left hmem (mul_pos hs_pos hv_pos)
    have hsimp : Real.sqrt h * ‖v‖ * ((Real.sqrt h)⁻¹ * (t / ‖v‖) * ‖A v‖) = t * ‖A v‖ := by
      field_simp [hs_pos.ne', hv_pos.ne']
    linarith

/-- **General `L^q` right-hand side scaling under unimodular section rescaling**:
for `n ≥ 1`, `0 < h`, `det A = 1`, `MeasurableSet S`, and `1 ≤ q < ⊤`, we have
`MemLp f' q (volume.restrict (T⁻¹ S)) ↔ MemLp f q (volume.restrict S)` and
`eLpNorm f' q (volume.restrict (T⁻¹ S)) = h ^ (1 - n / (2 q)) * eLpNorm f q (volume.restrict S)`.
-/
theorem mongeAmpereSectionRHS_memLp_and_eLpNorm_lq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hdetA : A.toLinearMap.det = 1) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) :
    (MemLp (mongeAmpereSectionRHS f y h A) q
        (volume.restrict (mongeAmpereSectionMap y h A ⁻¹' S)) ↔
      MemLp f q (volume.restrict S)) ∧
    eLpNorm (mongeAmpereSectionRHS f y h A) q
        (volume.restrict (mongeAmpereSectionMap y h A ⁻¹' S)) =
      ENNReal.ofReal (h ^ (1 - (n : ℝ) / (2 * q.toReal))) *
        eLpNorm f q (volume.restrict S) := by
  set T := mongeAmpereSectionMap y h A
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hq_pos : 0 < q.toReal := by
    have h1 : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top hq1
    linarith
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt h) hs_pos.ne'))
  have hL_apply : ∀ z, L z = Real.sqrt h • A.symm z := fun _ ↦ rfl
  have hT_eq : ∀ z, T z = y + L z := fun z ↦ by
    rw [hL_apply]; exact mongeAmpereSectionMap_apply y h A z
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (L.toHomeomorph.trans (Homeomorph.addLeft y)).toMeasurableEquiv
  have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = T :=
    funext fun z ↦ (hT_eq z).symm
  have hT_meas : Measurable T := he_coe ▸ e.measurable
  have hdetA_symm : A.symm.toLinearMap.det = 1 := by
    have hmul : A.toLinearMap.det * A.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by
        ext v; simp, LinearMap.det_id]
    rwa [hdetA, one_mul] at hmul
  have hdetL : L.toLinearMap.det = (Real.sqrt h) ^ n := by
    rw [show L.toLinearMap = Real.sqrt h • A.symm.toLinearMap from
        LinearMap.ext fun v ↦ hL_apply v,
      LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, hdetA_symm, mul_one]
  have hmap_res : Measure.map T (volume.restrict (T ⁻¹' S)) =
      ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) • volume.restrict S := by
    have hmap_vol : Measure.map T volume = ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) • volume := by
      have hcomp : T = (fun w ↦ y + w) ∘ (L.toLinearMap : _ → _) := funext hT_eq
      rw [hcomp, ← Measure.map_map (measurable_const_add y)
          L.toLinearMap.continuous_of_finiteDimensional.measurable,
        Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdetL]; positivity),
        hdetL, abs_of_pos (by positivity), Measure.map_smul,
        Measure.IsAddLeftInvariant.map_add_left_eq_self]
      exact (measurable_const_add y).aemeasurable
    ext s hs
    rw [Measure.map_apply hT_meas hs, Measure.restrict_apply (hT_meas hs),
      smul_apply, Measure.restrict_apply hs, ← Set.preimage_inter,
      ← Measure.map_apply hT_meas (hs.inter hS), hmap_vol, smul_apply]
  have hc_ne0 : ENNReal.ofReal (((Real.sqrt h) ^ n)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hpow_calc : h * (((Real.sqrt h) ^ n)⁻¹) ^ (1 / q.toReal) =
      h ^ (1 - (n : ℝ) / (2 * q.toReal)) := by
    have hsqrt : (Real.sqrt h) ^ n = h ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
      congr 1; ring
    rw [hsqrt, ← Real.rpow_neg hh.le, ← Real.rpow_mul hh.le]
    conv_lhs => arg 1; rw [← Real.rpow_one h]
    rw [← Real.rpow_add hh]
    congr 1; ring
  have hcomp_norm : eLpNorm (f ∘ T) q (volume.restrict (T ⁻¹' S)) =
      ENNReal.ofReal ((((Real.sqrt h) ^ n)⁻¹) ^ (1 / q.toReal)) *
        eLpNorm f q (volume.restrict S) := by
    have h1 : eLpNorm (f ∘ T) q (volume.restrict (T ⁻¹' S)) =
        eLpNorm f q (Measure.map T (volume.restrict (T ⁻¹' S))) := by
      rw [← he_coe]
      exact (e.measurableEmbedding.eLpNorm_map_measure).symm
    rw [h1, hmap_res, eLpNorm_smul_measure_of_ne_zero hc_ne0, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.ofReal_rpow_of_pos (by positivity), smul_eq_mul]
  have heq_rhs : mongeAmpereSectionRHS f y h A = h • (f ∘ T) :=
    funext fun z ↦ mongeAmpereSectionRHS_apply f y h A z
  have hnorm : eLpNorm (mongeAmpereSectionRHS f y h A) q (volume.restrict (T ⁻¹' S)) =
      ENNReal.ofReal (h ^ (1 - (n : ℝ) / (2 * q.toReal))) *
        eLpNorm f q (volume.restrict S) := by
    rw [heq_rhs, eLpNorm_const_smul, hcomp_norm, Real.eNorm_eq_ofReal hh.le, ← mul_assoc,
      ← ENNReal.ofReal_mul hh.le, hpow_calc]
  refine ⟨?_, hnorm⟩
  have hcoeff_ne0 : ENNReal.ofReal (h ^ (1 - (n : ℝ) / (2 * q.toReal))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.rpow_pos_of_pos hh _
  rw [memLp_iff, memLp_iff, hnorm, ENNReal.mul_lt_top_iff]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ Or.inl ⟨ENNReal.ofReal_lt_top, hlt⟩⟩
  rcases hlt with ⟨-, hlt⟩ | h0 | h0
  · exact hlt
  · exact absurd h0 hcoeff_ne0
  · rw [h0]; exact ENNReal.zero_lt_top

end Normalization

end TauCeti.PDE

