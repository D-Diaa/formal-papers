module

public import PaperLib.Analysis.PrimitiveEquations.BaroclinicBound

/-!
# Cao–Titi Stage 3a and Shared Gradient Helpers: Uniform-in-`T` `‖∂_z v‖₂²` Bound

This module provides shared physical-space, barotropic, vertical-advection, and Parseval helpers
for Cao–Titi Stage 3, and proves **Stage 3a** (`peLocalSol_vertDeriv_bound`): testing against
`-∂_z² v`, integrating by parts in `z`, splitting `v = v̄ + ṽ`, and combining
`sq_integral_periodicBox_horiz_mul_sq_le` with `integral_periodicBox_trilinear_le` and Stage 2
(`peLocalSol_baroclinic_l6_comp_bound`) yields uniform-in-`T` bounds on
`sup_{t ∈ [0, T]} ‖∂_z v(t)‖₂²` and `∫₀ᵀ ‖∇ ∂_z v‖₂²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

@[expose] public section

noncomputable section

section GradientHelpers

/-- For a divergence-free `C¹` periodic 3D vector field `U` and a `C¹` periodic scalar `g`,
the advection quadratic form `∫_Ω (∑ r, U r * ∂_r g) * g` vanishes identically. -/
theorem setIntegral_periodicBox_advect_mul_self_eq_zero {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {U dU : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} {dg : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU_c : ∀ r, Continuous (U r)) (hdU_c : ∀ r, Continuous (dU r))
    (hU_per : ∀ r, IsBoxPeriodic L₁ L₂ h (U r))
    (hg_c : Continuous g) (hdg_c : ∀ r, Continuous (dg r))
    (hg_per : IsBoxPeriodic L₁ L₂ h g)
    (hUd : ∀ r x t, HasDerivAt (fun s ↦ U r (replaceCoord x r s)) (dU r (replaceCoord x r t)) t)
    (hgd : ∀ r x t, HasDerivAt (fun s ↦ g (replaceCoord x r s)) (dg r (replaceCoord x r t)) t)
    (hdiv : ∀ x, ∑ r : Fin 3, dU r x = 0) :
    ∫ x in periodicBox L₁ L₂ h, (∑ r : Fin 3, U r x * dg r x) * g x = 0 := by
  have hg2_per : IsBoxPeriodic L₁ L₂ h (fun x ↦ g x ^ 2) :=
    ⟨fun x ↦ by dsimp only; rw [hg_per.1],
      fun x ↦ by dsimp only; rw [hg_per.2.1],
      fun x ↦ by dsimp only; rw [hg_per.2.2]⟩
  have hibp : ∀ r : Fin 3,
      2 * ∫ x in periodicBox L₁ L₂ h, U r x * dg r x * g x =
        -∫ x in periodicBox L₁ L₂ h, dU r x * g x ^ 2 := fun r ↦ by
    have h1 := setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh r
      (f := fun x ↦ g x ^ 2) (f' := fun x ↦ 2 * g x * dg r x) (g := U r) (g' := dU r)
      (hg_c.pow 2) ((continuous_const.mul hg_c).mul (hdg_c r)) (hU_c r) (hdU_c r)
      hg2_per (hU_per r)
      (fun x t ↦ (HasDerivAt.fun_pow (hgd r x t) 2).congr_deriv (by norm_num)) (hUd r)
    have hrew1 : (fun x ↦ 2 * g x * dg r x * U r x) =
        fun x ↦ 2 * (U r x * dg r x * g x) := by ext x; ring
    have hrew2 : (fun x ↦ g x ^ 2 * dU r x) = fun x ↦ dU r x * g x ^ 2 := by ext x; ring
    rw [hrew1, integral_const_mul, hrew2] at h1
    exact h1
  have hsum : 2 * ∫ x in periodicBox L₁ L₂ h, (∑ r : Fin 3, U r x * dg r x) * g x =
      -∫ x in periodicBox L₁ L₂ h, (∑ r : Fin 3, dU r x) * g x ^ 2 := by
    have hlhs : (fun x ↦ (∑ r : Fin 3, U r x * dg r x) * g x) =
        fun x ↦ ∑ r : Fin 3, U r x * dg r x * g x := by
      ext x; rw [Finset.sum_mul]
    have hrhs : (fun x ↦ (∑ r : Fin 3, dU r x) * g x ^ 2) =
        fun x ↦ ∑ r : Fin 3, dU r x * g x ^ 2 := by
      ext x; rw [Finset.sum_mul]
    have hi_lhs : ∀ r ∈ (Finset.univ : Finset (Fin 3)),
        IntegrableOn (fun x ↦ U r x * dg r x * g x) (periodicBox L₁ L₂ h) volume := fun r _ ↦
      integrableOn_periodicBox_of_continuous (((hU_c r).mul (hdg_c r)).mul hg_c)
    have hi_rhs : ∀ r ∈ (Finset.univ : Finset (Fin 3)),
        IntegrableOn (fun x ↦ dU r x * g x ^ 2) (periodicBox L₁ L₂ h) volume := fun r _ ↦
      integrableOn_periodicBox_of_continuous ((hdU_c r).mul (hg_c.pow 2))
    rw [hlhs, hrhs, integral_finsetSum Finset.univ hi_lhs, integral_finsetSum Finset.univ hi_rhs,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hibp r
  have hz : ∫ x in periodicBox L₁ L₂ h, (∑ r : Fin 3, dU r x) * g x ^ 2 = 0 := by
    simp_rw [hdiv, zero_mul, integral_zero]
  linarith

/-- Elementary 4-term AM-GM in polynomial form: `u * v³ ≤ ((u + 3 v) / 4)⁴` for `u, v ≥ 0`. -/
private lemma mul_cube_le_weighted_fourth {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ^ 3 ≤ ((u + 3 * v) / 4) ^ 4 := by
  have h1 : u * v ≤ ((u + v) / 2) ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have h2 : ((u + v) / 2) * v ≤ (((u + v) / 2 + v) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((u + v) / 2 - v)]
  have h3 : ((u + v) / 2 + v) / 2 = (u + 3 * v) / 4 := by ring
  rw [h3] at h2
  calc u * v ^ 3 = (u * v) * v ^ 2 := by ring
    _ ≤ ((u + v) / 2) ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg v)
    _ = (((u + v) / 2) * v) ^ 2 := by ring
    _ ≤ (((u + 3 * v) / 4) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hv) h2 2
    _ = ((u + 3 * v) / 4) ^ 4 := by ring

/-- Ready-made barotropic-times-square bound on `periodicBox L₁ L₂ h`:
`∫_Ω |a(slabHoriz x)| * w x ^ 2 ≤ η * D + ((L₁⁻¹ + L₂⁻¹)² + (1 + 2 / η) * A2) * W2`. -/
private lemma integral_periodicBox_barotropic_mul_sq_le {L₁ L₂ h η A2 W2 D : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hη : 0 < η)
    (hA2 : 0 ≤ A2) (hW2 : 0 ≤ W2) (hD : 0 ≤ D)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {w w₀ w₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : Continuous a) (hw : Continuous w) (hw₀ : Continuous w₀) (hw₁ : Continuous w₁)
    (hd0 : ∀ x t, HasDerivAt (fun s ↦ w (replaceCoord x 0 s)) (w₀ (replaceCoord x 0 t)) t)
    (hd1 : ∀ x t, HasDerivAt (fun s ↦ w (replaceCoord x 1 s)) (w₁ (replaceCoord x 1 t)) t)
    (ha_le : ∫ y in periodicRect L₁ L₂, a y ^ 2 ≤ A2)
    (hw_le : ∫ x in periodicBox L₁ L₂ h, w x ^ 2 ≤ W2)
    (hw₀_le : ∫ x in periodicBox L₁ L₂ h, w₀ x ^ 2 ≤ D)
    (hw₁_le : ∫ x in periodicBox L₁ L₂ h, w₁ x ^ 2 ≤ D) :
    ∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * w x ^ 2 ≤
      η * D + ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / η) * A2) * W2 := by
  set X := ∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * w x ^ 2
  have hX_nn : 0 ≤ X := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hsq := sq_integral_periodicBox_horiz_mul_sq_le (h := h) hL₁ hL₂ ha hw hw₀ hw₁ hd0 hd1
  set L := L₁⁻¹ + L₂⁻¹
  have hL_nn : 0 ≤ L := add_nonneg (inv_nonneg.mpr hL₁.le) (inv_nonneg.mpr hL₂.le)
  have hf0_le : L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₀ x ^ 2) ≤
      L * W2 + 2 * Real.sqrt W2 * Real.sqrt D := by
    have h1 : L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) ≤ L * W2 :=
      mul_le_mul (by linarith [inv_pos.mpr hL₂]) hw_le (integral_nonneg fun _ ↦ sq_nonneg _) hL_nn
    have h2 : 2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₀ x ^ 2) ≤ 2 * Real.sqrt W2 * Real.sqrt D := by
      gcongr
    linarith
  have hf1_le : L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₁ x ^ 2) ≤
      L * W2 + 2 * Real.sqrt W2 * Real.sqrt D := by
    have h1 : L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) ≤ L * W2 :=
      mul_le_mul (by linarith [inv_pos.mpr hL₁]) hw_le (integral_nonneg fun _ ↦ sq_nonneg _) hL_nn
    have h2 : 2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₁ x ^ 2) ≤ 2 * Real.sqrt W2 * Real.sqrt D := by
      gcongr
    linarith
  have hfac_nn0 : 0 ≤ L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₀ x ^ 2) :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL₁.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hfac_nn1 : 0 ≤ L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) +
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₁ x ^ 2) :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL₂.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hX2 : X ^ 2 ≤ A2 * (2 * L ^ 2 * W2 ^ 2 + 8 * W2 * D) := by
    have hprod : (L * W2 + 2 * Real.sqrt W2 * Real.sqrt D) ^ 2 ≤
        2 * L ^ 2 * W2 ^ 2 + 8 * W2 * D := by
      have hsq_r : (2 * Real.sqrt W2 * Real.sqrt D) ^ 2 = 4 * W2 * D := by
        calc (2 * Real.sqrt W2 * Real.sqrt D) ^ 2
            = 4 * Real.sqrt W2 ^ 2 * Real.sqrt D ^ 2 := by ring
          _ = 4 * W2 * D := by rw [Real.sq_sqrt hW2, Real.sq_sqrt hD]
      nlinarith [sq_nonneg (L * W2 - 2 * Real.sqrt W2 * Real.sqrt D), hsq_r]
    have hprod_le := mul_le_mul hf0_le hf1_le hfac_nn1 (le_trans hfac_nn0 hf0_le)
    rw [← sq] at hprod_le
    exact hsq.trans (mul_le_mul ha_le (hprod_le.trans hprod)
      (mul_nonneg hfac_nn0 hfac_nn1) hA2)
  let U : ℝ := (L ^ 2 + A2) * W2
  let V : ℝ := η * D + (2 / η) * A2 * W2
  have hU_nn : 0 ≤ U := mul_nonneg (add_nonneg (sq_nonneg L) hA2) hW2
  have hV_nn : 0 ≤ V :=
    add_nonneg (mul_nonneg hη.le hD)
      (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hη.le) hA2) hW2)
  have hU2 : 2 * L ^ 2 * A2 * W2 ^ 2 ≤ U ^ 2 := by
    dsimp only [U]
    nlinarith [sq_nonneg ((L ^ 2 - A2) * W2),
      mul_nonneg (mul_nonneg (sq_nonneg L) hA2) (sq_nonneg W2)]
  have hV2 : 8 * A2 * W2 * D ≤ V ^ 2 := by
    dsimp only [V]
    have hcross : 4 * (η * D) * ((2 / η) * A2 * W2) = 8 * A2 * W2 * D := by
      field_simp [hη.ne']; ring
    nlinarith [sq_nonneg (η * D - (2 / η) * A2 * W2), hcross]
  have hUV : X ^ 2 ≤ (U + V) ^ 2 := by
    have hUV2 : U ^ 2 + V ^ 2 ≤ (U + V) ^ 2 := by nlinarith [mul_nonneg hU_nn hV_nn]
    linarith [hX2]
  have hXle : X ≤ U + V := by
    have h1 := sq_le_sq.mp hUV
    rw [abs_of_nonneg hX_nn, abs_of_nonneg (add_nonneg hU_nn hV_nn)] at h1
    exact h1
  have hrew : U + V = η * D + ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / η) * A2) * W2 := by
    dsimp only [U, V, L]; ring
  linarith

/-- Symmetric product form of `integral_periodicBox_barotropic_mul_sq_le` via
`|w x| * |u x| ≤ (w x ^ 2 + u x ^ 2) / 2`. -/
theorem integral_periodicBox_barotropic_mul_mul_le {L₁ L₂ h η A2 W2 D : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hη : 0 < η)
    (hA2 : 0 ≤ A2) (hW2 : 0 ≤ W2) (hD : 0 ≤ D)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ}
    {w w₀ w₁ u u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : Continuous a) (hw : Continuous w) (hw₀ : Continuous w₀) (hw₁ : Continuous w₁)
    (hu : Continuous u) (hu₀ : Continuous u₀) (hu₁ : Continuous u₁)
    (hdw0 : ∀ x t, HasDerivAt (fun s ↦ w (replaceCoord x 0 s)) (w₀ (replaceCoord x 0 t)) t)
    (hdw1 : ∀ x t, HasDerivAt (fun s ↦ w (replaceCoord x 1 s)) (w₁ (replaceCoord x 1 t)) t)
    (hdu0 : ∀ x t, HasDerivAt (fun s ↦ u (replaceCoord x 0 s)) (u₀ (replaceCoord x 0 t)) t)
    (hdu1 : ∀ x t, HasDerivAt (fun s ↦ u (replaceCoord x 1 s)) (u₁ (replaceCoord x 1 t)) t)
    (ha_le : ∫ y in periodicRect L₁ L₂, a y ^ 2 ≤ A2)
    (hw_le : ∫ x in periodicBox L₁ L₂ h, w x ^ 2 ≤ W2)
    (hw₀_le : ∫ x in periodicBox L₁ L₂ h, w₀ x ^ 2 ≤ D)
    (hw₁_le : ∫ x in periodicBox L₁ L₂ h, w₁ x ^ 2 ≤ D)
    (hu_le : ∫ x in periodicBox L₁ L₂ h, u x ^ 2 ≤ W2)
    (hu₀_le : ∫ x in periodicBox L₁ L₂ h, u₀ x ^ 2 ≤ D)
    (hu₁_le : ∫ x in periodicBox L₁ L₂ h, u₁ x ^ 2 ≤ D) :
    ∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * |w x| * |u x| ≤
      η * D + ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / η) * A2) * W2 := by
  have ha_comp : Continuous (fun x ↦ |a (slabHoriz x)|) :=
    (ha.comp (continuous_fst.comp slabHomeomorph.symm.continuous)).abs
  have hw_int : IntegrableOn (fun x ↦ |a (slabHoriz x)| * w x ^ 2)
      (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous (ha_comp.mul (hw.pow 2))
  have hu_int : IntegrableOn (fun x ↦ |a (slabHoriz x)| * u x ^ 2)
      (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous (ha_comp.mul (hu.pow 2))
  have havg : ∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * |w x| * |u x| ≤
      (1 / 2) * (∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * w x ^ 2) +
      (1 / 2) * (∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * u x ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hw_int.const_mul _) (hu_int.const_mul _)]
    refine integral_mono
      (integrableOn_periodicBox_of_continuous ((ha_comp.mul hw.abs).mul hu.abs))
      ((hw_int.const_mul _).add (hu_int.const_mul _)) fun x ↦ ?_
    have hsq : |w x| * |u x| ≤ (1 / 2) * (w x ^ 2 + u x ^ 2) := by
      have h1 := sq_nonneg (|w x| - |u x|)
      rw [sub_sq, sq_abs, sq_abs] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq (abs_nonneg (a (slabHoriz x)))
    linarith
  have h1 := integral_periodicBox_barotropic_mul_sq_le (h := h) hL₁ hL₂ hη hA2 hW2 hD
    ha hw hw₀ hw₁ hdw0 hdw1 ha_le hw_le hw₀_le hw₁_le
  have h2 := integral_periodicBox_barotropic_mul_sq_le (h := h) hL₁ hL₂ hη hA2 hW2 hD
    ha hu hu₀ hu₁ hdu0 hdu1 ha_le hu_le hu₀_le hu₁_le
  linarith

/-- Odd-in-`z` `ℓ¹` Fourier series vanish on the midplane `z = 0`. -/
theorem fourierEval_odd_at_zero {L₁ L₂ h : ℝ} {b : Mode3 → ℂ}
    (hb_odd : ∀ k : Mode3, b (modeVertReflect k) = -b k) (y : EuclideanSpace ℝ (Fin 2)) :
    fourierEval L₁ L₂ h b (slabJoin y 0) = 0 := by
  let e : Mode3 ≃ Mode3 :=
    ⟨modeVertReflect, modeVertReflect, modeVertReflect_invol, modeVertReflect_invol⟩
  have hper_eq : ∀ k : Mode3,
      perMode L₁ L₂ h (modeVertReflect k) (slabJoin y 0) = perMode L₁ L₂ h k (slabJoin y 0) := by
    intro k
    have hmf0 : modeFreq L₁ L₂ h (modeVertReflect k) 0 = modeFreq L₁ L₂ h k 0 := by
      rw [modeFreq_def, modeFreq_def, modeVertReflect_zero]
    have hmf1 : modeFreq L₁ L₂ h (modeVertReflect k) 1 = modeFreq L₁ L₂ h k 1 := by
      rw [modeFreq_def, modeFreq_def, modeVertReflect_one]
    change Complex.exp (Complex.I *
      ((∑ j : Fin 3, modeFreq L₁ L₂ h (modeVertReflect k) j * (slabJoin y 0) j : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
      ((∑ j : Fin 3, modeFreq L₁ L₂ h k j * (slabJoin y 0) j : ℝ) : ℂ))
    congr 2; congr 1
    simp only [Fin.sum_univ_three, slabJoin_apply_zero, slabJoin_apply_one, slabJoin_apply_two,
      mul_zero, add_zero, hmf0, hmf1]
  have htsum_eq : (∑' k : Mode3, b k * perMode L₁ L₂ h k (slabJoin y 0)) =
      -(∑' k : Mode3, b k * perMode L₁ L₂ h k (slabJoin y 0)) := by
    calc (∑' k : Mode3, b k * perMode L₁ L₂ h k (slabJoin y 0))
        = ∑' k : Mode3, b (e k) * perMode L₁ L₂ h (e k) (slabJoin y 0) :=
          (Equiv.tsum_eq e fun k ↦ b k * perMode L₁ L₂ h k (slabJoin y 0)).symm
      _ = ∑' k : Mode3, -(b k * perMode L₁ L₂ h k (slabJoin y 0)) := by
          refine tsum_congr fun k ↦ ?_
          change b (modeVertReflect k) * perMode L₁ L₂ h (modeVertReflect k) (slabJoin y 0) = _
          rw [hb_odd k, hper_eq k, neg_mul]
      _ = -(∑' k : Mode3, b k * perMode L₁ L₂ h k (slabJoin y 0)) := tsum_neg
  have hzero : (∑' k : Mode3, b k * perMode L₁ L₂ h k (slabJoin y 0)) = 0 := by
    have h2 : (2 : ℂ) * (∑' k : Mode3, b k * perMode L₁ L₂ h k (slabJoin y 0)) = 0 := by
      linear_combination htsum_eq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [fourierEval_def, hzero, Complex.zero_re]

/-- Vertical advection trilinear bound using `w(y, 0) = 0`, `∂_z w = f`, and
`integral_periodicRect_vertSq_mul_le`. -/
theorem integral_periodicBox_vertAdvect_le {L₁ L₂ h η H D Z Dz : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hη : 0 < η)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    {w f f₀ g g₁ k : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hf₀ : Continuous f₀)
    (hg : Continuous g) (hg₁ : Continuous g₁) (hk : Continuous k)
    (hw0 : ∀ y : EuclideanSpace ℝ (Fin 2), w (slabJoin y 0) = 0)
    (hdw : ∀ x t, HasDerivAt (fun s ↦ w (replaceCoord x 2 s)) (f (replaceCoord x 2 t)) t)
    (hdf0 : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 0 s)) (f₀ (replaceCoord x 0 t)) t)
    (hdg1 : ∀ x t, HasDerivAt (fun s ↦ g (replaceCoord x 1 s)) (g₁ (replaceCoord x 1 t)) t)
    (hf_le : ∫ x in periodicBox L₁ L₂ h, f x ^ 2 ≤ H)
    (hf₀_le : ∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2 ≤ D)
    (hg_le : ∫ x in periodicBox L₁ L₂ h, g x ^ 2 ≤ Z)
    (hg₁_le : ∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2 ≤ Dz)
    (hk_le : ∫ x in periodicBox L₁ L₂ h, k x ^ 2 ≤ D) :
    let A : ℝ := (2 * h) * (L₂⁻¹ * Z + 2 * Real.sqrt Z * Real.sqrt Dz)
    ∫ x in periodicBox L₁ L₂ h, |w x| * |g x| * |k x| ≤
      η * D + ((L₁⁻¹ / (2 * η)) * A + (27 / (8 * η ^ 3)) * A ^ 2) * H := by
  intro A
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (inv_nonneg.mpr hL₂.le) hZ)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
  have hw_pt : ∀ (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ), z ∈ Ioo (-h) h →
      w (slabJoin y z) ^ 2 ≤ (2 * h) * ∫ s in Ioo (-h) h, f (slabJoin y s) ^ 2 := by
    intro y z hz
    have hrep : ∀ s : ℝ, replaceCoord (slabJoin y 0) 2 s = slabJoin y s := fun s ↦ by
      ext j; fin_cases j <;> simp [replaceCoord_def]
    have hderiv : ∀ s ∈ uIcc 0 z,
        HasDerivAt (fun t ↦ w (slabJoin y t)) (f (slabJoin y s)) s := fun s _ ↦ by
      simpa only [hrep] using hdw (slabJoin y 0) s
    have hf_slice : Continuous fun s : ℝ ↦ f (slabJoin y s) :=
      hf.comp (slabHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
    have hftc : ∫ s in (0 : ℝ)..z, f (slabJoin y s) = w (slabJoin y z) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hf_slice.intervalIntegrable 0 z)
      rw [hw0 y, sub_zero] at h1
      exact h1
    have hf_abs_int : IntegrableOn (fun s ↦ |f (slabJoin y s)|) (Ioc (-h) h) volume :=
      hf_slice.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have habs_le : |w (slabJoin y z)| ≤ ∫ s in Ioo (-h) h, |f (slabJoin y s)| := by
      rw [← hftc]
      by_cases h0z : 0 ≤ z
      · calc |∫ s in (0 : ℝ)..z, f (slabJoin y s)|
            ≤ ∫ s in (0 : ℝ)..z, |f (slabJoin y s)| :=
              intervalIntegral.abs_integral_le_integral_abs h0z
          _ = ∫ s in Ioc 0 z, |f (slabJoin y s)| := intervalIntegral.integral_of_le h0z
          _ ≤ ∫ s in Ioc (-h) h, |f (slabJoin y s)| :=
              setIntegral_mono_set hf_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Ioc_subset_Ioc (by linarith) hz.2.le).eventuallySubset
          _ = ∫ s in Ioo (-h) h, |f (slabJoin y s)| := MeasureTheory.integral_Ioc_eq_integral_Ioo
      · push Not at h0z
        rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ s in z..0, f (slabJoin y s)|
            ≤ ∫ s in z..0, |f (slabJoin y s)| :=
              intervalIntegral.abs_integral_le_integral_abs h0z.le
          _ = ∫ s in Ioc z 0, |f (slabJoin y s)| := intervalIntegral.integral_of_le h0z.le
          _ ≤ ∫ s in Ioc (-h) h, |f (slabJoin y s)| :=
              setIntegral_mono_set hf_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Ioc_subset_Ioc hz.1.le hh.le).eventuallySubset
          _ = ∫ s in Ioo (-h) h, |f (slabJoin y s)| := MeasureTheory.integral_Ioc_eq_integral_Ioo
    have hcs := sq_integral_mul_le (μ := volume.restrict (Ioo (-h) h))
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s ↦ |f (slabJoin y s)|)
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hf_slice.abs.pow 2 |>.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hf_slice.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr
        (Eventually.of_forall fun _ ↦ by simp))
    have hone_int : ∫ _ in Ioo (-h) h, (1 : ℝ) ^ 2 = 2 * h := by
      rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    simp_rw [one_mul, sq_abs] at hcs
    rw [hone_int] at hcs
    calc w (slabJoin y z) ^ 2 = |w (slabJoin y z)| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in Ioo (-h) h, |f (slabJoin y s)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ (2 * h) * ∫ s in Ioo (-h) h, f (slabJoin y s) ^ 2 := hcs
  have hwg_le : ∫ x in periodicBox L₁ L₂ h, w x ^ 2 * g x ^ 2 ≤
      A * (L₁⁻¹ * H + 2 * Real.sqrt H * Real.sqrt D) := by
    have hbox := setIntegral_periodicBox (L₁ := L₁) (L₂ := L₂) (h := h)
      (integrableOn_periodicBox_of_continuous ((hw.pow 2).mul (hg.pow 2)))
    have hF_c : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2 :=
      continuous_integral_Ioo_slabJoin (hf.pow 2)
    have hG_c : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2 :=
      continuous_integral_Ioo_slabJoin (hg.pow 2)
    have hslice : ∀ y : EuclideanSpace ℝ (Fin 2),
        ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 ≤
          (2 * h) * ((∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
            (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2)) := fun y ↦ by
      have hw_s : Continuous fun z : ℝ ↦ w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 :=
        ((hw.pow 2).mul (hg.pow 2)).comp
          (slabHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
      have hg_s : Continuous fun z : ℝ ↦ g (slabJoin y z) ^ 2 :=
        (hg.pow 2).comp (slabHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
      have hi1 : IntegrableOn (fun z : ℝ ↦ w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2)
          (Ioo (-h) h) volume :=
        hw_s.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun z : ℝ ↦ g (slabJoin y z) ^ 2) (Ioo (-h) h) volume :=
        hg_s.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h1 := setIntegral_mono_on hi1
        (hi2.const_mul ((2 * h) * ∫ s in Ioo (-h) h, f (slabJoin y s) ^ 2))
        measurableSet_Ioo fun z hz ↦
          mul_le_mul_of_nonneg_right (hw_pt y z hz) (sq_nonneg _)
      rw [integral_const_mul, mul_assoc] at h1
      exact h1
    have hrect : ∫ y in periodicRect L₁ L₂,
        ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 ≤
        (2 * h) * ∫ y in periodicRect L₁ L₂,
          (∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
            (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2) := by
      rw [← integral_const_mul]
      exact integral_mono
        (integrableOn_periodicRect_of_continuous
          (continuous_integral_Ioo_slabJoin ((hw.pow 2).mul (hg.pow 2))))
        (integrableOn_periodicRect_of_continuous (continuous_const.mul (hF_c.mul hG_c)))
        hslice
    have hvv := integral_periodicRect_vertSq_mul_le (h := h) hL₁ hL₂ hf hf₀ hg hg₁ hdf0 hdg1
    have hfac1 : L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2) ≤
        L₁⁻¹ * H + 2 * Real.sqrt H * Real.sqrt D := by gcongr
    have hfac2 : L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2) ≤
        L₂⁻¹ * Z + 2 * Real.sqrt Z * Real.sqrt Dz := by gcongr
    have hnn1 : 0 ≤ L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2) :=
      add_nonneg (mul_nonneg (inv_nonneg.mpr hL₁.le) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hnn2 : 0 ≤ L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2) :=
      add_nonneg (mul_nonneg (inv_nonneg.mpr hL₂.le) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    calc ∫ x in periodicBox L₁ L₂ h, w x ^ 2 * g x ^ 2
        = ∫ y in periodicRect L₁ L₂,
            ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2 * g (slabJoin y z) ^ 2 := hbox
      _ ≤ (2 * h) * ∫ y in periodicRect L₁ L₂,
            (∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
              (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2) := hrect
      _ ≤ (2 * h) * ((L₁⁻¹ * H + 2 * Real.sqrt H * Real.sqrt D) *
            (L₂⁻¹ * Z + 2 * Real.sqrt Z * Real.sqrt Dz)) :=
          mul_le_mul_of_nonneg_left
            (hvv.trans (mul_le_mul hfac1 hfac2 hnn2 (le_trans hnn1 hfac1))) (by positivity)
      _ = A * (L₁⁻¹ * H + 2 * Real.sqrt H * Real.sqrt D) := by dsimp only [A]; ring
  set X := ∫ x in periodicBox L₁ L₂ h, |w x| * |g x| * |k x|
  have hX_nn : 0 ≤ X :=
    integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have hX2 : X ^ 2 ≤ L₁⁻¹ * A * H * D + 2 * A * Real.sqrt H * (Real.sqrt D * D) := by
    have hr2 : (fun x ↦ (|w x| * |g x|) ^ 2) = fun x ↦ w x ^ 2 * g x ^ 2 := by
      ext x; rw [mul_pow, sq_abs, sq_abs]
    have hr3 : (fun x ↦ |k x| ^ 2) = fun x ↦ k x ^ 2 := by ext x; exact sq_abs _
    have hcs := sq_integral_mul_le (μ := volume.restrict (periodicBox L₁ L₂ h))
      (f := fun x ↦ |w x| * |g x|) (g := fun x ↦ |k x|)
      (integrableOn_periodicBox_of_continuous ((hw.abs.mul hg.abs).pow 2))
      (integrableOn_periodicBox_of_continuous (hk.abs.pow 2))
      (integrableOn_periodicBox_of_continuous ((hw.abs.mul hg.abs).mul hk.abs))
    rw [hr2, hr3] at hcs
    have hmul := mul_le_mul hwg_le hk_le (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hA_nn (add_nonneg (mul_nonneg (inv_nonneg.mpr hL₁.le) hH)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))))
    have hrew : A * (L₁⁻¹ * H + 2 * Real.sqrt H * Real.sqrt D) * D =
        L₁⁻¹ * A * H * D + 2 * A * Real.sqrt H * (Real.sqrt D * D) := by ring
    linarith [hcs.trans hmul]
  let U : ℝ := (η / 2) * D + (L₁⁻¹ / (2 * η)) * A * H
  let V : ℝ := (η / 2) * D + (27 / (8 * η ^ 3)) * A ^ 2 * H
  have hU_nn : 0 ≤ U := add_nonneg (mul_nonneg (by positivity) hD)
    (mul_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr hL₁.le) (by positivity)) hA_nn) hH)
  have hV_nn : 0 ≤ V := add_nonneg (mul_nonneg (by positivity) hD)
    (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by positivity)) (sq_nonneg A)) hH)
  have hU2 : L₁⁻¹ * A * H * D ≤ U ^ 2 := by
    dsimp only [U]
    have hcr : 4 * ((η / 2) * D) * ((L₁⁻¹ / (2 * η)) * A * H) = L₁⁻¹ * A * H * D := by
      field_simp [hη.ne']; ring
    nlinarith [sq_nonneg ((η / 2) * D - (L₁⁻¹ / (2 * η)) * A * H), hcr]
  have hV2 : 2 * A * Real.sqrt H * (Real.sqrt D * D) ≤ V ^ 2 := by
    let p : ℝ := (27 / (2 * η ^ 3)) * A ^ 2 * H
    let q : ℝ := (2 / 3) * η * D
    have hp_nn : 0 ≤ p :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by positivity)) (sq_nonneg A)) hH
    have hq_nn : 0 ≤ q := mul_nonneg (by positivity) hD
    have hV_eq : V = (p + 3 * q) / 4 := by dsimp only [V, p, q]; ring
    have hpq : p * q ^ 3 = (2 * A * Real.sqrt H * (Real.sqrt D * D)) ^ 2 := by
      calc p * q ^ 3 = 4 * A ^ 2 * H * D ^ 3 := by dsimp only [p, q]; field_simp [hη.ne']; ring
        _ = 4 * A ^ 2 * Real.sqrt H ^ 2 * (Real.sqrt D ^ 2 * D ^ 2) := by
            rw [Real.sq_sqrt hH, Real.sq_sqrt hD]; ring
        _ = (2 * A * Real.sqrt H * (Real.sqrt D * D)) ^ 2 := by ring
    have h4 : (2 * A * Real.sqrt H * (Real.sqrt D * D)) ^ 2 ≤ (V ^ 2) ^ 2 := by
      rw [← hpq, hV_eq]
      calc p * q ^ 3 ≤ ((p + 3 * q) / 4) ^ 4 := mul_cube_le_weighted_fourth hp_nn hq_nn
        _ = (((p + 3 * q) / 4) ^ 2) ^ 2 := by ring
    have h1 := sq_le_sq.mp h4
    have hr_nn : 0 ≤ 2 * A * Real.sqrt H * (Real.sqrt D * D) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA_nn) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) hD)
    rw [abs_of_nonneg hr_nn, abs_of_nonneg (sq_nonneg V)] at h1
    exact h1
  have hUV : X ^ 2 ≤ (U + V) ^ 2 := by
    have hUV2 : U ^ 2 + V ^ 2 ≤ (U + V) ^ 2 := by nlinarith [mul_nonneg hU_nn hV_nn]
    linarith [hX2]
  have hXle : X ≤ U + V := by
    have h1 := sq_le_sq.mp hUV
    rw [abs_of_nonneg hX_nn, abs_of_nonneg (add_nonneg hU_nn hV_nn)] at h1
    exact h1
  have hrew : U + V = η * D + ((L₁⁻¹ / (2 * η)) * A + (27 / (8 * η ^ 3)) * A ^ 2) * H := by
    dsimp only [U, V]; ring
  linarith

/-- Parseval bridge converting the weighted spectral convection pairing
`-∑' k, modeFreq k j ^ 2 * (convect3DCoeff a w (a i) k * conj(a i k)).re` into the physical
integral `∫_Ω (convect3D) * ∂_j² v_i`. -/
theorem boxVolume_mul_neg_tsum_modeFreq_sq_convect {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha4 : ∀ j, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2)
    (i : Fin 2) (j : Fin 3) :
    boxVolume L₁ L₂ h *
        (-∑' k : Mode3, modeFreq L₁ L₂ h k j ^ 2 *
          (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
            starRingEnd ℂ (a i k)).re) =
      ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i)) x *
        fourierEval L₁ L₂ h
          (fourierDerivCoeff L₁ L₂ h j (fourierDerivCoeff L₁ L₂ h j (a i))) x := by
  have ha3 : ∀ m : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a m k‖ ^ 2 :=
    fun m ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 m)
  have ha2 : ∀ m : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a m k‖ ^ 2 :=
    fun m ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 m)
  have hw_herm := baroclinicCoeff_herm (L₁ := L₁) (L₂ := L₂) (h := h) ha_herm
  have hw3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 :=
    baroclinic_h3_le_h4 hh ha4
  have hw2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h a k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) hw3
  have hc_herm : ∀ k, convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) (-k) =
      starRingEnd ℂ (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k) :=
    convect3DCoeff_herm L₁ L₂ h ha_herm hw_herm (ha_herm i)
  have hc2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
      ‖convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k‖ ^ 2 :=
    (convect3DCoeff_h2_bound hL₁ hL₂ hh ha2 hw2 (ha3 i)).1
  have hd2_herm : ∀ k,
      fourierDerivCoeff L₁ L₂ h j (fourierDerivCoeff L₁ L₂ h j (a i)) (-k) =
      starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h j (fourierDerivCoeff L₁ L₂ h j (a i)) k) :=
    fourierDerivCoeff_herm j (fourierDerivCoeff_herm j (ha_herm i))
  have hd2_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
      ‖fourierDerivCoeff L₁ L₂ h j (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2 :=
    summable_modeWeight_fourierDerivCoeff (s := 2) j
      (summable_modeWeight_fourierDerivCoeff (s := 3) j (ha4 i))
  rw [setIntegral_periodicBox_fourierEval_mul hL₁ hL₂ hh hc_herm hd2_herm hc2 hd2_h2, ← tsum_neg]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hd2_val : starRingEnd ℂ
      (fourierDerivCoeff L₁ L₂ h j (fourierDerivCoeff L₁ L₂ h j (a i)) k) =
      -(((modeFreq L₁ L₂ h k j ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (a i k)) := by
    simp only [fourierDerivCoeff_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination ((modeFreq L₁ L₂ h k j : ℂ) ^ 2 * starRingEnd ℂ (a i k)) * hI2
  rw [hd2_val, mul_neg, Complex.neg_re, mul_left_comm, Complex.re_ofReal_mul]

/-- Horizontal `L²` bound for `barotropicZeroMean c` on `periodicRect L₁ L₂`:
`∫_Γ (fourierEval (barotropicZeroMean c) (y, 0))² ≤ L₁ * L₂ * ∑' k, ‖c k‖²`. -/
theorem setIntegral_periodicRect_barotropicZeroMean_sq_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {c : Mode3 → ℂ}
    (hc_herm : ∀ k, c (-k) = starRingEnd ℂ (c k))
    (hc2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖c k‖ ^ 2) :
    ∫ y in periodicRect L₁ L₂,
        fourierEval L₁ L₂ h (barotropicZeroMean c) (slabJoin y 0) ^ 2 ≤
      L₁ * L₂ * ∑' k : Mode3, ‖c k‖ ^ 2 := by
  have hb_herm := barotropicZeroMean_herm hc_herm
  have hb2 := summable_modeWeight_barotropicZeroMean hc2
  have hb_c : Continuous (fourierEval L₁ L₂ h (barotropicZeroMean c)) :=
    (fourierEval_props hL₁ hL₂ hh le_rfl hb_herm hb2).2.1
  have hb_sq_int : IntegrableOn
      (fun x ↦ fourierEval L₁ L₂ h (barotropicZeroMean c) x ^ 2) (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous (hb_c.pow 2)
  have hbox := setIntegral_periodicBox (L₁ := L₁) (L₂ := L₂) (h := h) hb_sq_int
  have hvert : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∫ z in Ioo (-h) h, fourierEval L₁ L₂ h (barotropicZeroMean c) (slabJoin y z) ^ 2 =
        (2 * h) * fourierEval L₁ L₂ h (barotropicZeroMean c) (slabJoin y 0) ^ 2 := fun y ↦ by
    have hcongr : ∀ z : ℝ, fourierEval L₁ L₂ h (barotropicZeroMean c) (slabJoin y z) ^ 2 =
        fourierEval L₁ L₂ h (barotropicZeroMean c) (slabJoin y 0) ^ 2 := fun z ↦ by
      rw [fourierEval_barotropicZeroMean_slabJoin]
    simp_rw [hcongr]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  simp_rw [hvert] at hbox
  rw [integral_const_mul] at hbox
  have hpars := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh hb_herm hb2
  have hc0 : Summable fun k : Mode3 ↦ ‖c k‖ ^ 2 := by
    have h0 := summable_modeWeight_mono (by decide : 0 ≤ 2) hc2
    simpa only [modeWeight_def, pow_zero, one_mul] using h0
  have hb0 : Summable fun k : Mode3 ↦ ‖barotropicZeroMean c k‖ ^ 2 := by
    have h0 := summable_modeWeight_mono (by decide : 0 ≤ 2) hb2
    simpa only [modeWeight_def, pow_zero, one_mul] using h0
  have htsum_le : ∑' k : Mode3, ‖barotropicZeroMean c k‖ ^ 2 ≤ ∑' k : Mode3, ‖c k‖ ^ 2 :=
    hb0.tsum_le_tsum (fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (barotropicZeroMean_norm_le c k) 2)
      hc0
  have hvol_eq : boxVolume L₁ L₂ h = (2 * h) * (L₁ * L₂) := by
    change 2 * L₁ * L₂ * h = (2 * h) * (L₁ * L₂); ring
  have hmul : (2 * h) * ∫ y in periodicRect L₁ L₂,
        fourierEval L₁ L₂ h (barotropicZeroMean c) (slabJoin y 0) ^ 2 ≤
      (2 * h) * (L₁ * L₂ * ∑' k : Mode3, ‖c k‖ ^ 2) := by
    rw [← hbox, hpars, hvol_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htsum_le (by positivity))
      (by positivity)
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- Parseval `L²` identity for a single Fourier partial derivative. -/
theorem setIntegral_periodicBox_fourierDerivCoeff_sq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (r : Fin 3) {c : Mode3 → ℂ}
    (hc_herm : ∀ k, c (-k) = starRingEnd ℂ (c k))
    (hc3 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖c k‖ ^ 2) :
    ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r c) x ^ 2 =
      boxVolume L₁ L₂ h * ∑' k : Mode3, modeFreq L₁ L₂ h k r ^ 2 * ‖c k‖ ^ 2 := by
  rw [setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh (fourierDerivCoeff_herm r hc_herm)
    (summable_modeWeight_fourierDerivCoeff (s := 2) r hc3)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    mul_pow, Real.norm_eq_abs, sq_abs]

/-- Parseval `L²` identity for a second Fourier partial derivative. -/
theorem setIntegral_periodicBox_fourierDerivCoeff2_sq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (s r : Fin 3) {c : Mode3 → ℂ}
    (hc_herm : ∀ k, c (-k) = starRingEnd ℂ (c k))
    (hc4 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖c k‖ ^ 2) :
    ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r c)) x ^ 2 =
      boxVolume L₁ L₂ h *
        ∑' k : Mode3, modeFreq L₁ L₂ h k s ^ 2 * modeFreq L₁ L₂ h k r ^ 2 * ‖c k‖ ^ 2 := by
  rw [setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh s (fourierDerivCoeff_herm r hc_herm)
    (summable_modeWeight_fourierDerivCoeff (s := 3) r hc4)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]

end GradientHelpers

section Stage3a

/-- Reusable bound on a single Stage 3a cubic integral `∫_Ω (∂_r v_m) * (∂_z v_p) * (∂_z v_q)`
(`r : Fin 2`) by splitting `∂_r v_m = ∂_r v̄_{0,m} + ∂_r ṽ_m`. -/
private lemma peStage3a_term_le {L₁ L₂ h M₆ ηb ηt : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hηb : 0 < ηb) (hηt : 0 < ηt)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha4 : ∀ j, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2)
    (hM6 : ∀ j : Fin 2,
      ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (modeBaroclinic (a j)) x ^ 6 ≤ M₆)
    (r : Fin 2) (m p q : Fin 2) :
    let vol : ℝ := boxVolume L₁ L₂ h
    let Z : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2
    let Dz : ℝ := ∑ j : Fin 2, ∑' k : Mode3,
      modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    |∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r.castSucc (a m)) x *
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (a p)) x *
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (a q)) x| ≤
      (ηb + 2 * ηt) * (vol * Dz) +
      (((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / ηb) * (L₁ * L₂ * G1)) +
        2 * (ηt + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * ηt ^ 3))) *
        (vol * Z) := by
  intro vol Z Dz G1
  have ha3 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have hvol_nn : 0 ≤ vol := (boxVolume_pos hL₁ hL₂ hh).le
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDz_nn : 0 ≤ Dz := Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _)
  have hG1_nn : 0 ≤ G1 := Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)
  let dz : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (a j))
  let d2z : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j s ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h 2 (a j)))
  have hdz_p : ∀ j : Fin 2, Continuous (dz j) ∧ IsBoxPeriodic L₁ L₂ h (dz j) := fun j ↦
    have hp := fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm 2 (ha_herm j))
      (summable_modeWeight_fourierDerivCoeff (s := 2) 2 (ha3 j))
    ⟨hp.2.1, hp.2.2.1⟩
  have hd2z_c : ∀ j : Fin 2, ∀ s : Fin 3, Continuous (d2z j s) := fun j s ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm s (fourierDerivCoeff_herm 2 (ha_herm j)))
      (summable_modeWeight_fourierDerivCoeff (s := 2) s
        (summable_modeWeight_fourierDerivCoeff (s := 3) 2 (ha4 j)))).2.1
  have hdz_d : ∀ j : Fin 2, ∀ s : Fin 3, ∀ x t,
      HasDerivAt (fun u ↦ dz j (replaceCoord x s u)) (d2z j s (replaceCoord x s t)) t :=
    fun j s x t ↦ hasDerivAt_fourierEval_axis s
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) 2 (ha3 j)))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) s
          (summable_modeWeight_fourierDerivCoeff (s := 3) 2 (ha4 j)))) x t
  have hdz_sq_le : ∀ j : Fin 2, ∫ x in periodicBox L₁ L₂ h, dz j x ^ 2 ≤ vol * Z := fun j ↦ by
    rw [setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh 2 (ha_herm j) (ha3 j)]
    refine mul_le_mul_of_nonneg_left ?_ hvol_nn
    exact Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a i k‖ ^ 2)
      (fun i _ ↦ tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
  have hd2z_sq_sum_le : ∀ j : Fin 2,
      (∫ x in periodicBox L₁ L₂ h, d2z j 0 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, d2z j 1 x ^ 2) +
      (∫ x in periodicBox L₁ L₂ h, d2z j 2 x ^ 2) ≤ vol * Dz := fun j ↦ by
    have h0 := setIntegral_periodicBox_fourierDerivCoeff2_sq hL₁ hL₂ hh 0 2 (ha_herm j) (ha4 j)
    have h1 := setIntegral_periodicBox_fourierDerivCoeff2_sq hL₁ hL₂ hh 1 2 (ha_herm j) (ha4 j)
    have h2 := setIntegral_periodicBox_fourierDerivCoeff2_sq hL₁ hL₂ hh 2 2 (ha_herm j) (ha4 j)
    have hs : ∀ s : Fin 3, Summable fun k : Mode3 ↦
        modeFreq L₁ L₂ h k s ^ 2 * modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2 := fun s ↦ by
      have h := summable_modeWeight_mono (by decide : 0 ≤ 2)
        (summable_modeWeight_fourierDerivCoeff (s := 2) s
          (summable_modeWeight_fourierDerivCoeff (s := 3) 2 (ha4 j)))
      refine h.congr fun k ↦ ?_
      simp only [modeWeight_def, pow_zero, one_mul, fourierDerivCoeff_def, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [h0, h1, h2, ← mul_add, ← mul_add, ← (hs 0).tsum_add (hs 1),
      ← ((hs 0).add (hs 1)).tsum_add (hs 2)]
    refine mul_le_mul_of_nonneg_left ?_ hvol_nn
    have hteq : (∑' k : Mode3,
          (modeFreq L₁ L₂ h k 0 ^ 2 * modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2 +
            modeFreq L₁ L₂ h k 1 ^ 2 * modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2 +
            modeFreq L₁ L₂ h k 2 ^ 2 * modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2)) =
        ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [modeFreqSq_def, Fin.sum_univ_three]; ring
    rw [hteq]
    exact Finset.single_le_sum
      (f := fun i : Fin 2 ↦ ∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2)
      (fun i _ ↦ tsum_nonneg fun k ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
      (Finset.mem_univ j)
  have hd2z_sq_le : ∀ j : Fin 2, ∀ s : Fin 3,
      ∫ x in periodicBox L₁ L₂ h, d2z j s x ^ 2 ≤ vol * Dz := fun j s ↦ by
    have hsum := hd2z_sq_sum_le j
    have hnn : ∀ s' : Fin 3, 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2z j s' x ^ 2 :=
      fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    match s with
    | 0 => linarith [hnn 1, hnn 2]
    | 1 => linarith [hnn 0, hnn 2]
    | 2 => linarith [hnn 0, hnn 1]
  have hdz_l6 : ∀ j : Fin 2, ∫ x in periodicBox L₁ L₂ h, dz j x ^ 6 ≤
      loomisSixConst L₁ L₂ h * (vol * Z + vol * Dz) ^ 3 := fun j ↦ by
    have hl := integral_periodicBox_pow_six_le_h1 hL₁ hL₂ hh (hdz_p j).1 (hd2z_c j 0)
      (hd2z_c j 1) (hd2z_c j 2) (hdz_d j 0) (hdz_d j 1) (hdz_d j 2)
    have hsum : (∫ x in periodicBox L₁ L₂ h, dz j x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2z j 0 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2z j 1 x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h, d2z j 2 x ^ 2) ≤ vol * Z + vol * Dz := by
      linarith [hdz_sq_le j, hd2z_sq_sum_le j]
    exact hl.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by
        have h0 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, dz j x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have h1 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2z j 0 x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2z j 1 x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have h3 : 0 ≤ ∫ x in periodicBox L₁ L₂ h, d2z j 2 x ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        linarith) hsum 3)
      (loomisSixConst_nonneg L₁ L₂ h))
  let dr_vb : Mode3 → ℂ := barotropicZeroMean (fourierDerivCoeff L₁ L₂ h r.castSucc (a m))
  let vt_m : Mode3 → ℂ := modeBaroclinic (a m)
  let dr_vt : Mode3 → ℂ := fourierDerivCoeff L₁ L₂ h r.castSucc vt_m
  have hdr_split : fourierDerivCoeff L₁ L₂ h r.castSucc (a m) = dr_vb + dr_vt := by
    ext k
    simp only [dr_vb, dr_vt, vt_m, Pi.add_apply, barotropicZeroMean_apply, modeBaroclinic_apply,
      fourierDerivCoeff_def]
    by_cases hk0 : k = 0
    · subst hk0; simp [modeFreq_def]
    · by_cases hk2 : k 2 = 0 <;> simp [hk0, hk2]
  have hdr_vb2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖dr_vb k‖ ^ 2 :=
    summable_modeWeight_barotropicZeroMean
      (summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc (ha3 m))
  have hvt3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖vt_m k‖ ^ 2 :=
    summable_modeWeight_modeBaroclinic (ha3 m)
  have hdr_vt2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖dr_vt k‖ ^ 2 :=
    summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc hvt3
  have hdr_vb_c : Continuous (fourierEval L₁ L₂ h dr_vb) :=
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (barotropicZeroMean_herm (fourierDerivCoeff_herm r.castSucc (ha_herm m))) hdr_vb2).2.1
  have hdr_vt_c : Continuous (fourierEval L₁ L₂ h dr_vt) :=
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm r.castSucc (modeBaroclinic_herm (ha_herm m))) hdr_vt2).2.1
  have hvt_p := fourierEval_props hL₁ hL₂ hh le_rfl (modeBaroclinic_herm (ha_herm m))
    (summable_modeWeight_mono (by decide : 2 ≤ 3) hvt3)
  have hsplit_int : ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r.castSucc (a m)) x * dz p x * dz q x =
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vb x * dz p x * dz q x) +
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vt x * dz p x * dz q x) := by
    have hib : IntegrableOn (fun x ↦ fourierEval L₁ L₂ h dr_vb x * dz p x * dz q x)
        (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hdr_vb_c.mul (hdz_p p).1).mul (hdz_p q).1)
    have hit : IntegrableOn (fun x ↦ fourierEval L₁ L₂ h dr_vt x * dz p x * dz q x)
        (periodicBox L₁ L₂ h) volume :=
      integrableOn_periodicBox_of_continuous ((hdr_vt_c.mul (hdz_p p).1).mul (hdz_p q).1)
    rw [← integral_add hib hit]
    refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
    rw [hdr_split, fourierEval_add
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hdr_vb2)
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hdr_vt2) x]
    ring
  have hbaro_le : |∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vb x * dz p x * dz q x| ≤
      ηb * (vol * Dz) + ((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / ηb) * (L₁ * L₂ * G1)) * (vol * Z) := by
    let ahor : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fourierEval L₁ L₂ h dr_vb (slabJoin y 0)
    have hahor_c : Continuous ahor :=
      hdr_vb_c.comp (slabHomeomorph.continuous.comp (continuous_id.prodMk continuous_const))
    have hahor_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
        fourierEval L₁ L₂ h dr_vb x = ahor (slabHoriz x) := fun x ↦ by
      have hx : x = slabJoin (slabHoriz x) (x 2) := by
        ext j; fin_cases j <;> simp
      conv_lhs => rw [hx]
      exact fourierEval_barotropicZeroMean_slabJoin (slabHoriz x) (x 2)
    have hahor_sq : ∫ y in periodicRect L₁ L₂, ahor y ^ 2 ≤ L₁ * L₂ * G1 := by
      have h1 := setIntegral_periodicRect_barotropicZeroMean_sq_le hL₁ hL₂ hh
        (fourierDerivCoeff_herm r.castSucc (ha_herm m))
        (summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc (ha3 m))
      have hts : ∑' k : Mode3, ‖fourierDerivCoeff L₁ L₂ h r.castSucc (a m) k‖ ^ 2 ≤ G1 := by
        have hsm : Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
            (fun k ↦ mul_le_mul_of_nonneg_right (by
              have hmf := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
              have h1k : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k := by
                rw [modeWeight_def, pow_one]; linarith
              have h13 : modeWeight L₁ L₂ h 1 k ≤ modeWeight L₁ L₂ h 3 k := by
                rw [modeWeight_def, modeWeight_def]
                exact pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 3)
              exact h1k.trans h13) (sq_nonneg _)) (ha3 m)
        have hsr : Summable fun k : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h r.castSucc (a m) k‖ ^ 2 := by
          have h0 := summable_modeWeight_mono (by decide : 0 ≤ 2)
            (summable_modeWeight_fourierDerivCoeff (s := 2) r.castSucc (ha3 m))
          simpa only [modeWeight_def, pow_zero, one_mul] using h0
        have hle1 : ∑' k, ‖fourierDerivCoeff L₁ L₂ h r.castSucc (a m) k‖ ^ 2 ≤
            ∑' k, modeFreqSq L₁ L₂ h k * ‖a m k‖ ^ 2 :=
          hsr.tsum_le_tsum (fun k ↦ by
            rw [fourierDerivCoeff_def, norm_mul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [modeFreqSq_def]
            exact Finset.single_le_sum (f := fun j : Fin 3 ↦ modeFreq L₁ L₂ h k j ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r.castSucc)) hsm
        exact hle1.trans (Finset.single_le_sum
          (f := fun j : Fin 2 ↦ ∑' k, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (Finset.mem_univ m))
      exact h1.trans (mul_le_mul_of_nonneg_left hts (by positivity))
    have habs : |∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vb x * dz p x * dz q x| ≤
        ∫ x in periodicBox L₁ L₂ h, |ahor (slabHoriz x)| * |dz p x| * |dz q x| := by
      calc |∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vb x * dz p x * dz q x|
          ≤ ∫ x in periodicBox L₁ L₂ h, |fourierEval L₁ L₂ h dr_vb x * dz p x * dz q x| :=
            abs_integral_le_integral_abs
        _ = ∫ x in periodicBox L₁ L₂ h, |ahor (slabHoriz x)| * |dz p x| * |dz q x| := by
            refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
            rw [hahor_eq x, abs_mul, abs_mul]
    exact habs.trans (integral_periodicBox_barotropic_mul_mul_le (h := h) hL₁ hL₂ hηb
      (mul_nonneg (by positivity) hG1_nn) (mul_nonneg hvol_nn hZ_nn) (mul_nonneg hvol_nn hDz_nn)
      hahor_c (hdz_p p).1 (hd2z_c p 0) (hd2z_c p 1) (hdz_p q).1 (hd2z_c q 0) (hd2z_c q 1)
      (hdz_d p 0) (hdz_d p 1) (hdz_d q 0) (hdz_d q 1)
      hahor_sq (hdz_sq_le p) (hd2z_sq_le p 0) (hd2z_sq_le p 1)
      (hdz_sq_le q) (hd2z_sq_le q 0) (hd2z_sq_le q 1))
  have hbaro_cl_le : |∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vt x * dz p x * dz q x| ≤
      2 * (ηt * (vol * Dz) +
        (ηt + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * ηt ^ 3)) * (vol * Z)) := by
    have hibp := setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh r.castSucc
      (f := fourierEval L₁ L₂ h vt_m) (f' := fourierEval L₁ L₂ h dr_vt)
      (g := fun x ↦ dz p x * dz q x)
      (g' := fun x ↦ d2z p r.castSucc x * dz q x + dz p x * d2z q r.castSucc x)
      hvt_p.2.1 hdr_vt_c ((hdz_p p).1.mul (hdz_p q).1)
      (((hd2z_c p r.castSucc).mul (hdz_p q).1).add ((hdz_p p).1.mul (hd2z_c q r.castSucc)))
      hvt_p.2.2.1
      ⟨fun x ↦ by dsimp only; rw [(hdz_p p).2.1, (hdz_p q).2.1],
        fun x ↦ by dsimp only; rw [(hdz_p p).2.2.1, (hdz_p q).2.2.1],
        fun x ↦ by dsimp only; rw [(hdz_p p).2.2.2, (hdz_p q).2.2.2]⟩
      (fun x t ↦ hasDerivAt_fourierEval_axis r.castSucc
        (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
          (summable_modeWeight_mono (by decide : 2 ≤ 3) hvt3))
        (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hdr_vt2) x t)
      (fun x t ↦ (hdz_d p r.castSucc x t).mul (hdz_d q r.castSucc x t))
    have hrew_l : (fun x ↦ fourierEval L₁ L₂ h dr_vt x * dz p x * dz q x) =
        fun x ↦ fourierEval L₁ L₂ h dr_vt x * (dz p x * dz q x) := by ext x; ring
    have htri1 := integral_periodicBox_trilinear_le hvt_p.2.1 (hdz_p q).1 (hd2z_c p r.castSucc)
      (mul_nonneg hvol_nn hZ_nn) (loomisSixConst_nonneg L₁ L₂ h) (mul_nonneg hvol_nn hDz_nn) hηt
      (hM6 m) (hdz_sq_le q) (hdz_l6 q) (hd2z_sq_le p r.castSucc)
    have htri2 := integral_periodicBox_trilinear_le hvt_p.2.1 (hdz_p p).1 (hd2z_c q r.castSucc)
      (mul_nonneg hvol_nn hZ_nn) (loomisSixConst_nonneg L₁ L₂ h) (mul_nonneg hvol_nn hDz_nn) hηt
      (hM6 m) (hdz_sq_le p) (hdz_l6 p) (hd2z_sq_le q r.castSucc)
    have hsplit_r : ∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h vt_m x * (d2z p r.castSucc x * dz q x + dz p x * d2z q r.castSucc x) =
        (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h vt_m x * dz q x * d2z p r.castSucc x) +
        (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h vt_m x * dz p x * d2z q r.castSucc x) := by
      have hi1 : IntegrableOn
          (fun x ↦ fourierEval L₁ L₂ h vt_m x * dz q x * d2z p r.castSucc x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          ((hvt_p.2.1.mul (hdz_p q).1).mul (hd2z_c p r.castSucc))
      have hi2 : IntegrableOn
          (fun x ↦ fourierEval L₁ L₂ h vt_m x * dz p x * d2z q r.castSucc x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          ((hvt_p.2.1.mul (hdz_p p).1).mul (hd2z_c q r.castSucc))
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by ring
    rw [hrew_l, hibp, abs_neg, hsplit_r]
    have ha1 : |∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h vt_m x * dz q x * d2z p r.castSucc x| ≤
        ∫ x in periodicBox L₁ L₂ h,
          |fourierEval L₁ L₂ h vt_m x| * |dz q x| * |d2z p r.castSucc x| :=
      (abs_integral_le_integral_abs).trans_eq (setIntegral_congr_fun
        (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by rw [abs_mul, abs_mul])
    have ha2 : |∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h vt_m x * dz p x * d2z q r.castSucc x| ≤
        ∫ x in periodicBox L₁ L₂ h,
          |fourierEval L₁ L₂ h vt_m x| * |dz p x| * |d2z q r.castSucc x| :=
      (abs_integral_le_integral_abs).trans_eq (setIntegral_congr_fun
        (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by rw [abs_mul, abs_mul])
    linarith [abs_add_le
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h vt_m x * dz q x * d2z p r.castSucc x)
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h vt_m x * dz p x * d2z q r.castSucc x)]
  rw [hsplit_int]
  linarith [abs_add_le
    (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vb x * dz p x * dz q x)
    (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h dr_vt x * dz p x * dz q x)]

/-- Pointwise Stage 3a differential inequality for `-2 ∑_i ∑'_k (ξ₂)² Re(convect_i · conj(a_i))`. -/
private lemma peStage3a_step {ν₁ ν₂ ν₃ L₁ L₂ h M₆ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a : Fin 2 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha4 : ∀ j, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 4 k * ‖a j k‖ ^ 2)
    (hdiv : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0)
    (hM6 : ∀ j : Fin 2,
      ∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (modeBaroclinic (a j)) x ^ 6 ≤ M₆) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let ηb : ℝ := νmin / 32
    let ηt : ℝ := νmin / 64
    let Cc : ℝ := 16 * ((L₁⁻¹ + L₂⁻¹) ^ 2 +
      2 * (ηt + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * ηt ^ 3)))
    let Cg : ℝ := 16 * ((1 + 2 / ηb) * (L₁ * L₂))
    let Z : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a j k‖ ^ 2
    let Dz : ℝ := ∑ j : Fin 2, ∑' k : Mode3,
      modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    let G1 : ℝ := ∑ j : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a j k‖ ^ 2
    2 * (-∑ i : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
        (convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a i) k *
          starRingEnd ℂ (a i k)).re) ≤
      νmin * Dz + (Cc + Cg * G1) * Z := by
  intro νmin ηb ηt Cc Cg Z Dz G1
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hηb : 0 < ηb := by dsimp only [ηb]; positivity
  have hηt : 0 < ηt := by dsimp only [ηt]; positivity
  have hvol : 0 < boxVolume L₁ L₂ h := boxVolume_pos hL₁ hL₂ hh
  have ha3 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (ha4 j)
  have ha2 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  let w : Mode3 → ℂ := baroclinicCoeff L₁ L₂ h a
  have hw_herm := baroclinicCoeff_herm (L₁ := L₁) (L₂ := L₂) (h := h) ha_herm
  have hw3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖w k‖ ^ 2 :=
    baroclinic_h3_le_h4 hh ha4
  have hw2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖w k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 2 ≤ 3) hw3
  let V : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun j ↦ fourierEval L₁ L₂ h (a j)
  let dV : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r ↦ fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (a j))
  let d2V : Fin 2 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun j r s ↦ fourierEval L₁ L₂ h
      (fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r (a j)))
  let Wf : EuclideanSpace ℝ (Fin 3) → ℝ := fourierEval L₁ L₂ h w
  let dWf : EuclideanSpace ℝ (Fin 3) → ℝ := fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 w)
  have hV_p : ∀ j : Fin 2, Continuous (V j) ∧ IsBoxPeriodic L₁ L₂ h (V j) := fun j ↦
    have hp := fourierEval_props hL₁ hL₂ hh le_rfl (ha_herm j) (ha2 j)
    ⟨hp.2.1, hp.2.2.1⟩
  have hdV_p : ∀ j : Fin 2, ∀ r : Fin 3, Continuous (dV j r) ∧ IsBoxPeriodic L₁ L₂ h (dV j r) :=
    fun j r ↦
      have hp := fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm r (ha_herm j))
        (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j))
      ⟨hp.2.1, hp.2.2.1⟩
  have hd2V_c : ∀ j : Fin 2, ∀ r s : Fin 3, Continuous (d2V j r s) := fun j r s ↦
    (fourierEval_props hL₁ hL₂ hh le_rfl
      (fourierDerivCoeff_herm s (fourierDerivCoeff_herm r (ha_herm j)))
      (summable_modeWeight_fourierDerivCoeff (s := 2) s
        (summable_modeWeight_fourierDerivCoeff (s := 3) r (ha4 j)))).2.1
  have hW_p : Continuous Wf ∧ IsBoxPeriodic L₁ L₂ h Wf :=
    have hp := fourierEval_props hL₁ hL₂ hh le_rfl hw_herm hw2
    ⟨hp.2.1, hp.2.2.1⟩
  have hdW_c : Continuous dWf :=
    (fourierEval_props hL₁ hL₂ hh le_rfl (fourierDerivCoeff_herm 2 hw_herm)
      (summable_modeWeight_fourierDerivCoeff (s := 2) 2 hw3)).2.1
  have hVd : ∀ j : Fin 2, ∀ r : Fin 3, ∀ x t,
      HasDerivAt (fun s ↦ V j (replaceCoord x r s)) (dV j r (replaceCoord x r t)) t :=
    fun j r x t ↦ hasDerivAt_fourierEval_axis r
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha2 j))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j))) x t
  have hdVd : ∀ j : Fin 2, ∀ r s : Fin 3, ∀ x t,
      HasDerivAt (fun u ↦ dV j r (replaceCoord x s u)) (d2V j r s (replaceCoord x s t)) t :=
    fun j r s x t ↦ hasDerivAt_fourierEval_axis s
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j)))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) s
          (summable_modeWeight_fourierDerivCoeff (s := 3) r (ha4 j)))) x t
  have hWd : ∀ x t, HasDerivAt (fun s ↦ Wf (replaceCoord x 2 s)) (dWf (replaceCoord x 2 t)) t :=
    fun x t ↦ hasDerivAt_fourierEval_axis 2
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hw2)
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
        (summable_modeWeight_fourierDerivCoeff (s := 2) 2 hw3)) x t
  have hd2_comm : ∀ j : Fin 2, ∀ r s : Fin 3, d2V j r s = d2V j s r := fun j r s ↦ by
    ext x
    have hcoeff : fourierDerivCoeff L₁ L₂ h s (fourierDerivCoeff L₁ L₂ h r (a j)) =
        fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h s (a j)) := by
      ext k; simp only [fourierDerivCoeff_def]; ring
    simp only [d2V, hcoeff]
  have hdiv_pt : ∀ x : EuclideanSpace ℝ (Fin 3), dV 0 0 x + dV 1 1 x + dWf x = 0 := fun x ↦ by
    have hsum_c : fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1) +
        fourierDerivCoeff L₁ L₂ h 2 w = 0 := by
      ext k
      simp only [Pi.add_apply, Pi.zero_apply, fourierDerivCoeff_def, w]
      by_cases hk2 : k 2 = 0
      · have hξ2 : modeFreq L₁ L₂ h k 2 = 0 := by rw [modeFreq_two, hk2]; simp
        have h0 := hdiv k hk2
        rw [hξ2]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
        linear_combination Complex.I * h0
      · have hξ2 : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
          rw [modeFreq_two]
          exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne')
        rw [baroclinicCoeff_def]
        simp only [hk2, ↓reduceIte]
        field_simp [hξ2]; ring
    have hl1_0 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_modeWeight_fourierDerivCoeff (s := 2) 0 (ha3 0))
    have hl1_1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_modeWeight_fourierDerivCoeff (s := 2) 1 (ha3 1))
    have hl1_2 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
      (summable_modeWeight_fourierDerivCoeff (s := 2) 2 hw3)
    have hl1_01 : Summable fun k ↦
        ‖(fourierDerivCoeff L₁ L₂ h 0 (a 0) + fourierDerivCoeff L₁ L₂ h 1 (a 1)) k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_add_le _ _) (hl1_0.add hl1_1)
    have h0 : fourierEval L₁ L₂ h (0 : Mode3 → ℂ) x = 0 := by simp [fourierEval_def]
    rw [← h0, ← hsum_c, fourierEval_add hl1_01 hl1_2 x, fourierEval_add hl1_0 hl1_1 x]
  have hcomp_le : ∀ i : Fin 2,
      boxVolume L₁ L₂ h * (-∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re) ≤
      4 * ((ηb + 2 * ηt) * (boxVolume L₁ L₂ h * Dz) +
        (((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / ηb) * (L₁ * L₂ * G1)) +
          2 * (ηt + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * ηt ^ 3))) *
          (boxVolume L₁ L₂ h * Z)) := fun i ↦ by
    rw [boxVolume_mul_neg_tsum_modeFreq_sq_convect hL₁ hL₂ hh ha_herm ha4 i 2]
    let F : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ V 0 x * dV i 0 x + V 1 x * dV i 1 x + Wf x * dV i 2 x
    let dF : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      (dV 0 2 x * dV i 0 x + V 0 x * d2V i 0 2 x) +
      (dV 1 2 x * dV i 1 x + V 1 x * d2V i 1 2 x) +
      (dWf x * dV i 2 x + Wf x * d2V i 2 2 x)
    have hF_c : Continuous F :=
      (((hV_p 0).1.mul (hdV_p i 0).1).add ((hV_p 1).1.mul (hdV_p i 1).1)).add
        (hW_p.1.mul (hdV_p i 2).1)
    have hdF_c : Continuous dF :=
      ((((hdV_p 0 2).1.mul (hdV_p i 0).1).add ((hV_p 0).1.mul (hd2V_c i 0 2))).add
        (((hdV_p 1 2).1.mul (hdV_p i 1).1).add ((hV_p 1).1.mul (hd2V_c i 1 2)))).add
        ((hdW_c.mul (hdV_p i 2).1).add (hW_p.1.mul (hd2V_c i 2 2)))
    have hF_per : IsBoxPeriodic L₁ L₂ h F :=
      ⟨fun x ↦ by dsimp only [F]; rw [(hV_p 0).2.1, (hdV_p i 0).2.1, (hV_p 1).2.1,
            (hdV_p i 1).2.1, hW_p.2.1, (hdV_p i 2).2.1],
        fun x ↦ by dsimp only [F]; rw [(hV_p 0).2.2.1, (hdV_p i 0).2.2.1, (hV_p 1).2.2.1,
            (hdV_p i 1).2.2.1, hW_p.2.2.1, (hdV_p i 2).2.2.1],
        fun x ↦ by dsimp only [F]; rw [(hV_p 0).2.2.2, (hdV_p i 0).2.2.2, (hV_p 1).2.2.2,
            (hdV_p i 1).2.2.2, hW_p.2.2.2, (hdV_p i 2).2.2.2]⟩
    have hFd : ∀ x t, HasDerivAt (fun s ↦ F (replaceCoord x 2 s)) (dF (replaceCoord x 2 t)) t :=
      fun x t ↦
        (((hVd 0 2 x t).mul (hdVd i 0 2 x t)).add ((hVd 1 2 x t).mul (hdVd i 1 2 x t))).add
          ((hWd x t).mul (hdVd i 2 2 x t))
    have hcongr_F : ∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h (convect3DCoeff L₁ L₂ h a w (a i)) x * d2V i 2 2 x =
        ∫ x in periodicBox L₁ L₂ h, F x * d2V i 2 2 x :=
      setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ by
        rw [fourierEval_convect3DCoeff hL₁ hL₂ hh ha_herm hw_herm (ha_herm i) ha2 hw2 (ha3 i) x]
    have hibp := setIntegral_periodicBox_axisDeriv_mul_eq_neg hL₁ hL₂ hh 2
      (f := dV i 2) (f' := d2V i 2 2) (g := F) (g' := dF)
      (hdV_p i 2).1 (hd2V_c i 2 2) hF_c hdF_c (hdV_p i 2).2 hF_per (hdVd i 2 2) hFd
    have hadv0 : ∫ x in periodicBox L₁ L₂ h,
        (V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x = 0 := by
      let U3 : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := ![V 0, V 1, Wf]
      let dU3 : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := ![dV 0 0, dV 1 1, dWf]
      have h0 := setIntegral_periodicBox_advect_mul_self_eq_zero hL₁ hL₂ hh
        (U := U3) (dU := dU3) (g := dV i 2) (dg := fun r ↦ d2V i 2 r)
        (fun r ↦ match r with | 0 => (hV_p 0).1 | 1 => (hV_p 1).1 | 2 => hW_p.1)
        (fun r ↦ match r with | 0 => (hdV_p 0 0).1 | 1 => (hdV_p 1 1).1 | 2 => hdW_c)
        (fun r ↦ match r with | 0 => (hV_p 0).2 | 1 => (hV_p 1).2 | 2 => hW_p.2)
        (hdV_p i 2).1 (fun r ↦ hd2V_c i 2 r) (hdV_p i 2).2
        (fun r x t ↦ match r with | 0 => hVd 0 0 x t | 1 => hVd 1 1 x t | 2 => hWd x t)
        (fun r x t ↦ hdVd i 2 r x t)
        (fun x ↦ by simp only [Fin.sum_univ_three, dU3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; exact hdiv_pt x)
      refine h0.symm ▸ setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
      simp only [Fin.sum_univ_three, U3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hd2_comm i 0 2, hd2_comm i 1 2]
    have hsplit_dF : ∫ x in periodicBox L₁ L₂ h, dF x * dV i 2 x =
        (∫ x in periodicBox L₁ L₂ h, dV i 0 x * dV 0 2 x * dV i 2 x) +
        (∫ x in periodicBox L₁ L₂ h, dV i 1 x * dV 1 2 x * dV i 2 x) -
        (∫ x in periodicBox L₁ L₂ h, dV 0 0 x * dV i 2 x * dV i 2 x) -
        (∫ x in periodicBox L₁ L₂ h, dV 1 1 x * dV i 2 x * dV i 2 x) := by
      have hi1 : IntegrableOn (fun x ↦
            (V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          ((((hV_p 0).1.mul (hd2V_c i 0 2)).add ((hV_p 1).1.mul (hd2V_c i 1 2))).add
            (hW_p.1.mul (hd2V_c i 2 2)) |>.mul (hdV_p i 2).1)
      have hi2 : IntegrableOn (fun x ↦ dV i 0 x * dV 0 2 x * dV i 2 x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          (((hdV_p i 0).1.mul (hdV_p 0 2).1).mul (hdV_p i 2).1)
      have hi3 : IntegrableOn (fun x ↦ dV i 1 x * dV 1 2 x * dV i 2 x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          (((hdV_p i 1).1.mul (hdV_p 1 2).1).mul (hdV_p i 2).1)
      have hi4 : IntegrableOn (fun x ↦ dV 0 0 x * dV i 2 x * dV i 2 x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          (((hdV_p 0 0).1.mul (hdV_p i 2).1).mul (hdV_p i 2).1)
      have hi5 : IntegrableOn (fun x ↦ dV 1 1 x * dV i 2 x * dV i 2 x)
          (periodicBox L₁ L₂ h) volume :=
        integrableOn_periodicBox_of_continuous
          (((hdV_p 1 1).1.mul (hdV_p i 2).1).mul (hdV_p i 2).1)
      have hi12 : IntegrableOn (fun x ↦
            (V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x +
            dV i 0 x * dV 0 2 x * dV i 2 x) (periodicBox L₁ L₂ h) volume := hi1.add hi2
      have hi123 : IntegrableOn (fun x ↦
            (V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x +
            dV i 0 x * dV 0 2 x * dV i 2 x + dV i 1 x * dV 1 2 x * dV i 2 x)
          (periodicBox L₁ L₂ h) volume := hi12.add hi3
      have hi1234 : IntegrableOn (fun x ↦
            (V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x +
            dV i 0 x * dV 0 2 x * dV i 2 x + dV i 1 x * dV 1 2 x * dV i 2 x -
            dV 0 0 x * dV i 2 x * dV i 2 x) (periodicBox L₁ L₂ h) volume := hi123.sub hi4
      have hpt : ∀ x, dF x * dV i 2 x =
          (V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x +
          dV i 0 x * dV 0 2 x * dV i 2 x + dV i 1 x * dV 1 2 x * dV i 2 x -
          dV 0 0 x * dV i 2 x * dV i 2 x - dV 1 1 x * dV i 2 x * dV i 2 x := fun x ↦ by
        have hd := hdiv_pt x
        dsimp only [dF]
        linear_combination dV i 2 x ^ 2 * hd
      calc ∫ x in periodicBox L₁ L₂ h, dF x * dV i 2 x
          = ∫ x in periodicBox L₁ L₂ h,
              ((V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x +
                dV i 0 x * dV 0 2 x * dV i 2 x + dV i 1 x * dV 1 2 x * dV i 2 x -
                dV 0 0 x * dV i 2 x * dV i 2 x - dV 1 1 x * dV i 2 x * dV i 2 x) :=
            setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ hpt x
        _ = (∫ x in periodicBox L₁ L₂ h,
              (V 0 x * d2V i 0 2 x + V 1 x * d2V i 1 2 x + Wf x * d2V i 2 2 x) * dV i 2 x) +
            (∫ x in periodicBox L₁ L₂ h, dV i 0 x * dV 0 2 x * dV i 2 x) +
            (∫ x in periodicBox L₁ L₂ h, dV i 1 x * dV 1 2 x * dV i 2 x) -
            (∫ x in periodicBox L₁ L₂ h, dV 0 0 x * dV i 2 x * dV i 2 x) -
            (∫ x in periodicBox L₁ L₂ h, dV 1 1 x * dV i 2 x * dV i 2 x) := by
            rw [integral_sub hi1234 hi5, integral_sub hi123 hi4, integral_add hi12 hi3,
              integral_add hi1 hi2]
        _ = _ := by rw [hadv0, zero_add]
    have hswap_mul : ∫ x in periodicBox L₁ L₂ h, F x * d2V i 2 2 x =
        -∫ x in periodicBox L₁ L₂ h, dF x * dV i 2 x := by
      have h1 : (fun x ↦ d2V i 2 2 x * F x) = fun x ↦ F x * d2V i 2 2 x := by ext x; ring
      have h2 : (fun x ↦ dV i 2 x * dF x) = fun x ↦ dF x * dV i 2 x := by ext x; ring
      rw [h1, h2] at hibp; exact hibp
    have ht1 := peStage3a_term_le hL₁ hL₂ hh hηb hηt ha_herm ha4 hM6 0 i 0 i
    have ht2 := peStage3a_term_le hL₁ hL₂ hh hηb hηt ha_herm ha4 hM6 1 i 1 i
    have ht3 := peStage3a_term_le hL₁ hL₂ hh hηb hηt ha_herm ha4 hM6 0 0 i i
    have ht4 := peStage3a_term_le hL₁ hL₂ hh hηb hηt ha_herm ha4 hM6 1 1 i i
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at ht1 ht2 ht3 ht4
    rw [hcongr_F, hswap_mul, hsplit_dF]
    dsimp only [dV, Z, Dz, G1] at ht1 ht2 ht3 ht4 ⊢
    linarith [neg_le_abs (∫ x in periodicBox L₁ L₂ h, dV i 0 x * dV 0 2 x * dV i 2 x),
      neg_le_abs (∫ x in periodicBox L₁ L₂ h, dV i 1 x * dV 1 2 x * dV i 2 x),
      le_abs_self (∫ x in periodicBox L₁ L₂ h, dV 0 0 x * dV i 2 x * dV i 2 x),
      le_abs_self (∫ x in periodicBox L₁ L₂ h, dV 1 1 x * dV i 2 x * dV i 2 x)]
  have hsum_2 := add_le_add (hcomp_le 0) (hcomp_le 1)
  have hlhs_eq : boxVolume L₁ L₂ h * (2 * (-∑ i : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re)) =
      2 * (boxVolume L₁ L₂ h * (-∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
          (convect3DCoeff L₁ L₂ h a w (a 0) k * starRingEnd ℂ (a 0 k)).re) +
        boxVolume L₁ L₂ h * (-∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
          (convect3DCoeff L₁ L₂ h a w (a 1) k * starRingEnd ℂ (a 1 k)).re)) := by
    rw [Fin.sum_univ_two]; ring
  have hη_sum : 16 * (ηb + 2 * ηt) = νmin := by dsimp only [ηb, ηt]; ring
  have hmul : boxVolume L₁ L₂ h * (2 * (-∑ i : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
        (convect3DCoeff L₁ L₂ h a w (a i) k * starRingEnd ℂ (a i k)).re)) ≤
      boxVolume L₁ L₂ h * (νmin * Dz + (Cc + Cg * G1) * Z) := by
    rw [hlhs_eq]
    have hrhs_eq : 2 * (4 * ((ηb + 2 * ηt) * (boxVolume L₁ L₂ h * Dz) +
          (((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / ηb) * (L₁ * L₂ * G1)) +
            2 * (ηt + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * ηt ^ 3))) *
            (boxVolume L₁ L₂ h * Z)) +
        4 * ((ηb + 2 * ηt) * (boxVolume L₁ L₂ h * Dz) +
          (((L₁⁻¹ + L₂⁻¹) ^ 2 + (1 + 2 / ηb) * (L₁ * L₂ * G1)) +
            2 * (ηt + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * ηt ^ 3))) *
            (boxVolume L₁ L₂ h * Z))) =
        boxVolume L₁ L₂ h * (νmin * Dz + (Cc + Cg * G1) * Z) := by
      calc _ = boxVolume L₁ L₂ h * ((16 * (ηb + 2 * ηt)) * Dz + (Cc + Cg * G1) * Z) := by
            dsimp only [Cc, Cg]; ring
        _ = boxVolume L₁ L₂ h * (νmin * Dz + (Cc + Cg * G1) * Z) := by rw [hη_sum]
    linarith
  exact le_of_mul_le_mul_left hmul hvol

/-- **Cao–Titi Stage 3a**: uniform-in-`T` a priori bound on `sup_{t ∈ [0, T]} ‖∂_z v(t)‖₂²` and
`∫₀ᵀ ‖∇ ∂_z v‖₂²` for every spectral local strong solution with initial datum `a₀`. -/
theorem peLocalSol_vertDeriv_bound {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a₀ : Fin 2 → Mode3 → ℂ} :
    ∃ C₃a : ℝ, 0 ≤ C₃a ∧
      ∀ (T : ℝ), 0 ≤ T → ∀ (a : ℝ → Fin 2 → Mode3 → ℂ),
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T a₀ a →
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a t i k‖ ^ 2) ≤ C₃a) ∧
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
          (Icc 0 T) volume ∧
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤ C₃a := by
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  let E0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, (if k = 0 then (0 : ℝ) else 1) * ‖a₀ i k‖ ^ 2
  let Y0 : ℝ := ∫ x in periodicBox L₁ L₂ h,
    (fourierEval L₁ L₂ h (modeBaroclinic (a₀ 0)) x ^ 2 +
      fourierEval L₁ L₂ h (modeBaroclinic (a₀ 1)) x ^ 2) ^ 3
  let M₆ : ℝ := Y0 * Real.exp (l6GrowthRate ν₁ ν₂ ν₃ L₁ L₂ h * (1 + boxVolume L₁ L₂ h * E0) *
    boxVolume L₁ L₂ h * (E0 / (2 * νmin)))
  let ηb : ℝ := νmin / 32
  let ηt : ℝ := νmin / 64
  have hηb : 0 < ηb := by dsimp only [ηb]; positivity
  have hηt : 0 < ηt := by dsimp only [ηt]; positivity
  let Cc : ℝ := 16 * ((L₁⁻¹ + L₂⁻¹) ^ 2 +
    2 * (ηt + 27 * (1 + loomisSixConst L₁ L₂ h * M₆ ^ 2) / (256 * ηt ^ 3)))
  let Cg : ℝ := 16 * ((1 + 2 / ηb) * (L₁ * L₂))
  let Z0 : ℝ := ∑ i : Fin 2, ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a₀ i k‖ ^ 2
  have hE0_nn : 0 ≤ E0 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by
    split_ifs <;> positivity
  have hZ0_nn : 0 ≤ Z0 := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCc_nn : 0 ≤ Cc := by
    have hKS := loomisSixConst_nonneg L₁ L₂ h
    dsimp only [Cc]; positivity
  have hCg_nn : 0 ≤ Cg := by dsimp only [Cg]; positivity
  let B3a : ℝ := (Z0 + Cc * (E0 / (2 * νmin))) * Real.exp (Cg * (E0 / (2 * νmin)))
  have hB3a_nn : 0 ≤ B3a :=
    mul_nonneg (add_nonneg hZ0_nn (mul_nonneg hCc_nn (div_nonneg hE0_nn (by positivity))))
      (Real.exp_nonneg _)
  refine ⟨max B3a (B3a / νmin), le_trans hB3a_nn (le_max_left _ _), fun T hT a hsol ↦ ?_⟩
  let W : Mode3 → ℝ := fun k ↦ modeFreq L₁ L₂ h k 2 ^ 2
  have hW : ∀ k : Mode3, 0 ≤ W k := fun k ↦ sq_nonneg _
  have hW_le_freq : ∀ k : Mode3, W k ≤ modeFreqSq L₁ L₂ h k := fun k ↦ by
    rw [modeFreqSq_def]
    exact Finset.single_le_sum (f := fun j : Fin 3 ↦ modeFreq L₁ L₂ h k j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hW_le : ∀ k : Mode3, W k ≤ 1 * modeWeight L₁ L₂ h 3 k := fun k ↦ by
    rw [one_mul]
    have h1 : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k := by
      rw [modeWeight_def, pow_one]; linarith
    exact (hW_le_freq k).trans (h1.trans (by
      rw [modeWeight_def, modeWeight_def]
      exact pow_le_pow_right₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
        (by decide : 1 ≤ 3)))
  obtain ⟨hZ_cont, hZ_eq, hvisc_int, hconv_int⟩ :=
    peLocalSol_weighted_energy hν₁ hν₂ hν₃ hL₁ hL₂ hh hT zero_le_one hsol hW hW_le
  obtain ⟨_, hG1_int, hG1_le, _⟩ :=
    peLocalSol_zeroMean_l2_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  have hM6_t := peLocalSol_baroclinic_l6_comp_bound hν₁ hν₂ hν₃ hL₁ hL₂ hh hT hsol
  let Z : ℝ → ℝ := fun t ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * ‖a t i k‖ ^ 2
  let Dz : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  let G1 : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  have hDz_int_i : ∀ i : Fin 2, IntegrableOn
      (fun s ↦ ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume :=
    fun i ↦ by
      have hmeas : ∀ N : ℕ, AEStronglyMeasurable
          (fun s ↦ ∑ k ∈ modeBox N, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
          (volume.restrict (Icc 0 T)) := fun N ↦
        Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
          (((hsol.cont i k).norm.pow 2).const_mul _).aestronglyMeasurable measurableSet_Icc
      have hle4 : ∀ k : Mode3, W k * modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 4 k := fun k ↦ by
        have h1 : W k * modeFreqSq L₁ L₂ h k ≤ modeFreqSq L₁ L₂ h k ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hW_le_freq k) (modeFreqSq_nonneg k)
        have h2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]
          nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
        exact h1.trans (h2.trans (by
          rw [modeWeight_def, modeWeight_def]
          exact pow_le_pow_right₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
            (by decide : 2 ≤ 4)))
      have hlim : ∀ᵐ s ∂volume.restrict (Icc 0 T),
          Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
            atTop (𝓝 (∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)) := by
        filter_upwards [hsol.h4_ae] with s ha4
        exact tendsto_sum_modeBox (Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (hle4 k) (sq_nonneg _)) (ha4 i))
      refine Integrable.mono' (hsol.h4_int i)
        (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) ?_
      filter_upwards [hsol.h4_ae] with s ha4
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦
        mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))]
      exact (Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hle4 k) (sq_nonneg _)) (ha4 i)).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (hle4 k) (sq_nonneg _)) (ha4 i)
  have hDz_int : IntegrableOn Dz (Icc 0 T) volume := by
    change IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume
    simp_rw [Fin.sum_univ_two]
    exact (hDz_int_i 0).add (hDz_int_i 1)
  have hZ_bdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, Z t ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ_cont
    exact ⟨M, fun t ht ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM t ht)⟩
  obtain ⟨MZ, hMZ⟩ := hZ_bdd
  have hZ_nn : ∀ t, 0 ≤ Z t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (hW k) (sq_nonneg _)
  have hDz_nn : ∀ s, 0 ≤ Dz s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _)
  have hG1_nn : ∀ s, 0 ≤ G1 s := fun s ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun k ↦
    mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)
  have hZ_le_G1 : ∀ s ∈ Icc 0 T, Z s ≤ G1 s := fun s hs ↦
    Finset.sum_le_sum fun i _ ↦ by
      have h1s : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (by
            have hmf := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
            have h1k : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k := by
              rw [modeWeight_def, pow_one]; linarith
            have h13 : modeWeight L₁ L₂ h 1 k ≤ modeWeight L₁ L₂ h 3 k := by
              rw [modeWeight_def, modeWeight_def]
              exact pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 3)
            exact h1k.trans h13) (sq_nonneg _)) (hsol.h3 s hs i)
      exact (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hW_le_freq k) (sq_nonneg _)) h1s).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (hW_le_freq k) (sq_nonneg _)) h1s
  have hZ_int : IntegrableOn Z (Icc 0 T) volume := hZ_cont.integrableOn_Icc
  have hGZ_int : IntegrableOn (fun s ↦ (Cg * G1 s) * Z s) (Icc 0 T) volume := by
    refine Integrable.mono' ((hG1_int.const_mul Cg).const_mul (max MZ 0))
      ((hG1_int.const_mul Cg).aestronglyMeasurable.mul hZ_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hCg_nn (hG1_nn s)) (hZ_nn s)),
      mul_comm (max MZ 0)]
    exact mul_le_mul_of_nonneg_left ((hMZ s hs).trans (le_max_left _ _))
      (mul_nonneg hCg_nn (hG1_nn s))
  have hvisc_ge : ∀ s ∈ Icc 0 T,
      (∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖a s i k‖ ^ 2) →
      νmin * Dz s ≤ ∑ i : Fin 2, ∑' k : Mode3,
        W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := fun s _ ha4 ↦ by
    dsimp only [Dz]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let νmax : ℝ := max ν₁ (max ν₂ ν₃)
    have hvs : Summable fun k ↦ W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k))
          (sq_nonneg _))
        (fun k ↦ by
          have hv1 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 1 k := by
            rw [anisoViscCoeff_def, modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]
            have h0 : ν₁ ≤ νmax := le_max_left _ _
            have h1 : ν₂ ≤ νmax := (le_max_left _ _).trans (le_max_right _ _)
            have h2 : ν₃ ≤ νmax := (le_max_right _ _).trans (le_max_right _ _)
            nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1),
              sq_nonneg (modeFreq L₁ L₂ h k 2)]
          have h1 := mul_le_mul (hW_le k) hv1
            (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le _ _ _ k)
            (mul_nonneg zero_le_one (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le)
          have hmw : modeWeight L₁ L₂ h 3 k * modeWeight L₁ L₂ h 1 k = modeWeight L₁ L₂ h 4 k := by
            simp only [modeWeight_def]; ring
          have h2 : W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ νmax * modeWeight L₁ L₂ h 4 k :=
            calc W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k
                ≤ 1 * modeWeight L₁ L₂ h 3 k * (νmax * modeWeight L₁ L₂ h 1 k) := h1
              _ = νmax * (modeWeight L₁ L₂ h 3 k * modeWeight L₁ L₂ h 1 k) := by ring
              _ = νmax * modeWeight L₁ L₂ h 4 k := by rw [hmw]
          have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖a s i k‖)
          linarith) ((ha4 i).mul_left νmax)
    have hdz_s : Summable fun k ↦ W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ by
          have hlo := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
            L₁ L₂ h k
          have hmul := mul_le_mul_of_nonneg_left hlo (hW k)
          have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖a s i k‖)
          have hdiv := (le_div_iff₀' hνmin).mpr (by linarith :
            νmin * (W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) ≤
              W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2)
          simpa [div_eq_inv_mul] using hdiv) (hvs.mul_left νmin⁻¹)
    rw [← tsum_mul_left]
    refine (hdz_s.mul_left νmin).tsum_le_tsum (fun k ↦ ?_) hvs
    have hlo := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) L₁ L₂ h k
    have h1 := mul_le_mul_of_nonneg_left hlo (hW k)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a s i k‖)
    linarith
  have hineq : ∀ t ∈ Icc 0 T,
      Z t + ∫ s in Ioo 0 t, νmin * Dz s ≤
        Z 0 + (∫ s in Ioo 0 t, Cc * Z s) + ∫ s in Ioo 0 t, (Cg * G1 s) * Z s := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hEq := hZ_eq t ht
    have hv_le : ∫ s in Ioo 0 t, νmin * Dz s ≤
        ∫ s in Ioo 0 t, ∑ i : Fin 2, ∑' k : Mode3,
          W k * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
      refine integral_mono_ae ((hDz_int.mono_set hsub).const_mul νmin)
        (hvisc_int.mono_set hsub) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hsol.h4_ae] with s hs ha4
      exact hvisc_ge s (hsub hs) ha4
    have h12_int : IntegrableOn (fun s ↦ νmin * Dz s + Cc * Z s) (Ioo 0 t) volume :=
      ((hDz_int.mono_set hsub).const_mul νmin).add ((hZ_int.mono_set hsub).const_mul Cc)
    have hc_le : -2 * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
          W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
            starRingEnd ℂ (a s i k)).re) ≤
        ∫ s in Ioo 0 t, (νmin * Dz s + Cc * Z s + (Cg * G1 s) * Z s) := by
      have hlhs : -2 * ∫ s in Ioo 0 t, (∑ i : Fin 2, ∑' k : Mode3,
            W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
              starRingEnd ℂ (a s i k)).re) =
          ∫ s in Ioo 0 t, 2 * (-∑ i : Fin 2, ∑' k : Mode3,
            W k * (convect3DCoeff L₁ L₂ h (a s) (baroclinicCoeff L₁ L₂ h (a s)) (a s i) k *
              starRingEnd ℂ (a s i k)).re) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      rw [hlhs]
      refine integral_mono_ae (((hconv_int.mono_set hsub).neg).const_mul 2)
        (h12_int.add (hGZ_int.mono_set hsub)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub hsol.h4_ae] with s hs ha4
      have hsT : s ∈ Icc 0 T := hsub hs
      have hst := peStage3a_step hν₁ hν₂ hν₃ hL₁ hL₂ hh (hsol.herm s hsT) ha4 (hsol.div s hsT)
        (hM6_t s hsT)
      have hrew : νmin * Dz s + (Cc + Cg * G1 s) * Z s =
          νmin * Dz s + Cc * Z s + (Cg * G1 s) * Z s := by ring
      dsimp only [Z, Dz, G1, W, νmin, ηb, ηt, Cc, Cg, M₆, Y0, E0] at hst hrew ⊢
      linarith
    rw [integral_add h12_int (hGZ_int.mono_set hsub),
      integral_add ((hDz_int.mono_set hsub).const_mul νmin) ((hZ_int.mono_set hsub).const_mul Cc)]
      at hc_le
    dsimp only [Z] at hEq ⊢
    linarith
  have hgron := gronwall_integral_with_dissipation hMZ
    (fun s _ ↦ mul_nonneg hνmin.le (hDz_nn s))
    (fun s _ ↦ mul_nonneg hCg_nn (hG1_nn s))
    (fun s _ ↦ mul_nonneg hCc_nn (hZ_nn s))
    (hG1_int.const_mul Cg) (hZ_int.const_mul Cc) hGZ_int hineq
  have hbound : ∀ t ∈ Icc 0 T, Z t + ∫ s in Ioo 0 t, νmin * Dz s ≤ B3a := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hZ0_eq : Z 0 = Z0 := by simp only [Z, Z0, W, hsol.init]
    have hb_le : ∫ s in Ioo 0 t, Cc * Z s ≤ Cc * (E0 / (2 * νmin)) := by
      calc ∫ s in Ioo 0 t, Cc * Z s
          ≤ ∫ s in Icc 0 T, Cc * Z s :=
            setIntegral_mono_set (hZ_int.const_mul Cc)
              (Eventually.of_forall fun s ↦ mul_nonneg hCc_nn (hZ_nn s)) hsub.eventuallySubset
        _ ≤ ∫ s in Icc 0 T, Cc * G1 s :=
            setIntegral_mono_on (hZ_int.const_mul Cc) (hG1_int.const_mul Cc) measurableSet_Icc
              fun s hs ↦ mul_le_mul_of_nonneg_left (hZ_le_G1 s hs) hCc_nn
        _ = Cc * ∫ s in Icc 0 T, G1 s := integral_const_mul _ _
        _ ≤ Cc * (E0 / (2 * νmin)) := mul_le_mul_of_nonneg_left hG1_le hCc_nn
    have ha_le : ∫ s in Ioo 0 t, Cg * G1 s ≤ Cg * (E0 / (2 * νmin)) := by
      calc ∫ s in Ioo 0 t, Cg * G1 s
          ≤ ∫ s in Icc 0 T, Cg * G1 s :=
            setIntegral_mono_set (hG1_int.const_mul Cg)
              (Eventually.of_forall fun s ↦ mul_nonneg hCg_nn (hG1_nn s)) hsub.eventuallySubset
        _ = Cg * ∫ s in Icc 0 T, G1 s := integral_const_mul _ _
        _ ≤ Cg * (E0 / (2 * νmin)) := mul_le_mul_of_nonneg_left hG1_le hCg_nn
    have hg := hgron t ht
    rw [hZ0_eq] at hg
    refine hg.trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ha_le) (Real.exp_nonneg _)
      (add_nonneg hZ0_nn (mul_nonneg hCc_nn (div_nonneg hE0_nn (by positivity)))))
  refine ⟨fun t ht ↦ ?_, hDz_int, ?_⟩
  · have hnn : 0 ≤ ∫ s in Ioo 0 t, νmin * Dz s :=
      integral_nonneg fun s ↦ mul_nonneg hνmin.le (hDz_nn s)
    exact (by linarith [hbound t ht] : Z t ≤ B3a).trans (le_max_left _ _)
  · have hT_b := hbound T ⟨hT, le_rfl⟩
    rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Icc] at hT_b
    have hDz_le : ∫ s in Icc 0 T, Dz s ≤ B3a / νmin := by
      rw [le_div_iff₀' hνmin]; linarith [hZ_nn T]
    exact hDz_le.trans (le_max_right _ _)

end Stage3a

end
end
end TauCeti.PDE
