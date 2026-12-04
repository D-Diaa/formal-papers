module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lesch Rearrangement Integrals and Angular-to-Half-Line Reductions

This module develops the trigonometric-to-half-line integral reductions and the scalar two-factor
Lesch integral family

`leschIntegral m n β s =
  4 * ∫ u in Set.Ioi 0, u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n)`

arising in Wodzicki-residue and spectral-action calculations for anisotropic elliptic operators on
noncommutative two-tori.

## Main declarations

- **Angular symmetry and tangent substitution**:
  - `NoncommutativeGeometry.intervalIntegral_cos_sin_odd_left`,
    `NoncommutativeGeometry.intervalIntegral_cos_sin_odd_right`: vanishing of
    `∫ φ in 0..2π, (cos φ ^ a * sin φ ^ b) • g (cos φ ^ 2) (sin φ ^ 2)` when `a` or `b` is odd.
  - `NoncommutativeGeometry.intervalIntegral_cos_sq_sin_sq_eq_four_smul`,
    `NoncommutativeGeometry.intervalIntegral_cos_sq_sin_sq_eq_four_mul`: quadrant
    reduction `∫ φ in 0..2π, f (cos φ ^ 2) (sin φ ^ 2) = 4 • ∫ φ in 0..π/2, ...`.
  - `NoncommutativeGeometry.intervalIntegrable_comp_tan_iff`,
    `NoncommutativeGeometry.intervalIntegral_comp_tan_eq_integral_Ioi_smul`,
    `NoncommutativeGeometry.intervalIntegral_comp_tan_eq_integral_Ioi`,
    `NoncommutativeGeometry.intervalIntegral_cos_sin_even_eq_integral_Ioi`: tangent
    substitution `z = tan φ` from `[0, π / 2]` to `(0, ∞)` and general Banach-space even-power
    reduction over `[0, 2π]`.
  - `NoncommutativeGeometry.integral_cos_sin_div_eq_leschIntegral`: homogeneous
    angular-to-half-line identity expressing angular two-factor integrals in terms of
    `leschIntegral`.
- **Scalar Lesch integrals, recurrences, and closed forms (`m + n ≤ 5`)**:
  - `NoncommutativeGeometry.leschIntegral`,
    `NoncommutativeGeometry.leschIntegral_def`,
    `NoncommutativeGeometry.integrableOn_leschIntegrand`: definition and integrability for
    `s > 0` and `β < m + n`.
  - `NoncommutativeGeometry.leschIntegral_one_zero_zero`,
    `NoncommutativeGeometry.leschIntegral_succ_zero_zero`,
    `NoncommutativeGeometry.leschIntegral_zero_right_indep`,
    `NoncommutativeGeometry.leschIntegral_zero_left`,
    `NoncommutativeGeometry.leschIntegral_succ_beta`,
    `NoncommutativeGeometry.leschIntegral_partial_fraction`,
    `NoncommutativeGeometry.leschIntegral_at_one`,
    `NoncommutativeGeometry.leschIntegral_swap`: base value, integration-by-parts
    recurrence, parameter-independence, beta-shift, partial-fraction identity, `s = 1` collapse,
    and `(m, n)` inversion symmetry.
  - Closed-form rational evaluations `leschIntegral_<m>_<n>_<beta>` for all `m ≥ 1`, `n ≥ 0`,
    `m + n ≤ 5`, and `β < m + n`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Interval Topology

namespace NoncommutativeGeometry

/-! ### Angular integrals, odd-power vanishing, and tangent substitution -/

section AngularIntegrals

private lemma intervalIntegral_eq_zero_of_sub_left_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} {c a b : ℝ}
    (hF : ∀ φ, F (c - φ) = -F φ) (ha : c - b = a) (hb : c - a = b) :
    ∫ φ in a..b, F φ = 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_left F c (a := a) (b := b)
  simp_rw [hF, intervalIntegral.integral_neg, ha, hb] at hcomp
  have htwo : (2 : ℝ) • ∫ φ in a..b, F φ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hcomp]
    abel
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- An angular integrand over `[0, 2π]` carrying an odd power of `cos φ` against any function of
`cos² φ` and `sin² φ` vanishes identically. -/
theorem intervalIntegral_cos_sin_odd_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℕ) (ha : Odd a) (g : ℝ → ℝ → E) :
    ∫ φ in (0 : ℝ)..(2 * π),
      (Real.cos φ ^ a * Real.sin φ ^ b) • g (Real.cos φ ^ 2) (Real.sin φ ^ 2) = 0 := by
  let F : ℝ → E := fun φ ↦
    (Real.cos φ ^ a * Real.sin φ ^ b) • g (Real.cos φ ^ 2) (Real.sin φ ^ 2)
  change ∫ φ in (0 : ℝ)..(2 * π), F φ = 0
  by_cases hInt : IntervalIntegrable F volume 0 (2 * π)
  · have hmem : π ∈ [[(0 : ℝ), 2 * π]] := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    obtain ⟨h0π, hπ2π⟩ := (IntervalIntegrable.trans_iff hmem).mp hInt
    have h1 : ∀ φ, F (π - φ) = -F φ := fun φ ↦ by
      simp only [F, Real.cos_pi_sub, Real.sin_pi_sub, Odd.neg_pow ha, neg_sq, neg_mul, neg_smul]
    have h2 : ∀ φ, F (3 * π - φ) = -F φ := fun φ ↦ by
      have hc : Real.cos (3 * π - φ) = -Real.cos φ := by
        rw [show 3 * π - φ = (π - φ) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi_sub]
      have hs : Real.sin (3 * π - φ) = Real.sin φ := by
        rw [show 3 * π - φ = (π - φ) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi_sub]
      simp only [F, hc, hs, Odd.neg_pow ha, neg_sq, neg_mul, neg_smul]
    rw [← intervalIntegral.integral_add_adjacent_intervals h0π hπ2π,
      intervalIntegral_eq_zero_of_sub_left_neg h1 (sub_self π) (sub_zero π),
      intervalIntegral_eq_zero_of_sub_left_neg h2 (by ring) (by ring), zero_add]
  · exact intervalIntegral.integral_undef hInt

/-- An angular integrand over `[0, 2π]` carrying an odd power of `sin φ` against any function of
`cos² φ` and `sin² φ` vanishes identically. -/
theorem intervalIntegral_cos_sin_odd_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℕ) (hb : Odd b) (g : ℝ → ℝ → E) :
    ∫ φ in (0 : ℝ)..(2 * π),
      (Real.cos φ ^ a * Real.sin φ ^ b) • g (Real.cos φ ^ 2) (Real.sin φ ^ 2) = 0 := by
  let F : ℝ → E := fun φ ↦
    (Real.cos φ ^ a * Real.sin φ ^ b) • g (Real.cos φ ^ 2) (Real.sin φ ^ 2)
  change ∫ φ in (0 : ℝ)..(2 * π), F φ = 0
  by_cases hInt : IntervalIntegrable F volume 0 (2 * π)
  · have hmem : π ∈ [[(0 : ℝ), 2 * π]] := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    obtain ⟨h0π, hπ2π⟩ := (IntervalIntegrable.trans_iff hmem).mp hInt
    have hF : ∀ φ, F (2 * π - φ) = -F φ := fun φ ↦ by
      simp only [F, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Odd.neg_pow hb, neg_sq, mul_neg,
        neg_smul]
    have hcomp := intervalIntegral.integral_comp_sub_left F (2 * π) (a := 0) (b := π)
    simp_rw [hF, intervalIntegral.integral_neg, show 2 * π - π = π by ring, sub_zero] at hcomp
    rw [← intervalIntegral.integral_add_adjacent_intervals h0π hπ2π, ← hcomp, add_neg_cancel]
  · exact intervalIntegral.integral_undef hInt

/-- Quadrant symmetry over `[0, 2π]` for any function of `cos² φ` and `sin² φ` valued in a real
normed vector space. -/
theorem intervalIntegral_cos_sq_sin_sq_eq_four_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → ℝ → E) :
    ∫ φ in (0 : ℝ)..(2 * π), f (Real.cos φ ^ 2) (Real.sin φ ^ 2) =
      (4 : ℝ) • ∫ φ in (0 : ℝ)..(π / 2), f (Real.cos φ ^ 2) (Real.sin φ ^ 2) := by
  let G : ℝ → E := fun φ ↦ f (Real.cos φ ^ 2) (Real.sin φ ^ 2)
  change ∫ φ in (0 : ℝ)..(2 * π), G φ = (4 : ℝ) • ∫ φ in (0 : ℝ)..(π / 2), G φ
  have hpi : ∀ φ, G (φ + π) = G φ := fun φ ↦ by
    simp only [G, Real.cos_add_pi, Real.sin_add_pi, neg_sq]
  have hsub : ∀ φ, G (π - φ) = G φ := fun φ ↦ by
    simp only [G, Real.cos_pi_sub, Real.sin_pi_sub, neg_sq]
  by_cases hInt : IntervalIntegrable G volume 0 (2 * π)
  · have hmem1 : π ∈ [[(0 : ℝ), 2 * π]] := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have hmem2 : π / 2 ∈ [[(0 : ℝ), π]] := by
      rw [uIcc_of_le Real.pi_pos.le]
      exact ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩
    obtain ⟨h0π, hπ2π⟩ := (IntervalIntegrable.trans_iff hmem1).mp hInt
    obtain ⟨h0h, hhπ⟩ := (IntervalIntegrable.trans_iff hmem2).mp h0π
    have hhalf : ∫ φ in (π / 2)..π, G φ = ∫ φ in (0 : ℝ)..(π / 2), G φ := by
      have hc := intervalIntegral.integral_comp_sub_left G π (a := 0) (b := π / 2)
      simp_rw [hsub, show π - π / 2 = π / 2 by ring, sub_zero] at hc
      exact hc.symm
    have hfull : ∫ φ in π..(2 * π), G φ = ∫ φ in (0 : ℝ)..π, G φ := by
      have hc := intervalIntegral.integral_comp_add_right G π (a := 0) (b := π)
      simp_rw [hpi, zero_add, show π + π = 2 * π by ring] at hc
      exact hc.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals h0π hπ2π, hfull,
      ← intervalIntegral.integral_add_adjacent_intervals h0h hhπ, hhalf, ← two_smul ℝ,
      ← two_smul ℝ, smul_smul]
    norm_num
  · have hnot : ¬IntervalIntegrable G volume 0 (π / 2) := by
      intro h0h
      have hhπ : IntervalIntegrable G volume (π / 2) π := by
        have hcomp := (h0h.comp_sub_left π).symm
        rw [show π - π / 2 = π / 2 by ring, sub_zero] at hcomp
        exact hcomp.congr_ae (ae_of_all _ hsub)
      have h0π : IntervalIntegrable G volume 0 π := h0h.trans hhπ
      have hπ2π : IntervalIntegrable G volume π (2 * π) := by
        have hcomp := h0π.comp_sub_right π
        rw [zero_add, show π + π = 2 * π by ring] at hcomp
        exact hcomp.congr_ae (ae_of_all _ fun φ ↦
          by simpa only [sub_add_cancel] using (hpi (φ - π)).symm)
      exact hInt (h0π.trans hπ2π)
    rw [intervalIntegral.integral_undef hInt, intervalIntegral.integral_undef hnot, smul_zero]

/-- Scalar quadrant symmetry over `[0, 2π]` for `f : ℝ → ℝ → ℝ`. -/
theorem intervalIntegral_cos_sq_sin_sq_eq_four_mul (f : ℝ → ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), f (Real.cos φ ^ 2) (Real.sin φ ^ 2) =
      4 * ∫ φ in (0 : ℝ)..(π / 2), f (Real.cos φ ^ 2) (Real.sin φ ^ 2) := by
  simpa only [smul_eq_mul] using intervalIntegral_cos_sq_sin_sq_eq_four_smul f

private lemma arctan_image_Ioi : Real.arctan '' Ioi (0 : ℝ) = Ioo 0 (π / 2) := by
  ext φ
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Real.arctan_pos.mpr hz, Real.arctan_lt_pi_div_two z⟩
  · intro hφ
    refine ⟨Real.tan φ, Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2, ?_⟩
    exact Real.arctan_tan (by linarith [Real.pi_pos, hφ.1]) hφ.2

/-- Integrability equivalence for the tangent substitution `z = tan φ` between `(0, π / 2)` and
`(0, ∞)`. -/
theorem intervalIntegrable_comp_tan_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) :
    IntervalIntegrable (fun φ ↦ F (Real.tan φ)) volume 0 (π / 2) ↔
      IntegrableOn (fun z ↦ (1 + z ^ 2)⁻¹ • F z) (Ioi 0) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_div_two_pos.le,
    ← arctan_image_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun z _ ↦ (Real.hasDerivAt_arctan z).hasDerivWithinAt) Real.arctan_injective.injOn]
  refine integrableOn_congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
  rw [one_div, abs_of_pos (by positivity), Real.tan_arctan]

/-- Tangent substitution `z = tan φ` for Bochner integrals over `[0, π / 2]` into a real normed
vector space. -/
theorem intervalIntegral_comp_tan_eq_integral_Ioi_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ → E) :
    ∫ φ in (0 : ℝ)..(π / 2), F (Real.tan φ) =
      ∫ z in Ioi (0 : ℝ), (1 + z ^ 2)⁻¹ • F z := by
  rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo,
    ← arctan_image_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun z _ ↦ (Real.hasDerivAt_arctan z).hasDerivWithinAt) Real.arctan_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [one_div, abs_of_pos (by positivity), Real.tan_arctan]

/-- Scalar tangent substitution `z = tan φ`:
`∫ φ in 0..π / 2, F (tan φ) = ∫ z in Ioi 0, F z / (1 + z ^ 2)`. -/
theorem intervalIntegral_comp_tan_eq_integral_Ioi (F : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..(π / 2), F (Real.tan φ) =
      ∫ z in Ioi (0 : ℝ), F z / (1 + z ^ 2) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using intervalIntegral_comp_tan_eq_integral_Ioi_smul F

/-- Even-power angular-to-half-line reduction over `[0, 2π]` for any function of `cos² φ` and
`sin² φ` valued in a real normed vector space, via `z = tan φ`. -/
theorem intervalIntegral_cos_sin_even_eq_integral_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α β : ℕ) (f : ℝ → ℝ → E) :
    ∫ φ in (0 : ℝ)..(2 * π),
      (Real.cos φ ^ (2 * α) * Real.sin φ ^ (2 * β)) • f (Real.cos φ ^ 2) (Real.sin φ ^ 2) =
      (4 : ℝ) • ∫ z in Ioi (0 : ℝ),
        (z ^ (2 * β) / (1 + z ^ 2) ^ (α + β + 1)) •
          f (1 / (1 + z ^ 2)) (z ^ 2 / (1 + z ^ 2)) := by
  have hsq :
      (fun φ : ℝ ↦ (Real.cos φ ^ (2 * α) * Real.sin φ ^ (2 * β)) •
        f (Real.cos φ ^ 2) (Real.sin φ ^ 2)) =
      fun φ ↦ ((Real.cos φ ^ 2) ^ α * (Real.sin φ ^ 2) ^ β) •
        f (Real.cos φ ^ 2) (Real.sin φ ^ 2) := by
    ext φ; simp only [pow_mul]
  rw [hsq, intervalIntegral_cos_sq_sin_sq_eq_four_smul
    (fun x y ↦ (x ^ α * y ^ β) • f x y)]
  let F : ℝ → E := fun z ↦
    (z ^ (2 * β) / (1 + z ^ 2) ^ (α + β)) • f (1 / (1 + z ^ 2)) (z ^ 2 / (1 + z ^ 2))
  have hcongr :
      ∫ φ in (0 : ℝ)..(π / 2),
        ((Real.cos φ ^ 2) ^ α * (Real.sin φ ^ 2) ^ β) • f (Real.cos φ ^ 2) (Real.sin φ ^ 2) =
      ∫ φ in (0 : ℝ)..(π / 2), F (Real.tan φ) := by
    refine intervalIntegral.integral_congr_uIoo fun φ hφ ↦ ?_
    rw [uIoo_of_le Real.pi_div_two_pos.le] at hφ
    have hc : Real.cos φ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩).ne'
    have h1tan : 1 + Real.tan φ ^ 2 = (Real.cos φ ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hc),
        Real.cos_sq_add_sin_sq, inv_eq_one_div]
    have hcs : 1 / (1 + Real.tan φ ^ 2) = Real.cos φ ^ 2 := by rw [h1tan, one_div, inv_inv]
    have hsn : Real.tan φ ^ 2 / (1 + Real.tan φ ^ 2) = Real.sin φ ^ 2 := by
      rw [h1tan, Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc]
    have hscal : Real.tan φ ^ (2 * β) / (1 + Real.tan φ ^ 2) ^ (α + β) =
        (Real.cos φ ^ 2) ^ α * (Real.sin φ ^ 2) ^ β := by
      rw [h1tan, inv_pow, div_inv_eq_mul, Real.tan_eq_sin_div_cos, div_pow,
        pow_mul (Real.sin φ) 2 β, pow_mul (Real.cos φ) 2 β, pow_add]
      field_simp [hc]
    dsimp only [F]
    rw [hcs, hsn, hscal]
  rw [hcongr, intervalIntegral_comp_tan_eq_integral_Ioi_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  dsimp only [F]
  rw [smul_smul]
  congr 1
  rw [inv_mul_eq_div, div_div, ← pow_succ]

end AngularIntegrals

/-! ### Scalar Lesch integrals, integrability, and recurrences -/

section LeschCore

/-- The scalar two-factor Lesch integral:
`4 * ∫ u in Ioi 0, u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n)`. -/
noncomputable def leschIntegral (m n β : ℕ) (s : ℝ) : ℝ :=
  4 * ∫ u in Ioi (0 : ℝ), u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n)

/-- Unfolding lemma for `leschIntegral`. -/
theorem leschIntegral_def (m n β : ℕ) (s : ℝ) :
    leschIntegral m n β s =
      4 * ∫ u in Ioi (0 : ℝ), u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n) :=
  rfl

/-- Integrability of the Lesch integrand on `(0, ∞)` whenever `s > 0` and `β < m + n`. -/
theorem integrableOn_leschIntegrand (m n β : ℕ) {s : ℝ} (hs : 0 < s) (hβ : β < m + n) :
    IntegrableOn (fun u : ℝ ↦ u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n))
      (Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n)
  have hcont : Continuous f := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
    positivity
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hmaj : IntegrableOn (fun u : ℝ ↦ (s ^ (2 * n))⁻¹ * u ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hmaj.mono' (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hu0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_inv,
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc u ^ (2 * β) * (s ^ (2 * n) * u ^ 2)
        = u ^ (2 * β + 2) * s ^ (2 * n) := by ring
      _ ≤ u ^ (2 * (m + n)) * s ^ (2 * n) := by
          gcongr
          · exact hu.le
          · omega
      _ = (u ^ 2) ^ m * (s ^ 2 * u ^ 2) ^ n := by ring
      _ ≤ 1 * ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n) := by
          rw [one_mul]
          refine mul_le_mul (pow_le_pow_left₀ (sq_nonneg u) (by linarith) m)
            (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity) (by positivity)

/-- Homogeneous angular-to-half-line identity: for `m + n = α + β + 1` and `c₁ > 0`,
integrating `cos^(2α) φ * sin^(2β) φ / ((cos² φ + c₁² sin² φ)^m (cos² φ + c₂² sin² φ)^n)`
over `[0, 2π]` equals `c₁^(-(2β+1)) * leschIntegral m n β (c₂ / c₁)`. -/
theorem integral_cos_sin_div_eq_leschIntegral {m n α β : ℕ}
    (hdeg : m + n = α + β + 1) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    ∫ φ in (0 : ℝ)..(2 * π),
      Real.cos φ ^ (2 * α) * Real.sin φ ^ (2 * β) /
        ((Real.cos φ ^ 2 + c₁ ^ 2 * Real.sin φ ^ 2) ^ m *
          (Real.cos φ ^ 2 + c₂ ^ 2 * Real.sin φ ^ 2) ^ n) =
      c₁ ^ (-(2 * β + 1 : ℤ)) * leschIntegral m n β (c₂ / c₁) := by
  have hsmul :
      (fun φ : ℝ ↦ Real.cos φ ^ (2 * α) * Real.sin φ ^ (2 * β) /
        ((Real.cos φ ^ 2 + c₁ ^ 2 * Real.sin φ ^ 2) ^ m *
          (Real.cos φ ^ 2 + c₂ ^ 2 * Real.sin φ ^ 2) ^ n)) =
      fun φ ↦ (Real.cos φ ^ (2 * α) * Real.sin φ ^ (2 * β)) •
        ((Real.cos φ ^ 2 + c₁ ^ 2 * Real.sin φ ^ 2) ^ m *
          (Real.cos φ ^ 2 + c₂ ^ 2 * Real.sin φ ^ 2) ^ n)⁻¹ := by
    ext φ; rw [smul_eq_mul, div_eq_mul_inv]
  rw [hsmul, intervalIntegral_cos_sin_even_eq_integral_Ioi α β
    (fun x y ↦ ((x + c₁ ^ 2 * y) ^ m * (x + c₂ ^ 2 * y) ^ n)⁻¹), smul_eq_mul]
  have hclean :
      (∫ z in Ioi (0 : ℝ),
        (z ^ (2 * β) / (1 + z ^ 2) ^ (α + β + 1)) •
          ((1 / (1 + z ^ 2) + c₁ ^ 2 * (z ^ 2 / (1 + z ^ 2))) ^ m *
            (1 / (1 + z ^ 2) + c₂ ^ 2 * (z ^ 2 / (1 + z ^ 2))) ^ n)⁻¹) =
        ∫ z in Ioi (0 : ℝ),
          c₁ ^ (-(2 * β : ℤ)) *
            ((c₁ * z) ^ (2 * β) /
              ((1 + (c₁ * z) ^ 2) ^ m * (1 + (c₂ / c₁) ^ 2 * (c₁ * z) ^ 2) ^ n)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have hz : 1 + z ^ 2 ≠ 0 := by positivity
    have hcz : c₁ ^ (-(2 * β : ℤ)) * (c₁ * z) ^ (2 * β) = z ^ (2 * β) := by
      rw [mul_pow, show -(2 * β : ℤ) = -((2 * β : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc₁.ne'), one_mul]
    have hsub : (c₂ / c₁) ^ 2 * (c₁ * z) ^ 2 = c₂ ^ 2 * z ^ 2 := by
      field_simp [hc₁.ne']
    have h1 : 1 / (1 + z ^ 2) + c₁ ^ 2 * (z ^ 2 / (1 + z ^ 2)) =
        (1 + c₁ ^ 2 * z ^ 2) / (1 + z ^ 2) := by field_simp [hz]
    have h2 : 1 / (1 + z ^ 2) + c₂ ^ 2 * (z ^ 2 / (1 + z ^ 2)) =
        (1 + c₂ ^ 2 * z ^ 2) / (1 + z ^ 2) := by field_simp [hz]
    rw [smul_eq_mul, h1, h2, div_pow, div_pow, div_mul_div_comm, ← pow_add, hdeg, inv_div,
      div_mul_div_cancel₀ (pow_ne_zero _ hz), hsub, mul_pow c₁ z 2, mul_div_assoc', hcz]
  rw [hclean, integral_const_mul,
    integral_comp_mul_left_Ioi
      (fun u ↦ u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + (c₂ / c₁) ^ 2 * u ^ 2) ^ n)) 0 hc₁,
    mul_zero, smul_eq_mul, leschIntegral_def]
  have hpow : c₁ ^ (-(2 * β : ℤ)) * c₁⁻¹ = c₁ ^ (-(2 * β + 1 : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hc₁.ne']
    congr 1
    omega
  calc 4 * (c₁ ^ (-(2 * β : ℤ)) *
        (c₁⁻¹ * ∫ u in Ioi (0 : ℝ),
          u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + (c₂ / c₁) ^ 2 * u ^ 2) ^ n)))
      = (c₁ ^ (-(2 * β : ℤ)) * c₁⁻¹) *
          (4 * ∫ u in Ioi (0 : ℝ),
            u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + (c₂ / c₁) ^ 2 * u ^ 2) ^ n)) := by ring
    _ = _ := by rw [hpow]

/-- Base value `leschIntegral 1 0 0 s = 2 * π`. -/
@[simp]
theorem leschIntegral_one_zero_zero (s : ℝ) : leschIntegral 1 0 0 s = 2 * π := by
  rw [leschIntegral_def]
  have heq :
      (fun u : ℝ ↦ u ^ (2 * 0) / ((1 + u ^ 2) ^ 1 * (1 + s ^ 2 * u ^ 2) ^ 0)) =
        fun u : ℝ ↦ (1 + u ^ 2)⁻¹ := by
    ext u
    simp
  rw [heq, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  ring

/-- Integration-by-parts recurrence for `leschIntegral (m + 1) 0 0 s`:
`leschIntegral (m + 1) 0 0 s = ((2 * m - 1) / (2 * m)) * leschIntegral m 0 0 s` for `1 ≤ m`. -/
theorem leschIntegral_succ_zero_zero (m : ℕ) (hm : 1 ≤ m) (s : ℝ) :
    leschIntegral (m + 1) 0 0 s = ((2 * m - 1 : ℝ) / (2 * m)) * leschIntegral m 0 0 s := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  rw [Nat.succ_eq_add_one]
  let g : ℝ → ℝ := fun u ↦ u / (1 + u ^ 2) ^ (k + 1)
  let f1 : ℝ → ℝ := fun u ↦ ((1 + u ^ 2) ^ (k + 1))⁻¹
  let f2 : ℝ → ℝ := fun u ↦ ((1 + u ^ 2) ^ (k + 2))⁻¹
  let c : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
  let g' : ℝ → ℝ := fun u ↦ (1 - c) * f1 u + c * f2 u
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (g' u) u := fun u _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 + u ^ 2) ^ k * (2 * u)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow (k + 1) (1 + u ^ 2)).comp u ((hasDerivAt_pow 2 u).const_add 1)
    refine ((hasDerivAt_id u).div hd (by positivity)).congr_deriv ?_
    dsimp only [id, g', f1, f2, c]
    have h1 : (1 + u ^ 2) ^ (k + 1) = (1 + u ^ 2) ^ k * (1 + u ^ 2) := pow_succ _ k
    have h2 : (1 + u ^ 2) ^ (k + 2) = (1 + u ^ 2) ^ (k + 1) * (1 + u ^ 2) := pow_succ _ (k + 1)
    have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
    rw [h2, h1]
    push_cast
    ring
  have hf1 : IntegrableOn f1 (Ioi 0) := by
    simpa [f1] using integrableOn_leschIntegrand (k + 1) 0 0 one_pos (by omega)
  have hf2 : IntegrableOn f2 (Ioi 0) := by
    simpa [f2] using integrableOn_leschIntegrand (k + 2) 0 0 one_pos (by omega)
  have hg' : IntegrableOn g' (Ioi 0) := (hf1.const_mul _).add (hf2.const_mul _)
  have hlim : Tendsto g atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact div_nonneg hu (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [g]
      have hpow : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ (k + 1) := by
        simpa using pow_le_pow_right₀ (by linarith [sq_nonneg u]) (Nat.le_add_left 1 k)
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hu]
      nlinarith
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg' hlim
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, show g' = _ from rfl, integral_add (hf1.const_mul _) (hf2.const_mul _),
    integral_const_mul, integral_const_mul] at hftc
  have hc_ne : c ≠ 0 := by dsimp [c]; positivity
  have hL1 : leschIntegral (k + 1) 0 0 s = 4 * ∫ u in Ioi (0 : ℝ), f1 u := by
    rw [leschIntegral_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [f1]
  have hL2 : leschIntegral (k + 2) 0 0 s = 4 * ∫ u in Ioi (0 : ℝ), f2 u := by
    rw [leschIntegral_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [f2]
  rw [hL1, show k + 1 + 1 = k + 2 from rfl, hL2]
  change 4 * ∫ u in Ioi (0 : ℝ), f2 u = ((c - 1) / c) * (4 * ∫ u in Ioi (0 : ℝ), f1 u)
  field_simp [hc_ne]
  linarith

/-- When `n = 0`, `leschIntegral m 0 β s` is independent of `s`. -/
theorem leschIntegral_zero_right_indep (m β : ℕ) (s₁ s₂ : ℝ) :
    leschIntegral m 0 β s₁ = leschIntegral m 0 β s₂ := by
  simp [leschIntegral_def]

/-- Symmetry under swapping `(m, n)` with inversion `s ↦ s⁻¹`:
`leschIntegral n m β s = s ^ (-(2 * β + 1 : ℤ)) * leschIntegral m n β s⁻¹` for `s > 0`. -/
theorem leschIntegral_swap (m n β : ℕ) {s : ℝ} (hs : 0 < s) :
    leschIntegral n m β s = s ^ (-(2 * β + 1 : ℤ)) * leschIntegral m n β s⁻¹ := by
  rw [leschIntegral_def, leschIntegral_def]
  have heq :
      (fun u : ℝ ↦ u ^ (2 * β) / ((1 + u ^ 2) ^ n * (1 + s ^ 2 * u ^ 2) ^ m)) =
        fun u : ℝ ↦
          s ^ (-(2 * β : ℤ)) *
            ((s * u) ^ (2 * β) / ((1 + (s * u) ^ 2) ^ m * (1 + (s⁻¹) ^ 2 * (s * u) ^ 2) ^ n)) := by
    ext u
    have hsne : s ≠ 0 := hs.ne'
    have hnum : s ^ (-(2 * β : ℤ)) * (s * u) ^ (2 * β) = u ^ (2 * β) := by
      rw [mul_pow, show -(2 * β : ℤ) = -((2 * β : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsne), one_mul]
    have hden : (s⁻¹) ^ 2 * (s * u) ^ 2 = u ^ 2 := by field_simp [hsne]
    rw [mul_div_assoc', hnum, hden, mul_comm ((1 + (s * u) ^ 2) ^ m) _]
    congr 2
    ring_nf
  rw [heq, integral_const_mul,
    integral_comp_mul_left_Ioi
      (fun v ↦ v ^ (2 * β) / ((1 + v ^ 2) ^ m * (1 + (s⁻¹) ^ 2 * v ^ 2) ^ n)) 0 hs,
    mul_zero, smul_eq_mul]
  have hpow : s ^ (-(2 * β : ℤ)) * s⁻¹ = s ^ (-(2 * β + 1 : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hs.ne']
    congr 1
    omega
  calc 4 * (s ^ (-(2 * β : ℤ)) *
        (s⁻¹ * ∫ v in Ioi (0 : ℝ),
          v ^ (2 * β) / ((1 + v ^ 2) ^ m * (1 + (s⁻¹) ^ 2 * v ^ 2) ^ n)))
      = (s ^ (-(2 * β : ℤ)) * s⁻¹) *
          (4 * ∫ v in Ioi (0 : ℝ),
            v ^ (2 * β) / ((1 + v ^ 2) ^ m * (1 + (s⁻¹) ^ 2 * v ^ 2) ^ n)) := by ring
    _ = _ := by rw [hpow]

/-- Left-zero specialization `leschIntegral 0 n β s = s ^ (-(2 * β + 1)) * leschIntegral n 0 β 1`
for `s > 0`. -/
theorem leschIntegral_zero_left (n β : ℕ) {s : ℝ} (hs : 0 < s) :
    leschIntegral 0 n β s = s ^ (-(2 * β + 1 : ℤ)) * leschIntegral n 0 β 1 := by
  rw [leschIntegral_swap n 0 β hs, leschIntegral_zero_right_indep n β s⁻¹ 1]

/-- Beta-shift recurrence:
`leschIntegral (m + 1) n (β + 1) s = leschIntegral m n β s - leschIntegral (m + 1) n β s`
for `s > 0` and `β < m + n`. -/
theorem leschIntegral_succ_beta (m n β : ℕ) {s : ℝ} (hs : 0 < s) (hβ : β < m + n) :
    leschIntegral (m + 1) n (β + 1) s =
      leschIntegral m n β s - leschIntegral (m + 1) n β s := by
  rw [leschIntegral_def, leschIntegral_def, leschIntegral_def]
  have h1 := integrableOn_leschIntegrand m n β hs hβ
  have h2 := integrableOn_leschIntegrand (m + 1) n β hs (by omega)
  have hsplit :
      (fun u : ℝ ↦ u ^ (2 * (β + 1)) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ n)) =
        fun u : ℝ ↦
          u ^ (2 * β) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ n) -
            u ^ (2 * β) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ n) := by
    ext u
    have hpos1 : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    have hpos2 : (1 + s ^ 2 * u ^ 2 : ℝ) ≠ 0 := by positivity
    rw [pow_succ _ m, show 2 * (β + 1) = 2 * β + 2 by ring, pow_add]
    field_simp
    ring
  rw [hsplit, integral_sub h1 h2]
  ring

/-- Two-factor partial-fraction identity at `β = 0`:
`(1 - s ^ 2) * leschIntegral (m + 1) (n + 1) 0 s =
  leschIntegral (m + 1) n 0 s - s ^ 2 * leschIntegral m (n + 1) 0 s` for `s > 0`. -/
theorem leschIntegral_partial_fraction (m n : ℕ) {s : ℝ} (hs : 0 < s) :
    (1 - s ^ 2) * leschIntegral (m + 1) (n + 1) 0 s =
      leschIntegral (m + 1) n 0 s - s ^ 2 * leschIntegral m (n + 1) 0 s := by
  rw [leschIntegral_def, leschIntegral_def, leschIntegral_def]
  have h1 := integrableOn_leschIntegrand (m + 1) n 0 hs (by omega)
  have h2 := (integrableOn_leschIntegrand m (n + 1) 0 hs (by omega)).const_mul (s ^ 2)
  have hsplit :
      (fun u : ℝ ↦
        (1 - s ^ 2) * (u ^ (2 * 0) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ (n + 1)))) =
        fun u : ℝ ↦
          u ^ (2 * 0) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ n) -
            s ^ 2 * (u ^ (2 * 0) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ (n + 1))) := by
    ext u
    have hpos1 : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    have hpos2 : (1 + s ^ 2 * u ^ 2 : ℝ) ≠ 0 := by positivity
    rw [pow_succ _ m, pow_succ _ n]
    field_simp
    ring
  calc (1 - s ^ 2) * (4 * ∫ u in Ioi (0 : ℝ),
        u ^ (2 * 0) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ (n + 1)))
      = 4 * ((1 - s ^ 2) * ∫ u in Ioi (0 : ℝ),
          u ^ (2 * 0) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ (n + 1))) := by ring
    _ = 4 * ∫ u in Ioi (0 : ℝ),
          (1 - s ^ 2) *
            (u ^ (2 * 0) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ (n + 1))) := by
          rw [← integral_const_mul]
    _ = 4 * ((∫ u in Ioi (0 : ℝ),
            u ^ (2 * 0) / ((1 + u ^ 2) ^ (m + 1) * (1 + s ^ 2 * u ^ 2) ^ n)) -
          (∫ u in Ioi (0 : ℝ),
            s ^ 2 * (u ^ (2 * 0) / ((1 + u ^ 2) ^ m * (1 + s ^ 2 * u ^ 2) ^ (n + 1))))) := by
          rw [hsplit, integral_sub h1 h2]
    _ = _ := by
          rw [integral_const_mul]
          ring

/-- Collapse at `s = 1`: `leschIntegral m n β 1 = leschIntegral (m + n) 0 β 1`. -/
theorem leschIntegral_at_one (m n β : ℕ) :
    leschIntegral m n β 1 = leschIntegral (m + n) 0 β 1 := by
  simp only [leschIntegral_def, one_pow, one_mul, pow_zero, mul_one, ← pow_add]

end LeschCore

/-! ### Closed-form rational evaluations for `m + n ≤ 5` -/

section ClosedForms

private lemma leschIntegral_succ_zero_succ_beta (m β : ℕ) (hβ : β < m) (s : ℝ) :
    leschIntegral (m + 1) 0 (β + 1) s =
      leschIntegral m 0 β s - leschIntegral (m + 1) 0 β s := by
  rw [leschIntegral_zero_right_indep (m + 1) (β + 1) s 1,
    leschIntegral_zero_right_indep m β s 1,
    leschIntegral_zero_right_indep (m + 1) β s 1]
  exact leschIntegral_succ_beta m 0 β zero_lt_one (by omega)

private lemma leschIntegral_pf_eq {m n : ℕ} {s target : ℝ} (hs : 0 < s)
    (h1 : s = 1 → leschIntegral (m + n + 2) 0 0 1 = target)
    (hne : s ≠ 1 → (1 - s ^ 2) * target =
      leschIntegral (m + 1) n 0 s - s ^ 2 * leschIntegral m (n + 1) 0 s) :
    leschIntegral (m + 1) (n + 1) 0 s = target := by
  by_cases hs1 : s = 1
  · rw [hs1, leschIntegral_at_one, show m + 1 + (n + 1) = m + n + 2 by omega, h1 hs1]
  · have hnz : 1 - s ^ 2 ≠ 0 := fun h ↦ hs1 (by nlinarith)
    exact mul_left_cancel₀ hnz ((leschIntegral_partial_fraction m n hs).trans (hne hs1).symm)

private lemma leschIntegral_swap_eval {m n β : ℕ} {s : ℝ} (hs : 0 < s)
    {rhs target : ℝ} (h : leschIntegral n m β s⁻¹ = rhs)
    (heq : (s ^ (2 * β + 1))⁻¹ * rhs = target) :
    leschIntegral m n β s = target := by
  rw [leschIntegral_swap n m β hs, h, ← heq,
    show -(2 * β + 1 : ℤ) = -((2 * β + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]

/-- Closed form `leschIntegral 2 0 0 s = π`. -/
@[simp]
theorem leschIntegral_two_zero_zero (s : ℝ) : leschIntegral 2 0 0 s = π := by
  rw [leschIntegral_succ_zero_zero 1 le_rfl s, leschIntegral_one_zero_zero]
  norm_num; ring

/-- Closed form `leschIntegral 2 0 1 s = π`. -/
@[simp]
theorem leschIntegral_two_zero_one (s : ℝ) : leschIntegral 2 0 1 s = π := by
  rw [leschIntegral_succ_zero_succ_beta 1 0 (by omega) s, leschIntegral_one_zero_zero,
    leschIntegral_two_zero_zero]
  ring

/-- Closed form `leschIntegral 3 0 0 s = 3 * π / 4`. -/
@[simp]
theorem leschIntegral_three_zero_zero (s : ℝ) : leschIntegral 3 0 0 s = 3 * π / 4 := by
  rw [leschIntegral_succ_zero_zero 2 (by omega) s, leschIntegral_two_zero_zero]
  norm_num; ring

/-- Closed form `leschIntegral 3 0 1 s = π / 4`. -/
@[simp]
theorem leschIntegral_three_zero_one (s : ℝ) : leschIntegral 3 0 1 s = π / 4 := by
  rw [leschIntegral_succ_zero_succ_beta 2 0 (by omega) s, leschIntegral_two_zero_zero,
    leschIntegral_three_zero_zero]
  ring

/-- Closed form `leschIntegral 3 0 2 s = 3 * π / 4`. -/
@[simp]
theorem leschIntegral_three_zero_two (s : ℝ) : leschIntegral 3 0 2 s = 3 * π / 4 := by
  rw [leschIntegral_succ_zero_succ_beta 2 1 (by omega) s, leschIntegral_two_zero_one,
    leschIntegral_three_zero_one]
  ring

/-- Closed form `leschIntegral 4 0 0 s = 5 * π / 8`. -/
@[simp]
theorem leschIntegral_four_zero_zero (s : ℝ) : leschIntegral 4 0 0 s = 5 * π / 8 := by
  rw [leschIntegral_succ_zero_zero 3 (by omega) s, leschIntegral_three_zero_zero]
  norm_num; ring

/-- Closed form `leschIntegral 4 0 1 s = π / 8`. -/
@[simp]
theorem leschIntegral_four_zero_one (s : ℝ) : leschIntegral 4 0 1 s = π / 8 := by
  rw [leschIntegral_succ_zero_succ_beta 3 0 (by omega) s, leschIntegral_three_zero_zero,
    leschIntegral_four_zero_zero]
  ring

/-- Closed form `leschIntegral 4 0 2 s = π / 8`. -/
@[simp]
theorem leschIntegral_four_zero_two (s : ℝ) : leschIntegral 4 0 2 s = π / 8 := by
  rw [leschIntegral_succ_zero_succ_beta 3 1 (by omega) s, leschIntegral_three_zero_one,
    leschIntegral_four_zero_one]
  ring

/-- Closed form `leschIntegral 4 0 3 s = 5 * π / 8`. -/
@[simp]
theorem leschIntegral_four_zero_three (s : ℝ) : leschIntegral 4 0 3 s = 5 * π / 8 := by
  rw [leschIntegral_succ_zero_succ_beta 3 2 (by omega) s, leschIntegral_three_zero_two,
    leschIntegral_four_zero_two]
  ring

/-- Closed form `leschIntegral 5 0 0 s = 35 * π / 64`. -/
@[simp]
theorem leschIntegral_five_zero_zero (s : ℝ) : leschIntegral 5 0 0 s = 35 * π / 64 := by
  rw [leschIntegral_succ_zero_zero 4 (by omega) s, leschIntegral_four_zero_zero]
  norm_num; ring

/-- Closed form `leschIntegral 5 0 1 s = 5 * π / 64`. -/
@[simp]
theorem leschIntegral_five_zero_one (s : ℝ) : leschIntegral 5 0 1 s = 5 * π / 64 := by
  rw [leschIntegral_succ_zero_succ_beta 4 0 (by omega) s, leschIntegral_four_zero_zero,
    leschIntegral_five_zero_zero]
  ring

/-- Closed form `leschIntegral 5 0 2 s = 3 * π / 64`. -/
@[simp]
theorem leschIntegral_five_zero_two (s : ℝ) : leschIntegral 5 0 2 s = 3 * π / 64 := by
  rw [leschIntegral_succ_zero_succ_beta 4 1 (by omega) s, leschIntegral_four_zero_one,
    leschIntegral_five_zero_one]
  ring

/-- Closed form `leschIntegral 5 0 3 s = 5 * π / 64`. -/
@[simp]
theorem leschIntegral_five_zero_three (s : ℝ) : leschIntegral 5 0 3 s = 5 * π / 64 := by
  rw [leschIntegral_succ_zero_succ_beta 4 2 (by omega) s, leschIntegral_four_zero_two,
    leschIntegral_five_zero_two]
  ring

/-- Closed form `leschIntegral 5 0 4 s = 35 * π / 64`. -/
@[simp]
theorem leschIntegral_five_zero_four (s : ℝ) : leschIntegral 5 0 4 s = 35 * π / 64 := by
  rw [leschIntegral_succ_zero_succ_beta 4 3 (by omega) s, leschIntegral_four_zero_three,
    leschIntegral_five_zero_three]
  ring

/-- Closed form `leschIntegral 1 1 0 s = 2 * π / (s + 1)` for `s > 0`. -/
theorem leschIntegral_one_one_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 1 0 s = 2 * π / (s + 1) := by
  refine leschIntegral_pf_eq (m := 0) (n := 0) hs (fun h ↦ ?_) (fun _ ↦ ?_)
  · rw [h, leschIntegral_two_zero_zero]; norm_num
  · rw [leschIntegral_one_zero_zero, leschIntegral_zero_left 1 0 hs,
      leschIntegral_one_zero_zero, show -(2 * (0 : ℕ) + 1 : ℤ) = -1 by norm_num, zpow_neg_one]
    field_simp; ring

/-- Closed form `leschIntegral 1 1 1 s = 2 * π / (s * (s + 1))` for `s > 0`. -/
theorem leschIntegral_one_one_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 1 1 s = 2 * π / (s * (s + 1)) := by
  rw [leschIntegral_succ_beta 0 1 0 hs (by omega), leschIntegral_zero_left 1 0 hs,
    leschIntegral_one_zero_zero, leschIntegral_one_one_zero hs,
    show -(2 * (0 : ℕ) + 1 : ℤ) = -1 by norm_num, zpow_neg_one]
  field_simp; ring

/-- Closed form `leschIntegral 2 1 0 s = π * (2 * s + 1) / (s + 1) ^ 2` for `s > 0`. -/
theorem leschIntegral_two_one_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 1 0 s = π * (2 * s + 1) / (s + 1) ^ 2 := by
  refine leschIntegral_pf_eq (m := 1) (n := 0) hs (fun h ↦ ?_) (fun _ ↦ ?_)
  · rw [h, leschIntegral_three_zero_zero]; norm_num; ring
  · rw [leschIntegral_two_zero_zero, leschIntegral_one_one_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 2 1 1 s = π / (s + 1) ^ 2` for `s > 0`. -/
theorem leschIntegral_two_one_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 1 1 s = π / (s + 1) ^ 2 := by
  rw [leschIntegral_succ_beta 1 1 0 hs (by omega), leschIntegral_one_one_zero hs,
    leschIntegral_two_one_zero hs]
  field_simp; ring

/-- Closed form `leschIntegral 2 1 2 s = π * (s + 2) / (s * (s + 1) ^ 2)` for `s > 0`. -/
theorem leschIntegral_two_one_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 1 2 s = π * (s + 2) / (s * (s + 1) ^ 2) := by
  rw [leschIntegral_succ_beta 1 1 1 hs (by omega), leschIntegral_one_one_one hs,
    leschIntegral_two_one_one hs]
  field_simp; ring

/-- Closed form `leschIntegral 1 2 0 s = π * (s + 2) / (s + 1) ^ 2` for `s > 0`. -/
theorem leschIntegral_one_two_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 2 0 s = π * (s + 2) / (s + 1) ^ 2 :=
  leschIntegral_swap_eval hs (leschIntegral_two_one_zero (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 2 1 s = π / (s * (s + 1) ^ 2)` for `s > 0`. -/
theorem leschIntegral_one_two_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 2 1 s = π / (s * (s + 1) ^ 2) :=
  leschIntegral_swap_eval hs (leschIntegral_two_one_one (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 2 2 s = π * (2 * s + 1) / (s ^ 3 * (s + 1) ^ 2)` for `s > 0`. -/
theorem leschIntegral_one_two_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 2 2 s = π * (2 * s + 1) / (s ^ 3 * (s + 1) ^ 2) :=
  leschIntegral_swap_eval hs (leschIntegral_two_one_two (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 3 1 0 s` for `s > 0`. -/
theorem leschIntegral_three_one_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 1 0 s = π * (8 * s ^ 2 + 9 * s + 3) / (4 * (s + 1) ^ 3) := by
  refine leschIntegral_pf_eq (m := 2) (n := 0) hs (fun h ↦ ?_) (fun _ ↦ ?_)
  · rw [h, leschIntegral_four_zero_zero]; norm_num; ring
  · rw [leschIntegral_three_zero_zero, leschIntegral_two_one_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 3 1 1 s = π * (3 * s + 1) / (4 * (s + 1) ^ 3)` for `s > 0`. -/
theorem leschIntegral_three_one_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 1 1 s = π * (3 * s + 1) / (4 * (s + 1) ^ 3) := by
  rw [leschIntegral_succ_beta 2 1 0 hs (by omega), leschIntegral_two_one_zero hs,
    leschIntegral_three_one_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 3 1 2 s = π * (s + 3) / (4 * (s + 1) ^ 3)` for `s > 0`. -/
theorem leschIntegral_three_one_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 1 2 s = π * (s + 3) / (4 * (s + 1) ^ 3) := by
  rw [leschIntegral_succ_beta 2 1 1 hs (by omega), leschIntegral_two_one_one hs,
    leschIntegral_three_one_one hs]; field_simp; ring

/-- Closed form `leschIntegral 3 1 3 s` for `s > 0`. -/
theorem leschIntegral_three_one_three {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 1 3 s = π * (3 * s ^ 2 + 9 * s + 8) / (4 * s * (s + 1) ^ 3) := by
  rw [leschIntegral_succ_beta 2 1 2 hs (by omega), leschIntegral_two_one_two hs,
    leschIntegral_three_one_two hs]; field_simp; ring

/-- Closed form `leschIntegral 2 2 0 s = π * (s ^ 2 + 3 * s + 1) / (s + 1) ^ 3` for `s > 0`. -/
theorem leschIntegral_two_two_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 2 0 s = π * (s ^ 2 + 3 * s + 1) / (s + 1) ^ 3 := by
  refine leschIntegral_pf_eq (m := 1) (n := 1) hs (fun h ↦ ?_) (fun _ ↦ ?_)
  · rw [h, leschIntegral_four_zero_zero]; norm_num; ring
  · rw [leschIntegral_two_one_zero hs, leschIntegral_one_two_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 2 2 1 s = π / (s + 1) ^ 3` for `s > 0`. -/
theorem leschIntegral_two_two_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 2 1 s = π / (s + 1) ^ 3 := by
  rw [leschIntegral_succ_beta 1 2 0 hs (by omega), leschIntegral_one_two_zero hs,
    leschIntegral_two_two_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 2 2 2 s = π / (s * (s + 1) ^ 3)` for `s > 0`. -/
theorem leschIntegral_two_two_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 2 2 s = π / (s * (s + 1) ^ 3) := by
  rw [leschIntegral_succ_beta 1 2 1 hs (by omega), leschIntegral_one_two_one hs,
    leschIntegral_two_two_one hs]; field_simp; ring

/-- Closed form `leschIntegral 2 2 3 s` for `s > 0`. -/
theorem leschIntegral_two_two_three {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 2 3 s = π * (s ^ 2 + 3 * s + 1) / (s ^ 3 * (s + 1) ^ 3) := by
  rw [leschIntegral_succ_beta 1 2 2 hs (by omega), leschIntegral_one_two_two hs,
    leschIntegral_two_two_two hs]; field_simp; ring

/-- Closed form `leschIntegral 1 3 0 s` for `s > 0`. -/
theorem leschIntegral_one_three_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 3 0 s = π * (3 * s ^ 2 + 9 * s + 8) / (4 * (s + 1) ^ 3) :=
  leschIntegral_swap_eval hs (leschIntegral_three_one_zero (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 3 1 s = π * (s + 3) / (4 * s * (s + 1) ^ 3)` for `s > 0`. -/
theorem leschIntegral_one_three_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 3 1 s = π * (s + 3) / (4 * s * (s + 1) ^ 3) :=
  leschIntegral_swap_eval hs (leschIntegral_three_one_one (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 3 2 s` for `s > 0`. -/
theorem leschIntegral_one_three_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 3 2 s = π * (3 * s + 1) / (4 * s ^ 3 * (s + 1) ^ 3) :=
  leschIntegral_swap_eval hs (leschIntegral_three_one_two (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 3 3 s` for `s > 0`. -/
theorem leschIntegral_one_three_three {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 3 3 s = π * (8 * s ^ 2 + 9 * s + 3) / (4 * s ^ 5 * (s + 1) ^ 3) :=
  leschIntegral_swap_eval hs (leschIntegral_three_one_three (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 4 1 0 s` for `s > 0`. -/
theorem leschIntegral_four_one_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 4 1 0 s = π * (16 * s ^ 3 + 29 * s ^ 2 + 20 * s + 5) / (8 * (s + 1) ^ 4) := by
  refine leschIntegral_pf_eq (m := 3) (n := 0) hs (fun h ↦ ?_) (fun _ ↦ ?_)
  · rw [h, leschIntegral_five_zero_zero]; norm_num; ring
  · rw [leschIntegral_four_zero_zero, leschIntegral_three_one_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 4 1 1 s` for `s > 0`. -/
theorem leschIntegral_four_one_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 4 1 1 s = π * (5 * s ^ 2 + 4 * s + 1) / (8 * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 3 1 0 hs (by omega), leschIntegral_three_one_zero hs,
    leschIntegral_four_one_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 4 1 2 s` for `s > 0`. -/
theorem leschIntegral_four_one_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 4 1 2 s = π * (s ^ 2 + 4 * s + 1) / (8 * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 3 1 1 hs (by omega), leschIntegral_three_one_one hs,
    leschIntegral_four_one_one hs]; field_simp; ring

/-- Closed form `leschIntegral 4 1 3 s` for `s > 0`. -/
theorem leschIntegral_four_one_three {s : ℝ} (hs : 0 < s) :
    leschIntegral 4 1 3 s = π * (s ^ 2 + 4 * s + 5) / (8 * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 3 1 2 hs (by omega), leschIntegral_three_one_two hs,
    leschIntegral_four_one_two hs]; field_simp; ring

/-- Closed form `leschIntegral 4 1 4 s` for `s > 0`. -/
theorem leschIntegral_four_one_four {s : ℝ} (hs : 0 < s) :
    leschIntegral 4 1 4 s =
      π * (5 * s ^ 3 + 20 * s ^ 2 + 29 * s + 16) / (8 * s * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 3 1 3 hs (by omega), leschIntegral_three_one_three hs,
    leschIntegral_four_one_three hs]; field_simp; ring

/-- Closed form `leschIntegral 3 2 0 s` for `s > 0`. -/
theorem leschIntegral_three_two_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 2 0 s =
      π * (4 * s ^ 3 + 16 * s ^ 2 + 12 * s + 3) / (4 * (s + 1) ^ 4) := by
  refine leschIntegral_pf_eq (m := 2) (n := 1) hs (fun h ↦ ?_) (fun _ ↦ ?_)
  · rw [h, leschIntegral_five_zero_zero]; norm_num; ring
  · rw [leschIntegral_three_one_zero hs, leschIntegral_two_two_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 3 2 1 s = π * (4 * s + 1) / (4 * (s + 1) ^ 4)` for `s > 0`. -/
theorem leschIntegral_three_two_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 2 1 s = π * (4 * s + 1) / (4 * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 2 2 0 hs (by omega), leschIntegral_two_two_zero hs,
    leschIntegral_three_two_zero hs]; field_simp; ring

/-- Closed form `leschIntegral 3 2 2 s = 3 * π / (4 * (s + 1) ^ 4)` for `s > 0`. -/
theorem leschIntegral_three_two_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 2 2 s = 3 * π / (4 * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 2 2 1 hs (by omega), leschIntegral_two_two_one hs,
    leschIntegral_three_two_one hs]; field_simp; ring

/-- Closed form `leschIntegral 3 2 3 s = π * (s + 4) / (4 * s * (s + 1) ^ 4)` for `s > 0`. -/
theorem leschIntegral_three_two_three {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 2 3 s = π * (s + 4) / (4 * s * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 2 2 2 hs (by omega), leschIntegral_two_two_two hs,
    leschIntegral_three_two_two hs]; field_simp; ring

/-- Closed form `leschIntegral 3 2 4 s` for `s > 0`. -/
theorem leschIntegral_three_two_four {s : ℝ} (hs : 0 < s) :
    leschIntegral 3 2 4 s =
      π * (3 * s ^ 3 + 12 * s ^ 2 + 16 * s + 4) / (4 * s ^ 3 * (s + 1) ^ 4) := by
  rw [leschIntegral_succ_beta 2 2 3 hs (by omega), leschIntegral_two_two_three hs,
    leschIntegral_three_two_three hs]; field_simp; ring

/-- Closed form `leschIntegral 2 3 0 s` for `s > 0`. -/
theorem leschIntegral_two_three_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 3 0 s =
      π * (3 * s ^ 3 + 12 * s ^ 2 + 16 * s + 4) / (4 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_three_two_zero (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 2 3 1 s = π * (s + 4) / (4 * (s + 1) ^ 4)` for `s > 0`. -/
theorem leschIntegral_two_three_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 3 1 s = π * (s + 4) / (4 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_three_two_one (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 2 3 2 s = 3 * π / (4 * s * (s + 1) ^ 4)` for `s > 0`. -/
theorem leschIntegral_two_three_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 3 2 s = 3 * π / (4 * s * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_three_two_two (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 2 3 3 s` for `s > 0`. -/
theorem leschIntegral_two_three_three {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 3 3 s = π * (4 * s + 1) / (4 * s ^ 3 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_three_two_three (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 2 3 4 s` for `s > 0`. -/
theorem leschIntegral_two_three_four {s : ℝ} (hs : 0 < s) :
    leschIntegral 2 3 4 s =
      π * (4 * s ^ 3 + 16 * s ^ 2 + 12 * s + 3) / (4 * s ^ 5 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_three_two_four (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 4 0 s` for `s > 0`. -/
theorem leschIntegral_one_four_zero {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 4 0 s =
      π * (5 * s ^ 3 + 20 * s ^ 2 + 29 * s + 16) / (8 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_four_one_zero (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 4 1 s` for `s > 0`. -/
theorem leschIntegral_one_four_one {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 4 1 s = π * (s ^ 2 + 4 * s + 5) / (8 * s * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_four_one_one (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 4 2 s` for `s > 0`. -/
theorem leschIntegral_one_four_two {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 4 2 s = π * (s ^ 2 + 4 * s + 1) / (8 * s ^ 3 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_four_one_two (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 4 3 s` for `s > 0`. -/
theorem leschIntegral_one_four_three {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 4 3 s = π * (5 * s ^ 2 + 4 * s + 1) / (8 * s ^ 5 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_four_one_three (inv_pos.mpr hs)) (by field_simp; ring)

/-- Closed form `leschIntegral 1 4 4 s` for `s > 0`. -/
theorem leschIntegral_one_four_four {s : ℝ} (hs : 0 < s) :
    leschIntegral 1 4 4 s =
      π * (16 * s ^ 3 + 29 * s ^ 2 + 20 * s + 5) / (8 * s ^ 7 * (s + 1) ^ 4) :=
  leschIntegral_swap_eval hs (leschIntegral_four_one_four (inv_pos.mpr hs)) (by field_simp; ring)

end ClosedForms

end NoncommutativeGeometry
