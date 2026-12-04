module

public import PaperLib.Analysis.EllipticGamma.HyperbolicGamma
public import PaperLib.Analysis.SpecialFunctions.LensHyperbolicGamma
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Measurability, Continuity, and Decay Bounds for the Lens Hyperbolic Gamma Function

This module establishes the discrete holonomy multiplicity weight
`PaperLib.Complex.lensHolonomyWeight` on `S_b^3 / ℤ_r`, Borel measurability of
`PaperLib.EllipticGamma.hyperbolicGammaSymm` and `PaperLib.Complex.lensHyperbolicGamma`,
continuity along real-parameter curves avoiding poles (including across removable `0 / 0` points),
global real-shift Bernoulli bounds, and Bochner integrability of the `SU(2)` (`N_f = 4`) and `U(1)`
lens hyperbolic hypergeometric contour integrals. All results hold under standard Lean axioms.

## Main declarations

* `PaperLib.Complex.lensHolonomyWeight`: discrete holonomy multiplicity weight `1 / 2` at boundary
  holonomies `±⌊r / 2⌋` for even `r`, and `1` otherwise.
* `PaperLib.Complex.measurable_hyperbolicGamma`,
  `PaperLib.Complex.measurable_lensHyperbolicGamma`: Borel measurability for non-collinear
  quasi-periods `(ω₁ / ω₂).im ≠ 0`.
* `PaperLib.Complex.continuous_hyperbolicGamma_of_no_poles`,
  `PaperLib.Complex.continuous_lensHyperbolicGamma_of_notMem_lattice`,
  `PaperLib.Complex.continuous_lensHyperbolicGamma_real_shift`,
  `PaperLib.Complex.continuous_lensHyperbolicGamma_of_pos_im`: continuity across removable `0 / 0`
  singularities along pole-avoiding real curves and shifted real lines.
* `PaperLib.Complex.norm_lensHyperbolicGamma_real_shift_le_of_nonneg`,
  `PaperLib.Complex.norm_lensHyperbolicGamma_real_shift_le_of_notMem_lattice`,
  `PaperLib.Complex.norm_lensHyperbolicGamma_real_shift_ae_le`,
  `PaperLib.Complex.norm_lensHyperbolicGammaPM_inv_ae_le`: global exponential-Bernoulli bounds
  along real contours.
* `PaperLib.Complex.integrable_su2LensContour`, `PaperLib.Complex.integrable_u1LensContour`:
  Bochner integrability on `ℝ` for the `SU(2)` (`N_f = 4`) and `U(1)` lens contour integrals.
-/

public section

namespace PaperLib.Complex

open _root_.Complex PaperLib.EllipticGamma Filter MeasureTheory Topology

/-! ### Discrete holonomy multiplicity weight -/

/-- Discrete holonomy multiplicity weight on `S_b^3 / ℤ_r`: `1 / 2` when `r` is even and
`y = ±(r / 2)`, and `1` otherwise. -/
noncomputable def lensHolonomyWeight (r : ℕ) (y : ℤ) : ℂ :=
  if Even r ∧ (y = ((r / 2 : ℕ) : ℤ) ∨ y = -((r / 2 : ℕ) : ℤ)) then 1 / 2 else 1

/-- Definitional unfolding of `PaperLib.Complex.lensHolonomyWeight`. -/
theorem lensHolonomyWeight_def (r : ℕ) (y : ℤ) :
    lensHolonomyWeight r y =
      if Even r ∧ (y = ((r / 2 : ℕ) : ℤ) ∨ y = -((r / 2 : ℕ) : ℤ)) then 1 / 2 else 1 := by
  unfold lensHolonomyWeight; rfl

/-- Applied unfolding of `PaperLib.Complex.lensHolonomyWeight`. -/
theorem lensHolonomyWeight_apply (r : ℕ) (y : ℤ) :
    lensHolonomyWeight r y =
      if Even r ∧ (y = ((r / 2 : ℕ) : ℤ) ∨ y = -((r / 2 : ℕ) : ℤ)) then 1 / 2 else 1 :=
  lensHolonomyWeight_def r y

/-- Symmetry of `PaperLib.Complex.lensHolonomyWeight` under negation `y ↦ -y`. -/
theorem lensHolonomyWeight_neg (r : ℕ) (y : ℤ) :
    lensHolonomyWeight r (-y) = lensHolonomyWeight r y := by
  simp only [lensHolonomyWeight_apply]
  have hiff : (-y = ((r / 2 : ℕ) : ℤ) ∨ -y = -((r / 2 : ℕ) : ℤ)) ↔
      (y = ((r / 2 : ℕ) : ℤ) ∨ y = -((r / 2 : ℕ) : ℤ)) := by omega
  simp only [hiff]

/-- For odd `r`, `PaperLib.Complex.lensHolonomyWeight r y = 1` for every `y : ℤ`. -/
theorem lensHolonomyWeight_of_odd {r : ℕ} (hr : Odd r) (y : ℤ) :
    lensHolonomyWeight r y = 1 := by
  simp only [lensHolonomyWeight_apply, Nat.not_even_iff_odd.mpr hr, false_and, ↓reduceIte]

/-- For `r = 1`, `PaperLib.Complex.lensHolonomyWeight 1 y = 1` for every `y : ℤ`. -/
theorem lensHolonomyWeight_one (y : ℤ) : lensHolonomyWeight 1 y = 1 :=
  lensHolonomyWeight_of_odd odd_one y

/-- Symmetry of weighted sums over `PaperLib.Complex.lensHolonomyRange r` under `y ↦ -y`. -/
theorem lensHolonomyWeight_sum_neg {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (r : ℕ) (f : ℤ → M) :
    ∑ y ∈ lensHolonomyRange r, lensHolonomyWeight r y • f (-y) =
      ∑ y ∈ lensHolonomyRange r, lensHolonomyWeight r y • f y := by
  refine Finset.sum_bij (fun y _ ↦ -y)
    (fun y hy ↦ (neg_mem_lensHolonomyRange_iff r y).mpr hy)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun y hy ↦ ⟨-y, (neg_mem_lensHolonomyRange_iff r y).mpr hy, neg_neg y⟩)
    (fun y _ ↦ by rw [lensHolonomyWeight_neg r y])

/-- Scalar multiplication symmetry of weighted sums over `PaperLib.Complex.lensHolonomyRange r`
under `y ↦ -y`. -/
theorem lensHolonomyWeight_sum_mul_neg (r : ℕ) (f : ℤ → ℂ) :
    ∑ y ∈ lensHolonomyRange r, lensHolonomyWeight r y * f (-y) =
      ∑ y ∈ lensHolonomyRange r, lensHolonomyWeight r y * f y := by
  simpa [smul_eq_mul] using lensHolonomyWeight_sum_neg r f

/-! ### Private helpers for measurability and removable-singularity continuity -/

private noncomputable def hgNum (z ω₁ ω₂ : ℂ) : ℂ :=
  TauCeti.qPochhammerInf
    (exp (2 * Real.pi * I * z / ω₁) * exp (-2 * Real.pi * I * ω₂ / ω₁))
    (exp (-2 * Real.pi * I * ω₂ / ω₁))

private noncomputable def hgDen (z ω₁ ω₂ : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (exp (2 * Real.pi * I * z / ω₂)) (exp (2 * Real.pi * I * ω₁ / ω₂))

private noncomputable def hgQuot (z ω₁ ω₂ : ℂ) : ℂ :=
  exp (-(Real.pi * I / 2) * bernoulliTwoTwo z ω₁ ω₂) * (hgNum z ω₁ ω₂ / hgDen z ω₁ ω₂)

private lemma hg_ne_zero_of_div_im_ne_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) :
    ω₁ ≠ 0 ∧ ω₂ ≠ 0 :=
  ⟨fun h1 ↦ h (by simp [h1]), fun h2 ↦ h (by simp [h2])⟩

private lemma hg_add_ne_zero_of_div_im_ne_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) :
    ω₁ + ω₂ ≠ 0 := by
  intro hadd; have h2 := (hg_ne_zero_of_div_im_ne_zero h).2
  apply h; rw [eq_neg_of_add_eq_zero_left hadd, neg_div, div_self h2]; simp

private lemma hg_div_swap_im_pos {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im < 0) : 0 < (ω₂ / ω₁).im := by
  rw [← inv_div, inv_im]
  exact div_pos (neg_pos.mpr h) (normSq_pos.mpr fun h0 ↦ by simp [h0] at h)

private lemma hg_div_swap_im_ne_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) :
    (ω₂ / ω₁).im ≠ 0 := by
  have hne : ω₁ / ω₂ ≠ 0 := fun h0 ↦ h (by simp [h0])
  rw [show ω₂ / ω₁ = (ω₁ / ω₂)⁻¹ by rw [inv_div], Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr h) (Complex.normSq_pos.mpr hne).ne'

private lemma hg_first_param_im_ne_zero {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω : (ω₁ / ω₂).im ≠ 0) :
    ((-I * ω₁ * (r : ℂ)) / (-I * (ω₁ + ω₂))).im ≠ 0 := by
  have hadd := hg_add_ne_zero_of_div_im_ne_zero hω
  have h2 := (hg_ne_zero_of_div_im_ne_zero hω).2
  have hτ1 : ω₁ / ω₂ + 1 ≠ 0 := fun h0 ↦ hadd <| by
    have := mul_eq_zero_of_left h0 ω₂; rwa [add_mul, div_mul_cancel₀ _ h2, one_mul] at this
  have hrew : (-I * ω₁ * (r : ℂ)) / (-I * (ω₁ + ω₂)) = (r : ℂ) * (1 - (ω₁ / ω₂ + 1)⁻¹) := by
    field_simp [I_ne_zero, hadd, h2, hτ1]; ring
  rw [hrew, show (r : ℂ) = ((r : ℝ) : ℂ) by simp, Complex.im_ofReal_mul, Complex.sub_im,
    Complex.one_im, zero_sub, Complex.inv_im, Complex.add_im, Complex.one_im, add_zero,
    neg_div, neg_neg]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hr) (div_ne_zero hω (Complex.normSq_pos.mpr hτ1).ne')

private lemma hg_second_param_im_ne_zero {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω : (ω₁ / ω₂).im ≠ 0) :
    ((-I * ω₂ * (r : ℂ)) / (-I * (ω₁ + ω₂))).im ≠ 0 := by
  simpa [add_comm ω₁ ω₂] using hg_first_param_im_ne_zero hr (hg_div_swap_im_ne_zero hω)

private lemma continuous_hgNum {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    Continuous (fun z : ℂ ↦ hgNum z ω₁ ω₂) := by
  refine (TauCeti.continuous_qPochhammerInf_left (norm_exp_neg_two_pi_I_div_lt_one h)).comp ?_
  exact (Complex.continuous_exp.comp ((continuous_const.mul continuous_id).div_const ω₁)).mul
    continuous_const

private lemma continuous_hgDen {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    Continuous (fun z : ℂ ↦ hgDen z ω₁ ω₂) :=
  (TauCeti.continuous_qPochhammerInf_left (norm_exp_two_pi_I_div_lt_one h)).comp
    (Complex.continuous_exp.comp ((continuous_const.mul continuous_id).div_const ω₂))

private lemma continuous_bernoulliTwoTwo (ω₁ ω₂ : ℂ) :
    Continuous (fun z : ℂ ↦ bernoulliTwoTwo z ω₁ ω₂) := by
  have hfun : (fun z : ℂ ↦ bernoulliTwoTwo z ω₁ ω₂) = fun z : ℂ ↦
      (z ^ 2 - z * (ω₁ + ω₂)) / (ω₁ * ω₂) + ((ω₁ + ω₂) ^ 2 + ω₁ * ω₂) / (6 * (ω₁ * ω₂)) := by
    ext z; exact bernoulliTwoTwo_def z ω₁ ω₂
  rw [hfun]
  exact (((continuous_pow 2).sub (continuous_id.mul continuous_const)).div_const _).add
    continuous_const

private lemma continuousAt_hgQuot {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) {z : ℝ → ℂ}
    (hz : Continuous z) {s₀ : ℝ} (hden : hgDen (z s₀) ω₁ ω₂ ≠ 0) :
    ContinuousAt (fun s : ℝ ↦ hgQuot (z s) ω₁ ω₂) s₀ := by
  have hquot : (fun s : ℝ ↦ hgQuot (z s) ω₁ ω₂) = fun s : ℝ ↦
      exp (-(Real.pi * I / 2) * bernoulliTwoTwo (z s) ω₁ ω₂) *
        (hgNum (z s) ω₁ ω₂ / hgDen (z s) ω₁ ω₂) := rfl
  rw [hquot]
  exact ((Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_bernoulliTwoTwo ω₁ ω₂).comp hz))).continuousAt).mul
    ((((continuous_hgNum h).comp hz).continuousAt).div
      (((continuous_hgDen h).comp hz).continuousAt) hden)

private lemma hyperbolicGammaUpper_eq_hgQuot_ite (z ω₁ ω₂ : ℂ) :
    hyperbolicGammaUpper z ω₁ ω₂ =
      if hgNum z ω₁ ω₂ = 0 ∧ hgDen z ω₁ ω₂ = 0 then (hgQuot (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹
      else hgQuot z ω₁ ω₂ :=
  hyperbolicGammaUpper_def z ω₁ ω₂

private lemma measurable_hyperbolicGammaUpper {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    Measurable (fun z : ℂ ↦ hyperbolicGammaUpper z ω₁ ω₂) := by
  have heq : (fun z : ℂ ↦ hyperbolicGammaUpper z ω₁ ω₂) = fun z : ℂ ↦
      if hgNum z ω₁ ω₂ = 0 ∧ hgDen z ω₁ ω₂ = 0 then (hgQuot (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹
      else hgQuot z ω₁ ω₂ := funext fun z ↦ hyperbolicGammaUpper_eq_hgQuot_ite z ω₁ ω₂
  rw [heq]
  have hs : MeasurableSet {z : ℂ | hgNum z ω₁ ω₂ = 0 ∧ hgDen z ω₁ ω₂ = 0} :=
    ((isClosed_eq (continuous_hgNum h) continuous_const).inter
      (isClosed_eq (continuous_hgDen h) continuous_const)).measurableSet
  have hm_quot : Measurable (fun z : ℂ ↦ hgQuot z ω₁ ω₂) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_bernoulliTwoTwo ω₁ ω₂))).measurable.mul
      ((continuous_hgNum h).measurable.div (continuous_hgDen h).measurable)
  have hm_refl : Measurable (fun z : ℂ ↦ (hgQuot (ω₁ + ω₂ - z) ω₁ ω₂)⁻¹) :=
    (hm_quot.comp (continuous_const.sub continuous_id).measurable).inv
  exact Measurable.ite hs hm_refl hm_quot

/-- Borel measurability of `PaperLib.EllipticGamma.hyperbolicGammaSymm · ω₁ ω₂` whenever
`(ω₁ / ω₂).im ≠ 0`. -/
@[fun_prop]
theorem measurable_hyperbolicGamma {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) :
    Measurable (fun z : ℂ ↦ hyperbolicGammaSymm z ω₁ ω₂) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simpa only [hyperbolicGammaSymm_eq_of_im_neg hlt] using
      measurable_hyperbolicGammaUpper (hg_div_swap_im_pos hlt)
  · simpa only [hyperbolicGammaSymm_eq_of_im_nonneg hgt.le] using
      measurable_hyperbolicGammaUpper hgt

private lemma hyperbolicGammaSymm_zero_left (z d : ℂ) : hyperbolicGammaSymm z 0 d = 0 := by
  have h0 : ¬ (((0 : ℂ) / d).im < 0) := by simp
  rw [hyperbolicGammaSymm_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt h0,
    hyperbolicGammaUpper_eq_hgQuot_ite]
  have hnum0 : ∀ w : ℂ, hgNum w 0 d = 0 := fun w ↦ by
    simp [hgNum, TauCeti.qPochhammerInf_one_left]
  simp [hgQuot, hnum0]

/-- Borel measurability of `PaperLib.Complex.lensHyperbolicGamma r · y ω₁ ω₂` whenever
`(ω₁ / ω₂).im ≠ 0`. -/
@[fun_prop]
theorem measurable_lensHyperbolicGamma (r : ℕ) (y : ℤ) {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0) :
    Measurable (fun z : ℂ ↦ lensHyperbolicGamma r z y ω₁ ω₂) := by
  by_cases hr : r = 0
  · subst hr
    have hzero : (fun z : ℂ ↦ lensHyperbolicGamma 0 z y ω₁ ω₂) = 0 := by
      ext z
      simp [lensHyperbolicGamma_def, hyperbolicGammaSymm_zero_left]
    rw [hzero]
    exact measurable_const
  · have hfun : (fun z : ℂ ↦ lensHyperbolicGamma r z y ω₁ ω₂) = fun z : ℂ ↦
        hyperbolicGammaSymm (-I * z - I * ω₁ * (y : ℂ)) (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂)) *
          hyperbolicGammaSymm (-I * z - I * ω₂ * ((r : ℂ) - (y : ℂ)))
            (-I * ω₂ * (r : ℂ)) (-I * (ω₁ + ω₂)) := by
      ext z; exact lensHyperbolicGamma_def r z y ω₁ ω₂
    rw [hfun]
    have hc₁ : Continuous (fun z : ℂ ↦ -I * z - I * ω₁ * (y : ℂ)) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hc₂ : Continuous (fun z : ℂ ↦ -I * z - I * ω₂ * ((r : ℂ) - (y : ℂ))) :=
      (continuous_const.mul continuous_id).sub continuous_const
    exact ((measurable_hyperbolicGamma (hg_first_param_im_ne_zero hr hω)).comp hc₁.measurable).mul
      ((measurable_hyperbolicGamma (hg_second_param_im_ne_zero hr hω)).comp hc₂.measurable)

/-! ### Continuity across `0 / 0` singularities -/

private lemma hg_int_mul_add_eq_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) {m n : ℤ}
    (heq : (m : ℂ) * ω₁ + (n : ℂ) * ω₂ = 0) : m = 0 ∧ n = 0 := by
  obtain ⟨_, h₂⟩ := hg_ne_zero_of_div_im_ne_zero h
  have hdiv : (m : ℂ) * (ω₁ / ω₂) = ((-n : ℤ) : ℂ) := mul_right_cancel₀ h₂
    (by rw [mul_assoc, div_mul_cancel₀ _ h₂]; push_cast; linear_combination heq)
  have him := congr_arg Complex.im hdiv
  rw [intCast_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, mul_eq_zero] at him
  obtain rfl : m = 0 := Int.cast_eq_zero.mp (him.resolve_right h)
  simp only [Int.cast_zero, zero_mul] at hdiv
  exact ⟨rfl, neg_eq_zero.mp (Int.cast_eq_zero.mp hdiv.symm)⟩

private lemma hg_qPochhammerInf_eq_zero_iff {z q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf z q = 0 ↔ ∃ k : ℕ, z * q ^ k = 1 := by
  refine ⟨fun h0 ↦ by by_contra! hall; exact TauCeti.qPochhammerInf_ne_zero hq hall h0,
    fun ⟨k, hk⟩ ↦ ?_⟩
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z k, hk, TauCeti.qPochhammerInf_one_left,
    mul_zero]

private lemma hg_exp_div_mul_pow_eq_one_iff {z u v : ℂ} (hu : u ≠ 0) (k : ℕ) :
    exp (2 * Real.pi * I * z / u) * exp (2 * Real.pi * I * v / u) ^ k = 1 ↔
      ∃ m : ℤ, z + (k : ℂ) * v = (m : ℂ) * u := by
  rw [← exp_nat_mul, ← exp_add,
    show 2 * Real.pi * I * z / u + (k : ℂ) * (2 * Real.pi * I * v / u) =
      2 * Real.pi * I * (z + (k : ℂ) * v) / u by field_simp [hu], Complex.exp_eq_one_iff]
  have hpi : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine exists_congr fun m ↦ ⟨fun hm ↦ mul_left_cancel₀ hpi ?_, fun hm ↦ by rw [hm]; field_simp⟩
  calc (2 : ℂ) * Real.pi * I * (z + (k : ℂ) * v)
      = (2 * Real.pi * I * (z + (k : ℂ) * v) / u) * u := by field_simp [hu]
    _ = (m * (2 * Real.pi * I)) * u := by rw [hm]
    _ = (2 : ℂ) * Real.pi * I * ((m : ℂ) * u) := by ring

private lemma hgNum_eq_zero_iff {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    hgNum z ω₁ ω₂ = 0 ↔ ∃ (m : ℤ) (a : ℕ), z = (m : ℂ) * ω₁ + ((a + 1 : ℕ) : ℂ) * ω₂ := by
  obtain ⟨h₁, _⟩ := hg_ne_zero_of_div_im_ne_zero h.ne'
  rw [hgNum, hg_qPochhammerInf_eq_zero_iff (norm_exp_neg_two_pi_I_div_lt_one h)]
  have hiff : ∀ a : ℕ, (exp (2 * Real.pi * I * z / ω₁) * exp (-2 * Real.pi * I * ω₂ / ω₁)) *
      exp (-2 * Real.pi * I * ω₂ / ω₁) ^ a = 1 ↔
      ∃ m : ℤ, z + ((a + 1 : ℕ) : ℂ) * (-ω₂) = (m : ℂ) * ω₁ := fun a ↦ by
    rw [mul_assoc, ← pow_succ',
      show -2 * (Real.pi : ℂ) * I * ω₂ / ω₁ = 2 * Real.pi * I * (-ω₂) / ω₁ by ring]
    exact hg_exp_div_mul_pow_eq_one_iff h₁ (a + 1)
  simp only [hiff]
  exact ⟨fun ⟨a, m, hm⟩ ↦ ⟨m, a, by linear_combination hm⟩,
    fun ⟨m, a, hm⟩ ↦ ⟨a, m, by linear_combination hm⟩⟩

private lemma hgDen_eq_zero_iff {z ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    hgDen z ω₁ ω₂ = 0 ↔ ∃ (b : ℕ) (n : ℤ), z = -(b : ℂ) * ω₁ + (n : ℂ) * ω₂ := by
  obtain ⟨_, h₂⟩ := hg_ne_zero_of_div_im_ne_zero h.ne'
  rw [hgDen, hg_qPochhammerInf_eq_zero_iff (norm_exp_two_pi_I_div_lt_one h)]
  simp only [hg_exp_div_mul_pow_eq_one_iff h₂]
  exact ⟨fun ⟨b, n, hn⟩ ↦ ⟨b, n, by linear_combination hn⟩,
    fun ⟨b, n, hn⟩ ↦ ⟨b, n, by linear_combination hn⟩⟩

private lemma hgNum_eq_zero_and_reflect_ne_of_hgDen_eq_zero {w u₁ u₂ : ℂ}
    (h : 0 < (u₁ / u₂).im) (hpole : ∀ m n : ℕ, w ≠ -(m : ℂ) * u₁ - (n : ℂ) * u₂)
    (hden : hgDen w u₁ u₂ = 0) :
    hgNum w u₁ u₂ = 0 ∧
      hgNum (u₁ + u₂ - w) u₁ u₂ ≠ 0 ∧ hgDen (u₁ + u₂ - w) u₁ u₂ ≠ 0 := by
  obtain ⟨b, n, hw⟩ := (hgDen_eq_zero_iff h).mp hden
  have hn_pos : 0 < n := by
    by_contra! hn_le
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    exact hpole b k (by push_cast at hw ⊢; linear_combination hw)
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = (a + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
  refine ⟨(hgNum_eq_zero_iff h).mpr ⟨-(b : ℤ), a, by simpa using hw⟩, ?_, ?_⟩
  · rw [ne_eq, hgNum_eq_zero_iff h]
    rintro ⟨m', a', hm'⟩
    have := (hg_int_mul_add_eq_zero h.ne' (m := m' - b - 1) (n := a' + 1 + a)
      (by push_cast at hw hm' ⊢; linear_combination -hw - hm')).2
    omega
  · rw [ne_eq, hgDen_eq_zero_iff h]
    rintro ⟨b', n', hb'⟩
    have := (hg_int_mul_add_eq_zero h.ne' (m := b' + b + 1) (n := -n' - a)
      (by push_cast at hw hb' ⊢; linear_combination hw + hb')).1
    omega

private lemma hyperbolicGammaUpper_eq_reflect_inv_of_den_ne_zero {w u₁ u₂ : ℂ}
    (h : 0 < (u₁ / u₂).im) (hpole : ∀ m n : ℕ, w ≠ -(m : ℂ) * u₁ - (n : ℂ) * u₂)
    (hden_refl : hgDen (u₁ + u₂ - w) u₁ u₂ ≠ 0) :
    hyperbolicGammaUpper w u₁ u₂ = (hgQuot (u₁ + u₂ - w) u₁ u₂)⁻¹ := by
  by_cases hboth : hgNum w u₁ u₂ = 0 ∧ hgDen w u₁ u₂ = 0
  · rw [hyperbolicGammaUpper_eq_hgQuot_ite, ite_eq_left_iff.mpr fun hnot ↦ absurd hboth hnot]
  · have hden : hgDen w u₁ u₂ ≠ 0 := fun hd0 ↦
      hboth ⟨(hgNum_eq_zero_and_reflect_ne_of_hgDen_eq_zero h hpole hd0).1, hd0⟩
    have hnum : hgNum w u₁ u₂ ≠ 0 := fun hn0 ↦ by
      obtain ⟨m, a, hm⟩ := (hgNum_eq_zero_iff h).mp hn0
      rcases le_or_gt m 0 with hm_le | hm_pos
      · obtain ⟨b, rfl⟩ : ∃ b : ℕ, m = -(b : ℤ) := ⟨(-m).toNat, by omega⟩
        exact hden ((hgDen_eq_zero_iff h).mpr ⟨b, (a + 1 : ℕ), by simpa using hm⟩)
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
        exact hden_refl ((hgDen_eq_zero_iff h).mpr
          ⟨k, -(a : ℤ), by push_cast at hm ⊢; linear_combination -hm⟩)
    have hzero : ∀ m n : ℕ, w ≠ ((m + 1 : ℕ) : ℂ) * u₁ + ((n + 1 : ℕ) : ℂ) * u₂ :=
      fun m n heq ↦ hnum ((hgNum_eq_zero_iff h).mpr ⟨(m + 1 : ℕ), n, by simpa using heq⟩)
    have hrefl := hyperbolicGammaSymm_reflect h.ne' hpole hzero
    rw [hyperbolicGammaSymm_eq_of_im_nonneg h.le,
      hyperbolicGammaSymm_eq_of_im_nonneg h.le] at hrefl
    have hupper_refl : hyperbolicGammaUpper (u₁ + u₂ - w) u₁ u₂ = hgQuot (u₁ + u₂ - w) u₁ u₂ :=
      hyperbolicGammaUpper_eq_of_ne_zero (Or.inr hden_refl)
    rw [hupper_refl] at hrefl
    exact eq_inv_of_mul_eq_one_left hrefl

private lemma continuous_hyperbolicGammaUpper_of_no_poles {z : ℝ → ℂ} {u₁ u₂ : ℂ}
    (hz : Continuous z) (h : 0 < (u₁ / u₂).im)
    (hpole : ∀ (s : ℝ) (m n : ℕ), z s ≠ -(m : ℂ) * u₁ - (n : ℂ) * u₂) :
    Continuous (fun s : ℝ ↦ hyperbolicGammaUpper (z s) u₁ u₂) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  by_cases hden : hgDen (z s₀) u₁ u₂ ≠ 0
  · have hev : ∀ᶠ s in 𝓝 s₀, hyperbolicGammaUpper (z s) u₁ u₂ = hgQuot (z s) u₁ u₂ := by
      filter_upwards [((continuous_hgDen h).comp hz).continuousAt.eventually_ne hden]
        with s hs
      exact hyperbolicGammaUpper_eq_of_ne_zero (Or.inr hs)
    exact (continuousAt_hgQuot h hz hden).congr_of_eventuallyEq hev
  · rw [not_ne_iff] at hden
    obtain ⟨_, hnum_refl, hden_refl⟩ :=
      hgNum_eq_zero_and_reflect_ne_of_hgDen_eq_zero h (hpole s₀) hden
    let w : ℝ → ℂ := fun s ↦ u₁ + u₂ - z s
    have hw : Continuous w := continuous_const.sub hz
    have hev : ∀ᶠ s in 𝓝 s₀,
        hyperbolicGammaUpper (z s) u₁ u₂ = (hgQuot (w s) u₁ u₂)⁻¹ := by
      filter_upwards [((continuous_hgDen h).comp hw).continuousAt.eventually_ne hden_refl]
        with s hs
      exact hyperbolicGammaUpper_eq_reflect_inv_of_den_ne_zero h (hpole s) hs
    have hq_ne : hgQuot (w s₀) u₁ u₂ ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hnum_refl hden_refl)
    exact ((continuousAt_hgQuot h hw hden_refl).inv₀ hq_ne).congr_of_eventuallyEq hev

/-- Continuity of `s ↦ hyperbolicGammaSymm (z s) ω₁ ω₂` along any continuous curve
`z : ℝ → ℂ` avoiding the pole cone `-ℕ ω₁ - ℕ ω₂`, including across removable `0 / 0` points. -/
@[fun_prop]
theorem continuous_hyperbolicGamma_of_no_poles {z : ℝ → ℂ} {ω₁ ω₂ : ℂ} (hz : Continuous z)
    (h : (ω₁ / ω₂).im ≠ 0) (hpole : ∀ (s : ℝ) (m n : ℕ), z s ≠ -(m : ℂ) * ω₁ - (n : ℂ) * ω₂) :
    Continuous (fun s : ℝ ↦ hyperbolicGammaSymm (z s) ω₁ ω₂) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have heq : (fun s : ℝ ↦ hyperbolicGammaSymm (z s) ω₁ ω₂) =
        fun s : ℝ ↦ hyperbolicGammaUpper (z s) ω₂ ω₁ := by
      ext s; exact hyperbolicGammaSymm_eq_of_im_neg hlt (z s)
    rw [heq]
    exact continuous_hyperbolicGammaUpper_of_no_poles hz (hg_div_swap_im_pos hlt)
      fun s m n hm ↦ hpole s n m (by linear_combination hm)
  · have heq : (fun s : ℝ ↦ hyperbolicGammaSymm (z s) ω₁ ω₂) =
        fun s : ℝ ↦ hyperbolicGammaUpper (z s) ω₁ ω₂ := by
      ext s; exact hyperbolicGammaSymm_eq_of_im_nonneg hgt.le (z s)
    rw [heq]
    exact continuous_hyperbolicGammaUpper_of_no_poles hz hgt hpole

/-- Continuity of `s ↦ lensHyperbolicGamma r (w s) Y ω₁ ω₂` along any continuous curve
`w : ℝ → ℂ` avoiding the period lattice `ℤ ω₁ + ℤ ω₂`. -/
@[fun_prop]
theorem continuous_lensHyperbolicGamma_of_notMem_lattice {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω : (ω₁ / ω₂).im ≠ 0) {w : ℝ → ℂ} (hw : Continuous w) (Y : ℤ)
    (hz : ∀ (s : ℝ) (a b : ℤ), w s ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    Continuous (fun s : ℝ ↦ lensHyperbolicGamma r (w s) Y ω₁ ω₂) := by
  have hfun : (fun s : ℝ ↦ lensHyperbolicGamma r (w s) Y ω₁ ω₂) = fun s : ℝ ↦
      hyperbolicGammaSymm (-I * w s - I * ω₁ * (Y : ℂ)) (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂)) *
        hyperbolicGammaSymm (-I * w s - I * ω₂ * ((r : ℂ) - (Y : ℂ)))
          (-I * ω₂ * (r : ℂ)) (-I * (ω₁ + ω₂)) := by
    ext s; exact lensHyperbolicGamma_def r (w s) Y ω₁ ω₂
  rw [hfun]
  have hc₁ : Continuous (fun s : ℝ ↦ -I * w s - I * ω₁ * (Y : ℂ)) :=
    (continuous_const.mul hw).sub continuous_const
  have hc₂ : Continuous (fun s : ℝ ↦ -I * w s - I * ω₂ * ((r : ℂ) - (Y : ℂ))) :=
    (continuous_const.mul hw).sub continuous_const
  have hp₁ : ∀ (s : ℝ) (m n : ℕ),
      -I * w s - I * ω₁ * (Y : ℂ) ≠
        -(m : ℂ) * (-I * ω₁ * (r : ℂ)) - (n : ℂ) * (-I * (ω₁ + ω₂)) := by
    intro s m n heq
    have hcancel : w s + ω₁ * (Y : ℂ) =
        -(m : ℂ) * (ω₁ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂) :=
      mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (by linear_combination heq)
    exact hz s (-(Y + (m : ℤ) * (r : ℤ) + (n : ℤ))) (-(n : ℤ))
      (by push_cast; linear_combination hcancel)
  have hp₂ : ∀ (s : ℝ) (m n : ℕ),
      -I * w s - I * ω₂ * ((r : ℂ) - (Y : ℂ)) ≠
        -(m : ℂ) * (-I * ω₂ * (r : ℂ)) - (n : ℂ) * (-I * (ω₁ + ω₂)) := by
    intro s m n heq
    have hcancel : w s + ω₂ * ((r : ℂ) - (Y : ℂ)) =
        -(m : ℂ) * (ω₂ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂) :=
      mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (by linear_combination heq)
    exact hz s (-(n : ℤ)) (-((r : ℤ) - Y + (m : ℤ) * (r : ℤ) + (n : ℤ)))
      (by push_cast; linear_combination hcancel)
  exact (continuous_hyperbolicGamma_of_no_poles hc₁ (hg_first_param_im_ne_zero hr hω) hp₁).mul
    (continuous_hyperbolicGamma_of_no_poles hc₂ (hg_second_param_im_ne_zero hr hω) hp₂)

/-- Continuity of `s ↦ lensHyperbolicGamma r (Z₀ + s) Y ω₁ ω₂` whenever `s ↦ Z₀ + s` avoids
the period lattice `ℤ ω₁ + ℤ ω₂`. -/
@[fun_prop]
theorem continuous_lensHyperbolicGamma_real_shift {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω : (ω₁ / ω₂).im ≠ 0) (Z₀ : ℂ) (Y : ℤ)
    (hz : ∀ (s : ℝ) (a b : ℤ), Z₀ + (s : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    Continuous (fun s : ℝ ↦ lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂) :=
  continuous_lensHyperbolicGamma_of_notMem_lattice hr hω (continuous_const.add continuous_ofReal)
    Y hz

/-- Continuity of `s ↦ lensHyperbolicGamma r (Z₀ + s) Y ω₁ ω₂` when `0 < ω₁.im`, `0 < ω₂.im`,
`0 < Z₀.im`, and `0 ≤ Y ≤ r`. -/
@[fun_prop]
theorem continuous_lensHyperbolicGamma_of_pos_im {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : (ω₁ / ω₂).im ≠ 0)
    {Z₀ : ℂ} (hZ₀ : 0 < Z₀.im) {Y : ℤ} (hY0 : 0 ≤ Y) (hYr : Y ≤ (r : ℤ)) :
    Continuous (fun s : ℝ ↦ lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂) := by
  have hfun : (fun s : ℝ ↦ lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂) = fun s : ℝ ↦
      hyperbolicGammaSymm (-I * (Z₀ + (s : ℂ)) - I * ω₁ * (Y : ℂ))
          (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂)) *
        hyperbolicGammaSymm (-I * (Z₀ + (s : ℂ)) - I * ω₂ * ((r : ℂ) - (Y : ℂ)))
          (-I * ω₂ * (r : ℂ)) (-I * (ω₁ + ω₂)) := by
    ext s; exact lensHyperbolicGamma_def r (Z₀ + (s : ℂ)) Y ω₁ ω₂
  rw [hfun]
  have hc₁ : Continuous (fun s : ℝ ↦ -I * (Z₀ + (s : ℂ)) - I * ω₁ * (Y : ℂ)) :=
    (continuous_const.mul (continuous_const.add continuous_ofReal)).sub continuous_const
  have hc₂ : Continuous (fun s : ℝ ↦
      -I * (Z₀ + (s : ℂ)) - I * ω₂ * ((r : ℂ) - (Y : ℂ))) :=
    (continuous_const.mul (continuous_const.add continuous_ofReal)).sub continuous_const
  have hp₁ : ∀ (s : ℝ) (m n : ℕ),
      -I * (Z₀ + (s : ℂ)) - I * ω₁ * (Y : ℂ) ≠
        -(m : ℂ) * (-I * ω₁ * (r : ℂ)) - (n : ℂ) * (-I * (ω₁ + ω₂)) := by
    intro s m n heq
    have hcancel : Z₀ + (s : ℂ) + ω₁ * (Y : ℂ) =
        -(m : ℂ) * (ω₁ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂) :=
      mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (by linear_combination heq)
    have him := congr_arg Complex.im hcancel
    simp only [add_im, ofReal_im, add_zero, mul_im, intCast_re, intCast_im, zero_mul, mul_zero,
      sub_im, neg_im, neg_re, natCast_re, natCast_im, neg_zero] at him
    have hY_real : (0 : ℝ) ≤ (Y : ℝ) := Int.cast_nonneg hY0
    have hlhs : 0 < Z₀.im + ω₁.im * (Y : ℝ) :=
      add_pos_of_pos_of_nonneg hZ₀ (mul_nonneg hω₁.le hY_real)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) * (ω₁.im * (r : ℝ)) := by positivity
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) * (ω₁.im + ω₂.im) := by positivity
    linarith
  have hp₂ : ∀ (s : ℝ) (m n : ℕ),
      -I * (Z₀ + (s : ℂ)) - I * ω₂ * ((r : ℂ) - (Y : ℂ)) ≠
        -(m : ℂ) * (-I * ω₂ * (r : ℂ)) - (n : ℂ) * (-I * (ω₁ + ω₂)) := by
    intro s m n heq
    have hcancel : Z₀ + (s : ℂ) + ω₂ * ((r : ℂ) - (Y : ℂ)) =
        -(m : ℂ) * (ω₂ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂) :=
      mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (by linear_combination heq)
    have him := congr_arg Complex.im hcancel
    simp only [add_im, ofReal_im, add_zero, mul_im, sub_im, sub_re, natCast_re, natCast_im,
      intCast_re, intCast_im, sub_zero, mul_zero, neg_im, neg_re, neg_zero] at him
    have hYr_real : (0 : ℝ) ≤ (r : ℝ) - (Y : ℝ) := by
      have : (Y : ℝ) ≤ ((r : ℤ) : ℝ) := Int.cast_le.mpr hYr
      simpa using sub_nonneg.mpr this
    have hlhs : 0 < Z₀.im + ω₂.im * ((r : ℝ) - (Y : ℝ)) :=
      add_pos_of_pos_of_nonneg hZ₀ (mul_nonneg hω₂.le hYr_real)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) * (ω₂.im * (r : ℝ)) := by positivity
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) * (ω₁.im + ω₂.im) := by positivity
    linarith
  exact (continuous_hyperbolicGamma_of_no_poles hc₁ (hg_first_param_im_ne_zero hr hω) hp₁).mul
    (continuous_hyperbolicGamma_of_no_poles hc₂ (hg_second_param_im_ne_zero hr hω) hp₂)

/-! ### Global real-shift Bernoulli bounds -/

private lemma tendsto_exp_neg_two_pi_I_real_shift {Z₀ d : ℂ} (hd : 0 < d.im) :
    Tendsto (fun s : ℝ ↦ exp (-2 * Real.pi * I * (Z₀ + (s : ℂ)) / d)) atTop (𝓝 0) := by
  have hd0 : d ≠ 0 := fun h0 ↦ hd.ne' (by simp [h0])
  let A : ℝ := (-2 * (Real.pi : ℂ) * I / d).re
  let B : ℝ := (-2 * (Real.pi : ℂ) * I * Z₀ / d).re
  have hA_eq : A = -2 * Real.pi * d.im / Complex.normSq d := by
    dsimp [A]
    rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
  have hA_neg : A < 0 := by
    rw [hA_eq]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (Complex.normSq_pos.mpr hd0)
  have hre : ∀ s : ℝ, (-2 * (Real.pi : ℂ) * I * (Z₀ + (s : ℂ)) / d).re = A * s + B := fun s ↦ by
    have hsplit : -2 * (Real.pi : ℂ) * I * (Z₀ + (s : ℂ)) / d =
        (-2 * (Real.pi : ℂ) * I / d) * (s : ℂ) + (-2 * (Real.pi : ℂ) * I * Z₀ / d) := by ring
    rw [hsplit, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have htend : Tendsto (fun s : ℝ ↦ A * s + B) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro M
    refine Filter.eventually_atTop.mpr ⟨(M - B) / A, fun s hs ↦ ?_⟩
    have hmul : A * s ≤ A * ((M - B) / A) := mul_le_mul_of_nonpos_left hs hA_neg.le
    rw [mul_div_cancel₀ _ hA_neg.ne] at hmul
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_exp, hre]
  exact Real.tendsto_exp_atBot.comp htend

private lemma tendsto_exp_two_pi_I_real_shift {Z₀ d : ℂ} (hd : 0 < d.im) :
    Tendsto (fun s : ℝ ↦ exp (2 * Real.pi * I * (Z₀ + (s : ℂ)) / d)) atBot (𝓝 0) := by
  have hd0 : d ≠ 0 := fun h0 ↦ hd.ne' (by simp [h0])
  let A : ℝ := (2 * (Real.pi : ℂ) * I / d).re
  let B : ℝ := (2 * (Real.pi : ℂ) * I * Z₀ / d).re
  have hA_eq : A = 2 * Real.pi * d.im / Complex.normSq d := by
    dsimp [A]
    rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
  have hA_pos : 0 < A := by
    rw [hA_eq]
    exact div_pos (by nlinarith [Real.pi_pos]) (Complex.normSq_pos.mpr hd0)
  have hre : ∀ s : ℝ, (2 * (Real.pi : ℂ) * I * (Z₀ + (s : ℂ)) / d).re = A * s + B := fun s ↦ by
    have hsplit : 2 * (Real.pi : ℂ) * I * (Z₀ + (s : ℂ)) / d =
        (2 * (Real.pi : ℂ) * I / d) * (s : ℂ) + (2 * (Real.pi : ℂ) * I * Z₀ / d) := by ring
    rw [hsplit, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have htend : Tendsto (fun s : ℝ ↦ A * s + B) atBot atBot := by
    rw [Filter.tendsto_atBot]
    intro M
    refine Filter.eventually_atBot.mpr ⟨(M - B) / A, fun s hs ↦ ?_⟩
    have hmul : A * s ≤ A * ((M - B) / A) := mul_le_mul_of_nonneg_left hs hA_pos.le
    rw [mul_div_cancel₀ _ hA_pos.ne'] at hmul
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_exp, hre]
  exact Real.tendsto_exp_atBot.comp htend

private lemma continuous_lensBernoulli22_real_shift {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : (ω₁ / ω₂).im ≠ 0) (Z₀ : ℂ) (Y : ℤ) :
    Continuous (fun s : ℝ ↦ lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂) := by
  obtain ⟨h₁, h₂⟩ := hg_ne_zero_of_div_im_ne_zero hω
  have hadd : ω₁ + ω₂ ≠ 0 := fun h0 ↦ by
    have him := congr_arg Complex.im h0
    simp only [add_im, zero_im] at him
    linarith
  have hfun : (fun s : ℝ ↦ lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂) = fun s : ℝ ↦
      ((Z₀ + (s : ℂ)) ^ 2 - (Z₀ + (s : ℂ)) * (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)) +
        (Y : ℂ) ^ 2 / (r : ℂ) - (Y : ℂ) +
        (ω₁ + ω₂) ^ 2 / (6 * ω₁ * ω₂ * (r : ℂ)) + (r : ℂ) / 6 := by
    ext s; exact lensBernoulli22_eq hr (Z₀ + (s : ℂ)) Y h₁ h₂ hadd
  rw [hfun]
  have hz : Continuous (fun s : ℝ ↦ Z₀ + (s : ℂ)) := continuous_const.add continuous_ofReal
  exact (((((hz.pow 2).sub (hz.mul continuous_const)).div_const _).add
    continuous_const).sub continuous_const).add continuous_const |>.add continuous_const

private lemma norm_lensHyperbolicGamma_real_shift_le_of_continuous {r : ℕ} (hr : r ≠ 0)
    {ω₁ ω₂ : ℂ} (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : (ω₁ / ω₂).im ≠ 0)
    (Z₀ : ℂ) (Y : ℤ)
    (hf_cont : Continuous (fun s : ℝ ↦ lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
      ‖lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂‖ ≤
        C * Real.exp
          ((Real.pi * I / 2 * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂).re *
            (if 0 ≤ s then 1 else -1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hd₁ : 0 < (ω₁ * (r : ℂ)).im := by
    simpa only [mul_im, natCast_re, natCast_im, mul_zero, zero_add] using mul_pos hω₁ hr_pos
  have hd₂ : 0 < (ω₂ * (r : ℂ)).im := by
    simpa only [mul_im, natCast_re, natCast_im, mul_zero, zero_add] using mul_pos hω₂ hr_pos
  have hd₁₂ : 0 < (ω₁ + ω₂).im := by simp only [add_im]; exact add_pos hω₁ hω₂
  let f : ℝ → ℂ := fun s ↦ lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂
  let φ : ℝ → ℝ := fun s ↦ (Real.pi * I / 2 * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂).re
  have htop_c : Tendsto
      (fun s : ℝ ↦ exp (-(Real.pi * I / 2) * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂) * f s)
      atTop (𝓝 1) :=
    tendsto_exp_neg_lensBernoulli22_mul_lensHyperbolicGamma hr Y hω
      (tendsto_exp_neg_two_pi_I_real_shift hd₁) (tendsto_exp_neg_two_pi_I_real_shift hd₂)
      (tendsto_exp_neg_two_pi_I_real_shift hd₁₂)
  have htop_n : Tendsto (fun s : ℝ ↦ Real.exp (-φ s) * ‖f s‖) atTop (𝓝 1) := by
    have hnorm : Tendsto (fun s : ℝ ↦
        ‖exp (-(Real.pi * I / 2) * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂) * f s‖)
        atTop (𝓝 1) := by
      have h := continuous_norm.continuousAt.tendsto.comp htop_c
      simp only [Function.comp_def, norm_one] at h
      exact h
    simp_rw [norm_mul, Complex.norm_exp] at hnorm
    have hre : ∀ s : ℝ,
        (-(Real.pi * I / 2) * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂).re = -φ s := fun s ↦ by
      dsimp [φ]; rw [neg_mul, neg_re]
    simpa only [hre] using hnorm
  have hbot_c : Tendsto
      (fun s : ℝ ↦ exp (Real.pi * I / 2 * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂) * f s)
      atBot (𝓝 1) :=
    tendsto_exp_lensBernoulli22_mul_lensHyperbolicGamma hr Y hω
      (tendsto_exp_two_pi_I_real_shift hd₁) (tendsto_exp_two_pi_I_real_shift hd₂)
      (tendsto_exp_two_pi_I_real_shift hd₁₂)
  have hbot_n : Tendsto (fun s : ℝ ↦ Real.exp (φ s) * ‖f s‖) atBot (𝓝 1) := by
    have hnorm : Tendsto (fun s : ℝ ↦
        ‖exp (Real.pi * I / 2 * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂) * f s‖)
        atBot (𝓝 1) := by
      have h := continuous_norm.continuousAt.tendsto.comp hbot_c
      simp only [Function.comp_def, norm_one] at h
      exact h
    simp_rw [norm_mul, Complex.norm_exp] at hnorm
    exact hnorm
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    ((htop_n.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le)
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.mp
    ((hbot_n.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le)
  have hφ_cont : Continuous φ :=
    Complex.continuous_re.comp
      (continuous_const.mul (continuous_lensBernoulli22_real_shift hr hω₁ hω₂ hω Z₀ Y))
  have hcont₁ : Continuous (fun s : ℝ ↦ Real.exp (-φ s) * ‖f s‖) :=
    (Real.continuous_exp.comp hφ_cont.neg).mul hf_cont.norm
  have hcont₂ : Continuous (fun s : ℝ ↦ Real.exp (φ s) * ‖f s‖) :=
    (Real.continuous_exp.comp hφ_cont).mul hf_cont.norm
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := max R₁ 0)).exists_bound_of_continuousOn
      hcont₁.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc (a := min R₂ 0) (b := (0 : ℝ))).exists_bound_of_continuousOn
      hcont₂.continuousOn
  refine ⟨max 2 (max M₁ M₂), by positivity, fun s ↦ ?_⟩
  set C := max 2 (max M₁ M₂)
  have h2C : (2 : ℝ) ≤ C := le_max_left _ _
  have hM₁C : M₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₂C : M₂ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hs : 0 ≤ s
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot, mul_one]
    have hmul : Real.exp (-φ s) * ‖f s‖ ≤ C := by
      by_cases hsR : s ≤ max R₁ 0
      · have hb := hM₁ s ⟨hs, hsR⟩
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))] at hb
        exact le_trans hb hM₁C
      · exact le_trans (hR₁ s (le_trans (le_max_left R₁ 0) (le_of_not_ge hsR))) h2C
    calc ‖f s‖ = Real.exp (φ s) * (Real.exp (-φ s) * ‖f s‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (φ s) * C := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = C * Real.exp (φ s) := mul_comm _ _
  · rw [ite_eq_right_iff.mpr fun hge ↦ absurd hge hs, mul_neg_one]
    have hmul : Real.exp (φ s) * ‖f s‖ ≤ C := by
      by_cases hsR : min R₂ 0 ≤ s
      · have hb := hM₂ s ⟨hsR, (lt_of_not_ge hs).le⟩
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))] at hb
        exact le_trans hb hM₂C
      · exact le_trans (hR₂ s (le_trans (le_of_not_ge hsR) (min_le_left R₂ 0))) h2C
    calc ‖f s‖ = Real.exp (-φ s) * (Real.exp (φ s) * ‖f s‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-φ s) * C := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = C * Real.exp (-φ s) := mul_comm _ _

/-- Global exponential-Bernoulli upper bound for `s ↦ ‖γ_h(Z₀ + s, Y; ω₁, ω₂)‖` when
`0 < ω₁.im`, `0 < ω₂.im`, `0 < Z₀.im`, and `0 ≤ Y ≤ r`. -/
theorem norm_lensHyperbolicGamma_real_shift_le_of_nonneg {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : (ω₁ / ω₂).im ≠ 0)
    {Z₀ : ℂ} (hZ₀ : 0 < Z₀.im) {Y : ℤ} (hY0 : 0 ≤ Y) (hYr : Y ≤ (r : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
      ‖lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂‖ ≤
        C * Real.exp
          ((Real.pi * I / 2 * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂).re *
            (if 0 ≤ s then 1 else -1)) :=
  norm_lensHyperbolicGamma_real_shift_le_of_continuous hr hω₁ hω₂ hω Z₀ Y
    (continuous_lensHyperbolicGamma_of_pos_im hr hω₁ hω₂ hω hZ₀ hY0 hYr)

private lemma norm_lensHyperbolicGamma_add_mul_order {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ}
    (y q : ℤ) (hω : (ω₁ / ω₂).im ≠ 0) (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    ‖lensHyperbolicGamma r z (y + q * (r : ℤ)) ω₁ ω₂‖ =
      ‖lensHyperbolicGamma r z y ω₁ ω₂‖ := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show y + ((q : ℤ) + 1) * (r : ℤ) = y + (q : ℤ) * (r : ℤ) + (r : ℤ) by ring,
      lensHyperbolicGamma_add_order_of_notMem_lattice hr _ hω hz,
      norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, ih]
  | pred q ih =>
    have hstep :=
      lensHyperbolicGamma_add_order_of_notMem_lattice hr (y + (-(q : ℤ) - 1) * (r : ℤ)) hω hz
    have heq : y + (-(q : ℤ) - 1) * (r : ℤ) + (r : ℤ) = y + -(q : ℤ) * (r : ℤ) := by ring
    rw [heq] at hstep
    have hnorm : ‖lensHyperbolicGamma r z (y + -(q : ℤ) * (r : ℤ)) ω₁ ω₂‖ =
        ‖lensHyperbolicGamma r z (y + (-(q : ℤ) - 1) * (r : ℤ)) ω₁ ω₂‖ := by
      rw [hstep, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    rw [← hnorm, ih]

private lemma re_pi_I_half_mul_intCast (N : ℤ) : (Real.pi * I / 2 * (N : ℂ)).re = 0 := by
  simp [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, I_re, I_im, intCast_re, intCast_im]

private lemma re_pi_I_half_lensBernoulli22_add_mul_order {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hadd : ω₁ + ω₂ ≠ 0) (z : ℂ) (y q : ℤ) :
    (Real.pi * I / 2 * lensBernoulli22 r z (y + q * (r : ℤ)) ω₁ ω₂).re =
      (Real.pi * I / 2 * lensBernoulli22 r z y ω₁ ω₂).re := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hdiff : lensBernoulli22 r z (y + q * (r : ℤ)) ω₁ ω₂ =
      lensBernoulli22 r z y ω₁ ω₂ + ((2 * y * q + q ^ 2 * (r : ℤ) - q * (r : ℤ) : ℤ) : ℂ) := by
    rw [lensBernoulli22_eq hr _ _ h₁ h₂ hadd, lensBernoulli22_eq hr _ _ h₁ h₂ hadd]
    push_cast
    field_simp [hrC, h₁, h₂]
    ring
  rw [hdiff, mul_add, add_re, re_pi_I_half_mul_intCast, add_zero]

private lemma ae_notMem_lattice_real_shift (Z₀ ω₁ ω₂ : ℂ) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ s : ℝ ∂volume, ∀ a b : ℤ, Z₀ + (c : ℂ) * (s : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
  let S : Set ℝ := {s : ℝ | ∃ a b : ℤ, Z₀ + (c : ℂ) * (s : ℂ) = (a : ℂ) * ω₁ + (b : ℂ) * ω₂}
  have hsub : S ⊆ Set.range (fun p : ℤ × ℤ ↦
      (((p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂ - Z₀) / (c : ℂ)).re) := by
    rintro s ⟨a, b, hab⟩
    refine ⟨(a, b), ?_⟩
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hs_eq : (s : ℂ) = ((a : ℂ) * ω₁ + (b : ℂ) * ω₂ - Z₀) / (c : ℂ) := by
      rw [eq_div_iff hcC]
      linear_combination hab
    have hre := congr_arg Complex.re hs_eq
    simpa [ofReal_re] using hre.symm
  have hS : S.Countable := (Set.countable_range _).mono hsub
  rw [ae_iff]
  convert hS.measure_zero volume using 2
  ext s
  simp [S]

/-- Everywhere global exponential-Bernoulli bound for arbitrary holonomy `Y : ℤ` and arbitrary
shift `Z₀ : ℂ`, whenever the shifted contour `s ↦ Z₀ + s` avoids the period lattice
`ℤ ω₁ + ℤ ω₂`. -/
theorem norm_lensHyperbolicGamma_real_shift_le_of_notMem_lattice {r : ℕ} (hr : r ≠ 0)
    {ω₁ ω₂ : ℂ} (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : (ω₁ / ω₂).im ≠ 0)
    (Z₀ : ℂ) (Y : ℤ)
    (hz : ∀ s : ℝ, ∀ a b : ℤ, Z₀ + (s : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
      ‖lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂‖ ≤
        C * Real.exp
          ((Real.pi * I / 2 * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂).re *
            (if 0 ≤ s then 1 else -1)) :=
  norm_lensHyperbolicGamma_real_shift_le_of_continuous hr hω₁ hω₂ hω Z₀ Y
    (continuous_lensHyperbolicGamma_real_shift hr hω Z₀ Y hz)

/-- Almost-everywhere global exponential-Bernoulli bound for arbitrary holonomy `Y : ℤ`. -/
theorem norm_lensHyperbolicGamma_real_shift_ae_le {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : (ω₁ / ω₂).im ≠ 0)
    {Z₀ : ℂ} (hZ₀ : 0 < Z₀.im) (Y : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ s : ℝ ∂volume,
      ‖lensHyperbolicGamma r (Z₀ + (s : ℂ)) Y ω₁ ω₂‖ ≤
        C * Real.exp
          ((Real.pi * I / 2 * lensBernoulli22 r (Z₀ + (s : ℂ)) Y ω₁ ω₂).re *
            (if 0 ≤ s then 1 else -1)) := by
  let Y₀ : ℤ := Y % (r : ℤ)
  let q : ℤ := Y / (r : ℤ)
  have hr_pos : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hY₀_nonneg : 0 ≤ Y₀ := Int.emod_nonneg Y hr_pos.ne'
  have hY₀_le : Y₀ ≤ (r : ℤ) := (Int.emod_lt_of_pos Y hr_pos).le
  have hY_eq : Y = Y₀ + q * (r : ℤ) := by
    rw [mul_comm]; exact (Int.emod_add_mul_ediv Y (r : ℤ)).symm
  obtain ⟨h₁, h₂⟩ := hg_ne_zero_of_div_im_ne_zero hω
  have hadd : ω₁ + ω₂ ≠ 0 := hg_add_ne_zero_of_div_im_ne_zero hω
  obtain ⟨C, hC, hbound⟩ :=
    norm_lensHyperbolicGamma_real_shift_le_of_nonneg hr hω₁ hω₂ hω hZ₀ hY₀_nonneg hY₀_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [ae_notMem_lattice_real_shift Z₀ ω₁ ω₂ one_ne_zero] with s hs
  have hs' : ∀ a b : ℤ, Z₀ + (s : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
    simpa only [one_mul, ofReal_one] using hs
  rw [hY_eq, norm_lensHyperbolicGamma_add_mul_order hr Y₀ q hω hs',
    re_pi_I_half_lensBernoulli22_add_mul_order hr h₁ h₂ hadd (Z₀ + (s : ℂ)) Y₀ q]
  exact hbound s

/-- Almost-everywhere global exponential-Bernoulli upper bound on
`‖(lensHyperbolicGammaPM r (2 * x) (2 * y) ω₁ ω₂)⁻¹‖` for `y ∈ lensHolonomyRange r`. -/
theorem norm_lensHyperbolicGammaPM_inv_ae_le {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : (ω₁ / ω₂).im ≠ 0)
    {y : ℤ} (hy : y ∈ lensHolonomyRange r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : ℝ ∂volume,
      ‖(lensHyperbolicGammaPM r (2 * (x : ℂ)) (2 * y) ω₁ ω₂)⁻¹‖ ≤
        C * Real.exp
          ((Real.pi * I / 2 *
            (lensBernoulli22 r (2 * (x : ℂ)) (2 * y) ω₁ ω₂ -
              lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂)).re *
          (if 0 ≤ x then -1 else 1)) := by
  obtain ⟨h₁, h₂⟩ := hg_ne_zero_of_div_im_ne_zero hω
  have hadd : ω₁ + ω₂ ≠ 0 := hg_add_ne_zero_of_div_im_ne_zero hω
  have hZ₀ : 0 < (ω₁ + ω₂).im := by simp only [add_im]; exact add_pos hω₁ hω₂
  have hy_bd := (mem_lensHolonomyRange_iff r y).mp hy
  have h2y_ge : -(r : ℤ) ≤ 2 * y := by omega
  have h2y_le : 2 * y ≤ (r : ℤ) := by omega
  have hPM_eq : ∀ {x : ℝ},
      (∀ a b : ℤ, 2 * (x : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) →
      (lensHyperbolicGammaPM r (2 * (x : ℂ)) (2 * y) ω₁ ω₂)⁻¹ =
        lensHyperbolicGamma r (ω₁ + ω₂ - 2 * (x : ℂ)) ((r : ℤ) - 2 * y) ω₁ ω₂ *
          lensHyperbolicGamma r (ω₁ + ω₂ + 2 * (x : ℂ)) ((r : ℤ) + 2 * y) ω₁ ω₂ := by
    intro x hx
    have hx_neg : ∀ a b : ℤ, -2 * (x : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := fun a b heq ↦
      hx (-a) (-b) (by push_cast; linear_combination -heq)
    have hr₁ := lensHyperbolicGamma_reflect_of_notMem_lattice (y := 2 * y) hr hω hx
    have hr₂ := lensHyperbolicGamma_reflect_of_notMem_lattice (y := -2 * y) hr hω hx_neg
    have hinv₁ : (lensHyperbolicGamma r (2 * (x : ℂ)) (2 * y) ω₁ ω₂)⁻¹ =
        lensHyperbolicGamma r (ω₁ + ω₂ - 2 * (x : ℂ)) ((r : ℤ) - 2 * y) ω₁ ω₂ :=
      inv_eq_of_mul_eq_one_right hr₁
    have hinv₂ : (lensHyperbolicGamma r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂)⁻¹ =
        lensHyperbolicGamma r (ω₁ + ω₂ + 2 * (x : ℂ)) ((r : ℤ) + 2 * y) ω₁ ω₂ := by
      have heq := inv_eq_of_mul_eq_one_right hr₂
      simpa [sub_neg_eq_add] using heq
    rw [lensHyperbolicGammaPM_def, mul_inv,
      show -(2 * (x : ℂ)) = -2 * (x : ℂ) by ring, show -(2 * y) = -2 * y by ring, hinv₁, hinv₂]
  have hsgn_neg : ∀ {x : ℝ}, x ≠ 0 →
      (if 0 ≤ -2 * x then (1 : ℝ) else -1) = (if 0 ≤ x then -1 else 1) := fun {x} hx ↦ by
    by_cases h : 0 ≤ x
    · have hneg : ¬ 0 ≤ -2 * x := by linarith [lt_of_le_of_ne h hx.symm]
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hneg,
        ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]
    · have hneg : 0 ≤ -2 * x := by linarith
      rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hneg h0,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
  have hsgn_pos : ∀ {x : ℝ}, x ≠ 0 →
      (if 0 ≤ 2 * x then (1 : ℝ) else -1) = -(if 0 ≤ x then -1 else 1) := fun {x} _hx ↦ by
    by_cases h : 0 ≤ x
    · have hpos : 0 ≤ 2 * x := by linarith
      rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hpos h0,
        ite_eq_left_iff.mpr fun h0 ↦ absurd h h0, neg_neg]
    · have hpos : ¬ 0 ≤ 2 * x := by linarith
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
  by_cases hy0 : 0 ≤ y
  · obtain ⟨C₁, hC₁, hb₁⟩ := norm_lensHyperbolicGamma_real_shift_le_of_nonneg hr hω₁ hω₂ hω hZ₀
      (Y := (r : ℤ) - 2 * y) (by omega) (by omega)
    obtain ⟨C₂, hC₂, hb₂⟩ := norm_lensHyperbolicGamma_real_shift_le_of_nonneg hr hω₁ hω₂ hω hZ₀
      (Y := 2 * y) (by omega) h2y_le
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
    filter_upwards [ae_notMem_lattice_real_shift 0 ω₁ ω₂ two_ne_zero] with x hx
    have hx' : ∀ a b : ℤ, 2 * (x : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
      simpa only [zero_add, ofReal_ofNat] using hx
    have hx0 : x ≠ 0 := fun h0 ↦ hx' 0 0 (by simp [h0])
    have hx_add : ∀ a b : ℤ, ω₁ + ω₂ + 2 * (x : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂ :=
      fun a b heq ↦ hx' (a - 1) (b - 1) (by push_cast; linear_combination heq)
    rw [hPM_eq hx', norm_mul]
    have hshift : lensHyperbolicGamma r (ω₁ + ω₂ + 2 * (x : ℂ)) ((r : ℤ) + 2 * y) ω₁ ω₂ =
        lensHyperbolicGamma r (ω₁ + ω₂ + 2 * (x : ℂ)) (2 * y) ω₁ ω₂ := by
      rw [add_comm (r : ℤ) (2 * y)]
      exact lensHyperbolicGamma_add_order_of_even_of_notMem_lattice hr ⟨y, by ring⟩ hω hx_add
    have h1 := hb₁ (-2 * x)
    have h2 := hb₂ (2 * x)
    rw [show ω₁ + ω₂ + ((-2 * x : ℝ) : ℂ) = ω₁ + ω₂ - 2 * (x : ℂ) by push_cast; ring,
      lensBernoulli22_reflect hr (2 * (x : ℂ)) (2 * y) h₁ h₂ hadd, hsgn_neg hx0] at h1
    rw [show ω₁ + ω₂ + ((2 * x : ℝ) : ℂ) = ω₁ + ω₂ + 2 * (x : ℂ) by push_cast; ring] at h2
    have hB2 : (Real.pi * I / 2 *
          lensBernoulli22 r (ω₁ + ω₂ + 2 * (x : ℂ)) (2 * y) ω₁ ω₂).re =
        (Real.pi * I / 2 * lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂).re := by
      have hsub := re_pi_I_half_lensBernoulli22_add_mul_order hr h₁ h₂ hadd
        (ω₁ + ω₂ + 2 * (x : ℂ)) ((r : ℤ) + 2 * y) (-1)
      have harg : (r : ℤ) + 2 * y + (-1) * (r : ℤ) = 2 * y := by ring
      rw [harg] at hsub
      rw [hsub, show ω₁ + ω₂ + 2 * (x : ℂ) = ω₁ + ω₂ - (-2 * (x : ℂ)) by ring,
        show (r : ℤ) + 2 * y = (r : ℤ) - (-2 * y) by ring,
        lensBernoulli22_reflect hr (-2 * (x : ℂ)) (-2 * y) h₁ h₂ hadd]
    rw [hB2, hsgn_pos hx0] at h2
    rw [hshift]
    calc ‖lensHyperbolicGamma r (ω₁ + ω₂ - 2 * (x : ℂ)) ((r : ℤ) - 2 * y) ω₁ ω₂‖ *
          ‖lensHyperbolicGamma r (ω₁ + ω₂ + 2 * (x : ℂ)) (2 * y) ω₁ ω₂‖
        ≤ (C₁ * Real.exp ((Real.pi * I / 2 *
              lensBernoulli22 r (2 * (x : ℂ)) (2 * y) ω₁ ω₂).re *
            (if 0 ≤ x then -1 else 1))) *
          (C₂ * Real.exp ((Real.pi * I / 2 *
              lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂).re *
            -(if 0 ≤ x then -1 else 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_pos hC₁ (Real.exp_pos _)).le
      _ = (C₁ * C₂) * Real.exp ((Real.pi * I / 2 *
              (lensBernoulli22 r (2 * (x : ℂ)) (2 * y) ω₁ ω₂ -
                lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂)).re *
            (if 0 ≤ x then -1 else 1)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          rw [mul_sub, sub_re]
          ring
  · obtain ⟨C₁, hC₁, hb₁⟩ := norm_lensHyperbolicGamma_real_shift_le_of_nonneg hr hω₁ hω₂ hω hZ₀
      (Y := -2 * y) (by omega) (by omega)
    obtain ⟨C₂, hC₂, hb₂⟩ := norm_lensHyperbolicGamma_real_shift_le_of_nonneg hr hω₁ hω₂ hω hZ₀
      (Y := (r : ℤ) + 2 * y) (by omega) (by omega)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
    filter_upwards [ae_notMem_lattice_real_shift 0 ω₁ ω₂ two_ne_zero] with x hx
    have hx' : ∀ a b : ℤ, 2 * (x : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
      simpa only [zero_add, ofReal_ofNat] using hx
    have hx0 : x ≠ 0 := fun h0 ↦ hx' 0 0 (by simp [h0])
    have hx_sub : ∀ a b : ℤ, ω₁ + ω₂ - 2 * (x : ℂ) ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂ :=
      fun a b heq ↦ hx' (1 - a) (1 - b) (by push_cast; linear_combination -heq)
    rw [hPM_eq hx', norm_mul]
    have hshift : lensHyperbolicGamma r (ω₁ + ω₂ - 2 * (x : ℂ)) ((r : ℤ) - 2 * y) ω₁ ω₂ =
        lensHyperbolicGamma r (ω₁ + ω₂ - 2 * (x : ℂ)) (-2 * y) ω₁ ω₂ := by
      rw [show (r : ℤ) - 2 * y = -2 * y + (r : ℤ) by ring]
      exact lensHyperbolicGamma_add_order_of_even_of_notMem_lattice hr ⟨-y, by ring⟩ hω hx_sub
    have h1 := hb₁ (-2 * x)
    have h2 := hb₂ (2 * x)
    rw [show ω₁ + ω₂ + ((-2 * x : ℝ) : ℂ) = ω₁ + ω₂ - 2 * (x : ℂ) by push_cast; ring] at h1
    have hB1 : (Real.pi * I / 2 *
          lensBernoulli22 r (ω₁ + ω₂ - 2 * (x : ℂ)) (-2 * y) ω₁ ω₂).re =
        (Real.pi * I / 2 * lensBernoulli22 r (2 * (x : ℂ)) (2 * y) ω₁ ω₂).re := by
      have hsub := re_pi_I_half_lensBernoulli22_add_mul_order hr h₁ h₂ hadd
        (ω₁ + ω₂ - 2 * (x : ℂ)) ((r : ℤ) - 2 * y) (-1)
      have harg : (r : ℤ) - 2 * y + (-1) * (r : ℤ) = -2 * y := by ring
      rw [harg] at hsub
      rw [hsub, lensBernoulli22_reflect hr (2 * (x : ℂ)) (2 * y) h₁ h₂ hadd]
    rw [hB1, hsgn_neg hx0] at h1
    rw [show ω₁ + ω₂ + ((2 * x : ℝ) : ℂ) = ω₁ + ω₂ + 2 * (x : ℂ) by push_cast; ring] at h2
    have hB2 : (Real.pi * I / 2 *
          lensBernoulli22 r (ω₁ + ω₂ + 2 * (x : ℂ)) ((r : ℤ) + 2 * y) ω₁ ω₂).re =
        (Real.pi * I / 2 * lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂).re := by
      rw [show ω₁ + ω₂ + 2 * (x : ℂ) = ω₁ + ω₂ - (-2 * (x : ℂ)) by ring,
        show (r : ℤ) + 2 * y = (r : ℤ) - (-2 * y) by ring,
        lensBernoulli22_reflect hr (-2 * (x : ℂ)) (-2 * y) h₁ h₂ hadd]
    rw [hB2, hsgn_pos hx0] at h2
    rw [hshift]
    calc ‖lensHyperbolicGamma r (ω₁ + ω₂ - 2 * (x : ℂ)) (-2 * y) ω₁ ω₂‖ *
          ‖lensHyperbolicGamma r (ω₁ + ω₂ + 2 * (x : ℂ)) ((r : ℤ) + 2 * y) ω₁ ω₂‖
        ≤ (C₁ * Real.exp ((Real.pi * I / 2 *
              lensBernoulli22 r (2 * (x : ℂ)) (2 * y) ω₁ ω₂).re *
            (if 0 ≤ x then -1 else 1))) *
          (C₂ * Real.exp ((Real.pi * I / 2 *
              lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂).re *
            -(if 0 ≤ x then -1 else 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_pos hC₁ (Real.exp_pos _)).le
      _ = (C₁ * C₂) * Real.exp ((Real.pi * I / 2 *
              (lensBernoulli22 r (2 * (x : ℂ)) (2 * y) ω₁ ω₂ -
                lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂)).re *
            (if 0 ≤ x then -1 else 1)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          rw [mul_sub, sub_re]
          ring

/-! ### Bochner integrability of SU(2) and U(1) lens contour integrals -/

private lemma re_pi_I_half_ofReal (t : ℝ) : (Real.pi * I / 2 * (t : ℂ)).re = 0 := by
  simp [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, I_re, I_im]

private lemma re_pi_I_ofReal (t : ℝ) : (Real.pi * I * (t : ℂ)).re = 0 := by
  simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]

private lemma re_div_natCast (z : ℂ) {r : ℕ} (hr : r ≠ 0) :
    (z / (r : ℂ)).re = z.re / (r : ℝ) := by
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [Complex.div_re, Complex.normSq_apply, natCast_re, natCast_im]
  field_simp [hrR]
  ring

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine mul_le_mul (h i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (le_trans (hf i (Finset.mem_insert_self i s)) (h i (Finset.mem_insert_self i s)))

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬x ≠ 0} = {0} := by ext x; simp
  rw [hset]
  exact (Set.countable_singleton (0 : ℝ)).measure_zero volume

private lemma sgn_neg_real {x : ℝ} (hx : x ≠ 0) :
    (if 0 ≤ -x then (1 : ℝ) else -1) = -(if 0 ≤ x then (1 : ℝ) else -1) := by
  by_cases h : 0 ≤ x
  · have hneg : ¬ 0 ≤ -x := by linarith [lt_of_le_of_ne h hx.symm]
    simp [h, hneg]
  · have hneg : 0 ≤ -x := by linarith
    simp [h, hneg]

private lemma sgn_mul_self_real (x : ℝ) : (if 0 ≤ x then (1 : ℝ) else -1) * x = |x| := by
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private lemma re_pi_I_half_lensBernoulli22_pair_sub {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hadd : ω₁ + ω₂ ≠ 0) (a : ℂ) (x : ℝ) (u y : ℤ) :
    (Real.pi * I / 2 *
        (lensBernoulli22 r (a + (x : ℂ)) (u + y) ω₁ ω₂ -
          lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂)).re =
      x * (Real.pi * I * (2 * a - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  let t : ℝ := ((4 * u * y : ℤ) : ℝ) / (r : ℝ) - ((2 * y : ℤ) : ℝ)
  have hdiff : lensBernoulli22 r (a + (x : ℂ)) (u + y) ω₁ ω₂ -
      lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂ =
      (x : ℂ) * (2 * (2 * a - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))) + (t : ℂ) := by
    rw [lensBernoulli22_eq hr _ _ h₁ h₂ hadd, lensBernoulli22_eq hr _ _ h₁ h₂ hadd]
    dsimp [t]
    push_cast
    field_simp [hrC, h₁, h₂]
    ring
  rw [hdiff, mul_add, add_re, re_pi_I_half_ofReal, add_zero,
    show Real.pi * I / 2 * ((x : ℂ) * (2 * (2 * a - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)))) =
      (x : ℂ) * (Real.pi * I * (2 * a - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))) by ring,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

private lemma re_pi_I_half_lensBernoulli22_u1_sub {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hadd : ω₁ + ω₂ ≠ 0) (a b : ℂ) (x : ℝ) (u v y : ℤ) :
    (Real.pi * I / 2 *
        (lensBernoulli22 r (b + (x : ℂ)) (v + y) ω₁ ω₂ -
          lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂)).re =
      x * (Real.pi * I * (a + b - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re +
        (Real.pi * I / 2 *
          ((b ^ 2 - b * (ω₁ + ω₂) - (a ^ 2 - a * (ω₁ + ω₂))) /
            (ω₁ * ω₂ * (r : ℂ)))).re := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  let t : ℝ := (((v + y) ^ 2 - (u - y) ^ 2 : ℤ) : ℝ) / (r : ℝ) -
    (((v + y) - (u - y) : ℤ) : ℝ)
  have hdiff : lensBernoulli22 r (b + (x : ℂ)) (v + y) ω₁ ω₂ -
      lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂ =
      (x : ℂ) * (2 * (a + b - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))) +
        (b ^ 2 - b * (ω₁ + ω₂) - (a ^ 2 - a * (ω₁ + ω₂))) / (ω₁ * ω₂ * (r : ℂ)) +
        (t : ℂ) := by
    rw [lensBernoulli22_eq hr _ _ h₁ h₂ hadd, lensBernoulli22_eq hr _ _ h₁ h₂ hadd]
    dsimp [t]
    push_cast
    field_simp [hrC, h₁, h₂]
    ring
  rw [hdiff, mul_add, mul_add, add_re, add_re, re_pi_I_half_ofReal, add_zero,
    show Real.pi * I / 2 * ((x : ℂ) * (2 * (a + b - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)))) =
      (x : ℂ) * (Real.pi * I * (a + b - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))) by ring,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

private lemma norm_exp_u1_factor {r : ℕ} (ω₁ ω₂ c : ℂ) (x : ℝ) (y k : ℤ) :
    ‖exp (Real.pi * I *
        ((x : ℂ) * c / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (k : ℂ) / (r : ℂ)))‖ =
      Real.exp (x * (Real.pi * I * c / (ω₁ * ω₂ * (r : ℂ))).re) := by
  rw [Complex.norm_exp, mul_add, add_re,
    show (y : ℂ) * (k : ℂ) / (r : ℂ) = ((((y * k : ℤ) : ℝ) / (r : ℝ) : ℝ) : ℂ) by
      push_cast; rfl,
    re_pi_I_ofReal, add_zero,
    show Real.pi * I * ((x : ℂ) * c / (ω₁ * ω₂ * (r : ℂ))) =
      (x : ℂ) * (Real.pi * I * c / (ω₁ * ω₂ * (r : ℂ))) by ring,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

private lemma su2_pair_norm_le {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hadd : ω₁ + ω₂ ≠ 0) (a : ℂ) (u y : ℤ)
    {Cp Cm : ℝ} (hCp : 0 < Cp)
    (hb₁ : ∀ x : ℝ, ‖lensHyperbolicGamma r (a + (x : ℂ)) (u + y) ω₁ ω₂‖ ≤
      Cp * Real.exp ((Real.pi * I / 2 *
        lensBernoulli22 r (a + (x : ℂ)) (u + y) ω₁ ω₂).re * (if 0 ≤ x then 1 else -1)))
    (hb₂ : ∀ x : ℝ, ‖lensHyperbolicGamma r (a + (x : ℂ)) (u - y) ω₁ ω₂‖ ≤
      Cm * Real.exp ((Real.pi * I / 2 *
        lensBernoulli22 r (a + (x : ℂ)) (u - y) ω₁ ω₂).re * (if 0 ≤ x then 1 else -1)))
    {x : ℝ} (hx0 : x ≠ 0) :
    ‖lensHyperbolicGamma r (a + (x : ℂ)) (u + y) ω₁ ω₂ *
        lensHyperbolicGamma r (a - (x : ℂ)) (u - y) ω₁ ω₂‖ ≤
      (Cp * Cm) * Real.exp (|x| * (Real.pi * I * (2 * a - (ω₁ + ω₂)) /
        (ω₁ * ω₂ * (r : ℂ))).re) := by
  have hi1 := hb₁ x
  have hi2 := hb₂ (-x)
  rw [show a + ((-x : ℝ) : ℂ) = a - (x : ℂ) by push_cast; ring, sgn_neg_real hx0] at hi2
  rw [norm_mul]
  refine (mul_le_mul hi1 hi2 (norm_nonneg _) (mul_pos hCp (Real.exp_pos _)).le).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  have hdiff := re_pi_I_half_lensBernoulli22_pair_sub hr h₁ h₂ hadd a x u y
  rw [mul_sub, sub_re] at hdiff
  calc (Real.pi * I / 2 * lensBernoulli22 r (a + (x : ℂ)) (u + y) ω₁ ω₂).re *
          (if 0 ≤ x then (1 : ℝ) else -1) +
        (Real.pi * I / 2 * lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂).re *
          -(if 0 ≤ x then (1 : ℝ) else -1)
      = (if 0 ≤ x then (1 : ℝ) else -1) *
          ((Real.pi * I / 2 * lensBernoulli22 r (a + (x : ℂ)) (u + y) ω₁ ω₂).re -
            (Real.pi * I / 2 * lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂).re) := by ring
    _ = ((if 0 ≤ x then (1 : ℝ) else -1) * x) *
          (Real.pi * I * (2 * a - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re := by
        rw [hdiff]; ring
    _ = |x| * (Real.pi * I * (2 * a - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re := by
        rw [sgn_mul_self_real]

private lemma u1_factor_norm_le {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hadd : ω₁ + ω₂ ≠ 0) (a b : ℂ) (u v y : ℤ)
    {Ca Cb : ℝ} (hCa : 0 < Ca) (hCb : 0 < Cb)
    (hb₁ : ∀ x : ℝ, ‖lensHyperbolicGamma r (a + (x : ℂ)) (u - y) ω₁ ω₂‖ ≤
      Ca * Real.exp ((Real.pi * I / 2 *
        lensBernoulli22 r (a + (x : ℂ)) (u - y) ω₁ ω₂).re * (if 0 ≤ x then 1 else -1)))
    (hb₂ : ∀ x : ℝ, ‖lensHyperbolicGamma r (b + (x : ℂ)) (v + y) ω₁ ω₂‖ ≤
      Cb * Real.exp ((Real.pi * I / 2 *
        lensBernoulli22 r (b + (x : ℂ)) (v + y) ω₁ ω₂).re * (if 0 ≤ x then 1 else -1)))
    {x : ℝ} (hx0 : x ≠ 0) :
    ‖exp (Real.pi * I *
          ((x : ℂ) * a / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (a - (x : ℂ)) (u - y) ω₁ ω₂ *
        exp (Real.pi * I *
          ((x : ℂ) * b / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (b + (x : ℂ)) (v + y) ω₁ ω₂‖ ≤
      (Ca * Cb * Real.exp |(Real.pi * I / 2 *
        ((b ^ 2 - b * (ω₁ + ω₂) - (a ^ 2 - a * (ω₁ + ω₂))) / (ω₁ * ω₂ * (r : ℂ)))).re|) *
      Real.exp (if 0 ≤ x
        then x * (Real.pi * I * (2 * (a + b) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re
        else x * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re) := by
  let d : ℝ := (Real.pi * I / 2 *
    ((b ^ 2 - b * (ω₁ + ω₂) - (a ^ 2 - a * (ω₁ + ω₂))) / (ω₁ * ω₂ * (r : ℂ)))).re
  have hi1 := hb₁ (-x)
  have hi2 := hb₂ x
  rw [show a + ((-x : ℝ) : ℂ) = a - (x : ℂ) by push_cast; ring, sgn_neg_real hx0] at hi1
  rw [norm_mul, norm_mul, norm_mul, norm_exp_u1_factor, norm_exp_u1_factor]
  have hmul_eq (e₁ C₁ e₂ e₃ C₂ e₄ : ℝ) :
      e₁ * (C₁ * e₂) * e₃ * (C₂ * e₄) = (C₁ * C₂) * (e₁ * e₂ * e₃ * e₄) := by ring
  have h4 :
      Real.exp (x * (Real.pi * I * a / (ω₁ * ω₂ * (r : ℂ))).re) *
          ‖lensHyperbolicGamma r (a - (x : ℂ)) (u - y) ω₁ ω₂‖ *
        Real.exp (x * (Real.pi * I * b / (ω₁ * ω₂ * (r : ℂ))).re) *
        ‖lensHyperbolicGamma r (b + (x : ℂ)) (v + y) ω₁ ω₂‖ ≤
      (Ca * Cb) * Real.exp
        (x * (Real.pi * I * a / (ω₁ * ω₂ * (r : ℂ))).re +
          (Real.pi * I / 2 * lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂).re *
            -(if 0 ≤ x then (1 : ℝ) else -1) +
          x * (Real.pi * I * b / (ω₁ * ω₂ * (r : ℂ))).re +
          (Real.pi * I / 2 * lensBernoulli22 r (b + (x : ℂ)) (v + y) ω₁ ω₂).re *
            (if 0 ≤ x then (1 : ℝ) else -1)) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi1 (Real.exp_pos _).le) (Real.exp_pos _).le)
      hi2 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [hmul_eq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine h4.trans ?_
  have hdiff := re_pi_I_half_lensBernoulli22_u1_sub hr h₁ h₂ hadd a b x u v y
  rw [mul_sub, sub_re] at hdiff
  rw [mul_assoc (Ca * Cb) (Real.exp |d|), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  by_cases hx_pos : 0 ≤ x
  · simp only [hx_pos, ↓reduceIte, mul_one, mul_neg_one]
    have hlin : (Real.pi * I * (2 * (a + b) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re =
        (Real.pi * I * a / (ω₁ * ω₂ * (r : ℂ))).re +
        (Real.pi * I * b / (ω₁ * ω₂ * (r : ℂ))).re +
        (Real.pi * I * (a + b - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re := by
      rw [← add_re, ← add_re]; congr 1; ring
    have hstep :
        x * (Real.pi * I * a / (ω₁ * ω₂ * (r : ℂ))).re +
          -(Real.pi * I / 2 * lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂).re +
          x * (Real.pi * I * b / (ω₁ * ω₂ * (r : ℂ))).re +
          (Real.pi * I / 2 * lensBernoulli22 r (b + (x : ℂ)) (v + y) ω₁ ω₂).re =
        d + x * (Real.pi * I * (2 * (a + b) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re := by
      dsimp [d] at hdiff ⊢
      linear_combination hdiff - x * hlin
    rw [hstep]
    exact add_le_add (le_abs_self d) le_rfl
  · simp only [hx_pos, ↓reduceIte, mul_neg_one, neg_neg, mul_one]
    have hlin : (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re =
        (Real.pi * I * a / (ω₁ * ω₂ * (r : ℂ))).re +
        (Real.pi * I * b / (ω₁ * ω₂ * (r : ℂ))).re -
        (Real.pi * I * (a + b - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re := by
      rw [← add_re, ← sub_re]; congr 1; ring
    have hstep :
        x * (Real.pi * I * a / (ω₁ * ω₂ * (r : ℂ))).re +
          (Real.pi * I / 2 * lensBernoulli22 r (a - (x : ℂ)) (u - y) ω₁ ω₂).re +
          x * (Real.pi * I * b / (ω₁ * ω₂ * (r : ℂ))).re +
          -(Real.pi * I / 2 * lensBernoulli22 r (b + (x : ℂ)) (v + y) ω₁ ω₂).re =
        -d + x * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re := by
      dsimp [d] at hdiff ⊢
      linear_combination -hdiff - x * hlin
    rw [hstep]
    exact add_le_add (neg_le_abs d) le_rfl

/-- Bochner integrability on `ℝ` of the `SU(2)` (`N_f = 4`) lens hyperbolic hypergeometric
contour integrand when the real contour avoids the period lattice `ℤ ω₁ + ℤ ω₂` and
`Re(2πi (∑ aᵢ - (ω₁ + ω₂)) / (ω₁ ω₂)) < 0`. -/
theorem integrable_su2LensContour {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : 0 < (ω₁ / ω₂).im)
    (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) {y : ℤ} (hy : y ∈ lensHolonomyRange r)
    (ha : ∀ (i : Fin 4) (x : ℝ) (m n : ℤ),
      a i + (x : ℂ) ≠ (m : ℂ) * ω₁ + (n : ℂ) * ω₂)
    (hdecay : (2 * Real.pi * I * ((∑ i : Fin 4, a i) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) :
    Integrable (fun x : ℝ ↦
      (∏ i : Fin 4, lensHyperbolicGamma r (a i + (x : ℂ)) (u i + y) ω₁ ω₂ *
          lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂) /
        lensHyperbolicGammaPM r (2 * (x : ℂ)) (2 * y) ω₁ ω₂) volume := by
  obtain ⟨h₁, h₂⟩ := hg_ne_zero_of_div_im_ne_zero hω.ne'
  have hadd : ω₁ + ω₂ ≠ 0 := hg_add_ne_zero_of_div_im_ne_zero hω.ne'
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hm_num : Measurable (fun x : ℝ ↦
      ∏ i : Fin 4, lensHyperbolicGamma r (a i + (x : ℂ)) (u i + y) ω₁ ω₂ *
        lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂) := by
    refine Finset.measurable_fun_prod Finset.univ fun i _ ↦ ?_
    exact ((measurable_lensHyperbolicGamma r (u i + y) hω.ne').comp
      (measurable_const.add Complex.continuous_ofReal.measurable)).mul
      ((measurable_lensHyperbolicGamma r (u i - y) hω.ne').comp
        (measurable_const.sub Complex.continuous_ofReal.measurable))
  have hm_den : Measurable (fun x : ℝ ↦ lensHyperbolicGammaPM r (2 * (x : ℂ)) (2 * y) ω₁ ω₂) := by
    have hfun : (fun x : ℝ ↦ lensHyperbolicGammaPM r (2 * (x : ℂ)) (2 * y) ω₁ ω₂) =
        fun x : ℝ ↦ lensHyperbolicGamma r (2 * (x : ℂ)) (2 * y) ω₁ ω₂ *
          lensHyperbolicGamma r (-(2 * (x : ℂ))) (-(2 * y)) ω₁ ω₂ :=
      funext fun x ↦ lensHyperbolicGammaPM_def r (2 * (x : ℂ)) (2 * y) ω₁ ω₂
    rw [hfun]
    exact ((measurable_lensHyperbolicGamma r (2 * y) hω.ne').comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)).mul
      ((measurable_lensHyperbolicGamma r (-(2 * y)) hω.ne').comp
        ((measurable_const.mul Complex.continuous_ofReal.measurable).neg))
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦
      (∏ i : Fin 4, lensHyperbolicGamma r (a i + (x : ℂ)) (u i + y) ω₁ ω₂ *
          lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂) /
        lensHyperbolicGammaPM r (2 * (x : ℂ)) (2 * y) ω₁ ω₂) volume :=
    (hm_num.div hm_den).aestronglyMeasurable
  choose Cp hCp_pos hCp_le using fun i : Fin 4 ↦
    norm_lensHyperbolicGamma_real_shift_le_of_notMem_lattice hr hω₁ hω₂ hω.ne'
      (a i) (u i + y) (ha i)
  choose Cm hCm_pos hCm_le using fun i : Fin 4 ↦
    norm_lensHyperbolicGamma_real_shift_le_of_notMem_lattice hr hω₁ hω₂ hω.ne'
      (a i) (u i - y) (ha i)
  obtain ⟨Cden, _hCden_pos, hden_ae⟩ :=
    norm_lensHyperbolicGammaPM_inv_ae_le hr hω₁ hω₂ hω.ne' hy
  let κ : ℝ :=
    -((2 * Real.pi * I * ((∑ i : Fin 4, a i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re)
  have hκ_eq : (2 * Real.pi * I * ((∑ i : Fin 4, a i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re =
      (2 * Real.pi * I * ((∑ i : Fin 4, a i) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re / (r : ℝ) := by
    rw [show 2 * Real.pi * I * ((∑ i : Fin 4, a i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)) =
        (2 * Real.pi * I * ((∑ i : Fin 4, a i) - (ω₁ + ω₂)) / (ω₁ * ω₂)) / (r : ℂ) by ring,
      re_div_natCast _ hr]
  have hκ : 0 < κ := neg_pos.mpr (by rw [hκ_eq]; exact div_neg_of_neg_of_pos hdecay hr_pos)
  let Ctot : ℝ := (∏ i : Fin 4, Cp i * Cm i) * Cden
  have hdom : ∀ᵐ x : ℝ ∂volume,
      ‖(∏ i : Fin 4, lensHyperbolicGamma r (a i + (x : ℂ)) (u i + y) ω₁ ω₂ *
            lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂) /
          lensHyperbolicGammaPM r (2 * (x : ℂ)) (2 * y) ω₁ ω₂‖ ≤
        Ctot * Real.exp (-(κ * |x|)) := by
    filter_upwards [hden_ae, ae_ne_zero_real] with x hx_den hx0
    rw [div_eq_mul_inv, norm_mul, Complex.norm_prod]
    have hsum_re :
        (∑ i : Fin 4, (Real.pi * I * (2 * a i - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re) =
          (2 * Real.pi * I * ((∑ i : Fin 4, a i) - 2 * (ω₁ + ω₂)) /
            (ω₁ * ω₂ * (r : ℂ))).re := by
      rw [← Complex.re_sum]
      congr 1
      calc ∑ i : Fin 4, Real.pi * I * (2 * a i - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))
          = (Real.pi * I / (ω₁ * ω₂ * (r : ℂ))) * ∑ i : Fin 4, (2 * a i - (ω₁ + ω₂)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (Real.pi * I / (ω₁ * ω₂ * (r : ℂ))) *
              (2 * (∑ i : Fin 4, a i) - 4 * (ω₁ + ω₂)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
            norm_num
        _ = 2 * Real.pi * I * ((∑ i : Fin 4, a i) - 2 * (ω₁ + ω₂)) /
              (ω₁ * ω₂ * (r : ℂ)) := by ring
    have hnum_le :
        (∏ i : Fin 4, ‖lensHyperbolicGamma r (a i + (x : ℂ)) (u i + y) ω₁ ω₂ *
            lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂‖) ≤
          (∏ i : Fin 4, Cp i * Cm i) *
            Real.exp (|x| * (2 * Real.pi * I *
              ((∑ i : Fin 4, a i) - 2 * (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re) := by
      calc (∏ i : Fin 4, _)
          ≤ ∏ i : Fin 4, (Cp i * Cm i) *
              Real.exp (|x| * (Real.pi * I * (2 * a i - (ω₁ + ω₂)) /
                (ω₁ * ω₂ * (r : ℂ))).re) :=
            prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
              su2_pair_norm_le hr h₁ h₂ hadd (a i) (u i) y (hCp_pos i) (hCp_le i) (hCm_le i) hx0
        _ = (∏ i : Fin 4, Cp i * Cm i) *
              Real.exp (|x| * (2 * Real.pi * I *
                ((∑ i : Fin 4, a i) - 2 * (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re) := by
            rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, hsum_re]
    have hden_re :
        (Real.pi * I / 2 *
          (lensBernoulli22 r (2 * (x : ℂ)) (2 * y) ω₁ ω₂ -
            lensBernoulli22 r (-2 * (x : ℂ)) (-2 * y) ω₁ ω₂)).re *
          (if 0 ≤ x then (-1 : ℝ) else 1) =
          |x| * (2 * Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re := by
      have hp := re_pi_I_half_lensBernoulli22_pair_sub hr h₁ h₂ hadd 0 (2 * x) 0 (2 * y)
      rw [zero_add, zero_sub, zero_add, zero_sub, ofReal_mul, ofReal_ofNat, mul_zero,
        zero_sub, show -(2 * (x : ℂ)) = -2 * (x : ℂ) by ring,
        show -(2 * y) = -2 * y by ring] at hp
      have hsgn : (if 0 ≤ x then (-1 : ℝ) else 1) = -(if 0 ≤ x then (1 : ℝ) else -1) := by
        split_ifs <;> ring
      rw [hp, hsgn, show 2 * x * (Real.pi * I * -(ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re *
          -(if 0 ≤ x then (1 : ℝ) else -1) =
          ((if 0 ≤ x then (1 : ℝ) else -1) * x) *
            (-(2 * (Real.pi * I * -(ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re)) by ring,
        sgn_mul_self_real]
      congr 1
      rw [show 2 * Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ)) =
          ((2 : ℝ) : ℂ) * -(Real.pi * I * -(ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))) by
            push_cast; ring,
        mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re]
      ring
    rw [hden_re] at hx_den
    refine (mul_le_mul hnum_le hx_den (norm_nonneg _)
      (mul_pos (Finset.prod_pos fun i _ ↦ mul_pos (hCp_pos i) (hCm_pos i))
        (Real.exp_pos _)).le).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    dsimp [κ]
    rw [← mul_add, ← add_re]
    have hcomb : 2 * Real.pi * I * ((∑ i : Fin 4, a i) - 2 * (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)) +
        2 * Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ)) =
        2 * Real.pi * I * ((∑ i : Fin 4, a i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)) := by ring
    rw [hcomb]
    ring
  exact ((TauCeti.integrable_exp_neg_mul_abs hκ).const_mul Ctot).mono' haesm hdom

/-- Bochner integrability on `ℝ` of the `U(1)` lens hyperbolic hypergeometric contour integrand
when the real contour avoids the period lattice `ℤ ω₁ + ℤ ω₂` and
`Re(2πi (∑ (aᵢ + bᵢ) - (ω₁ + ω₂)) / (ω₁ ω₂)) < 0`. -/
theorem integrable_u1LensContour {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.im) (hω₂ : 0 < ω₂.im) (hω : 0 < (ω₁ / ω₂).im)
    (a b : Fin 2 → ℂ) (u v : Fin 2 → ℤ) {y : ℤ} (_hy : y ∈ lensHolonomyRange r)
    (ha : ∀ (i : Fin 2) (x : ℝ) (m n : ℤ), a i + (x : ℂ) ≠ (m : ℂ) * ω₁ + (n : ℂ) * ω₂)
    (hb : ∀ (i : Fin 2) (x : ℝ) (m n : ℤ), b i + (x : ℂ) ≠ (m : ℂ) * ω₁ + (n : ℂ) * ω₂)
    (hdecay : (2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) :
    Integrable (fun x : ℝ ↦ ∏ i : Fin 2,
      exp (Real.pi * I *
          ((x : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂ *
        exp (Real.pi * I *
          ((x : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (b i + (x : ℂ)) (v i + y) ω₁ ω₂) volume := by
  obtain ⟨h₁, h₂⟩ := hg_ne_zero_of_div_im_ne_zero hω.ne'
  have hadd : ω₁ + ω₂ ≠ 0 := hg_add_ne_zero_of_div_im_ne_zero hω.ne'
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hm : Measurable (fun x : ℝ ↦ ∏ i : Fin 2,
      exp (Real.pi * I *
          ((x : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂ *
        exp (Real.pi * I *
          ((x : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (b i + (x : ℂ)) (v i + y) ω₁ ω₂) := by
    refine Finset.measurable_fun_prod Finset.univ fun i _ ↦ ?_
    have he₁ : Measurable (fun x : ℝ ↦ exp (Real.pi * I *
        ((x : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ)))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul
          (((Complex.continuous_ofReal.measurable.mul measurable_const).div_const _).add
            measurable_const))
    have he₂ : Measurable (fun x : ℝ ↦ exp (Real.pi * I *
        ((x : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ)))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul
          (((Complex.continuous_ofReal.measurable.mul measurable_const).div_const _).add
            measurable_const))
    have hg₁ : Measurable (fun x : ℝ ↦ lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂) :=
      (measurable_lensHyperbolicGamma r (u i - y) hω.ne').comp
        (measurable_const.sub Complex.continuous_ofReal.measurable)
    have hg₂ : Measurable (fun x : ℝ ↦ lensHyperbolicGamma r (b i + (x : ℂ)) (v i + y) ω₁ ω₂) :=
      (measurable_lensHyperbolicGamma r (v i + y) hω.ne').comp
        (measurable_const.add Complex.continuous_ofReal.measurable)
    exact ((he₁.mul hg₁).mul he₂).mul hg₂
  have haesm := hm.aestronglyMeasurable (μ := volume)
  choose Ca hCa_pos hCa_le using fun i : Fin 2 ↦
    norm_lensHyperbolicGamma_real_shift_le_of_notMem_lattice hr hω₁ hω₂ hω.ne'
      (a i) (u i - y) (ha i)
  choose Cb hCb_pos hCb_le using fun i : Fin 2 ↦
    norm_lensHyperbolicGamma_real_shift_le_of_notMem_lattice hr hω₁ hω₂ hω.ne'
      (b i) (v i + y) (hb i)
  let κ₁ : ℝ :=
    -((2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re)
  have hκ₁_eq :
      (2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re =
        (2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re /
          (r : ℝ) := by
    rw [show 2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)) =
        (2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) / (ω₁ * ω₂)) / (r : ℂ) by
          ring,
      re_div_natCast _ hr]
  have hκ₁ : 0 < κ₁ := neg_pos.mpr (by rw [hκ₁_eq]; exact div_neg_of_neg_of_pos hdecay hr_pos)
  let κ₂ : ℝ := (2 * Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re
  have hκ₂ : 0 < κ₂ := by
    dsimp [κ₂]
    have hsplit : 2 * Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ)) =
        ((2 * Real.pi / (r : ℝ) : ℝ) : ℂ) * (I * (ω₁⁻¹ + ω₂⁻¹)) := by
      push_cast; field_simp [h₁, h₂, Nat.cast_ne_zero.mpr hr]; ring
    rw [hsplit, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, add_im, inv_im, inv_im]
    have h1 : 0 < ω₁.im / Complex.normSq ω₁ := div_pos hω₁ (Complex.normSq_pos.mpr h₁)
    have h2 : 0 < ω₂.im / Complex.normSq ω₂ := div_pos hω₂ (Complex.normSq_pos.mpr h₂)
    refine mul_pos (div_pos (by positivity) hr_pos) ?_
    rw [neg_div, neg_div, neg_add, neg_neg, neg_neg]
    exact add_pos h1 h2
  let κ : ℝ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  let Ctot : ℝ := ∏ i : Fin 2, Ca i * Cb i * Real.exp |(Real.pi * I / 2 *
    ((b i ^ 2 - b i * (ω₁ + ω₂) - (a i ^ 2 - a i * (ω₁ + ω₂))) / (ω₁ * ω₂ * (r : ℂ)))).re|
  have hdom : ∀ᵐ x : ℝ ∂volume,
      ‖∏ i : Fin 2,
          exp (Real.pi * I *
              ((x : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂ *
            exp (Real.pi * I *
              ((x : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (b i + (x : ℂ)) (v i + y) ω₁ ω₂‖ ≤
        Ctot * Real.exp (-(κ * |x|)) := by
    filter_upwards [ae_ne_zero_real] with x hx0
    rw [Complex.norm_prod]
    have hprod_le :
        (∏ i : Fin 2,
          ‖exp (Real.pi * I *
              ((x : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (a i - (x : ℂ)) (u i - y) ω₁ ω₂ *
            exp (Real.pi * I *
              ((x : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (b i + (x : ℂ)) (v i + y) ω₁ ω₂‖) ≤
          Ctot * Real.exp (∑ i : Fin 2, if 0 ≤ x
            then x * (Real.pi * I * (2 * (a i + b i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re
            else x * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re) := by
      calc (∏ i : Fin 2, _)
          ≤ ∏ i : Fin 2, (Ca i * Cb i * Real.exp |(Real.pi * I / 2 *
              ((b i ^ 2 - b i * (ω₁ + ω₂) - (a i ^ 2 - a i * (ω₁ + ω₂))) /
                (ω₁ * ω₂ * (r : ℂ)))).re|) *
              Real.exp (if 0 ≤ x
                then x * (Real.pi * I * (2 * (a i + b i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re
                else x * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re) :=
            prod_le_prod_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
              u1_factor_norm_le hr h₁ h₂ hadd (a i) (b i) (u i) (v i) y (hCa_pos i) (hCb_pos i)
                (hCa_le i) (hCb_le i) hx0
        _ = Ctot * Real.exp (∑ i : Fin 2, if 0 ≤ x
              then x * (Real.pi * I * (2 * (a i + b i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))).re
              else x * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re) := by
            rw [Finset.prod_mul_distrib, Real.exp_sum]
    refine hprod_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Finset.prod_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (hCa_pos i).le (hCb_pos i).le) (Real.exp_pos _).le))
    by_cases hx_pos : 0 ≤ x
    · have hx_gt : 0 < x := lt_of_le_of_ne hx_pos hx0.symm
      simp only [hx_pos, ↓reduceIte, ← Finset.mul_sum, ← Complex.re_sum]
      have hc : ∑ i : Fin 2, Real.pi * I * (2 * (a i + b i) - (ω₁ + ω₂)) /
          (ω₁ * ω₂ * (r : ℂ)) =
          2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) /
            (ω₁ * ω₂ * (r : ℂ)) := by
        calc ∑ i : Fin 2, Real.pi * I * (2 * (a i + b i) - (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ))
            = (Real.pi * I / (ω₁ * ω₂ * (r : ℂ))) *
                ∑ i : Fin 2, (2 * (a i + b i) - (ω₁ + ω₂)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (Real.pi * I / (ω₁ * ω₂ * (r : ℂ))) *
                (2 * (∑ i : Fin 2, (a i + b i)) - 2 * (ω₁ + ω₂)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              norm_num
          _ = 2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) /
                (ω₁ * ω₂ * (r : ℂ)) := by ring
      rw [hc, abs_of_pos hx_gt]
      have hmin : κ ≤ κ₁ := min_le_left _ _
      have heq : x * (2 * Real.pi * I * ((∑ i : Fin 2, (a i + b i)) - (ω₁ + ω₂)) /
          (ω₁ * ω₂ * (r : ℂ))).re = -(κ₁ * x) := by
        dsimp [κ₁]; ring
      rw [heq]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hmin hx_pos)
    · have hx_lt : x < 0 := lt_of_not_ge hx_pos
      simp only [hx_pos, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hdouble : (2 * Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re =
          2 * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re := by
        rw [show 2 * Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ)) =
            ((2 : ℝ) : ℂ) * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))) by
              push_cast; ring,
          mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have hmin : κ ≤ κ₂ := min_le_right _ _
      have heq : 2 * (x * (Real.pi * I * (ω₁ + ω₂) / (ω₁ * ω₂ * (r : ℂ))).re) =
          -(κ₂ * -x) := by
        dsimp [κ₂]; rw [hdouble]; ring
      rw [heq, abs_of_neg hx_lt]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hmin (by linarith))
  exact ((TauCeti.integrable_exp_neg_mul_abs hκ).const_mul Ctot).mono' haesm hdom

end PaperLib.Complex
