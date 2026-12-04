module

public import PaperLib.Analysis.EllipticGamma.HyperbolicGamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lens Hyperbolic Gamma Function

This module develops the lens hyperbolic gamma function `γ_h(z, y; ω₁, ω₂)` on the lens space
`S_b^3 / ℤ_r` from the Barnes–Ruijsenaars hyperbolic gamma function
`PaperLib.EllipticGamma.hyperbolicGammaSymm`, together with its lens Bernoulli polynomial
`lensBernoulli22`, discrete holonomy summation range `lensHolonomyRange`, reflection and holonomy
shift/periodicity identities, dual-sector asymptotics, non-vacuity examples, and the canonical
`Prop` statements of the unrefereed lens hyperbolic hypergeometric integral identities. All proved
results hold under standard Lean axioms.

## Main declarations

* `PaperLib.Complex.lensHolonomyRange`: discrete holonomy interval `[-⌊r/2⌋, ⌊r/2⌋] ⊆ ℤ`, with
  `_def`, `mem_lensHolonomyRange_iff`, `neg_mem_lensHolonomyRange_iff`, and
  `zero_mem_lensHolonomyRange`.
* `PaperLib.Complex.lensBernoulli22`: lens second multiple Bernoulli polynomial, with `_def`, `_eq`,
  `_reflect`, and `_swap`.
* `PaperLib.Complex.lensHyperbolicGamma`, `PaperLib.Complex.lensHyperbolicGammaPM`: lens hyperbolic
  gamma function `γ_h(z, y; ω₁, ω₂)` and paired `±` product, with nonvanishing, reflection,
  holonomy shift quasi-periodicity, `2r`/`4r` periodicity, and dual-sector asymptotics.
* `PaperLib.Complex.LensSU2Nf4IntegralHypothesis`, `PaperLib.Complex.LensU1IntegralHypothesis`:
  unrefereed preprint `SU(2)` (`N_f = 4`) and `U(1)` lens integral hypotheses, with `_def` and
  `_iff` lemmas.

## References

* I. Gahramanov and A. P. Kels, *The star-triangle relation, lens partition function, and
  hypergeometric sum/integrals*, JHEP 02 (2017), 040.
* M. Mullahasanoglu and N. Taş (2021), arXiv:2112.15161, unrefereed preprint; E. Bağ, M. Ergeç,
  and I. Gahramanov (2022), arXiv:2212.06110, unrefereed preprint.
-/

public section

namespace PaperLib.Complex

open _root_.Complex PaperLib.EllipticGamma Filter MeasureTheory Topology

/-! ### Private auxiliary lemmas -/

private lemma neg_one_zpow_two_mul (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma ne_zero_of_div_im_ne_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) : ω₁ ≠ 0 ∧ ω₂ ≠ 0 :=
  ⟨fun h1 ↦ h (by simp [h1]), fun h2 ↦ h (by simp [h2])⟩

private lemma add_ne_zero_of_div_im_ne_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) : ω₁ + ω₂ ≠ 0 := by
  intro hadd; have h2 := (ne_zero_of_div_im_ne_zero h).2
  apply h; rw [eq_neg_of_add_eq_zero_left hadd, neg_div, div_self h2]; simp

private lemma div_swap_im_ne_zero {ω₁ ω₂ : ℂ} (h : (ω₁ / ω₂).im ≠ 0) : (ω₂ / ω₁).im ≠ 0 := by
  have hne : ω₁ / ω₂ ≠ 0 := fun h0 ↦ h (by simp [h0])
  rw [show ω₂ / ω₁ = (ω₁ / ω₂)⁻¹ by rw [inv_div], Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr h) (Complex.normSq_pos.mpr hne).ne'

private lemma first_param_im_ne_zero {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0) :
    ((-I * ω₁ * (r : ℂ)) / (-I * (ω₁ + ω₂))).im ≠ 0 := by
  have hadd := add_ne_zero_of_div_im_ne_zero hω
  have h2 := (ne_zero_of_div_im_ne_zero hω).2
  have hτ1 : ω₁ / ω₂ + 1 ≠ 0 := fun h0 ↦ hadd <| by
    have := mul_eq_zero_of_left h0 ω₂; rwa [add_mul, div_mul_cancel₀ _ h2, one_mul] at this
  have hrew : (-I * ω₁ * (r : ℂ)) / (-I * (ω₁ + ω₂)) = (r : ℂ) * (1 - (ω₁ / ω₂ + 1)⁻¹) := by
    field_simp [I_ne_zero, hadd, h2, hτ1]; ring
  rw [hrew, show (r : ℂ) = ((r : ℝ) : ℂ) by simp, Complex.im_ofReal_mul, Complex.sub_im,
    Complex.one_im, zero_sub, Complex.inv_im, Complex.add_im, Complex.one_im, add_zero,
    neg_div, neg_neg]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hr) (div_ne_zero hω (Complex.normSq_pos.mpr hτ1).ne')

private lemma second_param_im_ne_zero {r : ℕ} (hr : r ≠ 0) {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0) :
    ((-I * ω₂ * (r : ℂ)) / (-I * (ω₁ + ω₂))).im ≠ 0 := by
  simpa [add_comm ω₁ ω₂] using first_param_im_ne_zero hr (div_swap_im_ne_zero hω)

private lemma neg_I_cancel {a b : ℂ} (h : -I * a = -I * b) : a = b :=
  mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) h

private lemma lattice_avoids_cones (r : ℕ) {z ω₁ ω₂ : ℂ} (y : ℤ)
    (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    (∀ m n : ℕ, z + ω₁ * (y : ℂ) ≠ -(m : ℂ) * (ω₁ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂)) ∧
    (∀ m n : ℕ, z + ω₁ * (y : ℂ) ≠
      ((m + 1 : ℕ) : ℂ) * (ω₁ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂)) ∧
    (∀ m n : ℕ, z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠
      -(m : ℂ) * (ω₂ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂)) ∧
    (∀ m n : ℕ, z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠
      ((m + 1 : ℕ) : ℂ) * (ω₂ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro m n h
  · apply hz (-(m : ℤ) * (r : ℤ) - y - (n : ℤ)) (-(n : ℤ)); push_cast at h ⊢; linear_combination h
  · apply hz (((m + 1 : ℕ) : ℤ) * (r : ℤ) - y + ((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
    push_cast at h ⊢; linear_combination h
  · apply hz (-(n : ℤ)) (-(m : ℤ) * (r : ℤ) - ((r : ℤ) - y) - (n : ℤ))
    push_cast at h ⊢; linear_combination h
  · apply hz ((n + 1 : ℕ) : ℤ) (((m + 1 : ℕ) : ℤ) * (r : ℤ) - ((r : ℤ) - y) + ((n + 1 : ℕ) : ℤ))
    push_cast at h ⊢; linear_combination h

private lemma exp_shift_ne_one_of_notMem_lattice {z ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0)
    (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) (y : ℤ) :
    exp (2 * Real.pi * I * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂)) ≠ 1 := by
  intro hexp
  have hadd := add_ne_zero_of_div_im_ne_zero hω
  rw [Complex.exp_eq_one_iff] at hexp; obtain ⟨k, hk⟩ := hexp
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hmul : 2 * Real.pi * I * (z + ω₁ * (y : ℂ)) = 2 * Real.pi * I * ((k : ℂ) * (ω₁ + ω₂)) := by
    have := congrArg (· * (ω₁ + ω₂)) hk; rw [div_mul_cancel₀ _ hadd] at this
    linear_combination this
  have hlin := mul_left_cancel₀ h2piI hmul
  apply hz (k - y) k; push_cast; linear_combination hlin

private lemma tendsto_exp_shift_zero {α : Type*} {l : Filter α} {z : α → ℂ} {s d : ℂ}
    (a b : ℂ) (hd : d ≠ 0) (hz : Tendsto (fun x ↦ exp (s * z x / d)) l (𝓝 0)) :
    Tendsto (fun x ↦ exp (s * (-I * z x - I * a * b) / (-I * d))) l (𝓝 0) := by
  have heq : (fun x ↦ exp (s * (-I * z x - I * a * b) / (-I * d))) =
      fun x ↦ exp (s * a * b / d) * exp (s * z x / d) := by
    ext x; rw [← exp_add]; congr 1; field_simp [I_ne_zero, hd]; ring
  rw [heq]; simpa using tendsto_const_nhds.mul hz

private lemma tendsto_exp_shift_zero_mul {α : Type*} {l : Filter α} {z : α → ℂ} {s c d : ℂ}
    (a b : ℂ) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : Tendsto (fun x ↦ exp (s * z x / (c * d))) l (𝓝 0)) :
    Tendsto (fun x ↦ exp (s * (-I * z x - I * a * b) / (-I * c * d))) l (𝓝 0) := by
  simpa [mul_assoc] using tendsto_exp_shift_zero a b (mul_ne_zero hc hd) hz

/-! ### Discrete holonomy summation range -/

/-- The discrete holonomy summation interval `[-⌊r/2⌋, ⌊r/2⌋] ⊆ ℤ` on `S_b^3 / ℤ_r`. -/
def lensHolonomyRange (r : ℕ) : Finset ℤ :=
  Finset.Icc (-((r / 2 : ℕ) : ℤ)) ((r / 2 : ℕ) : ℤ)

/-- Definitional unfolding of `PaperLib.Complex.lensHolonomyRange`. -/
theorem lensHolonomyRange_def (r : ℕ) :
    lensHolonomyRange r = Finset.Icc (-((r / 2 : ℕ) : ℤ)) ((r / 2 : ℕ) : ℤ) := by
  unfold lensHolonomyRange; rfl

/-- Membership characterization for `PaperLib.Complex.lensHolonomyRange`. -/
@[grind =]
theorem mem_lensHolonomyRange_iff (r : ℕ) (y : ℤ) :
    y ∈ lensHolonomyRange r ↔ -((r / 2 : ℕ) : ℤ) ≤ y ∧ y ≤ ((r / 2 : ℕ) : ℤ) := by
  rw [lensHolonomyRange_def, Finset.mem_Icc]

/-- Symmetry of `PaperLib.Complex.lensHolonomyRange r` under negation `y ↦ -y`. -/
@[simp, grind =]
theorem neg_mem_lensHolonomyRange_iff (r : ℕ) (y : ℤ) :
    -y ∈ lensHolonomyRange r ↔ y ∈ lensHolonomyRange r := by
  simp only [mem_lensHolonomyRange_iff]; omega

/-- Zero holonomy `0` always belongs to `PaperLib.Complex.lensHolonomyRange r`. -/
@[simp]
theorem zero_mem_lensHolonomyRange (r : ℕ) : (0 : ℤ) ∈ lensHolonomyRange r := by
  simp only [mem_lensHolonomyRange_iff]; omega

/-! ### Lens second multiple Bernoulli polynomial -/

/-- Lens second multiple Bernoulli polynomial for `PaperLib.Complex.lensHyperbolicGamma`. -/
noncomputable def lensBernoulli22 (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) : ℂ :=
  bernoulliTwoTwo (-I * z - I * ω₁ * (y : ℂ)) (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂)) +
    bernoulliTwoTwo (-I * z - I * ω₂ * ((r : ℂ) - (y : ℂ))) (-I * ω₂ * (r : ℂ))
      (-I * (ω₁ + ω₂))

/-- Definitional unfolding of `PaperLib.Complex.lensBernoulli22`. -/
theorem lensBernoulli22_def (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) :
    lensBernoulli22 r z y ω₁ ω₂ =
      bernoulliTwoTwo (-I * z - I * ω₁ * (y : ℂ)) (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂)) +
        bernoulliTwoTwo (-I * z - I * ω₂ * ((r : ℂ) - (y : ℂ))) (-I * ω₂ * (r : ℂ))
          (-I * (ω₁ + ω₂)) := by unfold lensBernoulli22; rfl

/-- Closed-form algebraic evaluation of `PaperLib.Complex.lensBernoulli22` for nonzero
parameters. -/
theorem lensBernoulli22_eq {r : ℕ} (hr : r ≠ 0) (z : ℂ) (y : ℤ) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hω : ω₁ + ω₂ ≠ 0) :
    lensBernoulli22 r z y ω₁ ω₂ =
      (z ^ 2 - z * (ω₁ + ω₂)) / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) ^ 2 / (r : ℂ) - (y : ℂ) +
        (ω₁ + ω₂) ^ 2 / (6 * ω₁ * ω₂ * (r : ℂ)) + (r : ℂ) / 6 := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hω₁r : -I * ω₁ * (r : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h₁) hrC
  have hω₂r : -I * ω₂ * (r : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h₂) hrC
  have hωs : -I * (ω₁ + ω₂) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hω
  rw [lensBernoulli22_def, bernoulliTwoTwo_eq_div_add _ hω₁r hωs,
    bernoulliTwoTwo_eq_div_add _ hω₂r hωs]
  field_simp [I_ne_zero, hrC, h₁, h₂, hω]; ring

/-- Reflection invariance of `PaperLib.Complex.lensBernoulli22` under
`(z, y) ↦ (ω₁ + ω₂ - z, r - y)`. -/
theorem lensBernoulli22_reflect {r : ℕ} (hr : r ≠ 0) (z : ℂ) (y : ℤ) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hω : ω₁ + ω₂ ≠ 0) :
    lensBernoulli22 r (ω₁ + ω₂ - z) ((r : ℤ) - y) ω₁ ω₂ = lensBernoulli22 r z y ω₁ ω₂ := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [lensBernoulli22_eq hr _ _ h₁ h₂ hω, lensBernoulli22_eq hr _ _ h₁ h₂ hω]
  push_cast; field_simp [hrC, h₁, h₂]; ring

/-- Quasi-period exchange symmetry of `PaperLib.Complex.lensBernoulli22`. -/
theorem lensBernoulli22_swap {r : ℕ} (hr : r ≠ 0) (z : ℂ) (y : ℤ) {ω₁ ω₂ : ℂ}
    (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (hω : ω₁ + ω₂ ≠ 0) :
    lensBernoulli22 r z y ω₁ ω₂ = lensBernoulli22 r z y ω₂ ω₁ := by
  rw [lensBernoulli22_eq hr _ _ h₁ h₂ hω, lensBernoulli22_eq hr _ _ h₂ h₁ (by rwa [add_comm])]
  ring

/-! ### Definition, paired product, nonvanishing, and reflection -/

/-- Lens hyperbolic gamma function `γ_h(z, y; ω₁, ω₂)` on `S_b^3 / ℤ_r`. -/
noncomputable def lensHyperbolicGamma (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) : ℂ :=
  hyperbolicGammaSymm (-I * z - I * ω₁ * (y : ℂ)) (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂)) *
    hyperbolicGammaSymm (-I * z - I * ω₂ * ((r : ℂ) - (y : ℂ))) (-I * ω₂ * (r : ℂ))
      (-I * (ω₁ + ω₂))

/-- Definitional unfolding of `PaperLib.Complex.lensHyperbolicGamma`. -/
theorem lensHyperbolicGamma_def (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) :
    lensHyperbolicGamma r z y ω₁ ω₂ =
      hyperbolicGammaSymm (-I * z - I * ω₁ * (y : ℂ)) (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂)) *
        hyperbolicGammaSymm (-I * z - I * ω₂ * ((r : ℂ) - (y : ℂ))) (-I * ω₂ * (r : ℂ))
          (-I * (ω₁ + ω₂)) := by unfold lensHyperbolicGamma; rfl

/-- Paired `±` product `γ_h(±z, ±y; ω₁, ω₂) = γ_h(z, y; ω₁, ω₂) * γ_h(-z, -y; ω₁, ω₂)`. -/
noncomputable def lensHyperbolicGammaPM (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) : ℂ :=
  lensHyperbolicGamma r z y ω₁ ω₂ * lensHyperbolicGamma r (-z) (-y) ω₁ ω₂

/-- Definitional unfolding of `PaperLib.Complex.lensHyperbolicGammaPM`. -/
theorem lensHyperbolicGammaPM_def (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) :
    lensHyperbolicGammaPM r z y ω₁ ω₂ =
      lensHyperbolicGamma r z y ω₁ ω₂ * lensHyperbolicGamma r (-z) (-y) ω₁ ω₂ := by
  unfold lensHyperbolicGammaPM; rfl

/-- Symmetry of `PaperLib.Complex.lensHyperbolicGammaPM` under `(z, y) ↦ (-z, -y)`. -/
theorem lensHyperbolicGammaPM_neg (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) :
    lensHyperbolicGammaPM r (-z) (-y) ω₁ ω₂ = lensHyperbolicGammaPM r z y ω₁ ω₂ := by
  simp only [lensHyperbolicGammaPM_def, neg_neg, mul_comm]

/-- Parameter exchange `γ_h(ω₁ + ω₂ - z, r - y; ω₁, ω₂) = γ_h(ω₁ + ω₂ - z, y; ω₂, ω₁)`. -/
theorem lensHyperbolicGamma_reflect_param_swap (r : ℕ) (z : ℂ) (y : ℤ) (ω₁ ω₂ : ℂ) :
    lensHyperbolicGamma r (ω₁ + ω₂ - z) ((r : ℤ) - y) ω₁ ω₂ =
      lensHyperbolicGamma r (ω₁ + ω₂ - z) y ω₂ ω₁ := by
  simp only [lensHyperbolicGamma_def, Int.cast_sub, Int.cast_natCast]
  rw [show -I * (ω₁ + ω₂ - z) - I * ω₂ * ((r : ℂ) - ((r : ℂ) - (y : ℂ))) =
        -I * (ω₁ + ω₂ - z) - I * ω₂ * (y : ℂ) by ring,
    show -I * (ω₂ + ω₁) = -I * (ω₁ + ω₂) by ring, mul_comm]

/-- Nonvanishing of `PaperLib.Complex.lensHyperbolicGamma` away from the pole and zero cones of
both hyperbolic gamma factors. -/
theorem lensHyperbolicGamma_ne_zero {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ} {y : ℤ}
    (hω : (ω₁ / ω₂).im ≠ 0)
    (hpole₁ : ∀ m n : ℕ, z + ω₁ * (y : ℂ) ≠ -(m : ℂ) * (ω₁ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂))
    (hzero₁ : ∀ m n : ℕ,
      z + ω₁ * (y : ℂ) ≠ ((m + 1 : ℕ) : ℂ) * (ω₁ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂))
    (hpole₂ : ∀ m n : ℕ,
      z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠ -(m : ℂ) * (ω₂ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂))
    (hzero₂ : ∀ m n : ℕ, z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠
      ((m + 1 : ℕ) : ℂ) * (ω₂ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂)) :
    lensHyperbolicGamma r z y ω₁ ω₂ ≠ 0 := by
  rw [lensHyperbolicGamma_def]
  refine mul_ne_zero
    (hyperbolicGammaSymm_ne_zero (first_param_im_ne_zero hr hω) ?_ ?_)
    (hyperbolicGammaSymm_ne_zero (second_param_im_ne_zero hr hω) ?_ ?_) <;>
    intro m n h
  · exact hpole₁ m n (neg_I_cancel (by linear_combination h))
  · exact hzero₁ m n (neg_I_cancel (by linear_combination h))
  · exact hpole₂ m n (neg_I_cancel (by linear_combination h))
  · exact hzero₂ m n (neg_I_cancel (by linear_combination h))

/-- Nonvanishing of `PaperLib.Complex.lensHyperbolicGamma` whenever `z ∉ ℤ ω₁ + ℤ ω₂`. -/
theorem lensHyperbolicGamma_ne_zero_of_notMem_lattice {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ} {y : ℤ}
    (hω : (ω₁ / ω₂).im ≠ 0) (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    lensHyperbolicGamma r z y ω₁ ω₂ ≠ 0 := by
  obtain ⟨hp₁, hz₁, hp₂, hz₂⟩ := lattice_avoids_cones r y hz
  exact lensHyperbolicGamma_ne_zero hr hω hp₁ hz₁ hp₂ hz₂

/-- Swapped reflection identity `γ_h(z, y; ω₁, ω₂) * γ_h(ω₁ + ω₂ - z, y; ω₂, ω₁) = 1` away from
the pole and zero cones of both factors. -/
theorem lensHyperbolicGamma_reflect_swap {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ} {y : ℤ}
    (hω : (ω₁ / ω₂).im ≠ 0)
    (hpole₁ : ∀ m n : ℕ, z + ω₁ * (y : ℂ) ≠ -(m : ℂ) * (ω₁ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂))
    (hzero₁ : ∀ m n : ℕ,
      z + ω₁ * (y : ℂ) ≠ ((m + 1 : ℕ) : ℂ) * (ω₁ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂))
    (hpole₂ : ∀ m n : ℕ,
      z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠ -(m : ℂ) * (ω₂ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂))
    (hzero₂ : ∀ m n : ℕ, z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠
      ((m + 1 : ℕ) : ℂ) * (ω₂ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂)) :
    lensHyperbolicGamma r z y ω₁ ω₂ * lensHyperbolicGamma r (ω₁ + ω₂ - z) y ω₂ ω₁ = 1 := by
  have hrefl₁ := hyperbolicGammaSymm_reflect (z := -I * z - I * ω₁ * (y : ℂ))
    (first_param_im_ne_zero hr hω)
    (fun m n h ↦ hpole₁ m n (neg_I_cancel (by linear_combination h)))
    (fun m n h ↦ hzero₁ m n (neg_I_cancel (by linear_combination h)))
  have hrefl₂ := hyperbolicGammaSymm_reflect (z := -I * z - I * ω₂ * ((r : ℂ) - (y : ℂ)))
    (second_param_im_ne_zero hr hω)
    (fun m n h ↦ hpole₂ m n (neg_I_cancel (by linear_combination h)))
    (fun m n h ↦ hzero₂ m n (neg_I_cancel (by linear_combination h)))
  simp only [lensHyperbolicGamma_def]
  rw [show -I * (ω₁ + ω₂ - z) - I * ω₁ * ((r : ℂ) - (y : ℂ)) =
        -I * ω₁ * (r : ℂ) + -I * (ω₁ + ω₂) - (-I * z - I * ω₁ * (y : ℂ)) by ring,
    show -I * (ω₁ + ω₂ - z) - I * ω₂ * (y : ℂ) =
        -I * ω₂ * (r : ℂ) + -I * (ω₁ + ω₂) - (-I * z - I * ω₂ * ((r : ℂ) - (y : ℂ))) by ring,
    show -I * (ω₂ + ω₁) = -I * (ω₁ + ω₂) by ring]
  rw [mul_comm (hyperbolicGammaSymm (-I * ω₂ * (r : ℂ) + _ - _) _ _), mul_mul_mul_comm,
    hrefl₁, hrefl₂, mul_one]

/-- Swapped reflection identity `γ_h(z, y; ω₁, ω₂) * γ_h(ω₁ + ω₂ - z, y; ω₂, ω₁) = 1` whenever
`z ∉ ℤ ω₁ + ℤ ω₂`. -/
theorem lensHyperbolicGamma_reflect_swap_of_notMem_lattice {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ}
    {y : ℤ} (hω : (ω₁ / ω₂).im ≠ 0) (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    lensHyperbolicGamma r z y ω₁ ω₂ * lensHyperbolicGamma r (ω₁ + ω₂ - z) y ω₂ ω₁ = 1 := by
  obtain ⟨hp₁, hz₁, hp₂, hz₂⟩ := lattice_avoids_cones r y hz
  exact lensHyperbolicGamma_reflect_swap hr hω hp₁ hz₁ hp₂ hz₂

/-- Reflection identity `γ_h(z, y; ω₁, ω₂) * γ_h(ω₁ + ω₂ - z, r - y; ω₁, ω₂) = 1` away from the
pole and zero cones of both factors. -/
theorem lensHyperbolicGamma_reflect {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ} {y : ℤ}
    (hω : (ω₁ / ω₂).im ≠ 0)
    (hpole₁ : ∀ m n : ℕ, z + ω₁ * (y : ℂ) ≠ -(m : ℂ) * (ω₁ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂))
    (hzero₁ : ∀ m n : ℕ,
      z + ω₁ * (y : ℂ) ≠ ((m + 1 : ℕ) : ℂ) * (ω₁ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂))
    (hpole₂ : ∀ m n : ℕ,
      z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠ -(m : ℂ) * (ω₂ * (r : ℂ)) - (n : ℂ) * (ω₁ + ω₂))
    (hzero₂ : ∀ m n : ℕ, z + ω₂ * ((r : ℂ) - (y : ℂ)) ≠
      ((m + 1 : ℕ) : ℂ) * (ω₂ * (r : ℂ)) + ((n + 1 : ℕ) : ℂ) * (ω₁ + ω₂)) :
    lensHyperbolicGamma r z y ω₁ ω₂ *
      lensHyperbolicGamma r (ω₁ + ω₂ - z) ((r : ℤ) - y) ω₁ ω₂ = 1 := by
  rw [lensHyperbolicGamma_reflect_param_swap]
  exact lensHyperbolicGamma_reflect_swap hr hω hpole₁ hzero₁ hpole₂ hzero₂

/-- Reflection identity `γ_h(z, y; ω₁, ω₂) * γ_h(ω₁ + ω₂ - z, r - y; ω₁, ω₂) = 1` whenever
`z ∉ ℤ ω₁ + ℤ ω₂`. -/
theorem lensHyperbolicGamma_reflect_of_notMem_lattice {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ} {y : ℤ}
    (hω : (ω₁ / ω₂).im ≠ 0) (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    lensHyperbolicGamma r z y ω₁ ω₂ *
      lensHyperbolicGamma r (ω₁ + ω₂ - z) ((r : ℤ) - y) ω₁ ω₂ = 1 := by
  rw [lensHyperbolicGamma_reflect_param_swap]
  exact lensHyperbolicGamma_reflect_swap_of_notMem_lattice hr hω hz

/-! ### Holonomy shift quasi-periodicity and periodicity -/

/-- Holonomy shift quasi-periodicity `γ_h(z, y + r; ω₁, ω₂) = (-1)^y * γ_h(z, y; ω₁, ω₂)`
away from the difference-equation pole line. -/
theorem lensHyperbolicGamma_add_order {r : ℕ} (hr : r ≠ 0) (z : ℂ) (y : ℤ)
    {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0)
    (hw : exp (2 * Real.pi * I * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂)) ≠ 1) :
    lensHyperbolicGamma r z (y + (r : ℤ)) ω₁ ω₂ =
      (-1 : ℂ) ^ y * lensHyperbolicGamma r z y ω₁ ω₂ := by
  have hadd := add_ne_zero_of_div_im_ne_zero hω
  have hw₁ : exp (2 * Real.pi * I * (-I * z - I * ω₁ * (y : ℂ)) / (-I * (ω₁ + ω₂))) ≠ 1 := by
    rwa [show 2 * Real.pi * I * (-I * z - I * ω₁ * (y : ℂ)) / (-I * (ω₁ + ω₂)) =
      2 * Real.pi * I * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂) by field_simp [I_ne_zero, hadd]; ring]
  have hw₂ : exp (2 * Real.pi * I *
      (-I * z - I * ω₂ * ((r : ℂ) - ((y + (r : ℤ) : ℤ) : ℂ))) / (-I * (ω₁ + ω₂))) ≠ 1 := by
    rwa [show 2 * Real.pi * I *
          (-I * z - I * ω₂ * ((r : ℂ) - ((y + (r : ℤ) : ℤ) : ℂ))) / (-I * (ω₁ + ω₂)) =
        2 * Real.pi * I * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂) + ((-y : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; field_simp [I_ne_zero, hadd]; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hg₁ := hyperbolicGammaSymm_add_left (-I * z - I * ω₁ * (y : ℂ))
    (first_param_im_ne_zero hr hω) hw₁
  have hg₂ := hyperbolicGammaSymm_add_left
    (-I * z - I * ω₂ * ((r : ℂ) - ((y + (r : ℤ) : ℤ) : ℂ))) (second_param_im_ne_zero hr hω) hw₂
  have hsign : (-1 : ℂ) ^ y * (-1 : ℂ) ^ y = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, neg_one_zpow_two_mul]
  have hexp_pi : exp ((y : ℂ) * Real.pi * I) = (-1 : ℂ) ^ y := by
    rcases Int.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · push_cast; rw [show ((k : ℂ) + (k : ℂ)) * Real.pi * I = (k : ℂ) * (2 * Real.pi * I) by ring,
        exp_int_mul_two_pi_mul_I, ← two_mul, neg_one_zpow_two_mul]
    · push_cast; rw [show (2 * (k : ℂ) + 1) * Real.pi * I = (k : ℂ) * (2 * Real.pi * I) +
        Real.pi * I by ring, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I, one_mul,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul, zpow_one, one_mul]
  have hsin₂ : Complex.sin (Real.pi * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂) - (y : ℂ) * Real.pi) =
      (-1 : ℂ) ^ y * Complex.sin (Real.pi * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂)) := by
    set w := Real.pi * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂)
    have hneg : exp (-((y : ℂ) * Real.pi * I)) = (-1 : ℂ) ^ y := by
      rw [exp_neg, hexp_pi]; exact inv_eq_of_mul_eq_one_left hsign
    simp only [Complex.sin]
    rw [show (w - (y : ℂ) * Real.pi) * I = w * I + -((y : ℂ) * Real.pi * I) by ring,
      show -(w - (y : ℂ) * Real.pi) * I = -w * I + (y : ℂ) * Real.pi * I by ring,
      exp_add, exp_add, hneg, hexp_pi]; ring
  simp only [lensHyperbolicGamma_def,
    show -I * z - I * ω₁ * ((y + (r : ℤ) : ℤ) : ℂ) =
      (-I * z - I * ω₁ * (y : ℂ)) + (-I * ω₁ * (r : ℂ)) by push_cast; ring,
    show -I * z - I * ω₂ * ((r : ℂ) - (y : ℂ)) =
      (-I * z - I * ω₂ * ((r : ℂ) - ((y + (r : ℤ) : ℤ) : ℂ))) + (-I * ω₂ * (r : ℂ)) by
      push_cast; ring,
    hg₁, hg₂,
    show Real.pi * (-I * z - I * ω₁ * (y : ℂ)) / (-I * (ω₁ + ω₂)) =
      Real.pi * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂) by field_simp [I_ne_zero, hadd]; ring,
    show Real.pi * (-I * z - I * ω₂ * ((r : ℂ) - ((y + (r : ℤ) : ℤ) : ℂ))) / (-I * (ω₁ + ω₂)) =
      Real.pi * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂) - (y : ℂ) * Real.pi by
      push_cast; field_simp [I_ne_zero, hadd]; ring,
    hsin₂]
  set s := Complex.sin (Real.pi * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂))
  set g₁ := hyperbolicGammaSymm (-I * z - I * ω₁ * (y : ℂ)) (-I * ω₁ * (r : ℂ)) (-I * (ω₁ + ω₂))
  set g₂ := hyperbolicGammaSymm (-I * z - I * ω₂ * ((r : ℂ) - ((y + (r : ℤ) : ℤ) : ℂ)))
    (-I * ω₂ * (r : ℂ)) (-I * (ω₁ + ω₂))
  linear_combination (2 * s * g₁ * g₂) * hsign.symm

/-- Holonomy shift quasi-periodicity `γ_h(z, y + r; ω₁, ω₂) = (-1)^y * γ_h(z, y; ω₁, ω₂)`
whenever `z ∉ ℤ ω₁ + ℤ ω₂`. -/
theorem lensHyperbolicGamma_add_order_of_notMem_lattice {r : ℕ} (hr : r ≠ 0) {z ω₁ ω₂ : ℂ}
    (y : ℤ) (hω : (ω₁ / ω₂).im ≠ 0) (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    lensHyperbolicGamma r z (y + (r : ℤ)) ω₁ ω₂ =
      (-1 : ℂ) ^ y * lensHyperbolicGamma r z y ω₁ ω₂ :=
  lensHyperbolicGamma_add_order hr z y hω (exp_shift_ne_one_of_notMem_lattice hω hz y)

/-- Exact `r`-periodicity `γ_h(z, y + r; ω₁, ω₂) = γ_h(z, y; ω₁, ω₂)` for even holonomy `y`. -/
theorem lensHyperbolicGamma_add_order_of_even {r : ℕ} (hr : r ≠ 0) (z : ℂ) {y : ℤ}
    (hy : Even y) {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0)
    (hw : exp (2 * Real.pi * I * (z + ω₁ * (y : ℂ)) / (ω₁ + ω₂)) ≠ 1) :
    lensHyperbolicGamma r z (y + (r : ℤ)) ω₁ ω₂ = lensHyperbolicGamma r z y ω₁ ω₂ := by
  rw [lensHyperbolicGamma_add_order hr z y hω hw]
  obtain ⟨k, rfl⟩ := hy; rw [← two_mul, neg_one_zpow_two_mul, one_mul]

/-- Exact `r`-periodicity `γ_h(z, y + r; ω₁, ω₂) = γ_h(z, y; ω₁, ω₂)` for even holonomy `y`
whenever `z ∉ ℤ ω₁ + ℤ ω₂`. -/
theorem lensHyperbolicGamma_add_order_of_even_of_notMem_lattice {r : ℕ} (hr : r ≠ 0)
    {z ω₁ ω₂ : ℂ} {y : ℤ} (hy : Even y) (hω : (ω₁ / ω₂).im ≠ 0)
    (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    lensHyperbolicGamma r z (y + (r : ℤ)) ω₁ ω₂ = lensHyperbolicGamma r z y ω₁ ω₂ :=
  lensHyperbolicGamma_add_order_of_even hr z hy hω (exp_shift_ne_one_of_notMem_lattice hω hz y)

/-- Exact `2r`-periodicity `γ_h(z, y + 2r; ω₁, ω₂) = γ_h(z, y; ω₁, ω₂)` when `Even r`. -/
theorem lensHyperbolicGamma_add_two_mul_order_of_even {r : ℕ} (hr : r ≠ 0) (heven : Even r)
    (z : ℂ) (y : ℤ) {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0)
    (hw : ∀ k : ℤ, exp (2 * Real.pi * I * (z + ω₁ * (k : ℂ)) / (ω₁ + ω₂)) ≠ 1) :
    lensHyperbolicGamma r z (y + 2 * (r : ℤ)) ω₁ ω₂ = lensHyperbolicGamma r z y ω₁ ω₂ := by
  rw [show y + 2 * (r : ℤ) = (y + (r : ℤ)) + (r : ℤ) by ring,
    lensHyperbolicGamma_add_order hr z (y + (r : ℤ)) hω (hw _),
    lensHyperbolicGamma_add_order hr z y hω (hw _),
    ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  obtain ⟨k, rfl⟩ := heven; push_cast
  rw [show y + ((k : ℤ) + (k : ℤ)) + y = 2 * (y + (k : ℤ)) by ring, neg_one_zpow_two_mul, one_mul]

/-- General `4r`-periodicity `γ_h(z, y + 4r; ω₁, ω₂) = γ_h(z, y; ω₁, ω₂)` for arbitrary order
`r ≠ 0` and integer holonomy `y`. -/
theorem lensHyperbolicGamma_add_four_mul_order {r : ℕ} (hr : r ≠ 0) (z : ℂ) (y : ℤ)
    {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0)
    (hw : ∀ k : ℤ, exp (2 * Real.pi * I * (z + ω₁ * (k : ℂ)) / (ω₁ + ω₂)) ≠ 1) :
    lensHyperbolicGamma r z (y + 4 * (r : ℤ)) ω₁ ω₂ = lensHyperbolicGamma r z y ω₁ ω₂ := by
  have h2 (u : ℤ) : lensHyperbolicGamma r z (u + 2 * (r : ℤ)) ω₁ ω₂ =
      (-1 : ℂ) ^ (r : ℤ) * lensHyperbolicGamma r z u ω₁ ω₂ := by
    rw [show u + 2 * (r : ℤ) = (u + (r : ℤ)) + (r : ℤ) by ring,
      lensHyperbolicGamma_add_order hr z (u + (r : ℤ)) hω (hw _),
      lensHyperbolicGamma_add_order hr z u hω (hw _),
      ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show u + (r : ℤ) + u = 2 * u + (r : ℤ) by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_two_mul, one_mul]
  rw [show y + 4 * (r : ℤ) = (y + 2 * (r : ℤ)) + 2 * (r : ℤ) by ring, h2 (y + 2 * (r : ℤ)),
    h2 y, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul,
    neg_one_zpow_two_mul, one_mul]

/-- General `4r`-periodicity `γ_h(z, y + 4r; ω₁, ω₂) = γ_h(z, y; ω₁, ω₂)` whenever
`z ∉ ℤ ω₁ + ℤ ω₂`. -/
theorem lensHyperbolicGamma_add_four_mul_order_of_notMem_lattice {r : ℕ} (hr : r ≠ 0)
    {z ω₁ ω₂ : ℂ} (y : ℤ) (hω : (ω₁ / ω₂).im ≠ 0)
    (hz : ∀ a b : ℤ, z ≠ (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    lensHyperbolicGamma r z (y + 4 * (r : ℤ)) ω₁ ω₂ = lensHyperbolicGamma r z y ω₁ ω₂ :=
  lensHyperbolicGamma_add_four_mul_order hr z y hω (exp_shift_ne_one_of_notMem_lattice hω hz)

/-! ### Dual-sector asymptotics -/

/-- Primary-sector asymptotic limit of `PaperLib.Complex.lensHyperbolicGamma`: under `r ≠ 0`,
`(ω₁ / ω₂).im ≠ 0`, and `exp(2π i z(x) / d) → 0` for `d ∈ {ω₁ r, ω₂ r, ω₁ + ω₂}`,
`exp(π i / 2 * lensBernoulli22 r (z x) y ω₁ ω₂) * γ_h(z x, y; ω₁, ω₂) → 1`. -/
theorem tendsto_exp_lensBernoulli22_mul_lensHyperbolicGamma {α : Type*} {l : Filter α}
    {r : ℕ} (hr : r ≠ 0) {z : α → ℂ} (y : ℤ) {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0)
    (hz1 : Tendsto (fun x ↦ exp (2 * Real.pi * I * z x / (ω₁ * (r : ℂ)))) l (𝓝 0))
    (hz2 : Tendsto (fun x ↦ exp (2 * Real.pi * I * z x / (ω₂ * (r : ℂ)))) l (𝓝 0))
    (hz12 : Tendsto (fun x ↦ exp (2 * Real.pi * I * z x / (ω₁ + ω₂))) l (𝓝 0)) :
    Tendsto (fun x ↦ exp (Real.pi * I / 2 * lensBernoulli22 r (z x) y ω₁ ω₂) *
      lensHyperbolicGamma r (z x) y ω₁ ω₂) l (𝓝 1) := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_ne_zero hω
  have hadd := add_ne_zero_of_div_im_ne_zero hω
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have ht1 := tendsto_exp_bernoulliTwoTwo_mul_hyperbolicGammaSymm (first_param_im_ne_zero hr hω)
    (tendsto_exp_shift_zero_mul ω₁ (y : ℂ) h₁ hrC hz1)
    (tendsto_exp_shift_zero ω₁ (y : ℂ) hadd hz12)
  have ht2 := tendsto_exp_bernoulliTwoTwo_mul_hyperbolicGammaSymm (second_param_im_ne_zero hr hω)
    (tendsto_exp_shift_zero_mul ω₂ ((r : ℂ) - (y : ℂ)) h₂ hrC hz2)
    (tendsto_exp_shift_zero ω₂ ((r : ℂ) - (y : ℂ)) hadd hz12)
  have hprod := ht1.mul ht2
  rw [mul_one] at hprod
  refine hprod.congr fun x ↦ ?_
  simp only [lensBernoulli22_def, lensHyperbolicGamma_def, mul_add, exp_add]; ring

/-- Dual-sector asymptotic limit of `PaperLib.Complex.lensHyperbolicGamma`: under `r ≠ 0`,
`(ω₁ / ω₂).im ≠ 0`, and `exp(-2π i z(x) / d) → 0` for `d ∈ {ω₁ r, ω₂ r, ω₁ + ω₂}`,
`exp(-π i / 2 * lensBernoulli22 r (z x) y ω₁ ω₂) * γ_h(z x, y; ω₁, ω₂) → 1`. -/
theorem tendsto_exp_neg_lensBernoulli22_mul_lensHyperbolicGamma {α : Type*} {l : Filter α}
    {r : ℕ} (hr : r ≠ 0) {z : α → ℂ} (y : ℤ) {ω₁ ω₂ : ℂ} (hω : (ω₁ / ω₂).im ≠ 0)
    (hz1 : Tendsto (fun x ↦ exp (-2 * Real.pi * I * z x / (ω₁ * (r : ℂ)))) l (𝓝 0))
    (hz2 : Tendsto (fun x ↦ exp (-2 * Real.pi * I * z x / (ω₂ * (r : ℂ)))) l (𝓝 0))
    (hz12 : Tendsto (fun x ↦ exp (-2 * Real.pi * I * z x / (ω₁ + ω₂))) l (𝓝 0)) :
    Tendsto (fun x ↦ exp (-(Real.pi * I / 2) * lensBernoulli22 r (z x) y ω₁ ω₂) *
      lensHyperbolicGamma r (z x) y ω₁ ω₂) l (𝓝 1) := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_div_im_ne_zero hω
  have hadd := add_ne_zero_of_div_im_ne_zero hω
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have ht1 := tendsto_exp_neg_bernoulliTwoTwo_mul_hyperbolicGammaSymm
    (first_param_im_ne_zero hr hω)
    (tendsto_exp_shift_zero_mul ω₁ (y : ℂ) h₁ hrC hz1)
    (tendsto_exp_shift_zero ω₁ (y : ℂ) hadd hz12)
  have ht2 := tendsto_exp_neg_bernoulliTwoTwo_mul_hyperbolicGammaSymm
    (second_param_im_ne_zero hr hω)
    (tendsto_exp_shift_zero_mul ω₂ ((r : ℂ) - (y : ℂ)) h₂ hrC hz2)
    (tendsto_exp_shift_zero ω₂ ((r : ℂ) - (y : ℂ)) hadd hz12)
  have hprod := ht1.mul ht2
  rw [mul_one] at hprod
  refine hprod.congr fun x ↦ ?_
  simp only [lensBernoulli22_def, lensHyperbolicGamma_def, mul_add, exp_add]; ring

/-! ### Non-vacuity examples -/

private lemma half_notMem_I_one_lattice : ∀ a b : ℤ, (1 / 2 : ℂ) ≠ (a : ℂ) * I + (b : ℂ) * 1 := by
  intro a b h
  have hre := congrArg Complex.re h
  simp only [div_ofNat_re, one_re, add_re, mul_re, intCast_re, I_re, mul_zero, intCast_im,
    I_im, mul_one, sub_self, zero_add] at hre
  have h2 : (2 * b : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * b : ℤ) : ℝ) = 1)
  omega

-- Concrete non-vacuity check: `γ_h(1/2, 0; i, 1) ≠ 0` at `r = 1`.
example : lensHyperbolicGamma 1 (1 / 2 : ℂ) 0 I 1 ≠ 0 :=
  lensHyperbolicGamma_ne_zero_of_notMem_lattice one_ne_zero (by simp) half_notMem_I_one_lattice

-- Concrete non-vacuity check: `γ_h(1/2, 0; i, 1) * γ_h(i + 1 - 1/2, 1; i, 1) = 1` at `r = 1`.
example :
    lensHyperbolicGamma 1 (1 / 2 : ℂ) 0 I 1 *
      lensHyperbolicGamma 1 (I + 1 - 1 / 2) 1 I 1 = 1 := by
  simpa using lensHyperbolicGamma_reflect_of_notMem_lattice (r := 1) (y := 0) one_ne_zero
    (by simp : (I / (1 : ℂ)).im ≠ 0) half_notMem_I_one_lattice

/-! ### Unrefereed preprint lens hyperbolic hypergeometric integral hypotheses -/

/-- The `SU(2)` (`N_f = 4`) lens hyperbolic hypergeometric integral identity on `S_b^3 / ℤ_r`,
stated as a `Prop` hypothesis following the unrefereed preprint of Mullahasanoglu and Taş (2021),
`arXiv:2112.15161`. -/
def LensSU2Nf4IntegralHypothesis (r : ℕ) (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) : Prop :=
  (1 / (2 * (r : ℂ) * (-ω₁ * ω₂) ^ (1 / 2 : ℂ))) * ∑ y ∈ lensHolonomyRange r,
      ∫ z : ℝ, (∏ i : Fin 4, lensHyperbolicGamma r (a i + (z : ℂ)) (u i + y) ω₁ ω₂ *
          lensHyperbolicGamma r (a i - (z : ℂ)) (u i - y) ω₁ ω₂) /
        lensHyperbolicGammaPM r (2 * (z : ℂ)) (2 * y) ω₁ ω₂ =
    lensHyperbolicGamma r (ω₁ + ω₂ - ∑ i : Fin 4, a i) (-∑ i : Fin 4, u i) ω₁ ω₂ *
      (lensHyperbolicGamma r (a 0 + a 1) (u 0 + u 1) ω₁ ω₂ *
        lensHyperbolicGamma r (a 0 + a 2) (u 0 + u 2) ω₁ ω₂ *
        lensHyperbolicGamma r (a 0 + a 3) (u 0 + u 3) ω₁ ω₂ *
        lensHyperbolicGamma r (a 1 + a 2) (u 1 + u 2) ω₁ ω₂ *
        lensHyperbolicGamma r (a 1 + a 3) (u 1 + u 3) ω₁ ω₂ *
        lensHyperbolicGamma r (a 2 + a 3) (u 2 + u 3) ω₁ ω₂)

/-- Definitional unfolding of `PaperLib.Complex.LensSU2Nf4IntegralHypothesis`. -/
theorem lensSU2Nf4IntegralHypothesis_def (r : ℕ) (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    LensSU2Nf4IntegralHypothesis r ω₁ ω₂ a u =
      ((1 / (2 * (r : ℂ) * (-ω₁ * ω₂) ^ (1 / 2 : ℂ))) * ∑ y ∈ lensHolonomyRange r,
          ∫ z : ℝ, (∏ i : Fin 4, lensHyperbolicGamma r (a i + (z : ℂ)) (u i + y) ω₁ ω₂ *
              lensHyperbolicGamma r (a i - (z : ℂ)) (u i - y) ω₁ ω₂) /
            lensHyperbolicGammaPM r (2 * (z : ℂ)) (2 * y) ω₁ ω₂ =
        lensHyperbolicGamma r (ω₁ + ω₂ - ∑ i : Fin 4, a i) (-∑ i : Fin 4, u i) ω₁ ω₂ *
          (lensHyperbolicGamma r (a 0 + a 1) (u 0 + u 1) ω₁ ω₂ *
            lensHyperbolicGamma r (a 0 + a 2) (u 0 + u 2) ω₁ ω₂ *
            lensHyperbolicGamma r (a 0 + a 3) (u 0 + u 3) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + a 2) (u 1 + u 2) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + a 3) (u 1 + u 3) ω₁ ω₂ *
            lensHyperbolicGamma r (a 2 + a 3) (u 2 + u 3) ω₁ ω₂)) := by
  unfold LensSU2Nf4IntegralHypothesis; rfl

/-- Logical equivalence unfolding of `PaperLib.Complex.LensSU2Nf4IntegralHypothesis`. -/
theorem lensSU2Nf4IntegralHypothesis_iff (r : ℕ) (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    LensSU2Nf4IntegralHypothesis r ω₁ ω₂ a u ↔
      (1 / (2 * (r : ℂ) * (-ω₁ * ω₂) ^ (1 / 2 : ℂ))) * ∑ y ∈ lensHolonomyRange r,
          ∫ z : ℝ, (∏ i : Fin 4, lensHyperbolicGamma r (a i + (z : ℂ)) (u i + y) ω₁ ω₂ *
              lensHyperbolicGamma r (a i - (z : ℂ)) (u i - y) ω₁ ω₂) /
            lensHyperbolicGammaPM r (2 * (z : ℂ)) (2 * y) ω₁ ω₂ =
        lensHyperbolicGamma r (ω₁ + ω₂ - ∑ i : Fin 4, a i) (-∑ i : Fin 4, u i) ω₁ ω₂ *
          (lensHyperbolicGamma r (a 0 + a 1) (u 0 + u 1) ω₁ ω₂ *
            lensHyperbolicGamma r (a 0 + a 2) (u 0 + u 2) ω₁ ω₂ *
            lensHyperbolicGamma r (a 0 + a 3) (u 0 + u 3) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + a 2) (u 1 + u 2) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + a 3) (u 1 + u 3) ω₁ ω₂ *
            lensHyperbolicGamma r (a 2 + a 3) (u 2 + u 3) ω₁ ω₂) := by
  rw [lensSU2Nf4IntegralHypothesis_def]

/-- The `U(1)` lens hyperbolic hypergeometric integral identity on `S_b^3 / ℤ_r`, stated as a
`Prop` hypothesis following the unrefereed preprint of Bağ, Ergeç, and Gahramanov (2022),
`arXiv:2212.06110`. -/
def LensU1IntegralHypothesis (r : ℕ) (ω₁ ω₂ : ℂ) (a b : Fin 2 → ℂ) (u v : Fin 2 → ℤ) : Prop :=
  (1 / ((r : ℂ) * (-ω₁ * ω₂) ^ (1 / 2 : ℂ))) * ∑ y ∈ lensHolonomyRange r, ∫ z : ℝ, ∏ i : Fin 2,
      exp (Real.pi * I *
        ((z : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (a i - (z : ℂ)) (u i - y) ω₁ ω₂ *
        exp (Real.pi * I *
          ((z : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ))) *
        lensHyperbolicGamma r (b i + (z : ℂ)) (v i + y) ω₁ ω₂ =
    lensHyperbolicGamma r (ω₁ + ω₂ - ∑ i : Fin 2, (a i + b i))
        ((r : ℤ) - ∑ i : Fin 2, (u i + v i)) ω₁ ω₂ *
      (lensHyperbolicGamma r (a 0 + b 0) (u 0 + v 0) ω₁ ω₂ *
        lensHyperbolicGamma r (a 0 + b 1) (u 0 + v 1) ω₁ ω₂ *
        lensHyperbolicGamma r (a 1 + b 0) (u 1 + v 0) ω₁ ω₂ *
        lensHyperbolicGamma r (a 1 + b 1) (u 1 + v 1) ω₁ ω₂) *
      exp (Real.pi * I / 2 *
        (((a 0 + b 0) * (a 1 - b 1) + (a 1 + b 1) * (a 0 - b 0)) / (ω₁ * ω₂ * (r : ℂ)) +
          (((u 0 + v 0) * (u 1 - v 1) + (u 1 + v 1) * (u 0 - v 0) : ℤ) : ℂ) / (r : ℂ)))

/-- Definitional unfolding of `PaperLib.Complex.LensU1IntegralHypothesis`. -/
theorem lensU1IntegralHypothesis_def (r : ℕ) (ω₁ ω₂ : ℂ) (a b : Fin 2 → ℂ) (u v : Fin 2 → ℤ) :
    LensU1IntegralHypothesis r ω₁ ω₂ a b u v =
      ((1 / ((r : ℂ) * (-ω₁ * ω₂) ^ (1 / 2 : ℂ))) * ∑ y ∈ lensHolonomyRange r, ∫ z : ℝ,
        ∏ i : Fin 2,
          exp (Real.pi * I *
              ((z : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (a i - (z : ℂ)) (u i - y) ω₁ ω₂ *
            exp (Real.pi * I *
              ((z : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (b i + (z : ℂ)) (v i + y) ω₁ ω₂ =
        lensHyperbolicGamma r (ω₁ + ω₂ - ∑ i : Fin 2, (a i + b i))
            ((r : ℤ) - ∑ i : Fin 2, (u i + v i)) ω₁ ω₂ *
          (lensHyperbolicGamma r (a 0 + b 0) (u 0 + v 0) ω₁ ω₂ *
            lensHyperbolicGamma r (a 0 + b 1) (u 0 + v 1) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + b 0) (u 1 + v 0) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + b 1) (u 1 + v 1) ω₁ ω₂) *
          exp (Real.pi * I / 2 *
            (((a 0 + b 0) * (a 1 - b 1) + (a 1 + b 1) * (a 0 - b 0)) / (ω₁ * ω₂ * (r : ℂ)) +
              (((u 0 + v 0) * (u 1 - v 1) + (u 1 + v 1) * (u 0 - v 0) : ℤ) : ℂ) / (r : ℂ)))) := by
  unfold LensU1IntegralHypothesis; rfl

/-- Logical equivalence unfolding of `PaperLib.Complex.LensU1IntegralHypothesis`. -/
theorem lensU1IntegralHypothesis_iff (r : ℕ) (ω₁ ω₂ : ℂ) (a b : Fin 2 → ℂ) (u v : Fin 2 → ℤ) :
    LensU1IntegralHypothesis r ω₁ ω₂ a b u v ↔
      (1 / ((r : ℂ) * (-ω₁ * ω₂) ^ (1 / 2 : ℂ))) * ∑ y ∈ lensHolonomyRange r, ∫ z : ℝ,
        ∏ i : Fin 2,
          exp (Real.pi * I *
              ((z : ℂ) * a i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (u i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (a i - (z : ℂ)) (u i - y) ω₁ ω₂ *
            exp (Real.pi * I *
              ((z : ℂ) * b i / (ω₁ * ω₂ * (r : ℂ)) + (y : ℂ) * (v i : ℂ) / (r : ℂ))) *
            lensHyperbolicGamma r (b i + (z : ℂ)) (v i + y) ω₁ ω₂ =
        lensHyperbolicGamma r (ω₁ + ω₂ - ∑ i : Fin 2, (a i + b i))
            ((r : ℤ) - ∑ i : Fin 2, (u i + v i)) ω₁ ω₂ *
          (lensHyperbolicGamma r (a 0 + b 0) (u 0 + v 0) ω₁ ω₂ *
            lensHyperbolicGamma r (a 0 + b 1) (u 0 + v 1) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + b 0) (u 1 + v 0) ω₁ ω₂ *
            lensHyperbolicGamma r (a 1 + b 1) (u 1 + v 1) ω₁ ω₂) *
          exp (Real.pi * I / 2 *
            (((a 0 + b 0) * (a 1 - b 1) + (a 1 + b 1) * (a 0 - b 0)) / (ω₁ * ω₂ * (r : ℂ)) +
              (((u 0 + v 0) * (u 1 - v 1) + (u 1 + v 1) * (u 0 - v 0) : ℤ) : ℂ) / (r : ℂ))) := by
  rw [lensU1IntegralHypothesis_def]

end PaperLib.Complex
