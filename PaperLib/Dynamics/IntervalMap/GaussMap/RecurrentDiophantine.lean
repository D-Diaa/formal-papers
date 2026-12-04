module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Distance to the Nearest Integer, Diophantine Conditions, and Gauss-Map Recurrence

Develops the nearest-integer distance `intDist x = |x - round x|`, trigonometric small-divisor
bounds on `‖Complex.exp (2 * Real.pi * x * Complex.I) ∓ 1‖`, classical, half-shifted, and dual
Diophantine conditions (`IsDiophantineDC`, `IsHalfShiftedDC`, `IsDualDC`), and their Gauss-map
recurrent counterparts (`IsRecurrentDC`, `IsHalfShiftedRDC`, `IsDualRDC`) under
`GenContFract.gaussMap^[n] (Int.fract α)`, under standard Lean axioms.

## Main declarations

- `intDist`, `intDist_def`, `intDist_nonneg`, `intDist_le_half`, `intDist_neg`,
  `intDist_add_int`, `intDist_sub_int`, `intDist_intCast`, `intDist_le_abs_sub`, `intDist_eq_sInf`,
  `intDist_two_mul`, `four_mul_intDist_le_norm_cexp_sub_one`,
  `four_mul_intDist_sub_half_le_norm_cexp_add_one`.
- `IsDiophantineDC`, `IsHalfShiftedDC`, `IsDualDC`, `isDualDC_iff_two_mul`,
  `IsDiophantineDC.two_mul`.
- `IsRecurrentDC`, `IsHalfShiftedRDC`, `IsDualRDC`, `IsDualRDC.isRecurrentDC`,
  `IsDualRDC.isHalfShiftedRDC`, `IsDualRDC.two_mul_isDiophantineDC_frequently`,
  `IsRecurrentDC.shift`, `IsDualRDC.shift`.
- `isDiophantineDC_sqrt_two`, `isRecurrentDC_sqrt_two`, `isDualRDC_sqrt_two`,
  `not_isDiophantineDC_half`, `isHalfShiftedDC_one_third`, `not_isDiophantineDC_two_thirds`.
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Distance to the Nearest Integer and Small-Divisor Bounds -/

section NearestIntegerDistance

/-- Distance `|x - round x|` from a real number `x` to the nearest integer. -/
noncomputable def intDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem intDist_def (x : ℝ) : intDist x = |x - (round x : ℝ)| := by rfl

@[simp, grind .]
theorem intDist_nonneg (x : ℝ) : 0 ≤ intDist x := abs_nonneg _

/-- `intDist x` is bounded above by `1 / 2`. -/
theorem intDist_le_half (x : ℝ) : intDist x ≤ 1 / 2 := abs_sub_round x

@[simp, grind =]
theorem intDist_neg (x : ℝ) : intDist (-x) = intDist x := by
  have hle : ∀ y : ℝ, intDist (-y) ≤ intDist y := fun y ↦ by
    rw [intDist_def, intDist_def]
    calc |-y - (round (-y) : ℝ)| ≤ |-y - ((-round y : ℤ) : ℝ)| := round_le (-y) (-round y)
      _ = |-(y - (round y : ℝ))| := by push_cast; ring_nf
      _ = |y - (round y : ℝ)| := abs_neg _
  exact le_antisymm (hle x) (by simpa using hle (-x))

@[simp, grind =]
theorem intDist_add_int (x : ℝ) (m : ℤ) : intDist (x + m) = intDist x := by
  rw [intDist_def, intDist_def, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

@[simp, grind =]
theorem intDist_sub_int (x : ℝ) (m : ℤ) : intDist (x - m) = intDist x := by
  rw [intDist_def, intDist_def, round_sub_intCast, Int.cast_sub, sub_sub_sub_cancel_right]

@[simp, grind =]
theorem intDist_intCast (m : ℤ) : intDist m = 0 := by
  rw [intDist_def, round_intCast, sub_self, abs_zero]

@[simp, grind =]
theorem intDist_zero : intDist 0 = 0 := by simpa using intDist_intCast 0

/-- `intDist` is invariant under taking fractional parts. -/
theorem intDist_fract (x : ℝ) : intDist (Int.fract x) = intDist x := by
  rw [Int.fract, intDist_sub_int]

private lemma intDist_add_half (x : ℝ) : intDist (x + 1 / 2) = intDist (x - 1 / 2) := by
  rw [show x + 1 / 2 = x - 1 / 2 + (1 : ℤ) by push_cast; ring, intDist_add_int]

/-- `intDist x` is bounded above by `|x - m|` for every `m : ℤ`. -/
theorem intDist_le_abs_sub (x : ℝ) (m : ℤ) : intDist x ≤ |x - m| := round_le x m

/-- Infimum characterization `intDist x = inf_{m : ℤ} |x - m|`. -/
theorem intDist_eq_sInf (x : ℝ) : intDist x = sInf (Set.range fun m : ℤ ↦ |x - m|) := by
  refine le_antisymm ?_ (csInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ ⟨round x, rfl⟩)
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact intDist_le_abs_sub x m)

/-- `intDist x = 0` holds if and only if `x` is an integer. -/
theorem intDist_eq_zero_iff {x : ℝ} : intDist x = 0 ↔ ∃ m : ℤ, x = m := by
  refine ⟨fun h ↦ ⟨round x, by rwa [intDist_def, abs_eq_zero, sub_eq_zero] at h⟩, ?_⟩
  rintro ⟨m, rfl⟩; exact intDist_intCast m

/-- Exact doubling formula `intDist (2 * x) = 2 * min (intDist x) (intDist (x - 1 / 2))`. -/
theorem intDist_two_mul (x : ℝ) :
    intDist (2 * x) = 2 * min (intDist x) (intDist (x - 1 / 2)) := by
  have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg zero_le_two
  refine le_antisymm ?_ ?_
  · rw [mul_min_of_nonneg _ _ zero_le_two, le_min_iff]
    refine ⟨(intDist_le_abs_sub _ (2 * round x)).trans_eq ?_,
      (intDist_le_abs_sub _ (2 * round (x - 1 / 2) + 1)).trans_eq ?_⟩
    · rw [show 2 * x - ((2 * round x : ℤ) : ℝ) = 2 * (x - (round x : ℝ)) by push_cast; ring,
        abs_mul, h2, intDist_def]
    · rw [show 2 * x - ((2 * round (x - 1 / 2) + 1 : ℤ) : ℝ) =
        2 * ((x - 1 / 2) - (round (x - 1 / 2) : ℝ)) by push_cast; ring,
        abs_mul, h2, intDist_def]
  · rcases (round (2 * x)).even_or_odd with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine (mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (intDist_le_abs_sub x m)) zero_le_two).trans_eq ?_
      rw [show (2 : ℝ) * |x - m| = |2 * (x - m)| by rw [abs_mul, h2],
        show (2 : ℝ) * (x - m) = 2 * x - ((m + m : ℤ) : ℝ) by push_cast; ring,
        ← hm, intDist_def]
    · refine (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (intDist_le_abs_sub (x - 1 / 2) m)) zero_le_two).trans_eq ?_
      rw [show (2 : ℝ) * |x - 1 / 2 - m| = |2 * (x - 1 / 2 - m)| by rw [abs_mul, h2],
        show (2 : ℝ) * (x - 1 / 2 - m) = 2 * x - ((2 * m + 1 : ℤ) : ℝ) by push_cast; ring,
        ← hm, intDist_def]

/-- Exact chord length `‖Complex.exp (2 * π * x * I) - 1‖ = 2 * |Real.sin (π * x)|`. -/
theorem norm_cexp_two_pi_mul_sub_one (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  let t : ℝ := Real.pi * x
  have hfac : Complex.exp (2 * Real.pi * x * Complex.I) - 1 =
      Complex.exp ((t : ℂ) * Complex.I) *
        (Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-(t : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show (t : ℂ) * Complex.I + (t : ℂ) * Complex.I = (2 : ℂ) * Real.pi * x * Complex.I by
        simp [t]; ring,
      show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have hsin : Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-(t : ℂ) * Complex.I) =
      ((2 * Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I,
      show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg zero_le_two]

/-- Lower bound `4 * intDist x ≤ ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖`. -/
theorem four_mul_intDist_le_norm_cexp_sub_one (x : ℝ) :
    4 * intDist x ≤ ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ := by
  rw [norm_cexp_two_pi_mul_sub_one]
  let u : ℝ := x - (round x : ℝ)
  have hu_abs : |u| = intDist x := rfl
  have hpiu : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg Real.pi_nonneg, hu_abs]
    linarith [mul_le_mul_of_nonneg_left (intDist_le_half x) Real.pi_nonneg]
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * u)| := by
    rw [show Real.pi * x = Real.pi * u + (round x : ℤ) * Real.pi by simp [u]; ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsin_bd : 2 * intDist x ≤ |Real.sin (Real.pi * u)| := by
    have h := Real.mul_abs_le_abs_sin hpiu
    rw [abs_mul, abs_of_nonneg Real.pi_nonneg, hu_abs] at h
    have hcancel : 2 / Real.pi * (Real.pi * intDist x) = 2 * intDist x := by
      field_simp [Real.pi_ne_zero]
    linarith
  rw [hsin_eq]; linarith

/-- Lower bound `4 * intDist (x - 1 / 2) ≤ ‖Complex.exp (2 * Real.pi * x * Complex.I) + 1‖`. -/
theorem four_mul_intDist_sub_half_le_norm_cexp_add_one (x : ℝ) :
    4 * intDist (x - 1 / 2) ≤ ‖Complex.exp (2 * Real.pi * x * Complex.I) + 1‖ := by
  have hsplit : (2 : ℂ) * Real.pi * x * Complex.I =
      2 * Real.pi * ((x - 1 / 2 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
    show -Complex.exp (2 * Real.pi * ((x - 1 / 2 : ℝ) : ℂ) * Complex.I) + 1 =
      -(Complex.exp (2 * Real.pi * ((x - 1 / 2 : ℝ) : ℂ) * Complex.I) - 1) by ring, norm_neg]
  exact four_mul_intDist_le_norm_cexp_sub_one (x - 1 / 2)

end NearestIntegerDistance

/-! ### 2. Classical, Half-Shifted, and Dual Diophantine Conditions -/

section DiophantineConditions

private lemma rpow_mono_bound {γ γ' τ τ' : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ γ') (hτ : τ ≤ τ')
    {k : ℤ} (hk : k ≠ 0) : γ'⁻¹ * |(k : ℝ)| ^ (-τ') ≤ γ⁻¹ * |(k : ℝ)| ^ (-τ) := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  exact mul_le_mul (inv_anti₀ hγ0 hγ) (Real.rpow_le_rpow_of_exponent_le hk1 (neg_le_neg hτ))
    (Real.rpow_nonneg (abs_nonneg _) _) (inv_nonneg.mpr hγ0.le)

/-- Classical Diophantine condition `DC(γ, τ)`: `0 < γ`, `1 ≤ τ`, and
`γ⁻¹ * |k| ^ (-τ) ≤ intDist (k * α)` for every nonzero `k : ℤ`. -/
def IsDiophantineDC (γ τ α : ℝ) : Prop :=
  0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ intDist (k * α)

theorem isDiophantineDC_def (γ τ α : ℝ) :
    IsDiophantineDC γ τ α =
      (0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ intDist (k * α)) := by rfl

@[grind =]
theorem isDiophantineDC_iff {γ τ α : ℝ} :
    IsDiophantineDC γ τ α ↔
      0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ intDist (k * α) := Iff.rfl

/-- Monotonicity of `IsDiophantineDC` in `γ` and `τ`. -/
theorem IsDiophantineDC.mono {γ γ' τ τ' α : ℝ} (hγ : γ ≤ γ') (hτ : τ ≤ τ')
    (h : IsDiophantineDC γ τ α) : IsDiophantineDC γ' τ' α := by
  rw [isDiophantineDC_iff] at h ⊢
  exact ⟨lt_of_lt_of_le h.1 hγ, h.2.1.trans hτ,
    fun k hk ↦ (rpow_mono_bound h.1 hγ hτ hk).trans (h.2.2 k hk)⟩

/-- `IsDiophantineDC` is invariant under negation of `α`. -/
theorem isDiophantineDC_neg {γ τ α : ℝ} : IsDiophantineDC γ τ (-α) ↔ IsDiophantineDC γ τ α := by
  simp only [isDiophantineDC_iff, mul_neg, intDist_neg]

/-- `IsDiophantineDC` is invariant under integer shifts `α + (m : ℤ)`. -/
theorem isDiophantineDC_add_int {γ τ α : ℝ} (m : ℤ) :
    IsDiophantineDC γ τ (α + m) ↔ IsDiophantineDC γ τ α := by
  have heq : ∀ k : ℤ, intDist ((k : ℝ) * (α + m)) = intDist (k * α) := fun k ↦ by
    rw [mul_add, ← Int.cast_mul, intDist_add_int]
  simp only [isDiophantineDC_iff, heq]

/-- `IsDiophantineDC` is invariant under subtracting an integer `α - (m : ℤ)`. -/
theorem isDiophantineDC_sub_int {γ τ α : ℝ} (m : ℤ) :
    IsDiophantineDC γ τ (α - m) ↔ IsDiophantineDC γ τ α := by
  rw [show α - (m : ℝ) = α + ((-m : ℤ) : ℝ) by push_cast; ring, isDiophantineDC_add_int]

/-- `IsDiophantineDC` is invariant under taking fractional parts. -/
theorem isDiophantineDC_fract {γ τ α : ℝ} :
    IsDiophantineDC γ τ (Int.fract α) ↔ IsDiophantineDC γ τ α := by
  rw [Int.fract, isDiophantineDC_sub_int]

/-- Every real number satisfying `IsDiophantineDC γ τ α` is irrational. -/
theorem IsDiophantineDC.irrational {γ τ α : ℝ} (h : IsDiophantineDC γ τ α) : Irrational α := by
  rw [isDiophantineDC_iff] at h; rintro ⟨r, hr⟩
  have hq0 : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  have hbd := h.2.2 (r.den : ℤ) hq0
  have hpos : 0 < γ⁻¹ * |((r.den : ℤ) : ℝ)| ^ (-τ) :=
    mul_pos (inv_pos.mpr h.1) (Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast hq0)) _)
  have hmul : ((r.den : ℤ) : ℝ) * α = (r.num : ℤ) := by
    rw [← hr, mul_comm]; push_cast; exact_mod_cast Rat.mul_den_eq_num r
  rw [hmul, intDist_intCast] at hbd; linarith

/-- Half-shifted Diophantine condition `DC_{1/2}(γ, τ)`: `0 < γ`, `1 ≤ τ`, and
`γ⁻¹ * |k| ^ (-τ) ≤ intDist (k * α - 1 / 2)` for every nonzero `k : ℤ`. -/
def IsHalfShiftedDC (γ τ α : ℝ) : Prop :=
  0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ intDist (k * α - 1 / 2)

theorem isHalfShiftedDC_def (γ τ α : ℝ) :
    IsHalfShiftedDC γ τ α =
      (0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ intDist (k * α - 1 / 2)) := by
  rfl

@[grind =]
theorem isHalfShiftedDC_iff {γ τ α : ℝ} :
    IsHalfShiftedDC γ τ α ↔
      0 < γ ∧ 1 ≤ τ ∧ ∀ k : ℤ, k ≠ 0 → γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ intDist (k * α - 1 / 2) :=
  Iff.rfl

/-- Monotonicity of `IsHalfShiftedDC` in `γ` and `τ`. -/
theorem IsHalfShiftedDC.mono {γ γ' τ τ' α : ℝ} (hγ : γ ≤ γ') (hτ : τ ≤ τ')
    (h : IsHalfShiftedDC γ τ α) : IsHalfShiftedDC γ' τ' α := by
  rw [isHalfShiftedDC_iff] at h ⊢
  exact ⟨lt_of_lt_of_le h.1 hγ, h.2.1.trans hτ,
    fun k hk ↦ (rpow_mono_bound h.1 hγ hτ hk).trans (h.2.2 k hk)⟩

/-- `IsHalfShiftedDC` is invariant under negation of `α`. -/
theorem isHalfShiftedDC_neg {γ τ α : ℝ} :
    IsHalfShiftedDC γ τ (-α) ↔ IsHalfShiftedDC γ τ α := by
  have heq : ∀ k : ℤ, intDist ((k : ℝ) * (-α) - 1 / 2) = intDist (k * α - 1 / 2) := fun k ↦ by
    rw [show (k : ℝ) * (-α) - 1 / 2 = -(k * α + 1 / 2) by ring, intDist_neg, intDist_add_half]
  simp only [isHalfShiftedDC_iff, heq]

/-- `IsHalfShiftedDC` is invariant under integer shifts `α + (m : ℤ)`. -/
theorem isHalfShiftedDC_add_int {γ τ α : ℝ} (m : ℤ) :
    IsHalfShiftedDC γ τ (α + m) ↔ IsHalfShiftedDC γ τ α := by
  have heq : ∀ k : ℤ, intDist ((k : ℝ) * (α + m) - 1 / 2) = intDist (k * α - 1 / 2) := fun k ↦ by
    rw [show (k : ℝ) * (α + m) - 1 / 2 = (k * α - 1 / 2) + ((k * m : ℤ) : ℝ) by
      push_cast; ring, intDist_add_int]
  simp only [isHalfShiftedDC_iff, heq]

/-- `IsHalfShiftedDC` is invariant under subtracting an integer `α - (m : ℤ)`. -/
theorem isHalfShiftedDC_sub_int {γ τ α : ℝ} (m : ℤ) :
    IsHalfShiftedDC γ τ (α - m) ↔ IsHalfShiftedDC γ τ α := by
  rw [show α - (m : ℝ) = α + ((-m : ℤ) : ℝ) by push_cast; ring, isHalfShiftedDC_add_int]

/-- `IsHalfShiftedDC` is invariant under taking fractional parts. -/
theorem isHalfShiftedDC_fract {γ τ α : ℝ} :
    IsHalfShiftedDC γ τ (Int.fract α) ↔ IsHalfShiftedDC γ τ α := by
  rw [Int.fract, isHalfShiftedDC_sub_int]

/-- Dual Diophantine condition combining `IsDiophantineDC γ τ α` and `IsHalfShiftedDC γ τ α`. -/
def IsDualDC (γ τ α : ℝ) : Prop := IsDiophantineDC γ τ α ∧ IsHalfShiftedDC γ τ α

theorem isDualDC_def (γ τ α : ℝ) :
    IsDualDC γ τ α = (IsDiophantineDC γ τ α ∧ IsHalfShiftedDC γ τ α) := by rfl

@[simp, grind =]
theorem isDualDC_iff {γ τ α : ℝ} :
    IsDualDC γ τ α ↔ IsDiophantineDC γ τ α ∧ IsHalfShiftedDC γ τ α := Iff.rfl

/-- Monotonicity of `IsDualDC` in `γ` and `τ`. -/
theorem IsDualDC.mono {γ γ' τ τ' α : ℝ} (hγ : γ ≤ γ') (hτ : τ ≤ τ') (h : IsDualDC γ τ α) :
    IsDualDC γ' τ' α := ⟨h.1.mono hγ hτ, h.2.mono hγ hτ⟩

/-- `IsDualDC` is invariant under negation of `α`. -/
theorem isDualDC_neg {γ τ α : ℝ} : IsDualDC γ τ (-α) ↔ IsDualDC γ τ α := by
  rw [isDualDC_iff, isDualDC_iff, isDiophantineDC_neg, isHalfShiftedDC_neg]

/-- `IsDualDC` is invariant under integer shifts `α + (m : ℤ)`. -/
theorem isDualDC_add_int {γ τ α : ℝ} (m : ℤ) : IsDualDC γ τ (α + m) ↔ IsDualDC γ τ α := by
  rw [isDualDC_iff, isDualDC_iff, isDiophantineDC_add_int, isHalfShiftedDC_add_int]

/-- `IsDualDC` is invariant under subtracting an integer `α - (m : ℤ)`. -/
theorem isDualDC_sub_int {γ τ α : ℝ} (m : ℤ) : IsDualDC γ τ (α - m) ↔ IsDualDC γ τ α := by
  rw [isDualDC_iff, isDualDC_iff, isDiophantineDC_sub_int, isHalfShiftedDC_sub_int]

/-- `IsDualDC` is invariant under taking fractional parts. -/
theorem isDualDC_fract {γ τ α : ℝ} : IsDualDC γ τ (Int.fract α) ↔ IsDualDC γ τ α := by
  rw [isDualDC_iff, isDualDC_iff, isDiophantineDC_fract, isHalfShiftedDC_fract]

/-- Every real number satisfying `IsDualDC γ τ α` is irrational. -/
theorem IsDualDC.irrational {γ τ α : ℝ} (h : IsDualDC γ τ α) : Irrational α := h.1.irrational

/-- Equivalence between `IsDualDC γ τ α` and `IsDiophantineDC (γ / 2) τ (2 * α)`. -/
theorem isDualDC_iff_two_mul {γ τ α : ℝ} (hγ : 0 < γ) (hτ : 1 ≤ τ) :
    IsDualDC γ τ α ↔ IsDiophantineDC (γ / 2) τ (2 * α) := by
  rw [isDualDC_iff, isDiophantineDC_iff, isHalfShiftedDC_iff, isDiophantineDC_iff]
  constructor
  · rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
    refine ⟨half_pos hγ, hτ, fun k hk ↦ ?_⟩
    rw [show (k : ℝ) * (2 * α) = 2 * ((k : ℝ) * α) by ring, intDist_two_mul,
      show (γ / 2)⁻¹ * |(k : ℝ)| ^ (-τ) = 2 * (γ⁻¹ * |(k : ℝ)| ^ (-τ)) by ring]
    exact mul_le_mul_of_nonneg_left (le_min (h1 k hk) (h2 k hk)) zero_le_two
  · rintro ⟨_, _, h⟩
    have hbd : ∀ k : ℤ, k ≠ 0 →
        γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ min (intDist (k * α)) (intDist (k * α - 1 / 2)) := by
      intro k hk; have hk2 := h k hk
      rw [show (k : ℝ) * (2 * α) = 2 * ((k : ℝ) * α) by ring, intDist_two_mul,
        show (γ / 2)⁻¹ * |(k : ℝ)| ^ (-τ) = 2 * (γ⁻¹ * |(k : ℝ)| ^ (-τ)) by ring] at hk2
      linarith
    exact ⟨⟨hγ, hτ, fun k hk ↦ (hbd k hk).trans (min_le_left _ _)⟩,
      ⟨hγ, hτ, fun k hk ↦ (hbd k hk).trans (min_le_right _ _)⟩⟩

/-- Frequency doubling preserves `IsDiophantineDC` with constant `2 ^ τ * γ`. -/
theorem IsDiophantineDC.two_mul {γ τ α : ℝ} (h : IsDiophantineDC γ τ α) :
    IsDiophantineDC (2 ^ τ * γ) τ (2 * α) := by
  rw [isDiophantineDC_iff] at h ⊢
  refine ⟨mul_pos (Real.rpow_pos_of_pos zero_lt_two τ) h.1, h.2.1, fun k hk ↦ ?_⟩
  have hbd := h.2.2 (2 * k) (by omega)
  have habs : |((2 * k : ℤ) : ℝ)| ^ (-τ) = (2 ^ τ)⁻¹ * |(k : ℝ)| ^ (-τ) := by
    push_cast
    rw [abs_mul, abs_of_nonneg zero_le_two, Real.mul_rpow zero_le_two (abs_nonneg _),
      Real.rpow_neg zero_le_two]
  rw [habs] at hbd
  rw [show (2 ^ τ * γ)⁻¹ * |(k : ℝ)| ^ (-τ) = γ⁻¹ * ((2 ^ τ)⁻¹ * |(k : ℝ)| ^ (-τ)) by
    rw [mul_inv]; ring,
    show (k : ℝ) * (2 * α) = ((2 * k : ℤ) : ℝ) * α by push_cast; ring]
  exact hbd

/-- Every `IsDiophantineDC γ τ α` implies `IsDualDC (2 ^ (τ + 1) * γ) τ α`. -/
theorem IsDiophantineDC.isDualDC {γ τ α : ℝ} (h : IsDiophantineDC γ τ α) :
    IsDualDC (2 ^ (τ + 1) * γ) τ α := by
  have h0 := (isDiophantineDC_iff.mp h).1
  have h1 := (isDiophantineDC_iff.mp h).2.1
  have hγ : 0 < 2 ^ (τ + 1) * γ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) h0
  have hdiv : 2 ^ (τ + 1) * γ / 2 = 2 ^ τ * γ := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  exact (isDualDC_iff_two_mul hγ h1).mpr (hdiv ▸ h.two_mul)

end DiophantineConditions

/-! ### 3. Recurrent Diophantine Conditions via the Gauss Map -/

section RecurrentDiophantineConditions

/-- Every iterate `GenContFract.gaussMap^[m] (Int.fract α)` equals its own fractional part. -/
theorem fract_iterate_gaussMap_fract (α : ℝ) :
    ∀ m : ℕ, Int.fract (GenContFract.gaussMap^[m] (Int.fract α)) =
      GenContFract.gaussMap^[m] (Int.fract α)
  | 0 => by simp
  | m + 1 => by
      rw [Function.iterate_succ_apply', GenContFract.gaussMap_eq_fract_inv, Int.fract_fract]

private lemma frequently_atTop_add_iff (P : ℕ → Prop) (m : ℕ) :
    (∃ᶠ n in Filter.atTop, P (n + m)) ↔ ∃ᶠ n in Filter.atTop, P n := by
  simp only [Filter.frequently_atTop]
  refine ⟨fun h N ↦ let ⟨n, hn, hPn⟩ := h N; ⟨n + m, Nat.le_add_right_of_le hn, hPn⟩,
    fun h N ↦ let ⟨k, hk, hPk⟩ := h (N + m); ⟨k - m, by omega, ?_⟩⟩
  simpa [Nat.sub_add_cancel (by omega : m ≤ k)] using hPk

private lemma rdc_shift_iff_aux (C : ℝ → Prop) {α : ℝ} (hα : Irrational α) (m : ℕ) :
    (Irrational (GenContFract.gaussMap^[m] (Int.fract α)) ∧
        ∃ᶠ n in Filter.atTop,
          C (GenContFract.gaussMap^[n] (Int.fract (GenContFract.gaussMap^[m] (Int.fract α))))) ↔
      (Irrational α ∧ ∃ᶠ n in Filter.atTop, C (GenContFract.gaussMap^[n] (Int.fract α))) := by
  have hirr := GenContFract.Irrational.iterate_gaussMap_fract hα m
  simp_rw [fract_iterate_gaussMap_fract, ← Function.iterate_add_apply]
  simp only [hα, hirr, true_and]
  exact frequently_atTop_add_iff (fun n ↦ C (GenContFract.gaussMap^[n] (Int.fract α))) m

/-- Recurrent Diophantine condition `RDC(γ, τ)`: `α` is irrational and
`IsDiophantineDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))` holds for infinitely many `n`. -/
def IsRecurrentDC (γ τ α : ℝ) : Prop :=
  Irrational α ∧
    ∃ᶠ n in Filter.atTop, IsDiophantineDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))

theorem isRecurrentDC_def (γ τ α : ℝ) :
    IsRecurrentDC γ τ α =
      (Irrational α ∧
        ∃ᶠ n in Filter.atTop,
          IsDiophantineDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))) := by rfl

@[grind =]
theorem isRecurrentDC_iff {γ τ α : ℝ} :
    IsRecurrentDC γ τ α ↔
      Irrational α ∧
        ∃ᶠ n in Filter.atTop, IsDiophantineDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) :=
  Iff.rfl

/-- Monotonicity of `IsRecurrentDC` in `γ` and `τ`. -/
theorem IsRecurrentDC.mono {γ γ' τ τ' α : ℝ} (hγ : γ ≤ γ') (hτ : τ ≤ τ')
    (h : IsRecurrentDC γ τ α) : IsRecurrentDC γ' τ' α :=
  ⟨h.1, h.2.mono fun _ hn ↦ hn.mono hγ hτ⟩

/-- `IsRecurrentDC` is invariant under integer addition `α + (m : ℤ)`. -/
theorem isRecurrentDC_add_int {γ τ α : ℝ} (m : ℤ) :
    IsRecurrentDC γ τ (α + m) ↔ IsRecurrentDC γ τ α := by
  simp only [isRecurrentDC_iff, irrational_add_intCast_iff, Int.fract_add_intCast]

/-- `IsRecurrentDC` is invariant under integer subtraction `α - (m : ℤ)`. -/
theorem isRecurrentDC_sub_int {γ τ α : ℝ} (m : ℤ) :
    IsRecurrentDC γ τ (α - m) ↔ IsRecurrentDC γ τ α := by
  simp only [isRecurrentDC_iff, irrational_sub_intCast_iff, Int.fract_sub_intCast]

/-- Shift invariance of `IsRecurrentDC` along Gauss-map iterates for irrational `α`. -/
theorem isRecurrentDC_shift_iff {γ τ α : ℝ} (hα : Irrational α) (m : ℕ) :
    IsRecurrentDC γ τ (GenContFract.gaussMap^[m] (Int.fract α)) ↔ IsRecurrentDC γ τ α := by
  rw [isRecurrentDC_iff, isRecurrentDC_iff]
  exact rdc_shift_iff_aux (IsDiophantineDC γ τ) hα m

/-- Forward shift invariance: `IsRecurrentDC γ τ α` passes to
`GenContFract.gaussMap^[m] (Int.fract α)`. -/
theorem IsRecurrentDC.shift {γ τ α : ℝ} (h : IsRecurrentDC γ τ α) (m : ℕ) :
    IsRecurrentDC γ τ (GenContFract.gaussMap^[m] (Int.fract α)) :=
  (isRecurrentDC_shift_iff h.1 m).mpr h

/-- Half-shifted recurrent Diophantine condition `RDC_{1/2}(γ, τ)`: `α` is irrational and
`IsHalfShiftedDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))` holds for infinitely many `n`. -/
def IsHalfShiftedRDC (γ τ α : ℝ) : Prop :=
  Irrational α ∧
    ∃ᶠ n in Filter.atTop, IsHalfShiftedDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))

theorem isHalfShiftedRDC_def (γ τ α : ℝ) :
    IsHalfShiftedRDC γ τ α =
      (Irrational α ∧
        ∃ᶠ n in Filter.atTop,
          IsHalfShiftedDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))) := by rfl

@[grind =]
theorem isHalfShiftedRDC_iff {γ τ α : ℝ} :
    IsHalfShiftedRDC γ τ α ↔
      Irrational α ∧
        ∃ᶠ n in Filter.atTop,
          IsHalfShiftedDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) := Iff.rfl

/-- Monotonicity of `IsHalfShiftedRDC` in `γ` and `τ`. -/
theorem IsHalfShiftedRDC.mono {γ γ' τ τ' α : ℝ} (hγ : γ ≤ γ') (hτ : τ ≤ τ')
    (h : IsHalfShiftedRDC γ τ α) : IsHalfShiftedRDC γ' τ' α :=
  ⟨h.1, h.2.mono fun _ hn ↦ hn.mono hγ hτ⟩

/-- `IsHalfShiftedRDC` is invariant under integer addition `α + (m : ℤ)`. -/
theorem isHalfShiftedRDC_add_int {γ τ α : ℝ} (m : ℤ) :
    IsHalfShiftedRDC γ τ (α + m) ↔ IsHalfShiftedRDC γ τ α := by
  simp only [isHalfShiftedRDC_iff, irrational_add_intCast_iff, Int.fract_add_intCast]

/-- `IsHalfShiftedRDC` is invariant under integer subtraction `α - (m : ℤ)`. -/
theorem isHalfShiftedRDC_sub_int {γ τ α : ℝ} (m : ℤ) :
    IsHalfShiftedRDC γ τ (α - m) ↔ IsHalfShiftedRDC γ τ α := by
  simp only [isHalfShiftedRDC_iff, irrational_sub_intCast_iff, Int.fract_sub_intCast]

/-- Shift invariance of `IsHalfShiftedRDC` along Gauss-map iterates for irrational `α`. -/
theorem isHalfShiftedRDC_shift_iff {γ τ α : ℝ} (hα : Irrational α) (m : ℕ) :
    IsHalfShiftedRDC γ τ (GenContFract.gaussMap^[m] (Int.fract α)) ↔
      IsHalfShiftedRDC γ τ α := by
  rw [isHalfShiftedRDC_iff, isHalfShiftedRDC_iff]
  exact rdc_shift_iff_aux (IsHalfShiftedDC γ τ) hα m

/-- Forward shift invariance of `IsHalfShiftedRDC` under Gauss-map iterates. -/
theorem IsHalfShiftedRDC.shift {γ τ α : ℝ} (h : IsHalfShiftedRDC γ τ α) (m : ℕ) :
    IsHalfShiftedRDC γ τ (GenContFract.gaussMap^[m] (Int.fract α)) :=
  (isHalfShiftedRDC_shift_iff h.1 m).mpr h

/-- Dual recurrent Diophantine condition: `α` is irrational and
`IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))` holds for infinitely many `n`. -/
def IsDualRDC (γ τ α : ℝ) : Prop :=
  Irrational α ∧ ∃ᶠ n in Filter.atTop, IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))

theorem isDualRDC_def (γ τ α : ℝ) :
    IsDualRDC γ τ α =
      (Irrational α ∧
        ∃ᶠ n in Filter.atTop, IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α))) := by rfl

@[grind =]
theorem isDualRDC_iff {γ τ α : ℝ} :
    IsDualRDC γ τ α ↔
      Irrational α ∧
        ∃ᶠ n in Filter.atTop, IsDualDC γ τ (GenContFract.gaussMap^[n] (Int.fract α)) :=
  Iff.rfl

/-- Monotonicity of `IsDualRDC` in `γ` and `τ`. -/
theorem IsDualRDC.mono {γ γ' τ τ' α : ℝ} (hγ : γ ≤ γ') (hτ : τ ≤ τ') (h : IsDualRDC γ τ α) :
    IsDualRDC γ' τ' α :=
  ⟨h.1, h.2.mono fun _ hn ↦ hn.mono hγ hτ⟩

/-- Project `IsDualRDC γ τ α` to `IsRecurrentDC γ τ α`. -/
theorem IsDualRDC.isRecurrentDC {γ τ α : ℝ} (h : IsDualRDC γ τ α) : IsRecurrentDC γ τ α :=
  ⟨h.1, h.2.mono fun _ hn ↦ hn.1⟩

/-- Project `IsDualRDC γ τ α` to `IsHalfShiftedRDC γ τ α`. -/
theorem IsDualRDC.isHalfShiftedRDC {γ τ α : ℝ} (h : IsDualRDC γ τ α) :
    IsHalfShiftedRDC γ τ α :=
  ⟨h.1, h.2.mono fun _ hn ↦ hn.2⟩

/-- Under `IsDualRDC γ τ α`, the doubled Gauss iterates
`2 * GenContFract.gaussMap^[n] (Int.fract α)` satisfy `IsDiophantineDC (γ / 2) τ` frequently. -/
theorem IsDualRDC.two_mul_isDiophantineDC_frequently {γ τ α : ℝ} (h : IsDualRDC γ τ α) :
    ∃ᶠ n in Filter.atTop,
      IsDiophantineDC (γ / 2) τ (2 * GenContFract.gaussMap^[n] (Int.fract α)) :=
  h.2.mono fun _ hn ↦ (isDualDC_iff_two_mul hn.1.1 hn.1.2.1).mp hn

/-- `IsDualRDC` is invariant under integer addition `α + (m : ℤ)`. -/
theorem isDualRDC_add_int {γ τ α : ℝ} (m : ℤ) :
    IsDualRDC γ τ (α + m) ↔ IsDualRDC γ τ α := by
  simp only [isDualRDC_iff, irrational_add_intCast_iff, Int.fract_add_intCast]

/-- `IsDualRDC` is invariant under integer subtraction `α - (m : ℤ)`. -/
theorem isDualRDC_sub_int {γ τ α : ℝ} (m : ℤ) :
    IsDualRDC γ τ (α - m) ↔ IsDualRDC γ τ α := by
  simp only [isDualRDC_iff, irrational_sub_intCast_iff, Int.fract_sub_intCast]

/-- Shift invariance of `IsDualRDC` along Gauss-map iterates for irrational `α`. -/
theorem isDualRDC_shift_iff {γ τ α : ℝ} (hα : Irrational α) (m : ℕ) :
    IsDualRDC γ τ (GenContFract.gaussMap^[m] (Int.fract α)) ↔ IsDualRDC γ τ α := by
  rw [isDualRDC_iff, isDualRDC_iff]
  exact rdc_shift_iff_aux (IsDualDC γ τ) hα m

/-- Forward shift invariance of `IsDualRDC` under Gauss-map iterates. -/
theorem IsDualRDC.shift {γ τ α : ℝ} (h : IsDualRDC γ τ α) (m : ℕ) :
    IsDualRDC γ τ (GenContFract.gaussMap^[m] (Int.fract α)) :=
  (isDualRDC_shift_iff h.1 m).mpr h

/-- Every `IsRecurrentDC γ τ α` satisfies `IsDualRDC (2 ^ (τ + 1) * γ) τ α`. -/
theorem IsRecurrentDC.isDualRDC {γ τ α : ℝ} (h : IsRecurrentDC γ τ α) :
    IsDualRDC (2 ^ (τ + 1) * γ) τ α :=
  ⟨h.1, h.2.mono fun _ hn ↦ hn.isDualDC⟩

end RecurrentDiophantineConditions

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Real.sqrt 2` satisfies `IsDiophantineDC 4 1`. -/
theorem isDiophantineDC_sqrt_two : IsDiophantineDC 4 1 (Real.sqrt 2) := by
  refine ⟨by norm_num, le_rfl, fun k hk ↦ ?_⟩
  rw [intDist_def, Real.rpow_neg_one]
  set p : ℤ := round ((k : ℝ) * Real.sqrt 2)
  have hk_pos : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rcases le_or_gt 1 |(k : ℝ) * Real.sqrt 2 - (p : ℝ)| with hge | hlt
  · have hinv : |(k : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_pos; linarith
  · have hne : 2 * k ^ 2 - p ^ 2 ≠ 0 := fun heq ↦ by
      have hsq : (Real.sqrt 2 * (k : ℝ)) ^ 2 = (p : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        linarith [show (2 : ℝ) * (k : ℝ) ^ 2 - (p : ℝ) ^ 2 = 0 by exact_mod_cast heq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact irrational_sqrt_two ⟨(p : ℚ) / (k : ℚ), by
          push_cast; exact (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hk) h).symm⟩
      · exact irrational_sqrt_two ⟨-(p : ℚ) / (k : ℚ), by
          push_cast; exact (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hk) h).symm⟩
    have h1 : (1 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (p : ℝ)| *
        |(k : ℝ) * Real.sqrt 2 + (p : ℝ)| := by
      rw [← abs_mul, show ((k : ℝ) * Real.sqrt 2 - (p : ℝ)) *
          ((k : ℝ) * Real.sqrt 2 + (p : ℝ)) = 2 * (k : ℝ) ^ 2 - (p : ℝ) ^ 2 by
        linear_combination (k : ℝ) ^ 2 * Real.sq_sqrt zero_le_two]
      exact_mod_cast Int.one_le_abs hne
    have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    have h2 : |2 * ((k : ℝ) * Real.sqrt 2)| = 2 * |(k : ℝ)| * Real.sqrt 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (Real.sqrt_nonneg 2)]; ring
    have hsum : |(k : ℝ) * Real.sqrt 2 + (p : ℝ)| ≤ 4 * |(k : ℝ)| := by
      have htri := abs_sub (2 * ((k : ℝ) * Real.sqrt 2)) ((k : ℝ) * Real.sqrt 2 - (p : ℝ))
      rw [show 2 * ((k : ℝ) * Real.sqrt 2) - ((k : ℝ) * Real.sqrt 2 - (p : ℝ)) =
        (k : ℝ) * Real.sqrt 2 + (p : ℝ) by ring, h2] at htri
      nlinarith
    have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * |(k : ℝ)|)).mpr
      (h1.trans (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)))
    linarith [show (4 : ℝ)⁻¹ * |(k : ℝ)|⁻¹ = 1 / (4 * |(k : ℝ)|) by ring]

/-- Positive witness: `Real.sqrt 2` satisfies `IsDualDC 16 1`. -/
theorem isDualDC_sqrt_two : IsDualDC 16 1 (Real.sqrt 2) := by
  have h := isDiophantineDC_sqrt_two.isDualDC
  rwa [show (2 : ℝ) ^ ((1 : ℝ) + 1) * 4 = 16 by norm_num] at h

/-- `Int.fract (Real.sqrt 2)` is a fixed point of `GenContFract.gaussMap`. -/
theorem gaussMap_fract_sqrt_two :
    GenContFract.gaussMap (Int.fract (Real.sqrt 2)) = Int.fract (Real.sqrt 2) := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h2 : Real.sqrt 2 < 2 := by
    conv_rhs => rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hfl1 : ⌊Real.sqrt 2⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; exact h1.le, by push_cast; linarith⟩
  have hfract : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 := by
    rw [Int.fract, hfl1]; push_cast; rfl
  have hinv : (Real.sqrt 2 - 1)⁻¹ = Real.sqrt 2 + 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination Real.sq_sqrt zero_le_two)
  have hfl2 : ⌊Real.sqrt 2 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfract, GenContFract.gaussMap_eq_fract_inv, hinv, Int.fract, hfl2]; push_cast; ring

/-- Positive witness: `Real.sqrt 2` satisfies `IsRecurrentDC 4 1`. -/
theorem isRecurrentDC_sqrt_two : IsRecurrentDC 4 1 (Real.sqrt 2) := by
  refine ⟨irrational_sqrt_two, Filter.Frequently.of_forall fun n ↦ ?_⟩
  have hiter : GenContFract.gaussMap^[n] (Int.fract (Real.sqrt 2)) = Int.fract (Real.sqrt 2) := by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, gaussMap_fract_sqrt_two]
  rw [hiter, isDiophantineDC_fract]; exact isDiophantineDC_sqrt_two

/-- Positive witness: `Real.sqrt 2` satisfies `IsDualRDC 16 1`. -/
theorem isDualRDC_sqrt_two : IsDualRDC 16 1 (Real.sqrt 2) := by
  have h := isRecurrentDC_sqrt_two.isDualRDC
  rwa [show (2 : ℝ) ^ ((1 : ℝ) + 1) * 4 = 16 by norm_num] at h

/-- Negative witness: no rational number satisfies `IsDiophantineDC γ τ`. -/
theorem not_isDiophantineDC_rat (γ τ : ℝ) (q : ℚ) : ¬ IsDiophantineDC γ τ (q : ℝ) :=
  fun h ↦ h.irrational ⟨q, rfl⟩

/-- Negative witness: `1 / 2` fails `IsDiophantineDC γ τ` for every `γ` and `τ`. -/
theorem not_isDiophantineDC_half (γ τ : ℝ) : ¬ IsDiophantineDC γ τ (1 / 2) := by
  simpa using not_isDiophantineDC_rat γ τ (1 / 2)

/-- Negative witness: `1 / 2` fails `IsHalfShiftedDC γ τ` for every `γ` and `τ`. -/
theorem not_isHalfShiftedDC_half (γ τ : ℝ) : ¬ IsHalfShiftedDC γ τ (1 / 2) := by
  intro h; have hpos : 0 < γ := h.1; have hbd := h.2.2 1 one_ne_zero
  have hinv : 0 < γ⁻¹ := inv_pos.mpr hpos; norm_num [intDist_def] at hbd; linarith

/-- Separation witness: `1 / 3` satisfies `IsHalfShiftedDC 6 1` (despite failing `IsDiophantineDC`
at `1 / 3` and at `2 * (1 / 3)`). -/
theorem isHalfShiftedDC_one_third : IsHalfShiftedDC 6 1 (1 / 3) := by
  refine ⟨by norm_num, le_rfl, fun k hk ↦ ?_⟩
  rw [intDist_def, Real.rpow_neg_one]
  set m : ℤ := round ((k : ℝ) * (1 / 3) - 1 / 2)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hinv : (6 : ℝ)⁻¹ * |(k : ℝ)|⁻¹ ≤ 1 / 6 := by
    have := inv_le_one_of_one_le₀ hk1; linarith
  have h1 : (1 : ℝ) ≤ |2 * (k : ℝ) - 3 - 6 * (m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : 2 * k - 3 - 6 * m ≠ 0)
  have heq : |(k : ℝ) * (1 / 3) - 1 / 2 - (m : ℝ)| = |2 * (k : ℝ) - 3 - 6 * (m : ℝ)| / 6 := by
    rw [show (k : ℝ) * (1 / 3) - 1 / 2 - (m : ℝ) = (2 * (k : ℝ) - 3 - 6 * (m : ℝ)) / 6 by ring,
      abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  linarith

/-- Negative witness: `2 * (1 / 3)` fails `IsDiophantineDC γ τ` for every `γ` and `τ`. -/
theorem not_isDiophantineDC_two_thirds (γ τ : ℝ) : ¬ IsDiophantineDC γ τ (2 * (1 / 3)) := by
  rw [show (2 : ℝ) * (1 / 3) = ((2 / 3 : ℚ) : ℝ) by norm_num]
  exact not_isDiophantineDC_rat γ τ (2 / 3)

/-- Negative witness: no non-irrational number satisfies `IsRecurrentDC γ τ`. -/
theorem not_isRecurrentDC_of_not_irrational {γ τ α : ℝ} (h : ¬ Irrational α) :
    ¬ IsRecurrentDC γ τ α := fun hr ↦ h hr.1

/-- Negative witness: no non-irrational number satisfies `IsDualRDC γ τ`. -/
theorem not_isDualRDC_of_not_irrational {γ τ α : ℝ} (h : ¬ Irrational α) :
    ¬ IsDualRDC γ τ α := fun hr ↦ h hr.1

end Witnesses

end PaperLib.Dynamics
