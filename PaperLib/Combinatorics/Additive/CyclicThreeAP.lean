module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cyclic Three-Term Progressions and Discrete Fourier Analysis on `ZMod P`

This module develops the discrete Fourier representation of cyclic three-term arithmetic
progressions on `ZMod P` and proves the existence of a large nonzero Fourier coefficient for the
balanced indicator of a `3`-AP-free subset `A ⊆ Finset.Icc 1 N` embedded into `ZMod (2 * N + 1)`
under standard Lean axioms:

1. **Cyclic `3`-AP trilinear form and Fourier transform (`ZMod.threeAPCount`,
   `ZMod.fourierCoeff`)**: multilinearity, symmetry in the first two arguments, Fourier inversion
   for `x + z = 2 * y` (`ZMod.threeAPCount_eq_fourierCoeff`), Parseval's identity
   (`ZMod.parseval_fourierCoeff`), and `L^∞`–`L^2` Cauchy–Schwarz bounds when one factor has zero
   mean on odd-order `ZMod P` (`ZMod.threeAPCount_le_max_fourierCoeff_mul_l2`,
   `ZMod.threeAPCount_le_max_fourierCoeff_mul_l2_left`,
   `ZMod.threeAPCount_le_max_fourierCoeff_mul_l2_mid`).
2. **Wrap-around-free embedding into `ZMod (2 * N + 1)` (`ZMod.finsetInd`, `ZMod.balancedInd`)**:
   exact diagonal evaluation `ZMod.threeAPCount_finsetInd_eq_card` for `3`-AP-free subsets
   `A ⊆ Finset.Icc 1 N`, the same-parity lower bound `N ^ 2 / 2` on `Finset.Icc 1 N`
   (`ZMod.le_re_threeAPCount_finsetInd_Icc`), and the large nonzero Fourier mode bound
   `ZMod.exists_ne_zero_norm_fourierCoeff_ge` for `ZMod.balancedInd N A`.
3. **Concrete small-modulus evaluations**: exact `3`-AP count on `ZMod 5` for `{1, 2}` and strictly
   positive nonzero Fourier coefficient lower bound `1 / 24` on `ZMod 9` for `{1, 2, 4}`.

## Main declarations

* `ZMod.threeAPCount`, `ZMod.threeAPCount_def`, `ZMod.threeAPCount_comm_left_mid`
* `ZMod.fourierCoeff`, `ZMod.fourierCoeff_def`, `ZMod.threeAPCount_eq_fourierCoeff`,
  `ZMod.parseval_fourierCoeff`
* `ZMod.threeAPCount_le_max_fourierCoeff_mul_l2`,
  `ZMod.threeAPCount_le_max_fourierCoeff_mul_l2_left`,
  `ZMod.threeAPCount_le_max_fourierCoeff_mul_l2_mid`
* `ZMod.finsetInd`, `ZMod.balancedInd`, `ZMod.threeAPCount_finsetInd_eq_card`,
  `ZMod.le_re_threeAPCount_finsetInd_Icc`, `ZMod.fourierCoeff_balancedInd_at_zero`,
  `ZMod.exists_ne_zero_norm_fourierCoeff_ge`
* `ZMod.threeAPCount_finsetInd_five_pair`, `ZMod.exists_ne_zero_norm_fourierCoeff_nine_triple`
-/

public section

open Finset
open scoped BigOperators

namespace ZMod

/-! ### 1. Cyclic 3-AP count and discrete Fourier transform on `ZMod P` -/

section FourierZMod

private lemma norm_stdAddChar_eq_one {P : ℕ} [NeZero P] (a : ZMod P) :
    ‖(ZMod.stdAddChar (N := P) a : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma sum_stdAddChar_mul {P : ℕ} [NeZero P] (j : ZMod P) :
    ∑ r : ZMod P, (ZMod.stdAddChar (N := P) (r * j) : ℂ) =
      if j = 0 then (P : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift j (ZMod.isPrimitive_stdAddChar P)

private lemma star_stdAddChar {P : ℕ} [NeZero P] (a : ZMod P) :
    starRingEnd ℂ (ZMod.stdAddChar (N := P) a) = ZMod.stdAddChar (N := P) (-a) := by
  have hP : 0 < ringChar (ZMod P) := by
    rw [ZMod.ringChar_zmod_n]
    exact NeZero.pos P
  rw [AddChar.starComp_apply hP, AddChar.inv_apply']
  exact (eq_inv_of_mul_eq_one_right (by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])).symm

/-- Trilinear count of cyclic three-term arithmetic progressions `x + z = 2 * y` in `ZMod P`
weighted by functions `f, g, h : ZMod P → ℂ`. -/
noncomputable def threeAPCount (P : ℕ) [NeZero P] (f g h : ZMod P → ℂ) : ℂ :=
  ∑ x : ZMod P, ∑ y : ZMod P, f x * g (2 * y - x) * h y

/-- Definitional unfolding of `ZMod.threeAPCount`. -/
theorem threeAPCount_def (P : ℕ) [NeZero P] (f g h : ZMod P → ℂ) :
    threeAPCount P f g h = ∑ x : ZMod P, ∑ y : ZMod P, f x * g (2 * y - x) * h y := by rfl

@[simp, grind =]
theorem threeAPCount_zero_left (P : ℕ) [NeZero P] (g h : ZMod P → ℂ) :
    threeAPCount P 0 g h = 0 := by
  simp [threeAPCount]

@[simp, grind =]
theorem threeAPCount_zero_mid (P : ℕ) [NeZero P] (f h : ZMod P → ℂ) :
    threeAPCount P f 0 h = 0 := by
  simp [threeAPCount]

@[simp, grind =]
theorem threeAPCount_zero_right (P : ℕ) [NeZero P] (f g : ZMod P → ℂ) :
    threeAPCount P f g 0 = 0 := by
  simp [threeAPCount]

/-- Swapping the first two arguments leaves `ZMod.threeAPCount` unchanged. -/
theorem threeAPCount_comm_left_mid (P : ℕ) [NeZero P] (f g h : ZMod P → ℂ) :
    threeAPCount P f g h = threeAPCount P g f h := by
  simp only [threeAPCount_def]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  refine Fintype.sum_bijective (fun x : ZMod P ↦ 2 * y - x)
    ⟨fun _ _ hx ↦ by grind, fun z ↦ ⟨2 * y - z, by ring⟩⟩ _ _ fun x ↦ ?_
  rw [show 2 * y - (2 * y - x) = x by ring]
  ring

/-- Left additivity of `ZMod.threeAPCount`. -/
theorem threeAPCount_add_left (P : ℕ) [NeZero P] (f₁ f₂ g h : ZMod P → ℂ) :
    threeAPCount P (f₁ + f₂) g h = threeAPCount P f₁ g h + threeAPCount P f₂ g h := by
  simp only [threeAPCount_def, Pi.add_apply, add_mul, sum_add_distrib]

/-- Middle additivity of `ZMod.threeAPCount`. -/
theorem threeAPCount_add_mid (P : ℕ) [NeZero P] (f g₁ g₂ h : ZMod P → ℂ) :
    threeAPCount P f (g₁ + g₂) h = threeAPCount P f g₁ h + threeAPCount P f g₂ h := by
  simp only [threeAPCount_def, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

/-- Right additivity of `ZMod.threeAPCount`. -/
theorem threeAPCount_add_right (P : ℕ) [NeZero P] (f g h₁ h₂ : ZMod P → ℂ) :
    threeAPCount P f g (h₁ + h₂) = threeAPCount P f g h₁ + threeAPCount P f g h₂ := by
  simp only [threeAPCount_def, Pi.add_apply, mul_add, sum_add_distrib]

/-- Real scalar homogeneity in the first argument of `ZMod.threeAPCount`. -/
theorem threeAPCount_real_smul_left (P : ℕ) [NeZero P] (c : ℝ) (f g h : ZMod P → ℂ) :
    threeAPCount P (c • f) g h = (c : ℂ) * threeAPCount P f g h := by
  simp only [threeAPCount_def, Pi.smul_apply, Complex.real_smul, mul_sum, mul_assoc]

/-- Real scalar homogeneity in the second argument of `ZMod.threeAPCount`. -/
theorem threeAPCount_real_smul_mid (P : ℕ) [NeZero P] (c : ℝ) (f g h : ZMod P → ℂ) :
    threeAPCount P f (c • g) h = (c : ℂ) * threeAPCount P f g h := by
  rw [threeAPCount_comm_left_mid, threeAPCount_real_smul_left, threeAPCount_comm_left_mid]

/-- Real scalar homogeneity in the third argument of `ZMod.threeAPCount`. -/
theorem threeAPCount_real_smul_right (P : ℕ) [NeZero P] (c : ℝ) (f g h : ZMod P → ℂ) :
    threeAPCount P f g (c • h) = (c : ℂ) * threeAPCount P f g h := by
  simp only [threeAPCount_def, Pi.smul_apply, Complex.real_smul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Unnormalized discrete Fourier transform of `f : ZMod P → ℂ` at frequency `r : ZMod P` with
respect to `ZMod.stdAddChar`. -/
noncomputable def fourierCoeff (P : ℕ) [NeZero P] (f : ZMod P → ℂ) (r : ZMod P) : ℂ :=
  ∑ x : ZMod P, f x * (ZMod.stdAddChar (N := P) (r * x) : ℂ)

/-- Definitional unfolding of `ZMod.fourierCoeff`. -/
theorem fourierCoeff_def (P : ℕ) [NeZero P] (f : ZMod P → ℂ) (r : ZMod P) :
    fourierCoeff P f r = ∑ x : ZMod P, f x * (ZMod.stdAddChar (N := P) (r * x) : ℂ) := by rfl

@[simp, grind =]
theorem fourierCoeff_zero_fun (P : ℕ) [NeZero P] (r : ZMod P) :
    fourierCoeff P 0 r = 0 := by
  simp [fourierCoeff]

@[simp, grind =]
theorem fourierCoeff_add (P : ℕ) [NeZero P] (f₁ f₂ : ZMod P → ℂ) (r : ZMod P) :
    fourierCoeff P (f₁ + f₂) r = fourierCoeff P f₁ r + fourierCoeff P f₂ r := by
  simp [fourierCoeff, add_mul, sum_add_distrib]

@[simp, grind =]
theorem fourierCoeff_sub (P : ℕ) [NeZero P] (f₁ f₂ : ZMod P → ℂ) (r : ZMod P) :
    fourierCoeff P (f₁ - f₂) r = fourierCoeff P f₁ r - fourierCoeff P f₂ r := by
  simp [fourierCoeff, sub_mul, sum_sub_distrib]

@[simp, grind =]
theorem fourierCoeff_smul (P : ℕ) [NeZero P] (c : ℂ) (f : ZMod P → ℂ) (r : ZMod P) :
    fourierCoeff P (c • f) r = c * fourierCoeff P f r := by
  simp [fourierCoeff, mul_sum, mul_assoc]

@[simp, grind =]
theorem fourierCoeff_real_smul (P : ℕ) [NeZero P] (c : ℝ) (f : ZMod P → ℂ) (r : ZMod P) :
    fourierCoeff P (c • f) r = (c : ℂ) * fourierCoeff P f r := by
  simp [fourierCoeff, Complex.real_smul, mul_sum, mul_assoc]

@[simp, grind =]
theorem fourierCoeff_at_zero (P : ℕ) [NeZero P] (f : ZMod P → ℂ) :
    fourierCoeff P f 0 = ∑ x : ZMod P, f x := by
  simp [fourierCoeff]

/-- Fourier inversion identity expressing the cyclic `3`-AP count `ZMod.threeAPCount P f g h` in
terms of `ZMod.fourierCoeff`. -/
theorem threeAPCount_eq_fourierCoeff (P : ℕ) [NeZero P] (f g h : ZMod P → ℂ) :
    threeAPCount P f g h =
      (P : ℂ)⁻¹ * ∑ r : ZMod P,
        fourierCoeff P f r * fourierCoeff P g r * fourierCoeff P h (-2 * r) := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hexp_r : ∀ r : ZMod P,
      fourierCoeff P f r * fourierCoeff P g r * fourierCoeff P h (-2 * r) =
        ∑ x : ZMod P, ∑ y : ZMod P, ∑ z : ZMod P,
          (f x * g z * h y) * (ZMod.stdAddChar (N := P) (r * (x + z - 2 * y)) : ℂ) := fun r ↦ by
    rw [fourierCoeff_def, fourierCoeff_def, fourierCoeff_def, mul_assoc, Finset.sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    rw [← show r * x + (r * z + (-2 * r) * y) = r * (x + z - 2 * y) by ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hswap : (∑ r : ZMod P, ∑ x : ZMod P, ∑ y : ZMod P, ∑ z : ZMod P,
        (f x * g z * h y) * (ZMod.stdAddChar (N := P) (r * (x + z - 2 * y)) : ℂ)) =
      ∑ x : ZMod P, ∑ y : ZMod P, ∑ z : ZMod P, (f x * g z * h y) *
        ∑ r : ZMod P, (ZMod.stdAddChar (N := P) (r * (x + z - 2 * y)) : ℂ) := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]; exact sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  have hcollapse : (∑ x : ZMod P, ∑ y : ZMod P, ∑ z : ZMod P, (f x * g z * h y) *
        ∑ r : ZMod P, (ZMod.stdAddChar (N := P) (r * (x + z - 2 * y)) : ℂ)) =
      (P : ℂ) * threeAPCount P f g h := by
    rw [threeAPCount_def, Finset.mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
    have hinner : ∀ z : ZMod P, (f x * g z * h y) *
        ∑ r : ZMod P, (ZMod.stdAddChar (N := P) (r * (x + z - 2 * y)) : ℂ) =
        if z = 2 * y - x then (f x * g z * h y) * (P : ℂ) else 0 := fun z ↦ by
      rw [sum_stdAddChar_mul]
      rcases eq_or_ne z (2 * y - x) with rfl | hne
      · rw [show x + (2 * y - x) - 2 * y = 0 by ring]; simp
      · have hne0 : x + z - 2 * y ≠ 0 := fun h ↦ hne (eq_sub_of_add_eq' (sub_eq_zero.mp h))
        simp [hne, hne0]
    simp_rw [hinner, Finset.sum_ite_eq', mem_univ]
    simp [mul_comm]
  simp_rw [hexp_r]
  rw [hswap, hcollapse, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

/-- **Parseval's identity** for `ZMod.fourierCoeff` on `ZMod P`:
`∑ r, ‖fourierCoeff P f r‖ ^ 2 = P * ∑ x, ‖f x‖ ^ 2`. -/
theorem parseval_fourierCoeff (P : ℕ) [NeZero P] (f : ZMod P → ℂ) :
    ∑ r : ZMod P, ‖fourierCoeff P f r‖ ^ 2 = (P : ℝ) * ∑ x : ZMod P, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ r : ZMod P, (‖fourierCoeff P f r‖ : ℂ) ^ 2 = ∑ x : ZMod P, ∑ y : ZMod P,
      f x * starRingEnd ℂ (f y) * (ZMod.stdAddChar (N := P) (r * (x - y)) : ℂ) := fun r ↦ by
    rw [← Complex.mul_conj', fourierCoeff_def, map_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [RingHom.map_mul, star_stdAddChar, mul_mul_mul_comm, ← AddChar.map_add_eq_mul,
      show r * x + -(r * y) = r * (x - y) by ring]
  simp_rw [hsq]
  rw [sum_comm]
  have hmiddle : (∑ x : ZMod P, ∑ r : ZMod P, ∑ y : ZMod P,
        f x * starRingEnd ℂ (f y) * (ZMod.stdAddChar (N := P) (r * (x - y)) : ℂ)) =
      ∑ x : ZMod P, ∑ y : ZMod P, (f x * starRingEnd ℂ (f y)) *
        ∑ r : ZMod P, (ZMod.stdAddChar (N := P) (r * (x - y)) : ℂ) :=
    sum_congr rfl fun x _ ↦ by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  rw [hmiddle, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hinner : ∀ y : ZMod P, (f x * starRingEnd ℂ (f y)) *
      ∑ r : ZMod P, (ZMod.stdAddChar (N := P) (r * (x - y)) : ℂ) =
      if y = x then (f x * starRingEnd ℂ (f y)) * (P : ℂ) else 0 := fun y ↦ by
    rw [sum_stdAddChar_mul]
    rcases eq_or_ne y x with rfl | hne <;> [simp; simp [hne, sub_eq_zero, Ne.symm hne]]
  simp_rw [hinner, Finset.sum_ite_eq']
  simp only [mem_univ, ↓reduceIte, Complex.mul_conj', mul_comm]

private lemma neg_two_mul_bijective {P : ℕ} (hP : Nat.Coprime 2 P) :
    Function.Bijective (fun r : ZMod P ↦ (-2 : ZMod P) * r) :=
  IsUnit.isUnit_iff_mulLeft_bijective.mp ((ZMod.isUnit_iff_coprime 2 P).mpr hP).neg

private lemma neg_two_mul_ne_zero {P : ℕ} (hP : Nat.Coprime 2 P) {r : ZMod P} (hr : r ≠ 0) :
    (-2 : ZMod P) * r ≠ 0 := fun h ↦ hr ((neg_two_mul_bijective hP).1 (by simpa using h))

private lemma cauchy_schwarz_fourier_l2 {P : ℕ} [NeZero P]
    {a b : ZMod P → ℂ} {M S₁ S₂ : ℝ} (hM0 : 0 ≤ M)
    (ha : ∑ r : ZMod P, ‖a r‖ ^ 2 = (P : ℝ) * S₁)
    (hb : ∑ r : ZMod P, ‖b r‖ ^ 2 = (P : ℝ) * S₂)
    {c : ZMod P → ℂ} (hc : ∀ r : ZMod P, ‖c r‖ ≤ M * (‖a r‖ * ‖b r‖)) :
    ‖(P : ℂ)⁻¹ * ∑ r : ZMod P, c r‖ ≤ M * Real.sqrt S₁ * Real.sqrt S₂ := by
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hS1 : 0 ≤ S₁ := nonneg_of_mul_nonneg_right (ha ▸ sum_nonneg fun _ _ ↦ sq_nonneg _) hP_pos
  have hS2 : 0 ≤ S₂ := nonneg_of_mul_nonneg_right (hb ▸ sum_nonneg fun _ _ ↦ sq_nonneg _) hP_pos
  have hcs_sq : (∑ r : ZMod P, ‖a r‖ * ‖b r‖) ^ 2 ≤ ((P : ℝ) * Real.sqrt S₁ * Real.sqrt S₂) ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq univ (fun r ↦ ‖a r‖) (fun r ↦ ‖b r‖)).trans_eq (by
      rw [ha, hb, mul_pow, mul_pow, Real.sq_sqrt hS1, Real.sq_sqrt hS2]; ring)
  have hcs := le_of_sq_le_sq hcs_sq (by positivity)
  have hsum_c : ∑ r : ZMod P, ‖c r‖ ≤ M * ∑ r : ZMod P, ‖a r‖ * ‖b r‖ :=
    (sum_le_sum fun r _ ↦ hc r).trans_eq (mul_sum _ _ _).symm
  calc
    ‖(P : ℂ)⁻¹ * ∑ r : ZMod P, c r‖ = (P : ℝ)⁻¹ * ‖∑ r : ZMod P, c r‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (P : ℝ)⁻¹ * (M * ∑ r : ZMod P, ‖a r‖ * ‖b r‖) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_c) (by positivity)
    _ ≤ (P : ℝ)⁻¹ * (M * ((P : ℝ) * Real.sqrt S₁ * Real.sqrt S₂)) := by gcongr
    _ = M * Real.sqrt S₁ * Real.sqrt S₂ := by field_simp [hP_pos.ne']

/-- Trilinear `3`-AP count bound via Cauchy–Schwarz and Parseval when `h` has zero mean on odd-order
`ZMod P`. -/
theorem threeAPCount_le_max_fourierCoeff_mul_l2 {P : ℕ} [NeZero P] (hP : Nat.Coprime 2 P)
    (f g h : ZMod P → ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hh0 : fourierCoeff P h 0 = 0)
    (hM : ∀ r : ZMod P, r ≠ 0 → ‖fourierCoeff P h r‖ ≤ M) :
    ‖threeAPCount P f g h‖ ≤
      M * Real.sqrt (∑ x : ZMod P, ‖f x‖ ^ 2) * Real.sqrt (∑ x : ZMod P, ‖g x‖ ^ 2) := by
  rw [threeAPCount_eq_fourierCoeff]
  refine cauchy_schwarz_fourier_l2 hM0 (parseval_fourierCoeff P f) (parseval_fourierCoeff P g)
    fun r ↦ ?_
  rw [norm_mul, norm_mul]
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [mul_zero, hh0, norm_zero]; positivity
  · exact (mul_le_mul_of_nonneg_left (hM _ (neg_two_mul_ne_zero hP hr))
      (by positivity)).trans_eq (by ring)

/-- Trilinear `3`-AP count bound via Cauchy–Schwarz and Parseval when `f` has zero mean on odd-order
`ZMod P`. -/
theorem threeAPCount_le_max_fourierCoeff_mul_l2_left {P : ℕ} [NeZero P] (hP : Nat.Coprime 2 P)
    (f g h : ZMod P → ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hf0 : fourierCoeff P f 0 = 0)
    (hM : ∀ r : ZMod P, r ≠ 0 → ‖fourierCoeff P f r‖ ≤ M) :
    ‖threeAPCount P f g h‖ ≤
      M * Real.sqrt (∑ x : ZMod P, ‖g x‖ ^ 2) * Real.sqrt (∑ x : ZMod P, ‖h x‖ ^ 2) := by
  rw [threeAPCount_eq_fourierCoeff]
  have hb : ∑ r : ZMod P, ‖fourierCoeff P h (-2 * r)‖ ^ 2 = (P : ℝ) * ∑ x : ZMod P, ‖h x‖ ^ 2 :=
    (Fintype.sum_bijective _ (neg_two_mul_bijective hP) _ _ fun _ ↦ rfl).trans
      (parseval_fourierCoeff P h)
  refine cauchy_schwarz_fourier_l2 hM0 (parseval_fourierCoeff P g) hb fun r ↦ ?_
  rw [norm_mul, norm_mul]
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [hf0, norm_zero, zero_mul]; positivity
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM r hr) (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)

/-- Trilinear `3`-AP count bound via Cauchy–Schwarz and Parseval when `g` has zero mean on odd-order
`ZMod P`. -/
theorem threeAPCount_le_max_fourierCoeff_mul_l2_mid {P : ℕ} [NeZero P] (hP : Nat.Coprime 2 P)
    (f g h : ZMod P → ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hg0 : fourierCoeff P g 0 = 0)
    (hM : ∀ r : ZMod P, r ≠ 0 → ‖fourierCoeff P g r‖ ≤ M) :
    ‖threeAPCount P f g h‖ ≤
      M * Real.sqrt (∑ x : ZMod P, ‖f x‖ ^ 2) * Real.sqrt (∑ x : ZMod P, ‖h x‖ ^ 2) := by
  rw [threeAPCount_comm_left_mid]
  exact threeAPCount_le_max_fourierCoeff_mul_l2_left hP g f h hM0 hg0 hM

end FourierZMod

/-! ### 2. Indicator and balanced indicator of `A ⊆ Icc 1 N` on `ZMod (2 * N + 1)` -/

section BalancedFunction

/-- Indicator function on `ZMod P` of the canonical representatives `{0, ..., P - 1}` belonging to
`S : Finset ℕ`. -/
noncomputable def finsetInd (P : ℕ) (S : Finset ℕ) (x : ZMod P) : ℂ :=
  if x.val ∈ S then 1 else 0

/-- Definitional unfolding of `ZMod.finsetInd`. -/
theorem finsetInd_def (P : ℕ) (S : Finset ℕ) (x : ZMod P) :
    finsetInd P S x = if x.val ∈ S then 1 else 0 := by rfl

@[simp, grind =]
theorem finsetInd_empty (P : ℕ) (x : ZMod P) : finsetInd P ∅ x = 0 := by
  simp [finsetInd]

@[simp, grind =]
theorem finsetInd_natCast {P : ℕ} (S : Finset ℕ) {n : ℕ} (hn : n < P) :
    finsetInd P S (n : ZMod P) = if n ∈ S then 1 else 0 := by
  simp [finsetInd, ZMod.val_natCast_of_lt hn]

private lemma sum_finsetInd_mul {P : ℕ} [NeZero P] {S : Finset ℕ} (hS : S ⊆ Finset.range P)
    (φ : ZMod P → ℂ) : ∑ x : ZMod P, finsetInd P S x * φ x = ∑ a ∈ S, φ (a : ZMod P) := by
  have hsplit : ∑ x : ZMod P, finsetInd P S x * φ x =
      ∑ x ∈ univ.filter (fun x : ZMod P ↦ x.val ∈ S), φ x := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun x _ ↦ by by_cases hx : x.val ∈ S <;> simp [finsetInd, hx]
  rw [hsplit]
  symm
  refine Finset.sum_bij (s := S) (t := univ.filter (fun x : ZMod P ↦ x.val ∈ S))
    (fun a _ ↦ (a : ZMod P))
    (fun a ha ↦ by simp [ZMod.val_natCast_of_lt (mem_range.mp (hS ha)), ha]) ?_
    (fun x hx ↦ ⟨x.val, (mem_filter.mp hx).2, ZMod.natCast_zmod_val x⟩) fun _ _ ↦ rfl
  intro a₁ ha₁ a₂ ha₂ heq
  have hval := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt (mem_range.mp (hS ha₁)),
    ZMod.val_natCast_of_lt (mem_range.mp (hS ha₂))] at hval

/-- Fourier evaluation of `ZMod.finsetInd P S` when `S ⊆ Finset.range P`. -/
theorem fourierCoeff_finsetInd {P : ℕ} [NeZero P] {S : Finset ℕ} (hS : S ⊆ Finset.range P)
    (r : ZMod P) : fourierCoeff P (finsetInd P S) r =
      ∑ a ∈ S, (ZMod.stdAddChar (N := P) (r * (a : ZMod P)) : ℂ) := by
  simpa [fourierCoeff] using sum_finsetInd_mul hS fun x ↦ (ZMod.stdAddChar (N := P) (r * x) : ℂ)

/-- Zeroth Fourier mode of `ZMod.finsetInd P S` when `S ⊆ Finset.range P`. -/
theorem fourierCoeff_finsetInd_at_zero {P : ℕ} [NeZero P] {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    fourierCoeff P (finsetInd P S) 0 = (#S : ℂ) := by
  simp [fourierCoeff_finsetInd hS]

/-- `L^2` norm squared of `ZMod.finsetInd P S` when `S ⊆ Finset.range P`. -/
theorem sum_norm_sq_finsetInd {P : ℕ} [NeZero P] {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    ∑ x : ZMod P, ‖finsetInd P S x‖ ^ 2 = (#S : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ x : ZMod P, (‖finsetInd P S x‖ : ℂ) ^ 2 = finsetInd P S x * 1 := fun x ↦ by
    by_cases hx : x.val ∈ S <;> simp [finsetInd, hx]
  simp_rw [h1]
  simpa using sum_finsetInd_mul hS (fun _ ↦ (1 : ℂ))

private lemma zmod_threeAP_iff_nat {N a b c : ℕ}
    (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) (hc : c ∈ Finset.Icc 1 N)
    (heq : (a : ZMod (2 * N + 1)) + c = 2 * b) : a + c = b + b := by
  rw [mem_Icc] at ha hb hc
  have hmod : (((a : ℤ) + c - 2 * b : ℤ) : ZMod (2 * N + 1)) = 0 := by
    push_cast; linear_combination heq
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := hmod
  push_cast at hk
  have hk0 : k = 0 := by nlinarith
  have hz : (a : ℤ) + c - 2 * b = 0 := by rw [hk, hk0, mul_zero]
  omega

/-- Wrap-around-free `3`-AP count: for any `3`-AP-free subset `A ⊆ Finset.Icc 1 N`, the cyclic
`3`-AP count of `ZMod.finsetInd (2 * N + 1) A` on `ZMod (2 * N + 1)` equals `#A`. -/
theorem threeAPCount_finsetInd_eq_card {N : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_ap : ThreeAPFree (A : Set ℕ)) :
    threeAPCount (2 * N + 1) (finsetInd (2 * N + 1) A)
      (finsetInd (2 * N + 1) A) (finsetInd (2 * N + 1) A) = (#A : ℂ) := by
  have hA_range : A ⊆ Finset.range (2 * N + 1) := fun a ha ↦
    mem_range.mpr (by have := mem_Icc.mp (hA_sub ha); omega)
  rw [threeAPCount_def]
  have hinner : ∀ x y : ZMod (2 * N + 1),
      finsetInd (2 * N + 1) A x * finsetInd (2 * N + 1) A (2 * y - x) * finsetInd (2 * N + 1) A y =
        if x = y then finsetInd (2 * N + 1) A y * 1 else 0 := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · rw [show 2 * x - x = x by ring]; by_cases hx : x.val ∈ A <;> simp [finsetInd, hx]
    · simp only [hxy, ↓reduceIte]
      by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A <;> by_cases hz : (2 * y - x).val ∈ A
      · exfalso
        have hmod : (x.val : ZMod (2 * N + 1)) + (2 * y - x).val = 2 * y.val := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        have heq_val :=
          hA_ap hx hy hz (zmod_threeAP_iff_nat (hA_sub hx) (hA_sub hy) (hA_sub hz) hmod)
        exact hxy (by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, heq_val])
      all_goals simp [finsetInd, hx, hy, hz]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hsum : ∀ y : ZMod (2 * N + 1),
      (∑ x : ZMod (2 * N + 1), if x = y then finsetInd (2 * N + 1) A y * 1 else 0) =
        finsetInd (2 * N + 1) A y * 1 := fun y ↦ by rw [Finset.sum_ite_eq']; simp
  simp_rw [hsum]
  simpa using sum_finsetInd_mul hA_range (fun _ ↦ (1 : ℂ))

/-- Lower bound `N ^ 2 / 2` on the cyclic `3`-AP count of `Finset.Icc 1 N` inside `ZMod (2 * N + 1)`
obtained by counting same-parity endpoint pairs `(a, c)`. -/
theorem le_re_threeAPCount_finsetInd_Icc (N : ℕ) :
    (N : ℝ) ^ 2 / 2 ≤
      (threeAPCount (2 * N + 1) (finsetInd (2 * N + 1) (Finset.Icc 1 N))
        (finsetInd (2 * N + 1) (Finset.Icc 1 N)) (finsetInd (2 * N + 1) (Finset.Icc 1 N))).re := by
  let I := Finset.Icc 1 N
  let E := I.filter (fun n ↦ n % 2 = 0)
  let O := I.filter (fun n ↦ n % 2 ≠ 0)
  let Pset := (E ×ˢ E) ∪ (O ×ˢ O)
  have hEO_disj : Disjoint (E ×ˢ E) (O ×ˢ O) := Finset.disjoint_left.mpr fun ⟨_, _⟩ hE hO ↦ by
    simp only [E, O, mem_product, mem_filter] at hE hO; exact hO.1.2 hE.1.2
  have hsq_bound : (N : ℝ) ^ 2 / 2 ≤ (#Pset : ℝ) := by
    have hcard_EO : #E + #O = N := by rw [Finset.card_filter_add_card_filter_not]; simp [I]
    rw [show #Pset = #E ^ 2 + #O ^ 2 by
      rw [card_union_of_disjoint hEO_disj, card_product, card_product, sq, sq]]
    have hsumR : (#E : ℝ) + (#O : ℝ) = N := by exact_mod_cast hcard_EO
    push_cast; nlinarith [sq_nonneg ((#E : ℝ) - (#O : ℝ))]
  let toPair : ℕ × ℕ → ZMod (2 * N + 1) × ZMod (2 * N + 1) :=
    fun p ↦ ((p.1 : ZMod (2 * N + 1)), (((p.1 + p.2) / 2 : ℕ) : ZMod (2 * N + 1)))
  have hmem_Pset : ∀ {a c : ℕ}, (a, c) ∈ Pset →
      1 ≤ a ∧ a ≤ N ∧ 1 ≤ c ∧ c ≤ N ∧ a % 2 = c % 2 := fun hac ↦ by
    dsimp only [Pset, E, O] at hac
    rw [mem_union, mem_product, mem_product, mem_filter, mem_filter, mem_filter, mem_filter,
      mem_Icc, mem_Icc] at hac
    rcases hac with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ | ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ <;> omega
  have h_inj : Set.InjOn toPair (Pset : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ heq
    obtain ⟨_, _, _, _, _⟩ := hmem_Pset (mem_coe.mp h₁)
    obtain ⟨_, _, _, _, _⟩ := hmem_Pset (mem_coe.mp h₂)
    have hfst := congrArg (fun z ↦ ZMod.val z.1) heq
    have hsnd := congrArg (fun z ↦ ZMod.val z.2) heq
    dsimp [toPair] at hfst hsnd
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hfst hsnd
    ext <;> omega
  let good : Finset (ZMod (2 * N + 1) × ZMod (2 * N + 1)) :=
    Finset.univ.filter fun xy ↦ xy.1.val ∈ I ∧ (2 * xy.2 - xy.1).val ∈ I ∧ xy.2.val ∈ I
  have hmaps : Pset.image toPair ⊆ good := by
    intro xy hxy
    obtain ⟨⟨a, c⟩, hac, rfl⟩ := mem_image.mp hxy
    obtain ⟨ha1, haN, hc1, hcN, _⟩ := hmem_Pset hac
    have h2y_x : 2 * (((a + c) / 2 : ℕ) : ZMod (2 * N + 1)) - (a : ZMod (2 * N + 1)) =
        (c : ZMod (2 * N + 1)) := by
      have hcast : ((2 * ((a + c) / 2) : ℕ) : ZMod (2 * N + 1)) =
          ((a + c : ℕ) : ZMod (2 * N + 1)) := by congr 1; omega
      push_cast at hcast ⊢; linear_combination hcast
    simp only [good, mem_filter, mem_univ, true_and, toPair, I, mem_Icc]
    exact ⟨by rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨ha1, haN⟩,
      by rw [h2y_x, ZMod.val_natCast_of_lt (by omega)]; exact ⟨hc1, hcN⟩,
      by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
  have hre_eq : (threeAPCount (2 * N + 1) (finsetInd (2 * N + 1) I)
      (finsetInd (2 * N + 1) I) (finsetInd (2 * N + 1) I)).re = (#good : ℝ) := by
    rw [threeAPCount_def, ← Fintype.sum_prod_type', Complex.re_sum]
    have hterm : ∀ xy : ZMod (2 * N + 1) × ZMod (2 * N + 1),
        (finsetInd (2 * N + 1) I xy.1 * finsetInd (2 * N + 1) I (2 * xy.2 - xy.1) *
          finsetInd (2 * N + 1) I xy.2).re =
          if xy.1.val ∈ I ∧ (2 * xy.2 - xy.1).val ∈ I ∧ xy.2.val ∈ I then (1 : ℝ) else 0 := by
      rintro ⟨x, y⟩
      by_cases hx : x.val ∈ I <;> by_cases hz : (2 * y - x).val ∈ I <;>
        by_cases hy : y.val ∈ I <;> simp [finsetInd, hx, hz, hy]
    simp_rw [hterm, ← Finset.sum_filter]; simp [good]
  rw [hre_eq]
  exact hsq_bound.trans (Nat.cast_le.mpr ((Finset.card_image_of_injOn h_inj).symm ▸
    Finset.card_le_card hmaps))

/-- Balanced indicator `1_A - (#A / N) • 1_{Icc 1 N}` of a subset `A ⊆ Finset.Icc 1 N` embedded
into `ZMod (2 * N + 1)`. -/
noncomputable def balancedInd (N : ℕ) (A : Finset ℕ) : ZMod (2 * N + 1) → ℂ :=
  finsetInd (2 * N + 1) A - ((#A : ℝ) / N) • finsetInd (2 * N + 1) (Finset.Icc 1 N)

/-- Definitional unfolding of `ZMod.balancedInd`. -/
theorem balancedInd_def (N : ℕ) (A : Finset ℕ) :
    balancedInd N A =
      finsetInd (2 * N + 1) A - ((#A : ℝ) / N) • finsetInd (2 * N + 1) (Finset.Icc 1 N) := by rfl

@[simp]
theorem balancedInd_apply (N : ℕ) (A : Finset ℕ) (x : ZMod (2 * N + 1)) :
    balancedInd N A x = finsetInd (2 * N + 1) A x -
      (((#A : ℝ) / N : ℝ) : ℂ) * finsetInd (2 * N + 1) (Finset.Icc 1 N) x := by
  simp [balancedInd, Complex.real_smul]

@[simp]
theorem balancedInd_empty (N : ℕ) : balancedInd N ∅ = 0 := by
  ext x; simp [balancedInd]

/-- For `1 ≤ N` and `A ⊆ Finset.Icc 1 N`, the balanced indicator `ZMod.balancedInd N A` has zero
mean (vanishing zeroth Fourier coefficient) on `ZMod (2 * N + 1)`. -/
theorem fourierCoeff_balancedInd_at_zero {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) :
    fourierCoeff (2 * N + 1) (balancedInd N A) 0 = 0 := by
  have hA_range : A ⊆ Finset.range (2 * N + 1) := fun a ha ↦
    mem_range.mpr (by have := mem_Icc.mp (hA_sub ha); omega)
  have hI_range : Finset.Icc 1 N ⊆ Finset.range (2 * N + 1) := fun a ha ↦
    mem_range.mpr (by have := mem_Icc.mp ha; omega)
  rw [balancedInd_def, fourierCoeff_sub, fourierCoeff_real_smul,
    fourierCoeff_finsetInd_at_zero hA_range, fourierCoeff_finsetInd_at_zero hI_range,
    Nat.card_Icc, show N + 1 - 1 = N by omega]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [div_mul_cancel₀ _ hN0, sub_self]

private lemma threeAPCount_expand_diff (P : ℕ) [NeZero P] (α : ℝ) (fI g : ZMod P → ℂ) :
    threeAPCount P (α • fI + g) (α • fI + g) (α • fI + g) -
        ((α ^ 3 : ℝ) : ℂ) * threeAPCount P fI fI fI =
      ((α ^ 2 : ℝ) : ℂ) * threeAPCount P g fI fI +
        (α : ℂ) * threeAPCount P (α • fI + g) g fI +
        threeAPCount P (α • fI + g) (α • fI + g) g := by
  set fA := α • fI + g
  have h1 : threeAPCount P fA fA fA - (α : ℂ) * threeAPCount P fA fA fI =
      threeAPCount P fA fA g := by
    conv_lhs => arg 1; arg 4; rw [show fA = α • fI + g from rfl]
    rw [threeAPCount_add_right, threeAPCount_real_smul_right]; ring
  have h2 : (α : ℂ) * threeAPCount P fA fA fI - ((α ^ 2 : ℝ) : ℂ) *
      threeAPCount P fA fI fI = (α : ℂ) * threeAPCount P fA g fI := by
    conv_lhs => arg 1; arg 2; arg 3; rw [show fA = α • fI + g from rfl]
    rw [threeAPCount_add_mid, threeAPCount_real_smul_mid]; push_cast; ring
  have h3 : ((α ^ 2 : ℝ) : ℂ) * threeAPCount P fA fI fI -
      ((α ^ 3 : ℝ) : ℂ) * threeAPCount P fI fI fI =
      ((α ^ 2 : ℝ) : ℂ) * threeAPCount P g fI fI := by
    conv_lhs => arg 1; arg 2; arg 2; rw [show fA = α • fI + g from rfl]
    rw [threeAPCount_add_left, threeAPCount_real_smul_left]; push_cast; ring
  linear_combination h1 + h2 + h3

/-- **Large nonzero Fourier coefficient of the balanced indicator**: for `1 ≤ N` and a nonempty
`3`-AP-free subset `A ⊆ Finset.Icc 1 N` of density `α = #A / N`, there exists a nonzero frequency
`r ≠ 0` in `ZMod (2 * N + 1)` satisfying
`(α ^ 2 * N - 2) / 6 ≤ ‖fourierCoeff (2 * N + 1) (balancedInd N A) r‖`. -/
theorem exists_ne_zero_norm_fourierCoeff_ge {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_ne : A.Nonempty) (hA_ap : ThreeAPFree (A : Set ℕ)) :
    ∃ r : ZMod (2 * N + 1), r ≠ 0 ∧
      (((#A : ℝ) / N) ^ 2 * N - 2) / 6 ≤ ‖fourierCoeff (2 * N + 1) (balancedInd N A) r‖ := by
  let α : ℝ := (#A : ℝ) / N
  let fA := finsetInd (2 * N + 1) A
  let fI := finsetInd (2 * N + 1) (Finset.Icc 1 N)
  let g := balancedInd N A
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hN_pos
  have hα_le_one : α ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr
    (by simpa using Finset.card_le_card hA_sub : #A ≤ N))
  have hA_range : A ⊆ Finset.range (2 * N + 1) := fun a ha ↦
    mem_range.mpr (by have := mem_Icc.mp (hA_sub ha); omega)
  have hI_range : Finset.Icc 1 N ⊆ Finset.range (2 * N + 1) := fun a ha ↦
    mem_range.mpr (by have := mem_Icc.mp ha; omega)
  have hcard_I : #(Finset.Icc 1 N) = N := by simp
  have hP_cop : Nat.Coprime 2 (2 * N + 1) := by rw [Nat.coprime_comm]; simp
  have hg0 : fourierCoeff (2 * N + 1) g 0 = 0 := fourierCoeff_balancedInd_at_zero hN hA_sub
  have hne_one : (1 : ZMod (2 * N + 1)) ≠ 0 := by
    have : Fact (1 < 2 * N + 1) := ⟨by omega⟩; exact one_ne_zero
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := Finset.exists_max_image
    (Finset.univ.erase (0 : ZMod (2 * N + 1))) (fun r ↦ ‖fourierCoeff (2 * N + 1) g r‖)
    ⟨1, mem_erase.mpr ⟨hne_one, mem_univ _⟩⟩
  let M : ℝ := ‖fourierCoeff (2 * N + 1) g r₀‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM_bound : ∀ r : ZMod (2 * N + 1), r ≠ 0 → ‖fourierCoeff (2 * N + 1) g r‖ ≤ M :=
    fun r hr ↦ hr₀_max r (mem_erase.mpr ⟨hr, mem_univ _⟩)
  have hl2_fA : ∑ x : ZMod (2 * N + 1), ‖fA x‖ ^ 2 = α * N := by
    rw [sum_norm_sq_finsetInd hA_range]; dsimp [α]; rw [div_mul_cancel₀ _ hN_pos.ne']
  have hl2_fI : ∑ x : ZMod (2 * N + 1), ‖fI x‖ ^ 2 = N := by
    rw [sum_norm_sq_finsetInd hI_range, hcard_I]
  have hb1 : ‖threeAPCount (2 * N + 1) g fI fI‖ ≤ M * N := by
    have h := threeAPCount_le_max_fourierCoeff_mul_l2_left hP_cop g fI fI hM0 hg0 hM_bound
    rwa [hl2_fI, mul_assoc, Real.mul_self_sqrt hN_pos.le] at h
  have hb2 : ‖threeAPCount (2 * N + 1) fA g fI‖ ≤ M * Real.sqrt α * N := by
    have h := threeAPCount_le_max_fourierCoeff_mul_l2_mid hP_cop fA g fI hM0 hg0 hM_bound
    rwa [hl2_fA, hl2_fI, Real.sqrt_mul hα_pos.le, mul_assoc M, mul_assoc (Real.sqrt α),
      Real.mul_self_sqrt hN_pos.le, ← mul_assoc] at h
  have hb3 : ‖threeAPCount (2 * N + 1) fA fA g‖ ≤ M * α * N := by
    have h := threeAPCount_le_max_fourierCoeff_mul_l2 hP_cop fA fA g hM0 hg0 hM_bound
    rwa [hl2_fA, mul_assoc, Real.mul_self_sqrt (mul_nonneg hα_pos.le hN_pos.le), ← mul_assoc] at h
  have hnorm_diff : ‖threeAPCount (2 * N + 1) fA fA fA -
      ((α ^ 3 : ℝ) : ℂ) * threeAPCount (2 * N + 1) fI fI fI‖ ≤ 3 * α * M * N := by
    have hfA_eq : fA = α • fI + g := by dsimp [g, balancedInd, α, fA, fI]; abel
    rw [hfA_eq, threeAPCount_expand_diff (2 * N + 1) α fI g, ← hfA_eq]
    have h1 := norm_add_le (((α ^ 2 : ℝ) : ℂ) * threeAPCount (2 * N + 1) g fI fI +
      (α : ℂ) * threeAPCount (2 * N + 1) fA g fI) (threeAPCount (2 * N + 1) fA fA g)
    have h2 := norm_add_le (((α ^ 2 : ℝ) : ℂ) * threeAPCount (2 * N + 1) g fI fI)
      ((α : ℂ) * threeAPCount (2 * N + 1) fA g fI)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg α),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at h2
    have hα_sq_le : α ^ 2 ≤ α := by nlinarith
    have hα_sqrt_le : α * Real.sqrt α ≤ α :=
      mul_le_of_le_one_right hα_pos.le (Real.sqrt_le_one.mpr hα_le_one)
    have ht1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg α)
    have ht2 := mul_le_mul_of_nonneg_left hb2 hα_pos.le
    have h3le : (α ^ 2 + α * Real.sqrt α + α) * (M * N) ≤ 3 * α * M * N := by
      nlinarith [mul_nonneg hM0 hN_pos.le]
    linarith [show (α ^ 2 + α * Real.sqrt α + α) * (M * N) =
      α ^ 2 * (M * N) + α * (M * Real.sqrt α * N) + M * α * N by ring]
  have hdiff_le : α ^ 3 * ((N : ℝ) ^ 2 / 2) - α * N ≤ 3 * α * M * N := by
    have hA_eq : (#A : ℝ) = α * N := by dsimp [α]; rw [div_mul_cancel₀ _ hN_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (le_re_threeAPCount_finsetInd_Icc N)
      (pow_nonneg hα_pos.le 3)
    have hre_val : (((α ^ 3 : ℝ) : ℂ) * threeAPCount (2 * N + 1) fI fI fI -
        threeAPCount (2 * N + 1) fA fA fA).re =
        α ^ 3 * (threeAPCount (2 * N + 1) fI fI fI).re - α * N := by
      dsimp only [fA, fI]
      rw [threeAPCount_finsetInd_eq_card hA_sub hA_ap, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.natCast_re, hA_eq]
    exact (le_trans (by linarith) (Complex.re_le_norm _)).trans
      ((norm_sub_rev _ _).trans_le hnorm_diff)
  refine ⟨r₀, (mem_erase.mp hr₀_mem).1, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### 3. Concrete small-modulus evaluations -/

/-- On `ZMod 5` (`N = 2`), the `3`-AP-free pair `{1, 2} ⊆ Finset.Icc 1 2` has cyclic `3`-AP count
equal to `2`. -/
theorem threeAPCount_finsetInd_five_pair :
    threeAPCount 5 (finsetInd 5 {1, 2}) (finsetInd 5 {1, 2}) (finsetInd 5 {1, 2}) = 2 := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
  have hap : ThreeAPFree (({1, 2} : Finset ℕ) : Set ℕ) := by decide
  simpa using threeAPCount_finsetInd_eq_card (N := 2) hsub hap

/-- On `ZMod 9` (`N = 4`), the `3`-AP-free triple `{1, 2, 4} ⊆ Finset.Icc 1 4` has a strictly
positive nonzero Fourier mode of `ZMod.balancedInd 4 {1, 2, 4}` of magnitude at least `1 / 24`. -/
theorem exists_ne_zero_norm_fourierCoeff_nine_triple :
    ∃ r : ZMod 9, r ≠ 0 ∧ (1 : ℝ) / 24 ≤ ‖fourierCoeff 9 (balancedInd 4 {1, 2, 4}) r‖ := by
  have hsub : ({1, 2, 4} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
  have hne : ({1, 2, 4} : Finset ℕ).Nonempty := by decide
  have hap : ThreeAPFree (({1, 2, 4} : Finset ℕ) : Set ℕ) := by decide
  obtain ⟨r, hr, hge⟩ := exists_ne_zero_norm_fourierCoeff_ge (N := 4) (by decide) hsub hne hap
  refine ⟨r, hr, ?_⟩
  have hcard : #({1, 2, 4} : Finset ℕ) = 3 := by decide
  rw [hcard] at hge
  exact (by norm_num : (1 : ℝ) / 24 ≤ (((3 : ℕ) : ℝ) / (4 : ℕ)) ^ 2 * (4 : ℕ) / 6 - 2 / 6).trans
    (by simpa [sub_div] using hge)

end BalancedFunction

end ZMod

end
