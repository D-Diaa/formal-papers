module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjunctive Multiplication, Residuation, and Power Sums on `ℝ≥0∞`

This module develops the foundational algebraic and order-theoretic operations on the extended
nonnegative real numbers `ℝ≥0∞` equipped with conjunctive multiplication `(*)`, De Morgan inversion
`⁻¹`, disjunctive multiplication (`ENNReal.cotensor`), multiplicative implication
(`ENNReal.mulImp`), and the `p`-power sum (`ENNReal.pAdd`) and harmonic `p`-cosum
(`ENNReal.pCoadd`) families for `p ∈ (0, ∞]`.

At the finite endpoint `p = 1` and the tropical endpoint `p = ⊤`, `ENNReal.pAdd` recovers ordinary
addition and `max` (`(⊔)`), while `ENNReal.pCoadd` recovers the harmonic sum and `min` (`(⊓)`).
Together with `(*)` and `ENNReal.cotensor`, these operations form an isomix linearly distributive
and residuated structure on `ℝ≥0∞`.

## Main declarations

- `ENNReal.cotensor`, `ENNReal.mulImp`, `ENNReal.pAdd`, `ENNReal.pCoadd`
- `ENNReal.cotensor_linear_distrib`, `ENNReal.mul_le_cotensor`, `ENNReal.pos_cotensor_iff`
- `ENNReal.mul_le_iff_le_mulImp`, `ENNReal.mulImp_trans`, `ENNReal.mulImp_mul_le`,
  `ENNReal.mulImp_mulImp`, `ENNReal.one_le_mulImp_iff`, `ENNReal.mulImp_inv_le_swap`,
  `ENNReal.mulImp_of_pos_of_ne_top`
- `ENNReal.pAdd_assoc`, `ENNReal.pCoadd_assoc`, `ENNReal.pAdd_self`, `ENNReal.pCoadd_self`,
  `ENNReal.sup_le_pAdd`, `ENNReal.pCoadd_le_inf`,
  `ENNReal.pAdd_le_pAdd_of_le`, `ENNReal.pCoadd_le_pCoadd_of_le`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-! ### Core definitions -/

/-- Disjunctive multiplication (cotensor) on `ℝ≥0∞`, defined as the De Morgan dual
`(a⁻¹ * b⁻¹)⁻¹` of multiplication; it agrees with `a * b` except that `cotensor 0 ⊤ = ⊤`
and `cotensor ⊤ 0 = ⊤`. -/
noncomputable def cotensor (a b : ℝ≥0∞) : ℝ≥0∞ :=
  (a⁻¹ * b⁻¹)⁻¹

/-- Definitional unfolding of `ENNReal.cotensor`. -/
theorem cotensor_def (a b : ℝ≥0∞) : cotensor a b = (a⁻¹ * b⁻¹)⁻¹ :=
  rfl

/-- Multiplicative implication (residuation) on `ℝ≥0∞`, defined by `(a * b⁻¹)⁻¹` so that
`a * b ≤ c ↔ a ≤ mulImp b c` holds unconditionally. -/
noncomputable def mulImp (a b : ℝ≥0∞) : ℝ≥0∞ :=
  (a * b⁻¹)⁻¹

/-- Definitional unfolding of `ENNReal.mulImp`. -/
theorem mulImp_def (a b : ℝ≥0∞) : mulImp a b = (a * b⁻¹)⁻¹ :=
  rfl

/-- The `p`-power sum on `ℝ≥0∞`: `a ⊔ b` when `p = ⊤`, and
`(a ^ p.toReal + b ^ p.toReal) ^ p.toReal⁻¹` otherwise. -/
noncomputable def pAdd (p a b : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ⊤ then a ⊔ b else (a ^ p.toReal + b ^ p.toReal) ^ p.toReal⁻¹

/-- Definitional unfolding of `ENNReal.pAdd`. -/
theorem pAdd_def (p a b : ℝ≥0∞) :
    pAdd p a b = if p = ⊤ then a ⊔ b else (a ^ p.toReal + b ^ p.toReal) ^ p.toReal⁻¹ :=
  rfl

/-- The harmonic `p`-sum on `ℝ≥0∞`, defined as the De Morgan dual `(pAdd p a⁻¹ b⁻¹)⁻¹` of
`ENNReal.pAdd`. -/
noncomputable def pCoadd (p a b : ℝ≥0∞) : ℝ≥0∞ :=
  (pAdd p a⁻¹ b⁻¹)⁻¹

/-- Definitional unfolding of `ENNReal.pCoadd`. -/
theorem pCoadd_def (p a b : ℝ≥0∞) : pCoadd p a b = (pAdd p a⁻¹ b⁻¹)⁻¹ :=
  rfl

/-! ### Disjunctive multiplication (`cotensor`) -/

/-- Disjunctive multiplication is commutative. -/
theorem cotensor_comm (a b : ℝ≥0∞) : cotensor a b = cotensor b a := by
  rw [cotensor_def, cotensor_def, mul_comm]

/-- Disjunctive multiplication is associative. -/
theorem cotensor_assoc (a b c : ℝ≥0∞) :
    cotensor (cotensor a b) c = cotensor a (cotensor b c) := by
  simp only [cotensor_def, inv_inv, mul_assoc]

/-- `1` is a right unit for `ENNReal.cotensor`. -/
@[simp, grind =]
theorem cotensor_one (a : ℝ≥0∞) : cotensor a 1 = a := by
  rw [cotensor_def, inv_one, mul_one, inv_inv]

/-- `1` is a left unit for `ENNReal.cotensor`. -/
@[simp, grind =]
theorem one_cotensor (a : ℝ≥0∞) : cotensor 1 a = a := by
  rw [cotensor_comm, cotensor_one]

/-- `⊤` is a right absorbing element for `ENNReal.cotensor`. -/
@[simp, grind =]
theorem cotensor_top (a : ℝ≥0∞) : cotensor a ⊤ = ⊤ := by
  rw [cotensor_def, inv_top, mul_zero, inv_zero]

/-- `⊤` is a left absorbing element for `ENNReal.cotensor`. -/
@[simp, grind =]
theorem top_cotensor (a : ℝ≥0∞) : cotensor ⊤ a = ⊤ := by
  rw [cotensor_comm, cotensor_top]

/-- `cotensor 0 0 = 0`. -/
@[simp, grind =]
theorem zero_cotensor_zero : cotensor 0 0 = 0 := by
  rw [cotensor_def, inv_zero, top_mul_top, inv_top]

/-- `cotensor a 0 = 0` when `a ≠ ⊤`. -/
theorem cotensor_zero_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) : cotensor a 0 = 0 := by
  rw [cotensor_def, inv_zero, mul_top (ENNReal.inv_ne_zero.mpr ha), inv_top]

/-- `cotensor 0 a = 0` when `a ≠ ⊤`. -/
theorem zero_cotensor_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) : cotensor 0 a = 0 := by
  rw [cotensor_comm, cotensor_zero_of_ne_top ha]

/-- Explicit value of `cotensor a 0`. -/
theorem cotensor_zero (a : ℝ≥0∞) : cotensor a 0 = if a = ⊤ then ⊤ else 0 := by
  split_ifs with ha
  · subst ha; exact top_cotensor 0
  · exact cotensor_zero_of_ne_top ha

/-- Explicit value of `cotensor 0 a`. -/
theorem zero_cotensor (a : ℝ≥0∞) : cotensor 0 a = if a = ⊤ then ⊤ else 0 := by
  rw [cotensor_comm, cotensor_zero]

/-- Inversion exchanges `ENNReal.cotensor` and multiplication. -/
@[simp, grind =]
theorem inv_cotensor (a b : ℝ≥0∞) : (cotensor a b)⁻¹ = a⁻¹ * b⁻¹ := by
  rw [cotensor_def, inv_inv]

/-- `cotensor a⁻¹ b⁻¹ = (a * b)⁻¹`. -/
theorem cotensor_inv_inv (a b : ℝ≥0∞) : cotensor a⁻¹ b⁻¹ = (a * b)⁻¹ := by
  rw [cotensor_def, inv_inv, inv_inv]

/-- `ENNReal.cotensor` agrees with multiplication whenever neither `(0, ⊤)` nor `(⊤, 0)` occurs. -/
theorem cotensor_eq_mul {a b : ℝ≥0∞} (ha : a ≠ 0 ∨ b ≠ ⊤) (hb : a ≠ ⊤ ∨ b ≠ 0) :
    cotensor a b = a * b := by
  rw [cotensor_def, ← ENNReal.mul_inv (by simpa) (by simpa), inv_inv]

/-- `ENNReal.cotensor` agrees with multiplication when both factors are nonzero. -/
theorem cotensor_eq_mul_of_ne_zero {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    cotensor a b = a * b :=
  cotensor_eq_mul (Or.inl ha) (Or.inr hb)

/-- `ENNReal.cotensor` agrees with multiplication when both factors are finite. -/
theorem cotensor_eq_mul_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    cotensor a b = a * b :=
  cotensor_eq_mul (Or.inr hb) (Or.inl ha)

/-- Linear distributivity of multiplication over `ENNReal.cotensor`:
`cotensor a b * c ≤ cotensor a (b * c)`. -/
theorem cotensor_linear_distrib (a b c : ℝ≥0∞) :
    cotensor a b * c ≤ cotensor a (b * c) := by
  have h1 : (a⁻¹ * b⁻¹)⁻¹ * a⁻¹ ≤ b := by
    nth_rw 2 [← inv_inv b]
    rw [le_inv_iff_mul_le, mul_assoc]
    exact ENNReal.inv_mul_le_one _
  rw [cotensor_def, cotensor_def, le_inv_iff_mul_le]
  calc
    (a⁻¹ * b⁻¹)⁻¹ * c * (a⁻¹ * (b * c)⁻¹)
        = (a⁻¹ * b⁻¹)⁻¹ * a⁻¹ * c * (b * c)⁻¹ := by ring
    _ ≤ b * c * (b * c)⁻¹ := by gcongr
    _ ≤ 1 := ENNReal.mul_inv_le_one _

/-- Multiplication is bounded above by `ENNReal.cotensor`. -/
theorem mul_le_cotensor (a b : ℝ≥0∞) : a * b ≤ cotensor a b := by
  rw [cotensor_def, le_inv_iff_mul_le]
  calc
    a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
    _ ≤ 1 * 1 := by gcongr <;> exact ENNReal.mul_inv_le_one _
    _ = 1 := one_mul 1

/-- `ENNReal.cotensor` is monotone in both arguments. -/
@[gcongr]
theorem cotensor_mono {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    cotensor a₁ b₁ ≤ cotensor a₂ b₂ := by
  rw [cotensor_def, cotensor_def]
  gcongr

/-- `ENNReal.cotensor` is monotone in its left argument. -/
theorem cotensor_monotone_left (b : ℝ≥0∞) : Monotone (fun a ↦ cotensor a b) :=
  fun _ _ ha ↦ cotensor_mono ha le_rfl

/-- `ENNReal.cotensor` is monotone in its right argument. -/
theorem cotensor_monotone_right (a : ℝ≥0∞) : Monotone (fun b ↦ cotensor a b) :=
  fun _ _ hb ↦ cotensor_mono le_rfl hb

/-- `cotensor a b = ⊤ ↔ a = ⊤ ∨ b = ⊤`. -/
@[simp]
theorem cotensor_eq_top_iff {a b : ℝ≥0∞} : cotensor a b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  rw [cotensor_def, inv_eq_top, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.inv_eq_zero]

/-- `cotensor a b` is finite when both arguments are finite. -/
theorem cotensor_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : cotensor a b ≠ ⊤ := by
  simp [ha, hb]

/-- `cotensor a b < ⊤` when both arguments are `< ⊤`. -/
theorem cotensor_lt_top {a b : ℝ≥0∞} (ha : a < ⊤) (hb : b < ⊤) : cotensor a b < ⊤ :=
  lt_top_iff_ne_top.mpr (cotensor_ne_top ha.ne hb.ne)

/-- `cotensor a b < ⊤ ↔ a < ⊤ ∧ b < ⊤`. -/
theorem cotensor_lt_top_iff {a b : ℝ≥0∞} : cotensor a b < ⊤ ↔ a < ⊤ ∧ b < ⊤ := by
  simp only [lt_top_iff_ne_top, ne_eq, cotensor_eq_top_iff, not_or]

/-- `cotensor a b = 0 ↔ (a = 0 ∧ b ≠ ⊤) ∨ (a ≠ ⊤ ∧ b = 0)`. -/
theorem cotensor_eq_zero_iff {a b : ℝ≥0∞} :
    cotensor a b = 0 ↔ (a = 0 ∧ b ≠ ⊤) ∨ (a ≠ ⊤ ∧ b = 0) := by
  rw [cotensor_def, ENNReal.inv_eq_zero, mul_eq_top]
  simp [and_comm, or_comm]

/-- `0 < cotensor a b ↔ (0 < a ∧ 0 < b) ∨ a = ⊤ ∨ b = ⊤`. -/
theorem pos_cotensor_iff {a b : ℝ≥0∞} :
    0 < cotensor a b ↔ (0 < a ∧ 0 < b) ∨ a = ⊤ ∨ b = ⊤ := by
  rw [pos_iff_ne_zero, ne_eq, cotensor_eq_zero_iff]
  rcases eq_or_ne a ⊤ with rfl | ha <;> rcases eq_or_ne b ⊤ with rfl | hb <;>
    simp [pos_iff_ne_zero, *]

/-! ### Multiplicative implication (`mulImp`) -/

/-- Expresses `ENNReal.mulImp` in terms of `ENNReal.cotensor`. -/
theorem mulImp_eq_inv_cotensor (a b : ℝ≥0∞) : mulImp a b = cotensor a⁻¹ b := by
  rw [mulImp_def, cotensor_def, inv_inv]

/-- `ENNReal.mulImp` is right adjoint to multiplication on `ℝ≥0∞`. -/
theorem mul_le_iff_le_mulImp (a b c : ℝ≥0∞) : a * b ≤ c ↔ a ≤ mulImp b c := by
  rw [mulImp_def, le_inv_iff_mul_le, ← mul_assoc, ← le_inv_iff_mul_le, inv_inv]

/-- Reflexivity of multiplicative implication: `1 ≤ mulImp a a`. -/
theorem mulImp_self_one_le (a : ℝ≥0∞) : 1 ≤ mulImp a a :=
  (mul_le_iff_le_mulImp 1 a a).mp (by simp)

/-- Transitivity of multiplicative implication: `mulImp b a * mulImp c b ≤ mulImp c a`. -/
theorem mulImp_trans (a b c : ℝ≥0∞) : mulImp b a * mulImp c b ≤ mulImp c a := by
  rw [← mul_le_iff_le_mulImp, mul_assoc]
  have h1 : mulImp c b * c ≤ b := (mul_le_iff_le_mulImp (mulImp c b) c b).mpr le_rfl
  have h2 : mulImp b a * b ≤ a := (mul_le_iff_le_mulImp (mulImp b a) b a).mpr le_rfl
  exact (by gcongr : mulImp b a * (mulImp c b * c) ≤ mulImp b a * b).trans h2

/-- Monoidal product rule for multiplicative implication. -/
theorem mulImp_mul_le (a b c d : ℝ≥0∞) :
    mulImp b a * mulImp d c ≤ mulImp (b * d) (a * c) := by
  rw [← mul_le_iff_le_mulImp]
  calc
    mulImp b a * mulImp d c * (b * d)
        = (mulImp b a * b) * (mulImp d c * d) := by ring
    _ ≤ a * c := by
        gcongr
        · exact (mul_le_iff_le_mulImp (mulImp b a) b a).mpr le_rfl
        · exact (mul_le_iff_le_mulImp (mulImp d c) d c).mpr le_rfl

/-- Currying identity for `ENNReal.mulImp`. -/
theorem mulImp_mulImp (a b c : ℝ≥0∞) : mulImp a (mulImp b c) = mulImp (a * b) c := by
  rw [mulImp_def, mulImp_def, mulImp_def, inv_inv, mul_assoc]

/-- Order characterization of `ENNReal.mulImp`: `1 ≤ mulImp a b ↔ a ≤ b`. -/
@[simp]
theorem one_le_mulImp_iff (a b : ℝ≥0∞) : 1 ≤ mulImp a b ↔ a ≤ b := by
  simpa using (mul_le_iff_le_mulImp 1 a b).symm

/-- `ENNReal.mulImp` is antitone in its left argument and monotone in its right argument. -/
@[gcongr]
theorem mulImp_le_mulImp {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    mulImp a₁ b₁ ≤ mulImp a₂ b₂ := by
  rw [mulImp_def, mulImp_def]
  gcongr

/-- Left antitonicity inequality for `ENNReal.mulImp`. -/
theorem mulImp_le_mulImp_left {a₁ a₂ : ℝ≥0∞} (ha : a₂ ≤ a₁) (b : ℝ≥0∞) :
    mulImp a₁ b ≤ mulImp a₂ b :=
  mulImp_le_mulImp ha le_rfl

/-- Right monotonicity inequality for `ENNReal.mulImp`. -/
theorem mulImp_le_mulImp_right (a : ℝ≥0∞) {b₁ b₂ : ℝ≥0∞} (hb : b₁ ≤ b₂) :
    mulImp a b₁ ≤ mulImp a b₂ :=
  mulImp_le_mulImp le_rfl hb

/-- `ENNReal.mulImp` is antitone in its left argument. -/
theorem mulImp_antitone_left (b : ℝ≥0∞) : Antitone (fun a ↦ mulImp a b) :=
  fun _ _ ha ↦ mulImp_le_mulImp_left ha b

/-- `ENNReal.mulImp` is monotone in its right argument. -/
theorem mulImp_monotone_right (a : ℝ≥0∞) : Monotone (fun b ↦ mulImp a b) :=
  fun _ _ hb ↦ mulImp_le_mulImp_right a hb

/-- Inversion swap bound for `ENNReal.mulImp`: `(mulImp a b)⁻¹ ≤ mulImp b a`. -/
theorem mulImp_inv_le_swap (a b : ℝ≥0∞) : (mulImp a b)⁻¹ ≤ mulImp b a := by
  rw [mulImp_def, mulImp_def, inv_inv, le_inv_iff_mul_le]
  calc
    a * b⁻¹ * (b * a⁻¹) = (a * a⁻¹) * (b⁻¹ * b) := by ring
    _ ≤ 1 * 1 := by gcongr <;> [exact ENNReal.mul_inv_le_one _; exact ENNReal.inv_mul_le_one _]
    _ = 1 := one_mul 1

/-- Prelinearity in the tropical mode: `1 ≤ mulImp a b ⊔ mulImp b a`. -/
theorem one_le_mulImp_max (a b : ℝ≥0∞) : 1 ≤ mulImp a b ⊔ mulImp b a := by
  rcases le_total a b with h | h
  · exact le_sup_of_le_left ((one_le_mulImp_iff a b).mpr h)
  · exact le_sup_of_le_right ((one_le_mulImp_iff b a).mpr h)

/-- `mulImp 0 b = ⊤`. -/
@[simp, grind =]
theorem mulImp_zero_left (b : ℝ≥0∞) : mulImp 0 b = ⊤ := by
  rw [mulImp_def, zero_mul, inv_zero]

/-- `mulImp a ⊤ = ⊤`. -/
@[simp, grind =]
theorem mulImp_top_right (a : ℝ≥0∞) : mulImp a ⊤ = ⊤ := by
  rw [mulImp_def, inv_top, mul_zero, inv_zero]

/-- `mulImp 1 b = b`. -/
@[simp, grind =]
theorem mulImp_one_left (b : ℝ≥0∞) : mulImp 1 b = b := by
  rw [mulImp_def, one_mul, inv_inv]

/-- `mulImp a 1 = a⁻¹`. -/
@[simp, grind =]
theorem mulImp_one_right (a : ℝ≥0∞) : mulImp a 1 = a⁻¹ := by
  rw [mulImp_def, inv_one, mul_one]

/-- `ENNReal.mulImp` agrees with division outside the indeterminate cases `(0, 0)` and `(⊤, ⊤)`. -/
theorem mulImp_eq_div {a b : ℝ≥0∞} (h0 : a ≠ 0 ∨ b ≠ 0) (ht : a ≠ ⊤ ∨ b ≠ ⊤) :
    mulImp a b = b / a := by
  rw [mulImp_def, ENNReal.mul_inv (by simpa) (by simpa), inv_inv, div_eq_mul_inv, mul_comm]

/-- When `0 < a` and `a ≠ ⊤`, `mulImp a b = b / a` for all `b : ℝ≥0∞`. -/
theorem mulImp_of_pos_of_ne_top {a : ℝ≥0∞} (ha : 0 < a) (ha' : a ≠ ⊤) (b : ℝ≥0∞) :
    mulImp a b = b / a :=
  mulImp_eq_div (Or.inl ha.ne') (Or.inl ha')

/-! ### Power sums (`pAdd`) and harmonic power sums (`pCoadd`) -/

/-- At `p = ⊤`, `ENNReal.pAdd` reduces to supremum `(⊔)`. -/
@[simp, grind =]
theorem pAdd_top (a b : ℝ≥0∞) : pAdd ⊤ a b = a ⊔ b := by
  simp only [pAdd_def, ↓reduceIte]

/-- At `p = ⊤`, `ENNReal.pCoadd` reduces to infimum `(⊓)`. -/
@[simp, grind =]
theorem pCoadd_top (a b : ℝ≥0∞) : pCoadd ⊤ a b = a ⊓ b := by
  rw [pCoadd_def, pAdd_top]
  refine le_antisymm ?_ ?_
  · exact le_inf (ENNReal.inv_le_iff_inv_le.mpr le_sup_left)
      (ENNReal.inv_le_iff_inv_le.mpr le_sup_right)
  · exact ENNReal.le_inv_iff_le_inv.mpr
      (sup_le (ENNReal.inv_le_inv.mpr inf_le_left) (ENNReal.inv_le_inv.mpr inf_le_right))

/-- At `p = 1`, `ENNReal.pAdd` reduces to addition. -/
@[simp, grind =]
theorem pAdd_one (a b : ℝ≥0∞) : pAdd 1 a b = a + b := by
  simp only [pAdd_def, one_ne_top, ↓reduceIte, toReal_one, rpow_one, inv_one]

/-- At `p = 1`, `ENNReal.pCoadd` reduces to the harmonic sum `(a⁻¹ + b⁻¹)⁻¹`. -/
@[simp, grind =]
theorem pCoadd_one (a b : ℝ≥0∞) : pCoadd 1 a b = (a⁻¹ + b⁻¹)⁻¹ := by
  rw [pCoadd_def, pAdd_one]

/-- At `p = 0`, `ENNReal.pAdd` evaluates to `1`. -/
@[simp, grind =]
theorem pAdd_exponent_zero (a b : ℝ≥0∞) : pAdd 0 a b = 1 := by
  simp only [pAdd_def, zero_ne_top, ↓reduceIte, toReal_zero, rpow_zero, _root_.inv_zero]

/-- At `p = 0`, `ENNReal.pCoadd` evaluates to `1`. -/
@[simp, grind =]
theorem pCoadd_exponent_zero (a b : ℝ≥0∞) : pCoadd 0 a b = 1 := by
  rw [pCoadd_def, pAdd_exponent_zero, inv_one]

/-- Formula for `ENNReal.pAdd` when `p ≠ ⊤`. -/
theorem pAdd_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (a b : ℝ≥0∞) :
    pAdd p a b = (a ^ p.toReal + b ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [pAdd_def]
  split_ifs with h
  · exact (hp h).elim
  · rfl

/-- Raising a finite-exponent `ENNReal.pAdd` to `p.toReal` gives `a ^ p.toReal + b ^ p.toReal`. -/
theorem pAdd_rpow_toReal {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤) (a b : ℝ≥0∞) :
    (pAdd p a b) ^ p.toReal = a ^ p.toReal + b ^ p.toReal := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [pAdd_of_ne_top hpt, ENNReal.rpow_inv_rpow hr.ne']

/-- Raising a finite-exponent `ENNReal.pCoadd` to `p.toReal` gives
`(a⁻¹ ^ p.toReal + b⁻¹ ^ p.toReal)⁻¹`. -/
theorem pCoadd_rpow_toReal {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤) (a b : ℝ≥0∞) :
    (pCoadd p a b) ^ p.toReal = (a⁻¹ ^ p.toReal + b⁻¹ ^ p.toReal)⁻¹ := by
  rw [pCoadd_def, ENNReal.inv_rpow, pAdd_rpow_toReal hp hpt]

/-- `ENNReal.pAdd` is commutative. -/
theorem pAdd_comm (p a b : ℝ≥0∞) : pAdd p a b = pAdd p b a := by
  rw [pAdd_def, pAdd_def]
  split_ifs
  · exact sup_comm a b
  · rw [add_comm]

/-- `ENNReal.pCoadd` is commutative. -/
theorem pCoadd_comm (p a b : ℝ≥0∞) : pCoadd p a b = pCoadd p b a := by
  rw [pCoadd_def, pCoadd_def, pAdd_comm]

/-- `ENNReal.pAdd` is associative. -/
theorem pAdd_assoc (p a b c : ℝ≥0∞) : pAdd p (pAdd p a b) c = pAdd p a (pAdd p b c) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp [sup_assoc]
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [pAdd_of_ne_top hpt, pAdd_of_ne_top hpt, pAdd_of_ne_top hpt, pAdd_of_ne_top hpt,
    ENNReal.rpow_inv_rpow hr.ne', ENNReal.rpow_inv_rpow hr.ne', add_assoc]

/-- `ENNReal.pCoadd` is associative. -/
theorem pCoadd_assoc (p a b c : ℝ≥0∞) :
    pCoadd p (pCoadd p a b) c = pCoadd p a (pCoadd p b c) := by
  simp only [pCoadd_def, inv_inv, pAdd_assoc]

/-- `0` is a right identity for `ENNReal.pAdd` when `0 < p`. -/
@[simp, grind =]
theorem pAdd_zero {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pAdd p a 0 = a := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [pAdd_of_ne_top hpt, ENNReal.zero_rpow_of_pos hr, add_zero, ENNReal.rpow_rpow_inv hr.ne']

/-- `0` is a left identity for `ENNReal.pAdd` when `0 < p`. -/
@[simp, grind =]
theorem zero_pAdd {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pAdd p 0 a = a := by
  rw [pAdd_comm, pAdd_zero hp]

/-- `⊤` is a right absorbing element for `ENNReal.pAdd` when `0 < p`. -/
@[simp, grind =]
theorem pAdd_top_right {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pAdd p a ⊤ = ⊤ := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [pAdd_of_ne_top hpt, ENNReal.top_rpow_of_pos hr, add_top,
    ENNReal.top_rpow_of_pos (inv_pos.mpr hr)]

/-- `⊤` is a left absorbing element for `ENNReal.pAdd` when `0 < p`. -/
@[simp, grind =]
theorem top_pAdd {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pAdd p ⊤ a = ⊤ := by
  rw [pAdd_comm, pAdd_top_right hp]

/-- `0` is a right absorbing element for `ENNReal.pCoadd` when `0 < p`. -/
@[simp, grind =]
theorem pCoadd_zero {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pCoadd p a 0 = 0 := by
  rw [pCoadd_def, inv_zero, pAdd_top_right hp, inv_top]

/-- `0` is a left absorbing element for `ENNReal.pCoadd` when `0 < p`. -/
@[simp, grind =]
theorem zero_pCoadd {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pCoadd p 0 a = 0 := by
  rw [pCoadd_comm, pCoadd_zero hp]

/-- `⊤` is a right identity for `ENNReal.pCoadd` when `0 < p`. -/
@[simp, grind =]
theorem pCoadd_top_right {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pCoadd p a ⊤ = a := by
  rw [pCoadd_def, inv_top, pAdd_zero hp, inv_inv]

/-- `⊤` is a left identity for `ENNReal.pCoadd` when `0 < p`. -/
@[simp, grind =]
theorem top_pCoadd {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) : pCoadd p ⊤ a = a := by
  rw [pCoadd_comm, pCoadd_top_right hp]

/-- Inversion exchanges `ENNReal.pAdd` and `ENNReal.pCoadd`. -/
@[simp, grind =]
theorem inv_pAdd (p a b : ℝ≥0∞) : (pAdd p a b)⁻¹ = pCoadd p a⁻¹ b⁻¹ := by
  rw [pCoadd_def, inv_inv, inv_inv]

/-- Inversion exchanges `ENNReal.pCoadd` and `ENNReal.pAdd`. -/
@[simp, grind =]
theorem inv_pCoadd (p a b : ℝ≥0∞) : (pCoadd p a b)⁻¹ = pAdd p a⁻¹ b⁻¹ := by
  rw [pCoadd_def, inv_inv]

/-- Diagonal evaluation of `ENNReal.pAdd`: `pAdd p a a = 2 ^ p.toReal⁻¹ * a` for `0 < p`. -/
theorem pAdd_self {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) :
    pAdd p a a = (2 : ℝ≥0∞) ^ p.toReal⁻¹ * a := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  have hri : 0 ≤ p.toReal⁻¹ := (inv_pos.mpr hr).le
  rw [pAdd_of_ne_top hpt, ← two_mul, ENNReal.mul_rpow_of_nonneg _ _ hri,
    ENNReal.rpow_rpow_inv hr.ne']

/-- Diagonal evaluation of `ENNReal.pCoadd`: `pCoadd p a a = 2⁻¹ ^ p.toReal⁻¹ * a` for `0 < p`. -/
theorem pCoadd_self {p : ℝ≥0∞} (hp : 0 < p) (a : ℝ≥0∞) :
    pCoadd p a a = (2 : ℝ≥0∞)⁻¹ ^ p.toReal⁻¹ * a := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  rw [pCoadd_def, pAdd_self hp]
  have h20 : (2 : ℝ≥0∞) ^ p.toReal⁻¹ ≠ 0 := by positivity
  have h2t : (2 : ℝ≥0∞) ^ p.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ofNat_ne_top
  rw [ENNReal.mul_inv (Or.inl h20) (Or.inl h2t), inv_inv, ENNReal.inv_rpow]

/-- `ENNReal.pAdd` is monotone in both arguments. -/
@[gcongr]
theorem pAdd_mono {p a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    pAdd p a₁ b₁ ≤ pAdd p a₂ b₂ := by
  rw [pAdd_def, pAdd_def]
  split_ifs
  · exact sup_le_sup ha hb
  · gcongr

/-- `ENNReal.pAdd` is monotone in its left argument. -/
theorem pAdd_monotone_left (p b : ℝ≥0∞) : Monotone (fun a ↦ pAdd p a b) :=
  fun _ _ ha ↦ pAdd_mono ha le_rfl

/-- `ENNReal.pAdd` is monotone in its right argument. -/
theorem pAdd_monotone_right (p a : ℝ≥0∞) : Monotone (fun b ↦ pAdd p a b) :=
  fun _ _ hb ↦ pAdd_mono le_rfl hb

/-- `ENNReal.pCoadd` is monotone in both arguments. -/
@[gcongr]
theorem pCoadd_mono {p a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    pCoadd p a₁ b₁ ≤ pCoadd p a₂ b₂ := by
  rw [pCoadd_def, pCoadd_def, ENNReal.inv_le_inv]
  gcongr

/-- `ENNReal.pCoadd` is monotone in its left argument. -/
theorem pCoadd_monotone_left (p b : ℝ≥0∞) : Monotone (fun a ↦ pCoadd p a b) :=
  fun _ _ ha ↦ pCoadd_mono ha le_rfl

/-- `ENNReal.pCoadd` is monotone in its right argument. -/
theorem pCoadd_monotone_right (p a : ℝ≥0∞) : Monotone (fun b ↦ pCoadd p a b) :=
  fun _ _ hb ↦ pCoadd_mono le_rfl hb

/-- `a ≤ pAdd p a b` for `0 < p`. -/
theorem left_le_pAdd {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) : a ≤ pAdd p a b := by
  calc
    a = pAdd p a 0 := (pAdd_zero hp a).symm
    _ ≤ pAdd p a b := pAdd_mono le_rfl zero_le

/-- `b ≤ pAdd p a b` for `0 < p`. -/
theorem right_le_pAdd {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) : b ≤ pAdd p a b := by
  rw [pAdd_comm]
  exact left_le_pAdd hp b a

/-- `pCoadd p a b ≤ a` for `0 < p`. -/
theorem pCoadd_le_left {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) : pCoadd p a b ≤ a := by
  calc
    pCoadd p a b ≤ pCoadd p a ⊤ := pCoadd_mono le_rfl le_top
    _ = a := pCoadd_top_right hp a

/-- `pCoadd p a b ≤ b` for `0 < p`. -/
theorem pCoadd_le_right {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) : pCoadd p a b ≤ b := by
  rw [pCoadd_comm]
  exact pCoadd_le_left hp b a

/-- `a ⊔ b ≤ pAdd p a b` for `0 < p`. -/
theorem sup_le_pAdd {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) : a ⊔ b ≤ pAdd p a b :=
  sup_le (left_le_pAdd hp a b) (right_le_pAdd hp a b)

/-- `pCoadd p a b ≤ a ⊓ b` for `0 < p`. -/
theorem pCoadd_le_inf {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) : pCoadd p a b ≤ a ⊓ b :=
  le_inf (pCoadd_le_left hp a b) (pCoadd_le_right hp a b)

/-- `ENNReal.pAdd` is antitone in the hardness parameter `p` on `(0, ∞]`. -/
theorem pAdd_le_pAdd_of_le {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (a b : ℝ≥0∞) :
    pAdd q a b ≤ pAdd p a b := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rw [pAdd_top]
    exact sup_le_pAdd hp a b
  have hpt : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hqt)).ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqt hpq
  rw [pAdd_of_ne_top hqt, pAdd_of_ne_top hpt, ← one_div, ← one_div]
  exact ENNReal.rpow_add_rpow_le a b hpr hle

/-- `ENNReal.pCoadd` is monotone in the hardness parameter `p` on `(0, ∞]`. -/
theorem pCoadd_le_pCoadd_of_le {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (a b : ℝ≥0∞) :
    pCoadd p a b ≤ pCoadd q a b := by
  rw [pCoadd_def, pCoadd_def, ENNReal.inv_le_inv]
  exact pAdd_le_pAdd_of_le hp hpq a⁻¹ b⁻¹

/-- `pAdd p a b = 0 ↔ a = 0 ∧ b = 0` for `0 < p`. -/
@[simp]
theorem pAdd_eq_zero_iff {p : ℝ≥0∞} (hp : 0 < p) {a b : ℝ≥0∞} :
    pAdd p a b = 0 ↔ a = 0 ∧ b = 0 := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [pAdd_of_ne_top hpt, ENNReal.rpow_eq_zero_iff_of_pos (inv_pos.mpr hr), add_eq_zero,
    ENNReal.rpow_eq_zero_iff_of_pos hr, ENNReal.rpow_eq_zero_iff_of_pos hr]

/-- `pAdd p a b = ⊤ ↔ a = ⊤ ∨ b = ⊤` for `0 < p`. -/
@[simp]
theorem pAdd_eq_top_iff {p : ℝ≥0∞} (hp : 0 < p) {a b : ℝ≥0∞} :
    pAdd p a b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [pAdd_of_ne_top hpt, ENNReal.rpow_eq_top_iff_of_pos (inv_pos.mpr hr), add_eq_top,
    ENNReal.rpow_eq_top_iff_of_pos hr, ENNReal.rpow_eq_top_iff_of_pos hr]

/-- `pCoadd p a b = 0 ↔ a = 0 ∨ b = 0` for `0 < p`. -/
@[simp]
theorem pCoadd_eq_zero_iff {p : ℝ≥0∞} (hp : 0 < p) {a b : ℝ≥0∞} :
    pCoadd p a b = 0 ↔ a = 0 ∨ b = 0 := by
  rw [pCoadd_def, ENNReal.inv_eq_zero, pAdd_eq_top_iff hp, inv_eq_top, inv_eq_top]

/-- `pCoadd p a b = ⊤ ↔ a = ⊤ ∧ b = ⊤` for `0 < p`. -/
@[simp]
theorem pCoadd_eq_top_iff {p : ℝ≥0∞} (hp : 0 < p) {a b : ℝ≥0∞} :
    pCoadd p a b = ⊤ ↔ a = ⊤ ∧ b = ⊤ := by
  rw [pCoadd_def, inv_eq_top, pAdd_eq_zero_iff hp, ENNReal.inv_eq_zero, ENNReal.inv_eq_zero]

end ENNReal
