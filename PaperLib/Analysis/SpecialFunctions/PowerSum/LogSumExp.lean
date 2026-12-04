module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Extended-Real Addition Tensor, Napier Isomorphism, and Log-Sum-Exp Operations

This module develops the dual extended-real addition (`EReal.addTensor`), the Napier order-reversing
isomorphism between `ℝ≥0∞` and `EReal` via `-ENNReal.log` and `fun y : EReal ↦ EReal.exp (-y)`,
and the log-sum-exp smooth parameterizations `Real.pAddLSE` and `Real.pCoaddLSE` of the $L^p$
power-sum and co-sum operations in logarithmic coordinates.

## Main declarations

* `EReal.addTensor`: dual extended-real addition $x \oplus' y = -((-x) + (-y))$, matching
  multiplication on `ℝ≥0∞` under `-ENNReal.log`.
* `EReal.exp_neg_addTensor`, `EReal.exp_neg_add`: exponential duality identities under
  `fun y : EReal ↦ EReal.exp (-y)`.
* `ENNReal.neg_log_mul`, `ENNReal.neg_log_inv_mul_inv`: Napier bridge identities transferring
  multiplication and harmonic-type products on `ℝ≥0∞` to `EReal.addTensor` and `EReal` addition.
* `ENNReal.negLogOrderIso`: order isomorphism `ℝ≥0∞ ≃o ERealᵒᵈ` induced by `-ENNReal.log`.
* `Real.pAddLSE`, `Real.pCoaddLSE`: log-sum-exp smooth power-sum and co-sum operations
  $\mathrm{pAddLSE}_p(x, y) = -p^{-1} \log(e^{-px} + e^{-py})$ and
  $\mathrm{pCoaddLSE}_p(x, y) = p^{-1} \log(e^{px} + e^{py})$.
* `Real.contDiff_pAddLSE`, `Real.contDiff_pCoaddLSE`: real analyticity of `pAddLSE` and
  `pCoaddLSE` on `ℝ × ℝ`.
* `Real.hasDerivAt_pAddLSE_left`, `Real.hasDerivAt_pAddLSE_right`,
  `Real.hasDerivAt_pCoaddLSE_left`, `Real.hasDerivAt_pCoaddLSE_right`: exact softmax partial
  derivatives.
* `Real.tendsto_pAddLSE_atTop`, `Real.tendsto_pCoaddLSE_atTop`: tropical hardness limits
  converging to `x ⊓ y` and `x ⊔ y` as $p \to +\infty$.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace EReal

/-! ### Dual extended-real addition -/

/-- Dual extended-real addition `x ⊕' y = -((-x) + (-y))`, corresponding to multiplication on
`ℝ≥0∞` under the Napier anti-isomorphism `-ENNReal.log`. Unlike ordinary `EReal` addition where `⊥`
absorbs `⊤`, here `⊤` absorbs `⊥` (`addTensor ⊤ x = ⊤`), matching `0 * ∞ = 0` on `ℝ≥0∞`. -/
noncomputable def addTensor (x y : EReal) : EReal := -((-x) + (-y))

/-- Unfolding identity for `EReal.addTensor`. -/
lemma addTensor_def (x y : EReal) : addTensor x y = -((-x) + (-y)) := rfl

@[simp, grind =]
lemma coe_addTensor (x y : ℝ) : addTensor (x : EReal) (y : EReal) = (x : EReal) + (y : EReal) := by
  simp [addTensor, ← coe_neg, ← coe_add, add_comm]

/-- Real-coercion form of `EReal.addTensor` on finite reals. -/
lemma addTensor_coe (x y : ℝ) : addTensor (x : EReal) (y : EReal) = ((x + y : ℝ) : EReal) := by
  simp

@[simp, grind =]
lemma neg_addTensor (x y : EReal) : -(addTensor x y) = -x + -y := by
  simp [addTensor]

@[simp, grind =]
lemma addTensor_neg (x y : EReal) : addTensor (-x) (-y) = -(x + y) := by
  simp [addTensor]

@[simp, grind =]
lemma top_addTensor (x : EReal) : addTensor ⊤ x = ⊤ := by
  simp [addTensor]

@[simp, grind =]
lemma addTensor_top (x : EReal) : addTensor x ⊤ = ⊤ := by
  simp [addTensor]

@[simp, grind =]
lemma bot_addTensor {x : EReal} (hx : x ≠ ⊤) : addTensor ⊥ x = ⊥ := by
  rw [addTensor_def, neg_bot, top_add_of_ne_bot (by simpa), neg_top]

@[simp, grind =]
lemma addTensor_bot {x : EReal} (hx : x ≠ ⊤) : addTensor x ⊥ = ⊥ := by
  rw [addTensor_def, neg_bot, add_top_of_ne_bot (by simpa), neg_top]

@[simp, grind =]
lemma addTensor_zero (x : EReal) : addTensor x 0 = x := by
  simp [addTensor]

@[simp, grind =]
lemma zero_addTensor (x : EReal) : addTensor 0 x = x := by
  simp [addTensor]

/-- Commutativity of `EReal.addTensor`. -/
lemma addTensor_comm (x y : EReal) : addTensor x y = addTensor y x := by
  simp [addTensor, add_comm]

/-- Associativity of `EReal.addTensor`. -/
lemma addTensor_assoc (x y z : EReal) :
    addTensor (addTensor x y) z = addTensor x (addTensor y z) := by
  simp [addTensor, add_assoc]

/-- Monotonicity of `EReal.addTensor` in both arguments. -/
@[gcongr]
lemma addTensor_mono {x₁ x₂ y₁ y₂ : EReal} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    addTensor x₁ y₁ ≤ addTensor x₂ y₂ := by
  rw [addTensor_def, addTensor_def, neg_le_neg_iff]
  exact add_le_add (neg_le_neg_iff.mpr hx) (neg_le_neg_iff.mpr hy)

/-- Left monotonicity of `EReal.addTensor`. -/
lemma monotone_addTensor_left (y : EReal) : Monotone (addTensor · y) :=
  fun _ _ hx ↦ addTensor_mono hx le_rfl

/-- Right monotonicity of `EReal.addTensor`. -/
lemma monotone_addTensor_right (x : EReal) : Monotone (addTensor x) :=
  fun _ _ hy ↦ addTensor_mono le_rfl hy

/-- Exponential-duality identity sending `EReal.addTensor` to `ℝ≥0∞` multiplication. -/
lemma exp_neg_addTensor (x y : EReal) : exp (-addTensor x y) = exp (-x) * exp (-y) := by
  rw [neg_addTensor, exp_add]

/-- Exponential-duality identity sending `EReal` addition to `(a⁻¹ * b⁻¹)⁻¹` on `ℝ≥0∞`. -/
lemma exp_neg_add (x y : EReal) : exp (-(x + y)) = ((exp (-x))⁻¹ * (exp (-y))⁻¹)⁻¹ := by
  simp [exp_neg, exp_add]

end EReal

namespace ENNReal

/-! ### Napier order-reversing isomorphism -/

/-- Napier homomorphism transferring `ℝ≥0∞` multiplication to `EReal.addTensor` via
`-ENNReal.log`. -/
lemma neg_log_mul (a b : ℝ≥0∞) : -log (a * b) = EReal.addTensor (-log a) (-log b) := by
  rw [log_mul_add, EReal.addTensor_def, neg_neg, neg_neg]

/-- Napier homomorphism transferring `(a⁻¹ * b⁻¹)⁻¹` on `ℝ≥0∞` to `EReal` addition via
`-ENNReal.log`. -/
lemma neg_log_inv_mul_inv (a b : ℝ≥0∞) : -log (a⁻¹ * b⁻¹)⁻¹ = -log a + -log b := by
  rw [log_inv, neg_neg, log_mul_add, log_inv, log_inv]

/-- `-ENNReal.log` is strictly antitone on `ℝ≥0∞`. -/
lemma neg_log_antitone : StrictAnti (fun a : ℝ≥0∞ ↦ -log a) :=
  fun _ _ h ↦ EReal.neg_lt_neg_iff.mpr (log_strictMono h)

/-- The Napier order isomorphism `ℝ≥0∞ ≃o ERealᵒᵈ` given by `-ENNReal.log` and its inverse
`fun y ↦ EReal.exp (-y)`. -/
noncomputable def negLogOrderIso : ℝ≥0∞ ≃o ERealᵒᵈ where
  toFun x := OrderDual.toDual (-log x)
  invFun y := EReal.exp (-OrderDual.ofDual y)
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' := by
    intro a b
    change -log b ≤ -log a ↔ a ≤ b
    exact neg_log_antitone.le_iff_ge

@[simp]
lemma negLogOrderIso_apply (a : ℝ≥0∞) :
    negLogOrderIso a = OrderDual.toDual (-log a) := rfl

@[simp]
lemma negLogOrderIso_symm_apply (y : ERealᵒᵈ) :
    negLogOrderIso.symm y = EReal.exp (-OrderDual.ofDual y) := rfl

end ENNReal

namespace Real

/-! ### Log-sum-exp power-sum and co-sum operations -/

/-- Smooth power-sum operation in logarithmic coordinates:
`pAddLSE p x y = -(p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y))`. -/
noncomputable def pAddLSE (p x y : ℝ) : ℝ :=
  -(p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y))

/-- Unfolding identity for `Real.pAddLSE`. -/
lemma pAddLSE_def (p x y : ℝ) :
    pAddLSE p x y = -(p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y)) := rfl

/-- Smooth power-cosum operation in logarithmic coordinates:
`pCoaddLSE p x y = p⁻¹ * Real.log (Real.exp (p * x) + Real.exp (p * y))`. -/
noncomputable def pCoaddLSE (p x y : ℝ) : ℝ :=
  p⁻¹ * Real.log (Real.exp (p * x) + Real.exp (p * y))

/-- Unfolding identity for `Real.pCoaddLSE`. -/
lemma pCoaddLSE_def (p x y : ℝ) :
    pCoaddLSE p x y = p⁻¹ * Real.log (Real.exp (p * x) + Real.exp (p * y)) := rfl

/-- Commutativity of `Real.pAddLSE`. -/
lemma pAddLSE_comm (p x y : ℝ) : pAddLSE p x y = pAddLSE p y x := by
  simp [pAddLSE, add_comm]

/-- Commutativity of `Real.pCoaddLSE`. -/
lemma pCoaddLSE_comm (p x y : ℝ) : pCoaddLSE p x y = pCoaddLSE p y x := by
  simp [pCoaddLSE, add_comm]

/-- Duality between `Real.pCoaddLSE` and `Real.pAddLSE` under negation of inputs. -/
lemma pCoaddLSE_eq_neg_pAddLSE (p x y : ℝ) : pCoaddLSE p x y = -pAddLSE p (-x) (-y) := by
  simp [pCoaddLSE, pAddLSE]

/-- Duality between `Real.pAddLSE` and `Real.pCoaddLSE` under negation of inputs. -/
lemma pAddLSE_eq_neg_pCoaddLSE (p x y : ℝ) : pAddLSE p x y = -pCoaddLSE p (-x) (-y) := by
  simp [pAddLSE, pCoaddLSE]

/-- Negating the exponent parameter exchanges `Real.pAddLSE` and `Real.pCoaddLSE`. -/
lemma pAddLSE_neg_param (p x y : ℝ) : pAddLSE (-p) x y = pCoaddLSE p x y := by
  simp [pAddLSE, pCoaddLSE]

/-- Negating the exponent parameter exchanges `Real.pCoaddLSE` and `Real.pAddLSE`. -/
lemma pCoaddLSE_neg_param (p x y : ℝ) : pCoaddLSE (-p) x y = pAddLSE p x y := by
  simp [pCoaddLSE, pAddLSE]

/-- Associativity of `Real.pAddLSE` for `p ≠ 0`. -/
lemma pAddLSE_assoc {p : ℝ} (hp : p ≠ 0) (x y z : ℝ) :
    pAddLSE p (pAddLSE p x y) z = pAddLSE p x (pAddLSE p y z) := by
  have hxy : 0 < Real.exp (-p * x) + Real.exp (-p * y) := by positivity
  have hyz : 0 < Real.exp (-p * y) + Real.exp (-p * z) := by positivity
  have hL : -p * pAddLSE p x y = Real.log (Real.exp (-p * x) + Real.exp (-p * y)) := by
    rw [pAddLSE_def]
    calc
      -p * (-(p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y)))
          = (p * p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y)) := by ring
      _ = Real.log (Real.exp (-p * x) + Real.exp (-p * y)) := by rw [mul_inv_cancel₀ hp, one_mul]
  have hR : -p * pAddLSE p y z = Real.log (Real.exp (-p * y) + Real.exp (-p * z)) := by
    rw [pAddLSE_def]
    calc
      -p * (-(p⁻¹) * Real.log (Real.exp (-p * y) + Real.exp (-p * z)))
          = (p * p⁻¹) * Real.log (Real.exp (-p * y) + Real.exp (-p * z)) := by ring
      _ = Real.log (Real.exp (-p * y) + Real.exp (-p * z)) := by rw [mul_inv_cancel₀ hp, one_mul]
  conv_lhs => rw [pAddLSE_def, hL, Real.exp_log hxy]
  conv_rhs => rw [pAddLSE_def, hR, Real.exp_log hyz]
  rw [add_assoc]

/-- Associativity of `Real.pCoaddLSE` for `p ≠ 0`. -/
lemma pCoaddLSE_assoc {p : ℝ} (hp : p ≠ 0) (x y z : ℝ) :
    pCoaddLSE p (pCoaddLSE p x y) z = pCoaddLSE p x (pCoaddLSE p y z) := by
  simp only [pCoaddLSE_eq_neg_pAddLSE, neg_neg]
  rw [pAddLSE_assoc hp (-x) (-y) (-z)]

/-- Diagonal value of `Real.pAddLSE` for `p ≠ 0`. -/
lemma pAddLSE_self {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    pAddLSE p x x = x - p⁻¹ * Real.log 2 := by
  rw [pAddLSE_def, ← two_mul, Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
  calc
    -(p⁻¹) * (Real.log 2 + -p * x) = (p⁻¹ * p) * x - p⁻¹ * Real.log 2 := by ring
    _ = x - p⁻¹ * Real.log 2 := by rw [inv_mul_cancel₀ hp, one_mul]

/-- Diagonal value of `Real.pCoaddLSE` for `p ≠ 0`. -/
lemma pCoaddLSE_self {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    pCoaddLSE p x x = x + p⁻¹ * Real.log 2 := by
  rw [pCoaddLSE_eq_neg_pAddLSE, pAddLSE_self hp (-x)]
  ring

/-- Translation equivariance of `Real.pAddLSE` for `p ≠ 0`. -/
lemma pAddLSE_add_const {p : ℝ} (hp : p ≠ 0) (x y c : ℝ) :
    pAddLSE p (x + c) (y + c) = pAddLSE p x y + c := by
  have hfac : Real.exp (-p * (x + c)) + Real.exp (-p * (y + c)) =
      Real.exp (-p * c) * (Real.exp (-p * x) + Real.exp (-p * y)) := by
    have hx : -p * (x + c) = -p * c + -p * x := by ring
    have hy : -p * (y + c) = -p * c + -p * y := by ring
    rw [hx, hy, Real.exp_add, Real.exp_add, mul_add]
  have hpos : Real.exp (-p * x) + Real.exp (-p * y) ≠ 0 := by positivity
  rw [pAddLSE_def, hfac, Real.log_mul (Real.exp_ne_zero _) hpos, Real.log_exp, pAddLSE_def]
  calc
    -(p⁻¹) * (-p * c + Real.log (Real.exp (-p * x) + Real.exp (-p * y)))
        = -(p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y)) + (p⁻¹ * p) * c := by ring
    _ = -(p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y)) + c := by
      rw [inv_mul_cancel₀ hp, one_mul]

/-- Translation equivariance of `Real.pCoaddLSE` for `p ≠ 0`. -/
lemma pCoaddLSE_add_const {p : ℝ} (hp : p ≠ 0) (x y c : ℝ) :
    pCoaddLSE p (x + c) (y + c) = pCoaddLSE p x y + c := by
  rw [pCoaddLSE_eq_neg_pAddLSE, neg_add, neg_add, pAddLSE_add_const hp (-x) (-y) (-c),
    neg_add, ← pCoaddLSE_eq_neg_pAddLSE, neg_neg]

/-- Strict upper bound `pAddLSE p x y < x` for `0 < p`. -/
lemma pAddLSE_lt_left {p : ℝ} (hp : 0 < p) (x y : ℝ) : pAddLSE p x y < x := by
  have hlog : -p * x < Real.log (Real.exp (-p * x) + Real.exp (-p * y)) := by
    nth_rw 1 [← Real.log_exp (-p * x)]
    exact Real.log_lt_log (Real.exp_pos _) (lt_add_of_pos_right _ (Real.exp_pos _))
  have hmul : -(p⁻¹) * Real.log (Real.exp (-p * x) + Real.exp (-p * y)) < -(p⁻¹) * (-p * x) :=
    mul_lt_mul_of_neg_left hlog (neg_lt_zero.mpr (inv_pos.mpr hp))
  rwa [← pAddLSE_def, show -(p⁻¹) * (-p * x) = (p⁻¹ * p) * x by ring,
    inv_mul_cancel₀ hp.ne', one_mul] at hmul

/-- Strict upper bound `pAddLSE p x y < y` for `0 < p`. -/
lemma pAddLSE_lt_right {p : ℝ} (hp : 0 < p) (x y : ℝ) : pAddLSE p x y < y := by
  rw [pAddLSE_comm]
  exact pAddLSE_lt_left hp y x

/-- Strict upper bound `pAddLSE p x y < x ⊓ y` for `0 < p`. -/
lemma pAddLSE_lt_inf {p : ℝ} (hp : 0 < p) (x y : ℝ) : pAddLSE p x y < x ⊓ y :=
  lt_inf_iff.mpr ⟨pAddLSE_lt_left hp x y, pAddLSE_lt_right hp x y⟩

/-- Strict lower bound `x < pCoaddLSE p x y` for `0 < p`. -/
lemma left_lt_pCoaddLSE {p : ℝ} (hp : 0 < p) (x y : ℝ) : x < pCoaddLSE p x y := by
  rw [pCoaddLSE_eq_neg_pAddLSE, lt_neg]
  exact pAddLSE_lt_left hp (-x) (-y)

/-- Strict lower bound `y < pCoaddLSE p x y` for `0 < p`. -/
lemma right_lt_pCoaddLSE {p : ℝ} (hp : 0 < p) (x y : ℝ) : y < pCoaddLSE p x y := by
  rw [pCoaddLSE_comm]
  exact left_lt_pCoaddLSE hp y x

/-- Strict lower bound `x ⊔ y < pCoaddLSE p x y` for `0 < p`. -/
lemma sup_lt_pCoaddLSE {p : ℝ} (hp : 0 < p) (x y : ℝ) : x ⊔ y < pCoaddLSE p x y :=
  sup_lt_iff.mpr ⟨left_lt_pCoaddLSE hp x y, right_lt_pCoaddLSE hp x y⟩

/-! ### Bridge to `ENNReal.log` and `EReal.exp` -/

/-- Extended exponential identity expressing `EReal.exp (-pAddLSE p x y)` as the `p`-power sum
`(e^{-x})^p + (e^{-y})^p` raised to `p⁻¹` in `ℝ≥0∞`. -/
lemma exp_neg_pAddLSE (p x y : ℝ) :
    EReal.exp (-(pAddLSE p x y : EReal)) =
      (ENNReal.ofReal (Real.exp (-x)) ^ p + ENNReal.ofReal (Real.exp (-y)) ^ p) ^ p⁻¹ := by
  have hx : ENNReal.ofReal (Real.exp (-x)) ^ p = ENNReal.ofReal (Real.exp (-p * x)) := by
    rw [← EReal.exp_coe (-x), ← EReal.exp_mul, ← EReal.coe_mul, mul_comm (-x) p, mul_neg,
      ← neg_mul, EReal.exp_coe]
  have hy : ENNReal.ofReal (Real.exp (-y)) ^ p = ENNReal.ofReal (Real.exp (-p * y)) := by
    rw [← EReal.exp_coe (-y), ← EReal.exp_mul, ← EReal.coe_mul, mul_comm (-y) p, mul_neg,
      ← neg_mul, EReal.exp_coe]
  rw [hx, hy, ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← ENNReal.log_eq_iff,
    ENNReal.log_rpow, EReal.log_exp, ENNReal.log_ofReal_of_pos (by positivity),
    ← EReal.coe_neg, ← EReal.coe_mul, pAddLSE_def]
  congr 1
  ring

/-- Napier bridge equating `-ENNReal.log` of the `ℝ≥0∞` $L^p$-sum of `exp (-x)` and `exp (-y)`
with `Real.pAddLSE p x y`. -/
lemma neg_log_ofReal_exp_rpow_add (p x y : ℝ) :
    -ENNReal.log
      ((ENNReal.ofReal (Real.exp (-x)) ^ p + ENNReal.ofReal (Real.exp (-y)) ^ p) ^ p⁻¹) =
      (pAddLSE p x y : EReal) := by
  rw [← exp_neg_pAddLSE, EReal.log_exp, neg_neg]

/-- Napier bridge equating `ENNReal.log` of the `ℝ≥0∞` $L^p$-sum of `exp x` and `exp y` with
`Real.pCoaddLSE p x y`. -/
lemma log_ofReal_exp_rpow_add (p x y : ℝ) :
    ENNReal.log
      ((ENNReal.ofReal (Real.exp x) ^ p + ENNReal.ofReal (Real.exp y) ^ p) ^ p⁻¹) =
      (pCoaddLSE p x y : EReal) := by
  have h := neg_log_ofReal_exp_rpow_add p (-x) (-y)
  simp only [neg_neg] at h
  rw [pCoaddLSE_eq_neg_pAddLSE, EReal.coe_neg, ← h, neg_neg]

/-- Napier bridge equating `-ENNReal.log` of the `ℝ≥0∞` harmonic-type $L^p$-sum
`((a⁻¹ ^ p + b⁻¹ ^ p) ^ p⁻¹)⁻¹` (at `a = exp (-x)`, `b = exp (-y)`) with `Real.pCoaddLSE p x y`. -/
lemma neg_log_ofReal_exp_rpow_inv_add (p x y : ℝ) :
    -ENNReal.log
      ((((ENNReal.ofReal (Real.exp (-x)))⁻¹ ^ p +
        (ENNReal.ofReal (Real.exp (-y)))⁻¹ ^ p) ^ p⁻¹)⁻¹) =
      (pCoaddLSE p x y : EReal) := by
  rw [ENNReal.log_inv, neg_neg, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← Real.exp_neg, neg_neg, neg_neg]
  exact log_ofReal_exp_rpow_add p x y

/-! ### Smoothness, partial derivatives, and strict monotonicity -/

/-- `Real.pAddLSE p` is real-analytic (`ContDiff ℝ ⊤`) on `ℝ × ℝ`. -/
lemma contDiff_pAddLSE (p : ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ pAddLSE p z.1 z.2) := by
  simp only [pAddLSE_def]
  refine contDiff_const.mul (ContDiff.log ?_ ?_)
  · exact (contDiff_const.mul contDiff_fst).exp.add (contDiff_const.mul contDiff_snd).exp
  · intro z
    positivity

/-- `Real.pCoaddLSE p` is real-analytic (`ContDiff ℝ ⊤`) on `ℝ × ℝ`. -/
lemma contDiff_pCoaddLSE (p : ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ pCoaddLSE p z.1 z.2) := by
  simp only [pCoaddLSE_def]
  refine contDiff_const.mul (ContDiff.log ?_ ?_)
  · exact (contDiff_const.mul contDiff_fst).exp.add (contDiff_const.mul contDiff_snd).exp
  · intro z
    positivity

/-- Left partial derivative of `Real.pAddLSE` for `p ≠ 0`:
$\partial_x \mathrm{pAddLSE}_p(x, y) = e^{py} / (e^{px} + e^{py})$. -/
lemma hasDerivAt_pAddLSE_left {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    HasDerivAt (fun t ↦ pAddLSE p t y)
      (Real.exp (p * y) / (Real.exp (p * x) + Real.exp (p * y))) x := by
  simp only [pAddLSE_def]
  have h1 : HasDerivAt (fun t ↦ -p * t) (-p) x := by
    simpa using (hasDerivAt_id x).const_mul (-p)
  have h2 : HasDerivAt (fun t ↦ Real.exp (-p * t) + Real.exp (-p * y))
      (Real.exp (-p * x) * (-p)) x := (h1.exp).add_const _
  have h3 : HasDerivAt (fun t ↦ Real.log (Real.exp (-p * t) + Real.exp (-p * y)))
      (Real.exp (-p * x) * (-p) / (Real.exp (-p * x) + Real.exp (-p * y))) x :=
    h2.log (by positivity)
  convert h3.const_mul (-(p⁻¹)) using 1
  rw [show -p * x = -(p * x) by ring, show -p * y = -(p * y) by ring,
    Real.exp_neg, Real.exp_neg]
  have hx : Real.exp (p * x) ≠ 0 := Real.exp_ne_zero _
  have hy : Real.exp (p * y) ≠ 0 := Real.exp_ne_zero _
  have hsum : Real.exp (p * x) + Real.exp (p * y) ≠ 0 := by positivity
  field_simp
  ring

/-- Right partial derivative of `Real.pAddLSE` for `p ≠ 0`:
$\partial_y \mathrm{pAddLSE}_p(x, y) = e^{px} / (e^{px} + e^{py})$. -/
lemma hasDerivAt_pAddLSE_right {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    HasDerivAt (fun t ↦ pAddLSE p x t)
      (Real.exp (p * x) / (Real.exp (p * x) + Real.exp (p * y))) y := by
  simpa only [pAddLSE_comm, add_comm (Real.exp (p * x))] using hasDerivAt_pAddLSE_left hp y x

/-- Left partial derivative of `Real.pCoaddLSE` for `p ≠ 0`:
$\partial_x \mathrm{pCoaddLSE}_p(x, y) = e^{px} / (e^{px} + e^{py})$. -/
lemma hasDerivAt_pCoaddLSE_left {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    HasDerivAt (fun t ↦ pCoaddLSE p t y)
      (Real.exp (p * x) / (Real.exp (p * x) + Real.exp (p * y))) x := by
  simp only [pCoaddLSE_def]
  have h1 : HasDerivAt (fun t ↦ p * t) p x := by
    simpa using (hasDerivAt_id x).const_mul p
  have h2 : HasDerivAt (fun t ↦ Real.exp (p * t) + Real.exp (p * y))
      (Real.exp (p * x) * p) x := (h1.exp).add_const _
  have h3 : HasDerivAt (fun t ↦ Real.log (Real.exp (p * t) + Real.exp (p * y)))
      (Real.exp (p * x) * p / (Real.exp (p * x) + Real.exp (p * y))) x :=
    h2.log (by positivity)
  convert h3.const_mul p⁻¹ using 1
  have hsum : Real.exp (p * x) + Real.exp (p * y) ≠ 0 := by positivity
  field_simp

/-- Right partial derivative of `Real.pCoaddLSE` for `p ≠ 0`:
$\partial_y \mathrm{pCoaddLSE}_p(x, y) = e^{py} / (e^{px} + e^{py})$. -/
lemma hasDerivAt_pCoaddLSE_right {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    HasDerivAt (fun t ↦ pCoaddLSE p x t)
      (Real.exp (p * y) / (Real.exp (p * x) + Real.exp (p * y))) y := by
  simpa only [pCoaddLSE_comm, add_comm (Real.exp (p * x))] using hasDerivAt_pCoaddLSE_left hp y x

/-- Value of the left partial derivative of `Real.pAddLSE` for `p ≠ 0`. -/
lemma deriv_pAddLSE_left {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    deriv (fun t ↦ pAddLSE p t y) x =
      Real.exp (p * y) / (Real.exp (p * x) + Real.exp (p * y)) :=
  (hasDerivAt_pAddLSE_left hp x y).deriv

/-- Value of the right partial derivative of `Real.pAddLSE` for `p ≠ 0`. -/
lemma deriv_pAddLSE_right {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    deriv (fun t ↦ pAddLSE p x t) y =
      Real.exp (p * x) / (Real.exp (p * x) + Real.exp (p * y)) :=
  (hasDerivAt_pAddLSE_right hp x y).deriv

/-- Value of the left partial derivative of `Real.pCoaddLSE` for `p ≠ 0`. -/
lemma deriv_pCoaddLSE_left {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    deriv (fun t ↦ pCoaddLSE p t y) x =
      Real.exp (p * x) / (Real.exp (p * x) + Real.exp (p * y)) :=
  (hasDerivAt_pCoaddLSE_left hp x y).deriv

/-- Value of the right partial derivative of `Real.pCoaddLSE` for `p ≠ 0`. -/
lemma deriv_pCoaddLSE_right {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    deriv (fun t ↦ pCoaddLSE p x t) y =
      Real.exp (p * y) / (Real.exp (p * x) + Real.exp (p * y)) :=
  (hasDerivAt_pCoaddLSE_right hp x y).deriv

/-- Strict positivity of the left partial derivative of `Real.pAddLSE` for `p ≠ 0`. -/
lemma deriv_pAddLSE_left_pos {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    0 < deriv (fun t ↦ pAddLSE p t y) x := by
  rw [deriv_pAddLSE_left hp]
  positivity

/-- Strict positivity of the right partial derivative of `Real.pAddLSE` for `p ≠ 0`. -/
lemma deriv_pAddLSE_right_pos {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    0 < deriv (fun t ↦ pAddLSE p x t) y := by
  rw [deriv_pAddLSE_right hp]
  positivity

/-- Strict positivity of the left partial derivative of `Real.pCoaddLSE` for `p ≠ 0`. -/
lemma deriv_pCoaddLSE_left_pos {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    0 < deriv (fun t ↦ pCoaddLSE p t y) x := by
  rw [deriv_pCoaddLSE_left hp]
  positivity

/-- Strict positivity of the right partial derivative of `Real.pCoaddLSE` for `p ≠ 0`. -/
lemma deriv_pCoaddLSE_right_pos {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    0 < deriv (fun t ↦ pCoaddLSE p x t) y := by
  rw [deriv_pCoaddLSE_right hp]
  positivity

/-- Strict monotonicity of `Real.pAddLSE` in the left argument for `0 < p`. -/
lemma strictMono_pAddLSE_left {p : ℝ} (hp : 0 < p) (y : ℝ) :
    StrictMono (fun x ↦ pAddLSE p x y) :=
  strictMono_of_deriv_pos (fun x ↦ deriv_pAddLSE_left_pos hp.ne' x y)

/-- Strict monotonicity of `Real.pAddLSE` in the right argument for `0 < p`. -/
lemma strictMono_pAddLSE_right {p : ℝ} (hp : 0 < p) (x : ℝ) :
    StrictMono (fun y ↦ pAddLSE p x y) :=
  strictMono_of_deriv_pos (fun y ↦ deriv_pAddLSE_right_pos hp.ne' x y)

/-- Strict monotonicity of `Real.pCoaddLSE` in the left argument for `0 < p`. -/
lemma strictMono_pCoaddLSE_left {p : ℝ} (hp : 0 < p) (y : ℝ) :
    StrictMono (fun x ↦ pCoaddLSE p x y) :=
  strictMono_of_deriv_pos (fun x ↦ deriv_pCoaddLSE_left_pos hp.ne' x y)

/-- Strict monotonicity of `Real.pCoaddLSE` in the right argument for `0 < p`. -/
lemma strictMono_pCoaddLSE_right {p : ℝ} (hp : 0 < p) (x : ℝ) :
    StrictMono (fun y ↦ pCoaddLSE p x y) :=
  strictMono_of_deriv_pos (fun y ↦ deriv_pCoaddLSE_right_pos hp.ne' x y)

/-- Joint monotonicity of `Real.pAddLSE` in both entries for `0 < p`. -/
@[gcongr]
lemma pAddLSE_le_pAddLSE {p : ℝ} (hp : 0 < p) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : pAddLSE p x₁ y₁ ≤ pAddLSE p x₂ y₂ :=
  ((strictMono_pAddLSE_left hp y₁).monotone hx).trans
    ((strictMono_pAddLSE_right hp x₂).monotone hy)

/-- Joint monotonicity of `Real.pCoaddLSE` in both entries for `0 < p`. -/
@[gcongr]
lemma pCoaddLSE_le_pCoaddLSE {p : ℝ} (hp : 0 < p) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : pCoaddLSE p x₁ y₁ ≤ pCoaddLSE p x₂ y₂ :=
  ((strictMono_pCoaddLSE_left hp y₁).monotone hx).trans
    ((strictMono_pCoaddLSE_right hp x₂).monotone hy)

/-! ### Tropical hardness limits -/

/-- Tropical hardness limit: `Real.pAddLSE p x y` converges to `x ⊓ y` as `p → +∞`. -/
lemma tendsto_pAddLSE_atTop (x y : ℝ) :
    Tendsto (fun p ↦ pAddLSE p x y) atTop (𝓝 (x ⊓ y)) := by
  wlog hxy : x ≤ y
  · have hyx : y ≤ x := (le_total x y).resolve_left hxy
    simpa only [pAddLSE_comm, inf_comm] using this y x hyx
  rw [inf_of_le_left hxy]
  have hlim : Tendsto (fun p : ℝ ↦ x - p⁻¹ * Real.log 2) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul_const (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    rw [← pAddLSE_self hp.ne' x]
    exact (strictMono_pAddLSE_right hp x).monotone hxy
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (pAddLSE_lt_left hp x y).le

/-- Tropical hardness limit: `Real.pCoaddLSE p x y` converges to `x ⊔ y` as `p → +∞`. -/
lemma tendsto_pCoaddLSE_atTop (x y : ℝ) :
    Tendsto (fun p ↦ pCoaddLSE p x y) atTop (𝓝 (x ⊔ y)) := by
  have h := (tendsto_pAddLSE_atTop (-x) (-y)).neg
  simpa only [← pCoaddLSE_eq_neg_pAddLSE, neg_inf, neg_neg] using h

/-- Negative-parameter tropical limit: `Real.pAddLSE p x y` converges to `x ⊔ y` as `p → -∞`. -/
lemma tendsto_pAddLSE_atBot (x y : ℝ) :
    Tendsto (fun p ↦ pAddLSE p x y) atBot (𝓝 (x ⊔ y)) := by
  simpa only [Function.comp_def, pCoaddLSE_neg_param] using
    (tendsto_pCoaddLSE_atTop x y).comp tendsto_neg_atBot_atTop

/-- Negative-parameter tropical limit: `Real.pCoaddLSE p x y` converges to `x ⊓ y` as `p → -∞`. -/
lemma tendsto_pCoaddLSE_atBot (x y : ℝ) :
    Tendsto (fun p ↦ pCoaddLSE p x y) atBot (𝓝 (x ⊓ y)) := by
  simpa only [Function.comp_def, pAddLSE_neg_param] using
    (tendsto_pAddLSE_atTop x y).comp tendsto_neg_atBot_atTop

end Real
