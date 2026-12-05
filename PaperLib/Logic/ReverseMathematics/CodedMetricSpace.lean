module

public import PaperLib.Logic.ReverseMathematics.TypeCombinators

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Coded Complete Separable Metric Spaces in Higher-Order Reverse Mathematics

This module formalizes coded complete separable metric spaces (`CodedCSMS`) over arbitrary
extensional finite-type structures `TypeStructure` in the sense of Simpson (Sections II.5 and
III.2), together with nonnegative rational codes over `ExpArith` carriers:

- **Nonnegative rational codes**: Cantor-paired codes `q : M.natCarrier` representing
  $\mathrm{qNum}(q) / \mathrm{qDen}(q)$ with strictly positive denominator
  `qDen q = mUnpair2 q + 1`, order relations `qLe`, `qLt`, `qEq`, constructors `qZero`, `qMake`,
  `qPow2Neg`, `qAdd`, and internal `TypeStructure` operators `opQNum`, `opQDen`, `opQLe`, `opQLt`,
  `opQAdd`, `opQPow2Neg`;
- **Coded complete separable metric spaces (`CodedCSMS`)**: dense base predicate `memBase`,
  distinguished base point `basePt`, and dyadic distance approximator `distApprox`, generating
  rapidly Cauchy points `IsPoint`, metric relations `DistLt`, `DistGt`, `DistLe`, `DistLtPow2`,
  `DistGtPow2`, `DistLePow2`, `PointEq`, $\Sigma^0_1$ quantifier-free witness operators, metric
  convergence `TendstoMetric`, Cauchy completeness `limPointOp`, and total-boundedness compactness
  (`IsCompactWitness`, `IsCompact`).

## Main declarations

- `TypeStructure.ofNat_toNat_eq`, `TypeStructure.qNum`, `TypeStructure.qDen`, `TypeStructure.qMake`,
  `TypeStructure.qZero`, `TypeStructure.qPow2Neg`, `TypeStructure.qLe`, `TypeStructure.qLt`,
  `TypeStructure.qEq`, `TypeStructure.qAdd`, `TypeStructure.opQNum`, `TypeStructure.opQDen`,
  `TypeStructure.opQLe`, `TypeStructure.opQLt`, `TypeStructure.opQAdd`, `TypeStructure.opQPow2Neg`.
- `TypeStructure.CodedCSMS`, `TypeStructure.CodedCSMS.InBase`,
  `TypeStructure.CodedCSMS.BaseDistLePow2`, `TypeStructure.CodedCSMS.IsPoint`,
  `TypeStructure.CodedCSMS.ofBase`, `TypeStructure.CodedCSMS.dNum`,
  `TypeStructure.CodedCSMS.DistLt`, `TypeStructure.CodedCSMS.DistGt`,
  `TypeStructure.CodedCSMS.DistLe`, `TypeStructure.CodedCSMS.DistLtPow2`,
  `TypeStructure.CodedCSMS.DistGtPow2`, `TypeStructure.CodedCSMS.DistLePow2`,
  `TypeStructure.CodedCSMS.PointEq`, `TypeStructure.CodedCSMS.TendstoMetric`,
  `TypeStructure.CodedCSMS.limPointOp`, `TypeStructure.CodedCSMS.IsCompactWitness`,
  `TypeStructure.CodedCSMS.IsCompact`.

-:
  - S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press
    (2009), Sections II.5 and III.2.
-/

public section

open scoped SimpleType

namespace TypeStructure

/-! ### 1. Combinator Application Helpers and Nonnegative Rational Codes -/

section CombOpHelpers

theorem ofNat_toNat_eq {M : TypeStructure} (x : M.carrier .base) (n : M.natCarrier)
    (h : M.toNat x = n) : x = M.ofNat n :=
  M.toNat_inj.mp (h.trans (M.toNat_ofNat n).symm)

theorem app_opSub {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x y : M.natCarrier) :
    M.app (M.app (opSub hC hA) (M.ofNat x)) (M.ofNat y) = M.ofNat (ExpArith.subM x y) :=
  ofNat_toNat_eq _ _ (toNat_app_opSub_eq_subM hC hA hQF x y)

theorem app_opMPair {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x y : M.natCarrier) :
    M.app (M.app (opMPair hC hA) (M.ofNat x)) (M.ofNat y) = M.ofNat (ExpArith.mPair x y) :=
  ofNat_toNat_eq _ _ (toNat_app_opMPair hC hA hQF x y)

theorem app_opMUnpair1 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (p : M.natCarrier) :
    M.app (opMUnpair1 hC hA) (M.ofNat p) = M.ofNat (ExpArith.mUnpair1 p) :=
  ofNat_toNat_eq _ _ (by rw [← M.evalNat1_def]; exact evalNat1_opMUnpair1 hC hA hQF hI0 p)

theorem app_opMUnpair2 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (p : M.natCarrier) :
    M.app (opMUnpair2 hC hA) (M.ofNat p) = M.ofNat (ExpArith.mUnpair2 p) :=
  ofNat_toNat_eq _ _ (by rw [← M.evalNat1_def]; exact evalNat1_opMUnpair2 hC hA hQF hI0 p)

theorem app_opDivM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {a b : M.natCarrier} (hb : 0 < b) :
    M.app (M.app (opDivM hC hA) (M.ofNat a)) (M.ofNat b) = M.ofNat (ExpArith.divM a b) :=
  ofNat_toNat_eq _ _ (toNat_app_opDivM hC hA hQF hI0 hb)

theorem app_opModM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {a b : M.natCarrier} (hb : 0 < b) :
    M.app (M.app (opModM hC hA) (M.ofNat a)) (M.ofNat b) = M.ofNat (ExpArith.modM a b) :=
  ofNat_toNat_eq _ _ (toNat_app_opModM hC hA hQF hI0 hb)

theorem app_opSeqAt {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (K c i : M.natCarrier) :
    M.app (M.app (M.app (opSeqAt hC hA) (M.ofNat K)) (M.ofNat c)) (M.ofNat i) =
      M.ofNat (ExpArith.seqAt K c i) :=
  ofNat_toNat_eq _ _ (toNat_app_opSeqAt hC hA hQF hI0 K c i)

theorem app_opSeqPrefix {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (K c t : M.natCarrier) :
    M.app (M.app (M.app (opSeqPrefix hC hA) (M.ofNat K)) (M.ofNat c)) (M.ofNat t) =
      M.ofNat (ExpArith.seqPrefix K c t) :=
  ofNat_toNat_eq _ _ (toNat_app_opSeqPrefix hC hA hQF hI0 K c t)

theorem app_opIte01_of_ne_zero {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    {c : M.natCarrier} (hc : c ≠ 0) (a b : M.natCarrier) :
    M.app (M.app (M.app (opIte01 hC hA) (M.ofNat c)) (M.ofNat a)) (M.ofNat b) = M.ofNat a :=
  ofNat_toNat_eq _ _ (toNat_app_opIte01_of_ne_zero hC hA hc a b)

theorem app_opIte01_zero {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (a b : M.natCarrier) :
    M.app (M.app (M.app (opIte01 hC hA) (M.ofNat 0)) (M.ofNat a)) (M.ofNat b) = M.ofNat b :=
  ofNat_toNat_eq _ _ (toNat_app_opIte01_zero hC hA a b)

end CombOpHelpers

section NonnegRationals

private theorem lt_of_mul_lt_pos_left {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : c * a < c * b) : a < b := by
  by_contra hge; exact not_le_of_gt h (mul_le_mul_of_nonneg_left (not_lt.mp hge) zero_le)

private theorem lt_of_mul_lt_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : a * c < b * c) : a < b := by
  by_contra hge; exact not_le_of_gt h (mul_le_mul_of_nonneg_right (not_lt.mp hge) zero_le)

/-- Numerator $\mathrm{mUnpair1}(q)$ of a nonnegative rational code $q \in M_0$. -/
noncomputable def qNum {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ := ExpArith.mUnpair1 q

theorem qNum_def {M₀ : Type*} [ExpArith M₀] (q : M₀) : qNum q = ExpArith.mUnpair1 q := by rfl

/-- Positive denominator $\mathrm{mUnpair2}(q) + 1$ of a nonnegative rational code $q \in M_0$. -/
noncomputable def qDen {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ := ExpArith.mUnpair2 q + 1

theorem qDen_def {M₀ : Type*} [ExpArith M₀] (q : M₀) : qDen q = ExpArith.mUnpair2 q + 1 := by rfl

/-- Every rational code has strictly positive denominator. -/
theorem qDen_pos {M₀ : Type*} [ExpArith M₀] (q : M₀) : 0 < qDen q :=
  lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)

/-- Encodes the fraction $\mathrm{num} / (\mathrm{denPred} + 1)$. -/
noncomputable def qMake {M₀ : Type*} [ExpArith M₀] (num denPred : M₀) : M₀ :=
  ExpArith.mPair num denPred

theorem qMake_def {M₀ : Type*} [ExpArith M₀] (num denPred : M₀) :
    qMake num denPred = ExpArith.mPair num denPred := by rfl

theorem qNum_qMake {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (num denPred : M₀) : qNum (qMake num denPred) = num := ExpArith.mUnpair1_mPair hI0 num denPred

theorem qDen_qMake {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (num denPred : M₀) : qDen (qMake num denPred) = denPred + 1 := by
  rw [qDen_def, qMake_def, ExpArith.mUnpair2_mPair hI0]

/-- Canonical rational code for $0 = 0 / 1$. -/
noncomputable def qZero {M₀ : Type*} [ExpArith M₀] : M₀ := qMake 0 0

theorem qZero_def {M₀ : Type*} [ExpArith M₀] : (qZero : M₀) = qMake 0 0 := by rfl

/-- Canonical rational code for $2^{-k} = 1 / 2^k$. -/
noncomputable def qPow2Neg {M₀ : Type*} [ExpArith M₀] (k : M₀) : M₀ :=
  qMake 1 (ExpArith.subM (ExpArith.exp2 k) 1)

theorem qPow2Neg_def {M₀ : Type*} [ExpArith M₀] (k : M₀) :
    qPow2Neg k = qMake 1 (ExpArith.subM (ExpArith.exp2 k) 1) := by rfl

theorem qNum_qPow2Neg {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (k : M₀) : qNum (qPow2Neg k) = 1 := qNum_qMake hI0 1 _

theorem qDen_qPow2Neg {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (k : M₀) : qDen (qPow2Neg k) = ExpArith.exp2 k := by
  rw [qPow2Neg_def, qDen_qMake hI0]
  exact ExpArith.subM_add_cancel (one_le_of_ne_zero (ne_of_gt (ExpArith.exp2_pos k)))

/-- Weak inequality $q_1 \le_{\mathbb{Q}} q_2$ on nonnegative rational codes. -/
def qLe {M₀ : Type*} [ExpArith M₀] (q₁ q₂ : M₀) : Prop :=
  qNum q₁ * qDen q₂ ≤ qNum q₂ * qDen q₁

@[simp, grind =] theorem qLe_iff {M₀ : Type*} [ExpArith M₀] {q₁ q₂ : M₀} :
    qLe q₁ q₂ ↔ qNum q₁ * qDen q₂ ≤ qNum q₂ * qDen q₁ := by rfl

/-- Strict inequality $q_1 <_{\mathbb{Q}} q_2$ on nonnegative rational codes. -/
def qLt {M₀ : Type*} [ExpArith M₀] (q₁ q₂ : M₀) : Prop :=
  qNum q₁ * qDen q₂ < qNum q₂ * qDen q₁

@[simp, grind =] theorem qLt_iff {M₀ : Type*} [ExpArith M₀] {q₁ q₂ : M₀} :
    qLt q₁ q₂ ↔ qNum q₁ * qDen q₂ < qNum q₂ * qDen q₁ := by rfl

/-- Equality $q_1 =_{\mathbb{Q}} q_2$ of represented nonnegative rationals. -/
def qEq {M₀ : Type*} [ExpArith M₀] (q₁ q₂ : M₀) : Prop :=
  qNum q₁ * qDen q₂ = qNum q₂ * qDen q₁

@[simp, grind =] theorem qEq_iff {M₀ : Type*} [ExpArith M₀] {q₁ q₂ : M₀} :
    qEq q₁ q₂ ↔ qNum q₁ * qDen q₂ = qNum q₂ * qDen q₁ := by rfl

/-- Formal sum of two nonnegative rational codes. -/
noncomputable def qAdd {M₀ : Type*} [ExpArith M₀] (q₁ q₂ : M₀) : M₀ :=
  qMake (qNum q₁ * qDen q₂ + qNum q₂ * qDen q₁) (ExpArith.subM (qDen q₁ * qDen q₂) 1)

theorem qAdd_def {M₀ : Type*} [ExpArith M₀] (q₁ q₂ : M₀) : qAdd q₁ q₂ =
    qMake (qNum q₁ * qDen q₂ + qNum q₂ * qDen q₁) (ExpArith.subM (qDen q₁ * qDen q₂) 1) := by rfl

theorem qNum_qAdd {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (q₁ q₂ : M₀) : qNum (qAdd q₁ q₂) = qNum q₁ * qDen q₂ + qNum q₂ * qDen q₁ := qNum_qMake hI0 _ _

theorem qDen_qAdd {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (q₁ q₂ : M₀) : qDen (qAdd q₁ q₂) = qDen q₁ * qDen q₂ := by
  rw [qAdd_def, qDen_qMake hI0]
  exact ExpArith.subM_add_cancel
    (one_le_of_ne_zero (ne_of_gt (mul_pos (qDen_pos q₁) (qDen_pos q₂))))

theorem qLe_trans {M₀ : Type*} [ExpArith M₀] {q₁ q₂ q₃ : M₀}
    (h₁₂ : qLe q₁ q₂) (h₂₃ : qLe q₂ q₃) : qLe q₁ q₃ := by
  rw [qLe_iff] at *; by_contra hlt
  have hmul : qDen q₂ * (qNum q₁ * qDen q₃) ≤ qDen q₂ * (qNum q₃ * qDen q₁) := calc
    qDen q₂ * (qNum q₁ * qDen q₃) = (qNum q₁ * qDen q₂) * qDen q₃ := by ring
    _ ≤ (qNum q₂ * qDen q₁) * qDen q₃ := mul_le_mul_of_nonneg_right h₁₂ zero_le
    _ = (qNum q₂ * qDen q₃) * qDen q₁ := by ring
    _ ≤ (qNum q₃ * qDen q₂) * qDen q₁ := mul_le_mul_of_nonneg_right h₂₃ zero_le
    _ = qDen q₂ * (qNum q₃ * qDen q₁) := by ring
  exact not_lt_of_ge hmul (mul_lt_mul_of_pos_left (not_le.mp hlt) (qDen_pos q₂))

theorem qLt_of_qLt_of_qLe {M₀ : Type*} [ExpArith M₀] {q₁ q₂ q₃ : M₀}
    (h₁₂ : qLt q₁ q₂) (h₂₃ : qLe q₂ q₃) : qLt q₁ q₃ := by
  rw [qLt_iff] at *; rw [qLe_iff] at h₂₃; refine lt_of_mul_lt_pos_left (c := qDen q₂) ?_
  calc qDen q₂ * (qNum q₁ * qDen q₃) = (qNum q₁ * qDen q₂) * qDen q₃ := by ring
    _ < (qNum q₂ * qDen q₁) * qDen q₃ := mul_lt_mul_of_pos_right h₁₂ (qDen_pos q₃)
    _ = (qNum q₂ * qDen q₃) * qDen q₁ := by ring
    _ ≤ (qNum q₃ * qDen q₂) * qDen q₁ := mul_le_mul_of_nonneg_right h₂₃ zero_le
    _ = qDen q₂ * (qNum q₃ * qDen q₁) := by ring

theorem qLt_of_qLe_of_qLt {M₀ : Type*} [ExpArith M₀] {q₁ q₂ q₃ : M₀}
    (h₁₂ : qLe q₁ q₂) (h₂₃ : qLt q₂ q₃) : qLt q₁ q₃ := by
  rw [qLt_iff] at *; rw [qLe_iff] at h₁₂; refine lt_of_mul_lt_pos_left (c := qDen q₂) ?_
  calc qDen q₂ * (qNum q₁ * qDen q₃) = (qNum q₁ * qDen q₂) * qDen q₃ := by ring
    _ ≤ (qNum q₂ * qDen q₁) * qDen q₃ := mul_le_mul_of_nonneg_right h₁₂ zero_le
    _ = (qNum q₂ * qDen q₃) * qDen q₁ := by ring
    _ < (qNum q₃ * qDen q₂) * qDen q₁ := mul_lt_mul_of_pos_right h₂₃ (qDen_pos q₁)
    _ = qDen q₂ * (qNum q₃ * qDen q₁) := by ring

/-- Internal numerator operator `opQNum` in `M`. -/
noncomputable def opQNum {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) := opMUnpair1 hC hA

theorem evalNat1_opQNum {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (q : M.natCarrier) : M.evalNat1 (opQNum hC hA) q = qNum q := evalNat1_opMUnpair1 hC hA hQF hI0 q

theorem app_opQNum {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (q : M.natCarrier) : M.app (opQNum hC hA) (M.ofNat q) = M.ofNat (qNum q) :=
  app_opMUnpair1 hC hA hQF hI0 q

/-- Internal denominator operator `opQDen` in `M`. -/
noncomputable def opQDen {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  (CombTerm.lam hC <|
    .app (.app (.val (opAdd hA)) (.app (.val (opMUnpair2 hC hA)) .here)) (.val (M.ofNat 1))).compile

theorem evalNat1_opQDen {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (q : M.natCarrier) : M.evalNat1 (opQDen hC hA) q = qDen q := by
  simp only [opQDen, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, app_opMUnpair2 hC hA hQF hI0, toNat_app_opAdd]; rfl

theorem app_opQDen {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (q : M.natCarrier) : M.app (opQDen hC hA) (M.ofNat q) = M.ofNat (qDen q) :=
  ofNat_toNat_eq _ _ (by rw [← M.evalNat1_def, evalNat1_opQDen hC hA hQF hI0 q])

/-- Internal rational-inequality indicator `opQLe q₁ q₂ = 1 ↔ qLe q₁ q₂`. -/
noncomputable def opQLe {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <| .app (.app (.val (opLeInd hA))
    (.app (.app (.val (opMul hA)) (.app (.val (opQNum hC hA)) CombTerm.v1))
      (.app (.val (opQDen hC hA)) .here)))
    (.app (.app (.val (opMul hA)) (.app (.val (opQNum hC hA)) .here))
      (.app (.val (opQDen hC hA)) CombTerm.v1))).compile

theorem toNat_app_opQLe_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (q₁ q₂ : M.natCarrier) :
    M.toNat (M.app (M.app (opQLe hC hA) (M.ofNat q₁)) (M.ofNat q₂)) ≤ 1 := by
  simp only [opQLe, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
    CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (M.app (opMul hA) _) _),
    ← M.ofNat_toNat (M.app (M.app (opMul hA) (M.app (opQNum hC hA) (M.ofNat q₂))) _)]
  exact eval_opLeInd_le hA _ _

theorem toNat_app_opQLe_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (q₁ q₂ : M.natCarrier) :
    M.toNat (M.app (M.app (opQLe hC hA) (M.ofNat q₁)) (M.ofNat q₂)) = 1 ↔ qLe q₁ q₂ := by
  simp only [opQLe, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
    CombTerm.eval_v1, app_opQNum hC hA hQF hI0, app_opQDen hC hA hQF hI0, app_opMul,
    eval_opLeInd_eq_one_iff, qLe_iff]

/-- Internal strict rational-inequality indicator `opQLt q₁ q₂ = 1 ↔ qLt q₁ q₂`. -/
noncomputable def opQLt {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opNot01 hC hA)) (.app (.app (.val (opQLe hC hA)) .here) CombTerm.v1)).compile

theorem toNat_app_opQLt_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (q₁ q₂ : M.natCarrier) :
    M.toNat (M.app (M.app (opQLt hC hA) (M.ofNat q₁)) (M.ofNat q₂)) ≤ 1 := by
  simp only [opQLt, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
    CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (M.app (opQLe hC hA) _) _), ← M.evalNat1_def]
  exact evalNat1_opNot01_le hC hA _

theorem toNat_app_opQLt_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (q₁ q₂ : M.natCarrier) :
    M.toNat (M.app (M.app (opQLt hC hA) (M.ofNat q₁)) (M.ofNat q₂)) = 1 ↔ qLt q₁ q₂ := by
  simp only [opQLt, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
    CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (M.app (opQLe hC hA) _) _), ← M.evalNat1_def,
    evalNat1_opNot01_eq_one_iff]
  have h1 := toNat_app_opQLe_eq_one_iff hC hA hQF hI0 q₂ q₁
  exact ⟨fun h0 ↦ not_le.mp (mt h1.mpr fun hq ↦ zero_ne_one (h0.symm.trans hq)),
    fun hnq ↦ eq_zero_of_le_one_of_ne_one (toNat_app_opQLe_le hC hA q₂ q₁)
      (mt h1.mp (not_le.mpr hnq))⟩

/-- Internal rational-addition operator `opQAdd q₁ q₂ = qAdd q₁ q₂`. -/
noncomputable def opQAdd {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  let n₁ : CombTerm M [.base, .base] .base := .app (.val (opQNum hC hA)) CombTerm.v1
  let d₁ : CombTerm M [.base, .base] .base := .app (.val (opQDen hC hA)) CombTerm.v1
  let n₂ : CombTerm M [.base, .base] .base := .app (.val (opQNum hC hA)) .here
  let d₂ : CombTerm M [.base, .base] .base := .app (.val (opQDen hC hA)) .here
  (CombTerm.lam hC <| CombTerm.lam hC <| .app (.app (.val (opMPair hC hA))
    (.app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA)) n₁) d₂))
      (.app (.app (.val (opMul hA)) n₂) d₁)))
    (.app (.app (.val (opSub hC hA)) (.app (.app (.val (opMul hA)) d₁) d₂))
      (.val (M.ofNat 1)))).compile

theorem toNat_app_opQAdd {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (q₁ q₂ : M.natCarrier) :
    M.toNat (M.app (M.app (opQAdd hC hA) (M.ofNat q₁)) (M.ofNat q₂)) = qAdd q₁ q₂ := by
  simp only [opQAdd, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, app_opQNum hC hA hQF hI0, app_opQDen hC hA hQF hI0,
    app_opMul, app_opAdd, app_opSub hC hA hQF, toNat_app_opMPair hC hA hQF]
  rfl

/-- Internal operator `opQPow2Neg k = qPow2Neg k`. -/
noncomputable def opQPow2Neg {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  (CombTerm.lam hC <| .app (.app (.val (opMPair hC hA)) (.val (M.ofNat 1)))
    (.app (.app (.val (opSub hC hA)) (.app (.val (opExp2 hA)) .here)) (.val (M.ofNat 1)))).compile

theorem evalNat1_opQPow2Neg {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (k : M.natCarrier) :
    M.evalNat1 (opQPow2Neg hC hA) k = qPow2Neg k := by
  simp only [opQPow2Neg, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, app_opExp2, app_opSub hC hA hQF, toNat_app_opMPair hC hA hQF]
  rfl

end NonnegRationals

/-! ### 2. Coded Complete Separable Metric Spaces (Simpson II.5) -/

/-- Coded complete separable metric space over `M : TypeStructure` (Simpson II.5.1): a countable
nonempty dense base $\{a \in M_0 \mid \mathrm{memBase}(a) = 1\}$ with distinguished base point
`basePt` and dyadic pseudometric approximator `distApprox(a, b, k)` representing
$\lfloor 2^k d_A(a, b) \rfloor$. -/
@[ext]
structure CodedCSMS (M : TypeStructure) where
  /-- Characteristic indicator of the countable dense base $A \subseteq M_0$. -/
  memBase : M.carrier (.base ⇒ .base)
  /-- Distinguished element witnessing $A \neq \emptyset$. -/
  basePt : M.natCarrier
  /-- Proof that `basePt` belongs to $A$. -/
  memBase_basePt : M.evalNat1 memBase basePt = 1
  /-- Dyadic distance numerator `distApprox a b k` approximating $2^k d_A(a, b)$. -/
  distApprox : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)
  /-- Zero self-distance on $A$. -/
  dist_self : ∀ a k : M.natCarrier, M.evalNat1 memBase a = 1 →
    M.toNat (M.app (M.app (M.app distApprox (M.ofNat a)) (M.ofNat a)) (M.ofNat k)) = 0
  /-- Symmetry on $A$. -/
  dist_symm : ∀ a b k : M.natCarrier,
    M.evalNat1 memBase a = 1 → M.evalNat1 memBase b = 1 →
    M.toNat (M.app (M.app (M.app distApprox (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) =
      M.toNat (M.app (M.app (M.app distApprox (M.ofNat b)) (M.ofNat a)) (M.ofNat k))
  /-- Dyadic Cauchy coherence $|u(a,b,k) 2^{-k} - u(a,b,m) 2^{-m}| \le 2^{-k} + 2^{-m}$ on $A$. -/
  dist_cauchy : ∀ a b k m : M.natCarrier,
    M.evalNat1 memBase a = 1 → M.evalNat1 memBase b = 1 →
    M.toNat (M.app (M.app (M.app distApprox (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) *
      ExpArith.exp2 m ≤
    M.toNat (M.app (M.app (M.app distApprox (M.ofNat a)) (M.ofNat b)) (M.ofNat m)) *
      ExpArith.exp2 k + ExpArith.exp2 m + ExpArith.exp2 k
  /-- Approximate triangle inequality $u(a, c, k) \le u(a, b, k) + u(b, c, k) + 1$ on $A$. -/
  dist_triangle : ∀ a b c k : M.natCarrier,
    M.evalNat1 memBase a = 1 → M.evalNat1 memBase b = 1 → M.evalNat1 memBase c = 1 →
    M.toNat (M.app (M.app (M.app distApprox (M.ofNat a)) (M.ofNat c)) (M.ofNat k)) ≤
    M.toNat (M.app (M.app (M.app distApprox (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) +
      M.toNat (M.app (M.app (M.app distApprox (M.ofNat b)) (M.ofNat c)) (M.ofNat k)) + 1

namespace CodedCSMS

variable {M : TypeStructure} (X : CodedCSMS M)

/-- Predicate $a \in A$ asserting that $a \in M_0$ belongs to the dense base of `X`. -/
def InBase (a : M.natCarrier) : Prop := M.evalNat1 X.memBase a = 1

@[simp, grind =] theorem inBase_iff {a : M.natCarrier} :
    X.InBase a ↔ M.evalNat1 X.memBase a = 1 := by rfl

theorem inBase_basePt : X.InBase X.basePt := X.memBase_basePt

/-- Evaluates `X.distApprox` at `(a, b, k)` in `M.natCarrier`. -/
def u (a b k : M.natCarrier) : M.natCarrier :=
  M.toNat (M.app (M.app (M.app X.distApprox (M.ofNat a)) (M.ofNat b)) (M.ofNat k))

theorem u_def (a b k : M.natCarrier) : X.u a b k =
    M.toNat (M.app (M.app (M.app X.distApprox (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) := by rfl

theorem u_self {a : M.natCarrier} (ha : X.InBase a) (k : M.natCarrier) : X.u a a k = 0 :=
  X.dist_self a k ha

theorem u_symm {a b : M.natCarrier} (ha : X.InBase a) (hb : X.InBase b) (k : M.natCarrier) :
    X.u a b k = X.u b a k := X.dist_symm a b k ha hb

theorem u_cauchy {a b : M.natCarrier} (ha : X.InBase a) (hb : X.InBase b) (k m : M.natCarrier) :
    X.u a b k * ExpArith.exp2 m ≤
      X.u a b m * ExpArith.exp2 k + ExpArith.exp2 m + ExpArith.exp2 k :=
  X.dist_cauchy a b k m ha hb

theorem u_triangle {a b c : M.natCarrier} (ha : X.InBase a) (hb : X.InBase b) (hc : X.InBase c)
    (k : M.natCarrier) : X.u a c k ≤ X.u a b k + X.u b c k + 1 := X.dist_triangle a b c k ha hb hc

/-- Base inequality $d_A(a, b) \le 2^{-j}$ expressed across all dyadic precisions $k$. -/
def BaseDistLePow2 (a b j : M.natCarrier) : Prop :=
  ∀ k : M.natCarrier, X.u a b k * ExpArith.exp2 j ≤ ExpArith.exp2 k + ExpArith.exp2 j

@[simp, grind =] theorem baseDistLePow2_iff {a b j : M.natCarrier} : X.BaseDistLePow2 a b j ↔
    ∀ k : M.natCarrier, X.u a b k * ExpArith.exp2 j ≤ ExpArith.exp2 k + ExpArith.exp2 j := by rfl

/-- Rapidly Cauchy base sequence $x \in \hat{A}$ representing a point of `X` (Simpson II.5.1). -/
def IsPoint (x : M.carrier (.base ⇒ .base)) : Prop :=
  (∀ k : M.natCarrier, X.InBase (M.evalNat1 x k)) ∧
    ∀ k m : M.natCarrier, k ≤ m → X.BaseDistLePow2 (M.evalNat1 x k) (M.evalNat1 x m) k

@[simp, grind =] theorem isPoint_iff {x : M.carrier (.base ⇒ .base)} : X.IsPoint x ↔
    (∀ k : M.natCarrier, X.InBase (M.evalNat1 x k)) ∧ ∀ k m : M.natCarrier, k ≤ m →
      X.BaseDistLePow2 (M.evalNat1 x k) (M.evalNat1 x m) k := by rfl

/-- Internal operator mapping `M.ofNat a` to the constant sequence `λ _. a` when `X.InBase a`, and
`λ _. X.basePt` otherwise. -/
noncomputable def ofBaseOp (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <| .app (.app (.app (.val (opIte01 hC hA))
    (.app (.app (.val (opEqInd hA)) (.app (.val X.memBase) CombTerm.v1)) (.val (M.ofNat 1))))
    CombTerm.v1) (.val (M.ofNat X.basePt))).compile

/-- Constant-sequence embedding `X.ofBase hC hA a` of a base code $a \in M_0$ into `X`. -/
noncomputable def ofBase (hC : M.HasCombinators) (hA : M.HasArithOps) (a : M.natCarrier) :
    M.carrier (.base ⇒ .base) := M.app (X.ofBaseOp hC hA) (M.ofNat a)

@[simp, grind =] theorem app_ofBaseOp (hC : M.HasCombinators) (hA : M.HasArithOps)
    (a : M.natCarrier) : M.app (X.ofBaseOp hC hA) (M.ofNat a) = X.ofBase hC hA a := by rfl

theorem evalNat1_ofBase_of_inBase (hC : M.HasCombinators) (hA : M.HasArithOps) {a : M.natCarrier}
    (ha : X.InBase a) (k : M.natCarrier) : M.evalNat1 (X.ofBase hC hA a) k = a := by
  simp only [ofBase, ofBaseOp, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_v1]
  have h1 : M.app X.memBase (M.ofNat a) = M.ofNat 1 :=
    ofNat_toNat_eq _ _ (by rw [← M.evalNat1_def, X.inBase_iff.mp ha])
  have heq : M.app (M.app (opEqInd hA) (M.ofNat 1)) (M.ofNat 1) = M.ofNat 1 :=
    ofNat_toNat_eq _ _ ((eval_opEqInd_eq_one_iff hA 1 1).mpr rfl)
  rw [h1, heq, toNat_app_opIte01_of_ne_zero hC hA one_ne_zero]

theorem isPoint_ofBase (hC : M.HasCombinators) (hA : M.HasArithOps) (a : M.natCarrier) :
    X.IsPoint (X.ofBase hC hA a) := by
  by_cases ha : X.InBase a
  · refine ⟨fun k ↦ by rw [X.evalNat1_ofBase_of_inBase hC hA ha k]; exact ha, fun k m _ l ↦ ?_⟩
    rw [X.evalNat1_ofBase_of_inBase hC hA ha k, X.evalNat1_ofBase_of_inBase hC hA ha m,
      X.u_self ha l, zero_mul]; exact zero_le
  · have hev (k : M.natCarrier) : M.evalNat1 (X.ofBase hC hA a) k = X.basePt := by
      simp only [ofBase, ofBaseOp, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_v1]
      have h0 : M.app (M.app (opEqInd hA) (M.app X.memBase (M.ofNat a))) (M.ofNat 1) =
          M.ofNat 0 := ofNat_toNat_eq _ _ (by
        rw [← M.ofNat_toNat (M.app X.memBase (M.ofNat a)), (eval_opEqInd_eq_zero_iff hA _ 1).mpr
          (by simpa [CodedCSMS.inBase_iff, M.evalNat1_def] using ha)])
      rw [h0, toNat_app_opIte01_zero]
    refine ⟨fun k ↦ by rw [hev k]; exact X.inBase_basePt, fun k m _ l ↦ ?_⟩
    rw [hev k, hev m, X.u_self X.inBase_basePt l, zero_mul]; exact zero_le

/-- Scaled distance numerator `X.dNum x y k = u(x(k+3), y(k+3), k+3)` approximating
$2^{k+3} d_X(x, y)$ within $\pm 8$. -/
def dNum (x y : M.carrier (.base ⇒ .base)) (k : M.natCarrier) : M.natCarrier :=
  X.u (M.evalNat1 x (k + 3)) (M.evalNat1 y (k + 3)) (k + 3)

theorem dNum_def (x y : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    X.dNum x y k = X.u (M.evalNat1 x (k + 3)) (M.evalNat1 y (k + 3)) (k + 3) := by rfl

theorem dNum_self {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (k : M.natCarrier) :
    X.dNum x x k = 0 := X.u_self (hx.1 (k + 3)) (k + 3)

theorem dNum_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    (k : M.natCarrier) : X.dNum x y k = X.dNum y x k :=
  X.u_symm (hx.1 (k + 3)) (hy.1 (k + 3)) (k + 3)

private theorem exp2_add_three (k : M.natCarrier) :
    ExpArith.exp2 (k + 3) = 8 * ExpArith.exp2 k := by
  rw [show (3 : M.natCarrier) = 1 + 1 + 1 by ring, ← add_assoc, ← add_assoc,
    ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_succ_eq_two_mul]
  ring

theorem dNum_cauchy {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {k m : M.natCarrier} (hkm : k ≤ m) :
    X.dNum x y k * ExpArith.exp2 (m + 3) ≤
      X.dNum x y m * ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 (m + 3) ∧
    X.dNum x y m * ExpArith.exp2 (k + 3) ≤ (X.dNum x y k + 8) * ExpArith.exp2 (m + 3) := by
  set K := k + 3; set M' := m + 3; have hKM : K ≤ M' := add_le_add_left hkm 3
  have hpow : ExpArith.exp2 K ≤ ExpArith.exp2 M' := ExpArith.exp2_mono hKM
  have hxK := hx.1 K; have hxM := hx.1 M'; have hyK := hy.1 K; have hyM := hy.1 M'
  have hdx := hx.2 K M' hKM M'; have hdy := hy.2 K M' hKM M'
  have hdx' : X.u (M.evalNat1 x M') (M.evalNat1 x K) M' * ExpArith.exp2 K ≤
      ExpArith.exp2 M' + ExpArith.exp2 K := by rw [X.u_symm hxM hxK M']; exact hdx
  have hdy' : X.u (M.evalNat1 y M') (M.evalNat1 y K) M' * ExpArith.exp2 K ≤
      ExpArith.exp2 M' + ExpArith.exp2 K := by rw [X.u_symm hyM hyK M']; exact hdy
  have tri2 {a b c d : M.natCarrier} (ha : X.InBase a) (hb : X.InBase b)
      (hc : X.InBase c) (hd : X.InBase d) :
      X.u a d M' ≤ X.u a b M' + X.u b c M' + X.u c d M' + 2 := calc
    X.u a d M' ≤ X.u a b M' + X.u b d M' + 1 := X.u_triangle ha hb hd M'
    _ ≤ X.u a b M' + (X.u b c M' + X.u c d M' + 1) + 1 :=
        add_le_add_left (add_le_add_right (X.u_triangle hb hc hd M') _) 1
    _ = _ := by ring
  constructor
  · calc X.dNum x y k * ExpArith.exp2 M'
        ≤ X.u (M.evalNat1 x K) (M.evalNat1 y K) M' * ExpArith.exp2 K +
            ExpArith.exp2 M' + ExpArith.exp2 K := X.u_cauchy hxK hyK K M'
      _ ≤ (X.u (M.evalNat1 x K) (M.evalNat1 x M') M' + X.dNum x y m +
            X.u (M.evalNat1 y M') (M.evalNat1 y K) M' + 2) * ExpArith.exp2 K +
            ExpArith.exp2 M' + ExpArith.exp2 K := add_le_add_left (add_le_add_left
            (mul_le_mul_of_nonneg_right (tri2 hxK hxM hyM hyK) zero_le) _) _
      _ = X.dNum x y m * ExpArith.exp2 K + X.u (M.evalNat1 x K) (M.evalNat1 x M') M' *
            ExpArith.exp2 K + X.u (M.evalNat1 y M') (M.evalNat1 y K) M' * ExpArith.exp2 K +
            ExpArith.exp2 M' + 3 * ExpArith.exp2 K := by ring
      _ ≤ X.dNum x y m * ExpArith.exp2 K + (ExpArith.exp2 M' + ExpArith.exp2 K) +
            (ExpArith.exp2 M' + ExpArith.exp2 K) + ExpArith.exp2 M' + 3 * ExpArith.exp2 K :=
          add_le_add_left (add_le_add_left (add_le_add (add_le_add_right hdx _) hdy') _) _
      _ = X.dNum x y m * ExpArith.exp2 K + 3 * ExpArith.exp2 M' + 5 * ExpArith.exp2 K := by ring
      _ ≤ X.dNum x y m * ExpArith.exp2 K + 3 * ExpArith.exp2 M' + 5 * ExpArith.exp2 M' :=
          add_le_add_right (mul_le_mul_of_nonneg_left hpow zero_le) _
      _ = X.dNum x y m * ExpArith.exp2 K + 8 * ExpArith.exp2 M' := by ring
  · calc X.dNum x y m * ExpArith.exp2 K
        ≤ (X.u (M.evalNat1 x M') (M.evalNat1 x K) M' + X.u (M.evalNat1 x K) (M.evalNat1 y K) M' +
            X.u (M.evalNat1 y K) (M.evalNat1 y M') M' + 2) * ExpArith.exp2 K :=
          mul_le_mul_of_nonneg_right (tri2 hxM hxK hyK hyM) zero_le
      _ = X.u (M.evalNat1 x K) (M.evalNat1 y K) M' * ExpArith.exp2 K +
            X.u (M.evalNat1 x M') (M.evalNat1 x K) M' * ExpArith.exp2 K +
            X.u (M.evalNat1 y K) (M.evalNat1 y M') M' * ExpArith.exp2 K + 2 * ExpArith.exp2 K :=
          by ring
      _ ≤ (X.dNum x y k * ExpArith.exp2 M' + ExpArith.exp2 K + ExpArith.exp2 M') +
            (ExpArith.exp2 M' + ExpArith.exp2 K) + (ExpArith.exp2 M' + ExpArith.exp2 K) +
            2 * ExpArith.exp2 K :=
          add_le_add_left (add_le_add (add_le_add (X.u_cauchy hxK hyK M' K) hdx') hdy) _
      _ = X.dNum x y k * ExpArith.exp2 M' + 3 * ExpArith.exp2 M' + 5 * ExpArith.exp2 K := by ring
      _ ≤ X.dNum x y k * ExpArith.exp2 M' + 3 * ExpArith.exp2 M' + 5 * ExpArith.exp2 M' :=
          add_le_add_right (mul_le_mul_of_nonneg_left hpow zero_le) _
      _ = (X.dNum x y k + 8) * ExpArith.exp2 M' := by ring

theorem dNum_triangle {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    (hz : X.IsPoint z) (k : M.natCarrier) : X.dNum x z k ≤ X.dNum x y k + X.dNum y z k + 1 :=
  X.u_triangle (hx.1 (k + 3)) (hy.1 (k + 3)) (hz.1 (k + 3)) (k + 3)

/-- Strict rational metric inequality $d_X(x, y) < r$ ($\Sigma^0_1$ in `M`). -/
def DistLt (x y : M.carrier (.base ⇒ .base)) (r : M.natCarrier) : Prop :=
  ∃ k : M.natCarrier, (X.dNum x y k + 8) * qDen r < qNum r * ExpArith.exp2 (k + 3)

@[simp, grind =] theorem distLt_iff {x y : M.carrier (.base ⇒ .base)} {r : M.natCarrier} :
    X.DistLt x y r ↔
      ∃ k : M.natCarrier, (X.dNum x y k + 8) * qDen r < qNum r * ExpArith.exp2 (k + 3) := by rfl

/-- Strict rational metric lower bound $d_X(x, y) > r$ ($\Sigma^0_1$ in `M`). -/
def DistGt (x y : M.carrier (.base ⇒ .base)) (r : M.natCarrier) : Prop :=
  ∃ k : M.natCarrier, qNum r * ExpArith.exp2 (k + 3) + 8 * qDen r < X.dNum x y k * qDen r

@[simp, grind =] theorem distGt_iff {x y : M.carrier (.base ⇒ .base)} {r : M.natCarrier} :
    X.DistGt x y r ↔ ∃ k : M.natCarrier,
      qNum r * ExpArith.exp2 (k + 3) + 8 * qDen r < X.dNum x y k * qDen r := by rfl

/-- Weak rational metric inequality $d_X(x, y) \le r$ ($\Pi^0_1$ negation of `DistGt`). -/
def DistLe (x y : M.carrier (.base ⇒ .base)) (r : M.natCarrier) : Prop := ¬ X.DistGt x y r

@[simp, grind =] theorem distLe_iff {x y : M.carrier (.base ⇒ .base)} {r : M.natCarrier} :
    X.DistLe x y r ↔ ¬ X.DistGt x y r := by rfl

/-- Dyadic strict metric inequality $d_X(x, y) < 2^{-m}$. -/
def DistLtPow2 (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) : Prop :=
  ∃ k : M.natCarrier, (X.dNum x y k + 8) * ExpArith.exp2 m < ExpArith.exp2 (k + 3)

@[simp, grind =] theorem distLtPow2_iff {x y : M.carrier (.base ⇒ .base)} {m : M.natCarrier} :
    X.DistLtPow2 x y m ↔
      ∃ k : M.natCarrier, (X.dNum x y k + 8) * ExpArith.exp2 m < ExpArith.exp2 (k + 3) := by rfl

/-- Dyadic strict metric lower bound $d_X(x, y) > 2^{-m}$. -/
def DistGtPow2 (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) : Prop :=
  ∃ k : M.natCarrier, ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 m < X.dNum x y k * ExpArith.exp2 m

@[simp, grind =] theorem distGtPow2_iff {x y : M.carrier (.base ⇒ .base)} {m : M.natCarrier} :
    X.DistGtPow2 x y m ↔ ∃ k : M.natCarrier,
      ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 m < X.dNum x y k * ExpArith.exp2 m := by rfl

/-- Dyadic weak metric inequality $d_X(x, y) \le 2^{-m}$. -/
def DistLePow2 (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) : Prop := ¬ X.DistGtPow2 x y m

@[simp, grind =] theorem distLePow2_iff {x y : M.carrier (.base ⇒ .base)} {m : M.natCarrier} :
    X.DistLePow2 x y m ↔ ¬ X.DistGtPow2 x y m := by rfl

/-- Point equality $d_X(x, y) = 0$ on `X` (Simpson II.5.1). -/
def PointEq (x y : M.carrier (.base ⇒ .base)) : Prop := ∀ m : M.natCarrier, X.DistLtPow2 x y m

@[simp, grind =] theorem pointEq_iff {x y : M.carrier (.base ⇒ .base)} :
    X.PointEq x y ↔ ∀ m : M.natCarrier, X.DistLtPow2 x y m := by rfl

theorem distLtPow2_iff_distLt_qPow2Neg {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    X.DistLtPow2 x y m ↔ X.DistLt x y (qPow2Neg m) := by
  simp only [distLtPow2_iff, distLt_iff, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, one_mul]

theorem distGtPow2_iff_distGt_qPow2Neg {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    X.DistGtPow2 x y m ↔ X.DistGt x y (qPow2Neg m) := by
  simp only [distGtPow2_iff, distGt_iff, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, one_mul]

private theorem exp2_three_pos : (0 : M.natCarrier) < 8 := by
  have h := ExpArith.exp2_pos (3 : M.natCarrier)
  rwa [show (3 : M.natCarrier) = 0 + 3 by ring, exp2_add_three, ExpArith.exp2_zero, mul_one] at h

private theorem not_dNum_lt_and_gt {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) {N D k₁ k₂ : M.natCarrier}
    (hk₁ : (X.dNum x y k₁ + 8) * D < N * ExpArith.exp2 (k₁ + 3))
    (hk₂ : N * ExpArith.exp2 (k₂ + 3) + 8 * D < X.dNum x y k₂ * D) : False := by
  set m := max k₁ k₂
  have hc1 := (X.dNum_cauchy hx hy (le_max_left k₁ k₂ : k₁ ≤ m)).2
  have hc2 := (X.dNum_cauchy hx hy (le_max_right k₁ k₂ : k₂ ≤ m)).1
  have hlt1 : X.dNum x y m * D < N * ExpArith.exp2 (m + 3) := by
    refine lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k₁ + 3)) ?_
    calc X.dNum x y m * D * ExpArith.exp2 (k₁ + 3)
        = (X.dNum x y m * ExpArith.exp2 (k₁ + 3)) * D := by ring
      _ ≤ ((X.dNum x y k₁ + 8) * ExpArith.exp2 (m + 3)) * D :=
          mul_le_mul_of_nonneg_right hc1 zero_le
      _ = ((X.dNum x y k₁ + 8) * D) * ExpArith.exp2 (m + 3) := by ring
      _ < (N * ExpArith.exp2 (k₁ + 3)) * ExpArith.exp2 (m + 3) :=
          mul_lt_mul_of_pos_right hk₁ (ExpArith.exp2_pos _)
      _ = N * ExpArith.exp2 (m + 3) * ExpArith.exp2 (k₁ + 3) := by ring
  have h2' : N * ExpArith.exp2 (m + 3) * ExpArith.exp2 (k₂ + 3) + 8 * D * ExpArith.exp2 (m + 3) <
      X.dNum x y m * D * ExpArith.exp2 (k₂ + 3) + 8 * D * ExpArith.exp2 (m + 3) := calc
    N * ExpArith.exp2 (m + 3) * ExpArith.exp2 (k₂ + 3) + 8 * D * ExpArith.exp2 (m + 3)
      = (N * ExpArith.exp2 (k₂ + 3) + 8 * D) * ExpArith.exp2 (m + 3) := by ring
    _ < (X.dNum x y k₂ * D) * ExpArith.exp2 (m + 3) :=
        mul_lt_mul_of_pos_right hk₂ (ExpArith.exp2_pos _)
    _ = (X.dNum x y k₂ * ExpArith.exp2 (m + 3)) * D := by ring
    _ ≤ (X.dNum x y m * ExpArith.exp2 (k₂ + 3) + 8 * ExpArith.exp2 (m + 3)) * D :=
        mul_le_mul_of_nonneg_right hc2 zero_le
    _ = X.dNum x y m * D * ExpArith.exp2 (k₂ + 3) + 8 * D * ExpArith.exp2 (m + 3) := by ring
  have hlt2 : N * ExpArith.exp2 (m + 3) < X.dNum x y m * D := by
    by_contra hge
    exact not_le_of_gt h2' (add_le_add_left
      (mul_le_mul_of_nonneg_right (not_lt.mp hge) (zero_le : 0 ≤ ExpArith.exp2 (k₂ + 3))) _)
  exact lt_irrefl _ (lt_trans hlt1 hlt2)

theorem not_distLt_and_distGt {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (r : M.natCarrier) : ¬ (X.DistLt x y r ∧ X.DistGt x y r) :=
  fun ⟨⟨_, hk₁⟩, ⟨_, hk₂⟩⟩ ↦ X.not_dNum_lt_and_gt hx hy hk₁ hk₂

theorem not_distLtPow2_and_distGtPow2 {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (m : M.natCarrier) : ¬ (X.DistLtPow2 x y m ∧ X.DistGtPow2 x y m) :=
  fun ⟨⟨_, hk₁⟩, ⟨_, hk₂⟩⟩ ↦ X.not_dNum_lt_and_gt hx hy (N := 1)
    (by simpa only [one_mul] using hk₁) (by simpa only [one_mul] using hk₂)

theorem distLtPow2_self {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (m : M.natCarrier) :
    X.DistLtPow2 x x m := by
  refine ⟨m + 1, ?_⟩
  rw [X.dNum_self hx, zero_add, exp2_add_three (m + 1), ExpArith.exp2_succ_eq_two_mul]
  calc 8 * ExpArith.exp2 m < 8 * ExpArith.exp2 m + 8 * ExpArith.exp2 m :=
        lt_add_of_pos_right _ (mul_pos (exp2_three_pos (M := M)) (ExpArith.exp2_pos m))
    _ = 8 * (2 * ExpArith.exp2 m) := by ring

theorem pointEq_refl {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) : X.PointEq x x :=
  fun m ↦ X.distLtPow2_self hx m

theorem distLt_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {r : M.natCarrier} (h : X.DistLt x y r) : X.DistLt y x r :=
  let ⟨k, _⟩ := h; ⟨k, by rwa [X.dNum_symm hy hx k]⟩

theorem distGt_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {r : M.natCarrier} (h : X.DistGt x y r) : X.DistGt y x r :=
  let ⟨k, _⟩ := h; ⟨k, by rwa [X.dNum_symm hy hx k]⟩

theorem distLe_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {r : M.natCarrier} (h : X.DistLe x y r) : X.DistLe y x r := fun hg ↦ h (X.distGt_symm hy hx hg)

theorem distLtPow2_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {m : M.natCarrier} (h : X.DistLtPow2 x y m) : X.DistLtPow2 y x m :=
  let ⟨k, _⟩ := h; ⟨k, by rwa [X.dNum_symm hy hx k]⟩

theorem distGtPow2_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {m : M.natCarrier} (h : X.DistGtPow2 x y m) : X.DistGtPow2 y x m :=
  let ⟨k, _⟩ := h; ⟨k, by rwa [X.dNum_symm hy hx k]⟩

theorem distLePow2_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {m : M.natCarrier} (h : X.DistLePow2 x y m) : X.DistLePow2 y x m :=
  fun hg ↦ h (X.distGtPow2_symm hy hx hg)

theorem pointEq_symm {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    (h : X.PointEq x y) : X.PointEq y x := fun m ↦ X.distLtPow2_symm hx hy (h m)

theorem distLe_of_distLt {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {r : M.natCarrier} (h : X.DistLt x y r) : X.DistLe x y r :=
  fun hg ↦ X.not_distLt_and_distGt hx hy r ⟨h, hg⟩

theorem distLePow2_of_distLtPow2 {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) {m : M.natCarrier} (h : X.DistLtPow2 x y m) : X.DistLePow2 x y m :=
  fun hg ↦ X.not_distLtPow2_and_distGtPow2 hx hy m ⟨h, hg⟩

theorem distLtPow2_mono {x y : M.carrier (.base ⇒ .base)} {m n : M.natCarrier} (hmn : m ≤ n)
    (h : X.DistLtPow2 x y n) : X.DistLtPow2 x y m :=
  let ⟨k, hk⟩ := h
  ⟨k, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ExpArith.exp2_mono hmn) zero_le) hk⟩

theorem distLt_or_distGt_of_qLt (x y : M.carrier (.base ⇒ .base)) {r₁ r₂ : M.natCarrier}
    (hr : qLt r₁ r₂) : X.DistLt x y r₂ ∨ X.DistGt x y r₁ := by
  set k := 2 * qDen r₁ * qDen r₂
  by_cases hlt : (X.dNum x y k + 8) * qDen r₂ < qNum r₂ * ExpArith.exp2 (k + 3)
  · exact Or.inl ⟨k, hlt⟩
  · right; refine ⟨k, ?_⟩
    have hge := not_lt.mp hlt; have hgap := ExpArith.add_one_le_iff.mpr hr
    have h16 : 16 * qDen r₁ * qDen r₂ < ExpArith.exp2 (k + 3) := by
      rw [exp2_add_three]
      calc 16 * qDen r₁ * qDen r₂ = 8 * k := by dsimp only [k]; ring
        _ < 8 * ExpArith.exp2 k := mul_lt_mul_of_pos_left (ExpArith.lt_exp2 k) exp2_three_pos
    have hmul : (qNum r₁ * ExpArith.exp2 (k + 3) + 8 * qDen r₁) * qDen r₂ +
        8 * qDen r₁ * qDen r₂ < (X.dNum x y k * qDen r₁) * qDen r₂ + 8 * qDen r₁ * qDen r₂ := calc
      (qNum r₁ * ExpArith.exp2 (k + 3) + 8 * qDen r₁) * qDen r₂ + 8 * qDen r₁ * qDen r₂
        = qNum r₁ * qDen r₂ * ExpArith.exp2 (k + 3) + 16 * qDen r₁ * qDen r₂ := by ring
      _ < qNum r₁ * qDen r₂ * ExpArith.exp2 (k + 3) + ExpArith.exp2 (k + 3) :=
          add_lt_add_right h16 _
      _ = (qNum r₁ * qDen r₂ + 1) * ExpArith.exp2 (k + 3) := by ring
      _ ≤ (qNum r₂ * qDen r₁) * ExpArith.exp2 (k + 3) := mul_le_mul_of_nonneg_right hgap zero_le
      _ = (qNum r₂ * ExpArith.exp2 (k + 3)) * qDen r₁ := by ring
      _ ≤ ((X.dNum x y k + 8) * qDen r₂) * qDen r₁ := mul_le_mul_of_nonneg_right hge zero_le
      _ = (X.dNum x y k * qDen r₁) * qDen r₂ + 8 * qDen r₁ * qDen r₂ := by ring
    by_contra hle'
    exact not_le_of_gt hmul (add_le_add_left
      (mul_le_mul_of_nonneg_right (not_lt.mp hle') (zero_le : 0 ≤ qDen r₂)) _)

theorem distLtPow2_or_distGtPow2 (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    X.DistLtPow2 x y m ∨ X.DistGtPow2 x y (m + 1) := by
  set k := m + 3
  by_cases hlt : (X.dNum x y k + 8) * ExpArith.exp2 m < ExpArith.exp2 (k + 3)
  · exact Or.inl ⟨k, hlt⟩
  · right; refine ⟨k, ?_⟩
    have hk3 : ExpArith.exp2 (k + 3) = 64 * ExpArith.exp2 m := by
      dsimp only [k]; rw [exp2_add_three (m + 3), exp2_add_three m]; ring
    have hm1 : ExpArith.exp2 (m + 1) = 2 * ExpArith.exp2 m := ExpArith.exp2_succ_eq_two_mul m
    have h32 : 0 < 32 * ExpArith.exp2 m := by
      have heq : 32 * ExpArith.exp2 m = ExpArith.exp2 (((m + 3) + 1) + 1) := by
        rw [ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_succ_eq_two_mul, exp2_add_three]; ring
      rw [heq]; exact ExpArith.exp2_pos _
    have hmul : (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 (m + 1)) + 16 * ExpArith.exp2 m <
        X.dNum x y k * ExpArith.exp2 (m + 1) + 16 * ExpArith.exp2 m := calc
      (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 (m + 1)) + 16 * ExpArith.exp2 m
        = 96 * ExpArith.exp2 m := by rw [hk3, hm1]; ring
      _ < 96 * ExpArith.exp2 m + 32 * ExpArith.exp2 m := lt_add_of_pos_right _ h32
      _ = 2 * ExpArith.exp2 (k + 3) := by rw [hk3]; ring
      _ ≤ 2 * ((X.dNum x y k + 8) * ExpArith.exp2 m) :=
          mul_le_mul_of_nonneg_left (not_lt.mp hlt) zero_le
      _ = X.dNum x y k * ExpArith.exp2 (m + 1) + 16 * ExpArith.exp2 m := by rw [hm1]; ring
    by_contra hle'; exact not_le_of_gt hmul (add_le_add_left (not_lt.mp hle') _)

theorem distLtPow2_of_distLePow2_succ {x y : M.carrier (.base ⇒ .base)} {m : M.natCarrier}
    (h : X.DistLePow2 x y (m + 1)) : X.DistLtPow2 x y m :=
  (X.distLtPow2_or_distGtPow2 x y m).resolve_right h

private theorem dNum_amp {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {k D N : M.natCarrier} (hk : (X.dNum x y k + 8) * D < N * ExpArith.exp2 (k + 3))
    (S : M.natCarrier) {L : M.natCarrier} (hkL : k ≤ L)
    (hL : (8 * D + S) * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3)) :
    (X.dNum x y L + 8) * D + S < N * ExpArith.exp2 (L + 3) := by
  have hc := (X.dNum_cauchy hx hy hkL).2; have hgap := ExpArith.add_one_le_iff.mpr hk
  refine lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k + 3)) ?_
  calc ((X.dNum x y L + 8) * D + S) * ExpArith.exp2 (k + 3)
      = (X.dNum x y L * ExpArith.exp2 (k + 3)) * D + (8 * D + S) * ExpArith.exp2 (k + 3) := by ring
    _ < ((X.dNum x y k + 8) * ExpArith.exp2 (L + 3)) * D + ExpArith.exp2 (L + 3) :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hc zero_le) hL
    _ = ((X.dNum x y k + 8) * D + 1) * ExpArith.exp2 (L + 3) := by ring
    _ ≤ (N * ExpArith.exp2 (k + 3)) * ExpArith.exp2 (L + 3) :=
        mul_le_mul_of_nonneg_right hgap zero_le
    _ = (N * ExpArith.exp2 (L + 3)) * ExpArith.exp2 (k + 3) := by ring

theorem distLtPow2_triangle {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) {m : M.natCarrier}
    (h₁ : X.DistLtPow2 x y (m + 1)) (h₂ : X.DistLtPow2 y z (m + 1)) : X.DistLtPow2 x z m := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  set D := ExpArith.exp2 (m + 1); set S := 2 * D
  set L := max k₁ k₂ + (8 * D + S) * ExpArith.exp2 (max k₁ k₂ + 3)
  have hbound (k : M.natCarrier) (hk : k ≤ max k₁ k₂) :
      (8 * D + S) * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := calc
    (8 * D + S) * ExpArith.exp2 (k + 3) ≤ (8 * D + S) * ExpArith.exp2 (max k₁ k₂ + 3) :=
      mul_le_mul_of_nonneg_left (ExpArith.exp2_mono (add_le_add_left hk 3)) zero_le
    _ ≤ L := le_add_self
    _ ≤ L + 3 := le_self_add
    _ < ExpArith.exp2 (L + 3) := ExpArith.lt_exp2 _
  have ha₁ := X.dNum_amp hx hy (N := 1) (by simpa only [D, one_mul] using hk₁) S
    (le_trans (le_max_left k₁ k₂) (le_self_add : max k₁ k₂ ≤ L)) (hbound k₁ (le_max_left k₁ k₂))
  have ha₂ := X.dNum_amp hy hz (N := 1) (by simpa only [D, one_mul] using hk₂) S
    (le_trans (le_max_right k₁ k₂) (le_self_add : max k₁ k₂ ≤ L)) (hbound k₂ (le_max_right k₁ k₂))
  refine ⟨L, lt_of_mul_lt_pos_left (c := (2 : M.natCarrier)) ?_⟩
  have htri8 : X.dNum x z L + 8 ≤ X.dNum x y L + X.dNum y z L + 9 := by
    rw [show X.dNum x y L + X.dNum y z L + 9 = (X.dNum x y L + X.dNum y z L + 1) + 8 by ring]
    exact add_le_add_left (X.dNum_triangle hx hy hz L) 8
  have hD : D = 2 * ExpArith.exp2 m := ExpArith.exp2_succ_eq_two_mul m
  calc 2 * ((X.dNum x z L + 8) * ExpArith.exp2 m) = (X.dNum x z L + 8) * D := by rw [hD]; ring
    _ ≤ (X.dNum x y L + X.dNum y z L + 9) * D := mul_le_mul_of_nonneg_right htri8 zero_le
    _ ≤ (X.dNum x y L + X.dNum y z L + 9) * D + 11 * D := le_self_add
    _ = ((X.dNum x y L + 8) * D + S) + ((X.dNum y z L + 8) * D + S) := by dsimp only [S]; ring
    _ < 1 * ExpArith.exp2 (L + 3) + 1 * ExpArith.exp2 (L + 3) := add_lt_add ha₁ ha₂
    _ = 2 * ExpArith.exp2 (L + 3) := by ring

theorem distLt_triangle {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y) (hz : X.IsPoint z)
    {r₁ r₂ : M.natCarrier} (h₁ : X.DistLt x y r₁) (h₂ : X.DistLt y z r₂) :
    X.DistLt x z (qAdd r₁ r₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂; set D := qDen r₁ * qDen r₂
  set L := max k₁ k₂ + (9 * D) * ExpArith.exp2 (max k₁ k₂ + 3)
  have hbound (k : M.natCarrier) (hk : k ≤ max k₁ k₂) :
      (8 * D + D) * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := calc
    (8 * D + D) * ExpArith.exp2 (k + 3) = (9 * D) * ExpArith.exp2 (k + 3) := by ring
    _ ≤ (9 * D) * ExpArith.exp2 (max k₁ k₂ + 3) :=
        mul_le_mul_of_nonneg_left (ExpArith.exp2_mono (add_le_add_left hk 3)) zero_le
    _ ≤ L := le_add_self
    _ ≤ L + 3 := le_self_add
    _ < ExpArith.exp2 (L + 3) := ExpArith.lt_exp2 _
  have hk₁' : (X.dNum x y k₁ + 8) * D < (qNum r₁ * qDen r₂) * ExpArith.exp2 (k₁ + 3) := calc
    (X.dNum x y k₁ + 8) * D = ((X.dNum x y k₁ + 8) * qDen r₁) * qDen r₂ := by dsimp [D]; ring
    _ < (qNum r₁ * ExpArith.exp2 (k₁ + 3)) * qDen r₂ := mul_lt_mul_of_pos_right hk₁ (qDen_pos r₂)
    _ = (qNum r₁ * qDen r₂) * ExpArith.exp2 (k₁ + 3) := by ring
  have hk₂' : (X.dNum y z k₂ + 8) * D < (qNum r₂ * qDen r₁) * ExpArith.exp2 (k₂ + 3) := calc
    (X.dNum y z k₂ + 8) * D = ((X.dNum y z k₂ + 8) * qDen r₂) * qDen r₁ := by dsimp [D]; ring
    _ < (qNum r₂ * ExpArith.exp2 (k₂ + 3)) * qDen r₁ := mul_lt_mul_of_pos_right hk₂ (qDen_pos r₁)
    _ = (qNum r₂ * qDen r₁) * ExpArith.exp2 (k₂ + 3) := by ring
  have ha₁ := X.dNum_amp hx hy hk₁' D (le_trans (le_max_left k₁ k₂) (le_self_add : max k₁ k₂ ≤ L))
    (hbound k₁ (le_max_left k₁ k₂))
  have ha₂ := X.dNum_amp hy hz hk₂' D (le_trans (le_max_right k₁ k₂) (le_self_add : max k₁ k₂ ≤ L))
    (hbound k₂ (le_max_right k₁ k₂))
  refine ⟨L, ?_⟩; rw [qNum_qAdd hI0, qDen_qAdd hI0]
  have htri8 : X.dNum x z L + 8 ≤ X.dNum x y L + X.dNum y z L + 9 := by
    rw [show X.dNum x y L + X.dNum y z L + 9 = (X.dNum x y L + X.dNum y z L + 1) + 8 by ring]
    exact add_le_add_left (X.dNum_triangle hx hy hz L) 8
  calc (X.dNum x z L + 8) * (qDen r₁ * qDen r₂)
      ≤ (X.dNum x y L + X.dNum y z L + 9) * D := mul_le_mul_of_nonneg_right htri8 zero_le
    _ ≤ (X.dNum x y L + X.dNum y z L + 9) * D + 9 * D := le_self_add
    _ = ((X.dNum x y L + 8) * D + D) + ((X.dNum y z L + 8) * D + D) := by ring
    _ < (qNum r₁ * qDen r₂) * ExpArith.exp2 (L + 3) +
          (qNum r₂ * qDen r₁) * ExpArith.exp2 (L + 3) := add_lt_add ha₁ ha₂
    _ = (qNum r₁ * qDen r₂ + qNum r₂ * qDen r₁) * ExpArith.exp2 (L + 3) := by ring

private theorem dNum_slack_step {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) {k N D : M.natCarrier}
    (hk : (X.dNum x y k + 8) * D < N * ExpArith.exp2 (k + 3))
    (hyz : X.DistLtPow2 y z (k + 4 + D)) :
    ∃ L : M.natCarrier, (X.dNum x z L + 8) * D < N * ExpArith.exp2 (L + 3) := by
  obtain ⟨k₂, hk₂⟩ := hyz; set L := max k k₂ + 18 * D * ExpArith.exp2 (max k k₂ + 3)
  have hc₁ := (X.dNum_cauchy hx hy (le_trans (le_max_left k k₂) (le_self_add : max k k₂ ≤ L))).2
  have hc₂ := (X.dNum_cauchy hy hz (le_trans (le_max_right k k₂) (le_self_add : max k k₂ ≤ L))).2
  have hgap := ExpArith.add_one_le_iff.mpr hk
  have h18 : 18 * D * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := calc
    18 * D * ExpArith.exp2 (k + 3) ≤ 18 * D * ExpArith.exp2 (max k k₂ + 3) :=
      mul_le_mul_of_nonneg_left (ExpArith.exp2_mono (add_le_add_left (le_max_left k k₂) 3)) zero_le
    _ ≤ L := le_add_self
    _ ≤ L + 3 := le_self_add
    _ < ExpArith.exp2 (L + 3) := ExpArith.lt_exp2 _
  have hyz_bound : 2 * X.dNum y z L * D * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := by
    have hm_ge : 2 * D * ExpArith.exp2 (k + 3) ≤ ExpArith.exp2 (k + 4 + D) := by
      have heq : ExpArith.exp2 (k + 4 + D) = 2 * ExpArith.exp2 D * ExpArith.exp2 (k + 3) := by
        rw [show k + 4 + D = (D + 1) + (k + 3) by ring, ExpArith.exp2_add (D + 1) (k + 3),
          ExpArith.exp2_succ_eq_two_mul]
      rw [heq]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_lt (ExpArith.lt_exp2 D)) zero_le) zero_le
    refine lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k₂ + 3)) ?_
    calc (2 * X.dNum y z L * D * ExpArith.exp2 (k + 3)) * ExpArith.exp2 (k₂ + 3)
        = (X.dNum y z L * ExpArith.exp2 (k₂ + 3)) * (2 * D * ExpArith.exp2 (k + 3)) := by ring
      _ ≤ ((X.dNum y z k₂ + 8) * ExpArith.exp2 (L + 3)) * ExpArith.exp2 (k + 4 + D) :=
          mul_le_mul hc₂ hm_ge zero_le zero_le
      _ = ((X.dNum y z k₂ + 8) * ExpArith.exp2 (k + 4 + D)) * ExpArith.exp2 (L + 3) := by ring
      _ < ExpArith.exp2 (k₂ + 3) * ExpArith.exp2 (L + 3) :=
          mul_lt_mul_of_pos_right hk₂ (ExpArith.exp2_pos _)
      _ = ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3) := by ring
  refine ⟨L, lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k + 3))
    (lt_of_mul_lt_pos_left (c := 2) ?_)⟩
  have htri8 : X.dNum x z L + 8 ≤ X.dNum x y L + X.dNum y z L + 9 := by
    rw [show X.dNum x y L + X.dNum y z L + 9 = (X.dNum x y L + X.dNum y z L + 1) + 8 by ring]
    exact add_le_add_left (X.dNum_triangle hx hy hz L) 8
  calc 2 * ((X.dNum x z L + 8) * D * ExpArith.exp2 (k + 3))
      ≤ 2 * ((X.dNum x y L + X.dNum y z L + 9) * D * ExpArith.exp2 (k + 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htri8 zero_le) zero_le) zero_le
    _ = 2 * ((X.dNum x y L * ExpArith.exp2 (k + 3)) * D) + 18 * D * ExpArith.exp2 (k + 3) +
          2 * X.dNum y z L * D * ExpArith.exp2 (k + 3) := by ring
    _ < 2 * (((X.dNum x y k + 8) * ExpArith.exp2 (L + 3)) * D) +
          ExpArith.exp2 (L + 3) + ExpArith.exp2 (L + 3) :=
        add_lt_add (add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₁ zero_le) zero_le) h18)
          hyz_bound
    _ = 2 * (((X.dNum x y k + 8) * D + 1) * ExpArith.exp2 (L + 3)) := by ring
    _ ≤ 2 * ((N * ExpArith.exp2 (k + 3)) * ExpArith.exp2 (L + 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgap zero_le) zero_le
    _ = 2 * (N * ExpArith.exp2 (L + 3) * ExpArith.exp2 (k + 3)) := by ring

theorem exists_distLt_slack {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) {r : M.natCarrier} (h : X.DistLt x y r) :
    ∃ m : M.natCarrier, ∀ z : M.carrier (.base ⇒ .base), X.IsPoint z →
      X.DistLtPow2 y z m → X.DistLt x z r :=
  let ⟨k, hk⟩ := h; ⟨k + 4 + qDen r, fun _ hz hyz ↦ X.dNum_slack_step hx hy hz hk hyz⟩

theorem exists_distLtPow2_slack {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) {n : M.natCarrier} (h : X.DistLtPow2 x y n) :
    ∃ m : M.natCarrier, ∀ z : M.carrier (.base ⇒ .base), X.IsPoint z →
      X.DistLtPow2 y z m → X.DistLtPow2 x z n := by
  obtain ⟨k, hk⟩ := h; refine ⟨k + 4 + ExpArith.exp2 n, fun z hz hyz ↦ ?_⟩
  obtain ⟨L, hL⟩ := X.dNum_slack_step hx hy hz (N := 1) (by simpa only [one_mul] using hk) hyz
  exact ⟨L, by simpa only [one_mul] using hL⟩

theorem pointEq_trans {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    (hz : X.IsPoint z) (h₁ : X.PointEq x y) (h₂ : X.PointEq y z) : X.PointEq x z :=
  fun m ↦ X.distLtPow2_triangle hx hy hz (h₁ (m + 1)) (h₂ (m + 1))

theorem distLt_congr_right {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hyz : X.PointEq y z) {r : M.natCarrier}
    (h : X.DistLt x y r) : X.DistLt x z r :=
  let ⟨m, hm⟩ := X.exists_distLt_slack hx hy h; hm z hz (hyz m)

theorem distLt_congr_left {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hxy : X.PointEq x y) {r : M.natCarrier}
    (h : X.DistLt x z r) : X.DistLt y z r :=
  X.distLt_symm hz hy (X.distLt_congr_right hz hx hy hxy (X.distLt_symm hx hz h))

theorem distLtPow2_congr_right {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hyz : X.PointEq y z) {m : M.natCarrier}
    (h : X.DistLtPow2 x y m) : X.DistLtPow2 x z m :=
  let ⟨m', hm'⟩ := X.exists_distLtPow2_slack hx hy h; hm' z hz (hyz m')

theorem distLtPow2_congr_left {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hxy : X.PointEq x y) {m : M.natCarrier}
    (h : X.DistLtPow2 x z m) : X.DistLtPow2 y z m :=
  X.distLtPow2_symm hz hy (X.distLtPow2_congr_right hz hx hy hxy (X.distLtPow2_symm hx hz h))

theorem distLePow2_ofBase_eval (hC : M.HasCombinators) (hA : M.HasArithOps)
    {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (j : M.natCarrier) :
    X.DistLePow2 x (X.ofBase hC hA (M.evalNat1 x j)) j := by
  rintro ⟨k, hk⟩; set m := k + j + 4
  have hc := (X.dNum_cauchy hx (X.isPoint_ofBase hC hA (M.evalNat1 x j))
    (le_trans (le_self_add : k ≤ k + j) (le_self_add : k + j ≤ m))).1
  have hof : M.evalNat1 (X.ofBase hC hA (M.evalNat1 x j)) (m + 3) = M.evalNat1 x j :=
    X.evalNat1_ofBase_of_inBase hC hA (hx.1 j) (m + 3)
  have hbase : X.dNum x (X.ofBase hC hA (M.evalNat1 x j)) m * ExpArith.exp2 j ≤
      ExpArith.exp2 (m + 3) + ExpArith.exp2 j := by
    rw [dNum_def, hof, X.u_symm (hx.1 (m + 3)) (hx.1 j)]
    exact hx.2 j (m + 3) (le_trans (le_add_self : j ≤ k + j)
      (le_trans (le_self_add : k + j ≤ m) le_self_add)) (m + 3)
  have hgap := ExpArith.add_one_le_iff.mpr hk
  have hgt : ExpArith.exp2 j * ExpArith.exp2 (k + 3) < ExpArith.exp2 (m + 3) := by
    rw [← ExpArith.exp2_add j (k + 3)]; exact ExpArith.exp2_strictMono (by
      dsimp only [m]; rw [show k + j + 4 + 3 = (j + (k + 3) + 3) + 1 by ring]
      exact lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _))
  have hbad : (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 j) * ExpArith.exp2 (m + 3) +
      ExpArith.exp2 (m + 3) ≤
      (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 j) * ExpArith.exp2 (m + 3) +
      ExpArith.exp2 j * ExpArith.exp2 (k + 3) := calc
    (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 j) * ExpArith.exp2 (m + 3) + ExpArith.exp2 (m + 3)
      = (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 j + 1) * ExpArith.exp2 (m + 3) := by ring
    _ ≤ (X.dNum x (X.ofBase hC hA (M.evalNat1 x j)) k * ExpArith.exp2 j) *
          ExpArith.exp2 (m + 3) := mul_le_mul_of_nonneg_right hgap zero_le
    _ = (X.dNum x (X.ofBase hC hA (M.evalNat1 x j)) k * ExpArith.exp2 (m + 3)) *
          ExpArith.exp2 j := by ring
    _ ≤ (X.dNum x (X.ofBase hC hA (M.evalNat1 x j)) m * ExpArith.exp2 (k + 3) +
          8 * ExpArith.exp2 (m + 3)) * ExpArith.exp2 j := mul_le_mul_of_nonneg_right hc zero_le
    _ = (X.dNum x (X.ofBase hC hA (M.evalNat1 x j)) m * ExpArith.exp2 j) *
          ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 j * ExpArith.exp2 (m + 3) := by ring
    _ ≤ (ExpArith.exp2 (m + 3) + ExpArith.exp2 j) * ExpArith.exp2 (k + 3) +
          8 * ExpArith.exp2 j * ExpArith.exp2 (m + 3) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hbase zero_le) _
    _ = (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 j) * ExpArith.exp2 (m + 3) +
          ExpArith.exp2 j * ExpArith.exp2 (k + 3) := by ring
  exact not_lt_of_ge hbad (add_lt_add_right hgt _)

theorem distLtPow2_ofBase_eval_succ (hC : M.HasCombinators) (hA : M.HasArithOps)
    {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (j : M.natCarrier) :
    X.DistLtPow2 x (X.ofBase hC hA (M.evalNat1 x (j + 1))) j :=
  X.distLtPow2_of_distLePow2_succ (X.distLePow2_ofBase_eval hC hA hx (j + 1))

theorem baseDistLePow2_of_distLePow2_ofBase (hC : M.HasCombinators) (hA : M.HasArithOps)
    {a b : M.natCarrier} (ha : X.InBase a) (hb : X.InBase b) {j : M.natCarrier}
    (hle : X.DistLePow2 (X.ofBase hC hA a) (X.ofBase hC hA b) j) :
    X.BaseDistLePow2 a b j := fun l ↦ by
  set L := 9 * ExpArith.exp2 j * ExpArith.exp2 l
  have hno : X.dNum (X.ofBase hC hA a) (X.ofBase hC hA b) L * ExpArith.exp2 j ≤
      ExpArith.exp2 (L + 3) + 8 * ExpArith.exp2 j := not_lt.mp fun hgt ↦ hle ⟨L, hgt⟩
  have hd : X.dNum (X.ofBase hC hA a) (X.ofBase hC hA b) L = X.u a b (L + 3) := by
    rw [dNum_def, X.evalNat1_ofBase_of_inBase hC hA ha, X.evalNat1_ofBase_of_inBase hC hA hb]
  rw [hd] at hno; have hc := X.u_cauchy ha hb l (L + 3)
  have h9 : 9 * ExpArith.exp2 j * ExpArith.exp2 l < ExpArith.exp2 (L + 3) :=
    lt_of_le_of_lt (le_self_add : L ≤ L + 3) (ExpArith.lt_exp2 (L + 3))
  refine ExpArith.lt_add_one_iff.mp (lt_of_mul_lt_pos_right (c := ExpArith.exp2 (L + 3)) ?_)
  calc X.u a b l * ExpArith.exp2 j * ExpArith.exp2 (L + 3)
      = (X.u a b l * ExpArith.exp2 (L + 3)) * ExpArith.exp2 j := by ring
    _ ≤ (X.u a b (L + 3) * ExpArith.exp2 l + ExpArith.exp2 (L + 3) + ExpArith.exp2 l) *
          ExpArith.exp2 j := mul_le_mul_of_nonneg_right hc zero_le
    _ = (X.u a b (L + 3) * ExpArith.exp2 j) * ExpArith.exp2 l +
          ExpArith.exp2 j * ExpArith.exp2 (L + 3) + ExpArith.exp2 j * ExpArith.exp2 l := by ring
    _ ≤ (ExpArith.exp2 (L + 3) + 8 * ExpArith.exp2 j) * ExpArith.exp2 l +
          ExpArith.exp2 j * ExpArith.exp2 (L + 3) + ExpArith.exp2 j * ExpArith.exp2 l :=
        add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right hno zero_le) _) _
    _ = (ExpArith.exp2 l + ExpArith.exp2 j) * ExpArith.exp2 (L + 3) +
          9 * ExpArith.exp2 j * ExpArith.exp2 l := by ring
    _ < (ExpArith.exp2 l + ExpArith.exp2 j) * ExpArith.exp2 (L + 3) + ExpArith.exp2 (L + 3) :=
        add_lt_add_right h9 _
    _ = (ExpArith.exp2 l + ExpArith.exp2 j + 1) * ExpArith.exp2 (L + 3) := by ring

/-- Internal operator evaluating `X.dNum x y k`. -/
noncomputable def opDNum (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base) :=
  let k3 : CombTerm M [.base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 3))
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.app (.val X.distApprox) (.app CombTerm.v2 k3)) (.app CombTerm.v1 k3)) k3).compile

theorem toNat_app_opDNum (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x y : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (X.opDNum hC hA) x) y) (M.ofNat k)) = X.dNum x y k := by
  simp only [opDNum, dNum_def, u_def, M.evalNat1_def, CombTerm.compile_lam3, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, app_opAdd,
    M.ofNat_toNat]

/-- Internal quantifier-free witness test for `X.DistLtPow2 x y m`. -/
noncomputable def opDistLtPow2Wit (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
  let dTerm : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.app (.app (.val (X.opDNum hC hA)) CombTerm.v3) CombTerm.v2) .here
  let lhs : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA))
      (.app (.app (.val (opAdd hA)) dTerm) (.val (M.ofNat 8))))
      (.app (.val (opExp2 hA)) CombTerm.v1))) (.val (M.ofNat 1))
  let rhs : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.val (opExp2 hA)) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 3)))
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opNot01 hC hA)) (.app (.app (.val (opLeInd hA)) lhs) rhs)).compile

theorem evalNat1_opDistLtPow2Wit_eq_zero_iff (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x y : M.carrier (.base ⇒ .base)) (m k : M.natCarrier) :
    M.evalNat1 (M.app (M.app (M.app (X.opDistLtPow2Wit hC hA) x) y) (M.ofNat m)) k = 0 ↔
      (X.dNum x y k + 8) * ExpArith.exp2 m < ExpArith.exp2 (k + 3) := by
  simp only [opDistLtPow2Wit, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_lam,
    CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2,
    CombTerm.eval_v3]
  have hd : M.app (M.app (M.app (X.opDNum hC hA) x) y) (M.ofNat k) = M.ofNat (X.dNum x y k) :=
    ofNat_toNat_eq _ _ (X.toNat_app_opDNum hC hA x y k)
  rw [hd, app_opAdd, app_opExp2, app_opMul, app_opAdd, app_opAdd, app_opExp2,
    ← M.ofNat_toNat (M.app (M.app (opLeInd hA) _) _), ← M.evalNat1_def,
    evalNat1_opNot01_eq_zero_iff, ne_eq]
  have hle := eval_opLeInd_le hA ((X.dNum x y k + 8) * ExpArith.exp2 m + 1) (ExpArith.exp2 (k + 3))
  exact ⟨fun hnz ↦ ExpArith.add_one_le_iff.mp ((eval_opLeInd_eq_one_iff hA _ _).mp
      (eq_one_of_le_one_of_ne_zero hle hnz)),
    fun hlt h0 ↦ one_ne_zero (((eval_opLeInd_eq_one_iff hA _ _).mpr
      (ExpArith.add_one_le_iff.mpr hlt)).symm.trans h0)⟩

/-- Internal quantifier-free witness test for `X.DistGtPow2 x y m`. -/
noncomputable def opDistGtPow2Wit (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
  let dTerm : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.app (.app (.val (X.opDNum hC hA)) CombTerm.v3) CombTerm.v2) .here
  let expM : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.val (opExp2 hA)) CombTerm.v1
  let lhs : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.app (.val (opAdd hA)) (.app (.app (.val (opAdd hA))
      (.app (.val (opExp2 hA)) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 3)))))
      (.app (.app (.val (opMul hA)) (.val (M.ofNat 8))) expM))) (.val (M.ofNat 1))
  let rhs : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base] .base :=
    .app (.app (.val (opMul hA)) dTerm) expM
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opNot01 hC hA)) (.app (.app (.val (opLeInd hA)) lhs) rhs)).compile

theorem evalNat1_opDistGtPow2Wit_eq_zero_iff (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x y : M.carrier (.base ⇒ .base)) (m k : M.natCarrier) :
    M.evalNat1 (M.app (M.app (M.app (X.opDistGtPow2Wit hC hA) x) y) (M.ofNat m)) k = 0 ↔
      ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 m < X.dNum x y k * ExpArith.exp2 m := by
  simp only [opDistGtPow2Wit, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_lam,
    CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2,
    CombTerm.eval_v3]
  have hd : M.app (M.app (M.app (X.opDNum hC hA) x) y) (M.ofNat k) = M.ofNat (X.dNum x y k) :=
    ofNat_toNat_eq _ _ (X.toNat_app_opDNum hC hA x y k)
  rw [hd, app_opAdd, app_opExp2, app_opExp2, app_opMul, app_opAdd, app_opAdd, app_opMul,
    ← M.ofNat_toNat (M.app (M.app (opLeInd hA) _) _), ← M.evalNat1_def,
    evalNat1_opNot01_eq_zero_iff, ne_eq]
  have hle := eval_opLeInd_le hA (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 m + 1)
    (X.dNum x y k * ExpArith.exp2 m)
  exact ⟨fun hnz ↦ ExpArith.add_one_le_iff.mp ((eval_opLeInd_eq_one_iff hA _ _).mp
      (eq_one_of_le_one_of_ne_zero hle hnz)),
    fun hlt h0 ↦ one_ne_zero (((eval_opLeInd_eq_one_iff hA _ _).mpr
      (ExpArith.add_one_le_iff.mpr hlt)).symm.trans h0)⟩

/-- Metric convergence $\lim_{n \to \infty} P(n) = x$ in `X`. -/
def TendstoMetric (P : M.carrier (.base ⇒ .base ⇒ .base)) (x : M.carrier (.base ⇒ .base)) : Prop :=
  ∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n : M.natCarrier, N ≤ n →
    X.DistLtPow2 (M.app P (M.ofNat n)) x k

@[simp, grind =] theorem tendstoMetric_iff {P : M.carrier (.base ⇒ .base ⇒ .base)}
    {x : M.carrier (.base ⇒ .base)} : X.TendstoMetric P x ↔
    ∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n : M.natCarrier, N ≤ n →
      X.DistLtPow2 (M.app P (M.ofNat n)) x k := by rfl

/-- Diagonal Cauchy-limit operator `limPointOp` sending $P$ to $k \mapsto P(k + 3)(k + 3)$. -/
noncomputable def limPointOp (_ : CodedCSMS M) (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  let k3 : CombTerm M [.base, .base ⇒ .base ⇒ .base] .base :=
    .app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 3))
  (CombTerm.lam hC <| CombTerm.lam hC <| .app (.app CombTerm.v1 k3) k3).compile

theorem evalNat1_app_limPointOp (hC : M.HasCombinators) (hA : M.HasArithOps)
    (P : M.carrier (.base ⇒ .base ⇒ .base)) (k : M.natCarrier) :
    M.evalNat1 (M.app (X.limPointOp hC hA) P) k =
      M.evalNat1 (M.app P (M.ofNat (k + 3))) (k + 3) := by
  simp only [limPointOp, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]

/-- Cauchy completeness of `X`. -/
theorem isPoint_and_tendsto_limPointOp (hC : M.HasCombinators) (hA : M.HasArithOps)
    {P : M.carrier (.base ⇒ .base ⇒ .base)}
    (hP : ∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n)))
    (hcauchy : ∀ m n : M.natCarrier, m ≤ n →
      X.DistLePow2 (M.app P (M.ofNat m)) (M.app P (M.ofNat n)) (m + 1)) :
    X.IsPoint (M.app (X.limPointOp hC hA) P) ∧
      X.TendstoMetric P (M.app (X.limPointOp hC hA) P) := by
  let z := M.app (X.limPointOp hC hA) P
  have hz_pt : X.IsPoint z := by
    refine ⟨fun k ↦ ?_, fun k m hkm ↦ ?_⟩
    · rw [X.evalNat1_app_limPointOp hC hA]; exact (hP (k + 3)).1 (k + 3)
    · rw [X.evalNat1_app_limPointOp hC hA P k, X.evalNat1_app_limPointOp hC hA P m]
      set a := M.evalNat1 (M.app P (M.ofNat (k + 3))) (((k + 1) + 1) + 1)
      set b := M.evalNat1 (M.app P (M.ofNat (m + 3))) (((m + 1) + 1) + 1)
      have ha_eq : a = M.evalNat1 (M.app P (M.ofNat (k + 3))) (k + 3) := by
        dsimp only [a]; rw [show ((k + 1) + 1) + 1 = k + 3 by ring]
      have hb_eq : b = M.evalNat1 (M.app P (M.ofNat (m + 3))) (m + 3) := by
        dsimp only [b]; rw [show ((m + 1) + 1) + 1 = m + 3 by ring]
      have ha : X.InBase a := ha_eq ▸ (hP (k + 3)).1 (k + 3)
      have hb : X.InBase b := hb_eq ▸ (hP (m + 3)).1 (m + 3)
      rw [← ha_eq, ← hb_eq]
      refine X.baseDistLePow2_of_distLePow2_ofBase hC hA ha hb
        (X.distLePow2_of_distLtPow2 (X.isPoint_ofBase hC hA a) (X.isPoint_ofBase hC hA b) ?_)
      have h1 : X.DistLtPow2 (X.ofBase hC hA a) (M.app P (M.ofNat (k + 3))) (k + 1) :=
        X.distLtPow2_mono le_self_add (X.distLtPow2_symm (hP _) (X.isPoint_ofBase hC hA a)
          (X.distLtPow2_ofBase_eval_succ hC hA (hP (k + 3)) ((k + 1) + 1)))
      have h2 : X.DistLtPow2 (M.app P (M.ofNat (k + 3))) (M.app P (M.ofNat (m + 3)))
          ((k + 1) + 1) :=
        X.distLtPow2_mono (by rw [show k + 3 = ((k + 1) + 1) + 1 by ring]; exact le_self_add)
          (X.distLtPow2_of_distLePow2_succ (hcauchy (k + 3) (m + 3) (add_le_add_left hkm 3)))
      have h3 : X.DistLtPow2 (M.app P (M.ofNat (m + 3))) (X.ofBase hC hA b) ((k + 1) + 1) :=
        X.distLtPow2_mono (add_le_add_left (add_le_add_left hkm 1) 1)
          (X.distLtPow2_ofBase_eval_succ hC hA (hP (m + 3)) ((m + 1) + 1))
      exact X.distLtPow2_triangle (X.isPoint_ofBase hC hA a) (hP _) (X.isPoint_ofBase hC hA b) h1
        (X.distLtPow2_triangle (hP _) (hP _) (X.isPoint_ofBase hC hA b) h2 h3)
  refine ⟨hz_pt, fun k ↦ ⟨k + 5, fun n hn ↦ ?_⟩⟩
  set c := M.evalNat1 z ((k + 1) + 1)
  have hc_eq : c = M.evalNat1 (M.app P (M.ofNat (k + 5))) ((((k + 1) + 1) + 2) + 1) := by
    dsimp only [c, z]; rw [X.evalNat1_app_limPointOp hC hA P ((k + 1) + 1)]
    rw [show ((k + 1) + 1) + 3 = k + 5 by ring]; congr 1; ring
  have h1 : X.DistLtPow2 (M.app P (M.ofNat n)) (M.app P (M.ofNat (k + 5))) ((k + 1) + 1) :=
    X.distLtPow2_symm (hP (k + 5)) (hP n)
      (X.distLtPow2_mono (by rw [show k + 5 = ((k + 1) + 1) + 3 by ring]; exact le_self_add)
        (X.distLtPow2_of_distLePow2_succ (hcauchy (k + 5) n hn)))
  have h2 : X.DistLtPow2 (M.app P (M.ofNat (k + 5))) (X.ofBase hC hA c) ((k + 1) + 1) := by
    rw [hc_eq]; exact X.distLtPow2_mono le_self_add
      (X.distLtPow2_ofBase_eval_succ hC hA (hP (k + 5)) (((k + 1) + 1) + 2))
  have h3 : X.DistLtPow2 (X.ofBase hC hA c) z (k + 1) :=
    X.distLtPow2_symm hz_pt (X.isPoint_ofBase hC hA c)
      (X.distLtPow2_ofBase_eval_succ hC hA hz_pt (k + 1))
  exact X.distLtPow2_triangle (hP n) (X.isPoint_ofBase hC hA c) hz_pt
    (X.distLtPow2_triangle (hP n) (hP (k + 5)) (X.isPoint_ofBase hC hA c) h1 h2) h3

/-- Explicit total-boundedness witness `(lenSeq, ptNet)` for `X` (Simpson III.2.3). -/
def IsCompactWitness (lenSeq : M.carrier (.base ⇒ .base))
    (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)) : Prop :=
  (∀ j i : M.natCarrier, i ≤ M.evalNat1 lenSeq j →
    X.IsPoint (M.app (M.app ptNet (M.ofNat i)) (M.ofNat j))) ∧
  ∀ z : M.carrier (.base ⇒ .base), X.IsPoint z → ∀ j : M.natCarrier,
    ∃ i ≤ M.evalNat1 lenSeq j, X.DistLtPow2 (M.app (M.app ptNet (M.ofNat i)) (M.ofNat j)) z j

@[simp, grind =] theorem isCompactWitness_iff {lenSeq : M.carrier (.base ⇒ .base)}
    {ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)} : X.IsCompactWitness lenSeq ptNet ↔
    (∀ j i : M.natCarrier, i ≤ M.evalNat1 lenSeq j →
      X.IsPoint (M.app (M.app ptNet (M.ofNat i)) (M.ofNat j))) ∧
    ∀ z : M.carrier (.base ⇒ .base), X.IsPoint z → ∀ j : M.natCarrier,
      ∃ i ≤ M.evalNat1 lenSeq j,
        X.DistLtPow2 (M.app (M.app ptNet (M.ofNat i)) (M.ofNat j)) z j := by rfl

/-- Total-boundedness compactness of a coded complete separable metric space `X` (Simpson III.2.3).
-/
def IsCompact : Prop :=
  ∃ (lenSeq : M.carrier (.base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)),
    X.IsCompactWitness lenSeq ptNet

@[simp, grind =] theorem isCompact_iff : X.IsCompact ↔
    ∃ (lenSeq : M.carrier (.base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)),
      X.IsCompactWitness lenSeq ptNet := by rfl

end CodedCSMS

end TypeStructure

