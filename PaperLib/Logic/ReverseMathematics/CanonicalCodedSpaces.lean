module

public import PaperLib.Logic.ReverseMathematics.CodedMetricSpace

import Mathlib.Tactic.Ring

/-!
# Canonical Coded Complete Separable Metric Spaces

Constructs three canonical coded complete separable metric spaces over arbitrary models of
$\mathsf{RCA}_0^\omega$ (`TypeStructure.IsRCA0Omega`) in the sense of Simpson (Sections II.5 and
III.2), using `CodedCSMS` from `PaperLib.Logic.ReverseMathematics.CodedMetricSpace`:

- **Cantor space $2^{\mathbb{N}}$ (`cantorCSMS`)**: bitmask-approximated ultrametric space,
  maps `toCantorPoint`/`fromCantorPoint`, metric/equality equivalences, `isCompact_cantorCSMS`,
  and constant binary points `cantorConstPoint`, `cantorZeroPoint`, `cantorOnePoint`;
- **Closed unit interval $[0, 1]$ (`unitIntervalCSMS`)**: dense base of nonnegative rationals
  `qNum q ≤ qDen q`, compactness (`isCompact_unitIntervalCSMS`), and halving `halfUnitInterval`;
- **Real line $\mathbb{R}$ (`realCSMS`)**: signed rational codes (`sNumPos`, `sNumNeg`, `sDen`,
  `sMake`, `sZero`, `sOne`, `sNegOne`) and the isometric inclusion `embedUnitIntervalToReal`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press
  (2009), Sections II.5 and III.2.
-/

public section

open scoped SimpleType

namespace TypeStructure

/-! ### 1. Arithmetic Helpers and Cantor Space $2^{\mathbb{N}}$ -/

section ArithAndCantor

private theorem lt_of_mul_lt_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : a * c < b * c) : a < b :=
  not_le.mp fun hge ↦ not_le_of_gt h (mul_le_mul_of_nonneg_right hge zero_le)

private theorem mul_divM_le {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (A : M₀) {D : M₀} (hD : 0 < D) : D * ExpArith.divM A D ≤ A :=
  le_trans le_self_add (le_of_eq (ExpArith.mul_divM_add_modM hI0 hD))

private noncomputable def opAbsSub {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opAdd hA)) (.app (.app (.val (opSub hC hA)) CombTerm.v1) .here))
      (.app (.app (.val (opSub hC hA)) .here) CombTerm.v1)).compile

private theorem toNat_app_opAbsSub {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opAbsSub hC hA) (M.ofNat a)) (M.ofNat b)) =
      ExpArith.subM a b + ExpArith.subM b a := by
  simp only [opAbsSub, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, app_opSub hC hA hQF, toNat_app_opAdd]

private theorem absSub_symm {M₀ : Type*} [ExpArith M₀] (a b : M₀) :
    ExpArith.subM a b + ExpArith.subM b a = ExpArith.subM b a + ExpArith.subM a b := add_comm _ _
private theorem absSub_self {M₀ : Type*} [ExpArith M₀] (a : M₀) :
    ExpArith.subM a a + ExpArith.subM a a = 0 := by rw [ExpArith.subM_self, add_zero]
private theorem absSub_eq_subM_of_le {M₀ : Type*} [ExpArith M₀] {a b : M₀} (h : b ≤ a) :
    ExpArith.subM a b + ExpArith.subM b a = ExpArith.subM a b := by
  rw [ExpArith.subM_eq_zero_of_le h, add_zero]
private theorem absSub_triangle {M₀ : Type*} [ExpArith M₀] (a b c : M₀) :
    ExpArith.subM a c + ExpArith.subM c a ≤
      (ExpArith.subM a b + ExpArith.subM b a) + (ExpArith.subM b c + ExpArith.subM c b) := by
  have le_sub (x y : M₀) : x ≤ ExpArith.subM x y + y := by
    rcases le_total y x with h | h
    · rw [ExpArith.subM_add_cancel h]
    · rw [ExpArith.subM_eq_zero_of_le h, zero_add]; exact h
  have sub_tri (x y z : M₀) : ExpArith.subM x z ≤ ExpArith.subM x y + ExpArith.subM y z := by
    rcases le_total z x with hzx | hxz
    · by_contra hlt; have h := add_lt_add_left (not_le.mp hlt) z
      rw [ExpArith.subM_add_cancel hzx] at h
      exact not_le_of_gt h (le_trans (le_sub x y) (by
        rw [add_assoc]; exact add_le_add_right (le_sub y z) _))
    · rw [ExpArith.subM_eq_zero_of_le hxz]; exact zero_le
  exact le_trans (add_le_add (sub_tri a b c) (sub_tri c b a)) (le_of_eq (by ring))
private theorem mul_subM {M₀ : Type*} [ExpArith M₀] (m a b : M₀) :
    m * ExpArith.subM a b = ExpArith.subM (m * a) (m * b) := by
  rcases le_total b a with hba | hab
  · exact ((ExpArith.subM_eq_iff (mul_le_mul_of_nonneg_left hba zero_le)).mpr
      (by rw [← mul_add, add_comm b _, ExpArith.subM_add_cancel hba])).symm
  · rw [ExpArith.subM_eq_zero_of_le hab, mul_zero,
      ExpArith.subM_eq_zero_of_le (mul_le_mul_of_nonneg_left hab zero_le)]
private theorem mul_absSub {M₀ : Type*} [ExpArith M₀] (m a b : M₀) :
    m * (ExpArith.subM a b + ExpArith.subM b a) =
      ExpArith.subM (m * a) (m * b) + ExpArith.subM (m * b) (m * a) := by
  rw [mul_add, mul_subM, mul_subM]
private theorem divM_mul_cancel_left {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {m A D : M₀} (hm : 0 < m) (hD : 0 < D) :
    ExpArith.divM (m * A) (m * D) = ExpArith.divM A D :=
  (ExpArith.divM_eq_and_modM_eq (a := m * A) (b := m * D) (q := ExpArith.divM A D)
    (r := m * ExpArith.modM A D)
    (by (conv_lhs => rw [← ExpArith.mul_divM_add_modM hI0 hD (a := A)]); ring)
    (mul_lt_mul_of_pos_left (ExpArith.modM_lt hI0 hD) hm)).1
private theorem divM_mono_left {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {A B D : M₀} (hD : 0 < D) (hAB : A ≤ B) :
    ExpArith.divM A D ≤ ExpArith.divM B D := by
  by_contra hlt
  have h1 := mul_le_mul_of_nonneg_left (ExpArith.add_one_le_iff.mpr (not_le.mp hlt))
    (zero_le : 0 ≤ D)
  have h3 : B < D * (ExpArith.divM B D + 1) := by
    conv_lhs => rw [← ExpArith.mul_divM_add_modM hI0 hD (a := B)]
    rw [mul_add, mul_one]; exact add_lt_add_right (ExpArith.modM_lt hI0 hD) _
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans (le_trans h1 (mul_divM_le hI0 A hD)) hAB) h3)
private theorem divM_dyadic_cauchy {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (N D k m : M₀) (hD : 0 < D) :
    ExpArith.divM (N * ExpArith.exp2 k) D * ExpArith.exp2 m ≤
      ExpArith.divM (N * ExpArith.exp2 m) D * ExpArith.exp2 k +
        ExpArith.exp2 m + ExpArith.exp2 k := by
  set qk := ExpArith.divM (N * ExpArith.exp2 k) D; set qm := ExpArith.divM (N * ExpArith.exp2 m) D
  by_contra hlt
  have hbad : (qm * ExpArith.exp2 k + ExpArith.exp2 m + ExpArith.exp2 k + 1) * D <
      (qm * ExpArith.exp2 k + ExpArith.exp2 k) * D := calc
    _ ≤ qk * ExpArith.exp2 m * D :=
        mul_le_mul_of_nonneg_right (ExpArith.add_one_le_iff.mpr (not_le.mp hlt)) zero_le
    _ ≤ N * ExpArith.exp2 k * ExpArith.exp2 m := by
        rw [mul_comm _ D, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_divM_le hI0 _ hD) zero_le
    _ = (D * qm + ExpArith.modM (N * ExpArith.exp2 m) D) * ExpArith.exp2 k := by
        rw [ExpArith.mul_divM_add_modM hI0 hD]; ring
    _ < (D * qm + D) * ExpArith.exp2 k :=
        mul_lt_mul_of_pos_right (add_lt_add_right (ExpArith.modM_lt hI0 hD) _) (ExpArith.exp2_pos k)
    _ = (qm * ExpArith.exp2 k + ExpArith.exp2 k) * D := by ring
  exact not_le_of_gt hbad (mul_le_mul_of_nonneg_right (by
    rw [show qm * ExpArith.exp2 k + ExpArith.exp2 m + ExpArith.exp2 k + 1 =
      (qm * ExpArith.exp2 k + ExpArith.exp2 k) + (ExpArith.exp2 m + 1) by ring]
    exact le_self_add) zero_le)
private theorem divM_dyadic_triangle {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {A B C D : M₀} (hD : 0 < D) (hABC : A ≤ B + C) :
    ExpArith.divM A D ≤ ExpArith.divM B D + ExpArith.divM C D + 1 := by
  by_contra hlt
  have h1 : D * (ExpArith.divM B D + ExpArith.divM C D + 2) ≤ D * ExpArith.divM A D :=
    mul_le_mul_of_nonneg_left (by
      rw [← one_add_one_eq_two, ← add_assoc]; exact ExpArith.add_one_le_iff.mpr (not_le.mp hlt))
      zero_le
  have h3 : B + C < D * (ExpArith.divM B D + ExpArith.divM C D + 2) := calc
    B + C = (D * ExpArith.divM B D + ExpArith.modM B D) +
        (D * ExpArith.divM C D + ExpArith.modM C D) := by
      rw [ExpArith.mul_divM_add_modM hI0 hD, ExpArith.mul_divM_add_modM hI0 hD]
    _ < (D * ExpArith.divM B D + D) + (D * ExpArith.divM C D + D) := add_lt_add
        (add_lt_add_right (ExpArith.modM_lt hI0 hD) _)
        (add_lt_add_right (ExpArith.modM_lt hI0 hD) _)
    _ = D * (ExpArith.divM B D + ExpArith.divM C D + 2) := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans (le_trans h1 (mul_divM_le hI0 A hD)) hABC) h3)
private theorem ne_zero_iff_eq_one_of_le_one {M₀ : Type*} [ExpArith M₀] {x : M₀} (hx : x ≤ 1) :
    x ≠ 0 ↔ x = 1 :=
  ⟨fun hnz ↦ eq_one_of_le_one_of_ne_zero hx hnz, fun h1 h0 ↦ one_ne_zero (h1.symm.trans h0)⟩
private theorem divM_zero_left {M₀ : Type*} [ExpArith M₀] {D : M₀} (hD : 0 < D) :
    ExpArith.divM 0 D = 0 :=
  (ExpArith.divM_eq_and_modM_eq (a := 0) (b := D) (q := 0) (r := 0) (by ring) hD).1
private theorem divM_divM_eq_divM_mul {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (A : M₀) {D m : M₀} (hD : 0 < D) (hm : 0 < m) :
    ExpArith.divM (ExpArith.divM A D) m = ExpArith.divM A (D * m) := by
  set q := ExpArith.divM A D; set r := ExpArith.modM A D
  set q' := ExpArith.divM q m; set r' := ExpArith.modM q m
  have hlt : D * r' + r < D * m := calc
    D * r' + r < D * r' + D := add_lt_add_right (ExpArith.modM_lt hI0 hD) _
    _ = D * (r' + 1) := by ring
    _ ≤ D * m := mul_le_mul_of_nonneg_left
        (ExpArith.add_one_le_iff.mpr (ExpArith.modM_lt hI0 hm)) zero_le
  refine (ExpArith.divM_eq_and_modM_eq (a := A) (b := D * m) (q := q') (r := D * r' + r) ?_
    hlt).1.symm
  calc A = D * q + r := (ExpArith.mul_divM_add_modM hI0 hD).symm
    _ = D * (m * q' + r') + r := by rw [ExpArith.mul_divM_add_modM hI0 hm]
    _ = D * m * q' + (D * r' + r) := by ring
private theorem absSub_add_cancel_right {M₀ : Type*} [ExpArith M₀] (a b c : M₀) :
    ExpArith.subM (a + c) (b + c) + ExpArith.subM (b + c) (a + c) =
      ExpArith.subM a b + ExpArith.subM b a := by
  have hsub (x y : M₀) : ExpArith.subM (x + c) (y + c) = ExpArith.subM x y := by
    rcases le_total y x with hyx | hxy
    · exact (ExpArith.subM_eq_iff (add_le_add_left hyx c)).mpr (by
        rw [show y + c + ExpArith.subM x y = (ExpArith.subM x y + y) + c by ring,
          ExpArith.subM_add_cancel hyx])
    · rw [ExpArith.subM_eq_zero_of_le hxy, ExpArith.subM_eq_zero_of_le (add_le_add_left hxy c)]
  rw [hsub a b, hsub b a]
private theorem exp2_two {M₀ : Type*} [ExpArith M₀] : (ExpArith.exp2 2 : M₀) = 4 := by
  rw [← one_add_one_eq_two, ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_one]; ring
private theorem exp2_four {M₀ : Type*} [ExpArith M₀] : (ExpArith.exp2 4 : M₀) = 16 := by
  rw [show (4 : M₀) = 2 + 2 by ring, ExpArith.exp2_add, exp2_two]; ring
private theorem mul_exp2_lt_exp2_add {M₀ : Type*} [ExpArith M₀] {a m c : M₀}
    (hc : a + 1 ≤ ExpArith.exp2 c) : a * ExpArith.exp2 m < ExpArith.exp2 (m + c) := by
  rw [ExpArith.exp2_add, mul_comm (ExpArith.exp2 m)]
  exact lt_of_lt_of_le
    (by rw [add_mul, one_mul]; exact lt_add_of_pos_right _ (ExpArith.exp2_pos m))
    (mul_le_mul_of_nonneg_right hc zero_le)
private theorem mul_exp2_lt_exp2_add_four {M₀ : Type*} [ExpArith M₀] {a m : M₀} (ha : a ≤ 15) :
    a * ExpArith.exp2 m < ExpArith.exp2 (m + 4) :=
  mul_exp2_lt_exp2_add (by
    rw [exp2_four, show (16 : M₀) = 15 + 1 by ring]; exact add_le_add_left ha 1)
private theorem mul_exp2_lt_exp2_add_five {M₀ : Type*} [ExpArith M₀] {a m : M₀} (ha : a ≤ 31) :
    a * ExpArith.exp2 m < ExpArith.exp2 (m + 5) :=
  mul_exp2_lt_exp2_add (by
    rw [show (5 : M₀) = 4 + 1 by ring, ExpArith.exp2_succ_eq_two_mul, exp2_four,
      show 2 * (16 : M₀) = 31 + 1 by ring]; exact add_le_add_left ha 1)
private noncomputable def opBitM {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opMod2 hC hA)) (.app (.app (.val (opDivM hC hA)) CombTerm.v1)
      (.app (.val (opExp2 hA)) .here))).compile
private theorem toNat_app_opBitM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (a i : M.natCarrier) :
    M.toNat (M.app (M.app (opBitM hC hA) (M.ofNat a)) (M.ofNat i)) = ExpArith.bitM a i := by
  simp only [opBitM, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, app_opExp2,
    app_opDivM hC hA hQF hI0 (ExpArith.exp2_pos _)]
  rw [← M.evalNat1_def, evalNat1_opMod2 hC hA hQF, ExpArith.bitM_def]
private theorem app_opBitM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (a i : M.natCarrier) :
    M.app (M.app (opBitM hC hA) (M.ofNat a)) (M.ofNat i) = M.ofNat (ExpArith.bitM a i) :=
  ofNat_toNat_eq _ _ (toNat_app_opBitM hC hA hQF hI0 a i)

private noncomputable def cantorDistOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let diffPred : CombTerm M [.base, .base, .base] (.base ⇒ .base) := CombTerm.lam hC <|
    .app (.app (.val (opEqInd hA)) (.app (.app (.val (opBitM hC hA)) CombTerm.v3) .here))
      (.app (.app (.val (opBitM hC hA)) CombTerm.v2) .here)
  let km1 : CombTerm M [.base, .base, .base] .base :=
    .app (.app (.val (opSub hC hA)) .here) (.val (M.ofNat 1))
  let firstDiff : CombTerm M [.base, .base, .base] .base :=
    .app (.app (.val (opBddMin hC hA)) diffPred) km1
  let powVal : CombTerm M [.base, .base, .base] .base :=
    .app (.val (opExp2 hA)) (.app (.app (.val (opSub hC hA)) km1) firstDiff)
  let cond : CombTerm M [.base, .base, .base] .base :=
    .app (.app (.val (opAnd01 hC hA)) (.app (.app (.val (opLeInd hA)) (.val (M.ofNat 1))) .here))
      (.app (.val (opNot01 hC hA)) (.app diffPred firstDiff))
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.app (.val (opIte01 hC hA)) cond) powVal) (.val (M.ofNat 0))).compile

private theorem toNat_app_cantorDistOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (a b k : M.natCarrier) :
    ((∀ i < k, ExpArith.bitM a i = ExpArith.bitM b i) ∧
      M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b))
        (M.ofNat k)) = 0) ∨
    (∃ i₀ < k, ExpArith.bitM a i₀ ≠ ExpArith.bitM b i₀ ∧
      (∀ i < i₀, ExpArith.bitM a i = ExpArith.bitM b i) ∧
      M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b))
        (M.ofNat k)) = ExpArith.exp2 (ExpArith.subM (ExpArith.subM k 1) i₀)) := by
  let diffPred := (CombTerm.lam hC <| .app (.app (.val (opEqInd hA))
    (.app (.app (.val (opBitM hC hA)) CombTerm.v3) .here))
    (.app (.app (.val (opBitM hC hA)) CombTerm.v2) .here)).eval
    ((M.ofNat k, M.ofNat b, M.ofNat a, PUnit.unit) : CombEnv M [.base, .base, .base])
  have hdiff (i : M.natCarrier) :
      M.evalNat1 diffPred i = 0 ↔ ExpArith.bitM a i ≠ ExpArith.bitM b i := by
    simp only [diffPred, M.evalNat1_def, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v2, CombTerm.eval_v3, app_opBitM hC hA hQF hI0,
      eval_opEqInd_eq_zero_iff]
  set i₀ := M.toNat (M.app (M.app (opBddMin hC hA) diffPred) (M.ofNat (ExpArith.subM k 1)))
  have hi₀ := opBddMin_spec hC hA hQF diffPred (ExpArith.subM k 1)
  have hev : M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b))
      (M.ofNat k)) = if 1 ≤ k ∧ ExpArith.bitM a i₀ ≠ ExpArith.bitM b i₀ then
        ExpArith.exp2 (ExpArith.subM (ExpArith.subM k 1) i₀) else 0 := by
    simp only [cantorDistOp, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, app_opSub hC hA hQF]
    have hfd : M.app (M.app (opBddMin hC hA) diffPred) (M.ofNat (ExpArith.subM k 1)) =
        M.ofNat i₀ := (M.ofNat_toNat _).symm
    change M.toNat (M.app (M.app (M.app (opIte01 hC hA)
      (M.app (M.app (opAnd01 hC hA) (M.app (M.app (opLeInd hA) (M.ofNat 1)) (M.ofNat k)))
        (M.app (opNot01 hC hA) (M.app diffPred (M.app (M.app (opBddMin hC hA) diffPred)
          (M.ofNat (ExpArith.subM k 1)))))))
      (M.app (opExp2 hA) (M.app (M.app (opSub hC hA) (M.ofNat (ExpArith.subM k 1)))
        (M.app (M.app (opBddMin hC hA) diffPred) (M.ofNat (ExpArith.subM k 1))))))
      (M.ofNat 0)) = _
    rw [hfd, app_opSub hC hA hQF, app_opExp2]
    set u1 := M.toNat (M.app (M.app (opLeInd hA) (M.ofNat 1)) (M.ofNat k))
    set u2 := M.evalNat1 (opNot01 hC hA) (M.evalNat1 diffPred i₀)
    have hn1 : M.app (opNot01 hC hA) (M.app diffPred (M.ofNat i₀)) = M.ofNat u2 :=
      ofNat_toNat_eq _ u2 (by
        dsimp only [u2]
        rw [← M.ofNat_toNat (M.app diffPred (M.ofNat i₀)), ← M.evalNat1_def, ← M.evalNat1_def])
    rw [(M.ofNat_toNat (M.app (M.app (opLeInd hA) (M.ofNat 1)) (M.ofNat k))).symm, hn1,
      ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat u2))]
    have hcond : M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat u1)) (M.ofNat u2)) ≠ 0 ↔
        1 ≤ k ∧ ExpArith.bitM a i₀ ≠ ExpArith.bitM b i₀ := by
      rw [ne_zero_iff_eq_one_of_le_one (toNat_app_opAnd01_le hC hA u1 u2),
        toNat_app_opAnd01_eq_one_iff]
      exact and_congr
        (by rw [ne_zero_iff_eq_one_of_le_one (eval_opLeInd_le hA 1 k), eval_opLeInd_eq_one_iff])
        (by rw [ne_zero_iff_eq_one_of_le_one (evalNat1_opNot01_le hC hA _),
              evalNat1_opNot01_eq_one_iff]; exact hdiff i₀)
    split_ifs with hc
    · rw [toNat_app_opIte01_of_ne_zero hC hA (hcond.mpr hc)]
    · rw [by_contra fun hnz ↦ hc (hcond.mp hnz), toNat_app_opIte01_zero]
  rw [hev]; by_cases hcond : 1 ≤ k ∧ ExpArith.bitM a i₀ ≠ ExpArith.bitM b i₀
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]; right
    exact ⟨i₀, by rw [← ExpArith.subM_add_cancel hcond.1, ExpArith.lt_add_one_iff]; exact hi₀.1,
      hcond.2, fun i hi ↦ not_not.mp (mt (hdiff i).mpr (hi₀.2.1 i hi)), rfl⟩
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]; left; refine ⟨fun i hi ↦ ?_, rfl⟩
    by_cases hk1 : 1 ≤ k
    · have hi' := ExpArith.lt_add_one_iff.mp (by rw [ExpArith.subM_add_cancel hk1]; exact hi)
      by_contra hne; exact hcond ⟨hk1, (hdiff i₀).mp (hi₀.2.2.1.mpr ⟨i, hi', (hdiff i).mpr hne⟩)⟩
    · have hk0 : k = 0 :=
        le_antisymm (not_lt.mp fun h0 ↦ hk1 (one_le_of_ne_zero (ne_of_gt h0))) zero_le
      subst hk0; exact absurd hi (not_lt_of_ge zero_le)

private theorem subM_subM_one_add_succ {M₀ : Type*} [ExpArith M₀] {i k : M₀} (hik : i < k) :
    ExpArith.subM (ExpArith.subM k 1) i + (i + 1) = k := by
  have hk1 : 1 ≤ k := one_le_of_ne_zero (ne_of_gt (lt_of_le_of_lt zero_le hik))
  have hi_le := ExpArith.lt_add_one_iff.mp (by rw [ExpArith.subM_add_cancel hk1]; exact hik)
  rw [← add_assoc, ExpArith.subM_add_cancel hi_le, ExpArith.subM_add_cancel hk1]

private theorem subM_subM_one_antimono {M₀ : Type*} [ExpArith M₀] {i' i k : M₀}
    (hik : i < k) (hle : i' ≤ i) :
    ExpArith.subM (ExpArith.subM k 1) i ≤ ExpArith.subM (ExpArith.subM k 1) i' := by
  by_contra hlt
  have hi_le : i ≤ ExpArith.subM k 1 := ExpArith.lt_add_one_iff.mp (by
    rw [ExpArith.subM_add_cancel (one_le_of_ne_zero (ne_of_gt (lt_of_le_of_lt zero_le hik)))]
    exact hik)
  have hadd := add_lt_add_of_le_of_lt hle (not_le.mp hlt)
  rw [add_comm i', ExpArith.subM_add_cancel (le_trans hle hi_le), add_comm i,
    ExpArith.subM_add_cancel hi_le] at hadd
  exact lt_irrefl _ hadd

private theorem exp2_subM_subM_one_le {M₀ : Type*} [ExpArith M₀] {i₀ k m r : M₀}
    (hik : i₀ < k) (hmi : m ≤ i₀) (hmk : m + r + 1 = k) :
    ExpArith.exp2 (ExpArith.subM (ExpArith.subM k 1) i₀) ≤ ExpArith.exp2 r := by
  refine ExpArith.exp2_mono (le_trans (subM_subM_one_antimono hik hmi) (le_of_eq ?_))
  rw [← hmk, show m + r + 1 = (m + r) + 1 by ring, ExpArith.add_subM_cancel_right]
  exact (ExpArith.subM_eq_iff le_self_add).mpr rfl

private theorem cantorDistOp_cauchy_eq {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (a b k m : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) *
        ExpArith.exp2 m ≤
      M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b)) (M.ofNat m)) *
        ExpArith.exp2 k + ExpArith.exp2 m + ExpArith.exp2 k := by
  rcases toNat_app_cantorDistOp hC hA hQF hI0 a b k with ⟨_, hk0⟩ | ⟨i, hik, hneI, hpreI, hkEq⟩
  · rw [hk0, zero_mul]; exact zero_le
  · rcases toNat_app_cantorDistOp hC hA hQF hI0 a b m with ⟨hEqM, _⟩ | ⟨j, hjm, hneJ, hpreJ, hmEq⟩
    · rw [hkEq]; refine le_trans (mul_le_mul_of_nonneg_left (ExpArith.exp2_mono
        (le_trans (not_lt.mp fun hlt ↦ hneI (hEqM i hlt)) (le_self_add : i ≤ i + 1))) zero_le) ?_
      rw [← ExpArith.exp2_add, subM_subM_one_add_succ hik]; exact le_add_self
    · have hij : i = j := lt_trichotomy i j |>.elim (fun h ↦ absurd (hpreJ i h) hneI)
        (·.elim id fun h ↦ absurd (hpreI j h) hneJ)
      subst hij
      have heq : M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b))
            (M.ofNat k)) * ExpArith.exp2 m =
          M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b))
            (M.ofNat m)) * ExpArith.exp2 k := by
        refine ExpArith.mul_left_cancel_of_pos (ExpArith.exp2_pos (i + 1)) ?_
        rw [hkEq, hmEq, show ExpArith.exp2 (i + 1) * (ExpArith.exp2
            (ExpArith.subM (ExpArith.subM k 1) i) * ExpArith.exp2 m) = (ExpArith.exp2
            (ExpArith.subM (ExpArith.subM k 1) i) * ExpArith.exp2 (i + 1)) * ExpArith.exp2 m
            by ring, ← ExpArith.exp2_add, subM_subM_one_add_succ hik,
          show ExpArith.exp2 (i + 1) * (ExpArith.exp2 (ExpArith.subM (ExpArith.subM m 1) i) *
            ExpArith.exp2 k) = (ExpArith.exp2 (ExpArith.subM (ExpArith.subM m 1) i) *
            ExpArith.exp2 (i + 1)) * ExpArith.exp2 k by ring,
          ← ExpArith.exp2_add (ExpArith.subM (ExpArith.subM m 1) i) (i + 1),
          subM_subM_one_add_succ hjm, mul_comm]
      rw [heq]; exact le_trans le_self_add le_self_add

private theorem cantorDistOp_triangle_le {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (a b c k : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat c)) (M.ofNat k)) ≤
      M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) +
        M.toNat (M.app (M.app (M.app (cantorDistOp hC hA) (M.ofNat b)) (M.ofNat c))
          (M.ofNat k)) + 1 := by
  rcases toNat_app_cantorDistOp hC hA hQF hI0 a c k with ⟨_, hac0⟩ | ⟨i, hik, hneAC, _, hacEq⟩
  · rw [hac0]; exact zero_le
  · rw [hacEq]; rcases or_iff_not_imp_left.mpr
        (fun hab hbc ↦ hneAC ((not_ne_iff.mp hab).trans hbc)) with hneAB | hneBC
    · rcases toNat_app_cantorDistOp hC hA hQF hI0 a b k with ⟨hEq, _⟩ | ⟨_, _, _, hpre, habEq⟩
      · exact absurd (hEq i hik) hneAB
      · rw [habEq]; exact le_trans (ExpArith.exp2_mono (subM_subM_one_antimono hik
          (not_lt.mp fun hlt ↦ hneAB (hpre i hlt)))) (le_trans le_self_add le_self_add)
    · rcases toNat_app_cantorDistOp hC hA hQF hI0 b c k with ⟨hEq, _⟩ | ⟨_, _, _, hpre, hbcEq⟩
      · exact absurd (hEq i hik) hneBC
      · rw [hbcEq]; exact le_trans (ExpArith.exp2_mono (subM_subM_one_antimono hik
          (not_lt.mp fun hlt ↦ hneBC (hpre i hlt)))) (le_trans le_add_self le_self_add)

/-- Canonical Cantor space $2^{\mathbb{N}}$ over `M` (Simpson III.2) with ultrametric
$d(a, b) = 2^{-i_0 - 1}$ when `a, b` first differ at bit `i₀`. -/
noncomputable def cantorCSMS {M : TypeStructure} (hRCA : M.IsRCA0Omega) : CodedCSMS M where
  memBase := (CombTerm.lam hRCA.1 (.val (M.ofNat 1))).compile
  basePt := 0
  memBase_basePt := by
    simp only [M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_val, M.toNat_ofNat]
  distApprox := cantorDistOp hRCA.1 hRCA.2.1
  dist_self a k _ := by
    rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1 a a k with
      ⟨_, h0⟩ | ⟨_, _, hne, _, _⟩ <;> [exact h0; exact absurd rfl hne]
  dist_symm a b k _ _ := by
    have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
    rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0 a b k with
      ⟨hEq, hab0⟩ | ⟨i, hik, hne, hpre, habEq⟩
    · rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0 b a k with
        ⟨_, hba0⟩ | ⟨j, hjk, hne', _, _⟩
      · exact hab0.trans hba0.symm
      · exact absurd (hEq j hjk).symm hne'
    · rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0 b a k with
        ⟨hEq', _⟩ | ⟨j, hjk, hne', hpre', hbaEq⟩
      · exact absurd (hEq' i hik).symm hne
      · have hij : i = j := lt_trichotomy i j |>.elim (fun h ↦ absurd (hpre' i h).symm hne)
          (·.elim id fun h ↦ absurd (hpre j h).symm hne')
        rw [habEq, hbaEq, hij]
  dist_cauchy a b k m _ _ :=
    cantorDistOp_cauchy_eq hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1 a b k m
  dist_triangle a b c k _ _ _ :=
    cantorDistOp_triangle_le hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1 a b c k

private theorem cantor_u_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) (a b k : M.natCarrier) :
    (cantorCSMS hRCA).u a b k = M.toNat (M.app (M.app (M.app (cantorDistOp hRCA.1 hRCA.2.1)
      (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) := by rw [CodedCSMS.u_def]; rfl

theorem cantorCSMS_inBase {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (a : M.natCarrier) : (cantorCSMS hRCA).InBase a := by
  simp only [CodedCSMS.inBase_iff, cantorCSMS, M.evalNat1_def, CombTerm.compile_lam,
    CombTerm.eval_val, M.toNat_ofNat]

/-- Maps a sequence `f` in `M` to its rapidly Cauchy `cantorCSMS` point via prefix bitmasks
`k ↦ ∑_{i < k} bool(f(i)) * 2^i`. -/
noncomputable def toCantorPoint {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  let step : CombTerm M [.base ⇒ .base] (.base ⇒ .base ⇒ .base) :=
    CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val (opAdd hA)) .here)
        (.app (.app (.val (opMul hA)) (.app (.val (opBool hC hA)) (.app CombTerm.v2 CombTerm.v1)))
          (.app (.val (opExp2 hA)) CombTerm.v1))
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.app (.val (opNatRec0 hA)) (.val (M.ofNat 0))) (.there step)) .here).compile

/-- Extracts the underlying binary sequence `i ↦ bitM (p (i + 3)) i` from a `cantorCSMS` point.
-/
noncomputable def fromCantorPoint {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opBitM hC hA))
      (.app CombTerm.v1 (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 3))))) .here).compile

theorem evalNat1_app_fromCantorPoint {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (p : M.carrier (.base ⇒ .base)) (i : M.natCarrier) :
    M.evalNat1 (M.app (fromCantorPoint hC hA) p) i = ExpArith.bitM (M.evalNat1 p (i + 3)) i := by
  simp only [fromCantorPoint, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
  rw [← M.ofNat_toNat (M.app p (M.ofNat (i + 3))), toNat_app_opBitM hC hA hQF hI0, M.toNat_ofNat]

theorem isBinSeq_fromCantorPoint {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (p : M.carrier (.base ⇒ .base)) :
    M.IsBinSeq (M.app (fromCantorPoint hC hA) p) := fun i ↦ by
  rw [evalNat1_app_fromCantorPoint hC hA hQF hI0]; exact ExpArith.bitM_le_one hI0 _ _

private theorem toCantorPoint_zero {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (f : M.carrier (.base ⇒ .base)) :
    M.evalNat1 (M.app (toCantorPoint hC hA) f) 0 = 0 := by
  simp only [toCantorPoint, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_there, eval_opNatRec0_zero,
    M.toNat_ofNat]

private theorem toCantorPoint_succ {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (f : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    M.evalNat1 (M.app (toCantorPoint hC hA) f) (k + 1) =
      M.evalNat1 (M.app (toCantorPoint hC hA) f) k +
        M.evalNat1 (opBool hC hA) (M.evalNat1 f k) * ExpArith.exp2 k := by
  set p := M.app (toCantorPoint hC hA) f
  let stepE := (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opAdd hA)) .here) (.app (.app (.val (opMul hA))
      (.app (.val (opBool hC hA)) (.app CombTerm.v2 CombTerm.v1)))
      (.app (.val (opExp2 hA)) CombTerm.v1))).eval ((f, PUnit.unit) : CombEnv M [.base ⇒ .base])
  have hp_eq (n : M.natCarrier) :
      M.evalNat1 p n = M.toNat (M.app (M.app (M.app (opNatRec0 hA) (M.ofNat 0)) stepE)
        (M.ofNat n)) := by
    simp only [p, stepE, toCantorPoint, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_there]
  rw [hp_eq (k + 1), eval_opNatRec0_succ]
  have hcur : M.app (M.app (M.app (opNatRec0 hA) (M.ofNat 0)) stepE) (M.ofNat k) =
      M.ofNat (M.evalNat1 p k) := ofNat_toNat_eq _ _ (hp_eq k).symm
  simp only [stepE, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
    CombTerm.eval_v1, CombTerm.eval_v2, hcur, app_opExp2]
  rw [← M.ofNat_toNat (M.app f (M.ofNat k)), ← M.ofNat_toNat (M.app (opBool hC hA) _),
    app_opMul, toNat_app_opAdd, ← M.evalNat1_def, ← M.evalNat1_def]

private theorem toCantorPoint_spec {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (f : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    M.evalNat1 (M.app (toCantorPoint hRCA.1 hRCA.2.1) f) k < ExpArith.exp2 k ∧
      ∀ i < k, ExpArith.bitM (M.evalNat1 (M.app (toCantorPoint hRCA.1 hRCA.2.1) f) k) i =
        M.evalNat1 (opBool hRCA.1 hRCA.2.1) (M.evalNat1 f i) := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  set p := M.app (toCantorPoint hC hA) f
  let predI : CombTerm M [.base] (.base ⇒ .base) := CombTerm.lam hC <|
    .app (.val (opNot01 hC hA)) (.app (.app (.val (opImp01 hC hA))
      (.app (.app (.val (opLeInd hA)) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1))))
        CombTerm.v1)) (.app (.app (.val (opEqInd hA))
        (.app (.app (.val (opBitM hC hA)) (.app (.val p) CombTerm.v1)) .here))
        (.app (.val (opBool hC hA)) (.app (.val f) .here))))
  let chk : M.carrier (.base ⇒ .base) := (CombTerm.lam hC <|
    .app (.app (.val (opAnd01 hC hA)) (.app (.app (.val (opLeInd hA))
      (.app (.app (.val (opAdd hA)) (.app (.val p) .here)) (.val (M.ofNat 1))))
      (.app (.val (opExp2 hA)) .here)))
      (.app (.app (.val (opBddAll hC hA)) predI) .here)).compile
  have hchk (t : M.natCarrier) : M.evalNat1 chk t ≤ 1 ∧ (M.evalNat1 chk t = 1 ↔
      M.evalNat1 p t < ExpArith.exp2 t ∧ ∀ i < t,
        ExpArith.bitM (M.evalNat1 p t) i = M.evalNat1 (opBool hC hA) (M.evalNat1 f i)) := by
    rw [M.evalNat1_def chk]
    simp only [chk, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    have hp_rw : M.app p (M.ofNat t) = M.ofNat (M.evalNat1 p t) := (M.ofNat_toNat _).symm
    rw [hp_rw, app_opAdd, app_opExp2]
    set a := M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (M.evalNat1 p t + 1)))
      (M.ofNat (ExpArith.exp2 t)))
    set b := M.toNat (M.app (M.app (opBddAll hC hA) (predI.eval (M.ofNat t, PUnit.unit)))
      (M.ofNat t))
    rw [ofNat_toNat_eq _ a rfl, ofNat_toNat_eq _ b rfl]
    refine ⟨toNat_app_opAnd01_le hC hA a b, (toNat_app_opAnd01_eq_one_iff hC hA a b).trans ?_⟩
    have ha : a ≠ 0 ↔ M.evalNat1 p t < ExpArith.exp2 t := by
      rw [show a = M.toNat (M.app (M.app (opLeInd hA) _) _) from rfl,
        ne_zero_iff_eq_one_of_le_one (eval_opLeInd_le hA _ _), eval_opLeInd_eq_one_iff,
        ExpArith.add_one_le_iff]
    have hb : b ≠ 0 ↔ ∀ i ≤ t, i < t → ExpArith.bitM (M.evalNat1 p t) i =
        M.evalNat1 (opBool hC hA) (M.evalNat1 f i) := by
      rw [show b = M.toNat (M.app (M.app (opBddAll hC hA) _) (M.ofNat t)) from rfl,
        ne_zero_iff_eq_one_of_le_one (toNat_app_opBddAll_le hC hA _ t),
        toNat_app_opBddAll_eq_one_iff hC hA hQF]
      refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
      rw [M.evalNat1_def]
      simp only [predI, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1, app_opAdd, hp_rw]
      rw [← M.ofNat_toNat (M.app f (M.ofNat i)), ← M.evalNat1_def, app_opBitM hC hA hQF hI0,
        ← M.ofNat_toNat (M.app (opBool hC hA) _), ← M.evalNat1_def,
        ← M.ofNat_toNat (M.app (M.app (opLeInd hA) (M.ofNat (i + 1))) (M.ofNat t)),
        ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _),
        ← M.ofNat_toNat (M.app (M.app (opImp01 hC hA) _) _), ← M.evalNat1_def,
        evalNat1_opNot01_eq_zero_iff,
        ne_zero_iff_eq_one_of_le_one (toNat_app_opImp01_le hC hA _ _),
        toNat_app_opImp01_eq_one_iff]
      exact imp_congr (by rw [ne_zero_iff_eq_one_of_le_one (eval_opLeInd_le hA _ _),
          eval_opLeInd_eq_one_iff, ExpArith.add_one_le_iff])
        (by rw [ne_zero_iff_eq_one_of_le_one (eval_opEqInd_le hA _ _), eval_opEqInd_eq_one_iff])
    exact and_congr ha (hb.trans ⟨fun h i hi ↦ h i (le_of_lt hi) hi, fun h i _ hi ↦ h i hi⟩)
  refine hQF.ind_bool hC hA chk (fun t ↦ (hchk t).1)
    (fun t ↦ M.evalNat1 p t < ExpArith.exp2 t ∧
      ∀ i < t, ExpArith.bitM (M.evalNat1 p t) i = M.evalNat1 (opBool hC hA) (M.evalNat1 f i))
    (fun t ↦ (hchk t).2) ⟨by rw [toCantorPoint_zero]; exact ExpArith.exp2_pos 0,
      fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩ (fun t ⟨ihlt, ihbit⟩ ↦ ?_) k
  have hs := toCantorPoint_succ hC hA f t
  have htbit : ExpArith.bitM (M.evalNat1 p t) t = 0 := by
    rw [ExpArith.bitM_def, (ExpArith.divM_eq_and_modM_eq (a := M.evalNat1 p t)
      (b := ExpArith.exp2 t) (q := 0) (r := M.evalNat1 p t) (by ring) ihlt).1]
    exact (ExpArith.divM_eq_and_modM_eq (a := 0) (b := 2) (q := 0) (r := 0) (by ring)
      ExpArith.two_pos).2
  rcases eq_or_lt_of_le (zero_le : 0 ≤ M.evalNat1 (opBool hC hA) (M.evalNat1 f t)) with h0 | hp
  · rw [show M.evalNat1 p (t + 1) = M.evalNat1 p t by rw [hs, ← h0, zero_mul, add_zero]]
    refine ⟨lt_of_lt_of_le ihlt (ExpArith.exp2_mono le_self_add), fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hit | rfl
    · exact ihbit i hit
    · rw [← h0]; exact htbit
  · have hb1 := eq_one_of_le_one_of_ne_zero (evalNat1_opBool_le hC hA _) (ne_of_gt hp)
    rw [show M.evalNat1 p (t + 1) = M.evalNat1 p t + ExpArith.exp2 t by rw [hs, hb1, one_mul]]
    refine ⟨by rw [ExpArith.exp2_succ_eq_two_mul, two_mul]; exact add_lt_add_left ihlt _,
      fun i hi ↦ ?_⟩
    have hadd := ExpArith.bitM_add_exp2 hI0 (ExpArith.lt_add_one t)
      (lt_of_lt_of_le ihlt (ExpArith.exp2_mono le_self_add)) htbit
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hit | rfl
    · rw [hadd.2.2 i (ne_of_lt hit)]; exact ihbit i hit
    · rw [hadd.2.1, hb1]

theorem isPoint_toCantorPoint {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (f : M.carrier (.base ⇒ .base)) :
    (cantorCSMS hRCA).IsPoint (M.app (toCantorPoint hRCA.1 hRCA.2.1) f) := by
  rw [CodedCSMS.isPoint_iff]; refine ⟨fun k ↦ cantorCSMS_inBase hRCA _, fun k m hkm ↦ ?_⟩
  rw [CodedCSMS.baseDistLePow2_iff]; intro l; rw [cantor_u_def]
  rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1
      (M.evalNat1 (M.app (toCantorPoint hRCA.1 hRCA.2.1) f) k)
      (M.evalNat1 (M.app (toCantorPoint hRCA.1 hRCA.2.1) f) m) l with
    ⟨_, h0⟩ | ⟨i₀, hi₀l, hne, _, heq⟩
  · rw [h0, zero_mul]; exact zero_le
  · have hki₀ : k ≤ i₀ := not_lt.mp fun hik ↦ hne (((toCantorPoint_spec hRCA f k).2 i₀ hik).trans
      ((toCantorPoint_spec hRCA f m).2 i₀ (lt_of_lt_of_le hik hkm)).symm)
    rw [heq, ← ExpArith.exp2_add]
    exact le_trans (ExpArith.exp2_mono (le_trans (add_le_add_right (le_trans hki₀ le_self_add) _)
      (le_of_eq (subM_subM_one_add_succ hi₀l)))) le_self_add

private theorem evalNat1_opBool_of_le_one {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) {n : M.natCarrier} (hn : n ≤ 1) : M.evalNat1 (opBool hC hA) n = n := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ n) with h0 | hpos
  · rw [← h0, evalNat1_opBool_eq_zero_iff]
  · rw [eq_one_of_le_one_of_ne_zero hn (ne_of_gt hpos), evalNat1_opBool_eq_one_iff]
    exact one_ne_zero

theorem fromCantorPoint_toCantorPoint {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {f : M.carrier (.base ⇒ .base)} (hf : M.IsBinSeq f) :
    M.app (fromCantorPoint hRCA.1 hRCA.2.1) (M.app (toCantorPoint hRCA.1 hRCA.2.1) f) = f := by
  refine M.ext_evalNat1 fun i ↦ ?_
  rw [evalNat1_app_fromCantorPoint hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
    (toCantorPoint_spec hRCA f (i + 3)).2 i (by
      rw [show i + 3 = (i + 2) + 1 by ring]
      exact lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)),
    evalNat1_opBool_of_le_one hRCA.1 hRCA.2.1 (hf i)]

private theorem cantor_isPoint_bitM_agree {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {x : M.carrier (.base ⇒ .base)} (hx : (cantorCSMS hRCA).IsPoint x)
    {b c i : M.natCarrier} (hbc : b < c) (hib : i + 2 ≤ b) :
    ExpArith.bitM (M.evalNat1 x b) i = ExpArith.bitM (M.evalNat1 x c) i := by
  by_contra hne
  have hu := ((CodedCSMS.baseDistLePow2_iff _).mp
    (((CodedCSMS.isPoint_iff (cantorCSMS hRCA)).mp hx).2 b c (le_of_lt hbc))) c
  rw [cantor_u_def] at hu
  rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1
      (M.evalNat1 x b) (M.evalNat1 x c) c with ⟨hEq, _⟩ | ⟨i₀, hi₀c, _, hpre, heq⟩
  · exact hne (hEq i (lt_of_le_of_lt (le_trans le_self_add hib) hbc))
  · have hi₀b := le_trans (add_le_add_left (not_lt.mp fun hlt ↦ hne (hpre i hlt)) 2) hib
    rw [heq] at hu
    have h2 : ExpArith.exp2 c + ExpArith.exp2 c ≤
        ExpArith.exp2 (ExpArith.subM (ExpArith.subM c 1) i₀) * ExpArith.exp2 b := by
      rw [← two_mul, ← ExpArith.exp2_succ_eq_two_mul,
        show c + 1 = ExpArith.subM (ExpArith.subM c 1) i₀ + (i₀ + 1) + 1 by
          rw [subM_subM_one_add_succ hi₀c],
        add_assoc, show (i₀ + 1) + 1 = i₀ + 2 by ring, ExpArith.exp2_add]
      exact mul_le_mul_of_nonneg_left (ExpArith.exp2_mono hi₀b) zero_le
    exact not_lt_of_ge (le_trans h2 hu) (add_lt_add_right (ExpArith.exp2_strictMono hbc) _)

theorem toCantorPoint_fromCantorPoint_pointEq {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {x : M.carrier (.base ⇒ .base)} (hx : (cantorCSMS hRCA).IsPoint x) :
    (cantorCSMS hRCA).PointEq (M.app (toCantorPoint hRCA.1 hRCA.2.1)
      (M.app (fromCantorPoint hRCA.1 hRCA.2.1) x)) x := by
  rw [CodedCSMS.pointEq_iff]; intro m; rw [CodedCSMS.distLtPow2_iff]; refine ⟨m + 1, ?_⟩
  set y := M.app (toCantorPoint hRCA.1 hRCA.2.1) (M.app (fromCantorPoint hRCA.1 hRCA.2.1) x)
  have hd : (cantorCSMS hRCA).dNum y x (m + 1) ≤ 2 := by
    rw [CodedCSMS.dNum_def, cantor_u_def]
    rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1
        (M.evalNat1 y (m + 1 + 3)) (M.evalNat1 x (m + 1 + 3)) (m + 1 + 3) with
      ⟨_, h0⟩ | ⟨i₀, hi₀, hne, _, heq⟩
    · rw [h0]; exact zero_le
    · have hm2 : m + 2 ≤ i₀ := not_lt.mp fun hi ↦ hne (by
        have hiy : i₀ < m + 1 + 3 := lt_of_lt_of_le hi
          (by rw [show m + 1 + 3 = (m + 2) + 2 by ring]; exact le_self_add)
        rw [(toCantorPoint_spec hRCA (M.app (fromCantorPoint hRCA.1 hRCA.2.1) x) (m + 1 + 3)).2
            i₀ hiy, evalNat1_opBool_of_le_one hRCA.1 hRCA.2.1
            (isBinSeq_fromCantorPoint hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1 x i₀),
          evalNat1_app_fromCantorPoint hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1]
        rw [show m + 2 = (m + 1) + 1 by ring] at hi
        rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hik | rfl
        · exact cantor_isPoint_bitM_agree hRCA hx (add_lt_add_left hik 3)
            (by rw [show i₀ + 3 = (i₀ + 2) + 1 by ring]; exact le_self_add)
        · rfl)
      rw [heq]
      exact le_trans (exp2_subM_subM_one_le hi₀ hm2 (by ring)) (le_of_eq ExpArith.exp2_one)
  rw [show m + 1 + 3 = m + 4 by ring]
  exact mul_exp2_lt_exp2_add_four (le_trans (add_le_add_left hd 8)
    (by rw [show (15 : M.natCarrier) = 2 + 8 + 5 by ring]; exact le_self_add))

theorem cantorCSMS_distLtPow2_toCantorPoint_iff {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {f g : M.carrier (.base ⇒ .base)} (hf : M.IsBinSeq f) (hg : M.IsBinSeq g)
    (m : M.natCarrier) :
    (cantorCSMS hRCA).DistLtPow2 (M.app (toCantorPoint hRCA.1 hRCA.2.1) f)
      (M.app (toCantorPoint hRCA.1 hRCA.2.1) g) m ↔
      ∀ i < m, M.evalNat1 f i = M.evalNat1 g i := by
  rw [CodedCSMS.distLtPow2_iff]
  set p := M.app (toCantorPoint hRCA.1 hRCA.2.1) f
  set q := M.app (toCantorPoint hRCA.1 hRCA.2.1) g
  constructor
  · rintro ⟨k, hk⟩ i him; by_contra hne
    have hik : i < k + 3 := by
      by_contra hge
      have h8 : (1 : M.natCarrier) ≤ (cantorCSMS hRCA).dNum p q k + 8 :=
        le_trans (by rw [show (8 : M.natCarrier) = 1 + 7 by ring]; exact le_self_add) le_add_self
      have hbad : ExpArith.exp2 (k + 3) ≤
          ((cantorCSMS hRCA).dNum p q k + 8) * ExpArith.exp2 m :=
        le_trans (le_of_lt (ExpArith.exp2_strictMono (lt_of_le_of_lt (not_lt.mp hge) him)))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h8 zero_le)
      exact not_lt_of_ge hbad hk
    have hbit_ne : ExpArith.bitM (M.evalNat1 p (k + 3)) i ≠
        ExpArith.bitM (M.evalNat1 q (k + 3)) i := by
      rw [(toCantorPoint_spec hRCA f (k + 3)).2 i hik,
        (toCantorPoint_spec hRCA g (k + 3)).2 i hik,
        evalNat1_opBool_of_le_one hRCA.1 hRCA.2.1 (hf i),
        evalNat1_opBool_of_le_one hRCA.1 hRCA.2.1 (hg i)]; exact hne
    rw [CodedCSMS.dNum_def, cantor_u_def] at hk
    rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1
        (M.evalNat1 p (k + 3)) (M.evalNat1 q (k + 3)) (k + 3) with
      ⟨hEq, _⟩ | ⟨i₀, hi₀, _, hpre, heq⟩
    · exact hbit_ne (hEq i hik)
    · have hi₀m := ExpArith.add_one_le_iff.mpr
        (lt_of_le_of_lt (not_lt.mp fun hlt ↦ hbit_ne (hpre i hlt)) him)
      rw [heq] at hk
      have hbad : ExpArith.exp2 (k + 3) ≤
          (ExpArith.exp2 (ExpArith.subM (ExpArith.subM (k + 3) 1) i₀) + 8) *
            ExpArith.exp2 m := calc
        ExpArith.exp2 (k + 3)
          = ExpArith.exp2 (ExpArith.subM (ExpArith.subM (k + 3) 1) i₀) *
              ExpArith.exp2 (i₀ + 1) := by
              rw [← ExpArith.exp2_add, subM_subM_one_add_succ hi₀]
        _ ≤ ExpArith.exp2 (ExpArith.subM (ExpArith.subM (k + 3) 1) i₀) * ExpArith.exp2 m :=
            mul_le_mul_of_nonneg_left (ExpArith.exp2_mono hi₀m) zero_le
        _ ≤ _ := mul_le_mul_of_nonneg_right le_self_add zero_le
      exact not_lt_of_ge hbad hk
  · intro hag; refine ⟨m + 2, ?_⟩
    have hd : (cantorCSMS hRCA).dNum p q (m + 2) ≤ 16 := by
      rw [CodedCSMS.dNum_def, cantor_u_def]
      rcases toNat_app_cantorDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1
          (M.evalNat1 p (m + 2 + 3)) (M.evalNat1 q (m + 2 + 3)) (m + 2 + 3) with
        ⟨_, h0⟩ | ⟨i₀, hi₀, hne, _, heq⟩
      · rw [h0]; exact zero_le
      · have hmi₀ : m ≤ i₀ := not_lt.mp fun him ↦ hne (by
          have hi5 : i₀ < m + 2 + 3 :=
            lt_of_lt_of_le him (by rw [show m + 2 + 3 = m + 5 by ring]; exact le_self_add)
          rw [(toCantorPoint_spec hRCA f (m + 2 + 3)).2 i₀ hi5,
            (toCantorPoint_spec hRCA g (m + 2 + 3)).2 i₀ hi5, hag i₀ him])
        rw [heq]; exact le_trans (exp2_subM_subM_one_le hi₀ hmi₀ (by ring)) (le_of_eq exp2_four)
    rw [show m + 2 + 3 = m + 5 by ring]
    exact mul_exp2_lt_exp2_add_five (le_trans (add_le_add_left hd 8)
      (by rw [show (31 : M.natCarrier) = 16 + 8 + 7 by ring]; exact le_self_add))

theorem cantorCSMS_pointEq_toCantorPoint_iff {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {f g : M.carrier (.base ⇒ .base)} (hf : M.IsBinSeq f) (hg : M.IsBinSeq g) :
    (cantorCSMS hRCA).PointEq (M.app (toCantorPoint hRCA.1 hRCA.2.1) f)
      (M.app (toCantorPoint hRCA.1 hRCA.2.1) g) ↔ f = g := by
  rw [CodedCSMS.pointEq_iff]
  exact ⟨fun h ↦ M.ext_evalNat1 fun i ↦
      (cantorCSMS_distLtPow2_toCantorPoint_iff hRCA hf hg (i + 1)).mp (h (i + 1)) i
        (ExpArith.lt_add_one i),
    fun h m ↦ h ▸ (cantorCSMS_distLtPow2_toCantorPoint_iff hRCA hf hf m).mpr fun _ _ ↦ rfl⟩

private theorem bitM_modM_exp2 {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (a n l : M₀) (hln : l < n) :
    ExpArith.bitM (ExpArith.modM a (ExpArith.exp2 n)) l = ExpArith.bitM a l := by
  set i := ExpArith.modM a (ExpArith.exp2 n); set q := ExpArith.divM a (ExpArith.exp2 n)
  obtain ⟨d, hd⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hln)
  set qi := ExpArith.divM i (ExpArith.exp2 l); set ri := ExpArith.modM i (ExpArith.exp2 l)
  set qi' := ExpArith.divM qi 2; set bi := ExpArith.modM qi 2
  have hqi_eq : 2 * qi' + bi = qi := ExpArith.mul_divM_add_modM hI0 ExpArith.two_pos
  have ha' : a = ExpArith.exp2 l * (2 * (ExpArith.exp2 d * q) + qi) + ri := calc
    a = ExpArith.exp2 n * q + i := (ExpArith.mul_divM_add_modM hI0 (ExpArith.exp2_pos n)).symm
    _ = (2 * ExpArith.exp2 l * ExpArith.exp2 d) * q + (ExpArith.exp2 l * qi + ri) := by
        rw [hd, ExpArith.exp2_add, ExpArith.exp2_succ_eq_two_mul,
          ExpArith.mul_divM_add_modM hI0 (ExpArith.exp2_pos l)]
    _ = ExpArith.exp2 l * (2 * (ExpArith.exp2 d * q) + qi) + ri := by ring
  have hdiv : ExpArith.divM a (ExpArith.exp2 l) = 2 * (ExpArith.exp2 d * q + qi') + bi := by
    rw [(ExpArith.divM_eq_and_modM_eq ha' (ExpArith.modM_lt hI0 (ExpArith.exp2_pos l))).1,
      ← hqi_eq]; ring
  rw [ExpArith.bitM_def, ExpArith.bitM_def, hdiv,
    (ExpArith.divM_eq_and_modM_eq (a := 2 * (ExpArith.exp2 d * q + qi') + bi) (b := 2)
      (q := ExpArith.exp2 d * q + qi') (r := bi) rfl (ExpArith.modM_lt hI0 ExpArith.two_pos)).2,
    (ExpArith.divM_eq_and_modM_eq (a := qi) (b := 2) (q := qi') (r := bi) hqi_eq.symm
      (ExpArith.modM_lt hI0 ExpArith.two_pos)).2]

theorem isCompact_cantorCSMS {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (cantorCSMS hRCA).IsCompact := by
  obtain ⟨hC, hA, _, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let lenSeq : M.carrier (.base ⇒ .base) := (CombTerm.lam hC <|
    .app (.val (opExp2 hA)) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))).compile
  let ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) := (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val ((cantorCSMS hRCA).ofBaseOp hC hA)) CombTerm.v1).compile
  have hpt (i j : M.natCarrier) :
      M.app (M.app ptNet (M.ofNat i)) (M.ofNat j) = (cantorCSMS hRCA).ofBase hC hA i := by
    simp only [ptNet, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_v1, CodedCSMS.app_ofBaseOp]
  rw [CodedCSMS.isCompact_iff]
  refine ⟨lenSeq, ptNet, (CodedCSMS.isCompactWitness_iff _).mpr ⟨fun j i _ ↦ ?_, fun z hz j ↦ ?_⟩⟩
  · rw [hpt]; exact (cantorCSMS hRCA).isPoint_ofBase hC hA i
  · have hlen : M.evalNat1 lenSeq j = ExpArith.exp2 (j + 1) := by
      simp only [lenSeq, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_here, app_opAdd]; rw [← M.evalNat1_def, evalNat1_opExp2]
    set i := ExpArith.modM (M.evalNat1 z (j + 2)) (ExpArith.exp2 (j + 1))
    refine ⟨i, hlen ▸ le_of_lt (ExpArith.modM_lt hI0 (ExpArith.exp2_pos (j + 1))), ?_⟩
    rw [hpt, CodedCSMS.distLtPow2_iff]; refine ⟨j + 1, ?_⟩
    have hd : (cantorCSMS hRCA).dNum ((cantorCSMS hRCA).ofBase hC hA i) z (j + 1) ≤ 4 := by
      rw [CodedCSMS.dNum_def, (cantorCSMS hRCA).evalNat1_ofBase_of_inBase hC hA
        (cantorCSMS_inBase hRCA i) (j + 1 + 3), cantor_u_def]
      rcases toNat_app_cantorDistOp hC hA hRCA.2.2.1 hI0 i (M.evalNat1 z (j + 1 + 3))
          (j + 1 + 3) with ⟨_, h0⟩ | ⟨i₀, hi₀, hne, _, heq⟩
      · rw [h0]; exact zero_le
      · have hj1 : j + 1 ≤ i₀ := not_lt.mp fun hij ↦ hne ((bitM_modM_exp2 hI0 _ (j + 1) i₀
          hij).trans (cantor_isPoint_bitM_agree hRCA hz (b := j + 2) (c := j + 1 + 3)
            (by rw [show j + 1 + 3 = ((j + 2) + 1) + 1 by ring]
                exact lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _))
            (by rw [show i₀ + 2 = (i₀ + 1) + 1 by ring, show j + 2 = (j + 1) + 1 by ring]
                exact add_le_add_left (ExpArith.add_one_le_iff.mpr hij) 1)))
        rw [heq]; exact le_trans (exp2_subM_subM_one_le hi₀ hj1 (by ring)) (le_of_eq exp2_two)
    rw [show j + 1 + 3 = j + 4 by ring]
    exact mul_exp2_lt_exp2_add_four (le_trans (add_le_add_left hd 8)
      (by rw [show (15 : M.natCarrier) = 4 + 8 + 3 by ring]; exact le_self_add))

/-- Constant Cantor point with bit value `bool(b)` at every coordinate. -/
noncomputable def cantorConstPoint {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (b : M.natCarrier) : M.carrier (.base ⇒ .base) :=
  M.app (toCantorPoint hC hA) (M.app (combK hC .base .base) (M.ofNat b))
theorem cantorConstPoint_def {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (b : M.natCarrier) : cantorConstPoint hC hA b =
      M.app (toCantorPoint hC hA) (M.app (combK hC .base .base) (M.ofNat b)) := by rfl
theorem isPoint_cantorConstPoint {M : TypeStructure} (hRCA : M.IsRCA0Omega) (b : M.natCarrier) :
    (cantorCSMS hRCA).IsPoint (cantorConstPoint hRCA.1 hRCA.2.1 b) := isPoint_toCantorPoint hRCA _

/-- Constant all-zero Cantor point `0^ω ∈ 2^ℕ`. -/
noncomputable def cantorZeroPoint {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base) := cantorConstPoint hC hA 0
theorem cantorZeroPoint_def {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) :
    (cantorZeroPoint hC hA : M.carrier (.base ⇒ .base)) = cantorConstPoint hC hA 0 := by rfl
theorem isPoint_cantorZeroPoint {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (cantorCSMS hRCA).IsPoint (cantorZeroPoint hRCA.1 hRCA.2.1) := isPoint_cantorConstPoint hRCA 0

/-- Constant all-one Cantor point `1^ω ∈ 2^ℕ`. -/
noncomputable def cantorOnePoint {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base) := cantorConstPoint hC hA 1
theorem cantorOnePoint_def {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) :
    (cantorOnePoint hC hA : M.carrier (.base ⇒ .base)) = cantorConstPoint hC hA 1 := by rfl
theorem isPoint_cantorOnePoint {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (cantorCSMS hRCA).IsPoint (cantorOnePoint hRCA.1 hRCA.2.1) := isPoint_cantorConstPoint hRCA 1

end ArithAndCantor

/-! ### 2. Closed Unit Interval $[0, 1]$ -/

section UnitInterval

private noncomputable def unitIntervalDistOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let n₁ : CombTerm M [.base, .base, .base] .base := .app (.val (opQNum hC hA)) CombTerm.v2
  let d₁ : CombTerm M [.base, .base, .base] .base := .app (.val (opQDen hC hA)) CombTerm.v2
  let n₂ : CombTerm M [.base, .base, .base] .base := .app (.val (opQNum hC hA)) CombTerm.v1
  let d₂ : CombTerm M [.base, .base, .base] .base := .app (.val (opQDen hC hA)) CombTerm.v1
  let diff := .app (.app (.val (opAbsSub hC hA)) (.app (.app (.val (opMul hA)) n₁) d₂))
    (.app (.app (.val (opMul hA)) n₂) d₁)
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opDivM hC hA)) (.app (.app (.val (opMul hA))
      (.app (.val (opExp2 hA)) .here)) diff)) (.app (.app (.val (opMul hA)) d₁) d₂)).compile

private theorem toNat_app_unitIntervalDistOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (a b k : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (unitIntervalDistOp hC hA) (M.ofNat a)) (M.ofNat b))
      (M.ofNat k)) =
      ExpArith.divM (ExpArith.exp2 k * (ExpArith.subM (qNum a * qDen b) (qNum b * qDen a) +
        ExpArith.subM (qNum b * qDen a) (qNum a * qDen b))) (qDen a * qDen b) := by
  simp only [unitIntervalDistOp, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, app_opQNum hC hA hQF hI0,
    app_opQDen hC hA hQF hI0, app_opMul, app_opExp2]
  rw [← M.ofNat_toNat (M.app (M.app (opAbsSub hC hA) _) _), toNat_app_opAbsSub hC hA hQF,
    app_opMul, toNat_app_opDivM hC hA hQF hI0 (mul_pos (qDen_pos a) (qDen_pos b))]

/-- Canonical coded closed unit interval $[0, 1]$ over `M` (Simpson III.2) with dense base
$\{q \in \mathbb{Q}_{\ge 0} \mid \mathrm{qNum}(q) \le \mathrm{qDen}(q)\}$. -/
noncomputable def unitIntervalCSMS {M : TypeStructure} (hRCA : M.IsRCA0Omega) : CodedCSMS M where
  memBase := (CombTerm.lam hRCA.1 <| .app (.app (.val (opLeInd hRCA.2.1))
    (.app (.val (opQNum hRCA.1 hRCA.2.1)) .here))
    (.app (.val (opQDen hRCA.1 hRCA.2.1)) .here)).compile
  basePt := qZero
  memBase_basePt := by
    simp only [M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, app_opQNum hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      app_opQDen hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1, eval_opLeInd_eq_one_iff]
    rw [qZero_def, qNum_qMake hRCA.modelsRCA0.1.1, qDen_qMake hRCA.modelsRCA0.1.1]; exact zero_le
  distApprox := unitIntervalDistOp hRCA.1 hRCA.2.1
  dist_self a k _ := by
    rw [toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      absSub_self, mul_zero, divM_zero_left (mul_pos (qDen_pos a) (qDen_pos a))]
  dist_symm a b k _ _ := by
    rw [toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      absSub_symm, mul_comm (qDen a) (qDen b)]
  dist_cauchy a b k m _ _ := by
    rw [toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      mul_comm (ExpArith.exp2 k), mul_comm (ExpArith.exp2 m)]
    exact divM_dyadic_cauchy hRCA.modelsRCA0.1.1 _ _ k m (mul_pos (qDen_pos a) (qDen_pos b))
  dist_triangle a b c k _ _ _ := by
    have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
    simp only [toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0]
    rw [← divM_mul_cancel_left hI0 (qDen_pos b) (mul_pos (qDen_pos a) (qDen_pos c)),
      ← divM_mul_cancel_left hI0 (qDen_pos c) (mul_pos (qDen_pos a) (qDen_pos b)),
      ← divM_mul_cancel_left hI0 (qDen_pos a) (mul_pos (qDen_pos b) (qDen_pos c)),
      show qDen b * (qDen a * qDen c) = qDen a * qDen b * qDen c by ring,
      show qDen c * (qDen a * qDen b) = qDen a * qDen b * qDen c by ring,
      show qDen a * (qDen b * qDen c) = qDen a * qDen b * qDen c by ring,
      ← mul_assoc (qDen b), mul_comm (qDen b) (ExpArith.exp2 k), mul_assoc (ExpArith.exp2 k),
      mul_absSub (qDen b), ← mul_assoc (qDen c), mul_comm (qDen c) (ExpArith.exp2 k),
      mul_assoc (ExpArith.exp2 k), mul_absSub (qDen c), ← mul_assoc (qDen a),
      mul_comm (qDen a) (ExpArith.exp2 k), mul_assoc (ExpArith.exp2 k), mul_absSub (qDen a)]
    refine divM_dyadic_triangle hI0 (mul_pos (mul_pos (qDen_pos a) (qDen_pos b)) (qDen_pos c)) ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : M.natCarrier) ≤ _)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using absSub_triangle
      (qNum a * qDen b * qDen c) (qNum b * qDen a * qDen c) (qNum c * qDen a * qDen b)

private theorem unitInterval_u_def {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (a b k : M.natCarrier) : (unitIntervalCSMS hRCA).u a b k =
    M.toNat (M.app (M.app (M.app (unitIntervalDistOp hRCA.1 hRCA.2.1) (M.ofNat a)) (M.ofNat b))
      (M.ofNat k)) := by rw [CodedCSMS.u_def]; rfl

theorem unitIntervalCSMS_u_eq {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (a b k : M.natCarrier) : (unitIntervalCSMS hRCA).u a b k =
    ExpArith.divM (ExpArith.exp2 k * (ExpArith.subM (qNum a * qDen b) (qNum b * qDen a) +
      ExpArith.subM (qNum b * qDen a) (qNum a * qDen b))) (qDen a * qDen b) := by
  rw [unitInterval_u_def, toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1
    hRCA.modelsRCA0.1.1]

theorem unitIntervalCSMS_inBase_iff {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {q : M.natCarrier} : (unitIntervalCSMS hRCA).InBase q ↔ qNum q ≤ qDen q := by
  simp only [CodedCSMS.inBase_iff, unitIntervalCSMS, M.evalNat1_def, CombTerm.compile_lam,
    CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
    app_opQNum hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
    app_opQDen hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1, eval_opLeInd_eq_one_iff]

/-- Canonical point in $[0, 1]$ representing rational code `q` (clamped to `0` if `q > 1`). -/
noncomputable def unitIntervalPointOfQ {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (q : M.natCarrier) : M.carrier (.base ⇒ .base) :=
  (unitIntervalCSMS hRCA).ofBase hRCA.1 hRCA.2.1 q
@[simp] theorem unitIntervalPointOfQ_def {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (q : M.natCarrier) :
    unitIntervalPointOfQ hRCA q = (unitIntervalCSMS hRCA).ofBase hRCA.1 hRCA.2.1 q := by rfl
theorem isPoint_unitIntervalPointOfQ {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (q : M.natCarrier) : (unitIntervalCSMS hRCA).IsPoint (unitIntervalPointOfQ hRCA q) :=
  (unitIntervalCSMS hRCA).isPoint_ofBase hRCA.1 hRCA.2.1 q

/-- The endpoint $0 \in [0, 1]$. -/
noncomputable def unitIntervalZero {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.carrier (.base ⇒ .base) := unitIntervalPointOfQ hRCA qZero
@[simp] theorem unitIntervalZero_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    unitIntervalZero hRCA = unitIntervalPointOfQ hRCA qZero := by rfl
theorem isPoint_unitIntervalZero {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (unitIntervalCSMS hRCA).IsPoint (unitIntervalZero hRCA) := isPoint_unitIntervalPointOfQ hRCA _

/-- The midpoint $1/2 \in [0, 1]$. -/
noncomputable def unitIntervalHalf {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.carrier (.base ⇒ .base) := unitIntervalPointOfQ hRCA (qMake 1 1)
@[simp] theorem unitIntervalHalf_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    unitIntervalHalf hRCA = unitIntervalPointOfQ hRCA (qMake 1 1) := by rfl
theorem isPoint_unitIntervalHalf {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (unitIntervalCSMS hRCA).IsPoint (unitIntervalHalf hRCA) := isPoint_unitIntervalPointOfQ hRCA _

/-- The endpoint $1 \in [0, 1]$. -/
noncomputable def unitIntervalOne {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.carrier (.base ⇒ .base) := unitIntervalPointOfQ hRCA (qMake 1 0)
@[simp] theorem unitIntervalOne_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    unitIntervalOne hRCA = unitIntervalPointOfQ hRCA (qMake 1 0) := by rfl
theorem isPoint_unitIntervalOne {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (unitIntervalCSMS hRCA).IsPoint (unitIntervalOne hRCA) := isPoint_unitIntervalPointOfQ hRCA _

theorem isCompact_unitIntervalCSMS {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (unitIntervalCSMS hRCA).IsCompact := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let X := unitIntervalCSMS hRCA
  let lenSeq : M.carrier (.base ⇒ .base) := (CombTerm.lam hC <|
    .app (.val (opExp2 hA)) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 5)))).compile
  let ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) := (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (X.ofBaseOp hC hA)) (.app (.app (.val (opMPair hC hA)) CombTerm.v1)
      (.app (.app (.val (opSub hC hA)) (.app (.val (opExp2 hA))
        (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 5))))) (.val (M.ofNat 1))))).compile
  have hpt (i j : M.natCarrier) : M.app (M.app ptNet (M.ofNat i)) (M.ofNat j) =
      X.ofBase hC hA (qMake i (ExpArith.subM (ExpArith.exp2 (j + 5)) 1)) := by
    simp only [ptNet, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1, app_opAdd, app_opExp2, app_opSub hC hA hQF,
      app_opMPair hC hA hQF, CodedCSMS.app_ofBaseOp, qMake_def]
  rw [CodedCSMS.isCompact_iff]
  refine ⟨lenSeq, ptNet, (CodedCSMS.isCompactWitness_iff _).mpr ⟨fun j i _ ↦ ?_, fun z hz j ↦ ?_⟩⟩
  · rw [hpt]; exact X.isPoint_ofBase hC hA _
  · have hlen : M.evalNat1 lenSeq j = ExpArith.exp2 (j + 5) := by
      simp only [lenSeq, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_here, app_opAdd]; rw [← M.evalNat1_def, evalNat1_opExp2]
    have hzpt := (CodedCSMS.isPoint_iff X).mp hz
    set q' := M.evalNat1 z ((j + 1) + 1); set D := ExpArith.exp2 (j + 5)
    set i := ExpArith.divM (qNum q' * D) (qDen q'); set r := ExpArith.modM (qNum q' * D) (qDen q')
    have hq' : qNum q' ≤ qDen q' := (unitIntervalCSMS_inBase_iff hRCA).mp (hzpt.1 ((j + 1) + 1))
    have hdiv := ExpArith.mul_divM_add_modM hI0 (qDen_pos q') (a := qNum q' * D)
    have hr : r < qDen q' := ExpArith.modM_lt hI0 (qDen_pos q')
    have hi_le : i ≤ D := by
      by_contra hlt
      have hbad : qDen q' * D < qNum q' * D := calc
        qDen q' * D < qDen q' * (D + 1) := by
          rw [mul_add, mul_one]; exact lt_add_of_pos_right _ (qDen_pos q')
        _ ≤ qDen q' * i :=
          mul_le_mul_of_nonneg_left (ExpArith.add_one_le_iff.mpr (not_le.mp hlt)) zero_le
        _ ≤ qDen q' * i + r := le_self_add
        _ = qNum q' * D := hdiv
      exact not_lt_of_ge (mul_le_mul_of_nonneg_right hq' zero_le) hbad
    refine ⟨i, hlen ▸ hi_le, ?_⟩; rw [hpt]; set gq := qMake i (ExpArith.subM D 1)
    have hgq_in : X.InBase gq := by
      rw [show X.InBase gq ↔ qNum gq ≤ qDen gq from unitIntervalCSMS_inBase_iff hRCA,
        qNum_qMake hI0, qDen_qMake hI0,
        ExpArith.subM_add_cancel (one_le_of_ne_zero (ne_of_gt (ExpArith.exp2_pos _)))]
      exact hi_le
    have h1 : X.DistLtPow2 (X.ofBase hC hA gq) (X.ofBase hC hA q') (j + 1) := by
      rw [CodedCSMS.distLtPow2_iff]; refine ⟨j + 2, ?_⟩
      have hd0 : X.dNum (X.ofBase hC hA gq) (X.ofBase hC hA q') (j + 2) = 0 := by
        rw [CodedCSMS.dNum_def, X.evalNat1_ofBase_of_inBase hC hA hgq_in,
          X.evalNat1_ofBase_of_inBase hC hA (hzpt.1 ((j + 1) + 1)), unitInterval_u_def,
          toNat_app_unitIntervalDistOp hC hA hQF hI0, qNum_qMake hI0, qDen_qMake hI0,
          ExpArith.subM_add_cancel (one_le_of_ne_zero (ne_of_gt (ExpArith.exp2_pos _)))]
        have hile : i * qDen q' ≤ qNum q' * D := by rw [← hdiv, mul_comm i _]; exact le_self_add
        rw [absSub_symm, absSub_eq_subM_of_le hile,
          (ExpArith.subM_eq_iff hile).mpr (by rw [mul_comm i (qDen q'), hdiv]),
          show j + 2 + 3 = j + 5 by ring,
          divM_mul_cancel_left hI0 (ExpArith.exp2_pos (j + 5)) (qDen_pos q')]
        exact (ExpArith.divM_eq_and_modM_eq (a := r) (b := qDen q') (q := 0) (r := r)
          (by ring) hr).1
      rw [hd0, zero_add, show j + 2 + 3 = (j + 1) + 4 by ring]
      exact mul_exp2_lt_exp2_add_four
        (by rw [show (15 : M.natCarrier) = 8 + 7 by ring]; exact le_self_add)
    exact X.distLtPow2_triangle (X.isPoint_ofBase hC hA gq) (X.isPoint_ofBase hC hA q') hz h1
      (X.distLtPow2_symm hz (X.isPoint_ofBase hC hA q')
        (X.distLtPow2_of_distLePow2_succ (X.distLePow2_ofBase_eval hC hA hz ((j + 1) + 1))))

private noncomputable def qHalf {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ :=
  qMake (qNum q) (ExpArith.subM (2 * qDen q) 1)

private theorem qNum_qHalf {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q : M₀) : qNum (qHalf q) = qNum q := qNum_qMake hI0 _ _

private theorem qDen_qHalf {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q : M₀) : qDen (qHalf q) = 2 * qDen q := by
  rw [qHalf, qDen_qMake hI0]
  exact ExpArith.subM_add_cancel
    (one_le_of_ne_zero (ne_of_gt (mul_pos ExpArith.two_pos (qDen_pos q))))

private noncomputable def opQHalf {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base) :=
  (CombTerm.lam hC <| .app (.app (.val (opMPair hC hA)) (.app (.val (opQNum hC hA)) .here))
    (.app (.app (.val (opSub hC hA)) (.app (.app (.val (opMul hA)) (.val (M.ofNat 2)))
      (.app (.val (opQDen hC hA)) .here))) (.val (M.ofNat 1)))).compile

/-- Internal halving contraction $x \mapsto x / 2$ on $[0, 1]$ in `M`. -/
noncomputable def halfUnitInterval {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opQHalf hC hA)) (.app CombTerm.v1 .here)).compile

theorem evalNat1_app_halfUnitInterval {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (x : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    M.evalNat1 (M.app (halfUnitInterval hC hA) x) k =
      qMake (qNum (M.evalNat1 x k)) (ExpArith.subM (2 * qDen (M.evalNat1 x k)) 1) := by
  simp only [halfUnitInterval, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app x (M.ofNat k))]
  simp only [opQHalf, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, app_opQNum hC hA hQF hI0, app_opQDen hC hA hQF hI0, app_opMul,
    app_opSub hC hA hQF, toNat_app_opMPair hC hA hQF, M.toNat_ofNat, ← M.evalNat1_def,
    ← qMake_def]

private theorem u_qHalf {M : TypeStructure} (hRCA : M.IsRCA0Omega) (q₁ q₂ k : M.natCarrier) :
    (unitIntervalCSMS hRCA).u (qHalf q₁) (qHalf q₂) k =
      ExpArith.divM ((unitIntervalCSMS hRCA).u q₁ q₂ k) 2 := by
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  rw [unitInterval_u_def, unitInterval_u_def,
    toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
    toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
    qNum_qHalf hI0, qNum_qHalf hI0, qDen_qHalf hI0, qDen_qHalf hI0,
    divM_divM_eq_divM_mul hI0 _ (mul_pos (qDen_pos q₁) (qDen_pos q₂)) ExpArith.two_pos,
    show (2 * qDen q₁) * (2 * qDen q₂) = 2 * (qDen q₁ * qDen q₂ * 2) by ring,
    show qNum q₁ * (2 * qDen q₂) = 2 * (qNum q₁ * qDen q₂) by ring,
    show qNum q₂ * (2 * qDen q₁) = 2 * (qNum q₂ * qDen q₁) by ring,
    ← mul_absSub, ← mul_assoc (ExpArith.exp2 k), mul_comm (ExpArith.exp2 k) 2, mul_assoc 2]
  exact divM_mul_cancel_left hI0 ExpArith.two_pos
    (mul_pos (mul_pos (qDen_pos q₁) (qDen_pos q₂)) ExpArith.two_pos)

theorem isPoint_halfUnitInterval {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {x : M.carrier (.base ⇒ .base)} (hx : (unitIntervalCSMS hRCA).IsPoint x) :
    (unitIntervalCSMS hRCA).IsPoint (M.app (halfUnitInterval hRCA.1 hRCA.2.1) x) := by
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  have hxpt := (CodedCSMS.isPoint_iff (unitIntervalCSMS hRCA)).mp hx
  rw [CodedCSMS.isPoint_iff]; refine ⟨fun k ↦ ?_, fun k m hkm ↦ ?_⟩
  · rw [unitIntervalCSMS_inBase_iff, evalNat1_app_halfUnitInterval hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
      ← qHalf, qNum_qHalf hI0, qDen_qHalf hI0]
    exact le_trans ((unitIntervalCSMS_inBase_iff hRCA).mp (hxpt.1 k))
      (by rw [two_mul]; exact le_self_add)
  · rw [CodedCSMS.baseDistLePow2_iff]; intro l
    rw [evalNat1_app_halfUnitInterval hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
      evalNat1_app_halfUnitInterval hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0, ← qHalf, ← qHalf, u_qHalf]
    exact le_trans (mul_le_mul_of_nonneg_right (ExpArith.divM_le hI0 ExpArith.two_pos) zero_le)
      ((CodedCSMS.baseDistLePow2_iff _).mp (hxpt.2 k m hkm) l)

theorem unitIntervalCSMS_distLtPow2_halfUnitInterval_iff {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) {x y : M.carrier (.base ⇒ .base)}
    (hx : (unitIntervalCSMS hRCA).IsPoint x) (hy : (unitIntervalCSMS hRCA).IsPoint y)
    (m : M.natCarrier) :
    (unitIntervalCSMS hRCA).DistLtPow2 (M.app (halfUnitInterval hRCA.1 hRCA.2.1) x)
      (M.app (halfUnitInterval hRCA.1 hRCA.2.1) y) (m + 1) ↔
      (unitIntervalCSMS hRCA).DistLtPow2 x y m := by
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  have hd_eq (k : M.natCarrier) :
      (unitIntervalCSMS hRCA).dNum (M.app (halfUnitInterval hRCA.1 hRCA.2.1) x)
        (M.app (halfUnitInterval hRCA.1 hRCA.2.1) y) k =
        ExpArith.divM ((unitIntervalCSMS hRCA).dNum x y k) 2 := by
    rw [CodedCSMS.dNum_def, evalNat1_app_halfUnitInterval hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
      evalNat1_app_halfUnitInterval hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0, ← qHalf, ← qHalf, u_qHalf,
      ← CodedCSMS.dNum_def]
  rw [CodedCSMS.distLtPow2_iff, CodedCSMS.distLtPow2_iff]; constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hd_eq] at hk; set d := (unitIntervalCSMS hRCA).dNum x y k
    have hm1 : ExpArith.modM d 2 ≤ 1 := ExpArith.lt_add_one_iff.mp (by
      rw [one_add_one_eq_two]; exact ExpArith.modM_lt hI0 ExpArith.two_pos)
    have hle : d + 8 ≤ 2 * (ExpArith.divM d 2 + 8) := by
      conv_lhs => rw [← ExpArith.mul_divM_add_modM hI0 ExpArith.two_pos (a := d), add_assoc]
      rw [mul_add]
      exact add_le_add le_rfl (le_trans (add_le_add hm1 le_rfl) (by
        rw [show (1 : M.natCarrier) + 8 = 9 by ring, show (2 : M.natCarrier) * 8 = 9 + 7 by ring]
        exact le_self_add))
    calc (d + 8) * ExpArith.exp2 m
        ≤ (2 * (ExpArith.divM d 2 + 8)) * ExpArith.exp2 m :=
          mul_le_mul_of_nonneg_right hle zero_le
      _ = (ExpArith.divM d 2 + 8) * ExpArith.exp2 (m + 1) := by
          rw [ExpArith.exp2_succ_eq_two_mul]; ring
      _ < ExpArith.exp2 (k + 3) := hk
  · rintro ⟨k, hk⟩; set L := k + m + 5; refine ⟨L, ?_⟩; rw [hd_eq]
    set dL := (unitIntervalCSMS hRCA).dNum x y L; set dk := (unitIntervalCSMS hRCA).dNum x y k
    have hc := ((unitIntervalCSMS hRCA).dNum_cauchy hx hy (m := L)
      (by dsimp [L]; exact le_trans (le_self_add : k ≤ k + m) le_self_add)).2
    have h16lt : 16 * ExpArith.exp2 m * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := by
      rw [mul_assoc, ← ExpArith.exp2_add, show L + 3 = (m + (k + 3)) + 5 by dsimp [L]; ring]
      exact mul_exp2_lt_exp2_add_five
        (by rw [show (31 : M.natCarrier) = 16 + 15 by ring]; exact le_self_add)
    refine lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k + 3)) ?_
    calc (ExpArith.divM dL 2 + 8) * ExpArith.exp2 (m + 1) * ExpArith.exp2 (k + 3)
        = (2 * ExpArith.divM dL 2 + 16) * ExpArith.exp2 m * ExpArith.exp2 (k + 3) := by
            rw [ExpArith.exp2_succ_eq_two_mul]; ring
      _ ≤ (dL + 16) * ExpArith.exp2 m * ExpArith.exp2 (k + 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (add_le_add_left (mul_divM_le hI0 dL ExpArith.two_pos) 16) zero_le) zero_le
      _ = dL * ExpArith.exp2 (k + 3) * ExpArith.exp2 m +
            16 * ExpArith.exp2 m * ExpArith.exp2 (k + 3) := by ring
      _ < ((dk + 8) * ExpArith.exp2 (L + 3)) * ExpArith.exp2 m + ExpArith.exp2 (L + 3) :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hc zero_le) h16lt
      _ = ((dk + 8) * ExpArith.exp2 m + 1) * ExpArith.exp2 (L + 3) := by ring
      _ ≤ ExpArith.exp2 (k + 3) * ExpArith.exp2 (L + 3) :=
          mul_le_mul_of_nonneg_right (ExpArith.add_one_le_iff.mpr hk) zero_le
      _ = ExpArith.exp2 (L + 3) * ExpArith.exp2 (k + 3) := by ring

theorem unitIntervalCSMS_distLtPow2_halfUnitInterval {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {x y : M.carrier (.base ⇒ .base)} (hx : (unitIntervalCSMS hRCA).IsPoint x)
    (hy : (unitIntervalCSMS hRCA).IsPoint y) {m : M.natCarrier}
    (h : (unitIntervalCSMS hRCA).DistLtPow2 x y m) :
    (unitIntervalCSMS hRCA).DistLtPow2 (M.app (halfUnitInterval hRCA.1 hRCA.2.1) x)
      (M.app (halfUnitInterval hRCA.1 hRCA.2.1) y) m :=
  (unitIntervalCSMS hRCA).distLtPow2_mono le_self_add
    ((unitIntervalCSMS_distLtPow2_halfUnitInterval_iff hRCA hx hy m).mpr h)

theorem unitIntervalCSMS_pointEq_halfUnitInterval_iff {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) {x y : M.carrier (.base ⇒ .base)}
    (hx : (unitIntervalCSMS hRCA).IsPoint x) (hy : (unitIntervalCSMS hRCA).IsPoint y) :
    (unitIntervalCSMS hRCA).PointEq (M.app (halfUnitInterval hRCA.1 hRCA.2.1) x)
      (M.app (halfUnitInterval hRCA.1 hRCA.2.1) y) ↔ (unitIntervalCSMS hRCA).PointEq x y := by
  rw [CodedCSMS.pointEq_iff, CodedCSMS.pointEq_iff]
  exact ⟨fun h m ↦ (unitIntervalCSMS_distLtPow2_halfUnitInterval_iff hRCA hx hy m).mp (h (m + 1)),
    fun h m ↦ unitIntervalCSMS_distLtPow2_halfUnitInterval hRCA hx hy (h m)⟩

theorem not_pointEq_halfUnitInterval_unitIntervalOne {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {x : M.carrier (.base ⇒ .base)} (hx : (unitIntervalCSMS hRCA).IsPoint x) :
    ¬ (unitIntervalCSMS hRCA).PointEq (M.app (halfUnitInterval hRCA.1 hRCA.2.1) x)
      (unitIntervalOne hRCA) := by
  intro hpeq
  obtain ⟨k, hk⟩ := (CodedCSMS.distLtPow2_iff _).mp (((CodedCSMS.pointEq_iff _).mp hpeq) 1)
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  set q := M.evalNat1 x (k + 3)
  have hq : qNum q ≤ qDen q :=
    (unitIntervalCSMS_inBase_iff hRCA).mp (((CodedCSMS.isPoint_iff _).mp hx).1 (k + 3))
  have h1_in : (unitIntervalCSMS hRCA).InBase (qMake 1 0) := by
    rw [unitIntervalCSMS_inBase_iff, qNum_qMake hI0, qDen_qMake hI0, zero_add]
  have hd : ExpArith.exp2 (k + 2) ≤ (unitIntervalCSMS hRCA).dNum
      (M.app (halfUnitInterval hRCA.1 hRCA.2.1) x) (unitIntervalOne hRCA) k := by
    rw [CodedCSMS.dNum_def, evalNat1_app_halfUnitInterval hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
      ← qHalf, unitIntervalOne_def, unitIntervalPointOfQ_def,
      (unitIntervalCSMS hRCA).evalNat1_ofBase_of_inBase hRCA.1 hRCA.2.1 h1_in, unitInterval_u_def,
      toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0, qNum_qHalf hI0, qDen_qHalf hI0,
      qNum_qMake hI0, qDen_qMake hI0, zero_add, mul_one, one_mul]
    have h2q : qNum q ≤ 2 * qDen q := le_trans hq (by rw [two_mul]; exact le_self_add)
    rw [absSub_symm, absSub_eq_subM_of_le h2q, show 2 * qDen q * 1 = 2 * qDen q by ring]
    have hsub : qDen q ≤ ExpArith.subM (2 * qDen q) (qNum q) := not_lt.mp fun hlt ↦ by
      have h1 := add_lt_add_right hlt (qNum q)
      rw [add_comm (qNum q) _, ExpArith.subM_add_cancel h2q] at h1
      exact not_le_of_gt h1 (by rw [two_mul]; exact add_le_add_left hq _)
    have heq : ExpArith.exp2 (k + 2) =
        ExpArith.divM (ExpArith.exp2 (k + 3) * qDen q) (2 * qDen q) :=
      (ExpArith.divM_eq_and_modM_eq (q := ExpArith.exp2 (k + 2)) (r := 0) (by
        rw [show k + 3 = (k + 2) + 1 by ring, ExpArith.exp2_succ_eq_two_mul]; ring)
        (mul_pos ExpArith.two_pos (qDen_pos q))).1.symm
    exact heq ▸ divM_mono_left hI0 (mul_pos ExpArith.two_pos (qDen_pos q))
      (mul_le_mul_of_nonneg_left hsub zero_le)
  exact not_lt_of_ge (by
    rw [show k + 3 = (k + 2) + 1 by ring, ExpArith.exp2_succ_eq_two_mul,
      ExpArith.exp2_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans hd le_self_add) zero_le) hk

end UnitInterval

/-! ### 3. Real Line $\mathbb{R}$ and Inclusion $[0, 1] \hookrightarrow \mathbb{R}$ -/

section RealLine

/-- Positive numerator part `mUnpair1 r` of a signed rational code `r ∈ M₀`. -/
noncomputable def sNumPos {M₀ : Type*} [ExpArith M₀] (r : M₀) : M₀ := ExpArith.mUnpair1 r
theorem sNumPos_def {M₀ : Type*} [ExpArith M₀] (r : M₀) : sNumPos r = ExpArith.mUnpair1 r := by rfl

/-- Negative numerator part `mUnpair1 (mUnpair2 r)` of a signed rational code `r ∈ M₀`. -/
noncomputable def sNumNeg {M₀ : Type*} [ExpArith M₀] (r : M₀) : M₀ :=
  ExpArith.mUnpair1 (ExpArith.mUnpair2 r)
theorem sNumNeg_def {M₀ : Type*} [ExpArith M₀] (r : M₀) :
    sNumNeg r = ExpArith.mUnpair1 (ExpArith.mUnpair2 r) := by rfl

/-- Positive denominator `mUnpair2 (mUnpair2 r) + 1` of a signed rational code `r ∈ M₀`. -/
noncomputable def sDen {M₀ : Type*} [ExpArith M₀] (r : M₀) : M₀ :=
  ExpArith.mUnpair2 (ExpArith.mUnpair2 r) + 1
theorem sDen_def {M₀ : Type*} [ExpArith M₀] (r : M₀) :
    sDen r = ExpArith.mUnpair2 (ExpArith.mUnpair2 r) + 1 := by rfl
theorem sDen_pos {M₀ : Type*} [ExpArith M₀] (r : M₀) : 0 < sDen r :=
  lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)

/-- Encodes the signed rational `(numPos - numNeg) / (denPred + 1)`. -/
noncomputable def sMake {M₀ : Type*} [ExpArith M₀] (numPos numNeg denPred : M₀) : M₀ :=
  ExpArith.mPair numPos (ExpArith.mPair numNeg denPred)
theorem sMake_def {M₀ : Type*} [ExpArith M₀] (numPos numNeg denPred : M₀) :
    sMake numPos numNeg denPred = ExpArith.mPair numPos (ExpArith.mPair numNeg denPred) := by rfl
theorem sNumPos_sMake {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (p m d : M₀) : sNumPos (sMake p m d) = p := ExpArith.mUnpair1_mPair hI0 _ _
theorem sNumNeg_sMake {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (p m d : M₀) : sNumNeg (sMake p m d) = m := by
  rw [sNumNeg_def, sMake_def, ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair1_mPair hI0]
theorem sDen_sMake {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)} (hI0 : ModelsISigma 0 M₀ 𝒮)
    (p m d : M₀) : sDen (sMake p m d) = d + 1 := by
  rw [sDen_def, sMake_def, ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0]

/-- Canonical signed rational code for `0`. -/
noncomputable def sZero {M₀ : Type*} [ExpArith M₀] : M₀ := sMake 0 0 0
@[simp] theorem sZero_def {M₀ : Type*} [ExpArith M₀] : (sZero : M₀) = sMake 0 0 0 := by rfl
/-- Canonical signed rational code for `1`. -/
noncomputable def sOne {M₀ : Type*} [ExpArith M₀] : M₀ := sMake 1 0 0
@[simp] theorem sOne_def {M₀ : Type*} [ExpArith M₀] : (sOne : M₀) = sMake 1 0 0 := by rfl
/-- Canonical signed rational code for `-1`. -/
noncomputable def sNegOne {M₀ : Type*} [ExpArith M₀] : M₀ := sMake 0 1 0
@[simp] theorem sNegOne_def {M₀ : Type*} [ExpArith M₀] : (sNegOne : M₀) = sMake 0 1 0 := by rfl

private noncomputable def opSNumNeg {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base) :=
  (CombTerm.lam hC <|
    .app (.val (opMUnpair1 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)).compile
private noncomputable def opSDen {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base) :=
  (CombTerm.lam hC <| .app (.app (.val (opAdd hA))
    (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)))
    (.val (M.ofNat 1))).compile
private theorem app_opSNumNeg {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (r : M.natCarrier) : M.app (opSNumNeg hC hA) (M.ofNat r) = M.ofNat (sNumNeg r) := by
  simp only [opSNumNeg, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0, sNumNeg_def]
private theorem app_opSDen {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (r : M.natCarrier) : M.app (opSDen hC hA) (M.ofNat r) = M.ofNat (sDen r) := by
  simp only [opSDen, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, app_opMUnpair2 hC hA hQF hI0, app_opAdd, sDen_def]
private noncomputable def realDistOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let p₁ : CombTerm M [.base, .base, .base] .base := .app (.val (opMUnpair1 hC hA)) CombTerm.v2
  let m₁ : CombTerm M [.base, .base, .base] .base := .app (.val (opSNumNeg hC hA)) CombTerm.v2
  let d₁ : CombTerm M [.base, .base, .base] .base := .app (.val (opSDen hC hA)) CombTerm.v2
  let p₂ : CombTerm M [.base, .base, .base] .base := .app (.val (opMUnpair1 hC hA)) CombTerm.v1
  let m₂ : CombTerm M [.base, .base, .base] .base := .app (.val (opSNumNeg hC hA)) CombTerm.v1
  let d₂ : CombTerm M [.base, .base, .base] .base := .app (.val (opSDen hC hA)) CombTerm.v1
  let lhs := .app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA)) p₁) d₂))
    (.app (.app (.val (opMul hA)) m₂) d₁)
  let rhs := .app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA)) p₂) d₁))
    (.app (.app (.val (opMul hA)) m₁) d₂)
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| .app (.app (.val (opDivM hC hA))
    (.app (.app (.val (opMul hA)) (.app (.val (opExp2 hA)) .here))
      (.app (.app (.val (opAbsSub hC hA)) lhs) rhs)))
    (.app (.app (.val (opMul hA)) d₁) d₂)).compile
private theorem toNat_app_realDistOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (a b k : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (realDistOp hC hA) (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) =
      ExpArith.divM (ExpArith.exp2 k *
        (ExpArith.subM (sNumPos a * sDen b + sNumNeg b * sDen a)
            (sNumPos b * sDen a + sNumNeg a * sDen b) +
          ExpArith.subM (sNumPos b * sDen a + sNumNeg a * sDen b)
            (sNumPos a * sDen b + sNumNeg b * sDen a))) (sDen a * sDen b) := by
  simp only [realDistOp, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, app_opMUnpair1 hC hA hQF hI0,
    app_opSNumNeg hC hA hQF hI0, app_opSDen hC hA hQF hI0, app_opMul, app_opAdd, app_opExp2]
  rw [← M.ofNat_toNat (M.app (M.app (opAbsSub hC hA) _) _), toNat_app_opAbsSub hC hA hQF,
    app_opMul, toNat_app_opDivM hC hA hQF hI0 (mul_pos (sDen_pos a) (sDen_pos b))]
  simp only [← sNumPos_def]

/-- Canonical coded real line $\mathbb{R}$ over `M` (Simpson II.5 / III.2) with dense base of
all signed rational codes `r ∈ M₀`. -/
noncomputable def realCSMS {M : TypeStructure} (hRCA : M.IsRCA0Omega) : CodedCSMS M where
  memBase := (CombTerm.lam hRCA.1 (.val (M.ofNat 1))).compile
  basePt := sZero
  memBase_basePt := by
    simp only [M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_val, M.toNat_ofNat]
  distApprox := realDistOp hRCA.1 hRCA.2.1
  dist_self a k _ := by
    rw [toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      absSub_self, mul_zero, divM_zero_left (mul_pos (sDen_pos a) (sDen_pos a))]
  dist_symm a b k _ _ := by
    rw [toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      absSub_symm, mul_comm (sDen a) (sDen b)]
  dist_cauchy a b k m _ _ := by
    rw [toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1,
      mul_comm (ExpArith.exp2 k), mul_comm (ExpArith.exp2 m)]
    exact divM_dyadic_cauchy hRCA.modelsRCA0.1.1 _ _ k m (mul_pos (sDen_pos a) (sDen_pos b))
  dist_triangle a b c k _ _ _ := by
    have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
    simp only [toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0]
    rw [← divM_mul_cancel_left hI0 (sDen_pos b) (mul_pos (sDen_pos a) (sDen_pos c)),
      ← divM_mul_cancel_left hI0 (sDen_pos c) (mul_pos (sDen_pos a) (sDen_pos b)),
      ← divM_mul_cancel_left hI0 (sDen_pos a) (mul_pos (sDen_pos b) (sDen_pos c))]
    set Pa := sNumPos a * sDen b * sDen c; set Na := sNumNeg a * sDen b * sDen c
    set Pb := sNumPos b * sDen a * sDen c; set Nb := sNumNeg b * sDen a * sDen c
    set Pc := sNumPos c * sDen a * sDen b; set Nc := sNumNeg c * sDen a * sDen b
    rw [show sDen b * (sDen a * sDen c) = sDen a * sDen b * sDen c by ring,
      show sDen c * (sDen a * sDen b) = sDen a * sDen b * sDen c by ring,
      show sDen a * (sDen b * sDen c) = sDen a * sDen b * sDen c by ring,
      ← mul_assoc (sDen b), mul_comm (sDen b) (ExpArith.exp2 k), mul_assoc (ExpArith.exp2 k),
      mul_absSub (sDen b), ← mul_assoc (sDen c), mul_comm (sDen c) (ExpArith.exp2 k),
      mul_assoc (ExpArith.exp2 k), mul_absSub (sDen c), ← mul_assoc (sDen a),
      mul_comm (sDen a) (ExpArith.exp2 k), mul_assoc (ExpArith.exp2 k), mul_absSub (sDen a)]
    refine divM_dyadic_triangle hI0 (mul_pos (mul_pos (sDen_pos a) (sDen_pos b)) (sDen_pos c)) ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : M.natCarrier) ≤ _)
    have htri := absSub_triangle (Pa + Nb + Nc) (Pb + Na + Nc) (Pc + Na + Nb)
    rw [show sDen b * (sNumPos a * sDen c + sNumNeg c * sDen a) = Pa + Nc by dsimp [Pa, Nc]; ring,
      show sDen b * (sNumPos c * sDen a + sNumNeg a * sDen c) = Pc + Na by dsimp [Pc, Na]; ring,
      show sDen c * (sNumPos a * sDen b + sNumNeg b * sDen a) = Pa + Nb by dsimp [Pa, Nb]; ring,
      show sDen c * (sNumPos b * sDen a + sNumNeg a * sDen b) = Pb + Na by dsimp [Pb, Na]; ring,
      show sDen a * (sNumPos b * sDen c + sNumNeg c * sDen b) = Pb + Nc by dsimp [Pb, Nc]; ring,
      show sDen a * (sNumPos c * sDen b + sNumNeg b * sDen c) = Pc + Nb by dsimp [Pc, Nb]; ring,
      ← absSub_add_cancel_right (Pa + Nc) (Pc + Na) Nb,
      ← absSub_add_cancel_right (Pa + Nb) (Pb + Na) Nc,
      ← absSub_add_cancel_right (Pb + Nc) (Pc + Nb) Na,
      show Pa + Nc + Nb = Pa + Nb + Nc by ring, show Pb + Nc + Na = Pb + Na + Nc by ring,
      show Pc + Nb + Na = Pc + Na + Nb by ring]
    exact htri

private theorem real_u_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) (a b k : M.natCarrier) :
    (realCSMS hRCA).u a b k = M.toNat (M.app (M.app (M.app (realDistOp hRCA.1 hRCA.2.1)
      (M.ofNat a)) (M.ofNat b)) (M.ofNat k)) := by rw [CodedCSMS.u_def]; rfl

theorem realCSMS_u_eq {M : TypeStructure} (hRCA : M.IsRCA0Omega) (a b k : M.natCarrier) :
    (realCSMS hRCA).u a b k = ExpArith.divM (ExpArith.exp2 k *
      (ExpArith.subM (sNumPos a * sDen b + sNumNeg b * sDen a)
          (sNumPos b * sDen a + sNumNeg a * sDen b) +
        ExpArith.subM (sNumPos b * sDen a + sNumNeg a * sDen b)
          (sNumPos a * sDen b + sNumNeg b * sDen a))) (sDen a * sDen b) := by
  rw [real_u_def, toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hRCA.modelsRCA0.1.1]

theorem realCSMS_inBase {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (r : M.natCarrier) : (realCSMS hRCA).InBase r := by
  simp only [CodedCSMS.inBase_iff, realCSMS, M.evalNat1_def, CombTerm.compile_lam,
    CombTerm.eval_val, M.toNat_ofNat]

/-- Canonical point in `realCSMS` representing signed rational code `r`. -/
noncomputable def realPointOfS {M : TypeStructure} (hRCA : M.IsRCA0Omega) (r : M.natCarrier) :
    M.carrier (.base ⇒ .base) := (realCSMS hRCA).ofBase hRCA.1 hRCA.2.1 r
@[simp] theorem realPointOfS_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) (r : M.natCarrier) :
    realPointOfS hRCA r = (realCSMS hRCA).ofBase hRCA.1 hRCA.2.1 r := by rfl
theorem isPoint_realPointOfS {M : TypeStructure} (hRCA : M.IsRCA0Omega) (r : M.natCarrier) :
    (realCSMS hRCA).IsPoint (realPointOfS hRCA r) :=
  (realCSMS hRCA).isPoint_ofBase hRCA.1 hRCA.2.1 r

/-- Canonical real point `0 ∈ ℝ`. -/
noncomputable def realZero {M : TypeStructure} (hRCA : M.IsRCA0Omega) : M.carrier (.base ⇒ .base) :=
  realPointOfS hRCA sZero
@[simp] theorem realZero_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    realZero hRCA = realPointOfS hRCA sZero := by rfl
theorem isPoint_realZero {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (realCSMS hRCA).IsPoint (realZero hRCA) := isPoint_realPointOfS hRCA sZero

/-- Canonical real point `1 ∈ ℝ`. -/
noncomputable def realOne {M : TypeStructure} (hRCA : M.IsRCA0Omega) : M.carrier (.base ⇒ .base) :=
  realPointOfS hRCA sOne
@[simp] theorem realOne_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    realOne hRCA = realPointOfS hRCA sOne := by rfl
theorem isPoint_realOne {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (realCSMS hRCA).IsPoint (realOne hRCA) := isPoint_realPointOfS hRCA sOne

/-- Canonical real point `-1 ∈ ℝ`. -/
noncomputable def realNegOne {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.carrier (.base ⇒ .base) := realPointOfS hRCA sNegOne
@[simp] theorem realNegOne_def {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    realNegOne hRCA = realPointOfS hRCA sNegOne := by rfl
theorem isPoint_realNegOne {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    (realCSMS hRCA).IsPoint (realNegOne hRCA) := isPoint_realPointOfS hRCA sNegOne

private noncomputable def opQToS {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base) :=
  (CombTerm.lam hC <| .app (.app (.val (opMPair hC hA)) (.app (.val (opMUnpair1 hC hA)) .here))
    (.app (.app (.val (opMPair hC hA)) (.val (M.ofNat 0)))
      (.app (.val (opMUnpair2 hC hA)) .here))).compile

/-- Internal isometric inclusion $[0, 1] \hookrightarrow \mathbb{R}$ mapping nonnegative rational
codes `q` to `sMake (qNum q) 0 (mUnpair2 q)`. -/
noncomputable def embedUnitIntervalToReal {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opQToS hC hA)) (.app CombTerm.v1 .here)).compile
theorem evalNat1_app_embedUnitIntervalToReal {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (x : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    M.evalNat1 (M.app (embedUnitIntervalToReal hC hA) x) k =
      sMake (qNum (M.evalNat1 x k)) 0 (ExpArith.mUnpair2 (M.evalNat1 x k)) := by
  simp only [embedUnitIntervalToReal, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app x (M.ofNat k))]
  simp only [opQToS, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0,
    app_opMPair hC hA hQF, M.toNat_ofNat, ← M.evalNat1_def, ← qNum_def, ← sMake_def]
private theorem u_sMake_q {M : TypeStructure} (hRCA : M.IsRCA0Omega) (q₁ q₂ k : M.natCarrier) :
    (realCSMS hRCA).u (sMake (qNum q₁) 0 (ExpArith.mUnpair2 q₁))
        (sMake (qNum q₂) 0 (ExpArith.mUnpair2 q₂)) k = (unitIntervalCSMS hRCA).u q₁ q₂ k := by
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  rw [real_u_def, unitInterval_u_def, toNat_app_realDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
    toNat_app_unitIntervalDistOp hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0, sNumPos_sMake hI0,
    sNumPos_sMake hI0, sNumNeg_sMake hI0, sNumNeg_sMake hI0, sDen_sMake hI0, sDen_sMake hI0,
    ← qDen_def, ← qDen_def, zero_mul, add_zero, zero_mul, add_zero]
private theorem dNum_embedUnitIntervalToReal {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (x y : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    (realCSMS hRCA).dNum (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) x)
      (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) y) k =
      (unitIntervalCSMS hRCA).dNum x y k := by
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  rw [CodedCSMS.dNum_def, evalNat1_app_embedUnitIntervalToReal hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
    evalNat1_app_embedUnitIntervalToReal hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0, u_sMake_q,
    ← CodedCSMS.dNum_def]
theorem isPoint_embedUnitIntervalToReal {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {x : M.carrier (.base ⇒ .base)} (hx : (unitIntervalCSMS hRCA).IsPoint x) :
    (realCSMS hRCA).IsPoint (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) x) := by
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  have hxpt := (CodedCSMS.isPoint_iff (unitIntervalCSMS hRCA)).mp hx
  rw [CodedCSMS.isPoint_iff]; refine ⟨fun k ↦ realCSMS_inBase hRCA _, fun k m hkm ↦ ?_⟩
  rw [CodedCSMS.baseDistLePow2_iff]; intro l
  rw [evalNat1_app_embedUnitIntervalToReal hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0,
    evalNat1_app_embedUnitIntervalToReal hRCA.1 hRCA.2.1 hRCA.2.2.1 hI0, u_sMake_q]
  exact (CodedCSMS.baseDistLePow2_iff _).mp (hxpt.2 k m hkm) l
theorem realCSMS_distLtPow2_embedUnitIntervalToReal_iff {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    (realCSMS hRCA).DistLtPow2 (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) x)
      (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) y) m ↔
      (unitIntervalCSMS hRCA).DistLtPow2 x y m := by
  simp only [CodedCSMS.distLtPow2_iff, dNum_embedUnitIntervalToReal]
theorem realCSMS_distGtPow2_embedUnitIntervalToReal_iff {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    (realCSMS hRCA).DistGtPow2 (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) x)
      (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) y) m ↔
      (unitIntervalCSMS hRCA).DistGtPow2 x y m := by
  simp only [CodedCSMS.distGtPow2_iff, dNum_embedUnitIntervalToReal]
theorem realCSMS_distLePow2_embedUnitIntervalToReal_iff {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (x y : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    (realCSMS hRCA).DistLePow2 (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) x)
      (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) y) m ↔
      (unitIntervalCSMS hRCA).DistLePow2 x y m := by
  simp only [CodedCSMS.distLePow2_iff, realCSMS_distGtPow2_embedUnitIntervalToReal_iff]
theorem realCSMS_pointEq_embedUnitIntervalToReal_iff {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (x y : M.carrier (.base ⇒ .base)) :
    (realCSMS hRCA).PointEq (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) x)
      (M.app (embedUnitIntervalToReal hRCA.1 hRCA.2.1) y) ↔
      (unitIntervalCSMS hRCA).PointEq x y := by
  simp only [CodedCSMS.pointEq_iff, realCSMS_distLtPow2_embedUnitIntervalToReal_iff]

end RealLine

end TypeStructure
