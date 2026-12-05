module

public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.SteinbergTransvections
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.EquivariantSpineHomology

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Well-Rounded Spine and Integral Homology of Arithmetic Linear Groups `SL(n, ℤ)`

Explicit construction of the 1-dimensional Well-Rounded / Bass–Serre spine tree for `SL(2, ℤ)` with
stabilizers `C₄`, `C₆`, and `C₂ = {±I₂}`, unconditional all-degree integral homology and cohomology
finiteness for `SL(n, ℤ)` (`n ≤ 2`), Wall–Serre orbifold Euler characteristic `-1/12`, the explicit
abelianization `SL(2, ℤ)ᵃᵇ ≃* Multiplicative (ZMod 12)` (`|H₁(SL(2, ℤ); ℤ)| = 12`), and the
sharpness counterexample `Multiplicative (ℕ →₀ ZMod 2)` showing cocompactness is essential.

## Main declarations

* Finite stabilizer subgroups and indices in `SL(2, ℤ)`:
  `sl2C2`, `sl2C4`, `sl2C6`, `sl2C2_le_sl2C4`, `sl2C2_le_sl2C6`, `card_sl2C2`, `card_sl2C4`,
  `card_sl2C6`, `relIndex_sl2C2_sl2C4`, `relIndex_sl2C2_sl2C6`.
* Well-rounded spine tree and all-degree homological finiteness for `SL(n, ℤ)` (`n ≤ 2`):
  `sl2Spine_shortExact`, `sl2WellRoundedSpine`, `sl2WellRoundedSpine_m₀`, `sl2WellRoundedSpine_m₁`,
  `orbifoldEulerChar_sl2WellRoundedSpine`, `slLeTwoFiniteSpine`, `slLeTwoFiniteSpine_zero`,
  `slLeTwoFiniteSpine_two`, `nonempty_equivariantFiniteSpine_sl_le_two`,
  `module_finite_groupHomology_sl_le_two`, `module_finite_groupCohomology_sl_le_two`,
  `module_finite_integralGroupCohomology_sl_le_two`.
* Explicit abelianization of `SL(2, ℤ)` and non-cocompact sharpness counterexample:
  `exists_sl2AbelianizationHom`, `sl2AbelianizationMulEquiv`, `sl2AbelianizationMulEquiv_mk_T`,
  `sl2AbelianizationMulEquiv_mk_S`, `card_abelianization_sl2`, `card_groupHomology_one_sl2`,
  `not_module_finite_groupHomology_one_infElemTwoGroup`.
-/

@[expose] public section

noncomputable section

open CategoryTheory ShortComplex Rep Representation
open scoped MatrixGroups
open Algebra.ArithmeticGroups.SteinbergTransvections
open Algebra.ArithmeticGroups.EquivariantSpineHomology

namespace Algebra.ArithmeticGroups.ArithmeticGroupHomology

/-! ### Section 1: Finite Stabilizers and Well-Rounded Spine Tree for `SL(2, ℤ)` -/

section Sl2WellRoundedSpine

/-- Central subgroup `C₂ = {±I₂}` of order `2` in `SL(2, ℤ)` (edge stabilizer of the spine). -/
def sl2C2 : Subgroup SL(2, ℤ) := Subgroup.zpowers (-1 : SL(2, ℤ))

/-- Cyclic subgroup `C₄ = ⟨S⟩` of order `4` in `SL(2, ℤ)` (square-lattice vertex stabilizer). -/
def sl2C4 : Subgroup SL(2, ℤ) := Subgroup.zpowers ModularGroup.S

/-- Cyclic subgroup `C₆ = ⟨S * T⟩` of order `6` in `SL(2, ℤ)` (hexagonal vertex stabilizer). -/
def sl2C6 : Subgroup SL(2, ℤ) := Subgroup.zpowers (ModularGroup.S * ModularGroup.T)

private lemma exists_fin_pow_eq_of_mem_zpowers {G : Type} [Group G] {g : G} (m : ℕ) [NeZero m]
    (hpow : g ^ m = 1) {x : G} (hx : x ∈ Subgroup.zpowers g) :
    ∃ k : Fin m, g ^ (k : ℕ) = x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hnonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm0
  have hlt : k % (m : ℤ) < m := Int.emod_lt_of_pos k (Nat.cast_pos.2 (Nat.pos_of_neZero m))
  let r : ℕ := (k % (m : ℤ)).toNat
  have hr : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨⟨r, by omega⟩, ?_⟩
  rw [← zpow_natCast, hr]
  conv_rhs => rw [← Int.mul_ediv_add_emod k m]
  rw [zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul]

private lemma zpowers_equiv_fin {G : Type} [Group G] (g : G) (m : ℕ) [NeZero m]
    (hpow : g ^ m = 1) (hinj : ∀ i j : Fin m, g ^ (i : ℕ) = g ^ (j : ℕ) → i = j) :
    Nonempty (Fin m ≃ Subgroup.zpowers g) := by
  refine ⟨Equiv.ofBijective (fun i ↦ ⟨g ^ (i : ℕ), Subgroup.npow_mem_zpowers g i⟩) ⟨?_, ?_⟩⟩
  · exact fun i j hij ↦ hinj i j (congrArg Subtype.val hij)
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := exists_fin_pow_eq_of_mem_zpowers m hpow hx
    exact ⟨k, Subtype.ext hk⟩

private lemma sl2C2_equiv_fin2 : Nonempty (Fin 2 ≃ sl2C2) :=
  zpowers_equiv_fin (-1 : SL(2, ℤ)) 2 (by decide) (by decide)

private lemma sl2C4_equiv_fin4 : Nonempty (Fin 4 ≃ sl2C4) :=
  zpowers_equiv_fin ModularGroup.S 4 (by decide) (by decide)

private lemma sl2C6_equiv_fin6 : Nonempty (Fin 6 ≃ sl2C6) :=
  zpowers_equiv_fin (ModularGroup.S * ModularGroup.T) 6 (by decide) (by decide)

local instance instFiniteSl2C2 : Finite sl2C2 := Finite.of_equiv (Fin 2) sl2C2_equiv_fin2.some

local instance instFiniteSl2C4 : Finite sl2C4 := Finite.of_equiv (Fin 4) sl2C4_equiv_fin4.some

local instance instFiniteSl2C6 : Finite sl2C6 := Finite.of_equiv (Fin 6) sl2C6_equiv_fin6.some

/-- Inclusion `C₂ ≤ C₄` in `SL(2, ℤ)` since `S² = -I₂`. -/
theorem sl2C2_le_sl2C4 : sl2C2 ≤ sl2C4 := by
  have hS2 : ModularGroup.S ^ 2 = (-1 : SL(2, ℤ)) := by decide
  exact Subgroup.zpowers_le.2 (hS2 ▸ Subgroup.npow_mem_zpowers ModularGroup.S 2)

/-- Inclusion `C₂ ≤ C₆` in `SL(2, ℤ)` since `(S * T)³ = -I₂`. -/
theorem sl2C2_le_sl2C6 : sl2C2 ≤ sl2C6 := by
  have hR3 : (ModularGroup.S * ModularGroup.T) ^ 3 = (-1 : SL(2, ℤ)) := by decide
  exact Subgroup.zpowers_le.2 (hR3 ▸ Subgroup.npow_mem_zpowers (ModularGroup.S * ModularGroup.T) 3)

/-- Order of the edge stabilizer `sl2C2 = {±I₂}` is `2`. -/
@[scoped simp]
theorem card_sl2C2 : Nat.card sl2C2 = 2 := by
  simpa using (Nat.card_congr sl2C2_equiv_fin2.some).symm

/-- Order of the vertex stabilizer `sl2C4 = ⟨S⟩` is `4`. -/
@[scoped simp]
theorem card_sl2C4 : Nat.card sl2C4 = 4 := by
  simpa using (Nat.card_congr sl2C4_equiv_fin4.some).symm

/-- Order of the vertex stabilizer `sl2C6 = ⟨S * T⟩` is `6`. -/
@[scoped simp]
theorem card_sl2C6 : Nat.card sl2C6 = 6 := by
  simpa using (Nat.card_congr sl2C6_equiv_fin6.some).symm

/-- Relative index `[C₄ : C₂] = 2` on the `SL(2, ℤ)` well-rounded spine. -/
theorem relIndex_sl2C2_sl2C4 : sl2C2.relIndex sl2C4 = 2 := by
  have hmul := Subgroup.relIndex_mul_card (H := sl2C2) (K := sl2C4)
  rw [inf_eq_left.2 sl2C2_le_sl2C4, card_sl2C2, card_sl2C4] at hmul
  omega

/-- Relative index `[C₆ : C₂] = 3` on the `SL(2, ℤ)` well-rounded spine. -/
theorem relIndex_sl2C2_sl2C6 : sl2C2.relIndex sl2C6 = 3 := by
  have hmul := Subgroup.relIndex_mul_card (H := sl2C2) (K := sl2C6)
  rw [inf_eq_left.2 sl2C2_le_sl2C6, card_sl2C2, card_sl2C6] at hmul
  omega

private lemma mem_sl2C2_iff (g : SL(2, ℤ)) : g ∈ sl2C2 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    have h2 : (-1 : SL(2, ℤ)) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      rw [zpow_add, zpow_one, zpow_mul, h2, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem sl2C2
    · exact Subgroup.mem_zpowers (-1)

private abbrev Sl2Step : Type := Fin 3

private def stepMat : Sl2Step → SL(2, ℤ)
  | 0 => ModularGroup.S
  | 1 => ModularGroup.S * ModularGroup.T
  | 2 => (ModularGroup.S * ModularGroup.T) ^ 2

private def invStep : Sl2Step → Sl2Step
  | 0 => 0
  | 1 => 2
  | 2 => 1

private def isSType (a : Sl2Step) : Bool := a == 0

private def isReduced : List Sl2Step → Bool
  | [] => true
  | [_] => true
  | a :: b :: u => (isSType a != isSType b) && isReduced (b :: u)

private def evalWord : List Sl2Step → SL(2, ℤ)
  | [] => 1
  | a :: u => evalWord u * stepMat a

private def pushStep (a : Sl2Step) : List Sl2Step → List Sl2Step
  | [] => a :: []
  | b :: u =>
    if a = 0 ∧ b = 0 then u
    else if a = 1 ∧ b = 1 then 2 :: u
    else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then u
    else if a = 2 ∧ b = 2 then 1 :: u
    else a :: b :: u

private lemma isReduced_pushStep_two :
    ∀ (a b c : Sl2Step) (r : Bool), (isSType b != isSType c) = true → r = true →
      (if a = 0 ∧ b = 0 then r
      else if a = 1 ∧ b = 1 then (isSType 2 != isSType c) && r
      else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then r
      else if a = 2 ∧ b = 2 then (isSType 1 != isSType c) && r
      else (isSType a != isSType b) && ((isSType b != isSType c) && r)) = true := by
  decide

private lemma isReduced_pushStep (a : Sl2Step) :
    ∀ {w : List Sl2Step}, isReduced w = true → isReduced (pushStep a w) = true
  | [], _ => rfl
  | [b], _ => (by decide : ∀ x y : Sl2Step, isReduced (pushStep x (y :: [])) = true) a b
  | b :: c :: u, hw => by
    simp only [isReduced, Bool.and_eq_true] at hw
    have h := isReduced_pushStep_two a b c (isReduced (c :: u)) hw.1 hw.2
    dsimp [pushStep]
    split_ifs at h ⊢
    · simpa [isReduced] using h
    · simpa [isReduced] using h
    · simpa [isReduced] using h
    · simpa [isReduced] using h
    · simpa [isReduced] using h

private lemma pushStep_invStep_cancel (a : Sl2Step) :
    ∀ {w : List Sl2Step}, isReduced w = true → pushStep a (pushStep (invStep a) w) = w
  | [], _ => (by decide : ∀ x : Sl2Step, pushStep x (pushStep (invStep x) List.nil) = List.nil) a
  | [b], _ =>
    (by decide : ∀ x y : Sl2Step, pushStep x (pushStep (invStep x) (y :: [])) = y :: []) a b
  | b :: c :: u, hw => by
    simp only [isReduced, Bool.and_eq_true] at hw
    have hbc := hw.1
    fin_cases a
    · fin_cases b
      · fin_cases c
        · simp [isSType] at hbc
        · rfl
        · rfl
      · rfl
      · rfl
    · fin_cases b
      · rfl
      · fin_cases c
        · rfl
        · simp [isSType] at hbc
        · simp [isSType] at hbc
      · rfl
    · fin_cases b
      · rfl
      · rfl
      · fin_cases c
        · rfl
        · simp [isSType] at hbc
        · simp [isSType] at hbc

private lemma mk_evalWord_pushStep (a : Sl2Step) (w : List Sl2Step) :
    (QuotientGroup.mk (evalWord (pushStep a w)) : SL(2, ℤ) ⧸ sl2C2) =
      QuotientGroup.mk (evalWord w * stepMat a) := by
  refine QuotientGroup.eq.2 ((mem_sl2C2_iff _).2 ?_)
  cases w with
  | nil =>
    left
    simp [pushStep, evalWord]
  | cons b u =>
    have hrel : ∀ x y : Sl2Step,
        (if x = 0 ∧ y = 0 then stepMat y * stepMat x = -1
        else if x = 1 ∧ y = 1 then stepMat y * stepMat x = stepMat 2
        else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then stepMat y * stepMat x = -1
        else if x = 2 ∧ y = 2 then stepMat y * stepMat x = -stepMat 1
        else True) := by
      decide
    have hxy := hrel a b
    dsimp [pushStep]
    split_ifs at hxy ⊢
    · right
      rw [evalWord, mul_assoc, hxy, mul_neg, mul_one, mul_neg, inv_mul_cancel]
    · left
      rw [evalWord, evalWord, mul_assoc, hxy, inv_mul_cancel]
    · right
      rw [evalWord, mul_assoc, hxy, mul_neg, mul_one, mul_neg, inv_mul_cancel]
    · right
      rw [evalWord, evalWord, mul_assoc (evalWord u), hxy, mul_neg, mul_inv_rev, mul_neg,
        mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
    · left
      simp [evalWord, mul_assoc]

private def actVec (M : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

private lemma actVec_mul (M N : SL(2, ℤ)) (v : ℤ × ℤ) :
    actVec (M * N) v = actVec M (actVec N v) := by
  ext
  · simp [actVec, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [actVec, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma actVec_s (v : ℤ × ℤ) : actVec ModularGroup.S v = (-v.2, v.1) :=
  Prod.ext (by simp [actVec]) (by simp [actVec])

private lemma actVec_r1 (v : ℤ × ℤ) : actVec (stepMat 1) v = (-v.2, v.1 + v.2) := by
  have h : (stepMat 1 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, -1], ![1, 1]] := by decide
  exact Prod.ext (by simp [actVec, h]) (by simp [actVec, h])

private lemma actVec_r2 (v : ℤ × ℤ) : actVec (stepMat 2) v = (-v.1 - v.2, v.1) := by
  have h : (stepMat 2 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-1, -1], ![1, 0]] := by decide
  ext
  · simp [actVec, h]
    ring
  · simp [actVec, h]

private lemma rStep_cone_and_norm {a : Sl2Step} (ha : isSType a = false) {v : ℤ × ℤ}
    (hv : 0 < v.1 * v.2) :
    (actVec (stepMat a) v).1 * (actVec (stepMat a) v).2 < 0 ∧
      |v.1| + |v.2| < |(actVec (stepMat a) v).1| + |(actVec (stepMat a) v).2| := by
  fin_cases a
  · simp [isSType] at ha
  · change (actVec (stepMat 1) v).1 * (actVec (stepMat 1) v).2 < 0 ∧
      |v.1| + |v.2| < |(actVec (stepMat 1) v).1| + |(actVec (stepMat 1) v).2|
    rw [actVec_r1]
    dsimp only
    rcases mul_pos_iff.1 hv with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨mul_neg_of_neg_of_pos (by omega) (by omega), ?_⟩
      rw [abs_neg, abs_of_pos hx, abs_of_pos hy, abs_of_pos (by omega)]
      omega
    · refine ⟨mul_neg_of_pos_of_neg (by omega) (by omega), ?_⟩
      rw [abs_neg, abs_of_neg hx, abs_of_neg hy, abs_of_neg (by omega)]
      omega
  · change (actVec (stepMat 2) v).1 * (actVec (stepMat 2) v).2 < 0 ∧
      |v.1| + |v.2| < |(actVec (stepMat 2) v).1| + |(actVec (stepMat 2) v).2|
    rw [actVec_r2]
    dsimp only
    rcases mul_pos_iff.1 hv with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨mul_neg_of_neg_of_pos (by omega) hx, ?_⟩
      rw [abs_of_pos hx, abs_of_pos hy, abs_of_neg (by omega)]
      omega
    · refine ⟨mul_neg_of_pos_of_neg (by omega) hx, ?_⟩
      rw [abs_of_neg hx, abs_of_neg hy, abs_of_pos (by omega)]
      omega

private lemma norm_actVec_of_no_head_s :
    ∀ (n : ℕ) (w : List Sl2Step), w.length ≤ n → isReduced w = true →
      (∀ u, w ≠ 0 :: u) → ∀ v : ℤ × ℤ, 0 < v.1 * v.2 →
        (|v.1| + |v.2| ≤ |(actVec (evalWord w) v).1| + |(actVec (evalWord w) v).2|) ∧
          (w ≠ [] → |v.1| + |v.2| < |(actVec (evalWord w) v).1| + |(actVec (evalWord w) v).2|) := by
  intro n
  induction n with
  | zero =>
    intro w hlen _ _ v _
    have hw := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hw
    exact ⟨by simp [evalWord, actVec], fun hne ↦ False.elim (hne rfl)⟩
  | succ n ih =>
    intro w hlen hred hnos v hv
    rcases w with _ | ⟨a, u⟩
    · exact ⟨by simp [evalWord, actVec], fun hne ↦ False.elim (hne rfl)⟩
    · have ha : isSType a = false :=
        Bool.eq_false_iff.2 fun hs ↦ hnos u ((beq_iff_eq.1 hs) ▸ rfl)
      obtain ⟨hneg, hlt1⟩ := rStep_cone_and_norm ha hv
      rcases u with _ | ⟨b, u'⟩
      · have heval : actVec (evalWord (a :: [])) v = actVec (stepMat a) v := by
          simp [evalWord, actVec]
        rw [heval]
        exact ⟨le_of_lt hlt1, fun _ ↦ hlt1⟩
      · simp only [isReduced, Bool.and_eq_true, bne_iff_ne] at hred
        rcases hred with ⟨hab, hbu⟩
        have hb_all : ∀ x y : Sl2Step, isSType x = false → isSType x ≠ isSType y → y = 0 := by
          decide
        have hb : b = 0 := hb_all a b ha hab
        subst hb
        have hu'_nos : ∀ t, u' ≠ 0 :: t := by
          rintro t rfl
          simp [isReduced, isSType] at hbu
        have hu'_red : isReduced u' = true := by
          rcases u' with _ | ⟨c, u''⟩
          · rfl
          · simp only [isReduced, Bool.and_eq_true] at hbu
            exact hbu.2
        let v' := actVec ModularGroup.S (actVec (stepMat a) v)
        have hv' : 0 < v'.1 * v'.2 := by
          rw [show v' = (-(actVec (stepMat a) v).2, (actVec (stepMat a) v).1) from actVec_s _]
          nlinarith
        have hnorm_v' :
            |v'.1| + |v'.2| = |(actVec (stepMat a) v).1| + |(actVec (stepMat a) v).2| := by
          rw [show v' = (-(actVec (stepMat a) v).2, (actVec (stepMat a) v).1) from actVec_s _,
            abs_neg, add_comm]
        have hu'_len : u'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        have hrec := (ih u' hu'_len hu'_red hu'_nos v' hv').1
        have heval : actVec (evalWord (a :: 0 :: u')) v = actVec (evalWord u') v' := by
          simp only [evalWord, actVec_mul]
          rfl
        rw [heval]
        have hstrict :
            |v.1| + |v.2| < |(actVec (evalWord u') v').1| + |(actVec (evalWord u') v').2| :=
          lt_of_lt_of_le (by rwa [hnorm_v']) hrec
        exact ⟨le_of_lt hstrict, fun _ ↦ hstrict⟩

private lemma eq_nil_of_evalWord_mem_c2 {w : List Sl2Step} (hw : isReduced w = true)
    (hmem : evalWord w ∈ sl2C2) : w = [] := by
  rcases w with _ | ⟨a, u⟩
  · rfl
  · exfalso
    have hnorm_c2 : ∀ v : ℤ × ℤ,
        |(actVec (evalWord (a :: u)) v).1| + |(actVec (evalWord (a :: u)) v).2| = |v.1| + |v.2| ∧
          (actVec (evalWord (a :: u)) v).1 * (actVec (evalWord (a :: u)) v).2 = v.1 * v.2 := by
      intro v
      rcases (mem_sl2C2_iff _).1 hmem with heq | heq
      · rw [heq]
        simp [actVec]
      · rw [heq]
        have hm : ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            Matrix.of ![![-1, 0], ![0, -1]] := by decide
        have hneg : actVec (-1 : SL(2, ℤ)) v = (-v.1, -v.2) :=
          Prod.ext (by simp [actVec, hm]) (by simp [actVec, hm])
        rw [hneg, abs_neg, abs_neg]
        exact ⟨rfl, by ring⟩
    by_cases ha : a = 0
    · subst ha
      have hu_nos : ∀ t, u ≠ 0 :: t := by
        rintro t rfl
        simp [isReduced, isSType] at hw
      have hu_red : isReduced u = true := by
        rcases u with _ | ⟨b, u'⟩
        · rfl
        · simp only [isReduced, Bool.and_eq_true] at hw
          exact hw.2
      rcases u with _ | ⟨b, u'⟩
      · have hprod := (hnorm_c2 (-1, 1)).2
        simp [evalWord, stepMat, actVec] at hprod
      · have hstrict := (norm_actVec_of_no_head_s (b :: u').length (b :: u') le_rfl hu_red hu_nos
          (-1, -1) (by decide)).2 (List.cons_ne_nil _ _)
        have heval : actVec (evalWord (0 :: b :: u')) (-1, 1) =
            actVec (evalWord (b :: u')) (-1, -1) := by
          simp only [evalWord, stepMat, actVec_mul, actVec_s]
        have heq := (hnorm_c2 (-1, 1)).1
        rw [heval] at heq
        norm_num at heq hstrict
        omega
    · have hnos : ∀ t, a :: u ≠ 0 :: t := fun t h ↦ ha (List.cons.inj h).1
      have hstrict := (norm_actVec_of_no_head_s (a :: u).length (a :: u) le_rfl hw hnos
        (1, 1) (by decide)).2 (List.cons_ne_nil _ _)
      have heq := (hnorm_c2 (1, 1)).1
      norm_num at heq hstrict
      omega

private abbrev ReducedWord : Type :=
  { w : List Sl2Step // isReduced w = true }

private def pushStepRed (a : Sl2Step) (w : ReducedWord) : ReducedWord :=
  ⟨pushStep a w.1, isReduced_pushStep a w.2⟩

private lemma evalWord_injective :
    Function.Injective
      fun w : ReducedWord ↦ (QuotientGroup.mk (evalWord w.1) : SL(2, ℤ) ⧸ sl2C2) := by
  have hinv_all : ∀ x : Sl2Step, stepMat x * stepMat (invStep x) = -1 := by decide
  rintro ⟨w₁, hw₁⟩
  induction w₁ with
  | nil =>
    rintro ⟨w₂, hw₂⟩ h
    have hmem : evalWord w₂ ∈ sl2C2 := by simpa [evalWord] using QuotientGroup.eq.1 h
    exact Subtype.ext (eq_nil_of_evalWord_mem_c2 hw₂ hmem).symm
  | cons a u₁ ih =>
    rintro ⟨w₂, hw₂⟩ h
    have hu₁ : isReduced u₁ = true := by
      rcases u₁ with _ | ⟨b, u'⟩
      · rfl
      · simp only [isReduced, Bool.and_eq_true] at hw₁
        exact hw₁.2
    have hstep : (QuotientGroup.mk (evalWord u₁) : SL(2, ℤ) ⧸ sl2C2) =
        QuotientGroup.mk (evalWord (pushStep (invStep a) w₂)) := by
      rw [mk_evalWord_pushStep]
      have h' : (QuotientGroup.mk (evalWord (a :: u₁)) : SL(2, ℤ) ⧸ sl2C2) =
          QuotientGroup.mk (evalWord w₂) := h
      rcases (mem_sl2C2_iff _).1 (QuotientGroup.eq.1 h') with heq | heq
      · rw [← eq_of_inv_mul_eq_one heq, evalWord, mul_assoc, hinv_all a, mul_neg, mul_one]
        exact QuotientGroup.eq.2 ((mem_sl2C2_iff _).2 (Or.inr (by simp)))
      · have hmul : evalWord w₂ = -evalWord (a :: u₁) := by
          have h1 := congrArg (evalWord (a :: u₁) * ·) heq
          simpa [mul_assoc] using h1
        rw [hmul, evalWord, neg_mul, mul_assoc, hinv_all a, mul_neg, mul_one, neg_neg]
    have heqRed : (⟨u₁, hu₁⟩ : ReducedWord) =
        ⟨pushStep (invStep a) w₂, isReduced_pushStep _ hw₂⟩ := ih hu₁ hstep
    have heqList : u₁ = pushStep (invStep a) w₂ := congrArg Subtype.val heqRed
    have hpush : pushStep a u₁ = a :: u₁ := by
      rcases u₁ with _ | ⟨b, u'⟩
      · rfl
      · simp only [isReduced, Bool.and_eq_true] at hw₁
        have hno : ∀ x y : Sl2Step, (isSType x != isSType y) = true →
            ¬ (x = 0 ∧ y = 0) ∧ ¬ (x = 1 ∧ y = 1) ∧
              ¬ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ∧ ¬ (x = 2 ∧ y = 2) := by decide
        rcases hno a b hw₁.1 with ⟨h1, h2, h3, h4⟩
        simp [pushStep, h1, h2, h3, h4]
    exact Subtype.ext (hpush.symm.trans
      ((congrArg (pushStep a) heqList).trans (pushStep_invStep_cancel a hw₂)))

private lemma evalWord_surjective :
    Function.Surjective
      fun w : ReducedWord ↦ (QuotientGroup.mk (evalWord w.1) : SL(2, ℤ) ⧸ sl2C2) := by
  intro q
  refine Quotient.inductionOn' q fun g ↦ ?_
  let S_gen : Set SL(2, ℤ) := { x | ∃ w : ReducedWord,
    (QuotientGroup.mk (evalWord w.1) : SL(2, ℤ) ⧸ sl2C2) = QuotientGroup.mk x }
  have hmulStep : ∀ {x : SL(2, ℤ)}, x ∈ S_gen → ∀ a : Sl2Step, x * stepMat a ∈ S_gen := by
    rintro x ⟨w, hw⟩ a
    refine ⟨pushStepRed a w, ?_⟩
    rw [pushStepRed, mk_evalWord_pushStep]
    rcases (mem_sl2C2_iff _).1 (QuotientGroup.eq.1 hw) with h1 | hneg1
    · rw [← eq_of_inv_mul_eq_one h1]
    · have hx : x = -evalWord w.1 := by
        have h := congrArg (evalWord w.1 * ·) hneg1
        simpa [mul_assoc] using h
      rw [hx, neg_mul]
      exact QuotientGroup.eq.2 ((mem_sl2C2_iff _).2 (Or.inr (by simp)))
  let Stab : Subgroup SL(2, ℤ) :=
    { carrier := { h : SL(2, ℤ) | ∀ x ∈ S_gen, x * h ∈ S_gen ∧ x * h⁻¹ ∈ S_gen }
      one_mem' := fun _ hx ↦ ⟨by simpa only [mul_one] using hx,
        by simpa only [inv_one, mul_one] using hx⟩
      mul_mem' := fun {h₁ h₂} hh₁ hh₂ x hx ↦ by
        refine ⟨?_, ?_⟩
        · rw [← mul_assoc]
          exact (hh₂ _ (hh₁ x hx).1).1
        · rw [mul_inv_rev, ← mul_assoc]
          exact (hh₁ _ (hh₂ x hx).2).2
      inv_mem' := fun {_} hh x hx ↦ ⟨(hh x hx).2, by simpa only [inv_inv] using (hh x hx).1⟩ }
  have hS_mem : ModularGroup.S ∈ Stab := by
    intro x hx
    have hSinv : ModularGroup.S⁻¹ = ModularGroup.S * ModularGroup.S * ModularGroup.S := by decide
    refine ⟨hmulStep hx 0, ?_⟩
    rw [hSinv, ← mul_assoc, ← mul_assoc]
    exact hmulStep (hmulStep (hmulStep hx 0) 0) 0
  have hR_mem : ModularGroup.S * ModularGroup.T ∈ Stab := by
    intro x hx
    have hRinv : (ModularGroup.S * ModularGroup.T)⁻¹ =
        stepMat 1 * stepMat 1 * stepMat 1 * stepMat 1 * stepMat 1 := by decide
    refine ⟨hmulStep hx 1, ?_⟩
    rw [hRinv]
    simpa only [mul_assoc] using
      hmulStep (hmulStep (hmulStep (hmulStep (hmulStep hx 1) 1) 1) 1) 1
  have hAll : Stab = ⊤ := by
    have h01 : slTransvection (0 : Fin 2) 1 (by decide) 1 =
        ModularGroup.S⁻¹ * (ModularGroup.S * ModularGroup.T) := by decide
    have h10 : slTransvection (1 : Fin 2) 0 (by decide) 1 =
        ModularGroup.S⁻¹ * ((ModularGroup.S * ModularGroup.T) *
          (ModularGroup.S * ModularGroup.T)) := by decide
    refine le_antisymm le_top ?_
    rw [← closure_unitTransvections_eq_top 2, Subgroup.closure_le]
    intro u hu
    rcases mem_unitTransvectionFinset.1 hu with ⟨i, j, hij, rfl⟩
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · change slTransvection (0 : Fin 2) 1 (by decide) 1 ∈ Stab
        rw [h01]
        exact Stab.mul_mem (Stab.inv_mem hS_mem) hR_mem
    · fin_cases j
      · change slTransvection (1 : Fin 2) 0 (by decide) 1 ∈ Stab
        rw [h10]
        exact Stab.mul_mem (Stab.inv_mem hS_mem) (Stab.mul_mem hR_mem hR_mem)
      · exact False.elim (hij rfl)
  have hgMem : g ∈ Stab := hAll ▸ Subgroup.mem_top g
  have h1S : (1 : SL(2, ℤ)) ∈ S_gen := ⟨⟨[], rfl⟩, rfl⟩
  have hgS : g ∈ S_gen := by simpa only [one_mul] using (hgMem 1 h1S).1
  exact hgS

private def wordEquivCosetC2 : ReducedWord ≃ SL(2, ℤ) ⧸ sl2C2 :=
  Equiv.ofBijective _ ⟨evalWord_injective, evalWord_surjective⟩

private def projC4 : SL(2, ℤ) ⧸ sl2C2 → SL(2, ℤ) ⧸ sl2C4 :=
  Quotient.map' _root_.id fun _ _ hab ↦
    QuotientGroup.leftRel_apply.2 (sl2C2_le_sl2C4 (QuotientGroup.leftRel_apply.1 hab))

private def projC6 : SL(2, ℤ) ⧸ sl2C2 → SL(2, ℤ) ⧸ sl2C6 :=
  Quotient.map' _root_.id fun _ _ hab ↦
    QuotientGroup.leftRel_apply.2 (sl2C2_le_sl2C6 (QuotientGroup.leftRel_apply.1 hab))

private lemma projC4_mk (g : SL(2, ℤ)) : projC4 (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

private lemma projC6_mk (g : SL(2, ℤ)) : projC6 (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

private lemma eq_pushStepRed_of_mul {w w₀ : ReducedWord} {a : Sl2Step}
    (h : (evalWord w₀.1)⁻¹ * evalWord w.1 = stepMat a ∨
      (evalWord w₀.1)⁻¹ * evalWord w.1 = -stepMat a) :
    w = pushStepRed a w₀ := by
  refine wordEquivCosetC2.injective ?_
  change QuotientGroup.mk (evalWord w.1) = QuotientGroup.mk (evalWord (pushStep a w₀.1))
  rw [mk_evalWord_pushStep]
  rcases h with hpos | hneg
  · refine QuotientGroup.eq.2 ((mem_sl2C2_iff _).2 (Or.inl ?_))
    have hm := congrArg (evalWord w₀.1 * ·) hpos
    have hw : evalWord w.1 = evalWord w₀.1 * stepMat a := by simpa [mul_assoc] using hm
    rw [hw, inv_mul_cancel]
  · refine QuotientGroup.eq.2 ((mem_sl2C2_iff _).2 (Or.inr ?_))
    have hm := congrArg (evalWord w₀.1 * ·) hneg
    have hw : evalWord w.1 = -(evalWord w₀.1 * stepMat a) := by simpa [mul_assoc] using hm
    have hw' : evalWord w₀.1 * stepMat a = -evalWord w.1 := by rw [hw, neg_neg]
    rw [hw', mul_neg, inv_mul_cancel]

private lemma projC4_fiber_iff (w w₀ : ReducedWord) :
    projC4 (wordEquivCosetC2 w) = projC4 (wordEquivCosetC2 w₀) ↔
      w = w₀ ∨ w = pushStepRed 0 w₀ := by
  constructor
  · intro h
    change QuotientGroup.mk (evalWord w.1) =
      (QuotientGroup.mk (evalWord w₀.1) : SL(2, ℤ) ⧸ sl2C4) at h
    obtain ⟨k, hkval⟩ :=
      exists_fin_pow_eq_of_mem_zpowers 4 (by decide) (QuotientGroup.eq.1 h.symm)
    have hcases : ∀ i : Fin 4,
        (ModularGroup.S ^ (i : ℕ) = 1 ∨ ModularGroup.S ^ (i : ℕ) = -1) ∨
          (ModularGroup.S ^ (i : ℕ) = stepMat 0 ∨ ModularGroup.S ^ (i : ℕ) = -stepMat 0) := by
      decide
    rcases hcases k with hc2 | hs
    · exact Or.inl (wordEquivCosetC2.injective
        (QuotientGroup.eq.2 ((mem_sl2C2_iff _).2 (hkval ▸ hc2)))).symm
    · exact Or.inr (eq_pushStepRed_of_mul (hkval ▸ hs))
  · rintro (rfl | rfl)
    · rfl
    · change projC4 (QuotientGroup.mk (evalWord (pushStep 0 w₀.1))) =
        projC4 (QuotientGroup.mk (evalWord w₀.1))
      rw [mk_evalWord_pushStep, projC4_mk, projC4_mk]
      refine (QuotientGroup.eq.2 ?_).symm
      rw [← mul_assoc, inv_mul_cancel, one_mul]
      exact Subgroup.mem_zpowers ModularGroup.S

private lemma stepMat_mem_sl2C6 {a : Sl2Step} (ha : a ≠ 0) : stepMat a ∈ sl2C6 := by
  fin_cases a
  · exact False.elim (ha rfl)
  · exact Subgroup.mem_zpowers (ModularGroup.S * ModularGroup.T)
  · exact Subgroup.npow_mem_zpowers (ModularGroup.S * ModularGroup.T) 2

private lemma projC6_fiber_iff (w w₀ : ReducedWord) :
    projC6 (wordEquivCosetC2 w) = projC6 (wordEquivCosetC2 w₀) ↔
      w = w₀ ∨ w = pushStepRed 1 w₀ ∨ w = pushStepRed 2 w₀ := by
  constructor
  · intro h
    change QuotientGroup.mk (evalWord w.1) =
      (QuotientGroup.mk (evalWord w₀.1) : SL(2, ℤ) ⧸ sl2C6) at h
    obtain ⟨k, hkval⟩ :=
      exists_fin_pow_eq_of_mem_zpowers 6 (by decide) (QuotientGroup.eq.1 h.symm)
    have hcases : ∀ i : Fin 6,
        ((ModularGroup.S * ModularGroup.T) ^ (i : ℕ) = 1 ∨
          (ModularGroup.S * ModularGroup.T) ^ (i : ℕ) = -1) ∨
        ((ModularGroup.S * ModularGroup.T) ^ (i : ℕ) = stepMat 1 ∨
          (ModularGroup.S * ModularGroup.T) ^ (i : ℕ) = -stepMat 1) ∨
        ((ModularGroup.S * ModularGroup.T) ^ (i : ℕ) = stepMat 2 ∨
          (ModularGroup.S * ModularGroup.T) ^ (i : ℕ) = -stepMat 2) := by
      decide
    rcases hcases k with hc2 | hr1 | hr2
    · exact Or.inl (wordEquivCosetC2.injective
        (QuotientGroup.eq.2 ((mem_sl2C2_iff _).2 (hkval ▸ hc2)))).symm
    · exact Or.inr (Or.inl (eq_pushStepRed_of_mul (hkval ▸ hr1)))
    · exact Or.inr (Or.inr (eq_pushStepRed_of_mul (hkval ▸ hr2)))
  · have hstep : ∀ (a : Sl2Step), a ≠ 0 →
        projC6 (wordEquivCosetC2 (pushStepRed a w₀)) = projC6 (wordEquivCosetC2 w₀) := by
      intro a ha
      change projC6 (QuotientGroup.mk (evalWord (pushStep a w₀.1))) =
        projC6 (QuotientGroup.mk (evalWord w₀.1))
      rw [mk_evalWord_pushStep, projC6_mk, projC6_mk]
      refine (QuotientGroup.eq.2 ?_).symm
      rw [← mul_assoc, inv_mul_cancel, one_mul]
      exact stepMat_mem_sl2C6 ha
    rintro (rfl | rfl | rfl)
    · rfl
    · exact hstep 1 (by decide)
    · exact hstep 2 (by decide)

private lemma mapDomain_apply_of_unique_support {α β : Type} (f : α → β) (x : α →₀ ℤ) (a₀ : α)
    (huniq : ∀ a ∈ x.support, f a = f a₀ → a = a₀) :
    (Finsupp.mapDomain f x) (f a₀) = x a₀ := by
  classical
  change (x.sum fun a c ↦ Finsupp.single (f a) c) (f a₀) = x a₀
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single a₀]
  · simp
  · intro a ha hne
    have hfa : f a ≠ f a₀ := fun hf ↦ hne (huniq a ha hf)
    simp [hfa]
  · intro hnot
    simp [Finsupp.notMem_support_iff.1 hnot]

private lemma mapDomain_proj_smul {Q : Type} [SMul SL(2, ℤ) Q] (proj : SL(2, ℤ) ⧸ sl2C2 → Q)
    (hcomm : ∀ (g : SL(2, ℤ)) (q : SL(2, ℤ) ⧸ sl2C2), proj (g • q) = g • proj q)
    (g : SL(2, ℤ)) (v : (SL(2, ℤ) ⧸ sl2C2) →₀ ℤ) :
    Finsupp.mapDomain proj (Finsupp.mapDomain (g • ·) v) =
      Finsupp.mapDomain (g • ·) (Finsupp.mapDomain proj v) := by
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · v) (funext (hcomm g))

private lemma lsum_id_mapDomain {α β : Type} (f : α → β) (v : α →₀ ℤ) :
    (Finsupp.lsum ℤ fun _ : β ↦ LinearMap.id (R := ℤ) (M := ℤ)) (Finsupp.mapDomain f v) =
      (Finsupp.lsum ℤ fun _ : α ↦ LinearMap.id (R := ℤ) (M := ℤ)) v := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ ha hb ↦ ?_) (fun _ _ ↦ by simp)
  rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]

/-- Short exactness of the cellular chain sequence of the `SL(2, ℤ)` well-rounded spine tree. -/
theorem sl2Spine_shortExact :
    ∃ (d : finiteOrbitChainRep (![sl2C2] : Fin 1 → Subgroup SL(2, ℤ)) ⟶
        finiteOrbitChainRep (![sl2C4, sl2C6] : Fin 2 → Subgroup SL(2, ℤ)))
      (hcomp : d ≫ canonicalSpineAugmentation (![sl2C4, sl2C6] : Fin 2 → Subgroup SL(2, ℤ)) = 0),
      (ShortComplex.mk d
        (canonicalSpineAugmentation (![sl2C4, sl2C6] : Fin 2 → Subgroup SL(2, ℤ)))
        hcomp).ShortExact := by
  let H₀ : Fin 2 → Subgroup SL(2, ℤ) := ![sl2C4, sl2C6]
  let H₁ : Fin 1 → Subgroup SL(2, ℤ) := ![sl2C2]
  let dLin : CosetChainCarrier H₁ →ₗ[ℤ] CosetChainCarrier H₀ :=
    LinearMap.pi fun
      | ⟨0, _⟩ => Finsupp.lmapDomain ℤ ℤ projC4 ∘ₗ LinearMap.proj 0
      | ⟨1, _⟩ => -(Finsupp.lmapDomain ℤ ℤ projC6 ∘ₗ LinearMap.proj 0)
  let dMor : finiteOrbitChainRep H₁ ⟶ finiteOrbitChainRep H₀ :=
    mkFiniteOrbitHom dLin fun g x i ↦ by
      fin_cases i
      · exact mapDomain_proj_smul projC4 (fun _ q ↦ Quotient.inductionOn' q fun _ ↦ rfl) g (x 0)
      · exact (congrArg Neg.neg
          (mapDomain_proj_smul projC6 (fun _ q ↦ Quotient.inductionOn' q fun _ ↦ rfl) g
            (x 0))).trans ((Finsupp.lmapDomain ℤ ℤ (g • ·)).map_neg
              (Finsupp.mapDomain projC6 (x 0))).symm
  have hcomp : dMor ≫ canonicalSpineAugmentation H₀ = 0 := by
    refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
    let v : (SL(2, ℤ) ⧸ sl2C2) →₀ ℤ := (x : CosetChainCarrier H₁) 0
    change (canonicalSpineAugmentation H₀).hom (dMor.hom x) = 0
    rw [canonicalSpineAugmentation_apply, Fin.sum_univ_two]
    change (Finsupp.lsum ℤ fun _ ↦ LinearMap.id (R := ℤ) (M := ℤ))
        (Finsupp.mapDomain projC4 v) +
      (Finsupp.lsum ℤ fun _ ↦ LinearMap.id (R := ℤ) (M := ℤ))
        (-Finsupp.mapDomain projC6 v) = 0
    rw [map_neg, lsum_id_mapDomain, lsum_id_mapDomain, add_neg_cancel]
  refine ⟨dMor, hcomp, shortExact_of_injective_surjective_exact ?_
    (surjective_canonicalSpineAugmentation H₀ (by omega)) ?_⟩
  · have hker : ∀ x : CosetChainCarrier H₁, dLin x = 0 → x = 0 := by
      intro x hx
      by_contra hne
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hne (funext fun j ↦ Subsingleton.elim j 0 ▸ h0)
      let y : ReducedWord →₀ ℤ := (x 0).comapDomain wordEquivCosetC2
        wordEquivCosetC2.injective.injOn
      have hy_app : ∀ w : ReducedWord, y w = (x 0) (wordEquivCosetC2 w) := fun w ↦
        Finsupp.comapDomain_apply _ _ _ w
      have hy0 : y ≠ 0 := fun hyz ↦ hx0 (Finsupp.ext fun q ↦ by
        obtain ⟨w, rfl⟩ := wordEquivCosetC2.surjective q
        rw [← hy_app, hyz]
        rfl)
      obtain ⟨w₀, hw₀mem, hw₀max⟩ :=
        y.support.exists_max_image (fun w : ReducedWord ↦ w.1.length)
          (Finsupp.support_nonempty_iff.2 hy0)
      have hyw₀ : y w₀ ≠ 0 := Finsupp.mem_support_iff.1 hw₀mem
      have hnot_longer : ∀ w : ReducedWord, w₀.1.length < w.1.length →
          wordEquivCosetC2 w ∉ (x 0).support := by
        intro w hlt hmem
        have hwmem : w ∈ y.support := by
          rw [Finsupp.mem_support_iff, hy_app]
          exact Finsupp.mem_support_iff.1 hmem
        have hle := hw₀max w hwmem
        omega
      by_cases hs : isSType (w₀.1.headD 1) = true
      · have hw₀head : ∃ u, w₀.1 = 0 :: u := by
          rcases hlist : w₀.1 with _ | ⟨a, u⟩
          · simp [hlist, isSType] at hs
          · fin_cases a
            · exact ⟨u, rfl⟩
            · simp [hlist, isSType] at hs
            · simp [hlist, isSType] at hs
        have hval : (Finsupp.mapDomain projC6 (x 0)) (projC6 (wordEquivCosetC2 w₀)) = y w₀ := by
          rw [hy_app]
          refine mapDomain_apply_of_unique_support projC6 (x 0) _ fun e he hproj ↦ ?_
          obtain ⟨w, rfl⟩ := wordEquivCosetC2.surjective e
          rcases (projC6_fiber_iff w w₀).1 hproj with rfl | rfl | rfl
          · rfl
          · rcases hw₀head with ⟨u, hu⟩
            exact False.elim (hnot_longer (pushStepRed 1 w₀)
              (by simp [pushStepRed, hu, pushStep]) he)
          · rcases hw₀head with ⟨u, hu⟩
            exact False.elim (hnot_longer (pushStepRed 2 w₀)
              (by simp [pushStepRed, hu, pushStep]) he)
        have hx1 := congrArg (fun f ↦ f (1 : Fin 2) (projC6 (wordEquivCosetC2 w₀))) hx
        change -(Finsupp.mapDomain projC6 (x 0)) (projC6 (wordEquivCosetC2 w₀)) = 0 at hx1
        rw [hval, neg_eq_zero] at hx1
        exact hyw₀ hx1
      · have hlenS : w₀.1.length < (pushStepRed 0 w₀).1.length := by
          rcases hlist : w₀.1 with _ | ⟨a, u⟩
          · simp [pushStepRed, hlist, pushStep]
          · fin_cases a
            · simp [hlist, isSType] at hs
            · simp [pushStepRed, hlist, pushStep]
            · simp [pushStepRed, hlist, pushStep]
        have hval : (Finsupp.mapDomain projC4 (x 0)) (projC4 (wordEquivCosetC2 w₀)) = y w₀ := by
          rw [hy_app]
          refine mapDomain_apply_of_unique_support projC4 (x 0) _ fun e he hproj ↦ ?_
          obtain ⟨w, rfl⟩ := wordEquivCosetC2.surjective e
          rcases (projC4_fiber_iff w w₀).1 hproj with rfl | rfl
          · rfl
          · exact False.elim (hnot_longer (pushStepRed 0 w₀) hlenS he)
        have hx0_eq := congrArg (fun f ↦ f (0 : Fin 2) (projC4 (wordEquivCosetC2 w₀))) hx
        change (Finsupp.mapDomain projC4 (x 0)) (projC4 (wordEquivCosetC2 w₀)) = 0 at hx0_eq
        rw [hval] at hx0_eq
        exact hyw₀ hx0_eq
    intro x₁ x₂ h
    exact sub_eq_zero.1 (hker (x₁ - x₂) ((map_sub dLin x₁ x₂).trans (sub_eq_zero.2 h)))
  · let sumC4 : ((SL(2, ℤ) ⧸ sl2C4) →₀ ℤ) →ₗ[ℤ] ℤ :=
      Finsupp.lsum ℤ fun _ ↦ LinearMap.id (R := ℤ) (M := ℤ)
    let sumC6 : ((SL(2, ℤ) ⧸ sl2C6) →₀ ℤ) →ₗ[ℤ] ℤ :=
      Finsupp.lsum ℤ fun _ ↦ LinearMap.id (R := ℤ) (M := ℤ)
    let mkV₀ : ((SL(2, ℤ) ⧸ sl2C4) →₀ ℤ) →ₗ[ℤ] CosetChainCarrier H₀ :=
      LinearMap.pi fun
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => 0
    let mkV₁ : ((SL(2, ℤ) ⧸ sl2C6) →₀ ℤ) →ₗ[ℤ] CosetChainCarrier H₀ :=
      LinearMap.pi fun
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => LinearMap.id
    let e1 : SL(2, ℤ) ⧸ sl2C2 := QuotientGroup.mk (1 : SL(2, ℤ))
    let base : CosetChainCarrier H₀ := mkV₀ (Finsupp.single (projC4 e1) 1)
    let R_sub : Submodule ℤ (CosetChainCarrier H₀) := LinearMap.range dLin
    have hEdge : ∀ q : SL(2, ℤ) ⧸ sl2C2,
        mkV₀ (Finsupp.single (projC4 q) 1) - mkV₁ (Finsupp.single (projC6 q) 1) ∈ R_sub := by
      intro q
      let eSingle : CosetChainCarrier H₁ := fun
        | ⟨0, _⟩ => Finsupp.single q 1
      refine ⟨eSingle, funext fun i ↦ ?_⟩
      fin_cases i
      · exact Finsupp.mapDomain_single.trans (sub_zero _).symm
      · exact (congrArg Neg.neg Finsupp.mapDomain_single).trans (zero_sub _).symm
    have hPath : ∀ w : List Sl2Step,
        mkV₀ (Finsupp.single (projC4 (QuotientGroup.mk (evalWord w))) 1) - base ∈ R_sub ∧
          mkV₁ (Finsupp.single (projC6 (QuotientGroup.mk (evalWord w))) 1) - base ∈ R_sub := by
      intro w
      induction w with
      | nil =>
        refine ⟨by simp [evalWord, base, e1], ?_⟩
        simpa [evalWord, base, e1, neg_sub] using R_sub.neg_mem (hEdge e1)
      | cons a u ih =>
        by_cases ha : a = 0
        · subst ha
          have hp4 : projC4 (QuotientGroup.mk (evalWord (0 :: u))) =
              projC4 (QuotientGroup.mk (evalWord u)) := by
            rw [projC4_mk, projC4_mk]
            refine (QuotientGroup.eq.2 ?_).symm
            change (evalWord u)⁻¹ * (evalWord u * ModularGroup.S) ∈ sl2C4
            rw [← mul_assoc, inv_mul_cancel, one_mul]
            exact Subgroup.mem_zpowers ModularGroup.S
          have h1 : mkV₀ (Finsupp.single (projC4 (QuotientGroup.mk (evalWord (0 :: u)))) 1) -
              base ∈ R_sub := by
            rw [hp4]
            exact ih.1
          refine ⟨h1, ?_⟩
          convert R_sub.sub_mem h1 (hEdge (QuotientGroup.mk (evalWord (0 :: u)))) using 1
          abel
        · have hp6 : projC6 (QuotientGroup.mk (evalWord (a :: u))) =
              projC6 (QuotientGroup.mk (evalWord u)) := by
            rw [projC6_mk, projC6_mk]
            refine (QuotientGroup.eq.2 ?_).symm
            change (evalWord u)⁻¹ * (evalWord u * stepMat a) ∈ sl2C6
            rw [← mul_assoc, inv_mul_cancel, one_mul]
            exact stepMat_mem_sl2C6 ha
          have h2 : mkV₁ (Finsupp.single (projC6 (QuotientGroup.mk (evalWord (a :: u)))) 1) -
              base ∈ R_sub := by
            rw [hp6]
            exact ih.2
          refine ⟨?_, h2⟩
          convert R_sub.add_mem (hEdge (QuotientGroup.mk (evalWord (a :: u)))) h2 using 1
          abel
    have hSpan : ∀ {Q : Type} (proj : SL(2, ℤ) ⧸ sl2C2 → Q) (hsurjQ : Function.Surjective proj)
        (mkV : (Q →₀ ℤ) →ₗ[ℤ] CosetChainCarrier H₀),
        (∀ w : List Sl2Step,
          mkV (Finsupp.single (proj (QuotientGroup.mk (evalWord w))) 1) - base ∈ R_sub) →
        ∀ v : Q →₀ ℤ,
          mkV v - ((Finsupp.lsum ℤ fun _ : Q ↦ LinearMap.id (R := ℤ) (M := ℤ)) v) • base ∈
            R_sub := by
      intro Q proj hsurjQ mkV hsingle v
      refine Finsupp.induction_linear v (by simp) (fun a b ha hb ↦ ?_) (fun q c ↦ ?_)
      · convert R_sub.add_mem ha hb using 1
        rw [map_add, map_add, add_smul]
        abel
      · obtain ⟨e, rfl⟩ := hsurjQ q
        obtain ⟨w, hw⟩ := evalWord_surjective e
        rw [(congrArg proj hw).symm]
        convert R_sub.smul_mem c (hsingle w.1) using 1
        simp [smul_sub, ← map_smul, Finsupp.smul_single]
    have hsurj4 : Function.Surjective projC4 := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk g, rfl⟩
    have hsurj6 : Function.Surjective projC6 := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk g, rfl⟩
    intro y hy
    let y' : CosetChainCarrier H₀ := y
    have hy_decomp : y' = mkV₀ (y' 0) + mkV₁ (y' 1) := by
      funext i
      fin_cases i
      · exact (add_zero (y' 0)).symm
      · exact (zero_add (y' 1)).symm
    have hsum_mem := R_sub.add_mem
      (hSpan projC4 hsurj4 mkV₀ (fun w ↦ (hPath w).1) (y' 0))
      (hSpan projC6 hsurj6 mkV₁ (fun w ↦ (hPath w).2) (y' 1))
    have hε : sumC4 (y' 0) + sumC6 (y' 1) = 0 := by
      have hy0 : (canonicalSpineAugmentation H₀).hom y = 0 := hy
      rw [canonicalSpineAugmentation_apply, Fin.sum_univ_two] at hy0
      exact hy0
    change y' ∈ R_sub
    convert hsum_mem using 1
    have h0 : (sumC4 (y' 0) + sumC6 (y' 1)) • base = 0 := by rw [hε, zero_smul]
    conv_lhs => rw [hy_decomp]
    change mkV₀ (y' 0) + mkV₁ (y' 1) =
      (mkV₀ (y' 0) - sumC4 (y' 0) • base) + (mkV₁ (y' 1) - sumC6 (y' 1) • base)
    symm
    rw [sub_add_sub_comm, ← add_smul, h0, sub_zero]

/-- Explicit 1-dimensional Well-Rounded / Bass–Serre Spine Tree `EquivariantCell1Spine SL(2, ℤ)`
with vertex stabilizers `C₄` and `C₆` and edge stabilizer `C₂ = {±I₂}`. -/
def sl2WellRoundedSpine : EquivariantCell1Spine SL(2, ℤ) where
  m₀ := 2
  H₀ := ![sl2C4, sl2C6]
  finite_H₀ i := Fin.cases instFiniteSl2C4 (Fin.cases instFiniteSl2C6 fun j ↦ j.elim0) i
  m₁ := 1
  H₁ := ![sl2C2]
  finite_H₁ j := Fin.cases instFiniteSl2C2 (fun k ↦ k.elim0) j
  d := Classical.choose sl2Spine_shortExact
  ε := canonicalSpineAugmentation (![sl2C4, sl2C6] : Fin 2 → Subgroup SL(2, ℤ))
  comp_zero := Classical.choose (Classical.choose_spec sl2Spine_shortExact)
  shortExact := Classical.choose_spec (Classical.choose_spec sl2Spine_shortExact)

/-- `sl2WellRoundedSpine` has `2` orbits of `0`-cells (`I₂` and the hexagonal form). -/
@[scoped simp]
theorem sl2WellRoundedSpine_m₀ : sl2WellRoundedSpine.m₀ = 2 := rfl

/-- `sl2WellRoundedSpine` has `1` orbit of `1`-cells. -/
@[scoped simp]
theorem sl2WellRoundedSpine_m₁ : sl2WellRoundedSpine.m₁ = 1 := rfl

/-- Wall–Serre orbifold Euler characteristic of `SL(2, ℤ)` is `1/4 + 1/6 - 1/2 = -1/12`. -/
theorem orbifoldEulerChar_sl2WellRoundedSpine :
    orbifoldEulerChar sl2WellRoundedSpine = -1 / 12 := by
  rw [orbifoldEulerChar_eq]
  change (∑ i : Fin 2, (Nat.card ((![sl2C4, sl2C6] : Fin 2 → Subgroup SL(2, ℤ)) i) : ℚ)⁻¹) -
    (∑ j : Fin 1, (Nat.card ((![sl2C2] : Fin 1 → Subgroup SL(2, ℤ)) j) : ℚ)⁻¹) = -1 / 12
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    card_sl2C4, card_sl2C6, card_sl2C2]
  norm_num

/-- Explicit `(n(n - 1)/2)`-dimensional finite-stabilizer spine for `SL(n, ℤ)` for all `n ≤ 2`. -/
def slLeTwoFiniteSpine {n : ℕ} (hn : n ≤ 2) :
    EquivariantFiniteSpine SL(n, ℤ) (n * (n - 1) / 2) :=
  match n, hn with
  | 0, _ => finiteGroupFiniteSpine SL(0, ℤ)
  | 1, _ => finiteGroupFiniteSpine SL(1, ℤ)
  | 2, _ => sl2WellRoundedSpine.toFiniteSpine

/-- At `n = 0`, `slLeTwoFiniteSpine` reduces to `finiteGroupFiniteSpine SL(0, ℤ)`. -/
@[scoped simp]
theorem slLeTwoFiniteSpine_zero :
    slLeTwoFiniteSpine (Nat.zero_le 2) = finiteGroupFiniteSpine SL(0, ℤ) := rfl

/-- At `n = 2`, `slLeTwoFiniteSpine` reduces to `sl2WellRoundedSpine.toFiniteSpine`. -/
@[scoped simp]
theorem slLeTwoFiniteSpine_two :
    slLeTwoFiniteSpine (le_refl 2) = sl2WellRoundedSpine.toFiniteSpine := rfl

/-- `EquivariantFiniteSpine SL(n, ℤ) (n * (n - 1) / 2)` is inhabited for all `n ≤ 2`. -/
theorem nonempty_equivariantFiniteSpine_sl_le_two {n : ℕ} (hn : n ≤ 2) :
    Nonempty (EquivariantFiniteSpine SL(n, ℤ) (n * (n - 1) / 2)) :=
  ⟨slLeTwoFiniteSpine hn⟩

/-- Unconditional all-degree integral homology finiteness for `SL(n, ℤ)` (`n ≤ 2`). -/
theorem module_finite_groupHomology_sl_le_two {n : ℕ} (hn : n ≤ 2) (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) :=
  module_finite_groupHomology_of_finiteSpine (slLeTwoFiniteSpine hn) q

/-- Unconditional all-degree integral cohomology finiteness for `SL(n, ℤ)` (`n ≤ 2`). -/
theorem module_finite_groupCohomology_sl_le_two {n : ℕ} (hn : n ≤ 2) (q : ℕ) :
    Module.Finite ℤ (groupCohomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) :=
  module_finite_groupCohomology_of_finiteSpine (slLeTwoFiniteSpine hn) q

/-- Unconditional all-degree finiteness of `integralGroupCohomology SL(n, ℤ) q` (`n ≤ 2`). -/
theorem module_finite_integralGroupCohomology_sl_le_two {n : ℕ} (hn : n ≤ 2) (q : ℕ) :
    Module.Finite ℤ (integralGroupCohomology SL(n, ℤ) q) := by
  rw [integralGroupCohomology_eq]
  exact module_finite_groupCohomology_sl_le_two hn q

end Sl2WellRoundedSpine

/-! ### Section 2: Explicit Group.Abelianization of `SL(2, ℤ)` and Sharpness Counterexample -/

section AbelianizationAndSharpness

private def sl2Mod3Char (a b c d : ZMod 3) : ZMod 3 := (1 - c ^ 2) * a * b + c * (a + d)

private def sl2Mod4Char (a b c d : ZMod 4) : ZMod 4 :=
  a ^ 2 * (a - 1 + a * (b - c)) + (1 - a ^ 2) * (c * (1 + d) + a)

private lemma sl2Mod3Char_step :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 →
      sl2Mod3Char a (a + b) c (c + d) = sl2Mod3Char a b c d + 1 ∧
        sl2Mod3Char b (-a) d (-c) = sl2Mod3Char a b c d := by
  decide

private lemma sl2Mod4Char_step :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      sl2Mod4Char a (a + b) c (c + d) = sl2Mod4Char a b c d + 1 ∧
        sl2Mod4Char b (-a) d (-c) = sl2Mod4Char a b c d + 1 := by
  decide

private def sl2CharFn (g : SL(2, ℤ)) : ZMod 12 :=
  4 * ((sl2Mod3Char (g 0 0) (g 0 1) (g 1 0) (g 1 1)).val : ZMod 12) +
    9 * ((sl2Mod4Char (g 0 0) (g 0 1) (g 1 0) (g 1 1)).val : ZMod 12)

private lemma cast_zmod3_val_mul_four : ∀ x y : ZMod 3,
    4 * ((x + y).val : ZMod 12) = 4 * (x.val : ZMod 12) + 4 * (y.val : ZMod 12) := by
  decide

private lemma cast_zmod4_val_mul_nine : ∀ x y : ZMod 4,
    9 * ((x + y).val : ZMod 12) = 9 * (x.val : ZMod 12) + 9 * (y.val : ZMod 12) := by
  decide

private lemma det_cast_eq_one (R : Type) [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (Matrix.det_fin_two g.1 ▸ g.2)
  push_cast at h
  exact h

private lemma sl2CharFn_mul_T (g : SL(2, ℤ)) :
    sl2CharFn (g * ModularGroup.T) = sl2CharFn g + 1 := by
  have hgT : ∀ i : Fin 2, (g * ModularGroup.T) i 0 = g i 0 ∧
      (g * ModularGroup.T) i 1 = g i 0 + g i 1 := fun i ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold sl2CharFn
  rw [(hgT 0).1, (hgT 0).2, (hgT 1).1, (hgT 1).2]
  push_cast
  rw [(sl2Mod3Char_step _ _ _ _ (det_cast_eq_one (ZMod 3) g)).1]
  rw [(sl2Mod4Char_step _ _ _ _ (det_cast_eq_one (ZMod 4) g)).1]
  rw [cast_zmod3_val_mul_four, cast_zmod4_val_mul_nine]
  have h13 : (4 : ZMod 12) * ((1 : ZMod 3).val : ZMod 12) +
      9 * ((1 : ZMod 4).val : ZMod 12) = 1 := by decide
  linear_combination h13

private lemma sl2CharFn_mul_S (g : SL(2, ℤ)) :
    sl2CharFn (g * ModularGroup.S) = sl2CharFn g + 9 := by
  have hgS : ∀ i : Fin 2, (g * ModularGroup.S) i 0 = g i 1 ∧
      (g * ModularGroup.S) i 1 = -g i 0 := fun i ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold sl2CharFn
  rw [(hgS 0).1, (hgS 0).2, (hgS 1).1, (hgS 1).2]
  push_cast
  rw [(sl2Mod3Char_step _ _ _ _ (det_cast_eq_one (ZMod 3) g)).2]
  rw [(sl2Mod4Char_step _ _ _ _ (det_cast_eq_one (ZMod 4) g)).2]
  rw [cast_zmod4_val_mul_nine]
  have h09 : (9 : ZMod 12) * ((1 : ZMod 4).val : ZMod 12) = 9 := by decide
  linear_combination h09

private lemma closure_S_T_eq_top :
    Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) = ⊤ := by
  have h01 : slTransvection (0 : Fin 2) 1 (by decide) 1 = ModularGroup.T := by decide
  have h10 : slTransvection (1 : Fin 2) 0 (by decide) 1 =
      ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S⁻¹ := by decide
  refine le_antisymm le_top ?_
  rw [← closure_unitTransvections_eq_top 2, Subgroup.closure_le]
  intro u hu
  have hS : ModularGroup.S ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) :=
    Subgroup.subset_closure (by simp)
  have hT : ModularGroup.T ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) :=
    Subgroup.subset_closure (by simp)
  rcases mem_unitTransvectionFinset.1 hu with ⟨i, j, hij, rfl⟩
  fin_cases i
  · fin_cases j
    · exact False.elim (hij rfl)
    · change slTransvection (0 : Fin 2) 1 (by decide) 1 ∈ _
      rwa [h01]
  · fin_cases j
    · change slTransvection (1 : Fin 2) 0 (by decide) 1 ∈ _
      rw [h10]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hS (Subgroup.inv_mem _ hT))
        (Subgroup.inv_mem _ hS)
    · exact False.elim (hij rfl)

/-- Existence of a group isomorphism `SL(2, ℤ)ᵃᵇ →* Multiplicative (ZMod 12)` with explicit inverse
`x ↦ [T]^{x}` and generator images `[T] ↦ 1`, `[S] ↦ 9`. -/
theorem exists_sl2AbelianizationHom :
    ∃ f : Group.Abelianization SL(2, ℤ) →* Multiplicative (ZMod 12),
      f (Group.Abelianization.of ModularGroup.T) = Multiplicative.ofAdd (1 : ZMod 12) ∧
        f (Group.Abelianization.of ModularGroup.S) = Multiplicative.ofAdd (9 : ZMod 12) ∧
        (∀ z : Group.Abelianization SL(2, ℤ),
          (Group.Abelianization.of ModularGroup.T) ^ (Multiplicative.toAdd (f z)).val = z) ∧
        (∀ x : Multiplicative (ZMod 12),
          f ((Group.Abelianization.of ModularGroup.T) ^ (Multiplicative.toAdd x).val) = x) := by
  have hChar1 : sl2CharFn 1 = 0 := by decide
  let H_hom : Subgroup SL(2, ℤ) :=
    { carrier := { h : SL(2, ℤ) | ∀ g : SL(2, ℤ),
        sl2CharFn (g * h) = sl2CharFn g + sl2CharFn h ∧
          sl2CharFn (g * h⁻¹) = sl2CharFn g - sl2CharFn h }
      one_mem' := fun g ↦ by simp [hChar1]
      mul_mem' := fun {a b} ha hb g ↦ by
        have hab : sl2CharFn (a * b) = sl2CharFn a + sl2CharFn b := (hb a).1
        refine ⟨by rw [← mul_assoc, (hb (g * a)).1, (ha g).1, hab, add_assoc], ?_⟩
        rw [mul_inv_rev, ← mul_assoc, (ha (g * b⁻¹)).2, (hb g).2, hab]
        abel
      inv_mem' := fun {a} ha g ↦ by
        have hainv : sl2CharFn a⁻¹ = -sl2CharFn a := by simpa [hChar1] using (ha 1).2
        simp [hainv, (ha g).2, (ha g).1, sub_eq_add_neg] }
  have hS_H : ModularGroup.S ∈ H_hom := by
    have hcS : sl2CharFn ModularGroup.S = 9 := by decide
    intro g
    refine ⟨by rw [sl2CharFn_mul_S, hcS], ?_⟩
    have hSinv : ModularGroup.S⁻¹ = ModularGroup.S * ModularGroup.S * ModularGroup.S := by decide
    rw [hSinv, ← mul_assoc, ← mul_assoc, sl2CharFn_mul_S, sl2CharFn_mul_S, sl2CharFn_mul_S, hcS]
    have h27 : (9 : ZMod 12) + 9 + 9 = -9 := by decide
    linear_combination h27
  have hT_H : ModularGroup.T ∈ H_hom := by
    have hcT : sl2CharFn ModularGroup.T = 1 := by decide
    intro g
    refine ⟨by rw [sl2CharFn_mul_T, hcT], ?_⟩
    have hTinv := sl2CharFn_mul_T (g * ModularGroup.T⁻¹)
    rw [mul_assoc, inv_mul_cancel, mul_one] at hTinv
    rw [hcT]
    linear_combination -hTinv
  have hH_top : H_hom = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← closure_S_T_eq_top, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hS_H
    · exact hT_H
  let χ : SL(2, ℤ) →* Multiplicative (ZMod 12) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (sl2CharFn g)
      map_one' := by rw [hChar1, ofAdd_zero]
      map_mul' := fun g h ↦ by
        have hh : h ∈ H_hom := hH_top ▸ Subgroup.mem_top h
        rw [(hh g).1, ofAdd_add] }
  let toZ12 : Group.Abelianization SL(2, ℤ) →* Multiplicative (ZMod 12) :=
    Group.Abelianization.lift χ
  let tAb : Group.Abelianization SL(2, ℤ) := Group.Abelianization.of ModularGroup.T
  let sAb : Group.Abelianization SL(2, ℤ) := Group.Abelianization.of ModularGroup.S
  have hs4 : sAb ^ 4 = 1 := by
    change Group.Abelianization.of ModularGroup.S ^ 4 = 1
    rw [← map_pow, show ModularGroup.S ^ 4 = 1 by decide, map_one]
  have hst : sAb * tAb ^ 3 = 1 := by
    have hrel : sAb ^ 2 = (sAb * tAb) ^ 3 := by
      change Group.Abelianization.of ModularGroup.S ^ 2 =
        (Group.Abelianization.of ModularGroup.S * Group.Abelianization.of ModularGroup.T) ^ 3
      rw [← map_pow, ← map_mul, ← map_pow,
        show ModularGroup.S ^ 2 = (ModularGroup.S * ModularGroup.T) ^ 3 by decide]
    rw [mul_pow, pow_succ sAb 2, mul_assoc] at hrel
    exact (mul_left_cancel (a := sAb ^ 2) (by rw [mul_one, ← hrel])).symm
  have ht12 : tAb ^ 12 = 1 := by
    have h4 : (sAb * tAb ^ 3) ^ 4 = 1 := by rw [hst, one_pow]
    rwa [mul_pow, hs4, one_mul, ← pow_mul] at h4
  have hs9 : sAb = tAb ^ 9 :=
    mul_right_cancel (b := tAb ^ 3) (by rw [hst, ← pow_add, ht12])
  let fromZ12 : Multiplicative (ZMod 12) →* Group.Abelianization SL(2, ℤ) :=
    { toFun := fun x ↦ tAb ^ (Multiplicative.toAdd x).val
      map_one' := by
        change tAb ^ (0 : ZMod 12).val = 1
        simp
      map_mul' := fun x y ↦ by
        let a := (Multiplicative.toAdd x).val
        let b := (Multiplicative.toAdd y).val
        change tAb ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) = tAb ^ a * tAb ^ b
        rw [ZMod.val_add, ← pow_add]
        conv_rhs => rw [← Nat.div_add_mod (a + b) 12]
        rw [pow_add, pow_mul, ht12, one_pow, one_mul] }
  have ht1 : toZ12 tAb = Multiplicative.ofAdd (1 : ZMod 12) :=
    congrArg Multiplicative.ofAdd (by decide : sl2CharFn ModularGroup.T = 1)
  have hs9' : toZ12 sAb = Multiplicative.ofAdd (9 : ZMod 12) :=
    congrArg Multiplicative.ofAdd (by decide : sl2CharFn ModularGroup.S = 9)
  have hcomp_id : fromZ12.comp toZ12 = MonoidHom.id _ := by
    refine Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g ↦ ?_)
    have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [closure_S_T_eq_top]
      exact Subgroup.mem_top g
    refine Subgroup.closure_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb])
      (fun _ _ ha ↦ by rw [map_inv, map_inv, ha]) hg
    rintro u (rfl | rfl)
    · change tAb ^ (sl2CharFn ModularGroup.S).val = sAb
      have hcS : (sl2CharFn ModularGroup.S).val = 9 := by decide
      rw [hcS, hs9]
    · change tAb ^ (sl2CharFn ModularGroup.T).val = tAb
      have hcT : (sl2CharFn ModularGroup.T).val = 1 := by decide
      rw [hcT, pow_one]
  refine ⟨toZ12, ht1, hs9', fun z ↦ DFunLike.congr_fun hcomp_id z, fun x ↦ ?_⟩
  rw [map_pow, ht1, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Explicit isomorphism `SL(2, ℤ)ᵃᵇ ≃* Multiplicative (ZMod 12)` sending `[T] ↦ 1` and
`[S] ↦ 9`. -/
def sl2AbelianizationMulEquiv : Group.Abelianization SL(2, ℤ) ≃* Multiplicative (ZMod 12) where
  toFun z := (Classical.choose exists_sl2AbelianizationHom) z
  invFun x := (Group.Abelianization.of ModularGroup.T) ^ (Multiplicative.toAdd x).val
  left_inv := (Classical.choose_spec exists_sl2AbelianizationHom).2.2.1
  right_inv := (Classical.choose_spec exists_sl2AbelianizationHom).2.2.2
  map_mul' := map_mul (Classical.choose exists_sl2AbelianizationHom)

/-- `sl2AbelianizationMulEquiv` sends `[T]` to `1 ∈ ZMod 12`. -/
@[scoped simp]
theorem sl2AbelianizationMulEquiv_mk_T :
    sl2AbelianizationMulEquiv (Group.Abelianization.of ModularGroup.T) =
      Multiplicative.ofAdd (1 : ZMod 12) :=
  (Classical.choose_spec exists_sl2AbelianizationHom).1

/-- `sl2AbelianizationMulEquiv` sends `[S]` to `9 ∈ ZMod 12`. -/
@[scoped simp]
theorem sl2AbelianizationMulEquiv_mk_S :
    sl2AbelianizationMulEquiv (Group.Abelianization.of ModularGroup.S) =
      Multiplicative.ofAdd (9 : ZMod 12) :=
  (Classical.choose_spec exists_sl2AbelianizationHom).2.1

/-- The abelianization `SL(2, ℤ)ᵃᵇ` has order `12`. -/
theorem card_abelianization_sl2 : Nat.card (Group.Abelianization SL(2, ℤ)) = 12 := by
  rw [Nat.card_congr sl2AbelianizationMulEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod 12

/-- First integral group homology `H₁(SL(2, ℤ); ℤ)` has cardinality `12`. -/
theorem card_groupHomology_one_sl2 :
    Nat.card (groupHomology (Rep.trivial ℤ SL(2, ℤ) ℤ) 1) = 12 := by
  rw [card_groupHomology_one_eq_card_abelianization, card_abelianization_sl2]

/-- Sharpness counterexample: the infinite elementary abelian `2`-group
`Multiplicative (ℕ →₀ ZMod 2)` has non-finitely-generated first integral homology `H₁(-; ℤ)`,
showing cocompactness (finite cell-orbit count) is indispensable for homological finiteness. -/
theorem not_module_finite_groupHomology_one_infElemTwoGroup :
    ¬ Module.Finite ℤ (groupHomology (Rep.trivial ℤ (Multiplicative (ℕ →₀ ZMod 2)) ℤ) 1) := by
  intro hfin
  let Γ := Multiplicative (ℕ →₀ ZMod 2)
  have _hfinAb : Module.Finite ℤ (Additive (Group.Abelianization Γ)) :=
    Module.Finite.equiv (h1TrivialIntLinearEquiv Γ)
  let φ : Additive (Group.Abelianization Γ) →+ (ℕ →₀ ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.toAdd (Group.Abelianization.lift (MonoidHom.id Γ) x.toMul)
      map_zero' := rfl
      map_add' := fun x y ↦ by
        change Multiplicative.toAdd (Group.Abelianization.lift (MonoidHom.id Γ) (x.toMul *
          y.toMul)) = _
        rw [map_mul, toAdd_mul] }
  have _hfinTarget : Module.Finite ℤ (ℕ →₀ ZMod 2) :=
    Module.Finite.of_surjective φ.toIntLinearMap fun y ↦
      ⟨Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd y)), rfl⟩
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := ℕ →₀ ZMod 2)
  let U : Finset ℕ := S.biUnion Finsupp.support
  let N : ℕ := U.sup _root_.id + 1
  let evalN : (ℕ →₀ ZMod 2) →ₗ[ℤ] ZMod 2 :=
    { toFun := fun f ↦ f N
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp }
  have hker : Submodule.span ℤ (S : Set (ℕ →₀ ZMod 2)) ≤ LinearMap.ker evalN := by
    rw [Submodule.span_le]
    intro f hf
    change f N = 0
    by_contra hne
    have hmemU : N ∈ U := Finset.mem_biUnion.2 ⟨f, hf, Finsupp.mem_support_iff.2 hne⟩
    have hle : N ≤ U.sup _root_.id := Finset.le_sup (f := _root_.id) hmemU
    omega
  rw [hS] at hker
  have hzero : evalN (Finsupp.single N (1 : ZMod 2)) = 0 := hker Submodule.mem_top
  change (Finsupp.single N (1 : ZMod 2)) N = 0 at hzero
  rw [Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

end AbelianizationAndSharpness

end Algebra.ArithmeticGroups.ArithmeticGroupHomology
