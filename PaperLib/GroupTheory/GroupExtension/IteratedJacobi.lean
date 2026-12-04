module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Iterated Jacobi Identity in Arbitrary Lie Rings

This module establishes the Ellis–Wiegold iterated Jacobi identity in arbitrary Lie rings `L`,
together with `ℤ`-multilinear realizations of left- and right-nested iterated Lie brackets on
`Fin (n + 1) → L`.

## Main declarations

* `LieRing.leftIter`, `LieRing.rightIter`: left- and right-nested iterated Lie brackets on
  `Fin (n + 1) → L`.
* `LieRing.ellisWiegoldLeftBracket`, `LieRing.ellisWiegoldJacobiTerm`,
  `LieRing.ellisWiegoldJacobiSum`: the $j$-th bracket factor, summand, and alternating sum for
  `1 ≤ n`.
* `LieRing.ellisWiegoldJacobiSum_eq_zero`, `LieRing.lie_lie_add_lie_lie_add_lie_lie_eq_zero`:
  vanishing of the iterated Jacobi sum and its $n = 2$ cyclic specialization.
* `LieRing.leftIterMultilinear`, `LieRing.rightIterMultilinear`: `ℤ`-multilinear realizations of
  `LieRing.leftIter` and `LieRing.rightIter`.
-/

public section

namespace LieRing
section IteratedJacobi

/-- Left-nested iterated Lie bracket `⁅...⁅x 0, x 1⁆, ..., x n⁆` on `Fin (n + 1) → L`. -/
def leftIter {L : Type*} [LieRing L] : ∀ {n : ℕ}, (Fin (n + 1) → L) → L
  | 0, x => x 0
  | _ + 1, x => ⁅leftIter (x ∘ Fin.castSucc), x (Fin.last _)⁆

/-- Right-nested iterated Lie bracket `⁅x 0, ⁅x 1, ..., x n⁆...⁆` on `Fin (n + 1) → L`. -/
def rightIter {L : Type*} [LieRing L] : ∀ {n : ℕ}, (Fin (n + 1) → L) → L
  | 0, x => x 0
  | _ + 1, x => ⁅x 0, rightIter (x ∘ Fin.succ)⁆

@[simp, grind =]
theorem leftIter_zero {L : Type*} [LieRing L] (x : Fin 1 → L) : leftIter x = x 0 := by rfl

@[simp, grind =]
theorem leftIter_succ {L : Type*} [LieRing L] {n : ℕ} (x : Fin (n + 2) → L) :
    leftIter x = ⁅leftIter (x ∘ Fin.castSucc), x (Fin.last (n + 1))⁆ := by rfl

@[simp, grind =]
theorem rightIter_zero {L : Type*} [LieRing L] (x : Fin 1 → L) : rightIter x = x 0 := by rfl

@[simp, grind =]
theorem rightIter_succ {L : Type*} [LieRing L] {n : ℕ} (x : Fin (n + 2) → L) :
    rightIter x = ⁅x 0, rightIter (x ∘ Fin.succ)⁆ := by rfl

private theorem leftIter_congr {L : Type*} [LieRing L] {m n : ℕ} (h : m = n)
    {f : Fin (m + 1) → L} {g : Fin (n + 1) → L}
    (hfg : ∀ i : Fin (m + 1), f i = g ⟨i.1, by omega⟩) : leftIter f = leftIter g := by
  subst h; congr 1; funext i; exact hfg i

private theorem rightIter_congr {L : Type*} [LieRing L] {m n : ℕ} (h : m = n)
    {f : Fin (m + 1) → L} {g : Fin (n + 1) → L}
    (hfg : ∀ i : Fin (m + 1), f i = g ⟨i.1, by omega⟩) : rightIter f = rightIter g := by
  subst h; congr 1; funext i; exact hfg i

private theorem leftIter_cons_lie {L : Type*} [LieRing L] {m : ℕ} (x : Fin (m + 2) → L) :
    leftIter x = leftIter
      (fun i : Fin (m + 1) ↦ if i.1 = 0 then ⁅x 0, x 1⁆ else x ⟨i.1 + 1, by omega⟩) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [leftIter_succ, leftIter_succ]
    refine congrArg₂ (⁅·, ·⁆)
      ((ih (x ∘ Fin.castSucc)).trans (leftIter_congr rfl fun i ↦ ?_)) (by simp [Fin.last])
    by_cases hi : i.1 = 0
    · simp [hi]
    · simp [hi, show i ≠ 0 from fun h ↦ hi (congrArg Fin.val h)]

/-- Left-hand iterated bracket factor in the $j$-th term of the Ellis–Wiegold Jacobi identity on
`x : Fin (n + 1) → L` (`1 ≤ n`). -/
def ellisWiegoldLeftBracket {L : Type*} [LieRing L] {n : ℕ} (_hn : 1 ≤ n)
    (x : Fin (n + 1) → L) (j : Fin (n + 1)) : L :=
  if _h0 : j.1 = 0 then rightIter (n := n - 1) (fun i ↦ x ⟨i.1 + 1, by omega⟩)
  else if _htop : j.1 = n then leftIter (n := n - 1) (fun i ↦ x ⟨i.1, by omega⟩)
  else ⁅rightIter (n := n - j.1 - 1) (fun i ↦ x ⟨j.1 + 1 + i.1, by omega⟩),
    leftIter (n := j.1 - 1) (fun i ↦ x ⟨i.1, by omega⟩)⁆

/-- Defining expression for `LieRing.ellisWiegoldLeftBracket`. -/
theorem ellisWiegoldLeftBracket_def {L : Type*} [LieRing L] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → L) (j : Fin (n + 1)) :
    ellisWiegoldLeftBracket hn x j =
      if _h0 : j.1 = 0 then rightIter (n := n - 1) (fun i ↦ x ⟨i.1 + 1, by omega⟩)
      else if _htop : j.1 = n then leftIter (n := n - 1) (fun i ↦ x ⟨i.1, by omega⟩)
      else ⁅rightIter (n := n - j.1 - 1) (fun i ↦ x ⟨j.1 + 1 + i.1, by omega⟩),
        leftIter (n := j.1 - 1) (fun i ↦ x ⟨i.1, by omega⟩)⁆ := by rfl

/-- The $j$-th summand `⁅ellisWiegoldLeftBracket hn x j, x j⁆` in the Ellis–Wiegold Jacobi
identity. -/
def ellisWiegoldJacobiTerm {L : Type*} [LieRing L] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → L) (j : Fin (n + 1)) : L :=
  ⁅ellisWiegoldLeftBracket hn x j, x j⁆

/-- Defining expression for `LieRing.ellisWiegoldJacobiTerm`. -/
theorem ellisWiegoldJacobiTerm_def {L : Type*} [LieRing L] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → L) (j : Fin (n + 1)) :
    ellisWiegoldJacobiTerm hn x j = ⁅ellisWiegoldLeftBracket hn x j, x j⁆ := by rfl

/-- The Ellis–Wiegold iterated Jacobi alternating sum over `Fin (n + 1)` (`1 ≤ n`). -/
def ellisWiegoldJacobiSum {L : Type*} [LieRing L] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → L) : L :=
  ∑ j : Fin (n + 1), ellisWiegoldJacobiTerm hn x j

/-- Defining expression for `LieRing.ellisWiegoldJacobiSum`. -/
theorem ellisWiegoldJacobiSum_def {L : Type*} [LieRing L] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → L) :
    ellisWiegoldJacobiSum hn x = ∑ j : Fin (n + 1), ellisWiegoldJacobiTerm hn x j := by rfl

/-- **Ellis–Wiegold Iterated Jacobi Identity**: for all `1 ≤ n` and `x : Fin (n + 1) → L` in
any Lie ring `L`, `ellisWiegoldJacobiSum hn x = 0`. -/
theorem ellisWiegoldJacobiSum_eq_zero {L : Type*} [LieRing L] :
    ∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → L), ellisWiegoldJacobiSum hn x = 0
  | 0, hn, _ => by omega
  | 1, _, x => by
    rw [ellisWiegoldJacobiSum_def, Fin.sum_univ_two]
    have h0 : ellisWiegoldJacobiTerm (le_refl 1) x 0 = ⁅x 1, x 0⁆ := by
      simp [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket]
    have h1 : ellisWiegoldJacobiTerm (le_refl 1) x 1 = ⁅x 0, x 1⁆ := by
      simp [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket]
    rw [h0, h1, ← lie_skew (x 0) (x 1), add_neg_cancel]
  | n + 2, _, x => by
    have hn : 1 ≤ n + 1 := by omega
    have hn' : 1 ≤ n + 2 := by omega
    let y : Fin (n + 2) → L :=
      fun i ↦ if i.1 = 0 then ⁅x 0, x 1⁆ else x ⟨i.1 + 1, by omega⟩
    let R : L := rightIter (n := n) (fun i : Fin (n + 1) ↦ x ⟨i.1 + 2, by omega⟩)
    have hterm0 : ellisWiegoldJacobiTerm hn' x 0 = ⁅⁅x 1, R⁆, x 0⁆ := by
      simp only [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket, Fin.val_zero, ↓reduceDIte]; rfl
    have h1val : (1 : Fin (n + 3)).1 = 1 :=
      (Fin.val_one' (n + 3)).trans (Nat.mod_eq_of_lt (by omega))
    have hterm1 : ellisWiegoldJacobiTerm hn' x 1 = ⁅⁅R, x 0⁆, x 1⁆ := by
      rw [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket,
        dite_eq_right (by simp : ¬ (1 : Fin (n + 3)).1 = 0),
        dite_eq_right (by simp : ¬ (1 : Fin (n + 3)).1 = n + 2)]
      have hR : rightIter (n := (n + 2) - (1 : Fin (n + 3)).1 - 1)
          (fun i ↦ x ⟨(1 : Fin (n + 3)).1 + 1 + i.1, by omega⟩) = R :=
        rightIter_congr (by rw [h1val]; omega) fun i ↦ congrArg x (Fin.ext (by
          simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 3)]; omega))
      rw [hR]; rfl
    have hy0 : ellisWiegoldJacobiTerm hn y 0 = ⁅R, ⁅x 0, x 1⁆⁆ := by
      simp only [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket, Fin.val_zero, ↓reduceDIte]
      rw [rightIter_congr rfl (g := fun i : Fin (n + 1) ↦ x ⟨i.1 + 2, by omega⟩) fun i ↦ by
        simp [y]]; rfl
    have hy0_eq : ellisWiegoldJacobiTerm hn y 0 =
        ellisWiegoldJacobiTerm hn' x 1 + ellisWiegoldJacobiTerm hn' x 0 := by
      rw [hy0, hterm1, hterm0, leibniz_lie, ← lie_skew (x 1) R, neg_lie,
        lie_skew (x 0) ⁅R, x 1⁆, add_comm]
    have hsucc (k : Fin (n + 1)) :
        ellisWiegoldJacobiTerm hn' x k.succ.succ = ellisWiegoldJacobiTerm hn y k.succ := by
      rw [ellisWiegoldJacobiTerm, ellisWiegoldJacobiTerm]
      have hyk : y k.succ = x k.succ.succ := by simp [y]; rfl
      rw [hyk]; refine congrArg (⁅·, x k.succ.succ⁆) ?_
      rw [ellisWiegoldLeftBracket, ellisWiegoldLeftBracket,
        dite_eq_right (by simp : ¬ k.succ.succ.1 = 0), dite_eq_right (by simp : ¬ k.succ.1 = 0)]
      have hk1 : k.succ.1 = k.1 + 1 := rfl
      have hk2 : k.succ.succ.1 = k.1 + 2 := rfl
      by_cases htop : k.1 = n
      · rw [dite_eq_left (by simp [htop]), dite_eq_left (by simp [htop])]
        refine (leftIter_congr rfl (f := fun i : Fin (n + 2) ↦ x ⟨i.1, by omega⟩)
          (g := fun i : Fin (n + 2) ↦ x ⟨i.1, by omega⟩) (fun _ ↦ rfl)).trans
          ((leftIter_cons_lie _).trans (leftIter_congr (m := n) (n := (n + 1) - 1) rfl
            (g := fun i : Fin ((n + 1) - 1 + 1) ↦ y ⟨i.1, by omega⟩) fun i ↦ by
            by_cases hi : i.1 = 0 <;> simp [y, hi]))
      · rw [dite_eq_right (by simp [htop]), dite_eq_right (by simp [htop])]
        have hR : rightIter (n := (n + 2) - k.succ.succ.1 - 1)
            (fun i ↦ x ⟨k.succ.succ.1 + 1 + i.1, by omega⟩) =
            rightIter (n := (n + 1) - k.succ.1 - 1)
              (fun i ↦ y ⟨k.succ.1 + 1 + i.1, by omega⟩) :=
          rightIter_congr (by rw [hk1, hk2]; omega) fun i ↦ by
            dsimp [y]; rw [ite_eq_right (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega)
        have hL := (leftIter_congr (by rw [hk2]; omega : k.succ.succ.1 - 1 = k.1 + 1)
            (f := fun i : Fin (k.succ.succ.1 - 1 + 1) ↦ x ⟨i.1, by omega⟩)
            (g := fun i : Fin (k.1 + 2) ↦ x ⟨i.1, by have := i.2; omega⟩) (fun _ ↦ rfl)).trans
          ((leftIter_cons_lie (fun i : Fin (k.1 + 2) ↦ x ⟨i.1, by have := i.2; omega⟩)).trans
            (leftIter_congr (by rw [hk1]; omega)
              (g := fun i : Fin (k.succ.1 - 1 + 1) ↦ y ⟨i.1, by omega⟩)
              (fun i ↦ by by_cases hi : i.1 = 0 <;> simp [y, hi])))
        rw [hR, hL]
    rw [ellisWiegoldJacobiSum_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    rw [Finset.sum_congr rfl fun k _ ↦ hsucc k, ← add_assoc,
      add_comm (ellisWiegoldJacobiTerm hn' x 0), ← hy0_eq, ← Fin.sum_univ_succ,
      ← ellisWiegoldJacobiSum_def]
    exact ellisWiegoldJacobiSum_eq_zero hn y

/-- The `n = 2` (`Fin 3`) specialization of `ellisWiegoldJacobiSum_eq_zero`:
`⁅⁅a, b⁆, c⁆ + ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆ = 0` in any `LieRing L`. -/
theorem lie_lie_add_lie_lie_add_lie_lie_eq_zero {L : Type*} [LieRing L] (a b c : L) :
    ⁅⁅a, b⁆, c⁆ + ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆ = 0 := by
  have h := ellisWiegoldJacobiSum_eq_zero (n := 2) (by omega) ![a, b, c]
  rw [ellisWiegoldJacobiSum_def, Fin.sum_univ_three] at h
  have h0 : ellisWiegoldJacobiTerm (n := 2) (by omega) ![a, b, c] 0 = ⁅⁅b, c⁆, a⁆ := by
    simp [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket]
  have h1 : ellisWiegoldJacobiTerm (n := 2) (by omega) ![a, b, c] 1 = ⁅⁅c, a⁆, b⁆ := by
    simp [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket]
  have h2 : ellisWiegoldJacobiTerm (n := 2) (by omega) ![a, b, c] 2 = ⁅⁅a, b⁆, c⁆ := by
    simp [ellisWiegoldJacobiTerm, ellisWiegoldLeftBracket]
  rw [h0, h1, h2] at h; simpa [add_assoc, add_comm, add_left_comm] using h

private lemma update_castSucc_comp {L : Type*} {n : ℕ} [DecidableEq (Fin (n + 2))]
    (x : Fin (n + 2) → L) (j : Fin (n + 1)) (u : L) :
    Function.update x j.castSucc u ∘ Fin.castSucc = Function.update (x ∘ Fin.castSucc) j u :=
  funext fun k ↦ by by_cases hkj : k = j <;> simp [hkj, Function.update]

private lemma update_succ_comp {L : Type*} {n : ℕ} [DecidableEq (Fin (n + 2))]
    (x : Fin (n + 2) → L) (j : Fin (n + 1)) (u : L) :
    Function.update x j.succ u ∘ Fin.succ = Function.update (x ∘ Fin.succ) j u :=
  funext fun k ↦ by by_cases hkj : k = j <;> simp [hkj, Function.update]

/-- `ℤ`-multilinear map realizing `LieRing.leftIter` on `Fin (n + 1) → L`. -/
def leftIterMultilinear (L : Type*) [LieRing L] :
    ∀ n : ℕ, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (n + 1) ↦ L) L
  | 0 =>
    { toFun := fun x ↦ x 0
      map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp }
  | n + 1 =>
    let prev := leftIterMultilinear L n
    { toFun := fun x ↦ ⁅prev (x ∘ Fin.castSucc), x (Fin.last (n + 1))⁆
      map_update_add' := fun x i _ _ ↦ by
        have hlast (u : L) : Function.update x (Fin.last (n + 1)) u ∘ Fin.castSucc =
            x ∘ Fin.castSucc := funext fun j ↦ Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _
        rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · simp [hlast, lie_add]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
          have hl (u : L) : Function.update x j.castSucc u (Fin.last (n + 1)) =
              x (Fin.last (n + 1)) := Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _
          simp_rw [hl, update_castSucc_comp, prev.map_update_add, add_lie]
      map_update_smul' := fun x i _ _ ↦ by
        have hlast (u : L) : Function.update x (Fin.last (n + 1)) u ∘ Fin.castSucc =
            x ∘ Fin.castSucc := funext fun j ↦ Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _
        rcases Fin.eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · simp [hlast]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
          have hl (u : L) : Function.update x j.castSucc u (Fin.last (n + 1)) =
              x (Fin.last (n + 1)) := Function.update_of_ne (Fin.castSucc_lt_last j).ne' _ _
          simp_rw [hl, update_castSucc_comp, prev.map_update_smul, RingHom.id_apply, smul_lie] }

@[simp, grind =]
theorem leftIterMultilinear_apply {L : Type*} [LieRing L] (n : ℕ) (x : Fin (n + 1) → L) :
    leftIterMultilinear L n x = leftIter x := by
  induction n with | zero => rfl | succ _ ih => simp [leftIterMultilinear, leftIter_succ, ih]

/-- `ℤ`-multilinear map realizing `LieRing.rightIter` on `Fin (n + 1) → L`. -/
def rightIterMultilinear (L : Type*) [LieRing L] :
    ∀ n : ℕ, MultilinearMap (RingHom.id ℤ) (fun _ : Fin (n + 1) ↦ L) L
  | 0 =>
    { toFun := fun x ↦ x 0
      map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp }
  | n + 1 =>
    let prev := rightIterMultilinear L n
    { toFun := fun x ↦ ⁅x 0, prev (x ∘ Fin.succ)⁆
      map_update_add' := fun x i _ _ ↦ by
        have hzero (u : L) : Function.update x 0 u ∘ Fin.succ = x ∘ Fin.succ :=
          funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _
        cases i using Fin.cases with
        | zero => simp [hzero, add_lie]
        | succ j =>
          have hz (u : L) : Function.update x j.succ u 0 = x 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          simp_rw [hz, update_succ_comp, prev.map_update_add, lie_add]
      map_update_smul' := fun x i _ _ ↦ by
        have hzero (u : L) : Function.update x 0 u ∘ Fin.succ = x ∘ Fin.succ :=
          funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _
        cases i using Fin.cases with
        | zero => simp [hzero]
        | succ j =>
          have hz (u : L) : Function.update x j.succ u 0 = x 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          simp_rw [hz, update_succ_comp, prev.map_update_smul, RingHom.id_apply, lie_smul] }

@[simp, grind =]
theorem rightIterMultilinear_apply {L : Type*} [LieRing L] (n : ℕ) (x : Fin (n + 1) → L) :
    rightIterMultilinear L n x = rightIter x := by
  induction n with | zero => rfl | succ _ ih => simp [rightIterMultilinear, rightIter_succ, ih]

end IteratedJacobi
end LieRing

end
