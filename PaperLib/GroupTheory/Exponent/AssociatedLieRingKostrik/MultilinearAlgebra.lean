/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Notation.Bracket
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Finite Multilinear Associative Algebra and Magnus Homomorphism over `ZMod p`

This module constructs the finite multilinear associative algebra `MLAlg p` over `ZMod p` spanned
by duplicate-free words in `Fin p`, defines the multilinear Magnus homomorphism
`magnusHom p : FreeGroup (Fin p) →* (MLAlg p)ˣ`, and computes its action on left-normed
commutators and on the polarized `p`-th power word `polarizedPowWord p`.

## Main definitions and theorems

* `MLWord p` and `MLAlg p`: duplicate-free words in `Fin p` and their finite-support `ZMod p`-span,
  endowed with the ring instance `instRingMLAlg p`.
* `mlX i`, `mlGenUnit i`, and `magnusHom p`: the generators `X_i` (`X_i^2 = 0`) and the Magnus
  homomorphism `FreeGroup (Fin p) →* (MLAlg p)ˣ` sending `FreeGroup.of i ↦ 1 + X_i`.
* `MLMinLen`, `MLExactSupp`, `leftNormedComm`, and `leftNormedML`: length and support filtrations
  on `MLAlg p`, showing `magnusHom p (leftNormedComm _) = 1 + leftNormedML _` with leading
  coefficient `1` on the matching word (`leftNormedML_apply_cons_head`).
* `projFree S` and `polarizedPowWord p`: coordinate projections on `FreeGroup (Fin p)` and the
  inclusion–exclusion polarization of `(x_0 ⋯ x_{p-1})^p`, with `magnusHom_polarizedPowWord`.

All proofs use standard Lean axioms.
-/

public section

namespace GroupTheory.EngelNobelingPrimeGraph

open Subgroup
open scoped commutatorElement

/-- Words without duplicate letters from `Fin p`. -/
abbrev MLWord (p : ℕ) := { l : List (Fin p) // l.Nodup }

/-- Finite multilinear associative algebra over `ZMod p` spanned by `MLWord p`. -/
@[ext]
structure MLAlg (p : ℕ) where
  /-- Underlying finitely supported coefficient map on duplicate-free words. -/
  toFinsupp : MLWord p →₀ ZMod p

/-- Coefficient evaluation of an element of `MLAlg p` on a duplicate-free word. -/
instance instCoeFunMLAlg (p : ℕ) : CoeFun (MLAlg p) (fun _ ↦ MLWord p → ZMod p) :=
  ⟨fun a ↦ a.toFinsupp⟩

/-- Concatenation product on underlying `Finsupp`s, vanishing on overlapping words. -/
noncomputable def mlMulF {p : ℕ} (a b : MLWord p →₀ ZMod p) : MLWord p →₀ ZMod p := by
  classical
  exact a.sum fun u cu ↦ b.sum fun v cv ↦
    if h : u.1.Disjoint v.1 then
      Finsupp.single ⟨u.1 ++ v.1, List.nodup_append.mpr ⟨u.2, v.2, List.disjoint_iff_ne.mp h⟩⟩
        (cu * cv)
    else 0

/-- Multiplicative unit `1` on underlying `Finsupp`, supported on the empty word `[]`. -/
noncomputable def mlOneF (p : ℕ) : MLWord p →₀ ZMod p :=
  Finsupp.single ⟨[], List.nodup_nil⟩ 1

private lemma mlMulF_single {p : ℕ} (u v : MLWord p) (cu cv : ZMod p)
    [Decidable (u.1.Disjoint v.1)] :
    mlMulF (Finsupp.single u cu) (Finsupp.single v cv) =
      if h : u.1.Disjoint v.1 then
        Finsupp.single ⟨u.1 ++ v.1, List.nodup_append.mpr ⟨u.2, v.2, List.disjoint_iff_ne.mp h⟩⟩
          (cu * cv)
      else 0 := by
  classical
  unfold mlMulF
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    · split_ifs <;> simp
    · split_ifs <;> simp
  · rw [Finsupp.sum_single_index]
    · split_ifs <;> simp
    · split_ifs <;> simp

private lemma mlMulF_add_left {p : ℕ} (a₁ a₂ b : MLWord p →₀ ZMod p) :
    mlMulF (a₁ + a₂) b = mlMulF a₁ b + mlMulF a₂ b := by
  classical
  unfold mlMulF
  rw [Finsupp.sum_add_index']
  · intro u
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs <;> simp
  · intro u c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun v _ ↦ ?_
    split_ifs <;> simp [add_mul, Finsupp.single_add]

private lemma mlMulF_add_right {p : ℕ} (a b₁ b₂ : MLWord p →₀ ZMod p) :
    mlMulF a (b₁ + b₂) = mlMulF a b₁ + mlMulF a b₂ := by
  classical
  unfold mlMulF
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun u _ ↦ ?_
  rw [Finsupp.sum_add_index']
  · intro v; split_ifs <;> simp
  · intro v c₁ c₂; split_ifs <;> simp [mul_add, Finsupp.single_add]

private lemma mlMulF_one_left {p : ℕ} (a : MLWord p →₀ ZMod p) : mlMulF (mlOneF p) a = a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp [mlMulF]
  | add x y hx hy => rw [mlMulF_add_right, hx, hy]
  | single v cv =>
    unfold mlOneF; rw [mlMulF_single]
    have hdisj : ([] : List (Fin p)).Disjoint v.1 := by simp
    simp only [hdisj, ↓reduceDIte, one_mul, List.nil_append, Subtype.coe_eta]

private lemma mlMulF_one_right {p : ℕ} (a : MLWord p →₀ ZMod p) : mlMulF a (mlOneF p) = a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp [mlMulF]
  | add x y hx hy => rw [mlMulF_add_left, hx, hy]
  | single u cu =>
    unfold mlOneF; rw [mlMulF_single]
    have hdisj : u.1.Disjoint ([] : List (Fin p)) := by simp
    simp only [hdisj, ↓reduceDIte, mul_one, List.append_nil, Subtype.coe_eta]

private lemma mlMulF_assoc {p : ℕ} (a b c : MLWord p →₀ ZMod p) :
    mlMulF (mlMulF a b) c = mlMulF a (mlMulF b c) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp [mlMulF]
  | add x y hx hy => simp only [mlMulF_add_left, hx, hy]
  | single u cu =>
    induction b using Finsupp.induction_linear with
    | zero => simp [mlMulF]
    | add x y hx hy => simp only [mlMulF_add_left, mlMulF_add_right, hx, hy]
    | single v cv =>
      induction c using Finsupp.induction_linear with
      | zero => simp [mlMulF]
      | add x y hx hy => simp only [mlMulF_add_right, hx, hy]
      | single w cw =>
        rw [mlMulF_single, mlMulF_single]
        by_cases huv : u.1.Disjoint v.1
        · by_cases hvw : v.1.Disjoint w.1
          · simp only [huv, hvw, ↓reduceDIte, mlMulF_single]
            have hiff : (u.1 ++ v.1).Disjoint w.1 ↔ u.1.Disjoint (v.1 ++ w.1) := by
              constructor <;> intro h x hx₁ hx₂
              · rcases List.mem_append.mp hx₂ with hv | hw
                · exact huv hx₁ hv
                · exact h (List.mem_append_left v.1 hx₁) hw
              · rcases List.mem_append.mp hx₁ with hu | hv
                · exact h hu (List.mem_append_right v.1 hx₂)
                · exact hvw hv hx₂
            by_cases huw : (u.1 ++ v.1).Disjoint w.1
            · simp only [huw, hiff.mp huw, ↓reduceDIte, mul_assoc]
              congr 1; exact Subtype.ext (List.append_assoc u.1 v.1 w.1)
            · simp [huw, mt hiff.mpr huw]
          · simp only [huv, hvw, ↓reduceDIte, mlMulF_single]
            have hnot : ¬ (u.1 ++ v.1).Disjoint w.1 := fun h ↦
              hvw fun x hv hw ↦ h (List.mem_append_right u.1 hv) hw
            simp [mlMulF, hnot]
        · simp only [huv, ↓reduceDIte]
          split_ifs with hvw
          · rw [mlMulF_single]
            have hnot : ¬ u.1.Disjoint (v.1 ++ w.1) := fun h ↦
              huv fun x hu hv ↦ h hu (List.mem_append_left w.1 hv)
            simp [mlMulF, hnot]
          · simp [mlMulF]

/-- Ring instance on `MLAlg p` with concatenation multiplication killing repeated letters. -/
noncomputable instance instRingMLAlg (p : ℕ) : Ring (MLAlg p) where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩
  add_assoc a b c := by apply MLAlg.ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add a := by apply MLAlg.ext; exact zero_add _
  add_zero a := by apply MLAlg.ext; exact add_zero _
  nsmul n a := ⟨n • a.toFinsupp⟩
  nsmul_zero a := by apply MLAlg.ext; exact zero_nsmul _
  nsmul_succ n a := by apply MLAlg.ext; exact succ_nsmul _ _
  neg a := ⟨-a.toFinsupp⟩
  zsmul n a := ⟨n • a.toFinsupp⟩
  zsmul_zero' a := by apply MLAlg.ext; exact zero_zsmul _
  zsmul_succ' n a := by
    apply MLAlg.ext; exact (inferInstance : AddCommGroup (MLWord p →₀ ZMod p)).zsmul_succ' n _
  zsmul_neg' n a := by
    apply MLAlg.ext; exact (inferInstance : AddCommGroup (MLWord p →₀ ZMod p)).zsmul_neg' n _
  neg_add_cancel a := by apply MLAlg.ext; exact neg_add_cancel _
  add_comm a b := by apply MLAlg.ext; exact add_comm _ _
  sub a b := ⟨a.toFinsupp - b.toFinsupp⟩
  sub_eq_add_neg a b := by apply MLAlg.ext; exact sub_eq_add_neg _ _
  mul a b := ⟨mlMulF a.toFinsupp b.toFinsupp⟩
  one := ⟨mlOneF p⟩
  mul_assoc a b c := by apply MLAlg.ext; exact mlMulF_assoc _ _ _
  one_mul a := by apply MLAlg.ext; exact mlMulF_one_left _
  mul_one a := by apply MLAlg.ext; exact mlMulF_one_right _
  left_distrib a b c := by apply MLAlg.ext; exact mlMulF_add_right _ _ _
  right_distrib a b c := by apply MLAlg.ext; exact mlMulF_add_left _ _ _
  zero_mul a := by apply MLAlg.ext; change mlMulF 0 a.toFinsupp = 0; simp [mlMulF]
  mul_zero a := by apply MLAlg.ext; change mlMulF a.toFinsupp 0 = 0; simp [mlMulF]

/-- Evaluation of `0` in `MLAlg p`. -/
@[simp] theorem mlAlg_zero_apply {p : ℕ} (w : MLWord p) : (0 : MLAlg p) w = 0 := rfl

/-- Evaluation of `a + b` in `MLAlg p`. -/
@[simp] theorem mlAlg_add_apply {p : ℕ} (a b : MLAlg p) (w : MLWord p) :
    (a + b) w = a w + b w := rfl

/-- Evaluation of `-a` in `MLAlg p`. -/
@[simp] theorem mlAlg_neg_apply {p : ℕ} (a : MLAlg p) (w : MLWord p) :
    (-a) w = -(a w) := rfl

/-- Evaluation of `a - b` in `MLAlg p`. -/
@[simp] theorem mlAlg_sub_apply {p : ℕ} (a b : MLAlg p) (w : MLWord p) :
    (a - b) w = a w - b w := rfl

/-- Evaluation of a finite sum in `MLAlg p`. -/
@[simp] theorem mlAlg_sum_apply {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MLAlg p)
    (w : MLWord p) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, mlAlg_add_apply, ih, Finset.sum_insert ha]

private lemma mlAlg_nsmul_apply {p : ℕ} (n : ℕ) (a : MLAlg p) (w : MLWord p) :
    (n • a) w = n • a w := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, mlAlg_add_apply, ih]

/-- Evaluation of an integer multiple in `MLAlg p`. -/
theorem mlAlg_zsmul_apply {p : ℕ} (k : ℤ) (a : MLAlg p) (w : MLWord p) :
    (k • a) w = (k : ZMod p) * a w := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, mlAlg_nsmul_apply, nsmul_eq_mul, Int.cast_natCast]
  | negSucc n =>
    rw [negSucc_zsmul, mlAlg_neg_apply, mlAlg_nsmul_apply, nsmul_eq_mul, Int.cast_negSucc, neg_mul]

/-- The multiplicative unit `1 : MLAlg p` has coefficient `0` on every nonempty word. -/
@[simp] theorem mlAlg_one_apply_cons {p : ℕ} (i : Fin p) (ls : List (Fin p))
    (hnd : (i :: ls).Nodup) : (1 : MLAlg p) ⟨i :: ls, hnd⟩ = 0 := by
  change (Finsupp.single (⟨[], List.nodup_nil⟩ : MLWord p) (1 : ZMod p)) ⟨i :: ls, hnd⟩ = 0
  exact Finsupp.single_eq_of_ne (fun h ↦ List.cons_ne_nil i ls (congrArg Subtype.val h))

private lemma mlAlg_nsmul_eq_zero {p : ℕ} (a : MLAlg p) : p • a = 0 := by
  apply MLAlg.ext; ext w
  rw [mlAlg_nsmul_apply, mlAlg_zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The `i`-th generator `X_i` in `MLAlg p`. -/
noncomputable def mlX {p : ℕ} (i : Fin p) : MLAlg p :=
  ⟨Finsupp.single ⟨[i], List.nodup_singleton i⟩ 1⟩

private lemma mlX_mul_self {p : ℕ} (i : Fin p) : mlX i * mlX i = 0 := by
  classical
  apply MLAlg.ext
  change mlMulF (Finsupp.single ⟨[i], _⟩ 1) (Finsupp.single ⟨[i], _⟩ 1) = 0
  rw [mlMulF_single]
  have h : ¬ ([i] : List (Fin p)).Disjoint [i] := fun hd ↦
    hd (List.mem_singleton_self i) (List.mem_singleton_self i)
  simp only [h, ↓reduceDIte]

/-- Unit `1 + X_i ∈ (MLAlg p)ˣ` with inverse `1 - X_i`. -/
noncomputable def mlGenUnit {p : ℕ} (i : Fin p) : (MLAlg p)ˣ where
  val := 1 + mlX i
  inv := 1 - mlX i
  val_inv := by rw [mul_sub, mul_one, add_mul, one_mul, mlX_mul_self]; abel
  inv_val := by rw [mul_add, mul_one, sub_mul, one_mul, mlX_mul_self]; abel

/-- The multilinear Magnus homomorphism `FreeGroup (Fin p) →* (MLAlg p)ˣ`. -/
noncomputable def magnusHom (p : ℕ) : FreeGroup (Fin p) →* (MLAlg p)ˣ :=
  FreeGroup.lift mlGenUnit

private lemma mlMul_apply_ne_zero {p : ℕ} {a b : MLAlg p} {w : MLWord p} (hw : (a * b) w ≠ 0) :
    ∃ u v : MLWord p, a u ≠ 0 ∧ b v ≠ 0 ∧ u.1.Disjoint v.1 ∧ u.1 ++ v.1 = w.1 := by
  classical
  change (mlMulF a.toFinsupp b.toFinsupp) w ≠ 0 at hw
  unfold mlMulF at hw
  rw [Finsupp.sum_apply] at hw
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  dsimp only at hne
  rw [Finsupp.sum_apply] at hne
  obtain ⟨v, hv, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  dsimp only at hne'
  split_ifs at hne' with hdisj
  · refine ⟨u, v, Finsupp.mem_support_iff.mp hu, Finsupp.mem_support_iff.mp hv, hdisj, ?_⟩
    by_contra hne_eq
    exact hne' (Finsupp.single_eq_of_ne (fun h ↦ hne_eq (congrArg Subtype.val h.symm)))
  · exact absurd rfl hne'

private lemma mlX_mul_apply_cons {p : ℕ} (i j : Fin p) (b : MLAlg p) (ls : List (Fin p))
    (hl : (j :: ls).Nodup) :
    (mlX i * b) ⟨j :: ls, hl⟩ =
      if i = j then b ⟨ls, (List.nodup_cons.mp hl).2⟩ else 0 := by
  classical
  rcases b with ⟨bf⟩
  change (mlMulF (Finsupp.single ⟨[i], _⟩ 1) bf) ⟨j :: ls, hl⟩ = _
  induction bf using Finsupp.induction_linear with
  | zero => simp [mlMulF]
  | add x y hx hy =>
    rw [mlMulF_add_right, Finsupp.add_apply, Finsupp.add_apply, hx, hy]; split_ifs <;> simp
  | single v cv =>
    rw [mlMulF_single]
    by_cases hdisj : [i].Disjoint v.1
    · simp only [hdisj, ↓reduceDIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        by_cases hv : v = ⟨ls, (List.nodup_cons.mp hl).2⟩
        · subst hv
          have heq : (⟨[i] ++ ls, _⟩ : MLWord p) = ⟨i :: ls, hl⟩ := Subtype.ext rfl
          rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne (fun h ↦ hv (Subtype.ext (by
            simpa using (List.cons.inj (congrArg Subtype.val h)).2.symm))),
            Finsupp.single_eq_of_ne (Ne.symm hv)]
      · simp only [hij, ↓reduceIte]
        exact Finsupp.single_eq_of_ne (fun h ↦ hij (List.cons.inj (congrArg Subtype.val h)).1.symm)
    · simp only [hdisj, ↓reduceDIte, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hij
      · subst hij; symm
        refine Finsupp.single_eq_of_ne fun hv ↦ hdisj fun x hx hxv ↦ ?_
        rw [List.mem_singleton.mp hx, ← hv] at hxv
        exact (List.nodup_cons.mp hl).1 hxv
      · rfl

private lemma mul_mlX_apply_append {p : ℕ} (a : MLAlg p) (i b : Fin p) (ls : List (Fin p))
    (hl : (ls ++ [b]).Nodup) :
    (a * mlX i) ⟨ls ++ [b], hl⟩ =
      if i = b then a ⟨ls, (List.nodup_append.mp hl).1⟩ else 0 := by
  classical
  rcases a with ⟨af⟩
  change (mlMulF af (Finsupp.single ⟨[i], _⟩ 1)) ⟨ls ++ [b], hl⟩ = _
  induction af using Finsupp.induction_linear with
  | zero => simp [mlMulF]
  | add x y hx hy =>
    rw [mlMulF_add_left, Finsupp.add_apply, Finsupp.add_apply, hx, hy]; split_ifs <;> simp
  | single u cu =>
    rw [mlMulF_single]
    by_cases hdisj : u.1.Disjoint [i]
    · simp only [hdisj, ↓reduceDIte, mul_one]
      by_cases hib : i = b
      · subst hib; simp only [↓reduceIte]
        by_cases hu : u = ⟨ls, (List.nodup_append.mp hl).1⟩
        · subst hu
          have heq : (⟨ls ++ [i], _⟩ : MLWord p) = ⟨ls ++ [i], hl⟩ := Subtype.ext rfl
          rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne (fun h ↦
              hu (Subtype.ext (List.append_inj_left' (congrArg Subtype.val h.symm) rfl))),
            Finsupp.single_eq_of_ne (Ne.symm hu)]
      · simp only [hib, ↓reduceIte]
        refine Finsupp.single_eq_of_ne fun h ↦ hib ?_
        simpa using (List.append_inj_right' (congrArg Subtype.val h) rfl).symm
    · simp only [hdisj, ↓reduceDIte, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hib
      · subst hib; symm
        refine Finsupp.single_eq_of_ne fun hu ↦ hdisj fun x hxu hxi ↦ ?_
        rw [List.mem_singleton.mp hxi] at hxu; rw [← hu] at hxu
        exact (List.nodup_append.mp hl).2.2 i hxu i (List.mem_singleton_self i) rfl
      · rfl

/-- Minimum word-length predicate on `MLAlg p`. -/
def MLMinLen {p : ℕ} (k : ℕ) (a : MLAlg p) : Prop :=
  ∀ w : MLWord p, a w ≠ 0 → k ≤ w.1.length

/-- Zero satisfies `MLMinLen k` for every `k`. -/
theorem mlMinLen_zero {p k : ℕ} : MLMinLen k (0 : MLAlg p) := fun _ hw ↦ absurd rfl hw

/-- Every element of `MLAlg p` satisfies `MLMinLen 0`. -/
theorem mlMinLen_zero_all {p : ℕ} (a : MLAlg p) : MLMinLen 0 a := fun _ _ ↦ Nat.zero_le _

/-- Monotonicity of `MLMinLen` in the length threshold. -/
theorem mlMinLen_mono {p k m : ℕ} {a : MLAlg p} (h : k ≤ m) (ha : MLMinLen m a) :
    MLMinLen k a := fun w hw ↦ le_trans h (ha w hw)

/-- Negation preserves `MLMinLen k`. -/
theorem mlMinLen_neg {p k : ℕ} {a : MLAlg p} (ha : MLMinLen k a) :
    MLMinLen k (-a) := fun w hw ↦ ha w (by simpa using hw)

/-- Addition preserves `MLMinLen k`. -/
theorem mlMinLen_add {p k : ℕ} {a b : MLAlg p} (ha : MLMinLen k a) (hb : MLMinLen k b) :
    MLMinLen k (a + b) := fun w hw ↦
  if h : a w = 0 then hb w (by simpa [h] using hw) else ha w h

/-- Subtraction preserves `MLMinLen k`. -/
theorem mlMinLen_sub {p k : ℕ} {a b : MLAlg p} (ha : MLMinLen k a) (hb : MLMinLen k b) :
    MLMinLen k (a - b) := fun w hw ↦
  if h : a w = 0 then hb w (by simpa [h] using hw) else ha w h

/-- Multiplication adds minimum lengths in `MLAlg p`. -/
theorem mlMinLen_mul {p k m : ℕ} {a b : MLAlg p} (ha : MLMinLen k a) (hb : MLMinLen m b) :
    MLMinLen (k + m) (a * b) := by
  intro w hw
  obtain ⟨u, v, hu, hv, _, heq⟩ := mlMul_apply_ne_zero hw
  rw [← heq, List.length_append]
  exact Nat.add_le_add (ha u hu) (hb v hv)

/-- Any element of `MLAlg p` with minimum word length `p + 1` is `0`. -/
theorem mlMinLen_eq_zero {p : ℕ} {a : MLAlg p} (ha : MLMinLen (p + 1) a) : a = 0 := by
  apply MLAlg.ext; ext w; by_contra hw
  have h1 := ha w hw
  have h2 : w.1.length ≤ p := by simpa using w.2.length_le_card
  omega

/-- Powers multiply minimum lengths in `MLAlg p`. -/
theorem mlMinLen_pow {p k : ℕ} {a : MLAlg p} (ha : MLMinLen k a) :
    ∀ n : ℕ, MLMinLen (k * n) (a ^ n)
  | 0 => fun _ _ ↦ Nat.zero_le _
  | n + 1 => by rw [pow_succ, Nat.mul_succ]; exact mlMinLen_mul (mlMinLen_pow ha n) ha

/-- Every element of `FreeGroup (Fin p)` maps under `magnusHom p` to `1` plus length `≥ 1`. -/
theorem mlMinLen_one_magnusHom {p : ℕ} (g : FreeGroup (Fin p)) :
    MLMinLen 1 ((magnusHom p g : MLAlg p) - 1) := by
  induction g using FreeGroup.induction_on with
  | one => intro w hw; simp at hw
  | of i =>
    have hval : (magnusHom p (FreeGroup.of i) : MLAlg p) = 1 + mlX i := by
      simp [magnusHom, mlGenUnit]
    rw [hval, add_sub_cancel_left]
    intro w hw
    by_cases heq : (⟨[i], List.nodup_singleton i⟩ : MLWord p) = w
    · subst heq; simp
    · exact absurd (Finsupp.single_eq_of_ne (Ne.symm heq)) hw
  | inv_of i =>
    have hval : (magnusHom p (FreeGroup.of i)⁻¹ : MLAlg p) = 1 - mlX i := by
      simp [magnusHom, mlGenUnit]
    rw [hval, sub_sub_cancel_left]
    intro w hw
    by_cases heq : (⟨[i], List.nodup_singleton i⟩ : MLWord p) = w
    · subst heq; simp
    · have h0 : (mlX i) w = 0 := Finsupp.single_eq_of_ne (Ne.symm heq)
      exact absurd (by simp [h0]) hw
  | mul x y hx hy =>
    have hEq : (magnusHom p (x * y) : MLAlg p) - 1 =
        ((magnusHom p x : MLAlg p) - 1) + ((magnusHom p y : MLAlg p) - 1) +
        ((magnusHom p x : MLAlg p) - 1) * ((magnusHom p y : MLAlg p) - 1) := by
      rw [map_mul, Units.val_mul]; noncomm_ring
    rw [hEq]
    exact mlMinLen_add (mlMinLen_add hx hy)
      (fun w hw ↦ le_trans (by omega) (mlMinLen_mul hx hy w hw))

/-- Group commutators add minimum lengths under `magnusHom p`. -/
theorem mlMinLen_commutator_magnusHom {p k m : ℕ} {x y : FreeGroup (Fin p)}
    (hx : MLMinLen k ((magnusHom p x : MLAlg p) - 1))
    (hy : MLMinLen m ((magnusHom p y : MLAlg p) - 1)) :
    MLMinLen (k + m) ((magnusHom p ⁅x, y⁆ : MLAlg p) - 1) := by
  set u := magnusHom p x
  set v := magnusHom p y
  have hEq : ((⁅u, v⁆ : (MLAlg p)ˣ) : MLAlg p) - 1 =
      (((u : MLAlg p) - 1) * ((v : MLAlg p) - 1) - ((v : MLAlg p) - 1) * ((u : MLAlg p) - 1)) *
        ((u⁻¹ * v⁻¹ : (MLAlg p)ˣ) : MLAlg p) := by
    have h1 : ((u * v : (MLAlg p)ˣ) : MLAlg p) * ((u⁻¹ * v⁻¹ : (MLAlg p)ˣ) : MLAlg p) =
        ((⁅u, v⁆ : (MLAlg p)ˣ) : MLAlg p) := by
      rw [commutatorElement_def, ← Units.val_mul]; congr 1; group
    have h2 : ((v * u : (MLAlg p)ˣ) : MLAlg p) * ((u⁻¹ * v⁻¹ : (MLAlg p)ˣ) : MLAlg p) = 1 := by
      rw [← Units.val_mul]; have : v * u * (u⁻¹ * v⁻¹) = 1 := by group
      rw [this, Units.val_one]
    have h3 : ((u : MLAlg p) - 1) * ((v : MLAlg p) - 1) -
        ((v : MLAlg p) - 1) * ((u : MLAlg p) - 1) =
        ((u * v : (MLAlg p)ˣ) : MLAlg p) - ((v * u : (MLAlg p)ˣ) : MLAlg p) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [h3, sub_mul, h1, h2]
  rw [map_commutatorElement, hEq]
  have hdiff : MLMinLen (k + m) (((u : MLAlg p) - 1) * ((v : MLAlg p) - 1) -
      ((v : MLAlg p) - 1) * ((u : MLAlg p) - 1)) :=
    mlMinLen_sub (mlMinLen_mul hx hy) (by rw [Nat.add_comm]; exact mlMinLen_mul hy hx)
  simpa using mlMinLen_mul hdiff (fun _ _ ↦ Nat.zero_le _)

/-- Exact support predicate on `MLAlg p`: every word in the support has letter-set `S`. -/
def MLExactSupp {p : ℕ} (S : Finset (Fin p)) (a : MLAlg p) : Prop :=
  ∀ w : MLWord p, a w ≠ 0 → w.1.toFinset = S

/-- Zero satisfies `MLExactSupp S` for every `S`. -/
theorem mlExactSupp_zero {p : ℕ} (S : Finset (Fin p)) : MLExactSupp S (0 : MLAlg p) :=
  fun _ hw ↦ absurd rfl hw

/-- Addition preserves `MLExactSupp S`. -/
theorem mlExactSupp_add {p : ℕ} {S : Finset (Fin p)} {a b : MLAlg p}
    (ha : MLExactSupp S a) (hb : MLExactSupp S b) : MLExactSupp S (a + b) := fun w hw ↦
  if h : a w = 0 then hb w (by simpa [h] using hw) else ha w h

/-- Integer scalar multiplication preserves `MLExactSupp S`. -/
theorem mlExactSupp_zsmul {p : ℕ} {S : Finset (Fin p)} {a : MLAlg p}
    (ha : MLExactSupp S a) (k : ℤ) : MLExactSupp S (k • a) :=
  fun w hw ↦ ha w (fun h0 ↦ hw (by rw [mlAlg_zsmul_apply, h0, mul_zero]))

/-- Elements whose exact supports intersect multiply to `0` in `MLAlg p`. -/
theorem mlExactSupp_mul_eq_zero {p : ℕ} {S T : Finset (Fin p)} {a b : MLAlg p}
    (ha : MLExactSupp S a) (hb : MLExactSupp T b) (hne : (S ∩ T).Nonempty) : a * b = 0 := by
  apply MLAlg.ext; ext w; by_contra hw
  obtain ⟨u, v, hu, hv, hdisj, _⟩ := mlMul_apply_ne_zero hw
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_inter] at hi
  exact hdisj (by rw [← List.mem_toFinset, ha u hu]; exact hi.1)
    (by rw [← List.mem_toFinset, hb v hv]; exact hi.2)

private lemma mlExactSupp_mul {p : ℕ} {S T : Finset (Fin p)} {a b : MLAlg p}
    (ha : MLExactSupp S a) (hb : MLExactSupp T b) : MLExactSupp (S ∪ T) (a * b) := by
  intro w hw
  obtain ⟨u, v, hu, hv, _, heq⟩ := mlMul_apply_ne_zero hw
  rw [← heq, List.toFinset_append, ha u hu, hb v hv]

private lemma mlExactSupp_commutator_magnusHom {p : ℕ} {S T : Finset (Fin p)}
    {x y : FreeGroup (Fin p)} {a b : MLAlg p}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hx : (magnusHom p x : MLAlg p) = 1 + a) (hy : (magnusHom p y : MLAlg p) = 1 + b)
    (ha : MLExactSupp S a) (hb : MLExactSupp T b) :
    (magnusHom p ⁅x, y⁆ : MLAlg p) = 1 + (a * b - b * a) ∧
      MLExactSupp (S ∪ T) (a * b - b * a) := by
  have ha2 : a * a = 0 := mlExactSupp_mul_eq_zero ha ha (by simpa using hS)
  have hb2 : b * b = 0 := mlExactSupp_mul_eq_zero hb hb (by simpa using hT)
  have haba : a * b * a = 0 := mlExactSupp_mul_eq_zero (mlExactSupp_mul ha hb) ha
    (by obtain ⟨i, hi⟩ := hS; exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_union_left T hi, hi⟩⟩)
  have hbab : b * a * b = 0 := mlExactSupp_mul_eq_zero (mlExactSupp_mul hb ha) hb
    (by obtain ⟨i, hi⟩ := hT; exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_union_left S hi, hi⟩⟩)
  have hxu_inv : ((magnusHom p x)⁻¹ : (MLAlg p)ˣ).val = 1 - a := by
    have hmul : (magnusHom p x : MLAlg p) * (1 - a) = 1 := by
      rw [hx, mul_sub, mul_one, add_mul, one_mul, ha2]; abel
    simpa [← mul_assoc] using (congrArg (((magnusHom p x)⁻¹ : (MLAlg p)ˣ).val * ·) hmul).symm
  have hyu_inv : ((magnusHom p y)⁻¹ : (MLAlg p)ˣ).val = 1 - b := by
    have hmul : (magnusHom p y : MLAlg p) * (1 - b) = 1 := by
      rw [hy, mul_sub, mul_one, add_mul, one_mul, hb2]; abel
    simpa [← mul_assoc] using (congrArg (((magnusHom p y)⁻¹ : (MLAlg p)ˣ).val * ·) hmul).symm
  have hcomm : (magnusHom p ⁅x, y⁆ : MLAlg p) = 1 + (a * b - b * a) := by
    rw [map_commutatorElement, commutatorElement_def]
    simp only [Units.val_mul, hx, hy, hxu_inv, hyu_inv]
    have h1 : (1 + a) * (1 + b) = 1 + a + b + a * b := by noncomm_ring
    have h2 : (1 - a) * (1 - b) = 1 - a - b + a * b := by noncomm_ring
    rw [mul_assoc, h1, h2]
    have h3 : (1 + a + b + a * b) * (1 - a - b + a * b) =
        1 + a * b - b * a - a * a - b * b - a * (b * a) - a * (b * b) +
        a * (a * b) + b * (a * b) + a * (b * (a * b)) := by noncomm_ring
    have h_aba : a * (b * a) = 0 := by rw [← mul_assoc, haba]
    have h_aab : a * (a * b) = 0 := by rw [← mul_assoc, ha2, zero_mul]
    have h_bab : b * (a * b) = 0 := by rw [← mul_assoc, hbab]
    rw [h3, ha2, hb2, h_aba, h_aab, h_bab, mul_zero]; abel
  refine ⟨hcomm, fun w hw ↦ ?_⟩
  by_cases h1 : (a * b) w = 0
  · rw [Finset.union_comm]; exact mlExactSupp_mul hb ha w (by simpa [h1] using hw)
  · exact mlExactSupp_mul ha hb w h1

/-- Left-normed commutator `[x₀, x₁, ..., xₖ] = ⁅...⁅x₀, x₁⁆..., xₖ⁆` in a group `G`. -/
def leftNormedComm {G : Type*} [Group G] : List G → G
  | [] => 1
  | x :: xs => xs.foldl (fun acc y ↦ ⁅acc, y⁆) x

/-- A singleton left-normed commutator equals the element itself. -/
@[simp] theorem leftNormedComm_singleton {G : Type*} [Group G] (x : G) :
    leftNormedComm [x] = x := by rfl

/-- Appending an element to a nonempty list takes an outer commutator in `leftNormedComm`. -/
@[simp] theorem leftNormedComm_cons_append_singleton {G : Type*} [Group G] (x y : G) (xs : List G) :
    leftNormedComm (x :: (xs ++ [y])) = ⁅leftNormedComm (x :: xs), y⁆ := by
  simp [leftNormedComm]

/-- Left-normed associative ring commutator in `MLAlg p` on generator indices. -/
noncomputable def leftNormedML {p : ℕ} : List (Fin p) → MLAlg p
  | [] => 0
  | i :: is => is.foldl (fun acc j ↦ acc * mlX j - mlX j * acc) (mlX i)

/-- Under `magnusHom p`, a duplicate-free left-normed commutator maps to `1 + leftNormedML`. -/
theorem magnusHom_leftNormedComm {p : ℕ} (i : Fin p) :
    ∀ (is : List (Fin p)), (i :: is).Nodup →
      (magnusHom p (leftNormedComm ((i :: is).map FreeGroup.of)) : MLAlg p) =
        1 + leftNormedML (i :: is) ∧
        MLExactSupp (i :: is).toFinset (leftNormedML (i :: is)) := by
  intro is
  induction is using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨by simp [leftNormedComm, leftNormedML, magnusHom, mlGenUnit], fun w hw ↦ ?_⟩
    by_cases heq : (⟨[i], List.nodup_singleton i⟩ : MLWord p) = w
    · subst heq; simp
    · exact absurd (Finsupp.single_eq_of_ne (Ne.symm heq)) hw
  | append_singleton xs j ih =>
    intro hnod
    have hnod' : (i :: xs).Nodup :=
      (List.nodup_append.mp (show ((i :: xs) ++ [j]).Nodup from hnod)).1
    obtain ⟨hm, hs⟩ := ih hnod'
    have hmap : ((i :: (xs ++ [j])).map FreeGroup.of) =
        FreeGroup.of i :: (xs.map FreeGroup.of ++ [FreeGroup.of j]) := by simp
    rw [hmap, show leftNormedComm (FreeGroup.of i :: (xs.map FreeGroup.of ++ [FreeGroup.of j])) =
        ⁅leftNormedComm ((i :: xs).map FreeGroup.of), FreeGroup.of j⁆ by simp [leftNormedComm],
      show leftNormedML (i :: (xs ++ [j])) =
        leftNormedML (i :: xs) * mlX j - mlX j * leftNormedML (i :: xs) by simp [leftNormedML]]
    have hxj : (magnusHom p (FreeGroup.of j) : MLAlg p) = 1 + mlX j := by
      simp [magnusHom, mlGenUnit]
    have hsj : MLExactSupp ({j} : Finset (Fin p)) (mlX j) := fun w hw ↦ by
      by_cases heq : (⟨[j], List.nodup_singleton j⟩ : MLWord p) = w
      · subst heq; simp
      · exact absurd (Finsupp.single_eq_of_ne (Ne.symm heq)) hw
    have hres := mlExactSupp_commutator_magnusHom ⟨i, by simp⟩ (Finset.singleton_nonempty j)
      hm hxj hs hsj
    refine ⟨hres.1, ?_⟩
    have hset : (i :: (xs ++ [j])).toFinset = (i :: xs).toFinset ∪ {j} := by ext k; simp
    rw [hset]; exact hres.2

/-- In `leftNormedML (i :: is)`, the only word starting with `i` is `i :: is`,
with coefficient `1`. -/
theorem leftNormedML_apply_cons_head {p : ℕ} (i : Fin p) :
    ∀ (is js : List (Fin p)) (hnd : (i :: js).Nodup), (i :: is).Nodup →
      leftNormedML (i :: is) ⟨i :: js, hnd⟩ = if is = js then 1 else 0 := by
  intro is
  induction is using List.reverseRecOn with
  | nil =>
    intro js hnd _
    change (Finsupp.single (⟨[i], List.nodup_singleton i⟩ : MLWord p) (1 : ZMod p))
      ⟨i :: js, hnd⟩ = _
    by_cases h : ([] : List (Fin p)) = js
    · subst h; simp
    · simp only [h, ↓reduceIte]
      exact Finsupp.single_eq_of_ne fun heq ↦ h (List.cons.inj (congrArg Subtype.val heq)).2.symm
  | append_singleton xs a ih =>
    intro js hnd hnod
    have hnd_app := List.nodup_append.mp (show ((i :: xs) ++ [a]).Nodup from hnod)
    have hane : a ≠ i := (hnd_app.2.2 i (List.mem_cons_self ..) a (List.mem_singleton_self a)).symm
    rw [show leftNormedML (i :: (xs ++ [a])) =
      leftNormedML (i :: xs) * mlX a - mlX a * leftNormedML (i :: xs) by simp [leftNormedML],
      mlAlg_sub_apply, mlX_mul_apply_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hane), sub_zero]
    cases js using List.reverseRecOn with
    | nil =>
      simp only [List.append_eq_nil_iff, List.cons_ne_self, and_false, ↓reduceIte]
      by_contra hw
      obtain ⟨u, v, hu, hv, _, heq⟩ := mlMul_apply_ne_zero hw
      have hv1 : v.1 = [a] := by
        by_contra hne
        exact hv (Finsupp.single_eq_of_ne fun h ↦ hne (congrArg Subtype.val h))
      have hu0 : u.1 ≠ [] := by
        intro hnil
        have hex := (magnusHom_leftNormedComm i xs hnd_app.1).2 u hu
        rw [hnil] at hex
        have : i ∈ (i :: xs).toFinset := by simp
        rw [← hex] at this; simp at this
      have hlen := congrArg List.length heq
      rw [List.length_append, hv1, List.length_singleton, List.length_singleton] at hlen
      have := List.length_pos_of_ne_nil hu0
      omega
    | append_singleton ys b =>
      have hsub : (⟨i :: (ys ++ [b]), hnd⟩ : MLWord p) = ⟨(i :: ys) ++ [b], hnd⟩ := rfl
      rw [hsub, mul_mlX_apply_append]
      by_cases hab : a = b
      · subst hab; simp [ih ys _ hnd_app.1]
      · simp only [hab, ↓reduceIte]
        have hne : xs ++ [a] ≠ ys ++ [b] := fun h ↦
          hab (by simpa using List.append_inj_right' h rfl)
        simp [hne]

/-- Coordinate projection endomorphism of `FreeGroup (Fin p)` keeping generators in `S`. -/
def projFree {p : ℕ} (S : Finset (Fin p)) : FreeGroup (Fin p) →* FreeGroup (Fin p) :=
  FreeGroup.lift fun i ↦ if i ∈ S then FreeGroup.of i else 1

/-- Evaluation of `projFree S` on a generator. -/
@[simp]
theorem projFree_of {p : ℕ} (S : Finset (Fin p)) (i : Fin p) :
    projFree S (FreeGroup.of i) = if i ∈ S then FreeGroup.of i else 1 := by simp [projFree]

/-- Composition of two coordinate projections is projection onto the intersection. -/
theorem projFree_comp {p : ℕ} (S T : Finset (Fin p)) :
    (projFree S).comp (projFree T) = projFree (S ∩ T) := by
  ext i; simp only [MonoidHom.comp_apply, projFree_of, Finset.mem_inter]
  by_cases hT : i ∈ T <;> simp [hT, projFree_of]

private noncomputable def mlProj {p : ℕ} (S : Finset (Fin p)) : MLAlg p →+* MLAlg p :=
  { toFun := fun a ↦ ⟨a.toFinsupp.filter (fun w ↦ ∀ i ∈ w.1, i ∈ S)⟩
    map_one' := by
      apply MLAlg.ext; ext w
      change (Finsupp.filter _ (mlOneF p)) w = (mlOneF p) w
      rw [Finsupp.filter_apply]; unfold mlOneF
      by_cases hw : (⟨[], List.nodup_nil⟩ : MLWord p) = w
      · subst hw; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm hw)]; simp
    map_mul' := fun ⟨af⟩ ⟨bf⟩ ↦ by
      classical
      apply MLAlg.ext
      change (mlMulF af bf).filter (fun w ↦ ∀ i ∈ w.1, i ∈ S) =
        mlMulF (af.filter (fun w ↦ ∀ i ∈ w.1, i ∈ S)) (bf.filter (fun w ↦ ∀ i ∈ w.1, i ∈ S))
      induction af using Finsupp.induction_linear with
      | zero => simp [mlMulF, Finsupp.filter_zero]
      | add x y hx hy =>
        rw [mlMulF_add_left, Finsupp.filter_add, Finsupp.filter_add, mlMulF_add_left, hx, hy]
      | single u cu =>
        induction bf using Finsupp.induction_linear with
        | zero => simp [mlMulF, Finsupp.filter_zero]
        | add x y hx hy =>
          rw [mlMulF_add_right, Finsupp.filter_add, Finsupp.filter_add, mlMulF_add_right, hx, hy]
        | single v cv =>
          rw [mlMulF_single]
          by_cases hu : ∀ i ∈ u.1, i ∈ S
          · by_cases hv : ∀ i ∈ v.1, i ∈ S
            · rw [Finsupp.filter_single_of_pos (p := fun w : MLWord p ↦ ∀ i ∈ w.1, i ∈ S) hu,
                Finsupp.filter_single_of_pos (p := fun w : MLWord p ↦ ∀ i ∈ w.1, i ∈ S) hv,
                mlMulF_single]
              split_ifs with hdisj
              · rw [Finsupp.filter_single_of_pos]
                intro i hi; rcases List.mem_append.mp hi with h | h
                · exact hu i h
                · exact hv i h
              · exact Finsupp.filter_zero _
            · rw [Finsupp.filter_single_of_pos (p := fun w : MLWord p ↦ ∀ i ∈ w.1, i ∈ S) hu,
                Finsupp.filter_single_of_neg (p := fun w : MLWord p ↦ ∀ i ∈ w.1, i ∈ S) hv]
              split_ifs with hdisj
              · rw [Finsupp.filter_single_of_neg]
                · simp [mlMulF]
                · intro h; exact hv fun i hi ↦ h i (List.mem_append_right u.1 hi)
              · simp [mlMulF, Finsupp.filter_zero]
          · rw [Finsupp.filter_single_of_neg (p := fun w : MLWord p ↦ ∀ i ∈ w.1, i ∈ S) hu]
            split_ifs with hdisj
            · rw [Finsupp.filter_single_of_neg]
              · simp [mlMulF]
              · intro h; exact hu fun i hi ↦ h i (List.mem_append_left v.1 hi)
            · simp [mlMulF, Finsupp.filter_zero]
    map_zero' := MLAlg.ext (Finsupp.filter_zero _)
    map_add' := fun _ _ ↦ MLAlg.ext Finsupp.filter_add }

private lemma mlProj_magnusHom {p : ℕ} (S : Finset (Fin p)) (w : FreeGroup (Fin p)) :
    mlProj S (magnusHom p w : MLAlg p) = (magnusHom p (projFree S w) : MLAlg p) := by
  classical
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    have hval : (magnusHom p (FreeGroup.of i) : MLAlg p) = 1 + mlX i := by
      simp [magnusHom, mlGenUnit]
    rw [hval, map_add, map_one, projFree_of]
    by_cases hi : i ∈ S
    · have hfx : mlProj S (mlX i) = mlX i := MLAlg.ext <|
        Finsupp.filter_single_of_pos (p := fun w : MLWord p ↦ ∀ j ∈ w.1, j ∈ S)
          (fun j hj ↦ by simpa [List.mem_singleton.mp hj] using hi)
      simp [hi, hfx, hval]
    · have hfx : mlProj S (mlX i) = 0 := MLAlg.ext <|
        Finsupp.filter_single_of_neg (p := fun w : MLWord p ↦ ∀ j ∈ w.1, j ∈ S)
          (fun h ↦ hi (h i (List.mem_singleton_self i)))
      simp [hi, hfx]
  | inv_of i =>
    have hval : (magnusHom p (FreeGroup.of i)⁻¹ : MLAlg p) = 1 - mlX i := by
      simp [magnusHom, mlGenUnit]
    rw [hval, map_sub, map_one, map_inv, projFree_of]
    by_cases hi : i ∈ S
    · have hfx : mlProj S (mlX i) = mlX i := MLAlg.ext <|
        Finsupp.filter_single_of_pos (p := fun w : MLWord p ↦ ∀ j ∈ w.1, j ∈ S)
          (fun j hj ↦ by simpa [List.mem_singleton.mp hj] using hi)
      simp [hi, hfx, magnusHom, mlGenUnit]
    · have hfx : mlProj S (mlX i) = 0 := MLAlg.ext <|
        Finsupp.filter_single_of_neg (p := fun w : MLWord p ↦ ∀ j ∈ w.1, j ∈ S)
          (fun h ↦ hi (h i (List.mem_singleton_self i)))
      simp [hi, hfx]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, hx, hy]

/-- Sum of all generators `∑ i : Fin p, mlX i` in `MLAlg p`. -/
noncomputable def mlXSum (p : ℕ) : MLAlg p := ∑ i : Fin p, mlX i

/-- Every duplicate-free word of length `k` has coefficient `1` in `(mlXSum p) ^ k`. -/
theorem mlXSum_pow_apply {p : ℕ} :
    ∀ (k : ℕ) (l : List (Fin p)) (hl : l.Nodup), l.length = k → (mlXSum p ^ k) ⟨l, hl⟩ = 1 := by
  intro k
  induction k with
  | zero =>
    intro l hl hlen
    cases l with
    | nil =>
      rw [pow_zero]
      exact Finsupp.single_eq_same (a := (⟨[], hl⟩ : MLWord p)) (b := (1 : ZMod p))
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hl hlen
    cases l with
    | nil => simp at hlen
    | cons a ls =>
      rw [pow_succ', mlXSum, Finset.sum_mul, mlAlg_sum_apply]
      simp_rw [mlX_mul_apply_cons]
      rw [Finset.sum_ite_eq' Finset.univ a]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact ih ls (List.nodup_cons.mp hl).2 (by simpa using hlen)

private lemma add_pow_prime_mlAlg {p : ℕ} (hp : p.Prime) (y : MLAlg p) :
    (1 + y) ^ p = 1 + y ^ p := by
  have hp0 : (p : MLAlg p) = 0 := by rw [← nsmul_one, mlAlg_nsmul_eq_zero]
  have hcomm : Commute (1 : MLAlg p) y := Commute.one_left y
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [hcomm.add_pow, Finset.sum_range_succ]
  have hsplit : ∑ k ∈ Finset.range p, (1 : MLAlg p) ^ k * y ^ (p - k) * (p.choose k : MLAlg p) =
      (1 : MLAlg p) ^ 0 * y ^ (p - 0) * (p.choose 0 : MLAlg p) +
      ∑ k ∈ Finset.range q,
        (1 : MLAlg p) ^ (k + 1) * y ^ (p - (k + 1)) * (p.choose (k + 1) : MLAlg p) := by
    have hr : Finset.range p = Finset.range (q + 1) := by rw [hq]
    rw [hr, Finset.sum_range_succ', add_comm]
  rw [hsplit]
  have hmid : ∑ k ∈ Finset.range q,
      (1 : MLAlg p) ^ (k + 1) * y ^ (p - (k + 1)) * (p.choose (k + 1) : MLAlg p) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    obtain ⟨r, hr⟩ := hp.dvd_choose_self (by omega : k + 1 ≠ 0) (by omega : k + 1 < p)
    rw [hr, Nat.cast_mul, hp0, zero_mul, mul_zero]
  rw [hmid, add_zero]
  simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, one_pow, mul_one, one_mul,
    Nat.cast_one, Nat.sub_zero, Nat.sub_self, add_comm]

/-- The polarized `p`-th power word `w_p ∈ FreeGroup (Fin p)`. -/
def polarizedPowWord (p : ℕ) : FreeGroup (Fin p) :=
  (List.finRange p).foldl
    (fun acc k ↦ acc * (projFree (Finset.univ.erase k) acc)⁻¹)
    (((List.finRange p).map FreeGroup.of).prod ^ p)

/-- `polarizedPowWord p` lies in the subgroup generated by `p`-th powers in `FreeGroup (Fin p)`. -/
theorem polarizedPowWord_mem_powClosure (p : ℕ) :
    polarizedPowWord p ∈ Subgroup.closure { g ^ p | g : FreeGroup (Fin p) } := by
  let P : Subgroup (FreeGroup (Fin p)) := Subgroup.closure { g ^ p | g : FreeGroup (Fin p) }
  have hproj : ∀ (S : Finset (Fin p)) {w : FreeGroup (Fin p)}, w ∈ P → projFree S w ∈ P := by
    intro S w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx; rw [map_pow]; exact Subgroup.subset_closure ⟨projFree S g, rfl⟩
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul]; exact P.mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact P.inv_mem hx
  have hfold : ∀ (ks : List (Fin p)) (w : FreeGroup (Fin p)), w ∈ P →
      ks.foldl (fun acc k ↦ acc * (projFree (Finset.univ.erase k) acc)⁻¹) w ∈ P := by
    intro ks; induction ks with
    | nil => intro w hw; exact hw
    | cons k ks ih => intro w hw; exact ih _ (P.mul_mem hw (P.inv_mem (hproj _ hw)))
  exact hfold _ _ (Subgroup.subset_closure ⟨_, rfl⟩)

/-- Every coordinate-erasing projection annihilates `polarizedPowWord p`. -/
theorem projFree_erase_polarizedPowWord (p : ℕ) (k : Fin p) :
    projFree (Finset.univ.erase k) (polarizedPowWord p) = 1 := by
  have hfold : ∀ (ks : List (Fin p)) (w : FreeGroup (Fin p)) (j : Fin p),
      (j ∈ ks ∨ projFree (Finset.univ.erase j) w = 1) →
      projFree (Finset.univ.erase j)
        (ks.foldl (fun acc i ↦ acc * (projFree (Finset.univ.erase i) acc)⁻¹) w) = 1 := by
    intro ks; induction ks with
    | nil =>
      intro w j h
      rcases h with h | h
      · simp at h
      · simpa using h
    | cons i ks ih =>
      intro w j h
      apply ih
      rcases h with hj | hw
      · rcases List.mem_cons.mp hj with rfl | hjks
        · right
          rw [map_mul, map_inv]
          have hidem := congrArg (fun f : FreeGroup (Fin p) →* FreeGroup (Fin p) ↦ f w)
            (projFree_comp (Finset.univ.erase j) (Finset.univ.erase j))
          simp only [MonoidHom.comp_apply, Finset.inter_self] at hidem
          rw [hidem, mul_inv_cancel]
        · left; exact hjks
      · right
        rw [map_mul, map_inv, hw, one_mul]
        have hcomm := congrArg (fun f : FreeGroup (Fin p) →* FreeGroup (Fin p) ↦ f w)
          (projFree_comp (Finset.univ.erase j) (Finset.univ.erase i))
        have hcomm' := congrArg (fun f : FreeGroup (Fin p) →* FreeGroup (Fin p) ↦ f w)
          (projFree_comp (Finset.univ.erase i) (Finset.univ.erase j))
        simp only [MonoidHom.comp_apply] at hcomm hcomm'
        rw [Finset.inter_comm] at hcomm
        rw [hcomm, ← hcomm', hw, map_one, inv_one]
  exact hfold (List.finRange p) _ k (Or.inl (List.mem_finRange k))

/-- Under `magnusHom p`, `polarizedPowWord p` maps to `1 + (mlXSum p) ^ p`. -/
theorem magnusHom_polarizedPowWord {p : ℕ} (hp : p.Prime) :
    (magnusHom p (polarizedPowWord p) : MLAlg p) = 1 + mlXSum p ^ p := by
  have hprod : ∀ (ls : List (Fin p)),
      MLMinLen 2 ((magnusHom p (ls.map FreeGroup.of).prod : MLAlg p) - 1 - (ls.map mlX).sum) := by
    intro ls; induction ls with
    | nil => intro w hw; simp at hw
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, Units.val_mul]
      have ha : (magnusHom p (FreeGroup.of a) : MLAlg p) = 1 + mlX a := by
        simp [magnusHom, mlGenUnit]
      rw [ha]
      set B : MLAlg p := (magnusHom p (as.map FreeGroup.of).prod : MLAlg p) - 1
      have hB1 : MLMinLen 1 B := mlMinLen_one_magnusHom _
      have hEq : (1 + mlX a) * (1 + B) - 1 - (mlX a + (as.map mlX).sum) =
          (B - (as.map mlX).sum) + mlX a * B := by noncomm_ring
      rw [show (magnusHom p (as.map FreeGroup.of).prod : MLAlg p) = 1 + B by simp [B], hEq]
      refine mlMinLen_add ih (mlMinLen_mul ?_ hB1)
      intro w hw
      by_cases heq : (⟨[a], List.nodup_singleton a⟩ : MLWord p) = w
      · subst heq; simp
      · exact absurd (Finsupp.single_eq_of_ne (Ne.symm heq)) hw
  set w₀ : FreeGroup (Fin p) := ((List.finRange p).map FreeGroup.of).prod
  set Y : MLAlg p := (magnusHom p w₀ : MLAlg p) - 1
  have hY_sum : ((List.finRange p).map mlX).sum = mlXSum p := by
    unfold mlXSum
    rw [← Finset.sum_map_toList]
    have hfin : (Finset.univ : Finset (Fin p)).toList.Perm (List.finRange p) := by
      rw [List.perm_iff_count]; intro i
      rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp),
        List.count_eq_one_of_mem (List.nodup_finRange p) (List.mem_finRange i)]
    exact (hfin.map mlX).sum_eq.symm
  have hR : MLMinLen 2 (Y - mlXSum p) := by rw [← hY_sum]; exact hprod (List.finRange p)
  have hX1 : MLMinLen 1 (mlXSum p) := by
    intro w hw
    rw [mlXSum, mlAlg_sum_apply] at hw
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    by_cases heq : (⟨[i], List.nodup_singleton i⟩ : MLWord p) = w
    · subst heq; simp
    · exact absurd (Finsupp.single_eq_of_ne (Ne.symm heq)) hi
  have hYpow : Y ^ p = mlXSum p ^ p := by
    set R := Y - mlXSum p
    rw [show Y = mlXSum p + R by simp [R]]
    have haux : ∀ k : ℕ, MLMinLen (k + 1) ((mlXSum p + R) ^ k - mlXSum p ^ k) := by
      intro k; induction k with
      | zero => intro w hw; simp at hw
      | succ k ih =>
        rw [pow_succ, pow_succ]
        have hEq : (mlXSum p + R) ^ k * (mlXSum p + R) - mlXSum p ^ k * mlXSum p =
            ((mlXSum p + R) ^ k - mlXSum p ^ k) * mlXSum p + (mlXSum p + R) ^ k * R := by
          noncomm_ring
        rw [hEq]
        have h1 : MLMinLen 1 (mlXSum p + R) :=
          mlMinLen_add hX1 (fun w hw ↦ le_trans (by omega) (hR w hw))
        refine mlMinLen_add (mlMinLen_mul ih hX1) ?_
        simpa [one_mul, Nat.add_assoc] using mlMinLen_mul (mlMinLen_pow h1 k) hR
    exact sub_eq_zero.mp (mlMinLen_eq_zero (haux p))
  have hw0 : (magnusHom p (w₀ ^ p) : MLAlg p) = 1 + mlXSum p ^ p := by
    rw [map_pow, Units.val_pow_eq_pow_val, show (magnusHom p w₀ : MLAlg p) = 1 + Y by simp [Y],
      add_pow_prime_mlAlg hp, hYpow]
  have hproj_kill : ∀ k : Fin p, mlProj (Finset.univ.erase k) (1 + mlXSum p ^ p) = 1 := by
    intro k; rw [map_add, map_one]
    have h0 : mlProj (Finset.univ.erase k) (mlXSum p ^ p) = 0 := by
      apply MLAlg.ext; ext w
      change (Finsupp.filter _ (mlXSum p ^ p).toFinsupp) w = 0
      rw [Finsupp.filter_apply]; split_ifs with hall
      · by_contra hne
        have hlen : p ≤ w.1.length := by simpa using mlMinLen_pow hX1 p w hne
        have hsub : w.1.toFinset ⊆ Finset.univ.erase k :=
          fun i hi ↦ hall i (List.mem_toFinset.mp hi)
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup w.2, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin] at hcard
        have := hp.pos; omega
      · rfl
    rw [h0, add_zero]
  have hfold : ∀ (ks : List (Fin p)) (w : FreeGroup (Fin p)),
      (magnusHom p w : MLAlg p) = 1 + mlXSum p ^ p →
      (magnusHom p (ks.foldl (fun acc k ↦ acc * (projFree (Finset.univ.erase k) acc)⁻¹) w) :
        MLAlg p) = 1 + mlXSum p ^ p := by
    intro ks; induction ks with
    | nil => intro w hw; exact hw
    | cons k ks ih =>
      intro w hw; apply ih
      have hp1 : magnusHom p (projFree (Finset.univ.erase k) w) = 1 :=
        Units.ext (by rw [← mlProj_magnusHom, hw, hproj_kill k, Units.val_one])
      rw [map_mul, map_inv, hp1, inv_one, mul_one, hw]
  exact hfold (List.finRange p) (w₀ ^ p) hw0

end GroupTheory.EngelNobelingPrimeGraph
