module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Linarith

/-!
# Schur's Theorem on Primitive Permutation Groups Containing a Regular Cyclic Subgroup

This module gives a self-contained, elementary Schur-ring proof of **Schur's theorem (1933)**:
every primitive permutation group of composite degree $n$ that contains an $n$-cycle is
$2$-transitive.

Following Wielandt's Schur-ring method on $H = \mathbb{Z}/n\mathbb{Z}$, we form the subring of
$\mathbb{Z}[H]$ consisting of functions constant on orbits of the point stabilizer $G_0$, use
primitivity to rule out proper nontrivial invariant subgroups of $H$, apply the Frobenius
$p$-th power congruence in $(\mathbb{Z}/p\mathbb{Z})[H]$ for a prime divisor $p \mid n$ to show
that every nontrivial $G_0$-orbit is a union of cosets of the subgroup $K$ of order $p$ outside
$K$ and meets $K \setminus \{0\}$, and compare coefficients of the convolution product
$\underline{T_1} \cdot \underline{-T_2}$ on $T_1 \cap K$ and $T_1 \setminus K$ to rule out
distinct nontrivial $G_0$-orbits.

## Main results

* `MulAction.is_two_pretransitive_of_isPreprimitive_of_composite_of_isCycle`:
  Schur's theorem for a primitive action on a finite type of composite cardinality containing a
  full cycle.
-/

@[expose] public section

namespace MulAction

open scoped Pointwise
open Equiv

section SRing

variable {n : ℕ} [NeZero n] (G : Subgroup (Perm (ZMod n)))

/-- The translation subgroup of `ZMod n` embedded in `Perm (ZMod n)` via `Equiv.addLeft`. -/
private def HasTranslations : Prop :=
  ∀ a : ZMod n, Equiv.addLeft a ∈ G

/-- An element of `AddMonoidAlgebra ℤ (ZMod n)` belongs to the Schur ring of `G` when its
coefficients are constant on orbits of `stabilizer G (0 : ZMod n)`. -/
private def IsSRing (α : AddMonoidAlgebra ℤ (ZMod n)) : Prop :=
  ∀ (g : stabilizer G (0 : ZMod n)) (x : ZMod n), α.coeff ((g : G) • x) = α.coeff x

/-- Indicator element `∑ x ∈ S, [x]` in `AddMonoidAlgebra ℤ (ZMod n)`. -/
private noncomputable def ind (S : Finset (ZMod n)) : AddMonoidAlgebra ℤ (ZMod n) :=
  ∑ x ∈ S, AddMonoidAlgebra.single x (1 : ℤ)

omit [NeZero n] in
private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (S : Finset ι)
    (f : ι → AddMonoidAlgebra R (ZMod n)) (x : ZMod n) :
    (∑ i ∈ S, f i).coeff x = ∑ i ∈ S, (f i).coeff x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

omit [NeZero n] in
private lemma coeff_ind (S : Finset (ZMod n)) (x : ZMod n) :
    (ind S).coeff x = if x ∈ S then 1 else 0 := by
  classical
  simp only [ind, coeff_finset_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hx
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro h; exact absurd hx h
  · refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
    simp [hyx]

private lemma coeff_mul_eq_sum (α β : AddMonoidAlgebra ℤ (ZMod n)) (z : ZMod n) :
    (α * β).coeff z = ∑ x : ZMod n, α.coeff x * β.coeff (z - x) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)]
    · rw [Finset.sum_eq_single (z - x)]
      · simp
      · intro y _ hy
        have : x + y ≠ z := fun h ↦ hy (by rw [← h, add_sub_cancel_left])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      have h0 : β.coeff y = 0 := Finsupp.notMem_support_iff.mp hy
      simp [h0]
  · intro x _ hx
    have h0 : α.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [h0]

private lemma coeff_ind_mul (S T : Finset (ZMod n)) (z : ZMod n) :
    (ind S * ind T).coeff z = ((S.filter fun x ↦ z - x ∈ T).card : ℤ) := by
  classical
  rw [coeff_mul_eq_sum]
  trans ∑ x : ZMod n, if x ∈ S ∧ z - x ∈ T then (1 : ℤ) else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [coeff_ind]
    split_ifs <;> simp_all
  · rw [Finset.sum_boole, ← Finset.filter_filter]
    congr 2
    ext x
    simp

/-- For `g ∈ stabilizer G 0` and `x : ZMod n`, the element `T_{-(g • x)} ∘ g ∘ T_x` lies in
`stabilizer G 0` and sends `y ↦ g • (x + y) - g • x`. -/
private def conjStab {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    (g : stabilizer G (0 : ZMod n)) (x : ZMod n) : stabilizer G (0 : ZMod n) :=
  ⟨⟨Equiv.addLeft (-(g.1.1 x)) * g.1.1 * Equiv.addLeft x,
    G.mul_mem (G.mul_mem (htrans _) g.1.2) (htrans _)⟩, by
    change Equiv.addLeft (-(g.1.1 x)) (g.1.1 (Equiv.addLeft x 0)) = 0
    simp⟩

omit [NeZero n] in
private lemma conjStab_smul {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    (g : stabilizer G (0 : ZMod n)) (x y : ZMod n) :
    ((conjStab htrans g x : G) • y) = (g : G) • (x + y) - (g : G) • x := by
  change Equiv.addLeft (-(g.1.1 x)) (g.1.1 (Equiv.addLeft x y)) = g.1.1 (x + y) - g.1.1 x
  simp [sub_eq_neg_add]

private lemma isSRing_mul {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    {α β : AddMonoidAlgebra ℤ (ZMod n)} (hα : IsSRing G α) (hβ : IsSRing G β) :
    IsSRing G (α * β) := by
  classical
  intro g z
  rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
  refine (Fintype.sum_equiv (g : G).1 _ _ fun x ↦ ?_).symm
  have h1 : α.coeff ((g : G) • x) = α.coeff x := hα g x
  have h2 : β.coeff ((g : G) • z - (g : G) • x) = β.coeff (z - x) := by
    have hcs := conjStab_smul htrans g x (z - x)
    rw [add_sub_cancel] at hcs
    rw [← hcs]
    exact hβ (conjStab htrans g x) (z - x)
  exact congrArg₂ (· * ·) h1.symm h2.symm

omit [NeZero n] in
private lemma isSRing_one : IsSRing G (1 : AddMonoidAlgebra ℤ (ZMod n)) := by
  intro g x
  change (AddMonoidAlgebra.single (0 : ZMod n) (1 : ℤ)).coeff ((g : G) • x) =
    (AddMonoidAlgebra.single (0 : ZMod n) (1 : ℤ)).coeff x
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h0 : (g : G) • (0 : ZMod n) = 0 := g.2
  have hiff : (0 : ZMod n) = (g : G) • x ↔ (0 : ZMod n) = x :=
    ⟨fun h ↦ MulAction.injective (g : G) (h0.trans h), fun h ↦ by rw [← h, h0]⟩
  simp [hiff]

private lemma isSRing_pow {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    {α : AddMonoidAlgebra ℤ (ZMod n)} (hα : IsSRing G α) :
    ∀ k : ℕ, IsSRing G (α ^ k)
  | 0 => by simpa using isSRing_one G
  | k + 1 => by
    rw [pow_succ]
    exact isSRing_mul htrans (isSRing_pow htrans hα k) hα

/-- A subset of `ZMod n` is `G₀`-invariant when it is a union of `stabilizer G 0`-orbits. -/
private def IsStabInv (S : Set (ZMod n)) : Prop :=
  ∀ (g : stabilizer G (0 : ZMod n)) (x : ZMod n), (g : G) • x ∈ S ↔ x ∈ S

omit [NeZero n] in
private lemma isSRing_ind_iff {S : Finset (ZMod n)} :
    IsSRing G (ind S) ↔ IsStabInv G (S : Set (ZMod n)) := by
  constructor
  · intro h g x
    have hx := h g x
    simp only [coeff_ind] at hx
    by_cases hgx : (g : G) • x ∈ S <;> by_cases hxS : x ∈ S <;> simp_all
  · intro h g x
    simp only [coeff_ind, show ((g : G) • x ∈ S ↔ x ∈ S) from h g x]

omit [NeZero n] in
private lemma isStabInv_neg {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    {S : Set (ZMod n)} (hS : IsStabInv G S) :
    IsStabInv G {x | -x ∈ S} := by
  intro g x
  have hcs := conjStab_smul htrans g x (-x)
  rw [add_neg_cancel, show (g : G) • (0 : ZMod n) = 0 from g.2, zero_sub] at hcs
  change -((g : G) • x) ∈ S ↔ -x ∈ S
  rw [← hcs]
  exact hS (conjStab htrans g x) (-x)

omit [NeZero n] in
private lemma isStabInv_finset_neg {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    {S : Finset (ZMod n)} (hS : IsStabInv G (S : Set (ZMod n))) :
    IsStabInv G ((S.image Neg.neg : Finset (ZMod n)) : Set (ZMod n)) := by
  intro g x
  have hmem : ∀ y : ZMod n, y ∈ (S.image Neg.neg : Finset (ZMod n)) ↔ -y ∈ S := fun y ↦ by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by rw [← h, neg_neg]; exact ha,
      fun h ↦ ⟨-y, h, neg_neg y⟩⟩
  rw [Finset.mem_coe, Finset.mem_coe, hmem, hmem]
  exact isStabInv_neg htrans hS g x

omit [NeZero n] in
/-- **Primitivity criterion**: in a primitive permutation group containing all translations of
`ZMod n`, the only `G₀`-invariant additive subgroups of `ZMod n` are `⊥` and `⊤`. -/
private lemma addSubgroup_eq_bot_or_top {G : Subgroup (Perm (ZMod n))}
    [IsPreprimitive G (ZMod n)] (htrans : HasTranslations G)
    (L : AddSubgroup (ZMod n)) (hL : IsStabInv G (L : Set (ZMod n))) :
    L = ⊥ ∨ L = ⊤ := by
  have hblock : IsBlock G (L : Set (ZMod n)) := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro γ
    set a : ZMod n := γ • (0 : ZMod n)
    set g0 : stabilizer G (0 : ZMod n) :=
      ⟨⟨Equiv.addLeft (-a) * γ.1, G.mul_mem (htrans (-a)) γ.2⟩, by
        change Equiv.addLeft (-a) (γ.1 0) = 0
        simp [a, Subgroup.smul_def, Equiv.Perm.smul_def]⟩
    have hγ : ∀ x : ZMod n, γ • x = a + (g0 : G) • x := fun x ↦ by
      change γ.1 x = a + (-a + γ.1 x)
      abel
    have himg : γ • (L : Set (ZMod n)) = {y | y - a ∈ L} := by
      ext y
      simp only [Set.mem_smul_set, SetLike.mem_coe, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hγ x, add_sub_cancel_left]
        exact (hL g0 x).mpr hx
      · intro hy
        refine ⟨(g0⁻¹ : stabilizer G (0 : ZMod n)).1 • (y - a), ?_, ?_⟩
        · exact (hL g0⁻¹ (y - a)).mpr hy
        · rw [hγ]
          have hinv :
              (g0 : G) • ((g0⁻¹ : stabilizer G (0 : ZMod n)).1 • (y - a)) = y - a := by
            rw [← mul_smul]
            change ((g0 * g0⁻¹ : stabilizer G (0 : ZMod n)) : G) • (y - a) = y - a
            simp
          rw [hinv, add_sub_cancel]
    by_cases ha : a ∈ L
    · left
      rw [himg]
      ext y
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
      exact ⟨fun h ↦ by simpa using L.add_mem h ha, fun h ↦ L.sub_mem h ha⟩
    · right
      rw [himg, Set.disjoint_left]
      intro y hy1 hy2
      exact ha (by simpa using L.sub_mem hy2 hy1)
  rcases IsPreprimitive.isTrivialBlock_of_isBlock hblock with hsub | huniv
  · left
    ext x
    simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ hsub hx L.zero_mem, fun hx ↦ hx ▸ L.zero_mem⟩
  · right
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    have hx : x ∈ (L : Set (ZMod n)) := by rw [huniv]; exact Set.mem_univ x
    exact hx

private lemma coeff_ind_pow_nonneg (U : Finset (ZMod n)) :
    ∀ k (x : ZMod n), 0 ≤ (ind U ^ k).coeff x
  | 0, x => by
    change 0 ≤ (AddMonoidAlgebra.single (0 : ZMod n) (1 : ℤ)).coeff x
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> omega
  | k + 1, x => by
    rw [pow_succ, coeff_mul_eq_sum]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    exact mul_nonneg (coeff_ind_pow_nonneg U k a) (by rw [coeff_ind]; split_ifs <;> omega)

private lemma coeff_ind_pow_pos_iff (U : Finset (ZMod n)) :
    ∀ k (x : ZMod n), 0 < (ind U ^ k).coeff x ↔
      ∃ f : Fin k → ZMod n, (∀ i, f i ∈ U) ∧ ∑ i, f i = x
  | 0, x => by
    change 0 < (AddMonoidAlgebra.single (0 : ZMod n) (1 : ℤ)).coeff x ↔ _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [Fin.sum_univ_zero]
    constructor
    · intro h
      split_ifs at h with h0
      · exact ⟨Fin.elim0, fun i ↦ i.elim0, h0⟩
      · omega
    · rintro ⟨_, _, h0⟩
      rw [ite_eq_left h0]; omega
  | k + 1, x => by
    rw [pow_succ, coeff_mul_eq_sum]
    have hterm_nn : ∀ a : ZMod n, 0 ≤ (ind U ^ k).coeff a * (ind U).coeff (x - a) := fun a ↦
      mul_nonneg (coeff_ind_pow_nonneg U k a) (by rw [coeff_ind]; split_ifs <;> omega)
    constructor
    · intro hpos
      have hex : ∃ a : ZMod n, 0 < (ind U ^ k).coeff a * (ind U).coeff (x - a) := by
        by_contra h
        push Not at h
        have hle : ∑ a : ZMod n, (ind U ^ k).coeff a * (ind U).coeff (x - a) ≤ 0 :=
          Finset.sum_nonpos fun a _ ↦ h a
        omega
      obtain ⟨a, ha⟩ := hex
      have ha1 : 0 < (ind U ^ k).coeff a := by
        by_contra hle; push Not at hle
        have h0 : (ind U ^ k).coeff a = 0 := le_antisymm hle (coeff_ind_pow_nonneg U k a)
        rw [h0, zero_mul] at ha; omega
      have ha2 : x - a ∈ U := by
        by_contra hnot
        rw [coeff_ind, ite_eq_right hnot, mul_zero] at ha; omega
      obtain ⟨f, hfU, hsum⟩ := (coeff_ind_pow_pos_iff U k a).mp ha1
      refine ⟨Fin.snoc f (x - a), fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using ha2
        · simpa using hfU j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum, add_sub_cancel]
    · rintro ⟨f, hfU, hsum⟩
      let a := ∑ j : Fin k, f j.castSucc
      have ha_pos : 0 < (ind U ^ k).coeff a :=
        (coeff_ind_pow_pos_iff U k a).mpr
          ⟨fun j ↦ f j.castSucc, fun j ↦ hfU j.castSucc, rfl⟩
      have hlast : x - a ∈ U := by
        have hx : a + f (Fin.last k) = x := by
          simpa [a, Fin.sum_univ_castSucc] using hsum
        rw [← hx, add_sub_cancel_left]
        exact hfU (Fin.last k)
      have hterm : 0 < (ind U ^ k).coeff a * (ind U).coeff (x - a) := by
        rw [coeff_ind, ite_eq_left hlast, mul_one]; exact ha_pos
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun b _ ↦ hterm_nn b) (Finset.mem_univ a))

/-- The additive subgroup generated by a `G₀`-invariant finset is `G₀`-invariant. -/
private lemma isStabInv_closure {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    {S : Finset (ZMod n)} (hS : IsStabInv G (S : Set (ZMod n))) :
    IsStabInv G (AddSubgroup.closure (S : Set (ZMod n)) : Set (ZMod n)) := by
  classical
  let U : Finset (ZMod n) := insert 0 (S ∪ S.image Neg.neg)
  have hU : IsStabInv G (U : Set (ZMod n)) := by
    intro g x
    simp only [U, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union]
    have h0 : (g : G) • x = 0 ↔ x = 0 := by
      have hg0 : (g : G) • (0 : ZMod n) = 0 := g.2
      exact ⟨fun h ↦ MulAction.injective (g : G) (h.trans hg0.symm), fun h ↦ h ▸ hg0⟩
    rw [h0, hS g x, isStabInv_finset_neg htrans hS g x]
  have hU_sring : IsSRing G (ind U) := (isSRing_ind_iff G).mpr hU
  have hmem : ∀ x : ZMod n,
      x ∈ AddSubgroup.closure (S : Set (ZMod n)) ↔ ∃ k : ℕ, 0 < (ind U ^ k).coeff x := by
    intro x
    constructor
    · intro hx
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · intro s hs
        refine ⟨1, (coeff_ind_pow_pos_iff U 1 s).mpr ⟨fun _ ↦ s, fun _ ↦ ?_, by simp⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)
      · exact ⟨0, (coeff_ind_pow_pos_iff U 0 0).mpr ⟨Fin.elim0, fun i ↦ i.elim0, rfl⟩⟩
      · rintro a b _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        obtain ⟨f₁, hf₁, hs₁⟩ := (coeff_ind_pow_pos_iff U k₁ a).mp hk₁
        obtain ⟨f₂, hf₂, hs₂⟩ := (coeff_ind_pow_pos_iff U k₂ b).mp hk₂
        refine ⟨k₁ + k₂, (coeff_ind_pow_pos_iff U (k₁ + k₂) (a + b)).mpr
          ⟨Fin.append f₁ f₂, fun i ↦ ?_, ?_⟩⟩
        · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
          · simpa using hf₁ j
          · simpa using hf₂ j
        · rw [Fin.sum_univ_add]
          simp [hs₁, hs₂]
      · rintro a _ ⟨k, hk⟩
        obtain ⟨f, hf, hs⟩ := (coeff_ind_pow_pos_iff U k a).mp hk
        refine ⟨k, (coeff_ind_pow_pos_iff U k (-a)).mpr
          ⟨fun i ↦ -f i, fun i ↦ ?_, by simp [hs]⟩⟩
        have hfi := hf i
        simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hfi ⊢
        rcases hfi with h0 | hs' | ⟨s, hs', hneg⟩
        · left; simp [h0]
        · right; right; exact ⟨f i, hs', rfl⟩
        · right; left; rw [← hneg, neg_neg]; exact hs'
    · rintro ⟨k, hk⟩
      obtain ⟨f, hf, rfl⟩ := (coeff_ind_pow_pos_iff U k x).mp hk
      refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
      have hfi := hf i
      simp only [U, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hfi
      rcases hfi with h0 | hs | ⟨s, hs, hneg⟩
      · rw [h0]; exact AddSubgroup.zero_mem _
      · exact AddSubgroup.subset_closure hs
      · rw [← hneg]; exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure hs)
  intro g x
  simp only [SetLike.mem_coe, hmem]
  exact exists_congr fun k ↦ by rw [isSRing_pow htrans hU_sring k g x]

/-- The translation stabilizer of a `G₀`-invariant finset `S` is a `G₀`-invariant additive
subgroup of `ZMod n`. -/
private def transStab (S : Finset (ZMod n)) : AddSubgroup (ZMod n) where
  carrier := {h | ∀ s, s ∈ S ↔ h + s ∈ S}
  zero_mem' := by simp
  add_mem' := fun ha hb s ↦ (hb s).trans (by rw [add_assoc]; exact ha _)
  neg_mem' := fun {a} ha s ↦ by simpa using (ha (-a + s)).symm

private lemma isStabInv_transStab {G : Subgroup (Perm (ZMod n))} (htrans : HasTranslations G)
    {S : Finset (ZMod n)} (hS : IsStabInv G (S : Set (ZMod n))) :
    IsStabInv G (transStab S : Set (ZMod n)) := by
  classical
  have hchar : ∀ h : ZMod n,
      h ∈ transStab S ↔ (ind S * ind (S.image Neg.neg)).coeff h = (S.card : ℤ) := by
    intro h
    rw [coeff_ind_mul]
    have hfilt :
        (S.filter fun x ↦ h - x ∈ S.image Neg.neg) = S.filter fun x ↦ x - h ∈ S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      refine and_congr_right fun _ ↦
        ⟨fun ⟨s, hs, hse⟩ ↦ ?_, fun hx ↦ ⟨x - h, hx, by abel⟩⟩
      have : x - h = s := by rw [← neg_neg s, hse]; abel
      rwa [this]
    rw [hfilt, Nat.cast_inj]
    constructor
    · intro hh
      have hsub : (S.filter fun x ↦ x - h ∈ S) = S := by
        ext x
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx
        exact (hh (x - h)).mpr (by simpa using hx)
      rw [hsub]
    · intro hcard s
      have heq : S.filter (fun x ↦ x - h ∈ S) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
      have hsub : ∀ x ∈ S, x - h ∈ S := fun x hx ↦
        (Finset.mem_filter.mp (show x ∈ S.filter fun y ↦ y - h ∈ S by rwa [heq])).2
      have hbij : Finset.image (fun x ↦ x - h) S = S := by
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact hsub x hx
        · rw [Finset.card_image_of_injective _ (fun _ _ hxy ↦ sub_left_inj.mp hxy)]
      constructor
      · intro hs
        have hmem : s ∈ Finset.image (fun x ↦ x - h) S := by rwa [hbij]
        obtain ⟨x, hx, hxs⟩ := Finset.mem_image.mp hmem
        have : h + s = x := by rw [← hxs]; abel
        rwa [this]
      · intro hhs
        simpa using hsub (h + s) hhs
  have hprod : IsSRing G (ind S * ind (S.image Neg.neg)) :=
    isSRing_mul htrans ((isSRing_ind_iff G).mpr hS)
      ((isSRing_ind_iff G).mpr (isStabInv_finset_neg htrans hS))
  intro g h
  simp only [SetLike.mem_coe, hchar, hprod g h]

/-- **Frobenius `p`-projection lemma**: for a prime `p ∣ n` with `p < n`, every `G₀`-invariant
finset `T` is a union of full cosets of `K = ker(· p)` outside `K`. -/
private lemma add_mem_of_notMem_ker_nsmul {G : Subgroup (Perm (ZMod n))}
    [IsPreprimitive G (ZMod n)] (htrans : HasTranslations G)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    {T : Finset (ZMod n)} (hT : IsStabInv G (T : Set (ZMod n)))
    {x k : ZMod n} (hx : x ∈ T) (hxK : p • x ≠ 0) (hk : p • k = 0) :
    x + k ∈ T := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- Compare `(ind T)^p` modulo `p` via the ring homomorphism `ℤ[ZMod n] → (ZMod p)[ZMod n]`.
  let φ : AddMonoidAlgebra ℤ (ZMod n) →+* AddMonoidAlgebra (ZMod p) (ZMod n) :=
    AddMonoidAlgebra.mapRingHom (ZMod n) (Int.castRingHom (ZMod p))
  have hφ_coeff : ∀ (α : AddMonoidAlgebra ℤ (ZMod n)) (y : ZMod n),
      (φ α).coeff y = (α.coeff y : ZMod p) := fun α y ↦
    AddMonoidAlgebra.coeff_mapRingHom (Int.castRingHom (ZMod p)) α y
  have hφ_ind : φ (ind T) = ∑ t ∈ T, AddMonoidAlgebra.single t (1 : ZMod p) := by
    simp only [ind, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ext y
    simp only [hφ_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod n)) p := by
    refine ⟨fun m ↦ ?_⟩
    constructor
    · intro hm
      have h0 : ((m : AddMonoidAlgebra (ZMod p) (ZMod n)).coeff 0) = 0 := by rw [hm]; rfl
      have hcast : ((m : AddMonoidAlgebra (ZMod p) (ZMod n)).coeff 0) = (m : ZMod p) := by
        change (AddMonoidAlgebra.single (0 : ZMod n) (m : ZMod p)).coeff 0 = (m : ZMod p)
        simp
      rw [hcast] at h0
      exact (ZMod.natCast_eq_zero_iff m p).mp h0
    · intro hpm
      ext y
      change (AddMonoidAlgebra.single (0 : ZMod n) (m : ZMod p)).coeff y = 0
      rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm]
      simp
  have hfrob : φ (ind T ^ p) = ∑ t ∈ T, AddMonoidAlgebra.single (p • t) (1 : ZMod p) := by
    rw [map_pow, hφ_ind, ← frobenius_def, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [frobenius_def, AddMonoidAlgebra.single_pow, one_pow]
  have hcoeff : ∀ y : ZMod n,
      (((ind T ^ p).coeff y : ℤ) : ZMod p) =
        ((T.filter fun t ↦ p • t = y).card : ZMod p) := by
    intro y
    rw [← hφ_coeff, hfrob]
    simp only [coeff_finset_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_boole]
  -- Define `S = {y | p ∤ coeff_y ((ind T)^p)}`, which is `G₀`-invariant and inside `p • ZMod n`.
  let S : Finset (ZMod n) :=
    Finset.univ.filter fun y ↦ (((ind T ^ p).coeff y : ℤ) : ZMod p) ≠ 0
  have hS_inv : IsStabInv G (S : Set (ZMod n)) := by
    intro g y
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isSRing_pow htrans ((isSRing_ind_iff G).mpr hT) p g y]
  -- `p • ZMod n` is a proper subgroup of `ZMod n` since `p ∣ n`.
  let M : AddSubgroup (ZMod n) := AddMonoidHom.range (nsmulAddMonoidHom (α := ZMod n) p)
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod n) ∈ M := htop ▸ AddSubgroup.mem_top 1
    obtain ⟨u, hu⟩ := h1
    have hu' : (p : ZMod n) * u = 1 := by simpa [nsmulAddMonoidHom, nsmul_eq_mul] using hu
    have hunit : IsUnit (p : ZMod n) := IsUnit.of_mul_eq_one u hu'
    have hcop : Nat.Coprime p n := (ZMod.isUnit_iff_coprime p n).mp hunit
    have hdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd dvd_rfl hpn
    exact hp.not_dvd_one hdvd1
  have hS_le_M : (S : Set (ZMod n)) ⊆ M := by
    intro y hy
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hcoeff] at hy
    have hcard : (T.filter fun t ↦ p • t = y).card ≠ 0 := fun h0 ↦ hy (by rw [h0]; simp)
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have hcl_le : AddSubgroup.closure (S : Set (ZMod n)) ≤ M :=
    (AddSubgroup.closure_le M).mpr hS_le_M
  have hcl_bot : AddSubgroup.closure (S : Set (ZMod n)) = ⊥ :=
    (addSubgroup_eq_bot_or_top htrans _ (isStabInv_closure htrans hS_inv)).resolve_right
      fun htop ↦ hM_ne_top (top_unique (htop ▸ hcl_le))
  -- Therefore `p ∣ |{t ∈ T | p • t = p • x}|` since `p • x ≠ 0`.
  have hpx_notMem : p • x ∉ S := fun hmem ↦
    hxK (AddSubgroup.mem_bot.mp (hcl_bot ▸ AddSubgroup.subset_closure hmem))
  have hdvd_card : p ∣ (T.filter fun t ↦ p • t = p • x).card := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hcoeff] at hpx_notMem
    exact (ZMod.natCast_eq_zero_iff _ p).mp hpx_notMem
  -- Count `K = {z : ZMod n | p • z = 0}`: its cardinality is `p`.
  let K : Finset (ZMod n) := Finset.univ.filter fun z ↦ p • z = 0
  have hK_card : K.card = p := by
    obtain ⟨q, hnq⟩ := hpn
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [mul_zero] at hnq; exact absurd hnq (NeZero.ne n)
      · exact hq
    have hbij : Finset.image (fun j : Fin p ↦ ((j.1 * q : ℕ) : ZMod n)) Finset.univ = K := by
      ext z
      simp only [K, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        rw [nsmul_eq_mul, ← Nat.cast_mul]
        have : p * (j.1 * q) = n * j.1 := by rw [hnq]; ring
        rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · intro hz
        have hzv : n ∣ p * z.val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
          simpa [nsmul_eq_mul] using hz
        have hzv' : p * q ∣ p * z.val := hnq ▸ hzv
        have hqz : q ∣ z.val := (Nat.mul_dvd_mul_iff_left hp.pos).mp hzv'
        obtain ⟨j, hj⟩ := hqz
        have hjlt : j < p := by
          have hzlt : z.val < p * q := hnq ▸ z.val_lt
          rw [hj] at hzlt
          nlinarith
        refine ⟨⟨j, hjlt⟩, ?_⟩
        rw [show j * q = q * j by ring, ← hj, ZMod.natCast_zmod_val]
    rw [← hbij, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have hval : (i.1 * q : ℕ) % n = (j.1 * q : ℕ) % n := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hij
      have hi_lt : i.1 * q < n := by rw [hnq]; exact Nat.mul_lt_mul_of_pos_right i.2 hq_pos
      have hj_lt : j.1 * q < n := by rw [hnq]; exact Nat.mul_lt_mul_of_pos_right j.2 hq_pos
      rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos hval)
  -- The fibre `F = {t ∈ T | p • t = p • x}` embeds into `K` via `t ↦ t - x`, is nonempty,
  -- and has cardinality divisible by `p = |K|`, so its image is all of `K`.
  let F : Finset (ZMod n) := T.filter fun t ↦ p • t = p • x
  have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hF_sub : F.image (fun t ↦ t - x) ⊆ K := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [smul_sub, (Finset.mem_filter.mp ht).2, sub_self]
  have hF_le : F.card ≤ p := by
    calc F.card = (F.image (fun t ↦ t - x)).card :=
          (Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)).symm
      _ ≤ K.card := Finset.card_le_card hF_sub
      _ = p := hK_card
  have hF_eq : F.card = p := le_antisymm hF_le (Nat.le_of_dvd hF_pos hdvd_card)
  have himg_eq : F.image (fun t ↦ t - x) = K :=
    Finset.eq_of_subset_of_card_le hF_sub
      (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h), hF_eq, hK_card])
  have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  rw [← himg_eq] at hkK
  obtain ⟨t, ht, htk⟩ := Finset.mem_image.mp hkK
  have : x + k = t := by rw [← htk]; abel
  rw [this]
  exact (Finset.mem_filter.mp ht).1

/-- **Schur's theorem on `ZMod n`**: every primitive permutation group on `ZMod n` for composite
`n` that contains all translations acts `2`-transitively. -/
private theorem is_two_pretransitive_zmod {G : Subgroup (Perm (ZMod n))}
    [IsPreprimitive G (ZMod n)] (htrans : HasTranslations G)
    (hcomp : 1 < n ∧ ¬ n.Prime) :
    IsMultiplyPretransitive G (ZMod n) 2 := by
  classical
  rw [SubMulAction.ofStabilizer.isMultiplyPretransitive (a := (0 : ZMod n)),
    is_one_pretransitive_iff]
  by_contra hnottrans
  -- Since `G₀` is not transitive on `ZMod n \ {0}`, there exist two distinct nontrivial orbits.
  obtain ⟨x₁, x₂, hx₁0, hx₂0, hnotorb⟩ :
      ∃ x₁ x₂ : ZMod n, x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
        x₂ ∉ orbit (stabilizer G (0 : ZMod n)) x₁ := by
    by_contra hall
    push Not at hall
    apply hnottrans
    refine ⟨fun a b ↦ ?_⟩
    have ha0 : (a : ZMod n) ≠ 0 := (SubMulAction.mem_ofStabilizer_iff G (0 : ZMod n)).mp a.2
    have hb0 : (b : ZMod n) ≠ 0 := (SubMulAction.mem_ofStabilizer_iff G (0 : ZMod n)).mp b.2
    obtain ⟨g, hg⟩ := hall a.1 b.1 ha0 hb0
    exact ⟨g, Subtype.ext hg⟩
  let T₁ : Finset (ZMod n) :=
    Finset.univ.filter fun y ↦ y ∈ orbit (stabilizer G (0 : ZMod n)) x₁
  let T₂ : Finset (ZMod n) :=
    Finset.univ.filter fun y ↦ y ∈ orbit (stabilizer G (0 : ZMod n)) x₂
  have hT_inv : ∀ x : ZMod n,
      IsStabInv G ((Finset.univ.filter fun y ↦
        y ∈ orbit (stabilizer G (0 : ZMod n)) x : Finset (ZMod n)) : Set (ZMod n)) := by
    intro x g y
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_orbit_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by rw [mul_smul, hh]; exact inv_smul_smul g y⟩,
      fun ⟨h, hh⟩ ↦ ⟨g * h, by rw [mul_smul, hh]; rfl⟩⟩
  have hT₁_inv : IsStabInv G (T₁ : Set (ZMod n)) := hT_inv x₁
  have hT₂_inv : IsStabInv G (T₂ : Set (ZMod n)) := hT_inv x₂
  have h0_not_T₁ : (0 : ZMod n) ∉ T₁ := by
    simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, mem_orbit_iff]
    rintro ⟨g, hg⟩
    have : (g : G) • x₁ = (g : G) • (0 : ZMod n) := hg.trans g.2.symm
    exact hx₁0 (MulAction.injective (g : G) this)
  have h0_not_T₂ : (0 : ZMod n) ∉ T₂ := by
    simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and, mem_orbit_iff]
    rintro ⟨g, hg⟩
    have : (g : G) • x₂ = (g : G) • (0 : ZMod n) := hg.trans g.2.symm
    exact hx₂0 (MulAction.injective (g : G) this)
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨g₁, hg₁⟩ := mem_orbit_iff.mp (Finset.mem_filter.mp hy₁).2
    obtain ⟨g₂, hg₂⟩ := mem_orbit_iff.mp (Finset.mem_filter.mp hy₂).2
    exact hnotorb (mem_orbit_iff.mpr
      ⟨g₂⁻¹ * g₁, by rw [mul_smul, hg₁, ← hg₂, inv_smul_smul]⟩)
  -- Pick a prime factor `p = n.minFac` of composite `n`, so `p < n`.
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hcomp.1.ne'
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hplt : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦
    hcomp.2 (heq ▸ hp)
  let K : AddSubgroup (ZMod n) := AddMonoidHom.ker (nsmulAddMonoidHom (α := ZMod n) p)
  have hK_ne_bot : K ≠ ⊥ := by
    obtain ⟨q, hnq⟩ := hpn
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [mul_zero] at hnq; exact absurd hnq (NeZero.ne n)
      · exact hq
    have hq_lt : q < n := by rw [hnq]; nlinarith [hp.two_le]
    intro hbot
    have hq_mem : (q : ZMod n) ∈ K := by
      change p • (q : ZMod n) = 0
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← hnq, ZMod.natCast_self]
    have hq0 : (q : ZMod n) = 0 := AddSubgroup.mem_bot.mp (hbot ▸ hq_mem)
    have hndvd : n ∣ q := (ZMod.natCast_eq_zero_iff q n).mp hq0
    exact absurd (Nat.le_of_dvd hq_pos hndvd) (not_le.mpr hq_lt)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod n) ∈ K := htop ▸ AddSubgroup.mem_top 1
    have hp0 : (p : ZMod n) = 0 := by simpa [K, nsmulAddMonoidHom] using h1
    have hndvd : n ∣ p := (ZMod.natCast_eq_zero_iff p n).mp hp0
    exact absurd (Nat.le_of_dvd hp.pos hndvd) (not_le.mpr hplt)
  -- For any nontrivial `G₀`-orbit `T`, decompose `T = A ⊔ B` with `A = T ∩ K`, `B = T \ K`.
  have hAB_props : ∀ (T : Finset (ZMod n)), IsStabInv G (T : Set (ZMod n)) →
      T.Nonempty → (0 : ZMod n) ∉ T →
      (T.filter fun y ↦ y ∈ K).Nonempty ∧ (T.filter fun y ↦ y ∉ K).Nonempty := by
    intro T hT hTne h0T
    constructor
    · -- If `T ∩ K = ∅`, then `K ≤ transStab T`, contradicting primitivity.
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hK_le : K ≤ transStab T := by
        intro k hk s
        have hnotK : ∀ u ∈ T, u ∉ K := fun u hu huK ↦ by
          have : u ∈ T.filter (fun y ↦ y ∈ K) := Finset.mem_filter.mpr ⟨hu, huK⟩
          rw [hempty] at this; exact Finset.notMem_empty u this
        constructor
        · intro hs
          rw [add_comm]
          exact add_mem_of_notMem_ker_nsmul htrans hp hpn hT hs (hnotK s hs) hk
        · intro hks
          have hk' : p • k = 0 := hk
          have hneg : p • (-k) = 0 := by rw [smul_neg, hk', neg_zero]
          have hmem := add_mem_of_notMem_ker_nsmul htrans hp hpn hT hks (hnotK _ hks) hneg
          simpa [add_assoc] using hmem
      have hstab_ne_top : transStab T ≠ ⊤ := by
        intro htop
        obtain ⟨t, ht⟩ := hTne
        have hmt : -t ∈ transStab T := htop ▸ AddSubgroup.mem_top (-t)
        exact h0T (by simpa using (hmt t).mp ht)
      have hstab_bot : transStab T = ⊥ :=
        (addSubgroup_eq_bot_or_top htrans _ (isStabInv_transStab htrans hT)).resolve_right
          hstab_ne_top
      exact hK_ne_bot (le_bot_iff.mp (hstab_bot ▸ hK_le))
    · -- If `T ⊆ K`, then `closure T ≤ K < ⊤`, contradicting primitivity.
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hT_sub : (T : Set (ZMod n)) ⊆ K := fun y hy ↦ by
        by_contra hyK
        have : y ∈ T.filter (fun y ↦ y ∉ K) := Finset.mem_filter.mpr ⟨hy, hyK⟩
        rw [hempty] at this; exact Finset.notMem_empty y this
      have hcl_le : AddSubgroup.closure (T : Set (ZMod n)) ≤ K :=
        (AddSubgroup.closure_le K).mpr hT_sub
      have hcl_ne_bot : AddSubgroup.closure (T : Set (ZMod n)) ≠ ⊥ := by
        obtain ⟨t, ht⟩ := hTne
        intro hbot
        exact h0T ((AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.subset_closure ht)) ▸ ht)
      have hcl_top : AddSubgroup.closure (T : Set (ZMod n)) = ⊤ :=
        (addSubgroup_eq_bot_or_top htrans _ (isStabInv_closure htrans hT)).resolve_left hcl_ne_bot
      exact hK_ne_top (top_unique (hcl_top ▸ hcl_le))
  have hT₁_ne : T₁.Nonempty :=
    ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orbit_self _⟩⟩
  have hT₂_ne : T₂.Nonempty :=
    ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orbit_self _⟩⟩
  let A₁ := T₁.filter fun y ↦ y ∈ K
  let B₁ := T₁.filter fun y ↦ y ∉ K
  let A₂ := T₂.filter fun y ↦ y ∈ K
  let B₂ := T₂.filter fun y ↦ y ∉ K
  obtain ⟨hA₁_ne, hB₁_ne⟩ := hAB_props T₁ hT₁_inv hT₁_ne h0_not_T₁
  obtain ⟨hA₂_ne, hB₂_ne⟩ := hAB_props T₂ hT₂_inv hT₂_ne h0_not_T₂
  -- Core comparison lemma for any two disjoint nontrivial `G₀`-orbits `U, V`.
  have hcompare : ∀ (U V : Finset (ZMod n)) (u : ZMod n),
      U = Finset.univ.filter (fun y ↦ y ∈ orbit (stabilizer G (0 : ZMod n)) u) →
      IsStabInv G (U : Set (ZMod n)) → IsStabInv G (V : Set (ZMod n)) →
      Disjoint U V →
      (U.filter fun y ↦ y ∈ K).Nonempty → (U.filter fun y ↦ y ∉ K).Nonempty →
      (V.filter fun y ↦ y ∈ K).Nonempty →
      (∀ k ∈ U.filter (fun y ↦ y ∈ K), ∀ a ∈ V.filter (fun y ↦ y ∈ K),
        k + a ∈ U.filter (fun y ↦ y ∈ K)) ∧
      (∀ x ∈ U.filter (fun y ↦ y ∉ K), -x ∉ V.filter (fun y ↦ y ∉ K)) := by
    intro U V u hU_orb hU_inv hV_inv hUV hAU_ne hBU_ne _
    have hprod_sring : IsSRing G (ind U * ind (V.image Neg.neg)) :=
      isSRing_mul htrans ((isSRing_ind_iff G).mpr hU_inv)
        ((isSRing_ind_iff G).mpr (isStabInv_finset_neg htrans hV_inv))
    have hcoeff_eq : ∀ z : ZMod n,
        (ind U * ind (V.image Neg.neg)).coeff z =
          ((V.filter fun v ↦ z + v ∈ U).card : ℤ) := by
      intro z
      rw [coeff_ind_mul]
      congr 1
      refine Finset.card_bij (fun x _ ↦ x - z) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hx.2
        have hxv : x - z = v := by rw [← neg_neg v, hvx]; abel
        exact ⟨hxv ▸ hv, by rw [hxv, show z + v = x by rw [← hxv]; abel]; exact hx.1⟩
      · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨z + v,
          Finset.mem_filter.mpr ⟨hv.2, Finset.mem_image.mpr ⟨v, hv.1, by abel⟩⟩,
          add_sub_cancel_left z v⟩
    have hconst : ∀ z₁ ∈ U, ∀ z₂ ∈ U,
        (V.filter fun v ↦ z₁ + v ∈ U).card = (V.filter fun v ↦ z₂ + v ∈ U).card := by
      intro z₁ hz₁ z₂ hz₂
      rw [hU_orb, Finset.mem_filter] at hz₁ hz₂
      obtain ⟨g₁, hg₁⟩ := mem_orbit_iff.mp hz₁.2
      obtain ⟨g₂, hg₂⟩ := mem_orbit_iff.mp hz₂.2
      have heq := hprod_sring (g₂ * g₁⁻¹) z₁
      have hsmul : ((g₂ * g₁⁻¹ : stabilizer G (0 : ZMod n)) : G) • z₁ = z₂ := by
        change (g₂ * g₁⁻¹ : stabilizer G (0 : ZMod n)) • z₁ = z₂
        rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]
      rw [hsmul, hcoeff_eq, hcoeff_eq] at heq
      exact Nat.cast_injective heq.symm
    have hupper : ∀ k ∈ U.filter (fun y ↦ y ∈ K),
        (V.filter fun v ↦ k + v ∈ U) ⊆ V.filter fun y ↦ y ∈ K := by
      intro k hk v hv
      rw [Finset.mem_filter] at hk hv ⊢
      refine ⟨hv.1, ?_⟩
      by_contra hvK
      have hkv : k + v ∈ V := by
        rw [add_comm]
        exact add_mem_of_notMem_ker_nsmul htrans hp hpn hV_inv hv.1 hvK hk.2
      exact Finset.disjoint_left.mp hUV hv.2 hkv
    have hlower : ∀ x ∈ U.filter (fun y ↦ y ∉ K),
        V.filter (fun y ↦ y ∈ K) ⊆ V.filter fun v ↦ x + v ∈ U := by
      intro x hx v hv
      rw [Finset.mem_filter] at hx hv ⊢
      exact ⟨hv.1, add_mem_of_notMem_ker_nsmul htrans hp hpn hU_inv hx.1 hx.2 hv.2⟩
    obtain ⟨k₀, hk₀⟩ := hAU_ne
    obtain ⟨x₀, hx₀⟩ := hBU_ne
    have hcard_eq : ∀ k ∈ U.filter (fun y ↦ y ∈ K),
        (V.filter fun v ↦ k + v ∈ U).card = (V.filter fun y ↦ y ∈ K).card := by
      intro k hk
      apply le_antisymm
      · exact Finset.card_le_card (hupper k hk)
      · rw [hconst k (Finset.mem_filter.mp hk).1 x₀ (Finset.mem_filter.mp hx₀).1]
        exact Finset.card_le_card (hlower x₀ hx₀)
    constructor
    · intro k hk a ha
      have heq : V.filter (fun v ↦ k + v ∈ U) = V.filter fun y ↦ y ∈ K :=
        Finset.eq_of_subset_of_card_le (hupper k hk) (hcard_eq k hk).ge
      have hkaU : k + a ∈ U :=
        (Finset.mem_filter.mp (show a ∈ V.filter fun v ↦ k + v ∈ U by rwa [heq])).2
      exact Finset.mem_filter.mpr
        ⟨hkaU, K.add_mem (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp ha).2⟩
    · intro x hx hnegx
      have hka₀_notK : -x + k₀ ∉ K := fun hmem ↦
        (Finset.mem_filter.mp hx).2 (by
          have := K.sub_mem hmem (Finset.mem_filter.mp hk₀).2
          simpa using K.neg_mem this)
      have hmemV : -x + k₀ ∈ V :=
        add_mem_of_notMem_ker_nsmul htrans hp hpn hV_inv
          (Finset.mem_filter.mp hnegx).1 (Finset.mem_filter.mp hnegx).2
          (Finset.mem_filter.mp hk₀).2
      have hmem_filt : -x + k₀ ∈ V.filter fun v ↦ x + v ∈ U := by
        rw [Finset.mem_filter]
        refine ⟨hmemV, ?_⟩
        simpa [add_assoc] using (Finset.mem_filter.mp hk₀).1
      have hstrict : (V.filter fun y ↦ y ∈ K).card < (V.filter fun v ↦ x + v ∈ U).card := by
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hlower x hx, fun heq ↦ ?_⟩)
        rw [← heq] at hmem_filt
        exact hka₀_notK (Finset.mem_filter.mp hmem_filt).2
      have hle : (V.filter fun v ↦ x + v ∈ U).card ≤ (V.filter fun y ↦ y ∈ K).card := by
        rw [hconst x (Finset.mem_filter.mp hx).1 k₀ (Finset.mem_filter.mp hk₀).1]
        exact Finset.card_le_card (hupper k₀ hk₀)
      omega
  obtain ⟨h12_add, h12_neg⟩ :=
    hcompare T₁ T₂ x₁ rfl hT₁_inv hT₂_inv hdisj hA₁_ne hB₁_ne hA₂_ne
  obtain ⟨h21_add, _⟩ :=
    hcompare T₂ T₁ x₂ rfl hT₂_inv hT₁_inv hdisj.symm hA₂_ne hB₂_ne hA₁_ne
  obtain ⟨k₀, hk₀⟩ := hA₁_ne
  obtain ⟨y₀, hy₀⟩ := hA₂_ne
  have hstab_elem : k₀ + y₀ ∈ transStab A₁ := by
    have hsub : A₁.image (fun a ↦ (k₀ + y₀) + a) ⊆ A₁ := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      rw [add_assoc]
      exact h12_add k₀ hk₀ (y₀ + a) (h21_add y₀ hy₀ a ha)
    have heq : A₁.image (fun a ↦ (k₀ + y₀) + a) = A₁ :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)])
    intro a
    constructor
    · intro ha; exact hsub (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    · intro ha
      have : (k₀ + y₀) + a ∈ A₁.image (fun b ↦ (k₀ + y₀) + b) := by rwa [heq]
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this
      rwa [← add_left_cancel hba]
  have hk₀y₀_K : k₀ + y₀ ∈ K :=
    K.add_mem (Finset.mem_filter.mp hk₀).2 (Finset.mem_filter.mp hy₀).2
  have hk₀y₀_zero : k₀ + y₀ = 0 := by
    by_contra hne
    have hK_card : Nat.card K = p := by
      obtain ⟨q, hnq⟩ := hpn
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [mul_zero] at hnq; exact absurd hnq (NeZero.ne n)
        · exact hq
      have hK_fin : (Finset.univ.filter fun z : ZMod n ↦ z ∈ K).card = p := by
        have hbij : Finset.image (fun j : Fin p ↦ ((j.1 * q : ℕ) : ZMod n)) Finset.univ =
            Finset.univ.filter fun z : ZMod n ↦ z ∈ K := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨j, rfl⟩
            change p • ((j.1 * q : ℕ) : ZMod n) = 0
            rw [nsmul_eq_mul, ← Nat.cast_mul, show p * (j.1 * q) = n * j.1 by rw [hnq]; ring,
              Nat.cast_mul, ZMod.natCast_self, zero_mul]
          · intro hz
            have hzv : n ∣ p * z.val := by
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
              simpa [K, nsmulAddMonoidHom, nsmul_eq_mul] using hz
            have hzv' : p * q ∣ p * z.val := hnq ▸ hzv
            obtain ⟨j, hj⟩ := (Nat.mul_dvd_mul_iff_left hp.pos).mp hzv'
            have hjlt : j < p := by
              have hzlt : z.val < p * q := hnq ▸ z.val_lt
              rw [hj] at hzlt; nlinarith
            exact ⟨⟨j, hjlt⟩,
              by rw [show j * q = q * j by ring, ← hj, ZMod.natCast_zmod_val]⟩
        rw [← hbij, Finset.card_image_of_injective]
        · simp
        · intro i j hij
          have hval : (i.1 * q : ℕ) % n = (j.1 * q : ℕ) % n := by
            simpa only [ZMod.val_natCast] using congrArg ZMod.val hij
          have hi_lt : i.1 * q < n := by rw [hnq]; exact Nat.mul_lt_mul_of_pos_right i.2 hq_pos
          have hj_lt : j.1 * q < n := by rw [hnq]; exact Nat.mul_lt_mul_of_pos_right j.2 hq_pos
          rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hval
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos hval)
      calc Nat.card K
          = (Finset.univ : Finset K).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
        _ = (Finset.univ.filter fun z : ZMod n ↦ z ∈ K).card := by
              refine Finset.card_bij (fun z _ ↦ z.1)
                (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
        _ = p := hK_fin
    let L : AddSubgroup K := (transStab A₁).addSubgroupOf K
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have hmem : (⟨k₀ + y₀, hk₀y₀_K⟩ : K) ∈ L := hstab_elem
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact hne (congrArg Subtype.val hmem)
    have hL_dvd : Nat.card L ∣ p := hK_card ▸ AddSubgroup.card_addSubgroup_dvd_card L
    have hL_ne_one : Nat.card L ≠ 1 := by
      intro hone
      have hsub : Subsingleton L := (Nat.card_eq_one_iff_unique.mp hone).1
      apply hL_ne_bot
      ext z
      simp only [AddSubgroup.mem_bot]
      exact ⟨fun hz ↦ congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : L) (0 : L)),
        fun hz ↦ hz ▸ L.zero_mem⟩
    have hL_card : Nat.card L = p := (hp.eq_one_or_self_of_dvd _ hL_dvd).resolve_left hL_ne_one
    have hL_top : L = ⊤ := AddSubgroup.eq_top_of_card_eq L (by rw [hL_card, hK_card])
    have hnegk₀ : (⟨-k₀, K.neg_mem (Finset.mem_filter.mp hk₀).2⟩ : K) ∈ L :=
      hL_top ▸ AddSubgroup.mem_top _
    have h0A₁ : (0 : ZMod n) ∈ A₁ := by
      have := (hnegk₀ k₀).mp hk₀
      simpa using this
    exact h0_not_T₁ (Finset.mem_filter.mp h0A₁).1
  have hy₀_eq : y₀ = -k₀ := eq_neg_of_add_eq_zero_right hk₀y₀_zero
  obtain ⟨x₁', hx₁'⟩ := hB₁_ne
  have hx₁'_T₁ : x₁' ∈ T₁ := (Finset.mem_filter.mp hx₁').1
  have hk₀_T₁ : k₀ ∈ T₁ := (Finset.mem_filter.mp hk₀).1
  have hy₀_T₂ : y₀ ∈ T₂ := (Finset.mem_filter.mp hy₀).1
  obtain ⟨g₁, hg₁⟩ := mem_orbit_iff.mp (Finset.mem_filter.mp hk₀_T₁).2
  obtain ⟨g₂, hg₂⟩ := mem_orbit_iff.mp (Finset.mem_filter.mp hx₁'_T₁).2
  let g : stabilizer G (0 : ZMod n) := g₂ * g₁⁻¹
  have hg_smul : (g : G) • k₀ = x₁' := by
    change (g₂ * g₁⁻¹ : stabilizer G (0 : ZMod n)) • k₀ = x₁'
    rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]
  have hnegx₁'_T₂ : -x₁' ∈ T₂ := by
    have hcs := conjStab_smul htrans g k₀ (-k₀)
    rw [add_neg_cancel, show (g : G) • (0 : ZMod n) = 0 from g.2, zero_sub, hg_smul] at hcs
    have hmem : ((conjStab htrans g k₀ : G) • (-k₀)) ∈ (T₂ : Set (ZMod n)) :=
      (hT₂_inv (conjStab htrans g k₀) (-k₀)).mpr (hy₀_eq ▸ hy₀_T₂)
    rwa [hcs] at hmem
  have hnegx₁'_B₂ : -x₁' ∈ B₂ := Finset.mem_filter.mpr ⟨hnegx₁'_T₂, fun hmem ↦
    (Finset.mem_filter.mp hx₁').2 (by simpa using K.neg_mem hmem)⟩
  exact h12_neg x₁' hx₁' hnegx₁'_B₂

end SRing

/-- **Schur's Theorem (1933)**: every primitive permutation group acting on a finite set of
composite cardinality `n` that contains a full `n`-cycle is `2`-transitive. -/
theorem is_two_pretransitive_of_isPreprimitive_of_composite_of_isCycle
    {G : Type*} {α : Type*} [Group G] [Fintype α] [MulAction G α]
    [IsPreprimitive G α]
    (hcomp : 1 < Fintype.card α ∧ ¬ (Fintype.card α).Prime)
    {σ : G} (hσ : (MulAction.toPermHom G α σ).IsCycle)
    (hsupp : ∀ x : α, σ • x ≠ x) :
    IsMultiplyPretransitive G α 2 := by
  classical
  set n := Fintype.card α
  have : NeZero n := ⟨by omega⟩
  have hnonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hnonempty
  set τ : Perm α := MulAction.toPermHom G α σ
  have hτpow : ∀ k : ℕ, (τ ^ k) x₀ = σ ^ k • x₀ := fun k ↦ by
    change ((MulAction.toPermHom G α σ) ^ k) x₀ = σ ^ k • x₀
    rw [← map_pow]
    rfl
  have hσ_supp : τ.support = Finset.univ := by
    ext x
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    exact hsupp x
  have hord : orderOf τ = n := by
    rw [hσ.orderOf, hσ_supp, Finset.card_univ]
  have hpows_inj : Function.Injective fun k : ZMod n ↦ σ ^ k.val • x₀ := by
    intro a b hab
    have hpow : (τ ^ a.val) x₀ = (τ ^ b.val) x₀ := by
      rw [hτpow, hτpow]
      exact hab
    have hpow_eq : τ ^ a.val = τ ^ b.val := by
      have hcomm : (τ ^ a.val) * (τ ^ b.val)⁻¹ = 1 := by
        have hfix : ((τ ^ a.val) * (τ ^ b.val)⁻¹) ((τ ^ b.val) x₀) = (τ ^ b.val) x₀ := by
          simp [Perm.mul_apply, hpow]
        ext y
        have hy_supp : y ∈ τ.support := hσ_supp ▸ Finset.mem_univ y
        have hbx_supp : (τ ^ b.val) x₀ ∈ τ.support := hσ_supp ▸ Finset.mem_univ _
        obtain ⟨j, hj⟩ :=
          hσ.sameCycle (Perm.mem_support.mp hbx_supp) (Perm.mem_support.mp hy_supp)
        rw [← hj]
        have hcomm_j : Commute ((τ ^ a.val) * (τ ^ b.val)⁻¹) (τ ^ j) :=
          Commute.mul_left (((Commute.refl τ).pow_left a.val).zpow_right j)
            ((((Commute.refl τ).pow_left b.val).zpow_right j).inv_left)
        calc ((τ ^ a.val) * (τ ^ b.val)⁻¹) ((τ ^ j) ((τ ^ b.val) x₀))
            = (τ ^ j) (((τ ^ a.val) * (τ ^ b.val)⁻¹) ((τ ^ b.val) x₀)) := by
                simpa [Perm.mul_apply] using
                  congrArg (fun f : Perm α ↦ f ((τ ^ b.val) x₀)) hcomm_j.eq
          _ = (τ ^ j) ((τ ^ b.val) x₀) := by rw [hfix]
      exact mul_inv_eq_one.mp hcomm
    have hab_mod : a.val ≡ b.val [MOD orderOf τ] := pow_eq_pow_iff_modEq.mp hpow_eq
    have hab_mod' : a.val ≡ b.val [MOD n] := by rwa [hord] at hab_mod
    have : a.val = b.val := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hab_mod'
    exact ZMod.val_injective n this
  let e : ZMod n ≃ α := Equiv.ofBijective (fun k : ZMod n ↦ σ ^ k.val • x₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpows_inj, by simp [n]⟩)
  let φ : G →* Perm (ZMod n) :=
    { toFun := fun g ↦ e.symm.permCongr (MulAction.toPermHom G α g)
      map_one' := by ext k; simp [Equiv.permCongr_apply]
      map_mul' := fun g₁ g₂ ↦ by
        ext k
        simp [Equiv.permCongr_apply, mul_smul] }
  let H : Subgroup (Perm (ZMod n)) := φ.range
  have he_smul : ∀ (g : G) (k : ZMod n), e (φ g k) = g • e k := fun g k ↦ by
    simp [φ, Equiv.permCongr_apply]
  have htrans_H : HasTranslations H := by
    intro a
    refine ⟨σ ^ a.val, ?_⟩
    ext k
    apply e.injective
    rw [he_smul]
    change σ ^ a.val • (σ ^ k.val • x₀) = σ ^ (a + k).val • x₀
    rw [← mul_smul, ← pow_add, ← hτpow, ← hτpow]
    have hmod : (a.val + k.val) % n = (a + k).val := by rw [ZMod.val_add]
    have hpow : τ ^ (a.val + k.val) = τ ^ (a + k).val := by
      rw [pow_eq_pow_iff_modEq, hord, Nat.ModEq, hmod, Nat.mod_eq_of_lt (a + k).val_lt]
    exact congrArg (fun f : Perm α ↦ f x₀) hpow
  have : IsPreprimitive H (ZMod n) :=
    IsPreprimitive.of_surjective (M := G) (N := H) (φ := φ.rangeRestrict)
      (f := { toFun := e.symm
              map_smul' := fun g x ↦ by
                have h := he_smul g (e.symm x)
                rw [Equiv.apply_symm_apply] at h
                exact e.injective (by
                  change e (e.symm (g • x)) = e (φ g (e.symm x))
                  rw [Equiv.apply_symm_apply, h]) })
      e.symm.surjective
  have h2H : IsMultiplyPretransitive H (ZMod n) 2 :=
    is_two_pretransitive_zmod htrans_H hcomp
  rw [is_two_pretransitive_iff] at h2H ⊢
  intro a b c d hab hcd
  obtain ⟨⟨_, g, rfl⟩, hg1, hg2⟩ := h2H (e.symm.injective.ne hab) (e.symm.injective.ne hcd)
  refine ⟨g, ?_, ?_⟩
  · have := congrArg e hg1
    simpa [Subgroup.smul_def, Perm.smul_def, he_smul] using this
  · have := congrArg e hg2
    simpa [Subgroup.smul_def, Perm.smul_def, he_smul] using this

end MulAction
