/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.SymmetricCoherence
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Generator Lists and Label-Preserving Permutations for Free Symmetric Monoidal Categories

This module extracts the flattened generator list `toList X : List C` of an object `X` in
`FreeSymmetricMonoidalCategory C`, defines the category-like calculus of label-preserving position
bijections `PermHom L₁ L₂`, and constructs the invariant functorial map
`toPerm : (X ⟶ Y) → PermHom (toList X) (toList Y)`.

## Main declarations

* `CategoryTheory.FreeSymmetricMonoidalCategory.toList`: flattened list of object generators.
* `CategoryTheory.FreeSymmetricMonoidalCategory.PermHom`: label-preserving bijections between list
  positions, with `id`, `comp`, `symm`, `eqToHom`, `tensor`, `whiskerLeft`, `whiskerRight`, and
  `swap`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.toPermAux`,
  `CategoryTheory.FreeSymmetricMonoidalCategory.toPerm`: extraction of the underlying permutation
  from morphisms in `FreeSymmetricMonoidalCategory C`.

## References

* Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998,
  Chapter XI, §1, Theorem 1.
* André Joyal and Ross Street, *Braided tensor categories*, Advances in Mathematics 102 (1993),
  20–78.
-/

public section

universe u

namespace CategoryTheory

open MonoidalCategory BraidedCategory

namespace FreeSymmetricMonoidalCategory

local notation "FS" => FreeSymmetricMonoidalCategory

variable {C : Type u}

/-- Flatten an object of `FreeSymmetricMonoidalCategory C` into its list of generators. -/
@[expose]
def toList : FS C → List C
  | of c => [c]
  | unit => []
  | tensor X Y => toList X ++ toList Y

/-- Unfolding definition of `toList`. -/
theorem toList_def (X : FS C) :
    toList X = match X with
      | of c => [c]
      | unit => []
      | tensor A B => toList A ++ toList B := by
  cases X <;> rfl

@[simp, grind =]
theorem toList_of (c : C) : toList (of c) = [c] := rfl

@[simp, grind =]
theorem toList_unit : toList (𝟙_ (FS C)) = [] := rfl

@[simp, grind =]
theorem toList_unit_ctor : toList (unit : FS C) = [] := rfl

@[simp, grind =]
theorem toList_tensor (X Y : FS C) : toList (X ⊗ Y) = toList X ++ toList Y := rfl

@[simp, grind =]
theorem toList_tensor_ctor (X Y : FS C) : toList (X.tensor Y) = toList X ++ toList Y := rfl

/-- Label-preserving bijection between positions of generator lists `L₁` and `L₂`. -/
@[ext]
structure PermHom (L₁ L₂ : List C) : Type where
  /-- Underlying position bijection `Fin L₁.length ≃ Fin L₂.length`. -/
  equiv : Fin L₁.length ≃ Fin L₂.length
  /-- Generator labels are preserved along `equiv`. -/
  map_get : ∀ i : Fin L₁.length, L₂[equiv i] = L₁[i]

namespace PermHom

/-- Extensionality for `PermHom` by equality of `Fin` index values. -/
theorem ext_val {L₁ L₂ : List C} {p q : PermHom L₁ L₂}
    (h : ∀ i : Fin L₁.length, (p.equiv i : ℕ) = (q.equiv i : ℕ)) : p = q := by
  ext i; exact h i

/-- Identity label-preserving permutation on `L`. -/
def id (L : List C) : PermHom L L where
  equiv := Equiv.refl _
  map_get _ := rfl

@[simp, grind =]
theorem id_equiv_apply (L : List C) (i : Fin L.length) : (PermHom.id L).equiv i = i := by
  unfold PermHom.id; rfl

/-- Composition of label-preserving permutations. -/
def comp {L₁ L₂ L₃ : List C} (p : PermHom L₁ L₂) (q : PermHom L₂ L₃) : PermHom L₁ L₃ where
  equiv := p.equiv.trans q.equiv
  map_get i := (q.map_get (p.equiv i)).trans (p.map_get i)

@[simp, grind =]
theorem comp_equiv_apply {L₁ L₂ L₃ : List C} (p : PermHom L₁ L₂) (q : PermHom L₂ L₃)
    (i : Fin L₁.length) : (p.comp q).equiv i = q.equiv (p.equiv i) := by
  unfold PermHom.comp; rfl

/-- Inverse of a label-preserving permutation. -/
def symm {L₁ L₂ : List C} (p : PermHom L₁ L₂) : PermHom L₂ L₁ where
  equiv := p.equiv.symm
  map_get j := by simpa using (p.map_get (p.equiv.symm j)).symm

@[simp, grind =]
theorem symm_equiv_apply {L₁ L₂ : List C} (p : PermHom L₁ L₂) (j : Fin L₂.length) :
    p.symm.equiv j = p.equiv.symm j := by
  unfold PermHom.symm; rfl

/-- Canonical label-preserving permutation induced by an equality of lists `h : L₁ = L₂`. -/
def eqToHom {L₁ L₂ : List C} (h : L₁ = L₂) : PermHom L₁ L₂ where
  equiv := finCongr (congrArg List.length h)
  map_get i := by subst h; rfl

@[simp]
theorem eqToHom_equiv_val {L₁ L₂ : List C} (h : L₁ = L₂) (i : Fin L₁.length) :
    ((PermHom.eqToHom h).equiv i : ℕ) = (i : ℕ) := by
  unfold PermHom.eqToHom; rfl

@[simp]
theorem eqToHom_refl (L : List C) : PermHom.eqToHom (rfl : L = L) = PermHom.id L :=
  ext_val fun _ ↦ by simp

@[simp]
theorem comp_id {L₁ L₂ : List C} (p : PermHom L₁ L₂) : p.comp (PermHom.id L₂) = p :=
  ext_val fun _ ↦ by simp

@[simp]
theorem id_comp {L₁ L₂ : List C} (p : PermHom L₁ L₂) : (PermHom.id L₁).comp p = p :=
  ext_val fun _ ↦ by simp

@[simp]
theorem comp_assoc {L₁ L₂ L₃ L₄ : List C} (p : PermHom L₁ L₂) (q : PermHom L₂ L₃)
    (r : PermHom L₃ L₄) : (p.comp q).comp r = p.comp (q.comp r) :=
  ext_val fun _ ↦ by simp

@[simp]
theorem eqToHom_trans {L₁ L₂ L₃ : List C} (h₁ : L₁ = L₂) (h₂ : L₂ = L₃) :
    (PermHom.eqToHom h₁).comp (PermHom.eqToHom h₂) = PermHom.eqToHom (h₁.trans h₂) :=
  ext_val fun _ ↦ by simp

private def appendSplit (L R : List C) : Fin (L ++ R).length ≃ Fin L.length ⊕ Fin R.length :=
  (finCongr List.length_append).trans finSumFinEquiv.symm

private lemma appendSplit_inl_val (L R : List C) (i : Fin L.length) :
    ((appendSplit L R).symm (Sum.inl i) : ℕ) = i.1 := by
  simp [appendSplit]

private lemma appendSplit_inr_val (L R : List C) (j : Fin R.length) :
    ((appendSplit L R).symm (Sum.inr j) : ℕ) = L.length + j.1 := by
  simp [appendSplit]

private lemma appendSplit_get_inl (L R : List C) (i : Fin L.length) :
    (L ++ R)[(appendSplit L R).symm (Sum.inl i)] = L[i] := by
  have h : ((appendSplit L R).symm (Sum.inl i) : ℕ) = i.1 := appendSplit_inl_val L R i
  simp [Fin.getElem_fin, h, List.getElem_append_left i.2]

private lemma appendSplit_get_inr (L R : List C) (j : Fin R.length) :
    (L ++ R)[(appendSplit L R).symm (Sum.inr j)] = R[j] := by
  have h : ((appendSplit L R).symm (Sum.inr j) : ℕ) = L.length + j.1 :=
    appendSplit_inr_val L R j
  simp [Fin.getElem_fin, h, List.getElem_append_right (Nat.le_add_right L.length j.1)]

/-- Tensor product of label-preserving permutations on concatenated lists. -/
def tensor {L₁ L₂ R₁ R₂ : List C} (p : PermHom L₁ L₂) (q : PermHom R₁ R₂) :
    PermHom (L₁ ++ R₁) (L₂ ++ R₂) where
  equiv := (appendSplit L₁ R₁).trans
    ((Equiv.sumCongr p.equiv q.equiv).trans (appendSplit L₂ R₂).symm)
  map_get idx := by
    obtain ⟨s, rfl⟩ := (appendSplit L₁ R₁).symm.surjective idx
    rcases s with i | j
    · have hL : ((appendSplit L₁ R₁).trans
          ((Equiv.sumCongr p.equiv q.equiv).trans (appendSplit L₂ R₂).symm))
          ((appendSplit L₁ R₁).symm (Sum.inl i)) =
          (appendSplit L₂ R₂).symm (Sum.inl (p.equiv i)) := by
        simp [Equiv.trans_apply]
      exact (congrArg (fun k : Fin (L₂ ++ R₂).length ↦ (L₂ ++ R₂)[k]) hL).trans
        ((appendSplit_get_inl L₂ R₂ (p.equiv i)).trans
          ((p.map_get i).trans (appendSplit_get_inl L₁ R₁ i).symm))
    · have hR : ((appendSplit L₁ R₁).trans
          ((Equiv.sumCongr p.equiv q.equiv).trans (appendSplit L₂ R₂).symm))
          ((appendSplit L₁ R₁).symm (Sum.inr j)) =
          (appendSplit L₂ R₂).symm (Sum.inr (q.equiv j)) := by
        simp [Equiv.trans_apply]
      exact (congrArg (fun k : Fin (L₂ ++ R₂).length ↦ (L₂ ++ R₂)[k]) hR).trans
        ((appendSplit_get_inr L₂ R₂ (q.equiv j)).trans
          ((q.map_get j).trans (appendSplit_get_inr L₁ R₁ j).symm))

/-- Left whiskering of a label-preserving permutation by a prefix list `L`. -/
def whiskerLeft (L : List C) {R₁ R₂ : List C} (q : PermHom R₁ R₂) :
    PermHom (L ++ R₁) (L ++ R₂) :=
  PermHom.tensor (PermHom.id L) q

/-- Right whiskering of a label-preserving permutation by a suffix list `R`. -/
def whiskerRight {L₁ L₂ : List C} (p : PermHom L₁ L₂) (R : List C) :
    PermHom (L₁ ++ R) (L₂ ++ R) :=
  PermHom.tensor p (PermHom.id R)

/-- Block swap label-preserving permutation `L ++ R ≃ R ++ L`. -/
def swap (L R : List C) : PermHom (L ++ R) (R ++ L) where
  equiv := (appendSplit L R).trans ((Equiv.sumComm _ _).trans (appendSplit R L).symm)
  map_get idx := by
    obtain ⟨s, rfl⟩ := (appendSplit L R).symm.surjective idx
    rcases s with i | j
    · have hL : ((appendSplit L R).trans ((Equiv.sumComm _ _).trans (appendSplit R L).symm))
          ((appendSplit L R).symm (Sum.inl i)) = (appendSplit R L).symm (Sum.inr i) := by
        simp [Equiv.trans_apply]
      exact (congrArg (fun k : Fin (R ++ L).length ↦ (R ++ L)[k]) hL).trans
        ((appendSplit_get_inr R L i).trans (appendSplit_get_inl L R i).symm)
    · have hR : ((appendSplit L R).trans ((Equiv.sumComm _ _).trans (appendSplit R L).symm))
          ((appendSplit L R).symm (Sum.inr j)) = (appendSplit R L).symm (Sum.inl j) := by
        simp [Equiv.trans_apply]
      exact (congrArg (fun k : Fin (R ++ L).length ↦ (R ++ L)[k]) hR).trans
        ((appendSplit_get_inl R L j).trans (appendSplit_get_inr L R j).symm)

private lemma tensor_eq_val_inl {L₁ L₂ R₁ R₂ : List C} (p : PermHom L₁ L₂) (q : PermHom R₁ R₂)
    (i : Fin L₁.length) :
    ((PermHom.tensor p q).equiv ((appendSplit L₁ R₁).symm (Sum.inl i)) : ℕ) = (p.equiv i : ℕ) := by
  unfold PermHom.tensor
  simp [Equiv.trans_apply, appendSplit_inl_val]

private lemma tensor_eq_val_inr {L₁ L₂ R₁ R₂ : List C} (p : PermHom L₁ L₂) (q : PermHom R₁ R₂)
    (j : Fin R₁.length) :
    ((PermHom.tensor p q).equiv ((appendSplit L₁ R₁).symm (Sum.inr j)) : ℕ) =
      L₂.length + (q.equiv j : ℕ) := by
  unfold PermHom.tensor
  simp [Equiv.trans_apply, appendSplit_inr_val]

private lemma swap_eq_val_inl (L R : List C) (i : Fin L.length) :
    ((PermHom.swap L R).equiv ((appendSplit L R).symm (Sum.inl i)) : ℕ) = R.length + i.1 := by
  unfold PermHom.swap
  simp [Equiv.trans_apply, appendSplit_inr_val]

private lemma swap_eq_val_inr (L R : List C) (j : Fin R.length) :
    ((PermHom.swap L R).equiv ((appendSplit L R).symm (Sum.inr j)) : ℕ) = j.1 := by
  unfold PermHom.swap
  simp [Equiv.trans_apply, appendSplit_inl_val]

private lemma tensor_val_lt {L₁ L₂ R₁ R₂ : List C} (p : PermHom L₁ L₂) (q : PermHom R₁ R₂)
    (i : Fin (L₁ ++ R₁).length) :
    ((PermHom.tensor p q).equiv i : ℕ) =
      if h : (i : ℕ) < L₁.length then (p.equiv ⟨i.1, h⟩ : ℕ)
      else L₂.length + (q.equiv ⟨i.1 - L₁.length, by
        have hi : (i : ℕ) < L₁.length + R₁.length := by simpa [List.length_append] using i.2
        omega⟩ : ℕ) := by
  obtain ⟨s, rfl⟩ := (appendSplit L₁ R₁).symm.surjective i
  rcases s with i₀ | j₀
  · have hi₀ : ((appendSplit L₁ R₁).symm (Sum.inl i₀) : ℕ) < L₁.length := by
      rw [appendSplit_inl_val]; exact i₀.2
    rw [tensor_eq_val_inl]
    split_ifs
    exact congrArg Fin.val (congrArg p.equiv (Fin.ext (appendSplit_inl_val L₁ R₁ i₀).symm))
  · have hge : ¬ ((appendSplit L₁ R₁).symm (Sum.inr j₀) : ℕ) < L₁.length := by
      rw [appendSplit_inr_val]; omega
    rw [tensor_eq_val_inr]
    split_ifs
    have hsub : ((appendSplit L₁ R₁).symm (Sum.inr j₀) : ℕ) - L₁.length = j₀.1 := by
      rw [appendSplit_inr_val]; omega
    exact congrArg (L₂.length + ·) (congrArg Fin.val (congrArg q.equiv (Fin.ext hsub.symm)))

/-- Index value of `PermHom.tensor p q` on the left block. -/
theorem tensor_val_of_lt {L₁ L₂ R₁ R₂ : List C} (p : PermHom L₁ L₂) (q : PermHom R₁ R₂)
    (i : Fin (L₁ ++ R₁).length) (i₁ : Fin L₁.length) (hi : (i : ℕ) = i₁.1) :
    ((PermHom.tensor p q).equiv i : ℕ) = (p.equiv i₁ : ℕ) := by
  rw [tensor_val_lt]
  split_ifs with hlt
  · exact congrArg Fin.val (congrArg p.equiv (Fin.ext hi))
  · exact absurd (hi ▸ i₁.2) hlt

/-- Index value of `PermHom.tensor p q` on the right block. -/
theorem tensor_val_of_ge {L₁ L₂ R₁ R₂ : List C} (p : PermHom L₁ L₂) (q : PermHom R₁ R₂)
    (i : Fin (L₁ ++ R₁).length) (j₁ : Fin R₁.length) (hi : (i : ℕ) = L₁.length + j₁.1) :
    ((PermHom.tensor p q).equiv i : ℕ) = L₂.length + (q.equiv j₁ : ℕ) := by
  rw [tensor_val_lt]
  split_ifs with hlt
  · omega
  · exact congrArg (L₂.length + ·)
      (congrArg Fin.val (congrArg q.equiv (Fin.ext (by dsimp only; omega))))

/-- Index value of `PermHom.whiskerLeft L q` on the left block. -/
theorem whiskerLeft_val_of_lt (L : List C) {R₁ R₂ : List C} (q : PermHom R₁ R₂)
    (i : Fin (L ++ R₁).length) (hi : (i : ℕ) < L.length) :
    ((PermHom.whiskerLeft L q).equiv i : ℕ) = i.1 := by
  unfold PermHom.whiskerLeft
  exact (tensor_val_of_lt (PermHom.id L) q i ⟨i.1, hi⟩ rfl).trans (by simp)

/-- Index value of `PermHom.whiskerLeft L q` on the right block. -/
theorem whiskerLeft_val_of_ge (L : List C) {R₁ R₂ : List C} (q : PermHom R₁ R₂)
    (i : Fin (L ++ R₁).length) (j : Fin R₁.length) (hi : (i : ℕ) = L.length + j.1) :
    ((PermHom.whiskerLeft L q).equiv i : ℕ) = L.length + (q.equiv j : ℕ) := by
  unfold PermHom.whiskerLeft
  exact tensor_val_of_ge (PermHom.id L) q i j hi

/-- Index value of `PermHom.whiskerRight p R` on the left block. -/
theorem whiskerRight_val_of_lt {L₁ L₂ : List C} (p : PermHom L₁ L₂) (R : List C)
    (i : Fin (L₁ ++ R).length) (i₁ : Fin L₁.length) (hi : (i : ℕ) = i₁.1) :
    ((PermHom.whiskerRight p R).equiv i : ℕ) = (p.equiv i₁ : ℕ) := by
  unfold PermHom.whiskerRight
  exact tensor_val_of_lt p (PermHom.id R) i i₁ hi

/-- Index value of `PermHom.whiskerRight p R` on the right block. -/
theorem whiskerRight_val_of_ge {L₁ L₂ : List C} (p : PermHom L₁ L₂) (R : List C)
    (i : Fin (L₁ ++ R).length) (j : Fin R.length) (hi : (i : ℕ) = L₁.length + j.1) :
    ((PermHom.whiskerRight p R).equiv i : ℕ) = L₂.length + j.1 := by
  unfold PermHom.whiskerRight
  exact (tensor_val_of_ge p (PermHom.id R) i j hi).trans (by simp)

private lemma swap_val_lt (L R : List C) (i : Fin (L ++ R).length) :
    ((PermHom.swap L R).equiv i : ℕ) =
      if (i : ℕ) < L.length then R.length + i.1 else i.1 - L.length := by
  obtain ⟨s, rfl⟩ := (appendSplit L R).symm.surjective i
  rcases s with i₀ | j₀
  · rw [swap_eq_val_inl, appendSplit_inl_val]
    split_ifs with hlt
    · rfl
    · exact absurd i₀.2 hlt
  · rw [swap_eq_val_inr, appendSplit_inr_val]
    split_ifs with hlt
    · omega
    · omega

/-- Index value of `PermHom.swap L R` on the left block. -/
theorem swap_val_of_lt (L R : List C) (i : Fin (L ++ R).length) (hi : (i : ℕ) < L.length) :
    ((PermHom.swap L R).equiv i : ℕ) = R.length + i.1 := by
  rw [swap_val_lt]; split_ifs; rfl

/-- Index value of `PermHom.swap L R` on the right block. -/
theorem swap_val_of_ge (L R : List C) (i : Fin (L ++ R).length) (hi : L.length ≤ (i : ℕ)) :
    ((PermHom.swap L R).equiv i : ℕ) = i.1 - L.length := by
  rw [swap_val_lt]; split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.mpr hi)
  · rfl

private lemma tensor_def_eq {L₁ R₁ L₂ R₂ : List C} (p : PermHom L₁ R₁) (q : PermHom L₂ R₂) :
    PermHom.tensor p q = (PermHom.whiskerRight p L₂).comp (PermHom.whiskerLeft R₁ q) := by
  apply ext_val; intro i
  rw [comp_equiv_apply]
  rcases Nat.lt_or_ge i.1 L₁.length with h₁ | h₁
  · have hf := (p.equiv ⟨i.1, h₁⟩).2
    have hw : ((PermHom.whiskerRight p L₂).equiv i : ℕ) = (p.equiv ⟨i.1, h₁⟩ : ℕ) :=
      whiskerRight_val_of_lt p L₂ i ⟨i.1, h₁⟩ rfl
    rw [tensor_val_of_lt p q i ⟨i.1, h₁⟩ rfl,
      whiskerLeft_val_of_lt R₁ q _ (hw ▸ hf), hw]
  · have hi : i.1 - L₁.length < L₂.length := by
      have hlen := i.2; simp only [List.length_append] at hlen; omega
    let j : Fin L₂.length := ⟨i.1 - L₁.length, hi⟩
    have hw : ((PermHom.whiskerRight p L₂).equiv i : ℕ) = R₁.length + j.1 :=
      whiskerRight_val_of_ge p L₂ i j (by simp [j]; omega)
    rw [tensor_val_of_ge p q i j (by simp [j]; omega),
      whiskerLeft_val_of_ge R₁ q _ j hw]

private lemma id_tensor_id (L R : List C) :
    PermHom.tensor (PermHom.id L) (PermHom.id R) = PermHom.id (L ++ R) := by
  apply ext_val; intro i
  rw [id_equiv_apply]
  rcases Nat.lt_or_ge i.1 L.length with h₁ | h₁
  · rw [tensor_val_of_lt _ _ i ⟨i.1, h₁⟩ rfl]; simp
  · have hi : i.1 - L.length < R.length := by
      have hlen := i.2; simp only [List.length_append] at hlen; omega
    let j : Fin R.length := ⟨i.1 - L.length, hi⟩
    rw [tensor_val_of_ge _ _ i j (by simp [j]; omega)]; simp [j]; omega

private lemma tensor_comp_tensor {A₁ B₁ C₁ A₂ B₂ C₂ : List C}
    (p₁ : PermHom A₁ B₁) (p₂ : PermHom A₂ B₂) (q₁ : PermHom B₁ C₁) (q₂ : PermHom B₂ C₂) :
    (p₁.tensor p₂).comp (q₁.tensor q₂) = (p₁.comp q₁).tensor (p₂.comp q₂) := by
  apply ext_val; intro i
  rw [comp_equiv_apply]
  rcases Nat.lt_or_ge i.1 A₁.length with h₁ | h₁
  · have hpt : ((p₁.tensor p₂).equiv i : ℕ) = (p₁.equiv ⟨i.1, h₁⟩ : ℕ) :=
      tensor_val_of_lt p₁ p₂ i ⟨i.1, h₁⟩ rfl
    rw [tensor_val_of_lt q₁ q₂ _ (p₁.equiv ⟨i.1, h₁⟩) hpt,
      tensor_val_of_lt (p₁.comp q₁) (p₂.comp q₂) i ⟨i.1, h₁⟩ rfl]
    simp
  · have hi : i.1 - A₁.length < A₂.length := by
      have hlen := i.2; simp only [List.length_append] at hlen; omega
    let j : Fin A₂.length := ⟨i.1 - A₁.length, hi⟩
    have hpt : ((p₁.tensor p₂).equiv i : ℕ) = B₁.length + (p₂.equiv j : ℕ) :=
      tensor_val_of_ge p₁ p₂ i j (by simp [j]; omega)
    rw [tensor_val_of_ge q₁ q₂ _ (p₂.equiv j) hpt,
      tensor_val_of_ge (p₁.comp q₁) (p₂.comp q₂) i j (by simp [j]; omega)]
    simp

private lemma whiskerLeft_id_eq (L R : List C) :
    PermHom.whiskerLeft L (PermHom.id R) = PermHom.id (L ++ R) :=
  id_tensor_id L R

private lemma id_whiskerRight_eq (L R : List C) :
    PermHom.whiskerRight (PermHom.id L) R = PermHom.id (L ++ R) :=
  id_tensor_id L R

private lemma whiskerLeft_eqToHom (L : List C) {R₁ R₂ : List C} (h : R₁ = R₂) :
    PermHom.whiskerLeft L (PermHom.eqToHom h) = PermHom.eqToHom (congrArg (L ++ ·) h) := by
  subst h; rw [eqToHom_refl, whiskerLeft_id_eq, eqToHom_refl]

private lemma whiskerRight_eqToHom {L₁ L₂ : List C} (h : L₁ = L₂) (R : List C) :
    PermHom.whiskerRight (PermHom.eqToHom h) R = PermHom.eqToHom (congrArg (· ++ R) h) := by
  subst h; rw [eqToHom_refl, id_whiskerRight_eq, eqToHom_refl]

private lemma tensor_assoc_eqToHom {A₁ A₂ A₃ B₁ B₂ B₃ : List C}
    (p₁ : PermHom A₁ B₁) (p₂ : PermHom A₂ B₂) (p₃ : PermHom A₃ B₃) :
    ((p₁.tensor p₂).tensor p₃).comp (eqToHom (List.append_assoc B₁ B₂ B₃)) =
      (eqToHom (List.append_assoc A₁ A₂ A₃)).comp (p₁.tensor (p₂.tensor p₃)) := by
  apply ext_val; intro i
  simp only [comp_equiv_apply, eqToHom_equiv_val]
  have hi : i.1 < A₁.length + A₂.length + A₃.length := by
    simpa [List.length_append, Nat.add_assoc] using i.2
  rcases Nat.lt_or_ge i.1 A₁.length with h₁ | h₁
  · have h12 : i.1 < (A₁ ++ A₂).length := by simp [List.length_append]; omega
    rw [tensor_val_of_lt _ _ i ⟨i.1, h12⟩ rfl,
      tensor_val_of_lt _ _ ⟨i.1, h12⟩ ⟨i.1, h₁⟩ rfl,
      tensor_val_of_lt _ _ _ ⟨i.1, h₁⟩ rfl]
  · rcases Nat.lt_or_ge i.1 (A₁.length + A₂.length) with h₂ | h₂
    · have h12 : i.1 < (A₁ ++ A₂).length := by simp [List.length_append]; omega
      let j : Fin A₂.length := ⟨i.1 - A₁.length, by omega⟩
      let j' : Fin (A₂ ++ A₃).length := ⟨j.1, by simp [List.length_append, j]; omega⟩
      have hR : ((eqToHom (List.append_assoc A₁ A₂ A₃)).equiv i : ℕ) = A₁.length + j'.1 := by
        simp [j', j]; omega
      rw [tensor_val_of_lt _ _ i ⟨i.1, h12⟩ rfl,
        tensor_val_of_ge _ _ ⟨i.1, h12⟩ j (by simp [j]; omega),
        tensor_val_of_ge _ _ _ j' hR,
        tensor_val_of_lt _ _ j' j rfl]
    · let j₃ : Fin A₃.length := ⟨i.1 - (A₁.length + A₂.length), by omega⟩
      have hL : (i : ℕ) = (A₁ ++ A₂).length + j₃.1 := by simp [List.length_append, j₃]; omega
      let j₂₃ : Fin (A₂ ++ A₃).length := ⟨A₂.length + j₃.1, by simp [List.length_append, j₃]; omega⟩
      have hR : ((eqToHom (List.append_assoc A₁ A₂ A₃)).equiv i : ℕ) = A₁.length + j₂₃.1 := by
        simp [j₂₃, j₃]; omega
      rw [tensor_val_of_ge _ _ i j₃ hL,
        tensor_val_of_ge _ _ _ j₂₃ hR,
        tensor_val_of_ge _ _ j₂₃ j₃ rfl,
        List.length_append, Nat.add_assoc]

private lemma ρ_naturality_eq {L₁ L₂ : List C} (p : PermHom L₁ L₂) :
    (p.whiskerRight ([] : List C)).comp (eqToHom (List.append_nil L₂)) =
      (eqToHom (List.append_nil L₁)).comp p := by
  apply ext_val; intro i
  simp only [comp_equiv_apply, eqToHom_equiv_val]
  have hi : i.1 < L₁.length := by simpa using i.2
  rw [whiskerRight_val_of_lt p [] i ⟨i.1, hi⟩ rfl]; rfl

private lemma l_naturality_eq {L₁ L₂ : List C} (p : PermHom L₁ L₂) :
    (PermHom.whiskerLeft ([] : List C) p).comp (eqToHom (List.nil_append L₂)) =
      (eqToHom (List.nil_append L₁)).comp p := by
  apply ext_val; intro i
  simp only [comp_equiv_apply, eqToHom_equiv_val]
  have hi : i.1 < L₁.length := i.2
  rw [whiskerLeft_val_of_ge [] p i ⟨i.1, hi⟩ (by simp)]; simp

private lemma swap_naturality_eq {A₁ A₂ B₁ B₂ : List C}
    (p : PermHom A₁ B₁) (q : PermHom A₂ B₂) :
    (p.tensor q).comp (swap B₁ B₂) = (swap A₁ A₂).comp (q.tensor p) := by
  apply ext_val; intro i
  rw [comp_equiv_apply, comp_equiv_apply]
  rcases Nat.lt_or_ge i.1 A₁.length with h₁ | h₁
  · have hf := (p.equiv ⟨i.1, h₁⟩).2
    have hpt : ((p.tensor q).equiv i : ℕ) = (p.equiv ⟨i.1, h₁⟩ : ℕ) :=
      tensor_val_of_lt p q i ⟨i.1, h₁⟩ rfl
    have hsw : ((swap A₁ A₂).equiv i : ℕ) = A₂.length + i.1 := swap_val_of_lt A₁ A₂ i h₁
    rw [swap_val_of_lt B₁ B₂ _ (hpt ▸ hf), hpt, tensor_val_of_ge q p _ ⟨i.1, h₁⟩ hsw]
  · have hi : i.1 - A₁.length < A₂.length := by
      have hlen := i.2; simp only [List.length_append] at hlen; omega
    let j : Fin A₂.length := ⟨i.1 - A₁.length, hi⟩
    have hpt : ((p.tensor q).equiv i : ℕ) = B₁.length + (q.equiv j : ℕ) :=
      tensor_val_of_ge p q i j (by simp [j]; omega)
    have hsw : ((swap A₁ A₂).equiv i : ℕ) = j.1 := swap_val_of_ge A₁ A₂ i h₁
    rw [swap_val_of_ge B₁ B₂ _ (by rw [hpt]; omega), hpt,
      tensor_val_of_lt q p _ j hsw]
    omega

private lemma hexagon_forward_eq (L₁ L₂ L₃ : List C) :
    (eqToHom (List.append_assoc L₁ L₂ L₃)).comp
        ((swap L₁ (L₂ ++ L₃)).comp (eqToHom (List.append_assoc L₂ L₃ L₁))) =
      ((swap L₁ L₂).whiskerRight L₃).comp
        ((eqToHom (List.append_assoc L₂ L₁ L₃)).comp ((swap L₁ L₃).whiskerLeft L₂)) := by
  apply ext_val; intro i
  simp only [comp_equiv_apply, eqToHom_equiv_val]
  have hi : i.1 < L₁.length + L₂.length + L₃.length := by
    simpa [List.length_append, Nat.add_assoc] using i.2
  rcases Nat.lt_or_ge i.1 L₁.length with h₁ | h₁
  · have h12 : i.1 < (L₁ ++ L₂).length := by simp [List.length_append]; omega
    have hL : ((eqToHom (List.append_assoc L₁ L₂ L₃)).equiv i : ℕ) < L₁.length := by simp [h₁]
    rw [swap_val_of_lt _ _ _ hL, eqToHom_equiv_val, List.length_append]
    have hwR : ((whiskerRight (swap L₁ L₂) L₃).equiv i : ℕ) = L₂.length + i.1 := by
      rw [whiskerRight_val_of_lt _ _ i ⟨i.1, h12⟩ rfl, swap_val_of_lt _ _ _ h₁]
    let j : Fin (L₁ ++ L₃).length := ⟨i.1, by simp [List.length_append]; omega⟩
    have hR : ((eqToHom (List.append_assoc L₂ L₁ L₃)).equiv
        ((whiskerRight (swap L₁ L₂) L₃).equiv i) : ℕ) = L₂.length + j.1 := by
      rw [eqToHom_equiv_val, hwR]
    rw [whiskerLeft_val_of_ge _ _ _ j hR, swap_val_of_lt _ _ j h₁]; simp [j]; omega
  · rcases Nat.lt_or_ge i.1 (L₁.length + L₂.length) with h₂ | h₂
    · have h12 : i.1 < (L₁ ++ L₂).length := by simp [List.length_append]; omega
      have hL : L₁.length ≤ ((eqToHom (List.append_assoc L₁ L₂ L₃)).equiv i : ℕ) := by simp [h₁]
      rw [swap_val_of_ge _ _ _ hL, eqToHom_equiv_val]
      have hwR : ((whiskerRight (swap L₁ L₂) L₃).equiv i : ℕ) = i.1 - L₁.length := by
        rw [whiskerRight_val_of_lt _ _ i ⟨i.1, h12⟩ rfl, swap_val_of_ge _ _ _ h₁]
      have hR : ((eqToHom (List.append_assoc L₂ L₁ L₃)).equiv
          ((whiskerRight (swap L₁ L₂) L₃).equiv i) : ℕ) < L₂.length := by
        rw [eqToHom_equiv_val, hwR]; omega
      rw [whiskerLeft_val_of_lt _ _ _ hR, eqToHom_equiv_val, hwR]
    · have hL : L₁.length ≤ ((eqToHom (List.append_assoc L₁ L₂ L₃)).equiv i : ℕ) := by simp [h₁]
      rw [swap_val_of_ge _ _ _ hL, eqToHom_equiv_val]
      let j₀ : Fin L₃.length := ⟨i.1 - (L₁.length + L₂.length), by omega⟩
      have hi_eq : (i : ℕ) = (L₁ ++ L₂).length + j₀.1 := by simp [List.length_append, j₀]; omega
      have hwR : ((whiskerRight (swap L₁ L₂) L₃).equiv i : ℕ) =
          (L₂ ++ L₁).length + j₀.1 := whiskerRight_val_of_ge _ _ i j₀ hi_eq
      let j : Fin (L₁ ++ L₃).length := ⟨L₁.length + j₀.1, by simp [List.length_append, j₀]; omega⟩
      have hR : ((eqToHom (List.append_assoc L₂ L₁ L₃)).equiv
          ((whiskerRight (swap L₁ L₂) L₃).equiv i) : ℕ) = L₂.length + j.1 := by
        rw [eqToHom_equiv_val, hwR, List.length_append]; simp [j]; omega
      rw [whiskerLeft_val_of_ge _ _ _ j hR, swap_val_of_ge _ _ j (by simp [j])]
      simp [j, j₀]; omega

private lemma hexagon_reverse_eq (L₁ L₂ L₃ : List C) :
    (eqToHom (List.append_assoc L₁ L₂ L₃).symm).comp
        ((swap (L₁ ++ L₂) L₃).comp (eqToHom (List.append_assoc L₃ L₁ L₂).symm)) =
      ((swap L₂ L₃).whiskerLeft L₁).comp
        ((eqToHom (List.append_assoc L₁ L₃ L₂).symm).comp ((swap L₁ L₃).whiskerRight L₂)) := by
  apply ext_val; intro i
  simp only [comp_equiv_apply, eqToHom_equiv_val]
  have hi : i.1 < L₁.length + L₂.length + L₃.length := by
    simpa [List.length_append, Nat.add_assoc] using i.2
  rcases Nat.lt_or_ge i.1 L₁.length with h₁ | h₁
  · have hL : ((eqToHom (List.append_assoc L₁ L₂ L₃).symm).equiv i : ℕ) < (L₁ ++ L₂).length := by
      simp [List.length_append]; omega
    rw [swap_val_of_lt _ _ _ hL, eqToHom_equiv_val]
    have hwL : ((whiskerLeft L₁ (swap L₂ L₃)).equiv i : ℕ) = i.1 :=
      whiskerLeft_val_of_lt _ _ i h₁
    let j₁ : Fin (L₁ ++ L₃).length := ⟨i.1, by simp [List.length_append]; omega⟩
    have hR : ((eqToHom (List.append_assoc L₁ L₃ L₂).symm).equiv
        ((whiskerLeft L₁ (swap L₂ L₃)).equiv i) : ℕ) = j₁.1 := by
      rw [eqToHom_equiv_val, hwL]
    rw [whiskerRight_val_of_lt _ _ _ j₁ hR, swap_val_of_lt _ _ j₁ h₁]
  · rcases Nat.lt_or_ge i.1 (L₁.length + L₂.length) with h₂ | h₂
    · have hL : ((eqToHom (List.append_assoc L₁ L₂ L₃).symm).equiv i : ℕ) <
          (L₁ ++ L₂).length := by
        simp [List.length_append]; omega
      rw [swap_val_of_lt _ _ _ hL, eqToHom_equiv_val]
      let j₀ : Fin (L₂ ++ L₃).length :=
        ⟨i.1 - L₁.length, by simp [List.length_append]; omega⟩
      have hwL : ((whiskerLeft L₁ (swap L₂ L₃)).equiv i : ℕ) =
          L₁.length + ((swap L₂ L₃).equiv j₀ : ℕ) :=
        whiskerLeft_val_of_ge _ _ i j₀ (by simp [j₀]; omega)
      have hs : ((swap L₂ L₃).equiv j₀ : ℕ) = L₃.length + j₀.1 :=
        swap_val_of_lt _ _ j₀ (by simp [j₀]; omega)
      let j₂ : Fin L₂.length := ⟨j₀.1, by simp [j₀]; omega⟩
      have hR : ((eqToHom (List.append_assoc L₁ L₃ L₂).symm).equiv
          ((whiskerLeft L₁ (swap L₂ L₃)).equiv i) : ℕ) = (L₁ ++ L₃).length + j₂.1 := by
        rw [eqToHom_equiv_val, hwL, hs]; simp [List.length_append, j₂]; omega
      rw [whiskerRight_val_of_ge _ _ _ j₂ hR]
      simp [List.length_append, j₂, j₀]; omega
    · have hL : (L₁ ++ L₂).length ≤
          ((eqToHom (List.append_assoc L₁ L₂ L₃).symm).equiv i : ℕ) := by
        simp [List.length_append]; omega
      rw [swap_val_of_ge _ _ _ hL, eqToHom_equiv_val]
      let j₀ : Fin (L₂ ++ L₃).length :=
        ⟨i.1 - L₁.length, by simp [List.length_append]; omega⟩
      have hwL : ((whiskerLeft L₁ (swap L₂ L₃)).equiv i : ℕ) =
          L₁.length + ((swap L₂ L₃).equiv j₀ : ℕ) :=
        whiskerLeft_val_of_ge _ _ i j₀ (by simp [j₀]; omega)
      have hs : ((swap L₂ L₃).equiv j₀ : ℕ) = j₀.1 - L₂.length :=
        swap_val_of_ge _ _ j₀ (by simp [j₀]; omega)
      let j₁ : Fin (L₁ ++ L₃).length :=
        ⟨L₁.length + (j₀.1 - L₂.length), by simp [List.length_append, j₀]; omega⟩
      have hR : ((eqToHom (List.append_assoc L₁ L₃ L₂).symm).equiv
          ((whiskerLeft L₁ (swap L₂ L₃)).equiv i) : ℕ) = j₁.1 := by
        rw [eqToHom_equiv_val, hwL, hs]
      rw [whiskerRight_val_of_lt _ _ _ j₁ hR, swap_val_of_ge _ _ j₁ (by simp [j₁])]
      simp [List.length_append, j₁, j₀]; omega

private lemma swap_comp_swap_eq (L₁ L₂ : List C) :
    (swap L₁ L₂).comp (swap L₂ L₁) = PermHom.id (L₁ ++ L₂) := by
  apply ext_val; intro i
  rw [comp_equiv_apply, id_equiv_apply]
  rcases Nat.lt_or_ge i.1 L₁.length with h₁ | h₁
  · rw [swap_val_of_ge _ _ _ (by rw [swap_val_of_lt _ _ i h₁]; omega),
      swap_val_of_lt _ _ i h₁]
    omega
  · have hs : ((swap L₁ L₂).equiv i : ℕ) < L₂.length := by
      have hlen := i.2; simp only [List.length_append] at hlen
      rw [swap_val_of_ge _ _ i h₁]; omega
    rw [swap_val_of_lt _ _ _ hs, swap_val_of_ge _ _ i h₁]
    omega

private lemma pentagon_perm_eq (L₁ L₂ L₃ L₄ : List C) :
    ((eqToHom (List.append_assoc L₁ L₂ L₃)).whiskerRight L₄).comp
        ((eqToHom (List.append_assoc L₁ (L₂ ++ L₃) L₄)).comp
          ((eqToHom (List.append_assoc L₂ L₃ L₄)).whiskerLeft L₁)) =
      (eqToHom (List.append_assoc (L₁ ++ L₂) L₃ L₄)).comp
        (eqToHom (List.append_assoc L₁ L₂ (L₃ ++ L₄))) := by
  rw [whiskerRight_eqToHom, whiskerLeft_eqToHom]
  apply ext_val; intro i; simp

private lemma triangle_perm_eq (L₁ L₂ : List C) :
    (eqToHom (List.append_assoc L₁ ([] : List C) L₂)).comp
        ((eqToHom (List.nil_append L₂)).whiskerLeft L₁) =
      (eqToHom (List.append_nil L₁)).whiskerRight L₂ := by
  rw [whiskerLeft_eqToHom, whiskerRight_eqToHom]
  apply ext_val; intro i; simp

end PermHom

local infixr:10 " ⟶ₛ " => Hom

/-- Extract the underlying `PermHom` of a formal morphism in `FreeSymmetricMonoidalCategory C`.
-/
def toPermAux : ∀ {X Y : FS C}, (X ⟶ₛ Y) → PermHom (toList X) (toList Y)
  | _, _, Hom.id X => PermHom.id (toList X)
  | _, _, Hom.α_hom X Y Z => PermHom.eqToHom (List.append_assoc _ _ _)
  | _, _, Hom.α_inv X Y Z => PermHom.eqToHom (List.append_assoc _ _ _).symm
  | _, _, Hom.l_hom X => PermHom.eqToHom (List.nil_append _)
  | _, _, Hom.l_inv X => PermHom.eqToHom (List.nil_append _).symm
  | _, _, Hom.ρ_hom X => PermHom.eqToHom (List.append_nil _)
  | _, _, Hom.ρ_inv X => PermHom.eqToHom (List.append_nil _).symm
  | _, _, Hom.β_hom X Y => PermHom.swap (toList X) (toList Y)
  | _, _, Hom.comp f g => (toPermAux f).comp (toPermAux g)
  | _, _, Hom.whiskerLeft X f => PermHom.whiskerLeft (toList X) (toPermAux f)
  | _, _, Hom.whiskerRight f Y => PermHom.whiskerRight (toPermAux f) (toList Y)
  | _, _, Hom.tensor f g => PermHom.tensor (toPermAux f) (toPermAux g)

private lemma toPermAux_respects {X Y : FS C} {f g : X ⟶ₛ Y} (h : HomEquiv f g) :
    toPermAux f = toPermAux g := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => dsimp only [toPermAux]; rw [ih₁, ih₂]
  | whiskerLeft _ _ _ _ ih => dsimp only [toPermAux]; rw [ih]
  | whiskerRight _ _ _ _ ih => dsimp only [toPermAux]; rw [ih]
  | tensor _ _ ih₁ ih₂ => dsimp only [toPermAux]; rw [ih₁, ih₂]
  | tensorHom_def f g => exact PermHom.tensor_def_eq (toPermAux f) (toPermAux g)
  | comp_id f => exact PermHom.comp_id (toPermAux f)
  | id_comp f => exact PermHom.id_comp (toPermAux f)
  | assoc f g h => exact PermHom.comp_assoc (toPermAux f) (toPermAux g) (toPermAux h)
  | id_tensorHom_id => exact PermHom.id_tensor_id _ _
  | tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ =>
    exact PermHom.tensor_comp_tensor (toPermAux f₁) (toPermAux f₂) (toPermAux g₁) (toPermAux g₂)
  | whiskerLeft_id X Y => exact PermHom.whiskerLeft_id_eq (toList X) (toList Y)
  | id_whiskerRight X Y => exact PermHom.id_whiskerRight_eq (toList X) (toList Y)
  | α_hom_inv => exact (PermHom.eqToHom_trans _ _).trans (PermHom.eqToHom_refl _)
  | α_inv_hom => exact (PermHom.eqToHom_trans _ _).trans (PermHom.eqToHom_refl _)
  | associator_naturality f₁ f₂ f₃ =>
    exact PermHom.tensor_assoc_eqToHom (toPermAux f₁) (toPermAux f₂) (toPermAux f₃)
  | ρ_hom_inv => exact (PermHom.eqToHom_trans _ _).trans (PermHom.eqToHom_refl _)
  | ρ_inv_hom => exact (PermHom.eqToHom_trans _ _).trans (PermHom.eqToHom_refl _)
  | ρ_naturality f => exact PermHom.ρ_naturality_eq (toPermAux f)
  | l_hom_inv => exact (PermHom.eqToHom_trans _ _).trans (PermHom.eqToHom_refl _)
  | l_inv_hom => exact (PermHom.eqToHom_trans _ _).trans (PermHom.eqToHom_refl _)
  | l_naturality f => exact PermHom.l_naturality_eq (toPermAux f)
  | pentagon => exact PermHom.pentagon_perm_eq _ _ _ _
  | triangle => exact PermHom.triangle_perm_eq _ _
  | β_naturality f g => exact PermHom.swap_naturality_eq (toPermAux f) (toPermAux g)
  | hexagon_forward => exact PermHom.hexagon_forward_eq (toList _) (toList _) (toList _)
  | hexagon_reverse => exact PermHom.hexagon_reverse_eq (toList _) (toList _) (toList _)
  | symmetry => exact PermHom.swap_comp_swap_eq (toList _) (toList _)

/-- Extract the underlying label-preserving permutation `PermHom (toList X) (toList Y)` from a
morphism `f : X ⟶ Y` in `FreeSymmetricMonoidalCategory C`. -/
def toPerm {X Y : FS C} : (X ⟶ Y) → PermHom (toList X) (toList Y) :=
  Quotient.lift toPermAux (fun _ _ h ↦ toPermAux_respects h)

@[simp]
theorem toPerm_mk {X Y : FS C} (f : X ⟶ₛ Y) : toPerm (homMk f) = toPermAux f := by
  unfold toPerm; rfl

@[simp]
theorem toPerm_id (X : FS C) : toPerm (𝟙 X) = PermHom.id (toList X) := by
  rw [← mk_id]; exact toPerm_mk (Hom.id X)

@[simp]
theorem toPerm_comp {X Y Z : FS C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toPerm (f ≫ g) = (toPerm f).comp (toPerm g) := by
  induction f using Quotient.inductionOn with | _ f
  induction g using Quotient.inductionOn with | _ g
  rw [← mk_comp]; exact toPerm_mk (f.comp g)

@[simp]
theorem toPerm_α_hom (X Y Z : FS C) :
    toPerm (α_ X Y Z).hom = PermHom.eqToHom (List.append_assoc _ _ _) := by
  rw [← mk_α_hom]; exact toPerm_mk (Hom.α_hom X Y Z)

theorem toPerm_α_inv (X Y Z : FS C) :
    toPerm (α_ X Y Z).inv = PermHom.eqToHom (List.append_assoc _ _ _).symm := by
  rw [← mk_α_inv]; exact toPerm_mk (Hom.α_inv X Y Z)

@[simp]
theorem toPerm_l_hom (X : FS C) :
    toPerm (λ_ X).hom = PermHom.eqToHom (List.nil_append _) := by
  rw [← mk_l_hom]; exact toPerm_mk (Hom.l_hom X)

theorem toPerm_l_inv (X : FS C) :
    toPerm (λ_ X).inv = PermHom.eqToHom (List.nil_append _).symm := by
  rw [← mk_l_inv]; exact toPerm_mk (Hom.l_inv X)

@[simp]
theorem toPerm_ρ_hom (X : FS C) :
    toPerm (ρ_ X).hom = PermHom.eqToHom (List.append_nil _) := by
  rw [← mk_ρ_hom]; exact toPerm_mk (Hom.ρ_hom X)

theorem toPerm_ρ_inv (X : FS C) :
    toPerm (ρ_ X).inv = PermHom.eqToHom (List.append_nil _).symm := by
  rw [← mk_ρ_inv]; exact toPerm_mk (Hom.ρ_inv X)

@[simp]
theorem toPerm_β_hom (X Y : FS C) :
    toPerm (β_ X Y).hom = PermHom.swap (toList X) (toList Y) := by
  rw [← mk_β_hom]; exact toPerm_mk (Hom.β_hom X Y)

theorem toPerm_β_inv (X Y : FS C) :
    toPerm (β_ X Y).inv = PermHom.swap (toList Y) (toList X) := by
  have h : (β_ X Y).inv = (β_ Y X).hom := by rw [← mk_β_hom]; rfl
  rw [h]; exact toPerm_β_hom Y X

@[simp]
theorem toPerm_whiskerLeft (X : FS C) {Y Z : FS C} (f : Y ⟶ Z) :
    toPerm (X ◁ f) = PermHom.whiskerLeft (toList X) (toPerm f) := by
  induction f using Quotient.inductionOn with | _ f
  rw [← mk_whiskerLeft]; exact toPerm_mk (f.whiskerLeft X)

@[simp]
theorem toPerm_whiskerRight {X Y : FS C} (f : X ⟶ Y) (Z : FS C) :
    toPerm (f ▷ Z) = PermHom.whiskerRight (toPerm f) (toList Z) := by
  induction f using Quotient.inductionOn with | _ f
  rw [← mk_whiskerRight]; exact toPerm_mk (f.whiskerRight Z)

@[simp]
theorem toPerm_tensorHom {W X Y Z : FS C} (f : W ⟶ Y) (g : X ⟶ Z) :
    toPerm (f ⊗ₘ g) = PermHom.tensor (toPerm f) (toPerm g) := by
  induction f using Quotient.inductionOn with | _ f
  induction g using Quotient.inductionOn with | _ g
  rw [← mk_tensor]; exact toPerm_mk (f.tensor g)

@[simp]
theorem toPerm_eqToHom {X Y : FS C} (h : X = Y) :
    toPerm (eqToHom h) = PermHom.eqToHom (congrArg toList h) := by
  subst h; rw [eqToHom_refl, toPerm_id]; exact (PermHom.eqToHom_refl _).symm

@[simp]
theorem toPerm_iso_inv {X Y : FS C} (e : X ≅ Y) : toPerm e.inv = (toPerm e.hom).symm := by
  apply PermHom.ext_val; intro j
  have hj := congrArg (fun p : PermHom (toList Y) (toList Y) ↦ (p.equiv j : ℕ))
    ((toPerm_comp e.inv e.hom).symm.trans (by rw [e.inv_hom_id, toPerm_id]))
  simp only [PermHom.comp_equiv_apply, PermHom.id_equiv_apply] at hj
  have hinj : (toPerm e.hom).equiv ((toPerm e.inv).equiv j) =
      (toPerm e.hom).equiv ((toPerm e.hom).symm.equiv j) := by
    rw [PermHom.symm_equiv_apply, Equiv.apply_symm_apply]
    exact Fin.ext hj
  exact congrArg Fin.val ((toPerm e.hom).equiv.injective hinj)

end FreeSymmetricMonoidalCategory

end CategoryTheory
