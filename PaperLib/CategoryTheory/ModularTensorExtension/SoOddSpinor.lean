/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddQuantum

/-!
# The $U_q(\mathfrak{so}_{2r+1})$ Spinor Module

This file constructs the $2^r$-dimensional spinor module $S$ of $U_q(\mathfrak{so}_{2r+1})$
indexed by `Fin r → Bool`, together with its weight function, explicit generator matrices
$E_i$ and $F_i$, and the defining commutation and quantum Serre relations.

## Main definitions

* `CategoryTheory.spinorWt`: doubled weight of a spinor basis vector `Fin r → Bool`.
* `CategoryTheory.spinorE`, `CategoryTheory.spinorF`: matrices of the Chevalley generators
  $E_i$ and $F_i$ on the spinor basis.
* `CategoryTheory.SoOddQMod.spinor`: the $2^r$-dimensional spinor `SoOddQMod` of
  $U_q(\mathfrak{so}_{2r+1})$ over $(R, s)$.
-/

@[expose] public section

namespace CategoryTheory

open scoped Kronecker

/-! ### 6. The $U_q(\mathfrak{so}_{2r+1})$ Spinor Module $S$ -/

section Spinor

/-- Doubled weight of spinor basis vector `b : Fin r → Bool`: $+1$ if `b a = true`, else $-1$. -/
def spinorWt (r : ℕ) (b : Fin r → Bool) : Fin r → ℤ :=
  fun a ↦ if b a then 1 else -1

/-- Flip coordinates `i` and `i + 1` of a spinor basis vector. -/
def spinorSwap (r : ℕ) (i : Fin r) (_ : i.1 + 1 < r) (b : Fin r → Bool) : Fin r → Bool :=
  fun a ↦ if a.1 = i.1 ∨ a.1 = i.1 + 1 then !b a else b a

/-- Flip coordinate `i` of a spinor basis vector. -/
def spinorFlip (r : ℕ) (i : Fin r) (b : Fin r → Bool) : Fin r → Bool :=
  fun a ↦ if a = i then !b a else b a

/-- Matrix of $E_i$ on the spinor module $S$. -/
def spinorE (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) :
    Matrix (Fin r → Bool) (Fin r → Bool) R :=
  if h : i.1 + 1 < r then
    Matrix.of fun y x ↦
      if x i = false ∧ x ⟨i.1 + 1, h⟩ = true ∧ y = spinorSwap r i h x then 1 else 0
  else
    Matrix.of fun y x ↦
      if x i = false ∧ y = spinorFlip r i x then 1 else 0

/-- Matrix of $F_i$ on the spinor module $S$. -/
def spinorF (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) :
    Matrix (Fin r → Bool) (Fin r → Bool) R :=
  if h : i.1 + 1 < r then
    Matrix.of fun y x ↦
      if x i = true ∧ x ⟨i.1 + 1, h⟩ = false ∧ y = spinorSwap r i h x then 1 else 0
  else
    Matrix.of fun y x ↦
      if x i = true ∧ y = spinorFlip r i x then 1 else 0

lemma spinorSwap_invol (r : ℕ) (i : Fin r) (h : i.1 + 1 < r) (b : Fin r → Bool) :
    spinorSwap r i h (spinorSwap r i h b) = b := by
  ext a; simp only [spinorSwap]; split_ifs <;> simp

lemma spinorFlip_invol (r : ℕ) (i : Fin r) (b : Fin r → Bool) :
    spinorFlip r i (spinorFlip r i b) = b := by
  ext a; simp only [spinorFlip]; split_ifs <;> simp

lemma spinorE_mul_spinorE_self (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) :
    spinorE r R i * spinorE r R i = 0 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.zero_apply, spinorE]
  split_ifs with h
  · apply Finset.sum_eq_zero; intro z _
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; rw [h2.2.2] at h1; simp [spinorSwap, h2.1] at h1
    · simp
    · simp
    · simp
  · apply Finset.sum_eq_zero; intro z _
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; rw [h2.2] at h1; simp [spinorFlip, h2.1] at h1
    · simp
    · simp
    · simp

lemma spinorF_mul_spinorF_self (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) :
    spinorF r R i * spinorF r R i = 0 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.zero_apply, spinorF]
  split_ifs with h
  · apply Finset.sum_eq_zero; intro z _
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; rw [h2.2.2] at h1; simp [spinorSwap, h2.1] at h1
    · simp
    · simp
    · simp
  · apply Finset.sum_eq_zero; intro z _
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; rw [h2.2] at h1; simp [spinorFlip, h2.1] at h1
    · simp
    · simp
    · simp

private lemma spinorE_apply_ne_zero {r : ℕ} {R : Type*} [CommRing R] {i : Fin r}
    {y x : Fin r → Bool} (h : spinorE r R i y x ≠ 0) :
    (∃ hi : i.1 + 1 < r, x i = false ∧ x ⟨i.1 + 1, hi⟩ = true ∧ y = spinorSwap r i hi x) ∨
      (¬ i.1 + 1 < r ∧ x i = false ∧ y = spinorFlip r i x) := by
  unfold spinorE at h
  split_ifs at h with hi
  · simp only [Matrix.of_apply] at h
    split_ifs at h with hc
    · exact Or.inl ⟨hi, hc⟩
    · exact (h rfl).elim
  · simp only [Matrix.of_apply] at h
    split_ifs at h with hc
    · exact Or.inr ⟨hi, hc⟩
    · exact (h rfl).elim

private lemma spinorF_apply_ne_zero {r : ℕ} {R : Type*} [CommRing R] {i : Fin r}
    {y x : Fin r → Bool} (h : spinorF r R i y x ≠ 0) :
    (∃ hi : i.1 + 1 < r, x i = true ∧ x ⟨i.1 + 1, hi⟩ = false ∧ y = spinorSwap r i hi x) ∨
      (¬ i.1 + 1 < r ∧ x i = true ∧ y = spinorFlip r i x) := by
  unfold spinorF at h
  split_ifs at h with hi
  · simp only [Matrix.of_apply] at h
    split_ifs at h with hc
    · exact Or.inl ⟨hi, hc⟩
    · exact (h rfl).elim
  · simp only [Matrix.of_apply] at h
    split_ifs at h with hc
    · exact Or.inr ⟨hi, hc⟩
    · exact (h rfl).elim

private lemma spinorE_adj_triple (r : ℕ) (R : Type*) [CommRing R] (i j : Fin r)
    (hi : i.1 + 1 < r) (hij : Int.natAbs ((i.1 : ℤ) - j.1) = 1) :
    spinorE r R i * spinorE r R j * spinorE r R i = 0 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero; intro w _
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  have h1 : spinorE r R i y z ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have h2 : spinorE r R j z w ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have h3 : spinorE r R i w x ≠ 0 := right_ne_zero_of_mul hnz
  rcases spinorE_apply_ne_zero h1 with ⟨_, hz_i, hz_i1, _⟩ | ⟨hn, _⟩
  · rcases spinorE_apply_ne_zero h3 with ⟨_, hx_i, hx_i1, rfl⟩ | ⟨hn, _⟩
    · have hw_i : spinorSwap r i hi x i = true := by simp [spinorSwap, hx_i]
      have hw_i1 : spinorSwap r i hi x ⟨i.1 + 1, hi⟩ = false := by simp [spinorSwap, hx_i1]
      rcases (by omega : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) with hji | hij'
      · rcases spinorE_apply_ne_zero h2 with ⟨hj, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · have : spinorSwap r j hj (spinorSwap r i hi x) i = true := by
            have hne1 : i.1 ≠ j.1 := by omega
            have hne2 : i.1 ≠ j.1 + 1 := by omega
            rw [spinorSwap]; simp only [hne1, hne2, or_self, ↓reduceIte, hw_i]
          exact Bool.noConfusion (hz_i.symm.trans this)
        · have : spinorFlip r j (spinorSwap r i hi x) i = true := by
            have hne : i ≠ j := fun h ↦ by omega
            rw [spinorFlip]; simp only [hne, ↓reduceIte, hw_i]
          exact Bool.noConfusion (hz_i.symm.trans this)
      · rcases spinorE_apply_ne_zero h2 with ⟨hj, _, _, rfl⟩ | ⟨hnj, _⟩
        · have : spinorSwap r j hj (spinorSwap r i hi x) ⟨i.1 + 1, hi⟩ = false := by
            have hne1 : i.1 + 1 ≠ j.1 := by omega
            have hne2 : i.1 + 1 ≠ j.1 + 1 := by omega
            rw [spinorSwap]; simp only [hne1, hne2, or_self, ↓reduceIte, hw_i1]
          exact Bool.noConfusion (hz_i1.symm.trans this)
        · omega
    · exact (hn hi).elim
  · exact (hn hi).elim

private lemma spinorF_adj_triple (r : ℕ) (R : Type*) [CommRing R] (i j : Fin r)
    (hi : i.1 + 1 < r) (hij : Int.natAbs ((i.1 : ℤ) - j.1) = 1) :
    spinorF r R i * spinorF r R j * spinorF r R i = 0 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero; intro w _
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  have h1 : spinorF r R i y z ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have h2 : spinorF r R j z w ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have h3 : spinorF r R i w x ≠ 0 := right_ne_zero_of_mul hnz
  rcases spinorF_apply_ne_zero h1 with ⟨_, hz_i, hz_i1, _⟩ | ⟨hn, _⟩
  · rcases spinorF_apply_ne_zero h3 with ⟨_, hx_i, hx_i1, rfl⟩ | ⟨hn, _⟩
    · have hw_i : spinorSwap r i hi x i = false := by simp [spinorSwap, hx_i]
      have hw_i1 : spinorSwap r i hi x ⟨i.1 + 1, hi⟩ = true := by simp [spinorSwap, hx_i1]
      rcases (by omega : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) with hji | hij'
      · rcases spinorF_apply_ne_zero h2 with ⟨hj, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · have : spinorSwap r j hj (spinorSwap r i hi x) i = false := by
            have hne1 : i.1 ≠ j.1 := by omega
            have hne2 : i.1 ≠ j.1 + 1 := by omega
            rw [spinorSwap]; simp only [hne1, hne2, or_self, ↓reduceIte, hw_i]
          exact Bool.noConfusion (hz_i.symm.trans this)
        · have : spinorFlip r j (spinorSwap r i hi x) i = false := by
            have hne : i ≠ j := fun h ↦ by omega
            rw [spinorFlip]; simp only [hne, ↓reduceIte, hw_i]
          exact Bool.noConfusion (hz_i.symm.trans this)
      · rcases spinorF_apply_ne_zero h2 with ⟨hj, _, _, rfl⟩ | ⟨hnj, _⟩
        · have : spinorSwap r j hj (spinorSwap r i hi x) ⟨i.1 + 1, hi⟩ = true := by
            have hne1 : i.1 + 1 ≠ j.1 := by omega
            have hne2 : i.1 + 1 ≠ j.1 + 1 := by omega
            rw [spinorSwap]; simp only [hne1, hne2, or_self, ↓reduceIte, hw_i1]
          exact Bool.noConfusion (hz_i1.symm.trans this)
        · omega
    · exact (hn hi).elim
  · exact (hn hi).elim

lemma spinorE_comm_far (r : ℕ) (R : Type*) [CommRing R] (i j : Fin r)
    (hij : 2 ≤ Int.natAbs ((i.1 : ℤ) - j.1)) :
    spinorE r R i * spinorE r R j = spinorE r R j * spinorE r R i := by
  ext y x
  simp only [Matrix.mul_apply, spinorE]
  split_ifs with hi hj hj
  · have hswap : spinorSwap r i hi (spinorSwap r j hj x) =
        spinorSwap r j hj (spinorSwap r i hi x) := by
      ext a; simp only [spinorSwap]
      by_cases ha : a.1 = i.1 ∨ a.1 = i.1 + 1 <;> by_cases hb : a.1 = j.1 ∨ a.1 = j.1 + 1
      · omega
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    have hsi : spinorSwap r j hj x i = x i := by simp [spinorSwap]; omega
    have hsi1 : spinorSwap r j hj x ⟨i.1 + 1, hi⟩ = x ⟨i.1 + 1, hi⟩ := by simp [spinorSwap]; omega
    have hsj : spinorSwap r i hi x j = x j := by simp [spinorSwap]; omega
    have hsj1 : spinorSwap r i hi x ⟨j.1 + 1, hj⟩ = x ⟨j.1 + 1, hj⟩ := by simp [spinorSwap]; omega
    rw [Finset.sum_eq_single (spinorSwap r j hj x), Finset.sum_eq_single (spinorSwap r i hi x)]
    · simp only [Matrix.of_apply, hsi, hsi1, hsj, hsj1, hswap, and_true]
      by_cases c1 : x i = false ∧ x ⟨i.1 + 1, hi⟩ = true <;>
        by_cases c2 : x j = false ∧ x ⟨j.1 + 1, hj⟩ = true <;>
        by_cases cy : y = spinorSwap r j hj (spinorSwap r i hi x) <;>
        simp [c1, c2, cy]
    · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
      · exfalso; exact hz h2.2.2
      all_goals simp
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
      · exfalso; exact hz h2.2.2
      all_goals simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hswap : spinorSwap r i hi (spinorFlip r j x) =
        spinorFlip r j (spinorSwap r i hi x) := by
      ext a; simp only [spinorSwap, spinorFlip]
      by_cases ha : a.1 = i.1 ∨ a.1 = i.1 + 1 <;> by_cases hb : a = j
      · subst hb; omega
      · simp [ha, hb]
      · subst hb; simp [ha]
      · simp [ha, hb]
    have hsi : spinorFlip r j x i = x i := by
      have : i ≠ j := fun h ↦ by omega
      simp [spinorFlip, this]
    have hsi1 : spinorFlip r j x ⟨i.1 + 1, hi⟩ = x ⟨i.1 + 1, hi⟩ := by
      have : (⟨i.1 + 1, hi⟩ : Fin r) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [spinorFlip, this]
    have hsj : spinorSwap r i hi x j = x j := by simp [spinorSwap]; omega
    rw [Finset.sum_eq_single (spinorFlip r j x), Finset.sum_eq_single (spinorSwap r i hi x)]
    · simp only [Matrix.of_apply, hsi, hsi1, hsj, hswap, and_true]
      by_cases c1 : x i = false ∧ x ⟨i.1 + 1, hi⟩ = true <;>
        by_cases c2 : x j = false <;>
        by_cases cy : y = spinorFlip r j (spinorSwap r i hi x) <;>
        simp [c1, c2, cy]
    · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
      · exfalso; exact hz h2.2.2
      all_goals simp
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
      · exfalso; exact hz h2.2
      all_goals simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hswap : spinorFlip r i (spinorSwap r j hj x) =
        spinorSwap r j hj (spinorFlip r i x) := by
      ext a; simp only [spinorSwap, spinorFlip]
      by_cases ha : a = i <;> by_cases hb : a.1 = j.1 ∨ a.1 = j.1 + 1
      · subst ha; omega
      · subst ha; simp [hb]
      · simp [ha, hb]
      · simp [ha, hb]
    have hsi : spinorSwap r j hj x i = x i := by simp [spinorSwap]; omega
    have hsj : spinorFlip r i x j = x j := by
      have : j ≠ i := fun h ↦ by omega
      simp [spinorFlip, this]
    have hsj1 : spinorFlip r i x ⟨j.1 + 1, hj⟩ = x ⟨j.1 + 1, hj⟩ := by
      have : (⟨j.1 + 1, hj⟩ : Fin r) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [spinorFlip, this]
    rw [Finset.sum_eq_single (spinorSwap r j hj x), Finset.sum_eq_single (spinorFlip r i x)]
    · simp only [Matrix.of_apply, hsi, hsj, hsj1, hswap, and_true]
      by_cases c1 : x i = false <;>
        by_cases c2 : x j = false ∧ x ⟨j.1 + 1, hj⟩ = true <;>
        by_cases cy : y = spinorSwap r j hj (spinorFlip r i x) <;>
        simp [c1, c2, cy]
    · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
      · exfalso; exact hz h2.2
      all_goals simp
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
      · exfalso; exact hz h2.2.2
      all_goals simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exfalso; omega

lemma spinorF_eq_transpose_spinorE (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) :
    spinorF r R i = Matrix.transpose (spinorE r R i) := by
  ext y x
  simp only [Matrix.transpose_apply, spinorF, spinorE]
  split_ifs with hi
  · simp only [Matrix.of_apply]
    by_cases h1 : x i = true ∧ x ⟨i.1 + 1, hi⟩ = false ∧ y = spinorSwap r i hi x
    · rcases h1 with ⟨hx1, hx2, rfl⟩
      have h2a : spinorSwap r i hi x i = false := by simp [spinorSwap, hx1]
      have h2b : spinorSwap r i hi x ⟨i.1 + 1, hi⟩ = true := by simp [spinorSwap, hx2]
      simp only [hx1, hx2, h2a, h2b, spinorSwap_invol, and_self, ↓reduceIte]
    · have h2 : ¬ (y i = false ∧ y ⟨i.1 + 1, hi⟩ = true ∧ x = spinorSwap r i hi y) := by
        rintro ⟨hy1, hy2, rfl⟩
        exact h1 ⟨by simp [spinorSwap, hy1], by simp [spinorSwap, hy2],
          (spinorSwap_invol r i hi y).symm⟩
      simp [h1, h2]
  · simp only [Matrix.of_apply]
    by_cases h1 : x i = true ∧ y = spinorFlip r i x
    · rcases h1 with ⟨hx1, rfl⟩
      have h2a : spinorFlip r i x i = false := by simp [spinorFlip, hx1]
      simp only [hx1, h2a, spinorFlip_invol, and_self, ↓reduceIte]
    · have h2 : ¬ (y i = false ∧ x = spinorFlip r i y) := by
        rintro ⟨hy1, rfl⟩
        exact h1 ⟨by simp [spinorFlip, hy1], (spinorFlip_invol r i y).symm⟩
      simp [h1, h2]

lemma spinorE_comm_spinorF (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i j : Fin r) :
    spinorE r R i * spinorF r R j - spinorF r R j * spinorE r R i =
      if i = j then
        Matrix.diagonal fun x ↦ qInt (soOddQi r s i) (soOddCoroot r i (spinorWt r x))
      else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    ext y x
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, spinorE, spinorF]
    by_cases hi : i.1 + 1 < r
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single (spinorSwap r i hi x), Finset.sum_eq_single (spinorSwap r i hi x)]
      · simp only [Matrix.of_apply, spinorSwap, spinorSwap_invol, soOddCoroot_apply, spinorWt, hi,
          ↓reduceDIte]
        by_cases hxy : y = x
        · subst hxy
          cases y i <;> cases y ⟨i.1 + 1, hi⟩
          · simp
          · simp
          · simp
          · simp
        · simp [hxy]
      · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
        · exfalso; exact hz h2.2.2
        all_goals simp
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
        · exfalso; exact hz h2.2.2
        all_goals simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single (spinorFlip r i x), Finset.sum_eq_single (spinorFlip r i x)]
      · simp only [Matrix.of_apply, spinorFlip, spinorFlip_invol, soOddCoroot_apply, spinorWt, hi,
          ↓reduceDIte]
        by_cases hxy : y = x
        · subst hxy
          cases y i
          · simp
          · simp
        · simp [hxy]
      · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
        · exfalso; exact hz h2.2
        all_goals simp
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
        · exfalso; exact hz h2.2
        all_goals simp
      · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hij, ↓reduceIte]
    ext y x
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
    apply sub_eq_zero.mpr
    by_cases hadj : Int.natAbs ((i.1 : ℤ) - j.1) = 1
    · have hEF : ∑ z, spinorE r R i y z * spinorF r R j z x = 0 := by
        apply Finset.sum_eq_zero; intro z _
        by_contra hnz
        have h1 := spinorE_apply_ne_zero (left_ne_zero_of_mul hnz)
        have h2 := spinorF_apply_ne_zero (right_ne_zero_of_mul hnz)
        rcases (by omega : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) with hji | hij'
        · rcases h1 with ⟨hi, hz_i, hz_i1, _⟩ | ⟨hni, _⟩
          · rcases h2 with ⟨hj, hx_j, hx_j1, rfl⟩ | ⟨_, hx_j, rfl⟩
            · have : spinorSwap r j hj x ⟨i.1 + 1, hi⟩ = false := by
                have heq : (⟨i.1 + 1, hi⟩ : Fin r) = j := Fin.ext hji.symm
                rw [heq]; simp [spinorSwap, hx_j]
              exact Bool.noConfusion (hz_i1.symm.trans this)
            · have : spinorFlip r j x ⟨i.1 + 1, hi⟩ = false := by
                have heq : (⟨i.1 + 1, hi⟩ : Fin r) = j := Fin.ext hji.symm
                rw [heq]; simp [spinorFlip, hx_j]
              exact Bool.noConfusion (hz_i1.symm.trans this)
          · omega
        · rcases h2 with ⟨hj, hx_j, hx_j1, rfl⟩ | ⟨hnj, _⟩
          · have hz_i : spinorSwap r j hj x i = true := by
              have heq : (⟨j.1 + 1, hj⟩ : Fin r) = i := Fin.ext hij'.symm
              rw [← heq]; simp [spinorSwap, hx_j1]
            rcases h1 with ⟨_, hzi, _⟩ | ⟨_, hzi, _⟩
            · exact Bool.noConfusion (hzi.symm.trans hz_i)
            · exact Bool.noConfusion (hzi.symm.trans hz_i)
          · omega
      have hFE : ∑ z, spinorF r R j y z * spinorE r R i z x = 0 := by
        apply Finset.sum_eq_zero; intro z _
        by_contra hnz
        have h1 := spinorF_apply_ne_zero (left_ne_zero_of_mul hnz)
        have h2 := spinorE_apply_ne_zero (right_ne_zero_of_mul hnz)
        rcases (by omega : j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) with hji | hij'
        · rcases h2 with ⟨hi, hx_i, hx_i1, rfl⟩ | ⟨hni, _⟩
          · have hz_j : spinorSwap r i hi x j = false := by
              have heq : (⟨i.1 + 1, hi⟩ : Fin r) = j := Fin.ext hji.symm
              rw [← heq]; simp [spinorSwap, hx_i1]
            rcases h1 with ⟨_, hzj, _⟩ | ⟨_, hzj, _⟩
            · exact Bool.noConfusion (hzj.symm.trans hz_j)
            · exact Bool.noConfusion (hzj.symm.trans hz_j)
          · omega
        · rcases h1 with ⟨hj, hz_j, hz_j1, _⟩ | ⟨hnj, _⟩
          · rcases h2 with ⟨hi, hx_i, _, rfl⟩ | ⟨_, hx_i, rfl⟩
            · have : spinorSwap r i hi x ⟨j.1 + 1, hj⟩ = true := by
                have heq : (⟨j.1 + 1, hj⟩ : Fin r) = i := Fin.ext hij'.symm
                rw [heq]; simp [spinorSwap, hx_i]
              exact Bool.noConfusion (hz_j1.symm.trans this)
            · have : spinorFlip r i x ⟨j.1 + 1, hj⟩ = true := by
                have heq : (⟨j.1 + 1, hj⟩ : Fin r) = i := Fin.ext hij'.symm
                rw [heq]; simp [spinorFlip, hx_i]
              exact Bool.noConfusion (hz_j1.symm.trans this)
          · omega
      rw [hEF, hFE]
    · have hfar : 2 ≤ Int.natAbs ((i.1 : ℤ) - j.1) := by
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        omega
      simp only [spinorE, spinorF]
      split_ifs with hi hj hj
      · have hswap : spinorSwap r i hi (spinorSwap r j hj x) =
            spinorSwap r j hj (spinorSwap r i hi x) := by
          ext a; simp only [spinorSwap]
          by_cases ha : a.1 = i.1 ∨ a.1 = i.1 + 1 <;> by_cases hb : a.1 = j.1 ∨ a.1 = j.1 + 1
          · omega
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
        have hsi : spinorSwap r j hj x i = x i := by simp [spinorSwap]; omega
        have hsi1 : spinorSwap r j hj x ⟨i.1 + 1, hi⟩ = x ⟨i.1 + 1, hi⟩ := by
          simp [spinorSwap]; omega
        have hsj : spinorSwap r i hi x j = x j := by simp [spinorSwap]; omega
        have hsj1 : spinorSwap r i hi x ⟨j.1 + 1, hj⟩ = x ⟨j.1 + 1, hj⟩ := by
          simp [spinorSwap]; omega
        rw [Finset.sum_eq_single (spinorSwap r j hj x), Finset.sum_eq_single (spinorSwap r i hi x)]
        · simp only [Matrix.of_apply, hsi, hsi1, hsj, hsj1, hswap, and_true]
          by_cases c1 : x i = false ∧ x ⟨i.1 + 1, hi⟩ = true <;>
            by_cases c2 : x j = true ∧ x ⟨j.1 + 1, hj⟩ = false <;>
            by_cases cy : y = spinorSwap r j hj (spinorSwap r i hi x) <;>
            simp [c1, c2, cy]
        · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
          · exfalso; exact hz h2.2.2
          all_goals simp
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
          · exfalso; exact hz h2.2.2
          all_goals simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hswap : spinorSwap r i hi (spinorFlip r j x) =
            spinorFlip r j (spinorSwap r i hi x) := by
          ext a; simp only [spinorSwap, spinorFlip]
          by_cases ha : a.1 = i.1 ∨ a.1 = i.1 + 1 <;> by_cases hb : a = j
          · subst hb; omega
          · simp [ha, hb]
          · subst hb; simp [ha]
          · simp [ha, hb]
        have hsi : spinorFlip r j x i = x i := by
          have : i ≠ j := hij; simp [spinorFlip, this]
        have hsi1 : spinorFlip r j x ⟨i.1 + 1, hi⟩ = x ⟨i.1 + 1, hi⟩ := by
          have : (⟨i.1 + 1, hi⟩ : Fin r) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [spinorFlip, this]
        have hsj : spinorSwap r i hi x j = x j := by simp [spinorSwap]; omega
        rw [Finset.sum_eq_single (spinorFlip r j x), Finset.sum_eq_single (spinorSwap r i hi x)]
        · simp only [Matrix.of_apply, hsi, hsi1, hsj, hswap, and_true]
          by_cases c1 : x i = false ∧ x ⟨i.1 + 1, hi⟩ = true <;>
            by_cases c2 : x j = true <;>
            by_cases cy : y = spinorFlip r j (spinorSwap r i hi x) <;>
            simp [c1, c2, cy]
        · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
          · exfalso; exact hz h2.2.2
          all_goals simp
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
          · exfalso; exact hz h2.2
          all_goals simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hswap : spinorFlip r i (spinorSwap r j hj x) =
            spinorSwap r j hj (spinorFlip r i x) := by
          ext a; simp only [spinorSwap, spinorFlip]
          by_cases ha : a = i <;> by_cases hb : a.1 = j.1 ∨ a.1 = j.1 + 1
          · subst ha; omega
          · subst ha; simp [hb]
          · simp [ha, hb]
          · simp [ha, hb]
        have hsi : spinorSwap r j hj x i = x i := by simp [spinorSwap]; omega
        have hsj : spinorFlip r i x j = x j := by
          have : j ≠ i := Ne.symm hij; simp [spinorFlip, this]
        have hsj1 : spinorFlip r i x ⟨j.1 + 1, hj⟩ = x ⟨j.1 + 1, hj⟩ := by
          have : (⟨j.1 + 1, hj⟩ : Fin r) ≠ i := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [spinorFlip, this]
        rw [Finset.sum_eq_single (spinorSwap r j hj x), Finset.sum_eq_single (spinorFlip r i x)]
        · simp only [Matrix.of_apply, hsi, hsj, hsj1, hswap, and_true]
          by_cases c1 : x i = false <;>
            by_cases c2 : x j = true ∧ x ⟨j.1 + 1, hj⟩ = false <;>
            by_cases cy : y = spinorSwap r j hj (spinorFlip r i x) <;>
            simp [c1, c2, cy]
        · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
          · exfalso; exact hz h2.2
          all_goals simp
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro z _ hz; simp only [Matrix.of_apply]; split_ifs with h1 h2
          · exfalso; exact hz h2.2.2
          all_goals simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exfalso; omega

/-- The $2^r$-dimensional spinor module $S$ of $U_q(\mathfrak{so}_{2r+1})$ over $(R, s)$. -/
def SoOddQMod.spinor (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) :
    SoOddQMod r R s (Fin r → Bool) where
  wt := spinorWt r
  wt_even x i h := by
    unfold spinorWt
    cases x i <;> cases x ⟨i.1 + 1, h⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  eOp := spinorE r R
  fOp := spinorF r R
  eOp_wt i y x h := by
    ext a
    rcases spinorE_apply_ne_zero h with ⟨hi, hx1, hx2, rfl⟩ | ⟨hni, hx1, rfl⟩
    · simp only [Pi.add_apply, spinorWt, spinorSwap, soOddSimpleRoot_apply, hi]
      by_cases ha1 : a.1 = i.1
      · have hae : a = i := Fin.ext ha1
        subst hae; simp [hx1]
      · by_cases ha2 : a.1 = i.1 + 1
        · have hae : a = ⟨i.1 + 1, hi⟩ := Fin.ext ha2
          subst hae; simp [hx2]
        · simp [ha1, ha2]
    · simp only [Pi.add_apply, spinorWt, spinorFlip, soOddSimpleRoot_apply, hni]
      by_cases ha1 : a.1 = i.1
      · have hae : a = i := Fin.ext ha1
        subst hae; simp [hx1]
      · have hne : a ≠ i := fun h0 ↦ ha1 (congrArg Fin.val h0)
        simp [ha1, hne]
  fOp_wt i y x h := by
    ext a
    rcases spinorF_apply_ne_zero h with ⟨hi, hx1, hx2, rfl⟩ | ⟨hni, hx1, rfl⟩
    · simp only [Pi.add_apply, spinorWt, spinorSwap, soOddSimpleRoot_apply, hi]
      by_cases ha1 : a.1 = i.1
      · have hae : a = i := Fin.ext ha1
        subst hae; simp [hx1]
      · by_cases ha2 : a.1 = i.1 + 1
        · have hae : a = ⟨i.1 + 1, hi⟩ := Fin.ext ha2
          subst hae; simp [hx2]
        · simp [ha1, ha2]
    · simp only [Pi.add_apply, spinorWt, spinorFlip, soOddSimpleRoot_apply, hni]
      by_cases ha1 : a.1 = i.1
      · have hae : a = i := Fin.ext ha1
        subst hae; simp [hx1]
      · have hne : a ≠ i := fun h0 ↦ ha1 (congrArg Fin.val h0)
        simp [ha1, hne]
  comm_eq := spinorE_comm_spinorF r R s
  e_serre0 := spinorE_comm_far r R
  f_serre0 i j hij := by
    rw [spinorF_eq_transpose_spinorE, spinorF_eq_transpose_spinorE, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul, spinorE_comm_far r R j i (by omega)]
  e_serre1 i j hi hij := by
    rw [spinorE_mul_spinorE_self, zero_mul, spinorE_adj_triple r R i j hi hij, smul_zero,
      sub_zero, zero_add, Matrix.mul_assoc, spinorE_mul_spinorE_self, mul_zero]
  f_serre1 i j hi hij := by
    rw [spinorF_mul_spinorF_self, zero_mul, spinorF_adj_triple r R i j hi hij, smul_zero,
      sub_zero, zero_add, Matrix.mul_assoc, spinorF_mul_spinorF_self, mul_zero]
  e_serre2 i j _ _ := by
    have h2 := spinorE_mul_spinorE_self r R i
    simp only [h2, zero_mul, smul_zero, sub_zero, add_zero, Matrix.mul_assoc, mul_zero]
  f_serre2 i j _ _ := by
    have h2 := spinorF_mul_spinorF_self r R i
    simp only [h2, zero_mul, smul_zero, sub_zero, add_zero, Matrix.mul_assoc, mul_zero]

@[simp]
lemma SoOddQMod.spinor_wt (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (x : Fin r → Bool) :
    (SoOddQMod.spinor r R s).wt x = spinorWt r x := rfl

@[simp]
lemma SoOddQMod.spinor_eOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.spinor r R s).eOp i = spinorE r R i := rfl

@[simp]
lemma SoOddQMod.spinor_fOp (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (i : Fin r) :
    (SoOddQMod.spinor r R s).fOp i = spinorF r R i := rfl

lemma spinorWt_apply (r : ℕ) (b : Fin r → Bool) (a : Fin r) :
    spinorWt r b a = if b a then 1 else -1 := rfl

lemma spinorSwap_apply (r : ℕ) (i : Fin r) (hi : i.1 + 1 < r) (b : Fin r → Bool) (a : Fin r) :
    spinorSwap r i hi b a = if a.1 = i.1 ∨ a.1 = i.1 + 1 then !b a else b a := rfl

lemma spinorFlip_apply (r : ℕ) (i : Fin r) (b : Fin r → Bool) (a : Fin r) :
    spinorFlip r i b a = if a = i then !b a else b a := rfl

lemma spinorE_apply_lt (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) (hi : i.1 + 1 < r)
    (y x : Fin r → Bool) :
    spinorE r R i y x =
      if x i = false ∧ x ⟨i.1 + 1, hi⟩ = true ∧ y = spinorSwap r i hi x then 1 else 0 := by
  simp [spinorE, hi]

lemma spinorE_apply_last (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) (hi : ¬i.1 + 1 < r)
    (y x : Fin r → Bool) :
    spinorE r R i y x = if x i = false ∧ y = spinorFlip r i x then 1 else 0 := by
  simp [spinorE, hi]

lemma spinorF_apply_lt (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) (hi : i.1 + 1 < r)
    (y x : Fin r → Bool) :
    spinorF r R i y x =
      if x i = true ∧ x ⟨i.1 + 1, hi⟩ = false ∧ y = spinorSwap r i hi x then 1 else 0 := by
  simp [spinorF, hi]

lemma spinorF_apply_last (r : ℕ) (R : Type*) [CommRing R] (i : Fin r) (hi : ¬i.1 + 1 < r)
    (y x : Fin r → Bool) :
    spinorF r R i y x = if x i = true ∧ y = spinorFlip r i x then 1 else 0 := by
  simp [spinorF, hi]

lemma spinorE_map (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (i : Fin r) :
    (spinorE r R i).map φ = spinorE r R' i := by
  ext y x; by_cases hi : i.1 + 1 < r
  · simp [spinorE_apply_lt, hi]
  · simp [spinorE_apply_last, hi]

lemma spinorF_map (r : ℕ) {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (i : Fin r) :
    (spinorF r R i).map φ = spinorF r R' i := by
  ext y x; by_cases hi : i.1 + 1 < r
  · simp [spinorF_apply_lt, hi]
  · simp [spinorF_apply_last, hi]

end Spinor

end CategoryTheory

