module

public import PaperLib.RingTheory.MatrixRing.FormalMatrix.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Quotient

/-!
# Block Canonical Form and Multiplier Structure for `(01)`- and `(s1)`-Formal Matrix Rings

This module develops the block-partition, canonical-form, realization, and cyclic-order
classification theory for `(01)`- and `(s1)`-formal matrix rings over a unital associative ring `R`,
building on `PaperLib.RingTheory.MatrixRing.FormalMatrix.Defs`:

1. **`(01)`-multiplier trichotomy, principal equivalence relation, and canonical form**:
   For any `(01)`-multiplier family `s`, any three pairwise distinct indices satisfy the
   `(1,1,1)` / `(1,0,0)` / `(0,0,0)` trichotomy
   (`PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne.principal_trichotomy`), so `s.principalMatrix`
   satisfies `PaperLib.Matrix.IsPrincipalMultiplier`. Every abstract principal multiplier matrix
   induces an equivalence relation `T i j = 1`
   (`PaperLib.Matrix.IsPrincipalMultiplier.rel_equivalence`) and can be permuted into
   block-diagonal canonical form (`PaperLib.Matrix.IsBlockCanonicalForm`,
   `PaperLib.Matrix.IsPrincipalMultiplier.exists_perm_isBlockCanonicalForm`), unique up to block
   permutation (`PaperLib.Matrix.SameCanonicalForm`,
   `PaperLib.Matrix.IsBlockCanonicalForm.unique_blocks`).
2. **`K₀` realization**:
   Every abstract principal multiplier matrix `T` is realized by an explicit `K₀`-form
   `(01)`-multiplier family `PaperLib.Matrix.IsPrincipalMultiplier.kZeroMultipliers`, and two
   `K₀`-form `(01)`-multiplier families with equal principal matrices coincide
   (`PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne.eq_of_isFormKZero_of_principalMatrix_eq`).
3. **`(s1)`-multiplier structure and cyclic-order classification**:
   For any `(s1)`-multiplier family `s` with parameter `c`, the relation `s i j i = 1` is an
   equivalence relation (`PaperLib.Ring.FormalMatrixMultipliers.IsSOne.rel_equivalence`) compatible
   with all three indices (`coeff_congr`), yielding `IsSOne.exists_perm_isBlockCanonicalForm`.
   We construct the universal ordered-block multiplier family
   `PaperLib.Ring.FormalMatrixMultipliers.ofBlockOrder`, show that every `(s1)`-family arises from
   a linear order on its block quotient (`IsSOne.exists_linearOrder_eq_ofBlockOrder`), and prove
   that preserving the immediate cyclic successor characterizes cyclic-triple preservation on finite
   blocks (`PaperLib.Ring.FormalMatrixMultipliers.isCyclicTriple_preserved_of_cycSucc`).

## Main declarations

* `PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne.principal_trichotomy`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne.isPrincipalMultiplier`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne.eq_of_isFormKZero_of_principalMatrix_eq`.
* `PaperLib.Matrix.IsPrincipalMultiplier.rel_equivalence`,
  `PaperLib.Matrix.IsPrincipalMultiplier.kZeroMultipliers`,
  `PaperLib.Matrix.IsBlockCanonicalForm`, `PaperLib.Matrix.SameCanonicalForm`,
  `PaperLib.Matrix.IsPrincipalMultiplier.exists_perm_isBlockCanonicalForm`,
  `PaperLib.Matrix.IsBlockCanonicalForm.unique_blocks`,
  `PaperLib.Matrix.sameCanonicalForm_iff_exists_perm`.
* `PaperLib.Ring.FormalMatrixMultipliers.IsSOne.rel_equivalence`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsSOne.coeff_congr`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsSOne.cyclic_shift`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsSOne.mul_swap_eq`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsSOne.blockCoeff`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsSOne.exists_perm_isBlockCanonicalForm`.
* `PaperLib.Ring.FormalMatrixMultipliers.IsCyclicTriple`,
  `PaperLib.Ring.FormalMatrixMultipliers.ofBlockOrder`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsSOne.exists_linearOrder_eq_ofBlockOrder`,
  `PaperLib.Ring.FormalMatrixMultipliers.isCyclicTriple_preserved_of_cycSucc`.
-/

public section

namespace PaperLib

namespace Ring

namespace FormalMatrixMultipliers

section ZeroOneStructure

variable {ι : Type*} {R : Type*} [Ring R]

private lemma zeroOne_trans_principal {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    {i j k : ι} (hij : s i j i = 1) (hjk : s j k j = 1) : s i k i = 1 := by
  have hmul1 : s i j k * s i k j = 1 := by
    have ha := s.assoc i j k j
    rwa [s.self_right i j, one_mul, hjk] at ha
  have hmul2 : s i k j * 1 = s i k i * s k j i := by
    have ha := s.assoc i k j i
    rwa [hij] at ha
  have hmul3 : s i k i * (s i j k * s k j i) = 1 := by
    calc s i k i * (s i j k * s k j i)
        = s i j k * (s i k i * s k j i) := by
          rw [← mul_assoc, s.mul_comm_left i k i (s i j k), mul_assoc]
      _ = s i j k * (s i k j * 1) := by rw [hmul2]
      _ = s i j k * s i k j := by rw [mul_one]
      _ = 1 := hmul1
  rcases hs i k i with h0 | h1
  · rw [h0, zero_mul] at hmul3
    rcases hs i k i with h0' | h1'
    · exact h0'.trans hmul3
    · exact h1'
  · exact h1

/-- Equivalence relation `s i j i = 1` on indices induced by a `(01)`-multiplier family. -/
theorem IsZeroOne.rel_equivalence {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) :
    Equivalence (fun i j ↦ s i j i = 1) where
  refl i := s.self_left i i
  symm {i j} h := by
    have hs' : s.principalMatrix j i = s.principalMatrix i j := s.principalMatrix_symm j i
    exact hs'.trans h
  trans := zeroOne_trans_principal hs

/-- In a `(01)`-multiplier family, if `s i j i = 1` then `s i j k = 1` for all `k`. -/
theorem IsZeroOne.eq_one_of_principal_eq_one_left {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) {i j : ι} (h : s i j i = 1) (k : ι) : s i j k = 1 := by
  have ha : s i j k * s j i k = 1 := by
    have h' := s.assoc i j i k
    simpa [h] using h'.symm
  rcases hs i j k with h0 | h1
  · rw [h0, zero_mul] at ha
    exact h0.trans ha
  · exact h1

/-- In a `(01)`-multiplier family, if `s j k j = 1` then `s i j k = 1` for all `i`. -/
theorem IsZeroOne.eq_one_of_principal_eq_one_right {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) {j k : ι} (h : s j k j = 1) (i : ι) : s i j k = 1 := by
  have ha : s i j k * s i k j = 1 := by
    have h' := s.assoc i j k j
    simpa [h] using h'
  rcases hs i j k with h0 | h1
  · rw [h0, zero_mul] at ha
    exact h0.trans ha
  · exact h1

/-- In a `(01)`-multiplier family, if `s i k i = 1`, then `s i j k = s i j i`. -/
theorem IsZeroOne.eq_principal_of_principal_eq_one_outer {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) {i j k : ι} (h : s i k i = 1) : s i j k = s i j i := by
  have hk : s k i k = 1 := hs.rel_equivalence.symm h
  have hj : s j k i = 1 := hs.eq_one_of_principal_eq_one_right hk j
  have ha := s.assoc i j k i
  rw [h, mul_one, hj, mul_one] at ha
  exact ha

/-- **Lemma 2.1**: For any `(01)`-multiplier family and pairwise distinct indices `i, j, k`, the
triple `(s i j i, s j k j, s k i k)` is `(1, 1, 1)`, has two `0`s and one `1`, or is `(0, 0, 0)`. -/
theorem IsZeroOne.principal_trichotomy {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    {i j k : ι} (_hij : i ≠ j) (_hjk : j ≠ k) (_hki : k ≠ i) :
    (s i j i = 1 ∧ s j k j = 1 ∧ s k i k = 1) ∨
      ((s i j i = 1 ∧ s j k j = 0 ∧ s k i k = 0) ∨
        (s i j i = 0 ∧ s j k j = 1 ∧ s k i k = 0) ∨
        (s i j i = 0 ∧ s j k j = 0 ∧ s k i k = 1)) ∨
      (s i j i = 0 ∧ s j k j = 0 ∧ s k i k = 0) := by
  have heq := hs.rel_equivalence
  rcases hs i j i with h12 | h12 <;> rcases hs j k j with h23 | h23 <;>
      rcases hs k i k with h31 | h31
  · exact Or.inr (Or.inr ⟨h12, h23, h31⟩)
  · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨h12, h23, h31⟩)))
  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h12, h23, h31⟩)))
  · have h13 : s i k i = 1 := heq.symm h31
    have hkj : s k j k = 1 := heq.symm h23
    exact Or.inl ⟨heq.trans h13 hkj, h23, h31⟩
  · exact Or.inr (Or.inl (Or.inl ⟨h12, h23, h31⟩))
  · have h13 : s i k i = 1 := heq.symm h31
    have hji : s j i j = 1 := heq.symm h12
    exact Or.inl ⟨h12, heq.trans hji h13, h31⟩
  · exact Or.inl ⟨h12, h23, heq.symm (heq.trans h12 h23)⟩
  · exact Or.inl ⟨h12, h23, h31⟩

/-- The principal multiplier matrix of any `(01)`-multiplier family is an abstract principal
multiplier matrix (`PaperLib.Matrix.IsPrincipalMultiplier`). -/
theorem IsZeroOne.isPrincipalMultiplier {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) :
    PaperLib.Matrix.IsPrincipalMultiplier s.principalMatrix :=
  ⟨fun i j ↦ hs i j i, fun i j ↦ s.principalMatrix_symm i j, fun i ↦ s.principalMatrix_diag i,
    fun _ _ _ hij hjk hki ↦ hs.principal_trichotomy hij hjk hki⟩

/-- Two `K₀`-form `(01)`-multiplier families with equal principal multiplier matrices are equal. -/
theorem IsZeroOne.eq_of_isFormKZero_of_principalMatrix_eq {s t : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) (hs0 : s.IsFormKZero) (ht : t.IsZeroOne) (ht0 : t.IsFormKZero)
    (hp : s.principalMatrix = t.principalMatrix) : s = t := by
  ext i j k
  have hp_eq : ∀ u v, s u v u = t u v u := fun u v ↦ congrFun (congrFun hp u) v
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rcases eq_or_ne j k with rfl | hjk
    · simp
    · rcases eq_or_ne k i with rfl | hki
      · exact hp_eq k j
      · rcases hs i j i with hs12 | hs12
        · have ht12 : t i j i = 0 := (hp_eq i j).symm.trans hs12
          rcases hs j k j with hs23 | hs23
          · have ht23 : t j k j = 0 := (hp_eq j k).symm.trans hs23
            exact (hs0 i j k hij hjk hki hs12 hs23).trans
              (ht0 i j k hij hjk hki ht12 ht23).symm
          · have ht23 : t j k j = 1 := (hp_eq j k).symm.trans hs23
            exact (hs.eq_one_of_principal_eq_one_right hs23 i).trans
              (ht.eq_one_of_principal_eq_one_right ht23 i).symm
        · have ht12 : t i j i = 1 := (hp_eq i j).symm.trans hs12
          exact (hs.eq_one_of_principal_eq_one_left hs12 k).trans
            (ht.eq_one_of_principal_eq_one_left ht12 k).symm

end ZeroOneStructure

end FormalMatrixMultipliers

end Ring

namespace Matrix

open PaperLib.Ring

section PrincipalAndCanonical

variable {ι : Type*} {R : Type*} [Ring R]

/-- The equivalence relation `T i j = 1` on indices induced by a principal multiplier matrix. -/
theorem IsPrincipalMultiplier.rel_equivalence {T : Matrix ι ι R} (hT : IsPrincipalMultiplier T) :
    Equivalence (fun i j ↦ T i j = 1) where
  refl i := hT.2.2.1 i
  symm {i j} h := (hT.2.1 j i).trans h
  trans {i j k} hij hjk := by
    rcases eq_or_ne i j with rfl | h1
    · exact hjk
    · rcases eq_or_ne j k with rfl | h2
      · exact hij
      · rcases eq_or_ne k i with rfl | h3
        · exact hT.2.2.1 k
        · rcases hT.2.2.2 i j k h1 h2 h3 with h | (h | h | h) | h
          · exact (hT.2.1 i k).trans h.2.2
          · rw [h.2.1] at hjk
            rcases hT.1 i k with h0 | h1'
            · exact h0.trans hjk
            · exact h1'
          · rw [h.1] at hij
            rcases hT.1 i k with h0 | h1'
            · exact h0.trans hij
            · exact h1'
          · rw [h.1] at hij
            rcases hT.1 i k with h0 | h1'
            · exact h0.trans hij
            · exact h1'
          · rw [h.1] at hij
            rcases hT.1 i k with h0 | h1'
            · exact h0.trans hij
            · exact h1'

/-- The `Setoid` on `ι` determined by `T i j = 1` for a principal multiplier matrix `T`. -/
@[expose] def IsPrincipalMultiplier.setoid {T : Matrix ι ι R} (hT : IsPrincipalMultiplier T) :
    Setoid ι :=
  ⟨fun i j ↦ T i j = 1, hT.rel_equivalence⟩

/-- Entrywise characterization of `IsPrincipalMultiplier.setoid`. -/
theorem IsPrincipalMultiplier.setoid_iff {T : Matrix ι ι R} (hT : IsPrincipalMultiplier T)
    (i j : ι) : hT.setoid i j ↔ T i j = 1 :=
  Iff.rfl

/-- Explicit `K₀`-form `(01)`-multiplier family realizing an abstract principal multiplier matrix
`T` (**Theorem 3.1**): `s i j k = 1` iff `T i j = 1 ∨ T j k = 1`, else `0`. -/
noncomputable def IsPrincipalMultiplier.kZeroMultipliers {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) : FormalMatrixMultipliers ι R := by
  classical
  refine
    { coeff := fun i j k ↦ if T i j = 1 ∨ T j k = 1 then 1 else 0
      mem_center' := fun i j k ↦ by
        split_ifs
        · exact Subring.one_mem _
        · exact Subring.zero_mem _
      self_left' := fun i k ↦ by simp [hT.2.2.1 i]
      self_right' := fun i k ↦ by simp [hT.2.2.1 k]
      assoc' := fun i j k l ↦ ?_ }
  have heq := hT.rel_equivalence
  have hp : (T i j = 1 ∨ T j k = 1) ∧ (T i k = 1 ∨ T k l = 1) ↔
      (T i j = 1 ∨ T j l = 1) ∧ (T j k = 1 ∨ T k l = 1) := by
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact ⟨Or.inl h1, Or.inl (heq.trans (heq.symm h1) h2)⟩
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨Or.inl (heq.trans h2 (heq.symm h1)), Or.inl h1⟩
      · exact ⟨Or.inr (heq.trans h1 h2), Or.inr h2⟩
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact ⟨Or.inl h1, Or.inl (heq.trans h1 h2)⟩
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨Or.inr h2, Or.inr (heq.trans (heq.symm h2) h1)⟩
      · exact ⟨Or.inr (heq.trans h1 (heq.symm h2)), Or.inr h2⟩
  by_cases ha : T i j = 1 ∨ T j k = 1 <;> by_cases hb : T i k = 1 ∨ T k l = 1 <;>
    by_cases hc : T i j = 1 ∨ T j l = 1 <;> by_cases hd : T j k = 1 ∨ T k l = 1
  · simp [ha, hb, hc, hd]
  · exact absurd (hp.mp ⟨ha, hb⟩) (by tauto)
  · exact absurd (hp.mp ⟨ha, hb⟩) (by tauto)
  · exact absurd (hp.mp ⟨ha, hb⟩) (by tauto)
  · exact absurd (hp.mpr ⟨hc, hd⟩) (by tauto)
  · simp [ha, hb, hc, hd]
  · simp [ha, hb, hc, hd]
  · simp [ha, hb, hc, hd]
  · exact absurd (hp.mpr ⟨hc, hd⟩) (by tauto)
  · simp [ha, hb, hc, hd]
  · simp [ha, hb, hc, hd]
  · simp [ha, hb, hc, hd]
  · exact absurd (hp.mpr ⟨hc, hd⟩) (by tauto)
  · simp [ha, hb, hc, hd]
  · simp [ha, hb, hc, hd]
  · simp [ha, hb, hc, hd]

/-- When `T i j = 1` or `T j k = 1`, `hT.kZeroMultipliers i j k = 1`. -/
theorem IsPrincipalMultiplier.kZeroMultipliers_eq_one_of {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) {i j k : ι} (h : T i j = 1 ∨ T j k = 1) :
    hT.kZeroMultipliers i j k = 1 := by
  classical
  change (if T i j = 1 ∨ T j k = 1 then (1 : R) else 0) = 1
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- When `T i j ≠ 1` and `T j k ≠ 1`, `hT.kZeroMultipliers i j k = 0`. -/
theorem IsPrincipalMultiplier.kZeroMultipliers_eq_zero_of {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) {i j k : ι} (h : T i j ≠ 1 ∧ T j k ≠ 1) :
    hT.kZeroMultipliers i j k = 0 := by
  classical
  change (if T i j = 1 ∨ T j k = 1 then (1 : R) else 0) = 0
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_or.mpr h)

/-- Entrywise `ite` evaluation of `IsPrincipalMultiplier.kZeroMultipliers`. -/
theorem IsPrincipalMultiplier.kZeroMultipliers_apply {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) (i j k : ι) [Decidable (T i j = 1 ∨ T j k = 1)] :
    hT.kZeroMultipliers i j k = if T i j = 1 ∨ T j k = 1 then 1 else 0 := by
  split_ifs with h
  · exact hT.kZeroMultipliers_eq_one_of h
  · exact hT.kZeroMultipliers_eq_zero_of (not_or.mp h)

/-- `IsPrincipalMultiplier.kZeroMultipliers` is a `(01)`-multiplier family. -/
theorem IsPrincipalMultiplier.kZeroMultipliers_isZeroOne {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) : hT.kZeroMultipliers.IsZeroOne := by
  intro i j k
  classical
  rw [hT.kZeroMultipliers_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `IsPrincipalMultiplier.kZeroMultipliers` is of the form `K₀`. -/
theorem IsPrincipalMultiplier.kZeroMultipliers_isFormKZero {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) : hT.kZeroMultipliers.IsFormKZero := by
  intro i j k _ _ _ hij hjk
  by_cases hij1 : T i j = 1
  · have hi : hT.kZeroMultipliers i j i = 1 := hT.kZeroMultipliers_eq_one_of (Or.inl hij1)
    exact (hT.kZeroMultipliers_eq_one_of (Or.inl hij1)).trans (hi.symm.trans hij)
  · by_cases hjk1 : T j k = 1
    · have hj : hT.kZeroMultipliers j k j = 1 := hT.kZeroMultipliers_eq_one_of (Or.inl hjk1)
      exact (hT.kZeroMultipliers_eq_one_of (Or.inr hjk1)).trans (hj.symm.trans hjk)
    · exact hT.kZeroMultipliers_eq_zero_of ⟨hij1, hjk1⟩

/-- The principal multiplier matrix of `hT.kZeroMultipliers` equals `T`. -/
@[simp]
theorem IsPrincipalMultiplier.principalMatrix_kZeroMultipliers {T : Matrix ι ι R}
    (hT : IsPrincipalMultiplier T) : hT.kZeroMultipliers.principalMatrix = T := by
  ext i j
  change hT.kZeroMultipliers i j i = T i j
  rcases hT.1 i j with h0 | h1
  · by_cases hij1 : T i j = 1
    · exact (hT.kZeroMultipliers_eq_one_of (Or.inl hij1)).trans hij1.symm
    · have hji1 : T j i ≠ 1 := fun hji ↦ hij1 ((hT.2.1 i j).trans hji)
      exact (hT.kZeroMultipliers_eq_zero_of ⟨hij1, hji1⟩).trans h0.symm
  · exact (hT.kZeroMultipliers_eq_one_of (Or.inl h1)).trans h1.symm

end PrincipalAndCanonical

section BlockCanonicalForm

/-- A square matrix `M : Matrix (Fin n) (Fin n) R` is in `(c, 1)`-*block canonical form*
if there exist `k : ℕ` and a monotone surjection `b : Fin n → Fin k` such that
`M i j = if b i = b j then 1 else c` for all `i, j : Fin n`. -/
@[expose] def IsBlockCanonicalForm {n : ℕ} {R : Type*} [One R] (c : R)
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (k : ℕ) (b : Fin n → Fin k),
    Monotone b ∧ Function.Surjective b ∧ ∀ i j, M i j = if b i = b j then 1 else c

/-- Definitional unfolding of `PaperLib.Matrix.IsBlockCanonicalForm`. -/
theorem isBlockCanonicalForm_def {n : ℕ} {R : Type*} [One R] (c : R)
    (M : Matrix (Fin n) (Fin n) R) :
    IsBlockCanonicalForm c M =
      ∃ (k : ℕ) (b : Fin n → Fin k),
        Monotone b ∧ Function.Surjective b ∧ ∀ i j, M i j = if b i = b j then 1 else c :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsBlockCanonicalForm`. -/
@[grind =]
theorem isBlockCanonicalForm_iff {n : ℕ} {R : Type*} [One R] {c : R}
    {M : Matrix (Fin n) (Fin n) R} :
    IsBlockCanonicalForm c M ↔
      ∃ (k : ℕ) (b : Fin n → Fin k),
        Monotone b ∧ Function.Surjective b ∧ ∀ i j, M i j = if b i = b j then 1 else c :=
  Iff.rfl

/-- Two `n × n` matrices `S, T` have the *same `(c, 1)`-canonical form* (`SameCanonicalForm c S T`)
if there exist permutations reducing `S` and `T` to block canonical forms with matched block
index bijections preserving block sizes. -/
@[expose] def SameCanonicalForm {n : ℕ} {R : Type*} [One R] (c : R)
    (S T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (σ₁ σ₂ : Equiv.Perm (Fin n)) (k₁ k₂ : ℕ) (b₁ : Fin n → Fin k₁) (b₂ : Fin n → Fin k₂)
    (π : Fin k₁ ≃ Fin k₂),
    Monotone b₁ ∧ Function.Surjective b₁ ∧
      (∀ i j, S (σ₁ i) (σ₁ j) = if b₁ i = b₁ j then 1 else c) ∧
    Monotone b₂ ∧ Function.Surjective b₂ ∧
      (∀ i j, T (σ₂ i) (σ₂ j) = if b₂ i = b₂ j then 1 else c) ∧
    ∀ u, Fintype.card {i : Fin n // b₁ i = u} = Fintype.card {j : Fin n // b₂ j = π u}

/-- Definitional unfolding of `PaperLib.Matrix.SameCanonicalForm`. -/
theorem sameCanonicalForm_def {n : ℕ} {R : Type*} [One R] (c : R)
    (S T : Matrix (Fin n) (Fin n) R) :
    SameCanonicalForm c S T =
      ∃ (σ₁ σ₂ : Equiv.Perm (Fin n)) (k₁ k₂ : ℕ) (b₁ : Fin n → Fin k₁) (b₂ : Fin n → Fin k₂)
        (π : Fin k₁ ≃ Fin k₂),
        Monotone b₁ ∧ Function.Surjective b₁ ∧
          (∀ i j, S (σ₁ i) (σ₁ j) = if b₁ i = b₁ j then 1 else c) ∧
        Monotone b₂ ∧ Function.Surjective b₂ ∧
          (∀ i j, T (σ₂ i) (σ₂ j) = if b₂ i = b₂ j then 1 else c) ∧
        ∀ u, Fintype.card {i : Fin n // b₁ i = u} = Fintype.card {j : Fin n // b₂ j = π u} :=
  rfl

/-- `PaperLib.Matrix.SameCanonicalForm` is symmetric. -/
theorem SameCanonicalForm.symm {n : ℕ} {R : Type*} [One R] {c : R}
    {S T : Matrix (Fin n) (Fin n) R} (h : SameCanonicalForm c S T) :
    SameCanonicalForm c T S := by
  rcases h with ⟨σ₁, σ₂, k₁, k₂, b₁, b₂, π, hm₁, hs₁, hS, hm₂, hs₂, hT, hcard⟩
  refine ⟨σ₂, σ₁, k₂, k₁, b₂, b₁, π.symm, hm₂, hs₂, hT, hm₁, hs₁, hS, fun v ↦ ?_⟩
  simpa using (hcard (π.symm v)).symm

/-- General reduction of any `(c, 1)`-matrix whose `1`-entries form an equivalence relation to
block canonical form by sorting equivalence classes. -/
theorem exists_perm_isBlockCanonicalForm_of_equivalence {n : ℕ} {R : Type*} [One R]
    {c : R} {M : Matrix (Fin n) (Fin n) R}
    (hvals : ∀ i j, M i j = 1 ∨ M i j = c) (heq : Equivalence (fun i j ↦ M i j = 1)) :
    ∃ σ : Equiv.Perm (Fin n), IsBlockCanonicalForm c (M.submatrix σ σ) := by
  classical
  let S : Setoid (Fin n) := ⟨fun i j ↦ M i j = 1, heq⟩
  let Q := Quotient S
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let f : Fin n → Fin (Fintype.card Q) := fun i ↦ eQ (Quotient.mk S i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort f
  refine ⟨σ, Fintype.card Q, f ∘ σ, Tuple.monotone_sort f,
    (eQ.surjective.comp Quotient.mk_surjective).comp σ.surjective, fun i j ↦ ?_⟩
  change M (σ i) (σ j) = if f (σ i) = f (σ j) then 1 else c
  split_ifs with h
  · exact Quotient.eq.mp (eQ.injective h)
  · refine (hvals (σ i) (σ j)).resolve_left fun h1 ↦ h ?_
    exact congrArg eQ (Quotient.sound h1)

/-- **Lemma 2.2**: Every abstract principal multiplier matrix `T` over `[Ring R]` can be
permuted into `(0, 1)`-block canonical form. -/
theorem IsPrincipalMultiplier.exists_perm_isBlockCanonicalForm {n : ℕ} {R : Type*} [Ring R]
    {T : Matrix (Fin n) (Fin n) R} (hT : IsPrincipalMultiplier T) :
    ∃ σ : Equiv.Perm (Fin n), IsBlockCanonicalForm 0 (T.submatrix σ σ) :=
  exists_perm_isBlockCanonicalForm_of_equivalence (fun i j ↦ (hT.1 i j).symm) hT.rel_equivalence

/-- Every `(0, 1)`-canonical matrix is an abstract principal multiplier matrix. -/
theorem IsBlockCanonicalForm.isPrincipalMultiplier {n : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsBlockCanonicalForm 0 M) :
    IsPrincipalMultiplier M := by
  rcases hM with ⟨k, b, _, _, hE⟩
  have hpos : ∀ {x y : Fin k}, x = y → (if x = y then (1 : R) else 0) = 1 :=
    fun h ↦ ite_eq_left_iff.mpr fun hc ↦ absurd h hc
  have hneg : ∀ {x y : Fin k}, x ≠ y → (if x = y then (1 : R) else 0) = 0 :=
    fun h ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc h
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j k _ _ _ ↦ ?_⟩
  · rw [hE i j]; split_ifs <;> simp
  · rw [hE i j, hE j i]; simp [eq_comm]
  · simp [hE i i]
  · rw [hE i j, hE j k, hE k i]
    by_cases h1 : b i = b j <;> by_cases h2 : b j = b k <;> by_cases h3 : b k = b i
    · exact Or.inl ⟨hpos h1, hpos h2, hpos h3⟩
    · exact False.elim (h3 (h1.trans h2).symm)
    · exact False.elim (h2 (h3.trans h1).symm)
    · exact Or.inr (Or.inl (Or.inl ⟨hpos h1, hneg h2, hneg h3⟩))
    · exact False.elim (h1 (h2.trans h3).symm)
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hneg h1, hpos h2, hneg h3⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hneg h1, hneg h2, hpos h3⟩)))
    · exact Or.inr (Or.inr ⟨hneg h1, hneg h2, hneg h3⟩)

private theorem perm_of_block_card_eq {n k₁ k₂ : ℕ}
    {b₁ : Fin n → Fin k₁} {b₂ : Fin n → Fin k₂}
    (π : Fin k₁ ≃ Fin k₂)
    (hcard : ∀ u, Fintype.card {i : Fin n // b₁ i = u} = Fintype.card {j : Fin n // b₂ j = π u}) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, b₂ (τ i) = π (b₁ i) := by
  classical
  let e₁ : (u : Fin k₁) × {i : Fin n // b₁ i = u} ≃ Fin n := Equiv.sigmaFiberEquiv b₁
  let e₂ : (v : Fin k₂) × {j : Fin n // b₂ j = v} ≃ Fin n := Equiv.sigmaFiberEquiv b₂
  let eFib : ∀ u, {i : Fin n // b₁ i = u} ≃ {j : Fin n // b₂ j = π u} :=
    fun u ↦ Fintype.equivOfCardEq (hcard u)
  let eSig := @Equiv.sigmaCongr _ _
    (fun u ↦ {i : Fin n // b₁ i = u}) (fun v ↦ {j : Fin n // b₂ j = v}) π eFib
  let τ : Equiv.Perm (Fin n) := (e₁.symm.trans eSig).trans e₂
  refine ⟨τ, fun i ↦ ?_⟩
  change b₂ (e₂ (eSig ⟨b₁ i, ⟨i, rfl⟩⟩)) = π (b₁ i)
  dsimp only [eSig, Equiv.sigmaCongr, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaCongrLeft_apply]
  exact (eFib (b₁ i) ⟨i, rfl⟩).2

/-- **Remark 2.3 (Sufficiency)**: If `S` and `T` have the same `(c, 1)`-canonical form, then `T`
is simultaneously conjugate to `S` by a permutation of `Fin n`. -/
theorem SameCanonicalForm.exists_perm_submatrix {n : ℕ} {R : Type*} [One R] {c : R}
    {S T : Matrix (Fin n) (Fin n) R} (h : SameCanonicalForm c S T) :
    ∃ τ : Equiv.Perm (Fin n), T.submatrix τ τ = S := by
  rcases h with ⟨σ₁, σ₂, k₁, k₂, b₁, b₂, π, _, _, hS, _, _, hT, hcard⟩
  obtain ⟨τ', hτ'⟩ := perm_of_block_card_eq π hcard
  refine ⟨σ₂ * τ' * σ₁⁻¹, ?_⟩
  ext i j
  have hS' : S i j = if b₁ (σ₁⁻¹ i) = b₁ (σ₁⁻¹ j) then 1 else c := by
    simpa using hS (σ₁⁻¹ i) (σ₁⁻¹ j)
  have hT' := hT (τ' (σ₁⁻¹ i)) (τ' (σ₁⁻¹ j))
  rw [Matrix.submatrix_apply]
  change T (σ₂ (τ' (σ₁⁻¹ i))) (σ₂ (τ' (σ₁⁻¹ j))) = S i j
  rw [hT', hS', hτ', hτ']
  simp [π.injective.eq_iff]

/-- **Remark 2.3 (Necessity / Uniqueness of Canonical Form)**: Given two block canonical forms
`(k₁, b₁)` and `(k₂, b₂)` that are permutation-conjugate (with `c ≠ 1`), their numbers of blocks
coincide (`k₁ = k₂`) and there is a block bijection `π : Fin k₁ ≃ Fin k₂` matching block sizes
together with a block-permuting map conjugating `T` to `S`. -/
theorem IsBlockCanonicalForm.unique_blocks {n : ℕ} {R : Type*} [One R] {c : R} (hc : c ≠ 1)
    {k₁ k₂ : ℕ} {b₁ : Fin n → Fin k₁} {b₂ : Fin n → Fin k₂}
    (hb₁ : Function.Surjective b₁) (hb₂ : Function.Surjective b₂)
    {S T : Matrix (Fin n) (Fin n) R}
    (hS : ∀ i j, S i j = if b₁ i = b₁ j then 1 else c)
    (hT : ∀ i j, T i j = if b₂ i = b₂ j then 1 else c)
    {τ : Equiv.Perm (Fin n)} (hconj : T.submatrix τ τ = S) :
    ∃ π : Fin k₁ ≃ Fin k₂,
      (∀ i, b₂ (τ i) = π (b₁ i)) ∧
      (∀ u, Fintype.card {i : Fin n // b₁ i = u} = Fintype.card {j : Fin n // b₂ j = π u}) := by
  classical
  have hrel : ∀ i j, b₂ (τ i) = b₂ (τ j) ↔ b₁ i = b₁ j := fun i j ↦ by
    have hij := congrFun (congrFun hconj i) j
    rw [Matrix.submatrix_apply, hT, hS] at hij
    by_cases h2 : b₂ (τ i) = b₂ (τ j) <;> by_cases h1 : b₁ i = b₁ j
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    · simp only [h2, h1, ↓reduceIte] at hij; exact False.elim (hc hij.symm)
    · simp only [h2, h1, ↓reduceIte] at hij; exact False.elim (hc hij)
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h h1⟩
  let toFun : Fin k₁ → Fin k₂ := fun u ↦ b₂ (τ (Function.surjInv hb₁ u))
  let invFun : Fin k₂ → Fin k₁ := fun v ↦ b₁ (τ.symm (Function.surjInv hb₂ v))
  have hto : ∀ i, b₂ (τ i) = toFun (b₁ i) := fun i ↦
    (hrel i (Function.surjInv hb₁ (b₁ i))).mpr (Function.surjInv_eq hb₁ (b₁ i)).symm
  have hinv : ∀ j, b₁ (τ.symm j) = invFun (b₂ j) := fun j ↦ by
    have h := (hrel (τ.symm j) (τ.symm (Function.surjInv hb₂ (b₂ j)))).mp
    simp only [τ.apply_symm_apply] at h
    exact h (Function.surjInv_eq hb₂ (b₂ j)).symm
  let π : Fin k₁ ≃ Fin k₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ by
        obtain ⟨i, rfl⟩ := hb₁ u
        rw [← hto i, ← hinv (τ i), τ.symm_apply_apply]
      right_inv := fun v ↦ by
        obtain ⟨j, rfl⟩ := hb₂ v
        have h' : invFun (b₂ j) = b₁ (τ.symm j) := (hinv j).symm
        rw [h', ← hto (τ.symm j), τ.apply_symm_apply] }
  refine ⟨π, hto, fun u ↦ Fintype.card_congr ?_⟩
  exact
    { toFun := fun x ↦ ⟨τ x.1, by rw [hto x.1, x.2]; rfl⟩
      invFun := fun y ↦ ⟨τ.symm y.1, by
        apply π.injective
        exact (hto (τ.symm y.1)).symm.trans (by rw [τ.apply_symm_apply, y.2])⟩
      left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1) }

/-- When `c ≠ 1` and both `S` and `T` can be permuted to `(c, 1)`-canonical form, they have the
same canonical form iff `T.submatrix τ τ = S` for some `τ : Equiv.Perm (Fin n)`. -/
theorem sameCanonicalForm_iff_exists_perm {n : ℕ} {R : Type*} [One R] {c : R} (hc : c ≠ 1)
    {S T : Matrix (Fin n) (Fin n) R}
    (hS : ∃ σ₁ : Equiv.Perm (Fin n), IsBlockCanonicalForm c (S.submatrix σ₁ σ₁))
    (hT : ∃ σ₂ : Equiv.Perm (Fin n), IsBlockCanonicalForm c (T.submatrix σ₂ σ₂)) :
    SameCanonicalForm c S T ↔ ∃ τ : Equiv.Perm (Fin n), T.submatrix τ τ = S := by
  refine ⟨SameCanonicalForm.exists_perm_submatrix, fun ⟨τ, hτ⟩ ↦ ?_⟩
  rcases hS with ⟨σ₁, k₁, b₁, hm₁, hs₁, hSc⟩
  rcases hT with ⟨σ₂, k₂, b₂, hm₂, hs₂, hTc⟩
  have hconj : (T.submatrix σ₂ σ₂).submatrix (σ₂⁻¹ * τ * σ₁) (σ₂⁻¹ * τ * σ₁) =
      S.submatrix σ₁ σ₁ := by
    ext i j
    simp [Matrix.submatrix_apply, ← hτ]
  obtain ⟨π, _, hcard⟩ :=
    IsBlockCanonicalForm.unique_blocks hc hs₁ hs₂ hSc hTc hconj
  exact ⟨σ₁, σ₂, k₁, k₂, b₁, b₂, π, hm₁, hs₁, hSc, hm₂, hs₂, hTc, hcard⟩

end BlockCanonicalForm

end Matrix

namespace Ring

namespace FormalMatrixMultipliers

section SOneStructure

variable {ι : Type*} {R : Type*} [Ring R]

private lemma sOne_mul_eq_one_iff {c : R} (hc1 : c ≠ 1) (hc2 : c ^ 2 ≠ 1)
    {a b : R} (ha : a = 1 ∨ a = c) (hb : b = 1 ∨ b = c) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [one_mul] at h; exact absurd h hc1
  · rw [mul_one] at h; exact absurd h hc1
  · rw [← sq] at h; exact absurd h hc2

private lemma sOne_cancel_c {c : R} (hcc : c ^ 2 ≠ c)
    {a b : R} (ha : a = 1 ∨ a = c) (hb : b = 1 ∨ b = c) (h : a * c = b * c) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · rw [one_mul, ← sq] at h; exact absurd h.symm hcc
  · rw [one_mul, ← sq] at h; exact absurd h hcc
  · rfl

private lemma sOne_mul_eq_c_iff {c : R} (hc1 : c ≠ 1) (hcc : c ^ 2 ≠ c)
    {a b : R} (ha : a = 1 ∨ a = c) (hb : b = 1 ∨ b = c) :
    a * b = c ↔ (a = 1 ∧ b = c) ∨ (a = c ∧ b = 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [mul_one] at h; exact absurd h.symm hc1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rw [← sq] at h; exact absurd h hcc
  · rintro (⟨ha', hb'⟩ | ⟨ha', hb'⟩)
    · rw [ha', hb', one_mul]
    · rw [ha', hb', mul_one]

private lemma sOne_trans_principal {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {i j k : ι} (hij : s i j i = 1) (hjk : s j k j = 1) : s i k i = 1 := by
  have hmul1 : s i j k * s i k j = 1 := by
    have ha := s.assoc i j k j
    rwa [s.self_right i j, one_mul, hjk] at ha
  have h1 := (sOne_mul_eq_one_iff hs.ne_one hs.2.1 (hs.2.2.2 i j k) (hs.2.2.2 i k j)).mp hmul1
  have hmul2 : s i k i * s k j i = 1 := by
    have ha := s.assoc i k j i
    rw [h1.2, hij, mul_one] at ha
    exact ha.symm
  have h2 := (sOne_mul_eq_one_iff hs.ne_one hs.2.1 (hs.2.2.2 i k i) (hs.2.2.2 k j i)).mp hmul2
  exact h2.1

/-- For an `(s1)`-multiplier family `s`, `s i j i = 1` defines an equivalence relation on `ι`. -/
theorem IsSOne.rel_equivalence {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c) :
    Equivalence (fun i j ↦ s i j i = 1) where
  refl i := s.self_left i i
  symm {i j} h := (s.principalMatrix_symm j i).trans h
  trans := sOne_trans_principal hs

/-- The `Setoid` on `ι` determined by `s i j i = 1` for an `(s1)`-multiplier family `s`. -/
@[expose] def IsSOne.setoid {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c) :
    Setoid ι :=
  ⟨fun i j ↦ s i j i = 1, hs.rel_equivalence⟩

/-- Entrywise characterization of `IsSOne.setoid`. -/
theorem IsSOne.setoid_iff {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    (i j : ι) : hs.setoid i j ↔ s i j i = 1 :=
  Iff.rfl

private lemma sOne_eq_one_of_equiv {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {i j : ι} (h : s i j i = 1) (k : ι) : s i j k = 1 := by
  have ha : s i j k * s j i k = 1 := by
    have h' := s.assoc i j i k
    simpa [h] using h'.symm
  exact ((sOne_mul_eq_one_iff hs.ne_one hs.2.1 (hs.2.2.2 i j k) (hs.2.2.2 j i k)).mp ha).1

private lemma sOne_eq_one_of_equiv_right {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {j k : ι} (h : s j k j = 1) (i : ι) : s i j k = 1 := by
  have ha : s i j k * s i k j = 1 := by
    have h' := s.assoc i j k j
    simpa [h] using h'
  exact ((sOne_mul_eq_one_iff hs.ne_one hs.2.1 (hs.2.2.2 i j k) (hs.2.2.2 i k j)).mp ha).1

/-- In an `(s1)`-multiplier family, `s i j k` depends only on the equivalence classes of
`i`, `j`, and `k` under `hs.setoid`. -/
theorem IsSOne.coeff_congr {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {i i' j j' k k' : ι} (hi : s i i' i = 1) (hj : s j j' j = 1) (hk : s k k' k = 1) :
    s i j k = s i' j' k' := by
  have h1 : s i j k = s i' j k := by
    have ha := s.assoc i i' j k
    rw [sOne_eq_one_of_equiv hs hi j, sOne_eq_one_of_equiv hs hi k, one_mul, one_mul] at ha
    exact ha
  have h2 : s i' j k = s i' j' k := by
    have ha := s.assoc i' j j' k
    rw [sOne_eq_one_of_equiv_right hs hj i', sOne_eq_one_of_equiv hs hj k, one_mul, mul_one] at ha
    exact ha.symm
  have h3 : s i' j' k = s i' j' k' := by
    have ha := s.assoc i' j' k k'
    rw [sOne_eq_one_of_equiv_right hs hk i', sOne_eq_one_of_equiv_right hs hk j', mul_one, mul_one]
      at ha
    exact ha
  exact h1.trans (h2.trans h3)

/-- **`[KryT17, Lemma 18.2]`**: Every `(s1)`-multiplier family's principal multiplier matrix
can be permuted into `(c, 1)`-block canonical form. -/
theorem IsSOne.exists_perm_isBlockCanonicalForm {n : ℕ} {s : FormalMatrixMultipliers (Fin n) R}
    {c : R} (hs : s.IsSOne c) :
    ∃ σ : Equiv.Perm (Fin n),
      PaperLib.Matrix.IsBlockCanonicalForm c (s.principalMatrix.submatrix σ σ) :=
  PaperLib.Matrix.exists_perm_isBlockCanonicalForm_of_equivalence
    (fun i j ↦ hs.2.2.2 i j i) hs.rel_equivalence

/-- Cyclic shift invariance for `(s1)`-multipliers when `i` is in a different block from `j`
and `k`: `s i j k = s j k i`. -/
theorem IsSOne.cyclic_shift {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {i j k : ι} (hij : s i j i = c) (hik : s i k i = c) : s i j k = s j k i := by
  have ha := s.assoc i j k i
  rw [hik, hij] at ha
  have hc : c * s j k i = s j k i * c := (Subring.mem_center_iff.mp hs.1 (s j k i)).symm
  rw [hc] at ha
  exact sOne_cancel_c hs.2.2.1 (hs.2.2.2 i j k) (hs.2.2.2 j k i) ha

/-- Transposition product law for `(s1)`-multipliers when `j` and `k` lie in distinct blocks:
`s i j k * s i k j = c`. -/
theorem IsSOne.mul_swap_eq {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {i j k : ι} (hjk : s j k j ≠ 1) : s i j k * s i k j = c := by
  have hc : s j k j = c := (hs.2.2.2 j k j).resolve_left hjk
  have ha := s.assoc i j k j
  rwa [s.self_right i j, one_mul, hc] at ha

/-- Descent of an `(s1)`-multiplier family `s` to the quotient set of diagonal blocks
`Quotient hs.setoid`. -/
@[expose] def IsSOne.blockCoeff {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c) :
    Quotient hs.setoid → Quotient hs.setoid → Quotient hs.setoid → R :=
  fun u v w ↦
    Quotient.lift
      (fun i ↦ Quotient.lift₂ (s i)
        (fun _ _ _ _ hj hk ↦ hs.coeff_congr (hs.rel_equivalence.refl i) hj hk) v w)
      (fun i i' hi ↦ by
        induction v using Quotient.inductionOn with | h j =>
        induction w using Quotient.inductionOn with | h k =>
        exact hs.coeff_congr hi (hs.rel_equivalence.refl j) (hs.rel_equivalence.refl k))
      u

/-- Evaluation of `IsSOne.blockCoeff` on quotient representatives. -/
@[simp, grind =]
theorem IsSOne.blockCoeff_mk {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    (i j k : ι) :
    hs.blockCoeff (Quotient.mk hs.setoid i) (Quotient.mk hs.setoid j)
      (Quotient.mk hs.setoid k) = s i j k :=
  rfl

/-- Every value of `hs.blockCoeff` is `1` or `c`. -/
theorem IsSOne.blockCoeff_eq_one_or_c {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    (u v w : Quotient hs.setoid) : hs.blockCoeff u v w = 1 ∨ hs.blockCoeff u v w = c := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  induction w using Quotient.inductionOn with | h k =>
  exact hs.2.2.2 i j k

/-- Left unit law on block representatives: `hs.blockCoeff u u w = 1`. -/
@[simp]
theorem IsSOne.blockCoeff_self_left {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    (u w : Quotient hs.setoid) : hs.blockCoeff u u w = 1 := by
  induction u using Quotient.inductionOn with | h i =>
  induction w using Quotient.inductionOn with | h k =>
  exact s.self_left i k

/-- Right unit law on block representatives: `hs.blockCoeff u w w = 1`. -/
@[simp]
theorem IsSOne.blockCoeff_self_right {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    (u w : Quotient hs.setoid) : hs.blockCoeff u w w = 1 := by
  induction u using Quotient.inductionOn with | h i =>
  induction w using Quotient.inductionOn with | h k =>
  exact s.self_right i k

/-- Outer block principal value for distinct blocks `u ≠ v`: `hs.blockCoeff u v u = c`. -/
theorem IsSOne.blockCoeff_self_outer {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {u v : Quotient hs.setoid} (huv : u ≠ v) : hs.blockCoeff u v u = c := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  exact (hs.2.2.2 i j i).resolve_left fun h1 ↦ huv (Quotient.sound h1)

/-- Cocycle associativity for `hs.blockCoeff`. -/
theorem IsSOne.blockCoeff_assoc {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    (u v w z : Quotient hs.setoid) :
    hs.blockCoeff u v w * hs.blockCoeff u w z = hs.blockCoeff u v z * hs.blockCoeff v w z := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  induction w using Quotient.inductionOn with | h k =>
  induction z using Quotient.inductionOn with | h l =>
  exact s.assoc i j k l

/-- Cyclic shift invariance for `hs.blockCoeff` when `u ≠ v` and `u ≠ w`. -/
theorem IsSOne.blockCoeff_cyclic_shift {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    {u v w : Quotient hs.setoid} (huv : u ≠ v) (huw : u ≠ w) :
    hs.blockCoeff u v w = hs.blockCoeff v w u := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  induction w using Quotient.inductionOn with | h k =>
  exact hs.cyclic_shift
    ((hs.2.2.2 i j i).resolve_left fun h1 ↦ huv (Quotient.sound h1))
    ((hs.2.2.2 i k i).resolve_left fun h1 ↦ huw (Quotient.sound h1))

/-- Transposition product law for `hs.blockCoeff` when `v ≠ w`. -/
theorem IsSOne.blockCoeff_mul_swap {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c)
    (u : Quotient hs.setoid) {v w : Quotient hs.setoid} (hvw : v ≠ w) :
    hs.blockCoeff u v w * hs.blockCoeff u w v = c := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  induction w using Quotient.inductionOn with | h k =>
  exact hs.mul_swap_eq fun h1 ↦ hvw (Quotient.sound h1)

end SOneStructure

section CyclicOrderConstruction

/-- Cyclic triple predicate in a linear order `α`: `(u, v, w)` is cyclically valid iff
`u = v ∨ v = w` or `(u, v, w)` is in strictly increasing cyclic order. -/
@[expose] def IsCyclicTriple {α : Type*} [LinearOrder α] (u v w : α) : Prop :=
  u = v ∨ v = w ∨ (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v)

/-- Decidability of `FormalMatrixMultipliers.IsCyclicTriple` from `[LinearOrder α]`. -/
instance instDecidableIsCyclicTriple {α : Type*} [LinearOrder α] (u v w : α) :
    Decidable (IsCyclicTriple u v w) :=
  inferInstanceAs <|
    Decidable (u = v ∨ v = w ∨ (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v))

/-- Definitional unfolding of `FormalMatrixMultipliers.IsCyclicTriple`. -/
theorem isCyclicTriple_def {α : Type*} [LinearOrder α] (u v w : α) :
    IsCyclicTriple u v w =
      (u = v ∨ v = w ∨ (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v)) :=
  rfl

/-- Characterization of `FormalMatrixMultipliers.IsCyclicTriple`. -/
@[grind =]
theorem isCyclicTriple_iff {α : Type*} [LinearOrder α] {u v w : α} :
    IsCyclicTriple u v w ↔
      u = v ∨ v = w ∨ (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v) :=
  Iff.rfl

/-- Left reflexivity of `IsCyclicTriple`: `IsCyclicTriple u u w`. -/
@[simp]
theorem isCyclicTriple_self_left {α : Type*} [LinearOrder α] (u w : α) :
    IsCyclicTriple u u w :=
  Or.inl rfl

/-- Right reflexivity of `IsCyclicTriple`: `IsCyclicTriple u w w`. -/
@[simp]
theorem isCyclicTriple_self_right {α : Type*} [LinearOrder α] (u w : α) :
    IsCyclicTriple u w w :=
  Or.inr (Or.inl rfl)

private def cocycleExp {α : Type*} [LinearOrder α] (u v w : α) : ℕ :=
  (if v < u then 1 else 0) + (if w < v then 1 else 0) - (if w < u then 1 else 0)

private lemma cocycleExp_le_one {α : Type*} [LinearOrder α] (u v w : α) :
    cocycleExp u v w ≤ 1 := by
  dsimp only [cocycleExp]
  by_cases h1 : v < u <;> by_cases h2 : w < v <;> by_cases h3 : w < u
  · simp [h1, h2, h3]
  · exact absurd (lt_trans h2 h1) h3
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · exact absurd (lt_of_lt_of_le h3 (le_trans (not_lt.mp h1) (not_lt.mp h2))) (lt_irrefl w)
  · simp [h1, h2, h3]

private lemma cocycleExp_eq_zero_iff {α : Type*} [LinearOrder α] (u v w : α) :
    cocycleExp u v w = 0 ↔ IsCyclicTriple u v w := by
  dsimp only [cocycleExp, IsCyclicTriple]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hvw : v = w
    · subst hvw; simp
    · by_cases huw : u = w
      · subst huw
        have htri : ¬ (u = v ∨ v = u ∨ (u < v ∧ v < u) ∨ (v < u ∧ u < u) ∨ (u < u ∧ u < v)) := by
          rintro (h | h | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
          · exact huv h
          · exact huv h.symm
          · exact lt_irrefl _ (h1.trans h2)
          · exact lt_irrefl _ h2
          · exact lt_irrefl _ h1
        refine iff_of_false (fun h0 ↦ ?_) htri
        have hsum : (if v < u then 1 else 0) + (if u < v then 1 else 0) -
            (if u < u then 1 else 0) = 0 := h0
        rcases lt_or_gt_of_ne huv with h | h
        · simp [h, h.not_gt] at hsum
        · simp [h, h.not_gt] at hsum
      · simp only [huv, hvw, false_or]
        rcases lt_or_gt_of_ne huv with h1 | h1 <;>
          rcases lt_or_gt_of_ne hvw with h2 | h2 <;>
          rcases lt_or_gt_of_ne huw with h3 | h3
        · have hl : (if v < u then 1 else 0) + (if w < v then 1 else 0) -
              (if w < u then 1 else 0) = 0 := by simp [h1.not_gt, h2.not_gt, h3.not_gt]
          exact iff_of_true hl (Or.inl ⟨h1, h2⟩)
        · exact False.elim (lt_irrefl _ ((h1.trans h2).trans h3))
        · have hl : ((if v < u then 1 else 0) + (if w < v then 1 else 0) -
              (if w < u then 1 else 0)) ≠ 0 := by simp [h1.not_gt, h2, h3.not_gt]
          refine iff_of_false hl ?_
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · exact absurd h h2.not_gt
          · exact absurd h h3.not_gt
          · exact absurd h h3.not_gt
        · have hl : (if v < u then 1 else 0) + (if w < v then 1 else 0) -
              (if w < u then 1 else 0) = 0 := by simp [h1.not_gt, h2, h3]
          exact iff_of_true hl (Or.inr (Or.inr ⟨h3, h1⟩))
        · have hl : ((if v < u then 1 else 0) + (if w < v then 1 else 0) -
              (if w < u then 1 else 0)) ≠ 0 := by simp [h1, h2.not_gt, h3.not_gt]
          refine iff_of_false hl ?_
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
          · exact absurd h h1.not_gt
          · exact absurd h h3.not_gt
          · exact absurd h h1.not_gt
        · have hl : (if v < u then 1 else 0) + (if w < v then 1 else 0) -
              (if w < u then 1 else 0) = 0 := by simp [h1, h2.not_gt, h3]
          exact iff_of_true hl (Or.inr (Or.inl ⟨h2, h3⟩))
        · exact False.elim (lt_irrefl _ ((h2.trans h1).trans h3))
        · have hl : ((if v < u then 1 else 0) + (if w < v then 1 else 0) -
              (if w < u then 1 else 0)) ≠ 0 := by simp [h1, h2, h3]
          refine iff_of_false hl ?_
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · exact absurd h h1.not_gt
          · exact absurd h h2.not_gt
          · exact absurd h h1.not_gt

private lemma cocycleExp_add_assoc {α : Type*} [LinearOrder α] (u v w z : α) :
    cocycleExp u v w + cocycleExp u w z = cocycleExp u v z + cocycleExp v w z := by
  have hle : ∀ a b d : α, (if d < a then 1 else 0) ≤
      (if b < a then 1 else 0) + (if d < b then 1 else 0) := fun a b d ↦ by
    by_cases h1 : d < a
    · by_cases h2 : b < a
      · simp [h1, h2]
      · by_cases h3 : d < b
        · simp [h1, h2, h3]
        · exact absurd (lt_of_lt_of_le h1 (le_trans (not_lt.mp h2) (not_lt.mp h3))) (lt_irrefl d)
    · simp [h1]
  have h1 := hle u v w
  have h2 := hle u w z
  have h3 := hle u v z
  have h4 := hle v w z
  dsimp only [cocycleExp]
  omega

/-- Construct a `FormalMatrixMultipliers` over `R` from any linear-ordered block-labeling
`b : ι → α` and central element `c ∈ Subring.center R`:
`(ofBlockOrder b hc) i j k = 1` if `IsCyclicTriple (b i) (b j) (b k)`, else `c`. -/
@[expose] def ofBlockOrder {ι α R : Type*} [Ring R] [LinearOrder α] (b : ι → α)
    {c : R} (hc : c ∈ Subring.center R) : FormalMatrixMultipliers ι R where
  coeff i j k := if IsCyclicTriple (b i) (b j) (b k) then 1 else c
  mem_center' i j k := by
    split_ifs
    · exact Subring.one_mem _
    · exact hc
  self_left' i k := by simp
  self_right' i k := by simp
  assoc' i j k l := by
    have hval : ∀ x y z : α,
        (if IsCyclicTriple x y z then (1 : R) else c) = c ^ cocycleExp x y z := fun x y z ↦ by
      split_ifs with h
      · rw [(cocycleExp_eq_zero_iff x y z).mpr h, pow_zero]
      · have hne : cocycleExp x y z ≠ 0 := fun hz ↦
          h ((cocycleExp_eq_zero_iff x y z).mp hz)
        have h1 : cocycleExp x y z = 1 := Nat.le_antisymm (cocycleExp_le_one x y z)
          (Nat.pos_of_ne_zero hne)
        rw [h1, pow_one]
    rw [hval, hval, hval, hval, ← pow_add, ← pow_add, cocycleExp_add_assoc]

/-- Entrywise evaluation of `FormalMatrixMultipliers.ofBlockOrder`. -/
@[simp, grind =]
theorem ofBlockOrder_apply {ι α R : Type*} [Ring R] [LinearOrder α] (b : ι → α)
    {c : R} (hc : c ∈ Subring.center R) (i j k : ι) :
    ofBlockOrder b hc i j k = if IsCyclicTriple (b i) (b j) (b k) then 1 else c :=
  rfl

/-- Principal multiplier matrix of `FormalMatrixMultipliers.ofBlockOrder`. -/
@[grind =]
theorem ofBlockOrder_principalMatrix {ι α R : Type*} [Ring R] [LinearOrder α] (b : ι → α)
    {c : R} (hc : c ∈ Subring.center R) (i j : ι) :
    (ofBlockOrder b hc).principalMatrix i j = if b i = b j then 1 else c := by
  change (if IsCyclicTriple (b i) (b j) (b i) then (1 : R) else c) =
    if b i = b j then 1 else c
  by_cases h : b i = b j
  · simp [h]
  · have hnot : ¬ IsCyclicTriple (b i) (b j) (b i) := by
      rw [isCyclicTriple_iff]
      rintro (h1 | h1 | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact h h1
      · exact h h1.symm
      · exact lt_irrefl _ (h1.trans h2)
      · exact lt_irrefl _ h2
      · exact lt_irrefl _ h1
    rw [ite_eq_right_iff.mpr fun hc' ↦ absurd hc' hnot,
      ite_eq_right_iff.mpr fun hc' ↦ absurd hc' h]

/-- When `c ^ 2 ≠ 1` and `c ^ 2 ≠ c`, `ofBlockOrder b hc` is an `(s1)`-multiplier family. -/
theorem isSOne_ofBlockOrder {ι α R : Type*} [Ring R] [LinearOrder α] (b : ι → α)
    {c : R} (hc : c ∈ Subring.center R) (hc2 : c ^ 2 ≠ 1) (hcc : c ^ 2 ≠ c) :
    (ofBlockOrder b hc).IsSOne c := by
  refine ⟨hc, hc2, hcc, fun i j k ↦ ?_⟩
  rw [ofBlockOrder_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Classification of `(s1)`-multiplier families**: Every `(s1)`-multiplier family `s`
arises as `ofBlockOrder` from a linear order on its block quotient `Quotient hs.setoid`. -/
theorem IsSOne.exists_linearOrder_eq_ofBlockOrder {ι R : Type*} [Ring R]
    {s : FormalMatrixMultipliers ι R} {c : R} (hs : s.IsSOne c) :
    ∃ inst : LinearOrder (Quotient hs.setoid),
      @ofBlockOrder ι (Quotient hs.setoid) R _ inst (Quotient.mk hs.setoid) c hs.1 = s := by
  classical
  rcases isEmpty_or_nonempty (Quotient hs.setoid) with hempty | hne
  · let inst : LinearOrder (Quotient hs.setoid) :=
      @linearOrderOfSTO _ (fun _ _ ↦ False)
        { irrefl := fun _ h ↦ h
          trans := fun _ _ _ h _ ↦ False.elim h
          trichotomous := fun u _ _ _ ↦ False.elim (hempty.false u) }
        (fun _ _ ↦ isFalse id)
    refine ⟨inst, ?_⟩
    ext i
    exact False.elim (hempty.false (Quotient.mk hs.setoid i))
  · obtain ⟨u₀⟩ := hne
    let r : Quotient hs.setoid → Quotient hs.setoid → Prop :=
      fun u v ↦ u ≠ v ∧ (u = u₀ ∨ (v ≠ u₀ ∧ hs.blockCoeff u₀ u v = 1))
    have h_irrefl : ∀ u, ¬ r u u := fun u hu ↦ hu.1 rfl
    have h_asymm : ∀ u v, r u v → ¬ r v u := by
      rintro u v ⟨huv, rfl | ⟨hv0, huv1⟩⟩ ⟨_, rfl | ⟨hu0', hvu1⟩⟩
      · exact huv rfl
      · exact hu0' rfl
      · exact hv0 rfl
      · have hprod := hs.blockCoeff_mul_swap u₀ huv
        rw [huv1, hvu1, one_mul] at hprod
        exact hs.ne_one hprod.symm
    have h_trans : ∀ u v w, r u v → r v w → r u w := by
      rintro u v w huv hvw
      have huw : u ≠ w := by
        rintro rfl
        exact h_asymm u v huv hvw
      refine ⟨huw, ?_⟩
      rcases huv with ⟨_, rfl | ⟨hv0, huv1⟩⟩
      · refine Or.inl rfl
      · rcases hvw with ⟨_, hv0' | ⟨hw0, hvw1⟩⟩
        · exact False.elim (hv0 hv0')
        · refine Or.inr ⟨hw0, ?_⟩
          have ha := hs.blockCoeff_assoc u₀ u v w
          rw [huv1, hvw1, one_mul] at ha
          exact ((sOne_mul_eq_one_iff hs.ne_one hs.2.1 (hs.blockCoeff_eq_one_or_c u₀ u w)
            (hs.blockCoeff_eq_one_or_c u v w)).mp ha.symm).1
    have h_trich : ∀ u v, r u v ∨ u = v ∨ r v u := by
      intro u v
      by_cases huv : u = v
      · exact Or.inr (Or.inl huv)
      · by_cases hu0 : u = u₀
        · exact Or.inl ⟨huv, Or.inl hu0⟩
        · by_cases hv0 : v = u₀
          · exact Or.inr (Or.inr ⟨Ne.symm huv, Or.inl hv0⟩)
          · have hprod := hs.blockCoeff_mul_swap u₀ huv
            rcases (sOne_mul_eq_c_iff hs.ne_one hs.2.2.1 (hs.blockCoeff_eq_one_or_c u₀ u v)
              (hs.blockCoeff_eq_one_or_c u₀ v u)).mp hprod with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl ⟨huv, Or.inr ⟨hv0, h1⟩⟩
            · exact Or.inr (Or.inr ⟨Ne.symm huv, Or.inr ⟨hu0, h2⟩⟩)
    let hsto : IsStrictTotalOrder (Quotient hs.setoid) r :=
      { irrefl := h_irrefl
        trans := h_trans
        trichotomous := fun a b hab hba ↦ ((h_trich a b).resolve_left hab).resolve_right hba }
    let inst : LinearOrder (Quotient hs.setoid) :=
      @linearOrderOfSTO _ r hsto (Classical.decRel r)
    have hlt_iff : ∀ u v, (@LT.lt _ inst.toLT u v) ↔ r u v := fun _ _ ↦ Iff.rfl
    have hinc : ∀ u v w, (@LT.lt _ inst.toLT u v) → (@LT.lt _ inst.toLT v w) →
        hs.blockCoeff u v w = 1 := by
      intro u v w huv hvw
      rw [hlt_iff] at huv hvw
      rcases huv with ⟨huv_ne, rfl | ⟨hv0, huv1⟩⟩
      · rcases hvw with ⟨_, hu0 | ⟨_, hvw1⟩⟩
        · exact False.elim (huv_ne hu0.symm)
        · exact hvw1
      · rcases hvw with ⟨_, hv0' | ⟨_, hvw1⟩⟩
        · exact False.elim (hv0 hv0')
        · have ha := hs.blockCoeff_assoc u₀ u v w
          rw [huv1, hvw1, one_mul] at ha
          exact ((sOne_mul_eq_one_iff hs.ne_one hs.2.1 (hs.blockCoeff_eq_one_or_c u₀ u w)
            (hs.blockCoeff_eq_one_or_c u v w)).mp ha.symm).2
    refine ⟨inst, ?_⟩
    ext i j k
    change (if @IsCyclicTriple (Quotient hs.setoid) inst (Quotient.mk hs.setoid i)
        (Quotient.mk hs.setoid j) (Quotient.mk hs.setoid k) then (1 : R) else c) = s i j k
    rw [← hs.blockCoeff_mk i j k]
    set u := Quotient.mk hs.setoid i
    set v := Quotient.mk hs.setoid j
    set w := Quotient.mk hs.setoid k
    by_cases huv : u = v
    · rw [huv]
      have htri : @IsCyclicTriple (Quotient hs.setoid) inst v v w :=
        isCyclicTriple_self_left v w
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd htri hc, hs.blockCoeff_self_left]
    · by_cases hvw : v = w
      · rw [hvw]
        have htri : @IsCyclicTriple (Quotient hs.setoid) inst u w w :=
          isCyclicTriple_self_right u w
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd htri hc, hs.blockCoeff_self_right]
      · by_cases huw : u = w
        · rw [← huw]
          have hnot : ¬ @IsCyclicTriple (Quotient hs.setoid) inst u v u := by
            rw [isCyclicTriple_iff]
            rintro (h1 | h1 | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact huv h1
            · exact hvw (h1.trans huw)
            · exact @lt_irrefl _ inst.toPreorder u (@lt_trans _ inst.toPreorder u v u h1 h2)
            · exact @lt_irrefl _ inst.toPreorder u h2
            · exact @lt_irrefl _ inst.toPreorder u h1
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, hs.blockCoeff_self_outer huv]
        · have hcyc1 : ∀ x y z : Quotient hs.setoid, x ≠ y → y ≠ z → x ≠ z →
              (@LT.lt _ inst.toLT x y ∧ @LT.lt _ inst.toLT y z) →
              hs.blockCoeff x y z = 1 :=
            fun x y z _ _ _ ⟨h1, h2⟩ ↦ hinc x y z h1 h2
          by_cases hct : @IsCyclicTriple (Quotient hs.setoid) inst u v w
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hct hc]
            rcases hct with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd h huv
            · exact absurd h hvw
            · exact (hinc u v w h1 h2).symm
            · rw [hs.blockCoeff_cyclic_shift huv huw]
              exact (hinc v w u h1 h2).symm
            · rw [← hs.blockCoeff_cyclic_shift (Ne.symm huw) (Ne.symm hvw)]
              exact (hinc w u v h1 h2).symm
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hct]
            have hct_rev : @IsCyclicTriple (Quotient hs.setoid) inst u w v := by
              rw [isCyclicTriple_iff]
              rcases @lt_or_gt_of_ne _ inst _ _ huv with h1 | h1 <;>
                rcases @lt_or_gt_of_ne _ inst _ _ hvw with h2 | h2
              · exact False.elim (hct (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
              · rcases @lt_or_gt_of_ne _ inst _ _ huw with h3 | h3
                · exact Or.inr (Or.inr (Or.inl ⟨h3, h2⟩))
                · exact False.elim (hct (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h1⟩)))))
              · rcases @lt_or_gt_of_ne _ inst _ _ huw with h3 | h3
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h3⟩)))
                · exact False.elim (hct (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
            have hwv : hs.blockCoeff u w v = 1 := by
              rcases hct_rev with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact absurd h huw
              · exact absurd h (Ne.symm hvw)
              · exact hcyc1 u w v huw (Ne.symm hvw) huv ⟨h1, h2⟩
              · rw [hs.blockCoeff_cyclic_shift huw huv]
                exact hcyc1 w v u (Ne.symm hvw) (Ne.symm huv) (Ne.symm huw) ⟨h1, h2⟩
              · rw [← hs.blockCoeff_cyclic_shift (Ne.symm huv) hvw]
                exact hcyc1 v u w (Ne.symm huv) huw hvw ⟨h1, h2⟩
            have hmul := hs.blockCoeff_mul_swap u hvw
            rw [hwv, mul_one] at hmul
            exact hmul.symm

end CyclicOrderConstruction

section FiniteCyclicRecovery

private def finCycSucc {m : ℕ} [NeZero m] (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

private lemma finCycSucc_iterate {m : ℕ} [NeZero m] (i : Fin m) (k : ℕ) :
    finCycSucc^[k] i = ⟨(i.1 + k) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    ext
    dsimp only [finCycSucc]
    rw [Nat.mod_add_mod, add_assoc, add_comm 1 k]

private lemma add_sub_mod_eq {m x y : ℕ} (hx : x < m) (hy : y < m) :
    (x + (y + m - x) % m) % m = y := by
  by_cases hlt : x ≤ y
  · have h1 : (y + m - x) % m = y - x := by
      rw [show y + m - x = (y - x) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show x + (y - x) = y by omega]
    exact Nat.mod_eq_of_lt hy
  · have h1 : (y + m - x) % m = y + m - x := Nat.mod_eq_of_lt (by omega)
    rw [h1, show x + (y + m - x) = y + m by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hy

private lemma add_mod_sub_eq {m x a : ℕ} (hx : x < m) (ha : a < m) :
    ((x + a) % m + m - x) % m = a := by
  by_cases hlt : x + a < m
  · rw [Nat.mod_eq_of_lt hlt, show x + a + m - x = a + m by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt ha
  · have hsub : x + a - m < m := by omega
    have h1 : (x + a) % m = x + a - m := by
      rw [← Nat.mod_eq_of_lt hsub, ← Nat.add_mod_right (x + a - m) m,
        show x + a - m + m = x + a by omega]
    rw [h1, show x + a - m + m - x = a by omega]
    exact Nat.mod_eq_of_lt ha

private lemma fin_not_exists_mid_iff {m : ℕ} (hm : 2 ≤ m) (u w : Fin m) (huw : u ≠ w) :
    (¬ ∃ v : Fin m, v ≠ u ∧ v ≠ w ∧ IsCyclicTriple u v w) ↔
      w = @finCycSucc m ⟨by omega⟩ u := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · intro hno
    by_contra hne
    let v : Fin m := finCycSucc u
    have hvu : v ≠ u := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [v, finCycSucc] at hv
      rcases lt_or_ge (u.1 + 1) m with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hum : u.1 + 1 = m := by omega
        rw [hum, Nat.mod_self] at hv; omega
    have hvw : v ≠ w := Ne.symm hne
    refine hno ⟨v, hvu, hvw, ?_⟩
    rw [isCyclicTriple_iff]
    have hwu : w.1 ≠ u.1 := fun h ↦ huw (Fin.ext h.symm)
    have hvw' : v.1 ≠ w.1 := fun h ↦ hvw (Fin.ext h)
    rcases lt_or_ge (u.1 + 1) m with hlt | hge
    · have hv_val : v.1 = u.1 + 1 := Nat.mod_eq_of_lt hlt
      by_cases hltw : v.1 < w.1
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hltw⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩)))
    · have hum : u.1 + 1 = m := by omega
      have hv_val : v.1 = 0 := by simp [v, finCycSucc, hum]
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩)))
  · rintro rfl ⟨v, hvu, hvw, hct⟩
    have : v.1 ≠ u.1 := fun h ↦ hvu (Fin.ext h)
    have : v.1 ≠ (finCycSucc u).1 := fun h ↦ hvw (Fin.ext h)
    rcases lt_or_ge (u.1 + 1) m with hlt | hge
    · have hwv : (finCycSucc u).1 = u.1 + 1 := Nat.mod_eq_of_lt hlt
      rcases hct with h | h | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hvu h.symm
      · exact hvw h
      · have := Fin.lt_def.mp h1
        have := Fin.lt_def.mp h2
        omega
      · have := Fin.lt_def.mp h2
        omega
      · have := Fin.lt_def.mp h2
        omega
    · have hum : u.1 + 1 = m := by omega
      have hwv : (finCycSucc u).1 = 0 := by simp [finCycSucc, hum]
      rcases hct with h | h | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hvu h.symm
      · exact hvw h
      · have := Fin.lt_def.mp h2
        omega
      · have := Fin.lt_def.mp h1
        omega
      · have := Fin.lt_def.mp h1
        omega

private lemma fin_isCyclicTriple_iff_cycDist {m : ℕ} {x y z : Fin m}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsCyclicTriple x y z ↔ (y.1 + m - x.1) % m < (z.1 + m - x.1) % m := by
  have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  have hyz' : y.1 ≠ z.1 := fun h ↦ hyz (Fin.ext h)
  have hxz' : x.1 ≠ z.1 := fun h ↦ hxz (Fin.ext h)
  rw [isCyclicTriple_iff]
  simp only [hxy, hyz, false_or, Fin.lt_def]
  have hy_mod : (y.1 + m - x.1) % m = if x.1 < y.1 then y.1 - x.1 else y.1 + m - x.1 := by
    split_ifs with h
    · rw [show y.1 + m - x.1 = (y.1 - x.1) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  have hz_mod : (z.1 + m - x.1) % m = if x.1 < z.1 then z.1 - x.1 else z.1 + m - x.1 := by
    split_ifs with h
    · rw [show z.1 + m - x.1 = (z.1 - x.1) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hy_mod, hz_mod]
  split_ifs with hy hz <;> omega

private lemma isCyclicTriple_orderIso_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (u v w : α) :
    IsCyclicTriple (e u) (e v) (e w) ↔ IsCyclicTriple u v w := by
  simp only [isCyclicTriple_iff, e.injective.eq_iff, e.lt_iff_lt]

/-- Preserving non-adjacency (`¬ ∃ v ∉ {u, w}, IsCyclicTriple u v w`) between two finite linear
orders forces preservation of all cyclic triples `IsCyclicTriple`. -/
theorem isCyclicTriple_preserved_of_cycSucc {α β : Type*} [LinearOrder α] [Finite α]
    [LinearOrder β] [Finite β] (σ : α ≃ β)
    (hcyc : ∀ u w : α, u ≠ w →
      ((¬ ∃ v : α, v ≠ u ∧ v ≠ w ∧ IsCyclicTriple u v w) ↔
        (¬ ∃ v' : β, v' ≠ σ u ∧ v' ≠ σ w ∧ IsCyclicTriple (σ u) v' (σ w)))) :
    ∀ u v w : α, IsCyclicTriple (σ u) (σ v) (σ w) ↔ IsCyclicTriple u v w := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let m : ℕ := Fintype.card α
  have hβ : Fintype.card β = m := (Fintype.card_congr σ).symm
  let eα : Fin m ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  let eβ : Fin m ≃o β := Fintype.orderIsoFinOfCardEq β hβ
  rcases le_or_gt m 2 with hm2 | hm2
  · intro u v w
    have hnot_distinct : ∀ x y z : α, x = y ∨ y = z ∨ x = z := fun x y z ↦ by
      have hx : (eα.symm x).1 < m := (eα.symm x).isLt
      have hy : (eα.symm y).1 < m := (eα.symm y).isLt
      have hz : (eα.symm z).1 < m := (eα.symm z).isLt
      by_contra! hne
      have h1 : (eα.symm x).1 ≠ (eα.symm y).1 := fun h ↦ hne.1 (eα.symm.injective (Fin.ext h))
      have h2 : (eα.symm y).1 ≠ (eα.symm z).1 := fun h ↦ hne.2.1 (eα.symm.injective (Fin.ext h))
      have h3 : (eα.symm x).1 ≠ (eα.symm z).1 := fun h ↦ hne.2.2 (eα.symm.injective (Fin.ext h))
      omega
    rcases hnot_distinct u v w with rfl | rfl | rfl
    · simp [isCyclicTriple_self_left]
    · simp [isCyclicTriple_self_right]
    · by_cases huv : u = v
      · subst huv; simp [isCyclicTriple_self_left]
      · have hnot1 : ¬ IsCyclicTriple u v u := by
          rw [isCyclicTriple_iff]
          rintro (h1 | h1 | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
          · exact huv h1
          · exact huv h1.symm
          · exact lt_irrefl _ (h1.trans h2)
          · exact lt_irrefl _ h2
          · exact lt_irrefl _ h1
        have hnot2 : ¬ IsCyclicTriple (σ u) (σ v) (σ u) := by
          rw [isCyclicTriple_iff]
          rintro (h1 | h1 | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
          · exact huv (σ.injective h1)
          · exact huv (σ.injective h1.symm)
          · exact lt_irrefl _ (h1.trans h2)
          · exact lt_irrefl _ h2
          · exact lt_irrefl _ h1
        exact iff_of_false hnot2 hnot1
  · have hm : 2 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    let τ : Equiv.Perm (Fin m) := (eα.toEquiv.trans σ).trans eβ.symm.toEquiv
    have hτ_succ : ∀ i : Fin m, τ (finCycSucc i) = finCycSucc (τ i) := by
      intro i
      have hi_ne : i ≠ finCycSucc i := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only [finCycSucc] at hv
        rcases lt_or_ge (i.1 + 1) m with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have him : i.1 + 1 = m := by omega
          rw [him, Nat.mod_self] at hv; omega
      have h1 : ¬ ∃ v : Fin m, v ≠ i ∧ v ≠ finCycSucc i ∧ IsCyclicTriple i v (finCycSucc i) :=
        (fin_not_exists_mid_iff hm i (finCycSucc i) hi_ne).mpr rfl
      have h1α : ¬ ∃ v : α, v ≠ eα i ∧ v ≠ eα (finCycSucc i) ∧
          IsCyclicTriple (eα i) v (eα (finCycSucc i)) := by
        rintro ⟨v, hvu, hvw, hct⟩
        refine h1 ⟨eα.symm v, fun h ↦ hvu (eα.symm_apply_eq.mp h),
          fun h ↦ hvw (eα.symm_apply_eq.mp h), ?_⟩
        rw [← isCyclicTriple_orderIso_iff eα]
        simpa using hct
      have h1β := (hcyc (eα i) (eα (finCycSucc i)) (eα.injective.ne hi_ne)).mp h1α
      have h2 : ¬ ∃ v' : Fin m, v' ≠ τ i ∧ v' ≠ τ (finCycSucc i) ∧
          IsCyclicTriple (τ i) v' (τ (finCycSucc i)) := by
        rintro ⟨v', hv1, hv2, hct⟩
        refine h1β ⟨eβ v', ?_, ?_, ?_⟩
        · intro heq
          have heq' : eβ v' = eβ (τ i) := heq.trans (by simp [τ])
          exact hv1 (eβ.injective heq')
        · intro heq
          have heq' : eβ v' = eβ (τ (finCycSucc i)) := heq.trans (by simp [τ])
          exact hv2 (eβ.injective heq')
        · rw [← isCyclicTriple_orderIso_iff eβ] at hct
          simpa [τ] using hct
      exact (fin_not_exists_mid_iff hm (τ i) (τ (finCycSucc i)) (τ.injective.ne hi_ne)).mp h2
    have hτ_iter_nat : ∀ k : ℕ, ∀ i : Fin m, τ (finCycSucc^[k] i) = finCycSucc^[k] (τ i) := by
      intro k
      induction k with
      | zero => intro i; rfl
      | succ n ih =>
        intro i
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hτ_succ, ih i]
    intro u v w
    by_cases huv : u = v
    · subst huv; simp [isCyclicTriple_self_left]
    · by_cases hvw : v = w
      · subst hvw; simp [isCyclicTriple_self_right]
      · by_cases huw : u = w
        · subst huw
          have hnot1 : ¬ IsCyclicTriple u v u := by
            rw [isCyclicTriple_iff]
            rintro (h1 | h1 | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact huv h1
            · exact hvw h1
            · exact lt_irrefl _ (h1.trans h2)
            · exact lt_irrefl _ h2
            · exact lt_irrefl _ h1
          have hnot2 : ¬ IsCyclicTriple (σ u) (σ v) (σ u) := by
            rw [isCyclicTriple_iff]
            rintro (h1 | h1 | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact huv (σ.injective h1)
            · exact hvw (σ.injective h1)
            · exact lt_irrefl _ (h1.trans h2)
            · exact lt_irrefl _ h2
            · exact lt_irrefl _ h1
          exact iff_of_false hnot2 hnot1
        · let x := eα.symm u
          let y := eα.symm v
          let z := eα.symm w
          have hxy : x ≠ y := eα.symm.injective.ne huv
          have hyz : y ≠ z := eα.symm.injective.ne hvw
          have hxz : x ≠ z := eα.symm.injective.ne huw
          let a : ℕ := (y.1 + m - x.1) % m
          let b : ℕ := (z.1 + m - x.1) % m
          have ha_lt : a < m := Nat.mod_lt _ (NeZero.pos m)
          have hb_lt : b < m := Nat.mod_lt _ (NeZero.pos m)
          have hy_eq : finCycSucc^[a] x = y := by
            rw [finCycSucc_iterate]
            exact Fin.ext (add_sub_mod_eq x.isLt y.isLt)
          have hz_eq : finCycSucc^[b] x = z := by
            rw [finCycSucc_iterate]
            exact Fin.ext (add_sub_mod_eq x.isLt z.isLt)
          have hτy : τ y = finCycSucc^[a] (τ x) := by rw [← hy_eq, hτ_iter_nat]
          have hτz : τ z = finCycSucc^[b] (τ x) := by rw [← hz_eq, hτ_iter_nat]
          have ha_back : ((τ y).1 + m - (τ x).1) % m = a := by
            rw [hτy, finCycSucc_iterate]
            exact add_mod_sub_eq (τ x).isLt ha_lt
          have hb_back : ((τ z).1 + m - (τ x).1) % m = b := by
            rw [hτz, finCycSucc_iterate]
            exact add_mod_sub_eq (τ x).isLt hb_lt
          have hτ_ct : IsCyclicTriple (τ x) (τ y) (τ z) ↔ IsCyclicTriple x y z := by
            rw [fin_isCyclicTriple_iff_cycDist (τ.injective.ne hxy) (τ.injective.ne hyz)
              (τ.injective.ne hxz), fin_isCyclicTriple_iff_cycDist hxy hyz hxz, ha_back, hb_back]
          have hL : IsCyclicTriple (σ u) (σ v) (σ w) ↔ IsCyclicTriple (τ x) (τ y) (τ z) := by
            rw [← isCyclicTriple_orderIso_iff eβ]
            have he1 : eβ (τ x) = σ u := by simp [τ, x]
            have he2 : eβ (τ y) = σ v := by simp [τ, y]
            have he3 : eβ (τ z) = σ w := by simp [τ, z]
            rw [he1, he2, he3]
          have hR : IsCyclicTriple u v w ↔ IsCyclicTriple x y z := by
            rw [← isCyclicTriple_orderIso_iff eα]
            simp [x, y, z]
          exact hL.trans (hτ_ct.trans hR.symm)

end FiniteCyclicRecovery

end FormalMatrixMultipliers

end Ring

end PaperLib
