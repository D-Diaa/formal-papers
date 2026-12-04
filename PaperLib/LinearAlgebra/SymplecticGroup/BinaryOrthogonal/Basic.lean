module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Binary Vectors, Parity, and Binary Orthogonal Groups over $\mathbb{F}_2$

This module establishes the foundations for binary vector spaces $\mathbb{F}_2^N$ and binary
orthogonal groups
$\mathrm{O}(N, \mathbb{F}_2) = \mathrm{Matrix.orthogonalGroup}\;(\mathrm{Fin}\;N)\;
(\mathrm{ZMod}\;2)$:

1. The all-ones vector $\mathbf{1}_N$, vector complementation $v^c = v + \mathbf{1}_N$, the parity
   functional $p(v) = v \cdot v = v \cdot \mathbf{1}_N$, and Hamming weight $\mathrm{wt}(v)$.
2. The even-parity hyperplane $E_N = \{v \in \mathbb{F}_2^N \mid p(v) = 0\}$ of dimension $N - 1$
   and cardinality $2^{N-1}$, together with the odd-parity coset $\mathbb{F}_2^{N,-}$ of size
   $2^{N-1}$ for $N \ge 1$.
3. Matrix invariants of $\mathrm{O}(N, \mathbb{F}_2)$: every binary orthogonal matrix fixes
   $\mathbf{1}_N$, preserves parity, has transpose inverse, and embeds into
   $\mathrm{GL}_N(\mathbb{F}_2)$.

## Main declarations

* `Matrix.SymplecticGroup.allOnes`, `Matrix.SymplecticGroup.vecComplement`,
  `Matrix.SymplecticGroup.parity`, `Matrix.SymplecticGroup.hammingWeight`: binary vectors,
  complementation, parity, and Hamming weight.
* `Matrix.SymplecticGroup.evenParitySubmodule`,
  `Matrix.SymplecticGroup.finrank_evenParitySubmodule`,
  `Matrix.SymplecticGroup.card_evenParitySubmodule`, `Matrix.SymplecticGroup.oddParitySet`,
  `Matrix.SymplecticGroup.natCard_oddParitySet`: parity subspaces and exact cardinalities.
* `Matrix.SymplecticGroup.mulVec_allOnes_eq_of_mem_orthogonalGroup`,
  `Matrix.SymplecticGroup.parity_mulVec_of_mem_orthogonalGroup`,
  `Matrix.SymplecticGroup.orthogonalGroup_inv_eq_transpose`,
  `Matrix.SymplecticGroup.orthogonalGroupToGL`,
  `Matrix.SymplecticGroup.orthogonalGroupToGL_injective`: invariants and general-linear embedding
  of $\mathrm{O}(N, \mathbb{F}_2)$.
-/

public section

namespace Matrix.SymplecticGroup

/-! ### Part 1: Binary Vectors, Complement, Parity, and Hamming Weight -/

section BinaryVectors

/-- The all-ones vector $\mathbf{1}_N \in \mathbb{F}_2^N$. -/
def allOnes (N : ℕ) : Fin N → ZMod 2 := fun _ ↦ 1

/-- Definitional unfolding of `allOnes`. -/
theorem allOnes_def (N : ℕ) : allOnes N = fun _ ↦ (1 : ZMod 2) := by rfl

/-- Entry evaluation of `allOnes`. -/
@[simp, grind =]
theorem allOnes_apply (N : ℕ) (i : Fin N) : allOnes N i = 1 := by rfl

/-- `allOnes N = 0` holds if and only if `N = 0`. -/
@[simp]
theorem allOnes_eq_zero_iff (N : ℕ) : allOnes N = 0 ↔ N = 0 := by
  refine ⟨fun h ↦ by_contra fun hN ↦ ?_, by rintro rfl; ext i; exact Fin.elim0 i⟩
  have h0 := congrFun h ⟨0, Nat.pos_of_ne_zero hN⟩
  simp at h0

/-- Complement of a binary vector $v \in \mathbb{F}_2^N$, given by $v + \mathbf{1}_N$. -/
def vecComplement {N : ℕ} (v : Fin N → ZMod 2) : Fin N → ZMod 2 := v + allOnes N

/-- Definitional unfolding of `vecComplement`. -/
theorem vecComplement_def {N : ℕ} (v : Fin N → ZMod 2) :
    vecComplement v = v + allOnes N := by rfl

/-- Coordinatewise evaluation of `vecComplement`. -/
@[simp, grind =]
theorem vecComplement_apply {N : ℕ} (v : Fin N → ZMod 2) (i : Fin N) :
    vecComplement v i = v i + 1 := by rfl

/-- Complementing twice returns the original vector. -/
@[simp]
theorem vecComplement_vecComplement {N : ℕ} (v : Fin N → ZMod 2) :
    vecComplement (vecComplement v) = v := by
  ext i
  simp [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide]

/-- Complementing `0` yields `allOnes N`. -/
@[simp]
theorem vecComplement_zero (N : ℕ) : vecComplement (0 : Fin N → ZMod 2) = allOnes N := by
  ext i; simp

/-- Complementing `allOnes N` yields `0`. -/
@[simp]
theorem vecComplement_allOnes (N : ℕ) : vecComplement (allOnes N) = 0 := by
  simpa using vecComplement_vecComplement (0 : Fin N → ZMod 2)

/-- `vecComplement` is injective. -/
theorem vecComplement_injective {N : ℕ} : Function.Injective (@vecComplement N) :=
  Function.LeftInverse.injective vecComplement_vecComplement

/-- The parity $v \cdot v \in \mathbb{F}_2$ of a binary vector $v \in \mathbb{F}_2^N$. -/
def parity {N : ℕ} (v : Fin N → ZMod 2) : ZMod 2 := v ⬝ᵥ v

/-- Definitional unfolding of `parity`. -/
theorem parity_def {N : ℕ} (v : Fin N → ZMod 2) : parity v = v ⬝ᵥ v := by rfl

private lemma zmodTwo_mul_self (x : ZMod 2) : x * x = x := by revert x; decide

private lemma zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- In $\mathbb{F}_2^N$, `parity v` equals the dot product `v ⬝ᵥ allOnes N`. -/
theorem parity_eq_dotProduct_allOnes {N : ℕ} (v : Fin N → ZMod 2) :
    parity v = v ⬝ᵥ allOnes N := by
  rw [parity_def, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [allOnes_apply, mul_one, zmodTwo_mul_self]

/-- The parity of the zero vector is `0`. -/
@[simp]
theorem parity_zero (N : ℕ) : parity (0 : Fin N → ZMod 2) = 0 := by simp [parity_def]

/-- Every standard basis vector has parity `1`. -/
@[simp]
theorem parity_single {N : ℕ} (i : Fin N) : parity (Pi.single i 1 : Fin N → ZMod 2) = 1 := by
  rw [parity_eq_dotProduct_allOnes, single_dotProduct, one_mul, allOnes_apply]

/-- `parity` is additive over $\mathbb{F}_2$. -/
@[simp]
theorem parity_add {N : ℕ} (u v : Fin N → ZMod 2) :
    parity (u + v) = parity u + parity v := by
  simp only [parity_eq_dotProduct_allOnes, add_dotProduct]

/-- The parity of `allOnes N` is `(N : ZMod 2)`. -/
@[simp]
theorem parity_allOnes (N : ℕ) : parity (allOnes N) = (N : ZMod 2) := by
  rw [parity_eq_dotProduct_allOnes, dotProduct]
  simp [allOnes_apply]

/-- In even dimension `2 * n`, `allOnes (2 * n)` has even parity (`0`). -/
theorem parity_allOnes_two_mul (n : ℕ) : parity (allOnes (2 * n)) = 0 := by
  rw [parity_allOnes, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul]

/-- In odd dimension `2 * n + 1`, `allOnes (2 * n + 1)` has odd parity (`1`). -/
theorem parity_allOnes_two_mul_add_one (n : ℕ) : parity (allOnes (2 * n + 1)) = 1 := by
  rw [parity_allOnes, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul, zero_add]

/-- Complementing a vector shifts its parity by `(N : ZMod 2)`. -/
@[simp]
theorem parity_vecComplement {N : ℕ} (v : Fin N → ZMod 2) :
    parity (vecComplement v) = parity v + (N : ZMod 2) := by
  rw [vecComplement_def, parity_add, parity_allOnes]

/-- Hamming weight $\lvert \{i \in \mathrm{Fin}\, N \mid v_i = 1\} \rvert$ of a binary vector. -/
def hammingWeight {N : ℕ} (v : Fin N → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ v i = 1).card

/-- Definitional unfolding of `hammingWeight`. -/
theorem hammingWeight_def {N : ℕ} (v : Fin N → ZMod 2) :
    hammingWeight v = (Finset.univ.filter fun i ↦ v i = 1).card := by rfl

/-- The zero vector has Hamming weight `0`. -/
@[simp]
theorem hammingWeight_zero (N : ℕ) : hammingWeight (0 : Fin N → ZMod 2) = 0 := by
  simp [hammingWeight_def]

/-- Every vector in `Fin N → ZMod 2` has Hamming weight at most `N`. -/
theorem hammingWeight_le {N : ℕ} (v : Fin N → ZMod 2) : hammingWeight v ≤ N := by
  rw [hammingWeight_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- A binary vector has Hamming weight `0` if and only if it is `0`. -/
@[simp]
theorem hammingWeight_eq_zero_iff {N : ℕ} (v : Fin N → ZMod 2) :
    hammingWeight v = 0 ↔ v = 0 := by
  rw [hammingWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun i ↦ (zmodTwo_eq_zero_or_one (v i)).resolve_right
    (h (Finset.mem_univ i)), ?_⟩
  rintro rfl i _; simp

/-- A binary vector has Hamming weight `N` if and only if it equals `allOnes N`. -/
theorem hammingWeight_eq_iff_eq_allOnes {N : ℕ} (v : Fin N → ZMod 2) :
    hammingWeight v = N ↔ v = allOnes N := by
  rw [hammingWeight_def]
  conv_lhs => rhs; rw [(Finset.card_fin N).symm]
  rw [Finset.card_filter_eq_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h ▸ rfl⟩

/-- Standard basis vectors have Hamming weight `1`. -/
@[simp]
theorem hammingWeight_single {N : ℕ} (i : Fin N) :
    hammingWeight (Pi.single i 1 : Fin N → ZMod 2) = 1 := by
  rw [hammingWeight_def]
  have hflt : (Finset.univ.filter fun j : Fin N ↦
      (Pi.single i 1 : Fin N → ZMod 2) j = 1) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hflt, Finset.card_singleton]

/-- `parity v` equals `(hammingWeight v : ZMod 2)`. -/
theorem parity_eq_hammingWeight_cast {N : ℕ} (v : Fin N → ZMod 2) :
    parity v = (hammingWeight v : ZMod 2) := by
  rw [parity_eq_dotProduct_allOnes, dotProduct, hammingWeight_def]
  have hsum : (∑ i : Fin N, v i * allOnes N i) =
      ∑ i : Fin N, if v i = 1 then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [allOnes_apply, mul_one]
    rcases zmodTwo_eq_zero_or_one (v i) with hi | hi <;> simp [hi]
  rw [hsum, ← Finset.sum_filter]
  simp

/-- A binary vector has parity `0` if and only if its Hamming weight is even. -/
theorem parity_eq_zero_iff_even_hammingWeight {N : ℕ} (v : Fin N → ZMod 2) :
    parity v = 0 ↔ Even (hammingWeight v) := by
  rw [parity_eq_hammingWeight_cast, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- The even-parity hyperplane $E_N = \{v \in \mathbb{F}_2^N \mid \mathrm{parity}(v) = 0\}$. -/
def evenParitySubmodule (N : ℕ) : Submodule (ZMod 2) (Fin N → ZMod 2) where
  carrier := {v | parity v = 0}
  zero_mem' := parity_zero N
  add_mem' {u v} hu hv := by change parity (u + v) = 0; rw [parity_add, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change parity (c • v) = 0
    rw [parity_eq_dotProduct_allOnes, smul_dotProduct, ← parity_eq_dotProduct_allOnes, hv,
      smul_zero]

/-- Definitional carrier of `evenParitySubmodule`. -/
theorem coe_evenParitySubmodule (N : ℕ) :
    (evenParitySubmodule N : Set (Fin N → ZMod 2)) = {v | parity v = 0} := by rfl

/-- Membership in `evenParitySubmodule N` is characterized by `parity v = 0`. -/
@[simp, grind =]
theorem mem_evenParitySubmodule_iff {N : ℕ} {v : Fin N → ZMod 2} :
    v ∈ evenParitySubmodule N ↔ parity v = 0 := by exact Iff.rfl

/-- In even dimension `2 * n`, `allOnes (2 * n)` belongs to `evenParitySubmodule (2 * n)`. -/
theorem allOnes_mem_evenParitySubmodule_two_mul (n : ℕ) :
    allOnes (2 * n) ∈ evenParitySubmodule (2 * n) := by
  rw [mem_evenParitySubmodule_iff, parity_allOnes_two_mul]

/-- The dimension of `evenParitySubmodule N` over $\mathbb{F}_2$ is `N - 1` (`0` for `N = 0`). -/
theorem finrank_evenParitySubmodule (N : ℕ) :
    Module.finrank (ZMod 2) (evenParitySubmodule N) = N - 1 := by
  cases N with
  | zero => rw [Module.finrank_eq_zero_of_subsingleton]
  | succ m =>
    let pMap : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := parity
        map_add' := parity_add
        map_smul' := fun c v ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, parity_eq_dotProduct_allOnes, smul_dotProduct] }
    have hker : evenParitySubmodule (m + 1) = LinearMap.ker pMap := by ext v; rfl
    have hsurj : Function.Surjective pMap := fun c ↦ ⟨c • Pi.single 0 1, by
      change parity (c • Pi.single 0 1) = c
      rw [parity_eq_dotProduct_allOnes, smul_dotProduct, ← parity_eq_dotProduct_allOnes,
        parity_single, smul_eq_mul, mul_one]⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker pMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hrank
    rw [hker]; omega

/-- The cardinality of `evenParitySubmodule N` is $2^{N - 1}$ (`1` for `N = 0`). -/
theorem card_evenParitySubmodule (N : ℕ) :
    Nat.card (evenParitySubmodule N) = 2 ^ (N - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    finrank_evenParitySubmodule]

/-- The set of odd-parity vectors $\{v \in \mathbb{F}_2^N \mid \mathrm{parity}(v) = 1\}$. -/
def oddParitySet (N : ℕ) : Set (Fin N → ZMod 2) := {v | parity v = 1}

/-- Definitional unfolding of `oddParitySet`. -/
theorem oddParitySet_def (N : ℕ) : oddParitySet N = {v | parity v = 1} := by rfl

/-- Membership in `oddParitySet N` is characterized by `parity v = 1`. -/
@[simp, grind =]
theorem mem_oddParitySet_iff {N : ℕ} {v : Fin N → ZMod 2} :
    v ∈ oddParitySet N ↔ parity v = 1 := by exact Iff.rfl

/-- For `1 ≤ N`, `oddParitySet N` has cardinality $2^{N - 1}$. -/
theorem natCard_oddParitySet (N : ℕ) (hN : 1 ≤ N) :
    Nat.card (oddParitySet N) = 2 ^ (N - 1) := by
  let e₀ : Fin N → ZMod 2 := Pi.single ⟨0, hN⟩ 1
  have he₀ : parity e₀ = 1 := parity_single ⟨0, hN⟩
  let φ : evenParitySubmodule N ≃ oddParitySet N :=
    { toFun := fun v ↦ ⟨v.1 + e₀, by
        rw [mem_oddParitySet_iff, parity_add, mem_evenParitySubmodule_iff.mp v.2, he₀, zero_add]⟩
      invFun := fun w ↦ ⟨w.1 + e₀, by
        rw [mem_evenParitySubmodule_iff, parity_add, mem_oddParitySet_iff.mp w.2, he₀]
        decide⟩
      left_inv := fun v ↦ Subtype.ext (by ext i; simp [add_assoc, zmodTwo_add_self])
      right_inv := fun w ↦ Subtype.ext (by ext i; simp [add_assoc, zmodTwo_add_self]) }
  rw [Nat.card_congr φ.symm, card_evenParitySubmodule]

end BinaryVectors

/-! ### Part 2: Matrix Invariants and GL Embedding of Binary Orthogonal Groups -/

section BinaryOrthogonalGroup

/-- Local commutative star structure on `ZMod 2`. -/
private local instance instStarRingZModTwo : StarRing (ZMod 2) := starRingOfComm

/-- Every binary orthogonal matrix fixes the all-ones vector $\mathbf{1}_N$. -/
theorem mulVec_allOnes_eq_of_mem_orthogonalGroup {N : ℕ}
    {A : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) (ZMod 2)) :
    A *ᵥ allOnes N = allOnes N := by
  have hAt : Aᵀ ∈ Matrix.orthogonalGroup (Fin N) (ZMod 2) :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hA
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hAt
  ext i
  have hi := hdot (Pi.single i 1) (Pi.single i 1)
  have hcol : Aᵀ *ᵥ Pi.single i (1 : ZMod 2) = fun j ↦ A i j := by
    ext j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hrow : (Aᵀ *ᵥ Pi.single i (1 : ZMod 2)) ⬝ᵥ (Aᵀ *ᵥ Pi.single i 1) =
      (A *ᵥ allOnes N) i := by
    rw [hcol, ← parity_def, parity_eq_dotProduct_allOnes]
    simp [dotProduct, Matrix.mulVec, allOnes_apply]
  rw [hrow, single_dotProduct, one_mul, Pi.single_eq_same] at hi
  exact hi

/-- Every binary orthogonal matrix preserves the parity functional. -/
@[simp]
theorem parity_mulVec_of_mem_orthogonalGroup {N : ℕ}
    {A : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) (ZMod 2)) (v : Fin N → ZMod 2) :
    parity (A *ᵥ v) = parity v := by
  rw [parity_def, parity_def]
  exact Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hA v v

/-- The inverse of a binary orthogonal matrix is its transpose. -/
theorem orthogonalGroup_inv_eq_transpose {N : ℕ}
    (A : Matrix.orthogonalGroup (Fin N) (ZMod 2)) :
    ((A⁻¹ : Matrix.orthogonalGroup (Fin N) (ZMod 2)) : Matrix (Fin N) (Fin N) (ZMod 2)) =
      (A : Matrix (Fin N) (Fin N) (ZMod 2))ᵀ := by rfl

/-- Canonical embedding of `Matrix.orthogonalGroup (Fin N) (ZMod 2)` into
`GL (Fin N) (ZMod 2)` with inverse given by transpose. -/
def orthogonalGroupToGL (N : ℕ) :
    Matrix.orthogonalGroup (Fin N) (ZMod 2) →* GL (Fin N) (ZMod 2) where
  toFun A :=
    { val := (A : Matrix (Fin N) (Fin N) (ZMod 2))
      inv := (A : Matrix (Fin N) (Fin N) (ZMod 2))ᵀ
      val_inv := (Matrix.mem_orthogonalGroup_iff (Fin N) (ZMod 2)).mp A.2
      inv_val := (Matrix.mem_orthogonalGroup_iff' (Fin N) (ZMod 2)).mp A.2 }
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- Underlying matrix of `orthogonalGroupToGL N A`. -/
@[simp, grind =]
theorem coe_orthogonalGroupToGL (N : ℕ) (A : Matrix.orthogonalGroup (Fin N) (ZMod 2)) :
    ((orthogonalGroupToGL N A : GL (Fin N) (ZMod 2)) : Matrix (Fin N) (Fin N) (ZMod 2)) =
      (A : Matrix (Fin N) (Fin N) (ZMod 2)) := by rfl

/-- `orthogonalGroupToGL N` is injective. -/
theorem orthogonalGroupToGL_injective (N : ℕ) :
    Function.Injective (orthogonalGroupToGL N) := by
  intro A B hAB
  exact Subtype.ext (congrArg Units.val hAB)

end BinaryOrthogonalGroup

end Matrix.SymplecticGroup
