module

public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Stabilizer Codes and Entrywise Hadamard Determinant Bounds

This module develops the general algebraic framework of symplectic quantum stabilizer codes over
arbitrary commutative rings and fields, together with local symplectic equivalences and the
entrywise integer Hadamard determinant bound for bounded submatrices:

1. **Symplectic phase-space pairing and Pauli weight**:
   `InformationTheory.Coding.symplecticPairing` on `(ι → R) × (ι → R)` with bilinearity,
   alternating skew-symmetry, ring-homomorphism functoriality, and the single-qudit
   Weyl--Heisenberg commutation bridge
   `InformationTheory.Coding.weylHeisenberg_commute_iff_symplecticPairing`, alongside the
   polymorphic support weight `InformationTheory.Coding.symplecticWeight`.
2. **Local symplectic transformations**: coordinate reindexing
   `InformationTheory.Coding.symplecticReindex` and single-coordinate Fourier exchange
   `InformationTheory.Coding.symplecticFourierAt` (`(a_j, b_j) ↦ (b_j, -a_j)`), preserving both
   `symplecticPairing` and `symplecticWeight`.
3. **Symplectic stabilizer codes**: `InformationTheory.Coding.SymplecticStabilizerCode` over any
   commutative ring `R`, its `stabilizerSubmodule`, `normalizerSubmodule`, `undetectableSet`,
   `minDistance`, `IsNonDegenerate` predicate, base-change functor `mapRingHom`, and local
   symplectic equivalence `IsLocalSymplecticEquiv` preserving code distance and non-degeneracy.
4. **Entrywise Hadamard determinant bounds**: `Matrix.sq_det_le_card_mul_sq_pow` and
   `Matrix.abs_det_le_pow_mul_pow` bounding `|M.det| ≤ B ^ (2 * m) * (2 * m) ^ m` for any integer
   square matrix `M : Matrix ι ι ℤ` of size `Fintype.card ι ≤ 2 * m` with `|M i j| ≤ B`.

## Main declarations

* `InformationTheory.Coding.symplecticPairing`, `InformationTheory.Coding.symplecticWeight`.
* `InformationTheory.Coding.symplecticReindex`, `InformationTheory.Coding.symplecticFourierAt`,
  `InformationTheory.Coding.symplecticFourierSet`.
* `InformationTheory.Coding.SymplecticStabilizerCode`,
  `InformationTheory.Coding.SymplecticStabilizerCode.stabilizerSubmodule`,
  `InformationTheory.Coding.SymplecticStabilizerCode.normalizerSubmodule`,
  `InformationTheory.Coding.SymplecticStabilizerCode.undetectableSet`,
  `InformationTheory.Coding.SymplecticStabilizerCode.minDistance`,
  `InformationTheory.Coding.SymplecticStabilizerCode.IsNonDegenerate`,
  `InformationTheory.Coding.IsLocalSymplecticEquiv`.
* `Matrix.sq_det_le_card_mul_sq_pow`, `Matrix.abs_det_le_pow_mul_pow`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace InformationTheory.Coding

/-! ### 1. Symplectic phase-space pairing and Pauli support weight -/

section PairingAndWeight

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]

/-- Standard symplectic bilinear pairing `(a₁ ⬝ᵥ b₂) - (b₁ ⬝ᵥ a₂)` on `(ι → R) × (ι → R)`. -/
def symplecticPairing (u v : (ι → R) × (ι → R)) : R :=
  u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1

/-- Definitional expansion of `InformationTheory.Coding.symplecticPairing`. -/
theorem symplecticPairing_def (u v : (ι → R) × (ι → R)) :
    symplecticPairing u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1 := by rfl

@[simp, grind =]
theorem symplecticPairing_mk (a₁ b₁ a₂ b₂ : ι → R) :
    symplecticPairing (a₁, b₁) (a₂, b₂) = a₁ ⬝ᵥ b₂ - b₁ ⬝ᵥ a₂ := by rfl

@[simp]
theorem symplecticPairing_zero_left (v : (ι → R) × (ι → R)) :
    symplecticPairing 0 v = 0 := by simp [symplecticPairing_def]

@[simp]
theorem symplecticPairing_zero_right (u : (ι → R) × (ι → R)) :
    symplecticPairing u 0 = 0 := by simp [symplecticPairing_def]

@[simp]
theorem symplecticPairing_self (u : (ι → R) × (ι → R)) :
    symplecticPairing u u = 0 := by
  rw [symplecticPairing_def, dotProduct_comm u.2 u.1, sub_self]

/-- Alternating skew-symmetry of `symplecticPairing`. -/
theorem symplecticPairing_swap (u v : (ι → R) × (ι → R)) :
    symplecticPairing v u = -symplecticPairing u v := by
  rw [symplecticPairing_def, symplecticPairing_def, dotProduct_comm v.1 u.2,
    dotProduct_comm v.2 u.1]
  ring

@[simp]
theorem symplecticPairing_add_left (u₁ u₂ v : (ι → R) × (ι → R)) :
    symplecticPairing (u₁ + u₂) v = symplecticPairing u₁ v + symplecticPairing u₂ v := by
  simp only [symplecticPairing_def, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

@[simp]
theorem symplecticPairing_add_right (u v₁ v₂ : (ι → R) × (ι → R)) :
    symplecticPairing u (v₁ + v₂) = symplecticPairing u v₁ + symplecticPairing u v₂ := by
  simp only [symplecticPairing_def, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

@[simp]
theorem symplecticPairing_neg_left (u v : (ι → R) × (ι → R)) :
    symplecticPairing (-u) v = -symplecticPairing u v := by
  simp only [symplecticPairing_def, Prod.fst_neg, Prod.snd_neg, neg_dotProduct]; ring

@[simp]
theorem symplecticPairing_neg_right (u v : (ι → R) × (ι → R)) :
    symplecticPairing u (-v) = -symplecticPairing u v := by
  simp only [symplecticPairing_def, Prod.fst_neg, Prod.snd_neg, dotProduct_neg]; ring

@[simp]
theorem symplecticPairing_sub_left (u₁ u₂ v : (ι → R) × (ι → R)) :
    symplecticPairing (u₁ - u₂) v = symplecticPairing u₁ v - symplecticPairing u₂ v := by
  rw [sub_eq_add_neg, symplecticPairing_add_left, symplecticPairing_neg_left, sub_eq_add_neg]

@[simp]
theorem symplecticPairing_sub_right (u v₁ v₂ : (ι → R) × (ι → R)) :
    symplecticPairing u (v₁ - v₂) = symplecticPairing u v₁ - symplecticPairing u v₂ := by
  rw [sub_eq_add_neg, symplecticPairing_add_right, symplecticPairing_neg_right, sub_eq_add_neg]

@[simp]
theorem symplecticPairing_smul_left (c : R) (u v : (ι → R) × (ι → R)) :
    symplecticPairing (c • u) v = c * symplecticPairing u v := by
  simp only [symplecticPairing_def, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

@[simp]
theorem symplecticPairing_smul_right (c : R) (u v : (ι → R) × (ι → R)) :
    symplecticPairing u (c • v) = c * symplecticPairing u v := by
  simp only [symplecticPairing_def, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
  ring

/-- Ring homomorphisms commute with `symplecticPairing`. -/
theorem symplecticPairing_map (f : R →+* S) (u v : (ι → R) × (ι → R)) :
    symplecticPairing (f ∘ u.1, f ∘ u.2) (f ∘ v.1, f ∘ v.2) = f (symplecticPairing u v) := by
  simp [symplecticPairing_def, dotProduct, map_sum, Function.comp_apply]

/-- Single-qudit Weyl--Heisenberg operators over `ZMod q` commute iff their two-coordinate
`symplecticPairing` on `Unit → ZMod q` vanishes. -/
theorem weylHeisenberg_commute_iff_symplecticPairing {q : ℕ} [NeZero q]
    (a₁ b₁ a₂ b₂ : ZMod q) :
    Commute (Matrix.weylHeisenberg a₁ b₁) (Matrix.weylHeisenberg a₂ b₂) ↔
      symplecticPairing (fun _ : Unit ↦ a₁, fun _ : Unit ↦ b₁)
        (fun _ : Unit ↦ a₂, fun _ : Unit ↦ b₂) = 0 := by
  rw [commute_iff_eq, Matrix.weylHeisenberg_mul_comm a₁ b₁ a₂ b₂]
  have hunit : Matrix.weylHeisenberg a₂ b₂ * Matrix.weylHeisenberg a₁ b₁ ≠ 0 := by
    intro hzero
    have h1 := Matrix.weylHeisenberg_mul_conjTranspose_self a₁ b₁
    have h2 := Matrix.weylHeisenberg_mul_conjTranspose_self a₂ b₂
    have hdet : (Matrix.weylHeisenberg a₂ b₂ * Matrix.weylHeisenberg a₁ b₁) *
        (Matrix.weylHeisenberg a₁ b₁)ᴴ * (Matrix.weylHeisenberg a₂ b₂)ᴴ = 1 := by
      rw [Matrix.mul_assoc (Matrix.weylHeisenberg a₂ b₂), h1, Matrix.mul_one, h2]
    rw [hzero, zero_mul, zero_mul] at hdet
    exact zero_ne_one hdet
  constructor
  · intro heq
    have hsmul : (WeylHeisenberg.rootOfUnity (a₂ * b₁ - a₁ * b₂) - 1) •
        (Matrix.weylHeisenberg a₂ b₂ * Matrix.weylHeisenberg a₁ b₁) = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    rcases smul_eq_zero.mp hsmul with hroot | hmat
    · have hroot1 : WeylHeisenberg.rootOfUnity (a₂ * b₁ - a₁ * b₂) = 1 := sub_eq_zero.mp hroot
      have hval : a₂ * b₁ - a₁ * b₂ = 0 := by
        by_contra hne
        rw [WeylHeisenberg.rootOfUnity_def] at hroot1
        rcases Complex.exp_eq_one_iff.mp hroot1 with ⟨k, hk⟩
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        have hk' : ((a₂ * b₁ - a₁ * b₂).val : ℂ) = (k : ℂ) * (q : ℂ) := by
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          apply mul_left_cancel₀ hpi
          calc (2 * Real.pi * Complex.I : ℂ) * ((a₂ * b₁ - a₁ * b₂).val : ℂ)
              = (2 * Real.pi * Complex.I * ((a₂ * b₁ - a₁ * b₂).val : ℂ) / (q : ℂ)) * (q : ℂ) := by
                field_simp [hqC]
            _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) * (q : ℂ) := by rw [hk]
            _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (q : ℂ)) := by ring
        have hkZ : ((a₂ * b₁ - a₁ * b₂).val : ℤ) = k * (q : ℤ) := by exact_mod_cast hk'
        have hlt := (a₂ * b₁ - a₁ * b₂).val_lt
        have hqpos : 0 < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        have hk0 : k = 0 := by nlinarith
        have h0 : (a₂ * b₁ - a₁ * b₂).val = 0 := by
          rw [hk0, zero_mul] at hkZ; exact_mod_cast hkZ
        exact hne ((ZMod.val_eq_zero _).mp h0)
      simp only [symplecticPairing_mk, dotProduct, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton]
      linear_combination -hval
    · exact False.elim (hunit hmat)
  · intro hpair
    simp only [symplecticPairing_mk, dotProduct, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton] at hpair
    have hdiff : a₂ * b₁ - a₁ * b₂ = 0 := by linear_combination -hpair
    rw [hdiff, WeylHeisenberg.rootOfUnity_zero, one_smul]

end PairingAndWeight

section SupportWeight

/-- Symplectic Pauli support weight `|{i : ι | u.1 i ≠ 0 ∨ u.2 i ≠ 0}|` of a register pair. -/
noncomputable def symplecticWeight {α β ι : Type*} [Zero α] [Zero β]
    (u : (ι → α) × (ι → β)) : ℕ :=
  Set.ncard {i : ι | u.1 i ≠ 0 ∨ u.2 i ≠ 0}

/-- Definitional expansion of `InformationTheory.Coding.symplecticWeight`. -/
theorem symplecticWeight_def {α β ι : Type*} [Zero α] [Zero β]
    (u : (ι → α) × (ι → β)) :
    symplecticWeight u = Set.ncard {i : ι | u.1 i ≠ 0 ∨ u.2 i ≠ 0} := by rfl

@[simp]
theorem symplecticWeight_zero {α β ι : Type*} [Zero α] [Zero β] :
    symplecticWeight ((0 : ι → α), (0 : ι → β)) = 0 := by simp [symplecticWeight_def]

@[simp]
theorem symplecticWeight_eq_zero_iff {α β ι : Type*} [Zero α] [Zero β] [Finite ι]
    (u : (ι → α) × (ι → β)) :
    symplecticWeight u = 0 ↔ u = 0 := by
  rw [symplecticWeight_def, Set.ncard_eq_zero]
  constructor
  · intro h
    ext i <;>
    · have hi : i ∉ {j : ι | u.1 j ≠ 0 ∨ u.2 j ≠ 0} := by simp [h]
      simp only [Set.mem_ofPred_eq, not_or, not_not] at hi
      first | exact hi.1 | exact hi.2
  · rintro rfl; simp

/-- `symplecticWeight u` is positive iff `u ≠ 0`. -/
theorem symplecticWeight_pos_iff {α β ι : Type*} [Zero α] [Zero β] [Finite ι]
    (u : (ι → α) × (ι → β)) :
    0 < symplecticWeight u ↔ u ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, symplecticWeight_eq_zero_iff]

@[simp]
theorem symplecticWeight_neg {α β ι : Type*} [AddGroup α] [AddGroup β]
    (u : (ι → α) × (ι → β)) :
    symplecticWeight (-u) = symplecticWeight u := by simp [symplecticWeight_def]

/-- Scalar multiplication never increases `symplecticWeight`. -/
theorem symplecticWeight_smul_le {R M₁ M₂ ι : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [Module R M₁] [Module R M₂] [Finite ι] (c : R)
    (u : (ι → M₁) × (ι → M₂)) :
    symplecticWeight (c • u.1, c • u.2) ≤ symplecticWeight u := by
  rw [symplecticWeight_def, symplecticWeight_def]
  refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)
  simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hi ⊢
  rcases hi with h1 | h2
  · left; intro hu; exact h1 (by simp [hu])
  · right; intro hu; exact h2 (by simp [hu])

/-- `symplecticWeight u` is bounded above by the number of registers `Fintype.card ι`. -/
theorem symplecticWeight_le_card {α β ι : Type*} [Zero α] [Zero β] [Fintype ι]
    (u : (ι → α) × (ι → β)) :
    symplecticWeight u ≤ Fintype.card ι := by
  rw [symplecticWeight_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

end SupportWeight

/-! ### 2. Local symplectic equivalences (coordinate permutations and Fourier gates) -/

section LocalSymplecticDefs

/-- Coordinate reindexing equivalence on `(ι → R) × (ι → R)` along `σ : ι₁ ≃ ι₂`. -/
def symplecticReindex (R : Type*) [CommRing R] {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) :
    ((ι₁ → R) × (ι₁ → R)) ≃ₗ[R] ((ι₂ → R) × (ι₂ → R)) where
  toFun u := (u.1 ∘ σ.symm, u.2 ∘ σ.symm)
  invFun v := (v.1 ∘ σ, v.2 ∘ σ)
  map_add' _ _ := by ext i <;> rfl
  map_smul' _ _ := by ext i <;> rfl
  left_inv _ := by ext i <;> simp
  right_inv _ := by ext i <;> simp

/-- Subset-indexed single-register symplectic Fourier transformation swapping `(a_i, b_i)` to
`(b_i, -a_i)` for `i ∈ S` and fixing `i ∉ S`. -/
noncomputable def symplecticFourierSet (R : Type*) [CommRing R] {ι : Type*} (S : Set ι) :
    ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R)) := by
  classical
  exact
    { toFun := fun u ↦
        (fun i ↦ if i ∈ S then u.2 i else u.1 i,
         fun i ↦ if i ∈ S then -u.1 i else u.2 i)
      invFun := fun v ↦
        (fun i ↦ if i ∈ S then -v.2 i else v.1 i,
         fun i ↦ if i ∈ S then v.1 i else v.2 i)
      map_add' := fun u v ↦ by ext i <;> by_cases hi : i ∈ S <;> simp [hi, add_comm]
      map_smul' := fun c u ↦ by ext i <;> by_cases hi : i ∈ S <;> simp [hi]
      left_inv := fun u ↦ by ext i <;> by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun v ↦ by ext i <;> by_cases hi : i ∈ S <;> simp [hi] }

/-- Single-coordinate symplectic Fourier transformation at `j : ι`. -/
noncomputable def symplecticFourierAt (R : Type*) [CommRing R] {ι : Type*} (j : ι) :
    ((ι → R) × (ι → R)) ≃ₗ[R] ((ι → R) × (ι → R)) :=
  symplecticFourierSet R {j}

/-- Definitional expansion of `InformationTheory.Coding.symplecticFourierAt`. -/
theorem symplecticFourierAt_def (R : Type*) [CommRing R] {ι : Type*} (j : ι) :
    symplecticFourierAt R j = symplecticFourierSet R {j} := by rfl

end LocalSymplecticDefs

section LocalSymplectic

variable {R : Type*} [CommRing R]

@[simp]
theorem symplecticReindex_apply {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) (u : (ι₁ → R) × (ι₁ → R)) :
    symplecticReindex R σ u = (u.1 ∘ σ.symm, u.2 ∘ σ.symm) := by rfl

@[simp]
theorem symplecticReindex_symm {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) :
    (symplecticReindex R σ).symm = symplecticReindex R σ.symm := by rfl

/-- Coordinate reindexing preserves `symplecticPairing`. -/
theorem symplecticPairing_symplecticReindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (σ : ι₁ ≃ ι₂) (u v : (ι₁ → R) × (ι₁ → R)) :
    symplecticPairing (symplecticReindex R σ u) (symplecticReindex R σ v) =
      symplecticPairing u v := by
  simp only [symplecticPairing_def, symplecticReindex_apply, dotProduct, Function.comp_apply]
  congr 1
  · exact Equiv.sum_comp σ.symm fun i ↦ u.1 i * v.2 i
  · exact Equiv.sum_comp σ.symm fun i ↦ u.2 i * v.1 i

/-- Coordinate reindexing preserves `symplecticWeight`. -/
theorem symplecticWeight_symplecticReindex {ι₁ ι₂ : Type*}
    (σ : ι₁ ≃ ι₂) (u : (ι₁ → R) × (ι₁ → R)) :
    symplecticWeight (symplecticReindex R σ u) = symplecticWeight u := by
  have himg : {j : ι₂ | (u.1 ∘ σ.symm) j ≠ 0 ∨ (u.2 ∘ σ.symm) j ≠ 0} =
      σ '' {i : ι₁ | u.1 i ≠ 0 ∨ u.2 i ≠ 0} := by
    ext j
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_image]
    exact ⟨fun h ↦ ⟨σ.symm j, h, σ.apply_symm_apply j⟩, by rintro ⟨i, hi, rfl⟩; simpa using hi⟩
  rw [symplecticWeight_def, symplecticWeight_def, symplecticReindex_apply, himg,
    Set.ncard_image_of_injective _ σ.injective]

/-- First component of `symplecticFourierSet R S u` at `i ∈ S`. -/
theorem symplecticFourierSet_fst_of_mem {ι : Type*} {S : Set ι} {i : ι} (hi : i ∈ S)
    (u : (ι → R) × (ι → R)) :
    (symplecticFourierSet R S u).1 i = u.2 i := by
  classical simp [symplecticFourierSet, hi]

/-- First component of `symplecticFourierSet R S u` at `i ∉ S`. -/
theorem symplecticFourierSet_fst_of_notMem {ι : Type*} {S : Set ι} {i : ι} (hi : i ∉ S)
    (u : (ι → R) × (ι → R)) :
    (symplecticFourierSet R S u).1 i = u.1 i := by
  classical simp [symplecticFourierSet, hi]

/-- Second component of `symplecticFourierSet R S u` at `i ∈ S`. -/
theorem symplecticFourierSet_snd_of_mem {ι : Type*} {S : Set ι} {i : ι} (hi : i ∈ S)
    (u : (ι → R) × (ι → R)) :
    (symplecticFourierSet R S u).2 i = -u.1 i := by
  classical simp [symplecticFourierSet, hi]

/-- Second component of `symplecticFourierSet R S u` at `i ∉ S`. -/
theorem symplecticFourierSet_snd_of_notMem {ι : Type*} {S : Set ι} {i : ι} (hi : i ∉ S)
    (u : (ι → R) × (ι → R)) :
    (symplecticFourierSet R S u).2 i = u.2 i := by
  classical simp [symplecticFourierSet, hi]

/-- Subset-indexed symplectic Fourier transformations preserve `symplecticPairing`. -/
theorem symplecticPairing_symplecticFourierSet {ι : Type*} [Fintype ι] (S : Set ι)
    (u v : (ι → R) × (ι → R)) :
    symplecticPairing (symplecticFourierSet R S u) (symplecticFourierSet R S v) =
      symplecticPairing u v := by
  simp only [symplecticPairing_def, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [symplecticFourierSet_fst_of_mem hi, symplecticFourierSet_snd_of_mem hi,
      symplecticFourierSet_fst_of_mem hi, symplecticFourierSet_snd_of_mem hi]
    ring
  · rw [symplecticFourierSet_fst_of_notMem hi, symplecticFourierSet_snd_of_notMem hi,
      symplecticFourierSet_fst_of_notMem hi, symplecticFourierSet_snd_of_notMem hi]

/-- Subset-indexed symplectic Fourier transformations preserve `symplecticWeight`. -/
theorem symplecticWeight_symplecticFourierSet {ι : Type*} (S : Set ι)
    (u : (ι → R) × (ι → R)) :
    symplecticWeight (symplecticFourierSet R S u) = symplecticWeight u := by
  rw [symplecticWeight_def, symplecticWeight_def]
  congr 1
  ext i
  by_cases hi : i ∈ S
  · simp [symplecticFourierSet_fst_of_mem hi, symplecticFourierSet_snd_of_mem hi, or_comm]
  · simp [symplecticFourierSet_fst_of_notMem hi, symplecticFourierSet_snd_of_notMem hi]

end LocalSymplectic

/-! ### 3. Symplectic stabilizer codes, syndromes, minimum distance, and equivalence -/

/-- A symplectic stabilizer code over a commutative ring `R` with generator index `m` and
register index `ι`, specified by generator blocks `(xMat, zMat)` satisfying isotropic
commutativity `xMat * zMatᵀ - zMat * xMatᵀ = 0`. -/
@[ext]
structure SymplecticStabilizerCode (R m ι : Type*) [CommRing R] [Fintype m] [Fintype ι] where
  /-- The `X`-exponent block of the stabilizer generator matrix. -/
  xMat : Matrix m ι R
  /-- The `Z`-exponent block of the stabilizer generator matrix. -/
  zMat : Matrix m ι R
  /-- Pairwise symplectic orthogonality of all generator rows. -/
  isotropic : xMat * zMatᵀ - zMat * xMatᵀ = 0

namespace SymplecticStabilizerCode

section Ring

variable {R S m ι : Type*} [CommRing R] [CommRing S] [Fintype m] [Fintype ι]

/-- The `i`-th generator row `(xMat i, zMat i)` of a symplectic stabilizer code. -/
def row (C : SymplecticStabilizerCode R m ι) (i : m) : (ι → R) × (ι → R) :=
  (C.xMat i, C.zMat i)

/-- Definitional expansion of `SymplecticStabilizerCode.row`. -/
theorem row_def (C : SymplecticStabilizerCode R m ι) (i : m) :
    C.row i = (C.xMat i, C.zMat i) := by rfl

@[simp]
theorem row_fst (C : SymplecticStabilizerCode R m ι) (i : m) : (C.row i).1 = C.xMat i := by rfl

@[simp]
theorem row_snd (C : SymplecticStabilizerCode R m ι) (i : m) : (C.row i).2 = C.zMat i := by rfl

/-- Every pair of generator rows has zero symplectic pairing. -/
@[simp]
theorem symplecticPairing_row_row (C : SymplecticStabilizerCode R m ι) (i j : m) :
    symplecticPairing (C.row i) (C.row j) = 0 := by
  have h := congr_fun (congr_fun C.isotropic i) j
  simpa [symplecticPairing_def, row_def, Matrix.mul_apply, dotProduct] using h

/-- Construct a `SymplecticStabilizerCode` from pairwise vanishing `symplecticPairing` of rows. -/
def ofRowPairingZero (xMat zMat : Matrix m ι R)
    (h : ∀ i j : m, symplecticPairing (xMat i, zMat i) (xMat j, zMat j) = 0) :
    SymplecticStabilizerCode R m ι where
  xMat := xMat
  zMat := zMat
  isotropic := by
    ext i j
    simpa [symplecticPairing_def, Matrix.mul_apply, dotProduct] using h i j

/-- Base change of a `SymplecticStabilizerCode` along any ring homomorphism `f : R →+* S`. -/
def mapRingHom (C : SymplecticStabilizerCode R m ι) (f : R →+* S) :
    SymplecticStabilizerCode S m ι where
  xMat := C.xMat.map f
  zMat := C.zMat.map f
  isotropic := by
    ext i j
    have h := congr_fun (congr_fun C.isotropic i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.zero_apply, ← map_mul, ← map_sum, ← map_sub, h, map_zero]

@[simp]
theorem mapRingHom_xMat (C : SymplecticStabilizerCode R m ι) (f : R →+* S) :
    (C.mapRingHom f).xMat = C.xMat.map f := by rfl

@[simp]
theorem mapRingHom_zMat (C : SymplecticStabilizerCode R m ι) (f : R →+* S) :
    (C.mapRingHom f).zMat = C.zMat.map f := by rfl

/-- Linear map sending generator coefficients `c : m → R` to `(c ᵥ* xMat, c ᵥ* zMat)`. -/
def rowSpanMap (C : SymplecticStabilizerCode R m ι) :
    (m → R) →ₗ[R] ((ι → R) × (ι → R)) where
  toFun c := (c ᵥ* C.xMat, c ᵥ* C.zMat)
  map_add' c₁ c₂ := by simp [Matrix.add_vecMul]
  map_smul' r c := by simp [Matrix.smul_vecMul]

@[simp]
theorem rowSpanMap_apply (C : SymplecticStabilizerCode R m ι) (c : m → R) :
    C.rowSpanMap c = (c ᵥ* C.xMat, c ᵥ* C.zMat) := by rfl

/-- The `R`-submodule of `(ι → R) × (ι → R)` spanned by the stabilizer generator rows. -/
def stabilizerSubmodule (C : SymplecticStabilizerCode R m ι) :
    Submodule R ((ι → R) × (ι → R)) :=
  LinearMap.range C.rowSpanMap

/-- Definitional expansion of `SymplecticStabilizerCode.stabilizerSubmodule`. -/
theorem stabilizerSubmodule_def (C : SymplecticStabilizerCode R m ι) :
    C.stabilizerSubmodule = LinearMap.range C.rowSpanMap := by rfl

@[simp, grind =]
theorem mem_stabilizerSubmodule_iff (C : SymplecticStabilizerCode R m ι)
    {u : (ι → R) × (ι → R)} :
    u ∈ C.stabilizerSubmodule ↔ ∃ c : m → R, (c ᵥ* C.xMat, c ᵥ* C.zMat) = u := by
  rw [stabilizerSubmodule_def, LinearMap.mem_range]
  simp

/-- Each generator row belongs to `C.stabilizerSubmodule`. -/
theorem row_mem_stabilizerSubmodule (C : SymplecticStabilizerCode R m ι) (i : m) :
    C.row i ∈ C.stabilizerSubmodule := by
  classical
  rw [mem_stabilizerSubmodule_iff]
  refine ⟨Pi.single i 1, ?_⟩
  ext k <;> simp [row_def, Matrix.vecMul]

/-- Syndrome linear map `u ↦ (i ↦ symplecticPairing (C.row i) u) = xMat *ᵥ u.2 - zMat *ᵥ u.1`. -/
def syndromeMap (C : SymplecticStabilizerCode R m ι) :
    ((ι → R) × (ι → R)) →ₗ[R] (m → R) where
  toFun u := C.xMat *ᵥ u.2 - C.zMat *ᵥ u.1
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]
    ext i; simp; ring
  map_smul' r u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply]
    ext i; simp [mul_sub]

/-- Definitional expansion of `SymplecticStabilizerCode.syndromeMap`. -/
theorem syndromeMap_apply (C : SymplecticStabilizerCode R m ι) (u : (ι → R) × (ι → R)) :
    C.syndromeMap u = C.xMat *ᵥ u.2 - C.zMat *ᵥ u.1 := by rfl

@[simp]
theorem syndromeMap_apply_coord (C : SymplecticStabilizerCode R m ι)
    (u : (ι → R) × (ι → R)) (i : m) :
    C.syndromeMap u i = symplecticPairing (C.row i) u := by
  simp [syndromeMap_apply, symplecticPairing_def, Matrix.mulVec, row_def]

/-- The symplectic commutant (normalizer) submodule `{u | C.syndromeMap u = 0}`. -/
def normalizerSubmodule (C : SymplecticStabilizerCode R m ι) :
    Submodule R ((ι → R) × (ι → R)) :=
  LinearMap.ker C.syndromeMap

/-- Definitional expansion of `SymplecticStabilizerCode.normalizerSubmodule`. -/
theorem normalizerSubmodule_def (C : SymplecticStabilizerCode R m ι) :
    C.normalizerSubmodule = LinearMap.ker C.syndromeMap := by rfl

@[simp, grind =]
theorem mem_normalizerSubmodule_iff (C : SymplecticStabilizerCode R m ι)
    {u : (ι → R) × (ι → R)} :
    u ∈ C.normalizerSubmodule ↔ ∀ i : m, symplecticPairing (C.row i) u = 0 := by
  rw [normalizerSubmodule_def, LinearMap.mem_ker, funext_iff]
  simp

private theorem rowSpan_eq_sum_rows (C : SymplecticStabilizerCode R m ι) (c : m → R) :
    (c ᵥ* C.xMat, c ᵥ* C.zMat) = ∑ j : m, c j • C.row j := by
  ext k <;> simp [Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, row_def]

/-- Every element of `C.stabilizerSubmodule` commutes symplectically with all generator rows. -/
theorem stabilizerSubmodule_le_normalizerSubmodule (C : SymplecticStabilizerCode R m ι) :
    C.stabilizerSubmodule ≤ C.normalizerSubmodule := by
  intro u hu
  rcases (mem_stabilizerSubmodule_iff C).mp hu with ⟨c, rfl⟩
  rw [mem_normalizerSubmodule_iff, rowSpan_eq_sum_rows]
  intro i
  classical
  have hmap : ∀ s : Finset m, symplecticPairing (C.row i) (∑ j ∈ s, c j • C.row j) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, symplecticPairing_add_right, symplecticPairing_smul_right,
          symplecticPairing_row_row, mul_zero, zero_add, ih]
  exact hmap Finset.univ

/-- Symplectic pairing vanishes between any member of `stabilizerSubmodule` and any member of
`normalizerSubmodule`. -/
theorem symplecticPairing_eq_zero_of_mem_stabilizer_of_mem_normalizer
    (C : SymplecticStabilizerCode R m ι) {s u : (ι → R) × (ι → R)}
    (hs : s ∈ C.stabilizerSubmodule) (hu : u ∈ C.normalizerSubmodule) :
    symplecticPairing s u = 0 := by
  rcases (mem_stabilizerSubmodule_iff C).mp hs with ⟨c, rfl⟩
  rw [mem_normalizerSubmodule_iff] at hu
  rw [rowSpan_eq_sum_rows]
  classical
  have hfin : ∀ t : Finset m, symplecticPairing (∑ j ∈ t, c j • C.row j) u = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha, symplecticPairing_add_left, symplecticPairing_smul_left,
          hu a, mul_zero, zero_add, ih]
  exact hfin Finset.univ

/-- Set of undetectable errors `normalizerSubmodule \ stabilizerSubmodule`. -/
def undetectableSet (C : SymplecticStabilizerCode R m ι) : Set ((ι → R) × (ι → R)) :=
  (C.normalizerSubmodule : Set ((ι → R) × (ι → R))) \ C.stabilizerSubmodule

/-- Definitional expansion of `SymplecticStabilizerCode.undetectableSet`. -/
theorem undetectableSet_def (C : SymplecticStabilizerCode R m ι) :
    C.undetectableSet = (C.normalizerSubmodule : Set _) \ C.stabilizerSubmodule := by rfl

@[simp, grind =]
theorem mem_undetectableSet_iff (C : SymplecticStabilizerCode R m ι)
    {u : (ι → R) × (ι → R)} :
    u ∈ C.undetectableSet ↔ u ∈ C.normalizerSubmodule ∧ u ∉ C.stabilizerSubmodule := by
  rw [undetectableSet_def]; rfl

/-- Minimum distance of a symplectic stabilizer code, defined as the infimum of `symplecticWeight`
over `undetectableSet` (taking value `0` when `undetectableSet = ∅`). -/
noncomputable def minDistance (C : SymplecticStabilizerCode R m ι) : ℕ :=
  sInf (symplecticWeight '' C.undetectableSet)

/-- Definitional expansion of `SymplecticStabilizerCode.minDistance`. -/
theorem minDistance_def (C : SymplecticStabilizerCode R m ι) :
    C.minDistance = sInf (symplecticWeight '' C.undetectableSet) := by rfl

/-- Every undetectable error has `symplecticWeight` at least `C.minDistance`. -/
theorem minDistance_le_of_mem_undetectableSet (C : SymplecticStabilizerCode R m ι)
    {u : (ι → R) × (ι → R)} (hu : u ∈ C.undetectableSet) :
    C.minDistance ≤ symplecticWeight u := by
  rw [minDistance_def]
  exact Nat.sInf_le ⟨u, hu, rfl⟩

/-- When `C.undetectableSet` is nonempty, an undetectable error attains `C.minDistance`. -/
theorem exists_mem_undetectableSet_symplecticWeight_eq (C : SymplecticStabilizerCode R m ι)
    (hne : C.undetectableSet.Nonempty) :
    ∃ u ∈ C.undetectableSet, symplecticWeight u = C.minDistance := by
  rw [minDistance_def]
  exact (Set.mem_image _ _ _).mp (Nat.sInf_mem (hne.image symplecticWeight))

/-- Lower-bound characterization of `C.minDistance` when `C.undetectableSet` is nonempty. -/
theorem le_minDistance_iff (C : SymplecticStabilizerCode R m ι)
    (hne : C.undetectableSet.Nonempty) {d : ℕ} :
    d ≤ C.minDistance ↔ ∀ u ∈ C.undetectableSet, d ≤ symplecticWeight u := by
  constructor
  · intro hd u hu; exact hd.trans (C.minDistance_le_of_mem_undetectableSet hu)
  · intro h
    rcases C.exists_mem_undetectableSet_symplecticWeight_eq hne with ⟨u, hu, hwt⟩
    rw [← hwt]; exact h u hu

/-- `C.minDistance` is strictly positive whenever `C.undetectableSet` is nonempty. -/
theorem minDistance_pos (C : SymplecticStabilizerCode R m ι)
    (hne : C.undetectableSet.Nonempty) :
    0 < C.minDistance := by
  rcases C.exists_mem_undetectableSet_symplecticWeight_eq hne with ⟨u, hu, hwt⟩
  rw [← hwt, symplecticWeight_pos_iff]
  intro h0
  rw [h0, mem_undetectableSet_iff] at hu
  exact hu.2 C.stabilizerSubmodule.zero_mem

/-- A symplectic stabilizer code is non-degenerate if every nonzero element of its normalizer
(including nonzero stabilizers) has symplectic weight at least `C.minDistance`. -/
def IsNonDegenerate (C : SymplecticStabilizerCode R m ι) : Prop :=
  ∀ u ∈ C.normalizerSubmodule, u ≠ 0 → C.minDistance ≤ symplecticWeight u

/-- Definitional expansion of `SymplecticStabilizerCode.IsNonDegenerate`. -/
theorem isNonDegenerate_def (C : SymplecticStabilizerCode R m ι) :
    C.IsNonDegenerate ↔
      ∀ u ∈ C.normalizerSubmodule, u ≠ 0 → C.minDistance ≤ symplecticWeight u := by rfl

end Ring

end SymplecticStabilizerCode

/-! ### 4. Local symplectic equivalence of stabilizer codes -/

section Equivalence

variable {R : Type*} [CommRing R]

/-- Two symplectic stabilizer codes over `R` are locally symplectically equivalent if there exist
a register bijection `σ : ι₁ ≃ ι₂` and a subset `S : Set ι₂` of Fourier-transformed registers
carrying `C₁.stabilizerSubmodule` onto `C₂.stabilizerSubmodule`. -/
def IsLocalSymplecticEquiv {m₁ m₂ ι₁ ι₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype ι₁] [Fintype ι₂] (C₁ : SymplecticStabilizerCode R m₁ ι₁)
    (C₂ : SymplecticStabilizerCode R m₂ ι₂) : Prop :=
  ∃ (σ : ι₁ ≃ ι₂) (S : Set ι₂),
    C₁.stabilizerSubmodule.map
      ((symplecticFourierSet R S).toLinearMap.comp (symplecticReindex R σ).toLinearMap) =
        C₂.stabilizerSubmodule

/-- Definitional expansion of `InformationTheory.Coding.IsLocalSymplecticEquiv`. -/
theorem isLocalSymplecticEquiv_def {m₁ m₂ ι₁ ι₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype ι₁] [Fintype ι₂] (C₁ : SymplecticStabilizerCode R m₁ ι₁)
    (C₂ : SymplecticStabilizerCode R m₂ ι₂) :
    IsLocalSymplecticEquiv C₁ C₂ ↔
      ∃ (σ : ι₁ ≃ ι₂) (S : Set ι₂),
        C₁.stabilizerSubmodule.map
          ((symplecticFourierSet R S).toLinearMap.comp (symplecticReindex R σ).toLinearMap) =
            C₂.stabilizerSubmodule := by rfl

namespace IsLocalSymplecticEquiv

/-- Reflexivity of `IsLocalSymplecticEquiv`. -/
theorem refl {m ι : Type*} [Fintype m] [Fintype ι] (C : SymplecticStabilizerCode R m ι) :
    IsLocalSymplecticEquiv C C := by
  refine ⟨Equiv.refl ι, ∅, ?_⟩
  have hid : (symplecticFourierSet R (∅ : Set ι)).toLinearMap.comp
      (symplecticReindex R (Equiv.refl ι)).toLinearMap = LinearMap.id := by
    ext u i <;> simp [symplecticFourierSet_fst_of_notMem, symplecticFourierSet_snd_of_notMem]
  rw [hid, Submodule.map_id]

private theorem normalizer_eq_stabilizer_ortho {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode R m ι) (u : (ι → R) × (ι → R)) :
    u ∈ C.normalizerSubmodule ↔ ∀ s ∈ C.stabilizerSubmodule, symplecticPairing s u = 0 := by
  refine ⟨fun hu s hs ↦ C.symplecticPairing_eq_zero_of_mem_stabilizer_of_mem_normalizer hs hu,
    fun h ↦ ?_⟩
  rw [SymplecticStabilizerCode.mem_normalizerSubmodule_iff]
  exact fun i ↦ h (C.row i) (C.row_mem_stabilizerSubmodule i)

private theorem exists_equiv_transfer {m₁ m₂ ι₁ ι₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype ι₁] [Fintype ι₂] {C₁ : SymplecticStabilizerCode R m₁ ι₁}
    {C₂ : SymplecticStabilizerCode R m₂ ι₂} (h : IsLocalSymplecticEquiv C₁ C₂) :
    ∃ Φ : ((ι₁ → R) × (ι₁ → R)) ≃ₗ[R] ((ι₂ → R) × (ι₂ → R)),
      (∀ u, symplecticWeight (Φ u) = symplecticWeight u) ∧
      (∀ u, Φ u ∈ C₂.stabilizerSubmodule ↔ u ∈ C₁.stabilizerSubmodule) ∧
      (∀ u, Φ u ∈ C₂.normalizerSubmodule ↔ u ∈ C₁.normalizerSubmodule) := by
  rcases h with ⟨σ, S, hmap⟩
  let Φ : ((ι₁ → R) × (ι₁ → R)) ≃ₗ[R] ((ι₂ → R) × (ι₂ → R)) :=
    (symplecticReindex R σ).trans (symplecticFourierSet R S)
  have hpair : ∀ u v, symplecticPairing (Φ u) (Φ v) = symplecticPairing u v := fun u v ↦ by
    change symplecticPairing (symplecticFourierSet R S (symplecticReindex R σ u))
        (symplecticFourierSet R S (symplecticReindex R σ v)) = symplecticPairing u v
    rw [symplecticPairing_symplecticFourierSet, symplecticPairing_symplecticReindex]
  have hwt : ∀ u, symplecticWeight (Φ u) = symplecticWeight u := fun u ↦ by
    change symplecticWeight (symplecticFourierSet R S (symplecticReindex R σ u)) =
      symplecticWeight u
    rw [symplecticWeight_symplecticFourierSet, symplecticWeight_symplecticReindex]
  have hstab : ∀ u, Φ u ∈ C₂.stabilizerSubmodule ↔ u ∈ C₁.stabilizerSubmodule := fun u ↦ by
    rw [← hmap]
    exact ⟨fun ⟨v, hv, heq⟩ ↦ by rwa [← Φ.injective heq], fun hu ↦ ⟨u, hu, rfl⟩⟩
  have hnorm : ∀ u, Φ u ∈ C₂.normalizerSubmodule ↔ u ∈ C₁.normalizerSubmodule := fun u ↦ by
    rw [normalizer_eq_stabilizer_ortho, normalizer_eq_stabilizer_ortho]
    refine ⟨fun h2 s hs ↦ ?_, fun h1 s' hs' ↦ ?_⟩
    · rw [← hpair s u]; exact h2 (Φ s) ((hstab s).mpr hs)
    · have hs : Φ.symm s' ∈ C₁.stabilizerSubmodule := (hstab _).mp (by simpa using hs')
      have hp := hpair (Φ.symm s') u
      rw [Φ.apply_symm_apply] at hp
      rw [hp]; exact h1 (Φ.symm s') hs
  exact ⟨Φ, hwt, hstab, hnorm⟩

/-- Local symplectic equivalence preserves `minDistance`. -/
theorem minDistance_eq {m₁ m₂ ι₁ ι₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype ι₁] [Fintype ι₂] {C₁ : SymplecticStabilizerCode R m₁ ι₁}
    {C₂ : SymplecticStabilizerCode R m₂ ι₂} (h : IsLocalSymplecticEquiv C₁ C₂) :
    C₁.minDistance = C₂.minDistance := by
  rcases exists_equiv_transfer h with ⟨Φ, hwt, hstab, hnorm⟩
  have himg : symplecticWeight '' C₁.undetectableSet = symplecticWeight '' C₂.undetectableSet := by
    ext w
    simp only [Set.mem_image, SymplecticStabilizerCode.mem_undetectableSet_iff]
    constructor
    · rintro ⟨u, ⟨hun, hus⟩, rfl⟩
      exact ⟨Φ u, ⟨(hnorm u).mpr hun, mt (hstab u).mp hus⟩, hwt u⟩
    · rintro ⟨v, ⟨hvn, hvs⟩, rfl⟩
      refine ⟨Φ.symm v, ⟨(hnorm _).mp (by simpa using hvn),
        mt (hstab _).mpr (by simpa using hvs)⟩, ?_⟩
      have hw := hwt (Φ.symm v)
      rw [Φ.apply_symm_apply] at hw
      exact hw.symm
  rw [SymplecticStabilizerCode.minDistance_def, SymplecticStabilizerCode.minDistance_def, himg]

/-- Local symplectic equivalence preserves `IsNonDegenerate`. -/
theorem isNonDegenerate_iff {m₁ m₂ ι₁ ι₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype ι₁] [Fintype ι₂] {C₁ : SymplecticStabilizerCode R m₁ ι₁}
    {C₂ : SymplecticStabilizerCode R m₂ ι₂} (h : IsLocalSymplecticEquiv C₁ C₂) :
    C₁.IsNonDegenerate ↔ C₂.IsNonDegenerate := by
  have hd := h.minDistance_eq
  rcases exists_equiv_transfer h with ⟨Φ, hwt, _, hnorm⟩
  simp only [SymplecticStabilizerCode.isNonDegenerate_def, ← hd]
  constructor
  · intro h1 v hv hv0
    have hu : Φ.symm v ∈ C₁.normalizerSubmodule := (hnorm _).mp (by simpa using hv)
    have hu0 : Φ.symm v ≠ 0 := by simpa using hv0
    have hw := hwt (Φ.symm v)
    rw [Φ.apply_symm_apply] at hw
    rw [hw]
    exact h1 (Φ.symm v) hu hu0
  · intro h2 u hu hu0
    rw [← hwt u]
    exact h2 (Φ u) ((hnorm u).mpr hu) (by simpa using hu0)

end IsLocalSymplecticEquiv

end Equivalence

/-! ### 5. Concrete non-degenerate benchmark witnesses -/

section Benchmarks

/-- Two-register local-dimension-invariant Bell stabilizer code `⟨X₁ X₂⁻¹, Z₁ Z₂⟩` over `ℤ`. -/
def bellStabilizerCode : SymplecticStabilizerCode ℤ (Fin 2) (Fin 2) where
  xMat := Matrix.of ![![1, -1], ![0, 0]]
  zMat := Matrix.of ![![0, 0], ![1, 1]]
  isotropic := by
    ext i j; fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem bellStabilizerCode_xMat :
    bellStabilizerCode.xMat = Matrix.of ![![1, -1], ![0, 0]] := by rfl

@[simp]
theorem bellStabilizerCode_zMat :
    bellStabilizerCode.zMat = Matrix.of ![![0, 0], ![1, 1]] := by rfl

/-- Two-register `[[2, 1, 1]]_2` single-generator stabilizer code `⟨X₁ X₂⟩` over `ZMod 2`. -/
def twoRegisterRepetitionCode : SymplecticStabilizerCode (ZMod 2) (Fin 1) (Fin 2) where
  xMat := Matrix.of ![![1, 1]]
  zMat := Matrix.of ![![0, 0]]
  isotropic := by
    ext i j; fin_cases i; fin_cases j; decide

@[simp]
theorem twoRegisterRepetitionCode_xMat :
    twoRegisterRepetitionCode.xMat = Matrix.of ![![1, 1]] := by rfl

@[simp]
theorem twoRegisterRepetitionCode_zMat :
    twoRegisterRepetitionCode.zMat = Matrix.of ![![0, 0]] := by rfl

/-- `twoRegisterRepetitionCode` has exact minimum distance `1`, witnessed by the single-qubit
operator `X₁ = (1, 0 | 0, 0)`. -/
theorem minDistance_twoRegisterRepetitionCode :
    twoRegisterRepetitionCode.minDistance = 1 := by
  let u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) := (![1, 0], ![0, 0])
  have hu : u ∈ twoRegisterRepetitionCode.undetectableSet := by
    rw [SymplecticStabilizerCode.mem_undetectableSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SymplecticStabilizerCode.mem_normalizerSubmodule_iff]
      intro i; fin_cases i
      simp [SymplecticStabilizerCode.row_def, twoRegisterRepetitionCode, symplecticPairing_def,
        dotProduct, u]
    · rw [SymplecticStabilizerCode.mem_stabilizerSubmodule_iff]
      rintro ⟨c, hc⟩
      have h0 : c 0 = 1 := by
        simpa [twoRegisterRepetitionCode, Matrix.vecMul, dotProduct, u] using
          congr_fun (Prod.mk.inj hc).1 0
      have h1 : c 0 = 0 := by
        simpa [twoRegisterRepetitionCode, Matrix.vecMul, dotProduct, u] using
          congr_fun (Prod.mk.inj hc).1 1
      rw [h0] at h1
      exact one_ne_zero h1
  have hwt : symplecticWeight u = 1 := by
    have hset : {i : Fin 2 | u.1 i ≠ 0 ∨ u.2 i ≠ 0} = {(0 : Fin 2)} := by
      ext i; fin_cases i <;> decide
    rw [symplecticWeight_def, hset, Set.ncard_singleton]
  have hle : twoRegisterRepetitionCode.minDistance ≤ 1 := by
    simpa [hwt] using twoRegisterRepetitionCode.minDistance_le_of_mem_undetectableSet hu
  have hpos : 0 < twoRegisterRepetitionCode.minDistance :=
    twoRegisterRepetitionCode.minDistance_pos ⟨u, hu⟩
  omega

end Benchmarks

end InformationTheory.Coding

/-! ### 6. Entrywise Hadamard determinant bounds -/

namespace Matrix

/-- For any real square matrix `M : Matrix ι ι ℝ` with `|M i j| ≤ B`,
`M.det ^ 2 ≤ (Fintype.card ι * B ^ 2) ^ Fintype.card ι`. -/
theorem sq_det_le_card_mul_sq_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {B : ℝ} (hB : ∀ i j : ι, |M i j| ≤ B) :
    M.det ^ 2 ≤ ((Fintype.card ι : ℝ) * B ^ 2) ^ Fintype.card ι := by
  let v : ι → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (M i)
  have hgram : Matrix.gram ℝ v = M * Mᵀ := by
    ext i j
    simp [Matrix.gram, v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply,
      dotProduct, mul_comm]
  have hdet : RCLike.re (Matrix.gram ℝ v).det = M.det ^ 2 := by
    simp [hgram, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdet]
  refine Matrix.re_det_gram_le_pow (D := (Fintype.card ι : ℝ) * B ^ 2) fun i ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j : ι, ‖(v i) j‖ ^ 2
      = ∑ j : ι, |M i j| ^ 2 := by rfl
    _ ≤ ∑ _j : ι, B ^ 2 := by
        gcongr with j
        exact hB i j
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp

/-- Entrywise integer Hadamard determinant bound: if `M : Matrix ι ι ℤ` has size
`Fintype.card ι ≤ 2 * m`, `1 ≤ B`, and `|M i j| ≤ B` for all `i, j`, then
`|M.det| ≤ B ^ (2 * m) * (2 * m) ^ m`. -/
theorem abs_det_le_pow_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) {B : ℤ} {m : ℕ} (hB1 : 1 ≤ B) (hm : Fintype.card ι ≤ 2 * m)
    (hB : ∀ i j : ι, |M i j| ≤ B) :
    |M.det| ≤ B ^ (2 * m) * (2 * m : ℤ) ^ m := by
  by_cases hcard0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    rw [Matrix.det_isEmpty, abs_one]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have h1 : (1 : ℤ) ≤ B ^ (2 * m) := one_le_pow₀ hB1
      have h2 : (1 : ℤ) ≤ (2 * m : ℤ) ^ m := one_le_pow₀ (by omega)
      exact one_le_mul_of_one_le_of_one_le h1 h2
  · have hmpos : 1 ≤ m := by omega
    let MR : Matrix ι ι ℝ := M.map fun x ↦ (x : ℝ)
    have hMRdet : MR.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
    have hsq := sq_det_le_card_mul_sq_pow MR (B := (B : ℝ)) fun i j ↦ by
      change |(M i j : ℝ)| ≤ (B : ℝ)
      rw [← Int.cast_abs]
      exact_mod_cast hB i j
    rw [hMRdet] at hsq
    set c := Fintype.card ι
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard0
    have hBR1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have h2m : (c : ℝ) * (B : ℝ) ^ 2 ≤ (2 * m : ℝ) * (B : ℝ) ^ 2 := by
      gcongr; exact_mod_cast hm
    have hbase1 : (1 : ℝ) ≤ (2 * m : ℝ) * (B : ℝ) ^ 2 := by nlinarith
    have hpow : ((c : ℝ) * (B : ℝ) ^ 2) ^ c ≤ ((2 * m : ℝ) * (B : ℝ) ^ 2) ^ (2 * m) := by
      calc ((c : ℝ) * (B : ℝ) ^ 2) ^ c
          ≤ ((2 * m : ℝ) * (B : ℝ) ^ 2) ^ c := by gcongr
        _ ≤ ((2 * m : ℝ) * (B : ℝ) ^ (2)) ^ (2 * m) := pow_le_pow_right₀ hbase1 hm
    set Rbound : ℤ := B ^ (2 * m) * (2 * m : ℤ) ^ m
    have hrhs : ((2 * m : ℝ) * (B : ℝ) ^ 2) ^ (2 * m) = (Rbound : ℝ) ^ 2 := by
      rw [Nat.mul_comm 2 m, pow_mul _ m 2]
      congr 1
      rw [mul_pow, ← pow_mul, mul_comm]
      simp [Rbound]
    have hsq' : (M.det : ℝ) ^ 2 ≤ (Rbound : ℝ) ^ 2 := hsq.trans (hpow.trans_eq hrhs)
    have hRnn : (0 : ℝ) ≤ (Rbound : ℝ) := by positivity
    have habsR : |(M.det : ℝ)| ≤ (Rbound : ℝ) := by
      have h := sq_le_sq.mp hsq'
      rwa [abs_of_nonneg hRnn] at h
    rw [← Int.cast_abs] at habsR
    exact_mod_cast habsR

end Matrix
