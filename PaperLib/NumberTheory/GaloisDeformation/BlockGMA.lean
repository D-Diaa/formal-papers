module

public import PaperLib.NumberTheory.Selmer.Cocycle
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Block Generalized Matrix Algebras, Faithful Traces, and Bellaïche–Chenevier Extension Cocycles

This module develops `2 × 2` block generalized matrix algebras (GMAs) inside
`Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K` attached to `R`-submodules `B, C ≤ K` with
`B * C ⊆ Set.range (algebraMap R K)`:
1. The `R`-subalgebra `blockGMA d₁ d₂ B C hBC`, orthogonal idempotents `blockIdemLeft` and
   `blockIdemRight`, the `R`-linear trace form `blockGMATrace`, and `IsFaithfulTrace` with
   nontrivial witnesses over `ℤ`.
2. Minimal-prime separation (including reduced Noetherian rings in
   `∀ η : minimalPrimes R, FractionRing (R ⧸ η.1)`), simultaneous componentwise vanishing under a
   faithful trace, and finite generation (`Module.Finite R B`, `Module.Finite R C`).
3. The reducibility ideal `reducibilityIdeal B C`, mod-`I` diagonal-block `R`-algebra homomorphisms
   `blockGMADiagLeftMod` and `blockGMADiagRightMod` whose traces sum to the reduced GMA trace,
   trace-preserving conjugation automorphisms `blockGMAConjAlgEquiv`, and explicit `(2, 2)`
   Gaussian-elimination units `gaussElimBlockGMAUnit` and `gaussElimBlockGMAUnitOfLocal`.
4. Adjoint `G`-actions on `BlockGMAAdjoint ρ₁ ρ₂ M`, the Bellaïche–Chenevier extension `1`-cocycle
   `gmaCocycle` and `R`-linear cohomology map `gmaCocycleClass`, injectivity of `gmaCocycleClass`
   from group-algebra surjectivity, and strict local column vanishing on subgroups `H ≤ G`.

## Main declarations

* `GaloisDeformation.blockGMA`, `GaloisDeformation.mem_blockGMA_iff`,
  `GaloisDeformation.blockIdemLeft`, `GaloisDeformation.blockIdemRight`,
  `GaloisDeformation.blockGMATrace`, `GaloisDeformation.IsFaithfulTrace`.
* `GaloisDeformation.minimalPrimeTotalRingHom`,
  `GaloisDeformation.minimalPrimeSeparation_fractionRing`,
  `GaloisDeformation.eq_zero_of_isFaithfulTrace_of_mul_eq_zero`,
  `GaloisDeformation.module_finite_left_of_mul_range`,
  `GaloisDeformation.module_finite_right_of_mul_range`,
  `GaloisDeformation.module_finite_of_isFaithfulTrace`.
* `GaloisDeformation.reducibilityIdeal`, `GaloisDeformation.blockGMADiagLeftMod`,
  `GaloisDeformation.blockGMADiagRightMod`, `GaloisDeformation.trace_blockGMADiag_add`,
  `GaloisDeformation.blockGMAConjAlgEquiv`, `GaloisDeformation.gaussElimBlockGMAUnit`,
  `GaloisDeformation.gaussElimBlockGMAUnitOfLocal`.
* `GaloisDeformation.BlockGMAAdjoint`, `GaloisDeformation.gmaCocycle`,
  `GaloisDeformation.isOneCocycle_gmaCocycle`, `GaloisDeformation.gmaCocycleClass`,
  `GaloisDeformation.gmaCocycleClass_injective`,
  `GaloisDeformation.gmaCocycle_col_eq_zero_of_upperRight_col_eq_zero`,
  `GaloisDeformation.gmaCocycle_col_eq_zero_of_diagRightRep_col_eq_zero`.
-/

@[expose] public section

open Matrix

namespace GaloisDeformation

/-! ### 1. Canonical block GMA subalgebra, orthogonal idempotents, and faithful traces -/

section BlockGMABasic
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K}

variable (d₁ d₂ B C) in
/-- The canonical `R`-subalgebra of `Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K` consisting of block matrices
whose diagonal blocks have entries in `Set.range (algebraMap R K)`, upper-right block has entries
in `B`, and lower-left block has entries in `C`, given `B * C ⊆ Set.range (algebraMap R K)`. -/
def blockGMA (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    Subalgebra R (Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K) where
  carrier := {M | (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ Set.range (algebraMap R K)) ∧
    (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ B) ∧ (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ C) ∧
    (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ Set.range (algebraMap R K))}
  mul_mem' {M N} hM hN := by
    have hmem : ∀ {x : K}, x ∈ Set.range (algebraMap R K) ↔ x ∈ (Algebra.ofId R K).rangeS :=
      fun {_} ↦ Iff.rfl
    have hsmul : ∀ {P : Submodule R K} {x y : K},
        x ∈ Set.range (algebraMap R K) → y ∈ P → x * y ∈ P := by
      rintro P _ y ⟨r, rfl⟩ hy; simpa [Algebra.smul_def] using P.smul_mem r hy
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    · exact hmem.mpr <| add_mem
        (sum_mem fun k _ ↦ mul_mem (hmem.mp (hM.1 i k)) (hmem.mp (hN.1 k j)))
        (sum_mem fun k _ ↦ hmem.mp (hBC _ (hM.2.1 i k) _ (hN.2.2.1 k j)))
    · refine B.add_mem (B.sum_mem fun k _ ↦ hsmul (hM.1 i k) (hN.2.1 k j)) (B.sum_mem fun k _ ↦ ?_)
      rw [mul_comm]; exact hsmul (hN.2.2.2 k j) (hM.2.1 i k)
    · refine C.add_mem (C.sum_mem fun k _ ↦ ?_)
        (C.sum_mem fun k _ ↦ hsmul (hM.2.2.2 i k) (hN.2.2.1 k j))
      rw [mul_comm]; exact hsmul (hN.1 k j) (hM.2.2.1 i k)
    · refine hmem.mpr <| add_mem (sum_mem fun k _ ↦ ?_)
        (sum_mem fun k _ ↦ mul_mem (hmem.mp (hM.2.2.2 i k)) (hmem.mp (hN.2.2.2 k j)))
      rw [mul_comm]; exact hmem.mp (hBC _ (hN.2.1 k j) _ (hM.2.2.1 i k))
  one_mem' := ⟨fun i j ↦ by
      by_cases h : i = j
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Matrix.one_apply_ne, h]⟩,
    fun _ _ ↦ by simp [Matrix.one_apply_ne], fun _ _ ↦ by simp [Matrix.one_apply_ne],
    fun i j ↦ by
      by_cases h : i = j
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Matrix.one_apply_ne, h]⟩⟩
  add_mem' {M N} hM hN :=
    ⟨fun i j ↦ by rcases hM.1 i j with ⟨r, hr⟩; rcases hN.1 i j with ⟨s, hs⟩
                  exact ⟨r + s, by simp [map_add, hr, hs]⟩,
     fun i j ↦ B.add_mem (hM.2.1 i j) (hN.2.1 i j),
     fun i j ↦ C.add_mem (hM.2.2.1 i j) (hN.2.2.1 i j),
     fun i j ↦ by rcases hM.2.2.2 i j with ⟨r, hr⟩; rcases hN.2.2.2 i j with ⟨s, hs⟩
                  exact ⟨r + s, by simp [map_add, hr, hs]⟩⟩
  zero_mem' := ⟨fun _ _ ↦ ⟨0, map_zero _⟩, fun _ _ ↦ B.zero_mem, fun _ _ ↦ C.zero_mem,
    fun _ _ ↦ ⟨0, map_zero _⟩⟩
  algebraMap_mem' r := ⟨fun i j ↦ by
      by_cases h : i = j
      · subst h; exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
      · exact ⟨0, by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne, h]⟩,
    fun _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne],
    fun _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne],
    fun i j ↦ by
      by_cases h : i = j
      · subst h; exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
      · exact ⟨0, by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne, h]⟩⟩

/-- Underlying carrier characterization of `blockGMA d₁ d₂ B C hBC`. -/
theorem blockGMA_def (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    (blockGMA d₁ d₂ B C hBC : Set (Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K)) =
      {M | (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ Set.range (algebraMap R K)) ∧
        (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ B) ∧ (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ C) ∧
        (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ Set.range (algebraMap R K))} := rfl

@[simp, grind =] theorem mem_blockGMA_iff
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    {M : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K} :
    M ∈ blockGMA d₁ d₂ B C hBC ↔
      (∀ i j, M (Sum.inl i) (Sum.inl j) ∈ Set.range (algebraMap R K)) ∧
      (∀ i j, M (Sum.inl i) (Sum.inr j) ∈ B) ∧ (∀ i j, M (Sum.inr i) (Sum.inl j) ∈ C) ∧
      (∀ i j, M (Sum.inr i) (Sum.inr j) ∈ Set.range (algebraMap R K)) := Iff.rfl

/-- Constructor for elements of `blockGMA d₁ d₂ B C hBC` from four typed blocks `(A, X, Y, D)`. -/
def blockGMAMk {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (A : Matrix d₁ d₁ R) (X : Matrix d₁ d₂ B) (Y : Matrix d₂ d₁ C) (D : Matrix d₂ d₂ R) :
    blockGMA d₁ d₂ B C hBC :=
  ⟨Matrix.fromBlocks (A.map (algebraMap R K)) (X.map Subtype.val) (Y.map Subtype.val)
    (D.map (algebraMap R K)), ⟨fun i j ↦ ⟨A i j, by simp⟩, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun i j ↦ ⟨D i j, by simp⟩⟩⟩

@[simp, grind =] theorem coe_blockGMAMk
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (A : Matrix d₁ d₁ R) (X : Matrix d₁ d₂ B) (Y : Matrix d₂ d₁ C) (D : Matrix d₂ d₂ R) :
    (blockGMAMk (hBC := hBC) A X Y D : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K) =
      Matrix.fromBlocks (A.map (algebraMap R K)) (X.map Subtype.val) (Y.map Subtype.val)
        (D.map (algebraMap R K)) := rfl

variable (d₁ d₂ B C) in
/-- Upper-left orthogonal block idempotent `diag(I_{d₁}, 0)` inside `blockGMA d₁ d₂ B C hBC`. -/
def blockIdemLeft (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockGMA d₁ d₂ B C hBC := blockGMAMk 1 0 0 0

variable (d₁ d₂ B C) in
/-- Lower-right orthogonal block idempotent `diag(0, I_{d₂})` inside `blockGMA d₁ d₂ B C hBC`. -/
def blockIdemRight (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockGMA d₁ d₂ B C hBC := blockGMAMk 0 0 0 1

/-- Definitional equation for `blockIdemLeft`. -/
theorem blockIdemLeft_def (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockIdemLeft d₁ d₂ B C hBC = blockGMAMk 1 0 0 0 := rfl

/-- Definitional equation for `blockIdemRight`. -/
theorem blockIdemRight_def (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockIdemRight d₁ d₂ B C hBC = blockGMAMk 0 0 0 1 := rfl

@[simp, grind =] theorem coe_blockIdemLeft
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    (blockIdemLeft d₁ d₂ B C hBC : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K) =
      Matrix.fromBlocks (1 : Matrix d₁ d₁ K) 0 0 0 := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [blockIdemLeft, Matrix.one_apply]

@[simp, grind =] theorem coe_blockIdemRight
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    (blockIdemRight d₁ d₂ B C hBC : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K) =
      Matrix.fromBlocks 0 0 0 (1 : Matrix d₂ d₂ K) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [blockIdemRight, Matrix.one_apply]

/-- The two block idempotents sum to `1`. -/
@[simp] theorem blockIdemLeft_add_blockIdemRight
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockIdemLeft d₁ d₂ B C hBC + blockIdemRight d₁ d₂ B C hBC = 1 :=
  Subtype.ext <| by simp [Matrix.fromBlocks_add, Matrix.fromBlocks_one]

/-- The block idempotents are orthogonal: `e₁ * e₂ = 0`. -/
@[simp] theorem blockIdemLeft_mul_blockIdemRight
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockIdemLeft d₁ d₂ B C hBC * blockIdemRight d₁ d₂ B C hBC = 0 :=
  Subtype.ext <| by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

/-- The block idempotents are orthogonal in reverse order: `e₂ * e₁ = 0`. -/
@[simp] theorem blockIdemRight_mul_blockIdemLeft
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockIdemRight d₁ d₂ B C hBC * blockIdemLeft d₁ d₂ B C hBC = 0 :=
  Subtype.ext <| by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

/-- `blockIdemLeft` is idempotent: `e₁ ^ 2 = e₁`. -/
@[simp] theorem blockIdemLeft_sq (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockIdemLeft d₁ d₂ B C hBC ^ 2 = blockIdemLeft d₁ d₂ B C hBC := by
  apply Subtype.ext
  rw [sq, Subalgebra.coe_mul, coe_blockIdemLeft, Matrix.fromBlocks_multiply]; simp

/-- `blockIdemRight` is idempotent: `e₂ ^ 2 = e₂`. -/
@[simp] theorem blockIdemRight_sq (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockIdemRight d₁ d₂ B C hBC ^ 2 = blockIdemRight d₁ d₂ B C hBC := by
  apply Subtype.ext
  rw [sq, Subalgebra.coe_mul, coe_blockIdemRight, Matrix.fromBlocks_multiply]; simp

/-- Upper-left `d₁ × d₁` block of an element of `blockGMA d₁ d₂ B C hBC` lifted to `R`. -/
noncomputable def blockGMADiagLeft {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) : Matrix d₁ d₁ R :=
  Matrix.of fun i j ↦ Classical.choose ((mem_blockGMA_iff.mp x.2).1 i j)

/-- Lower-right `d₂ × d₂` block of an element of `blockGMA d₁ d₂ B C hBC` lifted to `R`. -/
noncomputable def blockGMADiagRight {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) : Matrix d₂ d₂ R :=
  Matrix.of fun i j ↦ Classical.choose ((mem_blockGMA_iff.mp x.2).2.2.2 i j)

/-- Upper-right `B`-valued `d₁ × d₂` block of an element of `blockGMA d₁ d₂ B C hBC`. -/
def blockGMAUpperRight {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) : Matrix d₁ d₂ B :=
  Matrix.of fun i j ↦ ⟨x.1 (Sum.inl i) (Sum.inr j), (mem_blockGMA_iff.mp x.2).2.1 i j⟩

/-- Lower-left `C`-valued `d₂ × d₁` block of an element of `blockGMA d₁ d₂ B C hBC`. -/
def blockGMALowerLeft {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) : Matrix d₂ d₁ C :=
  Matrix.of fun i j ↦ ⟨x.1 (Sum.inr i) (Sum.inl j), (mem_blockGMA_iff.mp x.2).2.2.1 i j⟩

@[simp, grind =] theorem algebraMap_blockGMADiagLeft
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) (i j : d₁) :
    algebraMap R K (blockGMADiagLeft x i j) = x.1 (Sum.inl i) (Sum.inl j) :=
  Classical.choose_spec ((mem_blockGMA_iff.mp x.2).1 i j)

@[simp, grind =] theorem algebraMap_blockGMADiagRight
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) (i j : d₂) :
    algebraMap R K (blockGMADiagRight x i j) = x.1 (Sum.inr i) (Sum.inr j) :=
  Classical.choose_spec ((mem_blockGMA_iff.mp x.2).2.2.2 i j)

@[simp, grind =] theorem coe_blockGMAUpperRight
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) (i : d₁) (j : d₂) :
    (blockGMAUpperRight x i j : K) = x.1 (Sum.inl i) (Sum.inr j) := rfl

@[simp, grind =] theorem coe_blockGMALowerLeft
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) (i : d₂) (j : d₁) :
    (blockGMALowerLeft x i j : K) = x.1 (Sum.inr i) (Sum.inl j) := rfl

@[simp, grind =] theorem blockGMADiagLeft_blockGMAMk
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    (A : Matrix d₁ d₁ R) (X : Matrix d₁ d₂ B) (Y : Matrix d₂ d₁ C) (D : Matrix d₂ d₂ R) :
    blockGMADiagLeft (blockGMAMk (hBC := hBC) A X Y D) = A := by ext i j; apply hinj; simp

@[simp, grind =] theorem blockGMADiagRight_blockGMAMk
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    (A : Matrix d₁ d₁ R) (X : Matrix d₁ d₂ B) (Y : Matrix d₂ d₁ C) (D : Matrix d₂ d₂ R) :
    blockGMADiagRight (blockGMAMk (hBC := hBC) A X Y D) = D := by ext i j; apply hinj; simp

@[simp, grind =] theorem blockGMAUpperRight_blockGMAMk
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (A : Matrix d₁ d₁ R) (X : Matrix d₁ d₂ B) (Y : Matrix d₂ d₁ C) (D : Matrix d₂ d₂ R) :
    blockGMAUpperRight (blockGMAMk (hBC := hBC) A X Y D) = X := by ext i j; rfl

@[simp, grind =] theorem blockGMALowerLeft_blockGMAMk
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (A : Matrix d₁ d₁ R) (X : Matrix d₁ d₂ B) (Y : Matrix d₂ d₁ C) (D : Matrix d₂ d₂ R) :
    blockGMALowerLeft (blockGMAMk (hBC := hBC) A X Y D) = Y := by ext i j; rfl

private lemma blockGMADiagLeft_zero {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) :
    blockGMADiagLeft (0 : blockGMA d₁ d₂ B C hBC) = 0 := by ext i j; apply hinj; simp

private lemma blockGMADiagRight_zero {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) :
    blockGMADiagRight (0 : blockGMA d₁ d₂ B C hBC) = 0 := by ext i j; apply hinj; simp

private lemma blockGMADiagLeft_add {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) (x y : blockGMA d₁ d₂ B C hBC) :
    blockGMADiagLeft (x + y) = blockGMADiagLeft x + blockGMADiagLeft y := by
  ext i j; apply hinj; simp

private lemma blockGMADiagRight_add {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) (x y : blockGMA d₁ d₂ B C hBC) :
    blockGMADiagRight (x + y) = blockGMADiagRight x + blockGMADiagRight y := by
  ext i j; apply hinj; simp

private lemma blockGMADiagLeft_smul {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) (r : R) (x : blockGMA d₁ d₂ B C hBC) :
    blockGMADiagLeft (r • x) = r • blockGMADiagLeft x := by
  ext i j; apply hinj
  rw [algebraMap_blockGMADiagLeft, SetLike.val_smul, Matrix.smul_apply, Algebra.smul_def,
    Matrix.smul_apply, smul_eq_mul, map_mul, algebraMap_blockGMADiagLeft]

private lemma blockGMADiagRight_smul {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) (r : R) (x : blockGMA d₁ d₂ B C hBC) :
    blockGMADiagRight (r • x) = r • blockGMADiagRight x := by
  ext i j; apply hinj
  rw [algebraMap_blockGMADiagRight, SetLike.val_smul, Matrix.smul_apply, Algebra.smul_def,
    Matrix.smul_apply, smul_eq_mul, map_mul, algebraMap_blockGMADiagRight]

/-- The `R`-linear trace form `blockGMATrace : blockGMA d₁ d₂ B C hBC →ₗ[R] R` restricting
`Matrix.trace` when `algebraMap R K` is injective. -/
noncomputable def blockGMATrace (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    (hinj : Function.Injective (algebraMap R K)) : blockGMA d₁ d₂ B C hBC →ₗ[R] R where
  toFun x := (blockGMADiagLeft x).trace + (blockGMADiagRight x).trace
  map_add' x y := by simp [blockGMADiagLeft_add hinj, blockGMADiagRight_add hinj]; abel
  map_smul' r x := by simp [blockGMADiagLeft_smul hinj, blockGMADiagRight_smul hinj, mul_add]

@[simp, grind =] theorem algebraMap_blockGMATrace
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) (x : blockGMA d₁ d₂ B C hBC) :
    algebraMap R K (blockGMATrace hBC hinj x) = x.1.trace := by
  simp only [blockGMATrace, LinearMap.coe_mk, AddHom.coe_mk, map_add, Matrix.trace, Matrix.diag,
    map_sum, algebraMap_blockGMADiagLeft, algebraMap_blockGMADiagRight, Fintype.sum_sum_type]

/-- Explicit diagonal-block formula for `blockGMATrace`. -/
theorem blockGMATrace_def (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    (hinj : Function.Injective (algebraMap R K)) (x : blockGMA d₁ d₂ B C hBC) :
    blockGMATrace hBC hinj x = (blockGMADiagLeft x).trace + (blockGMADiagRight x).trace := rfl

/-- `blockGMATrace` is symmetric on products: `T(x * y) = T(y * x)`. -/
theorem blockGMATrace_mul_comm {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) (x y : blockGMA d₁ d₂ B C hBC) :
    blockGMATrace hBC hinj (x * y) = blockGMATrace hBC hinj (y * x) :=
  hinj <| by simp [Matrix.trace_mul_comm x.1 y.1]
end BlockGMABasic

/-! ### 2. Faithful trace forms and nontrivial witnesses -/

section FaithfulTrace
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An `R`-linear trace form `T : A →ₗ[R] R` on an `R`-algebra `A` is *faithful* if its
trace radical `{x ∈ A | ∀ y ∈ A, T (x * y) = 0}` is trivial. -/
def IsFaithfulTrace (T : A →ₗ[R] R) : Prop := ∀ x : A, (∀ y : A, T (x * y) = 0) → x = 0

/-- Definitional characterization of `IsFaithfulTrace`. -/
theorem isFaithfulTrace_def (T : A →ₗ[R] R) :
    IsFaithfulTrace T ↔ ∀ x : A, (∀ y : A, T (x * y) = 0) → x = 0 := Iff.rfl

@[simp, grind =] theorem isFaithfulTrace_iff {T : A →ₗ[R] R} :
    IsFaithfulTrace T ↔ ∀ x : A, (∀ y : A, T (x * y) = 0) → x = 0 := Iff.rfl

/-- Transfer of `IsFaithfulTrace` along an `R`-algebra equivalence `e : A' ≃ₐ[R] A`. -/
theorem isFaithfulTrace_comp_algEquiv_iff {A' : Type*} [Ring A'] [Algebra R A']
    (e : A' ≃ₐ[R] A) (T : A →ₗ[R] R) :
    IsFaithfulTrace (T.comp e.toLinearMap) ↔ IsFaithfulTrace T :=
  ⟨fun h x hx ↦ by simpa using congrArg e (h (e.symm x) fun y ↦ by simpa [map_mul] using hx (e y)),
   fun h x hx ↦ e.injective (by simpa using h (e x) fun y ↦ by simpa [map_mul] using hx (e.symm y))⟩

/-- The matrix trace on `Matrix n n R` is faithful over every commutative ring `R`. -/
theorem isFaithfulTrace_matrixTrace (n : Type*) [Fintype n] [DecidableEq n] :
    IsFaithfulTrace (Matrix.traceLinearMap n R R) := fun _ hx ↦
  Matrix.ext_iff_trace_mul_right.mpr fun y ↦ by simpa using hx y

/-- The zero trace form on a nontrivial `R`-algebra is not faithful. -/
theorem not_isFaithfulTrace_zero [Nontrivial A] :
    ¬ IsFaithfulTrace (0 : A →ₗ[R] R) := fun h ↦ one_ne_zero (h 1 fun _ ↦ rfl)

/-- Positive witness over `ℤ`: `blockGMATrace` on the full `(1, 1)` block GMA over `ℤ` is
faithful. -/
theorem exists_isFaithfulTrace_blockGMA_int :
    ∃ (B C : Submodule ℤ ℤ) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ ℤ)),
      Nontrivial (blockGMA (Fin 1) (Fin 1) B C hBC) ∧
        IsFaithfulTrace (blockGMATrace (d₁ := Fin 1) (d₂ := Fin 1) hBC Function.injective_id) := by
  let hBC : ∀ b ∈ (⊤ : Submodule ℤ ℤ), ∀ c ∈ (⊤ : Submodule ℤ ℤ),
      b * c ∈ Set.range (algebraMap ℤ ℤ) := fun b _ c _ ↦ ⟨b * c, rfl⟩
  let e : blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊤ hBC :=
    blockIdemLeft (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊤ hBC
  refine ⟨⊤, ⊤, hBC, ⟨⟨e, 0, fun h ↦ (zero_ne_one : (0 : ℤ) ≠ 1) <| by
      simpa [e] using congrArg (fun M : blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊤ hBC ↦
        M.1 (Sum.inl 0) (Sum.inl 0)) h.symm⟩⟩,
    fun x hx ↦ Subtype.ext <| Matrix.ext_iff_trace_mul_right.mpr fun Y ↦ ?_⟩
  have h0 := hx ⟨Y, ⟨fun _ _ ↦ ⟨Y _ _, rfl⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ↦ ⟨Y _ _, rfl⟩⟩⟩
  have htr := algebraMap_blockGMATrace (hBC := hBC) Function.injective_id
    (x * ⟨Y, ⟨fun _ _ ↦ ⟨Y _ _, rfl⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun _ _ ↦ ⟨Y _ _, rfl⟩⟩⟩)
  simpa [h0] using htr.symm

/-- Negative witness over `ℤ`: `blockGMATrace` on the upper-triangular `(1, 1)` block GMA
(`B = ⊤`, `C = ⊥`) over `ℤ` is not faithful. -/
theorem exists_not_isFaithfulTrace_blockGMA_int :
    ∃ (B C : Submodule ℤ ℤ) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ ℤ)),
      Nontrivial (blockGMA (Fin 1) (Fin 1) B C hBC) ∧
        ¬ IsFaithfulTrace
          (blockGMATrace (d₁ := Fin 1) (d₂ := Fin 1) hBC Function.injective_id) := by
  let hBC : ∀ b ∈ (⊤ : Submodule ℤ ℤ), ∀ c ∈ (⊥ : Submodule ℤ ℤ),
      b * c ∈ Set.range (algebraMap ℤ ℤ) := fun _ _ c hc ↦
    ⟨0, by rw [Submodule.mem_bot] at hc; subst hc; simp⟩
  let e : blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊥ hBC :=
    blockIdemLeft (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊥ hBC
  refine ⟨⊤, ⊥, hBC, ⟨⟨e, 0, fun h ↦ (zero_ne_one : (0 : ℤ) ≠ 1) <| by
      simpa [e] using congrArg (fun M : blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊥ hBC ↦
        M.1 (Sum.inl 0) (Sum.inl 0)) h.symm⟩⟩, fun hfaith ↦ ?_⟩
  let E : blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊥ hBC :=
    blockGMAMk 0 (Matrix.of fun _ _ ↦ ⟨1, trivial⟩) 0 0
  have hE : E = 0 := hfaith E fun y ↦ by
    have hy0 : y.1 (Sum.inr 0) (Sum.inl 0) = 0 := by
      have hm := (mem_blockGMA_iff.mp y.2).2.2.1 0 0; rwa [Submodule.mem_bot] at hm
    have htr := algebraMap_blockGMATrace (hBC := hBC) Function.injective_id (E * y)
    simpa [E, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, hy0] using htr
  exact (one_ne_zero : (1 : ℤ) ≠ 0) <| by
    simpa [E] using congrArg
      (fun M : blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℤ ℤ) ⊥ hBC ↦
        M.1 (Sum.inl 0) (Sum.inr 0)) hE
end FaithfulTrace

/-! ### 3. Minimal-prime separation, faithful-trace vanishing, and finite generation -/

section MinimalPrimeAndFiniteGen

/-- Every minimal prime `η : minimalPrimes R` is a prime ideal. -/
instance instIsPrimeMinimalPrime {R : Type*} [CommRing R] (η : minimalPrimes R) :
    η.1.IsPrime := η.2.isPrime

/-- Canonical ring homomorphism from `R` into `∀ η : minimalPrimes R, FractionRing (R ⧸ η.1)`. -/
noncomputable def minimalPrimeTotalRingHom (R : Type*) [CommRing R] :
    R →+* ∀ η : minimalPrimes R, FractionRing (R ⧸ η.1) :=
  RingHom.pi fun η ↦ (algebraMap (R ⧸ η.1) (FractionRing (R ⧸ η.1))).comp (Ideal.Quotient.mk η.1)

/-- Definitional characterization of `minimalPrimeTotalRingHom R`. -/
theorem minimalPrimeTotalRingHom_def (R : Type*) [CommRing R] :
    minimalPrimeTotalRingHom R = RingHom.pi fun η ↦
      (algebraMap (R ⧸ η.1) (FractionRing (R ⧸ η.1))).comp (Ideal.Quotient.mk η.1) := rfl

@[simp, grind =] theorem minimalPrimeTotalRingHom_apply {R : Type*} [CommRing R]
    (r : R) (η : minimalPrimes R) :
    minimalPrimeTotalRingHom R r η =
      algebraMap (R ⧸ η.1) (FractionRing (R ⧸ η.1)) (Ideal.Quotient.mk η.1 r) := rfl

/-- Minimal-prime separation for a reduced Noetherian ring `R` embedded into the product of
fraction fields `∀ η : minimalPrimes R, FractionRing (R ⧸ η.1)`. -/
theorem minimalPrimeSeparation_fractionRing (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsReduced R] :
    Function.Injective (minimalPrimeTotalRingHom R) ∧
      ∀ η : minimalPrimes R, ∃ x : R, minimalPrimeTotalRingHom R x η ≠ 0 ∧
        ∀ η' : minimalPrimes R, η' ≠ η → minimalPrimeTotalRingHom R x η' = 0 := by
  classical
  let _ : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  have hf_zero : ∀ (r : R) (η : minimalPrimes R),
      minimalPrimeTotalRingHom R r η = 0 ↔ r ∈ η.1 := fun r η ↦ by
    rw [minimalPrimeTotalRingHom_apply,
      map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ η.1) (FractionRing (R ⧸ η.1))),
      Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨?_, fun η ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro r hr
    have hmem : r ∈ sInf (minimalPrimes R) :=
      Ideal.mem_sInf.mpr fun p hp ↦ (hf_zero r ⟨p, hp⟩).mp (congrFun hr ⟨p, hp⟩)
    rw [Ideal.sInf_minimalPrimes] at hmem
    have hnil : r ∈ nilradical R := hmem; rwa [nilradical_eq_zero R] at hnil
  · have hex : ∀ η' : minimalPrimes R, ∃ a : R,
        (η' ≠ η → a ∈ η'.1 ∧ a ∉ η.1) ∧ (η' = η → a = 1) := fun η' ↦ by
      by_cases h : η' = η
      · exact ⟨1, fun hne ↦ absurd h hne, fun _ ↦ rfl⟩
      · obtain ⟨a, ha1, ha2⟩ := IsConcreteLE.not_le_iff_exists.mp fun hle : η'.1 ≤ η.1 ↦
          h (Subtype.ext (le_antisymm hle (η.2.2 ⟨η'.2.isPrime, bot_le⟩ hle)))
        exact ⟨a, fun _ ↦ ⟨ha1, ha2⟩, fun heq ↦ absurd heq h⟩
    choose a ha_ne ha_eq using hex
    refine ⟨∏ η' : minimalPrimes R, a η', ?_, fun η' hne ↦ ?_⟩
    · rw [ne_eq, hf_zero]; intro hmem
      obtain ⟨η', -, hη'⟩ := η.2.isPrime.prod_mem_iff.mp hmem
      by_cases h : η' = η
      · rw [ha_eq η' h] at hη'
        exact η.2.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hη' isUnit_one)
      · exact (ha_ne η' h).2 hη'
    · rw [hf_zero]; obtain ⟨y, hy⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ η')
      rw [hy]; exact η'.1.mul_mem_right y (ha_ne η' hne).1

section FaithfulVanishing
variable {R ι : Type*} [CommRing R] {Ki : ι → Type*} [∀ i, CommRing (Ki i)] [∀ i, IsDomain (Ki i)]
  [Algebra R (∀ i, Ki i)] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
  [DecidableEq d₂] {B C : Submodule R (∀ i, Ki i)}

/-- If `blockGMATrace` is faithful on `blockGMA d₁ d₂ B C hBC` over a product of integral domains
`∀ i, Ki i` satisfying minimal-prime separation, and `(b * c) i = 0` for all `b ∈ B`, `c ∈ C` at
a component `i : ι`, then BOTH `∀ b ∈ B, b i = 0` AND `∀ c ∈ C, c i = 0`. -/
theorem eq_zero_of_isFaithfulTrace_of_mul_eq_zero [Nonempty d₁] [Nonempty d₂]
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R (∀ i, Ki i))}
    (hinj : Function.Injective (algebraMap R (∀ i, Ki i)))
    (hsep : ∀ i : ι, ∃ x : R,
      (algebraMap R (∀ j, Ki j) x) i ≠ 0 ∧ ∀ j, j ≠ i → (algebraMap R (∀ j, Ki j) x) j = 0)
    (hfaith : IsFaithfulTrace (blockGMATrace (d₁ := d₁) (d₂ := d₂) hBC hinj))
    {i : ι} (hzero : ∀ b ∈ B, ∀ c ∈ C, (b * c) i = 0) :
    (∀ b ∈ B, b i = 0) ∧ (∀ c ∈ C, c i = 0) := by
  classical
  obtain ⟨r, hri, hrj⟩ := hsep i
  let i₀ : d₁ := Classical.arbitrary d₁; let j₀ : d₂ := Classical.arbitrary d₂
  refine ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
  · let M : blockGMA d₁ d₂ B C hBC := blockGMAMk 0
      (Matrix.of fun p q ↦ if p = i₀ ∧ q = j₀ then ⟨r • b, B.smul_mem r hb⟩ else 0) 0 0
    have hM_e : ∀ p q, M.1 (.inl p) (.inr q) = if p = i₀ ∧ q = j₀ then r • b else 0 := fun p q ↦ by
      simp only [M, coe_blockGMAMk, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> rfl
    have hM : M = 0 := hfaith M fun y ↦ hinj <| funext fun k ↦ by
      rw [map_zero, algebraMap_blockGMATrace, Subalgebra.coe_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
        Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply]
      have h1 : ∀ p, ∑ q, M.1 (.inl p) (.inl q) k * y.1 (.inl q) (.inl p) k = 0 :=
        fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [M, blockGMAMk]
      have h3 : ∀ p, ∑ q, M.1 (.inr p) (.inl q) k * y.1 (.inl q) (.inr p) k = 0 :=
        fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [M, blockGMAMk]
      have h4 : ∀ p, ∑ q, M.1 (.inr p) (.inr q) k * y.1 (.inr q) (.inr p) k = 0 :=
        fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [M, blockGMAMk]
      have h2 : ∀ p, ∑ q, M.1 (.inl p) (.inr q) k * y.1 (.inr q) (.inl p) k = 0 :=
        fun p ↦ Finset.sum_eq_zero fun q _ ↦ by
          rw [hM_e p q]; split_ifs with hpq
          · rw [Algebra.smul_def, Pi.mul_apply]; by_cases hki : k = i
            · subst hki; have hz : b k * y.1 (.inr q) (.inl p) k = 0 :=
                hzero b hb _ ((mem_blockGMA_iff.mp y.2).2.2.1 q p)
              rw [mul_assoc, hz, mul_zero]
            · rw [hrj k hki, zero_mul, zero_mul]
          · simp
      simp [h1, h2, h3, h4]
    have hval : M.1 (.inl i₀) (.inr j₀) i = 0 := by rw [hM]; rfl
    simp only [hM_e, and_self, ↓reduceIte, Algebra.smul_def, Pi.mul_apply] at hval
    exact (mul_eq_zero.mp hval).resolve_left hri
  · let M : blockGMA d₁ d₂ B C hBC := blockGMAMk 0 0
      (Matrix.of fun p q ↦ if p = j₀ ∧ q = i₀ then ⟨r • c, C.smul_mem r hc⟩ else 0) 0
    have hM_e : ∀ p q, M.1 (.inr p) (.inl q) = if p = j₀ ∧ q = i₀ then r • c else 0 := fun p q ↦ by
      simp only [M, coe_blockGMAMk, Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> rfl
    have hM : M = 0 := hfaith M fun y ↦ hinj <| funext fun k ↦ by
      rw [map_zero, algebraMap_blockGMATrace, Subalgebra.coe_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
        Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply]
      have h1 : ∀ p, ∑ q, M.1 (.inl p) (.inl q) k * y.1 (.inl q) (.inl p) k = 0 :=
        fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [M, blockGMAMk]
      have h2 : ∀ p, ∑ q, M.1 (.inl p) (.inr q) k * y.1 (.inr q) (.inl p) k = 0 :=
        fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [M, blockGMAMk]
      have h4 : ∀ p, ∑ q, M.1 (.inr p) (.inr q) k * y.1 (.inr q) (.inr p) k = 0 :=
        fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [M, blockGMAMk]
      have h3 : ∀ p, ∑ q, M.1 (.inr p) (.inl q) k * y.1 (.inl q) (.inr p) k = 0 :=
        fun p ↦ Finset.sum_eq_zero fun q _ ↦ by
          rw [hM_e p q]; split_ifs with hpq
          · rw [Algebra.smul_def, Pi.mul_apply]; by_cases hki : k = i
            · subst hki; have hz : y.1 (.inl q) (.inr p) k * c k = 0 :=
                hzero _ ((mem_blockGMA_iff.mp y.2).2.1 q p) c hc
              rw [mul_assoc, mul_comm (c k), hz, mul_zero]
            · rw [hrj k hki, zero_mul, zero_mul]
          · simp
      simp [h1, h2, h3, h4]
    have hval : M.1 (.inr j₀) (.inl i₀) i = 0 := by rw [hM]; rfl
    simp only [hM_e, and_self, ↓reduceIte, Algebra.smul_def, Pi.mul_apply] at hval
    exact (mul_eq_zero.mp hval).resolve_left hri
end FaithfulVanishing

section FiniteGen
variable {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Finite ι]
  {Ki : ι → Type*} [∀ i, CommRing (Ki i)] [∀ i, IsDomain (Ki i)] [Algebra R (∀ i, Ki i)]
  {B C : Submodule R (∀ i, Ki i)}

/-- Over a Noetherian commutative ring `R` embedded into a finite product of integral domains
`∀ i, Ki i`, if `B, C : Submodule R (∀ i, Ki i)` satisfy `b * c ∈ Set.range (algebraMap R _)`
and have identical vanishing support across `i : ι`, then `B` is finitely generated over `R`. -/
theorem module_finite_left_of_mul_range
    (hinj : Function.Injective (algebraMap R (∀ i, Ki i)))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R (∀ i, Ki i)))
    (hsupp : ∀ i : ι, (∀ b ∈ B, b i = 0) ↔ (∀ c ∈ C, c i = 0)) : Module.Finite R B := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hpick : ∀ i : ι, ∃ c : C, (∃ b ∈ B, b i ≠ 0) → c.1 i ≠ 0 := fun i ↦ by
    by_cases h : ∃ b ∈ B, b i ≠ 0
    · have hc : ¬ ∀ c ∈ C, c i = 0 := fun hall ↦ by
        rcases h with ⟨b, hb, hbi⟩; exact hbi ((hsupp i).mpr hall b hb)
      push Not at hc; rcases hc with ⟨c, hcC, hci⟩; exact ⟨⟨c, hcC⟩, fun _ ↦ hci⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose c hc using hpick
  have hspec : ∀ (b : B) (i : ι),
      algebraMap R (∀ j, Ki j) (Classical.choose (hBC b.1 b.2 (c i).1 (c i).2)) =
        b.1 * (c i).1 := fun b i ↦ Classical.choose_spec (hBC b.1 b.2 (c i).1 (c i).2)
  let φ : B →ₗ[R] (ι → R) :=
    { toFun b i := Classical.choose (hBC b.1 b.2 (c i).1 (c i).2)
      map_add' b₁ b₂ := funext fun i ↦ hinj <| by
        rw [Pi.add_apply, map_add, hspec (b₁ + b₂) i, hspec b₁ i, hspec b₂ i]
        exact add_mul b₁.1 b₂.1 (c i).1
      map_smul' r b := funext fun i ↦ hinj <| by
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hspec (r • b) i, hspec b i,
          SetLike.val_smul, Algebra.smul_def, mul_assoc] }
  refine Module.Finite.of_injective φ ?_
  rw [injective_iff_map_eq_zero]; intro b hb
  apply Subtype.ext; funext i; change b.1 i = 0
  by_contra hbi
  have hs := hspec b i; have h0 : φ b i = 0 := congrFun hb i
  change algebraMap R (∀ j, Ki j) (φ b i) = b.1 * (c i).1 at hs
  rw [h0, map_zero] at hs
  exact mul_ne_zero hbi (hc i ⟨b.1, b.2, hbi⟩) (congrFun hs.symm i)

/-- Symmetric finite-generation theorem for the lower-left `R`-submodule `C`. -/
theorem module_finite_right_of_mul_range
    (hinj : Function.Injective (algebraMap R (∀ i, Ki i)))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R (∀ i, Ki i)))
    (hsupp : ∀ i : ι, (∀ b ∈ B, b i = 0) ↔ (∀ c ∈ C, c i = 0)) : Module.Finite R C :=
  module_finite_left_of_mul_range hinj
    (fun c hc b hb ↦ by rw [mul_comm]; exact hBC b hb c hc) (fun i ↦ (hsupp i).symm)

/-- Over a Noetherian ring `R` embedded into a finite product of integral domains with
minimal-prime separation, faithfulness of `blockGMATrace` implies `Module.Finite R B` and
`Module.Finite R C`. -/
theorem module_finite_of_isFaithfulTrace
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R (∀ i, Ki i))}
    (hinj : Function.Injective (algebraMap R (∀ i, Ki i)))
    (hsep : ∀ i : ι, ∃ x : R,
      (algebraMap R (∀ j, Ki j) x) i ≠ 0 ∧ ∀ j, j ≠ i → (algebraMap R (∀ j, Ki j) x) j = 0)
    (hfaith : IsFaithfulTrace (blockGMATrace (d₁ := d₁) (d₂ := d₂) hBC hinj)) :
    Module.Finite R B ∧ Module.Finite R C := by
  have hsupp : ∀ i : ι, (∀ b ∈ B, b i = 0) ↔ (∀ c ∈ C, c i = 0) := fun i ↦
    ⟨fun hb ↦ (eq_zero_of_isFaithfulTrace_of_mul_eq_zero hinj hsep hfaith
        fun b hbB _ _ ↦ by simp [hb b hbB]).2,
     fun hc ↦ (eq_zero_of_isFaithfulTrace_of_mul_eq_zero hinj hsep hfaith
        fun _ _ c hcC ↦ by simp [hc c hcC]).1⟩
  exact ⟨module_finite_left_of_mul_range hinj hBC hsupp,
    module_finite_right_of_mul_range hinj hBC hsupp⟩
end FiniteGen
end MinimalPrimeAndFiniteGen

/-! ### 4. Reducibility ideal, mod-`I` diagonal block splitting, and Gaussian-elimination units -/

section ModISplitting
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K}

/-- The reducibility ideal of `(B, C)`: the ideal of all `r : R` whose image `algebraMap R K r`
belongs to the product submodule `B * C ≤ K`. -/
def reducibilityIdeal (B C : Submodule R K) : Ideal R := (B * C).comap (Algebra.linearMap R K)

/-- Definitional characterization of `reducibilityIdeal B C`. -/
theorem reducibilityIdeal_def (B C : Submodule R K) :
    reducibilityIdeal B C = (B * C).comap (Algebra.linearMap R K) := rfl

@[simp, grind =] theorem mem_reducibilityIdeal_iff {r : R} :
    r ∈ reducibilityIdeal B C ↔ algebraMap R K r ∈ B * C := Iff.rfl

/-- If `b ∈ B`, `c ∈ C`, and `algebraMap R K r = b * c`, then `r ∈ reducibilityIdeal B C`. -/
theorem mem_reducibilityIdeal_of_eq_mul {b c : K} {r : R}
    (hb : b ∈ B) (hc : c ∈ C) (hr : algebraMap R K r = b * c) : r ∈ reducibilityIdeal B C := by
  rw [mem_reducibilityIdeal_iff, hr]; exact Submodule.mul_mem_mul hb hc

private lemma blockGMADiagLeft_mul_sub_mem_reducibilityIdeal
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x y : blockGMA d₁ d₂ B C hBC) (i j : d₁) :
    blockGMADiagLeft (x * y) i j - (blockGMADiagLeft x * blockGMADiagLeft y) i j ∈
      reducibilityIdeal B C := by
  rw [mem_reducibilityIdeal_iff, map_sub, algebraMap_blockGMADiagLeft]
  have hxy : (x * y).1 (.inl i) (.inl j) =
      (∑ k : d₁, x.1 (.inl i) (.inl k) * y.1 (.inl k) (.inl j)) +
      (∑ k : d₂, x.1 (.inl i) (.inr k) * y.1 (.inr k) (.inl j)) := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hdiag : algebraMap R K ((blockGMADiagLeft x * blockGMADiagLeft y) i j) =
      ∑ k : d₁, x.1 (.inl i) (.inl k) * y.1 (.inl k) (.inl j) := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hxy, hdiag, add_sub_cancel_left]
  exact (B * C).sum_mem fun k _ ↦
    Submodule.mul_mem_mul ((mem_blockGMA_iff.mp x.2).2.1 i k) ((mem_blockGMA_iff.mp y.2).2.2.1 k j)

private lemma blockGMADiagRight_mul_sub_mem_reducibilityIdeal
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x y : blockGMA d₁ d₂ B C hBC) (i j : d₂) :
    blockGMADiagRight (x * y) i j - (blockGMADiagRight x * blockGMADiagRight y) i j ∈
      reducibilityIdeal B C := by
  rw [mem_reducibilityIdeal_iff, map_sub, algebraMap_blockGMADiagRight]
  have hxy : (x * y).1 (.inr i) (.inr j) =
      (∑ k : d₁, x.1 (.inr i) (.inl k) * y.1 (.inl k) (.inr j)) +
      (∑ k : d₂, x.1 (.inr i) (.inr k) * y.1 (.inr k) (.inr j)) := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hdiag : algebraMap R K ((blockGMADiagRight x * blockGMADiagRight y) i j) =
      ∑ k : d₂, x.1 (.inr i) (.inr k) * y.1 (.inr k) (.inr j) := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hxy, hdiag, add_sub_cancel_right]
  refine (B * C).sum_mem fun k _ ↦ ?_
  have hb : y.1 (.inl k) (.inr j) ∈ B := (mem_blockGMA_iff.mp y.2).2.1 k j
  have hc : x.1 (.inr i) (.inl k) ∈ C := (mem_blockGMA_iff.mp x.2).2.2.1 i k
  have hcomm : x.1 (.inr i) (.inl k) * y.1 (.inl k) (.inr j) =
      y.1 (.inl k) (.inr j) * x.1 (.inr i) (.inl k) := mul_comm _ _
  rw [hcomm]; exact Submodule.mul_mem_mul hb hc

private lemma blockGMADiagLeft_one {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) :
    blockGMADiagLeft (1 : blockGMA d₁ d₂ B C hBC) = 1 := by
  ext i j; apply hinj; by_cases h : i = j <;> [subst h; skip] <;> simp [Matrix.one_apply_ne, *]

private lemma blockGMADiagRight_one {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) :
    blockGMADiagRight (1 : blockGMA d₁ d₂ B C hBC) = 1 := by
  ext i j; apply hinj; by_cases h : i = j <;> [subst h; skip] <;> simp [Matrix.one_apply_ne, *]

/-- Mod-`I` upper-left diagonal block `R`-algebra homomorphism
`blockGMA d₁ d₂ B C hBC →ₐ[R] Matrix d₁ d₁ (R ⧸ I)` when `reducibilityIdeal B C ≤ I` and
`algebraMap R K` is injective. -/
noncomputable def blockGMADiagLeftMod
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) :
    blockGMA d₁ d₂ B C hBC →ₐ[R] Matrix d₁ d₁ (R ⧸ I) where
  toFun x := (blockGMADiagLeft x).map (Ideal.Quotient.mk I)
  map_one' := by
    ext i j; rw [Matrix.map_apply, blockGMADiagLeft_one hinj]
    by_cases h : i = j <;> [subst h; skip] <;> simp [Matrix.one_apply_ne, *]
  map_mul' x y := by
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply]
    have hsub : Ideal.Quotient.mk I
        (blockGMADiagLeft (x * y) i j - (blockGMADiagLeft x * blockGMADiagLeft y) i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hI (blockGMADiagLeft_mul_sub_mem_reducibilityIdeal x y _ _))
    rw [map_sub, sub_eq_zero] at hsub; simpa [Matrix.mul_apply, map_sum, map_mul] using hsub
  map_zero' := by ext i j; simp [blockGMADiagLeft_zero hinj]
  map_add' x y := by ext i j; simp [blockGMADiagLeft_add hinj]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, blockGMADiagLeft_smul hinj, blockGMADiagLeft_one hinj,
      Algebra.algebraMap_eq_smul_one]
    ext i j; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases h : i = j
    · subst h; simp [Algebra.smul_def]
    · simp [Matrix.one_apply_ne, h]

/-- Mod-`I` lower-right diagonal block `R`-algebra homomorphism
`blockGMA d₁ d₂ B C hBC →ₐ[R] Matrix d₂ d₂ (R ⧸ I)` when `reducibilityIdeal B C ≤ I` and
`algebraMap R K` is injective. -/
noncomputable def blockGMADiagRightMod
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) :
    blockGMA d₁ d₂ B C hBC →ₐ[R] Matrix d₂ d₂ (R ⧸ I) where
  toFun x := (blockGMADiagRight x).map (Ideal.Quotient.mk I)
  map_one' := by
    ext i j; rw [Matrix.map_apply, blockGMADiagRight_one hinj]
    by_cases h : i = j <;> [subst h; skip] <;> simp [Matrix.one_apply_ne, *]
  map_mul' x y := by
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply]
    have hsub : Ideal.Quotient.mk I
        (blockGMADiagRight (x * y) i j - (blockGMADiagRight x * blockGMADiagRight y) i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hI (blockGMADiagRight_mul_sub_mem_reducibilityIdeal x y _ _))
    rw [map_sub, sub_eq_zero] at hsub; simpa [Matrix.mul_apply, map_sum, map_mul] using hsub
  map_zero' := by ext i j; simp [blockGMADiagRight_zero hinj]
  map_add' x y := by ext i j; simp [blockGMADiagRight_add hinj]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, blockGMADiagRight_smul hinj, blockGMADiagRight_one hinj,
      Algebra.algebraMap_eq_smul_one]
    ext i j; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases h : i = j
    · subst h; simp [Algebra.smul_def]
    · simp [Matrix.one_apply_ne, h]

@[simp, grind =] theorem blockGMADiagLeftMod_apply
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (x : blockGMA d₁ d₂ B C hBC) (i j : d₁) :
    blockGMADiagLeftMod hinj hI x i j = Ideal.Quotient.mk I (blockGMADiagLeft x i j) := rfl

@[simp, grind =] theorem blockGMADiagRightMod_apply
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (x : blockGMA d₁ d₂ B C hBC) (i j : d₂) :
    blockGMADiagRightMod hinj hI x i j = Ideal.Quotient.mk I (blockGMADiagRight x i j) := rfl

/-- The traces of `blockGMADiagLeftMod` and `blockGMADiagRightMod` sum to
`Ideal.Quotient.mk I ∘ blockGMATrace`. -/
theorem trace_blockGMADiag_add {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K)) {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (x : blockGMA d₁ d₂ B C hBC) :
    (blockGMADiagLeftMod hinj hI x).trace + (blockGMADiagRightMod hinj hI x).trace =
      Ideal.Quotient.mk I (blockGMATrace hBC hinj x) := by
  simp [blockGMATrace_def, Matrix.trace, Matrix.diag, map_add, map_sum]

/-- Conjugation by any unit `u : (blockGMA d₁ d₂ B C hBC)ˣ` induces an `R`-algebra automorphism
`x ↦ ↑u⁻¹ * x * ↑u` of `blockGMA d₁ d₂ B C hBC`. -/
def blockGMAConjAlgEquiv {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (u : (blockGMA d₁ d₂ B C hBC)ˣ) : blockGMA d₁ d₂ B C hBC ≃ₐ[R] blockGMA d₁ d₂ B C hBC where
  toFun x := (↑u⁻¹ : blockGMA d₁ d₂ B C hBC) * x * (u : blockGMA d₁ d₂ B C hBC)
  invFun x := (u : blockGMA d₁ d₂ B C hBC) * x * (↑u⁻¹ : blockGMA d₁ d₂ B C hBC)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul]

@[simp, grind =] theorem blockGMAConjAlgEquiv_apply
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (u : (blockGMA d₁ d₂ B C hBC)ˣ) (x : blockGMA d₁ d₂ B C hBC) :
    blockGMAConjAlgEquiv u x =
      (↑u⁻¹ : blockGMA d₁ d₂ B C hBC) * x * (u : blockGMA d₁ d₂ B C hBC) := rfl

@[simp, grind =] theorem blockGMAConjAlgEquiv_symm_apply
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (u : (blockGMA d₁ d₂ B C hBC)ˣ) (x : blockGMA d₁ d₂ B C hBC) :
    (blockGMAConjAlgEquiv u).symm x =
      (u : blockGMA d₁ d₂ B C hBC) * x * (↑u⁻¹ : blockGMA d₁ d₂ B C hBC) := rfl

/-- Conjugation by a unit of `blockGMA d₁ d₂ B C hBC` preserves `blockGMATrace`. -/
theorem blockGMATrace_blockGMAConjAlgEquiv
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    (u : (blockGMA d₁ d₂ B C hBC)ˣ) (x : blockGMA d₁ d₂ B C hBC) :
    blockGMATrace hBC hinj (blockGMAConjAlgEquiv u x) = blockGMATrace hBC hinj x := by
  rw [blockGMAConjAlgEquiv_apply, blockGMATrace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
end ModISplitting

section GaussElimUnit
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {B C : Submodule R K}

/-- Explicit `4 × 4` block `(2, 2)` Gaussian-elimination matrix
`[[1, 0, b₁₃, 0], [r₂₁, 1, b₂₃, 0], [0, 0, 1, 0], [c₄₁, c₄₂, r₄₃, 1]]` inside
`blockGMA (Fin 2) (Fin 2) B C hBC`. -/
def gaussElimBlockGMA {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (r₂₁ r₄₃ : R) (b₁₃ b₂₃ : B) (c₄₁ c₄₂ : C) : blockGMA (Fin 2) (Fin 2) B C hBC :=
  blockGMAMk
    (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then r₂₁ else 0)
    (Matrix.of fun i j : Fin 2 ↦ if j = 0 then (if i = 0 then b₁₃ else b₂₃) else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 then (if j = 0 then c₄₁ else c₄₂) else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then r₄₃ else 0)

/-- Explicit Gaussian-elimination unit in `(blockGMA (Fin 2) (Fin 2) B C hBC)ˣ` for
`M = [[1, 0, b₁₃, 0], [r₂₁, 1, b₂₃, 0], [0, 0, 1, 0], [c₄₁, c₄₂, r₄₃, 1]]`. -/
noncomputable def gaussElimBlockGMAUnit
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (r₂₁ r₄₃ : R) (b₁₃ b₂₃ : B) (c₄₁ c₄₂ : C) : (blockGMA (Fin 2) (Fin 2) B C hBC)ˣ where
  val := gaussElimBlockGMA r₂₁ r₄₃ b₁₃ b₂₃ c₄₁ c₄₂
  inv := blockGMAMk
    (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -r₂₁ else 0)
    (Matrix.of fun i j : Fin 2 ↦ if j = 0 then (if i = 0 then -b₁₃ else r₂₁ • b₁₃ - b₂₃) else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 then (if j = 0 then r₂₁ • c₄₂ - c₄₁ else -c₄₂) else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then
      -r₄₃ + Classical.choose (hBC b₁₃.1 b₁₃.2 c₄₁.1 c₄₁.2) +
        Classical.choose (hBC b₂₃.1 b₂₃.2 c₄₂.1 c₄₂.2) -
        r₂₁ * Classical.choose (hBC b₁₃.1 b₁₃.2 c₄₂.1 c₄₂.2) else 0)
  val_inv := by
    have h₁₁ := Classical.choose_spec (hBC b₁₃.1 b₁₃.2 c₄₁.1 c₄₁.2)
    have h₂₂ := Classical.choose_spec (hBC b₂₃.1 b₂₃.2 c₄₂.1 c₄₂.2)
    have h₁₂ := Classical.choose_spec (hBC b₁₃.1 b₁₃.2 c₄₂.1 c₄₂.2)
    apply Subtype.ext; ext p q
    rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [gaussElimBlockGMA, blockGMAMk, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Algebra.smul_def, h₁₁, h₂₂, h₁₂] <;> ring
  inv_val := by
    have h₁₁ := Classical.choose_spec (hBC b₁₃.1 b₁₃.2 c₄₁.1 c₄₁.2)
    have h₂₂ := Classical.choose_spec (hBC b₂₃.1 b₂₃.2 c₄₂.1 c₄₂.2)
    have h₁₂ := Classical.choose_spec (hBC b₁₃.1 b₁₃.2 c₄₂.1 c₄₂.2)
    apply Subtype.ext; ext p q
    rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [gaussElimBlockGMA, blockGMAMk, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Algebra.smul_def, h₁₁, h₂₂, h₁₂] <;> ring

@[simp, grind =] theorem coe_gaussElimBlockGMAUnit
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (r₂₁ r₄₃ : R) (b₁₃ b₂₃ : B) (c₄₁ c₄₂ : C) :
    (gaussElimBlockGMAUnit (hBC := hBC) r₂₁ r₄₃ b₁₃ b₂₃ c₄₁ c₄₂ :
      blockGMA (Fin 2) (Fin 2) B C hBC) = gaussElimBlockGMA r₂₁ r₄₃ b₁₃ b₂₃ c₄₁ c₄₂ := rfl

/-- Over a local ring `R` with `reducibilityIdeal B C ≤ IsLocalRing.maximalIdeal R`, the
off-diagonal perturbation `[[1, 0, b₁₃, 0], [0, 1, b₂₃, 0], [c₃₁, c₃₂, 1, 0], [0, 0, 0, 1]]`
whose determinant `1 - (b₁₃ * c₃₁ + b₂₃ * c₃₂)` is a unit in `R` defines a unit in
`(blockGMA (Fin 2) (Fin 2) B C hBC)ˣ`. -/
noncomputable def gaussElimBlockGMAUnitOfLocal
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)} [IsLocalRing R]
    (hloc : reducibilityIdeal B C ≤ IsLocalRing.maximalIdeal R)
    (b₁₃ b₂₃ : B) (c₃₁ c₃₂ : C) : (blockGMA (Fin 2) (Fin 2) B C hBC)ˣ := by
  classical
  let r₀₀ := Classical.choose (hBC b₁₃.1 b₁₃.2 c₃₁.1 c₃₁.2)
  let r₀₁ := Classical.choose (hBC b₁₃.1 b₁₃.2 c₃₂.1 c₃₂.2)
  let r₁₀ := Classical.choose (hBC b₂₃.1 b₂₃.2 c₃₁.1 c₃₁.2)
  let r₁₁ := Classical.choose (hBC b₂₃.1 b₂₃.2 c₃₂.1 c₃₂.2)
  have hr₀₀ : algebraMap R K r₀₀ = b₁₃.1 * c₃₁.1 := Classical.choose_spec (hBC _ b₁₃.2 _ c₃₁.2)
  have hr₀₁ : algebraMap R K r₀₁ = b₁₃.1 * c₃₂.1 := Classical.choose_spec (hBC _ b₁₃.2 _ c₃₂.2)
  have hr₁₀ : algebraMap R K r₁₀ = b₂₃.1 * c₃₁.1 := Classical.choose_spec (hBC _ b₂₃.2 _ c₃₁.2)
  have hr₁₁ : algebraMap R K r₁₁ = b₂₃.1 * c₃₂.1 := Classical.choose_spec (hBC _ b₂₃.2 _ c₃₂.2)
  have hu : IsUnit (1 - (r₀₀ + r₁₁)) := by
    apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self (1 - (r₀₀ + r₁₁)); rw [sub_sub_cancel]
    exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.add_mem _
      (hloc (mem_reducibilityIdeal_of_eq_mul b₁₃.2 c₃₁.2 hr₀₀))
      (hloc (mem_reducibilityIdeal_of_eq_mul b₂₃.2 c₃₂.2 hr₁₁)))
  let uinv : R := (↑hu.unit⁻¹ : R)
  have hK : algebraMap R K uinv * (1 - (b₁₃.1 * c₃₁.1 + b₂₃.1 * c₃₂.1)) = 1 := by
    rw [← hr₀₀, ← hr₁₁, ← map_add, ← map_one (algebraMap R K), ← map_sub, ← map_mul,
      show uinv * (1 - (r₀₀ + r₁₁)) = 1 from hu.unit.inv_mul, map_one]
  refine
    { val := blockGMAMk 1
        (Matrix.of fun i j : Fin 2 ↦ if j = 0 then (if i = 0 then b₁₃ else b₂₃) else 0)
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then c₃₁ else c₃₂) else 0) 1
      inv := blockGMAMk
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 + uinv * r₀₀ else uinv * r₀₁)
          else (if j = 0 then uinv * r₁₀ else 1 + uinv * r₁₁))
        (Matrix.of fun i j : Fin 2 ↦
          if j = 0 then (if i = 0 then -(uinv • b₁₃) else -(uinv • b₂₃)) else 0)
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then -(uinv • c₃₁) else -(uinv • c₃₂)) else 0)
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then uinv else if i = 1 ∧ j = 1 then 1 else 0)
      val_inv := ?_, inv_val := ?_ }
  · apply Subtype.ext; ext p q
    rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [blockGMAMk, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Algebra.smul_def, hr₀₀, hr₀₁, hr₁₀, hr₁₁]
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · linear_combination -c₃₁.1 * hK
    · linear_combination -c₃₂.1 * hK
    · linear_combination hK
  · apply Subtype.ext; ext p q
    rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [blockGMAMk, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Algebra.smul_def, hr₀₀, hr₀₁, hr₁₀, hr₁₁]
    · ring
    · ring
    · ring
    · ring
    · linear_combination -b₁₃.1 * hK
    · linear_combination -b₂₃.1 * hK
    · linear_combination hK
end GaussElimUnit

/-! ### 5. Bellaïche–Chenevier extension 1-cocycles, injectivity, and strict local condition -/

section ExtensionCocycle
section MatAction
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {M : Type*} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- Left multiplication of `A : Matrix d₁ d₁ S` on `X : Matrix d₁ d₂ M`. -/
def matMulLeft {d₁ d₂ : Type*} [Fintype d₁] (A : Matrix d₁ d₁ S) (X : Matrix d₁ d₂ M) :
    Matrix d₁ d₂ M := Matrix.of fun i j ↦ ∑ k : d₁, A i k • X k j

/-- Right multiplication of `X : Matrix d₁ d₂ M` by `D : Matrix d₂ d₂ S`. -/
def matMulRight {d₁ d₂ : Type*} [Fintype d₂] (X : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) :
    Matrix d₁ d₂ M := Matrix.of fun i j ↦ ∑ k : d₂, D k j • X i k

@[simp, grind =] theorem matMulLeft_apply {d₁ d₂ : Type*} [Fintype d₁]
    (A : Matrix d₁ d₁ S) (X : Matrix d₁ d₂ M) (i : d₁) (j : d₂) :
    matMulLeft A X i j = ∑ k : d₁, A i k • X k j := rfl

@[simp, grind =] theorem matMulRight_apply {d₁ d₂ : Type*} [Fintype d₂]
    (X : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) (i : d₁) (j : d₂) :
    matMulRight X D i j = ∑ k : d₂, D k j • X i k := rfl

private lemma matMulLeft_one {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] (X : Matrix d₁ d₂ M) :
    matMulLeft (1 : Matrix d₁ d₁ S) X = X := by ext i j; simp [Matrix.one_apply]

private lemma matMulRight_one {d₁ d₂ : Type*} [Fintype d₂] [DecidableEq d₂] (X : Matrix d₁ d₂ M) :
    matMulRight X (1 : Matrix d₂ d₂ S) = X := by ext i j; simp [Matrix.one_apply]

private lemma matMulLeft_mul {d₁ d₂ : Type*} [Fintype d₁]
    (A₁ A₂ : Matrix d₁ d₁ S) (X : Matrix d₁ d₂ M) :
    matMulLeft (A₁ * A₂) X = matMulLeft A₁ (matMulLeft A₂ X) := by
  ext i j; simp only [matMulLeft_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]; rw [Finset.sum_comm]

private lemma matMulRight_mul {d₁ d₂ : Type*} [Fintype d₂]
    (X : Matrix d₁ d₂ M) (D₁ D₂ : Matrix d₂ d₂ S) :
    matMulRight X (D₁ * D₂) = matMulRight (matMulRight X D₁) D₂ := by
  ext i j; simp only [matMulRight_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_smul]

private lemma matMulLeft_matMulRight_comm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (A : Matrix d₁ d₁ S) (X : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) :
    matMulLeft A (matMulRight X D) = matMulRight (matMulLeft A X) D := by
  ext i j; simp only [matMulLeft_apply, matMulRight_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

private lemma matMulLeft_add {d₁ d₂ : Type*} [Fintype d₁]
    (A : Matrix d₁ d₁ S) (X Y : Matrix d₁ d₂ M) :
    matMulLeft A (X + Y) = matMulLeft A X + matMulLeft A Y := by
  ext i j; simp [smul_add, Finset.sum_add_distrib]

private lemma matMulRight_add {d₁ d₂ : Type*} [Fintype d₂]
    (X Y : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) :
    matMulRight (X + Y) D = matMulRight X D + matMulRight Y D := by
  ext i j; simp [smul_add, Finset.sum_add_distrib]

private lemma matMulLeft_smul {d₁ d₂ : Type*} [Fintype d₁]
    (A : Matrix d₁ d₁ S) (r : R) (X : Matrix d₁ d₂ M) :
    matMulLeft A (r • X) = r • matMulLeft A X := by
  ext i j; simp only [matMulLeft_apply, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← algebraMap_smul S r (X k j), ← algebraMap_smul S r (A i k • X k j), smul_comm]

private lemma matMulRight_smul {d₁ d₂ : Type*} [Fintype d₂]
    (r : R) (X : Matrix d₁ d₂ M) (D : Matrix d₂ d₂ S) :
    matMulRight (r • X) D = r • matMulRight X D := by
  ext i j; simp only [matMulRight_apply, Matrix.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← algebraMap_smul S r (X i k), ← algebraMap_smul S r (D k j • X i k), smul_comm]
end MatAction

/-- Bundled `d₁ × d₂` matrix carrier `Matrix d₁ d₂ M` equipped with the adjoint `G`-action
`g • X = ⟨ρ₁(g) * X * ρ₂(g)⁻¹⟩` attached to diagonal representations `ρ₁ : G →* GL d₁ S` and
`ρ₂ : G →* GL d₂ S`. -/
@[ext] structure BlockGMAAdjoint {S G : Type*} [CommRing S] [Group G] {d₁ d₂ : Type*}
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S)
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S) (M : Type*) where
  /-- Construct an element of `BlockGMAAdjoint ρ₁ ρ₂ M` from a `d₁ × d₂` matrix. -/
  ofMatrix ::
  /-- Underlying `d₁ × d₂` matrix with entries in `M`. -/
  toMatrix : Matrix d₁ d₂ M

namespace BlockGMAAdjoint
section AddGroup
variable {S G : Type*} [CommRing S] [Group G]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S}
  {M : Type*} [AddCommGroup M]

/-- Pointwise additive commutative group structure on `BlockGMAAdjoint ρ₁ ρ₂ M`. -/
instance instAddCommGroup : AddCommGroup (BlockGMAAdjoint ρ₁ ρ₂ M) where
  add x y := ⟨x.toMatrix + y.toMatrix⟩; zero := ⟨0⟩; neg x := ⟨-x.toMatrix⟩
  sub x y := ⟨x.toMatrix - y.toMatrix⟩; nsmul k x := ⟨k • x.toMatrix⟩; zsmul k x := ⟨k • x.toMatrix⟩
  add_assoc _ _ _ := BlockGMAAdjoint.ext (add_assoc _ _ _)
  zero_add _ := BlockGMAAdjoint.ext (zero_add _)
  add_zero _ := BlockGMAAdjoint.ext (add_zero _)
  nsmul_zero _ := BlockGMAAdjoint.ext (zero_smul ℕ _)
  nsmul_succ _ _ := BlockGMAAdjoint.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := BlockGMAAdjoint.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := BlockGMAAdjoint.ext (zero_zsmul _)
  zsmul_succ' _ _ := BlockGMAAdjoint.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := BlockGMAAdjoint.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := BlockGMAAdjoint.ext (neg_add_cancel _)
  add_comm _ _ := BlockGMAAdjoint.ext (add_comm _ _)

@[simp, grind =] theorem toMatrix_zero : (0 : BlockGMAAdjoint ρ₁ ρ₂ M).toMatrix = 0 := rfl

@[simp, grind =] theorem toMatrix_add (x y : BlockGMAAdjoint ρ₁ ρ₂ M) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl

@[simp, grind =] theorem toMatrix_sub (x y : BlockGMAAdjoint ρ₁ ρ₂ M) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl
end AddGroup

section ModuleR
variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Entrywise `R`-module structure on `BlockGMAAdjoint ρ₁ ρ₂ M`. -/
instance instModuleR : Module R (BlockGMAAdjoint ρ₁ ρ₂ M) where
  smul r x := ⟨r • x.toMatrix⟩
  one_smul _ := BlockGMAAdjoint.ext (one_smul R _)
  mul_smul _ _ _ := BlockGMAAdjoint.ext (mul_smul _ _ _)
  smul_zero _ := BlockGMAAdjoint.ext (smul_zero _)
  smul_add _ _ _ := BlockGMAAdjoint.ext (smul_add _ _ _)
  add_smul _ _ _ := BlockGMAAdjoint.ext (add_smul _ _ _)
  zero_smul _ := BlockGMAAdjoint.ext (zero_smul R _)

@[simp, grind =] theorem toMatrix_smul (r : R) (x : BlockGMAAdjoint ρ₁ ρ₂ M) :
    (r • x).toMatrix = r • x.toMatrix := rfl
end ModuleR

section GroupAction
variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S}
  {M : Type*} [AddCommGroup M] [Module S M]

/-- Adjoint `G`-action `g • X = ⟨ρ₁(g) * X * ρ₂(g)⁻¹⟩` on `BlockGMAAdjoint ρ₁ ρ₂ M`. -/
instance instDistribMulAction : DistribMulAction G (BlockGMAAdjoint ρ₁ ρ₂ M) where
  smul g x := ⟨matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) x.toMatrix)
    (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S)⟩
  one_smul x := BlockGMAAdjoint.ext <| by
    change matMulRight (matMulLeft (ρ₁ 1 : Matrix d₁ d₁ S) x.toMatrix)
      (↑(ρ₂ 1)⁻¹ : Matrix d₂ d₂ S) = x.toMatrix
    have h1 : (ρ₁ 1 : Matrix d₁ d₁ S) = 1 := by rw [map_one]; rfl
    have h2 : (↑(ρ₂ 1)⁻¹ : Matrix d₂ d₂ S) = 1 := by rw [map_one, inv_one]; rfl
    rw [h1, h2, matMulLeft_one, matMulRight_one]
  mul_smul g h x := BlockGMAAdjoint.ext <| by
    change matMulRight (matMulLeft (ρ₁ (g * h) : Matrix d₁ d₁ S) x.toMatrix)
        (↑(ρ₂ (g * h))⁻¹ : Matrix d₂ d₂ S) =
      matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S)
        (matMulRight (matMulLeft (ρ₁ h : Matrix d₁ d₁ S) x.toMatrix)
          (↑(ρ₂ h)⁻¹ : Matrix d₂ d₂ S))) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S)
    have h1 : (ρ₁ (g * h) : Matrix d₁ d₁ S) =
        (ρ₁ g : Matrix d₁ d₁ S) * (ρ₁ h : Matrix d₁ d₁ S) := by rw [map_mul]; rfl
    have h2 : (↑(ρ₂ (g * h))⁻¹ : Matrix d₂ d₂ S) =
        (↑(ρ₂ h)⁻¹ : Matrix d₂ d₂ S) * (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) := by
      rw [map_mul, _root_.mul_inv_rev]; rfl
    rw [h1, h2, matMulLeft_mul, matMulLeft_matMulRight_comm, matMulRight_mul]
  smul_zero g := BlockGMAAdjoint.ext <| by
    change matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) 0) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) = 0
    ext i j; simp
  smul_add g x y := BlockGMAAdjoint.ext <| by
    change matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) (x.toMatrix + y.toMatrix))
        (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) =
      matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) x.toMatrix) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) +
      matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) y.toMatrix) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S)
    rw [matMulLeft_add, matMulRight_add]

@[simp, grind =] theorem toMatrix_smul_group (g : G) (x : BlockGMAAdjoint ρ₁ ρ₂ M) :
    (g • x).toMatrix =
      matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) x.toMatrix) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) :=
  rfl

/-- The adjoint `G`-action commutes with `R`-scalar multiplication. -/
instance instSMulCommClass [Module R M] [IsScalarTower R S M] :
    SMulCommClass G R (BlockGMAAdjoint ρ₁ ρ₂ M) where
  smul_comm g r x := BlockGMAAdjoint.ext <| by
    change matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) (r • x.toMatrix))
        (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) =
      r • matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) x.toMatrix) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S)
    rw [matMulLeft_smul (R := R), matMulRight_smul (R := R)]
end GroupAction
end BlockGMAAdjoint

section CocycleDefs
variable {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S]
  [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {M : Type*} [AddCommGroup M] [Module S M] [Module R M]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}

/-- Ring homomorphism `R ⧸ I →+* S` induced by `algebraMap R S` when `I` annihilates `S`. -/
def quotToBase {I : Ideal R} (hIS : ∀ r ∈ I, algebraMap R S r = 0) : R ⧸ I →+* S :=
  Ideal.Quotient.lift I (algebraMap R S) hIS

@[simp, grind =] theorem quotToBase_mk {I : Ideal R}
    (hIS : ∀ r ∈ I, algebraMap R S r = 0) (r : R) :
    quotToBase hIS (Ideal.Quotient.mk I r) = algebraMap R S r := rfl

/-- Upper-left diagonal representation `ρ₁ : G →* GL d₁ S` induced by `ρ`. -/
noncomputable def blockGMADiagLeftRep (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) : G →* Matrix.GeneralLinearGroup d₁ S :=
  (((quotToBase hIS).mapMatrix.toMonoidHom.comp
    (blockGMADiagLeftMod hinj hI).toRingHom.toMonoidHom).comp
    ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)).toHomUnits

/-- Lower-right diagonal representation `ρ₂ : G →* GL d₂ S` induced by `ρ`. -/
noncomputable def blockGMADiagRightRep (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) : G →* Matrix.GeneralLinearGroup d₂ S :=
  (((quotToBase hIS).mapMatrix.toMonoidHom.comp
    (blockGMADiagRightMod hinj hI).toRingHom.toMonoidHom).comp
    ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)).toHomUnits

@[simp, grind =] theorem coe_blockGMADiagLeftRep (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (g : G) (i j : d₁) :
    (blockGMADiagLeftRep hinj hI hIS ρ g : Matrix d₁ d₁ S) i j =
      algebraMap R S (blockGMADiagLeft (ρ g : blockGMA d₁ d₂ B C hBC) i j) := rfl

@[simp, grind =] theorem coe_blockGMADiagRightRep (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (g : G) (i j : d₂) :
    (blockGMADiagRightRep hinj hI hIS ρ g : Matrix d₂ d₂ S) i j =
      algebraMap R S (blockGMADiagRight (ρ g : blockGMA d₁ d₂ B C hBC) i j) := rfl

/-- Explicit Bellaïche–Chenevier extension `1`-cochain `c_φ(g) = ⟨φ(b(g)) * ρ₂(g)⁻¹⟩` in
`BlockGMAAdjoint ρ₁ ρ₂ M` attached to `φ : B →ₗ[R] M`. -/
noncomputable def gmaCocycle (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) (g : G) :
    BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
      (blockGMADiagRightRep hinj hI hIS ρ) M :=
  ⟨matMulRight ((blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ)
    (↑(blockGMADiagRightRep hinj hI hIS ρ g)⁻¹ : Matrix d₂ d₂ S)⟩

/-- Definitional equation for `gmaCocycle`. -/
theorem gmaCocycle_def (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) (g : G) :
    gmaCocycle hinj hI hIS ρ φ g =
      ⟨matMulRight ((blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ)
        (↑(blockGMADiagRightRep hinj hI hIS ρ g)⁻¹ : Matrix d₂ d₂ S)⟩ := rfl

@[simp, grind =] theorem toMatrix_gmaCocycle (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) (g : G) :
    (gmaCocycle hinj hI hIS ρ φ g).toMatrix =
      matMulRight ((blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ)
        (↑(blockGMADiagRightRep hinj hI hIS ρ g)⁻¹ : Matrix d₂ d₂ S) := rfl

private lemma blockGMAUpperRight_mul (x y : blockGMA d₁ d₂ B C hBC) (i : d₁) (j : d₂) :
    blockGMAUpperRight (x * y) i j =
      (∑ k : d₁, blockGMADiagLeft x i k • blockGMAUpperRight y k j) +
      (∑ k : d₂, blockGMADiagRight y k j • blockGMAUpperRight x i k) := by
  apply Subtype.ext
  have hcoe : (blockGMAUpperRight (x * y) i j : K) =
      (∑ k : d₁, x.1 (.inl i) (.inl k) * y.1 (.inl k) (.inr j)) +
      (∑ k : d₂, x.1 (.inl i) (.inr k) * y.1 (.inr k) (.inr j)) := by
    simp [coe_blockGMAUpperRight, Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : B.subtype (∑ k : d₁, blockGMADiagLeft x i k • blockGMAUpperRight y k j) =
      ∑ k : d₁, x.1 (.inl i) (.inl k) * y.1 (.inl k) (.inr j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def]
  have h2 : B.subtype (∑ k : d₂, blockGMADiagRight y k j • blockGMAUpperRight x i k) =
      ∑ k : d₂, x.1 (.inl i) (.inr k) * y.1 (.inr k) (.inr j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def, mul_comm]
  rw [hcoe, Submodule.coe_add]; exact congrArg₂ (· + ·) h1.symm h2.symm

private lemma gl_inv_col_eq_zero_of_col_eq_zero (D : Matrix.GeneralLinearGroup d₂ S) (j : d₂)
    (hD : ∀ k : d₂, k ≠ j → (D : Matrix d₂ d₂ S) k j = 0) :
    ∀ k : d₂, k ≠ j → (↑D⁻¹ : Matrix d₂ d₂ S) k j = 0 := by
  have hAM : (↑D⁻¹ : Matrix d₂ d₂ S) * (D : Matrix d₂ d₂ S) = 1 := Units.inv_mul D
  have hMA : (D : Matrix d₂ d₂ S) * (↑D⁻¹ : Matrix d₂ d₂ S) = 1 := Units.mul_inv D
  have h1 : (↑D⁻¹ : Matrix d₂ d₂ S) j j * (D : Matrix d₂ d₂ S) j j = 1 := by
    have hjj := congrArg (fun Z : Matrix d₂ d₂ S ↦ Z j j) hAM
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j
      (fun l _ hlj ↦ by rw [hD l hlj, mul_zero]) (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hjj
    exact hjj
  let E : Matrix d₂ d₂ S :=
    Matrix.of fun p q ↦ if p = j ∧ q = j then (↑D⁻¹ : Matrix d₂ d₂ S) j j else 0
  have hME : ∀ p : d₂, ((D : Matrix d₂ d₂ S) * E) p j = (1 : Matrix d₂ d₂ S) p j := fun p ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun l _ hlj ↦ by simp [E, hlj]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [E, Matrix.of_apply, and_self, ↓reduceIte]
    by_cases hpj : p = j
    · subst hpj; rw [Matrix.one_apply_eq, mul_comm, h1]
    · rw [hD p hpj, zero_mul, Matrix.one_apply_ne hpj]
  intro k hkj
  have hAE := congrArg (fun Z : Matrix d₂ d₂ S ↦ ((↑D⁻¹ : Matrix d₂ d₂ S) * Z) k j) hMA
  rw [← mul_assoc, hAM, one_mul, Matrix.mul_apply] at hAE
  have hAE' : ∑ l : d₂, (↑D⁻¹ : Matrix d₂ d₂ S) k l * (1 : Matrix d₂ d₂ S) l j =
      ∑ l : d₂, (↑D⁻¹ : Matrix d₂ d₂ S) k l * ((D : Matrix d₂ d₂ S) * E) l j :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hME l]
  rw [hAE', ← Matrix.mul_apply, ← mul_assoc, hAM, one_mul] at hAE; simpa [E, hkj] using hAE

/-- **Strict Local Column-Vanishing Condition**: if on `H ≤ G`, column `j` of the upper-right
block of `ρ h` vanishes and `(ρ₂ h)⁻¹` has vanishing off-diagonal entries in column `j`, then
column `j` of `gmaCocycle` vanishes on `H`. -/
theorem gmaCocycle_col_eq_zero_of_upperRight_col_eq_zero
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) (H : Subgroup G) (j : d₂)
    (hUR : ∀ h ∈ H, ∀ i : d₁, blockGMAUpperRight (ρ h : blockGMA d₁ d₂ B C hBC) i j = 0)
    (hcol : ∀ h ∈ H, ∀ k : d₂, k ≠ j →
      (↑(blockGMADiagRightRep hinj hI hIS ρ h)⁻¹ : Matrix d₂ d₂ S) k j = 0)
    {h : G} (hh : h ∈ H) (i : d₁) :
    (gmaCocycle hinj hI hIS ρ φ h).toMatrix i j = 0 := by
  rw [toMatrix_gmaCocycle, matMulRight_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [hUR h hh i, hcol h hh k, *]

/-- **Strict Local Column-Vanishing from Coordinate-Line Stabilization**: if on `H ≤ G`, column `j`
of the upper-right block of `ρ h` vanishes and `ρ₂ h` fixes the `j`-th coordinate line, then
column `j` of `gmaCocycle` vanishes on `H`. -/
theorem gmaCocycle_col_eq_zero_of_diagRightRep_col_eq_zero
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) (H : Subgroup G) (j : d₂)
    (hUR : ∀ h ∈ H, ∀ i : d₁, blockGMAUpperRight (ρ h : blockGMA d₁ d₂ B C hBC) i j = 0)
    (hcol : ∀ h ∈ H, ∀ k : d₂, k ≠ j →
      (blockGMADiagRightRep hinj hI hIS ρ h : Matrix d₂ d₂ S) k j = 0)
    {h : G} (hh : h ∈ H) (i : d₁) :
    (gmaCocycle hinj hI hIS ρ φ h).toMatrix i j = 0 :=
  gmaCocycle_col_eq_zero_of_upperRight_col_eq_zero hinj hI hIS ρ φ H j hUR
    (fun h' hh' ↦ gl_inv_col_eq_zero_of_col_eq_zero _ j (hcol h' hh')) hh i
end CocycleDefs

section CocycleCohomology
variable {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S]
  [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}

/-- The Bellaïche–Chenevier cochain `gmaCocycle hinj hI hIS ρ φ` is an inhomogeneous `1`-cocycle
with values in `BlockGMAAdjoint ρ₁ ρ₂ M`. -/
theorem isOneCocycle_gmaCocycle {M : Type*} [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) :
    NumberTheory.IsOneCocycle G
      (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
        (blockGMADiagRightRep hinj hI hIS ρ) M)
      (gmaCocycle hinj hI hIS ρ φ) := by
  intro g h; apply BlockGMAAdjoint.ext
  let ρ₁ := blockGMADiagLeftRep hinj hI hIS ρ; let ρ₂ := blockGMADiagRightRep hinj hI hIS ρ
  have hUR : (blockGMAUpperRight (ρ (g * h) : blockGMA d₁ d₂ B C hBC)).map φ =
      matMulLeft (ρ₁ g : Matrix d₁ d₁ S)
        ((blockGMAUpperRight (ρ h : blockGMA d₁ d₂ B C hBC)).map φ) +
      matMulRight ((blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ)
        (ρ₂ h : Matrix d₂ d₂ S) := by
    ext i j
    have hmul : (ρ (g * h) : blockGMA d₁ d₂ B C hBC) =
        (ρ g : blockGMA d₁ d₂ B C hBC) * (ρ h : blockGMA d₁ d₂ B C hBC) := by
      rw [map_mul, Units.val_mul]
    simp only [Matrix.map_apply, hmul, blockGMAUpperRight_mul, map_add, map_sum, map_smul,
      Matrix.add_apply, matMulLeft_apply, matMulRight_apply, ρ₁, ρ₂, coe_blockGMADiagLeftRep,
      coe_blockGMADiagRightRep, algebraMap_smul]
  rw [BlockGMAAdjoint.toMatrix_add, BlockGMAAdjoint.toMatrix_smul_group,
    toMatrix_gmaCocycle, toMatrix_gmaCocycle, toMatrix_gmaCocycle]
  have hinv : (↑(ρ₂ (g * h))⁻¹ : Matrix d₂ d₂ S) =
      (↑(ρ₂ h)⁻¹ : Matrix d₂ d₂ S) * (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) := by
    rw [map_mul, _root_.mul_inv_rev]; rfl
  change matMulRight ((blockGMAUpperRight (ρ (g * h) : blockGMA d₁ d₂ B C hBC)).map φ)
      (↑(ρ₂ (g * h))⁻¹ : Matrix d₂ d₂ S) =
    matMulRight ((blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ)
      (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) +
    matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S)
      (matMulRight ((blockGMAUpperRight (ρ h : blockGMA d₁ d₂ B C hBC)).map φ)
        (↑(ρ₂ h)⁻¹ : Matrix d₂ d₂ S))) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S)
  rw [hUR, hinv, matMulRight_add, matMulRight_mul, matMulRight_mul]
  have hcancel : matMulRight
      (matMulRight ((blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ)
        (ρ₂ h : Matrix d₂ d₂ S)) (↑(ρ₂ h)⁻¹ : Matrix d₂ d₂ S) =
      (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ := by
    rw [← matMulRight_mul, show (ρ₂ h : Matrix d₂ d₂ S) * (↑(ρ₂ h)⁻¹ : Matrix d₂ d₂ S) = 1 from
      Units.mul_inv (ρ₂ h), matMulRight_one]
  rw [hcancel, add_comm, matMulLeft_matMulRight_comm]

/-- The `R`-linear Bellaïche–Chenevier extension `1`-cocycle map
`Hom_R(B, M) →ₗ[R] Z¹(G, BlockGMAAdjoint ρ₁ ρ₂ M)`. -/
noncomputable def gmaCocycleLinearMap (M : Type*) [AddCommGroup M] [Module S M]
    [Module R M] [IsScalarTower R S M] (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) :
    (B →ₗ[R] M) →ₗ[R]
      NumberTheory.oneCocycleSubmodule R G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M) where
  toFun φ := ⟨gmaCocycle hinj hI hIS ρ φ,
    NumberTheory.mem_oneCocycleSubmodule_iff.mpr (isOneCocycle_gmaCocycle hinj hI hIS ρ φ)⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext
    rw [Submodule.coe_add, Pi.add_apply, BlockGMAAdjoint.toMatrix_add,
      toMatrix_gmaCocycle, toMatrix_gmaCocycle, toMatrix_gmaCocycle, ← matMulRight_add]
    rfl
  map_smul' r φ := by
    apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext
    rw [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, BlockGMAAdjoint.toMatrix_smul,
      toMatrix_gmaCocycle, toMatrix_gmaCocycle, ← matMulRight_smul (R := R)]
    rfl

/-- The `R`-linear Bellaïche–Chenevier extension cohomology map
`Hom_R(B, M) →ₗ[R] H¹(G, BlockGMAAdjoint ρ₁ ρ₂ M)`. -/
noncomputable def gmaCocycleClass (M : Type*) [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) :
    (B →ₗ[R] M) →ₗ[R]
      NumberTheory.FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M) :=
  (NumberTheory.firstCohomologyLinearMk R G _).comp (gmaCocycleLinearMap M hinj hI hIS ρ)

@[simp, grind =] theorem gmaCocycleClass_apply {M : Type*} [AddCommGroup M] [Module S M]
    [Module R M] [IsScalarTower R S M] (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] M) :
    gmaCocycleClass M hinj hI hIS ρ φ =
      NumberTheory.firstCohomologyMk G _
        ⟨gmaCocycle hinj hI hIS ρ φ,
          NumberTheory.mem_oneCocycleAddSubgroup_iff.mpr
            (isOneCocycle_gmaCocycle hinj hI hIS ρ φ)⟩ := by
  rw [gmaCocycleClass, LinearMap.comp_apply, NumberTheory.firstCohomologyLinearMk_apply]; rfl

/-- **Bellaïche–Chenevier Injectivity Theorem**: if the `R`-algebra map
`MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G (g ↦ (ρ g).val)` is surjective and
`Nonempty d₁`, `Nonempty d₂`, then `gmaCocycleClass` is injective. -/
theorem gmaCocycleClass_injective [Nonempty d₁] [Nonempty d₂]
    {M : Type*} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ))) :
    Function.Injective (gmaCocycleClass M hinj hI hIS ρ) := by
  classical
  rw [injective_iff_map_eq_zero]; intro φ hφ
  rw [gmaCocycleClass_apply, NumberTheory.firstCohomologyMk_eq_zero_iff_exists] at hφ
  obtain ⟨X₀, hX⟩ := hφ; let X : Matrix d₁ d₂ M := X₀.toMatrix
  let ρ₁ := blockGMADiagLeftRep hinj hI hIS ρ; let ρ₂ := blockGMADiagRightRep hinj hI hIS ρ
  have hgroup : ∀ g : G,
      (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ =
        matMulLeft (ρ₁ g : Matrix d₁ d₁ S) X - matMulRight X (ρ₂ g : Matrix d₂ d₂ S) := fun g ↦ by
    have hg := congrArg (fun Z ↦ matMulRight Z.toMatrix (ρ₂ g : Matrix d₂ d₂ S)) (hX g)
    change matMulRight (gmaCocycle hinj hI hIS ρ φ g).toMatrix (ρ₂ g : Matrix d₂ d₂ S) =
      matMulRight ((g • X₀ - X₀).toMatrix) (ρ₂ g : Matrix d₂ d₂ S) at hg
    rw [toMatrix_gmaCocycle, BlockGMAAdjoint.toMatrix_sub,
      BlockGMAAdjoint.toMatrix_smul_group] at hg
    have hinv_mul : (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) * (ρ₂ g : Matrix d₂ d₂ S) = 1 := Units.inv_mul _
    have hL : matMulRight
        (matMulRight ((blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ)
          (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S)) (ρ₂ g : Matrix d₂ d₂ S) =
        (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ := by
      rw [← matMulRight_mul, hinv_mul, matMulRight_one]
    have hR : matMulRight
        (matMulRight (matMulLeft (ρ₁ g : Matrix d₁ d₁ S) X) (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ S) - X)
        (ρ₂ g : Matrix d₂ d₂ S) =
        matMulLeft (ρ₁ g : Matrix d₁ d₁ S) X - matMulRight X (ρ₂ g : Matrix d₂ d₂ S) := by
      rw [sub_eq_add_neg, matMulRight_add, ← matMulRight_mul, hinv_mul, matMulRight_one]
      ext i j; simp [matMulRight_apply, sub_eq_add_neg]
    exact hL ▸ hR ▸ hg
  let L := MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
    ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)
  let A_of (z : blockGMA d₁ d₂ B C hBC) : Matrix d₁ d₁ S :=
    (blockGMADiagLeft z).map (algebraMap R S)
  let D_of (z : blockGMA d₁ d₂ B C hBC) : Matrix d₂ d₂ S :=
    (blockGMADiagRight z).map (algebraMap R S)
  have hlin : ∀ w : MonoidAlgebra R G, (blockGMAUpperRight (L w)).map φ =
      matMulLeft (A_of (L w)) X - matMulRight X (D_of (L w)) := fun w ↦ by
    induction w using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero]; ext i j
      have h0U : blockGMAUpperRight (0 : blockGMA d₁ d₂ B C hBC) = 0 := by ext p q; rfl
      simp [A_of, D_of, blockGMADiagLeft_zero hinj, blockGMADiagRight_zero hinj, h0U]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add]
      have hUmap : (blockGMAUpperRight (L w₁ + L w₂)).map φ =
          (blockGMAUpperRight (L w₁)).map φ + (blockGMAUpperRight (L w₂)).map φ := by
        ext i j; have heq : blockGMAUpperRight (L w₁ + L w₂) i j =
            blockGMAUpperRight (L w₁) i j + blockGMAUpperRight (L w₂) i j := Subtype.ext rfl
        simp [heq]
      have hAmap : matMulLeft (A_of (L w₁ + L w₂)) X =
          matMulLeft (A_of (L w₁)) X + matMulLeft (A_of (L w₂)) X := by
        ext i j; simp [A_of, blockGMADiagLeft_add hinj, add_smul, Finset.sum_add_distrib]
      have hDmap : matMulRight X (D_of (L w₁ + L w₂)) =
          matMulRight X (D_of (L w₁)) + matMulRight X (D_of (L w₂)) := by
        ext i j; simp [D_of, blockGMADiagRight_add hinj, add_smul, Finset.sum_add_distrib]
      rw [hUmap, hw₁, hw₂, hAmap, hDmap]; abel
    | single g r =>
      rw [MonoidAlgebra.lift_single]
      have hsmulU : (blockGMAUpperRight (r • (ρ g : blockGMA d₁ d₂ B C hBC))).map φ =
          r • (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ := by
        ext i j; have heq : blockGMAUpperRight (r • (ρ g : blockGMA d₁ d₂ B C hBC)) i j =
            r • blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j := Subtype.ext rfl
        simp [heq]
      have hAsm : matMulLeft (A_of (r • (ρ g : blockGMA d₁ d₂ B C hBC))) X =
          r • matMulLeft (ρ₁ g : Matrix d₁ d₁ S) X := by
        ext i j; simp only [A_of, blockGMADiagLeft_smul hinj, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, map_mul, matMulLeft_apply, Finset.smul_sum, ρ₁, coe_blockGMADiagLeftRep]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul, algebraMap_smul]
      have hDsm : matMulRight X (D_of (r • (ρ g : blockGMA d₁ d₂ B C hBC))) =
          r • matMulRight X (ρ₂ g : Matrix d₂ d₂ S) := by
        ext i j; simp only [D_of, blockGMADiagRight_smul hinj, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, map_mul, matMulRight_apply, Finset.smul_sum, ρ₂, coe_blockGMADiagRightRep]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul, algebraMap_smul]
      change (blockGMAUpperRight (r • (ρ g : blockGMA d₁ d₂ B C hBC))).map φ =
        matMulLeft (A_of (r • (ρ g : blockGMA d₁ d₂ B C hBC))) X -
          matMulRight X (D_of (r • (ρ g : blockGMA d₁ d₂ B C hBC)))
      rw [hsmulU, hgroup g, smul_sub, hAsm, hDsm]
  ext b
  let i₀ : d₁ := Classical.arbitrary d₁; let j₀ : d₂ := Classical.arbitrary d₂
  let E : blockGMA d₁ d₂ B C hBC :=
    blockGMAMk 0 (Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then b else 0) 0 0
  obtain ⟨w, hw⟩ := hsurj E; have hE := hlin w; rw [hw] at hE
  have hA : A_of E = 0 := by ext p q; simp [A_of, E, blockGMADiagLeft_blockGMAMk hinj]
  have hD : D_of E = 0 := by ext p q; simp [D_of, E, blockGMADiagRight_blockGMAMk hinj]
  simpa [E, hA, hD] using congrArg (fun Z : Matrix d₁ d₂ M ↦ Z i₀ j₀) hE
end CocycleCohomology
end ExtensionCocycle
end GaloisDeformation
