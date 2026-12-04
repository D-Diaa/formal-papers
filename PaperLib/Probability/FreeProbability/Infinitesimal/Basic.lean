module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Probability.FreeProbability.Cumulant.Series
public import TauCeti.Probability.FreeProbability.StarIndependence

/-!
# Infinitesimal Free Probability: Dual-Number Bridge, Independence, and Infinitesimal Elements

Core algebraic foundations of infinitesimal free probability following Belinschi–Shlyakhtenko
(2012), Février–Nica (2010), and Tseng's dual-number / upper-triangular Toeplitz bridge (2022).

Given a unital algebra `A` over a commutative semiring `R` equipped with a pair of linear
functionals `(φ, φ')`, we formalize:

1. **Dual-number / upper-triangular Toeplitz bridge**: `dualFunctionalPair φ φ' : A →ₗ[R] R[ε]`
   combining `(φ, φ')` into a dual-number-valued functional, the scoped algebra structure
   `DualToeplitz.dualAlgebra` making `A[ε]` an `R[ε]`-algebra via componentwise `algebraMap R A`,
   the lifted `R[ε]`-linear functional `dualMatrixFunctional φ φ' : A[ε] →ₗ[R[ε]] R[ε]` sending
   `(a, a') ↦ φ a + (φ' a + φ a') ε`, and the lifted unital and non-unital subalgebras
   `dualSubalgebra B` and `dualNonUnitalSubalgebra I`.
2. **Infinitesimal free independence**: `IsInfinitesimalFree φ φ' B` for unital subalgebras,
   `IsInfinitesimalFreeElements φ φ' a` for elements, and `IsStarInfinitesimalFreeElements φ φ' a`
   for `*`-elements, together with functoriality (`mono`, `comp`, `map`, `comap`), subsingleton
   families, Tseng's equivalence `isInfinitesimalFree_iff_dualMatrix` reducing infinitesimal
   freeness to ordinary `TauCeti.IsFreelyIndependent` over `R[ε]`, and the first mixed-moment
   Leibniz rule `apply'_mul_of_ne`.
3. **Infinitesimal elements**: `IsInfinitesimalElement φ a` (vanishing of all positive-order
   moments `φ (a ^ n) = 0`), closure under scaling and negation, triviality of the moment, free
   cumulant, and `R`-series, and explicit non-vacuity, non-tautology, and separation witnesses on
   `DualNumber ℚ` and `Polynomial ℚ`.

## Main declarations

* `PaperLib.ProbabilityTheory.dualFunctionalPair`,
  `PaperLib.ProbabilityTheory.DualToeplitz.dualAlgebraMap`,
  `PaperLib.ProbabilityTheory.DualToeplitz.dualAlgebra`,
  `PaperLib.ProbabilityTheory.dualMatrixFunctional`,
  `PaperLib.ProbabilityTheory.dualSubalgebra`,
  `PaperLib.ProbabilityTheory.dualNonUnitalSubalgebra`: dual-number
  bridge for functionals and unital / non-unital subalgebras.
* `PaperLib.ProbabilityTheory.IsInfinitesimalFree`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFreeElements`,
  `PaperLib.ProbabilityTheory.IsStarInfinitesimalFreeElements`: infinitesimal free independence for
  subalgebras, elements, and `*`-elements, with functoriality and subsingleton lemmas.
* `PaperLib.ProbabilityTheory.isInfinitesimalFree_iff_dualMatrix`: Tseng's dual-number
  characterization identifying infinitesimal freeness of `B` for `(φ, φ')` with ordinary
  `TauCeti.IsFreelyIndependent` of `dualSubalgebra ∘ B` for `dualMatrixFunctional φ φ'`.
* `PaperLib.ProbabilityTheory.IsInfinitesimalFree.apply'_mul_of_ne`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFreeElements.apply'_mul_of_ne`: infinitesimal
  mixed-moment product rule `φ' (a * b) = φ' a * φ b + φ a * φ' b`.
* `PaperLib.ProbabilityTheory.IsInfinitesimalElement`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.smul`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.neg`,
  `PaperLib.ProbabilityTheory.isInfinitesimalElement_zero`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.momentSeries_eq_one`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.freeCumulant_const_eq_zero`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.freeCumulantSeries_eq_one`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.rSeries_eq_zero`,
  `PaperLib.ProbabilityTheory.isInfinitesimalElement_iff_freeCumulant_eq_zero`: infinitesimal
  elements and vanishing of their positive-order free cumulants.
* `PaperLib.ProbabilityTheory.exists_isInfinitesimalElement_dualNumber`,
  `PaperLib.ProbabilityTheory.exists_not_isInfinitesimalElement_dualNumber`,
  `PaperLib.ProbabilityTheory.exists_isInfinitesimalFree_dualNumber`,
  `PaperLib.ProbabilityTheory.exists_isFreelyIndependent_and_not_isInfinitesimalFree`: non-vacuity,
  non-tautology, and separation witnesses.

## Source correspondence

* Belinschi, Shlyakhtenko (2012), *Free probability of type B: analytic interpretation and
  applications*; Février, Nica (2010), *Infinitesimal non-crossing cumulants and free probability
  of type B*; Tseng (2022), *Infinitesimal free probability and upper-triangular Toeplitz matrices*.
-/

public section

open Finset PowerSeries TauCeti

namespace PaperLib.ProbabilityTheory

/-! ### Dual-number / upper-triangular Toeplitz bridge -/

section DualFunctionalPair

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Pairs two `R`-linear functionals `(φ, φ')` into a single `R`-linear map `A →ₗ[R] DualNumber R`
sending `a ↦ TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (φ' a)`. -/
def dualFunctionalPair (φ φ' : A →ₗ[R] R) : A →ₗ[R] DualNumber R where
  toFun a := TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (φ' a)
  map_add' a b := by
    ext <;> simp
  map_smul' r a := by
    ext <;> simp

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dualFunctionalPair`. -/
theorem dualFunctionalPair_def (φ φ' : A →ₗ[R] R) (a : A) :
    dualFunctionalPair φ φ' a = TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (φ' a) := by
  rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.dualFunctionalPair`. -/
theorem dualFunctionalPair_apply (φ φ' : A →ₗ[R] R) (a : A) :
    dualFunctionalPair φ φ' a = TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (φ' a) := by
  rfl

@[simp, grind =]
theorem fst_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : A) :
    (dualFunctionalPair φ φ' a).fst = φ a := by
  simp [dualFunctionalPair_def]

@[simp, grind =]
theorem snd_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : A) :
    (dualFunctionalPair φ φ' a).snd = φ' a := by
  simp [dualFunctionalPair_def]

/-- If `φ 1 = 1` and `φ' 1 = 0`, then `dualFunctionalPair φ φ'` is unital (`1 ↦ 1`). -/
theorem dualFunctionalPair_one {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) :
    dualFunctionalPair φ φ' 1 = 1 := by
  ext <;> simp [hφ, hφ']

end DualFunctionalPair

namespace DualToeplitz

/-- Componentwise ring homomorphism `DualNumber R →+* DualNumber A` induced by `algebraMap R A`,
sending `(r, r') ↦ (algebraMap R A r, algebraMap R A r')`. -/
def dualAlgebraMap (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    DualNumber R →+* DualNumber A where
  toFun r := TrivSqZeroExt.inl (algebraMap R A r.fst) + TrivSqZeroExt.inr (algebraMap R A r.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp [map_mul]
    · simp [Algebra.algebraMap_eq_smul_one, map_mul, map_add]
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp [map_add]
    · simp [Algebra.algebraMap_eq_smul_one, map_add]

@[simp, grind =]
theorem fst_dualAlgebraMap {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : DualNumber R) : (dualAlgebraMap R A r).fst = algebraMap R A r.fst := by
  simp [dualAlgebraMap]

@[simp, grind =]
theorem snd_dualAlgebraMap {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : DualNumber R) : (dualAlgebraMap R A r).snd = algebraMap R A r.snd := by
  simp [dualAlgebraMap, Algebra.algebraMap_eq_smul_one]

/-- Scoped `DualNumber R`-algebra structure on `DualNumber A` induced by applying `algebraMap R A`
componentwise. Kept `scoped` (and low priority) so it never creates a diamond with `Algebra.id`
when `A = R`. -/
scoped instance (priority := low) dualAlgebra (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] : Algebra (DualNumber R) (DualNumber A) :=
  (dualAlgebraMap R A).toAlgebra' fun r x ↦ by
    ext
    · simp [Algebra.commutes]
    · simp [Algebra.commutes, add_comm]

@[simp, grind =]
theorem fst_algebraMap {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : DualNumber R) :
    (algebraMap (DualNumber R) (DualNumber A) r).fst = algebraMap R A r.fst := by
  change (dualAlgebraMap R A r).fst = _
  exact fst_dualAlgebraMap r

@[simp, grind =]
theorem snd_algebraMap {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : DualNumber R) :
    (algebraMap (DualNumber R) (DualNumber A) r).snd = algebraMap R A r.snd := by
  change (dualAlgebraMap R A r).snd = _
  exact snd_dualAlgebraMap r

@[simp, grind =]
theorem fst_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : DualNumber R) (x : DualNumber A) : (r • x).fst = r.fst • x.fst := by
  change (dualAlgebraMap R A r * x).fst = _
  simp [Algebra.smul_def]

@[simp, grind =]
theorem snd_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : DualNumber R) (x : DualNumber A) :
    (r • x).snd = r.fst • x.snd + r.snd • x.fst := by
  change (dualAlgebraMap R A r * x).snd = _
  simp [Algebra.smul_def]

end DualToeplitz

section DualMatrixBridge

open scoped PaperLib.ProbabilityTheory.DualToeplitz

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The `DualNumber R`-linear upper-triangular Toeplitz lift of `(φ, φ')` to `DualNumber A`,
sending `(a, a') ↦ TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (φ' a + φ a')`. -/
def dualMatrixFunctional (φ φ' : A →ₗ[R] R) : DualNumber A →ₗ[DualNumber R] DualNumber R where
  toFun x := TrivSqZeroExt.inl (φ x.fst) + TrivSqZeroExt.inr (φ' x.fst + φ x.snd)
  map_add' x y := by
    ext <;> simp [add_add_add_comm]
  map_smul' r x := by
    ext
    · simp
    · simp [mul_add, mul_comm, add_assoc, add_left_comm, add_comm]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dualMatrixFunctional`. -/
theorem dualMatrixFunctional_def (φ φ' : A →ₗ[R] R) (x : DualNumber A) :
    dualMatrixFunctional φ φ' x =
      TrivSqZeroExt.inl (φ x.fst) + TrivSqZeroExt.inr (φ' x.fst + φ x.snd) := by
  rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.dualMatrixFunctional`. -/
theorem dualMatrixFunctional_apply (φ φ' : A →ₗ[R] R) (x : DualNumber A) :
    dualMatrixFunctional φ φ' x =
      TrivSqZeroExt.inl (φ x.fst) + TrivSqZeroExt.inr (φ' x.fst + φ x.snd) := by
  rfl

@[simp, grind =]
theorem fst_dualMatrixFunctional (φ φ' : A →ₗ[R] R) (x : DualNumber A) :
    (dualMatrixFunctional φ φ' x).fst = φ x.fst := by
  simp [dualMatrixFunctional_def]

@[simp, grind =]
theorem snd_dualMatrixFunctional (φ φ' : A →ₗ[R] R) (x : DualNumber A) :
    (dualMatrixFunctional φ φ' x).snd = φ' x.fst + φ x.snd := by
  simp [dualMatrixFunctional_def]

/-- Restricting `dualMatrixFunctional φ φ'` to the scalar inclusion `TrivSqZeroExt.inl` recovers
`dualFunctionalPair φ φ'`. -/
@[simp]
theorem dualMatrixFunctional_inl (φ φ' : A →ₗ[R] R) (a : A) :
    dualMatrixFunctional φ φ' (TrivSqZeroExt.inl a) = dualFunctionalPair φ φ' a := by
  ext <;> simp

/-- Evaluating `dualMatrixFunctional φ φ'` on an infinitesimal element `TrivSqZeroExt.inr a'`
yields `TrivSqZeroExt.inr (φ a')`. -/
theorem dualMatrixFunctional_inr (φ φ' : A →ₗ[R] R) (a' : A) :
    dualMatrixFunctional φ φ' (TrivSqZeroExt.inr a') = TrivSqZeroExt.inr (φ a') := by
  ext <;> simp

/-- If `φ 1 = 1` and `φ' 1 = 0`, then `dualMatrixFunctional φ φ'` is normalized (`1 ↦ 1`). -/
theorem dualMatrixFunctional_one {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) :
    dualMatrixFunctional φ φ' 1 = 1 := by
  ext <;> simp [hφ, hφ']

/-- The unital `DualNumber R`-subalgebra of `DualNumber A` consisting of pairs `(b, b')` with both
components in a unital `R`-subalgebra `B : Subalgebra R A`. -/
def dualSubalgebra (B : Subalgebra R A) : Subalgebra (DualNumber R) (DualNumber A) where
  carrier := {x | x.fst ∈ B ∧ x.snd ∈ B}
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  algebraMap_mem' r := by
    refine ⟨?_, ?_⟩
    · rw [DualToeplitz.fst_algebraMap]; exact B.algebraMap_mem r.fst
    · rw [DualToeplitz.snd_algebraMap]; exact B.algebraMap_mem r.snd

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dualSubalgebra`. -/
theorem dualSubalgebra_def (B : Subalgebra R A) :
    (dualSubalgebra B : Set (DualNumber A)) = {x | x.fst ∈ B ∧ x.snd ∈ B} := by
  rfl

@[simp, grind =]
theorem mem_dualSubalgebra {B : Subalgebra R A} {x : DualNumber A} :
    x ∈ dualSubalgebra B ↔ x.fst ∈ B ∧ x.snd ∈ B := by
  rfl

theorem inl_mem_dualSubalgebra {B : Subalgebra R A} {a : A} :
    (TrivSqZeroExt.inl a : DualNumber A) ∈ dualSubalgebra B ↔ a ∈ B := by
  simp

theorem inr_mem_dualSubalgebra {B : Subalgebra R A} {a : A} :
    (TrivSqZeroExt.inr a : DualNumber A) ∈ dualSubalgebra B ↔ a ∈ B := by
  simp

/-- `dualSubalgebra` is monotone in the underlying subalgebra. -/
theorem dualSubalgebra_mono {B C : Subalgebra R A} (h : B ≤ C) :
    dualSubalgebra B ≤ dualSubalgebra C :=
  fun _ hx ↦ ⟨h hx.1, h hx.2⟩

/-- The non-unital `DualNumber R`-subalgebra of `DualNumber A` consisting of pairs `(a, a')` with
both components in a non-unital `R`-subalgebra `I : NonUnitalSubalgebra R A`. -/
def dualNonUnitalSubalgebra (I : NonUnitalSubalgebra R A) :
    NonUnitalSubalgebra (DualNumber R) (DualNumber A) where
  carrier := {x | x.fst ∈ I ∧ x.snd ∈ I}
  zero_mem' := ⟨zero_mem I, zero_mem I⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  smul_mem' r _ hx := by
    refine ⟨?_, ?_⟩
    · rw [DualToeplitz.fst_smul]
      exact SMulMemClass.smul_mem r.fst hx.1
    · rw [DualToeplitz.snd_smul]
      exact add_mem (SMulMemClass.smul_mem r.fst hx.2) (SMulMemClass.smul_mem r.snd hx.1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.dualNonUnitalSubalgebra`. -/
theorem dualNonUnitalSubalgebra_def (I : NonUnitalSubalgebra R A) :
    (dualNonUnitalSubalgebra I : Set (DualNumber A)) = {x | x.fst ∈ I ∧ x.snd ∈ I} := by
  rfl

@[simp, grind =]
theorem mem_dualNonUnitalSubalgebra {I : NonUnitalSubalgebra R A} {x : DualNumber A} :
    x ∈ dualNonUnitalSubalgebra I ↔ x.fst ∈ I ∧ x.snd ∈ I := by
  rfl

theorem inl_mem_dualNonUnitalSubalgebra {I : NonUnitalSubalgebra R A} {a : A} :
    (TrivSqZeroExt.inl a : DualNumber A) ∈ dualNonUnitalSubalgebra I ↔ a ∈ I := by
  simp

theorem inr_mem_dualNonUnitalSubalgebra {I : NonUnitalSubalgebra R A} {a : A} :
    (TrivSqZeroExt.inr a : DualNumber A) ∈ dualNonUnitalSubalgebra I ↔ a ∈ I := by
  simp

/-- `dualNonUnitalSubalgebra` is monotone in the underlying non-unital subalgebra. -/
theorem dualNonUnitalSubalgebra_mono {I J : NonUnitalSubalgebra R A} (h : I ≤ J) :
    dualNonUnitalSubalgebra I ≤ dualNonUnitalSubalgebra J :=
  fun _ hx ↦ ⟨h hx.1, h hx.2⟩

end DualMatrixBridge

/-! ### Infinitesimal free independence -/

section InfinitesimalFreeSemiring

variable {R A A' ι κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring A']
  [Algebra R A']

/-- A family of unital subalgebras `B : ι → Subalgebra R A` is *infinitesimally freely independent*
with respect to `(φ, φ')` if it is freely independent with respect to `φ` and, for every nonempty
alternating word `w = [(i₁, a₁), …, (iₙ, aₙ)]` of `φ`-centered letters `aⱼ ∈ B iⱼ`,
`φ' (a₁ * ⋯ * aₙ) = ∑ k, φ' aₖ * φ (a₁ * ⋯ * aₖ₋₁ * aₖ₊₁ * ⋯ * aₙ)`. -/
def IsInfinitesimalFree (φ φ' : A →ₗ[R] R) (B : ι → Subalgebra R A) : Prop :=
  IsFreelyIndependent φ B ∧
    ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ x ∈ w, x.2 ∈ B x.1) → (∀ x ∈ w, φ x.2 = 0) →
        φ' (w.map Prod.snd).prod =
          ∑ k : Fin w.length,
            φ' w[k].2 * φ (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsInfinitesimalFree`. -/
theorem isInfinitesimalFree_def (φ φ' : A →ₗ[R] R) (B : ι → Subalgebra R A) :
    IsInfinitesimalFree φ φ' B =
      (IsFreelyIndependent φ B ∧
        ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
          (∀ x ∈ w, x.2 ∈ B x.1) → (∀ x ∈ w, φ x.2 = 0) →
            φ' (w.map Prod.snd).prod =
              ∑ k : Fin w.length,
                φ' w[k].2 * φ (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod)) := by
  rfl

@[grind =]
theorem isInfinitesimalFree_iff {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A} :
    IsInfinitesimalFree φ φ' B ↔
      IsFreelyIndependent φ B ∧
        ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
          (∀ x ∈ w, x.2 ∈ B x.1) → (∀ x ∈ w, φ x.2 = 0) →
            φ' (w.map Prod.snd).prod =
              ∑ k : Fin w.length,
                φ' w[k].2 * φ (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod) := by
  rfl

/-- For a normalized primary functional (`φ 1 = 1`), any family of subalgebras indexed by a
subsingleton type is infinitesimally freely independent. -/
theorem isInfinitesimalFree_of_subsingleton [Subsingleton ι] {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1)
    (B : ι → Subalgebra R A) : IsInfinitesimalFree φ φ' B := by
  refine ⟨isFreelyIndependent_of_subsingleton φ B, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, w⟩⟩) hne halt - -
  · exact (hne rfl).elim
  · simp [hφ]
  · simp only [List.map_cons, List.isChain_cons_cons] at halt
    exact (halt.1 (Subsingleton.elim _ _)).elim

namespace IsInfinitesimalFree

variable {φ φ' : A →ₗ[R] R} {B C : ι → Subalgebra R A}

/-- Infinitesimally freely independent subalgebras are freely independent with respect to `φ`. -/
theorem isFreelyIndependent (h : IsInfinitesimalFree φ φ' B) : IsFreelyIndependent φ B :=
  h.1

/-- Evaluation of `φ'` on a nonempty alternating `φ`-centered word in an infinitesimally free
family of subalgebras. -/
theorem apply'_prod (h : IsInfinitesimalFree φ φ' B) {w : List (ι × A)} (hne : w ≠ [])
    (halt : (w.map Prod.fst).IsChain (· ≠ ·)) (hw : ∀ x ∈ w, x.2 ∈ B x.1)
    (hc : ∀ x ∈ w, φ x.2 = 0) :
    φ' (w.map Prod.snd).prod =
      ∑ k : Fin w.length, φ' w[k].2 * φ (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod) :=
  h.2 w hne halt hw hc

/-- Infinitesimal free independence passes to smaller subalgebras. -/
theorem mono (h : IsInfinitesimalFree φ φ' B) (hCB : ∀ i, C i ≤ B i) :
    IsInfinitesimalFree φ φ' C :=
  ⟨h.1.mono hCB, fun w hne halt hw hc ↦ h.2 w hne halt (fun x hx ↦ hCB _ (hw x hx)) hc⟩

/-- Infinitesimal free independence passes to subfamilies along an injective reindexing. -/
theorem comp (h : IsInfinitesimalFree φ φ' B) {e : κ → ι} (he : Function.Injective e) :
    IsInfinitesimalFree φ φ' (B ∘ e) := by
  refine ⟨h.1.comp he, fun w hne halt hw hc ↦ ?_⟩
  let w' : List (ι × A) := w.map (Prod.map e id)
  have hlen : w'.length = w.length := List.length_map _
  have hz := h.2 w' (by simpa [w'] using hne)
    (by simpa [w', List.map_map, List.isChain_map, he.ne_iff] using halt)
    (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hw y hy)
    (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hc y hy)
  have hsnd : w'.map Prod.snd = w.map Prod.snd := by
    simp [w', List.map_map, Function.comp_def]
  rw [hsnd] at hz
  rw [hz]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
  have htake : (w'.take k).map Prod.snd = (w.take k).map Prod.snd := by
    rw [List.map_take, hsnd, List.map_take]
  have hdrop : (w'.drop (k + 1)).map Prod.snd = (w.drop (k + 1)).map Prod.snd := by
    rw [List.map_drop, hsnd, List.map_drop]
  simp only [List.map_append, List.prod_append, htake, hdrop, finCongr_apply, Fin.val_cast]
  have hk : k.1 < w.length := hlen ▸ k.2
  have hget : w'[k].2 = w[k.1].2 := by simp [w']
  rw [hget]
  rfl

/-- Infinitesimal free independence is transported along an algebra homomorphism intertwining both
functionals. -/
theorem map (h : IsInfinitesimalFree φ φ' B) (f : A →ₐ[R] A') {ψ ψ' : A' →ₗ[R] R}
    (hf : ψ.comp f.toLinearMap = φ) (hf' : ψ'.comp f.toLinearMap = φ') :
    IsInfinitesimalFree ψ ψ' fun i ↦ (B i).map f := by
  refine ⟨h.1.map f hf, fun w hne halt hw hc ↦ ?_⟩
  choose g hgB hgf using fun x (hx : x ∈ w) ↦ Subalgebra.mem_map.1 (hw x hx)
  have hψ (a : A) : ψ (f a) = φ a := by simpa using LinearMap.congr_fun hf a
  have hψ' (a : A) : ψ' (f a) = φ' a := by simpa using LinearMap.congr_fun hf' a
  let w' : List (ι × A) := w.pmap (fun x hx ↦ (x.1, g x hx)) fun _ hx ↦ hx
  have hlen : w'.length = w.length := List.length_pmap
  have hsnd : (w'.map Prod.snd).map f = w.map Prod.snd := by simp [w', List.map_pmap, hgf]
  have hfst : w'.map Prod.fst = w.map Prod.fst := by simp [w', List.map_pmap]
  have hz := h.2 w' (by simpa [w'] using hne) (hfst ▸ halt)
    (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hy; exact hgB x hx)
    (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hy
      rw [← hψ, hgf]
      exact hc x hx)
  rw [← hsnd, ← map_list_prod, hψ', hz]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
  have hk : k.1 < w.length := hlen ▸ k.2
  have hk_get : f w'[k].2 = w[k.1].2 := by
    simpa [w'] using hgf w[k.1] (List.getElem_mem hk)
  have htake : ((w'.take k).map Prod.snd).map f = (w.take k).map Prod.snd := by
    rw [List.map_take, List.map_take, hsnd, List.map_take]
  have hdrop : ((w'.drop (k + 1)).map Prod.snd).map f = (w.drop (k + 1)).map Prod.snd := by
    rw [List.map_drop, List.map_drop, hsnd, List.map_drop]
  have hrest : (((w'.take k ++ w'.drop (k + 1)).map Prod.snd).map f).prod =
      ((w.take k ++ w.drop (k + 1)).map Prod.snd).prod := by
    rw [List.map_append, List.map_append, List.map_append, htake, hdrop]
  rw [← hψ', hk_get, ← hψ, map_list_prod, hrest]
  rfl

/-- Pulling back an infinitesimally free family and both functionals along an algebra homomorphism
preserves infinitesimal free independence. -/
theorem comap {ψ ψ' : A' →ₗ[R] R} {B' : ι → Subalgebra R A'} (h : IsInfinitesimalFree ψ ψ' B')
    (f : A →ₐ[R] A') :
    IsInfinitesimalFree (ψ.comp f.toLinearMap) (ψ'.comp f.toLinearMap) fun i ↦ (B' i).comap f := by
  refine ⟨h.1.comap f, fun w hne halt hw hc ↦ ?_⟩
  let w' : List (ι × A') := w.map (Prod.map id f)
  have hlen : w'.length = w.length := List.length_map _
  have hz := h.2 w' (by simpa [w'] using hne)
    (by simpa [w', List.map_map, Function.comp_def] using halt)
    (by
      simp only [w', List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hw x hx)
    (by
      simp only [w', List.mem_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hc x hx)
  have hsnd_list : w'.map Prod.snd = (w.map Prod.snd).map f := by
    simp [w', List.map_map, Function.comp_def]
  have hsnd : (w'.map Prod.snd).prod = f (w.map Prod.snd).prod := by
    rw [hsnd_list, map_list_prod]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← hsnd, hz]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
  have htake : (w'.take k).map Prod.snd = ((w.take k).map Prod.snd).map f := by
    rw [List.map_take, hsnd_list, ← List.map_take, ← List.map_take]
  have hdrop : (w'.drop (k + 1)).map Prod.snd = ((w.drop (k + 1)).map Prod.snd).map f := by
    rw [List.map_drop, hsnd_list, ← List.map_drop, ← List.map_drop]
  have hrest : ((w'.take k ++ w'.drop (k + 1)).map Prod.snd).prod =
      f (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod) := by
    rw [List.map_append, htake, hdrop, ← List.map_append, ← List.map_append, map_list_prod]
  have hk : k.1 < w.length := hlen ▸ k.2
  have hget : w'[k].2 = f w[k.1].2 := by simp [w']
  simp only [finCongr_apply, Fin.val_cast, hget, hrest]
  rfl

end IsInfinitesimalFree

/-- Elements `a : ι → A` are *infinitesimally freely independent* with respect to `(φ, φ')` when
their generated unital subalgebras `Algebra.adjoin R {a i}` are infinitesimally freely
independent. -/
def IsInfinitesimalFreeElements (φ φ' : A →ₗ[R] R) (a : ι → A) : Prop :=
  IsInfinitesimalFree φ φ' fun i ↦ Algebra.adjoin R {a i}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsInfinitesimalFreeElements`. -/
theorem isInfinitesimalFreeElements_def (φ φ' : A →ₗ[R] R) (a : ι → A) :
    IsInfinitesimalFreeElements φ φ' a =
      IsInfinitesimalFree φ φ' fun i ↦ Algebra.adjoin R {a i} := by
  rfl

@[simp, grind =]
theorem isInfinitesimalFreeElements_iff {φ φ' : A →ₗ[R] R} {a : ι → A} :
    IsInfinitesimalFreeElements φ φ' a ↔
      IsInfinitesimalFree φ φ' fun i ↦ Algebra.adjoin R {a i} := by
  rfl

/-- For a normalized primary functional (`φ 1 = 1`), any family of elements indexed by a
subsingleton type is infinitesimally freely independent. -/
theorem isInfinitesimalFreeElements_of_subsingleton [Subsingleton ι] {φ φ' : A →ₗ[R] R}
    (hφ : φ 1 = 1) (a : ι → A) : IsInfinitesimalFreeElements φ φ' a :=
  isInfinitesimalFree_of_subsingleton hφ _

namespace IsInfinitesimalFreeElements

variable {φ φ' : A →ₗ[R] R} {a : ι → A}

/-- Infinitesimally freely independent elements are freely independent with respect to `φ`. -/
theorem isFreelyIndependentElements (h : IsInfinitesimalFreeElements φ φ' a) :
    IsFreelyIndependentElements φ a :=
  isFreelyIndependentElements_iff.mpr h.isFreelyIndependent

/-- An injectively reindexed subfamily of infinitesimally freely independent elements is
infinitesimally freely independent. -/
theorem comp (h : IsInfinitesimalFreeElements φ φ' a) {e : κ → ι} (he : Function.Injective e) :
    IsInfinitesimalFreeElements φ φ' (a ∘ e) :=
  IsInfinitesimalFree.comp h he

/-- An algebra homomorphism intertwining `(φ, φ')` and `(ψ, ψ')` sends infinitesimally freely
independent elements to infinitesimally freely independent elements. -/
theorem map (h : IsInfinitesimalFreeElements φ φ' a) (f : A →ₐ[R] A') {ψ ψ' : A' →ₗ[R] R}
    (hf : ψ.comp f.toLinearMap = φ) (hf' : ψ'.comp f.toLinearMap = φ') :
    IsInfinitesimalFreeElements ψ ψ' (f ∘ a) := by
  simpa only [IsInfinitesimalFreeElements, Function.comp_apply, AlgHom.map_adjoin_singleton]
    using IsInfinitesimalFree.map h f hf hf'

end IsInfinitesimalFreeElements

end InfinitesimalFreeSemiring

section StarInfinitesimalFree

variable {R A A' ι κ : Type*} [CommSemiring R] [StarRing R]
  [Semiring A] [Algebra R A] [StarRing A] [StarModule R A]
  [Semiring A'] [Algebra R A'] [StarRing A'] [StarModule R A']

/-- Elements `a : ι → A` are *star-infinitesimally freely independent* with respect to `(φ, φ')`
when their generated unital `*`-subalgebras `(StarAlgebra.adjoin R {a i}).toSubalgebra` are
infinitesimally freely independent. -/
def IsStarInfinitesimalFreeElements (φ φ' : A →ₗ[R] R) (a : ι → A) : Prop :=
  IsInfinitesimalFree φ φ' fun i ↦ (StarAlgebra.adjoin R {a i}).toSubalgebra

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsStarInfinitesimalFreeElements`. -/
theorem isStarInfinitesimalFreeElements_def (φ φ' : A →ₗ[R] R) (a : ι → A) :
    IsStarInfinitesimalFreeElements φ φ' a =
      IsInfinitesimalFree φ φ' fun i ↦ (StarAlgebra.adjoin R {a i}).toSubalgebra := by
  rfl

@[simp, grind =]
theorem isStarInfinitesimalFreeElements_iff {φ φ' : A →ₗ[R] R} {a : ι → A} :
    IsStarInfinitesimalFreeElements φ φ' a ↔
      IsInfinitesimalFree φ φ' fun i ↦ (StarAlgebra.adjoin R {a i}).toSubalgebra := by
  rfl

/-- For a normalized primary functional (`φ 1 = 1`), any family of elements indexed by a
subsingleton type is star-infinitesimally freely independent. -/
theorem isStarInfinitesimalFreeElements_of_subsingleton [Subsingleton ι] {φ φ' : A →ₗ[R] R}
    (hφ : φ 1 = 1) (a : ι → A) : IsStarInfinitesimalFreeElements φ φ' a :=
  isInfinitesimalFree_of_subsingleton hφ _

/-- For selfadjoint families, star-infinitesimal freeness coincides with ordinary infinitesimal
freeness of elements. -/
theorem isStarInfinitesimalFreeElements_iff_of_isSelfAdjoint {φ φ' : A →ₗ[R] R} {a : ι → A}
    (ha : ∀ i, IsSelfAdjoint (a i)) :
    IsStarInfinitesimalFreeElements φ φ' a ↔ IsInfinitesimalFreeElements φ φ' a := by
  simp only [isStarInfinitesimalFreeElements_iff, isInfinitesimalFreeElements_iff,
    StarAlgebra.adjoin_toSubalgebra, Set.star_singleton, (ha _).star_eq, Set.union_self]

namespace IsStarInfinitesimalFreeElements

variable {φ φ' : A →ₗ[R] R} {a : ι → A}

/-- Star-infinitesimally free elements are infinitesimally free without adjoints. -/
theorem isInfinitesimalFreeElements (h : IsStarInfinitesimalFreeElements φ φ' a) :
    IsInfinitesimalFreeElements φ φ' a :=
  IsInfinitesimalFree.mono h fun _ ↦ Algebra.adjoin_le (StarAlgebra.subset_adjoin R _)

/-- Star-infinitesimally free elements are star-freely independent with respect to `φ`. -/
theorem isStarFreelyIndependentElements (h : IsStarInfinitesimalFreeElements φ φ' a) :
    IsStarFreelyIndependentElements φ a :=
  isStarFreelyIndependentElements_iff.mpr h.isFreelyIndependent

/-- An injectively reindexed subfamily of star-infinitesimally free elements is
star-infinitesimally free. -/
theorem comp (h : IsStarInfinitesimalFreeElements φ φ' a) {e : κ → ι}
    (he : Function.Injective e) : IsStarInfinitesimalFreeElements φ φ' (a ∘ e) :=
  IsInfinitesimalFree.comp h he

/-- A `*`-algebra homomorphism intertwining `(φ, φ')` and `(ψ, ψ')` sends star-infinitesimally free
elements to star-infinitesimally free elements. -/
theorem map (h : IsStarInfinitesimalFreeElements φ φ' a) (f : A →⋆ₐ[R] A') {ψ ψ' : A' →ₗ[R] R}
    (hf : ψ.comp f.toAlgHom.toLinearMap = φ) (hf' : ψ'.comp f.toAlgHom.toLinearMap = φ') :
    IsStarInfinitesimalFreeElements ψ ψ' (f ∘ a) := by
  have hm (i : ι) : ((StarAlgebra.adjoin R {a i}).toSubalgebra).map f.toAlgHom =
      (StarAlgebra.adjoin R {f (a i)}).toSubalgebra := by
    rw [← StarSubalgebra.map_toSubalgebra, StarAlgHom.map_adjoin, Set.image_singleton]
  simpa only [IsStarInfinitesimalFreeElements, hm, Function.comp_apply] using
    IsInfinitesimalFree.map h f.toAlgHom hf hf'

end IsStarInfinitesimalFreeElements

end StarInfinitesimalFree

/-! ### Tseng's dual-number equivalence and low-order mixed moments -/

private theorem map_fst_replace_at {A ι : Type*} {w : List (ι × A)} (k : Fin w.length) (c : A) :
    (w.take k ++ (w[k].1, c) :: w.drop (k + 1)).map Prod.fst = w.map Prod.fst := by
  have hsplit : w.take k ++ w[k.1] :: w.drop (k + 1) = w := by
    rw [← List.drop_eq_getElem_cons k.2, List.take_append_drop]
  calc
    (w.take k ++ (w[k].1, c) :: w.drop (k + 1)).map Prod.fst
      = (w.take k ++ w[k.1] :: w.drop (k + 1)).map Prod.fst := by
          simp only [List.map_append, List.map_cons]
          rfl
    _ = w.map Prod.fst := by rw [hsplit]

section DualMatrixEquivalence

open scoped PaperLib.ProbabilityTheory.DualToeplitz

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem snd_list_prod_dualNumber (l : List (DualNumber A)) :
    l.prod.snd =
      ∑ k : Fin l.length,
        ((l.take k).map TrivSqZeroExt.fst).prod * l[k].snd *
          ((l.drop (k + 1)).map TrivSqZeroExt.fst).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, DualNumber.snd_mul, ih, TrivSqZeroExt.fst_list_prod, mul_sum, add_comm]
    have hsucc :
        (∑ k : Fin (xs.length + 1),
          (((x :: xs).take k).map TrivSqZeroExt.fst).prod * (x :: xs)[k].snd *
            (((x :: xs).drop (k + 1)).map TrivSqZeroExt.fst).prod) =
        x.snd * (xs.map TrivSqZeroExt.fst).prod +
          ∑ k : Fin xs.length,
            x.fst * (((xs.take k).map TrivSqZeroExt.fst).prod * xs[k].snd *
              ((xs.drop (k + 1)).map TrivSqZeroExt.fst).prod) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · refine sum_congr rfl fun k _ ↦ ?_
        simp [mul_assoc]
    exact hsucc.symm

private theorem prod_take_mul_algebraMap_mul_drop {w : List (ι × A)} (k : Fin w.length) (r : R) :
    ((w.take k).map Prod.snd).prod * algebraMap R A r * ((w.drop (k + 1)).map Prod.snd).prod =
      r • (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod) := by
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
    List.map_append, List.prod_append]

private theorem dualMatrix_of_isInfinitesimalFree {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1)
    {B : ι → Subalgebra R A} (h : IsInfinitesimalFree φ φ' B) :
    IsFreelyIndependent (dualMatrixFunctional φ φ') fun i ↦ dualSubalgebra (B i) := by
  rw [isFreelyIndependent_iff]
  intro W hne halt hW hc
  let w : List (ι × A) := W.map (Prod.map id TrivSqZeroExt.fst)
  have hlen_wW : (W.map Prod.snd).length = w.length := by simp [w]
  have hw_ne : w ≠ [] := by simpa [w] using hne
  have hw_alt : (w.map Prod.fst).IsChain (· ≠ ·) := by
    simpa [w, List.map_map, Function.comp_def] using halt
  have hw_mem : ∀ x ∈ w, x.2 ∈ B x.1 := by
    simp only [w, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    exact (hW y hy).1
  have hw_c : ∀ x ∈ w, φ x.2 = 0 := by
    simp only [w, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    simpa using congrArg TrivSqZeroExt.fst (hc y hy)
  have hfst_list : (W.map Prod.snd).map TrivSqZeroExt.fst = w.map Prod.snd := by
    simp [w, List.map_map, Function.comp_def]
  have hsnd_eq : (W.map Prod.snd).prod.fst = (w.map Prod.snd).prod := by
    rw [TrivSqZeroExt.fst_list_prod, hfst_list]
  ext
  · rw [fst_dualMatrixFunctional, TrivSqZeroExt.fst_zero, hsnd_eq]
    exact (isFreelyIndependent_iff.mp h.1) w hw_ne hw_alt hw_mem hw_c
  · rw [snd_dualMatrixFunctional, TrivSqZeroExt.snd_zero, hsnd_eq,
      h.2 w hw_ne hw_alt hw_mem hw_c, snd_list_prod_dualNumber, map_sum]
    have hsum_neg :
        (∑ k : Fin (W.map Prod.snd).length,
          φ ((((W.map Prod.snd).take k).map TrivSqZeroExt.fst).prod *
            (W.map Prod.snd)[k].snd *
            (((W.map Prod.snd).drop (k + 1)).map TrivSqZeroExt.fst).prod)) =
        -(∑ k : Fin w.length,
          φ' w[k].2 * φ (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod)) := by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (finCongr hlen_wW) _ _ fun k ↦ ?_
      let k' : Fin w.length := finCongr hlen_wW k
      have hkW : k.1 < W.length := by simpa using k.2
      have htake : (((W.map Prod.snd).take k).map TrivSqZeroExt.fst) =
          (w.take k').map Prod.snd := by
        rw [List.map_take, hfst_list, List.map_take]; rfl
      have hdrop : (((W.map Prod.snd).drop (k + 1)).map TrivSqZeroExt.fst) =
          (w.drop (k' + 1)).map Prod.snd := by
        rw [List.map_drop, hfst_list, List.map_drop]; rfl
      have hget_snd : (W.map Prod.snd)[k].snd = W[k.1].2.snd := by simp
      have hget_fst : w[k'].2 = W[k.1].2.fst := by simp [w, k']
      have hget_lbl : w[k'].1 = W[k.1].1 := by simp [w, k']
      let c : A := W[k.1].2.snd + algebraMap R A (φ' w[k'].2)
      have hdecomp : W[k.1].2.snd = c - algebraMap R A (φ' w[k'].2) := by simp [c]
      have hc_mem : c ∈ B w[k'].1 := by
        rw [hget_lbl]
        exact add_mem (hW W[k.1] (List.getElem_mem hkW)).2 (Subalgebra.algebraMap_mem _ _)
      have hc_zero : φ c = 0 := by
        have hcW := congrArg TrivSqZeroExt.snd (hc W[k.1] (List.getElem_mem hkW))
        simp only [snd_dualMatrixFunctional, TrivSqZeroExt.snd_zero] at hcW
        simp only [c, map_add, Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul,
          mul_one, hget_fst]
        rw [add_comm]
        exact hcW
      have hfree_c : φ (((w.take k').map Prod.snd).prod * c *
          ((w.drop (k' + 1)).map Prod.snd).prod) = 0 := by
        let wc := w.take k' ++ (w[k'].1, c) :: w.drop (k' + 1)
        have hwc := (isFreelyIndependent_iff.mp h.1) wc (by simp [wc])
          (by rw [map_fst_replace_at k' c]; exact hw_alt)
          (fun y hy ↦ by
            simp only [wc, List.mem_append, List.mem_cons] at hy
            rcases hy with hy | rfl | hy
            · exact hw_mem y (List.mem_of_mem_take hy)
            · exact hc_mem
            · exact hw_mem y (List.mem_of_mem_drop hy))
          (fun y hy ↦ by
            simp only [wc, List.mem_append, List.mem_cons] at hy
            rcases hy with hy | rfl | hy
            · exact hw_c y (List.mem_of_mem_take hy)
            · exact hc_zero
            · exact hw_c y (List.mem_of_mem_drop hy))
        simpa [wc, mul_assoc] using hwc
      rw [htake, hdrop, hget_snd, hdecomp, mul_sub, sub_mul, map_sub, hfree_c, zero_sub,
        prod_take_mul_algebraMap_mul_drop k' (φ' w[k'].2), map_smul, smul_eq_mul]
    rw [hsum_neg, add_neg_cancel]

private theorem isInfinitesimalFree_of_dualMatrix {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1)
    {B : ι → Subalgebra R A}
    (H : IsFreelyIndependent (dualMatrixFunctional φ φ') fun i ↦ dualSubalgebra (B i)) :
    IsInfinitesimalFree φ φ' B := by
  have hlifted : ∀ w : List (ι × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ x ∈ w, x.2 ∈ B x.1) → (∀ x ∈ w, φ x.2 = 0) →
      φ (w.map Prod.snd).prod = 0 ∧
        φ' (w.map Prod.snd).prod =
          ∑ k : Fin w.length,
            φ' w[k].2 * φ (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod) := by
    intro w hne halt hw hc
    let liftElt (a : A) : DualNumber A :=
      TrivSqZeroExt.inl a - TrivSqZeroExt.inr (algebraMap R A (φ' a))
    let W : List (ι × DualNumber A) := w.map fun x ↦ (x.1, liftElt x.2)
    have hlen_Ww : (W.map Prod.snd).length = w.length := by simp [W]
    have hH := (isFreelyIndependent_iff.mp H) W (by simpa [W] using hne)
      (by simpa [W, List.map_map, Function.comp_def] using halt)
      (by
        simp only [W, List.mem_map]
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨by simpa [liftElt] using hw x hx, ?_⟩
        simp only [liftElt, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_sub]
        exact neg_mem (Subalgebra.algebraMap_mem (B x.1) (φ' x.2)))
      (by
        simp only [W, List.mem_map]
        rintro _ ⟨x, hx, rfl⟩
        ext
        · simpa [liftElt] using hc x hx
        · simp [liftElt, Algebra.algebraMap_eq_smul_one, hφ])
    have hfst_list : (W.map Prod.snd).map TrivSqZeroExt.fst = w.map Prod.snd := by
      simp [W, liftElt, List.map_map, Function.comp_def]
    have hfst_prod : (W.map Prod.snd).prod.fst = (w.map Prod.snd).prod := by
      rw [TrivSqZeroExt.fst_list_prod, hfst_list]
    refine ⟨by simpa [hfst_prod] using congrArg TrivSqZeroExt.fst hH, ?_⟩
    have h2 := congrArg TrivSqZeroExt.snd hH
    rw [snd_dualMatrixFunctional, TrivSqZeroExt.snd_zero, hfst_prod,
      snd_list_prod_dualNumber, map_sum] at h2
    have hsum_neg :
        (∑ k : Fin (W.map Prod.snd).length,
          φ ((((W.map Prod.snd).take k).map TrivSqZeroExt.fst).prod *
            (W.map Prod.snd)[k].snd *
            (((W.map Prod.snd).drop (k + 1)).map TrivSqZeroExt.fst).prod)) =
        -(∑ k : Fin w.length,
          φ' w[k].2 * φ (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod)) := by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (finCongr hlen_Ww) _ _ fun k ↦ ?_
      let k' : Fin w.length := finCongr hlen_Ww k
      have htake : (((W.map Prod.snd).take k).map TrivSqZeroExt.fst) =
          (w.take k').map Prod.snd := by
        rw [List.map_take, hfst_list, List.map_take]; rfl
      have hdrop : (((W.map Prod.snd).drop (k + 1)).map TrivSqZeroExt.fst) =
          (w.drop (k' + 1)).map Prod.snd := by
        rw [List.map_drop, hfst_list, List.map_drop]; rfl
      have hget : (W.map Prod.snd)[k].snd = -algebraMap R A (φ' w[k'].2) := by
        simp [W, liftElt, k', Algebra.algebraMap_eq_smul_one]
      rw [htake, hdrop, hget, mul_neg, neg_mul, map_neg,
        prod_take_mul_algebraMap_mul_drop k' (φ' w[k'].2), map_smul, smul_eq_mul]
    rw [hsum_neg, ← sub_eq_add_neg, sub_eq_zero] at h2
    exact h2
  exact ⟨isFreelyIndependent_iff.mpr fun w hne halt hw hc ↦ (hlifted w hne halt hw hc).1,
    fun w hne halt hw hc ↦ (hlifted w hne halt hw hc).2⟩

/-- **Tseng's dual-number characterization of infinitesimal free independence.** Over a commutative
ring `R` with `φ 1 = 1`, a family of unital subalgebras `B : ι → Subalgebra R A` is infinitesimally
freely independent for `(φ, φ')` if and only if the lifted subalgebras `dualSubalgebra (B i)` are
freely independent over `DualNumber R` with respect to `dualMatrixFunctional φ φ'`. -/
theorem isInfinitesimalFree_iff_dualMatrix {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1)
    {B : ι → Subalgebra R A} :
    IsInfinitesimalFree φ φ' B ↔
      IsFreelyIndependent (dualMatrixFunctional φ φ') fun i ↦ dualSubalgebra (B i) :=
  ⟨dualMatrix_of_isInfinitesimalFree hφ, isInfinitesimalFree_of_dualMatrix hφ⟩

/-- The first infinitesimal mixed moment satisfies the Leibniz rule: if `B` is infinitesimally
freely independent for `(φ, φ')` with `φ 1 = 1` and `φ' 1 = 0`, then for `a ∈ B i` and `b ∈ B j`
with `i ≠ j`, `φ' (a * b) = φ' a * φ b + φ a * φ' b`. -/
theorem IsInfinitesimalFree.apply'_mul_of_ne {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0)
    {i j : ι} (hij : i ≠ j) {a b : A} (ha : a ∈ B i) (hb : b ∈ B j) :
    φ' (a * b) = φ' a * φ b + φ a * φ' b := by
  have hΦ := (isInfinitesimalFree_iff_dualMatrix hφ).mp h
  have hmul := hΦ.apply_mul_of_ne (dualMatrixFunctional_one hφ hφ') hij
    (inl_mem_dualSubalgebra.mpr ha) (inl_mem_dualSubalgebra.mpr hb)
  have hsnd := congrArg TrivSqZeroExt.snd hmul
  rw [← TrivSqZeroExt.inl_mul, dualMatrixFunctional_inl, snd_dualFunctionalPair,
    DualNumber.snd_mul, dualMatrixFunctional_inl, dualMatrixFunctional_inl,
    fst_dualFunctionalPair, snd_dualFunctionalPair, fst_dualFunctionalPair,
    snd_dualFunctionalPair, add_comm] at hsnd
  exact hsnd

/-- Element version of `IsInfinitesimalFree.apply'_mul_of_ne`: for distinct elements of an
infinitesimally free family with `φ 1 = 1` and `φ' 1 = 0`,
`φ' (a i * a j) = φ' (a i) * φ (a j) + φ (a i) * φ' (a j)`. -/
theorem IsInfinitesimalFreeElements.apply'_mul_of_ne {φ φ' : A →ₗ[R] R} {a : ι → A}
    (h : IsInfinitesimalFreeElements φ φ' a) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0)
    {i j : ι} (hij : i ≠ j) :
    φ' (a i * a j) = φ' (a i) * φ (a j) + φ (a i) * φ' (a j) :=
  IsInfinitesimalFree.apply'_mul_of_ne h hφ hφ' hij
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _)

end DualMatrixEquivalence

/-! ### Infinitesimal elements -/

section InfinitesimalElement

variable {R A : Type*}

/-- An element `a : A` is *infinitesimal* with respect to `φ : A → R` if all of its positive-order
moments vanish: `φ (a ^ n) = 0` for every `n ≥ 1`. -/
def IsInfinitesimalElement [Zero R] [Monoid A] (φ : A → R) (a : A) : Prop :=
  ∀ n : ℕ, 1 ≤ n → φ (a ^ n) = 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsInfinitesimalElement`. -/
theorem isInfinitesimalElement_def [Zero R] [Monoid A] (φ : A → R) (a : A) :
    IsInfinitesimalElement φ a = (∀ n : ℕ, 1 ≤ n → φ (a ^ n) = 0) := by
  rfl

@[grind =]
theorem isInfinitesimalElement_iff [Zero R] [Monoid A] {φ : A → R} {a : A} :
    IsInfinitesimalElement φ a ↔ ∀ n : ℕ, 1 ≤ n → φ (a ^ n) = 0 := by
  rfl

/-- Zero is an infinitesimal element whenever `φ 0 = 0`. -/
theorem isInfinitesimalElement_zero [Zero R] [MonoidWithZero A] {φ : A → R} (h0 : φ 0 = 0) :
    IsInfinitesimalElement φ (0 : A) := by
  intro n hn
  rw [zero_pow (by omega), h0]

namespace IsInfinitesimalElement

/-- Every positive power of an infinitesimal element has zero expectation. -/
theorem apply_pow [Zero R] [Monoid A] {φ : A → R} {a : A} (h : IsInfinitesimalElement φ a)
    {n : ℕ} (hn : 1 ≤ n) : φ (a ^ n) = 0 :=
  h n hn

/-- An infinitesimal element is centered (`φ a = 0`). -/
theorem apply_self [Zero R] [Monoid A] {φ : A → R} {a : A} (h : IsInfinitesimalElement φ a) :
    φ a = 0 := by
  simpa using h.apply_pow le_rfl

/-- Scalar multiples of an infinitesimal element are infinitesimal for any `R`-linear functional. -/
theorem smul [CommSemiring R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A}
    (h : IsInfinitesimalElement φ a) (c : R) : IsInfinitesimalElement φ (c • a) := by
  intro n hn
  rw [smul_pow, map_smul, h.apply_pow hn, smul_zero]

/-- The negation of an infinitesimal element is infinitesimal for any `R`-linear functional. -/
theorem neg [CommRing R] [Ring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A}
    (h : IsInfinitesimalElement φ a) : IsInfinitesimalElement φ (-a) := by
  simpa using h.smul (-1 : R)

/-- For a normalized `φ` (`φ 1 = 1`), the moment series of an infinitesimal element is `1`. -/
theorem momentSeries_eq_one [Semiring R] [Monoid A] {φ : A → R} {a : A}
    (h : IsInfinitesimalElement φ a) (hφ : φ 1 = 1) : momentSeries φ a = 1 := by
  ext (_ | n)
  · simp [hφ]
  · simp [h.apply_pow (Nat.succ_pos n)]

/-- Every nonempty constant-tuple free cumulant of an infinitesimal element vanishes. -/
theorem freeCumulant_const_eq_zero [CommRing R] [Monoid A] {φ : A → R} {a : A}
    (h : IsInfinitesimalElement φ a) {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.Nonempty) : freeCumulant φ (fun _ ↦ a) s = 0 := by
  rw [freeCumulant_eq_sum_mu_mul_partitionMoment]
  refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨x, hx⟩ := hs
  have hB := π.1.part_mem.2 hx
  have hcard : 1 ≤ #(π.1.part x) := Finset.one_le_card.2 ⟨x, π.1.mem_part_self.2 hx⟩
  rw [partitionMoment_const, prod_eq_zero hB (h.apply_pow hcard), mul_zero]

/-- The free cumulant series of an infinitesimal element is `1`. -/
theorem freeCumulantSeries_eq_one [CommRing R] [Monoid A] {φ : A → R} {a : A}
    (h : IsInfinitesimalElement φ a) : freeCumulantSeries φ a = 1 := by
  ext (_ | n)
  · simp [freeCumulant_empty]
  · rw [coeff_freeCumulantSeries, coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    exact h.freeCumulant_const_eq_zero univ_nonempty

/-- The `R`-series of an infinitesimal element vanishes identically. -/
theorem rSeries_eq_zero [CommRing R] [Monoid A] {φ : A → R} {a : A}
    (h : IsInfinitesimalElement φ a) : rSeries φ a = 0 := by
  ext n
  rw [coeff_rSeries, map_zero]
  exact h.freeCumulant_const_eq_zero univ_nonempty

end IsInfinitesimalElement

/-- Over a commutative ring, an element is infinitesimal if and only if all of its positive-order
free cumulants vanish. -/
theorem isInfinitesimalElement_iff_freeCumulant_eq_zero [CommRing R] [Monoid A]
    {φ : A → R} {a : A} :
    IsInfinitesimalElement φ a ↔
      ∀ n : ℕ, 1 ≤ n → freeCumulant φ (fun _ : Fin n ↦ a) univ = 0 := by
  refine ⟨fun h n hn ↦ h.freeCumulant_const_eq_zero
      (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩), fun h n hn ↦ ?_⟩
  have hs : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  have hm := apply_prod_eq_sum_prod_freeCumulant φ (fun _ : Fin n ↦ a) hs
  simp only [List.map_const', List.prod_replicate, length_sort, card_univ, Fintype.card_fin] at hm
  rw [hm]
  refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨x, hx⟩ := hs
  have hB := π.1.part_mem.2 hx
  have hcard : 1 ≤ #(π.1.part x) := Finset.one_le_card.2 ⟨x, π.1.mem_part_self.2 hx⟩
  rw [prod_eq_zero hB]
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries, coeff_freeCumulantSeries]
  exact h #(π.1.part x) hcard

end InfinitesimalElement

/-! ### Non-vacuity, non-tautology, and separation witnesses -/

section Witnesses

open DualNumber

/-- Non-vacuity witness: on `DualNumber ℚ`, `ε ≠ 0` is an infinitesimal element for the normalized
evaluation functional `fstHom`. -/
theorem exists_isInfinitesimalElement_dualNumber :
    ∃ (φ : DualNumber ℚ →ₗ[ℚ] ℚ) (a : DualNumber ℚ),
      a ≠ 0 ∧ φ 1 = 1 ∧ IsInfinitesimalElement φ a := by
  let φ : DualNumber ℚ →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
  refine ⟨φ, (ε : DualNumber ℚ), ?_, rfl, ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
  · intro n hn
    change ((ε : DualNumber ℚ) ^ n).fst = 0
    rw [TrivSqZeroExt.fst_pow, DualNumber.fst_eps, zero_pow (by omega)]

/-- Non-tautology witness: on `DualNumber ℚ`, `1` is not an infinitesimal element for `fstHom`. -/
theorem exists_not_isInfinitesimalElement_dualNumber :
    ∃ (φ : DualNumber ℚ →ₗ[ℚ] ℚ) (a : DualNumber ℚ),
      φ 1 = 1 ∧ ¬IsInfinitesimalElement φ a := by
  let φ : DualNumber ℚ →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
  refine ⟨φ, 1, rfl, fun h ↦ ?_⟩
  have h1 : φ 1 = 0 := h.apply_self
  norm_num [φ] at h1

/-- Non-vacuity witness for infinitesimal free independence on a non-subsingleton index (`Fin 2`)
with nontrivial `φ' ≠ 0`: on `DualNumber ℚ`, `(fstHom, sndHom)` makes `(ε, ε)` infinitesimally
freely independent (and even makes `fun _ : Fin 2 ↦ ⊤` infinitesimally free). -/
theorem exists_isInfinitesimalFree_dualNumber :
    ∃ (φ φ' : DualNumber ℚ →ₗ[ℚ] ℚ) (a : Fin 2 → DualNumber ℚ),
      φ 1 = 1 ∧ φ' 1 = 0 ∧ φ' (a 0) ≠ 0 ∧ IsInfinitesimalFreeElements φ φ' a := by
  let φ : DualNumber ℚ →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
  let φ' : DualNumber ℚ →ₗ[ℚ] ℚ := TrivSqZeroExt.sndHom ℚ ℚ
  have hprod_zero : ∀ l : List (DualNumber ℚ), 2 ≤ l.length → (∀ x ∈ l, x.fst = 0) →
      l.prod = 0 := by
    intro l hlen h0
    rcases l with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · simp at hlen
    · simp at hlen
    · have hxy : x * y = 0 := by
        ext <;> simp [h0 x (by simp), h0 y (by simp)]
      rw [List.prod_cons, List.prod_cons, ← mul_assoc, hxy, zero_mul]
  have htop : IsInfinitesimalFree φ φ' (fun _ : Fin 2 ↦ ⊤) := by
    refine ⟨isFreelyIndependent_iff.mpr ?_, ?_⟩
    · intro w hne _ _ hc
      have h0 : ∀ x ∈ w.map Prod.snd, x.fst = 0 := by
        simp only [List.mem_map]
        rintro _ ⟨y, hy, rfl⟩
        exact hc y hy
      rcases w with _ | ⟨x, _ | ⟨y, tl⟩⟩
      · exact (hne rfl).elim
      · simpa using hc x (by simp)
      · rw [hprod_zero _ (by simp) h0, map_zero]
    · intro w hne _ _ hc
      have h0 : ∀ x ∈ w.map Prod.snd, x.fst = 0 := by
        simp only [List.mem_map]
        rintro _ ⟨y, hy, rfl⟩
        exact hc y hy
      rcases w with _ | ⟨x, _ | ⟨y, tl⟩⟩
      · exact (hne rfl).elim
      · simp [φ]
      · rw [hprod_zero _ (by simp) h0, map_zero]
        symm
        refine sum_eq_zero fun k _ ↦ ?_
        have hdrop : φ (((((x :: y :: tl).take k ++ (x :: y :: tl).drop (k + 1)).map
            Prod.snd)).prod) = 0 := by
          set u := ((x :: y :: tl).take k ++ (x :: y :: tl).drop (k + 1)).map Prod.snd
          have hu0 : ∀ z ∈ u, z.fst = 0 := by
            simp only [u, List.mem_map, List.mem_append]
            rintro _ ⟨z, hz | hz, rfl⟩
            · exact hc z (List.mem_of_mem_take hz)
            · exact hc z (List.mem_of_mem_drop hz)
          have hulen : 1 ≤ u.length := by
            simp only [u, List.length_map, List.length_append, List.length_take, List.length_drop,
              List.length_cons]
            omega
          rcases u with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hulen
          · simpa [φ] using hu0 a (by simp)
          · rw [hprod_zero _ (by simp) hu0, map_zero]
        rw [hdrop, mul_zero]
  refine ⟨φ, φ', fun _ ↦ (ε : DualNumber ℚ), rfl, rfl, by simp [φ'], ?_⟩
  exact htop.mono fun _ ↦ le_top

/-- Separation witness: on `Polynomial ℚ`, `φ = coeff 0` and `φ' = coeff 2` satisfy `φ 1 = 1`,
`φ' 1 = 0`, and ordinary `TauCeti.IsFreelyIndependent φ (fun _ : Fin 2 ↦ ⊤)`, yet fail
`IsInfinitesimalFree φ φ' (fun _ : Fin 2 ↦ ⊤)`. -/
theorem exists_isFreelyIndependent_and_not_isInfinitesimalFree :
    ∃ (φ φ' : Polynomial ℚ →ₗ[ℚ] ℚ) (B : Fin 2 → Subalgebra ℚ (Polynomial ℚ)),
      φ 1 = 1 ∧ φ' 1 = 0 ∧ IsFreelyIndependent φ B ∧ ¬IsInfinitesimalFree φ φ' B := by
  let φ : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 0
  let φ' : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 2
  let B : Fin 2 → Subalgebra ℚ (Polynomial ℚ) := fun _ ↦ ⊤
  refine ⟨φ, φ', B, by simp [φ], by simp [φ', Polynomial.coeff_one],
    isFreelyIndependent_iff.mpr ?_, ?_⟩
  · intro w hne _ _ hc
    rcases List.exists_cons_of_ne_nil hne with ⟨x, tl, rfl⟩
    have hx0 : x.2.coeff 0 = 0 := hc x (by simp)
    change ((x.2 * (tl.map Prod.snd).prod).coeff 0) = 0
    rw [Polynomial.mul_coeff_zero, hx0, zero_mul]
  · intro h
    have hX := h.apply'_prod (w := [(0, Polynomial.X), (1, Polynomial.X)]) (by simp) (by simp)
      (by simp [B]) (by simp [φ])
    simp [φ, φ', ← sq] at hX

end Witnesses

end PaperLib.ProbabilityTheory
