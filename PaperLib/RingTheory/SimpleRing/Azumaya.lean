module

public import PaperLib.Algebra.BrauerGroup.Azumaya
public import PaperLib.RingTheory.NoncommutativeGeometry.QuasiFree
public import PaperLib.RingTheory.RegularLocalRing.AzumayaGlobalDimension
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import PaperLib.Algebra.DualNumber.Polynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators

/-!
# Azumaya Algebras over Commutative Rings: Ideal Correspondence and Fiber Simplicity

This module develops the ideal-theoretic and fiberwise structure of Azumaya algebras (`IsAzumaya`)
over arbitrary commutative rings without assuming projectivity is free (`Module.Free`):

1. **Scalar extension and contraction of ideals**: for any commutative ring `R` and associative
   unital `R`-algebra `A`, `Ideal.twoSidedMap A` sends `I : Ideal R` to the two-sided ideal
   `TwoSidedIdeal.span (algebraMap R A '' I)` (whose underlying set coincides with the
   `R`-submodule `I • ⊤` and whose underlying left ideal is `I.map (algebraMap R A)`), and
   `TwoSidedIdeal.scalarComap R` sends `J : TwoSidedIdeal A` to `J.asIdeal.comap (algebraMap R A)`,
   forming a monotone Galois connection `Ideal.gc_twoSidedMap_scalarComap`.
2. **`R`-linear retraction and center ring isomorphism**: building on `Module.traceIdeal`,
   `Module.Projective.traceIdeal_eq_top`, `IsAzumaya.isCentral`
   (`PaperLib.Algebra.BrauerGroup.Azumaya`), and `IsAzumaya.linearForm`
   (`PaperLib.RingTheory.RegularLocalRing.AzumayaGlobalDimension`),
   `algebraMap R A` admits an explicit `R`-linear retraction `IsAzumaya.retractionOfDualSum` /
   `IsAzumaya.linearForm R A`, every central element `c` satisfies
   `c = algebraMap R A (IsAzumaya.linearForm R A c)` without `[Module.Free R A]`, and
   `IsAzumaya.centerRingEquiv R A : R ≃+* Subring.center A` identifies `R` with the center of `A`.
3. **Endomorphism stability and Auslander–Goldman ideal correspondence**: every `R`-linear
   endomorphism `f : Module.End R A` leaves every two-sided ideal `J : TwoSidedIdeal A` invariant,
   making `Ideal.twoSidedMap A` and `TwoSidedIdeal.scalarComap R` mutually inverse order
   isomorphisms (`IsAzumaya.idealOrderIso R A : Ideal R ≃o TwoSidedIdeal A`) that preserve ideal
   products (hence `J₁ * J₂ = J₂ * J₁` in `TwoSidedIdeal A`), maximal ideals, and prime ideals.
4. **Simplicity criterion, quotient base change, maximal fibers, and concrete witnesses**: an
   Azumaya `R`-algebra `A` is simple iff `R` is a field; `(R ⧸ I) ⊗[R] A` is canonically
   `(R ⧸ I)`-algebra isomorphic to `A ⧸ I.twoSidedMap A` (`IsAzumaya.quotientBaseChangeAlgEquiv`),
   endowing `A ⧸ I.twoSidedMap A` with an Azumaya `(R ⧸ I)`-algebra structure; maximal fibers are
   central simple `(R ⧸ m)`-algebras; and concrete `[Nontrivial]` witnesses are proved on
   `Matrix (Fin 2) (Fin 2) ℤ`, `Matrix (Fin 2) (Fin 2) ℚ`, `DualNumber ℚ`, and
   `ℚ[X] ⧸ Ideal.span {Polynomial.X ^ 2}`.

## Main declarations

* `Ideal.twoSidedMap`, `TwoSidedIdeal.scalarComap`, `Ideal.gc_twoSidedMap_scalarComap`,
  `Ideal.twoSidedMap_mul`: scalar extension and contraction between `Ideal R` and
  `TwoSidedIdeal A`, Galois connection, submodule characterization, and multiplicativity.
* `IsAzumaya.linearForm_algebraMap`, `IsAzumaya.linearForm_comp_algebraLinearMap`,
  `IsAzumaya.retractionOfDualSum`, `IsAzumaya.eq_algebraMap_linearForm_of_mem_center`,
  `IsAzumaya.eq_algebraMap_linearForm_of_mem_subring_center`, `IsAzumaya.centerRingEquiv`:
  `R`-linear retractions of `algebraMap R A` and canonical ring isomorphism
  `R ≃+* Subring.center A` without assuming `A` is free over `R`.
* `IsAzumaya.end_apply_mem_twoSidedIdeal`, `IsAzumaya.scalarComap_twoSidedMap`,
  `IsAzumaya.twoSidedMap_scalarComap`, `IsAzumaya.idealOrderIso`,
  `IsAzumaya.twoSidedIdeal_mul_comm`, `IsAzumaya.isMaximal_twoSidedMap_iff`,
  `IsAzumaya.isMaximal_scalarComap_iff`, `IsAzumaya.isPrime_twoSidedMap_iff`,
  `IsAzumaya.isPrime_scalarComap_iff`: Auslander–Goldman lattice isomorphism and preservation of
  products, maximal ideals, and prime ideals.
* `IsAzumaya.isSimpleRing_iff_isField`, `IsAzumaya.isSimpleRing_of_field`,
  `Ideal.quotientBaseChangeToQuotient`, `Ideal.quotientToQuotientBaseChange`,
  `IsAzumaya.quotientBaseChangeAlgEquiv`, `IsAzumaya.quotientTwoSidedMap`,
  `IsAzumaya.instIsSimpleRingBaseChangeMaximal`, `IsAzumaya.instIsSimpleRingQuotientMaximal`:
  simplicity characterization, quotient base-change isomorphism, and central simple maximal fibers.
* `IsAzumaya.matrix_fin_two_int_witness`, `IsAzumaya.matrix_fin_two_rat_witness`,
  `DualNumber.not_isAzumaya_rat`, `IsAzumaya.dualNumber_rat_non_azumaya_witness`,
  `IsAzumaya.rat_quotient_X_sq_non_azumaya_witness`: concrete `[Nontrivial]` witnesses.
-/

public section

open scoped TensorProduct Polynomial
open TrivSqZeroExt DualNumber

/-! ### 1. Scalar extension and contraction of ideals -/

section IdealExtensionContraction

/-- Two-sided extension `⟨ι(I)⟩_A` of an ideal `I : Ideal R` to an `R`-algebra `A`, defined as
`TwoSidedIdeal.span (algebraMap R A '' (I : Set R))`. -/
def Ideal.twoSidedMap {R : Type*} (A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) : TwoSidedIdeal A :=
  TwoSidedIdeal.span (algebraMap R A '' (I : Set R))

/-- Scalar contraction `ι⁻¹(J)` of a two-sided ideal `J : TwoSidedIdeal A` to the base ring `R`,
defined as `J.asIdeal.comap (algebraMap R A)`. -/
def TwoSidedIdeal.scalarComap (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (J : TwoSidedIdeal A) : Ideal R :=
  J.asIdeal.comap (algebraMap R A)

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Definitional expansion of `Ideal.twoSidedMap`. -/
theorem Ideal.twoSidedMap_def (I : Ideal R) :
    I.twoSidedMap A = TwoSidedIdeal.span (algebraMap R A '' (I : Set R)) := by
  rw [Ideal.twoSidedMap]

/-- For `r ∈ I`, `algebraMap R A r` lies in `I.twoSidedMap A`. -/
theorem Ideal.algebraMap_mem_twoSidedMap {I : Ideal R} {r : R} (hr : r ∈ I) :
    algebraMap R A r ∈ I.twoSidedMap A :=
  TwoSidedIdeal.subset_span ⟨r, hr, rfl⟩

/-- Membership in the two-sided extension `I.twoSidedMap A` is equivalent to membership in the
`R`-submodule `I • (⊤ : Submodule R A)`, because `I • ⊤` already absorbs multiplication on both
sides in `A`. -/
theorem Ideal.mem_twoSidedMap_iff_mem_smul_top {I : Ideal R} {x : A} :
    x ∈ I.twoSidedMap A ↔ x ∈ I • (⊤ : Submodule R A) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine TwoSidedIdeal.span_induction (s := algebraMap R A '' (I : Set R))
      (p := fun y _ ↦ y ∈ I • (⊤ : Submodule R A))
      (fun y ⟨r, hr, hy⟩ ↦ ?_) (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun _ _ ↦ Submodule.neg_mem _)
      (fun a _ _ hy ↦ ?_) (fun b _ _ hx' ↦ ?_) hx
    · rw [← hy, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul hr trivial
    · refine Submodule.smul_induction_on (N := (⊤ : Submodule R A))
        (p := fun y ↦ a * y ∈ I • (⊤ : Submodule R A)) hy
        (fun r hr z _ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr trivial)
        (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    · refine Submodule.smul_induction_on (N := (⊤ : Submodule R A))
        (p := fun y ↦ y * b ∈ I • (⊤ : Submodule R A)) hx'
        (fun r hr z _ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr trivial)
        (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
  · refine Submodule.smul_induction_on (N := (⊤ : Submodule R A))
      (p := fun y ↦ y ∈ I.twoSidedMap A) hx
      (fun r hr a _ ↦ ?_) (fun _ _ ↦ (I.twoSidedMap A).add_mem)
    rw [Algebra.smul_def]
    exact (I.twoSidedMap A).mul_mem_right _ a (Ideal.algebraMap_mem_twoSidedMap hr)

/-- Set-level equality identifying the carrier of `I.twoSidedMap A` with the `R`-submodule
`I • (⊤ : Submodule R A)`. -/
theorem Ideal.coe_twoSidedMap_eq_coe_smul_top (I : Ideal R) :
    ((I.twoSidedMap A : TwoSidedIdeal A) : Set A) =
      ((I • (⊤ : Submodule R A) : Submodule R A) : Set A) :=
  Set.ext fun _ ↦ Ideal.mem_twoSidedMap_iff_mem_smul_top

/-- The underlying left ideal `(I.twoSidedMap A).asIdeal` equals `I.map (algebraMap R A)`. -/
@[simp, grind =]
theorem Ideal.asIdeal_twoSidedMap (I : Ideal R) :
    (I.twoSidedMap A).asIdeal = I.map (algebraMap R A) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [TwoSidedIdeal.mem_asIdeal, Ideal.mem_twoSidedMap_iff_mem_smul_top] at hx
    refine Submodule.smul_induction_on (N := (⊤ : Submodule R A))
      (p := fun y ↦ y ∈ I.map (algebraMap R A)) hx
      (fun r hr a _ ↦ ?_) (fun _ _ ↦ Submodule.add_mem _)
    rw [Algebra.smul_def, Algebra.commutes]
    exact (I.map (algebraMap R A)).mul_mem_left a (Ideal.mem_map_of_mem (algebraMap R A) hr)
  · rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact TwoSidedIdeal.mem_asIdeal.mpr (Ideal.algebraMap_mem_twoSidedMap hr)

/-- Extending the zero ideal `⊥ : Ideal R` yields the zero two-sided ideal `⊥ : TwoSidedIdeal A`. -/
@[simp, grind =]
theorem Ideal.twoSidedMap_bot : (⊥ : Ideal R).twoSidedMap A = ⊥ :=
  TwoSidedIdeal.asIdeal_injective (by simp)

/-- Extending the unit ideal `⊤ : Ideal R` yields the unit two-sided ideal `⊤ : TwoSidedIdeal A`. -/
@[simp, grind =]
theorem Ideal.twoSidedMap_top : (⊤ : Ideal R).twoSidedMap A = ⊤ :=
  TwoSidedIdeal.asIdeal_injective (by simp [Ideal.map_top])

/-- Two-sided scalar extension `Ideal.twoSidedMap A` is monotone. -/
theorem Ideal.twoSidedMap_mono {I₁ I₂ : Ideal R} (h : I₁ ≤ I₂) :
    I₁.twoSidedMap A ≤ I₂.twoSidedMap A :=
  TwoSidedIdeal.span_mono (Set.image_mono h)

variable (A) in
/-- Two-sided scalar extension preserves ideal products over any commutative base ring `R`:
`(I₁ * I₂).twoSidedMap A = I₁.twoSidedMap A * I₂.twoSidedMap A`. -/
theorem Ideal.twoSidedMap_mul (I₁ I₂ : Ideal R) :
    (I₁ * I₂).twoSidedMap A = I₁.twoSidedMap A * I₂.twoSidedMap A := by
  rw [Ideal.twoSidedMap_def, Ideal.twoSidedMap_def, Ideal.twoSidedMap_def,
    TwoSidedIdeal.span_mul_span]
  refine le_antisymm ?_ ?_
  · rw [TwoSidedIdeal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    refine Submodule.mul_induction_on hr (fun r₁ hr₁ r₂ hr₂ ↦ ?_)
      (fun _ _ hx hy ↦ by rw [map_add]; exact (TwoSidedIdeal.span _).add_mem hx hy)
    rw [map_mul]
    exact TwoSidedIdeal.subset_span
      ⟨algebraMap R A r₁, ⟨r₁, hr₁, rfl⟩, 1, algebraMap R A r₂, ⟨r₂, hr₂, rfl⟩, by simp⟩
  · rw [TwoSidedIdeal.span_le]
    rintro _ ⟨_, ⟨r₁, hr₁, rfl⟩, a, _, ⟨r₂, hr₂, rfl⟩, rfl⟩
    have heq : algebraMap R A r₁ * a * algebraMap R A r₂ = algebraMap R A (r₁ * r₂) * a := by
      rw [mul_assoc, ← Algebra.commutes r₂ a, ← mul_assoc, ← map_mul]
    rw [heq]
    exact (TwoSidedIdeal.span _).mul_mem_right _ a
      (TwoSidedIdeal.subset_span ⟨r₁ * r₂, Ideal.mul_mem_mul hr₁ hr₂, rfl⟩)

/-- Definitional expansion of `TwoSidedIdeal.scalarComap`. -/
theorem TwoSidedIdeal.scalarComap_def (J : TwoSidedIdeal A) :
    J.scalarComap R = J.asIdeal.comap (algebraMap R A) := by
  rw [TwoSidedIdeal.scalarComap]

/-- Membership criterion for scalar contraction: `r ∈ J.scalarComap R ↔ algebraMap R A r ∈ J`. -/
@[simp, grind =]
theorem TwoSidedIdeal.mem_scalarComap_iff {J : TwoSidedIdeal A} {r : R} :
    r ∈ J.scalarComap R ↔ algebraMap R A r ∈ J := by
  rw [TwoSidedIdeal.scalarComap_def, Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal]

/-- When `algebraMap R A` is injective, contracting `(⊥ : TwoSidedIdeal A)` yields `⊥ : Ideal R`. -/
@[simp]
theorem TwoSidedIdeal.scalarComap_bot_of_injective
    (hinj : Function.Injective (algebraMap R A)) :
    (⊥ : TwoSidedIdeal A).scalarComap R = ⊥ := by
  ext r
  simp [TwoSidedIdeal.mem_bot, map_eq_zero_iff (algebraMap R A) hinj]

/-- Contracting the unit two-sided ideal `⊤ : TwoSidedIdeal A` yields `⊤ : Ideal R`. -/
@[simp, grind =]
theorem TwoSidedIdeal.scalarComap_top : (⊤ : TwoSidedIdeal A).scalarComap R = ⊤ := by
  ext r
  simp

/-- Scalar contraction `TwoSidedIdeal.scalarComap R` is monotone. -/
theorem TwoSidedIdeal.scalarComap_mono {J₁ J₂ : TwoSidedIdeal A} (h : J₁ ≤ J₂) :
    J₁.scalarComap R ≤ J₂.scalarComap R :=
  fun _ hr ↦ TwoSidedIdeal.mem_scalarComap_iff.mpr (h (TwoSidedIdeal.mem_scalarComap_iff.mp hr))

/-- Scalar extension `Ideal.twoSidedMap A` and scalar contraction `TwoSidedIdeal.scalarComap R`
form a monotone Galois connection between `Ideal R` and `TwoSidedIdeal A`. -/
theorem Ideal.gc_twoSidedMap_scalarComap :
    GaloisConnection (Ideal.twoSidedMap A : Ideal R → TwoSidedIdeal A)
      (TwoSidedIdeal.scalarComap R) := by
  intro I J
  rw [← TwoSidedIdeal.orderIsoIsTwoSided.map_rel_iff]
  change (I.twoSidedMap A).asIdeal ≤ J.asIdeal ↔ I ≤ J.scalarComap R
  rw [Ideal.asIdeal_twoSidedMap, Ideal.map_le_iff_le_comap, TwoSidedIdeal.scalarComap_def]

end IdealExtensionContraction

/-! ### 2. `R`-linear retraction and center ring isomorphism -/

section AzumayaRetractionAndCenter

/-- Given dual forms `ψ : Fin n → Module.Dual R A` and elements `z : Fin n → A` on an `R`-algebra
`A`, the associated `R`-linear map `a ↦ ∑ j, ψ j (a * z j)` sends `1` to `∑ j, ψ j (z j)`. -/
def IsAzumaya.retractionOfDualSum {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (ψ : Fin n → Module.Dual R A) (z : Fin n → A) : A →ₗ[R] R :=
  ∑ j : Fin n, (ψ j).comp (LinearMap.mulRight R (z j))

/-- Evaluation formula for `IsAzumaya.retractionOfDualSum ψ z` at `a : A`. -/
@[simp, grind =]
theorem IsAzumaya.retractionOfDualSum_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n : ℕ} (ψ : Fin n → Module.Dual R A) (z : Fin n → A) (a : A) :
    IsAzumaya.retractionOfDualSum ψ z a = ∑ j : Fin n, ψ j (a * z j) := by
  simp [IsAzumaya.retractionOfDualSum]

/-- Any `R`-linear map `IsAzumaya.retractionOfDualSum ψ z` constructed from a trace
decomposition `∑ j, ψ j (z j) = 1` retracts `algebraMap R A`. -/
theorem IsAzumaya.retractionOfDualSum_algebraMap {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {n : ℕ} {ψ : Fin n → Module.Dual R A} {z : Fin n → A}
    (hψz : ∑ j : Fin n, ψ j (z j) = 1) (r : R) :
    IsAzumaya.retractionOfDualSum ψ z (algebraMap R A r) = r := by
  simp only [IsAzumaya.retractionOfDualSum_apply, ← Algebra.smul_def, map_smul, smul_eq_mul,
    ← Finset.mul_sum, hψz, mul_one]

/-- In an Azumaya `R`-algebra `A`, every central element `c ∈ Subring.center A` satisfies
`c = algebraMap R A (IsAzumaya.retractionOfDualSum ψ z c)` for any trace decomposition
`∑ j, ψ j (z j) = 1`. -/
theorem IsAzumaya.eq_algebraMap_retraction_of_mem_subring_center {R A : Type*} [CommRing R]
    [Ring A] [Algebra R A] [IsAzumaya R A] {n : ℕ} {ψ : Fin n → Module.Dual R A} {z : Fin n → A}
    (hψz : ∑ j : Fin n, ψ j (z j) = 1) {c : A} (hc : c ∈ Subring.center A) :
    c = algebraMap R A (IsAzumaya.retractionOfDualSum ψ z c) := by
  have hcomm_end : ∀ f : Module.End R A, LinearMap.mulLeft R c * f = f * LinearMap.mulLeft R c := by
    intro f
    obtain ⟨w, rfl⟩ := (IsAzumaya.bij (R := R) (A := A)).2 f
    have hcw : AlgHom.mulLeftRight R A (c ⊗ₜ[R] (1 : Aᵐᵒᵖ)) = LinearMap.mulLeft R c := by
      ext x; simp
    rw [← hcw, ← map_mul, ← map_mul]
    congr 1
    exact TensorProduct.inductionOn w
      (fun a _ ↦ by
        simp [Algebra.TensorProduct.tmul_mul_tmul, Subring.mem_center_iff.mp hc a])
      (fun _ _ hx hy ↦ by rw [mul_add, add_mul, hx, hy])
  have hterm : ∀ j : Fin n, ψ j (z j) • c = algebraMap R A (ψ j (c * z j)) := by
    intro j
    let fj : Module.End R A := (Algebra.linearMap R A).comp (ψ j)
    have hj := LinearMap.congr_fun (hcomm_end fj) (z j)
    simpa [fj, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, mul_smul_comm] using hj
  calc c = (1 : R) • c := (one_smul R c).symm
    _ = (∑ j : Fin n, ψ j (z j)) • c := by rw [hψz]
    _ = ∑ j : Fin n, ψ j (z j) • c := Finset.sum_smul ..
    _ = ∑ j : Fin n, algebraMap R A (ψ j (c * z j)) := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = algebraMap R A (IsAzumaya.retractionOfDualSum ψ z c) := by
      simp [IsAzumaya.retractionOfDualSum_apply]

/-- The `R`-linear functional `IsAzumaya.linearForm R A` is a left inverse to `algebraMap R A`. -/
@[simp, grind =]
theorem IsAzumaya.linearForm_algebraMap (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (r : R) :
    IsAzumaya.linearForm R A (algebraMap R A r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, IsAzumaya.linearForm_one, smul_eq_mul, mul_one]

/-- Composing `IsAzumaya.linearForm R A` with `Algebra.linearMap R A` yields `LinearMap.id`,
exhibiting `algebraMap R A` as an `R`-linear split injection. -/
@[simp]
theorem IsAzumaya.linearForm_comp_algebraLinearMap (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] :
    (IsAzumaya.linearForm R A).comp (Algebra.linearMap R A) = LinearMap.id := by
  ext
  simp

/-- Every element `c ∈ Subring.center A` of an Azumaya `R`-algebra `A` lies in the image of
`algebraMap R A` via `c = algebraMap R A (IsAzumaya.linearForm R A c)`, without assuming `A` is a
free `R`-module. -/
theorem IsAzumaya.eq_algebraMap_linearForm_of_mem_subring_center {R A : Type*} [CommRing R]
    [Ring A] [Algebra R A] [IsAzumaya R A] {c : A} (hc : c ∈ Subring.center A) :
    c = algebraMap R A (IsAzumaya.linearForm R A c) := by
  obtain ⟨n, ψ, z, hψz⟩ := Module.exists_sum_dual_apply_eq_one R A
  have hc_eq := IsAzumaya.eq_algebraMap_retraction_of_mem_subring_center hψz hc
  have hlin : IsAzumaya.linearForm R A c = IsAzumaya.retractionOfDualSum ψ z c := by
    have h := congrArg (IsAzumaya.linearForm R A) hc_eq
    rwa [IsAzumaya.linearForm_algebraMap] at h
  exact hlin ▸ hc_eq

/-- Every element `c ∈ Subalgebra.center R A` of an Azumaya `R`-algebra `A` satisfies
`c = algebraMap R A (IsAzumaya.linearForm R A c)`. -/
theorem IsAzumaya.eq_algebraMap_linearForm_of_mem_center {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] {c : A} (hc : c ∈ Subalgebra.center R A) :
    c = algebraMap R A (IsAzumaya.linearForm R A c) :=
  IsAzumaya.eq_algebraMap_linearForm_of_mem_subring_center
    (Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hc))

/-- Canonical ring isomorphism `R ≃+* Subring.center A` between a commutative ring `R` and the
center of any Azumaya `R`-algebra `A`. -/
noncomputable def IsAzumaya.centerRingEquiv (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] : R ≃+* Subring.center A where
  toFun r := ⟨algebraMap R A r, Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes r a).symm⟩
  invFun c := IsAzumaya.linearForm R A c.1
  left_inv r := IsAzumaya.linearForm_algebraMap R A r
  right_inv c := Subtype.ext (IsAzumaya.eq_algebraMap_linearForm_of_mem_subring_center c.2).symm
  map_mul' r₁ r₂ := Subtype.ext (map_mul (algebraMap R A) r₁ r₂)
  map_add' r₁ r₂ := Subtype.ext (map_add (algebraMap R A) r₁ r₂)

/-- Definitional characterization of `IsAzumaya.centerRingEquiv` on elements of `R`. -/
theorem IsAzumaya.centerRingEquiv_def (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (r : R) :
    IsAzumaya.centerRingEquiv R A r =
      ⟨algebraMap R A r, Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes r a).symm⟩ := by
  rw [IsAzumaya.centerRingEquiv]; rfl

/-- Underlying value in `A` of `IsAzumaya.centerRingEquiv R A r` is `algebraMap R A r`. -/
@[simp, grind =]
theorem IsAzumaya.coe_centerRingEquiv_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (r : R) :
    (IsAzumaya.centerRingEquiv R A r : A) = algebraMap R A r := by
  rw [IsAzumaya.centerRingEquiv_def]

/-- Inverse evaluation of `IsAzumaya.centerRingEquiv R A` via `IsAzumaya.linearForm R A`. -/
@[simp, grind =]
theorem IsAzumaya.centerRingEquiv_symm_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (c : Subring.center A) :
    (IsAzumaya.centerRingEquiv R A).symm c = IsAzumaya.linearForm R A c.1 := by
  rw [IsAzumaya.centerRingEquiv]; rfl

end AzumayaRetractionAndCenter

/-! ### 3. Endomorphism stability and Auslander–Goldman ideal correspondence -/

section IdealCorrespondence

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A]

/-- Every `R`-linear endomorphism `f : Module.End R A` of an Azumaya `R`-algebra `A` maps every
two-sided ideal `J : TwoSidedIdeal A` into itself. -/
theorem IsAzumaya.end_apply_mem_twoSidedIdeal (f : Module.End R A) (J : TwoSidedIdeal A)
    {x : A} (hx : x ∈ J) : f x ∈ J := by
  obtain ⟨z, rfl⟩ := (IsAzumaya.bij (R := R) (A := A)).2 f
  exact TensorProduct.inductionOn z
    (fun a bop ↦ by
      rw [AlgHom.mulLeftRight_apply]
      exact J.mul_mem_right (a * x) bop.unop (J.mul_mem_left a x hx))
    (fun _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact J.add_mem h₁ h₂)

/-- Contracting the two-sided extension of `I : Ideal R` in an Azumaya `R`-algebra `A` recovers
`I`. -/
@[simp, grind =]
theorem IsAzumaya.scalarComap_twoSidedMap (I : Ideal R) :
    (I.twoSidedMap A).scalarComap R = I := by
  refine le_antisymm (fun r hr ↦ ?_) (fun _ hr ↦
    TwoSidedIdeal.mem_scalarComap_iff.mpr (Ideal.algebraMap_mem_twoSidedMap hr))
  rw [TwoSidedIdeal.mem_scalarComap_iff, Ideal.mem_twoSidedMap_iff_mem_smul_top] at hr
  have hmap : IsAzumaya.linearForm R A (algebraMap R A r) ∈ I := by
    refine Submodule.smul_induction_on (N := (⊤ : Submodule R A))
      (p := fun y ↦ IsAzumaya.linearForm R A y ∈ I) hr
      (fun s hs _ _ ↦ by rw [map_smul, smul_eq_mul]; exact I.mul_mem_right _ hs)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact I.add_mem h₁ h₂)
  rwa [IsAzumaya.linearForm_algebraMap] at hmap

/-- Extending the scalar contraction of `J : TwoSidedIdeal A` in an Azumaya `R`-algebra `A`
recovers `J`. -/
@[simp, grind =]
theorem IsAzumaya.twoSidedMap_scalarComap (J : TwoSidedIdeal A) :
    (J.scalarComap R).twoSidedMap A = J := by
  refine le_antisymm ?_ (fun x hx ↦ ?_)
  · rw [Ideal.twoSidedMap_def, TwoSidedIdeal.span_le]
    rintro _ ⟨_, hr, rfl⟩
    exact TwoSidedIdeal.mem_scalarComap_iff.mp hr
  · obtain ⟨k, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
    have hx_eq : x = ∑ i : Fin k, algebraMap R A (g x i) * f (Pi.single i 1) := by
      calc x = f (g x) := (LinearMap.congr_fun hfg x).symm
        _ = f (∑ i : Fin k, g x i • Pi.single i 1) := by rw [← pi_eq_sum_univ' (g x)]
        _ = ∑ i : Fin k, g x i • f (Pi.single i 1) := by rw [map_sum]; simp [map_smul]
        _ = ∑ i : Fin k, algebraMap R A (g x i) * f (Pi.single i 1) := by
          simp [Algebra.smul_def]
    rw [hx_eq]
    refine TwoSidedIdeal.finsetSum_mem _ Finset.univ _ fun i _ ↦ ?_
    let gi : Module.End R A := (Algebra.linearMap R A).comp ((LinearMap.proj i).comp g)
    have hgi : gi x ∈ J := IsAzumaya.end_apply_mem_twoSidedIdeal gi J hx
    have hmem : g x i ∈ J.scalarComap R := TwoSidedIdeal.mem_scalarComap_iff.mpr hgi
    exact ((J.scalarComap R).twoSidedMap A).mul_mem_right _ _
      (Ideal.algebraMap_mem_twoSidedMap hmem)

variable (R A) in
/-- Forward evaluation of `IsAzumaya.idealOrderIso R A` coincides with `Ideal.twoSidedMap A`. -/
@[simp, grind =]
theorem IsAzumaya.idealOrderIso_apply (I : Ideal R) :
    IsAzumaya.idealOrderIso R A I = I.twoSidedMap A := by
  ext x
  rw [IsAzumaya.mem_idealOrderIso_apply_iff, Ideal.mem_twoSidedMap_iff_mem_smul_top]

variable (R A) in
/-- Inverse evaluation of `IsAzumaya.idealOrderIso R A` coincides with
`TwoSidedIdeal.scalarComap R`. -/
@[simp, grind =]
theorem IsAzumaya.idealOrderIso_symm_apply (J : TwoSidedIdeal A) :
    (IsAzumaya.idealOrderIso R A).symm J = J.scalarComap R := by
  ext r
  rw [IsAzumaya.mem_idealOrderIso_symm_apply_iff, TwoSidedIdeal.mem_scalarComap_iff]

include R in
/-- Multiplication of two-sided ideals in any Azumaya `R`-algebra `A` is commutative:
`J₁ * J₂ = J₂ * J₁`. -/
theorem IsAzumaya.twoSidedIdeal_mul_comm (J₁ J₂ : TwoSidedIdeal A) : J₁ * J₂ = J₂ * J₁ := by
  rw [← IsAzumaya.twoSidedMap_scalarComap (R := R) J₁,
    ← IsAzumaya.twoSidedMap_scalarComap (R := R) J₂,
    ← Ideal.twoSidedMap_mul, Ideal.mul_comm, Ideal.twoSidedMap_mul]

/-- An ideal `I : Ideal R` is maximal in `R` if and only if its two-sided extension
`I.twoSidedMap A` is a maximal two-sided ideal of `A`. -/
theorem IsAzumaya.isMaximal_twoSidedMap_iff {I : Ideal R} :
    I.IsMaximal ↔ (I.twoSidedMap A).IsMaximal := by
  let e := IsAzumaya.idealOrderIso R A
  rw [Ideal.isMaximal_def, TwoSidedIdeal.isMaximal_iff, ← IsAzumaya.idealOrderIso_apply R A I]
  exact ⟨fun h ↦ ⟨fun htop ↦ h.1 (e.injective (htop.trans e.map_top.symm)),
    fun K hIK ↦ by
      simpa [h.2 (e.symm K) (e.lt_symm_apply.mpr hIK)] using (e.apply_symm_apply K).symm⟩,
    fun h ↦ ⟨fun htop ↦ h.1 (htop ▸ e.map_top),
      fun J hIJ ↦ e.injective ((h.2 (e J) (e.strictMono hIJ)).trans e.map_top.symm)⟩⟩

/-- A two-sided ideal `J : TwoSidedIdeal A` of an Azumaya `R`-algebra `A` has maximal scalar
contraction `J.scalarComap R` in `R` if and only if `J` is maximal in `A`. -/
theorem IsAzumaya.isMaximal_scalarComap_iff {J : TwoSidedIdeal A} :
    (J.scalarComap R).IsMaximal ↔ J.IsMaximal := by
  rw [IsAzumaya.isMaximal_twoSidedMap_iff (R := R) (A := A), IsAzumaya.twoSidedMap_scalarComap]

/-- An ideal `I : Ideal R` is prime in `R` if and only if its two-sided extension
`I.twoSidedMap A` is a prime two-sided ideal of `A`. -/
theorem IsAzumaya.isPrime_twoSidedMap_iff {I : Ideal R} :
    I.IsPrime ↔ (I.twoSidedMap A).IsPrime := by
  let φ : TwoSidedIdeal R ≃o TwoSidedIdeal A :=
    TwoSidedIdeal.orderIsoIdeal.trans (IsAzumaya.idealOrderIso R A)
  have hφ : ∀ K : TwoSidedIdeal R, φ K = K.asIdeal.twoSidedMap A := fun K ↦ by
    change IsAzumaya.idealOrderIso R A K.asIdeal = K.asIdeal.twoSidedMap A
    exact IsAzumaya.idealOrderIso_apply R A K.asIdeal
  have hφ_mul : ∀ K₁ K₂ : TwoSidedIdeal R, φ (K₁ * K₂) = φ K₁ * φ K₂ := fun K₁ K₂ ↦ by
    rw [hφ, hφ, hφ, TwoSidedIdeal.asIdeal_mul, Ideal.twoSidedMap_mul]
  let P : TwoSidedIdeal R := TwoSidedIdeal.orderIsoIdeal.symm I
  have hP : P.asIdeal = I := TwoSidedIdeal.orderIsoIdeal.apply_symm_apply I
  have hcomm : I.IsPrime ↔ P.IsPrime := by
    rw [TwoSidedIdeal.isPrime_iff_asIdeal_isPrime, hP]
  have hI : I.twoSidedMap A = φ P := by rw [hφ, hP]
  rw [hcomm, hI, TwoSidedIdeal.isPrime_iff, TwoSidedIdeal.isPrime_iff]
  refine and_congr
    ⟨fun h htop ↦ h (φ.injective (htop.trans φ.map_top.symm)),
     fun h htop ↦ h (htop ▸ φ.map_top)⟩
    ⟨fun h L₁ L₂ hL ↦ ?_, fun h K₁ K₂ hK ↦ ?_⟩
  · have hpre : φ.symm L₁ * φ.symm L₂ ≤ P := by
      rw [← φ.map_rel_iff, hφ_mul, φ.apply_symm_apply, φ.apply_symm_apply]
      exact hL
    exact (h hpre).imp
      (fun h₁ ↦ by simpa using φ.monotone h₁)
      (fun h₂ ↦ by simpa using φ.monotone h₂)
  · have himg : φ K₁ * φ K₂ ≤ φ P := by rw [← hφ_mul]; exact φ.monotone hK
    exact (h himg).imp (fun h₁ ↦ φ.map_rel_iff.mp h₁) (fun h₂ ↦ φ.map_rel_iff.mp h₂)

/-- A two-sided ideal `J : TwoSidedIdeal A` of an Azumaya `R`-algebra `A` has prime scalar
contraction `J.scalarComap R` in `R` if and only if `J` is prime in `A`. -/
theorem IsAzumaya.isPrime_scalarComap_iff {J : TwoSidedIdeal A} :
    (J.scalarComap R).IsPrime ↔ J.IsPrime := by
  rw [IsAzumaya.isPrime_twoSidedMap_iff (R := R) (A := A), IsAzumaya.twoSidedMap_scalarComap]

end IdealCorrespondence

/-! ### 4. Simplicity criterion, quotient base change, and maximal fibers -/

section SimplicityAndQuotientBaseChange

/-- Every Azumaya algebra `A` over a field `K` is a simple ring (`IsSimpleRing A`). Note that `K`
is not determined by `A` alone, so this is a named theorem (while base-change and quotient fibers
carrying `K` or `R` in their type register global `IsSimpleRing` instances below). -/
theorem IsAzumaya.isSimpleRing_of_field (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [IsAzumaya K A] : IsSimpleRing A :=
  (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := A)).mpr (Field.toIsField K)

namespace IsAzumaya

/-- Base-changing any Azumaya `R`-algebra `A` to a field `K` (`[Algebra R K]`) produces a simple
ring `K ⊗[R] A`. -/
instance instIsSimpleRingBaseChangeOfField (R K A : Type*) [CommRing R] [Field K]
    [Algebra R K] [Ring A] [Algebra R A] [IsAzumaya R A] : IsSimpleRing (K ⊗[R] A) :=
  IsAzumaya.isSimpleRing_of_field K (K ⊗[R] A)

end IsAzumaya

namespace Ideal

/-- Canonical `(R ⧸ I)`-algebra structure on `A ⧸ I.twoSidedMap A` (which coincides definitionally
with `A ⧸ (I.twoSidedMap A).asIdeal`). -/
instance instAlgebraQuotientTwoSidedMap {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) : Algebra (R ⧸ I) (A ⧸ I.twoSidedMap A) :=
  Ideal.Quotient.algebraQuotientOfLEComap (P := (I.twoSidedMap A).asIdeal)
    fun _ hr ↦ TwoSidedIdeal.mem_asIdeal.mpr (Ideal.algebraMap_mem_twoSidedMap hr)

/-- Compatible scalar tower `IsScalarTower R (R ⧸ I) (A ⧸ I.twoSidedMap A)`. -/
instance instIsScalarTowerQuotientTwoSidedMap {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (I : Ideal R) : IsScalarTower R (R ⧸ I) (A ⧸ I.twoSidedMap A) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end Ideal

private lemma commutes_ofId_mkAlgHom {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) (q : R ⧸ I) (a : A) :
    Commute (Algebra.ofId (R ⧸ I) (A ⧸ I.twoSidedMap A) q)
      (TwoSidedIdeal.Quotient.mkAlgHom R (I.twoSidedMap A) a) := by
  rw [commute_iff_eq, Algebra.ofId_apply]
  exact Algebra.commutes q _

/-- Explicit forward `(R ⧸ I)`-algebra homomorphism
`((R ⧸ I) ⊗[R] A) →ₐ[R ⧸ I] A ⧸ I.twoSidedMap A` sending `q ⊗ₜ a` to
`q • TwoSidedIdeal.Quotient.mk (I.twoSidedMap A) a`. -/
def Ideal.quotientBaseChangeToQuotient {R : Type*} (A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) : ((R ⧸ I) ⊗[R] A) →ₐ[R ⧸ I] (A ⧸ I.twoSidedMap A) :=
  Algebra.TensorProduct.lift (Algebra.ofId (R ⧸ I) (A ⧸ I.twoSidedMap A))
    (TwoSidedIdeal.Quotient.mkAlgHom R (I.twoSidedMap A))
    (commutes_ofId_mkAlgHom I)

/-- Evaluation of `Ideal.quotientBaseChangeToQuotient A I` on pure tensors `q ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem Ideal.quotientBaseChangeToQuotient_tmul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) (q : R ⧸ I) (a : A) :
    Ideal.quotientBaseChangeToQuotient A I (q ⊗ₜ[R] a) =
      q • TwoSidedIdeal.Quotient.mk (I.twoSidedMap A) a := by
  simp [Ideal.quotientBaseChangeToQuotient, Algebra.smul_def]

private lemma includeRight_eq_zero_of_mem_twoSidedMap {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (I : Ideal R) {x : A} (hx : x ∈ I.twoSidedMap A) :
    (Algebra.TensorProduct.includeRight : A →ₐ[R] (R ⧸ I) ⊗[R] A) x = 0 := by
  refine TwoSidedIdeal.span_induction (s := algebraMap R A '' (I : Set R))
    (p := fun y _ ↦ (Algebra.TensorProduct.includeRight : A →ₐ[R] (R ⧸ I) ⊗[R] A) y = 0)
    (fun y ⟨r, hr, hy⟩ ↦ ?_) (map_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun _ _ h ↦ by rw [map_neg, h, neg_zero])
    (fun _ _ _ h ↦ by rw [map_mul, h, mul_zero])
    (fun _ _ _ h ↦ by rw [map_mul, h, zero_mul]) hx
  rw [← hy, AlgHom.commutes]
  change Ideal.Quotient.mk I r ⊗ₜ[R] (1 : A) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.zero_tmul]

/-- Explicit inverse `(R ⧸ I)`-algebra homomorphism `A ⧸ I.twoSidedMap A →ₐ[R ⧸ I] (R ⧸ I) ⊗[R] A`
sending `TwoSidedIdeal.Quotient.mk (I.twoSidedMap A) a` to `1 ⊗ₜ a`. -/
def Ideal.quotientToQuotientBaseChange {R : Type*} (A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) : (A ⧸ I.twoSidedMap A) →ₐ[R ⧸ I] ((R ⧸ I) ⊗[R] A) where
  toFun := TwoSidedIdeal.Quotient.lift (I.twoSidedMap A)
    (Algebra.TensorProduct.includeRight : A →ₐ[R] (R ⧸ I) ⊗[R] A).toRingHom.toNonUnitalRingHom
    fun _ hx ↦ includeRight_eq_zero_of_mem_twoSidedMap I hx
  map_one' := by
    rw [← TwoSidedIdeal.Quotient.mk_one (I.twoSidedMap A), TwoSidedIdeal.Quotient.lift_mk]
    exact map_one (Algebra.TensorProduct.includeRight : A →ₐ[R] (R ⧸ I) ⊗[R] A)
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmk : algebraMap (R ⧸ I) (A ⧸ I.twoSidedMap A) (Ideal.Quotient.mk I r) =
        TwoSidedIdeal.Quotient.mk (I.twoSidedMap A) (algebraMap R A r) := by
      change Ideal.Quotient.mk (I.twoSidedMap A).asIdeal (algebraMap R A r) = _
      exact TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk _ _
    rw [hmk, TwoSidedIdeal.Quotient.lift_mk]
    exact (Algebra.TensorProduct.includeRight : A →ₐ[R] (R ⧸ I) ⊗[R] A).commutes r

/-- Evaluation of `Ideal.quotientToQuotientBaseChange A I` on quotient classes. -/
@[simp, grind =]
theorem Ideal.quotientToQuotientBaseChange_mk {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) (a : A) :
    Ideal.quotientToQuotientBaseChange A I (TwoSidedIdeal.Quotient.mk (I.twoSidedMap A) a) =
      (1 : R ⧸ I) ⊗ₜ[R] a := by
  rw [Ideal.quotientToQuotientBaseChange]
  exact TwoSidedIdeal.Quotient.lift_mk _ _ _ a

/-- Canonical `(R ⧸ I)`-algebra isomorphism `((R ⧸ I) ⊗[R] A) ≃ₐ[R ⧸ I] (A ⧸ I.twoSidedMap A)`
for any commutative ring `R`, `R`-algebra `A`, and ideal `I : Ideal R`. -/
def IsAzumaya.quotientBaseChangeAlgEquiv (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) : ((R ⧸ I) ⊗[R] A) ≃ₐ[R ⧸ I] (A ⧸ I.twoSidedMap A) :=
  AlgEquiv.ofAlgHom (Ideal.quotientBaseChangeToQuotient A I)
    (Ideal.quotientToQuotientBaseChange A I)
    (AlgHom.ext <| TwoSidedIdeal.Quotient.forall.mpr fun a ↦ by simp)
    (Algebra.TensorProduct.ext
      (AlgHom.ext fun q ↦ by
        simp [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'])
      (AlgHom.ext fun a ↦ by simp [Algebra.TensorProduct.includeRight_apply]))

/-- Definitional construction of `IsAzumaya.quotientBaseChangeAlgEquiv` via
`Ideal.quotientBaseChangeToQuotient`. -/
theorem IsAzumaya.quotientBaseChangeAlgEquiv_def (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) :
    (IsAzumaya.quotientBaseChangeAlgEquiv R A I).toAlgHom =
      Ideal.quotientBaseChangeToQuotient A I := by
  rw [IsAzumaya.quotientBaseChangeAlgEquiv]; rfl

/-- Evaluation of `IsAzumaya.quotientBaseChangeAlgEquiv R A I` on pure tensors `q ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem IsAzumaya.quotientBaseChangeAlgEquiv_tmul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (I : Ideal R) (q : R ⧸ I) (a : A) :
    IsAzumaya.quotientBaseChangeAlgEquiv R A I (q ⊗ₜ[R] a) =
      q • TwoSidedIdeal.Quotient.mk (I.twoSidedMap A) a := by
  rw [IsAzumaya.quotientBaseChangeAlgEquiv]
  exact Ideal.quotientBaseChangeToQuotient_tmul I q a

/-- Evaluation of `(IsAzumaya.quotientBaseChangeAlgEquiv R A I).symm` on quotient classes. -/
@[simp, grind =]
theorem IsAzumaya.quotientBaseChangeAlgEquiv_symm_mk {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (I : Ideal R) (a : A) :
    (IsAzumaya.quotientBaseChangeAlgEquiv R A I).symm
      (TwoSidedIdeal.Quotient.mk (I.twoSidedMap A) a) = (1 : R ⧸ I) ⊗ₜ[R] a := by
  rw [IsAzumaya.quotientBaseChangeAlgEquiv]
  exact Ideal.quotientToQuotientBaseChange_mk I a

namespace IsAzumaya

/-- For any Azumaya `R`-algebra `A` and ideal `I : Ideal R`, the quotient `A ⧸ I.twoSidedMap A` is
an Azumaya `(R ⧸ I)`-algebra (`IsAzumaya (R ⧸ I) (A ⧸ I.twoSidedMap A)`). -/
instance quotientTwoSidedMap (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (I : Ideal R) : IsAzumaya (R ⧸ I) (A ⧸ I.twoSidedMap A) :=
  IsAzumaya.of_AlgEquiv (R ⧸ I) ((R ⧸ I) ⊗[R] A) (A ⧸ I.twoSidedMap A)
    (IsAzumaya.quotientBaseChangeAlgEquiv R A I)

/-- For any maximal ideal `m : Ideal R` (`[m.IsMaximal]`) and Azumaya `R`-algebra `A`, the
base-changed fiber `(R ⧸ m) ⊗[R] A` is a simple ring. -/
instance instIsSimpleRingBaseChangeMaximal (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (m : Ideal R) [m.IsMaximal] :
    IsSimpleRing ((R ⧸ m) ⊗[R] A) :=
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  IsAzumaya.isSimpleRing_of_field (R ⧸ m) ((R ⧸ m) ⊗[R] A)

/-- For any maximal ideal `m : Ideal R` (`[m.IsMaximal]`) and Azumaya `R`-algebra `A`, the quotient
fiber `A ⧸ m.twoSidedMap A` is a simple ring. -/
instance instIsSimpleRingQuotientMaximal (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (m : Ideal R) [m.IsMaximal] :
    IsSimpleRing (A ⧸ m.twoSidedMap A) :=
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  IsAzumaya.isSimpleRing_of_field (R ⧸ m) (A ⧸ m.twoSidedMap A)

end IsAzumaya

/-- For every maximal ideal `m : Ideal R`, the base-change fiber `(R ⧸ m) ⊗[R] A` of an Azumaya
`R`-algebra `A` is simultaneously Azumaya over `R ⧸ m`, central over `R ⧸ m`, and a simple ring. -/
theorem IsAzumaya.maximal_fiber_baseChange_central_simple (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (m : Ideal R) [m.IsMaximal] :
    IsAzumaya (R ⧸ m) ((R ⧸ m) ⊗[R] A) ∧
      Algebra.IsCentral (R ⧸ m) ((R ⧸ m) ⊗[R] A) ∧
      IsSimpleRing ((R ⧸ m) ⊗[R] A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- For every maximal ideal `m : Ideal R`, the quotient fiber `A ⧸ m.twoSidedMap A` of an Azumaya
`R`-algebra `A` is simultaneously Azumaya over `R ⧸ m`, central over `R ⧸ m`, and a simple ring. -/
theorem IsAzumaya.maximal_fiber_quotient_central_simple (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] (m : Ideal R) [m.IsMaximal] :
    IsAzumaya (R ⧸ m) (A ⧸ m.twoSidedMap A) ∧
      Algebra.IsCentral (R ⧸ m) (A ⧸ m.twoSidedMap A) ∧
      IsSimpleRing (A ⧸ m.twoSidedMap A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end SimplicityAndQuotientBaseChange

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness over `ℤ`: `Matrix (Fin 2) (Fin 2) ℤ` is an Azumaya `ℤ`-algebra
that is central over `ℤ` and not simple, while its maximal fibers at `Ideal.span {(2 : ℤ)}` and
`Matrix (Fin 2) (Fin 2) (ZMod 2)` are central simple algebras. -/
theorem IsAzumaya.matrix_fin_two_int_witness :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsAzumaya ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      Algebra.IsCentral ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      ¬ IsSimpleRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsSimpleRing ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsSimpleRing (Matrix (Fin 2) (Fin 2) ℤ ⧸
        (Ideal.span {(2 : ℤ)}).twoSidedMap (Matrix (Fin 2) (Fin 2) ℤ)) ∧
      Algebra.IsCentral (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      IsSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  let _ : IsAzumaya ℤ (Matrix (Fin 2) (Fin 2) ℤ) := IsAzumaya.matrix ℤ (Fin 2)
  have hmax2 : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      ((Int.prime_iff_natAbs_prime (k := 2)).mpr Nat.prime_two).irreducible
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : IsAzumaya (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    IsAzumaya.matrix (ZMod 2) (Fin 2)
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, inferInstance, inferInstance,
    inferInstance, inferInstance⟩
  rw [IsAzumaya.isSimpleRing_iff_isField (R := ℤ)]
  exact Int.not_isField

/-- Concrete `[Nontrivial]` witness over `ℚ`: `Matrix (Fin 2) (Fin 2) ℚ` is nontrivial, Azumaya
over `ℚ`, central over `ℚ`, and a simple ring. -/
theorem IsAzumaya.matrix_fin_two_rat_witness :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsAzumaya ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Algebra.IsCentral ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := by
  let _ : IsAzumaya ℚ (Matrix (Fin 2) (Fin 2) ℚ) := IsAzumaya.matrix ℚ (Fin 2)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The dual numbers `DualNumber ℚ` are not an Azumaya `ℚ`-algebra
(`¬ IsAzumaya ℚ (DualNumber ℚ)`). -/
theorem DualNumber.not_isAzumaya_rat : ¬ IsAzumaya ℚ (DualNumber ℚ) := by
  intro hAz
  have hS : IsSimpleRing (DualNumber ℚ) := IsAzumaya.isSimpleRing_of_field ℚ (DualNumber ℚ)
  exact DualNumber.not_isField (R := ℚ) ((isSimpleRing_iff_isField (DualNumber ℚ)).mp hS)

/-- Concrete `[Nontrivial]` separating witness on `DualNumber ℚ`: `DualNumber ℚ` is finitely
generated, free, faithful, and nontrivial over `ℚ`, yet is not an Azumaya `ℚ`-algebra. -/
theorem IsAzumaya.dualNumber_rat_non_azumaya_witness :
    Nontrivial (DualNumber ℚ) ∧
      Module.Finite ℚ (DualNumber ℚ) ∧
      Module.Free ℚ (DualNumber ℚ) ∧
      FaithfulSMul ℚ (DualNumber ℚ) ∧
      ¬ IsAzumaya ℚ (DualNumber ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, DualNumber.not_isAzumaya_rat⟩

/-- Concrete `[Nontrivial]` separating witness on the truncated polynomial algebra
`ℚ[X] ⧸ Ideal.span {Polynomial.X ^ 2}`: it is finitely generated, free, faithful, and nontrivial
over `ℚ`, yet is not an Azumaya `ℚ`-algebra. -/
theorem IsAzumaya.rat_quotient_X_sq_non_azumaya_witness :
    Nontrivial (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}) ∧
      Module.Finite ℚ (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}) ∧
      Module.Free ℚ (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}) ∧
      FaithfulSMul ℚ (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}) ∧
      ¬ IsAzumaya ℚ (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}) := by
  let e : (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}) ≃ₐ[ℚ] DualNumber ℚ :=
    DualNumber.adjoinRootXSqAlgEquiv ℚ
  let _ : Nontrivial (ℚ[X] ⧸ Ideal.span {(Polynomial.X ^ 2 : ℚ[X])}) := e.toEquiv.nontrivial
  refine ⟨inferInstance, Module.Finite.equiv e.symm.toLinearEquiv, inferInstance, inferInstance,
    fun hAz ↦ DualNumber.not_isAzumaya_rat ?_⟩
  exact IsAzumaya.of_AlgEquiv ℚ _ (DualNumber ℚ) e

end Witnesses
