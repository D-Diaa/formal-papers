module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Algebra.CyclicQuotient

/-!
# Zero Product, Zero Lie Product, and Two-Sided Zero Product Determined Algebras

This module develops the foundational theory of zero product determined (zpd), zero Lie product
determined (zLpd), and two-sided zero product determined (2-zpd) unital associative algebras over
a commutative semiring or ring `R`:

1. **Core classes and idempotent generation**: `PaperLib.Algebra.IsZeroProductDetermined`,
   `PaperLib.Algebra.IsZeroLieProductDetermined`,
   `PaperLib.Algebra.IsTwoSidedZeroProductDetermined`, and
   `PaperLib.Algebra.IsIdempotentGenerated`, together with `*_iff` unfolding characterizations and a
   bridge to the ring Lie bracket `⁅x, y⁆`.
2. **Commutator reformulation, isomorphism invariance, commutativity, and base rings**: the
   equivalence between `τ₁ (x * y) + τ₂ (y * x)` and `φ x y - φ (x * y) 1 = τ (x * y - y * x)`,
   invariance under `R`-algebra equivalences (`AlgEquiv`), collapse of 2-zpd to zpd for
   commutative algebras, and base-ring instances on `R`.
3. **Brešar's symmetry criterion and basic implications**: the symmetry characterization
   `φ x 1 = φ 1 x` for zpd algebras, the implications from 2-zpd to both zpd and zLpd, and the
   sufficiency of idempotent generation over a commutative ring.
4. **Four-variable transition identity and symmetric specialization**: the associative four-variable
   identity for zpd algebras applied to bilinear functionals vanishing on two-sided zero products,
   and its specialization to symmetric bilinear functionals when `2` is invertible.
5. **Square-zero spans, commutators, products, and infinite-product failure**: the square-zero span
   `PaperLib.Algebra.squareZeroSpan`, center stability, isomorphism transport, the inclusions
   `[A, A]_F ≤ squareZeroSpan F A` for zpd algebras over a field and
   `squareZeroSpan R A ≤ [A, A]_R` for von Neumann regular algebras, binary and finite direct
   product permanence of 2-zpd, and the counterexample `ℕ → ℚ` showing that infinite products fail
   both zpd and 2-zpd over `ℚ`.

## Main definitions

* `PaperLib.Algebra.IsZeroProductDetermined`: zero product determined (zpd) algebras.
* `PaperLib.Algebra.IsZeroLieProductDetermined`: zero Lie product determined (zLpd) algebras.
* `PaperLib.Algebra.IsTwoSidedZeroProductDetermined`: two-sided zero product determined (2-zpd)
  algebras.
* `PaperLib.Algebra.IsIdempotentGenerated`: idempotent-generated algebras.
* `PaperLib.Algebra.squareZeroSpan`: `R`-submodule spanned by square-zero elements.

## Main results

* `PaperLib.Algebra.isZeroProductDetermined_iff`,
  `PaperLib.Algebra.isZeroLieProductDetermined_iff`,
  `PaperLib.Algebra.isZeroLieProductDetermined_iff_lie`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_iff`,
  `PaperLib.Algebra.exists_linearMap_twoSided_iff_sub_one_eq_lie`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_iff_sub_one_eq_lie`: unfolding and commutator
  characterizations.
* `PaperLib.Algebra.isIdempotentGenerated_def`, `PaperLib.Algebra.isIdempotentGenerated_iff`,
  `PaperLib.Algebra.IsIdempotentGenerated.of_algEquiv`,
  `PaperLib.AlgEquiv.isIdempotentGenerated_iff`: idempotent generation and isomorphism invariance.
* `PaperLib.Algebra.IsZeroProductDetermined.of_algEquiv`,
  `PaperLib.AlgEquiv.isZeroProductDetermined_iff`,
  `PaperLib.Algebra.IsZeroLieProductDetermined.of_algEquiv`,
  `PaperLib.AlgEquiv.isZeroLieProductDetermined_iff`,
  `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.of_algEquiv`,
  `PaperLib.AlgEquiv.isTwoSidedZeroProductDetermined_iff`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_iff_isZeroProductDetermined_of_comm`,
  `PaperLib.Algebra.instIsZeroProductDeterminedSelf`,
  `PaperLib.Algebra.instIsTwoSidedZeroProductDeterminedSelf`,
  `PaperLib.Algebra.instIsZeroLieProductDeterminedSelf`: invariance, commutative collapse, and base
  rings.
* `PaperLib.Algebra.isZeroProductDetermined_iff_apply_one_eq_one_apply`,
  `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.isZeroProductDetermined`,
  `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.isZeroLieProductDetermined`,
  `PaperLib.Algebra.IsIdempotentGenerated.isZeroProductDetermined`,
  `PaperLib.Algebra.IsIdempotentGenerated.isTwoSidedZeroProductDetermined_of_comm`: symmetry
  criterion, implications, and idempotent generation.
* `PaperLib.Algebra.IsZeroProductDetermined.bilinForm_four_var_identity`,
  `PaperLib.Algebra.IsZeroProductDetermined.two_smul_eq_of_isSymm`,
  `PaperLib.Algebra.IsZeroProductDetermined.apply_eq_inv_two_mul_of_isSymm`,
  `PaperLib.Algebra.IsZeroProductDetermined.apply_eq_two_inv_mul_of_isSymm`: four-variable
  transition identity and symmetric specialization.
* `PaperLib.Algebra.squareZeroSpan_def`, `PaperLib.Algebra.pow_two_eq_zero_mem_squareZeroSpan`,
  `PaperLib.Algebra.center_mul_mem_squareZeroSpan`, `PaperLib.AlgEquiv.map_squareZeroSpan`,
  `PaperLib.AlgEquiv.mem_squareZeroSpan_iff`,
  `PaperLib.Algebra.IsZeroProductDetermined.commutatorSubmodule_le_squareZeroSpan`,
  `PaperLib.Algebra.squareZeroSpan_le_commutatorSubmodule_of_forall_mul_self`: square-zero span
  and commutator inclusions.
* `PaperLib.Algebra.isTwoSidedZeroProductDetermined_prod_iff`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_pi_iff`,
  `PaperLib.Algebra.not_isZeroProductDetermined_nat_fun_rat`,
  `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_nat_fun_rat`: finite product permanence and
  infinite product counterexample.

## References

* Matej Brešar, *Zero Product Determined Algebras*, Frontiers in Mathematics, Springer, 2021,
  DOI: 10.1007/978-3-030-80242-4.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, DOI: 10.1007/978-1-4419-8616-0.
* Matej Brešar, *Characterizing homomorphisms, derivations and multipliers in rings with
  idempotents*, Proc. Roy. Soc. Edinburgh Sect. A 137 (2007), no. 1, 9–21,
  DOI: 10.1017/s0308210504001088.
* Matej Brešar, Mateja Grašič, and Juana Sánchez Ortega, *Zero product determined matrix algebras*,
  Linear Algebra Appl. 430 (2009), 1486–1498, DOI: 10.1016/j.laa.2007.11.018.
-/

public section

namespace PaperLib

/-! ### 1. Core classes and idempotent generation -/

section CoreDefs

namespace Algebra

/-- An `R`-algebra `A` is **zero product determined** (zpd) if every `R`-bilinear functional
`φ : LinearMap.BilinForm R A` vanishing on pairs `(x, y)` with `x * y = 0` factors linearly
through multiplication: `φ x y = τ (x * y)` for some `τ : A →ₗ[R] R`. -/
class IsZeroProductDetermined (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    Prop where
  /-- Every `R`-bilinear functional vanishing on `{x * y = 0}` factors through multiplication. -/
  exists_linearMap_mul :
    ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y = 0 → φ x y = 0) →
      ∃ τ : A →ₗ[R] R, ∀ x y : A, φ x y = τ (x * y)

/-- Characterization of `PaperLib.Algebra.IsZeroProductDetermined` in terms of bilinear
functionals. -/
@[grind =]
theorem isZeroProductDetermined_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    IsZeroProductDetermined R A ↔
      ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y = 0 → φ x y = 0) →
        ∃ τ : A →ₗ[R] R, ∀ x y : A, φ x y = τ (x * y) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- An `R`-algebra `A` is **zero Lie product determined** (zLpd) if every `R`-bilinear functional
`φ : LinearMap.BilinForm R A` vanishing on commuting pairs `x * y - y * x = 0` factors linearly
through the ring commutator: `φ x y = τ (x * y - y * x)` for some `τ : A →ₗ[R] R`. -/
class IsZeroLieProductDetermined (R A : Type*) [CommRing R] [Ring A] [Algebra R A] : Prop where
  /-- Every `R`-bilinear functional vanishing on `{x * y - y * x = 0}` factors through the ring
  commutator. -/
  exists_linearMap_lie :
    ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y - y * x = 0 → φ x y = 0) →
      ∃ τ : A →ₗ[R] R, ∀ x y : A, φ x y = τ (x * y - y * x)

/-- Characterization of `PaperLib.Algebra.IsZeroLieProductDetermined` in terms of bilinear
functionals. -/
@[grind =]
theorem isZeroLieProductDetermined_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    IsZeroLieProductDetermined R A ↔
      ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y - y * x = 0 → φ x y = 0) →
        ∃ τ : A →ₗ[R] R, ∀ x y : A, φ x y = τ (x * y - y * x) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Algebra.IsZeroLieProductDetermined` using the associative Lie
bracket `⁅x, y⁆`. -/
theorem isZeroLieProductDetermined_iff_lie {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    IsZeroLieProductDetermined R A ↔
      ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, ⁅x, y⁆ = 0 → φ x y = 0) →
        ∃ τ : A →ₗ[R] R, ∀ x y : A, φ x y = τ ⁅x, y⁆ := by
  simp only [Ring.lie_def, isZeroLieProductDetermined_iff]

/-- An `R`-algebra `A` is **two-sided zero product determined** (2-zpd) if every `R`-bilinear
functional `φ : LinearMap.BilinForm R A` vanishing on pairs `(x, y)` with `x * y = 0` and
`y * x = 0` decomposes as `φ x y = τ₁ (x * y) + τ₂ (y * x)` for some `τ₁, τ₂ : A →ₗ[R] R`. -/
class IsTwoSidedZeroProductDetermined (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] : Prop where
  /-- Every `R`-bilinear functional vanishing on `{x * y = 0, y * x = 0}` is a sum of linear
  functionals composed with left and right multiplication. -/
  exists_linearMap_twoSided :
    ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0) →
      ∃ τ₁ τ₂ : A →ₗ[R] R, ∀ x y : A, φ x y = τ₁ (x * y) + τ₂ (y * x)

/-- Characterization of `PaperLib.Algebra.IsTwoSidedZeroProductDetermined` in terms of bilinear
functionals. -/
@[grind =]
theorem isTwoSidedZeroProductDetermined_iff {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] :
    IsTwoSidedZeroProductDetermined R A ↔
      ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0) →
        ∃ τ₁ τ₂ : A →ₗ[R] R, ∀ x y : A, φ x y = τ₁ (x * y) + τ₂ (y * x) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- An `R`-algebra `A` is **idempotent-generated** if it coincides with the `R`-subalgebra
generated by all idempotent elements `{e : A | IsIdempotentElem e}`. -/
def IsIdempotentGenerated (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Prop :=
  _root_.Algebra.adjoin R {e : A | IsIdempotentElem e} = ⊤

/-- Definitional unfolding of `PaperLib.Algebra.IsIdempotentGenerated`. -/
theorem isIdempotentGenerated_def (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    IsIdempotentGenerated R A = (_root_.Algebra.adjoin R {e : A | IsIdempotentElem e} = ⊤) := by
  rfl

/-- Characterization of `PaperLib.Algebra.IsIdempotentGenerated`. -/
@[simp, grind =]
theorem isIdempotentGenerated_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    IsIdempotentGenerated R A ↔ _root_.Algebra.adjoin R {e : A | IsIdempotentElem e} = ⊤ :=
  Iff.rfl

/-- Idempotent generation transfers along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem IsIdempotentGenerated.of_algEquiv {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (hA : IsIdempotentGenerated R A) :
    IsIdempotentGenerated R B := by
  rw [isIdempotentGenerated_iff]
  have himage : (e : A → B) '' {a : A | IsIdempotentElem a} = {b : B | IsIdempotentElem b} := by
    ext b
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      simpa [IsIdempotentElem] using congrArg e ha
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simpa [IsIdempotentElem] using congrArg e.symm hb
  have hmap : (_root_.Algebra.adjoin R {a : A | IsIdempotentElem a}).map (e : A →ₐ[R] B) =
      _root_.Algebra.adjoin R {b : B | IsIdempotentElem b} := by
    rw [AlgHom.map_adjoin]
    simpa only [AlgEquiv.coe_toAlgHom] using congrArg (_root_.Algebra.adjoin R) himage
  rw [← hmap, hA]
  exact SetLike.ext fun b ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm b, trivial, e.apply_symm_apply b⟩⟩

end Algebra

namespace AlgEquiv

/-- Idempotent generation is invariant under `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem isIdempotentGenerated_iff {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsIdempotentGenerated R A ↔ Algebra.IsIdempotentGenerated R B :=
  ⟨Algebra.IsIdempotentGenerated.of_algEquiv e, Algebra.IsIdempotentGenerated.of_algEquiv e.symm⟩

end AlgEquiv

end CoreDefs

/-! ### 2. Commutator reformulation, invariance, commutativity, and base rings -/

section ReformulationAndInvariance

namespace Algebra

/-- A bilinear functional `φ : LinearMap.BilinForm R A` admits a decomposition
`φ x y = τ₁ (x * y) + τ₂ (y * x)` if and only if `φ x y - φ (x * y) 1 = τ (x * y - y * x)` for
some `τ : A →ₗ[R] R`. -/
theorem exists_linearMap_twoSided_iff_sub_one_eq_lie {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (φ : LinearMap.BilinForm R A) :
    (∃ τ₁ τ₂ : A →ₗ[R] R, ∀ x y : A, φ x y = τ₁ (x * y) + τ₂ (y * x)) ↔
      ∃ τ : A →ₗ[R] R, ∀ x y : A, φ x y - φ (x * y) 1 = τ (x * y - y * x) := by
  constructor
  · rintro ⟨τ₁, τ₂, h⟩
    refine ⟨-τ₂, fun x y ↦ ?_⟩
    have h1 := h x y
    have h2 := h (x * y) 1
    rw [mul_one, one_mul] at h2
    simp only [LinearMap.neg_apply, map_sub]
    rw [h1, h2]
    ring
  · rintro ⟨τ, h⟩
    refine ⟨φ.flip 1 + τ, -τ, fun x y ↦ ?_⟩
    have hxy := h x y
    simp only [LinearMap.add_apply, LinearMap.neg_apply]
    calc
      φ x y = φ (x * y) 1 + (φ x y - φ (x * y) 1) := (add_sub_cancel _ _).symm
      _ = φ (x * y) 1 + τ (x * y - y * x) := by rw [hxy]
      _ = (φ.flip 1) (x * y) + τ (x * y) + -τ (y * x) := by
          rw [map_sub]
          change φ (x * y) 1 + (τ (x * y) - τ (y * x)) = φ (x * y) 1 + τ (x * y) + -τ (y * x)
          ring

/-- An `R`-algebra `A` is 2-zpd if and only if every `R`-bilinear functional `φ` vanishing on
two-sided zero products satisfies `φ x y - φ (x * y) 1 = τ (x * y - y * x)` for some
`τ : A →ₗ[R] R`. -/
theorem isTwoSidedZeroProductDetermined_iff_sub_one_eq_lie {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] :
    IsTwoSidedZeroProductDetermined R A ↔
      ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0) →
        ∃ τ : A →ₗ[R] R, ∀ x y : A, φ x y - φ (x * y) 1 = τ (x * y - y * x) := by
  simp only [isTwoSidedZeroProductDetermined_iff, exists_linearMap_twoSided_iff_sub_one_eq_lie]

/-- Zero product determination transfers along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem IsZeroProductDetermined.of_algEquiv {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] [IsZeroProductDetermined R A] (e : A ≃ₐ[R] B) :
    IsZeroProductDetermined R B := by
  rw [isZeroProductDetermined_iff]
  intro φ hφ
  let ψ : LinearMap.BilinForm R A := φ.compl₁₂ e.toLinearMap e.toLinearMap
  have hψ : ∀ x y : A, x * y = 0 → ψ x y = 0 := by
    intro x y hxy
    apply hφ (e x) (e y)
    rw [← map_mul, hxy, map_zero]
  obtain ⟨τ, hτ⟩ := IsZeroProductDetermined.exists_linearMap_mul ψ hψ
  refine ⟨τ.comp e.symm.toLinearMap, fun u v ↦ ?_⟩
  have hcalc := hτ (e.symm u) (e.symm v)
  simpa only [ψ, LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
    LinearMap.comp_apply, map_mul] using hcalc

end Algebra

namespace AlgEquiv

/-- Zero product determination is invariant under `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem isZeroProductDetermined_iff {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsZeroProductDetermined R A ↔ Algebra.IsZeroProductDetermined R B :=
  ⟨fun _ ↦ Algebra.IsZeroProductDetermined.of_algEquiv e,
    fun _ ↦ Algebra.IsZeroProductDetermined.of_algEquiv e.symm⟩

end AlgEquiv

namespace Algebra

/-- Zero Lie product determination transfers along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem IsZeroLieProductDetermined.of_algEquiv {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] [IsZeroLieProductDetermined R A] (e : A ≃ₐ[R] B) :
    IsZeroLieProductDetermined R B := by
  rw [isZeroLieProductDetermined_iff]
  intro φ hφ
  let ψ : LinearMap.BilinForm R A := φ.compl₁₂ e.toLinearMap e.toLinearMap
  have hψ : ∀ x y : A, x * y - y * x = 0 → ψ x y = 0 := by
    intro x y hxy
    apply hφ (e x) (e y)
    rw [← map_mul, ← map_mul, ← map_sub, hxy, map_zero]
  obtain ⟨τ, hτ⟩ := IsZeroLieProductDetermined.exists_linearMap_lie ψ hψ
  refine ⟨τ.comp e.symm.toLinearMap, fun u v ↦ ?_⟩
  have hcalc := hτ (e.symm u) (e.symm v)
  simpa only [ψ, LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
    LinearMap.comp_apply, map_sub, map_mul] using hcalc

end Algebra

namespace AlgEquiv

/-- Zero Lie product determination is invariant under `R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
theorem isZeroLieProductDetermined_iff {R A B : Type*} [CommRing R] [Ring A]
    [Ring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsZeroLieProductDetermined R A ↔ Algebra.IsZeroLieProductDetermined R B :=
  ⟨fun _ ↦ Algebra.IsZeroLieProductDetermined.of_algEquiv e,
    fun _ ↦ Algebra.IsZeroLieProductDetermined.of_algEquiv e.symm⟩

end AlgEquiv

namespace Algebra

/-- Two-sided zero product determination transfers along an `R`-algebra isomorphism
`e : A ≃ₐ[R] B`. -/
theorem IsTwoSidedZeroProductDetermined.of_algEquiv {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] [IsTwoSidedZeroProductDetermined R A]
    (e : A ≃ₐ[R] B) :
    IsTwoSidedZeroProductDetermined R B := by
  rw [isTwoSidedZeroProductDetermined_iff]
  intro φ hφ
  let ψ : LinearMap.BilinForm R A := φ.compl₁₂ e.toLinearMap e.toLinearMap
  have hψ : ∀ x y : A, x * y = 0 → y * x = 0 → ψ x y = 0 := by
    intro x y hxy hyx
    apply hφ (e x) (e y)
    · rw [← map_mul, hxy, map_zero]
    · rw [← map_mul, hyx, map_zero]
  obtain ⟨τ₁, τ₂, hτ⟩ := IsTwoSidedZeroProductDetermined.exists_linearMap_twoSided ψ hψ
  refine ⟨τ₁.comp e.symm.toLinearMap, τ₂.comp e.symm.toLinearMap, fun u v ↦ ?_⟩
  have hcalc := hτ (e.symm u) (e.symm v)
  simpa only [ψ, LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
    LinearMap.comp_apply, map_mul] using hcalc

end Algebra

namespace AlgEquiv

/-- Two-sided zero product determination is invariant under `R`-algebra isomorphism
`e : A ≃ₐ[R] B`. -/
theorem isTwoSidedZeroProductDetermined_iff {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsTwoSidedZeroProductDetermined R A ↔ Algebra.IsTwoSidedZeroProductDetermined R B :=
  ⟨fun _ ↦ Algebra.IsTwoSidedZeroProductDetermined.of_algEquiv e,
    fun _ ↦ Algebra.IsTwoSidedZeroProductDetermined.of_algEquiv e.symm⟩

end AlgEquiv

namespace Algebra

/-- For a commutative `R`-algebra `A`, two-sided zero product determination is equivalent to zero
product determination. -/
theorem isTwoSidedZeroProductDetermined_iff_isZeroProductDetermined_of_comm {R A : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A] :
    IsTwoSidedZeroProductDetermined R A ↔ IsZeroProductDetermined R A := by
  simp only [isTwoSidedZeroProductDetermined_iff, isZeroProductDetermined_iff]
  constructor
  · intro h φ hφ
    obtain ⟨τ₁, τ₂, hτ⟩ := h φ fun x y hxy _ ↦ hφ x y hxy
    refine ⟨τ₁ + τ₂, fun x y ↦ ?_⟩
    rw [hτ x y, mul_comm y x, LinearMap.add_apply]
  · intro h φ hφ
    obtain ⟨τ, hτ⟩ := h φ fun x y hxy ↦ hφ x y hxy (by rw [mul_comm, hxy])
    exact ⟨τ, 0, fun x y ↦ by simp [hτ x y]⟩

/-- Any commutative semiring `R` is zero product determined over itself. -/
instance instIsZeroProductDeterminedSelf {R : Type*} [CommSemiring R] :
    IsZeroProductDetermined R R where
  exists_linearMap_mul φ _ := by
    refine ⟨φ.flip 1, fun x y ↦ ?_⟩
    have h1 : φ x y = x * (y * φ 1 1) := by
      conv_lhs => rw [← mul_one x, ← mul_one y, ← smul_eq_mul x 1, ← smul_eq_mul y 1]
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    have h2 : φ (x * y) 1 = (x * y) * φ 1 1 := by
      conv_lhs => rw [← mul_one (x * y), ← smul_eq_mul (x * y) 1]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [h1]
    change x * (y * φ 1 1) = φ (x * y) 1
    rw [h2, mul_assoc]

/-- Any commutative semiring `R` is two-sided zero product determined over itself. -/
instance instIsTwoSidedZeroProductDeterminedSelf {R : Type*} [CommSemiring R] :
    IsTwoSidedZeroProductDetermined R R :=
  isTwoSidedZeroProductDetermined_iff_isZeroProductDetermined_of_comm.mpr inferInstance

/-- Any commutative ring `R` is zero Lie product determined over itself. -/
instance instIsZeroLieProductDeterminedSelf {R : Type*} [CommRing R] :
    IsZeroLieProductDetermined R R where
  exists_linearMap_lie φ hφ :=
    ⟨0, fun x y ↦ by
      simp only [LinearMap.zero_apply]
      exact hφ x y (by rw [mul_comm, sub_self])⟩

end Algebra

end ReformulationAndInvariance

/-! ### 3. Symmetry criterion, basic implications, and idempotent generation -/

section SymmetryAndImplications

namespace Algebra

/-- **Brešar's symmetry criterion**: an `R`-algebra `A` is zero product determined if and only if
every `R`-bilinear functional `φ` vanishing on `{x * y = 0}` satisfies `φ x 1 = φ 1 x` for all
`x : A`. -/
theorem isZeroProductDetermined_iff_apply_one_eq_one_apply {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] :
    IsZeroProductDetermined R A ↔
      ∀ φ : LinearMap.BilinForm R A, (∀ x y : A, x * y = 0 → φ x y = 0) →
        ∀ x : A, φ x 1 = φ 1 x := by
  rw [isZeroProductDetermined_iff]
  constructor
  · intro h φ hφ x
    obtain ⟨τ, hτ⟩ := h φ hφ
    rw [hτ x 1, mul_one, hτ 1 x, one_mul]
  · intro h φ hφ
    refine ⟨φ.flip 1, fun a b ↦ ?_⟩
    let ψ : LinearMap.BilinForm R A := φ.compl₁₂ (LinearMap.mul R A a) LinearMap.id
    have hψ : ∀ x y : A, x * y = 0 → ψ x y = 0 := by
      intro x y hxy
      apply hφ
      simp only [LinearMap.mul_apply', mul_assoc, hxy, mul_zero]
    have hsym := h ψ hψ b
    simpa [ψ] using hsym.symm

/-- Every two-sided zero product determined `R`-algebra is zero product determined. -/
theorem IsTwoSidedZeroProductDetermined.isZeroProductDetermined {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [IsTwoSidedZeroProductDetermined R A] :
    IsZeroProductDetermined R A := by
  rw [isZeroProductDetermined_iff_apply_one_eq_one_apply]
  intro φ hφ x
  obtain ⟨τ₁, τ₂, hτ⟩ := IsTwoSidedZeroProductDetermined.exists_linearMap_twoSided φ
    fun u v huv _ ↦ hφ u v huv
  rw [hτ x 1, hτ 1 x, mul_one, one_mul]

/-- Every two-sided zero product determined `R`-algebra is zero Lie product determined. -/
theorem IsTwoSidedZeroProductDetermined.isZeroLieProductDetermined {R A : Type*} [CommRing R]
    [Ring A] [Algebra R A] [IsTwoSidedZeroProductDetermined R A] :
    IsZeroLieProductDetermined R A := by
  rw [isZeroLieProductDetermined_iff]
  intro φ hφ
  obtain ⟨τ₁, τ₂, hτ⟩ := IsTwoSidedZeroProductDetermined.exists_linearMap_twoSided φ
    fun x y hxy hyx ↦ hφ x y (by rw [hxy, hyx, sub_self])
  have h1 : ∀ x : A, τ₂ x = -τ₁ x := fun x ↦ by
    have hx := hφ x 1 (by rw [mul_one, one_mul, sub_self])
    rw [hτ x 1, mul_one, one_mul] at hx
    exact eq_neg_of_add_eq_zero_right hx
  refine ⟨τ₁, fun x y ↦ ?_⟩
  rw [hτ x y, h1 (y * x), map_sub, sub_eq_add_neg]

/-- Every idempotent-generated `R`-algebra over a commutative ring `R` is zero product
determined. -/
theorem IsIdempotentGenerated.isZeroProductDetermined {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (hA : IsIdempotentGenerated R A) :
    IsZeroProductDetermined R A := by
  rw [isZeroProductDetermined_iff_apply_one_eq_one_apply]
  intro φ hφ a
  let S : Subalgebra R A :=
    { carrier := {s : A | ∀ x y : A, φ (x * s) y = φ x (s * y)}
      mul_mem' := fun {s t} hs ht x y ↦ by
        rw [← mul_assoc, ht (x * s) y, hs x (t * y), mul_assoc]
      one_mem' := fun x y ↦ by rw [mul_one, one_mul]
      add_mem' := fun {s t} hs ht x y ↦ by
        simp only [mul_add, add_mul, map_add, LinearMap.add_apply, hs x y, ht x y]
      zero_mem' := fun x y ↦ by simp only [mul_zero, zero_mul, map_zero, LinearMap.zero_apply]
      algebraMap_mem' := fun r x y ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
          one_mul, map_smul, LinearMap.smul_apply] }
  have hsub : {e : A | IsIdempotentElem e} ⊆ S := by
    intro e (he : e * e = e) x y
    have h1 : φ (x * e) ((1 - e) * y) = 0 := by
      apply hφ
      calc
        x * e * ((1 - e) * y) = x * (e * (1 - e)) * y := by simp only [mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, he, sub_self, mul_zero, zero_mul]
    have h2 : φ (x * (1 - e)) (e * y) = 0 := by
      apply hφ
      calc
        x * (1 - e) * (e * y) = x * ((1 - e) * e) * y := by simp only [mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, he, sub_self, mul_zero, zero_mul]
    rw [sub_mul, one_mul, map_sub, sub_eq_zero] at h1
    rw [mul_sub, mul_one, map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
    exact h1.trans h2.symm
  have htop : (⊤ : Subalgebra R A) ≤ S := by
    rw [← isIdempotentGenerated_iff.mp hA]
    exact Algebra.adjoin_le hsub
  have ha_mem : a ∈ S := htop trivial
  simpa only [one_mul, mul_one] using ha_mem 1 1

/-- Every commutative idempotent-generated `R`-algebra over a commutative ring `R` is two-sided
zero product determined. -/
theorem IsIdempotentGenerated.isTwoSidedZeroProductDetermined_of_comm {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (hA : IsIdempotentGenerated R A) :
    IsTwoSidedZeroProductDetermined R A :=
  isTwoSidedZeroProductDetermined_iff_isZeroProductDetermined_of_comm.mpr hA.isZeroProductDetermined

end Algebra

end SymmetryAndImplications

/-! ### 4. Four-variable transition identity and symmetric specialization -/

section FourVariableIdentity

namespace Algebra

/-- **Four-variable associative transition identity**: if `A` is zpd over a commutative ring `R`
and `φ` vanishes whenever `u * v = 0` and `v * u = 0`, then
`φ (x * y) (z * w) + φ (w * x) (y * z) = φ x (y * z * w) + φ (w * x * y) z` for all
`x, y, z, w : A`. -/
theorem IsZeroProductDetermined.bilinForm_four_var_identity {R A : Type*} [CommRing R] [Semiring A]
    [Algebra R A] [IsZeroProductDetermined R A] (φ : LinearMap.BilinForm R A)
    (hφ : ∀ u v : A, u * v = 0 → v * u = 0 → φ u v = 0) (x y z w : A) :
    φ (x * y) (z * w) + φ (w * x) (y * z) = φ x (y * z * w) + φ (w * x * y) z := by
  have hstep : ∀ (r s : A), r * s = 0 → ∀ (a b t : A),
      φ (a * r) (s * b * t) = φ (t * a * r) (s * b) := by
    intro r s hrs a b t
    let ψ₁ : LinearMap.BilinForm R A :=
      φ.flip.compl₁₂ (LinearMap.mul R A (s * b)) ((LinearMap.mul R A).flip (a * r))
    have hψ₁ : ∀ u v : A, u * v = 0 → ψ₁ u v = 0 := by
      intro u v huv
      apply hφ
      · calc
          v * (a * r) * (s * b * u) = v * (a * ((r * s) * (b * u))) := by simp only [mul_assoc]
          _ = 0 := by rw [hrs, zero_mul, mul_zero, mul_zero]
      · calc
          s * b * u * (v * (a * r)) = s * (b * ((u * v) * (a * r))) := by simp only [mul_assoc]
          _ = 0 := by rw [huv, zero_mul, mul_zero, mul_zero]
    have hsym := (isZeroProductDetermined_iff_apply_one_eq_one_apply.mp inferInstance) ψ₁ hψ₁ t
    simpa [ψ₁, mul_assoc] using hsym
  let ψ₂ : LinearMap.BilinForm R A :=
    φ.compl₁₂ (LinearMap.mul R A w) ((LinearMap.mul R A).flip z) -
      φ.compl₁₂ LinearMap.id ((LinearMap.mul R A).flip (z * w))
  have hψ₂ : ∀ r s : A, r * s = 0 → ψ₂ r s = 0 := by
    intro r s hrs
    have hs := hstep r s hrs 1 z w
    simp only [one_mul, mul_one, mul_assoc] at hs
    simp only [ψ₂, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.flip_apply, LinearMap.id_apply]
    rw [← hs, sub_self]
  obtain ⟨τ, hτ⟩ := IsZeroProductDetermined.exists_linearMap_mul ψ₂ hψ₂
  have hmain : ψ₂ x y = ψ₂ (x * y) 1 := by
    rw [hτ x y, hτ (x * y) 1, mul_one]
  simp only [ψ₂, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, LinearMap.id_apply, one_mul] at hmain
  rw [← mul_assoc w x y, ← mul_assoc y z w] at hmain
  simpa only [add_comm] using sub_eq_sub_iff_add_eq_add.mp hmain

/-- Specialization of the four-variable transition identity to symmetric bilinear functionals
vanishing on two-sided zero products: `(2 : R) • φ y w = φ (y * w + w * y) 1`. -/
theorem IsZeroProductDetermined.two_smul_eq_of_isSymm {R A : Type*} [CommRing R] [Semiring A]
    [Algebra R A] [IsZeroProductDetermined R A] (φ : LinearMap.BilinForm R A)
    (hφsymm : φ.IsSymm) (hφ : ∀ u v : A, u * v = 0 → v * u = 0 → φ u v = 0) (y w : A) :
    (2 : R) • φ y w = φ (y * w + w * y) 1 := by
  have hid := bilinForm_four_var_identity φ hφ 1 y 1 w
  simp only [one_mul, mul_one] at hid
  rw [hφsymm.eq w y, hφsymm.eq 1 (y * w), ← two_smul R (φ y w), ← LinearMap.add_apply, ← map_add]
    at hid
  exact hid

/-- When `2` is invertible in `R`, any symmetric bilinear functional vanishing on two-sided zero
products over a zpd `R`-algebra satisfies `φ y w = ⅟(2 : R) * φ (y * w + w * y) 1`. -/
theorem IsZeroProductDetermined.apply_eq_inv_two_mul_of_isSymm {R A : Type*} [CommRing R]
    [Semiring A] [Algebra R A] [IsZeroProductDetermined R A] [Invertible (2 : R)]
    (φ : LinearMap.BilinForm R A) (hφsymm : φ.IsSymm)
    (hφ : ∀ u v : A, u * v = 0 → v * u = 0 → φ u v = 0) (y w : A) :
    φ y w = ⅟(2 : R) * φ (y * w + w * y) 1 := by
  have h := two_smul_eq_of_isSymm φ hφsymm hφ y w
  rw [smul_eq_mul] at h
  rw [← h, invOf_mul_cancel_left]

/-- Over a field `F` with `(2 : F) ≠ 0`, any symmetric bilinear functional vanishing on two-sided
zero products over a zpd `F`-algebra satisfies `φ y w = (2 : F)⁻¹ * φ (y * w + w * y) 1`. -/
theorem IsZeroProductDetermined.apply_eq_two_inv_mul_of_isSymm {F A : Type*} [Field F]
    [Semiring A] [Algebra F A] [IsZeroProductDetermined F A] (h2 : (2 : F) ≠ 0)
    (φ : LinearMap.BilinForm F A) (hφsymm : φ.IsSymm)
    (hφ : ∀ u v : A, u * v = 0 → v * u = 0 → φ u v = 0) (y w : A) :
    φ y w = (2 : F)⁻¹ * φ (y * w + w * y) 1 := by
  have h := two_smul_eq_of_isSymm φ hφsymm hφ y w
  rw [smul_eq_mul] at h
  rw [← h, inv_mul_cancel_left₀ h2]

end Algebra

end FourVariableIdentity

/-! ### 5. Square-zero span, commutators, products, and infinite-product failure -/

section SquareZeroAndProducts

namespace Algebra

/-- The `R`-submodule of `A` spanned by square-zero elements `{a : A | a ^ 2 = 0}`. -/
def squareZeroSpan (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Submodule R A :=
  Submodule.span R {a : A | a ^ 2 = 0}

/-- Definitional unfolding of `PaperLib.Algebra.squareZeroSpan`. -/
theorem squareZeroSpan_def (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    squareZeroSpan R A = Submodule.span R {a : A | a ^ 2 = 0} := by
  rfl

/-- Every square-zero element of `A` belongs to `PaperLib.Algebra.squareZeroSpan R A`. -/
theorem pow_two_eq_zero_mem_squareZeroSpan {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {a : A} (ha : a ^ 2 = 0) : a ∈ squareZeroSpan R A :=
  Submodule.subset_span ha

/-- The square-zero span `PaperLib.Algebra.squareZeroSpan R A` is closed under multiplication by
central elements `z ∈ Subalgebra.center R A`. -/
theorem center_mul_mem_squareZeroSpan {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {z a : A} (hz : z ∈ Subalgebra.center R A) (ha : a ∈ squareZeroSpan R A) :
    z * a ∈ squareZeroSpan R A := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    apply pow_two_eq_zero_mem_squareZeroSpan
    have hcomm : x * z = z * x := Subalgebra.mem_center_iff.mp hz x
    calc
      (z * x) ^ 2 = (z * x) * (z * x) := sq (z * x)
      _ = z * (x * z) * x := by simp only [mul_assoc]
      _ = z * (z * x) * x := by rw [hcomm]
      _ = z * z * (x ^ 2) := by simp only [sq, mul_assoc]
      _ = 0 := by rw [Set.mem_ofPred_eq.mp hx, mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

end Algebra

namespace AlgEquiv

/-- An `R`-algebra isomorphism `e : A ≃ₐ[R] B` maps `PaperLib.Algebra.squareZeroSpan R A` onto
`PaperLib.Algebra.squareZeroSpan R B`. -/
@[simp]
theorem map_squareZeroSpan {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    (Algebra.squareZeroSpan R A).map e.toLinearMap = Algebra.squareZeroSpan R B := by
  rw [Algebra.squareZeroSpan_def, Algebra.squareZeroSpan_def, Submodule.map_span]
  have himage : e.toLinearMap '' {a : A | a ^ 2 = 0} = {b : B | b ^ 2 = 0} := by
    ext b
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      simpa [_root_.AlgEquiv.toLinearMap_apply] using congrArg e ha
    · intro hb
      refine ⟨e.symm b, ?_, by simp⟩
      simpa using congrArg e.symm hb
  rw [himage]

/-- Membership in `PaperLib.Algebra.squareZeroSpan` is preserved and reflected by an `R`-algebra
isomorphism `e : A ≃ₐ[R] B`. -/
@[simp, grind =]
theorem mem_squareZeroSpan_iff {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {a : A} :
    e a ∈ Algebra.squareZeroSpan R B ↔ a ∈ Algebra.squareZeroSpan R A := by
  rw [← map_squareZeroSpan e]
  exact ⟨fun ⟨x, hx, hxe⟩ ↦ by simpa [e.injective hxe] using hx,
    fun ha ↦ ⟨a, ha, rfl⟩⟩

end AlgEquiv

namespace Algebra

/-- For any zero product determined algebra `A` over a field `F`, the commutator submodule
`TauCeti.commutatorSubmodule F A` is contained in `PaperLib.Algebra.squareZeroSpan F A`. -/
theorem IsZeroProductDetermined.commutatorSubmodule_le_squareZeroSpan {F A : Type*} [Field F]
    [Ring A] [Algebra F A] [IsZeroProductDetermined F A] :
    TauCeti.commutatorSubmodule F A ≤ squareZeroSpan F A := by
  intro z hz
  by_contra hnot
  obtain ⟨ω, hωz, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let φ : LinearMap.BilinForm F A :=
    LinearMap.mk₂ F (fun x y ↦ ω (y * x))
      (fun _ _ _ ↦ by simp only [mul_add, map_add])
      (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [add_mul, map_add])
      (fun _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul])
  have hφ : ∀ x y : A, x * y = 0 → φ x y = 0 := by
    intro x y hxy
    have hsq : (y * x) ^ 2 = 0 := by
      calc
        (y * x) ^ 2 = y * (x * y) * x := by simp only [sq, mul_assoc]
        _ = 0 := by rw [hxy, mul_zero, zero_mul]
    exact LinearMap.mem_ker.mp (hker (pow_two_eq_zero_mem_squareZeroSpan hsq))
  obtain ⟨τ, hτ⟩ := IsZeroProductDetermined.exists_linearMap_mul φ hφ
  have hcomm : ∀ x y : A, ω (x * y) = ω (y * x) := by
    intro x y
    have h1 := hτ x y
    have h2 := hτ (x * y) 1
    simp only [φ, LinearMap.mk₂_apply, mul_one, one_mul] at h1 h2
    rw [h1, h2]
  have hle : TauCeti.commutatorSubmodule F A ≤ LinearMap.ker ω :=
    (TauCeti.commutatorSubmodule_le_ker_iff ω).mpr hcomm
  exact hωz (LinearMap.mem_ker.mp (hle hz))

/-- For any von Neumann regular `R`-algebra `A` (`∀ a : A, ∃ b : A, a * b * a = a`), every
square-zero element is a commutator, so
`PaperLib.Algebra.squareZeroSpan R A ≤ TauCeti.commutatorSubmodule R A`. -/
theorem squareZeroSpan_le_commutatorSubmodule_of_forall_mul_self {R A : Type*} [CommRing R]
    [Ring A] [Algebra R A] (hvnr : ∀ a : A, ∃ b : A, a * b * a = a) :
    squareZeroSpan R A ≤ TauCeti.commutatorSubmodule R A := by
  rw [squareZeroSpan_def, Submodule.span_le]
  intro a ha
  have ha2 : a ^ 2 = 0 := ha
  obtain ⟨b, hb⟩ := hvnr a
  have hcomm : a = (a * b) * a - a * (a * b) := by
    calc
      a = a * b * a := hb.symm
      _ = (a * b) * a - (a ^ 2) * b := by rw [ha2, zero_mul, sub_zero]
      _ = (a * b) * a - a * (a * b) := by simp only [sq, mul_assoc]
  rw [hcomm]
  exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R A (a * b) a

/-- Binary direct product permanence of two-sided zero product determination: `A₁ × A₂` is 2-zpd
over `R` if and only if both `A₁` and `A₂` are 2-zpd over `R`. -/
theorem isTwoSidedZeroProductDetermined_prod_iff {R A₁ A₂ : Type*} [CommSemiring R] [Semiring A₁]
    [Semiring A₂] [Algebra R A₁] [Algebra R A₂] :
    IsTwoSidedZeroProductDetermined R (A₁ × A₂) ↔
      IsTwoSidedZeroProductDetermined R A₁ ∧ IsTwoSidedZeroProductDetermined R A₂ := by
  simp only [isTwoSidedZeroProductDetermined_iff]
  constructor
  · intro h
    refine ⟨fun φ₁ hφ₁ ↦ ?_, fun φ₂ hφ₂ ↦ ?_⟩
    · let φ : LinearMap.BilinForm R (A₁ × A₂) :=
        φ₁.compl₁₂ (LinearMap.fst R A₁ A₂) (LinearMap.fst R A₁ A₂)
      have hφ : ∀ x y : A₁ × A₂, x * y = 0 → y * x = 0 → φ x y = 0 := fun x y hxy hyx ↦
        hφ₁ x.1 y.1 (congrArg Prod.fst hxy) (congrArg Prod.fst hyx)
      obtain ⟨τ₁, τ₂, hτ⟩ := h φ hφ
      refine ⟨τ₁.comp (LinearMap.inl R A₁ A₂), τ₂.comp (LinearMap.inl R A₁ A₂), fun x₁ y₁ ↦ ?_⟩
      simpa [φ] using hτ (x₁, 0) (y₁, 0)
    · let φ : LinearMap.BilinForm R (A₁ × A₂) :=
        φ₂.compl₁₂ (LinearMap.snd R A₁ A₂) (LinearMap.snd R A₁ A₂)
      have hφ : ∀ x y : A₁ × A₂, x * y = 0 → y * x = 0 → φ x y = 0 := fun x y hxy hyx ↦
        hφ₂ x.2 y.2 (congrArg Prod.snd hxy) (congrArg Prod.snd hyx)
      obtain ⟨τ₁, τ₂, hτ⟩ := h φ hφ
      refine ⟨τ₁.comp (LinearMap.inr R A₁ A₂), τ₂.comp (LinearMap.inr R A₁ A₂), fun x₂ y₂ ↦ ?_⟩
      simpa [φ] using hτ (0, x₂) (0, y₂)
  · rintro ⟨h₁, h₂⟩ φ hφ
    let φ₁ : LinearMap.BilinForm R A₁ :=
      φ.compl₁₂ (LinearMap.inl R A₁ A₂) (LinearMap.inl R A₁ A₂)
    let φ₂ : LinearMap.BilinForm R A₂ :=
      φ.compl₁₂ (LinearMap.inr R A₁ A₂) (LinearMap.inr R A₁ A₂)
    obtain ⟨τ₁₁, τ₁₂, hτ₁⟩ := h₁ φ₁ fun x₁ y₁ hxy hyx ↦
      hφ (x₁, 0) (y₁, 0) (Prod.ext hxy (mul_zero 0)) (Prod.ext hyx (mul_zero 0))
    obtain ⟨τ₂₁, τ₂₂, hτ₂⟩ := h₂ φ₂ fun x₂ y₂ hxy hyx ↦
      hφ (0, x₂) (0, y₂) (Prod.ext (mul_zero 0) hxy) (Prod.ext (mul_zero 0) hyx)
    refine ⟨τ₁₁.coprod τ₂₁, τ₁₂.coprod τ₂₂, fun x y ↦ ?_⟩
    have hx : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero x.1).symm (zero_add x.2).symm
    have hy : y = (y.1, 0) + (0, y.2) := Prod.ext (add_zero y.1).symm (zero_add y.2).symm
    have hmixed₁ : φ (x.1, 0) (0, y.2) = 0 :=
      hφ (x.1, 0) (0, y.2) (Prod.ext (mul_zero _) (zero_mul _)) (Prod.ext (zero_mul _) (mul_zero _))
    have hmixed₂ : φ (0, x.2) (y.1, 0) = 0 :=
      hφ (0, x.2) (y.1, 0) (Prod.ext (zero_mul _) (mul_zero _)) (Prod.ext (mul_zero _) (zero_mul _))
    have h1 := hτ₁ x.1 y.1
    have h2 := hτ₂ x.2 y.2
    simp only [φ₁, φ₂, LinearMap.compl₁₂_apply, LinearMap.inl_apply, LinearMap.inr_apply] at h1 h2
    calc
      φ x y = φ ((x.1, 0) + (0, x.2)) ((y.1, 0) + (0, y.2)) := by rw [← hx, ← hy]
      _ = φ (x.1, 0) (y.1, 0) + φ (0, x.2) (y.1, 0) +
            (φ (x.1, 0) (0, y.2) + φ (0, x.2) (0, y.2)) := by
          simp only [map_add, LinearMap.add_apply]
      _ = (τ₁₁ (x.1 * y.1) + τ₁₂ (y.1 * x.1)) + (τ₂₁ (x.2 * y.2) + τ₂₂ (y.2 * x.2)) := by
          rw [hmixed₁, hmixed₂, add_zero, zero_add, h1, h2]
      _ = (τ₁₁.coprod τ₂₁) (x * y) + (τ₁₂.coprod τ₂₂) (y * x) := by
          simp only [LinearMap.coprod_apply, Prod.fst_mul, Prod.snd_mul]
          abel

/-- Finite direct product permanence of two-sided zero product determination: for a finite index
type `ι`, `∀ i, B i` is 2-zpd over `R` if and only if each `B i` is 2-zpd over `R`. -/
theorem isTwoSidedZeroProductDetermined_pi_iff {R : Type*} [CommSemiring R] {ι : Type*}
    [Finite ι] (B : ι → Type*) [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)] :
    IsTwoSidedZeroProductDetermined R (∀ i, B i) ↔
      ∀ i, IsTwoSidedZeroProductDetermined R (B i) := by
  classical
  cases nonempty_fintype ι
  simp only [isTwoSidedZeroProductDetermined_iff]
  constructor
  · intro h i φᵢ hφᵢ
    let φ : LinearMap.BilinForm R (∀ j, B j) :=
      φᵢ.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)
    have hφ : ∀ x y : ∀ j, B j, x * y = 0 → y * x = 0 → φ x y = 0 := fun x y hxy hyx ↦
      hφᵢ (x i) (y i) (congrFun hxy i) (congrFun hyx i)
    obtain ⟨τ₁, τ₂, hτ⟩ := h φ hφ
    refine ⟨τ₁.comp (LinearMap.single R B i), τ₂.comp (LinearMap.single R B i), fun a b ↦ ?_⟩
    have hcalc := hτ (Pi.single i a) (Pi.single i b)
    simpa [φ, ← Pi.single_mul] using hcalc
  · intro hB φ hφ
    have hdecomp : ∀ i : ι, ∃ τ₁ τ₂ : B i →ₗ[R] R, ∀ a b : B i,
        φ (Pi.single i a) (Pi.single i b) = τ₁ (a * b) + τ₂ (b * a) := fun i ↦
      hB i (φ.compl₁₂ (LinearMap.single R B i) (LinearMap.single R B i)) fun a b hab hba ↦ by
        apply hφ
        · simp [← Pi.single_mul, hab]
        · simp [← Pi.single_mul, hba]
    choose τ₁f τ₂f hτf using hdecomp
    let τ₁ : (∀ i, B i) →ₗ[R] R := ∑ i : ι, (τ₁f i).comp (LinearMap.proj i)
    let τ₂ : (∀ i, B i) →ₗ[R] R := ∑ i : ι, (τ₂f i).comp (LinearMap.proj i)
    refine ⟨τ₁, τ₂, fun x y ↦ ?_⟩
    have hx : x = ∑ i : ι, Pi.single i (x i) := funext fun k ↦ by simp [Finset.sum_apply]
    have hy : y = ∑ j : ι, Pi.single j (y j) := funext fun k ↦ by simp [Finset.sum_apply]
    have hcross : ∀ i j : ι, i ≠ j → φ (Pi.single i (x i)) (Pi.single j (y j)) = 0 := by
      intro i j hij
      apply hφ
      · ext k; by_cases hk : k = i <;> simp [hk, hij]
      · ext k; by_cases hk : k = i <;> simp [hk, hij]
    calc
      φ x y = φ (∑ i : ι, Pi.single i (x i)) (∑ j : ι, Pi.single j (y j)) := by
          conv_lhs => rw [hx, hy]
      _ = ∑ i : ι, ∑ j : ι, φ (Pi.single i (x i)) (Pi.single j (y j)) := by
          simp only [map_sum, LinearMap.sum_apply]
          exact Finset.sum_comm
      _ = ∑ i : ι, φ (Pi.single i (x i)) (Pi.single i (y i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm) (fun hi ↦
            False.elim (hi (Finset.mem_univ i)))]
      _ = ∑ i : ι, (τ₁f i (x i * y i) + τ₂f i (y i * x i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ hτf i (x i) (y i)
      _ = τ₁ (x * y) + τ₂ (y * x) := by
          simp only [τ₁, τ₂, Finset.sum_add_distrib, LinearMap.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, Pi.mul_apply]

/-- The infinite direct product `ℕ → ℚ` is not zero product determined over `ℚ`. -/
theorem not_isZeroProductDetermined_nat_fun_rat : ¬ IsZeroProductDetermined ℚ (ℕ → ℚ) := by
  intro hzpd
  let I₀ : Ideal (ℕ → ℚ) :=
    { carrier := {x : ℕ → ℚ | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
        simp [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)]⟩
      smul_mem' := fun r _ ⟨N, hx⟩ ↦ ⟨N, fun n hn ↦ by
        simp [hx n hn]⟩ }
  have hI₀_ne_top : I₀ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℕ → ℚ) ∈ I₀ := htop ▸ Submodule.mem_top
    rcases h1 with ⟨N, hN⟩
    exact one_ne_zero (hN N le_rfl)
  obtain ⟨m, hm_max, hI₀_le⟩ := Ideal.exists_le_maximal I₀ hI₀_ne_top
  let _ : Field ((ℕ → ℚ) ⧸ m) := Ideal.Quotient.field m
  let q : (ℕ → ℚ) →ₐ[ℚ] (ℕ → ℚ) ⧸ m := Ideal.Quotient.mkₐ ℚ m
  let t : ℕ → ℚ := fun n ↦ (n : ℚ)
  have hqt_notMem : q t ∉ Submodule.span ℚ {(1 : (ℕ → ℚ) ⧸ m)} := by
    intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hsub : t - c • (1 : ℕ → ℚ) ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change q (t - c • (1 : ℕ → ℚ)) = 0
      rw [map_sub, map_smul, map_one, ← hc, sub_self]
    let u : ℕ → ℚ := fun n ↦ if (n : ℚ) = c then 0 else ((n : ℚ) - c)⁻¹
    let N : ℕ := c.num.natAbs + 1
    have hfin : (t - c • (1 : ℕ → ℚ)) * u - 1 ∈ I₀ := by
      refine ⟨N, fun n hn ↦ ?_⟩
      have hne : (n : ℚ) ≠ c := by
        intro heq
        have hden : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
        rw [← c.num_div_den] at heq
        have hmul : (n : ℚ) * (c.den : ℚ) = (c.num : ℚ) := by
          rw [heq, div_mul_cancel₀ _ hden]
        have hint : (n : ℤ) * (c.den : ℤ) = c.num := by exact_mod_cast hmul
        have hle : n * c.den ≤ c.num.natAbs := by
          have hnat : ((n : ℤ) * (c.den : ℤ)).natAbs = c.num.natAbs := congrArg Int.natAbs hint
          simpa [Int.natAbs_mul] using hnat.le
        have h1 : 1 ≤ c.den := Nat.pos_of_ne_zero c.den_nz
        have h2 : n ≤ n * c.den := Nat.le_mul_of_pos_right n h1
        omega
      have hsub_ne : (n : ℚ) - c ≠ 0 := sub_ne_zero.mpr hne
      simp only [t, u, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        mul_one, hne, ↓reduceIte]
      rw [mul_inv_cancel₀ hsub_ne, sub_self]
    have h1_mem : (1 : ℕ → ℚ) ∈ m := by
      have hprod : (t - c • (1 : ℕ → ℚ)) * u ∈ m := m.mul_mem_right u hsub
      have hdiff := m.sub_mem hprod (hI₀_le hfin)
      simpa using hdiff
    exact hm_max.ne_top ((Ideal.eq_top_iff_one m).mpr h1_mem)
  obtain ⟨ω₂, hω₂t, hω₂_ker⟩ := Submodule.exists_le_ker_of_notMem hqt_notMem
  have hω₂_one : ω₂ 1 = 0 :=
    LinearMap.mem_ker.mp (hω₂_ker (Submodule.subset_span (Set.mem_singleton (1 : (ℕ → ℚ) ⧸ m))))
  have h1_notMem : (1 : (ℕ → ℚ) ⧸ m) ∉ Submodule.span ℚ {q t} := by
    intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc_mul : c * ω₂ (q t) = 0 := by
      calc
        c * ω₂ (q t) = ω₂ (c • q t) := by rw [map_smul, smul_eq_mul]
        _ = ω₂ 1 := by rw [hc]
        _ = 0 := hω₂_one
    have hc0 : c = 0 := (mul_eq_zero.mp hc_mul).resolve_right hω₂t
    have h10 : (1 : (ℕ → ℚ) ⧸ m) = 0 := by
      rw [← hc, hc0, zero_smul]
    exact one_ne_zero h10
  obtain ⟨ω₁, hω₁_one, hω₁_ker⟩ := Submodule.exists_le_ker_of_notMem h1_notMem
  have hω₁t : ω₁ (q t) = 0 :=
    LinearMap.mem_ker.mp (hω₁_ker (Submodule.subset_span (Set.mem_singleton (q t))))
  let φ : LinearMap.BilinForm ℚ (ℕ → ℚ) :=
    (LinearMap.mul ℚ ℚ).compl₁₂ (ω₁.comp q.toLinearMap) (ω₂.comp q.toLinearMap)
  have hφ : ∀ x y : ℕ → ℚ, x * y = 0 → φ x y = 0 := by
    intro x y hxy
    have hmul : q x * q y = 0 := by
      rw [← map_mul, hxy, map_zero]
    simp only [φ, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    rcases mul_eq_zero.mp hmul with hx | hy
    · rw [hx, map_zero, zero_mul]
    · rw [hy, map_zero, mul_zero]
  have hsym := (isZeroProductDetermined_iff_apply_one_eq_one_apply.mp hzpd) φ hφ t
  simp only [φ, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_one, hω₁t, hω₂_one, mul_zero] at hsym
  exact mul_ne_zero hω₁_one hω₂t hsym.symm

/-- The infinite direct product `ℕ → ℚ` is not two-sided zero product determined over `ℚ`. -/
theorem not_isTwoSidedZeroProductDetermined_nat_fun_rat :
    ¬ IsTwoSidedZeroProductDetermined ℚ (ℕ → ℚ) := fun _ ↦
  not_isZeroProductDetermined_nat_fun_rat IsTwoSidedZeroProductDetermined.isZeroProductDetermined

end Algebra

end SquareZeroAndProducts

end PaperLib
