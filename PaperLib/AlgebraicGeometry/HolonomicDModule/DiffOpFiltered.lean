module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Inequality
public import PaperLib.AlgebraicGeometry.DModules.Connection
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.CharacteristicRadical
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Multiplicity
public import PaperLib.AlgebraicGeometry.Variety.Basic
import PaperLib.RingTheory.FilteredAlgebra.Gabber.Involutivity
public import PaperLib.RingTheory.DifferentialOperator.Localization
public import PaperLib.RingTheory.DifferentialOperator.MvPolynomial
public import PaperLib.RingTheory.Poisson.Ideals.Basic
public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Filtered Differential Operators, Characteristic Varieties, and Gabber Involutivity

Develops Grothendieck differential operators on schemes, logarithmic and Picard-twisted extensions,
Weyl order filtrations, principal symbols, characteristic varieties, Bernstein bounds, and Gabber
involutivity.

## Main definitions
* `AlgebraicGeometry.Scheme.openBaseAlgebra`, `AlgebraicGeometry.Scheme.diffOpOrderSection`,
  `AlgebraicGeometry.Scheme.diffOpSectionSubalgebra`,
  `AlgebraicGeometry.Scheme.diffOpSectionFiltration`: Grothendieck differential operators on `X`.
* `Derivation.logarithmicSubmodule`, `Derivation.Logarithmic`, `Derivation.LogDiffOpAlgebra`,
  `Derivation.logToDiffOpAlgHom`: logarithmic derivations and differential operators along `I`.
* `LieRinehartAlgebra.IsClosedTwoForm`, `LieRinehartAlgebra.coboundaryTwoForm`,
  `LieRinehartAlgebra.PicardExtension`, `LieRinehartAlgebra.TwistedDiffOp`:
  Picard algebroids and `(λ, ω)`-twisted differential operators.
* `WeylAlgebra.orderFiltration`, `WeylAlgebra.associatedGradedOrderEquiv`,
  `WeylAlgebra.cotangentSymOrderEquiv`: Weyl order filtration and symbol equivalences.
* `Algebra.Filtration.characteristicIdeal`, `Algebra.Filtration.characteristicVariety`:
  characteristic ideals and characteristic varieties.

## Main results
* `WeylAlgebra.hasCommutatorDegree_orderFiltration`,
  `WeylAlgebra.map_orderFiltration_toPolynomialEndAlgHom`: commutator degree `1` and comparison.
* `Algebra.Filtration.characteristicVariety_eq_union_of_shortExact`: short-exact additivity.
* `Algebra.Filtration.gabber_characteristicIdeal_isCoisotropic`: Gabber's involutivity theorem.
* `WeylAlgebra.bernstein_dimension_bounds_of_isExhaustive`,
  `WeylAlgebra.isCoisotropicIdeal_characteristicIdeal_mvPolynomial`,
  `WeylAlgebra.not_isCoisotropicIdeal_characteristicIdeal_charP`: Bernstein bounds and witnesses.

## References
* O. Gabber, *The integrability of the characteristic variety*, *Amer. J. Math.* **103** (1981),
  no. 3, 445--468, DOI `10.2307/2374101`.
* G. S. Rinehart, *Differential forms on general commutative algebras*, *Trans. Amer. Math. Soc.*
  **108** (1963), 195--222, DOI `10.1090/s0002-9947-1963-0154906-3`.
* J.-E. Björk, *Rings of Differential Operators*, North-Holland Math. Library **21**, 1979,
  DOI `10.1016/s0924-6509(08)x7036-9`.
* R. Hotta, K. Takeuchi, and T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation
  Theory*, Progress in Math. **236**, Birkhäuser, 2008, DOI `10.1007/978-0-8176-4523-6`.
-/
@[expose] public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped LieRinehartAlgebra
/-! ### 1. Grothendieck Differential Operators on Open Subschemes of an `R`-Scheme -/
namespace AlgebraicGeometry.Scheme
section SchemeDiffOp
universe u
variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
/-- Canonical `R`-algebra structure on `Γ(X, U)` induced by `X.baseRingToStructurePresheaf R`. -/
@[instance_reducible] noncomputable def openBaseAlgebra (U : X.Opens) : Algebra R Γ(X, U) :=
  RingHom.toAlgebra ((X.baseRingToStructurePresheaf R).app (op U)).hom
/-- Local `R`-algebra instance on `Γ(X, U)` via `openBaseAlgebra`. -/
noncomputable local instance instOpenBaseAlgebra (U : X.Opens) : Algebra R Γ(X, U) :=
  X.openBaseAlgebra R U
/-- Definitional expansion of `algebraMap` for `AlgebraicGeometry.Scheme.openBaseAlgebra`. -/
theorem algebraMap_openBaseAlgebra_apply (U : X.Opens) (r : R) :
    algebraMap R Γ(X, U) r = (X.baseRingToStructurePresheaf R).app (op U) r := rfl
/-- The `R`-module structure on `Γ(X, U)` associated to `X.openBaseAlgebra R U`. -/
@[instance_reducible] noncomputable def openBaseModule (U : X.Opens) : Module R Γ(X, U) :=
  inferInstance
/-- Grothendieck's `R`-submodule `𝒟^{\le m}_{X/R}(U)` of differential operators of order `≤ m`. -/
noncomputable def diffOpOrderSection (U : X.Opens) (m : ℕ) : Submodule R (Module.End R Γ(X, U)) :=
  TauCeti.differentialOperators R Γ(X, U) Γ(X, U) Γ(X, U) m
/-- Monotonicity of Grothendieck's order filtration `diffOpOrderSection R X U` in `m`. -/
theorem diffOpOrderSection_mono (U : X.Opens) : Monotone (X.diffOpOrderSection R U) :=
  TauCeti.differentialOperators_mono
/-- Grothendieck's `R`-subalgebra `𝒟_{X/R}(U)` of differential operators on `U : X.Opens`. -/
noncomputable def diffOpSectionSubalgebra (U : X.Opens) : Subalgebra R (Module.End R Γ(X, U)) :=
  DifferentialOperator.endSubalgebra R Γ(X, U)
/-- Membership in `X.diffOpSectionSubalgebra R U` holds iff the operator has finite order. -/
theorem mem_diffOpSectionSubalgebra_iff (U : X.Opens) (P : Module.End R Γ(X, U)) :
    P ∈ X.diffOpSectionSubalgebra R U ↔ ∃ m : ℕ, P ∈ X.diffOpOrderSection R U m :=
  DifferentialOperator.mem_endSubalgebra_iff R Γ(X, U)
/-- The induced order filtration on `X.diffOpSectionSubalgebra R U`. -/
noncomputable def diffOpSectionFiltration (U : X.Opens) (m : ℕ) :
    @Submodule R (DifferentialOperator.endSubalgebra R Γ(X, U)) _
      (@AddCommGroup.toAddCommMonoid _
        (DifferentialOperator.endSubalgebra R Γ(X, U)).toRing.toAddCommGroup) inferInstance :=
  DifferentialOperator.endFiltration R Γ(X, U) m
/-- Commutator degree `1` for the order filtration on `X.diffOpSectionSubalgebra R U`. -/
theorem hasCommutatorDegree_diffOpSectionFiltration (U : X.Opens) :
    Algebra.Filtration.HasCommutatorDegree (A := DifferentialOperator.endSubalgebra R Γ(X, U))
      (X.diffOpSectionFiltration R U) 1 :=
  DifferentialOperator.hasCommutatorDegree_endFiltration R Γ(X, U)
/-- Nontriviality witness on `Spec (ℚ[X])`: global operators separate order `0` from order `1`. -/
theorem diffOpOrderSection_affineLine_zero_lt_one :
    let _ : (Spec (.of (Polynomial ℚ))).Over (Spec (.of ℚ)) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))⟩
    (Spec (.of (Polynomial ℚ))).diffOpOrderSection ℚ ⊤ 0 <
      (Spec (.of (Polynomial ℚ))).diffOpOrderSection ℚ ⊤ 1 := by
  let X : Scheme.{0} := Spec (.of (Polynomial ℚ))
  let _ : X.Over (Spec (.of ℚ)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))⟩
  refine lt_of_le_of_ne (X.diffOpOrderSection_mono ℚ ⊤ (Nat.zero_le 1)) fun heq ↦ ?_
  let eIso : CommRingCat.of (Polynomial ℚ) ≅ X.presheaf.obj (op ⊤) := (Scheme.ΓSpecIso _).symm
  have hbase : ∀ r : ℚ, eIso.hom (algebraMap ℚ (Polynomial ℚ) r) = algebraMap ℚ Γ(X, ⊤) r :=
    fun r ↦ by
      change (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (algebraMap ℚ (Polynomial ℚ) r) =
        (X.baseRingToStructurePresheaf ℚ).app (op ⊤) r
      rw [Scheme.baseRingToStructurePresheaf_app_top]
      change (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (algebraMap ℚ (Polynomial ℚ) r) =
        Scheme.Modules.baseRingToGlobalSections ℚ X r
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      exact ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) r
  let eAlg : Polynomial ℚ ≃ₐ[ℚ] Γ(X, ⊤) :=
    AlgEquiv.ofRingEquiv (f := eIso.commRingCatIsoToRingEquiv) hbase
  let D₁ : Γ(X, ⊤) →ₗ[ℚ] Γ(X, ⊤) :=
    eAlg.toLinearMap ∘ₗ Polynomial.derivative ∘ₗ eAlg.symm.toLinearMap
  have hD₁ : D₁ ∈ X.diffOpOrderSection ℚ ⊤ 0 := heq ▸ AlgEquiv.conj_mem_differentialOperators
    (e := eAlg) (DifferentialOperator.derivative_mem_one_polynomial ℚ)
  have hlin := (TauCeti.mem_differentialOperators_zero_iff.mp hD₁) (eAlg Polynomial.X) (eAlg 1)
  have h1 : D₁ (eAlg Polynomial.X • eAlg 1) = eAlg 1 := by
    change D₁ (eAlg Polynomial.X * eAlg 1) = eAlg 1; rw [← map_mul, mul_one]; simp [D₁]
  have h2 : eAlg Polynomial.X • D₁ (eAlg 1) = 0 := by simp [D₁]
  rw [h1, h2] at hlin; exact one_ne_zero (eAlg.injective (hlin.trans (map_zero eAlg).symm))
end SchemeDiffOp
end AlgebraicGeometry.Scheme

/-! ### 2. Logarithmic Derivations and Logarithmic Differential Operators `𝒟_X(log I)` -/

namespace Derivation
section Logarithmic
variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A] (I : Ideal A)
/-- The `A`-submodule `Der_R(log I) ⊆ Der_R(A, A)` of derivations preserving `I : Ideal A`. -/
def logarithmicSubmodule : Submodule A (Derivation R A A) where
  carrier := {δ : Derivation R A A | ∀ a ∈ I, δ a ∈ I}
  zero_mem' _ _ := I.zero_mem; add_mem' h₁ h₂ a ha := I.add_mem (h₁ a ha) (h₂ a ha)
  smul_mem' c _ hδ a ha := I.mul_mem_left c (hδ a ha)
/-- Definitional expansion of `Derivation.logarithmicSubmodule`. -/
theorem logarithmicSubmodule_def : (logarithmicSubmodule R I : Set (Derivation R A A)) =
    {δ : Derivation R A A | ∀ a ∈ I, δ a ∈ I} := rfl
@[simp, grind =] theorem mem_logarithmicSubmodule_iff {δ : Derivation R A A} :
    δ ∈ logarithmicSubmodule R I ↔ ∀ a ∈ I, δ a ∈ I := Iff.rfl
/-- Closure of `logarithmicSubmodule R I` under the commutator Lie bracket of derivations. -/
theorem lie_mem_logarithmicSubmodule {δ₁ δ₂ : Derivation R A A}
    (h₁ : δ₁ ∈ logarithmicSubmodule R I) (h₂ : δ₂ ∈ logarithmicSubmodule R I) :
    ⁅δ₁, δ₂⁆ ∈ logarithmicSubmodule R I :=
  fun a ha ↦ I.sub_mem (h₁ (δ₂ a) (h₂ a ha)) (h₂ (δ₁ a) (h₁ a ha))
/-- For `I = Ideal.span {f}`, `δ` is logarithmic along `I` iff `δ f ∈ Ideal.span {f}`. -/
theorem mem_logarithmicSubmodule_span_singleton_iff (f : A) {δ : Derivation R A A} :
    δ ∈ logarithmicSubmodule R (Ideal.span {f}) ↔ δ f ∈ Ideal.span {f} := by
  refine ⟨fun h ↦ h f (Ideal.mem_span_singleton_self f), fun hf a ha ↦ ?_⟩
  rcases Ideal.mem_span_singleton.mp ha with ⟨g, rfl⟩; rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right (δ g) _ (Ideal.mem_span_singleton_self f))
    (Ideal.mul_mem_left _ g hf)
/-- The Lie--Rinehart algebra `Der_R(log I)` of logarithmic `R`-derivations along `I : Ideal A`. -/
@[ext] structure Logarithmic where
  /-- Underlying `R`-derivation of `A`. -/
  val : Derivation R A A
  /-- Invariance of the ideal `I` under `val`. -/
  map_mem' : ∀ a ∈ I, val a ∈ I
namespace Logarithmic
variable {R I}
theorem map_mem (δ : Logarithmic R I) {a : A} (ha : a ∈ I) : δ.val a ∈ I := δ.map_mem' a ha
instance instAddCommGroup : AddCommGroup (Logarithmic R I) where
  zero := ⟨0, fun _ _ ↦ I.zero_mem⟩
  add δ₁ δ₂ := ⟨δ₁.val + δ₂.val, fun a ha ↦ I.add_mem (δ₁.2 a ha) (δ₂.2 a ha)⟩
  neg δ := ⟨-δ.val, fun a ha ↦ I.neg_mem (δ.2 a ha)⟩
  sub δ₁ δ₂ := ⟨δ₁.val - δ₂.val, fun a ha ↦ I.sub_mem (δ₁.2 a ha) (δ₂.2 a ha)⟩
  nsmul n δ := ⟨n • δ.val, fun a ha ↦ by
    rw [_root_.smul_apply, nsmul_eq_mul]; exact I.mul_mem_left (n : A) (δ.2 a ha)⟩
  zsmul z δ := ⟨z • δ.val, fun a ha ↦ by
    rw [_root_.smul_apply, zsmul_eq_mul]; exact I.mul_mem_left (z : A) (δ.2 a ha)⟩
  add_assoc _ _ _ := Logarithmic.ext (add_assoc _ _ _)
  zero_add _ := Logarithmic.ext (zero_add _); add_zero _ := Logarithmic.ext (add_zero _)
  nsmul_zero _ := Logarithmic.ext (zero_smul _ _)
  nsmul_succ _ _ := Logarithmic.ext (succ_nsmul _ _)
  zsmul_zero' _ := Logarithmic.ext (zero_smul _ _)
  zsmul_succ' _ _ := Logarithmic.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Logarithmic.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Logarithmic.ext (neg_add_cancel _)
  add_comm _ _ := Logarithmic.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Logarithmic.ext (sub_eq_add_neg _ _)
@[simp, grind =] theorem val_zero : (0 : Logarithmic R I).val = 0 := rfl
@[simp, grind =] theorem val_add (δ₁ δ₂ : Logarithmic R I) : (δ₁ + δ₂).val = δ₁.val + δ₂.val := rfl
@[simp, grind =] theorem val_neg (δ : Logarithmic R I) : (-δ).val = -δ.val := rfl
@[simp, grind =] theorem val_sub (δ₁ δ₂ : Logarithmic R I) : (δ₁ - δ₂).val = δ₁.val - δ₂.val := rfl
instance instModuleA : Module A (Logarithmic R I) where
  smul c δ := ⟨c • δ.val, fun a ha ↦ by
    rw [_root_.smul_apply, smul_eq_mul]; exact I.mul_mem_left c (δ.2 a ha)⟩
  one_smul _ := Logarithmic.ext (one_smul _ _); mul_smul _ _ _ := Logarithmic.ext (mul_smul _ _ _)
  smul_zero _ := Logarithmic.ext (smul_zero _); smul_add _ _ _ := Logarithmic.ext (smul_add _ _ _)
  add_smul _ _ _ := Logarithmic.ext (add_smul _ _ _)
  zero_smul _ := Logarithmic.ext (zero_smul _ _)
instance instModuleR : Module R (Logarithmic R I) where
  smul r δ := ⟨r • δ.val, fun a ha ↦ by
    rw [_root_.smul_apply, ← algebraMap_smul A r (δ.val a), smul_eq_mul]
    exact I.mul_mem_left (algebraMap R A r) (δ.2 a ha)⟩
  one_smul _ := Logarithmic.ext (one_smul _ _); mul_smul _ _ _ := Logarithmic.ext (mul_smul _ _ _)
  smul_zero _ := Logarithmic.ext (smul_zero _); smul_add _ _ _ := Logarithmic.ext (smul_add _ _ _)
  add_smul _ _ _ := Logarithmic.ext (add_smul _ _ _)
  zero_smul _ := Logarithmic.ext (zero_smul _ _)
instance instIsScalarTower : IsScalarTower R A (Logarithmic R I) where
  smul_assoc r a δ := Logarithmic.ext (smul_assoc r a δ.val)
instance instLieRing : LieRing (Logarithmic R I) where
  bracket δ₁ δ₂ := ⟨⁅δ₁.val, δ₂.val⁆, lie_mem_logarithmicSubmodule R I δ₁.2 δ₂.2⟩
  add_lie _ _ _ := Logarithmic.ext (add_lie _ _ _); lie_add _ _ _ := Logarithmic.ext (lie_add _ _ _)
  lie_self _ := Logarithmic.ext (lie_self _)
  leibniz_lie _ _ _ := Logarithmic.ext (leibniz_lie _ _ _)
instance instLieAlgebra : LieAlgebra R (Logarithmic R I) where
  lie_smul r δ₁ δ₂ := Logarithmic.ext (lie_smul r δ₁.val δ₂.val)
instance instLieRingModule : LieRingModule (Logarithmic R I) A where
  bracket δ a := δ.val a; add_lie _ _ _ := rfl; lie_add δ a b := map_add δ.val a b
  leibniz_lie δ₁ δ₂ a := (sub_add_cancel (δ₁.val (δ₂.val a)) (δ₂.val (δ₁.val a))).symm
instance instLieModule : LieModule R (Logarithmic R I) A where
  smul_lie r δ a := _root_.smul_apply δ.val r a; lie_smul r δ a := δ.val.map_smul r a
instance instLieRinehartRing : LieRinehartRing A (Logarithmic R I) where
  lie_smul_eq_mul' a b δ := by change (a • δ.val) b = a * δ.val b; simp [smul_eq_mul]
  leibniz_mul_right' δ a b := by
    change δ.val (a * b) = a • δ.val b + δ.val a * b; simp [smul_eq_mul, mul_comm b (δ.val a)]
  leibniz_smul_right' δ₁ δ₂ a := Logarithmic.ext <| by
    ext b; change δ₁.val (a • δ₂.val b) - (a • δ₂.val) (δ₁.val b) =
      a • (δ₁.val (δ₂.val b) - δ₂.val (δ₁.val b)) + δ₁.val a • δ₂.val b
    rw [_root_.smul_apply, smul_eq_mul, δ₁.val.leibniz]; simp only [smul_eq_mul]; ring
instance instLieRinehartAlgebra : LieRinehartAlgebra R A (Logarithmic R I) where
end Logarithmic
/-- The universal enveloping algebra `𝒟_{A/R}(log I) = U(A, Der_R(log I))`. -/
abbrev LogDiffOpAlgebra : Type _ := LieRinehartAlgebra.EnvelopingAlgebra R A (Logarithmic R I)
/-- Canonical `R`-algebra representation of `LogDiffOpAlgebra R I` in Grothendieck's operators. -/
noncomputable def logToDiffOpAlgHom :
    LogDiffOpAlgebra R I →ₐ[R] DifferentialOperator.endSubalgebra R A :=
  (LieRinehartAlgebra.EnvelopingAlgebra.toEndAlgHom R A (Logarithmic R I)).codRestrict
    (DifferentialOperator.endSubalgebra R A) fun u ↦ by
      obtain ⟨m, hm⟩ := Algebra.Filtration.IsExhaustive.exists_mem_of_monotone
        (F := LieRinehartAlgebra.EnvelopingAlgebra.orderFiltration R A (Logarithmic R I))
        (Algebra.Filtration.mono _) u
      exact (DifferentialOperator.mem_endSubalgebra_iff R A).mpr
        ⟨m, LieRinehartAlgebra.EnvelopingAlgebra.toEndAlgHom_mem_differentialOperators hm⟩
/-- `logToDiffOpAlgHom R I` preserves Grothendieck's order filtration. -/
theorem isFilteredAlgHom_logToDiffOpAlgHom :
    Algebra.Filtration.IsFilteredAlgHom (A := LogDiffOpAlgebra R I)
      (B := DifferentialOperator.endSubalgebra R A)
      (LieRinehartAlgebra.EnvelopingAlgebra.orderFiltration R A (Logarithmic R I))
      (DifferentialOperator.endFiltration R A) (logToDiffOpAlgHom R I) :=
  (Algebra.Filtration.isFilteredAlgHom_iff _ _ _).mpr fun _ _ hu ↦
    (DifferentialOperator.mem_endFiltration_iff R A).mpr
      (LieRinehartAlgebra.EnvelopingAlgebra.toEndAlgHom_mem_differentialOperators hu)
/-- Coordinate witness: `X i • pderiv i` is logarithmic along `span {X i}`, `pderiv i` is not. -/
theorem euler_mem_and_pderiv_notMem_logarithmicSubmodule_span_X {σ : Type*}
    [Nontrivial R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) • MvPolynomial.pderiv (R := R) i ∈
      logarithmicSubmodule R (Ideal.span ({MvPolynomial.X i} : Set (MvPolynomial σ R))) ∧
    MvPolynomial.pderiv (R := R) i ∉
      logarithmicSubmodule R (Ideal.span ({MvPolynomial.X i} : Set (MvPolynomial σ R))) := by
  classical
  rw [mem_logarithmicSubmodule_span_singleton_iff R (MvPolynomial.X i : MvPolynomial σ R),
    mem_logarithmicSubmodule_span_singleton_iff R (MvPolynomial.X i : MvPolynomial σ R)]
  refine ⟨by simp, fun h ↦ ?_⟩
  rw [MvPolynomial.pderiv_X_self (R := R), Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  have hdeg := congrArg (MvPolynomial.constantCoeff (R := R) (σ := σ)) hq; simp at hdeg
end Logarithmic
end Derivation
/-! ### 3. Closed Lie--Rinehart `2`-Forms, Picard Algebroids, and Twisted Differential Operators -/
namespace LieRinehartAlgebra
section ClosedTwoForms
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
/-- An `A`-bilinear `2`-form `ω : L →ₗ[A] L →ₗ[A] A` is alternating and closed (`dω = 0`). -/
def IsClosedTwoForm (ω : L →ₗ[A] L →ₗ[A] A) : Prop :=
  (∀ x : L, ω x x = 0) ∧ (∀ x y : L, ω y x = -ω x y) ∧
    ∀ x y z : L, ⁅x, ω y z⁆ - ⁅y, ω x z⁆ + ⁅z, ω x y⁆ - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x = 0
/-- Definitional expansion of `LieRinehartAlgebra.IsClosedTwoForm`. -/
theorem isClosedTwoForm_def (ω : L →ₗ[A] L →ₗ[A] A) :
    IsClosedTwoForm ω = ((∀ x : L, ω x x = 0) ∧ (∀ x y : L, ω y x = -ω x y) ∧
      ∀ x y z : L,
        ⁅x, ω y z⁆ - ⁅y, ω x z⁆ + ⁅z, ω x y⁆ - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x = 0) := rfl
@[simp, grind =] theorem isClosedTwoForm_iff {ω : L →ₗ[A] L →ₗ[A] A} :
    IsClosedTwoForm ω ↔ (∀ x : L, ω x x = 0) ∧ (∀ x y : L, ω y x = -ω x y) ∧
      ∀ x y z : L,
        ⁅x, ω y z⁆ - ⁅y, ω x z⁆ + ⁅z, ω x y⁆ - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x = 0 := Iff.rfl
/-- The zero `2`-form is closed. -/
theorem isClosedTwoForm_zero : IsClosedTwoForm (0 : L →ₗ[A] L →ₗ[A] A) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
/-- Closure of `IsClosedTwoForm` under addition. -/
theorem IsClosedTwoForm.add {ω₁ ω₂ : L →ₗ[A] L →ₗ[A] A}
    (h₁ : IsClosedTwoForm ω₁) (h₂ : IsClosedTwoForm ω₂) : IsClosedTwoForm (ω₁ + ω₂) := by
  refine ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x], fun x y ↦ by simp [h₁.2.1 x y, h₂.2.1 x y]; abel,
    fun x y z ↦ ?_⟩
  simp only [LinearMap.add_apply, lie_add]; linear_combination h₁.2.2 x y z + h₂.2.2 x y z
variable [LieRinehartRing A L]
/-- The Chevalley--Eilenberg coboundary `dα` of an `A`-linear `1`-form `α : L →ₗ[A] A`. -/
def coboundaryTwoForm (α : L →ₗ[A] A) : L →ₗ[A] L →ₗ[A] A where
  toFun x :=
    { toFun y := ⁅x, α y⁆ - ⁅y, α x⁆ - α ⁅x, y⁆
      map_add' _ _ := by simp [lie_add, map_add]; abel
      map_smul' _ _ := by
        simp only [RingHom.id_apply, map_smul, LieRinehartRing.leibniz_mul_right',
          LieRinehartRing.lie_smul_eq_mul', LieRinehartRing.leibniz_smul_right',
          smul_eq_mul, map_add]; ring }
  map_add' _ _ := by ext; simp [add_lie, map_add]; abel
  map_smul' _ _ := by
    ext; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      LieRinehartRing.lie_smul_eq_mul', LieRinehartRing.leibniz_mul_right',
      LieRinehartRing.smul_lie_left, map_sub, map_smul, smul_eq_mul]; ring
@[simp, grind =] theorem coboundaryTwoForm_apply (α : L →ₗ[A] A) (x y : L) :
    coboundaryTwoForm α x y = ⁅x, α y⁆ - ⁅y, α x⁆ - α ⁅x, y⁆ := rfl
/-- Every exact Lie--Rinehart `2`-form `coboundaryTwoForm α` is closed (`d²α = 0`). -/
theorem isClosedTwoForm_coboundaryTwoForm (α : L →ₗ[A] A) :
    IsClosedTwoForm (coboundaryTwoForm α) := by
  refine ⟨fun _ ↦ by simp, fun x y ↦ by
    rw [coboundaryTwoForm_apply, coboundaryTwoForm_apply, ← lie_skew y x, map_neg]; abel,
    fun x y z ↦ ?_⟩
  have hjac : ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆ = 0 := by
    rw [sub_eq_add_neg, lie_skew y ⁅x, z⁆, ← leibniz_lie x y z, ← lie_skew x ⁅y, z⁆, neg_add_cancel]
  have hα := congrArg α hjac; simp only [map_add, map_sub, map_zero] at hα
  simp only [coboundaryTwoForm_apply, lie_sub]
  linear_combination leibniz_lie x y (α z) - leibniz_lie x z (α y) + leibniz_lie y z (α x) + hα
end ClosedTwoForms

section TwistedDiffOp
/-- The Picard algebroid extension `L ⊕_ω A` of `L` by `A` twisted by a closed `2`-form `ω`. -/
structure PicardExtension {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
    {ω : L →ₗ[A] L →ₗ[A] A} (_hω : IsClosedTwoForm ω) where
  /-- Tangent component in `L`. -/
  deriv : L
  /-- Central scalar component in `A`. -/
  central : A
namespace PicardExtension
section Instances
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  {ω : L →ₗ[A] L →ₗ[A] A} {hω : IsClosedTwoForm ω}
@[ext] theorem ext {p q : PicardExtension hω} (hd : p.deriv = q.deriv)
    (hc : p.central = q.central) : p = q := by cases p; cases q; cases hd; cases hc; rfl
instance instAddCommGroup : AddCommGroup (PicardExtension hω) where
  zero := ⟨0, 0⟩; add p q := ⟨p.deriv + q.deriv, p.central + q.central⟩
  neg p := ⟨-p.deriv, -p.central⟩; sub p q := ⟨p.deriv - q.deriv, p.central - q.central⟩
  nsmul n p := ⟨n • p.deriv, n • p.central⟩; zsmul z p := ⟨z • p.deriv, z • p.central⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _); add_zero _ := ext (add_zero _) (add_zero _)
  nsmul_zero _ := ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
instance instModule {S : Type*} [CommRing S] [Module S L] [Module S A] :
    Module S (PicardExtension hω) where
  smul s p := ⟨s • p.deriv, s • p.central⟩
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)
instance instIsScalarTower {R : Type*} [CommRing R] [Algebra R A] [Module R L]
    [IsScalarTower R A L] : IsScalarTower R A (PicardExtension hω) where
  smul_assoc r a p := ext (smul_assoc r a p.deriv) (smul_assoc r a p.central)
instance instLieRing : LieRing (PicardExtension hω) where
  bracket p q :=
    ⟨⁅p.deriv, q.deriv⁆, ⁅p.deriv, q.central⁆ - ⁅q.deriv, p.central⁆ + ω p.deriv q.deriv⟩
  add_lie p q r := ext (add_lie _ _ _) <| by
    change ⁅p.deriv + q.deriv, r.central⁆ - ⁅r.deriv, p.central + q.central⁆ +
      ω (p.deriv + q.deriv) r.deriv = (⁅p.deriv, r.central⁆ - ⁅r.deriv, p.central⁆ +
      ω p.deriv r.deriv) + (⁅q.deriv, r.central⁆ - ⁅r.deriv, q.central⁆ + ω q.deriv r.deriv)
    simp only [add_lie, lie_add, map_add, LinearMap.add_apply]; abel
  lie_add p q r := ext (lie_add _ _ _) <| by
    change ⁅p.deriv, q.central + r.central⁆ - ⁅q.deriv + r.deriv, p.central⁆ +
      ω p.deriv (q.deriv + r.deriv) = (⁅p.deriv, q.central⁆ - ⁅q.deriv, p.central⁆ +
      ω p.deriv q.deriv) + (⁅p.deriv, r.central⁆ - ⁅r.deriv, p.central⁆ + ω p.deriv r.deriv)
    simp only [add_lie, lie_add, map_add]; abel
  lie_self p := ext (lie_self _) <| by
    change ⁅p.deriv, p.central⁆ - ⁅p.deriv, p.central⁆ + ω p.deriv p.deriv = 0; simp [hω.1]
  leibniz_lie p q r := ext (leibniz_lie _ _ _) <| by
    change ⁅p.deriv, ⁅q.deriv, r.central⁆ - ⁅r.deriv, q.central⁆ + ω q.deriv r.deriv⁆ -
      ⁅⁅q.deriv, r.deriv⁆, p.central⁆ + ω p.deriv ⁅q.deriv, r.deriv⁆ =
      (⁅⁅p.deriv, q.deriv⁆, r.central⁆ - ⁅r.deriv, ⁅p.deriv, q.central⁆ - ⁅q.deriv, p.central⁆ +
        ω p.deriv q.deriv⁆ + ω ⁅p.deriv, q.deriv⁆ r.deriv) +
      (⁅q.deriv, ⁅p.deriv, r.central⁆ - ⁅r.deriv, p.central⁆ + ω p.deriv r.deriv⁆ -
        ⁅⁅p.deriv, r.deriv⁆, q.central⁆ + ω q.deriv ⁅p.deriv, r.deriv⁆)
    simp only [lie_add, lie_sub]
    linear_combination leibniz_lie p.deriv q.deriv r.central -
      leibniz_lie p.deriv r.deriv q.central + leibniz_lie q.deriv r.deriv p.central +
      hω.2.2 p.deriv q.deriv r.deriv + hω.2.1 ⁅q.deriv, r.deriv⁆ p.deriv -
      hω.2.1 ⁅p.deriv, r.deriv⁆ q.deriv
@[simp, grind =] theorem deriv_lie (p q : PicardExtension hω) :
    (⁅p, q⁆ : PicardExtension hω).deriv = ⁅p.deriv, q.deriv⁆ := rfl
@[simp, grind =] theorem central_lie (p q : PicardExtension hω) :
    (⁅p, q⁆ : PicardExtension hω).central =
      ⁅p.deriv, q.central⁆ - ⁅q.deriv, p.central⁆ + ω p.deriv q.deriv := rfl
instance instLieAlgebra {R : Type*} [CommRing R] [Algebra R A] [LieAlgebra R L]
    [LieModule R L A] [IsScalarTower R A L] : LieAlgebra R (PicardExtension hω) where
  lie_smul r p q := ext (lie_smul r p.deriv q.deriv) <| by
    change ⁅p.deriv, r • q.central⁆ - ⁅r • q.deriv, p.central⁆ + ω p.deriv (r • q.deriv) =
      r • (⁅p.deriv, q.central⁆ - ⁅q.deriv, p.central⁆ + ω p.deriv q.deriv)
    have hsmul : ω p.deriv (r • q.deriv) = r • ω p.deriv q.deriv := by
      rw [← algebraMap_smul A r q.deriv, map_smul, algebraMap_smul]
    rw [lie_smul, smul_lie, hsmul, smul_add, smul_sub]
instance instLieRingModule : LieRingModule (PicardExtension hω) A where
  bracket p a := ⁅p.deriv, a⁆; add_lie _ _ _ := add_lie _ _ _
  lie_add _ _ _ := lie_add _ _ _; leibniz_lie _ _ _ := leibniz_lie _ _ _
instance instLieModule {R : Type*} [CommRing R] [Algebra R A] [LieAlgebra R L]
    [LieModule R L A] [IsScalarTower R A L] : LieModule R (PicardExtension hω) A where
  smul_lie r p a := smul_lie r p.deriv a; lie_smul r p a := lie_smul r p.deriv a
instance instLieRinehartRing [LieRinehartRing A L] : LieRinehartRing A (PicardExtension hω) where
  lie_smul_eq_mul' a b p := LieRinehartRing.lie_smul_eq_mul' a b p.deriv
  leibniz_mul_right' p a b := LieRinehartRing.leibniz_mul_right' p.deriv a b
  leibniz_smul_right' p q a := ext (LieRinehartRing.leibniz_smul_right' p.deriv q.deriv a) <| by
    change ⁅p.deriv, a * q.central⁆ - ⁅a • q.deriv, p.central⁆ + ω p.deriv (a • q.deriv) =
      a * (⁅p.deriv, q.central⁆ - ⁅q.deriv, p.central⁆ + ω p.deriv q.deriv) +
        ⁅p.deriv, a⁆ * q.central
    rw [LieRinehartRing.leibniz_mul_right', LieRinehartRing.lie_smul_eq_mul', map_smul,
      smul_eq_mul, smul_eq_mul]; ring
instance instLieRinehartAlgebra {R : Type*} [CommRing R] [Algebra R A] [LieAlgebra R L]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] :
    LieRinehartAlgebra R A (PicardExtension hω) where
end Instances
end PicardExtension

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
/-- Defining congruence for `𝒟^{λ, ω}_{A/R}`, identifying `(0, 1)` with `lam`. -/
inductive TwistedDiffOpRel {ω : L →ₗ[A] L →ₗ[A] A} (hω : IsClosedTwoForm ω) (lam : R) :
    EnvelopingAlgebra R A (PicardExtension hω) →
      EnvelopingAlgebra R A (PicardExtension hω) → Prop
  | central_eq : TwistedDiffOpRel hω lam (EnvelopingAlgebra.ιL R A (PicardExtension hω) ⟨0, 1⟩)
      (algebraMap R (EnvelopingAlgebra R A (PicardExtension hω)) lam)
/-- The ring of `(λ, ω)`-twisted differential operators `𝒟^{λ, ω}_{A/R}`. -/
abbrev TwistedDiffOp {ω : L →ₗ[A] L →ₗ[A] A} (hω : IsClosedTwoForm ω) (lam : R) : Type _ :=
  RingQuot (TwistedDiffOpRel hω lam)

namespace TwistedDiffOp
variable {ω : L →ₗ[A] L →ₗ[A] A} (hω : IsClosedTwoForm ω) (lam : R)
/-- Quotient projection `EnvelopingAlgebra R A (PicardExtension hω) →ₐ[R] TwistedDiffOp hω lam`. -/
def mkAlgHom : EnvelopingAlgebra R A (PicardExtension hω) →ₐ[R] TwistedDiffOp hω lam :=
  RingQuot.mkAlgHom R (TwistedDiffOpRel hω lam)
theorem mkAlgHom_def : mkAlgHom hω lam = RingQuot.mkAlgHom R (TwistedDiffOpRel hω lam) := rfl
/-- Structure ring map `A →ₐ[R] TwistedDiffOp hω lam`. -/
def ιA : A →ₐ[R] TwistedDiffOp hω lam :=
  (mkAlgHom hω lam).comp (EnvelopingAlgebra.ιA R A (PicardExtension hω))
theorem ιA_apply (a : A) :
    ιA hω lam a = mkAlgHom hω lam (EnvelopingAlgebra.ιA R A (PicardExtension hω) a) := rfl
/-- Twisted tangent inclusion `L →ₗ[R] TwistedDiffOp hω lam`. -/
def ιL : L →ₗ[R] TwistedDiffOp hω lam where
  toFun x := mkAlgHom hω lam (EnvelopingAlgebra.ιL R A (PicardExtension hω) ⟨x, 0⟩)
  map_add' x y := by
    rw [show (⟨x + y, 0⟩ : PicardExtension hω) = ⟨x, 0⟩ + ⟨y, 0⟩ from
      PicardExtension.ext rfl (zero_add 0).symm, map_add, map_add]
  map_smul' r x := by
    have hx : (⟨r • x, 0⟩ : PicardExtension hω) = r • ⟨x, 0⟩ :=
      PicardExtension.ext rfl (smul_zero r).symm
    rw [hx, (EnvelopingAlgebra.ιL R A (PicardExtension hω)).map_smul]
    exact (mkAlgHom hω lam).toLinearMap.map_smul r _
theorem ιL_apply (x : L) :
    ιL hω lam x = mkAlgHom hω lam (EnvelopingAlgebra.ιL R A (PicardExtension hω) ⟨x, 0⟩) := rfl
/-- The central generator `(0, 1)` maps to `algebraMap R _ lam` in `TwistedDiffOp hω lam`. -/
theorem mkAlgHom_central_eq :
    mkAlgHom hω lam (EnvelopingAlgebra.ιL R A (PicardExtension hω) ⟨0, 1⟩) =
      algebraMap R (TwistedDiffOp hω lam) lam :=
  (RingQuot.mkAlgHom_rel R (TwistedDiffOpRel.central_eq (hω := hω) (lam := lam))).trans
    ((RingQuot.mkAlgHom R (TwistedDiffOpRel hω lam)).commutes lam)
/-- Curvature commutation relation `[ιL x, ιL y] - ιL ⁅x, y⁆ = lam • ιA (ω x y)`. -/
theorem comm_ιL (x y : L) :
    ιL hω lam x * ιL hω lam y - ιL hω lam y * ιL hω lam x - ιL hω lam ⁅x, y⁆ =
      lam • ιA hω lam (ω x y) := by
  have hlie : (⁅(⟨x, 0⟩ : PicardExtension hω), ⟨y, 0⟩⁆ : PicardExtension hω) =
      ⟨⁅x, y⁆, 0⟩ + ω x y • ⟨0, 1⟩ :=
    PicardExtension.ext (by change ⁅x, y⁆ = ⁅x, y⁆ + ω x y • (0 : L); simp)
      (by change ⁅x, (0 : A)⁆ - ⁅y, (0 : A)⁆ + ω x y = 0 + ω x y * 1; simp)
  have happ := congrArg (mkAlgHom hω lam)
    (EnvelopingAlgebra.ιL_lie (R := R) (A := A) (L := PicardExtension hω) ⟨x, 0⟩ ⟨y, 0⟩)
  rw [hlie, map_add, EnvelopingAlgebra.ιL_smul, map_add, map_sub, map_mul, map_mul, map_mul,
    mkAlgHom_central_eq, ← ιL_apply, ← ιL_apply, ← ιL_apply, ← ιA_apply, ← Algebra.commutes,
    ← Algebra.smul_def] at happ
  rw [← happ]; abel
/-- Canonical `R`-algebra lift from `EnvelopingAlgebra R A L` to `TwistedDiffOp` at `ω = 0`. -/
noncomputable def untwistedAlgHom :
    EnvelopingAlgebra R A L →ₐ[R] TwistedDiffOp (isClosedTwoForm_zero (A := A) (L := L)) lam :=
  let h0 : IsClosedTwoForm (0 : L →ₗ[A] L →ₗ[A] A) := isClosedTwoForm_zero
  EnvelopingAlgebra.liftEquiv
    { algHom := ιA h0 lam, lieHom := ιL h0 lam
      map_lie' := fun x y ↦ by
        have hc := comm_ιL h0 lam x y
        simp only [LinearMap.zero_apply, map_zero, smul_zero] at hc; exact (sub_eq_zero.mp hc).symm
      map_smul_left' := fun a x ↦ by
        have ha : (⟨a • x, 0⟩ : PicardExtension h0) = a • ⟨x, 0⟩ :=
          PicardExtension.ext rfl (mul_zero a).symm
        rw [ιL_apply, ha, EnvelopingAlgebra.ιL_smul, map_mul, ← ιA_apply, ← ιL_apply]
      comm_apply' := fun x a ↦ by
        rw [ιL_apply, ιA_apply, ← map_mul, ← map_mul, ← map_sub,
          EnvelopingAlgebra.ιL_mul_ιA_sub]; rfl }
/-- Gauge equivalence of Picard extensions for cohomologous `2`-forms `ω + dα` and `ω`. -/
def picardGaugeEquiv (α : L →ₗ[A] A) :
    LieRinehartAlgebra.Equiv (AlgEquiv.refl (A₁ := A) (R := R))
      (PicardExtension (hω.add (isClosedTwoForm_coboundaryTwoForm α)))
      (PicardExtension hω) where
  toFun p := ⟨p.deriv, p.central + α p.deriv⟩; invFun q := ⟨q.deriv, q.central - α q.deriv⟩
  left_inv p := PicardExtension.ext rfl (add_sub_cancel_right p.central (α p.deriv))
  right_inv q := PicardExtension.ext rfl (sub_add_cancel q.central (α q.deriv))
  map_add' {p q} := PicardExtension.ext rfl <| by
    change p.central + q.central + α (p.deriv + q.deriv) =
      (p.central + α p.deriv) + (q.central + α q.deriv); rw [map_add]; abel
  map_smul' r p := PicardExtension.ext rfl <| by
    change r • p.central + α (r • p.deriv) = r • (p.central + α p.deriv)
    rw [← algebraMap_smul A r p.deriv, map_smul, algebraMap_smul, smul_add]
  map_lie' {p q} := PicardExtension.ext rfl <| by
    change (⁅p, q⁆).central + α ⁅p.deriv, q.deriv⁆ =
      (⁅(⟨p.deriv, p.central + α p.deriv⟩ : PicardExtension hω),
        (⟨q.deriv, q.central + α q.deriv⟩ : PicardExtension hω)⁆).central
    simp [PicardExtension.central_lie, coboundaryTwoForm_apply]; abel
  map_smul_apply' a p := PicardExtension.ext rfl <| by
    change a * p.central + α (a • p.deriv) = a * (p.central + α p.deriv)
    rw [map_smul, smul_eq_mul, mul_add]
  apply_lie' _ _ := rfl
/-- Cohomologous closed `2`-forms `ω + dα` and `ω` produce isomorphic rings `𝒟^{λ, ω}`. -/
noncomputable def gaugeAlgEquiv (α : L →ₗ[A] A) :
    TwistedDiffOp (hω.add (isClosedTwoForm_coboundaryTwoForm α)) lam ≃ₐ[R]
      TwistedDiffOp hω lam := by
  let hω' := hω.add (isClosedTwoForm_coboundaryTwoForm α)
  let eG := picardGaugeEquiv (R := R) hω α
  let eEnv := EnvelopingAlgebra.mapEquiv (AlgEquiv.refl (R := R) (A₁ := A)) eG
  have h01 : eG ⟨0, 1⟩ = (⟨0, 1⟩ : PicardExtension hω) :=
    PicardExtension.ext rfl (by change (1 : A) + α 0 = 1; simp)
  have h01' : eG.symm ⟨0, 1⟩ = (⟨0, 1⟩ : PicardExtension hω') :=
    PicardExtension.ext rfl (by change (1 : A) - α 0 = 1; simp)
  let fwd : TwistedDiffOp hω' lam →ₐ[R] TwistedDiffOp hω lam :=
    RingQuot.liftAlgHom R ⟨(mkAlgHom hω lam).comp eEnv.toAlgHom, fun _ _ hrel ↦ by
      cases hrel; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eEnv,
        EnvelopingAlgebra.mapEquiv_apply, EnvelopingAlgebra.map_ιL, Equiv.toHom_apply, h01,
        AlgHom.commutes]; exact mkAlgHom_central_eq hω lam⟩
  let bwd : TwistedDiffOp hω lam →ₐ[R] TwistedDiffOp hω' lam :=
    RingQuot.liftAlgHom R ⟨(mkAlgHom hω' lam).comp eEnv.symm.toAlgHom, fun _ _ hrel ↦ by
      cases hrel; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eEnv,
        EnvelopingAlgebra.mapEquiv_symm, EnvelopingAlgebra.mapEquiv_apply, EnvelopingAlgebra.map_ιL,
        Equiv.toHom_apply, h01', AlgHom.commutes]; exact mkAlgHom_central_eq hω' lam⟩
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_ <;>
    (apply RingQuot.ringQuot_ext'; refine AlgHom.ext fun u ↦ ?_; simp [fwd, bwd, mkAlgHom_def])
end TwistedDiffOp
end TwistedDiffOp
end LieRinehartAlgebra

/-! ### 4. Geometric Order Filtration on `WeylAlgebra` and Principal Symbol to `𝒪_{T^*X}` -/

namespace WeylAlgebra
section OrderFiltration
variable (k σ : Type*) [CommRing k]
/-- The geometric order filtration `F^{\mathrm{ord}}_m W_σ(k)` (`deg X_i = 0`, `deg D_i = 1`). -/
def orderFiltration (m : ℕ) : Submodule k (WeylAlgebra k σ) :=
  Submodule.span k {w : WeylAlgebra k σ | ∃ α β : σ →₀ ℕ, (β.sum fun _ d ↦ d) ≤ m ∧
    w = XMonomial k α * DMonomial k β}
/-- Definitional expansion of `WeylAlgebra.orderFiltration`. -/
theorem orderFiltration_def (m : ℕ) : orderFiltration k σ m = Submodule.span k
    {w : WeylAlgebra k σ | ∃ α β : σ →₀ ℕ, (β.sum fun _ d ↦ d) ≤ m ∧
      w = XMonomial k α * DMonomial k β} := rfl
variable {k σ}
private lemma eq_zero_of_sum_le_zero {β : σ →₀ ℕ} (h : (β.sum fun _ d ↦ d) ≤ 0) : β = 0 :=
  Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun j hj ↦
    Finsupp.mem_support_iff.mp hj (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h) j hj))
private lemma one_le_sum_of_ne_zero {β : σ →₀ ℕ} (h : β ≠ 0) : 1 ≤ (β.sum fun _ d ↦ d) :=
  Nat.pos_of_ne_zero fun h0 ↦ h (eq_zero_of_sum_le_zero h0.le)
private lemma mul_left_mem_orderFiltration_of_span {S : Set (WeylAlgebra k σ)} {n : ℕ}
    {u w : WeylAlgebra k σ} (hw : w ∈ Submodule.span k S)
    (hS : ∀ z ∈ S, u * z ∈ orderFiltration k σ n) : u * w ∈ orderFiltration k σ n :=
  Submodule.span_induction (hx := hw) (p := fun z _ ↦ u * z ∈ orderFiltration k σ n) hS (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
    (fun r _ _ h1 ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1)
/-- PBW monomial membership in `orderFiltration k σ m`. -/
theorem XMonomial_mul_DMonomial_mem_orderFiltration {α β : σ →₀ ℕ} {m : ℕ}
    (h : (β.sum fun _ d ↦ d) ≤ m) : XMonomial k α * DMonomial k β ∈ orderFiltration k σ m :=
  Submodule.subset_span ⟨α, β, h, rfl⟩
/-- Every coordinate generator `X k i` has geometric order `0`. -/
theorem X_mem_orderFiltration_zero (i : σ) : X k i ∈ orderFiltration k σ 0 := by
  simpa [XMonomial_single_one, DMonomial_zero] using
    XMonomial_mul_DMonomial_mem_orderFiltration (k := k) (α := Finsupp.single i 1) (β := 0)
      (by simp)
/-- Every polynomial `ofMvPolynomialX k σ p` has geometric order `0`. -/
theorem ofMvPolynomialX_mem_orderFiltration_zero (p : MvPolynomial σ k) :
    ofMvPolynomialX k σ p ∈ orderFiltration k σ 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [ofMvPolynomialX_monomial]; simpa [DMonomial_zero] using Submodule.smul_mem _ c
      (XMonomial_mul_DMonomial_mem_orderFiltration (α := α) (β := 0) (by simp))
  | add _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
/-- Every derivation generator `D k i` has geometric order at most `1`. -/
theorem D_mem_orderFiltration_one (i : σ) : D k i ∈ orderFiltration k σ 1 := by
  simpa [XMonomial_zero, DMonomial_single_one] using
    XMonomial_mul_DMonomial_mem_orderFiltration (k := k) (α := 0) (β := Finsupp.single i 1)
      (by simp)
/-- Monotonicity of `orderFiltration k σ`. -/
theorem orderFiltration_mono {m n : ℕ} (h : m ≤ n) :
    orderFiltration k σ m ≤ orderFiltration k σ n :=
  Submodule.span_mono fun _ hw ↦ by rcases hw with ⟨α, β, hβ, rfl⟩; exact ⟨α, β, hβ.trans h, rfl⟩
/-- `Bernstein` filtration piece `m` is contained in `orderFiltration` piece `m`. -/
theorem bernsteinFiltration_le_orderFiltration (m : ℕ) :
    bernsteinFiltration k σ m ≤ orderFiltration k σ m := by
  rw [bernsteinFiltration_def, orderFiltration_def]
  exact Submodule.span_mono fun _ hw ↦ by
    rcases hw with ⟨α, β, hαβ, rfl⟩; exact ⟨α, β, by omega, rfl⟩
private lemma XMonomial_eq_ofMvPolynomialX (α : σ →₀ ℕ) :
    XMonomial k α = ofMvPolynomialX k σ (MvPolynomial.monomial α 1) := by
  rw [ofMvPolynomialX_monomial, one_smul]
private lemma mul_X_right_order (i : σ) {m : ℕ} {u : WeylAlgebra k σ}
    (hu : u ∈ orderFiltration k σ m) : u * X k i ∈ orderFiltration k σ m ∧
      u * X k i - X k i * u ∈ Algebra.Filtration.prev (orderFiltration k σ) m := by
  refine Submodule.span_induction (hx := hu)
    (p := fun w _ ↦ w * X k i ∈ orderFiltration k σ m ∧
      w * X k i - X k i * w ∈ Algebra.Filtration.prev (orderFiltration k σ) m)
    (fun _ h ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ ⟨by rw [add_mul]; exact Submodule.add_mem _ hx.1 hy.1,
      (show (x + y) * X k i - X k i * (x + y) = (x * X k i - X k i * x) +
        (y * X k i - X k i * y) by noncomm_ring) ▸ Submodule.add_mem _ hx.2 hy.2⟩)
    (fun r x _ hx ↦ ⟨by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx.1,
      (show (r • x) * X k i - X k i * (r • x) = r • (x * X k i - X k i * x) by
        rw [smul_mul_assoc, mul_smul_comm, smul_sub]) ▸ Submodule.smul_mem _ r hx.2⟩)
  rcases h with ⟨α, β, hβ, rfl⟩
  have hcomm_eq : (XMonomial k α * DMonomial k β) * X k i - X k i * (XMonomial k α * DMonomial k β)
      = XMonomial k α * (DMonomial k β * X k i - X k i * DMonomial k β) := by
    have hXX : XMonomial k α * X k i = X k i * XMonomial k α := by
      rw [← XMonomial_single_one k i, ← XMonomial_add, ← XMonomial_add, add_comm]
    rw [mul_sub, mul_assoc, ← mul_assoc (X k i), ← hXX, mul_assoc]
  have hc_mem : (XMonomial k α * DMonomial k β) * X k i - X k i * (XMonomial k α * DMonomial k β) ∈
      Algebra.Filtration.prev (orderFiltration k σ) m := by
    rw [hcomm_eq]; cases m with
    | zero => have h0 := eq_zero_of_sum_le_zero hβ; subst h0; simp [DMonomial_zero]
    | succ m' =>
      by_cases hβ0 : β = 0
      · subst hβ0; simp [DMonomial_zero, Algebra.Filtration.prev_succ]
      · rw [Algebra.Filtration.prev_succ]; have hpos := one_le_sum_of_ne_zero hβ0
        have hD_mem : DMonomial k β ∈ bernsteinFiltration k σ (β.sum fun _ d ↦ d) := by
          simpa [XMonomial_zero] using XMonomial_mul_DMonomial_mem_bernsteinFiltration
            (k := k) (α := 0) (β := β) (m := β.sum fun _ d ↦ d) (by simp)
        have hB : DMonomial k β * X k i - X k i * DMonomial k β ∈ orderFiltration k σ m' := by
          rw [← Ring.lie_def]
          exact bernsteinFiltration_le_orderFiltration m' (bernsteinFiltration_mono (by omega)
            (lie_mem_bernsteinFiltration_sub_two hD_mem (X_mem_bernsteinFiltration_one i)))
        exact mul_left_mem_orderFiltration_of_span hB fun _ h ↦ by
          rcases h with ⟨α', β', hβ', hw⟩; rw [hw, ← mul_assoc, ← XMonomial_add]
          exact XMonomial_mul_DMonomial_mem_orderFiltration hβ'
  have hprev_le : Algebra.Filtration.prev (orderFiltration k σ) m ≤ orderFiltration k σ m := by
    cases m <;> simp [Algebra.Filtration.prev_zero, Algebra.Filtration.prev_succ,
      orderFiltration_mono (Nat.le_succ _)]
  refine ⟨?_, hc_mem⟩
  rw [show (XMonomial k α * DMonomial k β) * X k i =
    ((XMonomial k α * DMonomial k β) * X k i - X k i * (XMonomial k α * DMonomial k β)) +
      X k i * (XMonomial k α * DMonomial k β) by noncomm_ring]
  refine Submodule.add_mem _ (hprev_le hc_mem) ?_
  rw [← mul_assoc, ← XMonomial_single_one k i, ← XMonomial_add]
  exact XMonomial_mul_DMonomial_mem_orderFiltration hβ
private lemma mul_D_right_order (i : σ) {m : ℕ} {u : WeylAlgebra k σ}
    (hu : u ∈ orderFiltration k σ m) : u * D k i ∈ orderFiltration k σ (m + 1) ∧
      u * D k i - D k i * u ∈ orderFiltration k σ m := by
  refine Submodule.span_induction (hx := hu)
    (p := fun w _ ↦ w * D k i ∈ orderFiltration k σ (m + 1) ∧
      w * D k i - D k i * w ∈ orderFiltration k σ m)
    (fun _ h ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ ⟨by rw [add_mul]; exact Submodule.add_mem _ hx.1 hy.1,
      (show (x + y) * D k i - D k i * (x + y) = (x * D k i - D k i * x) +
        (y * D k i - D k i * y) by noncomm_ring) ▸ Submodule.add_mem _ hx.2 hy.2⟩)
    (fun r x _ hx ↦ ⟨by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx.1,
      (show (r • x) * D k i - D k i * (r • x) = r • (x * D k i - D k i * x) by
        rw [smul_mul_assoc, mul_smul_comm, smul_sub]) ▸ Submodule.smul_mem _ r hx.2⟩)
  rcases h with ⟨α, β, hβ, rfl⟩; refine ⟨?_, ?_⟩
  · rw [mul_assoc, ← DMonomial_single_one k i, ← DMonomial_add]
    refine XMonomial_mul_DMonomial_mem_orderFiltration ?_
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simpa using Nat.add_le_add_right hβ 1
  · have hDD : DMonomial k β * D k i = D k i * DMonomial k β := by
      rw [← DMonomial_single_one k i, ← DMonomial_add, ← DMonomial_add, add_comm]
    have hcomm : (XMonomial k α * DMonomial k β) * D k i - D k i * (XMonomial k α * DMonomial k β) =
        -ofMvPolynomialX k σ (MvPolynomial.pderiv i (MvPolynomial.monomial α 1)) *
          DMonomial k β := by
      rw [mul_assoc, hDD, ← mul_assoc, ← mul_assoc, ← sub_mul, XMonomial_eq_ofMvPolynomialX,
        D_mul_ofMvPolynomialX]; congr 1; abel
    rw [hcomm, neg_mul]; refine Submodule.neg_mem _ ?_
    exact Submodule.span_induction (hx := ofMvPolynomialX_mem_orderFiltration_zero _)
      (p := fun z _ ↦ z * DMonomial k β ∈ orderFiltration k σ m)
      (fun _ h ↦ by
        rcases h with ⟨α', β', hβ', hw⟩; have h0 := eq_zero_of_sum_le_zero hβ'; subst h0
        rw [hw, DMonomial_zero, mul_one]; exact XMonomial_mul_DMonomial_mem_orderFiltration hβ)
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      (fun r _ _ h1 ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h1)
/-- Recursive generation step for `orderFiltration k σ (m + 1)`. -/
theorem orderFiltration_succ (m : ℕ) : orderFiltration k σ (m + 1) = orderFiltration k σ m ⊔
    Submodule.span k {w | ∃ u ∈ orderFiltration k σ m, ∃ i : σ, u * D k i = w} := by
  apply le_antisymm
  · classical
    refine Submodule.span_le.mpr ?_; rintro _ ⟨α, β, hβ, rfl⟩
    by_cases hle : (β.sum fun _ d ↦ d) ≤ m
    · exact Submodule.mem_sup_left (XMonomial_mul_DMonomial_mem_orderFiltration hle)
    · have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hle
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβ0
      have hi1 : 1 ≤ β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      let β' := β - Finsupp.single i 1
      have hsplit : β = β' + Finsupp.single i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp [β']; omega
        · simp [β', hj]
      have hsum : (β'.sum fun _ d ↦ d) ≤ m := by
        have := congrArg (fun f : σ →₀ ℕ ↦ f.sum fun _ d ↦ d) hsplit
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl] at this; omega
      rw [hsplit, DMonomial_add, DMonomial_single_one, ← mul_assoc]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨_, XMonomial_mul_DMonomial_mem_orderFiltration hsum, i, rfl⟩)
  · refine sup_le (orderFiltration_mono (Nat.le_succ m)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨u, hu, i, rfl⟩; exact (mul_D_right_order i hu).1
/-- `orderFiltration k σ 0` is the range of `ofMvPolynomialX k σ`. -/
theorem orderFiltration_zero :
    orderFiltration k σ 0 = LinearMap.range (ofMvPolynomialX k σ).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (by
    rintro _ ⟨p, rfl⟩; exact ofMvPolynomialX_mem_orderFiltration_zero p)
  rintro _ ⟨α, β, hβ, rfl⟩; have h0 := eq_zero_of_sum_le_zero hβ; subst h0
  rw [DMonomial_zero, mul_one, XMonomial_eq_ofMvPolynomialX]
  exact ⟨MvPolynomial.monomial α 1, rfl⟩
variable (k σ)
/-- Multiplicativity of `orderFiltration k σ`. -/
theorem orderFiltration_mul_le (p q : ℕ) :
    orderFiltration k σ p * orderFiltration k σ q ≤ orderFiltration k σ (p + q) := by
  induction q with
  | zero =>
    rw [Nat.add_zero, orderFiltration_zero, Submodule.mul_le]; rintro u hu _ ⟨f, rfl⟩
    change u * ofMvPolynomialX k σ f ∈ orderFiltration k σ p
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [ofMvPolynomialX_C, ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]; exact Submodule.smul_mem _ c hu
    | add _ _ hf₁ hf₂ => rw [map_add, mul_add]; exact Submodule.add_mem _ hf₁ hf₂
    | mul_X _ i hf' =>
      rw [map_mul, ofMvPolynomialX_X, ← mul_assoc]; exact (mul_X_right_order i hf').1
  | succ q ih =>
    rw [orderFiltration_succ, Submodule.mul_sup]
    refine sup_le (le_trans ih (orderFiltration_mono (by omega)))
      (Submodule.mul_le.mpr fun u hu w hw ↦ mul_left_mem_orderFiltration_of_span hw ?_)
    rintro _ ⟨v, hv, i, rfl⟩; rw [← mul_assoc, ← Nat.add_assoc]
    exact (mul_D_right_order i (Submodule.mul_le.mp ih u hu v hv)).1
instance instGradedOneOrderFiltration : SetLike.GradedOne (orderFiltration k σ) where
  one_mem := by rw [orderFiltration_zero]; exact ⟨1, (ofMvPolynomialX k σ).map_one⟩
instance instGradedMulOrderFiltration : SetLike.GradedMul (orderFiltration k σ) where
  mul_mem {_ _ _ _} hx hy := Submodule.mul_le.mp (orderFiltration_mul_le k σ _ _) _ hx _ hy
instance instGradedMonoidOrderFiltration : SetLike.GradedMonoid (orderFiltration k σ) where
instance instIsRingFiltrationOrderFiltration :
    IsRingFiltration (orderFiltration k σ) (Algebra.Filtration.prev (orderFiltration k σ)) :=
  Algebra.Filtration.isRingFiltration (fun _ _ h ↦ orderFiltration_mono h)
instance instIsExhaustiveOrderFiltration :
    Algebra.Filtration.IsExhaustive (orderFiltration k σ) where
  iSup_eq_top := top_unique <| by
    rw [← Algebra.Filtration.iSup_eq_top_of_isExhaustive (bernsteinFiltration k σ)]
    exact iSup_mono (bernsteinFiltration_le_orderFiltration (k := k) (σ := σ))
/-- The geometric order filtration on `WeylAlgebra k σ` has commutator degree `1`. -/
theorem hasCommutatorDegree_orderFiltration :
    Algebra.Filtration.HasCommutatorDegree (orderFiltration k σ) 1 := by
  have hlie0 : ∀ p : ℕ, ∀ u ∈ orderFiltration k σ p, ∀ v ∈ orderFiltration k σ 0,
      u * v - v * u ∈ Algebra.Filtration.prev (orderFiltration k σ) p := by
    intro p u hu v hv; rw [orderFiltration_zero, LinearMap.mem_range] at hv
    rcases hv with ⟨f, rfl⟩; change u * ofMvPolynomialX k σ f - ofMvPolynomialX k σ f * u ∈ _
    induction f using MvPolynomial.induction_on with
    | C c => rw [ofMvPolynomialX_C, Algebra.commutes, sub_self]; exact Submodule.zero_mem _
    | add f₁ f₂ hf₁ hf₂ =>
      rw [map_add, show u * (ofMvPolynomialX k σ f₁ + ofMvPolynomialX k σ f₂) -
        (ofMvPolynomialX k σ f₁ + ofMvPolynomialX k σ f₂) * u =
        (u * ofMvPolynomialX k σ f₁ - ofMvPolynomialX k σ f₁ * u) +
        (u * ofMvPolynomialX k σ f₂ - ofMvPolynomialX k σ f₂ * u) by noncomm_ring]
      exact Submodule.add_mem _ hf₁ hf₂
    | mul_X f' i hf' =>
      rw [map_mul, ofMvPolynomialX_X,
        show u * (ofMvPolynomialX k σ f' * X k i) - (ofMvPolynomialX k σ f' * X k i) * u =
          (u * ofMvPolynomialX k σ f' - ofMvPolynomialX k σ f' * u) * X k i +
          ofMvPolynomialX k σ f' * (u * X k i - X k i * u) by noncomm_ring]
      cases p with
      | zero =>
        have h2 := (mul_X_right_order i hu).2
        rw [Algebra.Filtration.prev_zero, Submodule.mem_bot] at hf' h2 ⊢; simp [hf', h2]
      | succ p' =>
        rw [Algebra.Filtration.prev_succ] at hf' ⊢
        have h2 := (mul_X_right_order i hu).2; rw [Algebra.Filtration.prev_succ] at h2
        have hm := Submodule.mul_le.mp (orderFiltration_mul_le k σ 0 p')
          _ (ofMvPolynomialX_mem_orderFiltration_zero f') _ h2
        rw [Nat.zero_add] at hm; exact Submodule.add_mem _ (mul_X_right_order i hf').1 hm
  have hcomm : ∀ q p : ℕ, ∀ u ∈ orderFiltration k σ p, ∀ v ∈ orderFiltration k σ q,
      1 ≤ p + q → u * v - v * u ∈ orderFiltration k σ (p + q - 1) := by
    intro q; induction q with
    | zero =>
      intro p u hu v hv hpq; cases p with
      | zero => omega
      | succ p' => simpa [Algebra.Filtration.prev_succ] using hlie0 (p' + 1) u hu v hv
    | succ q ih =>
      intro p u hu v hv _; rw [orderFiltration_succ] at hv
      rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rw [show u * (v₁ + v₂) - (v₁ + v₂) * u = (u * v₁ - v₁ * u) + (u * v₂ - v₂ * u) by
        noncomm_ring]
      have ht1 : u * v₁ - v₁ * u ∈ orderFiltration k σ (p + q) := by
        by_cases hpq0 : p + q = 0
        · have hp0 : p = 0 := by omega
          have hq0 : q = 0 := by omega
          subst hp0 hq0; have h0 := hlie0 0 u hu v₁ hv₁
          rw [Algebra.Filtration.prev_zero, Submodule.mem_bot] at h0; simp [h0]
        · exact orderFiltration_mono (by omega) (ih p u hu v₁ hv₁ (by omega))
      refine Submodule.add_mem _ ht1 (Submodule.span_induction (hx := hv₂)
        (p := fun z _ ↦ u * z - z * u ∈ orderFiltration k σ (p + q)) (fun _ h ↦ ?_) (by simp)
        (fun x y _ _ h1 h2 ↦ (show u * (x + y) - (x + y) * u =
          (u * x - x * u) + (u * y - y * u) by noncomm_ring) ▸ Submodule.add_mem _ h1 h2)
        (fun r x _ h1 ↦ (show u * (r • x) - (r • x) * u = r • (u * x - x * u) by
          rw [mul_smul_comm, smul_mul_assoc, smul_sub]) ▸ Submodule.smul_mem _ r h1))
      rcases h with ⟨w, hw, i, rfl⟩
      rw [show u * (w * D k i) - (w * D k i) * u =
        (u * w - w * u) * D k i + w * (u * D k i - D k i * u) by noncomm_ring]
      have hs2 : w * (u * D k i - D k i * u) ∈ orderFiltration k σ (p + q) := by
        rw [Nat.add_comm]
        exact Submodule.mul_le.mp (orderFiltration_mul_le k σ q p) _ hw _ (mul_D_right_order i hu).2
      by_cases hpq0 : p + q = 0
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0 hq0; have h0 := hlie0 0 u hu w hw
        rw [Algebra.Filtration.prev_zero, Submodule.mem_bot] at h0; simpa [h0] using hs2
      · have hs1 := (mul_D_right_order i (ih p u hu w hw (by omega))).1
        rw [show p + q - 1 + 1 = p + q by omega] at hs1; exact Submodule.add_mem _ hs1 hs2
  rw [Algebra.Filtration.hasCommutatorDegree_iff]
  refine ⟨le_refl 1, fun p q u v hu hv ↦ ⟨fun _ ↦ ?_, hcomm q p u hu v hv⟩⟩
  have hp0 : p = 0 := by omega
  have hq0 : q = 0 := by omega
  subst hp0 hq0; have h0 := hlie0 0 u hu v hv
  rwa [Algebra.Filtration.prev_zero, Submodule.mem_bot] at h0
instance instIsAlmostCommutativeOrderFiltration :
    Algebra.Filtration.IsAlmostCommutative (orderFiltration k σ) :=
  (hasCommutatorDegree_orderFiltration k σ).isAlmostCommutative
/-- Principal symbol `k`-algebra map `MvPolynomial (σ ⊕ σ) k →ₐ[k] AssociatedGraded`. -/
noncomputable def associatedGradedOrderAlgHom :
    MvPolynomial (σ ⊕ σ) k →ₐ[k] Algebra.Filtration.AssociatedGraded (orderFiltration k σ) :=
  MvPolynomial.aeval (Sum.elim
    (fun i : σ ↦ Algebra.Filtration.symbol (orderFiltration k σ) 0
      ⟨X k i, X_mem_orderFiltration_zero i⟩)
    (fun i : σ ↦ Algebra.Filtration.symbol (orderFiltration k σ) 1
      ⟨D k i, D_mem_orderFiltration_one i⟩))
@[simp, grind =] theorem associatedGradedOrderAlgHom_X_inl (i : σ) :
    associatedGradedOrderAlgHom k σ (MvPolynomial.X (Sum.inl i)) =
      Algebra.Filtration.symbol (orderFiltration k σ) 0 ⟨X k i, X_mem_orderFiltration_zero i⟩ :=
  MvPolynomial.aeval_X _ (Sum.inl i)
@[simp, grind =] theorem associatedGradedOrderAlgHom_X_inr (i : σ) :
    associatedGradedOrderAlgHom k σ (MvPolynomial.X (Sum.inr i)) =
      Algebra.Filtration.symbol (orderFiltration k σ) 1 ⟨D k i, D_mem_orderFiltration_one i⟩ :=
  MvPolynomial.aeval_X _ (Sum.inr i)
end OrderFiltration

section OrderPrincipalSymbol
variable (K σ : Type*) [CommRing K] [IsDomain K] [CharZero K]
private lemma symbol_congr_order {k σ : Type*} [CommRing k] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (u : orderFiltration k σ m₁) (v : orderFiltration k σ m₂) (huv : u.1 = v.1) :
    Algebra.Filtration.symbol (orderFiltration k σ) m₁ u =
      Algebra.Filtration.symbol (orderFiltration k σ) m₂ v := by
  subst hm; exact congrArg _ (Subtype.ext huv)
private noncomputable def orderPieceProjLinearMap (m : ℕ) :
    WeylAlgebra K σ →ₗ[K] MvPolynomial (σ ⊕ σ) K :=
  (pbwBasis K σ).constr K fun p ↦ if (p.2.sum fun _ d ↦ d) = m then
    MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm p) 1 else 0
private lemma orderPieceProjLinearMap_pbw (m : ℕ) (α β : σ →₀ ℕ) :
    orderPieceProjLinearMap K σ m (XMonomial K α * DMonomial K β) =
      if (β.sum fun _ d ↦ d) = m then
        MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) 1 else 0 := by
  rw [← pbwBasis_apply K σ (α, β), orderPieceProjLinearMap, Module.Basis.constr_basis]
private noncomputable def associatedGradedOrderInv :
    Algebra.Filtration.AssociatedGraded (orderFiltration K σ) →ₗ[K] MvPolynomial (σ ⊕ σ) K :=
  DirectSum.toModule K ℕ (MvPolynomial (σ ⊕ σ) K) fun m ↦
    Submodule.liftQ ((Algebra.Filtration.prev (orderFiltration K σ) m).comap
      (orderFiltration K σ m).subtype)
      ((orderPieceProjLinearMap K σ m).comp (orderFiltration K σ m).subtype) fun ⟨w, _⟩ hw ↦ by
        cases m with
        | zero =>
          rw [Algebra.Filtration.prev_zero, Submodule.mem_comap, Submodule.mem_bot] at hw
          change orderPieceProjLinearMap K σ 0 w = 0; rw [show w = 0 from hw, map_zero]
        | succ m' =>
          rw [Algebra.Filtration.prev_succ, Submodule.mem_comap] at hw
          exact Submodule.span_induction (hx := hw)
            (p := fun z _ ↦ orderPieceProjLinearMap K σ (m' + 1) z = 0)
            (fun _ h ↦ by
              rcases h with ⟨α, β, hβ, rfl⟩
              have hne : (β.sum fun _ d ↦ d) ≠ m' + 1 := by omega
              simp [orderPieceProjLinearMap_pbw, hne])
            (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
            (fun r _ _ h1 ↦ by rw [map_smul, h1, smul_zero])
private lemma associatedGradedOrderAlgHom_rename_inl {k σ : Type*} [CommRing k]
    (p : MvPolynomial σ k) : associatedGradedOrderAlgHom k σ (MvPolynomial.rename Sum.inl p) =
      Algebra.Filtration.symbol (orderFiltration k σ) 0
        ⟨ofMvPolynomialX k σ p, ofMvPolynomialX_mem_orderFiltration_zero p⟩ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C]; change associatedGradedOrderAlgHom k σ (algebraMap k _ c) = _
    rw [AlgHom.commutes, ← Algebra.Filtration.symbol_algebraMap (F := orderFiltration k σ) c]
    exact symbol_congr_order rfl _ _ (ofMvPolynomialX_C (k := k) (σ := σ) c).symm
  | add p₁ p₂ h1 h2 =>
    rw [map_add, map_add, h1, h2, ← map_add]
    exact symbol_congr_order rfl _ _ (map_add _ p₁ p₂).symm
  | mul_X q i hq =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, hq, associatedGradedOrderAlgHom_X_inl,
      Algebra.Filtration.symbol_mul_symbol]
    exact symbol_congr_order (zero_add 0) _ _ (by simp [map_mul])
private lemma associatedGradedOrderAlgHom_rename_inr_monomial {k σ : Type*} [CommRing k]
    (β : σ →₀ ℕ) :
    associatedGradedOrderAlgHom k σ (MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1)) =
      Algebra.Filtration.symbol (orderFiltration k σ) (β.sum fun _ d ↦ d)
        ⟨DMonomial k β, by simpa [XMonomial_zero] using
          XMonomial_mul_DMonomial_mem_orderFiltration (k := k) (α := 0) (le_refl _)⟩ := by
  classical
  have hDpow_mem : ∀ (i : σ) (n : ℕ), D k i ^ n ∈ orderFiltration k σ n := fun i n ↦ by
    rw [← DMonomial_single]; simpa [XMonomial_zero] using
      XMonomial_mul_DMonomial_mem_orderFiltration (k := k) (α := 0) (β := Finsupp.single i n)
        (by simp)
  induction β using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, map_one, map_one,
      ← Algebra.Filtration.symbol_one (orderFiltration k σ)]
    exact symbol_congr_order Finsupp.sum_zero_index.symm _ _ (DMonomial_zero k).symm
  | single_add i c γ _ _ ih =>
    rw [show MvPolynomial.monomial (Finsupp.single i c + γ) (1 : k) =
      MvPolynomial.X i ^ c * MvPolynomial.monomial γ 1 by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
      map_mul, map_pow, MvPolynomial.rename_X, map_mul, map_pow,
      associatedGradedOrderAlgHom_X_inr, ih]
    have hpow : ∀ n : ℕ, (Algebra.Filtration.symbol (orderFiltration k σ) 1
        ⟨D k i, D_mem_orderFiltration_one i⟩) ^ n =
        Algebra.Filtration.symbol (orderFiltration k σ) n ⟨D k i ^ n, hDpow_mem i n⟩ := fun n ↦ by
      induction n with
      | zero =>
        rw [pow_zero, ← Algebra.Filtration.symbol_one (orderFiltration k σ)]
        exact symbol_congr_order rfl _ _ (pow_zero _).symm
      | succ n ihn =>
        rw [pow_succ, ihn, Algebra.Filtration.symbol_mul_symbol]
        exact symbol_congr_order rfl _ _ (pow_succ (D k i) n).symm
    rw [hpow c, Algebra.Filtration.symbol_mul_symbol]
    have hdeg : c + (γ.sum fun _ d ↦ d) = (Finsupp.single i c + γ).sum fun _ d ↦ d := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    refine symbol_congr_order hdeg _ _ ?_
    change D k i ^ c * DMonomial k γ = DMonomial k (Finsupp.single i c + γ)
    rw [DMonomial_add, DMonomial_single]
private lemma associatedGradedOrderAlgHom_monomial_symm {k σ : Type*} [CommRing k]
    (α β : σ →₀ ℕ) :
    associatedGradedOrderAlgHom k σ
        (MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) 1) =
      Algebra.Filtration.symbol (orderFiltration k σ) (β.sum fun _ d ↦ d)
        ⟨XMonomial k α * DMonomial k β,
          XMonomial_mul_DMonomial_mem_orderFiltration (le_refl _)⟩ := by
  have hmon_eq : MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (1 : k) =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial α 1) *
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1) := by
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : k)) ?_; ext (i | j)
    · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective α i,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, ⟨⟩⟩), add_zero]
    · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.add_apply,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, ⟨⟩⟩),
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective β j, zero_add]
  rw [hmon_eq, map_mul, associatedGradedOrderAlgHom_rename_inl,
    associatedGradedOrderAlgHom_rename_inr_monomial, Algebra.Filtration.symbol_mul_symbol]
  refine symbol_congr_order (zero_add _) _ _ ?_
  change ofMvPolynomialX k σ (MvPolynomial.monomial α 1) * DMonomial k β =
    XMonomial k α * DMonomial k β; rw [XMonomial_eq_ofMvPolynomialX]
/-- Bijectivity of `associatedGradedOrderAlgHom K σ`. -/
theorem associatedGradedOrderAlgHom_bijective :
    Function.Bijective (associatedGradedOrderAlgHom K σ) := by
  have hleft : ∀ p : MvPolynomial (σ ⊕ σ) K,
      associatedGradedOrderInv K σ (associatedGradedOrderAlgHom K σ p) = p := fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial s c =>
      rcases hs : Finsupp.sumFinsuppEquivProdFinsupp s with ⟨α, β⟩
      have hs' : s = Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β) := by
        rw [← hs, Equiv.symm_apply_apply]
      rw [hs', show MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) c =
        c • MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) 1 by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        map_smul, map_smul, associatedGradedOrderAlgHom_monomial_symm]
      simp [associatedGradedOrderInv, Algebra.Filtration.symbol_def,
        Algebra.Filtration.principalSymbol_def, orderPieceProjLinearMap_pbw]
    | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  refine ⟨Function.LeftInverse.injective hleft, fun z ↦ ?_⟩
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p₁, rfl⟩ := ih₁; obtain ⟨p₂, rfl⟩ := ih₂; exact ⟨p₁ + p₂, map_add _ _ _⟩
  | of m u =>
    obtain ⟨⟨w, hw⟩, rfl⟩ := Algebra.Filtration.principalSymbol_surjective (orderFiltration K σ) m u
    change ∃ p, associatedGradedOrderAlgHom K σ p =
      Algebra.Filtration.symbol (orderFiltration K σ) m ⟨w, hw⟩
    refine Submodule.span_induction (hx := hw)
      (p := fun w (hw : w ∈ orderFiltration K σ m) ↦
        ∃ p, associatedGradedOrderAlgHom K σ p =
          Algebra.Filtration.symbol (orderFiltration K σ) m ⟨w, hw⟩)
      ?_ ⟨0, (map_zero _).trans (map_zero (Algebra.Filtration.symbol (orderFiltration K σ) m)).symm⟩
      (fun _ _ _ _ ⟨px, hpx⟩ ⟨py, hpy⟩ ↦ ⟨px + py, by rw [map_add, hpx, hpy, ← map_add]; rfl⟩)
      (fun r _ _ ⟨px, hpx⟩ ↦ ⟨r • px, by rw [map_smul, hpx, ← map_smul]; rfl⟩)
    rintro _ ⟨α, β, hβ, rfl⟩; by_cases hlt : (β.sum fun _ d ↦ d) < m
    · refine ⟨0, (map_zero _).trans ?_⟩; symm; rw [Algebra.Filtration.symbol_eq_zero_iff]
      cases m with
      | zero => omega
      | succ m' =>
        rw [Algebra.Filtration.prev_succ]
        exact XMonomial_mul_DMonomial_mem_orderFiltration (Nat.lt_succ_iff.mp hlt)
    · refine ⟨MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) 1, ?_⟩
      rw [associatedGradedOrderAlgHom_monomial_symm]
      exact symbol_congr_order (le_antisymm hβ (not_lt.mp hlt)) _ _ rfl
/-- **Principal symbol isomorphism for the geometric order filtration**. -/
noncomputable def associatedGradedOrderEquiv :
    MvPolynomial (σ ⊕ σ) K ≃ₐ[K] Algebra.Filtration.AssociatedGraded (orderFiltration K σ) :=
  AlgEquiv.ofBijective (associatedGradedOrderAlgHom K σ) (associatedGradedOrderAlgHom_bijective K σ)
@[simp, grind =] theorem associatedGradedOrderEquiv_X_inl (i : σ) :
    associatedGradedOrderEquiv K σ (MvPolynomial.X (Sum.inl i)) =
      Algebra.Filtration.symbol (orderFiltration K σ) 0 ⟨X K i, X_mem_orderFiltration_zero i⟩ :=
  associatedGradedOrderAlgHom_X_inl K σ i
@[simp, grind =] theorem associatedGradedOrderEquiv_X_inr (i : σ) :
    associatedGradedOrderEquiv K σ (MvPolynomial.X (Sum.inr i)) =
      Algebra.Filtration.symbol (orderFiltration K σ) 1 ⟨D K i, D_mem_orderFiltration_one i⟩ :=
  associatedGradedOrderAlgHom_X_inr K σ i
/-- **Coordinate-free cotangent bundle principal symbol isomorphism** from `Sym_{K[x]}(Der)`. -/
noncomputable def cotangentSymOrderEquiv [Finite σ] :
    SymmetricAlgebra (MvPolynomial σ K)
        (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) ≃ₐ[K]
      Algebra.Filtration.AssociatedGraded (orderFiltration K σ) :=
  (((SymmetricAlgebra.IsSymmetricAlgebra.mvPolynomial σ
    (LieRinehartAlgebra.pderivBasis K σ)).equiv.restrictScalars K).trans
      ((MvPolynomial.sumAlgEquiv K σ σ).symm.trans
        (MvPolynomial.renameEquiv K (Equiv.sumComm σ σ)))).trans (associatedGradedOrderEquiv K σ)
/-- **Grothendieck--Weyl order comparison in characteristic zero**. -/
theorem map_orderFiltration_toPolynomialEndAlgHom {F : Type*} [Field F] [CharZero F] [Finite σ]
    (m : ℕ) : (orderFiltration F σ m).map (toPolynomialEndAlgHom F σ).toLinearMap =
      TauCeti.differentialOperators F (MvPolynomial σ F)
        (MvPolynomial σ F) (MvPolynomial σ F) m := by
  classical
  cases nonempty_fintype σ
  have hD_weyl : ∀ β : σ →₀ ℕ, toPolynomialEndAlgHom F σ (DMonomial F β) =
      MvPolynomial.weylPderivMonomial F β := fun β ↦ by
    induction β using Finsupp.induction with
    | zero => rw [DMonomial_zero, MvPolynomial.weylPderivMonomial_zero, map_one]
    | single_add i k δ _ _ ih =>
      rw [DMonomial_add, DMonomial_single, MvPolynomial.weylPderivMonomial_add,
        MvPolynomial.weylPderivMonomial_single, map_mul, map_pow, toPolynomialEndAlgHom_D, ih]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, β, hβ, rfl⟩
    have hcomp : toPolynomialEndAlgHom F σ (XMonomial F α * DMonomial F β) =
        (toPolynomialEndAlgHom F σ (XMonomial F α)).comp (MvPolynomial.weylPderivMonomial F β) := by
      refine LinearMap.ext fun q ↦ ?_
      rw [map_mul, hD_weyl, mul_apply_eq_comp, LinearMap.comp_apply]
    change toPolynomialEndAlgHom F σ (XMonomial F α * DMonomial F β) ∈
      TauCeti.differentialOperators F (MvPolynomial σ F) (MvPolynomial σ F) (MvPolynomial σ F) m
    rw [hcomp]
    have hX0 : toPolynomialEndAlgHom F σ (XMonomial F α) ∈
        TauCeti.differentialOperators F (MvPolynomial σ F) (MvPolynomial σ F)
          (MvPolynomial σ F) 0 := by
      rw [XMonomial_eq_ofMvPolynomialX, TauCeti.mem_differentialOperators_zero_iff]; intro a q
      change ofMvPolynomialX F σ (MvPolynomial.monomial α 1) • (a * q) =
        a * (ofMvPolynomialX F σ (MvPolynomial.monomial α 1) • q)
      rw [ofMvPolynomialX_smul, ofMvPolynomialX_smul, mul_left_comm]
    simpa using TauCeti.comp_mem_differentialOperators hX0 (TauCeti.differentialOperators_mono hβ
      (MvPolynomial.weylPderivMonomial_mem_differentialOperators (k := F) β))
  · intro P hP
    obtain ⟨c, rfl⟩ := MvPolynomial.mem_differentialOperators_iff_exists_sum_hasseDeriv.mp hP
    refine Submodule.sum_mem _ fun β hβ ↦ ?_
    have hβ_deg : (β.sum fun _ d ↦ d) ≤ m := MvPolynomial.mem_degLeFinset.mp hβ
    let fac : F := ∏ i ∈ β.support, ((β i).factorial : F)
    have hfac_ne : fac ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hD_eq : toPolynomialEndAlgHom F σ (DMonomial F β) =
        fac • MvPolynomial.hasseDeriv (R := F) β := by
      rw [hD_weyl]; apply LinearMap.ext; intro p
      induction p using MvPolynomial.induction_on' with
      | monomial γ a =>
        rw [MvPolynomial.weylPderivMonomial_monomial, LinearMap.smul_apply,
          MvPolynomial.hasseDeriv_monomial, MvPolynomial.smul_monomial, smul_eq_mul]; congr 1
        have hprod : (∏ i ∈ β.support, ((γ i).descFactorial (β i) : F)) =
            fac * ∏ i ∈ β.support, ((γ i).choose (β i) : F) := by
          dsimp only [fac]; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by
            rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        simp only [Finsupp.prod, Nat.cast_prod]; rw [hprod]; ring
      | add _ _ h1 h2 => simp [map_add, h1, h2]
    have hterm : c β • MvPolynomial.hasseDeriv (R := F) β =
        toPolynomialEndAlgHom F σ (fac⁻¹ • (ofMvPolynomialX F σ (c β) * DMonomial F β)) := by
      rw [map_smul, map_mul, hD_eq, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hfac_ne,
        one_smul]; refine LinearMap.ext fun p ↦ ?_
      change c β * (MvPolynomial.hasseDeriv β p) =
        ofMvPolynomialX F σ (c β) • MvPolynomial.hasseDeriv β p; rw [ofMvPolynomialX_smul]
    rw [hterm]
    refine ⟨fac⁻¹ • (ofMvPolynomialX F σ (c β) * DMonomial F β), Submodule.smul_mem _ _ ?_, rfl⟩
    have hDβ : DMonomial F β ∈ orderFiltration F σ m := by
      simpa [XMonomial_zero] using
        XMonomial_mul_DMonomial_mem_orderFiltration (k := F) (α := 0) hβ_deg
    have hm := Submodule.mul_le.mp (orderFiltration_mul_le F σ 0 m)
      _ (ofMvPolynomialX_mem_orderFiltration_zero (c β)) _ hDβ
    rwa [Nat.zero_add] at hm
end OrderPrincipalSymbol
end WeylAlgebra

/-! ### 5. Characteristic Ideals, Characteristic Varieties, Bernstein Bounds, and Gabber Theorem -/

namespace Algebra.Filtration
section CharacteristicVariety
variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsExhaustive F] [IsAlmostCommutative F]
/-- Canonical filtration-independent **characteristic ideal** `J(M) ⊆ gr^F(A)`. -/
noncomputable def characteristicIdeal (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [hM : Module.Finite A M] : Ideal (AssociatedGraded F) :=
  let h := (exists_isGoodModuleFiltration_iff_moduleFinite (M := M) F).mpr hM
  let _ : IsModuleFiltration F (prev F) h.choose (modulePrev h.choose) := h.choose_spec.choose
  characteristicRadical F h.choose
/-- `characteristicIdeal F M` agrees with `characteristicRadical F Γ` for every good `Γ`. -/
theorem characteristicIdeal_eq_characteristicRadical {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] [hM : Module.Finite A M]
    (Γ : ℕ → Submodule R M) [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration F Γ) : characteristicIdeal F M = characteristicRadical F Γ := by
  dsimp [characteristicIdeal]
  let h := (exists_isGoodModuleFiltration_iff_moduleFinite (M := M) F).mpr hM
  let _ : IsModuleFiltration F (prev F) h.choose (modulePrev h.choose) := h.choose_spec.choose
  exact characteristicRadical_eq_of_isGoodModuleFiltration h.choose_spec.choose_spec hgood
/-- `characteristicIdeal F M` is always a radical ideal of `AssociatedGraded F`. -/
theorem isRadical_characteristicIdeal (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Finite A M] : (characteristicIdeal F M).IsRadical := by
  dsimp [characteristicIdeal]
  let h := (exists_isGoodModuleFiltration_iff_moduleFinite (M := M) F).mpr ‹_›
  let _ : IsModuleFiltration F (prev F) h.choose (modulePrev h.choose) := h.choose_spec.choose
  rw [characteristicRadical_def]; exact Ideal.radical_isRadical _
/-- The **characteristic variety** `Ch(M) = V(J(M)) ⊆ Spec(gr^F(A))` of `M`. -/
noncomputable def characteristicVariety (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Finite A M] : Set (PrimeSpectrum (AssociatedGraded F)) :=
  PrimeSpectrum.zeroLocus (characteristicIdeal F M : Set (AssociatedGraded F))
/-- Definitional expansion of `Algebra.Filtration.characteristicVariety`. -/
theorem characteristicVariety_def (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Finite A M] : characteristicVariety F M =
      PrimeSpectrum.zeroLocus (characteristicIdeal F M : Set (AssociatedGraded F)) := rfl
@[simp, grind =] theorem mem_characteristicVariety_iff {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    (p : PrimeSpectrum (AssociatedGraded F)) :
    p ∈ characteristicVariety F M ↔ characteristicIdeal F M ≤ p.asIdeal :=
  PrimeSpectrum.mem_zeroLocus _ _
/-- `characteristicVariety F M` is Zariski closed in `PrimeSpectrum (AssociatedGraded F)`. -/
theorem isClosed_characteristicVariety (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Finite A M] : IsClosed (characteristicVariety F M) :=
  PrimeSpectrum.isClosed_zeroLocus _
/-- `characteristicVariety F M` is non-empty whenever `M` is nontrivial. -/
theorem characteristicVariety_nonempty_of_nontrivial (M : Type*) [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module.Finite A M] [Nontrivial M] :
    (characteristicVariety F M).Nonempty := by
  obtain ⟨Γ, hmod, hgood⟩ := (exists_isGoodModuleFiltration_iff_moduleFinite (M := M) F).mpr ‹_›
  let _ : IsModuleFiltration F (prev F) Γ (modulePrev Γ) := hmod
  let _ : IsExhaustiveModule Γ := ((isGoodModuleFiltration_iff F Γ).mp hgood).1
  have h1_notMem : (1 : AssociatedGraded F) ∉ characteristicIdeal F M := by
    rw [characteristicIdeal_eq_characteristicRadical F Γ hgood, mem_characteristicRadical_iff]
    rintro ⟨k, hk⟩; obtain ⟨m, hm_ne⟩ := exists_ne (0 : M)
    obtain ⟨n, hn⟩ := exists_mem_module Γ m
    let S : Set ℕ := {j : ℕ | m ∈ Γ j}
    have hn₀ : m ∈ Γ (sInf S) := Nat.sInf_mem (s := S) ⟨n, hn⟩
    have hnot_prev : m ∉ modulePrev Γ (sInf S) := by
      rcases hn_eq : sInf S with _ | j
      · rw [modulePrev_zero, Submodule.mem_bot]; exact hm_ne
      · rw [modulePrev_succ]; intro hj; have hle := Nat.sInf_le (s := S) hj; omega
    have hk' := hk (moduleSymbol Γ (sInf S) ⟨m, hn₀⟩); rw [one_pow, one_smul] at hk'
    exact hnot_prev ((moduleSymbol_eq_zero_iff Γ ⟨m, hn₀⟩).mp hk')
  obtain ⟨𝔪, h𝔪_max, hle⟩ := (characteristicIdeal F M).exists_le_maximal fun htop ↦
    h1_notMem (htop ▸ Submodule.mem_top)
  exact ⟨⟨𝔪, h𝔪_max.isPrime⟩, hle⟩
/-- **Short-exact additivity of characteristic varieties**: `Ch(M) = Ch(N) ∪ Ch(Q)`. -/
theorem characteristicVariety_eq_union_of_shortExact [IsNoetherianRing (AssociatedGraded F)]
    {N M Q : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]
    [Module.Finite A N] [Module.Finite A M] [Module.Finite A Q]
    {ι : N →ₗ[A] M} {π : M →ₗ[A] Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : Function.Exact ι π) :
    characteristicVariety F M = characteristicVariety F N ∪ characteristicVariety F Q := by
  obtain ⟨ΓM, hmodM, hgoodM⟩ := (exists_isGoodModuleFiltration_iff_moduleFinite (M := M) F).mpr ‹_›
  let _ : IsModuleFiltration F (prev F) ΓM (modulePrev ΓM) := hmodM
  have hgoodN := isGoodModuleFiltration_pullback_of_injective hgoodM hι
  have hgoodQ := isGoodModuleFiltration_pushforward_of_surjective hgoodM hπ
  have hrad : characteristicIdeal F M = characteristicIdeal F N ⊓ characteristicIdeal F Q := by
    rw [characteristicIdeal_eq_characteristicRadical F ΓM hgoodM,
      characteristicIdeal_eq_characteristicRadical F (pullbackModuleFiltration ΓM ι) hgoodN,
      characteristicIdeal_eq_characteristicRadical F (pushforwardModuleFiltration ΓM π) hgoodQ]
    exact characteristicRadical_eq_inf_of_shortExact hexact hι hπ hgoodN hgoodM hgoodQ
  rw [characteristicVariety_def, characteristicVariety_def, characteristicVariety_def, hrad,
    ← PrimeSpectrum.zeroLocus_inf]
end CharacteristicVariety
/-- **Gabber's Involutivity Theorem** (O. Gabber, *The integrability of the characteristic
variety*, *Amer. J. Math.* **103** (1981), no. 3, 445--468, Theorem I; DOI `10.2307/2374101`):
`characteristicIdeal F M` is coisotropic for any finitely generated module over an exhaustive
almost commutative `ℚ`-filtered algebra with Noetherian associated graded ring. -/
theorem gabber_characteristicIdeal_isCoisotropic {R A M : Type*}
    [CommRing R] [_root_.Algebra ℚ R] [Ring A] [_root_.Algebra R A]
    (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsExhaustive F]
    {d : ℕ} (hd : HasCommutatorDegree F d)
    [IsAlmostCommutative F] [IsNoetherianRing (AssociatedGraded F)]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    LinearMap.IsCoisotropicIdeal (semiclassicalBracket hd) (characteristicIdeal F M) := by
  obtain ⟨Γ, hmod, hgood⟩ := (exists_isGoodModuleFiltration_iff_moduleFinite (M := M) F).mpr ‹_›
  let _ : IsModuleFiltration F (prev F) Γ (modulePrev Γ) := hmod
  rw [characteristicIdeal_eq_characteristicRadical F Γ hgood]
  exact PaperLib.Gabber.gabber_characteristicRadical_isCoisotropic F hd Γ hgood
end Algebra.Filtration
namespace WeylAlgebra
section BernsteinAndGabberWitnesses
/-- **Gabber involutivity for the geometric order filtration on `WeylAlgebra`**. -/
theorem isCoisotropicIdeal_characteristicIdeal_order {K σ M : Type*} [Field K] [CharZero K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Module.Finite (WeylAlgebra K σ) M] :
    LinearMap.IsCoisotropicIdeal
      (Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_orderFiltration K σ))
      (Algebra.Filtration.characteristicIdeal (orderFiltration K σ) M) := by
  let _ : IsNoetherianRing (Algebra.Filtration.AssociatedGraded (orderFiltration K σ)) :=
    isNoetherianRing_of_surjective _ _ (associatedGradedOrderEquiv K σ).toRingEquiv.toRingHom
      (associatedGradedOrderEquiv K σ).surjective
  exact Algebra.Filtration.gabber_characteristicIdeal_isCoisotropic
    (orderFiltration K σ) (hasCommutatorDegree_orderFiltration K σ)
/-- **Gabber involutivity for the Bernstein filtration on `WeylAlgebra`**. -/
theorem isCoisotropicIdeal_characteristicIdeal_bernstein {K σ M : Type*} [Field K] [CharZero K]
    [Finite σ] [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Module.Finite (WeylAlgebra K σ) M] :
    LinearMap.IsCoisotropicIdeal
      (Algebra.Filtration.semiclassicalBracket
        (hasCommutatorDegree_bernsteinFiltration (k := K) (σ := σ)))
      (Algebra.Filtration.characteristicIdeal (bernsteinFiltration K σ) M) :=
  Algebra.Filtration.gabber_characteristicIdeal_isCoisotropic
    (bernsteinFiltration K σ) (hasCommutatorDegree_bernsteinFiltration (k := K) (σ := σ))
/-- **Global Bernstein dimension bounds for any good Bernstein filtration** (without `Γ 0 ≠ ⊥`). -/
theorem bernstein_dimension_bounds_of_isExhaustive {K σ M : Type*} [Field K] [CharZero K]
    [Fintype σ] [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M]
    {Γ : ℕ → Submodule K M} [IsModuleFiltration (bernsteinFiltration K σ)
      (Algebra.Filtration.prev (bernsteinFiltration K σ)) Γ (Algebra.Filtration.modulePrev Γ)]
    (hgood : Algebra.Filtration.IsGoodModuleFiltration (bernsteinFiltration K σ) Γ)
    {χ : Polynomial ℚ} (hχ : HasHilbertBernsteinPoly K Γ χ) :
    Fintype.card σ ≤ χ.natDegree ∧ χ.natDegree ≤ 2 * Fintype.card σ := by
  classical
  have hexh : Algebra.Filtration.IsExhaustiveModule Γ :=
    ((Algebra.Filtration.isGoodModuleFiltration_iff _ _).mp hgood).1
  have hΓ : IsBernsteinFiltration K σ Γ := by
    rw [isBernsteinFiltration_iff_isModuleFiltration]
    have hprev : prevMod K Γ = Algebra.Filtration.modulePrev Γ := by
      ext n x; cases n <;> simp [prevMod_zero, prevMod_succ, Algebra.Filtration.modulePrev_zero,
        Algebra.Filtration.modulePrev_succ]
    simpa [hprev] using (inferInstance : IsModuleFiltration (bernsteinFiltration K σ) _ Γ _)
  have hΓmono : Monotone Γ := ((isBernsteinFiltration_iff (k := K) (σ := σ) Γ).mp hΓ).1
  have hΓsmul := ((isBernsteinFiltration_iff (k := K) (σ := σ) Γ).mp hΓ).2
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨d₀, hd₀⟩ :=
    (Algebra.Filtration.isExhaustiveModule_iff_forall_exists_mem hΓmono).mp hexh m₀
  let Γ' : ℕ → Submodule K M := fun k ↦ Γ (k + d₀)
  have hΓ' : IsBernsteinFiltration K σ Γ' := (isBernsteinFiltration_iff (k := K) (σ := σ) Γ').mpr
    ⟨fun _ _ h ↦ hΓmono (Nat.add_le_add_right h d₀),
      fun _ _ _ ha _ hm ↦ by simpa [Γ', Nat.add_assoc] using hΓsmul ha hm⟩
  have hΓ'0 : Γ' 0 ≠ ⊥ := fun hb ↦
    hm₀ ((Submodule.mem_bot K).mp (hb ▸ (by simpa [Γ'] using hd₀)))
  let χ' : Polynomial ℚ := χ.comp (Polynomial.X + Polynomial.C (d₀ : ℚ))
  have hχ' : HasHilbertBernsteinPoly K Γ' χ' := by
    rcases (hasHilbertBernsteinPoly_iff Γ χ).mp hχ with ⟨hfk, k₀, hk₀⟩
    refine (hasHilbertBernsteinPoly_iff Γ' χ').mpr ⟨fun k ↦ hfk (k + d₀), k₀, fun k hk ↦ ?_⟩
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      ← Nat.cast_add]; exact hk₀ (k + d₀) (by omega)
  have hdeg_eq : χ'.natDegree = χ.natDegree := by
    dsimp only [χ']; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  obtain ⟨r, deg, v, hgen_eq⟩ := (Algebra.Filtration.isGoodModuleFiltration_iff_exists_generators
    (bernsteinFiltration K σ) Γ).mp hgood
  refine ⟨hdeg_eq ▸ (hχ'.bernstein_inequality hΓ' hΓ'0).2.2,
    hχ.natDegree_le_two_mul_card (fun i : Fin r ↦ (v i).1) deg ⟨0, fun k _ ↦ ?_⟩⟩
  rw [hgen_eq k]; exact iSup₂_le fun i _ ↦ le_iSup_of_le i le_rfl
private lemma symbol_one_mem_characteristicRadical_constTop {R A M : Type*} [CommRing R] [Ring A]
    [Algebra R A] (F : ℕ → Submodule R A) [IsRingFiltration F (Algebra.Filtration.prev F)]
    [Algebra.Filtration.IsAlmostCommutative F]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] :
    let Γ : ℕ → Submodule R M := fun _ ↦ ⊤
    let _ : SetLike.GradedSMul F Γ := ⟨fun {_ _ _ _} _ _ ↦ Submodule.mem_top⟩
    let _ : IsModuleFiltration F (Algebra.Filtration.prev F) Γ
      (Algebra.Filtration.modulePrev Γ) :=
      Algebra.Filtration.isModuleFiltration (fun _ _ _ ↦ le_rfl)
    ∀ w : F 1, Algebra.Filtration.symbol F 1 w ∈ Algebra.Filtration.characteristicRadical F Γ := by
  intro Γ _ _ w; rw [Algebra.Filtration.mem_characteristicRadical_iff]
  refine ⟨1, fun z ↦ ?_⟩; rw [pow_one]
  induction z using DirectSum.induction_on with
  | zero => simp
  | add _ _ h1 h2 => rw [smul_add, h1, h2, add_zero]
  | of n u =>
    obtain ⟨⟨m, hm⟩, rfl⟩ := Algebra.Filtration.modulePrincipalSymbol_surjective Γ n u
    change Algebra.Filtration.symbol F 1 w • Algebra.Filtration.moduleSymbol Γ n ⟨m, hm⟩ = 0
    rw [Algebra.Filtration.symbol_smul_moduleSymbol]
    exact (Algebra.Filtration.moduleSymbol_eq_zero_iff Γ _).mpr
      (by simp [Algebra.Filtration.modulePrev_succ, Γ, Nat.one_add])
private lemma symbol_one_mem_characteristicIdeal_of_moduleFinite_base {R A M : Type*} [CommRing R]
    [Ring A] [Algebra R A] (F : ℕ → Submodule R A)
    [IsRingFiltration F (Algebra.Filtration.prev F)] [Algebra.Filtration.IsExhaustive F]
    [Algebra.Filtration.IsAlmostCommutative F] [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [hfinR : Module.Finite R M] [Module.Finite A M] (w : F 1) :
    Algebra.Filtration.symbol F 1 w ∈ Algebra.Filtration.characteristicIdeal F M := by
  classical
  let Γ : ℕ → Submodule R M := fun _ ↦ ⊤
  let _ : SetLike.GradedSMul F Γ := ⟨fun {_ _ _ _} _ _ ↦ Submodule.mem_top⟩
  let _ : IsModuleFiltration F (Algebra.Filtration.prev F) Γ (Algebra.Filtration.modulePrev Γ) :=
    Algebra.Filtration.isModuleFiltration (fun _ _ _ ↦ le_rfl)
  obtain ⟨S, hS⟩ := hfinR.fg_top
  let T : Finset (Algebra.Filtration.AssociatedGradedModule Γ) :=
    S.image fun m ↦ Algebra.Filtration.moduleSymbol Γ 0 ⟨m, Submodule.mem_top⟩
  let P : Submodule (Algebra.Filtration.AssociatedGraded F)
      (Algebra.Filtration.AssociatedGradedModule Γ) :=
    Submodule.span (Algebra.Filtration.AssociatedGraded F)
      (T : Set (Algebra.Filtration.AssociatedGradedModule Γ))
  have hall : ∀ z : Algebra.Filtration.AssociatedGradedModule Γ, z ∈ P := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact P.zero_mem
    | add _ _ h1 h2 => exact P.add_mem h1 h2
    | of n u =>
      obtain ⟨⟨m, hm⟩, rfl⟩ := Algebra.Filtration.modulePrincipalSymbol_surjective Γ n u
      cases n with
      | zero =>
        change Algebra.Filtration.moduleSymbol Γ 0 ⟨m, hm⟩ ∈ P
        have hmS : m ∈ Submodule.span R (S : Set M) := hS ▸ Submodule.mem_top
        exact Submodule.span_induction (hx := hmS)
          (p := fun x _ ↦ Algebra.Filtration.moduleSymbol Γ 0 ⟨x, Submodule.mem_top⟩ ∈ P)
          (fun x hx ↦ Submodule.subset_span (Finset.mem_image_of_mem _ hx))
          (by rw [show (⟨0, Submodule.mem_top⟩ : Γ 0) = 0 from rfl, map_zero]; exact P.zero_mem)
          (fun x y _ _ hx hy ↦ by
            rw [show (⟨x + y, Submodule.mem_top⟩ : Γ 0) =
              ⟨x, Submodule.mem_top⟩ + ⟨y, Submodule.mem_top⟩ from rfl, map_add]
            exact P.add_mem hx hy)
          (fun c x _ hx ↦ by
            have hc1 : c • (1 : A) ∈ F 0 := Submodule.smul_mem _ c (SetLike.one_mem_graded F)
            have hcs : Algebra.Filtration.moduleSymbol Γ 0 ⟨c • x, Submodule.mem_top⟩ =
                Algebra.Filtration.symbol F 0 ⟨c • 1, hc1⟩ •
                  Algebra.Filtration.moduleSymbol Γ 0 ⟨x, Submodule.mem_top⟩ := by
              symm; rw [Algebra.Filtration.symbol_smul_moduleSymbol]
              exact congrArg (Algebra.Filtration.moduleSymbol Γ 0)
                (Subtype.ext (by rw [smul_assoc, one_smul]))
            rw [hcs]; exact P.smul_mem _ hx)
      | succ n' =>
        rw [(Algebra.Filtration.modulePrincipalSymbol_eq_zero_iff Γ ⟨m, hm⟩).mpr
          (by simp [Algebra.Filtration.modulePrev_succ, Γ]), map_zero]; exact P.zero_mem
  have hexh : Algebra.Filtration.IsExhaustiveModule Γ :=
    ⟨top_unique fun _ _ ↦ Submodule.mem_iSup_of_mem 0 Submodule.mem_top⟩
  have hgood : Algebra.Filtration.IsGoodModuleFiltration F Γ :=
    (Algebra.Filtration.isGoodModuleFiltration_iff F Γ).mpr
      ⟨hexh, ⟨⟨T, top_unique fun z _ ↦ hall z⟩⟩⟩
  rw [Algebra.Filtration.characteristicIdeal_eq_characteristicRadical F Γ hgood]
  exact symbol_one_mem_characteristicRadical_constTop F w
/-- **Unconditional base case under standard Lean axioms**: the order-filtration characteristic
ideal of `MvPolynomial σ K` is coisotropic under the semiclassical Poisson bracket. -/
theorem isCoisotropicIdeal_characteristicIdeal_mvPolynomial (K σ : Type*) [Field K] [CharZero K]
    [Finite σ] :
    LinearMap.IsCoisotropicIdeal
      (Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_orderFiltration K σ))
      (Algebra.Filtration.characteristicIdeal (orderFiltration K σ) (MvPolynomial σ K)) := by
  classical
  cases nonempty_fintype σ; let F := orderFiltration K σ
  let Γ : ℕ → Submodule K (MvPolynomial σ K) := fun _ ↦ ⊤
  let _ : SetLike.GradedSMul F Γ := ⟨fun {_ _ _ _} _ _ ↦ Submodule.mem_top⟩
  let _ : IsModuleFiltration F (Algebra.Filtration.prev F) Γ (Algebra.Filtration.modulePrev Γ) :=
    Algebra.Filtration.isModuleFiltration (fun _ _ _ ↦ le_rfl)
  let T : Finset (Algebra.Filtration.AssociatedGradedModule Γ) :=
    {Algebra.Filtration.moduleSymbol Γ 0 ⟨1, Submodule.mem_top⟩}
  have hall : ∀ z : Algebra.Filtration.AssociatedGradedModule Γ,
      z ∈ Submodule.span (Algebra.Filtration.AssociatedGraded F)
        (T : Set (Algebra.Filtration.AssociatedGradedModule Γ)) := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | of n u =>
      obtain ⟨⟨p, hp⟩, rfl⟩ := Algebra.Filtration.modulePrincipalSymbol_surjective Γ n u
      cases n with
      | zero =>
        change Algebra.Filtration.moduleSymbol Γ 0 ⟨p, hp⟩ ∈ _
        have hp_smul : Algebra.Filtration.moduleSymbol Γ 0 ⟨p, hp⟩ =
            Algebra.Filtration.symbol F 0
              ⟨ofMvPolynomialX K σ p, ofMvPolynomialX_mem_orderFiltration_zero p⟩ •
              Algebra.Filtration.moduleSymbol Γ 0 ⟨1, Submodule.mem_top⟩ := by
          symm; rw [Algebra.Filtration.symbol_smul_moduleSymbol]
          exact congrArg (Algebra.Filtration.moduleSymbol Γ 0) (Subtype.ext (by simp))
        rw [hp_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))
      | succ n' =>
        rw [(Algebra.Filtration.modulePrincipalSymbol_eq_zero_iff Γ ⟨p, hp⟩).mpr
          (by simp [Algebra.Filtration.modulePrev_succ, Γ]), map_zero]; exact Submodule.zero_mem _
  have hgood : Algebra.Filtration.IsGoodModuleFiltration F Γ :=
    (Algebra.Filtration.isGoodModuleFiltration_iff F Γ).mpr
      ⟨⟨by simp [Γ]⟩, ⟨⟨T, top_unique fun z _ ↦ hall z⟩⟩⟩
  have hspan_le : Ideal.map (associatedGradedOrderEquiv K σ).toRingEquiv.toRingHom
      (Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X (Sum.inr i : σ ⊕ σ))) ≤
      Algebra.Filtration.characteristicRadical F Γ := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]; rintro _ ⟨i, rfl⟩
    change associatedGradedOrderEquiv K σ (MvPolynomial.X (Sum.inr i)) ∈
      Algebra.Filtration.characteristicRadical F Γ
    rw [associatedGradedOrderEquiv_X_inr]; exact symbol_one_mem_characteristicRadical_constTop F _
  let ev0 : MvPolynomial (σ ⊕ σ) K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ 0))
  have hmod : ∀ p : MvPolynomial (σ ⊕ σ) K, p - MvPolynomial.rename Sum.inl (ev0 p) ∈
      Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X (Sum.inr i : σ ⊕ σ)) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c => simp [ev0]
    | add _ _ h₁ h₂ => rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ h₁ h₂
    | mul_X q x hq =>
      rcases x with i | i
      · simp only [map_mul, ev0, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.rename_X]
        rw [show q * MvPolynomial.X (Sum.inl i) - MvPolynomial.rename Sum.inl (ev0 q) *
          MvPolynomial.X (Sum.inl i) =
          (q - MvPolynomial.rename Sum.inl (ev0 q)) * MvPolynomial.X (Sum.inl i) by ring]
        exact Ideal.mul_mem_right _ _ hq
      · simp only [map_mul, ev0, MvPolynomial.aeval_X, Sum.elim_inr, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hchar_eq : Algebra.Filtration.characteristicIdeal F (MvPolynomial σ K) =
      Ideal.map (associatedGradedOrderEquiv K σ).toRingEquiv.toRingHom
        (Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X (Sum.inr i : σ ⊕ σ))) := by
    rw [Algebra.Filtration.characteristicIdeal_eq_characteristicRadical F Γ hgood]
    refine le_antisymm (fun u hu ↦ ?_) hspan_le
    obtain ⟨p, rfl⟩ := (associatedGradedOrderEquiv K σ).surjective u
    refine (Ideal.mem_map_iff_of_surjective
      (associatedGradedOrderEquiv K σ).toRingEquiv.toRingHom
      (associatedGradedOrderEquiv K σ).surjective).mpr ⟨p, ?_, rfl⟩
    have hrem_rad : associatedGradedOrderEquiv K σ (MvPolynomial.rename Sum.inl (ev0 p)) ∈
        Algebra.Filtration.characteristicRadical F Γ := by
      have hsub := hspan_le (Ideal.mem_map_of_mem _ (hmod p))
      rw [RingHom.map_sub] at hsub; simpa using Ideal.sub_mem _ hu hsub
    rcases (Algebra.Filtration.mem_characteristicRadical_iff _ _ _).mp hrem_rad with ⟨N, hN⟩
    have hsym_ev : associatedGradedOrderEquiv K σ (MvPolynomial.rename Sum.inl (ev0 p ^ N)) =
        Algebra.Filtration.symbol F 0
          ⟨ofMvPolynomialX K σ (ev0 p ^ N), ofMvPolynomialX_mem_orderFiltration_zero _⟩ :=
      associatedGradedOrderAlgHom_rename_inl (ev0 p ^ N)
    rw [← map_pow, ← map_pow, hsym_ev] at hN
    have hact := hN (Algebra.Filtration.moduleSymbol Γ 0 ⟨1, Submodule.mem_top⟩)
    rw [Algebra.Filtration.symbol_smul_moduleSymbol] at hact
    have hzero : ofMvPolynomialX K σ (ev0 p ^ N) • (1 : MvPolynomial σ K) = 0 := by
      simpa [Algebra.Filtration.modulePrev_zero] using
        (Algebra.Filtration.moduleSymbol_eq_zero_iff Γ _).mp hact
    rw [ofMvPolynomialX_smul, mul_one] at hzero
    have hev0 : ev0 p = 0 := by
      rcases eq_or_ne N 0 with rfl | hN0; · simp at hzero
      exact (pow_eq_zero_iff hN0).mp hzero
    have hmodp := hmod p; rwa [hev0, map_zero, sub_zero] at hmodp
  rw [hchar_eq, Ideal.map_span, LinearMap.isCoisotropicIdeal_iff_idealBracket_le,
    LinearMap.idealBracket_le_iff]
  let hd := hasCommutatorDegree_orderFiltration K σ
  let B := Algebra.Filtration.semiclassicalBracket hd
  have hB : B.IsPoissonBracket := Algebra.Filtration.isPoissonBracket_semiclassicalBracket hd
  let S : Set (Algebra.Filtration.AssociatedGraded F) :=
    (associatedGradedOrderEquiv K σ).toRingEquiv.toRingHom ''
      Set.range (fun i : σ ↦ MvPolynomial.X (Sum.inr i : σ ⊕ σ))
  have hSS : ∀ s ∈ S, ∀ t ∈ S, B s t ∈ Ideal.span S := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change B (associatedGradedOrderEquiv K σ (MvPolynomial.X (Sum.inr i)))
      (associatedGradedOrderEquiv K σ (MvPolynomial.X (Sum.inr j))) ∈ _
    rw [associatedGradedOrderEquiv_X_inr, associatedGradedOrderEquiv_X_inr]
    change Algebra.Filtration.semiclassicalBracket hd _ _ ∈ _
    rw [Algebra.Filtration.semiclassicalBracket_symbol_of_le _ _ _ (by omega)]
    convert Ideal.zero_mem (Ideal.span S); rw [← map_zero (Algebra.Filtration.symbol F (1 + 1 - 1))]
    exact congrArg (Algebra.Filtration.symbol F (1 + 1 - 1))
      (Subtype.ext (sub_eq_zero.mpr (D_mul_D i j)))
  have hS_right : ∀ s ∈ S, ∀ g ∈ Ideal.span S, B s g ∈ Ideal.span S := fun s hs g hg ↦
    Submodule.span_induction (hx := hg) (p := fun y _ ↦ B s y ∈ Ideal.span S) (hSS s hs) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Ideal.add_mem _ h1 h2) fun d y hy hBy ↦ by
        change B s (d * y) ∈ Ideal.span S; rw [hB.leibniz_right s d y]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ (B s d) hy) (Ideal.mul_mem_left _ d hBy)
  intro f hf g hg
  exact Submodule.span_induction (hx := hf) (p := fun x _ ↦ B x g ∈ Ideal.span S)
    (fun s hs ↦ hS_right s hs g hg) (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_apply]; exact Ideal.add_mem _ h1 h2)
    fun c x hx hBx ↦ by
      change B (c * x) g ∈ Ideal.span S; rw [hB.leibniz_left c x g]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hBx) (Ideal.mul_mem_left _ (B c g) hx)
instance instModuleFiniteWeylCharPTruncatedPoly (p : ℕ) [Fact p.Prime] :
    Module.Finite (WeylAlgebra (ZMod p) (Fin 1)) (CharPTruncatedPoly p) :=
  Module.Finite.of_restrictScalars_finite (ZMod p) _ _
/-- **Positive-characteristic hypothesis-sharpness theorem under standard Lean axioms**. -/
theorem not_isCoisotropicIdeal_characteristicIdeal_charP (p : ℕ) [Fact p.Prime] :
    ¬ LinearMap.IsCoisotropicIdeal
      (Algebra.Filtration.semiclassicalBracket
        (hasCommutatorDegree_bernsteinFiltration (k := ZMod p) (σ := Fin 1)))
      (Algebra.Filtration.characteristicIdeal
        (bernsteinFiltration (ZMod p) (Fin 1)) (CharPTruncatedPoly p)) := by
  intro hcoiso; let F := bernsteinFiltration (ZMod p) (Fin 1)
  have hD := symbol_one_mem_characteristicIdeal_of_moduleFinite_base (M := CharPTruncatedPoly p) F
    ⟨D (ZMod p) 0, D_mem_bernsteinFiltration_one 0⟩
  have hX := symbol_one_mem_characteristicIdeal_of_moduleFinite_base (M := CharPTruncatedPoly p) F
    ⟨X (ZMod p) 0, X_mem_bernsteinFiltration_one 0⟩
  have hbr := (LinearMap.isCoisotropicIdeal_iff_idealBracket_le _ _).mp hcoiso
    (LinearMap.apply_mem_idealBracket _ hD hX)
  rw [Algebra.Filtration.semiclassicalBracket_symbol_of_le _ _ _ (by omega)] at hbr
  have h1_mem : (1 : Algebra.Filtration.AssociatedGraded F) ∈
      Algebra.Filtration.characteristicIdeal F (CharPTruncatedPoly p) := by
    convert hbr using 1; rw [← Algebra.Filtration.symbol_one F]
    exact congrArg (Algebra.Filtration.symbol F 0)
      (Subtype.ext (D_mul_X_sub_X_mul_D_self (R := ZMod p) (0 : Fin 1)).symm)
  obtain ⟨q, hq⟩ :=
    Algebra.Filtration.characteristicVariety_nonempty_of_nontrivial F (CharPTruncatedPoly p)
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal (hq h1_mem) isUnit_one)
end BernsteinAndGabberWitnesses
end WeylAlgebra
