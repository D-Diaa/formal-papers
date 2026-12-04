module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.PerverseSheaves.DecompositionTheorem
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity.Pullback
public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicTopology.Cohomology.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.RingTheory.Spectrum.Prime.Polynomial

/-!
# Analytic Singular Cohomology API and Base Cases for Artin Comparison and Weak Lefschetz

This module provides the analytic singular cohomology API for complex schemes
(`Scheme.AnalytificationSingularCohomology`,
`Scheme.Hom.analytificationSingularCohomologyPullback`), homeomorphism and discrete-coproduct
singular cohomology equivalences, open-cover descent for `SmoothOfRelativeDimension`, and
base-case witnesses (proved under standard Lean axioms) for Artin's Étale–Singular Comparison
Theorem ($X = \emptyset$, $\mathrm{Spec}\,\mathbb{C}$, $\mathrm{Spec}(\mathbb{C} \times
\mathbb{C})$) and the Artin–Grothendieck Affine Weak Lefschetz Theorem ($\mathbb{P}^1_k$ with
one or two closed points). Projective-space smoothness
(`instSmoothOfRelativeDimensionProjectiveSpace`) is reused directly from
`PaperLib.AlgebraicGeometry.Threefold.Basic`.

## Main declarations

* `AlgebraicGeometry.Scheme.AnalytificationSingularCohomology`,
  `AlgebraicGeometry.Scheme.Hom.analytificationSingularCohomologyPullback`,
  `AlgebraicGeometry.Scheme.Hom.analytificationSingularCohomologyPullback_id`,
  `AlgebraicGeometry.Scheme.Hom.analytificationSingularCohomologyPullback_comp`,
  `AlgebraicGeometry.Scheme.instIsEmptyAnalytificationOfIsEmpty`,
  `AlgebraicGeometry.Scheme.instSubsingletonAnalytificationSingularCohomologyOfIsEmpty`,
  `AlgebraicGeometry.Scheme.analytificationSingularCohomologyZeroSpecComplexLinearEquiv`,
  `AlgebraicGeometry.Scheme.finrank_analytificationSingularCohomology_zero_spec_complex`,
  `AlgebraicGeometry.subsingleton_lTensor_algClosed_iff`,
  `AlgebraicGeometry.singularCohomologyZeroSigmaPUnitLinearEquiv`,
  `AlgebraicGeometry.singularCohomologyLinearEquivOfHomeomorph`
* `AlgebraicGeometry.instOverEmpty`,
  `AlgebraicGeometry.artinComparisonEmptyLinearEquiv`,
  `AlgebraicGeometry.artin_comparison_base_case_empty`,
  `AlgebraicGeometry.artinComparisonSpecComplexZeroLinearEquiv`,
  `AlgebraicGeometry.artin_comparison_base_case_spec_complex_zero`,
  `AlgebraicGeometry.ellAdicCohomologyAlgClosedZeroSpecProdFieldLinearEquiv`,
  `AlgebraicGeometry.finrank_ellAdicCohomologyAlgClosed_zero_spec_prod_field`,
  `AlgebraicGeometry.artinComparisonSpecComplexProdZeroLinearEquiv`,
  `AlgebraicGeometry.artin_comparison_base_case_spec_complex_prod_zero`
* `AlgebraicGeometry.smoothOfRelativeDimension_of_openCover`,
  `AlgebraicGeometry.finrank_ellAdicCohomologyAlgClosed_zero_projectiveSpace`,
  `AlgebraicGeometry.weak_lefschetz_base_case_projectiveLine_point`,
  `AlgebraicGeometry.projectiveLineTwoPointsImmersion`,
  `AlgebraicGeometry.projectiveLineTwoPointsImmersion_comp_over`,
  `AlgebraicGeometry.instIsClosedImmersionProjectiveLineTwoPointsImmersion`,
  `AlgebraicGeometry.weak_lefschetz_base_case_projectiveLine_twoPoints`
-/

public section

open CategoryTheory Limits Opposite
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry

/-! ### 1. Analytic singular cohomology API and faithfully-flat base change -/

section AnalyticSingularCohomology

/-- Singular cohomology $H^n(X^{\mathrm{an}}; K)$ of the complex analytification
`X.Analytification ℂ` of a `ℂ`-scheme `X`, with coefficients in a field `K`. -/
noncomputable abbrev Scheme.AnalytificationSingularCohomology (X : Scheme.{0})
    [Scheme.Over X (Spec (.of ℂ))] (K : Type 0) [Field K] (n : ℕ) : ModuleCat.{0} K :=
  (TopCat.of (X.Analytification ℂ)).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) n

/-- Contravariant pullback $f^* : H^n(Y^{\mathrm{an}}; K) \to H^n(X^{\mathrm{an}}; K)$ on
analytic singular cohomology induced by a `Spec ℂ`-morphism `f : X ⟶ Y`. -/
noncomputable abbrev Scheme.Hom.analytificationSingularCohomologyPullback {X Y : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))] (K : Type 0) [Field K] (n : ℕ) :
    Y.AnalytificationSingularCohomology K n ⟶ X.AnalytificationSingularCohomology K n :=
  TopCat.singularCohomologyMap (TopCat.ofHom f.analytificationContinuousMap) n

/-- Pullback on analytic singular cohomology along the identity morphism is the identity. -/
theorem Scheme.Hom.analytificationSingularCohomologyPullback_id (X : Scheme.{0})
    [Scheme.Over X (Spec (.of ℂ))] (K : Type 0) [Field K] (n : ℕ) :
    Scheme.Hom.analytificationSingularCohomologyPullback (𝟙 X) K n =
      𝟙 (X.AnalytificationSingularCohomology K n) := by
  dsimp only [Scheme.Hom.analytificationSingularCohomologyPullback]
  rw [show TopCat.ofHom (Scheme.Hom.analytificationContinuousMap (K := ℂ) (𝟙 X)) =
      𝟙 (TopCat.of (X.Analytification ℂ)) by ext p; simp, TopCat.singularCohomologyMap_id]

/-- Contravariant functoriality of `analytificationSingularCohomologyPullback` under composition. -/
theorem Scheme.Hom.analytificationSingularCohomologyPullback_comp {X Y Z : Scheme.{0}}
    [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    [Scheme.Hom.IsOver g (Spec (.of ℂ))] (K : Type 0) [Field K] (n : ℕ) :
    (f ≫ g).analytificationSingularCohomologyPullback K n =
      g.analytificationSingularCohomologyPullback K n ≫
        f.analytificationSingularCohomologyPullback K n := by
  dsimp only [Scheme.Hom.analytificationSingularCohomologyPullback]
  rw [show TopCat.ofHom ((f ≫ g).analytificationContinuousMap (K := ℂ)) =
      TopCat.ofHom (f.analytificationContinuousMap (K := ℂ)) ≫
        TopCat.ofHom (g.analytificationContinuousMap (K := ℂ)) by ext p; simp,
    TopCat.singularCohomologyMap_comp]

/-- The analytification of an empty `ℂ`-scheme is empty. -/
instance Scheme.instIsEmptyAnalytificationOfIsEmpty (X : Scheme.{0})
    [Scheme.Over X (Spec (.of ℂ))] [IsEmpty X] : IsEmpty (X.Analytification ℂ) :=
  ⟨fun p ↦ isEmptyElim p.toScheme⟩

/-- Analytic singular cohomology vanishes on any empty `ℂ`-scheme in every degree `n`. -/
scoped instance Scheme.instSubsingletonAnalytificationSingularCohomologyOfIsEmpty (X : Scheme.{0})
    [Scheme.Over X (Spec (.of ℂ))] [IsEmpty X] (K : Type 0) [Field K] (n : ℕ) :
    Subsingleton (X.AnalytificationSingularCohomology K n) := by
  have hz : IsZero (X.AnalytificationSingularCohomology K n) :=
    TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of K K) K (ModuleCat.of K K)
      (TopCat.of (X.Analytification ℂ)) n
  exact subsingleton_of_forall_eq 0 fun x ↦ by
    simpa using ConcreteCategory.congr_hom (hz.eq_zero_of_src (𝟙 _)) x

private noncomputable def endSelfLinearEquiv (K : Type 0) [Field K] :
    (ModuleCat.of K K ⟶ ModuleCat.of K K) ≃ₗ[K] K where
  toFun f := f.hom 1
  invFun c := ModuleCat.ofHom (c • LinearMap.id)
  left_inv f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simpa [smul_eq_mul, mul_comm] using (f.hom.map_smul x (1 : K)).symm
  right_inv c := mul_one c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Degree-`0` analytic singular cohomology of `Spec (.of ℂ)` is canonically `K`-linearly
isomorphic to `K`. -/
noncomputable def Scheme.analytificationSingularCohomologyZeroSpecComplexLinearEquiv
    (K : Type 0) [Field K] :
    (Spec (.of ℂ)).AnalytificationSingularCohomology K 0 ≃ₗ[K] K :=
  (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of K K) K (ModuleCat.of K K)
    (TopCat.of ((Spec (.of ℂ)).Analytification ℂ))).toLinearEquiv.trans (endSelfLinearEquiv K)

/-- Degree-`0` analytic singular cohomology of `Spec (.of ℂ)` has `K`-dimension `1`. -/
theorem Scheme.finrank_analytificationSingularCohomology_zero_spec_complex
    (K : Type 0) [Field K] :
    Module.finrank K ((Spec (.of ℂ)).AnalytificationSingularCohomology K 0) = 1 := by
  rw [(Scheme.analytificationSingularCohomologyZeroSpecComplexLinearEquiv K).finrank_eq,
    Module.finrank_self]

/-- Base change `ℚ → AlgebraicClosure ℚ_[ℓ]` preserves and reflects `Subsingleton`. -/
theorem subsingleton_lTensor_algClosed_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Subsingleton (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ] V) ↔ Subsingleton V := by
  let z : V →ₗ[ℚ] PUnit.{1} := 0
  refine Iff.trans
    ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _, fun h ↦ ⟨fun _ _ ↦ h (Subsingleton.elim _ _)⟩⟩
    ((Module.FaithfullyFlat.lTensor_injective_iff_injective ℚ (AlgebraicClosure ℚ_[ℓ]) z).trans
      ⟨fun h ↦ ⟨fun _ _ ↦ h (Subsingleton.elim _ _)⟩, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩)

/-- Degree-`0` singular cohomology of a discrete coproduct `Σ _ : ι, PUnit` with coefficients in a
field `K` is `K`-linearly isomorphic to `ι → K`. -/
noncomputable def singularCohomologyZeroSigmaPUnitLinearEquiv (ι : Type 0)
    (K : Type 0) [Field K] :
    (TopCat.of (Σ (_ : ι), PUnit.{1})).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K] (ι → K) :=
  let F : ι → TopCat.{0} := fun _ ↦ TopCat.of PUnit.{1}
  let hlim := TauCeti.isLimitFanSingularCohomology F (ModuleCat.{0} K)
    (ModuleCat.of K K) K (ModuleCat.of K K) 0
  let ePi := (hlim.conePointUniqueUpToIso (limit.isLimit _) ≪≫ ModuleCat.piIsoPi _).toLinearEquiv
  let ePt := (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of K K) K (ModuleCat.of K K)
    (TopCat.of PUnit.{1})).toLinearEquiv.trans (endSelfLinearEquiv K)
  ePi.trans (LinearEquiv.piCongrRight fun _ ↦ ePt)

/-- A homeomorphism `e : X ≃ₜ Y` induces a `K`-linear equivalence on singular cohomology in every
degree `n`. -/
noncomputable def singularCohomologyLinearEquivOfHomeomorph {X Y : Type 0}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (K : Type 0) [Field K] (n : ℕ) :
    (TopCat.of Y).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n ≃ₗ[K]
      (TopCat.of X).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n :=
  let eTop := TopCat.isoOfHomeo e
  Iso.toLinearEquiv
    { hom := TopCat.singularCohomologyMap eTop.hom n,
      inv := TopCat.singularCohomologyMap eTop.inv n,
      hom_inv_id := by rw [← TopCat.singularCohomologyMap_comp, eTop.inv_hom_id,
        TopCat.singularCohomologyMap_id],
      inv_hom_id := by rw [← TopCat.singularCohomologyMap_comp, eTop.hom_inv_id,
        TopCat.singularCohomologyMap_id] }

end AnalyticSingularCohomology

/-! ### 2. Base-case witnesses under standard Lean axioms -/

section BaseCaseWitnesses

/-- Canonical `Scheme.Over` structure on the empty scheme `∅` over any base scheme `S`. -/
noncomputable scoped instance instOverEmpty (S : Scheme.{u}) : Scheme.Over (∅ : Scheme.{u}) S :=
  ⟨emptyIsInitial.to S⟩

/-- Explicit `AlgebraicClosure ℚ_[ℓ]`-linear equivalence between the trivial spaces
`H^n(∅, ℚ̄_ℓ)` and `ℚ̄_ℓ ⊗_ℚ H^n(∅^{an}; ℚ)` for all `n : ℕ`. -/
noncomputable def artinComparisonEmptyLinearEquiv (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (∅ : Scheme.{0}).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ] (∅ : Scheme.{0}).AnalytificationSingularCohomology ℚ n) :=
  have : Subsingleton (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ]
      (∅ : Scheme.{0}).AnalytificationSingularCohomology ℚ n) :=
    (subsingleton_lTensor_algClosed_iff ℓ).mpr
      (Scheme.instSubsingletonAnalytificationSingularCohomologyOfIsEmpty _ ℚ n)
  { toFun := 0, invFun := 0, left_inv _ := Subsingleton.elim _ _,
    right_inv _ := Subsingleton.elim _ _, map_add' _ _ := Subsingleton.elim _ _,
    map_smul' _ _ := Subsingleton.elim _ _ }

/-- **Base Case 1 for Artin comparison (`X = ∅`, all degrees `n`, under standard Lean axioms)**:
`(∅ : Scheme.{0}) ↘ Spec (.of ℂ)` is separated, quasi-compact, and locally of finite type, with
finite-dimensional (zero) singular cohomology and an explicit `AlgebraicClosure ℚ_[ℓ]`-linear
comparison equivalence in every degree `n : ℕ`. -/
theorem artin_comparison_base_case_empty (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    IsSeparated ((∅ : Scheme.{0}) ↘ Spec (.of ℂ)) ∧
    QuasiCompact ((∅ : Scheme.{0}) ↘ Spec (.of ℂ)) ∧
    LocallyOfFiniteType ((∅ : Scheme.{0}) ↘ Spec (.of ℂ)) ∧
    FiniteDimensional ℚ ((∅ : Scheme.{0}).AnalytificationSingularCohomology ℚ n) ∧
    Nonempty ((∅ : Scheme.{0}).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ] (∅ : Scheme.{0}).AnalytificationSingularCohomology ℚ n)) := by
  have : IsClosedImmersion ((∅ : Scheme.{0}) ↘ Spec (.of ℂ)) := inferInstance
  have : IsProper ((∅ : Scheme.{0}) ↘ Spec (.of ℂ)) := inferInstance
  have : Subsingleton ((∅ : Scheme.{0}).AnalytificationSingularCohomology ℚ n) :=
    Scheme.instSubsingletonAnalytificationSingularCohomologyOfIsEmpty _ ℚ n
  exact ⟨inferInstance, inferInstance, inferInstance,
    ⟨⟨∅, by ext v; simp [Subsingleton.elim v 0]⟩⟩, ⟨artinComparisonEmptyLinearEquiv ℓ n⟩⟩

private noncomputable def tensorRidLinearEquiv {R : Type*} [CommRing R] (A : Type*)
    [CommRing A] [Algebra R A] : (A ⊗[R] R) ≃ₗ[A] A where
  toAddEquiv := (TensorProduct.rid R A).toAddEquiv
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change (TensorProduct.rid R A) ((c * a) ⊗ₜ[R] b) = c * (TensorProduct.rid R A) (a ⊗ₜ[R] b)
      simp only [TensorProduct.rid_tmul, Algebra.smul_def]; exact mul_left_comm _ _ _
    | add x y hx hy =>
      change (TensorProduct.rid R A) (c • (x + y)) = c • (TensorProduct.rid R A) (x + y)
      rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy

/-- Explicit `AlgebraicClosure ℚ_[ℓ]`-linear comparison equivalence for `Spec (.of ℂ)` in degree
`0` between `1`-dimensional spaces. -/
noncomputable def artinComparisonSpecComplexZeroLinearEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    (Spec (.of ℂ)).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ] (Spec (.of ℂ)).AnalytificationSingularCohomology ℚ 0) :=
  (Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv ℂ ℓ).trans
    ((tensorRidLinearEquiv (R := ℚ) (AlgebraicClosure ℚ_[ℓ])).symm.trans
      ((Scheme.analytificationSingularCohomologyZeroSpecComplexLinearEquiv ℚ).symm.baseChange
        ℚ (AlgebraicClosure ℚ_[ℓ]) _ _))

/-- **Base Case 2 for Artin comparison (`X = Spec (.of ℂ)` in degree `0`, nontrivial
`1`-dimensional witness under standard Lean axioms)**: `Spec (.of ℂ)` satisfies Artin
comparison unconditionally in degree `0` with `finrank = 1` on both sides. -/
theorem artin_comparison_base_case_spec_complex_zero (ℓ : ℕ) [Fact ℓ.Prime] :
    FiniteDimensional ℚ ((Spec (.of ℂ)).AnalytificationSingularCohomology ℚ 0) ∧
    Module.finrank (AlgebraicClosure ℚ_[ℓ]) ((Spec (.of ℂ)).EllAdicCohomologyAlgClosed ℓ 0) = 1 ∧
    Module.finrank ℚ ((Spec (.of ℂ)).AnalytificationSingularCohomology ℚ 0) = 1 ∧
    Nonempty ((Spec (.of ℂ)).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ] (Spec (.of ℂ)).AnalytificationSingularCohomology ℚ 0)) := by
  refine ⟨(Scheme.analytificationSingularCohomologyZeroSpecComplexLinearEquiv ℚ
      ).symm.finiteDimensional, ?_,
    Scheme.finrank_analytificationSingularCohomology_zero_spec_complex ℚ,
    ⟨artinComparisonSpecComplexZeroLinearEquiv ℓ⟩⟩
  rw [(Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv ℂ ℓ).finrank_eq,
    Module.finrank_self]

/-! #### Two-point spectrum `Spec (.of (k × k))` helpers under standard Lean axioms -/

private noncomputable def specProdFieldHomeomorphBool (k : Type u) [Field k] :
    (Spec (.of (k × k)) : Type u) ≃ₜ Bool :=
  PrimeSpectrum.primeSpectrumProdHomeo.trans
    ⟨⟨Sum.elim (fun _ ↦ true) (fun _ ↦ false),
      fun b ↦ bif b then Sum.inl (IsLocalRing.closedPoint k)
        else Sum.inr (IsLocalRing.closedPoint k),
      fun x ↦ by cases x <;> simp [Subsingleton.elim _ (IsLocalRing.closedPoint k)],
      fun b ↦ by cases b <;> rfl⟩,
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩

private noncomputable def piBoolLinearEquiv (S : Type*) [CommRing S] : (Bool → S) ≃ₗ[S] (S × S) :=
  { toFun := fun f ↦ (f false, f true), invFun := fun p b ↦ bif b then p.2 else p.1,
    left_inv := fun _ ↦ funext fun b ↦ by cases b <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def baseChangePiBoolEquiv {R : Type*} [CommRing R] (A : Type*)
    [CommRing A] [Algebra R A] : (A ⊗[R] (Bool → R)) ≃ₗ[A] (Bool → A) :=
  let eRid := tensorRidLinearEquiv (R := R) A
  ((piBoolLinearEquiv R).baseChange R A _ _).trans
    ((TensorProduct.prodRight R A A R R).trans
      ((eRid.prodCongr eRid).trans (piBoolLinearEquiv A).symm))

/-- Explicit `AlgebraicClosure ℚ_[ℓ]`-linear equivalence identifying degree-`0` $\ell$-adic
cohomology of `Spec (.of (k × k))` with `Bool → AlgebraicClosure ℚ_[ℓ]`. -/
noncomputable def ellAdicCohomologyAlgClosedZeroSpecProdFieldLinearEquiv (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    (Spec (.of (k × k))).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (Bool → AlgebraicClosure ℚ_[ℓ]) :=
  let h := specProdFieldHomeomorphBool k
  let eCont : C(Spec (.of (k × k)), ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] (Bool → ℤ_[ℓ]) :=
    { toFun := fun g b ↦ g (h.symm b),
      invFun := fun f ↦ ⟨fun x ↦ f (h x), continuous_of_discreteTopology.comp h.continuous⟩,
      left_inv := fun _ ↦ ContinuousMap.ext fun _ ↦ by simp,
      right_inv := fun _ ↦ funext fun _ ↦ by simp,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (((Scheme.ellAdicCohomologyZeroLinearEquiv (Spec (.of (k × k))) ℓ).trans eCont).baseChange
    ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) _ _).trans (baseChangePiBoolEquiv (AlgebraicClosure ℚ_[ℓ]))

/-- **Nontrivial dimension witness under standard Lean axioms**: for any field `k` and prime `ℓ`,
$\dim_{\overline{\mathbb{Q}}_\ell} H^0(\mathrm{Spec}(k \times k), \overline{\mathbb{Q}}_\ell)
= 2$. -/
theorem finrank_ellAdicCohomologyAlgClosed_zero_spec_prod_field (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((Spec (.of (k × k))).EllAdicCohomologyAlgClosed ℓ 0) = 2 := by
  rw [(ellAdicCohomologyAlgClosedZeroSpecProdFieldLinearEquiv k ℓ).finrank_eq,
    Module.finrank_pi, Fintype.card_bool]

private noncomputable def analytificationSpecComplexProdHomeomorph :
    (Spec (.of (ℂ × ℂ))).Analytification ℂ ≃ₜ (Σ (_ : Bool), PUnit.{1}) := by
  classical
  let eAlg : (Spec (.of (ℂ × ℂ))).Analytification ℂ ≃ (ℂ × ℂ →ₐ[ℂ] ℂ) :=
    Spec.analytificationEquivAlgHom
  have hcases : ∀ φ : ℂ × ℂ →ₐ[ℂ] ℂ, φ = AlgHom.fst ℂ ℂ ℂ ∨ φ = AlgHom.snd ℂ ℂ ℂ := by
    intro φ
    have hfac : φ ((1 : ℂ), (0 : ℂ)) * (φ ((1 : ℂ), (0 : ℂ)) - 1) = 0 := by
      have hidem : φ ((1 : ℂ), (0 : ℂ)) * φ ((1 : ℂ), (0 : ℂ)) = φ ((1 : ℂ), (0 : ℂ)) := by
        rw [← map_mul]; simp
      linear_combination hidem
    rcases mul_eq_zero.mp hfac with h0 | h1
    · right; ext ⟨a, b⟩
      rw [show (a, b) = algebraMap ℂ (ℂ × ℂ) b + (a - b) • ((1 : ℂ), (0 : ℂ)) by ext <;> simp,
        map_add, AlgHom.commutes, map_smul, h0, smul_zero, add_zero]; simp
    · left
      have h0' : φ ((0 : ℂ), (1 : ℂ)) = 0 := by
        have hm := congrArg φ (show ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) = 1 by ext <;> simp)
        rw [map_add, map_one, sub_eq_zero.mp h1] at hm; linear_combination hm
      ext ⟨a, b⟩
      rw [show (a, b) = algebraMap ℂ (ℂ × ℂ) a + (b - a) • ((0 : ℂ), (1 : ℂ)) by ext <;> simp,
        map_add, AlgHom.commutes, map_smul, h0', smul_zero, add_zero]; simp
  have hne : AlgHom.fst ℂ ℂ ℂ ≠ AlgHom.snd ℂ ℂ ℂ := fun h ↦
    one_ne_zero (DFunLike.congr_fun h ((1 : ℂ), (0 : ℂ)))
  let eqv : (Spec (.of (ℂ × ℂ))).Analytification ℂ ≃ (Σ (_ : Bool), PUnit.{1}) :=
    ⟨fun p ↦ ⟨decide (eAlg p = AlgHom.fst ℂ ℂ ℂ), PUnit.unit⟩,
      fun x ↦ eAlg.symm (bif x.1 then AlgHom.fst ℂ ℂ ℂ else AlgHom.snd ℂ ℂ ℂ),
      fun p ↦ by
        rcases hcases (eAlg p) with hp | hp
        · simp only [hp, decide_true, Bool.cond_true]; exact eAlg.symm_apply_eq.mpr hp.symm
        · simp only [hp, decide_eq_false hne.symm, Bool.cond_false]
          exact eAlg.symm_apply_eq.mpr hp.symm,
      fun ⟨b, u⟩ ↦ by cases b <;> cases u <;> simp [hne.symm]⟩
  have : Finite ((Spec (.of (ℂ × ℂ))).Analytification ℂ) := Finite.of_equiv _ eqv.symm
  have : T2Space ((Spec (.of (ℂ × ℂ))).Analytification ℂ) :=
    (Spec.isEmbedding_analytificationEquivAlgHom (K := ℂ) (A := ℂ × ℂ)).t2Space
  have : DiscreteTopology ((Spec (.of (ℂ × ℂ))).Analytification ℂ) := inferInstance
  exact ⟨eqv, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

private noncomputable def analytificationSingularCohomologyZeroSpecComplexProdLinearEquiv
    (K : Type 0) [Field K] :
    (Spec (.of (ℂ × ℂ))).AnalytificationSingularCohomology K 0 ≃ₗ[K] (Bool → K) :=
  (singularCohomologyLinearEquivOfHomeomorph
    analytificationSpecComplexProdHomeomorph.symm K 0).trans
    (singularCohomologyZeroSigmaPUnitLinearEquiv Bool K)

/-- Explicit `AlgebraicClosure ℚ_[ℓ]`-linear comparison equivalence for `Spec (.of (ℂ × ℂ))` in
degree `0` between `2`-dimensional spaces. -/
noncomputable def artinComparisonSpecComplexProdZeroLinearEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    (Spec (.of (ℂ × ℂ))).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ] (Spec (.of (ℂ × ℂ))).AnalytificationSingularCohomology ℚ 0) :=
  (ellAdicCohomologyAlgClosedZeroSpecProdFieldLinearEquiv ℂ ℓ).trans
    ((baseChangePiBoolEquiv (AlgebraicClosure ℚ_[ℓ])).symm.trans
      ((analytificationSingularCohomologyZeroSpecComplexProdLinearEquiv ℚ).symm.baseChange
        ℚ (AlgebraicClosure ℚ_[ℓ]) _ _))

/-- **Base Case 3 for Artin comparison (`X = Spec (.of (ℂ × ℂ))` in degree `0`, nontrivial
`2`-dimensional witness under standard Lean axioms)**: `Spec (.of (ℂ × ℂ))` satisfies Artin
comparison unconditionally in degree `0` with `finrank = 2` on both sides. -/
theorem artin_comparison_base_case_spec_complex_prod_zero (ℓ : ℕ) [Fact ℓ.Prime] :
    FiniteDimensional ℚ ((Spec (.of (ℂ × ℂ))).AnalytificationSingularCohomology ℚ 0) ∧
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((Spec (.of (ℂ × ℂ))).EllAdicCohomologyAlgClosed ℓ 0) = 2 ∧
    Module.finrank ℚ ((Spec (.of (ℂ × ℂ))).AnalytificationSingularCohomology ℚ 0) = 2 ∧
    Nonempty ((Spec (.of (ℂ × ℂ))).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (AlgebraicClosure ℚ_[ℓ] ⊗[ℚ]
        (Spec (.of (ℂ × ℂ))).AnalytificationSingularCohomology ℚ 0)) := by
  let e := analytificationSingularCohomologyZeroSpecComplexProdLinearEquiv ℚ
  refine ⟨e.symm.finiteDimensional, finrank_ellAdicCohomologyAlgClosed_zero_spec_prod_field ℂ ℓ,
    by rw [e.finrank_eq, Module.finrank_pi, Fintype.card_bool],
    ⟨artinComparisonSpecComplexProdZeroLinearEquiv ℓ⟩⟩

/-! #### Projective space smoothness, degree-`0` cohomology, and Weak Lefschetz witnesses -/

/-- A scheme morphism `f : X ⟶ Y` is smooth of pure relative dimension `d` if its restriction to
every member of an open cover `𝒰` of `X` is smooth of pure relative dimension `d`. -/
theorem smoothOfRelativeDimension_of_openCover {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ)
    (𝒰 : X.OpenCover) (h𝒰 : ∀ i, SmoothOfRelativeDimension d (𝒰.f i ≫ f)) :
    SmoothOfRelativeDimension d f where
  exists_isStandardSmoothOfRelativeDimension x := by
    let i := 𝒰.idx x
    obtain ⟨y, hy⟩ := 𝒰.covers x
    obtain ⟨U, hU, W, hW, hyW, e, hsm⟩ := (h𝒰 i).exists_isStandardSmoothOfRelativeDimension y
    let V : X.Opens := 𝒰.f i ''ᵁ W
    have e' : V ≤ f ⁻¹ᵁ U := by rintro _ ⟨z, hz, rfl⟩; exact e hz
    refine ⟨U, hU, V, hW.image_of_isOpenImmersion (𝒰.f i), ⟨y, hyW, hy⟩, e', ?_⟩
    have hcomp : f.appLE U V e' ≫ ((𝒰.f i).appIso W).hom = (𝒰.f i ≫ f).appLE U W e := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    rw [show f.appLE U V e' = (𝒰.f i ≫ f).appLE U W e ≫ ((𝒰.f i).appIso W).inv by
      rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).left _
      ((𝒰.f i).appIso W).symm.commRingCatIsoToRingEquiv hsm

private lemma eq_of_continuous_of_irreducibleSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IrreducibleSpace X] [T2Space Y] (f : C(X, Y)) (x y : X) :
    f x = f y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hne
  obtain ⟨z, _, hzU, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ (f ⁻¹' U) (f ⁻¹' V)
    (hU.preimage f.continuous) (hV.preimage f.continuous) ⟨x, trivial, hxU⟩ ⟨y, trivial, hyV⟩
  exact Set.disjoint_left.mp hdisj hzU hzV

private theorem bijective_ellAdicCohomologyPullback_of_section_projectiveSpace
    (k : Type u) [Field k] (d : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (s : Spec (.of k) ⟶ projectiveSpace k d)
    (hs : s ≫ (projectiveSpace k d ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    Function.Bijective (s.ellAdicCohomologyPullback ℓ 0) := by
  have : IsIntegral (projectiveSpace k d) :=
    IsIntegral.of_isIso (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (d + 1)))).hom
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(projectiveSpace k d ↘ Spec (.of k)).ellAdicCohomologyPullback
      ℓ 0 y, ?_⟩⟩
  · apply (Scheme.ellAdicCohomologyZeroLinearEquiv (projectiveSpace k d) ℓ).injective
    apply ContinuousMap.ext; intro z
    have h0 := congrArg (Scheme.ellAdicCohomologyZeroLinearEquiv (Spec (.of k)) ℓ) hxy
    rw [Scheme.Hom.ellAdicCohomologyZeroLinearEquiv_ellAdicCohomologyPullback,
      Scheme.Hom.ellAdicCohomologyZeroLinearEquiv_ellAdicCohomologyPullback] at h0
    have hpt := ContinuousMap.congr_fun h0 (IsLocalRing.closedPoint k)
    exact (eq_of_continuous_of_irreducibleSpace _ z (s (IsLocalRing.closedPoint k))).trans
      (hpt.trans (eq_of_continuous_of_irreducibleSpace _ z (s (IsLocalRing.closedPoint k))).symm)
  · have h1 := LinearMap.congr_fun
      (Scheme.Hom.ellAdicCohomologyPullback_comp s (projectiveSpace k d ↘ Spec (.of k)) ℓ 0) y
    rw [hs, Scheme.Hom.ellAdicCohomologyPullback_id] at h1; exact h1.symm

section ProjectiveSpaceOriginSection

open PaperLib.AlgebraicGeometry (projectiveSpaceOriginSection)
open PaperLib.AlgebraicGeometry (projectiveSpaceOriginSection_comp_over)

/-- **Nontrivial dimension witness under standard Lean axioms**: for any field `k`, `d : ℕ`, and
prime `ℓ`,
$\dim_{\overline{\mathbb{Q}}_\ell} H^0(\mathbb{P}^d_k, \overline{\mathbb{Q}}_\ell) = 1$. -/
theorem finrank_ellAdicCohomologyAlgClosed_zero_projectiveSpace (k : Type u) [Field k] (d : ℕ)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((projectiveSpace k d).EllAdicCohomologyAlgClosed ℓ 0) = 1 := by
  have hbij0 := bijective_ellAdicCohomologyPullback_of_section_projectiveSpace k d ℓ
    (projectiveSpaceOriginSection k d) (projectiveSpaceOriginSection_comp_over k d)
  let eAlg : (projectiveSpace k d).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (Spec (.of k)).EllAdicCohomologyAlgClosed ℓ 0 :=
    (LinearEquiv.ofBijective _ hbij0).baseChange ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) _ _
  rw [eAlg.finrank_eq, (Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv k ℓ).finrank_eq,
    Module.finrank_self]

/-- **Base Case 1 for Weak Lefschetz (`d = 1`, `ℙ¹_k` with one closed point `[1 : 0]`, under
standard Lean axioms)**: `projectiveSpace k 1 ↘ Spec (.of k)` is smooth proper of relative
dimension `1`, `PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k 1` is a closed
immersion, and the pullback on
$H^0(\mathbb{P}^1_k, \overline{\mathbb{Q}}_\ell) \to
 H^0(\mathrm{Spec}\,k, \overline{\mathbb{Q}}_\ell)$ is unconditionally bijective (hence
injective). -/
theorem weak_lefschetz_base_case_projectiveLine_point (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    IsProper (projectiveSpace k 1 ↘ Spec (.of k)) ∧
    SmoothOfRelativeDimension 1 (projectiveSpace k 1 ↘ Spec (.of k)) ∧
    IsClosedImmersion (projectiveSpaceOriginSection k 1) ∧
    Function.Bijective
      ((projectiveSpaceOriginSection k 1).ellAdicCohomologyAlgClosedPullback ℓ 0) ∧
    Function.Injective
      ((projectiveSpaceOriginSection k 1).ellAdicCohomologyAlgClosedPullback ℓ 0) := by
  have : IsClosedImmersion (projectiveSpaceOriginSection k 1) :=
    isClosedImmersion_of_comp_eq_id _ _ (projectiveSpaceOriginSection_comp_over k 1)
  have hbij0 := bijective_ellAdicCohomologyPullback_of_section_projectiveSpace k 1 ℓ
    (projectiveSpaceOriginSection k 1) (projectiveSpaceOriginSection_comp_over k 1)
  have hbij : Function.Bijective
      ((projectiveSpaceOriginSection k 1).ellAdicCohomologyAlgClosedPullback ℓ 0) := by
    rw [Scheme.Hom.ellAdicCohomologyAlgClosedPullback_def]
    exact ((LinearEquiv.ofBijective _ hbij0).baseChange
      ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) _ _).bijective
  exact ⟨inferInstance, inferInstance, inferInstance, hbij, hbij.1⟩

end ProjectiveSpaceOriginSection

/-! #### Two-point closed immersion `Spec (.of (k × k)) ⟶ ℙ¹_k` via `TauCeti.projectiveLine` -/

private noncomputable abbrev projectiveLineIsoProjectiveSpaceOne (k : Type u) [CommRing k] :
    TauCeti.AlgebraicGeometry.projectiveLine k ≅ projectiveSpace k 1 :=
  projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin 2))

private noncomputable def projectiveLineZeroPt (k : Type u) [CommRing k] :
    Spec (.of k) ⟶ projectiveSpace k 1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι k 0 ≫
    (projectiveLineIsoProjectiveSpaceOne k).hom

private noncomputable def projectiveLineInfPt (k : Type u) [CommRing k] :
    Spec (.of k) ⟶ projectiveSpace k 1 :=
  TauCeti.AlgebraicGeometry.projectiveLine.infinitySection k ≫
    (projectiveLineIsoProjectiveSpaceOne k).hom

private lemma projectiveLineZeroPt_over (k : Type u) [CommRing k] :
    projectiveLineZeroPt k ≫ (projectiveSpace k 1 ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  rw [projectiveLineZeroPt, Category.assoc, Category.assoc,
    comp_over (projectiveLineIsoProjectiveSpaceOne k).hom (Spec (.of k)),
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp,
    show (Polynomial.evalRingHom (0 : k)).comp (algebraMap k k[X]) = RingHom.id k from
      RingHom.ext fun c ↦ by simp,
    CommRingCat.ofHom_id, Spec.map_id]

private lemma projectiveLineInfPt_over (k : Type u) [CommRing k] :
    projectiveLineInfPt k ≫ (projectiveSpace k 1 ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  rw [projectiveLineInfPt, Category.assoc,
    comp_over (projectiveLineIsoProjectiveSpaceOne k).hom (Spec (.of k)),
    TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_over]

/-- Morphism embedding the two points `[1 : 0]` and `[0 : 1]` (`Spec (.of (k × k))`) into the
projective line `projectiveSpace k 1` over a commutative ring `k` (a closed immersion when `k` is a
field; see `instIsClosedImmersionProjectiveLineTwoPointsImmersion`), constructed via `coprodSpec`
and the standard charts of `TauCeti.AlgebraicGeometry.projectiveLine`. -/
noncomputable def projectiveLineTwoPointsImmersion (k : Type u) [CommRing k] :
    Spec (.of (k × k)) ⟶ projectiveSpace k 1 :=
  inv (coprodSpec k k) ≫ coprod.desc (projectiveLineZeroPt k) (projectiveLineInfPt k)

private lemma specMap_fst_comp_twoPoints (k : Type u) [CommRing k] :
    Spec.map (CommRingCat.ofHom (RingHom.fst k k)) ≫ projectiveLineTwoPointsImmersion k =
      projectiveLineZeroPt k := by
  rw [projectiveLineTwoPointsImmersion, ← coprodSpec_inl, Category.assoc, IsIso.hom_inv_id_assoc,
    coprod.inl_desc]

private lemma specMap_snd_comp_twoPoints (k : Type u) [CommRing k] :
    Spec.map (CommRingCat.ofHom (RingHom.snd k k)) ≫ projectiveLineTwoPointsImmersion k =
      projectiveLineInfPt k := by
  rw [projectiveLineTwoPointsImmersion, ← coprodSpec_inr, Category.assoc, IsIso.hom_inv_id_assoc,
    coprod.inr_desc]

/-- `projectiveLineTwoPointsImmersion k` is a `Spec (.of k)`-morphism. -/
@[simp]
theorem projectiveLineTwoPointsImmersion_comp_over (k : Type u) [CommRing k] :
    projectiveLineTwoPointsImmersion k ≫ (projectiveSpace k 1 ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (k × k))) := by
  rw [projectiveLineTwoPointsImmersion, Category.assoc, IsIso.inv_comp_eq]
  ext
  · rw [coprod.inl_desc_assoc, projectiveLineZeroPt_over, coprodSpec_inl_assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have h : (RingHom.fst k k).comp (algebraMap k (k × k)) = RingHom.id k :=
      RingHom.ext fun _ ↦ rfl
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  · rw [coprod.inr_desc_assoc, projectiveLineInfPt_over, coprodSpec_inr_assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have h : (RingHom.snd k k).comp (algebraMap k (k × k)) = RingHom.id k :=
      RingHom.ext fun _ ↦ rfl
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

private lemma range_projectiveLineTwoPointsImmersion (k : Type u) [Field k] :
    Set.range (projectiveLineTwoPointsImmersion k).base =
      Set.range (projectiveLineZeroPt k).base ∪ Set.range (projectiveLineInfPt k).base := by
  have heval : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C),
      f ≫ g = h → ∀ y : A, g (f y) = h y := fun {A _ C} f g _ hfg y ↦
    (Scheme.Hom.comp_apply f g y).symm.trans (congrArg (fun φ : A ⟶ C ↦ φ y) hfg)
  ext x; simp only [Set.mem_range, Set.mem_union]; constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨q, rfl⟩ := (coprodSpec k k).homeomorph.surjective P
    obtain ⟨s, rfl⟩ := (coprodMk (Spec (.of k)) (Spec (.of k))).surjective q
    cases s with
    | inl y =>
      left; refine ⟨y, ?_⟩; simp only [Scheme.Hom.homeomorph_apply, coprodMk_inl]
      change _ = projectiveLineTwoPointsImmersion k
        ((coprodSpec k k) ((coprod.inl : Spec (.of k) ⟶ _) y))
      rw [heval _ _ _ (coprodSpec_inl k k) y, heval _ _ _ (specMap_fst_comp_twoPoints k) y]
    | inr y =>
      right; refine ⟨y, ?_⟩; simp only [Scheme.Hom.homeomorph_apply, coprodMk_inr]
      change _ = projectiveLineTwoPointsImmersion k
        ((coprodSpec k k) ((coprod.inr : Spec (.of k) ⟶ _) y))
      rw [heval _ _ _ (coprodSpec_inr k k) y, heval _ _ _ (specMap_snd_comp_twoPoints k) y]
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, heval _ _ _ (specMap_fst_comp_twoPoints k) y⟩
    · exact ⟨_, heval _ _ _ (specMap_snd_comp_twoPoints k) y⟩

/-- Over any field `k`, `projectiveLineTwoPointsImmersion k` is a closed immersion. -/
instance instIsClosedImmersionProjectiveLineTwoPointsImmersion (k : Type u) [Field k] :
    IsClosedImmersion (projectiveLineTwoPointsImmersion k) := by
  have hci0 : IsClosedImmersion (projectiveLineZeroPt k) :=
    isClosedImmersion_of_comp_eq_id _ _ (projectiveLineZeroPt_over k)
  have hci1 : IsClosedImmersion (projectiveLineInfPt k) :=
    isClosedImmersion_of_comp_eq_id _ _ (projectiveLineInfPt_over k)
  rw [projectiveLineTwoPointsImmersion,
    MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
  let f : Spec (.of k) ⨿ Spec (.of k) ⟶ projectiveSpace k 1 :=
    coprod.desc (projectiveLineZeroPt k) (projectiveLineInfPt k)
  let inl : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k) := coprod.inl
  let inr : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k) := coprod.inr
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  have hp_ne : projectiveLineZeroPt k pt ≠ projectiveLineInfPt k pt := fun heq ↦ by
    have hnot : TauCeti.AlgebraicGeometry.projectiveLine.infinitySection k pt ∉
        Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι k 0) := by
      change _ ∈ (Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι k 0))ᶜ
      rw [← TauCeti.AlgebraicGeometry.projectiveLine.range_infinitySection k]; exact ⟨pt, rfl⟩
    exact hnot ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) pt,
      (projectiveLineIsoProjectiveSpaceOne k).hom.homeomorph.injective heq⟩
  have hEq : ∀ {ι : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)}
      {g : Spec (.of k) ⟶ projectiveSpace k 1}, ι ≫ f = g → ∀ y, f (ι y) = g y :=
    fun h y ↦ (Scheme.Hom.comp_apply _ f y).symm.trans
      (congrArg (fun φ : Spec (.of k) ⟶ projectiveSpace k 1 ↦ φ y) h)
  have hEqInl := hEq (coprod.inl_desc (projectiveLineZeroPt k) (projectiveLineInfPt k))
  have hEqInr := hEq (coprod.inr_desc (projectiveLineZeroPt k) (projectiveLineInfPt k))
  have hinj : Function.Injective f.base := fun a b hab ↦ by
    obtain ⟨sa, rfl⟩ := (coprodMk (Spec (.of k)) (Spec (.of k))).surjective a
    obtain ⟨sb, rfl⟩ := (coprodMk (Spec (.of k)) (Spec (.of k))).surjective b
    cases sa with
    | inl xa => cases sb with
      | inl xb => rw [Subsingleton.elim xa xb]
      | inr xb =>
        rw [coprodMk_inl, coprodMk_inr] at hab; change f (inl xa) = f (inr xb) at hab
        rw [hEqInl, hEqInr, Subsingleton.elim xa pt, Subsingleton.elim xb pt] at hab
        exact absurd hab hp_ne
    | inr xa => cases sb with
      | inl xb =>
        rw [coprodMk_inr, coprodMk_inl] at hab; change f (inr xa) = f (inl xb) at hab
        rw [hEqInr, hEqInl, Subsingleton.elim xa pt, Subsingleton.elim xb pt] at hab
        exact absurd hab.symm hp_ne
      | inr xb => rw [Subsingleton.elim xa xb]
  have hclosedEmb : Topology.IsClosedEmbedding f.base := by
    refine .of_continuous_injective_isClosedMap f.continuous hinj fun s _ ↦ ?_
    have : Finite ((Spec (.of k) ⨿ Spec (.of k) : Scheme.{u})) :=
      Finite.of_equiv (Spec (.of k) ⊕ Spec (.of k)) (coprodMk _ _).toEquiv
    rw [show f.base '' s = ⋃ a ∈ s, {f.base a} by ext x; simp [eq_comm]]
    refine (Set.toFinite s).isClosed_biUnion fun a _ ↦ ?_
    obtain ⟨sa, rfl⟩ := (coprodMk (Spec (.of k)) (Spec (.of k))).surjective a
    have hsing : ∀ (g : Spec (.of k) ⟶ projectiveSpace k 1), IsClosedImmersion g →
        ∀ xa : Spec (.of k), IsClosed ({g xa} : Set (projectiveSpace k 1)) := fun g hg xa ↦ by
      convert hg.isClosedEmbedding.isClosed_range using 1
      ext z; simp only [Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun h ↦ ⟨xa, h.symm⟩, fun ⟨y, hy⟩ ↦ by rw [← hy, Subsingleton.elim y xa]⟩
    cases sa with
    | inl xa => rw [coprodMk_inl]; change IsClosed {f (inl xa)}; rw [hEqInl]; exact hsing _ hci0 xa
    | inr xa => rw [coprodMk_inr]; change IsClosed {f (inr xa)}; rw [hEqInr]; exact hsing _ hci1 xa
  have hstalk_of : ∀ (ι : Spec (.of k) ⟶ Spec (.of k) ⨿ Spec (.of k)) [IsOpenImmersion ι]
      (g : Spec (.of k) ⟶ projectiveSpace k 1), IsClosedImmersion g → ι ≫ f = g →
      ∀ xa : Spec (.of k), Function.Surjective (f.stalkMap (ι xa)) := fun ι _ g hg hιf xa y ↦ by
    have hsurj : Function.Surjective ((ι ≫ f).stalkMap xa) := by
      rw [hιf]; exact hg.stalkMap_surjective xa
    rw [Scheme.Hom.stalkMap_comp] at hsurj
    have hbij : Function.Bijective (ι.stalkMap xa) :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    obtain ⟨z, hz⟩ := hsurj (ι.stalkMap xa y); exact ⟨z, hbij.1 hz⟩
  have hstalk : SurjectiveOnStalks f := ⟨fun a ↦ by
    obtain ⟨sa, rfl⟩ := (coprodMk (Spec (.of k)) (Spec (.of k))).surjective a
    cases sa with
    | inl xa => rw [coprodMk_inl]; exact hstalk_of inl _ hci0 (coprod.inl_desc _ _) xa
    | inr xa => rw [coprodMk_inr]; exact hstalk_of inr _ hci1 (coprod.inr_desc _ _) xa⟩
  exact ⟨hclosedEmb⟩

/-- **Base Case 2 for Weak Lefschetz (`d = 1`, `ℙ¹_k` with two closed points `[1 : 0]` and
`[0 : 1]`, under standard Lean axioms)**: over any field `k` and prime `ℓ`, the geometric
hypotheses of the Artin–Grothendieck affine Weak Lefschetz theorem hold (with explicit affine
open complement $\mathbb{G}_{m, k} = \mathrm{Spec}\,k[X, X^{-1}]$), and the pullback on
$H^0(\mathbb{P}^1_k, \overline{\mathbb{Q}}_\ell) \to
 H^0(\mathrm{Spec}(k \times k), \overline{\mathbb{Q}}_\ell)$ is unconditionally injective. -/
theorem weak_lefschetz_base_case_projectiveLine_twoPoints (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    IsProper (projectiveSpace k 1 ↘ Spec (.of k)) ∧
    SmoothOfRelativeDimension 1 (projectiveSpace k 1 ↘ Spec (.of k)) ∧
    IsClosedImmersion (projectiveLineTwoPointsImmersion k) ∧
    (∃ (U : Scheme.{u}) (j : U ⟶ projectiveSpace k 1),
      IsOpenImmersion j ∧ IsAffine U ∧
      Set.range j.base = (Set.range (projectiveLineTwoPointsImmersion k).base)ᶜ) ∧
    Function.Injective
      ((projectiveLineTwoPointsImmersion k).ellAdicCohomologyAlgClosedPullback ℓ 0) := by
  let jLoc : Spec (.of (Localization.Away (Polynomial.X : k[X]))) ⟶ Spec (.of k[X]) :=
    Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (Polynomial.X : k[X]))))
  have : IsOpenImmersion jLoc := IsOpenImmersion.of_isLocalization (Polynomial.X : k[X])
  let g := TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι k 0 ≫
    (projectiveLineIsoProjectiveSpaceOne k).hom
  let j : Spec (.of (Localization.Away (Polynomial.X : k[X]))) ⟶ projectiveSpace k 1 := jLoc ≫ g
  have hcompl : Set.range j.base = (Set.range (projectiveLineTwoPointsImmersion k).base)ᶜ := by
    rw [range_projectiveLineTwoPointsImmersion, Set.compl_union]
    have hg_range : Set.range g.base = (Set.range (projectiveLineInfPt k).base)ᶜ := by
      have he := (projectiveLineIsoProjectiveSpaceOne k).hom.homeomorph.bijective
      ext x; obtain ⟨y, rfl⟩ := he.2 x; simp only [Scheme.Hom.homeomorph_apply]
      have h1 : (projectiveLineIsoProjectiveSpaceOne k).hom y ∈ Set.range g.base ↔
          y ∈ Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι k 0) :=
        ⟨fun ⟨z, hz⟩ ↦ ⟨z, he.1 hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, congrArg _ hz⟩⟩
      have h2 : (projectiveLineIsoProjectiveSpaceOne k).hom y ∈
            Set.range (projectiveLineInfPt k).base ↔
          y ∈ Set.range (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection k) :=
        ⟨fun ⟨z, hz⟩ ↦ ⟨z, he.1 hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, congrArg _ hz⟩⟩
      rw [Set.mem_compl_iff, h1, h2, TauCeti.AlgebraicGeometry.projectiveLine.range_infinitySection,
        Set.mem_compl_iff, not_not]
    have hloc_range : Set.range jLoc.base =
        (Set.range (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))).base)ᶜ := by
      have h1 : Set.range jLoc.base = {q : PrimeSpectrum k[X] | Polynomial.X ∉ q.asIdeal} :=
        PrimeSpectrum.localization_away_comap_range
          (Localization.Away (Polynomial.X : k[X])) (Polynomial.X : k[X])
      have h2 : Set.range (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))).base =
          {q : PrimeSpectrum k[X] | Polynomial.X ∈ q.asIdeal} :=
        Polynomial.range_comap_evalRingHom_zero k
      rw [h1, h2]; ext q; exact Iff.rfl
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, ← hg_range]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨hnot0, ⟨q, hq⟩⟩ ↦ ?_⟩
    · subst hw; refine ⟨fun ⟨z, hz⟩ ↦ ?_, ⟨jLoc w, rfl⟩⟩
      have hmem : jLoc w ∈ Set.range jLoc.base := ⟨w, rfl⟩
      rw [hloc_range] at hmem; exact hmem ⟨z, g.isOpenEmbedding.injective hz⟩
    · subst hq
      obtain ⟨w, rfl⟩ : q ∈ Set.range jLoc.base := by
        rw [hloc_range]; rintro ⟨z, rfl⟩; exact hnot0 ⟨z, rfl⟩
      exact ⟨w, rfl⟩
  refine ⟨inferInstance, inferInstance, inferInstance,
    ⟨Spec (.of (Localization.Away (Polynomial.X : k[X]))), j, inferInstance, inferInstance,
      hcompl⟩, ?_⟩
  have hcomp : ((Spec.map (CommRingCat.ofHom (RingHom.fst k k))).ellAdicCohomologyAlgClosedPullback
        ℓ 0).comp ((projectiveLineTwoPointsImmersion k).ellAdicCohomologyAlgClosedPullback ℓ 0) =
      (projectiveLineZeroPt k).ellAdicCohomologyAlgClosedPullback ℓ 0 := by
    rw [← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp, specMap_fst_comp_twoPoints]
  have hinj0 : Function.Injective
      ((projectiveLineZeroPt k).ellAdicCohomologyAlgClosedPullback ℓ 0) := by
    rw [Scheme.Hom.ellAdicCohomologyAlgClosedPullback_def]
    exact ((LinearEquiv.ofBijective _
      (bijective_ellAdicCohomologyPullback_of_section_projectiveSpace k 1 ℓ
        (projectiveLineZeroPt k) (projectiveLineZeroPt_over k))).baseChange
      ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) _ _).injective
  rw [← hcomp] at hinj0; exact Function.Injective.of_comp hinj0

end BaseCaseWitnesses

end AlgebraicGeometry
