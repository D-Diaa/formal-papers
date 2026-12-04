module

public import PaperLib.AlgebraicGeometry.Analytification.Affine
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Geometry.Hodge.Mixed.Basic
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.Homotopy.PuncturedStarConvex
public import TauCeti.Topology.JordanCurve.Basic

import TauCeti.Algebra.Polynomial.Laurent.Smooth
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.Geometry.Hodge.Dimension

/-!
# Analytic Singular Cohomology, Odd-Weight Hodge Parity, and Mixed Hodge Base Cases

This module connects the topological analytification of complex schemes
(`AlgebraicGeometry.Scheme.Analytification`) with singular cohomology (`TopCat.singularCohomology`)
and mixed Hodge structures (`TauCeti.Hodge.MixedHodgeStructure`), establishes the odd-weight
even-dimension theorem for pure Hodge structures under standard Lean axioms, constructs the
integral, rational, and complex analytic singular cohomology base-change models and contravariant
pullbacks for morphisms of `ℂ`-schemes, constructs unconditional mixed Hodge structures on empty
schemes and on `Spec ℂ`, and exhibits `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]` as a smoothness-and-properness
sharpness counterexample showing that properness is strictly required for Hodge purity and odd-Betti
parity.

## Main declarations

* `PaperLib.Hodge.HodgeStructureOn.even_finrank_of_odd`: every pure Hodge structure of odd weight
  on a finite-dimensional complex vector space has even dimension.
* `PaperLib.AlgebraicGeometry.Scheme.analytificationIntegralCohomology`,
  `PaperLib.AlgebraicGeometry.Scheme.analytificationCohomologyToRat`,
  `PaperLib.AlgebraicGeometry.Scheme.analytificationCohomologyToComplex`,
  `PaperLib.AlgebraicGeometry.Scheme.analytificationIsBaseChangeQ`,
  `PaperLib.AlgebraicGeometry.Scheme.analytificationIsBaseChangeC`: singular cohomology lattice and
  rational and complex base-change models of `X.Analytification ℂ`.
* `PaperLib.AlgebraicGeometry.Scheme.Hom.analytificationIntegralCohomologyPullback`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.analytificationRatCohomologyPullback`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.analytificationComplexCohomologyPullback`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.rationalMapToComplex_analytificationRatCohomologyPullback`:
  contravariant pullback maps on integral, rational, and complex analytic singular cohomology.
* `PaperLib.AlgebraicGeometry.deligne_mixedHodge_base_case_empty`,
  `PaperLib.AlgebraicGeometry.deligne_mixedHodge_base_case_spec_complex`: base-case mixed Hodge
  structures for empty `ℂ`-schemes and `Spec ℂ` in every degree.
* `PaperLib.AlgebraicGeometry.puncturedAffineLineAnalytificationHomeomorph`,
  `PaperLib.AlgebraicGeometry.puncturedAffineLineAnalytificationHomotopyEquivSphere`,
  `PaperLib.AlgebraicGeometry.finrank_analytificationCohomology_one_puncturedAffineLine_complex`,
  `PaperLib.AlgebraicGeometry.smooth_puncturedAffineLine_complex`,
  `PaperLib.AlgebraicGeometry.not_isProper_puncturedAffineLine_complex`,
  `PaperLib.AlgebraicGeometry.not_even_finrank_one_puncturedAffineLine_complex`,
  `PaperLib.AlgebraicGeometry.not_exists_pureHodge_one_puncturedAffineLine_complex`: sharpness
  counterexample proving `IsProper` cannot be omitted for Hodge purity or odd-Betti parity.

## References

* P. Deligne, *Théorie de Hodge. II*, Publ. Math. IHÉS 40 (1971), 5–57.
* P. Deligne, *Théorie de Hodge. III*, Publ. Math. IHÉS 44 (1974), 5–77.
* C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 52, Springer-Verlag, Berlin, 2008.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry. I*, Cambridge Studies in Advanced
  Mathematics 76, Cambridge University Press, Cambridge, 2002.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  New York, 1977.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace PaperLib

/-! ### 1. Odd-weight even-dimension theorem for pure Hodge structures -/

section HodgeParity

open TauCeti.Hodge

namespace Hodge.HodgeStructureOn

/-- **Odd-weight even-dimension theorem**: every pure Hodge structure of odd weight on a
finite-dimensional complex vector space has even complex dimension, because Hodge symmetry
`h^{p, n - p} = h^{n - p, p}` pairs distinct bidegrees without fixed points when `n` is odd. -/
theorem even_finrank_of_odd {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ω : Conjugation W} {n : ℤ} (hs : HodgeStructureOn W ω n) (hn : Odd n) :
    Even (Module.finrank ℂ W) := by
  classical
  let S : Finset ℤ := hs.finite_setOf_hodgeNumber_ne_zero.toFinset
  let Slt : Finset ℤ := S.filter (fun p ↦ p < n - p)
  let Sgt : Finset ℤ := S.filter (fun p ↦ n - p < p)
  have hS_union : S = Slt ∪ Sgt := by
    ext p
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p (n - p) with hlt | heq | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exfalso
        obtain ⟨k, rfl⟩ := hn
        omega
      · exact Or.inr ⟨hp, hgt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Sgt, Finset.mem_filter] at hp1 hp2
    omega
  have hsum_gt : ∑ p ∈ Sgt, hs.hodgeNumber p = ∑ p ∈ Slt, hs.hodgeNumber p := by
    refine Finset.sum_nbij (fun p ↦ n - p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨?_, by omega⟩
      rw [← hs.hodgeNumber_symm p]
      exact hp.1
    · intro p _ q _ hpq
      dsimp only at hpq
      omega
    · intro q hq
      refine ⟨n - q, ?_, by dsimp only; omega⟩
      simp only [Sgt, Slt, S, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hq ⊢
      refine ⟨?_, by omega⟩
      rw [← hs.hodgeNumber_symm q]
      exact hq.1
    · intro p _
      exact hs.hodgeNumber_symm p
  have hfinrank : Module.finrank ℂ W = ∑ p ∈ S, hs.hodgeNumber p := by
    rw [← hs.finsum_hodgeNumber_eq_finrank]
    refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
    simpa [S, Function.mem_support] using hp
  rw [hfinrank, hS_union, Finset.sum_union hdisj, hsum_gt]
  exact ⟨∑ p ∈ Slt, hs.hodgeNumber p, rfl⟩

end Hodge.HodgeStructureOn

end HodgeParity

/-! ### 2. Singular cohomology setup and pullback calculus for complex schemes -/

section AlgebraicGeometrySection

open _root_.AlgebraicGeometry

namespace AlgebraicGeometry

section AnalytificationCohomology

/-- Integral singular cohomology `H^m(X^{an}; ℤ)` of the complex analytification of a `ℂ`-scheme
`X`. Defined as a semireducible `@[expose] def` (rather than `abbrev`) so its canonical `ℤ`-module
structure is `AddCommGroup.toIntModule` with no `ModuleCat.isModule` diamond against
`TauCeti.Hodge.MixedHodgeStructure`. -/
@[expose] noncomputable def Scheme.analytificationIntegralCohomology (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) : Type 0 :=
  (TopCat.of (X.Analytification ℂ)).singularCohomology
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m

/-- Definitional expansion of `Scheme.analytificationIntegralCohomology` as the `m`-th integral
singular cohomology of `X.Analytification ℂ`. -/
theorem Scheme.analytificationIntegralCohomology_def (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.analytificationIntegralCohomology X m =
      (TopCat.of (X.Analytification ℂ)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m := rfl

/-- Canonical `AddCommGroup` structure on `Scheme.analytificationIntegralCohomology X m`. -/
noncomputable instance Scheme.instAddCommGroupAnalytificationIntegralCohomology
    (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    AddCommGroup (Scheme.analytificationIntegralCohomology X m) :=
  inferInstanceAs <| AddCommGroup <|
    (TopCat.of (X.Analytification ℂ)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m

/-- Canonical `ℤ`-linear map `H^m(X^{an}; ℤ) →ₗ[ℤ] ℚ ⊗[ℤ] H^m(X^{an}; ℤ)`. -/
@[expose] noncomputable def Scheme.analytificationCohomologyToRat (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.analytificationIntegralCohomology X m →ₗ[ℤ]
      ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m :=
  TensorProduct.mk ℤ ℚ (Scheme.analytificationIntegralCohomology X m) 1

/-- Definitional expansion of `Scheme.analytificationCohomologyToRat` as `TensorProduct.mk` at
`1 : ℚ`. -/
theorem Scheme.analytificationCohomologyToRat_def (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.analytificationCohomologyToRat X m =
      TensorProduct.mk ℤ ℚ (Scheme.analytificationIntegralCohomology X m) 1 := rfl

/-- Evaluating `Scheme.analytificationCohomologyToRat X m` on a class `x` sends it to
`1 ⊗ₜ[ℤ] x`. -/
@[simp]
theorem Scheme.analytificationCohomologyToRat_apply (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ)
    (x : Scheme.analytificationIntegralCohomology X m) :
    Scheme.analytificationCohomologyToRat X m x = (1 : ℚ) ⊗ₜ[ℤ] x := rfl

/-- Canonical `ℤ`-linear map `H^m(X^{an}; ℤ) →ₗ[ℤ] ℂ ⊗[ℤ] H^m(X^{an}; ℤ)`. -/
@[expose] noncomputable def Scheme.analytificationCohomologyToComplex (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.analytificationIntegralCohomology X m →ₗ[ℤ]
      ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m :=
  TensorProduct.mk ℤ ℂ (Scheme.analytificationIntegralCohomology X m) 1

/-- Definitional expansion of `Scheme.analytificationCohomologyToComplex` as `TensorProduct.mk` at
`1 : ℂ`. -/
theorem Scheme.analytificationCohomologyToComplex_def (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.analytificationCohomologyToComplex X m =
      TensorProduct.mk ℤ ℂ (Scheme.analytificationIntegralCohomology X m) 1 := rfl

/-- Evaluating `Scheme.analytificationCohomologyToComplex X m` on a class `x` sends it to
`1 ⊗ₜ[ℤ] x`. -/
@[simp]
theorem Scheme.analytificationCohomologyToComplex_apply (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ)
    (x : Scheme.analytificationIntegralCohomology X m) :
    Scheme.analytificationCohomologyToComplex X m x = (1 : ℂ) ⊗ₜ[ℤ] x := rfl

/-- Base-change witness exhibiting `ℚ ⊗[ℤ] H^m(X^{an}; ℤ)` as the rationalification of
`H^m(X^{an}; ℤ)`. -/
theorem Scheme.analytificationIsBaseChangeQ (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    IsBaseChange ℚ (Scheme.analytificationCohomologyToRat X m) :=
  TensorProduct.isBaseChange ℤ (Scheme.analytificationIntegralCohomology X m) ℚ

/-- Base-change witness exhibiting `ℂ ⊗[ℤ] H^m(X^{an}; ℤ)` as the complexification of
`H^m(X^{an}; ℤ)`. -/
theorem Scheme.analytificationIsBaseChangeC (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    IsBaseChange ℂ (Scheme.analytificationCohomologyToComplex X m) :=
  TensorProduct.isBaseChange ℤ (Scheme.analytificationIntegralCohomology X m) ℂ

/-- Integral pullback map `H^m(Y^{an}; ℤ) →ₗ[ℤ] H^m(X^{an}; ℤ)` induced by a `Spec ℂ`-morphism
`f : X ⟶ Y`, packaged with the canonical `AddCommGroup.toIntModule` structure. -/
noncomputable def Scheme.Hom.analytificationIntegralCohomologyPullback
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ) :
    Scheme.analytificationIntegralCohomology Y m →ₗ[ℤ]
      Scheme.analytificationIntegralCohomology X m :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun y ↦
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom f.analytificationContinuousMap) m y
      map_zero' := map_zero _
      map_add' := fun a b ↦ map_add _ a b }

/-- Action of `Scheme.Hom.analytificationIntegralCohomologyPullback f m` as
`TopCat.singularCohomologyMap` induced by `f.analytificationContinuousMap`. -/
@[simp]
theorem Scheme.Hom.analytificationIntegralCohomologyPullback_apply
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ)
    (y : Scheme.analytificationIntegralCohomology Y m) :
    Scheme.Hom.analytificationIntegralCohomologyPullback f m y =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom f.analytificationContinuousMap) m y := by
  rw [Scheme.Hom.analytificationIntegralCohomologyPullback]
  rfl

/-- Functoriality on identities: the integral analytic cohomology pullback of `𝟙 X` is the
identity linear map. -/
@[simp]
theorem Scheme.Hom.analytificationIntegralCohomologyPullback_id
    (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationIntegralCohomologyPullback (𝟙 X) m = LinearMap.id := by
  ext y
  rw [Scheme.Hom.analytificationIntegralCohomologyPullback_apply, LinearMap.id_apply]
  have hid :
      TopCat.ofHom (_root_.AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap (K := ℂ)
        (𝟙 X)) = 𝟙 (TopCat.of (X.Analytification ℂ)) := by
    ext p
    simp
  rw [hid, TopCat.singularCohomologyMap_id]
  rfl

/-- Contravariant functoriality: the integral analytic cohomology pullback of a composition
`f ≫ g` is the composition of the pullbacks along `f` and `g`. -/
@[simp]
theorem Scheme.Hom.analytificationIntegralCohomologyPullback_comp
    {X Y Z : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Z (Spec (.of ℂ))] (f : X ⟶ Y) (g : Y ⟶ Z)
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver g (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationIntegralCohomologyPullback (f ≫ g) m =
      (Scheme.Hom.analytificationIntegralCohomologyPullback f m).comp
        (Scheme.Hom.analytificationIntegralCohomologyPullback g m) := by
  ext z
  rw [Scheme.Hom.analytificationIntegralCohomologyPullback_apply, LinearMap.comp_apply,
    Scheme.Hom.analytificationIntegralCohomologyPullback_apply,
    Scheme.Hom.analytificationIntegralCohomologyPullback_apply]
  have hcomp : TopCat.ofHom ((f ≫ g).analytificationContinuousMap (K := ℂ)) =
      TopCat.ofHom f.analytificationContinuousMap ≫
        TopCat.ofHom g.analytificationContinuousMap := by
    ext p
    simp
  rw [hcomp, TopCat.singularCohomologyMap_comp]
  rfl

/-- Pullback `ℚ ⊗[ℤ] H^m(Y^{an}; ℤ) →ₗ[ℚ] ℚ ⊗[ℤ] H^m(X^{an}; ℤ)` induced by a `Spec ℂ`-morphism
`f : X ⟶ Y`. -/
noncomputable def Scheme.Hom.analytificationRatCohomologyPullback
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ) :
    (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology Y m) →ₗ[ℚ]
      (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m) :=
  LinearMap.baseChange ℚ (Scheme.Hom.analytificationIntegralCohomologyPullback f m)

/-- Definitional expansion of `Scheme.Hom.analytificationRatCohomologyPullback` as `ℚ`-base change
of the integral cohomology pullback. -/
theorem Scheme.Hom.analytificationRatCohomologyPullback_def
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationRatCohomologyPullback f m =
      LinearMap.baseChange ℚ (Scheme.Hom.analytificationIntegralCohomologyPullback f m) := by
  rw [Scheme.Hom.analytificationRatCohomologyPullback]

/-- Action of the rational analytic cohomology pullback on a pure tensor `q ⊗ₜ[ℤ] y`. -/
@[simp]
theorem Scheme.Hom.analytificationRatCohomologyPullback_tmul
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ)
    (q : ℚ) (y : Scheme.analytificationIntegralCohomology Y m) :
    Scheme.Hom.analytificationRatCohomologyPullback f m (q ⊗ₜ[ℤ] y) =
      q ⊗ₜ[ℤ] Scheme.Hom.analytificationIntegralCohomologyPullback f m y := by
  rw [Scheme.Hom.analytificationRatCohomologyPullback_def, LinearMap.baseChange_tmul]

/-- Functoriality on identities: the rational analytic cohomology pullback of `𝟙 X` is the
identity linear map. -/
@[simp]
theorem Scheme.Hom.analytificationRatCohomologyPullback_id
    (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationRatCohomologyPullback (𝟙 X) m = LinearMap.id := by
  rw [Scheme.Hom.analytificationRatCohomologyPullback_def,
    Scheme.Hom.analytificationIntegralCohomologyPullback_id, LinearMap.baseChange_id]

/-- Contravariant functoriality: the rational analytic cohomology pullback of a composition
`f ≫ g` is the composition of the pullbacks along `f` and `g`. -/
@[simp]
theorem Scheme.Hom.analytificationRatCohomologyPullback_comp
    {X Y Z : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Z (Spec (.of ℂ))] (f : X ⟶ Y) (g : Y ⟶ Z)
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver g (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationRatCohomologyPullback (f ≫ g) m =
      (Scheme.Hom.analytificationRatCohomologyPullback f m).comp
        (Scheme.Hom.analytificationRatCohomologyPullback g m) := by
  rw [Scheme.Hom.analytificationRatCohomologyPullback_def,
    Scheme.Hom.analytificationRatCohomologyPullback_def,
    Scheme.Hom.analytificationRatCohomologyPullback_def,
    Scheme.Hom.analytificationIntegralCohomologyPullback_comp, LinearMap.baseChange_comp]

/-- Pullback `ℂ ⊗[ℤ] H^m(Y^{an}; ℤ) →ₗ[ℂ] ℂ ⊗[ℤ] H^m(X^{an}; ℤ)` induced by a `Spec ℂ`-morphism
`f : X ⟶ Y`. -/
noncomputable def Scheme.Hom.analytificationComplexCohomologyPullback
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ) :
    (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology Y m) →ₗ[ℂ]
      (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m) :=
  LinearMap.baseChange ℂ (Scheme.Hom.analytificationIntegralCohomologyPullback f m)

/-- Definitional expansion of `Scheme.Hom.analytificationComplexCohomologyPullback` as `ℂ`-base
change of the integral cohomology pullback. -/
theorem Scheme.Hom.analytificationComplexCohomologyPullback_def
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationComplexCohomologyPullback f m =
      LinearMap.baseChange ℂ (Scheme.Hom.analytificationIntegralCohomologyPullback f m) := by
  rw [Scheme.Hom.analytificationComplexCohomologyPullback]

/-- Action of the complex analytic cohomology pullback on a pure tensor `c ⊗ₜ[ℤ] y`. -/
@[simp]
theorem Scheme.Hom.analytificationComplexCohomologyPullback_tmul
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ)
    (c : ℂ) (y : Scheme.analytificationIntegralCohomology Y m) :
    Scheme.Hom.analytificationComplexCohomologyPullback f m (c ⊗ₜ[ℤ] y) =
      c ⊗ₜ[ℤ] Scheme.Hom.analytificationIntegralCohomologyPullback f m y := by
  rw [Scheme.Hom.analytificationComplexCohomologyPullback_def, LinearMap.baseChange_tmul]

/-- Functoriality on identities: the complex analytic cohomology pullback of `𝟙 X` is the
identity linear map. -/
@[simp]
theorem Scheme.Hom.analytificationComplexCohomologyPullback_id
    (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationComplexCohomologyPullback (𝟙 X) m = LinearMap.id := by
  rw [Scheme.Hom.analytificationComplexCohomologyPullback_def,
    Scheme.Hom.analytificationIntegralCohomologyPullback_id, LinearMap.baseChange_id]

/-- Contravariant functoriality: the complex analytic cohomology pullback of a composition
`f ≫ g` is the composition of the pullbacks along `f` and `g`. -/
@[simp]
theorem Scheme.Hom.analytificationComplexCohomologyPullback_comp
    {X Y Z : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Z (Spec (.of ℂ))] (f : X ⟶ Y) (g : Y ⟶ Z)
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver g (Spec (.of ℂ))] (m : ℕ) :
    Scheme.Hom.analytificationComplexCohomologyPullback (f ≫ g) m =
      (Scheme.Hom.analytificationComplexCohomologyPullback f m).comp
        (Scheme.Hom.analytificationComplexCohomologyPullback g m) := by
  rw [Scheme.Hom.analytificationComplexCohomologyPullback_def,
    Scheme.Hom.analytificationComplexCohomologyPullback_def,
    Scheme.Hom.analytificationComplexCohomologyPullback_def,
    Scheme.Hom.analytificationIntegralCohomologyPullback_comp, LinearMap.baseChange_comp]

/-- The Hodge-theoretic complexification `TauCeti.Hodge.rationalMapToComplex` of the rational
analytic cohomology pullback agrees with `Scheme.Hom.analytificationComplexCohomologyPullback`. -/
theorem Scheme.Hom.rationalMapToComplex_analytificationRatCohomologyPullback
    {X Y : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (f : X ⟶ Y) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver f (Spec (.of ℂ))] (m : ℕ) :
    TauCeti.Hodge.rationalMapToComplex
        (Scheme.analytificationIsBaseChangeQ Y m) (Scheme.analytificationIsBaseChangeC Y m)
        (Scheme.analytificationIsBaseChangeQ X m) (Scheme.analytificationIsBaseChangeC X m)
        (Scheme.Hom.analytificationRatCohomologyPullback f m) =
      Scheme.Hom.analytificationComplexCohomologyPullback f m := by
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul c y =>
    have hY : c ⊗ₜ[ℤ] y =
        TauCeti.Hodge.rationalToComplexLinearEquiv
          (Scheme.analytificationIsBaseChangeQ Y m) (Scheme.analytificationIsBaseChangeC Y m)
          (c ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] y)) := by
      have h1 := TauCeti.Hodge.rationalToComplexLinearEquiv_one_tmul_ι
        (Scheme.analytificationIsBaseChangeQ Y m) (Scheme.analytificationIsBaseChangeC Y m) y
      rw [Scheme.analytificationCohomologyToRat_apply,
        Scheme.analytificationCohomologyToComplex_apply] at h1
      calc
        c ⊗ₜ[ℤ] y = c • ((1 : ℂ) ⊗ₜ[ℤ] y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = c • TauCeti.Hodge.rationalToComplexLinearEquiv
              (Scheme.analytificationIsBaseChangeQ Y m) (Scheme.analytificationIsBaseChangeC Y m)
              (1 ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] y)) := by rw [h1]
        _ = TauCeti.Hodge.rationalToComplexLinearEquiv
              (Scheme.analytificationIsBaseChangeQ Y m) (Scheme.analytificationIsBaseChangeC Y m)
              (c ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] y)) := by
            rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hX : ∀ x : Scheme.analytificationIntegralCohomology X m,
        TauCeti.Hodge.rationalToComplexLinearEquiv
          (Scheme.analytificationIsBaseChangeQ X m) (Scheme.analytificationIsBaseChangeC X m)
          (c ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] x)) = c ⊗ₜ[ℤ] x := fun x ↦ by
      have h1 := TauCeti.Hodge.rationalToComplexLinearEquiv_one_tmul_ι
        (Scheme.analytificationIsBaseChangeQ X m) (Scheme.analytificationIsBaseChangeC X m) x
      rw [Scheme.analytificationCohomologyToRat_apply,
        Scheme.analytificationCohomologyToComplex_apply] at h1
      calc
        TauCeti.Hodge.rationalToComplexLinearEquiv
            (Scheme.analytificationIsBaseChangeQ X m) (Scheme.analytificationIsBaseChangeC X m)
            (c ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] x))
          = c • TauCeti.Hodge.rationalToComplexLinearEquiv
              (Scheme.analytificationIsBaseChangeQ X m) (Scheme.analytificationIsBaseChangeC X m)
              (1 ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] x)) := by
            rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = c • ((1 : ℂ) ⊗ₜ[ℤ] x) := by rw [h1]
        _ = c ⊗ₜ[ℤ] x := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hY, TauCeti.Hodge.rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
      Scheme.Hom.analytificationRatCohomologyPullback_tmul, hX, ← hY,
      Scheme.Hom.analytificationComplexCohomologyPullback_tmul]

end AnalytificationCohomology

/-! ### 3. Base-case mixed Hodge structure witnesses -/

section BaseCaseWitnesses

private noncomputable def pureZeroHodgeStructure {Vℤ Vℂ : Type*}
    [AddCommGroup Vℤ] [AddCommGroup Vℂ] [Module ℂ Vℂ] [Subsingleton Vℂ]
    {ιℂ : Vℤ →ₗ[ℤ] Vℂ} (hℂ : IsBaseChange ℂ ιℂ) (w : ℤ) :
    TauCeti.Hodge.HodgeStructure hℂ w where
  F _ := ⊥
  F_antitone _ _ _ := le_rfl
  F_top := ⟨0, Subsingleton.elim _ _⟩
  opposed _ := ⟨by simp, by rw [codisjoint_iff]; exact Subsingleton.elim _ _⟩

private lemma subsingleton_tensor_of_subsingleton {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module ℤ M] [Subsingleton M] [Module ℤ R] :
    Subsingleton (R ⊗[ℤ] M) := by
  refine ⟨fun a b ↦ ?_⟩
  have hzero : ∀ t : R ⊗[ℤ] M, t = 0 := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hzero a, hzero b]

/-- **Base case 1 (empty scheme, all degrees)**: any empty `ℂ`-scheme `X` unconditionally has
finite-dimensional (zero) analytic cohomology in every degree `m`, carries a mixed Hodge structure
pure of weight `m` satisfying all Deligne weight bounds, and has even Betti numbers. -/
theorem deligne_mixedHodge_base_case_empty (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] [IsEmpty X] (m : ℕ) :
    FiniteDimensional ℚ (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m) ∧
    (∃ mhs : TauCeti.Hodge.MixedHodgeStructure
        (Scheme.analytificationIsBaseChangeQ X m) (Scheme.analytificationIsBaseChangeC X m),
      mhs.WQ (-1) = ⊥ ∧ mhs.WQ (2 * (m : ℤ)) = ⊤ ∧
      mhs.WQ (m : ℤ) = ⊤ ∧ mhs.WQ ((m : ℤ) - 1) = ⊥) ∧
    Even (Module.finrank ℂ (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m)) := by
  have hempty_an : IsEmpty (X.Analytification ℂ) := ⟨fun p ↦ isEmptyElim p.toScheme⟩
  have hzero := TauCeti.isZero_singularCohomology_of_isEmpty
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of (X.Analytification ℂ)) m
  have hsubZ : Subsingleton (Scheme.analytificationIntegralCohomology X m) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  have hsubQ : Subsingleton (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m) :=
    subsingleton_tensor_of_subsingleton
  have hsubC : Subsingleton (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology X m) :=
    subsingleton_tensor_of_subsingleton
  let hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X m) (m : ℤ) :=
    pureZeroHodgeStructure (Scheme.analytificationIsBaseChangeC X m) (m : ℤ)
  let mhs := TauCeti.Hodge.MixedHodgeStructure.ofPure
    (Scheme.analytificationIsBaseChangeQ X m) (Scheme.analytificationIsBaseChangeC X m) hs
  refine ⟨⟨⟨∅, by ext v; simp [Subsingleton.elim v 0]⟩⟩, ⟨mhs, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [mhs, TauCeti.Hodge.concentratedWeightFiltration_of_lt (by omega : (-1 : ℤ) < (m : ℤ))]
  · simp [mhs, TauCeti.Hodge.concentratedWeightFiltration_of_le (by omega : (m : ℤ) ≤ 2 * (m : ℤ))]
  · simp [mhs]
  · simp [mhs]
  · rw [Module.finrank_zero_of_subsingleton]
    exact Even.zero

private noncomputable def specComplexZeroIntegralEquiv :
    Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0 ≃ₗ[ℤ] ℤ :=
  AddEquiv.toIntLinearEquiv
    (((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (TopCat.of ((Spec (.of ℂ)).Analytification ℂ))).toLinearEquiv.trans
        (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))).toAddEquiv)

private noncomputable def specComplexZeroComplexEquiv :
    (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0) ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.baseChange ℤ ℂ _ _ specComplexZeroIntegralEquiv).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℂ ℂ)

private lemma specComplexZeroComplexEquiv_tmul (c : ℂ)
    (x : Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0) :
    specComplexZeroComplexEquiv (c ⊗ₜ[ℤ] x) = c * (specComplexZeroIntegralEquiv x : ℂ) := by
  simp only [specComplexZeroComplexEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    zsmul_eq_mul, mul_comm]

private lemma specComplexZeroComplexEquiv_conj
    (z : ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0) :
    specComplexZeroComplexEquiv
        ((TauCeti.Hodge.latticeConjugation
          (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) 0)).toEquiv z) =
      (TauCeti.Hodge.latticeConjugation TauCeti.Hodge.isBaseChange_tateLatticeMap).toEquiv
        (specComplexZeroComplexEquiv z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul c x =>
    have hconj1 :
        (TauCeti.Hodge.latticeConjugation
          (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) 0)).toEquiv (c ⊗ₜ[ℤ] x) =
        (starRingEnd ℂ c) ⊗ₜ[ℤ] x := by
      have h1 := TauCeti.Hodge.latticeConj_ι
        (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) 0) x
      rw [Scheme.analytificationCohomologyToComplex_apply] at h1
      calc
        (TauCeti.Hodge.latticeConjugation
            (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) 0)).toEquiv (c ⊗ₜ[ℤ] x)
          = TauCeti.Hodge.latticeConj
              (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) 0)
              (c • ((1 : ℂ) ⊗ₜ[ℤ] x)) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              TauCeti.Hodge.latticeConjugation_toEquiv_apply]
        _ = (starRingEnd ℂ c) • ((1 : ℂ) ⊗ₜ[ℤ] x) := by
            rw [map_smulₛₗ, h1]
        _ = (starRingEnd ℂ c) ⊗ₜ[ℤ] x := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hconj1, specComplexZeroComplexEquiv_tmul, specComplexZeroComplexEquiv_tmul,
      TauCeti.Hodge.latticeConjugation_toEquiv_apply, TauCeti.Hodge.latticeConj_tateLatticeMap,
      map_mul, map_intCast]

/-- **Base case 2 (`Spec ℂ`, all degrees)**: for the point `Spec ℂ`, analytic singular cohomology
is unconditionally finite-dimensional in every degree `m` (dimension `1` for `m = 0` via the
weight-`0` Tate Hodge structure `ℤ(0)`, and `0` for `m ≠ 0`), carries a pure weight-`m` mixed
Hodge structure satisfying all Deligne weight bounds, and has even odd Betti numbers. -/
theorem deligne_mixedHodge_base_case_spec_complex (m : ℕ) :
    FiniteDimensional ℚ (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) m) ∧
    Module.finrank ℂ (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) m) =
      (if m = 0 then 1 else 0) ∧
    (∃ mhs : TauCeti.Hodge.MixedHodgeStructure
        (Scheme.analytificationIsBaseChangeQ (Spec (.of ℂ)) m)
        (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) m),
      mhs.WQ (-1) = ⊥ ∧ mhs.WQ (2 * (m : ℤ)) = ⊤ ∧
      mhs.WQ (m : ℤ) = ⊤ ∧ mhs.WQ ((m : ℤ) - 1) = ⊥) ∧
    (Odd m → Even (Module.finrank ℂ
      (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) m))) := by
  by_cases hm : m = 0
  · subst hm
    let eQ : (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0) ≃ₗ[ℚ] ℚ :=
      (LinearEquiv.baseChange ℤ ℚ _ _ specComplexZeroIntegralEquiv).trans
        (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
    have hfdQ :
        FiniteDimensional ℚ
          (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0) :=
      Module.Finite.equiv eQ.symm
    have hfinC :
        Module.finrank ℂ (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0) =
          1 := by
      rw [specComplexZeroComplexEquiv.finrank_eq, Module.finrank_self]
    let hs0 :
        TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) 0) 0 := by
      simpa only [mul_zero, neg_zero] using
        (TauCeti.Hodge.tate 0).comap specComplexZeroComplexEquiv specComplexZeroComplexEquiv_conj
    let mhs0 := TauCeti.Hodge.MixedHodgeStructure.ofPure
      (Scheme.analytificationIsBaseChangeQ (Spec (.of ℂ)) 0)
      (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) 0) hs0
    refine ⟨hfdQ, by simpa using hfinC, ⟨mhs0, ?_, ?_, ?_, ?_⟩, fun hodd ↦ ?_⟩
    · simp [mhs0]
    · simp [mhs0]
    · simp [mhs0]
    · simp [mhs0]
    · exact absurd hodd (by decide)
  · have hzero := TauCeti.isZero_singularCohomology_point
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of ((Spec (.of ℂ)).Analytification ℂ)) hm
    have hsubZ : Subsingleton (Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) m) :=
      ModuleCat.isZero_iff_subsingleton.mp hzero
    have hsubQ :
        Subsingleton (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) m) :=
      subsingleton_tensor_of_subsingleton
    have hsubC :
        Subsingleton (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) m) :=
      subsingleton_tensor_of_subsingleton
    let hs :
        TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) m)
          (m : ℤ) :=
      pureZeroHodgeStructure (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) m) (m : ℤ)
    let mhs := TauCeti.Hodge.MixedHodgeStructure.ofPure
      (Scheme.analytificationIsBaseChangeQ (Spec (.of ℂ)) m)
      (Scheme.analytificationIsBaseChangeC (Spec (.of ℂ)) m) hs
    refine ⟨⟨⟨∅, by ext v; simp [Subsingleton.elim v 0]⟩⟩, ?_, ⟨mhs, ?_, ?_, ?_, ?_⟩, fun _ ↦ ?_⟩
    · simp [hm, Module.finrank_zero_of_subsingleton]
    · simp [mhs, TauCeti.Hodge.concentratedWeightFiltration_of_lt (by omega : (-1 : ℤ) < (m : ℤ))]
    · simp [mhs,
        TauCeti.Hodge.concentratedWeightFiltration_of_le (by omega : (m : ℤ) ≤ 2 * (m : ℤ))]
    · simp [mhs]
    · simp [mhs]
    · rw [Module.finrank_zero_of_subsingleton]
      exact Even.zero

end BaseCaseWitnesses

/-! ### 4. Hypothesis-sharpness counterexample: `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]` -/

section SharpnessCounterexample

private noncomputable def laurentEvalAlgHom (z : ({(0 : ℂ)}ᶜ : Set ℂ)) :
    LaurentPolynomial ℂ →ₐ[ℂ] ℂ where
  __ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z.1 (Set.mem_compl_singleton_iff.mp z.2))
  commutes' c := by
    change LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (Units.mk0 z.1 (Set.mem_compl_singleton_iff.mp z.2)) (LaurentPolynomial.C c) = c
    simp

private lemma laurentEvalAlgHom_T (z : ({(0 : ℂ)}ᶜ : Set ℂ)) (n : ℤ) :
    laurentEvalAlgHom z (LaurentPolynomial.T n) = z.1 ^ n := by
  change LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (Units.mk0 z.1 (Set.mem_compl_singleton_iff.mp z.2)) (LaurentPolynomial.T n) = _
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

private lemma laurentAlgHom_T_one_ne_zero (φ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    φ (LaurentPolynomial.T 1) ≠ 0 := by
  intro h0
  have h1 : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma laurentAlgHom_T_eq_zpow (φ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (n : ℤ) :
    φ (LaurentPolynomial.T n) = φ (LaurentPolynomial.T 1) ^ n := by
  have hu : φ (LaurentPolynomial.T 1) ≠ 0 := laurentAlgHom_T_one_ne_zero φ
  induction n using Int.induction_on with
  | zero =>
    rw [show (LaurentPolynomial.T 0 : LaurentPolynomial ℂ) = 1 from LaurentPolynomial.T_zero,
      map_one, zpow_zero]
  | succ k ih =>
    have hmul : (LaurentPolynomial.T ((k : ℤ) + 1) : LaurentPolynomial ℂ) =
        LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T 1 :=
      LaurentPolynomial.T_add (k : ℤ) 1
    rw [hmul, map_mul, ih, zpow_add_one₀ hu]
  | pred k ih =>
    have hmul : (LaurentPolynomial.T (-(k : ℤ) - 1) : LaurentPolynomial ℂ) *
        LaurentPolynomial.T 1 = LaurentPolynomial.T (-(k : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
      omega
    have hEq := congrArg φ hmul
    rw [map_mul, ih] at hEq
    calc
      φ (LaurentPolynomial.T (-(k : ℤ) - 1))
        = φ (LaurentPolynomial.T (-(k : ℤ) - 1)) * φ (LaurentPolynomial.T 1) *
            (φ (LaurentPolynomial.T 1))⁻¹ := by rw [mul_inv_cancel_right₀ hu]
      _ = φ (LaurentPolynomial.T 1) ^ (-(k : ℤ)) * (φ (LaurentPolynomial.T 1))⁻¹ := by rw [hEq]
      _ = φ (LaurentPolynomial.T 1) ^ (-(k : ℤ) - 1) := by rw [zpow_sub_one₀ hu]

private noncomputable def puncturedAffineLineEquiv :
    (Spec (.of (LaurentPolynomial ℂ))).Analytification ℂ ≃ ({(0 : ℂ)}ᶜ : Set ℂ) where
  toFun p := ⟨_root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom p (LaurentPolynomial.T 1),
    laurentAlgHom_T_one_ne_zero
      (_root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom p)⟩
  invFun z := _root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom.symm (laurentEvalAlgHom z)
  left_inv p := _root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom.injective <| by
    rw [Equiv.apply_symm_apply]
    refine AlgHom.ext fun P ↦ ?_
    induction P using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | C_mul_T n a =>
      have hC : LaurentPolynomial.C a = algebraMap ℂ (LaurentPolynomial ℂ) a := rfl
      rw [map_mul, map_mul, hC, AlgHom.commutes, AlgHom.commutes, laurentEvalAlgHom_T,
        laurentAlgHom_T_eq_zpow]
  right_inv z := by
    ext
    change _root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom
      (_root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom.symm (laurentEvalAlgHom z))
      (LaurentPolynomial.T 1) = z.1
    rw [Equiv.apply_symm_apply, laurentEvalAlgHom_T, zpow_one]

/-- Canonical homeomorphism between the complex analytification of the multiplicative group
`𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]` and the punctured complex plane `ℂ \ {0}`. -/
noncomputable def puncturedAffineLineAnalytificationHomeomorph :
    (Spec (.of (LaurentPolynomial ℂ))).Analytification ℂ ≃ₜ ({(0 : ℂ)}ᶜ : Set ℂ) where
  toEquiv := puncturedAffineLineEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply (LaurentPolynomial.T 1)).comp
      (_root_.AlgebraicGeometry.Spec.isEmbedding_analytificationEquivAlgHom
        (K := ℂ) (A := LaurentPolynomial ℂ)).continuous
  continuous_invFun := by
    change Continuous fun z : ({(0 : ℂ)}ᶜ : Set ℂ) ↦
      _root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom.symm (laurentEvalAlgHom z)
    rw [(_root_.AlgebraicGeometry.Spec.isEmbedding_analytificationEquivAlgHom
      (K := ℂ) (A := LaurentPolynomial ℂ)).continuous_iff, continuous_pi_iff]
    have hcomp :
        ((fun (p : (Spec (.of (LaurentPolynomial ℂ))).Analytification ℂ)
            (a : LaurentPolynomial ℂ) ↦
              _root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom p a) ∘
          fun z : ({(0 : ℂ)}ᶜ : Set ℂ) ↦
            _root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom.symm
              (laurentEvalAlgHom z)) =
          fun z a ↦ laurentEvalAlgHom z a := by
      ext z a
      exact DFunLike.congr_fun
        (_root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom.apply_symm_apply
          (laurentEvalAlgHom z)) a
    intro P
    rw [hcomp]
    induction P using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | C_mul_T n a =>
      have hfn : (fun z : ({(0 : ℂ)}ᶜ : Set ℂ) ↦
          laurentEvalAlgHom z (LaurentPolynomial.C a * LaurentPolynomial.T n)) =
          fun z ↦ a * (z.1 : ℂ) ^ n := by
        ext z
        have hC : LaurentPolynomial.C a = algebraMap ℂ (LaurentPolynomial ℂ) a := rfl
        rw [map_mul, hC, AlgHom.commutes, laurentEvalAlgHom_T]
        rfl
      rw [hfn]
      exact continuous_const.mul
        (continuous_subtype_val.zpow₀ n fun z ↦ Or.inl (Set.mem_compl_singleton_iff.mp z.2))

/-- Underlying complex coordinate of `puncturedAffineLineAnalytificationHomeomorph p`, given by
evaluating the corresponding `ℂ`-algebra homomorphism at `T`. -/
@[simp]
theorem puncturedAffineLineAnalytificationHomeomorph_apply
    (p : (Spec (.of (LaurentPolynomial ℂ))).Analytification ℂ) :
    (puncturedAffineLineAnalytificationHomeomorph p : ℂ) =
      _root_.AlgebraicGeometry.Spec.analytificationEquivAlgHom p (LaurentPolynomial.T 1) := by
  rw [puncturedAffineLineAnalytificationHomeomorph]
  rfl

/-- The complex analytification of `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]` is homotopy equivalent to the circle
`TopCat.sphere 1`. -/
noncomputable def puncturedAffineLineAnalytificationHomotopyEquivSphere :
    ContinuousMap.HomotopyEquiv
      ((Spec (.of (LaurentPolynomial ℂ))).Analytification ℂ) (TopCat.sphere.{0} 1) :=
  (((puncturedAffineLineAnalytificationHomeomorph.toHomotopyEquiv.trans
      (TauCeti.complSingletonHomotopyEquivSphere (0 : ℂ))).trans
    (TauCeti.sphereCircleHomeomorph (0 : ℂ) one_pos).toHomotopyEquiv).trans
    (Homeomorph.ulift (X := Circle)).symm.toHomotopyEquiv).trans
    TauCeti.sphereOneHomeomorphCircle.symm.toHomotopyEquiv

/-- Definitional expansion of `puncturedAffineLineAnalytificationHomotopyEquivSphere`. -/
theorem puncturedAffineLineAnalytificationHomotopyEquivSphere_def :
    puncturedAffineLineAnalytificationHomotopyEquivSphere =
      (((puncturedAffineLineAnalytificationHomeomorph.toHomotopyEquiv.trans
          (TauCeti.complSingletonHomotopyEquivSphere (0 : ℂ))).trans
        (TauCeti.sphereCircleHomeomorph (0 : ℂ) one_pos).toHomotopyEquiv).trans
        (Homeomorph.ulift (X := Circle)).symm.toHomotopyEquiv).trans
        TauCeti.sphereOneHomeomorphCircle.symm.toHomotopyEquiv := by
  rw [puncturedAffineLineAnalytificationHomotopyEquivSphere]

private noncomputable def puncturedAffineLineOneComplexEquiv :
    (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology
      (Spec (.of (LaurentPolynomial ℂ))) 1) ≃ₗ[ℂ] ℂ :=
  let e := puncturedAffineLineAnalytificationHomotopyEquivSphere
  have _ : IsIso (TopCat.singularCohomologyMap
      (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom e.toFun) 1) :=
    e.isIso_singularCohomologyMap (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1
  let eInt :
      Scheme.analytificationIntegralCohomology (Spec (.of (LaurentPolynomial ℂ))) 1 ≃ₗ[ℤ] ℤ :=
    AddEquiv.toIntLinearEquiv
      (((asIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom e.toFun) 1)).symm.toLinearEquiv.trans
          (TauCeti.singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ ℤ) 0)).toAddEquiv)
  (LinearEquiv.baseChange ℤ ℂ _ _ eInt).trans (TensorProduct.AlgebraTensorModule.rid ℤ ℂ ℂ)

/-- The first analytic Betti number of `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]` equals `1`. -/
theorem finrank_analytificationCohomology_one_puncturedAffineLine_complex :
    Module.finrank ℂ
      (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology
        (Spec (.of (LaurentPolynomial ℂ))) 1) = 1 := by
  rw [puncturedAffineLineOneComplexEquiv.finrank_eq, Module.finrank_self]

/-- The multiplicative group `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]` is smooth over `Spec ℂ`. -/
theorem smooth_puncturedAffineLine_complex :
    Smooth (Spec (.of (LaurentPolynomial ℂ)) ↘ Spec (.of ℂ)) := by
  rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
  simpa only [CommRingCat.hom_ofHom, RingHom.smooth_algebraMap] using
    (inferInstance : Algebra.Smooth ℂ (LaurentPolynomial ℂ))

/-- The multiplicative group `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]` is not proper over `Spec ℂ`. -/
theorem not_isProper_puncturedAffineLine_complex :
    ¬ IsProper (Spec (.of (LaurentPolynomial ℂ)) ↘ Spec (.of ℂ)) := by
  intro hproper
  have hfin : IsFinite (Spec (.of (LaurentPolynomial ℂ)) ↘ Spec (.of ℂ)) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hproper, inferInstance⟩
  rw [specOverSpec_over, IsFinite.SpecMap_iff] at hfin
  have _ : Module.Finite ℂ (LaurentPolynomial ℂ) := by
    simpa only [CommRingCat.hom_ofHom, RingHom.finite_algebraMap] using hfin
  have _ : Module.Finite ℂ (ℤ →₀ ℂ) :=
    Module.Finite.equiv (AddMonoidAlgebra.coeffLinearEquiv ℂ : LaurentPolynomial ℂ ≃ₗ[ℂ] (ℤ →₀ ℂ))
  have hfinZ : Finite ℤ :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℤ ℂ (ℤ →₀ ℂ))
  exact not_finite ℤ

/-- **Sharpness of `IsProper` for odd-Betti parity**: for the smooth, separated, finite-type,
non-proper `ℂ`-scheme `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]`, the first Betti number `b₁ = 1` is not even. -/
theorem not_even_finrank_one_puncturedAffineLine_complex :
    ¬ Even (Module.finrank ℂ
      (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology
        (Spec (.of (LaurentPolynomial ℂ))) 1)) := by
  rw [finrank_analytificationCohomology_one_puncturedAffineLine_complex]
  decide

/-- **Sharpness of `IsProper` for Hodge purity**: no pure weight-`1` Hodge structure can exist on
`ℂ ⊗[ℤ] H¹(𝔾_{m,ℂ}^{an}; ℤ)`, showing that properness cannot be omitted from Hodge purity or
odd-Betti parity statements for smooth complex schemes. -/
theorem not_exists_pureHodge_one_puncturedAffineLine_complex :
    ¬ Nonempty (TauCeti.Hodge.HodgeStructure
      (Scheme.analytificationIsBaseChangeC (Spec (.of (LaurentPolynomial ℂ))) 1) 1) := by
  rintro ⟨hs⟩
  have _ : FiniteDimensional ℂ
      (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology
        (Spec (.of (LaurentPolynomial ℂ))) 1) :=
    Module.Finite.equiv puncturedAffineLineOneComplexEquiv.symm
  have hsOn : TauCeti.Hodge.HodgeStructureOn
      (ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Spec (.of (LaurentPolynomial ℂ))) 1)
      (TauCeti.Hodge.latticeConjugation
        (Scheme.analytificationIsBaseChangeC (Spec (.of (LaurentPolynomial ℂ))) 1)) 1 := hs
  exact not_even_finrank_one_puncturedAffineLine_complex
    (PaperLib.Hodge.HodgeStructureOn.even_finrank_of_odd hsOn odd_one)

end SharpnessCounterexample

end AlgebraicGeometry

end AlgebraicGeometrySection

end PaperLib
