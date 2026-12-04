module

public import PaperLib.AlgebraicGeometry.Analytification.Morphism
public import PaperLib.AlgebraicGeometry.PerverseSheaves.DeligneMixedHodge
public import PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism
public import TauCeti.Topology.PureDimension

/-!
# Pure Hodge Classes, Fiber Hodge Loci, and Pure Algebraic Codimension

This module develops the foundational theory of pure `(p, p)`-Hodge classes, fiberwise cohomology
restriction, properness and smoothness of scheme-theoretic fibers, and Hodge loci on complex
algebraic schemes under standard Lean axioms.

## Main declarations

* **Pure Hodge classes (`PaperLib.AlgebraicGeometry.Scheme.IsPureIntegralHodgeClass`,
  `PaperLib.AlgebraicGeometry.Scheme.IsPureRationalHodgeClass`)**: under standard Lean axioms,
  integral and rational `(p, p)`-Hodge classes in `H^{2p}(X^{an}; ℤ)` and
  `ℚ ⊗[ℤ] H^{2p}(X^{an}; ℤ)` for an arbitrary pure weight-`2p` Hodge structure `hs`, including
  single-step Hodge-filtration characterizations and `ℤ`- and `ℚ`-module closure.
* **Fiber restriction, fiber properties, and Hodge loci
  (`PaperLib.AlgebraicGeometry.fiberAnalytificationMap`,
  `PaperLib.AlgebraicGeometry.restrictSectionToFiber`,
  `PaperLib.AlgebraicGeometry.pureHodgeLocusOn`, `PaperLib.AlgebraicGeometry.Scheme.isProper_fiber`,
  `PaperLib.AlgebraicGeometry.Scheme.smooth_fiber`)**: under standard Lean axioms, restriction of
  rational singular cohomology sections over a base subset `U ⊆ S^{an}` to each scheme-theoretic
  fiber `π⁻¹(t)` of a `Spec ℂ`-morphism `π : Y ⟶ S`, stability of properness and smoothness on
  fibers, and `ℚ`-linear stability identities for `pureHodgeLocusOn`.
* **Pure algebraic codimension (`PaperLib.AlgebraicGeometry.HasPureAlgebraicCodimension`,
  `PaperLib.AlgebraicGeometry.HasLocalPureAlgebraicCodimension`,
  `PaperLib.AlgebraicGeometry.IsLocallyAlgebraicAnalyticSubset`)**: under standard Lean axioms,
  realization of analytic subsets locally or globally by finite-type `ℂ`-schemes immersed into `S`
  of pure dimension `M - c`.

## References

* E. H. Cattani, P. Deligne, and A. G. Kaplan, *On the locus of Hodge classes*,
  J. Amer. Math. Soc. (1995), DOI: 10.1090/s0894-0347-1995-1273413-2.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry II*, Cambridge University Press, 2003,
  DOI: 10.1017/cbo9780511615177.
* J. A. Carlson, S. J. Müller-Stach, and C. A. M. Peters, *Period Mappings and Period Domains*,
  Cambridge University Press, 2017, DOI: 10.1017/9781316995846.
* B. Bakker, B. Klingler, and J. Tsimerman, *Tame topology of arithmetic quotients and
  algebraicity of Hodge loci*, J. Amer. Math. Soc. (2020), DOI: 10.1090/jams/952.
-/

public section

namespace PaperLib

open CategoryTheory Opposite TopologicalSpace Topology
open _root_.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry

/-! ### 1. Pure Hodge classes under standard Lean axioms -/

section PureHodgeClasses

/-- An integral cohomology class `α ∈ H^{2p}(X^{an}; ℤ)` is a **pure integral `(p, p)`-Hodge
class** with respect to a weight-`2p` pure Hodge structure `hs` if it lies in
`TauCeti.Hodge.integralHodgeClasses _ hs p`. -/
noncomputable def Scheme.IsPureIntegralHodgeClass (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : Scheme.analytificationIntegralCohomology X (2 * p)) : Prop :=
  α ∈ TauCeti.Hodge.integralHodgeClasses
    (Scheme.analytificationIsBaseChangeC X (2 * p)) hs (p : ℤ)

/-- Definitional unfolding of `Scheme.IsPureIntegralHodgeClass`. -/
theorem Scheme.isPureIntegralHodgeClass_def (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : Scheme.analytificationIntegralCohomology X (2 * p)) :
    Scheme.IsPureIntegralHodgeClass X hs α =
      (α ∈ TauCeti.Hodge.integralHodgeClasses
        (Scheme.analytificationIsBaseChangeC X (2 * p)) hs (p : ℤ)) := by
  rfl

/-- Membership equivalence for `Scheme.IsPureIntegralHodgeClass`. -/
@[grind =]
theorem Scheme.isPureIntegralHodgeClass_iff (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : Scheme.analytificationIntegralCohomology X (2 * p)) :
    Scheme.IsPureIntegralHodgeClass X hs α ↔
      α ∈ TauCeti.Hodge.integralHodgeClasses
        (Scheme.analytificationIsBaseChangeC X (2 * p)) hs (p : ℤ) := by
  exact Iff.rfl

/-- Single-step Hodge-filtration criterion: `α` is a pure integral `(p, p)`-Hodge class if and
only if its complexification `1 ⊗ₜ α` lies in `hs.F p`. -/
theorem Scheme.isPureIntegralHodgeClass_iff_mem_F (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : Scheme.analytificationIntegralCohomology X (2 * p)) :
    Scheme.IsPureIntegralHodgeClass X hs α ↔
      Scheme.analytificationCohomologyToComplex X (2 * p) α ∈ hs.F p :=
  TauCeti.Hodge.mem_integralHodgeClasses_iff_mem_F _ hs α (by push_cast; rfl)

/-- The zero class is a pure integral `(p, p)`-Hodge class. -/
theorem Scheme.isPureIntegralHodgeClass_zero (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ)) :
    Scheme.IsPureIntegralHodgeClass X hs 0 :=
  Submodule.zero_mem _

section PureIntegralOps

variable {X : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
variable {hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
  ((2 * p : ℕ) : ℤ)}

/-- Pure integral `(p, p)`-Hodge classes are closed under addition. -/
theorem Scheme.isPureIntegralHodgeClass_add
    {α β : Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureIntegralHodgeClass X hs α)
    (hβ : Scheme.IsPureIntegralHodgeClass X hs β) :
    Scheme.IsPureIntegralHodgeClass X hs (α + β) :=
  Submodule.add_mem _ hα hβ

/-- Pure integral `(p, p)`-Hodge classes are closed under negation. -/
theorem Scheme.isPureIntegralHodgeClass_neg
    {α : Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureIntegralHodgeClass X hs α) :
    Scheme.IsPureIntegralHodgeClass X hs (-α) :=
  Submodule.neg_mem _ hα

/-- Pure integral `(p, p)`-Hodge classes are closed under subtraction. -/
theorem Scheme.isPureIntegralHodgeClass_sub
    {α β : Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureIntegralHodgeClass X hs α)
    (hβ : Scheme.IsPureIntegralHodgeClass X hs β) :
    Scheme.IsPureIntegralHodgeClass X hs (α - β) :=
  Submodule.sub_mem _ hα hβ

/-- Pure integral `(p, p)`-Hodge classes are closed under `ℤ`-scalar multiplication. -/
theorem Scheme.isPureIntegralHodgeClass_zsmul (n : ℤ)
    {α : Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureIntegralHodgeClass X hs α) :
    Scheme.IsPureIntegralHodgeClass X hs (n • α) :=
  Submodule.smul_mem _ n hα

end PureIntegralOps

/-- A rational cohomology class `α ∈ ℚ ⊗[ℤ] H^{2p}(X^{an}; ℤ)` is a **pure rational
`(p, p)`-Hodge class** with respect to a weight-`2p` pure Hodge structure `hs` if it lies in
`TauCeti.Hodge.rationalHodgeClasses _ _ hs p`. -/
noncomputable def Scheme.IsPureRationalHodgeClass (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)) : Prop :=
  α ∈ TauCeti.Hodge.rationalHodgeClasses
    (Scheme.analytificationIsBaseChangeQ X (2 * p))
    (Scheme.analytificationIsBaseChangeC X (2 * p)) hs (p : ℤ)

/-- Definitional unfolding of `Scheme.IsPureRationalHodgeClass`. -/
theorem Scheme.isPureRationalHodgeClass_def (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)) :
    Scheme.IsPureRationalHodgeClass X hs α =
      (α ∈ TauCeti.Hodge.rationalHodgeClasses
        (Scheme.analytificationIsBaseChangeQ X (2 * p))
        (Scheme.analytificationIsBaseChangeC X (2 * p)) hs (p : ℤ)) := by
  rfl

/-- Membership equivalence for `Scheme.IsPureRationalHodgeClass`. -/
@[grind =]
theorem Scheme.isPureRationalHodgeClass_iff (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)) :
    Scheme.IsPureRationalHodgeClass X hs α ↔
      α ∈ TauCeti.Hodge.rationalHodgeClasses
        (Scheme.analytificationIsBaseChangeQ X (2 * p))
        (Scheme.analytificationIsBaseChangeC X (2 * p)) hs (p : ℤ) := by
  exact Iff.rfl

/-- Single-step Hodge-filtration criterion: `α` is a pure rational `(p, p)`-Hodge class if and
only if its image under `rationalToComplexMap` lies in `hs.F p`. -/
theorem Scheme.isPureRationalHodgeClass_iff_mem_F (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)) :
    Scheme.IsPureRationalHodgeClass X hs α ↔
      TauCeti.Hodge.rationalToComplexMap
        (Scheme.analytificationIsBaseChangeQ X (2 * p))
        (Scheme.analytificationCohomologyToComplex X (2 * p)) α ∈ hs.F p :=
  TauCeti.Hodge.mem_rationalHodgeClasses_iff_mem_F _ _ hs α (by push_cast; rfl)

/-- Rationalizing an integral cohomology class preserves `(p, p)`-Hodge class membership. -/
theorem Scheme.isPureRationalHodgeClass_toRat_iff (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ))
    (α : Scheme.analytificationIntegralCohomology X (2 * p)) :
    Scheme.IsPureRationalHodgeClass X hs (Scheme.analytificationCohomologyToRat X (2 * p) α) ↔
      Scheme.IsPureIntegralHodgeClass X hs α := by
  rw [Scheme.isPureRationalHodgeClass_iff, TauCeti.Hodge.mem_rationalHodgeClasses_iff,
    TauCeti.Hodge.rationalToComplexMap_apply_ι, Scheme.isPureIntegralHodgeClass_iff,
    TauCeti.Hodge.mem_integralHodgeClasses_iff]

/-- The zero class is a pure rational `(p, p)`-Hodge class. -/
theorem Scheme.isPureRationalHodgeClass_zero (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
    (hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ)) :
    Scheme.IsPureRationalHodgeClass X hs 0 :=
  Submodule.zero_mem _

section PureRationalOps

variable {X : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] {p : ℕ}
variable {hs : TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
  ((2 * p : ℕ) : ℤ)}

/-- Every pure integral `(p, p)`-Hodge class maps to a pure rational `(p, p)`-Hodge class under
`Scheme.analytificationCohomologyToRat`. -/
theorem Scheme.IsPureIntegralHodgeClass.toRat
    {α : Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureIntegralHodgeClass X hs α) :
    Scheme.IsPureRationalHodgeClass X hs (Scheme.analytificationCohomologyToRat X (2 * p) α) :=
  (Scheme.isPureRationalHodgeClass_toRat_iff X hs α).mpr hα

/-- Pure rational `(p, p)`-Hodge classes are closed under addition. -/
theorem Scheme.isPureRationalHodgeClass_add
    {α β : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureRationalHodgeClass X hs α)
    (hβ : Scheme.IsPureRationalHodgeClass X hs β) :
    Scheme.IsPureRationalHodgeClass X hs (α + β) :=
  Submodule.add_mem _ hα hβ

/-- Pure rational `(p, p)`-Hodge classes are closed under negation. -/
theorem Scheme.isPureRationalHodgeClass_neg
    {α : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureRationalHodgeClass X hs α) :
    Scheme.IsPureRationalHodgeClass X hs (-α) :=
  Submodule.neg_mem _ hα

/-- Pure rational `(p, p)`-Hodge classes are closed under subtraction. -/
theorem Scheme.isPureRationalHodgeClass_sub
    {α β : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureRationalHodgeClass X hs α)
    (hβ : Scheme.IsPureRationalHodgeClass X hs β) :
    Scheme.IsPureRationalHodgeClass X hs (α - β) :=
  Submodule.sub_mem _ hα hβ

/-- Pure rational `(p, p)`-Hodge classes are closed under `ℚ`-scalar multiplication. -/
theorem Scheme.isPureRationalHodgeClass_smul (q : ℚ)
    {α : ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)}
    (hα : Scheme.IsPureRationalHodgeClass X hs α) :
    Scheme.IsPureRationalHodgeClass X hs (q • α) :=
  Submodule.smul_mem _ q hα

end PureRationalOps

end PureHodgeClasses

/-! ### 2. Fiberwise restriction, fiber properties, and Hodge loci -/

section FiberAndHodgeLocus

/-- Every complex point `t : S.Analytification ℂ` defines a morphism `t.hom : Spec ℂ ⟶ S` over
`Spec ℂ`. -/
theorem Scheme.Analytification.isOver_hom {S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (t : S.Analytification ℂ) : t.hom.IsOver (Spec (.of ℂ)) where
  comp_over := by
    rw [t.over]
    simp [specOverSpec_over]

/-- Integral singular cohomology in degree `m` on the preimage `π⁻¹(U)` for `U ⊆ S^{an}`,
packaged as an `@[expose] def` so its canonical `ℤ`-module instance is `AddCommGroup.toIntModule`
with no `ModuleCat.isModule` diamond against `TensorProduct`. -/
@[expose] noncomputable def FiberPreimageIntCohomology {Y S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (π : Y ⟶ S) [π.IsOver (Spec (.of ℂ))]
    (U : Set (S.Analytification ℂ)) (m : ℕ) : Type 0 :=
  (TopCat.of
    { y : Y.Analytification ℂ //
      π.analytificationContinuousMap (K := ℂ) y ∈ U }).singularCohomology
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m

/-- Definitional unfolding of `FiberPreimageIntCohomology`. -/
theorem FiberPreimageIntCohomology_def {Y S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (π : Y ⟶ S) [π.IsOver (Spec (.of ℂ))]
    (U : Set (S.Analytification ℂ)) (m : ℕ) :
    FiberPreimageIntCohomology π U m =
      (TopCat.of
        { y : Y.Analytification ℂ //
          π.analytificationContinuousMap (K := ℂ) y ∈ U }).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m := rfl

/-- Canonical `AddCommGroup` structure on `FiberPreimageIntCohomology π U m`. -/
noncomputable instance instAddCommGroupFiberPreimageIntCohomology {Y S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (π : Y ⟶ S) [π.IsOver (Spec (.of ℂ))]
    (U : Set (S.Analytification ℂ)) (m : ℕ) :
    AddCommGroup (FiberPreimageIntCohomology π U m) :=
  inferInstanceAs <| AddCommGroup <|
    (TopCat.of
      { y : Y.Analytification ℂ //
        π.analytificationContinuousMap (K := ℂ) y ∈ U }).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m

/-- Rational singular cohomology in degree `m` on the preimage `π⁻¹(U)` for `U ⊆ S^{an}`. -/
noncomputable abbrev FiberPreimageRatCohomology {Y S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (π : Y ⟶ S) [π.IsOver (Spec (.of ℂ))]
    (U : Set (S.Analytification ℂ)) (m : ℕ) : Type 0 :=
  ℚ ⊗[ℤ] FiberPreimageIntCohomology π U m

section FiberMaps

variable {Y S : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
variable [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
variable (π : Y ⟶ S) [π.IsOver (Spec (.of ℂ))]

/-- Canonical inclusion of the complex analytification of the fiber `π⁻¹(t) = Limits.pullback π
t.hom` into `Y.Analytification ℂ`. -/
noncomputable def fiberAnalytificationMap (t : S.Analytification ℂ) :
    (Limits.pullback π t.hom).Analytification ℂ → Y.Analytification ℂ :=
  have : t.hom.IsOver (Spec (.of ℂ)) := Scheme.Analytification.isOver_hom t
  (Limits.pullback.fst π t.hom).analytificationMap (K := ℂ)

/-- Definitional unfolding of `fiberAnalytificationMap`. -/
theorem fiberAnalytificationMap_def (t : S.Analytification ℂ) :
    fiberAnalytificationMap π t =
      (have : t.hom.IsOver (Spec (.of ℂ)) := Scheme.Analytification.isOver_hom t
       (Limits.pullback.fst π t.hom).analytificationMap (K := ℂ)) := by
  rfl

/-- Underlying scheme morphism of `fiberAnalytificationMap π t y`. -/
@[simp]
theorem fiberAnalytificationMap_hom (t : S.Analytification ℂ)
    (y : (Limits.pullback π t.hom).Analytification ℂ) :
    (fiberAnalytificationMap π t y).hom = y.hom ≫ Limits.pullback.fst π t.hom := by
  have : t.hom.IsOver (Spec (.of ℂ)) := Scheme.Analytification.isOver_hom t
  exact _root_.AlgebraicGeometry.Scheme.Hom.analytificationMap_hom _ y

/-- `fiberAnalytificationMap π t` is continuous. -/
@[continuity, fun_prop]
theorem continuous_fiberAnalytificationMap (t : S.Analytification ℂ) :
    Continuous (fiberAnalytificationMap π t) := by
  have : t.hom.IsOver (Spec (.of ℂ)) := Scheme.Analytification.isOver_hom t
  exact (Limits.pullback.fst π t.hom).continuous_analytificationMap

/-- Every point of the fiber `(Limits.pullback π t.hom).Analytification ℂ` projects to `t` under
`π.analytificationContinuousMap (K := ℂ)`. -/
theorem analytificationContinuousMap_fiberAnalytificationMap (t : S.Analytification ℂ)
    (y : (Limits.pullback π t.hom).Analytification ℂ) :
    π.analytificationContinuousMap (K := ℂ) (fiberAnalytificationMap π t y) = t := by
  apply _root_.AlgebraicGeometry.Scheme.Analytification.ext
  rw [_root_.AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap_apply,
    _root_.AlgebraicGeometry.Scheme.Hom.analytificationMap_hom, fiberAnalytificationMap_hom,
    Category.assoc, Limits.pullback.condition, ← Category.assoc]
  have hpt :
      ((Limits.pullback.snd π t.hom).analytificationMap (K := ℂ) y).hom =
        𝟙 (Spec (.of ℂ)) := by
    rw [Subsingleton.elim ((Limits.pullback.snd π t.hom).analytificationMap (K := ℂ) y) default]
    rfl
  rw [← _root_.AlgebraicGeometry.Scheme.Hom.analytificationMap_hom, hpt, Category.id_comp]

/-- Every point of the fiber `(Limits.pullback π t.hom).Analytification ℂ` projects to `t` under
`π.analytificationMap`. -/
@[simp]
theorem analytificationMap_fiberAnalytificationMap (t : S.Analytification ℂ)
    (y : (Limits.pullback π t.hom).Analytification ℂ) :
    π.analytificationMap (fiberAnalytificationMap π t y) = t := by
  simpa [_root_.AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap_apply] using
    analytificationContinuousMap_fiberAnalytificationMap π t y

/-- Continuous inclusion of the analytification of `Limits.pullback π t.hom` into `π⁻¹(U)` for
`t ∈ U`. -/
noncomputable def fiberAnalytificationToPreimage {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) :
    C((Limits.pullback π t.hom).Analytification ℂ,
      { y : Y.Analytification ℂ // π.analytificationContinuousMap (K := ℂ) y ∈ U }) :=
  ⟨fun y ↦ ⟨fiberAnalytificationMap π t y,
      (analytificationContinuousMap_fiberAnalytificationMap π t y).symm ▸ ht⟩,
    (continuous_fiberAnalytificationMap π t).subtype_mk _⟩

/-- Definitional unfolding of `fiberAnalytificationToPreimage`. -/
theorem fiberAnalytificationToPreimage_def {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) :
    (fiberAnalytificationToPreimage π t ht :
        (Limits.pullback π t.hom).Analytification ℂ → _) =
      fun y ↦ ⟨fiberAnalytificationMap π t y,
        (analytificationContinuousMap_fiberAnalytificationMap π t y).symm ▸ ht⟩ := by
  rfl

/-- Evaluation of `fiberAnalytificationToPreimage`. -/
theorem fiberAnalytificationToPreimage_apply {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (y : (Limits.pullback π t.hom).Analytification ℂ) :
    (fiberAnalytificationToPreimage π t ht y : Y.Analytification ℂ) =
      fiberAnalytificationMap π t y := by
  rfl

/-- `ℤ`-linear restriction of an integral cohomology section on `π⁻¹(U)` to the fiber `π⁻¹(t)`
for `t ∈ U`, packaged with `AddCommGroup.toIntModule`. -/
noncomputable def restrictSectionToFiberIntLinearMap {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) :
    FiberPreimageIntCohomology π U m →ₗ[ℤ]
      Scheme.analytificationIntegralCohomology (Limits.pullback π t.hom) m :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun c ↦
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (fiberAnalytificationToPreimage π t ht)) m c
      map_zero' := map_zero _
      map_add' := fun a b ↦ map_add _ a b }

/-- Definitional unfolding of `restrictSectionToFiberIntLinearMap`. -/
theorem restrictSectionToFiberIntLinearMap_def {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) :
    restrictSectionToFiberIntLinearMap π t ht m =
      AddMonoidHom.toIntLinearMap
        { toFun := fun c ↦
            TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
              (TopCat.ofHom (fiberAnalytificationToPreimage π t ht)) m c
          map_zero' := map_zero _
          map_add' := fun a b ↦ map_add _ a b } := by
  rfl

/-- Application formula for `restrictSectionToFiberIntLinearMap`. -/
theorem restrictSectionToFiberIntLinearMap_apply {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) (c : FiberPreimageIntCohomology π U m) :
    restrictSectionToFiberIntLinearMap π t ht m c =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (fiberAnalytificationToPreimage π t ht)) m c := by
  rw [restrictSectionToFiberIntLinearMap]
  rfl

/-- `ℚ`-linear restriction of a rational cohomology section on `π⁻¹(U)` to the fiber `π⁻¹(t)`
for `t ∈ U`. -/
noncomputable def restrictSectionToFiberLinearMap {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) :
    FiberPreimageRatCohomology π U m →ₗ[ℚ]
      (ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Limits.pullback π t.hom) m) :=
  LinearMap.baseChange ℚ (restrictSectionToFiberIntLinearMap π t ht m)

/-- Definitional unfolding of `restrictSectionToFiberLinearMap`. -/
theorem restrictSectionToFiberLinearMap_def {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) :
    restrictSectionToFiberLinearMap π t ht m =
      LinearMap.baseChange ℚ (restrictSectionToFiberIntLinearMap π t ht m) := by
  rfl

/-- Evaluation of a rational cohomology section on `π⁻¹(U)` at the fiber `π⁻¹(t)` (`t ∈ U`). -/
noncomputable def restrictSectionToFiber {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ)
    (σ : FiberPreimageRatCohomology π U m) :
    ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology (Limits.pullback π t.hom) m :=
  restrictSectionToFiberLinearMap π t ht m σ

/-- Definitional unfolding of `restrictSectionToFiber`. -/
theorem restrictSectionToFiber_def {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ)
    (σ : FiberPreimageRatCohomology π U m) :
    restrictSectionToFiber π t ht m σ = restrictSectionToFiberLinearMap π t ht m σ := by
  rfl

/-- `restrictSectionToFiber` sends `0` to `0`. -/
@[simp]
theorem restrictSectionToFiber_zero {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) :
    restrictSectionToFiber π t ht m 0 = 0 :=
  map_zero (restrictSectionToFiberLinearMap π t ht m)

/-- `restrictSectionToFiber` preserves addition. -/
@[simp]
theorem restrictSectionToFiber_add {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ)
    (σ₁ σ₂ : FiberPreimageRatCohomology π U m) :
    restrictSectionToFiber π t ht m (σ₁ + σ₂) =
      restrictSectionToFiber π t ht m σ₁ + restrictSectionToFiber π t ht m σ₂ :=
  map_add (restrictSectionToFiberLinearMap π t ht m) σ₁ σ₂

/-- `restrictSectionToFiber` preserves negation. -/
@[simp]
theorem restrictSectionToFiber_neg {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) (σ : FiberPreimageRatCohomology π U m) :
    restrictSectionToFiber π t ht m (-σ) = -restrictSectionToFiber π t ht m σ :=
  map_neg (restrictSectionToFiberLinearMap π t ht m) σ

/-- `restrictSectionToFiber` preserves subtraction. -/
@[simp]
theorem restrictSectionToFiber_sub {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ)
    (σ₁ σ₂ : FiberPreimageRatCohomology π U m) :
    restrictSectionToFiber π t ht m (σ₁ - σ₂) =
      restrictSectionToFiber π t ht m σ₁ - restrictSectionToFiber π t ht m σ₂ :=
  map_sub (restrictSectionToFiberLinearMap π t ht m) σ₁ σ₂

/-- `restrictSectionToFiber` preserves `ℚ`-scalar multiplication. -/
@[simp]
theorem restrictSectionToFiber_smul {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) (q : ℚ)
    (σ : FiberPreimageRatCohomology π U m) :
    restrictSectionToFiber π t ht m (q • σ) = q • restrictSectionToFiber π t ht m σ :=
  map_smul (restrictSectionToFiberLinearMap π t ht m) q σ

/-- Action of `restrictSectionToFiber` on a pure tensor `q ⊗ₜ[ℤ] c`. -/
@[simp]
theorem restrictSectionToFiber_tmul {U : Set (S.Analytification ℂ)}
    (t : S.Analytification ℂ) (ht : t ∈ U) (m : ℕ) (q : ℚ)
    (c : FiberPreimageIntCohomology π U m) :
    restrictSectionToFiber π t ht m (q ⊗ₜ[ℤ] c) =
      q ⊗ₜ[ℤ] restrictSectionToFiberIntLinearMap π t ht m c := by
  rw [restrictSectionToFiber_def, restrictSectionToFiberLinearMap_def, LinearMap.baseChange_tmul]

end FiberMaps

section PureLocus

variable {Y S : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
variable [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
variable (π : Y ⟶ S) [π.IsOver (Spec (.of ℂ))] {p : ℕ}
variable (hs : ∀ t : S.Analytification ℂ,
  TauCeti.Hodge.HodgeStructure
    (Scheme.analytificationIsBaseChangeC (Limits.pullback π t.hom) (2 * p))
    ((2 * p : ℕ) : ℤ))
variable (U : Set (S.Analytification ℂ))

/-- **Hodge locus** `HL(σ) ⊆ U` of a rational cohomology section `σ` on `π⁻¹(U)` with respect to
a fiberwise family `hs` of weight-`2p` pure Hodge structures on the fibers `Limits.pullback π
t.hom`. -/
noncomputable def pureHodgeLocusOn (σ : FiberPreimageRatCohomology π U (2 * p)) :
    Set (S.Analytification ℂ) :=
  { t | ∃ ht : t ∈ U,
    Scheme.IsPureRationalHodgeClass (Limits.pullback π t.hom) (hs t)
      (restrictSectionToFiber π t ht (2 * p) σ) }

/-- Definitional unfolding of `pureHodgeLocusOn`. -/
theorem pureHodgeLocusOn_def (σ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U σ =
      { t | ∃ ht : t ∈ U,
        Scheme.IsPureRationalHodgeClass (Limits.pullback π t.hom) (hs t)
          (restrictSectionToFiber π t ht (2 * p) σ) } := by
  rfl

/-- Membership characterization for `pureHodgeLocusOn`. -/
@[grind =]
theorem mem_pureHodgeLocusOn_iff (σ : FiberPreimageRatCohomology π U (2 * p))
    (t : S.Analytification ℂ) :
    t ∈ pureHodgeLocusOn π hs U σ ↔
      ∃ ht : t ∈ U,
        Scheme.IsPureRationalHodgeClass (Limits.pullback π t.hom) (hs t)
          (restrictSectionToFiber π t ht (2 * p) σ) := by
  exact Iff.rfl

/-- `pureHodgeLocusOn π hs U σ` is contained in `U`. -/
theorem pureHodgeLocusOn_subset (σ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U σ ⊆ U :=
  fun _ ⟨ht, _⟩ ↦ ht

/-- The Hodge locus of the zero section over `U` is all of `U`. -/
@[simp]
theorem pureHodgeLocusOn_zero : pureHodgeLocusOn π hs U 0 = U := by
  ext t
  exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ht ↦ ⟨ht, by
    rw [restrictSectionToFiber_zero]; exact Scheme.isPureRationalHodgeClass_zero _ _⟩⟩

/-- The intersection of `HL(σ₁)` and `HL(σ₂)` is contained in `HL(σ₁ + σ₂)`. -/
theorem pureHodgeLocusOn_inter_subset_add (σ₁ σ₂ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U σ₁ ∩ pureHodgeLocusOn π hs U σ₂ ⊆
      pureHodgeLocusOn π hs U (σ₁ + σ₂) := by
  intro t ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩
  refine ⟨ht, ?_⟩
  rw [restrictSectionToFiber_add]
  exact Scheme.isPureRationalHodgeClass_add h1 h2

/-- Negating a section leaves `pureHodgeLocusOn` invariant. -/
@[simp]
theorem pureHodgeLocusOn_neg (σ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U (-σ) = pureHodgeLocusOn π hs U σ := by
  ext t
  refine ⟨fun ⟨ht, h⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, h⟩ ↦ ⟨ht, ?_⟩⟩
  · have h' := Scheme.isPureRationalHodgeClass_neg h
    rwa [← restrictSectionToFiber_neg, neg_neg] at h'
  · rw [restrictSectionToFiber_neg]
    exact Scheme.isPureRationalHodgeClass_neg h

/-- The intersection of `HL(σ₁)` and `HL(σ₂)` is contained in `HL(σ₁ - σ₂)`. -/
theorem pureHodgeLocusOn_inter_subset_sub (σ₁ σ₂ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U σ₁ ∩ pureHodgeLocusOn π hs U σ₂ ⊆
      pureHodgeLocusOn π hs U (σ₁ - σ₂) := by
  intro t ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩
  refine ⟨ht, ?_⟩
  rw [restrictSectionToFiber_sub]
  exact Scheme.isPureRationalHodgeClass_sub h1 h2

/-- Scaling a section preserves inclusion in `pureHodgeLocusOn`. -/
theorem pureHodgeLocusOn_subset_smul (q : ℚ) (σ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U σ ⊆ pureHodgeLocusOn π hs U (q • σ) := by
  intro t ⟨ht, h⟩
  refine ⟨ht, ?_⟩
  rw [restrictSectionToFiber_smul]
  exact Scheme.isPureRationalHodgeClass_smul q h

/-- Scaling a section by a nonzero rational `q ≠ 0` leaves `pureHodgeLocusOn` invariant. -/
theorem pureHodgeLocusOn_smul_of_ne_zero {q : ℚ} (hq : q ≠ 0)
    (σ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U (q • σ) = pureHodgeLocusOn π hs U σ := by
  refine subset_antisymm ?_ (pureHodgeLocusOn_subset_smul π hs U q σ)
  intro t ⟨ht, h⟩
  refine ⟨ht, ?_⟩
  have h' := Scheme.isPureRationalHodgeClass_smul q⁻¹ h
  rwa [← restrictSectionToFiber_smul, smul_smul, inv_mul_cancel₀ hq, one_smul] at h'

/-- Scaling a section by `0 : ℚ` yields `U`. -/
theorem pureHodgeLocusOn_smul_zero (σ : FiberPreimageRatCohomology π U (2 * p)) :
    pureHodgeLocusOn π hs U ((0 : ℚ) • σ) = U := by
  rw [zero_smul, pureHodgeLocusOn_zero]

/-- For distinct rationals `r₁ ≠ r₂`, `HL(σ₁ + r₁ • σ₂) ∩ HL(σ₁ + r₂ • σ₂) = HL(σ₁) ∩ HL(σ₂)`. -/
theorem pureHodgeLocusOn_inter_linearComb_eq
    (σ₁ σ₂ : FiberPreimageRatCohomology π U (2 * p)) {r₁ r₂ : ℚ} (hr : r₁ ≠ r₂) :
    pureHodgeLocusOn π hs U (σ₁ + r₁ • σ₂) ∩ pureHodgeLocusOn π hs U (σ₁ + r₂ • σ₂) =
      pureHodgeLocusOn π hs U σ₁ ∩ pureHodgeLocusOn π hs U σ₂ := by
  refine subset_antisymm ?_ (fun t ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩)
  · intro t ⟨⟨ht, ha⟩, ⟨_, hb⟩⟩
    have hdiff :
        Scheme.IsPureRationalHodgeClass (Limits.pullback π t.hom) (hs t)
          (restrictSectionToFiber π t ht (2 * p) ((r₁ - r₂) • σ₂)) := by
      rw [show (r₁ - r₂) • σ₂ = (σ₁ + r₁ • σ₂) - (σ₁ + r₂ • σ₂) by rw [sub_smul]; abel,
        restrictSectionToFiber_sub]
      exact Scheme.isPureRationalHodgeClass_sub ha hb
    have h2 :
        Scheme.IsPureRationalHodgeClass (Limits.pullback π t.hom) (hs t)
          (restrictSectionToFiber π t ht (2 * p) σ₂) := by
      have hscaled := Scheme.isPureRationalHodgeClass_smul (r₁ - r₂)⁻¹ hdiff
      rwa [← restrictSectionToFiber_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hr),
        one_smul] at hscaled
    have h1 :
        Scheme.IsPureRationalHodgeClass (Limits.pullback π t.hom) (hs t)
          (restrictSectionToFiber π t ht (2 * p) σ₁) := by
      rw [show σ₁ = (σ₁ + r₁ • σ₂) - r₁ • σ₂ by abel, restrictSectionToFiber_sub,
        restrictSectionToFiber_smul]
      exact Scheme.isPureRationalHodgeClass_sub ha (Scheme.isPureRationalHodgeClass_smul r₁ h2)
    exact ⟨⟨ht, h1⟩, ⟨ht, h2⟩⟩
  · exact pureHodgeLocusOn_inter_subset_add π hs U σ₁ (r₁ • σ₂)
      ⟨h1, pureHodgeLocusOn_subset_smul π hs U r₁ σ₂ h2⟩
  · exact pureHodgeLocusOn_inter_subset_add π hs U σ₁ (r₂ • σ₂)
      ⟨h1, pureHodgeLocusOn_subset_smul π hs U r₂ σ₂ h2⟩

end PureLocus

/-- Membership equivalence for `pureHodgeLocusOn` when `ht : t ∈ U` is already known. -/
theorem mem_pureHodgeLocusOn_iff_of_mem {Y S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    {π : Y ⟶ S} [π.IsOver (Spec (.of ℂ))] {p : ℕ}
    {hs : ∀ t : S.Analytification ℂ,
      TauCeti.Hodge.HodgeStructure
        (Scheme.analytificationIsBaseChangeC (Limits.pullback π t.hom) (2 * p))
        ((2 * p : ℕ) : ℤ)}
    {U : Set (S.Analytification ℂ)} {σ : FiberPreimageRatCohomology π U (2 * p)}
    {t : S.Analytification ℂ} (ht : t ∈ U) :
    t ∈ pureHodgeLocusOn π hs U σ ↔
      Scheme.IsPureRationalHodgeClass (Limits.pullback π t.hom) (hs t)
        (restrictSectionToFiber π t ht (2 * p) σ) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ht, h⟩⟩

section FiberProperties

/-- Fibers of a proper morphism `π : Y ⟶ S` are proper over `Spec ℂ`. -/
theorem Scheme.isProper_fiber {Y S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (π : Y ⟶ S) [IsProper π] (t : S.Analytification ℂ) :
    IsProper ((Limits.pullback π t.hom) ↘ Spec (.of ℂ)) := by
  have hover : (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
    rw [specOverSpec_over]
    exact Spec.map_id _
  change IsProper (Limits.pullback.snd π t.hom ≫ (Spec (.of ℂ) ↘ Spec (.of ℂ)))
  rw [hover, Category.comp_id]
  infer_instance

/-- Fibers of a smooth morphism `π : Y ⟶ S` are smooth over `Spec ℂ`. -/
theorem Scheme.smooth_fiber {Y S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (π : Y ⟶ S) [Smooth π] (t : S.Analytification ℂ) :
    Smooth ((Limits.pullback π t.hom) ↘ Spec (.of ℂ)) := by
  have hover : (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
    rw [specOverSpec_over]
    exact Spec.map_id _
  change Smooth (Limits.pullback.snd π t.hom ≫ (Spec (.of ℂ) ↘ Spec (.of ℂ)))
  rw [hover, Category.comp_id]
  infer_instance

end FiberProperties

end FiberAndHodgeLocus

/-! ### 3. Pure algebraic codimension and local algebraicity -/

section PureAlgebraicCodimension

section CodimDefs

variable (S : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]

/-- A subset `Z ⊆ S.Analytification ℂ` of a complex scheme `S` of pure dimension `M` **has pure
algebraic codimension `c`** if `c ≤ M` and there exist a finite-type `ℂ`-scheme `N` of pure Krull
dimension `M - c` and an immersion `g : N ⟶ S` over `Spec ℂ` whose complex analytification image
equals `Z`. -/
def HasPureAlgebraicCodimension (M c : ℕ) (Z : Set (S.Analytification ℂ)) : Prop :=
  c ≤ M ∧
    ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
      (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
      TauCeti.IsPureDimensional (M - c) N ∧
      Set.range (g.analytificationContinuousMap (K := ℂ)) = Z

/-- Definitional unfolding of `HasPureAlgebraicCodimension`. -/
theorem hasPureAlgebraicCodimension_def (M c : ℕ) (Z : Set (S.Analytification ℂ)) :
    HasPureAlgebraicCodimension S M c Z =
      (c ≤ M ∧
        ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
          (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
          (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
          TauCeti.IsPureDimensional (M - c) N ∧
          Set.range (g.analytificationContinuousMap (K := ℂ)) = Z) := by
  rfl

/-- Characterization equivalence for `HasPureAlgebraicCodimension`. -/
theorem hasPureAlgebraicCodimension_iff (M c : ℕ) (Z : Set (S.Analytification ℂ)) :
    HasPureAlgebraicCodimension S M c Z ↔
      c ≤ M ∧
        ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
          (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
          (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
          TauCeti.IsPureDimensional (M - c) N ∧
          Set.range (g.analytificationContinuousMap (K := ℂ)) = Z := by
  exact Iff.rfl

private theorem isImmersion_from_spec_punit :
    ∃ (g : Spec (.of PUnit) ⟶ S), g.IsOver (Spec (.of ℂ)) ∧ IsImmersion g := by
  let g : Spec (.of PUnit) ⟶ S := specPUnitIsInitial.to S
  have : IsOpenImmersion g := inferInstance
  exact ⟨g, ⟨specPUnitIsInitial.hom_ext _ _⟩, inferInstance⟩

/-- The empty subset `∅` has pure algebraic codimension `c` for every `c ≤ M`. -/
theorem hasPureAlgebraicCodimension_empty {M c : ℕ} (hc : c ≤ M) :
    HasPureAlgebraicCodimension S M c ∅ := by
  obtain ⟨g, hgOver, hgImm⟩ := isImmersion_from_spec_punit S
  have : IsEmpty ((Spec (.of PUnit)).Analytification ℂ) := ⟨fun p ↦ isEmptyElim p.toScheme⟩
  refine ⟨hc, Spec (.of PUnit), inferInstance, inferInstance, inferInstance, g, hgOver, hgImm,
    TauCeti.isPureDimensional_of_isEmpty _ _, ?_⟩
  ext p
  simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun x _ ↦ isEmptyElim x

/-- If `S` itself is finite-type and of pure Krull dimension `M`, then `Set.univ` has pure algebraic
codimension `0`. -/
theorem hasPureAlgebraicCodimension_self_of_isPureDimensional
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [QuasiCompact (S ↘ Spec (.of ℂ))]
    {M : ℕ} (hdim : TauCeti.IsPureDimensional M S) :
    HasPureAlgebraicCodimension S M 0 Set.univ := by
  refine ⟨Nat.zero_le M, S, inferInstance, inferInstance, inferInstance, 𝟙 S, inferInstance,
    inferInstance, by simpa using hdim, ?_⟩
  ext t
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨t, by simp⟩⟩

/-- A subset `Z ⊆ S.Analytification ℂ` **has local pure algebraic codimension `c` on `U`** if
`c ≤ M` and there exist a finite-type `ℂ`-scheme `N` of pure dimension `M - c` and an immersion
`g : N ⟶ S` over `Spec ℂ` whose complex analytification image coincides with `Z` inside `U`. -/
def HasLocalPureAlgebraicCodimension (M c : ℕ) (U Z : Set (S.Analytification ℂ)) : Prop :=
  c ≤ M ∧
    ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
      (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
      TauCeti.IsPureDimensional (M - c) N ∧
      Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ U = Z ∩ U

/-- Definitional unfolding of `HasLocalPureAlgebraicCodimension`. -/
theorem hasLocalPureAlgebraicCodimension_def (M c : ℕ) (U Z : Set (S.Analytification ℂ)) :
    HasLocalPureAlgebraicCodimension S M c U Z =
      (c ≤ M ∧
        ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
          (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
          (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
          TauCeti.IsPureDimensional (M - c) N ∧
          Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ U = Z ∩ U) := by
  rfl

/-- Characterization equivalence for `HasLocalPureAlgebraicCodimension`. -/
theorem hasLocalPureAlgebraicCodimension_iff (M c : ℕ) (U Z : Set (S.Analytification ℂ)) :
    HasLocalPureAlgebraicCodimension S M c U Z ↔
      c ≤ M ∧
        ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
          (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
          (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
          TauCeti.IsPureDimensional (M - c) N ∧
          Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ U = Z ∩ U := by
  exact Iff.rfl

/-- On `Set.univ`, `HasLocalPureAlgebraicCodimension` reduces to `HasPureAlgebraicCodimension`. -/
@[simp]
theorem hasLocalPureAlgebraicCodimension_univ_iff (M c : ℕ) (Z : Set (S.Analytification ℂ)) :
    HasLocalPureAlgebraicCodimension S M c Set.univ Z ↔ HasPureAlgebraicCodimension S M c Z := by
  simp only [hasLocalPureAlgebraicCodimension_iff, hasPureAlgebraicCodimension_iff, Set.inter_univ]

/-- A subset `Z ⊆ U` of `S.Analytification ℂ` is **locally an algebraic analytic subset** if
around every point `t ∈ Z` there is an open neighborhood `V ⊆ U` and an immersion `g : N ⟶ S`
from a finite-type `ℂ`-scheme `N` whose analytification image agrees with `Z` on `V`. -/
def IsLocallyAlgebraicAnalyticSubset (U Z : Set (S.Analytification ℂ)) : Prop :=
  ∀ t ∈ Z, ∃ V : Set (S.Analytification ℂ), IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧
    ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
      (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
      Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ V = Z ∩ V

/-- Definitional unfolding of `IsLocallyAlgebraicAnalyticSubset`. -/
theorem isLocallyAlgebraicAnalyticSubset_def (U Z : Set (S.Analytification ℂ)) :
    IsLocallyAlgebraicAnalyticSubset S U Z =
      (∀ t ∈ Z, ∃ V : Set (S.Analytification ℂ), IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧
        ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
          (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
          (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
          Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ V = Z ∩ V) := by
  rfl

/-- Equivalence characterization for `IsLocallyAlgebraicAnalyticSubset`. -/
theorem isLocallyAlgebraicAnalyticSubset_iff (U Z : Set (S.Analytification ℂ)) :
    IsLocallyAlgebraicAnalyticSubset S U Z ↔
      ∀ t ∈ Z, ∃ V : Set (S.Analytification ℂ), IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧
        ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
          (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
          (g : N ⟶ S) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g),
          Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ V = Z ∩ V := by
  exact Iff.rfl

/-- The empty set is locally an algebraic analytic subset of any `U`. -/
@[simp]
theorem isLocallyAlgebraicAnalyticSubset_empty (U : Set (S.Analytification ℂ)) :
    IsLocallyAlgebraicAnalyticSubset S U ∅ :=
  fun _ ht ↦ False.elim ht

end CodimDefs

/-- Passing from global `HasPureAlgebraicCodimension` to local `HasLocalPureAlgebraicCodimension` on
any set `U`. -/
theorem hasLocalPureAlgebraicCodimension_of_hasPureAlgebraicCodimension {S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))] {M c : ℕ}
    {Z : Set (S.Analytification ℂ)}
    (U : Set (S.Analytification ℂ)) (hZ : HasPureAlgebraicCodimension S M c Z) :
    HasLocalPureAlgebraicCodimension S M c U Z := by
  obtain ⟨hc, N, hO, hLFT, hQC, g, hgO, hgI, hdim, hrange⟩ := hZ
  exact ⟨hc, N, hO, hLFT, hQC, g, hgO, hgI, hdim, by rw [hrange]⟩

/-- If `Z` has local pure algebraic codimension `c` on `U`, it also has local pure algebraic
codimension `c` on any subset `V ⊆ U`. -/
theorem HasLocalPureAlgebraicCodimension.mono_open {S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    {M c : ℕ} {U V Z : Set (S.Analytification ℂ)}
    (hZ : HasLocalPureAlgebraicCodimension S M c U Z) (hVU : V ⊆ U) :
    HasLocalPureAlgebraicCodimension S M c V Z := by
  obtain ⟨hc, N, hO, hLFT, hQC, g, hgO, hgI, hdim, hrange⟩ := hZ
  refine ⟨hc, N, hO, hLFT, hQC, g, hgO, hgI, hdim, ?_⟩
  calc Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ V
    _ = (Set.range (g.analytificationContinuousMap (K := ℂ)) ∩ U) ∩ V := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hVU]
    _ = (Z ∩ U) ∩ V := by rw [hrange]
    _ = Z ∩ V := by rw [Set.inter_assoc, Set.inter_eq_right.mpr hVU]

/-- The empty subset has local pure algebraic codimension `c` on any `U` whenever `c ≤ M`. -/
theorem hasLocalPureAlgebraicCodimension_empty (S : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    {M c : ℕ} (hc : c ≤ M) (U : Set (S.Analytification ℂ)) :
    HasLocalPureAlgebraicCodimension S M c U ∅ :=
  hasLocalPureAlgebraicCodimension_of_hasPureAlgebraicCodimension U
    (hasPureAlgebraicCodimension_empty S hc)

/-- Every subset of pure local algebraic codimension on an open `U` is locally an algebraic
analytic subset of `U`. -/
theorem isLocallyAlgebraicAnalyticSubset_of_hasLocalPureAlgebraicCodimension {S : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))] {M c : ℕ}
    {U Z : Set (S.Analytification ℂ)}
    (hU : IsOpen U) (hZU : Z ⊆ U) (hZ : HasLocalPureAlgebraicCodimension S M c U Z) :
    IsLocallyAlgebraicAnalyticSubset S U Z := by
  obtain ⟨_, N, hO, hLFT, hQC, g, hgO, hgI, _, hrange⟩ := hZ
  intro t ht
  exact ⟨U, hU, hZU ht, Set.Subset.rfl, N, hO, hLFT, hQC, g, hgO, hgI, hrange⟩

end PureAlgebraicCodimension

end AlgebraicGeometry

end PaperLib

end
