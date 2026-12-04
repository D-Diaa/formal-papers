module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Classification
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ScalarQuotient
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Gluing.Separated
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-!
# Smooth Proper Model `X₁(L)` over `ℤ_{(ℓ)}` and Geometric Integrality in Characteristic `ℓ`

For `4 ≤ L` and a prime `ℓ ∤ L`, this module glues the affine modular curve
`Spec (Y1CoordRing (ZLocAt ℓ) L)` and the smooth infinity chart
`Spec (Y1InfRing (ZLocAt ℓ) ℚ L)` along `y1InfAwayEquiv` to construct the smooth, proper,
integral model `X1Model L ℓ h4 hℓL` over `Spec (ZLocAt ℓ)` together with its finite `j`-line
morphism `x1ToProjLine : X1Model L ℓ h4 hℓL ⟶ projectiveLine (ZLocAt ℓ)`.

Using a direct formal-functions connectedness theorem
(`connectedSpace_fiber_of_isFinite_to_projectiveLine`) built from
`finite_cohomology_of_isFinite_to_projectiveLine` and
`existsUnique_cohomologyMapLinear_eq_of_isAdicComplete`, we deduce that `Γ(X₁(L)_{𝔽_ℓ}, 𝒪) = 𝔽_ℓ`,
and hence by flat base change that for every field `K` of characteristic `ℓ` (including `ZMod ℓ`
and `ResidueFieldAt Q`), the fiber `X1Fiber L ℓ h4 hℓL K` is smooth, proper, and integral,
`Y1CoordRing K L` is an integral domain, `Y1FunctionField K L` is an algebraic function field over
`K` in which `K` is integrally closed, and `X1Fiber L ℓ h4 hℓL K` is canonically isomorphic to
`twoChartModel`.

## Main Declarations

* `X1Model`, `x1ToProjLine`: smooth proper integral model of `X₁(L)` over `ℤ_{(ℓ)}` and its
  finite morphism to `ℙ¹_{ℤ_{(ℓ)}}`.
* `connectedSpace_fiber_of_isFinite_to_projectiveLine`: Zariski connectedness of the special
  fiber of a flat proper model finite over `ℙ¹_W` with `Γ(X, 𝒪) = W` over a complete Noetherian
  local ring `W`.
* `X1Fiber`: base change `X₁(L)_S` to any `ℤ_{(ℓ)}`-algebra `S`.
* `isDomain_y1CoordRing_of_charP`, `isDomain_y1CoordRing_zmod`,
  `isDomain_y1CoordRing_residueFieldAt`: integrality of `Y1CoordRing K L` in characteristic `ℓ`.
* `isFunctionField_y1FunctionField_of_charP`, `isFunctionField_y1FunctionField_zmod`,
  `isIntegrallyClosedIn_y1FunctionField_of_charP`, `isIntegrallyClosedIn_y1FunctionField_zmod`:
  function-field and constant-field properties in characteristic `ℓ`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TensorProduct
open scoped MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel

/-! ### 1. The Smooth Proper Integral Model `X₁(L)` over `ℤ_{(ℓ)}` -/

section SmoothModel

/-- `Y1CoordRing ℚ L` is an integral domain for every `4 ≤ L`. -/
theorem isDomain_y1CoordRing_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsDomain (Y1CoordRing ℚ L) :=
  isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4

/-- `Y1CoordRing (ZLocAt ℓ) L` is an integral domain for every `4 ≤ L` and prime `ℓ ∤ L`. -/
theorem isDomain_y1CoordRing_zLocAt (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) : IsDomain (Y1CoordRing (ZLocAt ℓ) L) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  exact isDomain_y1CoordRing_of_fractionRing (R := ZLocAt ℓ) (K := ℚ) h4
    (isUnit_natCast_zLocAt ℓ L hℓL)

/-- Left gluing immersion `Spec (Y1CoordRing ℤ_{(ℓ)} L)[1/j] ⟶ Spec (Y1CoordRing ℤ_{(ℓ)} L)`. -/
noncomputable def x1GlueInl (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] :
    Spec (.of (Localization.Away (y1JInvariant (ZLocAt ℓ) L))) ⟶
      Spec (.of (Y1CoordRing (ZLocAt ℓ) L)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (Y1CoordRing (ZLocAt ℓ) L) (Localization.Away (y1JInvariant (ZLocAt ℓ) L))))

instance isOpenImmersion_x1GlueInl (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] :
    IsOpenImmersion (x1GlueInl L ℓ) :=
  IsOpenImmersion.of_isLocalization (y1JInvariant (ZLocAt ℓ) L)

/-- Right gluing immersion `Spec (Y1CoordRing ℤ_{(ℓ)} L)[1/j] ⟶ Spec (Y1InfRing ℤ_{(ℓ)} ℚ L)`
via `y1InfAwayEquiv`. -/
noncomputable def x1GlueInr (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    Spec (.of (Localization.Away (y1JInvariant (ZLocAt ℓ) L))) ⟶
      Spec (.of (Y1InfRing (ZLocAt ℓ) ℚ L)) :=
  Spec.map (y1InfAwayEquiv (ZLocAt ℓ) ℚ L h4
      (isUnit_natCast_zLocAt ℓ L hℓL)).toRingEquiv.toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (Y1InfRing (ZLocAt ℓ) ℚ L) (Localization.Away (y1InfT (ZLocAt ℓ) ℚ L))))

instance isOpenImmersion_x1GlueInr (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    IsOpenImmersion (x1GlueInr L ℓ h4 hℓL) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (Y1InfRing (ZLocAt ℓ) ℚ L) (Localization.Away (y1InfT (ZLocAt ℓ) ℚ L))))) :=
    IsOpenImmersion.of_isLocalization (y1InfT (ZLocAt ℓ) ℚ L)
  unfold x1GlueInr
  infer_instance

/-- The glued integral model `X₁(L)` over `Spec (ZLocAt ℓ)`. -/
noncomputable def X1Model (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] : Scheme.{0} :=
  Limits.pushout (x1GlueInl L ℓ) (x1GlueInr L ℓ h4 hℓL)

/-- Affine modular-curve open chart `Y₁(L)_{ℤ_{(ℓ)}} ⟶ X₁(L)_{ℤ_{(ℓ)}}`. -/
noncomputable def x1ChartAffine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    Spec (.of (Y1CoordRing (ZLocAt ℓ) L)) ⟶ X1Model L ℓ h4 hℓL :=
  pushout.inl (x1GlueInl L ℓ) (x1GlueInr L ℓ h4 hℓL)

/-- Infinity-cusp open chart `Spec (Y1InfRing ℤ_{(ℓ)} ℚ L) ⟶ X₁(L)_{ℤ_{(ℓ)}}`. -/
noncomputable def x1ChartInf (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    Spec (.of (Y1InfRing (ZLocAt ℓ) ℚ L)) ⟶ X1Model L ℓ h4 hℓL :=
  pushout.inr (x1GlueInl L ℓ) (x1GlueInr L ℓ h4 hℓL)

private theorem isOpenImmersion_x1ChartAffine_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] : IsOpenImmersion (x1ChartAffine L ℓ h4 hℓL) :=
  inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

instance isOpenImmersion_x1ChartAffine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] : IsOpenImmersion (x1ChartAffine L ℓ h4 hℓL) :=
  isOpenImmersion_x1ChartAffine_aux L ℓ h4 hℓL

private theorem isOpenImmersion_x1ChartInf_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] : IsOpenImmersion (x1ChartInf L ℓ h4 hℓL) :=
  inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

instance isOpenImmersion_x1ChartInf (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] : IsOpenImmersion (x1ChartInf L ℓ h4 hℓL) :=
  isOpenImmersion_x1ChartInf_aux L ℓ h4 hℓL

/-- Chart-to-`ℙ¹` morphism on the affine chart `Y₁(L)` via the `j`-invariant. -/
noncomputable def x1AffineToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) :
    Spec (.of (Y1CoordRing (ZLocAt ℓ) L)) ⟶ projectiveLine (ZLocAt ℓ) :=
  Spec.map (CommRingCat.ofHom (y1JAlgHom (ZLocAt ℓ) L h4).toRingHom) ≫
    projectiveLine.polynomialChartι (ZLocAt ℓ) 0

/-- Chart-to-`ℙ¹` morphism on the infinity chart via `t = 1 / j`. -/
noncomputable def x1InfToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (_h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    Spec (.of (Y1InfRing (ZLocAt ℓ) ℚ L)) ⟶ projectiveLine (ZLocAt ℓ) :=
  Spec.map (CommRingCat.ofHom (y1InfPolyHom (ZLocAt ℓ) ℚ L).toRingHom) ≫
    projectiveLine.polynomialChartι (ZLocAt ℓ) 1

/-- Auxiliary ring-hom identification for the infinity chart inside `x1Glue_projLine_comm`. -/
private theorem awayLift_comp_awayEquivPolynomial_one {R₀ B : Type} [CommRing R₀] [CommRing B]
    [Algebra R₀ B] (fAlg : _root_.SymmetricAlgebra R₀ (Fin 2 → R₀) →ₐ[R₀] B)
    (hu1 : IsUnit (fAlg (projectiveLine.coord R₀ 1)))
    (hf0 : fAlg (projectiveLine.coord R₀ 0) = 1)
    {C : Type} [CommRing C] [Algebra R₀ C] (hPoly : R₀[X] →ₐ[R₀] C)
    (ψ : C →ₐ[R₀] B)
    (hψX : ψ (hPoly Polynomial.X) = ((hu1.unit ^ 1)⁻¹ : Bˣ).val) (p : R₀[X]) :
    ψ (hPoly p) =
      HomogeneousLocalization.Away.lift
        (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)) fAlg.toRingHom hu1
        ((projectiveLine.awayEquivPolynomial R₀ 1).symm p) := by
  let gL : R₀[X] →+* B := ψ.toRingHom.comp hPoly.toRingHom
  let gR : R₀[X] →+* B :=
    (HomogeneousLocalization.Away.lift
      (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)) fAlg.toRingHom hu1).comp
      (projectiveLine.awayEquivPolynomial R₀ 1).symm.toRingHom
  change gL p = gR p
  have hEq : gL = gR := by
    apply Polynomial.ringHom_ext
    · intro r
      change ψ (hPoly (Polynomial.C r)) =
        HomogeneousLocalization.Away.lift _ fAlg.toRingHom hu1
          ((projectiveLine.awayEquivPolynomial R₀ 1).symm (Polynomial.C r))
      have hC : (projectiveLine.awayEquivPolynomial R₀ 1).symm (Polynomial.C r) =
          algebraMap R₀ _ r := (projectiveLine.awayEquivPolynomial R₀ 1).symm.commutes r
      rw [hC, ← Polynomial.algebraMap_eq, hPoly.commutes r, ψ.commutes r,
        HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
        ← HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.Away.lift_algebraMap]
      exact (fAlg.commutes r).symm
    · change ψ (hPoly Polynomial.X) =
        HomogeneousLocalization.Away.lift _ fAlg.toRingHom hu1
          ((projectiveLine.awayEquivPolynomial R₀ 1).symm Polynomial.X)
      rw [projectiveLine.awayEquivPolynomial_symm_X]
      have hrev : (1 : Fin 2).rev = 0 := rfl
      have hmk := HomogeneousLocalization.Away.lift_mk
        (𝒜 := SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)) fAlg.toRingHom hu1
        (projectiveLine.coord_mem R₀ 1) 1 (projectiveLine.coord R₀ 0)
        (by rw [one_smul]; exact projectiveLine.coord_mem R₀ 0)
      have harg : HomogeneousLocalization.Away.mk
          (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀))
          (projectiveLine.coord_mem R₀ 1) 1 (projectiveLine.coord R₀ (1 : Fin 2).rev)
          (by simpa using projectiveLine.coord_mem R₀ (1 : Fin 2).rev) =
        HomogeneousLocalization.Away.mk
          (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀))
          (projectiveLine.coord_mem R₀ 1) 1 (projectiveLine.coord R₀ 0)
          (by rw [one_smul]; exact projectiveLine.coord_mem R₀ 0) := by
        simp only [hrev]
      rw [harg, hmk]
      change ψ (hPoly Polynomial.X) = fAlg (projectiveLine.coord R₀ 0) * ((hu1.unit ^ 1)⁻¹ : Bˣ).val
      rw [hf0, one_mul, hψX]
  exact congrArg (fun h : R₀[X] →+* B ↦ h p) hEq

/-- Compatibility of the two chart morphisms to `ℙ¹_{ℤ_{(ℓ)}}` on the overlap `j ≠ 0, ∞`. -/
private theorem x1Glue_projLine_comm (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    x1GlueInl L ℓ ≫ x1AffineToProjLine L ℓ h4 =
      x1GlueInr L ℓ h4 hℓL ≫ x1InfToProjLine L ℓ h4 := by
  let R₀ := ZLocAt ℓ
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)
  let B := Localization.Away (y1JInvariant R₀ L)
  let jB : B := algebraMap (Y1CoordRing R₀ L) B (y1JInvariant R₀ L)
  have hu0 : IsUnit (1 : B) := isUnit_one
  have hu1 : IsUnit jB := IsLocalization.Away.algebraMap_isUnit (y1JInvariant R₀ L)
  let fAlg : _root_.SymmetricAlgebra R₀ (Fin 2 → R₀) →ₐ[R₀] B :=
    _root_.SymmetricAlgebra.lift ((Pi.basisFun R₀ (Fin 2)).constr R₀ ![1, jB])
  have hι (i : Fin 2) :
      _root_.SymmetricAlgebra.ι R₀ (Fin 2 → R₀) (Pi.single i 1) = projectiveLine.coord R₀ i := by
    fin_cases i <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord R₀ 0]
  have hf0 : fAlg (projectiveLine.coord R₀ 0) = 1 := by
    rw [← hι 0]; simp [fAlg]
  have hf1 : fAlg (projectiveLine.coord R₀ 1) = jB := by
    rw [← hι 1]; simp [fAlg]
  have hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map fAlg.toRingHom = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hf0]
    refine Ideal.mem_map_of_mem _ ?_
    change projectiveLine.coord R₀ 0 ∈ HomogeneousIdeal.irrelevant 𝒜
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne 𝒜 (projectiveLine.coord_mem R₀ 0) one_ne_zero
  have hL := Proj.fromOfGlobalSections_Spec_eq_awayLift (𝒜 := 𝒜) fAlg.toRingHom hirr one_pos
    (projectiveLine.coord_mem R₀ 0) (hf0 ▸ hu0)
  have hR := Proj.fromOfGlobalSections_Spec_eq_awayLift (𝒜 := 𝒜) fAlg.toRingHom hirr one_pos
    (projectiveLine.coord_mem R₀ 1) (hf1 ▸ hu1)
  have hEq := hL.symm.trans hR
  -- Identify the left-hand side with `x1GlueInl ≫ x1AffineToProjLine`
  have hLHS : x1GlueInl L ℓ ≫ x1AffineToProjLine L ℓ h4 =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.lift 𝒜 fAlg.toRingHom (hf0 ▸ hu0))) ≫
        projectiveLine.awayι R₀ 0 := by
    rw [x1GlueInl, x1AffineToProjLine, projectiveLine.polynomialChartι_def]
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext
    have hcomp : ∀ p : R₀[X],
        (algebraMap (Y1CoordRing R₀ L) B) (y1JAlgHom R₀ L h4 p) =
          HomogeneousLocalization.Away.lift 𝒜 fAlg.toRingHom (hf0 ▸ hu0)
            ((projectiveLine.awayEquivPolynomial R₀ 0).symm p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow, map_mul, map_pow]
        congr 1
        · have hC : (projectiveLine.awayEquivPolynomial R₀ 0).symm (Polynomial.C r) =
              algebraMap R₀ _ r := (projectiveLine.awayEquivPolynomial R₀ 0).symm.commutes r
          rw [hC, ← Polynomial.algebraMap_eq, (y1JAlgHom R₀ L h4).commutes r]
          rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
            ← HomogeneousLocalization.algebraMap_eq,
            HomogeneousLocalization.Away.lift_algebraMap]
          exact (fAlg.commutes r).symm
        · congr 1
          rw [y1JAlgHom_X, projectiveLine.awayEquivPolynomial_symm_X]
          have hrev : (0 : Fin 2).rev = 1 := rfl
          have hmk := HomogeneousLocalization.Away.lift_mk (𝒜 := 𝒜) fAlg.toRingHom (hf0 ▸ hu0)
            (projectiveLine.coord_mem R₀ 0) 1 (projectiveLine.coord R₀ 1)
            (by rw [one_smul]; exact projectiveLine.coord_mem R₀ 1)
          change jB = HomogeneousLocalization.Away.lift 𝒜 fAlg.toRingHom (hf0 ▸ hu0)
            (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R₀ 0) 1
              (projectiveLine.coord R₀ (0 : Fin 2).rev) _)
          simp only [hrev]
          rw [hmk]
          change jB = fAlg (projectiveLine.coord R₀ 1) * _
          rw [hf1]
          have hunit : (hf0 ▸ hu0 : IsUnit (fAlg (projectiveLine.coord R₀ 0))).unit = 1 :=
            Units.ext hf0
          rw [hunit, one_pow, inv_one, Units.val_one, mul_one]
    ext z
    obtain ⟨p, rfl⟩ := (projectiveLine.awayEquivPolynomial R₀ 0).symm.surjective z
    change algebraMap (Y1CoordRing R₀ L) B
        (y1JAlgHom R₀ L h4 (projectiveLine.awayEquivPolynomial R₀ 0
          ((projectiveLine.awayEquivPolynomial R₀ 0).symm p))) = _
    rw [(projectiveLine.awayEquivPolynomial R₀ 0).apply_symm_apply]
    exact hcomp p
  -- Identify the right-hand side with `x1GlueInr ≫ x1InfToProjLine`
  have hRHS : x1GlueInr L ℓ h4 hℓL ≫ x1InfToProjLine L ℓ h4 =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.lift 𝒜 fAlg.toRingHom (hf1 ▸ hu1))) ≫
        projectiveLine.awayι R₀ 1 := by
    let eA := y1InfAwayEquiv R₀ ℚ L h4 (isUnit_natCast_zLocAt ℓ L hℓL)
    let f1 : CommRingCat.of (Localization.Away (y1InfT R₀ ℚ L)) ⟶ CommRingCat.of B :=
      eA.toRingEquiv.toCommRingCatIso.hom
    let f2 : CommRingCat.of (Y1InfRing R₀ ℚ L) ⟶
        CommRingCat.of (Localization.Away (y1InfT R₀ ℚ L)) :=
      CommRingCat.ofHom (algebraMap (Y1InfRing R₀ ℚ L) (Localization.Away (y1InfT R₀ ℚ L)))
    let f3 : CommRingCat.of R₀[X] ⟶ CommRingCat.of (Y1InfRing R₀ ℚ L) :=
      CommRingCat.ofHom (y1InfPolyHom R₀ ℚ L).toRingHom
    let f4 : CommRingCat.of (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord R₀ 1)) ⟶
        CommRingCat.of R₀[X] :=
      (projectiveLine.awayEquivPolynomial R₀ 1).toRingEquiv.toCommRingCatIso.hom
    have hfac : x1GlueInr L ℓ h4 hℓL ≫ x1InfToProjLine L ℓ h4 =
        Spec.map (f4 ≫ f3 ≫ f2 ≫ f1) ≫ projectiveLine.awayι R₀ 1 := by
      rw [x1GlueInr, x1InfToProjLine, projectiveLine.polynomialChartι_def]
      change (Spec.map f1 ≫ Spec.map f2) ≫
          (Spec.map f3 ≫ Spec.map f4 ≫ projectiveLine.awayι R₀ 1) = _
      simp only [Category.assoc, Spec.map_comp]
    rw [hfac]
    congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext
    let u1 : Bˣ := (hf1 ▸ hu1 : IsUnit (fAlg (projectiveLine.coord R₀ 1))).unit
    have hu1_val : (u1 : B) = jB := hf1
    have ht_inv : eA (algebraMap (Y1InfRing R₀ ℚ L) _ (y1InfT R₀ ℚ L)) = ((u1 ^ 1)⁻¹ : Bˣ).val := by
      have hmul := y1InfAwayEquiv_t_mul_j R₀ ℚ L h4 (isUnit_natCast_zLocAt ℓ L hℓL)
      apply hu1.mul_right_cancel
      change eA (algebraMap (Y1InfRing R₀ ℚ L) _ (y1InfT R₀ ℚ L)) * jB = _
      rw [hmul, pow_one, ← hu1_val]
      exact (Units.inv_mul u1).symm
    let hPolyLoc : R₀[X] →ₐ[R₀] Localization.Away (y1InfT R₀ ℚ L) :=
      (IsScalarTower.toAlgHom R₀ (Y1InfRing R₀ ℚ L)
        (Localization.Away (y1InfT R₀ ℚ L))).comp (y1InfPolyHom R₀ ℚ L)
    have hψX : eA.toAlgHom (hPolyLoc Polynomial.X) = ((u1 ^ 1)⁻¹ : Bˣ).val := by
      change eA (algebraMap (Y1InfRing R₀ ℚ L) _ (y1InfPolyHom R₀ ℚ L Polynomial.X)) = _
      rw [y1InfPolyHom_X]
      exact ht_inv
    ext z
    obtain ⟨p, rfl⟩ := (projectiveLine.awayEquivPolynomial R₀ 1).symm.surjective z
    change eA (algebraMap (Y1InfRing R₀ ℚ L) _
        (y1InfPolyHom R₀ ℚ L (projectiveLine.awayEquivPolynomial R₀ 1
          ((projectiveLine.awayEquivPolynomial R₀ 1).symm p)))) = _
    rw [(projectiveLine.awayEquivPolynomial R₀ 1).apply_symm_apply]
    exact awayLift_comp_awayEquivPolynomial_one fAlg (hf1 ▸ hu1) hf0 hPolyLoc eA.toAlgHom hψX p
  rw [hLHS, hRHS]
  exact hEq

/-- Finite `j`-line morphism `X₁(L)_{ℤ_{(ℓ)}} ⟶ ℙ¹_{ℤ_{(ℓ)}}`. -/
noncomputable def x1ToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    X1Model L ℓ h4 hℓL ⟶ projectiveLine (ZLocAt ℓ) :=
  pushout.desc (x1AffineToProjLine L ℓ h4) (x1InfToProjLine L ℓ h4)
    (x1Glue_projLine_comm L ℓ h4 hℓL)

noncomputable instance instOverX1Model (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    (X1Model L ℓ h4 hℓL).Over (Spec (.of (ZLocAt ℓ))) :=
  ⟨x1ToProjLine L ℓ h4 hℓL ≫ (projectiveLine (ZLocAt ℓ) ↘ Spec (.of (ZLocAt ℓ)))⟩

instance instIsOverX1ToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    (x1ToProjLine L ℓ h4 hℓL).IsOver (Spec (.of (ZLocAt ℓ))) :=
  ⟨rfl⟩

@[reassoc (attr := simp)]
theorem x1ChartAffine_comp_x1ToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    x1ChartAffine L ℓ h4 hℓL ≫ x1ToProjLine L ℓ h4 hℓL = x1AffineToProjLine L ℓ h4 :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem x1ChartInf_comp_x1ToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    x1ChartInf L ℓ h4 hℓL ≫ x1ToProjLine L ℓ h4 hℓL = x1InfToProjLine L ℓ h4 :=
  pushout.inr_desc _ _ _

/-- The affine chart `Y₁(L)_{ℤ_{(ℓ)}} ⟶ X₁(L)_{ℤ_{(ℓ)}}` commutes with the structure morphisms
to `Spec (ZLocAt ℓ)`. -/
@[reassoc]
theorem x1ChartAffine_over (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    x1ChartAffine L ℓ h4 hℓL ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L))) := by
  change x1ChartAffine L ℓ h4 hℓL ≫ x1ToProjLine L ℓ h4 hℓL ≫
    (projectiveLine (ZLocAt ℓ) ↘ Spec (.of (ZLocAt ℓ))) = _
  rw [x1ChartAffine_comp_x1ToProjLine_assoc, x1AffineToProjLine, Category.assoc,
    projectiveLine.polynomialChartι_over, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext r
  exact (y1JAlgHom (ZLocAt ℓ) L h4).commutes r

/-- Preimage of the finite `j`-chart `D₊(X₀)` under `x1ToProjLine` is `Y₁(L)`. -/
theorem x1ToProjLine_preimage_basicOpen_zero (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    x1ToProjLine L ℓ h4 hℓL ⁻¹ᵁ
        Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule (ZLocAt ℓ) (Fin 2 → ZLocAt ℓ))
          (projectiveLine.coord (ZLocAt ℓ) 0) =
      (x1ChartAffine L ℓ h4 hℓL).opensRange := by
  let R₀ := ZLocAt ℓ
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)
  dsimp only [x1ToProjLine, X1Model, x1ChartAffine]
  rw [Scheme.preimage_pushout_desc]
  have h0 : x1AffineToProjLine L ℓ h4 ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0) = ⊤ := by
    rw [x1AffineToProjLine, Scheme.Hom.comp_preimage,
      ← projectiveLine.opensRange_polynomialChartι R₀ 0, Scheme.Hom.preimage_opensRange,
      Scheme.Hom.preimage_top]
  have h1 : x1InfToProjLine L ℓ h4 ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0) =
      (x1GlueInr L ℓ h4 hℓL).opensRange := by
    rw [x1InfToProjLine, Scheme.Hom.comp_preimage]
    have hrev : (1 : Fin 2).rev = 0 := rfl
    rw [← hrev, projectiveLine.polynomialChartι_preimage_basicOpen_rev R₀ 1]
    change Spec.map (CommRingCat.ofHom (y1InfPolyHom R₀ ℚ L).toRingHom) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Polynomial.X : R₀[X]) = _
    rw [SpecMap_preimage_basicOpen]
    apply SetLike.coe_injective
    have hX : (y1InfPolyHom R₀ ℚ L).toRingHom Polynomial.X = y1InfT R₀ ℚ L := y1InfPolyHom_X R₀ ℚ L
    change (PrimeSpectrum.basicOpen ((y1InfPolyHom R₀ ℚ L).toRingHom Polynomial.X) :
      Set (PrimeSpectrum (Y1InfRing R₀ ℚ L))) = _
    rw [hX]
    unfold x1GlueInr
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact (PrimeSpectrum.localization_away_comap_range
      (Localization.Away (y1InfT R₀ ℚ L)) (y1InfT R₀ ℚ L)).symm
  rw [h0, h1, Scheme.Hom.image_top_eq_opensRange]
  exact sup_eq_left.mpr (Scheme.image_pushout_inr_opensRange_le _ _)

/-- Preimage of the infinity chart `D₊(X₁)` under `x1ToProjLine` is `Spec (Y1InfRing)`. -/
theorem x1ToProjLine_preimage_basicOpen_one (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    x1ToProjLine L ℓ h4 hℓL ⁻¹ᵁ
        Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule (ZLocAt ℓ) (Fin 2 → ZLocAt ℓ))
          (projectiveLine.coord (ZLocAt ℓ) 1) =
      (x1ChartInf L ℓ h4 hℓL).opensRange := by
  let R₀ := ZLocAt ℓ
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)
  dsimp only [x1ToProjLine, X1Model, x1ChartInf]
  rw [Scheme.preimage_pushout_desc]
  have h1 : x1InfToProjLine L ℓ h4 ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1) = ⊤ := by
    rw [x1InfToProjLine, Scheme.Hom.comp_preimage,
      ← projectiveLine.opensRange_polynomialChartι R₀ 1, Scheme.Hom.preimage_opensRange,
      Scheme.Hom.preimage_top]
  have h0 : x1AffineToProjLine L ℓ h4 ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1) =
      (x1GlueInl L ℓ).opensRange := by
    rw [x1AffineToProjLine, Scheme.Hom.comp_preimage]
    have hrev : (0 : Fin 2).rev = 1 := rfl
    rw [← hrev, projectiveLine.polynomialChartι_preimage_basicOpen_rev R₀ 0]
    change Spec.map (CommRingCat.ofHom (y1JAlgHom R₀ L h4).toRingHom) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Polynomial.X : R₀[X]) = _
    rw [SpecMap_preimage_basicOpen]
    apply SetLike.coe_injective
    have hX : (y1JAlgHom R₀ L h4).toRingHom Polynomial.X = y1JInvariant R₀ L := y1JAlgHom_X R₀ L h4
    change (PrimeSpectrum.basicOpen ((y1JAlgHom R₀ L h4).toRingHom Polynomial.X) :
      Set (PrimeSpectrum (Y1CoordRing R₀ L))) = _
    rw [hX]
    unfold x1GlueInl
    exact (PrimeSpectrum.localization_away_comap_range
      (Localization.Away (y1JInvariant R₀ L)) (y1JInvariant R₀ L)).symm
  rw [h0, h1, Scheme.Hom.image_top_eq_opensRange]
  exact sup_eq_right.mpr (Scheme.image_pushout_inl_opensRange_le _ _)

/-- The `j`-line morphism `x1ToProjLine : X₁(L)_{ℤ_{(ℓ)}} ⟶ ℙ¹_{ℤ_{(ℓ)}}` is finite. -/
private theorem isFinite_x1ToProjLine_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    IsFinite (x1ToProjLine L ℓ h4 hℓL) := by
  let R₀ := ZLocAt ℓ
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)
  have hRestr : ∀ i : Fin 2,
      IsFinite (x1ToProjLine L ℓ h4 hℓL ∣_ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ i)) := by
    intro i
    fin_cases i
    · have hpre := x1ToProjLine_preimage_basicOpen_zero L ℓ h4 hℓL
      let eSrc : Spec (.of (Y1CoordRing R₀ L)) ≅
          (x1ToProjLine L ℓ h4 hℓL ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0)).toScheme :=
        IsOpenImmersion.isoOfRangeEq (x1ChartAffine L ℓ h4 hℓL)
          (x1ToProjLine L ℓ h4 hℓL ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0)).ι
          (by rw [← Scheme.Hom.coe_opensRange, ← hpre, Scheme.Opens.range_ι])
      let eTgt : Spec (.of R₀[X]) ≅ (Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0)).toScheme :=
        IsOpenImmersion.isoOfRangeEq (projectiveLine.polynomialChartι R₀ 0)
          (Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0)).ι
          (by rw [← Scheme.Hom.coe_opensRange, projectiveLine.opensRange_polynomialChartι,
            Scheme.Opens.range_ι])
      have hsq : eSrc.hom ≫
          (x1ToProjLine L ℓ h4 hℓL ∣_ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0)) =
          Spec.map (CommRingCat.ofHom (y1JAlgHom R₀ L h4).toRingHom) ≫ eTgt.hom := by
        rw [← cancel_mono (Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0)).ι, Category.assoc,
          Category.assoc, morphismRestrict_ι, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
          IsOpenImmersion.isoOfRangeEq_hom_fac]
        exact x1ChartAffine_comp_x1ToProjLine L ℓ h4 hℓL
      have hfin : IsFinite (Spec.map (CommRingCat.ofHom (y1JAlgHom R₀ L h4).toRingHom)) := by
        rw [IsFinite.SpecMap_iff]
        let : Algebra R₀[X] (Y1CoordRing R₀ L) := (y1JAlgHom R₀ L h4).toRingHom.toAlgebra
        have : Module.Finite R₀[X] (Y1CoordRing R₀ L) :=
          finite_y1JAlgHom R₀ L h4 (isUnit_natCast_zLocAt ℓ L hℓL)
        exact RingHom.finite_algebraMap.mpr inferInstance
      have hEq : (x1ToProjLine L ℓ h4 hℓL ∣_ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0)) =
          eSrc.inv ≫ Spec.map (CommRingCat.ofHom (y1JAlgHom R₀ L h4).toRingHom) ≫ eTgt.hom := by
        rw [← hsq, Iso.inv_hom_id_assoc]
      change IsFinite (x1ToProjLine L ℓ h4 hℓL ∣_ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 0))
      rw [hEq]
      infer_instance
    · have hpre := x1ToProjLine_preimage_basicOpen_one L ℓ h4 hℓL
      let eSrc : Spec (.of (Y1InfRing R₀ ℚ L)) ≅
          (x1ToProjLine L ℓ h4 hℓL ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1)).toScheme :=
        IsOpenImmersion.isoOfRangeEq (x1ChartInf L ℓ h4 hℓL)
          (x1ToProjLine L ℓ h4 hℓL ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1)).ι
          (by rw [← Scheme.Hom.coe_opensRange, ← hpre, Scheme.Opens.range_ι])
      let eTgt : Spec (.of R₀[X]) ≅ (Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1)).toScheme :=
        IsOpenImmersion.isoOfRangeEq (projectiveLine.polynomialChartι R₀ 1)
          (Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1)).ι
          (by rw [← Scheme.Hom.coe_opensRange, projectiveLine.opensRange_polynomialChartι,
            Scheme.Opens.range_ι])
      have hsq : eSrc.hom ≫
          (x1ToProjLine L ℓ h4 hℓL ∣_ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1)) =
          Spec.map (CommRingCat.ofHom (y1InfPolyHom R₀ ℚ L).toRingHom) ≫ eTgt.hom := by
        rw [← cancel_mono (Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1)).ι, Category.assoc,
          Category.assoc, morphismRestrict_ι, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
          IsOpenImmersion.isoOfRangeEq_hom_fac]
        exact x1ChartInf_comp_x1ToProjLine L ℓ h4 hℓL
      have hfin : IsFinite (Spec.map (CommRingCat.ofHom (y1InfPolyHom R₀ ℚ L).toRingHom)) := by
        rw [IsFinite.SpecMap_iff]
        let : Algebra R₀[X] (Y1InfRing R₀ ℚ L) := (y1InfPolyHom R₀ ℚ L).toRingHom.toAlgebra
        have : Module.Finite R₀[X] (Y1InfRing R₀ ℚ L) :=
          finite_y1InfRing R₀ ℚ L h4 (isUnit_natCast_zLocAt ℓ L hℓL) rfl
        exact RingHom.finite_algebraMap.mpr inferInstance
      have hEq : (x1ToProjLine L ℓ h4 hℓL ∣_ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1)) =
          eSrc.inv ≫ Spec.map (CommRingCat.ofHom (y1InfPolyHom R₀ ℚ L).toRingHom) ≫ eTgt.hom := by
        rw [← hsq, Iso.inv_hom_id_assoc]
      change IsFinite (x1ToProjLine L ℓ h4 hℓL ∣_ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ 1))
      rw [hEq]
      infer_instance
  have : IsZariskiLocalAtTarget @IsIntegralHom.{0} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsIntegralHom.hasAffineProperty
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FiniteType)
  rw [IsFinite.iff_isIntegralHom_and_locallyOfFiniteType]
  refine ⟨IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsIntegralHom.{0})
      (fun i : Fin 2 ↦ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ i))
      (projectiveLine.iSup_basicOpen_coord_eq_top R₀) (fun i ↦ by have := hRestr i; infer_instance),
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := @LocallyOfFiniteType.{0})
      (fun i : Fin 2 ↦ Proj.basicOpen 𝒜 (projectiveLine.coord R₀ i))
      (projectiveLine.iSup_basicOpen_coord_eq_top R₀) (fun i ↦ by have := hRestr i; infer_instance)⟩

/-- The `j`-line morphism `x1ToProjLine : X₁(L)_{ℤ_{(ℓ)}} ⟶ ℙ¹_{ℤ_{(ℓ)}}` is finite. -/
instance isFinite_x1ToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] : IsFinite (x1ToProjLine L ℓ h4 hℓL) :=
  isFinite_x1ToProjLine_aux L ℓ h4 hℓL

private theorem isProper_x1Model_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    IsProper (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) := by
  change IsProper (x1ToProjLine L ℓ h4 hℓL ≫ (projectiveLine (ZLocAt ℓ) ↘ Spec (.of (ZLocAt ℓ))))
  infer_instance

/-- `X₁(L)_{ℤ_{(ℓ)}}` is proper over `Spec (ZLocAt ℓ)`. -/
instance isProper_x1Model (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] : IsProper (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) :=
  isProper_x1Model_aux L ℓ h4 hℓL

private theorem smooth_x1Model_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    Smooth (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) := by
  let R₀ := ZLocAt ℓ
  have hcov : (x1ChartAffine L ℓ h4 hℓL).opensRange ⊔ (x1ChartInf L ℓ h4 hℓL).opensRange = ⊤ :=
    Scheme.opensRange_pushout_inl_sup_opensRange_pushout_inr _ _
  have hU0 : Smooth (x1ChartAffine L ℓ h4 hℓL ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀))) := by
    have hcomp : x1ChartAffine L ℓ h4 hℓL ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀)) =
        Spec.map (CommRingCat.ofHom (algebraMap R₀ (Y1CoordRing R₀ L))) := by
      change x1ChartAffine L ℓ h4 hℓL ≫ x1ToProjLine L ℓ h4 hℓL ≫
        (projectiveLine R₀ ↘ Spec (.of R₀)) = _
      rw [x1ChartAffine_comp_x1ToProjLine_assoc, x1AffineToProjLine, Category.assoc,
        projectiveLine.polynomialChartι_over, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r
      exact (y1JAlgHom R₀ L h4).commutes r
    rw [hcomp, HasRingHomProperty.Spec_iff (P := @Smooth)]
    have : Algebra.Smooth R₀ (Y1CoordRing R₀ L) :=
      smooth_y1CoordRing_of_isUnit R₀ L h4 (isUnit_natCast_zLocAt ℓ L hℓL)
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hU1 : Smooth (x1ChartInf L ℓ h4 hℓL ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀))) := by
    have hcomp : x1ChartInf L ℓ h4 hℓL ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀)) =
        Spec.map (CommRingCat.ofHom (algebraMap R₀ (Y1InfRing R₀ ℚ L))) := by
      change x1ChartInf L ℓ h4 hℓL ≫ x1ToProjLine L ℓ h4 hℓL ≫
        (projectiveLine R₀ ↘ Spec (.of R₀)) = _
      rw [x1ChartInf_comp_x1ToProjLine_assoc, x1InfToProjLine, Category.assoc,
        projectiveLine.polynomialChartι_over, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r
      exact (y1InfPolyHom R₀ ℚ L).commutes r
    rw [hcomp, HasRingHomProperty.Spec_iff (P := @Smooth)]
    have : Algebra.Smooth R₀ (Y1InfRing R₀ ℚ L) := smooth_y1InfRing_zLocAt L ℓ h4 hℓL
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{0})
    (fun b : Bool ↦ cond b (x1ChartAffine L ℓ h4 hℓL).opensRange (x1ChartInf L ℓ h4 hℓL).opensRange)
    (by rw [iSup_bool_eq]; exact hcov) fun b ↦ ?_
  cases b
  · rw [Bool.cond_false]
    let e := IsOpenImmersion.isoOfRangeEq (x1ChartInf L ℓ h4 hℓL)
      (x1ChartInf L ℓ h4 hℓL).opensRange.ι (by simp)
    have : (x1ChartInf L ℓ h4 hℓL).opensRange.ι ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀)) =
        e.inv ≫ (x1ChartInf L ℓ h4 hℓL ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀))) := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac]
    rw [this]; infer_instance
  · rw [Bool.cond_true]
    let e := IsOpenImmersion.isoOfRangeEq (x1ChartAffine L ℓ h4 hℓL)
      (x1ChartAffine L ℓ h4 hℓL).opensRange.ι (by simp)
    have : (x1ChartAffine L ℓ h4 hℓL).opensRange.ι ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀)) =
        e.inv ≫ (x1ChartAffine L ℓ h4 hℓL ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of R₀))) := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac]
    rw [this]; infer_instance

/-- `X₁(L)_{ℤ_{(ℓ)}}` is smooth over `Spec (ZLocAt ℓ)`. -/
instance smooth_x1Model (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] : Smooth (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) :=
  smooth_x1Model_aux L ℓ h4 hℓL

private theorem isRegular_x1Model_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    TauCeti.AlgebraicGeometry.IsRegular (X1Model L ℓ h4 hℓL) := by
  have : IsRegularRing (ZLocAt ℓ) := inferInstance
  exact TauCeti.AlgebraicGeometry.IsRegular.of_smooth
    (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ)))

/-- `X₁(L)_{ℤ_{(ℓ)}}` is a regular scheme. -/
instance isRegular_x1Model (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] : TauCeti.AlgebraicGeometry.IsRegular (X1Model L ℓ h4 hℓL) :=
  isRegular_x1Model_aux L ℓ h4 hℓL

private theorem isIntegral_x1Model_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    IsIntegral (X1Model L ℓ h4 hℓL) := by
  have : IsDomain (Y1CoordRing (ZLocAt ℓ) L) := isDomain_y1CoordRing_zLocAt L ℓ h4 hℓL
  have hNontrivAway : Nontrivial (Localization.Away (y1JInvariant (ZLocAt ℓ) L)) := by
    have hjne : y1JInvariant (ZLocAt ℓ) L ≠ 0 := by
      intro h0
      have h1 := congrArg (y1ToFuncField (ZLocAt ℓ) ℚ L h4) h0
      rw [y1ToFuncField_y1JInvariant, map_zero] at h1
      exact y1JFunc_ne_zero ℚ L h4
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))) h1
    have hle : Submonoid.powers (y1JInvariant (ZLocAt ℓ) L) ≤
        nonZeroDivisors (Y1CoordRing (ZLocAt ℓ) L) := by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hjne)
    exact (IsLocalization.injective (Localization.Away (y1JInvariant (ZLocAt ℓ) L)) hle).nontrivial
  have hNonemptyU01 : Nonempty (Spec (.of (Localization.Away (y1JInvariant (ZLocAt ℓ) L)))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr hNontrivAway
  obtain ⟨u₀⟩ := hNonemptyU01
  have hConn0 : _root_.IsPreconnected (Set.range (x1ChartAffine L ℓ h4 hℓL)) :=
    isPreconnected_range (x1ChartAffine L ℓ h4 hℓL).continuous
  have hConn1 : _root_.IsPreconnected (Set.range (x1ChartInf L ℓ h4 hℓL)) :=
    isPreconnected_range (x1ChartInf L ℓ h4 hℓL).continuous
  have hInter : (Set.range (x1ChartAffine L ℓ h4 hℓL) ∩
      Set.range (x1ChartInf L ℓ h4 hℓL)).Nonempty := by
    refine ⟨x1ChartAffine L ℓ h4 hℓL (x1GlueInl L ℓ u₀), ⟨x1GlueInl L ℓ u₀, rfl⟩,
      ⟨x1GlueInr L ℓ h4 hℓL u₀, ?_⟩⟩
    exact ((Scheme.pushout_inl_eq_inr_iff (x1GlueInl L ℓ) (x1GlueInr L ℓ h4 hℓL) _ _).mpr
      ⟨u₀, rfl, rfl⟩).symm
  have hPre : _root_.IsPreconnected (Set.univ : Set (X1Model L ℓ h4 hℓL)) := by
    dsimp only [X1Model, x1ChartAffine, x1ChartInf] at hConn0 hConn1 hInter ⊢
    rw [← Scheme.range_pushout_inl_union_range_pushout_inr (x1GlueInl L ℓ) (x1GlueInr L ℓ h4 hℓL)]
    exact hConn0.union' hInter hConn1
  have : PreconnectedSpace (X1Model L ℓ h4 hℓL) := ⟨hPre⟩
  have : ConnectedSpace (X1Model L ℓ h4 hℓL) :=
    ⟨⟨x1ChartAffine L ℓ h4 hℓL (x1GlueInl L ℓ u₀)⟩⟩
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk (X1Model L ℓ h4 hℓL)

/-- `X₁(L)_{ℤ_{(ℓ)}}` is connected and integral. -/
instance isIntegral_x1Model (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] : IsIntegral (X1Model L ℓ h4 hℓL) :=
  isIntegral_x1Model_aux L ℓ h4 hℓL

/-- Over any field `k` whose algebraic closure `K` satisfies `IsDomain (Y1CoordRing K L)`, every
element of `Y1CoordRing k L` integral over `k` lies in `k`. -/
theorem exists_algebraMap_of_isIntegral_y1CoordRing {k K : Type} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (hLk : IsUnit (L : k))
    [IsDomain (Y1CoordRing K L)] {a : Y1CoordRing k L} (ha : _root_.IsIntegral k a) :
    ∃ c : k, algebraMap k (Y1CoordRing k L) c = a := by
  let aK : Y1CoordRing K L := y1CoordRingMap (algebraMap k K) L h4 a
  have haK : _root_.IsIntegral K aK := by
    obtain ⟨p, hpm, hp0⟩ := ha
    refine ⟨p.map (algebraMap k K), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap K (Y1CoordRing K L)).comp (algebraMap k K) =
        (y1CoordRingMap (algebraMap k K) L h4).comp (algebraMap k (Y1CoordRing k L)) := by
      ext x; exact (y1CoordRingMap_algebraMap (algebraMap k K) L h4 x).symm
    rw [hcomp, ← Polynomial.hom_eval₂, hp0, map_zero]
  obtain ⟨p, hpm, hp0⟩ := haK
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hprod : p = (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have h := hsplit.eq_prod_roots
    rwa [hpm.leadingCoeff, map_one, one_mul] at h
  have hprod0 : (p.roots.map fun r ↦ aK - algebraMap K (Y1CoordRing K L) r).prod = 0 := by
    have h1 := congrArg (Polynomial.eval₂ (algebraMap K (Y1CoordRing K L)) aK) hprod
    rw [hp0, Polynomial.eval₂_multiset_prod, Multiset.map_map] at h1
    simpa [Function.comp_def, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      using h1.symm
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  have haK_eq : aK = algebraMap K (Y1CoordRing K L) r := sub_eq_zero.mp hr
  let eBC := y1CoordRingBaseChangeEquiv k K L h4 hLk
  have htmul : (1 : K) ⊗ₜ[k] a = r ⊗ₜ[k] (1 : Y1CoordRing k L) := by
    apply eBC.injective
    rw [y1CoordRingBaseChangeEquiv_tmul, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul,
      map_one, mul_one]
    exact haK_eq
  -- Retract `K →ₗ[k] k` sending `1 ↦ 1`
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Submodule.span k {(1 : K)})
  let φ : K →ₗ[k] k :=
    (LinearEquiv.toSpanNonzeroSingleton k K (1 : K) one_ne_zero).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hq)
  have hφ1 : φ 1 = 1 := by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [Submodule.projectionOnto_apply_left hq ⟨1, Submodule.mem_span_singleton_self (1 : K)⟩]
    exact (LinearEquiv.toSpanNonzeroSingleton k K (1 : K) one_ne_zero).symm_apply_eq.mpr
      (by simp)
  have hret := congrArg (fun t ↦ TensorProduct.lid k (Y1CoordRing k L)
    (LinearMap.rTensor (Y1CoordRing k L) φ t)) htmul
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ1, one_smul] at hret
  exact ⟨φ r, by rw [hret, Algebra.smul_def, mul_one]⟩

/-- Global sections of `X₁(L)_{ℤ_{(ℓ)}}` are `ℤ_{(ℓ)}`. -/
theorem baseRingToGlobalSections_bijective_x1Model (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)] :
    Function.Bijective
      (Scheme.Modules.baseRingToGlobalSections (ZLocAt ℓ) (X1Model L ℓ h4 hℓL)) := by
  have : IsDomain (Y1CoordRing (ZLocAt ℓ) L) := isDomain_y1CoordRing_zLocAt L ℓ h4 hℓL
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let R₀ := ZLocAt ℓ
  let X := X1Model L ℓ h4 hℓL
  let φ₀ : Γ(X, ⊤) →+* Y1CoordRing R₀ L :=
    (Scheme.ΓSpecIso (.of (Y1CoordRing R₀ L))).hom.hom.comp (x1ChartAffine L ℓ h4 hℓL).appTop.hom
  have hφ₀_base : ∀ r : R₀, φ₀ (baseRingToGlobalSections R₀ X r) =
      algebraMap R₀ (Y1CoordRing R₀ L) r := fun r ↦ by
    have hcomp := x1ChartAffine_over L ℓ h4 hℓL
    change (Scheme.ΓSpecIso (.of (Y1CoordRing R₀ L))).hom
      ((x1ChartAffine L ℓ h4 hℓL).appTop (baseRingToGlobalSections R₀ X r)) = _
    rw [baseRingToGlobalSections_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← Category.assoc, ← Scheme.Hom.comp_appTop, hcomp,
      Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
    dsimp only [R₀]
    rw [Iso.inv_hom_id_apply]
    rfl
  have hφ₀_inj : Function.Injective φ₀ := by
    have : Nonempty (x1ChartAffine L ℓ h4 hℓL).opensRange := by
      have : Nonempty (Spec (.of (Y1CoordRing R₀ L))) :=
        PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
      exact ⟨⟨_, ⟨Classical.arbitrary _, rfl⟩⟩⟩
    have hres : Function.Injective (X.presheaf.map (homOfLE le_top :
        (x1ChartAffine L ℓ h4 hℓL).opensRange ⟶ ⊤).op) :=
      map_injective_of_isIntegral X (homOfLE le_top)
    have h1 : Function.Injective (x1ChartAffine L ℓ h4 hℓL).appTop := by
      have hnat := (x1ChartAffine L ℓ h4 hℓL).naturality
        (homOfLE le_top : (x1ChartAffine L ℓ h4 hℓL).opensRange ⟶ ⊤).op
      have hisoApp : IsIso ((x1ChartAffine L ℓ h4 hℓL).app (x1ChartAffine L ℓ h4 hℓL).opensRange) :=
        (x1ChartAffine L ℓ h4 hℓL).isIso_app _ le_rfl
      intro s₁ s₂ hs
      apply hres
      apply (ConcreteCategory.bijective_of_isIso
        ((x1ChartAffine L ℓ h4 hℓL).app (x1ChartAffine L ℓ h4 hℓL).opensRange)).1
      have hEq1 := ConcreteCategory.congr_hom hnat s₁
      have hEq2 := ConcreteCategory.congr_hom hnat s₂
      change (x1ChartAffine L ℓ h4 hℓL).app _ (X.presheaf.map _ s₁) =
        (Spec (.of (Y1CoordRing R₀ L))).presheaf.map _
          ((x1ChartAffine L ℓ h4 hℓL).appTop s₁) at hEq1
      change (x1ChartAffine L ℓ h4 hℓL).app _ (X.presheaf.map _ s₂) =
        (Spec (.of (Y1CoordRing R₀ L))).presheaf.map _
          ((x1ChartAffine L ℓ h4 hℓL).appTop s₂) at hEq2
      rw [hEq1, hEq2, hs]
    exact (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (Y1CoordRing R₀ L))).hom).1.comp h1
  refine ⟨fun r₁ r₂ h ↦ ?_, fun s ↦ ?_⟩
  · have h1 := congrArg φ₀ h
    rw [hφ₀_base, hφ₀_base] at h1
    have h2 := congrArg (y1ToFuncField R₀ ℚ L h4) h1
    rw [y1ToFuncField_algebraMap, y1ToFuncField_algebraMap] at h2
    exact IsFractionRing.injective R₀ ℚ ((algebraMap ℚ _).injective h2)
  · let : Algebra R₀ Γ(X, ⊤) := (baseRingToGlobalSections R₀ X).toAlgebra
    have hint_s : _root_.IsIntegral R₀ s :=
      Scheme.Modules.isIntegral_baseRingToGlobalSections X R₀ s
    let a : Y1CoordRing R₀ L := φ₀ s
    let φₐ : Γ(X, ⊤) →ₐ[R₀] Y1CoordRing R₀ L := { φ₀ with commutes' := hφ₀_base }
    have hint_a : _root_.IsIntegral R₀ a := hint_s.map φₐ
    let aℚ : Y1CoordRing ℚ L := y1CoordRingMap (algebraMap R₀ ℚ) L h4 a
    have hint_aℚ : _root_.IsIntegral ℚ aℚ := by
      obtain ⟨p, hpm, hp0⟩ := hint_a
      refine ⟨p.map (algebraMap R₀ ℚ), hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ (Y1CoordRing ℚ L)).comp (algebraMap R₀ ℚ) =
          (y1CoordRingMap (algebraMap R₀ ℚ) L h4).comp (algebraMap R₀ (Y1CoordRing R₀ L)) := by
        ext r; exact (y1CoordRingMap_algebraMap (algebraMap R₀ ℚ) L h4 r).symm
      rw [hcomp, ← Polynomial.hom_eval₂, hp0, map_zero]
    have : IsDomain (Y1CoordRing ℂ L) := isDomain_y1CoordRing_of_ringHom_complex (RingHom.id ℂ) L h4
    obtain ⟨q, hq⟩ := exists_algebraMap_of_isIntegral_y1CoordRing (k := ℚ) (K := ℂ) h4 hLℚ hint_aℚ
    have hq_int : _root_.IsIntegral R₀ q := by
      obtain ⟨p, hpm, hp0⟩ := hint_a
      refine ⟨p, hpm, ?_⟩
      apply (algebraMap ℚ (Y1CoordRing ℚ L)).injective
      rw [map_zero, Polynomial.hom_eval₂, hq]
      have hcomp : (algebraMap ℚ (Y1CoordRing ℚ L)).comp (algebraMap R₀ ℚ) =
          (y1CoordRingMap (algebraMap R₀ ℚ) L h4).comp (algebraMap R₀ (Y1CoordRing R₀ L)) := by
        ext r; exact (y1CoordRingMap_algebraMap (algebraMap R₀ ℚ) L h4 r).symm
      rw [hcomp, ← Polynomial.hom_eval₂, hp0, map_zero]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    refine ⟨r, hφ₀_inj ?_⟩
    rw [hφ₀_base]
    apply y1CoordRingMap_fractionRing_injective (R := R₀) (K := ℚ) h4
      (isUnit_natCast_zLocAt ℓ L hℓL)
    rw [y1CoordRingMap_algebraMap, hr, hq]

end SmoothModel

/-! ### 2. Elementary Zariski Connectedness of Fibers -/

section ZariskiConnectedness

private lemma globalSectionsSmul_app_apply {X : Scheme.{0}} (M : X.Modules) (r : Γ(X, ⊤))
    (U : X.Opens) (s : Γ(M, U)) :
    (M.globalSectionsSmul r).app U s = X.presheaf.map U.leTop.op r • s := by
  rw [globalSectionsSmul_app]; rfl

private lemma zero_hom_app_apply {X : Scheme.{0}} {M N : X.Modules} (U : X.Opens) (s : Γ(M, U)) :
    ((0 : M ⟶ N).app U) s = 0 := rfl

private lemma comp_hom_app_apply {X : Scheme.{0}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (U : X.Opens) (s : Γ(M, U)) :
    ((f ≫ g).app U) s = g.app U (f.app U s) := rfl

private lemma sheaf_map_zero {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens} (f : U ⟶ V) :
    M.val.map f.op 0 = 0 :=
  map_zero (M.val.map f.op).hom

private lemma sheaf_map_eqToHom_cancel {X : Scheme.{0}} (M : X.Modules) {U V : X.Opens}
    (h : U = V) (s : Γ(M, U)) :
    M.val.map (eqToHom h).op (M.val.map (eqToHom h.symm).op s) = s := by
  have := ConcreteCategory.congr_hom (M.val.map_comp (eqToHom h.symm).op (eqToHom h).op) s
  rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id, M.val.map_id] at this
  exact this.symm

/-- On a scheme flat over `Spec W`, multiplication by a `W`-regular element `π` on the structure
sheaf `𝒪_X` is a monomorphism. -/
private theorem mono_globalSectionsSmul_structureSheaf {W : Type} [CommRing W] {X : Scheme.{0}}
    [X.Over (Spec (.of W))] [Flat (X ↘ Spec (.of W))] {π : W} (hπ : IsSMulRegular W π) :
    Mono ((𝟙_ X.Modules).globalSectionsSmul (baseRingToGlobalSections W X π)) := by
  have hmono_app : ∀ U : X.Opens,
      Function.Injective
        (((𝟙_ X.Modules).globalSectionsSmul (baseRingToGlobalSections W X π)).app U) := by
    intro U s₁ s₂ hEq
    refine TopCat.Presheaf.section_ext X.sheaf U s₁ s₂ fun x hx ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
    have hVU' : V ≤ U := hVU
    have hEqV := congrArg (X.presheaf.map (homOfLE hVU').op) hEq
    rw [globalSectionsSmul_app_apply, globalSectionsSmul_app_apply] at hEqV
    let s₁' : Γ(X, U) := s₁
    let s₂' : Γ(X, U) := s₂
    change X.presheaf.map (homOfLE hVU').op
        (X.presheaf.map U.leTop.op (baseRingToGlobalSections W X π) * s₁') =
      X.presheaf.map (homOfLE hVU').op
        (X.presheaf.map U.leTop.op (baseRingToGlobalSections W X π) * s₂') at hEqV
    rw [map_mul, map_mul, ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp,
      show homOfLE hVU' ≫ U.leTop = V.leTop from Subsingleton.elim _ _] at hEqV
    let : Algebra W Γ(X, V) :=
      ((X.presheaf.map V.leTop.op).hom.comp (baseRingToGlobalSections W X)).toAlgebra
    have hflatV : Module.Flat W Γ(X, V) := by
      have hflatMap := HasRingHomProperty.appLE (P := @Flat) (X ↘ Spec (.of W)) inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
      let eW : W ≃+* Γ(Spec (.of W), ⊤) := (Scheme.ΓSpecIso (.of W)).symm.commRingCatIsoToRingEquiv
      have hcomp : algebraMap W Γ(X, V) =
          ((X ↘ Spec (.of W)).appLE ⊤ V le_top).hom.comp eW.toRingHom := by
        ext w
        change (X.presheaf.map V.leTop.op) (baseRingToGlobalSections W X w) =
          (X ↘ Spec (.of W)).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of W)).inv w)
        rw [baseRingToGlobalSections_apply]
        rfl
      rw [← RingHom.flat_algebraMap_iff, hcomp]
      exact RingHom.Flat.comp (RingHom.Flat.of_bijective eW.bijective) hflatMap
    have hinjV : Function.Injective (LinearMap.lsmul W Γ(X, V) π) := by
      have h1 : Function.Injective (LinearMap.rTensor Γ(X, V) (LinearMap.lsmul W W π)) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ hπ
      intro a b hab
      have h2 : LinearMap.rTensor Γ(X, V) (LinearMap.lsmul W W π) ((1 : W) ⊗ₜ[W] a) =
          LinearMap.rTensor Γ(X, V) (LinearMap.lsmul W W π) ((1 : W) ⊗ₜ[W] b) := by
        simp only [LinearMap.rTensor_tmul, LinearMap.lsmul_apply, smul_eq_mul, mul_one]
        have h3 : (1 : W) ⊗ₜ[W] (π • a) = (1 : W) ⊗ₜ[W] (π • b) :=
          congrArg (fun z : Γ(X, V) ↦ (1 : W) ⊗ₜ[W] z) hab
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one] at h3
        exact h3
      simpa using congrArg (TensorProduct.lid W Γ(X, V)) (h1 h2)
    have hVeq : X.presheaf.map (homOfLE hVU').op s₁' = X.presheaf.map (homOfLE hVU').op s₂' := by
      apply hinjV
      change algebraMap W Γ(X, V) π * _ = algebraMap W Γ(X, V) π * _
      exact hEqV
    have hg := congrArg (X.presheaf.germ V x hxV) hVeq
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU') x hxV s₁').symm.trans
      (hg.trans (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU') x hxV s₂'))
  refine ⟨fun {Z} g₁ g₂ h ↦ ?_⟩
  ext U x
  apply hmono_app U
  exact ConcreteCategory.congr_hom (congrArg (fun α : Z ⟶ _ ↦ α.app U) h) x

/-- Naturality of a morphism of `𝒪_X`-modules applied to a section over an open subset. -/
private lemma sheafHom_map_app {X : Scheme.{0}} {M N : X.Modules} (α : M ⟶ N)
    {U V : X.Opens} (f : U ⟶ V) (s : Γ(M, V)) :
    N.val.map f.op (α.app V s) = α.app U (M.val.map f.op s) :=
  (ConcreteCategory.congr_hom (α.val.naturality f.op) s).symm

/-- In a finite module over a Noetherian ring `W`, the `π`-power torsion is killed by a uniform
power `π^k`. -/
private theorem exists_pow_annihilate_torsion {W M : Type} [CommRing W] [IsNoetherianRing W]
    [AddCommGroup M] [Module W M] [Module.Finite W M] (π : W) :
    ∃ k : ℕ, ∀ (m : ℕ) (y : M), π ^ m • y = 0 → π ^ k • y = 0 := by
  let N : ℕ →o Submodule W M :=
    { toFun := fun n ↦
        { carrier := {y : M | π ^ n • y = 0}
          add_mem' := fun {a b} ha hb ↦ show π ^ n • (a + b) = 0 by
            rw [smul_add, ha, hb, add_zero]
          zero_mem' := smul_zero _
          smul_mem' := fun r {x} hx ↦ show π ^ n • (r • x) = 0 by
            rw [smul_comm, hx, smul_zero] }
      monotone' := fun m n hmn y hy ↦ show π ^ n • y = 0 by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [pow_add, mul_comm, mul_smul, hy, smul_zero] }
  have : IsNoetherian W M := isNoetherian_of_isNoetherianRing_of_finite W M
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance N
  refine ⟨k, fun m y hy ↦ ?_⟩
  have hmem : y ∈ N (max k m) := N.monotone (le_max_right k m) hy
  rw [← hk (max k m) (le_max_left k m)] at hmem
  exact hmem

/-- Transfer `IsAdicComplete` along a module linear equivalence. -/
theorem isAdicComplete_of_linearEquiv {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (I : Ideal R) (e : M ≃ₗ[R] N) [IsAdicComplete I M] :
    IsAdicComplete I N := by
  have hmem (n : ℕ) (x : M) : x ∈ (I ^ n • ⊤ : Submodule R M) ↔
      e x ∈ (I ^ n • ⊤ : Submodule R N) := by
    have hmap : (I ^ n • ⊤ : Submodule R M).map e.toLinearMap = (I ^ n • ⊤ : Submodule R N) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    constructor
    · intro hx; rw [← hmap]; exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← hmap] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact e.injective hyx ▸ hy
  rw [isAdicComplete_iff]
  refine ⟨⟨fun x hx ↦ ?_⟩, ⟨fun f hf ↦ ?_⟩⟩
  · have hx' : e.symm x = 0 := IsHausdorff.haus' (I := I) (e.symm x) fun n ↦ by
      rw [SModEq.zero]
      have h1 := SModEq.zero.mp (hx n)
      rw [← e.apply_symm_apply x, ← hmem n (e.symm x)] at h1
      exact h1
    simpa using congrArg e hx'
  · have hf' : ∀ {m n : ℕ}, m ≤ n →
        e.symm (f m) ≡ e.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R M)] := fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, hmem m, map_sub, e.apply_symm_apply, e.apply_symm_apply]
      exact SModEq.sub_mem.mp (hf hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n ↦ e.symm (f n)) hf'
    refine ⟨e L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem]
    have h1 := SModEq.sub_mem.mp (hL n)
    rw [hmem n, map_sub, e.apply_symm_apply] at h1
    exact h1

/-- **Zariski connectedness of the special fiber**: let `W` be a Noetherian complete local ring
with a non-unit nonzerodivisor `π`, and let `X ⟶ ℙ¹_W` be a finite morphism from a flat
`W`-scheme with `Γ(X, 𝒪_X) = W`. Then the fiber `Z = X ×_W (W / π)` is connected. -/
theorem connectedSpace_fiber_of_isFinite_to_projectiveLine {W : Type} [CommRing W]
    [IsNoetherianRing W] [IsLocalRing W] {π : W} (hπ_nu : ¬ IsUnit π) (hπ_reg : IsSMulRegular W π)
    [IsAdicComplete (Ideal.span {π}) W]
    {X : Scheme.{0}} [X.Over (Spec (.of W))] [Flat (X ↘ Spec (.of W))]
    (f : X ⟶ projectiveLine W) [IsFinite f] [f.IsOver (Spec (.of W))]
    (hΓ : Function.Bijective (baseRingToGlobalSections W X))
    {Z : Scheme.{0}} [Z.Over (Spec (.of (W ⧸ Ideal.span {π})))] {i : Z ⟶ X}
    (H : IsPullback i (Z ↘ Spec (.of (W ⧸ Ideal.span {π}))) (X ↘ Spec (.of W))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {π}))))) :
    ConnectedSpace Z := by
  let k := W ⧸ Ideal.span {π}
  let πX : Γ(X, ⊤) := baseRingToGlobalSections W X π
  have hi_closed : IsClosedImmersion i := by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {π})))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    exact MorphismProperty.of_isPullback H.flip inferInstance
  -- Image of `i` is the complement of `X.basicOpen πX`
  have hrange : Set.range i = (X.basicOpen πX : Set X)ᶜ := by
    have hrange_base :
        Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {π})))) =
        (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum W))ᶜ := by
      ext q
      let q' : PrimeSpectrum W := q
      change q' ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {π}))) ↔
        q' ∉ (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum W))
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not]
      constructor
      · rintro ⟨p, hp⟩
        rw [← hp]
        change Ideal.Quotient.mk (Ideal.span {π}) π ∈ p.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π)]
        exact p.asIdeal.zero_mem
      · intro hπq
        have hle : Ideal.span {π} ≤ q'.asIdeal :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπq)
        have hprime : (q'.asIdeal.map (Ideal.Quotient.mk (Ideal.span {π}))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker])
        refine ⟨⟨q'.asIdeal.map (Ideal.Quotient.mk (Ideal.span {π})), hprime⟩, ?_⟩
        ext x
        change Ideal.Quotient.mk (Ideal.span {π}) x ∈
          q'.asIdeal.map (Ideal.Quotient.mk (Ideal.span {π})) ↔ x ∈ q'.asIdeal
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hsub : x - y ∈ Ideal.span {π} :=
            Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
          simpa [sub_add_cancel] using q'.asIdeal.add_mem (hle hsub) hy
        · exact fun hx ↦ ⟨x, hx, rfl⟩
    have hpre : (X ↘ Spec (.of W)) ⁻¹'
        Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {π})))) =
        Set.range i := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, hq⟩ := hx
        obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x q hq.symm
        let e : Z ≅ Limits.pullback (X ↘ Spec (.of W))
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {π})))) :=
          H.isoPullback
        refine ⟨e.inv z, ?_⟩
        rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst, hz]
      · rintro ⟨z, rfl⟩
        exact ⟨(Z ↘ Spec (.of k)) z, by rw [← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply]⟩
    rw [← hpre, hrange_base]
    change ((X ↘ Spec (.of W)) ⁻¹' (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum W)))ᶜ = _
    congr 1
    have hpre_open : (X ↘ Spec (.of W)) ⁻¹ᵁ
        ((Spec (.of W)).basicOpen ((Scheme.ΓSpecIso (.of W)).inv π)) =
        X.basicOpen πX := by
      rw [Scheme.Hom.preimage_basicOpen]
      change X.basicOpen ((X ↘ Spec (.of W)).appTop ((Scheme.ΓSpecIso (.of W)).inv π)) = _
      rw [← baseRingToGlobalSections_apply W X π]
    rw [AlgebraicGeometry.basicOpen_eq_of_affine] at hpre_open
    exact congrArg SetLike.coe hpre_open
  -- Step 1: `Z` is nonempty (otherwise `πX` is a unit in `Γ(X, ⊤) ≃ W`)
  have hNonempty : Nonempty Z := by
    by_contra hEmp
    rw [not_nonempty_iff] at hEmp
    have htop : X.basicOpen πX = ⊤ := by
      apply SetLike.coe_injective
      have : Set.range i = ∅ := Set.range_eq_empty_iff.mpr hEmp
      rw [this] at hrange
      simpa using congrArg compl hrange.symm
    have huX : IsUnit πX := by
      have h := X.toRingedSpace.isUnit_res_basicOpen πX
      have hres : X.presheaf.map (eqToHom htop.symm).op
          (X.presheaf.map (X.basicOpen πX).leTop.op πX) = πX := by
        rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
        have : (eqToHom htop.symm : ⊤ ⟶ X.basicOpen πX) ≫ (X.basicOpen πX).leTop = 𝟙 ⊤ :=
          Subsingleton.elim _ _
        rw [← op_comp, this, op_id, X.presheaf.map_id, ConcreteCategory.id_apply]
      rw [← hres]
      exact h.map (X.presheaf.map (eqToHom htop.symm).op).hom
    let eW : W ≃+* Γ(X, ⊤) := RingEquiv.ofBijective (baseRingToGlobalSections W X) hΓ
    have hnu : IsUnit π := by
      have := huX.map eW.symm
      rwa [show eW.symm πX = π from eW.symm_apply_apply π] at this
    exact hπ_nu hnu
  -- Step 2: Suppose `Z = C₁ ⊔ C₂` is a nontrivial clopen decomposition
  rw [connectedSpace_iff_clopen]
  refine ⟨hNonempty, fun C₁ hC₁ ↦ ?_⟩
  by_contra hsplit
  push Not at hsplit
  obtain ⟨hC₁_non, hC₁_ntop⟩ := hsplit
  let C₂ : Set Z := C₁ᶜ
  have hC₂_non : C₂.Nonempty := Set.nonempty_compl.mpr hC₁_ntop
  have hcl₁ : IsClosed (i '' C₁) := hi_closed.isClosedEmbedding.isClosedMap C₁ hC₁.isClosed
  have hcl₂ : IsClosed (i '' C₂) :=
    hi_closed.isClosedEmbedding.isClosedMap C₂ hC₁.isOpen.isClosed_compl
  let U₁ : X.Opens := ⟨(i '' C₂)ᶜ, hcl₂.isOpen_compl⟩
  let U₂ : X.Opens := ⟨(i '' C₁)ᶜ, hcl₁.isOpen_compl⟩
  have hsup : U₁ ⊔ U₂ = ⊤ := by
    apply SetLike.coe_injective
    ext x
    change x ∈ (i '' C₂)ᶜ ∪ (i '' C₁)ᶜ ↔ x ∈ Set.univ
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_contra h
    push Not at h
    obtain ⟨⟨z₂, hz₂, rfl⟩, ⟨z₁, hz₁, heq⟩⟩ := h
    exact hz₂ (hi_closed.isClosedEmbedding.injective heq ▸ hz₁)
  have hinf : U₁ ⊓ U₂ = X.basicOpen πX := by
    apply SetLike.coe_injective
    ext x
    change x ∈ (i '' C₂)ᶜ ∩ (i '' C₁)ᶜ ↔ x ∈ (X.basicOpen πX : Set X)
    rw [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_compl_iff, ← not_or, ← Set.mem_union,
      ← Set.image_union, Set.compl_union_self, Set.image_univ, hrange, Set.mem_compl_iff, not_not]
  -- Step 3: Compatible global sections `g n ∈ Γ(𝒪_X / π^n, ⊤)` equal to `1` on `U₁` and `0` on `U₂`
  let M : X.Modules := 𝟙_ X.Modules
  have hmono : Mono (M.globalSectionsSmul πX) := mono_globalSectionsSmul_structureSheaf hπ_reg
  let Q (n : ℕ) : X.Modules := M.scalarPowerQuotient πX n
  let qmap (n : ℕ) : M ⟶ Q n := cokernel.π (M.globalSectionsSmul (πX ^ n))
  have hkill (n : ℕ) : (Q n).globalSectionsSmul (πX ^ n) = 0 := by
    rw [← cancel_epi (qmap n), Limits.comp_zero, ← globalSectionsSmul_naturality,
      cokernel.condition]
  have hzero_inf (n : ℕ) (s : Γ(Q n, U₁ ⊓ U₂)) : s = 0 := by
    have hu_base : IsUnit (X.presheaf.map (U₁ ⊓ U₂).leTop.op πX) := by
      have h := X.toRingedSpace.isUnit_res_basicOpen πX
      have hres : X.presheaf.map (U₁ ⊓ U₂).leTop.op πX =
          X.presheaf.map (eqToHom hinf).op
            (X.presheaf.map (X.basicOpen πX).leTop.op πX) := by
        rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]; rfl
      rw [hres]
      exact h.map (X.presheaf.map (eqToHom hinf).op).hom
    have hu : IsUnit (X.presheaf.map (U₁ ⊓ U₂).leTop.op (πX ^ n)) := by
      rw [map_pow]; exact hu_base.pow n
    have hsmul0 : X.presheaf.map (U₁ ⊓ U₂).leTop.op (πX ^ n) • s = 0 := by
      have h := congrArg (fun α : Q n ⟶ Q n ↦ α.app (U₁ ⊓ U₂) s) (hkill n)
      rw [globalSectionsSmul_app_apply, zero_hom_app_apply] at h
      exact h
    calc s = ((hu.unit⁻¹ : _) * (hu.unit : _)) • s := by simp
      _ = (hu.unit⁻¹ : _) • (X.presheaf.map (U₁ ⊓ U₂).leTop.op (πX ^ n) • s) := by
          rw [mul_smul]; congr 1
      _ = 0 := by rw [hsmul0, smul_zero]
  let cov : Bool → X.Opens := fun b ↦ cond b U₁ U₂
  have hcov : ⊤ ≤ ⨆ b, cov b := by rw [iSup_bool_eq]; exact hsup.ge
  let sf (n : ℕ) : ∀ b : Bool, Γ(Q n, cov b) := fun b ↦
    match b with
    | true => (qmap n).app U₁ (1 : Γ(X, U₁))
    | false => 0
  let F_Q (n : ℕ) : TopCat.Sheaf AddCommGrpCat X.toTopCat :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj (Q n)
  have hcompat (n : ℕ) : TopCat.Presheaf.IsCompatible (F_Q n).obj cov (sf n) := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · have hle : U₂ ⊓ U₁ = U₁ ⊓ U₂ := inf_comm U₂ U₁
      have h0 : ∀ s : Γ(Q n, U₂ ⊓ U₁), s = 0 := fun s ↦ by
        have h1 := hzero_inf n ((Q n).val.map (eqToHom hle.symm).op s)
        have h2 := congrArg ((Q n).val.map (eqToHom hle).op) h1
        rw [sheaf_map_eqToHom_cancel (Q n) hle s] at h2
        exact h2.trans (sheaf_map_zero (Q n) (eqToHom hle))
      exact (h0 _).trans (h0 _).symm
    · exact (hzero_inf n _).trans (hzero_inf n _).symm
    · rfl
  have hglue (n : ℕ) : ∃! g : Γ(Q n, ⊤),
      (Q n).val.map U₁.leTop.op g = (qmap n).app U₁ (1 : Γ(X, U₁)) ∧
      (Q n).val.map U₂.leTop.op g = 0 := by
    obtain ⟨g, hg_spec, hg_uniq⟩ := TopCat.Sheaf.existsUnique_gluing' (F := F_Q n) (U := cov)
      ⊤ (fun b ↦ (cov b).leTop) hcov (sf n) (hcompat n)
    refine ⟨g, ⟨hg_spec true, hg_spec false⟩, fun g' ⟨h1, h2⟩ ↦ hg_uniq g' fun b ↦ ?_⟩
    cases b
    · exact h2
    · exact h1
  choose g hg_spec hg_uniq using hglue
  have hg_compat (n : ℕ) :
      (M.scalarPowerQuotientTransition πX n.le_succ).app ⊤ (g (n + 1)) = g n := by
    apply hg_uniq n
    constructor
    · dsimp only [Q]
      rw [sheafHom_map_app (M.scalarPowerQuotientTransition πX n.le_succ) U₁.leTop (g (n + 1)),
        (hg_spec (n + 1)).1]
      exact ConcreteCategory.congr_hom
        (congrArg (fun α : M ⟶ Q n ↦ α.app U₁)
          (M.π_comp_scalarQuotientTransition (pow_dvd_pow πX n.le_succ))) (1 : Γ(X, U₁))
    · dsimp only [Q]
      rw [sheafHom_map_app (M.scalarPowerQuotientTransition πX n.le_succ) U₂.leTop (g (n + 1)),
        (hg_spec (n + 1)).2]
      exact map_zero ((M.scalarPowerQuotientTransition πX n.le_succ).app U₂).hom
  -- Step 4: Lift `(g n)` to a global section `eΓ ∈ Γ(X, ⊤)` via formal-section comparison
  let x (n : ℕ) : Cohomology (Q n) 0 := (cohomologyZeroEquiv (Q n)).symm (g n)
  have hx (n : ℕ) :
      cohomologyMapLinear (M.scalarPowerQuotientTransition πX n.le_succ) 0 (x (n + 1)) = x n := by
    apply (cohomologyZeroEquiv (Q n)).injective
    rw [coe_cohomologyMapLinear]
    have hfun := cohomologyZeroEquiv_naturality (M.scalarPowerQuotientTransition πX n.le_succ)
      (x (n + 1))
    rw [cohomologyFunctor_map] at hfun
    change cohomologyZeroEquiv (Q n)
      (cohomologyMap (M.scalarPowerQuotientTransition πX n.le_succ) 0 (x (n + 1))) = _ at hfun
    rw [hfun, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact hg_compat n
  have hH1_fin : Module.Finite W (Cohomology M 1) :=
    finite_cohomology_of_isFinite_to_projectiveLine W f M 1
  obtain ⟨k₀, hk₀⟩ := exists_pow_annihilate_torsion (W := W) (M := Cohomology M 1) π
  have hkX : ∀ (m : ℕ) (y : Cohomology M 1), πX ^ m • y = 0 → πX ^ k₀ • y = 0 := by
    intro m y hy
    have hbase (r : ℕ) (z : Cohomology M 1) : πX ^ r • z = π ^ r • z := by
      rw [← map_pow, base_smul_cohomology]
    rw [hbase] at hy ⊢
    exact hk₀ m y hy
  have hcomp0 : IsAdicComplete (Ideal.span {πX}) (Cohomology M 0) := by
    let eW : W ≃+* Γ(X, ⊤) := RingEquiv.ofBijective (baseRingToGlobalSections W X) hΓ
    have hI : Ideal.span {πX} = (Ideal.span {π}).map eW.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    have hcompΓ : IsAdicComplete (Ideal.span {πX}) Γ(M, ⊤) := by
      rw [hI]
      exact (IsAdicComplete.congr_ringEquiv (Ideal.span {π}) eW).mpr inferInstance
    exact isAdicComplete_of_linearEquiv (Ideal.span {πX}) (cohomologyZeroLinearEquiv M).symm
  obtain ⟨y, hy, -⟩ :=
    M.existsUnique_cohomologyMapLinear_eq_of_isAdicComplete πX 0 x hx hkX
  let eΓ : Γ(X, ⊤) := cohomologyZeroEquiv M y
  obtain ⟨e, he⟩ := hΓ.2 eΓ
  have he1 : (qmap 1).app ⊤ eΓ = g 1 := by
    have h1 := congrArg (cohomologyZeroEquiv (Q 1)) (hy 1)
    rw [coe_cohomologyMapLinear] at h1
    have hfun := cohomologyZeroEquiv_naturality (qmap 1) y
    rw [cohomologyFunctor_map] at hfun
    change cohomologyZeroEquiv (Q 1) (cohomologyMap (qmap 1) 0 y) =
      (qmap 1).app ⊤ (cohomologyZeroEquiv M y) at hfun
    rw [hfun, AddEquiv.apply_symm_apply] at h1
    exact h1
  -- Step 5: Map `Q 1 ⟶ i_* 𝒪_Z` via `cokernel.desc` and contradict locality of `W`
  let η : M ⟶ (pushforward i).obj (𝟙_ Z.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  have hη_app (U : X.Opens) (s : Γ(M, U)) : η.app U s = i.app U s := rfl
  have hη0 : M.globalSectionsSmul (πX ^ 1) ≫ η = 0 := by
    ext U s
    rw [pow_one]
    let s' : Γ(X, U) := s
    have hLHS : ((M.globalSectionsSmul πX ≫ η).app U) s =
        i.app U (X.presheaf.map U.leTop.op πX * s') := by
      rw [comp_hom_app_apply, hη_app, globalSectionsSmul_app_apply]
      rfl
    have hRHS : ((0 : M ⟶ (pushforward i).obj (𝟙_ Z.Modules)).app U) s = 0 :=
      zero_hom_app_apply U s
    rw [hLHS, hRHS, map_mul]
    have hπZ : i.appTop πX = 0 := by
      rw [show πX = baseRingToGlobalSections W X π from rfl, baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, H.w, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
      have : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {π})))).appTop
          ((Scheme.ΓSpecIso (.of W)).inv π) = 0 := by
        have hmk := ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {π})))).symm π
        rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hmk
        rw [hmk]
        change (Scheme.ΓSpecIso (.of k)).inv (Ideal.Quotient.mk (Ideal.span {π}) π) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π), map_zero]
      rw [this, map_zero]
    have hnat := ConcreteCategory.congr_hom (i.naturality U.leTop.op) πX
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
    change i.app U (X.presheaf.map U.leTop.op πX) = Z.presheaf.map _ (i.appTop πX) at hnat
    rw [hnat, hπZ, map_zero, zero_mul]
    rfl
  let φZ : Q 1 ⟶ (pushforward i).obj (𝟙_ Z.Modules) := cokernel.desc _ η hη0
  have hφZ_comp : qmap 1 ≫ φZ = η := cokernel.π_desc _ _ _
  have hadd : e + (1 - e) = 1 := add_sub_cancel e 1
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with hu | hu
  · obtain ⟨z₂, hz₂⟩ := hC₂_non
    have hz₂U₂ : i z₂ ∈ U₂ := fun hmem ↦ by
      obtain ⟨z₁, hz₁, heq⟩ := hmem
      exact hz₂ (hi_closed.isClosedEmbedding.injective heq ▸ hz₁)
    have hres_eΓ : (qmap 1).app U₂ (M.val.map U₂.leTop.op eΓ) = 0 := by
      rw [← sheafHom_map_app (qmap 1) U₂.leTop eΓ, he1, (hg_spec 1).2]
      rfl
    have hzeroZ : i.app U₂ (X.presheaf.map U₂.leTop.op eΓ) = 0 := by
      have h := congrArg (φZ.app U₂) hres_eΓ
      rw [map_zero] at h
      have hfac : φZ.app U₂ ((qmap 1).app U₂ (M.val.map U₂.leTop.op eΓ)) =
          η.app U₂ (M.val.map U₂.leTop.op eΓ) :=
        ConcreteCategory.congr_hom (congrArg (fun α : M ⟶ _ ↦ α.app U₂) hφZ_comp)
          (M.val.map U₂.leTop.op eΓ)
      rw [hfac] at h
      exact h
    have huZ : IsUnit (i.app U₂ (X.presheaf.map U₂.leTop.op eΓ)) := by
      rw [← he]
      exact ((hu.map (baseRingToGlobalSections W X)).map (X.presheaf.map U₂.leTop.op).hom).map
        (i.app U₂).hom
    rw [hzeroZ] at huZ
    have h10 : (1 : Γ(Z, i ⁻¹ᵁ U₂)) = 0 := isUnit_zero_iff.mp huZ |>.symm
    have hstalk := congrArg (Z.presheaf.germ (i ⁻¹ᵁ U₂) z₂ hz₂U₂) h10
    rw [map_one, map_zero] at hstalk
    exact one_ne_zero hstalk
  · obtain ⟨z₁, hz₁⟩ := hC₁_non
    have hz₁U₁ : i z₁ ∈ U₁ := fun hmem ↦ by
      obtain ⟨z₂, hz₂, heq⟩ := hmem
      exact hz₂ (hi_closed.isClosedEmbedding.injective heq.symm ▸ hz₁)
    have hres_1e : (qmap 1).app U₁ (M.val.map U₁.leTop.op ((1 : Γ(X, ⊤)) - eΓ)) = 0 := by
      let one₁ : Γ(M, U₁) := (1 : Γ(X, U₁))
      let eΓ₁ : Γ(M, U₁) := M.val.map U₁.leTop.op eΓ
      have hsub : M.val.map U₁.leTop.op ((1 : Γ(X, ⊤)) - eΓ) = one₁ - eΓ₁ := by
        change X.presheaf.map U₁.leTop.op (1 - eΓ) =
          (1 : Γ(X, U₁)) - X.presheaf.map U₁.leTop.op eΓ
        rw [map_sub, map_one]
      rw [hsub, map_sub]
      change (qmap 1).app U₁ one₁ - (qmap 1).app U₁ (M.val.map U₁.leTop.op eΓ) = 0
      rw [← sheafHom_map_app (qmap 1) U₁.leTop eΓ, he1, (hg_spec 1).1, sub_self]
    have hzeroZ : i.app U₁ (X.presheaf.map U₁.leTop.op (1 - eΓ)) = 0 := by
      have h := congrArg (φZ.app U₁) hres_1e
      rw [map_zero] at h
      have hfac : φZ.app U₁ ((qmap 1).app U₁ (M.val.map U₁.leTop.op ((1 : Γ(X, ⊤)) - eΓ))) =
          η.app U₁ (M.val.map U₁.leTop.op ((1 : Γ(X, ⊤)) - eΓ)) :=
        ConcreteCategory.congr_hom (congrArg (fun α : M ⟶ _ ↦ α.app U₁) hφZ_comp)
          (M.val.map U₁.leTop.op ((1 : Γ(X, ⊤)) - eΓ))
      rw [hfac] at h
      exact h
    have huZ : IsUnit (i.app U₁ (X.presheaf.map U₁.leTop.op (1 - eΓ))) := by
      rw [← he, ← map_one (baseRingToGlobalSections W X), ← map_sub]
      exact ((hu.map (baseRingToGlobalSections W X)).map (X.presheaf.map U₁.leTop.op).hom).map
        (i.app U₁).hom
    rw [hzeroZ] at huZ
    have h10 : (1 : Γ(Z, i ⁻¹ᵁ U₁)) = 0 := isUnit_zero_iff.mp huZ |>.symm
    have hstalk := congrArg (Z.presheaf.germ (i ⁻¹ᵁ U₁) z₁ hz₁U₁) h10
    rw [map_one, map_zero] at hstalk
    exact one_ne_zero hstalk

end ZariskiConnectedness

end PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
