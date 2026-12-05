module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Scheme-Theoretic Bézout's Theorem for Projective Plane Curves

This module formalizes the scheme-theoretic Bézout theorem on $\mathbb{P}^2_k$ over an arbitrary
field $k$ for arbitrary (possibly singular, reducible, or nonreduced) projective plane curves
$C_G = \mathrm{Proj}(k[X_0, X_1, X_2]/(G))$.

## Main declarations

- `TauCeti.AlgebraicGeometry.projectivePlane`, `TauCeti.AlgebraicGeometry.projectivePlaneIsoMvProj`,
  `TauCeti.AlgebraicGeometry.projectivePlaneTwistingSheaf`,
  `TauCeti.AlgebraicGeometry.projectivePlaneHypersurfaceDivisor`: the projective plane
  $\mathbb{P}^2_R = \mathrm{Proj}(\mathrm{Sym}_R(R^3))$, its isomorphism with
  $\mathrm{Proj}(R[X_0, X_1, X_2])$, its twisting line bundles $\mathcal{O}_{\mathbb{P}^2}(n)$,
  and the effective Cartier divisor cut out by any nonzero homogeneous polynomial $H$.
- `TauCeti.AlgebraicGeometry.projectivePlaneCurve.closedImmersion`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.topologicalKrullDim_le_one`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.subsingleton_cohomology_of_two_le`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.eulerCharBelow_closedImmersion_twistingSheaf`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.intersectionNumber_projectivePlaneTwistingSheaf`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.finrank_sections_hypersurface_intersection`:
  closed immersion $\iota_G : C_G \hookrightarrow \mathbb{P}^2_k$, properness, Krull dimension
  $\le 1$, Grothendieck $H^q = 0$ ($q \ge 2$) via a two-open linear cover over $\overline{k}$ and
  flat base change, exact-sequence Euler characteristic identity, the scheme-theoretic Bézout
  formula $([\mathcal{O}_{\mathbb{P}^2_k}(d_2)] \cdot C_G)_k = d_1 d_2$, and proper effective
  Cartier intersection $\dim_k \Gamma(D_H \cap C_G, \mathcal{O}_{D_H \cap C_G}) = d_1 d_2$.
-/

public section

namespace TauCeti.AlgebraicGeometry
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.TopologicalSpace
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

section ProjectivePlaneModels
variable (R : Type u) [CommRing R]

/-- **The projective plane** $\mathbb{P}^2_R = \mathrm{Proj}(\mathrm{Sym}_R(R^3))$. -/
noncomputable abbrev projectivePlane : Scheme.{u} :=
  Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R))

private noncomputable abbrev planeSymEquiv :
    _root_.SymmetricAlgebra R (Fin 3 → R) ≃ₐ[R] MvPolynomial (Fin 3) R :=
  _root_.SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 3))

private noncomputable def symToMvGraded :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 3) R where
  __ := (planeSymEquiv R).toRingHom
  map_mem {n x} hx := (MvPolynomial.mem_homogeneousSubmodule n _).mpr
    ((_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Fin 3 → R)
      (Pi.basisFun R (Fin 3)) n x).mpr hx)

private noncomputable def mvToSymGraded : MvPolynomial.homogeneousSubmodule (Fin 3) R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R) where
  __ := (planeSymEquiv R).symm.toRingHom
  map_mem {n p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [← _root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (Fin 3 → R)
      (Pi.basisFun R (Fin 3)) n]; simpa using hp

private lemma rightInverse_symToMvGraded :
    Function.RightInverse (symToMvGraded R) (mvToSymGraded R) := (planeSymEquiv R).symm_apply_apply

private lemma leftInverse_symToMvGraded :
    Function.LeftInverse (symToMvGraded R) (mvToSymGraded R) := (planeSymEquiv R).apply_symm_apply

/-- Canonical isomorphism `projectivePlane R ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R)`.
-/
noncomputable def projectivePlaneIsoMvProj :
    projectivePlane R ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  Proj.mapIso (mvToSymGraded R) (symToMvGraded R)
    (rightInverse_symToMvGraded R) (leftInverse_symToMvGraded R)

/-- The twisting invertible sheaf $\mathcal{O}_{\mathbb{P}^2_R}(n)$ ($n \in \mathbb{Z}$) on
`projectivePlane R`. -/
noncomputable abbrev projectivePlaneTwistingSheaf (n : ℤ) : InvertibleSheaf (projectivePlane R) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R)) n,
    inferInstance⟩

/-- Definitional unfolding of `projectivePlaneTwistingSheaf R n`. -/
lemma projectivePlaneTwistingSheaf_def (n : ℤ) : projectivePlaneTwistingSheaf R n =
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R)) n,
        inferInstance⟩ := by rfl

/-- The underlying $\mathcal{O}_{\mathbb{P}^2_R}$-module of `projectivePlaneTwistingSheaf R n`. -/
lemma projectivePlaneTwistingSheaf_obj (n : ℤ) : (projectivePlaneTwistingSheaf R n).obj =
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R)) n := by rfl
end ProjectivePlaneModels

section HypersurfaceDivisors
variable {k : Type u} [Field k]
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)
private noncomputable def symFormOfHomogeneous {d : ℕ} {H : MvPolynomial (Fin 3) k}
    (hH : H.IsHomogeneous d) : 𝒜 d :=
  ⟨(planeSymEquiv k).symm H, by
    rw [← _root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k (Fin 3 → k)
      (Pi.basisFun k (Fin 3)) d]; simpa using hH⟩

/-- Global section of $\mathcal{O}_{\mathbb{P}^2_k}(d)$ associated to a degree-$d$ homogeneous
polynomial $H \in k[X_0, X_1, X_2]$. -/
noncomputable def projectivePlaneSection {d : ℕ} {H : MvPolynomial (Fin 3) k}
    (hH : H.IsHomogeneous d) : Γ((projectivePlaneTwistingSheaf k d).obj, ⊤) :=
  Proj.toTwistingSheaf 𝒜 rfl ⊤ (symFormOfHomogeneous hH)

private lemma projectivePlaneSection_ne_zero {d : ℕ} {H : MvPolynomial (Fin 3) k}
    (hH : H.IsHomogeneous d) (hH0 : H ≠ 0) : projectivePlaneSection hH ≠ 0 := fun hz ↦ by
  have hbij := TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top d (Pi.basisFun k (Fin 3))
  have hs0 : symFormOfHomogeneous hH = 0 := hbij.1 (hz.trans (map_zero _).symm)
  have heq := congrArg (fun z : 𝒜 d ↦ planeSymEquiv k z.1) hs0
  exact hH0 (by simpa [symFormOfHomogeneous] using heq)

/-- The ideal sheaf $I_H = \mathcal{O}_{\mathbb{P}^2_k}(-D_H)$ on `projectivePlane k` cut out by a
degree-$d$ homogeneous polynomial $H \in k[X_0, X_1, X_2]$. -/
noncomputable def projectivePlaneHypersurfaceDivisor {d : ℕ} {H : MvPolynomial (Fin 3) k}
    (hH : H.IsHomogeneous d) : (projectivePlane k).IdealSheafData :=
  (projectivePlaneTwistingSheaf k d).zeroLocusIdealSheaf (projectivePlaneSection hH)

/-- Definitional unfolding of `projectivePlaneHypersurfaceDivisor hH` as the zero-locus ideal sheaf
of `projectivePlaneSection hH`. -/
lemma projectivePlaneHypersurfaceDivisor_def {d : ℕ} {H : MvPolynomial (Fin 3) k}
    (hH : H.IsHomogeneous d) :
    projectivePlaneHypersurfaceDivisor hH =
      (projectivePlaneTwistingSheaf k d).zeroLocusIdealSheaf (projectivePlaneSection hH) := by rfl

/-- Every nonzero homogeneous polynomial $H \in k[X_0, X_1, X_2]$ of degree $d$ cuts out an
effective Cartier divisor on $\mathbb{P}^2_k$. -/
theorem isEffectiveCartier_projectivePlaneHypersurfaceDivisor {d : ℕ} {H : MvPolynomial (Fin 3) k}
    (hH : H.IsHomogeneous d) (hH0 : H ≠ 0) :
    (projectivePlaneHypersurfaceDivisor hH).IsEffectiveCartier :=
  (InvertibleSheaf.isRegularSection_iff_ne_zero.mpr
    (projectivePlaneSection_ne_zero hH hH0)).isEffectiveCartier_zeroLocusIdealSheaf

/-- In $\mathrm{Pic}(\mathbb{P}^2_k)$, the ideal sheaf class of a degree-$d$ hypersurface divisor is
$[\mathcal{O}_{\mathbb{P}^2_k}(d)]^{-1}$. -/
@[simp, grind =] theorem mk_toInvertibleSheaf_projectivePlaneHypersurfaceDivisor {d : ℕ}
    {H : MvPolynomial (Fin 3) k} (hH : H.IsHomogeneous d) (hH0 : H ≠ 0) :
    LineBundleClass.mk
        (isEffectiveCartier_projectivePlaneHypersurfaceDivisor hH hH0).toInvertibleSheaf =
      (LineBundleClass.mk (projectivePlaneTwistingSheaf k d))⁻¹ :=
  (InvertibleSheaf.isRegularSection_iff_ne_zero.mpr
    (projectivePlaneSection_ne_zero hH hH0)).mk_toInvertibleSheaf_zeroLocusIdealSheaf

/-- In $\mathrm{Pic}(\mathbb{P}^2_k)$, `([I_H])⁻¹ = [𝒪(d)]`. -/
theorem inv_mk_toInvertibleSheaf_projectivePlaneHypersurfaceDivisor {d : ℕ}
    {H : MvPolynomial (Fin 3) k} (hH : H.IsHomogeneous d) (hH0 : H ≠ 0) :
    (LineBundleClass.mk
        (isEffectiveCartier_projectivePlaneHypersurfaceDivisor hH hH0).toInvertibleSheaf)⁻¹ =
      LineBundleClass.mk (projectivePlaneTwistingSheaf k d) := by
  rw [mk_toInvertibleSheaf_projectivePlaneHypersurfaceDivisor hH hH0, inv_inv]

private noncomputable def planeStdCoord (i : Fin 3) : _root_.SymmetricAlgebra k (Fin 3 → k) :=
  _root_.SymmetricAlgebra.ι k (Fin 3 → k) (Pi.basisFun k (Fin 3) i)

private lemma planeStdCoord_mem (i : Fin 3) : planeStdCoord (k := k) i ∈ 𝒜 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin 3 → k) _

variable (k) in
private noncomputable def planeStdAffineOpen (i : Fin 3) : (projectivePlane k).affineOpens :=
  ⟨Proj.basicOpen 𝒜 (planeStdCoord i),
    Proj.isAffineOpen_basicOpen _ _ (planeStdCoord_mem i) one_pos⟩

private lemma planeStdAffineOpen_coe_le (i : Fin 3) :
    (planeStdAffineOpen k i).1 ≤ Proj.basicOpen 𝒜 (planeStdCoord i) := le_rfl

private lemma iSup_planeStdAffineOpen : ⨆ i : Fin 3, (planeStdAffineOpen k i).1 = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k (Fin 3 → k)
    (Pi.basisFun k (Fin 3)) (Pi.basisFun k (Fin 3)).span_eq

private noncomputable def chartHypGenerator {d : ℕ} {H : MvPolynomial (Fin 3) k}
    (hH : H.IsHomogeneous d) (i : Fin 3) : Γ(projectivePlane k, planeStdAffineOpen k i) :=
  Proj.awayToSection 𝒜 (planeStdCoord i) (Away.mk 𝒜 (planeStdCoord_mem i) d
    (symFormOfHomogeneous hH).1
    (by simpa only [smul_eq_mul, mul_one] using (symFormOfHomogeneous hH).2))

private lemma ideal_projectivePlaneHypersurfaceDivisor_stdAffineOpen {d : ℕ}
    {H : MvPolynomial (Fin 3) k} (hH : H.IsHomogeneous d) (i : Fin 3) :
    (projectivePlaneHypersurfaceDivisor hH).ideal (planeStdAffineOpen k i) =
      Ideal.span {chartHypGenerator hH i} := by
  let U := planeStdAffineOpen k i
  let hU : U.1 ≤ Proj.basicOpen 𝒜 (planeStdCoord i) := planeStdAffineOpen_coe_le i
  let t : _root_.SheafOfModules.free (R := (projectivePlane k).ringCatSheaf.over U.1) PUnit ≅
      (projectivePlaneTwistingSheaf k d).obj.over U.1 :=
    TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫
      Proj.twistingSheaf.chartIso (d : ℤ) (planeStdCoord i) (planeStdCoord_mem i)
  rw [projectivePlaneHypersurfaceDivisor_def,
    (projectivePlaneTwistingSheaf k d).zeroLocusIdealSheaf_ideal_eq_span t U le_rfl]
  have hgen : (projectivePlaneTwistingSheaf k d).obj.presheaf.map U.1.leTop.op
      (projectivePlaneSection hH) =
      chartHypGenerator hH i • Proj.twistingSheaf.chartGenerator (d : ℤ) (planeStdCoord i)
        (planeStdCoord_mem i) U.1 hU :=
    (Proj.res_toTwistingSheaf rfl (Proj.basicOpen 𝒜 (planeStdCoord i)).leTop
      (symFormOfHomogeneous hH)).trans
      (Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator d (symFormOfHomogeneous hH)
        (planeStdCoord_mem i))
  rw [hgen, LinearEquiv.map_smul, smul_eq_mul]
  let e := trivializationCoordinate (projectivePlaneTwistingSheaf k d).obj t (homOfLE le_rfl)
  set u := e (Proj.twistingSheaf.chartGenerator (d : ℤ) (planeStdCoord i)
    (planeStdCoord_mem i) U.1 hU)
  let φ : Γ(projectivePlane k, U) ≃ₗ[Γ(projectivePlane k, U)] Γ(projectivePlane k, U) :=
    (Proj.twistingSheaf.chartSectionsLinearEquiv (d : ℤ) (planeStdCoord i)
      (planeStdCoord_mem i) U.1 hU).trans e
  have hφ1 : φ 1 = u := by
    rw [LinearEquiv.trans_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]
  have hu : IsUnit u := IsUnit.of_mul_eq_one (φ.symm 1) <| by
    calc u * φ.symm 1 = φ.symm 1 • φ 1 := by rw [hφ1, smul_eq_mul, mul_comm]
      _ = φ (φ.symm 1 • 1) := (φ.map_smul (φ.symm 1) 1).symm
      _ = 1 := by rw [smul_eq_mul, mul_one, φ.apply_symm_apply]
  exact Ideal.span_singleton_mul_right_unit hu (chartHypGenerator hH i)
end HypersurfaceDivisors

namespace projectivePlaneCurve
section ClosedImmersion
variable {R : Type u} [CommRing R] {d₁ : ℕ} {G : MvPolynomial (Fin 3) R}

/-- Graded quotient homomorphism `R[X₀, X₁, X₂] →+*ᵍ R[X₀, X₁, X₂] ⧸ (G)`. -/
noncomputable def mvQuotGraded (hG : G.IsHomogeneous d₁) :
    MvPolynomial.homogeneousSubmodule (Fin 3) R →+*ᵍ (ideal hG).quotientGrading where
  __ := Ideal.Quotient.mk (ideal hG).toIdeal
  map_mem {_ p} hp := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    ((MvPolynomial.mem_homogeneousSubmodule _ p).mp hp)

/-- Surjective graded homomorphism `Sym_R(R³) →+*ᵍ R[X₀, X₁, X₂] ⧸ (G)`. -/
noncomputable def symQuotGraded (hG : G.IsHomogeneous d₁) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 3 → R) →+*ᵍ (ideal hG).quotientGrading :=
  (mvQuotGraded hG).comp (symToMvGraded R)

/-- `symQuotGraded hG` is surjective. -/
theorem symQuotGraded_surjective (hG : G.IsHomogeneous d₁) :
    Function.Surjective (symQuotGraded hG) := fun q ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨(planeSymEquiv R).symm p,
    congrArg (Ideal.Quotient.mk (ideal hG).toIdeal) (leftInverse_symToMvGraded R p)⟩

/-- Canonical closed immersion $\iota_G : C_G = \mathrm{Proj}(R[X_0, X_1, X_2]/(G)) \hookrightarrow
\mathbb{P}^2_R$ of a projective plane curve into `projectivePlane R`. -/
noncomputable def closedImmersion (hG : G.IsHomogeneous d₁) :
    projectivePlaneCurve hG ⟶ projectivePlane R :=
  Proj.map (symQuotGraded hG)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (symQuotGraded_surjective hG))

/-- Definitional unfolding of `closedImmersion hG` as `Proj.map (symQuotGraded hG) _`. -/
lemma closedImmersion_def (hG : G.IsHomogeneous d₁) :
    closedImmersion hG = Proj.map (symQuotGraded hG)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (symQuotGraded_surjective hG)) := by rfl

/-- `closedImmersion hG` is a closed immersion of schemes over any commutative ring $R$. -/
instance instIsClosedImmersionClosedImmersion (hG : G.IsHomogeneous d₁) :
    IsClosedImmersion (closedImmersion hG) :=
  Proj.isClosedImmersion_map _ _ (symQuotGraded_surjective hG)

/-- `closedImmersion hG` commutes with the structural morphisms to $\mathrm{Spec}(R)$. -/
instance instIsOverClosedImmersion (hG : G.IsHomogeneous d₁) :
    (closedImmersion hG).IsOver (Spec (.of R)) where
  comp_over := by
    rw [closedImmersion_def, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def,
      HomogeneousIdeal.over_proj_quotientGrading]
    exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext <| by
      simp [symQuotGraded, symToMvGraded, mvQuotGraded, GradedRingHom.gradedZeroRingHom,
        IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 3) R)]

/-- Canonical closed immersion of `projectivePlaneCurve hG` into `Proj
(MvPolynomial.homogeneousSubmodule (Fin 3) R)`. -/
noncomputable def closedImmersionMvProj (hG : G.IsHomogeneous d₁) :
    projectivePlaneCurve hG ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  closedImmersion hG ≫ (projectivePlaneIsoMvProj R).hom

/-- Definitional unfolding of `closedImmersionMvProj hG` as `closedImmersion hG` composed with
`projectivePlaneIsoMvProj R`. -/
lemma closedImmersionMvProj_def (hG : G.IsHomogeneous d₁) :
    closedImmersionMvProj hG = closedImmersion hG ≫ (projectivePlaneIsoMvProj R).hom := by rfl

/-- `closedImmersionMvProj hG` is a closed immersion over any commutative ring $R$. -/
instance instIsClosedImmersionClosedImmersionMvProj (hG : G.IsHomogeneous d₁) :
    IsClosedImmersion (closedImmersionMvProj hG) := by
  rw [closedImmersionMvProj_def]; infer_instance
end ClosedImmersion

section FieldBezout
variable {k : Type u} [Field k] {d₁ : ℕ} {G : MvPolynomial (Fin 3) k}
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)

/-- Over any field $k$, `projectivePlaneCurve hG` is proper over $\mathrm{Spec}(k)$. -/
theorem isProper_over_spec (hG : G.IsHomogeneous d₁) :
    IsProper (projectivePlaneCurve hG ↘ Spec (.of k)) := inferInstance

private lemma appLE_awayToSection_stdCoord (hG : G.IsHomogeneous d₁) (i : Fin 3)
    (z : Away 𝒜 (planeStdCoord i)) :
    (closedImmersion hG).appLE (planeStdAffineOpen k i)
        (Proj.basicOpen (ideal hG).quotientGrading (symQuotGraded hG (planeStdCoord i))) le_rfl
        (Proj.awayToSection 𝒜 (planeStdCoord i) z) =
      Proj.awayToSection (ideal hG).quotientGrading (symQuotGraded hG (planeStdCoord i))
        (Away.map (symQuotGraded hG) (planeStdCoord i) z) :=
  congr($(Proj.awayToSection_comp_appLE (symQuotGraded hG)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (symQuotGraded_surjective hG))
    (planeStdCoord_mem i)) z)

private lemma exists_pow_mul_eq_zero_of_away_map_eq_zero (hG : G.IsHomogeneous d₁) (i : Fin 3)
    {m : ℕ} {r : _root_.SymmetricAlgebra k (Fin 3 → k)} (hr : r ∈ 𝒜 (m • 1))
    (h0 : Away.map (symQuotGraded hG) (planeStdCoord i)
      (Away.mk 𝒜 (planeStdCoord_mem i) m r hr) = 0) :
    ∃ N : ℕ, (symQuotGraded hG (planeStdCoord i)) ^ N * symQuotGraded hG r = 0 := by
  rw [Away.map_mk, HomogeneousLocalization.ext_iff_val, Away.val_mk,
    HomogeneousLocalization.val_zero, ← Localization.mk_zero 1, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at h0
  obtain ⟨⟨_, ⟨N, rfl⟩⟩, hN⟩ := h0; simp only [OneMemClass.coe_one, one_mul, mul_zero] at hN
  exact ⟨N, hN⟩

/-- `(closedImmersion hG).ker` coincides with `projectivePlaneHypersurfaceDivisor hG`. -/
theorem ker_closedImmersion (hG : G.IsHomogeneous d₁) :
    (closedImmersion hG).ker = projectivePlaneHypersurfaceDivisor hG := by
  refine le_antisymm (Scheme.IdealSheafData.le_of_iSup_eq_top (planeStdAffineOpen k)
      iSup_planeStdAffineOpen fun i ↦ ?_)
    (Scheme.IdealSheafData.le_of_iSup_eq_top (planeStdAffineOpen k)
      iSup_planeStdAffineOpen fun i ↦ ?_)
  · rw [ideal_projectivePlaneHypersurfaceDivisor_stdAffineOpen hG i, Scheme.Hom.ker_apply]
    intro f hf
    let isoA := Proj.basicOpenIsoAway 𝒜 (planeStdCoord i) (planeStdCoord_mem i) one_pos
    let isoB := Proj.basicOpenIsoAway (ideal hG).quotientGrading
      (symQuotGraded hG (planeStdCoord i))
      (Graded.map_mem (symQuotGraded hG) (planeStdCoord_mem i)) one_pos
    obtain ⟨z, rfl⟩ := isoA.commRingCatIsoToRingEquiv.surjective f
    obtain ⟨m, r, hr, rfl⟩ := Away.mk_surjective 𝒜 (planeStdCoord_mem i) z
    have hmap0 : Away.map (symQuotGraded hG) (planeStdCoord i)
        (Away.mk 𝒜 (planeStdCoord_mem i) m r hr) = 0 :=
      isoB.commRingCatIsoToRingEquiv.injective
        (((appLE_awayToSection_stdCoord hG i _).symm.trans (RingHom.mem_ker.mp hf)).trans
          (map_zero _).symm)
    obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero_of_away_map_eq_zero hG i hr hmap0
    rw [← map_pow, ← map_mul] at hN
    let e := planeSymEquiv k
    obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp
      ((toIdeal_ideal hG) ▸ Ideal.Quotient.eq_zero_iff_mem.mp hN)
    change e (planeStdCoord i ^ N * r) = G * Q at hQ
    have hdeg_lhs : (e (planeStdCoord i ^ N * r)).IsHomogeneous (N + m) := by
      rw [_root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k (Fin 3 → k)
        (Pi.basisFun k (Fin 3)) (N + m)]
      exact SetLike.mul_mem_graded (by simpa using SetLike.pow_mem_graded N (planeStdCoord_mem i))
        (by simpa only [smul_eq_mul, mul_one] using hr)
    have hcomp := congrArg (MvPolynomial.homogeneousComponent (N + m)) hQ
    rw [MvPolynomial.homogeneousComponent_eq_self hdeg_lhs, mul_comm G Q,
      hG.homogeneousComponent_mul_right Q (N + m)] at hcomp
    split_ifs at hcomp with hdle
    · let qsym := e.symm (MvPolynomial.homogeneousComponent (N + m - d₁) Q)
      have hqsym : qsym ∈ 𝒜 ((N + m - d₁) • 1) := by
        rw [smul_eq_mul, mul_one,
          ← _root_.SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k (Fin 3 → k)
            (Pi.basisFun k (Fin 3))]
        simpa [qsym, e] using MvPolynomial.homogeneousComponent_isHomogeneous (N + m - d₁) Q
      have hmul_sym : planeStdCoord i ^ N * r = (symFormOfHomogeneous hG).1 * qsym :=
        e.injective (by rw [hcomp, mul_comm, map_mul]; simp [symFormOfHomogeneous, qsym, e])
      refine Ideal.mem_span_singleton.mpr ⟨Proj.awayToSection 𝒜 (planeStdCoord i)
        (Away.mk 𝒜 (planeStdCoord_mem i) (N + m - d₁) qsym hqsym), ?_⟩
      refine (congrArg (Proj.awayToSection 𝒜 (planeStdCoord i))
        (HomogeneousLocalization.val_injective _ ?_)).trans
        (map_mul (Proj.awayToSection 𝒜 (planeStdCoord i)).hom _ _)
      rw [Away.val_mk, HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, ← pow_add,
        Nat.add_sub_of_le hdle]
      calc planeStdCoord i ^ (N + m) * r
          = planeStdCoord i ^ m * (planeStdCoord i ^ N * r) := by rw [pow_add]; ring
        _ = planeStdCoord i ^ m * ((symFormOfHomogeneous hG).1 * qsym) := by rw [hmul_sym]
    · have hzero : (_root_.SymmetricAlgebra.ι k (Fin 3 → k) (Pi.basisFun k (Fin 3) i)) ^ N * r =
          0 := e.injective (hcomp.trans e.map_zero.symm)
      have hr0 : r = 0 := ((_root_.SymmetricAlgebra.isRegular_ι_basis (Pi.basisFun k (Fin 3)) i).pow
        N).left.mul_left_eq_zero_iff.mp hzero
      have hz0 : Away.mk 𝒜 (planeStdCoord_mem i) m r hr = 0 := HomogeneousLocalization.val_injective
        _ (by rw [Away.val_mk, hr0, Localization.mk_zero, HomogeneousLocalization.val_zero])
      rw [hz0, map_zero]; exact Ideal.zero_mem _
  · rw [ideal_projectivePlaneHypersurfaceDivisor_stdAffineOpen hG i,
      Ideal.span_singleton_le_iff_mem, Scheme.Hom.ker_apply, RingHom.mem_ker]
    have hG0_quot : symQuotGraded hG (symFormOfHomogeneous hG).1 = 0 := by
      change Ideal.Quotient.mk (ideal hG).toIdeal (planeSymEquiv k (symFormOfHomogeneous hG).1) = 0
      simp [symFormOfHomogeneous, toIdeal_ideal, Ideal.Quotient.eq_zero_iff_mem]
    have hmk0 : Away.map (symQuotGraded hG) (planeStdCoord i)
        (Away.mk 𝒜 (planeStdCoord_mem i) d₁ (symFormOfHomogeneous hG).1
          (by simpa only [smul_eq_mul, mul_one] using (symFormOfHomogeneous hG).2)) = 0 :=
      HomogeneousLocalization.val_injective _ (by
        rw [Away.map_mk, Away.val_mk, hG0_quot, Localization.mk_zero,
          HomogeneousLocalization.val_zero])
    exact (appLE_awayToSection_stdCoord hG i _).trans (by rw [hmk0, map_zero]; rfl)

/-- When $G \ne 0$, `(closedImmersion hG).ker` is an effective Cartier divisor on $\mathbb{P}^2_k$.
-/
theorem isEffectiveCartier_ker_closedImmersion (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) :
    (closedImmersion hG).ker.IsEffectiveCartier := by
  rw [ker_closedImmersion hG]; exact isEffectiveCartier_projectivePlaneHypersurfaceDivisor hG hG0

/-- Every nonzero homogeneous polynomial $G \in k[X_0, X_1, X_2]$ of degree $1 \le d_1$ cuts out a
nonempty projective plane curve `projectivePlaneCurve hG`. -/
theorem nonempty_of_pos (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) (hd₁ : 1 ≤ d₁) :
    Nonempty (projectivePlaneCurve hG) := by
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG0
  have hs_deg : s.degree = d₁ := by
    rw [Finsupp.degree_eq_weight_one]; exact hG (MvPolynomial.mem_support_iff.mp hs)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, s j ≠ 0 := by
    by_contra! hall; have h0 : s.degree = 0 := by simp [Finsupp.degree_eq_sum, hall]
    omega
  let i : Fin 3 := j + 1
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (show j ≠ i by fin_cases j <;> decide)
  let s' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)
  have hs'0 : s' ≠ 0 := fun h0 ↦ hj (by simpa [s', hl] using DFunLike.congr_fun h0 l)
  have hcoeff : (TauCeti.dehomogenize i G).coeff s' ≠ 0 := by
    rw [TauCeti.coeff_dehomogenize_of_isHomogeneous hG i hs_deg]
    exact MvPolynomial.mem_support_iff.mp hs
  have hnot_unit : ¬ IsUnit (TauCeti.dehomogenize i G) := by
    rw [MvPolynomial.isUnit_iff]
    exact fun ⟨_, hnil⟩ ↦ hcoeff (IsNilpotent.eq_zero (hnil s' hs'0))
  have hne_top : Ideal.span {TauCeti.dehomogenize i G} ≠ ⊤ := fun htop ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := (1 : _)))
    exact hnot_unit (IsUnit.of_mul_eq_one q hq.symm)
  have : Nontrivial (MvPolynomial (Fin 2) k ⧸ Ideal.span {TauCeti.dehomogenize i G}) :=
    Ideal.Quotient.nontrivial_iff.mpr hne_top
  let U := Proj.basicOpen (ideal hG).quotientGrading
    (Ideal.Quotient.mk (ideal hG).toIdeal (MvPolynomial.X i))
  have hsec : Nontrivial Γ(projectivePlaneCurve hG, U) :=
    (chartSectionsEquiv hG i).toEquiv.nontrivial
  by_contra hemp; rw [not_nonempty_iff] at hemp
  have hempty_open : U = ⊥ := TopologicalSpace.Opens.ext (Set.eq_empty_of_isEmpty _)
  rw [hempty_open] at hsec; exact @not_subsingleton _ hsec inferInstance

/-- Every projective plane curve cut out by $G \ne 0$ has topological Krull dimension $\le 1$. -/
theorem topologicalKrullDim_le_one (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) :
    topologicalKrullDim (projectivePlaneCurve hG) ≤ 1 := by
  rcases isEmpty_or_nonempty (projectivePlaneCurve hG) with hemp | hne
  · simp [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  · let isoSub : projectivePlaneCurve hG ≅ (closedImmersion hG).ker.subscheme :=
      asIso (closedImmersion hG).toImage
    have hdim_eq : topologicalKrullDim (projectivePlaneCurve hG) =
        topologicalKrullDim (projectivePlaneHypersurfaceDivisor hG).subscheme := by
      rw [← ker_closedImmersion hG]
      exact isoSub.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    have : Nonempty (projectivePlaneHypersurfaceDivisor hG).subscheme := by
      rw [← ker_closedImmersion hG]; exact Nonempty.map isoSub.hom hne
    have hdrop := (isEffectiveCartier_projectivePlaneHypersurfaceDivisor
      hG hG0).topologicalKrullDim_subscheme_add_one_le
    have hamb :=
      TauCeti.SymmetricAlgebra.topologicalKrullDim_proj_add_one_le_finrank (M := Fin 3 → k) k
    rw [Module.finrank_fin_fun] at hamb; rw [hdim_eq]
    cases h : topologicalKrullDim (projectivePlaneHypersurfaceDivisor hG).subscheme with
    | bot => exact bot_le
    | coe d =>
      rw [h] at hdrop
      have hsum : (d : WithBot ℕ∞) + 1 + 1 ≤ ((3 : ℕ) : WithBot ℕ∞) :=
        (add_le_add_left hdrop 1).trans hamb
      cases d with
      | top =>
        change ((⊤ + 1 + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((3 : ℕ∞) : WithBot ℕ∞) at hsum
        exact absurd (WithBot.coe_le_coe.mp hsum) (by simp)
      | coe m =>
        change (((m + 1 + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((3 : ℕ) : ℕ∞) : WithBot ℕ∞) at hsum
        have hm3 : m + 1 + 1 ≤ 3 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hsum)
        exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))

private lemma relativeDimensionLE_one' (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) :
    RelativeDimensionLE 1 (projectivePlaneCurve hG ↘ Spec (.of k)) :=
  (relativeDimensionLE_iff_of_field _).mpr (topologicalKrullDim_le_one hG hG0)

private noncomputable def planeQuotBaseChangeAlgHom (S : Type u) [CommRing S] [Algebra k S]
    (hG : G.IsHomogeneous d₁) :
    (MvPolynomial (Fin 3) k ⧸ (ideal hG).toIdeal) →ₐ[k]
      (MvPolynomial (Fin 3) S ⧸ (ideal (hG.map (algebraMap k S))).toIdeal) :=
  Ideal.quotientMapₐ _ (MvPolynomial.mapAlgHom (Algebra.ofId k S)) (by
    rw [toIdeal_ideal, toIdeal_ideal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.subset_span rfl)

private noncomputable def planeQuotBaseChangeGraded (S : Type u) [CommRing S] [Algebra k S]
    (hG : G.IsHomogeneous d₁) :
    (ideal hG).quotientGrading →+*ᵍ (ideal (hG.map (algebraMap k S))).quotientGrading where
  __ := (planeQuotBaseChangeAlgHom S hG).toRingHom
  map_mem hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      (((MvPolynomial.mem_homogeneousSubmodule _ p).mp hp).map (algebraMap k S))

private lemma isBaseChange_planeQuotBaseChangeAlgHom (S : Type u) [CommRing S] [Algebra k S]
    (hG : G.IsHomogeneous d₁) :
    IsBaseChange S (planeQuotBaseChangeAlgHom S hG).toLinearMap := by
  let I := (ideal hG).toIdeal; let J := (ideal (hG.map (algebraMap k S))).toIdeal
  let fwd : TensorProduct k S (MvPolynomial (Fin 3) k ⧸ I) →ₐ[S] (MvPolynomial (Fin 3) S ⧸ J) :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) (planeQuotBaseChangeAlgHom S hG)
      fun _ _ ↦ mul_comm _ _
  let evalS : MvPolynomial (Fin 3) S →ₐ[S] TensorProduct k S (MvPolynomial (Fin 3) k ⧸ I) :=
    MvPolynomial.aeval fun j ↦ (1 : S) ⊗ₜ[k] Ideal.Quotient.mk I (MvPolynomial.X j)
  have heval_map : (evalS.restrictScalars k).comp (MvPolynomial.mapAlgHom (Algebra.ofId k S)) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k I) := by ext j; simp [evalS]
  have hker : J ≤ RingHom.ker evalS.toRingHom := by
    have hmkG : Ideal.Quotient.mk I G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [show I = Ideal.span {G} from toIdeal_ideal hG]; exact Ideal.subset_span rfl)
    rw [show J = Ideal.span {G.map (algebraMap k S)} from toIdeal_ideal _,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simpa [hmkG] using DFunLike.congr_fun heval_map G
  let inv : (MvPolynomial (Fin 3) S ⧸ J) →ₐ[S] TensorProduct k S (MvPolynomial (Fin 3) k ⧸ I) :=
    Ideal.Quotient.liftₐ J evalS hker
  have hfwd_one (a : MvPolynomial (Fin 3) k ⧸ I) :
      fwd (1 ⊗ₜ[k] a) = planeQuotBaseChangeAlgHom S hG a :=
    (Algebra.TensorProduct.lift_tmul _ _ _ 1 a).trans (by rw [map_one, one_mul])
  have h1 : fwd.comp inv = AlgHom.id S _ :=
    AlgHom.toRingHom_injective (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
      (fun s ↦ by simp only [RingHom.comp_apply, AlgHom.coe_toRingHom,
        ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]) fun j ↦ by
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply]
      change fwd (evalS (MvPolynomial.X j)) = _
      rw [MvPolynomial.aeval_X, hfwd_one, planeQuotBaseChangeAlgHom, Ideal.quotient_map_mkₐ,
        Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X,
        AlgHom.id_apply]))
  have h2 : inv.comp fwd = AlgHom.id S _ :=
    Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.toRingHom_injective
      (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
        (fun r ↦ by simp only [RingHom.comp_apply, AlgHom.coe_toRingHom,
          ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]) fun j ↦ by
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply]
        rw [hfwd_one, planeQuotBaseChangeAlgHom, Ideal.quotient_map_mkₐ,
          Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
        exact MvPolynomial.aeval_X _ j)))
  exact IsBaseChange.of_equiv (AlgEquiv.ofAlgHom fwd inv h1 h2).toLinearEquiv hfwd_one

private lemma exists_two_basicOpen_cover_of_infinite [Infinite k] (hG : G.IsHomogeneous d₁)
    (hG0 : G ≠ 0) (hd₁ : 1 ≤ d₁) :
    ∃ a : Fin 2 → MvPolynomial (Fin 3) k ⧸ (ideal hG).toIdeal,
      (∀ j, a j ∈ (ideal hG).quotientGrading 1) ∧
      ⨆ j ∈ (Finset.univ : Finset (Fin 2)),
        Proj.basicOpen (ideal hG).quotientGrading (a j) = ⊤ := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → k, MvPolynomial.eval v G ≠ 0 := by
    by_contra! hall; exact hG0 (MvPolynomial.funext_iff.mpr fun v ↦ by simp [hall v])
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, v r ≠ 0 := by
    by_contra! hv0; have hvz : v = 0 := funext hv0
    rw [hvz, MvPolynomial.eval_zero, hG.constantCoeff_eq_zero (by omega)] at hv; exact hv rfl
  let b : Fin 3 → k := (v r)⁻¹ • v
  have hbr : b r = 1 := by simp [b, inv_mul_cancel₀ hr]
  have hbG : MvPolynomial.eval b G ≠ 0 := by
    dsimp only [b]; rw [hG.eval_smul (v r)⁻¹ v]
    exact mul_ne_zero (pow_ne_zero d₁ (inv_ne_zero hr)) hv
  let L : Fin 2 → MvPolynomial (Fin 3) k :=
    fun j ↦ MvPolynomial.X (r.succAbove j) - MvPolynomial.C (b (r.succAbove j)) * MvPolynomial.X r
  have hL_hom (j : Fin 2) : (L j).IsHomogeneous 1 := (MvPolynomial.isHomogeneous_X k _).sub
    ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X k r))
  let a : Fin 2 → MvPolynomial (Fin 3) k ⧸ (ideal hG).toIdeal :=
    fun j ↦ Ideal.Quotient.mk (ideal hG).toIdeal (L j)
  refine ⟨a, fun j ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (hL_hom j), ?_⟩
  simp only [Finset.mem_univ, iSup_true]; refine top_le_iff.mp fun x _ ↦ ?_
  rw [TopologicalSpace.Opens.mem_iSup]; by_contra! hx
  let xp : ProjectiveSpectrum (ideal hG).quotientGrading := x
  have hmemL (j : Fin 2) : a j ∈ xp.asHomogeneousIdeal := by by_contra hnot; exact hx j hnot
  let q : MvPolynomial (Fin 3) k →+*
      (MvPolynomial (Fin 3) k ⧸ (ideal hG).toIdeal) ⧸ xp.asHomogeneousIdeal.toIdeal :=
    (Ideal.Quotient.mk xp.asHomogeneousIdeal.toIdeal).comp (Ideal.Quotient.mk (ideal hG).toIdeal)
  have hqX (i : Fin 3) : q (MvPolynomial.X i) = q (MvPolynomial.X r) * q (MvPolynomial.C (b i)) :=
    Fin.succAboveCases r (by rw [hbr, map_one, map_one, mul_one]) (fun j ↦ by
      have h0 : q (L j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hmemL j)
      dsimp only [L] at h0; rw [map_sub, map_mul, sub_eq_zero] at h0; rw [h0, mul_comm]) i
  have hqG0 : q G = 0 := by
    have hG_mk0 : Ideal.Quotient.mk (ideal hG).toIdeal G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [toIdeal_ideal]; exact Ideal.mem_span_singleton_self G)
    exact (RingHom.comp_apply _ _ G).trans (by rw [hG_mk0, map_zero])
  have hqG_eval : q G = q (MvPolynomial.X r) ^ d₁ * q (MvPolynomial.C (MvPolynomial.eval b G)) := by
    have hq_eq : MvPolynomial.eval₂ (q.comp MvPolynomial.C) (q ∘ MvPolynomial.X) G = q G :=
      (MvPolynomial.eval₂_comp_left q MvPolynomial.C MvPolynomial.X G).symm.trans
        (congrArg q (MvPolynomial.eval₂_eta G))
    rw [← hq_eq, show (q ∘ MvPolynomial.X) =
      fun i ↦ q (MvPolynomial.X r) * q (MvPolynomial.C (b i)) from funext hqX, hG.eval₂_const_mul]
    congr 1; rw [MvPolynomial.eval_eq', ← RingHom.comp_apply q MvPolynomial.C, map_sum,
      MvPolynomial.eval₂_eq']
    simp only [map_mul, map_prod, map_pow]; rfl
  have hunit : IsUnit (q (MvPolynomial.C (MvPolynomial.eval b G))) :=
    (IsUnit.mk0 (MvPolynomial.eval b G) hbG).map (q.comp MvPolynomial.C)
  have hpow0 : q (MvPolynomial.X r) ^ d₁ = 0 := hunit.mul_left_eq_zero.mp (hqG_eval.symm.trans hqG0)
  have : IsDomain ((MvPolynomial (Fin 3) k ⧸ (ideal hG).toIdeal) ⧸ xp.asHomogeneousIdeal.toIdeal) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr xp.isPrime
  have hXr0 : q (MvPolynomial.X r) = 0 := IsNilpotent.eq_zero ⟨d₁, hpow0⟩
  have hallX (i : Fin 3) : Ideal.Quotient.mk (ideal hG).toIdeal (MvPolynomial.X i) ∈
      xp.asHomogeneousIdeal.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; change q (MvPolynomial.X i) = 0
    rw [hqX i, hXr0, zero_mul]
  have hx_top : x ∈ (⊤ : (Proj (ideal hG).quotientGrading).Opens) := trivial
  rw [← HomogeneousIdeal.iSup_basicOpen_eq_top (ideal hG),
    TopologicalSpace.Opens.mem_iSup] at hx_top
  obtain ⟨i, hi⟩ := hx_top; exact hi (hallX i)

/-- **Grothendieck $1$-dimensional cohomology vanishing on `projectivePlaneCurve hG`**: for any
nonzero homogeneous $G \in k[X_0, X_1, X_2]$, every quasi-coherent module $M$ on $C_G$ satisfies
$H^q(C_G, M) = 0$ for all $q \ge 2$. -/
theorem subsingleton_cohomology_of_two_le (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0)
    (M : (projectivePlaneCurve hG).Modules) [M.IsQuasicoherent] {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (Cohomology M q) := by
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · let c := G.coeff 0
    have hc : G = MvPolynomial.C c :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree hG0)
    have hc0 : c ≠ 0 := fun h0 ↦ hG0 (hc.trans (by rw [h0, map_zero]))
    have htop_ideal : (ideal hG).toIdeal = ⊤ := by
      rw [toIdeal_ideal, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
      exact ⟨MvPolynomial.C c⁻¹, by rw [hc, ← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
    have : IsEmpty (projectivePlaneCurve hG) := ⟨fun x ↦ x.isPrime.ne_top <|
      (Ideal.eq_top_iff_one _).mpr <| by
        have h1 : (1 : MvPolynomial (Fin 3) k ⧸ (ideal hG).toIdeal) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (htop_ideal ▸ Submodule.mem_top)
        exact h1 ▸ x.asHomogeneousIdeal.toIdeal.zero_mem⟩
    have : (projectivePlaneCurve hG).IsSeparated := inferInstance
    have hbot : (⊥ : (projectivePlaneCurve hG).Opens) = ⊤ := TopologicalSpace.Opens.ext
      (Set.eq_empty_of_isEmpty (⊤ : Set (projectivePlaneCurve hG))).symm
    refine subsingleton_cohomology_of_isAffineOpen_of_card_le M (Finset.singleton_nonempty ())
      (fun _ ↦ ⊥) (fun _ _ ↦ isAffineOpen_bot _) ?_ q (by simpa using le_trans (by decide) hq)
    simp [hbot]
  · let K := AlgebraicClosure k
    have hGK0 : G.map (algebraMap k K) ≠ 0 := fun h0 ↦
      hG0 (MvPolynomial.map_injective _ (algebraMap k K).injective (h0.trans (map_zero _).symm))
    let hGK := hG.map (algebraMap k K)
    obtain ⟨a, ha, hcov⟩ := exists_two_basicOpen_cover_of_infinite hGK hGK0 hd₁
    let g : projectivePlaneCurve hGK ⟶ projectivePlaneCurve hG :=
      Proj.map (planeQuotBaseChangeGraded K hG)
        (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ (planeQuotBaseChangeGraded K hG)
          (planeQuotBaseChangeAlgHom K hG).commutes (isBaseChange_planeQuotBaseChangeAlgHom K hG))
    have Hpb : IsPullback g (projectivePlaneCurve hGK ↘ Spec (.of K))
        (projectivePlaneCurve hG ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
      Proj.isPullback_map_of_isBaseChange (ideal hG).quotientGrading
        (planeQuotBaseChangeGraded K hG) (planeQuotBaseChangeAlgHom K hG).commutes
        (isBaseChange_planeQuotBaseChangeAlgHom K hG)
    have : CompactSpace (projectivePlaneCurve hG) :=
      QuasiCompact.compactSpace_of_compactSpace (projectivePlaneCurve hG ↘ Spec (.of k))
    have : IsSeparated (terminal.from (projectivePlaneCurve hG)) := by
      rw [← terminal.comp_from (projectivePlaneCurve hG ↘ Spec (.of k))]; infer_instance
    have hsubK : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) q) :=
      Scheme.Hom.subsingleton_cohomology_of_card_le_of_isAffineHom_to_proj (𝟙 _)
        Finset.univ_nonempty a (fun j _ ↦ ⟨1, one_pos, ha j⟩) hcov _ q (by simpa using hq)
    have hsub_ten : Subsingleton (TensorProduct k K (Cohomology M q)) :=
      (cohomologyBaseChangeLinearEquiv Hpb M q).toEquiv.subsingleton_congr.mpr hsubK
    let bV := Module.Basis.ofVectorSpace k (Cohomology M q)
    refine subsingleton_iff_forall_eq 0 |>.mpr fun v ↦ bV.ext_elem fun idx ↦ ?_
    let φ : TensorProduct k K (Cohomology M q) →ₗ[k] K :=
      (TensorProduct.rid k K).toLinearMap.comp ((bV.coord idx).lTensor K)
    have hφ0 : φ (1 ⊗ₜ[k] v) = algebraMap k K 0 := by
      rw [hsub_ten.elim (1 ⊗ₜ[k] v) 0, map_zero, map_zero]
    have hφ_eval : φ (1 ⊗ₜ[k] v) = algebraMap k K (bV.repr v idx) := by
      simp [φ, Module.Basis.coord_apply, Algebra.smul_def]
    simp only [map_zero]; exact (algebraMap k K).injective (hφ_eval.symm.trans hφ0)

private noncomputable def pushforwardUnitIsoOfIsIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] :
    _root_.SheafOfModules.unit Y.ringCatSheaf ≅
      (Scheme.Modules.pushforward g).obj (_root_.SheafOfModules.unit X.ringCatSheaf) := by
  let u : _root_.SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward g).obj (_root_.SheafOfModules.unit X.ringCatSheaf) :=
    _root_.SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  have : Mono u := (_root_.SheafOfModules.forget _).mono_of_mono_map <|
    _root_.PresheafOfModules.mono_of_injective fun U ↦
      (ConcreteCategory.bijective_of_isIso (g.app U.unop)).1
  have : Epi u := Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U _ ↦
    (ConcreteCategory.bijective_of_isIso (g.app U)).2
  have : IsIso u := isIso_of_mono_of_epi u; exact asIso u

private noncomputable def planeCurveTensorSeq (hG : G.IsHomogeneous d₁) (m : ℤ) :
    ShortComplex (projectivePlane k).Modules :=
  (ShortComplex.mk _ _ (closedImmersion hG).ker.sheafι_toPushforwardSubscheme).map
    (tensorLeft (Proj.twistingSheaf 𝒜 m))

private lemma shortExact_planeCurveTensorSeq (hG : G.IsHomogeneous d₁) (m : ℤ) :
    (planeCurveTensorSeq hG m).ShortExact := by
  let L := projectivePlaneTwistingSheaf k m
  have : (Proj.twistingSheaf 𝒜 m).IsLocallyFree := L.isLocallyFree_obj
  have : (Proj.twistingSheaf 𝒜 m).IsFiniteType := L.isFiniteType_obj
  exact (closedImmersion hG).ker.shortExact_tensor_toPushforwardSubscheme _

private noncomputable def planeCurveTensorSeqX₁Iso (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0)
    (m : ℤ) : (planeCurveTensorSeq hG m).X₁ ≅ Proj.twistingSheaf 𝒜 (m - d₁) := by
  have hI := isEffectiveCartier_ker_closedImmersion hG hG0
  have hcov : ⨆ i : ULift.{u} (Fin 3), Proj.basicOpen 𝒜 (planeStdCoord i.down) = ⊤ :=
    (Equiv.ulift.iSup_comp (g := fun i ↦ Proj.basicOpen 𝒜 (planeStdCoord i))).trans
      (iSup_planeStdAffineOpen (k := k))
  have hzpow (n : ℤ) : LineBundleClass.mk (projectivePlaneTwistingSheaf k n) =
      LineBundleClass.mk (projectivePlaneTwistingSheaf k 1) ^ n :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow (fun i : ULift.{u} (Fin 3) ↦ planeStdCoord i.down)
      (fun i ↦ planeStdCoord_mem i.down) hcov n
  have hmkI : LineBundleClass.mk hI.toInvertibleSheaf =
      (LineBundleClass.mk (projectivePlaneTwistingSheaf k d₁))⁻¹ :=
    (LineBundleClass.mk_toInvertibleSheaf_congr hI
      (isEffectiveCartier_projectivePlaneHypersurfaceDivisor hG hG0)
      (ker_closedImmersion hG)).trans
      (mk_toInvertibleSheaf_projectivePlaneHypersurfaceDivisor hG hG0)
  have hprod : LineBundleClass.mk (InvertibleSheaf.tensorProduct
      (projectivePlaneTwistingSheaf k m) hI.toInvertibleSheaf) =
      LineBundleClass.mk (projectivePlaneTwistingSheaf k (m - d₁)) := by
    rw [LineBundleClass.mk_tensorProduct, hmkI, hzpow m, hzpow d₁, hzpow (m - d₁), sub_eq_add_neg,
      zpow_add, zpow_neg]
  exact eqToIso (congrArg (Proj.twistingSheaf 𝒜 m ⊗ ·) hI.toInvertibleSheaf_obj.symm) ≪≫
    (InvertibleSheaf.tensorProductObjIso (projectivePlaneTwistingSheaf k m)
      hI.toInvertibleSheaf).symm ≪≫ (LineBundleClass.mk_eq_mk_iff.mp hprod).some

private noncomputable def planeCurveTensorSeqX₂Iso (hG : G.IsHomogeneous d₁) (m : ℤ) :
    (planeCurveTensorSeq hG m).X₂ ≅ Proj.twistingSheaf 𝒜 m :=
  eqToIso (congrArg (Proj.twistingSheaf 𝒜 m ⊗ ·)
    (TauCeti.SheafOfModules.tensorUnit_eq (projectivePlane k).sheaf).symm) ≪≫
    ρ_ (Proj.twistingSheaf 𝒜 m)

private noncomputable def planeCurveTensorSeqX₃Iso (hG : G.IsHomogeneous d₁) (m : ℤ) :
    (planeCurveTensorSeq hG m).X₃ ≅ (Scheme.Modules.pushforward (closedImmersion hG)).obj
        ((Scheme.Modules.pullback (closedImmersion hG)).obj (Proj.twistingSheaf 𝒜 m)) := by
  let f := closedImmersion hG
  let E := ((InvertibleSheaf.toFixedRankOne (projectivePlane k)).obj
    (projectivePlaneTwistingSheaf k m)).obj
  have hE : E.obj = Proj.twistingSheaf 𝒜 m := by
    dsimp only [E]
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj,
      projectivePlaneTwistingSheaf_obj]
  let uIso : (Scheme.Modules.pushforward f.ker.subschemeι).obj
      (_root_.SheafOfModules.unit f.ker.subscheme.ringCatSheaf) ≅
      (Scheme.Modules.pushforward f).obj
        (_root_.SheafOfModules.unit (projectivePlaneCurve hG).ringCatSheaf) :=
    (Scheme.Modules.pushforward f.ker.subschemeι).mapIso (pushforwardUnitIsoOfIsIso f.toImage) ≪≫
      (Scheme.Modules.pushforwardComp f.toImage f.ker.subschemeι).app _ ≪≫
      eqToIso (by rw [Scheme.Hom.toImage_imageι])
  have hu : 𝟙_ (projectivePlaneCurve hG).Modules =
      _root_.SheafOfModules.unit (projectivePlaneCurve hG).ringCatSheaf :=
    TauCeti.SheafOfModules.tensorUnit_eq (projectivePlaneCurve hG).sheaf
  exact eqToIso (congrArg (· ⊗ _) hE.symm) ≪≫ whiskerLeftIso E.obj uIso ≪≫
    whiskerLeftIso E.obj (eqToIso (congrArg (Scheme.Modules.pushforward f).obj hu.symm)) ≪≫
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj f E).trans
        (congrArg (Scheme.Modules.pullback f).obj hE)))

private lemma finiteDimensional_cohomology_twistingSheaf_plane (n : ℤ) (q : ℕ) :
    FiniteDimensional k (Cohomology (Proj.twistingSheaf 𝒜 n) q) :=
  (Pi.basisFun k (Fin 3)).finite_cohomology_twistingSheaf n q

/-- For any nonzero homogeneous $G \in k[X_0, X_1, X_2]$, $\iota_G^* \mathcal{O}(m)$ has
finite-dimensional cohomology in every degree $q \in \mathbb{N}$. -/
theorem finiteDimensional_cohomology_closedImmersion_twistingSheaf (hG : G.IsHomogeneous d₁)
    (hG0 : G ≠ 0) (m : ℤ) (q : ℕ) :
    FiniteDimensional k (Cohomology
      ((Scheme.Modules.pullback (closedImmersion hG)).obj (Proj.twistingSheaf 𝒜 m)) q) := by
  rcases lt_or_ge q 2 with hq2 | hq2
  · have hS := shortExact_planeCurveTensorSeq hG m
    have := (finiteDimensional_cohomology_congr k (planeCurveTensorSeqX₂Iso hG m) q).mpr
      (finiteDimensional_cohomology_twistingSheaf_plane m q)
    have := (finiteDimensional_cohomology_congr k (planeCurveTensorSeqX₁Iso hG hG0 m) (q + 1)).mpr
      (finiteDimensional_cohomology_twistingSheaf_plane (m - d₁) (q + 1))
    have hex : Function.Exact
        (cohomologyMapBaseLinear k (projectivePlane k) (planeCurveTensorSeq hG m).g q)
        (cohomologyδBaseLinear k (projectivePlane k) hS q (q + 1) rfl).rangeRestrict := by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
      exact exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k (projectivePlane k) hS q
    have hX₃ : FiniteDimensional k (Cohomology (planeCurveTensorSeq hG m).X₃ q) :=
      Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict _)
    exact (Scheme.Hom.moduleFinite_cohomology_pushforward_iff (closedImmersion hG) k _ q).mp
      ((finiteDimensional_cohomology_congr k (planeCurveTensorSeqX₃Iso hG m) q).mp hX₃)
  · have := subsingleton_cohomology_of_two_le hG hG0
      ((Scheme.Modules.pullback (closedImmersion hG)).obj (Proj.twistingSheaf 𝒜 m)) hq2
    infer_instance

private noncomputable def pullbackTwistingZeroIsoTrivial (hG : G.IsHomogeneous d₁) :
    (Scheme.Modules.pullback (closedImmersion hG)).obj (Proj.twistingSheaf 𝒜 0) ≅
      (InvertibleSheaf.trivial (projectivePlaneCurve hG)).obj :=
  (Scheme.Modules.pullback (closedImmersion hG)).mapIso (Proj.unitIsoTwistingSheafZero 𝒜).symm ≪≫
    Scheme.Modules.pullbackObjUnitIso (closedImmersion hG) ≪≫
    (InvertibleSheaf.trivialObjIsoUnit (projectivePlaneCurve hG)).symm

/-- For any nonzero homogeneous $G$, $H^0(C_G, \mathcal{O}_{C_G})$ is finite-dimensional. -/
theorem finiteDimensional_cohomology_trivial_zero (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial (projectivePlaneCurve hG)).obj 0) :=
  (finiteDimensional_cohomology_congr k (pullbackTwistingZeroIsoTrivial hG) 0).mp
    (finiteDimensional_cohomology_closedImmersion_twistingSheaf hG hG0 0 0)

/-- For any nonzero homogeneous $G$, $H^1(C_G, \mathcal{O}_{C_G})$ is finite-dimensional. -/
theorem finiteDimensional_cohomology_trivial_one (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial (projectivePlaneCurve hG)).obj 1) :=
  (finiteDimensional_cohomology_congr k (pullbackTwistingZeroIsoTrivial hG) 1).mp
    (finiteDimensional_cohomology_closedImmersion_twistingSheaf hG hG0 0 1)

/-- **Exact-sequence Euler characteristic identity on `projectivePlaneCurve hG`**: $\chi(C_G,
\iota_G^* \mathcal{O}(m)) = \chi_{<3}(\mathbb{P}^2_k, \mathcal{O}(m)) - \chi_{<3}(\mathbb{P}^2_k,
\mathcal{O}(m - d_1))$. -/
theorem eulerCharBelow_closedImmersion_twistingSheaf
    (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) (m : ℤ) :
    eulerCharBelow k (projectivePlaneCurve hG)
        ((Scheme.Modules.pullback (closedImmersion hG)).obj (Proj.twistingSheaf 𝒜 m)) 2 =
      eulerCharBelow k (projectivePlane k) (Proj.twistingSheaf 𝒜 m) 3 -
        eulerCharBelow k (projectivePlane k) (Proj.twistingSheaf 𝒜 (m - d₁)) 3 := by
  let F := (Scheme.Modules.pullback (closedImmersion hG)).obj (Proj.twistingSheaf 𝒜 m)
  have hS := shortExact_planeCurveTensorSeq hG m
  have h₁ : ∀ i < 3, 0 < i → FiniteDimensional k (Cohomology (planeCurveTensorSeq hG m).X₁ i) :=
    fun i _ _ ↦ (finiteDimensional_cohomology_congr k (planeCurveTensorSeqX₁Iso hG hG0 m) i).mpr
      (finiteDimensional_cohomology_twistingSheaf_plane (m - d₁) i)
  have h₂ : ∀ i < 3, FiniteDimensional k (Cohomology (planeCurveTensorSeq hG m).X₂ i) :=
    fun i _ ↦ (finiteDimensional_cohomology_congr k (planeCurveTensorSeqX₂Iso hG m) i).mpr
      (finiteDimensional_cohomology_twistingSheaf_plane m i)
  have hvan3 : Subsingleton (Cohomology (planeCurveTensorSeq hG m).X₁ 3) := by
    have := (Pi.basisFun k (Fin 3)).subsingleton_cohomology_proj_of_card_le
      (Proj.twistingSheaf 𝒜 (m - d₁)) 3 (by simp)
    exact (cohomologyBaseLinearEquivOfIso k (planeCurveTensorSeqX₁Iso hG hG0 m) 3).subsingleton
  have hadd := eulerCharBelow_eq_add k hS 3 h₁ h₂ hvan3
  rw [eulerCharBelow_congr k (planeCurveTensorSeqX₁Iso hG hG0 m) 3,
    eulerCharBelow_congr k (planeCurveTensorSeqX₂Iso hG m) 3,
    eulerCharBelow_congr k (planeCurveTensorSeqX₃Iso hG m) 3,
    Scheme.Hom.eulerCharBelow_pushforward (closedImmersion hG) k F 3] at hadd
  have := subsingleton_cohomology_of_two_le hG hG0 F le_rfl
  rw [eulerCharBelow_succ k F 2, Module.finrank_zero_of_subsingleton (M := Cohomology F 2),
    Nat.cast_zero, mul_zero, add_zero] at hadd
  linarith

private lemma even_add_one_mul_add_two (x : ℤ) : Even ((x + 1) * (x + 2)) := by
  simpa [Int.even_iff, add_assoc] using Int.even_mul_succ_self (x + 1)

private lemma eulerCharBelow_twistingSheaf_proj_fin_three' (n : ℤ) :
    eulerCharBelow k (projectivePlane k) (Proj.twistingSheaf 𝒜 n) 3 =
      (n + 1) * (n + 2) / 2 := by
  have h := (Pi.basisFun k (Fin 3)).factorial_mul_eulerCharBelow_twistingSheaf n (n := 1) (by simp)
  rw [show ((1 + 1 : ℕ).factorial : ℤ) = 2 by decide,
    show ∏ j ∈ Finset.range (1 + 1), (n + (j : ℤ) + 1) = (n + 1) * (n + 2) by
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
      push_cast; ring] at h
  exact (Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)).symm.trans (congrArg (· / 2) h)

/-- **Scheme-theoretic Bézout theorem on $\mathbb{P}^2_k$**: for any field $k$, any nonzero
homogeneous polynomial $G \in k[X_0, X_1, X_2]$ of degree $d_1$, and any $d_2 \in \mathbb{Z}$,
$([\mathcal{O}_{\mathbb{P}^2_k}(d_2)] \cdot C_G)_k = d_1 \cdot d_2$. -/
@[simp, grind =] theorem intersectionNumber_projectivePlaneTwistingSheaf
    (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0) (d₂ : ℤ) :
    LineBundleClass.intersectionNumber k (closedImmersion hG)
        (LineBundleClass.mk (projectivePlaneTwistingSheaf k d₂)) = (d₁ : ℤ) * d₂ := by
  rw [LineBundleClass.intersectionNumber_mk, InvertibleSheaf.eulerDegree_def]
  have hpul : ((InvertibleSheaf.pullback (closedImmersion hG)).obj
      (projectivePlaneTwistingSheaf k d₂)).obj =
      (Scheme.Modules.pullback (closedImmersion hG)).obj (Proj.twistingSheaf 𝒜 d₂) := by
    rw [InvertibleSheaf.pullback_obj_obj, projectivePlaneTwistingSheaf_obj]
  rw [hpul, ← eulerCharBelow_congr k (pullbackTwistingZeroIsoTrivial hG) 2,
    eulerCharBelow_closedImmersion_twistingSheaf hG hG0 d₂,
    eulerCharBelow_closedImmersion_twistingSheaf hG hG0 0,
    eulerCharBelow_twistingSheaf_proj_fin_three' d₂,
    eulerCharBelow_twistingSheaf_proj_fin_three' (d₂ - d₁),
    eulerCharBelow_twistingSheaf_proj_fin_three' 0,
    eulerCharBelow_twistingSheaf_proj_fin_three' (0 - d₁)]
  obtain ⟨r₁, hr₁⟩ := even_add_one_mul_add_two d₂
  obtain ⟨r₂, hr₂⟩ := even_add_one_mul_add_two (d₂ - (d₁ : ℤ))
  obtain ⟨r₃, hr₃⟩ := even_add_one_mul_add_two (0 - (d₁ : ℤ))
  have hpoly : ((d₂ + 1) * (d₂ + 2) - (d₂ - (d₁ : ℤ) + 1) * (d₂ - (d₁ : ℤ) + 2)) -
      ((0 + 1) * (0 + 2) - (0 - (d₁ : ℤ) + 1) * (0 - (d₁ : ℤ) + 2)) = 2 * ((d₁ : ℤ) * d₂) := by ring
  rw [hr₁, hr₂, hr₃] at hpoly ⊢; omega

/-- **Proper effective Cartier Bézout rank formula**: for any effective Cartier divisor $I_H$ on
$\mathbb{P}^2_k$ with $([I_H])^{-1} = [\mathcal{O}(d_2)]$ ($d_2 \in \mathbb{N}$) meeting $C_G$
properly, $D_H \cap C_G \to \mathrm{Spec}(k)$ has rank $d_1 \cdot d_2$. -/
theorem finrank_comap_of_isEffectiveCartier (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0)
    {d₂ : ℕ} {IH : (projectivePlane k).IdealSheafData} (hIH : IH.IsEffectiveCartier)
    (hclass : (LineBundleClass.mk hIH.toInvertibleSheaf)⁻¹ =
      LineBundleClass.mk (projectivePlaneTwistingSheaf k d₂))
    (hprop : (IH.comap (closedImmersion hG)).IsEffectiveCartier) (s : Spec (.of k)) :
    ((IH.comap (closedImmersion hG)).subschemeι ≫
      projectivePlaneCurve hG ↘ Spec (.of k)).finrank s = d₁ * d₂ := by
  have := relativeDimensionLE_one' hG hG0
  have := finiteDimensional_cohomology_trivial_zero hG hG0
  have := finiteDimensional_cohomology_trivial_one hG hG0
  have hint := LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf k (closedImmersion hG)
    hIH hprop s
  rw [hclass, intersectionNumber_projectivePlaneTwistingSheaf hG hG0 d₂] at hint
  exact_mod_cast hint.symm

/-- Global sections of a proper effective Cartier intersection $D_H \cap C_G$ are
finite-dimensional over $k$. -/
theorem finiteDimensional_sections_comap (hG : G.IsHomogeneous d₁)
    (hG0 : G ≠ 0) {IH : (projectivePlane k).IdealSheafData}
    (hprop : (IH.comap (closedImmersion hG)).IsEffectiveCartier) :
    FiniteDimensional k Γ((InvertibleSheaf.trivial
      (IH.comap (closedImmersion hG)).subscheme).obj, ⊤) := by
  let Z := (IH.comap (closedImmersion hG)).subscheme
  let M : Z.Modules := _root_.SheafOfModules.unit Z.ringCatSheaf
  have := relativeDimensionLE_one' hG hG0
  have : IsFinite (Z ↘ Spec (.of k)) := hprop.isFinite_subschemeι_comp
  let _ : Algebra k Γ(Z, ⊤) := (baseRingToGlobalSections k Z).toAlgebra
  have halg : algebraMap k Γ(Z, ⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Z ↘ Spec (.of k)).appTop).hom :=
    RingHom.ext fun r ↦ baseRingToGlobalSections_apply k Z r
  have : Module.Finite k Γ(M, ⊤) := (Z ↘ Spec (.of k)).moduleFinite_appTop halg
  have hM : FiniteDimensional k (Cohomology M 0) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k Z M).symm
  have htriv : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Z).obj 0) :=
    Module.Finite.equiv (cohomologyBaseLinearEquivOfIso k (InvertibleSheaf.trivialObjIsoUnit Z)
      0).symm
  exact Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k Z (InvertibleSheaf.trivial Z).obj)

/-- **Proper effective Cartier Bézout global-sections formula**: $\dim_k \Gamma(D_H \cap C_G,
\mathcal{O}_{D_H \cap C_G}) = d_1 \cdot d_2$. -/
theorem finrank_sections_comap_of_isEffectiveCartier (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0)
    {d₂ : ℕ} {IH : (projectivePlane k).IdealSheafData} (hIH : IH.IsEffectiveCartier)
    (hclass : (LineBundleClass.mk hIH.toInvertibleSheaf)⁻¹ =
      LineBundleClass.mk (projectivePlaneTwistingSheaf k d₂))
    (hprop : (IH.comap (closedImmersion hG)).IsEffectiveCartier) :
    Module.finrank k Γ((InvertibleSheaf.trivial
      (IH.comap (closedImmersion hG)).subscheme).obj, ⊤) = d₁ * d₂ := by
  let Z := (IH.comap (closedImmersion hG)).subscheme
  let M : Z.Modules := _root_.SheafOfModules.unit Z.ringCatSheaf
  have := relativeDimensionLE_one' hG hG0
  have : IsFinite (Z ↘ Spec (.of k)) := hprop.isFinite_subschemeι_comp
  have heq := Scheme.Hom.eulerCharBelow_pushforward_structureSheaf (𝟙 Z) k default 0
  rw [Scheme.Hom.eulerCharBelow_pushforward (𝟙 Z) k M 1, eulerCharBelow_succ, eulerCharBelow_zero,
    pow_zero, one_mul, zero_add] at heq
  have hZ := finrank_comap_of_isEffectiveCartier hG hG0 hIH hclass hprop default
  have hfinM : Module.finrank k (Cohomology M 0) = d₁ * d₂ := by
    exact_mod_cast heq.trans (congrArg Nat.cast hZ)
  let eqv0 : Cohomology (InvertibleSheaf.trivial Z).obj 0 ≃ₗ[k] Cohomology M 0 :=
    cohomologyBaseLinearEquivOfIso k (InvertibleSheaf.trivialObjIsoUnit Z) 0
  exact (cohomologyZeroBaseLinearEquiv k Z (InvertibleSheaf.trivial Z).obj).finrank_eq.symm.trans
    (eqv0.finrank_eq.trans hfinM)

/-- **Hypersurface proper Bézout theorem**: if $H \ne 0$ is homogeneous of degree $d_2$ and $D_H$
meets $C_G$ properly, then $\dim_k \Gamma(D_H \cap C_G, \mathcal{O}_{D_H \cap C_G}) = d_1 d_2$. -/
theorem finrank_sections_hypersurface_intersection (hG : G.IsHomogeneous d₁) (hG0 : G ≠ 0)
    {d₂ : ℕ} {H : MvPolynomial (Fin 3) k} (hH : H.IsHomogeneous d₂) (hH0 : H ≠ 0)
    (hprop : ((projectivePlaneHypersurfaceDivisor hH).comap
      (closedImmersion hG)).IsEffectiveCartier) :
    Module.finrank k Γ((InvertibleSheaf.trivial
      ((projectivePlaneHypersurfaceDivisor hH).comap (closedImmersion hG)).subscheme).obj, ⊤) =
      d₁ * d₂ :=
  finrank_sections_comap_of_isEffectiveCartier hG hG0
    (isEffectiveCartier_projectivePlaneHypersurfaceDivisor hH hH0)
    (inv_mk_toInvertibleSheaf_projectivePlaneHypersurfaceDivisor hH hH0) hprop

/-- Concrete `[Nontrivial]` Bézout witness on $\mathbb{P}^2_{\mathbb{Q}}$: the reducible singular
conic $G = X_0^2 - X_1^2$ ($d_1 = 2$) twisted by $\mathcal{O}_{\mathbb{P}^2_{\mathbb{Q}}}(3)$ has
intersection number $2 \cdot 3 = 6$ and nonempty underlying curve. -/
theorem bezout_witness_rat : ∃ (G : MvPolynomial (Fin 3) ℚ) (hG : G.IsHomogeneous 2), G ≠ 0 ∧
      Nonempty (projectivePlaneCurve hG) ∧
      LineBundleClass.intersectionNumber ℚ (closedImmersion hG)
        (LineBundleClass.mk (projectivePlaneTwistingSheaf ℚ 3)) = 6 := by
  have hconic0 : (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) ≠ 0 :=
    fun h0 ↦ by simpa using congrArg (MvPolynomial.eval ![1, 0, 0]) h0
  have hG : (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 :
      MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X ℚ 0).pow 2).sub ((MvPolynomial.isHomogeneous_X ℚ 1).pow 2)
  exact ⟨_, hG, hconic0, nonempty_of_pos hG hconic0 (by decide),
    (intersectionNumber_projectivePlaneTwistingSheaf hG hconic0 3).trans (by norm_num)⟩
end FieldBezout
end projectivePlaneCurve
end TauCeti.AlgebraicGeometry
