module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarDiffSymbol
public import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeStar
public import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerNormal
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Local Chart Coordinates, Metric Operators, Pullback Invariance, and Integration

Coordinate-chart infrastructure for elliptic regularity and Rellich compactness of the twisted
Dolbeault Laplacian on a compact Kähler manifold:

1. Real-coordinate identification `coordToComplex d : CoordinateSpace (2 * d) ≃L[ℝ] (Fin d → ℂ)`
   and positively oriented standard real basis `stdRealBasis d` with Haar measure `volume`.
2. Finite-dimensional complex Hilbert fibers `AltFormFiber d k` and `TypeFormFiber d p q`.
3. Local metric matrix `kahlerMetricMat`, inverse metric `kahlerInvMetricMat`, volume density
   `kahlerVolDensity`, pointwise Hodge star `hodgeStarOp`, and self-adjoint positive-definite
   bundle metric operator `bundleMetricOp` with smooth inverse `bundleMetricOpInv`.
4. Biholomorphic pullback invariance of `kahlerVolumeForm`, `complexHodgeStar`, and
   `kahlerPointwiseInner`, and coordinate integration for `integralTopForm kahlerOrientation`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate
open scoped RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexChart (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

private lemma stdRealBasisVec_even' {d : ℕ} (r : Fin (2 * d)) (hr : r.1 % 2 = 0) :
    stdRealBasisVec d r = stdRealVec d ⟨r.1 / 2, by omega⟩ := by
  change (if r.1 % 2 = 0 then stdRealVec d ⟨r.1 / 2, by omega⟩ else _) = _; simp [hr]

private lemma stdRealBasisVec_odd' {d : ℕ} (r : Fin (2 * d)) (hr : r.1 % 2 ≠ 0) :
    stdRealBasisVec d r = stdImagVec d ⟨r.1 / 2, by omega⟩ := by
  change (if r.1 % 2 = 0 then _ else stdImagVec d ⟨r.1 / 2, by omega⟩) = _; simp [hr]

private lemma coordBasis_apply' {n : ℕ} (r s : Fin n) :
    coordBasis r s = if s = r then 1 else 0 := by
  change (PiLp.single 2 r (1 : ℝ) : CoordinateSpace n).ofLp s = _; rw [PiLp.single_apply]

/-! ### 1. Real-coordinate identification and standard real basis -/

section RealCoordinates

/-- Canonical `ℝ`-linear equivalence `CoordinateSpace (2 * d) ≃ₗ[ℝ] (Fin d → ℂ)`. -/
def coordToComplexLinearEquiv (d : ℕ) : CoordinateSpace (2 * d) ≃ₗ[ℝ] (Fin d → ℂ) where
  toFun x a := ⟨x ⟨2 * a.1, by omega⟩, x ⟨2 * a.1 + 1, by omega⟩⟩
  invFun z := WithLp.toLp 2 fun r : Fin (2 * d) ↦
    if r.1 % 2 = 0 then (z ⟨r.1 / 2, by omega⟩).re else (z ⟨r.1 / 2, by omega⟩).im
  map_add' _ _ := by ext a; apply Complex.ext <;> simp
  map_smul' _ _ := by ext a; apply Complex.ext <;> simp
  left_inv x := by
    ext r; change (if r.1 % 2 = 0 then x ⟨2 * (r.1 / 2), _⟩ else x ⟨2 * (r.1 / 2) + 1, _⟩) = x r
    split_ifs <;> exact congrArg (fun k ↦ x k) (Fin.ext (by dsimp; omega))
  right_inv z := by
    ext a; apply Complex.ext
    · simp
    · change (if (2 * a.1 + 1) % 2 = 0 then _ else (z ⟨(2 * a.1 + 1) / 2, _⟩).im) = (z a).im
      rw [ite_eq_right (by omega)]; exact congrArg (fun b ↦ (z b).im) (Fin.ext (by dsimp; omega))

/-- Continuous `ℝ`-linear equivalence `CoordinateSpace (2 * d) ≃L[ℝ] (Fin d → ℂ)`. -/
def coordToComplex (d : ℕ) : CoordinateSpace (2 * d) ≃L[ℝ] (Fin d → ℂ) :=
  (coordToComplexLinearEquiv d).toContinuousLinearEquiv

/-- Coordinate evaluation of `coordToComplex`. -/
@[simp] theorem coordToComplex_apply (d : ℕ) (x : CoordinateSpace (2 * d)) (a : Fin d) :
    coordToComplex d x a = ⟨x ⟨2 * a.1, by omega⟩, x ⟨2 * a.1 + 1, by omega⟩⟩ := rfl

/-- Coordinate evaluation of `(coordToComplex d).symm`. -/
@[simp] theorem coordToComplex_symm_apply (d : ℕ) (z : Fin d → ℂ) (r : Fin (2 * d)) :
    (coordToComplex d).symm z r =
      if r.1 % 2 = 0 then (z ⟨r.1 / 2, by omega⟩).re else (z ⟨r.1 / 2, by omega⟩).im := rfl

/-- `coordToComplex d` maps `coordBasis r` to `stdRealBasisVec d r`. -/
@[simp] theorem coordToComplex_coordBasis (d : ℕ) (r : Fin (2 * d)) :
    coordToComplex d (coordBasis r) = stdRealBasisVec d r := by
  ext a; by_cases hr : r.1 % 2 = 0
  · rw [stdRealBasisVec_even' r hr, coordToComplex_apply, coordBasis_apply', coordBasis_apply']
    change _ = (Pi.single ⟨r.1 / 2, by omega⟩ (1 : ℂ) : Fin d → ℂ) a; rw [Pi.single_apply]
    have hne : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * d)) ≠ r := fun h ↦ by
      have hv : 2 * a.1 + 1 = r.1 := congrArg Fin.val h; omega
    have heq : ((⟨2 * a.1, by omega⟩ : Fin (2 * d)) = r) ↔ (a = ⟨r.1 / 2, by omega⟩) :=
      ⟨fun h ↦ Fin.ext (by have hv : 2 * a.1 = r.1 := congrArg Fin.val h; dsimp; omega),
       fun h ↦ Fin.ext (by have hv : a.1 = r.1 / 2 := congrArg Fin.val h; dsimp; omega)⟩
    rw [ite_eq_right hne]; simp only [heq]
    split_ifs <;> exact Complex.ext (by simp) (by simp)
  · rw [stdRealBasisVec_odd' r hr, coordToComplex_apply, coordBasis_apply', coordBasis_apply']
    change _ = (Pi.single ⟨r.1 / 2, by omega⟩ Complex.I : Fin d → ℂ) a; rw [Pi.single_apply]
    have hne : (⟨2 * a.1, by omega⟩ : Fin (2 * d)) ≠ r := fun h ↦ by
      have hv : 2 * a.1 = r.1 := congrArg Fin.val h; omega
    have heq : ((⟨2 * a.1 + 1, by omega⟩ : Fin (2 * d)) = r) ↔ (a = ⟨r.1 / 2, by omega⟩) :=
      ⟨fun h ↦ Fin.ext (by have hv : 2 * a.1 + 1 = r.1 := congrArg Fin.val h; dsimp; omega),
       fun h ↦ Fin.ext (by have hv : a.1 = r.1 / 2 := congrArg Fin.val h; dsimp; omega)⟩
    rw [ite_eq_right hne]; simp only [heq]
    split_ifs <;> exact Complex.ext (by simp) (by simp)

/-- `(coordToComplex d).symm` sends `stdRealVec d a` to `coordBasis (2 * a)`. -/
@[simp] theorem coordToComplex_symm_stdRealVec (d : ℕ) (a : Fin d) :
    (coordToComplex d).symm (stdRealVec d a) = coordBasis ⟨2 * a.1, by omega⟩ := by
  apply (coordToComplex d).injective
  rw [(coordToComplex d).apply_symm_apply, coordToComplex_coordBasis,
    stdRealBasisVec_even' _ (by simp)]; congr 1; exact Fin.ext (by dsimp; omega)

/-- `(coordToComplex d).symm` sends `stdImagVec d a` to `coordBasis (2 * a + 1)`. -/
@[simp] theorem coordToComplex_symm_stdImagVec (d : ℕ) (a : Fin d) :
    (coordToComplex d).symm (stdImagVec d a) = coordBasis ⟨2 * a.1 + 1, by omega⟩ := by
  apply (coordToComplex d).injective
  rw [(coordToComplex d).apply_symm_apply, coordToComplex_coordBasis,
    stdRealBasisVec_odd' _ (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)

/-- The standard real basis `(e₀, I • e₀, e₁, I • e₁, …)` of `Fin d → ℂ`. -/
def stdRealBasis (d : ℕ) : Module.Basis (Fin (2 * d)) ℝ (Fin d → ℂ) :=
  (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).toBasis.map (coordToComplex d).toLinearEquiv

/-- Evaluating `stdRealBasis d` at `r` gives `stdRealBasisVec d r`. -/
@[simp] theorem stdRealBasis_apply (d : ℕ) (r : Fin (2 * d)) :
    stdRealBasis d r = stdRealBasisVec d r := by
  rw [stdRealBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  have hb : (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).toBasis r = coordBasis r := by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [hb, coordToComplex_coordBasis]

/-- `stdRealBasis d` equals `(Pi.basisFun ℂ (Fin d)).complexToReal` reindexed by
`TauCeti.complexRealIndexEquiv d`. -/
theorem stdRealBasis_eq_complexToReal (d : ℕ) :
    stdRealBasis d = (Pi.basisFun ℂ (Fin d)).complexToReal.reindex
      (TauCeti.complexRealIndexEquiv d) := by
  refine Module.Basis.eq_of_apply_eq fun r ↦ ?_
  obtain ⟨⟨a, k⟩, rfl⟩ := (TauCeti.complexRealIndexEquiv d).surjective r
  rw [stdRealBasis_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.complexToReal_apply]; fin_cases k
  · have hval : (TauCeti.complexRealIndexEquiv d (a, 0) : ℕ) = 2 * a.1 := by simp
    change stdRealBasisVec d (TauCeti.complexRealIndexEquiv d (a, 0)) =
      Complex.basisOneI 0 • Pi.basisFun ℂ (Fin d) a
    rw [stdRealBasisVec_even' _ (by rw [hval]; omega),
      show Complex.basisOneI 0 = (1 : ℂ) by simp [Complex.basisOneI], one_smul]
    ext b; rw [Pi.basisFun_apply]
    exact congrArg (fun c ↦ (Pi.single c (1 : ℂ) : Fin d → ℂ) b)
      (Fin.ext (by dsimp; rw [hval]; omega))
  · have hval : (TauCeti.complexRealIndexEquiv d (a, 1) : ℕ) = 2 * a.1 + 1 := by simp
    change stdRealBasisVec d (TauCeti.complexRealIndexEquiv d (a, 1)) =
      Complex.basisOneI 1 • Pi.basisFun ℂ (Fin d) a
    rw [stdRealBasisVec_odd' _ (by rw [hval]; omega),
      show Complex.basisOneI 1 = Complex.I by simp [Complex.basisOneI],
      show (⟨(TauCeti.complexRealIndexEquiv d (a, 1) : ℕ) / 2, by omega⟩ : Fin d) = a from
        Fin.ext (by dsimp; rw [hval]; omega)]
    ext b; rw [Pi.smul_apply, Pi.basisFun_apply]
    change (Pi.single a Complex.I : Fin d → ℂ) b = Complex.I • (Pi.single a (1 : ℂ) : Fin d → ℂ) b
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp

/-- The orientation of `stdRealBasis d` matches the reindexed canonical complex orientation. -/
theorem stdRealBasis_orientation (d : ℕ) :
    (stdRealBasis d).orientation = _root_.Orientation.reindex ℝ (Fin d → ℂ)
        (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
        (TauCeti.complexOrientation (Fin d → ℂ)) := by
  rw [stdRealBasis_eq_complexToReal, Module.Basis.orientation_reindex,
    Module.Basis.complexOrientation_eq_reindex (Pi.basisFun ℂ (Fin d))
      (Module.finrank_fin_fun ℂ).symm]

/-- `(stdRealBasis d).addHaar` is the pushforward of `volume` on `CoordinateSpace (2 * d)`. -/
theorem stdRealBasis_addHaar (d : ℕ) :
    (stdRealBasis d).addHaar =
      Measure.map (coordToComplex d) (volume : Measure (CoordinateSpace (2 * d))) := by
  rw [← (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).addHaar_eq_volume,
    Module.Basis.map_addHaar _ (coordToComplex d)]; rfl

/-- Integration against `(stdRealBasis d).addHaar` equals integration over `CoordinateSpace`. -/
theorem integral_stdRealBasis_addHaar {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : (Fin d → ℂ) → F) :
    ∫ y, f y ∂(stdRealBasis d).addHaar = ∫ x : CoordinateSpace (2 * d), f (coordToComplex d x) :=
  (⟨(coordToComplex d).toHomeomorph.toMeasurableEquiv.measurable, (stdRealBasis_addHaar d).symm⟩ :
    MeasurePreserving (coordToComplex d).toHomeomorph.toMeasurableEquiv volume
      (stdRealBasis d).addHaar).integral_comp' f |>.symm

end RealCoordinates

/-! ### 2. Finite-dimensional Hilbert fibers `AltFormFiber` and `TypeFormFiber` -/

section TypeFormFiber

/-- The standard complex structure `J₀(v) = I • v` on `Fin d → ℂ`. -/
def complexJ0 (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)

/-- `complexJ0 d` squares to `-1`. -/
@[simp] theorem complexJ0_apply_apply (d : ℕ) (v : Fin d → ℂ) :
    complexJ0 d (complexJ0 d v) = -v := by
  ext a; simp [complexJ0, ← mul_assoc]

/-- The `ℂ`-submodule of alternating `(p, q)`-forms on `Fin d → ℂ`. -/
def typeFormSubmodule (d p q : ℕ) :
    Submodule ℂ ((Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ) where
  carrier := {η | η.IsOfType (complexJ0 d) p q}
  zero_mem' := ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, by simp⟩
  add_mem' {η₁ η₂} h₁ h₂ := by
    change η₁.IsOfType (complexJ0 d) p q at h₁; change η₂.IsOfType (complexJ0 d) p q at h₂
    rw [ContinuousAlternatingMap.isOfType_iff] at h₁ h₂
    exact ContinuousAlternatingMap.isOfType_iff.mpr
      ⟨rfl, by rw [map_add, h₁.2, h₂.2, smul_add]⟩
  smul_mem' c {η} h := by
    change η.IsOfType (complexJ0 d) p q at h
    rw [ContinuousAlternatingMap.isOfType_iff] at h
    exact ContinuousAlternatingMap.isOfType_iff.mpr ⟨rfl, by rw [map_smul, h.2, smul_comm]⟩

/-- Membership in `typeFormSubmodule d p q`. -/
@[simp] theorem mem_typeFormSubmodule {d p q : ℕ}
    {η : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ} :
    η ∈ typeFormSubmodule d p q ↔ η.IsOfType (complexJ0 d) p q := Iff.rfl

/-- `formCoords d k` is injective on `ℂ`-valued alternating `k`-forms on `Fin d → ℂ`. -/
theorem formCoords_injective (d k : ℕ) : Function.Injective (formCoords d k) := by
  intro α β h
  have h0 : hermFormNormSq (α - β) = 0 := by
    change ‖formCoords d k (α - β)‖ ^ 2 = 0
    rw [map_sub, h, sub_self, norm_zero, zero_pow two_ne_zero]
  exact sub_eq_zero.mp ((hermFormNormSq_eq_zero_iff (α - β)).mp h0)

/-- Finite-dimensionality over `ℂ` of `((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)`. -/
instance instFiniteDimensionalComplexAltForm (d k : ℕ) :
    FiniteDimensional ℂ ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  Module.Finite.of_injective (formCoords d k) (formCoords_injective d k)

/-- Finite-dimensionality over `ℝ` of `((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)`. -/
instance instFiniteDimensionalRealAltForm (d k : ℕ) :
    FiniteDimensional ℝ ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  FiniteDimensional.trans ℝ ℂ ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)

/-- Complex dimension of alternating `k`-forms on `Fin d → ℂ`. -/
def altFormDim (d k : ℕ) : ℕ := Module.finrank ℂ (LinearMap.range (formCoords d k))

/-- Euclidean model Hilbert space for all `ℂ`-valued `k`-forms on `Fin d → ℂ`. -/
abbrev AltFormFiber (d k : ℕ) : Type := EuclideanSpace ℂ (Fin (altFormDim d k))

/-- `ℂ`-linear equivalence between alternating `k`-forms and `AltFormFiber d k`. -/
def altFormEquiv (d k : ℕ) : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) ≃ₗ[ℂ] AltFormFiber d k :=
  (LinearEquiv.ofInjective (formCoords d k) (formCoords_injective d k)).trans
    (stdOrthonormalBasis ℂ (LinearMap.range (formCoords d k))).repr.toLinearEquiv

/-- Continuous `ℝ`-linear map from alternating `k`-forms to `AltFormFiber d k`. -/
def altFormToFiber (d k : ℕ) : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] AltFormFiber d k :=
  ((altFormEquiv d k).toLinearMap.restrictScalars ℝ).toContinuousLinearMap

/-- Continuous `ℝ`-linear map from `AltFormFiber d k` back to alternating `k`-forms. -/
def altFormOfFiber (d k : ℕ) : AltFormFiber d k →L[ℝ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  ((altFormEquiv d k).symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap

/-- `altFormToFiber` is `ℂ`-linear. -/
@[simp] theorem altFormToFiber_smul (d k : ℕ) (c : ℂ) (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altFormToFiber d k (c • η) = c • altFormToFiber d k η := (altFormEquiv d k).map_smul c η

/-- `altFormOfFiber` is `ℂ`-linear. -/
@[simp] theorem altFormOfFiber_smul (d k : ℕ) (c : ℂ) (v : AltFormFiber d k) :
    altFormOfFiber d k (c • v) = c • altFormOfFiber d k v := (altFormEquiv d k).symm.map_smul c v

/-- `altFormToFiber ∘ altFormOfFiber = id`. -/
@[simp] theorem altFormToFiber_altFormOfFiber (d k : ℕ) (v : AltFormFiber d k) :
    altFormToFiber d k (altFormOfFiber d k v) = v := (altFormEquiv d k).apply_symm_apply v

/-- `altFormOfFiber ∘ altFormToFiber = id`. -/
@[simp] theorem altFormOfFiber_altFormToFiber (d k : ℕ) (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    altFormOfFiber d k (altFormToFiber d k η) = η := (altFormEquiv d k).symm_apply_apply η

/-- The inner product on `AltFormFiber d k` coincides with `hermFormInner`. -/
@[simp] theorem inner_altFormFiber (d k : ℕ) (u v : AltFormFiber d k) :
    inner ℂ u v = hermFormInner (altFormOfFiber d k u) (altFormOfFiber d k v) := by
  let b := stdOrthonormalBasis ℂ (LinearMap.range (formCoords d k))
  let e := LinearEquiv.ofInjective (formCoords d k) (formCoords_injective d k)
  have hval (w : AltFormFiber d k) : (b.repr.symm w).1 = formCoords d k (altFormOfFiber d k w) := by
    have h := congrArg Subtype.val (e.apply_symm_apply (b.repr.symm w))
    rw [LinearEquiv.ofInjective_apply] at h; exact h.symm
  have hiso : inner ℂ u v = inner ℂ (b.repr.symm u) (b.repr.symm v) :=
    (b.repr.symm.inner_map_map u v).symm
  rw [hiso]; change inner ℂ (b.repr.symm u).1 (b.repr.symm v).1 = _; rw [hval u, hval v]; rfl

/-- Complex dimension of `(p, q)`-forms on `Fin d → ℂ`. -/
def typeFormDim (d p q : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.range ((formCoords d (p + q)).comp (typeFormSubmodule d p q).subtype))

/-- Euclidean model Hilbert space of `(p, q)`-forms on `Fin d → ℂ`. -/
abbrev TypeFormFiber (d p q : ℕ) : Type := EuclideanSpace ℂ (Fin (typeFormDim d p q))

/-- Injectivity of `formCoords` restricted to `(p, q)`-forms. -/
theorem formCoords_comp_subtype_injective (d p q : ℕ) :
    Function.Injective ((formCoords d (p + q)).comp (typeFormSubmodule d p q).subtype) :=
  (formCoords_injective d (p + q)).comp Subtype.val_injective

/-- `ℂ`-linear equivalence between `typeFormSubmodule d p q` and `TypeFormFiber d p q`. -/
def typeFormEquiv (d p q : ℕ) : typeFormSubmodule d p q ≃ₗ[ℂ] TypeFormFiber d p q :=
  (LinearEquiv.ofInjective _ (formCoords_comp_subtype_injective d p q)).trans
    (stdOrthonormalBasis ℂ
      (LinearMap.range ((formCoords d (p + q)).comp (typeFormSubmodule d p q).subtype))
    ).repr.toLinearEquiv

/-- Continuous `ℝ`-linear inclusion of `TypeFormFiber d p q` into alternating `(p + q)`-forms. -/
def typeFormIncl (d p q : ℕ) :
    TypeFormFiber d p q →L[ℝ] ((Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
  (((typeFormSubmodule d p q).subtype.comp
    (typeFormEquiv d p q).symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap

/-- `typeFormIncl d p q` is `ℂ`-linear. -/
@[simp] theorem typeFormIncl_smul (d p q : ℕ) (c : ℂ) (v : TypeFormFiber d p q) :
    typeFormIncl d p q (c • v) = c • typeFormIncl d p q v := by
  change (((typeFormSubmodule d p q).subtype.comp
    (typeFormEquiv d p q).symm.toLinearMap) (c • v)) = _; rw [map_smul]; rfl

/-- Continuous `ℝ`-linear projection from alternating `(p + q)`-forms onto `TypeFormFiber d p q`. -/
def typeFormProj (d p q : ℕ) :
    ((Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ) →L[ℝ] TypeFormFiber d p q :=
  (((typeFormEquiv d p q).toLinearMap.comp
    (LinearMap.codRestrict (typeFormSubmodule d p q) ((complexJ0 d).typeProjection p q)
      fun η ↦ mem_typeFormSubmodule.mpr
        (ContinuousLinearMap.isOfType_typeProjection (complexJ0_apply_apply d) rfl η))
    ).restrictScalars ℝ).toContinuousLinearMap

/-- `typeFormProj d p q` is `ℂ`-linear. -/
@[simp] theorem typeFormProj_smul (d p q : ℕ) (c : ℂ) (η : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    typeFormProj d p q (c • η) = c • typeFormProj d p q η := by
  change ((typeFormEquiv d p q).toLinearMap.comp (LinearMap.codRestrict (typeFormSubmodule d p q)
    ((complexJ0 d).typeProjection p q) _)) (c • η) = _; rw [map_smul]; rfl

/-- Every vector in the range of `typeFormIncl d p q` is a `(p, q)`-form. -/
theorem typeFormIncl_isOfType (d p q : ℕ) (v : TypeFormFiber d p q) :
    (typeFormIncl d p q v).IsOfType (complexJ0 d) p q :=
  mem_typeFormSubmodule.mp ((typeFormEquiv d p q).symm v).2

/-- `typeFormProj d p q` is a left inverse of `typeFormIncl d p q`. -/
@[simp] theorem typeFormProj_typeFormIncl (d p q : ℕ) (v : TypeFormFiber d p q) :
    typeFormProj d p q (typeFormIncl d p q v) = v := by
  have hsub : LinearMap.codRestrict (typeFormSubmodule d p q) ((complexJ0 d).typeProjection p q)
      (fun η ↦ mem_typeFormSubmodule.mpr
        (ContinuousLinearMap.isOfType_typeProjection (complexJ0_apply_apply d) rfl η))
      (typeFormIncl d p q v) = (typeFormEquiv d p q).symm v :=
    Subtype.ext (typeFormIncl_isOfType d p q v).typeProjection_self
  change typeFormEquiv d p q _ = v; rw [hsub, (typeFormEquiv d p q).apply_symm_apply]

/-- `typeFormIncl d p q` is a left inverse of `typeFormProj d p q` on `(p, q)`-forms. -/
@[simp] theorem typeFormIncl_typeFormProj {d p q : ℕ} {η : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ}
    (hη : η.IsOfType (complexJ0 d) p q) : typeFormIncl d p q (typeFormProj d p q η) = η := by
  change (((typeFormEquiv d p q).symm (typeFormEquiv d p q
    ⟨(complexJ0 d).typeProjection p q η, _⟩)) : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ) = η
  rw [(typeFormEquiv d p q).symm_apply_apply]; exact hη.typeProjection_self

/-- `typeFormIncl d p q` is injective. -/
theorem typeFormIncl_injective (d p q : ℕ) : Function.Injective (typeFormIncl d p q) :=
  Function.LeftInverse.injective (typeFormProj_typeFormIncl d p q)

/-- Continuous `ℂ`-linear inclusion `TypeFormFiber d p q →L[ℂ] AltFormFiber d (p + q)`. -/
def typeToAltCLM (d p q : ℕ) : TypeFormFiber d p q →L[ℂ] AltFormFiber d (p + q) :=
  ((altFormEquiv d (p + q)).toLinearMap.comp
    ((typeFormSubmodule d p q).subtype.comp (typeFormEquiv d p q).symm.toLinearMap)
  ).toContinuousLinearMap

/-- Continuous `ℂ`-linear projection `AltFormFiber d (p + q) →L[ℂ] TypeFormFiber d p q`. -/
def altToTypeCLM (d p q : ℕ) : AltFormFiber d (p + q) →L[ℂ] TypeFormFiber d p q :=
  ((typeFormEquiv d p q).toLinearMap.comp
    ((LinearMap.codRestrict (typeFormSubmodule d p q) ((complexJ0 d).typeProjection p q)
      fun η ↦ mem_typeFormSubmodule.mpr
        (ContinuousLinearMap.isOfType_typeProjection (complexJ0_apply_apply d) rfl η)).comp
      (altFormEquiv d (p + q)).symm.toLinearMap)).toContinuousLinearMap

/-- Evaluating `typeToAltCLM` recovers `altFormToFiber ∘ typeFormIncl`. -/
@[simp] theorem typeToAltCLM_apply (d p q : ℕ) (v : TypeFormFiber d p q) :
    typeToAltCLM d p q v = altFormToFiber d (p + q) (typeFormIncl d p q v) := rfl

/-- Evaluating `altToTypeCLM` recovers `typeFormProj ∘ altFormOfFiber`. -/
@[simp] theorem altToTypeCLM_apply (d p q : ℕ) (v : AltFormFiber d (p + q)) :
    altToTypeCLM d p q v = typeFormProj d p q (altFormOfFiber d (p + q) v) := rfl

/-- The Hilbert inner product on `TypeFormFiber d p q` coincides with `hermFormInner`. -/
@[simp] theorem inner_typeFormFiber (d p q : ℕ) (u v : TypeFormFiber d p q) :
    inner ℂ u v = hermFormInner (typeFormIncl d p q u) (typeFormIncl d p q v) := by
  let S := LinearMap.range ((formCoords d (p + q)).comp (typeFormSubmodule d p q).subtype)
  let b := stdOrthonormalBasis ℂ S
  let e := LinearEquiv.ofInjective _ (formCoords_comp_subtype_injective d p q)
  have hval (w : TypeFormFiber d p q) :
      (b.repr.symm w).1 = formCoords d (p + q) (typeFormIncl d p q w) := by
    have h := congrArg Subtype.val (e.apply_symm_apply (b.repr.symm w))
    rw [LinearEquiv.ofInjective_apply] at h; exact h.symm
  have hiso : inner ℂ u v = inner ℂ (b.repr.symm u) (b.repr.symm v) :=
    (b.repr.symm.inner_map_map u v).symm
  rw [hiso]; change inner ℂ (b.repr.symm u).1 (b.repr.symm v).1 = _; rw [hval u, hval v]; rfl

end TypeFormFiber

/-! ### 3. Local metric matrix, inverse metric, volume density, and fiber metric operator -/

section LocalMetricObjects

variable {d : ℕ}

/-- Real coordinate domain `coordToComplex d ⁻¹' U_ℂ ⊆ CoordinateSpace (2 * d)`. -/
abbrev chartDom (U_ℂ : Opens (Fin d → ℂ)) : Set (CoordinateSpace (2 * d)) :=
  (coordToComplex d) ⁻¹' (U_ℂ : Set (Fin d → ℂ))

/-- `chartDom U_ℂ` is open in `CoordinateSpace (2 * d)`. -/
theorem isOpen_chartDom (U_ℂ : Opens (Fin d → ℂ)) : IsOpen (chartDom U_ℂ) :=
  U_ℂ.isOpen.preimage (coordToComplex d).continuous

/-- Constant smooth `k`-form on an open subset `U_ℂ : Opens (Fin d → ℂ)`. -/
def constSmoothForm (U_ℂ : Opens (Fin d → ℂ)) {k : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k :=
  SmoothForm.mpullback Subtype.val contMDiff_subtype_val
    ⟨fun _ ↦ η, (isSmoothForm_modelSpace_iff.mpr contDiff_const).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `constSmoothForm`. -/
@[simp] theorem constSmoothForm_apply (U_ℂ : Opens (Fin d → ℂ)) {k : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (y : U_ℂ) : (constSmoothForm U_ℂ η).1 y = η := by
  ext v; rw [constSmoothForm, SmoothForm.coe_mpullback, mpullback_apply]
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]; rfl

/-- `constSmoothForm` preserves addition. -/
@[simp] theorem constSmoothForm_add (U_ℂ : Opens (Fin d → ℂ)) {k : ℕ}
    (η₁ η₂ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    constSmoothForm U_ℂ (η₁ + η₂) = constSmoothForm U_ℂ η₁ + constSmoothForm U_ℂ η₂ := by
  ext y v; change (constSmoothForm U_ℂ (η₁ + η₂)).1 y v =
    (constSmoothForm U_ℂ η₁).1 y v + (constSmoothForm U_ℂ η₂).1 y v
  rw [constSmoothForm_apply, constSmoothForm_apply, constSmoothForm_apply]; rfl

/-- `constSmoothForm` preserves complex scalar multiplication. -/
@[simp] theorem constSmoothForm_smul (U_ℂ : Opens (Fin d → ℂ)) {k : ℕ} (c : ℂ)
    (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    constSmoothForm U_ℂ (c • η) = c • constSmoothForm U_ℂ η := by
  ext y v; change (constSmoothForm U_ℂ (c • η)).1 y v = c • (constSmoothForm U_ℂ η).1 y v
  rw [constSmoothForm_apply, constSmoothForm_apply]; rfl

section OpenFormCoord

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend a smooth `F`-valued `k`-form on `U_ℂ` by zero to `Fin d → ℂ`. -/
def openFormExt {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) :
    (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) := by
  classical exact fun z ↦ if hz : z ∈ (U_ℂ : Set (Fin d → ℂ)) then φ.1 ⟨z, hz⟩ else 0

/-- Evaluating `openFormExt` inside `U_ℂ` recovers the form value. -/
@[simp] theorem openFormExt_of_mem {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) {z : Fin d → ℂ} (hz : z ∈ (U_ℂ : Set (Fin d → ℂ))) :
    openFormExt φ z = φ.1 ⟨z, hz⟩ := by classical exact dite_eq_left hz

/-- Coordinate representation of a smooth `F`-valued `k`-form on `U_ℂ`. -/
def formCoordFun {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) :
    CoordinateSpace (2 * d) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) :=
  fun x ↦ openFormExt φ (coordToComplex d x)

/-- Evaluating `formCoordFun` at a point of `chartDom U_ℂ`. -/
@[simp] theorem formCoordFun_of_mem {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : formCoordFun φ x = φ.1 ⟨coordToComplex d x, hx⟩ :=
  openFormExt_of_mem φ hx

private theorem exists_local_bump_open (U_ℂ : Opens (Fin d → ℂ)) (y₀ : U_ℂ) :
    ∃ (η : (Fin d → ℂ) → ℝ) (V : Opens (Fin d → ℂ)),
      V ≤ U_ℂ ∧ ContDiff ℝ ∞ η ∧ tsupport η ⊆ (U_ℂ : Set (Fin d → ℂ)) ∧
      y₀.1 ∈ V ∧ ∀ z ∈ V, η z = 1 := by
  let x₀ : CoordinateSpace (2 * d) := (coordToComplex d).symm y₀.1
  have hx₀ : x₀ ∈ chartDom U_ℂ := by
    change coordToComplex d ((coordToComplex d).symm y₀.1) ∈ (U_ℂ : Set (Fin d → ℂ))
    rw [(coordToComplex d).apply_symm_apply]; exact y₀.2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_chartDom U_ℂ) x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let η : (Fin d → ℂ) → ℝ := fun z ↦ b ((coordToComplex d).symm z)
  have hmem (z : Fin d → ℂ) (hd : dist ((coordToComplex d).symm z) x₀ < r) :
      z ∈ (U_ℂ : Set (Fin d → ℂ)) := by
    have hm : coordToComplex d ((coordToComplex d).symm z) ∈ (U_ℂ : Set (Fin d → ℂ)) := hr_sub hd
    rwa [(coordToComplex d).apply_symm_apply] at hm
  refine ⟨η, ⟨(coordToComplex d).symm ⁻¹' Metric.ball x₀ (r / 4),
      Metric.isOpen_ball.preimage (coordToComplex d).symm.continuous⟩,
    fun z hz ↦ hmem z (lt_trans (Metric.mem_ball.mp hz) (by linarith)),
    b.contDiff.comp (coordToComplex d).symm.contDiff,
    (closure_minimal (t := (coordToComplex d).symm ⁻¹' Metric.closedBall x₀ (r / 2))
      (fun z hz ↦ Metric.ball_subset_closedBall
        (b.support_eq ▸ Function.mem_support.mpr (Function.mem_support.mp hz)))
      (Metric.isClosed_closedBall.preimage (coordToComplex d).symm.continuous)).trans
      fun z hz ↦ hmem z (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)),
    Metric.mem_ball_self (by linarith),
    fun z hz ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)⟩

/-- Given a smooth form `φ` on `U_ℂ` and `y₀ : U_ℂ`, there exists a global smooth form `φg` on
`Fin d → ℂ` agreeing with `φ` on an open neighborhood `V ≤ U_ℂ` of `y₀.1`. -/
theorem exists_global_smoothForm_agree_nhds {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) (y₀ : U_ℂ) :
    ∃ (φg : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) F k) (V : Opens (Fin d → ℂ))
      (hVU : V ≤ U_ℂ), y₀.1 ∈ V ∧ ∀ z : Fin d → ℂ, (hz : z ∈ V) → φg.1 z = φ.1 ⟨z, hVU hz⟩ := by
  obtain ⟨η, V, hVU, hη_cd, hη_supp, hyV, hη_one⟩ := exists_local_bump_open U_ℂ y₀
  let gTop : (⊤ : Opens (Fin d → ℂ)) → ℝ := fun z ↦ η z.1
  have hzero : ∀ z : (⊤ : Opens (Fin d → ℂ)), z.1 ∉ (U_ℂ : Set (Fin d → ℂ)) →
      ∀ᶠ w in 𝓝 z, gTop w = 0 := fun z hz ↦ by
    filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage
      continuous_subtype_val).mem_nhds (fun h ↦ hz (hη_supp h))] with w hw
    exact image_eq_zero_of_notMem_tsupport (f := η) hw
  let φTop : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ : Opens (Fin d → ℂ)) F k :=
    ⟨_, (φ.isSmoothForm.extendByZero_smul le_top
      (hη_cd.contMDiff.comp contMDiff_subtype_val) hzero).mem_smoothBundleForms⟩
  let eInv : (Fin d → ℂ) → (⊤ : Opens (Fin d → ℂ)) := fun z ↦ ⟨z, trivial⟩
  have heInv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ eInv := by
    rw [← ContMDiff.subtypeVal_comp_iff]; exact contMDiff_id
  refine ⟨SmoothForm.mpullback eInv heInv φTop, V, hVU, hyV, fun z hz ↦ ?_⟩
  have hmf : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) eInv z =
      ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    have h1 := mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (heInv.mdifferentiableAt (n := ∞) (by simp))
    rw [show Subtype.val ∘ eInv = id from rfl, mfderiv_id, Manifold.mfderiv_subtype_val] at h1
    ext v
    have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) z ↦ L v) h1.symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply, ContinuousLinearMap.id_apply] at h2
    exact h2
  ext v; simp only [SmoothForm.coe_mpullback, mpullback_apply, hmf]
  change (RoughForm.extendByZero (⊤ : Opens (Fin d → ℂ))
    (fun y : U_ℂ ↦ gTop (Opens.inclusion le_top y) • φ.1 y)) ⟨z, trivial⟩ v = φ.1 ⟨z, hVU hz⟩ v
  rw [RoughForm.extendByZero_apply_of_mem _ (hVU hz)]
  simp only [gTop, Opens.inclusion, hη_one z hz, one_smul]; rfl

/-- `openFormExt φ` is `C^∞` on `U_ℂ`. -/
theorem contDiffOn_openFormExt {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) :
    ContDiffOn ℝ ∞ (openFormExt φ) (U_ℂ : Set (Fin d → ℂ)) := fun z hz ↦ by
  obtain ⟨φg, V, hVU, hzV, hEq⟩ := exists_global_smoothForm_agree_nhds φ ⟨z, hz⟩
  have hcd : ContDiff ℝ ∞ (φg.1 : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] F)) :=
    isSmoothForm_modelSpace_iff.mp φg.isSmoothForm
  refine ((hcd.contDiffAt (x := z)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [V.isOpen.mem_nhds hzV] with w hw; rw [openFormExt_of_mem φ (hVU hw), hEq w hw]

/-- `formCoordFun φ` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_formCoordFun {U_ℂ : Opens (Fin d → ℂ)} {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) : ContDiffOn ℝ ∞ (formCoordFun φ) (chartDom U_ℂ) :=
  (contDiffOn_openFormExt φ).comp (coordToComplex d).contDiff.contDiffOn fun _ hx ↦ hx

/-- A `C^∞` function on `U_ℂ` into alternating forms defines a smooth form on `U_ℂ`. -/
theorem isSmoothForm_of_contDiffOn (U_ℂ : Opens (Fin d → ℂ)) {k : ℕ}
    {f : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] F)}
    (hf : ContDiffOn ℝ ∞ f (U_ℂ : Set (Fin d → ℂ))) :
    IsSmoothForm 𝓘(ℝ, Fin d → ℂ) ∞ (fun y : U_ℂ ↦ f y.1 : RoughForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k) := by
  let rf : RoughForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k := fun y ↦ f y.1
  change IsSmoothForm 𝓘(ℝ, Fin d → ℂ) ∞ rf; rw [isSmoothForm_def]; intro y₀
  obtain ⟨η, V, _, hη_cd, hη_supp, hyV, hη_one⟩ := exists_local_bump_open U_ℂ y₀
  have hηf : ContDiff ℝ ∞ (fun z ↦ η z • f z) :=
    contDiff_iff_contDiffAt.mpr fun z ↦ by
      by_cases hz : z ∈ (U_ℂ : Set (Fin d → ℂ))
      · exact hη_cd.contDiffAt.smul (hf.contDiffAt (U_ℂ.isOpen.mem_nhds hz))
      · refine contDiffAt_const (c := 0).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds
          (fun h ↦ hz (hη_supp h))] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  let gGlob : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) F k :=
    ⟨fun z ↦ η z • f z, (isSmoothForm_modelSpace_iff.mpr hηf).mem_smoothBundleForms⟩
  let gU := SmoothForm.mpullback (Subtype.val : U_ℂ → Fin d → ℂ) contMDiff_subtype_val gGlob
  refine (gU.isSmoothForm.contMDiff y₀).congr_of_eventuallyEq ?_
  filter_upwards [(V.isOpen.preimage continuous_subtype_val).mem_nhds hyV] with y hy
  congr 1; ext v
  have hpb : gU.1 y v = gGlob.1 y.1 (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (Subtype.val : U_ℂ → Fin d → ℂ) y (v i)) := by rw [SmoothForm.coe_mpullback, mpullback_apply]
  rw [hpb]; simp only [gGlob, Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply, hη_one y.1 hy, one_smul]; rfl

/-- Restrict a `C^∞` alternating-form function on `U_ℂ` to a `SmoothForm` on `U_ℂ`. -/
def smoothFormOfContDiffOn (U_ℂ : Opens (Fin d → ℂ)) {k : ℕ}
    (f : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] F))
    (hf : ContDiffOn ℝ ∞ f (U_ℂ : Set (Fin d → ℂ))) : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ F k :=
  ⟨fun y ↦ f y.1, (isSmoothForm_of_contDiffOn U_ℂ hf).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `smoothFormOfContDiffOn`. -/
@[simp] theorem smoothFormOfContDiffOn_apply (U_ℂ : Opens (Fin d → ℂ)) {k : ℕ}
    (f : (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] F))
    (hf : ContDiffOn ℝ ∞ f (U_ℂ : Set (Fin d → ℂ))) (y : U_ℂ) :
    (smoothFormOfContDiffOn U_ℂ f hf).1 y = f y.1 := rfl

end OpenFormCoord

section KahlerPointwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N]

private lemma kahlerOrientation_orientationAt' (y : N) :
    (kahlerOrientation (d := d) (M := N)).orientationAt y = _root_.Orientation.reindex ℝ (Fin d → ℂ)
      (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
      (TauCeti.complexOrientation (Fin d → ℂ)) := by
  change ((complexManifoldOrientation (Fin d → ℂ) N).reindex _).orientationAt y = _
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]; rfl

private lemma kahlerVolumeForm_stdRealBasis_ne_zero {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) (y : N) :
    ((kahlerVolumeForm hσ).1 y (stdRealBasis d : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
      ℂ) ≠ 0 := by
  let bT : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := stdRealBasis d
  let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace yg
  let bTg : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := stdRealBasis d
  change ((kahlerVolumeForm hσ).1 y bT : ℂ) ≠ 0
  rw [Complex.ofReal_ne_zero, kahlerVolumeForm_apply]
  change riemannianVolumeForm (kahlerWithMetricOrientation hσ) yg bTg ≠ 0
  rw [riemannianVolumeForm_apply]
  exact _root_.Orientation.volumeForm_apply_ne_zero_iff.mpr (stdRealBasis d).linearIndependent

private lemma mfderiv_ofWithMetric_apply' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) (y : N)
    (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y)) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.ofWithMetric : WithMetric hσ.toContMDiffRiemannianMetric → N)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y) w : Fin d → ℂ) = w :=
  congrArg (fun T : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y) →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) y ↦ (T w : Fin d → ℂ))
    (WithMetric.mfderiv_ofWithMetric (g := hσ.toContMDiffRiemannianMetric)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y))

private lemma toWithMetricForm_apply' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℝ k) (x : N)
    (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) :
    ((toWithMetricForm hσ α).1 (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v : ℝ) =
      (α.1 x (fun i ↦ (v i : Fin d → ℂ)) : ℝ) := by
  change ((SmoothForm.mpullback
    (WithMetric.ofWithMetric : WithMetric hσ.toContMDiffRiemannianMetric → N) _ α).1
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v : ℝ) = _
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  congr 1; funext i; exact mfderiv_ofWithMetric_apply' hσ x (v i)

private lemma kahlerRealHodgeStar_apply' {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℝ k) (x : N) (v : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (kahlerRealHodgeStar hσ hkl α).1 x v =
      RoughForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl (toWithMetricForm hσ α).1
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v := by
  change (SmoothForm.mpullback (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) _
    (SmoothForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl (toWithMetricForm hσ α))).1 x v = _
  rw [SmoothForm.coe_mpullback, mpullback_apply, WithMetric.mfderiv_toWithMetric,
    SmoothForm.coe_hodgeStar]; rfl

/-- Pointwise locality of `complexHodgeStar`. -/
theorem complexHodgeStar_congr_point {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    {φ₁ φ₂ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k} {y : N} (h : φ₁.1 y = φ₂.1 y) :
    (complexHodgeStar hσ hkl φ₁).1 y = (complexHodgeStar hσ hkl φ₂).1 y := by
  let ψ := φ₁ - φ₂; have hψ : ψ.1 y = 0 := sub_eq_zero.mpr h
  let η := complexHodgeStar hσ hkl ψ
  have hnorm0 : kahlerPointwiseInner hσ η η y = 0 := by
    have hlk : l + k = 2 * d := by omega
    let bT : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := stdRealBasis d
    have hw := wedgeC_conjForm_complexHodgeStar hσ hlk η η y (bT ∘ finCongr hlk)
    rw [show (bT ∘ finCongr hlk) ∘ finCongr hlk.symm = bT from by funext r; simp] at hw
    have hlhs0 : ((SmoothForm.wedgeWith mulℂ (conjForm η)
        (complexHodgeStar hσ hlk η)).1 y (bT ∘ finCongr hlk) : ℂ) = 0 := by
      rw [complexHodgeStar_complexHodgeStar hσ hkl hlk ψ, SmoothForm.wedgeWith_apply]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ ↦ ?_)
      have hv0 : ((-1 : ℂ) ^ k • ψ).1 y
          (fun j ↦ (bT ∘ finCongr hlk) (τ (Fin.natAdd l j))) = 0 := by
        change (-1 : ℂ) ^ k * (ψ.1 y _) = 0; rw [hψ]; simp
      rw [hv0, map_zero, smul_zero]
    exact (mul_eq_zero.mp (hw.symm.trans hlhs0)).resolve_right
      (kahlerVolumeForm_stdRealBasis_ne_zero hσ y)
  have h0 : η.1 y = 0 := (kahlerPointwiseInner_self_eq_zero_iff hσ η y).mp hnorm0
  rw [show η = complexHodgeStar hσ hkl φ₁ - complexHodgeStar hσ hkl φ₂ from map_sub _ _ _] at h0
  exact sub_eq_zero.mp h0

end KahlerPointwise

section KahlerLocalObjects

variable {U_ℂ : Opens (Fin d → ℂ)} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U_ℂ}

/-- Pointwise complex Hodge star operator `AltFormFiber d k →L[ℂ] AltFormFiber d l` on
`chartDom U_ℂ`. -/
def hodgeStarOp (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d) :
    CoordinateSpace (2 * d) → (AltFormFiber d k →L[ℂ] AltFormFiber d l) := by
  classical exact fun x ↦ if hx : x ∈ chartDom U_ℂ then
    ({ toFun := fun v ↦ altFormToFiber d l
          ((complexHodgeStar hσ hkl (constSmoothForm U_ℂ (altFormOfFiber d k v))).1
            ⟨coordToComplex d x, hx⟩)
       map_add' := fun _ _ ↦ by
         rw [map_add, constSmoothForm_add, map_add]; exact (altFormEquiv d l).map_add _ _
       map_smul' := fun c _ ↦ by
         rw [altFormOfFiber_smul, constSmoothForm_smul, map_smul]; exact altFormToFiber_smul d l c _
     } : AltFormFiber d k →ₗ[ℂ] AltFormFiber d l).toContinuousLinearMap else 0

/-- On `chartDom U_ℂ`, `hodgeStarOp` reproduces `complexHodgeStar` pointwise. -/
theorem hodgeStarOp_apply (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) :
    hodgeStarOp hσ hkl x (altFormToFiber d k (φ.1 ⟨coordToComplex d x, hx⟩)) =
      altFormToFiber d l ((complexHodgeStar hσ hkl φ).1 ⟨coordToComplex d x, hx⟩) := by
  classical
  let η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := φ.1 ⟨coordToComplex d x, hx⟩
  dsimp only [hodgeStarOp]; rw [dite_eq_left hx]
  change altFormToFiber d l ((complexHodgeStar hσ hkl
    (constSmoothForm U_ℂ (altFormOfFiber d k (altFormToFiber d k η)))).1
      ⟨coordToComplex d x, hx⟩) = _
  rw [altFormOfFiber_altFormToFiber]
  exact congrArg (altFormToFiber d l)
    (complexHodgeStar_congr_point hσ hkl (constSmoothForm_apply U_ℂ η _))

/-- `hodgeStarOp` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_hodgeStarOp (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d) :
    ContDiffOn ℝ ∞ (hodgeStarOp hσ hkl) (chartDom U_ℂ) := by
  let e := EuclideanSpace.basisFun (Fin (altFormDim d k)) ℂ
  let expr : CoordinateSpace (2 * d) → (AltFormFiber d k →L[ℂ] AltFormFiber d l) :=
    fun x ↦ ∑ i : Fin (altFormDim d k), (innerSL ℂ (e i)).smulRight (altFormToFiber d l
      (formCoordFun (complexHodgeStar hσ hkl (constSmoothForm U_ℂ (altFormOfFiber d k (e i)))) x))
  have hexpr : ContDiffOn ℝ ∞ expr (chartDom U_ℂ) := ContDiffOn.sum fun i _ ↦
    (((ContinuousLinearMap.smulRightL ℂ (AltFormFiber d k) (AltFormFiber d l)
        (innerSL ℂ (e i))).restrictScalars ℝ).comp (altFormToFiber d l)).contDiff.comp_contDiffOn
      (contDiffOn_formCoordFun
        (complexHodgeStar hσ hkl (constSmoothForm U_ℂ (altFormOfFiber d k (e i)))))
  refine hexpr.congr fun x hx ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hsum_apply : expr x v = ∑ i : Fin (altFormDim d k), inner ℂ (e i) v • altFormToFiber d l
      ((complexHodgeStar hσ hkl (constSmoothForm U_ℂ (altFormOfFiber d k (e i)))).1
        ⟨coordToComplex d x, hx⟩) := by
    simp only [expr, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, formCoordFun_of_mem _ hx]
  have hlhs : hodgeStarOp hσ hkl x v =
      ∑ i : Fin (altFormDim d k), inner ℂ (e i) v • hodgeStarOp hσ hkl x (e i) := by
    have h1 := congrArg (hodgeStarOp hσ hkl x) (e.sum_repr' v).symm
    rw [map_sum] at h1; exact h1.trans (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _)
  rw [hlhs, hsum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hodgeStarOp_apply hσ hkl (constSmoothForm U_ℂ (altFormOfFiber d k (e i))) hx
  rw [constSmoothForm_apply, altFormToFiber_altFormOfFiber] at hi; rw [hi]

/-- Real `(2 * d) × (2 * d)` Kähler metric matrix `G(x)_{jk} = σ_x(e_j, I • e_k)`. -/
def kahlerMetricMat (_hσ : σ.IsKahler (Fin d → ℂ)) (x : CoordinateSpace (2 * d)) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  fun j k ↦ formCoordFun σ x ![stdRealBasisVec d j, Complex.I • stdRealBasisVec d k]

/-- On `chartDom U_ℂ`, `kahlerMetricMat hσ x j k` equals the Riemannian inner product. -/
theorem kahlerMetricMat_eq_inner (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) (j k : Fin (2 * d)) :
    kahlerMetricMat hσ x j k =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric ⟨coordToComplex d x, hx⟩)) _
        (stdRealBasisVec d j) (stdRealBasisVec d k) := by
  let y : U_ℂ := ⟨coordToComplex d x, hx⟩
  let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y
  let uj : TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := stdRealBasisVec d j
  let uk : TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := stdRealBasisVec d k
  change (formCoordFun σ x ![stdRealBasisVec d j, Complex.I • stdRealBasisVec d k] : ℝ) =
    inner ℝ uj uk
  rw [formCoordFun_of_mem σ hx, WithMetric.inner_def, hσ.toContMDiffRiemannianMetric_inner,
    SmoothBundleForm.eval₂_apply, mfderiv_ofWithMetric_apply' hσ y uj,
    mfderiv_ofWithMetric_apply' hσ y uk]
  have hJ : (ofComplexManifold (Fin d → ℂ) U_ℂ).toEndomorphism y (stdRealBasisVec d k) =
      Complex.I • stdRealBasisVec d k := by rw [toEndomorphism_ofComplexManifold]; rfl
  change (σ.1 y ![stdRealBasisVec d j, Complex.I • stdRealBasisVec d k] : ℝ) =
    (σ.1 y ![stdRealBasisVec d j,
      (ofComplexManifold (Fin d → ℂ) U_ℂ).toEndomorphism y (stdRealBasisVec d k)] : ℝ); rw [hJ]

/-- Entries of `kahlerMetricMat` are `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_kahlerMetricMat_entry (hσ : σ.IsKahler (Fin d → ℂ)) (j k : Fin (2 * d)) :
    ContDiffOn ℝ ∞ (fun x ↦ kahlerMetricMat hσ x j k) (chartDom U_ℂ) :=
  (ContinuousAlternatingMap.apply ℝ _ ℝ
    ![stdRealBasisVec d j, Complex.I • stdRealBasisVec d k]).contDiff.comp_contDiffOn
    (contDiffOn_formCoordFun σ)

/-- `kahlerMetricMat hσ x` is symmetric on `chartDom U_ℂ`. -/
theorem kahlerMetricMat_symm (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : (kahlerMetricMat hσ x).transpose = kahlerMetricMat hσ x := by
  ext j k; rw [Matrix.transpose_apply, kahlerMetricMat_eq_inner hσ hx k j,
    kahlerMetricMat_eq_inner hσ hx j k]; exact real_inner_comm _ _

/-- `kahlerMetricMat hσ x` is strictly positive definite on `chartDom U_ℂ`. -/
theorem kahlerMetricMat_pos (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) {v : Fin (2 * d) → ℝ} (hv : v ≠ 0) :
    0 < ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), kahlerMetricMat hσ x j k * v j * v k := by
  let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric (⟨coordToComplex d x, hx⟩ : U_ℂ)
  let eb (j : Fin (2 * d)) : TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := stdRealBasisVec d j
  let w : TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := ∑ j : Fin (2 * d), v j • eb j
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hv; ext j
    have hvrep : WithLp.toLp 2 v = ∑ r : Fin (2 * d), v r • coordBasis r := by
      rw [((EuclideanSpace.basisFun (Fin (2 * d)) ℝ).sum_repr' (WithLp.toLp 2 v)).symm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
    have hs : coordToComplex d (WithLp.toLp 2 v) = ∑ r, v r • stdRealBasisVec d r := by
      rw [hvrep, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, coordToComplex_coordBasis]
    exact congrArg (fun u : CoordinateSpace (2 * d) ↦ u j)
      ((coordToComplex d).injective ((hs.trans hw0).trans (map_zero _).symm))
  have hinner : @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) yg) _ w w =
      ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), kahlerMetricMat hσ x j k * v j * v k := by
    dsimp only [w]; rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, kahlerMetricMat_eq_inner hσ hx j k]; ring
  rw [← hinner]; exact real_inner_self_pos.mpr hw_ne

/-- `kahlerMetricMat hσ x` has nonzero determinant on `chartDom U_ℂ`. -/
theorem kahlerMetricMat_det_ne_zero (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : (kahlerMetricMat hσ x).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := kahlerMetricMat_pos hσ hx hv_ne
  have h0 : ∑ j, ∑ k, kahlerMetricMat hσ x j k * v j * v k = 0 := by
    have h1 : ∑ j, v j * ((kahlerMetricMat hσ x).mulVec v j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [congrFun hv_mul j]; simp
    rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Inverse Kähler metric matrix `G(x)⁻¹` on `chartDom U_ℂ`. -/
def kahlerInvMetricMat (hσ : σ.IsKahler (Fin d → ℂ)) (x : CoordinateSpace (2 * d)) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ := (kahlerMetricMat hσ x)⁻¹

/-- `kahlerMetricMat hσ x * kahlerInvMetricMat hσ x = 1` on `chartDom U_ℂ`. -/
theorem kahlerMetricMat_mul_inv (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : kahlerMetricMat hσ x * kahlerInvMetricMat hσ x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (kahlerMetricMat_det_ne_zero hσ hx))

/-- `kahlerInvMetricMat hσ x * kahlerMetricMat hσ x = 1` on `chartDom U_ℂ`. -/
theorem kahlerInvMetricMat_mul (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : kahlerInvMetricMat hσ x * kahlerMetricMat hσ x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (kahlerMetricMat_det_ne_zero hσ hx))

/-- `kahlerInvMetricMat hσ x` is symmetric on `chartDom U_ℂ`. -/
theorem kahlerInvMetricMat_symm (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : (kahlerInvMetricMat hσ x).transpose = kahlerInvMetricMat hσ x := by
  rw [kahlerInvMetricMat, Matrix.transpose_nonsing_inv, kahlerMetricMat_symm hσ hx]

/-- `kahlerInvMetricMat hσ x` is strictly positive definite on `chartDom U_ℂ`. -/
theorem kahlerInvMetricMat_pos (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) {ξ : CoordinateSpace (2 * d)} (hξ : ξ ≠ 0) :
    0 < ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), kahlerInvMetricMat hσ x j k * ξ j * ξ k := by
  let v : Fin (2 * d) → ℝ := (kahlerInvMetricMat hσ x).mulVec (fun r ↦ ξ r)
  have hmul : (kahlerMetricMat hσ x).mulVec v = fun s ↦ ξ s := by
    simp only [v, Matrix.mulVec_mulVec, kahlerMetricMat_mul_inv hσ hx, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hξ <| by
    ext r; have h0 := congrFun hmul r; rw [hv0, Matrix.mulVec_zero] at h0; exact h0.symm
  have hpos := kahlerMetricMat_pos hσ hx hv_ne
  have heq : ∑ j, ∑ k, kahlerMetricMat hσ x j k * v j * v k =
      ∑ j, ∑ k, kahlerInvMetricMat hσ x j k * ξ j * ξ k := by
    have h1 : ∑ j, ∑ k, kahlerMetricMat hσ x j k * v j * v k =
        ∑ j, v j * ((kahlerMetricMat hσ x).mulVec v j) := Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, hmul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [v, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private theorem contDiffOn_prod_finset {n : ℕ} {ι : Type*}
    {U : Set (CoordinateSpace n)} {s : Finset ι} {f : ι → CoordinateSpace n → ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) : ContDiffOn ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) U)
  | @insert a s has ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun x ↦ Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contDiffOn_matrix_det {n m : ℕ} {U : Set (CoordinateSpace n)}
    {M : CoordinateSpace n → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U) : ContDiffOn ℝ ∞ (fun x ↦ (M x).det) U := by
  rw [show (fun x ↦ (M x).det) =
      fun x ↦ ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin m, M x (τ i) i from
    funext fun x ↦ by
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact ContDiffOn.sum fun τ _ ↦ contDiffOn_const.mul (contDiffOn_prod_finset fun i _ ↦ hM (τ i) i)

/-- Entries of `kahlerInvMetricMat` are `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_kahlerInvMetricMat_entry (hσ : σ.IsKahler (Fin d → ℂ)) (j k : Fin (2 * d)) :
    ContDiffOn ℝ ∞ (fun x ↦ kahlerInvMetricMat hσ x j k) (chartDom U_ℂ) := by
  have hdet := contDiffOn_matrix_det fun r s ↦ contDiffOn_kahlerMetricMat_entry hσ r s
  have hadj : ContDiffOn ℝ ∞ (fun x ↦ (kahlerMetricMat hσ x).adjugate j k) (chartDom U_ℂ) := by
    rw [show (fun x ↦ (kahlerMetricMat hσ x).adjugate j k) =
        fun x ↦ ((kahlerMetricMat hσ x).updateRow k (Pi.single j (1 : ℝ))).det from
      funext fun x ↦ Matrix.adjugate_apply _ j k]
    refine contDiffOn_matrix_det fun r s ↦ ?_
    by_cases hr : r = k
    · subst hr
      rw [show (fun x ↦ ((kahlerMetricMat hσ x).updateRow r (Pi.single j (1 : ℝ))) r s) =
          fun _ ↦ (Pi.single j (1 : ℝ) : Fin (2 * d) → ℝ) s from funext fun _ ↦ by simp]
      exact contDiffOn_const
    · rw [show (fun x ↦ ((kahlerMetricMat hσ x).updateRow k (Pi.single j (1 : ℝ))) r s) =
          fun x ↦ kahlerMetricMat hσ x r s from funext fun _ ↦ by simp [hr]]
      exact contDiffOn_kahlerMetricMat_entry hσ r s
  exact ((hdet.inv fun x hx ↦ kahlerMetricMat_det_ne_zero hσ hx).mul hadj).congr fun x _ ↦ by
    change (kahlerMetricMat hσ x)⁻¹ j k = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']; rfl

/-- Pointwise Kähler volume density `(kahlerVolumeForm hσ)(coordToComplex d x)(stdRealBasis d)`. -/
def kahlerVolDensity (hσ : σ.IsKahler (Fin d → ℂ)) (x : CoordinateSpace (2 * d)) : ℝ :=
  formCoordFun (kahlerVolumeForm hσ) x (stdRealBasis d)

/-- `kahlerVolDensity hσ` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_kahlerVolDensity (hσ : σ.IsKahler (Fin d → ℂ)) :
    ContDiffOn ℝ ∞ (kahlerVolDensity hσ) (chartDom U_ℂ) :=
  (ContinuousAlternatingMap.apply ℝ _ ℝ (stdRealBasis d)).contDiff.comp_contDiffOn
    (contDiffOn_formCoordFun (kahlerVolumeForm hσ))

/-- `kahlerVolDensity hσ` is strictly positive on `chartDom U_ℂ`. -/
theorem kahlerVolDensity_pos (hσ : σ.IsKahler (Fin d → ℂ)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : 0 < kahlerVolDensity hσ x := by
  let y : U_ℂ := ⟨coordToComplex d x, hx⟩
  let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace yg
  let bT : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := stdRealBasis d
  let bTg : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := stdRealBasis d
  rw [kahlerVolDensity, formCoordFun_of_mem _ hx]; change 0 < (kahlerVolumeForm hσ).1 y bT
  rw [kahlerVolumeForm_apply]
  change 0 < riemannianVolumeForm (kahlerWithMetricOrientation hσ) yg bTg
  rw [riemannianVolumeForm_apply]; refine _root_.Orientation.volumeForm_apply_pos_iff.mpr ?_
  rw [orientationAt_kahlerWithMetricOrientation, kahlerOrientation_orientationAt' y,
    ← stdRealBasis_orientation d]; rfl

/-- Smooth pointwise Hermitian metric operator `H(x)` for `(w y : ℂ) * kahlerPointwiseInner`. -/
def bundleMetricOp (hσ : σ.IsKahler (Fin d → ℂ)) (w : U_ℂ → ℝ) (p q : ℕ) :
    CoordinateSpace (2 * d) → (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q) := by
  classical
  let e := EuclideanSpace.basisFun (Fin (typeFormDim d p q)) ℂ
  exact fun x ↦ if hx : x ∈ chartDom U_ℂ then
    let y : U_ℂ := ⟨coordToComplex d x, hx⟩
    ∑ i, ∑ j, (((w y : ℝ) : ℂ) * kahlerPointwiseInner hσ
        (constSmoothForm U_ℂ (typeFormIncl d p q (e i)))
        (constSmoothForm U_ℂ (typeFormIncl d p q (e j))) y) •
      ((innerSL ℂ (e j)).smulRight (e i)) else 0

/-- Characteristic inner-product identity for `bundleMetricOp`. -/
theorem inner_bundleMetricOp_eq (hσ : σ.IsKahler (Fin d → ℂ)) (w : U_ℂ → ℝ) (p q : ℕ)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) (u v : TypeFormFiber d p q) :
    inner ℂ (bundleMetricOp hσ w p q x u) v = ((w ⟨coordToComplex d x, hx⟩ : ℝ) : ℂ) *
      kahlerPointwiseInner hσ (constSmoothForm U_ℂ (typeFormIncl d p q u))
        (constSmoothForm U_ℂ (typeFormIncl d p q v)) ⟨coordToComplex d x, hx⟩ := by
  classical
  let e := EuclideanSpace.basisFun (Fin (typeFormDim d p q)) ℂ
  let y : U_ℂ := ⟨coordToComplex d x, hx⟩
  let B : TypeFormFiber d p q → TypeFormFiber d p q → ℂ := fun a b ↦
    ((w y : ℝ) : ℂ) * kahlerPointwiseInner hσ
      (constSmoothForm U_ℂ (typeFormIncl d p q a))
      (constSmoothForm U_ℂ (typeFormIncl d p q b)) y
  have hB_add (a b₁ b₂ : TypeFormFiber d p q) : B a (b₁ + b₂) = B a b₁ + B a b₂ := by
    simp only [B, map_add, constSmoothForm_add, kahlerPointwiseInner_add_right, mul_add]
  have hB_smul (a : TypeFormFiber d p q) (c : ℂ) (b : TypeFormFiber d p q) :
      B a (c • b) = c * B a b := by
    simp only [B, typeFormIncl_smul, constSmoothForm_smul, kahlerPointwiseInner_smul_right]; ring
  have hB_symm (a b : TypeFormFiber d p q) : conj (B b a) = B a b := by
    simp only [B, map_mul, Complex.conj_ofReal, kahlerPointwiseInner_conj_symm]
  have hB_sum (a : TypeFormFiber d p q) {ι : Type} (s : Finset ι)
      (f : ι → TypeFormFiber d p q) : B a (∑ i ∈ s, f i) = ∑ i ∈ s, B a (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [show B a 0 = 0 by simpa using hB_smul a 0 0]
    | @insert k s hks ih => rw [Finset.sum_insert hks, hB_add, ih, Finset.sum_insert hks]
  have hHu : bundleMetricOp hσ w p q x u = ∑ i, B (e i) u • e i := by
    simp only [bundleMetricOp, dite_eq_left hx, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ j, B (e i) (e j) • (inner ℂ (e j) u • e i) = B (e i) u • e i
    rw [show ∑ j, B (e i) (e j) • (inner ℂ (e j) u • e i) =
        (∑ j, B (e i) (e j) * inner ℂ (e j) u) • e i from by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _]
    congr 1; conv_rhs => rw [(e.sum_repr' u).symm, hB_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hB_smul, mul_comm]
  rw [hHu, sum_inner]; conv_rhs => change B u v; rw [(e.sum_repr' v).symm, hB_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, hB_symm, hB_smul, mul_comm]

/-- `bundleMetricOp hσ w p q x` is self-adjoint on `chartDom U_ℂ`. -/
theorem bundleMetricOp_selfAdjoint (hσ : σ.IsKahler (Fin d → ℂ)) (w : U_ℂ → ℝ) (p q : ℕ)
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) (u v : TypeFormFiber d p q) :
    inner ℂ (bundleMetricOp hσ w p q x u) v = inner ℂ u (bundleMetricOp hσ w p q x v) := by
  rw [inner_bundleMetricOp_eq hσ w p q hx u v, ← inner_conj_symm,
    inner_bundleMetricOp_eq hσ w p q hx v u, map_mul, Complex.conj_ofReal,
    kahlerPointwiseInner_conj_symm]

/-- `bundleMetricOp hσ w p q x` is strictly positive definite on `chartDom U_ℂ` when `w > 0`. -/
theorem bundleMetricOp_pos (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ} (hw_pos : ∀ y, 0 < w y)
    (p q : ℕ) {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) {v : TypeFormFiber d p q}
    (hv : v ≠ 0) : 0 < (inner ℂ (bundleMetricOp hσ w p q x v) v).re := by
  rw [inner_bundleMetricOp_eq hσ w p q hx v v, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_pos (hw_pos ⟨coordToComplex d x, hx⟩)
    ((kahlerPointwiseInner_self_re_nonneg hσ _ _).lt_of_ne' fun hre ↦ ?_)
  have h0 := (kahlerPointwiseInner_self_eq_zero_iff hσ _ _).mp
    (Complex.ext hre (kahlerPointwiseInner_self_im hσ _ _))
  rw [constSmoothForm_apply] at h0
  exact hv (typeFormIncl_injective d p q (h0.trans (map_zero _).symm))

/-- Extend a real scalar function on `U_ℂ` by zero to `CoordinateSpace (2 * d)`. -/
def realScalarCoord (w : U_ℂ → ℝ) : CoordinateSpace (2 * d) → ℝ := by
  classical exact fun x ↦ if hx : x ∈ chartDom U_ℂ then w ⟨coordToComplex d x, hx⟩ else 0

/-- Evaluating `realScalarCoord` inside `chartDom U_ℂ`. -/
@[simp] theorem realScalarCoord_of_mem (w : U_ℂ → ℝ) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) : realScalarCoord w x = w ⟨coordToComplex d x, hx⟩ := by
  classical exact dite_eq_left hx

/-- Smoothness of a `ContMDiff` real scalar function on `U_ℂ` in coordinates. -/
theorem contDiffOn_realScalarCoord {w : U_ℂ → ℝ} (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) :
    ContDiffOn ℝ ∞ (realScalarCoord w) (chartDom U_ℂ) := by
  let f0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℝ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, Fin d → ℂ) w,
      (isSmoothForm_ofFunction_iff.mpr hw_sm).mem_smoothBundleForms⟩
  refine ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℝ 0).contDiff.comp_contDiffOn
    (contDiffOn_formCoordFun f0)).congr fun x hx ↦ ?_
  simp only [realScalarCoord_of_mem w hx, Function.comp_apply, formCoordFun_of_mem f0 hx]
  exact (RoughForm.ofFunction_apply w ⟨coordToComplex d x, hx⟩ (0 : Fin 0 → _)).symm

/-- `bundleMetricOp hσ w p q` is `C^∞` on `chartDom U_ℂ` whenever `w` is smooth. -/
theorem contDiffOn_bundleMetricOp (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (p q : ℕ) :
    ContDiffOn ℝ ∞ (bundleMetricOp hσ w p q) (chartDom U_ℂ) := by
  classical
  let e := EuclideanSpace.basisFun (Fin (typeFormDim d p q)) ℂ
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ if hx : x ∈ chartDom U_ℂ then
      ((w ⟨coordToComplex d x, hx⟩ : ℝ) : ℂ) else 0) (chartDom U_ℂ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_realScalarCoord hw_sm)).congr
      fun x hx ↦ by
        simp only [Function.comp_apply, Complex.ofRealCLM_apply, realScalarCoord_of_mem w hx,
          dite_eq_left hx]
  have hscalar (i j : Fin (typeFormDim d p q)) :
      ContDiffOn ℝ ∞ (fun x ↦ if hx : x ∈ chartDom U_ℂ then
          ((w ⟨coordToComplex d x, hx⟩ : ℝ) : ℂ) * kahlerPointwiseInner hσ
            (constSmoothForm U_ℂ (typeFormIncl d p q (e i)))
            (constSmoothForm U_ℂ (typeFormIncl d p q (e j))) ⟨coordToComplex d x, hx⟩
        else 0) (chartDom U_ℂ) := by
    have h2 : ContDiffOn ℝ ∞ (fun x ↦ if hx : x ∈ chartDom U_ℂ then
        kahlerPointwiseInner hσ (constSmoothForm U_ℂ (typeFormIncl d p q (e i)))
          (constSmoothForm U_ℂ (typeFormIncl d p q (e j))) ⟨coordToComplex d x, hx⟩
        else 0) (chartDom U_ℂ) := by
      by_cases hbd : p + q ≤ 2 * d
      · let l := 2 * d - (p + q); have hkl : (p + q) + l = 2 * d := by omega
        let η := SmoothForm.wedgeWith mulℂ
          (conjForm (constSmoothForm U_ℂ (typeFormIncl d p q (e i))))
          (complexHodgeStar hσ hkl (constSmoothForm U_ℂ (typeFormIncl d p q (e j))))
        let ev := ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℂ (stdRealBasis d ∘ finCongr hkl)
        have hden := Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contDiffOn_kahlerVolDensity hσ).inv fun x hx ↦ (kahlerVolDensity_pos hσ hx).ne')
        refine ((ev.contDiff.comp_contDiffOn (contDiffOn_formCoordFun η)).mul hden).congr
          fun x hx ↦ ?_
        simp only [dite_eq_left hx, Function.comp_apply, formCoordFun_of_mem η hx,
          Complex.ofRealCLM_apply]
        let y : U_ℂ := ⟨coordToComplex d x, hx⟩
        let bT : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y := stdRealBasis d
        have hw := wedgeC_conjForm_complexHodgeStar hσ hkl
          (constSmoothForm U_ℂ (typeFormIncl d p q (e i)))
          (constSmoothForm U_ℂ (typeFormIncl d p q (e j))) y (bT ∘ finCongr hkl)
        rw [show (bT ∘ finCongr hkl) ∘ finCongr hkl.symm = bT from by funext r; simp] at hw
        have hvol_eq : ((kahlerVolumeForm hσ).1 y bT : ℂ) = (kahlerVolDensity hσ x : ℂ) := by
          rw [kahlerVolDensity, formCoordFun_of_mem _ hx]; rfl
        change kahlerPointwiseInner hσ _ _ y = η.1 y (bT ∘ finCongr hkl) *
          (((kahlerVolDensity hσ x)⁻¹ : ℝ) : ℂ)
        rw [show η.1 y (bT ∘ finCongr hkl) = _ from hw, hvol_eq, mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (kahlerVolDensity_pos hσ hx).ne', Complex.ofReal_one, mul_one]
      · refine (contDiffOn_const (c := (0 : ℂ))).congr fun x hx ↦ ?_; rw [dite_eq_left hx]
        have h0 : typeFormIncl d p q (e i) = 0 :=
          continuousAlternatingMap_isOfType_eq_zero_of_lt (typeFormIncl_isOfType d p q (e i))
            (by omega)
        have hc0 : constSmoothForm U_ℂ (typeFormIncl d p q (e i)) = 0 := by
          ext y v; rw [constSmoothForm_apply, h0]; rfl
        rw [hc0]; simpa using kahlerPointwiseInner_smul_left hσ 0
          (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q))
          (constSmoothForm U_ℂ (typeFormIncl d p q (e j))) ⟨coordToComplex d x, hx⟩
    exact (h1.mul h2).congr fun x hx ↦ by simp only [dite_eq_left hx]
  let expr : CoordinateSpace (2 * d) → (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q) :=
    fun x ↦ ∑ i : Fin (typeFormDim d p q), ∑ j : Fin (typeFormDim d p q),
      (if hx : x ∈ chartDom U_ℂ then ((w ⟨coordToComplex d x, hx⟩ : ℝ) : ℂ) *
          kahlerPointwiseInner hσ (constSmoothForm U_ℂ (typeFormIncl d p q (e i)))
            (constSmoothForm U_ℂ (typeFormIncl d p q (e j))) ⟨coordToComplex d x, hx⟩
        else 0) • ((innerSL ℂ (e j)).smulRight (e i))
  have hexpr : ContDiffOn ℝ ∞ expr (chartDom U_ℂ) :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hscalar i j).smul contDiffOn_const
  exact hexpr.congr fun x hx ↦ by simp only [bundleMetricOp, dite_eq_left hx, expr, e]

/-- Pointwise inverse `(bundleMetricOp hσ w p q x)⁻¹` on `chartDom U_ℂ`. -/
def bundleMetricOpInv (hσ : σ.IsKahler (Fin d → ℂ)) (w : U_ℂ → ℝ) (p q : ℕ)
    (x : CoordinateSpace (2 * d)) : TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q :=
  Ring.inverse (bundleMetricOp hσ w p q x)

/-- On `chartDom U_ℂ`, `bundleMetricOp hσ w p q x` is invertible in the operator algebra. -/
theorem isUnit_bundleMetricOp (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ} (hw_pos : ∀ y, 0 < w y)
    (p q : ℕ) {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) :
    IsUnit (bundleMetricOp hσ w p q x) := by
  let L := bundleMetricOp hσ w p q x
  have hinj : Function.Injective L := fun u v huv ↦ by
    by_contra hne; have hpos := bundleMetricOp_pos hσ hw_pos p q hx (sub_ne_zero.mpr hne)
    rw [show L (u - v) = 0 from by rw [map_sub, huv, sub_self],
      inner_zero_left, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  let eqv := LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact isUnit_iff_exists.mpr ⟨eqv.symm.toLinearMap.toContinuousLinearMap,
    ContinuousLinearMap.ext fun v ↦ eqv.apply_symm_apply v,
    ContinuousLinearMap.ext fun v ↦ eqv.symm_apply_apply v⟩

/-- `bundleMetricOp x ∘ bundleMetricOpInv x = id` on `chartDom U_ℂ`. -/
@[simp] theorem bundleMetricOp_bundleMetricOpInv (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_pos : ∀ y, 0 < w y) (p q : ℕ) {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ)
    (v : TypeFormFiber d p q) : bundleMetricOp hσ w p q x (bundleMetricOpInv hσ w p q x v) = v :=
  congrArg (fun T : TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q ↦ T v)
    (Ring.mul_inverse_cancel _ (isUnit_bundleMetricOp hσ hw_pos p q hx))

/-- `bundleMetricOpInv x ∘ bundleMetricOp x = id` on `chartDom U_ℂ`. -/
@[simp] theorem bundleMetricOpInv_bundleMetricOp (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_pos : ∀ y, 0 < w y) (p q : ℕ) {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ)
    (v : TypeFormFiber d p q) : bundleMetricOpInv hσ w p q x (bundleMetricOp hσ w p q x v) = v :=
  congrArg (fun T : TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q ↦ T v)
    (Ring.inverse_mul_cancel _ (isUnit_bundleMetricOp hσ hw_pos p q hx))

/-- `bundleMetricOpInv hσ w p q` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_bundleMetricOpInv (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ) :
    ContDiffOn ℝ ∞ (bundleMetricOpInv hσ w p q) (chartDom U_ℂ) := fun x hx ↦ by
  obtain ⟨u, hu⟩ := isUnit_bundleMetricOp hσ hw_pos p q hx
  exact (show ContDiffAt ℝ ∞ (Ring.inverse : (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q) → _)
    (bundleMetricOp hσ w p q x) from hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt x
    (contDiffOn_bundleMetricOp hσ hw_sm p q x hx)

/-- Uniform upper and lower bounds for `(inner ℂ (H x v) v).re * ρ x` on compact subsets. -/
theorem exists_bundleMetricOp_bounds_on_compact (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ)
    {K : Set (CoordinateSpace (2 * d))} (hK : IsCompact K) (hKU : K ⊆ chartDom U_ℂ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x ∈ K, ∀ v : TypeFormFiber d p q,
      c₁ * ‖v‖ ^ 2 ≤ (inner ℂ (bundleMetricOp hσ w p q x v) v).re * kahlerVolDensity hσ x ∧
      (inner ℂ (bundleMetricOp hσ w p q x v) v).re * kahlerVolDensity hσ x ≤ c₂ * ‖v‖ ^ 2 := by
  let S : Set (TypeFormFiber d p q) := Metric.sphere 0 1
  let Φ : CoordinateSpace (2 * d) × TypeFormFiber d p q → ℝ := fun z ↦
    (inner ℂ (bundleMetricOp hσ w p q z.1 z.2) z.2).re * kahlerVolDensity hσ z.1
  have hcont : ContinuousOn Φ (K ×ˢ S) := by
    have hH := ((contDiffOn_bundleMetricOp hσ hw_sm p q).continuousOn.mono hKU).comp
      continuousOn_fst (fun _ (hz : _ ∈ K ×ˢ S) ↦ hz.1)
    have hρ := ((contDiffOn_kahlerVolDensity hσ).continuousOn.mono hKU).comp
      continuousOn_fst (fun _ (hz : _ ∈ K ×ˢ S) ↦ hz.1)
    exact (Complex.continuous_re.comp_continuousOn
      ((ContinuousOn.clm_apply hH continuousOn_snd).inner continuousOn_snd)).mul hρ
  have hunit (v : TypeFormFiber d p q) (hv : v ≠ 0) : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ S := by
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  by_cases hne : (K ×ˢ S).Nonempty
  · obtain ⟨z₁, hz₁, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn hne hcont
    obtain ⟨z₂, hz₂, hmax⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMaxOn hne hcont
    have hz₁_pos : 0 < Φ z₁ := mul_pos
      (bundleMetricOp_pos hσ hw_pos p q (hKU hz₁.1) fun h0 ↦ by
        have h := Metric.mem_sphere.mp hz₁.2; rw [h0, dist_zero_right, norm_zero] at h
        norm_num at h) (kahlerVolDensity_pos hσ (hKU hz₁.1))
    refine ⟨Φ z₁, hz₁_pos, Φ z₂, lt_of_lt_of_le hz₁_pos (hmin hz₂), fun x hx v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · let u : TypeFormFiber d p q := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hvu : v = ((‖v‖ : ℝ) : ℂ) • u := by
        simp only [u, smul_smul]; norm_cast
        rw [mul_inv_cancel₀ (norm_pos_iff.mpr hv).ne', one_smul]
      have hscale : Φ (x, v) = ‖v‖ ^ 2 * Φ (x, u) := by
        conv_lhs => rw [hvu]; dsimp only [Φ]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, ← sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_assoc]
      have hmin_x : Φ z₁ ≤ Φ (x, u) := hmin (Set.mk_mem_prod hx (hunit v hv))
      have hmax_x : Φ (x, u) ≤ Φ z₂ := hmax (Set.mk_mem_prod hx (hunit v hv))
      change Φ (x, v) ≥ _ ∧ Φ (x, v) ≤ _; rw [hscale]
      exact ⟨by nlinarith [sq_nonneg ‖v‖], by nlinarith [sq_nonneg ‖v‖]⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x hx v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · exact absurd ⟨(x, ((‖v‖⁻¹ : ℝ) : ℂ) • v), hx, hunit v hv⟩ hne

end KahlerLocalObjects

end LocalMetricObjects

/-! ### 4. Biholomorphic pullback invariance and coordinate integration -/

section PullbackAndIntegration

variable {d : ℕ}

section PullbackInvariance

variable {N₁ N₂ : Type*} [TopologicalSpace N₁] [ChartedSpace (Fin d → ℂ) N₁]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N₁] [TopologicalSpace N₂] [ChartedSpace (Fin d → ℂ) N₂]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N₂]

private lemma alternatingFormEquiv_map_eq' {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ} (e : V ≃ₗᵢ[ℝ] W)
    {α : V [⋀^Fin k]→L[ℝ] ℝ} {α' : W [⋀^Fin k]→L[ℝ] ℝ} {a : ⋀[ℝ]^k V}
    (ha : alternatingFormEquiv V k a = α) (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) :
    alternatingFormEquiv W k (exteriorPower.map k e.toLinearMap a) = α' := by
  ext w
  have h1 := congrArg (fun A : V [⋀^Fin k]→L[ℝ] ℝ ↦ A (e.symm ∘ w))
    (LinearIsometry.alternatingFormEquiv_map e.toLinearIsometry a)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ha, hα (e.symm ∘ w)] at h1
  have hcomp : (fun i ↦ e.toLinearIsometry.toContinuousLinearMap (e.symm (w i))) = w :=
    funext fun i ↦ e.apply_symm_apply (w i)
  have hcomp' : (e : V → W) ∘ e.symm ∘ w = w := funext fun i ↦ e.apply_symm_apply (w i)
  change alternatingFormEquiv W k (exteriorPower.map k e.toLinearMap a)
    (fun i ↦ e.toLinearIsometry.toContinuousLinearMap (e.symm (w i))) = _ at h1
  rwa [hcomp, hcomp'] at h1

private lemma formHodgeStar_congr_isometry' {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m k l : ℕ}
    [Fact (Module.finrank ℝ V = m)] [Fact (Module.finrank ℝ W = m)]
    (hklV : k + l = Module.finrank ℝ V) (hklW : k + l = Module.finrank ℝ W)
    (e : V ≃ₗᵢ[ℝ] W) (oV : _root_.Orientation ℝ V (Fin m)) (oW : _root_.Orientation ℝ W (Fin m))
    (hor : _root_.Orientation.map (Fin m) e.toLinearEquiv oV = oW)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (α' : W [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) (v : Fin l → V) :
    oW.formHodgeStar hklW α' (e ∘ v) = oV.formHodgeStar hklV α v := by
  obtain ⟨a, ha⟩ := (alternatingFormEquiv V k).surjective α
  rw [← ha, ← alternatingFormEquiv_map_eq' e ha hα, Orientation.formHodgeStar_alternatingFormEquiv,
    Orientation.formHodgeStar_alternatingFormEquiv, ← hor, oV.hodgeStar_map e hklV hklW a]
  have h2 := congrArg (fun A : V [⋀^Fin l]→L[ℝ] ℝ ↦ A v)
    (LinearIsometry.alternatingFormEquiv_map e.toLinearIsometry (oV.hodgeStar hklV a))
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2; exact h2

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N₁] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N₂] in
private lemma mfderiv_holomorphic_apply_eq {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) (x : N₁) (v : Fin d → ℂ) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x v : Fin d → ℂ) =
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x v : Fin d → ℂ) :=
  congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ L v)
    ((hf.mdifferentiableAt (x := x) (n := ∞) (by simp)).mfderiv_restrictScalars (𝕜 := ℝ))

private def holoTangentIsometry {f : N₁ → N₂} (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f)
    {hfℝ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f}
    {σ₁ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₁} (hσ₁ : σ₁.IsKahler (Fin d → ℂ))
    {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₂} (hσ₂ : σ₂.IsKahler (Fin d → ℂ))
    (hσ_pb : σ₁ = SmoothForm.mpullback f hfℝ σ₂)
    (x : N₁) (hbij : Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x)) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x) ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f x)) :=
  let L : TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x)
      ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f x)) :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x).toLinearMap hbij
  { toLinearEquiv := L
    norm_map' := fun u ↦ by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
      let u₀ : Fin d → ℂ := u; let Lu₀ : Fin d → ℂ := L u
      let vC : TangentSpace 𝓘(ℂ, Fin d → ℂ) x := u₀
      have hC : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x (Complex.I • vC) : Fin d → ℂ) =
          Complex.I • (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x vC : Fin d → ℂ) :=
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x).map_smul Complex.I vC
      have hJ : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x (Complex.I • u₀) : Fin d → ℂ) =
          Complex.I • Lu₀ :=
        (mfderiv_holomorphic_apply_eq hf x (Complex.I • u₀)).trans
          (hC.trans (congrArg (Complex.I • ·) (mfderiv_holomorphic_apply_eq hf x u₀).symm))
      rw [WithMetric.inner_def, WithMetric.inner_def, hσ₁.toContMDiffRiemannianMetric_inner,
        hσ₂.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply,
        SmoothBundleForm.eval₂_apply, mfderiv_ofWithMetric_apply' hσ₁ x u,
        mfderiv_ofWithMetric_apply' hσ₂ (f x) (L u)]
      have hJ₁ : (ofComplexManifold (Fin d → ℂ) N₁).toEndomorphism x u₀ = Complex.I • u₀ := by
        rw [toEndomorphism_ofComplexManifold]; rfl
      have hJ₂ : (ofComplexManifold (Fin d → ℂ) N₂).toEndomorphism (f x) Lu₀ =
          Complex.I • Lu₀ := by rw [toEndomorphism_ofComplexManifold]; rfl
      change (σ₂.1 (f x) ![Lu₀, (ofComplexManifold (Fin d → ℂ) N₂).toEndomorphism (f x) Lu₀] : ℝ) =
        (σ₁.1 x ![u₀, (ofComplexManifold (Fin d → ℂ) N₁).toEndomorphism x u₀] : ℝ)
      rw [hσ_pb, SmoothForm.coe_mpullback, mpullback_apply, hJ₁, hJ₂]
      congr 1; ext i; fin_cases i
      · rfl
      · exact hJ.symm }

private lemma holoTangentIsometry_orientation {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f)
    {hfℝ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f}
    {σ₁ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₁} (hσ₁ : σ₁.IsKahler (Fin d → ℂ))
    {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₂} (hσ₂ : σ₂.IsKahler (Fin d → ℂ))
    (hσ_pb : σ₁ = SmoothForm.mpullback f hfℝ σ₂)
    (x : N₁) (hbij : Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x)) :
    _root_.Orientation.map (Fin (2 * d))
        (holoTangentIsometry hf hσ₁ hσ₂ hσ_pb x hbij).toLinearEquiv
        ((kahlerWithMetricOrientation hσ₁).orientationAt
          (WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x)) =
      (kahlerWithMetricOrientation hσ₂).orientationAt
        (WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f x)) := by
  let fC : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x).toLinearMap
  let fR : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x).toLinearMap
  have hEq (v : Fin d → ℂ) : fR v = fC v := mfderiv_holomorphic_apply_eq hf x v
  let Lc : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective fC
    ⟨fun u v h ↦ hbij.1 ((hEq u).trans (h.trans (hEq v).symm)),
     fun w ↦ let ⟨v, hv⟩ := hbij.2 w; ⟨v, (hEq v).symm.trans hv⟩⟩
  let eR : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ) :=
    (holoTangentIsometry hf hσ₁ hσ₂ hσ_pb x hbij).toLinearEquiv
  have hLeq : eR = Lc.restrictScalars ℝ := LinearEquiv.ext hEq
  rw [orientationAt_kahlerWithMetricOrientation, orientationAt_kahlerWithMetricOrientation]
  change _root_.Orientation.map (Fin (2 * d)) eR
      ((kahlerOrientation (d := d) (M := N₁)).orientationAt x) =
    (kahlerOrientation (d := d) (M := N₂)).orientationAt (f x)
  rw [kahlerOrientation_orientationAt' x, kahlerOrientation_orientationAt' (f x), hLeq,
    _root_.Orientation.map_reindex, Lc.map_complexOrientation_self]

/-- Pullback of `kahlerVolumeForm` under a holomorphic local diffeomorphism. -/
theorem mpullback_kahlerVolumeForm {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f)
    {hfℝ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f}
    {σ₁ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₁} (hσ₁ : σ₁.IsKahler (Fin d → ℂ))
    {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₂} (hσ₂ : σ₂.IsKahler (Fin d → ℂ))
    (hσ_pb : σ₁ = SmoothForm.mpullback f hfℝ σ₂)
    (hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x)) :
    SmoothForm.mpullback f hfℝ (kahlerVolumeForm hσ₂) = kahlerVolumeForm hσ₁ := by
  ext x v
  let x₁ := WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x
  let x₂ := WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f x)
  let _ := (kahlerWithMetricOrientation hσ₁).fact_finrank_tangentSpace x₁
  let _ := (kahlerWithMetricOrientation hσ₂).fact_finrank_tangentSpace x₂
  let e : TangentSpace 𝓘(ℝ, Fin d → ℂ) x₁ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x₂ :=
    holoTangentIsometry hf hσ₁ hσ₂ hσ_pb x (hbij x)
  let vg : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x₁ := v
  rw [SmoothForm.coe_mpullback, mpullback_apply, kahlerVolumeForm_apply, kahlerVolumeForm_apply]
  change riemannianVolumeForm (kahlerWithMetricOrientation hσ₂) x₂ (e ∘ vg) =
    riemannianVolumeForm (kahlerWithMetricOrientation hσ₁) x₁ vg
  rw [riemannianVolumeForm_apply, riemannianVolumeForm_apply,
    ← holoTangentIsometry_orientation hf hσ₁ hσ₂ hσ_pb x (hbij x),
    _root_.Orientation.volumeForm_map]
  congr 1; funext i; exact e.symm_apply_apply (vg i)

/-- Pullback of `complexHodgeStar` under a holomorphic local diffeomorphism. -/
theorem mpullback_complexHodgeStar {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f)
    {hfℝ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f}
    {σ₁ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₁} (hσ₁ : σ₁.IsKahler (Fin d → ℂ))
    {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₂} (hσ₂ : σ₂.IsKahler (Fin d → ℂ))
    (hσ_pb : σ₁ = SmoothForm.mpullback f hfℝ σ₂)
    (hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x))
    {k l : ℕ} (hkl : k + l = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N₂ ℂ k) :
    SmoothForm.mpullback f hfℝ (complexHodgeStar hσ₂ hkl φ) =
      complexHodgeStar hσ₁ hkl (SmoothForm.mpullback f hfℝ φ) := by
  have hreal (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) N₂ ℝ k) :
      SmoothForm.mpullback f hfℝ (kahlerRealHodgeStar hσ₂ hkl α) =
        kahlerRealHodgeStar hσ₁ hkl (SmoothForm.mpullback f hfℝ α) := by
    ext x v
    let x₁ := WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x
    let x₂ := WithMetric.toWithMetric hσ₂.toContMDiffRiemannianMetric (f x)
    let _ := (kahlerWithMetricOrientation hσ₁).fact_finrank_tangentSpace x₁
    let _ := (kahlerWithMetricOrientation hσ₂).fact_finrank_tangentSpace x₂
    let e : TangentSpace 𝓘(ℝ, Fin d → ℂ) x₁ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x₂ :=
      holoTangentIsometry hf hσ₁ hσ₂ hσ_pb x (hbij x)
    let vg : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) x₁ := v
    have hα (w : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x₁) :
        ((toWithMetricForm hσ₁ (SmoothForm.mpullback f hfℝ α)).1 x₁ w : ℝ) =
        ((toWithMetricForm hσ₂ α).1 x₂ (e ∘ w) : ℝ) := by
      rw [toWithMetricForm_apply', toWithMetricForm_apply', SmoothForm.coe_mpullback]
      let w₀ : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := fun i ↦ (w i : Fin d → ℂ)
      change (mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f α.1 x w₀ : ℝ) = _
      rw [mpullback_apply]; rfl
    have hmain := formHodgeStar_congr_isometry'
      (hkl.trans ((kahlerWithMetricOrientation hσ₁).fact_finrank_tangentSpace x₁).out.symm)
      (hkl.trans ((kahlerWithMetricOrientation hσ₂).fact_finrank_tangentSpace x₂).out.symm)
      e _ _ (holoTangentIsometry_orientation hf hσ₁ hσ₂ hσ_pb x (hbij x)) _ _ hα vg
    have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 (WithMetric hσ₁.toContMDiffRiemannianMetric) :=
      IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 (WithMetric hσ₂.toContMDiffRiemannianMetric) :=
      IsManifold.of_le (n := ∞) (by simp)
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    have h2 := kahlerRealHodgeStar_apply' hσ₂ hkl α (f x) (e ∘ vg)
    have h1 := kahlerRealHodgeStar_apply' hσ₁ hkl (SmoothForm.mpullback f hfℝ α) x vg
    rw [RoughForm.hodgeStar_apply] at h1 h2; exact h2.trans (hmain.trans h1.symm)
  have hcm {m : ℕ} (L : ℂ →L[ℝ] ℝ) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N₂ ℂ m) :
      SmoothForm.mapCoeff L (SmoothForm.mpullback f hfℝ ψ) =
        SmoothForm.mpullback f hfℝ (SmoothForm.mapCoeff L ψ) := by
    ext y v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mpullback,
      mpullback_apply]
  ext x v; apply Complex.ext
  · have h : SmoothForm.mapCoeff Complex.reCLM
        (SmoothForm.mpullback f hfℝ (complexHodgeStar hσ₂ hkl φ)) =
        SmoothForm.mapCoeff Complex.reCLM
          (complexHodgeStar hσ₁ hkl (SmoothForm.mpullback f hfℝ φ)) := by
      rw [hcm, mapCoeff_re_complexHodgeStar, mapCoeff_re_complexHodgeStar, hcm, hreal]
    simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply] using
      congrArg (fun η ↦ η.1 x v) h
  · have h : SmoothForm.mapCoeff Complex.imCLM
        (SmoothForm.mpullback f hfℝ (complexHodgeStar hσ₂ hkl φ)) =
        SmoothForm.mapCoeff Complex.imCLM
          (complexHodgeStar hσ₁ hkl (SmoothForm.mpullback f hfℝ φ)) := by
      rw [hcm, mapCoeff_im_complexHodgeStar, mapCoeff_im_complexHodgeStar, hcm, hreal]
    simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.imCLM_apply] using
      congrArg (fun η ↦ η.1 x v) h

/-- Pullback invariance of `kahlerPointwiseInner` under a holomorphic local diffeomorphism. -/
theorem mpullback_kahlerPointwiseInner {f : N₁ → N₂}
    (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f)
    {hfℝ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f}
    {σ₁ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₁} (hσ₁ : σ₁.IsKahler (Fin d → ℂ))
    {σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N₂} (hσ₂ : σ₂.IsKahler (Fin d → ℂ))
    (hσ_pb : σ₁ = SmoothForm.mpullback f hfℝ σ₂)
    (hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x))
    {k : ℕ} (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N₂ ℂ k) (x : N₁) :
    kahlerPointwiseInner hσ₁ (SmoothForm.mpullback f hfℝ φ) (SmoothForm.mpullback f hfℝ ψ) x =
      kahlerPointwiseInner hσ₂ φ ψ (f x) := by
  by_cases hbd : k ≤ 2 * d
  · let l := 2 * d - k; have hkl : k + l = 2 * d := by omega
    let bT : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := stdRealBasis d
    let df := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f x
    have hw₁ := wedgeC_conjForm_complexHodgeStar hσ₁ hkl (SmoothForm.mpullback f hfℝ φ)
      (SmoothForm.mpullback f hfℝ ψ) x (bT ∘ finCongr hkl)
    have hw₂ := wedgeC_conjForm_complexHodgeStar hσ₂ hkl φ ψ (f x) (df ∘ bT ∘ finCongr hkl)
    rw [show (bT ∘ finCongr hkl) ∘ finCongr hkl.symm = bT from by funext r; simp] at hw₁
    rw [show (df ∘ bT ∘ finCongr hkl) ∘ finCongr hkl.symm = df ∘ bT from by funext r; simp] at hw₂
    have hvol : ((kahlerVolumeForm hσ₂).1 (f x) (df ∘ bT) : ℂ) =
        ((kahlerVolumeForm hσ₁).1 x bT : ℂ) := by
      congr 1; rw [← mpullback_kahlerVolumeForm hf hσ₁ hσ₂ hσ_pb hbij, SmoothForm.coe_mpullback,
        mpullback_apply]; rfl
    have hconj : conjForm (SmoothForm.mpullback f hfℝ φ) =
        SmoothForm.mpullback f hfℝ (conjForm φ) := by
      ext y v; rw [conjForm_apply, SmoothForm.coe_mpullback, mpullback_apply,
        SmoothForm.coe_mpullback, mpullback_apply, conjForm_apply]
    have hpb_wedge : (SmoothForm.wedgeWith mulℂ (conjForm (SmoothForm.mpullback f hfℝ φ))
          (complexHodgeStar hσ₁ hkl (SmoothForm.mpullback f hfℝ ψ))).1 x (bT ∘ finCongr hkl) =
        (SmoothForm.wedgeWith mulℂ (conjForm φ) (complexHodgeStar hσ₂ hkl ψ)).1
          (f x) (df ∘ bT ∘ finCongr hkl) := by
      rw [hconj, ← mpullback_complexHodgeStar hf hσ₁ hσ₂ hσ_pb hbij hkl ψ,
        ← SmoothForm.mpullback_wedgeWith, SmoothForm.coe_mpullback, mpullback_apply]; rfl
    have hmul : kahlerPointwiseInner hσ₁ (SmoothForm.mpullback f hfℝ φ)
          (SmoothForm.mpullback f hfℝ ψ) x * ((kahlerVolumeForm hσ₁).1 x bT : ℂ) =
        kahlerPointwiseInner hσ₂ φ ψ (f x) * ((kahlerVolumeForm hσ₁).1 x bT : ℂ) := by
      rw [← hw₁, hpb_wedge, hw₂, hvol]
    exact mul_right_cancel₀ (kahlerVolumeForm_stdRealBasis_ne_zero hσ₁ x) hmul
  · have hφ0 : φ = 0 := by
      ext y v
      have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) y) = 2 * d := by
        change Module.finrank ℝ (Fin d → ℂ) = 2 * d
        rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
      have hy0 : φ.1 y = 0 := ContinuousAlternatingMap.eq_zero_of_finrank_lt (φ.1 y)
        (by rw [Fintype.card_fin, hfr]; omega)
      exact congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) y [⋀^Fin k]→L[ℝ] ℂ ↦ A v) hy0
    subst hφ0
    have h1 := kahlerPointwiseInner_smul_left hσ₁ 0 (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) N₁ ℂ k)
      (SmoothForm.mpullback f hfℝ ψ) x
    have h2 := kahlerPointwiseInner_smul_left hσ₂ 0 (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) N₂ ℂ k) ψ (f x)
    simp only [map_zero, zero_smul, zero_mul] at h1 h2 ⊢; rw [h1, h2]

end PullbackInvariance

/-- Coordinate integration formula for a compactly supported smooth top form supported inside a
single holomorphic chart `(chartAt (Fin d → ℂ) α).source` of a complex manifold `M`. -/
theorem integralTopForm_kahlerOrientation_of_tsupport_subset_chart {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    {η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ (2 * d)}
    (hcomp : IsCompact (_root_.tsupport (α := (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℝ) η.1)) (α : M)
    (hsupp : _root_.tsupport (α := (Fin d → ℂ) [⋀^Fin (2 * d)]→L[ℝ] ℝ) η.1 ⊆
      (chartAt (Fin d → ℂ) α).source) :
    integralTopForm (kahlerOrientation (d := d) (M := M)) η.1 =
      ∫ x in (coordToComplex d) ⁻¹' (chartAt (Fin d → ℂ) α).target,
        (mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (chartAt (Fin d → ℂ) α).symm η.1) (coordToComplex d x) (stdRealBasis d) := by
  let l : Manifold.OrientationLift 𝓘(ℝ, Fin d → ℂ) M (Fin (2 * d)) :=
    (Manifold.OrientationLift.ofHasGroupoid (TauCeti.complexOrientation (Fin d → ℂ))
      TauCeti.card_fin_two_mul_finrank_complex).reindex
      (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
  have hmk : kahlerOrientation (d := d) (M := M) = Manifold.Orientation.mk l := by
    ext x; rw [kahlerOrientation_orientationAt' x, Manifold.Orientation.orientationAt_mk,
      Manifold.OrientationLift.orientationAt_reindex,
      Manifold.OrientationLift.orientationAt_ofHasGroupoid]; rfl
  have hb : (stdRealBasis d).orientation = l.modelOrientation :=
    (stdRealBasis_orientation d).trans (by
      rw [Manifold.OrientationLift.reindex_modelOrientation,
        Manifold.OrientationLift.ofHasGroupoid_modelOrientation])
  rw [hmk, integralTopForm_of_tsupport_subset_chart l (η.isSmoothForm.of_le (by simp))
    hcomp α hsupp (stdRealBasis d) hb]
  have htgt : (extChartAt 𝓘(ℝ, Fin d → ℂ) α).target = (chartAt (Fin d → ℂ) α).target := by
    rw [extChartAt_target]; simp
  have heq : ∫ y in (extChartAt 𝓘(ℝ, Fin d → ℂ) α).target,
      (l.signAt α ((extChartAt 𝓘(ℝ, Fin d → ℂ) α).symm y) : ℝ) *
        mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) α).symm η.1 y
          (stdRealBasis d) ∂(stdRealBasis d).addHaar =
      ∫ y in (chartAt (Fin d → ℂ) α).target,
        mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (chartAt (Fin d → ℂ) α).symm η.1 y
          (stdRealBasis d) ∂(stdRealBasis d).addHaar := by
    rw [htgt]
    refine setIntegral_congr_fun (chartAt (Fin d → ℂ) α).open_target.measurableSet fun y hy ↦ ?_
    have hsrc : (extChartAt 𝓘(ℝ, Fin d → ℂ) α).symm y ∈ (chartAt (Fin d → ℂ) α).source := by
      simpa [extChartAt_source] using (extChartAt 𝓘(ℝ, Fin d → ℂ) α).map_target (htgt ▸ hy)
    rw [Manifold.OrientationLift.signAt_of_mem _ hsrc, Manifold.OrientationLift.reindex_sign,
      Manifold.OrientationLift.ofHasGroupoid_sign]; simp
  rw [heq, ← integral_indicator (chartAt (Fin d → ℂ) α).open_target.measurableSet,
    integral_stdRealBasis_addHaar, ← integral_indicator
      ((chartAt (Fin d → ℂ) α).open_target.preimage (coordToComplex d).continuous).measurableSet]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    by_cases hx : coordToComplex d x ∈ (chartAt (Fin d → ℂ) α).target <;> simp [Set.indicator, hx])

end PullbackAndIntegration

end AlgebraicGeometry.Kollar
