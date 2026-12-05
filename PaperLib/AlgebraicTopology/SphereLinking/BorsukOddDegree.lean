module

public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.AlgebraicTopology.Singular.Transfer.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.Topology.Circle.Degree

/-!
# Smith Transfer Exactness and Borsuk's Antipodal Odd-Degree Theorem

This module establishes P. A. Smith's two-sheeted covering chain short exact sequence over
`ZMod 2` for the antipodal quotient covering `S^m → ℝP^m`, proves that every continuous odd
self-map of `S^m` (`m ≥ 1`) induces isomorphisms on `ZMod 2`-singular homology of `ℝP^m` up to
degree `m` and on `H_m(S^m; ZMod 2)`, and deduces **Borsuk's Antipodal Odd-Degree Theorem** on unit
spheres of arbitrary nontrivial finite-dimensional real normed spaces (across arbitrary universes),
together with radially normalized odd maps, the companion even-map even-degree theorem, the
Borsuk–Ulam theorem, and sharpness benchmarks.

## Main declarations

- `ContinuousLinearEquiv.unitSphereHomeomorph`: odd radial-normalization homeomorphism
  `Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1` induced by `e : E ≃L[ℝ] F`.
- `ContinuousMap.normalizeToSphere`: radially normalized continuous self-map
  `x ↦ ⟨‖e (g x)‖⁻¹ • e (g x), ...⟩` of `Metric.sphere (0 : E) 1` associated to `e : F ≃L[ℝ] E`
  and a continuous nowhere-vanishing map `g : Metric.sphere (0 : E) 1 → F`.
- `AlgebraicTopology.descendOddMap`,
  `AlgebraicTopology.smithTransferChainMap`,
  `AlgebraicTopology.smithProjChainMap`,
  `AlgebraicTopology.smithShortComplex`,
  `AlgebraicTopology.shortExact_smithShortComplex`: Smith two-sheeted covering chain
  short exact sequence `0 ⟶ C_•(ℝP^m; ZMod 2) ⟶ C_•(S^m; ZMod 2) ⟶ C_•(ℝP^m; ZMod 2) ⟶ 0` and
  equivariant transfer naturality under odd self-maps.
- `AlgebraicTopology.isIso_smithShortComplex_δ`,
  `AlgebraicTopology.isIso_homologyMap_smithTransferChainMap_top`,
  `AlgebraicTopology.isIso_singularHomologyMap_descendOddMap`,
  `AlgebraicTopology.isIso_singularHomologyMap_of_map_neg`: connecting-homomorphism,
  top-transfer, projective-homology, and sphere-top-homology `ZMod 2`-isomorphisms.
- `ContinuousMap.odd_sphereDegree_of_map_neg`,
  `ContinuousMap.sphereDegree_zmod2_eq_one_of_map_neg`,
  `ContinuousMap.sphereDegree_ne_zero_of_map_neg`,
  `ContinuousMap.surjective_unitSphere_of_map_neg`,
  `ContinuousMap.not_nullhomotopic_unitSphere_of_map_neg`: Borsuk's antipodal odd-degree theorem and
  its surjectivity and non-nullhomotopy corollaries on arbitrary nontrivial finite-dimensional real
  normed spaces.
- `ContinuousMap.odd_sphereDegree_normalizeToSphere`,
  `ContinuousMap.sphereDegree_normalizeToSphere_zmod2_eq_one`: odd mapping degree of radially
  normalized continuous nowhere-vanishing odd maps.
- `ContinuousMap.even_sphereDegree_of_map_neg_eq`,
  `ContinuousMap.sphereDegree_zmod2_eq_zero_of_map_neg_eq`: companion parity law showing every
  continuous even self-map `f (-x) = f x` of `Metric.sphere (0 : E) 1` has even mapping degree.
- `ContinuousMap.exists_apply_eq_zero_of_map_neg_of_finrank_lt`,
  `ContinuousMap.exists_apply_eq_apply_neg_of_finrank_lt`: the Borsuk–Ulam theorem for continuous
  maps from `Metric.sphere (0 : E) 1` into lower-dimensional real normed spaces.
- `ContinuousMap.circleSquaringMap`, `ContinuousMap.even_sphereDegree_circleSquaringMap`,
  `ContinuousMap.sphereDegree_circleSquaringMap_ne_zero`: the even squaring map `z ↦ z^2` on
  `Metric.sphere (0 : ℂ) 1` with nonzero even mapping degree, witnessing sharpness of the oddness
  hypothesis.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology
open scoped Simplicial

/-! ### 1. Odd radial normalization homeomorphisms and normalized sphere maps -/

namespace ContinuousLinearEquiv

private lemma image_ne_zero_of_mem_unitSphere {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (x : sphere (0 : E) 1) : e x ≠ 0 := by
  intro h0
  have hx0 : (x : E) = 0 := e.map_eq_zero_iff.mp h0
  have h1 := mem_sphere_zero_iff_norm.mp x.2
  rw [hx0, norm_zero] at h1; exact zero_ne_one h1

private lemma norm_inv_smul_mem_unitSphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma norm_inv_smul_left_inv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    ‖e.symm (‖e x‖⁻¹ • e x)‖⁻¹ • e.symm (‖e x‖⁻¹ • e x) = (x : E) := by
  have hpos : 0 < ‖e x‖ := norm_pos_iff.mpr (image_ne_zero_of_mem_unitSphere e x)
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  calc
    ‖e.symm (‖e x‖⁻¹ • e x)‖⁻¹ • e.symm (‖e x‖⁻¹ • e x)
      = (|‖e x‖⁻¹| * ‖(x : E)‖)⁻¹ • (‖e x‖⁻¹ • (x : E)) := by simp [norm_smul]
    _ = (‖e x‖ * ‖e x‖⁻¹) • (x : E) := by
          rw [hx, mul_one, abs_of_pos (inv_pos.mpr hpos), inv_inv, smul_smul]
    _ = (x : E) := by rw [mul_inv_cancel₀ hpos.ne', one_smul]

/-- Odd radial-normalization homeomorphism `Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1`
induced by a continuous linear equivalence `e : E ≃L[ℝ] F`, sending `x ↦ ‖e x‖⁻¹ • e x`. -/
def unitSphereHomeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun x := ⟨‖e x‖⁻¹ • e x, norm_inv_smul_mem_unitSphere (image_ne_zero_of_mem_unitSphere e x)⟩
  invFun y := ⟨‖e.symm y‖⁻¹ • e.symm y,
    norm_inv_smul_mem_unitSphere (image_ne_zero_of_mem_unitSphere e.symm y)⟩
  left_inv x := Subtype.ext (norm_inv_smul_left_inv e x)
  right_inv y := Subtype.ext (norm_inv_smul_left_inv e.symm y)
  continuous_toFun := ((((e.continuous.comp continuous_subtype_val).norm.inv₀ fun x ↦
    norm_ne_zero_iff.mpr (image_ne_zero_of_mem_unitSphere e x)).smul
      (e.continuous.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := ((((e.symm.continuous.comp continuous_subtype_val).norm.inv₀ fun y ↦
    norm_ne_zero_iff.mpr (image_ne_zero_of_mem_unitSphere e.symm y)).smul
      (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _)

/-- Explicit definition of `ContinuousLinearEquiv.unitSphereHomeomorph`. -/
theorem unitSphereHomeomorph_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    (e.unitSphereHomeomorph x : F) = ‖e x‖⁻¹ • e x := (rfl)

@[simp, grind =]
theorem coe_unitSphereHomeomorph_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    (e.unitSphereHomeomorph x : F) = ‖e x‖⁻¹ • e x := (rfl)

@[simp, grind =]
theorem unitSphereHomeomorph_symm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    e.unitSphereHomeomorph.symm = e.symm.unitSphereHomeomorph := (rfl)

@[simp, grind =]
theorem unitSphereHomeomorph_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    e.unitSphereHomeomorph (-x) = -e.unitSphereHomeomorph x := by
  apply Subtype.ext; simp [map_neg, norm_neg, smul_neg]

end ContinuousLinearEquiv

namespace ContinuousMap

/-- Radially normalized continuous self-map `x ↦ ⟨‖e (g x)‖⁻¹ • e (g x), ...⟩` of
`Metric.sphere (0 : E) 1` associated to a continuous linear equivalence `e : F ≃L[ℝ] E` and a
continuous nowhere-vanishing map `g : Metric.sphere (0 : E) 1 → F`. -/
def normalizeToSphere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E) (g : sphere (0 : E) 1 → F)
    (hg_cont : Continuous g) (hg_ne : ∀ x, g x ≠ 0) :
    C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  ⟨fun x ↦ ⟨‖e (g x)‖⁻¹ • e (g x), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (e.map_eq_zero_iff.not.mpr (hg_ne x)))]⟩,
    (((continuous_norm.comp (e.continuous.comp hg_cont)).inv₀ fun x ↦
      norm_ne_zero_iff.mpr (e.map_eq_zero_iff.not.mpr (hg_ne x))).smul
        (e.continuous.comp hg_cont)).subtype_mk _⟩

/-- Explicit evaluation formula for `ContinuousMap.normalizeToSphere`. -/
theorem normalizeToSphere_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E) (g : sphere (0 : E) 1 → F)
    (hg_cont : Continuous g) (hg_ne : ∀ x, g x ≠ 0) (x : sphere (0 : E) 1) :
    (normalizeToSphere e g hg_cont hg_ne x : E) = ‖e (g x)‖⁻¹ • e (g x) := (rfl)

@[simp, grind =]
theorem coe_normalizeToSphere_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E) (g : sphere (0 : E) 1 → F)
    (hg_cont : Continuous g) (hg_ne : ∀ x, g x ≠ 0) (x : sphere (0 : E) 1) :
    (normalizeToSphere e g hg_cont hg_ne x : E) = ‖e (g x)‖⁻¹ • e (g x) := (rfl)

/-- If `g : Metric.sphere (0 : E) 1 → F` is odd (`∀ x, g (-x) = -g x`), then its radial
normalization `ContinuousMap.normalizeToSphere e g hg_cont hg_ne` is odd. -/
theorem normalizeToSphere_neg_of_map_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] E) {g : sphere (0 : E) 1 → F}
    (hg_cont : Continuous g) (hg_ne : ∀ x, g x ≠ 0) (hg_odd : ∀ x, g (-x) = -g x)
    (x : sphere (0 : E) 1) :
    normalizeToSphere e g hg_cont hg_ne (-x) = -normalizeToSphere e g hg_cont hg_ne x := by
  apply Subtype.ext; simp [hg_odd, map_neg, norm_neg, smul_neg]

end ContinuousMap

/-! ### 2. Smith two-sheeted covering chain short exact sequence and `ZMod 2` homology -/

namespace AlgebraicTopology

section SmithSequence

open IsCoveringMap TauCeti TauCeti.RealProjectiveSpace TauCeti.TopCat

private instance instFactPrimeTwoSmith : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev zmod2Obj : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

private abbrev sphereTop (m : ℕ) : TopCat.{0} :=
  TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

private abbrev projTop (m : ℕ) : TopCat.{0} := TopCat.of (RealProjectiveSpace m)

private abbrev mkHom (m : ℕ) : sphereTop m ⟶ projTop m := TopCat.ofHom ⟨mk m, continuous_mk m⟩

private lemma finite_fiber_mkHom (m : ℕ) (b : projTop m) : Finite ↥(mkHom m ⁻¹' {b}) :=
  (isQuotientCoveringMap_mk m).finite_fiber b

/-- Unique continuous self-map `f̄ : ℝP^m → ℝP^m` descended from a continuous odd self-map
`f : S^m → S^m` (`∀ x, f (-x) = -f x`) along the antipodal quotient `mk m : S^m → ℝP^m`. -/
def descendOddMap (m : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hf : ∀ x, f (-x) = -f x) :
    C(RealProjectiveSpace m, RealProjectiveSpace m) where
  toFun := RealProjectiveSpace.lift m (fun x ↦ mk m (f x)) (fun x ↦ by rw [hf, mk_neg])
  continuous_toFun := (isQuotientMap_mk m).continuous_iff.mpr <|
    ((continuous_mk m).comp f.continuous).congr fun x ↦
      (RealProjectiveSpace.lift_mk m (fun y ↦ mk m (f y)) _ x).symm

/-- Explicit definition of `AlgebraicTopology.descendOddMap`. -/
theorem descendOddMap_def (m : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hf : ∀ x, f (-x) = -f x) :
    ⇑(descendOddMap m f hf) =
      RealProjectiveSpace.lift m (fun x ↦ mk m (f x)) (fun x ↦ by rw [hf, mk_neg]) := (rfl)

@[simp, grind =]
theorem descendOddMap_mk (m : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hf : ∀ x, f (-x) = -f x)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    descendOddMap m f hf (mk m x) = mk m (f x) :=
  RealProjectiveSpace.lift_mk m (fun y ↦ mk m (f y)) _ x

/-- Singular transfer chain map `C_•(ℝP^m; ZMod 2) ⟶ C_•(S^m; ZMod 2)` of the two-sheeted
antipodal covering `mk m : S^m → ℝP^m`. -/
def smithTransferChainMap (m : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace m))).chainComplex
        (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) ⟶
      (TopCat.toSSet.obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).chainComplex
        (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) :=
  IsCoveringMap.singularTransfer (p := mkHom m) (isCoveringMap_mk m)
    (finite_fiber_mkHom m) zmod2Obj

/-- Explicit definition of `AlgebraicTopology.smithTransferChainMap`. -/
theorem smithTransferChainMap_def (m : ℕ) :
    smithTransferChainMap m =
      IsCoveringMap.singularTransfer
        (p := (TopCat.ofHom ⟨mk m, continuous_mk m⟩ :
          TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ⟶
            TopCat.of (RealProjectiveSpace m)))
        (isCoveringMap_mk m) (fun b ↦ (isQuotientCoveringMap_mk m).finite_fiber b)
        (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) := (rfl)

/-- Singular projection chain map `C_•(S^m; ZMod 2) ⟶ C_•(ℝP^m; ZMod 2)` induced by
`mk m : S^m → ℝP^m`. -/
def smithProjChainMap (m : ℕ) :
    (TopCat.toSSet.obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).chainComplex
        (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) ⟶
      (TopCat.toSSet.obj (TopCat.of (RealProjectiveSpace m))).chainComplex
        (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) :=
  SSet.chainComplexMap (TopCat.toSSet.map (mkHom m)) zmod2Obj

/-- Explicit definition of `AlgebraicTopology.smithProjChainMap`. -/
theorem smithProjChainMap_def (m : ℕ) :
    smithProjChainMap m =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨mk m, continuous_mk m⟩))
        (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) := (rfl)

private lemma sphere_neg_ne_self {m : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : -x ≠ x := fun h ↦ by
  have htwo : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact congrArg Subtype.val h
  have hx0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hnorm := mem_sphere_zero_iff_norm.mp x.2
  rw [hx0, norm_zero] at hnorm; exact zero_ne_one hnorm

private def antipodalHom (m : ℕ) : sphereTop m ⟶ sphereTop m :=
  TopCat.ofHom (ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin (m + 1))))

private abbrev negSimplex {m k : ℕ} (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
    (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌ :=
  (TopCat.toSSet.map (antipodalHom m)).app (Opposite.op ⦋k⦌) τ

private lemma negSimplex_ne_self {m k : ℕ} (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
    negSimplex τ ≠ τ := fun h ↦ by
  let x₀ := SimplexCategory.toTopInitialVertex.{0} ⦋k⦌
  have heval := congrArg (fun s ↦ simplexMap s x₀) h
  rw [simplexMap_app] at heval
  exact sphere_neg_ne_self (simplexMap τ x₀)
    ((ContinuousMap.sphereAntipodal_apply _).symm.trans heval)

private lemma mkHom_comp_antipodal (m : ℕ) : antipodalHom m ≫ mkHom m = mkHom m :=
  TopCat.ext fun x ↦ by
    change mk m (ContinuousMap.sphereAntipodal _ x) = mk m x
    rw [ContinuousMap.sphereAntipodal_apply, mk_neg]

private lemma map_mkHom_negSimplex {m k : ℕ} (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
    (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) (negSimplex τ) =
      (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ := by
  change ((TopCat.toSSet.map (antipodalHom m) ≫ TopCat.toSSet.map (mkHom m)).app _) τ = _
  rw [← Functor.map_comp, mkHom_comp_antipodal]

private lemma map_mkHom_eq_iff {m k : ℕ}
    (τ₁ τ₂ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
    (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ₁ =
        (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ₂ ↔
      τ₁ = τ₂ ∨ τ₁ = negSimplex τ₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · set s := (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ₂
    let x₀ := SimplexCategory.toTopInitialVertex.{0} ⦋k⦌
    have hp : IsCoveringMap (mkHom m) := isCoveringMap_mk m
    have hbij := hp.bijOn_simplexMap_apply s x₀
    have hτ₁ : τ₁ ∈ (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) ⁻¹' {s} := h
    have hτ₂ : τ₂ ∈ (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) ⁻¹' {s} := rfl
    have hmk : mk m (simplexMap τ₁ x₀) = mk m (simplexMap τ₂ x₀) :=
      (hbij.mapsTo hτ₁).trans (hbij.mapsTo hτ₂).symm
    rcases (mk_eq_mk_iff m _ _).mp hmk with heq | hneg
    · exact Or.inl (hbij.injOn hτ₁ hτ₂ heq)
    · refine Or.inr (hbij.injOn hτ₁ (map_mkHom_negSimplex τ₂) ?_)
      rw [hneg, simplexMap_app]; exact (ContinuousMap.sphereAntipodal_apply _).symm
  · rintro (rfl | rfl)
    · rfl
    · exact map_mkHom_negSimplex τ₂

private lemma map_mkHom_surjective (m k : ℕ) :
    Function.Surjective ((TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌)) := fun s ↦ by
  let x₀ := SimplexCategory.toTopInitialVertex.{0} ⦋k⦌
  obtain ⟨e₀, he₀⟩ := mk_surjective m (simplexMap s x₀)
  have hp : IsCoveringMap (mkHom m) := isCoveringMap_mk m
  obtain ⟨τ, hτ, -⟩ := (hp.bijOn_simplexMap_apply s x₀).surjOn he₀
  exact ⟨τ, hτ⟩

@[reassoc]
private lemma ιChainComplex_smithTransfer_of_lift {m k : ℕ}
    (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
    (TopCat.toSSet.obj (projTop m)).ιChainComplex
        ((TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ) ≫
      (smithTransferChainMap m).f k =
      (TopCat.toSSet.obj (sphereTop m)).ιChainComplex τ +
        (TopCat.toSSet.obj (sphereTop m)).ιChainComplex (negSimplex τ) := by
  classical
  have hfin_eq : (IsCoveringMap.finite_preimage_singleton_toSSet_map_app (p := mkHom m)
      (isCoveringMap_mk m) (finite_fiber_mkHom m)
      ((TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ)).toFinset =
      {τ, negSimplex τ} := by
    ext τ'
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, map_mkHom_eq_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [smithTransferChainMap, ιChainComplex_singularTransfer_f, hfin_eq,
    Finset.sum_pair (negSimplex_ne_self τ).symm]

/-- Composing the Smith singular transfer with the projection chain map over `ZMod 2` vanishes:
`smithTransferChainMap m ≫ smithProjChainMap m = 0`. -/
@[simp, grind =]
theorem smithTransfer_comp_proj_eq_zero (m : ℕ) :
    smithTransferChainMap m ≫ smithProjChainMap m = 0 := by
  apply HomologicalComplex.Hom.ext; funext k
  refine (TopCat.toSSet.obj (projTop m)).chainComplex_hom_ext fun s ↦ ?_
  obtain ⟨τ, rfl⟩ := map_mkHom_surjective m k s
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, comp_zero,
    ιChainComplex_smithTransfer_of_lift_assoc, Preadditive.add_comp, smithProjChainMap,
    SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, map_mkHom_negSimplex]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun v ↦ ?_
  change ((TopCat.toSSet.obj (projTop m)).ιChainComplex (R := zmod2Obj) _ v) +
      ((TopCat.toSSet.obj (projTop m)).ιChainComplex (R := zmod2Obj) _ v) = 0
  rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

/-- The Smith chain-level short complex
`C_•(ℝP^m; ZMod 2) ⟶ C_•(S^m; ZMod 2) ⟶ C_•(ℝP^m; ZMod 2)` over `ZMod 2`. -/
def smithShortComplex (m : ℕ) : ShortComplex (ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :=
  ShortComplex.mk (smithTransferChainMap m) (smithProjChainMap m)
    (smithTransfer_comp_proj_eq_zero m)

/-- Explicit definition of `AlgebraicTopology.smithShortComplex`. -/
theorem smithShortComplex_def (m : ℕ) :
    smithShortComplex m =
      ShortComplex.mk (smithTransferChainMap m) (smithProjChainMap m)
        (smithTransfer_comp_proj_eq_zero m) := (rfl)

private lemma fins_smithTransfer_apply {m k : ℕ}
    (b : ((TopCat.toSSet.obj (projTop m)).chainComplex zmod2Obj).X k)
    (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
    (TopCat.toSSet.obj (sphereTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k
        ((smithTransferChainMap m).f k b) τ =
      (TopCat.toSSet.obj (projTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k b
        ((TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ) := by
  classical
  let eB := (TopCat.toSSet.obj (projTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k
  let eE := (TopCat.toSSet.obj (sphereTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k
  let p_k := (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌)
  let L₁ : ((TopCat.toSSet.obj (projTop m)).chainComplex zmod2Obj).X k →ₗ[ZMod 2] ZMod 2 :=
    (Finsupp.lapply (R := ZMod 2) τ).comp (eE.toLinearMap.comp ((smithTransferChainMap m).f k).hom)
  let L₂ : ((TopCat.toSSet.obj (projTop m)).chainComplex zmod2Obj).X k →ₗ[ZMod 2] ZMod 2 :=
    (Finsupp.lapply (R := ZMod 2) (p_k τ)).comp eB.toLinearMap
  suffices hL : L₁ = L₂ from LinearMap.congr_fun hL b
  refine (TopCat.toSSet.obj (projTop m)).chainComplex_linearMap_ext fun s v ↦ ?_
  obtain ⟨τ₀, rfl⟩ := map_mkHom_surjective m k s
  have htr : (smithTransferChainMap m).f k
      ((TopCat.toSSet.obj (projTop m)).ιChainComplex (R := zmod2Obj) (p_k τ₀) v) =
      (TopCat.toSSet.obj (sphereTop m)).ιChainComplex (R := zmod2Obj) τ₀ v +
        (TopCat.toSSet.obj (sphereTop m)).ιChainComplex (R := zmod2Obj) (negSimplex τ₀) v :=
    ConcreteCategory.congr_hom (ιChainComplex_smithTransfer_of_lift τ₀) v
  dsimp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
  change eE ((smithTransferChainMap m).f k
      ((TopCat.toSSet.obj (projTop m)).ιChainComplex (R := zmod2Obj) (p_k τ₀) v)) τ =
    eB ((TopCat.toSSet.obj (projTop m)).ιChainComplex (R := zmod2Obj) (p_k τ₀) v) (p_k τ)
  rw [htr, map_add, SSet.chainsLinearEquivFinsupp_ιChainComplex,
    SSet.chainsLinearEquivFinsupp_ιChainComplex, SSet.chainsLinearEquivFinsupp_ιChainComplex,
    Finsupp.coe_add, Pi.add_apply]
  by_cases h : p_k τ = p_k τ₀
  · rw [h, Finsupp.single_eq_same]
    rcases (map_mkHom_eq_iff τ τ₀).mp h with rfl | rfl
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (negSimplex_ne_self τ).symm, add_zero]
    · rw [Finsupp.single_eq_of_ne (negSimplex_ne_self τ₀), Finsupp.single_eq_same, zero_add]
  · have h₁ : τ ≠ τ₀ := fun h' ↦ h (congrArg p_k h')
    have h₂ : τ ≠ negSimplex τ₀ := fun h' ↦ h ((congrArg p_k h').trans (map_mkHom_negSimplex τ₀))
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h₁, Finsupp.single_eq_of_ne h₂, add_zero]

private lemma fins_smithProj_apply {m k : ℕ}
    (c : ((TopCat.toSSet.obj (sphereTop m)).chainComplex zmod2Obj).X k)
    (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
    (TopCat.toSSet.obj (projTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k
        ((smithProjChainMap m).f k c) ((TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ) =
      (TopCat.toSSet.obj (sphereTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k c τ +
        (TopCat.toSSet.obj (sphereTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k c
          (negSimplex τ) := by
  classical
  let eE := (TopCat.toSSet.obj (sphereTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k
  let p_k := (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌)
  rw [smithProjChainMap, SSet.chainsLinearEquivFinsupp_chainComplexMap_f]
  have hmd : ∀ g : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌ →₀ ZMod 2,
      Finsupp.mapDomain p_k g (p_k τ) = g τ + g (negSimplex τ) := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ =>
      rw [Finsupp.mapDomain_add, Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Pi.add_apply, hg₁, hg₂]; ring
    | single τ₀ v =>
      rw [Finsupp.mapDomain_single]
      by_cases h : p_k τ₀ = p_k τ
      · rw [h, Finsupp.single_eq_same]
        rcases (map_mkHom_eq_iff τ₀ τ).mp h with rfl | rfl
        · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (negSimplex_ne_self τ₀), add_zero]
        · rw [Finsupp.single_eq_of_ne (negSimplex_ne_self τ).symm, Finsupp.single_eq_same, zero_add]
      · have h₁ : τ₀ ≠ τ := fun h' ↦ h (congrArg p_k h')
        have h₂ : τ₀ ≠ negSimplex τ :=
          fun h' ↦ h ((congrArg p_k h').trans (map_mkHom_negSimplex τ))
        rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne h₁.symm,
          Finsupp.single_eq_of_ne h₂.symm, add_zero]
  exact hmd (eE c)

/-- **Smith transfer short exactness**: for every `m ∈ ℕ`,
`0 ⟶ C_•(ℝP^m; ZMod 2) ⟶ C_•(S^m; ZMod 2) ⟶ C_•(ℝP^m; ZMod 2) ⟶ 0` is a short exact sequence
of chain complexes in `ModuleCat (ZMod 2)`. -/
theorem shortExact_smithShortComplex (m : ℕ) : (smithShortComplex m).ShortExact := by
  classical
  rw [smithShortComplex_def]
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  change (ShortComplex.mk ((smithTransferChainMap m).f k) ((smithProjChainMap m).f k)
    (HomologicalComplex.congr_hom (smithTransfer_comp_proj_eq_zero m) k)).ShortExact
  let eB := (TopCat.toSSet.obj (projTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k
  let eE := (TopCat.toSSet.obj (sphereTop m)).chainsLinearEquivFinsupp (k := ZMod 2) (ZMod 2) k
  let p_k := (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌)
  refine
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr fun c ↦ ?_
      mono_f := (ModuleCat.mono_iff_injective _).mpr fun b₁ b₂ hb ↦ ?_
      epi_g := (ModuleCat.epi_iff_surjective _).mpr fun b ↦ ?_ }
  · refine ⟨fun hc ↦ ?_, ?_⟩
    · change (smithProjChainMap m).f k c = 0 at hc
      have hpair (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) :
          eE c (negSimplex τ) = eE c τ := by
        have hsum : eE c τ + eE c (negSimplex τ) = 0 := by
          rw [← fins_smithProj_apply c τ, hc, map_zero, Finsupp.zero_apply]
        exact (CharTwo.add_eq_zero.mp hsum).symm
      have hfib {τ₁ τ₂ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌}
          (hp : p_k τ₁ = p_k τ₂) : eE c τ₁ = eE c τ₂ := by
        rcases (map_mkHom_eq_iff τ₁ τ₂).mp hp with rfl | rfl
        · rfl
        · exact hpair τ₂
      let S_supp : Finset ((TopCat.toSSet.obj (projTop m)) _⦋k⦌) := (eE c).support.image p_k
      let b₀ : (TopCat.toSSet.obj (projTop m)) _⦋k⦌ →₀ ZMod 2 :=
        Finsupp.onFinset S_supp
          (fun s ↦ if h : ∃ τ ∈ (eE c).support, p_k τ = s then eE c h.choose else 0)
          (fun s hne ↦ by
            split_ifs at hne with hex
            · obtain ⟨τ, hτ, rfl⟩ := hex
              exact Finset.mem_image_of_mem p_k hτ
            · exact absurd rfl hne)
      have hb₀ (τ : (TopCat.toSSet.obj (sphereTop m)) _⦋k⦌) : b₀ (p_k τ) = eE c τ := by
        change (if h : ∃ τ' ∈ (eE c).support, p_k τ' = p_k τ then eE c h.choose else 0) = eE c τ
        split_ifs with hex
        · exact hfib hex.choose_spec.2
        · symm
          rw [← Finsupp.notMem_support_iff]
          exact fun hmem ↦ hex ⟨τ, hmem, rfl⟩
      refine ⟨eB.symm b₀, eE.injective ?_⟩
      ext τ
      change eE ((smithTransferChainMap m).f k (eB.symm b₀)) τ = eE c τ
      rw [fins_smithTransfer_apply, LinearEquiv.apply_symm_apply, hb₀]
    · rintro ⟨b, rfl⟩
      exact ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (smithTransfer_comp_proj_eq_zero m) k) b
  · apply eB.injective; ext s
    obtain ⟨τ, rfl⟩ := map_mkHom_surjective m k s
    change eB b₁ (p_k τ) = eB b₂ (p_k τ)
    rw [← fins_smithTransfer_apply b₁ τ, ← fins_smithTransfer_apply b₂ τ]
    exact congrArg (fun x ↦ eE x τ) hb
  · refine ⟨eE.symm ((eB b).sum fun s v ↦
        Finsupp.single (map_mkHom_surjective m k s).choose v), ?_⟩
    apply eB.injective
    have hlin : ∀ g : (TopCat.toSSet.obj (projTop m)) _⦋k⦌ →₀ ZMod 2,
        eB ((smithProjChainMap m).f k (eE.symm
          (g.sum fun s v ↦ Finsupp.single (map_mkHom_surjective m k s).choose v))) = g := by
      intro g
      rw [smithProjChainMap, SSet.chainsLinearEquivFinsupp_chainComplexMap_f,
        LinearEquiv.apply_symm_apply]
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ hg₁ hg₂ =>
        rw [Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _)
          (fun _ _ _ ↦ Finsupp.single_add _ _ _), Finsupp.mapDomain_add, hg₁, hg₂]
      | single s v =>
        rw [Finsupp.sum_single_index (Finsupp.single_zero _), Finsupp.mapDomain_single,
          (map_mkHom_surjective m k s).choose_spec]
    exact hlin (eB b)

/-- **Equivariant naturality of the Smith transfer**: for any continuous odd self-map
`f : S^m → S^m`, the singular chain map of `descendOddMap m f hf` commutes with
`smithTransferChainMap m`. -/
theorem descendOddMap_chainComplexMap_comp_smithTransferChainMap (m : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hf : ∀ x, f (-x) = -f x) :
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (descendOddMap m f hf)))
        (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) ≫ smithTransferChainMap m =
      smithTransferChainMap m ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
          (ModuleCat.of.{0} (ZMod 2) (ZMod 2)) := by
  apply HomologicalComplex.Hom.ext; funext k
  refine (TopCat.toSSet.obj (projTop m)).chainComplex_hom_ext fun s ↦ ?_
  obtain ⟨τ, rfl⟩ := map_mkHom_surjective m k s
  have hf_mk : TopCat.ofHom f ≫ mkHom m = mkHom m ≫ TopCat.ofHom (descendOddMap m f hf) :=
    TopCat.ext fun x ↦ (descendOddMap_mk m f hf x).symm
  have hf_neg : antipodalHom m ≫ TopCat.ofHom f = TopCat.ofHom f ≫ antipodalHom m :=
    TopCat.ext fun x ↦ by
      change f (ContinuousMap.sphereAntipodal _ x) = ContinuousMap.sphereAntipodal _ (f x)
      rw [ContinuousMap.sphereAntipodal_apply, ContinuousMap.sphereAntipodal_apply, hf]
  let τ' := (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋k⦌) τ
  have hlift : (TopCat.toSSet.map (TopCat.ofHom (descendOddMap m f hf))).app (Opposite.op ⦋k⦌)
      ((TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ) =
      (TopCat.toSSet.map (mkHom m)).app (Opposite.op ⦋k⦌) τ' := by
    change ((TopCat.toSSet.map (mkHom m) ≫
        TopCat.toSSet.map (TopCat.ofHom (descendOddMap m f hf))).app _) τ =
      ((TopCat.toSSet.map (TopCat.ofHom f) ≫ TopCat.toSSet.map (mkHom m)).app _) τ
    rw [← Functor.map_comp, ← Functor.map_comp, hf_mk]
  have hneg : (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋k⦌) (negSimplex τ) =
      negSimplex τ' := by
    change ((TopCat.toSSet.map (antipodalHom m) ≫ TopCat.toSSet.map (TopCat.ofHom f)).app _) τ =
      ((TopCat.toSSet.map (TopCat.ofHom f) ≫ TopCat.toSSet.map (antipodalHom m)).app _) τ
    rw [← Functor.map_comp, ← Functor.map_comp, hf_neg]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    hlift, ιChainComplex_smithTransfer_of_lift, ιChainComplex_smithTransfer_of_lift_assoc,
    Preadditive.add_comp, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, hneg]

private lemma pathConnectedSpace_euclideanSphere_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]; omega
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin (m + 1))) zero_le_one)

private lemma homologyMap_smithTransfer_eq_zero_of_lt {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    HomologicalComplex.homologyMap (smithTransferChainMap m) k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have : PathConnectedSpace (sphereTop m) := pathConnectedSpace_euclideanSphere_of_one_le hm
    obtain ⟨x₀⟩ := instNonemptySphere m
    let εS : ((TopCat.toSSet.obj (sphereTop m)).chainComplex zmod2Obj).homology 0 ⟶ zmod2Obj :=
      (sphereTop m).singularHomology₀ε zmod2Obj
    let εP : ((TopCat.toSSet.obj (projTop m)).chainComplex zmod2Obj).homology 0 ⟶ zmod2Obj :=
      (projTop m).singularHomology₀ε zmod2Obj
    let secS : zmod2Obj ⟶ ((TopCat.toSSet.obj (sphereTop m)).chainComplex zmod2Obj).homology 0 :=
      singularHomology₀Section zmod2Obj (X := sphereTop m) x₀
    have hsec0 := singularHomology₀ε_singularHomology₀Section zmod2Obj (X := sphereTop m) x₀
    have hsec : εS ≫ secS = 𝟙 _ := hsec0
    have hπ_ε : HomologicalComplex.homologyMap (smithProjChainMap m) 0 ≫ εP = εS :=
      singularHomologyMap_singularHomology₀ε zmod2Obj (mkHom m)
    have htr_π : HomologicalComplex.homologyMap (smithTransferChainMap m) 0 ≫
        HomologicalComplex.homologyMap (smithProjChainMap m) 0 = 0 := by
      rw [← HomologicalComplex.homologyMap_comp, smithTransfer_comp_proj_eq_zero,
        HomologicalComplex.homologyMap_zero]
    calc
      HomologicalComplex.homologyMap (smithTransferChainMap m) 0
        = HomologicalComplex.homologyMap (smithTransferChainMap m) 0 ≫ (εS ≫ secS) := by
            rw [hsec, Category.comp_id]
      _ = (HomologicalComplex.homologyMap (smithTransferChainMap m) 0 ≫
            HomologicalComplex.homologyMap (smithProjChainMap m) 0) ≫ εP ≫ secS := by
            rw [← hπ_ε, Category.assoc, Category.assoc]
      _ = 0 := by rw [htr_π, Limits.zero_comp]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
    have hzero_red : IsZero ((reducedSingularHomologyFunctor zmod2Obj (j + 1)).obj (sphereTop m)) :=
      isZero_reducedSingularHomologyFunctor_sphere_of_ne zmod2Obj
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)) (by omega)
    have hzero :
        IsZero (((TopCat.toSSet.obj (sphereTop m)).chainComplex zmod2Obj).homology (j + 1)) :=
      hzero_red.of_iso ((reducedSingularHomologySuccIso zmod2Obj j).app (sphereTop m)).symm
    exact hzero.eq_of_tgt _ _

private lemma isIso_of_surjective_of_finrank_eq_one {M N : ModuleCat.{0} (ZMod 2)}
    (hM : Module.finrank (ZMod 2) M = 1) (hN : Module.finrank (ZMod 2) N = 1)
    {φ : M ⟶ N} (hsurj : Function.Surjective φ) : IsIso φ := by
  have : FiniteDimensional (ZMod 2) M :=
    FiniteDimensional.of_finrank_pos (hM.symm ▸ Nat.zero_lt_one)
  have : FiniteDimensional (ZMod 2) N :=
    FiniteDimensional.of_finrank_pos (hN.symm ▸ Nat.zero_lt_one)
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.hom)
      (hM.trans hN.symm)).mpr hsurj
  exact (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hinj, hsurj⟩

private lemma finrank_proj_homology_eq_one {m k : ℕ} (hk : k ≤ m) :
    Module.finrank (ZMod 2) (((smithShortComplex m).X₁).homology k) = 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h := finrank_singularHomology_of_two_eq_zero (N := m) (R := ZMod 2) h2 k
  change Module.finrank (ZMod 2)
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj zmod2Obj).obj (projTop m)) = 1
  simpa [hk] using h

/-- For `1 ≤ m` and `k < m`, the connecting homomorphism
`δ : H_{k+1}(ℝP^m; ZMod 2) ⟶ H_k(ℝP^m; ZMod 2)` of the Smith short exact sequence is an
isomorphism. -/
theorem isIso_smithShortComplex_δ {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    IsIso ((shortExact_smithShortComplex m).δ (k + 1) k (ComplexShape.down_mk (k + 1) k rfl)) := by
  have hS := shortExact_smithShortComplex m
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₁ (k + 1) k (ComplexShape.down_mk (k + 1) k rfl))
  have htr0 : HomologicalComplex.homologyMap (smithShortComplex m).f k = 0 :=
    homologyMap_smithTransfer_eq_zero_of_lt hm hk
  have hsurj : Function.Surjective (hS.δ (k + 1) k (ComplexShape.down_mk (k + 1) k rfl)) :=
    fun y ↦ (hex y).mp (by
      change (HomologicalComplex.homologyMap (smithShortComplex m).f k) y = 0; rw [htr0]; rfl)
  exact isIso_of_surjective_of_finrank_eq_one
    (finrank_proj_homology_eq_one (m := m) (k := k + 1) (by omega))
    (finrank_proj_homology_eq_one (m := m) (k := k) (by omega)) hsurj

private lemma homologyMap_smithProj_top_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    HomologicalComplex.homologyMap (smithProjChainMap m) m = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) (by omega)
  have hS := shortExact_smithShortComplex (n + 1)
  have hδ : IsIso (hS.δ (n + 1) n (ComplexShape.down_mk (n + 1) n rfl)) :=
    isIso_smithShortComplex_δ hm (Nat.lt_succ_self n)
  change HomologicalComplex.homologyMap (smithShortComplex (n + 1)).g (n + 1) = 0
  rw [← cancel_mono (hS.δ (n + 1) n (ComplexShape.down_mk (n + 1) n rfl)), Limits.zero_comp]
  exact hS.comp_δ (n + 1) n (ComplexShape.down_mk (n + 1) n rfl)

/-- For `1 ≤ m`, the top Smith transfer `H_m(ℝP^m; ZMod 2) ⟶ H_m(S^m; ZMod 2)` is an
isomorphism. -/
theorem isIso_homologyMap_smithTransferChainMap_top {m : ℕ} (hm : 1 ≤ m) :
    IsIso (HomologicalComplex.homologyMap (smithTransferChainMap m) m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) (by omega)
  have hS := shortExact_smithShortComplex (n + 1)
  have hπ0 : HomologicalComplex.homologyMap (smithShortComplex (n + 1)).g (n + 1) = 0 :=
    homologyMap_smithProj_top_eq_zero hm
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₂ (n + 1))
  have hsurj : Function.Surjective
      (HomologicalComplex.homologyMap (smithTransferChainMap (n + 1)) (n + 1)) :=
    fun y ↦ (hex y).mp (by
      change (HomologicalComplex.homologyMap (smithShortComplex (n + 1)).g (n + 1)) y = 0
      rw [hπ0]; rfl)
  have hrankS :
      Module.finrank (ZMod 2) (((smithShortComplex (n + 1)).X₂).homology (n + 1)) = 1 := by
    have h := ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ zmod2Obj
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 2)) (n + 1)
    change Module.finrank (ZMod 2)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj zmod2Obj).obj
        (sphereTop (n + 1))) = 1
    simpa [Module.finrank_self] using h
  exact isIso_of_surjective_of_finrank_eq_one
    (finrank_proj_homology_eq_one (m := n + 1) (k := n + 1) le_rfl) hrankS hsurj

/-- For `1 ≤ m`, `k ≤ m`, and any continuous odd self-map `f : S^m → S^m`, the descended map
`descendOddMap m f hf : ℝP^m → ℝP^m` induces an isomorphism on `H_k(ℝP^m; ZMod 2)`. -/
theorem isIso_singularHomologyMap_descendOddMap {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hf : ∀ x, f (-x) = -f x) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom (descendOddMap m f hf))) := by
  have hS := shortExact_smithShortComplex m
  let fbar := descendOddMap m f hf
  let φ : smithShortComplex m ⟶ smithShortComplex m :=
    { τ₁ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom fbar)) zmod2Obj
      τ₂ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) zmod2Obj
      τ₃ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom fbar)) zmod2Obj
      comm₁₂ := descendOddMap_chainComplexMap_comp_smithTransferChainMap m f hf
      comm₂₃ := by
        change SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) zmod2Obj ≫
            SSet.chainComplexMap (TopCat.toSSet.map (mkHom m)) zmod2Obj =
          SSet.chainComplexMap (TopCat.toSSet.map (mkHom m)) zmod2Obj ≫
            SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom fbar)) zmod2Obj
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        congr 2; exact TopCat.ext fun x ↦ (descendOddMap_mk m f hf x).symm }
  induction k with
  | zero =>
    rw [singularHomology₀_map_eq_id_of_pathConnectedSpace]; infer_instance
  | succ k ih =>
    have ih_k : IsIso (HomologicalComplex.homologyMap φ.τ₁ k) := ih (by omega)
    have hδ : IsIso (hS.δ (k + 1) k (ComplexShape.down_mk (k + 1) k rfl)) :=
      isIso_smithShortComplex_δ hm (by omega)
    have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hS hS (k + 1) k
      (ComplexShape.down_mk (k + 1) k rfl)
    have heq : HomologicalComplex.homologyMap φ.τ₃ (k + 1) =
        hS.δ (k + 1) k (ComplexShape.down_mk (k + 1) k rfl) ≫
          HomologicalComplex.homologyMap φ.τ₁ k ≫
          inv (hS.δ (k + 1) k (ComplexShape.down_mk (k + 1) k rfl)) := by
      rw [← cancel_mono (hS.δ (k + 1) k (ComplexShape.down_mk (k + 1) k rfl)), Category.assoc,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, hnat]
    change IsIso (HomologicalComplex.homologyMap φ.τ₃ (k + 1))
    rw [heq]; infer_instance

/-- For `1 ≤ m` and any continuous odd self-map `f : S^m → S^m`, `f` induces an isomorphism on
top mod-`2` singular homology `H_m(S^m; ZMod 2)`. -/
theorem isIso_singularHomologyMap_of_map_neg {m : ℕ} (hm : 1 ≤ m)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    (hf : ∀ x, f (-x) = -f x) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f)) := by
  let tr_m := HomologicalComplex.homologyMap (smithTransferChainMap m) m
  let map_fbar := HomologicalComplex.homologyMap
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (descendOddMap m f hf))) zmod2Obj) m
  let map_f := HomologicalComplex.homologyMap
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) zmod2Obj) m
  have htr : IsIso tr_m := isIso_homologyMap_smithTransferChainMap_top hm
  have hfbar : IsIso map_fbar := isIso_singularHomologyMap_descendOddMap hm le_rfl f hf
  have hcomm : map_fbar ≫ tr_m = tr_m ≫ map_f := by
    have hc := congrArg (fun g ↦ HomologicalComplex.homologyMap g m)
      (descendOddMap_chainComplexMap_comp_smithTransferChainMap m f hf)
    rwa [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hc
  have heq : map_f = inv tr_m ≫ map_fbar ≫ tr_m := by
    rw [← cancel_epi tr_m, IsIso.hom_inv_id_assoc]; exact hcomm.symm
  change IsIso map_f; rw [heq]; infer_instance

end SmithSequence

end AlgebraicTopology

/-! ### 3. Borsuk's antipodal odd-degree theorem and companion even-map parity -/

section UniverseLiftHomologyBridge

universe w

private instance instFactPrimeTwoUlift : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def topSSetUliftSimplexEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (ULift.{w} X))) _⦋k⦌ ≃
      (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ where
  toFun s := ULift.up (TopCat.ofHom ⟨fun u ↦ (s.down.hom (ULift.up u.down)).down,
    continuous_uliftDown.comp
      (s.down.hom.continuous.comp (continuous_uliftUp.comp continuous_uliftDown))⟩)
  invFun τ := ULift.up (TopCat.ofHom ⟨fun u ↦ ULift.up (τ.down.hom (ULift.up u.down)),
    continuous_uliftUp.comp
      (τ.down.hom.continuous.comp (continuous_uliftUp.comp continuous_uliftDown))⟩)
  left_inv _ := ULift.ext (TopCat.ext fun _ ↦ rfl)
  right_inv _ := ULift.ext (TopCat.ext fun _ ↦ rfl)

private def topUliftFinsuppEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ULift.{w} (ZMod 2)) ≃ₗ[ZMod 2]
      ULift.{w} ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ZMod 2) where
  toFun g := ULift.up (g.mapRange ULift.down rfl)
  invFun g := g.down.mapRange ULift.up rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma topUliftFinsuppEquiv_single (X : Type) [TopologicalSpace X] {k : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (v : ZMod 2) :
    topUliftFinsuppEquiv.{w} X k (Finsupp.single τ (ULift.up v)) =
      ULift.up (Finsupp.single τ v) := by
  change ULift.up ((Finsupp.single τ (ULift.up v)).mapRange ULift.down rfl) = _
  simp

private def topUliftChainXLinearEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainComplex
        (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))).X k ≃ₗ[ZMod 2]
      ULift.{w} (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (ModuleCat.of (ZMod 2) (ZMod 2))).X k) := by
  classical
  let e₁ := (TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainsLinearEquivFinsupp
    (k := ZMod 2) (ULift.{w} (ZMod 2)) k
  let e₂ := Finsupp.domLCongr (R := ZMod 2) (M := ULift.{w} (ZMod 2))
    (topSSetUliftSimplexEquiv.{w} X k)
  let e₄ : ULift.{w} ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ZMod 2) ≃ₗ[ZMod 2]
      ULift.{w} (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (ModuleCat.of (ZMod 2) (ZMod 2))).X k) :=
    ULift.moduleEquiv.trans
      (((TopCat.toSSet.obj (TopCat.of X)).chainsLinearEquivFinsupp
        (k := ZMod 2) (ZMod 2) k).symm.trans ULift.moduleEquiv.symm)
  exact e₁.trans (e₂.trans ((topUliftFinsuppEquiv.{w} X k).trans e₄))

private def topUliftChainXIso (X : Type) [TopologicalSpace X] (k : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainComplex
        (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))).X k ≅
      (ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).obj
        (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
          (ModuleCat.of (ZMod 2) (ZMod 2))).X k) :=
  (topUliftChainXLinearEquiv.{w} X k).toModuleIso

private lemma topUliftChainXIso_hom_ι (X : Type) [TopologicalSpace X] {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of (ULift.{w} X))) _⦋k⦌) (v : ZMod 2) :
    (topUliftChainXIso.{w} X k).hom
        ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex
          (R := ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) s (ULift.up v)) =
      ULift.up ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        (R := ModuleCat.of (ZMod 2) (ZMod 2))
        (topSSetUliftSimplexEquiv.{w} X k s) v) := by
  classical
  change topUliftChainXLinearEquiv.{w} X k _ = _
  dsimp only [topUliftChainXLinearEquiv, LinearEquiv.trans_apply]
  rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.domLCongr_single,
    topUliftFinsuppEquiv_single]
  change ULift.up (((TopCat.toSSet.obj (TopCat.of X)).chainsLinearEquivFinsupp
    (k := ZMod 2) (ZMod 2) k).symm (Finsupp.single (topSSetUliftSimplexEquiv.{w} X k s) v)) = _
  rw [SSet.chainsLinearEquivFinsupp_symm_single]

private def topUliftChainIso (X : Type) [TopologicalSpace X] :
    (TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainComplex
        (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) ≅
      ((ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).mapHomologicalComplex (.down ℕ)).obj
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))) :=
  let M_w : ModuleCat.{w} (ZMod 2) := ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))
  let M_0 : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  HomologicalComplex.Hom.isoOfComponents (topUliftChainXIso.{w} X) <| by
    rintro _ k rfl; apply ModuleCat.hom_ext
    refine (TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainComplex_linearMap_ext
      (k := ZMod 2) fun s v ↦ ?_
    obtain ⟨v⟩ := v
    symm
    change (topUliftChainXIso.{w} X k).hom
        (((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex (R := M_w) s ≫
          ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainComplex M_w).d (k + 1) k)
            (ULift.up v)) =
      ((ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).map
        (((TopCat.toSSet.obj (TopCat.of X)).chainComplex M_0).d (k + 1) k))
        ((topUliftChainXIso.{w} X (k + 1)).hom
          ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex (R := M_w) s (ULift.up v)))
    rw [SSet.ιChainComplex_d, topUliftChainXIso_hom_ι]
    change (topUliftChainXIso.{w} X k).hom
        ((∑ i, (-1) ^ i.1 • (TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex (R := M_w)
          ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).δ i s)) (ULift.up v)) =
      ULift.up ((((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := M_0)
        (topSSetUliftSimplexEquiv.{w} X (k + 1) s)) ≫
          ((TopCat.toSSet.obj (TopCat.of X)).chainComplex M_0).d (k + 1) k) v)
    rw [SSet.ιChainComplex_d]
    have hδ (i : Fin (k + 2)) :
        topSSetUliftSimplexEquiv.{w} X k
          ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).δ i s) =
        (TopCat.toSSet.obj (TopCat.of X)).δ i (topSSetUliftSimplexEquiv.{w} X (k + 1) s) :=
      ULift.ext (TopCat.ext fun _ ↦ rfl)
    simp only [ModuleCat.Hom.hom, map_sum, LinearMap.sum_apply, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul]
    apply ULift.ext
    have hsum_down :
        (∑ x : Fin (k + 2), ((-1 : ℤ) ^ x.1 • (topUliftChainXIso.{w} X k).hom
          ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex (R := M_w)
            ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).δ x s) (ULift.up v)))).down =
        ∑ x : Fin (k + 2), (-1 : ℤ) ^ x.1 • ((topUliftChainXIso.{w} X k).hom
          ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex (R := M_w)
            ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).δ x s) (ULift.up v))).down :=
      map_sum (AddMonoidHom.mk' (fun g : ULift.{w}
          (((TopCat.toSSet.obj (TopCat.of X)).chainComplex M_0).X k) ↦ g.down) (fun _ _ ↦ rfl))
        _ Finset.univ
    rw [hsum_down]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [topUliftChainXIso_hom_ι, hδ]

private def topUliftHomologyIso (X : Type) [TopologicalSpace X] (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} (ZMod 2)) k).obj
        (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))).obj (TopCat.of (ULift.{w} X)) ≅
      (ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).obj
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) :=
  HomologicalComplex.homologyMapIso (topUliftChainIso.{w} X) k ≪≫
    ((ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).mapHomologicalComplexCompHomologyFunctorIso
      (.down ℕ) k).app ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (ModuleCat.of (ZMod 2) (ZMod 2)))

private lemma topUliftHomologyIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} (ZMod 2)) k).obj
        (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))).map
          (TopCat.ofHom ⟨fun x : ULift.{w} X ↦ ULift.up (g x.down),
            continuous_uliftUp.comp (g.continuous.comp continuous_uliftDown)⟩) ≫
        (topUliftHomologyIso.{w} Y k).hom =
      (topUliftHomologyIso.{w} X k).hom ≫
        (ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).map
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
            (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom g)) := by
  let M_w : ModuleCat.{w} (ZMod 2) := ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))
  let M_0 : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  let g_w : TopCat.of (ULift.{w} X) ⟶ TopCat.of (ULift.{w} Y) :=
    TopCat.ofHom ⟨fun x ↦ ULift.up (g x.down),
      continuous_uliftUp.comp (g.continuous.comp continuous_uliftDown)⟩
  have hchain : SSet.chainComplexMap (TopCat.toSSet.map g_w) M_w ≫ (topUliftChainIso.{w} Y).hom =
      (topUliftChainIso.{w} X).hom ≫
        ((ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).mapHomologicalComplex (.down ℕ)).map
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0) := by
    apply HomologicalComplex.Hom.ext; funext q; apply ModuleCat.hom_ext
    refine (TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainComplex_linearMap_ext
      (k := ZMod 2) fun s v ↦ ?_
    obtain ⟨v⟩ := v
    change (topUliftChainXIso.{w} Y q).hom
        (((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex (R := M_w) s ≫
          (SSet.chainComplexMap (TopCat.toSSet.map g_w) M_w).f q) (ULift.up v)) =
      ((ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).map
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0).f q))
        ((topUliftChainXIso.{w} X q).hom
          ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).ιChainComplex (R := M_w) s (ULift.up v)))
    rw [SSet.ι_chainComplexMap_f, topUliftChainXIso_hom_ι, topUliftChainXIso_hom_ι]
    change _ = ULift.up (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := M_0) _ ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0).f q) v)
    rw [SSet.ι_chainComplexMap_f]; rfl
  let U := ModuleCat.uliftFunctor.{w, 0} (ZMod 2)
  let c₁ : ((TopCat.toSSet.obj (TopCat.of (ULift.{w} X))).chainComplex M_w).homology k ⟶
      ((U.mapHomologicalComplex (.down ℕ)).obj
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex M_0)).homology k :=
    (HomologicalComplex.homologyMapIso (topUliftChainIso.{w} X) k).hom
  let c₂ : ((U.mapHomologicalComplex (.down ℕ)).obj
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex M_0)).homology k ⟶
      U.obj (((TopCat.toSSet.obj (TopCat.of X)).chainComplex M_0).homology k) :=
    ((U.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) k).app
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex M_0)).hom
  let d₁ : ((TopCat.toSSet.obj (TopCat.of (ULift.{w} Y))).chainComplex M_w).homology k ⟶
      ((U.mapHomologicalComplex (.down ℕ)).obj
        ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex M_0)).homology k :=
    (HomologicalComplex.homologyMapIso (topUliftChainIso.{w} Y) k).hom
  let d₂ : ((U.mapHomologicalComplex (.down ℕ)).obj
        ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex M_0)).homology k ⟶
      U.obj (((TopCat.toSSet.obj (TopCat.of Y)).chainComplex M_0).homology k) :=
    ((U.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) k).app
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex M_0)).hom
  have h₁ : HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map g_w) M_w) k ≫
      d₁ = c₁ ≫ HomologicalComplex.homologyMap
        ((U.mapHomologicalComplex (.down ℕ)).map
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0)) k := by
    dsimp only [c₁, d₁]
    rw [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom,
      ← HomologicalComplex.homologyMap_comp, hchain, HomologicalComplex.homologyMap_comp]
  have h₂ : HomologicalComplex.homologyMap
        ((U.mapHomologicalComplex (.down ℕ)).map
          (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0)) k ≫ d₂ =
      c₂ ≫ U.map (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0) k) :=
    (U.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) k).hom.naturality
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0)
  change HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map g_w) M_w) k ≫
      (d₁ ≫ d₂) =
    (c₁ ≫ c₂) ≫ U.map (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) M_0) k)
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

end UniverseLiftHomologyBridge

namespace ContinuousMap

section OddEuclideanHomeomorph

universe w

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def oddHomeomorphEuclidean {m : ℕ} (hE : Module.finrank ℝ E = m + 1) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  let b : Module.Basis (Fin (m + 1)) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  (b.equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm).unitSphereHomeomorph

private lemma oddHomeomorphEuclidean_neg {m : ℕ} (hE : Module.finrank ℝ E = m + 1)
    (x : sphere (0 : E) 1) :
    oddHomeomorphEuclidean hE (-x) = -(oddHomeomorphEuclidean hE x) :=
  ContinuousLinearEquiv.unitSphereHomeomorph_neg _ x

private lemma oddHomeomorphEuclidean_symm_neg {m : ℕ} (hE : Module.finrank ℝ E = m + 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (oddHomeomorphEuclidean hE).symm (-y) = -((oddHomeomorphEuclidean hE).symm y) :=
  ContinuousLinearEquiv.unitSphereHomeomorph_neg _ y

end OddEuclideanHomeomorph

section BorsukMain

universe w

private instance instFactPrimeTwoBorsuk : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

private lemma odd_sphereDegree_of_finrank_eq_one (hE : Module.finrank ℝ E = 1)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = -f x) :
    Odd f.sphereDegree := by
  obtain ⟨p₀, hp₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  let p : sphere (0 : E) 1 := ⟨p₀, hp₀⟩
  have hpair (y : sphere (0 : E) 1) : y = p ∨ y = -p := by
    rcases (TauCeti.sphere_eq_pair_of_finrank_eq_one hE p.2).subset y.2 with hy | hy
    · exact Or.inl (Subtype.ext hy)
    · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hy))
  rcases hpair (f p) with hfp | hfp
  · have hfeq : f = ContinuousMap.id _ := DFunLike.ext _ _ fun x ↦ by
      rcases hpair x with rfl | rfl
      · exact hfp
      · rw [hf, hfp]; rfl
    rw [hfeq, sphereDegree_id]; exact odd_one
  · have hfeq : f = sphereAntipodal E := DFunLike.ext _ _ fun x ↦ by
      rcases hpair x with rfl | rfl
      · exact hfp.trans (sphereAntipodal_apply p).symm
      · rw [hf, hfp, sphereAntipodal_apply, neg_neg]
    rw [hfeq, sphereDegree_sphereAntipodal, hE, pow_one]; exact ⟨-1, by ring⟩

private lemma even_sphereDegree_of_finrank_eq_one (hE : Module.finrank ℝ E = 1)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = f x) :
    Even f.sphereDegree := by
  obtain ⟨p₀, hp₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  let p : sphere (0 : E) 1 := ⟨p₀, hp₀⟩
  have hpair (y : sphere (0 : E) 1) : y = p ∨ y = -p := by
    rcases (TauCeti.sphere_eq_pair_of_finrank_eq_one hE p.2).subset y.2 with hy | hy
    · exact Or.inl (Subtype.ext hy)
    · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hy))
  have hfeq : f = ContinuousMap.const _ (f p) := DFunLike.ext _ _ fun x ↦ by
    rcases hpair x with rfl | rfl
    · rfl
    · exact hf p
  rw [hfeq, sphereDegree_const]; exact Even.zero

private def uliftTopCatSphereHomeomorph (m : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ TopCat.sphere.{w} m where
  toFun x := ULift.up x
  invFun x := x.down
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftUp
  continuous_invFun := continuous_uliftDown

private lemma sphereIntDegree_conj_oddHomeomorphEuclidean {m : ℕ}
    (hE : Module.finrank ℝ E = m + 1)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    let h := (oddHomeomorphEuclidean hE).trans (uliftTopCatSphereHomeomorph.{w} m)
    TauCeti.sphereIntDegree
      (ContinuousMap.comp ⟨h, h.continuous⟩ (f.comp ⟨h.symm, h.symm.continuous⟩)) =
      f.sphereDegree := by
  intro h
  let g : C(TopCat.sphere.{w} m, TopCat.sphere.{w} m) :=
    ContinuousMap.comp ⟨h, h.continuous⟩ (f.comp ⟨h.symm, h.symm.continuous⟩)
  let gHom : TopCat.sphere.{w} m ⟶ TopCat.sphere.{w} m := TopCat.ofHom g
  have heq1 : TauCeti.sphereIntDegree g = TopCat.Hom.sphereDegree gHom :=
    (TauCeti.sphereIntDegree_def g).trans
      ((TauCeti.sphereDegree_def ℤ g).trans (TopCat.Hom.sphereDegree_def gHom).symm)
  rw [heq1, TopCat.Hom.sphereDegree_eq_sphereDegree_conj_diskBoundaryHomeomorph gHom]
  let k := h.trans (TauCeti.diskBoundaryHomeomorph.{w} (m + 1))
  have hF : Module.finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (m + 1)))) = m + 1 :=
    TauCeti.finrank_euclideanSpace_ulift_fin.{w} (m + 1)
  have : Nontrivial (EuclideanSpace ℝ (ULift.{w} (Fin (m + 1)))) :=
    Module.nontrivial_of_finrank_eq_succ hF
  have hcomp : ContinuousMap.comp
      ⟨TauCeti.diskBoundaryHomeomorph.{w} (m + 1),
        (TauCeti.diskBoundaryHomeomorph.{w} (m + 1)).continuous⟩
      (gHom.hom.comp ⟨(TauCeti.diskBoundaryHomeomorph.{w} (m + 1)).symm,
        (TauCeti.diskBoundaryHomeomorph.{w} (m + 1)).symm.continuous⟩) =
      ContinuousMap.comp ⟨k, k.continuous⟩ (f.comp ⟨k.symm, k.symm.continuous⟩) :=
    DFunLike.ext _ _ fun _ ↦ rfl
  rw [hcomp]
  exact f.sphereDegree_conj_homeomorph k

private lemma zmod2_eq_zero_or_one (d : ZMod 2) : d = 0 ∨ d = 1 := by
  revert d; decide

private lemma topCatSphereDegree_zmod2_bridge {n : ℕ}
    (f_w : C(TopCat.sphere.{w} (n + 1), TopCat.sphere.{w} (n + 1))) :
    let f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
      ⟨fun x ↦ (f_w (ULift.up x)).down,
        continuous_uliftDown.comp (f_w.continuous.comp continuous_uliftUp)⟩
    (IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f₀)) →
      TauCeti.sphereDegree (ZMod 2) f_w = 1) ∧
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f₀) = 0 →
      TauCeti.sphereDegree (ZMod 2) f_w = 0) := by
  intro f₀
  let S₀ := sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1
  let M_w : ModuleCat.{w} (ZMod 2) := ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))
  let e_sp : TopCat.sphere.{w} (n + 1) ≅ TopCat.of (ULift.{w} S₀) :=
    TopCat.isoOfHomeo
      { toFun x := ULift.up x.down
        invFun x := ULift.up x.down
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := continuous_uliftUp.comp continuous_uliftDown
        continuous_invFun := continuous_uliftUp.comp continuous_uliftDown }
  let f_ulift : TopCat.of (ULift.{w} S₀) ⟶ TopCat.of (ULift.{w} S₀) :=
    TopCat.ofHom ⟨fun x ↦ ULift.up (f₀ x.down),
      continuous_uliftUp.comp (f₀.continuous.comp continuous_uliftDown)⟩
  let fw_hom : TopCat.sphere.{w} (n + 1) ⟶ TopCat.sphere.{w} (n + 1) := TopCat.ofHom f_w
  have hcomm_sp : fw_hom ≫ e_sp.hom = e_sp.hom ≫ f_ulift := TopCat.ext fun _ ↦ rfl
  let F_w := (singularHomologyFunctor (ModuleCat.{w} (ZMod 2)) (n + 1)).obj M_w
  let iso_tot : F_w.obj (TopCat.sphere.{w} (n + 1)) ≅
      (ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).obj
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of S₀)) :=
    F_w.mapIso e_sp ≪≫ topUliftHomologyIso.{w} S₀ (n + 1)
  have hnat_tot : F_w.map fw_hom ≫ iso_tot.hom =
      iso_tot.hom ≫ (ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).map
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f₀)) := by
    dsimp only [iso_tot, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← F_w.map_comp, hcomm_sp, F_w.map_comp, Category.assoc]
    exact congrArg (F_w.map e_sp.hom ≫ ·) (topUliftHomologyIso_naturality.{w} f₀ (n + 1))
  have hsmul : F_w.map fw_hom = TauCeti.sphereDegree (ZMod 2) f_w • 𝟙 _ :=
    TauCeti.singularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul n M_w f_w
  have hnot_id_zero : (𝟙 (F_w.obj (TopCat.sphere.{w} (n + 1)))) ≠ 0 := by
    intro hid0
    have hz : IsZero (F_w.obj (TopCat.sphere.{w} (n + 1))) :=
      (Limits.IsZero.iff_id_eq_zero _).mpr hid0
    let e_red := ((TauCeti.reducedSingularHomologySuccIso M_w n).app
      (TopCat.sphere.{w} (n + 1))).symm ≪≫
      TauCeti.reducedSingularHomologyTopCatSphereIso M_w (n + 1)
    have hzM : IsZero M_w := hz.of_iso e_red.symm
    have hsub : Subsingleton (ULift.{w} (ZMod 2)) := ModuleCat.isZero_iff_subsingleton.mp hzM
    exact zero_ne_one (congrArg ULift.down (Subsingleton.elim (ULift.up (0 : ZMod 2)) (ULift.up 1)))
  refine ⟨fun hiso₀ ↦ ?_, fun hmap₀ ↦ ?_⟩
  · rcases zmod2_eq_zero_or_one (TauCeti.sphereDegree (ZMod 2) f_w) with hd0 | hd1
    · exfalso
      rw [hd0, zero_smul] at hsmul
      have hiso_w : IsIso (F_w.map fw_hom) := by
        have heq : F_w.map fw_hom =
            iso_tot.hom ≫
              (ModuleCat.uliftFunctor.{w, 0} (ZMod 2)).map
                (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
                  (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f₀)) ≫
              iso_tot.inv := by
          rw [← cancel_mono iso_tot.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, hnat_tot]
        rw [heq]; infer_instance
      rw [hsmul] at hiso_w
      exact hnot_id_zero
        ((@IsIso.hom_inv_id _ _ _ _ (0 : F_w.obj _ ⟶ _) hiso_w).symm.trans Limits.zero_comp)
    · exact hd1
  · rw [hmap₀, Functor.map_zero, Limits.comp_zero] at hnat_tot
    have hmap_w : F_w.map fw_hom = 0 :=
      (cancel_mono iso_tot.hom).mp (hnat_tot.trans Limits.zero_comp.symm)
    rcases zmod2_eq_zero_or_one (TauCeti.sphereDegree (ZMod 2) f_w) with hd0 | hd1
    · exact hd0
    · exfalso
      rw [hd1, one_smul] at hsmul
      exact hnot_id_zero (hsmul.symm.trans hmap_w)

/-- **Borsuk's antipodal odd-degree theorem (`ZMod 2` form)**: for any nontrivial finite-dimensional
real normed space `E` and any continuous odd self-map `f` of `Metric.sphere (0 : E) 1`
(`∀ x, f (-x) = -f x`), `(f.sphereDegree : ZMod 2) = 1`. -/
theorem sphereDegree_zmod2_eq_one_of_map_neg
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = -f x) :
    (f.sphereDegree : ZMod 2) = 1 := by
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  rcases eq_or_ne (Module.finrank ℝ E) 1 with hE1 | hE_gt
  · obtain ⟨k, hk⟩ := odd_sphereDegree_of_finrank_eq_one hE1 hf
    rw [hk]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · set n := Module.finrank ℝ E - 2
    have hE : Module.finrank ℝ E = (n + 1) + 1 := by omega
    let h₀ := oddHomeomorphEuclidean hE
    let h := h₀.trans (uliftTopCatSphereHomeomorph.{w} (n + 1))
    let f_w : C(TopCat.sphere.{w} (n + 1), TopCat.sphere.{w} (n + 1)) :=
      ContinuousMap.comp ⟨h, h.continuous⟩ (f.comp ⟨h.symm, h.symm.continuous⟩)
    let f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
      ⟨fun x ↦ (f_w (ULift.up x)).down,
        continuous_uliftDown.comp (f_w.continuous.comp continuous_uliftUp)⟩
    have hf₀_odd : ∀ x, f₀ (-x) = -f₀ x := fun x ↦ by
      change h₀ (f (h₀.symm (-x))) = -(h₀ (f (h₀.symm x)))
      rw [oddHomeomorphEuclidean_symm_neg hE x, hf, oddHomeomorphEuclidean_neg hE]
    rw [← sphereIntDegree_conj_oddHomeomorphEuclidean hE f,
      ← TauCeti.sphereDegree_eq_intCast (ZMod 2) f_w]
    exact (topCatSphereDegree_zmod2_bridge f_w).1
      (AlgebraicTopology.isIso_singularHomologyMap_of_map_neg
        (Nat.le_add_left 1 n) f₀ hf₀_odd)

/-- **Borsuk's antipodal odd-degree theorem**: every continuous odd self-map `f` of the unit sphere
`Metric.sphere (0 : E) 1` of a nontrivial finite-dimensional real normed space `E`
(`∀ x, f (-x) = -f x`) has odd integer mapping degree `Odd f.sphereDegree`. -/
private theorem odd_sphereDegree_of_map_neg
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = -f x) :
    Odd f.sphereDegree := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  have hcast : (f.sphereDegree : ZMod 2) ≠ 0 := by
    rw [sphereDegree_zmod2_eq_one_of_map_neg hf]; decide
  exact fun hdvd ↦ hcast ((ZMod.intCast_zmod_eq_zero_iff_dvd f.sphereDegree 2).mpr hdvd)

/-- Every continuous odd self-map of `Metric.sphere (0 : E) 1` has nonzero mapping degree. -/
theorem sphereDegree_ne_zero_of_map_neg
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = -f x) :
    f.sphereDegree ≠ 0 := by
  obtain ⟨k, hk⟩ := odd_sphereDegree_of_map_neg hf; omega

/-- Every continuous odd self-map of `Metric.sphere (0 : E) 1` is surjective. -/
theorem surjective_unitSphere_of_map_neg
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = -f x) :
    Function.Surjective f :=
  f.surjective_of_sphereDegree_ne_zero (sphereDegree_ne_zero_of_map_neg hf)

/-- No continuous odd self-map of `Metric.sphere (0 : E) 1` is null-homotopic. -/
theorem not_nullhomotopic_unitSphere_of_map_neg
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = -f x) :
    ¬ f.Nullhomotopic := fun hnull ↦
  sphereDegree_ne_zero_of_map_neg hf hnull.sphereDegree_eq_zero

/-- **Companion even-map parity (`ZMod 2` form)**: every continuous even self-map `f` of
`Metric.sphere (0 : E) 1` (`∀ x, f (-x) = f x`) satisfies `(f.sphereDegree : ZMod 2) = 0`. -/
theorem sphereDegree_zmod2_eq_zero_of_map_neg_eq
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = f x) :
    (f.sphereDegree : ZMod 2) = 0 := by
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  rcases eq_or_ne (Module.finrank ℝ E) 1 with hE1 | hE_gt
  · obtain ⟨k, hk⟩ := even_sphereDegree_of_finrank_eq_one hE1 hf
    rw [hk, ← two_mul]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  · set n := Module.finrank ℝ E - 2
    have hE : Module.finrank ℝ E = (n + 1) + 1 := by omega
    let h₀ := oddHomeomorphEuclidean hE
    let h := h₀.trans (uliftTopCatSphereHomeomorph.{w} (n + 1))
    let f_w : C(TopCat.sphere.{w} (n + 1), TopCat.sphere.{w} (n + 1)) :=
      ContinuousMap.comp ⟨h, h.continuous⟩ (f.comp ⟨h.symm, h.symm.continuous⟩)
    let f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
      ⟨fun x ↦ (f_w (ULift.up x)).down,
        continuous_uliftDown.comp (f_w.continuous.comp continuous_uliftUp)⟩
    have hf₀_even : ∀ x, f₀ (-x) = f₀ x := fun x ↦ by
      change h₀ (f (h₀.symm (-x))) = h₀ (f (h₀.symm x))
      rw [oddHomeomorphEuclidean_symm_neg hE x, hf]
    let g_proj : C(TauCeti.RealProjectiveSpace (n + 1),
        sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
      ⟨TauCeti.RealProjectiveSpace.lift (n + 1) f₀ hf₀_even,
        (TauCeti.RealProjectiveSpace.isQuotientMap_mk (n + 1)).continuous_iff.mpr <|
          f₀.continuous.congr fun x ↦
            (TauCeti.RealProjectiveSpace.lift_mk (n + 1) f₀ hf₀_even x).symm⟩
    have hfac : TopCat.ofHom f₀ =
        TopCat.ofHom ⟨TauCeti.RealProjectiveSpace.mk (n + 1),
            TauCeti.RealProjectiveSpace.continuous_mk (n + 1)⟩ ≫
          TopCat.ofHom g_proj :=
      TopCat.ext fun x ↦ (TauCeti.RealProjectiveSpace.lift_mk (n + 1) f₀ hf₀_even x).symm
    have hmap₀ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f₀) = 0 := by
      rw [hfac, Functor.map_comp]
      have hπ0 : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).map
            (TopCat.ofHom ⟨TauCeti.RealProjectiveSpace.mk (n + 1),
              TauCeti.RealProjectiveSpace.continuous_mk (n + 1)⟩) = 0 :=
        AlgebraicTopology.homologyMap_smithProj_top_eq_zero (Nat.le_add_left 1 n)
      rw [hπ0, Limits.zero_comp]
    rw [← sphereIntDegree_conj_oddHomeomorphEuclidean hE f,
      ← TauCeti.sphereDegree_eq_intCast (ZMod 2) f_w]
    exact (topCatSphereDegree_zmod2_bridge f_w).2 hmap₀

/-- **Companion even-map parity**: every continuous even self-map `f` of `Metric.sphere (0 : E) 1`
(`∀ x, f (-x) = f x`) has even integer mapping degree `Even f.sphereDegree`. -/
theorem even_sphereDegree_of_map_neg_eq
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f (-x) = f x) :
    Even f.sphereDegree :=
  even_iff_two_dvd.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd f.sphereDegree 2).mp
      (sphereDegree_zmod2_eq_zero_of_map_neg_eq hf))

end BorsukMain

section NormalizedOddMap

/-- **Odd mapping degree of radially normalized odd maps**: given `e : F ≃L[ℝ] E` and a continuous
nowhere-vanishing odd map `g : Metric.sphere (0 : E) 1 → F`, the radially normalized self-map
`ContinuousMap.normalizeToSphere e g hg_cont hg_ne` has `Odd` `sphereDegree`. -/
theorem odd_sphereDegree_normalizeToSphere {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] E) {g : sphere (0 : E) 1 → F}
    (hg_cont : Continuous g) (hg_ne : ∀ x, g x ≠ 0) (hg_odd : ∀ x, g (-x) = -g x) :
    Odd (normalizeToSphere e g hg_cont hg_ne).sphereDegree :=
  odd_sphereDegree_of_map_neg (normalizeToSphere_neg_of_map_neg e hg_cont hg_ne hg_odd)

/-- **`ZMod 2` degree of radially normalized odd maps**: given `e : F ≃L[ℝ] E` and a continuous
nowhere-vanishing odd map `g : Metric.sphere (0 : E) 1 → F`,
`((ContinuousMap.normalizeToSphere e g hg_cont hg_ne).sphereDegree : ZMod 2) = 1`. -/
theorem sphereDegree_normalizeToSphere_zmod2_eq_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : F ≃L[ℝ] E) {g : sphere (0 : E) 1 → F}
    (hg_cont : Continuous g) (hg_ne : ∀ x, g x ≠ 0) (hg_odd : ∀ x, g (-x) = -g x) :
    ((normalizeToSphere e g hg_cont hg_ne).sphereDegree : ZMod 2) = 1 :=
  sphereDegree_zmod2_eq_one_of_map_neg (normalizeToSphere_neg_of_map_neg e hg_cont hg_ne hg_odd)

end NormalizedOddMap

/-! ### 4. Borsuk–Ulam corollaries and sharpness benchmarks -/

section BorsukUlamAndSharpness

/-- **Borsuk–Ulam theorem (odd-zero form)**: if `E` and `W` are finite-dimensional real normed
spaces with `Module.finrank ℝ W < Module.finrank ℝ E`, then every continuous odd map
`g : Metric.sphere (0 : E) 1 → W` (`∀ x, g (-x) = -g x`) vanishes at some point of
`Metric.sphere (0 : E) 1`. -/
theorem exists_apply_eq_zero_of_map_neg_of_finrank_lt {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hEW : Module.finrank ℝ W < Module.finrank ℝ E)
    {g : sphere (0 : E) 1 → W} (hg_cont : Continuous g) (hg_odd : ∀ x, g (-x) = -g x) :
    ∃ x : sphere (0 : E) 1, g x = 0 := by
  by_contra! hg_ne
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.zero_le _ |>.trans_lt hEW)
  let bW := Module.finBasis ℝ W
  let bE := Module.finBasis ℝ E
  let embIdx : Fin (Module.finrank ℝ W) ↪ Fin (Module.finrank ℝ E) := Fin.castLEEmb hEW.le
  let J_lin : W →ₗ[ℝ] E := bW.constr ℝ (fun i ↦ bE (embIdx i))
  have hJ_inj : Function.Injective J_lin := by
    intro w₁ w₂ hw
    have hw0 : J_lin (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
    rw [← bW.sum_repr (w₁ - w₂), map_sum] at hw0
    have hsum : ∑ i, (bW.repr (w₁ - w₂) i) • bE (embIdx i) = 0 := by simpa [J_lin] using hw0
    have hlin_ind := bE.linearIndependent.comp embIdx embIdx.injective
    have hrepr := (Fintype.linearIndependent_iff.mp hlin_ind) (bW.repr (w₁ - w₂)) hsum
    have hzero_repr : bW.repr (w₁ - w₂) = 0 := by ext i; exact hrepr i
    exact sub_eq_zero.mp (bW.repr.map_eq_zero_iff.mp hzero_repr)
  let J : W →L[ℝ] E := J_lin.toContinuousLinearMap
  have hJg_ne (x : sphere (0 : E) 1) : J (g x) ≠ 0 :=
    fun h0 ↦ hg_ne x (hJ_inj (h0.trans (map_zero J_lin).symm))
  let F := normalizeToSphere (ContinuousLinearEquiv.refl ℝ E) (fun x ↦ J (g x))
    (J.continuous.comp hg_cont) hJg_ne
  have hF_surj : Function.Surjective F := surjective_unitSphere_of_map_neg <|
    normalizeToSphere_neg_of_map_neg (ContinuousLinearEquiv.refl ℝ E)
      (J.continuous.comp hg_cont) hJg_ne (fun x ↦ by simp [hg_odd])
  have hrange_lt : Module.finrank ℝ (LinearMap.range J_lin) < Module.finrank ℝ E := by
    rw [LinearMap.finrank_range_of_inj hJ_inj]; exact hEW
  have hrange_ne_top : LinearMap.range J_lin ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hrange_lt; exact lt_irrefl _ hrange_lt
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, w₀ ∉ LinearMap.range J_lin := by
    by_contra! hall; exact hrange_ne_top (eq_top_iff.mpr fun z _ ↦ hall z)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀ (h0 ▸ Submodule.zero_mem _)
  let v₀ : sphere (0 : E) 1 := ⟨‖w₀‖⁻¹ • w₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]⟩
  obtain ⟨x₀, hx₀⟩ := hF_surj v₀
  have hv₀_mem : (v₀ : E) ∈ LinearMap.range J_lin := by
    rw [(congrArg Subtype.val hx₀).symm, coe_normalizeToSphere_apply]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self J_lin (g x₀))
  have hw₀_eq : w₀ = ‖w₀‖ • (v₀ : E) := by
    change w₀ = ‖w₀‖ • (‖w₀‖⁻¹ • w₀)
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne), one_smul]
  exact hw₀ (hw₀_eq ▸ Submodule.smul_mem _ _ hv₀_mem)

/-- **Borsuk–Ulam theorem (antipodal coincidence form)**: if `E` and `W` are finite-dimensional
real normed spaces with `Module.finrank ℝ W < Module.finrank ℝ E`, then every continuous map
`h : Metric.sphere (0 : E) 1 → W` identifies at least one antipodal pair (`∃ x, h x = h (-x)`). -/
theorem exists_apply_eq_apply_neg_of_finrank_lt {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hEW : Module.finrank ℝ W < Module.finrank ℝ E)
    {h : sphere (0 : E) 1 → W} (hh : Continuous h) :
    ∃ x : sphere (0 : E) 1, h x = h (-x) := by
  obtain ⟨x, hx⟩ := exists_apply_eq_zero_of_map_neg_of_finrank_lt hEW
    (g := fun x ↦ h x - h (-x)) (hh.sub (hh.comp continuous_neg)) (fun x ↦ by simp [neg_sub])
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- The continuous squaring self-map `z ↦ z^2` on the complex unit circle
`Metric.sphere (0 : ℂ) 1`. -/
def circleSquaringMap : C(sphere (0 : ℂ) 1, sphere (0 : ℂ) 1) :=
  have hcont : Continuous (fun z : sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ 2) :=
    (continuous_pow 2).comp continuous_subtype_val
  ⟨fun z ↦ ⟨(z : ℂ) ^ 2, by
      rw [mem_sphere_zero_iff_norm, norm_pow, mem_sphere_zero_iff_norm.mp z.2, one_pow]⟩,
    hcont.subtype_mk _⟩

/-- Explicit evaluation formula for `ContinuousMap.circleSquaringMap`. -/
theorem circleSquaringMap_def (z : sphere (0 : ℂ) 1) :
    (circleSquaringMap z : ℂ) = (z : ℂ) ^ 2 := (rfl)

@[simp, grind =]
theorem coe_circleSquaringMap_apply (z : sphere (0 : ℂ) 1) :
    (circleSquaringMap z : ℂ) = (z : ℂ) ^ 2 := (rfl)

/-- The squaring map on `Metric.sphere (0 : ℂ) 1` is even: `circleSquaringMap (-z) =
circleSquaringMap z`. -/
@[simp, grind =]
theorem circleSquaringMap_neg (z : sphere (0 : ℂ) 1) :
    circleSquaringMap (-z) = circleSquaringMap z := by
  apply Subtype.ext; simp

/-- The squaring map on `Metric.sphere (0 : ℂ) 1` has even mapping degree. -/
theorem even_sphereDegree_circleSquaringMap : Even circleSquaringMap.sphereDegree :=
  even_sphereDegree_of_map_neg_eq circleSquaringMap_neg

/-- The squaring map on `Metric.sphere (0 : ℂ) 1` does not have odd mapping degree, demonstrating
sharpness of the oddness hypothesis `∀ x, f (-x) = -f x` in Borsuk's odd-degree theorem. -/
theorem not_odd_sphereDegree_circleSquaringMap : ¬ Odd circleSquaringMap.sphereDegree :=
  Int.not_odd_iff_even.mpr even_sphereDegree_circleSquaringMap

/-- The squaring map on `Metric.sphere (0 : ℂ) 1` is not null-homotopic. -/
theorem not_nullhomotopic_circleSquaringMap : ¬ circleSquaringMap.Nullhomotopic := by
  intro hnull
  let sqC : C(Circle, Circle) := circleSquaringMap
  have hnullC : sqC.Nullhomotopic := hnull
  obtain ⟨θ, hθ⟩ := (hasPhaseLift_iff_nullhomotopic (f := sqC)).mpr hnullC
  have hexp (t : ℝ) : Circle.exp (θ (Circle.exp t)) = Circle.exp (2 * t) := by
    have h1 : (Circle.exp (θ (Circle.exp t)) : ℂ) = (sqC (Circle.exp t) : ℂ) :=
      congrArg (fun u : Circle ↦ (u : ℂ)) (DFunLike.congr_fun hθ (Circle.exp t))
    apply Subtype.ext
    rw [h1]
    have h2 : (sqC (Circle.exp t) : ℂ) = (Circle.exp t : ℂ) ^ 2 :=
      coe_circleSquaringMap_apply (Circle.exp t : sphere (0 : ℂ) 1)
    rw [h2, two_mul, Circle.exp_add, Circle.coe_mul, sq]
  obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq
    (θ.continuous.comp Circle.exp.continuous) (continuous_const.mul continuous_id) hexp
  have h0 : θ (Circle.exp 0) = 2 * 0 + c := hc 0
  have h2pi : θ (Circle.exp (2 * Real.pi)) = 2 * (2 * Real.pi) + c := hc (2 * Real.pi)
  have hexp_2pi : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
    rw [Circle.exp_two_pi, Circle.exp_zero]
  rw [hexp_2pi] at h2pi
  linarith [Real.pi_pos]

/-- **Nonzero even degree of complex squaring on `S^1`**: `circleSquaringMap.sphereDegree ≠ 0`,
exhibiting a non-constant, non-nullhomotopic even self-map whose degree is even (`≠ 0`) rather
than odd. -/
theorem sphereDegree_circleSquaringMap_ne_zero : circleSquaringMap.sphereDegree ≠ 0 := by
  have hfin : 2 ≤ Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  exact fun h0 ↦ not_nullhomotopic_circleSquaringMap
    ((nullhomotopic_iff_sphereDegree_eq_zero hfin).mpr h0)

end BorsukUlamAndSharpness

end ContinuousMap
