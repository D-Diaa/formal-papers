/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.SignatureGrassmannianTopology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.TwoForm.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Analysis.Complex.Norm
import PaperLib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Lorentzian Kähler Geometry of Signature-`(3, n)` Positive Grassmannians

For a real vector space $V$ with a symmetric bilinear form $B$ (and signature $(3, n)$ on
$(\mathrm{Fin}\ n \to \mathbb{R}) \times (\mathrm{Fin}\ 3 \to \mathbb{R})$ via
`PseudoEuclidean.indefiniteForm 3 n`), this module develops under standard Lean axioms:

## Main definitions

* `IsHermitianBilin`, `fundamentalTwoForm`, `IsHermitianMetric`, `fundamentalSmoothTwoForm`,
  `IsLorentzianKahler`: Hermitian metrics on complex manifolds of signature
  $(2, \dim_{\mathbb{R}} X - 2)$ with closed fundamental two-form $d\omega = 0$, and flat
  witnesses `lorentzHermitianProdMetric` and `euclideanProdMetric`
  on $\mathbb{C} \times \mathbb{C}$.
* `periodTangentMetric`, `periodTangentForm`, `mapPosGrassmannian`, `isometryTangentPush`:
  canonical $\mathrm{O}(V, B)$-invariant metric and $(1, 1)$-form on
  $T_{(W, o)} \mathrm{Gr}_{++}(V, B) \cong \mathrm{Hom}_{\mathbb{R}}(W, W^\perp)$.
* `IsPositiveThreePlane`, `posThreeSubspace`, `twistorialCurveEmbedding`, `twistorialTangentPush`,
  `PeriodModelTangent`, `modelPeriodForm`, `signatureThreeOneExtraForm`, `cauchyDivisor`.

## Main results

* `isLorentzianKahler_lorentzHermitianProd`, `signature_euclideanProdMetric`,
  `not_isLorentzianKahler_euclideanProd`: signature-$(2, 2)$ and $(4, 0)$ witnesses on
  $\mathbb{C} \times \mathbb{C}$.
* `periodTangentMetric_eq_of_pos_orthonormalBasis`, `periodTangentMetric_nondegenerate`,
  `periodTangentMetric_hermitian`, `periodTangentForm_nondegenerate`,
  `periodTangentMetric_mapIsometry`, `periodTangentForm_mapIsometry`,
  `sigPos_periodTangentMetric_indefiniteForm`, `sigNeg_periodTangentMetric_indefiniteForm`:
  basis independence, nondegeneracy, Hermiticity, isometry invariance, and signature $(2, 2n)$.
* `alternatingThreeForm_eq_zero_of_stabilizer_invariant`: pointwise stabilizer parity vanishing.
* `periodTangentMetric_twistorialCurve`, `periodTangentForm_twistorialCurve`,
  `periodTangentMetric_twistorialCurve_pos`: intrinsic pullback and positive-definiteness on
  positive three-planes.
* `periodTangentForm_unique_of_ne_one`,
  `signatureThreeOneExtraForm_not_multiple_of_modelPeriodForm`,
  `exists_positive_orth_vector`, `finrank_le_one_of_compact_in_periodGrassmannian`.

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge Studies in Advanced Mathematics 158,
  Cambridge University Press, 2016, Ch. 6.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics 34, American Mathematical Society, 2001.
* C. LeBrun, *Spaces of Complex Null Geodesics in Complex-Riemannian Geometry*, Trans. Amer. Math.
  Soc. 278 (1983), 209–231.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoEuclidean Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti.ComplexManifold

namespace PaperLib.PseudoEuclidean

section LorentzianKahlerDefs

section Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A bilinear form `g` on `V` is *Hermitian* with respect to an endomorphism `I : V →ₗ[ℝ] V` if
`g (I u) (I v) = g u v` for all `u, v : V`. -/
@[expose] def IsHermitianBilin (g : LinearMap.BilinForm ℝ V) (I : V →ₗ[ℝ] V) : Prop :=
  ∀ u v : V, g (I u) (I v) = g u v

/-- Characterization of `IsHermitianBilin`. -/
theorem isHermitianBilin_iff {g : LinearMap.BilinForm ℝ V} {I : V →ₗ[ℝ] V} :
    IsHermitianBilin g I ↔ ∀ u v : V, g (I u) (I v) = g u v :=
  Iff.rfl

/-- Fundamental two-form $\omega(u, v) = g(I u, v)$ associated to a bilinear form $g$ and a
linear complex structure $I$. -/
@[expose] def fundamentalTwoForm (g : LinearMap.BilinForm ℝ V) (I : V →ₗ[ℝ] V) :
    LinearMap.BilinForm ℝ V := g.comp I LinearMap.id

@[simp, grind =]
theorem fundamentalTwoForm_apply (g : LinearMap.BilinForm ℝ V) (I : V →ₗ[ℝ] V) (u v : V) :
    fundamentalTwoForm g I u v = g (I u) v :=
  rfl

/-- If `g` is symmetric and `I`-Hermitian with `I² = -1`, then `ω(u, v) = g(I u, v)` is
skew-symmetric: `ω(u, v) = -ω(v, u)`. -/
theorem fundamentalTwoForm_skew {g : LinearMap.BilinForm ℝ V} {I : V →ₗ[ℝ] V}
    (hg : g.IsSymm) (hherm : IsHermitianBilin g I) (hI : I ∘ₗ I = -LinearMap.id)
    (u v : V) :
    fundamentalTwoForm g I u v = -fundamentalTwoForm g I v u := by
  have hIu2 : I (I u) = -u := LinearMap.congr_fun hI u
  calc fundamentalTwoForm g I u v = g (I (I u)) (I v) := (hherm (I u) v).symm
    _ = -fundamentalTwoForm g I v u := by rw [hIu2]; simp [hg.eq u (I v)]

/-- If `g` is symmetric, non-degenerate, and `I`-Hermitian with `I² = -1`, then
`ω(u, v) = g(I u, v)` is non-degenerate. -/
theorem fundamentalTwoForm_nondegenerate {g : LinearMap.BilinForm ℝ V} {I : V →ₗ[ℝ] V}
    (hg : g.IsSymm) (hnd : g.Nondegenerate) (hherm : IsHermitianBilin g I)
    (hI : I ∘ₗ I = -LinearMap.id) :
    (fundamentalTwoForm g I).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hI2 : I (I u) = -u := LinearMap.congr_fun hI u
    rw [hnd.1 (I u) fun w ↦ hu w, map_zero] at hI2; exact neg_eq_zero.mp hI2.symm
  · have hI2 : I (I v) = -v := LinearMap.congr_fun hI v
    rw [hnd.1 (I v) fun w ↦ by
      rw [← fundamentalTwoForm_apply, fundamentalTwoForm_skew hg hherm hI v w, hv w, neg_zero],
      map_zero] at hI2
    exact neg_eq_zero.mp hI2.symm

end Pointwise

section SmoothLorentzianKahler

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- A smooth nondegenerate pseudo-Riemannian metric `g` on a complex manifold `X` is
**Hermitian** if `g_x(J_x u, J_x v) = g_x(u, v)` at every point `x : X`, where `J` is the
canonical almost complex structure `SmoothAlmostComplexStructure.ofComplexManifold E X`. -/
@[expose] def IsHermitianMetric
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)) : Prop :=
  ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
    g x (SmoothAlmostComplexStructure.ofComplexManifold E X x u)
      (SmoothAlmostComplexStructure.ofComplexManifold E X x v) = g x u v

/-- Characterization of `IsHermitianMetric`. -/
theorem isHermitianMetric_iff
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)} :
    IsHermitianMetric g ↔
      ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E) x),
        g x (SmoothAlmostComplexStructure.ofComplexManifold E X x u)
          (SmoothAlmostComplexStructure.ofComplexManifold E X x v) = g x u v :=
  Iff.rfl

/-- At every point `x : X`, a Hermitian smooth metric induces a pointwise Hermitian bilinear form
with respect to `SmoothAlmostComplexStructure.ofComplexManifold E X x`. -/
theorem IsHermitianMetric.isHermitianBilin
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsHermitianMetric g) (x : X) :
    IsHermitianBilin (g x).toBilinForm
      ((SmoothAlmostComplexStructure.ofComplexManifold E X).toEndomorphism x).toLinearMap :=
  fun u v ↦ hg x u v

private def fundamentalSmoothAt
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)) (x : X) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  let e := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := e.isNormableSpace
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    (g x).bilinearComp ((J.toEndomorphism x).comp (e.symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x))
      (e.symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ B).compContinuousLinearMap
    (e : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E)

private lemma fundamentalSmoothAt_apply
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)) (x : X)
    (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    fundamentalSmoothAt g x v =
      (2⁻¹ : ℝ) *
        (g x (SmoothAlmostComplexStructure.ofComplexManifold E X x (v 0)) (v 1) -
          g x (SmoothAlmostComplexStructure.ofComplexManifold E X x (v 1)) (v 0)) := by
  simp only [fundamentalSmoothAt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]

variable [FiniteDimensional ℂ E]

private theorem isSmoothForm_fundamentalSmoothAt
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fundamentalSmoothAt g) := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  refine isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦ ?_
  have hext (u : E) : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ (⟨y, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y u⟩ :
        TotalSpace E (TangentSpace 𝓘(ℝ, E)))) x := by
    have h := FiberBundle.contMDiffAt_extend (I := 𝓘(ℝ, E)) (k := ∞)
      (V := TangentSpace 𝓘(ℝ, E)) (x := x) E u
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := 𝓘(ℝ, E)) (x := x) u] at h
  have hJg (u w : E) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ g y (J y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y u))
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y w)) x := by
    have hJu := (J.toEndomorphism.contMDiff x).clm_bundle_apply (hext u)
    exact (contMDiffAt_totalSpace_iff.1
      (((g.contMDiff x).clm_bundle_apply hJu).clm_bundle_apply (hext w))).2
  refine (contMDiffAt_const (c := (2⁻¹ : ℝ)).mul
    ((hJg (v 0) (v 1)).sub (hJg (v 1) (v 0)))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  simp only [fundamentalSmoothAt_apply, Function.comp_apply,
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) hy]; rfl

/-- The smooth **fundamental two-form** `ω` associated to a smooth nondegenerate metric `g` on a
finite-dimensional complex manifold `X`, given fiberwise by the antisymmetrization of
`(u, v) ↦ g_x(J_x u, v)`. When `g` is `J`-Hermitian, `ω_x(u, v) = g_x(J_x u, v)`. -/
def fundamentalSmoothTwoForm
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)) :
    SmoothTwoForm 𝓘(ℝ, E) X :=
  ⟨fundamentalSmoothAt g, (isSmoothForm_fundamentalSmoothAt g).mem_smoothBundleForms⟩

/-- General ordered-pair evaluation of `fundamentalSmoothTwoForm g`. -/
theorem fundamentalSmoothTwoForm_eval₂_general
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X))
    (x : X) (u v : TangentSpace 𝓘(ℝ, E) x) :
    SmoothBundleForm.eval₂ (fundamentalSmoothTwoForm g) x u v =
      (2⁻¹ : ℝ) *
        (g x (SmoothAlmostComplexStructure.ofComplexManifold E X x u) v -
          g x (SmoothAlmostComplexStructure.ofComplexManifold E X x v) u) := by
  rw [SmoothBundleForm.eval₂_apply]; exact fundamentalSmoothAt_apply g x ![u, v]

/-- For a Hermitian smooth metric `g`, the fundamental two-form evaluates to
`ω_x(u, v) = g_x(J_x u, v)`. -/
theorem IsHermitianMetric.fundamentalSmoothTwoForm_eval₂
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsHermitianMetric g) (x : X) (u v : TangentSpace 𝓘(ℝ, E) x) :
    SmoothBundleForm.eval₂ (fundamentalSmoothTwoForm g) x u v =
      g x (SmoothAlmostComplexStructure.ofComplexManifold E X x u) v := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  rw [fundamentalSmoothTwoForm_eval₂_general]
  have h1 : g x (J x (J x u)) (J x v) = g x (J x u) v := hg x (J x u) v
  rw [J.apply_apply x u, map_neg, neg_apply] at h1
  have h3 : g x u (J x v) = g x (J x v) u := (g.symm x).eq u (J x v)
  rw [show g x (J x v) u = -g x (J x u) v by linarith]; ring

/-- The fundamental two-form of a Hermitian smooth metric is `J`-invariant. -/
theorem IsHermitianMetric.invariant_fundamentalSmoothTwoForm
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsHermitianMetric g) :
    SmoothTwoForm.Invariant (fundamentalSmoothTwoForm g)
      (SmoothAlmostComplexStructure.ofComplexManifold E X) :=
  SmoothTwoForm.invariant_iff.mpr fun x u v ↦ by
    rw [hg.fundamentalSmoothTwoForm_eval₂, hg.fundamentalSmoothTwoForm_eval₂, hg x _ v]

/-- The fundamental two-form of a Hermitian smooth metric is fiberwise nondegenerate. -/
theorem IsHermitianMetric.isNondegenerate_fundamentalSmoothTwoForm
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsHermitianMetric g) :
    SmoothTwoForm.IsNondegenerate (fundamentalSmoothTwoForm g) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  refine SmoothTwoForm.isNondegenerate_iff_separatingLeft.mpr fun x u hu ↦ ?_
  have hIu : J x u = 0 := (g.nondegenerate x).1 (J x u) fun v ↦ by
    have hv := hu v; rwa [hg.fundamentalSmoothTwoForm_eval₂] at hv
  have hJJ : J x (J x u) = -u := J.apply_apply x u
  have hzero : J x 0 = 0 := map_zero (J.toEndomorphism x)
  rw [hIu, hzero] at hJJ
  exact neg_eq_zero.mp hJJ.symm

/-- A smooth symmetric nondegenerate pseudo-Riemannian metric `g` on a finite-dimensional complex
manifold `X` is **Lorentzian Kähler** if `g` is Hermitian with respect to the canonical complex
structure `J = SmoothAlmostComplexStructure.ofComplexManifold E X`, has signature
`(2, dim_ℝ X - 2)` at every point `x : X`, and its fundamental two-form `ω(u, v) = g(J u, v)` is
exterior closed (`dω = 0`). -/
@[expose] def IsLorentzianKahler
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)) : Prop :=
  IsHermitianMetric g ∧
    (∀ x : X, g.signature x = (2, Module.finrank ℝ E - 2)) ∧
    (fundamentalSmoothTwoForm g).IsClosed

/-- Characterization of `IsLorentzianKahler`. -/
theorem isLorentzianKahler_iff
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)} :
    IsLorentzianKahler g ↔
      IsHermitianMetric g ∧
        (∀ x : X, g.signature x = (2, Module.finrank ℝ E - 2)) ∧
        (fundamentalSmoothTwoForm g).IsClosed :=
  Iff.rfl

theorem IsLorentzianKahler.isHermitianMetric
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsLorentzianKahler g) : IsHermitianMetric g := hg.1

theorem IsLorentzianKahler.signature_eq
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsLorentzianKahler g) (x : X) :
    g.signature x = (2, Module.finrank ℝ E - 2) := hg.2.1 x

theorem IsLorentzianKahler.signature_eq_complex
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsLorentzianKahler g) (x : X) :
    g.signature x = (2, 2 * Module.finrank ℂ E - 2) := by
  have hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
    have := Module.finrank_mul_finrank ℝ ℂ E; rw [Complex.finrank_real_complex] at this; linarith
  rw [hg.signature_eq x, hdim]

theorem IsLorentzianKahler.isClosed
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsLorentzianKahler g) : (fundamentalSmoothTwoForm g).IsClosed := hg.2.2

/-- The fundamental two-form of a Lorentzian Kähler metric is symplectic (`dω = 0` and
nondegenerate). -/
theorem IsLorentzianKahler.isSymplectic
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsLorentzianKahler g) : SmoothTwoForm.IsSymplectic (fundamentalSmoothTwoForm g) :=
  ⟨hg.isClosed, hg.isHermitianMetric.isNondegenerate_fundamentalSmoothTwoForm⟩

private theorem exists_positive_two_plane_of_sigPos_eq_two {U : Type*} [AddCommGroup U]
    [Module ℝ U] [FiniteDimensional ℝ U] {B : LinearMap.BilinForm ℝ U} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsig : sigPos B.toQuadraticMap = 2) :
    ∃ W : Submodule ℝ U, IsPositiveTwoPlane B W ∧
      ∀ w ∈ B.orthogonal W, w ≠ 0 → B w w < 0 := by
  have hQnd : B.toQuadraticMap.Nondegenerate :=
    hB.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hBs)
  obtain ⟨e⟩ := QuadraticForm.equivalent_realSignatureForm B.toQuadraticMap hQnd
  let p := sigPos B.toQuadraticMap; let q := sigNeg B.toQuadraticMap
  let W : Submodule ℝ U :=
    Submodule.span ℝ (Set.range fun i : Fin p ↦ e.symm (Pi.single (Sum.inl i) 1))
  have hli : LinearIndependent ℝ (fun i : Fin p ↦ e.symm (Pi.single (Sum.inl i) 1)) := by
    have h0 := ((Pi.basisFun ℝ (Fin p ⊕ Fin q)).linearIndependent.comp
      Sum.inl Sum.inl_injective).map' e.symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
    convert h0 using 1; ext i; simp [Pi.basisFun_apply]
  have hdimW : Module.finrank ℝ W = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hsig
  have hmap_apply (u : U) : B u u =
      (∑ i : Fin p, (e u (Sum.inl i)) ^ 2) - ∑ j : Fin q, (e u (Sum.inr j)) ^ 2 := by
    have hq := e.map_app u
    change QuadraticForm.realSignatureForm p q (e u) = B.toQuadraticMap u at hq
    rw [QuadraticForm.realSignatureForm_apply, LinearMap.BilinMap.toQuadraticMap_apply] at hq
    exact hq.symm
  have hpolar (u v : U) : B u v =
      (∑ i : Fin p, e u (Sum.inl i) * e v (Sum.inl i)) -
        ∑ j : Fin q, e u (Sum.inr j) * e v (Sum.inr j) := by
    have h1 := hmap_apply (u + v); have h2 := hmap_apply u; have h3 := hmap_apply v
    have hadd : B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
      simp only [map_add, LinearMap.add_apply]; linarith [hBs.eq u v]
    have hsq {m : ℕ} (f g : Fin m → ℝ) :
        (∑ k, (f k + g k) ^ 2) = (∑ k, f k ^ 2) + 2 * (∑ k, f k * g k) + ∑ k, g k ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
    have hs1 := hsq (fun i ↦ e u (Sum.inl i)) (fun i ↦ e v (Sum.inl i))
    have hs2 := hsq (fun j ↦ e u (Sum.inr j)) (fun j ↦ e v (Sum.inr j))
    simp only [← Pi.add_apply, ← map_add] at hs1 hs2
    linarith
  have hW_inr : ∀ u ∈ W, ∀ j, e u (Sum.inr j) = 0 := fun u hu j ↦ by
    induction hu using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; simp
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have hsum_sq_zero {m : ℕ} (f : Fin m → ℝ) (hf : ∑ k, f k ^ 2 ≤ 0) (k : Fin m) : f k = 0 :=
    by_contra fun hk ↦ by
      linarith [Finset.sum_pos' (fun j _ ↦ sq_nonneg (f j))
        ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩]
  refine ⟨W, ⟨hdimW, fun u huW hu0 ↦ ?_⟩, fun w hwO hw0 ↦ ?_⟩
  · have hzr : (∑ j : Fin q, (e u (Sum.inr j)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hW_inr u huW j]; norm_num
    rw [hmap_apply, hzr, sub_zero]; by_contra hcon; apply hu0; apply e.injective; ext k
    cases k with
    | inl i => simp [hsum_sq_zero _ (not_lt.mp hcon) i]
    | inr j => simp [hW_inr u huW j]
  · have hO_inl (i : Fin p) : e w (Sum.inl i) = 0 := by
      have hor := hwO (e.symm (Pi.single (Sum.inl i) 1)) (Submodule.subset_span ⟨i, rfl⟩)
      rw [hpolar, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ i) h), Finset.sum_eq_zero fun j _ ↦ by simp] at hor
      simpa using hor
    have hzl : (∑ i : Fin p, (e w (Sum.inl i)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hO_inl i]; norm_num
    rw [hmap_apply, hzl, zero_sub, neg_lt_zero]
    by_contra hcon; apply hw0; apply e.injective; ext k
    cases k with | inl i => simp [hO_inl i] | inr j => simp [hsum_sq_zero _ (not_lt.mp hcon) j]

/-- At every point `x : X`, a Lorentzian Kähler metric splits the tangent space into a
`g_x`-positive two-plane `W` and its strictly `g_x`-negative orthogonal complement `W^⊥`. -/
theorem IsLorentzianKahler.exists_isPositiveTwoPlane
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := X)}
    (hg : IsLorentzianKahler g) (x : X) :
    ∃ W : Submodule ℝ (TangentSpace 𝓘(ℝ, E) x),
      IsPositiveTwoPlane (g x).toBilinForm W ∧
        ∀ w ∈ (g x).toBilinForm.orthogonal W, w ≠ 0 → g x w w < 0 := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hsig : sigPos (g x).toBilinForm.toQuadraticMap = 2 := by
    rw [← ContMDiffNondegenerateMetric.signature_fst g x, hg.signature_eq x]
  exact exists_positive_two_plane_of_sigPos_eq_two (g.symm x) (g.nondegenerate x) hsig

section Witnesses

private def hermitianProdBilin (sgn : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).bilinearComp (ContinuousLinearMap.fst ℝ ℂ ℂ)
      (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    sgn • ((innerSL ℝ (E := ℂ)).bilinearComp (ContinuousLinearMap.snd ℝ ℂ ℂ)
      (ContinuousLinearMap.snd ℝ ℂ ℂ))

private lemma hermitianProdBilin_apply (sgn : ℝ) (p q : ℂ × ℂ) :
    hermitianProdBilin sgn p q = ⟪p.1, q.1⟫_ℝ + sgn * ⟪p.2, q.2⟫_ℝ := by
  simp [hermitianProdBilin, smul_eq_mul]

private lemma isSymm_hermitianProdBilin (sgn : ℝ) : (hermitianProdBilin sgn).toBilinForm.IsSymm :=
  ⟨fun p q ↦ by simp [hermitianProdBilin_apply, real_inner_comm]⟩

private lemma nondegenerate_hermitianProdBilin {sgn : ℝ} (hsgn : sgn ≠ 0) :
    (hermitianProdBilin sgn).toBilinForm.Nondegenerate := by
  refine (LinearMap.BilinForm.isSymm_iff.mp
    (isSymm_hermitianProdBilin sgn)).isRefl.nondegenerate_iff_separatingLeft.mpr fun p hp ↦ ?_
  have h1 : ⟪p.1, p.1⟫_ℝ = 0 := by simpa [hermitianProdBilin_apply] using hp (p.1, 0)
  have h2 : sgn * ⟪p.2, p.2⟫_ℝ = 0 := by simpa [hermitianProdBilin_apply] using hp (0, p.2)
  exact Prod.ext (inner_self_eq_zero.mp h1)
    (inner_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hsgn))

private def constComplexMetric {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm)
    (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, W)) (M := W) :=
  let B' : ∀ y : W, TangentSpace 𝓘(ℝ, W) y →L[ℝ] TangentSpace 𝓘(ℝ, W) y →L[ℝ] ℝ := fun y ↦
    let : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, W) y) :=
      (VectorBundle.continuousLinearEquivAt ℝ W (TangentSpace 𝓘(ℝ, W)) y).isNormableSpace
    B.bilinearComp (NormedSpace.fromTangentSpace y).toContinuousLinearMap
      (NormedSpace.fromTangentSpace y).toContinuousLinearMap
  { toContMDiffSection :=
      ⟨B', fun x ↦ by
        rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
        have heq : (fun y : W ↦ ContinuousLinearMap.inCoordinates W
            (TangentSpace 𝓘(ℝ, W)) (W →L[ℝ] ℝ)
            (fun z ↦ TangentSpace 𝓘(ℝ, W) z →L[ℝ] ℝ) x y x y (B' y)) = fun _ ↦ B := by
          funext y; ext u v
          have hx : y ∈ (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x).baseSet := Set.mem_univ y
          have hsymm (w : W) : (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x).symm y w = w := by
            rw [← (trivializationAt W (TangentSpace 𝓘(ℝ, W)) x).symmL_apply (R := ℝ) hx,
              TangentBundle.symmL_model_space]; rfl
          rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ)
            (E₁ := TangentSpace 𝓘(ℝ, W)) (E₂ := TangentSpace 𝓘(ℝ, W))
            (E₃ := Bundle.Trivial W ℝ) (x₀ := x) (x := y) hx hx (Set.mem_univ y)]
          simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
            ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
            LinearMap.id_coe, id_eq, B']
          rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply, hsymm, hsymm]
        rw [heq]; exact contMDiffAt_const⟩
    symm y := ⟨fun u v ↦
      hsymm.eq (NormedSpace.fromTangentSpace y u) (NormedSpace.fromTangentSpace y v)⟩
    nondegenerate y :=
      let hsep : ∀ u, (∀ v, B (NormedSpace.fromTangentSpace y u)
          (NormedSpace.fromTangentSpace y v) = 0) → u = 0 := fun u hu ↦
        (NormedSpace.fromTangentSpace y).injective
          (hnd.1 (NormedSpace.fromTangentSpace y u) fun w ↦ by
            simpa using hu ((NormedSpace.fromTangentSpace y).symm w))
      ⟨fun u hu ↦ hsep u hu, fun v hv ↦ hsep v fun u ↦ (hsymm.eq _ _).trans (hv u)⟩ }

private lemma ofComplexManifold_fromTangentSpace_prod (x : ℂ × ℂ)
    (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    NormedSpace.fromTangentSpace x
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) x u) =
      Complex.I • NormedSpace.fromTangentSpace x u :=
  (NormedSpace.fromTangentSpace_apply x _).trans
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) x u)

private lemma isHermitianMetric_hermitianProd {sgn : ℝ} (hsgn : sgn ≠ 0) :
    IsHermitianMetric (constComplexMetric (hermitianProdBilin sgn)
      (isSymm_hermitianProdBilin sgn) (nondegenerate_hermitianProdBilin hsgn)) := fun x u v ↦ by
  change hermitianProdBilin sgn
      (NormedSpace.fromTangentSpace x
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) x u))
      (NormedSpace.fromTangentSpace x
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) x v)) =
    hermitianProdBilin sgn (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v)
  rw [ofComplexManifold_fromTangentSpace_prod, ofComplexManifold_fromTangentSpace_prod]
  simp [hermitianProdBilin_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private lemma isClosed_hermitianProd {sgn : ℝ} (hsgn : sgn ≠ 0) :
    (fundamentalSmoothTwoForm (constComplexMetric (hermitianProdBilin sgn)
      (isSymm_hermitianProdBilin sgn) (nondegenerate_hermitianProdBilin hsgn))).IsClosed := by
  let I_clm : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    { toLinearMap :=
        { toFun := fun p ↦ Complex.I • p, map_add' := fun _ _ ↦ smul_add _ _ _,
          map_smul' := fun r p ↦ by simp [smul_comm r Complex.I p] }
      cont := (continuous_const : Continuous fun _ : ℂ × ℂ ↦ Complex.I).smul continuous_id }
  let Bform : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
    (hermitianProdBilin sgn).bilinearComp I_clm (ContinuousLinearMap.id ℝ (ℂ × ℂ))
  have heq : fundamentalSmoothTwoForm (constComplexMetric (hermitianProdBilin sgn)
      (isSymm_hermitianProdBilin sgn) (nondegenerate_hermitianProdBilin hsgn)) =
      SmoothTwoForm.const Bform := by
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [(isHermitianMetric_hermitianProd hsgn).fundamentalSmoothTwoForm_eval₂,
      SmoothTwoForm.const_apply Bform (fun w ↦ by
        change hermitianProdBilin sgn (Complex.I • w) w = 0
        rw [hermitianProdBilin_apply]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.inner, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring)]
    change hermitianProdBilin sgn
      (NormedSpace.fromTangentSpace x
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) x u))
      (NormedSpace.fromTangentSpace x v) = _
    rw [ofComplexManifold_fromTangentSpace_prod]; rfl
  rw [heq]; exact SmoothTwoForm.isClosed_const Bform

/-- Canonical flat signature-`(2, 2)` Hermitian metric
`g((z₁, z₂), (w₁, w₂)) = ⟪z₁, w₁⟫_ℝ - ⟪z₂, w₂⟫_ℝ` on `ℂ × ℂ`. -/
def lorentzHermitianProdMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ × ℂ)) (M := ℂ × ℂ) :=
  constComplexMetric (hermitianProdBilin (-1)) (isSymm_hermitianProdBilin (-1))
    (nondegenerate_hermitianProdBilin (by norm_num))

/-- Evaluation formula for `lorentzHermitianProdMetric`. -/
@[simp] theorem lorentzHermitianProdMetric_apply (x : ℂ × ℂ)
    (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    lorentzHermitianProdMetric x u v =
      ⟪(NormedSpace.fromTangentSpace x u).1, (NormedSpace.fromTangentSpace x v).1⟫_ℝ -
        ⟪(NormedSpace.fromTangentSpace x u).2, (NormedSpace.fromTangentSpace x v).2⟫_ℝ := by
  change hermitianProdBilin (-1) (NormedSpace.fromTangentSpace x u)
    (NormedSpace.fromTangentSpace x v) = _
  simp [hermitianProdBilin_apply, sub_eq_add_neg]

/-- Canonical flat Euclidean Hermitian metric
`g₀((z₁, z₂), (w₁, w₂)) = ⟪z₁, w₁⟫_ℝ + ⟪z₂, w₂⟫_ℝ` on `ℂ × ℂ` (signature `(4, 0)`). -/
def euclideanProdMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ × ℂ)) (M := ℂ × ℂ) :=
  constComplexMetric (hermitianProdBilin 1) (isSymm_hermitianProdBilin 1)
    (nondegenerate_hermitianProdBilin one_ne_zero)

/-- Evaluation formula for `euclideanProdMetric`. -/
@[simp] theorem euclideanProdMetric_apply (x : ℂ × ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    euclideanProdMetric x u v =
      ⟪(NormedSpace.fromTangentSpace x u).1, (NormedSpace.fromTangentSpace x v).1⟫_ℝ +
        ⟪(NormedSpace.fromTangentSpace x u).2, (NormedSpace.fromTangentSpace x v).2⟫_ℝ := by
  change hermitianProdBilin 1 (NormedSpace.fromTangentSpace x u)
    (NormedSpace.fromTangentSpace x v) = _
  simp [hermitianProdBilin_apply]

/-- **Positive Lorentzian Kähler witness on `ℂ × ℂ`**: `lorentzHermitianProdMetric` is a genuine
Lorentzian Kähler metric of signature `(2, 2)`. -/
theorem isLorentzianKahler_lorentzHermitianProd :
    IsLorentzianKahler lorentzHermitianProdMetric := by
  refine ⟨isHermitianMetric_hermitianProd (by norm_num), fun x ↦ ?_,
    isClosed_hermitianProd (by norm_num)⟩
  let fromT := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℂ × ℂ) x
  let eqv : (((lorentzHermitianProdMetric x).toBilinForm).toQuadraticMap).IsometryEquiv
      (signatureQuad 2 2 ℝ) :=
    { toFun := fun v ↦ (![(fromT v).2.re, (fromT v).2.im], ![(fromT v).1.re, (fromT v).1.im])
      invFun := fun w ↦ fromT.symm (⟨w.2 0, w.2 1⟩, ⟨w.1 0, w.1 1⟩)
      left_inv := fun _ ↦ fromT.injective ((ContinuousLinearEquiv.apply_symm_apply _ _).trans
        (Prod.ext rfl rfl))
      right_inv := fun _ ↦ Prod.ext (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
        (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      map_add' := fun _ _ ↦ Prod.ext (funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
        (funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
      map_smul' := fun _ _ ↦ Prod.ext (funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
        (funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
      map_app' := fun v ↦ by
        change signatureQuad 2 2 ℝ
            (![(fromT v).2.re, (fromT v).2.im], ![(fromT v).1.re, (fromT v).1.im]) =
          hermitianProdBilin (-1) (fromT v) (fromT v)
        simp only [hermitianProdBilin_apply, signatureQuad_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.inner, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]; ring }
  have hdim : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst,
      (QuadraticMap.Equivalent.sigPos_eq ⟨eqv⟩).trans (sigPos_signatureQuad 2 2)])
    (by rw [ContMDiffNondegenerateMetric.signature_snd,
      (QuadraticMap.Equivalent.sigNeg_eq ⟨eqv⟩).trans (sigNeg_signatureQuad 2 2), hdim])

/-- `euclideanProdMetric` has Riemannian signature `(4, 0)` everywhere on `ℂ × ℂ`. -/
theorem signature_euclideanProdMetric (x : ℂ × ℂ) :
    euclideanProdMetric.signature x = (4, 0) := by
  have hpd : ((euclideanProdMetric x).toBilinForm).toQuadraticMap.PosDef := fun u hu ↦ by
    have hu' : NormedSpace.fromTangentSpace (𝕜 := ℝ) x u ≠ 0 := fun h0 ↦ hu
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective (h0.trans (map_zero _).symm))
    change 0 < hermitianProdBilin 1 (NormedSpace.fromTangentSpace x u)
      (NormedSpace.fromTangentSpace x u)
    rw [hermitianProdBilin_apply, one_mul]
    by_cases h1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u).1 = 0
    · linarith [real_inner_self_pos.mpr fun h2 ↦ hu' (Prod.ext h1 h2),
        real_inner_self_nonneg (x := (NormedSpace.fromTangentSpace x u).1)]
    · linarith [real_inner_self_pos.mpr h1,
        real_inner_self_nonneg (x := (NormedSpace.fromTangentSpace x u).2)]
  have hinfo := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpd
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hinfo.2)
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) = 4 := by
    change Module.finrank ℝ (ℂ × ℂ) = 4; rw [Module.finrank_prod, Complex.finrank_real_complex]
  exact Prod.ext (by rw [ContMDiffNondegenerateMetric.signature_fst]; omega)
    (by rw [ContMDiffNondegenerateMetric.signature_snd, hinfo.1])

/-- **Negative sharpness witness on `ℂ × ℂ`**: `euclideanProdMetric` is Hermitian and has closed
fundamental two-form, yet fails `IsLorentzianKahler` because its signature is `(4, 0) ≠ (2, 2)`. -/
theorem not_isLorentzianKahler_euclideanProd :
    IsHermitianMetric euclideanProdMetric ∧
      (fundamentalSmoothTwoForm euclideanProdMetric).IsClosed ∧
      ¬ IsLorentzianKahler euclideanProdMetric := by
  refine ⟨isHermitianMetric_hermitianProd one_ne_zero, isClosed_hermitianProd one_ne_zero,
    fun hLK ↦ ?_⟩
  have h1 := hLK.signature_eq (0 : ℂ × ℂ)
  rw [signature_euclideanProdMetric (0 : ℂ × ℂ)] at h1; simp at h1

end Witnesses

end SmoothLorentzianKahler

end LorentzianKahlerDefs

section PeriodMetricAndForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Canonical bilinear form $g_{\mathrm{Per}}(\varphi, \psi) = B(\varphi(e_0), \psi(e_0)) +
B(\varphi(e_1), \psi(e_1))$ on $T_{(W, o)} \mathrm{Gr}_{++}(V, B) =
\mathrm{Hom}_{\mathbb{R}}(W, W^\perp)$, evaluated in a positively oriented $B$-orthonormal basis
$(e_0, e_1)$ of $W$. -/
@[expose] def periodTangentMetric (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) :
    LinearMap.BilinForm ℝ (P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :=
  let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
  LinearMap.mk₂ ℝ
    (fun φ ψ ↦ B (φ (b 0)) (ψ (b 0)) + B (φ (b 1)) (ψ (b 1)))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)

private theorem exists_so2_coords_of_pos_orthonormalBasis {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {P : OrientedPositiveGrassmannian B}
    (b b' : Basis (Fin 2) ℝ P.subspace)
    (hb_or : b.orientation = P.orientation) (hb_0 : B (b 0) (b 0) = 1)
    (hb_1 : B (b 1) (b 1) = 1) (hb_01 : B (b 0) (b 1) = 0)
    (hb'_or : b'.orientation = P.orientation) (hb'_0 : B (b' 0) (b' 0) = 1)
    (hb'_1 : B (b' 1) (b' 1) = 1) (hb'_01 : B (b' 0) (b' 1) = 0) :
    ∃ a₁ a₂ : ℝ, a₁ ^ 2 + a₂ ^ 2 = 1 ∧
      b' 0 = a₁ • b 0 + a₂ • b 1 ∧ b' 1 = (-a₂) • b 0 + a₁ • b 1 := by
  let a₁ := b.repr (b' 0) 0; let a₂ := b.repr (b' 0) 1
  let c₁ := b.repr (b' 1) 0; let c₂ := b.repr (b' 1) 1
  have hb'0 : b' 0 = a₁ • b 0 + a₂ • b 1 := by
    have h := b.sum_repr (b' 0); rw [Fin.sum_univ_two] at h; simpa [a₁, a₂] using h.symm
  have hb'1 : b' 1 = c₁ • b 0 + c₂ • b 1 := by
    have h := b.sum_repr (b' 1); rw [Fin.sum_univ_two] at h; simpa [c₁, c₂] using h.symm
  have h10 : B (b 1) (b 0) = 0 := (hB.eq (b 1) (b 0)).trans hb_01
  have hmul (x₁ x₂ y₁ y₂ : ℝ) :
      B ((x₁ • b 0 + x₂ • b 1 : P.subspace) : V) ((y₁ • b 0 + y₂ • b 1 : P.subspace) : V) =
        x₁ * y₁ + x₂ * y₂ := by
    simp [hb_0, hb_1, hb_01, h10]
  have hnorm0 : a₁ ^ 2 + a₂ ^ 2 = 1 := by have h := hb'_0; rw [hb'0, hmul] at h; linarith
  have hnorm1 : c₁ ^ 2 + c₂ ^ 2 = 1 := by have h := hb'_1; rw [hb'1, hmul] at h; linarith
  have horth : a₁ * c₁ + a₂ * c₂ = 0 := by have h := hb'_01; rw [hb'0, hb'1, hmul] at h; linarith
  have hdet_pos : 0 < a₁ * c₂ - a₂ * c₁ := by
    have hor : b.orientation = b'.orientation := hb_or.trans hb'_or.symm
    rw [b.orientation_eq_iff_det_pos b', Basis.det_apply, Matrix.det_fin_two] at hor
    simp only [Basis.toMatrix_apply] at hor
    dsimp only [a₁, a₂, c₁, c₂]; rwa [mul_comm c₁ a₂] at hor
  have hdet1 : a₁ * c₂ - a₂ * c₁ = 1 := by
    have hid : (a₁ * c₂ - a₂ * c₁) ^ 2 + (a₁ * c₁ + a₂ * c₂) ^ 2 =
        (a₁ ^ 2 + a₂ ^ 2) * (c₁ ^ 2 + c₂ ^ 2) := by ring
    rw [horth, hnorm0, hnorm1] at hid; nlinarith
  have hc1 : c₁ = -a₂ := by linear_combination c₂ * horth - a₂ * hnorm1 - c₁ * hdet1
  have hc2 : c₂ = a₁ := by linear_combination a₁ * hnorm1 - c₁ * horth - c₂ * hdet1
  exact ⟨a₁, a₂, hnorm0, hb'0, by rw [hb'1, hc1, hc2]⟩

/-- **Basis independence**: `periodTangentMetric` takes the exact same value in every positively
oriented $B$-orthonormal basis `(e₀, e₁)` of `P.subspace`. -/
theorem periodTangentMetric_eq_of_pos_orthonormalBasis {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (P : OrientedPositiveGrassmannian B)
    (b' : Basis (Fin 2) ℝ P.subspace) (hb'_or : b'.orientation = P.orientation)
    (hb'_0 : B (b' 0) (b' 0) = 1) (hb'_1 : B (b' 1) (b' 1) = 1)
    (hb'_01 : B (b' 0) (b' 1) = 0)
    (φ ψ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :
    periodTangentMetric B hB P φ ψ = B (φ (b' 0)) (ψ (b' 0)) + B (φ (b' 1)) (ψ (b' 1)) := by
  dsimp only [periodTangentMetric, LinearMap.mk₂_apply]
  set b := Classical.choose (P.exists_pos_orthonormalBasis hB) with hb_def
  have hb := Classical.choose_spec (P.exists_pos_orthonormalBasis hB); rw [← hb_def] at hb
  obtain ⟨a₁, a₂, hnorm0, hb'0, hb'1⟩ :=
    exists_so2_coords_of_pos_orthonormalBasis hB b b' hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      hb'_or hb'_0 hb'_1 hb'_01
  rw [hb'0, hb'1]
  simp only [map_add, LinearMap.map_smul, Submodule.coe_add, Submodule.coe_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← one_mul (B (φ (b 0)) (ψ (b 0)) + B (φ (b 1)) (ψ (b 1))), ← hnorm0]; ring

/-- In every positively oriented $B$-orthonormal basis `(b' 0, b' 1)` of `P.subspace`, the
$+90^\circ$ oriented rotation acts by `J_W (b' 0) = b' 1` and `J_W (b' 1) = -b' 0`. -/
theorem orientedRotation_apply_of_pos_orthonormalBasis {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (P : OrientedPositiveGrassmannian B)
    (b' : Basis (Fin 2) ℝ P.subspace) (hb'_or : b'.orientation = P.orientation)
    (hb'_0 : B (b' 0) (b' 0) = 1) (hb'_1 : B (b' 1) (b' 1) = 1)
    (hb'_01 : B (b' 0) (b' 1) = 0) :
    orientedRotation hB P (b' 0) = b' 1 ∧ orientedRotation hB P (b' 1) = -b' 0 := by
  set b := Classical.choose (P.exists_pos_orthonormalBasis hB) with hb_def
  have hb := Classical.choose_spec (P.exists_pos_orthonormalBasis hB); rw [← hb_def] at hb
  obtain ⟨a₁, a₂, _, hb'0, hb'1⟩ :=
    exists_so2_coords_of_pos_orthonormalBasis hB b b' hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      hb'_or hb'_0 hb'_1 hb'_01
  have h0 : orientedRotation hB P (b 0) = b 1 := by
    simpa [← hb_def] using orientedRotation_apply_zero hB P
  have h1 : orientedRotation hB P (b 1) = -b 0 := by
    simpa [← hb_def] using orientedRotation_apply_one hB P
  exact ⟨by rw [hb'0, hb'1, map_add, map_smul, map_smul, h0, h1]; module,
    by rw [hb'1, hb'0, map_add, map_smul, map_smul, h0, h1]; module⟩

/-- Symmetry of `periodTangentMetric`. -/
theorem periodTangentMetric_symm {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) : (periodTangentMetric B hB P).IsSymm :=
  ⟨fun φ ψ ↦ by
    dsimp only [periodTangentMetric, LinearMap.mk₂_apply]; rw [hB.eq (φ _), hB.eq (φ _)]⟩

/-- Nondegeneracy of `periodTangentMetric` when `V` is finite-dimensional and `B` is
nondegenerate. -/
theorem periodTangentMetric_nondegenerate [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (P : OrientedPositiveGrassmannian B) :
    (periodTangentMetric B hB P).Nondegenerate := by
  set b := Classical.choose (P.exists_pos_orthonormalBasis hB) with hb_def
  have hcompl := P.isPositive.isCompl_orthogonal hB hnd
  refine (LinearMap.BilinForm.isSymm_iff.mp
    (periodTangentMetric_symm hB P)).isRefl.nondegenerate_iff_separatingLeft.mpr fun φ hφ ↦ ?_
  have h_orth (i : Fin 2) (z : B.orthogonal P.subspace) : B (φ (b i)) z = 0 := by
    let ψ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace := b.constr ℝ (Pi.single i z)
    have hψ := hφ ψ; dsimp only [periodTangentMetric, LinearMap.mk₂_apply] at hψ
    rw [← hb_def] at hψ; fin_cases i <;> simpa [ψ, b.constr_basis ℝ] using hψ
  have hall (i : Fin 2) : φ (b i) = 0 := by
    apply Subtype.ext; refine hnd.1 (φ (b i) : V) fun v ↦ ?_
    obtain ⟨w, hwW, z, hzO, hwz⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ (Submodule.mem_top : v ∈ ⊤))
    rw [← hwz, map_add, (hB.eq _ _).trans ((φ (b i)).2 w hwW), h_orth i ⟨z, hzO⟩, add_zero]
  ext x; have hx := b.sum_repr x; rw [Fin.sum_univ_two] at hx
  rw [← hx, map_add, map_smul, map_smul, hall 0, hall 1]; simp

/-- Hermitian invariance $g_{\mathrm{Per}}(I_P \varphi, I_P \psi) = g_{\mathrm{Per}}(\varphi, \psi)$
with respect to the tangent complex structure $I_P$. -/
theorem periodTangentMetric_hermitian {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) :
    IsHermitianBilin (periodTangentMetric B hB P) (tangentComplexStructure hB P _).toLinearMap :=
  fun φ ψ ↦ by
    change B (φ (orientedRotation hB P _)) (ψ (orientedRotation hB P _)) +
        B (φ (orientedRotation hB P _)) (ψ (orientedRotation hB P _)) =
      B (φ _) (ψ _) + B (φ _) (ψ _)
    rw [orientedRotation_apply_zero, orientedRotation_apply_one]
    simp only [map_neg, Submodule.coe_neg, LinearMap.neg_apply, neg_neg]; rw [add_comm]

/-- Canonical fundamental $(1, 1)$-form $\omega_{\mathrm{Per}}(\varphi, \psi) =
g_{\mathrm{Per}}(I_P \varphi, \psi)$ on $T_{(W, o)} \mathrm{Gr}_{++}(V, B)$. -/
@[expose] def periodTangentForm (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) :
    LinearMap.BilinForm ℝ (P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :=
  fundamentalTwoForm (periodTangentMetric B hB P) (tangentComplexStructure hB P _).toLinearMap

/-- Coordinate formula $\omega_{\mathrm{Per}}(\varphi, \psi) = B(\varphi(e_1), \psi(e_0)) -
B(\varphi(e_0), \psi(e_1))$ in the canonical positively oriented orthonormal basis. -/
theorem periodTangentForm_apply {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) (φ ψ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :
    let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
    periodTangentForm B hB P φ ψ = B (φ (b 1)) (ψ (b 0)) - B (φ (b 0)) (ψ (b 1)) := by
  change B (φ (orientedRotation hB P _)) (ψ _) + B (φ (orientedRotation hB P _)) (ψ _) =
    B (φ _) (ψ _) - B (φ _) (ψ _)
  rw [orientedRotation_apply_zero, orientedRotation_apply_one]
  simp only [map_neg, Submodule.coe_neg, LinearMap.neg_apply]; ring

/-- **Basis independence of $\omega_{\mathrm{Per}}$**: `periodTangentForm` takes the exact same
coordinate value in every positively oriented $B$-orthonormal basis `(b' 0, b' 1)` of
`P.subspace`. -/
theorem periodTangentForm_eq_of_pos_orthonormalBasis {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (P : OrientedPositiveGrassmannian B)
    (b' : Basis (Fin 2) ℝ P.subspace) (hb'_or : b'.orientation = P.orientation)
    (hb'_0 : B (b' 0) (b' 0) = 1) (hb'_1 : B (b' 1) (b' 1) = 1)
    (hb'_01 : B (b' 0) (b' 1) = 0)
    (φ ψ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :
    periodTangentForm B hB P φ ψ = B (φ (b' 1)) (ψ (b' 0)) - B (φ (b' 0)) (ψ (b' 1)) := by
  have hrot := orientedRotation_apply_of_pos_orthonormalBasis hB P b' hb'_or hb'_0 hb'_1 hb'_01
  change periodTangentMetric B hB P (tangentComplexStructure hB P _ φ) ψ = _
  rw [periodTangentMetric_eq_of_pos_orthonormalBasis hB P b' hb'_or hb'_0 hb'_1 hb'_01]
  change B (φ (orientedRotation hB P (b' 0))) (ψ (b' 0)) +
      B (φ (orientedRotation hB P (b' 1))) (ψ (b' 1)) = _
  rw [hrot.1, hrot.2, map_neg, Submodule.coe_neg, map_neg, LinearMap.neg_apply]; ring

/-- Skew-symmetry $\omega_{\mathrm{Per}}(\varphi, \psi) = -\omega_{\mathrm{Per}}(\psi, \varphi)$. -/
theorem periodTangentForm_skew {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (P : OrientedPositiveGrassmannian B) (φ ψ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :
    periodTangentForm B hB P φ ψ = -periodTangentForm B hB P ψ φ :=
  fundamentalTwoForm_skew (periodTangentMetric_symm hB P) (periodTangentMetric_hermitian hB P)
    (LinearMap.ext fun χ ↦ tangentComplexStructure_apply_apply hB P χ) φ ψ

/-- Nondegeneracy of $\omega_{\mathrm{Per}}$ when `V` is finite-dimensional and `B` is
nondegenerate. -/
theorem periodTangentForm_nondegenerate [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (P : OrientedPositiveGrassmannian B) :
    (periodTangentForm B hB P).Nondegenerate :=
  fundamentalTwoForm_nondegenerate (periodTangentMetric_symm hB P)
    (periodTangentMetric_nondegenerate hB hnd P) (periodTangentMetric_hermitian hB P)
    (LinearMap.ext fun χ ↦ tangentComplexStructure_apply_apply hB P χ)

private lemma periodTangent_pullback_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {B₁ : LinearMap.BilinForm ℝ V₁}
    {B₂ : LinearMap.BilinForm ℝ V₂} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    {P : OrientedPositiveGrassmannian B₁} {Q : OrientedPositiveGrassmannian B₂}
    (eW : P.subspace ≃ₗ[ℝ] Q.subspace)
    (heW : ∀ w₁ w₂ : P.subspace, B₂ (eW w₁) (eW w₂) = B₁ w₁ w₂)
    (hor : P.orientation.map (Fin 2) eW = Q.orientation)
    (push : (P.subspace →ₗ[ℝ] B₁.orthogonal P.subspace) →
      (Q.subspace →ₗ[ℝ] B₂.orthogonal Q.subspace))
    (hpush : ∀ χ₁ χ₂ : P.subspace →ₗ[ℝ] B₁.orthogonal P.subspace, ∀ w₁ w₂ : P.subspace,
      B₂ (push χ₁ (eW w₁)) (push χ₂ (eW w₂)) = B₁ (χ₁ w₁) (χ₂ w₂))
    (φ ψ : P.subspace →ₗ[ℝ] B₁.orthogonal P.subspace) :
    periodTangentMetric B₂ hB₂ Q (push φ) (push ψ) = periodTangentMetric B₁ hB₁ P φ ψ ∧
      periodTangentForm B₂ hB₂ Q (push φ) (push ψ) = periodTangentForm B₁ hB₁ P φ ψ := by
  set b := Classical.choose (P.exists_pos_orthonormalBasis hB₁) with hb_def
  have hb := Classical.choose_spec (P.exists_pos_orthonormalBasis hB₁); rw [← hb_def] at hb
  have hbQ_or : (b.map eW).orientation = Q.orientation := by rw [b.orientation_map eW, hb.1, hor]
  have h0 : B₂ (b.map eW 0) (b.map eW 0) = 1 := by rw [Basis.map_apply, heW]; exact hb.2.1
  have h1 : B₂ (b.map eW 1) (b.map eW 1) = 1 := by rw [Basis.map_apply, heW]; exact hb.2.2.1
  have h01 : B₂ (b.map eW 0) (b.map eW 1) = 0 := by
    rw [Basis.map_apply, Basis.map_apply, heW]; exact hb.2.2.2
  refine ⟨?_, ?_⟩
  · rw [periodTangentMetric_eq_of_pos_orthonormalBasis hB₂ Q (b.map eW) hbQ_or h0 h1 h01,
      Basis.map_apply, Basis.map_apply, hpush φ ψ (b 0) (b 0), hpush φ ψ (b 1) (b 1)]
    dsimp only [periodTangentMetric, LinearMap.mk₂_apply]
  · rw [periodTangentForm_eq_of_pos_orthonormalBasis hB₂ Q (b.map eW) hbQ_or h0 h1 h01,
      Basis.map_apply, Basis.map_apply, hpush φ ψ (b 1) (b 0), hpush φ ψ (b 0) (b 1),
      periodTangentForm_apply, ← hb_def]

/-- Action of a `B`-isometry `T : V ≃ₗ[ℝ] V` on `OrientedPositiveGrassmannian B`. -/
@[expose] def mapPosGrassmannian {B : LinearMap.BilinForm ℝ V} (T : V ≃ₗ[ℝ] V)
    (hT : ∀ x y : V, B (T x) (T y) = B x y) (P : OrientedPositiveGrassmannian B) :
    OrientedPositiveGrassmannian B :=
  let e := Submodule.equivMapOfInjective T.toLinearMap T.injective P.subspace
  { subspace := P.subspace.map T.toLinearMap
    isPositive := by
      refine ⟨e.finrank_eq.symm.trans P.isPositive.finrank_eq_two, ?_⟩
      rintro _ ⟨x, hxW, rfl⟩ hx0; rw [LinearEquiv.coe_coe, hT]
      exact P.isPositive.apply_pos hxW fun h ↦ hx0 (by simp [h])
    orientation := P.orientation.map (Fin 2) e }

/-- Underlying subspace of `mapPosGrassmannian T hT P`. -/
@[simp] theorem mapPosGrassmannian_subspace {B : LinearMap.BilinForm ℝ V} (T : V ≃ₗ[ℝ] V)
    (hT : ∀ x y : V, B (T x) (T y) = B x y) (P : OrientedPositiveGrassmannian B) :
    (mapPosGrassmannian T hT P).subspace = P.subspace.map T.toLinearMap := rfl

/-- Orientation of `mapPosGrassmannian T hT P`. -/
theorem mapPosGrassmannian_orientation {B : LinearMap.BilinForm ℝ V} (T : V ≃ₗ[ℝ] V)
    (hT : ∀ x y : V, B (T x) (T y) = B x y) (P : OrientedPositiveGrassmannian B) :
    (mapPosGrassmannian T hT P).orientation = P.orientation.map (Fin 2)
      (Submodule.equivMapOfInjective T.toLinearMap T.injective P.subspace) :=
  rfl

/-- Linear tangent pushforward `T_P Gr_{++}(V, B) →ₗ[ℝ] T_{T•P} Gr_{++}(V, B)` induced by a
`B`-isometry `T : V ≃ₗ[ℝ] V`. -/
@[expose] def isometryTangentPush {B : LinearMap.BilinForm ℝ V} (T : V ≃ₗ[ℝ] V)
    (hT : ∀ x y : V, B (T x) (T y) = B x y) (P : OrientedPositiveGrassmannian B) :
    (P.subspace →ₗ[ℝ] B.orthogonal P.subspace) →ₗ[ℝ]
      ((mapPosGrassmannian T hT P).subspace →ₗ[ℝ]
        B.orthogonal (mapPosGrassmannian T hT P).subspace) :=
  let eW : P.subspace ≃ₗ[ℝ] (mapPosGrassmannian T hT P).subspace :=
    Submodule.equivMapOfInjective T.toLinearMap T.injective P.subspace
  let ιO : B.orthogonal P.subspace →ₗ[ℝ] B.orthogonal (mapPosGrassmannian T hT P).subspace :=
    { toFun := fun z ↦ ⟨T z, by
        rintro _ ⟨w, hwW, rfl⟩; rw [LinearEquiv.coe_coe, hT]; exact z.2 w hwW⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (T.map_add z₁ z₂)
      map_smul' := fun c z ↦ Subtype.ext (T.map_smul c z) }
  { toFun := fun φ ↦ ιO.comp (φ.comp eW.symm.toLinearMap)
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (T.map_add _ _)
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (T.map_smul _ _) }

/-- Evaluation formula for `isometryTangentPush`. -/
theorem isometryTangentPush_apply {B : LinearMap.BilinForm ℝ V} (T : V ≃ₗ[ℝ] V)
    (hT : ∀ x y : V, B (T x) (T y) = B x y) (P : OrientedPositiveGrassmannian B)
    (χ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) (x : P.subspace) :
    (isometryTangentPush T hT P χ
      (Submodule.equivMapOfInjective T.toLinearMap T.injective P.subspace x) : V) = T (χ x) := by
  dsimp only [isometryTangentPush, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  exact congrArg (fun u ↦ T (χ u)) (LinearEquiv.symm_apply_apply _ x)

/-- **Isometry-group invariance of $g_{\mathrm{Per}}$**: every `B`-isometry `T : V ≃ₗ[ℝ] V`
preserves `periodTangentMetric`. -/
theorem periodTangentMetric_mapIsometry {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (T : V ≃ₗ[ℝ] V) (hT : ∀ x y : V, B (T x) (T y) = B x y)
    (P : OrientedPositiveGrassmannian B) (φ ψ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :
    periodTangentMetric B hB (mapPosGrassmannian T hT P)
        (isometryTangentPush T hT P φ) (isometryTangentPush T hT P ψ) =
      periodTangentMetric B hB P φ ψ :=
  (periodTangent_pullback_eq hB hB
    (Submodule.equivMapOfInjective T.toLinearMap T.injective P.subspace)
    (fun w₁ w₂ ↦ hT w₁ w₂) rfl (isometryTangentPush T hT P)
    (fun χ₁ χ₂ w₁ w₂ ↦ (congrArg₂ (fun x y : V ↦ B x y)
      (isometryTangentPush_apply T hT P χ₁ w₁)
      (isometryTangentPush_apply T hT P χ₂ w₂)).trans (hT _ _)) φ ψ).1

/-- **Isometry-group invariance of $\omega_{\mathrm{Per}}$**: every `B`-isometry `T : V ≃ₗ[ℝ] V`
preserves `periodTangentForm`. -/
theorem periodTangentForm_mapIsometry {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (T : V ≃ₗ[ℝ] V) (hT : ∀ x y : V, B (T x) (T y) = B x y)
    (P : OrientedPositiveGrassmannian B) (φ ψ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :
    periodTangentForm B hB (mapPosGrassmannian T hT P)
        (isometryTangentPush T hT P φ) (isometryTangentPush T hT P ψ) =
      periodTangentForm B hB P φ ψ :=
  (periodTangent_pullback_eq hB hB
    (Submodule.equivMapOfInjective T.toLinearMap T.injective P.subspace)
    (fun w₁ w₂ ↦ hT w₁ w₂) rfl (isometryTangentPush T hT P)
    (fun χ₁ χ₂ w₁ w₂ ↦ (congrArg₂ (fun x y : V ↦ B x y)
      (isometryTangentPush_apply T hT P χ₁ w₁)
      (isometryTangentPush_apply T hT P χ₂ w₂)).trans (hT _ _)) φ ψ).2

private theorem sigPos_and_sigNeg_periodTangentMetric_indefiniteForm (n : ℕ)
    (P : OrientedPositiveGrassmannian (indefiniteForm 3 n)) :
    sigPos (periodTangentMetric (indefiniteForm 3 n)
        (isSymm_indefiniteForm 3 n) P).toQuadraticMap = 2 ∧
      sigNeg (periodTangentMetric (indefiniteForm 3 n)
        (isSymm_indefiniteForm 3 n) P).toQuadraticMap = 2 * n := by
  let B := indefiniteForm 3 n; have hB : B.IsSymm := isSymm_indefiniteForm 3 n
  have hnd : B.Nondegenerate := nondegenerate_indefiniteForm 3 n
  have hQeq : B.toQuadraticMap = signatureQuad n 3 ℝ := by
    ext x; rw [LinearMap.BilinMap.toQuadraticMap_apply, signatureQuad_eq_signatureBilin_self]; rfl
  have hB_pos : sigPos B.toQuadraticMap = 3 := hQeq ▸ sigPos_signatureQuad n 3
  have hB_neg : sigNeg B.toQuadraticMap = n := hQeq ▸ sigNeg_signatureQuad n 3
  have hcomplW := P.isPositive.isCompl_orthogonal hB hnd
  have hOW : ∀ x ∈ P.subspace, ∀ y ∈ B.orthogonal P.subspace, B x y = 0 := fun _ hx _ hy ↦ hy _ hx
  have hpdW : (B.restrict P.subspace).toQuadraticMap.PosDef := fun u hu ↦
    P.isPositive.apply_pos u.2 (fun h0 ↦ hu (Subtype.ext h0))
  have hW_info := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpdW
  have hW_sum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hW_info.2)
  rw [hW_info.1, add_zero, P.isPositive.finrank_eq_two] at hW_sum
  have hperp_pos : sigPos (B.restrict (B.orthogonal P.subspace)).toQuadraticMap = 1 := by
    have := LinearMap.BilinForm.sigPos_of_isCompl_orthogonal hB hcomplW hOW; omega
  have hperp_neg : sigNeg (B.restrict (B.orthogonal P.subspace)).toQuadraticMap = n := by
    have := LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal hB hcomplW hOW; omega
  let b := Classical.choose (P.exists_pos_orthonormalBasis hB)
  let T := P.subspace →ₗ[ℝ] B.orthogonal P.subspace
  let g := periodTangentMetric B hB P
  let mkSub (j : Fin 2) : Submodule ℝ T :=
    { carrier := {φ | φ (b j) = 0}
      add_mem' := fun {φ ψ} hφ hψ ↦ (LinearMap.add_apply φ ψ (b j)).trans
        (by rw [show φ (b j) = 0 from hφ, show ψ (b j) = 0 from hψ, add_zero])
      zero_mem' := rfl
      smul_mem' := fun c {φ} hφ ↦ (LinearMap.smul_apply c φ (b j)).trans
        (by rw [show φ (b j) = 0 from hφ, smul_zero]) }
  have hcomplS : IsCompl (mkSub 1) (mkSub 0) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun φ ⟨hφ0, hφ1⟩ ↦ b.ext fun k ↦ ?_, eq_top_iff.mpr fun φ _ ↦ ?_⟩
    · have h0 : φ (b 0) = 0 := hφ1; have h1 : φ (b 1) = 0 := hφ0
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [h0, h1]
    · let φ₀ : T := b.constr ℝ ![φ (b 0), 0]; let φ₁ : T := b.constr ℝ ![0, φ (b 1)]
      have hsum : φ = φ₀ + φ₁ := b.ext fun k ↦ by
        rw [LinearMap.add_apply]; dsimp only [φ₀, φ₁]; rw [b.constr_basis ℝ, b.constr_basis ℝ]
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp
      rw [hsum]; exact Submodule.add_mem_sup
        (by change φ₀ (b 1) = 0; simp [φ₀, b.constr_basis ℝ])
        (by change φ₁ (b 0) = 0; simp [φ₁, b.constr_basis ℝ])
  have hOS : ∀ φ ∈ mkSub 1, ∀ ψ ∈ mkSub 0, g φ ψ = 0 := fun φ hφ ψ hψ ↦ by
    change B (φ (b 0)) (ψ (b 0)) + B (φ (b 1)) (ψ (b 1)) = 0
    simp [show φ (b 1) = 0 from hφ, show ψ (b 0) = 0 from hψ]
  let mkEquiv (i j : Fin 2) (hij : i ≠ j) : mkSub j ≃ₗ[ℝ] B.orthogonal P.subspace :=
    { toFun := fun φ ↦ φ.1 (b i)
      invFun := fun z ↦ ⟨b.constr ℝ (Pi.single i z), by
        change (b.constr ℝ (Pi.single i z)) (b j) = 0; rw [b.constr_basis ℝ]; simp [hij.symm]⟩
      left_inv := fun φ ↦ Subtype.ext (b.ext fun k ↦ by
        have hj : φ.1 (b j) = 0 := φ.2; rw [b.constr_basis ℝ]
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp_all)
      right_inv := fun z ↦ by simp [b.constr_basis ℝ]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have mkQuadEq (i j : Fin 2) (hij : i ≠ j) :
      QuadraticMap.Equivalent (g.restrict (mkSub j)).toQuadraticMap
        (B.restrict (B.orthogonal P.subspace)).toQuadraticMap :=
    ⟨{ toLinearEquiv := mkEquiv i j hij
       map_app' := fun φ ↦ by
         have hj : φ.1 (b j) = 0 := φ.2
         change B (φ.1 (b i)) (φ.1 (b i)) =
           B (φ.1 (b 0)) (φ.1 (b 0)) + B (φ.1 (b 1)) (φ.1 (b 1))
         rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
           rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
           first | exact absurd rfl hij | (rw [hj]; simp) }⟩
  have hgp := LinearMap.BilinForm.sigPos_of_isCompl_orthogonal
    (periodTangentMetric_symm hB P) hcomplS hOS
  have hgn := LinearMap.BilinForm.sigNeg_of_isCompl_orthogonal
    (periodTangentMetric_symm hB P) hcomplS hOS
  rw [(mkQuadEq 0 1 Fin.zero_ne_one).sigPos_eq,
    (mkQuadEq 1 0 Fin.zero_ne_one.symm).sigPos_eq, hperp_pos] at hgp
  rw [(mkQuadEq 0 1 Fin.zero_ne_one).sigNeg_eq,
    (mkQuadEq 1 0 Fin.zero_ne_one.symm).sigNeg_eq, hperp_neg] at hgn
  exact ⟨hgp, by dsimp only [g, B] at hgn; omega⟩

/-- Positive index of inertia of `periodTangentMetric` in signature `(3, n)` is `2`. -/
theorem sigPos_periodTangentMetric_indefiniteForm (n : ℕ)
    (P : OrientedPositiveGrassmannian (indefiniteForm 3 n)) :
    sigPos (periodTangentMetric (indefiniteForm 3 n)
      (isSymm_indefiniteForm 3 n) P).toQuadraticMap = 2 :=
  (sigPos_and_sigNeg_periodTangentMetric_indefiniteForm n P).1

/-- Negative index of inertia of `periodTangentMetric` in signature `(3, n)` is `2 * n`. -/
theorem sigNeg_periodTangentMetric_indefiniteForm (n : ℕ)
    (P : OrientedPositiveGrassmannian (indefiniteForm 3 n)) :
    sigNeg (periodTangentMetric (indefiniteForm 3 n)
      (isSymm_indefiniteForm 3 n) P).toQuadraticMap = 2 * n :=
  (sigPos_and_sigNeg_periodTangentMetric_indefiniteForm n P).2

/-- At every point `P` of `Gr_{++}(ℝ^{n, 3})`, the period tangent metric splits the tangent space
`Hom_ℝ(W, W^⊥)` into a positive two-plane and a strictly negative orthogonal complement. -/
theorem exists_isPositiveTwoPlane_periodTangentMetric (n : ℕ)
    (P : OrientedPositiveGrassmannian (indefiniteForm 3 n)) :
    let g := periodTangentMetric (indefiniteForm 3 n) (isSymm_indefiniteForm 3 n) P
    ∃ U : Submodule ℝ (P.subspace →ₗ[ℝ] (indefiniteForm 3 n).orthogonal P.subspace),
      IsPositiveTwoPlane g U ∧ ∀ φ ∈ g.orthogonal U, φ ≠ 0 → g φ φ < 0 :=
  exists_positive_two_plane_of_sigPos_eq_two
    (periodTangentMetric_symm (isSymm_indefiniteForm 3 n) P)
    (periodTangentMetric_nondegenerate (isSymm_indefiniteForm 3 n)
      (nondegenerate_indefiniteForm 3 n) P)
    (sigPos_periodTangentMetric_indefiniteForm n P)

end PeriodMetricAndForm

section StabilizerParityClosedness

/-- **Stabilizer parity vanishing**: any alternating $k$-form of odd degree $k$ on a real vector
space $E$ that is invariant under $-\mathrm{id}_E$ vanishes identically. -/
theorem alternatingMap_eq_zero_of_neg_invariant_odd {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : Odd k) (α : AlternatingMap ℝ E ℝ (Fin k))
    (hinv : ∀ v : Fin k → E, α (fun i ↦ -v i) = α v) : α = 0 := by
  ext v
  have hneg : α (fun i ↦ -v i) = (-1 : ℝ) ^ k * α v := by
    rw [show (fun i : Fin k ↦ -v i) = fun i : Fin k ↦ (-1 : ℝ) • v i by ext i; simp,
      α.map_smul_univ]; simp
  rw [hinv v, hk.neg_one_pow, neg_one_mul] at hneg; simp only [zero_apply]; linarith

/-- The stabilizer element $(-\mathrm{id}_W, \mathrm{id}_{W^\perp})$ acts on
$\mathrm{Hom}_{\mathbb{R}}(W, W^\perp)$ by $\varphi \mapsto \mathrm{id}_{W^\perp} \circ \varphi
\circ (-\mathrm{id}_W) = -\varphi$. -/
theorem stabilizer_neg_action_on_tangent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (P : OrientedPositiveGrassmannian B)
    (φ : P.subspace →ₗ[ℝ] B.orthogonal P.subspace) :
    LinearMap.id ∘ₗ φ ∘ₗ (-LinearMap.id : P.subspace →ₗ[ℝ] P.subspace) = -φ := by ext x; simp

/-- Any alternating three-form on $T_{(W, o)} \mathrm{Gr}_{++}(V, B) =
\mathrm{Hom}_{\mathbb{R}}(W, W^\perp)$ invariant under the stabilizer involution
$\varphi \mapsto \mathrm{id}_{W^\perp} \circ \varphi \circ (-\mathrm{id}_W)$ vanishes identically
(pointwise algebraic obstruction to $d\omega_{\mathrm{Per}} \neq 0$). -/
theorem alternatingThreeForm_eq_zero_of_stabilizer_invariant {V : Type*} [AddCommGroup V]
    [Module ℝ V] {B : LinearMap.BilinForm ℝ V} (P : OrientedPositiveGrassmannian B)
    (α : AlternatingMap ℝ (P.subspace →ₗ[ℝ] B.orthogonal P.subspace) ℝ (Fin 3))
    (hinv : ∀ v : Fin 3 → (P.subspace →ₗ[ℝ] B.orthogonal P.subspace),
      α (fun i ↦ LinearMap.id ∘ₗ v i ∘ₗ (-LinearMap.id : P.subspace →ₗ[ℝ] P.subspace)) = α v) :
    α = 0 :=
  alternatingMap_eq_zero_of_neg_invariant_odd (by decide : Odd 3) α fun v ↦ by
    simpa [stabilizer_neg_action_on_tangent] using hinv v

end StabilizerParityClosedness

section TwistorialCurves

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subspace $U \le V$ is a *positive three-plane* with respect to $B$ if
$\dim_{\mathbb{R}} U = 3$ and $B(x, x) > 0$ for every nonzero $x \in U$. -/
@[expose] def IsPositiveThreePlane (B : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) : Prop :=
  Module.finrank ℝ U = 3 ∧ ∀ x ∈ U, x ≠ 0 → 0 < B x x

/-- Canonical positive three-plane `{0} × ℝ³` in signature `(3, n)`. -/
@[expose] def posThreeSubspace (n : ℕ) : Submodule ℝ ((Fin n → ℝ) × (Fin 3 → ℝ)) :=
  LinearMap.range (LinearMap.inr ℝ (Fin n → ℝ) (Fin 3 → ℝ))

/-- Witness that `posThreeSubspace n` is a positive three-plane for `indefiniteForm 3 n`. -/
theorem isPositiveThreePlane_posThreeSubspace (n : ℕ) :
    IsPositiveThreePlane (indefiniteForm 3 n) (posThreeSubspace n) := by
  refine ⟨(LinearEquiv.ofInjective (LinearMap.inr ℝ (Fin n → ℝ) (Fin 3 → ℝ))
      fun _ _ h ↦ congrArg Prod.snd h).finrank_eq.symm.trans (by simp), fun _ ⟨x, hx⟩ h0 ↦ ?_⟩
  rw [← hx]; simp only [LinearMap.inr_apply, indefiniteForm_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, neg_zero, zero_add]
  have hx0 : x ≠ 0 := fun h ↦ h0 (by rw [← hx, h, map_zero])
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩

/-- **Twistorial rational curve embedding** $\mathrm{Gr}_{++}(U, B|_U) \hookrightarrow
\mathrm{Gr}_{++}(V, B)$ associated to a subspace $U \le V$. -/
@[expose] def twistorialCurveEmbedding (B : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    OrientedPositiveGrassmannian (B.restrict U) ↪ OrientedPositiveGrassmannian B where
  toFun P :=
    let e := Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype _) P.subspace
    { subspace := P.subspace.map U.subtype
      isPositive := by
        refine ⟨e.finrank_eq.symm.trans P.isPositive.finrank_eq_two, ?_⟩
        rintro _ ⟨x, hxW, rfl⟩ hx0
        exact P.isPositive.apply_pos hxW fun h ↦ hx0 (congrArg U.subtype h)
      orientation := P.orientation.map (Fin 2) e }
  inj' := by
    intro P Q h
    have hsub : P.subspace = Q.subspace := Submodule.map_injective_of_injective
      (Submodule.injective_subtype _) (congrArg OrientedPositiveGrassmannian.subspace h)
    rcases P with ⟨WP, hpP, oP⟩; rcases Q with ⟨WQ, hpQ, oQ⟩; dsimp only at hsub h; subst hsub
    obtain rfl := (Orientation.map (Fin 2) _).injective
      (eq_of_heq (OrientedPositiveGrassmannian.mk.inj h).2)
    rfl

/-- Canonical tangent pushforward
$\mathrm{Hom}_{\mathbb{R}}(W, W^{\perp_U}) \to_{\mathbb{R}} \mathrm{Hom}_{\mathbb{R}}(W, W^\perp)$
associated to the twistorial curve inclusion `twistorialCurveEmbedding B U`. -/
@[expose] def twistorialTangentPush {B : LinearMap.BilinForm ℝ V} (U : Submodule ℝ V)
    (P : OrientedPositiveGrassmannian (B.restrict U)) :
    (P.subspace →ₗ[ℝ] (B.restrict U).orthogonal P.subspace) →ₗ[ℝ]
      ((twistorialCurveEmbedding B U P).subspace →ₗ[ℝ]
        B.orthogonal (twistorialCurveEmbedding B U P).subspace) :=
  let eW : P.subspace ≃ₗ[ℝ] (twistorialCurveEmbedding B U P).subspace :=
    Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype _) P.subspace
  let ιO : (B.restrict U).orthogonal P.subspace →ₗ[ℝ]
      B.orthogonal (twistorialCurveEmbedding B U P).subspace :=
    { toFun := fun z ↦ ⟨(z : V), by rintro _ ⟨w, hwW, rfl⟩; exact z.2 w hwW⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toFun := fun χ ↦ ιO.comp (χ.comp eW.symm.toLinearMap)
    map_add' := fun _ _ ↦ by ext x; simp [ιO, LinearMap.comp_apply]
    map_smul' := fun _ _ ↦ by ext x; simp [ιO, LinearMap.comp_apply] }

/-- Evaluation formula for `twistorialTangentPush`. -/
@[simp]
theorem twistorialTangentPush_apply {B : LinearMap.BilinForm ℝ V} (U : Submodule ℝ V)
    (P : OrientedPositiveGrassmannian (B.restrict U))
    (χ : P.subspace →ₗ[ℝ] (B.restrict U).orthogonal P.subspace) (x : P.subspace) :
    (twistorialTangentPush U P χ
      (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype _) P.subspace x) : V) =
      ((χ x : U) : V) := by
  dsimp only [twistorialTangentPush, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  exact congrArg (fun u ↦ ((χ u : U) : V)) (LinearEquiv.symm_apply_apply _ x)

/-- Pulling back `periodTangentMetric` along `twistorialCurveEmbedding B U` recovers the intrinsic
metric on $\mathrm{Gr}_{++}(U, B|_U)$. -/
theorem periodTangentMetric_twistorialCurve {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (U : Submodule ℝ V) (P : OrientedPositiveGrassmannian (B.restrict U))
    (φ ψ : P.subspace →ₗ[ℝ] (B.restrict U).orthogonal P.subspace) :
    let hBU : (B.restrict U).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
    periodTangentMetric B hB (twistorialCurveEmbedding B U P)
        (twistorialTangentPush U P φ) (twistorialTangentPush U P ψ) =
      periodTangentMetric (B.restrict U) hBU P φ ψ :=
  let hBU : (B.restrict U).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
  (periodTangent_pullback_eq hBU hB
    (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype _) P.subspace)
    (fun _ _ ↦ rfl) rfl (twistorialTangentPush U P)
    (fun χ₁ χ₂ w₁ w₂ ↦ congrArg₂ (fun x y : V ↦ B x y)
      (twistorialTangentPush_apply U P χ₁ w₁)
      (twistorialTangentPush_apply U P χ₂ w₂)) φ ψ).1

/-- Pulling back `periodTangentForm` along `twistorialCurveEmbedding B U` recovers the intrinsic
$(1, 1)$-form on $\mathrm{Gr}_{++}(U, B|_U)$. -/
theorem periodTangentForm_twistorialCurve {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (U : Submodule ℝ V) (P : OrientedPositiveGrassmannian (B.restrict U))
    (φ ψ : P.subspace →ₗ[ℝ] (B.restrict U).orthogonal P.subspace) :
    let hBU : (B.restrict U).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
    periodTangentForm B hB (twistorialCurveEmbedding B U P)
        (twistorialTangentPush U P φ) (twistorialTangentPush U P ψ) =
      periodTangentForm (B.restrict U) hBU P φ ψ :=
  let hBU : (B.restrict U).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
  (periodTangent_pullback_eq hBU hB
    (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype _) P.subspace)
    (fun _ _ ↦ rfl) rfl (twistorialTangentPush U P)
    (fun χ₁ χ₂ w₁ w₂ ↦ congrArg₂ (fun x y : V ↦ B x y)
      (twistorialTangentPush_apply U P χ₁ w₁)
      (twistorialTangentPush_apply U P χ₂ w₂)) φ ψ).2

/-- On a positive three-plane `U`, `periodTangentMetric` restricts along `twistorialCurveEmbedding`
to a strictly positive definite metric on nonzero tangent vectors. -/
theorem periodTangentMetric_twistorialCurve_pos {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {U : Submodule ℝ V} (hU : IsPositiveThreePlane B U)
    (P : OrientedPositiveGrassmannian (B.restrict U))
    {φ : P.subspace →ₗ[ℝ] (B.restrict U).orthogonal P.subspace} (hφ : φ ≠ 0) :
    0 < periodTangentMetric B hB (twistorialCurveEmbedding B U P)
      (twistorialTangentPush U P φ) (twistorialTangentPush U P φ) := by
  rw [periodTangentMetric_twistorialCurve]
  have hBU : (B.restrict U).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
  set b := Classical.choose (P.exists_pos_orthonormalBasis hBU)
  dsimp only [periodTangentMetric, LinearMap.mk₂_apply]
  change 0 < B ((φ (b 0) : U) : V) ((φ (b 0) : U) : V) +
    B ((φ (b 1) : U) : V) ((φ (b 1) : U) : V)
  have hnn (i : Fin 2) : 0 ≤ B ((φ (b i) : U) : V) ((φ (b i) : U) : V) := by
    by_cases h0 : ((φ (b i) : U) : V) = 0
    · simp [h0]
    · exact le_of_lt (hU.2 _ (φ (b i)).1.2 h0)
  by_cases h0 : ((φ (b 0) : U) : V) = 0
  · have h1 : ((φ (b 1) : U) : V) ≠ 0 := fun h1 ↦ hφ <| b.ext fun k ↦ Subtype.ext <| Subtype.ext <|
      by rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> assumption
    exact add_pos_of_nonneg_of_pos (hnn 0) (hU.2 _ (φ (b 1)).1.2 h1)
  · exact add_pos_of_pos_of_nonneg (hU.2 _ (φ (b 0)).1.2 h0) (hnn 1)

end TwistorialCurves

section InvariantTwoFormsClassification

/-- Model tangent space $W^\perp \times W^\perp$ at the basepoint of
$\mathrm{Gr}_{++}(\mathbb{R}^{n, 3})$, where $W^\perp \cong \mathbb{R}^{n, 1} =
(\mathrm{Fin}\ n \to \mathbb{R}) \times \mathbb{R}$ has signature $(1, n)$. -/
abbrev PeriodModelTangent (n : ℕ) : Type := ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)

/-- Fundamental two-form
$\omega_0((u_1, v_1), (u_2, v_2)) = B_{1, n}(v_1, u_2) - B_{1, n}(u_1, v_2)$ on
`PeriodModelTangent n`. -/
@[expose] def modelPeriodForm (n : ℕ) : LinearMap.BilinForm ℝ (PeriodModelTangent n) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ (p.2.2 * q.1.2 - ∑ i : Fin n, p.2.1 i * q.1.1 i) -
      (p.1.2 * q.2.2 - ∑ i : Fin n, p.1.1 i * q.2.1 i))
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp [mul_assoc, ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp [mul_left_comm, ← Finset.mul_sum]; ring)

/-- Evaluation formula for `modelPeriodForm`. -/
@[simp, grind =]
theorem modelPeriodForm_apply (n : ℕ) (p q : PeriodModelTangent n) :
    modelPeriodForm n p q =
      (p.2.2 * q.1.2 - ∑ i : Fin n, p.2.1 i * q.1.1 i) -
        (p.1.2 * q.2.2 - ∑ i : Fin n, p.1.1 i * q.2.1 i) :=
  rfl

/-- Extra $\mathrm{SO}(2) \times \mathrm{SO}^+(1, 1)$-invariant two-form
$\beta_1((u_1, v_1), (u_2, v_2)) = (u_{1, 0} u_{2, 1} - u_{1, 1} u_{2, 0}) +
(v_{1, 0} v_{2, 1} - v_{1, 1} v_{2, 0})$ on `PeriodModelTangent 1` (signature $(3, 1)$). -/
@[expose] def signatureThreeOneExtraForm : LinearMap.BilinForm ℝ (PeriodModelTangent 1) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ (p.1.1 0 * q.1.2 - p.1.2 * q.1.1 0) + (p.2.1 0 * q.2.2 - p.2.2 * q.2.1 0))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Evaluation formula for `signatureThreeOneExtraForm`. -/
@[simp, grind =]
theorem signatureThreeOneExtraForm_apply (p q : PeriodModelTangent 1) :
    signatureThreeOneExtraForm p q =
      (p.1.1 0 * q.1.2 - p.1.2 * q.1.1 0) + (p.2.1 0 * q.2.2 - p.2.2 * q.2.1 0) :=
  rfl

private lemma modelVec_decomp {n : ℕ} (x : (Fin n → ℝ) × ℝ) :
    x = (∑ i : Fin n, x.1 i • (Pi.single i 1, (0 : ℝ))) + x.2 • (0, 1) :=
  Prod.ext (funext fun _ ↦ by simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
    (by simp [Prod.snd_sum])

private lemma bilin_model_apply {n : ℕ}
    (B : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ) (x y : (Fin n → ℝ) × ℝ) :
    B x y =
      (∑ i : Fin n, ∑ j : Fin n, x.1 i * (y.1 j * B (Pi.single i 1, 0) (Pi.single j 1, 0))) +
        (∑ i : Fin n, x.1 i * (y.2 * B (Pi.single i 1, 0) (0, 1))) +
        (∑ j : Fin n, x.2 * (y.1 j * B (0, 1) (Pi.single j 1, 0))) +
        x.2 * (y.2 * B (0, 1) (0, 1)) := by
  conv_lhs => rw [modelVec_decomp x, modelVec_decomp y]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.map_smul,
    LinearMap.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ)]; ring

private def modelFlip2 {n : ℕ} (k j : Fin n) (w : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i ↦ if i = k ∨ i = j then -w.1 i else w.1 i, w.2)

private def modelBoost {n : ℕ} (k : Fin n) (t : ℝ) (w : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i ↦ if i = k then Real.cosh t * w.1 k + Real.sinh t * w.2 else w.1 i,
   Real.sinh t * w.1 k + Real.cosh t * w.2)

private lemma modelFlip2_zero {n : ℕ} (k j : Fin n) : modelFlip2 k j 0 = 0 := by
  ext <;> simp [modelFlip2]

private lemma modelBoost_zero {n : ℕ} (k : Fin n) (t : ℝ) : modelBoost k t 0 = 0 := by
  ext <;> simp [modelBoost]

private lemma modelBoost_eSpace_self {n : ℕ} (k : Fin n) (t : ℝ) :
    modelBoost k t (Pi.single k 1, 0) =
      Real.cosh t • (Pi.single k 1, (0 : ℝ)) + Real.sinh t • (0, (1 : ℝ)) :=
  Prod.ext (funext fun m ↦ by by_cases hm : m = k <;> simp [modelBoost, hm]) (by simp [modelBoost])

private lemma modelBoost_eSpace_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    modelBoost i t (Pi.single j 1, 0) = (Pi.single j 1, 0) :=
  Prod.ext (funext fun m ↦ by by_cases hm : m = i <;> simp [modelBoost, hm, hij])
    (by simp [modelBoost, hij])

private lemma sinh_one_ne_zero : Real.sinh 1 ≠ 0 := by
  rw [Real.sinh_eq]; linarith [Real.one_lt_exp_iff.mpr zero_lt_one,
    Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

private lemma bilin_model_vanish_of_inv {n : ℕ} (hn : n ≠ 1)
    (B : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ)
    (hflip : ∀ k j : Fin n, k ≠ j → ∀ x y, B (modelFlip2 k j x) (modelFlip2 k j y) = B x y)
    (hboost : ∀ k : Fin n, ∀ x y, B (modelBoost k 1 x) (modelBoost k 1 y) = B x y) :
    (∀ k : Fin n, B (0, 1) (Pi.single k 1, 0) = 0) ∧
      (∀ i j : Fin n, i ≠ j → B (Pi.single i 1, 0) (Pi.single j 1, 0) = 0) := by
  have hts : ∀ k : Fin n, B (0, 1) (Pi.single k 1, 0) = 0 := fun k ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact k.elim0
    · obtain ⟨j, hj⟩ := @exists_ne (Fin n) (Fin.nontrivial_iff_two_le.mpr
        (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hn0) hn.symm)) k
      have h1 := hflip k j hj.symm (0, 1) (Pi.single k 1, 0)
      have hft : modelFlip2 k j (0, 1) = (0, 1) := by ext <;> simp [modelFlip2]
      have hfs : modelFlip2 k j (Pi.single k 1, 0) = (-1 : ℝ) • (Pi.single k 1, 0) :=
        Prod.ext (funext fun i ↦ by
          by_cases hik : i = k <;> by_cases hij : i = j <;> simp [modelFlip2, hik, hij])
          (by simp [modelFlip2])
      rw [hft, hfs, LinearMap.map_smul, smul_eq_mul] at h1; linarith
  refine ⟨hts, fun i j hij ↦ ?_⟩
  have h1 := hboost i (Pi.single i 1, 0) (Pi.single j 1, 0)
  rw [modelBoost_eSpace_self, modelBoost_eSpace_ne hij, map_add, LinearMap.map_smul,
    LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, hts j, mul_zero, add_zero] at h1
  nlinarith [Real.cosh_sq_sub_sinh_sq 1, sq_pos_of_ne_zero sinh_one_ne_zero, Real.cosh_pos 1]

/-- **Uniqueness of $\mathrm{SO}(3, n)$-invariant two-forms for $n \neq 1$**: any skew-symmetric
bilinear form on `PeriodModelTangent n` invariant under the $+90^\circ$ $\mathrm{SO}(2)$ rotation
$(u, v) \mapsto (v, -u)$, orientation-preserving spatial $180^\circ$ rotations in
$\mathrm{SO}^+(1, n)$ (negating two distinct spatial coordinates `k ≠ j`), and hyperbolic boosts in
$\mathrm{SO}^+(1, n)$ is a scalar multiple of `modelPeriodForm n`. -/
theorem periodTangentForm_unique_of_ne_one {n : ℕ} (hn : n ≠ 1)
    (α : LinearMap.BilinForm ℝ (PeriodModelTangent n))
    (hskew : ∀ p q, α p q = -α q p)
    (hrot : ∀ u₁ v₁ u₂ v₂, α (v₁, -u₁) (v₂, -u₂) = α (u₁, v₁) (u₂, v₂))
    (hrot2 : ∀ (k j : Fin n), k ≠ j → ∀ (u₁ v₁ u₂ v₂ : (Fin n → ℝ) × ℝ),
      let flip2 : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ :=
        fun w ↦ (fun i ↦ if i = k ∨ i = j then -w.1 i else w.1 i, w.2)
      α (flip2 u₁, flip2 v₁) (flip2 u₂, flip2 v₂) = α (u₁, v₁) (u₂, v₂))
    (hboost : ∀ (k : Fin n) (t : ℝ) (u₁ v₁ u₂ v₂ : (Fin n → ℝ) × ℝ),
      let boost : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ :=
        fun w ↦
          (fun i ↦ if i = k then Real.cosh t * w.1 k + Real.sinh t * w.2 else w.1 i,
           Real.sinh t * w.1 k + Real.cosh t * w.2)
      α (boost u₁, boost v₁) (boost u₂, boost v₂) = α (u₁, v₁) (u₂, v₂)) :
    ∃ c : ℝ, α = c • modelPeriodForm n := by
  let S : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    α.comp (LinearMap.inr ℝ _ _) (LinearMap.inl ℝ _ _)
  have hS_symm : ∀ u v, S u v = S v u := fun u v ↦ by
    change α (0, u) (v, 0) = α (0, v) (u, 0)
    rw [← hrot (0 : (Fin n → ℝ) × ℝ) u v 0, neg_zero, hskew,
      show ((0 : (Fin n → ℝ) × ℝ), -v) = -(0, v) by simp, map_neg, LinearMap.neg_apply, neg_neg]
  have huu : ∀ x y : (Fin n → ℝ) × ℝ, α (x, 0) (y, 0) = 0 := by
    let A : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
      α.comp (LinearMap.inl ℝ _ _) (LinearMap.inl ℝ _ _)
    have hA_skew : ∀ x y, A x y = -A y x := fun x y ↦ hskew (x, 0) (y, 0)
    obtain ⟨hA_ts, hA_ss0⟩ := bilin_model_vanish_of_inv hn A
      (fun k j hkj x y ↦ by
        have h := hrot2 k j hkj x 0 y 0
        change α (modelFlip2 k j x, modelFlip2 k j 0) (modelFlip2 k j y, modelFlip2 k j 0) = _ at h
        rwa [modelFlip2_zero] at h)
      (fun k x y ↦ by
        have h := hboost k 1 x 0 y 0
        change α (modelBoost k 1 x, modelBoost k 1 0) (modelBoost k 1 y, modelBoost k 1 0) = _ at h
        rwa [modelBoost_zero] at h)
    have hA_st (k : Fin n) : A (Pi.single k 1, 0) (0, 1) = 0 := by rw [hA_skew, hA_ts k, neg_zero]
    have hA_ss (i j : Fin n) : A (Pi.single i 1, 0) (Pi.single j 1, 0) = 0 :=
      if hij : i = j then by subst hij; linarith [hA_skew (Pi.single i 1, 0) (Pi.single i 1, 0)]
      else hA_ss0 i j hij
    intro x y; change A x y = 0; rw [bilin_model_apply A x y]
    simp [hA_ts, hA_st, hA_ss, show A (0, 1) (0, 1) = 0 by linarith [hA_skew (0, 1) (0, 1)]]
  have hα_decomp (u₁ v₁ u₂ v₂) : α (u₁, v₁) (u₂, v₂) = S v₁ u₂ - S u₁ v₂ := by
    have hvv : α (0, v₁) (0, v₂) = 0 := by simpa [huu v₁ v₂] using (hrot 0 v₁ 0 v₂).symm
    calc α (u₁, v₁) (u₂, v₂)
        = α ((u₁, 0) + (0, v₁)) ((u₂, 0) + (0, v₂)) := by congr 1 <;> ext <;> simp
      _ = α (u₁, 0) (u₂, 0) + α (0, v₁) (u₂, 0) + (α (u₁, 0) (0, v₂) + α (0, v₁) (0, v₂)) := by
          simp only [map_add, LinearMap.add_apply]
      _ = S v₁ u₂ - S u₁ v₂ := by
          rw [huu u₁ u₂, hvv, hskew (u₁, 0) (0, v₂)]
          change 0 + S v₁ u₂ + (-S v₂ u₁ + 0) = S v₁ u₂ - S u₁ v₂; rw [hS_symm v₂ u₁]; ring
  let c : ℝ := S (0, 1) (0, 1)
  obtain ⟨hS_ts, hS_ss⟩ := bilin_model_vanish_of_inv hn S
    (fun k j hkj u v ↦ by
      have h := hrot2 k j hkj 0 u v 0
      change α (modelFlip2 k j 0, modelFlip2 k j u) (modelFlip2 k j v, modelFlip2 k j 0) = _ at h
      rwa [modelFlip2_zero] at h)
    (fun k u v ↦ by
      have h := hboost k 1 0 u v 0
      change α (modelBoost k 1 0, modelBoost k 1 u) (modelBoost k 1 v, modelBoost k 1 0) = _ at h
      rwa [modelBoost_zero] at h)
  have hS_st (k : Fin n) : S (Pi.single k 1, 0) (0, 1) = 0 := by rw [hS_symm, hS_ts k]
  have hS_diag (k : Fin n) : S (Pi.single k 1, 0) (Pi.single k 1, 0) = -c := by
    have hboostt : modelBoost k 1 (0, 1) =
        Real.sinh 1 • (Pi.single k 1, (0 : ℝ)) + Real.cosh 1 • (0, (1 : ℝ)) :=
      Prod.ext (funext fun i ↦ by by_cases hik : i = k <;> simp [modelBoost, hik])
        (by simp [modelBoost])
    have h1 := hboost k 1 0 (0, 1) (0, 1) 0
    change α (modelBoost k 1 0, modelBoost k 1 (0, 1))
      (modelBoost k 1 (0, 1), modelBoost k 1 0) = c at h1
    rw [modelBoost_zero, hboostt] at h1
    change S (Real.sinh 1 • (Pi.single k 1, 0) + Real.cosh 1 • (0, 1))
      (Real.sinh 1 • (Pi.single k 1, 0) + Real.cosh 1 • (0, 1)) = c at h1
    simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hS_ts k, hS_st k, mul_zero, add_zero, zero_add] at h1
    have hcs := Real.cosh_sq_sub_sinh_sq 1; rw [sq, sq] at hcs
    rw [show S (0, 1) (0, 1) = c from rfl] at h1
    have hprod : Real.sinh 1 * Real.sinh 1 * (S (Pi.single k 1, 0) (Pi.single k 1, 0) + c) = 0 := by
      linear_combination h1 - c * hcs
    linarith [(mul_eq_zero.mp hprod).resolve_left (mul_ne_zero sinh_one_ne_zero sinh_one_ne_zero)]
  have hS_formula (u v : (Fin n → ℝ) × ℝ) :
      S u v = c * (u.2 * v.2 - ∑ i : Fin n, u.1 i * v.1 i) := by
    rw [bilin_model_apply S u v]
    simp only [hS_ts, hS_st, mul_zero, Finset.sum_const_zero, add_zero]
    have hdiag (i : Fin n) :
        (∑ j : Fin n, v.1 j * S (Pi.single i 1, 0) (Pi.single j 1, 0)) = v.1 i * (-c) := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hS_ss i j hji.symm, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hS_diag i]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hdiag i]]
    change (∑ i : Fin n, u.1 i * (v.1 i * -c)) + u.2 * (v.2 * c) = _
    simp only [mul_neg, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul]; ring
  refine ⟨c, DFunLike.ext _ _ fun ⟨u₁, v₁⟩ ↦ DFunLike.ext _ _ fun ⟨u₂, v₂⟩ ↦ ?_⟩
  rw [hα_decomp, hS_formula v₁ u₂, hS_formula u₁ v₂]
  simp only [LinearMap.smul_apply, modelPeriodForm, LinearMap.mk₂_apply, smul_eq_mul]; ring

/-- `signatureThreeOneExtraForm` is skew-symmetric. -/
theorem signatureThreeOneExtraForm_skew (p q : PeriodModelTangent 1) :
    signatureThreeOneExtraForm p q = -signatureThreeOneExtraForm q p := by
  dsimp only [signatureThreeOneExtraForm, LinearMap.mk₂_apply]; ring

/-- `signatureThreeOneExtraForm` is invariant under the $+90^\circ$ $\mathrm{SO}(2)$ rotation
$(u, v) \mapsto (v, -u)$. -/
theorem signatureThreeOneExtraForm_rot (u₁ v₁ u₂ v₂ : (Fin 1 → ℝ) × ℝ) :
    signatureThreeOneExtraForm (v₁, -u₁) (v₂, -u₂) =
      signatureThreeOneExtraForm (u₁, v₁) (u₂, v₂) := by
  dsimp only [signatureThreeOneExtraForm, LinearMap.mk₂_apply, Prod.fst_neg, Prod.snd_neg,
    Pi.neg_apply]; ring

/-- `signatureThreeOneExtraForm` is invariant under every $\mathrm{SO}^+(1, 1)$ hyperbolic boost. -/
theorem signatureThreeOneExtraForm_boost (t : ℝ) (u₁ v₁ u₂ v₂ : (Fin 1 → ℝ) × ℝ) :
    let boost : (Fin 1 → ℝ) × ℝ → (Fin 1 → ℝ) × ℝ :=
      fun w ↦
        (fun _ ↦ Real.cosh t * w.1 0 + Real.sinh t * w.2,
         Real.sinh t * w.1 0 + Real.cosh t * w.2)
    signatureThreeOneExtraForm (boost u₁, boost v₁) (boost u₂, boost v₂) =
      signatureThreeOneExtraForm (u₁, v₁) (u₂, v₂) := by
  dsimp only [signatureThreeOneExtraForm, LinearMap.mk₂_apply]
  rw [← one_mul ((u₁.1 0 * u₂.2 - u₁.2 * u₂.1 0) + (v₁.1 0 * v₂.2 - v₁.2 * v₂.1 0)),
    ← Real.cosh_sq_sub_sinh_sq t]; ring

/-- **Failure of uniqueness in signature `(3, 1)`**: `signatureThreeOneExtraForm` is not a
scalar multiple of `modelPeriodForm 1`. -/
theorem signatureThreeOneExtraForm_not_multiple_of_modelPeriodForm (c : ℝ) :
    signatureThreeOneExtraForm ≠ c • modelPeriodForm 1 := by
  intro h
  have heval := LinearMap.congr_fun (LinearMap.congr_fun h ((fun _ ↦ 1, 0), 0)) ((0, 1), 0)
  simp only [LinearMap.smul_apply, signatureThreeOneExtraForm, modelPeriodForm,
    LinearMap.mk₂_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, smul_eq_mul] at heval
  linarith

end InvariantTwoFormsClassification

section CauchyDivisorsAndPeriodDimension

/-- **Cauchy divisor** $\mathrm{Cau}_v = \mathrm{Gr}_{++}(v^\perp) \hookrightarrow
\mathrm{Gr}_{++}(\mathbb{R}^{n, 3})$ associated to a positive vector $v \in \mathbb{R}^{n, 3}$. -/
@[expose] def cauchyDivisor {n : ℕ} (v : (Fin n → ℝ) × (Fin 3 → ℝ)) :
    OrientedPositiveGrassmannian
        ((indefiniteForm 3 n).restrict (orthSubmodule (indefiniteForm 3 n) v)) ↪
      OrientedPositiveGrassmannian (indefiniteForm 3 n) :=
  orthSlice (indefiniteForm 3 n) v

/-- Through every point $P = (W, o) \in \mathrm{Gr}_{++}(\mathbb{R}^{n, 3})$, there exists a
strictly positive vector $v \in W^\perp$ (`0 < indefiniteForm 3 n v v`), so $P$ lies on the
Cauchy divisor $\mathrm{Cau}_v$. -/
theorem exists_positive_orth_vector {n : ℕ}
    (P : OrientedPositiveGrassmannian (indefiniteForm 3 n)) :
    ∃ v : (Fin n → ℝ) × (Fin 3 → ℝ),
      0 < indefiniteForm 3 n v v ∧ P ∈ Set.range (cauchyDivisor v) := by
  have hfin : Module.finrank ℝ ((Fin n → ℝ) × (Fin 3 → ℝ)) = n + 3 := by simp [Module.finrank_prod]
  have hsum := (indefiniteForm 3 n).finrank_add_finrank_orthogonal
    (isSymm_indefiniteForm 3 n).isRefl P.subspace
  have htop : P.subspace ⊓ (indefiniteForm 3 n).orthogonal ⊤ = ⊥ :=
    eq_bot_iff.mpr fun x ⟨_, hx⟩ ↦ (nondegenerate_indefiniteForm 3 n).2 x fun y ↦ hx y trivial
  rw [htop, finrank_bot, add_zero, P.isPositive.finrank_eq_two, hfin] at hsum
  have h3 := isPositiveThreePlane_posThreeSubspace n
  have hinf_ne_bot : (indefiniteForm 3 n).orthogonal P.subspace ⊓ posThreeSubspace n ≠ ⊥ := by
    intro hbot
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      ((indefiniteForm 3 n).orthogonal P.subspace) (posThreeSubspace n)
    have hle :=
      Submodule.finrank_le ((indefiniteForm 3 n).orthogonal P.subspace ⊔ posThreeSubspace n)
    rw [hbot, finrank_bot, add_zero, h3.1] at hsup; rw [hfin] at hle; omega
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
  obtain ⟨hzO, hzP⟩ := Submodule.mem_inf.mp hz_mem
  exact ⟨z, h3.2 z hzP hz_ne, (mem_range_orthSlice_iff).mpr fun w hwW ↦
    ((isSymm_indefiniteForm 3 n).eq _ _).trans (hzO w hwW)⟩

/-- **Complex dimension bound $\dim_{\mathbb{C}} X \le 1$**: `q = 1` specialization of
`SiegelGeometry.finrank_le_of_compact_immersion_with_bounded_slice` for a nonempty compact complex
manifold `X` immersed into a finite-dimensional complex manifold carrying a `C²` real function whose
Levi form is positive definite on a complex hypersurface at every image point. -/
theorem finrank_le_one_of_compact_in_periodGrassmannian
    {E F Per X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Per] [ChartedSpace F Per]
    [TopologicalSpace X] [ChartedSpace E X]
    [CompactSpace X] [Nonempty X]
    {u : Per → ℝ} {i : X → Per}
    (hpos : ∀ x : X, TauCeti.IsManifoldStronglyPseudoconvexAt F 1 u (i x))
    (hu : ∀ x : X, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 u (i x))
    (hi : Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, F) 2 i) :
    Module.finrank ℂ E ≤ 1 :=
  SiegelGeometry.finrank_le_of_compact_immersion_with_bounded_slice hpos hu hi

end CauchyDivisorsAndPeriodDimension

end PaperLib.PseudoEuclidean
