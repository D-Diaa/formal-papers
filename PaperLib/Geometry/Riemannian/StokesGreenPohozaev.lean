/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import PaperLib.Geometry.Riemannian.BoundaryDivergence
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import PaperLib.Geometry.Riemannian.PohozaevSchoen.Global
public import PaperLib.Geometry.Riemannian.ManifoldBoundaryMetrics
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Boundary.Integration
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
public import TauCeti.Geometry.Manifold.Riemannian.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence

import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Flux Forms, Stokes Divergence, Green Identities, and the Rellich–Pohozaev Identity

Flux calculus, Stokes divergence theorem, Green's identities, and the Rellich–Pohozaev identity on
smooth Riemannian manifolds (with and without boundary) under standard Lean axioms:

* **Flux & Stokes (`\label{prop:sgp-flux-stokes}`, `\label{prop:sgp-volume-bochner}`,
  `\label{thm:sgp-stokes-divergence}`)**: `fluxForm`, `mextDeriv_fluxForm`,
  `boundaryRestriction_fluxForm`, `integralTopForm_smul_riemannianVolumeForm`, and
  `integral_divergence_eq_boundary_of_stokes`.
* **Green (`\label{thm:sgp-green-identities}`)**: `laplaceBeltrami_mul`, Green's first and second
  identities (with boundary and boundaryless), and harmonic Dirichlet/Neumann rigidity.
* **Rellich–Pohozaev (`\label{thm:sgp-rellich-pohozaev}`)**: `rellichPohozaevField`, pointwise
  divergence and conformal Killing identities, and boundary / constant-Dirichlet integral
  identities.
* **Ball torsion witness (`\label{ex:sgp-ball-torsion-witness}`)**: `flatClosedBallTorsion`
  verifying Green I, Rellich–Pohozaev, and `(n + 1) vol(B) = vol(∂B)` on `FlatClosedBall n`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Flux form, exterior derivative, and boundary pullback -/

section FluxForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {m : ℕ}

section FluxFormDefs

variable [IsManifold I 1 M]

/-- The **Riemannian flux `m`-form** `ι_X dV_g` associated to `o` and `X`. -/
def fluxForm (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : (x : M) → TangentSpace I x) : RoughForm I M ℝ m :=
  (riemannianVolumeForm o).interior X

/-- Definitional unfolding of `fluxForm`. -/
theorem fluxForm_def (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : (x : M) → TangentSpace I x) :
    fluxForm o X = (riemannianVolumeForm o).interior X := by rfl

/-- Pointwise evaluation of `fluxForm` inserts `X x` into the first slot of `dV_g`. -/
@[simp]
theorem fluxForm_apply (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : (x : M) → TangentSpace I x) (x : M) (v : Fin m → TangentSpace I x) :
    fluxForm o X x v =
      (let := o.fact_finrank_tangentSpace x
       (TauCeti.Manifold.Orientation.orientationAt o x).volumeForm (Matrix.vecCons (X x) v)) := by
  simp [fluxForm]

end FluxFormDefs

/-- If `X` is `C^k` on a `C^(k + 1)` manifold with a `C^k` metric, `fluxForm o X` is `C^k`. -/
theorem isSmoothForm_fluxForm {k : ℕ∞ω} [IsManifold I (k + 1) M] :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := k + 1) le_add_self
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)] →
    ∀ (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
      {X : (x : M) → TangentSpace I x},
      ContMDiff I I.tangent k (T% X) →
      IsSmoothForm I k (fluxForm o X) := by
  intro _ _ o X hX
  exact (isSmoothForm_riemannianVolumeForm (n := k) o).interior hX

/-- Exterior derivative of the flux form: `d(ι_X dV_g) = (div X) dV_g`. -/
theorem mextDeriv_fluxForm [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    {X : (x : M) → TangentSpace I x}
    (hX : MDifferentiable I I.tangent (T% X)) :
    TauCeti.mextDeriv (fluxForm o X) =
      fun x ↦ divergence I X x • riemannianVolumeForm o x :=
  mextDeriv_interior_riemannianVolumeForm o hX

end FluxForm

section BoundaryFluxForm

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **Boundary restriction of the flux form**: `ι^* (ι_X dV_g) = ⟪X, ν⟫ dV_{∂M}` for all
`n ≥ 0` (including `0`-dimensional boundaries). -/
theorem boundaryRestriction_fluxForm
    (o : TauCeti.Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))
    (X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) :
    boundaryRestriction (fluxForm o X) =
      fun y ↦ inner ℝ (X y.1) (unitOutwardNormal y.2) •
        riemannianVolumeForm (boundaryOrientation o) y := by
  classical
  funext y
  let dι : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y.1 :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) y
  let ν : TangentSpace (𝓡∂ (n + 1)) y.1 := unitOutwardNormal y.2
  obtain ⟨w, hw⟩ := (tangentSpace_boundary_orthogonal_decomp y.2 (X y.1)).2.1
  let η : TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ :=
    ((riemannianVolumeForm o y.1).curryLeft ν).compContinuousLinearMap dι
  have hkill : (riemannianVolumeForm o y.1).compContinuousLinearMap dι = 0 := by
    refine ContinuousAlternatingMap.eq_zero_of_finrank_lt _ ?_
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, Fintype.card_fin]
    exact Nat.lt_succ_self n
  have hη_eval (v : Fin n → TangentSpace (𝓡 n) y) :
      boundaryRestriction (fluxForm o X) y v = inner ℝ (X y.1) ν * η v := by
    rw [boundaryRestriction_apply, fluxForm_def, RoughForm.interior_apply]
    have hw' : dι w = X y.1 - inner ℝ (X y.1) ν • ν := hw
    have hx : X y.1 = dι w + inner ℝ (X y.1) ν • ν := by rw [hw']; abel
    have hfirst :
        (riemannianVolumeForm o y.1) (Matrix.vecCons (dι w) (fun i ↦ dι (v i))) = 0 := by
      rw [show Matrix.vecCons (dι w) (fun i ↦ dι (v i)) = dι ∘ Matrix.vecCons w v from
        funext fun i ↦ by cases i using Fin.cases <;> rfl]
      change ((riemannianVolumeForm o y.1).compContinuousLinearMap dι) (Matrix.vecCons w v) = 0
      rw [hkill]; rfl
    have hsmul : (riemannianVolumeForm o y.1)
        (Matrix.vecCons (inner ℝ (X y.1) ν • ν) (fun i ↦ dι (v i))) =
        inner ℝ (X y.1) ν * η v := by
      have h1 := (riemannianVolumeForm o y.1).toAlternatingMap.map_vecCons_smul
        (fun i ↦ dι (v i)) (inner ℝ (X y.1) ν) ν
      change (riemannianVolumeForm o y.1)
        (Matrix.vecCons (inner ℝ (X y.1) ν • ν) (fun i ↦ dι (v i))) =
        inner ℝ (X y.1) ν • η v at h1
      rwa [smul_eq_mul] at h1
    have hadd : (riemannianVolumeForm o y.1) (Matrix.vecCons (X y.1) (fun i ↦ dι (v i))) =
        (riemannianVolumeForm o y.1) (Matrix.vecCons (dι w) (fun i ↦ dι (v i))) +
        (riemannianVolumeForm o y.1)
          (Matrix.vecCons (inner ℝ (X y.1) ν • ν) (fun i ↦ dι (v i))) := by
      conv_lhs => rw [hx]
      exact (riemannianVolumeForm o y.1).toAlternatingMap.map_vecCons_add
        (fun i ↦ dι (v i)) (dι w) (inner ℝ (X y.1) ν • ν)
    rw [hadd, hfirst, zero_add, hsmul]
  have hη_eq : η = riemannianVolumeForm (boundaryOrientation o) y := by
    let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) y) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y)).reindex
        (finCongr (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]))
    let f' : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) y.1 := Fin.cons ν (fun i ↦ dι (b i))
    have hon : Orthonormal ℝ f' := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · cases i using Fin.cases with
        | zero => exact norm_unitOutwardNormal y.2
        | succ k =>
          simp only [f', Fin.cons_succ]
          rw [norm_eq_sqrt_real_inner, ← inner_tangentSpace_boundary y (b k) (b k),
            ← norm_eq_sqrt_real_inner]
          exact b.orthonormal.1 k
      · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [f', Fin.cons_zero,
          Fin.cons_succ]
        · exact (hij rfl).elim
        · exact inner_unitOutwardNormal_boundaryTangent y.2 _
        · rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 _
        · rw [← inner_tangentSpace_boundary y]
          exact b.orthonormal.2 fun h ↦ hij (congrArg Fin.succ h)
    let b' : OrthonormalBasis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) y.1) :=
      (basisOfOrthonormalOfCardEqFinrank hon (by rw [Fintype.card_fin,
        TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin])).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hb'_coe : ⇑b'.toBasis = Fin.cons ν (fun i ↦ dι (b.toBasis i)) := by
      funext i; dsimp only [b']
      rw [OrthonormalBasis.coe_toBasis, Module.Basis.coe_toOrthonormalBasis,
        coe_basisOfOrthonormalOfCardEqFinrank]; rfl
    have hspec := boundaryOrientation_spec o y (isOutwardPointing_unitOutwardNormal y.2)
      b.toBasis b'.toBasis hb'_coe
    have hη_val : η b = riemannianVolumeForm o y.1 b' := by
      change (riemannianVolumeForm o y.1) (Matrix.vecCons ν (fun i ↦ dι (b i))) = _
      congr 1; funext i; cases i using Fin.cases with
      | zero => exact (hb'_coe ▸ rfl : ν = b'.toBasis 0)
      | succ k => exact (congrFun hb'_coe k.succ).symm
    by_cases hb : b.toBasis.orientation = (boundaryOrientation o).orientationAt y
    · exact eq_riemannianVolumeForm_of_apply_orthonormal (boundaryOrientation o) y η b hb
        (hη_val.trans (riemannianVolumeForm_apply_orthonormal o y.1 b' (hspec.mp hb)))
    · have hb' : b'.toBasis.orientation ≠ o.orientationAt y.1 := fun h ↦ hb (hspec.mpr h)
      have hη_neg : η b.toBasis = -1 :=
        hη_val.trans (riemannianVolumeForm_apply_orthonormal_of_opposite o y.1 b' hb')
      have hvol_neg : riemannianVolumeForm (boundaryOrientation o) y b.toBasis = -1 :=
        riemannianVolumeForm_apply_orthonormal_of_opposite (boundaryOrientation o) y b hb
      ext v
      rw [η.apply_eq_det_mul b.toBasis v,
        (riemannianVolumeForm (boundaryOrientation o) y).apply_eq_det_mul b.toBasis v,
        hη_neg, hvol_neg]
  ext v; rw [hη_eval v, hη_eq, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

end BoundaryFluxForm

/-! ### 2. Oriented volume-form integral equals Riemannian volume Bochner integral -/

section VolumeBochnerBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {m : ℕ}

/-- On a compact oriented `C¹` Riemannian manifold of positive dimension, the oriented integral
of `f • dV_g` equals the Bochner integral of `f` against `riemannianVolume I M`. -/
theorem integralTopForm_smul_riemannianVolumeForm [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) {f : M → ℝ} (hf : Continuous f) :
    integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) =
      ∫ x, f x ∂riemannianVolume I M := by
  classical
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  let b : Module.Basis (Fin m) ℝ E :=
    (Module.finBasis ℝ E).reindex (finCongr (by simpa using o.card_eq.symm))
  obtain ⟨l, rfl⟩ := o.exists_lift
  set o' := TauCeti.Manifold.Orientation.mk l
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa only [zero_add] using ‹IsManifold I 1 M›
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  have hphi_int : IntegrableTopForm (fun x ↦ f x • riemannianVolumeForm o' x) :=
    ((isSmoothForm_riemannianVolumeForm (n := 0) o').fun_smul
      (contMDiff_zero_iff.mpr hf)).integrableTopForm (HasCompactSupport.of_compactSpace _) b
  obtain ⟨n, α, s, hs_cm, hs_sub, hs_disj, hs_univ, htop⟩ :=
    exists_chart_partition_integralTopForm l b
  rw [htop _ hphi_int, Finset.mul_sum]
  have hs_img (i : Fin n) : MeasurableSet (extChartAt I (α i) '' s i) := by
    simpa only [Set.inter_eq_right.mpr (hs_sub i)] using
      (isChartMeasurable_iff (I := I) (s i)).mp (hs_cm i) (α i)
  have hs_meas (i : Fin n) : MeasurableSet (s i) := by
    rw [show s i = Subtype.val '' ((fun p : (extChartAt I (α i)).source ↦
        extChartAt I (α i) p.1) ⁻¹' (extChartAt I (α i) '' s i)) from by
      ext x; refine ⟨fun hx ↦ ⟨⟨x, hs_sub i hx⟩, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨⟨x, hxs⟩, ⟨x', hx', hxx'⟩, rfl⟩
      exact (extChartAt I (α i)).injOn hxs (hs_sub i hx') hxx'.symm ▸ hx']
    exact (isOpen_extChartAt_source (I := I) (α i)).isOpenEmbedding_subtypeVal.measurableEmbedding
      |>.measurableSet_image.mpr
        ((continuousOn_extChartAt (I := I) (α i)).domRestrict.measurable (hs_img i))
  rw [show ∫ x, f x ∂riemannianVolume I M = ∑ i : Fin n, ∫ x in s i, f x ∂riemannianVolume I M
      from by
    rw [← setIntegral_univ, ← hs_univ, ← Set.biUnion_univ (s := s), ← Finset.coe_univ]
    exact integral_biUnion_finset Finset.univ (fun i _ ↦ hs_meas i) (fun _ _ _ _ h ↦ hs_disj h)
      (fun _ _ ↦ (hf.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_riemannianVolume_of_subset
      (show s i ⊆ (chartAt H (α i)).source by simpa only [extChartAt_source] using hs_sub i)
      (hs_meas i) f,
    ← integral_const_mul, show (Module.finBasis ℝ E).addHaar = b.addHaar by simp [b]]
  refine setIntegral_congr_fun (hs_img i) fun y hyA ↦ ?_
  have hy : y ∈ (extChartAt I (α i)).target :=
    ((image_mono (hs_sub i)).trans (extChartAt I (α i)).image_source_eq_target.subset) hyA
  set x : M := (extChartAt I (α i)).symm y
  have hx : x ∈ (extChartAt I (α i)).source := (extChartAt I (α i)).map_target hy
  have hxy : extChartAt I (α i) x = y := (extChartAt I (α i)).right_inv hy
  have hxb : x ∈ (trivializationAt E (TangentSpace I) (α i)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  rw [show RoughForm.signedInChartAt (I := I) (fun z ↦ f z • riemannianVolumeForm o' z)
      b (α i) (fun z ↦ l.signAt (α i) z) y = f x * (riemannianVolumeForm o').signedInChartAt b
        (α i) (fun z ↦ l.signAt (α i) z) y from by
      simp only [RoughForm.signedInChartAt_apply, dite_eq_left hy,
        RoughForm.inChartAt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, x]; ring,
    smul_eq_mul]
  suffices hvol : (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
      (riemannianVolumeForm o').signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) y =
      chartVolumeDensity (I := I) (α i) x by linear_combination f x * hvol
  let o_x := o'.orientationAt x
  let hfact_dim := o'.fact_finrank_tangentSpace x
  let e_pos := o_x.finOrthonormalBasis (Nat.pos_of_ne_zero (NeZero.ne m)) hfact_dim.out
  have he_pos : e_pos.toBasis.orientation = o_x :=
    _root_.Orientation.finOrthonormalBasis_orientation _ _ _
  have hgt : 0 < (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
      (riemannianVolumeForm o').signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) y := by
    have hαx : x ∈ (chartAt H (α i)).source := by rwa [extChartAt_source] at hx
    let D := fderivWithin ℝ (extChartAt I x ∘ (extChartAt I (α i)).symm) (range I)
      (extChartAt I (α i) x)
    have hD : 0 < (l.signAt (α i) x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det := by
      rw [l.signAt_of_mem hαx, l.signAt_of_mem (mem_chart_source H x)]
      exact l.compatible (α i) x x hαx (mem_chart_source H x)
    have hcoef := (riemannianVolumeForm o').inChartAt_apply_basis_eq_det_mul b
      ((extChartAt I (α i)).map_source hx) (x := x)
      (by rw [(extChartAt I (α i)).left_inv hx]; exact mem_extChartAt_source x)
    rw [(extChartAt I (α i)).left_inv hx,
      RoughForm.inChartAt_chart_apply _ x (mem_extChartAt_source x)] at hcoef
    simp only [tangentCoordChange_self (mem_extChartAt_source x)] at hcoef
    have key : (_root_.Orientation.signBasis (l.orientationAt x) b : ℝ) *
        riemannianVolumeForm o' x b =
        |e_pos.toBasis.det b| * riemannianVolumeForm o' x e_pos := by
      have h := (riemannianVolumeForm o' x).toAlternatingMap.signBasis_mul_apply_eq_abs_det_mul
        e_pos.toBasis b
      rwa [show e_pos.toBasis.orientation = l.orientationAt x by
        simpa [o_x, o', TauCeti.Manifold.Orientation.orientationAt_mk] using he_pos] at h
    rw [l.signBasis_orientationAt b x, Units.val_mul, Int.cast_mul,
      riemannianVolumeForm_apply_orthonormal _ x e_pos he_pos, mul_one] at key
    have hsq : (l.signAt x x : ℝ) * l.signAt x x = 1 := by
      exact_mod_cast Int.isUnit_mul_self (l.signAt x x).isUnit
    rw [← hxy, RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hx, hcoef,
      show (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
          ((l.signAt (α i) x : ℝ) * (D.toLinearMap.det * riemannianVolumeForm o' x b)) =
          ((l.signAt (α i) x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det) *
            |e_pos.toBasis.det b| from by
        rw [← key]; linear_combination -((l.signAt (α i) x : ℝ) * D.toLinearMap.det *
          (_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
          riemannianVolumeForm o' x b) * hsq]
    exact mul_pos hD (abs_pos.mpr (e_pos.toBasis.isUnit_det b).ne_zero)
  have habs : |(_root_.Orientation.signBasis l.modelOrientation b : ℝ) *
      (riemannianVolumeForm o').signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) y| =
      chartVolumeDensity (I := I) (α i) x := by
    have hu (u : ℤˣ) : |(u : ℝ)| = 1 := by rcases Int.units_eq_one_or u with h | h <;> simp [h]
    rw [abs_mul, hu, one_mul, RoughForm.signedInChartAt_apply, dite_eq_left hy,
      abs_mul, hu, one_mul, show (riemannianVolumeForm o').inChartAt (α i) y b =
        riemannianVolumeForm o' x ((trivializationAt E (TangentSpace I) (α i)).basisAt b hxb)
        from by
      rw [RoughForm.inChartAt_apply]; congr 1; funext j
      have hαx : x ∈ (chartAt H (α i)).source := by rwa [extChartAt_source] at hx
      rw [← hxy, (extChartAt I (α i)).left_inv hx, ← TangentBundle.symmL_trivializationAt hαx,
        Trivialization.basisAt, Module.Basis.map_apply]
      exact (trivializationAt E (TangentSpace I) (α i)).symmL_apply hxb (b j),
      riemannianVolumeForm_apply, chartVolumeDensity_def, ← show
        (Matrix.gram ℝ ((trivializationAt E (TangentSpace I) (α i)).basisAt b hxb)).det =
          (Riemannian.Tensor.chartGramMatrix (I := I) (α i) x).det by
        rw [Riemannian.Tensor.gram_basisAt_finBasis_reindex, Matrix.det_submatrix_equiv_self]]
    exact _root_.Orientation.abs_volumeForm_apply_eq_sqrt_det_gram _ _
  rw [← abs_of_pos hgt, habs]

end VolumeBochnerBridge

/-! ### 3. Stokes Divergence Theorem on oriented manifolds with boundary -/

section StokesDivergence

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **Stokes Divergence Theorem** on a compact oriented smooth `(n + 1)`-dimensional Riemannian
manifold with boundary (`n ≥ 1`): `∫_M div X dV_g = ∫_{∂M} ⟪X, ν⟫ dV_{∂M}`. -/
theorem integral_divergence_eq_boundary_of_stokes
    (o : TauCeti.Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))
    {X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X)) :
    ∫ x, divergence (𝓡∂ (n + 1)) X x ∂riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ y : (𝓡∂ (n + 1)).boundary M, inner ℝ (X y.1) (unitOutwardNormal y.2)
        ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hstokes := TauCeti.integralTopForm_mextDeriv o (isSmoothForm_fluxForm o hX)
    (isClosed_tsupport (α := (EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin _]→L[ℝ] ℝ)
      (fluxForm o X)).isCompact
  rw [mextDeriv_fluxForm o (hX.mdifferentiable one_ne_zero),
    boundaryRestriction_fluxForm o X] at hstokes
  rw [← integralTopForm_smul_riemannianVolumeForm o (contMDiff_divergence (I := 𝓡∂ (n + 1))
      (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num) (by simpa using hX)).continuous,
    ← integralTopForm_smul_riemannianVolumeForm (boundaryOrientation o)
      (continuous_inner_unitOutwardNormal (hX.of_le bot_le))]
  exact hstokes

end StokesDivergence

/-! ### 4. Laplacian product rule and Green's first and second identities -/

section LaplacianAndGreen

/-- **Product rule for the Laplace–Beltrami operator**:
`Δ(u * v) = u Δv + v Δu + 2 ⟪∇u, ∇v⟫`. -/
theorem laplaceBeltrami_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) (x : M) :
    laplaceBeltrami I (u * v) x =
      u x * laplaceBeltrami I v x + v x * laplaceBeltrami I u x +
        2 * inner ℝ (mgradient I u x) (mgradient I v x) := by
  rw [TauCeti.Manifold.laplaceBeltrami_mul I hu hv x]; ring

section BoundaryGreen

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **Green's first identity with boundary**:
`∫_M u Δv dV = ∫_{∂M} u ⟪∇v, ν⟫ dσ - ∫_M ⟪∇u, ∇v⟫ dV`. -/
theorem green_first_identity_boundary {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, u x * laplaceBeltrami (𝓡∂ (n + 1)) v x ∂riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ y : (𝓡∂ (n + 1)).boundary M,
          u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)
          ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) -
        ∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x)
          ∂riemannianVolume (𝓡∂ (n + 1)) M :=
  integral_mul_laplaceBeltrami_eq_boundary_sub hu hv

/-- **Green's first identity with homogeneous Dirichlet boundary condition** (`u|_{∂M} = 0`). -/
theorem green_first_identity_boundary_dirichlet {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v)
    (hbd : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) :
    ∫ x, u x * laplaceBeltrami (𝓡∂ (n + 1)) v x ∂riemannianVolume (𝓡∂ (n + 1)) M =
      -∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x)
        ∂riemannianVolume (𝓡∂ (n + 1)) M := by
  have h0 : ∫ y : (𝓡∂ (n + 1)).boundary M,
        u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)
        ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) = 0 :=
    integral_eq_zero_of_ae
      (Eventually.of_forall fun y ↦ by simp only [hbd y.1 y.2, zero_mul]; rfl)
  simpa only [h0, zero_sub] using green_first_identity_boundary hu hv

/-- **Green's first identity with homogeneous Neumann boundary condition** (`⟪∇v, ν⟫ = 0`). -/
theorem green_first_identity_boundary_neumann {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v)
    (hneu : ∀ y : (𝓡∂ (n + 1)).boundary M,
      inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) = 0) :
    ∫ x, u x * laplaceBeltrami (𝓡∂ (n + 1)) v x ∂riemannianVolume (𝓡∂ (n + 1)) M =
      -∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x)
        ∂riemannianVolume (𝓡∂ (n + 1)) M := by
  have h0 : ∫ y : (𝓡∂ (n + 1)).boundary M,
        u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)
        ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by simp only [hneu y, mul_zero]; rfl)
  simpa only [h0, zero_sub] using green_first_identity_boundary hu hv

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
  (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- **Harmonic Dirichlet uniqueness**: a `C²` harmonic function on a compact connected manifold
with nonempty boundary that vanishes on `∂M` vanishes identically on `M`. -/
theorem harmonic_eq_zero_of_boundary_eq_zero [ConnectedSpace M]
    (hbd_ne : ((𝓡∂ (n + 1)).boundary M).Nonempty) {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u)
    (hΔ : ∀ x : M, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0)
    (hu0 : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) (x : M) : u x = 0 :=
  eq_of_laplaceBeltrami_eq_zero_of_boundary_eq_const hbd_ne hu hΔ hu0 x

/-- **Harmonic Neumann constancy**: a `C²` harmonic function on a compact connected manifold with
vanishing normal derivative `⟪∇u, ν⟫ = 0` on `∂M` is constant on `M`. -/
theorem harmonic_eq_const_of_neumann_zero [ConnectedSpace M] {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u)
    (hΔ : ∀ x : M, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0)
    (hneu : ∀ y : (𝓡∂ (n + 1)).boundary M,
      inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2) = 0) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  have h := green_first_identity_boundary_neumann (hu.of_le (by norm_num)) hu hneu
  simp only [hΔ, mul_zero, integral_zero, real_inner_self_eq_norm_sq] at h
  exact eq_const_of_integral_norm_sq_mgradient_eq_zero (hu.of_le (by norm_num))
    (neg_eq_zero.mp h.symm)

/-- **Green's second identity with boundary**:
`∫_M (u Δv - v Δu) dV = ∫_{∂M} (u ⟪∇v, ν⟫ - v ⟪∇u, ν⟫) dσ`. -/
theorem green_second_identity_boundary {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x - v x * laplaceBeltrami (𝓡∂ (n + 1)) u x)
        ∂riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ y : (𝓡∂ (n + 1)).boundary M,
        (u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) -
          v y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2))
        ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) :=
  integral_mul_laplaceBeltrami_sub_eq_boundary hu hv

end BoundaryGreen

section BoundarylessGreen

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **Green's first identity on a compact boundaryless manifold**:
`∫_M u Δv dV = -∫_M ⟪∇u, ∇v⟫ dV`. -/
theorem green_first_identity_boundaryless {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) :
    ∫ x, u x * laplaceBeltrami I v x ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I u x) (mgradient I v x) ∂riemannianVolume I M :=
  integral_mul_laplaceBeltrami hu (HasCompactSupport.of_compactSpace _) hv

/-- **Green's second identity on a compact boundaryless manifold**:
`∫_M u Δv dV = ∫_M (Δu) v dV`. -/
theorem green_second_identity_boundaryless {u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) :
    ∫ x, u x * laplaceBeltrami I v x ∂riemannianVolume I M =
      ∫ x, laplaceBeltrami I u x * v x ∂riemannianVolume I M :=
  integral_mul_laplaceBeltrami_right_eq_left hu (HasCompactSupport.of_compactSpace _) hv

end BoundarylessGreen

end LaplacianAndGreen

/-! ### 5. Rellich–Pohozaev field, divergence formula, and boundary integral identity -/

section RellichPohozaev

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **Rellich–Pohozaev stress–energy vector field** `P(u, Y) = du(Y) ∇u - (‖∇u‖² / 2) Y`. -/
def rellichPohozaevField (u : M → ℝ) (Y : (x : M) → TangentSpace I x) (x : M) :
    TangentSpace I x :=
  mvfderiv I u x (Y x) • mgradient I u x - (‖mgradient I u x‖ ^ 2 / 2) • Y x

/-- Definitional unfolding of `rellichPohozaevField`. -/
theorem rellichPohozaevField_def (u : M → ℝ) (Y : (x : M) → TangentSpace I x) (x : M) :
    rellichPohozaevField I u Y x =
      mvfderiv I u x (Y x) • mgradient I u x - (‖mgradient I u x‖ ^ 2 / 2) • Y x := by rfl

/-- Pointwise evaluation of `rellichPohozaevField`. -/
@[simp]
theorem rellichPohozaevField_apply (u : M → ℝ) (Y : (x : M) → TangentSpace I x) (x : M) :
    rellichPohozaevField I u Y x =
      mvfderiv I u x (Y x) • mgradient I u x - (‖mgradient I u x‖ ^ 2 / 2) • Y x := by rfl

end Pointwise

section DivergenceFormula

section DivergencePointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise Rellich–Pohozaev divergence formula**:
`div P(u, Y) = du(Y) Δu - (‖∇u‖² / 2) div Y + ⟪∇_{∇u} Y, ∇u⟫`. -/
theorem divergence_rellichPohozaevField {u : M → ℝ} {Y : (x : M) → TangentSpace I x} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (hY : MDiffAt (T% Y) x) :
    divergence I (rellichPohozaevField I u Y) x =
      mvfderiv I u x (Y x) * laplaceBeltrami I u x -
        (‖mgradient I u x‖ ^ 2 / 2) * divergence I Y x +
        inner ℝ (leviCivitaConnection I M Y x (mgradient I u x)) (mgradient I u x) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hG : MDiffAt (T% (mgradient I u)) x :=
    (contMDiffAt_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hu)).mdifferentiableAt (by simp)
  have hduY_eq : (fun y ↦ mvfderiv I u y (Y y)) = fun y ↦ inner ℝ (mgradient I u y) (Y y) :=
    funext fun y ↦ (inner_mgradient (Y y)).symm
  have hduY : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I u y (Y y)) x := by
    rw [hduY_eq]; exact mdifferentiableAt_inner hG hY
  have hGG : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y)) x :=
    mdifferentiableAt_inner hG hG
  have hnorm_eq : (fun y ↦ ‖mgradient I u y‖ ^ 2 / 2) =
      fun y ↦ (1 / 2 : ℝ) * inner ℝ (mgradient I u y) (mgradient I u y) := by
    funext y; rw [real_inner_self_eq_norm_sq]; ring
  have hnorm : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖mgradient I u y‖ ^ 2 / 2) x := by
    rw [hnorm_eq]; exact mdifferentiableAt_const.mul hGG
  let A : (y : M) → TangentSpace I y := (fun y ↦ mvfderiv I u y (Y y)) • mgradient I u
  let B : (y : M) → TangentSpace I y := (fun y ↦ ‖mgradient I u y‖ ^ 2 / 2) • Y
  rw [show rellichPohozaevField I u Y = A + ((-1 : ℝ) • B) from funext fun y ↦ by
      change rellichPohozaevField I u Y y =
        mvfderiv I u y (Y y) • mgradient I u y + (-1 : ℝ) • ((‖mgradient I u y‖ ^ 2 / 2) • Y y)
      rw [rellichPohozaevField_apply, neg_one_smul, sub_eq_add_neg],
    divergence_add I A ((-1 : ℝ) • B) x (hduY.smul_section hG)
      ((hnorm.smul_section hY).const_smul_section (-1)),
    divergence_smul I (-1 : ℝ) B x (hnorm.smul_section hY),
    divergence_smul_function I (fun y ↦ mvfderiv I u y (Y y)) (mgradient I u) x hduY hG,
    divergence_smul_function I (fun y ↦ ‖mgradient I u y‖ ^ 2 / 2) Y x hnorm hY]
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have hder1 : mvfderiv I (fun y ↦ mvfderiv I u y (Y y)) x (mgradient I u x) =
      hessian I u x (mgradient I u x) (Y x) +
        inner ℝ (leviCivitaConnection I M Y x (mgradient I u x)) (mgradient I u x) := by
    rw [hduY_eq, hcov.mvfderiv_inner_eq (mgradient I u) hG hY, hessian_def,
      real_inner_comm (mgradient I u x) (leviCivitaConnection I M Y x (mgradient I u x))]
  have hder2 : mvfderiv I (fun y ↦ ‖mgradient I u y‖ ^ 2 / 2) x (Y x) =
      hessian I u x (Y x) (mgradient I u x) := by
    have hmul_fn : (fun y ↦ (1 / 2 : ℝ) * inner ℝ (mgradient I u y) (mgradient I u y)) =
        (fun _ ↦ (1 / 2 : ℝ)) * fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y) := rfl
    have hm : mvfderiv I (fun y ↦ (1 / 2 : ℝ) * inner ℝ (mgradient I u y) (mgradient I u y))
        x (Y x) = (1 / 2 : ℝ) * mvfderiv I
          (fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y)) x (Y x) := by
      rw [hmul_fn]; simpa only [mvfderiv_const, add_apply, smul_apply, zero_apply, smul_zero,
        add_zero, smul_eq_mul] using DFunLike.congr_fun
        (mvfderiv_mul (mdifferentiableAt_const (c := (1 / 2 : ℝ))) hGG) (Y x)
    have hsym :=
      real_inner_comm (mgradient I u x) (leviCivitaConnection I M (mgradient I u) x (Y x))
    rw [hnorm_eq, hm, hcov.mvfderiv_inner_eq Y hG hG, hessian_def]; linarith
  rw [hder1, hder2, ← laplaceBeltrami_def, hessian_symm x hu (mgradient I u x) (Y x)]; ring

end DivergencePointwise

/-- **Conformal Killing Rellich–Pohozaev divergence formula**:
`div P(u, Y) = du(Y) Δu + (1 - dim E / 2) σ ‖∇u‖²`. -/
theorem divergence_rellichPohozaevField_of_isConformalKillingFieldWith
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [T2Space M] {σ : M → ℝ} {u : M → ℝ} {Y : (x : M) → TangentSpace I x} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x)
    (hY : IsConformalKillingFieldWith I σ Y) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp);
    divergence I (rellichPohozaevField I u Y) x =
      mvfderiv I u x (Y x) * laplaceBeltrami I u x +
        (1 - (Module.finrank ℝ E : ℝ) / 2) * σ x * ‖mgradient I u x‖ ^ 2 := by
  let hM2 : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hdiv := divergence_rellichPohozaevField (I := I) (M := M) hu
    (hY.contMDiff.mdifferentiable (by simp) x)
  have hself := hY.inner_covariantDerivative_self
    (isMetricCompatible_leviCivitaConnection (M := M) I)
    (torsion_leviCivitaConnection_eq_zero (M := M) I) x (mgradient I u x)
  have hdivY := hY.divergence_eq x
  simpa only [hself, hdivY] using
    (show divergence I (rellichPohozaevField I u Y) x =
      mvfderiv I u x (Y x) * laplaceBeltrami I u x +
        (1 - (Module.finrank ℝ E : ℝ) / 2) * σ x * ‖mgradient I u x‖ ^ 2 by
      rw [hdiv, hself, hdivY]; ring)

end DivergenceFormula

section BoundaryRellichPohozaev

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **Global Rellich–Pohozaev identity with boundary**: for `u ∈ C²(M)` and `Y ∈ C¹(M; TM)`,
`∫_M div P(u, Y) dV = ∫_{∂M} (du(Y) ⟪∇u, ν⟫ - (‖∇u‖² / 2) ⟪Y, ν⟫) dσ`. -/
theorem integral_rellich_pohozaev_boundary {u : M → ℝ}
    {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u)
    (hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% Y)) :
    ∫ x, (mvfderiv (𝓡∂ (n + 1)) u x (Y x) * laplaceBeltrami (𝓡∂ (n + 1)) u x -
        (‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 / 2) * divergence (𝓡∂ (n + 1)) Y x +
        inner ℝ (leviCivitaConnection (𝓡∂ (n + 1)) M Y x (mgradient (𝓡∂ (n + 1)) u x))
          (mgradient (𝓡∂ (n + 1)) u x))
        ∂riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ y : (𝓡∂ (n + 1)).boundary M,
        (mvfderiv (𝓡∂ (n + 1)) u y.1 (Y y.1) *
            inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2) -
          (‖mgradient (𝓡∂ (n + 1)) u y.1‖ ^ 2 / 2) *
            inner ℝ (Y y.1) (unitOutwardNormal y.2))
        ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hG : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (mgradient (𝓡∂ (n + 1)) u)) :=
    contMDiff_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu)
  have hinner {Z : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
      (hZ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% Z)) :
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1
        (fun x ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (Z x)) :=
    ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (n := (1 : ℕ∞ω))
      (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) (b := id) hG hZ
  have hduY : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (fun x ↦ mvfderiv (𝓡∂ (n + 1)) u x (Y x)) := by
    rw [show (fun x ↦ mvfderiv (𝓡∂ (n + 1)) u x (Y x)) =
        fun x ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (Y x) from
      funext fun x ↦ (inner_mgradient (Y x)).symm]
    exact hinner hY
  have hnorm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1
      (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 / 2) := by
    rw [show (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 / 2) = fun x ↦
        (1 / 2 : ℝ) * inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) u x) from
      funext fun x ↦ by rw [real_inner_self_eq_norm_sq]; ring]
    exact contMDiff_const.mul (hinner hG)
  have hP : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1
      (T% (rellichPohozaevField (𝓡∂ (n + 1)) u Y)) := by
    rw [show rellichPohozaevField (𝓡∂ (n + 1)) u Y =
        (fun x ↦ mvfderiv (𝓡∂ (n + 1)) u x (Y x) • mgradient (𝓡∂ (n + 1)) u x) +
          (fun x ↦ (-(‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 / 2)) • Y x) from
      funext fun x ↦ by simp only [rellichPohozaevField_apply, Pi.add_apply, neg_smul,
        sub_eq_add_neg]]
    exact (hduY.smul_section hG).add_section (hnorm.neg.smul_section hY)
  have hdiv := integral_divergence_eq_integral_boundary_inner hP
  rw [show (fun x ↦ divergence (𝓡∂ (n + 1)) (rellichPohozaevField (𝓡∂ (n + 1)) u Y) x) = _ from
    funext fun x ↦ divergence_rellichPohozaevField (hu x)
      ((hY x).mdifferentiableAt one_ne_zero)] at hdiv
  simpa only [rellichPohozaevField_apply, inner_sub_left, real_inner_smul_left] using hdiv

/-- **Conformal Killing Rellich–Pohozaev identity with constant Dirichlet boundary values**:
`∫_M (du(Y) Δu + ((1 - n) / 2) σ ‖∇u‖²) dV = (1 / 2) ∫_{∂M} ⟪∇u, ν⟫² ⟪Y, ν⟫ dσ`. -/
theorem integral_rellich_pohozaev_boundary_dirichlet_const {u : M → ℝ} {c : ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u)
    (hconst : ∀ y : (𝓡∂ (n + 1)).boundary M, u y.1 = c)
    {σ : M → ℝ} {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hY : IsConformalKillingFieldWith (𝓡∂ (n + 1)) σ Y) :
    ∫ x, (mvfderiv (𝓡∂ (n + 1)) u x (Y x) * laplaceBeltrami (𝓡∂ (n + 1)) u x +
        (1 - (n : ℝ)) / 2 * σ x * ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2)
        ∂riemannianVolume (𝓡∂ (n + 1)) M =
      (1 / 2 : ℝ) * ∫ y : (𝓡∂ (n + 1)).boundary M,
        (inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2)) ^ 2 *
          inner ℝ (Y y.1) (unitOutwardNormal y.2)
        ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hrp := integral_rellich_pohozaev_boundary hu (hY.contMDiff.of_le (by simp))
  have hLHS (x : M) :=
    (divergence_rellichPohozaevField (hu x)
      ((hY.contMDiff.of_le (by simp) x).mdifferentiableAt one_ne_zero)).symm.trans
      (divergence_rellichPohozaevField_of_isConformalKillingFieldWith (hu x) hY)
  simp only [finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one,
    show ∀ a : ℝ, 1 - (a + 1) / 2 = (1 - a) / 2 from fun a ↦ by ring] at hLHS
  have hRHS (y : (𝓡∂ (n + 1)).boundary M) :
      mvfderiv (𝓡∂ (n + 1)) u y.1 (Y y.1) *
          inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2) -
        (‖mgradient (𝓡∂ (n + 1)) u y.1‖ ^ 2 / 2) * inner ℝ (Y y.1) (unitOutwardNormal y.2) =
      (1 / 2 : ℝ) * ((inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2)) ^ 2 *
        inner ℝ (Y y.1) (unitOutwardNormal y.2)) := by
    have hgrad := mgradient_eq_inner_unitOutwardNormal_smul y
      ((hu.of_le (by norm_num)).mdifferentiable one_ne_zero y.1) hconst
    rw [← inner_mgradient, hgrad, norm_smul, norm_unitOutwardNormal y.2, mul_one,
      Real.norm_eq_abs, sq_abs]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitOutwardNormal y.2,
      one_pow, mul_one]
    rw [real_inner_comm (unitOutwardNormal y.2) (Y y.1)]; ring
  simp_rw [hLHS, hRHS] at hrp; rwa [integral_const_mul] at hrp

end BoundaryRellichPohozaev

end RellichPohozaev

/-! ### 6. Non-degenerate ball torsion witness on `FlatClosedBall n` -/

section FlatClosedBallWitness

/-- The smooth Dirichlet torsion function `u(x) = (1 - ‖x‖²) / 2` on `FlatClosedBall n`. -/
def flatClosedBallTorsion (n : ℕ) (x : FlatClosedBall n) : ℝ :=
  (1 - ‖flatClosedBallVal n x‖ ^ 2) / 2

/-- Definitional unfolding of `flatClosedBallTorsion`. -/
theorem flatClosedBallTorsion_def (n : ℕ) :
    flatClosedBallTorsion n = fun x ↦ (1 - ‖flatClosedBallVal n x‖ ^ 2) / 2 := by rfl

/-- Pointwise evaluation of `flatClosedBallTorsion`. -/
@[simp, grind =]
theorem flatClosedBallTorsion_apply (n : ℕ) (x : FlatClosedBall n) :
    flatClosedBallTorsion n x = (1 - ‖flatClosedBallVal n x‖ ^ 2) / 2 := by rfl

private lemma flatClosedBallTorsion_eq_half_sub (n : ℕ) :
    flatClosedBallTorsion n = (fun _ ↦ (1 / 2 : ℝ)) - flatClosedBallHalfNormSq n := by
  ext x; simp only [flatClosedBallTorsion_apply, Pi.sub_apply, flatClosedBallHalfNormSq_apply]
  ring

/-- `flatClosedBallTorsion n` is `C^∞` on `FlatClosedBall n`. -/
theorem contMDiff_flatClosedBallTorsion (n : ℕ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (flatClosedBallTorsion n) := by
  rw [flatClosedBallTorsion_eq_half_sub]
  exact contMDiff_const.sub (contMDiff_flatClosedBallHalfNormSq n)

/-- `flatClosedBallTorsion n` vanishes identically on `∂(FlatClosedBall n)`. -/
theorem flatClosedBallTorsion_eq_zero_of_mem_boundary {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    flatClosedBallTorsion n x = 0 := by
  simp [flatClosedBallTorsion_apply, (mem_boundary_flatClosedBall_iff n x).mp hx]

private lemma mgradient_flatClosedBallTorsion_eq (n : ℕ) :
    mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) =
      -mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) := by
  have h1 : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) (fun _ : FlatClosedBall n ↦ (1 / 2 : ℝ)) :=
    (contMDiff_const (n := 1)).mdifferentiable one_ne_zero
  have h2 : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) (-flatClosedBallHalfNormSq n) :=
    ((contMDiff_flatClosedBallHalfNormSq n).neg.of_le (by simp)).mdifferentiable one_ne_zero
  rw [flatClosedBallTorsion_eq_half_sub, sub_eq_add_neg, mgradient_add h1 h2, mgradient_const,
    zero_add]
  ext x; simp only [Pi.neg_apply, mgradient_neg]

/-- On `FlatClosedBall n`, `Δ((1 - ‖x‖²) / 2) = -(n + 1)` everywhere. -/
@[simp]
theorem laplaceBeltrami_flatClosedBallTorsion (n : ℕ) (x : FlatClosedBall n) :
    laplaceBeltrami (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x = -((n + 1 : ℕ) : ℝ) := by
  rw [flatClosedBallTorsion_eq_half_sub,
    laplaceBeltrami_sub (𝓡∂ (n + 1)) contMDiff_const
      ((contMDiff_flatClosedBallHalfNormSq n).of_le (by simp)) x,
    laplaceBeltrami_const, laplaceBeltrami_flatClosedBallHalfNormSq, zero_sub]

/-- Along `∂(FlatClosedBall n)`, the outward normal derivative of `flatClosedBallTorsion n` is
`-1`. -/
theorem inner_mgradient_flatClosedBallTorsion_unitOutwardNormal {n : ℕ} {x : FlatClosedBall n}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
    inner ℝ (mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x) (unitOutwardNormal hx) = -1 := by
  rw [mgradient_flatClosedBallTorsion_eq, Pi.neg_apply, inner_neg_left,
    inner_mgradient_flatClosedBallHalfNormSq_unitOutwardNormal hx]

private lemma hessian_flatClosedBallHalfNormSq (n : ℕ) (x : FlatClosedBall n)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x v w = inner ℝ v w := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let U : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  have hfd1 (z : E) : HasFDerivAt U (innerSL ℝ z) z :=
    (((hasFDerivAt_id z).norm_sq).const_smul ((2 : ℝ)⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [U, div_eq_inv_mul, smul_eq_mul]) |>.congr_fderiv
      (by ext q; simp [smul_eq_mul])
  have hgradU : gradient U = id := by
    ext z : 1; exact ext_inner_right ℝ fun q ↦ by
      rw [inner_gradient_left, (hfd1 z).fderiv, innerSL_apply_apply]; rfl
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
  rw [show flatClosedBallHalfNormSq n = U ∘ flatClosedBallVal n from by ext z; simp [U],
    hiso.hessian_comp ((contDiff_norm_sq ℝ).div_const 2).contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space (by rw [hgradU]; exact differentiableAt_id),
    iteratedFDeriv_two_apply,
    show fderiv ℝ U = fun z ↦ innerSL ℝ z from funext fun z ↦ (hfd1 z).fderiv,
    (innerSL ℝ).hasFDerivAt.fderiv]
  exact (inner_tangentSpace_vectorSpace _ _).symm.trans (hiso.inner_mfderiv x v w)

/-- **Non-degenerate Green and Rellich–Pohozaev witness on `FlatClosedBall n`**: the radial field
`Y = ∇(‖x‖² / 2)` is conformal Killing with factor `1`, `u(x) = (1 - ‖x‖²) / 2` verifies Green's
first identity and Rellich–Pohozaev's boundary identity explicitly, and their combination recovers
`(n + 1) vol(B) = vol(∂B)`. -/
theorem flatClosedBallTorsion_green_and_pohozaev_witness (n : ℕ) :
    let u := flatClosedBallTorsion n
    let Y := mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n)
    IsConformalKillingFieldWith (𝓡∂ (n + 1)) (fun _ ↦ (1 : ℝ)) Y ∧
      (∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) =
        ((n + 1 : ℕ) : ℝ) *
          ∫ x, u x ∂riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)) ∧
      (((n : ℝ) + 3) * ∫ x, u x ∂riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) =
        (riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) univ).toReal) ∧
      (((n : ℝ) + 3) / 2 *
          ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2
            ∂riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) =
        (1 / 2 : ℝ) *
          (riemannianVolume (𝓡 n)
            ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) univ).toReal) ∧
      ((n + 1 : ℕ) : ℝ) * (riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) univ).toReal =
        (riemannianVolume (𝓡 n)
          ((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) univ).toReal := by
  dsimp only
  let μ := riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)
  let μB := riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary (FlatClosedBall n))
  have hY_conf : IsConformalKillingFieldWith (𝓡∂ (n + 1)) (fun _ ↦ (1 : ℝ))
      (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n)) :=
    (isConformalKillingFieldWith_mgradient_iff (contMDiff_flatClosedBallHalfNormSq n)).mpr
      fun x v w ↦ by rw [one_mul]; exact hessian_flatClosedBallHalfNormSq n x v w
  have hu2 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 (flatClosedBallTorsion n) :=
    (contMDiff_flatClosedBallTorsion n).of_le (by simp)
  have hu1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (flatClosedBallTorsion n) := hu2.of_le (by norm_num)
  have hgreen := green_first_identity_boundary_dirichlet hu1 hu2
    (fun _ hx ↦ flatClosedBallTorsion_eq_zero_of_mem_boundary hx)
  have hgreen' : ∫ x, ‖mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x‖ ^ 2 ∂μ =
      ((n + 1 : ℕ) : ℝ) * ∫ x, flatClosedBallTorsion n x ∂μ := by
    have hpt (x : FlatClosedBall n) : flatClosedBallTorsion n x *
        laplaceBeltrami (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x =
        -((n + 1 : ℕ) : ℝ) * flatClosedBallTorsion n x := by
      rw [laplaceBeltrami_flatClosedBallTorsion]; ring
    simp_rw [real_inner_self_eq_norm_sq, hpt, integral_const_mul] at hgreen; linarith
  have hnorm_sq (x : FlatClosedBall n) :
      ‖mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x‖ ^ 2 =
        1 - 2 * flatClosedBallTorsion n x := by
    have hiso := isLocalRiemannianIsometry_flatClosedBallVal n
    have hsmul : flatClosedBallHalfNormSq n = ((2 : ℝ)⁻¹ : ℝ) •
        ((fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2) ∘ flatClosedBallVal n) := by
      ext z; simp [div_eq_inv_mul]
    have hmg : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun z ↦ ‖z‖ ^ 2)
          (flatClosedBallVal n x)) = (2 : ℝ) • flatClosedBallVal n x := by
      simp only [mgradient_norm_sq_model_space, NormedSpace.fromTangentSpace_apply, two_smul]
      exact two_nsmul (flatClosedBallVal n x)
    have hmf : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) x
          (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)) = flatClosedBallVal n x := by
      rw [hsmul, mgradient_smul, Pi.smul_apply, map_smul, hiso.mfderiv_mgradient_comp
          (((contDiff_norm_sq ℝ (n := 1)).contMDiff.mdifferentiable one_ne_zero) _),
        map_smul, hmg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [mgradient_flatClosedBallTorsion_eq, Pi.neg_apply, norm_neg, norm_eq_sqrt_real_inner,
      ← hiso.inner_mfderiv x, inner_tangentSpace_vectorSpace, hmf, ← norm_eq_sqrt_real_inner]
    simp only [flatClosedBallTorsion_apply]; ring
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hvol_eq : ((n : ℝ) + 3) * ∫ x, flatClosedBallTorsion n x ∂μ = (μ univ).toReal := by
    have hu_int : Integrable (flatClosedBallTorsion n) μ :=
      hu1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ x, ‖mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x‖ ^ 2 ∂μ =
        (μ univ).toReal - 2 * ∫ x, flatClosedBallTorsion n x ∂μ := by
      simp_rw [hnorm_sq]
      rw [integral_sub (integrable_const (1 : ℝ)) (hu_int.const_mul 2), integral_const,
        Measure.real_def, smul_eq_mul, mul_one, integral_const_mul]
    rw [hgreen', hcast] at h1; linarith
  have hrp := integral_rellich_pohozaev_boundary_dirichlet_const hu2
    (fun y ↦ flatClosedBallTorsion_eq_zero_of_mem_boundary y.2) hY_conf
  have hLHS_pt (x : FlatClosedBall n) :
      mvfderiv (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x
            (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x) *
          laplaceBeltrami (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x +
        (1 - (n : ℝ)) / 2 * 1 * ‖mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x‖ ^ 2 =
      ((n : ℝ) + 3) / 2 * ‖mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) x‖ ^ 2 := by
    rw [← inner_mgradient, mgradient_flatClosedBallTorsion_eq, Pi.neg_apply, inner_neg_left,
      real_inner_self_eq_norm_sq, norm_neg, laplaceBeltrami_flatClosedBallTorsion, hcast]; ring
  have hRHS_pt (y : (𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :
      (inner ℝ (mgradient (𝓡∂ (n + 1)) (flatClosedBallTorsion n) y.1)
          (unitOutwardNormal y.2)) ^ 2 *
        inner ℝ (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) y.1)
          (unitOutwardNormal y.2) = 1 := by
    rw [inner_mgradient_flatClosedBallTorsion_unitOutwardNormal y.2,
      inner_mgradient_flatClosedBallHalfNormSq_unitOutwardNormal y.2]; norm_num
  simp_rw [hLHS_pt, integral_const_mul, hRHS_pt, integral_const, Measure.real_def,
    smul_eq_mul, mul_one] at hrp
  have hvol_rel : ((n + 1 : ℕ) : ℝ) * (μ univ).toReal = (μB univ).toReal := by
    calc ((n + 1 : ℕ) : ℝ) * (μ univ).toReal
        = 2 * (((n : ℝ) + 3) / 2 * (((n + 1 : ℕ) : ℝ) *
            ∫ x, flatClosedBallTorsion n x ∂μ)) := by rw [← hvol_eq]; ring
      _ = (μB univ).toReal := by rw [← hgreen', hrp]; ring
  exact ⟨hY_conf, hgreen', hvol_eq, hrp, hvol_rel⟩

end FlatClosedBallWitness

end RiemannianGeometry

end
