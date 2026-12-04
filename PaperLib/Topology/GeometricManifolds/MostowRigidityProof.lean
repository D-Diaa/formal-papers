/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.GeometricManifolds.HyperbolicUniformization
import PaperLib.Topology.GeometricManifolds.HyperbolicBoundary
import PaperLib.Topology.GeometricManifolds.HyperbolicBarycenter
import PaperLib.Topology.GeometricManifolds.BarycenterJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
-- Required to unfold `TauCeti.MostowRigidity`, which is not `@[expose]` and lacks a constructor.
import all TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Mostow
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Topology.Covering.Clopen

/-!
# Proof of Mostow's Strong Rigidity Theorem via Besson–Courtois–Gallot

This file completes the Besson–Courtois–Gallot (BCG) proof of Mostow's strong rigidity theorem
(`TauCeti.MostowRigidity`) for closed connected boundaryless hyperbolic manifolds of dimension
`n ≥ 3`.

## Proof architecture

1. **Brouwer surjectivity**: any continuous self-map of `HypSpace m` within bounded hyperbolic
   distance of the identity is surjective (via `TauCeti.brouwerFixedPoint_closedBall`).
2. **Chart density-Jacobian identity and volume inequality**: for any `C¹` map `f` between compact
   Riemannian manifolds modeled on `𝓡 (m + 1)`, its pointwise Riemannian Jacobian `J(x)` satisfies
   `chartVolumeDensity β (f x) * |L.det| = J x * chartVolumeDensity α x` and the measurable-set
   volume bound `μ₂ (f '' S) ≤ ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁`.
3. **Descended BCG barycenter map**: from `EquivariantLift g₁ g₂`, the boundary homeomorphism
   `φ := boundaryHomeomorph E.lift` induces a `C¹` equivariant map `F := baryMap hm φ` which is
   surjective (bounded displacement from `E.lift`) and descends to a surjective `C¹` map
   `f : WithMetric g₁.metric → WithMetric g₂.metric` with `0 ≤ J(x) ≤ 1` (`bcg_abs_det_le_one`).
4. **Volume equality and global rigidity**: comparing `(g₁, g₂)` and `(g₂, g₁)` gives equal total
   volumes and `∫⁻ (1 - J) = 0`, hence `J ≡ 1` (`lintegral_riemannianVolume_pos`). By
   `bcg_isometry_of_abs_det_eq_one`, `f` is a `C¹` local Riemannian isometry (hence an open map).
   Applying the volume inequality to `U₁ᶜ` proves `f` is injective, hence `F` is a `C¹` bijective
   local Riemannian isometry of `HypSpace m`, hence preserves `hypDist` globally, hence is an
   element of `LorentzGroup m` (`exists_lorentzGroup_of_hypDist_eq`). Thus `f` is `C^∞` and gives
   a bundled `HyperbolicMetric.Isometry g₁ g₂`.
5. **Model reduction**: reducing an arbitrary closed boundaryless manifold `(I, M)` of dimension
   `≥ 3` via `ModelReduced` yields `TauCeti.Mostow.mostow_rigidity_proof : MostowRigidity`.
-/

public section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Riemannian.Tensor Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Mostow

universe uE uH uM

open LorentzGroup

/-! ### Part 1: Brouwer Surjectivity of Bounded-Displacement Maps -/

/-- Any continuous self-map `h` of `HypSpace m` within bounded hyperbolic distance of the identity
is surjective. -/
private theorem surjective_of_bounded_hypDist {m : ℕ} {h : HypSpace m → HypSpace m}
    (hh : Continuous h) {C : ℝ} (hC : 0 ≤ C) (hdist : ∀ y : HypSpace m, hypDist (h y) y ≤ C) :
    Function.Surjective h := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  intro y₀
  obtain ⟨G, hG⟩ := LorentzGroup.exists_smul_hypOrigin_eq y₀
  let h' : HypSpace m → HypSpace m := fun z ↦ G⁻¹ • h (G • z)
  have hh'_cont : Continuous h' :=
    ((G⁻¹.toIsom.toDiffeomorph.continuous.comp hh).comp
      G.toIsom.toDiffeomorph.continuous).congr fun z ↦ by
      simp [h', LorentzGroup.toIsom_apply]
  have hh'_dist : ∀ z : HypSpace m, hypDist (h' z) z ≤ C := fun z ↦ by
    have h1 : hypDist (G⁻¹ • h (G • z)) z = hypDist (h (G • z)) (G • z) := by
      simpa [smul_inv_smul] using (hypDist_smul G (G⁻¹ • h (G • z)) z).symm
    simpa [h', h1] using hdist (G • z)
  suffices ∃ z : HypSpace m, h' z = hypOrigin m by
    obtain ⟨z, hz⟩ := this
    refine ⟨G • z, ?_⟩
    have := congrArg (G • ·) hz
    simpa [h', smul_inv_smul, hG] using this
  by_contra hne
  push Not at hne
  let k : E → E := fun u ↦ (h' (WithMetric.toWithMetric (hypMetric m) u)).ofWithMetric
  have hk_cont : Continuous k :=
    ((WithMetric.homeomorph (hypMetric m)).continuous.comp
      (hh'_cont.comp (WithMetric.homeomorph (hypMetric m)).symm.continuous)).congr fun u ↦ by
      simp [k]
  have hk_ne : ∀ u : E, k u ≠ 0 := fun u hu ↦ by
    apply hne (WithMetric.toWithMetric (hypMetric m) u)
    exact WithMetric.ext (hu.trans (ofWithMetric_hypOrigin m).symm)
  let R : ℝ := Real.sinh (C + 1)
  have hR_pos : 0 < R := Real.sinh_pos_iff.mpr (by linarith)
  let T : E → E := fun u ↦ (-R / ‖k u‖) • k u
  have hT_cont : Continuous T :=
    (continuous_const.div hk_cont.norm fun u ↦ norm_ne_zero_iff.mpr (hk_ne u)).smul hk_cont
  have hT_norm : ∀ u : E, ‖T u‖ = R := fun u ↦ by
    have hkn : 0 < ‖k u‖ := norm_pos_iff.mpr (hk_ne u)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hR_pos, abs_of_pos hkn,
      div_mul_cancel₀ _ hkn.ne']
  have hT_mem : ∀ u : closedBall (0 : E) R, T u.1 ∈ closedBall (0 : E) R := fun u ↦ by
    simp [mem_closedBall, dist_zero_right, hT_norm u.1]
  let Tball : C(closedBall (0 : E) R, closedBall (0 : E) R) :=
    ⟨fun u ↦ ⟨T u.1, hT_mem u⟩, (hT_cont.comp continuous_subtype_val).subtype_mk hT_mem⟩
  obtain ⟨⟨u₀, _⟩, hfix⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : E) hR_pos.le Tball
  have hu₀_eq : T u₀ = u₀ := congrArg Subtype.val hfix
  have hu₀_norm : ‖u₀‖ = R := by rw [← hu₀_eq, hT_norm]
  have hinner_le : ⟪k u₀, u₀⟫_ℝ ≤ 0 := by
    conv_lhs => rhs; rw [← hu₀_eq]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hkn : 0 < ‖k u₀‖ := norm_pos_iff.mpr (hk_ne u₀)
    have hval : -R / ‖k u₀‖ * ‖k u₀‖ ^ 2 = -(R * ‖k u₀‖) := by field_simp [hkn.ne']
    rw [hval]
    nlinarith
  have htime_u₀ : hypTime u₀ = Real.cosh (C + 1) := by
    rw [hypTime_def, hu₀_norm]
    have hsq : 1 + R ^ 2 = Real.cosh (C + 1) ^ 2 := by
      have h := Real.cosh_sq (C + 1)
      linarith
    rw [hsq, Real.sqrt_sq (Real.cosh_pos _).le]
  have htime_k : 1 ≤ hypTime (k u₀) := by
    rw [hypTime_def]
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖k u₀‖])
  let z₀ : HypSpace m := WithMetric.toWithMetric (hypMetric m) u₀
  have hcosh_ge : Real.cosh (C + 1) ≤ Real.cosh (hypDist (h' z₀) z₀) := by
    rw [cosh_hypDist_eq]
    have hk_eq : (h' z₀).ofWithMetric = k u₀ := rfl
    have hz_eq : z₀.ofWithMetric = u₀ := WithMetric.ofWithMetric_toWithMetric _ _
    rw [hk_eq, hz_eq, htime_u₀]
    nlinarith [Real.cosh_pos (C + 1)]
  have hlt : C + 1 ≤ hypDist (h' z₀) z₀ := by
    by_contra hnot
    have hstrict := Real.cosh_strictMonoOn
      (Set.mem_Ici.mpr (hypDist_nonneg (h' z₀) z₀))
      (Set.mem_Ici.mpr (by linarith)) (not_le.mp hnot)
    linarith
  linarith [hh'_dist z₀]

/-! ### Part 2: `C¹` Distance Contraction on `HypSpace m` -/

/-- A `C¹` self-map of `HypSpace m` whose differential is pointwise `1`-Lipschitz is
`1`-Lipschitz for `hypDist`. -/
private theorem hypDist_le_of_norm_mfderiv_le_one {m : ℕ} {F : HypSpace m → HypSpace m}
    (hF : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) 1 F)
    (hbound : ∀ (x : HypSpace m) (v : TangentSpace (𝓡 (m + 1)) x),
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) F x v‖ ≤ ‖v‖)
    (x y : HypSpace m) :
    hypDist (F x) (F y) ≤ hypDist x y := by
  obtain ⟨Φ, hΦcoe, hΦdist⟩ := exists_hypExpDiffeo x
  set v := Φ.symm y
  have hv_exp : Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) x v = y := by
    rw [← hΦcoe, Φ.apply_symm_apply]
  have hv_norm : ‖v‖ = hypDist x y := by rw [← hΦdist v, hv_exp]
  let _ : MetricSpace (HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  have _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
  set γ : ℝ → HypSpace m := Manifold.maximalGeodesic (𝓡 (m + 1)) (HypSpace m) x v
  have hγ : Manifold.IsGeodesicCurveOnFrom (𝓡 (m + 1)) γ Set.univ x v :=
    Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ x v
  have hγ0 : γ 0 = x := hγ.base_eq
  have hγ1 : γ 1 = y := by
    change Manifold.maximalGeodesic (𝓡 (m + 1)) (HypSpace m) x v 1 = y
    rw [← Manifold.riemannianExp_def]
    exact hv_exp
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Set.Icc 0 1) :=
    (hγ.isGeodesicCurveOn.contMDiffOn.mono (Set.subset_univ _)).of_le (by norm_num)
  have hFγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 (F ∘ γ) (Set.Icc 0 1) :=
    hF.comp_contMDiffOn hγ_smooth
  have hvel : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (F ∘ γ) t 1‖ₑ ≤ ENNReal.ofReal (hypDist x y) := by
    intro t _
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t :=
      (hγ.isGeodesicCurveOn.contMDiffOn.contMDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ t))).mdifferentiableAt (by norm_num)
    have hF_md : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) F (γ t) :=
      hF.mdifferentiable one_ne_zero (γ t)
    have hcomp := mfderiv_comp_apply t hF_md hγ_md 1
    rw [← ofReal_norm, congrArg norm hcomp]
    apply ENNReal.ofReal_le_ofReal
    refine (hbound (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1)).trans ?_
    have hspeed : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖ = ‖v‖ := by
      have hsp := hγ.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_univ
        (Set.mem_univ t) (Set.mem_univ 0)
      rw [Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem,
        Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem] at hsp
      have hcast : ∀ (a b : HypSpace m) (h : a = b) (u : TangentSpace (𝓡 (m + 1)) a),
          ‖cast (congrArg (TangentSpace (𝓡 (m + 1))) h) u‖ = ‖u‖ := by
        rintro a _ rfl u; rfl
      have h0norm : ‖Manifold.curveVelocity (𝓡 (m + 1)) γ 0‖ = ‖v‖ := by
        rw [← hγ.velocity_eq, hcast _ _ hγ.base_eq,
          Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem]
      have hcv := Manifold.curveVelocity_apply (I := 𝓡 (m + 1)) (γ := γ) (t := t)
      exact (congrArg norm hcv.symm).trans (hsp.trans h0norm)
    rw [hspeed, hv_norm]
  have hed : Manifold.riemannianEDist (𝓡 (m + 1)) (F x) (F y) ≤ ENNReal.ofReal (hypDist x y) := by
    calc Manifold.riemannianEDist (𝓡 (m + 1)) (F x) (F y)
        ≤ Manifold.pathELength (𝓡 (m + 1)) (F ∘ γ) 0 1 :=
            Manifold.riemannianEDist_le_pathELength hFγ_smooth
              (by rw [Function.comp_apply, hγ0]) (by rw [Function.comp_apply, hγ1]) zero_le_one
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (F ∘ γ) t 1‖ₑ :=
            Manifold.pathELength_eq_lintegral_mfderiv_Ioo
      _ ≤ ∫⁻ _t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (hypDist x y) :=
            MeasureTheory.setLIntegral_mono' measurableSet_Ioo hvel
      _ = ENNReal.ofReal (hypDist x y) := by
            rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
            norm_num
  rw [riemannianEDist_eq_ofReal_hypDist] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (hypDist_nonneg x y)).mp hed

/-! ### Part 3: Chart Density-Jacobian Identity and Volume Inequality -/

/-- The coordinate Jacobian linear operator of `f` in charts centered at `α` and `β`. -/
private def chartJacOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N₁ N₂ : Type*} [TopologicalSpace N₁] [TopologicalSpace N₂]
    [ChartedSpace E N₁] [ChartedSpace E N₂]
    (f : N₁ → N₂) (α : N₁) (β : N₂) (x : N₁) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) β) (f x) ∘L
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x ∘L
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) α).symm
      (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) α x)

/-- Change-of-basis matrix identity `o₂.toMatrix b₂ * T_{b₁,b₂} = T_{o₁,o₂} * o₁.toMatrix b₁`. -/
private theorem basis_toMatrix_mul_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (b₁ o₁ : Module.Basis ι ℝ V₁) (b₂ o₂ : Module.Basis ι ℝ V₂) (T : V₁ →ₗ[ℝ] V₂) :
    o₂.toMatrix b₂ * LinearMap.toMatrix b₁ b₂ T =
      LinearMap.toMatrix o₁ o₂ T * o₁.toMatrix b₁ := by
  have h1 : o₂.toMatrix b₂ = LinearMap.toMatrix b₂ o₂ LinearMap.id := by
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  have h2 : o₁.toMatrix b₁ = LinearMap.toMatrix b₁ o₁ LinearMap.id := by
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [h1, h2, ← LinearMap.toMatrix_comp b₁ b₂ o₂ LinearMap.id T,
    ← LinearMap.toMatrix_comp b₁ o₁ o₂ T LinearMap.id, LinearMap.id_comp, LinearMap.comp_id]

section VolumeIdentity

variable {m : ℕ} {M : Type uM} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]

/-- Pointwise Riemannian Jacobian determinant of `f` defined via the preferred charts at `x` and
`f x`. -/
private def riemannianJacDet {g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)}
    (f : WithMetric g₁.metric → WithMetric g₂.metric) (x : WithMetric g₁.metric) : ℝ :=
  chartVolumeDensity (I := 𝓡 (m + 1)) (f x) (f x) *
      |(chartJacOp (E := EuclideanSpace ℝ (Fin (m + 1))) f x (f x) x).det| /
    chartVolumeDensity (I := 𝓡 (m + 1)) x x

/-- Fundamental chart density-Jacobian identity: if `mfderiv f x` is conjugated to `D` by linear
isometries `e₁, e₂`, then in any charts `(α, β)` containing `x` and `f x`,
`ρ_β(f x) * |det(chartJacOp f α β x)| = |det D| * ρ_α(x)`. -/
private theorem chartVolumeDensity_mul_abs_det_eq
    {g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)}
    {f : WithMetric g₁.metric → WithMetric g₂.metric}
    {α x : WithMetric g₁.metric} {β : WithMetric g₂.metric}
    (hxα : x ∈ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) α).source)
    (hxβ : f x ∈ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) β).source)
    (e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x)
    (e₂ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (f x))
    (D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hD : ∀ v, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x (e₁ v) = e₂ (D v)) :
    chartVolumeDensity (I := 𝓡 (m + 1)) β (f x) *
        |(chartJacOp (E := EuclideanSpace ℝ (Fin (m + 1))) f α β x).det| =
      |D.det| * chartVolumeDensity (I := 𝓡 (m + 1)) α x := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hα : x ∈ (trivializationAt E (TangentSpace (𝓡 (m + 1))) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxα
  have hβ : f x ∈ (trivializationAt E (TangentSpace (𝓡 (m + 1))) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxβ
  let b := Module.finBasis ℝ E
  let bα := (trivializationAt E (TangentSpace (𝓡 (m + 1))) α).basisAt b hα
  let bβ := (trivializationAt E (TangentSpace (𝓡 (m + 1))) β).basisAt b hβ
  let eIdx : Fin (m + 1) ≃ Fin (Module.finrank ℝ E) :=
    finCongr finrank_euclideanSpace_fin.symm
  let o : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex eIdx
  let o₁ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace (𝓡 (m + 1)) x) :=
    o.map e₁.toLinearEquiv
  let o₂ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace (𝓡 (m + 1)) (f x)) :=
    o.map e₂.toLinearEquiv
  have ho_orth : ∀ i j, ⟪o i, o j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    simp only [o, Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis]
    have hpair := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.2
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1, one_pow]
    · simp only [hij, ↓reduceIte]
      exact hpair (fun h ↦ hij (eIdx.symm.injective h))
  have hG₁ : chartGramMatrix (I := 𝓡 (m + 1)) α x =
      (o₁.toMatrix bα).transpose * o₁.toMatrix bα := by
    rw [chartGramMatrix_eq_toMatrix α hα,
      ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix o₁ bα
        (innerₗ (TangentSpace (𝓡 (m + 1)) x))]
    have hId : LinearMap.BilinForm.toMatrix o₁ (innerₗ (TangentSpace (𝓡 (m + 1)) x)) = 1 := by
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply, o₁, Module.Basis.map_apply,
        LinearIsometryEquiv.coe_toLinearEquiv, Matrix.one_apply]
      change ⟪e₁ (o i), e₁ (o j)⟫_ℝ = _
      rw [e₁.inner_map_map, ho_orth i j]
    rw [hId, Matrix.mul_one]
  have hG₂ : chartGramMatrix (I := 𝓡 (m + 1)) β (f x) =
      (o₂.toMatrix bβ).transpose * o₂.toMatrix bβ := by
    rw [chartGramMatrix_eq_toMatrix β hβ,
      ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix o₂ bβ
        (innerₗ (TangentSpace (𝓡 (m + 1)) (f x)))]
    have hId : LinearMap.BilinForm.toMatrix o₂ (innerₗ (TangentSpace (𝓡 (m + 1)) (f x))) = 1 := by
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply, o₂, Module.Basis.map_apply,
        LinearIsometryEquiv.coe_toLinearEquiv, Matrix.one_apply]
      change ⟪e₂ (o i), e₂ (o j)⟫_ℝ = _
      rw [e₂.inner_map_map, ho_orth i j]
    rw [hId, Matrix.mul_one]
  have hρ₁ : chartVolumeDensity (I := 𝓡 (m + 1)) α x = |(o₁.toMatrix bα).det| := by
    rw [chartVolumeDensity_def, hG₁, Matrix.det_mul, Matrix.det_transpose, ← sq,
      Real.sqrt_sq_eq_abs]
  have hρ₂ : chartVolumeDensity (I := 𝓡 (m + 1)) β (f x) = |(o₂.toMatrix bβ).det| := by
    rw [chartVolumeDensity_def, hG₂, Matrix.det_mul, Matrix.det_transpose, ← sq,
      Real.sqrt_sq_eq_abs]
  let T : TangentSpace (𝓡 (m + 1)) x →ₗ[ℝ] TangentSpace (𝓡 (m + 1)) (f x) :=
    (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x).toLinearMap
  have hmatL : LinearMap.toMatrix bα bβ T =
      LinearMap.toMatrix b b (chartJacOp f α β x).toLinearMap := by
    ext k i
    simp only [LinearMap.toMatrix_apply, T, bα, bβ, Trivialization.basisAt, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_apply]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ,
      ← Trivialization.symmL_apply (R := ℝ) _ hα, TangentBundle.symmL_trivializationAt hxα,
      TangentBundle.continuousLinearMapAt_trivializationAt hxβ]
    rfl
  have hmatD : LinearMap.toMatrix o₁ o₂ T = LinearMap.toMatrix o o D.toLinearMap := by
    ext k i
    simp only [LinearMap.toMatrix_apply, T, o₁, o₂, Module.Basis.map_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe, hD (o i)]
    change (o.repr (e₂.toLinearEquiv.symm (e₂.toLinearEquiv (D (o i))))) k = _
    rw [LinearEquiv.symm_apply_apply]
  have hcomm : o₂.toMatrix bβ * LinearMap.toMatrix bα bβ T =
      LinearMap.toMatrix o₁ o₂ T * o₁.toMatrix bα :=
    basis_toMatrix_mul_toMatrix bα o₁ bβ o₂ T
  have hdet := congrArg (fun M ↦ |M.det|) hcomm
  simp only [Matrix.det_mul, abs_mul, hmatL, hmatD, LinearMap.det_toMatrix] at hdet
  rw [hρ₂, hρ₁]
  exact hdet

end VolumeIdentity

section VolumeInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Outer-measure upper bound for an arbitrary subset `B` of a measurable subset `T` of a chart
source on which `chartVolumeDensity β ≤ M₀`: no measurability of `B` is required. -/
private theorem riemannianVolume_le_of_subset_bound
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x)]
    (β : N) {T B : Set N} (hT_meas : MeasurableSet T)
    (hT_sub : T ⊆ (chartAt E β).source) (hBT : B ⊆ T) {M₀ : ℝ}
    (hbound : ∀ y ∈ T, chartVolumeDensity (I := 𝓘(ℝ, E)) β y ≤ M₀) :
    riemannianVolume 𝓘(ℝ, E) N B ≤
      ENNReal.ofReal M₀ * (Module.finBasis ℝ E).addHaar (extChartAt 𝓘(ℝ, E) β '' B) := by
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  let e := extChartAt 𝓘(ℝ, E) β
  have hT_src : T ⊆ e.source := by simpa only [e, extChartAt_source] using hT_sub
  let W_E : Set E := toMeasurable μE (e '' B) ∩ e.target
  have hWE_meas : MeasurableSet W_E :=
    (measurableSet_toMeasurable μE (e '' B)).inter
      (by
        simpa only [Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
          (measurableEmbedding_extChartAt_restrict (I := 𝓘(ℝ, E)) β).measurableSet_range)
  let hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict (I := 𝓘(ℝ, E)) β
  let hval : MeasurableEmbedding (Subtype.val : e.source → N) :=
    MeasurableEmbedding.subtype_coe (isOpen_extChartAt_source β).measurableSet
  let W : Set N := (Subtype.val '' (e.source.domRestrict e ⁻¹' W_E)) ∩ T
  have hW_meas : MeasurableSet W :=
    (hval.measurableSet_image.mpr (hR.measurable hWE_meas)).inter hT_meas
  have hBW : B ⊆ W := fun y hy ↦ by
    have hyT : y ∈ T := hBT hy
    have hys : y ∈ e.source := hT_src hyT
    refine ⟨⟨⟨y, hys⟩, ?_, rfl⟩, hyT⟩
    exact ⟨subset_toMeasurable μE (e '' B) ⟨y, hy, rfl⟩, e.map_source hys⟩
  have hW_sub : W ⊆ (chartAt E β).source := inter_subset_right.trans hT_sub
  have hW_src : W ⊆ e.source := inter_subset_right.trans hT_src
  have heW_sub : e '' W ⊆ W_E := by
    rintro _ ⟨y, ⟨⟨⟨z, hzs⟩, hzW, rfl⟩, _⟩, rfl⟩
    exact hzW
  have hW_eq : riemannianVolume 𝓘(ℝ, E) N W =
      ∫⁻ u in e '' W, ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) β (e.symm u)) ∂μE := by
    rw [riemannianVolume_apply_of_subset hW_sub, chartRiemannianVolume_apply β hW_meas,
      inter_eq_left.2 hW_src]
  calc riemannianVolume 𝓘(ℝ, E) N B
      ≤ riemannianVolume 𝓘(ℝ, E) N W := measure_mono hBW
    _ = ∫⁻ u in e '' W,
          ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) β (e.symm u)) ∂μE := hW_eq
    _ ≤ ∫⁻ _u in e '' W, ENNReal.ofReal M₀ ∂μE := by
          refine setLIntegral_mono' (hW_meas.image_extChartAt β hW_src) ?_
          rintro u ⟨y, hyW, rfl⟩
          rw [e.left_inv (hW_src hyW)]
          exact ENNReal.ofReal_le_ofReal (hbound y hyW.2)
    _ = ENNReal.ofReal M₀ * μE (e '' W) := setLIntegral_const (e '' W) _
    _ ≤ ENNReal.ofReal M₀ * μE W_E := by gcongr
    _ ≤ ENNReal.ofReal M₀ * μE (toMeasurable μE (e '' B)) := by gcongr; exact inter_subset_left
    _ = ENNReal.ofReal M₀ * μE (e '' B) := by rw [measure_toMeasurable]

/-- General measurable-set volume inequality for a `C¹` map between compact Riemannian manifolds
modeled on `𝓘(ℝ, E)`: if `J` is continuous and satisfies the chart density-Jacobian identity
everywhere, then `μ₂ (f '' S) ≤ ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁` for every measurable set `S`.
-/
private theorem riemannianVolume_image_le_setLIntegral
    {N₁ N₂ : Type*}
    [TopologicalSpace N₁] [RegularSpace N₁] [ChartedSpace E N₁]
    [IsManifold 𝓘(ℝ, E) 1 N₁] [CompactSpace N₁] [Nonempty N₁]
    [MeasurableSpace N₁] [BorelSpace N₁]
    [RiemannianBundle (fun x : N₁ ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : N₁ ↦ TangentSpace 𝓘(ℝ, E) x)]
    [TopologicalSpace N₂] [T2Space N₂] [ChartedSpace E N₂]
    [IsManifold 𝓘(ℝ, E) 1 N₂] [MeasurableSpace N₂] [BorelSpace N₂] [LindelofSpace N₂]
    [RiemannianBundle (fun y : N₂ ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContinuousRiemannianBundle E (fun y : N₂ ↦ TangentSpace 𝓘(ℝ, E) y)]
    {f : N₁ → N₂} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f)
    {J : N₁ → ℝ} (hJ_cont : Continuous J)
    (hJ_eq : ∀ (α x : N₁) (β : N₂),
      x ∈ (chartAt E α).source → f x ∈ (chartAt E β).source →
      chartVolumeDensity (I := 𝓘(ℝ, E)) β (f x) * |(chartJacOp (E := E) f α β x).det| =
        J x * chartVolumeDensity (I := 𝓘(ℝ, E)) α x)
    {S : Set N₁} (hS : MeasurableSet S) :
    riemannianVolume 𝓘(ℝ, E) N₂ (f '' S) ≤
      ∫⁻ x in S, ENNReal.ofReal (J x) ∂riemannianVolume 𝓘(ℝ, E) N₁ := by
  let μ₁ := riemannianVolume 𝓘(ℝ, E) N₁
  let μ₂ := riemannianVolume 𝓘(ℝ, E) N₂
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  have hI_fin : ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁ ≠ ⊤ := by
    obtain ⟨xM, _, hxM⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty (α := N₁)) hJ_cont.continuousOn
    have hle : ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁ ≤ ENNReal.ofReal (J xM) * μ₁ univ :=
      calc ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁
          ≤ ∫⁻ _x in S, ENNReal.ofReal (J xM) ∂μ₁ :=
              setLIntegral_mono' hS fun x _ ↦ ENNReal.ofReal_le_ofReal (hxM (mem_univ x))
        _ = ENNReal.ofReal (J xM) * μ₁ S := setLIntegral_const S _
        _ ≤ ENNReal.ofReal (J xM) * μ₁ univ := by gcongr; exact subset_univ S
    have htop : ENNReal.ofReal (J xM) * μ₁ univ < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ univ)
    exact ne_top_of_le_ne_top htop.ne hle
  suffices hε : ∀ ε : ℝ, 0 < ε →
      μ₂ (f '' S) ≤ ENNReal.ofReal ((1 + ε) ^ 2) * ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁ by
    have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) ^ 2) *
        ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal ((1 + 0) ^ 2) * ∫⁻ x in S, ENNReal.ofReal (J x) ∂μ₁)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hI_fin)
      have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) ^ 2)) :=
        ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).pow 2)
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp only [add_zero, one_pow, ENNReal.ofReal_one, one_mul] at htend
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hpos ↦ hε ε hpos)
  intro ε hε_pos
  have h1ε : 1 < 1 + ε := by linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have _ : IsManifold 𝓘(ℝ, E) (0 + 1) N₂ := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) 1 N₂)
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun y : N₂ ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hloc : ∀ x : N₁, ∃ V : Set N₁,
      IsOpen V ∧ x ∈ V ∧
      closure V ⊆ (chartAt E x).source ∧
      MapsTo f (closure V) (chartAt E (f x)).source ∧
      (∀ z ∈ closure V,
        chartVolumeDensity (I := 𝓘(ℝ, E)) (f x) (f z) ≤
          (1 + ε) * chartVolumeDensity (I := 𝓘(ℝ, E)) (f x) (f x) ∧
        chartVolumeDensity (I := 𝓘(ℝ, E)) (f x) (f x) ≤
          (1 + ε) * chartVolumeDensity (I := 𝓘(ℝ, E)) (f x) (f z)) := by
    intro x
    let ρ := chartVolumeDensity (I := 𝓘(ℝ, E)) (f x)
    have hfx_src : f x ∈ (chartAt E (f x)).source := mem_chart_source E (f x)
    have hfx_base : f x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f x)).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hfx_src
    have hρ_pos : 0 < ρ (f x) := chartVolumeDensity_pos (I := 𝓘(ℝ, E)) (f x) hfx_base
    have hρ_cont : ContinuousAt ρ (f x) :=
      ((contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := 0) (f x)).continuousOn.continuousAt
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f x)).open_baseSet.mem_nhds hfx_base))
    have hlo : ρ (f x) / (1 + ε) < ρ (f x) := div_lt_self hρ_pos h1ε
    have hhi : ρ (f x) < (1 + ε) * ρ (f x) := lt_mul_of_one_lt_left hρ_pos h1ε
    have hnhds_y : {y : N₂ |
        y ∈ (chartAt E (f x)).source ∧ ρ (f x) / (1 + ε) < ρ y ∧ ρ y < (1 + ε) * ρ (f x)} ∈
        𝓝 (f x) :=
      Filter.inter_mem ((chartAt E (f x)).open_source.mem_nhds hfx_src)
        (Filter.inter_mem (hρ_cont.preimage_mem_nhds (Ioi_mem_nhds hlo))
          (hρ_cont.preimage_mem_nhds (Iio_mem_nhds hhi)))
    have hnhds_x : (chartAt E x).source ∩
        f ⁻¹' {y | y ∈ (chartAt E (f x)).source ∧
          ρ (f x) / (1 + ε) < ρ y ∧ ρ y < (1 + ε) * ρ (f x)} ∈ 𝓝 x :=
      Filter.inter_mem ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
        (hf.continuous.continuousAt.preimage_mem_nhds hnhds_y)
    obtain ⟨U, hU_mem, hU_closed, hU_sub⟩ := exists_mem_nhds_isClosed_subset hnhds_x
    refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU_mem, ?_, ?_, ?_⟩
    · exact (closure_minimal interior_subset hU_closed).trans (hU_sub.trans inter_subset_left)
    · intro z hz
      exact (hU_sub ((closure_minimal interior_subset hU_closed) hz)).2.1
    · intro z hz
      have hprop := (hU_sub ((closure_minimal interior_subset hU_closed) hz)).2.2
      exact ⟨hprop.2.le, (div_le_iff₀ h1ε_pos).mp hprop.1.le |>.trans_eq (mul_comm _ _)⟩
  choose V hV_open hxV hV_src hV_maps hV_dens using hloc
  have hcov : (univ : Set N₁) ⊆ ⋃ x, V x := fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
  let idx : ℕ := Fintype.card t
  let eFin : Fin idx ≃ t := (Fintype.equivFin t).symm
  let c : Fin idx → N₁ := fun i ↦ (eFin i).1
  let K : Fin idx → Set N₁ := fun i ↦ closure (V (c i))
  have hK_cov : ∀ z : N₁, ∃ i : Fin idx, z ∈ K i := fun z ↦ by
    have hz := ht (mem_univ z)
    simp only [mem_iUnion] at hz
    obtain ⟨x, hxt, hzx⟩ := hz
    exact ⟨eFin.symm ⟨x, hxt⟩, by simpa [K, c] using subset_closure hzx⟩
  let A : Fin idx → Set N₁ := fun i ↦ S ∩ (K i \ ⋃ (j : Fin idx) (_ : j < i), K j)
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    hS.inter (isClosed_closure.measurableSet.diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ isClosed_closure.measurableSet))
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzj.2.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hzi.2.1⟩⟩)
    · exact hzi.2.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, hzj.2.1⟩⟩)
  have hA_union : (⋃ i : Fin idx, A i) = S := by
    refine Subset.antisymm (iUnion_subset fun i ↦ inter_subset_left) fun z hz ↦ ?_
    have hP : ({n : ℕ | ∃ h : n < idx, z ∈ K ⟨n, h⟩}).Nonempty := by
      obtain ⟨i, hi⟩ := hK_cov z
      exact ⟨i.1, i.2, hi⟩
    let n₀ : ℕ := WellFounded.min Nat.lt_wfRel.wf _ hP
    obtain ⟨hn₀, hzK⟩ := WellFounded.min_mem Nat.lt_wfRel.wf _ hP
    refine mem_iUnion.mpr ⟨⟨n₀, hn₀⟩, hz, hzK, ?_⟩
    intro hmem
    simp only [mem_iUnion] at hmem
    obtain ⟨j, hjlt, hzj⟩ := hmem
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf {n : ℕ | ∃ h : n < idx, z ∈ K ⟨n, h⟩}
      ⟨j.2, hzj⟩ hjlt
  have hterm : ∀ i : Fin idx,
      μ₂ (f '' A i) ≤ ENNReal.ofReal ((1 + ε) ^ 2) * ∫⁻ z in A i, ENNReal.ofReal (J z) ∂μ₁ := by
    intro i
    let α := c i
    let β := f α
    have hT_comp : IsCompact (f '' K i) := isClosed_closure.isCompact.image hf.continuous
    have hT_meas : MeasurableSet (f '' K i) := hT_comp.isClosed.measurableSet
    have hT_sub : f '' K i ⊆ (chartAt E β).source := (hV_maps α).image_subset
    have hA_K : A i ⊆ K i := inter_subset_right.trans sdiff_subset
    have hA_src : A i ⊆ (chartAt E α).source := hA_K.trans (hV_src α)
    have hA_src' : A i ⊆ (extChartAt 𝓘(ℝ, E) α).source := by rwa [extChartAt_source]
    let M₀ : ℝ := (1 + ε) * chartVolumeDensity (I := 𝓘(ℝ, E)) β β
    have hM₀_nn : 0 ≤ M₀ :=
      mul_nonneg h1ε_pos.le (chartVolumeDensity_nonneg (I := 𝓘(ℝ, E)) β β)
    have hstep1 : μ₂ (f '' A i) ≤
        ENNReal.ofReal M₀ * μE (extChartAt 𝓘(ℝ, E) β '' (f '' A i)) :=
      riemannianVolume_le_of_subset_bound β hT_meas hT_sub (image_mono hA_K)
        (by rintro _ ⟨z, hz, rfl⟩; exact (hV_dens α z hz).1)
    let sE : Set E := extChartAt 𝓘(ℝ, E) α '' A i
    let gE : E → E := extChartAt 𝓘(ℝ, E) β ∘ f ∘ (extChartAt 𝓘(ℝ, E) α).symm
    have hsE_meas : MeasurableSet sE := (hA_meas i).image_extChartAt α hA_src'
    have himg : gE '' sE = extChartAt 𝓘(ℝ, E) β '' (f '' A i) := by
      simp only [sE, gE, image_image]
      refine image_congr fun z hz ↦ ?_
      simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) α).left_inv (hA_src' hz)]
    have hderiv : ∀ u ∈ sE, HasFDerivWithinAt gE
        (chartJacOp f α β ((extChartAt 𝓘(ℝ, E) α).symm u)) sE u := by
      rintro _ ⟨z, hz, rfl⟩
      have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f z :=
        hf.mdifferentiable one_ne_zero z
      have hd := hmd.hasMFDerivAt.hasFDerivWithinAt_of_mem_source
        (hA_src hz) (hV_maps α (hA_K hz))
      rw [(extChartAt 𝓘(ℝ, E) α).left_inv (hA_src' hz)]
      exact hd.mono (by simp)
    have hstep2 : μE (gE '' sE) ≤
        ∫⁻ u in sE, ENNReal.ofReal
          |(chartJacOp (E := E) f α β ((extChartAt 𝓘(ℝ, E) α).symm u)).det| ∂μE :=
      MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv μE hsE_meas hderiv
    calc μ₂ (f '' A i)
        ≤ ENNReal.ofReal M₀ * μE (gE '' sE) := by rwa [← himg] at hstep1
      _ ≤ ENNReal.ofReal M₀ *
            ∫⁻ u in sE, ENNReal.ofReal
              |(chartJacOp (E := E) f α β ((extChartAt 𝓘(ℝ, E) α).symm u)).det| ∂μE := by
            gcongr
      _ = ∫⁻ u in sE, ENNReal.ofReal M₀ * ENNReal.ofReal
            |(chartJacOp (E := E) f α β ((extChartAt 𝓘(ℝ, E) α).symm u)).det| ∂μE :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ u in sE, ENNReal.ofReal ((1 + ε) ^ 2) *
            (ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) α
                ((extChartAt 𝓘(ℝ, E) α).symm u)) *
              ENNReal.ofReal (J ((extChartAt 𝓘(ℝ, E) α).symm u))) ∂μE := by
            refine setLIntegral_mono' hsE_meas ?_
            rintro _ ⟨z, hz, rfl⟩
            rw [(extChartAt 𝓘(ℝ, E) α).left_inv (hA_src' hz),
              ← ENNReal.ofReal_mul hM₀_nn,
              ← ENNReal.ofReal_mul (chartVolumeDensity_nonneg _ _),
              ← ENNReal.ofReal_mul (sq_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have hdens := (hV_dens α z (hA_K hz)).2
            have hJe := hJ_eq α z β (hA_src hz) (hV_maps α (hA_K hz))
            calc M₀ * |(chartJacOp (E := E) f α β z).det|
                = (1 + ε) * chartVolumeDensity (I := 𝓘(ℝ, E)) β β *
                    |(chartJacOp (E := E) f α β z).det| := rfl
              _ ≤ (1 + ε) * ((1 + ε) * chartVolumeDensity (I := 𝓘(ℝ, E)) β (f z)) *
                    |(chartJacOp (E := E) f α β z).det| := by
                    gcongr
              _ = (1 + ε) ^ 2 *
                    (chartVolumeDensity (I := 𝓘(ℝ, E)) β (f z) *
                      |(chartJacOp (E := E) f α β z).det|) := by ring
              _ = (1 + ε) ^ 2 * (J z * chartVolumeDensity (I := 𝓘(ℝ, E)) α z) := by rw [hJe]
              _ = (1 + ε) ^ 2 * (chartVolumeDensity (I := 𝓘(ℝ, E)) α z * J z) := by ring
      _ = ENNReal.ofReal ((1 + ε) ^ 2) *
            ∫⁻ u in sE, ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) α
                ((extChartAt 𝓘(ℝ, E) α).symm u)) *
              ENNReal.ofReal (J ((extChartAt 𝓘(ℝ, E) α).symm u)) ∂μE :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((1 + ε) ^ 2) * ∫⁻ z in A i, ENNReal.ofReal (J z) ∂μ₁ := by
            rw [setLIntegral_riemannianVolume_of_subset hA_src (hA_meas i)]
  calc μ₂ (f '' S)
      = μ₂ (⋃ i : Fin idx, f '' A i) := by rw [← hA_union, image_iUnion]
    _ ≤ ∑ i : Fin idx, μ₂ (f '' A i) := measure_iUnion_fintype_le μ₂ _
    _ ≤ ∑ i : Fin idx, ENNReal.ofReal ((1 + ε) ^ 2) * ∫⁻ z in A i, ENNReal.ofReal (J z) ∂μ₁ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ENNReal.ofReal ((1 + ε) ^ 2) * ∑ i : Fin idx, ∫⁻ z in A i, ENNReal.ofReal (J z) ∂μ₁ :=
          (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal ((1 + ε) ^ 2) * ∫⁻ z in ⋃ i : Fin idx, A i, ENNReal.ofReal (J z) ∂μ₁ := by
          rw [lintegral_iUnion hA_meas hA_disj, tsum_fintype]
    _ = ENNReal.ofReal ((1 + ε) ^ 2) * ∫⁻ z in S, ENNReal.ofReal (J z) ∂μ₁ := by rw [hA_union]

end VolumeInequality

/-! ### Part 4: Descended BCG Barycenter Map Between Two Hyperbolic Metrics -/

section DescendedBCG

variable {m : ℕ} {M : Type uM} [TopologicalSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
  [CompactSpace M] [ConnectedSpace M]

/-- Bundled descended BCG barycenter map between two hyperbolic metrics on `M`. -/
private structure DescendedBCGMap (g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) where
  /-- Underlying equivariant bi-Lipschitz lift. -/
  liftData : EquivariantLift g₁ g₂
  /-- Universal-cover BCG barycenter map. -/
  F : HypSpace m → HypSpace m
  /-- Descended map on the closed manifold. -/
  f : WithMetric g₁.metric → WithMetric g₂.metric
  /-- `F` is `C¹`. -/
  contMDiff_F : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) 1 F
  /-- `f` is `C¹`. -/
  contMDiff_f : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) 1 f
  /-- `F` covers `f`. -/
  covers : ∀ p : HypSpace m, f (liftData.cov₁ p) = liftData.cov₂ (F p)
  /-- `F` is surjective. -/
  surj_F : Function.Surjective F
  /-- `f` is surjective. -/
  surj_f : Function.Surjective f
  /-- `F` is equivariant with respect to the deck-group conjugation of `liftData`. -/
  equivariant : ∀ A B : LorentzGroup m,
    (∀ x, liftData.lift (A • x) = B • liftData.lift x) →
    ∀ x, F (A • x) = B • F x
  /-- Pointwise BCG differential structure for `f`. -/
  bcg_diff : ∀ x : WithMetric g₁.metric,
    ∃ (ψ : HypSphere m ≃ₜ HypSphere m)
      (e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x)
      (e₂ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (f x))
      (D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))),
      (∀ v, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x (e₁ v) = e₂ (D v)) ∧
      (∀ v, D v - baryCovOp ψ (D v) = (m : ℝ) • baryCrossOp ψ v)
  /-- `riemannianJacDet f` is continuous. -/
  cont_jac : Continuous (riemannianJacDet f)
  /-- `0 ≤ riemannianJacDet f x ≤ 1` everywhere. -/
  jac_nonneg : ∀ x, 0 ≤ riemannianJacDet f x
  jac_le_one : ∀ x, riemannianJacDet f x ≤ 1
  /-- Chart density-Jacobian identity for `riemannianJacDet f`. -/
  jac_chart_eq : ∀ (α x : WithMetric g₁.metric) (β : WithMetric g₂.metric),
    x ∈ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) α).source →
    f x ∈ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) β).source →
    chartVolumeDensity (I := 𝓡 (m + 1)) β (f x) *
        |(chartJacOp (E := EuclideanSpace ℝ (Fin (m + 1))) f α β x).det| =
      riemannianJacDet f x * chartVolumeDensity (I := 𝓡 (m + 1)) α x

/-- Helper: convert a local Riemannian isometry's differential at `p` into a linear isometry
equivalence between tangent spaces. -/
private def tangentLinearIsometryEquiv {N₁ N₂ : Type*} [TopologicalSpace N₁] [TopologicalSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N₂]
    [RiemannianBundle (fun x : N₁ ↦ TangentSpace (𝓡 (m + 1)) x)]
    [RiemannianBundle (fun y : N₂ ↦ TangentSpace (𝓡 (m + 1)) y)]
    {φ : N₁ → N₂} (hφ : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) φ) (p : N₁) :
    TangentSpace (𝓡 (m + 1)) p ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (φ p) := by
  let dφ : TangentSpace (𝓡 (m + 1)) p →ₗ[ℝ] TangentSpace (𝓡 (m + 1)) (φ p) :=
    (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) φ p).toLinearMap
  have hnorm : ∀ v : TangentSpace (𝓡 (m + 1)) p, ‖dφ v‖ = ‖v‖ := fun v ↦ by
    have hsq := hφ.inner_mfderiv p v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  have hinj : Function.Injective dφ := fun u v huv ↦ by
    have hn := hnorm (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
  have hsurj : Function.Surjective dφ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  let eqφ := LinearEquiv.ofBijective dφ ⟨hinj, hsurj⟩
  exact LinearIsometryEquiv.ofBounds eqφ (fun v ↦ (hnorm v).le) fun w ↦ by
    obtain ⟨v, rfl⟩ := hsurj w
    have h1 : ‖eqφ.symm (eqφ v)‖ = ‖v‖ := by rw [eqφ.symm_apply_apply]
    exact h1.trans_le (hnorm v).ge

omit [CompactSpace M] in
/-- Continuity of the Riemannian Jacobian determinant of a `C¹` map between two hyperbolic
metrics on `M`. -/
private theorem continuous_riemannianJacDet
    {g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)}
    {f : WithMetric g₁.metric → WithMetric g₂.metric}
    (hf_cd : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) 1 f)
    (hjac_chart : ∀ (α x : WithMetric g₁.metric) (β : WithMetric g₂.metric),
      x ∈ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) α).source →
      f x ∈ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) β).source →
      chartVolumeDensity (I := 𝓡 (m + 1)) β (f x) *
          |(chartJacOp (E := EuclideanSpace ℝ (Fin (m + 1))) f α β x).det| =
        riemannianJacDet f x * chartVolumeDensity (I := 𝓡 (m + 1)) α x) :
    Continuous (riemannianJacDet f) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have _ : IsManifold (𝓡 (m + 1)) (0 + 1) (WithMetric g₁.metric) := by
    simpa using (inferInstance : IsManifold (𝓡 (m + 1)) 1 (WithMetric g₁.metric))
  have _ : IsManifold (𝓡 (m + 1)) (0 + 1) (WithMetric g₂.metric) := by
    simpa using (inferInstance : IsManifold (𝓡 (m + 1)) 1 (WithMetric g₂.metric))
  have _ : IsContMDiffRiemannianBundle (𝓡 (m + 1)) 0 E
      (fun y : WithMetric g₁.metric ↦ TangentSpace (𝓡 (m + 1)) y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have _ : IsContMDiffRiemannianBundle (𝓡 (m + 1)) 0 E
      (fun y : WithMetric g₂.metric ↦ TangentSpace (𝓡 (m + 1)) y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  rw [continuous_iff_continuousAt]
  intro x₀
  let α := x₀
  let β := f x₀
  let U : Set (WithMetric g₁.metric) :=
    (chartAt E α).source ∩ f ⁻¹' (chartAt E β).source
  have hU_open : IsOpen U :=
    (chartAt E α).open_source.inter ((chartAt E β).open_source.preimage hf_cd.continuous)
  have hx₀U : x₀ ∈ U := ⟨mem_chart_source E α, mem_chart_source E β⟩
  let gE : E → E := extChartAt (𝓡 (m + 1)) β ∘ f ∘ (extChartAt (𝓡 (m + 1)) α).symm
  let Ω : Set E := (extChartAt (𝓡 (m + 1)) α).symm ⁻¹' U ∩ (extChartAt (𝓡 (m + 1)) α).target
  have hΩ_open : IsOpen Ω := by
    have hEq : Ω = (chartAt E α).target ∩ (chartAt E α).symm ⁻¹' U := by
      have h1 : (extChartAt (𝓡 (m + 1)) α).target = (chartAt E α).target := by simp
      have h2 : (extChartAt (𝓡 (m + 1)) α).symm ⁻¹' U = (chartAt E α).symm ⁻¹' U := by
        ext u
        simp
      dsimp only [Ω]
      rw [h1, h2, inter_comm]
    rw [hEq]
    exact (chartAt E α).isOpen_inter_preimage_symm hU_open
  have hgE_cd : ContDiffOn ℝ (1 : ℕ∞ω) gE Ω := by
    have h1 : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, E) 1 (extChartAt (𝓡 (m + 1)) β ∘ f) U :=
      (contMDiffOn_extChartAt (I := 𝓡 (m + 1)) (x := β) (n := 1)).comp
        (hf_cd.contMDiffOn (s := U)) fun z hz ↦ hz.2
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 gE Ω :=
      h1.comp ((contMDiffOn_extChartAt_symm (I := 𝓡 (m + 1)) (n := 1) α).mono
        inter_subset_right) fun u hu ↦ hu.1
    exact h2.contDiffOn
  have hfderiv_cont : ContinuousOn (fun u : E ↦ fderiv ℝ gE u) Ω :=
    (hgE_cd.fderiv_of_isOpen hΩ_open (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn
  have hdet_cont : Continuous (fun A : E →L[ℝ] E ↦ A.det) := by
    let b := Module.finBasis ℝ E
    have hdet_eq : (fun A : E →L[ℝ] E ↦ A.det) =
        fun A ↦ (LinearMap.toMatrix b b A.toLinearMap).det :=
      funext fun A ↦ (LinearMap.det_toMatrix b A.toLinearMap).symm
    rw [hdet_eq]
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    have hentry : (fun A : E →L[ℝ] E ↦ LinearMap.toMatrix b b A.toLinearMap i j) =
        fun A ↦ (b.coord i) (A (b j)) := funext fun A ↦ by
      simp [LinearMap.toMatrix_apply]
    rw [hentry]
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (ContinuousLinearMap.apply ℝ E (b j)).continuous
  have hL_eq : ∀ z ∈ U, fderiv ℝ gE (extChartAt (𝓡 (m + 1)) α z) = chartJacOp f α β z := by
    intro z hz
    have hmd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) f z :=
      hf_cd.mdifferentiable one_ne_zero z
    have hd := hmd.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hz.1 hz.2
    have hd_at : HasFDerivAt gE (chartJacOp f α β z) (extChartAt (𝓡 (m + 1)) α z) := by
      simpa [gE, chartJacOp, hasFDerivWithinAt_univ] using hd
    exact hd_at.fderiv
  have hU_mem : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀U
  have hev : riemannianJacDet f =ᶠ[𝓝 x₀]
      fun z ↦ chartVolumeDensity (I := 𝓡 (m + 1)) β (f z) *
        |(fderiv ℝ gE (extChartAt (𝓡 (m + 1)) α z)).det| /
        chartVolumeDensity (I := 𝓡 (m + 1)) α z := by
    filter_upwards [hU_mem] with z hz
    have hρ_pos : 0 < chartVolumeDensity (I := 𝓡 (m + 1)) α z :=
      chartVolumeDensity_pos (I := 𝓡 (m + 1)) α
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hz.1)
    rw [hL_eq z hz, hjac_chart α z β hz.1 hz.2, mul_div_cancel_right₀ _ hρ_pos.ne']
  rw [continuousAt_congr hev]
  have hρ₂_c : ContinuousAt (fun z ↦ chartVolumeDensity (I := 𝓡 (m + 1)) β (f z)) x₀ :=
    ((contMDiffOn_chartVolumeDensity (I := 𝓡 (m + 1)) (n := 0) β).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace (𝓡 (m + 1))) β).open_baseSet.mem_nhds
        (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source E β))).comp
      hf_cd.continuous.continuousAt
  have hρ₁_c : ContinuousAt (chartVolumeDensity (I := 𝓡 (m + 1)) α) x₀ :=
    (contMDiffOn_chartVolumeDensity (I := 𝓡 (m + 1)) (n := 0) α).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace (𝓡 (m + 1))) α).open_baseSet.mem_nhds
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx₀U.1))
  have hρ₁_ne : chartVolumeDensity (I := 𝓡 (m + 1)) α x₀ ≠ 0 :=
    (chartVolumeDensity_pos (I := 𝓡 (m + 1)) α
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx₀U.1)).ne'
  have hx₀_src : x₀ ∈ (extChartAt (𝓡 (m + 1)) α).source := by
    simpa only [extChartAt_source] using hx₀U.1
  have hΩ_x₀ : extChartAt (𝓡 (m + 1)) α x₀ ∈ Ω :=
    ⟨by rw [mem_preimage, (extChartAt (𝓡 (m + 1)) α).left_inv hx₀_src]; exact hx₀U,
      (extChartAt (𝓡 (m + 1)) α).map_source hx₀_src⟩
  have hfd_c : ContinuousAt (fun z ↦ |(fderiv ℝ gE (extChartAt (𝓡 (m + 1)) α z)).det|) x₀ :=
    (continuous_abs.comp hdet_cont).continuousAt.comp
      ((hfderiv_cont.continuousAt (hΩ_open.mem_nhds hΩ_x₀)).comp
        (continuousAt_extChartAt α))
  exact (hρ₂_c.mul hfd_c).div hρ₁_c hρ₁_ne

/-- Construct the descended BCG barycenter map for any pair of hyperbolic metrics on `M`
(in dimension `m + 1 ≥ 3`, i.e. `2 ≤ m`). -/
private theorem exists_descendedBCGMap (hm : 2 ≤ m)
    (g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) :
    Nonempty (DescendedBCGMap g₁ g₂) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨L⟩ := exists_equivariant_bilipschitz_lift g₁ g₂
  have _ : Nonempty (HypSpace m) := ⟨hypOrigin m⟩
  have _ : PreconnectedSpace (WithMetric g₁.metric) :=
    ((WithMetric.homeomorph g₁.metric).connectedSpace_iff.mpr
      ‹ConnectedSpace M›).toPreconnectedSpace
  have _ : PreconnectedSpace (WithMetric g₂.metric) :=
    ((WithMetric.homeomorph g₂.metric).connectedSpace_iff.mpr
      ‹ConnectedSpace M›).toPreconnectedSpace
  have hcov₁_surj : Function.Surjective L.cov₁ := L.isCov₁.surjective
  have hcov₂_surj : Function.Surjective L.cov₂ := L.isCov₂.surjective
  let φ : HypSphere m ≃ₜ HypSphere m :=
    boundaryHomeomorph L.lift.toHomeomorph L.one_le_lipConst L.dist_lift_le L.dist_liftSymm_le
  let F : HypSpace m → HypSpace m := baryMap (by omega : 1 ≤ m) φ
  have hF_cd : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) 1 F := contMDiff_baryMap (by omega) φ
  have hF_eq : ∀ A B : LorentzGroup m, (∀ x, L.lift (A • x) = B • L.lift x) →
      ∀ x, F (A • x) = B • F x := fun A B heq x ↦
    baryMap_equivariant (by omega) φ A B
      (boundaryHomeomorph_equivariant L.lift.toHomeomorph L.one_le_lipConst
        L.dist_lift_le L.dist_liftSymm_le heq) x
  -- Step 1: Bounded displacement of `h := F ∘ L.lift.symm`, hence surjectivity of `F`.
  let h : HypSpace m → HypSpace m := fun y ↦ F (L.lift.symm y)
  have hh_cont : Continuous h := hF_cd.continuous.comp L.lift.symm.continuous
  obtain ⟨R₀, hR₀_pos, hfund⟩ := exists_fundamental_radius L.isLocalIso₂ L.isCov₂
  have hdist_cont : Continuous (fun u : E ↦
      hypDist (h (WithMetric.toWithMetric (hypMetric m) u))
        (WithMetric.toWithMetric (hypMetric m) u)) :=
    (continuous_hypDist.comp
      ((hh_cont.comp (WithMetric.homeomorph (hypMetric m)).symm.continuous).prodMk
        (WithMetric.homeomorph (hypMetric m)).symm.continuous)).congr fun u ↦ by
      simp
  have hball_ne : (closedBall (0 : E) (Real.sinh R₀)).Nonempty :=
    nonempty_closedBall.mpr (Real.sinh_nonneg_iff.mpr hR₀_pos.le)
  obtain ⟨uM, _, huM⟩ :=
    (isCompact_closedBall (0 : E) (Real.sinh R₀)).exists_isMaxOn hball_ne hdist_cont.continuousOn
  let C : ℝ := hypDist (h (WithMetric.toWithMetric (hypMetric m) uM))
    (WithMetric.toWithMetric (hypMetric m) uM)
  have hC_nn : 0 ≤ C := hypDist_nonneg _ _
  have hh_dist : ∀ y : HypSpace m, hypDist (h y) y ≤ C := fun y ↦ by
    obtain ⟨B, hB_deck, hB_ball⟩ := hfund y
    obtain ⟨A, _, hA_symm⟩ := L.deckMapSymm B hB_deck
    have hA_fwd : ∀ x : HypSpace m, L.lift (A • x) = B • L.lift x := fun x ↦ by
      have := congrArg L.lift (hA_symm (L.lift x))
      simpa [L.lift.apply_symm_apply, L.lift.symm_apply_apply] using this.symm
    have hh_equiv : h (B • y) = B • h y := by
      simp only [h, hA_symm y]
      exact hF_eq A B hA_fwd (L.lift.symm y)
    have hmem : (B • y).ofWithMetric ∈ closedBall (0 : E) (Real.sinh R₀) := by
      rw [mem_closedBall, dist_zero_right, ← sinh_hypDist_hypOrigin, hypDist_comm]
      exact Real.sinh_le_sinh.mpr hB_ball
    calc hypDist (h y) y = hypDist (B • h y) (B • y) := (hypDist_smul B _ _).symm
      _ = hypDist (h (B • y)) (B • y) := by rw [hh_equiv]
      _ ≤ C := by
          have h1 := huM hmem
          simpa [WithMetric.toWithMetric_ofWithMetric] using h1
  have hh_surj : Function.Surjective h := surjective_of_bounded_hypDist hh_cont hC_nn hh_dist
  have hF_surj : Function.Surjective F := fun y ↦ by
    obtain ⟨z, hz⟩ := hh_surj y
    exact ⟨L.lift.symm z, hz⟩
  -- Step 2: Descend `F` to `f : WithMetric g₁.metric → WithMetric g₂.metric`.
  let f : WithMetric g₁.metric → WithMetric g₂.metric := fun x ↦
    L.cov₂ (F (Classical.choose (hcov₁_surj x)))
  have hcovers : ∀ p : HypSpace m, f (L.cov₁ p) = L.cov₂ (F p) := fun p ↦ by
    let q := Classical.choose (hcov₁_surj (L.cov₁ p))
    have hq : L.cov₁ q = L.cov₁ p := Classical.choose_spec (hcov₁_surj (L.cov₁ p))
    obtain ⟨γ, hγp, hγcov⟩ :=
      IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace L.isCov₁ L.isCov₁ rfl hq
    obtain ⟨A, hA, -⟩ := existsUnique_lorentzGroup_of_deck L.isLocalIso₁ γ hγcov
    have hA_deck : ∀ z, L.cov₁ (A • z) = L.cov₁ z := fun z ↦ by
      rw [← hA z]; exact congrFun hγcov z
    obtain ⟨B, hB_deck, hAB⟩ := L.deckMap A hA_deck
    have hAp : A • p = q := by rw [← hA p]; exact hγp
    change L.cov₂ (F q) = L.cov₂ (F p)
    rw [← hAp, hF_eq A B hAB p, hB_deck]
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨q, rfl⟩ := hcov₂_surj y
    obtain ⟨p, rfl⟩ := hF_surj q
    exact ⟨L.cov₁ p, hcovers p⟩
  have hloc₁ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ L.cov₁ :=
    isLocalDiffeomorph_of_mfderiv_eq L.isLocalIso₁.contMDiff (by simp)
      fun p ↦ L.isLocalIso₁.isInvertible_mfderiv p
  have hf_cd : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) 1 f :=
    (hloc₁.contMDiff_comp_iff hcov₁_surj (by simp)).mp
      (by
        have hcomp : f ∘ L.cov₁ = L.cov₂ ∘ F := funext hcovers
        rw [hcomp]
        exact (L.isLocalIso₂.contMDiff.of_le (by simp)).comp hF_cd)
  -- Step 3: Pointwise BCG differential structure for `f`.
  have hbcg_diff : ∀ x : WithMetric g₁.metric,
      ∃ (ψ : HypSphere m ≃ₜ HypSphere m)
        (e₁ : E ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x)
        (e₂ : E ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (f x))
        (D : E →L[ℝ] E),
        (∀ v, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x (e₁ v) = e₂ (D v)) ∧
        (∀ v, D v - baryCovOp ψ (D v) = (m : ℝ) • baryCrossOp ψ v) := by
    intro x
    obtain ⟨p, rfl⟩ := hcov₁_surj x
    obtain ⟨ψ, e₁, e₂, D, hDF, hDeq⟩ := exists_bcg_differential (by omega : 1 ≤ m) φ p
    let iso₁ : TangentSpace (𝓡 (m + 1)) p ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (L.cov₁ p) :=
      tangentLinearIsometryEquiv L.isLocalIso₁ p
    let iso₂ : TangentSpace (𝓡 (m + 1)) (F p) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (L.cov₂ (F p)) :=
      tangentLinearIsometryEquiv L.isLocalIso₂ (F p)
    let cast₂ : ∀ {a b : WithMetric g₂.metric}, a = b →
        TangentSpace (𝓡 (m + 1)) a ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) b := fun h ↦ by
      subst h; exact LinearIsometryEquiv.refl ℝ _
    refine ⟨ψ, e₁.trans iso₁, (e₂.trans iso₂).trans (cast₂ (hcovers p).symm), D, ?_, hDeq⟩
    intro v
    have hcomp_eq : f ∘ L.cov₁ = L.cov₂ ∘ F := funext hcovers
    have hmd_f := hf_cd.mdifferentiable one_ne_zero (L.cov₁ p)
    have hmd_c1 := L.isLocalIso₁.mdifferentiableAt p
    have hmd_c2 := L.isLocalIso₂.mdifferentiableAt (F p)
    have hmd_F := hF_cd.mdifferentiable one_ne_zero p
    have hchain : ∀ {g : HypSpace m → WithMetric g₂.metric} (_ : g = L.cov₂ ∘ F)
        (hp : L.cov₂ (F p) = g p),
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) g p (e₁ v) =
          cast₂ hp (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) L.cov₂ (F p) (e₂ (D v))) := by
      rintro g rfl hp
      rw [mfderiv_comp_apply p hmd_c2 hmd_F, hDF v]
      rfl
    change mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f (L.cov₁ p)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) L.cov₁ p (e₁ v)) =
      cast₂ (hcovers p).symm (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) L.cov₂ (F p) (e₂ (D v)))
    rw [← mfderiv_comp_apply p hmd_f hmd_c1]
    exact hchain hcomp_eq (hcovers p).symm
  -- Step 4: Chart Jacobian identity, `[0, 1]` bounds, and continuity of `riemannianJacDet f`.
  have hjac_det_eq : ∀ (x : WithMetric g₁.metric)
      (e₁ : E ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x)
      (e₂ : E ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) (f x))
      (D : E →L[ℝ] E),
      (∀ v, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x (e₁ v) = e₂ (D v)) →
      riemannianJacDet f x = |D.det| := by
    intro x e₁ e₂ D hD
    have hEq := chartVolumeDensity_mul_abs_det_eq
      (mem_chart_source E x) (mem_chart_source E (f x)) e₁ e₂ D hD
    have hρ_pos : 0 < chartVolumeDensity (I := 𝓡 (m + 1)) x x :=
      chartVolumeDensity_pos (I := 𝓡 (m + 1)) x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source E x)
    rw [riemannianJacDet, hEq, mul_div_cancel_right₀ _ hρ_pos.ne']
  have hjac_chart : ∀ (α x : WithMetric g₁.metric) (β : WithMetric g₂.metric),
      x ∈ (chartAt E α).source → f x ∈ (chartAt E β).source →
      chartVolumeDensity (I := 𝓡 (m + 1)) β (f x) * |(chartJacOp (E := E) f α β x).det| =
        riemannianJacDet f x * chartVolumeDensity (I := 𝓡 (m + 1)) α x := by
    intro α x β hxα hxβ
    obtain ⟨_, e₁, e₂, D, hD, _⟩ := hbcg_diff x
    rw [hjac_det_eq x e₁ e₂ D hD]
    exact chartVolumeDensity_mul_abs_det_eq hxα hxβ e₁ e₂ D hD
  have hjac_nn : ∀ x, 0 ≤ riemannianJacDet f x := fun x ↦ by
    obtain ⟨_, e₁, e₂, D, hD, _⟩ := hbcg_diff x
    rw [hjac_det_eq x e₁ e₂ D hD]
    exact abs_nonneg _
  have hjac_le1 : ∀ x, riemannianJacDet f x ≤ 1 := fun x ↦ by
    obtain ⟨ψ, e₁, e₂, D, hD, hDeq⟩ := hbcg_diff x
    rw [hjac_det_eq x e₁ e₂ D hD]
    exact bcg_abs_det_le_one hm ψ D hDeq
  have hjac_cont : Continuous (riemannianJacDet f) :=
    continuous_riemannianJacDet hf_cd hjac_chart
  exact ⟨{
    liftData := L
    F := F
    f := f
    contMDiff_F := hF_cd
    contMDiff_f := hf_cd
    covers := hcovers
    surj_F := hF_surj
    surj_f := hf_surj
    equivariant := hF_eq
    bcg_diff := hbcg_diff
    cont_jac := hjac_cont
    jac_nonneg := hjac_nn
    jac_le_one := hjac_le1
    jac_chart_eq := hjac_chart }⟩

/-! ### Part 5: Volume Equality, Rigidity on Reduced Model, and `mostow_rigidity_proof` -/

/-- Steps 1–4 of the BCG rigidity argument: comparing the descended maps in both directions forces
equal volumes, Jacobian determinant identically `1`, pointwise tangent isometry, and injectivity of
`B₁₂.f`. -/
private theorem descendedBCG_jac_one_and_inj (hm : 2 ≤ m)
    {g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)}
    (B₁₂ : DescendedBCGMap g₁ g₂) (B₂₁ : DescendedBCGMap g₂ g₁) :
    (∀ (x : WithMetric g₁.metric) (v : TangentSpace (𝓡 (m + 1)) x),
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.f x v‖ = ‖v‖) ∧
    Function.Injective B₁₂.f := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ₁ := riemannianVolume (𝓡 (m + 1)) (WithMetric g₁.metric)
  let μ₂ := riemannianVolume (𝓡 (m + 1)) (WithMetric g₂.metric)
  have _ : Nonempty (WithMetric g₁.metric) :=
    ⟨WithMetric.toWithMetric g₁.metric (Classical.arbitrary M)⟩
  have _ : Nonempty (WithMetric g₂.metric) :=
    ⟨WithMetric.toWithMetric g₂.metric (Classical.arbitrary M)⟩
  have _ : RegularSpace (WithMetric g₁.metric) :=
    (WithMetric.homeomorph g₁.metric).isInducing.regularSpace
  have _ : RegularSpace (WithMetric g₂.metric) :=
    (WithMetric.homeomorph g₂.metric).isInducing.regularSpace
  have _ : T2Space (WithMetric g₁.metric) :=
    (WithMetric.homeomorph g₁.metric).symm.t2Space
  have _ : T2Space (WithMetric g₂.metric) :=
    (WithMetric.homeomorph g₂.metric).symm.t2Space
  -- Step 1: Total volume equality `μ₁ univ = μ₂ univ` and `∫⁻ J = μ₁ univ`.
  have hle_fwd : μ₂ univ ≤ ∫⁻ x, ENNReal.ofReal (riemannianJacDet B₁₂.f x) ∂μ₁ := by
    have h := riemannianVolume_image_le_setLIntegral B₁₂.contMDiff_f B₁₂.cont_jac
      B₁₂.jac_chart_eq MeasurableSet.univ
    simpa [B₁₂.surj_f.range_eq] using h
  have hJ_le : ∫⁻ x, ENNReal.ofReal (riemannianJacDet B₁₂.f x) ∂μ₁ ≤ μ₁ univ := by
    calc ∫⁻ x, ENNReal.ofReal (riemannianJacDet B₁₂.f x) ∂μ₁
        ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ₁ :=
            lintegral_mono fun x ↦ by
              simpa using ENNReal.ofReal_le_ofReal (B₁₂.jac_le_one x)
      _ = μ₁ univ := by simp
  have hle_bwd : μ₁ univ ≤ μ₂ univ := by
    have h := riemannianVolume_image_le_setLIntegral B₂₁.contMDiff_f B₂₁.cont_jac
      B₂₁.jac_chart_eq MeasurableSet.univ
    rw [image_univ, B₂₁.surj_f.range_eq, Measure.restrict_univ] at h
    exact h.trans (by
      calc ∫⁻ y, ENNReal.ofReal (riemannianJacDet B₂₁.f y) ∂μ₂
          ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂μ₂ :=
              lintegral_mono fun y ↦ by
                simpa using ENNReal.ofReal_le_ofReal (B₂₁.jac_le_one y)
        _ = μ₂ univ := by simp)
  have hvol_eq : μ₁ univ = μ₂ univ := le_antisymm hle_bwd (hle_fwd.trans hJ_le)
  have hJ_eq_vol : ∫⁻ x, ENNReal.ofReal (riemannianJacDet B₁₂.f x) ∂μ₁ = μ₁ univ :=
    le_antisymm hJ_le (hvol_eq.symm ▸ hle_fwd)
  -- Step 2: `riemannianJacDet B₁₂.f x = 1` everywhere via `lintegral_riemannianVolume_pos`.
  have hJ_one : ∀ x : WithMetric g₁.metric, riemannianJacDet B₁₂.f x = 1 := by
    have hmeas : Measurable (fun x ↦ ENNReal.ofReal (riemannianJacDet B₁₂.f x)) :=
      ENNReal.measurable_ofReal.comp B₁₂.cont_jac.measurable
    have hsum : (∫⁻ x, ENNReal.ofReal (riemannianJacDet B₁₂.f x) ∂μ₁) +
        ∫⁻ x, ENNReal.ofReal (1 - riemannianJacDet B₁₂.f x) ∂μ₁ = μ₁ univ := by
      rw [← lintegral_add_left hmeas]
      have hpt : ∀ x, ENNReal.ofReal (riemannianJacDet B₁₂.f x) +
          ENNReal.ofReal (1 - riemannianJacDet B₁₂.f x) = 1 := fun x ↦ by
        rw [← ENNReal.ofReal_add (B₁₂.jac_nonneg x) (sub_nonneg.mpr (B₁₂.jac_le_one x)),
          add_sub_cancel, ENNReal.ofReal_one]
      simp [hpt]
    rw [hJ_eq_vol] at hsum
    have hzero : ∫⁻ x, ENNReal.ofReal (1 - riemannianJacDet B₁₂.f x) ∂μ₁ = 0 :=
      (ENNReal.add_right_inj (measure_lt_top μ₁ univ).ne).mp (by simpa using hsum)
    intro x
    refine le_antisymm (B₁₂.jac_le_one x) ?_
    by_contra hlt
    have hpos : 0 < 1 - riemannianJacDet B₁₂.f x := sub_pos.mpr (not_le.mp hlt)
    have hgt := TauCeti.lintegral_riemannianVolume_pos (I := 𝓡 (m + 1))
      (continuous_const.sub B₁₂.cont_jac) ⟨x, hpos⟩
    exact hgt.ne' hzero
  -- Step 3: `B₁₂.f` is a pointwise linear isometry, hence a `C¹` local diffeomorphism and open map.
  have hf_norm : ∀ (x : WithMetric g₁.metric) (v : TangentSpace (𝓡 (m + 1)) x),
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.f x v‖ = ‖v‖ := by
    intro x v
    obtain ⟨ψ, e₁, e₂, D, hD, hDeq⟩ := B₁₂.bcg_diff x
    have hdet1 : |D.det| = 1 := by
      have hEq := chartVolumeDensity_mul_abs_det_eq
        (mem_chart_source E x) (mem_chart_source E (B₁₂.f x)) e₁ e₂ D hD
      have hρ_pos : 0 < chartVolumeDensity (I := 𝓡 (m + 1)) x x :=
        chartVolumeDensity_pos (I := 𝓡 (m + 1)) x
          (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source E x)
      have h1 : riemannianJacDet B₁₂.f x = |D.det| := by
        rw [riemannianJacDet, hEq, mul_div_cancel_right₀ _ hρ_pos.ne']
      exact h1.symm.trans (hJ_one x)
    have hD_iso := bcg_isometry_of_abs_det_eq_one hm ψ D hDeq hdet1
    have hv := hD (e₁.symm v)
    rw [e₁.apply_symm_apply] at hv
    rw [hv, e₂.norm_map, hD_iso, e₁.symm.norm_map]
  have hf_loc : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) 1 B₁₂.f :=
    isLocalDiffeomorph_of_mfderiv_eq B₁₂.contMDiff_f le_rfl fun x ↦ by
      let T := (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.f x).toLinearMap
      have hinj : Function.Injective T := fun u v huv ↦ by
        change (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.f x) u =
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.f x) v at huv
        have hn := hf_norm x (u - v)
        rw [map_sub, huv, sub_self, norm_zero] at hn
        exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
      have hsurj : Function.Surjective T :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
      exact ⟨(LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hf_open : IsOpenMap B₁₂.f := hf_loc.isLocalHomeomorph.isOpenMap
  -- Step 4: `B₁₂.f` is injective via the `U₁ᶜ` volume contradiction.
  have hf_inj : Function.Injective B₁₂.f := by
    intro x₁ x₂ hfx
    by_contra hne
    obtain ⟨O₁, O₂, hO₁, hO₂, hx₁O₁, hx₂O₂, hdisj⟩ := t2_separation hne
    let W : Set (WithMetric g₂.metric) := B₁₂.f '' O₁ ∩ B₁₂.f '' O₂
    have hW_open : IsOpen W := (hf_open O₁ hO₁).inter (hf_open O₂ hO₂)
    let U₁ : Set (WithMetric g₁.metric) := O₁ ∩ B₁₂.f ⁻¹' W
    have hU₁_open : IsOpen U₁ := hO₁.inter (hW_open.preimage B₁₂.contMDiff_f.continuous)
    have hx₁U₁ : x₁ ∈ U₁ := ⟨hx₁O₁, ⟨x₁, hx₁O₁, rfl⟩, ⟨x₂, hx₂O₂, hfx.symm⟩⟩
    have hO₂_sub : O₂ ⊆ U₁ᶜ := fun z hz hmem ↦ Set.disjoint_left.mp hdisj hmem.1 hz
    have himg_compl : B₁₂.f '' U₁ᶜ = univ := by
      refine eq_univ_of_forall fun y ↦ ?_
      by_cases hyW : y ∈ W
      · obtain ⟨z, hzO₂, rfl⟩ := hyW.2
        exact ⟨z, hO₂_sub hzO₂, rfl⟩
      · obtain ⟨z, rfl⟩ := B₁₂.surj_f y
        exact ⟨z, fun hzU ↦ hyW hzU.2, rfl⟩
    have hle_compl : μ₂ univ ≤ μ₁ U₁ᶜ := by
      have h := riemannianVolume_image_le_setLIntegral B₁₂.contMDiff_f B₁₂.cont_jac
        B₁₂.jac_chart_eq hU₁_open.isClosed_compl.measurableSet
      rw [himg_compl] at h
      simpa [hJ_one] using h
    have hU₁_pos : 0 < μ₁ U₁ := hU₁_open.measure_pos μ₁ ⟨x₁, hx₁U₁⟩
    have hadd : μ₁ U₁ + μ₁ U₁ᶜ = μ₁ univ := measure_add_measure_compl hU₁_open.measurableSet
    have hlt : μ₁ U₁ᶜ < μ₁ univ := by
      rw [← hadd]
      have h := ENNReal.add_lt_add_right
        (ne_top_of_le_ne_top (measure_lt_top μ₁ univ).ne (measure_mono (subset_univ U₁ᶜ)))
        hU₁_pos
      rwa [zero_add] at h
    exact not_lt_of_ge (hvol_eq ▸ hle_compl) hlt
  exact ⟨hf_norm, hf_inj⟩

omit [CompactSpace M] in
/-- Step 5 of the BCG rigidity argument: an injective descended map with pointwise isometric
differential lifts to an element of `LorentzGroup m`. -/
private theorem descendedBCG_exists_lorentz
    {g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)}
    (B₁₂ : DescendedBCGMap g₁ g₂)
    (hf_norm : ∀ (x : WithMetric g₁.metric) (v : TangentSpace (𝓡 (m + 1)) x),
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.f x v‖ = ‖v‖)
    (hf_inj : Function.Injective B₁₂.f) :
    ∃ A₀ : LorentzGroup m, ∀ x : HypSpace m, B₁₂.F x = A₀ • x := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hF_inj : Function.Injective B₁₂.F := by
    intro p q hFpq
    have hcov_eq : B₁₂.liftData.cov₁ p = B₁₂.liftData.cov₁ q :=
      hf_inj (by rw [B₁₂.covers p, B₁₂.covers q, hFpq])
    obtain ⟨γ, hγp, hγcov⟩ :=
      IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
        B₁₂.liftData.isCov₁ B₁₂.liftData.isCov₁ rfl hcov_eq.symm
    obtain ⟨A, hA, -⟩ := existsUnique_lorentzGroup_of_deck B₁₂.liftData.isLocalIso₁ γ hγcov
    have hA_deck : ∀ z, B₁₂.liftData.cov₁ (A • z) = B₁₂.liftData.cov₁ z := fun z ↦ by
      rw [← hA z]; exact congrFun hγcov z
    obtain ⟨B, hB_deck, hAB⟩ := B₁₂.liftData.deckMap A hA_deck
    have hAp : A • p = q := by rw [← hA p]; exact hγp
    have hB_fix : B.toIsom (B₁₂.F p) = id (B₁₂.F p) := by
      simp only [LorentzGroup.toIsom_apply, id_eq]
      rw [← B₁₂.equivariant A B hAB p, hAp, hFpq]
    have hB_eq : (B.toIsom : HypSpace m → HypSpace m) = id :=
      B₁₂.liftData.isCov₂.eq_of_comp_eq B.toIsom.toDiffeomorph.continuous
        continuous_id (funext fun y ↦ by simpa [LorentzGroup.toIsom_apply] using hB_deck y)
        (B₁₂.F p) hB_fix
    have hlift_eq : B₁₂.liftData.lift q = B₁₂.liftData.lift p := by
      rw [← hAp, hAB p]
      simpa [LorentzGroup.toIsom_apply] using congrFun hB_eq (B₁₂.liftData.lift p)
    exact (B₁₂.liftData.lift.injective hlift_eq).symm
  have hF_norm : ∀ (p : HypSpace m) (v : TangentSpace (𝓡 (m + 1)) p),
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.F p v‖ = ‖v‖ := by
    intro p v
    have hcomp : B₁₂.f ∘ B₁₂.liftData.cov₁ = B₁₂.liftData.cov₂ ∘ B₁₂.F := funext B₁₂.covers
    have hmd_f := B₁₂.contMDiff_f.mdifferentiable one_ne_zero (B₁₂.liftData.cov₁ p)
    have hmd_c1 := B₁₂.liftData.isLocalIso₁.mdifferentiableAt p
    have hmd_c2 := B₁₂.liftData.isLocalIso₂.mdifferentiableAt (B₁₂.F p)
    have hmd_F := B₁₂.contMDiff_F.mdifferentiable one_ne_zero p
    have hnorm_c : ∀ (N : Type uM) [TopologicalSpace N]
        [ChartedSpace E N] [IsManifold (𝓡 (m + 1)) ∞ N]
        [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 (m + 1)) y)]
        {φ : HypSpace m → N} (hφ : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) φ)
        (a : HypSpace m) (w : TangentSpace (𝓡 (m + 1)) a),
        ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) φ a w‖ = ‖w‖ := fun _ _ _ _ _ _ hφ a w ↦ by
      have hsq := hφ.inner_mfderiv a w w
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    have hnorm_eq :
        ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (B₁₂.f ∘ B₁₂.liftData.cov₁) p v‖ =
        ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (B₁₂.liftData.cov₂ ∘ B₁₂.F) p v‖ := by
      rw [hcomp]
    rw [mfderiv_comp_apply p hmd_f hmd_c1, hf_norm, hnorm_c _ B₁₂.liftData.isLocalIso₁ p v,
      mfderiv_comp_apply p hmd_c2 hmd_F, hnorm_c _ B₁₂.liftData.isLocalIso₂ (B₁₂.F p)] at hnorm_eq
    exact hnorm_eq.symm
  have hF_loc : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) 1 B₁₂.F :=
    isLocalDiffeomorph_of_mfderiv_eq B₁₂.contMDiff_F le_rfl fun p ↦ by
      let T := (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.F p).toLinearMap
      have hinj : Function.Injective T := fun u v huv ↦ by
        change (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.F p) u =
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B₁₂.F p) v at huv
        have hn := hF_norm p (u - v)
        rw [map_sub, huv, sub_self, norm_zero] at hn
        exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
      have hsurj : Function.Surjective T :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
      exact ⟨(LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let ΦF : HypSpace m ≃ₘ^1⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ HypSpace m :=
    hF_loc.diffeomorphOfBijective ⟨hF_inj, B₁₂.surj_F⟩
  have hΦF_coe : (ΦF : HypSpace m → HypSpace m) = B₁₂.F :=
    hF_loc.coe_diffeomorphOfBijective ⟨hF_inj, B₁₂.surj_F⟩
  have hcomp_id : (ΦF : HypSpace m → HypSpace m) ∘ ΦF.symm = id := funext ΦF.apply_symm_apply
  have hF_dist : ∀ x y : HypSpace m, hypDist (B₁₂.F x) (B₁₂.F y) = hypDist x y := by
    have hsymm_norm : ∀ (q : HypSpace m) (w : TangentSpace (𝓡 (m + 1)) q),
        ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) ΦF.symm q w‖ = ‖w‖ := fun q w ↦ by
      have hcomp_eq :
          ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
            ((ΦF : HypSpace m → HypSpace m) ∘ ΦF.symm) q w‖ = ‖w‖ := by
        rw [hcomp_id, mfderiv_id]
        rfl
      rw [mfderiv_comp_apply q (ΦF.contMDiff.mdifferentiable one_ne_zero _)
        (ΦF.symm.contMDiff.mdifferentiable one_ne_zero q)] at hcomp_eq
      have h2 : ∀ (g : HypSpace m → HypSpace m), g = B₁₂.F →
          ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) g (ΦF.symm q)
            (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) ΦF.symm q w)‖ =
          ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) ΦF.symm q w‖ := by
        rintro _ rfl
        exact hF_norm _ _
      exact (h2 ΦF hΦF_coe).symm.trans hcomp_eq
    intro x y
    refine le_antisymm
      (hypDist_le_of_norm_mfderiv_le_one B₁₂.contMDiff_F (fun a v ↦ (hF_norm a v).le) x y) ?_
    have h := hypDist_le_of_norm_mfderiv_le_one ΦF.symm.contMDiff
      (fun a v ↦ (hsymm_norm a v).le) (B₁₂.F x) (B₁₂.F y)
    have hx : ΦF.symm (B₁₂.F x) = x := by rw [← hΦF_coe]; exact ΦF.symm_apply_apply x
    have hy : ΦF.symm (B₁₂.F y) = y := by rw [← hΦF_coe]; exact ΦF.symm_apply_apply y
    rwa [hx, hy] at h
  exact exists_lorentzGroup_of_hypDist_eq B₁₂.F hF_dist

omit [CompactSpace M] in
/-- Tautological Riemannian isometry between `WithMetric g.metric` and `M` equipped with
`g.metric`. -/
private def withMetricRiemannianIsometry (g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) :
    @RiemannianIsometry (EuclideanSpace ℝ (Fin (m + 1))) _ _ (EuclideanSpace ℝ (Fin (m + 1))) _
      (EuclideanSpace ℝ (Fin (m + 1))) _ _ (EuclideanSpace ℝ (Fin (m + 1))) _
      (𝓡 (m + 1)) (𝓡 (m + 1)) (WithMetric g.metric) M _ _ inferInstance _ _
      ⟨g.metric.toRiemannianMetric⟩ :=
  @RiemannianIsometry.mk _ _ _ _ _ _ _ _ _ _ (𝓡 (m + 1)) (𝓡 (m + 1)) (WithMetric g.metric) M _ _
    inferInstance _ _ ⟨g.metric.toRiemannianMetric⟩ (WithMetric.diffeomorph g.metric ∞)
    fun x u v ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 (m + 1)) y) :=
        ⟨g.metric.toRiemannianMetric⟩
      have h : ∀ (φ : WithMetric g.metric → M), φ = WithMetric.ofWithMetric →
          ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) φ x u, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) φ x v⟫_ℝ =
            ⟪u, v⟫_ℝ := by
        rintro _ rfl
        exact (WithMetric.inner_def (g := g.metric) x u v).symm
      exact h (WithMetric.diffeomorph g.metric ∞) (WithMetric.coe_diffeomorph (g := g.metric) ∞)

/-- Reduced Mostow rigidity for compact connected manifolds modeled on `𝓡 (m + 1)` (`2 ≤ m`). -/
private theorem exists_hyperbolic_isometry_reduced (hm : 2 ≤ m)
    (g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) :
    Nonempty (HyperbolicMetric.Isometry g₁ g₂) := by
  obtain ⟨B₁₂⟩ := exists_descendedBCGMap hm g₁ g₂
  obtain ⟨B₂₁⟩ := exists_descendedBCGMap hm g₂ g₁
  obtain ⟨hf_norm, hf_inj⟩ := descendedBCG_jac_one_and_inj hm B₁₂ B₂₁
  obtain ⟨A₀, hA₀⟩ := descendedBCG_exists_lorentz B₁₂ hf_norm hf_inj
  -- Upgrade `B₁₂.f` to a `C^∞` `HyperbolicMetric.Isometry g₁ g₂`.
  have _ : Nonempty (HypSpace m) := ⟨hypOrigin m⟩
  have _ : PreconnectedSpace (WithMetric g₁.metric) :=
    ((WithMetric.homeomorph g₁.metric).connectedSpace_iff.mpr
      ‹ConnectedSpace M›).toPreconnectedSpace
  have _ : PreconnectedSpace (WithMetric g₂.metric) :=
    ((WithMetric.homeomorph g₂.metric).connectedSpace_iff.mpr
      ‹ConnectedSpace M›).toPreconnectedSpace
  have hloc₁ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B₁₂.liftData.cov₁ :=
    isLocalDiffeomorph_of_mfderiv_eq B₁₂.liftData.isLocalIso₁.contMDiff (by simp)
      fun p ↦ B₁₂.liftData.isLocalIso₁.isInvertible_mfderiv p
  have hloc₂ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B₁₂.liftData.cov₂ :=
    isLocalDiffeomorph_of_mfderiv_eq B₁₂.liftData.isLocalIso₂.contMDiff (by simp)
      fun p ↦ B₁₂.liftData.isLocalIso₂.isInvertible_mfderiv p
  let fEquiv : WithMetric g₁.metric ≃ WithMetric g₂.metric :=
    Equiv.ofBijective B₁₂.f ⟨hf_inj, B₁₂.surj_f⟩
  have hf_smooth : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ fEquiv :=
    (hloc₁.contMDiff_comp_iff B₁₂.liftData.isCov₁.surjective le_rfl).mp (by
      have hcomp : (fEquiv : WithMetric g₁.metric → WithMetric g₂.metric) ∘ B₁₂.liftData.cov₁ =
          B₁₂.liftData.cov₂ ∘ A₀.toIsom := funext fun p ↦ by
        change B₁₂.f (B₁₂.liftData.cov₁ p) = B₁₂.liftData.cov₂ (A₀.toIsom p)
        rw [B₁₂.covers, hA₀, LorentzGroup.toIsom_apply]
      rw [hcomp]
      exact B₁₂.liftData.isLocalIso₂.contMDiff.comp A₀.toIsom.contMDiff_toFun)
  have hf_symm_smooth : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ fEquiv.symm :=
    (hloc₂.contMDiff_comp_iff B₁₂.liftData.isCov₂.surjective le_rfl).mp (by
      have hcomp : (fEquiv.symm : WithMetric g₂.metric → WithMetric g₁.metric) ∘ B₁₂.liftData.cov₂ =
          B₁₂.liftData.cov₁ ∘ A₀⁻¹.toIsom := funext fun q ↦ by
        apply fEquiv.injective
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        symm
        change B₁₂.f (B₁₂.liftData.cov₁ (A₀⁻¹.toIsom q)) = B₁₂.liftData.cov₂ q
        rw [LorentzGroup.toIsom_apply, B₁₂.covers, hA₀, smul_inv_smul]
      rw [hcomp]
      exact B₁₂.liftData.isLocalIso₁.contMDiff.comp A₀⁻¹.toIsom.contMDiff_toFun)
  let ΦW : WithMetric g₁.metric ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ WithMetric g₂.metric :=
    { toEquiv := fEquiv
      contMDiff_toFun := hf_smooth
      contMDiff_invFun := hf_symm_smooth }
  have hΦW_inner : ∀ (x : WithMetric g₁.metric) (u v : TangentSpace (𝓡 (m + 1)) x),
      ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) ΦW x u, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) ΦW x v⟫_ℝ =
        ⟪u, v⟫_ℝ := fun x u v ↦ by
    have hnorm : ∀ w : TangentSpace (𝓡 (m + 1)) x,
        ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) ΦW x w‖ = ‖w‖ := hf_norm x
    have hadd := congrArg (· ^ 2) (hnorm (u + v))
    have hsub := congrArg (· ^ 2) (hnorm (u - v))
    rw [map_add, norm_add_sq_real, norm_add_sq_real] at hadd
    rw [map_sub, norm_sub_sq_real, norm_sub_sq_real] at hsub
    linarith
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let ΨW : RiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1))
      (WithMetric g₁.metric) (WithMetric g₂.metric) :=
    ⟨ΦW, hΦW_inner⟩
  let Θ₀ := @RiemannianIsometry.symm
    E _ _ E _ (𝓡 (m + 1)) (WithMetric g₁.metric) _ _ inferInstance
    E _ _ E _ (𝓡 (m + 1)) M _ _ ⟨g₁.metric.toRiemannianMetric⟩
    (withMetricRiemannianIsometry g₁)
  let Θ₁ := @RiemannianIsometry.trans
    E _ _ E _ (𝓡 (m + 1)) M _ _ ⟨g₁.metric.toRiemannianMetric⟩
    E _ _ E _ (𝓡 (m + 1)) (WithMetric g₁.metric) _ _ inferInstance
    E _ _ E _ (𝓡 (m + 1)) (WithMetric g₂.metric) _ _ inferInstance
    Θ₀ ΨW
  exact ⟨@RiemannianIsometry.trans
    E _ _ E _ (𝓡 (m + 1)) M _ _ ⟨g₁.metric.toRiemannianMetric⟩
    E _ _ E _ (𝓡 (m + 1)) (WithMetric g₂.metric) _ _ inferInstance
    E _ _ E _ (𝓡 (m + 1)) M _ _ ⟨g₂.metric.toRiemannianMetric⟩
    Θ₁ (withMetricRiemannianIsometry g₂)⟩

end DescendedBCG

/-- **Mostow's strong rigidity theorem** proved under standard Lean axioms via the
Besson–Courtois–Gallot
barycenter method. -/
theorem mostow_rigidity_proof : MostowRigidity.{uE, uH, uM} :=
  fun {E H M} _ _ _ _ {I} _ _ _ _ ↦ isMostowRigid_of fun {_ _ _} hdim g₁ g₂ ↦ by
    let m : ℕ := Module.finrank ℝ E - 1
    have hm2 : 2 ≤ m := by omega
    have hfin : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [finrank_euclideanSpace_fin]
      omega
    let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (LinearEquiv.ofFinrankEq E _ hfin).toContinuousLinearEquiv
    let g₁' := ModelReduced.pullbackHyperbolicMetric I M m eE g₁
    let g₂' := ModelReduced.pullbackHyperbolicMetric I M m eE g₂
    obtain ⟨Ψ⟩ := exists_hyperbolic_isometry_reduced hm2 g₁' g₂'
    exact ⟨ModelReduced.transportIsometry I M m eE Ψ⟩

end TauCeti.Mostow

end
