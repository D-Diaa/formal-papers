/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pseudo-Riemannian Exponential Map

This module develops the pseudo-Riemannian exponential map
`g.exp : (p : M) → TangentSpace I p → M` for a smooth symmetric nondegenerate metric
`g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature without
`[RiemannianBundle]`.

## Main declarations

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.expDomain`, `exp`, `mem_expDomain_iff`,
  `exp_def`, `zero_mem_expDomain`, `exp_of_notMem_expDomain`, `maximalPseudoGeodesic_zero_vel`,
  `exp_zero`: definition and basic properties of the exponential map.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.mem_pseudoGeodesicInterval_smul_iff`,
  `maximalPseudoGeodesic_smul`, `mem_pseudoGeodesicInterval_iff_smul_mem_expDomain`, `exp_smul`:
  radial homogeneity and maximal-interval scaling.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isOpen_setOf_mem_pseudoGeodesicInterval`,
  `contMDiffOn_maximalPseudoGeodesic`, `isOpen_setOf_mem_expDomain`,
  `contMDiffOn_exp_tangentBundle`, `isOpen_expDomain`, `contMDiffOn_exp_comp`,
  `contMDiffAt_exp_comp`, `contMDiffOn_exp`: smoothness of the geodesic flow and exponential map.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.mfderiv_exp_comp_apply_zero`,
  `mfderiv_exp_comp_zero`, `isLocalDiffeomorphAt_exp_comp_zero`, `mfderiv_exp_zero`,
  `isLocalDiffeomorphAt_exp_zero`, `curveVelocity_exp_smul_zero`,
  `contMDiffOn_prodMk_proj_exp`, `mfderiv_prodMk_proj_exp_zeroSection_apply`,
  `isLocalDiffeomorphAt_prodMk_proj_exp_zeroSection`: differentials at `0` and the variable-base
  local diffeomorphism `(x, v) ↦ (x, g.exp x v)` at the zero section.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The natural domain of the pseudo-Riemannian exponential map of `g` at `p`: those tangent
vectors `v ∈ T_p M` whose maximal geodesic from `p` with initial velocity `v` is defined at `1`. -/
def expDomain (p : M) : Set (TangentSpace I p) :=
  {v | (1 : ℝ) ∈ g.pseudoGeodesicInterval p v}

/-- The **pseudo-Riemannian exponential map** of `g` at `p`: the point reached at time `1` by
the maximal geodesic of `g` starting at `p` with initial velocity `v`. -/
def exp (p : M) (v : TangentSpace I p) : M :=
  g.maximalPseudoGeodesic p v 1

variable {g}

@[simp] theorem mem_expDomain_iff {p : M} {v : TangentSpace I p} :
    v ∈ g.expDomain p ↔ (1 : ℝ) ∈ g.pseudoGeodesicInterval p v := by rfl

theorem exp_def (p : M) (v : TangentSpace I p) :
    g.exp p v = g.maximalPseudoGeodesic p v 1 := by rfl

/-- On any smooth manifold, `0` lies in the exponential domain at every point. -/
theorem zero_mem_expDomain (p : M) : (0 : TangentSpace I p) ∈ g.expDomain p := by
  refine ⟨fun _ ↦ p, -1, 2, ⟨g.isPseudoGeodesicCurveOn_const (uniqueDiffOn_Ioo _ _) p,
    by norm_num, TotalSpace.ext rfl (heq_of_eq ?_)⟩, by norm_num⟩
  rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (by norm_num)), curveVelocity_const]

section Homogeneity

variable [I.Boundaryless]

/-- Outside its natural domain, `g.exp p` takes the junk value `p`. -/
@[simp] theorem exp_of_notMem_expDomain {p : M} {v : TangentSpace I p}
    (hv : v ∉ g.expDomain p) : g.exp p v = p := by
  rw [exp_def, maximalPseudoGeodesic_def, maximalIntegralCurve_eq_of_not_mem (by
    rw [g.maximalIntegralCurveInterval_geodesicSpray]; exact mt mem_expDomain_iff.2 hv)]

variable [T2Space M]

/-- The maximal geodesic with zero initial velocity is identically constant. -/
@[simp] theorem maximalPseudoGeodesic_zero_vel (p : M) (t : ℝ) :
    g.maximalPseudoGeodesic p 0 t = p := by
  let a := min (-1 : ℝ) (t - 1); let b := max (1 : ℝ) (t + 1)
  have h0 : (0 : ℝ) ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
  have ht : t ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have hconst : g.IsPseudoGeodesicCurveOnFrom (fun _ : ℝ ↦ p) (Ioo a b) p 0 :=
    ⟨g.isPseudoGeodesicCurveOn_const (uniqueDiffOn_Ioo a b) p, h0, TotalSpace.ext rfl
      (heq_of_eq (by rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0),
        curveVelocity_const]))⟩
  exact ((g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p 0).mono (uniqueDiffOn_Ioo a b)
    (fun _ hs ↦ ⟨fun _ ↦ p, a, b, hconst, hs⟩) h0).eqOn_of_inter hconst
      ⟨by simpa using ht.1, by simpa using ht.2⟩

/-- The pseudo-Riemannian exponential map sends `0` to the base point `p`. -/
@[simp] theorem exp_zero (p : M) : g.exp p 0 = p :=
  g.maximalPseudoGeodesic_zero_vel p 1

private lemma exists_Ioo_subset_of_ordConnected {u : Set ℝ} (hu : IsOpen u)
    (hconn : u.OrdConnected) (h0 : (0 : ℝ) ∈ u) {t : ℝ} (ht : t ∈ u) :
    ∃ a b : ℝ, (0 : ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ u := by
  obtain ⟨ε₀, _, hb₀⟩ := Metric.isOpen_iff.mp hu 0 h0
  obtain ⟨ε, _, hb⟩ := Metric.isOpen_iff.mp hu t ht
  refine ⟨min (-ε₀ / 2) (t - ε / 2), max (ε₀ / 2) (t + ε / 2),
    ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩,
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩,
    Ioo_subset_Icc_self.trans (hconn.out ?_ ?_)⟩
  · rcases min_cases (-ε₀ / 2) (t - ε / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · exact hb₀ (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)
    · exact hb (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)
  · rcases max_cases (ε₀ / 2) (t + ε / 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · exact hb₀ (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)
    · exact hb (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)

omit [I.Boundaryless] [T2Space M] in
private lemma ordConnected_preimage_mul {s : Set ℝ} (hs : s.OrdConnected) (c : ℝ) :
    {r : ℝ | c * r ∈ s}.OrdConnected := ⟨fun _ hr₁ _ hr₂ _ hr ↦ by
  rcases lt_or_ge c 0 with hc | hc
  · exact hs.out hr₂ hr₁
      ⟨mul_le_mul_of_nonpos_left hr.2 hc.le, mul_le_mul_of_nonpos_left hr.1 hc.le⟩
  · exact hs.out hr₁ hr₂ ⟨mul_le_mul_of_nonneg_left hr.1 hc, mul_le_mul_of_nonneg_left hr.2 hc⟩⟩

omit [I.Boundaryless] [T2Space M] in
private lemma mem_pseudoGeodesicInterval_smul_of_mul_mem {p : M} {v : TangentSpace I p}
    {c t : ℝ} (hct : c * t ∈ g.pseudoGeodesicInterval p v) :
    t ∈ g.pseudoGeodesicInterval p (c • v) := by
  obtain ⟨γ, a, b, hγ, hct'⟩ := hct
  obtain ⟨lo, hi, h0', ht', hsub⟩ := exists_Ioo_subset_of_ordConnected
    (isOpen_Ioo.preimage (continuous_const.mul continuous_id))
    (ordConnected_preimage_mul ordConnected_Ioo c) (by simpa using hγ.zero_mem) hct'
  exact ⟨γ ∘ fun r : ℝ ↦ c * r, lo, hi,
    hγ.comp_mul_left c (uniqueDiffOn_Ioo lo hi) (fun _ hr ↦ hsub hr) h0', ht'⟩

omit [I.Boundaryless] [T2Space M] in
/-- **Scaling of maximal geodesic intervals.** For `c ≠ 0`, `t` belongs to the maximal geodesic
interval of `c • v` iff `c * t` belongs to that of `v`. -/
theorem mem_pseudoGeodesicInterval_smul_iff {p : M} {v : TangentSpace I p}
    {c : ℝ} (hc : c ≠ 0) {t : ℝ} :
    t ∈ g.pseudoGeodesicInterval p (c • v) ↔ c * t ∈ g.pseudoGeodesicInterval p v := by
  refine ⟨fun ht ↦ ?_, mem_pseudoGeodesicInterval_smul_of_mul_mem⟩
  have h := mem_pseudoGeodesicInterval_smul_of_mul_mem (c := c⁻¹) (v := c • v) (t := c * t)
    (by rwa [inv_mul_cancel_left₀ hc])
  rwa [inv_smul_smul₀ hc] at h

/-- **Homogeneity of maximal geodesics.** On the maximal interval of `c • v`, rescaling the
initial velocity by `c` scales the time parameter by `c`. -/
theorem maximalPseudoGeodesic_smul {p : M} {v : TangentSpace I p} {c t : ℝ}
    (ht : t ∈ g.pseudoGeodesicInterval p (c • v)) :
    g.maximalPseudoGeodesic p (c • v) t = g.maximalPseudoGeodesic p v (c * t) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hct := (g.mem_pseudoGeodesicInterval_smul_iff hc).mp ht
    obtain ⟨lo, hi, h0', ht', hsub⟩ := exists_Ioo_subset_of_ordConnected
      ((g.isOpen_pseudoGeodesicInterval p (c • v)).inter
        ((g.isOpen_pseudoGeodesicInterval p v).preimage (continuous_const.mul continuous_id)))
      ⟨fun _ hr₁ _ hr₂ _ hr ↦ ⟨(g.ordConnected_pseudoGeodesicInterval p (c • v)).out hr₁.1 hr₂.1 hr,
        (ordConnected_preimage_mul (g.ordConnected_pseudoGeodesicInterval p v) c).out
          hr₁.2 hr₂.2 hr⟩⟩
      ⟨g.zero_mem_pseudoGeodesicInterval, by simp⟩ ⟨ht, hct⟩
    exact ((g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p (c • v)).mono
      (uniqueDiffOn_Ioo lo hi) (fun _ hr ↦ (hsub hr).1) h0').eqOn_of_inter
      ((g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p v).comp_mul_left c
        (uniqueDiffOn_Ioo lo hi) (fun _ hr ↦ (hsub hr).2) h0')
      ⟨by simpa using ht'.1, by simpa using ht'.2⟩

omit [T2Space M] in
/-- A time `t` lies in the maximal geodesic interval of `v` iff `t • v ∈ g.expDomain p`. -/
theorem mem_pseudoGeodesicInterval_iff_smul_mem_expDomain {p : M} {v : TangentSpace I p}
    {t : ℝ} : t ∈ g.pseudoGeodesicInterval p v ↔ t • v ∈ g.expDomain p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [g.zero_mem_pseudoGeodesicInterval, g.zero_mem_expDomain p]
  · rw [mem_expDomain_iff, g.mem_pseudoGeodesicInterval_smul_iff ht, mul_one]

/-- **Radial homogeneity of the exponential map.** For every `t : ℝ`,
`g.exp p (t • v) = g.maximalPseudoGeodesic p v t`. -/
theorem exp_smul (p : M) (v : TangentSpace I p) (t : ℝ) :
    g.exp p (t • v) = g.maximalPseudoGeodesic p v t := by
  by_cases ht : t ∈ g.pseudoGeodesicInterval p v
  · rw [exp_def, g.maximalPseudoGeodesic_smul
      (mem_expDomain_iff.1 (mem_pseudoGeodesicInterval_iff_smul_mem_expDomain.1 ht)), mul_one]
  · rw [exp_of_notMem_expDomain (mt mem_pseudoGeodesicInterval_iff_smul_mem_expDomain.mpr ht),
      maximalPseudoGeodesic_def, maximalIntegralCurve_eq_of_not_mem (by
        rwa [g.maximalIntegralCurveInterval_geodesicSpray])]

/-- The domain of the maximal geodesic flow is open in `TM × ℝ`. -/
theorem isOpen_setOf_mem_pseudoGeodesicInterval :
    IsOpen {q : TangentBundle I M × ℝ | q.2 ∈ g.pseudoGeodesicInterval q.1.proj q.1.2} := by
  convert isOpen_maximalIntegralCurveFlowDomain g.contMDiff_one_geodesicSpray using 1
  ext ⟨z, t⟩; rw [mem_maximalIntegralCurveFlowDomain, g.maximalIntegralCurveInterval_geodesicSpray]
  rfl

/-- Maximal pseudo-Riemannian geodesics depend smoothly on initial data and time on the flow
domain. -/
theorem contMDiffOn_maximalPseudoGeodesic :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : TangentBundle I M × ℝ ↦ g.maximalPseudoGeodesic q.1.proj q.1.2 q.2)
      {q | q.2 ∈ g.pseudoGeodesicInterval q.1.proj q.1.2} := by
  have heq : {q : TangentBundle I M × ℝ | q.2 ∈ g.pseudoGeodesicInterval q.1.proj q.1.2} =
      maximalIntegralCurveFlowDomain g.geodesicSpray := by
    ext ⟨z, t⟩
    rw [mem_maximalIntegralCurveFlowDomain, g.maximalIntegralCurveInterval_geodesicSpray]
    rfl
  rw [heq]
  exact ((Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (n := ∞)).comp_contMDiffOn
    (contMDiffOn_maximalIntegralCurve (I := I.tangent) (n := (⊤ : ℕ∞)) (by simp)
      g.contMDiff_geodesicSpray)).congr fun _ _ ↦ maximalPseudoGeodesic_def _ _ _

/-- The subset of `TM` where `g.exp` is defined is open. -/
theorem isOpen_setOf_mem_expDomain :
    IsOpen {z : TangentBundle I M | z.2 ∈ g.expDomain z.proj} :=
  g.isOpen_setOf_mem_pseudoGeodesicInterval.preimage (continuous_id.prodMk continuous_const)

/-- The exponential map `(x, v) ↦ g.exp x v` is smooth on its open domain in `TM`. -/
theorem contMDiffOn_exp_tangentBundle :
    ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ g.exp z.proj z.2)
      {z | z.2 ∈ g.expDomain z.proj} :=
  (g.contMDiffOn_maximalPseudoGeodesic.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun _ hz ↦ mem_expDomain_iff.1 hz).congr fun z _ ↦ exp_def z.proj z.2

/-- The natural exponential domain `g.expDomain p` is open in `T_p M`. -/
theorem isOpen_expDomain (p : M) : IsOpen (g.expDomain p) :=
  g.isOpen_setOf_mem_expDomain.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) p)

section ExpComp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composing `g.exp p` with any continuous linear map `L : F →L[ℝ] T_p M` is smooth on
`L ⁻¹' g.expDomain p`. -/
theorem contMDiffOn_exp_comp (p : M) (L : F →L[ℝ] TangentSpace I p) :
    ContMDiffOn 𝓘(ℝ, F) I ∞ (fun z : F ↦ g.exp p (L z)) (L ⁻¹' g.expDomain p) :=
  g.contMDiffOn_exp_tangentBundle.comp
    (contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := ∞)
      (((tangentSpaceCastModel I p).toContinuousLinearMap.comp L).contDiff.contMDiff) p
        |>.contMDiffOn) fun _ hz ↦ hz

/-- Composing `g.exp p` with `L : F →L[ℝ] T_p M` is smooth at every point of
`L ⁻¹' g.expDomain p`. -/
theorem contMDiffAt_exp_comp {p : M} (L : F →L[ℝ] TangentSpace I p) {z : F}
    (hz : L z ∈ g.expDomain p) :
    ContMDiffAt 𝓘(ℝ, F) I ∞ (fun y : F ↦ g.exp p (L y)) z :=
  (g.contMDiffOn_exp_comp p L z hz).contMDiffAt
    (((g.isOpen_expDomain p).preimage L.continuous).mem_nhds hz)

/-- **The differential of `z ↦ g.exp p (L z)` at `0` is `L`.** -/
@[simp] theorem mfderiv_exp_comp_apply_zero (p : M) (L : F →L[ℝ] TangentSpace I p) (v : F) :
    mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) 0 v = L v := by
  have hd : MDifferentiableAt 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) 0 :=
    (g.contMDiffAt_exp_comp L (by rw [map_zero]; exact g.zero_mem_expDomain p)).mdifferentiableAt
      (by simp)
  let B0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, F) ((0 : ℝ) • v) :=
    (NormedSpace.fromTangentSpace ((0 : ℝ) • v)).symm.toContinuousLinearMap.comp
      (((1 : ℝ →L[ℝ] ℝ).smulRight v).comp
        (NormedSpace.fromTangentSpace (0 : ℝ)).toContinuousLinearMap)
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun t : ℝ ↦ t • v) 0 B0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt
    rw [one_smul] at h; exact hasMFDerivAt_iff_hasFDerivAt.2 h
  let D0 : TangentSpace 𝓘(ℝ, F) ((0 : ℝ) • v) →L[ℝ] TangentSpace I (g.exp p (L ((0 : ℝ) • v))) :=
    (tangentSpaceCastModel I _).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel I (g.exp p (L 0))).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) 0).comp
          ((NormedSpace.fromTangentSpace (0 : F)).symm.toContinuousLinearMap.comp
            (NormedSpace.fromTangentSpace ((0 : ℝ) • v)).toContinuousLinearMap)))
  have hexp' : HasMFDerivAt 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) ((0 : ℝ) • v) D0 := by
    have hexp : HasMFDerivAt 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) 0
        (mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) 0) := hd.hasMFDerivAt
    have h0 : (0 : ℝ) • v = 0 := zero_smul ℝ v
    revert D0; rw [h0]; intro D0
    refine hexp.congr_mfderiv ?_; ext w; simp [D0]
  have hmax := g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p (L v)
  have hdom0 : g.pseudoGeodesicInterval p (L v) ∈ 𝓝 (0 : ℝ) :=
    (g.isOpen_pseudoGeodesicInterval p (L v)).mem_nhds g.zero_mem_pseudoGeodesicInterval
  have hmd0 : MDifferentiableAt 𝓘(ℝ, ℝ) I (g.maximalPseudoGeodesic p (L v)) 0 :=
    hmax.isPseudoGeodesicCurveOn.mdifferentiableOn.mdifferentiableAt hdom0
  have hvel0 : (curveVelocity I (g.maximalPseudoGeodesic p (L v)) 0 : E) = (L v : E) := by
    rw [← curveVelocityWithin_of_mem_nhds hdom0]
    exact congrArg (fun z : TangentBundle I M ↦ (z.2 : E)) hmax.initial_eq
  let A0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ]
      TangentSpace I (((fun z : F ↦ g.exp p (L z)) ∘ fun t : ℝ ↦ t • v) 0) :=
    (tangentSpaceCastModel I _).symm.toContinuousLinearMap.comp
      (((1 : ℝ →L[ℝ] ℝ).smulRight (L v : E)).comp
        (NormedSpace.fromTangentSpace (0 : ℝ)).toContinuousLinearMap)
  have hgeo : HasMFDerivAt 𝓘(ℝ, ℝ) I ((fun z : F ↦ g.exp p (L z)) ∘ fun t : ℝ ↦ t • v) 0 A0 := by
    refine (hmd0.hasMFDerivAt.congr_mfderiv ?_).congr_of_eventuallyEq_abuse
      (Eventually.of_forall fun t ↦ by simp [Function.comp_apply, g.exp_smul])
    apply ContinuousLinearMap.ext; intro r
    have h1 : (mfderiv 𝓘(ℝ, ℝ) I (g.maximalPseudoGeodesic p (L v)) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ)) : E) = (L v : E) :=
      (congrArg (fun w : TangentSpace I (g.maximalPseudoGeodesic p (L v) 0) ↦ (w : E))
        (curveVelocity_apply (γ := g.maximalPseudoGeodesic p (L v)) (t := 0)).symm).trans hvel0
    have hr : r = (NormedSpace.fromTangentSpace (0 : ℝ) r) •
        (NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ) :=
      (NormedSpace.fromTangentSpace (0 : ℝ)).injective (by simp [map_smul])
    have hlhs : (mfderiv 𝓘(ℝ, ℝ) I (g.maximalPseudoGeodesic p (L v)) 0 r : E) =
        NormedSpace.fromTangentSpace (0 : ℝ) r • (L v : E) := by
      conv_lhs => rw [hr, ContinuousLinearMap.map_smul]
      exact congrArg (NormedSpace.fromTangentSpace (0 : ℝ) r • ·) h1
    have hrhs : (A0 r : E) = NormedSpace.fromTangentSpace (0 : ℝ) r • (L v : E) := by
      change ((1 : ℝ →L[ℝ] ℝ).smulRight (L v : E)) (NormedSpace.fromTangentSpace (0 : ℝ) r) = _
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    exact hlhs.trans hrhs.symm
  have huniq := DFunLike.congr_fun (hasMFDerivAt_unique (hexp'.comp 0 hray) hgeo)
    ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
  have hB1 : B0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) =
      (NormedSpace.fromTangentSpace ((0 : ℝ) • v)).symm v := by
    apply (NormedSpace.fromTangentSpace ((0 : ℝ) • v)).injective; simp [B0]
  have hA1 : (A0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) : E) = (L v : E) := by
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (L v : E)) 1 = (L v : E)
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  have hDB1 : (D0 (B0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) : E) =
      (mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) 0 v : E) := by rw [hB1]; rfl
  rw [ContinuousLinearMap.comp_apply] at huniq
  exact hDB1.symm.trans ((congrArg (fun w ↦ (w : E)) huniq).trans hA1)

/-- The differential of `z ↦ g.exp p (L z)` at `0` equals `L` under the canonical tangent-space
identification on `F`. -/
theorem mfderiv_exp_comp_zero (p : M) (L : F →L[ℝ] TangentSpace I p) :
    mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (L z)) 0 =
      L.comp (NormedSpace.fromTangentSpace (0 : F)).toContinuousLinearMap := by
  ext v; exact g.mfderiv_exp_comp_apply_zero p L v

/-- For any continuous linear equivalence `e : F ≃L[ℝ] T_p M`, `z ↦ g.exp p (e z)` is a local
diffeomorphism at `0`. -/
theorem isLocalDiffeomorphAt_exp_comp_zero [FiniteDimensional ℝ F]
    (p : M) (e : F ≃L[ℝ] TangentSpace I p) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ (fun z : F ↦ g.exp p (e z)) 0 :=
  TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (g.contMDiffOn_exp_comp p e.toContinuousLinearMap)
    ((g.isOpen_expDomain p).preimage e.continuous)
    (by change e 0 ∈ g.expDomain p; rw [map_zero]; exact g.zero_mem_expDomain p)
    BoundarylessManifold.isInteriorPoint (by simp)
    (e := (NormedSpace.fromTangentSpace (0 : F)).trans e)
    (g.mfderiv_exp_comp_zero p e.toContinuousLinearMap).symm

end ExpComp

/-- Smoothness of `g.exp p` on `g.expDomain p` under the model identification `E ≃L[ℝ] T_p M`. -/
theorem contMDiffOn_exp (p : M) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ (fun v : E ↦ g.exp p ((tangentSpaceCastModel I p).symm v))
      ((tangentSpaceCastModel I p).symm ⁻¹' g.expDomain p) :=
  g.contMDiffOn_exp_comp p (tangentSpaceCastModel I p).symm.toContinuousLinearMap

/-- Differential of `g.exp p` at `0` under the model identification `E ≃L[ℝ] T_p M`. -/
theorem mfderiv_exp_zero (p : M) :
    mfderiv 𝓘(ℝ, E) I (fun v : E ↦ g.exp p ((tangentSpaceCastModel I p).symm v)) 0 =
      (tangentSpaceCastModel I p).symm.toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace (0 : E)).toContinuousLinearMap :=
  g.mfderiv_exp_comp_zero p (tangentSpaceCastModel I p).symm.toContinuousLinearMap

/-- `g.exp p` is a local diffeomorphism at `0` under the model identification `E ≃L[ℝ] T_p M`. -/
theorem isLocalDiffeomorphAt_exp_zero (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun v : E ↦ g.exp p ((tangentSpaceCastModel I p).symm v)) 0 :=
  g.isLocalDiffeomorphAt_exp_comp_zero p (tangentSpaceCastModel I p).symm

/-- The radial ray `t ↦ g.exp p (t • v)` leaves `p` with initial velocity `v`. -/
@[simp] theorem curveVelocity_exp_smul_zero (p : M) (v : TangentSpace I p) :
    curveVelocity I (fun t : ℝ ↦ g.exp p (t • v)) 0 = v := by
  rw [curveVelocity_apply]
  have h := g.mfderiv_exp_comp_apply_zero p ((1 : ℝ →L[ℝ] ℝ).smulRight v) (1 : ℝ)
  have hfun : (fun z : ℝ ↦ g.exp p (((1 : ℝ →L[ℝ] ℝ).smulRight v) z)) =
      fun t : ℝ ↦ g.exp p (t • v) := funext fun z ↦ by simp [ContinuousLinearMap.smulRight_apply]
  have hv1 : ((1 : ℝ →L[ℝ] ℝ).smulRight v) 1 = v := by
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  have hheq : HEq
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ g.exp p (t • v)) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1))
      (mfderiv 𝓘(ℝ, ℝ) I (fun z : ℝ ↦ g.exp p (((1 : ℝ →L[ℝ] ℝ).smulRight v) z)) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) := by rw [hfun]; exact HEq.rfl
  exact eq_of_heq (hheq.trans (heq_of_eq (h.trans hv1)))

/-- The variable-base exponential map `(x, v) ↦ (x, g.exp x v)` is smooth on its open domain in
`TM`. -/
theorem contMDiffOn_prodMk_proj_exp :
    ContMDiffOn I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, g.exp z.proj z.2))
      {z | z.2 ∈ g.expDomain z.proj} :=
  (Bundle.contMDiff_proj (TangentSpace I)).contMDiffOn.prodMk g.contMDiffOn_exp_tangentBundle

/-- The differential of `(x, v) ↦ (x, g.exp x v)` at `0_p` sends `(u, v)` to `(u, u + v)`. -/
theorem mfderiv_prodMk_proj_exp_zeroSection_apply (p : M) (u v : TangentSpace I p) :
    mfderiv I.tangent (I.prod I)
      (fun z : TangentBundle I M ↦ (z.proj, g.exp z.proj z.2))
      (zeroSection E (TangentSpace I) p)
      ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) p).symm (u, v)) = (u, u + v) := by
  set F := fun z : TangentBundle I M ↦ (z.proj, g.exp z.proj z.2)
  have hFd : MDifferentiableAt I.tangent (I.prod I) F (zeroSection E (TangentSpace I) p) :=
    ((g.contMDiffOn_prodMk_proj_exp _ (g.zero_mem_expDomain p)).contMDiffAt
      (g.isOpen_setOf_mem_expDomain.mem_nhds (g.zero_mem_expDomain p))).mdifferentiableAt (by simp)
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_eq, map_add]
  have h1 : mfderiv I.tangent (I.prod I) F (zeroSection E (TangentSpace I) p)
      (mfderiv I I.tangent (zeroSection E (TangentSpace I)) p u) = (u, u) := by
    have h := mfderiv_comp_apply p hFd (mdifferentiableAt_zeroSection ℝ _) u
    have hfun : F ∘ zeroSection E (TangentSpace I) = fun x : M ↦ (id x, id x) := by
      funext x; simp [F, zeroSection]
    rw [hfun, mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id, mfderiv_id] at h
    exact h.symm.trans (ContinuousLinearMap.prod_apply _ _ u)
  have h2 : mfderiv I.tangent (I.prod I) F (zeroSection E (TangentSpace I) p)
      ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) p).symm (0, v)) = (0, v) := by
    rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr]
    let line : ℝ → TangentBundle I M := fun t ↦ ⟨p, t • v⟩
    have hl : ContMDiff 𝓘(ℝ) I.tangent 1 line :=
      contMDiff_id.smul_totalSpace (contMDiff_const (c := (⟨p, v⟩ : TangentBundle I M)))
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) hFd (hl.mdifferentiableAt one_ne_zero)
      (by simp [line, zeroSection]) (1 : ℝ)
    have hexp : MDifferentiableAt 𝓘(ℝ) I (fun t : ℝ ↦ g.exp p (t • v)) 0 := by
      simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using
        (g.contMDiffAt_exp_comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) (z := 0)
          (by rw [map_zero]; exact g.zero_mem_expDomain p)).mdifferentiableAt (by simp)
    have hfun : F ∘ line = fun t ↦ (p, g.exp p (t • v)) := rfl
    rw [hfun, mfderiv_prodMk mdifferentiableAt_const hexp, mfderiv_const] at h
    have hv := g.curveVelocity_exp_smul_zero p v
    rw [curveVelocity_apply] at hv
    exact h.symm.trans ((ContinuousLinearMap.prod_apply _ _ 1).trans (Prod.ext (zero_apply 1) hv))
  rw [h1, h2]
  exact (Prod.mk_add_mk u 0 u v).trans (congrArg (·, u + v) (add_zero u))

/-- **Variable-base local diffeomorphism of the exponential map.** The map `(x, v) ↦ (x, g.exp x v)`
from `TM` to `M × M` is a local diffeomorphism at every point of the zero section. -/
theorem isLocalDiffeomorphAt_prodMk_proj_exp_zeroSection (p : M) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, g.exp z.proj z.2))
      (zeroSection E (TangentSpace I) p) := by
  let e := TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E) (V := TangentSpace I) p
  let A : (TangentSpace I p × TangentSpace I p) ≃L[ℝ] (TangentSpace I p × TangentSpace I p) :=
    (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _)
      (ContinuousLinearMap.id ℝ _)
  refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq g.contMDiffOn_prodMk_proj_exp
    g.isOpen_setOf_mem_expDomain
    (g.zero_mem_expDomain p) BoundarylessManifold.isInteriorPoint (by simp) (e := e.trans A) ?_
  ext w; obtain ⟨⟨u, v⟩, rfl⟩ := e.symm.surjective w
  rw [g.mfderiv_prodMk_proj_exp_zeroSection_apply]
  exact (congrArg A (e.apply_symm_apply (u, v))).trans
    ((ContinuousLinearEquiv.skewProd_apply _ _ _ (u, v)).trans (congrArg (u, ·) (add_comm v u)))

end Homogeneity

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
