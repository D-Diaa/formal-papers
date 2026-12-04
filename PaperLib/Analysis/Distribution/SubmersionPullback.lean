module

public import PaperLib.Analysis.Distribution.SubmersionPushforward
public import Mathlib.Analysis.Distribution.Support

import TauCeti.Analysis.Distribution.Support

/-!
# Pullback of Classical Distributions Along Real-Valued Smooth Submersions

This module defines the continuous linear pullback of classical distributions along a real-valued
smooth submersion `f : E → ℝ` on an open subset `Ω ⊆ E` of a finite-dimensional real normed
space equipped with an additive Haar measure `μ`:

`Distribution.submersionPullbackCLM μ f hf hmaps hsub : 𝓓'(Ω', F) →L[ℝ] 𝓓'(Ω, F)`

constructed by precomposing in the compact-convergence topology with Hörmander's fiber-integration
pushforward `TestFunction.submersionPushforwardCLM`. It satisfies:
1. Compatibility with regular distributions `Distribution.ofFun`:
   `submersionPullbackCLM ... (ofFun Ω' u volume ⊤) = ofFun Ω (u ∘ f) μ ⊤`.
2. Support localization inside `Ω`:
   `dsupport (submersionPullbackCLM ... T) ∩ Ω ⊆ f ⁻¹' dsupport T`, and when `Ω = ⊤`,
   `dsupport (submersionPullbackCLM ... T) ⊆ f ⁻¹' dsupport T`. In particular, if
   `∀ x ∈ Ω, f x ∉ dsupport T`, then `submersionPullbackCLM ... T = 0`.
3. Continuity along convergent nets in `𝓓'(Ω', F)` (`Distribution.tendsto_submersionPullbackCLM`).
4. Non-vacuity and non-triviality witnesses on `EuclideanSpace ℝ (Fin 2)` for the first
   coordinate projection `x ↦ x 0`.

All results are proved under standard Lean axioms.

## Main declarations

* `Distribution.submersionPullbackCLM`, `Distribution.submersionPullbackCLM_def`,
  `Distribution.submersionPullbackCLM_apply`: continuous linear pullback `𝓓'(Ω', F) →L[ℝ] 𝓓'(Ω, F)`
  and its evaluation formula.
* `Distribution.submersionPullbackCLM_ofFun`: compatibility with locally integrable functions
  via `Distribution.ofFun`.
* `Distribution.dsupport_submersionPullbackCLM_inter_subset`,
  `Distribution.dsupport_submersionPullbackCLM_subset_top`,
  `Distribution.notMem_dsupport_submersionPullbackCLM_of_notMem`,
  `Distribution.submersionPullbackCLM_eq_zero_of_disjoint`,
  `Distribution.submersionPullbackCLM_eq_zero_of_forall_notMem`: support inclusion and vanishing
  criteria for pulled-back distributions.
* `Distribution.tendsto_submersionPullbackCLM`: continuity along filters.
* `Distribution.submersionPullbackCLM_fst_delta_ne_zero`,
  `Distribution.dsupport_submersionPullbackCLM_fst_delta_subset`,
  `Distribution.submersionPullbackCLM_fst_const_one`: non-vacuity witnesses for first-coordinate
  projection on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer
  (1990), Theorems 6.1.2 and 6.1.5.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped CompactConvergenceCLM ContDiff Distributions Topology

namespace Distribution

section Pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {Ω' : Opens ℝ}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- Continuous linear **pullback of distributions** `𝓓'(Ω', F) →L[ℝ] 𝓓'(Ω, F)` along a
real-valued smooth submersion `f : E → ℝ`, defined by transposing
`TestFunction.submersionPushforwardCLM`. -/
def submersionPullbackCLM (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) :
    𝓓'(Ω', F) →L[ℝ] 𝓓'(Ω, F) :=
  (TestFunction.submersionPushforwardCLM μ f hf hmaps hsub).precompCompactConvergenceCLM F

/-- Definitional unfolding of `Distribution.submersionPullbackCLM`. -/
theorem submersionPullbackCLM_def (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) :
    (submersionPullbackCLM (F := F) μ f hf hmaps hsub) =
      (TestFunction.submersionPushforwardCLM μ f hf hmaps hsub).precompCompactConvergenceCLM F := by
  unfold submersionPullbackCLM; rfl

/-- Evaluation formula for `Distribution.submersionPullbackCLM`:
`submersionPullbackCLM μ f hf hmaps hsub T φ = T (TestFunction.submersionPushforwardCLM ... φ)`. -/
@[simp, grind =]
theorem submersionPullbackCLM_apply (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (T : 𝓓'(Ω', F)) (φ : 𝓓(Ω, ℝ)) :
    submersionPullbackCLM μ f hf hmaps hsub T φ =
      T (TestFunction.submersionPushforwardCLM μ f hf hmaps hsub φ) := by
  rw [submersionPullbackCLM_def]; rfl

/-- Pullback of a regular distribution `ofFun Ω' u volume ⊤` along a smooth submersion `f` agrees
with `ofFun Ω (u ∘ f) μ ⊤`. -/
theorem submersionPullbackCLM_ofFun {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) {u : ℝ → G}
    (hu : LocallyIntegrableOn u Ω' volume) :
    submersionPullbackCLM μ f hf hmaps hsub (ofFun Ω' u volume ⊤) =
      ofFun Ω (fun x ↦ u (f x)) μ ⊤ := by
  ext φ
  have hloc : LocallyIntegrableOn (fun x ↦ u (f x)) Ω μ :=
    hu.comp_submersion μ Ω.isOpen hf hmaps hsub
  rw [submersionPullbackCLM_apply, ofFun_apply hu, ofFun_apply hloc]
  exact (TestFunction.integral_smul_comp_eq_submersionPushforwardCLM μ hf hmaps hsub hu φ).symm

/-- Points `x ∈ Ω` whose image `f x` lies outside `dsupport T` lie outside the distributional
support of `submersionPullbackCLM μ f hf hmaps hsub T`. -/
theorem notMem_dsupport_submersionPullbackCLM_of_notMem (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (T : 𝓓'(Ω', F)) {x : E} (hxΩ : x ∈ Ω)
    (hxT : f x ∉ dsupport T) :
    x ∉ dsupport (submersionPullbackCLM μ f hf hmaps hsub T) := by
  obtain ⟨U, hUvan, hUopen, hfxU⟩ := (notMem_dsupport_iff (f x)).1 hxT
  let V : Set E := (Ω : Set E) ∩ f ⁻¹' U
  have hVopen : IsOpen V := hf.continuousOn.isOpen_inter_preimage Ω.isOpen hUopen
  have hxV : x ∈ V := ⟨hxΩ, hfxU⟩
  refine (notMem_dsupport_iff x).2 ⟨V, fun φ hφV ↦ ?_, hVopen, hxV⟩
  rw [submersionPullbackCLM_apply]
  refine hUvan _ ?_
  refine (TestFunction.tsupport_submersionPushforwardCLM_subset μ hf hmaps hsub φ).trans ?_
  rintro t ⟨y, hyφ, rfl⟩
  exact (hφV hyφ).2

/-- Support inclusion inside `Ω`:
`dsupport (submersionPullbackCLM μ f hf hmaps hsub T) ∩ Ω ⊆ f ⁻¹' dsupport T`. -/
theorem dsupport_submersionPullbackCLM_inter_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (T : 𝓓'(Ω', F)) :
    dsupport (submersionPullbackCLM μ f hf hmaps hsub T) ∩ Ω ⊆ f ⁻¹' dsupport T := by
  rintro x ⟨hxd, hxΩ⟩
  by_contra hxT
  exact notMem_dsupport_submersionPullbackCLM_of_notMem μ hf hmaps hsub T hxΩ hxT hxd

/-- On the whole space `Ω = ⊤`, `dsupport (submersionPullbackCLM ... T) ⊆ f ⁻¹' dsupport T`. -/
theorem dsupport_submersionPullbackCLM_subset_top (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (⊤ : Opens E))
    (hmaps : MapsTo f (⊤ : Opens E) Ω')
    (hsub : ∀ x ∈ (⊤ : Opens E), fderiv ℝ f x ≠ 0) (T : 𝓓'(Ω', F)) :
    dsupport (submersionPullbackCLM (Ω := (⊤ : Opens E)) μ f hf hmaps hsub T) ⊆
      f ⁻¹' dsupport T := fun _ hx ↦
  dsupport_submersionPullbackCLM_inter_subset μ hf hmaps hsub T ⟨hx, trivial⟩

/-- If `f '' Ω` is disjoint from `dsupport T`, then `submersionPullbackCLM μ f hf hmaps hsub T = 0`.
-/
theorem submersionPullbackCLM_eq_zero_of_disjoint (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (T : 𝓓'(Ω', F))
    (hdisj : Disjoint (f '' (Ω : Set E)) (dsupport T)) :
    submersionPullbackCLM μ f hf hmaps hsub T = 0 := by
  ext φ
  rw [submersionPullbackCLM_apply, zero_apply]
  refine map_eq_zero_of_disjoint_dsupport T ?_
  refine Disjoint.mono_left ?_ hdisj
  have htsupp :
      tsupport (TestFunction.submersionPushforwardCLM μ f hf hmaps hsub φ : ℝ → ℝ) ⊆
        f '' tsupport (φ : E → ℝ) :=
    TestFunction.tsupport_submersionPushforwardCLM_subset μ hf hmaps hsub φ
  exact htsupp.trans (image_mono φ.tsupport_subset)

/-- If every `x ∈ Ω` maps outside `dsupport T`, then
`submersionPullbackCLM μ f hf hmaps hsub T = 0`. -/
theorem submersionPullbackCLM_eq_zero_of_forall_notMem (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (T : 𝓓'(Ω', F))
    (hnot : ∀ x ∈ Ω, f x ∉ dsupport T) :
    submersionPullbackCLM μ f hf hmaps hsub T = 0 :=
  submersionPullbackCLM_eq_zero_of_disjoint μ hf hmaps hsub T
    (Set.disjoint_left.2 fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hnot x hx)

/-- Pulling back preserves convergence in `𝓓'(Ω', F)` (continuous linear map on the
compact-convergence topology). -/
theorem tendsto_submersionPullbackCLM (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) {ι : Type*} {l : Filter ι}
    {T : ι → 𝓓'(Ω', F)} {T₀ : 𝓓'(Ω', F)} (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun i ↦ submersionPullbackCLM μ f hf hmaps hsub (T i)) l
      (𝓝 (submersionPullbackCLM μ f hf hmaps hsub T₀)) :=
  (submersionPullbackCLM μ f hf hmaps hsub).continuous.continuousAt.tendsto.comp hT

end Pullback

/-! ### Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private def fstProdTestFun (b₀ b₁ : ContDiffBump (0 : ℝ)) : 𝓓((⊤ : Opens Plane2), ℝ) where
  toFun x := b₀ (x 0) * b₁ (x 1)
  contDiff' :=
    (b₀.contDiff.comp (ContinuousLinearMap.proj (0 : Fin 2) ∘L
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).contDiff).mul
    (b₁.contDiff.comp (ContinuousLinearMap.proj (1 : Fin 2) ∘L
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).contDiff)
  hasCompactSupport' := by
    let R : ℝ := max b₀.rOut b₁.rOut
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Plane2) (2 * R)) fun x hx ↦ ?_
    by_contra hnot
    have h2R : 2 * R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    have hcases : b₀.rOut ≤ |x 0| ∨ b₁.rOut ≤ |x 1| := by
      by_contra h
      push Not at h
      have h0le : |x 0| ≤ R := h.1.le.trans (le_max_left _ _)
      have h1le : |x 1| ≤ R := h.2.le.trans (le_max_right _ _)
      have h0sq : x 0 ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (x 0)]
        nlinarith [abs_nonneg (x 0)]
      have h1sq : x 1 ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (x 1)]
        nlinarith [abs_nonneg (x 1)]
      have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hle : ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by linarith
      have hRnn : 0 ≤ R := (abs_nonneg (x 0)).trans h0le
      have hgt : 4 * R ^ 2 < ‖x‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg R]
    apply hx
    rcases hcases with h0 | h1
    · have hb0 : b₀ (x 0) = 0 := b₀.zero_of_le_dist (by simpa [Real.dist_eq] using h0)
      simp [hb0]
    · have hb1 : b₁ (x 1) = 0 := b₁.zero_of_le_dist (by simpa [Real.dist_eq] using h1)
      simp [hb1]
  tsupport_subset' := subset_univ _

private lemma fstProdTestFun_integral_eq (b₀ b₁ : ContDiffBump (0 : ℝ)) (u : ℝ → ℝ) :
    ∫ x : Plane2, fstProdTestFun b₀ b₁ x * u (x 0) =
      ∫ t : ℝ, ((∫ s : ℝ, b₁ s) * b₀ t) * u t := by
  have hmp : MeasurePreserving
      (WithLp.equiv 2 (Fin 2 → ℝ) : Plane2 → Fin 2 → ℝ) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have heq : (fun x : Plane2 ↦ fstProdTestFun b₀ b₁ x * u (x 0)) =
      (fun z : Fin 2 → ℝ ↦ (b₀ (z 0) * b₁ (z 1)) * u (z 0)) ∘
        (WithLp.equiv 2 (Fin 2 → ℝ) : Plane2 → Fin 2 → ℝ) := rfl
  have hlhs : ∫ x : Plane2, fstProdTestFun b₀ b₁ x * u (x 0) =
      ∫ z : Fin 2 → ℝ, (b₀ (z 0) * b₁ (z 1)) * u (z 0) := by
    rw [heq]
    exact hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
      (fun z : Fin 2 → ℝ ↦ (b₀ (z 0) * b₁ (z 1)) * u (z 0))
  rw [hlhs]
  let pEquiv : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)
  have hmp_p : MeasurePreserving pEquiv volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinTwo (fun _ ↦ ℝ)
  have hconv2 := hmp_p.symm.integral_comp'
    (g := fun z : Fin 2 → ℝ ↦ (b₀ (z 0) * b₁ (z 1)) * u (z 0))
  have hp_eq : ∫ z : Fin 2 → ℝ, (b₀ (z 0) * b₁ (z 1)) * u (z 0) =
      ∫ q : ℝ × ℝ, (b₀ q.1 * u q.1) * b₁ q.2 := by
    rw [← hconv2, MeasureTheory.Measure.volume_eq_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_apply, pEquiv]
    change (b₀ q.1 * b₁ q.2) * u q.1 = (b₀ q.1 * u q.1) * b₁ q.2
    ring
  rw [hp_eq, MeasureTheory.Measure.volume_eq_prod,
    show (fun q : ℝ × ℝ ↦ (b₀ q.1 * u q.1) * b₁ q.2) =
      fun q : ℝ × ℝ ↦ (fun t ↦ b₀ t * u t) q.1 * b₁ q.2 from rfl,
    integral_prod_mul (f := fun t ↦ b₀ t * u t) (g := fun s ↦ b₁ s),
    mul_comm, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

/-- Non-vacuity witness: pulling back `delta 0 : 𝓓'((⊤ : Opens ℝ), ℝ)` along the first coordinate
projection on `EuclideanSpace ℝ (Fin 2)` yields a nonzero distribution. -/
theorem submersionPullbackCLM_fst_delta_ne_zero :
    ∀ (hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
      (hm : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (⊤ : Opens ℝ))
      (hs : ∀ x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x ≠ 0),
    submersionPullbackCLM (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) (Ω' := (⊤ : Opens ℝ))
      volume (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hf hm hs (delta (0 : ℝ)) ≠ 0 := by
  intro hf hm hs h0
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens Plane2), ℝ) := fstProdTestFun b b
  let g : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨fun t ↦ (∫ s : ℝ, b s) * b t, contDiff_const.mul b.contDiff,
      b.hasCompactSupport.comp_left (mul_zero _), subset_univ _⟩
  have hpush : g = TestFunction.submersionPushforwardCLM (Ω := (⊤ : Opens Plane2))
      (Ω' := (⊤ : Opens ℝ)) volume (fun x : Plane2 ↦ x 0) hf hm hs φ := by
    refine TestFunction.eq_submersionPushforwardCLM_of_integral_mul_eq volume hf hm hs φ g
      fun u _ _ ↦ ?_
    exact (fstProdTestFun_integral_eq b b u).symm
  have heval := congrArg (fun T : 𝓓'((⊤ : Opens Plane2), ℝ) ↦ T φ) h0
  rw [submersionPullbackCLM_apply, ← hpush, delta_apply, zero_apply] at heval
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hint_pos : 0 < ∫ s : ℝ, b s := by
    have hint : Integrable (b : ℝ → ℝ) volume :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun s ↦ b.nonneg) hint]
    have hball : Metric.ball (0 : ℝ) 1 ⊆ Function.support (b : ℝ → ℝ) := fun s hs ↦ by
      have hs1 : b s = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
      simp [hs1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℝ) zero_lt_one) (measure_mono hball)
  change (∫ s : ℝ, b s) * b 0 = 0 at heval
  rw [hb0, mul_one] at heval
  exact hint_pos.ne' heval

/-- Support containment witness: pulling back `delta 0` along the first coordinate projection on
`EuclideanSpace ℝ (Fin 2)` is supported in `{x | x 0 = 0}`. -/
theorem dsupport_submersionPullbackCLM_fst_delta_subset :
    ∀ (hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
      (hm : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (⊤ : Opens ℝ))
      (hs : ∀ x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x ≠ 0),
    dsupport (submersionPullbackCLM (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
      (Ω' := (⊤ : Opens ℝ)) volume (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      hf hm hs (delta (0 : ℝ))) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := by
  intro hf hm hs
  refine (dsupport_submersionPullbackCLM_subset_top volume hf hm hs (delta (0 : ℝ))).trans ?_
  rw [dsupport_delta (0 : ℝ) trivial]
  rfl

/-- Compatibility witness: pulling back the constant distribution `1` along the first coordinate
projection on `EuclideanSpace ℝ (Fin 2)` produces the constant distribution `1`. -/
theorem submersionPullbackCLM_fst_const_one :
    ∀ (hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
      (hm : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (⊤ : Opens ℝ))
      (hs : ∀ x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x ≠ 0),
    submersionPullbackCLM (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) (Ω' := (⊤ : Opens ℝ))
      volume (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hf hm hs
      (ofFun (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℝ)) volume ⊤) =
      ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 : ℝ)) volume ⊤ :=
  fun hf hm hs ↦ submersionPullbackCLM_ofFun volume hf hm hs
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _)

end NonVacuity

end Distribution

end
