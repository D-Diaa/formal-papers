module

public import PaperLib.Geometry.GeometricFlowsMinMax.ShiFamilies
public import PaperLib.Geometry.GeometricFlowsMinMax.TensorMaximum
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# 1D Geodesic Taylor Interpolation for Covariant Forms

On a compact boundaryless Riemannian manifold `(M, g)`, this module establishes:

1. `taylor_deriv_zero_bound` and `abs_le_two_sqrt_mul_of_forall_pos`: 1D second-order Taylor
   interpolation via Rolle's theorem.
2. `abs_evalCov_le`: pointwise multilinear Cauchy–Schwarz bound
   `|evalCov I M p T v| ≤ √(covFormNormSq I M p T) * ∏ k, ‖v k‖`.
3. `exists_parallel_on_Icc`: parallel transport along any `C²` curve `γ : ℝ → M` on a closed
   interval `[a, b]` (`a < b`) via single-chart Dyson-series ODE integration and Lebesgue-number
   gluing.
4. `covFormNormSq_covFormDeriv_le_of_second`: **1D Geodesic Taylor Interpolation**:
   if `|T|² ≤ A²` and `|∇² T|² ≤ B²` globally on compact boundaryless `M`, then
   `covFormNormSq I M (p + 1) (covFormDeriv I M p T x) ≤ 4 * (finrank ℝ E)^(p + 2) * A * B`.
5. `metricCovFormNormSq_iteratedCovDeriv_exp_decay`: inductive exponential-decay interpolation
   along a time-dependent family of smooth Riemannian metrics on `[τ₀, ∞)`.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open ContinuousLinearMap
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

public noncomputable section

namespace TauCeti.Manifold

section OneDimTaylor

/-- 1D second-order Taylor interpolation bound via two applications of Rolle's theorem:
if `f` is `C¹` on `[0, h]` (`h > 0`) and `f'` is differentiable on `(0, h)` with
`|f 0| ≤ A`, `|f h| ≤ A`, and `|f'' t| ≤ B` on `(0, h)`, then
`|f' 0| ≤ 2 * A / h + (h / 2) * B`. -/
theorem taylor_deriv_zero_bound {f f' f'' : ℝ → ℝ} {h A B : ℝ} (hh : 0 < h)
    (hf_cont : ContinuousOn f (Icc 0 h))
    (hf_deriv : ∀ t ∈ Icc 0 h, HasDerivWithinAt f (f' t) (Icc 0 h) t)
    (hf'_cont : ContinuousOn f' (Icc 0 h))
    (hf'_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt f' (f'' t) t)
    (h0 : |f 0| ≤ A) (hh_bd : |f h| ≤ A) (hB : ∀ t ∈ Ioo 0 h, |f'' t| ≤ B) :
    |f' 0| ≤ 2 * A / h + (h / 2) * B := by
  let q : ℝ := (f h - f 0 - f' 0 * h) / h ^ 2
  let g : ℝ → ℝ := fun t ↦ f t - f 0 - f' 0 * t - q * (t * t)
  let g' : ℝ → ℝ := fun t ↦ f' t - f' 0 - 2 * q * t
  have hg_cont : ContinuousOn g (Icc 0 h) :=
    ((hf_cont.sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.mul continuousOn_id))
  have hg_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hft : HasDerivAt f (f' t) t := (hf_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hlin : HasDerivAt (fun s : ℝ ↦ f' 0 * s) (f' 0) t := by
      simpa using (hasDerivAt_id t).const_mul (f' 0)
    have hsq : HasDerivAt (fun s : ℝ ↦ q * (s * s)) (2 * q * t) t := by
      have h1 := ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul q
      refine h1.congr_deriv ?_; ring
    exact (((hft.sub_const (f 0)).sub hlin).sub hsq)
  have hg_eq : g 0 = g h := by
    dsimp only [g, q]
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
    field_simp [hh2]
    ring
  obtain ⟨c₁, hc₁, hg'c₁⟩ := exists_hasDerivAt_eq_zero hh hg_cont hg_eq hg_deriv
  have hg'_cont : ContinuousOn g' (Icc 0 c₁) :=
    ((hf'_cont.mono (Icc_subset_Icc_right hc₁.2.le)).sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)
  have hg'_deriv : ∀ t ∈ Ioo 0 c₁, HasDerivAt g' (f'' t - 2 * q) t := fun t ht ↦ by
    have ht' : t ∈ Ioo 0 h := ⟨ht.1, lt_trans ht.2 hc₁.2⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * q * s) (2 * q) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * q)
    exact ((hf'_deriv t ht').sub_const (f' 0)).sub hlin
  have hg'_eq : g' 0 = g' c₁ := by
    rw [hg'c₁]; dsimp only [g']; ring
  obtain ⟨c₂, hc₂, hq_eq⟩ := exists_hasDerivAt_eq_zero hc₁.1 hg'_cont hg'_eq hg'_deriv
  have hc₂_mem : c₂ ∈ Ioo 0 h := ⟨hc₂.1, lt_trans hc₂.2 hc₁.2⟩
  have h2q : 2 * q = f'' c₂ := by linarith
  have hident : f' 0 = (f h - f 0) / h - (h / 2) * f'' c₂ := by
    rw [← h2q]; dsimp only [q]; field_simp [hh.ne']; ring
  rw [hident]
  have htri := abs_sub ((f h - f 0) / h) ((h / 2) * f'' c₂)
  have h1 : |(f h - f 0) / h| ≤ 2 * A / h := by
    rw [abs_div, abs_of_pos hh]
    refine div_le_div_of_nonneg_right ?_ hh.le
    calc |f h - f 0| ≤ |f h| + |f 0| := abs_sub _ _
      _ ≤ A + A := add_le_add hh_bd h0
      _ = 2 * A := by ring
  have h2 : |(h / 2) * f'' c₂| ≤ (h / 2) * B := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB c₂ hc₂_mem) (by positivity)
  linarith

/-- Optimizing `h > 0` in the 1D Taylor interpolation bound yields `|d| ≤ 2 √(A B)`. -/
theorem abs_le_two_sqrt_mul_of_forall_pos {d A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ h > 0, |d| ≤ 2 * A / h + (h / 2) * B) :
    |d| ≤ 2 * Real.sqrt (A * B) := by
  by_cases hA0 : A = 0
  · subst hA0
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hpos
    push Not at hpos
    by_cases hB0 : B = 0
    · subst hB0; have := hbound 1 zero_lt_one; linarith
    · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have := hbound (|d| / B) (div_pos hpos hBp)
      have heq : (|d| / B / 2) * B = |d| / 2 := by field_simp [hBp.ne']
      simp only [mul_zero, zero_div, zero_add, heq] at this
      linarith
  · by_cases hB0 : B = 0
    · subst hB0
      rw [mul_zero, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push Not at hpos
      have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hbound (4 * A / |d|) (by positivity)
      have heq : 2 * A / (4 * A / |d|) = |d| / 2 := by
        field_simp [hAp.ne', hpos.ne']; ring
      simp only [mul_zero, add_zero, heq] at this
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let h : ℝ := 2 * Real.sqrt (A / B)
      have hh : 0 < h := by positivity
      have h1 := hbound h hh
      have hcalc : 2 * A / h + (h / 2) * B = 2 * Real.sqrt (A * B) := by
        dsimp only [h]
        have hsrB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
        have hsrA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
        rw [Real.sqrt_div hA, Real.sqrt_mul hA]
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
        have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
        field_simp [hsrA, hsrB]
        nlinarith [hsqA, hsqB]
      linarith

end OneDimTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section MultilinearBound

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsManifold I ∞ M] in
/-- Multilinear Cauchy–Schwarz inequality for covariant forms:
`|evalCov I M p T v| ≤ √(covFormNormSq I M p T) * ∏ k, ‖v k‖`. -/
theorem abs_evalCov_le (p : ℕ) {x : M} (T : CovForm I M p x)
    (v : Fin (p + 1) → TangentSpace I x) :
    |evalCov I M p T v| ≤ Real.sqrt (covFormNormSq I M p T) * ∏ k : Fin (p + 1), ‖v k‖ := by
  simpa only [covFormNorm_def] using abs_evalCov_le_covFormNorm_mul_prod I M p T v

end MultilinearBound

section ParallelTransport

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem continuous_clm_flip {F G K : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    Continuous (fun B : F →L[ℝ] G →L[ℝ] K ↦ B.flip) := by
  refine LipschitzWith.continuous (K := 1) fun B₁ B₂ ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
  have hsub : B₁.flip - B₂.flip = (B₁ - B₂).flip := by ext u v; rfl
  rw [hsub, ContinuousLinearMap.opNorm_flip]

omit [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem differentiableWithinAt_sectionCoord_of_chart {γ : ℝ → M}
    {V : ∀ r, TangentSpace I (γ r)} {x₀ : M} {s : Set ℝ} {r : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s r)
    (hx₀ : γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V x₀) s r) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) s r := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hnear : ∀ᶠ q in 𝓝[s] r, γ q ∈ e.baseSet :=
    hγ.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx₀)
  have hcoord :
      DifferentiableWithinAt ℝ (fun q ↦ (e (TotalSpace.mk' E (γ q) (V q))).2) s r := by
    refine hV.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnear] with q hq
      rw [sectionCoord_apply, e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq]
    · rw [sectionCoord_apply, e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx₀]
  have htotal : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun q ↦ TotalSpace.mk' E (γ q) (V q)) s r := by
    rw [e.mdifferentiableWithinAt_totalSpace_iff I]
    · exact ⟨hγ, mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hcoord⟩
    · exact (Bundle.Trivialization.mem_source e).2 hx₀
  exact differentiableWithinAt_sectionCoord γ V htotal
    (mem_baseSet_trivializationAt E (TangentSpace I) (γ r))

omit [T2Space M] in
private theorem exists_parallel_on_Icc_single_chart {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I 2 γ) {a b : ℝ} (hab : a < b) {x₀ : M}
    (hsub : ∀ r ∈ Icc a b, γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (v₀ : TangentSpace I (γ a)) :
    ∃ V : ∀ r, TangentSpace I (γ r),
      V a = v₀ ∧
      (∀ r ∈ Icc a b,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc a b) r) ∧
      (∀ r ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r = 0) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)
  let clamp : ℝ → ℝ := fun r ↦ max a (min r b)
  have hclamp_mem (r : ℝ) : clamp r ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hclamp_eq {r : ℝ} (hr : r ∈ Icc a b) : clamp r = r := by
    dsimp only [clamp]; rw [min_eq_left hr.2, max_eq_right hr.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  have hu_cd : ∀ r ∈ Icc a b, ContDiffAt ℝ 2 (extChartAt I x₀ ∘ γ) r := fun r hr ↦ by
    have hmem : γ r ∈ (chartAt H x₀).source := by
      have h1 := hsub r hr
      rwa [TangentBundle.trivializationAt_baseSet] at h1
    have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) 2 (extChartAt I x₀ ∘ γ) r :=
      (contMDiffAt_extChartAt' hmem).comp r (hγ r)
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hu'_cont : Continuous (fun r ↦ deriv (extChartAt I x₀ ∘ γ) (clamp r)) := by
    have hcon : ContinuousOn (fun s ↦ deriv (extChartAt I x₀ ∘ γ) s) (Icc a b) :=
      fun r hr ↦
        (((hu_cd r hr).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
          continuousAt_const).continuousWithinAt
    exact hcon.comp_continuous hclamp_cont hclamp_mem
  have hchris_cont : ContinuousOn (christoffelMap (Module.finBasis ℝ E) hcov) e.baseSet :=
    (CovariantDerivative.contMDiffOn_christoffelMap_leviCivitaConnection (n := ∞) (m := ∞)
      (k := ∞) (b := Module.finBasis ℝ E) (by simp) (by simp)).continuousOn
  let A : ℝ → E →L[ℝ] E := fun r ↦
    -((christoffelMap (Module.finBasis ℝ E) hcov (γ (clamp r))).flip
      (deriv (extChartAt I x₀ ∘ γ) (clamp r)))
  have hA_cont : Continuous A := by
    have h1 : Continuous (fun r ↦ christoffelMap (Module.finBasis ℝ E) hcov (γ (clamp r))) :=
      hchris_cont.comp_continuous (hγ.continuous.comp hclamp_cont) fun r ↦ hsub _ (hclamp_mem r)
    have h2 :
        Continuous (fun r ↦ (christoffelMap (Module.finBasis ℝ E) hcov (γ (clamp r))).flip) :=
      continuous_clm_flip.comp h1
    exact (h2.clm_apply hu'_cont).neg
  let w₀ : E := e.continuousLinearMapAt ℝ (γ a) v₀
  let v : ℝ → E := fun r ↦ dysonSeriesLeft (fun s ↦ A (a + s)) (r - a) w₀
  let V : ∀ r, TangentSpace I (γ r) := fun r ↦ e.symmL ℝ (γ r) (v r)
  have hA_shift : Continuous (fun s ↦ A (a + s)) :=
    hA_cont.comp (continuous_const.add continuous_id)
  have hv_deriv (r : ℝ) : HasDerivAt v (A r (v r)) r := by
    have h1 := hasDerivAt_dysonSeriesLeft_apply hA_shift w₀ (r - a)
    have h2 := HasDerivAt.scomp r h1 ((hasDerivAt_id r).sub_const a)
    simpa only [Function.comp_def, id_eq, one_smul, add_sub_cancel, v] using h2
  have hVa : V a = v₀ := by
    dsimp only [V, v, w₀]
    rw [sub_self, dysonSeriesLeft_zero, one_apply_eq_self]
    exact e.symmL_continuousLinearMapAt (hsub a (left_mem_Icc.mpr hab.le)) v₀
  have hcoord (r : ℝ) (hr : r ∈ Icc a b) : sectionCoord ℝ (F := E) γ V x₀ r = v r := by
    rw [sectionCoord_apply]
    exact e.continuousLinearMapAt_symmL (hsub r hr) (v r)
  have hV_diff : ∀ r ∈ Icc a b,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc a b) r := fun r hr ↦ by
    have hsc : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V x₀) (Icc a b) r :=
      (hv_deriv r).differentiableAt.differentiableWithinAt.congr hcoord (hcoord r hr)
    exact differentiableWithinAt_sectionCoord_of_chart
      ((hγ r).mdifferentiableAt (by simp)).mdifferentiableWithinAt (hsub r hr) hsc
  refine ⟨V, hVa, hV_diff, fun r hr ↦ ?_⟩
  have hu_uniq : UniqueDiffWithinAt ℝ (Icc a b) r := uniqueDiffOn_Icc hab r hr
  have hsc_deriv : HasDerivWithinAt (sectionCoord ℝ (F := E) γ V x₀) (A r (v r)) (Icc a b) r :=
    (hv_deriv r).hasDerivWithinAt.congr hcoord (hcoord r hr)
  have hu_deriv :
      derivWithin (extChartAt I x₀ ∘ γ) (Icc a b) r = deriv (extChartAt I x₀ ∘ γ) r :=
    ((hu_cd r hr).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin hu_uniq
  have hchart_zero :
      alongCurveInChartWithin (leviCivitaConnection I M) γ V (Icc a b) x₀ r = 0 := by
    rw [alongCurveInChartWithin_apply, hsc_deriv.derivWithin hu_uniq, hcoord r hr, hu_deriv]
    dsimp only [A]
    rw [hclamp_eq hr]
    simp
  rw [← symmL_alongCurveInChartWithin (leviCivitaConnection I M) γ V (hsub r hr)
    ((hγ r).mdifferentiableAt (by simp)).mdifferentiableWithinAt (hV_diff r hr),
    hchart_zero, map_zero]

omit [T2Space M] in
private theorem glue_parallel_on_Icc {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ)
    {a m b : ℝ} (ham : a < m) (hmb : m < b)
    {V₁ V₂ : ∀ r, TangentSpace I (γ r)}
    (hV₁_diff : ∀ r ∈ Icc a m,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V₁ (γ r)) (Icc a m) r)
    (hV₁_par : ∀ r ∈ Icc a m,
      alongCurveWithin (leviCivitaConnection I M) γ V₁ (Icc a m) r = 0)
    (hV₂_diff : ∀ r ∈ Icc m b,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V₂ (γ r)) (Icc m b) r)
    (hV₂_par : ∀ r ∈ Icc m b,
      alongCurveWithin (leviCivitaConnection I M) γ V₂ (Icc m b) r = 0)
    (hmatch : V₁ m = V₂ m) :
    ∃ V : ∀ r, TangentSpace I (γ r),
      V a = V₁ a ∧
      (∀ r ∈ Icc a b,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc a b) r) ∧
      (∀ r ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r = 0) := by
  classical
  let V : ∀ r, TangentSpace I (γ r) := fun r ↦ if r ≤ m then V₁ r else V₂ r
  have hVa : V a = V₁ a := by simp only [V, ham.le, ↓reduceIte]
  have hVm : V m = V₁ m := by simp only [V, le_rfl, ↓reduceIte]
  have hV_left : ∀ r ∈ Icc a m, V r = V₁ r := fun r hr ↦ by
    simp only [V, hr.2, ↓reduceIte]
  have hV_right : ∀ r ∈ Icc m b, V r = V₂ r := fun r hr ↦ by
    dsimp only [V]
    split_ifs with hrm
    · have : r = m := le_antisymm hrm hr.1
      subst this; exact hmatch
    · rfl
  have hab : a < b := lt_trans ham hmb
  have hdiff_par : ∀ r ∈ Icc a b,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc a b) r ∧
      alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r = 0 := by
    intro r hr
    rcases lt_trichotomy r m with hlt | hrm | hgt
    · have hmem : Icc a m ∈ 𝓝[Icc a b] r :=
        mem_nhdsWithin.mpr
          ⟨Iio m, isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, le_of_lt hs1⟩⟩
      have heq : ∀ᶠ s in 𝓝[Icc a b] r, V s = V₁ s :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))
          fun s hs ↦ by simp only [V, le_of_lt hs, ↓reduceIte]
      have hsc_eq : sectionCoord ℝ (F := E) γ V (γ r) =ᶠ[𝓝[Icc a b] r]
          sectionCoord ℝ (F := E) γ V₁ (γ r) :=
        heq.mono fun s hs ↦ by simp only [sectionCoord_apply, hs]
      have hd1 : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V₁ (γ r)) (Icc a b) r :=
        (hV₁_diff r ⟨hr.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
      have hd : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc a b) r :=
        hd1.congr_of_eventuallyEq hsc_eq
          (by simp only [sectionCoord_apply, hV_left r ⟨hr.1, hlt.le⟩])
      have hpar : alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r = 0 := by
        have h1 : alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r =
            alongCurveWithin (leviCivitaConnection I M) γ V₁ (Icc a b) r :=
          alongCurveWithin_congr (leviCivitaConnection I M) γ V heq (hV_left r ⟨hr.1, hlt.le⟩)
        have h2 : alongCurveWithin (leviCivitaConnection I M) γ V₁ (Icc a b) r =
            alongCurveWithin (leviCivitaConnection I M) γ V₁ (Icc a m) r := by
          rw [← alongCurveWithin_inter (leviCivitaConnection I M) γ V₁
            (isOpen_Iio.mem_nhds hlt)]
          have : Icc a b ∩ Iio m = Icc a m ∩ Iio m := by
            ext s; simp only [mem_inter_iff, mem_Icc, mem_Iio]
            constructor <;> intro ⟨⟨h1, h2⟩, h3⟩
            · exact ⟨⟨h1, h3.le⟩, h3⟩
            · exact ⟨⟨h1, le_trans h2 hmb.le⟩, h3⟩
          rw [this, alongCurveWithin_inter (leviCivitaConnection I M) γ V₁
            (isOpen_Iio.mem_nhds hlt)]
        rw [h1, h2, hV₁_par r ⟨hr.1, hlt.le⟩]
      exact ⟨hd, hpar⟩
    · subst hrm
      let e := trivializationAt E (TangentSpace I) (γ r)
      let d : E := -(christoffelMap (Module.finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) (γ r)
        (sectionCoord ℝ (F := E) γ V (γ r) r) (deriv (extChartAt I (γ r) ∘ γ) r))
      have hu_diff : DifferentiableAt ℝ (extChartAt I (γ r) ∘ γ) r :=
        ((contMDiffAt_extChartAt' (mem_chart_source H (γ r))).comp r (hγ r)
          |>.mdifferentiableAt (by simp)).differentiableAt
      have hleft_d : HasDerivWithinAt (sectionCoord ℝ (F := E) γ V₁ (γ r)) d (Icc a r) r := by
        have h0 := continuousLinearMapAt_alongCurveWithin (leviCivitaConnection I M)
          (s := Icc a r) (C := e.continuousLinearMapAt ℝ (γ r)) rfl V₁
        rw [hV₁_par r (right_mem_Icc.mpr ham.le), map_zero] at h0
        have hu1 : derivWithin (extChartAt I (γ r) ∘ γ) (Icc a r) r =
            deriv (extChartAt I (γ r) ∘ γ) r :=
          hu_diff.hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc ham r (right_mem_Icc.mpr ham.le))
        rw [hu1] at h0
        have hdv : derivWithin (sectionCoord ℝ (F := E) γ V₁ (γ r)) (Icc a r) r = d := by
          dsimp only [d]
          rw [sectionCoord_apply, hVm]
          exact eq_neg_of_add_eq_zero_left h0.symm
        rw [← hdv]
        exact (hV₁_diff r (right_mem_Icc.mpr ham.le)).hasDerivWithinAt
      have hright_d : HasDerivWithinAt (sectionCoord ℝ (F := E) γ V₂ (γ r)) d (Icc r b) r := by
        have h0 := continuousLinearMapAt_alongCurveWithin (leviCivitaConnection I M)
          (s := Icc r b) (C := e.continuousLinearMapAt ℝ (γ r)) rfl V₂
        rw [hV₂_par r (left_mem_Icc.mpr hmb.le), map_zero] at h0
        have hu2 : derivWithin (extChartAt I (γ r) ∘ γ) (Icc r b) r =
            deriv (extChartAt I (γ r) ∘ γ) r :=
          hu_diff.hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hmb r (left_mem_Icc.mpr hmb.le))
        rw [hu2] at h0
        have hdv : derivWithin (sectionCoord ℝ (F := E) γ V₂ (γ r)) (Icc r b) r = d := by
          dsimp only [d]
          rw [sectionCoord_apply, hVm, hmatch]
          exact eq_neg_of_add_eq_zero_left h0.symm
        rw [← hdv]
        exact (hV₂_diff r (left_mem_Icc.mpr hmb.le)).hasDerivWithinAt
      have hleft_V : HasDerivWithinAt (sectionCoord ℝ (F := E) γ V (γ r)) d (Icc a r) r :=
        hleft_d.congr (fun s hs ↦ by simp only [sectionCoord_apply, hV_left s hs])
          (by simp only [sectionCoord_apply, hVm])
      have hright_V : HasDerivWithinAt (sectionCoord ℝ (F := E) γ V (γ r)) d (Icc r b) r :=
        hright_d.congr (fun s hs ↦ by simp only [sectionCoord_apply, hV_right s hs])
          (by simp only [sectionCoord_apply, hVm, hmatch])
      have hunion : Icc a r ∪ Icc r b = Icc a b := Icc_union_Icc_eq_Icc ham.le hmb.le
      have htot : HasDerivWithinAt (sectionCoord ℝ (F := E) γ V (γ r)) d (Icc a b) r := by
        rw [← hunion]; exact hleft_V.union hright_V
      refine ⟨htot.differentiableWithinAt, ?_⟩
      have hu_ab : derivWithin (extChartAt I (γ r) ∘ γ) (Icc a b) r =
          deriv (extChartAt I (γ r) ∘ γ) r :=
        hu_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab r hr)
      rw [alongCurveWithin_apply, alongCurveInChartWithin_apply,
        htot.derivWithin (uniqueDiffOn_Icc hab r hr), hu_ab]
      dsimp only [d]
      rw [neg_add_cancel, map_zero]
    · have hmem : Icc m b ∈ 𝓝[Icc a b] r :=
        mem_nhdsWithin.mpr
          ⟨Ioi m, isOpen_Ioi, hgt, fun s ⟨hs1, hs2⟩ ↦ ⟨le_of_lt hs1, hs2.2⟩⟩
      have heq : ∀ᶠ s in 𝓝[Icc a b] r, V s = V₂ s :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))
          fun s hs ↦ by simp only [V, not_le.mpr hs, ↓reduceIte]
      have hsc_eq : sectionCoord ℝ (F := E) γ V (γ r) =ᶠ[𝓝[Icc a b] r]
          sectionCoord ℝ (F := E) γ V₂ (γ r) :=
        heq.mono fun s hs ↦ by simp only [sectionCoord_apply, hs]
      have hd2 : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V₂ (γ r)) (Icc a b) r :=
        (hV₂_diff r ⟨hgt.le, hr.2⟩).mono_of_mem_nhdsWithin hmem
      have hd : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc a b) r :=
        hd2.congr_of_eventuallyEq hsc_eq
          (by simp only [sectionCoord_apply, hV_right r ⟨hgt.le, hr.2⟩])
      have hpar : alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r = 0 := by
        have h1 : alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r =
            alongCurveWithin (leviCivitaConnection I M) γ V₂ (Icc a b) r :=
          alongCurveWithin_congr (leviCivitaConnection I M) γ V heq (hV_right r ⟨hgt.le, hr.2⟩)
        have h2 : alongCurveWithin (leviCivitaConnection I M) γ V₂ (Icc a b) r =
            alongCurveWithin (leviCivitaConnection I M) γ V₂ (Icc m b) r := by
          rw [← alongCurveWithin_inter (leviCivitaConnection I M) γ V₂
            (isOpen_Ioi.mem_nhds hgt)]
          have : Icc a b ∩ Ioi m = Icc m b ∩ Ioi m := by
            ext s; simp only [mem_inter_iff, mem_Icc, mem_Ioi]
            constructor <;> intro ⟨⟨h1, h2⟩, h3⟩
            · exact ⟨⟨h3.le, h2⟩, h3⟩
            · exact ⟨⟨le_trans ham.le h1, h2⟩, h3⟩
          rw [this, alongCurveWithin_inter (leviCivitaConnection I M) γ V₂
            (isOpen_Ioi.mem_nhds hgt)]
        rw [h1, h2, hV₂_par r ⟨hgt.le, hr.2⟩]
      exact ⟨hd, hpar⟩
  exact ⟨V, hVa, fun r hr ↦ (hdiff_par r hr).1, fun r hr ↦ (hdiff_par r hr).2⟩

omit [T2Space M] in
/-- **Parallel transport along a `C²` curve on any closed interval `[a, b]` (`a < b`)**:
for any initial tangent vector `v₀ ∈ T_{γ a} M`, there exists a parallel tangent vector field along
`γ` on `[a, b]` with `V a = v₀`, `D_r V = 0`, and constant norm `‖V r‖ = ‖v₀‖`. -/
theorem exists_parallel_on_Icc {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ)
    {a b : ℝ} (hab : a < b) (v₀ : TangentSpace I (γ a)) :
    ∃ V : ∀ r, TangentSpace I (γ r),
      V a = v₀ ∧
      (∀ r ∈ Icc a b,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc a b) r) ∧
      (∀ r ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r = 0) ∧
      (∀ r ∈ Icc a b, ‖V r‖ = ‖v₀‖) := by
  have hcov_open : ∀ x : M, IsOpen (γ ⁻¹' (trivializationAt E (TangentSpace I) x).baseSet) :=
    fun x ↦ (trivializationAt E (TangentSpace I) x).open_baseSet.preimage hγ.continuous
  have hcover : Icc a b ⊆ ⋃ x : M, γ ⁻¹' (trivializationAt E (TangentSpace I) x).baseSet :=
    fun r _ ↦ mem_iUnion.mpr ⟨γ r, mem_baseSet_trivializationAt E (TangentSpace I) (γ r)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcover
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let step : ℝ := (b - a) / ((N + 1 : ℕ) : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) (by positivity)
  have hstep_lt : step < δ := by
    dsimp only [step]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (b - a) < δ * (N : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hN; linarith
    have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
    nlinarith
  have hpiece : ∀ k : ℕ, k ≤ N → ∃ x₀ : M,
      ∀ r ∈ Icc (a + (k : ℝ) * step) (a + ((k + 1 : ℕ) : ℝ) * step),
        γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    intro k hk
    have hk_mem : a + (k : ℝ) * step ∈ Icc a b := by
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
      have hkle : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
      have hmul : (k : ℝ) * step ≤ ((N + 1 : ℕ) : ℝ) * step :=
        mul_le_mul_of_nonneg_right hkle hstep_pos.le
      have hfull : ((N + 1 : ℕ) : ℝ) * step = b - a := by
        dsimp only [step]; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)]
      linarith
    obtain ⟨x₀, hx₀⟩ := hleb (a + (k : ℝ) * step) hk_mem
    refine ⟨x₀, fun r hr ↦ hx₀ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hdiff : a + ((k + 1 : ℕ) : ℝ) * step - (a + (k : ℝ) * step) = step := by
      push_cast; ring
    constructor <;> linarith [hr.1, hr.2, hdiff, hstep_lt]
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ V : ∀ r, TangentSpace I (γ r),
        V a = v₀ ∧
        (∀ r ∈ Icc a (a + ((k + 1 : ℕ) : ℝ) * step),
          DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r))
            (Icc a (a + ((k + 1 : ℕ) : ℝ) * step)) r) ∧
        (∀ r ∈ Icc a (a + ((k + 1 : ℕ) : ℝ) * step),
          alongCurveWithin (leviCivitaConnection I M) γ V
            (Icc a (a + ((k + 1 : ℕ) : ℝ) * step)) r = 0) := by
    intro k
    induction k with
    | zero =>
        intro hk
        obtain ⟨x₀, hx₀⟩ := hpiece 0 hk
        have hlt : a < a + ((0 + 1 : ℕ) : ℝ) * step := by push_cast; linarith
        refine exists_parallel_on_Icc_single_chart (x₀ := x₀) hγ hlt ?_ v₀
        intro r hr; exact hx₀ r (by simpa using hr)
    | succ k ih =>
        intro hk
        obtain ⟨V₁, hV₁a, hV₁_diff, hV₁_par⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨x₀, hx₀⟩ := hpiece (k + 1) hk
        let m : ℝ := a + ((k + 1 : ℕ) : ℝ) * step
        let b' : ℝ := a + ((k + 1 + 1 : ℕ) : ℝ) * step
        have ham : a < m := by
          dsimp only [m]
          have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        have hmb : m < b' := by dsimp only [m, b']; push_cast; linarith
        obtain ⟨V₂, hV₂m, hV₂_diff, hV₂_par⟩ :=
          exists_parallel_on_Icc_single_chart (x₀ := x₀) hγ hmb hx₀ (V₁ m)
        obtain ⟨V, hVa, hVd, hVp⟩ := glue_parallel_on_Icc hγ ham hmb
          hV₁_diff hV₁_par hV₂_diff hV₂_par hV₂m.symm
        exact ⟨V, hVa.trans hV₁a, hVd, hVp⟩
  obtain ⟨V, hVa, hVd, hVp⟩ := hind N le_rfl
  have hfull : a + ((N + 1 : ℕ) : ℝ) * step = b := by
    dsimp only [step]
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hne]; ring
  rw [hfull] at hVd hVp
  have hnorm : ∀ r ∈ Icc a b, ‖V r‖ = ‖v₀‖ := fun r hr ↦ by
    have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have hinner := hmc.inner_eq_of_alongCurveWithin_eq_zero
      isPreconnected_Icc (fun s _ ↦ ((hγ s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      hVd hVd hVp hVp hr (left_mem_Icc.mpr hab.le)
    rw [hVa, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    have := congrArg Real.sqrt hinner
    simpa only [Real.sqrt_sq (norm_nonneg _)] using this
  exact ⟨V, hVa, hVd, hVp, hnorm⟩

end ParallelTransport

section AlongCurveDeriv

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem evalCov_comp_sum_smul_aux {ι : Type*} [Fintype ι] :
    ∀ (p : ℕ) {x : M} (T : CovForm I M p x) (c : Fin (p + 1) → ι → ℝ)
      (s : ι → TangentSpace I x),
      evalCov I M p T (fun k ↦ ∑ j : ι, c k j • s j) =
        ∑ τ : Fin (p + 1) → ι, (∏ k : Fin (p + 1), c k (τ k)) *
          evalCov I M p T (fun k ↦ s (τ k))
  | 0, _, T, c, s => by
      rw [evalCov_zero]
      change T (∑ j : ι, c 0 j • s j) = _
      rw [map_sum T (fun j ↦ c 0 j • s j) Finset.univ]
      simp_rw [map_smul, smul_eq_mul]
      exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
        (fun τ : Fin 1 → ι ↦
          (∏ k : Fin 1, c k (τ k)) * evalCov I M 0 T (fun k ↦ s (τ k)))
        (fun j : ι ↦ c 0 j * T (s j)) fun τ ↦ by
          rw [Fin.prod_univ_one, evalCov_zero]; rfl).symm
  | p + 1, _, T, c, s => by
      rw [evalCov_succ]
      change evalCov I M p (T (∑ j : ι, c 0 j • s j))
          (fun k : Fin (p + 1) ↦ ∑ i : ι, c k.succ i • s i) = _
      rw [map_sum T (fun j ↦ c 0 j • s j) Finset.univ, evalCov_sum]
      have hterm (j : ι) :
          evalCov I M p (T (c 0 j • s j))
              (fun k : Fin (p + 1) ↦ ∑ i : ι, c k.succ i • s i) =
            ∑ τ : Fin (p + 1) → ι, c 0 j * (∏ k : Fin (p + 1), c k.succ (τ k)) *
              evalCov I M p (T (s j)) (fun k ↦ s (τ k)) := by
        rw [map_smul, evalCov_smul,
          evalCov_comp_sum_smul_aux p (T (s j)) (fun k ↦ c k.succ) s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ by ring
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (p + 2) ↦ ι)).symm
        (fun σ : Fin (p + 2) → ι ↦ (∏ k : Fin (p + 2), c k (σ k)) *
          evalCov I M (p + 1) T (fun k ↦ s (σ k)))
        (fun q : ι × (Fin (p + 1) → ι) ↦ c 0 q.1 * (∏ k : Fin (p + 1), c k.succ (q.2 k)) *
          evalCov I M p (T (s q.1)) (fun k ↦ s (q.2 k))) fun σ ↦ by
          simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, evalCov_succ]; rfl).symm

private theorem continuous_matrix_det_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [TopologicalSpace X] {A : X → Matrix ι ι ℝ}
    (hA : ∀ i j, Continuous (fun x ↦ A x i j)) :
    Continuous (fun x ↦ (A x).det) := by
  have hprod : ∀ (s : Finset ι) (σ : Equiv.Perm ι),
      Continuous (fun x ↦ ∏ k ∈ s, A x (σ k) k) := by
    intro s σ
    classical
    induction s using Finset.induction with
    | empty => simpa only [Finset.prod_empty] using continuous_const
    | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hA (σ a) a).mul ih
  have hsum : ∀ s : Finset (Equiv.Perm ι),
      Continuous
        (fun x ↦ ∑ σ ∈ s, (Equiv.Perm.sign σ : ℝ) * ∏ k : ι, A x (σ k) k) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert σ s hσ ih =>
        simp_rw [Finset.sum_insert hσ]
        exact (continuous_const.mul (hprod Finset.univ σ)).add ih
  have heq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ ∈ Finset.univ, (Equiv.Perm.sign σ : ℝ) * ∏ k : ι, A x (σ k) k := by
    ext x; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]; exact hsum Finset.univ

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {r : ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) r) :
    DifferentiableAt ℝ (fun t ↦ ∏ i ∈ s, f i t) r := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℝ)
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {r : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) r) :
    DifferentiableAt ℝ (fun t ↦ (A t).det) r := by
  have heq : (fun t ↦ (A t).det) =
      fun t ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ j : ι, A t (σ j) j := by
    ext t; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
  exact differentiableAt_finset_prod Finset.univ fun j _ ↦ hA (σ j) j

private theorem hasDerivWithinAt_evalCov_alongCurve {p : ℕ}
    {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 2 γ)
    {a b : ℝ} (hab : a < b)
    {V : Fin (p + 1) → ∀ r, TangentSpace I (γ r)}
    (hV_diff : ∀ i r, r ∈ Icc a b →
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (V i) (γ r)) (Icc a b) r)
    (hV_par : ∀ i r, r ∈ Icc a b →
      alongCurveWithin (leviCivitaConnection I M) γ (V i) (Icc a b) r = 0)
    {r : ℝ} (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ evalCov I M p (T (γ s)) (fun i ↦ V i s))
      (evalCov I M (p + 1) (covFormDeriv I M p T (γ r))
        (Fin.cons (curveVelocity I γ r) (fun i ↦ V i r)))
      (Icc a b) r := by
  let x := γ r
  let ι := Fin (finrank ℝ (TangentSpace I x))
  let ob := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hF_ex : ∀ k : ι, ∃ F : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% F) ∧ F x = ob k ∧ leviCivitaConnection I M F x = 0 :=
    fun k ↦ exists_contMDiff_section_eq_and_leviCivita_eq_zero (I := I) x (ob k)
  choose F hF_sm hFx hF_cov using hF_ex
  let G : M → Matrix ι ι ℝ := fun y ↦ Matrix.of fun k l ↦ inner ℝ (F k y) (F l y)
  have hGx : G x = 1 := by
    ext k l; simp only [G, Matrix.of_apply, Matrix.one_apply, hFx, ob.inner_eq_ite]
  have hG_sm (k l : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ G y k l) :=
    contMDiff_inner_tangent I M (hF_sm k) (hF_sm l)
  have hG_det_cont : Continuous (fun y ↦ (G y).det) :=
    continuous_matrix_det_of_entries fun k l ↦ (hG_sm k l).continuous
  have hG_inv_nhds : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 := by
    have hx1 : (G x).det ≠ 0 := by rw [hGx, Matrix.det_one]; exact one_ne_zero
    exact hG_det_cont.continuousAt.eventually_ne hx1
  let c (i : Fin (p + 1)) (k : ι) (s : ℝ) : ℝ :=
    ∑ l : ι, (G (γ s))⁻¹ k l * inner ℝ (F l (γ s)) (V i s)
  have hG_entry_diff (a' b' : ι) : DifferentiableAt ℝ (fun s ↦ G (γ s) a' b') r :=
    (((hG_sm a' b' (γ r)).mdifferentiableAt (by simp)).comp r
      ((hγ r).mdifferentiableAt (by simp))).differentiableAt
  have hGinv_diff (k l : ι) :
      DifferentiableWithinAt ℝ (fun s ↦ (G (γ s))⁻¹ k l) (Icc a b) r := by
    have hdetx : (G (γ r)).det ≠ 0 := by
      change (G x).det ≠ 0; rw [hGx, Matrix.det_one]; exact one_ne_zero
    have hdet_d : DifferentiableAt ℝ (fun s ↦ (G (γ s)).det) r :=
      differentiableAt_matrix_det hG_entry_diff
    have hadj_d : DifferentiableAt ℝ (fun s ↦ (G (γ s)).adjugate k l) r := by
      have heq : (fun s ↦ (G (γ s)).adjugate k l) =
          fun s ↦ (Matrix.updateRow (G (γ s)) l (Pi.single k (1 : ℝ))).det := by
        ext s; rw [Matrix.adjugate_apply]
      rw [heq]
      refine differentiableAt_matrix_det fun a' b' ↦ ?_
      by_cases ha' : a' = l
      · subst ha'; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
      · simp only [Matrix.updateRow_ne ha']; exact hG_entry_diff a' b'
    have hev : (fun s ↦ (G (γ s))⁻¹ k l) =ᶠ[𝓝 r]
        fun s ↦ (G (γ s)).det⁻¹ * (G (γ s)).adjugate k l := by
      filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds hG_inv_nhds] with s _
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (((hdet_d.inv hdetx).mul hadj_d).congr_of_eventuallyEq hev).differentiableWithinAt
  have hF_coord_diff (l : ι) :
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ F l (γ s)) (γ r))
        (Icc a b) r := by
    have hcomp :
        MDifferentiableAt 𝓘(ℝ) I.tangent (fun s ↦ TotalSpace.mk' E (γ s) (F l (γ s))) r :=
      ((hF_sm l (γ r)).mdifferentiableAt (by simp)).comp r ((hγ r).mdifferentiableAt (by simp))
    exact (differentiableAt_sectionCoord γ (fun s ↦ F l (γ s)) hcomp
      (mem_baseSet_trivializationAt E (TangentSpace I) (γ r))).differentiableWithinAt
  have hinner_diff (i : Fin (p + 1)) (l : ι) :
      DifferentiableWithinAt ℝ (fun s ↦ inner ℝ (F l (γ s)) (V i s)) (Icc a b) r := by
    have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    exact (hmc.hasDerivWithinAt_inner_alongCurveWithin
      ((hγ r).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (hF_coord_diff l) (hV_diff i r hr)).differentiableWithinAt
  have hc_diff (i : Fin (p + 1)) (k : ι) :
      DifferentiableWithinAt ℝ (c i k) (Icc a b) r :=
    DifferentiableWithinAt.fun_sum fun l _ ↦ (hGinv_diff k l).mul (hinner_diff i l)
  have hV_repr : ∀ i, ∀ᶠ s in 𝓝[Icc a b] r,
      V i s = ∑ k : ι, c i k s • F k (γ s) := by
    intro i
    filter_upwards [nhdsWithin_le_nhds (hγ.continuous.continuousAt.preimage_mem_nhds hG_inv_nhds)]
      with s hs
    have hGinv : (G (γ s))⁻¹ * G (γ s) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs)
    have hli : LinearIndependent ℝ (fun k : ι ↦ F k (γ s)) := by
      rw [Fintype.linearIndependent_iff]
      intro coeff ha k
      have h0 (l : ι) : ∑ j : ι, G (γ s) l j * coeff j = 0 := by
        have h1 : inner ℝ (F l (γ s)) (∑ j : ι, coeff j • F j (γ s)) = 0 := by
          rw [ha, inner_zero_right]
        rw [inner_sum] at h1
        simp_rw [inner_smul_right, mul_comm (coeff _)] at h1
        exact h1
      have hmul : ∑ l : ι, (G (γ s))⁻¹ k l * ∑ j : ι, G (γ s) l j * coeff j = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [h0 l, mul_zero]
      have hre : ∑ l : ι, (G (γ s))⁻¹ k l * ∑ j : ι, G (γ s) l j * coeff j =
          ∑ j : ι, ((G (γ s))⁻¹ * G (γ s)) k j * coeff j := by
        simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hre, hGinv] at hmul
      simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] using hmul
    have hcard : Fintype.card ι = finrank ℝ (TangentSpace I (γ s)) := by
      simp only [ι, Fintype.card_fin]; rfl
    have hdiff_inner (l : ι) :
        inner ℝ (F l (γ s)) (V i s - ∑ k : ι, c i k s • F k (γ s)) = 0 := by
      rw [inner_sub_right, inner_sum]
      simp_rw [inner_smul_right]
      have hsum : ∑ k : ι, c i k s * inner ℝ (F l (γ s)) (F k (γ s)) =
          ∑ m : ι, ((G (γ s)) * (G (γ s))⁻¹) l m * inner ℝ (F m (γ s)) (V i s) := by
        dsimp only [c]
        simp_rw [Finset.sum_mul, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          simp only [G, Matrix.of_apply]; ring
      have hGmul : G (γ s) * (G (γ s))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)
      rw [hsum, hGmul]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sub_self]
    have hzero : V i s - ∑ k : ι, c i k s • F k (γ s) = 0 := by
      by_cases hne : Nonempty ι
      · let bs : Basis ι ℝ (TangentSpace I (γ s)) :=
          basisOfLinearIndependentOfCardEqFinrank hli hcard
        have hsp : ∀ w : TangentSpace I (γ s),
            inner ℝ w (V i s - ∑ k : ι, c i k s • F k (γ s)) = 0 := fun w ↦ by
          rw [← bs.sum_repr w, sum_inner]
          exact Finset.sum_eq_zero fun l _ ↦ by
            rw [inner_smul_left]
            simp only [bs, coe_basisOfLinearIndependentOfCardEqFinrank, hdiff_inner l, mul_zero]
        exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hsp _)
      · have hfr0 : finrank ℝ (TangentSpace I (γ s)) = 0 := by
          rw [← hcard]; exact Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
        have hsub : Subsingleton (TangentSpace I (γ s)) :=
          Module.finrank_zero_iff.mp hfr0
        exact Subsingleton.elim _ _
    exact sub_eq_zero.mp hzero
  have hc_deriv_zero (i : Fin (p + 1)) (k : ι) :
      HasDerivWithinAt (c i k) 0 (Icc a b) r := by
    have huniq : UniqueDiffWithinAt ℝ (Icc a b) r := uniqueDiffOn_Icc hab r hr
    have hpar_eq :
        alongCurveWithin (leviCivitaConnection I M) γ (V i) (Icc a b) r =
          ∑ j : ι, derivWithin (c i j) (Icc a b) r • F j x := by
      have h1 : alongCurveWithin (leviCivitaConnection I M) γ (V i) (Icc a b) r =
          alongCurveWithin (leviCivitaConnection I M) γ
            (fun s ↦ ∑ j : ι, c i j s • F j (γ s)) (Icc a b) r :=
        alongCurveWithin_congr (leviCivitaConnection I M) γ (V i) (hV_repr i)
          ((hV_repr i).self_of_nhdsWithin hr)
      rw [h1, alongCurveWithin_sum (leviCivitaConnection I M) γ Finset.univ
        (fun j s ↦ c i j s • F j (γ s))
        (fun j _ ↦ by
          have hsm_sc : sectionCoord ℝ (F := E) γ (fun s ↦ c i j s • F j (γ s)) (γ r) =
              fun s ↦ c i j s • sectionCoord ℝ (F := E) γ (fun q ↦ F j (γ q)) (γ r) s := by
            ext s; simp [sectionCoord_apply]
          rw [hsm_sc]; exact (hc_diff i j).smul (hF_coord_diff j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [alongCurveWithin_smul (leviCivitaConnection I M) γ (fun s ↦ F j (γ s)) (c i j)
        (Icc a b) (hc_diff i j) (hF_coord_diff j)]
      have hpb : alongCurveWithin (leviCivitaConnection I M) γ
          (fun s ↦ F j (γ s)) (Icc a b) r = 0 := by
        rw [alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection I M) γ (F j)
          huniq ((hγ r).mdifferentiableAt (by simp)).mdifferentiableWithinAt
          ((hF_sm j (γ r)).mdifferentiableAt (by simp)), hF_cov j, zero_apply]
      rw [hpb, smul_zero, add_zero]
    rw [hV_par i r hr] at hpar_eq
    have h0 : ∑ j : ι, derivWithin (c i j) (Icc a b) r • ob j = 0 := by
      simpa only [hFx] using hpar_eq.symm
    have hdk : derivWithin (c i k) (Icc a b) r = 0 :=
      Fintype.linearIndependent_iff.mp ob.toBasis.linearIndependent _ h0 k
    rw [← hdk]
    exact (hc_diff i k).hasDerivWithinAt
  have heval_eq : (fun s ↦ evalCov I M p (T (γ s)) (fun i ↦ V i s)) =ᶠ[𝓝[Icc a b] r]
      fun s ↦ ∑ σ : Fin (p + 1) → ι, (∏ i : Fin (p + 1), c i (σ i) s) *
        evalCov I M p (T (γ s)) (fun i ↦ F (σ i) (γ s)) := by
    have hall : ∀ᶠ s in 𝓝[Icc a b] r, ∀ i, V i s = ∑ k : ι, c i k s • F k (γ s) :=
      eventually_all.mpr hV_repr
    filter_upwards [hall] with s hs
    have harg : (fun i ↦ V i s) = fun i ↦ ∑ k : ι, c i k s • F k (γ s) := funext hs
    rw [harg]
    exact evalCov_comp_sum_smul_aux p (T (γ s)) (fun i k ↦ c i k s) (fun k ↦ F k (γ s))
  have hterm_deriv (σ : Fin (p + 1) → ι) :
      HasDerivWithinAt
        (fun s ↦ (∏ i : Fin (p + 1), c i (σ i) s) *
          evalCov I M p (T (γ s)) (fun i ↦ F (σ i) (γ s)))
        ((∏ i : Fin (p + 1), c i (σ i) r) *
          evalCov I M (p + 1) (covFormDeriv I M p T x)
            (Fin.cons (curveVelocity I γ r) (fun i ↦ F (σ i) x)))
        (Icc a b) r := by
    have hprod_d :
        HasDerivWithinAt (fun s ↦ ∏ i : Fin (p + 1), c i (σ i) s) 0 (Icc a b) r := by
      have hind : ∀ t : Finset (Fin (p + 1)),
          HasDerivWithinAt (fun s ↦ ∏ i ∈ t, c i (σ i) s) 0 (Icc a b) r := by
        intro t
        classical
        induction t using Finset.induction with
        | empty => simpa only [Finset.prod_empty] using hasDerivWithinAt_const r (Icc a b) (1 : ℝ)
        | insert j t hj iht =>
            simp_rw [Finset.prod_insert hj]
            simpa only [zero_mul, mul_zero, add_zero] using (hc_deriv_zero j (σ j)).fun_mul iht
      exact hind Finset.univ
    have hphi_sm : ContMDiff I 𝓘(ℝ) ∞
        (fun y ↦ evalCov I M p (T y) (fun i ↦ F (σ i) y)) :=
      (contMDiff_covForm_iff (I := I) (M := M) p).mp hT (fun i ↦ F (σ i)) fun i ↦ hF_sm (σ i)
    have hphi_d :
        HasDerivWithinAt (fun s ↦ evalCov I M p (T (γ s)) (fun i ↦ F (σ i) (γ s)))
          (mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ F (σ i) y)) x
            (curveVelocity I γ r))
          (Icc a b) r := by
      have hγ' : HasMFDerivAt 𝓘(ℝ) I γ r
          ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ r)) :=
        hasMFDerivAt_curveVelocity ((hγ r).mdifferentiableAt (by simp))
      exact (hasDerivAt_comp_curve ((hphi_sm x).mdifferentiableAt (by simp)) hγ').hasDerivWithinAt
    have hmvf : mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ F (σ i) y)) x
        (curveVelocity I γ r) =
        evalCov I M (p + 1) (covFormDeriv I M p T x)
          (Fin.cons (curveVelocity I γ r) (fun i ↦ F (σ i) x)) := by
      have h1 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
        ((hT x).mdifferentiableAt (by simp))
        (fun i ↦ (hF_sm (σ i) x).mdifferentiableAt (by simp))
        (curveVelocity I γ r)
      have hsum0 : ∑ l : Fin (p + 1), evalCov I M p (T x)
          (Function.update (fun i ↦ F (σ i) x) l
            (leviCivitaConnection I M (F (σ l)) x (curveVelocity I γ r))) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [hF_cov (σ l), zero_apply]
          have h0vec : (0 : TangentSpace I x) = (0 : ℝ) • (0 : TangentSpace I x) := by simp
          rw [h0vec, evalCov_update_smul, zero_mul]
      rw [evalCov_cons, covFormDeriv_apply, covFormConn_def]
      linarith
    rw [hmvf] at hphi_d
    simpa only [zero_mul, zero_add] using hprod_d.fun_mul hphi_d
  have hsum_d := HasDerivWithinAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦ hterm_deriv σ
  refine (hsum_d.congr_of_eventuallyEq heval_eq (heval_eq.self_of_nhdsWithin hr)).congr_deriv ?_
  have hVr : (fun i ↦ V i r) = fun i ↦ ∑ k : ι, c i k r • F k x :=
    funext fun i ↦ (hV_repr i).self_of_nhdsWithin hr
  rw [hVr, evalCov_cons]
  simp_rw [evalCov_cons]
  exact (evalCov_comp_sum_smul_aux p (covFormDeriv I M p T x (curveVelocity I γ r))
    (fun i k ↦ c i k r) (fun k ↦ F k x)).symm

end AlongCurveDeriv

section GeodesicInterpolation

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem evalCov_cast_eq {p : ℕ} (S : Π y : M, CovForm I M (p + 1) y)
    {y x : M} (hyx : y = x) (w : TangentSpace I x) (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M (p + 1) (S y)
      (Fin.cons (cast (by rw [hyx]) w) (fun i ↦ cast (by rw [hyx]) (v i))) =
      evalCov I M (p + 1) (S x) (Fin.cons w v) := by
  subst hyx; rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem norm_cast_tangent [RiemannianBundle (fun z : M ↦ TangentSpace I z)]
    {y x : M} (hyx : y = x) (w : TangentSpace I x) :
    ‖(cast (by rw [hyx]) w : TangentSpace I y)‖ = ‖w‖ := by
  subst hyx; rfl

/-- **1D Geodesic Taylor Interpolation on a Compact Boundaryless Riemannian Manifold**:
if `|T(x)|² ≤ A²` and `|∇² T(x)|² ≤ B²` (`0 ≤ A, 0 ≤ B`) everywhere on `M`, then
`|∇ T(x)|² ≤ 4 * (finrank ℝ E)^(p + 2) * A * B` at every point `x : M`. -/
theorem covFormNormSq_covFormDeriv_le_of_second [CompactSpace M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : ℕ} {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT_bd : ∀ x : M, covFormNormSq I M p (T x) ≤ A ^ 2)
    (hT2_bd : ∀ x : M,
      covFormNormSq I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x) ≤ B ^ 2)
    (x : M) :
    covFormNormSq I M (p + 1) (covFormDeriv I M p T x) ≤
      4 * (finrank ℝ E : ℝ) ^ (p + 2) * (A * B) := by
  let ι := Fin (finrank ℝ (TangentSpace I x))
  let ob := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hpt : ∀ (w : TangentSpace I x) (v : Fin (p + 1) → TangentSpace I x),
      ‖w‖ = 1 → (∀ i, ‖v i‖ = 1) →
      |evalCov I M (p + 1) (covFormDeriv I M p T x) (Fin.cons w v)| ≤
        2 * Real.sqrt (A * B) := by
    intro w v hw hv
    refine abs_le_two_sqrt_mul_of_forall_pos hA hB fun h hh ↦ ?_
    let γ : ℝ → M := maximalGeodesic I M x w
    have hγ_geo : IsGeodesicCurveOnFrom I γ univ x w :=
      isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace x w
    have hγ_sm : ContMDiff 𝓘(ℝ) I 2 γ :=
      (contMDiffOn_univ.mp hγ_geo.isGeodesicCurveOn.contMDiffOn_infty).of_le (by simp)
    have hγ0 : γ 0 = x := hγ_geo.base_eq
    have hγ'0 : curveVelocity I γ 0 = cast (by rw [hγ0]) w := by
      have hheq := hγ_geo.velocity_heq
      rw [curveVelocityWithin_univ] at hheq
      exact eq_of_heq (hheq.trans (cast_heq (by rw [hγ0]) w).symm)
    have hγ_speed (r : ℝ) : ‖curveVelocity I γ r‖ = 1 := by
      have hs := hγ_geo.isGeodesicCurveOn.norm_curveVelocityWithin_eq
        isPreconnected_univ (mem_univ r) (mem_univ 0)
      rw [curveVelocityWithin_univ] at hs
      have h0n : ‖curveVelocity I γ 0‖ = ‖w‖ := by
        rw [hγ'0]; exact norm_cast_tangent hγ0 w
      rw [hs, h0n, hw]
    have hpar_ex : ∀ i : Fin (p + 1),
        ∃ V : ∀ r, TangentSpace I (γ r),
          V 0 = cast (by rw [hγ0]) (v i) ∧
          (∀ r ∈ Icc 0 h,
            DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) (Icc 0 h) r) ∧
          (∀ r ∈ Icc 0 h, alongCurveWithin (leviCivitaConnection I M) γ V (Icc 0 h) r = 0) ∧
          (∀ r ∈ Icc 0 h, ‖V r‖ = 1) := fun i ↦ by
      obtain ⟨V, hV0, hVd, hVp, hVn⟩ :=
        exists_parallel_on_Icc hγ_sm hh (cast (by rw [hγ0]) (v i))
      have hnorm0 : ‖(cast (by rw [hγ0]) (v i) : TangentSpace I (γ 0))‖ = 1 := by
        rw [norm_cast_tangent hγ0 (v i), hv i]
      exact ⟨V, hV0, hVd, hVp, fun r hr ↦ (hVn r hr).trans hnorm0⟩
    choose V hV0 hVd hVp hVn using hpar_ex
    let f : ℝ → ℝ := fun s ↦ evalCov I M p (T (γ s)) (fun i ↦ V i s)
    let f' : ℝ → ℝ := fun s ↦ evalCov I M (p + 1) (covFormDeriv I M p T (γ s))
      (Fin.cons (curveVelocity I γ s) (fun i ↦ V i s))
    let f'' : ℝ → ℝ := fun s ↦
      evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) (γ s))
        (Fin.cons (curveVelocity I γ s) (Fin.cons (curveVelocity I γ s) (fun i ↦ V i s)))
    have hf_d : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s := fun s hs ↦
      hasDerivWithinAt_evalCov_alongCurve hT hγ_sm hh hVd hVp hs
    let W : Fin (p + 2) → ∀ r, TangentSpace I (γ r) := Fin.cons (curveVelocity I γ) V
    have hvel_diff_at (s : ℝ) :
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ s)) s :=
      differentiableAt_sectionCoord_curveVelocity γ hγ_sm.contMDiffOn isOpen_univ (mem_univ s)
    have hvel_par : ∀ s ∈ Icc 0 h,
        alongCurveWithin (leviCivitaConnection I M) γ (curveVelocity I γ) (Icc 0 h) s = 0 := by
      intro s hs
      have hacc : alongCurveWithin (leviCivitaConnection I M) γ
          (curveVelocity I γ) univ s = 0 := by
        have h0 := hγ_geo.isGeodesicCurveOn.accelerationWithin_eq_zero s (mem_univ s)
        rw [accelerationWithin_def, curveVelocityWithin_univ] at h0
        exact h0
      have hγ_cd : DifferentiableWithinAt ℝ (extChartAt I (γ s) ∘ γ) univ s :=
        (((contMDiffAt_extChartAt' (mem_chart_source H (γ s))).comp s (hγ_sm s)
          |>.mdifferentiableAt (by simp)).differentiableAt).differentiableWithinAt
      have hsub := alongCurveWithin_subset (leviCivitaConnection I M) γ (curveVelocity I γ)
        (subset_univ (Icc 0 h)) (uniqueDiffOn_Icc hh s hs)
        (hvel_diff_at s).differentiableWithinAt hγ_cd
      rw [hsub, hacc]
    have hW_diff : ∀ j s, s ∈ Icc 0 h →
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (W j) (γ s)) (Icc 0 h) s := by
      intro j s hs
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa only [W, Fin.cons_zero] using (hvel_diff_at s).differentiableWithinAt
      · simpa only [W, Fin.cons_succ] using hVd i s hs
    have hW_par : ∀ j s, s ∈ Icc 0 h →
        alongCurveWithin (leviCivitaConnection I M) γ (W j) (Icc 0 h) s = 0 := by
      intro j s hs
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa only [W, Fin.cons_zero] using hvel_par s hs
      · simpa only [W, Fin.cons_succ] using hVp i s hs
    have hf'_d : ∀ s ∈ Icc 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s := fun s hs ↦ by
      have h1 := hasDerivWithinAt_evalCov_alongCurve (contMDiff_covFormDeriv I M p hT)
        hγ_sm hh hW_diff hW_par hs
      have heq_f' :
          (fun q ↦ evalCov I M (p + 1) (covFormDeriv I M p T (γ q)) (fun j ↦ W j q)) =
          f' := by
        ext q; dsimp only [f']
        congr 1; ext j; refine Fin.cases rfl (fun i ↦ rfl) j
      have heq_f'' : evalCov I M (p + 2)
          (covFormDeriv I M (p + 1) (covFormDeriv I M p T) (γ s))
          (Fin.cons (curveVelocity I γ s) (fun j ↦ W j s)) = f'' s := by
        dsimp only [f'']; congr 1; ext k
        refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun i ↦ rfl) j) k
      rwa [heq_f', heq_f''] at h1
    have hf_bd (s : ℝ) (hs : s ∈ Icc 0 h) : |f s| ≤ A := by
      have hcs := abs_evalCov_le p (T (γ s)) (fun i ↦ V i s)
      have hprod : ∏ i : Fin (p + 1), ‖V i s‖ = 1 :=
        Finset.prod_eq_one fun i _ ↦ hVn i s hs
      have hsq : Real.sqrt (covFormNormSq I M p (T (γ s))) ≤ A := by
        simpa only [Real.sqrt_sq hA] using Real.sqrt_le_sqrt (hT_bd (γ s))
      rw [hprod, mul_one] at hcs
      exact le_trans hcs hsq
    have hf''_bd (s : ℝ) (hs : s ∈ Ioo 0 h) : |f'' s| ≤ B := by
      have hs' : s ∈ Icc 0 h := ⟨hs.1.le, hs.2.le⟩
      have hcs := abs_evalCov_le (p + 2)
        (covFormDeriv I M (p + 1) (covFormDeriv I M p T) (γ s))
        (Fin.cons (curveVelocity I γ s) (Fin.cons (curveVelocity I γ s) (fun i ↦ V i s)))
      have hprod :
          ∏ k : Fin (p + 3),
            ‖(Fin.cons (curveVelocity I γ s)
              (Fin.cons (curveVelocity I γ s) (fun i ↦ V i s)) :
                Fin (p + 3) → _) k‖ = 1 := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hγ_speed s, one_mul]
        exact Finset.prod_eq_one fun i _ ↦ hVn i s hs'
      have hsq : Real.sqrt (covFormNormSq I M (p + 2)
          (covFormDeriv I M (p + 1) (covFormDeriv I M p T) (γ s))) ≤ B := by
        simpa only [Real.sqrt_sq hB] using Real.sqrt_le_sqrt (hT2_bd (γ s))
      rw [hprod, mul_one] at hcs
      exact le_trans hcs hsq
    have htay := taylor_deriv_zero_bound hh
      (fun s hs ↦ (hf_d s hs).continuousWithinAt) hf_d
      (fun s hs ↦ (hf'_d s hs).continuousWithinAt)
      (fun s hs ↦ (hf'_d s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hf_bd 0 (left_mem_Icc.mpr hh.le)) (hf_bd h (right_mem_Icc.mpr hh.le)) hf''_bd
    have hf'0 : f' 0 = evalCov I M (p + 1) (covFormDeriv I M p T x) (Fin.cons w v) := by
      dsimp only [f']
      have hV0_fun : (fun i ↦ V i 0) = fun i ↦ cast (by rw [hγ0]) (v i) := funext hV0
      rw [hγ'0, hV0_fun]
      exact evalCov_cast_eq (covFormDeriv I M p T) hγ0 w v
    rwa [hf'0] at htay
  rw [covFormNormSq_def, covFormInner_eq_sum I M (p + 1) ob]
  calc ∑ σ : Fin (p + 2) → ι,
          evalCov I M (p + 1) (covFormDeriv I M p T x) (ob ∘ σ) *
            evalCov I M (p + 1) (covFormDeriv I M p T x) (ob ∘ σ)
      ≤ ∑ _σ : Fin (p + 2) → ι, (2 * Real.sqrt (A * B)) ^ 2 := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have h1 := hpt (ob (σ 0)) (fun i ↦ ob (σ i.succ)) (ob.orthonormal.1 (σ 0))
          (fun i ↦ ob.orthonormal.1 (σ i.succ))
        have hcons : Fin.cons (ob (σ 0)) (fun i : Fin (p + 1) ↦ ob (σ i.succ)) = ob ∘ σ := by
          ext k; refine Fin.cases rfl (fun i ↦ rfl) k
        rw [hcons] at h1
        rw [← sq, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (evalCov I M (p + 1)
          (covFormDeriv I M p T x) (ob ∘ σ))]) h1
    _ = ((Fintype.card (Fin (p + 2) → ι) : ℕ) : ℝ) * (2 * Real.sqrt (A * B)) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * (finrank ℝ E : ℝ) ^ (p + 2) * (A * B) := by
        have hcard : Fintype.card (Fin (p + 2) → ι) = (finrank ℝ E) ^ (p + 2) := by
          simp only [Fintype.card_fun, Fintype.card_fin, ι]
          rfl
        rw [hcard, Nat.cast_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hB)]
        ring

/-- Metric-parameterized iterated covariant derivative `∇^k_g T` of a `(0, p+1)`-form `T`. -/
def metricIteratedCovDeriv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) : (k : ℕ) → (Π x : M, CovForm I M p x) → Π x : M, CovForm I M (p + k) x
  | 0, T => T
  | k + 1, T => metricCovFormDeriv g (p + k) (metricIteratedCovDeriv g p k T)

/-- Metric-parameterized squared norm `|T|^2_g(x)` of a `(0, p+1)`-form `T`. -/
def metricCovFormNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  covFormNormSq I M p (T x)

omit [T2Space M] in
theorem metricCovFormNormSq_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) :
    0 ≤ metricCovFormNormSq g p T x := by
  dsimp only [metricCovFormNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact covFormNormSq_nonneg I M p (T x)

omit [T2Space M] in
theorem metricCovFormNormSq_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) :
    metricCovFormNormSq g p T x =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
       covFormNormSq I M p (T x)) := by rfl

omit [T2Space M] in
theorem metricIteratedCovDeriv_zero
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) (T : Π x : M, CovForm I M p x) :
    metricIteratedCovDeriv g p 0 T = T := by rfl

omit [T2Space M] in
theorem metricIteratedCovDeriv_succ
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p k : ℕ) (T : Π x : M, CovForm I M p x) :
    metricIteratedCovDeriv g p (k + 1) T =
      metricCovFormDeriv g (p + k) (metricIteratedCovDeriv g p k T) := by rfl

theorem contMDiff_metricIteratedCovDeriv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ∀ k : ℕ, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + k))) ∞
      (covFormSection I M (p + k) (metricIteratedCovDeriv g p k T))
  | 0 => hT
  | k + 1 => by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      have hk := contMDiff_metricIteratedCovDeriv g p hT k
      have heq : metricIteratedCovDeriv g p (k + 1) T =
          covFormDeriv I M (p + k) (metricIteratedCovDeriv g p k T) :=
        funext fun x ↦ metricCovFormDeriv_eq_covFormDeriv g (fun _ _ _ ↦ rfl) (p + k) hk x
      rw [heq]
      exact contMDiff_covFormDeriv I M (p + k) hk

/-- **Inductive Exponential-Decay Interpolation along a Metric Family**:
if a time-dependent family of smooth `(0, p+1)`-forms `T(τ)` decays exponentially in `g(τ)`-norm
(`|T(τ)|² ≤ C₀ e^{-δ₀ τ}`) and all its `g(τ)`-covariant derivatives `∇^m T(τ)` are
uniformly bounded on `[τ₀, ∞)`, then EVERY covariant derivative `∇^k T(τ)` decays exponentially
in `g(τ)`-norm on `[τ₀, ∞)`! -/
theorem metricCovFormNormSq_iteratedCovDeriv_exp_decay [CompactSpace M] [I.Boundaryless]
    (hdim : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p : ℕ} {T : ℝ → Π x : M, CovForm I M p x} {τ₀ : ℝ}
    (hT_sm : ∀ τ ≥ τ₀,
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p (T τ)))
    (hdecay0 : ∃ C₀ > 0, ∃ δ₀ > 0, ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) p (T τ) x ≤ C₀ * Real.exp (-δ₀ * τ))
    (hbdd : ∀ m : ℕ, ∃ M_m > 0, ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) (p + m) (metricIteratedCovDeriv (g τ) p m (T τ)) x ≤ M_m) :
    ∀ k : ℕ, ∃ C_k > 0, ∃ δ_k > 0, ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) (p + k) (metricIteratedCovDeriv (g τ) p k (T τ)) x ≤
        C_k * Real.exp (-δ_k * τ) := by
  intro k
  induction k with
  | zero => exact hdecay0
  | succ k ih =>
      obtain ⟨Ck, hCk, δk, hδk, hle_k⟩ := ih
      obtain ⟨M₂, hM₂, hle_2⟩ := hbdd (k + 2)
      let Cnext : ℝ := 4 * (finrank ℝ E : ℝ) ^ (p + k + 2) * Real.sqrt (Ck * M₂)
      have hdim_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
      have hCnext_pos : 0 < Cnext := by dsimp only [Cnext]; positivity
      refine ⟨Cnext, hCnext_pos, δk / 2, by positivity, fun τ hτ x ↦ ?_⟩
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g τ).toRiemannianMetric⟩
      let Tk : Π y : M, CovForm I M (p + k) y := metricIteratedCovDeriv (g τ) p k (T τ)
      have hTk_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + k))) ∞
          (covFormSection I M (p + k) Tk) :=
        contMDiff_metricIteratedCovDeriv (g τ) p (hT_sm τ hτ) k
      have hstep1 : metricIteratedCovDeriv (g τ) p (k + 1) (T τ) =
          covFormDeriv I M (p + k) Tk :=
        funext fun y ↦
          metricCovFormDeriv_eq_covFormDeriv (g τ) (fun _ _ _ ↦ rfl) (p + k) hTk_sm y
      have hstep2 : metricIteratedCovDeriv (g τ) p (k + 2) (T τ) =
          covFormDeriv I M (p + k + 1) (covFormDeriv I M (p + k) Tk) := by
        change metricCovFormDeriv (g τ) (p + (k + 1))
          (metricIteratedCovDeriv (g τ) p (k + 1) (T τ)) = _
        rw [hstep1]
        exact funext fun y ↦
          metricCovFormDeriv_eq_covFormDeriv (g τ) (fun _ _ _ ↦ rfl) (p + k + 1)
            (contMDiff_covFormDeriv I M (p + k) hTk_sm) y
      let A : ℝ := Real.sqrt (Ck * Real.exp (-δk * τ))
      let B : ℝ := Real.sqrt M₂
      have hA : 0 ≤ A := Real.sqrt_nonneg _
      have hB : 0 ≤ B := Real.sqrt_nonneg _
      have hA_bd : ∀ y : M, covFormNormSq I M (p + k) (Tk y) ≤ A ^ 2 := fun y ↦ by
        rw [Real.sq_sqrt (by positivity)]
        exact hle_k τ hτ y
      have hB_bd : ∀ y : M,
          covFormNormSq I M (p + k + 2)
            (covFormDeriv I M (p + k + 1) (covFormDeriv I M (p + k) Tk) y) ≤ B ^ 2 := fun y ↦ by
        rw [Real.sq_sqrt hM₂.le, ← hstep2]
        exact hle_2 τ hτ y
      have hinterp := covFormNormSq_covFormDeriv_le_of_second hTk_sm hA hB hA_bd hB_bd x
      have hAB : A * B = Real.sqrt (Ck * M₂) * Real.exp (-(δk / 2) * τ) := by
        dsimp only [A, B]
        rw [← Real.sqrt_mul (by positivity)]
        have hexp : Real.exp (-δk * τ) = Real.exp (-(δk / 2) * τ) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hexp, mul_comm (Ck * _) M₂, ← mul_assoc, mul_comm M₂ Ck,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
      have hgoal_eq : metricCovFormNormSq (g τ) (p + (k + 1))
          (metricIteratedCovDeriv (g τ) p (k + 1) (T τ)) x =
          covFormNormSq I M (p + k + 1) (covFormDeriv I M (p + k) Tk x) := by
        rw [hstep1]; rfl
      rw [hgoal_eq]
      rw [hAB] at hinterp
      dsimp only [Cnext]
      linarith

end GeodesicInterpolation

end TauCeti.Manifold
