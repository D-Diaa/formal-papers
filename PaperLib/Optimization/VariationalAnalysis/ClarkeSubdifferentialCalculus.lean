/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.MetricSlope
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PaperLib.Optimization.VariationalAnalysis.BanachClarke
import PaperLib.Optimization.VariationalAnalysis.EpigraphicalConvergence
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Clarke Nonsmooth Calculus, Moreau–Yosida Envelopes, and Epi-Convergence

Clarke generalized subdifferential calculus, Lebourg's mean-value theorem, Ekeland's variational
principle, quadratic Moreau–Yosida envelopes and proximal mappings (`highOrderMoreauEnv g 2`,
`highOrderProxOp g 2`), Mordukhovich limiting subdifferential sum rules, and Rockafellar–Wets
epigraphical argmin stability on `TauCeti.TendstoGamma`, all proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Clarke nonsmooth calculus and Lebourg's mean-value theorem**: weak$^*$-compactness and
   support-function representation (`clarkeSubdiff_nonempty_compact_convex`,
   `clarkeDirDeriv_eq_support`), finite pointwise-max active-set and combined calculus rules
   (`clarkeSubdiff_finset_sup'_subset_convexHull`, `clarkeSubdiff_sum_max_convex`),
   finite-dimensional Rademacher Haar-null-avoiding convex-hull representation
   (`clarkeSubdiff_rademacher_hull`), and Lebourg's mean-value theorem
   (`clarke_lebourg_meanValue`).
2. **Ekeland, Moreau–Yosida, limiting sum rule, and epigraphical argmin stability**:
   `ekeland_variational_principle`, `moreauEnvelope_monotone_prox_subdiff`,
   `limitingSubdiff_sum_rule`, and `tendstoGamma_argmin_stability`, together with hypothesis
   sharpness counterexamples.

## Main results

* `PaperLib.Optimization.VariationalAnalysis.clarkeSubdiff_nonempty_compact_convex`: nonemptiness,
  convexity, norm-closedness, dual-ball containment, and weak$^*$-compactness of `clarkeSubdiff`.
* `PaperLib.Optimization.VariationalAnalysis.clarkeDirDeriv_eq_support`: support-function
  representation and attainment for `clarkeDirDeriv`.
* `PaperLib.Optimization.VariationalAnalysis.clarkeSubdiff_finset_sup'_subset_convexHull`,
  `PaperLib.Optimization.VariationalAnalysis.clarkeSubdiff_sum_max_convex`: Fermat, negation, sum,
  active-set finite-maximum, and convex-subdifferential calculus rules.
* `PaperLib.Optimization.VariationalAnalysis.clarkeSubdiff_rademacher_hull`: Rademacher
  Haar-null-avoiding convex-hull characterization in finite dimensions.
* `PaperLib.Optimization.VariationalAnalysis.clarke_lebourg_meanValue`: Lebourg's nonsmooth
  mean-value theorem.
* `PaperLib.Optimization.VariationalAnalysis.ekeland_variational_principle`: Ekeland's variational
  principle on complete metric spaces.
* `PaperLib.Optimization.VariationalAnalysis.moreauEnvelope_monotone_prox_subdiff`: nonemptiness,
  compactness, monotonicity, convergence, and proximal Fréchet subgradients for quadratic
  Moreau–Yosida envelopes.
* `PaperLib.Optimization.VariationalAnalysis.limitingSubdiff_sum_rule`: finite-dimensional
  Mordukhovich limiting subdifferential Lipschitz sum rule.
* `PaperLib.Optimization.VariationalAnalysis.tendstoGamma_argmin_stability`: Rockafellar–Wets
  Theorem 7.33 argmin stability under sequential $\Gamma$-convergence.
* `PaperLib.Optimization.VariationalAnalysis.sharpness_clarkeSubdiff_empty_without_locallyLipschitz`
* `PaperLib.Optimization.VariationalAnalysis.sharpness_moreauEnvelope_without_quadratic_minorant`:
  sharpness counterexamples for local Lipschitzness and quadratic minorant assumptions.

## References

* F. H. Clarke, *Optimization and Nonsmooth Analysis*, SIAM, 1990, ISBN 978-0-89871-256-8,
  doi:10.1137/1.9781611971309.
* G. Lebourg, *Generic differentiability of Lipschitzian functions*, Trans. Amer. Math. Soc.
  **256** (1979), 125–144, doi:10.1090/s0002-9947-1979-0546911-1.
* I. Ekeland, *On the variational principle*, J. Math. Anal. Appl. **47** (1974), 324–353,
  doi:10.1016/0022-247x(74)90025-0.
* J. J. Moreau, *Proximité et dualité dans un espace hilbertien*, Bull. Soc. Math. France **93**
  (1965), 273–299, doi:10.24033/bsmf.1625.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998, ISBN 3-540-62772-3,
  doi:10.1007/978-3-642-02431-3.
* B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I: Basic Theory*,
  Springer, 2006, ISBN 978-3-540-25437-9, doi:10.1007/3-540-31247-1.

## Tags

Clarke subdifferential, Lebourg mean-value theorem, Ekeland variational principle,
Moreau-Yosida envelope, limiting subdifferential, epi-convergence
-/

public section

open Filter Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace PaperLib.Optimization.VariationalAnalysis

/-! ### Clarke Nonsmooth Calculus and Lebourg's Mean-Value Theorem -/

section ClarkeCalculusAndLebourg

/-- Nonemptiness, convexity, norm-closedness, dual-ball containment, and weak$^*$-compactness
of the Clarke subdifferential $\partial_C f(\bar{x})$ in `WeakDual ℝ E`. -/
theorem clarkeSubdiff_nonempty_compact_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ} {f : E → ℝ} {xBar : E}
    (hf : IsLocallyLipschitzWithAt L f xBar) :
    (clarkeSubdiff f xBar).Nonempty ∧
      Convex ℝ (clarkeSubdiff f xBar) ∧
      IsClosed (clarkeSubdiff f xBar) ∧
      clarkeSubdiff f xBar ⊆ Metric.closedBall 0 L ∧
      IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f xBar) :=
  ⟨hf.nonempty_clarkeSubdiff, convex_clarkeSubdiff f xBar, isClosed_clarkeSubdiff f xBar,
    fun _ hξ ↦ mem_closedBall_zero_iff.2 (hf.norm_le_of_mem_clarkeSubdiff hξ),
    isCompact_toWeakDual_clarkeSubdiff hf⟩

/-- Support function identity for Clarke's generalized directional derivative:
$f^\circ(\bar{x}; v) = \max_{\xi \in \partial_C f(\bar{x})} \xi(v)$. -/
theorem clarkeDirDeriv_eq_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {xBar : E} (hf : IsLocallyLipschitzWithAt L f xBar) (v : E) :
    clarkeDirDeriv f xBar v = (⨆ ξ ∈ clarkeSubdiff f xBar, (ξ v : EReal)) ∧
      (clarkeDirDeriv f xBar v).toReal =
        sSup ((fun ξ : E →L[ℝ] ℝ ↦ ξ v) '' clarkeSubdiff f xBar) ∧
      ∃ ξ ∈ clarkeSubdiff f xBar, (ξ v : EReal) = clarkeDirDeriv f xBar v :=
  ⟨hf.clarkeDirDeriv_eq_iSup v, hf.toReal_clarkeDirDeriv_eq_sSup v,
    hf.exists_mem_clarkeSubdiff_apply_eq v⟩

/-- Finite pointwise-maximum active-set rule for Clarke subdifferentials on normed spaces:
for $h := \max_{i \in s} f_i$,
$\partial_C h(\bar{x}) \subseteq \mathrm{conv} \bigcup_{i \in I(\bar{x})} \partial_C f_i(\bar{x})$
where $I(\bar{x}) := \{i \in s : f_i(\bar{x}) = h(\bar{x})\}$. -/
theorem clarkeSubdiff_finset_sup'_subset_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ} {xBar : E}
    (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) xBar) :
    clarkeSubdiff (s.sup' hs f) xBar ⊆
      convexHull ℝ (⋃ i ∈ ({i ∈ s | f i xBar = s.sup' hs f xBar} : Set ι),
        clarkeSubdiff (f i) xBar) := by
  classical
  intro ξ hξ
  have hsup_eq : s.sup' hs f = fun y ↦ s.sup' hs fun i ↦ f i y :=
    funext fun y ↦ Finset.sup'_apply hs f y
  obtain ⟨w, z, hw0, hw1, hcomp, hz, rfl⟩ :=
    clarkeSubdiff_sup'_subset hs hf (hsup_eq ▸ hξ)
  let I : Finset ι := s.filter (fun i ↦ f i xBar = s.sup' hs f xBar)
  have hw_out : ∀ i ∈ s, i ∉ I → w i = 0 := fun i his hiI ↦
    (mul_eq_zero.1 (hcomp i his)).resolve_right fun hsub ↦
      hiI (Finset.mem_filter.2 ⟨his, sub_eq_zero.1 (by rwa [Finset.sup'_apply])⟩)
  have hsum_w : ∑ i ∈ I, w i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ s) hw_out).trans hw1
  have hsum_z : ∑ i ∈ I, w i • z i = ∑ i ∈ s, w i • z i :=
    Finset.sum_subset (Finset.filter_subset _ s) fun i his hiI ↦ by simp [hw_out i his hiI]
  have hI_coe : (I : Set ι) = {i | i ∈ s ∧ f i xBar = s.sup' hs f xBar} := by
    ext i; simp [I]
  rw [← hI_coe, ← hsum_z, show ∑ i ∈ I, w i • z i = I.centerMass w z by
    rw [Finset.centerMass, hsum_w, inv_one, one_smul]]
  exact I.centerMass_mem_convexHull (fun i hi ↦ hw0 i (Finset.mem_filter.1 hi).1)
    (by linarith) fun i hi ↦ Set.mem_biUnion hi (hz i (Finset.mem_filter.1 hi).1)

/-- Bundled Clarke subdifferential calculus rules: Fermat's local extremum rule, negation rule,
sum rule, finite pointwise-maximum active-set rule, and convex subdifferential coincidence. -/
theorem clarkeSubdiff_sum_max_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → E → ℝ)
    {f₁ f₂ : E → ℝ} {xBar : E} (hf₁ : IsLocallyLipschitzAt f₁ xBar)
    (hf₂ : IsLocallyLipschitzAt f₂ xBar) (hg : ∀ i ∈ s, IsLocallyLipschitzAt (g i) xBar) :
    (IsLocalExtr f₁ xBar → (0 : E →L[ℝ] ℝ) ∈ clarkeSubdiff f₁ xBar) ∧
      clarkeSubdiff (-f₁) xBar = -clarkeSubdiff f₁ xBar ∧
      clarkeSubdiff (f₁ + f₂) xBar ⊆ clarkeSubdiff f₁ xBar + clarkeSubdiff f₂ xBar ∧
      clarkeSubdiff (s.sup' hs g) xBar ⊆
        convexHull ℝ (⋃ i ∈ ({i ∈ s | g i xBar = s.sup' hs g xBar} : Set ι),
          clarkeSubdiff (g i) xBar) ∧
      (ConvexOn ℝ Set.univ f₁ →
        clarkeSubdiff f₁ xBar =
          TauCeti.subdifferential (evalPairing E) (fun z ↦ (f₁ z : EReal)) xBar) :=
  ⟨zero_mem_clarkeSubdiff_of_isLocalExtr, clarkeSubdiff_neg f₁ xBar,
    clarkeSubdiff_add_subset hf₁ hf₂, clarkeSubdiff_finset_sup'_subset_convexHull s hs hg,
    fun hconv ↦ clarkeSubdiff_eq_subdifferential_of_convexOn hconv hf₁.continuousAt⟩

private lemma exists_eval_eq_of_dual_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) : ∃ v : E, ∀ ξ : E →L[ℝ] ℝ, Λ ξ = ξ v :=
  let g := Λ.toLinearMap.comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap
  ⟨(Module.evalEquiv ℝ E).symm g, fun ξ ↦ (Module.apply_evalEquiv_symm_apply ℝ E ξ g).symm⟩

private lemma tendsto_of_dist_lt_inv_succ {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {x : α}
    (h : ∀ n : ℕ, dist (u n) x < ((n : ℝ) + 1)⁻¹) : Tendsto u atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (h n).le)
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

private lemma diff_div_le_of_ae_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E}
    [μ.IsAddHaarMeasure] {f : E → ℝ} {S : Set E} (hS : μ S = 0) {K : ℝ≥0} {x v : E} {r α : ℝ}
    (hr : 0 < r) (hf : LipschitzOnWith K f (Metric.ball x (2 * r)))
    (hderiv_le : ∀ z ∈ Metric.ball x (2 * r), z ∉ S → DifferentiableAt ℝ f z → fderiv ℝ f z v ≤ α)
    {y : E} (hy : y ∈ Metric.ball x r) {t : ℝ} (ht : 0 < t) (htv : t * ‖v‖ < r) :
    (f (y + t • v) - f y) / t ≤ α := by
  -- Step 1: Collect points where `f` fails to be differentiable or lies in `S`, and thicken to `T`.
  have hnot_diff : μ {z ∈ Metric.ball x (2 * r) | ¬ DifferentiableAt ℝ f z} = 0 := by
    rw [show {z ∈ Metric.ball x (2 * r) | ¬ DifferentiableAt ℝ f z} =
        {z | ¬ (z ∈ Metric.ball x (2 * r) → DifferentiableAt ℝ f z)} by ext; simp]
    exact MeasureTheory.ae_iff.1 (LocallyLipschitzOn.ae_differentiableAt_of_mem (μ := μ)
      (fun _ hz ↦ ⟨K, Metric.ball x (2 * r),
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz), hf⟩) Metric.isOpen_ball)
  let N₀ : Set E := S ∪ {z ∈ Metric.ball x (2 * r) | ¬ DifferentiableAt ℝ f z}
  let T : Set E := MeasureTheory.toMeasurable μ N₀
  have hNT : N₀ ⊆ T := MeasureTheory.subset_toMeasurable μ N₀
  have hT_null : μ T = 0 :=
    (MeasureTheory.measure_toMeasurable N₀).trans (MeasureTheory.measure_union_null hS hnot_diff)
  -- Step 2: By Fubini, almost every base point `w` avoids `T` along `[0, t] • v`.
  have hA : MeasurableSet {p : E × ℝ | p.1 + p.2 • v ∈ T} :=
    (MeasureTheory.measurableSet_toMeasurable μ N₀).preimage
      (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hprod : (μ.prod (MeasureTheory.volume.restrict (Set.Icc 0 t)))
      {p : E × ℝ | p.1 + p.2 • v ∈ T} = 0 := by
    rw [MeasureTheory.Measure.prod_apply_symm hA]
    have hslice_null (s : ℝ) : μ ((fun w : E ↦ (w, s)) ⁻¹' {p | p.1 + p.2 • v ∈ T}) = 0 := by
      change μ ((fun w : E ↦ w + s • v) ⁻¹' T) = 0
      rw [MeasureTheory.measure_preimage_add_right, hT_null]
    simp_rw [hslice_null]; simp
  have hae : ∀ᵐ w ∂μ, ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)), w + s • v ∉ T :=
    MeasureTheory.Measure.ae_ae_of_ae_prod (MeasureTheory.ae_iff.2 (by
      rw [show {p : E × ℝ | ¬ p.1 + p.2 • v ∉ T} = {p : E × ℝ | p.1 + p.2 • v ∈ T} by ext; simp]
      exact hprod))
  -- Step 3: Approximate `y` by a sequence `w n → y` of good lines and integrate `α` on `[0, t]`.
  choose w hw_mem hw_good using fun n : ℕ ↦
    (MeasureTheory.Measure.dense_of_ae hae).inter_open_nonempty
      _ (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ⟨y, Metric.mem_ball_self (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹), hy⟩
  have hstep {z : E} {s : ℝ} (hz : z ∈ Metric.ball x r) (hs : s ∈ Set.Icc 0 t) :
      z + s • v ∈ Metric.ball x (2 * r) := by
    rw [Metric.mem_ball]
    have hdist_step : dist (z + s • v) z = s * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    linarith [dist_triangle (z + s • v) z x, Metric.mem_ball.1 hz,
      mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)]
  have hw_bound (n : ℕ) : f (w n + t • v) - f (w n) ≤ t * α := by
    let g : ℝ → ℝ := f ∘ fun s ↦ w n + s • v
    have hline : LipschitzOnWith ‖v‖₊ (fun s : ℝ ↦ w n + s • v) (Set.uIcc 0 t) :=
      lipschitzOnWith_iff_dist_le_mul.2 fun _ _ _ _ ↦ by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.dist_eq,
          Real.norm_eq_abs, coe_nnNorm, mul_comm]
    have hg := (hf.comp hline fun s hs ↦
      hstep (hw_mem n).2 (Set.uIcc_of_le ht.le ▸ hs)).absolutelyContinuousOnInterval
    rw [show f (w n + t • v) - f (w n) = g t - g 0 by simp [g], ← hg.integral_deriv_eq_sub,
      show t * α = ∫ _ in (0 : ℝ)..t, α by simp]
    refine intervalIntegral.integral_mono_ae_restrict ht.le hg.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hw_good n] with s hs hnotT
    have hsb := hstep (hw_mem n).2 hs
    have hd : DifferentiableAt ℝ f (w n + s • v) := by_contra fun h ↦ hnotT (hNT (.inr ⟨hsb, h⟩))
    have hline_d : HasDerivAt (fun τ : ℝ ↦ w n + τ • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add (w n)
    exact (hd.hasFDerivAt.comp_hasDerivAt s hline_d).deriv ▸
      hderiv_le _ hsb (fun h ↦ hnotT (hNT (.inl h))) hd
  have hw_t : Tendsto w atTop (𝓝 y) :=
    tendsto_of_dist_lt_inv_succ fun n ↦ Metric.mem_ball.1 (hw_mem n).1
  exact (div_le_iff₀ ht).2 (mul_comm t α ▸ le_of_tendsto
    (((hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
      (hstep hy ⟨ht.le, le_rfl⟩))).tendsto.comp (hw_t.add tendsto_const_nhds)).sub
      ((hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) hy))).tendsto.comp hw_t)) (.of_forall hw_bound))

/-- Rademacher convex-hull representation of `clarkeSubdiff` in finite dimensions: for any
Haar-null set `N`, $\partial_C f(\bar{x})$ is the convex hull of all limits of $Df(x_k)$ along
sequences $x_k \to \bar{x}$ of differentiability points outside `N`. -/
theorem clarkeSubdiff_rademacher_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} {xBar : E} (hf : IsLocallyLipschitzAt f xBar) {N : Set E} (hN : μ N = 0) :
    clarkeSubdiff f xBar =
      convexHull ℝ {ξ : E →L[ℝ] ℝ | ∃ u : ℕ → E, Tendsto u atTop (𝓝 xBar) ∧
        (∀ k, u k ∉ N ∧ DifferentiableAt ℝ f (u k)) ∧
        Tendsto (fun k ↦ fderiv ℝ f (u k)) atTop (𝓝 ξ)} := by
  let B : Set (E →L[ℝ] ℝ) := {ξ | ∃ u : ℕ → E, Tendsto u atTop (𝓝 xBar) ∧
    (∀ k, u k ∉ N ∧ DifferentiableAt ℝ f (u k)) ∧
    Tendsto (fun k ↦ fderiv ℝ f (u k)) atTop (𝓝 ξ)}
  refine subset_antisymm ?_ (convexHull_min
    (fun _ ⟨u, hu, hd, hlim⟩ ↦ bouligandJacobian_subset_clarkeSubdiff f xBar
      ⟨u, hu, fun k ↦ (hd k).2, hlim⟩) (convex_clarkeSubdiff f xBar))
  -- Step 1: Show the cluster set `B` is closed and bounded, hence compact.
  obtain ⟨K₀, hK₀⟩ := hf
  obtain ⟨U, hU, hlip⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1
    (by rwa [Real.coe_toNNReal K₀ hK₀.nonneg] : IsLocallyLipschitzWithAt (K₀.toNNReal : ℝ) f xBar)
  let K : ℝ≥0 := K₀.toNNReal
  have hB_closed : IsClosed B := by
    refine isSeqClosed_iff_isClosed.1 fun ξs ξ hξs hξ ↦ ?_
    choose y hyN hyd hyx hyf using fun n : ℕ ↦ show ∃ y : E, y ∉ N ∧ DifferentiableAt ℝ f y ∧
        dist y xBar < ((n : ℝ) + 1)⁻¹ ∧ dist (fderiv ℝ f y) (ξs n) < ((n : ℝ) + 1)⁻¹ by
      obtain ⟨u, hux, hud, huf⟩ := hξs n
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨k, hk1, hk2⟩ := ((hux.eventually (Metric.ball_mem_nhds xBar hpos)).and
        (huf.eventually (Metric.ball_mem_nhds (ξs n) hpos))).exists
      exact ⟨u k, (hud k).1, (hud k).2, Metric.mem_ball.1 hk1, Metric.mem_ball.1 hk2⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact ⟨y, tendsto_of_dist_lt_inv_succ hyx, fun k ↦ ⟨hyN k, hyd k⟩,
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (dist_triangle (fderiv ℝ f (y n)) (ξs n) ξ).trans
          (add_le_add (hyf n).le le_rfl))
        (by simpa using hinv.add (tendsto_iff_dist_tendsto_zero.1 hξ)))⟩
  have hB_comp : IsCompact B :=
    (isCompact_closedBall (0 : E →L[ℝ] ℝ) K).of_isClosed_subset hB_closed
    fun _ ⟨u, hu, _, hlim⟩ ↦ mem_closedBall_zero_iff.2 (le_of_tendsto hlim.norm
      ((hu.eventually (interior_mem_nhds.2 hU)).mono fun _ hk ↦
        norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 hk) hlip))
  -- Step 2: Separate any `ξ₀ ∉ convexHull ℝ B` by Hahn–Banach and contradict `fderiv` bounds.
  intro ξ₀ hξ₀
  by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ B) hB_comp.convexHull.isClosed hnot
  obtain ⟨v, hv⟩ := exists_eval_eq_of_dual_clm Λ
  have hr_exists : ∃ r > 0, Metric.ball xBar (2 * r) ⊆ interior U ∧
      ∀ z ∈ Metric.ball xBar (2 * r), z ∉ N → DifferentiableAt ℝ f z → fderiv ℝ f z v ≤ α := by
    by_contra hno; push Not at hno
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
    let rn (n : ℕ) : ℝ := min (r₀ / 2) (((n : ℝ) + 1)⁻¹ / 2)
    choose zs hzs_b hzsN hzsd hzs_gt using fun n ↦
      hno (rn n) (lt_min (half_pos hr₀) (by positivity))
        ((Metric.ball_subset_ball (by linarith [min_le_left (r₀ / 2) (((n : ℝ) + 1)⁻¹ / 2)])).trans
          hball₀)
    obtain ⟨M, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E →L[ℝ] ℝ) K).tendsto_subseq
      fun n ↦ mem_closedBall_zero_iff.2 <| norm_fderiv_le_of_lipschitzOn ℝ
        (Filter.mem_of_superset (isOpen_interior.mem_nhds (hball₀
          ((Metric.mem_ball.1 (hzs_b n)).trans_le
            (by linarith [min_le_left (r₀ / 2) (((n : ℝ) + 1)⁻¹ / 2)])))) interior_subset) hlip
    have hzs_t : Tendsto zs atTop (𝓝 xBar) := tendsto_of_dist_lt_inv_succ fun n ↦
      (Metric.mem_ball.1 (hzs_b n)).trans_le
        (by linarith [min_le_right (r₀ / 2) (((n : ℝ) + 1)⁻¹ / 2)])
    exact (hv M ▸ hlt M (subset_convexHull ℝ B ⟨zs ∘ φ, hzs_t.comp hφ.tendsto_atTop,
      fun k ↦ ⟨hzsN (φ k), hzsd (φ k)⟩, hlim⟩)).not_ge
      (ge_of_tendsto ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto M |>.comp hlim)
        (.of_forall fun k ↦ (hzs_gt (φ k)).le))
  -- Step 3: Integrate the `a.e.` derivative bound via `diff_div_le_of_ae_fderiv_le` to bound
  -- `clarkeDirDeriv f xBar v ≤ α`, contradicting `α < ξ₀ v`.
  obtain ⟨r, hr, hball_sub, hderiv_le⟩ := hr_exists
  have hdir_le : clarkeDirDeriv f xBar v ≤ (α : EReal) := by
    rw [clarkeDirDeriv_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds xBar hr)
      (Ioo_mem_nhdsGT (div_pos hr (by positivity : (0 : ℝ) < ‖v‖ + 1)))] with p ⟨hy, ht0, htlt⟩
    refine EReal.coe_le_coe_iff.2 (diff_div_le_of_ae_fderiv_le hN hr
      (hlip.mono (hball_sub.trans interior_subset)) hderiv_le hy ht0 ?_)
    have htv := (by nlinarith : p.2 * ‖v‖ ≤ p.2 * (‖v‖ + 1)).trans_lt
      (mul_lt_mul_of_pos_right htlt (by positivity))
    rwa [div_mul_cancel₀ _ (by positivity)] at htv
  exact (hv ξ₀ ▸ hgt).not_ge (EReal.coe_le_coe_iff.1 ((hξ₀ v).trans hdir_le))

/-- **Lebourg's mean-value theorem**: if $f : E \to \mathbb{R}$ is locally Lipschitz at every
point of the closed segment $[x, y]$ in a real normed space $E$, then there exist
$z \in \mathrm{openSegment}\,\mathbb{R}\,x\,y$ and $\xi \in \partial_C f(z)$ such that
$f(y) - f(x) = \xi(y - x)$. -/
theorem clarke_lebourg_meanValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E} (hf : ∀ z ∈ segment ℝ x y, IsLocallyLipschitzAt f z) :
    ∃ z ∈ openSegment ℝ x y, ∃ ξ ∈ clarkeSubdiff f z, f y - f x = ξ (y - x) := by
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨ξ, hξ⟩ := (hf x (left_mem_segment ℝ x x)).nonempty_clarkeSubdiff
    exact ⟨x, openSegment_same ℝ x ▸ Set.mem_singleton x, ξ, hξ, by simp⟩
  · exact exists_mem_openSegment_clarkeSubdiff_eq hxy hf

end ClarkeCalculusAndLebourg

/-! ### Ekeland's Principle, Moreau Envelopes, Limiting Calculus, and Epi-Convergence -/

section EkelandMoreauLimitingAndEpiStability

/-- **Ekeland's variational principle**: on a complete metric space `(M, d)`, for any proper,
lower semicontinuous, bounded-below functional $g : M \to \overline{\mathbb{R}}$, parameters
$\varepsilon > 0$ and $\lambda > 0$, and $x_0 \in M$ with
$g(x_0) \le \inf_M g + \varepsilon$, there exists $\bar{x} \in \mathrm{dom}(g)$ satisfying
$g(\bar{x}) \le g(x_0)$, $d(\bar{x}, x_0) \le \lambda$, and
$g(\bar{x}) - \frac{\varepsilon}{\lambda} d(x, \bar{x}) < g(x)$ for all $x \neq \bar{x}$. -/
theorem ekeland_variational_principle {M : Type*} [MetricSpace M] [CompleteSpace M]
    {g : M → EReal} (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hg_bdd : ∃ m : ℝ, ∀ x : M, (m : EReal) ≤ g x)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {x₀ : M} (hmin : g x₀ ≤ (⨅ z : M, g z) + (ε : EReal)) :
    ∃ xBar : M, xBar ∈ effDom g ∧ g xBar ≤ g x₀ ∧ dist xBar x₀ ≤ lam ∧
      ∀ x : M, x ≠ xBar → g xBar - (((ε / lam) * dist x xBar : ℝ) : EReal) < g x := by
  obtain ⟨m, hm⟩ := hg_bdd
  have hinf_bot : (⨅ z : M, g z) ≠ ⊥ :=
    ne_bot_of_gt ((EReal.coe_lt_coe_iff.2 (sub_one_lt m)).trans_le (le_iInf hm))
  have hinf_top : (⨅ z : M, g z) ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hg_prop.2
    exact ne_top_of_le_ne_top hz₀ (iInf_le g z₀)
  have hinf_coe : (((⨅ z : M, g z).toReal) : EReal) = ⨅ z : M, g z :=
    EReal.coe_toReal hinf_top hinf_bot
  have hx₀ : x₀ ∈ effDom g := by
    have hsum_top : (⨅ z : M, g z) + (ε : EReal) ≠ ⊤ := by
      rw [← hinf_coe, ← EReal.coe_add]; exact EReal.coe_ne_top _
    exact ne_top_of_le_ne_top hsum_top hmin
  obtain ⟨xBar, hxBar, hle, hstrict⟩ :=
    exists_ekeland_ereal hg_prop hg_lsc ⟨m, hm⟩ hx₀ (div_pos hε hlam)
  have hbar_coe : ((g xBar).toReal : EReal) = g xBar := EReal.coe_toReal hxBar (hg_prop.ne_bot _)
  have hx₀_coe : ((g x₀).toReal : EReal) = g x₀ := EReal.coe_toReal hx₀ (hg_prop.ne_bot _)
  have hdist : dist xBar x₀ ≤ lam := by
    have h1 : (g xBar).toReal + (ε / lam) * dist xBar x₀ ≤ (g x₀).toReal := by
      rwa [← hbar_coe, ← hx₀_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have h2 : (g x₀).toReal ≤ (⨅ z : M, g z).toReal + ε := by
      rwa [← hx₀_coe, ← hinf_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have h3 : (⨅ z : M, g z).toReal ≤ (g xBar).toReal := by
      have hi := iInf_le g xBar; rwa [← hinf_coe, ← hbar_coe, EReal.coe_le_coe_iff] at hi
    have hmul : (ε / lam) * dist xBar x₀ ≤ ε := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam] at hmul; nlinarith
  refine ⟨xBar, hxBar, (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))).trans hle,
    hdist, fun x hx_ne ↦ ?_⟩
  have hlt := hstrict x hx_ne
  rw [dist_comm] at hlt
  cases hgx : g x with
  | bot => exact False.elim (hg_prop.ne_bot x hgx)
  | top => rw [← hbar_coe, ← EReal.coe_sub]; exact EReal.coe_lt_top _
  | coe r =>
    rw [hgx, ← hbar_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
    rw [← hbar_coe, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    linarith

private lemma lt_highOrderProxThreshold_of_quadratic_minorant {H : Type*}
    [NormedAddCommGroup H] {g : H → EReal} {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (h2c : 2 * c * lam < 1) (hminor : ∀ y : H, ((-(c * (1 + ‖y‖ ^ 2)) : ℝ) : EReal) ≤ g y) :
    ENNReal.ofReal lam < highOrderProxThreshold g 2 := by
  let lam' : ℝ := lam + (1 - 2 * c * lam) / (2 * c + 1)
  have hlam_lt : lam < lam' := by
    dsimp only [lam']; linarith [div_pos (by linarith : 0 < 1 -
      2 * c * lam) (by linarith : 0 < 2 * c + 1)]
  have hlam'_pos : 0 < lam' := lt_trans hlam hlam_lt
  have h2c' : 2 * c * lam' < 1 := by
    dsimp only [lam']
    have hdiv : (2 * c) * ((1 - 2 * c * lam) / (2 * c + 1)) < 1 * (1 - 2 * c * lam) := by
      rw [← mul_div_assoc]; exact (div_lt_iff₀ (by linarith)).2 (by nlinarith)
    linarith
  let α : ℝ := (2 * lam')⁻¹ - c
  have hα : 0 < α := by
    dsimp only [α]
    rw [show (2 * lam')⁻¹ - c = (1 - 2 * c * lam') / (2 * lam') by field_simp]
    positivity
  have hbound : ((-c : ℝ) : EReal) ≤ highOrderMoreauEnv g 2 lam' 0 := by
    rw [highOrderMoreauEnv_eq_iInf]
    refine le_iInf fun y ↦ ?_
    rw [highOrderProxObj_apply, zero_sub, norm_neg, Real.rpow_two]
    refine le_trans ?_ (add_le_add (hminor y) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsplit : ‖y‖ ^ 2 / (2 * lam') = (c + α) * ‖y‖ ^ 2 := by
      dsimp only [α]; rw [div_eq_inv_mul]; ring
    nlinarith [mul_nonneg hα.le (sq_nonneg ‖y‖)]
  refine (ENNReal.ofReal_lt_ofReal_iff hlam'_pos).2 hlam_lt |>.trans_le ?_
  rw [highOrderProxThreshold_def]
  exact le_sSup ⟨lam', hlam'_pos, rfl, 0,
    (EReal.bot_lt_coe _).trans ((EReal.coe_lt_coe_iff.2 (sub_one_lt (-c))).trans_le hbound)⟩

/-- **Moreau--Yosida envelope monotonicity, pointwise convergence, and proximal Fr\'echet
subgradient**: for a proper l.s.c. quadratically minorized functional $g$ on a finite-dimensional
real Hilbert space $H$, the quadratic proximal set `highOrderProxOp g 2 lam x` is nonempty and
compact for $0 < \lambda < (2c)^{-1}$, `highOrderMoreauEnv g 2 lam x` increases to $g(x)$ as
$\lambda \downarrow 0$, and every $w \in \mathrm{highOrderProxOp}\;g\;2\;\lambda\;x$ satisfies
$\lambda^{-1}(x - w) \in \widehat{\partial} g(w)$. -/
theorem moreauEnvelope_monotone_prox_subdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → EReal}
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    {c : ℝ} (hc : 0 ≤ c) (hminor : ∀ y : H, ((-(c * (1 + ‖y‖ ^ 2)) : ℝ) : EReal) ≤ g y) :
    (∀ {lam : ℝ}, 0 < lam → 2 * c * lam < 1 → ∀ x : H,
      (highOrderProxOp g 2 lam x).Nonempty ∧ IsCompact (highOrderProxOp g 2 lam x)) ∧
    (∀ {lam₁ lam₂ : ℝ}, 0 < lam₁ → lam₁ ≤ lam₂ → ∀ x : H,
      highOrderMoreauEnv g 2 lam₂ x ≤ highOrderMoreauEnv g 2 lam₁ x ∧
        highOrderMoreauEnv g 2 lam₁ x ≤ g x) ∧
    (∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) → Tendsto lam atTop (𝓝 0) → ∀ x : H,
      Tendsto (fun k ↦ highOrderMoreauEnv g 2 (lam k) x) atTop (𝓝 (g x))) ∧
    (∀ {lam : ℝ}, 0 < lam → ∀ {x w : H}, w ∈ highOrderProxOp g 2 lam x →
      lam⁻¹ • innerSL ℝ (x - w) ∈ frechetSubdiff g w) := by
  have hpb : IsHighOrderProxBounded g 2 :=
    isHighOrderProxBounded_iff_exists_rpow_lower_bound one_lt_two |>.2
      ⟨c, hc, -c, fun y ↦
        (EReal.coe_eq_coe_iff.2
          (by rw [Real.rpow_two]; ring :
            -c - c * ‖y‖ ^ (2 : ℝ) = -(c * (1 + ‖y‖ ^ 2)))).trans_le (hminor y)⟩
  refine ⟨fun {lam} hlam h2c x ↦ ?_, fun {lam₁ lam₂} hlam₁ hle x ↦ ?_,
    fun {lam} hlam_pos hlam_lim x ↦ ?_, fun {lam} hlam {x w} hw ↦ ?_⟩
  · have hlt := lt_highOrderProxThreshold_of_quadratic_minorant hc hlam h2c hminor
    exact ⟨nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hlam hlt x,
      isCompact_highOrderProxOp hg_prop hg_lsc one_lt_two hlam hlt x⟩
  · exact ⟨highOrderMoreauEnv_antitone_gamma g zero_lt_two hlam₁ hle x,
      highOrderMoreauEnv_le_self g zero_lt_two x⟩
  · have hG := tendstoGamma_highOrderMoreauEnv hg_lsc one_lt_two hpb hlam_pos hlam_lim
    exact tendsto_of_le_liminf_of_limsup_le (hG.le_liminf tendsto_const_nhds)
      (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k ↦ highOrderMoreauEnv_le_self g zero_lt_two x))
  · simpa [sub_self,
      Real.rpow_zero] using mem_frechetSubdiff_of_mem_highOrderProxOp one_lt_two hlam hw

private lemma limitingSubdiff_sum_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g₁ : H → ℝ} {g₂ : H → EReal}
    {xBar : H} (hg₁ : IsLocallyLipschitzAt g₁ xBar) (hg₂_prop : IsProperPotential g₂)
    (hg₂_lsc : LowerSemicontinuous g₂) :
    limitingSubdiff (fun z ↦ (g₁ z : EReal) + g₂ z) xBar ⊆
      limitingSubdiff (fun z ↦ (g₁ z : EReal)) xBar + limitingSubdiff g₂ xBar := by
  rcases eq_or_ne (g₂ xBar) ⊤ with htop | htop
  · intro ξ hξ; exact False.elim ((mem_limitingSubdiff_iff.1 hξ).2.1 (by simp [htop]))
  · simpa only [add_comm] using limitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
      (hg₂_lsc.isLocallyLowerSemicontinuousAt (hg₂_prop.ne_bot xBar) htop) hg₁

/-- **Mordukhovich limiting subdifferential Lipschitz sum rule**: on a finite-dimensional real
normed space $E$, if $g_1 : E \to \mathbb{R}$ is locally Lipschitz at $\bar{x}$ and
$g_2 : E \to \overline{\mathbb{R}}$ is proper and lower semicontinuous, then
$\partial(g_1 + g_2)(\bar{x}) \subseteq \partial g_1(\bar{x}) + \partial g_2(\bar{x})$ and
$\partial_C g_1(\bar{x}) = \mathrm{conv}(\partial g_1(\bar{x}))$. -/
theorem limitingSubdiff_sum_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g₁ : E → ℝ} {g₂ : E → EReal} {xBar : E}
    (hg₁ : IsLocallyLipschitzAt g₁ xBar) (hg₂_prop : IsProperPotential g₂)
    (hg₂_lsc : LowerSemicontinuous g₂) :
    limitingSubdiff (fun z ↦ (g₁ z : EReal) + g₂ z) xBar ⊆
      limitingSubdiff (fun z ↦ (g₁ z : EReal)) xBar + limitingSubdiff g₂ xBar ∧
      clarkeSubdiff g₁ xBar = convexHull ℝ (limitingSubdiff (fun z ↦ (g₁ z : EReal)) xBar) := by
  refine ⟨?_, clarkeSubdiff_eq_convexHull_limitingSubdiff hg₁⟩
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : H ≃L[ℝ] E :=
    ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis.equiv
      (Module.finBasis ℝ E) (Equiv.refl _)).toContinuousLinearEquiv
  intro ξ hξ
  let x : H := e.symm xBar
  have hx : e x = xBar := e.apply_symm_apply xBar
  have hg₁_e : IsLocallyLipschitzAt (g₁ ∘ e) x := by
    obtain ⟨K, hK0, U, hU, hlip⟩ := hg₁
    refine ⟨K * ‖(e : H →L[ℝ] E)‖, by positivity, e ⁻¹' U, e.continuous.continuousAt (hx ▸ hU),
      fun y hy z hz ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply]
    refine (hlip (e y) hy (e z) hz).trans ?_
    rw [mul_assoc, ← map_sub]
    exact mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm _) hK0
  have hg₂_e_prop : IsProperPotential (g₂ ∘ e) :=
    ⟨fun y ↦ hg₂_prop.ne_bot (e y), let ⟨z₀, hz₀⟩ := hg₂_prop.2; ⟨e.symm z₀, by simpa using hz₀⟩⟩
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, heq⟩ := limitingSubdiff_sum_hilbert hg₁_e hg₂_e_prop
    (hg₂_lsc.comp e.continuous)
    ((mem_limitingSubdiff_comp_continuousLinearEquiv e (x := x)).2 (hx ▸ hξ))
  let η₁ : E →L[ℝ] ℝ := ζ₁.comp (e.symm : E →L[ℝ] H)
  let η₂ : E →L[ℝ] ℝ := ζ₂.comp (e.symm : E →L[ℝ] H)
  refine ⟨η₁, hx ▸ (mem_limitingSubdiff_comp_continuousLinearEquiv e).1
      ((by ext y; simp [η₁] : ζ₁ = η₁.comp (e : H →L[ℝ] E)) ▸ hζ₁),
    η₂, hx ▸ (mem_limitingSubdiff_comp_continuousLinearEquiv e).1
      ((by ext y; simp [η₂] : ζ₂ = η₂.comp (e : H →L[ℝ] E)) ▸ hζ₂), ?_⟩
  ext w; simpa [η₁, η₂] using DFunLike.congr_fun heq (e.symm w)

/-- **Rockafellar--Wets Theorem 7.33 (Argmin Stability under Epi-Convergence)**: if $g_k$
epi-converges (`TauCeti.TendstoGamma`) to $g_0$ on a topological space $X$, $\varepsilon_k \to 0$,
$x_k$ are $\varepsilon_k$-minimizers of $g_k$, and $x_{\varphi(j)} \to \bar{x}$ along a reindexing
$\varphi(j) \to \infty$, then $\bar{x} \in \mathrm{argmin} g_0$,
$\lim_{j \to \infty} g_{\varphi(j)}(x_{\varphi(j)}) = g_0(\bar{x})$, and
$\lim_{j \to \infty} \inf_X g_{\varphi(j)} = g_0(\bar{x}) = \inf_X g_0$. -/
theorem tendstoGamma_argmin_stability {X : Type*} [TopologicalSpace X]
    {g : ℕ → X → EReal} {g₀ : X → EReal} (hG : TauCeti.TendstoGamma g g₀)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {x : ℕ → X} (hx : ∀ k, g k (x k) ≤ (⨅ y : X, g k y) + (ε k : EReal))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {xBar : X}
    (hxBar : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xBar)) :
    IsMinOn g₀ Set.univ xBar ∧
      g₀ xBar = (⨅ y : X, g₀ y) ∧
      Tendsto (fun j ↦ g (φ j) (x (φ j))) atTop (𝓝 (g₀ xBar)) ∧
      Tendsto (fun j ↦ ⨅ y : X, g (φ j) y) atTop (𝓝 (g₀ xBar)) := by
  obtain ⟨hmin, hval⟩ := clusterPoint_epsMinimizer_isMinimizer hG hε hx hφ hxBar
  have hneg_ε : Tendsto (fun j ↦ ((-ε (φ j) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
    have h1 : Tendsto (fun j ↦ -ε (φ j)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hε.neg.comp hφ
    exact (continuous_coe_real_ereal.tendsto 0).comp h1
  have hadd_cont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (g₀ xBar, (0 : EReal)) :=
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
  have hlow_lim : Tendsto (fun j ↦ g (φ j) (x (φ j)) - (ε (φ j) : EReal))
      atTop (𝓝 (g₀ xBar)) := by
    simpa [Function.comp_def, sub_eq_add_neg, EReal.coe_neg] using
      hadd_cont.tendsto.comp (hval.prodMk_nhds hneg_ε)
  refine ⟨hmin, le_antisymm (le_iInf fun y ↦ hmin (Set.mem_univ y)) (iInf_le g₀ xBar), hval,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hval
      (fun j ↦ (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).2 (hx (φ j)))
      (fun j ↦ iInf_le (g (φ j)) (x (φ j)))⟩

end EkelandMoreauLimitingAndEpiStability

/-! ### Non-Degenerate Witnesses and Sharpness Counterexamples -/

section ClarkeRockafellarWitnesses

private theorem witness_clarkeSubdiff_max_zero :
    clarkeSubdiff (fun x : ℝ ↦ max x (-2 * x)) 0 =
      {ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Set.Icc (-2 : ℝ) 1} ∧
    (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff (fun x : ℝ ↦ max x (-2 * x)) 0 ∧
    ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff (fun x : ℝ ↦ max x (-2 * x)) 0 :=
  ⟨clarkeSubdiff_max_linear_zero, by rw [clarkeSubdiff_max_linear_zero]; simp; norm_num,
    by rw [clarkeSubdiff_max_linear_zero]; simp; norm_num⟩

private theorem witness_clarke_lebourg_meanValue_max :
    let f : ℝ → ℝ := fun x ↦ max x (-2 * x)
    (0 : ℝ) ∈ openSegment ℝ (-1 : ℝ) 1 ∧
      (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff f 0 ∧
      f 1 - f (-1) = ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ) (1 - (-1 : ℝ)) ∧
      ¬ DifferentiableAt ℝ f 0 := by
  dsimp only
  refine ⟨by rw [openSegment_eq_image]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    by rw [witness_clarkeSubdiff_max_zero.1]; simp; norm_num,
    by norm_num [max_eq_left, max_eq_right], fun hd ↦ ?_⟩
  have hsl := hd.hasDerivAt.tendsto_slope_zero
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hp : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hinv, .of_forall fun n ↦ ne_of_gt (by positivity)⟩
  have hm : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hinv.neg,
      .of_forall fun n ↦ neg_ne_zero.2 (ne_of_gt (by positivity))⟩
  have h1 : Tendsto (fun n : ℕ ↦
      (((n : ℝ) + 1)⁻¹)⁻¹ • (max (0 + ((n : ℝ) + 1)⁻¹) (-2 * (0 + ((n : ℝ) + 1)⁻¹)) -
        max 0 (-2 * 0))) atTop (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ ?_
    have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    simp only [zero_add, mul_zero, max_self, sub_zero, smul_eq_mul]
    rw [max_eq_left (by linarith)]
    field_simp [ht.ne']
  have h2 : Tendsto (fun n : ℕ ↦
      (-((n : ℝ) + 1)⁻¹)⁻¹ • (max (0 + -((n : ℝ) + 1)⁻¹) (-2 * (0 + -((n : ℝ) + 1)⁻¹)) -
        max 0 (-2 * 0))) atTop (𝓝 (-2)) := by
    refine (tendsto_const_nhds (x := (-2 : ℝ))).congr fun n ↦ ?_
    have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    simp only [zero_add, mul_zero, max_self, sub_zero, smul_eq_mul]
    rw [max_eq_right (by linarith)]
    field_simp [ht.ne']
  linarith [tendsto_nhds_unique (hsl.comp hp) h1, tendsto_nhds_unique (hsl.comp hm) h2]

private theorem witness_nonconvex_moreauEnvelope :
    let g : ℝ → EReal := fun x ↦ ((-|x| : ℝ) : EReal)
    (¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ -|x|)) ∧
      (∀ {lam : ℝ}, 0 < lam →
        highOrderMoreauEnv g 2 lam 0 = ((-lam / 2 : ℝ) : EReal) ∧
        lam ∈ highOrderProxOp g 2 lam 0 ∧ (-lam) ∈ highOrderProxOp g 2 lam 0) ∧
      Tendsto (fun k : ℕ ↦ highOrderMoreauEnv g 2 ((k : ℝ) + 1)⁻¹ 0) atTop (𝓝 (g 0)) := by
  dsimp only
  have hnotconv : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ -|x|) := by
    intro h
    have hmid := h.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at hmid
  have hval : ∀ {lam : ℝ}, 0 < lam →
      highOrderMoreauEnv (fun x : ℝ ↦ ((-|x| : ℝ) : EReal)) 2 lam 0 =
        ((-lam / 2 : ℝ) : EReal) := fun {lam} hlam ↦ by
    rw [highOrderMoreauEnv_eq_iInf]
    refine le_antisymm ((iInf_le _ lam).trans_eq ?_) (le_iInf fun w ↦ ?_)
    · rw [highOrderProxObj_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff, abs_of_pos hlam,
        zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hlam, Real.rpow_two]
      field_simp [hlam.ne']; ring
    · rw [highOrderProxObj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, zero_sub, norm_neg,
        Real.norm_eq_abs, Real.rpow_two, sq_abs]
      have hsq : 0 ≤ (|w| - lam) ^ 2 / (2 * lam) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : -|w| + w ^ 2 / (2 * lam) - (-lam / 2) = (|w| - lam) ^ 2 / (2 * lam) := by
        rw [← sq_abs w]; field_simp [hlam.ne']; ring
      linarith
  refine ⟨hnotconv, fun {lam} hlam ↦ ⟨hval hlam, ?_, ?_⟩, ?_⟩
  · simp only [mem_highOrderProxOp_iff, highOrderProxObj_apply, hval hlam, ne_eq,
      EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, abs_of_pos hlam, zero_sub, norm_neg, Real.norm_eq_abs,
      Real.rpow_two]
    field_simp [hlam.ne']; ring
  · simp only [mem_highOrderProxOp_iff, highOrderProxObj_apply, hval hlam, ne_eq,
      EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, abs_neg, abs_of_pos hlam, zero_sub, neg_neg, Real.norm_eq_abs,
      Real.rpow_two]
    field_simp [hlam.ne']; ring
  · have heq : (fun k : ℕ ↦ highOrderMoreauEnv (fun x : ℝ ↦ ((-|x| : ℝ) : EReal)) 2
        ((k : ℝ) + 1)⁻¹ 0) = fun k : ℕ ↦ ((-((k : ℝ) + 1)⁻¹ / 2 : ℝ) : EReal) :=
      funext fun k ↦ hval (by positivity)
    rw [heq]
    have hlim0 : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹ / 2) atTop (𝓝 0) := by
      simpa [one_div] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg).div_const 2
    simpa [Function.comp_def] using (continuous_coe_real_ereal.tendsto 0).comp hlim0

/-- Sharpness counterexample for local Lipschitzness in Clarke's subdifferential calculus:
the continuous odd square-root function $f(x) := -\sqrt{x}$ ($x \ge 0$), $\sqrt{-x}$ ($x < 0$)
is not locally Lipschitz at $0$ and has empty Clarke subdifferential
$\partial_C f(0) = \emptyset$. -/
theorem sharpness_clarkeSubdiff_empty_without_locallyLipschitz :
    ∃ f : ℝ → ℝ, Continuous f ∧ ¬ IsLocallyLipschitzAt f 0 ∧ clarkeSubdiff f 0 = ∅ := by
  let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then -Real.sqrt x else Real.sqrt (-x)
  -- Step 1: Verify continuity of the glued odd square-root function `f`.
  have hf_cont : Continuous f := by
    refine Continuous.if (fun x hx ↦ ?_) Real.continuous_sqrt.neg
      (Real.continuous_sqrt.comp continuous_neg)
    change x ∈ frontier (Set.Ici (0 : ℝ)) at hx
    rw [frontier_Ici] at hx
    rcases hx with rfl
    simp
  -- Step 2: Show `clarkeDirDeriv f 0 1 = ⊥` by bounding difference quotients below `-K`.
  have hdir_bot : clarkeDirDeriv f 0 1 = ⊥ := by
    refine (EReal.eq_bot_iff_forall_lt _).2 fun M ↦ ?_
    let K : ℝ := max (1 - M) 1
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := 1 / (8 * K ^ 2)
    have hδ_eq : δ = 1 / (8 * K ^ 2) := rfl
    have hδ : 0 < δ := by positivity
    rw [clarkeDirDeriv_def]
    refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt
      (EReal.coe_lt_coe_iff.2 (sub_one_lt M))
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds 0 (half_pos hδ))
      (Ioo_mem_nhdsGT (half_pos hδ))] with p ⟨hy, ht0, htδ⟩
    have hy_abs : |p.1| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hsqrt_le : ∀ {z : ℝ}, |z| < δ → K * Real.sqrt |z| < 1 / 2 := fun {z} hz ↦ by
      have hz' : |z| < 1 / (8 * K ^ 2) := hδ_eq ▸ hz
      have hsq : Real.sqrt |z| < 1 / (2 * K) := by
        rw [Real.sqrt_lt' (by positivity), one_div_pow, lt_div_iff₀ (by positivity)]
        rw [lt_div_iff₀ (by positivity)] at hz'
        nlinarith [abs_nonneg z]
      have hmul : K * Real.sqrt |z| < K * (1 / (2 * K)) := mul_lt_mul_of_pos_left hsq hK
      have hhalf : K * (1 / (2 * K)) = 1 / 2 := by field_simp [hK.ne']
      linarith
    have hbranch : ∀ {a b : ℝ}, 0 ≤ a → a < b → b < δ →
        (Real.sqrt b - Real.sqrt a) / (b - a) ≥ K := fun {a b} ha hab hb ↦ by
      have h1 : K * Real.sqrt a < 1 / 2 := by
        rw [← abs_of_nonneg ha]
        exact hsqrt_le (by rw [abs_of_nonneg ha]; exact hab.trans hb)
      have h2 : K * Real.sqrt b < 1 / 2 := by
        rw [← abs_of_nonneg (ha.trans hab.le)]
        exact hsqrt_le (by rw [abs_of_nonneg (ha.trans hab.le)]; exact hb)
      have hs_lt : K * (Real.sqrt b + Real.sqrt a) ≤ 1 := by linarith
      have hdiff : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (ha.trans hab.le)]
      rw [ge_iff_le, le_div_iff₀ (sub_pos.2 hab)]
      calc
        K * (b - a) = (K * (Real.sqrt b + Real.sqrt a)) * (Real.sqrt b - Real.sqrt a) := by
          rw [← hdiff]; ring
        _ ≤ 1 * (Real.sqrt b - Real.sqrt a) :=
          mul_le_mul_of_nonneg_right hs_lt (sub_nonneg.2 (Real.sqrt_le_sqrt hab.le))
        _ = Real.sqrt b - Real.sqrt a := one_mul _
    have hslope : (f (p.1 + p.2 • (1 : ℝ)) - f p.1) / p.2 ≤ -K := by
      simp only [smul_eq_mul, mul_one]
      have hy1 : -(δ / 2) < p.1 := (abs_lt.1 hy_abs).1
      have hy2 : p.1 < δ / 2 := (abs_lt.1 hy_abs).2
      rcases lt_or_ge p.1 0 with hy_lt | hy_nn
      · have hy_neg : ¬ (0 ≤ p.1) := not_le.2 hy_lt
        rcases lt_or_ge (p.1 + p.2) 0 with hyt_lt | hyt_ge
        · have hyt_neg : ¬ (0 ≤ p.1 + p.2) := not_le.2 hyt_lt
          simp only [f, hy_neg, hyt_neg, ↓reduceIte]
          have hb := hbranch (neg_nonneg.2 hyt_lt.le) (by linarith : -(p.1 +
            p.2) < -p.1) (by linarith)
          rw [show -p.1 - -(p.1 + p.2) = p.2 by ring, ge_iff_le, le_div_iff₀ ht0] at hb
          rw [div_le_iff₀ ht0]; linarith
        · simp only [f, hy_neg, hyt_ge, ↓reduceIte]
          have h1 : K * Real.sqrt (-p.1) < 1 / 2 := by
            rw [← abs_of_nonneg (by linarith : 0 ≤ -p.1)]
            exact hsqrt_le (by rw [abs_neg, abs_of_neg hy_lt]; linarith)
          have h2 : K * Real.sqrt (p.1 + p.2) < 1 / 2 := by
            rw [← abs_of_nonneg hyt_ge]
            exact hsqrt_le (by rw [abs_of_nonneg hyt_ge]; linarith)
          have hsum_le : K * (Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2)) ≤ 1 := by linarith
          have hsq : p.2 ≤ (Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2)) ^ 2 := by
            nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -p.1), Real.sq_sqrt hyt_ge,
              mul_nonneg (Real.sqrt_nonneg (-p.1)) (Real.sqrt_nonneg (p.1 + p.2))]
          have hK_le : K * p.2 ≤ Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2) := by
            calc
              K * p.2 ≤ K * (Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq hK.le
              _ = (K * (Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2))) *
                  (Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2)) := by ring
              _ ≤ 1 * (Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2)) :=
                mul_le_mul_of_nonneg_right hsum_le
                  (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              _ = Real.sqrt (-p.1) + Real.sqrt (p.1 + p.2) := one_mul _
          rw [div_le_iff₀ ht0]; linarith
      · simp only [f, hy_nn, (by linarith : 0 ≤ p.1 + p.2), ↓reduceIte]
        have hb := hbranch hy_nn (lt_add_of_pos_right p.1 ht0) (by linarith)
        rw [add_sub_cancel_left, ge_iff_le, le_div_iff₀ ht0] at hb
        rw [div_le_iff₀ ht0]; linarith
    exact EReal.coe_le_coe_iff.2 (hslope.trans (by linarith [le_max_left (1 - M) 1]))
  -- Step 3: Deduce `clarkeSubdiff f 0 = ∅` and hence `¬ IsLocallyLipschitzAt f 0`.
  have hemp : clarkeSubdiff f 0 = ∅ := eq_empty_of_forall_notMem fun ξ hξ ↦ by
    have h1 := hξ 1; rw [hdir_bot] at h1; exact EReal.coe_ne_bot _ (le_bot_iff.1 h1)
  exact ⟨f, hf_cont, fun hlip ↦ by obtain ⟨ξ, hξ⟩ := hlip.nonempty_clarkeSubdiff; simp [hemp] at hξ,
    hemp⟩

/-- Sharpness counterexample for the quadratic minorant condition in Moreau–Yosida theory:
for the proper continuous super-quadratically unbounded functional $g(x) := -x^4$,
$e_\lambda g(x) = -\infty$ and $P_\lambda g(x) = \emptyset$ for every $\lambda > 0$ and
$x \in \mathbb{R}$. -/
theorem sharpness_moreauEnvelope_without_quadratic_minorant :
    ∃ g : ℝ → EReal, IsProperPotential g ∧ LowerSemicontinuous g ∧
      ∀ {lam : ℝ}, 0 < lam → ∀ x : ℝ,
        highOrderMoreauEnv g 2 lam x = ⊥ ∧ highOrderProxOp g 2 lam x = ∅ := by
  let g : ℝ → EReal := fun x ↦ ((-(x ^ 4) : ℝ) : EReal)
  refine ⟨g, ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    continuous_coe_real_ereal.comp (continuous_id.pow 4).neg |>.lowerSemicontinuous, ?_⟩
  intro lam hlam x
  have hbot : highOrderMoreauEnv g 2 lam x = ⊥ := by
    rw [highOrderMoreauEnv_eq_iInf]
    refine (EReal.eq_bot_iff_forall_lt _).2 fun M ↦ ?_
    let n : ℕ := Nat.ceil (|x| + (2 * lam)⁻¹ + |M| + 4)
    have hn : |x| + (2 * lam)⁻¹ + |M| + 4 ≤ (n : ℝ) := Nat.le_ceil _
    have hinv_nn : 0 ≤ (2 * lam)⁻¹ := (inv_pos.2 (by positivity)).le
    have h4 : (4 : ℝ) ≤ n := by linarith [abs_nonneg x, abs_nonneg M]
    have hdiff : |(n : ℝ) - x| ≤ 2 * (n : ℝ) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith [abs_nonneg M])
    have hsq : ((n : ℝ) - x) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have h1 : ((n : ℝ) - x) ^ 2 = |(n : ℝ) - x| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg ((n : ℝ) - x)]
    have hdiv : ((n : ℝ) - x) ^ 2 / (2 * lam) ≤ (4 * (2 * lam)⁻¹) * (n : ℝ) ^ 2 := by
      rw [div_eq_mul_inv]; nlinarith
    have hprod : (|x| + (2 * lam)⁻¹ + |M| + 4) * 4 ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul hn h4 (by positivity) (by positivity)
    have hquad : 4 * (2 * lam)⁻¹ + |M| + 1 ≤ (n : ℝ) ^ 2 := by
      rw [sq]; linarith [abs_nonneg x, abs_nonneg M]
    have hn4 : (4 * (2 * lam)⁻¹ + |M| + 1) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have hp4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      rw [hp4]
      exact mul_le_mul_of_nonneg_right hquad (sq_nonneg (n : ℝ))
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hM_le : |M| ≤ |M| * (n : ℝ) ^ 2 := le_mul_of_one_le_right (abs_nonneg M) h1_le
    refine (iInf_le _ (n : ℝ)).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    have hsym : (x - (n : ℝ)) ^ 2 = ((n : ℝ) - x) ^ 2 := by ring
    rw [hsym]
    have hnegM : -|M| ≤ M := neg_abs_le M
    linarith
  exact ⟨hbot, eq_empty_of_forall_notMem fun _ hw ↦ hw.1 hbot⟩

end ClarkeRockafellarWitnesses

end PaperLib.Optimization.VariationalAnalysis
