module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSemigroup

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Strong $L^2$ Semigroup Continuity and Convexity

Under standard Lean axioms, semigroup continuity and Dirichlet-quotient monotonicity tools for
jump Hunt heat-kernel
families `IsJumpHuntHeatKernel`:

* Density of compactly supported Lipschitz functions with `tsupport g ⊆ D` inside $L^2(D)$ via
  compact exhaustion and `tentMollify`.
* Strong $L^2(D)$ continuity of $t \mapsto P_t^D f$ on $[0, \infty)$, convexity of
  $t \mapsto \int_D f(x)\,(P_t^D f)(x)\,\mathrm{d}x$, antitonicity of the Dirichlet quotient
  $t \mapsto t^{-1}\int_D f(x)\,(f(x) - (P_t^D f)(x))\,\mathrm{d}x$, and spectral regularization
  of $P_s^D f$.

## Main declarations

* `ProbabilityTheory.exists_lipschitz_hasCompactSupport_tsupport_subset_l2_sub_le`: $L^2(D)$
  approximation by compactly supported Lipschitz functions supported inside an open set $D$.
* `ProbabilityTheory.IsJumpHuntHeatKernel.tendsto_l2_subMarkovOp_zero`: strong $L^2(D)$ continuity
  at $t = 0^+$.
* `ProbabilityTheory.IsJumpHuntHeatKernel.continuousOn_integral_mul_subMarkovOp_left`: continuity
  of $t \mapsto \langle g, P_t^D f \rangle_{L^2(D)}$ on $[0, \infty)$.
* `ProbabilityTheory.IsJumpHuntHeatKernel.convexOn_integral_mul_subMarkovOp`: convexity of
  $t \mapsto \langle f, P_t^D f \rangle_{L^2(D)}$ on $[0, \infty)$.
* `ProbabilityTheory.IsJumpHuntHeatKernel.antitoneOn_dirichletQuotient`: monotonicity of the
  Dirichlet quotient on $(0, \infty)$.
* `ProbabilityTheory.IsJumpHuntHeatKernel.inv_mul_integral_mul_sub_subMarkovOp_self_le`: spectral
  regularization upper bound for the Dirichlet quotient of $P_s^D f$.

## Source correspondence

* Supports the pure-proof under standard Lean axioms of
  `ProbabilityTheory.chenKumagai_ballExit_scaleBound` in
  `PaperLib/Probability/JumpDirichletHeatKernel/WholeSpaceAronson.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Compactly Supported Lipschitz Density in $L^2(D)$ and Strong Continuity -/

section LipschitzDensityAndContinuity

/-- Every $f \in L^2(D)$ on an open set $D \subseteq \mathbb{R}^d$ can be approximated arbitrarily
closely in $L^2(D)$ by a compactly supported Lipschitz function whose closed support lies in $D$. -/
theorem exists_lipschitz_hasCompactSupport_tsupport_subset_l2_sub_le {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport g ∧ LipschitzWith K g ∧ tsupport g ⊆ D ∧
      ∫ x in D, (f x - g x) ^ 2 ≤ ε := by
  obtain ⟨U, hU, hU_union⟩ := exists_compactClosure_exhaustion hD
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (hU i).1
  have hU_bdd : ∀ i, Bornology.IsBounded (U i) := fun i ↦ (hU i).2.1
  have hU_step : ∀ i, closure (U i) ⊆ U (i + 1) := fun i ↦ (hU i).2.2.1
  have hU_sub : ∀ i, U i ⊆ D := fun i ↦ (hU i).2.2.2
  have hU_compact : ∀ i, IsCompact (closure (U i)) := fun i ↦
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hU_bdd i).closure
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun n ↦
    subset_closure.trans (hU_step n)
  have hf2_int : Integrable (fun x ↦ f x ^ 2) (volume.restrict D) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hexh_lim : Tendsto
      (fun i : ℕ ↦ ∫ x in D, (f x - (U i).indicator f x) ^ 2) atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∫ _ in D, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2) ?_ hf2_int ?_ ?_
    · intro i
      have hind : AEStronglyMeasurable ((U i).indicator f) (volume.restrict D) :=
        hf.aestronglyMeasurable.indicator (hU_open i).measurableSet
      exact (hf.aestronglyMeasurable.sub hind).pow 2
    · intro i
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ U i
      · simp [Set.indicator_of_mem hx, sq_nonneg]
      · simp [Set.indicator_of_notMem hx]
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hxD
      have hx_ex : ∃ i₀, x ∈ U i₀ := by
        rw [← hU_union, mem_iUnion] at hxD; exact hxD
      obtain ⟨i₀, hi₀⟩ := hx_ex
      refine tendsto_atTop_of_eventually_const (i₀ := i₀) fun i hi ↦ ?_
      have hxi : x ∈ U i := hU_mono hi hi₀
      simp [Set.indicator_of_mem hxi]
  have hε9 : 0 < ε / 9 := by positivity
  obtain ⟨i, hi_le⟩ : ∃ i, ∫ x in D, (f x - (U i).indicator f x) ^ 2 ≤ ε / 9 := by
    have hev := (tendsto_order.mp hexh_lim).2 (ε / 9) hε9
    rw [eventually_atTop] at hev
    obtain ⟨i, hi⟩ := hev
    exact ⟨i, (hi i le_rfl).le⟩
  by_cases hUi_empty : U i = ∅
  · refine ⟨0, 0, HasCompactSupport.zero, LipschitzWith.const 0, ?_, ?_⟩
    · rw [tsupport_zero]; exact empty_subset D
    · have hzero_ind : ∀ x, (U i).indicator f x = (0 : EuclideanSpace ℝ (Fin d) → ℝ) x := fun x ↦ by
        simp [hUi_empty]
      simp_rw [hzero_ind] at hi_le
      exact hi_le.trans (by linarith)
  have hUi_ne : (U i).Nonempty := Set.nonempty_iff_ne_empty.mpr hUi_empty
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := closure (U i)
  have hK₀_comp : IsCompact K₀ := hU_compact i
  have hK₀_ne : K₀.Nonempty := hUi_ne.mono subset_closure
  have hK₀_sub : K₀ ⊆ U (i + 1) := hU_step i
  -- Find a uniform positive margin `r > 0` so `closedBall y (2 * r) ⊆ U (i + 1)` for all `y ∈ K₀`.
  obtain ⟨r, hr_pos, hr_ball⟩ :
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K₀, Metric.closedBall y (2 * r) ⊆ U (i + 1) := by
    have hcov : ∀ y ∈ K₀, ∃ ry : ℝ, 0 < ry ∧ Metric.ball y (4 * ry) ⊆ U (i + 1) := by
      intro y hy
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hU_open (i + 1)) y (hK₀_sub hy)
      refine ⟨δ / 4, by positivity, ?_⟩
      simpa [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hδ_sub
    choose ry hry_pos hry_sub using fun y : K₀ ↦ hcov y.1 y.2
    have hopen_cov : K₀ ⊆ ⋃ y : K₀, Metric.ball y.1 (ry y) := fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hry_pos ⟨y, hy⟩)⟩
    obtain ⟨s, hs_cov⟩ := hK₀_comp.elim_finite_subcover
      (fun y : K₀ ↦ Metric.ball y.1 (ry y)) (fun _ ↦ Metric.isOpen_ball) hopen_cov
    have hs_ne : s.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hK₀_ne
      have hy₀_mem := hs_cov hy₀
      simp only [mem_iUnion] at hy₀_mem
      obtain ⟨j, hj, _⟩ := hy₀_mem
      exact ⟨j, hj⟩
    let r : ℝ := s.inf' hs_ne ry
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun j _ ↦ hry_pos j
    refine ⟨r, hr_pos, fun y hy z hz ↦ ?_⟩
    have hy_mem := hs_cov hy
    simp only [mem_iUnion] at hy_mem
    obtain ⟨j, hj, hyj⟩ := hy_mem
    have hr_le : r ≤ ry j := Finset.inf'_le ry hj
    apply hry_sub j
    rw [Metric.mem_ball] at hyj ⊢
    rw [Metric.mem_closedBall] at hz
    have htri := dist_triangle z y j.1
    linarith
  -- Approximate `f₁ = (U i).indicator f` in $L^2(\mathbb{R}^d)$ by a compactly supported
  -- continuous function `h`.
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := (U i).indicator f
  have hf₁_memLp : MemLp f₁ 2 volume := by
    have h1 : MemLp f₁ 2 (volume.restrict D) :=
      hf.indicator (hU_open i).measurableSet.nullMeasurableSet
    have h2 : f₁ = D.indicator f₁ := by
      ext x
      by_cases hx : x ∈ D
      · simp [Set.indicator_of_mem hx]
      · have hnotU : x ∉ U i := fun h ↦ hx (hU_sub i h)
        simp [f₁, Set.indicator_of_notMem hx, Set.indicator_of_notMem hnotU]
    rw [h2]
    exact (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr h1
  have hf₁_ofReal : MemLp f₁ (ENNReal.ofReal 2) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hf₁_memLp
  obtain ⟨h, _, hh_l2, hh_cont, hh_memLp⟩ :=
    hf₁_ofReal.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hε9
  -- Multiply `h` by a continuous cutoff `φ` equal to `1` on `K₀` and `0` when `infDist ≥ r`.
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    max 0 (min 1 (1 - r⁻¹ * Metric.infDist x K₀))
  have hφ_cont : Continuous φ :=
    continuous_const.max
      (continuous_const.min
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K₀))))
  have hφ_nn : ∀ x, 0 ≤ φ x := fun _ ↦ le_max_left _ _
  have hφ_le_one : ∀ x, φ x ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
  have hφ_eq_one : ∀ x ∈ K₀, φ x = 1 := fun x hx ↦ by
    simp [φ, Metric.infDist_zero_of_mem hx]
  have hφ_eq_zero : ∀ x, r ≤ Metric.infDist x K₀ → φ x = 0 := fun x hx ↦ by
    have hle : 1 - r⁻¹ * Metric.infDist x K₀ ≤ 0 := by
      have h1 : 1 ≤ r⁻¹ * Metric.infDist x K₀ := by
        rw [← inv_mul_cancel₀ hr_pos.ne']
        exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr_pos.le)
      linarith
    have hmin : min 1 (1 - r⁻¹ * Metric.infDist x K₀) ≤ 0 := (min_le_right _ _).trans hle
    exact max_eq_left hmin
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x * h x
  have hf₂_cont : Continuous f₂ := hφ_cont.mul hh_cont
  -- Show `K₂ = {x | infDist x K₀ ≤ (3 / 2) * r}` is compact and contained in `U (i + 1) ⊆ D`.
  let K₂ : Set (EuclideanSpace ℝ (Fin d)) := {x | Metric.infDist x K₀ ≤ (3 / 2 : ℝ) * r}
  have hK₂_closed : IsClosed K₂ := isClosed_le (Metric.continuous_infDist_pt K₀) continuous_const
  have hK₂_sub_U : K₂ ⊆ U (i + 1) := by
    intro x hx
    obtain ⟨y, hyK₀, hdist⟩ := hK₀_comp.exists_infDist_eq_dist hK₀_ne x
    have hxy : x ∈ Metric.closedBall y (2 * r) := by
      rw [Metric.mem_closedBall, ← hdist]
      exact hx.trans (by linarith)
    exact hr_ball y hyK₀ hxy
  have hK₂_bdd : Bornology.IsBounded K₂ :=
    (hU_compact (i + 1)).isBounded.subset (hK₂_sub_U.trans subset_closure)
  have hK₂_comp : IsCompact K₂ := Metric.isCompact_of_isClosed_isBounded hK₂_closed hK₂_bdd
  have hf₂_zero_out : ∀ x, r ≤ Metric.infDist x K₀ → f₂ x = 0 := fun x hx ↦ by
    simp [f₂, hφ_eq_zero x hx]
  have hf₂_supp : HasCompactSupport f₂ := by
    refine HasCompactSupport.of_support_subset_isCompact hK₂_comp fun x hx ↦ ?_
    by_contra hxK₂
    have hgt : (3 / 2 : ℝ) * r < Metric.infDist x K₀ := not_le.mp hxK₂
    exact hx (hf₂_zero_out x (by linarith))
  have hf₂_int : Integrable f₂ volume := hf₂_cont.integrable_of_hasCompactSupport hf₂_supp
  have hf₂_bdd : ∃ M, ∀ x, |f₂ x| ≤ M := by
    obtain ⟨M, hM⟩ := hf₂_supp.exists_bound_of_continuous hf₂_cont
    exact ⟨M, fun x ↦ by simpa only [Real.norm_eq_abs] using hM x⟩
  have hf₁₂_l2 : ∫ x in D, (f₁ x - f₂ x) ^ 2 ≤ ε / 9 := by
    have hh_memLp2 : MemLp h 2 volume := by
      simpa only [ENNReal.ofReal_ofNat] using hh_memLp
    have hdiff_int : Integrable (fun x ↦ (f₁ x - h x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hf₁_memLp.sub hh_memLp2).aestronglyMeasurable).mp
        (hf₁_memLp.sub hh_memLp2)
    have hf₂_memLp : MemLp f₂ 2 volume := hf₂_cont.memLp_of_hasCompactSupport hf₂_supp
    have hdiff₂_int : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hf₁_memLp.sub hf₂_memLp).aestronglyMeasurable).mp
        (hf₁_memLp.sub hf₂_memLp)
    have hpt : ∀ x, (f₁ x - f₂ x) ^ 2 ≤ (f₁ x - h x) ^ 2 := by
      intro x
      by_cases hxK₀ : x ∈ K₀
      · simp [f₂, hφ_eq_one x hxK₀]
      · have hxUi : x ∉ U i := fun h ↦ hxK₀ (subset_closure h)
        simp only [f₁, f₂, Set.indicator_of_notMem hxUi, zero_sub, neg_sq]
        have hφ2 : φ x ^ 2 ≤ 1 := by
          nlinarith [hφ_nn x, hφ_le_one x]
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right hφ2 (sq_nonneg (h x))).trans_eq (one_mul _)
    calc ∫ x in D, (f₁ x - f₂ x) ^ 2
        ≤ ∫ x, (f₁ x - f₂ x) ^ 2 :=
          setIntegral_le_integral hdiff₂_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ ∫ x, (f₁ x - h x) ^ 2 := integral_mono hdiff₂_int hdiff_int hpt
      _ = ∫ x, ‖f₁ x - h x‖ ^ (2 : ℝ) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      _ ≤ ε / 9 := hh_l2
  -- Mollify `f₂` at a small radius `ρ ≤ r / 4` using uniform continuity of `f₂`.
  let M₂ : ℝ := (volume K₂).toReal + 1
  have hM₂_pos : 0 < M₂ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let η : ℝ := Real.sqrt (ε / (9 * M₂))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hf₂_uc : UniformContinuous f₂ := hf₂_supp.uniformContinuous_of_continuous hf₂_cont
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hf₂_uc η hη_pos
  let ρ : ℝ := min (r / 4) (δ / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le_r4 : ρ ≤ r / 4 := min_le_left _ _
  have hρ_lt_δ : ρ < δ := (min_le_right _ _).trans_lt (by linarith)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := tentMollify d ρ f₂
  obtain ⟨K, hK_lip⟩ := exists_lipschitzWith_tentMollify hρ_pos hf₂_int
  have hg_zero_out : ∀ x, x ∉ K₂ → g x = 0 := by
    intro x hxK₂
    have hgt : (3 / 2 : ℝ) * r < Metric.infDist x K₀ := not_le.mp hxK₂
    refine tentMollify_eq_zero_of_vanish_closedBall hρ_pos.le fun y hy ↦ ?_
    rw [Metric.mem_closedBall] at hy
    have htri : Metric.infDist x K₀ ≤ Metric.infDist y K₀ + dist x y :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at hy
    exact hf₂_zero_out y (by linarith)
  have hg_tsupp_sub_K₂ : tsupport g ⊆ K₂ := by
    refine closure_minimal (fun x hx ↦ ?_) hK₂_closed
    by_contra hxK₂
    exact hx (hg_zero_out x hxK₂)
  have hg_supp : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hK₂_comp (isClosed_tsupport g) hg_tsupp_sub_K₂
  have hg_tsupp_D : tsupport g ⊆ D := hg_tsupp_sub_K₂.trans (hK₂_sub_U.trans (hU_sub (i + 1)))
  have hosc : ∀ x z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ 1 → |f₂ (x - ρ • z) - f₂ x| ≤ η := by
    intro x z hz
    have hdist : dist (x - ρ • z) x < δ := by
      rw [dist_eq_norm, show x - ρ • z - x = -(ρ • z) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hρ_pos.le]
      calc ρ * ‖z‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hz hρ_pos.le
        _ = ρ := mul_one _
        _ < δ := hρ_lt_δ
    exact (hδ_uc hdist).le
  have hg_diff_le : ∀ x, |g x - f₂ x| ≤ η := fun x ↦
    abs_tentMollify_sub_le hf₂_cont hf₂_bdd hosc x
  have hf₂g_l2 : ∫ x in D, (f₂ x - g x) ^ 2 ≤ ε / 9 := by
    have hf₂_memLp : MemLp f₂ 2 volume := hf₂_cont.memLp_of_hasCompactSupport hf₂_supp
    have hg_memLp : MemLp g 2 volume := hK_lip.continuous.memLp_of_hasCompactSupport hg_supp
    have hdiff_int : Integrable (fun x ↦ (f₂ x - g x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq (hf₂_memLp.sub hg_memLp).aestronglyMeasurable).mp
        (hf₂_memLp.sub hg_memLp)
    have hbound_int : Integrable (K₂.indicator (fun _ ↦ η ^ 2)) volume :=
      (integrableOn_const (hs := hK₂_comp.measure_lt_top.ne)).integrable_indicator
        hK₂_closed.measurableSet
    have hpt : ∀ x, (f₂ x - g x) ^ 2 ≤ K₂.indicator (fun _ ↦ η ^ 2) x := by
      intro x
      by_cases hx : x ∈ K₂
      · rw [Set.indicator_of_mem hx, ← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_diff_le x) 2
      · rw [Set.indicator_of_notMem hx, hg_zero_out x hx]
        have hgt : (3 / 2 : ℝ) * r < Metric.infDist x K₀ := not_le.mp hx
        rw [hf₂_zero_out x (by linarith)]
        norm_num
    calc ∫ x in D, (f₂ x - g x) ^ 2
        ≤ ∫ x, (f₂ x - g x) ^ 2 :=
          setIntegral_le_integral hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ ∫ x, K₂.indicator (fun _ ↦ η ^ 2) x := integral_mono hdiff_int hbound_int hpt
      _ = η ^ 2 * (volume K₂).toReal := by
          rw [integral_indicator hK₂_closed.measurableSet, setIntegral_const, smul_eq_mul,
            Measure.real_def, mul_comm]
      _ ≤ η ^ 2 * M₂ :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg η)
      _ = ε / 9 := by
          dsimp only [η]
          rw [Real.sq_sqrt (by positivity)]
          field_simp
  -- Combine the three $L^2$ bounds via $(a + b + c)^2 \le 3 a^2 + 3 b^2 + 3 c^2$.
  refine ⟨K, g, hg_supp, hK_lip, hg_tsupp_D, ?_⟩
  have hf₁_res : MemLp f₁ 2 (volume.restrict D) := hf₁_memLp.restrict D
  have hf₂_res : MemLp f₂ 2 (volume.restrict D) :=
    (hf₂_cont.memLp_of_hasCompactSupport hf₂_supp : MemLp f₂ 2 volume).restrict D
  have hg_res : MemLp g 2 (volume.restrict D) :=
    (hK_lip.continuous.memLp_of_hasCompactSupport hg_supp : MemLp g 2 volume).restrict D
  have hi1 : IntegrableOn (fun x ↦ (f x - f₁ x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq (hf.sub hf₁_res).aestronglyMeasurable).mp (hf.sub hf₁_res)
  have hi2 : IntegrableOn (fun x ↦ (f₁ x - f₂ x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq (hf₁_res.sub hf₂_res).aestronglyMeasurable).mp
      (hf₁_res.sub hf₂_res)
  have hi3 : IntegrableOn (fun x ↦ (f₂ x - g x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq (hf₂_res.sub hg_res).aestronglyMeasurable).mp (hf₂_res.sub hg_res)
  have hi_tot : IntegrableOn (fun x ↦ (f x - g x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq (hf.sub hg_res).aestronglyMeasurable).mp (hf.sub hg_res)
  have hle_sum : ∫ x in D, (f x - g x) ^ 2 ≤
      3 * (∫ x in D, (f x - f₁ x) ^ 2) +
      3 * (∫ x in D, (f₁ x - f₂ x) ^ 2) +
      3 * (∫ x in D, (f₂ x - g x) ^ 2) := by
    have h12 : IntegrableOn
        (fun x ↦ 3 * (f x - f₁ x) ^ 2 + 3 * (f₁ x - f₂ x) ^ 2) D volume :=
      (hi1.const_mul 3).add (hi2.const_mul 3)
    have hsum_int : IntegrableOn
        (fun x ↦ 3 * (f x - f₁ x) ^ 2 + 3 * (f₁ x - f₂ x) ^ 2 + 3 * (f₂ x - g x) ^ 2) D volume :=
      h12.add (hi3.const_mul 3)
    have hpt : ∀ x, (f x - g x) ^ 2 ≤
        3 * (f x - f₁ x) ^ 2 + 3 * (f₁ x - f₂ x) ^ 2 + 3 * (f₂ x - g x) ^ 2 := fun x ↦ by
      have hdecomp : f x - g x = (f x - f₁ x) + (f₁ x - f₂ x) + (f₂ x - g x) := by ring
      rw [hdecomp]
      nlinarith [sq_nonneg ((f x - f₁ x) - (f₁ x - f₂ x)),
        sq_nonneg ((f₁ x - f₂ x) - (f₂ x - g x)),
        sq_nonneg ((f x - f₁ x) - (f₂ x - g x))]
    calc ∫ x in D, (f x - g x) ^ 2
        ≤ ∫ x in D, (3 * (f x - f₁ x) ^ 2 + 3 * (f₁ x - f₂ x) ^ 2 + 3 * (f₂ x - g x) ^ 2) :=
          integral_mono hi_tot hsum_int hpt
      _ = 3 * (∫ x in D, (f x - f₁ x) ^ 2) + 3 * (∫ x in D, (f₁ x - f₂ x) ^ 2) +
          3 * (∫ x in D, (f₂ x - g x) ^ 2) := by
          rw [integral_add h12 (hi3.const_mul 3),
            integral_add (hi1.const_mul 3) (hi2.const_mul 3),
            integral_const_mul, integral_const_mul, integral_const_mul]
  linarith

end LipschitzDensityAndContinuity

end ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory.IsJumpHuntHeatKernel

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Strong $L^2(D)$ right-continuity at $t = 0$ for the killed semigroup $P_t^D$. -/
theorem tendsto_l2_subMarkovOp_zero (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    Tendsto (fun t : ℝ ↦ ∫ x in D, (subMarkovOp D (pD D) t f volume x - f x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  -- First treat compactly supported Lipschitz functions `g` with `tsupport g ⊆ D`.
  have hlip_case : ∀ {K : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport g → LipschitzWith K g → tsupport g ⊆ D →
      Tendsto (fun t : ℝ ↦ ∫ x in D, (subMarkovOp D (pD D) t g volume x - g x) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    intro K g hg_supp hg_lip hg_D
    have hg_memLp : MemLp g 2 (volume.restrict D) :=
      (hg_lip.continuous.memLp_of_hasCompactSupport hg_supp : MemLp g 2 volume).restrict D
    have hq_lim := hsys.tendsto_dirichletForm hD hg_supp hg_supp hg_lip hg_lip hg_D hg_D
    have hprod_lim : Tendsto
        (fun t : ℝ ↦ 2 * (t * (t⁻¹ * ∫ x in D, g x * (g x - ∫ y in D, pD D t x y * g y))))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hid_lim : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_mul, mul_zero] using (hid_lim.mul hq_lim).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_ hprod_lim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    obtain ⟨hPg_memLp, hPg_l2⟩ := memLp_two_subMarkovOp_and_le hpD t hg_memLp
    have hPg_sq : IntegrableOn (fun x ↦ subMarkovOp D (pD D) t g volume x ^ 2) D volume :=
      (memLp_two_iff_integrable_sq hPg_memLp.aestronglyMeasurable).mp hPg_memLp
    have hg_sq : IntegrableOn (fun x ↦ g x ^ 2) D volume :=
      (memLp_two_iff_integrable_sq hg_memLp.aestronglyMeasurable).mp hg_memLp
    have hmul_int : IntegrableOn (fun x ↦ g x * subMarkovOp D (pD D) t g volume x) D volume :=
      hg_memLp.integrable_mul hPg_memLp
    have hexpand : ∫ x in D, (subMarkovOp D (pD D) t g volume x - g x) ^ 2 =
        (∫ x in D, subMarkovOp D (pD D) t g volume x ^ 2) -
        2 * (∫ x in D, g x * subMarkovOp D (pD D) t g volume x) +
        (∫ x in D, g x ^ 2) := by
      have h12 : IntegrableOn
          (fun x ↦ subMarkovOp D (pD D) t g volume x ^ 2 -
            2 * (g x * subMarkovOp D (pD D) t g volume x)) D volume :=
        hPg_sq.sub (hmul_int.const_mul 2)
      have heq : ∀ x, (subMarkovOp D (pD D) t g volume x - g x) ^ 2 =
          subMarkovOp D (pD D) t g volume x ^ 2 -
            2 * (g x * subMarkovOp D (pD D) t g volume x) + g x ^ 2 := fun _ ↦ by ring
      simp_rw [heq]
      rw [integral_add h12 hg_sq, integral_sub hPg_sq (hmul_int.const_mul 2), integral_const_mul]
    have hdiff_eq : ∫ x in D, g x * (g x - ∫ y in D, pD D t x y * g y) =
        (∫ x in D, g x ^ 2) - ∫ x in D, g x * subMarkovOp D (pD D) t g volume x := by
      have h1 : ∀ x, g x * (g x - ∫ y in D, pD D t x y * g y) =
          g x ^ 2 - g x * subMarkovOp D (pD D) t g volume x := fun x ↦ by
        rw [subMarkovOp_of_pos D (pD D) ht g volume x]; ring
      simp_rw [h1]
      exact integral_sub hg_sq hmul_int
    rw [mul_inv_cancel_left₀ ht.ne', hdiff_eq, hexpand]
    linarith
  -- General $f \in L^2(D)$ by $\varepsilon / 3$ density.
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, g, hg_supp, hg_lip, hg_D, hfg_l2⟩ :=
    exists_lipschitz_hasCompactSupport_tsupport_subset_l2_sub_le hD hf (by positivity : 0 < ε / 9)
  have hg_memLp : MemLp g 2 (volume.restrict D) :=
    (hg_lip.continuous.memLp_of_hasCompactSupport hg_supp : MemLp g 2 volume).restrict D
  have hglim := (Metric.tendsto_nhds.mp (hlip_case hg_supp hg_lip hg_D)) (ε / 9) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hglim] with t (ht : 0 < t) hgt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hgt ⊢
  obtain ⟨hPf_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD t hf
  obtain ⟨hPg_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD t hg_memLp
  obtain ⟨_, hPfg_l2⟩ := memLp_two_subMarkovOp_and_le hpD t (hf.sub hg_memLp)
  have hPsub : ∀ x, subMarkovOp D (pD D) t f volume x - subMarkovOp D (pD D) t g volume x =
      subMarkovOp D (pD D) t (f - g) volume x := fun x ↦
    (subMarkovOp_sub t x (fun ht' ↦ hpD.integrableOn_mul_of_memLp_two ht' x hf)
      (fun ht' ↦ hpD.integrableOn_mul_of_memLp_two ht' x hg_memLp)).symm
  have hi1 : IntegrableOn (fun x ↦ (subMarkovOp D (pD D) t (f - g) volume x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq
      (memLp_two_subMarkovOp_and_le hpD t (hf.sub hg_memLp)).1.aestronglyMeasurable).mp
      (memLp_two_subMarkovOp_and_le hpD t (hf.sub hg_memLp)).1
  have hi2 : IntegrableOn (fun x ↦ (subMarkovOp D (pD D) t g volume x - g x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq (hPg_memLp.sub hg_memLp).aestronglyMeasurable).mp
      (hPg_memLp.sub hg_memLp)
  have hi3 : IntegrableOn (fun x ↦ (f x - g x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq (hf.sub hg_memLp).aestronglyMeasurable).mp (hf.sub hg_memLp)
  have hi_tot : IntegrableOn (fun x ↦ (subMarkovOp D (pD D) t f volume x - f x) ^ 2) D volume :=
    (memLp_two_iff_integrable_sq (hPf_memLp.sub hf).aestronglyMeasurable).mp (hPf_memLp.sub hf)
  have hle : ∫ x in D, (subMarkovOp D (pD D) t f volume x - f x) ^ 2 ≤
      3 * (∫ x in D, (subMarkovOp D (pD D) t (f - g) volume x) ^ 2) +
      3 * (∫ x in D, (subMarkovOp D (pD D) t g volume x - g x) ^ 2) +
      3 * (∫ x in D, (f x - g x) ^ 2) := by
    have h12 : IntegrableOn
        (fun x ↦ 3 * (subMarkovOp D (pD D) t (f - g) volume x) ^ 2 +
          3 * (subMarkovOp D (pD D) t g volume x - g x) ^ 2) D volume :=
      (hi1.const_mul 3).add (hi2.const_mul 3)
    have hsum_int : IntegrableOn
        (fun x ↦ 3 * (subMarkovOp D (pD D) t (f - g) volume x) ^ 2 +
          3 * (subMarkovOp D (pD D) t g volume x - g x) ^ 2 + 3 * (f x - g x) ^ 2) D volume :=
      h12.add (hi3.const_mul 3)
    have hpt : ∀ x, (subMarkovOp D (pD D) t f volume x - f x) ^ 2 ≤
        3 * (subMarkovOp D (pD D) t (f - g) volume x) ^ 2 +
        3 * (subMarkovOp D (pD D) t g volume x - g x) ^ 2 +
        3 * (f x - g x) ^ 2 := fun x ↦ by
      have hdecomp : subMarkovOp D (pD D) t f volume x - f x =
          subMarkovOp D (pD D) t (f - g) volume x +
            (subMarkovOp D (pD D) t g volume x - g x) + (-(f x - g x)) := by
        rw [← hPsub x]; ring
      rw [hdecomp]
      nlinarith [sq_nonneg (subMarkovOp D (pD D) t (f - g) volume x -
          (subMarkovOp D (pD D) t g volume x - g x)),
        sq_nonneg ((subMarkovOp D (pD D) t g volume x - g x) - (-(f x - g x))),
        sq_nonneg (subMarkovOp D (pD D) t (f - g) volume x - (-(f x - g x)))]
    calc ∫ x in D, (subMarkovOp D (pD D) t f volume x - f x) ^ 2
        ≤ ∫ x in D, (3 * (subMarkovOp D (pD D) t (f - g) volume x) ^ 2 +
            3 * (subMarkovOp D (pD D) t g volume x - g x) ^ 2 + 3 * (f x - g x) ^ 2) :=
          integral_mono hi_tot hsum_int hpt
      _ = 3 * (∫ x in D, (subMarkovOp D (pD D) t (f - g) volume x) ^ 2) +
          3 * (∫ x in D, (subMarkovOp D (pD D) t g volume x - g x) ^ 2) +
          3 * (∫ x in D, (f x - g x) ^ 2) := by
          rw [integral_add h12 (hi3.const_mul 3),
            integral_add (hi1.const_mul 3) (hi2.const_mul 3),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hPfg_le : ∫ x in D, (subMarkovOp D (pD D) t (f - g) volume x) ^ 2 ≤ ε / 9 :=
    hPfg_l2.trans (by simpa only [Pi.sub_apply] using hfg_l2)
  linarith

/-- Strong $L^2(D)$ continuity of $t \mapsto \int_D g(x)\,(P_t^D f)(x)\,\mathrm{d}x$ on
$[0, \infty)$ for all $f, g \in L^2(D)$. -/
theorem continuousOn_integral_mul_subMarkovOp_left (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D)) :
    ContinuousOn (fun t : ℝ ↦ ∫ x in D, g x * subMarkovOp D (pD D) t f volume x) (Ici 0) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  -- Show $L^2$ distance between $P_s^D f$ and $P_t^D f$ is bounded by $\|P_{|s - t|}^D f - f\|_2$.
  have hdiff_l2 : ∀ s ≥ 0, ∀ t ≥ 0,
      ∫ x in D, (subMarkovOp D (pD D) s f volume x - subMarkovOp D (pD D) t f volume x) ^ 2 ≤
        ∫ x in D, (subMarkovOp D (pD D) |s - t| f volume x - f x) ^ 2 := by
    have hordered : ∀ a ≥ 0, ∀ b ≥ 0, a ≤ b →
        ∫ x in D, (subMarkovOp D (pD D) b f volume x - subMarkovOp D (pD D) a f volume x) ^ 2 ≤
          ∫ x in D, (subMarkovOp D (pD D) (b - a) f volume x - f x) ^ 2 := by
      intro a ha b _ hab
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [sub_zero]
        refine le_of_eq (setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_)
        rw [subMarkovOp_zero, Set.indicator_of_mem hx]
      rcases hab.eq_or_lt with rfl | hab_lt
      · simp only [sub_self, zero_pow two_ne_zero, integral_zero]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      have hdt_pos : 0 < b - a := sub_pos.mpr hab_lt
      obtain ⟨hPdt_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD (b - a) hf
      have hdiff_memLp : MemLp (fun x ↦ subMarkovOp D (pD D) (b - a) f volume x - f x) 2
          (volume.restrict D) := hPdt_memLp.sub hf
      obtain ⟨_, hcontr⟩ := memLp_two_subMarkovOp_and_le hpD a hdiff_memLp
      have heq : ∀ x, subMarkovOp D (pD D) b f volume x - subMarkovOp D (pD D) a f volume x =
          subMarkovOp D (pD D) a (fun y ↦ subMarkovOp D (pD D) (b - a) f volume y - f y)
            volume x := fun x ↦ by
        have hadd := subMarkovOp_add_time hpD ha_pos hdt_pos hf x
        rw [show a + (b - a) = b by ring] at hadd
        rw [hadd,
          subMarkovOp_sub a x (fun ha' ↦ hpD.integrableOn_mul_of_memLp_two ha' x hPdt_memLp)
            (fun ha' ↦ hpD.integrableOn_mul_of_memLp_two ha' x hf)]
      simp_rw [heq]
      exact hcontr
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      have hsymm : ∀ x,
          (subMarkovOp D (pD D) s f volume x - subMarkovOp D (pD D) t f volume x) ^ 2 =
          (subMarkovOp D (pD D) t f volume x - subMarkovOp D (pD D) s f volume x) ^ 2 :=
        fun x ↦ by ring
      simp_rw [hsymm]
      exact hordered s hs t ht hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hordered t ht s hs hts
  -- Apply Cauchy–Schwarz on `D`.
  intro t₀ (ht₀ : 0 ≤ t₀)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let G2 : ℝ := ∫ x in D, g x ^ 2
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun _ ↦ sq_nonneg _
  let δ_l2 : ℝ := ε ^ 2 / (G2 + 1)
  have hδ_l2_pos : 0 < δ_l2 := by positivity
  have hzero_lim := (Metric.tendsto_nhds.mp (hsys.tendsto_l2_subMarkovOp_zero hD hf)) δ_l2 hδ_l2_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hzero_lim
  obtain ⟨r, hr_pos, hr_bound⟩ := hzero_lim
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun t hdist (ht : 0 ≤ t) ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  obtain ⟨hPt_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD t hf
  obtain ⟨hPt₀_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD t₀ hf
  have hmul_t : IntegrableOn (fun x ↦ g x * subMarkovOp D (pD D) t f volume x) D volume :=
    hg.integrable_mul hPt_memLp
  have hmul_t₀ : IntegrableOn (fun x ↦ g x * subMarkovOp D (pD D) t₀ f volume x) D volume :=
    hg.integrable_mul hPt₀_memLp
  rw [← integral_sub hmul_t hmul_t₀]
  have hfac : ∀ x, g x * subMarkovOp D (pD D) t f volume x -
      g x * subMarkovOp D (pD D) t₀ f volume x =
      g x * (subMarkovOp D (pD D) t f volume x - subMarkovOp D (pD D) t₀ f volume x) :=
    fun x ↦ by ring
  simp_rw [hfac]
  have hcs : |∫ x in D, g x * (subMarkovOp D (pD D) t f volume x -
      subMarkovOp D (pD D) t₀ f volume x)| ≤
      Real.sqrt G2 * Real.sqrt (∫ x in D, (subMarkovOp D (pD D) t f volume x -
        subMarkovOp D (pD D) t₀ f volume x) ^ 2) := by
    have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg
      (hPt_memLp.sub hPt₀_memLp)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hG2_nn] at hsqrt
    exact hsqrt
  have hl2_small : ∫ x in D, (subMarkovOp D (pD D) t f volume x -
      subMarkovOp D (pD D) t₀ f volume x) ^ 2 < δ_l2 := by
    by_cases hteq : t = t₀
    · subst hteq; simpa only [sub_self, zero_pow two_ne_zero, integral_zero] using hδ_l2_pos
    have habs_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hteq)
    have hmem : dist |t - t₀| 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_abs]; exact hdist
    have hlt := hr_bound hmem habs_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
    exact (hdiff_l2 t ht t₀ ht₀).trans_lt hlt
  calc |∫ x in D, g x * (subMarkovOp D (pD D) t f volume x -
          subMarkovOp D (pD D) t₀ f volume x)|
      ≤ Real.sqrt G2 * Real.sqrt (∫ x in D, (subMarkovOp D (pD D) t f volume x -
          subMarkovOp D (pD D) t₀ f volume x) ^ 2) := hcs
    _ ≤ Real.sqrt (G2 + 1) * Real.sqrt (∫ x in D, (subMarkovOp D (pD D) t f volume x -
          subMarkovOp D (pD D) t₀ f volume x) ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    _ < Real.sqrt (G2 + 1) * Real.sqrt δ_l2 :=
        mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hl2_small)
          (Real.sqrt_pos.mpr (by positivity))
    _ = ε := by
        dsimp only [δ_l2]
        rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le,
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Convexity of $t \mapsto \int_D f(x)\,(P_t^D f)(x)\,\mathrm{d}x$ on $[0, \infty)$. -/
theorem convexOn_integral_mul_subMarkovOp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ ∫ x in D, f x * subMarkovOp D (pD D) t f volume x) :=
  convexOn_Ici_of_continuousOn_of_midpoint
    (hsys.continuousOn_integral_mul_subMarkovOp_left hD hf hf)
    (fun _ hs _ ht ↦
      midpoint_le_integral_mul_subMarkovOp (hsys.killedFamily.isSymmetricSubMarkovDensity hD)
        hs ht hf)

/-- Antitonicity of the Dirichlet quotient
$t \mapsto t^{-1}\int_D f(x)\,(f(x) - (P_t^D f)(x))\,\mathrm{d}x$ on $(0, \infty)$. -/
theorem antitoneOn_dirichletQuotient (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    AntitoneOn
      (fun t : ℝ ↦ t⁻¹ * ∫ x in D, f x * (f x - subMarkovOp D (pD D) t f volume x))
      (Ioi 0) := by
  have hconv := hsys.convexOn_integral_mul_subMarkovOp hD hf
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hquot_eq : ∀ t > 0,
      t⁻¹ * ∫ x in D, f x * (f x - subMarkovOp D (pD D) t f volume x) =
        -(((∫ x in D, f x * subMarkovOp D (pD D) t f volume x) -
            (∫ x in D, f x * subMarkovOp D (pD D) 0 f volume x)) / (t - 0)) := by
    intro t ht
    obtain ⟨hPt_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD t hf
    have hmul_int : IntegrableOn (fun x ↦ f x * subMarkovOp D (pD D) t f volume x) D volume :=
      hf.integrable_mul hPt_memLp
    have h0_eq : ∫ x in D, f x * subMarkovOp D (pD D) 0 f volume x = ∫ x in D, f x ^ 2 := by
      refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
      rw [subMarkovOp_zero, Set.indicator_of_mem hx, sq]
    have hsub_eq : ∫ x in D, f x * (f x - subMarkovOp D (pD D) t f volume x) =
        (∫ x in D, f x ^ 2) - ∫ x in D, f x * subMarkovOp D (pD D) t f volume x := by
      have h1 : ∀ x, f x * (f x - subMarkovOp D (pD D) t f volume x) =
          f x ^ 2 - f x * subMarkovOp D (pD D) t f volume x := fun x ↦ by ring
      simp_rw [h1]
      exact integral_sub hf2 hmul_int
    rw [h0_eq, hsub_eq, sub_zero, div_eq_inv_mul]
    ring
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  dsimp only
  rw [hquot_eq s hs, hquot_eq t ht, neg_le_neg_iff]
  exact hconv.secant_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hs.le ht.le hs.ne' ht.ne' hst

/-- For compactly supported Lipschitz functions with `tsupport u ⊆ D`, the Dirichlet quotient at
every time $t > 0$ is bounded above by $\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u, u)$. -/
theorem inv_mul_integral_mul_sub_subMarkovOp_le_dirichletForm
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K u) (hu_D : tsupport u ⊆ D)
    {t : ℝ} (ht : 0 < t) :
    t⁻¹ * ∫ x in D, u x * (u x - subMarkovOp D (pD D) t u volume x) ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  have hu_memLp : MemLp u 2 (volume.restrict D) :=
    (hu_lip.continuous.memLp_of_hasCompactSupport hu_supp : MemLp u 2 volume).restrict D
  have hanti := hsys.antitoneOn_dirichletQuotient hD hu_memLp
  have hlim := hsys.tendsto_dirichletForm hD hu_supp hu_supp hu_lip hu_lip hu_D hu_D
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s ⟨hs_pos, hs_lt⟩
  have hsub_eq : ∫ x in D, u x * (u x - ∫ y in D, pD D s x y * u y) =
      ∫ x in D, u x * (u x - subMarkovOp D (pD D) s u volume x) := by
    refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
    rw [subMarkovOp_of_pos D (pD D) hs_pos u volume x]
  rw [hsub_eq]
  exact hanti hs_pos ht hs_lt.le

/-- Spectral regularization bound: for any $f \in L^2(D)$, $s > 0$, and $h > 0$, the Dirichlet
quotient of $P_s^D f$ at step $h$ is bounded by both $(2s)^{-1}\|f\|_{L^2(D)}^2$ and the
Dirichlet quotient of $f$ at step $h$. -/
theorem inv_mul_integral_mul_sub_subMarkovOp_self_le
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D))
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    h⁻¹ * ∫ x in D, subMarkovOp D (pD D) s f volume x *
        (subMarkovOp D (pD D) s f volume x -
          subMarkovOp D (pD D) h (subMarkovOp D (pD D) s f volume) volume x) ≤
      min ((2 * s)⁻¹ * ∫ x in D, f x ^ 2)
        (h⁻¹ * ∫ x in D, f x * (f x - subMarkovOp D (pD D) h f volume x)) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hconv := hsys.convexOn_integral_mul_subMarkovOp hD hf
  let g : ℝ → ℝ := fun t ↦ ∫ x in D, f x * subMarkovOp D (pD D) t f volume x
  obtain ⟨hPs_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD s hf
  obtain ⟨hPhs_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD h hPs_memLp
  have hPs_sq : IntegrableOn (fun x ↦ subMarkovOp D (pD D) s f volume x ^ 2) D volume :=
    (memLp_two_iff_integrable_sq hPs_memLp.aestronglyMeasurable).mp hPs_memLp
  have hPs_mul : IntegrableOn
      (fun x ↦ subMarkovOp D (pD D) s f volume x *
        subMarkovOp D (pD D) h (subMarkovOp D (pD D) s f volume) volume x) D volume :=
    hPs_memLp.integrable_mul hPhs_memLp
  have hlhs_eq : h⁻¹ * ∫ x in D, subMarkovOp D (pD D) s f volume x *
      (subMarkovOp D (pD D) s f volume x -
        subMarkovOp D (pD D) h (subMarkovOp D (pD D) s f volume) volume x) =
      h⁻¹ * (g (2 * s) - g (2 * s + h)) := by
    have hfac : ∀ x, subMarkovOp D (pD D) s f volume x *
        (subMarkovOp D (pD D) s f volume x -
          subMarkovOp D (pD D) h (subMarkovOp D (pD D) s f volume) volume x) =
        subMarkovOp D (pD D) s f volume x ^ 2 -
        subMarkovOp D (pD D) s f volume x *
          subMarkovOp D (pD D) h (subMarkovOp D (pD D) s f volume) volume x := fun _ ↦ by ring
    simp_rw [hfac]
    rw [integral_sub hPs_sq hPs_mul]
    have h1 : ∫ x in D, subMarkovOp D (pD D) s f volume x ^ 2 = g (2 * s) := by
      have hss := integral_subMarkovOp_mul_subMarkovOp_eq hpD hs.le hs.le hf
      simpa only [sq, two_mul] using hss
    have h2 : ∫ x in D, subMarkovOp D (pD D) s f volume x *
        subMarkovOp D (pD D) h (subMarkovOp D (pD D) s f volume) volume x = g (2 * s + h) := by
      have hadd : ∀ x, subMarkovOp D (pD D) h (subMarkovOp D (pD D) s f volume) volume x =
          subMarkovOp D (pD D) (h + s) f volume x := fun x ↦
        (subMarkovOp_add_time hpD hh hs hf x).symm
      simp_rw [hadd]
      have hss := integral_subMarkovOp_mul_subMarkovOp_eq hpD hs.le (add_pos hh hs).le hf
      have harg : s + (h + s) = 2 * s + h := by ring
      simpa only [harg] using hss
    rw [h1, h2]
  have hg0 : g 0 = ∫ x in D, f x ^ 2 := by
    refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
    rw [subMarkovOp_zero, Set.indicator_of_mem hx, sq]
  have hg2s_nn : 0 ≤ g (2 * s) := by
    have hss := integral_subMarkovOp_mul_subMarkovOp_eq hpD hs.le hs.le hf
    have harg : s + s = 2 * s := by ring
    dsimp only [g]
    rw [← harg, ← hss]
    exact integral_nonneg fun x ↦ mul_self_nonneg _
  have h2sh_mem : 2 * s + h ∈ Ici (0 : ℝ) := by change 0 ≤ 2 * s + h; linarith
  have hslope_eq : (g (2 * s + h) - g (2 * s)) / (2 * s + h - 2 * s) =
      -(h⁻¹ * (g (2 * s) - g (2 * s + h))) := by
    rw [show 2 * s + h - 2 * s = h by ring, div_eq_inv_mul]; ring
  rw [hlhs_eq, le_min_iff]
  constructor
  · -- Compare slope on `[0, 2*s]` with slope on `[2*s, 2*s + h]`.
    have hsec : (g (2 * s) - g 0) / (2 * s - 0) ≤
        (g (2 * s + h) - g (2 * s)) / (2 * s + h - 2 * s) :=
      hconv.slope_mono_adjacent (le_rfl : (0 : ℝ) ∈ Ici 0) h2sh_mem (by linarith) (by linarith)
    have h1 : (g (2 * s) - g 0) / (2 * s - 0) = -((2 * s)⁻¹ * (g 0 - g (2 * s))) := by
      rw [sub_zero, div_eq_inv_mul]; ring
    rw [h1, hslope_eq, neg_le_neg_iff] at hsec
    have h3 : (2 * s)⁻¹ * (g 0 - g (2 * s)) ≤ (2 * s)⁻¹ * g 0 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hsec.trans (by rw [← hg0]; exact h3)
  · -- Compare slope on `[0, h]` with slope on `[2*s, 2*s + h]`.
    obtain ⟨hPh_memLp, _⟩ := memLp_two_subMarkovOp_and_le hpD h hf
    have hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    have hfmul : IntegrableOn (fun x ↦ f x * subMarkovOp D (pD D) h f volume x) D volume :=
      hf.integrable_mul hPh_memLp
    have hrhs_eq : h⁻¹ * ∫ x in D, f x * (f x - subMarkovOp D (pD D) h f volume x) =
        h⁻¹ * (g 0 - g h) := by
      have hfac : ∀ x, f x * (f x - subMarkovOp D (pD D) h f volume x) =
          f x ^ 2 - f x * subMarkovOp D (pD D) h f volume x := fun _ ↦ by ring
      simp_rw [hfac]
      rw [integral_sub hf2 hfmul, hg0]
    rw [hrhs_eq]
    have hsec1 : (g h - g 0) / (h - 0) ≤ (g (2 * s + h) - g 0) / (2 * s + h - 0) :=
      hconv.secant_mono_aux2 (le_rfl : (0 : ℝ) ∈ Ici 0) h2sh_mem hh (by linarith)
    have hsec2 : (g (2 * s + h) - g 0) / (2 * s + h - 0) ≤
        (g (2 * s + h) - g (2 * s)) / (2 * s + h - 2 * s) :=
      hconv.secant_mono_aux3 (le_rfl : (0 : ℝ) ∈ Ici 0) h2sh_mem (by linarith) (by linarith)
    have hcomb := hsec1.trans hsec2
    have h1 : (g h - g 0) / (h - 0) = -(h⁻¹ * (g 0 - g h)) := by
      rw [sub_zero, div_eq_inv_mul]; ring
    rw [h1, hslope_eq, neg_le_neg_iff] at hcomb
    exact hcomb

end PaperLib.ProbabilityTheory.IsJumpHuntHeatKernel
