module

public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Dynamics.CenterManifoldReduction.LyapunovPerron
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Compact-Perturbation Derivative Bounds and Exponentially Weighted Superposition Smoothness

Global boundedness and Heine--Cantor uniform continuity of iterated Fréchet derivatives for $C^m$
maps on finite-dimensional normed spaces vanishing outside a ball, together with higher-order
$C^m$ Fréchet smoothness of the two-sided exponentially weighted Nemytskii superposition map and
its partial multiplication operator across strictly nested `Dynamics.ExpWeightedMap` spaces.

## Main declarations

* `Dynamics.iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball`,
  `Dynamics.fderiv_bdd_and_uniformContinuous_of_eq_zero_outside_ball`: global boundedness and
  uniform continuity of `iteratedFDeriv ℝ k F` (`k ≤ m`) and `fderiv ℝ F` (`1 ≤ m`) for $C^m$ maps
  vanishing outside a ball on a finite-dimensional normed space.
* `Dynamics.exists_linearGrowth_of_contDiff_one_bdd`, `Dynamics.nemytskiiExpWeighted`,
  `Dynamics.continuous_nemytskiiExpWeighted`: two-sided exponentially weighted superposition map
  `(p, γ) ↦ (t ↦ F (p, γ t))` and its $C^0$ continuity for `0 ≤ η_x < η'`.
* `Dynamics.expWeightedMultCLM`, `Dynamics.hasFDerivAt_expWeightedSuperposition`,
  `Dynamics.contDiff_expWeightedSuperposition_of_pos`, `Dynamics.contDiff_expWeightedSuperposition`,
  `Dynamics.contDiff_expWeightedMultCLM`: partial `X`-derivative multiplication operator, first
  Fréchet derivative, $C^m$ superposition smoothness for `(m : ℝ) * η_x < η'`, and companion
  $C^{m-1}$ operator-valued smoothness for `((m - 1 : ℕ) : ℝ) * η_x + η < η'`.
* `Dynamics.exists_nontrivial_contDiff_expWeightedSuperposition_witness`,
  `Dynamics.not_differentiableAt_sameWeight_superposition_of_nontrivial`: positive and
  hypothesis-sharpness `[Nontrivial]` witnesses under standard Lean axioms.
-/

@[expose] public section

namespace Dynamics

open Filter Set Topology Metric
open scoped NNReal

/-! ### Part 1: Compact-perturbation iterated derivative bounds and uniform continuity -/

section CompactSupportDerivatives

private lemma bdd_and_uniformContinuous_of_eq_zero_outside_ball
    {E Z : Type*} [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup Z]
    {g : E → Z} (hg : Continuous g) {R : ℝ}
    (hzero : ∀ x : E, R < ‖x‖ → g x = 0) :
    (∃ M ≥ 0, ∀ x : E, ‖g x‖ ≤ M) ∧ UniformContinuous g := by
  have hK : IsCompact (closedBall (0 : E) R) := isCompact_closedBall (0 : E) R
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hg.norm.continuousOn
  refine ⟨⟨max 0 M₀, le_max_left 0 M₀, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : ‖x‖ ≤ R
    · have hmem : x ∈ closedBall (0 : E) R := by
        simpa [mem_closedBall, dist_zero_right] using hx
      exact (hM₀ (mem_image_of_mem _ hmem)).trans (le_max_right 0 M₀)
    · push Not at hx
      rw [hzero x hx, norm_zero]
      exact le_max_left 0 M₀
  · have hK₂ : IsCompact (closedBall (0 : E) (R + 1)) := isCompact_closedBall (0 : E) (R + 1)
    have huc := hK₂.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := huc ε hε
    refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun {x y} hxy ↦ ?_⟩
    by_cases hxyR : ‖x‖ ≤ R ∨ ‖y‖ ≤ R
    · rcases hxyR with hxR | hyR
      · have hxK : x ∈ closedBall (0 : E) (R + 1) := by
          rw [mem_closedBall, dist_zero_right]
          linarith
        have hyK : y ∈ closedBall (0 : E) (R + 1) := by
          rw [mem_closedBall, dist_zero_right]
          have hxy1 : ‖y - x‖ < 1 := by
            simpa [dist_eq_norm'] using hxy.trans_le (min_le_right δ₀ 1)
          have htr := norm_add_le x (y - x)
          rw [add_sub_cancel] at htr
          linarith
        exact hball x hxK y hyK (hxy.trans_le (min_le_left δ₀ 1))
      · have hyK : y ∈ closedBall (0 : E) (R + 1) := by
          rw [mem_closedBall, dist_zero_right]
          linarith
        have hxK : x ∈ closedBall (0 : E) (R + 1) := by
          rw [mem_closedBall, dist_zero_right]
          have hxy1 : ‖x - y‖ < 1 := by
            simpa [dist_eq_norm] using hxy.trans_le (min_le_right δ₀ 1)
          have htr := norm_add_le y (x - y)
          rw [add_sub_cancel] at htr
          linarith
        exact hball x hxK y hyK (hxy.trans_le (min_le_left δ₀ 1))
    · push Not at hxyR
      rw [hzero x hxyR.1, hzero y hxyR.2, dist_self]
      exact hε

/-- On a finite-dimensional real normed space `E`, every $C^m$ map `F : E → W` vanishing outside a
ball has globally bounded and uniformly continuous iterated Fréchet derivatives of every order
`k ≤ m`. -/
theorem iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E → W} {m : ℕ}
    (hF : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F)
    (hsupp : ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → F x = 0)
    {k : ℕ} (hk : k ≤ m) :
    (∃ M ≥ 0, ∀ x : E, ‖iteratedFDeriv ℝ k F x‖ ≤ M) ∧
      UniformContinuous (iteratedFDeriv ℝ k F) := by
  obtain ⟨R, _, hF0⟩ := hsupp
  have hcont : Continuous (iteratedFDeriv ℝ k F) :=
    hF.continuous_iteratedFDeriv (by exact_mod_cast hk)
  refine bdd_and_uniformContinuous_of_eq_zero_outside_ball hcont (R := R) fun x hx ↦ ?_
  have hopen : IsOpen {y : E | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have heq : F =ᶠ[𝓝 x] (0 : E → W) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hF0 y (le_of_lt hy)
  have hiter := (heq.iteratedFDeriv ℝ k).self_of_nhds
  simpa using hiter

private lemma uniformContinuous_fderiv_of_iteratedFDeriv_one
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E → W} (huc : UniformContinuous (iteratedFDeriv ℝ 1 F)) :
    UniformContinuous (fderiv ℝ F) := by
  have heq0 : iteratedFDeriv ℝ 0 (fderiv ℝ F) =
      (continuousMultilinearCurryRightEquiv' ℝ 0 E W) ∘ iteratedFDeriv ℝ 1 F := by
    ext1 x
    dsimp only [Function.comp_apply]
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp
  have huc0 : UniformContinuous (iteratedFDeriv ℝ 0 (fderiv ℝ F)) := by
    rw [heq0]
    exact (continuousMultilinearCurryRightEquiv' ℝ 0 E W).isometry.uniformContinuous.comp huc
  have hcomp :=
    (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] W)).isometry.uniformContinuous.comp huc0
  exact hcomp.congr fun x ↦ by simp

/-- On a finite-dimensional real normed space `E`, every $C^m$ (`1 ≤ m`) map `F : E → W` vanishing
outside a ball has a globally bounded and uniformly continuous first Fréchet derivative. -/
theorem fderiv_bdd_and_uniformContinuous_of_eq_zero_outside_ball
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E → W} {m : ℕ} (hm : 1 ≤ m)
    (hF : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F)
    (hsupp : ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → F x = 0) :
    (∃ M₁ ≥ 0, ∀ x : E, ‖fderiv ℝ F x‖ ≤ M₁) ∧ UniformContinuous (fderiv ℝ F) := by
  obtain ⟨⟨M₁, hM₁, hbd⟩, huc⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hF hsupp hm
  refine ⟨⟨M₁, hM₁, fun x ↦ ?_⟩, uniformContinuous_fderiv_of_iteratedFDeriv_one huc⟩
  simpa [norm_iteratedFDeriv_one] using hbd x

end CompactSupportDerivatives

/-! ### Part 2: Two-sided `ExpWeightedMap` superposition and multiplication regularity -/

section SuperpositionRegularity

/-- Every $C^1$ map `F : P × X → W` whose first iterated Fréchet derivative is bounded by `M ≥ 0`
satisfies the at-most-linear growth bound `‖F q‖ ≤ ‖F 0‖ + M * ‖q‖`. -/
theorem exists_linearGrowth_of_contDiff_one_bdd
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : P × X → W} (hF : ContDiff ℝ 1 F)
    (hbdd : ∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ 1 F q‖ ≤ M) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖ := by
  obtain ⟨M, hM, hbd⟩ := hbdd
  have hDf : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ (Real.toNNReal M : ℝ) := by
    intro q
    rw [Real.coe_toNNReal M hM, ← norm_iteratedFDeriv_one]
    exact hbd q
  have hlip := lipschitzWith_of_contDiff_one_norm_fderiv_le hF hDf
  refine ⟨‖F 0‖, M, norm_nonneg _, hM, fun q ↦ ?_⟩
  have hsub : ‖F q - F 0‖ ≤ M * ‖q‖ := by
    have hd := hlip.dist_le_mul q 0
    rwa [Real.coe_toNNReal M hM, dist_eq_norm, dist_zero_right] at hd
  have htr := norm_add_le (F 0) (F q - F 0)
  rw [add_sub_cancel] at htr
  exact htr.trans (add_le_add le_rfl hsub)

/-- Two-sided exponentially weighted Nemytskii superposition map sending `(p, γ)` in
`P × ExpWeightedMap η_x X` to the curve `t ↦ F (p, γ t)` in `ExpWeightedMap η' W`. -/
noncomputable def nemytskiiExpWeighted
    {P X W : Type*} [SeminormedAddCommGroup P] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup W]
    (F : P × X → W) (hF_cont : Continuous F)
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_le : η_x ≤ η')
    (q : P × ExpWeightedMap η_x X) : ExpWeightedMap η' W :=
  ExpWeightedMap.mkOfBound (fun t ↦ F (q.1, q.2 t))
    (hF_cont.comp (continuous_const.prodMk (map_continuous q.2)))
    (hF_growth.choose + hF_growth.choose_spec.choose * ‖q.1‖ +
      hF_growth.choose_spec.choose * ‖q.2‖)
    (fun t ↦ by
      set C₀ := hF_growth.choose
      set C₁ := hF_growth.choose_spec.choose
      have hC₀ : 0 ≤ C₀ := hF_growth.choose_spec.choose_spec.1
      have hC₁ : 0 ≤ C₁ := hF_growth.choose_spec.choose_spec.2.1
      have hbd := hF_growth.choose_spec.choose_spec.2.2
      have hη'_nonneg : 0 ≤ η' := hη₀.trans hη_le
      have hexp1 : Real.exp (-η' * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      have hnorm_prod : ‖(q.1, q.2 t)‖ ≤ ‖q.1‖ + ‖q.2 t‖ := by
        rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      have hFq : ‖F (q.1, q.2 t)‖ ≤ C₀ + C₁ * ‖q.1‖ + C₁ * ‖q.2 t‖ := by
        calc ‖F (q.1, q.2 t)‖ ≤ C₀ + C₁ * ‖(q.1, q.2 t)‖ := hbd (q.1, q.2 t)
          _ ≤ C₀ + C₁ * (‖q.1‖ + ‖q.2 t‖) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_prod hC₁)
          _ = C₀ + C₁ * ‖q.1‖ + C₁ * ‖q.2 t‖ := by ring
      have hexp_le : Real.exp (-η' * |t|) * ‖q.2 t‖ ≤ ‖q.2‖ := by
        have hmono : Real.exp (-η' * |t|) ≤ Real.exp (-η_x * |t|) :=
          Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
        exact (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)).trans
          (q.2.exp_neg_mul_norm_apply_le t)
      calc Real.exp (-η' * |t|) * ‖F (q.1, q.2 t)‖
          ≤ Real.exp (-η' * |t|) * (C₀ + C₁ * ‖q.1‖ + C₁ * ‖q.2 t‖) :=
            mul_le_mul_of_nonneg_left hFq (Real.exp_nonneg _)
        _ = Real.exp (-η' * |t|) * (C₀ + C₁ * ‖q.1‖) +
              C₁ * (Real.exp (-η' * |t|) * ‖q.2 t‖) := by ring
        _ ≤ 1 * (C₀ + C₁ * ‖q.1‖) + C₁ * ‖q.2‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hexp1 (by positivity))
              (mul_le_mul_of_nonneg_left hexp_le hC₁)
        _ = C₀ + C₁ * ‖q.1‖ + C₁ * ‖q.2‖ := by ring)

@[simp]
theorem nemytskiiExpWeighted_apply
    {P X W : Type*} [SeminormedAddCommGroup P] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup W]
    (F : P × X → W) (hF_cont : Continuous F)
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_le : η_x ≤ η')
    (q : P × ExpWeightedMap η_x X) (t : ℝ) :
    nemytskiiExpWeighted F hF_cont hF_growth hη₀ hη_le q t = F (q.1, q.2 t) := rfl

/-- Continuity (`m = 0`) of `Dynamics.nemytskiiExpWeighted` from `P × ExpWeightedMap η_x X` to
`ExpWeightedMap η' W` whenever `F` is globally uniformly continuous with at-most-linear growth and
`0 ≤ η_x < η'`. -/
theorem continuous_nemytskiiExpWeighted
    {P X W : Type*} [SeminormedAddCommGroup P] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup W]
    {F : P × X → W} (hF_uc : UniformContinuous F)
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_lt : η_x < η') :
    Continuous (nemytskiiExpWeighted F hF_uc.continuous hF_growth hη₀ hη_lt.le) := by
  have ⟨C₀, C₁, hC₀, hC₁, hF_bd⟩ := hF_growth
  have hη'_pos : 0 < η' := hη₀.trans_lt hη_lt
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set B : ℝ := 2 * C₀ + C₁ * (2 * ‖q₀.1‖ + 1) + C₁ * (2 * ‖q₀.2‖ + 1) + 1
  have htail_lim : Tendsto (fun T : ℝ ↦ B * Real.exp (-((η' - η_x) * T))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.2 hη_lt))).const_mul B
  obtain ⟨T, hT_pos, hT_bd⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail_lim.eventually (Iio_mem_nhds (half_pos hε)))).exists
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuous_iff.1 hF_uc (ε / 2) (half_pos hε)
  set δ : ℝ := min 1 (ρ / (2 * Real.exp (η_x * T)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ, hδ_pos, fun {q} hq ↦ ?_⟩
  have hdist_le : dist (nemytskiiExpWeighted F hF_uc.continuous hF_growth hη₀ hη_lt.le q)
      (nemytskiiExpWeighted F hF_uc.continuous hF_growth hη₀ hη_lt.le q₀) ≤ ε / 2 := by
    rw [dist_eq_norm]
    refine ExpWeightedMap.norm_le.2 fun t ↦ ?_
    rw [ExpWeightedMap.sub_apply, nemytskiiExpWeighted_apply, nemytskiiExpWeighted_apply]
    have hq_norm : ‖q - q₀‖ < δ := by simpa [dist_eq_norm] using hq
    have hp_diff : ‖q.1 - q₀.1‖ < δ := (norm_fst_le (q - q₀)).trans_lt hq_norm
    have hγ_diff : ‖q.2 - q₀.2‖ < δ := (norm_snd_le (q - q₀)).trans_lt hq_norm
    by_cases ht : |t| ≤ T
    · have hexp_T : 1 ≤ Real.exp (η_x * T) :=
        Real.one_le_exp (mul_nonneg hη₀ hT_pos.le)
      have hp_lt_ρ : dist q.1 q₀.1 < ρ := by
        rw [dist_eq_norm]
        have hδ_ρ : δ ≤ ρ / 2 :=
          (min_le_right _ _).trans
            (div_le_div_of_nonneg_left hρ_pos.le zero_lt_two (by linarith))
        linarith
      have hγt_lt_ρ : dist (q.2 t) (q₀.2 t) < ρ := by
        rw [dist_eq_norm, ← ExpWeightedMap.sub_apply]
        have hexp_le : Real.exp (η_x * |t|) ≤ Real.exp (η_x * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hη₀)
        calc ‖(q.2 - q₀.2) t‖ ≤ Real.exp (η_x * |t|) * ‖q.2 - q₀.2‖ :=
              (q.2 - q₀.2).norm_apply_le_exp_mul_norm t
          _ ≤ Real.exp (η_x * T) * δ :=
              mul_le_mul hexp_le hγ_diff.le (norm_nonneg _) (Real.exp_nonneg _)
          _ ≤ Real.exp (η_x * T) * (ρ / (2 * Real.exp (η_x * T))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_nonneg _)
          _ = ρ / 2 := by field_simp [(Real.exp_pos (η_x * T)).ne']
          _ < ρ := half_lt_self hρ_pos
      have hF_lt : ‖F (q.1, q.2 t) - F (q₀.1, q₀.2 t)‖ ≤ ε / 2 := by
        simpa [dist_eq_norm] using (hρ_uc (max_lt hp_lt_ρ hγt_lt_ρ)).le
      have hexp1 : Real.exp (-η' * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      calc Real.exp (-η' * |t|) * ‖F (q.1, q.2 t) - F (q₀.1, q₀.2 t)‖
          ≤ 1 * (ε / 2) := mul_le_mul hexp1 hF_lt (norm_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
    · push Not at ht
      have hp1 : ‖q.1‖ ≤ ‖q₀.1‖ + 1 := by
        have h1 : ‖q.1 - q₀.1‖ ≤ 1 := hp_diff.le.trans (min_le_left _ _)
        have htr := norm_add_le q₀.1 (q.1 - q₀.1)
        rw [add_sub_cancel] at htr
        linarith
      have hγ1 : ‖q.2‖ ≤ ‖q₀.2‖ + 1 := by
        have h1 : ‖q.2 - q₀.2‖ ≤ 1 := hγ_diff.le.trans (min_le_left _ _)
        have htr := norm_add_le q₀.2 (q.2 - q₀.2)
        rw [add_sub_cancel] at htr
        linarith
      have hsingle : ∀ r : P × ExpWeightedMap η_x X,
          Real.exp (-η_x * |t|) * ‖F (r.1, r.2 t)‖ ≤ C₀ + C₁ * ‖r.1‖ + C₁ * ‖r.2‖ := fun r ↦ by
        have hexp1 : Real.exp (-η_x * |t|) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
        have hnp : ‖(r.1, r.2 t)‖ ≤ ‖r.1‖ + ‖r.2 t‖ := by
          rw [Prod.norm_def]
          exact max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _))
        calc Real.exp (-η_x * |t|) * ‖F (r.1, r.2 t)‖
            ≤ Real.exp (-η_x * |t|) * (C₀ + C₁ * (‖r.1‖ + ‖r.2 t‖)) :=
              mul_le_mul_of_nonneg_left
                ((hF_bd _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnp hC₁)))
                (Real.exp_nonneg _)
          _ = Real.exp (-η_x * |t|) * (C₀ + C₁ * ‖r.1‖) +
                C₁ * (Real.exp (-η_x * |t|) * ‖r.2 t‖) := by ring
          _ ≤ 1 * (C₀ + C₁ * ‖r.1‖) + C₁ * ‖r.2‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hexp1 (by positivity))
                (mul_le_mul_of_nonneg_left (r.2.exp_neg_mul_norm_apply_le t) hC₁)
          _ = C₀ + C₁ * ‖r.1‖ + C₁ * ‖r.2‖ := by ring
      have hdiff_ηx : Real.exp (-η_x * |t|) * ‖F (q.1, q.2 t) - F (q₀.1, q₀.2 t)‖ ≤ B := by
        calc Real.exp (-η_x * |t|) * ‖F (q.1, q.2 t) - F (q₀.1, q₀.2 t)‖
            ≤ Real.exp (-η_x * |t|) * (‖F (q.1, q.2 t)‖ + ‖F (q₀.1, q₀.2 t)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)
          _ = Real.exp (-η_x * |t|) * ‖F (q.1, q.2 t)‖ +
                Real.exp (-η_x * |t|) * ‖F (q₀.1, q₀.2 t)‖ := mul_add _ _ _
          _ ≤ (C₀ + C₁ * ‖q.1‖ + C₁ * ‖q.2‖) + (C₀ + C₁ * ‖q₀.1‖ + C₁ * ‖q₀.2‖) :=
              add_le_add (hsingle q) (hsingle q₀)
          _ ≤ B := by
              dsimp only [B]
              nlinarith
      have hexp_split : Real.exp (-η' * |t|) =
          Real.exp (-((η' - η_x) * |t|)) * Real.exp (-η_x * |t|) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hexp_tail : Real.exp (-((η' - η_x) * |t|)) ≤ Real.exp (-((η' - η_x) * T)) :=
        Real.exp_le_exp.2 (by nlinarith [ht.le, sub_pos.2 hη_lt])
      calc Real.exp (-η' * |t|) * ‖F (q.1, q.2 t) - F (q₀.1, q₀.2 t)‖
          = Real.exp (-((η' - η_x) * |t|)) *
              (Real.exp (-η_x * |t|) * ‖F (q.1, q.2 t) - F (q₀.1, q₀.2 t)‖) := by
            rw [hexp_split, mul_assoc]
        _ ≤ Real.exp (-((η' - η_x) * T)) * B :=
            mul_le_mul hexp_tail hdiff_ηx (by positivity) (Real.exp_nonneg _)
        _ = B * Real.exp (-((η' - η_x) * T)) := mul_comm _ _
        _ ≤ ε / 2 := le_of_lt hT_bd
  exact hdist_le.trans_lt (half_lt_self hε)

private noncomputable def bddNemytskii
    {P X Z : Type*} [SeminormedAddCommGroup P] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Z]
    (G : P × X → Z) (hG_cont : Continuous G)
    {M₀ : ℝ} (hG_bd : ∀ q : P × X, ‖G q‖ ≤ M₀)
    {η_x η' : ℝ} (hη' : 0 ≤ η') (q : P × ExpWeightedMap η_x X) : ExpWeightedMap η' Z :=
  ExpWeightedMap.mkOfBound (fun t ↦ G (q.1, q.2 t))
    (hG_cont.comp (continuous_const.prodMk (map_continuous q.2)))
    M₀ fun t ↦ by
      have hexp1 : Real.exp (-η' * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      calc Real.exp (-η' * |t|) * ‖G (q.1, q.2 t)‖
          ≤ 1 * M₀ := mul_le_mul hexp1 (hG_bd _) (norm_nonneg _) zero_le_one
        _ = M₀ := one_mul _

private lemma bddNemytskii_apply
    {P X Z : Type*} [SeminormedAddCommGroup P] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Z]
    (G : P × X → Z) (hG_cont : Continuous G)
    {M₀ : ℝ} (hG_bd : ∀ q : P × X, ‖G q‖ ≤ M₀)
    {η_x η' : ℝ} (hη' : 0 ≤ η') (q : P × ExpWeightedMap η_x X) (t : ℝ) :
    bddNemytskii G hG_cont hG_bd hη' q t = G (q.1, q.2 t) := rfl

private lemma continuous_bddNemytskii
    {P X Z : Type*} [SeminormedAddCommGroup P] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Z]
    {G : P × X → Z} (hG_cont : Continuous G) (hG_uc : UniformContinuous G)
    {M₀ : ℝ} (hG_bd : ∀ q : P × X, ‖G q‖ ≤ M₀)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη'_pos : 0 < η') :
    Continuous (bddNemytskii G hG_cont hG_bd hη'_pos.le (η_x := η_x)) := by
  have hM₀ : 0 ≤ M₀ := (norm_nonneg (G 0)).trans (hG_bd 0)
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have htail_lim : Tendsto (fun T : ℝ ↦ (2 * M₀ + 1) * Real.exp (-(η' * T))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hη'_pos)).const_mul (2 * M₀ + 1)
  obtain ⟨T, hT_pos, hT_bd⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail_lim.eventually (Iio_mem_nhds (half_pos hε)))).exists
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuous_iff.1 hG_uc (ε / 2) (half_pos hε)
  set δ : ℝ := ρ / (2 * Real.exp (η_x * T))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {q} hq ↦ ?_⟩
  have hdist_le : dist (bddNemytskii G hG_cont hG_bd hη'_pos.le q)
      (bddNemytskii G hG_cont hG_bd hη'_pos.le q₀) ≤ ε / 2 := by
    rw [dist_eq_norm]
    refine ExpWeightedMap.norm_le.2 fun t ↦ ?_
    rw [ExpWeightedMap.sub_apply, bddNemytskii_apply, bddNemytskii_apply]
    have hq_norm : ‖q - q₀‖ < δ := by simpa [dist_eq_norm] using hq
    by_cases ht : |t| ≤ T
    · have hexp_T : 1 ≤ Real.exp (η_x * T) := Real.one_le_exp (mul_nonneg hη₀ hT_pos.le)
      have hp_lt_ρ : dist q.1 q₀.1 < ρ := by
        rw [dist_eq_norm]
        have h1 : ‖q.1 - q₀.1‖ < δ := (norm_fst_le (q - q₀)).trans_lt hq_norm
        have hδ_ρ : δ ≤ ρ / 2 :=
          div_le_div_of_nonneg_left hρ_pos.le zero_lt_two (by linarith)
        linarith
      have hγt_lt_ρ : dist (q.2 t) (q₀.2 t) < ρ := by
        rw [dist_eq_norm, ← ExpWeightedMap.sub_apply]
        have h2 : ‖q.2 - q₀.2‖ < δ := (norm_snd_le (q - q₀)).trans_lt hq_norm
        have hexp_le : Real.exp (η_x * |t|) ≤ Real.exp (η_x * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hη₀)
        calc ‖(q.2 - q₀.2) t‖ ≤ Real.exp (η_x * |t|) * ‖q.2 - q₀.2‖ :=
              (q.2 - q₀.2).norm_apply_le_exp_mul_norm t
          _ ≤ Real.exp (η_x * T) * δ :=
              mul_le_mul hexp_le h2.le (norm_nonneg _) (Real.exp_nonneg _)
          _ = ρ / 2 := by
              dsimp only [δ]
              field_simp [(Real.exp_pos (η_x * T)).ne']
          _ < ρ := half_lt_self hρ_pos
      have hG_lt : ‖G (q.1, q.2 t) - G (q₀.1, q₀.2 t)‖ ≤ ε / 2 := by
        simpa [dist_eq_norm] using (hρ_uc (max_lt hp_lt_ρ hγt_lt_ρ)).le
      have hexp1 : Real.exp (-η' * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      calc Real.exp (-η' * |t|) * ‖G (q.1, q.2 t) - G (q₀.1, q₀.2 t)‖
          ≤ 1 * (ε / 2) := mul_le_mul hexp1 hG_lt (norm_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
    · push Not at ht
      have h2M : ‖G (q.1, q.2 t) - G (q₀.1, q₀.2 t)‖ ≤ 2 * M₀ + 1 :=
        (norm_sub_le _ _).trans (by linarith [hG_bd (q.1, q.2 t), hG_bd (q₀.1, q₀.2 t)])
      have hexp_le : Real.exp (-η' * |t|) ≤ Real.exp (-(η' * T)) :=
        Real.exp_le_exp.2 (by nlinarith [ht.le])
      calc Real.exp (-η' * |t|) * ‖G (q.1, q.2 t) - G (q₀.1, q₀.2 t)‖
          ≤ Real.exp (-(η' * T)) * (2 * M₀ + 1) :=
            mul_le_mul hexp_le h2M (norm_nonneg _) (Real.exp_nonneg _)
        _ = (2 * M₀ + 1) * Real.exp (-(η' * T)) := mul_comm _ _
        _ ≤ ε / 2 := le_of_lt hT_bd
  exact hdist_le.trans_lt (half_lt_self hε)

private lemma exp_neg_mul_norm_multWeighted_le
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η')
    (A : ExpWeightedMap η₁ (U →L[ℝ] W)) (u : ExpWeightedMap η₂ U) (t : ℝ) :
    Real.exp (-η' * |t|) * ‖A t (u t)‖ ≤ ‖A‖ * ‖u‖ := by
  have hexp_le : Real.exp (-η' * |t|) * (Real.exp (η₁ * |t|) * Real.exp (η₂ * |t|)) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  calc Real.exp (-η' * |t|) * ‖A t (u t)‖
      ≤ Real.exp (-η' * |t|) * (‖A t‖ * ‖u t‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.exp_nonneg _)
    _ ≤ Real.exp (-η' * |t|) * ((Real.exp (η₁ * |t|) * ‖A‖) * (Real.exp (η₂ * |t|) * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (A.norm_apply_le_exp_mul_norm t)
          (u.norm_apply_le_exp_mul_norm t) (norm_nonneg _) (by positivity)) (Real.exp_nonneg _)
    _ = (Real.exp (-η' * |t|) * (Real.exp (η₁ * |t|) * Real.exp (η₂ * |t|))) * (‖A‖ * ‖u‖) := by
        ring
    _ ≤ 1 * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = ‖A‖ * ‖u‖ := one_mul _

private noncomputable def multWeightedInnerCLM
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η')
    (A : ExpWeightedMap η₁ (U →L[ℝ] W)) :
    ExpWeightedMap η₂ U →L[ℝ] ExpWeightedMap η' W :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ExpWeightedMap.mkOfBound (fun t ↦ A t (u t))
        ((map_continuous A).clm_apply (map_continuous u)) (‖A‖ * ‖u‖)
        (exp_neg_mul_norm_multWeighted_le hle A u)
      map_add' := fun _ _ ↦ by
        ext t
        simp
      map_smul' := fun _ _ ↦ by
        ext t
        simp }
    ‖A‖ (fun u ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _
      (exp_neg_mul_norm_multWeighted_le hle A u))

private noncomputable def multWeightedCLM
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η') :
    ExpWeightedMap η₁ (U →L[ℝ] W) →L[ℝ] (ExpWeightedMap η₂ U →L[ℝ] ExpWeightedMap η' W) :=
  LinearMap.mkContinuous
    { toFun := multWeightedInnerCLM hle
      map_add' := fun _ _ ↦ by
        ext u t
        simp [multWeightedInnerCLM]
      map_smul' := fun _ _ ↦ by
        ext u t
        simp [multWeightedInnerCLM] }
    1 (fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u ↦
        ExpWeightedMap.norm_mkOfBound_le _ _ _ (exp_neg_mul_norm_multWeighted_le hle A u))

private lemma multWeightedCLM_apply
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η₁ η₂ η' : ℝ} (hle : η₁ + η₂ ≤ η')
    (A : ExpWeightedMap η₁ (U →L[ℝ] W)) (u : ExpWeightedMap η₂ U) (t : ℝ) :
    multWeightedCLM hle A u t = A t (u t) := rfl

private lemma exp_neg_mul_norm_pairCurve_le
    {P X : Type*} [NormedAddCommGroup P] [NormedAddCommGroup X]
    {η_x : ℝ} (hη₀ : 0 ≤ η_x) (dq : P × ExpWeightedMap η_x X) (t : ℝ) :
    Real.exp (-η_x * |t|) * ‖(dq.1, dq.2 t)‖ ≤ ‖dq‖ := by
  rw [Prod.norm_def, mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
  have hexp1 : Real.exp (-η_x * |t|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  refine max_le ?_ ?_
  · calc Real.exp (-η_x * |t|) * ‖dq.1‖ ≤ 1 * ‖dq.1‖ :=
          mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
      _ = ‖dq.1‖ := one_mul _
      _ ≤ ‖dq‖ := norm_fst_le dq
  · exact (dq.2.exp_neg_mul_norm_apply_le t).trans (norm_snd_le dq)

private noncomputable def pairCurveCLM
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η_x : ℝ} (hη₀ : 0 ≤ η_x) :
    (P × ExpWeightedMap η_x X) →L[ℝ] ExpWeightedMap η_x (P × X) :=
  LinearMap.mkContinuous
    { toFun := fun dq ↦ ExpWeightedMap.mkOfBound (fun t ↦ (dq.1, dq.2 t))
        (continuous_const.prodMk (map_continuous dq.2)) ‖dq‖
        (exp_neg_mul_norm_pairCurve_le hη₀ dq)
      map_add' := fun _ _ ↦ by
        ext t
        · rfl
        · rfl
      map_smul' := fun _ _ ↦ by
        ext t
        · rfl
        · rfl }
    1 (fun dq ↦ by
      rw [one_mul]
      exact ExpWeightedMap.norm_mkOfBound_le _ _ _ (exp_neg_mul_norm_pairCurve_le hη₀ dq))

private noncomputable def mapExpWeightedCLM
    {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (η : ℝ) (L : Z₁ →L[ℝ] Z₂) :
    ExpWeightedMap η Z₁ →L[ℝ] ExpWeightedMap η Z₂ :=
  let hpt : ∀ (γ : ExpWeightedMap η Z₁) (t : ℝ),
      Real.exp (-η * |t|) * ‖L (γ t)‖ ≤ ‖L‖ * ‖γ‖ := fun γ t ↦ by
    calc Real.exp (-η * |t|) * ‖L (γ t)‖
        ≤ Real.exp (-η * |t|) * (‖L‖ * ‖γ t‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm _) (Real.exp_nonneg _)
      _ = ‖L‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by ring
      _ ≤ ‖L‖ * ‖γ‖ := mul_le_mul_of_nonneg_left (γ.exp_neg_mul_norm_apply_le t) (norm_nonneg L)
  LinearMap.mkContinuous
    { toFun := fun γ ↦ ExpWeightedMap.mkOfBound (fun t ↦ L (γ t))
        (L.continuous.comp (map_continuous γ)) (‖L‖ * ‖γ‖) (hpt γ)
      map_add' := fun _ _ ↦ by
        ext t
        simp
      map_smul' := fun _ _ ↦ by
        ext t
        simp }
    ‖L‖ (fun γ ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _ (hpt γ))

private lemma mapExpWeightedCLM_apply
    {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (η : ℝ) (L : Z₁ →L[ℝ] Z₂) (γ : ExpWeightedMap η Z₁) (t : ℝ) :
    mapExpWeightedCLM η L γ t = L (γ t) := rfl

/-- Pointwise partial `X`-derivative multiplication operator sending `w : ExpWeightedMap η X` to
`t ↦ fderiv ℝ (fun x' ↦ F (p, x')) (γ t) (w t)` in `ExpWeightedMap η W`. -/
noncomputable def expWeightedMultCLM
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : P × X → W) (hF_c1 : ContDiff ℝ 1 F)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    {η_x : ℝ} (p : P) (γ : ExpWeightedMap η_x X) (η : ℝ) :
    ExpWeightedMap η X →L[ℝ] ExpWeightedMap η W :=
  let hslice_c1 : ContDiff ℝ 1 (fun x' : X ↦ F (p, x')) :=
    hF_c1.comp (contDiff_const.prodMk contDiff_id)
  let hpt : ∀ (w : ExpWeightedMap η X) (t : ℝ),
      Real.exp (-η * |t|) * ‖fderiv ℝ (fun x' ↦ F (p, x')) (γ t) (w t)‖ ≤ M₁ * ‖w‖ :=
    fun w t ↦ by
      calc Real.exp (-η * |t|) * ‖fderiv ℝ (fun x' ↦ F (p, x')) (γ t) (w t)‖
          ≤ Real.exp (-η * |t|) * (M₁ * ‖w t‖) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hF_x p (γ t)) (norm_nonneg _)))
              (Real.exp_nonneg _)
        _ = M₁ * (Real.exp (-η * |t|) * ‖w t‖) := by ring
        _ ≤ M₁ * ‖w‖ := mul_le_mul_of_nonneg_left (w.exp_neg_mul_norm_apply_le t) hM₁
  LinearMap.mkContinuous
    { toFun := fun w ↦ ExpWeightedMap.mkOfBound
        (fun t ↦ fderiv ℝ (fun x' ↦ F (p, x')) (γ t) (w t))
        (((hslice_c1.continuous_fderiv one_ne_zero).comp (map_continuous γ)).clm_apply
          (map_continuous w))
        (M₁ * ‖w‖) (hpt w)
      map_add' := fun _ _ ↦ by
        ext t
        simp
      map_smul' := fun _ _ ↦ by
        ext t
        simp }
    M₁ (fun w ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _ (hpt w))

@[simp]
theorem expWeightedMultCLM_apply
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : P × X → W) (hF_c1 : ContDiff ℝ 1 F)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    {η_x : ℝ} (p : P) (γ : ExpWeightedMap η_x X) (η : ℝ) (w : ExpWeightedMap η X) (t : ℝ) :
    expWeightedMultCLM F hF_c1 hM₁ hF_x p γ η w t =
      fderiv ℝ (fun x' ↦ F (p, x')) (γ t) (w t) := rfl

/-- Operator norm bound `‖expWeightedMultCLM ...‖ ≤ M₁`. -/
theorem norm_expWeightedMultCLM_le
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : P × X → W) (hF_c1 : ContDiff ℝ 1 F)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    {η_x : ℝ} (p : P) (γ : ExpWeightedMap η_x X) (η : ℝ) :
    ‖expWeightedMultCLM F hF_c1 hM₁ hF_x p γ η‖ ≤ M₁ := by
  dsimp only [expWeightedMultCLM]
  exact LinearMap.mkContinuous_norm_le _ hM₁ _

private noncomputable def fderivNemytskiiCLM
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : P × X → W) (hF_c1 : ContDiff ℝ 1 F)
    {M₁ : ℝ} (hDf : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ M₁)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_le : η_x ≤ η')
    (q₀ : P × ExpWeightedMap η_x X) :
    (P × ExpWeightedMap η_x X) →L[ℝ] ExpWeightedMap η' W :=
  (multWeightedCLM (show (η' - η_x) + η_x ≤ η' by linarith)
    (bddNemytskii (fderiv ℝ F) (hF_c1.continuous_fderiv one_ne_zero) hDf
      (sub_nonneg.2 hη_le) q₀)).comp (pairCurveCLM hη₀)

private lemma fderivNemytskiiCLM_apply
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : P × X → W) (hF_c1 : ContDiff ℝ 1 F)
    {M₁ : ℝ} (hDf : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ M₁)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_le : η_x ≤ η')
    (q₀ dq : P × ExpWeightedMap η_x X) (t : ℝ) :
    fderivNemytskiiCLM F hF_c1 hDf hη₀ hη_le q₀ dq t =
      fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t) := rfl

private lemma hasFDerivAt_nemytskii_core
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : P × X → W} (hF_c1 : ContDiff ℝ 1 F)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hDf : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ M₁)
    (hDf_uc : UniformContinuous (fderiv ℝ F))
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_lt : η_x < η')
    (q₀ : P × ExpWeightedMap η_x X) :
    HasFDerivAt (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ hη_lt.le)
      (fderivNemytskiiCLM F hF_c1 hDf hη₀ hη_lt.le q₀) q₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  have htail_lim : Tendsto (fun T : ℝ ↦ (2 * M₁ + 1) * Real.exp (-((η' - η_x) * T)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.2 hη_lt))).const_mul (2 * M₁ + 1)
  obtain ⟨T, hT_pos, hT_bd⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail_lim.eventually (Iio_mem_nhds (half_pos hε)))).exists
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_uc⟩ := Metric.uniformContinuous_iff.1 hDf_uc (ε / 2) (half_pos hε)
  set ρ : ℝ := ρ₁ / 2
  have hρ_pos : 0 < ρ := half_pos hρ₁_pos
  refine Metric.eventually_nhds_iff.2 ⟨ρ / Real.exp (η_x * T), by positivity, fun {dq} hdq ↦ ?_⟩
  rw [dist_zero_right] at hdq
  refine (ExpWeightedMap.norm_le.2 fun t ↦ ?_).trans
    (mul_le_mul_of_nonneg_right (half_le_self hε.le) (norm_nonneg dq))
  rw [ExpWeightedMap.sub_apply, ExpWeightedMap.sub_apply,
    nemytskiiExpWeighted_apply, nemytskiiExpWeighted_apply, fderivNemytskiiCLM_apply]
  have hdqt_bd : ‖(dq.1, dq.2 t)‖ ≤ Real.exp (η_x * |t|) * ‖dq‖ := by
    rw [Prod.norm_def]
    have hexp1 : 1 ≤ Real.exp (η_x * |t|) := Real.one_le_exp (mul_nonneg hη₀ (abs_nonneg t))
    refine max_le ?_ ?_
    · calc ‖dq.1‖ = 1 * ‖dq.1‖ := (one_mul _).symm
        _ ≤ Real.exp (η_x * |t|) * ‖dq‖ :=
            mul_le_mul hexp1 (norm_fst_le dq) (norm_nonneg _) (Real.exp_nonneg _)
    · exact (dq.2.norm_apply_le_exp_mul_norm t).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le dq) (Real.exp_nonneg _))
  have hexp_mul : Real.exp (-η' * |t|) * Real.exp (η_x * |t|) =
      Real.exp (-((η' - η_x) * |t|)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change Real.exp (-η' * |t|) *
    ‖F ((q₀.1, q₀.2 t) + (dq.1, dq.2 t)) - F (q₀.1, q₀.2 t) -
      fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t)‖ ≤ (ε / 2) * ‖dq‖
  by_cases ht : |t| ≤ T
  · have hball : ‖(dq.1, dq.2 t)‖ ≤ ρ := by
      have hexp_le : Real.exp (η_x * |t|) ≤ Real.exp (η_x * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hη₀)
      calc ‖(dq.1, dq.2 t)‖ ≤ Real.exp (η_x * |t|) * ‖dq‖ := hdqt_bd
        _ ≤ Real.exp (η_x * T) * (ρ / Real.exp (η_x * T)) :=
            mul_le_mul hexp_le hdq.le (norm_nonneg _) (Real.exp_nonneg _)
        _ = ρ := by field_simp [(Real.exp_pos (η_x * T)).ne']
    have hmem_ball : (q₀.1, q₀.2 t) + (dq.1, dq.2 t) ∈ closedBall (q₀.1, q₀.2 t) ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hball
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (s := closedBall (q₀.1, q₀.2 t) ρ)
      (fun w _ ↦ hF_c1.differentiable one_ne_zero w)
      (fun w hw ↦ by
        have hw_lt : dist w (q₀.1, q₀.2 t) < ρ₁ := by
          have hw_le : dist w (q₀.1, q₀.2 t) ≤ ρ := by simpa [mem_closedBall] using hw
          exact hw_le.trans_lt (half_lt_self hρ₁_pos)
        simpa [dist_eq_norm] using (hρ₁_uc hw_lt).le)
      (convex_closedBall _ _)
      (mem_closedBall_self hρ_pos.le)
      hmem_ball
    rw [add_sub_cancel_left] at hmvt
    have hexp_le1 : Real.exp (-((η' - η_x) * |t|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t, sub_pos.2 hη_lt])
    calc Real.exp (-η' * |t|) *
          ‖F ((q₀.1, q₀.2 t) + (dq.1, dq.2 t)) - F (q₀.1, q₀.2 t) -
            fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t)‖
        ≤ Real.exp (-η' * |t|) * ((ε / 2) * ‖(dq.1, dq.2 t)‖) :=
          mul_le_mul_of_nonneg_left hmvt (Real.exp_nonneg _)
      _ ≤ Real.exp (-η' * |t|) * ((ε / 2) * (Real.exp (η_x * |t|) * ‖dq‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdqt_bd (by positivity))
            (Real.exp_nonneg _)
      _ = Real.exp (-((η' - η_x) * |t|)) * ((ε / 2) * ‖dq‖) := by
          linear_combination ((ε / 2) * ‖dq‖) * hexp_mul
      _ ≤ 1 * ((ε / 2) * ‖dq‖) := mul_le_mul_of_nonneg_right hexp_le1 (by positivity)
      _ = (ε / 2) * ‖dq‖ := one_mul _
  · push Not at ht
    have hDf_nn : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ (Real.toNNReal M₁ : ℝ) := by
      intro q
      rw [Real.coe_toNNReal M₁ hM₁]
      exact hDf q
    have hlip := lipschitzWith_of_contDiff_one_norm_fderiv_le hF_c1 hDf_nn
    have hrem : ‖F ((q₀.1, q₀.2 t) + (dq.1, dq.2 t)) - F (q₀.1, q₀.2 t) -
        fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t)‖ ≤ (2 * M₁ + 1) * ‖(dq.1, dq.2 t)‖ := by
      have h1 : ‖F ((q₀.1, q₀.2 t) + (dq.1, dq.2 t)) - F (q₀.1, q₀.2 t)‖ ≤
          M₁ * ‖(dq.1, dq.2 t)‖ := by
        have hd := hlip.dist_le_mul ((q₀.1, q₀.2 t) + (dq.1, dq.2 t)) (q₀.1, q₀.2 t)
        rwa [Real.coe_toNNReal M₁ hM₁, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hd
      have h2 : ‖fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t)‖ ≤ M₁ * ‖(dq.1, dq.2 t)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDf _) (norm_nonneg _))
      have htr := norm_sub_le (F ((q₀.1, q₀.2 t) + (dq.1, dq.2 t)) - F (q₀.1, q₀.2 t))
        (fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t))
      nlinarith [norm_nonneg (dq.1, dq.2 t)]
    have hexp_tail : Real.exp (-((η' - η_x) * |t|)) ≤ Real.exp (-((η' - η_x) * T)) :=
      Real.exp_le_exp.2 (by nlinarith [ht.le, sub_pos.2 hη_lt])
    calc Real.exp (-η' * |t|) *
          ‖F ((q₀.1, q₀.2 t) + (dq.1, dq.2 t)) - F (q₀.1, q₀.2 t) -
            fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t)‖
        ≤ Real.exp (-η' * |t|) * ((2 * M₁ + 1) * (Real.exp (η_x * |t|) * ‖dq‖)) :=
          mul_le_mul_of_nonneg_left
            (hrem.trans (mul_le_mul_of_nonneg_left hdqt_bd (by positivity)))
            (Real.exp_nonneg _)
      _ = ((2 * M₁ + 1) * Real.exp (-((η' - η_x) * |t|))) * ‖dq‖ := by
          linear_combination ((2 * M₁ + 1) * ‖dq‖) * hexp_mul
      _ ≤ ((2 * M₁ + 1) * Real.exp (-((η' - η_x) * T))) * ‖dq‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_tail (by positivity)) (norm_nonneg _)
      _ ≤ (ε / 2) * ‖dq‖ := mul_le_mul_of_nonneg_right hT_bd.le (norm_nonneg _)

/-- Fréchet differentiability of `Dynamics.nemytskiiExpWeighted` across `0 ≤ η_x < η'`, together
with identification of its partial `X`-derivative with
`(ExpWeightedMap.castLE hη_lt.le).comp (expWeightedMultCLM ... q₀.1 q₀.2 η_x)`. -/
theorem hasFDerivAt_expWeightedSuperposition
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : P × X → W} (hF_c1 : ContDiff ℝ 1 F)
    (hDf_bdd_uc : (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ 1 F q‖ ≤ M) ∧
      UniformContinuous (iteratedFDeriv ℝ 1 F))
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_lt : η_x < η')
    (q₀ : P × ExpWeightedMap η_x X) :
    ∃ D : (P × ExpWeightedMap η_x X) →L[ℝ] ExpWeightedMap η' W,
      HasFDerivAt (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ hη_lt.le) D q₀ ∧
      (∀ (dq : P × ExpWeightedMap η_x X) (t : ℝ),
        D dq t = fderiv ℝ F (q₀.1, q₀.2 t) (dq.1, dq.2 t)) ∧
      D.comp (ContinuousLinearMap.inr ℝ P (ExpWeightedMap η_x X)) =
        (ExpWeightedMap.castLE hη_lt.le).comp
          (expWeightedMultCLM F hF_c1 hM₁ hF_x q₀.1 q₀.2 η_x) := by
  obtain ⟨⟨M, hM, hM_bd⟩, huc1⟩ := hDf_bdd_uc
  have hDf_bd : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ M := fun q ↦ by
    simpa [norm_iteratedFDeriv_one] using hM_bd q
  have hDf_uc : UniformContinuous (fderiv ℝ F) :=
    uniformContinuous_fderiv_of_iteratedFDeriv_one huc1
  refine ⟨fderivNemytskiiCLM F hF_c1 hDf_bd hη₀ hη_lt.le q₀,
    hasFDerivAt_nemytskii_core hF_c1 hM hDf_bd hDf_uc hF_growth hη₀ hη_lt q₀,
    fun dq t ↦ rfl, ?_⟩
  ext w t
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ExpWeightedMap.castLE_apply, expWeightedMultCLM_apply, fderivNemytskiiCLM_apply]
  have hcomp : HasFDerivAt (fun x' : X ↦ F (q₀.1, x'))
      ((fderiv ℝ F (q₀.1, q₀.2 t)).comp (ContinuousLinearMap.inr ℝ P X)) (q₀.2 t) :=
    (hF_c1.differentiable one_ne_zero (q₀.1, q₀.2 t)).hasFDerivAt.comp (q₀.2 t)
      (hasFDerivAt_prodMk_right q₀.1 (q₀.2 t))
  rw [hcomp.fderiv]
  rfl

private lemma iteratedFDeriv_fderiv_bdd_uc
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : E → W} {n : ℕ}
    (hbdd : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
      (∃ M ≥ 0, ∀ q : E, ‖iteratedFDeriv ℝ k G q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k G)) :
    ∀ k : ℕ, k ≤ n →
      (∃ M ≥ 0, ∀ q : E, ‖iteratedFDeriv ℝ k (fderiv ℝ G) q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k (fderiv ℝ G)) := by
  intro k hk
  obtain ⟨⟨Mk, hMk, hMk_bd⟩, huck⟩ :=
    hbdd (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ hk)
  refine ⟨⟨Mk, hMk, fun q ↦ ?_⟩, ?_⟩
  · rw [norm_iteratedFDeriv_fderiv]
    exact hMk_bd q
  · have heq : iteratedFDeriv ℝ k (fderiv ℝ G) =
        (continuousMultilinearCurryRightEquiv' ℝ k E W) ∘ iteratedFDeriv ℝ (k + 1) G := by
      ext1 q
      dsimp only [Function.comp_apply]
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp
    rw [heq]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E W).isometry.uniformContinuous.comp huck

private lemma contDiff_bddNemytskii_aux.{uP, uX, uZ}
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (m : ℕ) {Z : Type (max uP uX uZ)} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {G : P × X → Z} (hG_cont : Continuous G)
      (_hG : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) G)
      (_hbdd : ∀ k : ℕ, k ≤ m →
        (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ k G q‖ ≤ M) ∧
          UniformContinuous (iteratedFDeriv ℝ k G))
      {M₀ : ℝ} (_hM₀ : 0 ≤ M₀) (hG0 : ∀ q : P × X, ‖G q‖ ≤ M₀)
      {η_x η' : ℝ} (_hη₀ : 0 ≤ η_x) (hη' : 0 ≤ η') (_hη_lt : (m : ℝ) * η_x < η'),
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (bddNemytskii G hG_cont hG0 hη' (η_x := η_x))
  | 0, Z, _, _, G, hG_cont, _, hbdd, _, _, hG0, η_x, η', hη₀, _, hη_lt => by
      have hη'_pos : 0 < η' := by simpa using hη_lt
      have huc0 := (hbdd 0 le_rfl).2
      have hG_uc : UniformContinuous G := by
        have hcomp :=
          (continuousMultilinearCurryFin0 ℝ (P × X) Z).isometry.uniformContinuous.comp huc0
        exact hcomp.congr fun q ↦ by simp
      exact contDiff_zero.2 (continuous_bddNemytskii hG_cont hG_uc hG0 hη₀ hη'_pos)
  | n + 1, Z, _, _, G, hG_cont, hG, hbdd, M₀, hM₀, hG0, η_x, η', hη₀, hη', hη_lt => by
      have hη_step : η_x < η' := by
        push_cast at hη_lt
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hη₁_lt : (n : ℝ) * η_x < η' - η_x := by
        push_cast at hη_lt
        linarith
      have hG_c1 : ContDiff ℝ 1 G :=
        hG.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      obtain ⟨⟨M₁, hM₁, hM₁_bd⟩, huc1⟩ := hbdd 1 (Nat.succ_le_succ (Nat.zero_le n))
      have hDG_bd : ∀ q : P × X, ‖fderiv ℝ G q‖ ≤ M₁ := fun q ↦ by
        simpa [norm_iteratedFDeriv_one] using hM₁_bd q
      have hDG_uc : UniformContinuous (fderiv ℝ G) :=
        uniformContinuous_fderiv_of_iteratedFDeriv_one huc1
      have hDG_cd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fderiv ℝ G) :=
        hG.fderiv_right (m := (n : ℕ)) (by exact_mod_cast le_rfl)
      have hDG_bdd_uc := iteratedFDeriv_fderiv_bdd_uc (fun k _ hk ↦ hbdd k hk)
      have ih := contDiff_bddNemytskii_aux n (Z := (P × X) →L[ℝ] Z)
        (hG_c1.continuous_fderiv one_ne_zero) hDG_cd hDG_bdd_uc hM₁ hDG_bd
        hη₀ (sub_nonneg.2 hη_step.le) hη₁_lt
      let L_eval : ExpWeightedMap (η' - η_x) ((P × X) →L[ℝ] Z) →L[ℝ]
          ((P × ExpWeightedMap η_x X) →L[ℝ] ExpWeightedMap η' Z) :=
        (ContinuousLinearMap.compL ℝ (P × ExpWeightedMap η_x X) (ExpWeightedMap η_x (P × X))
          (ExpWeightedMap η' Z)).flip (pairCurveCLM hη₀) ∘L
          multWeightedCLM (show (η' - η_x) + η_x ≤ η' by linarith)
      have hfderiv_smooth : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
          (fun q : P × ExpWeightedMap η_x X ↦
            fderivNemytskiiCLM G hG_c1 hDG_bd hη₀ hη_step.le q) := by
        have hL_eq : (L_eval ∘ bddNemytskii (fderiv ℝ G)
            (hG_c1.continuous_fderiv one_ne_zero) hDG_bd
            (sub_nonneg.2 hη_step.le) (η_x := η_x)) =
            fun q : P × ExpWeightedMap η_x X ↦
              fderivNemytskiiCLM G hG_c1 hDG_bd hη₀ hη_step.le q := by
          refine funext fun q ↦ ContinuousLinearMap.ext fun dq ↦ ?_
          ext t
          simp [L_eval, fderivNemytskiiCLM]
        exact hL_eq ▸ L_eval.contDiff.comp ih
      have hgrowth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖G q‖ ≤ C₀ + C₁ * ‖q‖ :=
        ⟨M₀, 0, hM₀, le_rfl, fun q ↦ by simpa using hG0 q⟩
      have hfun_eq : bddNemytskii G hG_cont hG0 hη' (η_x := η_x) =
          nemytskiiExpWeighted G hG_c1.continuous hgrowth hη₀ hη_step.le := by
        ext q t
        rfl
      rw [hfun_eq, Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      have hhas := fun q₀ ↦
        hasFDerivAt_nemytskii_core hG_c1 hM₁ hDG_bd hDG_uc hgrowth hη₀ hη_step q₀
      refine ⟨fun q₀ ↦ (hhas q₀).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
      rwa [show fderiv ℝ (nemytskiiExpWeighted G hG_c1.continuous hgrowth hη₀ hη_step.le) =
          fun q₀ ↦ fderivNemytskiiCLM G hG_c1 hDG_bd hη₀ hη_step.le q₀ from
        funext fun q₀ ↦ (hhas q₀).fderiv]

private lemma contDiff_bddNemytskii_lift.{uP, uX, uZ}
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ} {G : P × X → Z} (hG_cont : Continuous G)
    (hG : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) G)
    (hbdd : ∀ k : ℕ, k ≤ m →
      (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ k G q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k G))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hG0 : ∀ q : P × X, ‖G q‖ ≤ M₀)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη' : 0 ≤ η') (hη_lt : (m : ℝ) * η_x < η') :
    ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (bddNemytskii G hG_cont hG0 hη' (η_x := η_x)) := by
  let e : ULift.{max uP uX, uZ} Z ≃ₗᵢ[ℝ] Z := LinearIsometryEquiv.ulift ℝ Z
  let Glift : P × X → ULift.{max uP uX, uZ} Z := e.symm ∘ G
  have hGlift : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) Glift := e.symm.contDiff.comp hG
  have hGlift_bdd : ∀ k : ℕ, k ≤ m →
      (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ k Glift q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k Glift) := by
    intro k hk
    obtain ⟨⟨Mk, hMk, hMk_bd⟩, huck⟩ := hbdd k hk
    refine ⟨⟨Mk, hMk, fun q ↦ ?_⟩, ?_⟩
    · dsimp only [Glift]
      rw [e.symm.norm_iteratedFDeriv_comp_left G q k]
      exact hMk_bd q
    · let cL : ((P × X) [×k]→L[ℝ] Z) →L[ℝ] ((P × X) [×k]→L[ℝ] ULift.{max uP uX, uZ} Z) :=
        ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ P × X) Z
          (ULift.{max uP uX, uZ} Z) e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      have heq : iteratedFDeriv ℝ k Glift = cL ∘ iteratedFDeriv ℝ k G := by
        ext1 q
        have h := e.symm.toContinuousLinearEquiv.iteratedFDerivWithin_comp_left G
          uniqueDiffOn_univ (mem_univ q) k
        rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
        exact h
      rw [heq]
      exact cL.uniformContinuous.comp huck
  have hGlift0 : ∀ q : P × X, ‖Glift q‖ ≤ M₀ := fun q ↦ by simpa [Glift] using hG0 q
  have haux := contDiff_bddNemytskii_aux m hGlift.continuous hGlift hGlift_bdd
    hM₀ hGlift0 hη₀ hη' hη_lt
  have hcomp := (mapExpWeightedCLM η' e.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    haux
  have hfun_eq : (mapExpWeightedCLM η' e.toContinuousLinearEquiv.toContinuousLinearMap ∘
      bddNemytskii Glift hGlift.continuous hGlift0 hη' (η_x := η_x)) =
      bddNemytskii G hG_cont hG0 hη' (η_x := η_x) := by
    ext q t
    simp [Glift, mapExpWeightedCLM_apply, bddNemytskii_apply]
  rwa [← hfun_eq]

/-- Higher-order $C^m$ (`1 ≤ m`) regularity of `Dynamics.nemytskiiExpWeighted` from
`P × ExpWeightedMap η_x X` to `ExpWeightedMap η' W` whenever `(m : ℝ) * η_x < η'`, requiring
boundedness and uniform continuity only for iterated derivatives of orders `1 ≤ k ≤ m` (allowing
`F` itself to grow linearly). -/
theorem contDiff_expWeightedSuperposition_of_pos
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : P × X → W} {m : ℕ} (hm : 1 ≤ m)
    (hF : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F)
    (hbdd_uc : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ k F q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k F))
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_le : η_x ≤ η') (hη_lt : (m : ℝ) * η_x < η') :
    ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (nemytskiiExpWeighted F hF.continuous hF_growth hη₀ hη_le) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hη_step : η_x < η' := by
    push_cast at hη_lt
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hη₁_lt : (n : ℝ) * η_x < η' - η_x := by
    push_cast at hη_lt
    linarith
  have hF_c1 : ContDiff ℝ 1 F :=
    hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  obtain ⟨⟨M₁, hM₁, hM₁_bd⟩, huc1⟩ := hbdd_uc 1 le_rfl (Nat.succ_le_succ (Nat.zero_le n))
  have hDF_bd : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ M₁ := fun q ↦ by
    simpa [norm_iteratedFDeriv_one] using hM₁_bd q
  have hDF_uc : UniformContinuous (fderiv ℝ F) :=
    uniformContinuous_fderiv_of_iteratedFDeriv_one huc1
  have hDF_cd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (m := (n : ℕ)) (by exact_mod_cast le_rfl)
  have hDF_nem := contDiff_bddNemytskii_lift (hF_c1.continuous_fderiv one_ne_zero)
    hDF_cd (iteratedFDeriv_fderiv_bdd_uc hbdd_uc) hM₁ hDF_bd hη₀
    (sub_nonneg.2 hη_step.le) hη₁_lt
  let L_eval : ExpWeightedMap (η' - η_x) ((P × X) →L[ℝ] W) →L[ℝ]
      ((P × ExpWeightedMap η_x X) →L[ℝ] ExpWeightedMap η' W) :=
    (ContinuousLinearMap.compL ℝ (P × ExpWeightedMap η_x X) (ExpWeightedMap η_x (P × X))
      (ExpWeightedMap η' W)).flip (pairCurveCLM hη₀) ∘L
      multWeightedCLM (show (η' - η_x) + η_x ≤ η' by linarith)
  have hfderiv_smooth : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun q : P × ExpWeightedMap η_x X ↦
        fderivNemytskiiCLM F hF_c1 hDF_bd hη₀ hη_step.le q) := by
    have hL_eq : (L_eval ∘ bddNemytskii (fderiv ℝ F)
        (hF_c1.continuous_fderiv one_ne_zero) hDF_bd
        (sub_nonneg.2 hη_step.le) (η_x := η_x)) =
        fun q : P × ExpWeightedMap η_x X ↦
          fderivNemytskiiCLM F hF_c1 hDF_bd hη₀ hη_step.le q := by
      refine funext fun q ↦ ContinuousLinearMap.ext fun dq ↦ ?_
      ext t
      simp [L_eval, fderivNemytskiiCLM]
    exact hL_eq ▸ L_eval.contDiff.comp hDF_nem
  have hfun_c1 : nemytskiiExpWeighted F hF.continuous hF_growth hη₀ hη_le =
      nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ hη_step.le := by
    ext q t
    rfl
  rw [hfun_c1, Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
  have hhas := fun q₀ ↦
    hasFDerivAt_nemytskii_core hF_c1 hM₁ hDF_bd hDF_uc hF_growth hη₀ hη_step q₀
  refine ⟨fun q₀ ↦ (hhas q₀).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
  rwa [show fderiv ℝ (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ hη_step.le) =
      fun q₀ ↦ fderivNemytskiiCLM F hF_c1 hDF_bd hη₀ hη_step.le q₀ from
    funext fun q₀ ↦ (hhas q₀).fderiv]

/-- Two-sided `ExpWeightedMap` $C^m$ superposition regularity for all `m : ℕ` (including `m = 0`)
when `F` and its iterated derivatives of orders `k ≤ m` are globally bounded and uniformly
continuous and `max 0 ((m : ℝ) * η_x) < η'` with `η_x ≤ η'`. -/
theorem contDiff_expWeightedSuperposition
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : P × X → W} {m : ℕ}
    (hF : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F)
    (hbdd_uc : ∀ k : ℕ, k ≤ m →
      (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ k F q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k F))
    {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_le : η_x ≤ η')
    (hη_lt : max 0 ((m : ℝ) * η_x) < η') :
    let hM₀ := hbdd_uc 0 (Nat.zero_le m)
    let hgrowth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖ :=
      ⟨hM₀.1.choose, 0, hM₀.1.choose_spec.1, le_rfl, fun q ↦ by
        simpa [norm_iteratedFDeriv_zero] using hM₀.1.choose_spec.2 q⟩
    ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (nemytskiiExpWeighted F hF.continuous hgrowth hη₀ hη_le) := by
  intro hM₀ hgrowth
  have hm_lt : (m : ℝ) * η_x < η' := (le_max_right 0 ((m : ℝ) * η_x)).trans_lt hη_lt
  have hF0 : ∀ q : P × X, ‖F q‖ ≤ hM₀.1.choose := fun q ↦ by
    simpa [norm_iteratedFDeriv_zero] using hM₀.1.choose_spec.2 q
  have haux := contDiff_bddNemytskii_lift hF.continuous hF hbdd_uc
    hM₀.1.choose_spec.1 hF0 hη₀ (hη₀.trans hη_le) hm_lt
  have hfun_eq : bddNemytskii F hF.continuous hF0 (hη₀.trans hη_le) (η_x := η_x) =
      nemytskiiExpWeighted F hF.continuous hgrowth hη₀ hη_le := by
    ext q t
    rfl
  rwa [← hfun_eq]

/-- Companion $C^{m-1}$ operator-valued smoothness of the partial `X`-derivative multiplication
operator `(p, γ) ↦ (ExpWeightedMap.castLE hη_le).comp (expWeightedMultCLM ... p γ η)` from
`P × ExpWeightedMap η_x X` into `ExpWeightedMap η X →L[ℝ] ExpWeightedMap η' W` whenever
`((m - 1 : ℕ) : ℝ) * η_x + η < η'`. -/
theorem contDiff_expWeightedMultCLM
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : P × X → W} {m : ℕ} (hm : 1 ≤ m)
    (hF : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F)
    (hbdd_uc : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ k F q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k F))
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    {η_x η η' : ℝ} (hη_x : 0 ≤ η_x) (hη_le : η ≤ η')
    (hη_lt : ((m - 1 : ℕ) : ℝ) * η_x + η < η') :
    ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞)
      (fun q : P × ExpWeightedMap η_x X ↦
        (ExpWeightedMap.castLE hη_le).comp
          (expWeightedMultCLM F (hF.of_le (by exact_mod_cast hm)) hM₁ hF_x q.1 q.2 η)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel] at hη_lt ⊢
  have hη₁_lt : (n : ℝ) * η_x < η' - η := by linarith
  have hF_c1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hm)
  obtain ⟨⟨M_df, hM_df, hM_df_bd⟩, _⟩ := hbdd_uc 1 le_rfl (Nat.succ_le_succ (Nat.zero_le n))
  have hDF_bd : ∀ q : P × X, ‖fderiv ℝ F q‖ ≤ M_df := fun q ↦ by
    simpa [norm_iteratedFDeriv_one] using hM_df_bd q
  have hDF_cd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (m := (n : ℕ)) (by exact_mod_cast le_rfl)
  have hDF_nem := contDiff_bddNemytskii_lift (hF_c1.continuous_fderiv one_ne_zero)
    hDF_cd (iteratedFDeriv_fderiv_bdd_uc hbdd_uc) hM_df hDF_bd hη_x
    (sub_nonneg.2 hη_le) hη₁_lt
  let compInr : ((P × X) →L[ℝ] W) →L[ℝ] (X →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ X (P × X) W).flip (ContinuousLinearMap.inr ℝ P X)
  let postMult : ExpWeightedMap (η' - η) ((P × X) →L[ℝ] W) →L[ℝ]
      (ExpWeightedMap η X →L[ℝ] ExpWeightedMap η' W) :=
    (multWeightedCLM (show (η' - η) + η ≤ η' by linarith)).comp
      (mapExpWeightedCLM (η' - η) compInr)
  have hcomp := postMult.contDiff.comp hDF_nem
  have hfun_eq : (postMult ∘ bddNemytskii (fderiv ℝ F) (hF_c1.continuous_fderiv one_ne_zero)
      hDF_bd (sub_nonneg.2 hη_le) (η_x := η_x)) =
      fun q : P × ExpWeightedMap η_x X ↦
        (ExpWeightedMap.castLE hη_le).comp
          (expWeightedMultCLM F hF_c1 hM₁ hF_x q.1 q.2 η) := by
    ext q w t
    simp only [Function.comp_apply, postMult, ContinuousLinearMap.comp_apply,
      multWeightedCLM_apply, mapExpWeightedCLM_apply, bddNemytskii_apply,
      ExpWeightedMap.castLE_apply, expWeightedMultCLM_apply, compInr,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.inr_apply]
    have hslice : HasFDerivAt (fun x' : X ↦ F (q.1, x'))
        ((fderiv ℝ F (q.1, q.2 t)).comp (ContinuousLinearMap.inr ℝ P X)) (q.2 t) :=
      (hF_c1.differentiable one_ne_zero (q.1, q.2 t)).hasFDerivAt.comp (q.2 t)
        (hasFDerivAt_prodMk_right q.1 (q.2 t))
    rw [hslice.fderiv]
    rfl
  rwa [← hfun_eq]

end SuperpositionRegularity

/-! ### Part 3: Positive and hypothesis-sharpness `[Nontrivial]` superposition witnesses -/

section SuperpositionWitnesses

private lemma sin_cos_iteratedFDeriv_norm_le_one :
    ∀ k : ℕ, (∀ s : ℝ, ‖iteratedFDeriv ℝ k Real.sin s‖ ≤ 1) ∧
      (∀ s : ℝ, ‖iteratedFDeriv ℝ k Real.cos s‖ ≤ 1)
  | 0 => ⟨fun s ↦ by simpa [norm_iteratedFDeriv_zero] using Real.abs_sin_le_one s,
      fun s ↦ by simpa [norm_iteratedFDeriv_zero] using Real.abs_cos_le_one s⟩
  | k + 1 => by
      obtain ⟨hsin, hcos⟩ := sin_cos_iteratedFDeriv_norm_le_one k
      let idCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
      have hid_norm : ‖idCLM‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
        simp [idCLM]
      have hfderiv_sin : fderiv ℝ Real.sin = idCLM ∘ Real.cos := by
        refine funext fun s ↦ ContinuousLinearMap.ext fun x ↦ ?_
        have hd := (Real.hasDerivAt_sin s).hasFDerivAt
        rw [hd.fderiv]
        simp [idCLM, mul_comm]
      have hfderiv_cos : fderiv ℝ Real.cos = (-idCLM) ∘ Real.sin := by
        refine funext fun s ↦ ContinuousLinearMap.ext fun x ↦ ?_
        have hd := (Real.hasDerivAt_cos s).hasFDerivAt
        rw [hd.fderiv]
        simp [idCLM, mul_comm]
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · rw [← norm_iteratedFDeriv_fderiv, hfderiv_sin]
        exact (idCLM.norm_iteratedFDeriv_comp_left Real.contDiff_cos.contDiffAt
          (x := s) (n := k) le_top).trans
          ((mul_le_mul hid_norm (hcos s) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      · rw [← norm_iteratedFDeriv_fderiv, hfderiv_cos]
        have hneg_norm : ‖-idCLM‖ ≤ 1 := (norm_neg idCLM).le.trans hid_norm
        exact ((-idCLM).norm_iteratedFDeriv_comp_left Real.contDiff_sin.contDiffAt
          (x := s) (n := k) le_top).trans
          ((mul_le_mul hneg_norm (hsin s) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- **Positive `[Nontrivial]` superposition witness**: on any nontrivial real normed space `X`,
whenever `0 ≤ η_x` and `(m : ℝ) * η_x < η'` (`1 ≤ m`), there exists a bounded nonlinear $C^\infty$
map `F : X × X → X` whose Nemytskii operator `X × ExpWeightedMap η_x X → ExpWeightedMap η' X` is
`ContDiff ℝ m` and takes a nonzero value on `X × ExpWeightedMap η_x X`. -/
theorem exists_nontrivial_contDiff_expWeightedSuperposition_witness
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {m : ℕ} (hm : 1 ≤ m) {η_x η' : ℝ} (hη₀ : 0 ≤ η_x) (hη_lt : (m : ℝ) * η_x < η') :
    ∃ N_op : (X × ExpWeightedMap η_x X) → ExpWeightedMap η' X,
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) N_op ∧
      N_op 0 = 0 ∧
      ∃ q : X × ExpWeightedMap η_x X, ExpWeightedMap.evalZeroCLM η' X (N_op q) ≠ 0 := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
  let v₀ : X := (‖u₀‖⁻¹ : ℝ) • u₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  obtain ⟨φ, hφ_norm, hφ_raw⟩ := exists_dual_vector ℝ v₀ (by simp [hv₀_norm])
  have hφ_v₀ : φ v₀ = 1 := by simpa [hv₀_norm] using hφ_raw
  let proj : (X × X) →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.fst ℝ X X)
  have hproj_norm : ‖proj‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    rw [one_mul]
    calc ‖proj q‖ = ‖φ q.1‖ := rfl
      _ ≤ ‖φ‖ * ‖q.1‖ := φ.le_opNorm q.1
      _ = ‖q.1‖ := by rw [hφ_norm, one_mul]
      _ ≤ ‖q‖ := norm_fst_le q
  let smulV : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have hsmulV_norm : ‖smulV‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
    simp [smulV, norm_smul, hv₀_norm]
  let F : X × X → X := smulV ∘ Real.sin ∘ proj
  have hF_smooth : ContDiff ℝ ⊤ F :=
    smulV.contDiff.comp (Real.contDiff_sin.comp proj.contDiff)
  have hiter_bdd : ∀ k : ℕ, ∀ q : X × X, ‖iteratedFDeriv ℝ k F q‖ ≤ 1 := fun k q ↦ by
    have hsin_k : ∀ s : ℝ, ‖iteratedFDeriv ℝ k Real.sin s‖ ≤ 1 :=
      (sin_cos_iteratedFDeriv_norm_le_one k).1
    have h1 := smulV.norm_iteratedFDeriv_comp_left
      (Real.contDiff_sin.comp proj.contDiff).contDiffAt (x := q) (n := k) le_top
    have h2 : ‖iteratedFDeriv ℝ k (Real.sin ∘ ⇑proj) q‖ ≤ 1 := by
      rw [proj.iteratedFDeriv_comp_right Real.contDiff_sin q (i := k) le_top]
      calc ‖(iteratedFDeriv ℝ k Real.sin (proj q)).compContinuousLinearMap fun _ ↦ proj‖
          ≤ ‖iteratedFDeriv ℝ k Real.sin (proj q)‖ * ∏ _ : Fin k, ‖proj‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ 1 * 1 := by
            rw [Finset.prod_const]
            exact mul_le_mul (hsin_k _) (pow_le_one₀ (norm_nonneg proj) hproj_norm)
              (pow_nonneg (norm_nonneg proj) _) zero_le_one
        _ = 1 := one_mul 1
    exact h1.trans ((mul_le_mul hsmulV_norm h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hbdd_uc : ∀ k : ℕ, k ≤ m →
      (∃ M ≥ 0, ∀ q : X × X, ‖iteratedFDeriv ℝ k F q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k F) := fun k _ ↦ by
    refine ⟨⟨1, zero_le_one, hiter_bdd k⟩, ?_⟩
    have hcd_k : ContDiff ℝ 1 (iteratedFDeriv ℝ k F) := by
      have hcd_top : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F := hF_smooth.of_le le_top
      exact hcd_top.iteratedFDeriv_right (m := 1) (i := k) (by exact_mod_cast (Nat.add_comm 1 k).le)
    have hDf_k : ∀ q : X × X, ‖fderiv ℝ (iteratedFDeriv ℝ k F) q‖ ≤ ((1 : ℝ≥0) : ℝ) := fun q ↦ by
      rw [NNReal.coe_one, norm_fderiv_iteratedFDeriv]
      exact hiter_bdd (k + 1) q
    exact (lipschitzWith_of_contDiff_one_norm_fderiv_le hcd_k hDf_k).uniformContinuous
  have hη_le : η_x ≤ η' := by
    nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hmax_lt : max 0 ((m : ℝ) * η_x) < η' :=
    max_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) hη_lt
  have hF_m : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F := hF_smooth.of_le le_top
  have hcd := contDiff_expWeightedSuperposition hF_m hbdd_uc hη₀ hη_le hmax_lt
  refine ⟨_, hcd, ?_, ((Real.pi / 2 : ℝ) • v₀, 0), ?_⟩
  · ext t
    simp [F, smulV, proj]
  · simp [F, smulV, proj, map_smul, hφ_v₀, Real.sin_pi_div_two, hv₀_ne]

/-- **Hypothesis-sharpness `[Nontrivial]` witness (necessity of strict weight loss `η_x < η'`)**:
for every `0 < η` and every nontrivial real normed space `X`, there exists a globally bounded
$C^\infty$ map `F : X → X` whose iterated Fréchet derivatives of all orders `k : ℕ` are globally
bounded and uniformly continuous, yet whose same-weight Nemytskii operator
`ExpWeightedMap η X → ExpWeightedMap η X` fails to be Fréchet differentiable at `0`. -/
theorem not_differentiableAt_sameWeight_superposition_of_nontrivial
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {η : ℝ} (hη : 0 < η) :
    ∃ (F : X → X) (hF_cont : Continuous F)
      (hbd : ∀ (γ : ExpWeightedMap η X) (t : ℝ), Real.exp (-η * |t|) * ‖F (γ t)‖ ≤ 1),
      ContDiff ℝ ⊤ F ∧
      (∀ k : ℕ, (∃ M ≥ 0, ∀ x : X, ‖iteratedFDeriv ℝ k F x‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k F)) ∧
      ¬ DifferentiableAt ℝ
        (fun γ : ExpWeightedMap η X ↦
          ExpWeightedMap.mkOfBound (fun t ↦ F (γ t)) (hF_cont.comp (map_continuous γ)) 1 (hbd γ))
        0 := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
  let v₀ : X := (‖u₀‖⁻¹ : ℝ) • u₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  obtain ⟨φ, hφ_norm, hφ_raw⟩ := exists_dual_vector ℝ v₀ (by simp [hv₀_norm])
  have hφ_v₀ : φ v₀ = 1 := by simpa [hv₀_norm] using hφ_raw
  let smulV : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have hsmulV_norm : ‖smulV‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
    simp [smulV, norm_smul, hv₀_norm]
  let F : X → X := smulV ∘ Real.sin ∘ φ
  have hF_smooth : ContDiff ℝ ⊤ F :=
    smulV.contDiff.comp (Real.contDiff_sin.comp φ.contDiff)
  have hF_norm1 : ∀ x : X, ‖F x‖ ≤ 1 := fun x ↦ by
    dsimp only [F, Function.comp_apply, smulV]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
      hv₀_norm, mul_one, Real.norm_eq_abs]
    exact Real.abs_sin_le_one (φ x)
  have hbd : ∀ (γ : ExpWeightedMap η X) (t : ℝ), Real.exp (-η * |t|) * ‖F (γ t)‖ ≤ 1 :=
    fun γ t ↦ by
      have hexp1 : Real.exp (-η * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      calc Real.exp (-η * |t|) * ‖F (γ t)‖
          ≤ 1 * 1 := mul_le_mul hexp1 (hF_norm1 (γ t)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hiter_bdd : ∀ k : ℕ, ∀ x : X, ‖iteratedFDeriv ℝ k F x‖ ≤ 1 := fun k x ↦ by
    have hsin_k : ∀ s : ℝ, ‖iteratedFDeriv ℝ k Real.sin s‖ ≤ 1 :=
      (sin_cos_iteratedFDeriv_norm_le_one k).1
    have h1 := smulV.norm_iteratedFDeriv_comp_left
      (Real.contDiff_sin.comp φ.contDiff).contDiffAt (x := x) (n := k) le_top
    have h2 : ‖iteratedFDeriv ℝ k (Real.sin ∘ ⇑φ) x‖ ≤ 1 := by
      rw [φ.iteratedFDeriv_comp_right Real.contDiff_sin x (i := k) le_top]
      calc ‖(iteratedFDeriv ℝ k Real.sin (φ x)).compContinuousLinearMap fun _ ↦ φ‖
          ≤ ‖iteratedFDeriv ℝ k Real.sin (φ x)‖ * ∏ _ : Fin k, ‖φ‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ 1 * 1 := by
            rw [hφ_norm, Finset.prod_const_one]
            exact mul_le_mul_of_nonneg_right (hsin_k (φ x)) zero_le_one
        _ = 1 := one_mul 1
    exact h1.trans ((mul_le_mul hsmulV_norm h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hiter_all : ∀ k : ℕ, (∃ M ≥ 0, ∀ x : X, ‖iteratedFDeriv ℝ k F x‖ ≤ M) ∧
      UniformContinuous (iteratedFDeriv ℝ k F) := fun k ↦ by
    refine ⟨⟨1, zero_le_one, hiter_bdd k⟩, ?_⟩
    have hcd_k : ContDiff ℝ 1 (iteratedFDeriv ℝ k F) := by
      have hcd_top : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F := hF_smooth.of_le le_top
      exact hcd_top.iteratedFDeriv_right (m := 1) (i := k) (by exact_mod_cast (Nat.add_comm 1 k).le)
    have hDf_k : ∀ x : X, ‖fderiv ℝ (iteratedFDeriv ℝ k F) x‖ ≤ ((1 : ℝ≥0) : ℝ) := fun x ↦ by
      rw [NNReal.coe_one, norm_fderiv_iteratedFDeriv]
      exact hiter_bdd (k + 1) x
    exact (lipschitzWith_of_contDiff_one_norm_fderiv_le hcd_k hDf_k).uniformContinuous
  refine ⟨F, hF_smooth.continuous, hbd, hF_smooth, hiter_all, ?_⟩
  set N_same : ExpWeightedMap η X → ExpWeightedMap η X := fun γ ↦
    ExpWeightedMap.mkOfBound (fun t ↦ F (γ t))
      (hF_smooth.continuous.comp (map_continuous γ)) 1 (hbd γ)
  intro hdiff
  set D₀ : ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X := fderiv ℝ N_same 0
  have hhas : HasFDerivAt N_same D₀ 0 := hdiff.hasFDerivAt
  let γ_ray : ExpWeightedMap η X :=
    ExpWeightedMap.mkOfBound (fun t ↦ Real.exp (η * |t|) • v₀)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).smul continuous_const)
      1 (fun t ↦ by
        rw [norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (Real.exp_nonneg _),
          ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero])
  have hγ_ray_norm : ‖γ_ray‖ ≤ 1 := ExpWeightedMap.norm_mkOfBound_le _ _ _ _
  have hD₀_ray : ∀ t : ℝ, D₀ γ_ray t = Real.exp (η * |t|) • v₀ := fun t ↦ by
    let eval_t : ExpWeightedMap η X →L[ℝ] X :=
      LinearMap.mkContinuous
        { toFun := fun γ ↦ γ t
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        (Real.exp (η * |t|)) (fun γ ↦ γ.norm_apply_le_exp_mul_norm t)
    have hline : HasDerivAt (fun s : ℝ ↦ eval_t (N_same (s • γ_ray))) (D₀ γ_ray t) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • γ_ray) γ_ray 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const γ_ray
      have hhas0 : HasFDerivAt N_same D₀ ((0 : ℝ) • γ_ray) := by
        rwa [zero_smul]
      exact (eval_t.hasFDerivAt.comp ((0 : ℝ) • γ_ray) hhas0).comp_hasDerivAt 0 h1
    have hfun_t : (fun s : ℝ ↦ eval_t (N_same (s • γ_ray))) =
        fun s : ℝ ↦ Real.sin (s * Real.exp (η * |t|)) • v₀ := by
      ext1 s
      simp [eval_t, N_same, F, smulV, γ_ray, map_smul, hφ_v₀, smul_smul]
    rw [hfun_t] at hline
    have hexact : HasDerivAt (fun s : ℝ ↦ Real.sin (s * Real.exp (η * |t|)) • v₀)
        (Real.exp (η * |t|) • v₀) 0 := by
      have hmul : HasDerivAt (fun s : ℝ ↦ s * Real.exp (η * |t|)) (Real.exp (η * |t|)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (η * |t|))
      have hsin := (Real.hasDerivAt_sin ((0 : ℝ) * Real.exp (η * |t|))).comp 0 hmul
      simpa [zero_mul, Real.cos_zero, one_mul] using hsin.smul_const v₀
    exact hline.unique hexact
  have hN0 : N_same 0 = 0 := by
    ext t
    simp [N_same, F, smulV]
  have ho := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hhas)
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1 ho
  set s : ℝ := min (δ / 2) (Real.pi / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
  have hs_lt_δ : ‖s • γ_ray‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    calc s * ‖γ_ray‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hγ_ray_norm hs_pos.le
      _ = s := mul_one s
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ_pos
  have hsmall := hδ_ball (by simpa [dist_zero_right] using hs_lt_δ)
  rw [zero_add, hN0, sub_zero, map_smul] at hsmall
  have hlim_t : Tendsto (fun t : ℝ ↦ s * Real.exp (η * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)).const_mul_atTop hs_pos
  obtain ⟨T₁, hT₁_pos, hT₁_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim_t.eventually_gt_atTop Real.pi)).exists
  have hs0_le : s * Real.exp (η * 0) ≤ Real.pi := by
    rw [mul_zero, Real.exp_zero, mul_one]
    exact (min_le_right _ _).trans (half_le_self Real.pi_pos.le)
  have hivt : Real.pi ∈ (fun t : ℝ ↦ s * Real.exp (η * t)) '' Icc 0 T₁ :=
    intermediate_value_Icc hT₁_pos.le
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        |>.continuousOn)
      ⟨hs0_le, hT₁_gt.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt
  dsimp only at ht₀_eq
  have ht₀_nonneg : 0 ≤ t₀ := ht₀_mem.1
  have hval_t₀ : (N_same (s • γ_ray) - s • D₀ γ_ray) t₀ = (-Real.pi) • v₀ := by
    rw [ExpWeightedMap.sub_apply, ExpWeightedMap.smul_apply, hD₀_ray t₀]
    dsimp only [N_same, F, smulV, γ_ray]
    simp only [Function.comp_apply, ExpWeightedMap.mkOfBound_apply, ExpWeightedMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul, hφ_v₀,
      smul_eq_mul, mul_one, smul_smul, abs_of_nonneg ht₀_nonneg]
    rw [ht₀_eq, Real.sin_pi, zero_smul, zero_sub, neg_smul]
  have hrem_lower : s ≤ ‖N_same (s • γ_ray) - s • D₀ γ_ray‖ := by
    have hexp_t₀ : Real.exp (-η * |t₀|) = s / Real.pi := by
      rw [abs_of_nonneg ht₀_nonneg, neg_mul, Real.exp_neg, eq_div_iff Real.pi_pos.ne', ← ht₀_eq,
        mul_left_comm, inv_mul_cancel₀ (Real.exp_pos (η * t₀)).ne', mul_one]
    have hpt := (N_same (s • γ_ray) - s • D₀ γ_ray).exp_neg_mul_norm_apply_le t₀
    rw [hval_t₀, norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos Real.pi_pos, hexp_t₀, div_mul_cancel₀ _ Real.pi_pos.ne'] at hpt
    exact hpt
  have hupper : ‖N_same (s • γ_ray) - s • D₀ γ_ray‖ ≤ (1 / 2 : ℝ) * s := by
    calc ‖N_same (s • γ_ray) - s • D₀ γ_ray‖ ≤ (1 / 2 : ℝ) * ‖s • γ_ray‖ := hsmall
      _ = (1 / 2 : ℝ) * (s * ‖γ_ray‖) := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      _ ≤ (1 / 2 : ℝ) * (s * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ_ray_norm hs_pos.le) (by norm_num)
      _ = (1 / 2 : ℝ) * s := by ring
  linarith

end SuperpositionWitnesses

end Dynamics
