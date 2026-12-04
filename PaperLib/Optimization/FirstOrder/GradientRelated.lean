module

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Gradient-Related Search Directions and Line-Search Cluster-Point Stationarity

Reusable Hilbert-space infrastructure for Bertsekas's gradient-related search directions and
stationarity of sequential cluster points under exact line minimization and Armijo backtracking
(Bertsekas, *Nonlinear Programming*, Section 1.2, Proposition 1.2.1), proved under standard Lean
axioms:

- `Optimization.IsGradientRelated`: a direction sequence `d : ℕ → E` is gradient-related to an
  iterate sequence `x : ℕ → E` for `f : E → ℝ` when along every subsequence `x ∘ φ → xStar`
  with `∇ f xStar ≠ 0`, the extended-real upper limit
  `limsup_{k → ∞} (⟪∇ f (x (φ k)), d (φ k)⟫_ℝ : EReal)` is strictly negative (avoiding real
  `sInf ∅ = 0` junk values on unbounded sequences).
- Equivalent uniform negative upper-bound characterization
  `Optimization.isGradientRelated_iff_exists_eventually_le_neg`, plus canonical instances for
  steepest descent (`d k = -∇ f (x k)`) and normalized steepest descent
  (`d k = -(‖∇ f (x k)‖⁻¹ • ∇ f (x k))`).
- `Optimization.IsLineMinimizationStep` and `Optimization.IsArmijoBacktrackingStep`, together with
  finite termination `Optimization.exists_isArmijoBacktrackingStep`.
- Cluster-point stationarity `Optimization.gradient_eq_zero_of_mapClusterPt_lineMinimization` and
  `Optimization.gradient_eq_zero_of_mapClusterPt_armijoBacktracking`, valid in arbitrary real
  Hilbert spaces without finite-dimensionality assumptions.
- Sharpness witness `Optimization.exists_armijo_without_backtracking_nonstationary_limit` showing
  that one-sided Armijo decrease with summable steps `α_k = 2^{-(k+2)}` stalls at a nonstationary
  limit without backtracking lower control.

## Main declarations

- `Optimization.IsGradientRelated`, `Optimization.isGradientRelated_def`,
  `Optimization.isGradientRelated_iff`,
  `Optimization.isGradientRelated_iff_exists_eventually_le_neg`,
  `Optimization.IsGradientRelated.exists_eventually_le_neg`,
  `Optimization.isGradientRelated_neg_gradient`,
  `Optimization.isGradientRelated_neg_unit_gradient`.
- `Optimization.IsLineMinimizationStep`, `Optimization.isLineMinimizationStep_def`,
  `Optimization.isLineMinimizationStep_iff`.
- `Optimization.IsArmijoBacktrackingStep`, `Optimization.isArmijoBacktrackingStep_def`,
  `Optimization.isArmijoBacktrackingStep_iff`, `Optimization.exists_isArmijoBacktrackingStep`.
- `Optimization.gradient_eq_zero_of_mapClusterPt_lineMinimization`,
  `Optimization.gradient_eq_zero_of_mapClusterPt_armijoBacktracking`,
  `Optimization.exists_armijo_without_backtracking_nonstationary_limit`.
-/

public section

open Filter Set Topology
open scoped Gradient InnerProductSpace

namespace Optimization

section GradientRelated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A search-direction sequence `d : ℕ → E` is *gradient-related* to an iterate sequence
`x : ℕ → E` for `f : E → ℝ` if along every strictly increasing subsequence `x ∘ φ` converging to a
nonstationary point `xStar` (`∇ f xStar ≠ 0`), the extended-real upper limit of
`⟪∇ f (x (φ k)), d (φ k)⟫_ℝ` is strictly negative. -/
def IsGradientRelated (f : E → ℝ) (x d : ℕ → E) : Prop :=
  ∀ xStar : E, ∇ f xStar ≠ 0 →
    ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xStar) →
      Filter.limsup (fun k : ℕ ↦ ((⟪∇ f (x (φ k)), d (φ k)⟫_ℝ : ℝ) : EReal)) atTop < 0

/-- Definitional equality unfolding `Optimization.IsGradientRelated`. -/
theorem isGradientRelated_def (f : E → ℝ) (x d : ℕ → E) :
    IsGradientRelated f x d =
      (∀ xStar : E, ∇ f xStar ≠ 0 →
        ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xStar) →
          Filter.limsup (fun k : ℕ ↦ ((⟪∇ f (x (φ k)), d (φ k)⟫_ℝ : ℝ) : EReal)) atTop < 0) := by
  rfl

/-- Characterization of `Optimization.IsGradientRelated`. -/
theorem isGradientRelated_iff {f : E → ℝ} {x d : ℕ → E} :
    IsGradientRelated f x d ↔
      ∀ xStar : E, ∇ f xStar ≠ 0 →
        ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xStar) →
          Filter.limsup (fun k : ℕ ↦ ((⟪∇ f (x (φ k)), d (φ k)⟫_ℝ : ℝ) : EReal)) atTop < 0 := by
  rfl

private lemma ereal_limsup_lt_zero_iff {u : ℕ → ℝ} :
    Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop < 0 ↔
      ∃ δ > (0 : ℝ), ∀ᶠ k in atTop, u k ≤ -δ := by
  constructor
  · intro hlt
    obtain ⟨y, hy_lt, hy_zero⟩ := exists_between hlt
    cases y with
    | bot =>
      have hlt' : Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop < ((-1 : ℝ) : EReal) :=
        hy_lt.trans_le bot_le
      have hbot : ∀ᶠ k in atTop, (u k : EReal) < ((-1 : ℝ) : EReal) :=
        eventually_lt_of_limsup_lt hlt'
      refine ⟨1, zero_lt_one, hbot.mono fun k hk ↦ ?_⟩
      have hk' : u k < -1 := EReal.coe_lt_coe_iff.mp hk
      linarith
    | top => exact absurd hy_zero (not_lt_of_gt EReal.zero_lt_top)
    | coe c =>
      have hc0 : c < 0 := EReal.coe_lt_coe_iff.mp hy_zero
      have h_ev : ∀ᶠ k in atTop, (u k : EReal) < (c : EReal) :=
        eventually_lt_of_limsup_lt hy_lt
      refine ⟨-c, by linarith, h_ev.mono fun k hk ↦ ?_⟩
      have hk' : u k < c := EReal.coe_lt_coe_iff.mp hk
      linarith
  · rintro ⟨δ, hδ, h_ev⟩
    have hle : Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop ≤ ((-δ : ℝ) : EReal) :=
      Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
        (h_ev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk)
    exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hδ))

/-- `Optimization.IsGradientRelated` holds if and only if along every subsequence converging to a
nonstationary point, the directional derivatives are eventually bounded above by `-δ` for some
`δ > 0`. -/
theorem isGradientRelated_iff_exists_eventually_le_neg {f : E → ℝ} {x d : ℕ → E} :
    IsGradientRelated f x d ↔
      ∀ xStar : E, ∇ f xStar ≠ 0 →
        ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xStar) →
          ∃ δ > (0 : ℝ), ∀ᶠ k in atTop, ⟪∇ f (x (φ k)), d (φ k)⟫_ℝ ≤ -δ := by
  simp only [isGradientRelated_iff, ereal_limsup_lt_zero_iff]

/-- Extraction of an eventual uniform negative directional-derivative bound along a subsequence
approaching a nonstationary point. -/
theorem IsGradientRelated.exists_eventually_le_neg {f : E → ℝ} {x d : ℕ → E}
    (hgr : IsGradientRelated f x d) {xStar : E} (hne : ∇ f xStar ≠ 0) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    ∃ δ > (0 : ℝ), ∀ᶠ k in atTop, ⟪∇ f (x (φ k)), d (φ k)⟫_ℝ ≤ -δ :=
  isGradientRelated_iff_exists_eventually_le_neg.mp hgr xStar hne φ hφ hlim

private lemma continuous_gradient_of_contDiff {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (∇ f) := by
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcomp :
      (∇ f) = (fun L : E →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ E).symm L) ∘ fderiv ℝ f := by
    ext z
    apply ext_inner_right ℝ
    intro v
    simp only [Function.comp_apply, InnerProductSpace.toDual_symm_apply]
    exact (hf.differentiable one_ne_zero z).hasGradientAt.hasFDerivAt.fderiv.symm ▸ rfl
  rw [hcomp]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hdf

/-- For any `C^1` function `f`, the steepest-descent sequence `d k = -∇ f (x k)` is
gradient-related to `x`. -/
theorem isGradientRelated_neg_gradient {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : ℕ → E) :
    IsGradientRelated f x (fun k ↦ -∇ f (x k)) := by
  rw [isGradientRelated_iff_exists_eventually_le_neg]
  intro xStar hne φ _ hlim
  have hgrad_lim : Tendsto (fun k ↦ ∇ f (x (φ k))) atTop (𝓝 (∇ f xStar)) :=
    ((continuous_gradient_of_contDiff hf).tendsto xStar).comp hlim
  have hnorm_pos : 0 < ‖∇ f xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq_lim : Tendsto (fun k ↦ ‖∇ f (x (φ k))‖ ^ 2) atTop (𝓝 (‖∇ f xStar‖ ^ 2)) :=
    (hgrad_lim.norm).pow 2
  refine ⟨‖∇ f xStar‖ ^ 2 / 2, by positivity, ?_⟩
  filter_upwards [hsq_lim.eventually (Ioi_mem_nhds (half_lt_self hnorm_pos))] with k hk
  simp only [inner_neg_right, real_inner_self_eq_norm_sq]
  linarith

/-- For any `C^1` function `f`, the normalized steepest-descent sequence
`d k = -(‖∇ f (x k)‖⁻¹ • ∇ f (x k))` is gradient-related to `x`. -/
theorem isGradientRelated_neg_unit_gradient {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : ℕ → E) :
    IsGradientRelated f x (fun k ↦ -(‖∇ f (x k)‖⁻¹ • ∇ f (x k))) := by
  rw [isGradientRelated_iff_exists_eventually_le_neg]
  intro xStar hne φ _ hlim
  have hgrad_lim : Tendsto (fun k ↦ ∇ f (x (φ k))) atTop (𝓝 (∇ f xStar)) :=
    ((continuous_gradient_of_contDiff hf).tendsto xStar).comp hlim
  have hnorm_pos : 0 < ‖∇ f xStar‖ := norm_pos_iff.mpr hne
  refine ⟨‖∇ f xStar‖ / 2, by positivity, ?_⟩
  filter_upwards [(hgrad_lim.norm).eventually (Ioi_mem_nhds (half_lt_self hnorm_pos))] with k hk
  have hnk_pos : 0 < ‖∇ f (x (φ k))‖ := lt_trans (half_pos hnorm_pos) hk
  have hnk_ne : ‖∇ f (x (φ k))‖ ≠ 0 := hnk_pos.ne'
  simp only [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcalc : ‖∇ f (x (φ k))‖⁻¹ * ‖∇ f (x (φ k))‖ ^ 2 = ‖∇ f (x (φ k))‖ := by
    field_simp [hnk_ne]
  rw [hcalc]
  linarith

end GradientRelated

/-! ### Exact Line-Minimization and Armijo Backtracking Rules -/

section LineMinimization

variable {E : Type*} [Add E] [SMul ℝ E]

/-- Exact line-minimization rule at `(x, d)`: `α ≥ 0` minimizes `β ↦ f (x + β • d)` over
`[0, ∞)`. -/
def IsLineMinimizationStep (f : E → ℝ) (x d : E) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ β : ℝ, 0 ≤ β → f (x + α • d) ≤ f (x + β • d)

/-- Definitional equality unfolding `Optimization.IsLineMinimizationStep`. -/
theorem isLineMinimizationStep_def (f : E → ℝ) (x d : E) (α : ℝ) :
    IsLineMinimizationStep f x d α =
      (0 ≤ α ∧ ∀ β : ℝ, 0 ≤ β → f (x + α • d) ≤ f (x + β • d)) := by
  rfl

/-- Characterization of `Optimization.IsLineMinimizationStep`. -/
theorem isLineMinimizationStep_iff {f : E → ℝ} {x d : E} {α : ℝ} :
    IsLineMinimizationStep f x d α ↔
      0 ≤ α ∧ ∀ β : ℝ, 0 ≤ β → f (x + α • d) ≤ f (x + β • d) := by
  rfl

end LineMinimization

section ClusterStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Armijo backtracking step rule with initial trial step `s`, contraction factor `β`, and
sufficient-decrease parameter `σ`: `α = β ^ m * s` for the smallest `m : ℕ` satisfying Armijo
sufficient decrease. -/
def IsArmijoBacktrackingStep (f : E → ℝ) (s β σ : ℝ) (x d : E) (α : ℝ) : Prop :=
  ∃ m : ℕ, α = β ^ m * s ∧
    f (x + α • d) ≤ f x + σ * α * ⟪∇ f x, d⟫_ℝ ∧
    ∀ j < m, f x + σ * (β ^ j * s) * ⟪∇ f x, d⟫_ℝ < f (x + (β ^ j * s) • d)

/-- Definitional equality unfolding `Optimization.IsArmijoBacktrackingStep`. -/
theorem isArmijoBacktrackingStep_def (f : E → ℝ) (s β σ : ℝ) (x d : E) (α : ℝ) :
    IsArmijoBacktrackingStep f s β σ x d α =
      (∃ m : ℕ, α = β ^ m * s ∧
        f (x + α • d) ≤ f x + σ * α * ⟪∇ f x, d⟫_ℝ ∧
        ∀ j < m, f x + σ * (β ^ j * s) * ⟪∇ f x, d⟫_ℝ < f (x + (β ^ j * s) • d)) := by
  rfl

/-- Characterization of `Optimization.IsArmijoBacktrackingStep`. -/
theorem isArmijoBacktrackingStep_iff {f : E → ℝ} {s β σ : ℝ} {x d : E} {α : ℝ} :
    IsArmijoBacktrackingStep f s β σ x d α ↔
      ∃ m : ℕ, α = β ^ m * s ∧
        f (x + α • d) ≤ f x + σ * α * ⟪∇ f x, d⟫_ℝ ∧
        ∀ j < m, f x + σ * (β ^ j * s) * ⟪∇ f x, d⟫_ℝ < f (x + (β ^ j * s) • d) := by
  rfl

/-- Finite termination of Armijo backtracking at any differentiable point along a strict descent
direction `⟪∇ f x, d⟫_ℝ < 0`. -/
theorem exists_isArmijoBacktrackingStep {f : E → ℝ} {x d : E} {s β σ : ℝ}
    (hf : DifferentiableAt ℝ f x) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ1 : σ < 1) (hdesc : ⟪∇ f x, d⟫_ℝ < 0) :
    ∃ α > 0, IsArmijoBacktrackingStep f s β σ x d α := by
  classical
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪∇ f x, d⟫_ℝ 0 := by
    have hf0 : DifferentiableAt ℝ f (x + (0 : ℝ) • d) := by simpa using hf
    simpa using Optimization.hasDerivAt_line_eq_inner_gradient (x := x) (d := d) (t := 0) hf0
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • d) - f x)) (𝓝[≠] 0)
      (𝓝 ⟪∇ f x, d⟫_ℝ) := by
    have hs0 := hderiv.tendsto_slope
    have hfun : slope (fun t : ℝ ↦ f (x + t • d)) 0 = fun t : ℝ ↦ t⁻¹ * (f (x + t • d) - f x) := by
      ext t
      simp [slope_def_module, smul_eq_mul]
    rwa [hfun] at hs0
  have hlt_σ : ⟪∇ f x, d⟫_ℝ < σ * ⟪∇ f x, d⟫_ℝ := by nlinarith
  have h_nhds : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (f (x + t • d) - f x) < σ * ⟪∇ f x, d⟫_ℝ :=
    hsl.eventually (Iio_mem_nhds hlt_σ)
  have hpow_zero : Tendsto (fun k : ℕ ↦ β ^ k * s) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const s
  have hpow_pos : ∀ k : ℕ, 0 < β ^ k * s := fun k ↦ mul_pos (pow_pos hβ0 k) hs
  have hpow_nhdsWithin : Tendsto (fun k : ℕ ↦ β ^ k * s) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpow_zero, Filter.Eventually.of_forall fun k ↦ (hpow_pos k).ne'⟩
  obtain ⟨k₀, hk₀⟩ := (hpow_nhdsWithin.eventually h_nhds).exists
  have hex : ∃ k : ℕ, f (x + (β ^ k * s) • d) ≤ f x + σ * (β ^ k * s) * ⟪∇ f x, d⟫_ℝ := by
    refine ⟨k₀, ?_⟩
    have hpos := hpow_pos k₀
    have hk₀' : (β ^ k₀ * s)⁻¹ * (f (x + (β ^ k₀ * s) • d) - f x) < σ * ⟪∇ f x, d⟫_ℝ := hk₀
    have hmul := mul_lt_mul_of_pos_left hk₀' hpos
    rw [mul_inv_cancel_left₀ hpos.ne'] at hmul
    linarith
  let m := Nat.find hex
  refine ⟨β ^ m * s, hpow_pos m, m, rfl, Nat.find_spec hex, fun j hj ↦ ?_⟩
  exact lt_of_not_ge (Nat.find_min hex hj)

private lemma exists_strictMono_tendsto_of_mapClusterPt {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {xStar : X} (hcluster : MapClusterPt xStar atTop x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  classical
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, dist (x n) xStar < 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simpa [Metric.mem_ball] using hcluster.frequently (Metric.ball_mem_nhds xStar hpos)
  have h0 : ∃ n : ℕ, dist (x n) xStar < 1 / (((0 : ℕ) : ℝ) + 1) := (hfreq 0).exists
  have hstep : ∀ (k prev : ℕ),
      ∃ n : ℕ, prev < n ∧ dist (x n) xStar < 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    intro k prev
    obtain ⟨n, hn_ge, hn_dist⟩ := Filter.frequently_atTop.mp (hfreq (k + 1)) (prev + 1)
    exact ⟨n, Nat.lt_of_succ_le hn_ge, hn_dist⟩
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (Classical.choose h0)
    (fun m prev ↦ Classical.choose (hstep m prev)) k
  have hφ_lt : ∀ k, φ k < φ (k + 1) := fun k ↦ (Classical.choose_spec (hstep k (φ k))).1
  have hφ_dist : ∀ k, dist (x (φ k)) xStar < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec h0
    | succ m => exact (Classical.choose_spec (hstep m (φ m))).2
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_lt, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hφ_dist k).le) hinv

private lemma tendsto_sub_succ_zero_of_antitone_subseq {u : ℕ → ℝ} {L : ℝ} (hu : Antitone u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hsub : Tendsto (u ∘ φ) atTop (𝓝 L)) :
    Tendsto (fun n ↦ u n - u (n + 1)) atTop (𝓝 0) := by
  have hfull : Tendsto u atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hsub ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsub (ε / 2) (half_pos hε)
    refine ⟨φ K, fun n hn ↦ ?_⟩
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp hφ.tendsto_atTop n).exists
    let j := max K m
    have hjK : K ≤ j := le_max_left K m
    have hnj : n ≤ φ j := le_trans hm (hφ.monotone (le_max_right K m))
    have h1 : u (φ j) ≤ u n := hu hnj
    have h2 : u n ≤ u (φ K) := hu hn
    have dK := hK K le_rfl
    have dj := hK j hjK
    rw [Real.dist_eq, abs_lt] at dK dj ⊢
    simp only [Function.comp_apply] at dK dj
    constructor <;> linarith
  simpa [sub_self] using hfull.sub (hfull.comp (tendsto_add_atTop_nat 1))

private lemma exists_line_mvt {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x d : E) {t : ℝ} (ht : 0 < t) :
    ∃ θ ∈ Set.Ioo 0 t, f (x + t • d) - f x = t * ⟪∇ f (x + θ • d), d⟫_ℝ := by
  have hdiff : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪∇ f (x + u • d), d⟫_ℝ u :=
    fun u ↦ Optimization.hasDerivAt_line_eq_inner_gradient (hf.differentiable one_ne_zero _)
  have hcont : ContinuousOn (fun s : ℝ ↦ f (x + s • d)) (Set.Icc 0 t) :=
    (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ f (x + s • d))
    (fun s ↦ ⟪∇ f (x + s • d), d⟫_ℝ) ht hcont fun u _ ↦ hdiff u
  refine ⟨θ, hθ, ?_⟩
  have hne : t ≠ 0 := ht.ne'
  simp only [sub_zero, zero_smul, add_zero] at hslope
  field_simp [hne] at hslope
  linarith

/-- **Exact Line-Minimization Cluster-Point Stationarity**: if `f` is `C^1`, `d` is
gradient-related to `x` and bounded along convergent subsequences, and every iterate updates by
exact line minimization `x (k + 1) = x k + α k • d k`, then every cluster point `xStar` of `x`
is stationary (`∇ f xStar = 0`). -/
theorem gradient_eq_zero_of_mapClusterPt_lineMinimization {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ}
    (hf : ContDiff ℝ 1 f) (hgr : IsGradientRelated f x d)
    (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (hmin : ∀ k, IsLineMinimizationStep f (x k) (d k) (α k))
    (hbdd : ∀ y : E, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 y) →
      Bornology.IsBounded (Set.range (d ∘ φ)))
    {xStar : E} (hcluster : MapClusterPt xStar atTop x) :
    ∇ f xStar = 0 := by
  by_contra hne
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hcluster
  obtain ⟨δ, hδ, h_neg⟩ := hgr.exists_eventually_le_neg hne hφ_mono hφ_lim
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp (hbdd xStar φ hφ_mono hφ_lim)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hd_le : ∀ k : ℕ, ‖d (φ k)‖ ≤ M := fun k ↦
    (hM₀ (d (φ k)) ⟨k, rfl⟩).trans (le_max_left M₀ 1)
  have hanti : Antitone (fun n ↦ f (x n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [hstep n]
    simpa using (hmin n).2 0 le_rfl
  have hdiff_zero : Tendsto (fun k ↦ f (x (φ k)) - f (x (φ k + 1))) atTop (𝓝 0) :=
    (tendsto_sub_succ_zero_of_antitone_subseq hanti hφ_mono
      ((hf.continuous.tendsto xStar).comp hφ_lim)).comp hφ_mono.tendsto_atTop
  have hgrad_cont : ContinuousAt (∇ f) xStar :=
    (continuous_gradient_of_contDiff hf).continuousAt
  obtain ⟨r, hr_pos, hr_grad⟩ := Metric.continuousAt_iff.mp hgrad_cont (δ / (4 * M)) (by positivity)
  let t : ℝ := r / (2 * M)
  have ht_pos : 0 < t := by positivity
  have hx_near : ∀ᶠ k in atTop, dist (x (φ k)) xStar < r / 2 :=
    hφ_lim.eventually (Metric.ball_mem_nhds xStar (half_pos hr_pos))
  have hdrop_small : ∀ᶠ k in atTop, f (x (φ k)) - f (x (φ k + 1)) < t * δ / 2 :=
    hdiff_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨k, ⟨hk_neg, hk_near⟩, hk_small⟩ := ((h_neg.and hx_near).and hdrop_small).exists
  obtain ⟨θ, hθ, hmvt⟩ := exists_line_mvt hf (x (φ k)) (d (φ k)) ht_pos
  have hdist_θ : dist (x (φ k) + θ • d (φ k)) xStar < r := by
    calc dist (x (φ k) + θ • d (φ k)) xStar
      _ ≤ dist (x (φ k) + θ • d (φ k)) (x (φ k)) + dist (x (φ k)) xStar :=
          dist_triangle _ _ _
      _ = ‖θ • d (φ k)‖ + dist (x (φ k)) xStar := by simp [dist_eq_norm]
      _ = θ * ‖d (φ k)‖ + dist (x (φ k)) xStar := by
          rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
      _ < t * M + r / 2 := by
          have h1 : θ * ‖d (φ k)‖ ≤ t * M :=
            mul_le_mul hθ.2.le (hd_le k) (norm_nonneg _) ht_pos.le
          linarith
      _ = r := by dsimp [t]; field_simp [hM_pos.ne']; ring
  have hg1 : ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ < δ / (4 * M) := by
    simpa [dist_eq_norm] using hr_grad hdist_θ
  have hg2 : ‖∇ f (x (φ k)) - ∇ f xStar‖ < δ / (4 * M) := by
    simpa [dist_eq_norm] using hr_grad (lt_trans hk_near (half_lt_self hr_pos))
  have hdiff_grad : ⟪∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k)), d (φ k)⟫_ℝ ≤ δ / 2 := by
    calc ⟪∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k)), d (φ k)⟫_ℝ
      _ ≤ ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k))‖ * ‖d (φ k)‖ :=
          real_inner_le_norm _ _
      _ ≤ (‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ + ‖∇ f (x (φ k)) - ∇ f xStar‖) * M := by
          have htri : ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k))‖ ≤
              ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ + ‖∇ f (x (φ k)) - ∇ f xStar‖ := by
            calc ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k))‖
              _ ≤ ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ +
                  ‖∇ f xStar - ∇ f (x (φ k))‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ +
                  ‖∇ f (x (φ k)) - ∇ f xStar‖ := by
                  rw [norm_sub_rev (∇ f xStar)]
          exact mul_le_mul htri (hd_le k) (norm_nonneg _) (by positivity)
      _ ≤ (δ / (4 * M) + δ / (4 * M)) * M :=
          mul_le_mul_of_nonneg_right (add_le_add hg1.le hg2.le) hM_pos.le
      _ = δ / 2 := by field_simp [hM_pos.ne']; ring
  have hinner_θ : ⟪∇ f (x (φ k) + θ • d (φ k)), d (φ k)⟫_ℝ ≤ -δ / 2 := by
    have hsplit : ⟪∇ f (x (φ k) + θ • d (φ k)), d (φ k)⟫_ℝ =
        ⟪∇ f (x (φ k)), d (φ k)⟫_ℝ +
          ⟪∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k)), d (φ k)⟫_ℝ := by
      rw [inner_sub_left]; ring
    linarith
  have hmin_le : f (x (φ k + 1)) ≤ f (x (φ k) + t • d (φ k)) := by
    rw [hstep (φ k)]
    exact (hmin (φ k)).2 t ht_pos.le
  have hdrop_ge : t * δ / 2 ≤ f (x (φ k)) - f (x (φ k + 1)) := by
    have hmvt_le : f (x (φ k) + t • d (φ k)) - f (x (φ k)) ≤ t * (-δ / 2) := by
      rw [hmvt]
      exact mul_le_mul_of_nonneg_left hinner_θ ht_pos.le
    linarith
  linarith

/-- **Armijo Backtracking Cluster-Point Stationarity**: if `f` is `C^1`, `d` is
gradient-related to `x` and bounded along convergent subsequences with `⟪∇ f (x k), d k⟫_ℝ ≤ 0`,
and every iterate updates by Armijo backtracking `x (k + 1) = x k + α k • d k` (`s > 0`,
`β, σ ∈ (0, 1)`), then every cluster point `xStar` of `x` is stationary (`∇ f xStar = 0`). -/
theorem gradient_eq_zero_of_mapClusterPt_armijoBacktracking {f : E → ℝ} {x d : ℕ → E}
    {α : ℕ → ℝ} {s β σ : ℝ} (hf : ContDiff ℝ 1 f) (hs : 0 < s)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hgr : IsGradientRelated f x d)
    (hdesc : ∀ k, ⟪∇ f (x k), d k⟫_ℝ ≤ 0)
    (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (harm : ∀ k, IsArmijoBacktrackingStep f s β σ (x k) (d k) (α k))
    (hbdd : ∀ y : E, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 y) →
      Bornology.IsBounded (Set.range (d ∘ φ)))
    {xStar : E} (hcluster : MapClusterPt xStar atTop x) :
    ∇ f xStar = 0 := by
  by_contra hne
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hcluster
  obtain ⟨δ, hδ, h_neg⟩ := hgr.exists_eventually_le_neg hne hφ_mono hφ_lim
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp (hbdd xStar φ hφ_mono hφ_lim)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hd_le : ∀ k : ℕ, ‖d (φ k)‖ ≤ M := fun k ↦
    (hM₀ (d (φ k)) ⟨k, rfl⟩).trans (le_max_left M₀ 1)
  have hα_pos : ∀ n : ℕ, 0 < α n := by
    intro n
    obtain ⟨m, hm_eq, _, _⟩ := harm n
    rw [hm_eq]
    exact mul_pos (pow_pos hβ0 m) hs
  have hanti : Antitone (fun n ↦ f (x n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    obtain ⟨_, _, hle_arm, _⟩ := harm n
    rw [hstep n]
    have hnonpos : σ * α n * ⟪∇ f (x n), d n⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ0 (hα_pos n)).le (hdesc n)
    linarith
  have hdiff_zero : Tendsto (fun k ↦ f (x (φ k)) - f (x (φ k + 1))) atTop (𝓝 0) :=
    (tendsto_sub_succ_zero_of_antitone_subseq hanti hφ_mono
      ((hf.continuous.tendsto xStar).comp hφ_lim)).comp hφ_mono.tendsto_atTop
  have hα_zero : Tendsto (fun k ↦ α (φ k)) atTop (𝓝 0) := by
    have hσδ : 0 < σ * δ := mul_pos hσ0 hδ
    have hdiv : Tendsto (fun k ↦ (f (x (φ k)) - f (x (φ k + 1))) / (σ * δ)) atTop (𝓝 0) := by
      simpa using hdiff_zero.div_const (σ * δ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Filter.Eventually.of_forall fun k ↦ (hα_pos (φ k)).le) ?_
    filter_upwards [h_neg] with k hk_neg
    obtain ⟨_, _, hle_arm, _⟩ := harm (φ k)
    rw [← hstep (φ k)] at hle_arm
    rw [le_div_iff₀ hσδ]
    have hpos_sa : 0 ≤ σ * α (φ k) := mul_nonneg hσ0.le (hα_pos (φ k)).le
    have hmul_neg := mul_le_mul_of_nonneg_left hk_neg hpos_sa
    linarith
  have hgrad_cont : ContinuousAt (∇ f) xStar :=
    (continuous_gradient_of_contDiff hf).continuousAt
  obtain ⟨r, hr_pos, hr_grad⟩ := Metric.continuousAt_iff.mp hgrad_cont
    ((1 - σ) * δ / (4 * M)) (by positivity)
  have hx_near : ∀ᶠ k in atTop, dist (x (φ k)) xStar < r / 2 :=
    hφ_lim.eventually (Metric.ball_mem_nhds xStar (half_pos hr_pos))
  have hα_lt_s : ∀ᶠ k in atTop, α (φ k) < s := hα_zero.eventually (Iio_mem_nhds hs)
  have hα_small : ∀ᶠ k in atTop, (α (φ k) / β) * M < r / 2 := by
    have hlim_step : Tendsto (fun k ↦ (α (φ k) / β) * M) atTop (𝓝 0) := by
      simpa using (hα_zero.div_const β).mul_const M
    exact hlim_step.eventually (Iio_mem_nhds (half_pos hr_pos))
  obtain ⟨k, ⟨⟨hk_neg, hk_near⟩, hk_lt_s⟩, hk_small⟩ :=
    (((h_neg.and hx_near).and hα_lt_s).and hα_small).exists
  obtain ⟨m, hm_eq, _, hm_fail⟩ := harm (φ k)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [pow_zero, one_mul] at hm_eq
      linarith
    · exact hpos
  let αPrev : ℝ := β ^ (m - 1) * s
  have hαPrev_eq : αPrev = α (φ k) / β := by
    dsimp [αPrev]
    rw [hm_eq]
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    conv_rhs => rw [hm1, pow_succ]
    field_simp [hβ0.ne']
  have hαPrev_pos : 0 < αPrev := mul_pos (pow_pos hβ0 _) hs
  have hfail : f (x (φ k)) + σ * αPrev * ⟪∇ f (x (φ k)), d (φ k)⟫_ℝ <
      f (x (φ k) + αPrev • d (φ k)) := hm_fail (m - 1) (Nat.sub_lt hm_pos zero_lt_one)
  obtain ⟨θ, hθ, hmvt⟩ := exists_line_mvt hf (x (φ k)) (d (φ k)) hαPrev_pos
  have hslope_lt : σ * ⟪∇ f (x (φ k)), d (φ k)⟫_ℝ < ⟪∇ f (x (φ k) + θ • d (φ k)), d (φ k)⟫_ℝ := by
    have h1 : αPrev * (σ * ⟪∇ f (x (φ k)), d (φ k)⟫_ℝ) <
        αPrev * ⟪∇ f (x (φ k) + θ • d (φ k)), d (φ k)⟫_ℝ := by linarith
    exact lt_of_mul_lt_mul_left h1 hαPrev_pos.le
  have hdist_θ : dist (x (φ k) + θ • d (φ k)) xStar < r := by
    calc dist (x (φ k) + θ • d (φ k)) xStar
      _ ≤ dist (x (φ k) + θ • d (φ k)) (x (φ k)) + dist (x (φ k)) xStar :=
          dist_triangle _ _ _
      _ = ‖θ • d (φ k)‖ + dist (x (φ k)) xStar := by simp [dist_eq_norm]
      _ = θ * ‖d (φ k)‖ + dist (x (φ k)) xStar := by
          rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
      _ < (α (φ k) / β) * M + r / 2 := by
          have h1 : θ * ‖d (φ k)‖ ≤ αPrev * M :=
            mul_le_mul hθ.2.le (hd_le k) (norm_nonneg _) hαPrev_pos.le
          rw [hαPrev_eq] at h1
          linarith
      _ < r / 2 + r / 2 := by linarith
      _ = r := add_halves r
  have hg1 : ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ < (1 - σ) * δ / (4 * M) := by
    simpa [dist_eq_norm] using hr_grad hdist_θ
  have hg2 : ‖∇ f (x (φ k)) - ∇ f xStar‖ < (1 - σ) * δ / (4 * M) := by
    simpa [dist_eq_norm] using hr_grad (lt_trans hk_near (half_lt_self hr_pos))
  have hdiff_grad : ⟪∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k)), d (φ k)⟫_ℝ ≤
      (1 - σ) * δ / 2 := by
    calc ⟪∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k)), d (φ k)⟫_ℝ
      _ ≤ ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k))‖ * ‖d (φ k)‖ :=
          real_inner_le_norm _ _
      _ ≤ (‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ + ‖∇ f (x (φ k)) - ∇ f xStar‖) * M := by
          have htri : ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k))‖ ≤
              ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ + ‖∇ f (x (φ k)) - ∇ f xStar‖ := by
            calc ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k))‖
              _ ≤ ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ +
                  ‖∇ f xStar - ∇ f (x (φ k))‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖∇ f (x (φ k) + θ • d (φ k)) - ∇ f xStar‖ +
                  ‖∇ f (x (φ k)) - ∇ f xStar‖ := by
                  rw [norm_sub_rev (∇ f xStar)]
          exact mul_le_mul htri (hd_le k) (norm_nonneg _) (by positivity)
      _ ≤ ((1 - σ) * δ / (4 * M) + (1 - σ) * δ / (4 * M)) * M :=
          mul_le_mul_of_nonneg_right (add_le_add hg1.le hg2.le) hM_pos.le
      _ = (1 - σ) * δ / 2 := by field_simp [hM_pos.ne']; ring
  have hlow : (1 - σ) * δ ≤ ⟪∇ f (x (φ k) + θ • d (φ k)) - ∇ f (x (φ k)), d (φ k)⟫_ℝ := by
    rw [inner_sub_left]
    have h1 : (1 - σ) * δ ≤ (σ - 1) * ⟪∇ f (x (φ k)), d (φ k)⟫_ℝ := by nlinarith
    linarith
  have hpos_gap : 0 < (1 - σ) * δ := mul_pos (by linarith) hδ
  linarith

end ClusterStationarity

/-! ### Sharpness without Backtracking Lower Control -/

private lemma grad_half_sq_real (z : ℝ) : ∇ (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) z = z := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) z z := by
    simpa [mul_comm] using (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)
  have hg : HasGradientAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) z z := by
    simpa using hd.hasGradientAt
  exact hg.gradient

/-- Without the backtracking maximality clause in `IsArmijoBacktrackingStep`, a gradient-related
unit-direction method satisfying the one-sided Armijo decrease inequality at every step can
converge to a nonstationary point (`f(t) = t^2 / 2`, `x_k = 1/2 + 2^{-(k+1)} → 1/2`,
`∇ f (1/2) = 1/2 ≠ 0`). -/
theorem exists_armijo_without_backtracking_nonstationary_limit :
    ∃ (f : ℝ → ℝ) (x d : ℕ → ℝ) (α : ℕ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ k, ‖d k‖ = 1) ∧
      IsGradientRelated f x d ∧
      (∀ k, 0 < α k) ∧
      (∀ k, x (k + 1) = x k + α k • d k) ∧
      (∀ k, f (x (k + 1)) ≤ f (x k) + (1 / 2 : ℝ) * α k * ⟪∇ f (x k), d k⟫_ℝ) ∧
      Tendsto x atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∇ f (1 / 2 : ℝ) ≠ 0 := by
  let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1)
  let d : ℕ → ℝ := fun _ ↦ -1
  let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  refine ⟨f, x, d, α, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (contDiff_id.pow 2)
  · intro _; simp [d]
  · rw [isGradientRelated_iff_exists_eventually_le_neg]
    intro xStar _ φ _ _
    refine ⟨1 / 2, by positivity, Filter.Eventually.of_forall fun k ↦ ?_⟩
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ (φ k + 1) := by positivity
    simp only [f, d, x, grad_half_sq_real, RCLike.inner_apply, conj_trivial]
    linarith
  · intro k; dsimp [α]; positivity
  · intro k
    dsimp [x, α, d]
    rw [pow_succ (1 / 2 : ℝ) (k + 1)]
    ring
  · intro k
    dsimp only [f, x, α, d]
    rw [grad_half_sq_real, RCLike.inner_apply, conj_trivial]
    have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hrel : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hrel]
    nlinarith
  · dsimp [x]
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.add hpow
  · rw [grad_half_sq_real]; norm_num

end Optimization
