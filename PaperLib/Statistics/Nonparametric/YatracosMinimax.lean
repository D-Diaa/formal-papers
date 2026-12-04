module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Yatracos Minimum-Distance Estimation, Partitioned Assouad Lower Bounds, and $\ell$-Monotone Risk

This module develops Yatracos sets and the Devroye–Lugosi minimum-distance oracle inequality, the
partitioned total-variation / Hellinger Assouad minimax lower bound for both deterministic and
randomized Markov-kernel estimators, and discrete $\ell$-monotone probability densities together
with the canonical open minimax rate conjecture of Devroye–Reddad (2018/2019).

## Main declarations

- `ProbabilityTheory.l1HalfDist`: half-$\ell^1$ distance `(1 / 2) * ∑' x, |f x - g x|` on
  functions `α → ℝ`, with `Finset`/`Fintype` evaluation, symmetry, triangle inequality, and the
  Scheffé equal-sum identity (`l1HalfDist_eq_tsum_indicator_yatracosSet`).
- `ProbabilityTheory.yatracosSet`, `ProbabilityTheory.yatracosClass`,
  `ProbabilityTheory.yatracosResidual`, `ProbabilityTheory.minimumDistanceIndex`,
  `ProbabilityTheory.minimumDistanceEstimator`: Yatracos witness sets, the Yatracos class of a
  candidate family, empirical residuals, and the Devroye–Lugosi minimum-distance estimator depending
  exclusively on the candidate family, sample size, and sample.
- `ProbabilityTheory.l1HalfDist_minimumDistanceEstimator_le`: Devroye–Lugosi minimum-distance
  oracle inequality on countable discrete probability spaces.
- `ProbabilityTheory.yatracosClass_dichotomy`,
  `ProbabilityTheory.one_le_of_hasVCDimLe_yatracosClass`: Yatracos VC-dimension dichotomy showing
  that every nontrivial Yatracos class shatters a singleton (forcing VC dimension at least `1`).
- `ProbabilityTheory.assouadPiecewiseDensity`, `ProbabilityTheory.assouad_partition_tv_lower_bound`,
  `ProbabilityTheory.assouad_partition_minimaxRisk_lower_bound`: partitioned $L^1$ / Hellinger
  Assouad minimax lower bounds for deterministic estimators and randomized Markov-kernel estimators.
- `ProbabilityTheory.iteratedFwdDiff`, `ProbabilityTheory.IsDiscreteLMonotone`,
  `ProbabilityTheory.discreteLMonotoneClass`, `ProbabilityTheory.discreteLMonotoneMinimaxRisk`,
  `ProbabilityTheory.discreteLMonotoneRate`, `ProbabilityTheory.DiscreteLMonotoneMinimaxConjecture`:
  discrete $\ell$-monotone density classes (`ℓ = 1` nonincreasing, `ℓ = 2` nonincreasing convex),
  tri-regime minimax rate function, and canonical open minimax rate conjecture, plus concrete
  uniform-density and `Bool` Assouad witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators Function

namespace ProbabilityTheory

/-! ### 1. Half-$\ell^1$ Functional, Yatracos Class, and Minimum-Distance Estimator -/

section L1HalfDist

variable {α : Type*}

/-- Half-$\ell^1$ distance $\frac{1}{2} \sum_{x \in \alpha} |f(x) - g(x)|$ between real-valued
functions `f, g : α → ℝ` (equal to `0` when `fun x ↦ |f x - g x|` is not summable). -/
noncomputable def l1HalfDist (f g : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : α, |f x - g x|

/-- Definitional unfolding of `ProbabilityTheory.l1HalfDist`. -/
lemma l1HalfDist_def (f g : α → ℝ) :
    l1HalfDist f g = (1 / 2 : ℝ) * ∑' x : α, |f x - g x| := rfl

/-- On a finite domain, `l1HalfDist f g` reduces to `(1 / 2) * ∑ x, |f x - g x|`. -/
@[simp] theorem l1HalfDist_fintype [Fintype α] (f g : α → ℝ) :
    l1HalfDist f g = (1 / 2 : ℝ) * ∑ x : α, |f x - g x| := by
  rw [l1HalfDist_def, tsum_fintype]

/-- Symmetry of `ProbabilityTheory.l1HalfDist`. -/
theorem l1HalfDist_symm (f g : α → ℝ) : l1HalfDist f g = l1HalfDist g f := by
  simp_rw [l1HalfDist_def, abs_sub_comm]

/-- Self-distance under `ProbabilityTheory.l1HalfDist` vanishes identically. -/
@[simp, grind =] theorem l1HalfDist_self (f : α → ℝ) : l1HalfDist f f = 0 := by
  simp [l1HalfDist_def]

/-- Nonnegativity of `ProbabilityTheory.l1HalfDist`. -/
theorem l1HalfDist_nonneg (f g : α → ℝ) : 0 ≤ l1HalfDist f g := by
  rw [l1HalfDist_def]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ abs_nonneg _)

/-- Triangle inequality for `ProbabilityTheory.l1HalfDist` under summability of the three
coordinatewise functions. -/
theorem l1HalfDist_triangle {f g h : α → ℝ} (hf : Summable f) (hg : Summable g)
    (hh : Summable h) :
    l1HalfDist f h ≤ l1HalfDist f g + l1HalfDist g h := by
  have hfg : Summable fun x ↦ |f x - g x| := (hf.sub hg).abs
  have hgh : Summable fun x ↦ |g x - h x| := (hg.sub hh).abs
  have hfh : Summable fun x ↦ |f x - h x| := (hf.sub hh).abs
  rw [l1HalfDist_def, l1HalfDist_def, l1HalfDist_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑' x, |f x - h x|
      ≤ ∑' x, (|f x - g x| + |g x - h x|) :=
        hfh.tsum_le_tsum (fun x ↦ abs_sub_le (f x) (g x) (h x)) (hfg.add hgh)
    _ = (∑' x, |f x - g x|) + ∑' x, |g x - h x| := hfg.tsum_add hgh

/-- Yatracos set $\{x \in \alpha \mid g(x) < f(x)\}$ separating `f` from `g`. -/
def yatracosSet (f g : α → ℝ) : Set α := { x : α | g x < f x }

/-- Definitional unfolding of `ProbabilityTheory.yatracosSet`. -/
lemma yatracosSet_def (f g : α → ℝ) :
    yatracosSet f g = { x : α | g x < f x } := rfl

/-- Membership characterization for `ProbabilityTheory.yatracosSet`. -/
@[simp, grind =] theorem mem_yatracosSet_iff {f g : α → ℝ} {x : α} :
    x ∈ yatracosSet f g ↔ g x < f x := Iff.rfl

private lemma indicator_yatracosSet_eq_pos_part (f g : α → ℝ) (x : α) :
    (yatracosSet f g).indicator (fun y ↦ f y - g y) x = max 0 (f x - g x) := by
  by_cases hx : x ∈ yatracosSet f g
  · have hlt : g x < f x := mem_yatracosSet_iff.1 hx
    rw [Set.indicator_of_mem hx, max_eq_right (sub_nonneg.2 hlt.le)]
  · have hle : f x ≤ g x := not_lt.1 ((mem_yatracosSet_iff).not.1 hx)
    rw [Set.indicator_of_notMem hx, max_eq_left (sub_nonpos.2 hle)]

private lemma summable_pos_part_sub {f g : α → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable fun x ↦ (yatracosSet f g).indicator (fun y ↦ f y - g y) x :=
  (hf.sub hg).indicator (yatracosSet f g)

private lemma summable_pos_part_sub_symm {f g : α → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable fun x ↦ (yatracosSet g f).indicator (fun y ↦ g y - f y) x :=
  (hg.sub hf).indicator (yatracosSet g f)

private lemma tsum_pos_part_eq_tsum_neg_part {f g : α → ℝ} (hf : Summable f) (hg : Summable g)
    (hsum : ∑' x, f x = ∑' x, g x) :
    ∑' x, (yatracosSet f g).indicator (fun y ↦ f y - g y) x =
      ∑' x, (yatracosSet g f).indicator (fun y ↦ g y - f y) x := by
  have h1 := summable_pos_part_sub hf hg
  have h2 := summable_pos_part_sub_symm hf hg
  have hpt (x : α) :
      (yatracosSet f g).indicator (fun y ↦ f y - g y) x -
          (yatracosSet g f).indicator (fun y ↦ g y - f y) x =
        f x - g x := by
    rw [indicator_yatracosSet_eq_pos_part, indicator_yatracosSet_eq_pos_part]
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]; ring
    · rw [max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]; ring
  have hdiff :
      (∑' x, (yatracosSet f g).indicator (fun y ↦ f y - g y) x) -
          ∑' x, (yatracosSet g f).indicator (fun y ↦ g y - f y) x =
        0 := by
    rw [← h1.tsum_sub h2]
    simp_rw [hpt]
    rw [hf.tsum_sub hg, hsum, sub_self]
  linarith

/-- **Scheffé equal-sum identity**: if `f, g : α → ℝ` are summable with equal total sum
`∑' x, f x = ∑' x, g x`, then `l1HalfDist f g` equals the signed excess on `yatracosSet f g`. -/
theorem l1HalfDist_eq_tsum_indicator_yatracosSet {f g : α → ℝ} (hf : Summable f) (hg : Summable g)
    (hsum : ∑' x, f x = ∑' x, g x) :
    l1HalfDist f g = ∑' x, (yatracosSet f g).indicator (fun y ↦ f y - g y) x := by
  have h1 := summable_pos_part_sub hf hg
  have h2 := summable_pos_part_sub_symm hf hg
  have hpt (x : α) :
      |f x - g x| =
        (yatracosSet f g).indicator (fun y ↦ f y - g y) x +
          (yatracosSet g f).indicator (fun y ↦ g y - f y) x := by
    rw [indicator_yatracosSet_eq_pos_part, indicator_yatracosSet_eq_pos_part]
    rcases le_total (f x) (g x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_left (sub_nonpos.2 h),
        max_eq_right (sub_nonneg.2 h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_right (sub_nonneg.2 h),
        max_eq_left (sub_nonpos.2 h)]; ring
  rw [l1HalfDist_def]
  simp_rw [hpt]
  rw [h1.tsum_add h2, ← tsum_pos_part_eq_tsum_neg_part hf hg hsum]
  ring

/-- **Scheffé eventwise domination**: if `f, g : α → ℝ` are summable with equal total sum, then for
every set `A : Set α`, `|(∑' x, A.indicator f x) - (∑' x, A.indicator g x)| ≤ l1HalfDist f g`. -/
theorem abs_tsum_indicator_sub_le_l1HalfDist {f g : α → ℝ} (hf : Summable f) (hg : Summable g)
    (hsum : ∑' x, f x = ∑' x, g x) (A : Set α) :
    |(∑' x, A.indicator f x) - (∑' x, A.indicator g x)| ≤ l1HalfDist f g := by
  have hAf : Summable (A.indicator f) := hf.indicator A
  have hAg : Summable (A.indicator g) := hg.indicator A
  have hfg1 : Summable fun x ↦ (yatracosSet f g).indicator (fun y ↦ f y - g y) x :=
    summable_pos_part_sub hf hg
  have hgf1 : Summable fun x ↦ (yatracosSet g f).indicator (fun y ↦ g y - f y) x :=
    summable_pos_part_sub_symm hf hg
  have hdiff_eq : (∑' x, A.indicator f x) - (∑' x, A.indicator g x) =
      ∑' x, A.indicator (fun y ↦ f y - g y) x := by
    rw [← hAf.tsum_sub hAg]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have hle_pos : ∑' x, A.indicator (fun y ↦ f y - g y) x ≤ l1HalfDist f g := by
    rw [l1HalfDist_eq_tsum_indicator_yatracosSet hf hg hsum]
    refine ((hf.sub hg).indicator A).tsum_le_tsum (fun x ↦ ?_) hfg1
    rw [indicator_yatracosSet_eq_pos_part]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]; exact le_max_right 0 _
    · rw [Set.indicator_of_notMem hx]; exact le_max_left 0 _
  have hle_neg : -(∑' x, A.indicator (fun y ↦ f y - g y) x) ≤ l1HalfDist f g := by
    have hneg_eq : -(∑' x, A.indicator (fun y ↦ f y - g y) x) =
        ∑' x, A.indicator (fun y ↦ g y - f y) x := by
      rw [← tsum_neg]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hneg_eq, l1HalfDist_symm, l1HalfDist_eq_tsum_indicator_yatracosSet hg hf hsum.symm]
    refine ((hg.sub hf).indicator A).tsum_le_tsum (fun x ↦ ?_) hgf1
    rw [indicator_yatracosSet_eq_pos_part]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]; exact le_max_right 0 _
    · rw [Set.indicator_of_notMem hx]; exact le_max_left 0 _
  rw [hdiff_eq]
  exact abs_le.2 ⟨by linarith, hle_pos⟩

end L1HalfDist

/-! ### 2. Yatracos Class, Minimum-Distance Estimator, and Oracle Inequality -/

section YatracosOracle

/-- The **Yatracos class** $\mathcal{A}_\Theta = \{\{x : f_\theta(x) > f_{\theta'}(x)\} :
\theta \ne \theta' \in \Theta\}$ generated by a candidate family `cand : Θ → α → ℝ`. -/
def yatracosClass {Θ α : Type*} (cand : Θ → α → ℝ) : Set (Set α) :=
  { A | ∃ θ θ' : Θ, θ ≠ θ' ∧ A = yatracosSet (cand θ) (cand θ') }

/-- Definitional unfolding of `ProbabilityTheory.yatracosClass`. -/
lemma yatracosClass_def {Θ α : Type*} (cand : Θ → α → ℝ) :
    yatracosClass cand =
      { A | ∃ θ θ' : Θ, θ ≠ θ' ∧ A = yatracosSet (cand θ) (cand θ') } := rfl

/-- Membership characterization for `ProbabilityTheory.yatracosClass`. -/
@[simp, grind =] theorem mem_yatracosClass_iff {Θ α : Type*} {cand : Θ → α → ℝ} {A : Set α} :
    A ∈ yatracosClass cand ↔ ∃ θ θ' : Θ, θ ≠ θ' ∧ A = yatracosSet (cand θ) (cand θ') :=
  Iff.rfl

/-- Empirical Yatracos residual $\Delta(\theta) := \sup_{A \in \mathcal{A}_\Theta}
\bigl|\sum_{x \in A} \mathrm{cand}(\theta, x) - \hat{\mu}_n(A)\bigr|$ measuring the worst-case
discrepancy between `cand θ` and the empirical measure `empiricalFiniteMeasure sample` over the
Yatracos class `yatracosClass cand`. -/
noncomputable def yatracosResidual {Θ α : Type*} [MeasurableSpace α] {n : ℕ}
    (cand : Θ → α → ℝ) (sample : Fin n → α) (θ : Θ) : ℝ :=
  sSup ((fun A : Set α ↦
    |(∑' x, A.indicator (cand θ) x) -
      (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A|) ''
    yatracosClass cand)

/-- Definitional unfolding of `ProbabilityTheory.yatracosResidual`. -/
lemma yatracosResidual_def {Θ α : Type*} [MeasurableSpace α] {n : ℕ}
    (cand : Θ → α → ℝ) (sample : Fin n → α) (θ : Θ) :
    yatracosResidual cand sample θ =
      sSup ((fun A : Set α ↦
        |(∑' x, A.indicator (cand θ) x) -
          (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A|) ''
        yatracosClass cand) := rfl

private lemma yatracosResidual_nonneg {Θ α : Type*} [MeasurableSpace α] {n : ℕ}
    (cand : Θ → α → ℝ) (sample : Fin n → α) (θ : Θ) :
    0 ≤ yatracosResidual cand sample θ :=
  Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _

private lemma bddAbove_yatracosResidual_image {Θ α : Type*} [MeasurableSpace α] {n : ℕ}
    (cand : Θ → α → ℝ) (sample : Fin n → α) {θ : Θ} (hcand_sum : Summable (cand θ)) :
    BddAbove ((fun A : Set α ↦
      |(∑' x, A.indicator (cand θ) x) -
        (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A|) ''
      yatracosClass cand) := by
  refine ⟨(∑' x, |cand θ x|) + 1, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  have hA_abs : |∑' x, A.indicator (cand θ) x| ≤ ∑' x, |cand θ x| := by
    calc |∑' x, A.indicator (cand θ) x|
        = ‖∑' x, A.indicator (cand θ) x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' x, ‖A.indicator (cand θ) x‖ :=
          norm_tsum_le_tsum_norm (hcand_sum.indicator A).norm
      _ ≤ ∑' x, |cand θ x| :=
          ((hcand_sum.indicator A).norm).tsum_le_tsum
            (fun x ↦ by rw [Real.norm_eq_abs]; by_cases hx : x ∈ A <;> simp [hx])
            hcand_sum.abs
  have hμ_nn : 0 ≤ (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A :=
    measureReal_nonneg
  have hμ_le : (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact measureReal_le_one
  have habs := abs_sub_le (∑' x, A.indicator (cand θ) x) 0
    ((TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A)
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hμ_nn] at habs
  linarith

lemma exists_minimumDistanceIndex {Θ α : Type*} [MeasurableSpace α] [Nonempty Θ]
    (cand : Θ → α → ℝ) (n : ℕ) (sample : Fin n → α) (hn : 0 < n) :
    ∃ θ : Θ, ∀ θ' : Θ,
      yatracosResidual cand sample θ ≤ yatracosResidual cand sample θ' + 3 / (2 * (n : ℝ)) := by
  have hpos : (0 : ℝ) < 3 / (2 * (n : ℝ)) := by positivity
  set S : Set ℝ := (fun θ : Θ ↦ yatracosResidual cand sample θ) '' Set.univ
  have hne : S.Nonempty := Set.univ_nonempty.image _
  have hbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact yatracosResidual_nonneg cand sample θ⟩
  obtain ⟨y, ⟨θ, _, hy⟩, hlt⟩ := Real.lt_sInf_add_pos hne hpos
  refine ⟨θ, fun θ' ↦ ?_⟩
  have hle : sInf S ≤ yatracosResidual cand sample θ' := csInf_le hbdd ⟨θ', Set.mem_univ θ', rfl⟩
  linarith

/-- Near-minimizing index $\hat{\theta}_n \in \Theta$ selected solely from `(cand, n, sample)` so
that $\Delta(\hat{\theta}_n) \le \inf_{\theta'} \Delta(\theta') + \frac{3}{2 n}$ when `0 < n`
(falling back to `Classical.arbitrary Θ` when `n = 0`). Crucially, `minimumDistanceIndex` does not
depend on the unknown true density `f`. -/
noncomputable def minimumDistanceIndex {Θ α : Type*} [MeasurableSpace α] [Nonempty Θ]
    (cand : Θ → α → ℝ) (n : ℕ) (sample : Fin n → α) : Θ :=
  if hn : 0 < n then (exists_minimumDistanceIndex cand n sample hn).choose
  else Classical.arbitrary Θ

/-- Definitional characterization of `minimumDistanceIndex` for `0 < n`: it satisfies the
$\frac{3}{2 n}$-near-optimality property for `yatracosResidual`. -/
theorem yatracosResidual_minimumDistanceIndex_le {Θ α : Type*} [MeasurableSpace α] [Nonempty Θ]
    (cand : Θ → α → ℝ) {n : ℕ} (hn : 0 < n) (sample : Fin n → α) (θ' : Θ) :
    yatracosResidual cand sample (minimumDistanceIndex cand n sample) ≤
      yatracosResidual cand sample θ' + 3 / (2 * (n : ℝ)) := by
  rw [minimumDistanceIndex, dite_eq_left_of_eq_true (eq_true hn)]
  exact (exists_minimumDistanceIndex cand n sample hn).choose_spec θ'

/-- At `n = 0`, `minimumDistanceIndex` returns `Classical.arbitrary Θ`. -/
@[simp] theorem minimumDistanceIndex_zero {Θ α : Type*} [MeasurableSpace α] [Nonempty Θ]
    (cand : Θ → α → ℝ) (sample : Fin 0 → α) :
    minimumDistanceIndex cand 0 sample = Classical.arbitrary Θ := by
  rw [minimumDistanceIndex, dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))]

/-- The **Devroye–Lugosi minimum-distance density estimator**
`cand (minimumDistanceIndex cand n sample)`, depending solely on the candidate family `cand`,
sample size `n`, and sample `sample : Fin n → α`. -/
noncomputable def minimumDistanceEstimator {Θ α : Type*} [MeasurableSpace α] [Nonempty Θ]
    (cand : Θ → α → ℝ) (n : ℕ) (sample : Fin n → α) : α → ℝ :=
  cand (minimumDistanceIndex cand n sample)

/-- Definitional unfolding of `ProbabilityTheory.minimumDistanceEstimator`. -/
lemma minimumDistanceEstimator_def {Θ α : Type*} [MeasurableSpace α] [Nonempty Θ]
    (cand : Θ → α → ℝ) (n : ℕ) (sample : Fin n → α) :
    minimumDistanceEstimator cand n sample = cand (minimumDistanceIndex cand n sample) := rfl

private lemma count_withDensity_ofReal_real_apply {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_sum : Summable f)
    (hf_tot : ∑' x, f x = 1) (A : Set α) :
    (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)).real A = ∑' x, A.indicator f x := by
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hfin : (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)) univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count' Measurable.of_discrete,
      ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum, hf_tot, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    isProbabilityMeasure_iff.2 hfin
  rw [withDensity_real_apply _ hA, ← lintegral_indicator hA,
    lintegral_count' Measurable.of_discrete]
  have hind_eq : (fun x ↦ A.indicator (fun y ↦ ENNReal.ofReal (f y)) x) =
      fun x ↦ ENNReal.ofReal (A.indicator f x) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hnn_ind : ∀ x, 0 ≤ A.indicator f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn x) x
  rw [hind_eq, ← ENNReal.ofReal_tsum_of_nonneg hnn_ind (hf_sum.indicator A),
    ENNReal.toReal_ofReal (tsum_nonneg hnn_ind)]

private lemma bddAbove_empirical_yatracos_discrepancy {Θ α : Type*} [MeasurableSpace α]
    {n : ℕ} (cand : Θ → α → ℝ) (sample : Fin n → α) (μ : Measure α) [IsFiniteMeasure μ] :
    BddAbove ((fun A : Set α ↦
      |(TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A - μ.real A|) ''
      yatracosClass cand) := by
  refine ⟨1 + μ.real univ, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  have h1 : (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact measureReal_le_one
  have h2 : μ.real A ≤ μ.real univ := measureReal_mono (subset_univ A)
  have habs := abs_sub_le
    ((TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A) 0 (μ.real A)
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg measureReal_nonneg] at habs
  linarith

private lemma abs_tsum_indicator_sub_measureReal_le {Θ α : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {n : ℕ} (cand : Θ → α → ℝ)
    (sample : Fin n → α) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_sum : Summable f)
    (hf_tot : ∑' x, f x = 1) (θ : Θ) (hcand_sum : Summable (cand θ))
    (hcand_tot : ∑' x, cand θ x = 1) {A : Set α} (hA : A ∈ yatracosClass cand) :
    let μ := Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)
    let empDiscrep := sSup ((fun B : Set α ↦
      |(TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real B - μ.real B|) ''
      yatracosClass cand)
    |(∑' x, A.indicator (cand θ) x) -
        (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A| ≤
      l1HalfDist (cand θ) f + empDiscrep := by
  intro μ empDiscrep
  have hfin : μ univ = 1 := by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count' Measurable.of_discrete,
      ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum, hf_tot, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_iff.2 hfin
  have hμA : μ.real A = ∑' x, A.indicator f x :=
    count_withDensity_ofReal_real_apply hf_nn hf_sum hf_tot A
  have h1 : |(∑' x, A.indicator (cand θ) x) - μ.real A| ≤ l1HalfDist (cand θ) f := by
    rw [hμA]
    exact abs_tsum_indicator_sub_le_l1HalfDist hcand_sum hf_sum (hcand_tot.trans hf_tot.symm) A
  have h2 : |μ.real A - (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A| ≤
      empDiscrep := by
    rw [abs_sub_comm]
    exact le_csSup (bddAbove_empirical_yatracos_discrepancy cand sample μ) ⟨A, hA, rfl⟩
  have htri := abs_sub_le (∑' x, A.indicator (cand θ) x) (μ.real A)
    ((TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A)
  linarith

/-- **Devroye–Lugosi Minimum-Distance Oracle Inequality**: on a discrete probability space, for any
`0 < n`, any normalized summable candidate family `cand : Θ → α → ℝ` (`∑' x, cand θ x = 1`), and any
unknown true probability mass function `f : α → ℝ` with induced measure
`μ_f := Measure.count.withDensity (fun x ↦ ENNReal.ofReal (f x))`, for every `sample : Fin n → α`:
`l1HalfDist (minimumDistanceEstimator cand n sample) f ≤
  3 * (⨅ θ : Θ, l1HalfDist (cand θ) f) +
  2 * sSup ((fun A ↦ |(empiricalFiniteMeasure sample).real A - μ_f.real A|) '' yatracosClass cand) +
  3 / (2 * n)`. -/
theorem l1HalfDist_minimumDistanceEstimator_le {Θ α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Nonempty Θ] {n : ℕ} (hn : 0 < n) {cand : Θ → α → ℝ}
    (hcand_sum : ∀ θ, Summable (cand θ))
    (hcand_tot : ∀ θ, ∑' x, cand θ x = 1) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_sum : Summable f) (hf_tot : ∑' x, f x = 1) (sample : Fin n → α) :
    let μ := Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)
    l1HalfDist (minimumDistanceEstimator cand n sample) f ≤
      3 * (⨅ θ : Θ, l1HalfDist (cand θ) f) +
        2 * sSup ((fun A : Set α ↦
          |(TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A - μ.real A|) ''
          yatracosClass cand) +
        3 / (2 * (n : ℝ)) := by
  intro μ
  set θhat : Θ := minimumDistanceIndex cand n sample
  set empDiscrep : ℝ := sSup ((fun A : Set α ↦
    |(TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A - μ.real A|) ''
    yatracosClass cand)
  have hfin : μ univ = 1 := by
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count' Measurable.of_discrete,
      ← ENNReal.ofReal_tsum_of_nonneg hf_nn hf_sum, hf_tot, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_iff.2 hfin
  have hstep : ∀ θ : Θ,
      l1HalfDist (cand θhat) f ≤
        3 * l1HalfDist (cand θ) f + 2 * empDiscrep + 3 / (2 * (n : ℝ)) := by
    intro θ
    by_cases hθ : θ = θhat
    · rw [hθ]
      have h0 : 0 ≤ l1HalfDist (cand θhat) f := l1HalfDist_nonneg _ _
      have h1 : 0 ≤ empDiscrep :=
        Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
      have h2 : (0 : ℝ) ≤ 3 / (2 * (n : ℝ)) := by positivity
      linarith
    · set A : Set α := yatracosSet (cand θhat) (cand θ)
      have hA_mem : A ∈ yatracosClass cand := ⟨θhat, θ, Ne.symm hθ, rfl⟩
      have htri : l1HalfDist (cand θhat) f ≤
          l1HalfDist (cand θ) f + l1HalfDist (cand θhat) (cand θ) := by
        calc l1HalfDist (cand θhat) f
            ≤ l1HalfDist (cand θhat) (cand θ) + l1HalfDist (cand θ) f :=
              l1HalfDist_triangle (hcand_sum θhat) (hcand_sum θ) hf_sum
          _ = l1HalfDist (cand θ) f + l1HalfDist (cand θhat) (cand θ) := add_comm _ _
      have hscheffe : l1HalfDist (cand θhat) (cand θ) =
          |(∑' x, A.indicator (cand θhat) x) - (∑' x, A.indicator (cand θ) x)| := by
        have hsub_eq : (∑' x, A.indicator (cand θhat) x) - (∑' x, A.indicator (cand θ) x) =
            ∑' x, A.indicator (fun y ↦ cand θhat y - cand θ y) x := by
          rw [← ((hcand_sum θhat).indicator A).tsum_sub ((hcand_sum θ).indicator A)]
          refine tsum_congr fun x ↦ ?_
          by_cases hx : x ∈ A <;> simp [hx]
        have heq := l1HalfDist_eq_tsum_indicator_yatracosSet (hcand_sum θhat) (hcand_sum θ)
          ((hcand_tot θhat).trans (hcand_tot θ).symm)
        have hnn : 0 ≤ ∑' x, A.indicator (fun y ↦ cand θhat y - cand θ y) x :=
          heq ▸ l1HalfDist_nonneg (cand θhat) (cand θ)
        rw [heq, hsub_eq, abs_of_nonneg hnn]
      have h1 : |(∑' x, A.indicator (cand θhat) x) -
          (TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A| ≤
          yatracosResidual cand sample θhat :=
        le_csSup (bddAbove_yatracosResidual_image cand sample (hcand_sum θhat))
          ⟨A, hA_mem, rfl⟩
      have h2 : yatracosResidual cand sample θhat ≤
          yatracosResidual cand sample θ + 3 / (2 * (n : ℝ)) :=
        yatracosResidual_minimumDistanceIndex_le cand hn sample θ
      have h3 : yatracosResidual cand sample θ ≤ l1HalfDist (cand θ) f + empDiscrep := by
        refine csSup_le ⟨_, ⟨A, hA_mem, rfl⟩⟩ ?_
        rintro _ ⟨B, hB, rfl⟩
        exact abs_tsum_indicator_sub_measureReal_le cand sample hf_nn hf_sum hf_tot θ
          (hcand_sum θ) (hcand_tot θ) hB
      have h4 : |(TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A -
          (∑' x, A.indicator (cand θ) x)| ≤ l1HalfDist (cand θ) f + empDiscrep := by
        rw [abs_sub_comm]
        exact abs_tsum_indicator_sub_measureReal_le cand sample hf_nn hf_sum hf_tot θ
          (hcand_sum θ) (hcand_tot θ) hA_mem
      have hdiff_split := abs_sub_le (∑' x, A.indicator (cand θhat) x)
        ((TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A)
        (∑' x, A.indicator (cand θ) x)
      linarith
  have hci : (1 / 3 : ℝ) * (l1HalfDist (cand θhat) f - 2 * empDiscrep - 3 / (2 * (n : ℝ))) ≤
      ⨅ θ : Θ, l1HalfDist (cand θ) f := by
    refine le_ciInf fun θ ↦ ?_
    linarith [hstep θ]
  change l1HalfDist (cand θhat) f ≤ 3 * (⨅ θ : Θ, l1HalfDist (cand θ) f) + 2 * empDiscrep +
    3 / (2 * (n : ℝ))
  linarith

/-- **Yatracos VC-Dimension Dichotomy**: for any normalized candidate family `cand : Θ → α → ℝ`,
either `yatracosClass cand ⊆ {∅}` (so all Yatracos empirical discrepancies vanish identically), or
`yatracosClass cand` contains two nonempty disjoint sets `A₁, A₂`, which implies
`∃ x : α, ShattersSet (yatracosClass cand) {x}`. -/
theorem yatracosClass_dichotomy {Θ α : Type*} {cand : Θ → α → ℝ}
    (hcand_sum : ∀ θ, Summable (cand θ)) (hcand_tot : ∀ θ, ∑' x, cand θ x = 1) :
    yatracosClass cand ⊆ {∅} ∨
      ∃ A₁ ∈ yatracosClass cand, ∃ A₂ ∈ yatracosClass cand,
        A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧
          ∃ x : α, ShattersSet (yatracosClass cand) {x} := by
  by_cases hsub : yatracosClass cand ⊆ {∅}
  · exact Or.inl hsub
  · right
    rw [Set.not_subset] at hsub
    obtain ⟨A₁, hA₁_mem, hA₁_ne⟩ := hsub
    have hA₁_empty_ne : A₁ ≠ ∅ := by simpa using hA₁_ne
    obtain ⟨θ, θ', hne, rfl⟩ := mem_yatracosClass_iff.1 hA₁_mem
    set A₁' := yatracosSet (cand θ) (cand θ')
    set A₂' := yatracosSet (cand θ') (cand θ)
    have hA₁_mem' : A₁' ∈ yatracosClass cand := ⟨θ, θ', hne, rfl⟩
    have hA₂_mem : A₂' ∈ yatracosClass cand := ⟨θ', θ, Ne.symm hne, rfl⟩
    have hA₁_ne_empty : A₁'.Nonempty := Set.nonempty_iff_ne_empty.2 hA₁_empty_ne
    have hdisj : Disjoint A₁' A₂' := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : cand θ' x < cand θ x := mem_yatracosSet_iff.1 hx1
      have h2 : cand θ x < cand θ' x := mem_yatracosSet_iff.1 hx2
      linarith
    have hA₂_ne' : A₂'.Nonempty := by
      by_contra hA₂_empty
      rw [Set.not_nonempty_iff_eq_empty] at hA₂_empty
      have hle : ∀ x, cand θ' x ≤ cand θ x := fun x ↦ by
        by_contra hgt
        push Not at hgt
        have hx : x ∈ A₂' := mem_yatracosSet_iff.2 hgt
        rw [hA₂_empty] at hx
        exact hx
      obtain ⟨x₀, hx₀⟩ := hA₁_ne_empty
      have hx₀_lt : cand θ' x₀ < cand θ x₀ := mem_yatracosSet_iff.1 hx₀
      have hsum_lt : ∑' x, cand θ' x < ∑' x, cand θ x :=
        (hcand_sum θ').tsum_lt_tsum hle hx₀_lt (hcand_sum θ)
      rw [hcand_tot θ', hcand_tot θ] at hsum_lt
      exact lt_irrefl 1 hsum_lt
    obtain ⟨x₀, hx₀⟩ := hA₁_ne_empty
    have hx₀_notin : x₀ ∉ A₂' := Set.disjoint_left.1 hdisj hx₀
    have hshat : ShattersSet (yatracosClass cand) {x₀} := by
      intro T hT
      rcases Set.subset_singleton_iff_eq.1 hT with rfl | rfl
      · refine ⟨A₂', hA₂_mem, Set.eq_empty_iff_forall_notMem.2 fun y ⟨hy1, hy2⟩ ↦ ?_⟩
        rw [Set.mem_singleton_iff.1 hy1] at hy2
        exact hx₀_notin hy2
      · refine ⟨A₁', hA₁_mem', Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.2 hx₀)⟩
    exact ⟨A₁', hA₁_mem', A₂', hA₂_mem, Set.nonempty_iff_ne_empty.2 hA₁_empty_ne, hA₂_ne', hdisj,
      x₀, hshat⟩

/-- When `yatracosClass cand ⊆ {∅}`, the Yatracos empirical discrepancy over `yatracosClass cand`
vanishes identically for every sample and measure. -/
theorem empirical_yatracos_discrepancy_eq_zero_of_subset_empty {Θ α : Type*} [MeasurableSpace α]
    {n : ℕ} (cand : Θ → α → ℝ) (hsub : yatracosClass cand ⊆ {∅}) (sample : Fin n → α)
    (μ : Measure α) :
    sSup ((fun A : Set α ↦
      |(TauCeti.Probability.empiricalFiniteMeasure sample : Measure α).real A - μ.real A|) ''
      yatracosClass cand) = 0 := by
  refine le_antisymm ?_ (Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _)
  rcases (yatracosClass cand).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨A, hA, rfl⟩
    have hA0 : A = ∅ := Set.mem_singleton_iff.1 (hsub hA)
    simp [hA0]

/-- If `yatracosClass cand` is not contained in `{∅}` and has finite VC dimension `HasVCDimLe _ d`,
then necessarily `1 ≤ d`. -/
theorem one_le_of_hasVCDimLe_yatracosClass {Θ α : Type*} {cand : Θ → α → ℝ}
    (hcand_sum : ∀ θ, Summable (cand θ)) (hcand_tot : ∀ θ, ∑' x, cand θ x = 1)
    (hne : ¬ yatracosClass cand ⊆ {∅}) {d : ℕ} (hvc : HasVCDimLe (yatracosClass cand) d) :
    1 ≤ d := by
  by_contra! hd
  have hd0 : d = 0 := by omega
  subst hd0
  rcases yatracosClass_dichotomy hcand_sum hcand_tot with hsub | ⟨_, _, _, _, _, _, _, x, hshat⟩
  · exact hne hsub
  · have hcard : ({x} : Finset α).card = 0 + 1 := Finset.card_singleton x
    have hnot : ¬ ShattersSet (yatracosClass cand) (({x} : Finset α) : Set α) := hvc {x} hcard
    rw [Finset.coe_singleton] at hnot
    exact hnot hshat

end YatracosOracle

/-! ### 3. Partitioned $L^1$ / Total-Variation Assouad Hellinger Lower Bound -/

section AssouadPartition

/-- Piecewise density $f_\theta : \alpha \to \mathbb{R}$ associated with a pairwise disjoint family
of parts `A : Fin r → Set α`, background function `g₀ : α → ℝ` on `(⋃ i, A i)ᶜ`, and binary
coordinate perturbations `g : Fin r → Bool → α → ℝ`. -/
noncomputable def assouadPiecewiseDensity {α : Type*} {r : ℕ} (A : Fin r → Set α) (g₀ : α → ℝ)
    (g : Fin r → Bool → α → ℝ) (θ : Fin r → Bool) (x : α) : ℝ :=
  let _ := Classical.propDecidable
  if hx : ∃ i : Fin r, x ∈ A i then g hx.choose (θ hx.choose) x else g₀ x

/-- Definitional unfolding of `ProbabilityTheory.assouadPiecewiseDensity`. -/
lemma assouadPiecewiseDensity_def {α : Type*} {r : ℕ} (A : Fin r → Set α) (g₀ : α → ℝ)
    (g : Fin r → Bool → α → ℝ) (θ : Fin r → Bool) (x : α) :
    assouadPiecewiseDensity A g₀ g θ x =
      let _ := Classical.propDecidable
      if hx : ∃ i : Fin r, x ∈ A i then g hx.choose (θ hx.choose) x else g₀ x := rfl

/-- Evaluation of `assouadPiecewiseDensity` inside part `A i` when `A` is pairwise disjoint. -/
theorem assouadPiecewiseDensity_of_mem_part {α : Type*} {r : ℕ} {A : Fin r → Set α}
    (hdisj : Pairwise (Disjoint on A)) (g₀ : α → ℝ) (g : Fin r → Bool → α → ℝ)
    (θ : Fin r → Bool) {i : Fin r} {x : α} (hx : x ∈ A i) :
    assouadPiecewiseDensity A g₀ g θ x = g i (θ i) x := by
  have hex : ∃ j : Fin r, x ∈ A j := ⟨i, hx⟩
  rw [assouadPiecewiseDensity_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) hex.choose_spec hx
  rw [heq]

/-- Evaluation of `assouadPiecewiseDensity` outside `⋃ i, A i`. -/
@[simp] theorem assouadPiecewiseDensity_of_notMem {α : Type*} {r : ℕ} (A : Fin r → Set α)
    (g₀ : α → ℝ) (g : Fin r → Bool → α → ℝ) (θ : Fin r → Bool) {x : α}
    (hx : x ∉ ⋃ i : Fin r, A i) :
    assouadPiecewiseDensity A g₀ g θ x = g₀ x := by
  have hnot : ¬ ∃ i : Fin r, x ∈ A i := fun ⟨i, hi⟩ ↦ hx (Set.mem_iUnion.2 ⟨i, hi⟩)
  rw [assouadPiecewiseDensity_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- Agreement of `assouadPiecewiseDensity` at `θ` and `hypercubeFlip θ i` outside part `A i`. -/
theorem assouadPiecewiseDensity_hypercubeFlip_eq_of_notMem {α : Type*} {r : ℕ}
    {A : Fin r → Set α} (hdisj : Pairwise (Disjoint on A)) (g₀ : α → ℝ)
    (g : Fin r → Bool → α → ℝ) (θ : Fin r → Bool) {i : Fin r} {x : α} (hx : x ∉ A i) :
    assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x = assouadPiecewiseDensity A g₀ g θ x := by
  by_cases hU : x ∈ ⋃ j : Fin r, A j
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
    have hji : j ≠ i := fun h ↦ hx (h ▸ hj)
    rw [assouadPiecewiseDensity_of_mem_part hdisj g₀ g (hypercubeFlip θ i) hj,
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ hj, hypercubeFlip_of_ne θ hji]
  · rw [assouadPiecewiseDensity_of_notMem A g₀ g (hypercubeFlip θ i) hU,
      assouadPiecewiseDensity_of_notMem A g₀ g θ hU]

private lemma isProbabilityMeasure_count_withDensity_finite {α : Type*} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_tot : ∑' x, f x = 1) :
    IsProbabilityMeasure (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine isProbabilityMeasure_iff.2 ?_
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count' Measurable.of_discrete,
    ← ENNReal.ofReal_tsum_of_nonneg hf_nn Summable.of_finite, hf_tot, ENNReal.ofReal_one]

private lemma count_withDensity_real_singleton_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (x : α) :
    (Measure.count.withDensity fun y ↦ ENNReal.ofReal (f y)).real {x} = f x := by
  classical
  have := Fintype.ofFinite α
  rw [withDensity_real_apply _ (measurableSet_singleton x),
    ← lintegral_indicator (measurableSet_singleton x),
    lintegral_count' Measurable.of_discrete, tsum_fintype]
  have hsum : ∑ a : α, ({x} : Set α).indicator (fun y ↦ ENNReal.ofReal (f y)) a =
      ENNReal.ofReal (f x) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · intro hx; simp at hx
  rw [hsum, ENNReal.toReal_ofReal (hf_nn x)]

private lemma sum_hypercube_ennreal {d : ℕ} (j : Fin d) (f : (Fin d → Bool) → ℝ≥0∞) :
    (∑ u : Fin d → Bool, f u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false),
        (f u + f (hypercubeFlip u j)) := by
  set H₀ := Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)
  set H₁ := Finset.univ.filter (fun u : Fin d → Bool ↦ ¬ u j = false)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin d → Bool ↦ u j = false) f).symm
  have hbij : ∑ v ∈ H₁, f v = ∑ u ∈ H₀, f (hypercubeFlip u j) := by
    refine (Finset.sum_nbij' (fun u ↦ hypercubeFlip u j) (fun v ↦ hypercubeFlip v j)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro u hu
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; simp [hu]
    · intro v hv
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Bool.not_eq_false] at hv; simp [hv]
    · exact fun u _ ↦ hypercubeFlip_hypercubeFlip u j
    · exact fun v _ ↦ hypercubeFlip_hypercubeFlip v j
    · exact fun _ _ ↦ rfl
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma two_mul_card_filter_false_ennreal {d : ℕ} (j : Fin d) :
    (2 : ℝ≥0∞) * (Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)).card =
      ((2 ^ d : ℕ) : ℝ≥0∞) := by
  have h := sum_hypercube_ennreal j (fun _ ↦ (1 : ℝ≥0∞))
  have hrhs : (∑ _u ∈ Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false),
      ((1 : ℝ≥0∞) + 1)) =
      2 * (Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)).card := by
    rw [Finset.sum_const, nsmul_eq_mul, one_add_one_eq_two, mul_comm]
  rw [show (∑ _u : Fin d → Bool, (1 : ℝ≥0∞)) = ((2 ^ d : ℕ) : ℝ≥0∞) by simp, hrhs] at h
  exact h.symm

private lemma one_sub_pow_le_nat_mul_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (n : ℕ) :
    1 - β ^ n ≤ (n : ℝ) * (1 - β) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast; rw [pow_succ]
    have hpow : β ^ k ≤ 1 := pow_le_one₀ hβ0 hβ1
    nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 hpow)]

private lemma assouad_partition_ennreal_pair {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {r n : ℕ} (A : Fin r → Set α) (hdisj : Pairwise (Disjoint on A))
    (g₀ : α → ℝ) (g : Fin r → Bool → α → ℝ)
    (hf_nn : ∀ θ x, 0 ≤ assouadPiecewiseDensity A g₀ g θ x)
    (hf_tot : ∀ θ, ∑ x, assouadPiecewiseDensity A g₀ g θ x = 1)
    {β α_sep : ℝ} (hβ : 0 < β) (hα : 0 < α_sep)
    (hhell : ∀ (θ : Fin r → Bool) (i : Fin r),
      β ≤ ∑ x : α, √(assouadPiecewiseDensity A g₀ g θ x *
        assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x))
    (hsep : ∀ (θ : Fin r → Bool) (i : Fin r),
      let _ := Classical.propDecidable
      α_sep ≤ ∑ x ∈ Finset.univ.filter (· ∈ A i),
        |assouadPiecewiseDensity A g₀ g θ x -
          assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x|)
    (i : Fin r) (θ : Fin r → Bool) (Q : (Fin r → Bool) → Measure α)
    (hQ_eq : ∀ θ', Q θ' = Measure.count.withDensity fun x ↦
      ENNReal.ofReal (assouadPiecewiseDensity A g₀ g θ' x))
    (κ : Kernel (Fin n → α) (α → ℝ)) [IsMarkovKernel κ] :
    ENNReal.ofReal ((α_sep / 2 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) ≤
      (∫⁻ sample : Fin n → α,
        (∫⁻ h : α → ℝ,
          ENNReal.ofReal ((1 / 2 : ℝ) * ∑ x ∈ (let _ := Classical.propDecidable;
            Finset.univ.filter (· ∈ A i)), |h x - g i (θ i) x|) ∂(κ sample))
          ∂(Measure.pi fun _ : Fin n ↦ Q θ)) +
        (∫⁻ sample : Fin n → α,
          (∫⁻ h : α → ℝ,
            ENNReal.ofReal ((1 / 2 : ℝ) * ∑ x ∈ (let _ := Classical.propDecidable;
              Finset.univ.filter (· ∈ A i)), |h x - g i (hypercubeFlip θ i i) x|) ∂(κ sample))
            ∂(Measure.pi fun _ : Fin n ↦ Q (hypercubeFlip θ i))) := by
  classical
  let θ' := hypercubeFlip θ i
  have hprob_θ : IsProbabilityMeasure (Q θ) := by
    rw [hQ_eq θ]
    exact isProbabilityMeasure_count_withDensity_finite (hf_nn θ) (by simpa using hf_tot θ)
  have hprob_θ' : IsProbabilityMeasure (Q θ') := by
    rw [hQ_eq θ']
    exact isProbabilityMeasure_count_withDensity_finite (hf_nn θ') (by simpa using hf_tot θ')
  let P0 : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q θ
  let P1 : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q θ'
  have hprob_P0 : IsProbabilityMeasure P0 := inferInstance
  have hprob_P1 : IsProbabilityMeasure P1 := inferInstance
  let L : (α → ℝ) → Bool → ℝ := fun h b ↦
    (1 / 2 : ℝ) * ∑ x ∈ Finset.univ.filter (· ∈ A i), |h x - g i b x|
  have hL_nn : ∀ h b, 0 ≤ L h b := fun h b ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hL_tri : ∀ h : α → ℝ, α_sep / 2 ≤ L h (θ i) + L h (θ' i) := fun h ↦ by
    have hsum_sep : α_sep ≤ ∑ x ∈ Finset.univ.filter (· ∈ A i), |g i (θ i) x - g i (θ' i) x| := by
      refine (hsep θ i).trans_eq (Finset.sum_congr rfl fun x hx ↦ ?_)
      have hxA : x ∈ A i := (Finset.mem_filter.1 hx).2
      rw [assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ hxA,
        assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ' hxA]
    have htri_sum :
        ∑ x ∈ Finset.univ.filter (· ∈ A i), |g i (θ i) x - g i (θ' i) x| ≤
          ∑ x ∈ Finset.univ.filter (· ∈ A i), (|h x - g i (θ i) x| + |h x - g i (θ' i) x|) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [abs_sub_comm (h x) (g i (θ i) x)]
      exact abs_sub_le (g i (θ i) x) (h x) (g i (θ' i) x)
    rw [Finset.sum_add_distrib] at htri_sum
    dsimp only [L]
    linarith
  have hL_meas : ∀ b, Measurable fun h : α → ℝ ↦ L h b := fun b ↦ by
    dsimp only [L]
    exact measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
      continuous_abs.measurable.comp ((measurable_pi_apply x).sub measurable_const))
  have hpair_sample (sample : Fin n → α) :
      min (P0 {sample}) (P1 {sample}) * ENNReal.ofReal (α_sep / 2) ≤
        (∫⁻ h, ENNReal.ofReal (L h (θ i)) ∂(κ sample)) * P0 {sample} +
        (∫⁻ h, ENNReal.ofReal (L h (θ' i)) ∂(κ sample)) * P1 {sample} := by
    have hκ_prob : IsProbabilityMeasure (κ sample) := inferInstance
    have hsum_ge : ENNReal.ofReal (α_sep / 2) ≤
        (∫⁻ h, ENNReal.ofReal (L h (θ i)) ∂(κ sample)) +
        (∫⁻ h, ENNReal.ofReal (L h (θ' i)) ∂(κ sample)) := by
      have hadd := lintegral_add_left (μ := κ sample)
        (ENNReal.measurable_ofReal.comp (hL_meas (θ i))) (fun h ↦ ENNReal.ofReal (L h (θ' i)))
      dsimp only [Function.comp_def] at hadd
      rw [← hadd]
      calc ENNReal.ofReal (α_sep / 2)
          = ∫⁻ _h, ENNReal.ofReal (α_sep / 2) ∂(κ sample) := by simp
        _ ≤ ∫⁻ h, (ENNReal.ofReal (L h (θ i)) + ENNReal.ofReal (L h (θ' i))) ∂(κ sample) := by
            refine lintegral_mono fun h ↦ ?_
            rw [← ENNReal.ofReal_add (hL_nn h (θ i)) (hL_nn h (θ' i))]
            exact ENNReal.ofReal_le_ofReal (hL_tri h)
    calc min (P0 {sample}) (P1 {sample}) * ENNReal.ofReal (α_sep / 2)
        ≤ min (P0 {sample}) (P1 {sample}) *
            ((∫⁻ h, ENNReal.ofReal (L h (θ i)) ∂(κ sample)) +
             (∫⁻ h, ENNReal.ofReal (L h (θ' i)) ∂(κ sample))) := by gcongr
      _ = min (P0 {sample}) (P1 {sample}) * (∫⁻ h, ENNReal.ofReal (L h (θ i)) ∂(κ sample)) +
          min (P0 {sample}) (P1 {sample}) * (∫⁻ h, ENNReal.ofReal (L h (θ' i)) ∂(κ sample)) :=
            mul_add _ _ _
      _ ≤ P0 {sample} * (∫⁻ h, ENNReal.ofReal (L h (θ i)) ∂(κ sample)) +
          P1 {sample} * (∫⁻ h, ENNReal.ofReal (L h (θ' i)) ∂(κ sample)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_left (min_le_left (P0 {sample}) (P1 {sample})) _
            · exact mul_le_mul_left (min_le_right (P0 {sample}) (P1 {sample})) _
      _ = (∫⁻ h, ENNReal.ofReal (L h (θ i)) ∂(κ sample)) * P0 {sample} +
          (∫⁻ h, ENNReal.ofReal (L h (θ' i)) ∂(κ sample)) * P1 {sample} := by
            rw [mul_comm (P0 {sample}), mul_comm (P1 {sample})]
  have hsum_sample :
      (∑ sample : Fin n → α, min (P0 {sample}) (P1 {sample})) * ENNReal.ofReal (α_sep / 2) ≤
        (∫⁻ sample, ∫⁻ h, ENNReal.ofReal (L h (θ i)) ∂(κ sample) ∂P0) +
        (∫⁻ sample, ∫⁻ h, ENNReal.ofReal (L h (θ' i)) ∂(κ sample) ∂P1) := by
    rw [lintegral_fintype, lintegral_fintype, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun sample _ ↦ hpair_sample sample
  have haff_ge : β ≤ hellingerAffinity (Q θ) (Q θ') := by
    rw [hellingerAffinity_eq_sum_sqrt]
    refine (hhell θ i).trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [hQ_eq θ, hQ_eq θ', count_withDensity_real_singleton_finite (hf_nn θ) x,
      count_withDensity_real_singleton_finite (hf_nn θ') x]
  have haff_le : hellingerAffinity (Q θ) (Q θ') ≤ 1 := hellingerAffinity_le_one _ _
  have hβ_le_one : β ≤ 1 := haff_ge.trans haff_le
  have htv_le : probTvDist P0 P1 ≤ √(2 * (n : ℝ) * (1 - β)) := by
    have h1 := probTvDist_pi_le_sqrt_two_mul_one_sub_pow (Q θ) (Q θ') n
    have h2 : 1 - hellingerAffinity (Q θ) (Q θ') ^ n ≤ (n : ℝ) * (1 - β) := by
      have hpow := one_sub_pow_le_nat_mul_one_sub hβ.le hβ_le_one n
      have haff_pow : β ^ n ≤ hellingerAffinity (Q θ) (Q θ') ^ n :=
        pow_le_pow_left₀ hβ.le haff_ge n
      linarith
    refine h1.trans (Real.sqrt_le_sqrt ?_)
    linarith
  have hsum_min_eq :
      ∑ sample : Fin n → α, min (P0 {sample}) (P1 {sample}) =
        ENNReal.ofReal (1 - probTvDist P0 P1) := by
    have htv_eq := probTvDist_eq_one_sub_sum_min P0 P1
    have hmin_eq : ∑ sample : Fin n → α, min (P0.real {sample}) (P1.real {sample}) =
        1 - probTvDist P0 P1 := by linarith
    have hmin_nn : ∀ sample ∈ (Finset.univ : Finset (Fin n → α)),
        0 ≤ min (P0.real {sample}) (P1.real {sample}) :=
      fun _ _ ↦ le_min measureReal_nonneg measureReal_nonneg
    rw [← hmin_eq, ENNReal.ofReal_sum_of_nonneg hmin_nn]
    refine Finset.sum_congr rfl fun sample _ ↦ ?_
    have hm0 : P0 {sample} ≠ ⊤ := measure_ne_top P0 _
    have hm1 : P1 {sample} ≠ ⊤ := measure_ne_top P1 _
    rcases le_total (P0 {sample}) (P1 {sample}) with hle | hle
    · have hle_r : P0.real {sample} ≤ P1.real {sample} := ENNReal.toReal_mono hm1 hle
      rw [min_eq_left hle, min_eq_left hle_r, ofReal_measureReal hm0]
    · have hle_r : P1.real {sample} ≤ P0.real {sample} := ENNReal.toReal_mono hm0 hle
      rw [min_eq_right hle, min_eq_right hle_r, ofReal_measureReal hm1]
  have hbound_le :
      ENNReal.ofReal ((α_sep / 2 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) ≤
        (∑ sample : Fin n → α, min (P0 {sample}) (P1 {sample})) * ENNReal.ofReal (α_sep / 2) := by
    rw [hsum_min_eq, ← ENNReal.ofReal_mul (sub_nonneg.2 (probTvDist_le_one P0 P1)), mul_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (div_nonneg hα.le zero_le_two))
    linarith
  exact hbound_le.trans hsum_sample

private lemma assouad_partition_ennreal_core {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {r n : ℕ} (A : Fin r → Set α) (hdisj : Pairwise (Disjoint on A))
    (g₀ : α → ℝ) (g : Fin r → Bool → α → ℝ)
    (hf_nn : ∀ θ x, 0 ≤ assouadPiecewiseDensity A g₀ g θ x)
    (hf_tot : ∀ θ, ∑ x, assouadPiecewiseDensity A g₀ g θ x = 1)
    {β α_sep : ℝ} (hβ : 0 < β) (hα : 0 < α_sep)
    (hhell : ∀ (θ : Fin r → Bool) (i : Fin r),
      β ≤ ∑ x : α, √(assouadPiecewiseDensity A g₀ g θ x *
        assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x))
    (hsep : ∀ (θ : Fin r → Bool) (i : Fin r),
      let _ := Classical.propDecidable
      α_sep ≤ ∑ x ∈ Finset.univ.filter (· ∈ A i),
        |assouadPiecewiseDensity A g₀ g θ x -
          assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x|)
    (Q : (Fin r → Bool) → Measure α)
    (hQ_eq : ∀ θ', Q θ' = Measure.count.withDensity fun x ↦
      ENNReal.ofReal (assouadPiecewiseDensity A g₀ g θ' x))
    (κ : Kernel (Fin n → α) (α → ℝ)) [IsMarkovKernel κ] :
    ENNReal.ofReal ((r : ℝ) * α_sep / 4 * (1 - √(2 * (n : ℝ) * (1 - β)))) ≤
      ⨆ θ : Fin r → Bool,
        ∫⁻ sample : Fin n → α,
          ∫⁻ h : α → ℝ, ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ)) ∂(κ sample)
            ∂(Measure.pi fun _ : Fin n ↦ Q θ) := by
  classical
  have hprob_Q : ∀ θ, IsProbabilityMeasure (Q θ) := fun θ ↦ by
    rw [hQ_eq θ]
    exact isProbabilityMeasure_count_withDensity_finite (hf_nn θ) (by simpa using hf_tot θ)
  let Lpart : Fin r → (α → ℝ) → Bool → ℝ := fun i h b ↦
    (1 / 2 : ℝ) * ∑ x ∈ Finset.univ.filter (· ∈ A i), |h x - g i b x|
  have hLpart_meas : ∀ i b, Measurable fun h : α → ℝ ↦ Lpart i h b := fun i b ↦ by
    dsimp only [Lpart]
    exact measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
      continuous_abs.measurable.comp ((measurable_pi_apply x).sub measurable_const))
  have hl1_ge_sum (θ : Fin r → Bool) (h : α → ℝ) :
      ∑ i : Fin r, ENNReal.ofReal (Lpart i h (θ i)) ≤
        ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [l1HalfDist_fintype]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hdisj_fin : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fun i ↦
        Finset.univ.filter (· ∈ A i) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      exact Set.disjoint_left.1 (hdisj hij) (Finset.mem_filter.1 hxi).2 (Finset.mem_filter.1 hxj).2
    have hrewrite :
        ∑ i : Fin r, ∑ x ∈ Finset.univ.filter (· ∈ A i), |h x - g i (θ i) x| =
          ∑ i : Fin r, ∑ x ∈ Finset.univ.filter (· ∈ A i),
            |h x - assouadPiecewiseDensity A g₀ g θ x| := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      rw [assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (Finset.mem_filter.1 hx).2]
    rw [hrewrite, ← Finset.sum_biUnion hdisj_fin]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  have hcoord : ∀ i : Fin r,
      ((2 ^ r : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((α_sep / 4 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) ≤
        ∑ θ : Fin r → Bool,
          ∫⁻ sample : Fin n → α,
            ∫⁻ h : α → ℝ, ENNReal.ofReal (Lpart i h (θ i)) ∂(κ sample)
              ∂(Measure.pi fun _ : Fin n ↦ Q θ) := fun i ↦ by
    set H₀ := Finset.univ.filter (fun θ : Fin r → Bool ↦ θ i = false)
    rw [sum_hypercube_ennreal i, ← two_mul_card_filter_false_ennreal i]
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal ((α_sep / 4 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) =
        ENNReal.ofReal ((α_sep / 2 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      congr 1; ring
    have hlhs : (2 * (H₀.card : ℝ≥0∞)) *
          ENNReal.ofReal ((α_sep / 4 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) =
        ∑ _θ ∈ H₀, ENNReal.ofReal ((α_sep / 2 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← h2]
      ring
    calc (2 * (H₀.card : ℝ≥0∞)) *
            ENNReal.ofReal ((α_sep / 4 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β))))
        = ∑ _θ ∈ H₀, ENNReal.ofReal ((α_sep / 2 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) := hlhs
      _ ≤ ∑ θ ∈ H₀,
            ((∫⁻ sample, ∫⁻ h, ENNReal.ofReal (Lpart i h (θ i)) ∂(κ sample)
                ∂(Measure.pi fun _ ↦ Q θ)) +
             (∫⁻ sample, ∫⁻ h, ENNReal.ofReal (Lpart i h (hypercubeFlip θ i i)) ∂(κ sample)
                ∂(Measure.pi fun _ ↦ Q (hypercubeFlip θ i)))) := by
            refine Finset.sum_le_sum fun θ _ ↦ ?_
            exact assouad_partition_ennreal_pair A hdisj g₀ g hf_nn hf_tot hβ hα
              hhell hsep i θ Q hQ_eq κ
  set M := ⨆ θ : Fin r → Bool,
    ∫⁻ sample : Fin n → α,
      ∫⁻ h : α → ℝ, ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ)) ∂(κ sample)
        ∂(Measure.pi fun _ : Fin n ↦ Q θ)
  have hmul_eq :
      (r : ℝ≥0∞) * ENNReal.ofReal ((α_sep / 4 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) =
        ENNReal.ofReal ((r : ℝ) * α_sep / 4 * (1 - √(2 * (n : ℝ) * (1 - β)))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
    congr 1; ring
  refine (ENNReal.mul_le_mul_iff_right (by positivity : ((2 ^ r : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).1 ?_
  calc ((2 ^ r : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((r : ℝ) * α_sep / 4 * (1 - √(2 * (n : ℝ) * (1 - β))))
      = ∑ _i : Fin r, ((2 ^ r : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((α_sep / 4 : ℝ) * (1 - √(2 * (n : ℝ) * (1 - β)))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← hmul_eq]; ring
    _ ≤ ∑ i : Fin r, ∑ θ : Fin r → Bool,
          ∫⁻ sample : Fin n → α,
            ∫⁻ h : α → ℝ, ENNReal.ofReal (Lpart i h (θ i)) ∂(κ sample)
              ∂(Measure.pi fun _ : Fin n ↦ Q θ) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ∑ θ : Fin r → Bool, ∑ i : Fin r,
          ∫⁻ sample : Fin n → α,
            ∫⁻ h : α → ℝ, ENNReal.ofReal (Lpart i h (θ i)) ∂(κ sample)
              ∂(Measure.pi fun _ : Fin n ↦ Q θ) := Finset.sum_comm
    _ ≤ ∑ θ : Fin r → Bool,
          ∫⁻ sample : Fin n → α,
            ∫⁻ h : α → ℝ, ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ))
              ∂(κ sample) ∂(Measure.pi fun _ : Fin n ↦ Q θ) := by
          refine Finset.sum_le_sum fun θ _ ↦ ?_
          have hm1 : ∀ i ∈ (Finset.univ : Finset (Fin r)),
              Measurable fun sample : Fin n → α ↦
                ∫⁻ h : α → ℝ, ENNReal.ofReal (Lpart i h (θ i)) ∂(κ sample) := fun i _ ↦
            (ENNReal.measurable_ofReal.comp (hLpart_meas i (θ i))).lintegral_kernel
          have hsum1 := lintegral_finsetSum (μ := Measure.pi fun _ : Fin n ↦ Q θ)
            (Finset.univ : Finset (Fin r)) hm1
          rw [← hsum1]
          refine lintegral_mono fun sample ↦ ?_
          have hsum2 := lintegral_finsetSum (μ := κ sample) (Finset.univ : Finset (Fin r))
            fun i _ ↦ ENNReal.measurable_ofReal.comp (hLpart_meas i (θ i))
          dsimp only [Function.comp_def] at hsum2
          rw [← hsum2]
          exact lintegral_mono fun h ↦ hl1_ge_sum θ h
    _ ≤ ∑ _θ : Fin r → Bool, M := Finset.sum_le_sum fun θ _ ↦
          le_iSup (fun θ' : Fin r → Bool ↦
            ∫⁻ sample : Fin n → α,
              ∫⁻ h : α → ℝ,
                ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ')) ∂(κ sample)
                ∂(Measure.pi fun _ : Fin n ↦ Q θ')) θ
    _ = ((2 ^ r : ℕ) : ℝ≥0∞) * M := by simp

/-- **Partitioned $L^1$ / Total-Variation Assouad Hellinger Lower Bound (deterministic estimator)**:
for a finite discrete space `α`, pairwise disjoint parts `A : Fin r → Set α`, and a binary
hypercube family `f_θ := assouadPiecewiseDensity A g₀ g θ` of probability densities satisfying
pairwise Hellinger affinity `≥ β` and per-part $L^1$ separation `≥ α_sep` along coordinate flips,
every deterministic estimator `est : (Fin n → α) → (α → ℝ)` satisfies
`(r : ℝ) * α_sep / 4 * (1 - √(2 * n * (1 - β))) ≤
  ⨆ θ : Fin r → Bool, ∫ sample, l1HalfDist (est sample) (f_θ) ∂(P_θ^⊗n)`. -/
theorem assouad_partition_tv_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {r n : ℕ} (A : Fin r → Set α) (hdisj : Pairwise (Disjoint on A))
    (g₀ : α → ℝ) (g : Fin r → Bool → α → ℝ)
    (hf_nn : ∀ θ x, 0 ≤ assouadPiecewiseDensity A g₀ g θ x)
    (hf_tot : ∀ θ, ∑ x, assouadPiecewiseDensity A g₀ g θ x = 1)
    {β α_sep : ℝ} (hβ : 0 < β) (hα : 0 < α_sep)
    (hhell : ∀ (θ : Fin r → Bool) (i : Fin r),
      β ≤ ∑ x : α, √(assouadPiecewiseDensity A g₀ g θ x *
        assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x))
    (hsep : ∀ (θ : Fin r → Bool) (i : Fin r),
      let _ := Classical.propDecidable
      α_sep ≤ ∑ x ∈ Finset.univ.filter (· ∈ A i),
        |assouadPiecewiseDensity A g₀ g θ x -
          assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x|)
    (est : (Fin n → α) → (α → ℝ)) :
    (r : ℝ) * α_sep / 4 * (1 - √(2 * (n : ℝ) * (1 - β))) ≤
      ⨆ θ : Fin r → Bool,
        ∫ sample : Fin n → α,
          l1HalfDist (est sample) (assouadPiecewiseDensity A g₀ g θ)
            ∂(Measure.pi fun _ : Fin n ↦
              Measure.count.withDensity fun x ↦
                ENNReal.ofReal (assouadPiecewiseDensity A g₀ g θ x)) := by
  let Q : (Fin r → Bool) → Measure α := fun θ ↦
    Measure.count.withDensity fun x ↦ ENNReal.ofReal (assouadPiecewiseDensity A g₀ g θ x)
  let κ : Kernel (Fin n → α) (α → ℝ) := Kernel.deterministic est (measurable_of_finite est)
  have hcore := assouad_partition_ennreal_core A hdisj g₀ g hf_nn hf_tot hβ hα hhell hsep Q
    (fun _ ↦ rfl) κ
  have hprob_Q : ∀ θ, IsProbabilityMeasure (Q θ) := fun θ ↦
    isProbabilityMeasure_count_withDensity_finite (hf_nn θ) (by simpa using hf_tot θ)
  let R : (Fin r → Bool) → ℝ := fun θ ↦
    ∫ sample : Fin n → α, l1HalfDist (est sample) (assouadPiecewiseDensity A g₀ g θ)
      ∂(Measure.pi fun _ : Fin n ↦ Q θ)
  have hbdd : BddAbove (Set.range R) := Set.Finite.bddAbove (Set.finite_range R)
  have hR_nn : ∀ θ, 0 ≤ R θ := fun θ ↦ integral_nonneg fun _ ↦ l1HalfDist_nonneg _ _
  have hsup_nn : 0 ≤ ⨆ θ : Fin r → Bool, R θ :=
    (hR_nn (fun _ ↦ false)).trans (le_ciSup hbdd (fun _ ↦ false))
  have hl_eq : ∀ θ (sample : Fin n → α),
      ∫⁻ h : α → ℝ, ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ)) ∂(κ sample) =
        ENNReal.ofReal (l1HalfDist (est sample) (assouadPiecewiseDensity A g₀ g θ)) := by
    intro θ sample
    have hmeas_l : Measurable fun h : α → ℝ ↦
        ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      simp_rw [l1HalfDist_fintype]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ ↦
        continuous_abs.measurable.comp ((measurable_pi_apply x).sub measurable_const))
    rw [Kernel.deterministic_apply, lintegral_dirac' _ hmeas_l]
  simp_rw [hl_eq] at hcore
  refine (ENNReal.ofReal_le_ofReal_iff hsup_nn).1 (hcore.trans (iSup_le fun θ ↦ ?_))
  have hint : Integrable (fun sample : Fin n → α ↦
      l1HalfDist (est sample) (assouadPiecewiseDensity A g₀ g θ))
      (Measure.pi fun _ : Fin n ↦ Q θ) := Integrable.of_finite
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ l1HalfDist_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd θ)

/-- **Partitioned $L^1$ / Total-Variation Assouad Hellinger Lower Bound (randomized Markov-kernel
minimax risk)**: under the same hypotheses,
`ENNReal.ofReal ((r : ℝ) * α_sep / 4 * (1 - √(2 * n * (1 - β))))` lower-bounds
`ProbabilityTheory.minimaxRisk` against ALL Markov-kernel estimators
`κ : Kernel (Fin n → α) (α → ℝ)`. -/
theorem assouad_partition_minimaxRisk_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {r n : ℕ} (A : Fin r → Set α) (hdisj : Pairwise (Disjoint on A))
    (g₀ : α → ℝ) (g : Fin r → Bool → α → ℝ)
    (hf_nn : ∀ θ x, 0 ≤ assouadPiecewiseDensity A g₀ g θ x)
    (hf_tot : ∀ θ, ∑ x, assouadPiecewiseDensity A g₀ g θ x = 1)
    {β α_sep : ℝ} (hβ : 0 < β) (hα : 0 < α_sep)
    (hhell : ∀ (θ : Fin r → Bool) (i : Fin r),
      β ≤ ∑ x : α, √(assouadPiecewiseDensity A g₀ g θ x *
        assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x))
    (hsep : ∀ (θ : Fin r → Bool) (i : Fin r),
      let _ := Classical.propDecidable
      α_sep ≤ ∑ x ∈ Finset.univ.filter (· ∈ A i),
        |assouadPiecewiseDensity A g₀ g θ x -
          assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x|) :
    let P : Kernel (Fin r → Bool) (Fin n → α) :=
      Kernel.ofFunOfCountable fun θ ↦
        Measure.pi fun _ : Fin n ↦
          Measure.count.withDensity fun x ↦ ENNReal.ofReal (assouadPiecewiseDensity A g₀ g θ x)
    let ℓ : (Fin r → Bool) → (α → ℝ) → ℝ≥0∞ :=
      fun θ h ↦ ENNReal.ofReal (l1HalfDist h (assouadPiecewiseDensity A g₀ g θ))
    ENNReal.ofReal ((r : ℝ) * α_sep / 4 * (1 - √(2 * (n : ℝ) * (1 - β)))) ≤
      ProbabilityTheory.minimaxRisk ℓ P := by
  intro P ℓ
  refine le_minimaxRisk_iff.2 fun κ hκ ↦ ?_
  let Q : (Fin r → Bool) → Measure α := fun θ ↦
    Measure.count.withDensity fun x ↦ ENNReal.ofReal (assouadPiecewiseDensity A g₀ g θ x)
  have hcore := assouad_partition_ennreal_core A hdisj g₀ g hf_nn hf_tot hβ hα hhell hsep Q
    (fun _ ↦ rfl) κ
  refine hcore.trans (iSup_mono fun θ ↦ ?_)
  have hmeas_l : Measurable (ℓ θ) := by
    dsimp only [ℓ]
    refine ENNReal.measurable_ofReal.comp ?_
    simp_rw [l1HalfDist_fintype]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ ↦
      continuous_abs.measurable.comp ((measurable_pi_apply x).sub measurable_const))
  rw [estimatorRisk_def, Kernel.lintegral_comp _ _ _ hmeas_l]
  rfl

end AssouadPartition

/-! ### 4. Discrete $\ell$-Monotone Densities and Canonical Open Minimax Rate Conjecture -/

section DiscreteLMonotone

/-- Iterated discrete forward difference $\Delta^m f(x)$ on `ℕ → ℝ`, defined recursively by
$\Delta^0 f(x) = f(x)$ and $\Delta^{m + 1} f(x) = \Delta^m f(x + 1) - \Delta^m f(x)$. -/
def iteratedFwdDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, x => f x
  | m + 1, f, x => iteratedFwdDiff m f (x + 1) - iteratedFwdDiff m f x

/-- Definitional base case `iteratedFwdDiff 0 f x = f x`. -/
@[simp, grind =] lemma iteratedFwdDiff_zero (f : ℕ → ℝ) (x : ℕ) :
    iteratedFwdDiff 0 f x = f x := rfl

/-- Definitional step identity
`iteratedFwdDiff (m + 1) f x = iteratedFwdDiff m f (x + 1) - iteratedFwdDiff m f x`. -/
@[simp, grind =] lemma iteratedFwdDiff_succ (m : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    iteratedFwdDiff (m + 1) f x = iteratedFwdDiff m f (x + 1) - iteratedFwdDiff m f x := rfl

/-- Discrete $\ell$-monotonicity predicate on `f : Fin k → ℝ`: `f` is nonnegative everywhere; when
`ℓ = 1`, `f` is nonincreasing (`Antitone f`); when `2 ≤ ℓ`, for every `j < ℓ - 1`, the alternating
forward differences $(-1)^j \Delta^j f$ are nonincreasing and convex on their valid finite index
ranges. -/
def IsDiscreteLMonotone (k ℓ : ℕ) (f : Fin k → ℝ) : Prop :=
  (∀ x : Fin k, 0 ≤ f x) ∧
    (ℓ = 1 → Antitone f) ∧
    (2 ≤ ℓ → ∀ j < ℓ - 1,
      (∀ x : ℕ, (hx : x + 1 + j < k) →
        (-1 : ℝ) ^ j * iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) (x + 1) ≤
          (-1 : ℝ) ^ j * iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) x) ∧
      (∀ x : ℕ, (hx : x + 2 + j < k) →
        0 ≤ (-1 : ℝ) ^ j * iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) x -
          2 * ((-1 : ℝ) ^ j *
            iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) (x + 1)) +
          (-1 : ℝ) ^ j * iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) (x + 2)))

/-- Definitional unfolding of `ProbabilityTheory.IsDiscreteLMonotone`. -/
lemma isDiscreteLMonotone_def (k ℓ : ℕ) (f : Fin k → ℝ) :
    IsDiscreteLMonotone k ℓ f =
      ((∀ x : Fin k, 0 ≤ f x) ∧
        (ℓ = 1 → Antitone f) ∧
        (2 ≤ ℓ → ∀ j < ℓ - 1,
          (∀ x : ℕ, (hx : x + 1 + j < k) →
            (-1 : ℝ) ^ j *
                iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) (x + 1) ≤
              (-1 : ℝ) ^ j *
                iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) x) ∧
          (∀ x : ℕ, (hx : x + 2 + j < k) →
            0 ≤ (-1 : ℝ) ^ j *
                iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) x -
              2 * ((-1 : ℝ) ^ j *
                iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) (x + 1)) +
              (-1 : ℝ) ^ j *
                iteratedFwdDiff j (fun t ↦ if h : t < k then f ⟨t, h⟩ else 0) (x + 2)))) := rfl

/-- Specialization of `IsDiscreteLMonotone` at `ℓ = 1`: nonnegative and nonincreasing
(`Antitone`). -/
@[simp] theorem isDiscreteLMonotone_one_iff (k : ℕ) (f : Fin k → ℝ) :
    IsDiscreteLMonotone k 1 f ↔ (∀ x : Fin k, 0 ≤ f x) ∧ Antitone f := by
  simp [IsDiscreteLMonotone]

/-- Specialization of `IsDiscreteLMonotone` at `ℓ = 2`: nonnegative, nonincreasing (`Antitone`),
and discrete convex (`0 ≤ f x - 2 * f (x + 1) + f (x + 2)`). -/
@[simp] theorem isDiscreteLMonotone_two_iff (k : ℕ) (f : Fin k → ℝ) :
    IsDiscreteLMonotone k 2 f ↔
      (∀ x : Fin k, 0 ≤ f x) ∧
        Antitone f ∧
        ∀ x : ℕ, (hx : x + 2 < k) →
          0 ≤ f ⟨x, by omega⟩ - 2 * f ⟨x + 1, by omega⟩ + f ⟨x + 2, hx⟩ := by
  constructor
  · rintro ⟨h0, _, h2⟩
    refine ⟨h0, ?_, ?_⟩
    · have h0j := (h2 (le_refl 2) 0 (by omega)).1
      cases k with
      | zero => exact fun a _ _ ↦ Fin.elim0 a
      | succ m =>
        rw [Fin.antitone_iff_succ_le]
        intro i
        have hi := h0j i.val (by omega)
        simp only [pow_zero, one_mul, iteratedFwdDiff] at hi
        rw [dite_eq_left (show i.val + 1 < m + 1 from by omega),
          dite_eq_left (show i.val < m + 1 from by omega)] at hi
        exact hi
    · intro x hx
      have hconv := (h2 (le_refl 2) 0 (by omega)).2 x hx
      simpa [iteratedFwdDiff, hx, show x < k from by omega,
        show x + 1 < k from by omega] using hconv
  · rintro ⟨h0, hanti, hconv⟩
    refine ⟨h0, fun h ↦ absurd h (by omega), fun _ j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simpa [iteratedFwdDiff, hx, show x < k from by omega] using
        hanti (Fin.mk_le_mk.2 (Nat.le_succ x) : (⟨x, by omega⟩ : Fin k) ≤ ⟨x + 1, hx⟩)
    · simpa [iteratedFwdDiff, hx, show x < k from by omega,
        show x + 1 < k from by omega] using hconv x hx

/-- Class $\mathcal{F}_{k, \ell}$ of discrete $\ell$-monotone probability densities on `Fin k`. -/
def discreteLMonotoneClass (k ℓ : ℕ) : Set (Fin k → ℝ) :=
  { f | IsDiscreteLMonotone k ℓ f ∧ ∑ x : Fin k, f x = 1 }

/-- Definitional unfolding of `ProbabilityTheory.discreteLMonotoneClass`. -/
lemma discreteLMonotoneClass_def (k ℓ : ℕ) :
    discreteLMonotoneClass k ℓ = { f | IsDiscreteLMonotone k ℓ f ∧ ∑ x : Fin k, f x = 1 } := rfl

/-- Membership characterization for `ProbabilityTheory.discreteLMonotoneClass`. -/
@[simp, grind =] theorem mem_discreteLMonotoneClass_iff {k ℓ : ℕ} {f : Fin k → ℝ} :
    f ∈ discreteLMonotoneClass k ℓ ↔ IsDiscreteLMonotone k ℓ f ∧ ∑ x : Fin k, f x = 1 := Iff.rfl

/-- Total-variation minimax risk $\mathcal{R}_n(\mathcal{F}_{k, \ell})$ of estimating an unknown
$\ell$-monotone probability density on `Fin k` from `n` i.i.d. samples under half-$\ell^1$ loss. -/
noncomputable def discreteLMonotoneMinimaxRisk (n k ℓ : ℕ) : ℝ :=
  sInf ((fun est : (Fin n → Fin k) → (Fin k → ℝ) ↦
    sSup ((fun f : Fin k → ℝ ↦
      ∫ sample, l1HalfDist (est sample) f
        ∂(Measure.pi fun _ : Fin n ↦
          Measure.count.withDensity (fun x ↦ ENNReal.ofReal (f x)))) ''
      discreteLMonotoneClass k ℓ)) '' Set.univ)

/-- Definitional unfolding of `ProbabilityTheory.discreteLMonotoneMinimaxRisk`. -/
lemma discreteLMonotoneMinimaxRisk_def (n k ℓ : ℕ) :
    discreteLMonotoneMinimaxRisk n k ℓ =
      sInf ((fun est : (Fin n → Fin k) → (Fin k → ℝ) ↦
        sSup ((fun f : Fin k → ℝ ↦
          ∫ sample, l1HalfDist (est sample) f
            ∂(Measure.pi fun _ : Fin n ↦
              Measure.count.withDensity (fun x ↦ ENNReal.ofReal (f x)))) ''
          discreteLMonotoneClass k ℓ)) '' Set.univ) := rfl

/-- Tri-regime conjectural minimax rate function of Devroye and Reddad (2018) for discrete
$\ell$-monotone densities on `Fin k` from `n` samples with base parameter `α`. -/
noncomputable def discreteLMonotoneRate (n k ℓ : ℕ) (α : ℝ) : ℝ :=
  if (k : ℝ) < α * (n : ℝ) ^ (1 / (2 * (ℓ : ℝ) + 1)) then √((k : ℝ) / n)
  else if (k : ℝ) < (n : ℝ) ^ (1 / (2 * (ℓ : ℝ) + 1)) * α ^ n then
    (Real.logb α ((k : ℝ) / (n : ℝ) ^ (1 / (2 * (ℓ : ℝ) + 1))) / n) ^
      ((ℓ : ℝ) / (2 * (ℓ : ℝ) + 1))
  else 1

/-- Definitional unfolding of `ProbabilityTheory.discreteLMonotoneRate`. -/
lemma discreteLMonotoneRate_def (n k ℓ : ℕ) (α : ℝ) :
    discreteLMonotoneRate n k ℓ α =
      if (k : ℝ) < α * (n : ℝ) ^ (1 / (2 * (ℓ : ℝ) + 1)) then √((k : ℝ) / n)
      else if (k : ℝ) < (n : ℝ) ^ (1 / (2 * (ℓ : ℝ) + 1)) * α ^ n then
        (Real.logb α ((k : ℝ) / (n : ℝ) ^ (1 / (2 * (ℓ : ℝ) + 1))) / n) ^
          ((ℓ : ℝ) / (2 * (ℓ : ℝ) + 1))
      else 1 := rfl

/-- **Open Discrete $\ell$-Monotone Minimax Rate Conjecture** (Devroye and Reddad, 2018;
generalizing Balabdaoui and Wellner, 2007, 2010): for every fixed order `ℓ ≥ 1`, there exist
constants `α ≥ 1`, `C ≥ 1`, and `n₀ ≥ 1` depending only on `ℓ` such that for all `n ≥ n₀` and
`k ≥ 2`, the total-variation minimax risk `discreteLMonotoneMinimaxRisk n k ℓ` is within a
universal multiplicative factor `C` of `discreteLMonotoneRate n k ℓ α`. The cases `ℓ = 1` and
`ℓ = 2` hold unconditionally, while `ℓ ≥ 3` remains open. -/
def DiscreteLMonotoneMinimaxConjecture (ℓ : ℕ) : Prop :=
  1 ≤ ℓ →
    ∃ α ≥ 1, ∃ C ≥ 1, ∃ n₀ ≥ 1,
      ∀ n ≥ n₀, ∀ k ≥ 2,
        1 / C ≤ discreteLMonotoneMinimaxRisk n k ℓ / discreteLMonotoneRate n k ℓ α ∧
          discreteLMonotoneMinimaxRisk n k ℓ / discreteLMonotoneRate n k ℓ α ≤ C

/-- Definitional unfolding of `ProbabilityTheory.DiscreteLMonotoneMinimaxConjecture`. -/
lemma discreteLMonotoneMinimaxConjecture_def (ℓ : ℕ) :
    DiscreteLMonotoneMinimaxConjecture ℓ =
      (1 ≤ ℓ →
        ∃ α ≥ 1, ∃ C ≥ 1, ∃ n₀ ≥ 1,
          ∀ n ≥ n₀, ∀ k ≥ 2,
            1 / C ≤ discreteLMonotoneMinimaxRisk n k ℓ / discreteLMonotoneRate n k ℓ α ∧
              discreteLMonotoneMinimaxRisk n k ℓ / discreteLMonotoneRate n k ℓ α ≤ C) := rfl

/-- Characterization equivalence for `ProbabilityTheory.DiscreteLMonotoneMinimaxConjecture`. -/
@[simp, grind =] theorem discreteLMonotoneMinimaxConjecture_iff (ℓ : ℕ) :
    DiscreteLMonotoneMinimaxConjecture ℓ ↔
      (1 ≤ ℓ →
        ∃ α ≥ 1, ∃ C ≥ 1, ∃ n₀ ≥ 1,
          ∀ n ≥ n₀, ∀ k ≥ 2,
            1 / C ≤ discreteLMonotoneMinimaxRisk n k ℓ / discreteLMonotoneRate n k ℓ α ∧
              discreteLMonotoneMinimaxRisk n k ℓ / discreteLMonotoneRate n k ℓ α ≤ C) := Iff.rfl

end DiscreteLMonotone

/-! ### 5. Non-Vacuity Witnesses and Benchmarks -/

section Witnesses

private lemma iteratedFwdDiff_const_on_range {m k : ℕ} {c : ℝ} :
    ∀ x : ℕ, x + m < k →
      iteratedFwdDiff m (fun t ↦ if t < k then c else 0) x = if m = 0 then c else 0 := by
  induction m with
  | zero =>
    intro x hx
    simp [show x < k from hx]
  | succ m ih =>
    intro x hx
    rw [iteratedFwdDiff_succ, ih (x + 1) (by omega), ih x (by omega)]
    cases m <;> simp

/-- For every `k ≥ 1` and `ℓ : ℕ`, the discrete uniform probability mass function
`fun _ : Fin k ↦ 1 / (k : ℝ)` belongs to `discreteLMonotoneClass k ℓ`. -/
theorem uniform_mem_discreteLMonotoneClass {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    (fun _ : Fin k ↦ (1 / (k : ℝ))) ∈ discreteLMonotoneClass k ℓ := by
  refine ⟨⟨fun _ ↦ by positivity, fun _ ↦ antitone_const, fun _ j _ ↦ ?_⟩, ?_⟩
  · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := iteratedFwdDiff_const_on_range (m := j) (k := k) (c := 1 / (k : ℝ))
        (x + 1) (by omega)
      have h0 := iteratedFwdDiff_const_on_range (m := j) (k := k) (c := 1 / (k : ℝ))
        x (by omega)
      simp only [dite_eq_ite]
      rw [h1, h0]
    · have h0 := iteratedFwdDiff_const_on_range (m := j) (k := k) (c := 1 / (k : ℝ))
        x (by omega)
      have h1 := iteratedFwdDiff_const_on_range (m := j) (k := k) (c := 1 / (k : ℝ))
        (x + 1) (by omega)
      have h2 := iteratedFwdDiff_const_on_range (m := j) (k := k) (c := 1 / (k : ℝ))
        (x + 2) (by omega)
      simp only [dite_eq_ite]
      rw [h0, h1, h2]
      split_ifs <;> linarith
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    simp [Finset.sum_const, nsmul_eq_mul, hk_pos.ne']

/-- Concrete `[Nontrivial]` non-vacuity witness for `assouad_partition_tv_lower_bound` on `Bool`
at `r = 1`, `n = 1` with two distinct Bernoulli laws `(3/4, 1/4)` and `(1/4, 3/4)`. -/
theorem exists_nontrivial_assouad_partition_witness :
    Nontrivial Bool ∧
      ∃ (A : Fin 1 → Set Bool) (g₀ : Bool → ℝ) (g : Fin 1 → Bool → Bool → ℝ),
        Pairwise (Disjoint on A) ∧
        (∀ θ x, 0 ≤ assouadPiecewiseDensity A g₀ g θ x) ∧
        (∀ θ, ∑ x : Bool, assouadPiecewiseDensity A g₀ g θ x = 1) ∧
        ∀ est : (Fin 1 → Bool) → (Bool → ℝ),
          (1 : ℝ) * 1 / 4 * (1 - √(2 * (1 : ℝ) * (1 - √3 / 2))) ≤
            ⨆ θ : Fin 1 → Bool,
              ∫ sample : Fin 1 → Bool,
                l1HalfDist (est sample) (assouadPiecewiseDensity A g₀ g θ)
                  ∂(Measure.pi fun _ : Fin 1 ↦
                    Measure.count.withDensity fun x ↦
                      ENNReal.ofReal (assouadPiecewiseDensity A g₀ g θ x)) := by
  let A : Fin 1 → Set Bool := fun _ ↦ Set.univ
  let g₀ : Bool → ℝ := fun _ ↦ 0
  let g : Fin 1 → Bool → Bool → ℝ := fun _ b x ↦
    match b, x with
    | false, false => 3 / 4
    | false, true => 1 / 4
    | true, false => 1 / 4
    | true, true => 3 / 4
  have hdisj : Pairwise (Disjoint on A) := fun i j hij ↦
    absurd (Subsingleton.elim i j) hij
  have hf_nn : ∀ θ x, 0 ≤ assouadPiecewiseDensity A g₀ g θ x := fun θ x ↦ by
    rw [assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (i := 0) (Set.mem_univ x)]
    cases θ 0 <;> cases x <;> norm_num [g]
  have hf_tot : ∀ θ, ∑ x : Bool, assouadPiecewiseDensity A g₀ g θ x = 1 := fun θ ↦ by
    rw [Fintype.sum_bool]
    rw [assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (i := 0) (Set.mem_univ true),
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (i := 0) (Set.mem_univ false)]
    cases θ 0 <;> norm_num [g]
  have hhell : ∀ (θ : Fin 1 → Bool) (i : Fin 1),
      √3 / 2 ≤ ∑ x : Bool, √(assouadPiecewiseDensity A g₀ g θ x *
        assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x) := fun θ i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Fintype.sum_bool]
    rw [assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (i := 0) (Set.mem_univ true),
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g
        (hypercubeFlip θ 0) (i := 0) (Set.mem_univ true),
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (i := 0) (Set.mem_univ false),
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g
        (hypercubeFlip θ 0) (i := 0) (Set.mem_univ false),
      hypercubeFlip_self]
    cases hθ : θ 0
    · simp only [Bool.not_false, g]
      rw [show (1 / 4 : ℝ) * (3 / 4) = 3 / 16 by norm_num,
        show (3 / 4 : ℝ) * (1 / 4) = 3 / 16 by norm_num,
        show (3 / 16 : ℝ) = 3 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
      linarith
    · simp only [Bool.not_true, g]
      rw [show (3 / 4 : ℝ) * (1 / 4) = 3 / 16 by norm_num,
        show (1 / 4 : ℝ) * (3 / 4) = 3 / 16 by norm_num,
        show (3 / 16 : ℝ) = 3 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
      linarith
  have hsep : ∀ (θ : Fin 1 → Bool) (i : Fin 1),
      let _ := Classical.propDecidable
      (1 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (· ∈ A i),
        |assouadPiecewiseDensity A g₀ g θ x -
          assouadPiecewiseDensity A g₀ g (hypercubeFlip θ i) x| := fun θ i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hflt : (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ A 0)) =
        (Finset.univ : Finset Bool) := by
      ext x; simp [A]
    dsimp only
    rw [hflt, Fintype.sum_bool]
    rw [assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (i := 0) (Set.mem_univ true),
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g
        (hypercubeFlip θ 0) (i := 0) (Set.mem_univ true),
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g θ (i := 0) (Set.mem_univ false),
      assouadPiecewiseDensity_of_mem_part hdisj g₀ g
        (hypercubeFlip θ 0) (i := 0) (Set.mem_univ false),
      hypercubeFlip_self]
    cases hθ : θ 0 <;> norm_num [g]
  refine ⟨inferInstance, A, g₀, g, hdisj, hf_nn, hf_tot, fun est ↦ ?_⟩
  simpa using assouad_partition_tv_lower_bound A hdisj g₀ g hf_nn hf_tot
    (by positivity) zero_lt_one hhell hsep est

/-- Concrete `[Nontrivial]` non-vacuity witness for `yatracosClass_dichotomy`: on `Bool`, the
two-point candidate family `(3/4, 1/4)` and `(1/4, 3/4)` has a Yatracos class shattering `{false}`,
forcing VC dimension at least `1`. -/
theorem exists_nontrivial_yatracos_shatters_witness :
    Nontrivial Bool ∧
      ∃ cand : Bool → Bool → ℝ,
        (∀ θ x, 0 ≤ cand θ x) ∧
        (∀ θ, ∑' x, cand θ x = 1) ∧
        ¬ yatracosClass cand ⊆ {∅} ∧
        ShattersSet (yatracosClass cand) {false} ∧
        ∀ d : ℕ, HasVCDimLe (yatracosClass cand) d → 1 ≤ d := by
  let cand : Bool → Bool → ℝ := fun b x ↦
    match b, x with
    | false, false => 3 / 4
    | false, true => 1 / 4
    | true, false => 1 / 4
    | true, true => 3 / 4
  have hnn : ∀ θ x, 0 ≤ cand θ x := fun θ x ↦ by
    cases θ <;> cases x <;> norm_num [cand]
  have htot : ∀ θ, ∑' x, cand θ x = 1 := fun θ ↦ by
    rw [tsum_fintype, Fintype.sum_bool]
    cases θ <;> norm_num [cand]
  have hA₁ : yatracosSet (cand false) (cand true) = {false} := by
    ext x; cases x <;> simp [cand] <;> norm_num
  have hA₂ : yatracosSet (cand true) (cand false) = {true} := by
    ext x; cases x <;> simp [cand] <;> norm_num
  have hA₁_mem : ({false} : Set Bool) ∈ yatracosClass cand :=
    ⟨false, true, Bool.false_ne_true, hA₁.symm⟩
  have hA₂_mem : ({true} : Set Bool) ∈ yatracosClass cand :=
    ⟨true, false, Ne.symm Bool.false_ne_true, hA₂.symm⟩
  have hne : ¬ yatracosClass cand ⊆ {∅} := fun h ↦ by
    have heq := Set.mem_singleton_iff.1 (h hA₁_mem)
    exact Set.singleton_ne_empty false heq
  have hshat : ShattersSet (yatracosClass cand) {false} := by
    intro T hT
    rcases Set.subset_singleton_iff_eq.1 hT with rfl | rfl
    · refine ⟨{true}, hA₂_mem, Set.eq_empty_iff_forall_notMem.2 fun y ⟨hy1, hy2⟩ ↦ ?_⟩
      simp_all
    · exact ⟨{false}, hA₁_mem, Set.inter_self _⟩
  refine ⟨inferInstance, cand, hnn, htot, hne, hshat, fun d hvc ↦ ?_⟩
  exact one_le_of_hasVCDimLe_yatracosClass (fun _ ↦ Summable.of_finite) htot hne hvc

end Witnesses

end ProbabilityTheory
