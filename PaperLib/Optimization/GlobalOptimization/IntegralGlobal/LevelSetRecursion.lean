module

public import PaperLib.Optimization.GlobalOptimization.IntegralGlobal.LevelSetMoments

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Hong–Zheng Level-Set Mean Recursion

This module develops the Hong–Zheng level-set mean recursion sequence $c_{k+1} = M(c_k)$
(`PaperLib.Optimization.IntegralGlobal.levelMeanSeq`) and proves its global convergence to the
global minimum value $c^* = f(x_{\min})$ on topological measure spaces equipped with open-positive
measures (`MeasureTheory.Measure.IsOpenPosMeasure`), building on
`PaperLib.Optimization.GlobalOptimization.IntegralGlobal.LevelSetMoments`:

1. **Level-set mean recursion sequence (`PaperLib.Optimization.IntegralGlobal.levelMeanSeq`)**:
   iterative definition $c_0 \in \mathbb{R}$, $c_{k+1} = M(c_k)$ using Zheng's right-limit
   level-set mean `PaperLib.Optimization.IntegralGlobal.levelMean`, together with its definitional
   unfolding `levelMeanSeq_def` and `@[simp, grind =]` reduction lemmas `levelMeanSeq_zero` and
   `levelMeanSeq_succ`.
2. **Monotonicity, bounds, and strict descent**: for any lower semicontinuous, upper-robust
   objective $f : \alpha \to \mathbb{R}$ on $S \subseteq \alpha$ with compact sublevel set
   $H_{c_{\max}}$, global minimizer $x_{\min} \in S$, and initial level
   $f(x_{\min}) \le c_0 < c_{\max}$, the sequence satisfies
   $f(x_{\min}) \le c_{k+1} \le c_k \le c_0 < c_{\max}$ for every $k \in \mathbb{N}$, is antitone
   (`levelMeanSeq_antitone`), descends strictly whenever $f(x_{\min}) < c_k$
   (`levelMeanSeq_strict_antitone_of_gt`), and remains stationary once $f(x_{\min})$ is reached
   (`levelMeanSeq_succ_eq_min_of_eq`).
3. **Global convergence, modified variance decay, and argmin intersection**: right-continuity of
   $M$ on $[f(x_{\min}), c_{\max})$ forces $\lim_{k \to \infty} c_k = f(x_{\min})$
   (`tendsto_levelMeanSeq`), the modified level-set variance obeys
   $0 \le V_1(c_k) \le (c_k - f(x_{\min}))^2 \to 0$ (`levelModifiedVariance_levelMeanSeq_le`,
   `tendsto_levelModifiedVariance_levelMeanSeq`, `exists_levelModifiedVariance_levelMeanSeq_lt`),
   and the nested sublevel sets intersect to the nonempty global argmin locus
   $\bigcap_{k=0}^\infty H_{c_k} = H_{f(x_{\min})} = \{x \in S \mid f(x) = f(x_{\min})\}$
   (`iInter_sublevelSet_levelMeanSeq`, `iInter_sublevelSet_levelMeanSeq_eq_argmin`).
4. **Nonempty sublevel initialization**: automatic verification of $f(x_{\min}) \le c_0$ from
   $(H_{c_0}).\mathrm{Nonempty}$, and specialization to continuous objectives on robust sets
   (`tendsto_levelMeanSeq_of_continuousOn`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Optimization.IntegralGlobal.levelMeanSeq`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_def`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_zero`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_succ`,
  `PaperLib.Optimization.IntegralGlobal.le_of_mem_sublevelSet`.
- `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_ge_min`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_succ_le`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_antitone`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_le_init`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_lt_cMax`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_strict_antitone_of_gt`,
  `PaperLib.Optimization.IntegralGlobal.levelMeanSeq_succ_eq_min_of_eq`.
- `PaperLib.Optimization.IntegralGlobal.tendsto_levelMeanSeq`,
  `PaperLib.Optimization.IntegralGlobal.levelModifiedVariance_le_sq_sub_min`,
  `PaperLib.Optimization.IntegralGlobal.levelModifiedVariance_levelMeanSeq_le`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_levelModifiedVariance_levelMeanSeq`,
  `PaperLib.Optimization.IntegralGlobal.exists_levelModifiedVariance_levelMeanSeq_lt`,
  `PaperLib.Optimization.IntegralGlobal.sublevelSet_min_eq_argmin`,
  `PaperLib.Optimization.IntegralGlobal.sublevelSet_min_nonempty`,
  `PaperLib.Optimization.IntegralGlobal.iInter_sublevelSet_levelMeanSeq`,
  `PaperLib.Optimization.IntegralGlobal.iInter_sublevelSet_levelMeanSeq_eq_argmin`.
- `PaperLib.Optimization.IntegralGlobal.tendsto_levelMeanSeq_of_nonempty`,
  `PaperLib.Optimization.IntegralGlobal.tendsto_levelMeanSeq_of_continuousOn`.

## References

- S. H. Chew and Q. Zheng, *Integral Global Optimization*, Lecture Notes in Economics and
  Mathematical Systems, Springer, 1988, doi:10.1007/978-3-642-46623-6.
- Q. Zheng and D. Zhuang, *Integral global minimization: Algorithms, implementations and numerical
  tests*, J. Global Optim. **7** (1995), 421–454, doi:10.1007/bf01099651.
- R. Horst and H. Tuy, *Global Optimization*, Springer, 1996, doi:10.1007/978-3-662-03199-5.
-/

public section

noncomputable section

namespace PaperLib.Optimization.IntegralGlobal

open TopologicalSpace MeasureTheory Filter Set
open scoped Topology

/-! ### Definition and basic recursion API -/

section LevelMeanSeqDef

/-- The Hong–Zheng level-set mean recursion sequence $c_0, c_1, c_2, \dots$ defined iteratively
by $c_{k+1} = M(c_k)$, where $M(c) = \mathrm{levelMean}\;\mu\;f\;S\;c$ is Zheng's right-limit
level-set mean. -/
def levelMeanSeq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (S : Set α)
    (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 => levelMean μ f S (levelMeanSeq μ f S c₀ k)

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.levelMeanSeq` as a function
`ℕ → ℝ`. -/
theorem levelMeanSeq_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (S : Set α)
    (c₀ : ℝ) :
    levelMeanSeq μ f S c₀ = fun k ↦ Nat.rec c₀ (fun _ c ↦ levelMean μ f S c) k := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => simp [levelMeanSeq, ih]

/-- Base step $k = 0$ of `PaperLib.Optimization.IntegralGlobal.levelMeanSeq`. -/
@[simp, grind =]
theorem levelMeanSeq_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (S : Set α)
    (c₀ : ℝ) :
    levelMeanSeq μ f S c₀ 0 = c₀ := by
  simp [levelMeanSeq]

/-- Recursive step $k + 1$ of `PaperLib.Optimization.IntegralGlobal.levelMeanSeq`. -/
@[simp, grind =]
theorem levelMeanSeq_succ {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (S : Set α)
    (c₀ : ℝ) (k : ℕ) :
    levelMeanSeq μ f S c₀ (k + 1) = levelMean μ f S (levelMeanSeq μ f S c₀ k) := by
  simp [levelMeanSeq]

/-- Whenever a point $x_0$ belongs to `sublevelSet f S c₀` and $x_{\min}$ minimizes $f$ on $S$,
the global minimum value satisfies $f(x_{\min}) \le c_0$. -/
theorem le_of_mem_sublevelSet {α β : Type*} [Preorder β] {f : α → β} {S : Set α} {xMin x₀ : α}
    (hmin : IsMinOn f S xMin) {c₀ : β} (hx₀ : x₀ ∈ sublevelSet f S c₀) :
    f xMin ≤ c₀ :=
  (hmin hx₀.1).trans hx₀.2

end LevelMeanSeqDef

/-! ### Bounds, monotonicity, and strict descent -/

section Monotonicity

private lemma levelMeanSeq_bounds_and_step {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ) :
    f xMin ≤ levelMeanSeq μ f S c₀ k ∧
      levelMeanSeq μ f S c₀ k ≤ c₀ ∧
      levelMeanSeq μ f S c₀ (k + 1) ≤ levelMeanSeq μ f S c₀ k := by
  have hstep : ∀ c : ℝ, f xMin ≤ c → c < cMax →
      f xMin ≤ levelMean μ f S c ∧ levelMean μ f S c ≤ c := by
    intro c hc_ge hc_lt
    refine ⟨levelMean_ge_min hf_lsc hf_urob hK_comp hxMin hmin hc_ge hc_lt, ?_⟩
    by_cases hceq : c = f xMin
    · subst hceq
      exact (levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt).le
    · have hgt : f xMin < c := lt_of_le_of_ne hc_ge (Ne.symm hceq)
      exact (levelMean_lt_of_gt hf_lsc hf_urob hK_comp hxMin hmin hgt hc_lt).le
  induction k with
  | zero =>
    obtain ⟨_, h2⟩ := hstep c₀ hc₀_ge hc₀_lt
    exact ⟨hc₀_ge, le_rfl, h2⟩
  | succ k ih =>
    obtain ⟨hge_k, hle_k, hstep_k⟩ := ih
    have hlt_k : levelMeanSeq μ f S c₀ k < cMax := hle_k.trans_lt hc₀_lt
    obtain ⟨hge_succ, _⟩ := hstep (levelMeanSeq μ f S c₀ k) hge_k hlt_k
    have hle_succ : levelMeanSeq μ f S c₀ (k + 1) ≤ c₀ := hstep_k.trans hle_k
    obtain ⟨_, hstep_succ⟩ := hstep (levelMeanSeq μ f S c₀ (k + 1)) hge_succ
      (hle_succ.trans_lt hc₀_lt)
    exact ⟨hge_succ, hle_succ, hstep_succ⟩

/-- Every iterate `levelMeanSeq μ f S c₀ k` is bounded below by the global minimum `f xMin`. -/
theorem levelMeanSeq_ge_min {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ) :
    f xMin ≤ levelMeanSeq μ f S c₀ k :=
  (levelMeanSeq_bounds_and_step hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt k).1

/-- One-step monotonicity: `levelMeanSeq μ f S c₀ (k + 1) ≤ levelMeanSeq μ f S c₀ k`. -/
theorem levelMeanSeq_succ_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ) :
    levelMeanSeq μ f S c₀ (k + 1) ≤ levelMeanSeq μ f S c₀ k :=
  (levelMeanSeq_bounds_and_step hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt k).2.2

/-- The Hong–Zheng recursion sequence `levelMeanSeq μ f S c₀` is antitone (monotonically
nonincreasing). -/
theorem levelMeanSeq_antitone {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) :
    Antitone (levelMeanSeq μ f S c₀) :=
  antitone_nat_of_succ_le
    (levelMeanSeq_succ_le hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt)

/-- Every iterate `levelMeanSeq μ f S c₀ k` is bounded above by the initial level `c₀`. -/
theorem levelMeanSeq_le_init {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ) :
    levelMeanSeq μ f S c₀ k ≤ c₀ :=
  (levelMeanSeq_bounds_and_step hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt k).2.1

/-- Every iterate `levelMeanSeq μ f S c₀ k` lies strictly below `cMax`. -/
theorem levelMeanSeq_lt_cMax {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ) :
    levelMeanSeq μ f S c₀ k < cMax :=
  (levelMeanSeq_le_init hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt k).trans_lt hc₀_lt

/-- Strict descent away from optimality: whenever `f xMin < levelMeanSeq μ f S c₀ k`, the next
iterate satisfies `levelMeanSeq μ f S c₀ (k + 1) < levelMeanSeq μ f S c₀ k`. -/
theorem levelMeanSeq_strict_antitone_of_gt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ)
    (hgt : f xMin < levelMeanSeq μ f S c₀ k) :
    levelMeanSeq μ f S c₀ (k + 1) < levelMeanSeq μ f S c₀ k := by
  rw [levelMeanSeq_succ]
  exact levelMean_lt_of_gt hf_lsc hf_urob hK_comp hxMin hmin hgt
    (levelMeanSeq_lt_cMax hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt k)

/-- Stationarity at the global minimum: if `levelMeanSeq μ f S c₀ k = f xMin`, then
`levelMeanSeq μ f S c₀ (k + 1) = f xMin`. -/
theorem levelMeanSeq_succ_eq_min_of_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ)
    (heq : levelMeanSeq μ f S c₀ k = f xMin) :
    levelMeanSeq μ f S c₀ (k + 1) = f xMin := by
  rw [levelMeanSeq_succ, heq]
  exact levelMean_eq_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin (hc₀_ge.trans_lt hc₀_lt)

end Monotonicity

/-! ### Global convergence, modified variance decay, and argmin intersection -/

section Convergence

/-- **Hong–Zheng level-set mean recursion convergence theorem**: under standing assumptions on
`(α, μ, S, f)` with global minimizer `xMin ∈ S` and `f xMin ≤ c₀ < cMax`, the sequence
`levelMeanSeq μ f S c₀ k` converges as `k → ∞` to the global minimum value `f xMin`. -/
theorem tendsto_levelMeanSeq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) :
    Tendsto (levelMeanSeq μ f S c₀) atTop (𝓝 (f xMin)) := by
  let c : ℕ → ℝ := levelMeanSeq μ f S c₀
  have hanti : Antitone c :=
    levelMeanSeq_antitone hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt
  have hge : ∀ k : ℕ, f xMin ≤ c k :=
    levelMeanSeq_ge_min hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt
  obtain hbot | ⟨L, hL⟩ := tendsto_atTop_of_antitone hanti
  · exfalso
    obtain ⟨k, hk⟩ := (hbot.eventually (eventually_lt_atBot (f xMin))).exists
    linarith [hge k]
  · have hfL_ge : f xMin ≤ L := ge_of_tendsto hL (Eventually.of_forall hge)
    have hL_le_c₀ : L ≤ c₀ := hanti.le_of_tendsto hL 0
    have hL_lt : L < cMax := hL_le_c₀.trans_lt hc₀_lt
    have hcont : ContinuousWithinAt (levelMean μ f S) (Set.Ici L) L :=
      continuousWithinAt_levelMean_Ici hf_lsc hf_urob hK_comp hxMin hmin hfL_ge hL_lt
    have hc_within : Tendsto c atTop (𝓝[Set.Ici L] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL
        (Eventually.of_forall fun k ↦ hanti.le_of_tendsto hL k)
    have hlim_succ : Tendsto (fun k ↦ c (k + 1)) atTop (𝓝 (levelMean μ f S L)) :=
      hcont.tendsto.comp hc_within
    have hlim_shift : Tendsto (fun k ↦ c (k + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    have hfix : levelMean μ f S L = L := tendsto_nhds_unique hlim_succ hlim_shift
    have hL_eq : L = f xMin := by
      by_contra hne
      have hgt : f xMin < L := lt_of_le_of_ne hfL_ge (Ne.symm hne)
      have hlt := levelMean_lt_of_gt (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hgt hL_lt
      linarith
    rwa [← hL_eq]

/-- Quadratic upper bound on the modified level-set variance: for every `c ∈ [f xMin, cMax)`,
`levelModifiedVariance μ f S c ≤ (c - f xMin) ^ 2`. -/
theorem levelModifiedVariance_le_sq_sub_min {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax c : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) (hc_ge : f xMin ≤ c) (hc_lt : c < cMax) :
    levelModifiedVariance μ f S c ≤ (c - f xMin) ^ 2 := by
  by_cases hceq : c = f xMin
  · subst hceq
    rw [levelModifiedVariance_eq_zero_of_isMinOn hf_lsc hf_urob hK_comp hxMin hmin hc_lt]
    simp
  · have hgt : f xMin < c := lt_of_le_of_ne hc_ge (Ne.symm hceq)
    rw [levelModifiedVariance_eq_rawLevelModifiedVariance_of_gt hf_lsc hf_urob hK_comp hxMin hmin
        hgt hc_lt,
      rawLevelModifiedVariance_apply]
    let H : Set α := sublevelSet f S c
    have hm_pos : 0 < μ.real H :=
      measureReal_sublevelSet_pos_of_gt hf_lsc hf_urob hK_comp hxMin hgt hc_lt.le
    have hH_fin : μ H < ⊤ := measure_sublevelSet_lt_top_of_le hf_lsc hK_comp hc_lt.le
    have hint_sq : IntegrableOn (fun x ↦ (f x - c) ^ 2) H μ :=
      integrableOn_sublevelSet_of_le hf_lsc hK_comp hc_lt.le
        (g := fun y : ℝ ↦ (y - c) ^ 2) (by fun_prop)
    have hle : ∫ x in H, (f x - c) ^ 2 ∂μ ≤ μ.real H * (c - f xMin) ^ 2 := by
      calc
        ∫ x in H, (f x - c) ^ 2 ∂μ ≤ ∫ _ in H, (c - f xMin) ^ 2 ∂μ :=
          setIntegral_mono_on hint_sq (integrableOn_const hH_fin.ne)
            (measurableSet_sublevelSet_of_le hf_lsc hK_comp hc_lt.le) fun x hxH ↦ by
              have h1 : f xMin ≤ f x := hmin hxH.1
              have h2 : f x ≤ c := hxH.2
              nlinarith
        _ = μ.real H * (c - f xMin) ^ 2 := by simp [smul_eq_mul]
    exact (inv_mul_le_iff₀ hm_pos).mpr hle

/-- Two-sided modified variance bound along the Hong–Zheng recursion:
`0 ≤ levelModifiedVariance μ f S c_k ≤ (c_k - f xMin) ^ 2`. -/
theorem levelModifiedVariance_levelMeanSeq_le {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) (k : ℕ) :
    0 ≤ levelModifiedVariance μ f S (levelMeanSeq μ f S c₀ k) ∧
      levelModifiedVariance μ f S (levelMeanSeq μ f S c₀ k) ≤
        (levelMeanSeq μ f S c₀ k - f xMin) ^ 2 := by
  have hge := levelMeanSeq_ge_min (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt k
  have hlt := levelMeanSeq_lt_cMax (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt k
  exact ⟨levelModifiedVariance_nonneg hf_lsc hf_urob hK_comp hxMin hmin hge hlt,
    levelModifiedVariance_le_sq_sub_min hf_lsc hf_urob hK_comp hxMin hmin hge hlt⟩

/-- Convergence of the modified level-set variance along `levelMeanSeq μ f S c₀` to `0`. -/
theorem tendsto_levelModifiedVariance_levelMeanSeq {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) :
    Tendsto (fun k ↦ levelModifiedVariance μ f S (levelMeanSeq μ f S c₀ k)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ (levelMeanSeq μ f S c₀ k - f xMin) ^ 2) atTop (𝓝 0) := by
    have hdiff :=
      (tendsto_levelMeanSeq (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt).sub
        (tendsto_const_nhds (x := f xMin))
    simpa using hdiff.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq ?_ ?_
  · intro k
    exact (levelModifiedVariance_levelMeanSeq_le (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
      hc₀_ge hc₀_lt k).1
  · intro k
    exact (levelModifiedVariance_levelMeanSeq_le (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
      hc₀_ge hc₀_lt k).2

/-- Finite-step `ε`-optimality certificate: for every `ε > 0`, there exists `k : ℕ` with
`levelModifiedVariance μ f S (levelMeanSeq μ f S c₀ k) < ε`. -/
theorem exists_levelModifiedVariance_levelMeanSeq_lt {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, levelModifiedVariance μ f S (levelMeanSeq μ f S c₀ k) < ε :=
  ((tendsto_levelModifiedVariance_levelMeanSeq (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin
    hc₀_ge hc₀_lt).eventually (Iio_mem_nhds hε)).exists

/-- At a global minimizer `xMin ∈ S`, the sublevel set `sublevelSet f S (f xMin)` coincides with
the global argmin locus `{x ∈ S | f x = f xMin}`. -/
theorem sublevelSet_min_eq_argmin {α β : Type*} [PartialOrder β] {f : α → β} {S : Set α}
    {xMin : α} (hmin : IsMinOn f S xMin) :
    sublevelSet f S (f xMin) = {x ∈ S | f x = f xMin} := by
  ext x
  simp only [mem_sublevelSet_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hxS, hle⟩ ↦ ⟨hxS, le_antisymm hle (hmin hxS)⟩,
    fun ⟨hxS, heq⟩ ↦ ⟨hxS, heq.le⟩⟩

/-- At a global minimizer `xMin ∈ S`, the minimum sublevel set `sublevelSet f S (f xMin)` is
nonempty. -/
theorem sublevelSet_min_nonempty {α β : Type*} [Preorder β] {f : α → β} {S : Set α}
    {xMin : α} (hxMin : xMin ∈ S) :
    (sublevelSet f S (f xMin)).Nonempty :=
  ⟨xMin, hxMin, le_rfl⟩

/-- The intersection of all sublevel sets along `levelMeanSeq μ f S c₀` equals the minimum
sublevel set `sublevelSet f S (f xMin)`. -/
theorem iInter_sublevelSet_levelMeanSeq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) :
    (⋂ k : ℕ, sublevelSet f S (levelMeanSeq μ f S c₀ k)) = sublevelSet f S (f xMin) := by
  have htend := tendsto_levelMeanSeq (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt
  have hge := levelMeanSeq_ge_min (μ := μ) hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt
  ext x
  simp only [mem_iInter, mem_sublevelSet_iff]
  refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨hxS, hle⟩ k ↦ ⟨hxS, hle.trans (hge k)⟩⟩
  exact ge_of_tendsto' htend fun k ↦ (h k).2

/-- The intersection of all sublevel sets along `levelMeanSeq μ f S c₀` equals the global argmin
locus `{x ∈ S | f x = f xMin}`. -/
theorem iInter_sublevelSet_levelMeanSeq_eq_argmin {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) :
    (⋂ k : ℕ, sublevelSet f S (levelMeanSeq μ f S c₀ k)) = {x ∈ S | f x = f xMin} := by
  rw [iInter_sublevelSet_levelMeanSeq hf_lsc hf_urob hK_comp hxMin hmin hc₀_ge hc₀_lt,
    sublevelSet_min_eq_argmin hmin]

end Convergence

/-! ### Nonempty sublevel initialization and continuous objectives -/

section Corollaries

/-- Convergence of `levelMeanSeq μ f S c₀` whenever `sublevelSet f S c₀` is nonempty and
`c₀ < cMax` (without needing `f xMin ≤ c₀` as a separate hypothesis). -/
theorem tendsto_levelMeanSeq_of_nonempty {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {S : Set α}
    (hf_lsc : LowerSemicontinuousOn f S) (hf_urob : IsUpperRobustOn f S) {cMax : ℝ}
    (hK_comp : IsCompact (sublevelSet f S cMax)) {xMin : α} (hxMin : xMin ∈ S)
    (hmin : IsMinOn f S xMin) {c₀ : ℝ} (hne₀ : (sublevelSet f S c₀).Nonempty)
    (hc₀_lt : c₀ < cMax) :
    Tendsto (levelMeanSeq μ f S c₀) atTop (𝓝 (f xMin)) := by
  obtain ⟨x₀, hx₀⟩ := hne₀
  exact tendsto_levelMeanSeq hf_lsc hf_urob hK_comp hxMin hmin
    (le_of_mem_sublevelSet hmin hx₀) hc₀_lt

/-- Specialization of Hong–Zheng recursion convergence to a continuous function `f` on a robust
set `S`. -/
theorem tendsto_levelMeanSeq_of_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {S : Set α} (hS_rob : IsRobustSet S) {f : α → ℝ}
    (hf_cont : ContinuousOn f S) {cMax : ℝ} (hK_comp : IsCompact (sublevelSet f S cMax))
    {xMin : α} (hxMin : xMin ∈ S) (hmin : IsMinOn f S xMin) {c₀ : ℝ}
    (hc₀_ge : f xMin ≤ c₀) (hc₀_lt : c₀ < cMax) :
    Tendsto (levelMeanSeq μ f S c₀) atTop (𝓝 (f xMin)) :=
  tendsto_levelMeanSeq hf_cont.lowerSemicontinuousOn
    (hS_rob.isUpperRobustOn_of_continuousOn hf_cont) hK_comp hxMin hmin hc₀_ge hc₀_lt

end Corollaries

end PaperLib.Optimization.IntegralGlobal
