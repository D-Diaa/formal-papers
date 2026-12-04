module

public import PaperLib.Probability.Diffusion.BesselDiffusion.Semigroup
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Squared Bessel Finite-Dimensional Markov Chains and Projective Family

This module constructs the finite-dimensional Markov chain laws of the squared Bessel diffusion
($\mathrm{BESQ}^\delta$) of nonnegative dimension $\delta \ge 0$ along ordered finite time grids,
verifies their projective consistency under subgrid restriction, and forms the raw Kolmogorov
projective limit measure on the product space $\mathbb{R}_{\ge 0} \to \mathbb{R}$.

## Main declarations

* `ProbabilityTheory.besqChainLaw`: finite-dimensional Markov chain law of $\mathrm{BESQ}^\delta$
  along a time vector `t : Fin m → ℝ≥0`, with unfolding lemmas `besqChainLaw_zero`,
  `besqChainLaw_one`, and `besqChainLaw_succ_succ`.
* `ProbabilityTheory.isProbabilityMeasure_besqChainLaw`,
  `ProbabilityTheory.ae_nonneg_besqChainLaw`, `ProbabilityTheory.measurable_besqChainLaw`:
  probability-measure, almost-sure nonnegativity, and kernel measurability properties of
  `besqChainLaw`.
* `ProbabilityTheory.besqProjectiveFamily`: family of finite-dimensional $\mathrm{BESQ}^\delta$
  marginal laws indexed by `I : Finset ℝ≥0`, with `besqProjectiveFamily_def`,
  `isProbabilityMeasure_besqProjectiveFamily`, and
  `isProjectiveMeasureFamily_besqProjectiveFamily`.
* `ProbabilityTheory.besqRawLaw`: Kolmogorov projective limit measure of $\mathrm{BESQ}^\delta$ on
  `ℝ≥0 → ℝ`, with `besqRawLaw_of_nonneg`, `isProbabilityMeasure_besqRawLaw`, and
  `map_restrict_besqRawLaw`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set TopologicalSpace TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Markov Chain on Sorted Finite Time Grids and Projective Family -/

section ProjectiveFamily

/-- Finite-dimensional Markov chain law of $\mathrm{BESQ}^\delta$ starting from $x \in \mathbb{R}$
evaluated along an ordered time vector `t : Fin m → ℝ≥0`. -/
@[expose] def besqChainLaw (δ x : ℝ) : (m : ℕ) → (Fin m → ℝ≥0) → Measure (Fin m → ℝ)
  | 0, _ => Measure.dirac Fin.elim0
  | 1, t => (besqKernel δ (t 0) x).map (fun y _ ↦ y)
  | m + 2, t =>
      (besqChainLaw δ x (m + 1) (t ∘ Fin.castSucc)).bind fun v ↦
        (besqKernel δ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (v (Fin.last m))).map
          (Fin.snoc v)

/-- Definitional unfolding of `ProbabilityTheory.besqChainLaw` at length `0`. -/
@[simp, grind =]
theorem besqChainLaw_zero (δ x : ℝ) (t : Fin 0 → ℝ≥0) :
    besqChainLaw δ x 0 t = Measure.dirac Fin.elim0 := rfl

/-- Definitional unfolding of `ProbabilityTheory.besqChainLaw` at length `1`. -/
@[simp, grind =]
theorem besqChainLaw_one (δ x : ℝ) (t : Fin 1 → ℝ≥0) :
    besqChainLaw δ x 1 t = (besqKernel δ (t 0) x).map (fun y _ ↦ y) := rfl

/-- Definitional unfolding of `ProbabilityTheory.besqChainLaw` at length `m + 2`. -/
@[simp, grind =]
theorem besqChainLaw_succ_succ (δ x : ℝ) (m : ℕ) (t : Fin (m + 2) → ℝ≥0) :
    besqChainLaw δ x (m + 2) t =
      (besqChainLaw δ x (m + 1) (t ∘ Fin.castSucc)).bind fun v ↦
        (besqKernel δ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (v (Fin.last m))).map
          (Fin.snoc v) := rfl

/-- Joint measurability of `Fin.snoc` on real vectors. -/
lemma measurable_finSnoc {m : ℕ} :
    Measurable fun p : (Fin (m + 1) → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simpa using measurable_snd
  · intro j
    simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst

/-- Measurability of the one-step squared Bessel vector-extension transition kernel. -/
lemma measurable_besqStepKernel {δ : ℝ} (hδ : 0 ≤ δ) (Δ : ℝ≥0) (m : ℕ) :
    Measurable fun v : Fin (m + 1) → ℝ ↦
      (besqKernel δ Δ (v (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) v) := by
  let κ : Kernel (Fin (m + 1) → ℝ) ℝ :=
    ⟨fun v ↦ besqKernel δ Δ (v (Fin.last m)),
      (measurable_besqKernel δ Δ).comp (measurable_pi_apply (Fin.last m))⟩
  have : IsMarkovKernel κ := ⟨fun v ↦ isProbabilityMeasure_besqKernel hδ Δ (v (Fin.last m))⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hS : MeasurableSet {p : (Fin (m + 1) → ℝ) × ℝ | Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 ∈ s} :=
    measurable_finSnoc hs
  have hf : Measurable (Set.indicator
      {p : (Fin (m + 1) → ℝ) × ℝ | Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 ∈ s}
      (1 : (Fin (m + 1) → ℝ) × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have hl : Measurable fun v : Fin (m + 1) → ℝ ↦
      ∫⁻ y, Set.indicator {p : (Fin (m + 1) → ℝ) × ℝ | Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 ∈ s}
        (1 : (Fin (m + 1) → ℝ) × ℝ → ℝ≥0∞) (v, y) ∂κ v :=
    hf.lintegral_kernel_prod_right'
  have heq : (fun v : Fin (m + 1) → ℝ ↦
        ((besqKernel δ Δ (v (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) v)) s) =
      fun v ↦ ∫⁻ y, Set.indicator
        {p : (Fin (m + 1) → ℝ) × ℝ | Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 ∈ s}
        (1 : (Fin (m + 1) → ℝ) × ℝ → ℝ≥0∞) (v, y) ∂κ v := by
    funext v
    have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin (m + 2) → ℝ) :=
      measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hsnoc hs, ← lintegral_indicator_one (hsnoc hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : Fin.snoc (α := fun _ ↦ ℝ) v y ∈ s <;> simp [hy]
  rw [heq]
  exact hl

/-- For every $\delta \ge 0$, `besqChainLaw δ x m t` is a probability measure. -/
theorem isProbabilityMeasure_besqChainLaw {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), IsProbabilityMeasure (besqChainLaw δ x m t)
  | 0, _ => by rw [besqChainLaw_zero]; infer_instance
  | 1, t => by
      rw [besqChainLaw_one]
      have := isProbabilityMeasure_besqKernel hδ (t 0) x
      have hm : Measurable (fun y : ℝ ↦ (fun _ : Fin 1 ↦ y)) :=
        Measurable.of_eval fun _ ↦ measurable_id
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  | m + 2, t => by
      rw [besqChainLaw_succ_succ]
      have := isProbabilityMeasure_besqChainLaw hδ x (m + 1) (t ∘ Fin.castSucc)
      refine isProbabilityMeasure_bind
        (measurable_besqStepKernel hδ _ m).aemeasurable (.of_forall fun v ↦ ?_)
      have := isProbabilityMeasure_besqKernel hδ
        (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (v (Fin.last m))
      have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin (m + 2) → ℝ) :=
        measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
      exact (Measure.isProbabilityMeasure_map_iff hsnoc.aemeasurable).mpr inferInstance

/-- Under `besqChainLaw δ x m t`, every coordinate is almost surely nonnegative. -/
theorem ae_nonneg_besqChainLaw {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), ∀ᵐ v ∂besqChainLaw δ x m t, ∀ i : Fin m, 0 ≤ v i
  | 0, _ => .of_forall fun _ i ↦ Fin.elim0 i
  | 1, t => by
      rw [besqChainLaw_one]
      have hm : Measurable (fun y : ℝ ↦ (fun _ : Fin 1 ↦ y)) :=
        Measurable.of_eval fun _ ↦ measurable_id
      have hset : MeasurableSet {v : Fin 1 → ℝ | ∀ i : Fin 1, 0 ≤ v i} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
      rw [ae_map_iff hm.aemeasurable hset]
      filter_upwards [ae_nonneg_besqKernel δ (t 0) x] with y hy _ using hy
  | m + 2, t => by
      rw [besqChainLaw_succ_succ]
      have hset : MeasurableSet {v : Fin (m + 2) → ℝ | ∀ i : Fin (m + 2), 0 ≤ v i} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
      have hcompl : {v : Fin (m + 2) → ℝ | ¬ ∀ i : Fin (m + 2), 0 ≤ v i} =
          {v : Fin (m + 2) → ℝ | ∀ i : Fin (m + 2), 0 ≤ v i}ᶜ := rfl
      have hm_coe : Measurable fun v : Fin (m + 1) → ℝ ↦
          ((besqKernel δ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)
            (v (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) v))
            {w : Fin (m + 2) → ℝ | ∀ i : Fin (m + 2), 0 ≤ w i}ᶜ :=
        (Measure.measurable_coe hset.compl).comp (measurable_besqStepKernel hδ _ m)
      rw [ae_iff, hcompl,
        Measure.bind_apply hset.compl (measurable_besqStepKernel hδ _ m).aemeasurable,
        lintegral_eq_zero_iff hm_coe]
      filter_upwards [ae_nonneg_besqChainLaw hδ x (m + 1) (t ∘ Fin.castSucc)] with v hv
      have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin (m + 2) → ℝ) :=
        measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
      change ((besqKernel δ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)
        (v (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) v))
        {w | ¬ ∀ i : Fin (m + 2), 0 ≤ w i} = 0
      rw [← ae_iff, ae_map_iff hsnoc.aemeasurable hset]
      filter_upwards [ae_nonneg_besqKernel δ
        (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) (v (Fin.last m))] with y hy i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hy
      · intro j; simpa using hv j

/-- For fixed `m`, `t`, and $\delta \ge 0$, `x ↦ besqChainLaw δ x m t` is measurable. -/
theorem measurable_besqChainLaw {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), Measurable (fun x : ℝ ↦ besqChainLaw δ x m t)
  | 0, _ => by simp only [besqChainLaw_zero]; exact measurable_const
  | 1, t => by
      simp only [besqChainLaw_one]
      have hm : Measurable (fun y : ℝ ↦ (fun _ : Fin 1 ↦ y)) :=
        Measurable.of_eval fun _ ↦ measurable_id
      exact (Measure.measurable_map _ hm).comp (measurable_besqKernel δ (t 0))
  | m + 2, t => by
      simp only [besqChainLaw_succ_succ]
      exact (Measure.measurable_bind' (measurable_besqStepKernel hδ _ m)).comp
        (measurable_besqChainLaw hδ (m + 1) (t ∘ Fin.castSucc))

private lemma map_succAbove_besqChainLaw {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ≥0), Monotone t → ∀ k : Fin (m + 1),
      (besqChainLaw δ x (m + 1) t).map (fun v i ↦ v (k.succAbove i)) =
        besqChainLaw δ x m (t ∘ k.succAbove)
  | 0, t, _, k => by
      have := isProbabilityMeasure_besqChainLaw hδ x 1 t
      rw [besqChainLaw_zero]
      have hconst : (fun v : Fin 1 → ℝ ↦ fun i : Fin 0 ↦ v (k.succAbove i)) =
          fun _ ↦ Fin.elim0 := by
        funext v; ext i; exact Fin.elim0 i
      rw [hconst, Measure.map_const, measure_univ, one_smul]
  | 1, t, ht, k => by
      have h01 : t 0 ≤ t 1 := ht (Fin.zero_le 1)
      fin_cases k
      · rw [besqChainLaw_succ_succ, besqChainLaw_one, besqChainLaw_one]
        have hproj : Measurable
            (fun v : Fin 2 → ℝ ↦ fun i : Fin 1 ↦ v ((0 : Fin 2).succAbove i)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply _
        change (((besqKernel δ (t 0) x).map (fun y _ ↦ y)).bind
          (fun v : Fin 1 → ℝ ↦
            (besqKernel δ (t 1 - t 0) (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v))).map
          (fun v i ↦ v ((0 : Fin 2).succAbove i)) =
          (besqKernel δ (t 1) x).map (fun y _ ↦ y)
        rw [Measure.map_bind (measurable_besqStepKernel hδ _ 0).aemeasurable hproj.aemeasurable]
        have hstep : (fun v : Fin 1 → ℝ ↦
            ((besqKernel δ (t 1 - t 0) (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v)).map
              (fun w i ↦ w ((0 : Fin 2).succAbove i))) =
            fun v ↦ (besqKernel δ (t 1 - t 0) (v 0)).map (fun y _ ↦ y) := by
          funext v
          have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin 2 → ℝ) :=
            measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_map hproj hsnoc]
          have hc : ((fun w : Fin 2 → ℝ ↦ fun i : Fin 1 ↦ w ((0 : Fin 2).succAbove i)) ∘
              Fin.snoc (α := fun _ ↦ ℝ) v) = fun y _ ↦ y := by
            funext y; ext i; fin_cases i
            exact Fin.snoc_last (α := fun _ ↦ ℝ) y v
          rw [hc]
          rfl
        rw [hstep]
        have hm1 : Measurable (fun y : ℝ ↦ (fun _ : Fin 1 ↦ y)) :=
          Measurable.of_eval fun _ ↦ measurable_id
        have hk : Measurable (fun v : Fin 1 → ℝ ↦ (besqKernel δ (t 1 - t 0) (v 0)).map
            (fun y _ ↦ y)) :=
          (Measure.measurable_map _ hm1).comp
            ((measurable_besqKernel δ (t 1 - t 0)).comp (measurable_pi_apply 0))
        rw [Measure.bind_map hm1.aemeasurable hk.aemeasurable,
          ← Measure.map_bind (measurable_besqKernel δ (t 1 - t 0)).aemeasurable hm1.aemeasurable,
          ← besqKernel_max_zero δ (t 0) x,
          besqKernel_bind hδ (le_max_right x 0) (t 0) (t 1 - t 0),
          besqKernel_max_zero, add_tsub_cancel_of_le h01]
      · rw [besqChainLaw_succ_succ, besqChainLaw_one, besqChainLaw_one]
        have hproj : Measurable
            (fun v : Fin 2 → ℝ ↦ fun i : Fin 1 ↦ v ((1 : Fin 2).succAbove i)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply _
        change (((besqKernel δ (t 0) x).map (fun y _ ↦ y)).bind
          (fun v : Fin 1 → ℝ ↦
            (besqKernel δ (t 1 - t 0) (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v))).map
          (fun v i ↦ v ((1 : Fin 2).succAbove i)) =
          (besqKernel δ (t 0) x).map (fun y _ ↦ y)
        rw [Measure.map_bind (measurable_besqStepKernel hδ _ 0).aemeasurable hproj.aemeasurable]
        have hstep : (fun v : Fin 1 → ℝ ↦
            ((besqKernel δ (t 1 - t 0) (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v)).map
              (fun w i ↦ w ((1 : Fin 2).succAbove i))) = Measure.dirac := by
          funext v
          have := isProbabilityMeasure_besqKernel hδ (t 1 - t 0) (v (Fin.last 0))
          have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin 2 → ℝ) :=
            measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_map hproj hsnoc]
          have hc : ((fun w : Fin 2 → ℝ ↦ fun i : Fin 1 ↦ w ((1 : Fin 2).succAbove i)) ∘
              Fin.snoc (α := fun _ ↦ ℝ) v) = fun _ ↦ v := by
            funext y; ext i; fin_cases i; simp
          rw [hc, Measure.map_const, measure_univ, one_smul]
        rw [hstep, Measure.bind_dirac]
  | m + 2, t, ht, k => by
      refine Fin.lastCases ?_ ?_ k
      · have hproj : Measurable (fun v : Fin (m + 3) → ℝ ↦
            fun i : Fin (m + 2) ↦ v ((Fin.last (m + 2)).succAbove i)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply _
        rw [besqChainLaw_succ_succ,
          Measure.map_bind (measurable_besqStepKernel hδ _ (m + 1)).aemeasurable
            hproj.aemeasurable]
        have hstep : (fun v : Fin (m + 2) → ℝ ↦
            ((besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
              (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) v)).map
              (fun w i ↦ w ((Fin.last (m + 2)).succAbove i))) = Measure.dirac := by
          funext v
          have := isProbabilityMeasure_besqKernel hδ
            (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) (v (Fin.last (m + 1)))
          have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin (m + 3) → ℝ) :=
            measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_map hproj hsnoc]
          have hc : ((fun w : Fin (m + 3) → ℝ ↦ fun i : Fin (m + 2) ↦
              w ((Fin.last (m + 2)).succAbove i)) ∘
              Fin.snoc (α := fun _ ↦ ℝ) v) = fun _ ↦ v := by
            funext y; ext i; simp
          rw [hc, Measure.map_const, measure_univ, one_smul]
        rw [hstep, Measure.bind_dirac]
        congr 1; funext i; simp
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · have hproj : Measurable (fun v : Fin (m + 3) → ℝ ↦
              fun i : Fin (m + 2) ↦ v ((Fin.last (m + 1)).castSucc.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          rw [besqChainLaw_succ_succ,
            Measure.map_bind (measurable_besqStepKernel hδ _ (m + 1)).aemeasurable
              hproj.aemeasurable]
          have hstep1 : (fun v : Fin (m + 2) → ℝ ↦
              ((besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) v)).map
                (fun w i ↦ w ((Fin.last (m + 1)).castSucc.succAbove i))) =
              fun v ↦ (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) (v ∘ Fin.castSucc)) := by
            funext v
            have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin (m + 3) → ℝ) :=
              measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_map hproj hsnoc]
            congr 1; funext y; ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro r
              have hlt : r.castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
                Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last r)
              have hsa :
                  (Fin.last (m + 1)).castSucc.succAbove r.castSucc = r.castSucc.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ hlt
              simp [hsa]
          rw [hstep1, besqChainLaw_succ_succ]
          have hk1 : Measurable (fun v : Fin (m + 2) → ℝ ↦
              (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) (v ∘ Fin.castSucc))) := by
            let κ : Kernel ((Fin (m + 1) → ℝ) × ℝ) ℝ :=
              ⟨fun p ↦ besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) p.2,
                (measurable_besqKernel δ _).comp measurable_snd⟩
            have : IsMarkovKernel κ := ⟨fun p ↦ isProbabilityMeasure_besqKernel hδ _ p.2⟩
            have hcomp : (fun v : Fin (m + 2) → ℝ ↦
                (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                  (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) (v ∘ Fin.castSucc))) =
                (fun p : (Fin (m + 1) → ℝ) × ℝ ↦
                  (κ p).map (Fin.snoc (α := fun _ ↦ ℝ) p.1)) ∘
                  fun v : Fin (m + 2) → ℝ ↦ (v ∘ Fin.castSucc, v (Fin.last (m + 1))) := rfl
            rw [hcomp]
            refine (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_).comp
              ((Measurable.of_eval fun r : Fin (m + 1) ↦
                measurable_pi_apply r.castSucc).prodMk
                (measurable_pi_apply (Fin.last (m + 1)) : Measurable fun v : Fin (m + 2) → ℝ ↦
                  v (Fin.last (m + 1))))
            have hS : MeasurableSet {q : ((Fin (m + 1) → ℝ) × ℝ) × ℝ |
                Fin.snoc (α := fun _ ↦ ℝ) q.1.1 q.2 ∈ s} :=
              (measurable_finSnoc.comp ((measurable_fst.comp measurable_fst).prodMk
                measurable_snd)) hs
            have hl : Measurable fun p : (Fin (m + 1) → ℝ) × ℝ ↦
                ∫⁻ y, Set.indicator {q : ((Fin (m + 1) → ℝ) × ℝ) × ℝ |
                  Fin.snoc (α := fun _ ↦ ℝ) q.1.1 q.2 ∈ s}
                  (1 : ((Fin (m + 1) → ℝ) × ℝ) × ℝ → ℝ≥0∞) (p, y) ∂κ p :=
              (measurable_const.indicator hS).lintegral_kernel_prod_right'
            have heq : (fun p : (Fin (m + 1) → ℝ) × ℝ ↦
                  ((κ p).map (Fin.snoc (α := fun _ ↦ ℝ) p.1)) s) =
                fun p ↦ ∫⁻ y, Set.indicator {q : ((Fin (m + 1) → ℝ) × ℝ) × ℝ |
                  Fin.snoc (α := fun _ ↦ ℝ) q.1.1 q.2 ∈ s}
                  (1 : ((Fin (m + 1) → ℝ) × ℝ) × ℝ → ℝ≥0∞) (p, y) ∂κ p := by
              funext p
              have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) p.1 : ℝ → Fin (m + 2) → ℝ) :=
                measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
              rw [Measure.map_apply hsnoc hs, ← lintegral_indicator_one (hsnoc hs)]
              refine lintegral_congr fun y ↦ ?_
              by_cases hy : Fin.snoc (α := fun _ ↦ ℝ) p.1 y ∈ s <;> simp [hy]
            rw [heq]; exact hl
          rw [Measure.bind_bind (measurable_besqStepKernel hδ _ m).aemeasurable hk1.aemeasurable]
          have hmerge : (fun u : Fin (m + 1) → ℝ ↦
              ((besqKernel δ ((t ∘ Fin.castSucc) (Fin.last (m + 1)) -
                (t ∘ Fin.castSucc) (Fin.last m).castSucc)
                (u (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) u)).bind fun v ↦
                  (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                    (v (Fin.last (m + 1)))).map
                    (Fin.snoc (α := fun _ ↦ ℝ) (v ∘ Fin.castSucc))) =
              fun u ↦ (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last m).castSucc.castSucc)
                (u (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) u) := by
            funext u
            have hsnoc_u : Measurable (Fin.snoc (α := fun _ ↦ ℝ) u : ℝ → Fin (m + 2) → ℝ) :=
              measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
            rw [Measure.bind_map hsnoc_u.aemeasurable hk1.aemeasurable]
            have hsimp : (fun y : ℝ ↦
                (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                  (Fin.snoc (α := fun _ ↦ ℝ) u y (Fin.last (m + 1)))).map
                    (Fin.snoc (α := fun _ ↦ ℝ)
                      (Fin.snoc (α := fun _ ↦ ℝ) u y ∘ Fin.castSucc))) =
                fun y : ℝ ↦
                  (besqKernel δ
                    (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) y).map
                    (Fin.snoc (α := fun _ ↦ ℝ) u) := by
              funext y
              simp only [Fin.snoc_last]
              congr 2; funext r; simp
            rw [hsimp, ← Measure.map_bind (measurable_besqKernel δ _).aemeasurable
              hsnoc_u.aemeasurable]
            have hle1 : t (Fin.last m).castSucc.castSucc ≤ t (Fin.last (m + 1)).castSucc :=
              ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
            have hle2 : t (Fin.last (m + 1)).castSucc ≤ t (Fin.last (m + 2)) :=
              ht (Fin.le_last _)
            have hadd : ((t ∘ Fin.castSucc) (Fin.last (m + 1)) -
                (t ∘ Fin.castSucc) (Fin.last m).castSucc) +
                (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc) =
                t (Fin.last (m + 2)) - t (Fin.last m).castSucc.castSucc := by
              apply NNReal.eq
              simp only [Function.comp_apply, NNReal.coe_add, NNReal.coe_sub hle1,
                NNReal.coe_sub hle2, NNReal.coe_sub (hle1.trans hle2)]
              ring
            rw [← besqKernel_max_zero δ _ (u (Fin.last m)),
              besqKernel_bind hδ (le_max_right _ 0), besqKernel_max_zero, hadd]
          rw [hmerge, besqChainLaw_succ_succ]
          have ht1 : (t ∘ (Fin.last (m + 1)).castSucc.succAbove) ∘ Fin.castSucc =
              (t ∘ Fin.castSucc) ∘ Fin.castSucc := by
            funext r
            have hlt : r.castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last r)
            have hsa : (Fin.last (m + 1)).castSucc.succAbove r.castSucc = r.castSucc.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ hlt
            simp [hsa]
          have ht2 : (t ∘ (Fin.last (m + 1)).castSucc.succAbove) (Fin.last (m + 1)) =
              t (Fin.last (m + 2)) := by simp
          have ht3 : (t ∘ (Fin.last (m + 1)).castSucc.succAbove) (Fin.last m).castSucc =
              t (Fin.last m).castSucc.castSucc := by
            have hlt : (Fin.last m).castSucc.castSucc < (Fin.last (m + 1)).castSucc :=
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last _)
            have hsa : (Fin.last (m + 1)).castSucc.succAbove (Fin.last m).castSucc =
                (Fin.last m).castSucc.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt
            simp [hsa]
          rw [ht1, ht2, ht3]
        · intro r
          have hproj : Measurable (fun v : Fin (m + 3) → ℝ ↦
              fun i : Fin (m + 2) ↦ v (r.castSucc.castSucc.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          have hproj_r : Measurable (fun v : Fin (m + 2) → ℝ ↦
              fun i : Fin (m + 1) ↦ v (r.castSucc.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          rw [besqChainLaw_succ_succ,
            Measure.map_bind (measurable_besqStepKernel hδ _ (m + 1)).aemeasurable
              hproj.aemeasurable]
          have hstep : (fun v : Fin (m + 2) → ℝ ↦
              ((besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) v)).map
                (fun w i ↦ w (r.castSucc.castSucc.succAbove i))) =
              (fun u : Fin (m + 1) → ℝ ↦
                (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                  (u (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) u)) ∘
                fun v i ↦ v (r.castSucc.succAbove i) := by
            funext v
            have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ ℝ) v : ℝ → Fin (m + 3) → ℝ) :=
              measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_map hproj hsnoc]
            have hlast : r.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
              rw [Fin.succAbove_of_le_castSucc]
              · simp
              · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r)
            dsimp only [Function.comp_def]
            rw [hlast]
            congr 1; funext y; ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro q
              have hcast : r.castSucc.castSucc.succAbove q.castSucc =
                  (r.castSucc.succAbove q).castSucc := by
                rcases lt_or_ge q.castSucc r.castSucc with hlt | hge
                · rw [Fin.succAbove_of_castSucc_lt _ _ hlt,
                    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
                · rw [Fin.succAbove_of_le_castSucc _ _ hge,
                    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge)]
                  rfl
              simp [hcast]
          have hstep' : (fun v : Fin (m + 2) → ℝ ↦
              ((besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) v)).map
                (fun w i ↦ w (r.castSucc.castSucc.succAbove i))) =
              fun v ↦ (besqKernel δ (t (Fin.last (m + 2)) - t (Fin.last (m + 1)).castSucc)
                ((fun i ↦ v (r.castSucc.succAbove i)) (Fin.last m))).map
                  (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ v (r.castSucc.succAbove i))) := hstep
          rw [hstep', ← Measure.bind_map hproj_r.aemeasurable
            (measurable_besqStepKernel hδ _ m).aemeasurable]
          have hmono' : Monotone (t ∘ Fin.castSucc) := ht.comp (Fin.strictMono_castSucc).monotone
          rw [map_succAbove_besqChainLaw hδ x (t ∘ Fin.castSucc) hmono' r.castSucc,
            besqChainLaw_succ_succ]
          have ht1 : (t ∘ r.castSucc.castSucc.succAbove) ∘ Fin.castSucc =
              (t ∘ Fin.castSucc) ∘ r.castSucc.succAbove := by
            funext q
            change t (r.castSucc.castSucc.succAbove q.castSucc) =
              t (r.castSucc.succAbove q).castSucc
            congr 1
            rcases lt_or_ge q.castSucc r.castSucc with hlt | hge
            · rw [Fin.succAbove_of_castSucc_lt _ _ hlt,
                Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
            · rw [Fin.succAbove_of_le_castSucc _ _ hge,
                Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge)]
              rfl
          have ht2 : (t ∘ r.castSucc.castSucc.succAbove) (Fin.last (m + 1)) =
              t (Fin.last (m + 2)) := by simp
          have ht3 : (t ∘ r.castSucc.castSucc.succAbove) (Fin.last m).castSucc =
              t (Fin.last (m + 1)).castSucc := by
            have hle : r.castSucc.castSucc ≤ (Fin.last m).castSucc.castSucc :=
              Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r))
            change t (r.castSucc.castSucc.succAbove (Fin.last m).castSucc) =
              t (Fin.last (m + 1)).castSucc
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            rfl
          rw [ht1, ht2, ht3]

/-- Pushing `besqChainLaw δ x n t` forward along a strictly increasing index embedding
`f : Fin m ↪o Fin n` yields `besqChainLaw δ x m (t ∘ f)`. -/
lemma map_strictMono_besqChainLaw {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    ∀ {n m : ℕ} (t : Fin n → ℝ≥0) (f : Fin m ↪o Fin n), Monotone t →
      (besqChainLaw δ x n t).map (fun v i ↦ v (f i)) = besqChainLaw δ x m (t ∘ f)
  | n, m, t, f, ht => by
      by_cases hmn : m = n
      · subst hmn
        have hf_eq : (f : Fin m → Fin m) = id := by
          have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
          let e : Fin m ≃o Fin m := OrderIso.ofRelIsoLT
            ⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, fun {a b} ↦ f.lt_iff_lt⟩
          have hid : e = OrderIso.refl (Fin m) := Subsingleton.elim e (OrderIso.refl (Fin m))
          funext i
          exact congrFun (congrArg DFunLike.coe hid) i
        have hcomp : (fun v : Fin m → ℝ ↦ fun i : Fin m ↦ v (f i)) = id := by
          funext v i; simp [hf_eq]
        rw [hcomp, Measure.map_id]
        congr 1; funext i; simp [hf_eq]
      · have hle : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
        have hlt : m < n := lt_of_le_of_ne hle hmn
        have hnot_surj : ¬ Function.Surjective f := by
          intro hs
          have hcard := Fintype.card_le_of_surjective f hs
          simp only [Fintype.card_fin] at hcard
          omega
        obtain ⟨k, hk⟩ : ∃ k : Fin n, ∀ i : Fin m, f i ≠ k := by
          simpa [Function.Surjective] using hnot_surj
        cases n with
        | zero => omega
        | succ n' =>
          have hfactor : ∃ g : Fin m ↪o Fin n', ∀ i : Fin m, k.succAbove (g i) = f i := by
            have hex (i : Fin m) : ∃ j : Fin n', k.succAbove j = f i :=
              Fin.exists_succAbove_eq (hk i)
            choose gfun hgf using hex
            refine ⟨OrderEmbedding.ofStrictMono gfun ?_, hgf⟩
            intro a b hab
            have hlt_f : f a < f b := f.strictMono hab
            rw [← hgf a, ← hgf b] at hlt_f
            exact (Fin.succAbove_lt_succAbove_iff (p := k)).mp hlt_f
          obtain ⟨g, hg⟩ := hfactor
          have hmeas1 : Measurable
              (fun v : Fin (n' + 1) → ℝ ↦ fun i : Fin n' ↦ v (k.succAbove i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          have hmeas2 : Measurable (fun v : Fin n' → ℝ ↦ fun i : Fin m ↦ v (g i)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply _
          have hcomp : (fun v : Fin (n' + 1) → ℝ ↦ fun i : Fin m ↦ v (f i)) =
              (fun w : Fin n' → ℝ ↦ fun i : Fin m ↦ w (g i)) ∘
                fun v i ↦ v (k.succAbove i) := by
            funext v i; simp [hg]
          rw [hcomp, ← Measure.map_map hmeas2 hmeas1,
            map_succAbove_besqChainLaw hδ x t ht k,
            map_strictMono_besqChainLaw hδ x (t ∘ k.succAbove) g
              (ht.comp (Fin.strictMono_succAbove k).monotone)]
          congr 1; funext i; simp [hg]

/-- Projective family of finite-dimensional $\mathrm{BESQ}^\delta$ laws indexed by `I : Finset ℝ≥0`,
defined by transporting `besqChainLaw δ x I.card (I.orderEmbOfFin rfl)` along `I.orderIsoOfFin rfl`.
-/
@[expose] def besqProjectiveFamily (δ x : ℝ) (I : Finset ℝ≥0) : Measure (∀ _ : I, ℝ) :=
  (besqChainLaw δ x I.card (I.orderEmbOfFin rfl)).map
    (fun v (t : I) ↦ v ((I.orderIsoOfFin rfl).symm t))

/-- Definitional unfolding of `ProbabilityTheory.besqProjectiveFamily`. -/
theorem besqProjectiveFamily_def (δ x : ℝ) (I : Finset ℝ≥0) :
    besqProjectiveFamily δ x I =
      (besqChainLaw δ x I.card (I.orderEmbOfFin rfl)).map
        (fun v (t : I) ↦ v ((I.orderIsoOfFin rfl).symm t)) := rfl

/-- Each marginal in `ProbabilityTheory.besqProjectiveFamily` is a probability measure for
$\delta \ge 0$. -/
theorem isProbabilityMeasure_besqProjectiveFamily {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) (I : Finset ℝ≥0) :
    IsProbabilityMeasure (besqProjectiveFamily δ x I) := by
  rw [besqProjectiveFamily_def]
  have := isProbabilityMeasure_besqChainLaw hδ x I.card (I.orderEmbOfFin rfl)
  have hm : Measurable
      (fun v : Fin I.card → ℝ ↦ fun t : I ↦ v ((I.orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply _
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- `ProbabilityTheory.besqProjectiveFamily δ x` is a projective measure family for every
$\delta \ge 0$. -/
theorem isProjectiveMeasureFamily_besqProjectiveFamily {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ ℝ) (besqProjectiveFamily δ x) := by
  intro I J hJI
  rw [besqProjectiveFamily_def, besqProjectiveFamily_def]
  have hmI : Measurable
      (fun v : Fin I.card → ℝ ↦ fun t : I ↦ v ((I.orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply _
  have hmJ : Measurable
      (fun v : Fin J.card → ℝ ↦ fun t : J ↦ v ((J.orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply _
  symm
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ ℝ) hJI) hmI]
  let f : Fin J.card ↪o Fin I.card :=
    OrderEmbedding.ofStrictMono
      (fun k ↦ (I.orderIsoOfFin rfl).symm
        ⟨(J.orderIsoOfFin rfl k).1, hJI (J.orderIsoOfFin rfl k).2⟩)
      (fun a b hab ↦ by
        rw [OrderIso.lt_iff_lt]
        exact Subtype.mk_lt_mk.mpr
          (Subtype.coe_lt_coe.mpr ((J.orderIsoOfFin rfl).strictMono hab)))
  have hcomp : ((Finset.restrict₂ (π := fun _ ↦ ℝ) hJI) ∘
      fun (v : Fin I.card → ℝ) (t : I) ↦ v ((I.orderIsoOfFin rfl).symm t)) =
      (fun (w : Fin J.card → ℝ) (t : J) ↦ w ((J.orderIsoOfFin rfl).symm t)) ∘
        fun (v : Fin I.card → ℝ) (k : Fin J.card) ↦ v (f k) := by
    funext v t
    change v ((I.orderIsoOfFin rfl).symm ⟨t.1, hJI t.2⟩) =
      v ((I.orderIsoOfFin rfl).symm
        ⟨((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm t)).1, _⟩)
    congr 2
    exact Subtype.ext
      (congrArg (fun a : J ↦ a.1) ((J.orderIsoOfFin rfl).apply_symm_apply t).symm)
  have hf_meas : Measurable (fun v : Fin I.card → ℝ ↦ fun k : Fin J.card ↦ v (f k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply _
  rw [hcomp, ← Measure.map_map hmJ hf_meas,
    map_strictMono_besqChainLaw hδ x (I.orderEmbOfFin rfl) f (I.orderEmbOfFin rfl).monotone]
  congr 2
  funext k
  have hval : ((I.orderIsoOfFin rfl) (f k) : ℝ≥0) = (J.orderIsoOfFin rfl k : ℝ≥0) := by
    simp [f]
  exact hval

/-- Raw Kolmogorov projective limit measure of $\mathrm{BESQ}^\delta$ on the product space
`ℝ≥0 → ℝ` (totalized to `Measure.dirac 0` when $\delta < 0$). -/
def besqRawLaw (δ x : ℝ) : Measure (ℝ≥0 → ℝ) :=
  if hδ : 0 ≤ δ then
    let _ : ∀ I : Finset ℝ≥0, IsProbabilityMeasure (besqProjectiveFamily δ x I) :=
      isProbabilityMeasure_besqProjectiveFamily hδ x
    MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ≥0 ↦ ℝ) (besqProjectiveFamily δ x)
      (isProjectiveMeasureFamily_besqProjectiveFamily hδ x)
  else Measure.dirac 0

/-- Definitional unfolding of `ProbabilityTheory.besqRawLaw` for $\delta \ge 0$. -/
theorem besqRawLaw_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    let _ : ∀ I : Finset ℝ≥0, IsProbabilityMeasure (besqProjectiveFamily δ x I) :=
      isProbabilityMeasure_besqProjectiveFamily hδ x
    besqRawLaw δ x =
      MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ≥0 ↦ ℝ) (besqProjectiveFamily δ x)
        (isProjectiveMeasureFamily_besqProjectiveFamily hδ x) := by
  simp [besqRawLaw, hδ]

/-- For every $\delta \ge 0$, `ProbabilityTheory.besqRawLaw δ x` is a probability measure. -/
theorem isProbabilityMeasure_besqRawLaw {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    IsProbabilityMeasure (besqRawLaw δ x) := by
  let _ : ∀ I : Finset ℝ≥0, IsProbabilityMeasure (besqProjectiveFamily δ x I) :=
    isProbabilityMeasure_besqProjectiveFamily hδ x
  rw [besqRawLaw_of_nonneg hδ x]
  infer_instance

/-- Pushing `besqRawLaw δ x` forward along `I.restrict` recovers `besqProjectiveFamily δ x I`. -/
@[simp]
theorem map_restrict_besqRawLaw {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) (I : Finset ℝ≥0) :
    (besqRawLaw δ x).map I.restrict = besqProjectiveFamily δ x I := by
  let _ : ∀ J : Finset ℝ≥0, IsProbabilityMeasure (besqProjectiveFamily δ x J) :=
    isProbabilityMeasure_besqProjectiveFamily hδ x
  rw [besqRawLaw_of_nonneg hδ x, map_restrict_projectiveLimit]

end ProjectiveFamily

end ProbabilityTheory
