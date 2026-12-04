module

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.Distributions.SizeBias
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.BorelCantelli.FatouSet
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Kesten's Size-Biased Galton–Watson Tree and Filtered Martingale Drift

Constructs Kesten's size-biased Galton–Watson tree measure
`ProbabilityTheory.kestenTreeProdMeasure` on `(ℕ → ℕ × ℕ) × (List ℕ → ℕ)` pairing i.i.d. spine
transitions `ProbabilityTheory.kestenSpineStepMeasure` (size-biased offspring `natSizeBias μ` and
uniform special child choice) with an independent Galton–Watson forest
`ProbabilityTheory.gwTreeMeasure μ`.

## Main declarations

- `ProbabilityTheory.kestenSpineChoiceKernel`, `ProbabilityTheory.kestenSpineStepMeasure`,
  `ProbabilityTheory.kestenTreeProdMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_kestenTreeProdMeasure`:
  canonical spine-choice kernel, size-biased spine step law, and Kesten product tree measure.
- `ProbabilityTheory.kestenSpineWord`, `ProbabilityTheory.kestenConfig`,
  `ProbabilityTheory.kestenGenSize`, `ProbabilityTheory.kestenBallSize`,
  `ProbabilityTheory.kestenOddGenSum`, `ProbabilityTheory.kestenTreeFiltration`:
  spine word path, grafted reproduction configuration, generation and ball sizes, odd-generation
  partial sums, and natural spine-forest filtration.
- `ProbabilityTheory.one_le_kestenGenSize_ae`, `ProbabilityTheory.one_le_kestenOddGenSum_ae`:
  almost-sure spine survival across all generations.
- `ProbabilityTheory.kesten_condExp_genSize`, `ProbabilityTheory.kesten_condExp_genSize_comap`:
  conditional expectation martingale-drift identity for critical finite-variance offspring laws.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Kesten spine kernel, size-biased tree measure, configuration, and filtration -/

section DefinitionsAndBasicAPI

/-- Markov kernel choosing uniformly from `Finset.range k` when `k ≠ 0`, and `Measure.dirac 0`
when `k = 0`. -/
def kestenSpineChoiceKernel : Kernel ℕ ℕ where
  toFun k := if k = 0 then Measure.dirac 0 else Measure.uniformOfFinset (Finset.range k)
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `ProbabilityTheory.kestenSpineChoiceKernel`. -/
theorem kestenSpineChoiceKernel_def :
    kestenSpineChoiceKernel = ⟨fun k ↦ if k = 0 then Measure.dirac 0 else
      Measure.uniformOfFinset (Finset.range k), measurable_of_countable _⟩ := rfl

/-- Evaluation of `ProbabilityTheory.kestenSpineChoiceKernel` at `k = 0`. -/
@[simp, grind =] theorem kestenSpineChoiceKernel_zero :
    kestenSpineChoiceKernel 0 = Measure.dirac 0 := by rw [kestenSpineChoiceKernel_def]; simp

/-- Evaluation of `ProbabilityTheory.kestenSpineChoiceKernel` at `k ≠ 0`. -/
@[simp, grind =] theorem kestenSpineChoiceKernel_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    kestenSpineChoiceKernel k = Measure.uniformOfFinset (Finset.range k) := by
  rw [kestenSpineChoiceKernel_def]; simp [hk]

instance instIsMarkovKernelKestenSpineChoiceKernel : IsMarkovKernel kestenSpineChoiceKernel where
  isProbabilityMeasure k := by
    by_cases hk : k = 0
    · rw [hk, kestenSpineChoiceKernel_zero]; infer_instance
    · rw [kestenSpineChoiceKernel_of_ne_zero hk]; refine ⟨?_⟩
      simp only [Measure.uniformOfFinset_apply, mem_univ, Finset.filter_true, Finset.card_range]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)

/-- One-step spine measure pairing `natSizeBias μ` with uniform special child index. -/
def kestenSpineStepMeasure (μ : Measure ℕ) : Measure (ℕ × ℕ) :=
  (natSizeBias μ).compProd kestenSpineChoiceKernel

/-- Definitional unfolding of `ProbabilityTheory.kestenSpineStepMeasure`. -/
theorem kestenSpineStepMeasure_def (μ : Measure ℕ) :
    kestenSpineStepMeasure μ = (natSizeBias μ).compProd kestenSpineChoiceKernel := rfl

private lemma isFiniteMeasure_natSizeBias (μ : Measure ℕ) : IsFiniteMeasure (natSizeBias μ) := by
  rw [natSizeBias_def]
  have := Measure.isZeroOrProbabilityMeasure_weighted (μ := μ) (w := fun k : ℕ ↦ (k : ℝ≥0))
  infer_instance

/-- First marginal of `ProbabilityTheory.kestenSpineStepMeasure` is `ProbabilityTheory.natSizeBias`.
-/
@[simp, grind =] theorem kestenSpineStepMeasure_fst (μ : Measure ℕ) :
    (kestenSpineStepMeasure μ).fst = natSizeBias μ := by
  have := isFiniteMeasure_natSizeBias μ; rw [kestenSpineStepMeasure_def, Measure.fst_compProd]

/-- Almost surely under `ProbabilityTheory.kestenSpineStepMeasure`, `step.2 < step.1`. -/
theorem ae_snd_lt_fst_kestenSpineStepMeasure (μ : Measure ℕ) :
    ∀ᵐ step : ℕ × ℕ ∂kestenSpineStepMeasure μ, step.2 < step.1 := by
  classical
  have := isFiniteMeasure_natSizeBias μ; rw [kestenSpineStepMeasure_def]
  refine Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete ?_
  have hne0 : ∀ᵐ k : ℕ ∂natSizeBias μ, k ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun k hk ↦ by simpa using hk) (natSizeBias_singleton_zero μ)
  filter_upwards [hne0] with k hk
  rw [kestenSpineChoiceKernel_of_ne_zero hk, ae_iff,
    show {i : ℕ | ¬i < k} = ⋃ i ∈ {i : ℕ | ¬i < k}, {i} from (Set.biUnion_of_singleton _).symm,
    measure_biUnion_null_iff (Set.to_countable _)]
  exact fun i hi ↦ Measure.uniformOfFinset_apply_singleton_of_notMem (by simpa using hi)

private lemma lintegral_natCast_pos_and_ne_top (μ : Measure ℕ) [hμ : HasFiniteOffspringMean μ]
    (hm_pos : 0 < offspringMean μ) :
    0 < (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) ∧ (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) ≠ ∞ := by
  rw [show (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (offspringMean μ) from by
    rw [show (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from
      funext fun _ ↦ by simp, offspringMean_def, ← ofReal_integral_eq_lintegral_ofReal
      hμ.integrable_natCast (ae_of_all _ fun k ↦ Nat.cast_nonneg k)]]
  exact ⟨ENNReal.ofReal_pos.mpr hm_pos, ENNReal.ofReal_ne_top⟩

/-- When `μ` has positive finite offspring mean, `ProbabilityTheory.kestenSpineStepMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_kestenSpineStepMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm_pos : 0 < offspringMean μ) : IsProbabilityMeasure (kestenSpineStepMeasure μ) := by
  obtain ⟨hpos, hfin⟩ := lintegral_natCast_pos_and_ne_top μ hm_pos
  have := isProbabilityMeasure_natSizeBias hpos hfin
  rw [kestenSpineStepMeasure_def]; infer_instance

/-- Kesten's size-biased Galton–Watson product tree measure on `(ℕ → ℕ × ℕ) × (List ℕ → ℕ)`. -/
def kestenTreeProdMeasure (μ : Measure ℕ) : Measure ((ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :=
  (Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)).prod (gwTreeMeasure μ)

/-- Definitional unfolding of `ProbabilityTheory.kestenTreeProdMeasure`. -/
theorem kestenTreeProdMeasure_def (μ : Measure ℕ) :
    kestenTreeProdMeasure μ =
      (Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)).prod (gwTreeMeasure μ) := rfl

/-- When `μ` has positive finite offspring mean, `ProbabilityTheory.kestenTreeProdMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_kestenTreeProdMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm_pos : 0 < offspringMean μ) : IsProbabilityMeasure (kestenTreeProdMeasure μ) := by
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  rw [kestenTreeProdMeasure_def]; infer_instance

/-- Ulam–Harris word of the `n`-th vertex along the Kesten spine determined by `s : ℕ → ℕ × ℕ`.
-/
def kestenSpineWord (s : ℕ → ℕ × ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => kestenSpineWord s n ++ [(s n).2]

/-- At generation `0`, `ProbabilityTheory.kestenSpineWord` is the root `[]`. -/
@[simp, grind =] theorem kestenSpineWord_zero (s : ℕ → ℕ × ℕ) : kestenSpineWord s 0 = [] := rfl

/-- Recursive step for `ProbabilityTheory.kestenSpineWord`. -/
@[simp, grind =] theorem kestenSpineWord_succ (s : ℕ → ℕ × ℕ) (n : ℕ) :
    kestenSpineWord s (n + 1) = kestenSpineWord s n ++ [(s n).2] := rfl

/-- The `n`-th Kesten spine word has length `n`. -/
@[simp, grind =] theorem length_kestenSpineWord (s : ℕ → ℕ × ℕ) (n : ℕ) :
    (kestenSpineWord s n).length = n := by induction n with | zero => rfl | succ _ ih => simp [ih]

private lemma kestenSpineWord_eq_ofFn (s : ℕ → ℕ × ℕ) (n : ℕ) :
    kestenSpineWord s n = List.ofFn (fun i : Fin n ↦ (s i).2) := by
  induction n with | zero => simp | succ _ ih =>
    rw [kestenSpineWord_succ, ih, List.ofFn_succ', List.concat_eq_append]; rfl

private lemma kestenSpineWord_congr_of_lt {s₁ s₂ : ℕ → ℕ × ℕ} {n : ℕ}
    (h : ∀ k < n, s₁ k = s₂ k) : kestenSpineWord s₁ n = kestenSpineWord s₂ n := by
  simp only [kestenSpineWord_eq_ofFn]; congr 1; funext i; exact congrArg Prod.snd (h i.1 i.2)

private lemma kestenSpineWord_succ_prefix_of_lt {s : ℕ → ℕ × ℕ} {k m : ℕ} (hkm : k < m) :
    kestenSpineWord s (k + 1) <+: kestenSpineWord s m := by
  induction m with
  | zero => exact (Nat.not_lt_zero k hkm).elim
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with h | rfl
    · exact (ih h).trans (List.prefix_append _ _)
    · exact List.prefix_rfl

private lemma kestenSpineWord_snoc_ne_kestenSpineWord {s : ℕ → ℕ × ℕ} {k i : ℕ}
    (hi : i ≠ (s k).2) (w : List ℕ) :
    kestenSpineWord s k ++ [i] ++ w ≠
      kestenSpineWord s (kestenSpineWord s k ++ [i] ++ w).length := by
  intro heq
  have hlen : (kestenSpineWord s k ++ [i] ++ w).length = k + 1 + w.length := by simp; omega
  have hp := kestenSpineWord_succ_prefix_of_lt (s := s) (show k < k + 1 + w.length by omega)
  rw [← hlen, ← heq, kestenSpineWord_succ, List.append_assoc, List.prefix_append_right_inj] at hp
  rcases hp with ⟨z, hz⟩
  simp only [List.singleton_append, List.cons.injEq] at hz
  exact hi hz.1.symm

/-- Off-spine descendant words `kestenSpineWord s k ++ [i] ++ w` (`i ≠ (s k).2`) uniquely determine
`(k, i, w)`. -/
theorem kestenSpineWord_snoc_inj_left {s : ℕ → ℕ × ℕ} {k₁ k₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ ≠ (s k₁).2) (hi₂ : i₂ ≠ (s k₂).2) {w₁ w₂ : List ℕ}
    (heq : kestenSpineWord s k₁ ++ [i₁] ++ w₁ = kestenSpineWord s k₂ ++ [i₂] ++ w₂) :
    k₁ = k₂ ∧ i₁ = i₂ ∧ w₁ = w₂ := by
  have hlt : ∀ {a b c d : ℕ} {u₁ u₂ : List ℕ}, a < b → c ≠ (s a).2 →
      kestenSpineWord s a ++ [c] ++ u₁ = kestenSpineWord s b ++ [d] ++ u₂ → False := by
    intro a b c d u₁ u₂ hab hc h
    have hp := (kestenSpineWord_succ_prefix_of_lt (s := s) hab).trans
      ((List.prefix_append (kestenSpineWord s b) [d]).trans
        (List.prefix_append (kestenSpineWord s b ++ [d]) u₂))
    rw [← h, kestenSpineWord_succ, List.append_assoc, List.prefix_append_right_inj] at hp
    rcases hp with ⟨z, hz⟩
    simp only [List.singleton_append, List.cons.injEq] at hz
    exact hc hz.1.symm
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact (hlt h hi₁ heq).elim
  · have hc : [i₁] ++ w₁ = [i₂] ++ w₂ := by
      simpa [List.append_assoc] using congrArg (List.drop (kestenSpineWord s k₁).length) heq
    simp only [List.singleton_append, List.cons.injEq] at hc; exact ⟨rfl, hc.1, hc.2⟩
  · exact (hlt h hi₂ heq.symm).elim

/-- Grafted Ulam–Harris reproduction configuration of Kesten's tree. -/
def kestenConfig (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) : List ℕ → ℕ :=
  fun u ↦ if u = kestenSpineWord p.1 u.length then (p.1 u.length).1 else p.2 u

/-- Definitional unfolding of `ProbabilityTheory.kestenConfig`. -/
theorem kestenConfig_def (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenConfig p = fun u ↦ if u = kestenSpineWord p.1 u.length then
      (p.1 u.length).1 else p.2 u := rfl

/-- Pointwise evaluation of `ProbabilityTheory.kestenConfig`. -/
@[grind =] theorem kestenConfig_apply (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (u : List ℕ) :
    kestenConfig p u = if u = kestenSpineWord p.1 u.length then
      (p.1 u.length).1 else p.2 u := rfl

/-- Along the Kesten spine, `ProbabilityTheory.kestenConfig` returns `(p.1 n).1`. -/
@[simp, grind =] theorem kestenConfig_kestenSpineWord (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) :
    kestenConfig p (kestenSpineWord p.1 n) = (p.1 n).1 := by simp [kestenConfig_apply]

/-- Off the Kesten spine (`i ≠ (p.1 k).2`), shifting `ProbabilityTheory.kestenConfig` to
`kestenSpineWord p.1 k ++ [i]` coincides identically with the corresponding shift of `p.2`. -/
@[grind =]
theorem ulamHarrisShift_kestenConfig_of_ne (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) {k i : ℕ}
    (hi : i ≠ (p.1 k).2) :
    ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) (kestenConfig p) =
      ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2 := by
  ext w; rw [ulamHarrisShift_apply, ulamHarrisShift_apply, kestenConfig_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (kestenSpineWord_snoc_ne_kestenSpineWord hi w)

@[fun_prop] theorem measurable_kestenConfig :
    Measurable (kestenConfig : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) → List ℕ → ℕ) := by
  refine measurable_pi_iff.mpr fun u ↦ ?_
  have hs : MeasurableSet {p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) | u = kestenSpineWord p.1 u.length} := by
    rw [show {p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) | u = kestenSpineWord p.1 u.length} =
        ⋂ i : Fin u.length, {p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) | (p.1 i.1).2 = u[i.1]} from by
      ext p; simp only [mem_ofPred, mem_iInter, kestenSpineWord_eq_ofFn]
      exact ⟨fun hu i ↦ by simpa using (congrArg (fun l : List ℕ ↦ l[i.1]?) hu).symm,
        fun hi ↦ List.ext_getElem (by simp) fun j hj _ ↦ by simpa using (hi ⟨j, hj⟩).symm⟩]
    exact MeasurableSet.iInter fun i ↦ ((measurable_of_countable Prod.snd).comp
      ((measurable_pi_apply i.1).comp measurable_fst)) (measurableSet_singleton _)
  simp_rw [kestenConfig_apply]
  exact Measurable.ite hs ((measurable_of_countable Prod.fst).comp
    ((measurable_pi_apply u.length).comp measurable_fst))
    ((measurable_pi_apply u).comp measurable_snd)

/-- Generation-`n` population size of Kesten's tree. -/
def kestenGenSize (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) : ℕ :=
  ulamHarrisGenSize (kestenConfig p) n

/-- Definitional unfolding of `ProbabilityTheory.kestenGenSize`. -/
theorem kestenGenSize_def (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenGenSize p = fun n ↦ ulamHarrisGenSize (kestenConfig p) n := rfl

/-- Pointwise evaluation of `ProbabilityTheory.kestenGenSize`. -/
@[grind =] theorem kestenGenSize_apply (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) :
    kestenGenSize p n = ulamHarrisGenSize (kestenConfig p) n := rfl

/-- At generation `0`, Kesten's tree has `1` individual (the root). -/
@[simp, grind =] theorem kestenGenSize_zero (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenGenSize p 0 = 1 := by rw [kestenGenSize_apply, ulamHarrisGenSize_zero]

/-- At generation `1`, Kesten's tree has `(p.1 0).1` individuals. -/
@[simp, grind =] theorem kestenGenSize_one (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenGenSize p 1 = (p.1 0).1 := by
  rw [kestenGenSize_apply, ulamHarrisGenSize_one]; simpa using kestenConfig_kestenSpineWord p 0

@[fun_prop] theorem measurable_kestenGenSize (n : ℕ) :
    Measurable (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ kestenGenSize p n) :=
  (measurable_ulamHarrisGenSize n).comp measurable_kestenConfig

/-- Closed geodesic ball size up to generation `n` in Kesten's tree. -/
def kestenBallSize (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) : ℕ :=
  ulamHarrisBallSize (kestenConfig p) n

/-- Definitional unfolding of `ProbabilityTheory.kestenBallSize`. -/
theorem kestenBallSize_def (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenBallSize p = fun n ↦ ulamHarrisBallSize (kestenConfig p) n := rfl

/-- Pointwise evaluation of `ProbabilityTheory.kestenBallSize`. -/
@[grind =] theorem kestenBallSize_apply (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) :
    kestenBallSize p n = ulamHarrisBallSize (kestenConfig p) n := rfl

/-- At radius `0`, the closed geodesic ball of Kesten's tree has size `1`. -/
@[simp, grind =] theorem kestenBallSize_zero (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenBallSize p 0 = 1 := by rw [kestenBallSize_apply, ulamHarrisBallSize_eq_sum]; simp

/-- Cumulative generation-sum identity for `ProbabilityTheory.kestenBallSize`. -/
theorem kestenBallSize_eq_sum (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) :
    kestenBallSize p n = ∑ k ∈ Finset.range (n + 1), kestenGenSize p k := by
  rw [kestenBallSize_apply, ulamHarrisBallSize_eq_sum]; rfl

@[fun_prop] theorem measurable_kestenBallSize (n : ℕ) :
    Measurable (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ kestenBallSize p n) :=
  (measurable_ulamHarrisBallSize n).comp measurable_kestenConfig

/-- Sum of population sizes in odd generations `2 * k + 1` for `k < n` in Kesten's tree. -/
def kestenOddGenSum (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, kestenGenSize p (2 * k + 1)

/-- Definitional unfolding of `ProbabilityTheory.kestenOddGenSum`. -/
theorem kestenOddGenSum_def (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenOddGenSum p = fun n ↦ ∑ k ∈ Finset.range n, kestenGenSize p (2 * k + 1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.kestenOddGenSum`. -/
@[grind =] theorem kestenOddGenSum_apply (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) :
    kestenOddGenSum p n = ∑ k ∈ Finset.range n, kestenGenSize p (2 * k + 1) := rfl

/-- At `n = 0`, `ProbabilityTheory.kestenOddGenSum` equals `0`. -/
@[simp, grind =] theorem kestenOddGenSum_zero (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :
    kestenOddGenSum p 0 = 0 := by simp [kestenOddGenSum_apply]

/-- Step recursion for `ProbabilityTheory.kestenOddGenSum`. -/
@[simp, grind =] theorem kestenOddGenSum_succ (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) (n : ℕ) :
    kestenOddGenSum p (n + 1) = kestenOddGenSum p n + kestenGenSize p (2 * n + 1) := by
  simp [kestenOddGenSum_apply, Finset.sum_range_succ]

/-- Comparison between the odd-generation partial sum and `ProbabilityTheory.kestenBallSize`. -/
theorem kestenOddGenSum_le_kestenBallSize (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) {n : ℕ}
    (hn : 1 ≤ n) : kestenOddGenSum p ((n - 1) / 2 + 1) ≤ kestenBallSize p n := by
  rw [kestenOddGenSum_apply, kestenBallSize_eq_sum,
    ← Finset.sum_image (f := fun k ↦ kestenGenSize p k) (g := fun k ↦ 2 * k + 1)
      fun _ _ _ _ h ↦ by dsimp at h; omega]
  refine Finset.sum_le_sum_of_subset fun m hm ↦ ?_
  rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk ⊢
  have := Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hk); have := Nat.mul_div_le (n - 1) 2; omega

@[fun_prop] theorem measurable_kestenOddGenSum (n : ℕ) :
    Measurable (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ kestenOddGenSum p n) :=
  Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_kestenGenSize (2 * k + 1)

/-- Natural filtration on `(ℕ → ℕ × ℕ) × (List ℕ → ℕ)` generated by spine steps `p.1 k` (`k < n`)
and normal offspring counts `p.2 u` (`u.length < n`). -/
def kestenTreeFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → ℕ × ℕ) × (List ℕ → ℕ))) where
  seq n :=
    (⨆ k ∈ {k : ℕ | k < n},
      MeasurableSpace.comap (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ p.1 k) inferInstance) ⊔
    (⨆ u ∈ {u : List ℕ | u.length < n},
      MeasurableSpace.comap (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ p.2 u) inferInstance)
  mono' _ _ hmn := sup_le
    (le_trans (iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk hmn, le_rfl⟩) le_sup_left)
    (le_trans (iSup₂_mono' fun u hu ↦ ⟨u, lt_of_lt_of_le hu hmn, le_rfl⟩) le_sup_right)
  le' _ := sup_le
    (iSup₂_le fun k _ ↦ ((measurable_pi_apply k).comp measurable_fst).comap_le)
    (iSup₂_le fun u _ ↦ ((measurable_pi_apply u).comp measurable_snd).comap_le)

/-- Definitional unfolding of `ProbabilityTheory.kestenTreeFiltration` at level `n`. -/
theorem kestenTreeFiltration_def (n : ℕ) :
    kestenTreeFiltration n =
      (⨆ k ∈ {k : ℕ | k < n},
        MeasurableSpace.comap (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ p.1 k) inferInstance) ⊔
      (⨆ u ∈ {u : List ℕ | u.length < n},
        MeasurableSpace.comap (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ p.2 u) inferInstance) := rfl

end DefinitionsAndBasicAPI

/-! ### 2. Filtration measurability, spine aliveness, and block independence -/

section FiltrationAndSpineStructure

private abbrev KestenOmega := (ℕ → ℕ × ℕ) × (List ℕ → ℕ)

private def kestenPrefixProj (n : ℕ) (p : KestenOmega) :
    ({k : ℕ // k < n} → ℕ × ℕ) × ({u : List ℕ // u.length < n} → ℕ) :=
  (fun k ↦ p.1 k.1, fun u ↦ p.2 u.1)

private def kestenPrefixExtend (n : ℕ)
    (q : ({k : ℕ // k < n} → ℕ × ℕ) × ({u : List ℕ // u.length < n} → ℕ)) : KestenOmega :=
  (fun k ↦ if h : k < n then q.1 ⟨k, h⟩ else (0, 0),
   fun u ↦ if h : u.length < n then q.2 ⟨u, h⟩ else 0)

private lemma measurable_prodMk_of {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {f : α → β} {g : α → γ}
    (hf : Measurable[mα] f) (hg : Measurable[mα] g) : Measurable[mα] (fun a ↦ (f a, g a)) := by
  rw [measurable_iff_comap_le]; change MeasurableSpace.comap _ (MeasurableSpace.prod _ _) ≤ mα
  rw [MeasurableSpace.comap_prodMk]; exact sup_le hf.comap_le hg.comap_le

private lemma measurable_pi_of {α ι : Type*} {β : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable[mα] (fun a ↦ f a i)) : Measurable[mα] f := by
  rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  exact iSup_le fun i ↦ by rw [MeasurableSpace.comap_comp]; exact (hf i).comap_le

private lemma measurable_comp_of {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {f : β → γ} {g : α → β}
    (hf : Measurable f) (hg : Measurable[mα] g) : Measurable[mα] (f ∘ g) := by
  rw [measurable_iff_comap_le, ← MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_mono hf.comap_le).trans hg.comap_le

private lemma measurable_kestenPrefixProj_filtration (n : ℕ) :
    Measurable[kestenTreeFiltration n] (kestenPrefixProj n) :=
  measurable_prodMk_of
    (measurable_pi_of fun k ↦ Measurable.of_comap_le <| le_trans
      (le_iSup₂ (f := fun j (_ : j < n) ↦ MeasurableSpace.comap (fun p : KestenOmega ↦ p.1 j)
        inferInstance) k.1 k.2) le_sup_left)
    (measurable_pi_of fun u ↦ Measurable.of_comap_le <| le_trans
      (le_iSup₂ (f := fun v (_ : v.length < n) ↦
        MeasurableSpace.comap (fun p : KestenOmega ↦ p.2 v) inferInstance) u.1 u.2) le_sup_right)

private lemma measurable_kestenPrefixExtend (n : ℕ) : Measurable (kestenPrefixExtend n) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun k ↦ ?_) (measurable_pi_iff.mpr fun u ↦ ?_)
  · change Measurable fun q : ({k : ℕ // k < n} → ℕ × ℕ) × ({u : List ℕ // u.length < n} → ℕ) ↦
      if h : k < n then q.1 ⟨k, h⟩ else (0, 0)
    split_ifs with h
    exacts [(measurable_pi_apply (⟨k, h⟩ : {k : ℕ // k < n})).comp measurable_fst, measurable_const]
  · change Measurable fun q : ({k : ℕ // k < n} → ℕ × ℕ) × ({u : List ℕ // u.length < n} → ℕ) ↦
      if h : u.length < n then q.2 ⟨u, h⟩ else 0
    split_ifs with h
    exacts [(measurable_pi_apply (⟨u, h⟩ : {u : List ℕ // u.length < n})).comp measurable_snd,
      measurable_const]

private lemma kestenGenFinset_kestenPrefixExtend_eq (n : ℕ) (p : KestenOmega) {m : ℕ}
    (hm : m ≤ n) :
    ulamHarrisGenFinset (kestenConfig (kestenPrefixExtend n (kestenPrefixProj n p))) m =
      ulamHarrisGenFinset (kestenConfig p) m := by
  refine ulamHarrisGenFinset_congr_of_length_lt fun v hv ↦ ?_
  have hv' : v.length < n := hv.trans_le hm
  rw [kestenConfig_apply, kestenConfig_apply, kestenSpineWord_congr_of_lt
    (s₁ := (kestenPrefixExtend n (kestenPrefixProj n p)).1) (s₂ := p.1) fun k hk ↦ by
      simp [kestenPrefixExtend, kestenPrefixProj, hk.trans hv']]
  simp only [kestenPrefixExtend, kestenPrefixProj, hv', ↓reduceDIte]

/-- For `m ≤ n`, `fun p ↦ kestenGenSize p m` is measurable with respect to
`ProbabilityTheory.kestenTreeFiltration n`. -/
theorem measurable_kestenGenSize_filtration {m n : ℕ} (hmn : m ≤ n) :
    Measurable[kestenTreeFiltration n]
      (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ kestenGenSize p m) := by
  rw [show (fun p : KestenOmega ↦ kestenGenSize p m) =
      (fun p : KestenOmega ↦ kestenGenSize p m) ∘ (kestenPrefixExtend n ∘ kestenPrefixProj n)
      from funext fun p ↦ by
        simp only [Function.comp_apply, kestenGenSize_apply, ulamHarrisGenSize_apply,
          kestenGenFinset_kestenPrefixExtend_eq n p hmn]]
  exact ((measurable_kestenGenSize m).comp (measurable_kestenPrefixExtend n)).comp
    (measurable_kestenPrefixProj_filtration n)

/-- Adaptedness of `n ↦ (kestenGenSize · n : ℝ)` to `ProbabilityTheory.kestenTreeFiltration`. -/
theorem adapted_kestenGenSize :
    Adapted kestenTreeFiltration
      (fun n (p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)) ↦ (kestenGenSize p n : ℝ)) :=
  fun n ↦ Measurable.comp (measurable_of_countable (Nat.cast : ℕ → ℝ))
    (measurable_kestenGenSize_filtration (n := n) le_rfl)

private lemma measurable_kestenSpineIdx_filtration (n : ℕ) :
    Measurable[kestenTreeFiltration n] (fun (p : KestenOmega) (i : Fin n) ↦ (p.1 i.1).2) :=
  measurable_pi_of fun i ↦ (measurable_of_countable Prod.snd).comp <| Measurable.of_comap_le <|
    le_trans (le_iSup₂ (f := fun j (_ : j < n) ↦
      MeasurableSpace.comap (fun p : KestenOmega ↦ p.1 j) inferInstance) i.1 i.2) le_sup_left

private lemma indep_prod_sup {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁]
    [mΩ₂ : MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {m₁₁ m₁₂ : MeasurableSpace Ω₁} {m₂₁ m₂₂ : MeasurableSpace Ω₂}
    (hm₁₁ : m₁₁ ≤ mΩ₁) (hm₁₂ : m₁₂ ≤ mΩ₁) (hm₂₁ : m₂₁ ≤ mΩ₂) (hm₂₂ : m₂₂ ≤ mΩ₂)
    (h₁ : Indep m₁₁ m₁₂ P₁) (h₂ : Indep m₂₁ m₂₂ P₂) :
    Indep (m₁₁.prod m₂₁) (m₁₂.prod m₂₂) (@Measure.prod Ω₁ Ω₂ mΩ₁ mΩ₂ P₁ P₂) := by
  refine IndepSets.indep (Ω := Ω₁ × Ω₂) (m1 := m₁₁.prod m₂₁)
    (m2 := m₁₂.prod m₂₂) (_mΩ := mΩ₁.prod mΩ₂) (μ := @Measure.prod Ω₁ Ω₂ mΩ₁ mΩ₂ P₁ P₂)
    (MeasurableSpace.prod_mono hm₁₁ hm₂₁) (MeasurableSpace.prod_mono hm₁₂ hm₂₂)
    (@isPiSystem_prod Ω₁ Ω₂ m₁₁ m₂₁) (@isPiSystem_prod Ω₁ Ω₂ m₁₂ m₂₂)
    (@generateFrom_prod Ω₁ Ω₂ m₁₁ m₂₁).symm (@generateFrom_prod Ω₁ Ω₂ m₁₂ m₂₂).symm ?_
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply, Set.prod_inter_prod]
  rw [@Measure.prod_prod Ω₁ Ω₂ mΩ₁ mΩ₂, @Measure.prod_prod Ω₁ Ω₂ mΩ₁ mΩ₂,
    @Measure.prod_prod Ω₁ Ω₂ mΩ₁ mΩ₂, (Indep_iff _ _ P₁).1 h₁ A₁ A₂ hA₁ hA₂,
    (Indep_iff _ _ P₂).1 h₂ B₁ B₂ hB₁ hB₂, mul_mul_mul_comm]

private lemma blockSigma_comap_eq {Ω₁ Ω₂ ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (Z : ∀ i, Ω₁ → β i) (f : Ω₂ → Ω₁) (S : Set ι) :
    (TauCeti.Probability.blockSigma Z S).comap f =
      TauCeti.Probability.blockSigma (fun i ω ↦ Z i (f ω)) S := by
  rw [TauCeti.Probability.blockSigma_def, TauCeti.Probability.blockSigma_def,
    MeasurableSpace.comap_iSup]
  congr 1; funext i; rw [MeasurableSpace.comap_iSup]; congr 1; funext hi
  rw [MeasurableSpace.comap_comp]; rfl

/-- Under `ProbabilityTheory.kestenTreeProdMeasure μ`, the generation-`n` spine step and normal
offspring counts `(p.1 n, (p.2 u)_{u.length = n})` are independent of
`ProbabilityTheory.kestenTreeFiltration n`. -/
theorem indep_kestenTreeFiltration_step (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm_pos : 0 < offspringMean μ) (n : ℕ) :
    Indep
      (MeasurableSpace.comap
        (fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦
          (p.1 n, fun u : {u : List ℕ // u.length = n} ↦ p.2 u.1)) inferInstance)
      (kestenTreeFiltration n) (kestenTreeProdMeasure μ) := by
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  have h1 := TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_infinitePi (X := fun _ (x : ℕ × ℕ) ↦ x) (fun _ ↦ measurable_id))
    (μ := Measure.infinitePi fun _ : ℕ ↦ kestenSpineStepMeasure μ)
    (fun k ↦ measurable_pi_apply k)
    (Set.disjoint_singleton_left.mpr (show n ∉ {k : ℕ | k < n} from lt_irrefl n))
  have h2 := TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_eval_gwTreeMeasure μ)
    (S := {u : List ℕ | u.length = n}) (T := {u : List ℕ | u.length < n})
    (fun u ↦ measurable_pi_apply u)
    (Set.disjoint_left.mpr fun _ (hu1 : _ = n) (hu2 : _ < n) ↦ absurd hu1 (ne_of_lt hu2))
  have hprod := indep_prod_sup
    (TauCeti.Probability.blockSigma_le {n} fun k _ ↦ measurable_pi_apply k)
    (TauCeti.Probability.blockSigma_le {k : ℕ | k < n} fun k _ ↦ measurable_pi_apply k)
    (TauCeti.Probability.blockSigma_le {u : List ℕ | u.length = n} fun u _ ↦ measurable_pi_apply u)
    (TauCeti.Probability.blockSigma_le {u : List ℕ | u.length < n} fun u _ ↦ measurable_pi_apply u)
    h1 h2
  have hfilt : (TauCeti.Probability.blockSigma (fun k (s : ℕ → ℕ × ℕ) ↦ s k) {k : ℕ | k < n}).prod
      (TauCeti.Probability.blockSigma (fun u (ω : List ℕ → ℕ) ↦ ω u)
        {u : List ℕ | u.length < n}) = kestenTreeFiltration n := by
    rw [MeasurableSpace.prod, blockSigma_comap_eq, blockSigma_comap_eq, kestenTreeFiltration_def]
    simp only [TauCeti.Probability.blockSigma_def]
  rw [hfilt, ← kestenTreeProdMeasure_def] at hprod
  refine indep_of_indep_of_le_left hprod (Measurable.comap_le (measurable_prodMk_of ?_ ?_))
  · refine Measurable.of_comap_le (le_trans ?_ le_sup_left); rw [blockSigma_comap_eq]
    exact (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun k (p : KestenOmega) ↦ p.1 k) (rfl : n ∈ ({n} : Set ℕ))).comap_le
  · refine measurable_pi_of fun u ↦ Measurable.of_comap_le (le_trans ?_ le_sup_right)
    rw [blockSigma_comap_eq]
    exact (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun v (p : KestenOmega) ↦ p.2 v) u.2).comap_le

private lemma measurableSet_forall_snd_lt_fst :
    MeasurableSet {p : KestenOmega | ∀ n : ℕ, (p.1 n).2 < (p.1 n).1} := by
  rw [show {p : KestenOmega | ∀ n : ℕ, (p.1 n).2 < (p.1 n).1} =
      ⋂ n : ℕ, (fun p : KestenOmega ↦ p.1 n) ⁻¹' {step : ℕ × ℕ | step.2 < step.1} by ext; simp]
  exact MeasurableSet.iInter fun n ↦ ((measurable_pi_apply n).comp measurable_fst)
    MeasurableSet.of_discrete

/-- Almost surely under `ProbabilityTheory.kestenTreeProdMeasure μ`, every spine vertex chooses a
valid child index `(p.1 n).2 < (p.1 n).1`. -/
theorem ae_forall_snd_lt_fst_kestenTreeProdMeasure (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm_pos : 0 < offspringMean μ) :
    ∀ᵐ p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ∂kestenTreeProdMeasure μ,
      ∀ n : ℕ, (p.1 n).2 < (p.1 n).1 := by
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  have h1 : ∀ᵐ s : ℕ → ℕ × ℕ ∂Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ),
      ∀ n : ℕ, (s n).2 < (s n).1 := by
    rw [ae_all_iff]; intro n
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ) n
      ).quasiMeasurePreserving.ae (ae_snd_lt_fst_kestenSpineStepMeasure μ)
  rw [kestenTreeProdMeasure_def]
  exact (Measure.ae_prod_iff_ae_ae (p := fun p : KestenOmega ↦ ∀ n : ℕ, (p.1 n).2 < (p.1 n).1)
    measurableSet_forall_snd_lt_fst).mpr (h1.mono fun _ hs ↦ ae_of_all _ fun _ ↦ hs)

private lemma kestenSpineWord_mem_genFinset {p : KestenOmega}
    (hs : ∀ k : ℕ, (p.1 k).2 < (p.1 k).1) (n : ℕ) :
    kestenSpineWord p.1 n ∈ ulamHarrisGenFinset (kestenConfig p) n := by
  rw [mem_ulamHarrisGenFinset]; refine ⟨length_kestenSpineWord p.1 n, ?_⟩
  induction n with
  | zero => exact ulamHarrisAlive_nil _
  | succ n ih =>
    rw [kestenSpineWord_succ, ulamHarrisAlive_snoc, ih, Bool.true_and, decide_eq_true_eq,
      kestenConfig_kestenSpineWord]; exact hs n

/-- Almost surely under `ProbabilityTheory.kestenTreeProdMeasure μ`, `1 ≤ kestenGenSize p n` for
all `n : ℕ`. -/
theorem one_le_kestenGenSize_ae (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm_pos : 0 < offspringMean μ) (n : ℕ) :
    ∀ᵐ p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ∂kestenTreeProdMeasure μ, 1 ≤ kestenGenSize p n := by
  filter_upwards [ae_forall_snd_lt_fst_kestenTreeProdMeasure μ hm_pos] with p hp
  rw [kestenGenSize_apply, ulamHarrisGenSize_apply, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  exact ⟨kestenSpineWord p.1 n, kestenSpineWord_mem_genFinset hp n⟩

/-- Almost surely under `ProbabilityTheory.kestenTreeProdMeasure μ`, `1 ≤ kestenOddGenSum p n` for
every `1 ≤ n`. -/
theorem one_le_kestenOddGenSum_ae (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hm_pos : 0 < offspringMean μ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ∂kestenTreeProdMeasure μ, 1 ≤ kestenOddGenSum p n := by
  filter_upwards [one_le_kestenGenSize_ae μ hm_pos 1] with p hp
  exact hp.trans (Finset.single_le_sum (f := fun k ↦ kestenGenSize p (2 * k + 1))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn))

private lemma ulamHarrisGenFinset_kestenConfig_eq {p : KestenOmega}
    (hs : ∀ k : ℕ, (p.1 k).2 < (p.1 k).1) (n : ℕ) :
    ulamHarrisGenFinset (kestenConfig p) n =
      insert (kestenSpineWord p.1 n) ((Finset.range n).biUnion fun k ↦
        ((Finset.range (p.1 k).1).erase (p.1 k).2).biUnion fun i ↦
          (ulamHarrisGenFinset (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
            (n - k - 1)).image fun w ↦ kestenSpineWord p.1 k ++ [i] ++ w) := by
  induction n with
  | zero => simp [ulamHarrisGenFinset_zero]
  | succ n ih =>
    rw [ulamHarrisGenFinset_succ, ih, Finset.biUnion_insert, Finset.range_add_one,
      Finset.biUnion_insert]
    have hsp : (Finset.range (kestenConfig p (kestenSpineWord p.1 n))).image
        (fun j ↦ kestenSpineWord p.1 n ++ [j]) =
        insert (kestenSpineWord p.1 (n + 1)) (((Finset.range (p.1 n).1).erase (p.1 n).2).biUnion
          fun i ↦ (ulamHarrisGenFinset (ulamHarrisShift (kestenSpineWord p.1 n ++ [i]) p.2)
            (n + 1 - n - 1)).image fun w ↦ kestenSpineWord p.1 n ++ [i] ++ w) := by
      rw [kestenConfig_kestenSpineWord, ← Finset.insert_erase (Finset.mem_range.mpr (hs n)),
        Finset.image_insert, kestenSpineWord_succ, show n + 1 - n - 1 = 0 by omega,
        Finset.erase_insert (Finset.notMem_erase _ _)]
      congr 1; ext u; simp [ulamHarrisGenFinset_zero, eq_comm]
    rw [hsp, Finset.insert_union]; congr 1; congr 1; rw [Finset.biUnion_biUnion]
    refine Finset.biUnion_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [Finset.biUnion_biUnion]
    refine Finset.biUnion_congr rfl fun i hi ↦ ?_
    rw [show n + 1 - k - 1 = (n - k - 1) + 1 by omega, ulamHarrisGenFinset_succ]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, j, hj, rfl⟩
      refine ⟨w ++ [j], ⟨w, hw, j, ?_, rfl⟩, by simp [List.append_assoc]⟩
      rwa [← ulamHarrisShift_kestenConfig_of_ne p (Finset.mem_erase.mp hi).1, ulamHarrisShift_apply]
    · rintro ⟨_, ⟨w, hw, j, hj, rfl⟩, rfl⟩
      refine ⟨kestenSpineWord p.1 k ++ [i] ++ w, ⟨w, hw, rfl⟩, j, ?_, by simp [List.append_assoc]⟩
      rwa [← ulamHarrisShift_kestenConfig_of_ne p (Finset.mem_erase.mp hi).1,
        ulamHarrisShift_apply] at hj

/-- Decomposition of generation `n` of Kesten's tree into the spine vertex plus all side trees
branched off spine generations `k < n`. -/
theorem kestenGenSize_eq_one_add_sum {p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ)}
    (hs : ∀ k : ℕ, (p.1 k).2 < (p.1 k).1) (n : ℕ) :
    kestenGenSize p n = 1 + ∑ k ∈ Finset.range n,
      ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
        ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) (n - k - 1) := by
  have hnot : kestenSpineWord p.1 n ∉ (Finset.range n).biUnion fun k ↦
      ((Finset.range (p.1 k).1).erase (p.1 k).2).biUnion fun i ↦
        (ulamHarrisGenFinset (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)
          (n - k - 1)).image fun w ↦ kestenSpineWord p.1 k ++ [i] ++ w := by
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, not_exists, not_and]
    intro k _ i hi w hw heq
    have hlen : (kestenSpineWord p.1 k ++ [i] ++ w).length = n := by
      rw [mem_ulamHarrisGenFinset] at hw; simp [hw.1]; omega
    exact kestenSpineWord_snoc_ne_kestenSpineWord (Finset.mem_erase.mp hi).1 w (hlen ▸ heq)
  rw [kestenGenSize_apply, ulamHarrisGenSize_apply, ulamHarrisGenFinset_kestenConfig_eq hs n,
    Finset.card_insert_of_notMem hnot, add_comm, Finset.card_biUnion]
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ List.append_cancel_left h,
        ulamHarrisGenSize_apply]
    · intro i₁ hi₁ i₂ hi₂ hne; refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
      rcases Finset.mem_image.mp hu₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨w₂, _, heq⟩
      exact (kestenSpineWord_snoc_inj_left (Finset.mem_erase.mp hi₁).1
        (Finset.mem_erase.mp hi₂).1 heq.symm).2.1
  · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    rcases Finset.mem_biUnion.mp hu₁ with ⟨i₁, hi₁, hwu₁⟩
    rcases Finset.mem_biUnion.mp hu₂ with ⟨i₂, hi₂, hwu₂⟩
    rcases Finset.mem_image.mp hwu₁ with ⟨w₁, _, rfl⟩
    rcases Finset.mem_image.mp hwu₂ with ⟨w₂, _, heq⟩
    exact (kestenSpineWord_snoc_inj_left (Finset.mem_erase.mp hi₁).1
      (Finset.mem_erase.mp hi₂).1 heq.symm).1

end FiltrationAndSpineStructure

/-! ### 3. Conditional expectation martingale-drift identity -/

section ConditionalExpectationDrift

private lemma integrable_natCast_of_sq {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  h2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (show k ≤ k * k by cases k <;> simp [Nat.mul_succ]))

/-- First moment of the spine offspring count under `ProbabilityTheory.kestenSpineStepMeasure`
for a critical finite-variance offspring law `μ`. -/
theorem integral_natCast_kestenSpineStepMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ∫ step : ℕ × ℕ, (step.1 : ℝ) ∂kestenSpineStepMeasure μ =
      1 + variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  have hmap : ∫ step : ℕ × ℕ, (step.1 : ℝ) ∂kestenSpineStepMeasure μ =
      ∫ k : ℕ, (k : ℝ) ∂natSizeBias μ := by
    rw [← kestenSpineStepMeasure_fst μ, Measure.fst,
      integral_map measurable_fst.aemeasurable (by fun_prop)]
  have hsub := integral_natCast_natSizeBias_sub_eq (μ := μ)
    (by simpa [offspringMean_def] using hm_pos) h2
  have hvar : variance (fun k : ℕ ↦ (k : ℝ)) μ =
      ∫ k : ℕ, ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂μ) ^ 2 ∂μ :=
    variance_eq_integral (measurable_of_countable _).aemeasurable
  simp_rw [← offspringMean_def] at hsub; rw [hm, div_one] at hsub
  rw [← offspringMean_def, hm] at hvar; rw [hmap, ← offspringMean_def]; linarith

/-- Integrability of the spine offspring count under `ProbabilityTheory.kestenSpineStepMeasure`
for a critical finite-variance offspring law `μ`. -/
theorem integrable_natCast_kestenSpineStepMeasure (μ : Measure ℕ)
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun step : ℕ × ℕ ↦ (step.1 : ℝ)) (kestenSpineStepMeasure μ) := by
  have hm_pos' : 0 < ∫ k : ℕ, (k : ℝ) ∂μ := by rw [← offspringMean_def, hm]; norm_num
  have hint := integrable_natCast_natSizeBias hm_pos' h2
  rw [← kestenSpineStepMeasure_fst μ, Measure.fst] at hint
  exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hint

private lemma measurable_kestenGenFinset_filtration (n : ℕ) :
    Measurable[kestenTreeFiltration n]
      (fun p : KestenOmega ↦ ulamHarrisGenFinset (kestenConfig p) n) := by
  have halive : ∀ u : List ℕ, Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u) := by
    intro u; induction u using List.reverseRecOn with
    | nil => simp only [ulamHarrisAlive_nil]; exact measurable_const
    | append_singleton v i ih =>
      simp_rw [ulamHarrisAlive_snoc]
      exact (measurable_of_countable (fun q : Bool × Bool ↦ q.1 && q.2)).comp
        (ih.prodMk ((measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp
          (measurable_pi_apply v)))
  refine (@measurable_finset_iff (List ℕ) KestenOmega (kestenTreeFiltration n) _).mpr fun u ↦ ?_
  rw [show (fun p : KestenOmega ↦ u ∈ ulamHarrisGenFinset (kestenConfig p) n) =
      ((fun ω : List ℕ → ℕ ↦ u.length = n ∧ ulamHarrisAlive ω u = true) ∘
        kestenConfig ∘ kestenPrefixExtend n) ∘ kestenPrefixProj n from funext fun p ↦ by
      simp only [Function.comp_apply]
      rw [← mem_ulamHarrisGenFinset, kestenGenFinset_kestenPrefixExtend_eq n p le_rfl,
        mem_ulamHarrisGenFinset]]
  exact measurable_comp_of ((((measurable_of_countable (fun b : Bool ↦ u.length = n ∧ b = true)
    ).comp (halive u)).comp measurable_kestenConfig).comp (measurable_kestenPrefixExtend n))
    (measurable_kestenPrefixProj_filtration n)

/-- Measurability of finite sums of shifted subtree observables along a spine index finset `B`. -/
theorem measurable_spineBranchSum (B : Finset ℕ) (g : ℕ → (List ℕ → ℕ) → ℝ)
    (hg : ∀ k, Measurable (g k)) :
    Measurable fun p : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦
      ∑ k ∈ B, ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
        g k (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) := by
  refine Finset.measurable_sum B fun k _ ↦ ?_
  let h : ((ℕ × ℕ) × (Fin k → ℕ)) × (List ℕ → ℕ) → ℝ := fun q ↦
    ∑ i ∈ (Finset.range q.1.1.1).erase q.1.1.2, g k (ulamHarrisShift (List.ofFn q.1.2 ++ [i]) q.2)
  have hh : Measurable h := by
    refine measurable_from_prod_countable_right fun a ↦ ?_
    change Measurable fun q : List ℕ → ℕ ↦
      ∑ i ∈ (Finset.range a.1.1).erase a.1.2, g k (ulamHarrisShift (List.ofFn a.2 ++ [i]) q)
    exact Finset.measurable_sum _ fun i _ ↦ (hg k).comp (measurable_ulamHarrisShift _)
  rw [show (fun p : KestenOmega ↦ ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
      g k (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2)) =
      fun p : KestenOmega ↦ h ((p.1 k, fun i : Fin k ↦ (p.1 i.1).2), p.2) from
      funext fun p ↦ by dsimp only [h]; simp_rw [← kestenSpineWord_eq_ofFn]]
  exact hh.comp ((((measurable_pi_apply k).comp measurable_fst).prodMk ((measurable_pi_iff.mpr
    fun i : Fin k ↦ (measurable_of_countable Prod.snd).comp (measurable_pi_apply i.1)).comp
    measurable_fst)).prodMk measurable_snd)

private lemma lintegral_ulamHarrisGenSize_shift (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (v : List ℕ) (r : ℕ) :
    ∫⁻ ω : List ℕ → ℕ, (ulamHarrisGenSize (ulamHarrisShift v ω) r : ℝ≥0∞) ∂gwTreeMeasure μ = 1 := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hmp := measurePreserving_ulamHarrisShift_gwTreeMeasure μ v
  have hm_cast : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞)) := measurable_of_countable _
  have h1 :
      ∫⁻ ω : List ℕ → ℕ, (ulamHarrisGenSize (ulamHarrisShift v ω) r : ℝ≥0∞) ∂gwTreeMeasure μ =
      ∫⁻ ω : List ℕ → ℕ,
        (ulamHarrisGenSize ω r : ℝ≥0∞) ∂((gwTreeMeasure μ).map (ulamHarrisShift v)) :=
    (lintegral_map (hm_cast.comp (measurable_ulamHarrisGenSize r)) hmp.measurable).symm
  rw [h1, hmp.map_eq, ← lintegral_map hm_cast (measurable_ulamHarrisGenSize r),
    gwTreeMeasure_map_ulamHarrisGenSize μ r,
    show (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from funext fun _ ↦ by simp,
    ← ofReal_integral_eq_lintegral_ofReal
      (instHasFiniteOffspringMeanGwDescendantMeasure μ r).integrable_natCast
      (ae_of_all _ fun k ↦ Nat.cast_nonneg k),
    ← offspringMean_def, offspringMean_gwDescendantMeasure, hm, one_pow, ENNReal.ofReal_one]

private lemma integrable_kestenGenSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (m : ℕ) :
    Integrable (fun p : KestenOmega ↦ (kestenGenSize p m : ℝ)) (kestenTreeProdMeasure μ) := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  refine ⟨((measurable_of_countable Nat.cast).comp
      (measurable_kestenGenSize m)).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  let g_real : KestenOmega → ℝ := fun p ↦ (1 : ℝ) + ∑ k ∈ Finset.range m,
    ∑ i ∈ (Finset.range (p.1 k).1).erase (p.1 k).2,
      (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord p.1 k ++ [i]) p.2) (m - k - 1) : ℝ)
  have hg_meas : Measurable g_real := measurable_const.add (measurable_spineBranchSum
    (Finset.range m) (fun k ω ↦ (ulamHarrisGenSize ω (m - k - 1) : ℝ))
    (fun k ↦ (measurable_of_countable Nat.cast).comp (measurable_ulamHarrisGenSize _)))
  have hcongr : (fun p : KestenOmega ↦ ‖(kestenGenSize p m : ℝ)‖ₑ) =ᵐ[kestenTreeProdMeasure μ]
      fun p : KestenOmega ↦ ENNReal.ofReal (g_real p) := by
    filter_upwards [ae_forall_snd_lt_fst_kestenTreeProdMeasure μ hm_pos] with p hp
    rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _)]; simp [g_real, kestenGenSize_eq_one_add_sum hp m]
  rw [lintegral_congr_ae hcongr, kestenTreeProdMeasure_def,
    lintegral_prod _ hg_meas.ennreal_ofReal.aemeasurable]
  have h_inner : ∀ s : ℕ → ℕ × ℕ,
      ∫⁻ ω : List ℕ → ℕ, ENNReal.ofReal (g_real (s, ω)) ∂gwTreeMeasure μ =
        1 + ∑ k ∈ Finset.range m, (((Finset.range (s k).1).erase (s k).2).card : ℝ≥0∞) := by
    intro s
    have hfun : (fun ω : List ℕ → ℕ ↦ ENNReal.ofReal (g_real (s, ω))) =
        fun ω ↦ (1 : ℝ≥0∞) + ∑ k ∈ Finset.range m, ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
          (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω)
            (m - k - 1) : ℝ≥0∞) := by
      funext ω
      simp only [g_real, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_one,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _, ENNReal.ofReal_natCast]
    rw [hfun, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum (Finset.range m) (f := fun k ω ↦
        ∑ i ∈ (Finset.range (s k).1).erase (s k).2,
          (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω) (m - k - 1) : ℝ≥0∞))
        fun k _ ↦ Finset.measurable_sum _ fun i _ ↦ (measurable_of_countable Nat.cast).comp
          ((measurable_ulamHarrisGenSize _).comp (measurable_ulamHarrisShift _))]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_finsetSum ((Finset.range (s k).1).erase (s k).2) (f := fun i ω ↦
        (ulamHarrisGenSize (ulamHarrisShift (kestenSpineWord s k ++ [i]) ω) (m - k - 1) : ℝ≥0∞))
        fun i _ ↦ (measurable_of_countable Nat.cast).comp
          ((measurable_ulamHarrisGenSize _).comp (measurable_ulamHarrisShift _)),
      Finset.sum_congr rfl fun i _ ↦ lintegral_ulamHarrisGenSize_shift μ hm h2 _ _,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h_inner]
  calc ∫⁻ s : ℕ → ℕ × ℕ, (1 + ∑ k ∈ Finset.range m,
          (((Finset.range (s k).1).erase (s k).2).card : ℝ≥0∞))
        ∂Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ)
      ≤ ∫⁻ s : ℕ → ℕ × ℕ, (1 + ∑ k ∈ Finset.range m, ((s k).1 : ℝ≥0∞))
          ∂Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ) :=
        lintegral_mono fun s ↦ by gcongr with k; exact Finset.card_erase_le.trans (by simp)
    _ = 1 + ∑ k ∈ Finset.range m, ∫⁻ s : ℕ → ℕ × ℕ, ((s k).1 : ℝ≥0∞)
          ∂Measure.infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum (Finset.range m) (f := fun k (s : ℕ → ℕ × ℕ) ↦ ((s k).1 : ℝ≥0∞))
            fun k _ ↦ (measurable_of_countable (fun step : ℕ × ℕ ↦ (step.1 : ℝ≥0∞))).comp
              (measurable_pi_apply k)]
    _ < ∞ := by
        refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.sum_lt_top.mpr fun k _ ↦ ?_⟩
        have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ kestenSpineStepMeasure μ) k
        rw [← lintegral_map (measurable_of_countable (fun step : ℕ × ℕ ↦ (step.1 : ℝ≥0∞)))
          hmp.measurable, hmp.map_eq,
          show (fun step : ℕ × ℕ ↦ (step.1 : ℝ≥0∞)) =
            fun step : ℕ × ℕ ↦ ENNReal.ofReal (step.1 : ℝ) from funext fun _ ↦ by simp,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_natCast_kestenSpineStepMeasure μ hm h2)
            (ae_of_all _ fun step ↦ Nat.cast_nonneg _)]
        exact ENNReal.ofReal_lt_top

private lemma kesten_condExp_genSize_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (n : ℕ) :
    (kestenTreeProdMeasure μ)[fun p : KestenOmega ↦ (kestenGenSize p (n + 1) : ℝ) |
        kestenTreeFiltration n] =ᵐ[kestenTreeProdMeasure μ]
      fun p ↦ (kestenGenSize p n : ℝ) + variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenSpineStepMeasure μ hm_pos
  have := isProbabilityMeasure_kestenTreeProdMeasure μ hm_pos
  let P := kestenTreeProdMeasure μ
  let σ2 := variance (fun k : ℕ ↦ (k : ℝ)) μ
  let Y_type := (ℕ × ℕ) × ({u : List ℕ // u.length = n} → ℕ)
  let Y : KestenOmega → Y_type := fun p ↦ (p.1 n, fun u ↦ p.2 u.1)
  have hY_meas : Measurable Y := ((measurable_pi_apply n).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1).comp measurable_snd)
  have hY_law : P.map Y = (kestenSpineStepMeasure μ).prod
      (Measure.infinitePi (fun _ : {u : List ℕ // u.length = n} ↦ μ)) := by
    change P.map (Prod.map (fun s : ℕ → ℕ × ℕ ↦ s n)
      (fun (ω : List ℕ → ℕ) (u : {u : List ℕ // u.length = n}) ↦ ω u.1)) = _
    rw [show P = kestenTreeProdMeasure μ from rfl, kestenTreeProdMeasure_def,
      ← Measure.map_prod_map _ _ (measurable_pi_apply n)
        (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1),
      Measure.infinitePi_map_eval, gwTreeMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective]
  have hcoord : ∀ u : {u : List ℕ // u.length = n},
      Integrable (fun y : Y_type ↦ (y.2 u : ℝ)) (P.map Y) ∧
        ∫ y : Y_type, (y.2 u : ℝ) ∂(P.map Y) = 1 := fun u ↦ by
    have hmp : MeasurePreserving (fun y : Y_type ↦ y.2 u) (P.map Y) μ := by
      rw [hY_law]
      exact (measurePreserving_eval_infinitePi _ u).comp MeasureTheory.measurePreserving_snd
    exact ⟨(hmp.integrable_comp (by fun_prop)).mpr (integrable_natCast_of_sq h2),
      (integral_map hmp.measurable.aemeasurable (by fun_prop)).symm.trans
        (by rw [hmp.map_eq, ← offspringMean_def, hm])⟩
  have hfst_int : Integrable (fun y : Y_type ↦ (y.1.1 : ℝ)) (P.map Y) := by
    rw [hY_law]; exact (MeasureTheory.measurePreserving_fst.integrable_comp (by fun_prop)).mpr
      (integrable_natCast_kestenSpineStepMeasure μ hm h2)
  have hfst_val : ∫ y : Y_type, (y.1.1 : ℝ) ∂(P.map Y) = 1 + σ2 := by
    rw [hY_law, integral_fun_fst (fun step : ℕ × ℕ ↦ (step.1 : ℝ)), probReal_univ, one_smul,
      integral_natCast_kestenSpineStepMeasure μ hm h2]
  let α_type := Finset (List ℕ) × (Fin n → ℕ)
  let X : KestenOmega → α_type :=
    fun p ↦ (ulamHarrisGenFinset (kestenConfig p) n, fun i : Fin n ↦ (p.1 i.1).2)
  let f : α_type × Y_type → ℝ := fun q ↦ (if List.ofFn q.1.2 ∈ q.1.1 then (q.2.1.1 : ℝ) else 0) +
    ∑ u ∈ q.1.1.erase (List.ofFn q.1.2), if h : u.length = n then (q.2.2 ⟨u, h⟩ : ℝ) else 0
  have hf_meas : Measurable f := by
    refine measurable_from_prod_countable_right fun a ↦ ?_
    change Measurable fun y : Y_type ↦ (if List.ofFn a.2 ∈ a.1 then (y.1.1 : ℝ) else 0) +
      ∑ u ∈ a.1.erase (List.ofFn a.2), if h : u.length = n then (y.2 ⟨u, h⟩ : ℝ) else 0
    refine Measurable.add ?_ (Finset.measurable_sum _ fun u _ ↦ ?_)
    · split_ifs
      exacts [(measurable_of_countable Nat.cast).comp
        ((measurable_of_countable Prod.fst).comp measurable_fst), measurable_const]
    · split_ifs with hu
      exacts [(measurable_of_countable Nat.cast).comp
        ((measurable_pi_apply (⟨u, hu⟩ : {u : List ℕ // u.length = n})).comp measurable_snd),
        measurable_const]
  have hae_eq : (fun p : KestenOmega ↦ (kestenGenSize p (n + 1) : ℝ)) =ᵐ[P]
      fun p : KestenOmega ↦ f (X p, Y p) := by
    filter_upwards [ae_forall_snd_lt_fst_kestenTreeProdMeasure μ hm_pos] with p hp
    have hmem := kestenSpineWord_mem_genFinset hp n
    rw [kestenGenSize_apply, ulamHarrisGenSize_succ_eq_sum, Nat.cast_sum,
      ← Finset.add_sum_erase _ _ hmem]
    dsimp [f, X, Y]
    simp only [(kestenSpineWord_eq_ofFn p.1 n).symm, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
      kestenConfig_kestenSpineWord p n]
    refine congrArg _ (Finset.sum_congr rfl fun u hu ↦ ?_)
    have hlen : u.length = n := (mem_ulamHarrisGenFinset.mp (Finset.mem_erase.mp hu).2).1
    rw [kestenConfig_apply, ite_eq_right_iff.mpr fun heq ↦
      absurd (hlen ▸ heq) (Finset.mem_erase.mp hu).1, ite_eq_left_iff.mpr fun h' ↦ (h' hlen).elim]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (μ := P)
    (kestenTreeFiltration.le n) (measurable_prodMk_of (measurable_kestenGenFinset_filtration n)
      (measurable_kestenSpineIdx_filtration n)) hY_meas
    (indep_kestenTreeFiltration_step μ hm_pos n) hf_meas.stronglyMeasurable
    ((integrable_kestenGenSize μ hm h2 (n + 1)).congr hae_eq)
  refine (condExp_congr_ae hae_eq).trans (hce.trans ?_)
  filter_upwards [ae_forall_snd_lt_fst_kestenTreeProdMeasure μ hm_pos] with p hp
  have hmem := kestenSpineWord_mem_genFinset hp n
  dsimp only [f, X]; simp only [(kestenSpineWord_eq_ofFn p.1 n).symm, hmem, ↓reduceIte]
  rw [integral_add hfst_int (integrable_finsetSum _ fun u _ ↦ by
        split_ifs with hu; exacts [(hcoord ⟨u, hu⟩).1, integrable_const 0]),
      integral_finsetSum _ fun u _ ↦ by
        split_ifs with hu; exacts [(hcoord ⟨u, hu⟩).1, integrable_const 0], hfst_val]
  have hterm : ∀ u ∈ (ulamHarrisGenFinset (kestenConfig p) n).erase (kestenSpineWord p.1 n),
      (∫ y : Y_type, (if h : u.length = n then (y.2 ⟨u, h⟩ : ℝ) else 0) ∂(P.map Y)) = 1 :=
    fun u hu ↦ by
      have hlen : u.length = n := (mem_ulamHarrisGenFinset.mp (Finset.mem_erase.mp hu).2).1
      simp only [hlen, ↓reduceDIte, (hcoord ⟨u, hlen⟩).2]
  have h1le : 1 ≤ kestenGenSize p n := by
    rw [kestenGenSize_apply, ulamHarrisGenSize_apply, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    exact ⟨_, hmem⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hmem, ← ulamHarrisGenSize_apply, ← kestenGenSize_apply,
    Nat.cast_sub h1le, Nat.cast_one]
  ring

/-- **Filtered martingale drift**: for a critical finite-variance offspring law `μ`
(`offspringMean μ = 1`, finite second moment) and `m ≤ n`, the conditional expectation of
`kestenGenSize p n` given `ProbabilityTheory.kestenTreeFiltration m` equals
`(kestenGenSize p m : ℝ) + ((n - m : ℕ) : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ` almost surely.
-/
theorem kesten_condExp_genSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {m n : ℕ} (hmn : m ≤ n) :
    (kestenTreeProdMeasure μ)[fun p ↦ (kestenGenSize p n : ℝ) | kestenTreeFiltration m]
      =ᵐ[kestenTreeProdMeasure μ]
        fun p ↦ (kestenGenSize p m : ℝ) +
          ((n - m : ℕ) : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenTreeProdMeasure μ hm_pos
  let P := kestenTreeProdMeasure μ
  let σ2 := variance (fun k : ℕ ↦ (k : ℝ)) μ
  induction hmn with
  | refl =>
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (kestenTreeFiltration.le m)
      ((measurable_of_countable Nat.cast).comp
        (measurable_kestenGenSize_filtration (n := m) le_rfl)).stronglyMeasurable
      (integrable_kestenGenSize μ hm h2 m))
  | @step k hk ih =>
    have htower := (condExp_condExp_of_le (μ := P)
      (kestenTreeFiltration.mono hk) (kestenTreeFiltration.le k)
      (f := fun p : KestenOmega ↦ (kestenGenSize p (k + 1) : ℝ))).symm
    have hadd := condExp_add (integrable_kestenGenSize μ hm h2 k) (integrable_const σ2)
      (kestenTreeFiltration m)
    have hconst : P[fun _ : KestenOmega ↦ σ2 | kestenTreeFiltration m] =ᵐ[P] fun _ ↦ σ2 :=
      EventuallyEq.of_eq (l := ae P) (condExp_const (μ := P) (kestenTreeFiltration.le m) σ2)
    refine htower.trans ((condExp_congr_ae (kesten_condExp_genSize_succ μ hm h2 k)).trans
      (hadd.trans ?_))
    filter_upwards [ih, hconst] with p hp hc
    simp only [Pi.add_apply] at hp hc ⊢; rw [hp, hc, Nat.succ_sub hk, Nat.cast_succ]; ring

/-- **Size-conditioned martingale drift**: for a critical finite-variance offspring law `μ`
and `m ≤ n`, the conditional expectation of `kestenGenSize p n` given
`MeasurableSpace.comap (fun p ↦ kestenGenSize p m) inferInstance` equals
`(kestenGenSize p m : ℝ) + ((n - m : ℕ) : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ` almost surely.
-/
theorem kesten_condExp_genSize_comap (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : offspringMean μ = 1) (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {m n : ℕ} (hmn : m ≤ n) :
    (kestenTreeProdMeasure μ)[fun p ↦ (kestenGenSize p n : ℝ) |
        MeasurableSpace.comap (fun p ↦ kestenGenSize p m) inferInstance]
      =ᵐ[kestenTreeProdMeasure μ]
        fun p ↦ (kestenGenSize p m : ℝ) +
          ((n - m : ℕ) : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_sq h2⟩
  have hm_pos : 0 < offspringMean μ := by linarith
  have := isProbabilityMeasure_kestenTreeProdMeasure μ hm_pos
  let mZ : MeasurableSpace KestenOmega :=
    MeasurableSpace.comap (fun p : KestenOmega ↦ kestenGenSize p m) inferInstance
  have hmZ_le : mZ ≤ kestenTreeFiltration m :=
    (measurable_kestenGenSize_filtration (n := m) le_rfl).comap_le
  have htower := (condExp_condExp_of_le (μ := kestenTreeProdMeasure μ) hmZ_le
    (kestenTreeFiltration.le m) (f := fun p : KestenOmega ↦ (kestenGenSize p n : ℝ))).symm
  have hsm : StronglyMeasurable[mZ] (fun p : KestenOmega ↦ (kestenGenSize p m : ℝ) +
      ((n - m : ℕ) : ℝ) * variance (fun k : ℕ ↦ (k : ℝ)) μ) :=
    ((measurable_of_countable Nat.cast |>.comp (comap_measurable _)).add
      measurable_const).stronglyMeasurable
  refine htower.trans ((condExp_congr_ae (kesten_condExp_genSize μ hm h2 hmn)).trans
    (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hmZ_le.trans (kestenTreeFiltration.le m))
      hsm ((integrable_kestenGenSize μ hm h2 m).add (integrable_const _)))))

end ConditionalExpectationDrift

end ProbabilityTheory
