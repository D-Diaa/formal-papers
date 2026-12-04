module

public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Finite-Partition Two-Part Codebooks and Generalized Source Coding

General foundations for Bayesian prior predictive mass functions, finite-partition two-part
codebooks, induced coding sub-probabilities, escort distributions, and Campbell's
exponential-average source coding criterion:

- **Prior predictive PMF**: $r(x) = \int_\Theta p(x \mid \theta) \, d\pi(\theta)$ as a `PMF 𝒳`
  on a countable alphabet `𝒳` (`InformationTheory.priorPredictivePMF`).
- **Finite-partition two-part codebooks**: a partition of `𝒳` into $k$ nonempty cells together
  with strictly positive assertion probabilities $q_1, \dots, q_k$ summing to $1$ and per-cell
  parameter codepoints $\theta_1, \dots, \theta_k$ (`InformationTheory.Codebook`), along with
  cell-partition properties and fiberwise `tsum` decomposition.
- **Two-part codelength and induced coding sub-probability**:
  $\Lambda(x) = -\log q_{j(x)} - \log p(x \mid \theta_{j(x)})$ (`InformationTheory.codelength`)
  and $Q(x) = q_{j(x)} p(x \mid \theta_{j(x)})$ (`InformationTheory.codingSubPMF`), satisfying
  $\sum_x Q(x) \le 1$.
- **Campbell's exponential-average criterion and escort distribution**:
  $\tau^{-1} \log \sum_x r(x) Q(x)^{-\tau}$ (`InformationTheory.campbellAvg`), the order
  $\alpha = (1 + \tau)^{-1}$ escort distribution $Q_\tau^*$ (`InformationTheory.escortPMF`),
  exact attainment of the Rényi entropy $H_{1/(1+\tau)}(r)$ by $Q_\tau^*$, and Campbell's
  Rényi entropy lower bound for every sub-probability distribution $Q$ positive on
  $\mathrm{supp}(r)$.

## Main declarations

- `InformationTheory.priorPredictivePMF`, `InformationTheory.priorPredictivePMF_def`,
  `InformationTheory.priorPredictivePMF_apply`,
  `InformationTheory.priorPredictivePMF_toReal_eq_integral`.
- `InformationTheory.Codebook`, `InformationTheory.Codebook.part`,
  `InformationTheory.Codebook.part_def`, `InformationTheory.Codebook.mem_part_iff`,
  `InformationTheory.Codebook.part_nonempty`, `InformationTheory.Codebook.pos_k`,
  `InformationTheory.Codebook.iUnion_part`, `InformationTheory.Codebook.pairwiseDisjoint_part`,
  `InformationTheory.Codebook.q_le_one`, `InformationTheory.Codebook.q_mem_Ioc`,
  `InformationTheory.Codebook.tsum_eq_sum_part`.
- `InformationTheory.codelength`, `InformationTheory.codelength_def`,
  `InformationTheory.codelength_nonneg`, `InformationTheory.codingSubPMF`,
  `InformationTheory.codingSubPMF_def`, `InformationTheory.codingSubPMF_nonneg`,
  `InformationTheory.codelength_eq_neg_log_codingSubPMF`,
  `InformationTheory.summable_codingSubPMF`, `InformationTheory.tsum_codingSubPMF_le_one`.
- `InformationTheory.campbellAvg`, `InformationTheory.campbellAvg_def`,
  `InformationTheory.escortPMF`, `InformationTheory.escortPMF_def`,
  `InformationTheory.escortPMF_toReal_apply`,
  `InformationTheory.pmfRenyiEntropy_toReal_eq_campbellAvg_escort`,
  `InformationTheory.pmfRenyiEntropy_le_campbellAvg`.
- `InformationTheory.exists_codebook_campbell_witness`: concrete non-vacuity witness on `Fin 3`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Function
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

section PMFSummability

private lemma pmf_summable_toReal {𝒳 : Type*} (r : PMF 𝒳) :
    Summable (fun x : 𝒳 ↦ (r x).toReal) :=
  ENNReal.summable_toReal (r.tsum_coe ▸ ENNReal.one_ne_top)

private lemma pmf_tsum_toReal {𝒳 : Type*} (r : PMF 𝒳) :
    ∑' x : 𝒳, (r x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ r.apply_ne_top x), r.tsum_coe, ENNReal.toReal_one]

private lemma tsum_fiber_partition_real {𝒳 : Type*} {k : ℕ} (cell : 𝒳 → Fin k) {f : 𝒳 → ℝ}
    (hf : Summable f) :
    ∑' x : 𝒳, f x = ∑ j : Fin k, ∑' x : {x | cell x = j}, f x.1 := by
  classical
  have hs : ∀ j : Fin k, Summable (fun x : 𝒳 ↦ if cell x = j then f x else 0) := fun j ↦ by
    refine Summable.of_norm_bounded hf.abs fun x ↦ ?_
    rw [Real.norm_eq_abs]
    split_ifs <;> simp
  have heq : (∑ j : Fin k, ∑' x : {x | cell x = j}, f x.1) =
      ∑' x : 𝒳, ∑ j : Fin k, (if cell x = j then f x else 0) := by
    rw [Summable.tsum_finsetSum (s := Finset.univ) fun j _ ↦ hs j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_subtype {x | cell x = j} f]
    refine tsum_congr fun x ↦ ?_
    simp [Set.indicator]
  rw [heq]
  refine tsum_congr fun x ↦ ?_
  simp

end PMFSummability

section PriorPredictive

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [Countable 𝒳]

/-- Prior predictive distribution $r(x) = \int_\Theta p(x \mid \theta) \, d\pi(\theta)$ as a
probability mass function on the countable data space `𝒳`. -/
def priorPredictivePMF (prior : Measure Θ) [IsProbabilityMeasure prior] (p : Θ → PMF 𝒳)
    (hp : ∀ x, Measurable fun θ ↦ p θ x) : PMF 𝒳 :=
  ⟨fun x ↦ ∫⁻ θ, p θ x ∂prior, CompleteLattice.summable.hasSum_iff.2 <| by
    rw [← lintegral_tsum fun x ↦ (hp x).aemeasurable]
    simp_rw [(p _).tsum_coe]
    simp⟩

/-- Definitional unfolding of `priorPredictivePMF`. -/
lemma priorPredictivePMF_def (prior : Measure Θ) [IsProbabilityMeasure prior] (p : Θ → PMF 𝒳)
    (hp : ∀ x, Measurable fun θ ↦ p θ x) :
    (priorPredictivePMF prior p hp : 𝒳 → ℝ≥0∞) = fun x ↦ ∫⁻ θ, p θ x ∂prior := by rfl

/-- Pointwise evaluation of `priorPredictivePMF` at `x : 𝒳`. -/
@[simp, grind =]
lemma priorPredictivePMF_apply (prior : Measure Θ) [IsProbabilityMeasure prior] (p : Θ → PMF 𝒳)
    (hp : ∀ x, Measurable fun θ ↦ p θ x) (x : 𝒳) :
    priorPredictivePMF prior p hp x = ∫⁻ θ, p θ x ∂prior := by rfl

/-- Real-valued prior predictive probability equals the Bochner integral
$\int_\Theta p(x \mid \theta) \, d\pi(\theta)$. -/
theorem priorPredictivePMF_toReal_eq_integral (prior : Measure Θ) [IsProbabilityMeasure prior]
    (p : Θ → PMF 𝒳) (hp : ∀ x, Measurable fun θ ↦ p θ x) (x : 𝒳) :
    (priorPredictivePMF prior p hp x).toReal = ∫ θ, (p θ x).toReal ∂prior := by
  rw [priorPredictivePMF_apply]
  have hmeas : AEMeasurable (fun θ ↦ p θ x) prior := (hp x).aemeasurable
  have hfin : ∀ᵐ θ ∂prior, p θ x < ∞ := ae_of_all _ fun θ ↦ ((p θ).apply_ne_top x).lt_top
  rw [integral_toReal hmeas hfin]

end PriorPredictive

section CodebookDefinitions

/-- An admissible finite-partition two-part codebook $(\mathcal{P}, q, \theta)$: a finite
partition of `𝒳` into `k` nonempty cells indexed by `cell : 𝒳 → Fin k`, strictly positive
assertion probabilities `q : Fin k → ℝ` summing to `1`, and one codepoint `codepoint j : Θ`
per cell. -/
@[ext]
structure Codebook (𝒳 Θ : Type*) where
  /-- Number of nonempty partition cells. -/
  k : ℕ
  /-- Cell index assignment $j(x)$ partitioning `𝒳`. -/
  cell : 𝒳 → Fin k
  /-- Every cell $P_j = \{x \mid \mathrm{cell}\,x = j\}$ is nonempty. -/
  cell_surjective : Function.Surjective cell
  /-- Assertion probabilities $q = (q_1, \dots, q_k)$. -/
  q : Fin k → ℝ
  /-- Strict positivity $q_j > 0$ of every assertion probability. -/
  q_pos : ∀ j, 0 < q j
  /-- Normalization $\sum_{j=1}^k q_j = 1$. -/
  q_sum : ∑ j, q j = 1
  /-- Cellwise parameter codepoints $\theta = (\theta_1, \dots, \theta_k)$. -/
  codepoint : Fin k → Θ

namespace Codebook

variable {𝒳 Θ : Type*}

/-- The $j$-th partition cell $P_j = \{x \in \mathcal{X} : j(x) = j\}$. -/
def part (c : Codebook 𝒳 Θ) (j : Fin c.k) : Set 𝒳 := {x | c.cell x = j}

/-- Definitional unfolding of `Codebook.part`. -/
lemma part_def (c : Codebook 𝒳 Θ) (j : Fin c.k) : c.part j = {x | c.cell x = j} := by rfl

/-- Membership characterization for `Codebook.part`. -/
@[simp, grind =]
lemma mem_part_iff (c : Codebook 𝒳 Θ) (j : Fin c.k) (x : 𝒳) :
    x ∈ c.part j ↔ c.cell x = j := Iff.rfl

/-- Every cell $P_j$ of an admissible codebook is nonempty. -/
theorem part_nonempty (c : Codebook 𝒳 Θ) (j : Fin c.k) : (c.part j).Nonempty :=
  c.cell_surjective j

/-- When `𝒳` is nonempty, an admissible codebook has at least one cell. -/
theorem pos_k [Nonempty 𝒳] (c : Codebook 𝒳 Θ) : 0 < c.k :=
  Fin.pos (c.cell (Classical.arbitrary 𝒳))

/-- The cells $P_j$ cover `𝒳`. -/
theorem iUnion_part (c : Codebook 𝒳 Θ) : ⋃ j : Fin c.k, c.part j = Set.univ := by
  ext x; simp

/-- Distinct cells $P_j$ are pairwise disjoint. -/
theorem pairwiseDisjoint_part (c : Codebook 𝒳 Θ) :
    Pairwise (Disjoint on c.part) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Every assertion probability satisfies $q_j \le 1$. -/
theorem q_le_one (c : Codebook 𝒳 Θ) (j : Fin c.k) : c.q j ≤ 1 := by
  calc c.q j ≤ ∑ ℓ : Fin c.k, c.q ℓ :=
        Finset.single_le_sum (fun ℓ _ ↦ (c.q_pos ℓ).le) (Finset.mem_univ j)
    _ = 1 := c.q_sum

/-- Every assertion probability satisfies $0 < q_j \le 1$. -/
theorem q_mem_Ioc (c : Codebook 𝒳 Θ) (j : Fin c.k) : c.q j ∈ Set.Ioc 0 1 :=
  ⟨c.q_pos j, c.q_le_one j⟩

/-- A summable real series over `𝒳` decomposes as the finite sum over cells `c.part j`. -/
theorem tsum_eq_sum_part (c : Codebook 𝒳 Θ) {f : 𝒳 → ℝ} (hf : Summable f) :
    ∑' x : 𝒳, f x = ∑ j : Fin c.k, ∑' x : c.part j, f x.1 :=
  tsum_fiber_partition_real c.cell hf

end Codebook

section TwoPartCoding

variable {𝒳 Θ : Type*}

/-- Two-part codelength
$\Lambda_{\mathcal{P}, q, \theta}(x) = -\log q_{j(x)} - \log p(x \mid \theta_{j(x)})$. -/
def codelength (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) (x : 𝒳) : ℝ :=
  -Real.log (c.q (c.cell x)) - Real.log (p (c.codepoint (c.cell x)) x).toReal

/-- Definitional unfolding of `codelength`. -/
lemma codelength_def (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) (x : 𝒳) :
    codelength p c x =
      -Real.log (c.q (c.cell x)) - Real.log (p (c.codepoint (c.cell x)) x).toReal := by rfl

/-- When $p(x \mid \theta_{j(x)}) > 0$, the two-part codelength is nonnegative. -/
theorem codelength_nonneg (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) {x : 𝒳}
    (hx : 0 < (p (c.codepoint (c.cell x)) x).toReal) :
    0 ≤ codelength p c x := by
  rw [codelength_def]
  have hq : Real.log (c.q (c.cell x)) ≤ 0 :=
    Real.log_nonpos (c.q_pos _).le (c.q_le_one _)
  have hp : Real.log (p (c.codepoint (c.cell x)) x).toReal ≤ 0 :=
    Real.log_nonpos hx.le (ENNReal.toReal_mono ENNReal.one_ne_top ((p _).coe_le_one x))
  linarith

/-- Induced two-part coding sub-probability distribution
$Q_{\mathcal{P}, q, \theta}(x) = q_{j(x)} p(x \mid \theta_{j(x)})$. -/
def codingSubPMF (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) (x : 𝒳) : ℝ :=
  c.q (c.cell x) * (p (c.codepoint (c.cell x)) x).toReal

/-- Definitional unfolding of `codingSubPMF`. -/
lemma codingSubPMF_def (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) (x : 𝒳) :
    codingSubPMF p c x = c.q (c.cell x) * (p (c.codepoint (c.cell x)) x).toReal := by rfl

/-- The induced coding sub-probability is everywhere nonnegative. -/
theorem codingSubPMF_nonneg (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) (x : 𝒳) :
    0 ≤ codingSubPMF p c x :=
  mul_nonneg (c.q_pos _).le ENNReal.toReal_nonneg

/-- When $p(x \mid \theta_{j(x)}) > 0$,
$\Lambda_{\mathcal{P}, q, \theta}(x) = -\log Q_{\mathcal{P}, q, \theta}(x)$. -/
theorem codelength_eq_neg_log_codingSubPMF (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) {x : 𝒳}
    (hx : 0 < (p (c.codepoint (c.cell x)) x).toReal) :
    codelength p c x = -Real.log (codingSubPMF p c x) := by
  rw [codelength_def, codingSubPMF_def, Real.log_mul (c.q_pos _).ne' hx.ne']
  ring

/-- The induced coding sub-probability `codingSubPMF p c` is summable. -/
theorem summable_codingSubPMF (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) :
    Summable (codingSubPMF p c) := by
  classical
  have hterm : ∀ j : Fin c.k,
      Summable (fun x : 𝒳 ↦ if c.cell x = j then codingSubPMF p c x else 0) :=
    fun j ↦ by
      have hpj : Summable (fun x : 𝒳 ↦ c.q j * (p (c.codepoint j) x).toReal) :=
        (pmf_summable_toReal (p (c.codepoint j))).const_smul (c.q j)
      refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) hpj
      · split_ifs
        · exact codingSubPMF_nonneg p c x
        · exact le_rfl
      · split_ifs with hx
        · simp [codingSubPMF_def, hx]
        · exact mul_nonneg (c.q_pos j).le ENNReal.toReal_nonneg
  have hsum : Summable (fun x : 𝒳 ↦ ∑ j : Fin c.k,
      if c.cell x = j then codingSubPMF p c x else 0) :=
    summable_sum fun j _ ↦ hterm j
  refine hsum.congr fun x ↦ ?_
  simp

/-- The total mass of `codingSubPMF p c` is at most `1`. -/
theorem tsum_codingSubPMF_le_one (p : Θ → PMF 𝒳) (c : Codebook 𝒳 Θ) :
    ∑' x : 𝒳, codingSubPMF p c x ≤ 1 := by
  classical
  rw [c.tsum_eq_sum_part (summable_codingSubPMF p c)]
  have hle : ∀ j : Fin c.k, (∑' x : c.part j, codingSubPMF p c x.1) ≤ c.q j := fun j ↦ by
    have h1 : (∑' x : c.part j, codingSubPMF p c x.1) =
        c.q j * ∑' x : c.part j, (p (c.codepoint j) x.1).toReal := by
      rw [← tsum_mul_left]
      exact tsum_congr fun x ↦ by
        simp [codingSubPMF_def, show c.cell x.1 = j from (c.mem_part_iff j x.1).mp x.2]
    rw [h1]
    refine mul_le_of_le_one_right (c.q_pos j).le ?_
    have hsub : ∑' x : c.part j, (p (c.codepoint j) x.1).toReal ≤
        ∑' x : 𝒳, (p (c.codepoint j) x).toReal := by
      rw [tsum_subtype (c.part j) (fun x ↦ (p (c.codepoint j) x).toReal)]
      refine Summable.tsum_le_tsum (fun x ↦ ?_)
        ((pmf_summable_toReal (p (c.codepoint j))).indicator _)
        (pmf_summable_toReal (p (c.codepoint j)))
      by_cases hx : x ∈ c.part j
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, ENNReal.toReal_nonneg]
    exact hsub.trans_eq (pmf_tsum_toReal (p (c.codepoint j)))
  calc ∑ j : Fin c.k, ∑' x : c.part j, codingSubPMF p c x.1
      ≤ ∑ j : Fin c.k, c.q j := Finset.sum_le_sum fun j _ ↦ hle j
    _ = 1 := c.q_sum

end TwoPartCoding

end CodebookDefinitions

section GeneralizedSourceCoding

variable {𝒳 : Type*}

/-- Campbell's exponential-average codelength criterion
$\frac{1}{\tau} \log \sum_x r(x) Q(x)^{-\tau}$. -/
def campbellAvg (r : PMF 𝒳) (Q : 𝒳 → ℝ) (τ : ℝ) : ℝ :=
  τ⁻¹ * Real.log (∑' x : 𝒳, (r x).toReal * Q x ^ (-τ))

/-- Definitional unfolding of `campbellAvg`. -/
lemma campbellAvg_def (r : PMF 𝒳) (Q : 𝒳 → ℝ) (τ : ℝ) :
    campbellAvg r Q τ = τ⁻¹ * Real.log (∑' x : 𝒳, (r x).toReal * Q x ^ (-τ)) := by rfl

/-- The escort distribution of order $\alpha = (1 + \tau)^{-1}$ of `r`:
$Q_\tau^*(x) = \frac{r(x)^{1/(1+\tau)}}{\sum_y r(y)^{1/(1+\tau)}}$. -/
def escortPMF (r : PMF 𝒳) (τ : ℝ)
    (hsum : Summable fun x : 𝒳 ↦ (r x).toReal ^ (1 / (1 + τ))) : PMF 𝒳 :=
  let Z : ℝ := ∑' y : 𝒳, (r y).toReal ^ (1 / (1 + τ))
  have hZpos : 0 < Z := by
    obtain ⟨x₀, hx₀⟩ := r.support_nonempty
    have hr₀ : 0 < (r x₀).toReal := ENNReal.toReal_pos ((r.mem_support_iff x₀).mp hx₀)
      (r.apply_ne_top x₀)
    exact (Real.rpow_pos_of_pos hr₀ _).trans_le
      (Summable.le_tsum hsum x₀ fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
  ⟨fun x ↦ ENNReal.ofReal ((r x).toReal ^ (1 / (1 + τ)) / Z), by
    have hnorm : HasSum (fun x ↦ (r x).toReal ^ (1 / (1 + τ)) / Z) 1 := by
      have hdiv := (hsum.hasSum).div_const Z
      rwa [div_self hZpos.ne'] at hdiv
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hZpos.le) hnorm.summable,
      hnorm.tsum_eq, ENNReal.ofReal_one]⟩

/-- Definitional unfolding of `escortPMF`. -/
lemma escortPMF_def (r : PMF 𝒳) (τ : ℝ)
    (hsum : Summable fun x : 𝒳 ↦ (r x).toReal ^ (1 / (1 + τ))) :
    (escortPMF r τ hsum : 𝒳 → ℝ≥0∞) = fun x ↦ ENNReal.ofReal
      ((r x).toReal ^ (1 / (1 + τ)) / ∑' y : 𝒳, (r y).toReal ^ (1 / (1 + τ))) := by rfl

/-- Pointwise real-valued formula for `escortPMF`. -/
@[simp, grind =]
lemma escortPMF_toReal_apply (r : PMF 𝒳) (τ : ℝ)
    (hsum : Summable fun x : 𝒳 ↦ (r x).toReal ^ (1 / (1 + τ))) (x : 𝒳) :
    (escortPMF r τ hsum x).toReal =
      (r x).toReal ^ (1 / (1 + τ)) / ∑' y : 𝒳, (r y).toReal ^ (1 / (1 + τ)) := by
  have hZpos : 0 < ∑' y : 𝒳, (r y).toReal ^ (1 / (1 + τ)) := by
    obtain ⟨x₀, hx₀⟩ := r.support_nonempty
    have hr₀ : 0 < (r x₀).toReal := ENNReal.toReal_pos ((r.mem_support_iff x₀).mp hx₀)
      (r.apply_ne_top x₀)
    exact (Real.rpow_pos_of_pos hr₀ _).trans_le
      (Summable.le_tsum hsum x₀ fun y _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
  change (ENNReal.ofReal _).toReal = _
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hZpos.le)]

private lemma pmfRenyiEntropy_order_eq (r : PMF 𝒳) {τ : ℝ} (hτ : 0 < τ)
    (hsum : Summable fun x : 𝒳 ↦ (r x).toReal ^ (1 / (1 + τ))) :
    let α : ℝ≥0∞ := ENNReal.ofReal (1 / (1 + τ))
    (pmfRenyiEntropy α r).toReal =
      ((1 + τ) / τ) * Real.log (∑' x : 𝒳, (r x).toReal ^ (1 / (1 + τ))) := by
  intro α
  have h1τ : 0 < 1 + τ := by linarith
  have hα_pos : 0 < 1 / (1 + τ) := one_div_pos.mpr h1τ
  have hα_lt1 : 1 / (1 + τ) < 1 := (div_lt_one h1τ).mpr (by linarith)
  have h0 : α ≠ 0 := by simp [α, h1τ]
  have h1 : α ≠ 1 := by
    intro heq
    have := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal hα_pos.le, ENNReal.toReal_one] at this
    linarith
  have htop : α ≠ ∞ := ENNReal.ofReal_ne_top
  have hα_toReal : α.toReal = 1 / (1 + τ) := ENNReal.toReal_ofReal hα_pos.le
  have htsum_eq : ∑' x : 𝒳, r x ^ α.toReal =
      ENNReal.ofReal (∑' x : 𝒳, (r x).toReal ^ (1 / (1 + τ))) := by
    rw [hα_toReal]
    have hpt : ∀ x, r x ^ (1 / (1 + τ)) = ENNReal.ofReal ((r x).toReal ^ (1 / (1 + τ))) := by
      intro x
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα_pos.le,
        ENNReal.ofReal_toReal (r.apply_ne_top x)]
    simp_rw [hpt]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hsum).symm
  have hZpos : 0 < ∑' x : 𝒳, (r x).toReal ^ (1 / (1 + τ)) := by
    obtain ⟨x₀, hx₀⟩ := r.support_nonempty
    have hr₀ : 0 < (r x₀).toReal := ENNReal.toReal_pos ((r.mem_support_iff x₀).mp hx₀)
      (r.apply_ne_top x₀)
    exact (Real.rpow_pos_of_pos hr₀ _).trans_le
      (Summable.le_tsum hsum x₀ fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hZge1 : 1 ≤ ∑' x : 𝒳, (r x).toReal ^ (1 / (1 + τ)) := by
    calc 1 = ∑' x : 𝒳, (r x).toReal := (pmf_tsum_toReal r).symm
      _ ≤ ∑' x : 𝒳, (r x).toReal ^ (1 / (1 + τ)) := by
          refine Summable.tsum_le_tsum (fun x ↦ ?_) (pmf_summable_toReal r) hsum
          by_cases hrx0 : (r x).toReal = 0
          · simp [hrx0, Real.zero_rpow (by positivity : (1 + τ)⁻¹ ≠ 0)]
          · have hpos : 0 < (r x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hrx0)
            have hle1 : (r x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (r.coe_le_one x)
            simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα_lt1.le
  have hcoeff : (1 - α.toReal)⁻¹ = (1 + τ) / τ := by
    rw [hα_toReal]
    have h1τne : 1 + τ ≠ 0 := h1τ.ne'
    have hsub : 1 - 1 / (1 + τ) = τ / (1 + τ) := by
      rw [one_sub_div h1τne, add_sub_cancel_left]
    rw [hsub, inv_div]
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, htsum_eq, ENNReal.log_ofReal_of_pos hZpos, ← EReal.coe_mul,
    EReal.real_coe_toENNReal, hcoeff, ENNReal.toReal_ofReal]
  exact mul_nonneg (div_nonneg h1τ.le hτ.le) (Real.log_nonneg hZge1)

/-- The escort distribution $Q_\tau^*$ attains the Rényi entropy $H_{1/(1+\tau)}(r)$ under
Campbell's exponential-average criterion. -/
theorem pmfRenyiEntropy_toReal_eq_campbellAvg_escort (r : PMF 𝒳) {τ : ℝ} (hτ : 0 < τ)
    (hsum : Summable fun x : 𝒳 ↦ (r x).toReal ^ (1 / (1 + τ))) :
    (pmfRenyiEntropy (ENNReal.ofReal (1 / (1 + τ))) r).toReal =
      campbellAvg r (fun x ↦ (escortPMF r τ hsum x).toReal) τ := by
  rw [pmfRenyiEntropy_order_eq r hτ hsum, campbellAvg_def]
  set Z := ∑' y : 𝒳, (r y).toReal ^ (1 / (1 + τ))
  have h1τ : 0 < 1 + τ := by linarith
  have hZpos : 0 < Z := by
    obtain ⟨x₀, hx₀⟩ := r.support_nonempty
    have hr₀ : 0 < (r x₀).toReal := ENNReal.toReal_pos ((r.mem_support_iff x₀).mp hx₀)
      (r.apply_ne_top x₀)
    exact (Real.rpow_pos_of_pos hr₀ _).trans_le
      (Summable.le_tsum hsum x₀ fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hsum_term : (∑' x : 𝒳, (r x).toReal * ((escortPMF r τ hsum x).toReal) ^ (-τ)) =
      Z ^ (1 + τ) := by
    have hpt : ∀ x : 𝒳, (r x).toReal * ((escortPMF r τ hsum x).toReal) ^ (-τ) =
        Z ^ τ * (r x).toReal ^ (1 / (1 + τ)) := fun x ↦ by
      rw [escortPMF_toReal_apply r τ hsum x]
      by_cases hrx0 : (r x).toReal = 0
      · simp [hrx0, Real.zero_rpow (by positivity : (1 + τ)⁻¹ ≠ 0),
          Real.zero_rpow (by linarith : -τ ≠ 0)]
      · have hrpos : 0 < (r x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hrx0)
        rw [Real.div_rpow (Real.rpow_nonneg hrpos.le _) hZpos.le,
          Real.rpow_neg (Real.rpow_nonneg hrpos.le _), Real.rpow_neg hZpos.le,
          ← Real.rpow_mul hrpos.le, div_eq_mul_inv, inv_inv,
          mul_comm _ (Z ^ τ), ← mul_assoc, mul_comm (r x).toReal (Z ^ τ), mul_assoc]
        congr 1
        rw [← Real.rpow_neg hrpos.le,
          ← Real.rpow_one_add' hrpos.le (by
            have h1τne : 1 + τ ≠ 0 := h1τ.ne'
            have hexp : 1 + -(1 / (1 + τ) * τ) = (1 + τ)⁻¹ := by field_simp; ring
            rw [hexp]; positivity)]
        congr 1
        have h1τne : 1 + τ ≠ 0 := h1τ.ne'
        field_simp
        ring
    simp_rw [hpt, tsum_mul_left]
    rw [mul_comm (Z ^ τ) Z, show Z * Z ^ τ = Z ^ (1 + τ) by
      rw [Real.rpow_add hZpos, Real.rpow_one]]
  rw [hsum_term, Real.log_rpow hZpos]
  have hτne : τ ≠ 0 := hτ.ne'
  field_simp

/-- **Campbell's lower bound / Rényi entropy bound**: for every sub-probability distribution `Q`
on `𝒳` (i.e. $Q \ge 0$, $\sum_x Q(x) \le 1$) positive on $\mathrm{supp}(r)$,
$H_{1/(1+\tau)}(r) \le \frac{1}{\tau} \log \sum_x r(x) Q(x)^{-\tau}$. -/
theorem pmfRenyiEntropy_le_campbellAvg (r : PMF 𝒳) (Q : 𝒳 → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hQnn : ∀ x, 0 ≤ Q x) (hQpos : ∀ x, r x ≠ 0 → 0 < Q x)
    (hQsum : Summable Q) (hQle : ∑' x, Q x ≤ 1)
    (hsumR : Summable fun x : 𝒳 ↦ (r x).toReal ^ (1 / (1 + τ)))
    (hsumC : Summable fun x : 𝒳 ↦ (r x).toReal * Q x ^ (-τ)) :
    (pmfRenyiEntropy (ENNReal.ofReal (1 / (1 + τ))) r).toReal ≤ campbellAvg r Q τ := by
  rw [pmfRenyiEntropy_order_eq r hτ hsumR, campbellAvg_def]
  set Z := ∑' x : 𝒳, (r x).toReal ^ (1 / (1 + τ))
  set C := ∑' x : 𝒳, (r x).toReal * Q x ^ (-τ)
  have h1τ : 0 < 1 + τ := by linarith
  have hp : 1 < 1 + τ := by linarith
  have hpq : (1 + τ).HolderConjugate ((1 + τ) / τ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    have hτne : τ ≠ 0 := hτ.ne'
    have h1τne : 1 + τ ≠ 0 := h1τ.ne'
    field_simp
  have hZpos : 0 < Z := by
    obtain ⟨x₀, hx₀⟩ := r.support_nonempty
    have hr₀ : 0 < (r x₀).toReal := ENNReal.toReal_pos ((r.mem_support_iff x₀).mp hx₀)
      (r.apply_ne_top x₀)
    exact (Real.rpow_pos_of_pos hr₀ _).trans_le
      (Summable.le_tsum hsumR x₀ fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hCpos : 0 < C := by
    obtain ⟨x₀, hx₀⟩ := r.support_nonempty
    have hrx₀ : r x₀ ≠ 0 := (r.mem_support_iff x₀).mp hx₀
    have hr₀ : 0 < (r x₀).toReal := ENNReal.toReal_pos hrx₀ (r.apply_ne_top x₀)
    exact (mul_pos hr₀ (Real.rpow_pos_of_pos (hQpos x₀ hrx₀) _)).trans_le
      (Summable.le_tsum hsumC x₀ fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hQnn x) _))
  let f : 𝒳 → ℝ := fun x ↦ ((r x).toReal * Q x ^ (-τ)) ^ (1 / (1 + τ))
  let g : 𝒳 → ℝ := fun x ↦ Q x ^ (τ / (1 + τ))
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hQnn x) _)) _
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Real.rpow_nonneg (hQnn x) _
  have hf_lp : Summable (fun x ↦ f x ^ (1 + τ)) := by
    refine hsumC.congr fun x ↦ ?_
    have hnn : 0 ≤ (r x).toReal * Q x ^ (-τ) :=
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hQnn x) _)
    rw [← Real.rpow_mul hnn, one_div_mul_cancel h1τ.ne', Real.rpow_one]
  have hg_lp : Summable (fun x ↦ g x ^ ((1 + τ) / τ)) := by
    refine hQsum.congr fun x ↦ ?_
    rw [← Real.rpow_mul (hQnn x)]
    have hexp : τ / (1 + τ) * ((1 + τ) / τ) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf_nn hg_nn hf_lp hg_lp
  have hfg_eq : ∑' x : 𝒳, f x * g x = Z := by
    refine tsum_congr fun x ↦ ?_
    by_cases hrx0 : r x = 0
    · simp [f, hrx0, Real.zero_rpow (by positivity : (1 + τ)⁻¹ ≠ 0)]
    · have hQx : 0 < Q x := hQpos x hrx0
      dsimp only [f, g]
      rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hQx.le _), mul_assoc,
        ← Real.rpow_mul hQx.le, ← Real.rpow_add hQx]
      have hexp : -τ * (1 / (1 + τ)) + τ / (1 + τ) = 0 := by field_simp; ring
      rw [hexp, Real.rpow_zero, mul_one]
  have hLpf : (∑' x : 𝒳, f x ^ (1 + τ)) ^ (1 / (1 + τ)) = C ^ (1 / (1 + τ)) := by
    congr 1
    refine tsum_congr fun x ↦ ?_
    have hnn : 0 ≤ (r x).toReal * Q x ^ (-τ) :=
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hQnn x) _)
    rw [← Real.rpow_mul hnn, one_div_mul_cancel h1τ.ne', Real.rpow_one]
  have hLqg : (∑' x : 𝒳, g x ^ ((1 + τ) / τ)) ^ (1 / ((1 + τ) / τ)) ≤ 1 := by
    have heq : (∑' x : 𝒳, g x ^ ((1 + τ) / τ)) = ∑' x : 𝒳, Q x := by
      refine tsum_congr fun x ↦ ?_
      rw [← Real.rpow_mul (hQnn x)]
      have hexp : τ / (1 + τ) * ((1 + τ) / τ) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    rw [heq]
    exact Real.rpow_le_one (tsum_nonneg hQnn) hQle (by positivity)
  have hZC : Z ≤ C ^ (1 / (1 + τ)) := by
    calc Z = ∑' x, f x * g x := hfg_eq.symm
      _ ≤ (∑' x, f x ^ (1 + τ)) ^ (1 / (1 + τ)) *
            (∑' x, g x ^ ((1 + τ) / τ)) ^ (1 / ((1 + τ) / τ)) := hholder
      _ ≤ C ^ (1 / (1 + τ)) * 1 := by
          rw [hLpf]
          exact mul_le_mul_of_nonneg_left hLqg (Real.rpow_nonneg hCpos.le _)
      _ = C ^ (1 / (1 + τ)) := mul_one _
  have hlog : Real.log Z ≤ (1 / (1 + τ)) * Real.log C := by
    calc Real.log Z ≤ Real.log (C ^ (1 / (1 + τ))) := Real.log_le_log hZpos hZC
      _ = (1 / (1 + τ)) * Real.log C := Real.log_rpow hCpos _
  have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg h1τ.le hτ.le)
  refine hmul.trans_eq ?_
  have hτne : τ ≠ 0 := hτ.ne'
  field_simp

end GeneralizedSourceCoding

section NonVacuityWitness

/-- Concrete non-vacuity witness on `Fin 3`: a 2-parameter family of strictly positive PMFs on
`Fin 3`, a uniform prior on `Bool`, and a nontrivial 2-cell `Codebook` partitioning `Fin 3` into
`{0, 1}` and `{2}` with assertion weights `(2/3, 1/3)`, witnessing sub-probability mass `≤ 1`
and Campbell's Rényi entropy lower bound. -/
theorem exists_codebook_campbell_witness :
    ∃ (p : Bool → PMF (Fin 3)) (r : PMF (Fin 3)) (c : Codebook (Fin 3) Bool),
      c.k = 2 ∧
      (∑' x : Fin 3, codingSubPMF p c x ≤ 1) ∧
      (pmfRenyiEntropy (ENNReal.ofReal (1 / (1 + (1 : ℝ)))) r).toReal ≤
        campbellAvg r (codingSubPMF p c) 1 := by
  let p : Bool → PMF (Fin 3) := fun b ↦
    if b then PMF.ofFintype (fun x : Fin 3 ↦
      ENNReal.ofReal (([9 / 16, 6 / 16, 1 / 16] : List ℝ)[x.1])) (by
      rw [Fin.sum_univ_three]
      norm_num [← ENNReal.ofReal_add])
    else PMF.ofFintype (fun x : Fin 3 ↦
      ENNReal.ofReal (([1 / 16, 6 / 16, 9 / 16] : List ℝ)[x.1])) (by
      rw [Fin.sum_univ_three]
      norm_num [← ENNReal.ofReal_add])
  let priorPMF : PMF Bool :=
    PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
      simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)])
  let r : PMF (Fin 3) := priorPredictivePMF priorPMF.toMeasure p (by measurability)
  let c : Codebook (Fin 3) Bool :=
    { k := 2
      cell := fun x ↦ if x.1 < 2 then 0 else 1
      cell_surjective := fun j ↦ by
        fin_cases j
        · exact ⟨0, by simp⟩
        · exact ⟨2, by simp⟩
      q := ![2 / 3, 1 / 3]
      q_pos := fun j ↦ by fin_cases j <;> norm_num
      q_sum := by norm_num [Fin.sum_univ_two]
      codepoint := ![true, false] }
  have hpos : ∀ x : Fin 3, r x ≠ 0 → 0 < codingSubPMF p c x := fun x _ ↦ by
    rw [codingSubPMF_def]
    refine mul_pos (c.q_pos _) ?_
    fin_cases x <;> norm_num [p, c]
  refine ⟨p, r, c, rfl, tsum_codingSubPMF_le_one p c, ?_⟩
  exact pmfRenyiEntropy_le_campbellAvg r (codingSubPMF p c) zero_lt_one
    (codingSubPMF_nonneg p c) hpos (summable_codingSubPMF p c)
    (tsum_codingSubPMF_le_one p c) Summable.of_finite Summable.of_finite

end NonVacuityWitness

end InformationTheory
