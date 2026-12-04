module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Renyi.ChernoffDivergence
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Hypothesis Testing, Data Processing, and Shannon–Gallager–Berlekamp Bounds

Finite-alphabet binary hypothesis testing error probabilities $P_p(D_1)$ and $P_q(D_0)$ (with
$D_0 = D_1^{\mathrm{c}}$), the post-processing data-processing lower bound against any discrete
stochastic kernel, the likelihood-ratio test Chernoff upper bound, the Shannon–Gallager–Berlekamp
(1967, Theorem 5) non-asymptotic lower-bound trade-off across $s \in [0, 1]$, its product-channel
max-Chernoff specialization for two codewords on a discrete memoryless channel, and the exact
1-hop binary-input channel error exponent characterization $E(W) = \sup_{s \in [0, 1]}
\overline{d}_{\mathrm{C}}(W_0 \Vert W_1, s)$.

## Main declarations

* `InformationTheory.hypothesisErr0`, `InformationTheory.hypothesisErr1`: false-alarm and
  missed-detection probabilities $P_p(D_1)$ and $P_q(D_1^{\mathrm{c}})$.
* `InformationTheory.hypothesisErr_le_chernoffCoeff`: likelihood-ratio Chernoff upper bound
  $P_p(D_1^{\star}) + P_q((D_1^{\star})^{\mathrm{c}}) \le C_s(p \Vert q)$ for all $s \in [0, 1]$.
* `InformationTheory.hypothesisErr_bind_ge_sum_min`: data-processing lower bound for testing
  through an arbitrary discrete channel `K : X → PMF Y`.
* `InformationTheory.sgb_binary_hypothesis_bound`,
  `InformationTheory.sgb_binary_hypothesis_neg_log_bound`,
  `InformationTheory.exists_isMaxOn_chernoffDiv_Icc`,
  `InformationTheory.neg_log_hypothesisErr_add_le_max_chernoffDiv`: Shannon–Gallager–Berlekamp
  Theorem 5 exponential and log-error bounds for all $s \in [0, 1]$ and at the Chernoff maximizer.
* `InformationTheory.sgb_product_channel_bound`,
  `InformationTheory.sgb_product_channel_max_bound`: product-channel fixed-$s$ and max-Chernoff
  lower bounds for pairs of codewords over `dmcExtend n W`.
* `InformationTheory.binaryOneHopDetErr`, `InformationTheory.binaryOneHopRandErr`,
  `InformationTheory.natErrExponent`, `InformationTheory.oneHopBinaryChannelExponent`,
  `InformationTheory.oneHopBinaryChannelExponent_eq_sup_chernoffDiv`: deterministic/randomized
  1-hop error reduction and exact 1-hop binary-input channel error exponent formula.
* `InformationTheory.exists_bool_sgb_strict_witness`: concrete witness on `Bool`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Finset Filter

namespace InformationTheory

section HypothesisErrorBasics

/-- False-alarm (type-I) error probability $P_p(D_1) = \sum_{x \in D_1} p(x)$ of a binary
hypothesis test on an alphabet `X` with decision region `D₁ : Finset X` for hypothesis `1`. -/
def hypothesisErr0 {X : Type*} (p : PMF X) (D₁ : Finset X) : ℝ :=
  ∑ x ∈ D₁, (p x).toReal

/-- Definitional unfolding of `hypothesisErr0`. -/
lemma hypothesisErr0_def {X : Type*} (p : PMF X) (D₁ : Finset X) :
    hypothesisErr0 p D₁ = ∑ x ∈ D₁, (p x).toReal := by
  rfl

/-- Empty decision region has zero false-alarm error. -/
@[simp]
theorem hypothesisErr0_empty {X : Type*} (p : PMF X) : hypothesisErr0 p ∅ = 0 := by
  simp [hypothesisErr0_def]

/-- Full decision region has false-alarm error `1`. -/
@[simp]
theorem hypothesisErr0_univ {X : Type*} [Fintype X] (p : PMF X) :
    hypothesisErr0 p Finset.univ = 1 := by
  simp [hypothesisErr0_def, p.sum_toReal_eq_one]

/-- Nonnegativity of `hypothesisErr0`. -/
theorem hypothesisErr0_nonneg {X : Type*} (p : PMF X) (D₁ : Finset X) :
    0 ≤ hypothesisErr0 p D₁ :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `hypothesisErr0 p D₁ ≤ 1`. -/
theorem hypothesisErr0_le_one {X : Type*} (p : PMF X) (D₁ : Finset X) :
    hypothesisErr0 p D₁ ≤ 1 := by
  rw [hypothesisErr0_def]
  have hsum : ∑ x ∈ D₁, p x ≤ 1 := by
    calc
      ∑ x ∈ D₁, p x ≤ ∑' x : X, p x := sum_le_tsum D₁
      _ = 1 := p.tsum_coe
  have hne : ∀ x ∈ D₁, p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  rw [← ENNReal.toReal_sum hne]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hsum

/-- Measure-theoretic identification `(p.toMeasure D₁).toReal = hypothesisErr0 p D₁`. -/
theorem hypothesisErr0_eq_toMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (D₁ : Finset X) :
    (p.toMeasure (D₁ : Set X)).toReal = hypothesisErr0 p D₁ := by
  rw [PMF.toMeasure_apply_finset, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x,
    hypothesisErr0_def]

/-- Missed-detection (type-II) error probability
$P_q(D_1^{\mathrm{c}}) = \sum_{x \in D_1^{\mathrm{c}}} q(x)$ of a binary hypothesis test on a
finite alphabet `X` with decision region `D₁ : Finset X` for hypothesis `1`. -/
def hypothesisErr1 {X : Type*} [Fintype X] (q : PMF X) (D₁ : Finset X) : ℝ := by
  classical
  exact ∑ x ∈ D₁ᶜ, (q x).toReal

/-- Definitional unfolding of `hypothesisErr1`. -/
lemma hypothesisErr1_def {X : Type*} [Fintype X] [DecidableEq X] (q : PMF X) (D₁ : Finset X) :
    hypothesisErr1 q D₁ = ∑ x ∈ D₁ᶜ, (q x).toReal := by
  unfold hypothesisErr1
  congr 1
  ext x
  simp

/-- Empty decision region for hypothesis `1` yields missed-detection error `1`. -/
@[simp]
theorem hypothesisErr1_empty {X : Type*} [Fintype X] (q : PMF X) :
    hypothesisErr1 q ∅ = 1 := by
  classical
  simp [hypothesisErr1_def, q.sum_toReal_eq_one]

/-- Full decision region for hypothesis `1` yields zero missed-detection error. -/
@[simp]
theorem hypothesisErr1_univ {X : Type*} [Fintype X] (q : PMF X) :
    hypothesisErr1 q Finset.univ = 0 := by
  classical
  simp [hypothesisErr1_def]

/-- Complementary decision region symmetry `hypothesisErr0 q D₁ᶜ = hypothesisErr1 q D₁`. -/
@[simp]
theorem hypothesisErr0_compl {X : Type*} [Fintype X] [DecidableEq X] (q : PMF X)
    (D₁ : Finset X) :
    hypothesisErr0 q D₁ᶜ = hypothesisErr1 q D₁ := by
  rw [hypothesisErr0_def, hypothesisErr1_def]

/-- Complementary decision region symmetry `hypothesisErr1 p D₁ᶜ = hypothesisErr0 p D₁`. -/
@[simp]
theorem hypothesisErr1_compl {X : Type*} [Fintype X] [DecidableEq X] (p : PMF X)
    (D₁ : Finset X) :
    hypothesisErr1 p D₁ᶜ = hypothesisErr0 p D₁ := by
  rw [hypothesisErr1_def, hypothesisErr0_def, compl_compl]

/-- Nonnegativity of `hypothesisErr1`. -/
theorem hypothesisErr1_nonneg {X : Type*} [Fintype X] (q : PMF X) (D₁ : Finset X) :
    0 ≤ hypothesisErr1 q D₁ := by
  classical
  rw [hypothesisErr1_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `hypothesisErr1 q D₁ ≤ 1`. -/
theorem hypothesisErr1_le_one {X : Type*} [Fintype X] (q : PMF X) (D₁ : Finset X) :
    hypothesisErr1 q D₁ ≤ 1 := by
  classical
  rw [hypothesisErr1_def, ← q.sum_toReal_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D₁ᶜ)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Measure-theoretic identification
`(q.toMeasure (D₁ᶜ : Finset X)).toReal = hypothesisErr1 q D₁`. -/
theorem hypothesisErr1_eq_toMeasure {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (q : PMF X) (D₁ : Finset X) :
    (q.toMeasure ((D₁ᶜ : Finset X) : Set X)).toReal = hypothesisErr1 q D₁ := by
  rw [PMF.toMeasure_apply_finset, ENNReal.toReal_sum fun x _ ↦ q.apply_ne_top x,
    hypothesisErr1_def]

/-- Sum of complementary decision errors under the same distribution equals `1`. -/
theorem hypothesisErr0_add_hypothesisErr1_self {X : Type*} [Fintype X] (p : PMF X)
    (D₁ : Finset X) :
    hypothesisErr0 p D₁ + hypothesisErr1 p D₁ = 1 := by
  classical
  rw [hypothesisErr0_def, hypothesisErr1_def, Finset.sum_add_sum_compl, p.sum_toReal_eq_one]

/-- Optimality of the minimum-error likelihood test:
$\sum_{x \in X} \min(p(x), q(x)) \le P_p(D_1) + P_q(D_1^{\mathrm{c}})$ for every decision
region `D₁ : Finset X`. -/
theorem sum_min_le_hypothesisErr_add {X : Type*} [Fintype X] (p q : PMF X) (D₁ : Finset X) :
    ∑ x : X, min (p x).toReal (q x).toReal ≤ hypothesisErr0 p D₁ + hypothesisErr1 q D₁ := by
  classical
  rw [hypothesisErr0_def, hypothesisErr1_def]
  have h1 : ∑ x ∈ D₁, min (p x).toReal (q x).toReal ≤ ∑ x ∈ D₁, (p x).toReal :=
    Finset.sum_le_sum fun x _ ↦ min_le_left _ _
  have h2 : ∑ x ∈ D₁ᶜ, min (p x).toReal (q x).toReal ≤ ∑ x ∈ D₁ᶜ, (q x).toReal :=
    Finset.sum_le_sum fun x _ ↦ min_le_right _ _
  rw [← Finset.sum_add_sum_compl D₁ (fun x ↦ min (p x).toReal (q x).toReal)]
  exact add_le_add h1 h2

/-- Likelihood-ratio Chernoff upper bound: for the decision region
$D_1 = \{x \mid p(x) < q(x)\}$ and any $s \in [0, 1]$,
$P_p(D_1) + P_q(D_1^{\mathrm{c}}) \le C_s(p \Vert q)$. -/
theorem hypothesisErr_le_chernoffCoeff {X : Type*} [Fintype X] (p q : PMF X) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let D₁ : Finset X := by
      classical
      exact Finset.univ.filter fun x ↦ (p x).toReal < (q x).toReal
    hypothesisErr0 p D₁ + hypothesisErr1 q D₁ ≤ chernoffCoeff p q s := by
  classical
  dsimp only
  let D₁ : Finset X := Finset.univ.filter fun x ↦ (p x).toReal < (q x).toReal
  have hmin : hypothesisErr0 p D₁ + hypothesisErr1 q D₁ =
      ∑ x : X, min (p x).toReal (q x).toReal := by
    rw [hypothesisErr0_def, hypothesisErr1_def,
      ← Finset.sum_add_sum_compl D₁ (fun x ↦ min (p x).toReal (q x).toReal)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      exact (min_eq_left hx.2.le).symm
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_compl, Finset.mem_filter, not_and, not_lt] at hx
      exact (min_eq_right (hx (Finset.mem_univ x))).symm
  rw [hmin, chernoffCoeff_def]
  have hterm : ∀ x : X,
      min (p x).toReal (q x).toReal ≤
        if x ∈ commonSupport p q then (p x).toReal ^ (1 - s) * (q x).toReal ^ s else 0 := by
    intro x
    by_cases hx : x ∈ commonSupport p q
    · rw [ite_eq_left hx]
      obtain ⟨hp0, hq0⟩ := mem_commonSupport_iff.mp hx
      have hp : 0 < (p x).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top x)
      have hq : 0 < (q x).toReal := ENNReal.toReal_pos hq0 (q.apply_ne_top x)
      rcases le_total (p x).toReal (q x).toReal with hpq | hqp
      · rw [min_eq_left hpq]
        calc
          (p x).toReal = (p x).toReal ^ (1 - s) * (p x).toReal ^ s := by
            rw [← Real.rpow_add hp]; ring_nf; exact (Real.rpow_one _).symm
          _ ≤ (p x).toReal ^ (1 - s) * (q x).toReal ^ s :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hpq hs₀)
              (Real.rpow_nonneg hp.le _)
      · rw [min_eq_right hqp]
        calc
          (q x).toReal = (q x).toReal ^ (1 - s) * (q x).toReal ^ s := by
            rw [← Real.rpow_add hq]; ring_nf; exact (Real.rpow_one _).symm
          _ ≤ (p x).toReal ^ (1 - s) * (q x).toReal ^ s :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq.le hqp (sub_nonneg.mpr hs₁))
              (Real.rpow_nonneg hq.le _)
    · rw [ite_eq_right hx]
      simp only [mem_commonSupport_iff, not_and_or, not_not] at hx
      rcases hx with hp0 | hq0
      · simp [hp0]
      · simp [hq0]
  calc
    ∑ x : X, min (p x).toReal (q x).toReal
      ≤ ∑ x : X, if x ∈ commonSupport p q then (p x).toReal ^ (1 - s) * (q x).toReal ^ s else 0 :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = ∑ x ∈ commonSupport p q, (p x).toReal ^ (1 - s) * (q x).toReal ^ s := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Binary hypothesis testing data-processing inequality**: passing `p, q : PMF X` through any
discrete stochastic kernel `K : X → PMF Y` cannot improve the optimal Bayes error sum
`∑ x, min (p x).toReal (q x).toReal`. -/
theorem hypothesisErr_bind_ge_sum_min {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : PMF X) (K : X → PMF Y) (E₁ : Finset Y) :
    ∑ x : X, min (p x).toReal (q x).toReal ≤
      hypothesisErr0 (p.bind K) E₁ + hypothesisErr1 (q.bind K) E₁ := by
  classical
  have hbind0 : hypothesisErr0 (p.bind K) E₁ =
      ∑ x : X, (p x).toReal * hypothesisErr0 (K x) E₁ := by
    rw [hypothesisErr0_def]
    have hpt : ∀ y : Y, (p.bind K y).toReal = ∑ x : X, (p x).toReal * (K x y).toReal := fun y ↦ by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((K x).apply_ne_top y)]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    simp_rw [hpt, Finset.sum_comm (s := E₁) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun x _ ↦ by
      rw [hypothesisErr0_def, Finset.mul_sum]
  have hbind1 : hypothesisErr1 (q.bind K) E₁ =
      ∑ x : X, (q x).toReal * hypothesisErr1 (K x) E₁ := by
    rw [hypothesisErr1_def]
    have hqt : ∀ y : Y, (q.bind K y).toReal = ∑ x : X, (q x).toReal * (K x y).toReal := fun y ↦ by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (q.apply_ne_top x) ((K x).apply_ne_top y)]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    simp_rw [hqt, Finset.sum_comm (s := E₁ᶜ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun x _ ↦ by
      rw [hypothesisErr1_def, Finset.mul_sum]
  rw [hbind0, hbind1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  set α := hypothesisErr0 (K x) E₁
  have hcomp : hypothesisErr1 (K x) E₁ = 1 - α := by
    linarith [hypothesisErr0_add_hypothesisErr1_self (K x) E₁]
  rw [hcomp]
  have hα0 : 0 ≤ α := hypothesisErr0_nonneg (K x) E₁
  have hα1 : α ≤ 1 := hypothesisErr0_le_one (K x) E₁
  have h1 : α * min (p x).toReal (q x).toReal ≤ α * (p x).toReal :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hα0
  have h2 : (1 - α) * min (p x).toReal (q x).toReal ≤ (1 - α) * (q x).toReal :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hα1)
  linarith

end HypothesisErrorBasics

section SGBTheorem5

variable {X : Type*} [Fintype X]

/-- **Shannon–Gallager–Berlekamp (1967, Theorem 5)**: for any `p, q : PMF X` with overlapping
common support, any decision region `D₁ : Finset X`, and any `s ∈ [0, 1]`, at least one of the two
error probabilities `hypothesisErr0 p D₁` or `hypothesisErr1 q D₁` satisfies the exponential lower
bound with exponent `d_C(p‖q, s) - s d_C'(p‖q, s) + s √(-2 d_C''(p‖q, s))` or
`d_C(p‖q, s) + (1 - s) d_C'(p‖q, s) + (1 - s) √(-2 d_C''(p‖q, s))` and prefactor `1 / 4`. -/
theorem sgb_binary_hypothesis_bound (p q : PMF X) (hsupp : (commonSupport p q).Nonempty)
    (D₁ : Finset X) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (1 / 4 : ℝ) * Real.exp (-(chernoffDiv p q s - s * chernoffDivDeriv p q s +
        s * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)))) < hypothesisErr0 p D₁ ∨
      (1 / 4 : ℝ) * Real.exp (-(chernoffDiv p q s + (1 - s) * chernoffDivDeriv p q s +
        (1 - s) * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)))) < hypothesisErr1 q D₁ := by
  classical
  let S := commonSupport p q
  let π := tiltedPMF p q hsupp s
  let L : X → ℝ := fun x ↦ Real.log ((p x).toReal / (q x).toReal)
  let μ := chernoffDivDeriv p q s
  let V := -chernoffDivSecondDeriv p q s
  let δ := Real.sqrt (2 * V)
  let B := S.filter fun x ↦ |L x - μ| ≤ δ
  have hV_eq : V = ∑ x ∈ S, (π x).toReal * (L x - μ) ^ 2 := by
    dsimp only [V]
    rw [chernoffDivSecondDeriv_def, dite_eq_left hsupp, neg_neg]
  have hV_nn : 0 ≤ V := neg_nonneg.mpr (chernoffDivSecondDeriv_nonpos p q s)
  have hsum_S : ∑ x ∈ S, (π x).toReal = 1 := by
    rw [← π.sum_toReal_eq_one]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
    exact toReal_tiltedPMF_apply_of_notMem p q hsupp s hx
  have hB_half : (1 / 2 : ℝ) < ∑ x ∈ B, (π x).toReal := by
    let B' := S.filter fun x ↦ δ < |L x - μ|
    have hpart : ∑ x ∈ B, (π x).toReal + ∑ x ∈ B', (π x).toReal = 1 := by
      have hB' : B' = S.filter (fun x ↦ ¬(|L x - μ| ≤ δ)) := by
        ext x; simp only [B', Finset.mem_filter, not_le]
      rw [hB']
      exact (Finset.sum_filter_add_sum_filter_not S (fun x ↦ |L x - μ| ≤ δ)
        (fun x ↦ (π x).toReal)).trans hsum_S
    rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
    · have hB'_zero : ∑ x ∈ B', (π x).toReal = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        have hterm0 : (π x).toReal * (L x - μ) ^ 2 = 0 := by
          have hle : (π x).toReal * (L x - μ) ^ 2 ≤ V := by
            rw [hV_eq]
            exact Finset.single_le_sum (f := fun z ↦ (π z).toReal * (L z - μ) ^ 2)
              (fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hx.1
          exact le_antisymm (hle.trans_eq hV0.symm) (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        have hπ_pos : 0 < (π x).toReal := (tiltedPMF_apply_pos_iff p q hsupp s x).mpr hx.1
        have hdiff0 : L x - μ = 0 := by
          rcases mul_eq_zero.mp hterm0 with h0 | h0
          · linarith
          · exact sq_eq_zero_iff.mp h0
        have hδ0 : δ = 0 := by simp [δ, ← hV0]
        rw [hδ0, hdiff0, abs_zero] at hx
        exact False.elim (lt_irrefl 0 hx.2)
      linarith
    · by_cases hemp : B' = ∅
      · rw [hemp, Finset.sum_empty] at hpart
        linarith
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hδ_sq : δ ^ 2 = 2 * V := Real.sq_sqrt (by linarith)
        have hlt_var :
            ∑ x ∈ B', (π x).toReal * (2 * V) < ∑ x ∈ B', (π x).toReal * (L x - μ) ^ 2 := by
          refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨x₀, hx₀, ?_⟩
          · rw [Finset.mem_filter] at hx
            have hπ_nn : 0 ≤ (π x).toReal := ENNReal.toReal_nonneg
            have hsq : 2 * V ≤ (L x - μ) ^ 2 := by
              rw [← hδ_sq, ← sq_abs (L x - μ)]
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.2.le 2
            exact mul_le_mul_of_nonneg_left hsq hπ_nn
          · rw [Finset.mem_filter] at hx₀
            have hπ_pos : 0 < (π x₀).toReal :=
              (tiltedPMF_apply_pos_iff p q hsupp s x₀).mpr hx₀.1
            have hsq : 2 * V < (L x₀ - μ) ^ 2 := by
              rw [← hδ_sq, ← sq_abs (L x₀ - μ)]
              exact pow_lt_pow_left₀ hx₀.2 (Real.sqrt_nonneg _) (by decide)
            exact mul_lt_mul_of_pos_left hsq hπ_pos
        have hle_V : ∑ x ∈ B', (π x).toReal * (L x - μ) ^ 2 ≤ V := by
          rw [hV_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
            fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
        rw [← Finset.sum_mul] at hlt_var
        have hB'_lt : ∑ x ∈ B', (π x).toReal < 1 / 2 := by nlinarith
        linarith
  have hB_split : ∑ x ∈ B ∩ D₁, (π x).toReal + ∑ x ∈ B ∩ D₁ᶜ, (π x).toReal =
      ∑ x ∈ B, (π x).toReal := by
    have hdisj : Disjoint (B ∩ D₁) (B ∩ D₁ᶜ) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hunion : (B ∩ D₁) ∪ (B ∩ D₁ᶜ) = B := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hCpos : 0 < chernoffCoeff p q s := (chernoffCoeff_pos_iff p q s).mpr hsupp
  rcases lt_or_ge (1 / 4 : ℝ) (∑ x ∈ B ∩ D₁, (π x).toReal) with hB0 | hB0
  · left
    have hpt : ∀ x ∈ B ∩ D₁,
        (π x).toReal * Real.exp (-(chernoffDiv p q s - s * μ + s * δ)) ≤ (p x).toReal := by
      intro x hx
      have hxB := (Finset.mem_inter.mp hx).1
      have hxS := (Finset.mem_filter.mp hxB).1
      have hxabs := (Finset.mem_filter.mp hxB).2
      obtain ⟨hp0, hq0⟩ := mem_commonSupport_iff.mp hxS
      have hp : 0 < (p x).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top x)
      have hq : 0 < (q x).toReal := ENNReal.toReal_pos hq0 (q.apply_ne_top x)
      have hL_ge : μ - δ ≤ L x := by linarith [(abs_le.mp hxabs).1]
      have hmul : -(chernoffDiv p q s - s * μ + s * δ) ≤
          -chernoffDiv p q s + s * L x := by
        nlinarith
      have hpx_eq : (p x).toReal =
          (π x).toReal * Real.exp (-chernoffDiv p q s + s * L x) := by
        rw [toReal_tiltedPMF_apply_of_mem p q hsupp s hxS, Real.exp_add, chernoffDiv_def, neg_neg,
          Real.exp_log hCpos, mul_comm s (L x), ← Real.rpow_def_of_pos (div_pos hp hq),
          Real.div_rpow hp.le hq.le, Real.rpow_sub hp, Real.rpow_one]
        field_simp [hCpos.ne', (Real.rpow_pos_of_pos hp s).ne',
          (Real.rpow_pos_of_pos hq s).ne']
      rw [hpx_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) ENNReal.toReal_nonneg
    calc
      (1 / 4 : ℝ) * Real.exp (-(chernoffDiv p q s - s * μ + s * δ))
        < (∑ x ∈ B ∩ D₁, (π x).toReal) * Real.exp (-(chernoffDiv p q s - s * μ + s * δ)) :=
          mul_lt_mul_of_pos_right hB0 (Real.exp_pos _)
      _ = ∑ x ∈ B ∩ D₁, (π x).toReal * Real.exp (-(chernoffDiv p q s - s * μ + s * δ)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ x ∈ B ∩ D₁, (p x).toReal := Finset.sum_le_sum hpt
      _ ≤ hypothesisErr0 p D₁ := by
          rw [hypothesisErr0_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ ↦ ENNReal.toReal_nonneg
  · right
    have hB1 : (1 / 4 : ℝ) < ∑ x ∈ B ∩ D₁ᶜ, (π x).toReal := by linarith
    have hpt : ∀ x ∈ B ∩ D₁ᶜ,
        (π x).toReal * Real.exp (-(chernoffDiv p q s + (1 - s) * μ + (1 - s) * δ)) ≤
          (q x).toReal := by
      intro x hx
      have hxB := (Finset.mem_inter.mp hx).1
      have hxS := (Finset.mem_filter.mp hxB).1
      have hxabs := (Finset.mem_filter.mp hxB).2
      obtain ⟨hp0, hq0⟩ := mem_commonSupport_iff.mp hxS
      have hp : 0 < (p x).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top x)
      have hq : 0 < (q x).toReal := ENNReal.toReal_pos hq0 (q.apply_ne_top x)
      have hL_le : L x ≤ μ + δ := by linarith [(abs_le.mp hxabs).2]
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
      have hmul : -(chernoffDiv p q s + (1 - s) * μ + (1 - s) * δ) ≤
          -chernoffDiv p q s - (1 - s) * L x := by
        nlinarith
      have hqx_eq : (q x).toReal =
          (π x).toReal * Real.exp (-chernoffDiv p q s - (1 - s) * L x) := by
        rw [toReal_tiltedPMF_apply_of_mem p q hsupp s hxS, Real.exp_sub, chernoffDiv_def, neg_neg,
          Real.exp_log hCpos, mul_comm (1 - s) (L x), ← Real.rpow_def_of_pos (div_pos hp hq),
          Real.div_rpow hp.le hq.le, Real.rpow_sub hp, Real.rpow_sub hq, Real.rpow_one,
          Real.rpow_one]
        field_simp [hCpos.ne', hp.ne', hq.ne', (Real.rpow_pos_of_pos hp s).ne',
          (Real.rpow_pos_of_pos hq s).ne']
      rw [hqx_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) ENNReal.toReal_nonneg
    calc
      (1 / 4 : ℝ) * Real.exp (-(chernoffDiv p q s + (1 - s) * μ + (1 - s) * δ))
        < (∑ x ∈ B ∩ D₁ᶜ, (π x).toReal) *
            Real.exp (-(chernoffDiv p q s + (1 - s) * μ + (1 - s) * δ)) :=
          mul_lt_mul_of_pos_right hB1 (Real.exp_pos _)
      _ = ∑ x ∈ B ∩ D₁ᶜ,
            (π x).toReal * Real.exp (-(chernoffDiv p q s + (1 - s) * μ + (1 - s) * δ)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ x ∈ B ∩ D₁ᶜ, (q x).toReal := Finset.sum_le_sum hpt
      _ ≤ hypothesisErr1 q D₁ := by
          rw [hypothesisErr1_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Logarithmic form of `sgb_binary_hypothesis_bound`, guaranteeing strict positivity of the active
error probability so that `-Real.log` is free of zero-argument artifacts. -/
theorem sgb_binary_hypothesis_neg_log_bound (p q : PMF X) (hsupp : (commonSupport p q).Nonempty)
    (D₁ : Finset X) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (0 < hypothesisErr0 p D₁ ∧
        -Real.log (hypothesisErr0 p D₁) <
          chernoffDiv p q s - s * chernoffDivDeriv p q s +
            s * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)) + Real.log 4) ∨
      (0 < hypothesisErr1 q D₁ ∧
        -Real.log (hypothesisErr1 q D₁) <
          chernoffDiv p q s + (1 - s) * chernoffDivDeriv p q s +
            (1 - s) * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)) + Real.log 4) := by
  have hlog_neg : ∀ {A pe : ℝ}, (1 / 4 : ℝ) * Real.exp (-A) < pe →
      0 < pe ∧ -Real.log pe < A + Real.log 4 := fun {A pe} hlt ↦ by
    have hpos : 0 < (1 / 4 : ℝ) * Real.exp (-A) := by positivity
    have hpe : 0 < pe := hpos.trans hlt
    refine ⟨hpe, ?_⟩
    have hlog := Real.log_lt_log hpos hlt
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp,
      show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv] at hlog
    linarith
  rcases sgb_binary_hypothesis_bound p q hsupp D₁ hs₀ hs₁ with h0 | h1
  · exact Or.inl (hlog_neg h0)
  · exact Or.inr (hlog_neg h1)

end SGBTheorem5

section ProductChannelBounds

/-- Fixed-`s` **Shannon–Gallager–Berlekamp product-channel bound** for two length-`n` codewords
`w₀, w₁ : Fin n → α` transmitted over `dmcExtend n W`. -/
theorem sgb_product_channel_bound {α β : Type*} [Fintype β] {n : ℕ} (W : DiscreteChannel α β)
    (w₀ w₁ : Fin n → α) (hsupp : ∀ i, (commonSupport (W (w₀ i)) (W (w₁ i))).Nonempty)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ i, ∀ y ∈ commonSupport (W (w₀ i)) (W (w₁ i)),
      c ≤ (W (w₀ i) y).toReal ∧ c ≤ (W (w₁ i) y).toReal)
    (D₁ : Finset (Fin n → β)) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (0 < hypothesisErr0 (dmcExtend n W w₀) D₁ ∧
        -Real.log (hypothesisErr0 (dmcExtend n W w₀) D₁) <
          chernoffDiv (dmcExtend n W w₀) (dmcExtend n W w₁) s -
            s * chernoffDivDeriv (dmcExtend n W w₀) (dmcExtend n W w₁) s +
            Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 4) ∨
      (0 < hypothesisErr1 (dmcExtend n W w₁) D₁ ∧
        -Real.log (hypothesisErr1 (dmcExtend n W w₁) D₁) <
          chernoffDiv (dmcExtend n W w₀) (dmcExtend n W w₁) s +
            (1 - s) * chernoffDivDeriv (dmcExtend n W w₀) (dmcExtend n W w₁) s +
            Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 4) := by
  let p := dmcExtend n W w₀
  let q := dmcExtend n W w₁
  have hpi_supp : (commonSupport p q).Nonempty := by
    dsimp only [p, q]
    rw [dmcExtend_apply, dmcExtend_apply, commonSupport_pi]
    exact ⟨fun i ↦ (hsupp i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hsupp i).choose_spec⟩
  have hV_bound : -chernoffDivSecondDeriv p q s ≤ (n : ℝ) * (Real.log (1 / c)) ^ 2 := by
    change -chernoffDivSecondDeriv (PMF.pi fun i ↦ W (w₀ i)) (PMF.pi fun i ↦ W (w₁ i)) s ≤ _
    rw [chernoffDivSecondDeriv_pi (fun i ↦ W (w₀ i)) (fun i ↦ W (w₁ i)) hsupp s,
      ← Finset.sum_neg_distrib]
    calc
      ∑ i : Fin n, -chernoffDivSecondDeriv (W (w₀ i)) (W (w₁ i)) s
        ≤ ∑ _i : Fin n, (Real.log (1 / c)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ neg_chernoffDivSecondDeriv_le (hsupp i) hc0 (hc i) s
      _ = (n : ℝ) * (Real.log (1 / c)) ^ 2 := by simp
  have hsqrt_le : Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)) ≤
      Real.sqrt (2 * n) * Real.log (1 / c) := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · have hV0 : -chernoffDivSecondDeriv p q s = 0 :=
        le_antisymm (by simpa using hV_bound)
          (neg_nonneg.mpr (chernoffDivSecondDeriv_nonpos p q s))
      simp [hV0]
    · have i₀ : Fin n := ⟨0, hn⟩
      obtain ⟨y₀, hy₀⟩ := hsupp i₀
      have hc1 : c ≤ 1 := (hc i₀ y₀ hy₀).1.trans
        (ENNReal.toReal_mono ENNReal.one_ne_top ((W (w₀ i₀)).coe_le_one y₀))
      have hlog_nn : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div hc0).mpr hc1)
      calc
        Real.sqrt (2 * (-chernoffDivSecondDeriv p q s))
          ≤ Real.sqrt (2 * ((n : ℝ) * (Real.log (1 / c)) ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hV_bound (by norm_num))
        _ = Real.sqrt (2 * (n : ℝ)) * Real.sqrt ((Real.log (1 / c)) ^ 2) := by
            rw [← mul_assoc, Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (2 * n) * Real.log (1 / c) := by
            rw [Real.sqrt_sq hlog_nn]
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)) := Real.sqrt_nonneg _
  have hs_mul : s * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)) ≤
      Real.sqrt (2 * n) * Real.log (1 / c) :=
    (mul_le_of_le_one_left hsqrt_nn hs₁).trans hsqrt_le
  have h1s_mul : (1 - s) * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s)) ≤
      Real.sqrt (2 * n) * Real.log (1 / c) :=
    (mul_le_of_le_one_left hsqrt_nn (by linarith)).trans hsqrt_le
  rcases sgb_binary_hypothesis_neg_log_bound p q hpi_supp D₁ hs₀ hs₁ with ⟨h0, h0b⟩ | ⟨h1, h1b⟩
  · exact Or.inl ⟨h0, lt_of_lt_of_le h0b (by linarith)⟩
  · exact Or.inr ⟨h1, lt_of_lt_of_le h1b (by linarith)⟩

/-- Whenever `(commonSupport p q).Nonempty`, `chernoffDiv p q` attains its maximum on `[0, 1]` at
some point `s₀ ∈ [0, 1]` satisfying both endpoint derivative sign inequalities
`-(s₀ * chernoffDivDeriv p q s₀) ≤ 0` and `(1 - s₀) * chernoffDivDeriv p q s₀ ≤ 0`. -/
theorem exists_isMaxOn_chernoffDiv_Icc {X : Type*} [Fintype X] (p q : PMF X)
    (hsupp : (commonSupport p q).Nonempty) :
    ∃ s₀ ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (chernoffDiv p q) (Set.Icc (0 : ℝ) 1) s₀ ∧
      -(s₀ * chernoffDivDeriv p q s₀) ≤ 0 ∧
      (1 - s₀) * chernoffDivDeriv p q s₀ ≤ 0 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_chernoffDiv hsupp).continuousOn
  refine ⟨s₀, hs₀, hmax, ?_⟩
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
  · have hd0 : chernoffDivDeriv p q 0 ≤ 0 := by
      have htend := (hasDerivAt_chernoffDiv hsupp 0).tendsto_slope.mono_left
        (nhdsGT_le_nhdsNE (0 : ℝ))
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hle : chernoffDiv p q t ≤ chernoffDiv p q 0 := hmax ⟨ht.1.le, ht.2.le⟩
      rw [slope_def_field, sub_zero, div_le_iff₀ ht.1, zero_mul]
      linarith
    simp [hd0]
  · rcases eq_or_lt_of_le hs₀.2 with rfl | hs₀_lt
    · have hd1 : 0 ≤ chernoffDivDeriv p q 1 := by
        have htend := (hasDerivAt_chernoffDiv hsupp 1).tendsto_slope.mono_left
          (nhdsLT_le_nhdsNE (1 : ℝ))
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hle : chernoffDiv p q t ≤ chernoffDiv p q 1 := hmax ⟨ht.1.le, ht.2.le⟩
        rw [slope_def_field]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr ht.2.le)
      simp [hd1]
    · have hloc : IsLocalMax (chernoffDiv p q) s₀ :=
        hmax.isLocalMax (Icc_mem_nhds hs₀_pos hs₀_lt)
      have hd0 : chernoffDivDeriv p q s₀ = 0 := by
        rw [← deriv_chernoffDiv hsupp s₀]
        exact hloc.deriv_eq_zero
      simp [hd0]

/-- Non-asymptotic max-Chernoff lower bound for an arbitrary overlapping pair `(p, q)` of finite
distributions and any decision region `D₁ : Finset X`. -/
theorem neg_log_hypothesisErr_add_le_max_chernoffDiv {X : Type*} [Fintype X] (p q : PMF X)
    (hsupp : (commonSupport p q).Nonempty)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x ∈ commonSupport p q, c ≤ (p x).toReal ∧ c ≤ (q x).toReal)
    (D₁ : Finset X) :
    0 < hypothesisErr0 p D₁ + hypothesisErr1 q D₁ ∧
      -Real.log (hypothesisErr0 p D₁ + hypothesisErr1 q D₁) <
        sSup ((chernoffDiv p q) '' Set.Icc (0 : ℝ) 1) +
          Real.sqrt 2 * Real.log (1 / c) + Real.log 4 := by
  obtain ⟨s₀, hs₀, hmax, hneg_d, hpos_d⟩ := exists_isMaxOn_chernoffDiv_Icc p q hsupp
  have hsup : chernoffDiv p q s₀ = sSup ((chernoffDiv p q) '' Set.Icc (0 : ℝ) 1) := by
    apply le_antisymm
    · exact le_csSup ((isCompact_Icc.image (continuous_chernoffDiv hsupp)).bddAbove)
        ⟨s₀, hs₀, rfl⟩
    · exact csSup_le ((Set.Nonempty.image _ ⟨0, by norm_num⟩)) <| by
        rintro y ⟨t, ht, rfl⟩
        exact hmax ht
  have hV : -chernoffDivSecondDeriv p q s₀ ≤ (Real.log (1 / c)) ^ 2 :=
    neg_chernoffDivSecondDeriv_le hsupp hc0 hc s₀
  obtain ⟨x₀, hx₀⟩ := id hsupp
  have hc1 : c ≤ 1 := (hc x₀ hx₀).1.trans
    (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x₀))
  have hlog_nn : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div hc0).mpr hc1)
  have hsqrt_le : Real.sqrt (2 * (-chernoffDivSecondDeriv p q s₀)) ≤
      Real.sqrt 2 * Real.log (1 / c) := by
    calc
      Real.sqrt (2 * (-chernoffDivSecondDeriv p q s₀))
        ≤ Real.sqrt (2 * (Real.log (1 / c)) ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hV (by norm_num))
      _ = Real.sqrt 2 * Real.sqrt ((Real.log (1 / c)) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * Real.log (1 / c) := by rw [Real.sqrt_sq hlog_nn]
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * (-chernoffDivSecondDeriv p q s₀)) := Real.sqrt_nonneg _
  have h0_nn : 0 ≤ hypothesisErr0 p D₁ := hypothesisErr0_nonneg p D₁
  have h1_nn : 0 ≤ hypothesisErr1 q D₁ := hypothesisErr1_nonneg q D₁
  rcases sgb_binary_hypothesis_neg_log_bound p q hsupp D₁ hs₀.1 hs₀.2 with
      ⟨h0, h0b⟩ | ⟨h1, h1b⟩
  · have hsum_pos : 0 < hypothesisErr0 p D₁ + hypothesisErr1 q D₁ := by linarith
    have hlog_le : -Real.log (hypothesisErr0 p D₁ + hypothesisErr1 q D₁) ≤
        -Real.log (hypothesisErr0 p D₁) :=
      neg_le_neg (Real.log_le_log h0 (le_add_of_nonneg_right h1_nn))
    refine ⟨hsum_pos, lt_of_le_of_lt hlog_le ?_⟩
    have hs_mul : s₀ * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s₀)) ≤
        Real.sqrt 2 * Real.log (1 / c) :=
      (mul_le_of_le_one_left hsqrt_nn hs₀.2).trans hsqrt_le
    linarith [hsup, h0b, hneg_d, hs_mul]
  · have hsum_pos : 0 < hypothesisErr0 p D₁ + hypothesisErr1 q D₁ := by linarith
    have hlog_le : -Real.log (hypothesisErr0 p D₁ + hypothesisErr1 q D₁) ≤
        -Real.log (hypothesisErr1 q D₁) :=
      neg_le_neg (Real.log_le_log h1 (le_add_of_nonneg_left h0_nn))
    refine ⟨hsum_pos, lt_of_le_of_lt hlog_le ?_⟩
    have h1s_mul : (1 - s₀) * Real.sqrt (2 * (-chernoffDivSecondDeriv p q s₀)) ≤
        Real.sqrt 2 * Real.log (1 / c) :=
      (mul_le_of_le_one_left hsqrt_nn (by linarith [hs₀.1])).trans hsqrt_le
    linarith [hsup, h1b, hpos_d, h1s_mul]

/-- **Max-Chernoff product-channel SGB lower bound**: for any length-`n` codewords `w₀, w₁`
over `dmcExtend n W` whose coordinate channels overlap, any decoding partition `(D₁, D₁ᶜ)`
satisfies
`-log (P_{w₀}(D₁) + P_{w₁}(D₁ᶜ)) < max_{s ∈ [0, 1]} d_C(W^{⊗n}(·|w₀) ‖ W^{⊗n}(·|w₁), s) +
√(2n) log(1/c) + log 4`. -/
theorem sgb_product_channel_max_bound {α β : Type*} [Fintype β] {n : ℕ}
    (W : DiscreteChannel α β) (w₀ w₁ : Fin n → α)
    (hsupp : ∀ i, (commonSupport (W (w₀ i)) (W (w₁ i))).Nonempty)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ i, ∀ y ∈ commonSupport (W (w₀ i)) (W (w₁ i)),
      c ≤ (W (w₀ i) y).toReal ∧ c ≤ (W (w₁ i) y).toReal)
    (D₁ : Finset (Fin n → β)) :
    0 < hypothesisErr0 (dmcExtend n W w₀) D₁ + hypothesisErr1 (dmcExtend n W w₁) D₁ ∧
      -Real.log (hypothesisErr0 (dmcExtend n W w₀) D₁ +
          hypothesisErr1 (dmcExtend n W w₁) D₁) <
        sSup ((chernoffDiv (dmcExtend n W w₀) (dmcExtend n W w₁)) '' Set.Icc (0 : ℝ) 1) +
          Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 4 := by
  let p := dmcExtend n W w₀
  let q := dmcExtend n W w₁
  have hpi_supp : (commonSupport p q).Nonempty := by
    dsimp only [p, q]
    rw [dmcExtend_apply, dmcExtend_apply, commonSupport_pi]
    exact ⟨fun i ↦ (hsupp i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hsupp i).choose_spec⟩
  obtain ⟨s₀, hs₀, hmax, hneg_d, hpos_d⟩ := exists_isMaxOn_chernoffDiv_Icc p q hpi_supp
  have hsup : chernoffDiv p q s₀ = sSup ((chernoffDiv p q) '' Set.Icc (0 : ℝ) 1) := by
    apply le_antisymm
    · exact le_csSup ((isCompact_Icc.image (continuous_chernoffDiv hpi_supp)).bddAbove)
        ⟨s₀, hs₀, rfl⟩
    · exact csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) <| by
        rintro y ⟨t, ht, rfl⟩
        exact hmax ht
  dsimp only [p, q] at hsup hneg_d hpos_d
  have h0_nn : 0 ≤ hypothesisErr0 p D₁ := hypothesisErr0_nonneg p D₁
  have h1_nn : 0 ≤ hypothesisErr1 q D₁ := hypothesisErr1_nonneg q D₁
  rcases sgb_product_channel_bound W w₀ w₁ hsupp hc0 hc D₁ hs₀.1 hs₀.2 with
      ⟨h0, h0b⟩ | ⟨h1, h1b⟩
  · have hsum_pos : 0 < hypothesisErr0 p D₁ + hypothesisErr1 q D₁ := by linarith
    have hlog_le : -Real.log (hypothesisErr0 p D₁ + hypothesisErr1 q D₁) ≤
        -Real.log (hypothesisErr0 p D₁) :=
      neg_le_neg (Real.log_le_log h0 (le_add_of_nonneg_right h1_nn))
    refine ⟨hsum_pos, lt_of_le_of_lt hlog_le ?_⟩
    dsimp only [p, q]
    linarith [hsup, h0b, hneg_d]
  · have hsum_pos : 0 < hypothesisErr0 p D₁ + hypothesisErr1 q D₁ := by linarith
    have hlog_le : -Real.log (hypothesisErr0 p D₁ + hypothesisErr1 q D₁) ≤
        -Real.log (hypothesisErr1 q D₁) :=
      neg_le_neg (Real.log_le_log h1 (le_add_of_nonneg_left h0_nn))
    refine ⟨hsum_pos, lt_of_le_of_lt hlog_le ?_⟩
    dsimp only [p, q]
    linarith [hsup, h1b, hpos_d]

end ProductChannelBounds

section OneHopBinaryChannel

/-- Deterministic 1-bit blocklength-`n` error probability
$\frac{1}{2}(P(D_1 \mid w_0) + P(D_1^{\mathrm{c}} \mid w_1))$ over a binary-input DMC
`W : DiscreteChannel Bool Z`. -/
def binaryOneHopDetErr {Z : Type*} [Fintype Z] (W : DiscreteChannel Bool Z) {n : ℕ}
    (w₀ w₁ : Fin n → Bool) (D₁ : Finset (Fin n → Z)) : ℝ :=
  (hypothesisErr0 (dmcExtend n W w₀) D₁ + hypothesisErr1 (dmcExtend n W w₁) D₁) / 2

/-- Definitional unfolding of `binaryOneHopDetErr`. -/
lemma binaryOneHopDetErr_def {Z : Type*} [Fintype Z] (W : DiscreteChannel Bool Z) {n : ℕ}
    (w₀ w₁ : Fin n → Bool) (D₁ : Finset (Fin n → Z)) :
    binaryOneHopDetErr W w₀ w₁ D₁ =
      (hypothesisErr0 (dmcExtend n W w₀) D₁ + hypothesisErr1 (dmcExtend n W w₁) D₁) / 2 := by
  rfl

/-- Randomized 1-bit blocklength-`n` error probability for randomized codeword distributions
`μ₀, μ₁ : PMF (Fin n → Bool)` and randomized decoder `δ : (Fin n → Z) → PMF Bool` over a
binary-input DMC `W : DiscreteChannel Bool Z` under uniform prior `Θ ~ Bern(1/2)`. -/
def binaryOneHopRandErr {Z : Type*} [Fintype Z] (W : DiscreteChannel Bool Z) {n : ℕ}
    (μ₀ μ₁ : PMF (Fin n → Bool)) (δ : (Fin n → Z) → PMF Bool) : ℝ :=
  ((∑ z : Fin n → Z, ((μ₀.bind (dmcExtend n W)) z).toReal * (δ z true).toReal) +
    (∑ z : Fin n → Z, ((μ₁.bind (dmcExtend n W)) z).toReal * (δ z false).toReal)) / 2

/-- Definitional unfolding of `binaryOneHopRandErr`. -/
lemma binaryOneHopRandErr_def {Z : Type*} [Fintype Z] (W : DiscreteChannel Bool Z) {n : ℕ}
    (μ₀ μ₁ : PMF (Fin n → Bool)) (δ : (Fin n → Z) → PMF Bool) :
    binaryOneHopRandErr W μ₀ μ₁ δ =
      ((∑ z : Fin n → Z, ((μ₀.bind (dmcExtend n W)) z).toReal * (δ z true).toReal) +
        (∑ z : Fin n → Z, ((μ₁.bind (dmcExtend n W)) z).toReal * (δ z false).toReal)) / 2 := by
  rfl

/-- Every randomized 1-hop binary protocol can be derandomized without increasing error
probability. -/
theorem exists_det_binaryOneHop_err_le_rand {Z : Type*} [Fintype Z] (W : DiscreteChannel Bool Z)
    {n : ℕ} (μ₀ μ₁ : PMF (Fin n → Bool)) (δ : (Fin n → Z) → PMF Bool) :
    ∃ (w₀ w₁ : Fin n → Bool) (D₁ : Finset (Fin n → Z)),
      binaryOneHopDetErr W w₀ w₁ D₁ ≤ binaryOneHopRandErr W μ₀ μ₁ δ := by
  classical
  let p := μ₀.bind (dmcExtend n W)
  let q := μ₁.bind (dmcExtend n W)
  let D₁ : Finset (Fin n → Z) := Finset.univ.filter fun z ↦ (p z).toReal < (q z).toReal
  have hmin : hypothesisErr0 p D₁ + hypothesisErr1 q D₁ ≤
      (∑ z : Fin n → Z, (p z).toReal * (δ z true).toReal) +
        (∑ z : Fin n → Z, (q z).toReal * (δ z false).toReal) := by
    rw [hypothesisErr0_def, hypothesisErr1_def]
    have hD1_eq : ∑ z ∈ D₁, (p z).toReal + ∑ z ∈ D₁ᶜ, (q z).toReal =
        ∑ z : Fin n → Z, min (p z).toReal (q z).toReal := by
      rw [← Finset.sum_add_sum_compl D₁ (fun z ↦ min (p z).toReal (q z).toReal)]
      congr 1
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [Finset.mem_filter] at hz
        exact (min_eq_left hz.2.le).symm
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [Finset.mem_compl, Finset.mem_filter, not_and, not_lt] at hz
        exact (min_eq_right (hz (Finset.mem_univ z))).symm
    rw [hD1_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hδ : (δ z true).toReal + (δ z false).toReal = 1 := by
      have hsum := (δ z).sum_toReal_eq_one
      rw [Fintype.sum_bool] at hsum
      linarith
    have h1 : (δ z true).toReal * min (p z).toReal (q z).toReal ≤
        (p z).toReal * (δ z true).toReal := by
      rw [mul_comm (δ z true).toReal]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg
    have h2 : (δ z false).toReal * min (p z).toReal (q z).toReal ≤
        (q z).toReal * (δ z false).toReal := by
      rw [mul_comm (δ z false).toReal]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg
    calc
      min (p z).toReal (q z).toReal =
          ((δ z true).toReal + (δ z false).toReal) * min (p z).toReal (q z).toReal := by
        rw [hδ, one_mul]
      _ ≤ (p z).toReal * (δ z true).toReal + (q z).toReal * (δ z false).toReal := by linarith
  have hp_avg : hypothesisErr0 p D₁ =
      ∑ w : Fin n → Bool, (μ₀ w).toReal * hypothesisErr0 (dmcExtend n W w) D₁ := by
    rw [hypothesisErr0_def]
    have hpt : ∀ z, (p z).toReal =
        ∑ w : Fin n → Bool, (μ₀ w).toReal * (dmcExtend n W w z).toReal :=
      fun z ↦ by
        simp only [p, PMF.bind_apply, tsum_fintype]
        rw [ENNReal.toReal_sum fun w _ ↦
          ENNReal.mul_ne_top (μ₀.apply_ne_top w) ((dmcExtend n W w).apply_ne_top z)]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    simp_rw [hpt, Finset.sum_comm (s := D₁) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hypothesisErr0_def, Finset.mul_sum]
  have hq_avg : hypothesisErr1 q D₁ =
      ∑ w : Fin n → Bool, (μ₁ w).toReal * hypothesisErr1 (dmcExtend n W w) D₁ := by
    rw [hypothesisErr1_def]
    have hqt : ∀ z, (q z).toReal =
        ∑ w : Fin n → Bool, (μ₁ w).toReal * (dmcExtend n W w z).toReal :=
      fun z ↦ by
        simp only [q, PMF.bind_apply, tsum_fintype]
        rw [ENNReal.toReal_sum fun w _ ↦
          ENNReal.mul_ne_top (μ₁.apply_ne_top w) ((dmcExtend n W w).apply_ne_top z)]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    simp_rw [hqt, Finset.sum_comm (s := D₁ᶜ) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hypothesisErr1_def, Finset.mul_sum]
  have hexists_le : ∀ (μ : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ),
      ∃ w, f w ≤ ∑ x, (μ x).toReal * f x := fun μ f ↦ by
    by_contra h
    push Not at h
    have hlt : ∑ x : Fin n → Bool, (μ x).toReal * (∑ y, (μ y).toReal * f y) <
        ∑ x : Fin n → Bool, (μ x).toReal * f x := by
      obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
      have hx₀_pos : 0 < (μ x₀).toReal :=
        ENNReal.toReal_pos ((μ.mem_support_iff x₀).1 hx₀) (μ.apply_ne_top x₀)
      refine Finset.sum_lt_sum (fun x _ ↦
        mul_le_mul_of_nonneg_left (h x).le ENNReal.toReal_nonneg) ⟨x₀, Finset.mem_univ x₀, ?_⟩
      exact mul_lt_mul_of_pos_left (h x₀) hx₀_pos
    rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨w₀, hw₀⟩ := hexists_le μ₀ fun w ↦ hypothesisErr0 (dmcExtend n W w) D₁
  obtain ⟨w₁, hw₁⟩ := hexists_le μ₁ fun w ↦ hypothesisErr1 (dmcExtend n W w) D₁
  refine ⟨w₀, w₁, D₁, ?_⟩
  rw [binaryOneHopDetErr_def, binaryOneHopRandErr_def]
  linarith [hp_avg, hq_avg]

/-- Natural-logarithm blocklength-`n` error exponent $-\frac{1}{n} \log p \in [-\infty, +\infty]$
for error probability `p : ℝ`, returning `⊤ : EReal` when `p ≤ 0`. -/
def natErrExponent (n : ℕ) (p : ℝ) : EReal :=
  if p ≤ 0 then ⊤ else ((-Real.log p / (n : ℝ) : ℝ) : EReal)

/-- Definitional unfolding of `natErrExponent`. -/
lemma natErrExponent_def (n : ℕ) (p : ℝ) :
    natErrExponent n p = if p ≤ 0 then ⊤ else ((-Real.log p / (n : ℝ) : ℝ) : EReal) := by
  rfl

/-- Evaluation of `natErrExponent` at nonpositive error probabilities. -/
@[simp]
theorem natErrExponent_of_nonpos (n : ℕ) {p : ℝ} (hp : p ≤ 0) :
    natErrExponent n p = ⊤ := by
  rw [natErrExponent_def, ite_eq_left hp]

/-- Evaluation of `natErrExponent` at `0`. -/
theorem natErrExponent_zero (n : ℕ) : natErrExponent n 0 = ⊤ :=
  natErrExponent_of_nonpos n le_rfl

/-- Evaluation of `natErrExponent` at strictly positive error probabilities. -/
theorem natErrExponent_of_pos (n : ℕ) {p : ℝ} (hp : 0 < p) :
    natErrExponent n p = ((-Real.log p / (n : ℝ) : ℝ) : EReal) := by
  rw [natErrExponent_def, ite_eq_right (not_le.mpr hp)]

/-- Operational 1-hop binary-input channel error exponent
$E(W) = \sup_{\pi} \liminf_{n \to \infty} \left\{-\frac{1}{n} \log P_e(n, W)\right\}$ in `EReal`
over all sequences of randomized 1-bit protocols `(μ₀, μ₁, δ)`. -/
def oneHopBinaryChannelExponent {Z : Type*} [Fintype Z] (W : DiscreteChannel Bool Z) : EReal :=
  ⨆ (π : ∀ n : ℕ, PMF (Fin n → Bool) × PMF (Fin n → Bool) × ((Fin n → Z) → PMF Bool)),
    Filter.liminf (fun n ↦ natErrExponent n (binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2))
      Filter.atTop

/-- Definitional unfolding of `oneHopBinaryChannelExponent`. -/
lemma oneHopBinaryChannelExponent_def {Z : Type*} [Fintype Z] (W : DiscreteChannel Bool Z) :
    oneHopBinaryChannelExponent W =
      ⨆ (π : ∀ n : ℕ, PMF (Fin n → Bool) × PMF (Fin n → Bool) × ((Fin n → Z) → PMF Bool)),
        Filter.liminf (fun n ↦ natErrExponent n (binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2))
          Filter.atTop := by
  rfl

/-- Exact characterization of the 1-hop binary-input error exponent:
$E(W) = \sup_{s \in [0, 1]} \overline{d}_{\mathrm{C}}(W_0 \Vert W_1, s)$ (Shannon–Gallager–Berlekamp
1967, Corollary to Theorem 5). -/
theorem oneHopBinaryChannelExponent_eq_sup_chernoffDiv {Z : Type*} [Fintype Z]
    (W : DiscreteChannel Bool Z) :
    oneHopBinaryChannelExponent W =
      ⨆ s ∈ Set.Icc (0 : ℝ) 1,
        if _h : (commonSupport (W false) (W true)).Nonempty
        then (chernoffDiv (W false) (W true) s : EReal) else ⊤ := by
  classical
  by_cases hsupp : (commonSupport (W false) (W true)).Nonempty
  · have hmax_exists := exists_isMaxOn_chernoffDiv_Icc (W false) (W true) hsupp
    obtain ⟨s₀, hs₀, hmax, -, -⟩ := hmax_exists
    let E₁ : ℝ := chernoffDiv (W false) (W true) s₀
    have hrhs : (⨆ s ∈ Set.Icc (0 : ℝ) 1,
        if _h : (commonSupport (W false) (W true)).Nonempty
        then (chernoffDiv (W false) (W true) s : EReal) else ⊤) = (E₁ : EReal) := by
      simp only [dite_eq_left hsupp]
      refine le_antisymm ?_ ?_
      · exact iSup₂_le fun s hs ↦ EReal.coe_le_coe_iff.mpr (hmax hs)
      · exact le_iSup₂_of_le s₀ hs₀ le_rfl
    rw [hrhs]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun π ↦ ?_
      let suppPairs : Finset (Bool × Z) :=
        Finset.univ.filter fun p ↦ W p.1 p.2 ≠ 0
      have hne_pairs : suppPairs.Nonempty := by
        obtain ⟨z₀, hz₀⟩ := (W false).support_nonempty
        exact ⟨(false, z₀), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (W false).mem_support_iff z₀ |>.1 hz₀⟩⟩
      let c : ℝ := suppPairs.inf' hne_pairs fun p ↦ (W p.1 p.2).toReal
      have hc0 : 0 < c := by
        rw [Finset.lt_inf'_iff]
        rintro ⟨b, z⟩ hbz
        rw [Finset.mem_filter] at hbz
        exact ENNReal.toReal_pos hbz.2 ((W b).apply_ne_top z)
      have hc_le : ∀ b : Bool, ∀ z : Z, W b z ≠ 0 → c ≤ (W b z).toReal := fun b z hnz ↦
        Finset.inf'_le (fun p : Bool × Z ↦ (W p.1 p.2).toReal)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, z), hnz⟩)
      have hc1 : c ≤ 1 := by
        obtain ⟨⟨b₀, z₀⟩, hbz₀⟩ := hne_pairs
        rw [Finset.mem_filter] at hbz₀
        exact (hc_le b₀ z₀ hbz₀.2).trans
          (ENNReal.toReal_mono ENNReal.one_ne_top ((W b₀).coe_le_one z₀))
      have hlog_nn : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div hc0).mpr hc1)
      have hpair_supp : ∀ {n : ℕ} (w₀ w₁ : Fin n → Bool), ∀ i,
          (commonSupport (W (w₀ i)) (W (w₁ i))).Nonempty := by
        intro n w₀ w₁ i
        cases h0 : w₀ i <;> cases h1 : w₁ i
        · exact commonSupport_self_nonempty _
        · exact hsupp
        · exact commonSupport_comm (W false) (W true) ▸ hsupp
        · exact commonSupport_self_nonempty _
      have hbound_n : ∀ n : ℕ, 1 ≤ n →
          natErrExponent n (binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2) ≤
            ((E₁ + (Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 8) / n : ℝ) : EReal) := by
        intro n hn
        obtain ⟨w₀, w₁, D₁, hdet⟩ :=
          exists_det_binaryOneHop_err_le_rand W (π n).1 (π n).2.1 (π n).2.2
        have hc_dmc : ∀ i, ∀ z ∈ commonSupport (W (w₀ i)) (W (w₁ i)),
            c ≤ (W (w₀ i) z).toReal ∧ c ≤ (W (w₁ i) z).toReal := fun i z hz ↦ by
          obtain ⟨h0z, h1z⟩ := mem_commonSupport_iff.mp hz
          exact ⟨hc_le _ _ h0z, hc_le _ _ h1z⟩
        have hsgb := sgb_product_channel_max_bound W w₀ w₁ (hpair_supp w₀ w₁) hc0 hc_dmc D₁
        have hdet_pos : 0 < binaryOneHopDetErr W w₀ w₁ D₁ := by
          rw [binaryOneHopDetErr_def]; linarith [hsgb.1]
        have hrand_pos : 0 < binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2 :=
          hdet_pos.trans_le hdet
        rw [natErrExponent_def, ite_eq_right (not_le.mpr hrand_pos), EReal.coe_le_coe_iff]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlog_le : -Real.log (binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2) ≤
            -Real.log (binaryOneHopDetErr W w₀ w₁ D₁) :=
          neg_le_neg (Real.log_le_log hdet_pos hdet)
        have hdet_log : -Real.log (binaryOneHopDetErr W w₀ w₁ D₁) =
            -Real.log (hypothesisErr0 (dmcExtend n W w₀) D₁ +
              hypothesisErr1 (dmcExtend n W w₁) D₁) + Real.log 2 := by
          rw [binaryOneHopDetErr_def, Real.log_div hsgb.1.ne' (by norm_num)]
          ring
        have hsup_le : sSup ((chernoffDiv (dmcExtend n W w₀) (dmcExtend n W w₁)) ''
            Set.Icc (0 : ℝ) 1) ≤ (n : ℝ) * E₁ := by
          refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
          rintro y ⟨s, hs, rfl⟩
          change chernoffDiv (PMF.pi fun i ↦ W (w₀ i)) (PMF.pi fun i ↦ W (w₁ i)) s ≤ _
          rw [chernoffDiv_pi _ _ (hpair_supp w₀ w₁) s]
          calc
            ∑ i : Fin n, chernoffDiv (W (w₀ i)) (W (w₁ i)) s
              ≤ ∑ _i : Fin n, E₁ := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                cases h0 : w₀ i <;> cases h1 : w₁ i
                · rw [chernoffDiv_self]
                  exact chernoffDiv_nonneg hsupp hs₀.1 hs₀.2
                · exact hmax hs
                · rw [← chernoffDiv_one_sub]
                  exact hmax ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
                · rw [chernoffDiv_self]
                  exact chernoffDiv_nonneg hsupp hs₀.1 hs₀.2
            _ = (n : ℝ) * E₁ := by simp
        have hlog8 : Real.log 4 + Real.log 2 = Real.log 8 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hnum : -Real.log (binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2) ≤
            (n : ℝ) * E₁ + (Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 8) := by
          linarith [hlog_le, hdet_log, hsgb.2, hsup_le, hlog8]
        calc
          -Real.log (binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2) / (n : ℝ)
            ≤ ((n : ℝ) * E₁ + (Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 8)) / (n : ℝ) :=
              div_le_div_of_nonneg_right hnum hn_pos.le
          _ = E₁ + (Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 8) / n := by
              field_simp [hn_pos.ne']
      have hlim_eps : ∀ ε : ℝ, 0 < ε →
          Filter.liminf (fun n ↦
            natErrExponent n (binaryOneHopRandErr W (π n).1 (π n).2.1 (π n).2.2))
            Filter.atTop ≤ ((E₁ + ε : ℝ) : EReal) := fun ε hε ↦ by
        let B : ℝ := 4 * (Real.log (1 / c) + 1) / ε
        let C : ℝ := 2 * Real.log 8 / ε
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (max (B ^ 2) C))
        refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
        filter_upwards [Filter.eventually_ge_atTop (N₀ + 1)] with n hn
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hN₀_lt : max 1 (max (B ^ 2) C) < (n : ℝ) := by
          have : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₀ < n)
          exact hN₀.trans_lt this
        have hB_sq_lt : B ^ 2 < (n : ℝ) := (le_max_of_le_right (le_max_left _ _)).trans_lt hN₀_lt
        have hC_lt : C < (n : ℝ) := (le_max_of_le_right (le_max_right _ _)).trans_lt hN₀_lt
        have hB_lt_sqrt : B < Real.sqrt (n : ℝ) := by
          have : Real.sqrt (B ^ 2) < Real.sqrt (n : ℝ) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hB_sq_lt
          exact (le_of_le_of_eq (le_abs_self B) (Real.sqrt_sq_eq_abs B).symm).trans_lt this
        have hterm1 : Real.sqrt (2 * (n : ℝ)) * Real.log (1 / c) / (n : ℝ) < ε / 2 := by
          have hsq2 : Real.sqrt 2 < 2 := by
            rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have hrew : Real.sqrt (2 * (n : ℝ)) * Real.log (1 / c) / (n : ℝ) =
              Real.sqrt 2 * Real.log (1 / c) / Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]
            have hnsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              (Real.mul_self_sqrt hn_pos.le).symm
            conv_rhs => rw [← mul_div_mul_right _ _ hsqrt_pos.ne']
            rw [mul_assoc, ← hnsq]
            ring
          rw [hrew, div_lt_iff₀ hsqrt_pos]
          have h1 : Real.sqrt 2 * Real.log (1 / c) ≤ 2 * (Real.log (1 / c) + 1) := by
            nlinarith [Real.sqrt_nonneg 2]
          have h2 : 2 * (Real.log (1 / c) + 1) < (ε / 2) * Real.sqrt (n : ℝ) := by
            have hmul := mul_lt_mul_of_pos_left hB_lt_sqrt (by positivity : 0 < ε / 2)
            have hsimp : (ε / 2) * B = 2 * (Real.log (1 / c) + 1) := by
              dsimp only [B]; field_simp [hε.ne']; ring
            linarith
          exact h1.trans_lt h2
        have hterm2 : Real.log 8 / (n : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ hn_pos]
          have hmul := mul_lt_mul_of_pos_left hC_lt (by positivity : 0 < ε / 2)
          have hsimp : (ε / 2) * C = Real.log 8 := by
            dsimp only [C]; field_simp [hε.ne']
          linarith
        have hrem : (Real.sqrt (2 * n) * Real.log (1 / c) + Real.log 8) / (n : ℝ) ≤ ε := by
          rw [add_div]
          linarith
        exact (hbound_n n hn1).trans (EReal.coe_le_coe_iff.mpr (by linarith))
      have hlim_le :
          ∀ L : EReal, (∀ ε : ℝ, 0 < ε → L ≤ ((E₁ + ε : ℝ) : EReal)) → L ≤ (E₁ : EReal) := by
        intro L hL
        induction L using EReal.rec with
        | bot => exact bot_le
        | coe r =>
          rw [EReal.coe_le_coe_iff]
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          have hr := EReal.coe_le_coe_iff.mp (hL (ε / 2) (by positivity))
          linarith
        | top =>
          exfalso
          have htop := hL 1 zero_lt_one
          exact not_le_of_gt (EReal.coe_lt_top (E₁ + 1)) htop
      exact hlim_le _ hlim_eps
    · let w₀ : ∀ n, Fin n → Bool := fun _ _ ↦ false
      let w₁ : ∀ n, Fin n → Bool := fun _ _ ↦ true
      let D₁ : ∀ n, Finset (Fin n → Z) := fun n ↦
        Finset.univ.filter fun z ↦
          (dmcExtend n W (w₀ n) z).toReal < (dmcExtend n W (w₁ n) z).toReal
      let π₀ : ∀ n : ℕ, PMF (Fin n → Bool) × PMF (Fin n → Bool) × ((Fin n → Z) → PMF Bool) :=
        fun n ↦ (PMF.pure (w₀ n), PMF.pure (w₁ n), fun z ↦ PMF.pure (decide (z ∈ D₁ n)))
      refine le_iSup_of_le π₀ ?_
      refine Filter.le_liminf_of_le ?_ ?_
      · exact Filter.isCoboundedUnder_ge_of_le Filter.atTop fun _ ↦ le_top
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hrand_eq : binaryOneHopRandErr W (π₀ n).1 (π₀ n).2.1 (π₀ n).2.2 =
            binaryOneHopDetErr W (w₀ n) (w₁ n) (D₁ n) := by
          rw [binaryOneHopRandErr_def, binaryOneHopDetErr_def, hypothesisErr0_def,
            hypothesisErr1_def]
          simp only [π₀, PMF.pure_bind]
          congr 1
          congr 1
          · trans ∑ z : Fin n → Z, if z ∈ D₁ n then (dmcExtend n W (w₀ n) z).toReal else 0
            · refine Finset.sum_congr rfl fun z _ ↦ ?_
              by_cases hz : z ∈ D₁ n <;> simp [hz]
            · rw [Finset.sum_ite_mem, Finset.univ_inter]
          · trans ∑ z : Fin n → Z,
                if z ∈ (D₁ n)ᶜ then (dmcExtend n W (w₁ n) z).toReal else 0
            · refine Finset.sum_congr rfl fun z _ ↦ ?_
              by_cases hz : z ∈ D₁ n <;> simp [hz]
            · rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hrand_eq]
        rcases le_or_gt (binaryOneHopDetErr W (w₀ n) (w₁ n) (D₁ n)) 0 with hnonpos | hpos
        · rw [natErrExponent_def, ite_eq_left hnonpos]
          exact le_top
        · rw [natErrExponent_def, ite_eq_right (not_le.mpr hpos), EReal.coe_le_coe_iff]
          have hchernoff : hypothesisErr0 (dmcExtend n W (w₀ n)) (D₁ n) +
              hypothesisErr1 (dmcExtend n W (w₁ n)) (D₁ n) ≤
              Real.exp (-(n : ℝ) * E₁) := by
            have hle := hypothesisErr_le_chernoffCoeff (dmcExtend n W (w₀ n))
              (dmcExtend n W (w₁ n)) hs₀.1 hs₀.2
            change hypothesisErr0 (dmcExtend n W (w₀ n)) (D₁ n) +
              hypothesisErr1 (dmcExtend n W (w₁ n)) (D₁ n) ≤
              chernoffCoeff (dmcExtend n W (w₀ n)) (dmcExtend n W (w₁ n)) s₀ at hle
            have hcoeff : chernoffCoeff (dmcExtend n W (w₀ n)) (dmcExtend n W (w₁ n)) s₀ =
                Real.exp (-(n : ℝ) * E₁) := by
              change chernoffCoeff (PMF.pi fun i ↦ W (w₀ n i))
                (PMF.pi fun i ↦ W (w₁ n i)) s₀ = _
              rw [chernoffCoeff_pi]
              have hcoord : ∀ i : Fin n, chernoffCoeff (W (w₀ n i)) (W (w₁ n i)) s₀ =
                  Real.exp (-E₁) := fun _ ↦ by
                dsimp only [E₁, w₀, w₁]
                rw [chernoffDiv_def, neg_neg,
                  Real.exp_log ((chernoffCoeff_pos_iff _ _ _).mpr hsupp)]
              simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← Real.exp_nat_mul]
              congr 1; ring
            exact hle.trans_eq hcoeff
          have herr_exp : binaryOneHopDetErr W (w₀ n) (w₁ n) (D₁ n) ≤
              Real.exp (-(n : ℝ) * E₁) := by
            rw [binaryOneHopDetErr_def]
            have hsum_nn :
                0 ≤ hypothesisErr0 (dmcExtend n W (w₀ n)) (D₁ n) +
                  hypothesisErr1 (dmcExtend n W (w₁ n)) (D₁ n) :=
              add_nonneg (hypothesisErr0_nonneg _ _) (hypothesisErr1_nonneg _ _)
            linarith [hchernoff, hsum_nn]
          have hlog : Real.log (binaryOneHopDetErr W (w₀ n) (w₁ n) (D₁ n)) ≤
              -(n : ℝ) * E₁ := by
            simpa [Real.log_exp] using Real.log_le_log hpos herr_exp
          rw [le_div_iff₀ hn_pos]
          linarith
  · have hrhs : (⨆ s ∈ Set.Icc (0 : ℝ) 1,
        if _h : (commonSupport (W false) (W true)).Nonempty
        then (chernoffDiv (W false) (W true) s : EReal) else ⊤) = ⊤ := by
      simp only [dite_eq_right hsupp]
      exact le_antisymm le_top (le_iSup₂_of_le (0 : ℝ) (by norm_num) le_rfl)
    rw [hrhs]
    refine le_antisymm le_top ?_
    let w₀ : ∀ n, Fin n → Bool := fun _ _ ↦ false
    let w₁ : ∀ n, Fin n → Bool := fun _ _ ↦ true
    let D₁ : ∀ n, Finset (Fin n → Z) := fun n ↦
      if hn : 0 < n then Finset.univ.filter fun z ↦ W false (z ⟨0, hn⟩) = 0 else ∅
    let π₀ : ∀ n : ℕ, PMF (Fin n → Bool) × PMF (Fin n → Bool) × ((Fin n → Z) → PMF Bool) :=
      fun n ↦ (PMF.pure (w₀ n), PMF.pure (w₁ n), fun z ↦ PMF.pure (decide (z ∈ D₁ n)))
    refine le_iSup_of_le π₀ ?_
    refine Filter.le_liminf_of_le ?_ ?_
    · exact Filter.isCoboundedUnder_ge_of_le Filter.atTop fun _ ↦ le_top
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < n := hn
      have hrand_eq : binaryOneHopRandErr W (π₀ n).1 (π₀ n).2.1 (π₀ n).2.2 =
          binaryOneHopDetErr W (w₀ n) (w₁ n) (D₁ n) := by
        rw [binaryOneHopRandErr_def, binaryOneHopDetErr_def, hypothesisErr0_def,
          hypothesisErr1_def]
        simp only [π₀, PMF.pure_bind]
        congr 1
        congr 1
        · trans ∑ z : Fin n → Z, if z ∈ D₁ n then (dmcExtend n W (w₀ n) z).toReal else 0
          · refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hz : z ∈ D₁ n <;> simp [hz]
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
        · trans ∑ z : Fin n → Z, if z ∈ (D₁ n)ᶜ then (dmcExtend n W (w₁ n) z).toReal else 0
          · refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hz : z ∈ D₁ n <;> simp [hz]
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
      have herr0 : hypothesisErr0 (dmcExtend n W (w₀ n)) (D₁ n) = 0 := by
        rw [hypothesisErr0_def]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        simp only [D₁, dite_eq_left hn_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [dmcExtend_apply, PMF.pi_apply]
        have hprod0 : (∏ i : Fin n, W (w₀ n i) (z i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn_pos⟩) (by simpa [w₀] using hz)
        simp [hprod0]
      have herr1 : hypothesisErr1 (dmcExtend n W (w₁ n)) (D₁ n) = 0 := by
        rw [hypothesisErr1_def]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        simp only [D₁, dite_eq_left hn_pos, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and] at hz
        have htrue0 : W true (z ⟨0, hn_pos⟩) = 0 := by
          by_contra hne
          exact hsupp ⟨z ⟨0, hn_pos⟩, mem_commonSupport_iff.mpr ⟨hz, hne⟩⟩
        rw [dmcExtend_apply, PMF.pi_apply]
        have hprod0 : (∏ i : Fin n, W (w₁ n i) (z i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn_pos⟩) (by simpa [w₁] using htrue0)
        simp [hprod0]
      rw [hrand_eq, binaryOneHopDetErr_def, herr0, herr1, add_zero, zero_div, natErrExponent_def,
        ite_eq_left le_rfl]

/-- Concrete non-vacuity witness for `sgb_product_channel_max_bound` on `Bool` using
symmetric complementary channels `p = (3/4, 1/4)` and `q = (1/4, 3/4)`. -/
theorem exists_bool_sgb_strict_witness :
    ∃ (W : DiscreteChannel Bool Bool) (c : ℝ),
      0 < c ∧
      (∀ b y, W b y ≠ 0 → c ≤ (W b y).toReal) ∧
      0 < sSup ((chernoffDiv (W false) (W true)) '' Set.Icc (0 : ℝ) 1) := by
  let W : DiscreteChannel Bool Bool :=
    binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
  refine ⟨W, 1 / 4, by norm_num, ?_, ?_⟩
  · intro b y _
    cases b <;> cases y <;> simp only [W, toReal_binarySymmetricChannel_apply] <;> norm_num
  · have hsupp : (commonSupport (W false) (W true)).Nonempty :=
      ⟨false, mem_commonSupport_iff.mpr <| by
        constructor <;> simp only [W, binarySymmetricChannel_apply] <;> norm_num⟩
    have hcoeff_lt : chernoffCoeff (W false) (W true) (1 / 2) < 1 := by
      have hsub : commonSupport (W false) (W true) = Finset.univ := by
        ext y
        cases y <;> simp only [mem_commonSupport_iff, W, binarySymmetricChannel_apply] <;>
          norm_num
      rw [chernoffCoeff_def, hsub, Fintype.sum_bool]
      have hwf0 : (W false false).toReal = 3 / 4 := by
        simp only [W, toReal_binarySymmetricChannel_apply]; norm_num
      have hwf1 : (W false true).toReal = 1 / 4 := by
        simp only [W, toReal_binarySymmetricChannel_apply]; norm_num
      have hwt0 : (W true false).toReal = 1 / 4 := by
        simp only [W, toReal_binarySymmetricChannel_apply]; norm_num
      have hwt1 : (W true true).toReal = 3 / 4 := by
        simp only [W, toReal_binarySymmetricChannel_apply]; norm_num
      rw [hwf0, hwf1, hwt0, hwt1]
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
      simp_rw [h12, ← Real.sqrt_eq_rpow]
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
      have h316 : (3 / 4 : ℝ) * (1 / 4) = 3 / 16 := by norm_num
      have h136 : (1 / 4 : ℝ) * (3 / 4) = 3 / 16 := by norm_num
      rw [h316, h136, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hsqrt : Real.sqrt 3 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hdiv_pos : 0 < chernoffDiv (W false) (W true) (1 / 2) := by
      rw [chernoffDiv_def, neg_pos]
      exact Real.log_neg ((chernoffCoeff_pos_iff _ _ _).mpr hsupp) hcoeff_lt
    exact lt_of_lt_of_le hdiv_pos <|
      le_csSup ((isCompact_Icc.image (continuous_chernoffDiv hsupp)).bddAbove)
        ⟨1 / 2, by norm_num, rfl⟩

end OneHopBinaryChannel

end InformationTheory
