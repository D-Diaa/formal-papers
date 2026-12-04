module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Kaufman–Roberts Multirate Erlang Loss Recursion

Unnormalized occupancy weights, infinite-capacity product-Poisson occupancy probabilities,
finite-capacity truncated Erlang loss probabilities, and tail blocking probabilities for multirate
loss systems governed by the Kaufman–Roberts recursion (J. S. Kaufman, *Blocking in a completely
shared resource environment*, IEEE Trans. Commun. **29** (1981), 1474–1481; J. W. Roberts,
*A service system with heterogeneous user requirements*, Performance of Data Communications
Systems and their Applications, North-Holland, 1981, pp. 423–431).

## Main declarations

* `ProbabilityTheory.kaufmanRobertsWeight`: recursive unnormalized occupancy weights $q(j)$.
* `ProbabilityTheory.mul_kaufmanRobertsWeight_eq_sum`: Kaufman–Roberts recurrence identity
  $j \, q(j) = \sum_{i} \rho_i b_i \mathbf{1}_{\{b_i \le j\}} q(j - b_i)$.
* `ProbabilityTheory.kaufmanRobertsWeight_nonneg`,
  `ProbabilityTheory.kaufmanRobertsWeight_zero_pos`: nonnegativity of weights for nonnegative
  traffic intensities and positivity at state $0$.
* `ProbabilityTheory.map_sum_pi_poissonMeasure_real_singleton_eq`: identification of the
  product-Poisson total occupancy law with $\exp(-\sum_i \rho_i) q(j)$.
* `ProbabilityTheory.hasSum_kaufmanRobertsWeight`, `ProbabilityTheory.tsum_kaufmanRobertsWeight`:
  unconditional summability of $q(j)$ to $\exp(\sum_i \rho_i)$.
* `ProbabilityTheory.kaufmanRobertsProb`, `ProbabilityTheory.hasSum_kaufmanRobertsProb`,
  `ProbabilityTheory.tsum_kaufmanRobertsProb`, `ProbabilityTheory.mul_kaufmanRobertsProb_eq_sum`:
  normalized infinite-capacity occupancy distribution $\pi(j)$.
* `ProbabilityTheory.kaufmanRobertsTruncProb`, `ProbabilityTheory.kaufmanRobertsTruncProb_nonneg`,
  `ProbabilityTheory.sum_kaufmanRobertsTruncProb_eq_one`: finite-capacity truncated Erlang loss
  probabilities $\pi_C(j)$.
* `ProbabilityTheory.kaufmanRobertsBlockingProb`,
  `ProbabilityTheory.kaufmanRobertsBlockingProb_nonneg`,
  `ProbabilityTheory.kaufmanRobertsBlockingProb_anti_threshold`,
  `ProbabilityTheory.kaufmanRobertsTruncBlockingProb`,
  `ProbabilityTheory.kaufmanRobertsTruncBlockingProb_nonneg`,
  `ProbabilityTheory.kaufmanRobertsTruncBlockingProb_anti_threshold`,
  `ProbabilityTheory.kaufmanRobertsTruncBlockingProb_eq_zero_of_le`,
  `ProbabilityTheory.tendsto_kaufmanRobertsTruncBlockingProb_atTop`: infinite-capacity and
  truncated blocking probabilities, threshold antitonicity, vanishing above capacity, and
  convergence as $C \to \infty$.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section KaufmanRobertsRecursion

variable {ι : Type*} [Fintype ι]

/-- Unnormalized Kaufman–Roberts occupancy weights $q(j)$ ($j \in \mathbb{N}$) for traffic
intensities `ρ : ι → ℝ` and integer resource requirements `b : ι → ℕ`, defined recursively by
$q(0) = 1$ and $q(j + 1) = \frac{1}{j + 1} \sum_i \rho_i b_i \mathbf{1}_{\{0 < b_i \le j + 1\}}
q(j + 1 - b_i)$. -/
def kaufmanRobertsWeight (ρ : ι → ℝ) (b : ι → ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    (1 / ((j + 1 : ℕ) : ℝ)) *
      ∑ i : ι, ρ i * (b i : ℝ) *
        (if 0 < b i ∧ b i ≤ j + 1 then kaufmanRobertsWeight ρ b (j + 1 - b i) else 0)
termination_by j => j
decreasing_by
  omega

/-- Base value $q(0) = 1$ of the unnormalized Kaufman–Roberts weights. -/
@[simp]
theorem kaufmanRobertsWeight_zero (ρ : ι → ℝ) (b : ι → ℕ) :
    kaufmanRobertsWeight ρ b 0 = 1 := by
  simp [kaufmanRobertsWeight]

/-- One-step recursive unfolding of `ProbabilityTheory.kaufmanRobertsWeight` at $j + 1$. -/
theorem kaufmanRobertsWeight_succ (ρ : ι → ℝ) (b : ι → ℕ) (j : ℕ) :
    kaufmanRobertsWeight ρ b (j + 1) =
      (1 / ((j + 1 : ℕ) : ℝ)) *
        ∑ i : ι, ρ i * (b i : ℝ) *
          (if 0 < b i ∧ b i ≤ j + 1 then kaufmanRobertsWeight ρ b (j + 1 - b i) else 0) := by
  rw [kaufmanRobertsWeight]

/-- Kaufman–Roberts recurrence identity $j \, q(j) = \sum_{i} \rho_i b_i \mathbf{1}_{\{b_i \le j\}}
q(j - b_i)$ for every $j \in \mathbb{N}$. -/
theorem mul_kaufmanRobertsWeight_eq_sum (ρ : ι → ℝ) (b : ι → ℕ) (j : ℕ) :
    (j : ℝ) * kaufmanRobertsWeight ρ b j =
      ∑ i : ι, ρ i * (b i : ℝ) * (if b i ≤ j then kaufmanRobertsWeight ρ b (j - b i) else 0) := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hbi
    · simp [hbi]
    · simp
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [kaufmanRobertsWeight_succ, ← mul_assoc, mul_one_div_cancel hk, one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hbi0 : b i = 0
    · simp [hbi0]
    · have hpos : 0 < b i := Nat.pos_of_ne_zero hbi0
      simp [hpos]

/-- Nonnegativity of the unnormalized Kaufman–Roberts weights when all traffic intensities are
nonnegative. -/
theorem kaufmanRobertsWeight_nonneg {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (b : ι → ℕ) (j : ℕ) :
    0 ≤ kaufmanRobertsWeight ρ b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [kaufmanRobertsWeight_zero]
      exact zero_le_one
    | succ k =>
      rw [kaufmanRobertsWeight_succ]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      refine mul_nonneg (mul_nonneg (hρ i) (Nat.cast_nonneg _)) ?_
      split_ifs with hcond
      · exact ih (k + 1 - b i) (by omega)
      · exact le_rfl

/-- Strict positivity of the initial Kaufman–Roberts weight $q(0) = 1$. -/
theorem kaufmanRobertsWeight_zero_pos (ρ : ι → ℝ) (b : ι → ℕ) :
    0 < kaufmanRobertsWeight ρ b 0 := by
  rw [kaufmanRobertsWeight_zero]
  exact zero_lt_one

section PoissonOccupancyLaw

private def poissonProdWeight (ρ : ι → ℝ) (N : ι → ℕ) : ℝ :=
  ∏ i : ι, (poissonMeasure (Real.toNNReal (ρ i))).real {N i}

private lemma poissonProdWeight_nonneg (ρ : ι → ℝ) (N : ι → ℕ) :
    0 ≤ poissonProdWeight ρ N :=
  Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg

private lemma pi_poissonMeasure_real_singleton (ρ : ι → ℝ) (N : ι → ℕ) :
    (MeasureTheory.Measure.pi fun i : ι ↦ poissonMeasure (Real.toNNReal (ρ i))).real {N} =
      poissonProdWeight ρ N := by
  have hsing : ({N} : Set (ι → ℕ)) = Set.pi Set.univ fun i : ι ↦ ({N i} : Set ℕ) := by
    ext M
    simp [funext_iff]
  rw [Measure.real, hsing, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma pi_poissonMeasure_real_eq_tsum (ρ : ι → ℝ) (A : Set (ι → ℕ)) :
    (MeasureTheory.Measure.pi fun i : ι ↦ poissonMeasure (Real.toNNReal (ρ i))).real A =
      ∑' N : ι → ℕ, A.indicator (poissonProdWeight ρ) N := by
  classical
  let μ : Measure (ι → ℕ) :=
    MeasureTheory.Measure.pi fun i : ι ↦ poissonMeasure (Real.toNNReal (ρ i))
  have htsum := μ.tsum_indicator_apply_singleton A MeasurableSet.of_discrete
  have hreal : μ.real A = (∑' N : ι → ℕ, A.indicator (fun M ↦ μ {M}) N).toReal := by
    rw [Measure.real, htsum]
  have hne (N : ι → ℕ) : A.indicator (fun M ↦ μ {M}) N ≠ ⊤ := by
    by_cases hN : N ∈ A <;> simp [Set.indicator, hN, measure_ne_top]
  rw [hreal, ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun N ↦ ?_
  by_cases hN : N ∈ A
  · simp only [hN, Set.indicator_of_mem, ← pi_poissonMeasure_real_singleton]
    rfl
  · simp [hN]

private lemma summable_poissonProdWeight (ρ : ι → ℝ) :
    Summable (poissonProdWeight ρ) := by
  classical
  let μ : Measure (ι → ℕ) :=
    MeasureTheory.Measure.pi fun i : ι ↦ poissonMeasure (Real.toNNReal (ρ i))
  have htsum := μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hne : (∑' N : ι → ℕ, μ {N}) ≠ ⊤ := by
    have huniv : (Set.univ.indicator fun N : ι → ℕ ↦ μ {N}) = fun N ↦ μ {N} := by
      ext N; simp
    rw [huniv] at htsum
    rw [htsum]
    exact measure_ne_top μ Set.univ
  have hsum_enn : Summable fun N : ι → ℕ ↦ (μ {N}).toReal :=
    ENNReal.summable_toReal hne
  refine hsum_enn.congr fun N ↦ ?_
  exact pi_poissonMeasure_real_singleton ρ N

private lemma natCast_succ_mul_poissonProdWeight_update [DecidableEq ι] {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (i : ι) (M : ι → ℕ) :
    ((M i + 1 : ℕ) : ℝ) * poissonProdWeight ρ (Function.update M i (M i + 1)) =
      ρ i * poissonProdWeight ρ M := by
  let f : ι → ℝ := fun l ↦ (poissonMeasure (Real.toNNReal (ρ l))).real {M l}
  let g : ι → ℝ := fun l ↦
    (poissonMeasure (Real.toNNReal (ρ l))).real {(Function.update M i (M i + 1)) l}
  have hg : g i * ∏ l ∈ Finset.univ.erase i, g l =
      g i * ∏ l ∈ Finset.univ.erase i, f l := by
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    simp [g, f, Function.update_of_ne hli]
  have hpois : ((M i + 1 : ℕ) : ℝ) * g i = ρ i * f i := by
    have hne : ((M i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hcoe : (Real.toNNReal (ρ i) : ℝ) = ρ i := Real.coe_toNNReal (ρ i) (hρ i)
    simp only [g, f, Function.update_self, poissonMeasure_real_singleton, hcoe,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hne]
  have hprod_g : poissonProdWeight ρ (Function.update M i (M i + 1)) =
      g i * ∏ l ∈ Finset.univ.erase i, g l :=
    (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)).symm
  have hprod_f : poissonProdWeight ρ M =
      f i * ∏ l ∈ Finset.univ.erase i, f l :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  rw [hprod_g, hg, ← mul_assoc, hpois, mul_assoc, ← hprod_f]

private lemma sum_mul_update_succ [DecidableEq ι] (b : ι → ℕ) (i : ι) (M : ι → ℕ) :
    (∑ l : ι, b l * Function.update M i (M i + 1) l) = b i + ∑ l : ι, b l * M l := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun l ↦ b l * M l) (Finset.mem_univ i)]
  simp only [Function.update_self, mul_add, mul_one]
  have herase : (∑ l ∈ Finset.univ.erase i, b l * Function.update M i (M i + 1) l) =
      ∑ l ∈ Finset.univ.erase i, b l * M l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  rw [herase]
  omega

private lemma tsum_coord_step [DecidableEq ι] (ρ : ι → ℝ) (b : ι → ℕ) (i : ι) (j : ℕ) :
    (∑' N : ι → ℕ,
      if ∑ l : ι, b l * N l = j then (b i : ℝ) * (N i : ℝ) * poissonProdWeight ρ N else 0) =
    ∑' M : ι → ℕ,
      if ∑ l : ι, b l * Function.update M i (M i + 1) l = j then
        (b i : ℝ) * ((M i + 1 : ℕ) : ℝ) * poissonProdWeight ρ (Function.update M i (M i + 1))
      else 0 := by
  let stepUp : (ι → ℕ) → (ι → ℕ) := fun M ↦ Function.update M i (M i + 1)
  have hinj : Function.Injective stepUp := by
    intro M₁ M₂ h
    ext l
    by_cases hli : l = i
    · subst hli
      have hi := congrFun h l
      simp only [stepUp, Function.update_self, Nat.add_right_cancel_iff] at hi
      exact hi
    · have hl := congrFun h l
      simpa [stepUp, Function.update_of_ne hli] using hl
  refine (hinj.tsum_eq
    (f := fun N : ι → ℕ ↦
      if ∑ l : ι, b l * N l = j then (b i : ℝ) * (N i : ℝ) * poissonProdWeight ρ N else 0)
    fun N hN ↦ ?_).symm.trans ?_
  · by_cases hNi0 : N i = 0
    · simp [hNi0] at hN
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hNi0
      refine ⟨Function.update N i n, ?_⟩
      ext l
      by_cases hli : l = i
      · subst hli
        simp [stepUp, hn]
      · simp [stepUp, Function.update_of_ne hli]
  · refine tsum_congr fun M ↦ ?_
    simp [stepUp]

/-- Product-Poisson total occupancy identity: if $N = (N_i)_{i \in \iota}$ has product Poisson law
$\bigotimes_{i \in \iota} \mathrm{Pois}(\rho_i)$ with $\rho_i \ge 0$ and $b_i \ge 1$ for all
$i \in \iota$, then for every $j \in \mathbb{N}$,
$$
  \mathbb{P}\!\left(\sum_{i \in \iota} b_i N_i = j\right)
  = \exp\!\left(-\sum_{i \in \iota} \rho_i\right) q(j).
$$ -/
theorem map_sum_pi_poissonMeasure_real_singleton_eq {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) (j : ℕ) :
    ((MeasureTheory.Measure.pi fun i : ι ↦ poissonMeasure (Real.toNNReal (ρ i))).map
      (fun N : ι → ℕ ↦ ∑ i : ι, b i * N i)).real ({j} : Set ℕ) =
      Real.exp (-∑ i : ι, ρ i) * kaufmanRobertsWeight ρ b j := by
  classical
  let μ : Measure (ι → ℕ) :=
    MeasureTheory.Measure.pi fun i : ι ↦ poissonMeasure (Real.toNNReal (ρ i))
  let S : (ι → ℕ) → ℕ := fun N ↦ ∑ i : ι, b i * N i
  let p : ℕ → ℝ := fun k ↦ (μ.map S).real ({k} : Set ℕ)
  have hp_eq (k : ℕ) : p k = ∑' N : ι → ℕ, if S N = k then poissonProdWeight ρ N else 0 := by
    dsimp only [p]
    have hmap : (μ.map S).real ({k} : Set ℕ) = μ.real (S ⁻¹' ({k} : Set ℕ)) := by
      rw [Measure.real, Measure.real,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
    rw [hmap, pi_poissonMeasure_real_eq_tsum]
    refine tsum_congr fun N ↦ ?_
    by_cases hNk : S N = k <;> simp [Set.indicator, hNk]
  suffices h : ∀ k : ℕ, p k = Real.exp (-∑ i : ι, ρ i) * kaufmanRobertsWeight ρ b k from h j
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [hp_eq 0, kaufmanRobertsWeight_zero, mul_one]
      have hzero_iff (N : ι → ℕ) : S N = 0 ↔ N = 0 := by
        simp only [S, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, mul_eq_zero,
          (hb _).ne', false_or, funext_iff, Pi.zero_apply]
      have htsum0 :
          (∑' N : ι → ℕ, if S N = 0 then poissonProdWeight ρ N else 0) =
            poissonProdWeight ρ 0 := by
        refine (tsum_eq_single (0 : ι → ℕ) fun N hN ↦ ?_).trans (by simp [hzero_iff])
        simp [hzero_iff, hN]
      rw [htsum0, poissonProdWeight]
      have hprod_exp :
          (∏ i : ι, (poissonMeasure (Real.toNNReal (ρ i))).real {(0 : ι → ℕ) i}) =
            ∏ i : ι, Real.exp (-ρ i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcoe : (Real.toNNReal (ρ i) : ℝ) = ρ i := Real.coe_toNNReal (ρ i) (hρ i)
        simp [poissonMeasure_real_singleton, hcoe]
      rw [hprod_exp, ← Real.exp_sum, Finset.sum_neg_distrib]
    | succ m =>
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hrec : ((m + 1 : ℕ) : ℝ) * p (m + 1) =
          ∑ i : ι, ρ i * (b i : ℝ) * (if b i ≤ m + 1 then p (m + 1 - b i) else 0) := by
        rw [hp_eq (m + 1), ← tsum_mul_left]
        have hterm (N : ι → ℕ) :
            ((m + 1 : ℕ) : ℝ) * (if S N = m + 1 then poissonProdWeight ρ N else 0) =
              ∑ i : ι, if S N = m + 1 then
                (b i : ℝ) * (N i : ℝ) * poissonProdWeight ρ N else 0 := by
          by_cases hSN : S N = m + 1
          · simp only [hSN, ↓reduceIte, ← Finset.sum_mul]
            congr 1
            have hcast : ((m + 1 : ℕ) : ℝ) = ∑ i : ι, (b i : ℝ) * (N i : ℝ) := by
              have hSN' : (S N : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hSN
              simpa [S, Nat.cast_sum, Nat.cast_mul] using hSN'.symm
            exact hcast
          · simp [hSN]
        simp_rw [hterm]
        have hsum_i (i : ι) :
            Summable fun N : ι → ℕ ↦
              if S N = m + 1 then (b i : ℝ) * (N i : ℝ) * poissonProdWeight ρ N else 0 := by
          refine Summable.of_nonneg_of_le
            (fun N ↦ by
              split_ifs
              exacts [mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (poissonProdWeight_nonneg ρ N), le_rfl])
            (fun N ↦ ?_)
            ((summable_poissonProdWeight ρ).mul_left ((m + 1 : ℕ) : ℝ))
          split_ifs with hSN
          · have hle_nat : b i * N i ≤ m + 1 := by
              rw [← hSN]
              exact Finset.single_le_sum (f := fun l ↦ b l * N l)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            have hle_real : (b i : ℝ) * (N i : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast hle_nat
            exact mul_le_mul_of_nonneg_right hle_real (poissonProdWeight_nonneg ρ N)
          · exact mul_nonneg (Nat.cast_nonneg _) (poissonProdWeight_nonneg ρ N)
        rw [Summable.tsum_finsetSum fun i _ ↦ hsum_i i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tsum_coord_step ρ b i (m + 1)]
        have hrewrite (M : ι → ℕ) :
            (if S (Function.update M i (M i + 1)) = m + 1 then
              (b i : ℝ) * ((M i + 1 : ℕ) : ℝ) *
                poissonProdWeight ρ (Function.update M i (M i + 1))
            else 0) =
            (ρ i * (b i : ℝ)) *
              (if b i ≤ m + 1 then (if S M = m + 1 - b i then poissonProdWeight ρ M else 0)
              else 0) := by
          have hS_upd : S (Function.update M i (M i + 1)) = b i + S M :=
            sum_mul_update_succ b i M
          have hcond : (S (Function.update M i (M i + 1)) = m + 1) ↔
              (b i ≤ m + 1 ∧ S M = m + 1 - b i) := by
            rw [hS_upd]
            omega
          by_cases hbi : b i ≤ m + 1
          · by_cases hSM : S M = m + 1 - b i
            · have htrue : S (Function.update M i (M i + 1)) = m + 1 := hcond.mpr ⟨hbi, hSM⟩
              simp only [htrue, hbi, hSM, ↓reduceIte]
              rw [mul_assoc (b i : ℝ), natCast_succ_mul_poissonProdWeight_update hρ i M]
              ring
            · have hfalse : ¬ S (Function.update M i (M i + 1)) = m + 1 :=
                fun h' ↦ hSM (hcond.mp h').2
              simp [hfalse, hbi, hSM]
          · have hfalse : ¬ S (Function.update M i (M i + 1)) = m + 1 :=
              fun h' ↦ hbi (hcond.mp h').1
            simp [hfalse, hbi]
        dsimp only [S] at hrewrite
        simp_rw [hrewrite]
        rw [tsum_mul_left]
        by_cases hbi : b i ≤ m + 1
        · simp [S, hbi, hp_eq (m + 1 - b i)]
        · simp [hbi]
      have hstep : p (m + 1) =
          (1 / ((m + 1 : ℕ) : ℝ)) *
            ∑ i : ι, ρ i * (b i : ℝ) *
              (if 0 < b i ∧ b i ≤ m + 1 then
                Real.exp (-∑ l : ι, ρ l) * kaufmanRobertsWeight ρ b (m + 1 - b i) else 0) := by
        have hdiv : p (m + 1) = (1 / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) * p (m + 1)) := by
          rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul]
        rw [hdiv, hrec]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpos : 0 < b i := hb i
        by_cases hbi : b i ≤ m + 1
        · simp [hpos, hbi, ih (m + 1 - b i) (by omega)]
        · simp [hpos, hbi]
      rw [hstep, kaufmanRobertsWeight_succ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring

/-- Unconditional summability of the unnormalized Kaufman–Roberts weights $q(j)$ to
$\exp(\sum_{i \in \iota} \rho_i)$ whenever $\rho_i \ge 0$ and $b_i \ge 1$ for all $i \in \iota$. -/
theorem hasSum_kaufmanRobertsWeight {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) :
    HasSum (kaufmanRobertsWeight ρ b) (Real.exp (∑ i : ι, ρ i)) := by
  let μ : Measure (ι → ℕ) :=
    MeasureTheory.Measure.pi fun i : ι ↦ poissonMeasure (Real.toNNReal (ρ i))
  let S : (ι → ℕ) → ℕ := fun N ↦ ∑ i : ι, b i * N i
  have htsum_enn := (μ.map S).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have huniv_ind :
      (Set.univ.indicator fun k : ℕ ↦ (μ.map S) ({k} : Set ℕ)) =
        fun k : ℕ ↦ (μ.map S) ({k} : Set ℕ) := by
    ext k; simp
  rw [huniv_ind, measure_univ] at htsum_enn
  have hsum_prob : HasSum (fun k : ℕ ↦ (μ.map S).real ({k} : Set ℕ)) 1 := by
    have hs : Summable fun k : ℕ ↦ ((μ.map S) ({k} : Set ℕ)).toReal :=
      ENNReal.summable_toReal (by rw [htsum_enn]; exact ENNReal.one_ne_top)
    have hval : (∑' k : ℕ, ((μ.map S) ({k} : Set ℕ)).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top (μ.map S) ({k} : Set ℕ)), htsum_enn]
      simp
    simpa [Measure.real, hval] using hs.hasSum
  have heq :
      (fun k : ℕ ↦ (μ.map S).real ({k} : Set ℕ)) =
        fun k : ℕ ↦ Real.exp (-∑ i : ι, ρ i) * kaufmanRobertsWeight ρ b k :=
    funext fun k ↦ map_sum_pi_poissonMeasure_real_singleton_eq hρ hb k
  have hsum_prod :
      HasSum (fun k : ℕ ↦ Real.exp (-∑ i : ι, ρ i) * kaufmanRobertsWeight ρ b k) 1 :=
    heq ▸ hsum_prob
  have hmul := hsum_prod.mul_left (Real.exp (∑ i : ι, ρ i))
  have hexp : Real.exp (∑ i : ι, ρ i) * Real.exp (-∑ i : ι, ρ i) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul' :
      HasSum (fun k : ℕ ↦ (Real.exp (∑ i : ι, ρ i) * Real.exp (-∑ i : ι, ρ i)) *
        kaufmanRobertsWeight ρ b k) (Real.exp (∑ i : ι, ρ i) * 1) := by
    simpa only [mul_assoc] using hmul
  simpa only [hexp, one_mul, mul_one] using hmul'

/-- Total weight identity $\sum_{j=0}^\infty q(j) = \exp(\sum_{i \in \iota} \rho_i)$ for
nonnegative traffic intensities and positive resource requirements. -/
theorem tsum_kaufmanRobertsWeight {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) :
    (∑' j : ℕ, kaufmanRobertsWeight ρ b j) = Real.exp (∑ i : ι, ρ i) :=
  (hasSum_kaufmanRobertsWeight hρ hb).tsum_eq

end PoissonOccupancyLaw

section StationaryAndTruncatedLaws

/-- Infinite-capacity stationary occupancy probability
$\pi(j) = \exp(-\sum_{i \in \iota} \rho_i) q(j)$ at total occupancy $j \in \mathbb{N}$. -/
@[expose]
def kaufmanRobertsProb (ρ : ι → ℝ) (b : ι → ℕ) (j : ℕ) : ℝ :=
  Real.exp (-∑ i : ι, ρ i) * kaufmanRobertsWeight ρ b j

/-- Function-level unfolding of `ProbabilityTheory.kaufmanRobertsProb`. -/
theorem kaufmanRobertsProb_def (ρ : ι → ℝ) (b : ι → ℕ) :
    kaufmanRobertsProb ρ b = fun j ↦ Real.exp (-∑ i : ι, ρ i) * kaufmanRobertsWeight ρ b j :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.kaufmanRobertsProb`. -/
theorem kaufmanRobertsProb_apply (ρ : ι → ℝ) (b : ι → ℕ) (j : ℕ) :
    kaufmanRobertsProb ρ b j = Real.exp (-∑ i : ι, ρ i) * kaufmanRobertsWeight ρ b j :=
  rfl

/-- Nonnegativity of `ProbabilityTheory.kaufmanRobertsProb` when traffic intensities are
nonnegative. -/
theorem kaufmanRobertsProb_nonneg {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (b : ι → ℕ) (j : ℕ) :
    0 ≤ kaufmanRobertsProb ρ b j :=
  mul_nonneg (Real.exp_nonneg _) (kaufmanRobertsWeight_nonneg hρ b j)

/-- Unconditional summability of `ProbabilityTheory.kaufmanRobertsProb` to $1$ when $\rho_i \ge 0$
and $b_i \ge 1$ for all $i \in \iota$. -/
theorem hasSum_kaufmanRobertsProb {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) :
    HasSum (kaufmanRobertsProb ρ b) 1 := by
  have hmul := (hasSum_kaufmanRobertsWeight hρ hb).mul_left (Real.exp (-∑ i : ι, ρ i))
  have hexp : Real.exp (-∑ i : ι, ρ i) * Real.exp (∑ i : ι, ρ i) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simpa [kaufmanRobertsProb_def, hexp] using hmul

/-- Normalization identity $\sum_{j=0}^\infty \pi(j) = 1$ for the infinite-capacity
Kaufman–Roberts occupancy distribution. -/
theorem tsum_kaufmanRobertsProb {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) :
    (∑' j : ℕ, kaufmanRobertsProb ρ b j) = 1 :=
  (hasSum_kaufmanRobertsProb hρ hb).tsum_eq

/-- Kaufman–Roberts recurrence identity
$j \, \pi(j) = \sum_{i} \rho_i b_i \mathbf{1}_{\{b_i \le j\}} \pi(j - b_i)$ for the normalized
occupancy probabilities. -/
theorem mul_kaufmanRobertsProb_eq_sum (ρ : ι → ℝ) (b : ι → ℕ) (j : ℕ) :
    (j : ℝ) * kaufmanRobertsProb ρ b j =
      ∑ i : ι,
        ρ i * (b i : ℝ) * (if b i ≤ j then kaufmanRobertsProb ρ b (j - b i) else 0) := by
  have h := congrArg (fun x ↦ Real.exp (-∑ i : ι, ρ i) * x)
    (mul_kaufmanRobertsWeight_eq_sum ρ b j)
  rw [← mul_assoc, mul_comm (Real.exp _) (j : ℝ), mul_assoc,
    ← kaufmanRobertsProb_apply] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hbi : b i ≤ j
  · simp only [hbi, ↓reduceIte, kaufmanRobertsProb_apply]
    ring
  · simp [hbi]

/-- Truncated finite-capacity Kaufman–Roberts stationary probability $\pi_C(j)$ at capacity
$C \in \mathbb{N}$ and occupancy $j \in \mathbb{N}$. -/
@[expose]
def kaufmanRobertsTruncProb (ρ : ι → ℝ) (b : ι → ℕ) (cap j : ℕ) : ℝ :=
  if j ≤ cap then
    kaufmanRobertsWeight ρ b j / ∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m
  else 0

/-- Function-level unfolding of `ProbabilityTheory.kaufmanRobertsTruncProb`. -/
theorem kaufmanRobertsTruncProb_def (ρ : ι → ℝ) (b : ι → ℕ) (cap : ℕ) :
    kaufmanRobertsTruncProb ρ b cap = fun j ↦
      if j ≤ cap then
        kaufmanRobertsWeight ρ b j / ∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m
      else 0 :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.kaufmanRobertsTruncProb`. -/
theorem kaufmanRobertsTruncProb_apply (ρ : ι → ℝ) (b : ι → ℕ) (cap j : ℕ) :
    kaufmanRobertsTruncProb ρ b cap j =
      if j ≤ cap then
        kaufmanRobertsWeight ρ b j / ∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m
      else 0 :=
  rfl

private lemma sum_range_kaufmanRobertsWeight_pos {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (b : ι → ℕ) (cap : ℕ) :
    0 < ∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m := by
  refine lt_of_lt_of_le (kaufmanRobertsWeight_zero_pos ρ b) ?_
  exact Finset.single_le_sum (fun m _ ↦ kaufmanRobertsWeight_nonneg hρ b m)
    (Finset.mem_range.mpr (Nat.zero_lt_succ cap))

/-- Nonnegativity of `ProbabilityTheory.kaufmanRobertsTruncProb` for nonnegative traffic
intensities. -/
theorem kaufmanRobertsTruncProb_nonneg {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (b : ι → ℕ) (cap j : ℕ) :
    0 ≤ kaufmanRobertsTruncProb ρ b cap j := by
  rw [kaufmanRobertsTruncProb_apply]
  split_ifs
  · exact div_nonneg (kaufmanRobertsWeight_nonneg hρ b j)
      (sum_range_kaufmanRobertsWeight_pos hρ b cap).le
  · exact le_rfl

/-- Normalization $\sum_{j=0}^C \pi_C(j) = 1$ of the truncated Kaufman–Roberts stationary
distribution on $\{0, \dots, C\}$. -/
theorem sum_kaufmanRobertsTruncProb_eq_one {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (b : ι → ℕ) (cap : ℕ) :
    ∑ j ∈ Finset.range (cap + 1), kaufmanRobertsTruncProb ρ b cap j = 1 := by
  have hZ : (∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m) ≠ 0 :=
    (sum_range_kaufmanRobertsWeight_pos hρ b cap).ne'
  have hterm :
      (∑ j ∈ Finset.range (cap + 1), kaufmanRobertsTruncProb ρ b cap j) =
        ∑ j ∈ Finset.range (cap + 1),
          kaufmanRobertsWeight ρ b j /
            ∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ cap := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [kaufmanRobertsTruncProb_apply, hjle]
  rw [hterm, ← Finset.sum_div, div_self hZ]

end StationaryAndTruncatedLaws

section BlockingProbabilities

/-- Infinite-capacity tail blocking probability $B(\theta) = \sum_{j > \theta} \pi(j)$ above
threshold `threshold : ℝ`. -/
@[expose]
def kaufmanRobertsBlockingProb (ρ : ι → ℝ) (b : ι → ℕ) (threshold : ℝ) : ℝ :=
  ∑' j : ℕ, if threshold < (j : ℝ) then kaufmanRobertsProb ρ b j else 0

/-- Unfolding of `ProbabilityTheory.kaufmanRobertsBlockingProb`. -/
theorem kaufmanRobertsBlockingProb_def (ρ : ι → ℝ) (b : ι → ℕ) (threshold : ℝ) :
    kaufmanRobertsBlockingProb ρ b threshold =
      ∑' j : ℕ, if threshold < (j : ℝ) then kaufmanRobertsProb ρ b j else 0 :=
  rfl

/-- Evaluation of `ProbabilityTheory.kaufmanRobertsBlockingProb`. -/
theorem kaufmanRobertsBlockingProb_apply (ρ : ι → ℝ) (b : ι → ℕ) (threshold : ℝ) :
    kaufmanRobertsBlockingProb ρ b threshold =
      ∑' j : ℕ, if threshold < (j : ℝ) then kaufmanRobertsProb ρ b j else 0 :=
  rfl

/-- Nonnegativity of `ProbabilityTheory.kaufmanRobertsBlockingProb` for nonnegative traffic
intensities. -/
theorem kaufmanRobertsBlockingProb_nonneg {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (b : ι → ℕ) (threshold : ℝ) :
    0 ≤ kaufmanRobertsBlockingProb ρ b threshold :=
  tsum_nonneg fun j ↦ by split_ifs; exacts [kaufmanRobertsProb_nonneg hρ b j, le_rfl]

/-- Antitonicity of `ProbabilityTheory.kaufmanRobertsBlockingProb` in the blocking threshold:
$B(\theta_2) \le B(\theta_1)$ whenever $\theta_1 \le \theta_2$. -/
theorem kaufmanRobertsBlockingProb_anti_threshold {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    kaufmanRobertsBlockingProb ρ b t₂ ≤ kaufmanRobertsBlockingProb ρ b t₁ := by
  have hsum : Summable (kaufmanRobertsProb ρ b) := (hasSum_kaufmanRobertsProb hρ hb).summable
  have hsum_t (t : ℝ) :
      Summable fun j : ℕ ↦ if t < (j : ℝ) then kaufmanRobertsProb ρ b j else 0 :=
    Summable.of_nonneg_of_le
      (fun j ↦ by split_ifs; exacts [kaufmanRobertsProb_nonneg hρ b j, le_rfl])
      (fun j ↦ by split_ifs; exacts [le_rfl, kaufmanRobertsProb_nonneg hρ b j])
      hsum
  refine (hsum_t t₂).tsum_le_tsum (fun j ↦ ?_) (hsum_t t₁)
  split_ifs with h₂ h₁
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt ht h₂) h₁
  · exact kaufmanRobertsProb_nonneg hρ b j
  · exact le_rfl

/-- Finite-capacity truncated blocking probability $B_C(\theta) = \sum_{j = 0}^C \mathbf{1}_{\{j >
\theta\}} \pi_C(j)$ at capacity $C \in \mathbb{N}$ and threshold `threshold : ℝ`. -/
@[expose]
def kaufmanRobertsTruncBlockingProb (ρ : ι → ℝ) (b : ι → ℕ) (cap : ℕ) (threshold : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (cap + 1),
    if threshold < (j : ℝ) then kaufmanRobertsTruncProb ρ b cap j else 0

/-- Unfolding of `ProbabilityTheory.kaufmanRobertsTruncBlockingProb`. -/
theorem kaufmanRobertsTruncBlockingProb_def (ρ : ι → ℝ) (b : ι → ℕ) (cap : ℕ) (threshold : ℝ) :
    kaufmanRobertsTruncBlockingProb ρ b cap threshold =
      ∑ j ∈ Finset.range (cap + 1),
        if threshold < (j : ℝ) then kaufmanRobertsTruncProb ρ b cap j else 0 :=
  rfl

/-- Evaluation of `ProbabilityTheory.kaufmanRobertsTruncBlockingProb`. -/
theorem kaufmanRobertsTruncBlockingProb_apply (ρ : ι → ℝ) (b : ι → ℕ) (cap : ℕ) (threshold : ℝ) :
    kaufmanRobertsTruncBlockingProb ρ b cap threshold =
      ∑ j ∈ Finset.range (cap + 1),
        if threshold < (j : ℝ) then kaufmanRobertsTruncProb ρ b cap j else 0 :=
  rfl

/-- Nonnegativity of `ProbabilityTheory.kaufmanRobertsTruncBlockingProb` for nonnegative traffic
intensities. -/
theorem kaufmanRobertsTruncBlockingProb_nonneg {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (b : ι → ℕ) (cap : ℕ) (threshold : ℝ) :
    0 ≤ kaufmanRobertsTruncBlockingProb ρ b cap threshold :=
  Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    exacts [kaufmanRobertsTruncProb_nonneg hρ b cap j, le_rfl]

/-- Antitonicity of `ProbabilityTheory.kaufmanRobertsTruncBlockingProb` in the blocking threshold:
$B_C(\theta_2) \le B_C(\theta_1)$ whenever $\theta_1 \le \theta_2$. -/
theorem kaufmanRobertsTruncBlockingProb_anti_threshold {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (b : ι → ℕ) (cap : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    kaufmanRobertsTruncBlockingProb ρ b cap t₂ ≤ kaufmanRobertsTruncBlockingProb ρ b cap t₁ := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₂ h₁
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt ht h₂) h₁
  · exact kaufmanRobertsTruncProb_nonneg hρ b cap j
  · exact le_rfl

/-- Vanishing of `ProbabilityTheory.kaufmanRobertsTruncBlockingProb` whenever the threshold is at
least the system capacity ($C \le \theta$). -/
theorem kaufmanRobertsTruncBlockingProb_eq_zero_of_le (ρ : ι → ℝ) (b : ι → ℕ) (cap : ℕ)
    {threshold : ℝ} (ht : (cap : ℝ) ≤ threshold) :
    kaufmanRobertsTruncBlockingProb ρ b cap threshold = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ cap := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj_real : (j : ℝ) ≤ threshold := le_trans (Nat.cast_le.mpr hjle) ht
  simp [not_lt.mpr hj_real]

/-- Convergence of the truncated blocking probabilities $B_C(\theta)$ to the infinite-capacity
blocking probability $B(\theta)$ as capacity $C \to \infty$. -/
theorem tendsto_kaufmanRobertsTruncBlockingProb_atTop {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) (threshold : ℝ) :
    Tendsto (fun cap : ℕ ↦ kaufmanRobertsTruncBlockingProb ρ b cap threshold) atTop
      (nhds (kaufmanRobertsBlockingProb ρ b threshold)) := by
  let g : ℕ → ℝ := fun j ↦ if threshold < (j : ℝ) then kaufmanRobertsWeight ρ b j else 0
  have hsum_w : HasSum (kaufmanRobertsWeight ρ b) (Real.exp (∑ i : ι, ρ i)) :=
    hasSum_kaufmanRobertsWeight hρ hb
  have hsum_g : Summable g :=
    Summable.of_nonneg_of_le
      (fun j ↦ by simp only [g]; split_ifs; exacts [kaufmanRobertsWeight_nonneg hρ b j, le_rfl])
      (fun j ↦ by simp only [g]; split_ifs; exacts [le_rfl, kaufmanRobertsWeight_nonneg hρ b j])
      hsum_w.summable
  have ht_num : Tendsto (fun cap : ℕ ↦ ∑ j ∈ Finset.range (cap + 1), g j) atTop
      (nhds (∑' j : ℕ, g j)) :=
    hsum_g.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht_den :
      Tendsto (fun cap : ℕ ↦ ∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m) atTop
        (nhds (Real.exp (∑ i : ι, ρ i))) :=
    hsum_w.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hquot :
      (fun cap : ℕ ↦ kaufmanRobertsTruncBlockingProb ρ b cap threshold) =
        fun cap : ℕ ↦
          (∑ j ∈ Finset.range (cap + 1), g j) /
            ∑ m ∈ Finset.range (cap + 1), kaufmanRobertsWeight ρ b m := by
    ext cap
    rw [kaufmanRobertsTruncBlockingProb_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ cap := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [g, kaufmanRobertsTruncProb_apply, hjle, ite_div]
  have hlim : (∑' j : ℕ, g j) / Real.exp (∑ i : ι, ρ i) =
      kaufmanRobertsBlockingProb ρ b threshold := by
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm, ← tsum_mul_left, kaufmanRobertsBlockingProb_apply]
    refine tsum_congr fun j ↦ ?_
    simp [g, kaufmanRobertsProb_apply, mul_ite]
  rw [hquot, ← hlim]
  exact ht_num.div ht_den (Real.exp_ne_zero _)

end BlockingProbabilities

section Specializations

/-- Single-class specialization ($\iota = \mathrm{Unit}$, $b(*) = 1$, $\rho(*) = a$): the
unnormalized Kaufman–Roberts weights reduce to the Poisson powers $a^j / j!$. -/
theorem kaufmanRobertsWeight_unit_one (a : ℝ) (j : ℕ) :
    kaufmanRobertsWeight (fun _ : Unit ↦ a) (fun _ : Unit ↦ 1) j =
      a ^ j / (Nat.factorial j : ℝ) := by
  induction j with
  | zero =>
    simp
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [kaufmanRobertsWeight_succ]
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, mul_one,
      Nat.lt_add_one, Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true,
      and_self, ↓reduceIte, Nat.add_sub_cancel, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    field_simp [hk]

/-- Single-class specialization ($\iota = \mathrm{Unit}$, $b(*) = 1$, $\rho(*) = a$): the
stationary occupancy probabilities reduce to the classical Poisson probabilities
$e^{-a} a^j / j!$. -/
theorem kaufmanRobertsProb_unit_one (a : ℝ) (j : ℕ) :
    kaufmanRobertsProb (fun _ : Unit ↦ a) (fun _ : Unit ↦ 1) j =
      Real.exp (-a) * a ^ j / (Nat.factorial j : ℝ) := by
  simp [kaufmanRobertsProb_apply, kaufmanRobertsWeight_unit_one, mul_div_assoc]

/-- Sharpness witness for positive resource requirements $b_i \ge 1$: when $\iota = \mathrm{Unit}$,
$\rho(*) = 1$, and $b(*) = 0$, the weights vanish at all $j \ge 1$ and sum to $1 \ne e^1$. -/
theorem not_tsum_kaufmanRobertsWeight_eq_exp_of_zero_bandwidth :
    (∑' j : ℕ, kaufmanRobertsWeight (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ 0) j) ≠
      Real.exp (∑ _ : Unit, (1 : ℝ)) := by
  have hvanish (j : ℕ) :
      kaufmanRobertsWeight (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ 0) (j + 1) = 0 := by
    rw [kaufmanRobertsWeight_succ]
    simp
  have htsum :
      (∑' j : ℕ, kaufmanRobertsWeight (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ 0) j) = 1 := by
    refine (tsum_eq_single 0 fun j hj ↦ ?_).trans (kaufmanRobertsWeight_zero _ _)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact hvanish m
  rw [htsum]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  linarith [Real.add_one_le_exp (1 : ℝ)]

end Specializations

end KaufmanRobertsRecursion

end ProbabilityTheory
