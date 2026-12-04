module

public import PaperLib.Probability.Combinatorics.Birthday.Occupancy
public import PaperLib.Probability.Exchangeability.KingmanSimplex
public import Mathlib.Probability.ProductMeasure

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.Probability.UniformSampling

/-!
# I.I.D. Distinct-Value Occupancy and Pitman's Bounds on the Kingman Simplex

This module defines `PaperLib.ProbabilityTheory.distinctValueCount` without `[DecidableEq α]`,
proves exact i.i.d. occupancy formulas under `Measure.pi` and `Measure.infinitePi` via
`PaperLib.MeasureTheory.atomWeightSeq` and `PaperLib.ProbabilityTheory.qNTwoSeq`, proves
finite-truncation convergence `PaperLib.ProbabilityTheory.tendsto_qNTwoFinite`, Pitman's `3 / 4`
bound at $n = 3$, and the discrete uniform Stirling-falling-factorial occupancy law.

## Main definitions

* `PaperLib.ProbabilityTheory.distinctValueCount`: number of distinct values attained by a finite
  sample `Fin n → α`, defined without `[DecidableEq α]`.
* `PaperLib.ProbabilityTheory.qNTwoSeq`: exact infinite-series functional for the two-cluster
  occupancy probability $\mathbb{P}(K_n = 2)$ on the Kingman simplex.
* `PaperLib.ProbabilityTheory.qNTwoFinite`: finite-support truncation of the two-cluster occupancy
  probability functional.

## Main results

* `PaperLib.ProbabilityTheory.distinctValueCount_eq_distinctCount`,
  `PaperLib.ProbabilityTheory.distinctValueCount_le`,
  `PaperLib.ProbabilityTheory.one_le_distinctValueCount`,
  `PaperLib.ProbabilityTheory.distinctValueCount_eq_one_iff`,
  `PaperLib.ProbabilityTheory.distinctValueCount_eq_self_iff`,
  `PaperLib.ProbabilityTheory.measurable_distinctValueCount`: basic properties and measurability
  of the distinct-value occupancy count.
* `PaperLib.ProbabilityTheory.tendsto_qNTwoFinite`,
  `PaperLib.ProbabilityTheory.qNTwoSeq_three`,
  `PaperLib.ProbabilityTheory.qNTwoSeq_three_le_three_fourths`: finite-truncation convergence and
  Pitman's sharp `3 / 4` bound at $n = 3$.
* `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_pi_eq_one`,
  `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_pi_eq_two`,
  `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_pi_eq_three_one`,
  `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_pi_eq_three_two`,
  `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_pi_eq_three_three`,
  `PaperLib.ProbabilityTheory.map_restrict_fin_infinitePi`,
  `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_infinitePi_eq`,
  `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_infinitePi_eq_two`,
  `PaperLib.ProbabilityTheory.measureReal_distinctValueCount_pi_uniformOn`: exact i.i.d. occupancy
  laws under finite and infinite product measures and discrete uniform sampling.

## References

* A. V. Gnedin, B. Hansen, and J. Pitman, *Notes on the occupancy problem with infinitely many
  boxes: general asymptotics and power laws*, Probab. Surv. **4** (2007), 146--171,
  DOI: `10.1214/07-ps092`.
* J. Pitman, *Exchangeable and partially exchangeable random partitions*, Probab. Theory Related
  Fields **102** (1995), 145--158, DOI: `10.1007/bf01213386`.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics **1875**,
  Springer, Berlin, 2006, DOI: `10.1007/b11601500`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, Cham, 2021, DOI: `10.1007/978-3-030-61871-1`.
-/

public section

open _root_.MeasureTheory _root_.ProbabilityTheory PaperLib.MeasureTheory Filter Function Set
open scoped BigOperators ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Distinct-value occupancy count -/

/-- Number of distinct values attained by $x : \mathrm{Fin}\,n \to \alpha$. -/
noncomputable def distinctValueCount {α : Type*} (n : ℕ) (x : Fin n → α) : ℕ := (Set.range x).ncard

/-- Unfolding formula for `PaperLib.ProbabilityTheory.distinctValueCount`. -/
lemma distinctValueCount_def {α : Type*} (n : ℕ) (x : Fin n → α) :
    distinctValueCount n x = (Set.range x).ncard := by rfl

/-- An empty sample ($n = 0$) has $0$ distinct values. -/
@[simp, grind =] lemma distinctValueCount_zero {α : Type*} (x : Fin 0 → α) :
    distinctValueCount 0 x = 0 := by simp [distinctValueCount]

/-- A constant sample on `Fin n` ($[NeZero n]$) has $1$ distinct value. -/
@[simp] lemma distinctValueCount_const {α : Type*} {n : ℕ} [NeZero n] (a : α) :
    distinctValueCount n (fun _ ↦ a) = 1 := by
  rw [distinctValueCount_def, Set.range_const, Set.ncard_singleton]

/-- A constant sample on `Fin n` with $0 < n$ has $1$ distinct value. -/
lemma distinctValueCount_const_of_pos {α : Type*} {n : ℕ} (hn : 0 < n) (a : α) :
    distinctValueCount n (fun _ ↦ a) = 1 := by
  have : NeZero n := ⟨hn.ne'⟩; exact distinctValueCount_const a

/-- Bridge to `PaperLib.ProbabilityTheory.distinctCount` when `[DecidableEq α]` is available. -/
theorem distinctValueCount_eq_distinctCount {α : Type*} [DecidableEq α] (n : ℕ) (x : Fin n → α) :
    distinctValueCount n x = distinctCount x := (distinctCount_eq_ncard_range x).symm

/-- The number of distinct values in $x : \mathrm{Fin}\,n \to \alpha$ is at most $n$. -/
theorem distinctValueCount_le {α : Type*} (n : ℕ) (x : Fin n → α) : distinctValueCount n x ≤ n := by
  classical
  simpa [distinctValueCount_eq_distinctCount] using distinctCount_le_card_domain x

/-- For $0 < n$, every sample attains at least $1$ distinct value. -/
theorem one_le_distinctValueCount {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α) :
    1 ≤ distinctValueCount n x := by
  classical
  rw [distinctValueCount_eq_distinctCount, distinctCount_def, Nat.one_le_iff_ne_zero,
    Finset.card_ne_zero]
  exact ⟨x ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Characterization of `distinctValueCount n x = 1` for $0 < n$: $x$ is constant. -/
theorem distinctValueCount_eq_one_iff {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α) :
    distinctValueCount n x = 1 ↔ ∃ a : α, ∀ i : Fin n, x i = a := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [distinctValueCount_def, Set.ncard_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun i ↦ Set.mem_singleton_iff.mp (ha ▸ Set.mem_range_self i)⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, Set.ext fun y ↦ ?_⟩⟩
  simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨i, rfl⟩; exact ha i, fun hy ↦ ⟨⟨0, hn⟩, hy ▸ ha ⟨0, hn⟩⟩⟩

/-- Characterization of `distinctValueCount n x = n`: $x$ is injective. -/
theorem distinctValueCount_eq_self_iff {α : Type*} (n : ℕ) (x : Fin n → α) :
    distinctValueCount n x = n ↔ Function.Injective x := by
  classical
  simpa [distinctValueCount_eq_distinctCount] using distinctCount_eq_card_domain_iff x

private lemma fin_distinctValueCount_eq_sum_firstOccurrence {α : Type*} (n : ℕ) (x : Fin n → α) :
    distinctValueCount n x =
      ∑ i : Fin n, Set.indicator {y : Fin n → α | ∀ j : Fin n, j < i → y j ≠ y i}
        (fun _ ↦ 1) x := by
  classical
  let F : Finset (Fin n) := Finset.univ.filter fun i ↦ ∀ j : Fin n, j < i → x j ≠ x i
  have hsum : ∑ i : Fin n, Set.indicator {y : Fin n → α | ∀ j : Fin n, j < i → y j ≠ y i}
      (fun _ ↦ 1) x = F.card := by
    rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : ∀ j : Fin n, j < i → x j ≠ x i <;> simp [Set.indicator, hi]
  rw [hsum, distinctValueCount_eq_distinctCount, distinctCount_def]; symm
  refine Finset.card_bij (fun i _ ↦ x i)
    (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      rw [Finset.mem_filter] at hi₁ hi₂; rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact absurd heq (hi₂.2 i₁ hlt)
      · rfl
      · exact absurd heq.symm (hi₁.2 i₂ hgt)) (fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i₀, _, rfl⟩
      let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x j = x i₀
      have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let i := S.min' hS; have hiS := Finset.min'_mem S hS
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj hEq ↦ not_le_of_gt hj
        (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hEq.trans (Finset.mem_filter.mp hiS).2⟩))⟩, (Finset.mem_filter.mp hiS).2⟩)

/-- Under `[MeasurableSpace α] [MeasurableEq α]`, `distinctValueCount n` is measurable. -/
theorem measurable_distinctValueCount {α : Type*} [MeasurableSpace α] [MeasurableEq α] (n : ℕ) :
    Measurable (distinctValueCount n : (Fin n → α) → ℕ) := by
  have heq : (distinctValueCount n : (Fin n → α) → ℕ) = fun x ↦ ∑ i : Fin n,
      Set.indicator {y : Fin n → α | ∀ j : Fin n, j < i → y j ≠ y i} (fun _ ↦ 1) x :=
    funext (fin_distinctValueCount_eq_sum_firstOccurrence n)
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.indicator measurable_const ?_
  have hset : {y : Fin n → α | ∀ j : Fin n, j < i → y j ≠ y i} =
      ⋂ j : Fin n, ⋂ (_ : j < i), {y : Fin n → α | y j = y i}ᶜ := by ext y; simp
  rw [hset]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).compl

/-! ### Exact i.i.d. occupancy formulas -/

/-- Exact i.i.d. probability $\mathbb{P}(K_n = 2)$ as an infinite series functional. -/
noncomputable def qNTwoSeq (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑' i : ℕ, ∑' j : ℕ, if i < j then (p i + p j) ^ n - p i ^ n - p j ^ n else 0) +
    ∑' i : ℕ, (n : ℝ) * p i ^ (n - 1) * (1 - ∑' j : ℕ, p j)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.qNTwoSeq`. -/
lemma qNTwoSeq_def (p : ℕ → ℝ) (n : ℕ) : qNTwoSeq p n =
    (∑' i : ℕ, ∑' j : ℕ, if i < j then (p i + p j) ^ n - p i ^ n - p j ^ n else 0) +
      ∑' i : ℕ, (n : ℝ) * p i ^ (n - 1) * (1 - ∑' j : ℕ, p j) := by rfl

/-- Finite-support formula for $\mathbb{P}(K_n = 2)$ on an $m$-tuple of weights. -/
def qNTwoFinite {m : ℕ} (v : Fin m → ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, if i < j then (v i + v j) ^ n - v i ^ n - v j ^ n else 0) +
    ∑ i : Fin m, (n : ℝ) * v i ^ (n - 1) * (1 - ∑ j : Fin m, v j)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.qNTwoFinite`. -/
lemma qNTwoFinite_def {m : ℕ} (v : Fin m → ℝ) (n : ℕ) : qNTwoFinite v n =
    (∑ i : Fin m, ∑ j : Fin m, if i < j then (v i + v j) ^ n - v i ^ n - v j ^ n else 0) +
      ∑ i : Fin m, (n : ℝ) * v i ^ (n - 1) * (1 - ∑ j : Fin m, v j) := by rfl

private lemma binomial_sub_pows_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ (a + b) ^ n - a ^ n - b ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk _ =>
    have ha_le := pow_le_pow_left₀ ha (by linarith : a ≤ a + b) k
    have hb_le := pow_le_pow_left₀ hb (by linarith : b ≤ a + b) k
    rw [show (a + b) ^ (k + 1) - a ^ (k + 1) - b ^ (k + 1) =
      a * ((a + b) ^ k - a ^ k) + b * ((a + b) ^ k - b ^ k) by ring]
    exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr ha_le)) (mul_nonneg hb (sub_nonneg.mpr hb_le))

private lemma binomial_sub_pows_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) : (a + b) ^ n - a ^ n - b ^ n ≤ (n : ℝ) * (a * b) := by
  induction n, hn using Nat.le_induction with
  | base => rw [show (a + b) ^ 2 - a ^ 2 - b ^ 2 = 2 * (a * b) by ring]; norm_num
  | succ k hk ih =>
    have h1 : (a + b) ^ (k + 1) - a ^ (k + 1) - b ^ (k + 1) =
        (a + b) * ((a + b) ^ k - a ^ k - b ^ k) + a * b ^ k + b * a ^ k := by ring
    have hm1 := mul_le_mul hab ih (binomial_sub_pows_nonneg ha hb (by omega)) zero_le_one
    have hak : a ^ k ≤ a ^ 2 := pow_le_pow_of_le_one ha (by linarith) hk
    have hbk : b ^ k ≤ b ^ 2 := pow_le_pow_of_le_one hb (by linarith) hk
    have hm2 := add_le_add (mul_le_mul_of_nonneg_left hbk ha) (mul_le_mul_of_nonneg_left hak hb)
    have hm3 : a * b ^ 2 + b * a ^ 2 ≤ a * b := by
      rw [show a * b ^ 2 + b * a ^ 2 = (a * b) * (a + b) by ring]
      exact (mul_le_mul_of_nonneg_left hab (mul_nonneg ha hb)).trans_eq (mul_one _)
    push_cast; linarith

private lemma summable_prod_mul_of_nonneg {f g : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j)
    (hf : Summable f) (hg : Summable g) : Summable fun ij : ℕ × ℕ ↦ f ij.1 * g ij.2 := by
  refine (summable_prod_of_nonneg fun ij ↦ mul_nonneg (hf0 ij.1) (hg0 ij.2)).mpr
    ⟨fun i ↦ hg.const_smul (f i), ?_⟩
  simp_rw [tsum_mul_left]; exact hf.mul_right (∑' j, g j)

private lemma summable_pair_qNTwo {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) {n : ℕ} (hn : 2 ≤ n) :
    Summable fun ij : ℕ × ℕ ↦
      if ij.1 < ij.2 then (p ij.1 + p ij.2) ^ n - p ij.1 ^ n - p ij.2 ^ n else 0 := by
  rw [mem_kingmanSimplex_iff] at hp
  have hprod_sum : Summable fun ij : ℕ × ℕ ↦ (n : ℝ) * (p ij.1 * p ij.2) :=
    (summable_prod_mul_of_nonneg hp.isSubProbWeightSeq.nonneg hp.isSubProbWeightSeq.nonneg
      hp.isSubProbWeightSeq.summable hp.isSubProbWeightSeq.summable).mul_left (n : ℝ)
  refine Summable.of_nonneg_of_le (fun ij ↦ ?_) (fun ij ↦ ?_) hprod_sum
  · split_ifs
    · exact binomial_sub_pows_nonneg (hp.isSubProbWeightSeq.nonneg _)
        (hp.isSubProbWeightSeq.nonneg _) (by omega)
    · exact le_rfl
  · split_ifs with hlt
    · have hadd_le : p ij.1 + p ij.2 ≤ 1 := by
        rw [← Finset.sum_pair hlt.ne]
        exact (hp.isSubProbWeightSeq.summable.sum_le_tsum _ fun k _ ↦
          hp.isSubProbWeightSeq.nonneg k).trans hp.isSubProbWeightSeq.tsum_le_one
      exact binomial_sub_pows_le_mul (hp.isSubProbWeightSeq.nonneg _)
        (hp.isSubProbWeightSeq.nonneg _) hadd_le hn
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp.isSubProbWeightSeq.nonneg _)
        (hp.isSubProbWeightSeq.nonneg _))

/-- Finite-truncation convergence of `qNTwoFinite` to `qNTwoSeq` for $p \in \nabla_\infty$,
$n \ge 3$. -/
theorem tendsto_qNTwoFinite {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun m : ℕ ↦ qNTwoFinite (fun i : Fin m ↦ p i) n) atTop (𝓝 (qNTwoSeq p n)) := by
  let f : ℕ × ℕ → ℝ := fun ij ↦
    if ij.1 < ij.2 then (p ij.1 + p ij.2) ^ n - p ij.1 ^ n - p ij.2 ^ n else 0
  have hsum_f : Summable f := summable_pair_qNTwo hp (by omega)
  have htend1 : Tendsto (fun m : ℕ ↦ ∑ i : Fin m, ∑ j : Fin m, f (i.1, j.1))
      atTop (𝓝 (∑' i : ℕ, ∑' j : ℕ, f (i, j))) := by
    rw [← hsum_f.tsum_prod, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hsum_f.hasSum ε hε
    refine ⟨s.sup (fun ij : ℕ × ℕ ↦ max ij.1 ij.2) + 1, fun m hm ↦ ?_⟩
    have hsub : s ⊆ Finset.range m ×ˢ Finset.range m := fun ij hij ↦ by
      have hle := Finset.le_sup (f := fun xy : ℕ × ℕ ↦ max xy.1 xy.2) hij
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have heq : (∑ i : Fin m, ∑ j : Fin m, f (i.1, j.1)) =
        ∑ ij ∈ Finset.range m ×ˢ Finset.range m, f ij := by
      rw [Finset.sum_product, Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin m, f (i, j.1))]
      exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦ f (i, j)) m
    rw [heq]; exact hs _ hsub
  have hsum_pow := (summable_pow_of_mem_kingmanSimplex hp (by omega : 1 ≤ n - 1)).mul_left (n : ℝ)
  have htend2_left : Tendsto (fun m : ℕ ↦ ∑ i : Fin m, (n : ℝ) * p i ^ (n - 1))
      atTop (𝓝 (∑' i : ℕ, (n : ℝ) * p i ^ (n - 1))) := by
    simp_rw [Fin.sum_univ_eq_sum_range (fun i ↦ (n : ℝ) * p i ^ (n - 1))]
    exact hsum_pow.hasSum.tendsto_sum_nat
  have htend2_right : Tendsto (fun m : ℕ ↦ 1 - ∑ j : Fin m, p j) atTop (𝓝 (1 - ∑' j : ℕ, p j)) := by
    simp_rw [Fin.sum_univ_eq_sum_range p]
    exact tendsto_const_nhds.sub
      (mem_kingmanSimplex_iff.mp hp).isSubProbWeightSeq.summable.hasSum.tendsto_sum_nat
  have hrew2 : (∑' i : ℕ, ∑' j : ℕ, f (i, j)) +
      (∑' i : ℕ, (n : ℝ) * p i ^ (n - 1)) * (1 - ∑' j : ℕ, p j) = qNTwoSeq p n := by
    rw [qNTwoSeq_def, ← tsum_mul_right]
  rw [← hrew2]; refine (htend1.add (htend2_left.mul htend2_right)).congr fun m ↦ ?_
  rw [qNTwoFinite_def, Finset.sum_mul]; rfl

/-- Simplification of `qNTwoSeq p 3` for $p \in \nabla_\infty$:
$q_{3,2}(p) = \sum_{i=0}^\infty 3 p_i^2 (1 - p_i)$. -/
theorem qNTwoSeq_three {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) :
    qNTwoSeq p 3 = ∑' i : ℕ, 3 * p i ^ 2 * (1 - p i) := by
  have hp_mem := hp; rw [mem_kingmanSimplex_iff] at hp
  have hnn (i j : ℕ) : 0 ≤ 3 * p i ^ 2 * p j :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hp.isSubProbWeightSeq.nonneg j)
  have hs_sq : Summable fun i : ℕ ↦ 3 * p i ^ 2 :=
    (summable_pow_of_mem_kingmanSimplex hp_mem (by omega)).mul_left 3
  have hs_sq_mul := summable_prod_mul_of_nonneg (fun i ↦ mul_nonneg (by norm_num) (sq_nonneg _))
    hp.isSubProbWeightSeq.nonneg hs_sq hp.isSubProbWeightSeq.summable
  have hlt_sum : Summable fun ij : ℕ × ℕ ↦ if ij.1 < ij.2 then 3 * p ij.1 ^ 2 * p ij.2 else 0 :=
    Summable.of_nonneg_of_le (fun ij ↦ by split_ifs <;> [exact hnn _ _; exact le_rfl])
      (fun ij ↦ by split_ifs <;> [exact le_rfl; exact hnn _ _]) hs_sq_mul
  have hgt_sum : Summable fun ij : ℕ × ℕ ↦ if ij.2 < ij.1 then 3 * p ij.1 ^ 2 * p ij.2 else 0 :=
    Summable.of_nonneg_of_le (fun ij ↦ by split_ifs <;> [exact hnn _ _; exact le_rfl])
      (fun ij ↦ by split_ifs <;> [exact le_rfl; exact hnn _ _]) hs_sq_mul
  have hswap_sum : Summable fun ij : ℕ × ℕ ↦ if ij.1 < ij.2 then 3 * p ij.1 * p ij.2 ^ 2 else 0 :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hgt_sum).congr fun ij ↦ by
      dsimp; split_ifs <;> [ring; rfl]
  have hts1 : (∑' i : ℕ, ∑' j : ℕ, if i < j then (p i + p j) ^ 3 - p i ^ 3 - p j ^ 3 else 0) =
      (∑' i : ℕ, ∑' j : ℕ, if i < j then 3 * p i ^ 2 * p j else 0) +
        (∑' i : ℕ, ∑' j : ℕ, if i < j then 3 * p i * p j ^ 2 else 0) := by
    have hsplit : (fun ij : ℕ × ℕ ↦ if ij.1 < ij.2 then (p ij.1 + p ij.2) ^ 3 - p ij.1 ^ 3 -
        p ij.2 ^ 3 else 0) = fun ij ↦ (if ij.1 < ij.2 then 3 * p ij.1 ^ 2 * p ij.2 else 0) +
          (if ij.1 < ij.2 then 3 * p ij.1 * p ij.2 ^ 2 else 0) := by ext ij; split_ifs <;> ring
    rw [← (summable_pair_qNTwo hp_mem (by omega)).tsum_prod, hsplit, hlt_sum.tsum_add hswap_sum,
      hlt_sum.tsum_prod, hswap_sum.tsum_prod]
  have hts2 : (∑' i : ℕ, ∑' j : ℕ, if i < j then 3 * p i * p j ^ 2 else 0) =
      ∑' i : ℕ, ∑' j : ℕ, if j < i then 3 * p i ^ 2 * p j else 0 := by
    rw [← hswap_sum.tsum_prod, ← hgt_sum.tsum_prod]
    let g : ℕ × ℕ → ℝ := fun ij ↦ if ij.1 < ij.2 then 3 * p ij.2 ^ 2 * p ij.1 else 0
    rw [tsum_congr (f := fun ij : ℕ × ℕ ↦ if ij.1 < ij.2 then 3 * p ij.1 * p ij.2 ^ 2 else 0)
      (g := g) (fun ij ↦ by dsimp only [g]; split_ifs <;> [ring; rfl])]
    exact ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
  have hcombine :
      (∑' i : ℕ, ∑' j : ℕ, if i < j then 3 * p i ^ 2 * p j else 0) +
        (∑' i : ℕ, ∑' j : ℕ, if j < i then 3 * p i ^ 2 * p j else 0) =
      ∑' i : ℕ, ∑' j : ℕ, if i ≠ j then 3 * p i ^ 2 * p j else 0 := by
    rw [← hlt_sum.tsum_prod, ← hgt_sum.tsum_prod, ← hlt_sum.tsum_add hgt_sum,
      (hlt_sum.add hgt_sum).tsum_prod]
    refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, hlt.ne, not_lt_of_gt hlt]
    · simp
    · simp [hgt, hgt.ne', not_lt_of_gt hgt]
  have hinner (i : ℕ) : (∑' j : ℕ, if i ≠ j then 3 * p i ^ 2 * p j else 0) =
      3 * p i ^ 2 * (∑' j : ℕ, p j) - 3 * p i ^ 3 := by
    have h1 : (fun j : ℕ ↦ if i ≠ j then 3 * p i ^ 2 * p j else 0) =
        fun j : ℕ ↦ 3 * p i ^ 2 * p j - (if j = i then 3 * p i ^ 2 * p i else 0) := by
      ext j; by_cases hji : j = i <;> simp [hji, Ne.symm]
    rw [h1, (hp.isSubProbWeightSeq.summable.mul_left (3 * p i ^ 2)).tsum_sub
      (hasSum_ite_eq i (3 * p i ^ 2 * p i)).summable, tsum_ite_eq, tsum_mul_left]; ring
  have hs_term1 := (hs_sq.mul_right (∑' j : ℕ, p j)).sub
    ((summable_pow_of_mem_kingmanSimplex hp_mem (k := 3) (by omega)).mul_left 3)
  have hs_term2 := hs_sq.mul_right (1 - ∑' j : ℕ, p j)
  have hrew_n3 : (∑' i : ℕ, ((3 : ℕ) : ℝ) * p i ^ (3 - 1) * (1 - ∑' j : ℕ, p j)) =
      ∑' i : ℕ, (3 : ℝ) * p i ^ 2 * (1 - ∑' j : ℕ, p j) := by norm_num
  rw [qNTwoSeq_def, hts1, hts2, hcombine]; simp_rw [hinner]
  rw [hrew_n3, ← hs_term1.tsum_add hs_term2]; exact tsum_congr fun i ↦ by ring

/-- Pitman's sharp upper bound at $n = 3$: for every $p \in \nabla_\infty$,
$q_{3,2}(p) \le 3 / 4$. -/
theorem qNTwoSeq_three_le_three_fourths {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) :
    qNTwoSeq p 3 ≤ 3 / 4 := by
  rw [qNTwoSeq_three hp]; rw [mem_kingmanSimplex_iff] at hp
  have hs2 := hp.isSubProbWeightSeq.summable.mul_left (3 / 4 : ℝ)
  have hs1 : Summable fun i : ℕ ↦ 3 * p i ^ 2 * (1 - p i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sub_nonneg.mpr (hp.isSubProbWeightSeq.le_one i))) (fun i ↦ by
        nlinarith [sq_nonneg (p i - 1 / 2), hp.isSubProbWeightSeq.nonneg i]) hs2
  calc ∑' i : ℕ, 3 * p i ^ 2 * (1 - p i)
      ≤ ∑' i : ℕ, (3 / 4 : ℝ) * p i := hs1.tsum_le_tsum (fun i ↦ by
        nlinarith [sq_nonneg (p i - 1 / 2), hp.isSubProbWeightSeq.nonneg i]) hs2
    _ = (3 / 4 : ℝ) * ∑' i : ℕ, p i := tsum_mul_left
    _ ≤ (3 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hp.isSubProbWeightSeq.tsum_le_one (by norm_num)
    _ = 3 / 4 := mul_one _

private lemma measure_pi_eq_pair_eq_prod {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n ↦ ν).map (fun x ↦ (x i, x j)) = ν.prod ν := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  have hpre : (fun x : Fin n → α ↦ (x i, x j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun k ↦ if k = i then s else if k = j then t else Set.univ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    refine ⟨fun ⟨hsi, hti⟩ k ↦ ?_, fun hk ↦ ⟨by simpa using hk i, by simpa [hij.symm] using hk j⟩⟩
    split_ifs with h1 h2; exacts [h1 ▸ hsi, h2 ▸ hti, trivial]
  rw [hpre, Measure.pi_pi]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  simp only [ite_true, hij.symm, ite_false]
  rw [Finset.prod_eq_one (fun k hk ↦ by
    simp [(Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1, (Finset.mem_erase.mp hk).1]),
    mul_one]

private lemma measure_pi_diffuse_collision_eq_zero {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ ν)
        {x : Fin n → α | ∃ i j : Fin n, i ≠ j ∧ x i ∉ measureAtoms ν ∧ x i = x j} = 0 := by
  let E : Fin n × Fin n → Set (Fin n → α) := fun ij ↦
    if ij.1 ≠ ij.2 then {x | x ij.1 ∉ measureAtoms ν ∧ x ij.1 = x ij.2} else ∅
  have hsub : {x : Fin n → α | ∃ i j : Fin n, i ≠ j ∧ x i ∉ measureAtoms ν ∧ x i = x j} ⊆
      ⋃ ij : Fin n × Fin n, E ij := by
    rintro x ⟨i, j, hij, hD, heq⟩; refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
    simp only [E, hij, ne_eq, not_false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]; exact ⟨hD, heq⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨i, j⟩ ↦ ?_)
  by_cases hij : i = j; · simp [E, hij]
  simp only [E, hij, ne_eq, not_false_eq_true, ↓reduceIte]
  let S : Set (α × α) := {z | z.1 ∉ measureAtoms ν ∧ z.1 = z.2}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_measureAtoms ν).compl.preimage measurable_fst).inter measurableSet_diagonal
  rw [show {x : Fin n → α | x i ∉ measureAtoms ν ∧ x i = x j} =
      (fun x ↦ (x i, x j)) ⁻¹' S from rfl,
    ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hS_meas,
    measure_pi_eq_pair_eq_prod ν hij, Measure.prod_apply hS_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ measureAtoms ν
  · rw [show Prod.mk u ⁻¹' S = ∅ from Set.eq_empty_of_forall_notMem fun _ h ↦ h.1 hu]; simp
  · have hnu : ν {u} = 0 :=
      le_antisymm (not_lt.mp (by simpa [mem_measureAtoms_iff] using hu)) bot_le
    rw [show Prod.mk u ⁻¹' S = {u} from Set.ext fun _ ↦
        ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hu, h.symm⟩⟩, hnu]
    simp

/-- Exact i.i.d. probability $\mathbb{P}(K_n = 1) = \sum_{i=0}^\infty p_i^n$ for $n \ge 2$ under
the $n$-fold product measure $\nu^{\otimes n}$. -/
theorem measureReal_distinctValueCount_pi_eq_one {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ ν).real {x | distinctValueCount n x = 1} =
      ∑' i : ℕ, atomWeightSeq ν i ^ n := by
  let μ := Measure.pi fun _ : Fin n ↦ ν
  obtain ⟨φ, hφ⟩ := exists_equiv_measureAtoms_atomWeightSeq ν
  let p := atomWeightSeq ν; have hne : 0 < n := by omega
  let hi0 : Fin n := ⟨0, hne⟩; let hi1 : Fin n := ⟨1, by omega⟩
  have hi01 : hi0 ≠ hi1 := by simp [Fin.ext_iff, hi0, hi1]
  let atomConst (k : {k : ℕ | 0 < p k}) := Set.univ.pi fun _ : Fin n ↦ ({(φ k).1} : Set α)
  let diffConst : Set (Fin n → α) := {x | distinctValueCount n x = 1 ∧ x hi0 ∉ measureAtoms ν}
  have hdiff_null : μ diffConst = 0 := by
    refine measure_mono_null (fun x ⟨hx1, hxD⟩ ↦ ?_) (measure_pi_diffuse_collision_eq_zero ν n)
    obtain ⟨a, ha⟩ := (distinctValueCount_eq_one_iff hne x).mp hx1
    exact ⟨hi0, hi1, hi01, hxD, (ha hi0).trans (ha hi1).symm⟩
  have hunion : {x : Fin n → α | distinctValueCount n x = 1} =
      (⋃ k : {k : ℕ | 0 < p k}, atomConst k) ∪ diffConst := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, atomConst, Set.mem_univ_pi,
      Set.mem_singleton_iff, diffConst]
    refine ⟨fun hx1 ↦ ?_, by rintro (⟨k, hk⟩ | ⟨hx1, _⟩); exacts
      [(distinctValueCount_eq_one_iff hne x).mpr ⟨(φ k).1, hk⟩, hx1]⟩
    by_cases hxA : x hi0 ∈ measureAtoms ν
    · left; refine ⟨φ.symm ⟨x hi0, hxA⟩, fun i ↦ ?_⟩
      obtain ⟨a, ha⟩ := (distinctValueCount_eq_one_iff hne x).mp hx1
      simpa [(ha hi0).symm] using ha i
    · exact Or.inr ⟨hx1, hxA⟩
  have hdisj_sets : Pairwise (Disjoint on atomConst) := fun k₁ k₂ hne_k ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦
      hne_k (φ.injective (Subtype.ext ((h1 hi0 trivial).symm.trans (h2 hi0 trivial))))
  have hdisj_diff : Disjoint (⋃ k : {k : ℕ | 0 < p k}, atomConst k) diffConst :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases Set.mem_iUnion.mp h1 with ⟨k, hk⟩; exact h2.2 (by rw [hk hi0 trivial]; exact (φ k).2)
  have hreal_union : μ.real {x | distinctValueCount n x = 1} =
      μ.real (⋃ k : {k : ℕ | 0 < p k}, atomConst k) := by
    rw [hunion, measureReal_def, measure_union hdisj_diff ?_, hdiff_null, add_zero, measureReal_def]
    exact (measurable_distinctValueCount n (measurableSet_singleton 1)).inter
      ((measurableSet_measureAtoms ν).compl.preimage (measurable_pi_apply hi0))
  have hmeasure_k (k : {k : ℕ | 0 < p k}) : μ.real (atomConst k) = p k.1 ^ n := by
    have hμk : μ (atomConst k) = ν {(φ k).1} ^ n := by
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [measureReal_def, hμk, ENNReal.toReal_pow, ← measureReal_def, ← hφ k]
  rw [hreal_union, measureReal_def, measure_iUnion hdisj_sets fun k ↦
      MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _,
    ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top μ (atomConst k)]
  simp_rw [← measureReal_def, hmeasure_k]
  have hsub : Function.support (fun i : ℕ ↦ p i ^ n) ⊆ {k : ℕ | 0 < p k} := fun i hi ↦ by
    have h0 : p i ≠ 0 := fun hz ↦ (Function.mem_support.mp hi) (by simp [hz, hne.ne'])
    exact lt_of_le_of_ne ((isDecreasingWeightSeq_atomWeightSeq ν).isSubProbWeightSeq.nonneg i)
      h0.symm
  exact tsum_subtype_eq_of_support_subset hsub

private lemma exists_ne_two {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have hlt : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; exact ⟨c, hc.1, hc.2⟩

private lemma measureReal_pi_range_eq_pair {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n)
    {a b : α} (hab : a ≠ b) :
    MeasurableSet {x : Fin n → α | Set.range x = {a, b}} ∧
      (Measure.pi fun _ : Fin n ↦ ν).real {x | Set.range x = {a, b}} =
        (ν.real {a} + ν.real {b}) ^ n - ν.real {a} ^ n - ν.real {b} ^ n := by
  let μ := Measure.pi fun _ : Fin n ↦ ν
  let Sab := Set.univ.pi fun _ : Fin n ↦ ({a, b} : Set α)
  let Sa := Set.univ.pi fun _ : Fin n ↦ ({a} : Set α)
  let Sb := Set.univ.pi fun _ : Fin n ↦ ({b} : Set α)
  have hSab : MeasurableSet Sab :=
    MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton b).insert a
  have hSa : MeasurableSet Sa := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton a
  have hSb : MeasurableSet Sb := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton b
  have hpe : {x : Fin n → α | Set.range x = {a, b}} = Sab \ (Sa ∪ Sb) := by
    ext x; simp only [Sab, Sa, Sb, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, Set.mem_univ_pi,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨fun l ↦ show x l ∈ ({a, b} : Set α) from h ▸ Set.mem_range_self l, ?_⟩,
      fun ⟨hxab, hxnot⟩ ↦ ?_⟩
    · rintro (ha_all | hb_all)
      · obtain ⟨l, hl⟩ := show b ∈ Set.range x from h ▸ Set.mem_insert_of_mem a rfl
        exact hab ((ha_all l).symm.trans hl)
      · obtain ⟨l, hl⟩ := show a ∈ Set.range x from h ▸ Set.mem_insert a {b}
        exact hab ((hb_all l).symm.trans hl).symm
    · push Not at hxnot; obtain ⟨l₁, hl₁⟩ := hxnot.2; obtain ⟨l₂, hl₂⟩ := hxnot.1
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ hxab l, by rintro (rfl | rfl); exacts
        [⟨l₁, (hxab l₁).resolve_right hl₁⟩, ⟨l₂, (hxab l₂).resolve_left hl₂⟩]⟩
  have hsub : Sa ∪ Sb ⊆ Sab := fun x hx l _ ↦ hx.elim (fun h ↦ Or.inl (h l trivial))
    (fun h ↦ Or.inr (h l trivial))
  have hdisj : Disjoint Sa Sb := Set.disjoint_left.mpr fun x ha_x hb_x ↦
    hab ((ha_x ⟨0, hn⟩ trivial).symm.trans (hb_x ⟨0, hn⟩ trivial))
  have hνab : ν {a, b} = ν {a} + ν {b} := by
    rw [← Set.singleton_union,
      measure_union (disjoint_singleton.mpr hab) (measurableSet_singleton b)]
  refine ⟨hpe ▸ hSab.diff (hSa.union hSb), ?_⟩
  rw [hpe, measureReal_sdiff hsub (hSa.union hSb), measureReal_union hdisj hSb]
  have hpow (s : Set α) : μ.real (Set.univ.pi fun _ : Fin n ↦ s) = ν.real s ^ n := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def]
  rw [hpow {a, b}, measureReal_def, hνab, ENNReal.toReal_add (measure_ne_top ν _)
    (measure_ne_top ν _), ← measureReal_def, ← measureReal_def, hpow {a}, hpow {b}]; ring

private lemma measureReal_pi_E_AA {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 3 ≤ n)
    (φ : {k : ℕ | 0 < atomWeightSeq ν k} ≃ measureAtoms ν)
    (hφ : ∀ k : {k : ℕ | 0 < atomWeightSeq ν k}, atomWeightSeq ν k.1 = ν.real {(φ k).1}) :
    (Measure.pi fun _ : Fin n ↦ ν).real
        ({x | distinctValueCount n x = 2} ∩ ⋂ l : Fin n, (fun x ↦ x l) ⁻¹' measureAtoms ν) =
      ∑' i : ℕ, ∑' j : ℕ,
        if i < j then (atomWeightSeq ν i + atomWeightSeq ν j) ^ n -
          atomWeightSeq ν i ^ n - atomWeightSeq ν j ^ n else 0 := by
  let μ := Measure.pi fun _ : Fin n ↦ ν
  let p := atomWeightSeq ν; have hp_mem := atomWeightSeq_mem_kingmanSimplex ν
  let P_pos := {ij : ℕ × ℕ // ij.1 < ij.2 ∧ 0 < p ij.1 ∧ 0 < p ij.2}
  let pairEvent : P_pos → Set (Fin n → α) := fun ij ↦
    {x | Set.range x = {(φ ⟨ij.1.1, ij.2.2.1⟩).1, (φ ⟨ij.1.2, ij.2.2.2⟩).1}}
  have hAA_eq :
      ({x : Fin n → α | distinctValueCount n x = 2} ∩
        ⋂ l : Fin n, (fun x ↦ x l) ⁻¹' measureAtoms ν) =
      ⋃ ij : P_pos, pairEvent ij := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_iUnion, pairEvent]
    constructor
    · rintro ⟨hx2, hxA⟩; rw [distinctValueCount_def, Set.ncard_eq_two] at hx2
      rcases hx2 with ⟨a, b, hab, hrange⟩
      obtain ⟨la, rfl⟩ : a ∈ Set.range x := hrange ▸ Set.mem_insert a {b}
      obtain ⟨lb, hlb⟩ : b ∈ Set.range x := hrange ▸ Set.mem_insert_of_mem (x la) rfl
      let k₁ := φ.symm ⟨x la, hxA la⟩; let k₂ := φ.symm ⟨b, hlb ▸ hxA lb⟩
      have hkne : k₁.1 ≠ k₂.1 := fun h ↦ hab <| by
        simpa [k₁, k₂] using congrArg (fun k ↦ (φ k).1) (Subtype.ext h)
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · exact ⟨⟨(k₁.1, k₂.1), hlt, k₁.2, k₂.2⟩, by simpa [k₁, k₂] using hrange⟩
      · exact ⟨⟨(k₂.1, k₁.1), hgt, k₂.2, k₁.2⟩, by rw [hrange, Set.pair_comm]; simp [k₁, k₂]⟩
    · rintro ⟨ij, hrange⟩
      have hne_ab : (φ ⟨ij.1.1, ij.2.2.1⟩).1 ≠ (φ ⟨ij.1.2, ij.2.2.2⟩).1 := fun h ↦
        ij.2.1.ne (congrArg Subtype.val (φ.injective (Subtype.ext h)))
      refine ⟨by rw [distinctValueCount_def, hrange, Set.ncard_pair hne_ab], fun l ↦ ?_⟩
      rcases (hrange ▸ Set.mem_range_self l : x l ∈ _) with h1 | h2
      exacts [h1 ▸ (φ ⟨ij.1.1, ij.2.2.1⟩).2, h2 ▸ (φ ⟨ij.1.2, ij.2.2.2⟩).2]
  have hpair_disj : Pairwise (Disjoint on pairEvent) := fun ij₁ ij₂ hij ↦
    Set.disjoint_left.mpr fun x (hx₁ : x ∈ pairEvent ij₁) (hx₂ : x ∈ pairEvent ij₂) ↦ by
      have heq : ({(φ ⟨ij₁.1.1, ij₁.2.2.1⟩).1, (φ ⟨ij₁.1.2, ij₁.2.2.2⟩).1} : Set α) =
          {(φ ⟨ij₂.1.1, ij₂.2.2.1⟩).1, (φ ⟨ij₂.1.2, ij₂.2.2.2⟩).1} := hx₁.symm.trans hx₂
      have mem_of_eq (u₁ u₂ v₁ v₂ : {k : ℕ | 0 < p k})
          (h : ({(φ u₁).1, (φ u₂).1} : Set α) = {(φ v₁).1, (φ v₂).1}) :
          u₁.1 = v₁.1 ∨ u₁.1 = v₂.1 :=
        (h ▸ Set.mem_insert (φ u₁).1 _).elim
          (fun hm ↦ Or.inl (congrArg Subtype.val (φ.injective (Subtype.ext hm))))
          (fun hm ↦ Or.inr (congrArg Subtype.val (φ.injective (Subtype.ext hm))))
      have h1a := mem_of_eq _ _ _ _ heq
      have h1b := mem_of_eq _ _ _ _ (Set.pair_comm _ _ ▸ heq)
      have ha : ij₁.1.1 < ij₁.1.2 := ij₁.2.1; have hb : ij₂.1.1 < ij₂.1.2 := ij₂.2.1
      dsimp only at h1a h1b
      rcases h1a with h11 | h12 <;> rcases h1b with h21 | h22
      · exact absurd (h11.trans h21.symm) ha.ne
      · exact hij (Subtype.ext (Prod.ext h11 h22))
      · have hlt1 : ij₁.1.1 < ij₂.1.1 := by rw [← h21]; exact ha
        have hlt2 : ij₂.1.1 < ij₁.1.1 := by rw [h12]; exact hb
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · exact absurd (h12.trans h22.symm) ha.ne
  have hpair_mv (ij : P_pos) : MeasurableSet (pairEvent ij) ∧
      μ.real (pairEvent ij) = (p ij.1.1 + p ij.1.2) ^ n - p ij.1.1 ^ n - p ij.1.2 ^ n := by
    have hab : (φ ⟨ij.1.1, ij.2.2.1⟩).1 ≠ (φ ⟨ij.1.2, ij.2.2.2⟩).1 := fun h ↦
      ij.2.1.ne (congrArg Subtype.val (φ.injective (Subtype.ext h)))
    obtain ⟨hm, hr⟩ := measureReal_pi_range_eq_pair ν (n := n) (by omega) hab
    exact ⟨hm, by rw [hr, ← hφ ⟨ij.1.1, ij.2.2.1⟩, ← hφ ⟨ij.1.2, ij.2.2.2⟩]⟩
  have hsum_enn :
      μ ({x | distinctValueCount n x = 2} ∩ ⋂ l : Fin n, (fun x ↦ x l) ⁻¹' measureAtoms ν) =
        ∑' ij : P_pos, μ (pairEvent ij) := by
    rw [hAA_eq]; exact measure_iUnion hpair_disj fun ij ↦ (hpair_mv ij).1
  rw [measureReal_def, hsum_enn, ENNReal.tsum_toReal_eq fun ij ↦ measure_ne_top μ (pairEvent ij)]
  simp_rw [← measureReal_def, fun ij ↦ (hpair_mv ij).2]
  let f : ℕ × ℕ → ℝ := fun ij ↦
    if ij.1 < ij.2 then (p ij.1 + p ij.2) ^ n - p ij.1 ^ n - p ij.2 ^ n else 0
  have hsupp : Function.support f ⊆ {ij : ℕ × ℕ | ij.1 < ij.2 ∧ 0 < p ij.1 ∧ 0 < p ij.2} := by
    have hp_dec := isDecreasingWeightSeq_atomWeightSeq ν
    intro ij hij; rw [Function.mem_support] at hij; dsimp only [f] at hij
    split_ifs at hij with hlt
    · refine ⟨hlt, lt_of_le_of_ne (hp_dec.isSubProbWeightSeq.nonneg _) fun h0 ↦ hij ?_,
        lt_of_le_of_ne (hp_dec.isSubProbWeightSeq.nonneg _) fun h0 ↦ hij ?_⟩
      · rw [← h0, zero_add, zero_pow (by omega)]; ring
      · rw [← h0, add_zero, zero_pow (by omega)]; ring
    · exact (hij rfl).elim
  rw [← (summable_pair_qNTwo hp_mem (by omega)).tsum_prod]
  refine Eq.trans (tsum_congr fun ij ↦ ?_) (tsum_subtype_eq_of_support_subset hsupp)
  dsimp only [p, f]; simp [ij.2.1]

private lemma measureReal_pi_E_AD {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 3 ≤ n)
    (φ : {k : ℕ | 0 < atomWeightSeq ν k} ≃ measureAtoms ν)
    (hφ : ∀ k : {k : ℕ | 0 < atomWeightSeq ν k}, atomWeightSeq ν k.1 = ν.real {(φ k).1}) :
    (Measure.pi fun _ : Fin n ↦ ν).real
        ({x | distinctValueCount n x = 2} ∩ ⋃ l : Fin n, (fun x ↦ x l) ⁻¹' (measureAtoms ν)ᶜ) =
      ∑' i : ℕ, (n : ℝ) * atomWeightSeq ν i ^ (n - 1) * (1 - ∑' j : ℕ, atomWeightSeq ν j) := by
  let μ := Measure.pi fun _ : Fin n ↦ ν; let p := atomWeightSeq ν
  have hp_mem := atomWeightSeq_mem_kingmanSimplex ν
  have hp_dec := isDecreasingWeightSeq_atomWeightSeq ν
  let E_AD := {x : Fin n → α | distinctValueCount n x = 2} ∩
    ⋃ l : Fin n, (fun x ↦ x l) ⁻¹' (measureAtoms ν)ᶜ
  let Coll : Set (Fin n → α) :=
    {x | ∃ i j : Fin n, i ≠ j ∧ x i ∉ measureAtoms ν ∧ x i = x j}
  let Q_pos := {k : ℕ // 0 < p k} × Fin n
  let atomDiffEvent : Q_pos → Set (Fin n → α) := fun kl ↦
    {x | x kl.2 ∉ measureAtoms ν ∧ ∀ m : Fin n, m ≠ kl.2 → x m = (φ kl.1).1}
  have hAD_sub1 : E_AD \ Coll ⊆ ⋃ kl : Q_pos, atomDiffEvent kl := by
    rintro x ⟨⟨hx2, hxU⟩, hno_coll⟩
    obtain ⟨l, hlD⟩ : ∃ l : Fin n, x l ∉ measureAtoms ν := by simpa using hxU
    have hx2' : distinctValueCount n x = 2 := hx2
    have hrange_pair (m : Fin n) (hnm : x l ≠ x m) : Set.range x = {x l, x m} :=
      (Set.eq_of_subset_of_ncard_le (s := {x l, x m}) (t := Set.range x)
        (by rintro y (rfl | rfl); exacts [Set.mem_range_self _, Set.mem_range_self _])
        (by rw [Set.ncard_pair hnm, ← distinctValueCount_def, hx2']) (Set.finite_range x)).symm
    have hdiff_single (m : Fin n) (hml : m ≠ l) : x m ∈ measureAtoms ν := by
      by_contra hmD
      obtain ⟨r, hr_ne_l, hr_ne_m⟩ := exists_ne_two hn l m
      rcases ((hrange_pair m fun h ↦ hno_coll ⟨l, m, hml.symm, hlD, h⟩) ▸ Set.mem_range_self r :
          x r ∈ _) with hrl | hrm
      · exact hno_coll ⟨l, r, hr_ne_l.symm, hlD, hrl.symm⟩
      · exact hno_coll ⟨m, r, hr_ne_m.symm, hmD, hrm.symm⟩
    obtain ⟨m₀, hm₀l, _⟩ := exists_ne_two hn l l
    let k := φ.symm ⟨x m₀, hdiff_single m₀ hm₀l⟩
    refine Set.mem_iUnion.mpr ⟨(k, l), hlD, fun m hml ↦ ?_⟩
    have hne_lx : x l ≠ x m := fun h ↦ hno_coll ⟨l, m, hml.symm, hlD, h⟩
    have hset := hrange_pair m₀ fun h ↦ hno_coll ⟨l, m₀, hm₀l.symm, hlD, h⟩
    simpa [k] using (hset ▸ Set.mem_range_self m).resolve_left hne_lx.symm
  have hAD_sub2 : (⋃ kl : Q_pos, atomDiffEvent kl) ⊆ E_AD := by
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨⟨k, l⟩, hlD, hm_eq⟩
    obtain ⟨m₀, hm₀l, _⟩ := exists_ne_two hn l l
    have ha_ne : x l ≠ (φ k).1 := fun h ↦ hlD (h ▸ (φ k).2)
    have hrange : Set.range x = {x l, (φ k).1} := by
      ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, by rintro (rfl | rfl); exacts [⟨l, rfl⟩, ⟨m₀, hm_eq m₀ hm₀l⟩]⟩
      by_cases hml : m = l; exacts [Or.inl (by rw [← hm, hml]), Or.inr (hm ▸ hm_eq m hml)]
    exact ⟨by rw [Set.mem_ofPred_eq, distinctValueCount_def, hrange, Set.ncard_pair ha_ne],
      Set.mem_iUnion.mpr ⟨l, hlD⟩⟩
  have hAD_disj : Pairwise (Disjoint on atomDiffEvent) := fun kl₁ kl₂ hne ↦
    Set.disjoint_left.mpr fun x (h1 : x ∈ atomDiffEvent kl₁) (h2 : x ∈ atomDiffEvent kl₂) ↦ by
      have hl_eq : kl₁.2 = kl₂.2 := by
        by_contra hne_l; exact h1.1 (h2.2 kl₁.2 hne_l ▸ (φ kl₂.1).2)
      obtain ⟨r, hrl, _⟩ := exists_ne_two hn kl₁.2 kl₁.2
      exact hne (Prod.ext (φ.injective (Subtype.ext
        ((h1.2 r hrl).symm.trans (h2.2 r (hl_eq ▸ hrl))))) hl_eq)
  have hAD_mv (kl : Q_pos) : MeasurableSet (atomDiffEvent kl) ∧
      μ.real (atomDiffEvent kl) = p kl.1.1 ^ (n - 1) * (1 - ∑' j : ℕ, p j) := by
    rcases kl with ⟨k, l⟩
    have heq : atomDiffEvent (k, l) =
        Set.univ.pi (fun m ↦ if m = l then (measureAtoms ν)ᶜ else {(φ k).1}) := by
      ext x; simp only [atomDiffEvent, Set.mem_ofPred_eq, Set.mem_univ_pi]
      exact ⟨fun ⟨hlD, hm⟩ m ↦ by split_ifs with hml; exacts [hml ▸ hlD, hm m hml],
        fun hx ↦ ⟨by simpa using hx l, fun m hml ↦ by simpa [hml] using hx m⟩⟩
    have hmeas : MeasurableSet (atomDiffEvent (k, l)) := by
      rw [heq]; exact MeasurableSet.univ_pi fun m ↦ by split_ifs; exacts
        [(measurableSet_measureAtoms ν).compl, measurableSet_singleton _]
    have hμ_val : μ (atomDiffEvent (k, l)) = ν (measureAtoms ν)ᶜ * ν {(φ k).1} ^ (n - 1) := by
      rw [heq, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      simp only [ite_true]; congr 1
      rw [Finset.prod_congr (g := fun _ ↦ ν {(φ k).1}) rfl fun m hm ↦ by
          simp [(Finset.mem_erase.mp hm).1], Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
    have hcompl_val : ν.real (measureAtoms ν)ᶜ = 1 - ∑' j : ℕ, p j := by
      rw [← deficitWeight_atomWeightSeq ν, deficitWeight_def]
    refine ⟨hmeas, ?_⟩
    rw [measureReal_def, hμ_val, ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def,
      ← measureReal_def, hcompl_val, ← hφ k, mul_comm]
  have hae_eq : μ E_AD = μ (⋃ kl : Q_pos, atomDiffEvent kl) := by
    refine le_antisymm ?_ (measure_mono hAD_sub2)
    calc μ E_AD ≤ μ ((E_AD \ Coll) ∪ Coll) := measure_mono fun x hx ↦
          by by_cases hc : x ∈ Coll; exacts [Or.inr hc, Or.inl ⟨hx, hc⟩]
      _ ≤ μ (E_AD \ Coll) + μ Coll := measure_union_le _ _
      _ ≤ μ (⋃ kl : Q_pos, atomDiffEvent kl) + 0 :=
        add_le_add (measure_mono hAD_sub1) (measure_pi_diffuse_collision_eq_zero ν n).le
      _ = μ (⋃ kl : Q_pos, atomDiffEvent kl) := add_zero _
  rw [measureReal_def, hae_eq, measure_iUnion hAD_disj fun kl ↦ (hAD_mv kl).1,
    ENNReal.tsum_toReal_eq fun kl ↦ measure_ne_top μ (atomDiffEvent kl)]
  simp_rw [← measureReal_def, fun kl ↦ (hAD_mv kl).2]
  have hsum_q : Summable fun kl : Q_pos ↦ p kl.1.1 ^ (n - 1) * (1 - ∑' j : ℕ, p j) := by
    have h1 : Summable fun k : {k : ℕ // 0 < p k} ↦ p k.1 ^ (n - 1) * (1 - ∑' j : ℕ, p j) :=
      ((summable_pow_of_mem_kingmanSimplex hp_mem (k := n - 1) (by omega)).subtype _).mul_right _
    refine (summable_prod_of_nonneg fun kl ↦ mul_nonneg (pow_nonneg
      (hp_dec.isSubProbWeightSeq.nonneg _) _) hp_dec.isSubProbWeightSeq.deficitWeight_nonneg
      ).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact h1.mul_left (n : ℝ)
  rw [hsum_q.tsum_prod]; simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hsupp : Function.support (fun i : ℕ ↦ (n : ℝ) * p i ^ (n - 1) * (1 - ∑' j : ℕ, p j)) ⊆
      {k : ℕ | 0 < p k} := fun i hi ↦ by
    have h0 : p i ≠ 0 :=
      fun hz ↦ (Function.mem_support.mp hi) (by simp [hz, show n - 1 ≠ 0 by omega])
    exact lt_of_le_of_ne (hp_dec.isSubProbWeightSeq.nonneg i) h0.symm
  exact tsum_subtype_eq_of_support_subset hsupp

/-- Exact i.i.d. probability $\mathbb{P}(K_n = 2) = q_{n,2}(p(\nu))$ for $n \ge 3$ under the
$n$-fold product measure $\nu^{\otimes n}$. -/
theorem measureReal_distinctValueCount_pi_eq_two {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 3 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ ν).real {x | distinctValueCount n x = 2} =
      qNTwoSeq (atomWeightSeq ν) n := by
  obtain ⟨φ, hφ⟩ := exists_equiv_measureAtoms_atomWeightSeq ν
  let E_AA := {x : Fin n → α | distinctValueCount n x = 2} ∩
    ⋂ l : Fin n, (fun x ↦ x l) ⁻¹' measureAtoms ν
  let E_AD := {x : Fin n → α | distinctValueCount n x = 2} ∩
    ⋃ l : Fin n, (fun x ↦ x l) ⁻¹' (measureAtoms ν)ᶜ
  have hsplit : {x : Fin n → α | distinctValueCount n x = 2} = E_AA ∪ E_AD := by
    ext x; simp only [E_AA, E_AD, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩
    by_cases h : ∀ l : Fin n, x l ∈ measureAtoms ν
    · exact Or.inl ⟨hx, h⟩
    · push Not at h; exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint E_AA E_AD := Set.disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨l, hl⟩ := Set.mem_iUnion.mp h2.2; hl (Set.mem_iInter.mp h1.2 l)
  have hmeas_AD : MeasurableSet E_AD :=
    (measurable_distinctValueCount n (measurableSet_singleton 2)).inter
      (MeasurableSet.iUnion fun l ↦
        (measurableSet_measureAtoms ν).compl.preimage (measurable_pi_apply l))
  rw [hsplit, measureReal_union hdisj hmeas_AD,
    measureReal_pi_E_AA ν hn φ hφ, measureReal_pi_E_AD ν hn φ hφ, qNTwoSeq_def]

/-- Exact i.i.d. probability $\mathbb{P}(K_3 = 1) = \sum_{i=0}^\infty p_i(\nu)^3$. -/
theorem measureReal_distinctValueCount_pi_eq_three_one {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin 3 ↦ ν).real {x | distinctValueCount 3 x = 1} =
      ∑' i : ℕ, atomWeightSeq ν i ^ 3 :=
  measureReal_distinctValueCount_pi_eq_one ν (by omega)

/-- Exact i.i.d. probability $\mathbb{P}(K_3 = 2) = \sum_{i=0}^\infty 3 p_i^2(1 - p_i)$. -/
theorem measureReal_distinctValueCount_pi_eq_three_two {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin 3 ↦ ν).real {x | distinctValueCount 3 x = 2} =
      ∑' i : ℕ, 3 * atomWeightSeq ν i ^ 2 * (1 - atomWeightSeq ν i) := by
  rw [measureReal_distinctValueCount_pi_eq_two ν (by omega),
    qNTwoSeq_three (atomWeightSeq_mem_kingmanSimplex ν)]

/-- Exact i.i.d. probability
$\mathbb{P}(K_3 = 3) = 1 - \sum_{i=0}^\infty (3 p_i(\nu)^2 - 2 p_i(\nu)^3)$. -/
theorem measureReal_distinctValueCount_pi_eq_three_three {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin 3 ↦ ν).real {x | distinctValueCount 3 x = 3} =
      1 - ∑' i : ℕ, (3 * atomWeightSeq ν i ^ 2 - 2 * atomWeightSeq ν i ^ 3) := by
  let p := atomWeightSeq ν; have hp_mem := atomWeightSeq_mem_kingmanSimplex ν
  have hp_dec := isDecreasingWeightSeq_atomWeightSeq ν
  have hcompl : {x : Fin 3 → α | distinctValueCount 3 x = 3} =
      ({x : Fin 3 → α | distinctValueCount 3 x = 1} ∪
        {x : Fin 3 → α | distinctValueCount 3 x = 2})ᶜ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
    have := one_le_distinctValueCount (by omega : 0 < 3) x; have := distinctValueCount_le 3 x; omega
  have hm1 : MeasurableSet {x : Fin 3 → α | distinctValueCount 3 x = 1} :=
    measurable_distinctValueCount 3 (measurableSet_singleton 1)
  have hm2 : MeasurableSet {x : Fin 3 → α | distinctValueCount 3 x = 2} :=
    measurable_distinctValueCount 3 (measurableSet_singleton 2)
  rw [hcompl, probReal_compl_eq_one_sub (hm1.union hm2), measureReal_union
      (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp_all) hm2,
    measureReal_distinctValueCount_pi_eq_three_one ν,
    measureReal_distinctValueCount_pi_eq_three_two ν]
  have hs1 := summable_pow_of_mem_kingmanSimplex hp_mem (k := 3) (by omega)
  have hs2 : Summable fun i : ℕ ↦ 3 * p i ^ 2 * (1 - p i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sub_nonneg.mpr (hp_dec.isSubProbWeightSeq.le_one i))) (fun i ↦ mul_le_of_le_one_right
      (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_le_self 1 (hp_dec.isSubProbWeightSeq.nonneg i)))
      ((summable_pow_of_mem_kingmanSimplex hp_mem (k := 2) (by omega)).mul_left 3)
  rw [← hs1.tsum_add hs2]; congr 1; exact tsum_congr fun i ↦ by ring

/-- Restricting `Measure.infinitePi (fun _ : ℕ ↦ ν)` to the first $n$ coordinates yields
`Measure.pi (fun _ : Fin n ↦ ν)`. -/
theorem map_restrict_fin_infinitePi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun (x : ℕ → α) (i : Fin n) ↦ x i) =
      Measure.pi fun _ : Fin n ↦ ν := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : ℕ → α) (i : Fin n) ↦ x i) ⁻¹' (Set.univ.pi s) =
      (Finset.range n : Set ℕ).pi (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Finset.mem_coe, Finset.mem_range,
      true_implies]
    exact ⟨fun hx k hk ↦ by simp [hk, hx ⟨k, hk⟩], fun hx i ↦ by simpa [i.isLt] using hx i.1 i.isLt⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    rw [Finset.mem_range] at hk; simp [hk, hs ⟨k, hk⟩]]
  rw [← Fin.prod_univ_eq_prod_range (fun k ↦ ν (if hk : k < n then s ⟨k, hk⟩ else Set.univ)) n]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]

/-- Transfer of `distinctValueCount` probabilities from `Measure.pi` to `Measure.infinitePi`. -/
theorem measureReal_distinctValueCount_infinitePi_eq {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] (n k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real
        {x : ℕ → α | distinctValueCount n (fun i : Fin n ↦ x i) = k} =
      (Measure.pi fun _ : Fin n ↦ ν).real {x : Fin n → α | distinctValueCount n x = k} := by
  have hmS : MeasurableSet {x : Fin n → α | distinctValueCount n x = k} :=
    measurable_distinctValueCount n (measurableSet_singleton k)
  rw [show {x : ℕ → α | distinctValueCount n (fun i : Fin n ↦ x i) = k} =
      (fun (x : ℕ → α) (i : Fin n) ↦ x i) ⁻¹' {x : Fin n → α | distinctValueCount n x = k} from rfl,
    measureReal_def,
    ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hmS,
    map_restrict_fin_infinitePi ν n, ← measureReal_def]

/-- Infinite-product form of $\mathbb{P}(K_n = 2) = q_{n,2}(p(\nu))$ for $n \ge 3$. -/
theorem measureReal_distinctValueCount_infinitePi_eq_two {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 3 ≤ n) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real
        {x : ℕ → α | distinctValueCount n (fun i : Fin n ↦ x i) = 2} =
      qNTwoSeq (atomWeightSeq ν) n := by
  rw [measureReal_distinctValueCount_infinitePi_eq, measureReal_distinctValueCount_pi_eq_two ν hn]

/-- Infinite-product $n = 3$, $k = 1$ formula for `distinctValueCount`. -/
theorem measureReal_distinctValueCount_infinitePi_eq_three_one {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real
        {x : ℕ → α | distinctValueCount 3 (fun i : Fin 3 ↦ x i) = 1} =
      ∑' i : ℕ, atomWeightSeq ν i ^ 3 := by
  rw [measureReal_distinctValueCount_infinitePi_eq,
    measureReal_distinctValueCount_pi_eq_three_one ν]

/-- Infinite-product $n = 3$, $k = 2$ formula for `distinctValueCount`. -/
theorem measureReal_distinctValueCount_infinitePi_eq_three_two {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real
        {x : ℕ → α | distinctValueCount 3 (fun i : Fin 3 ↦ x i) = 2} =
      ∑' i : ℕ, 3 * atomWeightSeq ν i ^ 2 * (1 - atomWeightSeq ν i) := by
  rw [measureReal_distinctValueCount_infinitePi_eq,
    measureReal_distinctValueCount_pi_eq_three_two ν]

/-- Infinite-product $n = 3$, $k = 3$ formula for `distinctValueCount`. -/
theorem measureReal_distinctValueCount_infinitePi_eq_three_three {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real
        {x : ℕ → α | distinctValueCount 3 (fun i : Fin 3 ↦ x i) = 3} =
      1 - ∑' i : ℕ, (3 * atomWeightSeq ν i ^ 2 - 2 * atomWeightSeq ν i ^ 3) := by
  rw [measureReal_distinctValueCount_infinitePi_eq,
    measureReal_distinctValueCount_pi_eq_three_three ν]

/-- Exact occupancy law under discrete uniform i.i.d. sampling on `Fin m` ($1 \le m$):
$\mathbb{P}(K_n = k) = \genfrac{\{}{\}}{0pt}{}{n}{k} (m)_{k\downarrow} / m^n$ for all $n, k$. -/
theorem measureReal_distinctValueCount_pi_uniformOn {m n k : ℕ} (hm : 1 ≤ m) :
    (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin m))).real
        {x | distinctValueCount n x = k} =
      ((n.stirlingSecond k : ℝ) * (m.descFactorial k : ℝ)) / (m : ℝ) ^ n := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [show (Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin m))) =
      uniformOn (Set.univ : Set (Fin n → Fin m)) by
      rw [show (Set.univ : Set (Fin n → Fin m)) = Set.univ.pi fun _ ↦ Set.univ by ext; simp,
        uniformOn_pi],
    measureReal_def, TauCeti.Probability.uniformOn_toReal]
  have himg (S : Finset (Fin m)) (f : Fin n → S) (hf : Function.Surjective f) :
      Finset.univ.image (fun i ↦ (f i).1) = S := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (f i).2, fun hy ↦
      let ⟨i, hi⟩ := hf ⟨y, hy⟩; ⟨i, congrArg Subtype.val hi⟩⟩
  let T := (Finset.univ : Finset (Fin m)).powersetCard k
  have hcardG : (T.sigma fun S ↦ Finset.univ.filter fun f : Fin n → S ↦
      Function.Surjective f).card = n.stirlingSecond k * m.descFactorial k := by
    rw [Finset.card_sigma]
    have hfib : ∀ S ∈ T, (Finset.univ.filter fun f : Fin n → S ↦ Function.Surjective f).card =
        k.factorial * n.stirlingSecond k := fun S hS ↦ by
      rw [← Fintype.card_subtype, Fintype.card_surjective, Fintype.card_coe,
        (Finset.mem_powersetCard.mp hS).2, Fintype.card_fin]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]; ring
  have hcard_num : Nat.card {x : Fin n → Fin m // x ∈ Set.univ ∩ {x | distinctValueCount n x = k}} =
      n.stirlingSecond k * m.descFactorial k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun x : Fin n → Fin m ↦
          x ∈ Set.univ ∩ {x | distinctValueCount n x = k}) =
        Finset.univ.filter fun x : Fin n → Fin m ↦ (Finset.univ.image x).card = k by
          ext x; simp [distinctValueCount_eq_distinctCount, distinctCount_def], ← hcardG]
    refine Finset.card_bij (fun x _ ↦ ⟨Finset.univ.image x,
        fun i ↦ ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩)
      (fun x hx ↦ Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.mem_filter.mp hx).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦ by
          rcases Finset.mem_image.mp y.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩⟩)
      (fun x₁ _ x₂ _ h ↦ funext fun i ↦
        congrArg (fun p : Σ S : Finset (Fin m), Fin n → S ↦ (p.2 i).1) h)
      (fun ⟨S, f⟩ hp ↦ by
        have hS := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).1
        have hf := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        refine ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [himg S f hf, hS.2]⟩, Sigma.ext (himg S f hf) (Function.hfunext rfl fun i _ hi ↦ by
          subst hi; exact (Subtype.heq_iff_coe_eq (fun y ↦ by simp only [himg S f hf])).mpr rfl)⟩)
  rw [show Nat.card {x : Fin n → Fin m // x ∈ (Set.univ : Set (Fin n → Fin m))} = m ^ n by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp, hcard_num]; push_cast; rfl

/-! ### Non-vacuity and sharpness witnesses -/

-- Concrete non-vacuity and sharpness witness on `Fin 2` and `Fin 3`.
private theorem witness_uniform_fin2_fin3 :
    atomWeightSeq (uniformOn (Set.univ : Set (Fin 2))) = uniformWeightSeq 2 ∧
      atomWeightSeq (uniformOn (Set.univ : Set (Fin 3))) = uniformWeightSeq 3 ∧
      uniformWeightSeq 2 ∈ kingmanSimplex.extremePoints ℝ ∧
      uniformWeightSeq 3 ∈ kingmanSimplex.extremePoints ℝ ∧
      (Measure.pi fun _ : Fin 3 ↦ uniformOn (Set.univ : Set (Fin 2))).real
          {x | distinctValueCount 3 x = 1} = 1 / 4 ∧
      (Measure.pi fun _ : Fin 3 ↦ uniformOn (Set.univ : Set (Fin 2))).real
          {x | distinctValueCount 3 x = 2} = 3 / 4 ∧
      (Measure.pi fun _ : Fin 3 ↦ uniformOn (Set.univ : Set (Fin 2))).real
          {x | distinctValueCount 3 x = 3} = 0 ∧
      (Measure.pi fun _ : Fin 3 ↦ uniformOn (Set.univ : Set (Fin 3))).real
          {x | distinctValueCount 3 x = 1} = 1 / 9 ∧
      (Measure.pi fun _ : Fin 3 ↦ uniformOn (Set.univ : Set (Fin 3))).real
          {x | distinctValueCount 3 x = 2} = 2 / 3 ∧
      (Measure.pi fun _ : Fin 3 ↦ uniformOn (Set.univ : Set (Fin 3))).real
          {x | distinctValueCount 3 x = 3} = 2 / 9 := by
  refine ⟨atomWeightSeq_uniformOn_fin (by omega), atomWeightSeq_uniformOn_fin (by omega), ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extremePoints_kingmanSimplex]; exact Or.inr ⟨2, by omega, rfl⟩
  · rw [extremePoints_kingmanSimplex]; exact Or.inr ⟨3, by omega, rfl⟩
  all_goals (rw [measureReal_distinctValueCount_pi_uniformOn (by omega)]
             norm_num [Nat.stirlingSecond, Nat.descFactorial])

-- Concrete diffuse witness: Lebesgue measure restricted to `[0, 1)`.
private theorem witness_diffuse_lebesgue_Ico :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
    IsProbabilityMeasure μ ∧ measureAtoms μ = ∅ ∧ atomWeightSeq μ = 0 ∧
      atomWeightSeq μ ∈ kingmanSimplex.extremePoints ℝ ∧ deficitWeight (atomWeightSeq μ) = 1 ∧
      (Measure.pi fun _ : Fin 3 ↦ μ).real {x | distinctValueCount 3 x = 1} = 0 ∧
      (Measure.pi fun _ : Fin 3 ↦ μ).real {x | distinctValueCount 3 x = 2} = 0 ∧
      (Measure.pi fun _ : Fin 3 ↦ μ).real {x | distinctValueCount 3 x = 3} = 1 ∧
      (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {x : ℕ → ℝ | distinctValueCount 3 (fun i : Fin 3 ↦ x i) = 3} = 1 := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num⟩
  have hnull : NullSingletonClass μ := Measure.restrict.instNullSingletonClass _
  have h0 : atomWeightSeq μ = 0 := atomWeightSeq_eq_zero_of_nullSingletonClass μ
  refine ⟨hprob, measureAtoms_eq_empty_of_nullSingletonClass μ, h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, extremePoints_kingmanSimplex]; exact Or.inl rfl
  · rw [h0, deficitWeight_def]; simp
  · rw [measureReal_distinctValueCount_pi_eq_three_one μ, h0]; simp
  · rw [measureReal_distinctValueCount_pi_eq_three_two μ, h0]; simp
  · rw [measureReal_distinctValueCount_pi_eq_three_three μ, h0]; simp
  · rw [measureReal_distinctValueCount_infinitePi_eq_three_three μ, h0]; simp

-- Concrete non-extreme mixed atomic-diffuse witness on `ℝ`.
private theorem witness_mixed_atom_diffuse :
    let ν : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
    IsProbabilityMeasure ν ∧ measureAtoms ν = {0} ∧ atomWeightSeq ν ∈ kingmanSimplex ∧
      atomWeightSeq ν ∉ kingmanSimplex.extremePoints ℝ ∧
      deficitWeight (atomWeightSeq ν) = 1 / 2 ∧
      (Measure.pi fun _ : Fin 3 ↦ ν).real {x | distinctValueCount 3 x = 1} = 1 / 8 ∧
      (Measure.pi fun _ : Fin 3 ↦ ν).real {x | distinctValueCount 3 x = 2} = 3 / 8 ∧
      (Measure.pi fun _ : Fin 3 ↦ ν).real {x | distinctValueCount 3 x = 3} = 1 / 2 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • μ₀
  have hμ₀ : μ₀ Set.univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, hμ₀, mul_one]; norm_num [← two_mul, ENNReal.mul_inv_cancel]⟩
  have hμ₀_sing (x : ℝ) : μ₀ {x} = 0 :=
    @measure_singleton ℝ _ μ₀ (Measure.restrict.instNullSingletonClass _) x
  have hsing (x : ℝ) : ν {x} = if x = 0 then (1 / 2 : ℝ≥0∞) else 0 := by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hμ₀_sing x, mul_zero, add_zero, Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hx : x = 0 <;> simp [hx]
  have hset : measureAtoms ν = {0} := by
    ext x; simp only [mem_measureAtoms_iff, Set.mem_singleton_iff, hsing x]
    split_ifs with hx <;> simp [hx]
  have hsum : ∑' i, atomWeightSeq ν i = 1 / 2 := by
    rw [tsum_atomWeightSeq ν, hset, measureReal_def, hsing 0]; norm_num [ENNReal.toReal_div]
  have hdef : deficitWeight (atomWeightSeq ν) = 1 / 2 := by rw [deficitWeight_def, hsum]; norm_num
  have hnonext : atomWeightSeq ν ∉ kingmanSimplex.extremePoints ℝ := by
    rw [extremePoints_kingmanSimplex]; rintro (h0 | ⟨m, hm, hm_eq⟩)
    · rw [h0] at hsum; simp at hsum
    · rw [hm_eq, tsum_uniformWeightSeq hm] at hsum; norm_num at hsum
  have hp_mem := atomWeightSeq_mem_kingmanSimplex ν
  have hp_dec := isDecreasingWeightSeq_atomWeightSeq ν
  have hpow (k : ℕ) (hk : 1 ≤ k) : ∑' i : ℕ, atomWeightSeq ν i ^ k = (1 / 2 : ℝ) ^ k := by
    obtain ⟨φ, hφ⟩ := exists_equiv_measureAtoms_atomWeightSeq ν
    have hsupp : Function.support (fun i : ℕ ↦ atomWeightSeq ν i ^ k) ⊆
        {i : ℕ | 0 < atomWeightSeq ν i} := fun i hi ↦
      lt_of_le_of_ne (hp_dec.isSubProbWeightSeq.nonneg i)
        (Ne.symm fun hz ↦ (Function.mem_support.mp hi) (by rw [hz, zero_pow (Nat.ne_of_gt hk)]))
    have hsingle_atom (x : measureAtoms ν) : x = ⟨0, hset ▸ Set.mem_singleton 0⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp (hset ▸ x.2))
    have : Unique (measureAtoms ν) := ⟨⟨⟨0, hset ▸ Set.mem_singleton 0⟩⟩, hsingle_atom⟩
    have hdef0 : (default : measureAtoms ν).1 = 0 := congrArg Subtype.val (hsingle_atom default)
    calc ∑' i : ℕ, atomWeightSeq ν i ^ k
        = ∑' x : {i : ℕ | 0 < atomWeightSeq ν i}, atomWeightSeq ν x.1 ^ k :=
          (tsum_subtype_eq_of_support_subset hsupp).symm
      _ = ∑' x : {i : ℕ | 0 < atomWeightSeq ν i}, ν.real {(φ x).1} ^ k :=
          tsum_congr fun x ↦ by rw [hφ x]
      _ = ∑' y : measureAtoms ν, ν.real {y.1} ^ k :=
          Equiv.tsum_eq φ (fun y : measureAtoms ν ↦ ν.real {y.1} ^ k)
      _ = (1 / 2 : ℝ) ^ k := by
          rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, hdef0, measureReal_def,
            hsing 0]; norm_num [ENNReal.toReal_div]
  have hs2 : ∑' i : ℕ, atomWeightSeq ν i ^ 2 = 1 / 4 := by rw [hpow 2 (by omega)]; norm_num
  have hs3 : ∑' i : ℕ, atomWeightSeq ν i ^ 3 = 1 / 8 := by rw [hpow 3 (by omega)]; norm_num
  have hsum2 := summable_pow_of_mem_kingmanSimplex hp_mem (k := 2) (by omega)
  have hsum3 := summable_pow_of_mem_kingmanSimplex hp_mem (k := 3) (by omega)
  refine ⟨hprob, hset, hp_mem, hnonext, hdef, ?_, ?_, ?_⟩
  · rw [measureReal_distinctValueCount_pi_eq_three_one ν, hs3]
  · rw [measureReal_distinctValueCount_pi_eq_three_two ν,
      show (fun i : ℕ ↦ 3 * atomWeightSeq ν i ^ 2 * (1 - atomWeightSeq ν i)) =
          fun i : ℕ ↦ 3 * atomWeightSeq ν i ^ 2 - 3 * atomWeightSeq ν i ^ 3 from by ext i; ring,
      (hsum2.mul_left 3).tsum_sub (hsum3.mul_left 3), tsum_mul_left, tsum_mul_left, hs2, hs3]
    norm_num
  · rw [measureReal_distinctValueCount_pi_eq_three_three ν,
      (hsum2.mul_left 3).tsum_sub (hsum3.mul_left 2), tsum_mul_left, tsum_mul_left, hs2, hs3]
    norm_num

end PaperLib.ProbabilityTheory
