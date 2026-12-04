module

public import PaperLib.Probability.Combinatorics.InfiniteUrn.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Order-Respecting Exponential Partitions and Sequential Urn Filling

This module establishes the zero--one law for order-respecting finite-block partitions of countable
families of independent exponential arrival times, together with the exact sequential-filling
characterizations in both continuous time and discrete i.i.d. time.

## Main declarations

* `PaperLib.ProbabilityTheory.partitionTailRate`, `PaperLib.ProbabilityTheory.blockOrderProb`:
  tail rate `Λ n = ∑' m, ∑ i ∈ C (n + 1 + m), r i` and block-precedence probability
  `q n = ∫ t in Set.Ioi 0, (∏ i ∈ C n, (1 - Real.exp (-r i * t))) * (Λ n * Real.exp (-Λ n * t))`.
* `PaperLib.ProbabilityTheory.summable_one_sub_iff_tprod_pos`: equivalence between
  `Summable (fun n ↦ 1 - q n)` and `0 < ∏' n, q n` for sequences `q : ℕ → ℝ` in `(0, 1)`.
* `PaperLib.ProbabilityTheory.RespectsPartitionPath`,
  `PaperLib.ProbabilityTheory.respectsPartition_zero_one_law`,
  `PaperLib.ProbabilityTheory.respectsPartition_measureReal_eq_ite`: zero--one dichotomy for the
  tail event `∃ N, ∀ n ≥ N, max_{i ∈ C n} τ i < min_{j ∈ C (n + 1)} τ j` across any countable
  finite-block partition `C : ℕ → Finset ι` and independent exponential arrival times
  `τ i ~ expMeasure (r i)`.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Infinite Products in `(0, 1)` and Exponential Integral Identities -/

section InfiniteProductsAndIntegrals

private lemma finset_prod_le_one_of_Icc {κ : Type*} {f : κ → ℝ} (s : Finset κ)
    (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hf₁ : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a * ∏ i ∈ s, f i ≤ f a * 1 :=
      mul_le_mul_of_nonneg_left
        (ih (fun i hi ↦ hf₀ i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf₁ i (Finset.mem_insert_of_mem hi)))
        (hf₀ a (Finset.mem_insert_self a s))
    exact h1.trans ((mul_one (f a)).trans_le (hf₁ a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_prod_of_nonneg {κ : Type*} {f g : κ → ℝ} (s : Finset κ)
    (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf₀ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf₀ i (Finset.mem_insert_of_mem hi))
      (le_trans (hf₀ a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_anti_of_mem_Icc {q : ℕ → ℝ}
    (hq₀ : ∀ n, 0 ≤ q n) (hq₁ : ∀ n, q n ≤ 1) {s t : Finset ℕ} (hst : s ⊆ t) :
    ∏ n ∈ t, q n ≤ ∏ n ∈ s, q n := by
  classical
  rw [← Finset.prod_sdiff hst]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun n _ ↦ hq₀ n)
    (finset_prod_le_one_of_Icc _ (fun n _ ↦ hq₀ n) (fun n _ ↦ hq₁ n))

private lemma multipliable_of_mem_Ioo {q : ℕ → ℝ} (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1) :
    Multipliable q := by
  have hanti : Antitone fun s : Finset ℕ ↦ ∏ n ∈ s, q n :=
    fun _ _ hst ↦ finset_prod_anti_of_mem_Icc (fun n ↦ (hq₀ n).le) (fun n ↦ (hq₁ n).le) hst
  refine ⟨⨅ s : Finset ℕ, ∏ n ∈ s, q n, ?_⟩
  rw [HasProd, SummationFilter.unconditional_filter]
  exact tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨s, hs⟩ ↦ hs ▸ Finset.prod_nonneg fun n _ ↦ (hq₀ n).le⟩

private lemma finset_prod_le_exp_neg_sum {q : ℕ → ℝ} (hq₀ : ∀ n, 0 < q n)
    (s : Finset ℕ) :
    ∏ n ∈ s, q n ≤ Real.exp (-∑ n ∈ s, (1 - q n)) := by
  have h1 : ∏ n ∈ s, q n ≤ ∏ n ∈ s, Real.exp (-(1 - q n)) :=
    finset_prod_le_prod_of_nonneg s (fun n _ ↦ (hq₀ n).le) fun n _ ↦ by
      linarith [Real.add_one_le_exp (-(1 - q n))]
  exact h1.trans_eq (by rw [← Real.exp_sum, Finset.sum_neg_distrib])

/-- For a sequence `q : ℕ → ℝ` in `(0, 1)`, the infinite product `∏' n, q n` is strictly positive
if and only if `∑' n, (1 - q n)` converges. -/
lemma summable_one_sub_iff_tprod_pos {q : ℕ → ℝ} (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1) :
    Summable (fun n ↦ 1 - q n) ↔ 0 < ∏' n, q n := by
  have hmult : Multipliable q := multipliable_of_mem_Ioo hq₀ hq₁
  have hhp : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, q n) atTop (𝓝 (∏' n, q n)) := by
    have h := hmult.hasProd
    rwa [HasProd, SummationFilter.unconditional_filter] at h
  have hnonneg : 0 ≤ ∏' n, q n :=
    ge_of_tendsto' hhp fun s ↦ Finset.prod_nonneg fun n _ ↦ (hq₀ n).le
  constructor
  · intro hsum
    have hnorm : Summable fun n ↦ ‖q n - 1‖ := by
      refine hsum.congr fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr (hq₁ n))]
    have hne : ∏' n, (1 + (q n - 1)) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable (fun n ↦ by ring_nf; exact (hq₀ n).ne') hnorm
    have heq : (fun n ↦ 1 + (q n - 1)) = q := funext fun n ↦ by ring
    rw [heq] at hne
    exact lt_of_le_of_ne hnonneg hne.symm
  · intro hpos
    refine summable_of_sum_le (fun n ↦ sub_nonneg.mpr (hq₁ n).le)
      (c := -Real.log (∏' n, q n)) fun s ↦ ?_
    have hprod_ge : ∏' n, q n ≤ ∏ n ∈ s, q n :=
      le_of_tendsto hhp (eventually_atTop.mpr ⟨s, fun _ hst ↦
        finset_prod_anti_of_mem_Icc (fun n ↦ (hq₀ n).le) (fun n ↦ (hq₁ n).le) hst⟩)
    have hlog := Real.log_le_log hpos (hprod_ge.trans (finset_prod_le_exp_neg_sum hq₀ s))
    rw [Real.log_exp] at hlog
    linarith

private lemma tprod_eq_zero_of_not_summable_one_sub {q : ℕ → ℝ}
    (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1) (hns : ¬ Summable fun n ↦ 1 - q n) :
    ∏' n, q n = 0 := by
  have hmult : Multipliable q := multipliable_of_mem_Ioo hq₀ hq₁
  have hhp : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, q n) atTop (𝓝 (∏' n, q n)) := by
    have h := hmult.hasProd
    rwa [HasProd, SummationFilter.unconditional_filter] at h
  have hnonneg : 0 ≤ ∏' n, q n :=
    ge_of_tendsto' hhp fun s ↦ Finset.prod_nonneg fun n _ ↦ (hq₀ n).le
  by_contra hne
  exact hns ((summable_one_sub_iff_tprod_pos hq₀ hq₁).mpr (lt_of_le_of_ne hnonneg (Ne.symm hne)))

private lemma tprod_shift_eq_of_mem_Ioo {q : ℕ → ℝ}
    (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1) (N : ℕ) :
    ∏' n, q n = (∏ n ∈ Finset.range N, q n) * ∏' k, q (N + k) := by
  have hmult : Multipliable q := multipliable_of_mem_Ioo hq₀ hq₁
  have hshift : Multipliable fun k ↦ q (N + k) :=
    multipliable_of_mem_Ioo (fun k ↦ hq₀ (N + k)) (fun k ↦ hq₁ (N + k))
  have hadd : Tendsto (fun K : ℕ ↦ N + K) atTop atTop :=
    (tendsto_add_atTop_nat N).congr fun K ↦ Nat.add_comm K N
  have hlim1 : Tendsto (fun K : ℕ ↦ ∏ n ∈ Finset.range (N + K), q n) atTop (𝓝 (∏' n, q n)) :=
    hmult.hasProd.tendsto_prod_nat.comp hadd
  have hlim2 : Tendsto (fun K : ℕ ↦ (∏ n ∈ Finset.range N, q n) * ∏ k ∈ Finset.range K, q (N + k))
      atTop (𝓝 ((∏ n ∈ Finset.range N, q n) * ∏' k, q (N + k))) :=
    tendsto_const_nhds.mul hshift.hasProd.tendsto_prod_nat
  have heq : (fun K : ℕ ↦ ∏ n ∈ Finset.range (N + K), q n) =
      fun K : ℕ ↦ (∏ n ∈ Finset.range N, q n) * ∏ k ∈ Finset.range K, q (N + k) :=
    funext fun K ↦ Finset.prod_range_add q N K
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private lemma tendsto_tprod_shift_one_of_summable_one_sub {q : ℕ → ℝ}
    (hq₀ : ∀ n, 0 < q n) (hq₁ : ∀ n, q n < 1) (hsum : Summable fun n ↦ 1 - q n) :
    Tendsto (fun N : ℕ ↦ ∏' k, q (N + k)) atTop (𝓝 1) := by
  have hmult : Multipliable q := multipliable_of_mem_Ioo hq₀ hq₁
  have hpos : 0 < ∏' n, q n := (summable_one_sub_iff_tprod_pos hq₀ hq₁).mp hsum
  have hlim : Tendsto (fun N : ℕ ↦ (∏ n ∈ Finset.range N, q n) * ∏' k, q (N + k))
      atTop (𝓝 (∏' n, q n)) := by
    simp_rw [← tprod_shift_eq_of_mem_Ioo hq₀ hq₁]
    exact tendsto_const_nhds
  have hprod_lim : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, q n) atTop (𝓝 (∏' n, q n)) :=
    hmult.hasProd.tendsto_prod_nat
  have hdiv := hlim.div hprod_lim hpos.ne'
  rw [div_self hpos.ne'] at hdiv
  refine hdiv.congr fun N ↦ ?_
  have hfin_ne : ∏ n ∈ Finset.range N, q n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ ↦ (hq₀ n).ne'
  exact mul_div_cancel_left₀ _ hfin_ne

private lemma integrableOn_exp_neg_mul_Ioi {a m : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ a * Real.exp (-a * t)) (Set.Ioi m) :=
  (exp_neg_integrableOn_Ioi m ha).const_mul a

private lemma integral_exp_neg_mul_Ioi {a m : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi m, a * Real.exp (-a * t) = Real.exp (-a * m) := by
  have hderiv : ∀ t ∈ Set.Ici m,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x)) (a * Real.exp (-a * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x)) (-(Real.exp (-a * t) * (-a))) t :=
      ((Real.hasDerivAt_exp (-a * t)).comp t h1).neg
    convert h2 using 1
    ring
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-a * x)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -a * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_Ioi ha) hlim
  simpa using hint

private lemma integral_one_sub_exp_mul_exp_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-a * t)) * (b * Real.exp (-b * t)) = a / (a + b) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ b * Real.exp (-b * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_mul_Ioi hb
  have h2 : IntegrableOn (fun t : ℝ ↦ (b / (a + b)) * ((a + b) * Real.exp (-(a + b) * t)))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi (add_pos ha hb)).const_mul _
  have heq : (fun t : ℝ ↦ (1 - Real.exp (-a * t)) * (b * Real.exp (-b * t))) =
      fun t : ℝ ↦ b * Real.exp (-b * t) -
        (b / (a + b)) * ((a + b) * Real.exp (-(a + b) * t)) := funext fun t ↦ by
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hexp : Real.exp (-(a + b) * t) = Real.exp (-a * t) * Real.exp (-b * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; field_simp [hab]
  rw [heq, integral_sub h1 h2, integral_const_mul (b / (a + b)), integral_exp_neg_mul_Ioi hb,
    integral_exp_neg_mul_Ioi (add_pos ha hb)]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp [hab]
  ring

end InfiniteProductsAndIntegrals

/-! ### Partition Tail Rates, Block Integrals, and Order-Respecting Paths -/

section PartitionDefsAndProperties

variable {ι : Type*}

/-- The tail arrival rate `∑' m, ∑ i ∈ C (n + 1 + m), r i` strictly after block `n`. -/
@[expose] noncomputable def partitionTailRate (r : ι → ℝ) (C : ℕ → Finset ι) (n : ℕ) : ℝ :=
  ∑' m : ℕ, ∑ i ∈ C (n + 1 + m), r i

/-- Definitional equality for `PaperLib.ProbabilityTheory.partitionTailRate`. -/
lemma partitionTailRate_def (r : ι → ℝ) (C : ℕ → Finset ι) (n : ℕ) :
    partitionTailRate r C n = ∑' m : ℕ, ∑ i ∈ C (n + 1 + m), r i := rfl

/-- Single-step block-precedence probability
`q n = ∫ t in Set.Ioi 0, (∏ i ∈ C n, (1 - Real.exp (-r i * t))) * (Λ n * Real.exp (-Λ n * t))`
where `Λ n = partitionTailRate r C n`. -/
@[expose] noncomputable def blockOrderProb (r : ι → ℝ) (C : ℕ → Finset ι) (n : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (∏ i ∈ C n, (1 - Real.exp (-r i * t))) *
      (partitionTailRate r C n * Real.exp (-partitionTailRate r C n * t))

/-- Definitional equality for `PaperLib.ProbabilityTheory.blockOrderProb`. -/
lemma blockOrderProb_def (r : ι → ℝ) (C : ℕ → Finset ι) (n : ℕ) :
    blockOrderProb r C n =
      ∫ t in Set.Ioi (0 : ℝ),
        (∏ i ∈ C n, (1 - Real.exp (-r i * t))) *
          (partitionTailRate r C n * Real.exp (-partitionTailRate r C n * t)) := rfl

/-- A path `f : ι → ℝ` respects the ordered finite-block partition `C : ℕ → Finset ι` eventually if
there exists `N : ℕ` such that for all `n ≥ N`, every element of `C n` precedes every element of
`C (n + 1)` under `f`. -/
@[expose] def RespectsPartitionPath (f : ι → ℝ) (C : ℕ → Finset ι) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ C n, ∀ j ∈ C (n + 1), f i < f j

/-- Unfolding characterization for `PaperLib.ProbabilityTheory.RespectsPartitionPath`. -/
lemma respectsPartitionPath_iff (f : ι → ℝ) (C : ℕ → Finset ι) :
    RespectsPartitionPath f C ↔ ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ C n, ∀ j ∈ C (n + 1), f i < f j :=
  Iff.rfl

/-- For the zero rate family, `partitionTailRate 0 C n = 0`. -/
@[simp]
lemma partitionTailRate_zero (C : ℕ → Finset ι) (n : ℕ) :
    partitionTailRate (0 : ι → ℝ) C n = 0 := by
  simp [partitionTailRate_def]

/-- For the zero rate family, `blockOrderProb 0 C n = 0`. -/
@[simp]
lemma blockOrderProb_zero (C : ℕ → Finset ι) (n : ℕ) :
    blockOrderProb (0 : ι → ℝ) C n = 0 := by
  simp [blockOrderProb_def]

private lemma summable_block_sum {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (N : ℕ) :
    Summable fun m : ℕ ↦ ∑ i ∈ C (N + m), r i := by
  refine summable_of_sum_le (fun m ↦ Finset.sum_nonneg fun i _ ↦ hr₀ i) (c := ∑' i, r i) fun s ↦ ?_
  classical
  have hdisj : (s : Set ℕ).PairwiseDisjoint fun m ↦ C (N + m) := fun a _ b _ hab ↦
    hC_disj (by omega)
  rw [← Finset.sum_biUnion hdisj]
  exact hr.sum_le_tsum _ fun i _ ↦ hr₀ i

/-- Positivity of `partitionTailRate r C n` when rates are positive and summable and `C (n + 1)`
is nonempty. -/
lemma partitionTailRate_pos {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    0 < partitionTailRate r C n := by
  have hsum := summable_block_sum (fun i ↦ (hr_pos i).le) hr hC_disj (n + 1)
  obtain ⟨i₀, hi₀⟩ := hC_ne (n + 1)
  have hle : r i₀ ≤ ∑ i ∈ C (n + 1 + 0), r i :=
    Finset.single_le_sum (fun i _ ↦ (hr_pos i).le) (by simpa using hi₀)
  exact (hr_pos i₀).trans_le (hle.trans (hsum.le_tsum 0 fun m _ ↦
    Finset.sum_nonneg fun i _ ↦ (hr_pos i).le))

private lemma integrableOn_blockOrderProb {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i)
    (s : Finset ι) {Λ : ℝ} (hΛ : 0 < Λ) :
    IntegrableOn (fun t : ℝ ↦
      (∏ i ∈ s, (1 - Real.exp (-r i * t))) * (Λ * Real.exp (-Λ * t))) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_neg_mul_Ioi hΛ).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := le_of_lt ht
  have hp0 : 0 ≤ ∏ i ∈ s, (1 - Real.exp (-r i * t)) :=
    Finset.prod_nonneg fun i _ ↦ by
      rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg (hr_pos i).le ht0)
  have hp1 : ∏ i ∈ s, (1 - Real.exp (-r i * t)) ≤ 1 :=
    finset_prod_le_one_of_Icc s
      (fun i _ ↦ by rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg (hr_pos i).le ht0))
      (fun i _ ↦ sub_le_self 1 (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg (mul_nonneg hp0 (by positivity))]
  exact mul_le_of_le_one_left (by positivity) hp1

/-- Strict positivity `0 < blockOrderProb r C n`. -/
lemma blockOrderProb_pos {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    0 < blockOrderProb r C n := by
  let Λ : ℝ := partitionTailRate r C n
  have hΛ : 0 < Λ := partitionTailRate_pos hr_pos hr hC_ne hC_disj n
  have hint := integrableOn_blockOrderProb hr_pos (C n) hΛ
  rw [blockOrderProb_def]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ by
        rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg (hr_pos i).le ht.le))
      (by positivity)) hint]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦
      (∏ i ∈ C n, (1 - Real.exp (-r i * t))) * (Λ * Real.exp (-Λ * t))) ∩ Set.Ioi (0 : ℝ) := by
    intro t ht
    refine ⟨?_, ht⟩
    rw [Function.mem_support]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) (by positivity)
    have hlt : Real.exp (-r i * t) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [hr_pos i, show (0 : ℝ) < t from ht])
    linarith
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Strict upper bound `blockOrderProb r C n < 1`. -/
lemma blockOrderProb_lt_one {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    blockOrderProb r C n < 1 := by
  classical
  let Λ : ℝ := partitionTailRate r C n
  have hΛ : 0 < Λ := partitionTailRate_pos hr_pos hr hC_ne hC_disj n
  obtain ⟨i₀, hi₀⟩ := hC_ne n
  have hint_lhs := integrableOn_blockOrderProb hr_pos (C n) hΛ
  have hint_rhs : IntegrableOn (fun t : ℝ ↦
      (1 - Real.exp (-r i₀ * t)) * (Λ * Real.exp (-Λ * t))) (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Λ * Real.exp (-Λ * t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_neg_mul_Ioi hΛ
    have h2 : IntegrableOn
        (fun t : ℝ ↦ (Λ / (r i₀ + Λ)) * ((r i₀ + Λ) * Real.exp (-(r i₀ + Λ) * t)))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_neg_mul_Ioi (add_pos (hr_pos i₀) hΛ)).const_mul _
    refine (h1.sub h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    have hab : r i₀ + Λ ≠ 0 := (add_pos (hr_pos i₀) hΛ).ne'
    have hexp : Real.exp (-(r i₀ + Λ) * t) = Real.exp (-r i₀ * t) * Real.exp (-Λ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; field_simp [hab]
  rw [blockOrderProb_def]
  have hle : ∫ t in Set.Ioi (0 : ℝ),
      (∏ i ∈ C n, (1 - Real.exp (-r i * t))) * (Λ * Real.exp (-Λ * t)) ≤
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-r i₀ * t)) * (Λ * Real.exp (-Λ * t)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    have hprod_le : ∏ i ∈ C n, (1 - Real.exp (-r i * t)) ≤ 1 - Real.exp (-r i₀ * t) := by
      rw [← Finset.mul_prod_erase (C n) (fun i ↦ 1 - Real.exp (-r i * t)) hi₀]
      exact mul_le_of_le_one_right
        (by rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg (hr_pos i₀).le ht0))
        (finset_prod_le_one_of_Icc _
          (fun i _ ↦ by rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg (hr_pos i).le ht0))
          (fun i _ ↦ sub_le_self 1 (Real.exp_pos _).le))
    exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
  rw [integral_one_sub_exp_mul_exp_Ioi (hr_pos i₀) hΛ] at hle
  have hlt1 : r i₀ / (r i₀ + Λ) < 1 := (div_lt_one (add_pos (hr_pos i₀) hΛ)).mpr (by linarith)
  exact hle.trans_lt hlt1

end PartitionDefsAndProperties

/-! ### Zero--One Law for Order-Respecting Exponential Partitions -/

section ZeroOneLaw

private lemma hasProd_exp_of_hasSum {κ : Type*} {a : κ → ℝ} {S : ℝ} (h : HasSum a S) :
    HasProd (fun i ↦ Real.exp (a i)) (Real.exp S) := by
  have h1 : Tendsto (fun s : Finset κ ↦ Real.exp (∑ i ∈ s, a i))
      (SummationFilter.unconditional κ).filter (𝓝 (Real.exp S)) :=
    (Real.continuous_exp.tendsto S).comp h
  simpa only [HasProd, Real.exp_sum] using h1

private lemma ae_all_pos_exp {ι Ω : Type*} [Countable ι] {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {r : ι → ℝ} {τ : ι → Ω → ℝ}
    (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P) :
    ∀ᵐ ω ∂P, ∀ i, 0 < τ i ω :=
  ae_all_iff.mpr fun i ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hτ_law i)

private lemma ae_all_pos_pi_exp {κ : Type*} [Fintype κ] {r : κ → ℝ} (hr : ∀ k, 0 < r k) :
    ∀ᵐ y ∂Measure.pi (fun k ↦ expMeasure (r k)), ∀ k, 0 < y k := by
  have : ∀ k, IsProbabilityMeasure (expMeasure (r k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hr k)
  exact ae_all_iff.mpr fun k ↦
    (MeasureTheory.measurePreserving_eval (fun k ↦ expMeasure (r k)) k).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure (r k))

private lemma integral_expMeasure_shift {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    {f : ℝ → ℝ} (hf_zero : ∀ x ≤ m, f x = 0) :
    ∫ x, f x ∂expMeasure r = Real.exp (-r * m) * ∫ u, f (m + u) ∂expMeasure r := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  simp only [smul_eq_mul]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), r * Real.exp (-(r * x)) * f x =
      ∫ x in Set.Ioi m, r * Real.exp (-(r * x)) * f x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxm : m < x
    · have hx0 : (0 : ℝ) < x := lt_of_le_of_lt hm hxm
      simp [hx0, hxm]
    · have hle : x ≤ m := not_lt.mp hxm
      by_cases hx0 : (0 : ℝ) < x
      · simp [hx0, hxm, hf_zero x hle]
      · simp [hx0, hxm]
  rw [hIoi]
  have htrans : ∫ x in Set.Ioi m, r * Real.exp (-(r * x)) * f x =
      ∫ u in Set.Ioi (0 : ℝ), r * Real.exp (-(r * (m + u))) * f (m + u) := by
    have hemb : MeasurableEmbedding (fun u : ℝ ↦ m + u) := measurableEmbedding_addLeft m
    have hmp : MeasurePreserving (fun u : ℝ ↦ m + u) volume volume :=
      measurePreserving_add_left volume m
    have hpre : (fun u : ℝ ↦ m + u) ⁻¹' Set.Ioi m = Set.Ioi (0 : ℝ) := by ext u; simp
    rw [← hpre, ← hmp.setIntegral_preimage_emb hemb]
  rw [htrans]
  have heq : (fun u : ℝ ↦ r * Real.exp (-(r * (m + u))) * f (m + u)) =
      fun u : ℝ ↦ Real.exp (-r * m) * (r * Real.exp (-(r * u)) * f (m + u)) := funext fun u ↦ by
    have hexp : Real.exp (-(r * (m + u))) = Real.exp (-r * m) * Real.exp (-(r * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq, integral_const_mul]

private noncomputable def measurableEquivPiSplitAt {κ : Type*} [DecidableEq κ]
    (a : κ) : (κ → ℝ) ≃ᵐ ℝ × ({j : κ // j ≠ a} → ℝ) where
  toEquiv := Equiv.piSplitAt a (fun _ : κ ↦ ℝ)
  measurable_toFun :=
    (measurable_pi_apply a).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hia : i = a
    · subst hia; simpa using measurable_fst
    · have hcomp : Measurable fun x : ℝ × ({j : κ // j ≠ a} → ℝ) ↦ x.2 ⟨i, hia⟩ :=
        (measurable_pi_apply (⟨i, hia⟩ : {j : κ // j ≠ a})).comp
          (measurable_snd (α := ℝ) (β := {j : κ // j ≠ a} → ℝ))
      simpa [Equiv.piSplitAt, hia] using hcomp

private lemma integral_pi_expMeasure_shift_finset {κ : Type*} [Fintype κ] [DecidableEq κ]
    {r : κ → ℝ} (hr : ∀ i, 0 < r i) {m : ℝ} (hm : 0 ≤ m) {C : ℝ}
    {F : (κ → ℝ) → ℝ} (hF_meas : Measurable F) (hF_bound : ∀ y, ‖F y‖ ≤ C)
    (hF_zero : ∀ y, (∃ i, y i ≤ m) → F y = 0) (s : Finset κ) :
    ∫ y, F y ∂Measure.pi (fun i ↦ expMeasure (r i)) =
      Real.exp (-(∑ i ∈ s, r i) * m) *
        ∫ u, F (fun i ↦ if i ∈ s then m + u i else u i) ∂Measure.pi (fun i ↦ expMeasure (r i)) := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s ha ih =>
    let G : (κ → ℝ) → ℝ := fun u ↦ F (fun i ↦ if i ∈ s then m + u i else u i)
    have hG_meas : Measurable G := by
      refine hF_meas.comp (measurable_pi_iff.mpr fun i ↦ ?_)
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte]; exact measurable_const.add (measurable_pi_apply i)
      · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
    have hG_zero : ∀ u, u a ≤ m → G u = 0 := fun u hua ↦ hF_zero _ ⟨a, by simp [ha, hua]⟩
    rw [Finset.sum_insert ha, neg_add, add_mul, Real.exp_add, mul_comm (Real.exp (-r a * m)),
      mul_assoc, ih hF_meas hF_bound hF_zero]
    congr 1
    let e := measurableEquivPiSplitAt a
    have hmp : MeasurePreserving e (Measure.pi fun i ↦ expMeasure (r i))
        ((expMeasure (r a)).prod (Measure.pi fun j : {j : κ // j ≠ a} ↦ expMeasure (r j.1))) :=
      TauCeti.measurePreserving_piSplitAt (fun i ↦ expMeasure (r i)) a
    have h_eq1 : ∫ u, G u ∂Measure.pi (fun i ↦ expMeasure (r i)) =
        ∫ p : ℝ × ({j : κ // j ≠ a} → ℝ), G (e.symm p)
          ∂((expMeasure (r a)).prod
            (Measure.pi fun j : {j : κ // j ≠ a} ↦ expMeasure (r j.1))) := by
      rw [← hmp.integral_comp e.measurableEmbedding]; simp [G]
    have h_eq2 : ∫ u, F (fun i ↦ if i ∈ insert a s then m + u i else u i)
          ∂Measure.pi (fun i ↦ expMeasure (r i)) =
        ∫ p : ℝ × ({j : κ // j ≠ a} → ℝ), G (e.symm (m + p.1, p.2))
          ∂((expMeasure (r a)).prod
            (Measure.pi fun j : {j : κ // j ≠ a} ↦ expMeasure (r j.1))) := by
      rw [← hmp.integral_comp e.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp [G, e, measurableEquivPiSplitAt]
      congr 1; ext i
      by_cases hia : i = a
      · subst hia; simp [ha, Equiv.piSplitAt]
      · simp [Finset.mem_insert, hia, Equiv.piSplitAt]
    rw [h_eq1, h_eq2]
    have hint1 : Integrable (fun p : ℝ × ({j : κ // j ≠ a} → ℝ) ↦ G (e.symm p))
        ((expMeasure (r a)).prod (Measure.pi fun j : {j : κ // j ≠ a} ↦ expMeasure (r j.1))) :=
      Integrable.of_bound (hG_meas.comp e.symm.measurable).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p ↦ hF_bound _)
    have hint2 : Integrable (fun p : ℝ × ({j : κ // j ≠ a} → ℝ) ↦ G (e.symm (m + p.1, p.2)))
        ((expMeasure (r a)).prod (Measure.pi fun j : {j : κ // j ≠ a} ↦ expMeasure (r j.1))) :=
      Integrable.of_bound (hG_meas.comp (e.symm.measurable.comp
        ((measurable_const.add measurable_fst).prodMk measurable_snd))).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p ↦ hF_bound _)
    rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_)
    refine integral_expMeasure_shift (hr a) hm fun x hxm ↦ hG_zero _ ?_
    simpa [e, measurableEquivPiSplitAt, Equiv.piSplitAt] using hxm

private lemma integral_pi_expMeasure_exp_neg_mul_sup {κ : Type*} [Fintype κ] [Nonempty κ]
    {r : κ → ℝ} (hr : ∀ i, 0 < r i) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ u, Real.exp (-Λ * Finset.univ.sup' Finset.univ_nonempty u)
      ∂Measure.pi (fun i ↦ expMeasure (r i)) =
      ∫ t in Set.Ioi (0 : ℝ), (∏ i, (1 - Real.exp (-r i * t))) * (Λ * Real.exp (-Λ * t)) := by
  classical
  have : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  let ν : Measure (κ → ℝ) := Measure.pi (fun i ↦ expMeasure (r i))
  let μ_t : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let E : Set ((κ → ℝ) × ℝ) := {p | ∀ i : κ, p.1 i < p.2}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ i : κ, {p : (κ → ℝ) × ℝ | p.1 i < p.2} := by ext p; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  let Φ : (κ → ℝ) × ℝ → ℝ := E.indicator fun p ↦ Λ * Real.exp (-Λ * p.2)
  have hΦ_meas : Measurable Φ :=
    ((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_snd))).indicator hE_meas)
  have hΦ_int : Integrable Φ (ν.prod μ_t) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    have hle : ∀ p : (κ → ℝ) × ℝ, (‖Φ p‖ₑ) ≤ ENNReal.ofReal (Λ * Real.exp (-Λ * p.2)) := by
      intro p; by_cases hp : p ∈ E
      · simp only [Φ, hp, Set.indicator_of_mem,
          Real.eNorm_eq_ofReal (by positivity : 0 ≤ Λ * Real.exp (-Λ * p.2)), le_rfl]
      · simp [Φ, hp]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    have hm_bound : AEMeasurable
        (fun p : (κ → ℝ) × ℝ ↦ ENNReal.ofReal (Λ * Real.exp (-Λ * p.2))) (ν.prod μ_t) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_snd (α := κ → ℝ) (β := ℝ)))))).aemeasurable
    rw [lintegral_prod_symm _ hm_bound]
    simp only [lintegral_const, measure_univ, mul_one]
    have hfin := (integrableOn_exp_neg_mul_Ioi (m := 0) hΛ).2
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal (by positivity)]
  have h_lhs : ∫ u, Real.exp (-Λ * Finset.univ.sup' Finset.univ_nonempty u) ∂ν =
      ∫ u, ∫ t, Φ (u, t) ∂μ_t ∂ν := by
    refine integral_congr_ae ((ae_all_pos_pi_exp hr).mono fun u hu ↦ ?_)
    dsimp only
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty u
    let i₀ : κ := Classical.arbitrary κ
    have hM0 : 0 ≤ M := le_trans (hu i₀).le (Finset.le_sup' u (Finset.mem_univ i₀))
    rw [← integral_exp_neg_mul_Ioi hΛ]
    change ∫ t in Set.Ioi M, Λ * Real.exp (-Λ * t) = ∫ t in Set.Ioi (0 : ℝ), Φ (u, t)
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht0 : (0 : ℝ) < t
    · by_cases hMt : M < t
      · have hall : (u, t) ∈ E := fun i ↦ lt_of_le_of_lt (Finset.le_sup' u (Finset.mem_univ i)) hMt
        simp [Φ, ht0, hMt, hall]
      · have hnot : (u, t) ∉ E :=
          fun hall ↦ hMt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hall i)
        simp [Φ, ht0, hMt, hnot]
    · have hnotM : ¬ M < t := not_lt.mpr ((not_lt.mp ht0).trans hM0)
      simp [Φ, ht0, hnotM]
  rw [h_lhs, integral_integral_swap (f := fun u t ↦ Φ (u, t)) hΦ_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := le_of_lt ht
  have hslice : (fun u : κ → ℝ ↦ Φ (u, t)) =
      (Set.univ.pi fun _ : κ ↦ Set.Iio t).indicator (fun _ ↦ Λ * Real.exp (-Λ * t)) := by
    ext u; by_cases hu : ∀ i : κ, u i < t
    · have hp : (u, t) ∈ E := hu
      have hpi : u ∈ Set.univ.pi fun _ : κ ↦ Set.Iio t := fun i _ ↦ hu i
      simp [Φ, hp, hpi]
    · have hp : (u, t) ∉ E := hu
      have hpi : u ∉ Set.univ.pi fun _ : κ ↦ Set.Iio t := fun h ↦ hu fun i ↦ h i (Set.mem_univ i)
      simp [Φ, hp, hpi]
  rw [hslice, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio),
    integral_const, smul_eq_mul]
  congr 1
  rw [measureReal_def, Measure.restrict_apply_univ, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIio_eq : expMeasure (r i) (Set.Iio t) = expMeasure (r i) (Set.Iic t) := by
    rw [← Set.Iic_sdiff_right, measure_sdiff_null (measure_singleton t)]
  simp [hIio_eq, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq (hr i) t, ht0]

private def K_part {ι : Type*} [DecidableEq ι] (C : ℕ → Finset ι) (n : ℕ) : Finset ι :=
  (Finset.range n).biUnion C

private def L_part {ι : Type*} (C : ℕ → Finset ι) (n : ℕ) : Set ι :=
  ⋃ m : ℕ, (C (n + m) : Set ι)

private noncomputable def tailRateFrom {ι : Type*} (r : ι → ℝ) (C : ℕ → Finset ι) (n : ℕ) : ℝ :=
  ∑' m : ℕ, ∑ i ∈ C (n + m), r i

private noncomputable def maxFinsetOrZero {κ : Type*} [Fintype κ] (y : κ → ℝ) : ℝ := by
  classical
  exact if h : Nonempty κ then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) y else 0

private lemma measurable_maxFinsetOrZero {κ : Type*} [Fintype κ] :
    Measurable (maxFinsetOrZero : (κ → ℝ) → ℝ) := by
  classical
  unfold maxFinsetOrZero
  split_ifs with h
  · refine measurable_of_Iic fun a ↦ ?_
    have heq : (fun y : κ → ℝ ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) y) ⁻¹'
        Set.Iic a = ⋂ i : κ, {y : κ → ℝ | y i ≤ a} := by
      ext y; simp [Finset.sup'_le_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  · exact measurable_const

private lemma maxFinsetOrZero_nonneg {κ : Type*} [Fintype κ]
    {y : κ → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ maxFinsetOrZero y := by
  classical
  unfold maxFinsetOrZero
  split_ifs with h
  · obtain ⟨i₀⟩ := h
    exact le_trans (hy i₀) (Finset.le_sup' y (Finset.mem_univ i₀))
  · exact le_rfl

private lemma disjoint_K_part_L_part {ι : Type*} [DecidableEq ι] {C : ℕ → Finset ι}
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    Disjoint (K_part C n : Set ι) (L_part C n) := by
  rw [Set.disjoint_left]
  intro i hiK hiL
  rw [Finset.mem_coe, K_part, Finset.mem_biUnion] at hiK
  rcases hiK with ⟨k, hk, hik⟩
  rw [L_part, Set.mem_iUnion] at hiL
  rcases hiL with ⟨m, him⟩
  exact Finset.disjoint_left.mp (hC_disj (by have := Finset.mem_range.mp hk; omega)) hik him

private lemma disjoint_K_part_block {ι : Type*} [DecidableEq ι] {C : ℕ → Finset ι}
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    Disjoint (K_part C n) (C n) := by
  rw [Finset.disjoint_left]
  intro i hiK hiC
  rw [K_part, Finset.mem_biUnion] at hiK
  rcases hiK with ⟨k, hk, hik⟩
  exact Finset.disjoint_left.mp (hC_disj (by have := Finset.mem_range.mp hk; omega)) hik hiC

private lemma mem_K_part_succ_of_mem_K_part {ι : Type*} [DecidableEq ι] {C : ℕ → Finset ι}
    {n : ℕ} {i : ι} (hi : i ∈ K_part C n) : i ∈ K_part C (n + 1) := by
  rw [K_part, Finset.mem_biUnion] at hi ⊢
  rcases hi with ⟨k, hk, hik⟩
  exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hik⟩

private lemma mem_K_part_succ_of_mem_block {ι : Type*} [DecidableEq ι] {C : ℕ → Finset ι}
    {n : ℕ} {i : ι} (hi : i ∈ C n) : i ∈ K_part C (n + 1) :=
  Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hi⟩

private lemma mem_K_part_succ_iff {ι : Type*} [DecidableEq ι] {C : ℕ → Finset ι}
    {n : ℕ} {i : ι} : i ∈ K_part C (n + 1) ↔ i ∈ K_part C n ∨ i ∈ C n := by
  simp only [K_part, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨k, hlt | rfl, hik⟩
    · exact Or.inl ⟨k, hlt, hik⟩
    · exact Or.inr hik
  · rintro (⟨k, hlt, hik⟩ | hik)
    · exact ⟨k, Or.inl hlt, hik⟩
    · exact ⟨n, Or.inr rfl, hik⟩

private lemma tailRateFrom_eq_add {ι : Type*} {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    tailRateFrom r C n = (∑ i ∈ C n, r i) + partitionTailRate r C n := by
  have hsum := summable_block_sum hr₀ hr hC_disj n
  rw [tailRateFrom, hsum.tsum_eq_zero_add]
  simp only [Nat.add_zero, partitionTailRate_def]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hidx : n + (m + 1) = n + 1 + m := by omega
  rw [hidx]

private noncomputable def equivSigmaBlockL {ι : Type*} {C : ℕ → Finset ι}
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    ((m : ℕ) × C (n + m)) ≃ L_part C n where
  toFun p := ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩
  invFun j := ⟨(Set.mem_iUnion.mp j.2).choose, ⟨j.1, (Set.mem_iUnion.mp j.2).choose_spec⟩⟩
  left_inv := by
    rintro ⟨m, ⟨i, hi⟩⟩
    have hm : (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨m, hi⟩ : i ∈ L_part C n)).choose = m := by
      by_contra hne
      have hi' := (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨m, hi⟩ : i ∈ L_part C n)).choose_spec
      exact Finset.disjoint_left.mp (hC_disj (by omega : n + _ ≠ n + m)) hi' hi
    have hsub : ∀ {a b : ℕ}, a = b → ∀ (x : C (n + a)) (y : C (n + b)),
        (x : ι) = y → x ≍ y := by
      rintro a _ rfl ⟨x, hx⟩ ⟨y, hy⟩ rfl; rfl
    exact Sigma.ext hm (hsub hm _ _ rfl)
  right_inv j := Subtype.ext rfl

private lemma hasSum_L_part_rate {ι : Type*} {r : ι → ℝ} (hr : Summable r)
    {C : ℕ → Finset ι} (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ) :
    HasSum (fun j : L_part C n ↦ r j.1) (tailRateFrom r C n) := by
  let e := equivSigmaBlockL hC_disj n
  rw [← e.hasSum_iff]
  have hsumm_sig : Summable fun p : (m : ℕ) × C (n + m) ↦ r (e p).1 :=
    e.summable_iff.mpr (hr.comp_injective Subtype.val_injective)
  have htsum : (∑' p : (m : ℕ) × C (n + m), r (e p).1) = tailRateFrom r C n := by
    rw [hsumm_sig.tsum_sigma' fun m ↦ hsumm_sig.sigma_factor m]
    refine tsum_congr fun m ↦ ?_
    dsimp [e, equivSigmaBlockL]
    rw [tsum_fintype, Finset.sum_coe_sort]
  rw [← htsum]
  exact hsumm_sig.hasSum

private lemma measureReal_tail_gt {ι Ω : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n))
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_indep : iIndepFun τ P) (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∀ j ∈ L_part C n, t < τ j ω} = Real.exp (-tailRateFrom r C n * t) := by
  have : ∀ j : L_part C n, IsProbabilityMeasure (expMeasure (r j.1)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hr_pos j.1)
  have hlaw_L : HasLaw (fun ω (j : L_part C n) ↦ τ j.1 ω)
      (Measure.infinitePi fun j : L_part C n ↦ expMeasure (r j.1)) P :=
    (hτ_indep.precomp Subtype.val_injective).hasLaw_infinitePi (fun j : L_part C n ↦ hτ_law j.1)
      (measurable_pi_iff.mpr fun j : L_part C n ↦ hτ_meas j.1).aemeasurable
  have hpre : {ω | ∀ j ∈ L_part C n, t < τ j ω} =
      (fun ω (j : L_part C n) ↦ τ j.1 ω) ⁻¹' (Set.univ.pi fun _ : L_part C n ↦ Set.Ioi t) := by
    ext ω; simp
  have hmap : Measure.map (fun ω (j : L_part C n) ↦ τ j.1 ω) P =
      Measure.infinitePi fun j : L_part C n ↦ expMeasure (r j.1) := hlaw_L.map_eq
  rw [measureReal_def, hpre,
    ← Measure.map_apply (measurable_pi_iff.mpr fun j : L_part C n ↦ hτ_meas j.1)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
    hmap, Measure.infinitePi_pi_univ (fun j : L_part C n ↦ expMeasure (r j.1))
      (fun _ ↦ measurableSet_Ioi)]
  have hsum_neg : HasSum (fun j : L_part C n ↦ -r j.1 * t) (-tailRateFrom r C n * t) := by
    convert (hasSum_L_part_rate hr hC_disj n).mul_right (-t) using 1
    · ext j; ring
    · ring
  have hprod_enn : HasProd (fun j : L_part C n ↦ ENNReal.ofReal (Real.exp (-r j.1 * t)))
      (ENNReal.ofReal (Real.exp (-tailRateFrom r C n * t))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp (hasProd_exp_of_hasSum hsum_neg)).congr
      fun s ↦ ?_
    simp [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
  have hterm : (fun j : L_part C n ↦ expMeasure (r j.1) (Set.Ioi t)) =
      fun j : L_part C n ↦ ENNReal.ofReal (Real.exp (-r j.1 * t)) := by
    ext j
    rw [TauCeti.Probability.measure_Ioi_expMeasure (hr_pos j.1) t, ite_eq_left ht]
    ring_nf
  rw [hterm, hprod_enn.tprod_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private def prefixOrderedEvent {ι Ω : Type*} [DecidableEq ι] (C : ℕ → Finset ι) (τ : ι → Ω → ℝ)
    (n : ℕ) (S : Set (K_part C n → ℝ)) : Set Ω :=
  {ω | (fun i : K_part C n ↦ τ i.1 ω) ∈ S ∧ ∀ i ∈ K_part C n, ∀ j ∈ L_part C n, τ i ω < τ j ω}

private lemma measureReal_prefixOrderedEvent {ι Ω : Type*} [Countable ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n))
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_indep : iIndepFun τ P) (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P)
    (n : ℕ) {S : Set (K_part C n → ℝ)} (hS : MeasurableSet S) :
    P.real (prefixOrderedEvent C τ n S) =
      ∫ y in S, Real.exp (-tailRateFrom r C n * maxFinsetOrZero y)
        ∂(P.map fun ω (i : K_part C n) ↦ τ i.1 ω) := by
  classical
  let XK : Ω → K_part C n → ℝ := fun ω i ↦ τ i.1 ω
  let XL : Ω → L_part C n → ℝ := fun ω j ↦ τ j.1 ω
  have hXK_meas : Measurable XK := measurable_pi_iff.mpr fun i ↦ hτ_meas i.1
  have hXL_meas : Measurable XL := measurable_pi_iff.mpr fun j ↦ hτ_meas j.1
  have hind : IndepFun XK XL P :=
    hτ_indep.indepFun_set (K_part C n : Set ι) (L_part C n) (disjoint_K_part_L_part hC_disj n)
      hτ_meas
  let B : Set ((K_part C n → ℝ) × (L_part C n → ℝ)) :=
    {p | p.1 ∈ S ∧ 0 ≤ maxFinsetOrZero p.1 ∧ ∀ j : L_part C n, maxFinsetOrZero p.1 < p.2 j}
  have hB_meas : MeasurableSet B := by
    have heq : B = ((Prod.fst ⁻¹' S) ∩ {p | 0 ≤ maxFinsetOrZero p.1}) ∩
        ⋂ j : L_part C n, {p : (K_part C n → ℝ) × (L_part C n → ℝ) |
          maxFinsetOrZero p.1 < p.2 j} := by
      ext p; simp [B, and_assoc]
    rw [heq]
    exact ((hS.preimage measurable_fst).inter
      (measurableSet_le measurable_const (measurable_maxFinsetOrZero.comp measurable_fst))).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_lt
        (measurable_maxFinsetOrZero.comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd))
  have hae_pos := ae_all_pos_exp hτ_law
  have hpre_ae : prefixOrderedEvent C τ n S =ᵐ[P] (fun ω ↦ (XK ω, XL ω)) ⁻¹' B := by
    refine hae_pos.mono fun ω hω ↦ ?_
    have hm0 : 0 ≤ maxFinsetOrZero (XK ω) := maxFinsetOrZero_nonneg fun i ↦ (hω i.1).le
    dsimp only [prefixOrderedEvent, B, XK, XL, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, hm0, fun j ↦ ?_⟩
      dsimp only [maxFinsetOrZero]
      split_ifs with hne
      · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ h2 i.1 i.2 j.1 j.2
      · exact hω j.1
    · rintro ⟨h1, _, h2⟩
      refine ⟨h1, fun i hi j hj ↦ ?_⟩
      have hm_lt := h2 ⟨j, hj⟩
      dsimp only [maxFinsetOrZero] at hm_lt
      rw [dite_eq_left (⟨⟨i, hi⟩⟩ : Nonempty (K_part C n))] at hm_lt
      exact lt_of_le_of_lt (Finset.le_sup' (XK ω) (Finset.mem_univ ⟨i, hi⟩)) hm_lt
  have hprod_law : P.map (fun ω ↦ (XK ω, XL ω)) = (P.map XK).prod (P.map XL) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXK_meas.aemeasurable hXL_meas.aemeasurable).mp hind
  have hmeas_eq : P.real (prefixOrderedEvent C τ n S) =
      (∫⁻ y, (P.map XL) (Prod.mk y ⁻¹' B) ∂(P.map XK)).toReal := by
    rw [measureReal_def, measure_congr hpre_ae,
      ← Measure.map_apply (hXK_meas.prodMk hXL_meas) hB_meas, hprod_law,
      Measure.prod_apply hB_meas]
  have hae_XK : ∀ᵐ y ∂(P.map XK), 0 ≤ maxFinsetOrZero y := by
    rw [ae_map_iff hXK_meas.aemeasurable
      (measurableSet_le measurable_const measurable_maxFinsetOrZero)]
    exact hae_pos.mono fun ω hω ↦ maxFinsetOrZero_nonneg fun i ↦ (hω i.1).le
  have hfiber : ∀ᵐ y ∂(P.map XK),
      (P.map XL) (Prod.mk y ⁻¹' B) =
        ENNReal.ofReal (S.indicator
          (fun z ↦ Real.exp (-tailRateFrom r C n * maxFinsetOrZero z)) y) := by
    refine hae_XK.mono fun y hy0 ↦ ?_
    by_cases hyS : y ∈ S
    · have hpre_y : Prod.mk y ⁻¹' B =
          ⋂ j : L_part C n, {z : L_part C n → ℝ | maxFinsetOrZero y < z j} := by
        ext z; simp [B, hyS, hy0]
      rw [hpre_y, Measure.map_apply hXL_meas
        (MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j))]
      have hmt := measureReal_tail_gt hr_pos hr hC_disj hτ_meas hτ_indep hτ_law n hy0
      have hpre_eq : XL ⁻¹' (⋂ j : L_part C n, {z : L_part C n → ℝ | maxFinsetOrZero y < z j}) =
          {ω | ∀ j ∈ L_part C n, maxFinsetOrZero y < τ j ω} := by ext ω; simp [XL]
      rw [← hpre_eq, measureReal_def] at hmt
      have hmt' := congrArg ENNReal.ofReal hmt
      rw [ENNReal.ofReal_toReal (measure_ne_top P _)] at hmt'
      rw [hmt', Set.indicator_of_mem hyS]
    · have hpre_y : Prod.mk y ⁻¹' B = ∅ := by ext z; simp [B, hyS]
      rw [hpre_y, measure_empty, Set.indicator_of_notMem hyS, ENNReal.ofReal_zero]
  rw [hmeas_eq, lintegral_congr_ae hfiber]
  let g : (K_part C n → ℝ) → ℝ :=
    S.indicator fun z ↦ Real.exp (-tailRateFrom r C n * maxFinsetOrZero z)
  have hg_meas : Measurable g :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_maxFinsetOrZero)).indicator hS
  have hg_nonneg : ∀ᵐ y ∂(P.map XK), 0 ≤ g y :=
    Filter.Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) y
  rw [← integral_eq_lintegral_of_nonneg_ae hg_nonneg hg_meas.aestronglyMeasurable,
    integral_indicator hS]

private def liftPrefixSet {ι : Type*} [DecidableEq ι] (C : ℕ → Finset ι) (n : ℕ)
    (S : Set (K_part C n → ℝ)) : Set (K_part C (n + 1) → ℝ) :=
  {y | (fun i : K_part C n ↦ y ⟨i.1, mem_K_part_succ_of_mem_K_part i.2⟩) ∈ S ∧
    ∀ i ∈ K_part C n, ∀ k ∈ C n, ∀ (hi : i ∈ K_part C (n + 1)) (hk : k ∈ K_part C (n + 1)),
      y ⟨i, hi⟩ < y ⟨k, hk⟩}

private lemma measurableSet_liftPrefixSet {ι : Type*} [DecidableEq ι] (C : ℕ → Finset ι) (n : ℕ)
    {S : Set (K_part C n → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (liftPrefixSet C n S) := by
  have hproj : Measurable (fun (y : K_part C (n + 1) → ℝ) (i : K_part C n) ↦
      y ⟨i.1, mem_K_part_succ_of_mem_K_part i.2⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have heq : liftPrefixSet C n S =
      ((fun y (i : K_part C n) ↦ y ⟨i.1, mem_K_part_succ_of_mem_K_part i.2⟩) ⁻¹' S) ∩
        ⋂ (i : K_part C n) (k : C n),
          {y : K_part C (n + 1) → ℝ |
            y ⟨i.1, mem_K_part_succ_of_mem_K_part i.2⟩ <
              y ⟨k.1, mem_K_part_succ_of_mem_block k.2⟩} := by
    ext y
    simp only [liftPrefixSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Subtype.forall]
    tauto
  rw [heq]
  exact (hproj hS).inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

private lemma prefixOrderedEvent_inter_step_eq {ι Ω : Type*} [DecidableEq ι] (C : ℕ → Finset ι)
    (τ : ι → Ω → ℝ) (n : ℕ) (S : Set (K_part C n → ℝ)) :
    prefixOrderedEvent C τ n S ∩
        {ω | ∀ i ∈ C n, ∀ j ∈ L_part C (n + 1), τ i ω < τ j ω} =
      prefixOrderedEvent C τ (n + 1) (liftPrefixSet C n S) := by
  ext ω
  simp only [prefixOrderedEvent, liftPrefixSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hS, hKL⟩, hCL⟩
    refine ⟨⟨hS, fun i hi k hk _ _ ↦ hKL i hi k (Set.mem_iUnion.mpr ⟨0, by simpa using hk⟩)⟩, ?_⟩
    intro i hi j hj
    rcases mem_K_part_succ_iff.mp hi with hiK | hiC
    · refine hKL i hiK j ?_
      rcases Set.mem_iUnion.mp hj with ⟨m, hjm⟩
      have hidx : n + 1 + m = n + (m + 1) := by omega
      rw [hidx] at hjm
      exact Set.mem_iUnion.mpr ⟨m + 1, hjm⟩
    · exact hCL i hiC j hj
  · rintro ⟨⟨hS, hKC⟩, hK1L⟩
    refine ⟨⟨hS, fun i hi j hj ↦ ?_⟩, fun i hi j hj ↦ hK1L i (mem_K_part_succ_of_mem_block hi) j hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨_ | m, hjm⟩
    · simp only [Nat.add_zero] at hjm
      exact hKC i hi j hjm (mem_K_part_succ_of_mem_K_part hi) (mem_K_part_succ_of_mem_block hjm)
    · have hidx : n + (m + 1) = n + 1 + m := by omega
      rw [hidx] at hjm
      exact hK1L i (mem_K_part_succ_of_mem_K_part hi) j (Set.mem_iUnion.mpr ⟨m, hjm⟩)

private def joinKC {ι : Type*} [DecidableEq ι] (C : ℕ → Finset ι) (n : ℕ)
    (p : (K_part C n → ℝ) × (C n → ℝ)) (i : K_part C (n + 1)) : ℝ :=
  if hi : i.1 ∈ K_part C n then p.1 ⟨i.1, hi⟩
  else p.2 ⟨i.1, (mem_K_part_succ_iff.mp i.2).resolve_left hi⟩

private lemma measurable_joinKC {ι : Type*} [DecidableEq ι] (C : ℕ → Finset ι) (n : ℕ) :
    Measurable (joinKC C n) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [joinKC]; split_ifs with hi
  · exact (measurable_pi_apply (⟨i.1, hi⟩ : K_part C n)).comp measurable_fst
  · exact (measurable_pi_apply
      (⟨i.1, (mem_K_part_succ_iff.mp i.2).resolve_left hi⟩ : C n)).comp measurable_snd

private lemma maxFinsetOrZero_joinKC_of_mem {ι : Type*} [DecidableEq ι] {C : ℕ → Finset ι}
    (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n)) (n : ℕ)
    {y₁ : K_part C n → ℝ} {y₂ : C n → ℝ}
    (hlt : ∀ (i : K_part C n) (k : C n), y₁ i < y₂ k) :
    maxFinsetOrZero (joinKC C n (y₁, y₂)) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (hC_ne n).to_subtype) y₂ := by
  classical
  have : Nonempty (C n) := (hC_ne n).to_subtype
  have hne_K1 : Nonempty (K_part C (n + 1)) :=
    ⟨⟨(hC_ne n).choose, mem_K_part_succ_of_mem_block (hC_ne n).choose_spec⟩⟩
  dsimp only [maxFinsetOrZero]
  rw [dite_eq_left hne_K1]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    dsimp only [joinKC]; split_ifs with hi
    · obtain ⟨k₀⟩ := ‹Nonempty (C n)›
      exact (hlt ⟨i.1, hi⟩ k₀).le.trans (Finset.le_sup' y₂ (Finset.mem_univ k₀))
    · exact Finset.le_sup' y₂ (Finset.mem_univ _)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hk_not_K : k.1 ∉ K_part C n :=
      Finset.disjoint_right.mp (disjoint_K_part_block hC_disj n) k.2
    have hval : joinKC C n (y₁, y₂) ⟨k.1, mem_K_part_succ_of_mem_block k.2⟩ = y₂ k := by
      dsimp only [joinKC]; exact dite_eq_right fun h ↦ (hk_not_K h).elim
    rw [← hval]
    exact Finset.le_sup' (joinKC C n (y₁, y₂)) (Finset.mem_univ _)

private lemma measureReal_prefixOrderedEvent_step {ι Ω : Type*} [Countable ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n))
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_indep : iIndepFun τ P) (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P)
    (n : ℕ) {S : Set (K_part C n → ℝ)} (hS : MeasurableSet S) :
    P.real (prefixOrderedEvent C τ n S ∩
        {ω | ∀ i ∈ C n, ∀ j ∈ L_part C (n + 1), τ i ω < τ j ω}) =
      P.real (prefixOrderedEvent C τ n S) * blockOrderProb r C n := by
  classical
  have : Nonempty (C n) := (hC_ne n).to_subtype
  have : ∀ k : C n, IsProbabilityMeasure (expMeasure (r k.1)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hr_pos k.1)
  rw [prefixOrderedEvent_inter_step_eq,
    measureReal_prefixOrderedEvent hr_pos hr hC_disj hτ_meas hτ_indep hτ_law (n + 1)
      (measurableSet_liftPrefixSet C n hS),
    measureReal_prefixOrderedEvent hr_pos hr hC_disj hτ_meas hτ_indep hτ_law n hS]
  let XK : Ω → K_part C n → ℝ := fun ω i ↦ τ i.1 ω
  let XC : Ω → C n → ℝ := fun ω k ↦ τ k.1 ω
  have hXK_meas : Measurable XK := measurable_pi_iff.mpr fun i ↦ hτ_meas i.1
  have hXC_meas : Measurable XC := measurable_pi_iff.mpr fun k ↦ hτ_meas k.1
  have hind_KC : IndepFun XK XC P :=
    hτ_indep.indepFun_finset (K_part C n) (C n) (disjoint_K_part_block hC_disj n) hτ_meas
  have hXC_law : P.map XC = Measure.pi fun k : C n ↦ expMeasure (r k.1) := by
    rw [(hτ_indep.precomp Subtype.val_injective).map_fun_eq_pi_map
      fun k : C n ↦ (hτ_meas k.1).aemeasurable]
    exact congr_arg Measure.pi (funext fun k ↦ (hτ_law k.1).map_eq)
  let μK : Measure (K_part C n → ℝ) := P.map XK
  let νC : Measure (C n → ℝ) := Measure.pi fun k : C n ↦ expMeasure (r k.1)
  have hmap_K1 : P.map (fun ω (i : K_part C (n + 1)) ↦ τ i.1 ω) =
      (μK.prod νC).map (joinKC C n) := by
    dsimp only [μK, νC]
    rw [← hXC_law, ← (indepFun_iff_map_prod_eq_prod_map_map hXK_meas.aemeasurable
      hXC_meas.aemeasurable).mp hind_KC, Measure.map_map (measurable_joinKC C n)
      (hXK_meas.prodMk hXC_meas)]
    congr 1; ext ω i; simp only [Function.comp_apply, joinKC, XK, XC]; split_ifs <;> rfl
  let Ψ : (K_part C n → ℝ) × (C n → ℝ) → ℝ := fun p ↦
    (liftPrefixSet C n S).indicator
      (fun y ↦ Real.exp (-partitionTailRate r C n * max (maxFinsetOrZero y) 0)) (joinKC C n p)
  have h_eq_prod : ∫ y in liftPrefixSet C n S,
        Real.exp (-tailRateFrom r C (n + 1) * maxFinsetOrZero y)
        ∂(P.map fun ω (i : K_part C (n + 1)) ↦ τ i.1 ω) =
      ∫ p : (K_part C n → ℝ) × (C n → ℝ), Ψ p ∂(μK.prod νC) := by
    have hae_K1 : ∀ᵐ y ∂(P.map fun ω (i : K_part C (n + 1)) ↦ τ i.1 ω), 0 ≤ maxFinsetOrZero y := by
      rw [ae_map_iff (measurable_pi_iff.mpr fun i : K_part C (n + 1) ↦ hτ_meas i.1).aemeasurable
        (measurableSet_le measurable_const measurable_maxFinsetOrZero)]
      exact (ae_all_pos_exp hτ_law).mono fun ω hω ↦ maxFinsetOrZero_nonneg fun i ↦ (hω i.1).le
    rw [← integral_indicator (measurableSet_liftPrefixSet C n hS)]
    have hcongr_K1 : (liftPrefixSet C n S).indicator
          (fun y ↦ Real.exp (-tailRateFrom r C (n + 1) * maxFinsetOrZero y)) =ᵐ[
            P.map fun ω (i : K_part C (n + 1)) ↦ τ i.1 ω]
        (liftPrefixSet C n S).indicator
          (fun y ↦ Real.exp (-partitionTailRate r C n * max (maxFinsetOrZero y) 0)) := by
      refine hae_K1.mono fun y hy0 ↦ ?_
      by_cases hy : y ∈ liftPrefixSet C n S
      · simp only [hy, Set.indicator_of_mem, max_eq_left hy0]
        rfl
      · simp [hy]
    rw [integral_congr_ae hcongr_K1, hmap_K1]
    have hmeas_ind : Measurable ((liftPrefixSet C n S).indicator
        (fun z ↦ Real.exp (-partitionTailRate r C n * max (maxFinsetOrZero z) 0))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_maxFinsetOrZero.max measurable_const))).indicator
          (measurableSet_liftPrefixSet C n hS)
    rw [integral_map (measurable_joinKC C n).aemeasurable hmeas_ind.aestronglyMeasurable]
  have hae_μK_pos : ∀ᵐ y₁ ∂μK, ∀ i : K_part C n, 0 < y₁ i := by
    rw [ae_all_iff]; intro i
    rw [ae_map_iff hXK_meas.aemeasurable
      (measurableSet_lt measurable_const (measurable_pi_apply i))]
    exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hτ_law i.1)
  have hae_νC : ∀ᵐ y₂ ∂νC, ∀ k : C n, 0 < y₂ k := ae_all_pos_pi_exp fun k : C n ↦ hr_pos k.1
  have hΨ_int : Integrable Ψ (μK.prod νC) := by
    refine Integrable.of_bound
      (((Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_maxFinsetOrZero.max measurable_const))).indicator
          (measurableSet_liftPrefixSet C n hS)).comp (measurable_joinKC C n)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)]
    by_cases hp : joinKC C n p ∈ liftPrefixSet C n S
    · simp only [hp, Set.indicator_of_mem, Real.exp_le_one_iff]
      have hΛ0 : 0 ≤ partitionTailRate r C n :=
        (partitionTailRate_pos hr_pos hr hC_ne hC_disj n).le
      nlinarith [le_max_right (maxFinsetOrZero (joinKC C n p)) 0]
    · simp [hp]
  rw [h_eq_prod, integral_prod _ hΨ_int, ← integral_indicator hS, ← integral_mul_const]
  refine integral_congr_ae (hae_μK_pos.mono fun y₁ hy₁_pos ↦ ?_)
  have hy₁0 : 0 ≤ maxFinsetOrZero y₁ := maxFinsetOrZero_nonneg fun i ↦ (hy₁_pos i).le
  by_cases hy₁S : y₁ ∈ S
  · simp only [Set.indicator_of_mem hy₁S]
    let m : ℝ := maxFinsetOrZero y₁
    let F : (C n → ℝ) → ℝ := {z : C n → ℝ | ∀ k : C n, m < z k}.indicator
      fun z ↦ Real.exp (-partitionTailRate r C n * Finset.univ.sup' Finset.univ_nonempty z)
    have hF_meas : Measurable F := by
      have hset : {z : C n → ℝ | ∀ k : C n, m < z k} =
          ⋂ k : C n, {z : C n → ℝ | m < z k} := by ext z; simp
      rw [show F = (⋂ k : C n, {z : C n → ℝ | m < z k}).indicator
        (fun z ↦ Real.exp (-partitionTailRate r C n * Finset.univ.sup' Finset.univ_nonempty z)) by
          rw [← hset]]
      have hsup_meas : Measurable (fun z : C n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) := by
        refine measurable_of_Iic fun a ↦ ?_
        have heq : (fun z : C n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) ⁻¹' Set.Iic a =
            ⋂ k : C n, {z : C n → ℝ | z k ≤ a} := by ext z; simp [Finset.sup'_le_iff]
        rw [heq]
        exact MeasurableSet.iInter fun k ↦ measurableSet_le (measurable_pi_apply k) measurable_const
      refine Measurable.indicator (Real.continuous_exp.measurable.comp
        (measurable_const.mul hsup_meas)) ?_
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (measurable_pi_apply k)
    have hinner_eq : ∫ y₂, Ψ (y₁, y₂) ∂νC = ∫ y₂, F y₂ ∂νC := by
      refine integral_congr_ae (hae_νC.mono fun y₂ hy₂ ↦ ?_)
      have hnn_join : 0 ≤ maxFinsetOrZero (joinKC C n (y₁, y₂)) := by
        refine maxFinsetOrZero_nonneg fun i ↦ ?_
        dsimp only [joinKC]; split_ifs with hi
        · exact (hy₁_pos ⟨i.1, hi⟩).le
        · exact (hy₂ _).le
      have hjoin_iff : joinKC C n (y₁, y₂) ∈ liftPrefixSet C n S ↔ ∀ k : C n, m < y₂ k := by
        simp only [liftPrefixSet, joinKC, Set.mem_ofPred_eq]
        have h1 : (fun i : K_part C n ↦
            if hi : i.1 ∈ K_part C n then y₁ ⟨i.1, hi⟩
            else y₂ ⟨i.1, (mem_K_part_succ_iff.mp
              (mem_K_part_succ_of_mem_K_part i.2)).resolve_left hi⟩) = y₁ := by
          ext i; simp [i.2]
        constructor
        · rintro ⟨_, hlt⟩ k
          dsimp only [m, maxFinsetOrZero]; split_ifs with hne
          · refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
            have hk_not_K : k.1 ∉ K_part C n :=
              Finset.disjoint_right.mp (disjoint_K_part_block hC_disj n) k.2
            have hval := hlt i.1 i.2 k.1 k.2 (mem_K_part_succ_of_mem_K_part i.2)
              (mem_K_part_succ_of_mem_block k.2)
            simpa [i.2, hk_not_K] using hval
          · exact hy₂ k
        · intro hall
          refine ⟨by rwa [h1], fun i hi k hk hKi hCk ↦ ?_⟩
          have hk_not_K : k ∉ K_part C n :=
            Finset.disjoint_right.mp (disjoint_K_part_block hC_disj n) hk
          simp only [hi, ↓reduceDIte, hk_not_K]
          have hm_lt : m < y₂ ⟨k, hk⟩ := hall ⟨k, hk⟩
          dsimp only [m, maxFinsetOrZero] at hm_lt
          rw [dite_eq_left (⟨⟨i, hi⟩⟩ : Nonempty (K_part C n))] at hm_lt
          exact lt_of_le_of_lt (Finset.le_sup' y₁ (Finset.mem_univ ⟨i, hi⟩)) hm_lt
      by_cases hmem : ∀ k : C n, m < y₂ k
      · have hj : joinKC C n (y₁, y₂) ∈ liftPrefixSet C n S := hjoin_iff.mpr hmem
        have hlt_all : ∀ (i : K_part C n) (k : C n), y₁ i < y₂ k := by
          intro i k
          have hm_lt : m < y₂ k := hmem k
          dsimp only [m, maxFinsetOrZero] at hm_lt
          rw [dite_eq_left (⟨i⟩ : Nonempty (K_part C n))] at hm_lt
          exact lt_of_le_of_lt (Finset.le_sup' y₁ (Finset.mem_univ i)) hm_lt
        change (liftPrefixSet C n S).indicator
          (fun y ↦ Real.exp (-partitionTailRate r C n * max (maxFinsetOrZero y) 0))
          (joinKC C n (y₁, y₂)) = F y₂
        dsimp only [F]
        rw [Set.indicator_of_mem hj, Set.indicator_of_mem hmem, max_eq_left hnn_join,
          maxFinsetOrZero_joinKC_of_mem hC_ne hC_disj n hlt_all]
      · have hj : joinKC C n (y₁, y₂) ∉ liftPrefixSet C n S := fun h ↦ hmem (hjoin_iff.mp h)
        change (liftPrefixSet C n S).indicator
          (fun y ↦ Real.exp (-partitionTailRate r C n * max (maxFinsetOrZero y) 0))
          (joinKC C n (y₁, y₂)) = F y₂
        dsimp only [F]
        rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hmem]
    have hshift := integral_pi_expMeasure_shift_finset (fun k : C n ↦ hr_pos k.1) hy₁0 (C := 1)
      hF_meas (fun z ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)]
        by_cases hz : ∀ k : C n, m < z k
        · rw [Set.indicator_of_mem hz, Real.exp_le_one_iff]
          have hΛ0 : 0 ≤ partitionTailRate r C n :=
            (partitionTailRate_pos hr_pos hr hC_ne hC_disj n).le
          obtain ⟨k₀⟩ := ‹Nonempty (C n)›
          have hsup0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty z :=
            le_trans (hy₁0.trans (hz k₀).le) (Finset.le_sup' z (Finset.mem_univ k₀))
          nlinarith
        · rw [Set.indicator_of_notMem hz]
          exact zero_le_one)
      (fun z ⟨k, hzk⟩ ↦ by
        exact Set.indicator_of_notMem (fun (h : ∀ j : C n, m < z j) ↦ not_lt.mpr hzk (h k)) _)
      Finset.univ
    have hint_shift : ∫ u, F (fun k : C n ↦ if k ∈ Finset.univ then m + u k else u k) ∂νC =
        Real.exp (-partitionTailRate r C n * m) * blockOrderProb r C n := by
      have heq_ae :
          (fun u : C n → ℝ ↦ F (fun k : C n ↦ if k ∈ Finset.univ then m + u k else u k)) =ᵐ[νC]
          fun u ↦ Real.exp (-partitionTailRate r C n * m) *
            Real.exp (-partitionTailRate r C n * Finset.univ.sup' Finset.univ_nonempty u) := by
        refine hae_νC.mono fun u hu ↦ ?_
        have hpos_all : ∀ k : C n, m < m + u k := fun k ↦ lt_add_of_pos_right m (hu k)
        dsimp only [F]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [Set.indicator_of_mem hpos_all]
        have hsup_add : Finset.univ.sup' Finset.univ_nonempty (fun k : C n ↦ m + u k) =
            m + Finset.univ.sup' Finset.univ_nonempty u := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun k _ ↦ ?_
            linarith [Finset.le_sup' u (Finset.mem_univ k)]
          · have hle : Finset.univ.sup' Finset.univ_nonempty u ≤
                Finset.univ.sup' Finset.univ_nonempty (fun k : C n ↦ m + u k) - m := by
              refine Finset.sup'_le _ _ fun k _ ↦ ?_
              have h1 : m + u k ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : C n ↦ m + u k) :=
                Finset.le_sup' (fun k : C n ↦ m + u k) (Finset.mem_univ k)
              linarith
            linarith
        rw [hsup_add, ← Real.exp_add]; congr 1; ring
      rw [integral_congr_ae heq_ae, integral_const_mul,
        integral_pi_expMeasure_exp_neg_mul_sup (fun k : C n ↦ hr_pos k.1)
          (partitionTailRate_pos hr_pos hr hC_ne hC_disj n), blockOrderProb_def]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1; exact Finset.prod_coe_sort (C n) fun i ↦ 1 - Real.exp (-r i * t)
    rw [hinner_eq, hshift, hint_shift, ← mul_assoc, ← Real.exp_add]
    congr 1
    rw [tailRateFrom_eq_add (fun i ↦ (hr_pos i).le) hr hC_disj n, Finset.sum_coe_sort]
    congr 1; ring
  · have hnot : ∀ y₂ : C n → ℝ, joinKC C n (y₁, y₂) ∉ liftPrefixSet C n S := by
      intro y₂ hmem; apply hy₁S
      have h1 : (fun i : K_part C n ↦ joinKC C n (y₁, y₂)
          ⟨i.1, mem_K_part_succ_of_mem_K_part i.2⟩) = y₁ := by
        ext i; dsimp only [joinKC]; exact dite_eq_left i.2
      exact h1 ▸ hmem.1
    simp [Ψ, hy₁S, hnot]

private lemma measureReal_iInter_range_step {ι Ω : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n))
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_indep : iIndepFun τ P) (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P)
    (M : ℕ) :
    P.real (⋂ k ∈ Finset.range M,
        {ω | ∀ i ∈ C k, ∀ j ∈ L_part C (k + 1), τ i ω < τ j ω}) =
      ∏ k ∈ Finset.range M, blockOrderProb r C k := by
  classical
  suffices h : ∃ (S : Set (K_part C M → ℝ)), MeasurableSet S ∧
      prefixOrderedEvent C τ M S =
        ⋂ k ∈ Finset.range M, {ω | ∀ i ∈ C k, ∀ j ∈ L_part C (k + 1), τ i ω < τ j ω} ∧
      P.real (prefixOrderedEvent C τ M S) = ∏ k ∈ Finset.range M, blockOrderProb r C k by
    rcases h with ⟨S, _, hEq, hProb⟩; rwa [← hEq]
  induction M with
  | zero =>
    have heq : prefixOrderedEvent C τ 0 Set.univ = Set.univ := by
      ext ω
      simp only [prefixOrderedEvent, K_part, Finset.range_zero, Finset.biUnion_empty,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      exact iff_of_true (Set.mem_univ _) (Set.mem_univ _)
    refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
    · ext ω; simp [heq]
    · rw [heq, probReal_univ, Finset.prod_range_zero]
  | succ M ih =>
    rcases ih with ⟨S, hS, hEq, hProb⟩
    refine ⟨liftPrefixSet C M S, measurableSet_liftPrefixSet C M hS, ?_, ?_⟩
    · rw [← prefixOrderedEvent_inter_step_eq, hEq]
      ext ω
      simp only [Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ k hk ↦ hk.elim (h1 k) (fun h ↦ h ▸ h2),
        fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), h M (Or.inr rfl)⟩⟩
    · rw [← prefixOrderedEvent_inter_step_eq,
        measureReal_prefixOrderedEvent_step hr_pos hr hC_ne hC_disj hτ_meas hτ_indep hτ_law M hS,
        hProb, Finset.prod_range_succ]

private lemma respectsPartition_iff_exists_forall_L_part {ι : Type*} {f : ι → ℝ}
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty) :
    RespectsPartitionPath f C ↔
      ∃ N : ℕ, ∀ k : ℕ, ∀ i ∈ C (N + k), ∀ j ∈ L_part C (N + k + 1), f i < f j := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k i hi j hj ↦ ?_⟩
    rcases Set.mem_iUnion.mp hj with ⟨m, hjm⟩
    induction m generalizing j with
    | zero => simp only [Nat.add_zero] at hjm; exact hN (N + k) (by omega) i hi j hjm
    | succ m ihm =>
      obtain ⟨u, hu⟩ := hC_ne (N + k + 1 + m)
      have huL : u ∈ L_part C (N + k + 1) := Set.mem_iUnion.mpr ⟨m, hu⟩
      have hstep := hN (N + k + 1 + m) (by omega) u hu j
      exact (ihm u huL hu).trans (by simpa [Nat.add_assoc] using hstep hjm)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn i hi j hj ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hN k i hi j (Set.mem_iUnion.mpr ⟨0, by simpa using hj⟩)

/-- Exact zero--one probability formula for `RespectsPartitionPath`: under independent exponential
arrival times `τ i ~ expMeasure (r i)` with `r i > 0` and `Summable r`, the event that `(τ i)`
eventually respects the finite-block partition `C : ℕ → Finset ι` has probability `1` if
`0 < ∏' n, blockOrderProb r C n` and `0` otherwise. -/
theorem respectsPartition_measureReal_eq_ite {ι Ω : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n))
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_indep : iIndepFun τ P) (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P) :
    P.real {ω | RespectsPartitionPath (fun i ↦ τ i ω) C} =
      if 0 < ∏' n, blockOrderProb r C n then 1 else 0 := by
  classical
  let GoodFrom : ℕ → Set Ω := fun N ↦
    ⋂ k : ℕ, {ω | ∀ i ∈ C (N + k), ∀ j ∈ L_part C (N + k + 1), τ i ω < τ j ω}
  have hGood_prob : ∀ N : ℕ, P.real (GoodFrom N) = ∏' k : ℕ, blockOrderProb r C (N + k) := by
    intro N
    let C' : ℕ → Finset ι := fun k ↦ C (N + k)
    have hC'_ne : ∀ k, (C' k).Nonempty := fun k ↦ hC_ne (N + k)
    have hC'_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C' k₁) (C' k₂) :=
      fun k₁ k₂ hk ↦ hC_disj (by omega)
    have hq_shift : ∀ k : ℕ, blockOrderProb r C' k = blockOrderProb r C (N + k) := by
      intro k; simp only [blockOrderProb_def, partitionTailRate_def, C']
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1
      refine congr_arg (fun x ↦ x * Real.exp (-x * t)) (tsum_congr fun m ↦ ?_)
      have hidx : N + (k + 1 + m) = N + k + 1 + m := by omega
      rw [hidx]
    let S_seq : ℕ → Set Ω := fun M ↦
      ⋂ k ∈ Finset.range M, {ω | ∀ i ∈ C' k, ∀ j ∈ L_part C' (k + 1), τ i ω < τ j ω}
    have hS_anti : Antitone S_seq := fun M₁ M₂ hM ω hω ↦ by
      simp only [S_seq, Finset.mem_range, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      exact fun k hk ↦ hω k (lt_of_lt_of_le hk hM)
    have hS_meas : ∀ M, NullMeasurableSet (S_seq M) P := fun M ↦ by
      have heq : S_seq M = ⋂ k ∈ Finset.range M, ⋂ i ∈ C' k,
          ⋂ j : L_part C' (k + 1), {ω | τ i ω < τ j.1 ω} := by
        ext ω; simp [S_seq, L_part]
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun k _ ↦
        Finset.measurableSet_biInter _ fun i _ ↦
          MeasurableSet.iInter fun j ↦ measurableSet_lt (hτ_meas i) (hτ_meas j.1)).nullMeasurableSet
    have hS_iInter : (⋂ M : ℕ, S_seq M) = GoodFrom N := by
      ext ω
      simp only [S_seq, GoodFrom, L_part, C', Finset.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h k i hi j hj
        rcases Set.mem_iUnion.mp hj with ⟨m, hjm⟩
        have hidx : N + (k + 1 + m) = N + k + 1 + m := by omega
        exact h (k + 1) k (Nat.lt_succ_self k) i hi j (Set.mem_iUnion.mpr ⟨m, hidx ▸ hjm⟩)
      · intro h M k _ i hi j hj
        rcases Set.mem_iUnion.mp hj with ⟨m, hjm⟩
        have hidx : N + (k + 1 + m) = N + k + 1 + m := by omega
        exact h k i hi j (Set.mem_iUnion.mpr ⟨m, hidx.symm ▸ hjm⟩)
    have ht1 : Tendsto (fun M : ℕ ↦ P.real (S_seq M)) atTop (𝓝 (P.real (GoodFrom N))) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top P _⟩
      rw [hS_iInter] at ht
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
    have ht2 : Tendsto (fun M : ℕ ↦ P.real (S_seq M)) atTop
        (𝓝 (∏' k : ℕ, blockOrderProb r C (N + k))) := by
      have h_eq_fn : (fun M : ℕ ↦ P.real (S_seq M)) =
          fun M : ℕ ↦ ∏ k ∈ Finset.range M, blockOrderProb r C (N + k) := by
        ext M
        rw [measureReal_iInter_range_step hr_pos hr hC'_ne hC'_disj hτ_meas hτ_indep hτ_law M]
        exact Finset.prod_congr rfl fun k _ ↦ hq_shift k
      rw [h_eq_fn]
      exact (multipliable_of_mem_Ioo
        (fun k ↦ blockOrderProb_pos hr_pos hr hC_ne hC_disj (N + k))
        (fun k ↦ blockOrderProb_lt_one hr_pos hr hC_ne hC_disj (N + k))).hasProd.tendsto_prod_nat
    exact tendsto_nhds_unique ht1 ht2
  have hUnion : (⋃ N : ℕ, GoodFrom N) = {ω | RespectsPartitionPath (fun i ↦ τ i ω) C} := by
    ext ω; simp only [Set.mem_iUnion, GoodFrom, Set.mem_iInter, Set.mem_ofPred_eq,
      respectsPartition_iff_exists_forall_L_part hC_ne]
  have hGood_mono : Monotone GoodFrom := by
    intro N₁ N₂ hN ω hω
    simp only [GoodFrom, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    intro k i hi j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hidx1 : N₁ + d + k = N₁ + (d + k) := by omega
    have hidx2 : N₁ + d + k + 1 = N₁ + (d + k) + 1 := by omega
    rw [hidx1] at hi; rw [hidx2] at hj
    exact hω (d + k) i hi j hj
  have ht_union : Tendsto (fun N : ℕ ↦ P.real (GoodFrom N)) atTop
      (𝓝 (P.real {ω | RespectsPartitionPath (fun i ↦ τ i ω) C})) := by
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hGood_mono
    rw [hUnion] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
  have hq0 : ∀ n, 0 < blockOrderProb r C n := blockOrderProb_pos hr_pos hr hC_ne hC_disj
  have hq1 : ∀ n, blockOrderProb r C n < 1 := blockOrderProb_lt_one hr_pos hr hC_ne hC_disj
  split_ifs with hpos
  · have ht_one := tendsto_tprod_shift_one_of_summable_one_sub hq0 hq1
      ((summable_one_sub_iff_tprod_pos hq0 hq1).mpr hpos)
    simp_rw [← hGood_prob] at ht_one
    exact tendsto_nhds_unique ht_union ht_one
  · have hns : ¬ Summable fun n ↦ 1 - blockOrderProb r C n :=
      fun hs ↦ hpos ((summable_one_sub_iff_tprod_pos hq0 hq1).mp hs)
    have hzero : ∏' n, blockOrderProb r C n = 0 := tprod_eq_zero_of_not_summable_one_sub hq0 hq1 hns
    have hconst : (fun N : ℕ ↦ P.real (GoodFrom N)) = fun _ ↦ 0 := by
      ext N; rw [hGood_prob N]
      have hshift := tprod_shift_eq_of_mem_Ioo hq0 hq1 N
      rw [hzero] at hshift
      exact (mul_eq_zero.mp hshift.symm).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun n _ ↦ (hq0 n).ne')
    exact tendsto_nhds_unique ht_union (hconst ▸ tendsto_const_nhds)

/-- Zero--one dichotomy for `RespectsPartitionPath`: under independent exponential arrival times
`τ i ~ expMeasure (r i)` with `r i > 0` and `Summable r`, `(τ i)` almost surely respects the
partition `C : ℕ → Finset ι` eventually if and only if `0 < ∏' n, blockOrderProb r C n`. -/
theorem respectsPartition_zero_one_law {ι Ω : Type*} [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr : Summable r)
    {C : ℕ → Finset ι} (hC_ne : ∀ n, (C n).Nonempty)
    (hC_disj : Pairwise fun m n ↦ Disjoint (C m) (C n))
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_indep : iIndepFun τ P) (hτ_law : ∀ i, HasLaw (τ i) (expMeasure (r i)) P) :
    (∀ᵐ ω ∂P, RespectsPartitionPath (fun i ↦ τ i ω) C) ↔
      0 < ∏' n, blockOrderProb r C n := by
  have hmeas : MeasurableSet {ω | RespectsPartitionPath (fun i ↦ τ i ω) C} := by
    have heq : {ω | RespectsPartitionPath (fun i ↦ τ i ω) C} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), ⋂ i ∈ C n, ⋂ j ∈ C (n + 1),
          {ω | τ i ω < τ j ω} := by
      ext ω; simp [RespectsPartitionPath]
    rw [heq]
    exact MeasurableSet.iUnion fun N : ℕ ↦
      MeasurableSet.iInter fun n : ℕ ↦ MeasurableSet.iInter fun (_ : N ≤ n) ↦
        Finset.measurableSet_biInter _ fun i _ ↦
          Finset.measurableSet_biInter _ fun j _ ↦
            measurableSet_lt (hτ_meas i) (hτ_meas j)
  rw [ae_iff]
  change P {ω | RespectsPartitionPath (fun i ↦ τ i ω) C}ᶜ = 0 ↔ 0 < ∏' n, blockOrderProb r C n
  rw [prob_compl_eq_zero_iff hmeas, ← ENNReal.toReal_eq_one_iff, ← measureReal_def,
    respectsPartition_measureReal_eq_ite hr_pos hr hC_ne hC_disj hτ_meas hτ_indep hτ_law]
  split_ifs with hpos <;> simp [hpos]

end ZeroOneLaw

end PaperLib.ProbabilityTheory
