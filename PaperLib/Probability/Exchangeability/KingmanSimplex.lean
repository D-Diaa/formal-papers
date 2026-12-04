module

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Kingman Simplex, Extreme Points, Discrete Khintchine Representation, and Atomic Weights

This module develops the infinite-dimensional Kingman simplex
`PaperLib.ProbabilityTheory.kingmanSimplex` and discrete uniform weight sequences
`PaperLib.ProbabilityTheory.uniformWeightSeq`, proves the Dharmadhikari--Joag-Dev extreme-point
characterization and discrete Khintchine unimodal representation with uniqueness of mixing
coefficients, and constructs the countable atomic support `PaperLib.MeasureTheory.measureAtoms`
and ranked atomic weight sequence `PaperLib.MeasureTheory.atomWeightSeq` for a finite measure.

## Main definitions

* `PaperLib.ProbabilityTheory.uniformWeightSeq`: discrete uniform weight sequence on `m` points
  (`0` at `m = 0`).
* `PaperLib.ProbabilityTheory.kingmanSimplex`: the Kingman simplex of ranked sub-probability weight
  sequences.
* `PaperLib.MeasureTheory.measureAtoms`: countable atomic support `{x | 0 < ν {x}}` of a measure.
* `PaperLib.MeasureTheory.atomWeightSeq`: ranked atomic weight sequence of a measure, obtained as
  the decreasing rearrangement of its positive singleton masses.

## Main results

* `PaperLib.ProbabilityTheory.convex_kingmanSimplex`,
  `PaperLib.ProbabilityTheory.summable_pow_of_mem_kingmanSimplex`: convexity and $p$-th power
  summability on the Kingman simplex.
* `PaperLib.ProbabilityTheory.extremePoints_kingmanSimplex`,
  `PaperLib.ProbabilityTheory.extremePoints_kingmanSimplex_eq_range`: extreme-point
  characterization of the Kingman simplex.
* `PaperLib.ProbabilityTheory.hasSum_khintchine_kingmanSimplex`,
  `PaperLib.ProbabilityTheory.khintchine_apply`,
  `PaperLib.ProbabilityTheory.deficitWeight_add_tsum_khintchineCoeff`,
  `PaperLib.ProbabilityTheory.eq_khintchineCoeff_of_hasSum`,
  `PaperLib.ProbabilityTheory.eq_deficitWeight_of_hasSum`: discrete Khintchine representation and
  uniqueness of mixing weights.
* `PaperLib.MeasureTheory.countable_measureAtoms`,
  `PaperLib.MeasureTheory.hasSum_measureAtoms_measureReal`,
  `PaperLib.MeasureTheory.exists_equiv_measureAtoms_atomWeightSeq`,
  `PaperLib.MeasureTheory.hasSum_atomWeightSeq`,
  `PaperLib.MeasureTheory.atomWeightSeq_mem_kingmanSimplex`,
  `PaperLib.MeasureTheory.deficitWeight_atomWeightSeq`,
  `PaperLib.MeasureTheory.atomWeightSeq_uniformOn_fin`: atomic support, ranked atomic weights,
  and conservation laws.

## References

* J. F. C. Kingman, *The Representation of Partition Structures*, J. London Math. Soc. **s2-18**
  (1978), 374--380, DOI: `10.1112/jlms/s2-18.2.374`.
* J. Keilson and H. U. Gerber, *Some Results for Discrete Unimodality*, J. Amer. Statist. Assoc.
  **66** (1971), 386--389, DOI: `10.1080/01621459.1971.10482273`.
* S. Dharmadhikari and K. Joag-Dev, *Unimodality, Convexity, and Applications*, Probability and
  Mathematical Statistics, Academic Press, Boston, 1988.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics **1875**,
  Springer, Berlin, 2006, DOI: `10.1007/b11601500`.
* O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Probability and Its
  Applications, Springer, New York, 2005, DOI: `10.1007/0-387-28861-9`.
-/

public section

open _root_.MeasureTheory _root_.ProbabilityTheory Filter Function Set
open scoped BigOperators ENNReal Topology

namespace PaperLib

/-! ### Kingman simplex and discrete uniform weights -/

namespace ProbabilityTheory

/-- Discrete uniform weight sequence on $m$ points ($0$ at $m = 0$). -/
noncomputable def uniformWeightSeq (m : ℕ) : ℕ → ℝ := fun i ↦ if i < m then (1 : ℝ) / m else 0

/-- Unfolding formula for `PaperLib.ProbabilityTheory.uniformWeightSeq`. -/
lemma uniformWeightSeq_def (m : ℕ) :
    uniformWeightSeq m = fun i ↦ if i < m then (1 : ℝ) / m else 0 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.uniformWeightSeq`. -/
@[grind =]
lemma uniformWeightSeq_apply (m i : ℕ) :
    uniformWeightSeq m i = if i < m then (1 : ℝ) / m else 0 := by rfl

/-- For $i < m$, `uniformWeightSeq m i` equals $1 / m$. -/
lemma uniformWeightSeq_of_lt {m i : ℕ} (hi : i < m) :
    uniformWeightSeq m i = (1 : ℝ) / m := by simp [uniformWeightSeq_apply, hi]

/-- For $m \le i$, `uniformWeightSeq m i` equals $0$. -/
lemma uniformWeightSeq_of_le {m i : ℕ} (hi : m ≤ i) :
    uniformWeightSeq m i = 0 := by simp [uniformWeightSeq_apply, not_lt_of_ge hi]

/-- At $m = 0$, `uniformWeightSeq 0` is the zero sequence. -/
lemma uniformWeightSeq_zero : uniformWeightSeq 0 = 0 := by ext i; simp [uniformWeightSeq_apply]

/-- For $1 \le m$, `uniformWeightSeq m` has unconditional sum $1$. -/
theorem hasSum_uniformWeightSeq {m : ℕ} (hm : 1 ≤ m) : HasSum (uniformWeightSeq m) 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i ∈ Finset.range m, uniformWeightSeq m i = 1 := by
    rw [Finset.sum_congr rfl fun i hi ↦ uniformWeightSeq_of_lt (Finset.mem_range.mp hi),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hm0]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    uniformWeightSeq_of_le (not_lt.mp (Finset.mem_range.not.mp hi))

/-- For $1 \le m$, $\sum_{i=0}^\infty u_m(i) = 1$. -/
theorem tsum_uniformWeightSeq {m : ℕ} (hm : 1 ≤ m) : ∑' i, uniformWeightSeq m i = 1 :=
  (hasSum_uniformWeightSeq hm).tsum_eq

/-- Every discrete uniform weight sequence $u_m$ ($m \in \mathbb{N}$) is a decreasing weight
sequence. -/
theorem isDecreasingWeightSeq_uniformWeightSeq (m : ℕ) :
    IsDecreasingWeightSeq (uniformWeightSeq m) := by
  refine ⟨⟨fun i ↦ ?_, ?_, ?_⟩, fun i j hij ↦ ?_⟩
  · by_cases hi : i < m <;> simp [uniformWeightSeq_apply, hi]
  · exact summable_of_ne_finset_zero (s := Finset.range m) fun i hi ↦
      uniformWeightSeq_of_le (not_lt.mp (Finset.mem_range.not.mp hi))
  · rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [uniformWeightSeq_zero]
    exact (tsum_uniformWeightSeq hm).le
  · by_cases hj : j < m
    · simp [uniformWeightSeq_apply, lt_of_le_of_lt hij hj, hj]
    · rw [uniformWeightSeq_of_le (not_lt.mp hj)]
      by_cases hi : i < m <;> simp [uniformWeightSeq_apply, hi]

/-- For $1 \le m$, `uniformWeightSeq m` is a probability weight sequence. -/
theorem isProbWeightSeq_uniformWeightSeq {m : ℕ} (hm : 1 ≤ m) :
    IsProbWeightSeq (uniformWeightSeq m) :=
  ⟨(isDecreasingWeightSeq_uniformWeightSeq m).isSubProbWeightSeq, tsum_uniformWeightSeq hm⟩

/-- For $1 \le m$, `uniformWeightSeq m` is nonzero. -/
theorem uniformWeightSeq_ne_zero {m : ℕ} (hm : 1 ≤ m) : uniformWeightSeq m ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; rw [uniformWeightSeq_of_lt hm, Pi.zero_apply] at h0
  exact (div_pos one_pos (Nat.cast_pos.mpr hm)).ne' h0

/-- The map `m ↦ uniformWeightSeq m` is injective on `ℕ`. -/
theorem uniformWeightSeq_injective : Function.Injective uniformWeightSeq := by
  intro m₁ m₂ h
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁ <;> rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · rfl
  · exact absurd h.symm (uniformWeightSeq_zero ▸ uniformWeightSeq_ne_zero hm₂)
  · exact absurd h (uniformWeightSeq_zero ▸ uniformWeightSeq_ne_zero hm₁)
  · have h0 := congrFun h 0; rw [uniformWeightSeq_of_lt hm₁, uniformWeightSeq_of_lt hm₂] at h0
    have h1 : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
    have h2 : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
    field_simp at h0; exact Nat.cast_injective h0.symm

/-- The **Kingman simplex** $\nabla_\infty$ of ranked sub-probability weight sequences. -/
def kingmanSimplex : Set (ℕ → ℝ) := {p | IsDecreasingWeightSeq p}

/-- Unfolding formula for `PaperLib.ProbabilityTheory.kingmanSimplex`. -/
lemma kingmanSimplex_def : kingmanSimplex = {p | IsDecreasingWeightSeq p} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.kingmanSimplex`. -/
@[simp, grind =]
lemma mem_kingmanSimplex_iff {p : ℕ → ℝ} : p ∈ kingmanSimplex ↔ IsDecreasingWeightSeq p := Iff.rfl

/-- The Kingman simplex is a convex subset of `ℕ → ℝ`. -/
theorem convex_kingmanSimplex : Convex ℝ kingmanSimplex := by
  intro p hp q hq a b ha hb _
  rw [mem_kingmanSimplex_iff, isDecreasingWeightSeq_iff] at hp hq ⊢
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1.nonneg i)) (mul_nonneg hb (hq.1.nonneg i)),
    (hp.1.summable.const_smul a).add (hq.1.summable.const_smul b), ?_⟩, fun i j hij ↦ ?_⟩
  · have hts := (hp.1.summable.const_smul a).tsum_add (hq.1.summable.const_smul b)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hts ⊢
    rw [tsum_mul_left, tsum_mul_left] at hts
    rw [hts]; nlinarith [hp.1.tsum_le_one, hq.1.tsum_le_one]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp.2 hij) ha)
      (mul_le_mul_of_nonneg_left (hq.2 hij) hb)

/-- The zero sequence belongs to `PaperLib.ProbabilityTheory.kingmanSimplex`. -/
theorem zero_mem_kingmanSimplex : (0 : ℕ → ℝ) ∈ kingmanSimplex := by
  rw [← uniformWeightSeq_zero]; exact isDecreasingWeightSeq_uniformWeightSeq 0

/-- Every discrete uniform weight sequence belongs to
`PaperLib.ProbabilityTheory.kingmanSimplex`. -/
theorem uniformWeightSeq_mem_kingmanSimplex (m : ℕ) : uniformWeightSeq m ∈ kingmanSimplex :=
  isDecreasingWeightSeq_uniformWeightSeq m

/-- For every $p \in \nabla_\infty$ and $k \ge 1$, the $k$-th powers $i \mapsto p_i^k$ are
summable. -/
theorem summable_pow_of_mem_kingmanSimplex {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) {k : ℕ}
    (hk : 1 ≤ k) : Summable fun i : ℕ ↦ p i ^ k := by
  rw [mem_kingmanSimplex_iff] at hp
  refine Summable.of_nonneg_of_le (fun i ↦ pow_nonneg (hp.isSubProbWeightSeq.nonneg i) k)
    (fun i ↦ ?_) hp.isSubProbWeightSeq.summable
  calc p i ^ k ≤ p i ^ 1 := pow_le_pow_of_le_one (hp.isSubProbWeightSeq.nonneg i)
        (hp.isSubProbWeightSeq.le_one i) hk
    _ = p i := pow_one _

/-! ### Discrete Khintchine representation and extreme points of the Kingman simplex -/

private lemma sum_range_khintchineCoeff (p : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (m + 1 : ℝ) * (p m - p (m + 1)) =
      (∑ k ∈ Finset.range N, p k) - (N : ℝ) * p N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

private lemma khintchineTerm_apply (p : ℕ → ℝ) (m i : ℕ) :
    ((m + 1 : ℝ) * (p m - p (m + 1))) * uniformWeightSeq (m + 1) i =
      if i ≤ m then p m - p (m + 1) else 0 := by
  by_cases him : i ≤ m
  · have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [uniformWeightSeq_of_lt (Nat.lt_succ_of_le him)]
    simp only [him, ↓reduceIte]; push_cast; field_simp [hm0]
  · rw [uniformWeightSeq_of_le (by omega)]; simp [him]

private lemma sum_range_khintchineTerm_apply (p : ℕ → ℝ) (i N : ℕ) (hN : i ≤ N) :
    ∑ m ∈ Finset.range N, ((m + 1 : ℝ) * (p m - p (m + 1))) * uniformWeightSeq (m + 1) i =
      p i - p N := by
  simp_rw [khintchineTerm_apply]
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero fun m hm ↦ by simp [not_le_of_gt (Finset.mem_range.mp hm)], sub_self]
  | succ N hNi ih => rw [Finset.sum_range_succ, ih]; simp only [hNi, ↓reduceIte]; ring

/-- For $p \in \nabla_\infty$, the pointwise Khintchine series converges to $p_i$. -/
theorem hasSum_khintchine_apply {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) (i : ℕ) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℝ) * (p m - p (m + 1))) * uniformWeightSeq (m + 1) i)
      (p i) := by
  rw [mem_kingmanSimplex_iff] at hp
  have hnn : ∀ m : ℕ, 0 ≤ ((m + 1 : ℝ) * (p m - p (m + 1))) * uniformWeightSeq (m + 1) i :=
    fun m ↦ mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (hp.antitone (Nat.le_succ m))))
      ((isDecreasingWeightSeq_uniformWeightSeq (m + 1)).isSubProbWeightSeq.nonneg i)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have ht : Tendsto (fun N : ℕ ↦ p i - p N) atTop (𝓝 (p i)) := by
    simpa using tendsto_const_nhds.sub hp.isSubProbWeightSeq.tendsto_atTop_nhds_zero
  refine ht.congr' ?_; filter_upwards [eventually_ge_atTop i] with N hN
  exact (sum_range_khintchineTerm_apply p i N hN).symm

/-- Discrete Khintchine representation in $\mathbb{R}^{\mathbb{N}}$: for every
$p \in \nabla_\infty$, $\sum_{m=0}^\infty (m + 1)(p_m - p_{m+1}) u_{m+1} = p$. -/
theorem hasSum_khintchine_kingmanSimplex {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℝ) * (p m - p (m + 1))) • uniformWeightSeq (m + 1)) p :=
  Pi.hasSum.mpr fun i ↦ hasSum_khintchine_apply hp i

/-- Pointwise discrete Khintchine identity for $p \in \nabla_\infty$. -/
theorem khintchine_apply {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) (i : ℕ) :
    p i = ∑' m : ℕ, ((m + 1 : ℝ) * (p m - p (m + 1))) * uniformWeightSeq (m + 1) i :=
  (hasSum_khintchine_apply hp i).tsum_eq.symm

/-- For $p \in \nabla_\infty$, the discrete Khintchine coefficient sequence is summable. -/
theorem summable_khintchineCoeff {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) :
    Summable fun m : ℕ ↦ (m + 1 : ℝ) * (p m - p (m + 1)) := by
  rw [mem_kingmanSimplex_iff] at hp
  refine summable_of_sum_range_le (c := ∑' k, p k) (fun m ↦ mul_nonneg (by positivity)
    (sub_nonneg.mpr (hp.antitone (Nat.le_succ m)))) fun N ↦ ?_
  rw [sum_range_khintchineCoeff]
  linarith [hp.isSubProbWeightSeq.summable.sum_le_tsum (Finset.range N)
    (fun k _ ↦ hp.isSubProbWeightSeq.nonneg k),
    mul_nonneg (Nat.cast_nonneg N) (hp.isSubProbWeightSeq.nonneg N)]

/-- For $p \in \nabla_\infty$, Khintchine coefficients sum to $\sum_{i=0}^\infty p_i$. -/
theorem tsum_khintchineCoeff {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) :
    ∑' m : ℕ, (m + 1 : ℝ) * (p m - p (m + 1)) = ∑' i, p i := by
  have hmem := hp; rw [mem_kingmanSimplex_iff] at hp; have hsum_c := summable_khintchineCoeff hmem
  refine le_antisymm (hsum_c.tsum_le_of_sum_range_le fun N ↦ ?_)
    (hp.isSubProbWeightSeq.summable.tsum_le_of_sum_range_le fun M ↦ ?_)
  · rw [sum_range_khintchineCoeff]
    linarith [hp.isSubProbWeightSeq.summable.sum_le_tsum (Finset.range N)
      (fun k _ ↦ hp.isSubProbWeightSeq.nonneg k),
      mul_nonneg (Nat.cast_nonneg N) (hp.isSubProbWeightSeq.nonneg N)]
  · have htend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range N,
        ((m + 1 : ℝ) * (p m - p (m + 1))) * uniformWeightSeq (m + 1) i)
        atTop (𝓝 (∑ i ∈ Finset.range M, p i)) :=
      tendsto_finsetSum _ fun i _ ↦ (hasSum_khintchine_apply hmem i).tendsto_sum_nat
    refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_); rw [Finset.sum_comm]
    calc ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range M,
          ((m + 1 : ℝ) * (p m - p (m + 1))) * uniformWeightSeq (m + 1) i
        = ∑ m ∈ Finset.range N, ((m + 1 : ℝ) * (p m - p (m + 1))) *
            ∑ i ∈ Finset.range M, uniformWeightSeq (m + 1) i :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range N, ((m + 1 : ℝ) * (p m - p (m + 1))) * 1 := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (by positivity) (sub_nonneg.mpr (hp.antitone (Nat.le_succ m))))
        have hu := isProbWeightSeq_uniformWeightSeq (Nat.succ_pos m)
        exact (hu.isSubProbWeightSeq.summable.sum_le_tsum (Finset.range M) fun i _ ↦
          hu.isSubProbWeightSeq.nonneg i).trans hu.tsum_eq_one.le
      _ ≤ ∑' m : ℕ, (m + 1 : ℝ) * (p m - p (m + 1)) := by
        simp_rw [mul_one]; exact hsum_c.sum_le_tsum (Finset.range N) fun m _ ↦
          mul_nonneg (by positivity) (sub_nonneg.mpr (hp.antitone (Nat.le_succ m)))

/-- Convex-weight normalization: $\Delta(p) + \sum_{m=0}^\infty (m + 1)(p_m - p_{m+1}) = 1$. -/
theorem deficitWeight_add_tsum_khintchineCoeff {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) :
    deficitWeight p + ∑' m : ℕ, (m + 1 : ℝ) * (p m - p (m + 1)) = 1 := by
  rw [deficitWeight_def, tsum_khintchineCoeff hp]; ring

/-- Uniqueness of the discrete Khintchine coefficients: any unconditionally convergent expansion
$p = \sum_{m=0}^\infty c_m u_{m+1}$ in $\mathbb{R}^{\mathbb{N}}$ has $c_m = (m+1)(p_m - p_{m+1})$
for every $m \in \mathbb{N}$. -/
theorem eq_khintchineCoeff_of_hasSum {p c : ℕ → ℝ}
    (hc : HasSum (fun m : ℕ ↦ c m • uniformWeightSeq (m + 1)) p) (m : ℕ) :
    c m = (m + 1 : ℝ) * (p m - p (m + 1)) := by
  have hdiff := (Pi.hasSum.mp hc m).sub (Pi.hasSum.mp hc (m + 1))
  simp only [Pi.smul_apply, smul_eq_mul] at hdiff
  have hsingle : (fun k : ℕ ↦ c k * uniformWeightSeq (k + 1) m -
      c k * uniformWeightSeq (k + 1) (m + 1)) =
      fun k : ℕ ↦ if k = m then c m / (m + 1 : ℝ) else 0 := by
    ext k; rcases lt_trichotomy k m with hlt | rfl | hgt
    · rw [uniformWeightSeq_of_le (by omega), uniformWeightSeq_of_le (by omega)]; simp [hlt.ne]
    · rw [uniformWeightSeq_of_lt (Nat.lt_succ_self k), uniformWeightSeq_of_le le_rfl]; simp; ring
    · rw [uniformWeightSeq_of_lt (by omega), uniformWeightSeq_of_lt (by omega)]; simp [hgt.ne']
  rw [hsingle] at hdiff
  have hval : c m / (m + 1 : ℝ) = p m - p (m + 1) := by
    simpa using (hasSum_ite_eq m (c m / (m + 1 : ℝ))).unique hdiff
  have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [← hval]; field_simp [hm0]

/-- Uniqueness of the diffuse weight $c_0$ in the discrete Khintchine expansion of
$p \in \nabla_\infty$. -/
theorem eq_deficitWeight_of_hasSum {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex) {c₀ : ℝ} {c : ℕ → ℝ}
    (hc : HasSum (fun m : ℕ ↦ c m • uniformWeightSeq (m + 1)) p)
    (hsum : c₀ + ∑' m, c m = 1) : c₀ = deficitWeight p := by
  have hceq : c = fun k : ℕ ↦ ((k : ℝ) + 1) * (p k - p (k + 1)) :=
    funext (eq_khintchineCoeff_of_hasSum hc)
  rw [hceq, tsum_khintchineCoeff hp] at hsum; rw [deficitWeight_def]; linarith

private lemma uniformWeightSeq_mem_extremePoints {m : ℕ} (hm : 1 ≤ m) :
    uniformWeightSeq m ∈ kingmanSimplex.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]; refine ⟨uniformWeightSeq_mem_kingmanSimplex m, ?_⟩
  rintro p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, _, hmix⟩; rw [mem_kingmanSimplex_iff] at hp₁ hp₂
  have hzero₁ : ∀ i : ℕ, m ≤ i → p₁ i = 0 := fun i hi ↦ by
    have hev := congrFun hmix i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniformWeightSeq_of_le hi] at hev
    have h1 := mul_nonneg ha.le (hp₁.isSubProbWeightSeq.nonneg i)
    have h2 := mul_nonneg hb.le (hp₂.isSubProbWeightSeq.nonneg i)
    exact (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
  have hsum_eq : a * (∑' i, p₁ i) + b * (∑' i, p₂ i) = 1 := by
    have hts : ∑' i, (a • p₁ + b • p₂) i = 1 := by rw [hmix, tsum_uniformWeightSeq hm]
    have hlin := (hp₁.isSubProbWeightSeq.summable.const_smul a).tsum_add
      (hp₂.isSubProbWeightSeq.summable.const_smul b)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hts hlin
    rw [tsum_mul_left, tsum_mul_left] at hlin; linarith
  have hp₁_sum : ∑' i, p₁ i = 1 := by
    have ha_nn := mul_nonneg ha.le (sub_nonneg.mpr hp₁.isSubProbWeightSeq.tsum_le_one)
    have hb_nn := mul_nonneg hb.le (sub_nonneg.mpr hp₂.isSubProbWeightSeq.tsum_le_one)
    linarith [(mul_eq_zero.mp (by linarith : a * (1 - ∑' i, p₁ i) = 0)).resolve_left ha.ne']
  have hm1 : m - 1 < m := Nat.sub_lt hm zero_lt_one
  have hev0 := congrFun hmix 0; have hevm := congrFun hmix (m - 1)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniformWeightSeq_of_lt hm,
    uniformWeightSeq_of_lt hm1] at hev0 hevm
  have hp₁_const : p₁ 0 = p₁ (m - 1) := by
    have h1 := mul_nonneg ha.le (sub_nonneg.mpr (hp₁.antitone (Nat.zero_le (m - 1))))
    have h2 := mul_nonneg hb.le (sub_nonneg.mpr (hp₂.antitone (Nat.zero_le (m - 1))))
    linarith [(mul_eq_zero.mp (by linarith : a * (p₁ 0 - p₁ (m - 1)) = 0)).resolve_left ha.ne']
  have hp₁_lt : ∀ i : ℕ, i < m → p₁ i = p₁ 0 := fun i hi ↦
    le_antisymm (hp₁.antitone (Nat.zero_le i)) (hp₁_const ▸ hp₁.antitone (by omega))
  have hsum_range : ∑ i ∈ Finset.range m, p₁ i = 1 := by
    rw [← hp₁_sum]; exact (tsum_eq_sum fun i hi ↦
      hzero₁ i (not_lt.mp (Finset.mem_range.not.mp hi))).symm
  have hp₁_val : p₁ 0 = (1 : ℝ) / m := by
    have h1 : ∑ i ∈ Finset.range m, p₁ i = (m : ℝ) * p₁ 0 := by
      rw [Finset.sum_congr rfl fun i hi ↦ hp₁_lt i (Finset.mem_range.mp hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h1] at hsum_range; field_simp [hm0]; linarith
  ext i; by_cases hi : i < m
  · rw [hp₁_lt i hi, hp₁_val, uniformWeightSeq_of_lt hi]
  · rw [hzero₁ i (not_lt.mp hi), uniformWeightSeq_of_le (not_lt.mp hi)]

private lemma not_pos_lt_at_extreme {p : ℕ → ℝ} (hp : p ∈ kingmanSimplex.extremePoints ℝ)
    (hsum : ∑' i, p i = 1) (m : ℕ) : ¬ (0 < p (m + 1) ∧ p (m + 1) < p m) := by
  rintro ⟨hpos, hlt⟩
  have hp_mem : p ∈ kingmanSimplex := extremePoints_subset hp; rw [mem_kingmanSimplex_iff] at hp_mem
  set w : ℝ := (m + 1 : ℝ) * (p m - p (m + 1))
  have hw_pos : 0 < w := mul_pos (by positivity) (sub_pos.mpr hlt)
  have hw_lt : w < 1 := by
    have hrange_le : (m + 1 : ℝ) * p m ≤ ∑ k ∈ Finset.range (m + 1), p k := by
      calc (m + 1 : ℝ) * p m = ∑ _k ∈ Finset.range (m + 1), p m := by simp
        _ ≤ ∑ k ∈ Finset.range (m + 1), p k := Finset.sum_le_sum fun k hk ↦
          hp_mem.antitone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hsum_le : ∑ k ∈ Finset.range (m + 1), p k ≤ 1 := by
      rw [← hsum]; exact hp_mem.isSubProbWeightSeq.summable.sum_le_tsum _
        fun k _ ↦ hp_mem.isSubProbWeightSeq.nonneg k
    have hprod_pos : 0 < (m + 1 : ℝ) * p (m + 1) := mul_pos (by positivity) hpos
    dsimp only [w]; linarith
  let u := uniformWeightSeq (m + 1); let q : ℕ → ℝ := (1 - w)⁻¹ • (p - w • u)
  have hwu : w * ((1 : ℝ) / (m + 1 : ℕ)) = p m - p (m + 1) := by
    have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
    dsimp only [w]; push_cast; field_simp [hm0]
  have hdiff_nn : ∀ i, 0 ≤ p i - w * u i := fun i ↦ by
    by_cases hi : i < m + 1
    · dsimp only [u]; rw [uniformWeightSeq_of_lt hi, hwu]
      linarith [hp_mem.antitone (Nat.lt_succ_iff.mp hi)]
    · dsimp only [u]; rw [uniformWeightSeq_of_le (not_lt.mp hi), mul_zero, sub_zero]
      exact hp_mem.isSubProbWeightSeq.nonneg i
  have hq_mem : q ∈ kingmanSimplex := by
    rw [mem_kingmanSimplex_iff]; have h1w : 0 < 1 - w := sub_pos.mpr hw_lt
    refine ⟨⟨fun i ↦ mul_nonneg (inv_nonneg.mpr h1w.le) (hdiff_nn i),
      (hp_mem.isSubProbWeightSeq.summable.sub ((isDecreasingWeightSeq_uniformWeightSeq (m + 1)
        ).isSubProbWeightSeq.summable.const_smul w)).const_smul (1 - w)⁻¹, ?_⟩,
      fun i j hij ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1w.le)⟩
    · have hu_sum := (isDecreasingWeightSeq_uniformWeightSeq (m + 1)).isSubProbWeightSeq.summable
      have hts := hp_mem.isSubProbWeightSeq.summable.tsum_sub (hu_sum.const_smul w)
      simp only [smul_eq_mul] at hts
      rw [tsum_mul_left, tsum_uniformWeightSeq (Nat.succ_pos m), hsum, mul_one] at hts
      have hts_q : ∑' i, q i = (1 - w)⁻¹ * ∑' i, (p i - w * u i) := by
        simpa [q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
          tsum_mul_left (a := (1 - w)⁻¹) (f := fun i ↦ p i - w * u i)
      rw [hts_q, hts, inv_mul_cancel₀ h1w.ne']
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j < m + 1
      · dsimp only [u]; rw [uniformWeightSeq_of_lt (lt_of_le_of_lt hij hj),
          uniformWeightSeq_of_lt hj]; linarith [hp_mem.antitone hij]
      · dsimp only [u]; rw [uniformWeightSeq_of_le (not_lt.mp hj), mul_zero, sub_zero]
        by_cases hi : i < m + 1
        · rw [uniformWeightSeq_of_lt hi, hwu]
          linarith [hp_mem.antitone (Nat.lt_succ_iff.mp hi), hp_mem.antitone (not_lt.mp hj)]
        · rw [uniformWeightSeq_of_le (not_lt.mp hi), mul_zero, sub_zero]; exact hp_mem.antitone hij
  have hseg : p ∈ openSegment ℝ u q := by
    refine ⟨w, 1 - w, hw_pos, sub_pos.mpr hw_lt, by ring, ?_⟩
    ext i; simp only [q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h1w : 1 - w ≠ 0 := (sub_pos.mpr hw_lt).ne'; field_simp [h1w]; ring
  have heq : u = p := hp.2 (uniformWeightSeq_mem_kingmanSimplex (m + 1)) hq_mem hseg
  have hcontra := congrFun heq (m + 1); dsimp only [u] at hcontra
  rw [uniformWeightSeq_of_le le_rfl] at hcontra; linarith

/-- Dharmadhikari--Joag-Dev characterization of the extreme points of the Kingman simplex:
`kingmanSimplex.extremePoints ℝ = insert 0 {p | ∃ m ≥ 1, p = uniformWeightSeq m}`. -/
theorem extremePoints_kingmanSimplex :
    kingmanSimplex.extremePoints ℝ =
      insert (0 : ℕ → ℝ) {p | ∃ m : ℕ, 1 ≤ m ∧ p = uniformWeightSeq m} := by
  apply Set.Subset.antisymm
  · intro p hp
    have hp_mem : p ∈ kingmanSimplex := extremePoints_subset hp
    rw [mem_kingmanSimplex_iff] at hp_mem; set s : ℝ := ∑' i, p i
    rcases eq_or_lt_of_le hp_mem.isSubProbWeightSeq.tsum_nonneg with hs0 | hs_pos
    · left; ext i; exact le_antisymm ((hp_mem.isSubProbWeightSeq.le_tsum i).trans hs0.symm.le)
        (hp_mem.isSubProbWeightSeq.nonneg i)
    · have hs_eq : s = 1 := by
        by_contra hne
        have hs_lt : s < 1 := lt_of_le_of_ne hp_mem.isSubProbWeightSeq.tsum_le_one hne
        have hq_mem : (s⁻¹ • p) ∈ kingmanSimplex := by
          rw [mem_kingmanSimplex_iff]
          refine ⟨⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le)
              (hp_mem.isSubProbWeightSeq.nonneg i),
            hp_mem.isSubProbWeightSeq.summable.const_smul s⁻¹, ?_⟩, fun i j hij ↦
              mul_le_mul_of_nonneg_left (hp_mem.antitone hij) (inv_nonneg.mpr hs_pos.le)⟩
          simp only [Pi.smul_apply, smul_eq_mul]; rw [tsum_mul_left, inv_mul_cancel₀ hs_pos.ne']
        have hseg : p ∈ openSegment ℝ (0 : ℕ → ℝ) (s⁻¹ • p) := by
          refine ⟨1 - s, s, sub_pos.mpr hs_lt, hs_pos, by ring, ?_⟩
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
            zero_add]; rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
        have h0p : (0 : ℕ → ℝ) = p := hp.2 zero_mem_kingmanSimplex hq_mem hseg
        have : s = 0 := by simp [s, ← h0p]
        linarith
      have hp0_pos : 0 < p 0 := by
        by_contra! hp0
        have hpz : ∀ i, p i = 0 := fun i ↦
          le_antisymm ((hp_mem.antitone (Nat.zero_le i)).trans hp0)
            (hp_mem.isSubProbWeightSeq.nonneg i)
        have : s = 0 := by simp [s, hpz]
        linarith
      have hex_zero : ∃ M : ℕ, p M = 0 := by
        by_contra! hpos
        have hconst : ∀ m : ℕ, p m = p 0 := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih =>
            have hnot := not_pos_lt_at_extreme hp hs_eq m
            have hle := hp_mem.antitone (Nat.le_succ m)
            have hpos' := lt_of_le_of_ne (hp_mem.isSubProbWeightSeq.nonneg (m + 1))
              (Ne.symm (hpos (m + 1)))
            have hne : ¬ p (m + 1) < p m := fun hlt ↦ hnot ⟨hpos', hlt⟩
            linarith
        linarith [tendsto_nhds_unique tendsto_const_nhds
          (hp_mem.isSubProbWeightSeq.tendsto_atTop_nhds_zero.congr hconst)]
      classical
      let M := Nat.find hex_zero; have hM0 : p M = 0 := Nat.find_spec hex_zero
      have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hM0; linarith
      have hlt_const : ∀ i : ℕ, i < M → p i = p 0 := fun i hi ↦ by
        induction i with
        | zero => rfl
        | succ k ih =>
          have hposk1 := lt_of_le_of_ne (hp_mem.isSubProbWeightSeq.nonneg _)
            (Ne.symm (Nat.find_min hex_zero hi))
          have hnot := not_pos_lt_at_extreme hp hs_eq k
          have hle := hp_mem.antitone (Nat.le_succ k)
          have hne : ¬ p (k + 1) < p k := fun hlt ↦ hnot ⟨hposk1, hlt⟩
          linarith [ih (Nat.lt_of_succ_lt hi)]
      have hge_zero : ∀ i : ℕ, M ≤ i → p i = 0 := fun i hi ↦
        le_antisymm ((hp_mem.antitone hi).trans hM0.le) (hp_mem.isSubProbWeightSeq.nonneg i)
      have hp0_eq : p 0 = (1 : ℝ) / M := by
        have hsum_range : ∑ i ∈ Finset.range M, p i = 1 := by
          rw [← hs_eq]
          exact (tsum_eq_sum fun i hi ↦ hge_zero i (not_lt.mp (Finset.mem_range.not.mp hi))).symm
        have h1 : ∑ i ∈ Finset.range M, p i = (M : ℝ) * p 0 := by
          rw [Finset.sum_congr rfl fun i hi ↦ hlt_const i (Finset.mem_range.mp hi),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [h1] at hsum_range; field_simp [hMne]; linarith
      right; refine ⟨M, hM_pos, ?_⟩; ext i; by_cases hi : i < M
      · rw [hlt_const i hi, hp0_eq, uniformWeightSeq_of_lt hi]
      · rw [hge_zero i (not_lt.mp hi), uniformWeightSeq_of_le (not_lt.mp hi)]
  · intro p hp; rcases Set.mem_insert_iff.mp hp with rfl | ⟨m, hm, rfl⟩
    · rw [mem_extremePoints_iff_left]; refine ⟨zero_mem_kingmanSimplex, ?_⟩
      rintro p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, _, hmix⟩; rw [mem_kingmanSimplex_iff] at hp₁ hp₂; ext i
      have hev := congrFun hmix i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      have h1 := mul_nonneg ha.le (hp₁.isSubProbWeightSeq.nonneg i)
      have h2 := mul_nonneg hb.le (hp₂.isSubProbWeightSeq.nonneg i)
      exact (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    · exact uniformWeightSeq_mem_extremePoints hm

/-- Range form of `extremePoints_kingmanSimplex`. -/
theorem extremePoints_kingmanSimplex_eq_range :
    kingmanSimplex.extremePoints ℝ = Set.range uniformWeightSeq := by
  rw [extremePoints_kingmanSimplex]; ext p
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨m, _, rfl⟩); exacts [⟨0, uniformWeightSeq_zero⟩, ⟨m, rfl⟩]
  · rintro ⟨m, rfl⟩; rcases Nat.eq_zero_or_pos m with rfl | hm
    exacts [Or.inl uniformWeightSeq_zero, Or.inr ⟨m, hm, rfl⟩]

end ProbabilityTheory

/-! ### Atomic set and ranked atomic weights of a measure -/

namespace MeasureTheory

open PaperLib.ProbabilityTheory

/-- The atomic set of a measure $\nu$: $\{x \in \alpha \mid 0 < \nu(\{x\})\}$. -/
def measureAtoms {α : Type*} [MeasurableSpace α] (ν : Measure α) : Set α := {x | 0 < ν {x}}

/-- Unfolding formula for `PaperLib.MeasureTheory.measureAtoms`. -/
lemma measureAtoms_def {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    measureAtoms ν = {x | 0 < ν {x}} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.measureAtoms`. -/
@[simp, grind =]
lemma mem_measureAtoms_iff {α : Type*} [MeasurableSpace α] {ν : Measure α} {x : α} :
    x ∈ measureAtoms ν ↔ 0 < ν {x} := Iff.rfl

/-- A measure with null singletons has empty `measureAtoms`. -/
@[simp]
theorem measureAtoms_eq_empty_of_nullSingletonClass {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [NullSingletonClass ν] : measureAtoms ν = ∅ := by
  ext x; simp

/-- For a finite measure $\nu$ with measurable singletons, `PaperLib.MeasureTheory.measureAtoms ν`
is countable. -/
theorem countable_measureAtoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] : (measureAtoms ν).Countable := by
  simpa [measureAtoms] using Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id

/-- `PaperLib.MeasureTheory.measureAtoms ν` is measurable for any finite measure $\nu$ when
singletons are measurable. -/
theorem measurableSet_measureAtoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] : MeasurableSet (measureAtoms ν) :=
  (countable_measureAtoms ν).measurableSet

/-- For a finite measure $\nu$ with measurable singletons, the real singleton masses on
`measureAtoms ν` are summable with sum $\nu_{\mathbb{R}}(\mathrm{measureAtoms}\,\nu)$. -/
theorem hasSum_measureAtoms_measureReal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] :
    HasSum (fun x : measureAtoms ν ↦ ν.real {x.1}) (ν.real (measureAtoms ν)) := by
  have hcount : Countable (measureAtoms ν) := (countable_measureAtoms ν).to_subtype
  have hdisj : Pairwise (Disjoint on fun x : measureAtoms ν ↦ ({x.1} : Set α)) :=
    fun x y hxy ↦ disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext h)
  have hunion : (⋃ x : measureAtoms ν, ({x.1} : Set α)) = measureAtoms ν := by ext a; simp
  have hmeas_union : ν (measureAtoms ν) = ∑' x : measureAtoms ν, ν {x.1} := by
    calc ν (measureAtoms ν) = ν (⋃ x : measureAtoms ν, ({x.1} : Set α)) := by rw [hunion]
      _ = ∑' x : measureAtoms ν, ν {x.1} := measure_iUnion hdisj fun x ↦ measurableSet_singleton x.1
  have hne_top : ∑' x : measureAtoms ν, ν {x.1} ≠ ⊤ := by
    rw [← hmeas_union]; exact measure_ne_top ν (measureAtoms ν)
  have hsum_enn : Summable (fun x : measureAtoms ν ↦ (ν {x.1}).toReal) :=
    ENNReal.summable_toReal hne_top
  have hts_eq : ∑' x : measureAtoms ν, (ν {x.1}).toReal = ν.real (measureAtoms ν) := by
    rw [measureReal_def, hmeas_union]
    exact (ENNReal.tsum_toReal_eq (f := fun x : measureAtoms ν ↦ ν {x.1})
      fun x ↦ measure_ne_top ν {x.1}).symm
  exact (hts_eq ▸ hsum_enn.hasSum).congr_fun fun x ↦ (measureReal_def ν {x.1}).symm

/-- Series sum of real singleton masses over `measureAtoms ν`. -/
theorem tsum_measureAtoms_measureReal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] :
    ∑' x : measureAtoms ν, ν.real {x.1} = ν.real (measureAtoms ν) :=
  (hasSum_measureAtoms_measureReal ν).tsum_eq

/-- Ranked atomic weight sequence $p(\nu) : \mathbb{N} \to \mathbb{R}$, defined as the decreasing
rearrangement of the singleton masses on `measureAtoms ν`. -/
noncomputable def atomWeightSeq {α : Type*} [MeasurableSpace α] (ν : Measure α) : ℕ → ℝ :=
  TauCeti.decreasingRearrangement fun x : measureAtoms ν ↦ ν.real {x.1}

/-- Unfolding formula for `PaperLib.MeasureTheory.atomWeightSeq`. -/
lemma atomWeightSeq_def {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    atomWeightSeq ν =
      TauCeti.decreasingRearrangement fun x : measureAtoms ν ↦ ν.real {x.1} := by rfl

/-- A measure with null singletons has zero `atomWeightSeq`. -/
@[simp]
theorem atomWeightSeq_eq_zero_of_nullSingletonClass {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [NullSingletonClass ν] : atomWeightSeq ν = 0 := by
  have hemp : IsEmpty (measureAtoms ν) := ⟨fun x ↦ by
    have hx := x.2; simp only [mem_measureAtoms_iff, measure_singleton, lt_self_iff_false] at hx⟩
  ext n; rw [atomWeightSeq_def]
  have h0 : (fun x : measureAtoms ν ↦ ν.real {x.1}) = (0 : measureAtoms ν → ℝ) :=
    funext isEmptyElim
  rw [h0, TauCeti.decreasingRearrangement_zero]; rfl

private lemma eq_of_lt_iff_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ a : ℝ, 0 ≤ a → (a < x ↔ a < y)) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd ((h x hx).mpr hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((h y hy).mp hgt) (lt_irrefl _)

/-- Value-preserving bijection between `{k : ℕ | 0 < atomWeightSeq ν k}` and
`measureAtoms ν`. -/
theorem exists_equiv_measureAtoms_atomWeightSeq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] :
    ∃ φ : {k : ℕ | 0 < atomWeightSeq ν k} ≃ measureAtoms ν,
      ∀ k : {k : ℕ | 0 < atomWeightSeq ν k}, atomWeightSeq ν k.1 = ν.real {(φ k).1} := by
  have hcount : Countable (measureAtoms ν) := (countable_measureAtoms ν).to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (measureAtoms ν)
  let r : measureAtoms ν → ℝ := fun x ↦ ν.real {x.1}
  let c : ℝ := max 1 (ν.real (measureAtoms ν))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let w : ℕ → ℝ := c⁻¹ • Function.extend e r (fun _ ↦ (0 : ℝ))
  have hw_at : ∀ x : measureAtoms ν, w (e x) = c⁻¹ * r x := fun x ↦ by
    simp [w, he.extend_apply]
  have hw_zero : ∀ k : ℕ, (¬ ∃ x : measureAtoms ν, e x = k) → w k = 0 := fun k hk ↦ by
    have h0 := Function.extend_apply' r (fun _ ↦ (0 : ℝ)) k fun ⟨x, hx⟩ ↦ hk ⟨x, hx⟩
    simp [w, h0]
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
    by_cases hk : ∃ x : measureAtoms ν, e x = i
    · rcases hk with ⟨x, rfl⟩; rw [hw_at]; positivity
    · rw [hw_zero i hk]
  have hw_hasSum : HasSum w (c⁻¹ * ν.real (measureAtoms ν)) := by
    rw [← he.hasSum_iff]
    · exact ((hasSum_measureAtoms_measureReal ν).const_smul c⁻¹).congr_fun fun x ↦ by
        simp [hw_at x, smul_eq_mul, r]
    · intro k hk; exact hw_zero k fun ⟨x, hx⟩ ↦ hk ⟨x, hx⟩
  have hw_sub : IsSubProbWeightSeq w :=
    ⟨hw_nn, hw_hasSum.summable, by
      rw [hw_hasSum.tsum_eq, inv_mul_le_iff₀ hc_pos, mul_one]; exact le_max_right _ _⟩
  have hr_bdd : BddAbove (Set.range r) :=
    ⟨ν.real Set.univ, by rintro _ ⟨x, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩
  have hscale : ∀ n : ℕ, atomWeightSeq ν n = c * TauCeti.decreasingRearrangement w n := fun n ↦ by
    refine eq_of_lt_iff_of_nonneg (TauCeti.decreasingRearrangement_nonneg (r := r) n)
      (mul_nonneg hc_pos.le (TauCeti.decreasingRearrangement_nonneg (r := w) n))
      fun a ha ↦ ?_
    rw [atomWeightSeq_def, TauCeti.lt_decreasingRearrangement_iff hr_bdd ha, ← div_lt_iff₀' hc_pos,
      TauCeti.lt_decreasingRearrangement_iff hw_sub.bddAbove_range (div_nonneg ha hc_pos.le)]
    classical
    constructor
    · rintro ⟨s, hs, hsa⟩
      refine ⟨s.image e, by rw [Finset.card_image_of_injective s he, hs], fun k hk ↦ ?_⟩
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      rw [hw_at, div_eq_inv_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr hc_pos)]; exact hsa x hx
    · rintro ⟨t, ht, hta⟩
      have ht_range : ∀ k ∈ t, ∃ x : measureAtoms ν, e x = k := fun k hk ↦ by
        by_contra hnot; linarith [hta k hk, hw_zero k hnot, div_nonneg ha hc_pos.le]
      choose f hf using ht_range
      let s : Finset (measureAtoms ν) := t.attach.image fun k ↦ f k.1 k.2
      have hfinj : Set.InjOn (fun k : {k // k ∈ t} ↦ f k.1 k.2) (t.attach : Set _) :=
        fun k₁ _ k₂ _ hfeq ↦ Subtype.ext ((hf k₁.1 k₁.2).symm.trans
          ((congrArg e hfeq).trans (hf k₂.1 k₂.2)))
      refine ⟨s, by rw [Finset.card_image_of_injOn hfinj, Finset.card_attach, ht], fun x hx ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨⟨k, hk⟩, _, rfl⟩
      have hwk : w k = c⁻¹ * r (f k hk) := by
        calc w k = w (e (f k hk)) := by rw [hf k hk]
          _ = c⁻¹ * r (f k hk) := hw_at (f k hk)
      have hlt := hta k hk
      rwa [hwk, div_eq_inv_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr hc_pos)] at hlt
  have hpos_iff : ∀ k : ℕ, 0 < atomWeightSeq ν k ↔ 0 < TauCeti.decreasingRearrangement w k :=
    fun k ↦ by rw [hscale k]; exact mul_pos_iff_of_pos_left hc_pos
  have hpos_w : ∀ i : ℕ, 0 < w i ↔ ∃ x : measureAtoms ν, e x = i := fun i ↦ by
    refine ⟨fun hi ↦ by by_contra hnot; linarith [hw_zero i hnot], ?_⟩
    rintro ⟨x, rfl⟩; rw [hw_at]
    exact mul_pos (inv_pos.mpr hc_pos) (ENNReal.toReal_pos x.2.ne' (measure_ne_top ν _))
  let e₁ : {k : ℕ | 0 < atomWeightSeq ν k} ≃
      {k : ℕ | 0 < TauCeti.decreasingRearrangement w k} := Equiv.subtypeEquivRight hpos_iff
  let e₂ := (posSupportEquiv hw_sub).symm
  let e₃ : {i : ℕ | 0 < w i} ≃ measureAtoms ν :=
    Equiv.ofBijective (fun i ↦ ((hpos_w i.1).mp i.2).choose)
      ⟨fun i₁ i₂ h ↦ Subtype.ext (((hpos_w i₁.1).mp i₁.2).choose_spec.symm.trans
          ((congrArg e h).trans ((hpos_w i₂.1).mp i₂.2).choose_spec)),
       fun x ↦ ⟨⟨e x, (hpos_w (e x)).mpr ⟨x, rfl⟩⟩,
         he (((hpos_w (e x)).mp ((hpos_w (e x)).mpr ⟨x, rfl⟩)).choose_spec)⟩⟩
  refine ⟨e₁.trans (e₂.trans e₃), fun k ↦ ?_⟩
  have hk_eq : w ((e₂ (e₁ k)).1) = TauCeti.decreasingRearrangement w ((e₁ k).1) :=
    (decreasingRearrangement_posSupportEquiv hw_sub (e₂ (e₁ k))).symm.trans
      (congrArg (TauCeti.decreasingRearrangement w ∘ Subtype.val)
        ((posSupportEquiv hw_sub).apply_symm_apply (e₁ k)))
  have he_spec : e ((e₁.trans (e₂.trans e₃)) k) = (e₂ (e₁ k)).1 :=
    ((hpos_w (e₂ (e₁ k)).1).mp (e₂ (e₁ k)).2).choose_spec
  have hcw : w ((e₂ (e₁ k)).1) = c⁻¹ * r ((e₁.trans (e₂.trans e₃)) k) := by
    rw [← he_spec]; exact hw_at _
  rw [hscale k.1, show k.1 = (e₁ k).1 from rfl, ← hk_eq, hcw, ← mul_assoc,
    mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Unconditional sum of `atomWeightSeq ν` equals
$\nu_{\mathbb{R}}(\mathrm{measureAtoms}\,\nu)$. -/
theorem hasSum_atomWeightSeq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] :
    HasSum (atomWeightSeq ν) (ν.real (measureAtoms ν)) := by
  obtain ⟨φ, hφ⟩ := exists_equiv_measureAtoms_atomWeightSeq ν
  have hsupp : Function.support (atomWeightSeq ν) ⊆ {k : ℕ | 0 < atomWeightSeq ν k} :=
    fun k hk ↦ lt_of_le_of_ne
      (TauCeti.decreasingRearrangement_nonneg (r := fun x : measureAtoms ν ↦ ν.real {x.1}) k)
      (Ne.symm (Function.mem_support.mp hk))
  have hsub1 : HasSum (fun k : {k : ℕ | 0 < atomWeightSeq ν k} ↦ ν.real {(φ k).1})
      (ν.real (measureAtoms ν)) := (Equiv.hasSum_iff φ).mpr (hasSum_measureAtoms_measureReal ν)
  have hsub : HasSum (atomWeightSeq ν ∘ Subtype.val : {k : ℕ | 0 < atomWeightSeq ν k} → ℝ)
      (ν.real (measureAtoms ν)) :=
    hsub1.congr_fun fun k ↦
      show (atomWeightSeq ν ∘ Subtype.val) k = ν.real {(φ k).1} from hφ k
  exact (hasSum_subtype_iff_of_support_subset hsupp).mp hsub

/-- Series sum of `atomWeightSeq ν` equals $\nu_{\mathbb{R}}(\mathrm{measureAtoms}\,\nu)$. -/
theorem tsum_atomWeightSeq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] : ∑' i, atomWeightSeq ν i = ν.real (measureAtoms ν) :=
  (hasSum_atomWeightSeq ν).tsum_eq

/-- For a finite measure $\nu$ with measurable singletons, `atomWeightSeq ν` is summable. -/
theorem summable_atomWeightSeq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] : Summable (atomWeightSeq ν) :=
  (hasSum_atomWeightSeq ν).summable

/-- For a probability measure $\nu$ with measurable singletons, `atomWeightSeq ν` is a decreasing
weight sequence. -/
theorem isDecreasingWeightSeq_atomWeightSeq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] :
    IsDecreasingWeightSeq (atomWeightSeq ν) := by
  refine ⟨⟨fun i ↦
    TauCeti.decreasingRearrangement_nonneg (r := fun x : measureAtoms ν ↦ ν.real {x.1}) i,
    summable_atomWeightSeq ν, ?_⟩, TauCeti.antitone_decreasingRearrangement⟩
  rw [tsum_atomWeightSeq ν]; exact measureReal_le_one

/-- For a probability measure $\nu$ with measurable singletons, `atomWeightSeq ν` belongs to
`PaperLib.ProbabilityTheory.kingmanSimplex`. -/
theorem atomWeightSeq_mem_kingmanSimplex {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] :
    atomWeightSeq ν ∈ kingmanSimplex :=
  isDecreasingWeightSeq_atomWeightSeq ν

/-- For a probability measure $\nu$ with measurable singletons, the deficit weight of
`atomWeightSeq ν` equals $\nu_{\mathbb{R}}((\mathrm{measureAtoms}\,\nu)^c)$. -/
theorem deficitWeight_atomWeightSeq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] :
    deficitWeight (atomWeightSeq ν) = ν.real (measureAtoms ν)ᶜ := by
  rw [deficitWeight_def, tsum_atomWeightSeq ν,
    probReal_compl_eq_one_sub (measurableSet_measureAtoms ν)]

/-- For $1 \le m$, `atomWeightSeq` of the uniform measure on `Fin m` is `uniformWeightSeq m`. -/
theorem atomWeightSeq_uniformOn_fin {m : ℕ} (hm : 1 ≤ m) :
    atomWeightSeq (uniformOn (Set.univ : Set (Fin m))) = uniformWeightSeq m := by
  let ν := uniformOn (Set.univ : Set (Fin m))
  have hsingle : ∀ x : Fin m, ν.real {x} = (1 : ℝ) / m := fun x ↦ by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, Fintype.card_fin]
  have hset : measureAtoms ν = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    rw [mem_measureAtoms_iff, uniformOn_univ, Measure.count_singleton]
    exact ENNReal.div_pos one_ne_zero (by simp)
  have hbdd : BddAbove (Set.range fun x : measureAtoms ν ↦ ν.real {x.1}) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact measureReal_le_one⟩
  ext k; refine eq_of_lt_iff_of_nonneg
    (TauCeti.decreasingRearrangement_nonneg (r := fun x : measureAtoms ν ↦ ν.real {x.1}) k)
    ((isDecreasingWeightSeq_uniformWeightSeq m).isSubProbWeightSeq.nonneg k)
    fun a ha ↦ ?_
  rw [atomWeightSeq_def, TauCeti.lt_decreasingRearrangement_iff hbdd ha]; constructor
  · rintro ⟨s, hs, hsa⟩
    have hcard : s.card ≤ m := by
      have hinj : Function.Injective (Subtype.val : measureAtoms ν → Fin m) :=
        Subtype.val_injective
      simpa [Fintype.card_fin] using (Finset.card_image_of_injective s hinj).symm.trans_le
        (Finset.card_le_univ _)
    have hkm : k < m := by omega
    rw [uniformWeightSeq_of_lt hkm]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    simpa [hsingle x.1] using hsa x hx
  · intro hak
    have hkm : k < m := by
      by_contra hge
      rw [uniformWeightSeq_of_le (not_lt.mp hge)] at hak; linarith
    rw [uniformWeightSeq_of_lt hkm] at hak
    let f : ℕ → measureAtoms ν := fun j ↦ ⟨⟨min j (m - 1), by omega⟩, by rw [hset]; trivial⟩
    have hinj : Set.InjOn f (Finset.range (k + 1) : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 : j₁ < m := (Finset.mem_range.mp hj₁).trans_le hkm
      have h2 : j₂ < m := (Finset.mem_range.mp hj₂).trans_le hkm
      have hv := congrArg (fun z : measureAtoms ν ↦ z.1.1) heq; dsimp only [f] at hv; omega
    refine ⟨(Finset.range (k + 1)).image f,
      by rw [Finset.card_image_of_injOn hinj, Finset.card_range], fun x _ ↦ by
      simpa [hsingle x.1] using hak⟩

end MeasureTheory

/-! ### Non-vacuity and Khintchine decomposition witness -/

namespace ProbabilityTheory

-- Concrete extreme and non-extreme witness on `kingmanSimplex`.
private theorem witness_kingmanSimplex_khintchine :
    let p : ℕ → ℝ := (1 / 2 : ℝ) • uniformWeightSeq 1 + (1 / 2 : ℝ) • uniformWeightSeq 2
    uniformWeightSeq 2 ∈ kingmanSimplex.extremePoints ℝ ∧
      p ∈ kingmanSimplex ∧
      p ∉ kingmanSimplex.extremePoints ℝ ∧
      deficitWeight p = 0 ∧
      ((1 : ℝ) * (p 0 - p 1) = 1 / 2 ∧ (2 : ℝ) * (p 1 - p 2) = 1 / 2) := by
  let p : ℕ → ℝ := (1 / 2 : ℝ) • uniformWeightSeq 1 + (1 / 2 : ℝ) • uniformWeightSeq 2
  have hp_mem : p ∈ kingmanSimplex :=
    convex_kingmanSimplex (uniformWeightSeq_mem_kingmanSimplex 1)
      (uniformWeightSeq_mem_kingmanSimplex 2) (by norm_num) (by norm_num) (by norm_num)
  have hp0 : p 0 = 3 / 4 := by simp [p, uniformWeightSeq_apply]; norm_num
  have hp1 : p 1 = 1 / 4 := by simp [p, uniformWeightSeq_apply]; norm_num
  have hp2 : p 2 = 0 := by simp [p, uniformWeightSeq_apply]
  have hsum : ∑' i : ℕ, p i = 1 := by
    have h1 := (isProbWeightSeq_uniformWeightSeq (m := 1) le_rfl).isSubProbWeightSeq.summable
    have h2 := (isProbWeightSeq_uniformWeightSeq (m := 2) (by omega)).isSubProbWeightSeq.summable
    have hlin := (h1.const_smul (1 / 2 : ℝ)).tsum_add (h2.const_smul (1 / 2 : ℝ))
    simp only [smul_eq_mul] at hlin
    rw [tsum_mul_left, tsum_mul_left, tsum_uniformWeightSeq le_rfl,
      tsum_uniformWeightSeq (by omega)] at hlin
    simpa [p] using hlin.trans (by norm_num)
  have hnonext : p ∉ kingmanSimplex.extremePoints ℝ := by
    rw [extremePoints_kingmanSimplex]; rintro (h0 | ⟨m, hm, hm_eq⟩)
    · have := congrFun h0 0; rw [hp0] at this; norm_num at this
    · have h0 := congrFun hm_eq 0; have h1 := congrFun hm_eq 1
      rw [hp0, uniformWeightSeq_of_lt hm] at h0
      rcases eq_or_ne m 1 with rfl | hm1
      · rw [hp1, uniformWeightSeq_of_le le_rfl] at h1; norm_num at h1
      · rw [hp1, uniformWeightSeq_of_lt (by omega)] at h1; linarith
  refine ⟨?_, hp_mem, hnonext, ?_, ?_, ?_⟩
  · rw [extremePoints_kingmanSimplex]; exact Or.inr ⟨2, by omega, rfl⟩
  · rw [deficitWeight_def, hsum]; norm_num
  · change (1 : ℝ) * (p 0 - p 1) = 1 / 2; rw [hp0, hp1]; norm_num
  · change (2 : ℝ) * (p 1 - p 2) = 1 / 2; rw [hp1, hp2]; norm_num

end ProbabilityTheory

end PaperLib
