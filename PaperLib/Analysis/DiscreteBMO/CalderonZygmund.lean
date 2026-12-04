module

public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Discrete Fractional Calderón–Zygmund Decomposition on `ℤ`

Foundational theory of the discrete (fractional) Calderón–Zygmund stopping-time decomposition on
`ℤ` over canonical dyadic intervals `I_{N,j} = {(j - 1) 2^N + 1, ..., j 2^N}`, covering the
fractional `ℓ^1`-average `discreteFracAvg`, the maximal stopping-time family
`discreteCZIntervals`, `ℓ^p`-decay and stopping-time existence (`α < 1` and `α ≤ 1 / p`), upper
average bounds, pairwise disjointness, pointwise exterior bounds, nesting under threshold decrease,
finiteness (`α ≤ 1 / p`), symmetric 2-fold dilation monotonicity, adjacent dyadic covering of short
discrete intervals, and concrete non-vacuity, scale-sharpness, and critical-endpoint witnesses.

## Main declarations

* `MeasureTheory.discreteFracAvg`: fractional `ℓ^1`-average `|J|^{α - 1} ∑_{k ∈ J} |a(k)|` on a
  nonempty `Finset ℤ` (and `0` on `∅`), with `discreteFracAvg_def`, `discreteFracAvg_empty`,
  `discreteFracAvg_of_nonempty`, `discreteFracAvg_nonneg`, `discreteFracAvg_zero_alpha`,
  `discreteFracAvg_singleton`, and `discreteFracAvg_const_mul`.
* `MeasureTheory.discreteCZIntervals`: maximal dyadic intervals at scale `N ≥ Nmin` whose
  fractional average strictly exceeds `t` while all strictly coarser dyadic ancestors have
  average at most `t`, with `discreteCZIntervals_def`, `mem_discreteCZIntervals`,
  `le_scale_of_mem_discreteCZIntervals`, `lt_discreteFracAvg_of_mem_discreteCZIntervals`, and
  `parent_discreteFracAvg_le_of_mem_discreteCZIntervals`.
* `MeasureTheory.discreteFracAvg_dyadic_le_of_memℓp`,
  `MeasureTheory.tendsto_discreteFracAvg_dyadic_atTop`,
  `MeasureTheory.exists_mem_discreteCZIntervals_of_lt_discreteFracAvg`: `ℓ^p(ℤ)` upper bound,
  large-scale vanishing for `α < 1` and `α ≤ 1 / p`, and existence of a maximal
  Calderón–Zygmund ancestor.
* `MeasureTheory.discreteFracAvg_le_two_rpow_mul_of_mem_discreteCZIntervals`,
  `MeasureTheory.discreteFracAvg_le_two_mul_of_mem_discreteCZIntervals`: upper bounds `≤ 2^{1-α} t`
  and (for `0 ≤ α`) `≤ 2 t` on Calderón–Zygmund intervals.
* `MeasureTheory.pairwiseDisjoint_discreteCZIntervals`,
  `MeasureTheory.abs_le_of_notMem_discreteCZIntervals`,
  `MeasureTheory.exists_superset_mem_discreteCZIntervals_of_lt`,
  `MeasureTheory.finite_discreteCZIntervals`, `MeasureTheory.finite_biUnion_discreteCZIntervals`:
  pairwise disjointness, exterior pointwise bound `|a(n)| ≤ t` when `Nmin = 0` (for `α < 1`,
  `α ≤ 1 / p`), nesting under threshold decrease (for `α < 1`, `α ≤ 1 / p`), and finiteness of
  the Calderón–Zygmund family and its union (for `α ≤ 1 / p`).
* `MeasureTheory.discreteDyadicInterval_subset_symmDilate_of_subset`,
  `MeasureTheory.discreteInterval_subset_adjacent_dyadic`: symmetric 2-fold dilation monotonicity
  and adjacent-dyadic covering / symmetric-dilation containment for short discrete intervals.
* `MeasureTheory.discreteCZIntervals_zero_single_zero`,
  `MeasureTheory.discreteCZIntervals_half_single_zero`: concrete non-vacuity, scale-sharpness,
  and critical-endpoint (`p = 2`, `α = 1 / 2`) witnesses on `Pi.single 0 (2 : ℝ)`.
-/

@[expose] public section

open Finset Filter Set Topology
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Fractional Discrete Averages on `ℤ` -/

/-- The discrete fractional `ℓ^1`-average of `a : ℤ → ℝ` over `J : Finset ℤ` with parameter
`α : ℝ`, given by `|J|^{α - 1} ∑_{k ∈ J} |a(k)|` when `J` is nonempty and `0` when `J = ∅`. -/
noncomputable def discreteFracAvg (α : ℝ) (a : ℤ → ℝ) (J : Finset ℤ) : ℝ :=
  if J.Nonempty then (J.card : ℝ) ^ (α - 1) * ∑ k ∈ J, |a k| else 0

theorem discreteFracAvg_def (α : ℝ) (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteFracAvg α a J =
      if J.Nonempty then (J.card : ℝ) ^ (α - 1) * ∑ k ∈ J, |a k| else 0 := rfl

@[simp]
theorem discreteFracAvg_empty (α : ℝ) (a : ℤ → ℝ) : discreteFracAvg α a ∅ = 0 := by
  simp [discreteFracAvg]

@[simp, grind =]
theorem discreteFracAvg_of_nonempty (α : ℝ) (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteFracAvg α a J = (J.card : ℝ) ^ (α - 1) * ∑ k ∈ J, |a k| := by
  simp [discreteFracAvg, hJ]

/-- Nonnegativity of `discreteFracAvg`. -/
theorem discreteFracAvg_nonneg (α : ℝ) (a : ℤ → ℝ) (J : Finset ℤ) :
    0 ≤ discreteFracAvg α a J := by
  by_cases hJ : J.Nonempty
  · rw [discreteFracAvg_of_nonempty α a hJ]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, discreteFracAvg_empty]

/-- At `α = 0`, `discreteFracAvg 0 a J` equals the ordinary `ℓ^1`-average `(∑ k ∈ J, |a k|) / |J|`
for any nonempty `J : Finset ℤ`. -/
theorem discreteFracAvg_zero_alpha (a : ℤ → ℝ) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteFracAvg 0 a J = (∑ k ∈ J, |a k|) / (J.card : ℝ) := by
  rw [discreteFracAvg_of_nonempty 0 a hJ, zero_sub, Real.rpow_neg_one, inv_mul_eq_div]

/-- Evaluation of `discreteFracAvg` on a singleton `{k}` is `|a k|`. -/
theorem discreteFracAvg_singleton (α : ℝ) (a : ℤ → ℝ) (k : ℤ) :
    discreteFracAvg α a {k} = |a k| := by
  rw [discreteFracAvg_of_nonempty α a (Finset.singleton_nonempty k)]
  simp

/-- Absolute homogeneity of `discreteFracAvg` under scalar multiplication. -/
theorem discreteFracAvg_const_mul (α c : ℝ) (a : ℤ → ℝ) (J : Finset ℤ) :
    discreteFracAvg α (fun k ↦ c * a k) J = |c| * discreteFracAvg α a J := by
  by_cases hJ : J.Nonempty
  · rw [discreteFracAvg_of_nonempty α _ hJ, discreteFracAvg_of_nonempty α a hJ]
    have hsum : ∑ k ∈ J, |c * a k| = |c| * ∑ k ∈ J, |a k| := by
      simp_rw [abs_mul, Finset.mul_sum]
    rw [hsum]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, discreteFracAvg_empty, discreteFracAvg_empty,
      mul_zero]

/-! ### 2. Discrete Calderón–Zygmund Stopping-Time Intervals -/

/-- The family of maximal discrete dyadic pairs `(N, j) : ℕ × ℤ` at scale `N ≥ Nmin` whose
fractional average `discreteFracAvg α a (discreteDyadicInterval N j)` strictly exceeds `t`, while
every strictly coarser dyadic interval `discreteDyadicInterval N' j'` (`N < N'`) containing
`discreteDyadicInterval N j` has fractional average at most `t`. -/
def discreteCZIntervals (Nmin : ℕ) (a : ℤ → ℝ) (α t : ℝ) : Set (ℕ × ℤ) :=
  {q | Nmin ≤ q.1 ∧ t < discreteFracAvg α a (discreteDyadicInterval q.1 q.2) ∧
    ∀ N' j', q.1 < N' → discreteDyadicInterval q.1 q.2 ⊆ discreteDyadicInterval N' j' →
      discreteFracAvg α a (discreteDyadicInterval N' j') ≤ t}

theorem discreteCZIntervals_def (Nmin : ℕ) (a : ℤ → ℝ) (α t : ℝ) :
    discreteCZIntervals Nmin a α t =
      {q | Nmin ≤ q.1 ∧ t < discreteFracAvg α a (discreteDyadicInterval q.1 q.2) ∧
        ∀ N' j', q.1 < N' → discreteDyadicInterval q.1 q.2 ⊆ discreteDyadicInterval N' j' →
          discreteFracAvg α a (discreteDyadicInterval N' j') ≤ t} := rfl

@[simp, grind =]
theorem mem_discreteCZIntervals {Nmin : ℕ} {a : ℤ → ℝ} {α t : ℝ} {q : ℕ × ℤ} :
    q ∈ discreteCZIntervals Nmin a α t ↔
      Nmin ≤ q.1 ∧ t < discreteFracAvg α a (discreteDyadicInterval q.1 q.2) ∧
        ∀ N' j', q.1 < N' → discreteDyadicInterval q.1 q.2 ⊆ discreteDyadicInterval N' j' →
          discreteFracAvg α a (discreteDyadicInterval N' j') ≤ t := Iff.rfl

/-- Scale lower bound `Nmin ≤ q.1` for a Calderón–Zygmund interval `q`. -/
theorem le_scale_of_mem_discreteCZIntervals {Nmin : ℕ} {a : ℤ → ℝ} {α t : ℝ} {q : ℕ × ℤ}
    (hq : q ∈ discreteCZIntervals Nmin a α t) : Nmin ≤ q.1 :=
  hq.1

/-- Strict lower average bound `t < discreteFracAvg α a (discreteDyadicInterval q.1 q.2)` for a
Calderón–Zygmund interval `q`. -/
theorem lt_discreteFracAvg_of_mem_discreteCZIntervals {Nmin : ℕ} {a : ℤ → ℝ} {α t : ℝ}
    {q : ℕ × ℤ} (hq : q ∈ discreteCZIntervals Nmin a α t) :
    t < discreteFracAvg α a (discreteDyadicInterval q.1 q.2) :=
  hq.2.1

/-- Ancestor average upper bound `≤ t` for any strictly coarser dyadic interval containing a
Calderón–Zygmund interval `q`. -/
theorem parent_discreteFracAvg_le_of_mem_discreteCZIntervals {Nmin : ℕ} {a : ℤ → ℝ} {α t : ℝ}
    {q : ℕ × ℤ} (hq : q ∈ discreteCZIntervals Nmin a α t) {N' : ℕ} {j' : ℤ} (hN : q.1 < N')
    (hsub : discreteDyadicInterval q.1 q.2 ⊆ discreteDyadicInterval N' j') :
    discreteFracAvg α a (discreteDyadicInterval N' j') ≤ t :=
  hq.2.2 N' j' hN hsub

/-! ### 3. `ℓ^p(ℤ)` Decay and Stopping-Time Existence -/

private lemma memℓp_summable_rpow {a : ℤ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) : Summable (fun k : ℤ ↦ |a k| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact hp0
  have hs := ha.summable hpos
  simpa only [Real.norm_eq_abs, htoReal] using hs

private lemma holderConjugate_of_one_lt {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  field_simp
  ring

private lemma discreteFracAvg_dyadic_le_sum_rpow (α : ℝ) (a : ℤ → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (N : ℕ) (j : ℤ) :
    discreteFracAvg α a (discreteDyadicInterval N j) ≤
      (2 ^ N : ℝ) ^ (α - 1 / p) * (∑ k ∈ discreteDyadicInterval N j, |a k| ^ p) ^ (1 / p) := by
  let J : Finset ℤ := discreteDyadicInterval N j
  have hJne : J.Nonempty := discreteDyadicInterval_nonempty N j
  rw [discreteFracAvg_of_nonempty α a hJne]
  have hcard : (J.card : ℝ) = (2 ^ N : ℝ) := by
    simp [J]
  have hcard_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · simp only [div_one, Real.rpow_one, hcard]
    exact le_rfl
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := holderConjugate_of_one_lt hpgt
    have hinvq : 1 / q = 1 - 1 / p := by
      have h := hpq.inv_add_inv_eq_inv
      simp only [one_div] at h ⊢
      linarith
    have hholder : ∑ k ∈ J, |a k| ≤
        (∑ k ∈ J, |a k| ^ p) ^ (1 / p) * (J.card : ℝ) ^ (1 - 1 / p) := by
      have hraw := Real.inner_le_Lp_mul_Lq_of_nonneg (s := J) hpq
        (fun k _ ↦ abs_nonneg (a k)) (fun _ _ ↦ zero_le_one)
      simpa [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, hinvq] using hraw
    have hpow_nonneg : 0 ≤ (J.card : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (J.card : ℝ) ^ (α - 1) * ∑ k ∈ J, |a k|
        ≤ (J.card : ℝ) ^ (α - 1) *
            ((∑ k ∈ J, |a k| ^ p) ^ (1 / p) * (J.card : ℝ) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left hholder hpow_nonneg
      _ = ((2 ^ N : ℝ) ^ (α - 1) * (2 ^ N : ℝ) ^ (1 - 1 / p)) *
            (∑ k ∈ J, |a k| ^ p) ^ (1 / p) := by
          rw [hcard]; ring
      _ = (2 ^ N : ℝ) ^ (α - 1 / p) * (∑ k ∈ J, |a k| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_add hcard_pos, show (α - 1) + (1 - 1 / p) = α - 1 / p by ring]

/-- Upper bound for the fractional average on a dyadic interval `I_{N,j}` in terms of the global
`ℓ^p(ℤ)` norm when `1 ≤ p` and `a ∈ ℓ^p(ℤ)`. -/
theorem discreteFracAvg_dyadic_le_of_memℓp (α : ℝ) {a : ℤ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : Memℓp a (ENNReal.ofReal p)) (N : ℕ) (j : ℤ) :
    discreteFracAvg α a (discreteDyadicInterval N j) ≤
      (2 ^ N : ℝ) ^ (α - 1 / p) * (∑' k : ℤ, |a k| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs := memℓp_summable_rpow hp ha
  have hsum_nonneg : 0 ≤ ∑ k ∈ discreteDyadicInterval N j, |a k| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsum_le : ∑ k ∈ discreteDyadicInterval N j, |a k| ^ p ≤ ∑' k : ℤ, |a k| ^ p :=
    hs.sum_le_tsum (discreteDyadicInterval N j) (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hrpow_le : (∑ k ∈ discreteDyadicInterval N j, |a k| ^ p) ^ (1 / p) ≤
      (∑' k : ℤ, |a k| ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow hsum_nonneg hsum_le (one_div_nonneg.mpr hp0.le)
  exact (discreteFracAvg_dyadic_le_sum_rpow α a hp N j).trans
    (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by positivity) _))

private lemma two_pow_rpow_eq (N : ℕ) (x : ℝ) : (2 ^ N : ℝ) ^ x = ((2 : ℝ) ^ x) ^ N := by
  rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ x) N, ← Real.rpow_mul (by norm_num), mul_comm (N : ℝ) x]

/-- Vanishing of the fractional dyadic average along nested dyadic ancestors containing `k` as the
scale `N → ∞`, provided `1 ≤ p`, `α < 1`, `α ≤ 1 / p`, and `a ∈ ℓ^p(ℤ)`. -/
theorem tendsto_discreteFracAvg_dyadic_atTop {α : ℝ} {a : ℤ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hα1 : α < 1) (hα : α ≤ 1 / p) (ha : Memℓp a (ENNReal.ofReal p)) (k : ℤ) :
    Tendsto
      (fun N : ℕ ↦ discreteFracAvg α a (discreteDyadicInterval N (discreteDyadicIndex N k)))
      atTop (𝓝 0) := by
  rcases lt_or_eq_of_le hα with hα_lt | rfl
  · let r : ℝ := (2 : ℝ) ^ (α - 1 / p)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hα_lt)
    have hpow : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
    have hlim : Tendsto (fun N : ℕ ↦ r ^ N * (∑' m : ℤ, |a m| ^ p) ^ (1 / p)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul_const ((∑' m : ℤ, |a m| ^ p) ^ (1 / p))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N ↦ discreteFracAvg_nonneg α a _) (fun N ↦ ?_)
    have hle := discreteFracAvg_dyadic_le_of_memℓp α hp ha N (discreteDyadicIndex N k)
    rwa [← two_pow_rpow_eq N (α - 1 / p)]
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hs := memℓp_summable_rpow hp ha
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hδ : 0 < (ε / 2) ^ p := Real.rpow_pos_of_pos hε2 p
    obtain ⟨s, hs_tail⟩ := Metric.tendsto_atTop.mp hs.hasSum ((ε / 2) ^ p) hδ
    have htail_lt : ∀ I : Finset ℤ, ∑ m ∈ I \ s, |a m| ^ p < (ε / 2) ^ p := by
      intro I
      have hs_dist := hs_tail s le_rfl
      have hs_le : ∑ m ∈ s, |a m| ^ p ≤ ∑' m : ℤ, |a m| ^ p :=
        hs.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)] at hs_dist
      have hunion_le : ∑ m ∈ s, |a m| ^ p + ∑ m ∈ I \ s, |a m| ^ p ≤ ∑' m : ℤ, |a m| ^ p := by
        rw [← Finset.sum_union disjoint_sdiff_self_right]
        exact hs.sum_le_tsum (s ∪ I \ s) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      linarith
    let r₁ : ℝ := (2 : ℝ) ^ (1 / p - 1)
    have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (by norm_num) _
    have hr₁_lt : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hα1)
    have hpow₁ : Tendsto (fun N : ℕ ↦ r₁ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_pos.le hr₁_lt
    have hlim₁ : Tendsto (fun N : ℕ ↦ r₁ ^ N * ∑ m ∈ s, |a m|) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow₁.mul_const (∑ m ∈ s, |a m|)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim₁ (ε / 2) hε2
    refine ⟨N₀, fun N hN ↦ ?_⟩
    let I : Finset ℤ := discreteDyadicInterval N (discreteDyadicIndex N k)
    have hIne : I.Nonempty := discreteDyadicInterval_nonempty N (discreteDyadicIndex N k)
    have hcard : (I.card : ℝ) = (2 ^ N : ℝ) := by simp [I]
    have hsplit_fn : ∀ f : ℤ → ℝ, ∑ m ∈ I, f m = ∑ m ∈ I ∩ s, f m + ∑ m ∈ I \ s, f m := by
      intro f
      have hI_eq : I = I ∩ s ∪ I \ s := by
        ext m; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hI_disj : Disjoint (I ∩ s) (I \ s) := Finset.disjoint_left.mpr
        fun m hm1 hm2 ↦ (Finset.mem_sdiff.mp hm2).2 (Finset.mem_inter.mp hm1).2
      conv_lhs => rw [hI_eq, Finset.sum_union hI_disj]
    have hsplit : ∑ m ∈ I, |a m| = ∑ m ∈ I ∩ s, |a m| + ∑ m ∈ I \ s, |a m| :=
      hsplit_fn (fun m ↦ |a m|)
    have hpart₁ : (2 ^ N : ℝ) ^ (1 / p - 1) * ∑ m ∈ I ∩ s, |a m| < ε / 2 := by
      have hle_s : ∑ m ∈ I ∩ s, |a m| ≤ ∑ m ∈ s, |a m| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ ↦ abs_nonneg _
      have hmul_le : (2 ^ N : ℝ) ^ (1 / p - 1) * ∑ m ∈ I ∩ s, |a m| ≤
          r₁ ^ N * ∑ m ∈ s, |a m| := by
        rw [two_pow_rpow_eq N (1 / p - 1)]
        exact mul_le_mul_of_nonneg_left hle_s (pow_nonneg hr₁_pos.le N)
      have hball := hN₀ N hN
      have hnn : 0 ≤ r₁ ^ N * ∑ m ∈ s, |a m| :=
        mul_nonneg (pow_nonneg hr₁_pos.le N) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hball
      exact hmul_le.trans_lt hball
    let b : ℤ → ℝ := fun m ↦ if m ∈ s then 0 else a m
    have hb_sum : ∑ m ∈ I \ s, |a m| = ∑ m ∈ I, |b m| := by
      rw [hsplit_fn (fun m ↦ |b m|)]
      have hzero : ∑ m ∈ I ∩ s, |b m| = 0 := Finset.sum_eq_zero fun m hm ↦ by
        simp [b, (Finset.mem_inter.mp hm).2]
      have heq : ∑ m ∈ I \ s, |b m| = ∑ m ∈ I \ s, |a m| :=
        Finset.sum_congr rfl fun m hm ↦ by simp [b, (Finset.mem_sdiff.mp hm).2]
      linarith
    have hb_rpow : ∑ m ∈ I, |b m| ^ p = ∑ m ∈ I \ s, |a m| ^ p := by
      rw [hsplit_fn (fun m ↦ |b m| ^ p)]
      have hzero : ∑ m ∈ I ∩ s, |b m| ^ p = 0 := Finset.sum_eq_zero fun m hm ↦ by
        simp [b, (Finset.mem_inter.mp hm).2, Real.zero_rpow hp0.ne']
      have heq : ∑ m ∈ I \ s, |b m| ^ p = ∑ m ∈ I \ s, |a m| ^ p :=
        Finset.sum_congr rfl fun m hm ↦ by simp [b, (Finset.mem_sdiff.mp hm).2]
      linarith
    have hpart₂ : (2 ^ N : ℝ) ^ (1 / p - 1) * ∑ m ∈ I \ s, |a m| ≤ ε / 2 := by
      have havg_eq : (2 ^ N : ℝ) ^ (1 / p - 1) * ∑ m ∈ I \ s, |a m| =
          discreteFracAvg (1 / p) b I := by
        rw [hb_sum, discreteFracAvg_of_nonempty (1 / p) b hIne, hcard]
      have hbd := discreteFracAvg_dyadic_le_sum_rpow (1 / p) b hp N (discreteDyadicIndex N k)
      change discreteFracAvg (1 / p) b I ≤ _ at hbd
      rw [sub_self, Real.rpow_zero, one_mul, hb_rpow] at hbd
      have hsum_nn : 0 ≤ ∑ m ∈ I \ s, |a m| ^ p :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hrpow_le : (∑ m ∈ I \ s, |a m| ^ p) ^ (1 / p) ≤ ((ε / 2) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hsum_nn (htail_lt I).le (one_div_nonneg.mpr hp0.le)
      have hcancel : ((ε / 2) ^ p) ^ (1 / p) = ε / 2 := by
        rw [← Real.rpow_mul hε2.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      exact havg_eq ▸ hbd.trans (hrpow_le.trans_eq hcancel)
    have havg_lt : discreteFracAvg (1 / p) a I < ε := by
      rw [discreteFracAvg_of_nonempty (1 / p) a hIne, hcard, hsplit, mul_add]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (discreteFracAvg_nonneg (1 / p) a _)]
    exact havg_lt

private lemma discreteDyadicInterval_subset_of_le_of_mem {N M : ℕ} (hNM : N ≤ M) {j k : ℤ}
    (hk : k ∈ discreteDyadicInterval N j) :
    discreteDyadicInterval N j ⊆ discreteDyadicInterval M (discreteDyadicIndex M k) := by
  have hkM : k ∈ discreteDyadicInterval M (discreteDyadicIndex M k) :=
    mem_discreteDyadicInterval_self M k
  rcases discreteDyadicInterval_nested_or_disjoint N M j (discreteDyadicIndex M k) with
    hsub | hsup | hdisj
  · exact hsub
  · have hcard : (discreteDyadicInterval M (discreteDyadicIndex M k)).card ≤
        (discreteDyadicInterval N j).card := Finset.card_le_card hsup
    rw [card_discreteDyadicInterval, card_discreteDyadicInterval] at hcard
    have hMN : M ≤ N := by
      by_contra hlt
      push Not at hlt
      have hpow : 2 ^ N < 2 ^ M := Nat.pow_lt_pow_right (by norm_num) hlt
      omega
    have heq : N = M := le_antisymm hNM hMN
    subst heq
    have hj : discreteDyadicIndex N k = j := mem_discreteDyadicInterval_iff_index_eq.mp hk
    rw [hj]
  · exact absurd hkM (Finset.disjoint_left.mp hdisj hk)

/-- Existence of a maximal Calderón–Zygmund ancestor `q ∈ discreteCZIntervals Nmin a α t`
containing any dyadic interval `I_{N,j}` (`Nmin ≤ N`) whose fractional average exceeds `t > 0`,
under `1 ≤ p`, `α < 1`, `α ≤ 1 / p`, and `a ∈ ℓ^p(ℤ)`. -/
theorem exists_mem_discreteCZIntervals_of_lt_discreteFracAvg {α t : ℝ} {a : ℤ → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hα1 : α < 1) (hα : α ≤ 1 / p) (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t)
    {Nmin N : ℕ} (hNmin : Nmin ≤ N) {j : ℤ}
    (hlt : t < discreteFracAvg α a (discreteDyadicInterval N j)) :
    ∃ q ∈ discreteCZIntervals Nmin a α t,
      N ≤ q.1 ∧ discreteDyadicInterval N j ⊆ discreteDyadicInterval q.1 q.2 := by
  obtain ⟨k, hk⟩ := discreteDyadicInterval_nonempty N j
  have hk_idx : discreteDyadicIndex N k = j := mem_discreteDyadicInterval_iff_index_eq.mp hk
  have htend := tendsto_discreteFracAvg_dyadic_atTop hp hα1 hα ha k
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend t ht
  let S : Set ℕ :=
    {M | N ≤ M ∧ t < discreteFracAvg α a (discreteDyadicInterval M (discreteDyadicIndex M k))}
  have hNS : N ∈ S := ⟨le_rfl, hk_idx.symm ▸ hlt⟩
  have hSbdd : BddAbove S := by
    refine ⟨M₀, fun M hM ↦ ?_⟩
    by_contra hltM
    push Not at hltM
    have hball := hM₀ M hltM.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (discreteFracAvg_nonneg α a _)] at hball
    exact absurd hM.2 (not_lt.mpr hball.le)
  let Nstar : ℕ := sSup S
  have hNstar_mem : Nstar ∈ S := Nat.sSup_mem ⟨N, hNS⟩ hSbdd
  refine ⟨(Nstar, discreteDyadicIndex Nstar k), ?_, hNstar_mem.1,
    discreteDyadicInterval_subset_of_le_of_mem hNstar_mem.1 hk⟩
  rw [mem_discreteCZIntervals]
  refine ⟨hNmin.trans hNstar_mem.1, hNstar_mem.2, fun N' j' hN' hsub ↦ ?_⟩
  have hkN' : k ∈ discreteDyadicInterval N' j' := hsub (mem_discreteDyadicInterval_self Nstar k)
  have hj' : j' = discreteDyadicIndex N' k :=
    (mem_discreteDyadicInterval_iff_index_eq.mp hkN').symm
  rw [hj']
  by_contra hgt
  push Not at hgt
  have hN'S : N' ∈ S := ⟨hNstar_mem.1.trans hN'.le, hgt⟩
  have hle : N' ≤ Nstar := le_csSup hSbdd hN'S
  omega

/-! ### 4. Upper Bounds, Disjointness, Exterior Bound, Nesting, and Finiteness -/

/-- Fractional upper bound `discreteFracAvg α a (discreteDyadicInterval q.1 q.2) ≤ 2^{1 - α} * t`
on every Calderón–Zygmund interval `q`. -/
theorem discreteFracAvg_le_two_rpow_mul_of_mem_discreteCZIntervals {Nmin : ℕ} {a : ℤ → ℝ}
    {α t : ℝ} {q : ℕ × ℤ} (hq : q ∈ discreteCZIntervals Nmin a α t) :
    discreteFracAvg α a (discreteDyadicInterval q.1 q.2) ≤ 2 ^ (1 - α) * t := by
  let N : ℕ := q.1
  let j : ℤ := q.2
  let j' : ℤ := discreteDyadicParentIndex j
  have hsub : discreteDyadicInterval N j ⊆ discreteDyadicInterval (N + 1) j' :=
    discreteDyadicInterval_subset_parent N j
  have hparent : discreteFracAvg α a (discreteDyadicInterval (N + 1) j') ≤ t :=
    parent_discreteFracAvg_le_of_mem_discreteCZIntervals hq (Nat.lt_succ_self N) hsub
  rw [discreteFracAvg_of_nonempty α a (discreteDyadicInterval_nonempty N j)]
  rw [discreteFracAvg_of_nonempty α a (discreteDyadicInterval_nonempty (N + 1) j')] at hparent
  simp only [card_discreteDyadicInterval, Nat.cast_pow, Nat.cast_ofNat] at hparent ⊢
  have hsum_le : ∑ k ∈ discreteDyadicInterval N j, |a k| ≤
      ∑ k ∈ discreteDyadicInterval (N + 1) j', |a k| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  have h2pow : (2 : ℝ) ^ N > 0 := by positivity
  have h2rpow : (2 : ℝ) ^ (1 - α) > 0 := Real.rpow_pos_of_pos (by norm_num) _
  have hscale : ((2 : ℝ) ^ N) ^ (α - 1) =
      (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (N + 1)) ^ (α - 1) := by
    rw [pow_succ', Real.mul_rpow (by norm_num) h2pow.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (1 - α) + (α - 1) = 0 by ring,
      Real.rpow_zero, one_mul]
  calc ((2 : ℝ) ^ N) ^ (α - 1) * ∑ k ∈ discreteDyadicInterval N j, |a k|
      ≤ ((2 : ℝ) ^ N) ^ (α - 1) * ∑ k ∈ discreteDyadicInterval (N + 1) j', |a k| :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg h2pow.le _)
    _ = (2 : ℝ) ^ (1 - α) *
          (((2 : ℝ) ^ (N + 1)) ^ (α - 1) * ∑ k ∈ discreteDyadicInterval (N + 1) j', |a k|) := by
        rw [hscale, mul_assoc]
    _ ≤ (2 : ℝ) ^ (1 - α) * t := mul_le_mul_of_nonneg_left hparent h2rpow.le

/-- Classical doubling upper bound `discreteFracAvg α a (discreteDyadicInterval q.1 q.2) ≤ 2 * t`
on every Calderón–Zygmund interval `q` when `0 ≤ α`. -/
theorem discreteFracAvg_le_two_mul_of_mem_discreteCZIntervals {Nmin : ℕ} {a : ℤ → ℝ}
    {α t : ℝ} (hα : 0 ≤ α) {q : ℕ × ℤ} (hq : q ∈ discreteCZIntervals Nmin a α t) :
    discreteFracAvg α a (discreteDyadicInterval q.1 q.2) ≤ 2 * t := by
  have ht_nonneg : 0 ≤ t :=
    (discreteFracAvg_nonneg α a _).trans
      (parent_discreteFracAvg_le_of_mem_discreteCZIntervals hq (Nat.lt_succ_self q.1)
        (discreteDyadicInterval_subset_parent q.1 q.2))
  have hpow : (2 : ℝ) ^ (1 - α) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - α ≤ 1)
  exact (discreteFracAvg_le_two_rpow_mul_of_mem_discreteCZIntervals hq).trans
    (mul_le_mul_of_nonneg_right hpow ht_nonneg)

/-- Pairwise disjointness of the discrete dyadic intervals in `discreteCZIntervals Nmin a α t`. -/
theorem pairwiseDisjoint_discreteCZIntervals (Nmin : ℕ) (a : ℤ → ℝ) (α t : ℝ) :
    (discreteCZIntervals Nmin a α t).PairwiseDisjoint
      (fun q ↦ discreteDyadicInterval q.1 q.2) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rcases discreteDyadicInterval_nested_or_disjoint q₁.1 q₂.1 q₁.2 q₂.2 with
    hsub | hsup | hdisj
  · exfalso
    have hcard : (discreteDyadicInterval q₁.1 q₁.2).card ≤
        (discreteDyadicInterval q₂.1 q₂.2).card := Finset.card_le_card hsub
    rw [card_discreteDyadicInterval, card_discreteDyadicInterval] at hcard
    have hscale : q₁.1 ≤ q₂.1 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
    rcases eq_or_lt_of_le hscale with heq | hlt
    · obtain ⟨k, hk⟩ := discreteDyadicInterval_nonempty q₁.1 q₁.2
      have hk₂ : k ∈ discreteDyadicInterval q₂.1 q₂.2 := hsub hk
      have hj : q₁.2 = q₂.2 := by
        rw [← mem_discreteDyadicInterval_iff_index_eq.mp hk,
          ← mem_discreteDyadicInterval_iff_index_eq.mp hk₂, heq]
      exact hne (Prod.ext heq hj)
    · exact absurd (lt_discreteFracAvg_of_mem_discreteCZIntervals hq₂)
        (not_lt.mpr (parent_discreteFracAvg_le_of_mem_discreteCZIntervals hq₁ hlt hsub))
  · exfalso
    have hcard : (discreteDyadicInterval q₂.1 q₂.2).card ≤
        (discreteDyadicInterval q₁.1 q₁.2).card := Finset.card_le_card hsup
    rw [card_discreteDyadicInterval, card_discreteDyadicInterval] at hcard
    have hscale : q₂.1 ≤ q₁.1 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
    rcases eq_or_lt_of_le hscale with heq | hlt
    · obtain ⟨k, hk⟩ := discreteDyadicInterval_nonempty q₂.1 q₂.2
      have hk₁ : k ∈ discreteDyadicInterval q₁.1 q₁.2 := hsup hk
      have hj : q₁.2 = q₂.2 := by
        rw [← mem_discreteDyadicInterval_iff_index_eq.mp hk₁,
          ← mem_discreteDyadicInterval_iff_index_eq.mp hk, heq]
      exact hne (Prod.ext heq.symm hj)
    · exact absurd (lt_discreteFracAvg_of_mem_discreteCZIntervals hq₁)
        (not_lt.mpr (parent_discreteFracAvg_le_of_mem_discreteCZIntervals hq₂ hlt hsup))
  · exact hdisj

/-- Pointwise exterior bound: when `Nmin = 0`, `1 ≤ p`, `α < 1`, `α ≤ 1 / p`, `a ∈ ℓ^p(ℤ)`, and
`0 < t`, every `n : ℤ` outside the Calderón–Zygmund union satisfies `|a n| ≤ t`. -/
theorem abs_le_of_notMem_discreteCZIntervals {α t : ℝ} {a : ℤ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hα1 : α < 1) (hα : α ≤ 1 / p) (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t) {n : ℤ}
    (hn : n ∉ ⋃ q ∈ discreteCZIntervals 0 a α t, (discreteDyadicInterval q.1 q.2 : Set ℤ)) :
    |a n| ≤ t := by
  by_contra hlt
  push Not at hlt
  have havg : t < discreteFracAvg α a (discreteDyadicInterval 0 n) := by
    rwa [discreteDyadicInterval_zero, discreteFracAvg_singleton]
  obtain ⟨q, hq, -, hsub⟩ :=
    exists_mem_discreteCZIntervals_of_lt_discreteFracAvg hp hα1 hα ha ht (Nat.zero_le 0) havg
  have hn_mem : n ∈ discreteDyadicInterval q.1 q.2 := by
    apply hsub
    rw [discreteDyadicInterval_zero]
    exact Finset.mem_singleton_self n
  exact hn (Set.mem_biUnion hq hn_mem)

/-- Nesting under threshold decrease: if `0 < t₂ < t₁`, `1 ≤ p`, `α < 1`, `α ≤ 1 / p`, and
`a ∈ ℓ^p(ℤ)`, then every interval in `discreteCZIntervals Nmin a α t₁` is contained in some
interval in `discreteCZIntervals Nmin a α t₂`. -/
theorem exists_superset_mem_discreteCZIntervals_of_lt {Nmin : ℕ} {α t₁ t₂ : ℝ} {a : ℤ → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hα1 : α < 1) (hα : α ≤ 1 / p) (ha : Memℓp a (ENNReal.ofReal p))
    (ht₂ : 0 < t₂) (ht : t₂ < t₁) {q₁ : ℕ × ℤ} (hq₁ : q₁ ∈ discreteCZIntervals Nmin a α t₁) :
    ∃ q₂ ∈ discreteCZIntervals Nmin a α t₂,
      discreteDyadicInterval q₁.1 q₁.2 ⊆ discreteDyadicInterval q₂.1 q₂.2 := by
  have hlt : t₂ < discreteFracAvg α a (discreteDyadicInterval q₁.1 q₁.2) :=
    ht.trans (lt_discreteFracAvg_of_mem_discreteCZIntervals hq₁)
  obtain ⟨q₂, hq₂, -, hsub⟩ := exists_mem_discreteCZIntervals_of_lt_discreteFracAvg hp hα1 hα ha ht₂
    (le_scale_of_mem_discreteCZIntervals hq₁) hlt
  exact ⟨q₂, hq₂, hsub⟩

/-- Finiteness of the Calderón–Zygmund index set `discreteCZIntervals Nmin a α t` for
`1 ≤ p`, `α ≤ 1 / p`, `a ∈ ℓ^p(ℤ)`, and `0 < t`. -/
theorem finite_discreteCZIntervals (Nmin : ℕ) {α t : ℝ} {a : ℤ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hα : α ≤ 1 / p) (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t) :
    (discreteCZIntervals Nmin a α t).Finite := by
  by_contra hinf
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs := memℓp_summable_rpow hp ha
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  let M : ℕ := Nat.floor ((∑' k : ℤ, |a k| ^ p) / t ^ p) + 1
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
  have hpw : (F : Set (ℕ × ℤ)).PairwiseDisjoint (fun q ↦ discreteDyadicInterval q.1 q.2) :=
    (pairwiseDisjoint_discreteCZIntervals Nmin a α t).subset hFsub
  have hlower : (F.card : ℝ) * t ^ p ≤
      ∑ q ∈ F, ∑ k ∈ discreteDyadicInterval q.1 q.2, |a k| ^ p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hqcz : q ∈ discreteCZIntervals Nmin a α t := hFsub hq
    have hpow_le : (2 ^ q.1 : ℝ) ^ (α - 1 / p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_pow q.1 2 (by norm_num))
        (sub_nonpos.mpr hα)
    have hsum_nonneg : 0 ≤ ∑ k ∈ discreteDyadicInterval q.1 q.2, |a k| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hlt_rpow : t < (∑ k ∈ discreteDyadicInterval q.1 q.2, |a k| ^ p) ^ (1 / p) := by
      calc t < discreteFracAvg α a (discreteDyadicInterval q.1 q.2) :=
            lt_discreteFracAvg_of_mem_discreteCZIntervals hqcz
        _ ≤ (2 ^ q.1 : ℝ) ^ (α - 1 / p) *
              (∑ k ∈ discreteDyadicInterval q.1 q.2, |a k| ^ p) ^ (1 / p) :=
            discreteFracAvg_dyadic_le_sum_rpow α a hp q.1 q.2
        _ ≤ 1 * (∑ k ∈ discreteDyadicInterval q.1 q.2, |a k| ^ p) ^ (1 / p) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hsum_nonneg _)
        _ = (∑ k ∈ discreteDyadicInterval q.1 q.2, |a k| ^ p) ^ (1 / p) := one_mul _
    have htp_lt := Real.rpow_lt_rpow ht.le hlt_rpow hp0
    rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at htp_lt
    exact htp_lt.le
  have hupper : ∑ q ∈ F, ∑ k ∈ discreteDyadicInterval q.1 q.2, |a k| ^ p ≤
      ∑' k : ℤ, |a k| ^ p := by
    rw [← Finset.sum_biUnion hpw]
    exact hs.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hM_le : (M : ℝ) ≤ (∑' k : ℤ, |a k| ^ p) / t ^ p := by
    rw [← hFcard, le_div_iff₀ htp_pos]
    exact hlower.trans hupper
  have hM_gt : (∑' k : ℤ, |a k| ^ p) / t ^ p < (M : ℝ) := by
    dsimp only [M]
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

/-- Finiteness of the union of all Calderón–Zygmund intervals for `1 ≤ p`, `α ≤ 1 / p`,
`a ∈ ℓ^p(ℤ)`, and `0 < t`. -/
theorem finite_biUnion_discreteCZIntervals (Nmin : ℕ) {α t : ℝ} {a : ℤ → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hα : α ≤ 1 / p) (ha : Memℓp a (ENNReal.ofReal p)) (ht : 0 < t) :
    (⋃ q ∈ discreteCZIntervals Nmin a α t, (discreteDyadicInterval q.1 q.2 : Set ℤ)).Finite :=
  (finite_discreteCZIntervals Nmin hp hα ha ht).biUnion fun q _ ↦
    (discreteDyadicInterval q.1 q.2).finite_toSet

/-! ### 5. Dilation Monotonicity and Adjacent-Dyadic Covering -/

/-- Monotonicity of the symmetric 2-fold dilation under dyadic interval inclusion across scales
`N ≤ N'`. -/
theorem discreteDyadicInterval_subset_symmDilate_of_subset {N N' : ℕ} {j j' : ℤ} (hN : N ≤ N')
    (hsub : discreteDyadicInterval N j ⊆ discreteDyadicInterval N' j') :
    discreteDyadicSymmDilate 2 N j ⊆ discreteDyadicSymmDilate 2 N' j' := by
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hpow : (2 ^ N : ℤ) ≤ (2 ^ N' : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hN
  have hLmem : (j - 1) * (2 ^ N : ℤ) + 1 ∈ discreteDyadicInterval N' j' := by
    apply hsub
    rw [mem_discreteDyadicInterval]
    exact ⟨le_rfl, by nlinarith⟩
  have hRmem : j * (2 ^ N : ℤ) ∈ discreteDyadicInterval N' j' := by
    apply hsub
    rw [mem_discreteDyadicInterval]
    exact ⟨by nlinarith, le_rfl⟩
  rw [mem_discreteDyadicInterval] at hLmem hRmem
  intro k hk
  rw [mem_discreteDyadicSymmDilate] at hk ⊢
  push_cast at hk ⊢
  constructor <;> linarith

/-- Adjacent-dyadic covering and symmetric-dilation containment: any nonempty discrete interval
`[u, v] ∩ ℤ` of cardinality strictly less than `2 ^ N` is covered by the two adjacent dyadic
intervals `I_{N, j₁}` and `I_{N, j₁ + 1}` (with `j₁ = discreteDyadicIndex N u`), and lies inside
both `discreteDyadicSymmDilate 2 N j₁` and `discreteDyadicSymmDilate 2 N (j₁ + 1)`. -/
theorem discreteInterval_subset_adjacent_dyadic {u v : ℤ} {N : ℕ} (huv : u ≤ v)
    (hcard : (Finset.Icc u v).card < 2 ^ N) :
    Finset.Icc u v ⊆
        discreteDyadicInterval N (discreteDyadicIndex N u) ∪
          discreteDyadicInterval N (discreteDyadicIndex N u + 1) ∧
      ∀ m ∈ Finset.Icc u v,
        m ∈ discreteDyadicSymmDilate 2 N (discreteDyadicIndex N u) ∧
          m ∈ discreteDyadicSymmDilate 2 N (discreteDyadicIndex N u + 1) := by
  set j₁ : ℤ := discreteDyadicIndex N u
  have hu : u ∈ discreteDyadicInterval N j₁ := mem_discreteDyadicInterval_self N u
  rw [mem_discreteDyadicInterval] at hu
  have hcard_int : ((Finset.Icc u v).card : ℤ) < (2 ^ N : ℤ) := by exact_mod_cast hcard
  have hlen : v + 1 - u < (2 ^ N : ℤ) := by
    rwa [Int.card_Icc, Int.toNat_of_nonneg (by omega)] at hcard_int
  have h2 : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have hm_bounds : ∀ m ∈ Finset.Icc u v,
      (j₁ - 1) * (2 ^ N : ℤ) + 1 ≤ m ∧ m ≤ (j₁ + 1) * (2 ^ N : ℤ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨hmL, hmR⟩ := hm_bounds m hm
    rw [Finset.mem_union, mem_discreteDyadicInterval, mem_discreteDyadicInterval]
    by_cases hmid : m ≤ j₁ * (2 ^ N : ℤ)
    · left; exact ⟨hmL, hmid⟩
    · right; exact ⟨by linarith, by linarith⟩
  · obtain ⟨hmL, hmR⟩ := hm_bounds m hm
    simp only [mem_discreteDyadicSymmDilate]
    push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 6. Concrete Non-Vacuity, Scale-Sharpness, and Critical-Endpoint Witnesses -/

private lemma sum_abs_single_zero_le (J : Finset ℤ) :
    ∑ k ∈ J, |Pi.single (M := fun _ : ℤ ↦ ℝ) 0 (2 : ℝ) k| ≤ 2 := by
  have hterm : ∀ k ∈ J, |Pi.single (M := fun _ : ℤ ↦ ℝ) 0 (2 : ℝ) k| ≤
      if k = 0 then (2 : ℝ) else 0 := by
    intro k _
    by_cases hk : k = 0 <;> simp [hk]
  calc ∑ k ∈ J, |Pi.single (M := fun _ : ℤ ↦ ℝ) 0 (2 : ℝ) k|
      ≤ ∑ k ∈ J, (if k = 0 then (2 : ℝ) else 0) := Finset.sum_le_sum hterm
    _ = if (0 : ℤ) ∈ J then 2 else 0 := Finset.sum_ite_eq' J 0 (fun _ ↦ (2 : ℝ))
    _ ≤ 2 := by split_ifs <;> norm_num

/-- Non-vacuity and scale-sharpness witness on `a = Pi.single 0 (2 : ℝ)` at `α = 0`, `t = 3 / 2`:
`(0, 0)` belongs to `discreteCZIntervals 0 a 0 (3 / 2)`, whereas `discreteCZIntervals 1 a 0 (3 / 2)`
is empty. -/
theorem discreteCZIntervals_zero_single_zero :
    (0, 0) ∈ discreteCZIntervals 0 (Pi.single 0 (2 : ℝ)) 0 (3 / 2) ∧
      discreteCZIntervals 1 (Pi.single 0 (2 : ℝ)) 0 (3 / 2) = ∅ := by
  let a : ℤ → ℝ := Pi.single 0 (2 : ℝ)
  have havg_le_of_one_le : ∀ {N : ℕ} (hN : 1 ≤ N) (j : ℤ),
      discreteFracAvg 0 a (discreteDyadicInterval N j) ≤ 3 / 2 := by
    intro N hN j
    rw [discreteFracAvg_zero_alpha a (discreteDyadicInterval_nonempty N j),
      card_discreteDyadicInterval]
    have hpow2 : (2 : ℝ) ≤ (2 ^ N : ℕ) := by
      exact_mod_cast (by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN)
    have hcard_pos : (0 : ℝ) < (2 ^ N : ℕ) := by positivity
    calc (∑ k ∈ discreteDyadicInterval N j, |a k|) / (2 ^ N : ℕ)
        ≤ 2 / (2 ^ N : ℕ) := div_le_div_of_nonneg_right (sum_abs_single_zero_le _) hcard_pos.le
      _ ≤ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow2
      _ ≤ 3 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [mem_discreteCZIntervals]
    refine ⟨le_rfl, ?_, fun N' j' hN' _ ↦ havg_le_of_one_le hN' j'⟩
    rw [discreteDyadicInterval_zero, discreteFracAvg_singleton]
    dsimp only [a]
    norm_num
  · rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    exact absurd (lt_discreteFracAvg_of_mem_discreteCZIntervals hq)
      (not_lt.mpr (havg_le_of_one_le (le_scale_of_mem_discreteCZIntervals hq) q.2))

/-- Critical-endpoint (`p = 2`, `α = 1 / 2`) non-vacuity, scale-sharpness, finiteness, and
large-scale vanishing witness on `a = Pi.single 0 (2 : ℝ)`: `(0, 0)` belongs to
`discreteCZIntervals 0 a (1 / 2) (3 / 2)`, `discreteCZIntervals 1 a (1 / 2) (3 / 2)` is empty,
`discreteCZIntervals 0 a (1 / 2) (3 / 2)` is finite, and the dyadic averages along ancestors of
`k` vanish as `N → ∞`. -/
theorem discreteCZIntervals_half_single_zero :
    (0, 0) ∈ discreteCZIntervals 0 (Pi.single 0 (2 : ℝ)) (1 / 2) (3 / 2) ∧
      discreteCZIntervals 1 (Pi.single 0 (2 : ℝ)) (1 / 2) (3 / 2) = ∅ ∧
      (discreteCZIntervals 0 (Pi.single 0 (2 : ℝ)) (1 / 2) (3 / 2)).Finite ∧
      ∀ k : ℤ, Tendsto
        (fun N : ℕ ↦ discreteFracAvg (1 / 2) (Pi.single 0 (2 : ℝ))
          (discreteDyadicInterval N (discreteDyadicIndex N k)))
        atTop (𝓝 0) := by
  let a : ℤ → ℝ := Pi.single 0 (2 : ℝ)
  have ha : Memℓp a (ENNReal.ofReal 2) := by
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.mem_singleton.not.mp hk
    simp [a, hk0]
  have havg_le_of_one_le : ∀ {N : ℕ} (hN : 1 ≤ N) (j : ℤ),
      discreteFracAvg (1 / 2) a (discreteDyadicInterval N j) ≤ 3 / 2 := by
    intro N hN j
    rw [discreteFracAvg_of_nonempty (1 / 2) a (discreteDyadicInterval_nonempty N j),
      card_discreteDyadicInterval]
    have hpow2 : (2 : ℝ) ≤ (2 ^ N : ℕ) := by
      exact_mod_cast (by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN)
    have hrpow_le : ((2 ^ N : ℕ) : ℝ) ^ (1 / 2 - 1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 - 1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hpow2 (by norm_num)
    have hsqrt_le : (2 : ℝ) ^ (1 / 2 - 1 : ℝ) * 2 ≤ 3 / 2 := by
      have hmul : (2 : ℝ) ^ (1 / 2 - 1 : ℝ) * 2 = Real.sqrt 2 := by
        calc (2 : ℝ) ^ (1 / 2 - 1 : ℝ) * 2
            = (2 : ℝ) ^ (1 / 2 - 1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ ((1 / 2 - 1 : ℝ) + 1) := (Real.rpow_add (by norm_num) _ _).symm
          _ = Real.sqrt 2 := by
              rw [show (1 / 2 - 1 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hmul, Real.sqrt_le_iff]
      norm_num
    calc ((2 ^ N : ℕ) : ℝ) ^ (1 / 2 - 1 : ℝ) * ∑ k ∈ discreteDyadicInterval N j, |a k|
        ≤ ((2 ^ N : ℕ) : ℝ) ^ (1 / 2 - 1 : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (sum_abs_single_zero_le _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (2 : ℝ) ^ (1 / 2 - 1 : ℝ) * 2 := mul_le_mul_of_nonneg_right hrpow_le (by norm_num)
      _ ≤ 3 / 2 := hsqrt_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_discreteCZIntervals]
    refine ⟨le_rfl, ?_, fun N' j' hN' _ ↦ havg_le_of_one_le hN' j'⟩
    rw [discreteDyadicInterval_zero, discreteFracAvg_singleton]
    dsimp only [a]
    norm_num
  · rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    exact absurd (lt_discreteFracAvg_of_mem_discreteCZIntervals hq)
      (not_lt.mpr (havg_le_of_one_le (le_scale_of_mem_discreteCZIntervals hq) q.2))
  · exact finite_discreteCZIntervals 0 (p := 2) (by norm_num) (by norm_num) ha (by norm_num)
  · intro k
    exact tendsto_discreteFracAvg_dyadic_atTop (p := 2) (by norm_num) (by norm_num) (by norm_num)
      ha k

end MeasureTheory
