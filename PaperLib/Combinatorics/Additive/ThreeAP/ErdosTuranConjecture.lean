module

public import PaperLib.Dynamics.NilfactorGowers.Szemeredi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# The Erdős–Turán Conjecture on Arithmetic Progressions

Defines the canonical `Prop` predicates `PaperLib.Nat.ErdosTuranConjectureAt` and
`PaperLib.Nat.ErdosTuranConjecture` for the Erdős–Turán conjecture (Erdős–Turán 1936): every set
`A ⊆ ℕ` of positive integers with divergent reciprocal sum `∑_{a ∈ A} 1 / a = ∞` contains
arbitrarily long arithmetic progressions.

## Main definitions

* `PaperLib.Nat.ErdosTuranConjectureAt`: the length-`k` Erdős–Turán conjecture predicate.
* `PaperLib.Nat.ErdosTuranConjecture`: the full Erdős–Turán conjecture predicate for all `k ≥ 2`.

## Main results

* `PaperLib.Nat.erdosTuranConjectureAt_def`, `PaperLib.Nat.erdosTuranConjectureAt_iff`,
  `PaperLib.Nat.erdosTuranConjecture_def`, `PaperLib.Nat.erdosTuranConjecture_iff`,
  `PaperLib.Nat.erdosTuranConjectureAt_anti`,
  `PaperLib.Nat.ErdosTuranConjecture.erdosTuranConjectureAt`: unfolding, equivalence, and
  monotonicity API.
* `PaperLib.Nat.erdosTuranConjectureAt_zero`, `PaperLib.Nat.erdosTuranConjectureAt_one`,
  `PaperLib.Nat.erdosTuranConjectureAt_two`: unconditional base cases `k = 0, 1, 2`.
* `PaperLib.Nat.erdosTuranConjectureAt_three_of_rothNumberNat_bound`: reduction of `k = 3` from
  any polylogarithmic Roth-number upper bound `rothNumberNat N ≤ N / (Real.log N) ^ (1 + ε)` via
  dyadic partitioning on `[2 ^ m, 2 ^ (m + 1))`.
* `PaperLib.Nat.not_summable_one_div_of_upperNaturalDensity_pos`,
  `PaperLib.Nat.szemeredi_of_erdosTuranConjecture`: direct derivation of Szemerédi's theorem from
  the Erdős–Turán conjecture.
* `PaperLib.Nat.summable_one_div_powTwo`, `PaperLib.Nat.threeAPFree_powTwo`,
  `PaperLib.Nat.exists_pos_summable_threeAPFree`, `PaperLib.Nat.not_summable_one_div_posNat`,
  `PaperLib.Nat.hasArithProg_posNat`, `PaperLib.Nat.exists_pos_not_summable_hasArithProg`:
  sharpness and non-vacuity witnesses.

## References

* P. Erdős and P. Turán, *On some sequences of integers*, J. London Math. Soc. **11** (1936),
  261–264.
* T. F. Bloom and O. Sisask, *Breaking the logarithmic barrier in Roth's theorem on arithmetic
  progressions*, arXiv:2007.03528 (2020).
* Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, arXiv:2302.05537 (2023).
-/

public section

namespace PaperLib.Nat

section ConjectureDefs

/-- **Erdős–Turán Conjecture at length `k`** (Erdős–Turán 1936): every set `A ⊆ ℕ` of positive
integers whose reciprocal sum `∑_{a ∈ A} 1 / a` diverges contains a `k`-term arithmetic
progression with positive step. -/
def ErdosTuranConjectureAt (k : ℕ) : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → ¬ Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) →
    A.HasArithProg k

/-- Unfolding equality for `PaperLib.Nat.ErdosTuranConjectureAt`. -/
lemma erdosTuranConjectureAt_def (k : ℕ) :
    ErdosTuranConjectureAt k =
      (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → ¬ Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) →
        A.HasArithProg k) := by
  rw [ErdosTuranConjectureAt]

/-- Logical characterization of `PaperLib.Nat.ErdosTuranConjectureAt`. -/
@[grind =]
lemma erdosTuranConjectureAt_iff (k : ℕ) :
    ErdosTuranConjectureAt k ↔
      ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → ¬ Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) →
        A.HasArithProg k := by
  rw [ErdosTuranConjectureAt]

/-- **The Erdős–Turán Conjecture on Arithmetic Progressions** (Erdős–Turán 1936): every set
`A ⊆ ℕ` of positive integers with divergent reciprocal sum contains nontrivial arithmetic
progressions of every finite length `k ≥ 2` (equivalently, every `k ∈ ℕ`). -/
def ErdosTuranConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ErdosTuranConjectureAt k

/-- Unfolding equality for `PaperLib.Nat.ErdosTuranConjecture`. -/
lemma erdosTuranConjecture_def :
    ErdosTuranConjecture = (∀ k : ℕ, 2 ≤ k → ErdosTuranConjectureAt k) := by
  rw [ErdosTuranConjecture]

/-- Logical characterization of `PaperLib.Nat.ErdosTuranConjecture`. -/
@[grind =]
lemma erdosTuranConjecture_iff :
    ErdosTuranConjecture ↔ ∀ k : ℕ, 2 ≤ k → ErdosTuranConjectureAt k := by
  rw [ErdosTuranConjecture]

/-- `PaperLib.Nat.ErdosTuranConjectureAt` is antitone in the progression length `k`: a `k`-AP
contains an `l`-AP for every `l ≤ k`. -/
theorem erdosTuranConjectureAt_anti {l k : ℕ} (hlk : l ≤ k) (hk : ErdosTuranConjectureAt k) :
    ErdosTuranConjectureAt l :=
  fun A hpos hdiv ↦ (hk A hpos hdiv).anti_length hlk

end ConjectureDefs

section BaseCases

/-- Base case `k = 0` of the Erdős–Turán conjecture: every set contains a `0`-term AP. -/
theorem erdosTuranConjectureAt_zero : ErdosTuranConjectureAt 0 :=
  fun A _ _ ↦ Set.hasArithProg_zero A

/-- Base case `k = 1` of the Erdős–Turán conjecture: divergent reciprocal sum forces `A` to be
nonempty, hence to contain a `1`-term AP. -/
theorem erdosTuranConjectureAt_one : ErdosTuranConjectureAt 1 := by
  intro A _ hdiv
  refine (Set.hasArithProg_one_iff A).mpr ?_
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hfin : A.Finite := hne ▸ Set.finite_empty
  have : Finite A := hfin.to_subtype
  exact hdiv Summable.of_finite

/-- Base case `k = 2` of the Erdős–Turán conjecture: divergent reciprocal sum forces `A` to be
infinite, hence nontrivial, hence to contain a `2`-term AP. -/
theorem erdosTuranConjectureAt_two : ErdosTuranConjectureAt 2 := by
  intro A _ hdiv
  have hinf : A.Infinite := fun hfin ↦ by
    have : Finite A := hfin.to_subtype
    exact hdiv Summable.of_finite
  exact (Set.hasArithProg_two_iff A).mpr hinf.nontrivial

/-- The full Erdős–Turán conjecture implies `PaperLib.Nat.ErdosTuranConjectureAt k` for every
`k : ℕ`, including the degenerate lengths `k = 0, 1`. -/
theorem ErdosTuranConjecture.erdosTuranConjectureAt (h : ErdosTuranConjecture) (k : ℕ) :
    ErdosTuranConjectureAt k := by
  rcases _root_.Nat.lt_or_ge k 2 with hk | hk
  · match k with
    | 0 => exact erdosTuranConjectureAt_zero
    | 1 => exact erdosTuranConjectureAt_one
  · exact h k hk

end BaseCases

section ThreeAPFromRothBound

private lemma summable_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℕ ↦ ((m : ℝ) * Real.log 2) ^ (-(1 + ε))) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine (hbase.mul_left ((Real.log 2) ^ (-(1 + ε)))).congr fun m ↦ ?_
  rw [Real.mul_rpow (Nat.cast_nonneg m) hlog_pos.le,
    Real.rpow_neg (Nat.cast_nonneg m), mul_comm]

/-- Conditional proof of the `k = 3` Erdős–Turán conjecture from a polylogarithmic Roth-number
upper bound `rothNumberNat N ≤ N / (Real.log N) ^ (1 + ε)` for `ε > 0` and all sufficiently
large `N` (such as the Bloom–Sisask / Kelley–Meka bounds): dyadic partitioning on
`[2 ^ m, 2 ^ (m + 1))` and shift invariance via `addRothNumber_Ico` reduce divergence to
convergence of `∑ m, (m * Real.log 2) ^ (-(1 + ε))`. -/
theorem erdosTuranConjectureAt_three_of_rothNumberNat_bound
    (hroth : ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (rothNumberNat N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + ε)) :
    ErdosTuranConjectureAt 3 := by
  classical
  rcases hroth with ⟨ε, hε, N₀, hN₀⟩
  intro A hpos hdiv
  rw [Set.hasArithProg_three_iff_not_threeAPFree]
  intro hfree
  apply hdiv
  let M₀ : ℕ := max N₀ 2
  let g : ℕ → ℝ := fun m ↦ ((m : ℝ) * Real.log 2) ^ (-(1 + ε))
  have hg_sum : Summable g := summable_mul_log_rpow hε
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by dsimp [g]; positivity
  refine summable_of_sum_le (c := (M₀ : ℝ) + ∑' m : ℕ, g m) (fun _ ↦ by positivity) fun u ↦ ?_
  let S : Finset ℕ := u.image Subtype.val
  have hS_pos : ∀ a ∈ S, 0 < a := fun a ha ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hpos x.1 x.2
  have hS_free : ThreeAPFree (S : Set ℕ) := hfree.mono fun a ha ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    exact x.2
  have hsum_u : ∑ x ∈ u, (1 : ℝ) / (x : ℝ) = ∑ a ∈ S, (1 : ℝ) / (a : ℝ) :=
    (Finset.sum_image (f := fun a : ℕ ↦ (1 : ℝ) / (a : ℝ))
      fun x _ y _ hxy ↦ Subtype.ext hxy).symm
  let K : ℕ := S.sup (fun a ↦ Nat.log 2 a) + 1
  let B : ℕ → Finset ℕ := fun m ↦ S.filter (fun a ↦ Nat.log 2 a = m)
  have hfiber : ∑ a ∈ S, (1 : ℝ) / (a : ℝ) =
      ∑ m ∈ Finset.range K, ∑ a ∈ B m, (1 : ℝ) / (a : ℝ) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun a ha ↦ ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun a ↦ Nat.log 2 a) ha))
  have hB_card (m : ℕ) : (B m).card ≤ rothNumberNat (2 ^ m) := by
    have hsub : B m ⊆ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := fun a ha ↦ by
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have hlog : Nat.log 2 a = m := (Finset.mem_filter.mp ha).2
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · exact hlog ▸ Nat.pow_log_le_self 2 (hS_pos a haS).ne'
      · exact hlog ▸ Nat.lt_pow_succ_log_self (by norm_num) a
    have hBm_free : ThreeAPFree ((B m : Finset ℕ) : Set ℕ) :=
      hS_free.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hle := hBm_free.le_addRothNumber hsub
    rw [addRothNumber_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega] at hle
    exact hle
  have hB_sum (m : ℕ) :
      ∑ a ∈ B m, (1 : ℝ) / (a : ℝ) ≤ (rothNumberNat (2 ^ m) : ℝ) / (2 : ℝ) ^ m := by
    have hle : ∑ a ∈ B m, (1 : ℝ) / (a : ℝ) ≤ ∑ _a ∈ B m, (1 : ℝ) / (2 : ℝ) ^ m := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have hlog : Nat.log 2 a = m := (Finset.mem_filter.mp ha).2
      have hpow : 2 ^ m ≤ a := hlog ▸ Nat.pow_log_le_self 2 (hS_pos a haS).ne'
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast hpow
    have hconst : ∑ _a ∈ B m, (1 : ℝ) / (2 : ℝ) ^ m = ((B m).card : ℝ) / (2 : ℝ) ^ m := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    refine hle.trans (hconst.le.trans ?_)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB_card m)) (by positivity)
  have hB_head (m : ℕ) : (rothNumberNat (2 ^ m) : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast rothNumberNat_le (2 ^ m)
  have hB_tail (m : ℕ) (hm : M₀ ≤ m) : (rothNumberNat (2 ^ m) : ℝ) / (2 : ℝ) ^ m ≤ g m := by
    have hm2 : 2 ≤ m := (le_max_right N₀ 2).trans hm
    have hN₀m : N₀ ≤ 2 ^ m :=
      ((le_max_left N₀ 2).trans hm).trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hbound := hN₀ (2 ^ m) hN₀m
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    rw [hcast] at hbound
    have hdiv := div_le_div_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
    have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hlog_eq : Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlog_pos : 0 < (m : ℝ) * Real.log 2 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by norm_num))
    refine hdiv.trans_eq ?_
    rw [hlog_eq, div_right_comm, div_self hpow_ne, one_div, ← Real.rpow_neg hlog_pos.le]
  let fB : ℕ → ℝ := fun m ↦ ∑ a ∈ B m, (1 : ℝ) / (a : ℝ)
  have hsplit : ∑ m ∈ Finset.range K, fB m =
      ∑ m ∈ (Finset.range K).filter (· < M₀), fB m +
        ∑ m ∈ (Finset.range K).filter (fun m ↦ ¬ m < M₀), fB m :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range K) (· < M₀) fB).symm
  have hhead_le : ∑ m ∈ (Finset.range K).filter (· < M₀), fB m ≤ (M₀ : ℝ) := by
    have hle1 : ∑ m ∈ (Finset.range K).filter (· < M₀), fB m ≤
        ∑ _m ∈ (Finset.range K).filter (· < M₀), (1 : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ (hB_sum m).trans (hB_head m)
    have hsub_range : (Finset.range K).filter (· < M₀) ⊆ Finset.range M₀ := fun m hm ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    have hcard_le : ((Finset.range K).filter (· < M₀)).card ≤ M₀ :=
      (Finset.card_le_card hsub_range).trans_eq (Finset.card_range M₀)
    refine hle1.trans ?_
    simpa [Finset.sum_const] using hcard_le
  have htail_le : ∑ m ∈ (Finset.range K).filter (fun m ↦ ¬ m < M₀), fB m ≤ ∑' m : ℕ, g m := by
    have hle_g : ∑ m ∈ (Finset.range K).filter (fun m ↦ ¬ m < M₀), fB m ≤
        ∑ m ∈ (Finset.range K).filter (fun m ↦ ¬ m < M₀), g m :=
      Finset.sum_le_sum fun m hm ↦
        (hB_sum m).trans (hB_tail m (not_lt.mp (Finset.mem_filter.mp hm).2))
    exact hle_g.trans (hg_sum.sum_le_tsum _ (fun m _ ↦ hg_nonneg m))
  dsimp only [fB] at hsplit hhead_le htail_le
  rw [hsum_u, hfiber]
  linarith

end ThreeAPFromRothBound

section SzemerediFromErdosTuran

/-- Every subset `A ⊆ ℕ` of positive upper natural density has divergent reciprocal sum on its
positive part `{n ∈ A | 0 < n}`, proved directly from tail convergence without using
`Dynamics.szemeredi_theorem`. -/
theorem not_summable_one_div_of_upperNaturalDensity_pos {A : Set ℕ}
    (hA : 0 < Dynamics.upperNaturalDensity A) :
    ¬ Summable (fun a : {n ∈ A | 0 < n} ↦ (1 : ℝ) / (a : ℝ)) := by
  classical
  let B : Set ℕ := {n ∈ A | 0 < n}
  have hBA : B = A \ {0} := by
    ext n
    simp [B, Nat.pos_iff_ne_zero]
  have hB_dens : 0 < Dynamics.upperNaturalDensity B := by
    rwa [hBA, Dynamics.upperNaturalDensity_diff_finite A (Set.finite_singleton 0)]
  intro hsum
  let f : ℕ → ℝ := B.indicator fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) n
  have hf_sum : Summable f := summable_subtype_iff_indicator.mp hsum
  let δ : ℝ := Dynamics.upperNaturalDensity B
  have : 0 < δ := hB_dens
  have htend : Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, f i)
      Filter.atTop (nhds (∑' n : ℕ, f n)) :=
    hf_sum.hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ :=
    (htend.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 3))).exists
  have htail_lt (N : ℕ) (hMN : M ≤ N) :
      ∑ i ∈ Finset.Ico M (N + 1), f i < δ / 3 := by
    have hsplit : ∑ i ∈ Finset.range M, f i + ∑ i ∈ Finset.Ico M (N + 1), f i =
        ∑ i ∈ Finset.range (N + 1), f i :=
      Finset.sum_range_add_sum_Ico f (Nat.le_succ_of_le hMN)
    have hle_tsum : ∑ i ∈ Finset.range (N + 1), f i ≤ ∑' i : ℕ, f i :=
      hf_sum.sum_le_tsum (Finset.range (N + 1)) (fun i _ ↦ hf_nonneg i)
    have hball := (abs_lt.mp (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hM)).1
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M : ℝ) / (δ / 3))
  have hdens_le : δ ≤ 2 * δ / 3 := by
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc ?_
    refine (Filter.eventually_ge_atTop (max (max M 1) N₁)).mono fun N hN ↦ ?_
    have hMN : M ≤ N := (le_max_left M 1).trans ((le_max_left _ N₁).trans hN)
    have h1N : 1 ≤ N := (le_max_right M 1).trans ((le_max_left _ N₁).trans hN)
    have hN₁N : N₁ ≤ N := (le_max_right _ N₁).trans hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1N
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    have hsub : (Finset.Icc 1 N).filter (· ∈ B) ⊆
        Finset.range M ∪ (Finset.Ico M (N + 1)).filter (· ∈ B) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnB⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨_, hnN⟩
      rcases lt_or_ge n M with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, Nat.lt_succ_of_le hnN⟩, hnB⟩)
    have hcard_le : ((Finset.Icc 1 N).filter (· ∈ B)).card ≤
        M + ((Finset.Ico M (N + 1)).filter (· ∈ B)).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq (by simp))
    have hcast_le : (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) / (N : ℝ) ≤
        (M : ℝ) / (N : ℝ) +
          (((Finset.Ico M (N + 1)).filter (· ∈ B)).card : ℝ) / (N : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      exact_mod_cast hcard_le
    have hfirst : (M : ℝ) / (N : ℝ) < δ / 3 := by
      have hδ3 : 0 < δ / 3 := by linarith
      have h1 : (M : ℝ) < (N₁ : ℝ) * (δ / 3) := (div_lt_iff₀ hδ3).mp hN₁
      have h2 : (N₁ : ℝ) * (δ / 3) ≤ (N : ℝ) * (δ / 3) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN₁N) hδ3.le
      exact (div_lt_iff₀ hNpos).mpr (by linarith)
    have hsecond : (((Finset.Ico M (N + 1)).filter (· ∈ B)).card : ℝ) / (N : ℝ) < δ / 3 := by
      have hsum_eq : (((Finset.Ico M (N + 1)).filter (· ∈ B)).card : ℝ) / (N : ℝ) =
          ∑ _n ∈ (Finset.Ico M (N + 1)).filter (· ∈ B), (1 : ℝ) / (N : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hsum_le : ∑ _n ∈ (Finset.Ico M (N + 1)).filter (· ∈ B), (1 : ℝ) / (N : ℝ) ≤
          ∑ n ∈ Finset.Ico M (N + 1), f n := by
        refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            hf_nonneg _)
        rcases Finset.mem_filter.mp hn with ⟨hnIco, hnB⟩
        have hn_pos : 0 < n := hnB.2
        have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hnIco).2
        rw [show f n = (1 : ℝ) / (n : ℝ) from Set.indicator_of_mem hnB _]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn_pos) (Nat.cast_le.mpr hn_le)
      exact (hsum_eq.trans_le hsum_le).trans_lt (htail_lt N hMN)
    linarith
  linarith

/-- Conditional derivation of Szemerédi's theorem from `PaperLib.Nat.ErdosTuranConjecture`. -/
theorem szemeredi_of_erdosTuranConjecture (hET : ErdosTuranConjecture) :
    ∀ (A : Set ℕ) (k : ℕ), 0 < Dynamics.upperNaturalDensity A → A.HasArithProg k := by
  intro A k hA
  have hsub : ({n ∈ A | 0 < n} : Set ℕ).HasArithProg k :=
    hET.erdosTuranConjectureAt k {n ∈ A | 0 < n} (fun _ ha ↦ (Set.mem_sep_iff.mp ha).2)
      (not_summable_one_div_of_upperNaturalDensity_pos hA)
  exact hsub.mono (Set.sep_subset A _)

end SzemerediFromErdosTuran

section Witnesses

/-- The powers of two `{2 ^ n | n : ℕ}` have summable reciprocals. -/
theorem summable_one_div_powTwo :
    Summable (fun a : ({2 ^ n | n : ℕ} : Set ℕ) ↦ (1 : ℝ) / (a : ℝ)) := by
  let f : ℕ → ({2 ^ n | n : ℕ} : Set ℕ) := fun n ↦ ⟨2 ^ n, ⟨n, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun m n hmn ↦ Nat.pow_right_injective (by norm_num) (congrArg Subtype.val hmn), ?_⟩
    rintro ⟨a, n, rfl⟩
    exact ⟨n, rfl⟩
  have hgeom : Summable (fun n : ℕ ↦ (1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
    have h := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
    refine h.congr fun n ↦ ?_
    push_cast
    rw [inv_pow, one_div]
  exact (Equiv.ofBijective f hf_bij).summable_iff.mp hgeom

/-- The powers of two `{2 ^ n | n : ℕ}` contain no nontrivial `3`-term arithmetic progression. -/
theorem threeAPFree_powTwo : ThreeAPFree ({2 ^ n | n : ℕ} : Set ℕ) := by
  have heq : ({2 ^ n | n : ℕ} : Set ℕ) = Dynamics.powTwoSet := by
    ext m
    simp [Dynamics.mem_powTwoSet_iff]
  simpa only [heq] using Dynamics.threeAPFree_powTwoSet

/-- Sharpness witness for `PaperLib.Nat.ErdosTuranConjectureAt`: `{2 ^ n | n : ℕ}` consists of
positive integers with summable reciprocals and contains no `k`-AP for any `k ≥ 3`. -/
theorem exists_pos_summable_threeAPFree :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) ∧
      ThreeAPFree A ∧ ∀ k ≥ 3, ¬ A.HasArithProg k := by
  refine ⟨{2 ^ n | n : ℕ}, ?_, summable_one_div_powTwo, threeAPFree_powTwo, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Nat.two_pow_pos n
  · intro k hk hAP
    exact (Set.hasArithProg_three_iff_not_threeAPFree _).mp (hAP.anti_length hk) threeAPFree_powTwo

/-- The positive integers `{n : ℕ | 0 < n}` have divergent reciprocal sum. -/
theorem not_summable_one_div_posNat :
    ¬ Summable (fun a : {n : ℕ | 0 < n} ↦ (1 : ℝ) / (a : ℝ)) := by
  intro hsum
  let e : ℕ ≃ {n : ℕ | 0 < n} :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun a ↦ a.1 - 1
      left_inv := fun n ↦ Nat.add_sub_cancel n 1
      right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (Nat.sub_add_cancel ha) }
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    (e.summable_iff (f := fun a : {n : ℕ | 0 < n} ↦ (1 : ℝ) / (a : ℝ))).mpr hsum
  have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) 1).mp h1
  exact Real.not_summable_one_div_natCast (by simpa using h2)

/-- The positive integers `{n : ℕ | 0 < n}` contain a `k`-term arithmetic progression for every
`k : ℕ`. -/
theorem hasArithProg_posNat (k : ℕ) : ({n : ℕ | 0 < n} : Set ℕ).HasArithProg k :=
  ⟨1, 1, Nat.one_pos, fun i _ ↦ by simp⟩

/-- Combined positive witness showing the hypotheses of `PaperLib.Nat.ErdosTuranConjectureAt` are
non-vacuously satisfied on `{n : ℕ | 0 < n}`. -/
theorem exists_pos_not_summable_hasArithProg :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      ¬ Summable (fun a : A ↦ (1 : ℝ) / (a : ℝ)) ∧
      ∀ k : ℕ, A.HasArithProg k :=
  ⟨{n : ℕ | 0 < n}, fun _ ha ↦ ha, not_summable_one_div_posNat, hasArithProg_posNat⟩

end Witnesses

end PaperLib.Nat
