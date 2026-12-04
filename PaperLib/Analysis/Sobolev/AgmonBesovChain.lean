module

public import PaperLib.Analysis.Sobolev.AgmonBesov

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Continuous-Ball Characterizations and Strict Inclusion Chain for Agmon–Hörmander Spaces

This module establishes the equivalent continuous-ball characterizations of the dual
Agmon–Hörmander Besov spaces $B_s^*$ and $B_{s,0}^*$ for $s > 0$, proves the complete chain of
seven inclusions
$$L^2_{s_1} \subsetneq B_s \subsetneq L^2_s \subsetneq L^2 \subsetneq L^2_{-s}
  \subsetneq B_{s,0}^* \subsetneq B_s^* \subsetneq L^2_{-s_1}$$
for $0 < s < s_1$ on normed measure spaces, and constructs explicit shell-normalized radial
counterexamples showing that every inclusion in the chain is strict on any nontrivial
finite-dimensional real normed space equipped with an additive Haar measure and any nontrivial
real normed target space.

All results are proved under standard Lean axioms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace AgmonBesov

/-! ### Private dyadic-weight arithmetic helpers -/

private lemma ofReal_two_pow_mul (s t : ℝ) (ν : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * ENNReal.ofReal (((2 : ℝ) ^ ν) ^ t) =
      ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (s + t)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity)]

private lemma tsum_ofReal_two_pow_neg_lt_top {α : ℝ} (hα : 0 < α) :
    (∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-α))) < ⊤ := by
  have hq_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-α) := by positivity
  have hq_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : Summable (fun ν : ℕ ↦ ((2 : ℝ) ^ (-α)) ^ ν) :=
    summable_geometric_of_lt_one hq_nonneg hq_lt
  have heq : (fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-α))) =
      fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ ν) := by
    ext ν
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) ν, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) ν, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun ν ↦ pow_nonneg hq_nonneg ν) hsum]
  exact ENNReal.ofReal_lt_top

/-! ### Equivalent continuous-ball characterizations of `B_s^*` and `B_{s,0}^*` -/

private lemma exists_dyadic_bracket {R : ℝ} (hR : 1 ≤ R) :
    ∃ N : ℕ, (2 : ℝ) ^ N ≤ R ∧ R < (2 : ℝ) ^ (N + 1) := by
  let n : ℕ := ⌊R⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr hR
  refine ⟨Nat.log 2 n, ?_, ?_⟩
  · have h1 : (2 ^ Nat.log 2 n : ℕ) ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  · have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    exact lt_of_lt_of_le (Nat.lt_floor_add_one R) (by exact_mod_cast h1)

private lemma sum_range_pow_rev_le {q : ℝ} (hq_nonneg : 0 ≤ q) (hq_lt : q < 1) (N : ℕ) :
    ∑ ν ∈ Finset.range (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν)) ≤
      ENNReal.ofReal ((1 - q)⁻¹) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ν _ ↦ pow_nonneg hq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrev : ∑ ν ∈ Finset.range (N + 2), q ^ (N + 1 - ν) =
      ∑ k ∈ Finset.range (N + 2), q ^ k := by
    refine Finset.sum_bij (fun ν _ ↦ N + 1 - ν) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ν hν; have := Finset.mem_range.mp hν; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro k hk; have := Finset.mem_range.mp hk
      exact ⟨N + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hrev]
  exact sum_le_hasSum (Finset.range (N + 2)) (fun k _ ↦ pow_nonneg hq_nonneg k)
    (hasSum_geometric_of_lt_one hq_nonneg hq_lt)

private lemma ball_rpow_neg_le_dyadic_sum {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] {s : ℝ} (hs : 0 < s) (u : E → F)
    {R : ℝ} {N : ℕ} (hNR : (2 : ℝ) ^ N ≤ R) (hRN : R < (2 : ℝ) ^ (N + 1)) :
    ENNReal.ofReal (R ^ (-s)) *
        eLpNorm (Set.indicator (Metric.ball (0 : E) R) u) 2 volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ s) *
        ∑ ν ∈ Finset.range (N + 2),
          ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ (N + 1 - ν)) *
            (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u) := by
  have hR_le : R ^ (-s) ≤ ((2 : ℝ) ^ N) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hNR (by linarith)
  have hball_le : eLpNorm (Set.indicator (Metric.ball (0 : E) R) u) 2 volume ≤
      ∑ ν ∈ Finset.range (N + 2), shellL2ENorm ν u := by
    refine le_trans ?_ (eLpNorm_ball_two_pow_le_sum (N + 1) u)
    by_cases hmeas :
        AEStronglyMeasurable (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ (N + 1))) u) volume
    · have hmeas_R : AEStronglyMeasurable (Set.indicator (Metric.ball (0 : E) R) u) volume := by
        have heq : Set.indicator (Metric.ball (0 : E) R) u =
            Set.indicator (Metric.ball (0 : E) R)
              (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ (N + 1))) u) := by
          ext x
          by_cases hx : x ∈ Metric.ball (0 : E) R
          · simp [hx, Metric.ball_subset_ball hRN.le hx]
          · simp [hx]
        rw [heq]
        exact hmeas.indicator Metric.isOpen_ball.measurableSet
      refine eLpNorm_mono hmeas_R fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball (0 : E) R
      · simp [hx, Metric.ball_subset_ball hRN.le hx]
      · simp [hx]
    · rw [eLpNorm_of_not_aestronglyMeasurable hmeas]
      exact le_top
  calc ENNReal.ofReal (R ^ (-s)) *
        eLpNorm (Set.indicator (Metric.ball (0 : E) R) u) 2 volume
      ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-s)) *
          ∑ ν ∈ Finset.range (N + 2), shellL2ENorm ν u :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hR_le) hball_le
    _ = ∑ ν ∈ Finset.range (N + 2),
          ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-s)) * shellL2ENorm ν u := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
          ∑ ν ∈ Finset.range (N + 2),
            ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ (N + 1 - ν)) *
              (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hν_le : ν ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsub : ((N + 1 - ν : ℕ) : ℝ) = (N : ℝ) + 1 - (ν : ℝ) := by
          rw [Nat.cast_sub hν_le, Nat.cast_add, Nat.cast_one]
        rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) (N + 1 - ν),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) ν, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsub]
        congr 1
        ring

/-- For `s > 0`, membership in the dual Agmon–Hörmander Besov space `B_s^*` is equivalent
to local `L²` integrability together with a uniform bound on `R^(-s) ‖1_{B(0,R)} u‖_{L²}`
for all `R ≥ 1`. -/
theorem memAgmonBesovDual_iff_sup_ball {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] {s : ℝ} (hs : 0 < s) (u : E → F) :
    MemAgmonBesovDual s u ↔
      MemL2Loc u ∧
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ R : ℝ, 1 ≤ R →
            ENNReal.ofReal (R ^ (-s)) *
              eLpNorm (Set.indicator (Metric.ball (0 : E) R) u) 2 volume ≤ C := by
  rw [memAgmonBesovDual_iff]
  constructor
  · rintro ⟨hloc, hsup⟩
    refine ⟨hloc, ?_⟩
    let q : ℝ := (2 : ℝ) ^ (-s)
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    let G : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal ((1 - q)⁻¹)
    refine ⟨G * agmonBesovDualENorm s u, ?_, ?_⟩
    · exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hsup
    · intro R hR
      obtain ⟨N, hNR, hRN⟩ := exists_dyadic_bracket hR
      refine le_trans (ball_rpow_neg_le_dyadic_sum hs u hNR hRN) ?_
      have hterm : ∀ ν ∈ Finset.range (N + 2),
          ENNReal.ofReal (q ^ (N + 1 - ν)) *
            (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u) ≤
          ENNReal.ofReal (q ^ (N + 1 - ν)) * agmonBesovDualENorm s u := by
        intro ν _
        rw [agmonBesovDualENorm_def]
        exact mul_le_mul' le_rfl (le_iSup (fun k ↦
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-s)) * shellL2ENorm k u) ν)
      calc ENNReal.ofReal ((2 : ℝ) ^ s) *
            ∑ ν ∈ Finset.range (N + 2),
              ENNReal.ofReal (q ^ (N + 1 - ν)) *
                (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
              ∑ ν ∈ Finset.range (N + 2),
                ENNReal.ofReal (q ^ (N + 1 - ν)) * agmonBesovDualENorm s u :=
            mul_le_mul' le_rfl (Finset.sum_le_sum hterm)
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
              ((∑ ν ∈ Finset.range (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν))) *
                agmonBesovDualENorm s u) := by
            rw [Finset.sum_mul]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
              (ENNReal.ofReal ((1 - q)⁻¹) * agmonBesovDualENorm s u) := by
            gcongr
            exact sum_range_pow_rev_le hq_nonneg hq_lt N
        _ = G * agmonBesovDualENorm s u := by rw [mul_assoc]
  · rintro ⟨hloc, C, hC, hbound⟩
    refine ⟨hloc, lt_of_le_of_lt ?_ hC⟩
    rw [agmonBesovDualENorm_def]
    refine iSup_le fun ν ↦ ?_
    calc ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u
        ≤ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) *
            eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ ν)) u) 2 volume :=
          mul_le_mul' le_rfl (shellL2ENorm_le_ball ν u)
      _ ≤ C := hbound ((2 : ℝ) ^ ν) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- For `s > 0`, membership in `B_{s,0}^*` is equivalent to local `L²` integrability together
with `R^(-s) ‖1_{B(0,R)} u‖_{L²} → 0` as `R → ∞`. -/
theorem memAgmonBesovDualZero_iff_tendsto_ball {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F] {s : ℝ} (hs : 0 < s) (u : E → F) :
    MemAgmonBesovDualZero s u ↔
      MemL2Loc u ∧
        Tendsto (fun R : ℝ ↦
            ENNReal.ofReal (R ^ (-s)) *
              eLpNorm (Set.indicator (Metric.ball (0 : E) R) u) 2 volume)
          atTop (𝓝 0) := by
  rw [memAgmonBesovDualZero_iff]
  let a : ℕ → ℝ≥0∞ := fun ν ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u
  constructor
  · rintro ⟨hloc, ha⟩
    refine ⟨hloc, ?_⟩
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    let q : ℝ := (2 : ℝ) ^ (-s)
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    let δ : ℝ := ε₀ * (1 - q) / (2 * (2 : ℝ) ^ s)
    rw [ENNReal.tendsto_atTop_zero] at ha
    obtain ⟨M, hM⟩ := ha (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr (by positivity))
    let Shead : ℝ≥0∞ := ∑ ν ∈ Finset.range M, a ν
    have hShead_lt : Shead < ⊤ := ENNReal.sum_lt_top.mpr fun ν _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (shellL2ENorm_lt_top_of_memL2Loc hloc ν)
    let η : ℝ := ε₀ / (2 * (2 : ℝ) ^ s * (Shead.toReal + 1))
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt) η (by positivity)
    refine ⟨max 1 ((2 : ℝ) ^ (M + K)), fun R hR ↦ ?_⟩
    obtain ⟨N, hNR, hRN⟩ := exists_dyadic_bracket (le_trans (le_max_left _ _) hR)
    have hN_ge : M + K ≤ N + 1 := by
      have hpow : (2 : ℝ) ^ (M + K) < (2 : ℝ) ^ (N + 1) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) hR) hRN
      have hlt : M + K < N + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
      omega
    refine le_trans (ball_rpow_neg_le_dyadic_sum hs u hNR hRN) ?_
    have hsplit :
        ∑ ν ∈ Finset.range (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν =
          (∑ ν ∈ Finset.range M, ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν) +
          (∑ ν ∈ Finset.Ico M (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, mul_add]
    have hhead : ENNReal.ofReal ((2 : ℝ) ^ s) *
        ∑ ν ∈ Finset.range M, ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν ≤
        ENNReal.ofReal (ε₀ / 2) := by
      have hqK : q ^ K ≤ η := by
        have hdist := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nonneg K)] at hdist
        exact hdist.le
      have hterm : ∀ ν ∈ Finset.range M,
          ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν ≤ ENNReal.ofReal η * a ν := by
        intro ν hν
        have hνM : ν < M := Finset.mem_range.mp hν
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact le_trans (pow_le_pow_of_le_one hq_nonneg hq_lt.le (by omega : K ≤ N + 1 - ν)) hqK
      have hShead_le : Shead ≤ ENNReal.ofReal (Shead.toReal + 1) := by
        calc Shead = ENNReal.ofReal Shead.toReal := (ENNReal.ofReal_toReal hShead_lt.ne).symm
          _ ≤ ENNReal.ofReal (Shead.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal ((2 : ℝ) ^ s) *
            ∑ ν ∈ Finset.range M, ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν
          ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * ∑ ν ∈ Finset.range M, ENNReal.ofReal η * a ν :=
            mul_le_mul' le_rfl (Finset.sum_le_sum hterm)
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal η * Shead) := by rw [← Finset.mul_sum]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
              (ENNReal.ofReal η * ENNReal.ofReal (Shead.toReal + 1)) := by gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ s * (η * (Shead.toReal + 1))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (ε₀ / 2) := by
            congr 1
            have hpos1 : (2 : ℝ) ^ s ≠ 0 := by positivity
            have hpos2 : Shead.toReal + 1 ≠ 0 := by positivity
            dsimp only [η]; field_simp [hpos1, hpos2]
    have htail : ENNReal.ofReal ((2 : ℝ) ^ s) *
        ∑ ν ∈ Finset.Ico M (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν ≤
        ENNReal.ofReal (ε₀ / 2) := by
      have hterm : ∀ ν ∈ Finset.Ico M (N + 2),
          ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν ≤
            ENNReal.ofReal (q ^ (N + 1 - ν)) * ENNReal.ofReal δ :=
        fun ν hν ↦ mul_le_mul' le_rfl (hM ν (Finset.mem_Ico.mp hν).1)
      calc ENNReal.ofReal ((2 : ℝ) ^ s) *
            ∑ ν ∈ Finset.Ico M (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν
          ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
              ∑ ν ∈ Finset.Ico M (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν)) * ENNReal.ofReal δ :=
            mul_le_mul' le_rfl (Finset.sum_le_sum hterm)
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
              ((∑ ν ∈ Finset.Ico M (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν))) *
                ENNReal.ofReal δ) := by rw [Finset.sum_mul]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
              ((∑ ν ∈ Finset.range (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν))) *
                ENNReal.ofReal δ) := by
            gcongr; exact fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal ((1 - q)⁻¹) * ENNReal.ofReal δ) := by
            gcongr; exact sum_range_pow_rev_le hq_nonneg hq_lt N
        _ = ENNReal.ofReal ((2 : ℝ) ^ s * ((1 - q)⁻¹ * δ)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (ε₀ / 2) := by
            congr 1
            have hpos1 : (2 : ℝ) ^ s ≠ 0 := by positivity
            have hpos2 : 1 - q ≠ 0 := h1q_pos.ne'
            dsimp only [δ]; field_simp [hpos1, hpos2]
    calc ENNReal.ofReal ((2 : ℝ) ^ s) *
            (∑ ν ∈ Finset.range M, ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν) +
          ENNReal.ofReal ((2 : ℝ) ^ s) *
            (∑ ν ∈ Finset.Ico M (N + 2), ENNReal.ofReal (q ^ (N + 1 - ν)) * a ν)
        ≤ ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2) := add_le_add hhead htail
      _ = ENNReal.ofReal ε₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      _ ≤ ε := hε₀_le
  · rintro ⟨hloc, hball⟩
    refine ⟨hloc, ?_⟩
    have hcomp := hball.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun _ ↦ zero_le) (fun ν ↦ mul_le_mul' le_rfl (shellL2ENorm_le_ball ν u))

/-! ### Weighted `L²` / Agmon–Hörmander Besov inclusion chain -/

/-- `L²_{s₁} ⊆ B_s` whenever `s < s₁`. -/
theorem memAgmonBesov_of_memWeightedL2 {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s s₁ : ℝ} (hss₁ : s < s₁)
    {u : E → F} (hu : MemWeightedL2 s₁ u) :
    MemAgmonBesov s u := by
  rw [memWeightedL2_iff_tsum_sq] at hu
  rcases hu with ⟨hloc, htsum⟩
  rw [memAgmonBesov_iff]
  refine ⟨hloc, ?_⟩
  rw [agmonBesovENorm_def]
  have hδ : 0 < s₁ - s := sub_pos.mpr hss₁
  have hgeom : (∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s))))) < ⊤ :=
    tsum_ofReal_two_pow_neg_lt_top (by linarith)
  have hbound : ∀ ν : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u ≤
        ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s)))) +
          (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s₁) * shellL2ENorm ν u) ^ (2 : ℝ) := by
    intro ν
    let x := ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(s₁ - s)))
    let y := ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s₁) * shellL2ENorm ν u
    have hxy : ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u = x * y := by
      dsimp only [x, y]
      rw [← mul_assoc, ofReal_two_pow_mul]
      have : -(s₁ - s) + s₁ = s := by ring
      rw [this]
    have hx2 : x ^ (2 : ℝ) = ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s)))) := by
      dsimp only [x]
      rw [ENNReal.rpow_two, sq, ofReal_two_pow_mul]
      congr 2
      ring
    rw [hxy, ← hx2]
    rcases le_total x y with hle | hle
    · refine le_trans (mul_le_mul' hle (le_refl y)) ?_
      have hy2 : y * y = y ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
      rw [hy2]
      exact le_add_self
    · refine le_trans (mul_le_mul' (le_refl x) hle) ?_
      have hx2' : x * x = x ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
      rw [hx2']
      exact le_self_add
  calc ∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u
      ≤ ∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s)))) +
          (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s₁) * shellL2ENorm ν u) ^ (2 : ℝ)) :=
        tsum_le_tsum hbound
    _ = (∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s))))) +
          (∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s₁) * shellL2ENorm ν u) ^ (2 : ℝ)) :=
        tsum_add
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hgeom, htsum⟩

/-- `B_s ⊆ L²_s` for every `s : ℝ`. -/
theorem memWeightedL2_of_memAgmonBesov {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} {u : E → F}
    (hu : MemAgmonBesov s u) :
    MemWeightedL2 s u := by
  rw [memWeightedL2_iff_tsum_sq]
  rw [memAgmonBesov_iff] at hu
  rcases hu with ⟨hloc, hsum⟩
  refine ⟨hloc, ?_⟩
  let S := agmonBesovENorm s u
  have hle : ∀ ν : ℕ,
      (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ^ (2 : ℝ) ≤
        S * (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) := by
    intro ν
    rw [ENNReal.rpow_two, sq]
    have hterm : ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u ≤ S := by
      dsimp only [S]
      rw [agmonBesovENorm_def]
      exact le_tsum (fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * shellL2ENorm k u) ν
    exact mul_le_mul' hterm le_rfl
  calc ∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) ^ (2 : ℝ)
      ≤ ∑' ν : ℕ, S * (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν u) :=
        tsum_le_tsum hle
    _ = S * S := by rw [ENNReal.tsum_mul_left, ← agmonBesovENorm_def]
    _ < ⊤ := ENNReal.mul_lt_top hsum hsum

/-- `L²_s ⊆ L²` whenever `0 ≤ s`. -/
theorem memLp_of_memWeightedL2 {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} (hs : 0 ≤ s)
    {u : E → F} (hu : MemWeightedL2 s u) :
    MemLp u 2 volume := by
  have hloc : MemL2Loc u := (memWeightedL2_iff_tsum_sq s u).mp hu |>.1
  rw [memWeightedL2_iff] at hu
  refine hu.mono (aestronglyMeasurable_of_memL2Loc hloc) (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (s / 2) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- `L² ⊆ L²_{-s}` whenever `0 ≤ s`. -/
theorem memWeightedL2_neg_of_memLp {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} (hs : 0 ≤ s)
    {u : E → F} (hu : MemLp u 2 volume) :
    MemWeightedL2 (-s) u := by
  rw [memWeightedL2_iff]
  have hw_cont : Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  refine hu.mono (hw_cont.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hle : (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

/-- `L²_{-s} ⊆ B_{s,0}^*` for every `s : ℝ`. -/
theorem memAgmonBesovDualZero_of_memWeightedL2_neg {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ}
    {u : E → F} (hu : MemWeightedL2 (-s) u) :
    MemAgmonBesovDualZero s u := by
  rw [memWeightedL2_iff_tsum_sq] at hu
  rcases hu with ⟨hloc, htsum⟩
  rw [memAgmonBesovDualZero_iff]
  refine ⟨hloc, ?_⟩
  let f : ℕ → ℝ≥0∞ :=
    fun ν ↦ (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u) ^ (2 : ℝ)
  have hf_ne_top : ∀ ν, f ν ≠ ⊤ := fun ν ↦ (lt_of_le_of_lt (le_tsum f ν) htsum).ne
  have hsumm : Summable (fun ν ↦ (f ν).toReal) := by
    refine summable_of_sum_le (c := (∑' ν, f ν).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun s' ↦ ?_)
    have hle : (∑ ν ∈ s', ENNReal.ofReal (f ν).toReal) ≤ ∑' ν, f ν := by
      calc ∑ ν ∈ s', ENNReal.ofReal (f ν).toReal
          = ∑ ν ∈ s', f ν := Finset.sum_congr rfl fun ν _ ↦ ENNReal.ofReal_toReal (hf_ne_top ν)
        _ ≤ ∑' ν, f ν := sum_le_tsum s'
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal htsum.ne).mp hle
  have ht_real : Tendsto (fun ν ↦ (f ν).toReal) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have ht_f : Tendsto f atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp ht_real
    rw [ENNReal.ofReal_zero] at h1
    refine h1.congr fun ν ↦ ENNReal.ofReal_toReal (hf_ne_top ν)
  have ht_rpow := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp ht_f
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at ht_rpow
  refine ht_rpow.congr fun ν ↦ ?_
  dsimp only [Function.comp_apply, f]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

/-- `B_{s,0}^* ⊆ B_s^*` for every `s : ℝ`. -/
theorem memAgmonBesovDual_of_memAgmonBesovDualZero {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F] {s : ℝ} {u : E → F}
    (hu : MemAgmonBesovDualZero s u) :
    MemAgmonBesovDual s u := by
  rw [memAgmonBesovDualZero_iff] at hu
  rcases hu with ⟨hloc, ht⟩
  rw [memAgmonBesovDual_iff]
  refine ⟨hloc, ?_⟩
  rw [ENNReal.tendsto_atTop_zero] at ht
  obtain ⟨N, hN⟩ := ht 1 zero_lt_one
  let a : ℕ → ℝ≥0∞ := fun ν ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u
  let M : ℝ≥0∞ := max (Finset.sup (Finset.range N) a) 1
  have hM_lt : M < ⊤ := by
    refine max_lt ?_ ENNReal.one_lt_top
    rw [Finset.sup_lt_iff (by simp : (0 : ℝ≥0∞) < ⊤)]
    intro ν _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (shellL2ENorm_lt_top_of_memL2Loc hloc ν)
  refine lt_of_le_of_lt ?_ hM_lt
  rw [agmonBesovDualENorm_def]
  refine iSup_le fun ν ↦ ?_
  by_cases hlt : ν < N
  · exact le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)) (le_max_left _ _)
  · exact le_trans (hN ν (not_lt.mp hlt)) (le_max_right _ _)

/-- `B_s^* ⊆ L²_{-s₁}` whenever `s < s₁`. -/
theorem memWeightedL2_neg_of_memAgmonBesovDual {E F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s s₁ : ℝ}
    (hss₁ : s < s₁) {u : E → F} (hu : MemAgmonBesovDual s u) :
    MemWeightedL2 (-s₁) u := by
  rw [memWeightedL2_iff_tsum_sq]
  rw [memAgmonBesovDual_iff] at hu
  rcases hu with ⟨hloc, hsup⟩
  refine ⟨hloc, ?_⟩
  let C := agmonBesovDualENorm s u
  have hgeom : (∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s))))) < ⊤ :=
    tsum_ofReal_two_pow_neg_lt_top (by linarith)
  have hbound : ∀ ν : ℕ,
      (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s₁)) * shellL2ENorm ν u) ^ (2 : ℝ) ≤
        ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s)))) * C ^ (2 : ℝ) := by
    intro ν
    have hsplit : ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s₁)) * shellL2ENorm ν u =
        ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(s₁ - s))) *
          (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u) := by
      rw [← mul_assoc, ofReal_two_pow_mul]
      congr 3
      ring
    rw [hsplit, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(s₁ - s))) ^ (2 : ℝ) =
        ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s)))) := by
      rw [ENNReal.rpow_two, sq, ofReal_two_pow_mul]
      congr 2
      ring
    rw [hsq]
    have hterm : ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν u ≤ C := by
      dsimp only [C]
      rw [agmonBesovDualENorm_def]
      exact le_iSup (fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-s)) * shellL2ENorm k u) ν
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hterm (by norm_num))
  calc ∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s₁)) * shellL2ENorm ν u) ^ (2 : ℝ)
      ≤ ∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s)))) * C ^ (2 : ℝ) :=
        tsum_le_tsum hbound
    _ = (∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * (s₁ - s))))) * C ^ (2 : ℝ) :=
        ENNReal.tsum_mul_right
    _ < ⊤ :=
        ENNReal.mul_lt_top hgeom (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsup.ne)

/-! ### Strictness of all seven inclusions via shell-normalized radial witnesses -/

private noncomputable def shellIndex {E : Type*} [NormedAddCommGroup E] (x : E) : ℕ :=
  if ‖x‖ < 1 then 0 else Nat.log 2 ⌊‖x‖⌋₊ + 1

private lemma mem_dyadicShell_shellIndex {E : Type*} [NormedAddCommGroup E] (x : E) :
    x ∈ dyadicShell E (shellIndex x) := by
  dsimp only [shellIndex]
  split_ifs with hx
  · simpa [dyadicShell_zero, Metric.mem_ball, dist_zero_right] using hx
  · have hge : 1 ≤ ‖x‖ := not_lt.mp hx
    let n : ℕ := ⌊‖x‖⌋₊
    have hn_pos : 0 < n := Nat.floor_pos.mpr hge
    have hlow : (2 : ℝ) ^ Nat.log 2 n ≤ ‖x‖ := by
      have h1 : (2 ^ Nat.log 2 n : ℕ) ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (norm_nonneg x))
    have hhigh : ‖x‖ < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have h2 : ‖x‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
      have h3 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h1
      exact lt_of_lt_of_le h2 h3
    simp only [dyadicShell_succ, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
    exact ⟨hhigh, hlow⟩

private lemma shellIndex_eq_iff {E : Type*} [NormedAddCommGroup E] (x : E) (ν : ℕ) :
    shellIndex x = ν ↔ x ∈ dyadicShell E ν := by
  constructor
  · rintro rfl
    exact mem_dyadicShell_shellIndex x
  · intro hx
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_dyadicShell E hne)
      (mem_dyadicShell_shellIndex x) hx

private lemma measurable_shellIndex {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (shellIndex (E := E)) := by
  refine measurable_to_countable' fun ν ↦ ?_
  have hpre : shellIndex (E := E) ⁻¹' {ν} = dyadicShell E ν := by
    ext x
    simp [shellIndex_eq_iff]
  rw [hpre]
  exact measurableSet_dyadicShell ν

private noncomputable def shellWitness (E : Type*) {F : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℕ → ℝ) (e₀ : F) (x : E) : F :=
  (a (shellIndex x) *
    ((volume (dyadicShell E (shellIndex x))).toReal) ^ (-(1 / 2 : ℝ))) • e₀

private lemma shellL2ENorm_shellWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℕ → ℝ} (ha : ∀ ν, 0 ≤ a ν) {e₀ : F} (he₀ : ‖e₀‖ = 1) (ν : ℕ) :
    shellL2ENorm ν (shellWitness E a e₀) = ENNReal.ofReal (a ν) := by
  let V : ℝ≥0∞ := volume (dyadicShell E ν)
  have hV_pos : 0 < V := volume_dyadicShell_pos ν
  have hV_lt : V < ⊤ := volume_dyadicShell_lt_top ν
  have hVr_pos : 0 < V.toReal := ENNReal.toReal_pos hV_pos.ne' hV_lt.ne
  let c : ℝ := a ν * V.toReal ^ (-(1 / 2 : ℝ))
  have hc_nonneg : 0 ≤ c := mul_nonneg (ha ν) (by positivity)
  have hind : Set.indicator (dyadicShell E ν) (shellWitness E a e₀) =
      Set.indicator (dyadicShell E ν) (fun _ ↦ c • e₀) := by
    ext x
    by_cases hx : x ∈ dyadicShell E ν
    · simp only [Set.indicator_of_mem hx, shellWitness]
      rw [(shellIndex_eq_iff x ν).mpr hx]
    · simp [hx]
  rw [shellL2ENorm_def, hind,
    eLpNorm_indicator_const (measurableSet_dyadicShell ν).nullMeasurableSet
      (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hnorm : ‖c • e₀‖ₑ = ENNReal.ofReal c := by
    have he1 : (‖e₀‖₊ : ℝ≥0∞) = 1 := by
      have : ‖e₀‖₊ = 1 := by ext; exact he₀
      simp [this]
    rw [eNorm_eq_nnNorm, nnNorm_smul, Real.nnNorm_of_nonneg hc_nonneg,
      ENNReal.coe_mul, he1, mul_one, ENNReal.ofReal_eq_coe_nnreal]
  rw [hnorm]
  change ENNReal.ofReal c * V ^ (1 / 2 : ℝ) = ENNReal.ofReal (a ν)
  rw [← ENNReal.ofReal_toReal hV_lt.ne,
    ENNReal.ofReal_rpow_of_pos hVr_pos, ← ENNReal.ofReal_mul hc_nonneg]
  congr 1
  dsimp only [c]
  rw [mul_assoc, ← Real.rpow_add hVr_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma memL2Loc_shellWitness {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℕ → ℝ} (ha : ∀ ν, 0 ≤ a ν) {e₀ : F} (he₀ : ‖e₀‖ = 1) :
    MemL2Loc (shellWitness E a e₀) := by
  have hmeas_coeff : Measurable (fun x : E ↦
      a (shellIndex x) * ((volume (dyadicShell E (shellIndex x))).toReal) ^ (-(1 / 2 : ℝ))) :=
    (measurable_of_countable
      (fun n : ℕ ↦ a n * ((volume (dyadicShell E n)).toReal) ^ (-(1 / 2 : ℝ)))).comp
      measurable_shellIndex
  have hmeas : AEStronglyMeasurable (shellWitness E a e₀) volume :=
    hmeas_coeff.aestronglyMeasurable.smul aestronglyMeasurable_const
  rw [memL2Loc_iff]
  intro R _
  rw [memLp_iff, ← eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.nullMeasurableSet]
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hRle : R ≤ (2 : ℝ) ^ N := by
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hle_ball :
      eLpNorm (Set.indicator (Metric.ball (0 : E) R) (shellWitness E a e₀)) 2 volume ≤
        eLpNorm (Set.indicator (Metric.ball (0 : E) ((2 : ℝ) ^ N)) (shellWitness E a e₀)) 2
          volume := by
    refine eLpNorm_mono (hmeas.indicator Metric.isOpen_ball.measurableSet) fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball (0 : E) R
    · simp [hx, Metric.ball_subset_ball hRle hx]
    · simp [hx]
  refine lt_of_le_of_lt hle_ball (lt_of_le_of_lt (eLpNorm_ball_two_pow_le_sum N _) ?_)
  refine ENNReal.sum_lt_top.mpr fun ν _ ↦ ?_
  rw [shellL2ENorm_shellWitness ha he₀]
  exact ENNReal.ofReal_lt_top

private lemma exists_unit_vector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] : ∃ e₀ : F, ‖e₀‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma tsum_ofReal_eq_top_of_not_summable {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hns : ¬ Summable f) : (∑' n : ℕ, ENNReal.ofReal (f n)) = ⊤ := by
  by_contra hne
  have hsumm : Summable f := by
    refine summable_of_sum_le (c := (∑' n, ENNReal.ofReal (f n)).toReal) hf fun s ↦ ?_
    have hle : ∑ n ∈ s, ENNReal.ofReal (f n) ≤ ∑' n, ENNReal.ofReal (f n) :=
      sum_le_tsum s
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hf n)] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hle
  exact hns hsumm

/-- Strictness of `L²_{s₁} ⊂neq B_s` for `s < s₁`. -/
theorem exists_memAgmonBesov_not_memWeightedL2 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] {s s₁ : ℝ} (hss₁ : s < s₁) :
    ∃ u : E → F, MemAgmonBesov s u ∧ ¬ MemWeightedL2 s₁ u := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (F := F)
  let m : ℝ := (s + s₁) / 2
  let a : ℕ → ℝ := fun ν ↦ ((2 : ℝ) ^ ν) ^ (-m)
  have ha : ∀ ν, 0 ≤ a ν := fun _ ↦ by positivity
  refine ⟨shellWitness E a e₀, ?_, ?_⟩
  · rw [memAgmonBesov_iff]
    refine ⟨memL2Loc_shellWitness ha he₀, ?_⟩
    rw [agmonBesovENorm_def]
    have heq : (fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) *
        shellL2ENorm ν (shellWitness E a e₀)) =
        fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(m - s))) := by
      ext ν
      rw [shellL2ENorm_shellWitness ha he₀, ofReal_two_pow_mul]
      congr 2
      ring
    rw [heq]
    exact tsum_ofReal_two_pow_neg_lt_top (by dsimp only [m]; linarith)
  · rw [memWeightedL2_iff_tsum_sq]
    rintro ⟨_, hlt⟩
    have hge : ∀ ν : ℕ,
        (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s₁) *
          shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ) := by
      intro ν
      rw [shellL2ENorm_shellWitness ha he₀, ofReal_two_pow_mul, ENNReal.rpow_two, sq,
        ofReal_two_pow_mul]
      have hexp : 0 ≤ (s₁ + -m) + (s₁ + -m) := by dsimp only [m]; linarith
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ ν) ^ ((s₁ + -m) + (s₁ + -m)) :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hexp
      simpa using ENNReal.ofReal_le_ofReal h1
    have htop : (∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s₁) *
        shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ)) = ⊤ :=
      eq_top_iff.mpr (le_trans (by simp : (⊤ : ℝ≥0∞) ≤ ∑' _ : ℕ, (1 : ℝ≥0∞))
        (tsum_le_tsum hge))
    exact hlt.ne htop

/-- Strictness of `B_s ⊂neq L²_s` for every `s : ℝ`. -/
theorem exists_memWeightedL2_not_memAgmonBesov {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (s : ℝ) :
    ∃ u : E → F, MemWeightedL2 s u ∧ ¬ MemAgmonBesov s u := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (F := F)
  let a : ℕ → ℝ := fun ν ↦ ((2 : ℝ) ^ ν) ^ (-s) / ((ν : ℝ) + 1)
  have ha : ∀ ν, 0 ≤ a ν := fun _ ↦ by positivity
  have hprod : ∀ ν : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) * shellL2ENorm ν (shellWitness E a e₀) =
        ENNReal.ofReal (1 / ((ν : ℝ) + 1)) := by
    intro ν
    rw [shellL2ENorm_shellWitness ha he₀, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [a]
    rw [mul_div_assoc', ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  refine ⟨shellWitness E a e₀, ?_, ?_⟩
  · rw [memWeightedL2_iff_tsum_sq]
    refine ⟨memL2Loc_shellWitness ha he₀, ?_⟩
    have heq : (fun ν : ℕ ↦ (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) *
        shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ)) =
        fun ν : ℕ ↦ ENNReal.ofReal (1 / ((ν : ℝ) + 1) ^ 2) := by
      ext ν
      rw [hprod ν, ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_div_mul_one_div, sq]
    rw [heq]
    have hsumm : Summable (fun ν : ℕ ↦ 1 / ((ν : ℝ) + 1) ^ 2) := by
      have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  · rw [memAgmonBesov_iff]
    rintro ⟨_, hlt⟩
    rw [agmonBesovENorm_def] at hlt
    have heq : (∑' ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) *
        shellL2ENorm ν (shellWitness E a e₀)) =
        ∑' ν : ℕ, ENNReal.ofReal (1 / ((ν : ℝ) + 1)) :=
      tsum_congr hprod
    rw [heq] at hlt
    have hns : ¬ Summable (fun ν : ℕ ↦ 1 / ((ν : ℝ) + 1)) := by
      intro hs
      have h0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) :=
        (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hs)
      exact Real.not_summable_one_div_natCast h0
    exact hlt.ne (tsum_ofReal_eq_top_of_not_summable (fun _ ↦ by positivity) hns)

/-- Strictness of `L²_s ⊂neq L²` for `0 < s`. -/
theorem exists_memLp_not_memWeightedL2 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] {s : ℝ} (hs : 0 < s) :
    ∃ u : E → F, MemLp u 2 volume ∧ ¬ MemWeightedL2 s u := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (F := F)
  let a : ℕ → ℝ := fun ν ↦ ((2 : ℝ) ^ ν) ^ (-(s / 2))
  have ha : ∀ ν, 0 ≤ a ν := fun _ ↦ by positivity
  refine ⟨shellWitness E a e₀, ?_, ?_⟩
  · have hw0 : MemWeightedL2 0 (shellWitness E a e₀) := by
      rw [memWeightedL2_iff_tsum_sq]
      refine ⟨memL2Loc_shellWitness ha he₀, ?_⟩
      have heq : (fun ν : ℕ ↦ (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (0 : ℝ)) *
          shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ)) =
          fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) := by
        ext ν
        rw [shellL2ENorm_shellWitness ha he₀, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
          ENNReal.rpow_two, sq, ofReal_two_pow_mul]
        congr 2
        ring
      rw [heq]
      exact tsum_ofReal_two_pow_neg_lt_top hs
    exact memLp_of_memWeightedL2 le_rfl hw0
  · rw [memWeightedL2_iff_tsum_sq]
    rintro ⟨_, hlt⟩
    have hge : ∀ ν : ℕ,
        (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) *
          shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ) := by
      intro ν
      rw [shellL2ENorm_shellWitness ha he₀, ofReal_two_pow_mul, ENNReal.rpow_two, sq,
        ofReal_two_pow_mul]
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ ν) ^ ((s + -(s / 2)) + (s + -(s / 2))) :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      simpa using ENNReal.ofReal_le_ofReal h1
    have htop : (∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ s) *
        shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ)) = ⊤ :=
      eq_top_iff.mpr (le_trans (by simp : (⊤ : ℝ≥0∞) ≤ ∑' _ : ℕ, (1 : ℝ≥0∞))
        (tsum_le_tsum hge))
    exact hlt.ne htop

/-- Strictness of `L² ⊂neq L²_{-s}` for `0 < s`. -/
theorem exists_memWeightedL2_neg_not_memLp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] {s : ℝ} (hs : 0 < s) :
    ∃ u : E → F, MemWeightedL2 (-s) u ∧ ¬ MemLp u 2 volume := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (F := F)
  let a : ℕ → ℝ := fun _ ↦ 1
  have ha : ∀ ν, 0 ≤ a ν := fun _ ↦ zero_le_one
  refine ⟨shellWitness E a e₀, ?_, ?_⟩
  · rw [memWeightedL2_iff_tsum_sq]
    refine ⟨memL2Loc_shellWitness ha he₀, ?_⟩
    have heq : (fun ν : ℕ ↦ (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) *
        shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ)) =
        fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(2 * s))) := by
      ext ν
      rw [shellL2ENorm_shellWitness ha he₀]
      simp only [a, ENNReal.ofReal_one, mul_one, ENNReal.rpow_two, sq, ofReal_two_pow_mul]
      congr 2
      ring
    rw [heq]
    exact tsum_ofReal_two_pow_neg_lt_top (by linarith)
  · intro hlp
    have hlt : eLpNorm (shellWitness E a e₀) 2 volume ^ (2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlp.eLpNorm_lt_top.ne
    rw [eLpNorm_sq_eq_tsum_shellL2ENorm_sq] at hlt
    have heq :
        (∑' ν : ℕ, shellL2ENorm ν (shellWitness E a e₀) ^ (2 : ℝ)) = ∑' _ : ℕ, (1 : ℝ≥0∞) := by
      refine tsum_congr fun ν ↦ ?_
      rw [shellL2ENorm_shellWitness ha he₀]
      simp [a]
    rw [heq] at hlt
    exact hlt.ne (by simp)

/-- Strictness of `L²_{-s} ⊂neq B_{s,0}^*` for every `s : ℝ`. -/
theorem exists_memAgmonBesovDualZero_not_memWeightedL2_neg {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (s : ℝ) :
    ∃ u : E → F, MemAgmonBesovDualZero s u ∧ ¬ MemWeightedL2 (-s) u := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (F := F)
  let a : ℕ → ℝ := fun ν ↦ ((2 : ℝ) ^ ν) ^ s / Real.sqrt ((ν : ℝ) + 1)
  have ha : ∀ ν, 0 ≤ a ν := fun _ ↦ by positivity
  have hprod : ∀ ν : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν (shellWitness E a e₀) =
        ENNReal.ofReal (1 / Real.sqrt ((ν : ℝ) + 1)) := by
    intro ν
    rw [shellL2ENorm_shellWitness ha he₀, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [a]
    rw [mul_div_assoc', ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  refine ⟨shellWitness E a e₀, ?_, ?_⟩
  · rw [memAgmonBesovDualZero_iff]
    refine ⟨memL2Loc_shellWitness ha he₀, ?_⟩
    have hsqrt_top : Tendsto (fun ν : ℕ ↦ Real.sqrt ((ν : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)
    have hdiv_zero : Tendsto (fun ν : ℕ ↦ 1 / Real.sqrt ((ν : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hdiv_zero
    rw [ENNReal.ofReal_zero] at h1
    exact h1.congr fun ν ↦ (hprod ν).symm
  · rw [memWeightedL2_iff_tsum_sq]
    rintro ⟨_, hlt⟩
    have heq : (∑' ν : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) *
        shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ)) =
        ∑' ν : ℕ, ENNReal.ofReal (1 / ((ν : ℝ) + 1)) := by
      refine tsum_congr fun ν ↦ ?_
      rw [hprod ν, ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
    rw [heq] at hlt
    have hns : ¬ Summable (fun ν : ℕ ↦ 1 / ((ν : ℝ) + 1)) := by
      intro hs
      have h0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) :=
        (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hs)
      exact Real.not_summable_one_div_natCast h0
    exact hlt.ne (tsum_ofReal_eq_top_of_not_summable (fun _ ↦ by positivity) hns)

/-- Strictness of `B_{s,0}^* ⊂neq B_s^*` for every `s : ℝ`. -/
theorem exists_memAgmonBesovDual_not_memAgmonBesovDualZero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (s : ℝ) :
    ∃ u : E → F, MemAgmonBesovDual s u ∧ ¬ MemAgmonBesovDualZero s u := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (F := F)
  let a : ℕ → ℝ := fun ν ↦ ((2 : ℝ) ^ ν) ^ s
  have ha : ∀ ν, 0 ≤ a ν := fun _ ↦ by positivity
  have hprod : ∀ ν : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) * shellL2ENorm ν (shellWitness E a e₀) = 1 := by
    intro ν
    rw [shellL2ENorm_shellWitness ha he₀, ofReal_two_pow_mul, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  refine ⟨shellWitness E a e₀, ?_, ?_⟩
  · rw [memAgmonBesovDual_iff]
    refine ⟨memL2Loc_shellWitness ha he₀, ?_⟩
    rw [agmonBesovDualENorm_def]
    simp only [hprod]
    exact lt_of_le_of_lt (iSup_le fun _ ↦ le_rfl) ENNReal.one_lt_top
  · rw [memAgmonBesovDualZero_iff]
    rintro ⟨_, ht⟩
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop (𝓝 0) :=
      ht.congr hprod
    have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact one_ne_zero h10

/-- Strictness of `B_s^* ⊂neq L²_{-s₁}` for `s < s₁`. -/
theorem exists_memWeightedL2_neg_not_memAgmonBesovDual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] {s s₁ : ℝ} (hss₁ : s < s₁) :
    ∃ u : E → F, MemWeightedL2 (-s₁) u ∧ ¬ MemAgmonBesovDual s u := by
  obtain ⟨e₀, he₀⟩ := exists_unit_vector (F := F)
  let m : ℝ := (s + s₁) / 2
  let a : ℕ → ℝ := fun ν ↦ ((2 : ℝ) ^ ν) ^ m
  have ha : ∀ ν, 0 ≤ a ν := fun _ ↦ by positivity
  refine ⟨shellWitness E a e₀, ?_, ?_⟩
  · rw [memWeightedL2_iff_tsum_sq]
    refine ⟨memL2Loc_shellWitness ha he₀, ?_⟩
    have heq : (fun ν : ℕ ↦ (ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s₁)) *
        shellL2ENorm ν (shellWitness E a e₀)) ^ (2 : ℝ)) =
        fun ν : ℕ ↦ ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-(s₁ - s))) := by
      ext ν
      rw [shellL2ENorm_shellWitness ha he₀, ofReal_two_pow_mul, ENNReal.rpow_two, sq,
        ofReal_two_pow_mul]
      congr 2
      dsimp only [m]
      ring
    rw [heq]
    exact tsum_ofReal_two_pow_neg_lt_top (sub_pos.mpr hss₁)
  · rw [memAgmonBesovDual_iff]
    rintro ⟨_, hlt⟩
    rw [agmonBesovDualENorm_def] at hlt
    have htop : (⨆ ν : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ν) ^ (-s)) *
        shellL2ENorm ν (shellWitness E a e₀)) = ⊤ := by
      rw [iSup_eq_top]
      intro b hb
      have hbase : 1 < (2 : ℝ) ^ ((s₁ - s) / 2) :=
        Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
      obtain ⟨ν, hν⟩ :=
        (tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_gt_atTop b.toReal |>.exists
      refine ⟨ν, ?_⟩
      rw [shellL2ENorm_shellWitness ha he₀, ofReal_two_pow_mul]
      have heq : ((2 : ℝ) ^ ν) ^ (-s + m) = ((2 : ℝ) ^ ((s₁ - s) / 2)) ^ ν := by
        rw [← Real.rpow_natCast (2 : ℝ) ν, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ ((s₁ - s) / 2)) ν,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        dsimp only [m]
        ring
      rw [heq, ← ENNReal.ofReal_toReal hb.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hν)).mpr hν
    exact hlt.ne htop

end AgmonBesov

end
