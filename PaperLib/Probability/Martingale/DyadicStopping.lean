module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dyadic Grids and Optional Stopping for Continuous Martingales

This module develops dyadic first-hitting times and optional stopping on a compact interval
`[0, T]` under standard Lean axioms, requiring neither right-continuity nor completeness of the
underlying filtration:

- `dyadicGridPt`: clamped level-`n` dyadic partition points on `[s, t] ⊆ [0, T]`.
- `dyadicLevelTime` and `dyadicHittingTime`: finite-level dyadic first-hitting times of
  `{H u ≥ R}` and their decreasing limit.
- `integrable_and_setIntegral_stopped_dyadicHittingTime`: uniform integrability and optional
  stopping for a.s. continuous real martingales stopped at `dyadicHittingTime`.
- `integral_stopped_martingale_sub_eq_zero`: optional stopping increment orthogonality for
  bounded a.s. continuous complex martingales stopped at `dyadicHittingTime`.
-/

public section

open Filter MeasureTheory Topology

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Dyadic Grid on a Compact Interval -/

section DyadicGrid

variable {T : ℝ} (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)

/-- The `k`-th dyadic grid point at level `n` on `[s, t] ⊆ [0, T]`, clamped at `t` for
`k ≥ 2 ^ n`. -/
noncomputable def dyadicGridPt (n k : ℕ) : Set.Icc (0 : ℝ) T :=
  ⟨(s : ℝ) + ((min k (2 ^ n) : ℕ) : ℝ) / (2 ^ n : ℝ) * ((t : ℝ) - (s : ℝ)), by
    have hq1 : ((min k (2 ^ n) : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.min_le_right k (2 ^ n)
    have hts : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hst
    exact ⟨by linarith [s.2.1, mul_nonneg (by positivity :
        0 ≤ ((min k (2 ^ n) : ℕ) : ℝ) / (2 ^ n : ℝ)) hts],
      by linarith [t.2.2, mul_le_mul_of_nonneg_right hq1 hts]⟩⟩

/-- Coercion formula for `dyadicGridPt`. -/
@[simp]
theorem dyadicGridPt_coe (n k : ℕ) :
    (dyadicGridPt s t hst n k : ℝ) =
      (s : ℝ) + ((min k (2 ^ n) : ℕ) : ℝ) / (2 ^ n : ℝ) * ((t : ℝ) - (s : ℝ)) := by rfl

/-- The `0`-th dyadic grid point is the left endpoint `s`. -/
@[simp]
theorem dyadicGridPt_zero (n : ℕ) : dyadicGridPt s t hst n 0 = s := by
  apply Subtype.ext; simp

/-- Every dyadic grid point with index `k ≥ 2 ^ n` is clamped at the right endpoint `t`. -/
theorem dyadicGridPt_of_ge {n k : ℕ} (hk : 2 ^ n ≤ k) : dyadicGridPt s t hst n k = t := by
  apply Subtype.ext; simp [min_eq_right hk]

/-- The `2 ^ n`-th dyadic grid point at level `n` is the right endpoint `t`. -/
@[simp]
theorem dyadicGridPt_two_pow (n : ℕ) : dyadicGridPt s t hst n (2 ^ n) = t := by
  exact dyadicGridPt_of_ge s t hst le_rfl

/-- Every dyadic grid point lies to the right of `s`. -/
theorem dyadicGridPt_ge_left (n k : ℕ) : s ≤ dyadicGridPt s t hst n k := by
  change (s : ℝ) ≤ (dyadicGridPt s t hst n k : ℝ); rw [dyadicGridPt_coe]
  linarith [mul_nonneg (by positivity : 0 ≤ ((min k (2 ^ n) : ℕ) : ℝ) / (2 ^ n : ℝ))
    (sub_nonneg.mpr hst)]

/-- Every dyadic grid point lies to the left of `t`. -/
theorem dyadicGridPt_le_right (n k : ℕ) : dyadicGridPt s t hst n k ≤ t := by
  change (dyadicGridPt s t hst n k : ℝ) ≤ (t : ℝ); rw [dyadicGridPt_coe]
  have hq1 : ((min k (2 ^ n) : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.min_le_right k (2 ^ n)
  linarith [mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hst)]

/-- Dyadic grid points are monotone in the index `k`. -/
theorem dyadicGridPt_mono (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dyadicGridPt s t hst n k₁ ≤ dyadicGridPt s t hst n k₂ := by
  change (dyadicGridPt s t hst n k₁ : ℝ) ≤ (dyadicGridPt s t hst n k₂ : ℝ)
  rw [dyadicGridPt_coe, dyadicGridPt_coe]
  have hts : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hst
  have hmin : ((min k₁ (2 ^ n) : ℕ) : ℝ) ≤ ((min k₂ (2 ^ n) : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right (2 ^ n) hk
  gcongr

/-- Doubling the grid level and the index preserves the dyadic grid point. -/
theorem dyadicGridPt_refine (n k : ℕ) :
    dyadicGridPt s t hst (n + 1) (2 * k) = dyadicGridPt s t hst n k := by
  apply Subtype.ext; rw [dyadicGridPt_coe, dyadicGridPt_coe]
  rw [show min (2 * k) (2 ^ (n + 1)) = 2 * min k (2 ^ n) by
    rw [pow_succ', Nat.mul_min_mul_left]]
  push_cast; field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0)]; ring

/-- Refining from level `n` to any higher level `m ≥ n` preserves dyadic grid points. -/
theorem dyadicGridPt_refine_pow {n m : ℕ} (hnm : n ≤ m) (k : ℕ) :
    dyadicGridPt s t hst m (k * 2 ^ (m - n)) = dyadicGridPt s t hst n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  simp only [add_tsub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ', ← mul_assoc, mul_comm k 2, mul_assoc, dyadicGridPt_refine, ih]

/-- Consecutive dyadic grid points at level `n` are separated by `(t - s) / 2 ^ n`. -/
theorem dyadicGridPt_sub_eq {n k : ℕ} (hk : k < 2 ^ n) :
    (dyadicGridPt s t hst n (k + 1) : ℝ) - (dyadicGridPt s t hst n k : ℝ) =
      ((t : ℝ) - (s : ℝ)) / (2 ^ n : ℝ) := by
  rw [dyadicGridPt_coe, dyadicGridPt_coe, min_eq_left (Nat.succ_le_of_lt hk),
    min_eq_left hk.le]
  push_cast; ring

end DyadicGrid

/-! ### Dyadic Hitting Times -/

section DyadicHitting

variable {Ω : Type*} {T : ℝ} (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
  (H : Set.Icc (0 : ℝ) T → Ω → ℝ) (R : ℝ)

private lemma exists_div_two_pow_lt {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, x / (2 ^ n : ℝ) < δ := by
  by_cases hx0 : x = 0
  · exact ⟨0, fun n _ ↦ by simp [hx0, hδ]⟩
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hxp) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpow : (2 ^ N : ℝ) ≤ (2 ^ n : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
    rw [one_div, inv_pow, lt_div_iff₀ hxp] at hN
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ n : ℝ))]
    have hmul := mul_lt_mul_of_pos_right hN (by positivity : (0 : ℝ) < (2 ^ N : ℝ))
    have hc : (2 ^ N : ℝ)⁻¹ * x * (2 ^ N : ℝ) = x := by field_simp
    nlinarith

private noncomputable def dyadicLevelHit (m : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ j ≤ 2 ^ m, R ≤ H (dyadicGridPt s t hst m j) ω then Nat.find h else 2 ^ m

/-- The level-`m` dyadic first-hitting time on `[s, t]` of `{H u ≥ R}`, equal to `t` if no
level-`m` dyadic grid point reaches level `R`. -/
noncomputable def dyadicLevelTime (m : ℕ) (ω : Ω) : Set.Icc (0 : ℝ) T :=
  dyadicGridPt s t hst m (dyadicLevelHit s t hst H R m ω)

private lemma dyadicLevelHit_le (m : ℕ) (ω : Ω) :
    dyadicLevelHit s t hst H R m ω ≤ 2 ^ m := by
  classical
  unfold dyadicLevelHit; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private lemma dyadicLevelHit_le_iff {m k : ℕ} (hk : k < 2 ^ m) (ω : Ω) :
    dyadicLevelHit s t hst H R m ω ≤ k ↔
      ∃ j ≤ k, R ≤ H (dyadicGridPt s t hst m j) ω := by
  classical
  unfold dyadicLevelHit; split_ifs with h
  · exact ⟨fun hle ↦ ⟨Nat.find h, hle, (Nat.find_spec h).2⟩,
      fun ⟨j, hjk, hjR⟩ ↦ le_trans (Nat.find_min' h ⟨le_trans hjk hk.le, hjR⟩) hjk⟩
  · exact ⟨fun hle ↦ by omega,
      fun ⟨j, hjk, hjR⟩ ↦ False.elim (h ⟨j, le_trans hjk hk.le, hjR⟩)⟩

private lemma lt_of_lt_dyadicLevelHit {m j : ℕ} {ω : Ω}
    (hj : j < dyadicLevelHit s t hst H R m ω) : H (dyadicGridPt s t hst m j) ω < R := by
  have hlt2 : j < 2 ^ m := lt_of_lt_of_le hj (dyadicLevelHit_le s t hst H R m ω)
  by_contra hge; push Not at hge
  have := (dyadicLevelHit_le_iff s t hst H R hlt2 ω).mpr ⟨j, le_rfl, hge⟩; omega

private lemma dyadicLevelHit_spec {m : ℕ} {ω : Ω}
    (hlt : dyadicLevelHit s t hst H R m ω < 2 ^ m) :
    R ≤ H (dyadicLevelTime s t hst H R m ω) ω := by
  classical
  unfold dyadicLevelTime dyadicLevelHit; split_ifs with h
  · exact (Nat.find_spec h).2
  · obtain ⟨j, hjle, hjR⟩ := (dyadicLevelHit_le_iff s t hst H R hlt ω).mp le_rfl
    exact False.elim (h ⟨j, le_trans hjle hlt.le, hjR⟩)

/-- The level-`m` dyadic hitting times are antitone in the dyadic level `m`. -/
theorem dyadicLevelTime_antitone (ω : Ω) :
    Antitone (fun m ↦ dyadicLevelTime s t hst H R m ω) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_; unfold dyadicLevelTime
  by_cases hlt : dyadicLevelHit s t hst H R m ω < 2 ^ m
  · have hspec := dyadicLevelHit_spec s t hst H R hlt
    have h2j_lt : 2 * dyadicLevelHit s t hst H R m ω < 2 ^ (m + 1) := by rw [pow_succ']; omega
    have hle : dyadicLevelHit s t hst H R (m + 1) ω ≤ 2 * dyadicLevelHit s t hst H R m ω :=
      (dyadicLevelHit_le_iff s t hst H R h2j_lt ω).mpr
        ⟨2 * dyadicLevelHit s t hst H R m ω, le_rfl, by rwa [dyadicGridPt_refine]⟩
    exact le_trans (dyadicGridPt_mono s t hst (m + 1) hle)
      (dyadicGridPt_refine s t hst m _).le
  · rw [le_antisymm (dyadicLevelHit_le s t hst H R m ω) (Nat.le_of_not_lt hlt),
      dyadicGridPt_two_pow]
    exact dyadicGridPt_le_right s t hst (m + 1) _

private lemma bddBelow_dyadicLevelTime (ω : Ω) :
    BddBelow (Set.range fun m : ℕ ↦ (dyadicLevelTime s t hst H R m ω : ℝ)) :=
  ⟨(s : ℝ), by rintro _ ⟨m, rfl⟩; exact dyadicGridPt_ge_left s t hst m _⟩

/-- The dyadic hitting time on `[s, t]` of `{H u ≥ R}`, defined as the decreasing limit of the
level-`m` dyadic first-hitting times. -/
noncomputable def dyadicHittingTime (ω : Ω) : Set.Icc (0 : ℝ) T :=
  ⟨⨅ m : ℕ, (dyadicLevelTime s t hst H R m ω : ℝ),
    ⟨le_trans s.2.1 (le_ciInf fun m ↦ dyadicGridPt_ge_left s t hst m _),
      le_trans (ciInf_le (bddBelow_dyadicLevelTime s t hst H R ω) 0)
        (le_trans (dyadicGridPt_le_right s t hst 0 _) t.2.2)⟩⟩

/-- The dyadic hitting time is bounded above by every finite-level dyadic hitting time. -/
theorem dyadicHittingTime_le_level (m : ℕ) (ω : Ω) :
    dyadicHittingTime s t hst H R ω ≤ dyadicLevelTime s t hst H R m ω := by
  exact ciInf_le (bddBelow_dyadicLevelTime s t hst H R ω) m

/-- The finite-level dyadic hitting times converge to `dyadicHittingTime`. -/
theorem tendsto_dyadicLevelTime (ω : Ω) :
    Tendsto (fun m ↦ dyadicLevelTime s t hst H R m ω) atTop
      (𝓝 (dyadicHittingTime s t hst H R ω)) := by
  exact tendsto_subtype_rng.mpr (tendsto_atTop_ciInf
    (fun _ _ hm ↦ dyadicLevelTime_antitone s t hst H R ω hm)
    (bddBelow_dyadicLevelTime s t hst H R ω))

/-- The dyadic hitting time lies to the right of `s`. -/
theorem dyadicHittingTime_ge_left (ω : Ω) : s ≤ dyadicHittingTime s t hst H R ω := by
  change (s : ℝ) ≤ ⨅ m : ℕ, (dyadicLevelTime s t hst H R m ω : ℝ)
  exact le_ciInf fun m ↦ dyadicGridPt_ge_left s t hst m _

/-- The dyadic hitting time lies to the left of `t`. -/
theorem dyadicHittingTime_le_right (ω : Ω) : dyadicHittingTime s t hst H R ω ≤ t := by
  exact le_trans (dyadicHittingTime_le_level s t hst H R 0 ω) (dyadicGridPt_le_right s t hst 0 _)

/-- If `H u ω < R` throughout `[s, t]`, then the dyadic hitting time equals `t`. -/
theorem dyadicHittingTime_eq_right_of_lt {ω : Ω} (hH : ∀ u ∈ Set.Icc s t, H u ω < R) :
    dyadicHittingTime s t hst H R ω = t := by
  classical
  refine le_antisymm (dyadicHittingTime_le_right s t hst H R ω) (le_ciInf fun m ↦ ?_)
  have hnot : ¬ ∃ j ≤ 2 ^ m, R ≤ H (dyadicGridPt s t hst m j) ω := by
    rintro ⟨j, _, hjR⟩
    linarith [hH _ ⟨dyadicGridPt_ge_left s t hst m j, dyadicGridPt_le_right s t hst m j⟩]
  have hhit : dyadicLevelHit s t hst H R m ω = 2 ^ m := by
    unfold dyadicLevelHit; exact dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  change (t : ℝ) ≤ (dyadicGridPt s t hst m (dyadicLevelHit s t hst H R m ω) : ℝ)
  rw [hhit, dyadicGridPt_two_pow]

private lemma exists_dyadicGridPt_between {u v : Set.Icc (0 : ℝ) T}
    (hsu : s ≤ u) (huv : u < v) (hvt : v ≤ t) :
    ∃ m j, j ≤ 2 ^ m ∧ u ≤ dyadicGridPt s t hst m j ∧ dyadicGridPt s t hst m j < v := by
  classical
  obtain ⟨m, hm⟩ := exists_div_two_pow_lt (sub_nonneg.mpr hst) (sub_pos.mpr huv)
  have hstep := hm m le_rfl
  have hex : ∃ j, u ≤ dyadicGridPt s t hst m j :=
    ⟨2 ^ m, by rw [dyadicGridPt_two_pow]; exact le_trans huv.le hvt⟩
  let j := Nat.find hex
  refine ⟨m, j, Nat.find_min' hex (by rw [dyadicGridPt_two_pow]; exact le_trans huv.le hvt),
    Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · rw [hj0, dyadicGridPt_zero]; exact lt_of_le_of_lt hsu huv
  · have hpred : (dyadicGridPt s t hst m (j - 1) : ℝ) < (u : ℝ) :=
      lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hjpos Nat.zero_lt_one))
    have hlt2 : j - 1 < 2 ^ m := lt_of_lt_of_le (Nat.sub_lt hjpos Nat.zero_lt_one)
      (Nat.find_min' hex (by rw [dyadicGridPt_two_pow]; exact le_trans huv.le hvt))
    have hsub := dyadicGridPt_sub_eq s t hst hlt2; rw [Nat.sub_add_cancel hjpos] at hsub
    change (dyadicGridPt s t hst m j : ℝ) < (v : ℝ); linarith

/-- Along a continuous sample path starting at or below `R`, the gauge `H` stays bounded by `R`
up to and including `dyadicHittingTime`. -/
theorem le_of_le_dyadicHittingTime {ω : Ω}
    (hH_cont : Continuous (fun v ↦ H v ω)) (hHs : H s ω ≤ R)
    {u : Set.Icc (0 : ℝ) T} (hsu : s ≤ u)
    (hu : u ≤ dyadicHittingTime s t hst H R ω) : H u ω ≤ R := by
  by_cases heq : u = s
  · rwa [heq]
  · have hsu_lt : (s : ℝ) < (u : ℝ) := lt_of_le_of_ne hsu (fun h ↦ heq (Subtype.ext h.symm))
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hH_cont) u hgt
    let w : Set.Icc (0 : ℝ) T := ⟨max (s : ℝ) ((u : ℝ) - δ / 2),
      ⟨le_trans s.2.1 (le_max_left _ _),
        max_le (le_trans hst t.2.2) (by linarith [u.2.2])⟩⟩
    have hsw : s ≤ w := le_max_left (s : ℝ) ((u : ℝ) - δ / 2)
    have hwu : w < u := max_lt hsu_lt (by linarith)
    obtain ⟨m, j, _, hwj, hju⟩ := exists_dyadicGridPt_between s t hst hsw hwu
      (le_trans hu (dyadicHittingTime_le_right s t hst H R ω))
    have hdist : dist (dyadicGridPt s t hst m j) u < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hju))]
      linarith [le_trans (le_max_right (s : ℝ) ((u : ℝ) - δ / 2)) hwj]
    have hjlt_tau : dyadicGridPt s t hst m j < dyadicLevelTime s t hst H R m ω :=
      lt_of_lt_of_le hju (le_trans hu (dyadicHittingTime_le_level s t hst H R m ω))
    have hjlt_hit : j < dyadicLevelHit s t hst H R m ω := by
      by_contra hge; push Not at hge
      exact not_le_of_gt hjlt_tau (dyadicGridPt_mono s t hst m hge)
    have hgtR : R < H (dyadicGridPt s t hst m j) ω := hball (Metric.mem_ball.mpr hdist)
    linarith [hgtR, lt_of_lt_dyadicLevelHit s t hst H R hjlt_hit]

/-- For a continuous monotone gauge `H`, a point `u ∈ [s, t)` strictly precedes
`dyadicHittingTime` if and only if `H u ω < R`. -/
theorem lt_dyadicHittingTime_iff_lt_of_continuous_monotone {ω : Ω}
    (hH_cont : Continuous (fun v ↦ H v ω)) (hH_mono : Monotone (fun v ↦ H v ω))
    {u : Set.Icc (0 : ℝ) T} (hsu : s ≤ u) (hut : u < t) :
    u < dyadicHittingTime s t hst H R ω ↔ H u ω < R := by
  classical
  constructor
  · intro hlt; by_contra hge; push Not at hge
    obtain ⟨m, j, hjle, huj, hjτ⟩ :=
      exists_dyadicGridPt_between s t hst hsu hlt (dyadicHittingTime_le_right s t hst H R ω)
    have hle_time : dyadicLevelTime s t hst H R m ω ≤ dyadicGridPt s t hst m j := by
      by_cases hjlt : j < 2 ^ m
      · exact dyadicGridPt_mono s t hst m
          ((dyadicLevelHit_le_iff s t hst H R hjlt ω).mpr
            ⟨j, le_rfl, le_trans hge (hH_mono huj)⟩)
      · rw [le_antisymm hjle (Nat.le_of_not_lt hjlt), dyadicGridPt_two_pow]
        exact dyadicGridPt_le_right s t hst m _
    exact not_le_of_gt hjτ (le_trans (dyadicHittingTime_le_level s t hst H R m ω) hle_time)
  · intro hHlt
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hH_cont continuous_const) u hHlt
    let w : ℝ := min ((u : ℝ) + δ / 2) (t : ℝ)
    have huw : (u : ℝ) < w := lt_min (by linarith) (hut : (u : ℝ) < (t : ℝ))
    change (u : ℝ) < ⨅ m : ℕ, (dyadicLevelTime s t hst H R m ω : ℝ)
    refine lt_of_lt_of_le huw (le_ciInf fun m ↦ ?_)
    by_cases hlt : dyadicLevelHit s t hst H R m ω < 2 ^ m
    · have hspec := dyadicLevelHit_spec s t hst H R hlt
      by_contra hltw; push Not at hltw
      have hltR : H (dyadicLevelTime s t hst H R m ω) ω < R := by
        by_cases hle_u : dyadicLevelTime s t hst H R m ω ≤ u
        · exact lt_of_le_of_lt (hH_mono hle_u) hHlt
        · push Not at hle_u; apply hball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
            abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hle_u))]
          linarith [lt_of_lt_of_le hltw (min_le_left ((u : ℝ) + δ / 2) (t : ℝ))]
      linarith
    · have heq : dyadicLevelHit s t hst H R m ω = 2 ^ m :=
        le_antisymm (dyadicLevelHit_le s t hst H R m ω) (Nat.le_of_not_lt hlt)
      change w ≤ (dyadicGridPt s t hst m (dyadicLevelHit s t hst H R m ω) : ℝ)
      rw [heq, dyadicGridPt_two_pow]; exact min_le_right _ _

end DyadicHitting

/-! ### Discrete Optional Stopping Along Dyadic Grids -/

section DiscreteStopping

variable {Ω : Type*} {T : ℝ}

private noncomputable def dyadicFiltration {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (m : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (dyadicGridPt s t hst m k)
  mono' _ _ hk := ℱ.mono (dyadicGridPt_mono s t hst m hk)
  le' k := ℱ.le (dyadicGridPt s t hst m k)

private lemma measurableSet_dyadicLevelHit_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) {H : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u)) (R : ℝ) (m k : ℕ) :
    MeasurableSet[ℱ (dyadicGridPt s t hst m k)]
      {ω | dyadicLevelHit s t hst H R m ω ≤ k} := by
  by_cases hk : k < 2 ^ m
  · have hset : {ω | dyadicLevelHit s t hst H R m ω ≤ k} =
        ⋃ j ∈ Finset.Iic k, {ω | R ≤ H (dyadicGridPt s t hst m j) ω} := by
      ext ω; simp [dyadicLevelHit_le_iff s t hst H R hk ω]
    rw [hset]
    exact Finset.measurableSet_biUnion (Finset.Iic k) fun j hj ↦
      ℱ.mono (dyadicGridPt_mono s t hst m (Finset.mem_Iic.mp hj)) _
        ((hH_meas (dyadicGridPt s t hst m j)).measurable measurableSet_Ici)
  · have hset : {ω | dyadicLevelHit s t hst H R m ω ≤ k} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_trans (dyadicLevelHit_le s t hst H R m ω) (Nat.le_of_not_lt hk)
    rw [hset]; exact MeasurableSet.univ

private lemma measurableSet_lt_dyadicLevelHit {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) {H : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u)) (R : ℝ) (m j : ℕ) :
    MeasurableSet[ℱ (dyadicGridPt s t hst m j)]
      {ω' | j < dyadicLevelHit s t hst H R m ω'} := by
  have hs : {ω' | j < dyadicLevelHit s t hst H R m ω'} =
      {ω' | dyadicLevelHit s t hst H R m ω' ≤ j}ᶜ := by
    ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
  rw [hs]; exact (measurableSet_dyadicLevelHit_le s t hst hH_meas R m j).compl

private lemma isStoppingTime_dyadicLevelHit {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) {H : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u)) (R : ℝ) (m : ℕ) :
    IsStoppingTime (dyadicFiltration ℱ s t hst m)
      (fun ω ↦ (dyadicLevelHit s t hst H R m ω : WithTop ℕ)) := fun k ↦ by
  change MeasurableSet[ℱ (dyadicGridPt s t hst m k)]
    {ω | (dyadicLevelHit s t hst H R m ω : WithTop ℕ) ≤ (k : WithTop ℕ)}
  simpa using measurableSet_dyadicLevelHit_le s t hst hH_meas R m k

private lemma martingale_dyadic_comp {E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {X : Set.Icc (0 : ℝ) T → Ω → E}
    (hX : Martingale X ℱ P) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (m : ℕ) :
    Martingale (fun k ω ↦ X (dyadicGridPt s t hst m k) ω)
      (dyadicFiltration ℱ s t hst m) P :=
  ⟨fun k ↦ hX.1 (dyadicGridPt s t hst m k),
    fun _ _ hij ↦ hX.2 _ _ (dyadicGridPt_mono s t hst m hij)⟩

private lemma integrable_mul_of_bdd_left {E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedRing E] {f g : Ω → E} {C : ℝ} (hf_m : AEStronglyMeasurable f P)
    (hf_b : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  Integrable.mono' (hg.norm.const_mul (max C 0)) (hf_m.mul hg.aestronglyMeasurable)
    (by filter_upwards [hf_b] with ω hω
        exact le_trans (norm_mul_le _ _)
          (mul_le_mul_of_nonneg_right (le_trans hω (le_max_left _ _)) (norm_nonneg _)))

private lemma integral_mul_diff_eq_zero_real {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {G D : Ω → ℝ}
    (hG_meas : StronglyMeasurable[m] G) (hG_bdd : ∃ C_G, ∀ ω, |G ω| ≤ C_G)
    (hD_int : Integrable D P) (hD_zero : ∀ A, MeasurableSet[m] A → ∫ ω in A, D ω ∂P = 0) :
    ∫ ω, G ω * D ω ∂P = 0 := by
  obtain ⟨C_G, hC_G⟩ := hG_bdd
  have hcond0 : P[D | m] =ᵐ[P] 0 :=
    (ae_eq_condExp_of_forall_setIntegral_eq hm hD_int (fun _ _ _ ↦ integrableOn_zero)
      (fun A hA _ ↦ by simpa using (hD_zero A hA).symm)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hGD_int : Integrable (G * D) P :=
    integrable_mul_of_bdd_left (hG_meas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall hC_G) hD_int
  have hzero_ae : P[G * D | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hG_meas hGD_int hD_int, hcond0]
      with ω h1 h2; simp [Pi.mul_apply, h1, h2]
  calc ∫ ω, G ω * D ω ∂P = ∫ ω, P[G * D | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae hzero_ae
    _ = 0 := integral_zero _ _

private lemma integral_mul_diff_eq_zero_complex {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {G D : Ω → ℂ} (hG_meas : StronglyMeasurable[m] G) (hG_bdd : ∃ C_G, ∀ ω, ‖G ω‖ ≤ C_G)
    (hD_int : Integrable D P) (hD_zero : ∀ A, MeasurableSet[m] A → ∫ ω in A, D ω ∂P = 0) :
    ∫ ω, G ω * D ω ∂P = 0 := by
  obtain ⟨C_G, hC_G⟩ := hG_bdd
  have hGD_int : Integrable (fun ω ↦ G ω * D ω) P :=
    integrable_mul_of_bdd_left (hG_meas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall hC_G) hD_int
  have hre_m := Complex.continuous_re.comp_stronglyMeasurable hG_meas
  have him_m := Complex.continuous_im.comp_stronglyMeasurable hG_meas
  have hDre_i : Integrable (fun ω ↦ (D ω).re) P := Complex.reCLM.integrable_comp hD_int
  have hDim_i : Integrable (fun ω ↦ (D ω).im) P := Complex.imCLM.integrable_comp hD_int
  have hclm_z : ∀ (L : ℂ →L[ℝ] ℝ) A, MeasurableSet[m] A → ∫ ω in A, L (D ω) ∂P = 0 :=
    fun L A hA ↦ by
      rw [ContinuousLinearMap.integral_comp_comm L hD_int.integrableOn,
        hD_zero A hA, map_zero]
  have hre_b : ∀ ω, |(G ω).re| ≤ C_G := fun ω ↦ le_trans (Complex.abs_re_le_norm _) (hC_G ω)
  have him_b : ∀ ω, |(G ω).im| ≤ C_G := fun ω ↦ le_trans (Complex.abs_im_le_norm _) (hC_G ω)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hGD_int]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.zero_re]
    rw [integral_sub
        (integrable_mul_of_bdd_left (hre_m.mono hm).aestronglyMeasurable
          (.of_forall hre_b) hDre_i)
        (integrable_mul_of_bdd_left (him_m.mono hm).aestronglyMeasurable
          (.of_forall him_b) hDim_i),
      integral_mul_diff_eq_zero_real hm hre_m ⟨C_G, hre_b⟩ hDre_i (hclm_z Complex.reCLM),
      integral_mul_diff_eq_zero_real hm him_m ⟨C_G, him_b⟩ hDim_i (hclm_z Complex.imCLM),
      sub_self]
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hGD_int]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.zero_im]
    rw [integral_add
        (integrable_mul_of_bdd_left (hre_m.mono hm).aestronglyMeasurable
          (.of_forall hre_b) hDim_i)
        (integrable_mul_of_bdd_left (him_m.mono hm).aestronglyMeasurable
          (.of_forall him_b) hDre_i),
      integral_mul_diff_eq_zero_real hm hre_m ⟨C_G, hre_b⟩ hDim_i (hclm_z Complex.imCLM),
      integral_mul_diff_eq_zero_real hm him_m ⟨C_G, him_b⟩ hDre_i (hclm_z Complex.reCLM),
      add_zero]

private lemma stronglyMeasurable_stopped_dyadic {E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {X : Set.Icc (0 : ℝ) T → Ω → E}
    (hX_adp : StronglyAdapted ℱ X) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    {H : Set.Icc (0 : ℝ) T → Ω → ℝ} (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u))
    (R : ℝ) (m j : ℕ) :
    StronglyMeasurable[ℱ (dyadicGridPt s t hst m j)]
      (fun ω ↦ X (dyadicGridPt s t hst m j ⊓ dyadicLevelTime s t hst H R m ω) ω) := by
  classical
  have heq : (fun ω ↦ X (dyadicGridPt s t hst m j ⊓ dyadicLevelTime s t hst H R m ω) ω) =
      fun ω ↦ (∑ i ∈ Finset.range j,
        {ω' | dyadicLevelHit s t hst H R m ω' = i}.indicator
          (fun ω' ↦ X (dyadicGridPt s t hst m i) ω') ω) +
        {ω' | j ≤ dyadicLevelHit s t hst H R m ω'}.indicator
          (fun ω' ↦ X (dyadicGridPt s t hst m j) ω') ω := by
    ext ω; unfold dyadicLevelTime; by_cases hlt : dyadicLevelHit s t hst H R m ω < j
    · rw [inf_eq_right.mpr (dyadicGridPt_mono s t hst m hlt.le),
        Set.indicator_of_notMem (by simpa using hlt), add_zero,
        Finset.sum_eq_single (dyadicLevelHit s t hst H R m ω)]
      · simp
      · intro i _ hne; exact Set.indicator_of_notMem (Ne.symm hne) _
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
    · push Not at hlt
      rw [inf_eq_left.mpr (dyadicGridPt_mono s t hst m hlt), Set.indicator_of_mem hlt,
        Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun heq' ↦ by
          have := Finset.mem_range.mp hi
          change dyadicLevelHit s t hst H R m ω = i at heq'; omega) _, zero_add]
  rw [heq]
  refine StronglyMeasurable.add
    (Finset.stronglyMeasurable_fun_sum (Finset.range j) fun i hi ↦ ?_) ?_
  · have hij : i ≤ j := (Finset.mem_range.mp hi).le
    have hset : MeasurableSet[ℱ (dyadicGridPt s t hst m j)]
        {ω' | dyadicLevelHit s t hst H R m ω' = i} := by
      rcases i with _ | i'
      · have h0 : {ω' | dyadicLevelHit s t hst H R m ω' = 0} =
            {ω' | dyadicLevelHit s t hst H R m ω' ≤ 0} := by ext ω'; simp
        rw [h0]; exact ℱ.mono (dyadicGridPt_mono s t hst m hij) _
          (measurableSet_dyadicLevelHit_le s t hst hH_meas R m 0)
      · have hs : {ω' | dyadicLevelHit s t hst H R m ω' = i' + 1} =
            {ω' | dyadicLevelHit s t hst H R m ω' ≤ i' + 1} \
            {ω' | dyadicLevelHit s t hst H R m ω' ≤ i'} := by
          ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
        rw [hs]
        exact (ℱ.mono (dyadicGridPt_mono s t hst m hij) _
            (measurableSet_dyadicLevelHit_le s t hst hH_meas R m (i' + 1))).diff
          (ℱ.mono (dyadicGridPt_mono s t hst m (Nat.le_of_succ_le hij)) _
            (measurableSet_dyadicLevelHit_le s t hst hH_meas R m i'))
    exact ((hX_adp _).mono (ℱ.mono (dyadicGridPt_mono s t hst m hij))).indicator hset
  · have hset : MeasurableSet[ℱ (dyadicGridPt s t hst m j)]
        {ω' | j ≤ dyadicLevelHit s t hst H R m ω'} := by
      rcases j with _ | j'
      · simp [MeasurableSet.univ]
      · have hs : {ω' | j' + 1 ≤ dyadicLevelHit s t hst H R m ω'} =
            {ω' | dyadicLevelHit s t hst H R m ω' ≤ j'}ᶜ := by
          ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
        rw [hs]
        exact (ℱ.mono (dyadicGridPt_mono s t hst m (Nat.le_succ j')) _
          (measurableSet_dyadicLevelHit_le s t hst hH_meas R m j')).compl
    exact (hX_adp _).indicator hset

/-- Stopping a strongly adapted process `X` at the refined level-`(d + n)` dyadic hitting time
evaluated at a level-`n` grid point is strongly measurable with respect to the corresponding
`σ`-algebra `ℱ (dyadicGridPt s t hst n k)`. -/
theorem stronglyMeasurable_stopped_dyadicLevelTime {E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {X : Set.Icc (0 : ℝ) T → Ω → E}
    (hX_adp : StronglyAdapted ℱ X) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    {H : Set.Icc (0 : ℝ) T → Ω → ℝ} (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u))
    (R : ℝ) (n d k : ℕ) :
    StronglyMeasurable[ℱ (dyadicGridPt s t hst n k)]
      (fun ω ↦ X (dyadicGridPt s t hst n k ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω) := by
  have hsm := stronglyMeasurable_stopped_dyadic hX_adp s t hst hH_meas R (d + n)
    (k * 2 ^ (d + n - n))
  rwa [dyadicGridPt_refine_pow s t hst (Nat.le_add_left n d) k] at hsm

/-- Stopping a strongly adapted a.s. continuous real-valued process at `dyadicHittingTime` yields
an a.e. strongly measurable random variable at every dyadic grid point. -/
theorem aestronglyMeasurable_stopped_dyadicHittingTime {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {X : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ X u ω))
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) {H : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u)) (R : ℝ) (n k : ℕ) :
    AEStronglyMeasurable
      (fun ω ↦ X (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω) P :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun d ↦ ((stronglyMeasurable_stopped_dyadicLevelTime hX_adp s t hst hH_meas R n d k).mono
      (ℱ.le _)).aestronglyMeasurable)
    (by filter_upwards [hX_cont] with ω hω
        exact (hω.tendsto _).comp (tendsto_const_nhds.min
          ((tendsto_dyadicLevelTime s t hst H R ω).comp (tendsto_add_atTop_nat n))))

private lemma stopped_level_step_eq {E : Type*} [AddCommGroup E]
    (X : Set.Icc (0 : ℝ) T → Ω → E) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    (H : Set.Icc (0 : ℝ) T → Ω → ℝ) (R : ℝ) (m j : ℕ) (ω : Ω) :
    X (dyadicGridPt s t hst m (j + 1) ⊓ dyadicLevelTime s t hst H R m ω) ω -
      X (dyadicGridPt s t hst m j ⊓ dyadicLevelTime s t hst H R m ω) ω =
      {ω' | j < dyadicLevelHit s t hst H R m ω'}.indicator
        (fun ω' ↦ X (dyadicGridPt s t hst m (j + 1)) ω' - X (dyadicGridPt s t hst m j) ω')
        ω := by
  unfold dyadicLevelTime; by_cases hlt : j < dyadicLevelHit s t hst H R m ω
  · rw [inf_eq_left.mpr (dyadicGridPt_mono s t hst m (Nat.succ_le_of_lt hlt)),
      inf_eq_left.mpr (dyadicGridPt_mono s t hst m hlt.le), Set.indicator_of_mem hlt]
  · push Not at hlt
    rw [inf_eq_right.mpr (dyadicGridPt_mono s t hst m (le_trans hlt (Nat.le_succ j))),
      inf_eq_right.mpr (dyadicGridPt_mono s t hst m hlt), sub_self,
      Set.indicator_of_notMem (by simpa using hlt)]

private lemma integrable_and_setIntegral_stopped_level_sub {E : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {X : Set.Icc (0 : ℝ) T → Ω → E}
    (hX : Martingale X ℱ P) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    {H : Set.Icc (0 : ℝ) T → Ω → ℝ} (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u))
    (R : ℝ) (m : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    Integrable (fun ω ↦
      X (dyadicGridPt s t hst m j₂ ⊓ dyadicLevelTime s t hst H R m ω) ω -
      X (dyadicGridPt s t hst m j₁ ⊓ dyadicLevelTime s t hst H R m ω) ω) P ∧
    ∀ A, MeasurableSet[ℱ (dyadicGridPt s t hst m j₁)] A →
      ∫ ω in A, (X (dyadicGridPt s t hst m j₂ ⊓ dyadicLevelTime s t hst H R m ω) ω -
        X (dyadicGridPt s t hst m j₁ ⊓ dyadicLevelTime s t hst H R m ω) ω) ∂P = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
  induction d with
  | zero => exact ⟨by simp, fun _ _ ↦ by simp⟩
  | succ r ihr =>
    have hpt : (fun ω ↦
        X (dyadicGridPt s t hst m (j₁ + r + 1) ⊓ dyadicLevelTime s t hst H R m ω) ω -
        X (dyadicGridPt s t hst m (j₁ + r) ⊓ dyadicLevelTime s t hst H R m ω) ω) =
        {ω' | j₁ + r < dyadicLevelHit s t hst H R m ω'}.indicator
          (fun ω' ↦ X (dyadicGridPt s t hst m (j₁ + r + 1)) ω' -
            X (dyadicGridPt s t hst m (j₁ + r)) ω') :=
      funext (stopped_level_step_eq X s t hst H R m (j₁ + r))
    have hstep_int : Integrable (fun ω ↦
        X (dyadicGridPt s t hst m (j₁ + r + 1) ⊓ dyadicLevelTime s t hst H R m ω) ω -
        X (dyadicGridPt s t hst m (j₁ + r) ⊓ dyadicLevelTime s t hst H R m ω) ω) P := by
      rw [hpt]
      exact ((hX.integrable _).sub (hX.integrable _)).indicator
        (ℱ.le _ _ (measurableSet_lt_dyadicLevelHit s t hst hH_meas R m (j₁ + r)))
    have hs : ∀ ω,
        X (dyadicGridPt s t hst m (j₁ + (r + 1)) ⊓ dyadicLevelTime s t hst H R m ω) ω -
        X (dyadicGridPt s t hst m j₁ ⊓ dyadicLevelTime s t hst H R m ω) ω =
        (X (dyadicGridPt s t hst m (j₁ + r + 1) ⊓ dyadicLevelTime s t hst H R m ω) ω -
         X (dyadicGridPt s t hst m (j₁ + r) ⊓ dyadicLevelTime s t hst H R m ω) ω) +
        (X (dyadicGridPt s t hst m (j₁ + r) ⊓ dyadicLevelTime s t hst H R m ω) ω -
         X (dyadicGridPt s t hst m j₁ ⊓ dyadicLevelTime s t hst H R m ω) ω) := fun ω ↦ by
      simp only [← add_assoc, sub_add_sub_cancel]
    refine ⟨(hstep_int.add ihr.1).congr (.of_forall fun ω ↦ (hs ω).symm), fun A hA ↦ ?_⟩
    simp_rw [hs]
    rw [integral_add hstep_int.integrableOn ihr.1.integrableOn, ihr.2 A hA, add_zero]
    have hB : MeasurableSet[ℱ (dyadicGridPt s t hst m (j₁ + r))]
        (A ∩ {ω' | j₁ + r < dyadicLevelHit s t hst H R m ω'}) :=
      (ℱ.mono (dyadicGridPt_mono s t hst m (Nat.le_add_right j₁ r)) _ hA).inter
        (measurableSet_lt_dyadicLevelHit s t hst hH_meas R m (j₁ + r))
    rw [hpt, setIntegral_indicator
        (ℱ.le _ _ (measurableSet_lt_dyadicLevelHit s t hst hH_meas R m _)),
      integral_sub (hX.integrable _).integrableOn (hX.integrable _).integrableOn,
      hX.setIntegral_eq (dyadicGridPt_mono s t hst m (Nat.le_succ _)) hB, sub_self]

/-- For an a.s. continuous real martingale `W` and an adapted gauge `H`, stopping `W` at
`dyadicHittingTime` preserves integrability at every level-`n` dyadic grid point and yields
zero set-integral of each stopped dyadic increment over `ℱ (dyadicGridPt s t hst n k)`. -/
theorem integrable_and_setIntegral_stopped_dyadicHittingTime {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {W : Set.Icc (0 : ℝ) T → Ω → ℝ} (hW : Martingale W ℱ P)
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ W u ω))
    {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t)
    {H : Set.Icc (0 : ℝ) T → Ω → ℝ} (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u))
    (R : ℝ) (n : ℕ) :
    (∀ k ≤ 2 ^ n, Integrable
      (fun ω ↦ W (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω) P) ∧
    (∀ k < 2 ^ n, ∀ A, MeasurableSet[ℱ (dyadicGridPt s t hst n k)] A →
      ∫ ω in A, (W (dyadicGridPt s t hst n (k + 1) ⊓ dyadicHittingTime s t hst H R ω) ω -
        W (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω) ∂P = 0) := by
  let _ := mΩ
  have hpt : ∀ j d, dyadicGridPt s t hst (d + n) (j * 2 ^ d) = dyadicGridPt s t hst n j :=
    fun j d ↦ by
      have := dyadicGridPt_refine_pow s t hst (Nat.le_add_left n d) j
      rwa [Nat.add_sub_cancel] at this
  have hlevel_int : ∀ j d, Integrable
      (fun ω ↦ W (dyadicGridPt s t hst n j ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω) P :=
    fun j d ↦ by
      have hsub := (integrable_and_setIntegral_stopped_level_sub hW s t hst hH_meas R (d + n)
        (Nat.zero_le (j * 2 ^ d))).1
      refine (hsub.add (hW.integrable s)).congr (.of_forall fun ω ↦ ?_)
      have hmin0 : dyadicGridPt s t hst (d + n) 0 ⊓ dyadicLevelTime s t hst H R (d + n) ω = s :=
        by rw [dyadicGridPt_zero]; exact inf_eq_left.mpr (dyadicGridPt_ge_left _ _ _ _ _)
      simp only [Pi.add_apply, hpt, hmin0, sub_add_cancel]
  have hUI_and_L1 : ∀ k ≤ 2 ^ n,
      Integrable
        (fun ω ↦ W (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω) P ∧
      Tendsto (fun d : ℕ ↦ eLpNorm
        (fun ω ↦ W (dyadicGridPt s t hst n k ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω -
          W (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω) 1 P)
        atTop (𝓝 0) := by
    intro k hk
    let f : ℕ → Ω → ℝ := fun d ω ↦
      W (dyadicGridPt s t hst n k ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω
    let g : Ω → ℝ := fun ω ↦
      W (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω
    let σ : (d : ℕ) → Ω → WithTop ℕ := fun d ω ↦
      min (dyadicLevelHit s t hst H R (d + n) ω : WithTop ℕ) ((k * 2 ^ d : ℕ) : WithTop ℕ)
    have hσ : ∀ d, IsStoppingTime (dyadicFiltration ℱ s t hst (d + n)) (σ d) := fun d ↦
      (isStoppingTime_dyadicLevelHit s t hst hH_meas R (d + n)).min_const (k * 2 ^ d)
    have hσ_le : ∀ d ω, σ d ω ≤ ((2 ^ (d + n) : ℕ) : WithTop ℕ) := fun d ω ↦
      le_trans (min_le_right _ _) (by exact_mod_cast (by
        rw [pow_add, mul_comm (2 ^ d)]; exact Nat.mul_le_mul_right _ hk))
    have hf_ae_cond : ∀ d, f d =ᵐ[P] P[W t | (hσ d).measurableSpace] := fun d ↦ by
      have hstop :=
        (martingale_dyadic_comp hW s t hst (d + n)).stoppedValue_ae_eq_condExp_of_le_const
          (n := 2 ^ (d + n)) (hσ d) (hσ_le d)
      have heq_f : stoppedValue (fun j ω ↦ W (dyadicGridPt s t hst (d + n) j) ω) (σ d) =
          f d := by
        ext ω; simp only [stoppedValue, σ, f]
        have hcoe : (min (dyadicLevelHit s t hst H R (d + n) ω : WithTop ℕ)
            ((k * 2 ^ d : ℕ) : WithTop ℕ)) =
            ((min (dyadicLevelHit s t hst H R (d + n) ω) (k * 2 ^ d) : ℕ) : WithTop ℕ) :=
          (WithTop.coe_min _ _).symm
        rw [hcoe]
        change W (dyadicGridPt s t hst (d + n)
          (min (dyadicLevelHit s t hst H R (d + n) ω) (k * 2 ^ d))) ω = _
        congr 1
        rcases le_total (dyadicLevelHit s t hst H R (d + n) ω) (k * 2 ^ d) with hle | hle
        · rw [min_eq_left hle,
            inf_eq_right.mpr (by rw [← hpt]; exact dyadicGridPt_mono _ _ _ _ hle)]; rfl
        · rw [min_eq_right hle, hpt,
            inf_eq_left.mpr (by rw [← hpt]; exact dyadicGridPt_mono _ _ _ _ hle)]
      have hW_top : (fun ω ↦ W (dyadicGridPt s t hst (d + n) (2 ^ (d + n))) ω) = W t := by
        ext ω; rw [dyadicGridPt_two_pow]
      rwa [heq_f, hW_top] at hstop
    have hUI : UniformIntegrable f 1 P :=
      ((hW.integrable t).uniformIntegrable_condExp
        (fun d ↦ (hσ d).measurableSpace_le)).ae_eq (fun d ↦ (hf_ae_cond d).symm)
    have hae : ∀ᵐ ω ∂P, Tendsto (fun d ↦ f d ω) atTop (𝓝 (g ω)) := by
      filter_upwards [hW_cont] with ω hω
      exact (hω.tendsto _).comp (tendsto_const_nhds.min
        ((tendsto_dyadicLevelTime s t hst H R ω).comp (tendsto_add_atTop_nat n)))
    have hg_int : Integrable g P := hUI.integrable_of_ae_tendsto hae
    exact ⟨hg_int, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      hUI.aestronglyMeasurable (memLp_one_iff_integrable.mpr hg_int) hUI.1 hae⟩
  refine ⟨fun k hk ↦ (hUI_and_L1 k hk).1, fun k hk A hA ↦ ?_⟩
  have htend_int : ∀ {j : ℕ} (hj : j ≤ 2 ^ n),
      Tendsto (fun d : ℕ ↦
        ∫ ω in A, W (dyadicGridPt s t hst n j ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω ∂P)
        atTop
        (𝓝 (∫ ω in A,
          W (dyadicGridPt s t hst n j ⊓ dyadicHittingTime s t hst H R ω) ω ∂P)) := by
    intro j hj
    have htoReal : Tendsto (fun d : ℕ ↦ (eLpNorm
        (fun ω ↦ W (dyadicGridPt s t hst n j ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω -
          W (dyadicGridPt s t hst n j ⊓ dyadicHittingTime s t hst H R ω) ω) 1 P).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hUI_and_L1 j hj).2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) htoReal
    have hsub_int : Integrable (fun ω ↦
        W (dyadicGridPt s t hst n j ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω -
        W (dyadicGridPt s t hst n j ⊓ dyadicHittingTime s t hst H R ω) ω) P :=
      (hlevel_int j d).sub (hUI_and_L1 j hj).1
    rw [← integral_sub (hlevel_int j d).integrableOn (hUI_and_L1 j hj).1.integrableOn]
    calc ‖∫ ω in A, _ ∂P‖ ≤ ∫ ω in A, ‖_‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖_‖ ∂P :=
          setIntegral_le_integral hsub_int.norm (.of_forall fun _ ↦ norm_nonneg _)
      _ = (eLpNorm _ 1 P).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
            integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
  rw [integral_sub (hUI_and_L1 (k + 1) (Nat.succ_le_of_lt hk)).1.integrableOn
    (hUI_and_L1 k hk.le).1.integrableOn]
  have hzero : ∀ d : ℕ,
      (∫ ω in A,
        W (dyadicGridPt s t hst n (k + 1) ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω ∂P) -
      (∫ ω in A,
        W (dyadicGridPt s t hst n k ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω ∂P) = 0 := by
    intro d
    have hA' : MeasurableSet[ℱ (dyadicGridPt s t hst (d + n) (k * 2 ^ (d + n - n)))] A := by
      rwa [dyadicGridPt_refine_pow s t hst (Nat.le_add_left n d) k]
    have hres := (integrable_and_setIntegral_stopped_level_sub hW s t hst hH_meas R (d + n)
      (Nat.mul_le_mul_right _ (Nat.le_succ k))).2 A hA'
    rw [dyadicGridPt_refine_pow s t hst (Nat.le_add_left n d) k,
      dyadicGridPt_refine_pow s t hst (Nat.le_add_left n d) (k + 1)] at hres
    rwa [← integral_sub (hlevel_int (k + 1) d).integrableOn (hlevel_int k d).integrableOn]
  exact tendsto_nhds_unique ((htend_int (Nat.succ_le_of_lt hk)).sub (htend_int hk.le))
    (by simp [hzero])

/-- For a bounded, a.s. continuous complex martingale `E` and any adapted gauge `H`, stopping `E`
at the dyadic hitting time `dyadicHittingTime s t hst H R` preserves martingale increment
orthogonality across every dyadic subinterval `[u_n(k), u_n(k + 1)]`. -/
theorem integral_stopped_martingale_sub_eq_zero
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {E : Set.Icc (0 : ℝ) T → Ω → ℂ} {C : ℝ}
    (hE_mart : Martingale E ℱ P) (hE_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ E u ω))
    (hE_bdd : ∀ u ω, ‖E u ω‖ ≤ C)
    {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t)
    {H : Set.Icc (0 : ℝ) T → Ω → ℝ} (hH_meas : ∀ u, StronglyMeasurable[ℱ u] (H u))
    (R : ℝ) {n k : ℕ}
    {G : Ω → ℂ} (hG_meas : StronglyMeasurable[ℱ (dyadicGridPt s t hst n k)] G)
    (hG_bdd : ∃ C_G, ∀ ω, ‖G ω‖ ≤ C_G) :
    ∫ ω, G ω *
      (E (dyadicGridPt s t hst n (k + 1) ⊓ dyadicHittingTime s t hst H R ω) ω -
       E (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω) ∂P = 0 := by
  let _ := mΩ
  obtain ⟨C_G, hC_G⟩ := hG_bdd
  let F : ℕ → Ω → ℂ := fun d ω ↦
    G ω * (E (dyadicGridPt s t hst n (k + 1) ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω -
      E (dyadicGridPt s t hst n k ⊓ dyadicLevelTime s t hst H R (d + n) ω) ω)
  have hF_zero : ∀ d : ℕ, ∫ ω, F d ω ∂P = 0 := fun d ↦ by
    have hres := integrable_and_setIntegral_stopped_level_sub hE_mart s t hst hH_meas R (d + n)
      (Nat.mul_le_mul_right (2 ^ (d + n - n)) (Nat.le_succ k))
    rw [dyadicGridPt_refine_pow s t hst (Nat.le_add_left n d) k,
      dyadicGridPt_refine_pow s t hst (Nat.le_add_left n d) (k + 1)] at hres
    exact integral_mul_diff_eq_zero_complex (ℱ.le _) hG_meas ⟨C_G, hC_G⟩ hres.1 hres.2
  have hF_meas : ∀ d : ℕ, AEStronglyMeasurable (F d) P := fun d ↦
    ((hG_meas.mono (ℱ.le _)).mul
      (((stronglyMeasurable_stopped_dyadicLevelTime hE_mart.1 s t hst hH_meas R n d
          (k + 1)).mono (ℱ.le _)).sub
        ((stronglyMeasurable_stopped_dyadicLevelTime hE_mart.1 s t hst hH_meas R n d k).mono
          (ℱ.le _)))).aestronglyMeasurable
  have hbound : ∀ d : ℕ, ∀ᵐ ω ∂P, ‖F d ω‖ ≤ max C_G 0 * (2 * max C 0) := fun d ↦
    .of_forall fun ω ↦ by
      rw [norm_mul]
      refine mul_le_mul (le_trans (hC_G ω) (le_max_left _ _)) ?_
        (norm_nonneg _) (le_max_right _ _)
      let u₁ := dyadicGridPt s t hst n (k + 1) ⊓ dyadicLevelTime s t hst H R (d + n) ω
      let u₂ := dyadicGridPt s t hst n k ⊓ dyadicLevelTime s t hst H R (d + n) ω
      linarith [norm_sub_le (E u₁ ω) (E u₂ ω), le_trans (hE_bdd u₁ ω) (le_max_left C 0),
        le_trans (hE_bdd u₂ ω) (le_max_left C 0)]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun d ↦ F d ω) atTop
      (𝓝 (G ω * (E (dyadicGridPt s t hst n (k + 1) ⊓ dyadicHittingTime s t hst H R ω) ω -
        E (dyadicGridPt s t hst n k ⊓ dyadicHittingTime s t hst H R ω) ω))) := by
    filter_upwards [hE_cont] with ω hω
    have ht := (tendsto_dyadicLevelTime s t hst H R ω).comp (tendsto_add_atTop_nat n)
    exact tendsto_const_nhds.mul
      (((hω.tendsto _).comp (tendsto_const_nhds.min ht)).sub
        ((hω.tendsto _).comp (tendsto_const_nhds.min ht)))
  exact tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun _ ↦ max C_G 0 * (2 * max C 0))
      hF_meas (integrable_const _) hbound hlim) (by simp [hF_zero])

end DiscreteStopping

end PaperLib.ProbabilityTheory
