module

public import PaperLib.Analysis.Fourier.RaisedCosine.Pulse
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Deterministic-Epoch Raised-Cosine Pulse Trains

This module develops the $\ell^2(\mathbb{Z})$, $\ell^1(\mathbb{Z})$, and deterministic-epoch
$L^2(P)$ cyclostationary theory of linear pulse-amplitude modulated (PAM) waveforms
`∑ k, I k ω * raisedCosinePulse Ts β (t - k * Ts - θ)` driven by uncorrelated mean-zero
unit-variance real symbol sequences `{I_k}_{k ∈ ℤ}`.

## Main declarations

* `PaperLib.Fourier.summable_raisedCosinePulse_sq`,
  `PaperLib.Fourier.tsum_raisedCosinePulse_sq_le`,
  `PaperLib.Fourier.summable_raisedCosinePulse_abs`: uniform $\ell^2(\mathbb{Z})$ summability and
  bound for shifted raised-cosine pulses (`0 ≤ β ≤ 1`), plus $\ell^1(\mathbb{Z})$ summability for
  `0 < β`.
* `PaperLib.Fourier.raisedCosinePulseTrainPartial`,
  `PaperLib.Fourier.raisedCosinePulseTrainPartial_def`,
  `PaperLib.Fourier.raisedCosinePulseTrainPartial_apply`,
  `PaperLib.Fourier.raisedCosinePulseTrainPartial_zero`,
  `PaperLib.Fourier.memLp_raisedCosinePulseTrainPartial`: symmetric finite partial sums and
  $L^2(P)$ membership.
* `PaperLib.Fourier.raisedCosinePulseTrainLp`, `PaperLib.Fourier.raisedCosinePulseTrainLp_def`,
  `PaperLib.Fourier.raisedCosinePulseTrain`, `PaperLib.Fourier.raisedCosinePulseTrain_def`,
  `PaperLib.Fourier.memLp_raisedCosinePulseTrain`,
  `PaperLib.Fourier.tendsto_raisedCosinePulseTrainPartial_lp`: $L^2(P)$ limit of the
  deterministic-epoch pulse train and mean-square convergence of symmetric partial sums.
* `PaperLib.Fourier.integral_raisedCosinePulseTrain_eq_zero`,
  `PaperLib.Fourier.integral_raisedCosinePulseTrain_mul`,
  `PaperLib.Fourier.integral_raisedCosinePulseTrain_sq`,
  `PaperLib.Fourier.integral_raisedCosinePulseTrain_mul_periodic`,
  `PaperLib.Fourier.integral_raisedCosinePulseTrain_sq_clock`,
  `PaperLib.Fourier.integral_raisedCosinePulseTrain_sq_beta_one_midpoint`,
  `PaperLib.Fourier.raisedCosinePulseTrain_ae_eq_tsum`: zero expectation, two-time cyclostationary
  autocorrelation, $T_s$-periodicity, symbol-clock normalization, $\beta = 1$ non-constancy
  witness, and almost-everywhere agreement with the pointwise series when `0 < β ≤ 1`.

## References

* Loukas Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI: `10.1007/978-1-4939-1194-3`.
* Vladimir I. Bogachev, *Measure Theory*, Springer, 2007,
  DOI: `10.1007/978-3-540-34514-5`.
* W. A. Gardner and L. E. Franks, *Characterization of cyclostationary random signal processes*,
  IEEE Transactions on Information Theory 21(1), 4–14 (1975),
  DOI: `10.1109/tit.1975.1055338`.
* William A. Gardner, *The spectral correlation theory of cyclostationary time-series*,
  Signal Processing 11(1), 13–36 (1986), DOI: `10.1016/0165-1684(86)90092-7`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Real

namespace PaperLib.Fourier

/-! ### 1. Uniform $\ell^2(\mathbb{Z})$ and $\ell^1(\mathbb{Z})$ Pulse-Shift Bounds -/

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have hnat : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) 1).mpr hnat

private lemma tsum_one_div_nat_add_one_sq_le :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ k _ =>
      have hk : ∀ n ∈ Finset.range (k + 1),
          1 / ((n : ℝ) + 1) ^ 2 ≤
            if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        intro n _
        cases n with
        | zero => norm_num
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.cast_add, Nat.cast_one]
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
          rw [div_sub_div _ _ hm1.ne' hm2.ne', one_mul, mul_one,
            div_le_div_iff₀ (sq_pos_of_pos hm2) (mul_pos hm1 hm2)]
          nlinarith
      calc
        ∑ n ∈ Finset.range (k + 1), 1 / ((n : ℝ) + 1) ^ 2
          ≤ ∑ n ∈ Finset.range (k + 1),
              (if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
            Finset.sum_le_sum hk
        _ = 1 + ∑ n ∈ Finset.range k,
              (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
            rw [Finset.sum_range_succ']
            simp [add_comm]
        _ = 1 + (1 / ((0 : ℕ) + 1 : ℝ) - 1 / ((k : ℝ) + 1)) := by
            congr 1
            have htel := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) k
            simpa [Nat.cast_add, Nat.cast_one] using htel
        _ ≤ 2 := by
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            linarith [div_pos zero_lt_one hkpos]
  refine summable_one_div_nat_add_one_sq.tsum_le_of_sum_le fun s ↦ ?_
  calc
    ∑ n ∈ s, 1 / ((n : ℝ) + 1) ^ 2
      ≤ ∑ n ∈ Finset.range (s.sup id + 1), 1 / ((n : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)))
          (fun _ _ _ ↦ by positivity)
    _ ≤ 2 := hrange (s.sup id + 1)

private lemma pulse_shift_dist_ge (Ts t θ : ℝ) {j : ℤ}
    (hj : 2 ≤ Int.natAbs j) :
    ((Int.natAbs j - 2 : ℕ) : ℝ) + 1 ≤
      |((t - θ) / Ts - (Int.floor ((t - θ) / Ts) : ℝ)) - (j : ℝ)| := by
  set m : ℤ := Int.floor ((t - θ) / Ts)
  set r : ℝ := (t - θ) / Ts - (m : ℝ)
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
  have hr₁ : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hnat_abs : (Int.natAbs j : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hn_cast : ((Int.natAbs j - 2 : ℕ) : ℝ) + 1 = |(j : ℝ)| - 1 := by
    rw [Nat.cast_sub hj, hnat_abs]
    norm_num
    ring
  rw [hn_cast]
  rcases le_or_gt 0 j with hj0 | hj0
  · have hj_ge : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ j)
    have hj_pos : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
    rw [abs_of_nonneg hj_pos, abs_of_neg (by linarith)]
    linarith
  · have hj_le : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
    have hj_neg : (j : ℝ) < 0 := by exact_mod_cast hj0
    rw [abs_of_neg hj_neg, abs_of_pos (by linarith)]
    linarith

private lemma pulse_shift_sq_le_of_two_le {Ts β : ℝ}
    (hTs : 0 < Ts) (t θ : ℝ) {j : ℤ}
    (hj : 2 ≤ Int.natAbs j) :
    raisedCosinePulse Ts β (t - ((j + Int.floor ((t - θ) / Ts) : ℤ) : ℝ) * Ts - θ) ^ 2 ≤
      (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) := by
  set m : ℤ := Int.floor ((t - θ) / Ts)
  set r : ℝ := (t - θ) / Ts - (m : ℝ)
  have harg : t - ((j + m : ℤ) : ℝ) * Ts - θ = (r - (j : ℝ)) * Ts := by
    dsimp [r]
    push_cast
    field_simp [hTs.ne']
    ring
  have hdist_ge := pulse_shift_dist_ge Ts t θ hj
  have hdist_pos : 0 < |r - (j : ℝ)| := lt_of_lt_of_le (by positivity) hdist_ge
  have harg_ne : t - ((j + m : ℤ) : ℝ) * Ts - θ ≠ 0 := by
    rw [harg]
    exact mul_ne_zero (abs_pos.mp hdist_pos) hTs.ne'
  have habs_arg : |t - ((j + m : ℤ) : ℝ) * Ts - θ| = |r - (j : ℝ)| * Ts := by
    rw [harg, abs_mul, abs_of_pos hTs]
  have hle : |raisedCosinePulse Ts β (t - ((j + m : ℤ) : ℝ) * Ts - θ)| ≤
      1 / (2 * (((Int.natAbs j - 2 : ℕ) : ℝ) + 1)) := by
    have h1 := abs_raisedCosinePulse_le_div (β := β) hTs harg_ne
    rw [habs_arg] at h1
    have h2 : Ts / (2 * (|r - (j : ℝ)| * Ts)) = 1 / (2 * |r - (j : ℝ)|) := by
      field_simp [hTs.ne', hdist_pos.ne']
    rw [h2] at h1
    refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    linarith
  calc
    raisedCosinePulse Ts β (t - ((j + m : ℤ) : ℝ) * Ts - θ) ^ 2
      = |raisedCosinePulse Ts β (t - ((j + m : ℤ) : ℝ) * Ts - θ)| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / (2 * (((Int.natAbs j - 2 : ℕ) : ℝ) + 1))) ^ 2 := by gcongr
    _ = (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) := by
        have hpos : (0 : ℝ) < ((Int.natAbs j - 2 : ℕ) : ℝ) + 1 := by positivity
        field_simp [hpos.ne']
        ring

/-- Uniform $\ell^2(\mathbb{Z})$ summability of shifted raised-cosine pulses for `0 < Ts`. -/
theorem summable_raisedCosinePulse_sq {Ts β : ℝ}
    (hTs : 0 < Ts) (t θ : ℝ) :
    Summable (fun k : ℤ ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ^ 2) := by
  set m : ℤ := Int.floor ((t - θ) / Ts)
  rw [← (Equiv.addRight m).summable_iff]
  have hnat : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)) :=
    summable_one_div_nat_add_one_sq.mul_left (1 / 4)
  have hpos : Summable (fun n : ℕ ↦
      raisedCosinePulse Ts β (t - (((n : ℤ) + m : ℤ) : ℝ) * Ts - θ) ^ 2) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hnat
    have hj : 2 ≤ Int.natAbs ((n + 2 : ℕ) : ℤ) := by
      rw [Int.natAbs_natCast]; omega
    have hle := pulse_shift_sq_le_of_two_le (β := β) hTs t θ hj
    have hsub : Int.natAbs ((n + 2 : ℕ) : ℤ) - 2 = n := by
      rw [Int.natAbs_natCast]; omega
    rw [hsub] at hle
    simpa only [Nat.cast_add, Nat.cast_ofNat, Int.cast_add, Int.cast_natCast] using hle
  have hneg : Summable (fun n : ℕ ↦
      raisedCosinePulse Ts β (t - ((-(n : ℤ) + m : ℤ) : ℝ) * Ts - θ) ^ 2) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hnat
    have hj : 2 ≤ Int.natAbs (-((n + 2 : ℕ) : ℤ)) := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
    have hle := pulse_shift_sq_le_of_two_le (β := β) hTs t θ hj
    have hsub : Int.natAbs (-((n + 2 : ℕ) : ℤ)) - 2 = n := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
    rw [hsub] at hle
    simpa only [Nat.cast_add, Nat.cast_ofNat, Int.cast_add, Int.cast_neg, Int.cast_natCast]
      using hle
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma sum_tail_sq_bound (sf_sub : Finset ℤ)
    (hinj : Set.InjOn (fun j : ℤ ↦ Int.natAbs j - 2) sf_sub) :
    ∑ j ∈ sf_sub, (1 / 4 : ℝ) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) ≤ 1 / 2 := by
  let N : ℕ := sf_sub.sup (fun j ↦ Int.natAbs j - 2) + 1
  have hmap := Finset.sum_image (f := fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / (((n : ℝ) + 1) ^ 2)))
    (g := fun j : ℤ ↦ Int.natAbs j - 2) hinj
  rw [← hmap]
  have hsub : sf_sub.image (fun j : ℤ ↦ Int.natAbs j - 2) ⊆ Finset.range N := by
    intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup
      (f := fun j ↦ Int.natAbs j - 2) hj))
  have hle_sum : ∑ n ∈ sf_sub.image (fun j : ℤ ↦ Int.natAbs j - 2),
        (1 / 4 : ℝ) * (1 / (((n : ℝ) + 1) ^ 2)) ≤
      ∑ n ∈ Finset.range N, (1 / 4 : ℝ) * (1 / (((n : ℝ) + 1) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  have hle_tsum : ∑ n ∈ Finset.range N, (1 / 4 : ℝ) * (1 / (((n : ℝ) + 1) ^ 2)) ≤
      (1 / 4) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (summable_one_div_nat_add_one_sq.sum_le_tsum
      (Finset.range N) (fun _ _ ↦ by positivity)) (by positivity)
  linarith [tsum_one_div_nat_add_one_sq_le]

/-- Uniform bound on the $\ell^2(\mathbb{Z})$ sum of shifted raised-cosine pulses for `0 < Ts`. -/
theorem tsum_raisedCosinePulse_sq_le {Ts β : ℝ}
    (hTs : 0 < Ts) (t θ : ℝ) :
    ∑' k : ℤ, raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ^ 2 ≤ 3 * (π / 2) ^ 2 + 1 := by
  set m : ℤ := Int.floor ((t - θ) / Ts)
  have hsum := summable_raisedCosinePulse_sq (β := β) hTs t θ
  have hrew : ∑' k : ℤ, raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ^ 2 =
      ∑' j : ℤ, raisedCosinePulse Ts β (t - ((j + m : ℤ) : ℝ) * Ts - θ) ^ 2 :=
    ((Equiv.addRight m).tsum_eq _).symm
  rw [hrew]
  refine (hsum.comp_injective (Equiv.addRight m).injective).tsum_le_of_sum_le fun s ↦ ?_
  have h1 : ∀ j ∈ s, raisedCosinePulse Ts β (t - ((j + m : ℤ) : ℝ) * Ts - θ) ^ 2 ≤
      if Int.natAbs j ≤ 1 then (π / 2) ^ 2
      else (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) := by
    intro j _
    by_cases hj : Int.natAbs j ≤ 1
    · rw [ite_eq_left hj, ← sq_abs]
      have hb := abs_raisedCosinePulse_le Ts β (t - ((j + m : ℤ) : ℝ) * Ts - θ)
      gcongr
    · rw [ite_eq_right hj]
      exact pulse_shift_sq_le_of_two_le hTs t θ (by omega)
  have hfilt : s.filter (fun j : ℤ ↦ ¬ Int.natAbs j ≤ 1) =
      s.filter (fun j : ℤ ↦ 2 ≤ Int.natAbs j) := by
    ext j
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hdecomp : ∑ j ∈ s,
      (if Int.natAbs j ≤ 1 then (π / 2) ^ 2
        else (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2))) =
      (∑ j ∈ s.filter (fun j : ℤ ↦ Int.natAbs j ≤ 1), (π / 2) ^ 2) +
        (∑ j ∈ s.filter (fun j : ℤ ↦ 2 ≤ Int.natAbs j),
          (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2))) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j : ℤ ↦ Int.natAbs j ≤ 1), hfilt]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact ite_eq_left (Finset.mem_filter.mp hj).2
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact ite_eq_right (by have := (Finset.mem_filter.mp hj).2; omega)
  have hsmall_le : ∑ j ∈ s.filter (fun j : ℤ ↦ Int.natAbs j ≤ 1), (π / 2) ^ 2 ≤
      3 * (π / 2) ^ 2 := by
    calc
      ∑ j ∈ s.filter (fun j : ℤ ↦ Int.natAbs j ≤ 1), (π / 2) ^ 2
        ≤ ∑ _j ∈ ({-1, 0, 1} : Finset ℤ), (π / 2) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
          have hle := (Finset.mem_filter.mp hj).2
          have hcases : j = -1 ∨ j = 0 ∨ j = 1 := by omega
          simp [hcases]
      _ = 3 * (π / 2) ^ 2 := by norm_num
  have htail : ∑ j ∈ s.filter (fun j : ℤ ↦ 2 ≤ Int.natAbs j),
      (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) ≤ 1 := by
    let sf := s.filter (fun j : ℤ ↦ 2 ≤ Int.natAbs j)
    let sp := sf.filter (fun j : ℤ ↦ 0 ≤ j)
    let sn := sf.filter (fun j : ℤ ↦ j < 0)
    have hsn_eq : sf.filter (fun j : ℤ ↦ ¬ 0 ≤ j) = sn := by
      ext j
      simp only [Finset.mem_filter, sn, not_le]
    have hpart : ∑ j ∈ sf, (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) =
        (∑ j ∈ sp, (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2))) +
          (∑ j ∈ sn, (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2))) := by
      rw [← Finset.sum_filter_add_sum_filter_not sf (fun j : ℤ ↦ 0 ≤ j), hsn_eq]
    have hsp_le : ∑ j ∈ sp, (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) ≤ 1 / 2 :=
      sum_tail_sq_bound sp fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, sp, sf] at ha hb
        dsimp only at hab
        have ha_eq : (a.natAbs : ℤ) = a := Int.ofNat_natAbs_of_nonneg ha.2
        have hb_eq : (b.natAbs : ℤ) = b := Int.ofNat_natAbs_of_nonneg hb.2
        omega
    have hsn_le : ∑ j ∈ sn, (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2)) ≤ 1 / 2 :=
      sum_tail_sq_bound sn fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, sn, sf] at ha hb
        dsimp only at hab
        have ha_eq : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha.2.le
        have hb_eq : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hb.2.le
        omega
    linarith
  calc
    ∑ j ∈ s, raisedCosinePulse Ts β (t - ((j + m : ℤ) : ℝ) * Ts - θ) ^ 2
      ≤ ∑ j ∈ s, (if Int.natAbs j ≤ 1 then (π / 2) ^ 2
          else (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2))) :=
        Finset.sum_le_sum h1
    _ = (∑ j ∈ s.filter (fun j : ℤ ↦ Int.natAbs j ≤ 1), (π / 2) ^ 2) +
          (∑ j ∈ s.filter (fun j : ℤ ↦ 2 ≤ Int.natAbs j),
            (1 / 4) * (1 / ((((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 2))) := hdecomp
    _ ≤ 3 * (π / 2) ^ 2 + 1 := by linarith

private lemma pulse_shift_abs_le_of_cubed {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ : 0 < β) (t θ : ℝ)
    {j : ℤ} (hj : Nat.ceil (1 / β) + 2 ≤ Int.natAbs j) :
    |raisedCosinePulse Ts β (t - ((j + Int.floor ((t - θ) / Ts) : ℤ) : ℝ) * Ts - θ)| ≤
      (1 / (3 * π * β ^ 2)) * (1 / (((Int.natAbs j - 2 : ℕ) : ℝ) + 1) ^ 3) := by
  set m : ℤ := Int.floor ((t - θ) / Ts)
  set r : ℝ := (t - θ) / Ts - (m : ℝ)
  have harg : t - ((j + m : ℤ) : ℝ) * Ts - θ = (r - (j : ℝ)) * Ts := by
    dsimp [r]
    push_cast
    field_simp [hTs.ne']
    ring
  have hj2 : 2 ≤ Int.natAbs j := le_trans (by omega) hj
  have hdist_ge := pulse_shift_dist_ge Ts t θ hj2
  have hnat_abs : (Int.natAbs j : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hn_cast : ((Int.natAbs j - 2 : ℕ) : ℝ) + 1 = (Int.natAbs j : ℝ) - 1 := by
    rw [Nat.cast_sub hj2]
    norm_num
    ring
  have hceil : 1 / β ≤ (Int.natAbs j : ℝ) - 2 := by
    have h' : Nat.ceil (1 / β) ≤ Int.natAbs j - 2 := by omega
    have h1 : (Nat.ceil (1 / β) : ℝ) ≤ ((Int.natAbs j - 2 : ℕ) : ℝ) := by exact_mod_cast h'
    rw [Nat.cast_sub hj2] at h1
    push_cast at h1
    exact (Nat.le_ceil (1 / β)).trans h1
  have hinv_le : 1 / β ≤ |r - (j : ℝ)| := by linarith [hnat_abs]
  have hge_tsb : Ts / β ≤ |t - ((j + m : ℤ) : ℝ) * Ts - θ| := by
    rw [harg, abs_mul, abs_of_pos hTs, div_eq_mul_one_div, mul_comm Ts (1 / β)]
    exact mul_le_mul_of_nonneg_right hinv_le hTs.le
  have hcubed := abs_raisedCosinePulse_le_cubed hTs hβ hge_tsb
  have habs_arg : |t - ((j + m : ℤ) : ℝ) * Ts - θ| = |r - (j : ℝ)| * Ts := by
    rw [harg, abs_mul, abs_of_pos hTs]
  rw [habs_arg] at hcubed
  have hpow : Ts ^ 3 / (3 * π * β ^ 2 * (|r - (j : ℝ)| * Ts) ^ 3) =
      (1 / (3 * π * β ^ 2)) * (1 / |r - (j : ℝ)| ^ 3) := by
    have hpos : 0 < |r - (j : ℝ)| := lt_of_lt_of_le (by positivity) hdist_ge
    field_simp [hTs.ne', Real.pi_ne_zero, hβ.ne', hpos.ne']
  rw [hpow] at hcubed
  refine hcubed.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- Uniform $\ell^1(\mathbb{Z})$ absolute summability of shifted raised-cosine pulses when `0 < Ts`
and `0 < β`. -/
theorem summable_raisedCosinePulse_abs {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ : 0 < β) (t θ : ℝ) :
    Summable (fun k : ℤ ↦ |raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)|) := by
  set m : ℤ := Int.floor ((t - θ) / Ts)
  set K : ℕ := Nat.ceil (1 / β) + 2
  rw [← (Equiv.addRight m).summable_iff]
  have hnat_cubed : Summable (fun n : ℕ ↦ (1 / (3 * π * β ^ 2)) * (1 / ((n : ℝ) + 1) ^ 3)) := by
    have h0 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 3)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 3)) 1).mpr h0
    exact h1.mul_left (1 / (3 * π * β ^ 2))
  have hpos : Summable (fun n : ℕ ↦
      |raisedCosinePulse Ts β (t - (((n : ℤ) + m : ℤ) : ℝ) * Ts - θ)|) := by
    have h1 := (summable_nat_add_iff (K - 2)).mpr hnat_cubed
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h1
    have hj : K ≤ Int.natAbs ((n + K : ℕ) : ℤ) := by
      rw [Int.natAbs_natCast]; omega
    have hle := pulse_shift_abs_le_of_cubed hTs hβ t θ hj
    have hsub : Int.natAbs ((n + K : ℕ) : ℤ) - 2 = n + (K - 2) := by
      rw [Int.natAbs_natCast]; omega
    rw [hsub] at hle
    simpa only [Nat.cast_add, Int.cast_add, Int.cast_natCast] using hle
  have hneg : Summable (fun n : ℕ ↦
      |raisedCosinePulse Ts β (t - ((-(n : ℤ) + m : ℤ) : ℝ) * Ts - θ)|) := by
    have h1 := (summable_nat_add_iff (K - 2)).mpr hnat_cubed
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h1
    have hj : K ≤ Int.natAbs (-((n + K : ℕ) : ℤ)) := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
    have hle := pulse_shift_abs_le_of_cubed hTs hβ t θ hj
    have hsub : Int.natAbs (-((n + K : ℕ) : ℤ)) - 2 = n + (K - 2) := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
    rw [hsub] at hle
    simpa only [Nat.cast_add, Int.cast_add, Int.cast_neg, Int.cast_natCast] using hle
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

/-! ### 2. Orthogonal-Series and Deterministic-Epoch Pulse Train -/

private lemma tendsto_sum_Icc_of_summable {H : Type*}
    [NormedAddCommGroup H] {f : ℤ → H} (hf : Summable f) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k)
      Filter.atTop (nhds (∑' k : ℤ, f k)) := by
  refine hf.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, ?_⟩)
  intro N hN k hk
  have hle : (k.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr (le_trans (Finset.le_sup hk) hN)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma inner_tsum_tsum_of_pairwise {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
    {f g : ι → H} (hf : Summable f) (hg : Summable g)
    (horth : ∀ ⦃j k : ι⦄, j ≠ k → ⟪f j, g k⟫_ℝ = 0) :
    ⟪∑' j : ι, f j, ∑' k : ι, g k⟫_ℝ = ∑' k : ι, ⟪f k, g k⟫_ℝ := by
  have h1 : HasSum (fun j : ι ↦ ⟪f j, ∑' k : ι, g k⟫_ℝ) ⟪∑' j : ι, f j, ∑' k : ι, g k⟫_ℝ := by
    simpa only [innerSLFlip_apply_apply] using (innerSLFlip ℝ (∑' k : ι, g k)).hasSum hf.hasSum
  have h2 : ∀ j : ι, HasSum (fun k : ι ↦ ⟪f j, g k⟫_ℝ) ⟪f j, ∑' k : ι, g k⟫_ℝ := fun j ↦ by
    simpa only [innerSL_apply_apply] using (innerSL ℝ (f j)).hasSum hg.hasSum
  have hdiag : ∀ j : ι, ⟪f j, ∑' k : ι, g k⟫_ℝ = ⟪f j, g j⟫_ℝ := by
    intro j
    rw [← (h2 j).tsum_eq, tsum_eq_single j]
    intro k hkj
    exact horth hkj.symm
  simp_rw [hdiag] at h1
  exact h1.tsum_eq.symm

/-- Symmetric partial sum `∑_{k = -N}^N I_k ω * raisedCosinePulse Ts β (t - k * Ts - θ)` of a
linearly modulated raised-cosine pulse train. -/
def raisedCosinePulseTrainPartial {Ω : Type*} (Ts β : ℝ) (I : ℤ → Ω → ℝ)
    (N : ℕ) (t θ : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    I k ω * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)

/-- Definitional formula for `PaperLib.Fourier.raisedCosinePulseTrainPartial`. -/
theorem raisedCosinePulseTrainPartial_def {Ω : Type*} (Ts β : ℝ) (I : ℤ → Ω → ℝ) :
    raisedCosinePulseTrainPartial Ts β I =
      fun (N : ℕ) (t θ : ℝ) (ω : Ω) ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        I k ω * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Fourier.raisedCosinePulseTrainPartial`. -/
theorem raisedCosinePulseTrainPartial_apply {Ω : Type*} (Ts β : ℝ) (I : ℤ → Ω → ℝ)
    (N : ℕ) (t θ : ℝ) (ω : Ω) :
    raisedCosinePulseTrainPartial Ts β I N t θ ω =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        I k ω * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) := by
  rfl

/-- At `N = 0`, `PaperLib.Fourier.raisedCosinePulseTrainPartial` reduces to the `k = 0` term. -/
@[simp]
theorem raisedCosinePulseTrainPartial_zero {Ω : Type*} (Ts β : ℝ) (I : ℤ → Ω → ℝ)
    (t θ : ℝ) (ω : Ω) :
    raisedCosinePulseTrainPartial Ts β I 0 t θ ω =
      I 0 ω * raisedCosinePulse Ts β (t - θ) := by
  simp only [raisedCosinePulseTrainPartial_apply, Nat.cast_zero, neg_zero, Finset.Icc_self,
    Finset.sum_singleton, Int.cast_zero, zero_mul, sub_zero]

/-- Every symmetric partial sum `PaperLib.Fourier.raisedCosinePulseTrainPartial` belongs to `L²(P)`
whenever each symbol `I k` belongs to `L²(P)`. -/
theorem memLp_raisedCosinePulseTrainPartial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Ts β : ℝ) {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (N : ℕ) (t θ : ℝ) :
    MemLp (raisedCosinePulseTrainPartial Ts β I N t θ) 2 P := by
  have heq : raisedCosinePulseTrainPartial Ts β I N t θ =
      fun ω ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • I k ω := by
    ext ω
    simp [raisedCosinePulseTrainPartial_apply, smul_eq_mul, mul_comm]
  rw [heq]
  exact memLp_finsetSum _ fun k _ ↦ ((hImem k).const_smul
    (raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)))

/-- $L^2(P)$ class of the deterministic-epoch raised-cosine pulse train at time `t` and epoch
`θ`, defined unconditionally via `tsum` in `Lp ℝ 2 P`. -/
def raisedCosinePulseTrainLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t θ : ℝ) : Lp ℝ 2 P :=
  ∑' k : ℤ, raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k)

/-- Definitional formula for `PaperLib.Fourier.raisedCosinePulseTrainLp`. -/
theorem raisedCosinePulseTrainLp_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t θ : ℝ) :
    raisedCosinePulseTrainLp P Ts β I hImem t θ =
      ∑' k : ℤ, raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k) := by
  rfl

/-- Measurable representative `Ω → ℝ` of `PaperLib.Fourier.raisedCosinePulseTrainLp`. -/
def raisedCosinePulseTrain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t θ : ℝ) : Ω → ℝ :=
  ⇑(raisedCosinePulseTrainLp P Ts β I hImem t θ)

/-- Definitional formula for `PaperLib.Fourier.raisedCosinePulseTrain`. -/
theorem raisedCosinePulseTrain_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t θ : ℝ) :
    raisedCosinePulseTrain P Ts β I hImem t θ =
      ⇑(raisedCosinePulseTrainLp P Ts β I hImem t θ) := by
  rfl

/-- Every evaluation of `PaperLib.Fourier.raisedCosinePulseTrain` belongs to `L²(P)`. -/
theorem memLp_raisedCosinePulseTrain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t θ : ℝ) :
    MemLp (raisedCosinePulseTrain P Ts β I hImem t θ) 2 P :=
  Lp.memLp (raisedCosinePulseTrainLp P Ts β I hImem t θ)

private lemma inner_toLp_symm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (j k : ℤ) :
    ⟪(hImem j).toLp (I j), (hImem k).toLp (I k)⟫_ℝ = ∫ ω, I j ω * I k ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hImem j).coeFn_toLp, (hImem k).coeFn_toLp] with ω hj hk
  rw [hj, hk, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma summable_pulseTermLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (t θ : ℝ) :
    Summable (fun k : ℤ ↦
      raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k)) := by
  let f : ℤ → Lp ℝ 2 P := fun k ↦
    raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k)
  have horth : Pairwise fun j k ↦ ⟪f j, f k⟫_ℝ = 0 := by
    intro j k hjk
    dsimp [f]
    rw [inner_smul_left, inner_smul_right, inner_toLp_symm_eq, hIorth j k, ite_eq_right hjk]
    ring
  have hsq : Summable fun k : ℤ ↦ ‖f k‖ ^ 2 := by
    have hnorm_sq : ∀ k : ℤ,
        ‖f k‖ ^ 2 = raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ^ 2 := by
      intro k
      dsimp [f]
      rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, inner_toLp_symm_eq,
        hIorth k k, ite_eq_left rfl, conj_trivial]
      ring
    simp_rw [hnorm_sq]
    exact summable_raisedCosinePulse_sq hTs t θ
  exact ((TauCeti.orthogonalFamily_span_singleton_iff.mpr horth).summable_iff_norm_sq_summable
    fun k ↦ ⟨f k, Submodule.mem_span_singleton_self _⟩).mpr hsq

private lemma toLp_raisedCosinePulseTrainPartial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Ts β : ℝ) {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (N : ℕ) (t θ : ℝ) :
    (memLp_raisedCosinePulseTrainPartial Ts β hImem N t θ).toLp
        (raisedCosinePulseTrainPartial Ts β I N t θ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k) := by
  apply Lp.ext
  have hae1 := (memLp_raisedCosinePulseTrainPartial Ts β hImem N t θ).coeFn_toLp
  have hae2 : (⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k)) : Ω → ℝ) =ᵐ[P]
      raisedCosinePulseTrainPartial Ts β I N t θ := by
    have hsum : ∀ k : ℤ, (⇑(raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) •
        (hImem k).toLp (I k)) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ I k ω * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) := by
      intro k
      filter_upwards [Lp.coeFn_smul (raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ))
        ((hImem k).toLp (I k)), (hImem k).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_comm]
    have hfin := ae_all_iff.mpr hsum
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k)),
      hfin] with ω hfs hterms
    rw [hfs]
    simp only [raisedCosinePulseTrainPartial_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hterms k
  exact hae1.trans hae2.symm

/-- Mean-square convergence of the symmetric partial sums `raisedCosinePulseTrainPartial` to
`raisedCosinePulseTrainLp` in `L²(P)`. -/
theorem tendsto_raisedCosinePulseTrainPartial_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t θ : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (memLp_raisedCosinePulseTrainPartial Ts β hImem N t θ).toLp
        (raisedCosinePulseTrainPartial Ts β I N t θ))
      Filter.atTop (nhds (raisedCosinePulseTrainLp P Ts β I hImem t θ)) := by
  have heq : (fun N : ℕ ↦ (memLp_raisedCosinePulseTrainPartial Ts β hImem N t θ).toLp
      (raisedCosinePulseTrainPartial Ts β I N t θ)) =
      fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k) := by
    funext N
    exact toLp_raisedCosinePulseTrainPartial Ts β hImem N t θ
  rw [heq, raisedCosinePulseTrainLp_def]
  exact tendsto_sum_Icc_of_summable (summable_pulseTermLp hTs hImem hIorth t θ)

/-- Zero expectation of the deterministic-epoch pulse train when symbol variables have zero
mean. -/
theorem integral_raisedCosinePulseTrain_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ts β : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hImean : ∀ k : ℤ, ∫ ω, I k ω ∂P = 0)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t θ : ℝ) :
    ∫ ω, raisedCosinePulseTrain P Ts β I hImem t θ ω ∂P = 0 := by
  let oneLp : Lp ℝ 2 P := (memLp_const (p := 2) (μ := P) (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have h1 : ∫ ω, raisedCosinePulseTrain P Ts β I hImem t θ ω ∂P =
      ⟪raisedCosinePulseTrainLp P Ts β I hImem t θ, oneLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (p := 2) (μ := P) (1 : ℝ)).coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, one_mul, raisedCosinePulseTrain_def]
  rw [h1, raisedCosinePulseTrainLp_def]
  have hsum : HasSum
      (fun k : ℤ ↦ ⟪raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k),
        oneLp⟫_ℝ)
      ⟪∑' k : ℤ, raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k),
        oneLp⟫_ℝ := by
    simpa only [innerSLFlip_apply_apply] using
      (innerSLFlip ℝ oneLp).hasSum
        (summable_pulseTermLp hTs hImem hIorth t θ).hasSum
  have hzero : ∀ k : ℤ,
      ⟪raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) • (hImem k).toLp (I k), oneLp⟫_ℝ = 0 := by
    intro k
    rw [inner_smul_left, L2.inner_def]
    have hint : ∫ a, inner ℝ ((hImem k).toLp (I k) a) (oneLp a) ∂P = 0 := by
      calc
        ∫ a, inner ℝ ((hImem k).toLp (I k) a) (oneLp a) ∂P
          = ∫ a, I k a ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [(hImem k).coeFn_toLp,
              (memLp_const (p := 2) (μ := P) (1 : ℝ)).coeFn_toLp] with ω h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul]
        _ = 0 := hImean k
    rw [hint, mul_zero]
  have hzero_sum : HasSum (fun _ : ℤ ↦ (0 : ℝ)) 0 := hasSum_zero
  simp_rw [hzero] at hsum
  exact hsum.unique hzero_sum

/-- Two-time cyclostationary autocorrelation of the deterministic-epoch pulse train. -/
theorem integral_raisedCosinePulseTrain_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (t₁ t₂ θ : ℝ) :
    ∫ ω, raisedCosinePulseTrain P Ts β I hImem t₁ θ ω *
        raisedCosinePulseTrain P Ts β I hImem t₂ θ ω ∂P =
      ∑' k : ℤ, raisedCosinePulse Ts β (t₁ - (k : ℝ) * Ts - θ) *
        raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - θ) := by
  have hL2 : ∫ ω, raisedCosinePulseTrain P Ts β I hImem t₁ θ ω *
        raisedCosinePulseTrain P Ts β I hImem t₂ θ ω ∂P =
      ⟪raisedCosinePulseTrainLp P Ts β I hImem t₁ θ,
        raisedCosinePulseTrainLp P Ts β I hImem t₂ θ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    simp only [raisedCosinePulseTrain_def]
  rw [hL2, raisedCosinePulseTrainLp_def, raisedCosinePulseTrainLp_def,
    inner_tsum_tsum_of_pairwise (summable_pulseTermLp hTs hImem hIorth t₁ θ)
      (summable_pulseTermLp hTs hImem hIorth t₂ θ)]
  · refine tsum_congr fun k ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_toLp_symm_eq, hIorth k k, ite_eq_left rfl,
      conj_trivial]
    ring
  · intro j k hjk
    rw [inner_smul_left, inner_smul_right, inner_toLp_symm_eq, hIorth j k, ite_eq_right hjk]
    ring

/-- Instantaneous power `E_I[s_θ(t)^2] = ∑' k, g(t - k*Ts - θ)^2` of the deterministic-epoch
pulse train. -/
theorem integral_raisedCosinePulseTrain_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (t θ : ℝ) :
    ∫ ω, raisedCosinePulseTrain P Ts β I hImem t θ ω ^ 2 ∂P =
      ∑' k : ℤ, raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ^ 2 := by
  have h := integral_raisedCosinePulseTrain_mul (β := β) hTs hImem hIorth t t θ
  simpa only [sq] using h

/-- Exact `Ts`-periodicity of the two-time autocorrelation of the deterministic-epoch pulse
train. -/
theorem integral_raisedCosinePulseTrain_mul_periodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ts β : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (t₁ t₂ θ : ℝ) :
    ∫ ω, raisedCosinePulseTrain P Ts β I hImem (t₁ + Ts) θ ω *
        raisedCosinePulseTrain P Ts β I hImem (t₂ + Ts) θ ω ∂P =
      ∫ ω, raisedCosinePulseTrain P Ts β I hImem t₁ θ ω *
        raisedCosinePulseTrain P Ts β I hImem t₂ θ ω ∂P := by
  rw [integral_raisedCosinePulseTrain_mul (β := β) hTs hImem hIorth (t₁ + Ts) (t₂ + Ts) θ,
    integral_raisedCosinePulseTrain_mul (β := β) hTs hImem hIorth t₁ t₂ θ,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight]
  have ha : t₁ + Ts - (((k + 1 : ℤ) : ℝ) * Ts) - θ = t₁ - (k : ℝ) * Ts - θ := by
    push_cast; ring
  have hb : t₂ + Ts - (((k + 1 : ℤ) : ℝ) * Ts) - θ = t₂ - (k : ℝ) * Ts - θ := by
    push_cast; ring
  rw [ha, hb]

/-- At every symbol-clock instant `t = m * Ts + θ`, the instantaneous power equals `1`. -/
theorem integral_raisedCosinePulseTrain_sq_clock {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ts β : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (m : ℤ) (θ : ℝ) :
    ∫ ω, raisedCosinePulseTrain P Ts β I hImem ((m : ℝ) * Ts + θ) θ ω ^ 2 ∂P = 1 := by
  rw [integral_raisedCosinePulseTrain_sq (β := β) hTs hImem hIorth ((m : ℝ) * Ts + θ) θ,
    tsum_eq_single m]
  · have h0 : (m : ℝ) * Ts + θ - (m : ℝ) * Ts - θ = 0 := by ring
    rw [h0, raisedCosinePulse_zero hTs, one_pow]
  · intro k hkm
    have hdiff : (m : ℝ) * Ts + θ - (k : ℝ) * Ts - θ = ((m - k : ℤ) : ℝ) * Ts := by
      push_cast; ring
    rw [hdiff, raisedCosinePulse_nyquist hTs (sub_ne_zero.mpr hkm.symm),
      zero_pow (by norm_num)]

/-- Non-stationarity witness at roll-off `β = 1`: at the midpoint `t = θ + Ts / 2`, the
deterministic-epoch instantaneous power equals `1 / 2` (distinct from `1` at symbol clock instants
and `3 / 4` after random-epoch stationarization). -/
theorem integral_raisedCosinePulseTrain_sq_beta_one_midpoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ts : ℝ} (hTs : 0 < Ts)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (θ : ℝ) :
    ∫ ω, raisedCosinePulseTrain P Ts 1 I hImem (θ + Ts / 2) θ ω ^ 2 ∂P = 1 / 2 := by
  rw [integral_raisedCosinePulseTrain_sq (β := 1) hTs hImem hIorth (θ + Ts / 2) θ]
  have hval : ∀ k : ℤ,
      raisedCosinePulse Ts 1 (θ + Ts / 2 - (k : ℝ) * Ts - θ) ^ 2 =
        if k = 0 ∨ k = 1 then (1 / 4 : ℝ) else 0 := by
    intro k
    have harg : θ + Ts / 2 - (k : ℝ) * Ts - θ = (1 / 2 - (k : ℝ)) * Ts := by ring
    rw [harg]
    by_cases hk : k = 0 ∨ k = 1
    · rw [ite_eq_left hk]
      have habs : |(1 / 2 - (k : ℝ)) * Ts| = Ts / (2 * (1 : ℝ)) := by
        rcases hk with rfl | rfl
        · simp [abs_mul, abs_of_pos hTs]
          ring
        · simp [abs_mul, abs_of_pos hTs]
          ring
      rw [raisedCosinePulse_quarter_pi zero_lt_one habs,
        show (1 / (2 * (1 : ℝ)) : ℝ) = 1 / 2 by ring,
        Approximation.normSinc_of_ne_zero (by norm_num)]
      have hsin : Real.sin (π * (1 / 2)) = 1 := by
        rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
      rw [hsin]
      field_simp [Real.pi_ne_zero]
      ring
    · rw [ite_eq_right hk]
      have hne : ¬ (0 < (1 : ℝ) ∧ |(1 / 2 - (k : ℝ)) * Ts| = Ts / (2 * 1)) := by
        rintro ⟨_, heq⟩
        rw [abs_mul, abs_of_pos hTs] at heq
        have h1 : |1 / 2 - (k : ℝ)| = 1 / 2 := by
          have : |1 / 2 - (k : ℝ)| * Ts = (1 / 2) * Ts := by
            linarith [show Ts / (2 * (1 : ℝ)) = (1 / 2) * Ts by ring]
          exact mul_right_cancel₀ hTs.ne' this
        rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2) |>.mp h1 with hpos | hneg
        · have hk0 : (k : ℝ) = 0 := by linarith
          exact hk (Or.inl (by exact_mod_cast hk0))
        · have hk1 : (k : ℝ) = 1 := by linarith
          exact hk (Or.inr (by exact_mod_cast hk1))
      rw [raisedCosinePulse_of_ne hne]
      have hcos : Real.cos (π * 1 * ((1 / 2 - (k : ℝ)) * Ts) / Ts) = 0 := by
        have harg' : π * 1 * ((1 / 2 - (k : ℝ)) * Ts) / Ts =
            π / 2 - (k : ℝ) * π := by
          field_simp [hTs.ne']
        rw [harg', Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.sin_int_mul_pi]
        ring
      rw [hcos, mul_zero, zero_div, zero_pow (by norm_num)]
  simp_rw [hval]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · norm_num
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [ite_eq_right (not_or.mpr hk)]

/-- When `0 < β` and symbols belong to `L²(P)`, the `L²(P)` limit `raisedCosinePulseTrain`
agrees `P`-almost everywhere with the pointwise absolutely convergent series
`∑' k : ℤ, I k ω * raisedCosinePulse Ts β (t - k * Ts - θ)`. -/
theorem raisedCosinePulseTrain_ae_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts) (hβ : 0 < β)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t θ : ℝ) :
    raisedCosinePulseTrain P Ts β I hImem t θ =ᵐ[P]
      fun ω ↦ ∑' k : ℤ, I k ω * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) := by
  let a : ℤ → ℝ := fun k ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)
  let f : ℤ → Lp ℝ 2 P := fun k ↦ a k • (hImem k).toLp (I k)
  have hnorm_I : ∀ k : ℤ, ‖(hImem k).toLp (I k)‖ = 1 := by
    intro k
    have hsq : ‖(hImem k).toLp (I k)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_symm_eq, hIorth k k, ite_eq_left rfl]
    nlinarith [norm_nonneg ((hImem k).toLp (I k))]
  have hnorm_f : ∀ k : ℤ, ‖f k‖ = |a k| := fun k ↦ by
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs, hnorm_I k, mul_one]
  have hf_sum : ∑' k : ℤ, ‖f k‖ₑ ≠ ∞ := by
    have hsumm : Summable (fun k : ℤ ↦ ‖f k‖) := by
      simpa only [hnorm_f] using summable_raisedCosinePulse_abs hTs hβ t θ
    have hnn : Summable (fun k : ℤ ↦ ‖f k‖₊) := by
      refine NNReal.summable_coe.mp ?_
      simpa only [coe_nnNorm] using hsumm
    simpa only [eNorm_eq_nnNorm] using ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn
  have hae_tsum := Lp.coeFn_tsum hf_sum
  have hae_terms : ∀ᵐ ω ∂P, ∀ k : ℤ, (⇑(f k) : Ω → ℝ) ω = I k ω * a k := by
    rw [ae_all_iff]
    intro k
    filter_upwards [Lp.coeFn_smul (a k) ((hImem k).toLp (I k)), (hImem k).coeFn_toLp] with
      ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_comm]
  rw [raisedCosinePulseTrain_def, raisedCosinePulseTrainLp_def]
  filter_upwards [hae_tsum, hae_terms] with ω htsum hterms
  rw [htsum]
  exact tsum_congr fun k ↦ hterms k

end PaperLib.Fourier
