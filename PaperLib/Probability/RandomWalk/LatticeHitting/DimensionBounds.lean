module

public import PaperLib.Probability.RandomWalk.LatticeHitting.Basic
public import PaperLib.Probability.RandomWalk.TorusWalk

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Dimension-Dependent Lattice Hitting-Time Bounds

This module complements `PaperLib.Probability.RandomWalk.LatticeHitting.Basic` with sharp
dimension-dependent hitting-time bounds for the continuous-time simple symmetric random walk on
`ℤ^d`:
1. the uniform positive constant lower bound in dimension `d = 1` at diffusive time `2 * |u|^2`
   (`one_eighth_lt_hittingTimeZeroProb_one_dim`, `exists_pos_hittingTimeZeroProb_one_dim`),
2. the sharp `Ω(1 / log r)` lower bound in dimension `d = 2` for `|u_0|, |u_1| ≤ r` at time
   `2 * r ^ 2` (`exists_pos_div_log_le_hittingTimeZeroProb_two_dim`), and
3. the cofinite vanishing of the `d = 2` diffusive hitting probability
   (`tendsto_hittingTimeZeroProb_two_dim_cofinite_zero`) together with the refutation of any
   uniform positive lower bound in `d = 2` (`not_exists_pos_hittingTimeZeroProb_two_dim`).

## Main declarations

* `ProbabilityTheory.one_eighth_lt_hittingTimeZeroProb_one_dim`,
  `ProbabilityTheory.exists_pos_hittingTimeZeroProb_one_dim`,
  `ProbabilityTheory.exists_pos_hittingTimeZeroProb_one_dim_of_abs_le`: uniform `1 / 8` hitting
  probability lower bound in `d = 1`.
* `ProbabilityTheory.exists_pos_div_log_le_hittingTimeZeroProb_two_dim`: `c / log r` hitting
  probability lower bound in `d = 2` for `r ≥ 2`.
* `ProbabilityTheory.tendsto_hittingTimeZeroProb_two_dim_cofinite_zero`,
  `ProbabilityTheory.not_exists_pos_hittingTimeZeroProb_two_dim`: cofinite vanishing to `0` in
  `d = 2` and sharp counterexample against a uniform positive constant lower bound.
-/

public section

noncomputable section

open MeasureTheory Filter Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat Real Topology

namespace ProbabilityTheory

/-! ### 1. One-Dimensional Continuous-Time Heat Kernel Moments and Hitting Lower Bound -/

section OneDimWalkHelpers

private lemma hasSum_poissonWeight_dim (lam : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam) * (lam ^ n / (n ! : ℝ))) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
  simpa only [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h

private lemma latticeWalk_one_pow_real_out (m : ℕ) {z : ℤ} (hz : m < z.natAbs) :
    ((latticeWalk 1 ^ m) 0).real {fun _ ↦ z} = 0 := by
  rw [measureReal_def, latticeWalk_one_pow_apply_singleton,
    integerWalk_pow_apply_singleton_eq_zero _ _ _ _ (fun ⟨k, hk, hkz⟩ ↦ by
      simp only [Pi.zero_apply] at hkz
      omega),
    ENNReal.toReal_zero]

private lemma latticeWalk_one_pow_out (m : ℕ) {z : ℤ} (hz : m < z.natAbs) :
    (latticeWalk 1 ^ m) 0 {fun _ ↦ z} = 0 := by
  rw [latticeWalk_one_pow_apply_singleton,
    integerWalk_pow_apply_singleton_eq_zero _ _ _ _ (fun ⟨k, hk, hkz⟩ ↦ by
      simp only [Pi.zero_apply] at hkz
      omega)]

private lemma sum_Icc_latticeWalk_one_pow_real (m : ℕ) :
    ∑ z ∈ Finset.Icc (-(m : ℤ)) m, ((latticeWalk 1 ^ m) 0).real {fun _ ↦ z} = 1 := by
  classical
  let S : Finset (Fin 1 → ℤ) := (Finset.Icc (-(m : ℤ)) m).image (fun z _ ↦ z)
  have hnull : (latticeWalk 1 ^ m) 0 (↑S : Set (Fin 1 → ℤ))ᶜ = 0 := by
    have hcov : (↑S : Set (Fin 1 → ℤ))ᶜ =
        ⋃ x : {x : Fin 1 → ℤ // x ∉ S}, {x.1} := by
      ext x; simp
    rw [hcov]
    refine measure_iUnion_null fun x ↦ ?_
    have hx_eq : x.1 = (fun _ : Fin 1 ↦ x.1 0) :=
      funext fun j ↦ congrArg x.1 (Fin.eq_zero j)
    have hx_out : m < (x.1 0).natAbs := by
      by_contra hle
      push Not at hle
      exact x.2 (Finset.mem_image.mpr
        ⟨x.1 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx_eq.symm⟩)
    rw [hx_eq]
    exact latticeWalk_one_pow_out m hx_out
  have hS_one : (latticeWalk 1 ^ m) 0 (↑S : Set (Fin 1 → ℤ)) = 1 := by
    have hadd := measure_add_measure_compl (μ := (latticeWalk 1 ^ m) 0) S.measurableSet
    rw [hnull, add_zero, measure_univ] at hadd
    exact hadd
  have hsum_enn :
      (∑ z ∈ Finset.Icc (-(m : ℤ)) m, (latticeWalk 1 ^ m) 0 {fun _ ↦ z}) = 1 := by
    rw [← hS_one,
      ← Finset.sum_image (f := fun x : Fin 1 → ℤ ↦ (latticeWalk 1 ^ m) 0 {x})
        (g := fun z : ℤ ↦ (fun _ : Fin 1 ↦ z)) (fun a _ b _ h ↦ congrFun h 0),
      ← measure_biUnion_finset (s := S)
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
    congr 1; ext x; simp
  have hreal := congrArg ENNReal.toReal hsum_enn
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at hreal
  simpa only [measureReal_def] using hreal

private lemma latticeWalk_one_pow_succ_real (m : ℕ) (z : ℤ) :
    ((latticeWalk 1 ^ (m + 1)) 0).real {fun _ ↦ z} =
      (2 : ℝ)⁻¹ * (((latticeWalk 1 ^ m) 0).real {fun _ ↦ z + 1} +
        ((latticeWalk 1 ^ m) 0).real {fun _ ↦ z - 1}) := by
  have henn : (latticeWalk 1 ^ (m + 1)) 0 {fun _ ↦ z} =
      (2 : ℝ≥0∞)⁻¹ * ((latticeWalk 1 ^ m) 0 {fun _ ↦ z + 1} +
        (latticeWalk 1 ^ m) 0 {fun _ ↦ z - 1}) := by
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
      latticeWalk_apply_eq_sum, Nat.cast_one, mul_one, lintegral_smul_measure, smul_eq_mul,
      Fin.sum_univ_one, lintegral_add_measure,
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton _)),
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton _))]
    have h1 : (latticeWalk 1 ^ m) (0 + Pi.single 0 1) {fun _ ↦ z} =
        (latticeWalk 1 ^ m) 0 {fun _ ↦ z - 1} := by
      have h := latticeWalk_pow_add_right 1 m 0 ((fun _ ↦ z) - Pi.single 0 1) (Pi.single 0 1)
      rw [sub_add_cancel] at h
      have heq : (fun _ : Fin 1 ↦ z) - Pi.single 0 1 = (fun _ ↦ z - 1) := by
        ext j; fin_cases j; simp
      rwa [heq] at h
    have h2 : (latticeWalk 1 ^ m) (0 - Pi.single 0 1) {fun _ ↦ z} =
        (latticeWalk 1 ^ m) 0 {fun _ ↦ z + 1} := by
      have h := latticeWalk_pow_add_right 1 m 0 ((fun _ ↦ z) + Pi.single 0 1) (-Pi.single 0 1)
      rw [add_neg_cancel_right, ← sub_eq_add_neg] at h
      have heq : (fun _ : Fin 1 ↦ z) + Pi.single 0 1 = (fun _ ↦ z + 1) := by
        ext j; fin_cases j; simp
      rwa [heq] at h
    rw [h1, h2, add_comm]
  rw [measureReal_def, henn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def, measureReal_def]

private lemma sum_Icc_sq_mul_latticeWalk_one_pow_real (m : ℕ) :
    ∑ z ∈ Finset.Icc (-(m : ℤ)) m,
        (z : ℝ) ^ 2 * ((latticeWalk 1 ^ m) 0).real {fun _ ↦ z} =
      (m : ℝ) := by
  let p : ℕ → ℤ → ℝ := fun n z ↦ ((latticeWalk 1 ^ n) 0).real {fun _ ↦ z}
  change ∑ z ∈ Finset.Icc (-(m : ℤ)) m, (z : ℝ) ^ 2 * p m z = m
  induction m with
  | zero => simp [p]
  | succ m ih =>
    have hp_out (z : ℤ) (hz : m < z.natAbs) : p m z = 0 := latticeWalk_one_pow_real_out m hz
    have hrew (z : ℤ) :
        (z : ℝ) ^ 2 * p (m + 1) z =
          (2 : ℝ)⁻¹ * ((z : ℝ) ^ 2 * p m (z + 1)) +
            (2 : ℝ)⁻¹ * ((z : ℝ) ^ 2 * p m (z - 1)) := by
      dsimp only [p]
      rw [latticeWalk_one_pow_succ_real]; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hplus :
        (∑ z ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
            (z : ℝ) ^ 2 * p m (z + 1)) =
          ∑ y ∈ Finset.Icc (-(m : ℤ)) m, ((y : ℝ) - 1) ^ 2 * p m y := by
      have hbij :
          (∑ z ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
              (z : ℝ) ^ 2 * p m (z + 1)) =
            ∑ y ∈ Finset.Icc (-(m : ℤ)) (m + 2), ((y : ℝ) - 1) ^ 2 * p m y := by
        refine Finset.sum_bij (fun z _ ↦ z + 1) ?_ ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_Icc] at hz ⊢; omega
        · intro a _ b _ hab; omega
        · intro y hy
          rw [Finset.mem_Icc] at hy
          refine ⟨y - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro z _; push_cast; ring_nf
      rw [hbij]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun y hy hnot ↦ ?_).symm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hy hnot
      have hout : m < y.natAbs := by
        have hlt : (m : ℤ) < (y.natAbs : ℤ) := by rcases Int.natAbs_eq y with h | h <;> omega
        exact_mod_cast hlt
      rw [hp_out y hout, mul_zero]
    have hminus :
        (∑ z ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
            (z : ℝ) ^ 2 * p m (z - 1)) =
          ∑ y ∈ Finset.Icc (-(m : ℤ)) m, ((y : ℝ) + 1) ^ 2 * p m y := by
      have hbij :
          (∑ z ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
              (z : ℝ) ^ 2 * p m (z - 1)) =
            ∑ y ∈ Finset.Icc (-((m : ℤ) + 2)) m, ((y : ℝ) + 1) ^ 2 * p m y := by
        refine Finset.sum_bij (fun z _ ↦ z - 1) ?_ ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_Icc] at hz ⊢; omega
        · intro a _ b _ hab; omega
        · intro y hy
          rw [Finset.mem_Icc] at hy
          refine ⟨y + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro z _; push_cast; ring_nf
      rw [hbij]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun y hy hnot ↦ ?_).symm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hy hnot
      have hout : m < y.natAbs := by
        have hlt : (m : ℤ) < (y.natAbs : ℤ) := by rcases Int.natAbs_eq y with h | h <;> omega
        exact_mod_cast hlt
      rw [hp_out y hout, mul_zero]
    rw [hplus, hminus, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hcomb :
        (∑ y ∈ Finset.Icc (-(m : ℤ)) m,
            (2 : ℝ)⁻¹ * (((y : ℝ) - 1) ^ 2 * p m y + ((y : ℝ) + 1) ^ 2 * p m y)) =
          (∑ y ∈ Finset.Icc (-(m : ℤ)) m, (y : ℝ) ^ 2 * p m y) +
            ∑ y ∈ Finset.Icc (-(m : ℤ)) m, p m y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hcomb, ih, sum_Icc_latticeWalk_one_pow_real m, Nat.cast_add, Nat.cast_one]

private lemma hasSum_contSrw1D_int {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun k : ℤ ↦ contSrw1D s k) 1 := by
  let q : ℕ → ℝ := fun m ↦ Real.exp (-s) * (s ^ m / (m ! : ℝ))
  let p : ℕ → ℤ → ℝ := fun m k ↦ ((latticeWalk 1 ^ m) 0).real {fun _ ↦ k}
  have hq_nn (m : ℕ) : 0 ≤ q m := by dsimp [q]; positivity
  have hp_nn (m : ℕ) (k : ℤ) : 0 ≤ p m k := measureReal_nonneg
  have henn : (∑' k : ℤ, ENNReal.ofReal (contSrw1D s k)) = 1 := by
    have hpt (k : ℤ) :
        ENNReal.ofReal (contSrw1D s k) =
          ∑' m : ℕ, ENNReal.ofReal (q m) * ENNReal.ofReal (p m k) := by
      rw [contSrw1D_eq_tsum_latticeWalk_one,
        ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hq_nn m) (hp_nn m k))
          (hasSum_contSrw1D_poisson s k).summable]
      exact tsum_congr fun m ↦ ENNReal.ofReal_mul (hq_nn m)
    simp_rw [hpt]
    rw [tsum_comm]
    have hinner (m : ℕ) :
        (∑' k : ℤ, ENNReal.ofReal (q m) * ENNReal.ofReal (p m k)) = ENNReal.ofReal (q m) := by
      rw [ENNReal.tsum_mul_left]
      have hp_sum : (∑' k : ℤ, ENNReal.ofReal (p m k)) = 1 := by
        rw [tsum_eq_sum (s := Finset.Icc (-(m : ℤ)) m)]
        · rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hp_nn m k),
            sum_Icc_latticeWalk_one_pow_real m, ENNReal.ofReal_one]
        · intro k hk
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
          have hout : m < k.natAbs := by omega
          simp [p, latticeWalk_one_pow_real_out m hout]
      rw [hp_sum, mul_one]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq_nn (hasSum_poissonWeight_dim s).summable,
      (hasSum_poissonWeight_dim s).tsum_eq, ENNReal.ofReal_one]
  have hsum : Summable fun k : ℤ ↦ contSrw1D s k := by
    have hne : (∑' k : ℤ, ENNReal.ofReal (contSrw1D s k)) ≠ ⊤ := by
      rw [henn]; exact ENNReal.one_ne_top
    exact (ENNReal.summable_toReal hne).congr fun k ↦
      ENNReal.toReal_ofReal (contSrw1D_nonneg hs k)
  have htsum : (∑' k : ℤ, contSrw1D s k) = 1 := by
    have h1 := congrArg ENNReal.toReal henn
    rw [ENNReal.toReal_one] at h1
    have h2 := ENNReal.ofReal_tsum_of_nonneg (fun k ↦ contSrw1D_nonneg hs k) hsum
    rw [← h2, ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ contSrw1D_nonneg hs k)] at h1
    exact h1
  simpa [htsum] using hsum.hasSum

private lemma hasSum_sq_mul_contSrw1D {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun k : ℤ ↦ (k : ℝ) ^ 2 * contSrw1D s k) s := by
  let q : ℕ → ℝ := fun m ↦ Real.exp (-s) * (s ^ m / (m ! : ℝ))
  let p : ℕ → ℤ → ℝ := fun m k ↦ ((latticeWalk 1 ^ m) 0).real {fun _ ↦ k}
  have hq_nn (m : ℕ) : 0 ≤ q m := by dsimp [q]; positivity
  have hp_nn (m : ℕ) (k : ℤ) : 0 ≤ p m k := measureReal_nonneg
  have hq_moment : HasSum (fun m : ℕ ↦ q m * (m : ℝ)) s := by
    have hshift : HasSum (fun r : ℕ ↦ q (r + 1) * ((r + 1 : ℕ) : ℝ)) s := by
      have h := (hasSum_poissonWeight_dim s).mul_left s
      rw [mul_one] at h
      refine h.congr_fun fun r ↦ ?_
      dsimp only [q]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa using hshift
  have henn :
      (∑' k : ℤ, ENNReal.ofReal ((k : ℝ) ^ 2 * contSrw1D s k)) = ENNReal.ofReal s := by
    have hpt (k : ℤ) :
        ENNReal.ofReal ((k : ℝ) ^ 2 * contSrw1D s k) =
          ∑' m : ℕ, ENNReal.ofReal (q m) * ENNReal.ofReal ((k : ℝ) ^ 2 * p m k) := by
      rw [contSrw1D_eq_tsum_latticeWalk_one]
      have hs_k : Summable fun m : ℕ ↦ (k : ℝ) ^ 2 * (q m * p m k) :=
        (hasSum_contSrw1D_poisson s k).summable.mul_left ((k : ℝ) ^ 2)
      rw [← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg
          (fun m ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (hq_nn m) (hp_nn m k))) hs_k]
      refine tsum_congr fun m ↦ ?_
      rw [← ENNReal.ofReal_mul (hq_nn m)]
      congr 1; ring
    simp_rw [hpt]
    rw [tsum_comm]
    have hinner (m : ℕ) :
        (∑' k : ℤ, ENNReal.ofReal (q m) * ENNReal.ofReal ((k : ℝ) ^ 2 * p m k)) =
          ENNReal.ofReal (q m * (m : ℝ)) := by
      rw [ENNReal.tsum_mul_left]
      have hp_sum :
          (∑' k : ℤ, ENNReal.ofReal ((k : ℝ) ^ 2 * p m k)) = ENNReal.ofReal (m : ℝ) := by
        rw [tsum_eq_sum (s := Finset.Icc (-(m : ℤ)) m)]
        · rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (sq_nonneg _) (hp_nn m k)),
            sum_Icc_sq_mul_latticeWalk_one_pow_real m]
        · intro k hk
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
          have hout : m < k.natAbs := by omega
          simp [p, latticeWalk_one_pow_real_out m hout]
      rw [hp_sum, ← ENNReal.ofReal_mul (hq_nn m)]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hq_nn m) (Nat.cast_nonneg m))
      hq_moment.summable, hq_moment.tsum_eq]
  have hsum : Summable fun k : ℤ ↦ (k : ℝ) ^ 2 * contSrw1D s k := by
    have hne : (∑' k : ℤ, ENNReal.ofReal ((k : ℝ) ^ 2 * contSrw1D s k)) ≠ ⊤ := by
      rw [henn]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal hne).congr fun k ↦
      ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (contSrw1D_nonneg hs k))
  have htsum : (∑' k : ℤ, (k : ℝ) ^ 2 * contSrw1D s k) = s := by
    have h1 := congrArg ENNReal.toReal henn
    rw [ENNReal.toReal_ofReal hs] at h1
    have h2 := ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (sq_nonneg _) (contSrw1D_nonneg hs k)) hsum
    rw [← h2, ENNReal.toReal_ofReal (tsum_nonneg fun k ↦
      mul_nonneg (sq_nonneg _) (contSrw1D_nonneg hs k))] at h1
    exact h1
  simpa [htsum] using hsum.hasSum

private lemma summable_contSrw1D_nat {s : ℝ} (hs : 0 ≤ s) :
    Summable fun n : ℕ ↦ contSrw1D s (n : ℤ) :=
  (hasSum_contSrw1D_int hs).summable.comp_injective fun _ _ h ↦ by omega

private lemma summable_sq_mul_contSrw1D_nat {s : ℝ} (hs : 0 ≤ s) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * contSrw1D s (n : ℤ) :=
  (hasSum_sq_mul_contSrw1D hs).summable.comp_injective fun _ _ h ↦ by omega

private lemma sum_Ioo_contSrw1D_eq (m : ℕ) (hm : 1 ≤ m) (s : ℝ) :
    (∑ k ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D s k) =
      contSrw1D s 0 + 2 * ∑ i ∈ Finset.range (m - 1), contSrw1D s ((i + 1 : ℕ) : ℤ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hIoo : Finset.Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
    rw [hIoo]
    simp
  | succ m hm ih =>
    have hIoo :
        Finset.Ioo (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (m : ℤ) (insert (-(m : ℤ)) (Finset.Ioo (-(m : ℤ)) m)) := by
      ext k
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      omega
    have hm_not : (m : ℤ) ∉ insert (-(m : ℤ)) (Finset.Ioo (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have hnegm_not : (-(m : ℤ)) ∉ Finset.Ioo (-(m : ℤ)) m := by
      simp only [Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert hm_not, Finset.sum_insert hnegm_not, ih, contSrw1D_neg_int]
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, Finset.sum_range_succ, show m - 1 + 1 = m by omega]
    ring

private lemma tsum_contSrw1D_int_eq_tail_add_Ioo (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : ℤ, contSrw1D s k) =
      2 * (∑' j : ℕ, contSrw1D s (-((m : ℤ) + j))) +
        ∑ k ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D s k := by
  have heven : (fun k : ℤ ↦ contSrw1D s k).Even := fun k ↦ contSrw1D_neg_int s k
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat heven (hasSum_contSrw1D_int hs).summable
  have hpnat :
      (∑' n : ℕ+, contSrw1D s (n : ℤ)) = ∑' n : ℕ, contSrw1D s ((n + 1 : ℕ) : ℤ) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun n ↦ rfl
  have hsum_succ : Summable fun n : ℕ ↦ contSrw1D s ((n + 1 : ℕ) : ℤ) :=
    (summable_contSrw1D_nat hs).comp_injective Nat.succ_injective
  have htail := hsum_succ.sum_add_tsum_nat_add (m - 1)
  have htail_eq :
      (∑' j : ℕ, contSrw1D s (((j + (m - 1) + 1 : ℕ) : ℤ))) =
        ∑' j : ℕ, contSrw1D s (-((m : ℤ) + j)) := by
    refine tsum_congr fun j ↦ ?_
    rw [← contSrw1D_neg_int]
    congr 1; omega
  rw [hsplit, hpnat, ← htail, htail_eq, sum_Ioo_contSrw1D_eq m hm s, nsmul_eq_mul]
  ring

private lemma markovChainLaw_one_dim_ae_path (u : Fin 1 → ℤ) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac u) (latticeWalk 1),
      w 0 = u ∧ ∀ j : ℕ, |w (j + 1) 0 - w j 0| ≤ 1 := by
  have h0 : ∀ᵐ w ∂markovChainLaw (Measure.dirac u) (latticeWalk 1), w 0 = u := by
    have hp0 : MeasurableSet ({u} : Set (Fin 1 → ℤ)) := MeasurableSet.of_discrete
    apply (ae_map_iff (μ := markovChainLaw (Measure.dirac u) (latticeWalk 1))
      (p := fun x : Fin 1 → ℤ ↦ x = u) (f := fun w : ℕ → Fin 1 → ℤ ↦ w 0)
      (measurable_pi_apply 0).aemeasurable hp0).1
    rw [markovChainLaw_map_eval_zero]
    simp
  have hstep : ∀ᵐ w ∂markovChainLaw (Measure.dirac u) (latticeWalk 1),
      ∀ j : ℕ, |w (j + 1) 0 - w j 0| ≤ 1 := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have hp : MeasurableSet {p : (Fin 1 → ℤ) × (Fin 1 → ℤ) | |p.2 0 - p.1 0| ≤ 1} :=
      MeasurableSet.of_discrete
    apply (ae_map_iff (μ := markovChainLaw (Measure.dirac u) (latticeWalk 1))
      (p := fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ |p.2 0 - p.1 0| ≤ 1)
      (f := fun w : ℕ → Fin 1 → ℤ ↦ (w j, w (j + 1))) (by fun_prop) hp).1
    rw [markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
    refine ae_of_all _ fun y ↦ ae_iff_of_countable.mpr fun z hz ↦ ?_
    by_contra hnot
    apply hz
    rw [latticeWalk_apply_eq_sum]
    simp only [Nat.cast_one, mul_one, Fin.sum_univ_one, Finset.sum_add_distrib, smul_apply,
      add_apply, Measure.dirac_apply' _ (MeasurableSet.singleton z), smul_eq_mul]
    have h1 : z ≠ y + Pi.single 0 1 := fun h ↦ hnot <| by
      have h0' : z 0 = y 0 + 1 := by simpa using congrFun h 0
      change |z 0 - y 0| ≤ 1
      rw [h0']; ring_nf; norm_num
    have h2 : z ≠ y - Pi.single 0 1 := fun h ↦ hnot <| by
      have h0' : z 0 = y 0 - 1 := by simpa using congrFun h 0
      change |z 0 - y 0| ≤ 1
      rw [h0']; ring_nf; norm_num
    simp [h1, h2]
  exact h0.and hstep

private lemma discrete_ivt_nonpos (w : ℕ → Fin 1 → ℤ) (h0 : 0 < w 0 0)
    (hstep : ∀ j : ℕ, |w (j + 1) 0 - w j 0| ≤ 1) {n : ℕ} (hn : w n 0 ≤ 0) :
    ∃ k ≤ n, w k = 0 := by
  have hex : ∃ k, w k 0 ≤ 0 := ⟨n, hn⟩
  let k := Nat.find hex
  have hk_le : k ≤ n := Nat.find_min' hex hn
  have hk_nonpos : w k 0 ≤ 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hk_np : w k 0 ≤ 0 := hk_nonpos
    rw [hk_eq] at hk_np
    omega
  have hk_prev : 0 < w (k - 1) 0 := by
    have hnot := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
    exact Int.lt_of_not_ge hnot
  have hstep_k : |w (k - 1 + 1) 0 - w (k - 1) 0| ≤ 1 := hstep (k - 1)
  rw [Nat.sub_add_cancel hk_pos] at hstep_k
  have hstep_bd : -1 ≤ w k 0 - w (k - 1) 0 ∧ w k 0 - w (k - 1) 0 ≤ 1 := abs_le.mp hstep_k
  have hk_zero : w k 0 = 0 := by
    have hk_np : w k 0 ≤ 0 := hk_nonpos
    omega
  refine ⟨k, hk_le, ?_⟩
  ext i; fin_cases i; exact hk_zero

private lemma discreteHittingZeroProb_one_dim_ge_tsum_nonpos {u : Fin 1 → ℤ} (hu : 0 < u 0)
    (n : ℕ) :
    (∑' j : ℕ, ((latticeWalk 1 ^ n) 0).real {fun _ ↦ -(u 0 + (j : ℤ))}) ≤
      discreteHittingZeroProb 1 n u := by
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  rw [discreteHittingZeroProb_def]
  simp only [h1, ↓reduceDIte]
  have hsub :
      (markovChainLaw (Measure.dirac u) (latticeWalk 1))
          {w : ℕ → Fin 1 → ℤ | w n 0 ≤ 0} ≤
        (markovChainLaw (Measure.dirac u) (latticeWalk 1))
          {w : ℕ → Fin 1 → ℤ | ∃ k ≤ n, w k = 0} := by
    refine measure_mono_ae ?_
    filter_upwards [markovChainLaw_one_dim_ae_path u] with w ⟨hw0, hstep⟩ hwn
    exact discrete_ivt_nonpos w (hw0 ▸ hu) hstep hwn
  have hreal_le :
      (markovChainLaw (Measure.dirac u) (latticeWalk 1)).real
          {w : ℕ → Fin 1 → ℤ | w n 0 ≤ 0} ≤
        (markovChainLaw (Measure.dirac u) (latticeWalk 1)).real
          {w : ℕ → Fin 1 → ℤ | ∃ k ≤ n, w k = 0} := by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hsub
  refine le_trans ?_ hreal_le
  have heval :
      (markovChainLaw (Measure.dirac u) (latticeWalk 1)).real
          {w : ℕ → Fin 1 → ℤ | w n 0 ≤ 0} =
        ((latticeWalk 1 ^ n) u).real {x : Fin 1 → ℤ | x 0 ≤ 0} := by
    have hmap :
        (markovChainLaw (Measure.dirac u) (latticeWalk 1)).map
            (fun w : ℕ → Fin 1 → ℤ ↦ w n) =
          (latticeWalk 1 ^ n) u := by
      rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    simp only [measureReal_def]
    rw [← hmap, Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete]
    rfl
  rw [heval]
  have hset : {x : Fin 1 → ℤ | x 0 ≤ 0} = ⋃ j : ℕ, {fun _ : Fin 1 ↦ -(j : ℤ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hx0
      refine ⟨(-x 0).toNat, ?_⟩
      ext i; rw [Fin.eq_zero i]
      have hx0' : x 0 ≤ 0 := hx0
      omega
    · rintro ⟨j, rfl⟩
      exact neg_nonpos.mpr (Int.natCast_nonneg j)
  have hdisj :
      Pairwise fun a b : ℕ ↦
        Disjoint ({fun _ : Fin 1 ↦ -(a : ℤ)} : Set (Fin 1 → ℤ)) {fun _ ↦ -(b : ℤ)} :=
    fun a b hab ↦ Set.disjoint_singleton.mpr fun h ↦ hab <| by
      have := congrFun h 0; omega
  have henn :
      ((latticeWalk 1 ^ n) u) {x : Fin 1 → ℤ | x 0 ≤ 0} =
        ∑' j : ℕ, ((latticeWalk 1 ^ n) 0) {fun _ ↦ -(u 0 + (j : ℤ))} := by
    rw [hset, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _)]
    refine tsum_congr fun j ↦ ?_
    have hshift := latticeWalk_pow_add_right 1 n 0 ((fun _ ↦ -(j : ℤ)) - u) u
    rw [sub_add_cancel, zero_add] at hshift
    have heq : (fun _ : Fin 1 ↦ -(j : ℤ)) - u = fun _ ↦ -(u 0 + (j : ℤ)) := by
      ext i; fin_cases i; simp; ring
    rwa [heq] at hshift
  have hout (j : ℕ) (hj : j ∉ Finset.range (n + 1)) :
      ((latticeWalk 1 ^ n) 0) {fun _ ↦ -(u 0 + (j : ℤ))} = 0 := by
    rw [Finset.mem_range, not_lt] at hj
    apply latticeWalk_one_pow_out n
    omega
  have hout_real (j : ℕ) (hj : j ∉ Finset.range (n + 1)) :
      ((latticeWalk 1 ^ n) 0).real {fun _ ↦ -(u 0 + (j : ℤ))} = 0 := by
    rw [measureReal_def, hout j hj, ENNReal.toReal_zero]
  rw [measureReal_def, henn, tsum_eq_sum hout, tsum_eq_sum hout_real,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

private lemma sum_Ioo_contSrw1D_lt_three_quarters {m : ℕ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D (4 * (m : ℝ) ^ 2) k) < 3 / 4 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
  have hle_term (k : ℤ) :
      contSrw1D (4 * (m : ℝ) ^ 2) k ≤ Real.sqrt (Real.pi / 8) / (2 * (m : ℝ)) := by
    refine (contSrw1D_le_localLimit h4m_pos k).trans_eq ?_
    have hsq : Real.sqrt (4 * (m : ℝ) ^ 2) = 2 * (m : ℝ) := by
      rw [show (4 * (m : ℝ) ^ 2 : ℝ) = (2 * (m : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq]
  have hcard : (Finset.Ioo (-(m : ℤ)) m).card = 2 * m - 1 := by
    have heq : Finset.Ioo (-(m : ℤ)) m = Finset.Ico (-(m : ℤ) + 1) m := by
      ext k; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
    rw [heq, Int.card_Ico]
    omega
  have hsum_le :
      (∑ k ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D (4 * (m : ℝ) ^ 2) k) ≤
        Real.sqrt (Real.pi / 8) := by
    calc (∑ k ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D (4 * (m : ℝ) ^ 2) k)
        ≤ ∑ _k ∈ Finset.Ioo (-(m : ℤ)) m, Real.sqrt (Real.pi / 8) / (2 * (m : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hle_term k
      _ = ((2 * m - 1 : ℕ) : ℝ) * (Real.sqrt (Real.pi / 8) / (2 * (m : ℝ))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ (2 * (m : ℝ)) * (Real.sqrt (Real.pi / 8) / (2 * (m : ℝ))) := by
          gcongr
          have h2m : (1 : ℕ) ≤ 2 * m := by omega
          rw [Nat.cast_sub h2m]
          push_cast; linarith
      _ = Real.sqrt (Real.pi / 8) := by field_simp
  refine hsum_le.trans_lt ?_
  have hpi : Real.pi / 8 < (3 / 4 : ℝ) ^ 2 := by
    have := Real.pi_lt_four
    linarith
  exact Real.sqrt_lt' (by norm_num) |>.mpr hpi

/-- **One-dimensional uniform hitting-time lower bound**: for every `u : Fin 1 → ℤ`, the
continuous-time edge-rate-`1` simple random walk started at `u` hits `0` by time `2 * (u 0) ^ 2`
with probability strictly greater than `1 / 8`. -/
theorem one_eighth_lt_hittingTimeZeroProb_one_dim (u : Fin 1 → ℤ) :
    (1 / 8 : ℝ) < hittingTimeZeroProb 1 1 (2 * ((u 0 : ℝ) ^ 2)) u := by
  by_cases hu : u 0 = 0
  · have hu0 : u = 0 := funext fun i ↦ by fin_cases i; exact hu
    subst hu0
    simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, hittingTimeZeroProb_zero_state 1 1 le_rfl]
    norm_num
  · wlog hu_pos : 0 < u 0 generalizing u
    · have hneg_pos : 0 < (-u) 0 := by simp only [Pi.neg_apply]; omega
      have hneg_ne : (-u) 0 ≠ 0 := by omega
      have h := this (-u) hneg_ne hneg_pos
      simpa only [Pi.neg_apply, Int.cast_neg, neg_sq, hittingTimeZeroProb_neg] using h
    · set m : ℕ := (u 0).natAbs
      have hm : 1 ≤ m := by omega
      have hu_eq : u 0 = (m : ℤ) := by omega
      have hT_nn : 0 ≤ 2 * (u 0 : ℝ) ^ 2 := by positivity
      have hT_eq : 2 * (u 0 : ℝ) ^ 2 = 2 * (m : ℝ) ^ 2 := by rw [hu_eq]; push_cast; rfl
      set lam : ℝ := 4 * (m : ℝ) ^ 2
      have hlam_eq : max (2 * ((1 : ℕ) : ℝ) * 1 * (2 * (u 0 : ℝ) ^ 2)) 0 = lam := by
        rw [hT_eq]
        have : 2 * ((1 : ℕ) : ℝ) * 1 * (2 * (m : ℝ) ^ 2) = lam := by dsimp [lam]; ring
        rw [this, max_eq_left (by positivity)]
      have hlam_nn : 0 ≤ lam := by positivity
      let q : ℕ → ℝ := fun n ↦ Real.exp (-lam) * (lam ^ n / (n ! : ℝ))
      let p : ℕ → ℕ → ℝ :=
        fun n j ↦ ((latticeWalk 1 ^ n) 0).real {fun _ ↦ -((m : ℤ) + j)}
      have hq_nn (n : ℕ) : 0 ≤ q n := by dsimp [q]; positivity
      have hp_nn (n j : ℕ) : 0 ≤ p n j := measureReal_nonneg
      have hterm_le (n : ℕ) :
          (∑' j : ℕ, ENNReal.ofReal (q n) * ENNReal.ofReal (p n j)) ≤
            ENNReal.ofReal (q n * discreteHittingZeroProb 1 n u) := by
        rw [ENNReal.tsum_mul_left]
        have hp_le := discreteHittingZeroProb_one_dim_ge_tsum_nonpos hu_pos n
        have hsumm_p : Summable (fun j : ℕ ↦ p n j) := by
          refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_
          rw [Finset.mem_range, not_lt] at hj
          dsimp [p]
          exact latticeWalk_one_pow_real_out n (by omega)
        rw [ENNReal.ofReal_mul (hq_nn n),
          ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hp_nn n j) hsumm_p]
        gcongr
        refine hp_le.trans_eq' ?_
        refine tsum_congr fun j ↦ ?_
        simp [p, hu_eq]
      have hdouble :
          (∑' j : ℕ, ENNReal.ofReal (contSrw1D lam (-((m : ℤ) + j)))) ≤
            ENNReal.ofReal (hittingTimeZeroProb 1 1 (2 * (u 0 : ℝ) ^ 2) u) := by
        have hpt (j : ℕ) :
            ENNReal.ofReal (contSrw1D lam (-((m : ℤ) + j))) =
              ∑' n : ℕ, ENNReal.ofReal (q n) * ENNReal.ofReal (p n j) := by
          rw [contSrw1D_eq_tsum_latticeWalk_one,
            ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hq_nn n) (hp_nn n j))
              (hasSum_contSrw1D_poisson lam _).summable]
          exact tsum_congr fun n ↦ ENNReal.ofReal_mul (hq_nn n)
        simp_rw [hpt]
        rw [tsum_comm]
        have hrhs :
            ENNReal.ofReal (hittingTimeZeroProb 1 1 (2 * (u 0 : ℝ) ^ 2) u) =
              ∑' n : ℕ, ENNReal.ofReal (q n * discreteHittingZeroProb 1 n u) := by
          rw [hittingTimeZeroProb_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hT_nn))]
          dsimp only
          rw [hlam_eq]
          have hsumm_rhs : Summable fun n : ℕ ↦ q n * discreteHittingZeroProb 1 n u :=
            (hasSum_poissonWeight_dim lam).summable.of_nonneg_of_le
              (fun n ↦ mul_nonneg (hq_nn n) (discreteHittingZeroProb_nonneg 1 n u))
              (fun n ↦ mul_le_of_le_one_right (hq_nn n)
                (discreteHittingZeroProb_le_one 1 n u))
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (hq_nn n) (discreteHittingZeroProb_nonneg 1 n u)) hsumm_rhs]
        rw [hrhs]
        exact tsum_le_tsum hterm_le
      have hsumm_tail : Summable fun j : ℕ ↦ contSrw1D lam (-((m : ℤ) + j)) :=
        (hasSum_contSrw1D_int hlam_nn).summable.comp_injective
          (show Function.Injective (fun j : ℕ ↦ -((m : ℤ) + j)) from
            fun a b hab ↦ by dsimp only at hab; exact_mod_cast (by linarith : (a : ℤ) = b))
      have htail_eq :
          2 * (∑' j : ℕ, contSrw1D lam (-((m : ℤ) + j))) +
            ∑ k ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D lam k = 1 := by
        rw [← tsum_contSrw1D_int_eq_tail_add_Ioo m hm hlam_nn,
          (hasSum_contSrw1D_int hlam_nn).tsum_eq]
      have hcenter := sum_Ioo_contSrw1D_lt_three_quarters hm
      have htail_gt : (1 / 8 : ℝ) < ∑' j : ℕ, contSrw1D lam (-((m : ℤ) + j)) := by linarith
      have htail_le :
          (∑' j : ℕ, contSrw1D lam (-((m : ℤ) + j))) ≤
            hittingTimeZeroProb 1 1 (2 * (u 0 : ℝ) ^ 2) u := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j ↦ contSrw1D_nonneg hlam_nn _) hsumm_tail] at hdouble
        exact (ENNReal.ofReal_le_ofReal_iff (hittingTimeZeroProb_nonneg 1 1 _ u)).mp hdouble
      exact htail_gt.trans_le htail_le

/-- **Existence form of the 1D uniform hitting-time lower bound**: there exists `β > 0` such that
for every `u : Fin 1 → ℤ`, `β < hittingTimeZeroProb 1 1 (2 * (u 0) ^ 2) u`. -/
theorem exists_pos_hittingTimeZeroProb_one_dim :
    ∃ β : ℝ, 0 < β ∧
      ∀ u : Fin 1 → ℤ, β < hittingTimeZeroProb 1 1 (2 * ((u 0 : ℝ) ^ 2)) u :=
  ⟨1 / 8, by norm_num, one_eighth_lt_hittingTimeZeroProb_one_dim⟩

/-- **Box corollary in `d = 1`**: there exists `β > 0` such that for every `r : ℝ` and every
`u : Fin 1 → ℤ` with `|(u 0 : ℝ)| ≤ r`, `β < hittingTimeZeroProb 1 1 (2 * r ^ 2) u`. -/
theorem exists_pos_hittingTimeZeroProb_one_dim_of_abs_le :
    ∃ β : ℝ, 0 < β ∧ ∀ (r : ℝ) (u : Fin 1 → ℤ), |(u 0 : ℝ)| ≤ r →
      β < hittingTimeZeroProb 1 1 (2 * r ^ 2) u := by
  refine ⟨1 / 8, by norm_num, fun r u hu ↦ ?_⟩
  have hsq : 2 * (u 0 : ℝ) ^ 2 ≤ 2 * r ^ 2 := by
    have h1 : (u 0 : ℝ) ^ 2 ≤ r ^ 2 := by
      calc (u 0 : ℝ) ^ 2 = |(u 0 : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ r ^ 2 := by gcongr
    linarith
  exact (one_eighth_lt_hittingTimeZeroProb_one_dim u).trans_le
    (hittingTimeZeroProb_mono_time 1 zero_le_one hsq u)

end OneDimWalkHelpers

/-! ### 2. Two-Dimensional Logarithmic Lower Bound and Cofinite Vanishing -/

section TwoDimHitting

private lemma tsum_sq_mul_contSrw1D_tail_le {K : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    2 * (∑' j : ℕ, (((K + 1 + j : ℕ) : ℝ) ^ 2) *
        contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))) ≤ t := by
  let g : ℤ → ℝ := fun z ↦ (z : ℝ) ^ 2 * contSrw1D t z
  have hg_nn (z : ℤ) : 0 ≤ g z := mul_nonneg (sq_nonneg _) (contSrw1D_nonneg ht z)
  have hg_even : g.Even := fun z ↦ by
    dsimp [g]; rw [Int.cast_neg, neg_sq, contSrw1D_neg_int]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hg_even
    (hasSum_sq_mul_contSrw1D ht).summable
  have hpnat : (∑' n : ℕ+, g (n : ℤ)) = ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun n ↦ rfl
  have hsum_succ : Summable fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ) :=
    (summable_sq_mul_contSrw1D_nat ht).comp_injective Nat.succ_injective
  have htail := hsum_succ.sum_add_tsum_nat_add K
  have htail_ge :
      (∑' j : ℕ, (((K + 1 + j : ℕ) : ℝ) ^ 2) *
          contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))) ≤
        ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) := by
    rw [← htail]
    have htsum_eq :
        (∑' j : ℕ, (((K + 1 + j : ℕ) : ℝ) ^ 2) *
            contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))) =
          ∑' j : ℕ, g (((j + K + 1 : ℕ) : ℤ)) := by
      refine tsum_congr fun j ↦ ?_
      dsimp [g]
      rw [← contSrw1D_neg_int]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; omega
    rw [htsum_eq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hg_nn _)
  have hg0 : g 0 = 0 := by simp [g]
  have htsum_t : (∑' z : ℤ, g z) = t := (hasSum_sq_mul_contSrw1D ht).tsum_eq
  rw [hsplit, hg0, zero_add, hpnat, two_nsmul] at htsum_t
  linarith

private lemma tail_contSrw1D_le_one_div_twentyfive {K : ℕ} {r t : ℝ} (hr : 2 ≤ r)
    (hK : 10 * r ≤ (K : ℝ)) (ht_nn : 0 ≤ t) (ht_le : t ≤ 4 * r ^ 2) :
    2 * (∑' j : ℕ, contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))) ≤ 1 / 25 := by
  have hr_pos : 0 < r := by linarith
  have hterm (j : ℕ) :
      (100 * r ^ 2) * contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j)) ≤
        (((K + 1 + j : ℕ) : ℝ) ^ 2) * contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j)) := by
    refine mul_le_mul_of_nonneg_right ?_ (contSrw1D_nonneg ht_nn _)
    have hge : 10 * r ≤ ((K + 1 + j : ℕ) : ℝ) := by
      push_cast; linarith
    calc (100 * r ^ 2 : ℝ) = (10 * r) ^ 2 := by ring
      _ ≤ ((K + 1 + j : ℕ) : ℝ) ^ 2 := by gcongr
  have hsum_t :
      Summable fun j : ℕ ↦ contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j)) :=
    (hasSum_contSrw1D_int ht_nn).summable.comp_injective
      (show Function.Injective (fun j : ℕ ↦ -(((K + 1 : ℕ) : ℤ) + j)) from
        fun a b hab ↦ by dsimp only at hab; exact_mod_cast (by linarith : (a : ℤ) = b))
  have hsum_sq :
      Summable fun j : ℕ ↦
        (((K + 1 + j : ℕ) : ℝ) ^ 2) * contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j)) := by
    have h := (summable_sq_mul_contSrw1D_nat ht_nn).comp_injective
      (add_left_injective (K + 1))
    refine h.congr fun j ↦ ?_
    dsimp only [Function.comp_def]
    rw [← contSrw1D_neg_int]
    congr 1
    · push_cast; ring
    · congr 1; omega
  have hmul :
      (100 * r ^ 2) * (2 * ∑' j : ℕ, contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))) ≤
        4 * r ^ 2 := by
    calc (100 * r ^ 2) * (2 * ∑' j : ℕ, contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j)))
        = 2 * ((100 * r ^ 2) * ∑' j : ℕ, contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))) := by ring
      _ = 2 * ∑' j : ℕ, (100 * r ^ 2) * contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j)) := by
          rw [tsum_mul_left]
      _ ≤ 2 * ∑' j : ℕ,
            (((K + 1 + j : ℕ) : ℝ) ^ 2) * contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j)) :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum hterm (hsum_t.mul_left _) hsum_sq) (by norm_num)
      _ ≤ t := tsum_sq_mul_contSrw1D_tail_le ht_nn
      _ ≤ 4 * r ^ 2 := ht_le
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  calc 2 * ∑' j : ℕ, contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))
      ≤ (4 * r ^ 2) / (100 * r ^ 2) := (le_div_iff₀' (by positivity)).mpr hmul
    _ = 1 / 25 := by field_simp; norm_num

private lemma three_div_1100_r_le_contSrw1D {r s : ℝ} (hr : 2 ≤ r)
    (hs_lo : r ^ 2 ≤ s) (hs_hi : s ≤ 2 * r ^ 2) {k : ℤ} (hk : |(k : ℝ)| ≤ r) :
    3 / (1100 * r) ≤ contSrw1D (2 * s) k := by
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (sq_pos_of_pos hr_pos) hs_lo
  set t := 2 * s
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lo : 2 * r ^ 2 ≤ t := by dsimp [t]; linarith
  have ht_hi : t ≤ 4 * r ^ 2 := by dsimp [t]; linarith
  set m : ℕ := Nat.floor r
  have hm_ge : 2 ≤ m := Nat.le_floor (by exact_mod_cast hr)
  have hm_pos : 1 ≤ m := by omega
  have hm_le_r : (m : ℝ) ≤ r := Nat.floor_le hr_pos.le
  set K : ℕ := Nat.ceil (10 * r)
  have hK_ge : 10 * r ≤ (K : ℝ) := Nat.le_ceil (10 * r)
  have hK_lt : (K : ℝ) < 10 * r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_le_K : m ≤ K := by
    have : (m : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hsplit_m := tsum_contSrw1D_int_eq_tail_add_Ioo m hm_pos ht_pos.le
  have hsplit_K := tsum_contSrw1D_int_eq_tail_add_Ioo (K + 1) (by omega) ht_pos.le
  rw [(hasSum_contSrw1D_int ht_pos.le).tsum_eq] at hsplit_m hsplit_K
  have hcenter_le :
      (∑ j ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D t j) ≤ 9 / 10 := by
    have hcard : (Finset.Ioo (-(m : ℤ)) m).card = 2 * m - 1 := by
      have heq : Finset.Ioo (-(m : ℤ)) m = Finset.Ico (-(m : ℤ) + 1) m := by
        ext j; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
      rw [heq, Int.card_Ico]; omega
    have hterm_le (j : ℤ) : contSrw1D t j ≤ Real.sqrt (Real.pi / 8) / (Real.sqrt 2 * r) := by
      refine (contSrw1D_le_localLimit ht_pos j).trans ?_
      refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
      calc Real.sqrt 2 * r = Real.sqrt 2 * Real.sqrt (r ^ 2) := by
            rw [Real.sqrt_sq hr_pos.le]
        _ = Real.sqrt (2 * r ^ 2) := by rw [← Real.sqrt_mul (by norm_num)]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_lo
    calc (∑ j ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D t j)
        ≤ ∑ _j ∈ Finset.Ioo (-(m : ℤ)) m, Real.sqrt (Real.pi / 8) / (Real.sqrt 2 * r) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ((2 * m - 1 : ℕ) : ℝ) * (Real.sqrt (Real.pi / 8) / (Real.sqrt 2 * r)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ (2 * r) * (Real.sqrt (Real.pi / 8) / (Real.sqrt 2 * r)) := by
          gcongr
          have h2m : (1 : ℕ) ≤ 2 * m := by omega
          rw [Nat.cast_sub h2m]
          push_cast; linarith
      _ = Real.sqrt (Real.pi / 4) := by
          have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h2_eq : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
            rw [div_eq_iff hsq2, Real.mul_self_sqrt (by norm_num)]
          calc (2 * r) * (Real.sqrt (Real.pi / 8) / (Real.sqrt 2 * r))
              = (2 / Real.sqrt 2) * Real.sqrt (Real.pi / 8) := by field_simp
            _ = Real.sqrt 2 * Real.sqrt (Real.pi / 8) := by rw [h2_eq]
            _ = Real.sqrt (2 * (Real.pi / 8)) := (Real.sqrt_mul (by norm_num) (Real.pi / 8)).symm
            _ = Real.sqrt (Real.pi / 4) := by ring_nf
      _ ≤ 9 / 10 := by
          have hpi : Real.pi / 4 ≤ (9 / 10 : ℝ) ^ 2 := by
            have := Real.pi_lt_d2
            linarith
          exact (Real.sqrt_le_sqrt hpi).trans_eq (Real.sqrt_sq (by norm_num))
  have htail_le := tail_contSrw1D_le_one_div_twentyfive hr hK_ge ht_pos.le ht_hi
  have hIoo_diff :
      (∑ j ∈ Finset.Ioo (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), contSrw1D t j) =
        (∑ j ∈ Finset.Ioo (-(m : ℤ)) m, contSrw1D t j) +
          2 * ∑ i ∈ Finset.Icc m K, contSrw1D t (i : ℤ) := by
    rw [sum_Ioo_contSrw1D_eq (K + 1) (by omega) t, sum_Ioo_contSrw1D_eq m hm_pos t]
    have hsplit_range :
        (∑ i ∈ Finset.range K, contSrw1D t ((i + 1 : ℕ) : ℤ)) =
          (∑ i ∈ Finset.range (m - 1), contSrw1D t ((i + 1 : ℕ) : ℤ)) +
            ∑ i ∈ Finset.Icc m K, contSrw1D t (i : ℤ) := by
      have hbij :
          (∑ i ∈ Finset.Icc m K, contSrw1D t (i : ℤ)) =
            ∑ i ∈ Finset.Ico (m - 1) K, contSrw1D t ((i + 1 : ℕ) : ℤ) := by
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_Ico]; omega
        · intro a ha b hb hab
          rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Icc] at hi
          congr 2; omega
      rw [hbij, ← Finset.sum_range_add_sum_Ico _ (by omega : m - 1 ≤ K)]
    simp only [Nat.add_sub_cancel, hsplit_range]
    ring
  have hsplit_K_cast :
      1 = 2 * (∑' j : ℕ, contSrw1D t (-(((K + 1 : ℕ) : ℤ) + j))) +
        ∑ j ∈ Finset.Ioo (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), contSrw1D t j := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsplit_K
  have hann_ge : 3 / 50 ≤ 2 * ∑ i ∈ Finset.Icc m K, contSrw1D t (i : ℤ) := by linarith
  have hk_natAbs : k.natAbs ≤ m := by
    have hk_le : (k.natAbs : ℝ) ≤ r := by
      rwa [← Int.cast_abs, Int.abs_eq_natAbs] at hk
    exact Nat.le_floor hk_le
  have hmono_ann (i : ℕ) (hi : i ∈ Finset.Icc m K) :
      contSrw1D t (i : ℤ) ≤ contSrw1D t k := by
    rw [Finset.mem_Icc] at hi
    have hk_eq : contSrw1D t k = contSrw1D t (k.natAbs : ℤ) := by
      rcases Int.natAbs_eq k with hpos | hneg
      · conv_lhs => rw [hpos]
      · conv_lhs => rw [hneg]; rw [contSrw1D_neg_int]
    rw [hk_eq]
    have hd : k.natAbs ≤ i := hk_natAbs.trans hi.1
    suffices hmono :
        ∀ n, k.natAbs ≤ n → contSrw1D t (n : ℤ) ≤ contSrw1D t (k.natAbs : ℤ) from
      hmono i hd
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact (contSrw1D_antitone_nat ht_pos.le n).trans ih
  have hcard_ann : ((Finset.Icc m K).card : ℝ) ≤ 11 * r := by
    rw [Nat.card_Icc]
    have hsub : K + 1 - m ≤ K + 1 := by omega
    calc ((K + 1 - m : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
      _ = (K : ℝ) + 1 := by push_cast; ring
      _ ≤ 10 * r + 2 := by linarith
      _ ≤ 11 * r := by linarith
  have hann_le :
      2 * ∑ i ∈ Finset.Icc m K, contSrw1D t (i : ℤ) ≤ (22 * r) * contSrw1D t k := by
    calc 2 * ∑ i ∈ Finset.Icc m K, contSrw1D t (i : ℤ)
        ≤ 2 * ∑ _i ∈ Finset.Icc m K, contSrw1D t k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmono_ann) (by norm_num)
      _ = 2 * ((Finset.Icc m K).card : ℝ) * contSrw1D t k := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (11 * r) * contSrw1D t k := by
          gcongr; exact contSrw1D_nonneg ht_pos.le k
      _ = (22 * r) * contSrw1D t k := by ring
  have htot : 3 / 50 ≤ (22 * r) * contSrw1D t k := hann_ge.trans hann_le
  rw [div_le_iff₀' (by positivity : 0 < 1100 * r)]
  linarith

private lemma integral_diag_two_dim_le {T : ℝ} (hT : 1 ≤ T) :
    (∫ s in (0 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2) ≤ 1 + (Real.pi / 16) * Real.log T := by
  have hcont : Continuous fun s : ℝ ↦ (contSrw1D (2 * s) 0) ^ 2 :=
    ((continuous_contSrw1D 0).comp (continuous_const.mul continuous_id)).pow 2
  have hsplit :
      (∫ s in (0 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2) =
        (∫ s in (0 : ℝ)..1, (contSrw1D (2 * s) 0) ^ 2) +
          ∫ s in (1 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 T)).symm
  have h01 : (∫ s in (0 : ℝ)..1, (contSrw1D (2 * s) 0) ^ 2) ≤ 1 := by
    have hle :
        (∫ s in (0 : ℝ)..1, (contSrw1D (2 * s) 0) ^ 2) ≤ ∫ _s in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable 0 1) intervalIntegrable_const fun s hs ↦ by
          have hs0 : 0 ≤ 2 * s := by linarith [hs.1]
          have hc0 : 0 ≤ contSrw1D (2 * s) 0 := contSrw1D_nonneg hs0 0
          have hc1 : contSrw1D (2 * s) 0 ≤ 1 := contSrw1D_le_one hs0 0
          calc (contSrw1D (2 * s) 0) ^ 2 ≤ 1 ^ 2 := by nlinarith
            _ = 1 := one_pow 2
    simpa using hle
  have h1T :
      (∫ s in (1 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2) ≤ (Real.pi / 16) * Real.log T := by
    have hint_inv : IntervalIntegrable (fun s : ℝ ↦ (Real.pi / 16) * s⁻¹) volume 1 T :=
      (continuousOn_inv₀.mono fun x hx h0 ↦ by
        have hx1 : (1 : ℝ) ≤ x := by rw [Set.uIcc_of_le hT] at hx; exact hx.1
        rw [Set.mem_singleton_iff] at h0
        linarith).intervalIntegrable.const_mul _
    have hmono := intervalIntegral.integral_mono_on hT
      (hcont.intervalIntegrable 1 T) hint_inv fun s hs ↦ by
        have hs_pos : 0 < s := by linarith [hs.1]
        have h2s_pos : 0 < 2 * s := by positivity
        have hloc := contSrw1D_le_localLimit h2s_pos 0
        have hnn : 0 ≤ contSrw1D (2 * s) 0 := contSrw1D_nonneg h2s_pos.le 0
        calc (contSrw1D (2 * s) 0) ^ 2
            ≤ (Real.sqrt (Real.pi / 8) / Real.sqrt (2 * s)) ^ 2 := by gcongr
          _ = (Real.pi / 8) / (2 * s) := by
              rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h2s_pos.le]
          _ = (Real.pi / 16) * s⁻¹ := by ring
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
      div_one]
  linarith

/-- **Two-dimensional logarithmic hitting-time lower bound**: there exists an absolute constant
`c > 0` such that for every `r ≥ 2` and every `u : Fin 2 → ℤ` in the `ℓ∞` box
`|(u 0 : ℝ)| ≤ r`, `|(u 1 : ℝ)| ≤ r`,
`c / Real.log r ≤ hittingTimeZeroProb 2 1 (2 * r ^ 2) u`. -/
theorem exists_pos_div_log_le_hittingTimeZeroProb_two_dim :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℝ), 2 ≤ r → ∀ u : Fin 2 → ℤ,
      |(u 0 : ℝ)| ≤ r → |(u 1 : ℝ)| ≤ r →
        c / Real.log r ≤ hittingTimeZeroProb 2 1 (2 * r ^ 2) u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let denomC : ℝ := 1 / Real.log 2 + 3 * Real.pi / 16
  have hdenomC_pos : 0 < denomC := by positivity
  let c : ℝ := (3 / 1100 : ℝ) ^ 2 / denomC
  refine ⟨c, by positivity, fun r hr u hu0 hu1 ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have hT_ge : 1 ≤ 2 * r ^ 2 := by nlinarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have hren := integral_prod_contSrw1D_le_hittingTimeZeroProb_mul_diag (d := 2) (r := 1)
    (T := 2 * r ^ 2) zero_lt_one (by positivity) u
  simp only [mul_one, Fin.prod_univ_two] at hren
  have hcont_u : Continuous fun s : ℝ ↦ contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) :=
    ((continuous_contSrw1D (u 0)).comp (continuous_const.mul continuous_id)).mul
      ((continuous_contSrw1D (u 1)).comp (continuous_const.mul continuous_id))
  have hnum_lo :
      (3 / 1100 : ℝ) ^ 2 ≤
        ∫ s in (0 : ℝ)..(2 * r ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) := by
    have hsplit :
        (∫ s in (0 : ℝ)..(2 * r ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) =
          (∫ s in (0 : ℝ)..(r ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) +
            ∫ s in (r ^ 2)..(2 * r ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_u.intervalIntegrable 0 (r ^ 2))
        (hcont_u.intervalIntegrable (r ^ 2) (2 * r ^ 2))).symm
    have h0_nn :
        0 ≤ ∫ s in (0 : ℝ)..(r ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) :=
      intervalIntegral.integral_nonneg (sq_nonneg r) fun s hs ↦
        mul_nonneg (contSrw1D_nonneg (by linarith [hs.1]) _)
          (contSrw1D_nonneg (by linarith [hs.1]) _)
    have hwin_lo :
        (3 / 1100 : ℝ) ^ 2 ≤
          ∫ s in (r ^ 2)..(2 * r ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) := by
      have hconst_int :
          (∫ _s in (r ^ 2)..(2 * r ^ 2), (3 / (1100 * r)) ^ 2) = (3 / 1100 : ℝ) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp; ring
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on (by nlinarith) intervalIntegrable_const
        (hcont_u.intervalIntegrable (r ^ 2) (2 * r ^ 2)) fun s hs ↦ ?_
      have h0 := three_div_1100_r_le_contSrw1D hr hs.1 hs.2 hu0
      have h1 := three_div_1100_r_le_contSrw1D hr hs.1 hs.2 hu1
      calc (3 / (1100 * r)) ^ 2 = (3 / (1100 * r)) * (3 / (1100 * r)) := sq _
        _ ≤ contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) :=
          mul_le_mul h0 h1 (by positivity) (contSrw1D_nonneg (by linarith [hs.1, sq_nonneg r]) _)
    linarith
  have hdiag_up :
      (∫ s in (0 : ℝ)..(2 * r ^ 2), contSrw1D (2 * s) 0 * contSrw1D (2 * s) 0) ≤
        denomC * Real.log r := by
    have hsq_eq :
        (∫ s in (0 : ℝ)..(2 * r ^ 2), contSrw1D (2 * s) 0 * contSrw1D (2 * s) 0) =
          ∫ s in (0 : ℝ)..(2 * r ^ 2), (contSrw1D (2 * s) 0) ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ (sq _).symm
    rw [hsq_eq]
    refine (integral_diag_two_dim_le hT_ge).trans ?_
    have hlog_2r2 : Real.log (2 * r ^ 2) ≤ 3 * Real.log r := by
      rw [Real.log_mul (by norm_num) (sq_pos_of_pos hr_pos).ne', Real.log_pow]
      push_cast; linarith
    have h1_le : 1 ≤ (1 / Real.log 2) * Real.log r := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2, one_mul]
      exact hlog2_le
    dsimp only [denomC]
    nlinarith [Real.pi_pos]
  have hprod_le :
      (3 / 1100 : ℝ) ^ 2 ≤ hittingTimeZeroProb 2 1 (2 * r ^ 2) u * (denomC * Real.log r) :=
    hnum_lo.trans (hren.trans
      (mul_le_mul_of_nonneg_left hdiag_up (hittingTimeZeroProb_nonneg 2 1 _ u)))
  rw [div_le_iff₀ hlog_r_pos]
  calc c = (3 / 1100 : ℝ) ^ 2 / denomC := by dsimp [c]
    _ ≤ (hittingTimeZeroProb 2 1 (2 * r ^ 2) u * (denomC * Real.log r)) / denomC :=
        div_le_div_of_nonneg_right hprod_le hdenomC_pos.le
    _ = hittingTimeZeroProb 2 1 (2 * r ^ 2) u * Real.log r := by
        field_simp [hdenomC_pos.ne']

private lemma integral_diag_two_dim_ge {T : ℝ} (hT : 1 ≤ T) :
    (Real.exp (-1) / (2 * Real.pi ^ 2)) * Real.log T ≤
      ∫ s in (0 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2 := by
  have hcont : Continuous fun s : ℝ ↦ (contSrw1D (2 * s) 0) ^ 2 :=
    ((continuous_contSrw1D 0).comp (continuous_const.mul continuous_id)).pow 2
  have hsplit :
      (∫ s in (0 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2) =
        (∫ s in (0 : ℝ)..1, (contSrw1D (2 * s) 0) ^ 2) +
          ∫ s in (1 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 T)).symm
  have h01_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (contSrw1D (2 * s) 0) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  have hint_inv : IntervalIntegrable (fun s : ℝ ↦ (Real.exp (-1) / (2 * Real.pi ^ 2)) * s⁻¹)
      volume 1 T :=
    (continuousOn_inv₀.mono fun x hx h0 ↦ by
      have hx1 : (1 : ℝ) ≤ x := by rw [Set.uIcc_of_le hT] at hx; exact hx.1
      rw [Set.mem_singleton_iff] at h0
      linarith).intervalIntegrable.const_mul _
  have h1T :
      (Real.exp (-1) / (2 * Real.pi ^ 2)) * Real.log T ≤
        ∫ s in (1 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2 := by
    have heq :
        (Real.exp (-1) / (2 * Real.pi ^ 2)) * Real.log T =
          ∫ s in (1 : ℝ)..T, (Real.exp (-1) / (2 * Real.pi ^ 2)) * s⁻¹ := by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one (by linarith), div_one]
    rw [heq]
    refine intervalIntegral.integral_mono_on hT hint_inv
      (hcont.intervalIntegrable 1 T) fun s hs ↦ ?_
    have hs1 : 1 ≤ s := hs.1
    have h2s1 : 1 ≤ 2 * s := by linarith
    have hlow := contSrw1D_self_lower_of_one_le h2s1
    have hsq_exp : (Real.exp (-1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    calc (Real.exp (-1) / (2 * Real.pi ^ 2)) * s⁻¹
        = ((Real.exp (-1 / 2) / Real.pi) / Real.sqrt (2 * s)) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by linarith), hsq_exp]
          field_simp [Real.pi_ne_zero]
      _ ≤ (contSrw1D (2 * s) 0) ^ 2 := by gcongr
  linarith

private lemma two_dim_hitting_upper_bound {u : Fin 2 → ℤ}
    (hM : 256 ≤ |(u 0 : ℝ)| + |(u 1 : ℝ)|) :
    hittingTimeZeroProb 2 1 (2 * ((|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2)) u ≤
      (1 + 2 * Real.pi * Real.sqrt (Real.log (|(u 0 : ℝ)| + |(u 1 : ℝ)|))) /
        ((Real.exp (-1) / (2 * Real.pi ^ 2)) * Real.log (|(u 0 : ℝ)| + |(u 1 : ℝ)|)) := by
  set M : ℝ := |(u 0 : ℝ)| + |(u 1 : ℝ)|
  set T : ℝ := 2 * M ^ 2
  have hM_pos : 0 < M := by linarith
  have hT_ge : 1 ≤ T := by dsimp [T]; nlinarith
  have hlogM_gt1 : 1 < Real.log M := by
    have hexp : Real.exp 1 < M := Real.exp_one_lt_d9.trans (by linarith)
    exact (Real.lt_log_iff_exp_lt hM_pos).mpr hexp
  have hlogM_pos : 0 < Real.log M := by linarith
  let s0 : ℝ := M ^ 2 / (64 * Real.log M)
  have hs0_pos : 0 < s0 := by dsimp [s0]; positivity
  have hs0_le : s0 ≤ 4 * M ^ 2 := by
    dsimp [s0]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg M]
  have hren := hittingTimeZeroProb_mul_diag_le_integral_prod_contSrw1D_two_mul (d := 2) (r := 1)
    (T := T) zero_lt_one (by positivity) u
  simp only [mul_one, Fin.prod_univ_two] at hren
  have hdiag_ge :
      (Real.exp (-1) / (2 * Real.pi ^ 2)) * Real.log M ≤
        ∫ s in (0 : ℝ)..T, contSrw1D (2 * s) 0 * contSrw1D (2 * s) 0 := by
    have hsq_eq :
        (∫ s in (0 : ℝ)..T, contSrw1D (2 * s) 0 * contSrw1D (2 * s) 0) =
          ∫ s in (0 : ℝ)..T, (contSrw1D (2 * s) 0) ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ (sq _).symm
    rw [hsq_eq]
    refine le_trans ?_ (integral_diag_two_dim_ge hT_ge)
    have hlog_le : Real.log M ≤ Real.log T := by
      refine Real.log_le_log hM_pos ?_
      dsimp [T]; nlinarith
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hcont_u : Continuous fun s : ℝ ↦ contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) :=
    ((continuous_contSrw1D (u 0)).comp (continuous_const.mul continuous_id)).mul
      ((continuous_contSrw1D (u 1)).comp (continuous_const.mul continuous_id))
  have hsplit_num :
      (∫ s in (0 : ℝ)..(2 * T), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) =
        (∫ s in (0 : ℝ)..s0, contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) +
          ∫ s in s0..(4 * M ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1) := by
    have h2T : 2 * T = 4 * M ^ 2 := by dsimp [T]; ring
    rw [h2T]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_u.intervalIntegrable 0 s0)
      (hcont_u.intervalIntegrable s0 (4 * M ^ 2))).symm
  have hpart1 :
      (∫ s in (0 : ℝ)..s0, contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) ≤ 1 := by
    have hle_on :
        (∫ s in (0 : ℝ)..s0, contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) ≤
          ∫ _s in (0 : ℝ)..s0, (M ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hs0_pos.le (hcont_u.intervalIntegrable 0 s0)
        intervalIntegrable_const fun s hs ↦ ?_
      by_cases hs0_eq : s = 0
      · subst hs0_eq
        have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          have : M = 0 := by simp [M, hboth.1, hboth.2]
          linarith
        rcases hu_nz with h0 | h1
        · simp only [mul_zero, contSrw1D_zero_time, h0, ↓reduceIte, zero_mul]; positivity
        · simp only [mul_zero, contSrw1D_zero_time, h1, ↓reduceIte, mul_zero]; positivity
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0_eq)
        have h2s_pos : 0 < 2 * s := by positivity
        have hprod := contSrw_prod_le_exp (d := 2) h2s_pos u
        simp only [Fin.prod_univ_two, Fin.sum_univ_two, Nat.cast_ofNat] at hprod
        set rSq : ℝ := (u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2
        have hrSq_ge : M ^ 2 / 2 ≤ rSq := by
          have h1 :
              (|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2 ≤
                2 * (|(u 0 : ℝ)| ^ 2 + |(u 1 : ℝ)| ^ 2) := by
            nlinarith [sq_nonneg (|(u 0 : ℝ)| - |(u 1 : ℝ)|)]
          have h2 : |(u 0 : ℝ)| ^ 2 + |(u 1 : ℝ)| ^ 2 = rSq := by
            simp only [rSq, sq_abs]
          linarith
        have hterm1 : 2 * Real.log M ≤ rSq / (4 * 2 * (2 * s)) := by
          have hmul : 4 * 2 * (2 * s) ≤ 16 * s0 := by linarith [hs.2]
          calc 2 * Real.log M = (M ^ 2 / 2) / (16 * s0) := by
                dsimp [s0]; field_simp [hlogM_pos.ne', hM_pos.ne']; ring
            _ ≤ rSq / (16 * s0) := div_le_div_of_nonneg_right hrSq_ge (by positivity)
            _ ≤ rSq / (4 * 2 * (2 * s)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hmul
        have hterm2 : 2 * Real.log M ≤ Real.sqrt (rSq / 2) / 2 := by
          have hsqrtM : 16 ≤ Real.sqrt M :=
            Real.le_sqrt_of_sq_le (by norm_num; exact hM)
          have hlog_sqrt : Real.log M ≤ 2 * Real.sqrt M := by
            have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos)
            have h2 : Real.log M = 2 * Real.log (Real.sqrt M) := by
              have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_pos.le
              conv_lhs => rw [← hsq, Real.log_pow]
              push_cast; ring
            linarith
          have hrSq_half : M / 2 ≤ Real.sqrt (rSq / 2) := by
            refine Real.le_sqrt_of_sq_le ?_
            calc (M / 2) ^ 2 = M ^ 2 / 4 := by ring
              _ ≤ rSq / 2 := by linarith
          calc 2 * Real.log M ≤ 4 * Real.sqrt M := by linarith
            _ ≤ (Real.sqrt M * Real.sqrt M) / 4 := by nlinarith
            _ = M / 4 := by rw [Real.mul_self_sqrt hM_pos.le]
            _ ≤ Real.sqrt (rSq / 2) / 2 := by linarith
        have hmin : 2 * Real.log M ≤
            min (rSq / (4 * 2 * (2 * s))) (Real.sqrt (rSq / 2) / 2) := le_min hterm1 hterm2
        refine hprod.trans ((Real.exp_le_exp.mpr (neg_le_neg hmin)).trans_eq ?_)
        rw [show -(2 * Real.log M) = Real.log ((M ^ 2)⁻¹) by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring]
        exact Real.exp_log (by positivity)
    refine hle_on.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc s0 * (M ^ 2)⁻¹ = (64 * Real.log M)⁻¹ := by
          dsimp [s0]; field_simp [hM_pos.ne', hlogM_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hpart2 :
      (∫ s in s0..(4 * M ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) ≤
        2 * Real.pi * Real.sqrt (Real.log M) := by
    have hint_inv :
        IntervalIntegrable (fun s : ℝ ↦ (Real.pi / 16) * s⁻¹) volume s0 (4 * M ^ 2) :=
      (continuousOn_inv₀.mono fun x hx h0 ↦ by
        have hxs : s0 ≤ x := by rw [Set.uIcc_of_le hs0_le] at hx; exact hx.1
        rw [Set.mem_singleton_iff] at h0
        linarith).intervalIntegrable.const_mul _
    have hle_on :
        (∫ s in s0..(4 * M ^ 2), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) ≤
          ∫ s in s0..(4 * M ^ 2), (Real.pi / 16) * s⁻¹ := by
      refine intervalIntegral.integral_mono_on hs0_le (hcont_u.intervalIntegrable s0 (4 * M ^ 2))
        hint_inv fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_lt_of_le hs0_pos hs.1
      have h2s_pos : 0 < 2 * s := by positivity
      have h0 := contSrw1D_le_localLimit h2s_pos (u 0)
      have h1 := contSrw1D_le_localLimit h2s_pos (u 1)
      have hnn1 : 0 ≤ contSrw1D (2 * s) (u 1) := contSrw1D_nonneg h2s_pos.le _
      calc contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)
          ≤ (Real.sqrt (Real.pi / 8) / Real.sqrt (2 * s)) *
              (Real.sqrt (Real.pi / 8) / Real.sqrt (2 * s)) :=
            mul_le_mul h0 h1 hnn1 (by positivity)
        _ = (Real.pi / 8) / (2 * s) := by
            rw [← sq, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h2s_pos.le]
        _ = (Real.pi / 16) * s⁻¹ := by ring
    refine hle_on.trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos hs0_pos (by positivity)]
    have hratio : (4 * M ^ 2) / s0 = 256 * Real.log M := by
      dsimp [s0]; field_simp [hM_pos.ne', hlogM_pos.ne']; ring
    rw [hratio]
    have hlog_sq : Real.log (256 * Real.log M) =
        2 * Real.log (16 * Real.sqrt (Real.log M)) := by
      have hsq : (16 * Real.sqrt (Real.log M)) ^ 2 = 256 * Real.log M := by
        rw [mul_pow, Real.sq_sqrt hlogM_pos.le]; norm_num
      rw [← hsq, Real.log_pow]; push_cast; ring
    have hlog_bd : Real.log (16 * Real.sqrt (Real.log M)) ≤ 16 * Real.sqrt (Real.log M) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 16 * Real.sqrt (Real.log M) by positivity)
      linarith
    rw [hlog_sq]
    nlinarith [Real.pi_pos]
  have hnum_up :
      (∫ s in (0 : ℝ)..(2 * T), contSrw1D (2 * s) (u 0) * contSrw1D (2 * s) (u 1)) ≤
        1 + 2 * Real.pi * Real.sqrt (Real.log M) := by linarith
  have hden_pos : 0 < (Real.exp (-1) / (2 * Real.pi ^ 2)) * Real.log M := by positivity
  have hcomb :
      hittingTimeZeroProb 2 1 T u * ((Real.exp (-1) / (2 * Real.pi ^ 2)) * Real.log M) ≤
        1 + 2 * Real.pi * Real.sqrt (Real.log M) := by
    have h1 := mul_le_mul_of_nonneg_left hdiag_ge (hittingTimeZeroProb_nonneg 2 1 T u)
    exact h1.trans (hren.trans hnum_up)
  exact (le_div_iff₀ hden_pos).mpr hcomb

/-- **Cofinite vanishing in `d = 2`**: along the cofinite filter on `ℤ^2`, the hitting
probability of `0` by diffusive time `2 * (|u_0| + |u_1|) ^ 2` converges to `0`. -/
theorem tendsto_hittingTimeZeroProb_two_dim_cofinite_zero :
    Tendsto (fun u : Fin 2 → ℤ ↦
      hittingTimeZeroProb 2 1 (2 * ((|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2)) u)
      cofinite (𝓝 0) := by
  let c0 : ℝ := Real.exp (-1) / (2 * Real.pi ^ 2)
  have hc0_pos : 0 < c0 := by positivity
  let bound : ℝ → ℝ :=
    fun x ↦ (1 + 2 * Real.pi * Real.sqrt (Real.log x)) / (c0 * Real.log x)
  have hbound_tendsto : Tendsto bound atTop (𝓝 0) := by
    have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hsqrt : Tendsto (fun y : ℝ ↦ Real.sqrt y) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun y hy ↦ ?_⟩
      exact (Real.le_sqrt_of_sq_le hy).trans' (le_max_left b 0)
    have hrew :
        (fun y : ℝ ↦ (c0 * y)⁻¹ + (2 * Real.pi / c0) * (Real.sqrt y)⁻¹) =ᶠ[atTop]
          fun y : ℝ ↦ (1 + 2 * Real.pi * Real.sqrt y) / (c0 * y) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
      have hys : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
      calc (c0 * y)⁻¹ + (2 * Real.pi / c0) * (Real.sqrt y)⁻¹
          = 1 / (c0 * y) + (2 * Real.pi * Real.sqrt y) / (c0 * (Real.sqrt y * Real.sqrt y)) := by
            field_simp [hc0_pos.ne']
        _ = (1 + 2 * Real.pi * Real.sqrt y) / (c0 * y) := by rw [hsq, add_div]
    have hinv_y : Tendsto (fun y : ℝ ↦ (c0 * y)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc0_pos)
    have hinv_sqrt :
        Tendsto (fun y : ℝ ↦ (2 * Real.pi / c0) * (Real.sqrt y)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrt).const_mul (2 * Real.pi / c0)
    have hy_tend :
        Tendsto (fun y : ℝ ↦ (1 + 2 * Real.pi * Real.sqrt y) / (c0 * y)) atTop (𝓝 0) := by
      simpa using (hinv_y.add hinv_sqrt).congr' hrew
    exact hy_tend.comp hlog
  have hnorm_tendsto :
      Tendsto (fun u : Fin 2 → ℤ ↦ |(u 0 : ℝ)| + |(u 1 : ℝ)|) cofinite atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    let N : ℤ := Int.ceil (max B 0)
    have hfin : {u : Fin 2 → ℤ | ¬ B ≤ |(u 0 : ℝ)| + |(u 1 : ℝ)|}.Finite := by
      have hsub : {u : Fin 2 → ℤ | ¬ B ≤ |(u 0 : ℝ)| + |(u 1 : ℝ)|} ⊆
          {u : Fin 2 → ℤ | u 0 ∈ Finset.Icc (-N) N ∧ u 1 ∈ Finset.Icc (-N) N} := by
        intro u hu
        rw [Set.mem_ofPred_eq, not_le] at hu
        rw [Set.mem_ofPred_eq]
        simp only [Finset.mem_Icc]
        have hN : max B 0 ≤ (N : ℝ) := Int.le_ceil _
        have h0 : |(u 0 : ℝ)| ≤ (N : ℝ) := by
          linarith [abs_nonneg (u 1 : ℝ), le_max_left B 0]
        have h1 : |(u 1 : ℝ)| ≤ (N : ℝ) := by
          linarith [abs_nonneg (u 0 : ℝ), le_max_left B 0]
        rw [abs_le] at h0 h1
        have h0_lo : -N ≤ u 0 := by exact_mod_cast (by linarith : -(N : ℝ) ≤ (u 0 : ℝ))
        have h0_hi : u 0 ≤ N := by exact_mod_cast h0.2
        have h1_lo : -N ≤ u 1 := by exact_mod_cast (by linarith : -(N : ℝ) ≤ (u 1 : ℝ))
        have h1_hi : u 1 ≤ N := by exact_mod_cast h1.2
        exact ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩⟩
      refine Set.Finite.subset ?_ hsub
      have himg :
          {u : Fin 2 → ℤ | u 0 ∈ Finset.Icc (-N) N ∧ u 1 ∈ Finset.Icc (-N) N} ⊆
            Set.range (fun p : Finset.Icc (-N) N × Finset.Icc (-N) N ↦ ![p.1.1, p.2.1]) := by
        intro u hu
        refine ⟨(⟨u 0, hu.1⟩, ⟨u 1, hu.2⟩), ?_⟩
        ext i; fin_cases i <;> rfl
      exact (Set.finite_range _).subset himg
    exact Filter.eventually_cofinite.mpr hfin
  have hcomp :
      Tendsto (fun u : Fin 2 → ℤ ↦ bound (|(u 0 : ℝ)| + |(u 1 : ℝ)|)) cofinite (𝓝 0) :=
    hbound_tendsto.comp hnorm_tendsto
  have hle : ∀ᶠ u : Fin 2 → ℤ in cofinite,
      0 ≤ hittingTimeZeroProb 2 1 (2 * ((|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2)) u :=
    Eventually.of_forall fun u ↦ hittingTimeZeroProb_nonneg 2 1 _ u
  have hup : ∀ᶠ u : Fin 2 → ℤ in cofinite,
      hittingTimeZeroProb 2 1 (2 * ((|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2)) u ≤
        bound (|(u 0 : ℝ)| + |(u 1 : ℝ)|) := by
    filter_upwards [hnorm_tendsto (eventually_ge_atTop (256 : ℝ))] with u hu
    exact two_dim_hitting_upper_bound hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp hle hup

/-- **Sharp counterexample against a uniform constant lower bound in `d = 2`**: no constant
`β > 0` satisfies `β ≤ hittingTimeZeroProb 2 1 (2 * (|u 0| + |u 1|) ^ 2) u`
for all `u ∈ ℤ^2`. -/
theorem not_exists_pos_hittingTimeZeroProb_two_dim :
    ¬ ∃ β : ℝ, 0 < β ∧ ∀ u : Fin 2 → ℤ,
      β ≤ hittingTimeZeroProb 2 1 (2 * ((|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2)) u := by
  rintro ⟨β, hβ, hforall⟩
  have hlim := tendsto_hittingTimeZeroProb_two_dim_cofinite_zero
  have hlt : ∀ᶠ u : Fin 2 → ℤ in cofinite,
      hittingTimeZeroProb 2 1 (2 * ((|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2)) u < β := by
    have := (Metric.tendsto_nhds.mp hlim) β hβ
    filter_upwards [this] with u hu
    rw [Real.dist_eq, sub_zero] at hu
    exact (le_abs_self _).trans_lt hu
  have hbot : ∃ u : Fin 2 → ℤ,
      hittingTimeZeroProb 2 1 (2 * ((|(u 0 : ℝ)| + |(u 1 : ℝ)|) ^ 2)) u < β :=
    hlt.exists
  obtain ⟨u, hu⟩ := hbot
  linarith [hforall u]

end TwoDimHitting

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Concrete `d = 1` diffusive witness: `1 / 8 < hittingTimeZeroProb 1 1 2 (fun _ ↦ 1)`. -/
theorem hittingTimeZeroProb_one_dim_unit_gt_one_eighth :
    (1 / 8 : ℝ) < hittingTimeZeroProb 1 1 2 (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  have h := one_eighth_lt_hittingTimeZeroProb_one_dim (fun _ : Fin 1 ↦ (1 : ℤ))
  simpa using h

end ProbabilityTheory

end
