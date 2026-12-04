module

public import PaperLib.NumberTheory.Equidistribution.Discrepancy.KroneckerSmoothing

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.Torus.Periodization
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Schmidt's Metric Kronecker Discrepancy Theorem

Proof under standard Lean axioms of W. M. Schmidt's almost-everywhere metric discrepancy bound
$D_N(\{n\alpha\}) \le C(\alpha) N^{-1} (\log N)^{b + 2}$ for multi-frequency Kronecker
sequences on `UnitAddTorus (Fin b)`, along with its star-discrepancy and uniform-distribution
consequences.

## Main declarations

* `PaperLib.NumberTheory.Discrepancy.ae_exists_seqExtremeDiscrepancy_kroneckerSeq_le`:
  Schmidt's almost-everywhere $O(N^{-1} (\log N)^{b + 2})$ bound on `seqExtremeDiscrepancy
  (kroneckerSeq α) N`.
* `PaperLib.NumberTheory.Discrepancy.ae_exists_seqStarDiscrepancy_kroneckerSeq_le`:
  star-discrepancy counterpart $D_N^*(\omega^{(\alpha)}) \le C(\alpha) N^{-1} (\log N)^{b + 2}$.
* `PaperLib.NumberTheory.Discrepancy.ae_isUniformlyDistributedCube_kroneckerSeq`:
  almost-everywhere uniform distribution of `kroneckerSeq α` in $[0, 1]^b$.

## References

* J. Beck, *Probabilistic Diophantine Approximation*, Springer Monographs in Mathematics,
  Springer, Cham, 2014, DOI `10.1007/978-3-319-10741-7`.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in
  Mathematics, vol. 1651, Springer, Berlin, 1997, DOI `10.1007/bfb0093404`.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional
  Conference Series in Applied Mathematics, vol. 63, SIAM, Philadelphia, PA, 1992, DOI
  `10.1137/1.9781611970081`.
* W. M. Schmidt, *Metrical theorems on fractional parts of sequences*, Trans. Amer. Math. Soc.
  **110** (1964), no. 3, 493–518, DOI `10.1090/s0002-9947-1964-0159802-4`.
-/

public section

open Filter Function MeasureTheory Measure Metric Set NumberTheory.Discrepancy PaperLib
open scoped BigOperators ENNReal Topology

namespace PaperLib.NumberTheory.Discrepancy

/-! ### 1. Exponential-Sum Cap and Schmidt's Metric Theorem -/

section SchmidtMetricTheorem

private noncomputable def torusExpCap (H : ℝ) (z : UnitAddCircle) : ℝ :=
  if z = 0 then H else min H (2 * ‖z‖)⁻¹

private lemma torusExpCap_nonneg {H : ℝ} (hH : 0 ≤ H) (z : UnitAddCircle) :
    0 ≤ torusExpCap H z := by
  dsimp only [torusExpCap]
  split_ifs with hz
  · exact hH
  · exact le_min hH (by positivity)

private lemma torusExpCap_le_left (H : ℝ) (z : UnitAddCircle) :
    torusExpCap H z ≤ H := by
  dsimp only [torusExpCap]
  split_ifs with hz
  · exact le_rfl
  · exact min_le_left _ _

@[fun_prop]
private lemma measurable_torusExpCap (H : ℝ) : Measurable (torusExpCap H) := by
  have hset : MeasurableSet ({0} : Set UnitAddCircle) := measurableSet_singleton 0
  refine Measurable.ite hset measurable_const ?_
  exact measurable_const.min (measurable_const.mul measurable_norm).inv

private lemma four_mul_norm_le_norm_fourier_one_sub_one (β : UnitAddCircle) :
    4 * ‖β‖ ≤ ‖fourier (T := (1 : ℝ)) 1 β - 1‖ := by
  let p := QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2) β
  have hp_mem : (p : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] using p.2
  have hp_coe : ((p : ℝ) : UnitAddCircle) = β :=
    (QuotientAddGroup.equivIocMod zero_lt_one (-1 / 2)).symm_apply_apply β
  have habs_le : |(p : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp_mem.1], hp_mem.2⟩
  have hnorm_β : ‖β‖ = |(p : ℝ)| := by
    rw [← hp_coe,
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using habs_le)]
  have hf : fourier (T := (1 : ℝ)) 1 β =
      Complex.exp (Complex.I * ((2 * Real.pi * (p : ℝ) : ℝ) : ℂ)) := by
    rw [← hp_coe, fourier_coe_apply]; congr 1; push_cast; ring
  rw [hnorm_β, hf, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * (p : ℝ)) / 2 = Real.pi * (p : ℝ) by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hsin_abs : |Real.sin (Real.pi * (p : ℝ))| = Real.sin (Real.pi * |(p : ℝ)|) := by
    have hnn : 0 ≤ Real.pi * |(p : ℝ)| := by positivity
    have hle : Real.pi * |(p : ℝ)| ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |(p : ℝ)|) := Real.sin_nonneg_of_nonneg_of_le_pi hnn hle
    rcases le_or_gt 0 (p : ℝ) with hp0 | hp0
    · rw [abs_of_nonneg hp0, abs_of_nonneg (by rwa [abs_of_nonneg hp0] at hsin_nn)]
    · rw [abs_of_neg hp0] at hsin_nn
      rw [mul_neg, Real.sin_neg] at hsin_nn
      rw [abs_of_neg hp0, abs_of_nonpos (neg_nonneg.mp hsin_nn), mul_neg, Real.sin_neg]
  rw [hsin_abs]
  have hjordan := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |(p : ℝ)|)
    (by nlinarith [Real.pi_pos] : Real.pi * |(p : ℝ)| ≤ Real.pi / 2)
  have hsimpl : 2 / Real.pi * (Real.pi * |(p : ℝ)|) = 2 * |(p : ℝ)| := by
    field_simp [Real.pi_pos.ne']
  linarith

private lemma mFourier_nsmul_eq_fourier_one_pow {b : ℕ} (h : Fin b → ℤ)
    (α : UnitAddTorus (Fin b)) (n : ℕ) :
    UnitAddTorus.mFourier h (n • α) =
      (fourier (T := (1 : ℝ)) 1 (∑ j : Fin b, h j • α j)) ^ n := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_torusMk α
  rw [← UnitAddTorus.torusMk_nsmul, UnitAddTorus.mFourier_torusMk]
  have hsum : (∑ j : Fin b, h j • UnitAddTorus.torusMk x j) =
      ((∑ j : Fin b, (h j : ℝ) * x j : ℝ) : UnitAddCircle) := by
    have hmk : ∀ j : Fin b, h j • UnitAddTorus.torusMk x j =
        (((h j : ℝ) * x j : ℝ) : UnitAddCircle) := fun j ↦ by
      rw [UnitAddTorus.torusMk_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    simp_rw [hmk]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _).symm
  rw [hsum, fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  simp only [Pi.smul_apply, nsmul_eq_mul]
  push_cast
  have hmul : (n : ℂ) * ∑ j : Fin b, (h j : ℂ) * (x j : ℂ) =
      ∑ j : Fin b, (h j : ℂ) * ((n : ℂ) * (x j : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [← hmul]; ring

private lemma norm_sum_mFourier_Icc_le_torusExpCap {b : ℕ} (h : Fin b → ℤ)
    (α : UnitAddTorus (Fin b)) {N H : ℕ} (hNH : N ≤ H) :
    ‖∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier h (n • α)‖ ≤
      torusExpCap (H : ℝ) (∑ j : Fin b, h j • α j) := by
  let β : UnitAddCircle := ∑ j : Fin b, h j • α j
  have htriv : ‖∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier h (n • α)‖ ≤ (H : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier h (n • α)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖UnitAddTorus.mFourier h (n • α)‖ := norm_sum_le _ _
      _ = (N : ℝ) := by
          have h1 : ∀ n ∈ Finset.Icc 1 N, ‖UnitAddTorus.mFourier h (n • α)‖ = 1 := fun n _ ↦ by
            simp [UnitAddTorus.mFourier]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, mul_one]
      _ ≤ (H : ℝ) := by exact_mod_cast hNH
  dsimp only [torusExpCap]
  split_ifs with hβ0
  · exact htriv
  · refine le_min htriv ?_
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    let ζ : ℂ := fourier (T := (1 : ℝ)) 1 β
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, fourier_apply]
    have hζ_diff : 4 * ‖β‖ ≤ ‖ζ - 1‖ := four_mul_norm_le_norm_fourier_one_sub_one β
    have hζ_pos : 0 < ‖ζ - 1‖ := (by positivity : 0 < 4 * ‖β‖).trans_le hζ_diff
    have hgeom : ∀ k : ℕ, (ζ - 1) * (∑ n ∈ Finset.Icc 1 k, ζ ^ n) = ζ * (ζ ^ k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring
    simp_rw [mFourier_nsmul_eq_fourier_one_pow]
    have hprod_norm : ‖ζ - 1‖ * ‖∑ n ∈ Finset.Icc 1 N, ζ ^ n‖ ≤ 2 := by
      rw [← norm_mul, hgeom N, norm_mul, hζ_norm, one_mul]
      calc ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hζ_norm, one_pow, norm_one]; norm_num
    calc ‖∑ n ∈ Finset.Icc 1 N, ζ ^ n‖
        ≤ 2 / ‖ζ - 1‖ := (le_div_iff₀' hζ_pos).mpr hprod_norm
      _ ≤ 2 / (4 * ‖β‖) := div_le_div_of_nonneg_left zero_le_two (by positivity) hζ_diff
      _ = (2 * ‖β‖)⁻¹ := by field_simp [hβ_pos.ne']; ring

private lemma lintegral_torusExpCap_le {H : ℝ} (hH : 1 ≤ H) :
    ∫⁻ z : UnitAddCircle, ENNReal.ofReal (torusExpCap H z) ≤
      ENNReal.ofReal (1 + Real.log H) := by
  have hH_pos : 0 < H := zero_lt_one.trans_le hH
  let g₀ : ℝ → ℝ := fun t ↦
    if 1 / 2 < t then 0 else if t ≤ (2 * H)⁻¹ then H else (2 * t)⁻¹
  have hg₀_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (g₀ t) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iic measurable_const
        (measurable_const.mul measurable_id).inv)
  have hpt : ∀ z : UnitAddCircle, torusExpCap H z ≤ g₀ ‖z‖ := fun z ↦ by
    have hhalf : ‖z‖ ≤ 1 / 2 := by
      simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := z)
    dsimp only [g₀, torusExpCap]
    rw [ite_eq_right (not_lt.mpr hhalf)]
    split_ifs with hz hle
    · exact le_rfl
    · exfalso; rw [hz, norm_zero] at hle; exact hle (by positivity)
    · exact min_le_left _ _
    · exact min_le_right _ _
  calc ∫⁻ z : UnitAddCircle, ENNReal.ofReal (torusExpCap H z)
      ≤ ∫⁻ z : UnitAddCircle, ENNReal.ofReal (g₀ ‖z‖) :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hpt z)
    _ ≤ 2 * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g₀ t) :=
        AddCircle.lintegral_comp_norm_le (T := (1 : ℝ)) hg₀_meas
    _ ≤ ENNReal.ofReal (1 + Real.log H) := ?_
  have h2H_le : (2 * H)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 (1 / 2) ∪ Set.Ioi (1 / 2) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
  have hsplit2 : Set.Ioc (0 : ℝ) (1 / 2) =
      Set.Ioc 0 (2 * H)⁻¹ ∪ Set.Ioc (2 * H)⁻¹ (1 / 2) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ) ≤ (2 * H)⁻¹) h2H_le).symm
  rw [hsplit1, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
    hsplit2, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  have hL3 : ∫⁻ t in Set.Ioi (1 / 2 : ℝ), ENNReal.ofReal (g₀ t) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).trans lintegral_zero
    have ht' : 1 / 2 < t := Set.mem_Ioi.mp ht
    simp only [g₀, ht', ↓reduceIte, ENNReal.ofReal_zero]
  have hL1 : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * H)⁻¹, ENNReal.ofReal (g₀ t) =
      ENNReal.ofReal (1 / 2) := by
    have heq : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * H)⁻¹, ENNReal.ofReal (g₀ t) =
        ∫⁻ _t in Set.Ioc (0 : ℝ) (2 * H)⁻¹, ENNReal.ofReal H := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht2 : ¬ (1 / 2 < t) := not_lt.mpr (ht.2.trans h2H_le)
      have ht1 : t ≤ (2 * H)⁻¹ := ht.2
      simp only [g₀, ht2, ht1, ↓reduceIte]
    rw [heq, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul hH_pos.le]
    congr 1; field_simp [hH_pos.ne']
  have hL2 : ∫⁻ t in Set.Ioc (2 * H)⁻¹ (1 / 2), ENNReal.ofReal (g₀ t) =
      ENNReal.ofReal ((1 / 2) * Real.log H) := by
    have heq : ∫⁻ t in Set.Ioc (2 * H)⁻¹ (1 / 2), ENNReal.ofReal (g₀ t) =
        ∫⁻ t in Set.Ioc (2 * H)⁻¹ (1 / 2), ENNReal.ofReal ((1 / 2) * t⁻¹) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht2 : ¬ (1 / 2 < t) := not_lt.mpr ht.2
      have ht1 : ¬ (t ≤ (2 * H)⁻¹) := not_le.mpr ht.1
      simp only [g₀, ht2, ht1, ↓reduceIte]
      congr 1; ring
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 2) * t⁻¹) (Set.Icc (2 * H)⁻¹ (1 / 2)) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦
        ((by positivity : (0 : ℝ) < (2 * H)⁻¹).trans_le ht.1).ne')
    have hint_on : IntegrableOn (fun t : ℝ ↦ (1 / 2) * t⁻¹) (Set.Ioc (2 * H)⁻¹ (1 / 2)) :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (2 * H)⁻¹ (1 / 2))]
        fun t : ℝ ↦ (1 / 2) * t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := (by positivity : (0 : ℝ) < (2 * H)⁻¹).trans ht.1
      positivity
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le h2H_le, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by positivity) (by norm_num)]
    congr 2
    rw [div_inv_eq_mul, show (1 / 2 : ℝ) * (2 * H) = H by ring]
  rw [hL1, hL2, hL3, add_zero, ← ENNReal.ofReal_add (by norm_num)
    (mul_nonneg (by norm_num) (Real.log_nonneg hH)),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- **Schmidt's Metric Kronecker Discrepancy Theorem**: for every dimension $b \in \mathbb{N}$ and
Haar almost every $\alpha \in \mathbb{T}^b$, there exists $C(\alpha) > 0$ such that for all
integers $N \ge 2$,
$$D_N(\omega^{(\alpha)}) \le C(\alpha)\, N^{-1} (\log N)^{b + 2}.$$ -/
theorem ae_exists_seqExtremeDiscrepancy_kroneckerSeq_le {b : ℕ} :
    ∀ᵐ α : UnitAddTorus (Fin b), ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      seqExtremeDiscrepancy (kroneckerSeq α) N ≤
        C * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (b + 2) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa using Real.log_le_log two_pos h2e
  let H : ℕ → ℕ := fun k ↦ 2 ^ (2 ^ k)
  let δ : ℕ → ℝ := fun k ↦ 1 / ((4 * H k : ℕ) : ℝ)
  have hH_ge1 : ∀ k : ℕ, 1 ≤ H k := fun k ↦ Nat.one_le_pow _ 2 two_pos
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by
    dsimp only [δ]; have : (0 : ℝ) < (4 * H k : ℕ) := by exact_mod_cast (by have := hH_ge1 k; omega)
    positivity
  let S : ℕ → UnitAddTorus (Fin b) → ℝ := fun k α ↦
    ∑' h : Fin b → ℤ, if h = 0 then 0
      else trapezoidWeight (δ k) h * torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)
  have hS_nn : ∀ (k : ℕ) (α : UnitAddTorus (Fin b)) (h : Fin b → ℤ),
      0 ≤ if h = 0 then (0 : ℝ)
        else trapezoidWeight (δ k) h * torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j) := by
    intro k α h
    by_cases hh : h = 0
    · simp [hh]
    · simp only [hh, ↓reduceIte]
      exact mul_nonneg (trapezoidWeight_nonneg (hδ_pos k) h)
        (torusExpCap_nonneg (Nat.cast_nonneg _) _)
  have hS_sum : ∀ (k : ℕ) (α : UnitAddTorus (Fin b)),
      Summable (fun h : Fin b → ℤ ↦ if h = 0 then (0 : ℝ)
        else trapezoidWeight (δ k) h * torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)) := by
    intro k α
    have hW := (summable_and_tsum_trapezoidWeight (hδ_pos k) b).1
    refine Summable.of_nonneg_of_le (hS_nn k α) (fun h ↦ ?_) (hW.mul_right (H k : ℝ))
    by_cases hh : h = 0
    · simp only [hh, ↓reduceIte]
      exact mul_nonneg (trapezoidWeight_nonneg (hδ_pos k) 0) (Nat.cast_nonneg _)
    · simp only [hh, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (torusExpCap_le_left _ _)
        (trapezoidWeight_nonneg (hδ_pos k) h)
  let B : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (k - 1)) ^ (b + 2)
  let E : ℕ → Set (UnitAddTorus (Fin b)) := fun k ↦
    if k = 0 then ∅ else {α : UnitAddTorus (Fin b) | B k ≤ S k α}
  have hae : ∀ᵐ α : UnitAddTorus (Fin b), α ∉ limsup E atTop := by
    rw [ae_iff]; simp only [Classical.not_not]
    refine measure_limsup_atTop_eq_zero ?_
    let Kconst : ℝ := 2 * (7 : ℝ) ^ b * (2 : ℝ) ^ (b + 2)
    have hE_le : ∀ k : ℕ, volume (E k) ≤ ENNReal.ofReal (Kconst * (1 / 2 : ℝ) ^ k) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [E, Kconst]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hterm_meas : ∀ h : Fin b → ℤ, Measurable fun α : UnitAddTorus (Fin b) ↦
          ENNReal.ofReal (if h = 0 then 0 else
            trapezoidWeight (δ k) h * torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)) := by
        intro h
        by_cases hh : h = 0
        · simp [hh]
        · simp only [hh, ↓reduceIte]
          refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
          exact (measurable_torusExpCap _).comp
            (by have hcont : Continuous fun α : UnitAddTorus (Fin b) ↦ ∑ j : Fin b, h j • α j := by
                  fun_prop
                exact hcont.measurable)
      have hZ_eq : ∀ α : UnitAddTorus (Fin b), ENNReal.ofReal (S k α) =
          ∑' h : Fin b → ℤ, ENNReal.ofReal (if h = 0 then 0 else
            trapezoidWeight (δ k) h * torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)) := fun α ↦
        ENNReal.ofReal_tsum_of_nonneg (hS_nn k α) (hS_sum k α)
      have hS_meas : Measurable (fun α : UnitAddTorus (Fin b) ↦ ENNReal.ofReal (S k α)) := by
        rw [funext hZ_eq]
        exact Measurable.tsum hterm_meas
      have hlint : ∫⁻ α : UnitAddTorus (Fin b), ENNReal.ofReal (S k α) ≤
          ENNReal.ofReal ((2 * (7 : ℝ) ^ b) * ((2 : ℝ) ^ k) ^ (b + 1)) := by
        rw [funext hZ_eq, lintegral_tsum fun h ↦ (hterm_meas h).aemeasurable]
        have hW_all := summable_and_tsum_trapezoidWeight (hδ_pos k) b
        have hmode_le : ∀ h : Fin b → ℤ,
            (∫⁻ α : UnitAddTorus (Fin b), ENNReal.ofReal (if h = 0 then 0 else
              trapezoidWeight (δ k) h * torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j))) ≤
              ENNReal.ofReal (trapezoidWeight (δ k) h * (1 + Real.log (H k : ℝ))) := by
          intro h
          by_cases hh : h = 0
          · simp [hh]
          · simp only [hh, ↓reduceIte]
            have hSplit : ∀ α : UnitAddTorus (Fin b),
                ENNReal.ofReal (trapezoidWeight (δ k) h *
                  torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)) =
                  ENNReal.ofReal (trapezoidWeight (δ k) h) *
                    ENNReal.ofReal (torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)) :=
              fun _ ↦ ENNReal.ofReal_mul (trapezoidWeight_nonneg (hδ_pos k) h)
            simp_rw [hSplit]
            have hc : Continuous fun α : UnitAddTorus (Fin b) ↦ ∑ j : Fin b, h j • α j := by
              fun_prop
            have hm_torus : Measurable fun α : UnitAddTorus (Fin b) ↦
                ENNReal.ofReal (torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)) :=
              ((measurable_torusExpCap (H k : ℝ)).comp hc.measurable).ennreal_ofReal
            have hlin := lintegral_const_mul (μ := (volume : Measure (UnitAddTorus (Fin b))))
              (ENNReal.ofReal (trapezoidWeight (δ k) h)) hm_torus
            have hmp := (UnitAddTorus.measurePreserving_sum_zsmul hh).lintegral_comp
              (measurable_torusExpCap (H k : ℝ)).ennreal_ofReal
            have hmp' : (∫⁻ α : UnitAddTorus (Fin b),
                ENNReal.ofReal (torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j))) =
                ∫⁻ z : UnitAddCircle, ENNReal.ofReal (torusExpCap (H k : ℝ) z) := hmp
            change ∫⁻ α : UnitAddTorus (Fin b),
                ENNReal.ofReal (trapezoidWeight (δ k) h) *
                  ENNReal.ofReal (torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)) ≤ _
            rw [hlin, hmp', ENNReal.ofReal_mul (trapezoidWeight_nonneg (hδ_pos k) h)]
            exact mul_le_mul_right (lintegral_torusExpCap_le (by exact_mod_cast hH_ge1 k)) _
        calc (∑' h : Fin b → ℤ, ∫⁻ α : UnitAddTorus (Fin b), ENNReal.ofReal (if h = 0 then 0 else
              trapezoidWeight (δ k) h * torusExpCap (H k : ℝ) (∑ j : Fin b, h j • α j)))
            ≤ ∑' h : Fin b → ℤ,
                ENNReal.ofReal (trapezoidWeight (δ k) h * (1 + Real.log (H k : ℝ))) :=
              tsum_le_tsum hmode_le
          _ = ENNReal.ofReal ((∑' h : Fin b → ℤ, trapezoidWeight (δ k) h) *
                (1 + Real.log (H k : ℝ))) := by
              have hH1 : 0 ≤ 1 + Real.log (H k : ℝ) :=
                add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hH_ge1 k))
              rw [← ENNReal.ofReal_tsum_of_nonneg
                (fun h ↦ mul_nonneg (trapezoidWeight_nonneg (hδ_pos k) h) hH1)
                (hW_all.1.mul_right _), tsum_mul_right]
          _ ≤ ENNReal.ofReal ((2 * (7 : ℝ) ^ b) * ((2 : ℝ) ^ k) ^ (b + 1)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
                simpa using (pow_le_pow_right₀ one_le_two hk1)
              have hlogH : Real.log (H k : ℝ) ≤ (2 : ℝ) ^ k := by
                dsimp only [H]
                rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
                exact mul_le_of_le_one_right (by positivity) hlog2_le_one
              have h1log : 1 + Real.log (H k : ℝ) ≤ 2 * (2 : ℝ) ^ k := by linarith
              have hW1d : (∑' m : ℤ, trapezoidWeight1D (δ k) m) ≤ 7 * (2 : ℝ) ^ k := by
                have hM1 : 1 ≤ 4 * H k := by have := hH_ge1 k; omega
                have hle5 := tsum_trapezoidWeight1D_le hM1
                have h4H : ((4 * H k : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ k + 2) := by
                  dsimp only [H]; push_cast; rw [pow_add]; norm_num; ring
                have hlog4H : Real.log ((4 * H k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k + 2 := by
                  rw [h4H, Real.log_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
                  exact mul_le_of_le_one_right (by positivity) hlog2_le_one
                dsimp only [δ]
                linarith
              have hWb : (∑' h : Fin b → ℤ, trapezoidWeight (δ k) h) ≤ (7 * (2 : ℝ) ^ k) ^ b := by
                rw [hW_all.2]
                exact pow_le_pow_left₀
                  (tsum_nonneg fun m ↦ trapezoidWeight1D_nonneg (hδ_pos k) m) hW1d b
              calc (∑' h : Fin b → ℤ, trapezoidWeight (δ k) h) * (1 + Real.log (H k : ℝ))
                  ≤ (7 * (2 : ℝ) ^ k) ^ b * (2 * (2 : ℝ) ^ k) :=
                    mul_le_mul hWb h1log
                      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hH_ge1 k)))
                      (by positivity)
                _ = (2 * (7 : ℝ) ^ b) * ((2 : ℝ) ^ k) ^ (b + 1) := by rw [mul_pow, pow_succ]; ring
      dsimp only [E]; rw [ite_eq_right hk0]
      have hB_pos : 0 < B k := by dsimp only [B]; positivity
      have hset_eq : {α : UnitAddTorus (Fin b) | B k ≤ S k α} =
          {α : UnitAddTorus (Fin b) | ENNReal.ofReal (B k) ≤ ENNReal.ofReal (S k α)} := by
        ext α
        simp only [mem_ofPred_eq]
        exact ⟨ENNReal.ofReal_le_ofReal, fun h ↦ (ENNReal.ofReal_le_ofReal_iff
          (tsum_nonneg (hS_nn k α))).mp h⟩
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := (volume : Measure (UnitAddTorus (Fin b))))
        hS_meas.aemeasurable (ENNReal.ofReal (B k))
      rw [← hset_eq] at hmarkov
      have hne0 : ENNReal.ofReal (B k) ≠ 0 := (ENNReal.ofReal_pos.mpr hB_pos).ne'
      have hnetop : ENNReal.ofReal (B k) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)] at hmarkov
      refine hmarkov.trans ((ENNReal.div_le_div_right hlint _).trans ?_)
      rw [← ENNReal.ofReal_div_of_pos hB_pos]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
      dsimp only [B, Kconst]
      simp only [Nat.add_sub_cancel]
      have hpow_r : ((2 : ℝ) ^ (r + 1)) ^ (b + 1) / ((2 : ℝ) ^ r) ^ (b + 2) =
          (2 : ℝ) ^ (b + 1) * (1 / 2 : ℝ) ^ r := by
        rw [pow_succ (2 : ℝ) r, mul_pow, pow_succ ((2 : ℝ) ^ r) (b + 1)]
        have h2r_ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
        have h2r_b1 : (((2 : ℝ) ^ r) ^ (b + 1)) ≠ 0 := by positivity
        field_simp [h2r_ne, h2r_b1]; rw [one_div_pow]; field_simp [h2r_ne]
      calc 2 * (7 : ℝ) ^ b * ((2 : ℝ) ^ (r + 1)) ^ (b + 1) / ((2 : ℝ) ^ r) ^ (b + 2)
          = 2 * (7 : ℝ) ^ b * (((2 : ℝ) ^ (r + 1)) ^ (b + 1) / ((2 : ℝ) ^ r) ^ (b + 2)) :=
            mul_div_assoc _ _ _
        _ = 2 * (7 : ℝ) ^ b * ((2 : ℝ) ^ (b + 1) * (1 / 2 : ℝ) ^ r) := by rw [hpow_r]
        _ = 2 * (7 : ℝ) ^ b * (2 : ℝ) ^ (b + 2) * (1 / 2 : ℝ) ^ (r + 1) := by
            rw [pow_succ (2 : ℝ) (b + 1), pow_succ (1 / 2 : ℝ) r]; ring
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
    have hgeom : Summable (fun k : ℕ ↦ Kconst * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left Kconst
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp only [Kconst]; positivity) hgeom]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hae] with α hnot
  rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hnot
  obtain ⟨K₀, hK₀⟩ := hnot
  let M₀ : ℕ := H (max K₀ 1)
  let C : ℝ := ((M₀ : ℝ) + (b : ℝ) + 1) / (Real.log 2) ^ (b + 2)
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact div_pos (by positivity) (pow_pos hlog2_pos _)
  refine ⟨C, hC_pos, fun N hN2 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hN2)
  have hratio_ge1 : 1 ≤ (Real.log (N : ℝ) / Real.log 2) ^ (b + 2) :=
    one_le_pow₀ ((one_le_div hlog2_pos).mpr hlogN_ge)
  by_cases hNM₀ : N ≤ M₀
  · calc seqExtremeDiscrepancy (kroneckerSeq α) N
        ≤ 1 := seqExtremeDiscrepancy_le_one (kroneckerSeq α) N
      _ = (N : ℝ) * (N : ℝ)⁻¹ * 1 := by rw [mul_inv_cancel₀ hN_pos.ne', mul_one]
      _ ≤ (M₀ : ℝ) * (N : ℝ)⁻¹ * (Real.log (N : ℝ) / Real.log 2) ^ (b + 2) := by
          have hNM₀_R : (N : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hNM₀
          exact mul_le_mul (mul_le_mul_of_nonneg_right hNM₀_R (by positivity)) hratio_ge1
            zero_le_one (by positivity)
      _ ≤ C * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (b + 2) := by
          dsimp only [C]
          rw [div_pow]
          have hleM : (M₀ : ℝ) ≤ (M₀ : ℝ) + (b : ℝ) + 1 := by
            linarith [show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]
          calc (M₀ : ℝ) * (N : ℝ)⁻¹ * ((Real.log (N : ℝ)) ^ (b + 2) / (Real.log 2) ^ (b + 2))
              ≤ ((M₀ : ℝ) + (b : ℝ) + 1) * (N : ℝ)⁻¹ *
                  ((Real.log (N : ℝ)) ^ (b + 2) / (Real.log 2) ^ (b + 2)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hleM (by positivity)) (by positivity)
            _ = (((M₀ : ℝ) + (b : ℝ) + 1) / (Real.log 2) ^ (b + 2)) * (N : ℝ)⁻¹ *
                  (Real.log (N : ℝ)) ^ (b + 2) := by ring
  · let L : ℕ := Nat.log 2 N
    have hL_ge1 : 1 ≤ L := Nat.le_log_of_pow_le one_lt_two (by simpa using hN2)
    let r : ℕ := Nat.log 2 L
    let k : ℕ := r + 1
    have hk_pos : k ≠ 0 := Nat.succ_ne_zero r
    have hlow_N : 2 ^ (2 ^ r) ≤ N := by
      have h2r : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
      exact (Nat.pow_le_pow_right two_pos h2r).trans (Nat.pow_log_le_self 2 (by omega))
    have hup_N : N ≤ H k := by
      have hLr : L + 1 ≤ 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two L
      exact (Nat.lt_pow_succ_log_self one_lt_two N).le.trans (Nat.pow_le_pow_right two_pos hLr)
    have hk_gt : max K₀ 1 < k := by
      by_contra! hkle
      have hHk_le : H k ≤ M₀ :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hkle)
      omega
    have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ 1).trans hk_gt.le
    have hnotE := hK₀ k hk_ge_K₀
    dsimp only [E] at hnotE
    rw [ite_eq_right hk_pos, mem_ofPred_eq, not_le] at hnotE
    have h2r_le_log : (2 : ℝ) ^ r ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hpow_le : ((2 ^ (2 ^ r) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlow_N
      have hlog_le := Real.log_le_log (by positivity) hpow_le
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog_le
    have hBk_le : B k ≤ (Real.log (N : ℝ) / Real.log 2) ^ (b + 2) := by
      dsimp only [B, k]; rw [Nat.add_sub_cancel]
      exact pow_le_pow_left₀ (by positivity) h2r_le_log (b + 2)
    have hsmooth := linfExtremeDiscrepancy_kroneckerSeq_le_trapezoid_tsum (hδ_pos k) α N
    have htsum_le_S : (∑' h : Fin b → ℤ, if h = 0 then 0
        else trapezoidWeight (δ k) h *
          ‖∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier h (n • α)‖) ≤ S k α := by
      refine Summable.tsum_le_tsum (fun h ↦ ?_) ?_ (hS_sum k α)
      · by_cases hh : h = 0
        · simp [hh]
        · simp only [hh, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (norm_sum_mFourier_Icc_le_torusExpCap h α hup_N)
            (trapezoidWeight_nonneg (hδ_pos k) h)
      · refine Summable.of_nonneg_of_le (fun h ↦ by
          by_cases hh : h = 0
          · simp [hh]
          · simp only [hh, ↓reduceIte]; exact mul_nonneg (trapezoidWeight_nonneg (hδ_pos k) h)
              (norm_nonneg _)) (fun h ↦ ?_) (hS_sum k α)
        by_cases hh : h = 0
        · simp [hh]
        · simp only [hh, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (norm_sum_mFourier_Icc_le_torusExpCap h α hup_N)
            (trapezoidWeight_nonneg (hδ_pos k) h)
    have h2bNδ : 2 * (b : ℝ) * (N : ℝ) * δ k ≤ (b : ℝ) := by
      have hN_le_Hk : (N : ℝ) ≤ (H k : ℝ) := by exact_mod_cast hup_N
      have hHk_pos : (0 : ℝ) < (H k : ℝ) := by exact_mod_cast hH_ge1 k
      dsimp only [δ]
      rw [Nat.cast_mul, Nat.cast_ofNat]
      calc 2 * (b : ℝ) * (N : ℝ) * (1 / (4 * (H k : ℝ)))
          ≤ 2 * (b : ℝ) * (H k : ℝ) * (1 / (4 * (H k : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN_le_Hk (by positivity)) (by positivity)
        _ = (b : ℝ) / 2 := by field_simp [hHk_pos.ne']; ring
        _ ≤ (b : ℝ) := half_le_self (Nat.cast_nonneg b)
    have hlinf_le : linfExtremeDiscrepancy (seqPrefix (kroneckerSeq α) N) ≤
        ((b : ℝ) + 1) * (Real.log (N : ℝ) / Real.log 2) ^ (b + 2) := by
      have hb_le : (b : ℝ) ≤ (b : ℝ) * (Real.log (N : ℝ) / Real.log 2) ^ (b + 2) :=
        le_mul_of_one_le_right (Nat.cast_nonneg b) hratio_ge1
      linarith [hnotE.le]
    rw [seqExtremeDiscrepancy_def, div_eq_mul_inv]
    calc linfExtremeDiscrepancy (seqPrefix (kroneckerSeq α) N) * (N : ℝ)⁻¹
        ≤ (((b : ℝ) + 1) * (Real.log (N : ℝ) / Real.log 2) ^ (b + 2)) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hlinf_le (by positivity)
      _ ≤ C * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (b + 2) := by
          dsimp only [C]; rw [div_pow]
          have hle_num : (b : ℝ) + 1 ≤ (M₀ : ℝ) + (b : ℝ) + 1 := by
            linarith [show (0 : ℝ) ≤ (M₀ : ℝ) from Nat.cast_nonneg M₀]
          calc (((b : ℝ) + 1) * ((Real.log (N : ℝ)) ^ (b + 2) / (Real.log 2) ^ (b + 2))) *
                (N : ℝ)⁻¹
              ≤ (((M₀ : ℝ) + (b : ℝ) + 1) *
                  ((Real.log (N : ℝ)) ^ (b + 2) / (Real.log 2) ^ (b + 2))) * (N : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle_num (by positivity))
                  (inv_nonneg.mpr hN_pos.le)
            _ = (((M₀ : ℝ) + (b : ℝ) + 1) / (Real.log 2) ^ (b + 2)) * (N : ℝ)⁻¹ *
                  (Real.log (N : ℝ)) ^ (b + 2) := by ring

/-- Star-discrepancy counterpart of Schmidt's metric Kronecker discrepancy bound. -/
theorem ae_exists_seqStarDiscrepancy_kroneckerSeq_le {b : ℕ} :
    ∀ᵐ α : UnitAddTorus (Fin b), ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      seqStarDiscrepancy (kroneckerSeq α) N ≤
        C * (N : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ (b + 2) := by
  filter_upwards [ae_exists_seqExtremeDiscrepancy_kroneckerSeq_le (b := b)] with α ⟨C, hC, hα⟩
  exact ⟨C, hC, fun N hN ↦ (seqStarDiscrepancy_le_extreme _ N).trans (hα N hN)⟩

/-- For Haar almost every $\alpha \in \mathbb{T}^b$, the Kronecker sequence `kroneckerSeq α` is
uniformly distributed in $[0, 1]^b$. -/
theorem ae_isUniformlyDistributedCube_kroneckerSeq {b : ℕ} :
    ∀ᵐ α : UnitAddTorus (Fin b), IsUniformlyDistributedCube (kroneckerSeq α) := by
  filter_upwards [ae_exists_seqExtremeDiscrepancy_kroneckerSeq_le (b := b)] with α ⟨C, _, hα⟩
  rw [isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy]
  have hlim : Tendsto (fun N : ℕ ↦ C * ((Real.log (N : ℝ)) ^ (b + 2) / (N : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (b + 2) one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_mul, add_zero, mul_zero] using h0.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun N ↦ seqExtremeDiscrepancy_nonneg _ N) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (hα N hN).trans_eq (by ring)

end SchmidtMetricTheorem

end PaperLib.NumberTheory.Discrepancy
