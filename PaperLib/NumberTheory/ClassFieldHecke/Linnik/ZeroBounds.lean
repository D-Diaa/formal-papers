module

public import PaperLib.NumberTheory.ClassFieldHecke.Linnik.ContourBounds

/-!
# Critical-Strip Zero-Sum Bounds for Linnik's Theorem

We prove the far-left (`Re(ρ) < 1 - δ₀`) and near-right (`1 - δ₀ ≤ Re(ρ)`) critical-strip
zero-sum bounds, together with the ray-class family zero-count bridges and logarithmic bounds
used in Linnik's theorem over `ℚ`.

## Main declarations

- `TauCeti.LFunctions.farLeft_zeros_sum_le`,
  `TauCeti.LFunctions.nearRight_zeros_family_sum_le`: far-left and near-right critical-strip
  zero-sum bounds.
- `TauCeti.LFunctions.rayClassFamilyZeroCount_bound`,
  `TauCeti.LFunctions.rayClassFamilyZeroCountExcept_bound`,
  `TauCeti.LFunctions.min_one_log_mul_le`: zero-count bridges and elementary logarithmic bounds.
-/

public noncomputable section

open Complex Filter Real Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators

namespace TauCeti.LFunctions

/-! ### Section 1: Zero-Count Helpers and Far-Left Zero-Sum Bound -/

private lemma isBounded_criticalHorizontalBand_aux (t T : ℝ) :
    Bornology.IsBounded (criticalHorizontalBand t T) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1 + |t| + max T 0, fun z hz ↦ ?_⟩
  rw [mem_criticalHorizontalBand_iff] at hz; rw [Metric.mem_closedBall, dist_zero_right]
  have him : |z.im| ≤ |t| + max T 0 := by
    linarith [show |z.im| ≤ |z.im - t| + |t| by simpa using abs_add_le (z.im - t) t,
      hz.2.2, le_max_left T 0]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_pos hz.1]; linarith [hz.2.1])

private lemma sum_nat_analyticOrderNatAt_le_zeroCount {d : ℕ} (hd : d ≠ 0)
    (χ : RayClassCharacter (ratModulus d hd)) {R : Set ℂ} (hRb : Bornology.IsBounded R)
    (F : Finset ℂ) (hFR : ∀ ρ ∈ F, ρ ∈ R) (hF1 : ∀ ρ ∈ F, ρ ≠ 1) :
    (∑ ρ ∈ F, analyticOrderNatAt (rayClassHeckeL χ) ρ) ≤
      TauCeti.zeroCount (rayClassHeckeL χ) Set.univ R := by
  classical
  have hfin : (R ∩ Function.support
      (fun z ↦ (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ z).toNat)).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support (f := rayClassHeckeL χ) hRb (subset_univ _))
  rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin]
  have hsub : F.filter (fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0) ⊆ hfin.toFinset := by
    intro ρ hρ; rw [Finset.mem_filter] at hρ; rw [hfin.mem_toFinset]
    refine ⟨hFR ρ hρ.1, ?_⟩
    rw [Function.mem_support, divisor_toNat_rayClassHeckeL χ (hF1 ρ hρ.1)]
    exact hρ.2
  calc ∑ ρ ∈ F, analyticOrderNatAt (rayClassHeckeL χ) ρ
      = ∑ ρ ∈ F.filter (fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0),
          (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun ρ hρ ↦ by
          by_cases h : analyticOrderNatAt (rayClassHeckeL χ) ρ = 0
          · simp [h]
          · simp [h, divisor_toNat_rayClassHeckeL χ (hF1 ρ hρ)]
    _ ≤ ∑ ρ ∈ hfin.toFinset, (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _

private lemma tsum_rpow_neg_two_succ_le :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ)) ≤ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) fun N ↦ ?_
  rcases N with _ | _ | m
  · simp
  · simp
  · suffices h : ∑ n ∈ Finset.range (m + 2), ((n : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 - ((m : ℝ) + 2)⁻¹ by
      linarith [show (0 : ℝ) ≤ ((m : ℝ) + 2)⁻¹ by positivity]
    induction m with
    | zero => simp [Finset.sum_range_succ]; norm_num
    | succ r ihr =>
      rw [Finset.sum_range_succ]
      have hr : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      have hr1 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
      have hterm : (((r + 2 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) ≤ ((r : ℝ) + 2)⁻¹ - ((r : ℝ) + 3)⁻¹ := by
        rw [show (((r + 2 : ℕ) : ℝ) + 1) = (r : ℝ) + 3 by push_cast; ring,
          show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr1.le, Real.rpow_natCast,
          inv_sub_inv hr.ne' hr1.ne', div_eq_mul_inv, show (r : ℝ) + 3 - ((r : ℝ) + 2) = 1 by ring,
          one_mul]
        exact inv_anti₀ (mul_pos hr hr1) (by nlinarith)
      rw [show (((r + 1 : ℕ) : ℝ) + 2) = (r : ℝ) + 3 by push_cast; ring]; linarith

private lemma farLeft_low_zeros_sum_le {d ℓ : ℕ} (hd : d ≠ 0) (hℓ : 4 ≤ ℓ)
    {C_LO δ₀ x : ℝ} (hCLO : 0 < C_LO) (hx : Real.exp (2 * (ℓ : ℝ)) ≤ x)
    (hlogd_ge : (1 / 2 : ℝ) ≤ Real.log (d : ℝ)) (χ : RayClassCharacter (ratModulus d hd))
    (hbandχ : ∀ t : ℝ, (rayClassBandZeroCount χ t 1 : ℝ) ≤
      C_LO * (Real.log (d : ℝ) + Real.log (|t| + 3)))
    (S_low : Finset ℂ) (hS : ∀ ρ ∈ S_low, ρ ∈ criticalStrip ∧ ρ.re < 1 - δ₀ ∧ |ρ.im| ≤ 1) :
    (∑ ρ ∈ S_low, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) ≤
      (5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ * x ^ (-δ₀) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re : ℝ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  have hF_ge := bilatLaplace_linnikWeight_neg_log_re_ge (ℓ := ℓ) (by omega) hx
  have h4 : x ≤ (Real.log x / (ℓ : ℝ)) ^ ℓ *
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re := by
    have hmul := mul_le_mul_of_nonneg_left hF_ge (by positivity : 0 ≤ (Real.log x / (ℓ : ℝ)) ^ ℓ)
    rw [← mul_assoc, ← mul_pow, show (Real.log x / (ℓ : ℝ)) * ((ℓ : ℝ) / Real.log x) = 1 by
      field_simp [hlogx_pos.ne', hℓpos.ne'], one_pow, one_mul] at hmul
    exact hmul
  have hcnt_low : (∑ ρ ∈ S_low, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
      5 * C_LO * Real.log (d : ℝ) := by
    have hnat : (∑ ρ ∈ S_low, analyticOrderNatAt (rayClassHeckeL χ) ρ) ≤
        rayClassBandZeroCount χ 0 1 := by
      rw [rayClassBandZeroCount_def]
      refine sum_nat_analyticOrderNatAt_le_zeroCount hd χ
        (isBounded_criticalHorizontalBand_aux 0 1) S_low (fun ρ hρ ↦ ?_) fun ρ hρ h1 ↦ by
          have := ((mem_criticalStrip_iff ρ).mp (hS ρ hρ).1).2
          rw [h1] at this; norm_num at this
      have hmem := (mem_criticalStrip_iff ρ).mp (hS ρ hρ).1
      rw [mem_criticalHorizontalBand_iff, sub_zero]
      exact ⟨hmem.1, hmem.2, (hS ρ hρ).2.2⟩
    have hb0 := hbandχ 0; rw [abs_zero, zero_add] at hb0
    have hlog3 : Real.log 3 ≤ 4 * Real.log (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hcast : (∑ ρ ∈ S_low, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
        (rayClassBandZeroCount χ 0 1 : ℝ) := by exact_mod_cast hnat
    calc (∑ ρ ∈ S_low, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ))
        ≤ C_LO * (Real.log (d : ℝ) + Real.log 3) := hcast.trans hb0
      _ ≤ C_LO * (5 * Real.log (d : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hCLO.le
      _ = 5 * C_LO * Real.log (d : ℝ) := by ring
  calc ∑ ρ ∈ S_low, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖
      ≤ (∑ ρ ∈ S_low, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) *
          ((Real.log x / (ℓ : ℝ)) ^ ℓ * x ^ (-δ₀) *
            (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hmem := hS ρ hρ; rw [mem_criticalStrip_iff] at hmem
        rw [norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc ‖bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖
            ≤ x ^ (-δ₀) * x :=
              ((norm_bilatLaplace_linnikWeight_neg_mul_log_le_rpow (ℓ := ℓ) (by omega) hx1
                hmem.1.1.le).trans (Real.rpow_le_rpow_of_exponent_le hx1.le hmem.2.1.le)).trans_eq
                (by rw [← Real.rpow_add_one hxpos.ne', show -δ₀ + 1 = 1 - δ₀ by ring])
          _ ≤ x ^ (-δ₀) * ((Real.log x / (ℓ : ℝ)) ^ ℓ *
              (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) :=
              mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hxpos.le _)
          _ = _ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcnt_low (by positivity)).trans_eq (by ring)

private lemma farLeft_hi_slice_zeros_sum_le {d ℓ : ℕ} (hd : d ≠ 0) (hℓ : 4 ≤ ℓ)
    {C_LO δ₀ x : ℝ} (hCLO : 0 < C_LO) (hx : Real.exp (2 * (ℓ : ℝ)) ≤ x)
    (hlogd_ge : (1 / 2 : ℝ) ≤ Real.log (d : ℝ)) (χ : RayClassCharacter (ratModulus d hd))
    (hbandχ : ∀ t : ℝ, (rayClassBandZeroCount χ t 1 : ℝ) ≤
      C_LO * (Real.log (d : ℝ) + Real.log (|t| + 3)))
    (n : ℕ) (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ criticalStrip ∧ ρ.re < 1 - δ₀ ∧
      (n : ℝ) + 1 ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 2) :
    (∑ ρ ∈ T, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) ≤
      (40 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ) * x ^ (-δ₀) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) * ((n : ℝ) + 1) ^ (-2 : ℝ) := by
  classical
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let Tpos := T.filter fun ρ : ℂ ↦ 0 ≤ ρ.im
  let Tneg := T.filter fun ρ : ℂ ↦ ¬ 0 ≤ ρ.im
  have hcnt_pos : (∑ ρ ∈ Tpos, analyticOrderNatAt (rayClassHeckeL χ) ρ) ≤
      rayClassBandZeroCount χ ((n : ℝ) + 1) 1 := by
    rw [rayClassBandZeroCount_def]
    refine sum_nat_analyticOrderNatAt_le_zeroCount hd χ
      (isBounded_criticalHorizontalBand_aux _ 1) Tpos (fun ρ hρ ↦ ?_) fun ρ hρ h1 ↦ by
        have := ((mem_criticalStrip_iff ρ).mp (hT ρ (Finset.mem_filter.mp hρ).1).1).2
        rw [h1] at this; norm_num at this
    have ⟨hρT, him0⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hcs, _, him_lo, him_hi⟩ := hT ρ hρT
    rw [mem_criticalStrip_iff] at hcs; rw [abs_of_nonneg him0] at him_lo him_hi
    rw [mem_criticalHorizontalBand_iff, abs_le]; exact ⟨hcs.1, hcs.2, by linarith, by linarith⟩
  have hcnt_neg : (∑ ρ ∈ Tneg, analyticOrderNatAt (rayClassHeckeL χ) ρ) ≤
      rayClassBandZeroCount χ (-((n : ℝ) + 1)) 1 := by
    rw [rayClassBandZeroCount_def]
    refine sum_nat_analyticOrderNatAt_le_zeroCount hd χ
      (isBounded_criticalHorizontalBand_aux _ 1) Tneg (fun ρ hρ ↦ ?_) fun ρ hρ h1 ↦ by
        have := ((mem_criticalStrip_iff ρ).mp (hT ρ (Finset.mem_filter.mp hρ).1).1).2
        rw [h1] at this; norm_num at this
    have ⟨hρT, him0⟩ := Finset.mem_filter.mp hρ; push Not at him0
    obtain ⟨hcs, _, him_lo, him_hi⟩ := hT ρ hρT
    rw [mem_criticalStrip_iff] at hcs; rw [abs_of_neg him0] at him_lo him_hi
    rw [mem_criticalHorizontalBand_iff, abs_le]; exact ⟨hcs.1, hcs.2, by linarith, by linarith⟩
  have hcnt_tot : (∑ ρ ∈ T, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
      40 * C_LO * Real.log (d : ℝ) * ((n : ℝ) + 1) ^ (2 : ℝ) := by
    have hcast : (∑ ρ ∈ T, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
        (rayClassBandZeroCount χ ((n : ℝ) + 1) 1 : ℝ) +
        (rayClassBandZeroCount χ (-((n : ℝ) + 1)) 1 : ℝ) := by
      rw [← Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not T (fun ρ : ℂ ↦ 0 ≤ ρ.im),
        Nat.cast_add]
      exact add_le_add (Nat.cast_le.mpr hcnt_pos) (Nat.cast_le.mpr hcnt_neg)
    have hb_pos := hbandχ ((n : ℝ) + 1); have hb_neg := hbandχ (-((n : ℝ) + 1))
    rw [abs_neg] at hb_neg; rw [abs_of_pos hn1_pos] at hb_pos hb_neg
    have hsq : ((n : ℝ) + 1) ^ (2 : ℝ) = ((n : ℝ) + 1) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1bd : Real.log (d : ℝ) + Real.log ((n : ℝ) + 1 + 3) ≤
        20 * Real.log (d : ℝ) * ((n : ℝ) + 1) ^ (2 : ℝ) := by
      rw [hsq]
      have hlog_n := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 + 3)
      have hsq1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hsq2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [hlogd_ge, hsq1, hsq2]
    exact (hcast.trans (add_le_add hb_pos hb_neg)).trans <| by
      nlinarith [mul_le_mul_of_nonneg_left h1bd hCLO.le]
  calc ∑ ρ ∈ T, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖
      ≤ (∑ ρ ∈ T, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) *
          ((4 : ℝ) ^ ℓ * ((n : ℝ) + 1) ^ (-4 : ℝ) * x ^ (-δ₀) *
            (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        obtain ⟨hcs, hre, him_lo, _⟩ := hT ρ hρ; rw [mem_criticalStrip_iff] at hcs
        have hnorm_ge : (n : ℝ) + 1 ≤ ‖ρ‖ := him_lo.trans (Complex.abs_im_le_norm ρ)
        have hρ0 : ρ ≠ 0 := norm_pos_iff.mp (hn1_pos.trans_le hnorm_ge)
        rw [norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hpow_n : ‖ρ‖ ^ (-(ℓ : ℝ)) ≤ ((n : ℝ) + 1) ^ (-4 : ℝ) :=
          (Real.rpow_le_rpow_of_nonpos hn1_pos hnorm_ge
            (neg_nonpos.mpr (Nat.cast_nonneg ℓ))).trans
            (Real.rpow_le_rpow_of_exponent_le hn1_ge1
              (by exact_mod_cast (by omega : -(ℓ : ℤ) ≤ -4)))
        exact (norm_bilatLaplace_linnikWeight_neg_mul_log_le_ratio (ℓ := ℓ) (by omega) hx
          hcs.1.le hρ0).trans <| mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hpow_n (by positivity))
              (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
              (Real.rpow_nonneg hxpos.le _) (by positivity)) hF_pos.le
    _ ≤ (40 * C_LO * Real.log (d : ℝ) * ((n : ℝ) + 1) ^ (2 : ℝ)) *
          ((4 : ℝ) ^ ℓ * ((n : ℝ) + 1) ^ (-4 : ℝ) * x ^ (-δ₀) *
            (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) :=
        mul_le_mul_of_nonneg_right hcnt_tot (by positivity)
    _ = (40 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ) * x ^ (-δ₀) *
          (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) *
          (((n : ℝ) + 1) ^ (2 : ℝ) * ((n : ℝ) + 1) ^ (-4 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn1_pos]; norm_num

/-- Bound on the contribution of critical-strip zeros with `Re(ρ) < 1 - δ₀` for a single
character. -/
theorem farLeft_zeros_sum_le {d ℓ : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d) (hℓ : 4 ≤ ℓ)
    {C_LO δ₀ x : ℝ} (hCLO : 0 < C_LO) (hx : Real.exp (2 * (ℓ : ℝ)) ≤ x)
    (hband : ∀ (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ),
      (rayClassBandZeroCount χ t 1 : ℝ) ≤
        C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
            (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
          (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3)))
    (χ : RayClassCharacter (ratModulus d hd)) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ criticalStrip ∧ ρ.re < 1 - δ₀) :
    (∑ ρ ∈ S, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) ≤
      (5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ +
        80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * x ^ (-δ₀) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re := by
  classical
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  have hlogd_ge : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hd2)]
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  have hband' (ψ : RayClassCharacter (ratModulus d hd)) (t : ℝ) :
      (rayClassBandZeroCount ψ t 1 : ℝ) ≤ C_LO * (Real.log (d : ℝ) + Real.log (|t| + 3)) := by
    have hb := hband ψ t
    rw [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, one_mul,
      Module.finrank_self, Nat.cast_one, one_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (Real.log_le_log (Nat.cast_pos.mpr <| Nat.one_le_iff_ne_zero.mpr <|
        mt Ideal.absNorm_eq_zero_iff.mp
          (PrimitiveRayClassCharacter.of ψ).conductor.finitePart_ne_zero)
        (Nat.cast_le.mpr (absNorm_conductor_of_le_ratModulus hd ψ))) _) hCLO.le)
  let S_low := S.filter fun ρ : ℂ ↦ |ρ.im| ≤ 1
  let S_hi := S.filter fun ρ : ℂ ↦ ¬ |ρ.im| ≤ 1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ ↦ |ρ.im| ≤ 1)]
  have hlow_bd := farLeft_low_zeros_sum_le hd hℓ hCLO hx hlogd_ge χ (hband' χ) S_low
    fun ρ hρ ↦ by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hρ; exact ⟨(hS ρ h1).1, (hS ρ h1).2, h2⟩
  have hhi_bd : (∑ ρ ∈ S_hi, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) ≤
      80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ) * x ^ (-δ₀) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re := by
    let K_hi : ℝ := 40 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ) * x ^ (-δ₀) *
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re
    have hK_nn : 0 ≤ K_hi := by dsimp only [K_hi]; positivity
    have hB_sum : Summable (fun n : ℕ ↦ K_hi * ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
      (((summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) 1).mpr
        ((Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num))).congr fun n ↦ by
          rw [Nat.cast_add, Nat.cast_one, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]).mul_left K_hi
    let g : ℂ → ℕ := fun ρ ↦ ⌊|ρ.im| - 1⌋₊
    set N : ℕ := S_hi.sup g
    rw [← Finset.sum_fiberwise_of_maps_to (s := S_hi) (t := Finset.range (N + 1)) (g := g)
      fun ρ hρ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := g) hρ))]
    calc ∑ n ∈ Finset.range (N + 1), ∑ ρ ∈ S_hi.filter (fun ρ ↦ g ρ = n), _
        ≤ ∑ n ∈ Finset.range (N + 1), K_hi * ((n : ℝ) + 1) ^ (-2 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ farLeft_hi_slice_zeros_sum_le hd hℓ hCLO hx hlogd_ge
            χ (hband' χ) n _ fun ρ hρ ↦ by
              have ⟨hρS, hg⟩ := Finset.mem_filter.mp hρ
              have ⟨hρS0, him_gt⟩ := Finset.mem_filter.mp hρS; push Not at him_gt
              refine ⟨(hS ρ hρS0).1, (hS ρ hρS0).2, ?_, ?_⟩
              · have hfl : (n : ℝ) ≤ |ρ.im| - 1 := by
                  simpa [g, hg] using Nat.floor_le (by linarith : 0 ≤ |ρ.im| - 1)
                linarith
              · have hlt : |ρ.im| - 1 < (n : ℝ) + 1 := by
                  simpa [g, hg] using Nat.lt_floor_add_one (|ρ.im| - 1)
                linarith
      _ ≤ ∑' n : ℕ, K_hi * ((n : ℝ) + 1) ^ (-2 : ℝ) :=
          hB_sum.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = K_hi * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) := tsum_mul_left
      _ ≤ K_hi * 2 := mul_le_mul_of_nonneg_left tsum_rpow_neg_two_succ_le hK_nn
      _ = _ := by dsimp only [K_hi]; ring
  linarith

/-! ### Section 2: Near-Right Dyadic Zero-Density Sum Bound -/

private noncomputable def dyadicHeightIdx (ρ : ℂ) : ℕ :=
  if |ρ.im| ≤ 1 then 0 else Nat.log 2 ⌈|ρ.im|⌉₊ + 1

private lemma abs_im_le_pow_dyadicHeightIdx (ρ : ℂ) :
    |ρ.im| ≤ (2 : ℝ) ^ (dyadicHeightIdx ρ) := by
  dsimp only [dyadicHeightIdx]; split_ifs with h1
  · simpa using h1
  · exact (Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) ⌈|ρ.im|⌉₊).le)

private lemma pow_dyadicHeightIdx_div_four_le_norm {δ₀ : ℝ} (hδ₀_half : δ₀ < 1 / 2) (ρ : ℂ)
    (hre : 1 - δ₀ ≤ ρ.re) : (2 : ℝ) ^ (dyadicHeightIdx ρ) / 4 ≤ ‖ρ‖ := by
  dsimp only [dyadicHeightIdx]; split_ifs with h1
  · have hre_le : ρ.re ≤ ‖ρ‖ := (le_abs_self ρ.re).trans (Complex.abs_re_le_norm ρ)
    norm_num; linarith
  · push Not at h1
    have hceil_pos : ⌈|ρ.im|⌉₊ ≠ 0 := fun h0 ↦ by
      have := Nat.le_ceil |ρ.im|; rw [h0, Nat.cast_zero] at this; linarith
    have hpow_le : (2 : ℝ) ^ Nat.log 2 ⌈|ρ.im|⌉₊ ≤ (⌈|ρ.im|⌉₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hceil_pos
    rw [pow_succ']
    linarith [Nat.ceil_lt_add_one (abs_nonneg ρ.im), Complex.abs_im_le_norm ρ]

private lemma nearRight_band_slice_sum_le {d ℓ m k : ℕ} (hd : d ≠ 0)
    {δ₀ C_ZDE c_ZDE L μ u0 : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2)
    (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE) (hℓ : 4 ≤ ℓ) (hℓ_ge : c_ZDE * δ₀ + 2 ≤ (ℓ : ℝ))
    (hL : 2 * c_ZDE + 2 ≤ L) (hμ_pos : 0 < μ) (hd4 : 4 ≤ (d : ℝ))
    (hx_ge : Real.exp (2 * (ℓ : ℝ)) ≤ (d : ℝ) ^ L) (hu0_nn : 0 ≤ u0)
    (F H : RayClassCharacter (ratModulus d hd) → Finset ℂ)
    (hZDE_fam : ∀ (σ T : ℝ) (G : RayClassCharacter (ratModulus d hd) → Finset ℂ),
      1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T → (∀ χ, G χ ⊆ F χ) →
      (∀ χ, ∀ ρ ∈ G χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      (∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ G χ, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
        C_ZDE * μ * T * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)))
    (hF_mem : ∀ χ, ∀ ρ ∈ F χ, ρ ∈ criticalStrip ∧ 1 - δ₀ ≤ ρ.re)
    (hH : ∀ χ, ∀ ρ ∈ H χ, ρ ∈ F χ ∧ dyadicHeightIdx ρ = m ∧
      0 < analyticOrderNatAt (rayClassHeckeL χ) ρ ∧ u0 ≤ 1 - ρ.re ∧
      ⌊((1 - ρ.re) - u0) / (Real.log (d : ℝ))⁻¹⌋₊ = k) :
    (∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ H χ, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log ((d : ℝ) ^ L) : ℂ))‖) ≤
      C_ZDE * μ * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
        Real.exp (-((L - c_ZDE) * Real.log (d : ℝ) * u0)) *
        ((1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ k) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re := by
  set x : ℝ := (d : ℝ) ^ L
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx_ge
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  by_cases hempty : ∀ χ, H χ = ∅
  · simp only [hempty, Finset.sum_empty, Finset.sum_const_zero]; positivity
  set Δ : ℝ := (Real.log (d : ℝ))⁻¹
  have hΔ_pos : 0 < Δ := inv_pos.mpr hlogd_pos
  set T : ℝ := (2 : ℝ) ^ m
  have hT_ge1 : (1 : ℝ) ≤ T := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hT_pos : 0 < T := by positivity
  set u_lo : ℝ := u0 + (k : ℝ) * Δ
  set u_hi : ℝ := min δ₀ (u0 + ((k : ℝ) + 1) * Δ)
  have hu_hi_pos : 0 < u_hi := lt_min hδ₀_pos (by positivity)
  have hu_hi_le_δ₀ : u_hi ≤ δ₀ := min_le_left _ _
  have hu_hi_le_top : u_hi ≤ u_lo + Δ := (min_le_right _ _).trans_eq (by dsimp [u_lo]; ring)
  set σ : ℝ := 1 - u_hi
  have hH_box : ∀ χ, ∀ ρ ∈ H χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T := fun χ ρ hρ ↦ by
    obtain ⟨hρF, hm_eq, _, _, hρ_k⟩ := hH χ ρ hρ
    have hinfo := hF_mem χ ρ hρF
    refine ⟨hinfo.1, ?_, by simpa [T, hm_eq] using abs_im_le_pow_dyadicHeightIdx ρ⟩
    have hlt : ((1 - ρ.re) - u0) / Δ < (k : ℝ) + 1 := by
      rw [← hρ_k]; exact Nat.lt_floor_add_one (((1 - ρ.re) - u0) / Δ)
    have hmul := (div_lt_iff₀ hΔ_pos).mp hlt
    linarith [le_min (by linarith [hinfo.2] : 1 - ρ.re ≤ δ₀)
      (by linarith : 1 - ρ.re ≤ u0 + ((k : ℝ) + 1) * Δ)]
  have htot_cnt := hZDE_fam σ T H (by linarith) (by linarith) hT_ge1
    (fun χ ρ hρ ↦ (hH χ ρ hρ).1) hH_box
  rw [show 1 - σ = u_hi by dsimp only [σ]; ring] at htot_cnt
  have hT_comb : T * T ^ (c_ZDE * u_hi) * T ^ (-(ℓ : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
    have h1 : T * T ^ (c_ZDE * u_hi) * T ^ (-(ℓ : ℝ)) = T ^ (-(ℓ : ℝ) + c_ZDE * u_hi + 1) := by
      rw [mul_comm T, ← Real.rpow_add_one hT_pos.ne', ← Real.rpow_add hT_pos]; congr 1; ring
    have hle1 : T ^ (-(ℓ : ℝ) + c_ZDE * u_hi + 1) ≤ T ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by nlinarith)
    rw [h1]
    exact hle1.trans_eq (by dsimp only [T]; rw [Real.rpow_neg_one, one_div, inv_pow])
  have hd_comb : (d : ℝ) ^ (c_ZDE * u_hi) * x ^ (-u_lo) ≤
      Real.exp c_ZDE * Real.exp (-((L - c_ZDE) * Real.log (d : ℝ) * u0)) * ((1 / 2 : ℝ) ^ k) := by
    rw [show x ^ (-u_lo) = (d : ℝ) ^ (-(L * u_lo)) by
      dsimp only [x]; rw [← Real.rpow_mul hd_pos.le]; congr 1; ring, ← Real.rpow_add hd_pos]
    have hstep1 : (d : ℝ) ^ (c_ZDE * u_hi + -(L * u_lo)) ≤
        Real.exp (c_ZDE - (L - c_ZDE) * Real.log (d : ℝ) * u0 - (L - c_ZDE) * (k : ℝ)) := by
      have hexp : c_ZDE * u_hi + -(L * u_lo) ≤
          c_ZDE * Δ - (L - c_ZDE) * u0 - (L - c_ZDE) * ((k : ℝ) * Δ) := by
        have : u_lo = u0 + (k : ℝ) * Δ := rfl; nlinarith
      calc (d : ℝ) ^ (c_ZDE * u_hi + -(L * u_lo))
          ≤ (d : ℝ) ^ (c_ZDE * Δ - (L - c_ZDE) * u0 - (L - c_ZDE) * ((k : ℝ) * Δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = Real.exp (c_ZDE - (L - c_ZDE) * Real.log (d : ℝ) * u0 - (L - c_ZDE) * (k : ℝ)) := by
            rw [Real.rpow_def_of_pos hd_pos]; congr 1
            have hlΔ : Real.log (d : ℝ) * Δ = 1 := mul_inv_cancel₀ hlogd_pos.ne'
            linear_combination c_ZDE * hlΔ - (L - c_ZDE) * (k : ℝ) * hlΔ
    have hk_exp : Real.exp (-((L - c_ZDE) * (k : ℝ))) ≤ (1 / 2 : ℝ) ^ k :=
      (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])).trans <|
        (show Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k by
          rw [← Real.exp_nat_mul]; congr 1; ring).trans_le <|
        pow_le_pow_left₀ (Real.exp_nonneg _) (by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num : (0 : ℝ) < 2)
            (by linarith [Real.add_one_le_exp (1 : ℝ)])) k
    have hsplit_exp :
        Real.exp (c_ZDE - (L - c_ZDE) * Real.log (d : ℝ) * u0 - (L - c_ZDE) * (k : ℝ)) =
          Real.exp c_ZDE * Real.exp (-((L - c_ZDE) * Real.log (d : ℝ) * u0)) *
            Real.exp (-((L - c_ZDE) * (k : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
    exact hstep1.trans (hsplit_exp.trans_le (mul_le_mul_of_nonneg_left hk_exp (by positivity)))
  calc (∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ H χ, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖)
      ≤ (∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ H χ, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) *
          ((16 : ℝ) ^ ℓ * T ^ (-(ℓ : ℝ)) * x ^ (-u_lo) *
            (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun χ _ ↦ Finset.sum_le_sum fun ρ hρ ↦ ?_
        obtain ⟨hρF, hm_eq, _, hu0_le, hρ_k⟩ := hH χ ρ hρ
        have hinfo := hF_mem χ ρ hρF
        have hu_lo_le : u_lo ≤ 1 - ρ.re := by
          have hfl : (k : ℝ) ≤ ((1 - ρ.re) - u0) / Δ := by
            rw [← hρ_k]; exact Nat.floor_le (div_nonneg (by linarith) hΔ_pos.le)
          have := (le_div_iff₀ hΔ_pos).mp hfl
          dsimp only [u_lo]; linarith
        have hnorm_ge : T / 4 ≤ ‖ρ‖ := by
          simpa [T, hm_eq] using pow_dyadicHeightIdx_div_four_le_norm hδ₀_half ρ hinfo.2
        have hρ0 : ρ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnorm_ge)
        rw [norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hnorm_pow : ‖ρ‖ ^ (-(ℓ : ℝ)) ≤ (4 : ℝ) ^ ℓ * T ^ (-(ℓ : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge
            (neg_nonpos.mpr (Nat.cast_nonneg ℓ))).trans_eq
            (by rw [div_eq_mul_inv, Real.mul_rpow hT_pos.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
              Real.rpow_natCast, mul_comm])
        have hx_le : x ^ (-(1 - ρ.re)) ≤ x ^ (-u_lo) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        exact ((norm_bilatLaplace_linnikWeight_neg_mul_log_le_ratio (ℓ := ℓ) (by omega) hx_ge
          ((mem_criticalStrip_iff ρ).mp hinfo.1).1.le hρ0).trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hnorm_pow (by positivity))
            hx_le (Real.rpow_nonneg hxpos.le _) (by positivity)) hF_pos.le).trans_eq <| by
              rw [show (16 : ℝ) ^ ℓ = (4 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ by
                rw [← mul_pow]; norm_num]; ring
    _ ≤ C_ZDE * μ * (16 : ℝ) ^ ℓ * ((d : ℝ) ^ (c_ZDE * u_hi) * x ^ (-u_lo)) *
          (T * T ^ (c_ZDE * u_hi) * T ^ (-(ℓ : ℝ))) *
          (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
        (mul_le_mul_of_nonneg_right htot_cnt (by positivity)).trans_eq <| by
          rw [Real.mul_rpow hd_pos.le hT_pos.le]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hd_comb (by positivity))
        hT_comb (by positivity) (by positivity)) hF_pos.le).trans_eq (by ring)

private lemma nearRight_band_sum_le {d ℓ m : ℕ} (hd : d ≠ 0)
    {δ₀ C_ZDE c_ZDE L μ u0 : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2)
    (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE) (hℓ : 4 ≤ ℓ) (hℓ_ge : c_ZDE * δ₀ + 2 ≤ (ℓ : ℝ))
    (hL : 2 * c_ZDE + 2 ≤ L) (hμ_pos : 0 < μ) (hd4 : 4 ≤ (d : ℝ))
    (hx_ge : Real.exp (2 * (ℓ : ℝ)) ≤ (d : ℝ) ^ L) (hu0_nn : 0 ≤ u0)
    (F G : RayClassCharacter (ratModulus d hd) → Finset ℂ)
    (hZDE_fam : ∀ (σ T : ℝ) (G : RayClassCharacter (ratModulus d hd) → Finset ℂ),
      1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T → (∀ χ, G χ ⊆ F χ) →
      (∀ χ, ∀ ρ ∈ G χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      (∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ G χ, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
        C_ZDE * μ * T * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)))
    (hF_mem : ∀ χ, ∀ ρ ∈ F χ, ρ ∈ criticalStrip ∧ 1 - δ₀ ≤ ρ.re)
    (hG : ∀ χ, ∀ ρ ∈ G χ, ρ ∈ F χ ∧ dyadicHeightIdx ρ = m ∧
      (0 < analyticOrderNatAt (rayClassHeckeL χ) ρ → u0 ≤ 1 - ρ.re)) :
    (∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ G χ, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log ((d : ℝ) ^ L) : ℂ))‖) ≤
      2 * C_ZDE * μ * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
        Real.exp (-((L - c_ZDE) * Real.log (d : ℝ) * u0)) * ((1 / 2 : ℝ) ^ m) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re := by
  classical
  set x : ℝ := (d : ℝ) ^ L
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx_ge
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  let vIdx : ℂ → ℕ := fun ρ ↦ ⌊((1 - ρ.re) - u0) / (Real.log (d : ℝ))⁻¹⌋₊
  let Gpos : RayClassCharacter (ratModulus d hd) → Finset ℂ :=
    fun χ ↦ (G χ).filter fun ρ ↦ 0 < analyticOrderNatAt (rayClassHeckeL χ) ρ
  have hdrop : (∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ G χ, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) =
      ∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ Gpos χ, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖ :=
    Finset.sum_congr rfl fun χ _ ↦
      (Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot ↦ by
        simp [Nat.eq_zero_of_not_pos fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hρ, hpos⟩)]).symm
  set K : ℕ := Finset.univ.sup fun χ : RayClassCharacter (ratModulus d hd) ↦ (Gpos χ).sup vIdx
  set C_m : ℝ := C_ZDE * μ * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
    Real.exp (-((L - c_ZDE) * Real.log (d : ℝ) * u0)) * ((1 / 2 : ℝ) ^ m) *
    (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re
  rw [hdrop, show (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ Gpos χ,
        ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) =
      ∑ k ∈ Finset.range (K + 1), ∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ (Gpos χ).filter (fun ρ ↦ vIdx ρ = k),
          ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to fun ρ hρ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := vIdx) hρ).trans
        (Finset.le_sup (f := fun ψ ↦ (Gpos ψ).sup vIdx) (Finset.mem_univ χ))))]]
  calc ∑ k ∈ Finset.range (K + 1), _
      ≤ ∑ k ∈ Finset.range (K + 1), C_m * ((1 / 2 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k _ ↦ (nearRight_band_slice_sum_le hd hδ₀_pos hδ₀_half hCZDE hcZDE
          hℓ hℓ_ge hL hμ_pos hd4 hx_ge hu0_nn F _ hZDE_fam hF_mem fun χ ρ hρ ↦ by
            have ⟨h1, hk⟩ := Finset.mem_filter.mp hρ; have ⟨h2, hord⟩ := Finset.mem_filter.mp h1
            exact ⟨(hG χ ρ h2).1, (hG χ ρ h2).2.1, hord, (hG χ ρ h2).2.2 hord, hk⟩).trans_eq
          (by dsimp only [C_m]; ring)
    _ ≤ C_m * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (summable_geometric_two.sum_le_tsum _ fun _ _ ↦ by positivity)
          (by dsimp only [C_m]; positivity)
    _ = _ := by rw [tsum_geometric_two]; dsimp only [C_m]; ring

/-- Dyadic horizontal and vertical sum bound for critical-strip zeros with `1 - δ₀ ≤ Re(ρ)` across
the ray class family. -/
theorem nearRight_zeros_family_sum_le {d ℓ M₀ : ℕ} (hd : d ≠ 0)
    {δ₀ C_ZDE c_ZDE L η μ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2)
    (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE) (hℓ : 4 ≤ ℓ)
    (hℓ_ge : c_ZDE * δ₀ + 2 ≤ (ℓ : ℝ))
    (hL : 2 * c_ZDE + 2 ≤ L) (hη_pos : 0 < η) (hμ_pos : 0 < μ) (hd4 : 4 ≤ (d : ℝ))
    (hx_ge : Real.exp (2 * (ℓ : ℝ)) ≤ (d : ℝ) ^ L)
    (F : RayClassCharacter (ratModulus d hd) → Finset ℂ)
    (hZDE_fam : ∀ (σ T : ℝ) (G : RayClassCharacter (ratModulus d hd) → Finset ℂ),
      1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T → (∀ χ, G χ ⊆ F χ) →
      (∀ χ, ∀ ρ ∈ G χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      (∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ G χ, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
        C_ZDE * μ * T * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)))
    (hF_mem : ∀ χ, ∀ ρ ∈ F χ,
      ρ ∈ criticalStrip ∧ 1 - δ₀ ≤ ρ.re ∧
      (0 < analyticOrderNatAt (rayClassHeckeL χ) ρ →
        η / Real.log ((d : ℝ) * (|ρ.im| + 3)) ≤ 1 - ρ.re)) :
    (∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ F χ, ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log ((d : ℝ) ^ L) : ℂ))‖) ≤
      4 * C_ZDE * μ * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
        (Real.exp (-((L - c_ZDE) * η / ((M₀ : ℝ) + 2))) + ((1 / 2 : ℝ) ^ M₀)) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re := by
  classical
  set x : ℝ := (d : ℝ) ^ L
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx_ge
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  have hF_mem2 : ∀ χ, ∀ ρ ∈ F χ, ρ ∈ criticalStrip ∧ 1 - δ₀ ≤ ρ.re :=
    fun χ ρ hρ ↦ ⟨(hF_mem χ ρ hρ).1, (hF_mem χ ρ hρ).2.1⟩
  let Flo : RayClassCharacter (ratModulus d hd) → Finset ℂ :=
    fun χ ↦ (F χ).filter fun ρ ↦ dyadicHeightIdx ρ < M₀
  let Fhi : RayClassCharacter (ratModulus d hd) → Finset ℂ :=
    fun χ ↦ (F χ).filter fun ρ ↦ ¬ dyadicHeightIdx ρ < M₀
  set K_base : ℝ := 2 * C_ZDE * μ * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
    (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re
  have hlow_sum : (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ Flo χ,
        ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) ≤
      2 * K_base * Real.exp (-((L - c_ZDE) * η / ((M₀ : ℝ) + 2))) := by
    rw [show (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ Flo χ,
          ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) =
        ∑ m ∈ Finset.range M₀, ∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ (Flo χ).filter (fun ρ ↦ dyadicHeightIdx ρ = m),
            ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
              bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to fun ρ hρ ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hρ).2]]
    set u_lo0 : ℝ := η / (((M₀ : ℝ) + 2) * Real.log (d : ℝ))
    calc ∑ m ∈ Finset.range M₀, _
        ≤ ∑ m ∈ Finset.range M₀,
            K_base * Real.exp (-((L - c_ZDE) * η / ((M₀ : ℝ) + 2))) * ((1 / 2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun m hm ↦ by
            have hb := nearRight_band_sum_le (m := m) hd hδ₀_pos hδ₀_half hCZDE hcZDE hℓ hℓ_ge hL
              hμ_pos hd4 hx_ge (by positivity : 0 ≤ u_lo0) F
              (fun χ ↦ (Flo χ).filter (fun ρ ↦ dyadicHeightIdx ρ = m)) hZDE_fam hF_mem2
              fun χ ρ hρ ↦ by
                have ⟨h1, heq⟩ := Finset.mem_filter.mp hρ; have ⟨hρF, _⟩ := Finset.mem_filter.mp h1
                refine ⟨hρF, heq, fun hord ↦ ?_⟩
                have him_le : |ρ.im| ≤ (2 : ℝ) ^ m := heq ▸ abs_im_le_pow_dyadicHeightIdx ρ
                have h2m_le_d : (2 : ℝ) ^ m ≤ (d : ℝ) ^ M₀ :=
                  (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans
                    (pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hm).le)
                have hlog_le : Real.log ((d : ℝ) * (|ρ.im| + 3)) ≤
                    ((M₀ : ℝ) + 2) * Real.log (d : ℝ) := by
                  have hpow_le : (d : ℝ) * (|ρ.im| + 3) ≤ (d : ℝ) ^ (M₀ + 2) := by
                    have h4 : |ρ.im| + 3 ≤ 4 * (2 : ℝ) ^ m := by
                      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
                    have h4d : 4 * (2 : ℝ) ^ m ≤ (d : ℝ) * (d : ℝ) ^ M₀ :=
                      mul_le_mul hd4 h2m_le_d (by positivity) hd_pos.le
                    calc (d : ℝ) * (|ρ.im| + 3) ≤ (d : ℝ) * ((d : ℝ) * (d : ℝ) ^ M₀) :=
                          mul_le_mul_of_nonneg_left (h4.trans h4d) hd_pos.le
                      _ = (d : ℝ) ^ (M₀ + 2) := by rw [pow_add, pow_two]; ring
                  have h := Real.log_le_log (by positivity) hpow_le
                  rw [Real.log_pow] at h; exact_mod_cast h
                exact (div_le_div_of_nonneg_left hη_pos.le
                  (Real.log_pos (by nlinarith [abs_nonneg ρ.im])) hlog_le).trans
                  ((hF_mem χ ρ hρF).2.2 hord)
            rw [show (L - c_ZDE) * Real.log (d : ℝ) * u_lo0 = (L - c_ZDE) * η / ((M₀ : ℝ) + 2) by
              dsimp only [u_lo0]; field_simp [hlogd_pos.ne']] at hb
            exact hb.trans_eq (by dsimp only [K_base]; ring)
      _ ≤ K_base * Real.exp (-((L - c_ZDE) * η / ((M₀ : ℝ) + 2))) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (summable_geometric_two.sum_le_tsum _ fun _ _ ↦ by positivity)
            (by dsimp only [K_base]; positivity)
      _ = _ := by rw [tsum_geometric_two]; ring
  have hhi_sum : (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ Fhi χ,
        ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) ≤
      2 * K_base * ((1 / 2 : ℝ) ^ M₀) := by
    set M_top : ℕ :=
      Finset.univ.sup fun χ : RayClassCharacter (ratModulus d hd) ↦ (Fhi χ).sup dyadicHeightIdx
    rw [show (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ Fhi χ,
          ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) =
        ∑ j ∈ Finset.range (M_top + 1), ∑ χ : RayClassCharacter (ratModulus d hd),
          ∑ ρ ∈ (Fhi χ).filter (fun ρ ↦ dyadicHeightIdx ρ = M₀ + j),
            ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
              bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      have hmaps : ∀ ρ ∈ Fhi χ, dyadicHeightIdx ρ - M₀ ∈ Finset.range (M_top + 1) := fun ρ hρ ↦ by
        have hleM : dyadicHeightIdx ρ ≤ M_top := (Finset.le_sup (f := dyadicHeightIdx) hρ).trans
          (Finset.le_sup (f := fun ψ ↦ (Fhi ψ).sup dyadicHeightIdx) (Finset.mem_univ χ))
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ρ; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hρ, heq⟩ ↦
          ⟨hρ, by have hge : ¬ dyadicHeightIdx ρ < M₀ := (Finset.mem_filter.mp hρ).2; omega⟩,
        fun ⟨hρ, heq⟩ ↦ ⟨hρ, by omega⟩⟩]
    calc ∑ j ∈ Finset.range (M_top + 1), _
        ≤ ∑ j ∈ Finset.range (M_top + 1), K_base * ((1 / 2 : ℝ) ^ M₀) * ((1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hb := nearRight_band_sum_le (m := M₀ + j) hd hδ₀_pos hδ₀_half hCZDE hcZDE hℓ hℓ_ge
              hL hμ_pos hd4 hx_ge le_rfl F
              (fun χ ↦ (Fhi χ).filter (fun ρ ↦ dyadicHeightIdx ρ = M₀ + j)) hZDE_fam hF_mem2
              fun χ ρ hρ ↦ by
                have ⟨h1, heq⟩ := Finset.mem_filter.mp hρ; have ⟨hρF, _⟩ := Finset.mem_filter.mp h1
                exact ⟨hρF, heq, fun _ ↦ by
                  linarith [((mem_criticalStrip_iff ρ).mp (hF_mem χ ρ hρF).1).2]⟩
            rw [mul_zero, neg_zero, Real.exp_zero, mul_one, pow_add] at hb
            exact hb.trans_eq (by dsimp only [K_base]; ring)
      _ ≤ K_base * ((1 / 2 : ℝ) ^ M₀) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (summable_geometric_two.sum_le_tsum _ fun _ _ ↦ by positivity)
            (by dsimp only [K_base]; positivity)
      _ = _ := by rw [tsum_geometric_two]; ring
  have hsplit_F : (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ F χ,
        ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) =
      (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ Flo χ,
        ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) +
      (∑ χ : RayClassCharacter (ratModulus d hd), ∑ ρ ∈ Fhi χ,
        ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦
      (Finset.sum_filter_add_sum_filter_not (F χ) (fun ρ ↦ dyadicHeightIdx ρ < M₀) _).symm
  rw [hsplit_F]; dsimp only [K_base] at hlow_sum hhi_sum; linarith

/-! ### Section 3: Family Zero-Count Bridges and Elementary Logarithmic Bounds -/

/-- Finite-sum zero multiplicity bound by `rayClassFamilyZeroCount`. -/
theorem rayClassFamilyZeroCount_bound {d : ℕ} (hd : d ≠ 0) {σ T : ℝ}
    (G : RayClassCharacter (ratModulus d hd) → Finset ℂ)
    (hG : ∀ χ, ∀ ρ ∈ G χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) :
    (∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ G χ, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
      (rayClassFamilyZeroCount ℚ (ratModulus d hd) σ T : ℝ) := by
  classical
  rw [rayClassFamilyZeroCount_def, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  exact_mod_cast (by
    rw [rayClassZeroCount_def]
    exact sum_nat_analyticOrderNatAt_le_zeroCount hd χ (isBounded_zeroBox σ T) (G χ)
      (fun ρ hρ ↦ by
        obtain ⟨hcs, hσ, hT⟩ := hG χ ρ hρ
        exact (mem_zeroBox_iff σ T ρ).mpr ⟨hσ, (mem_criticalStrip_iff ρ).mp hcs |>.2.le, hT⟩)
      fun ρ hρ h1 ↦ by
        have := ((mem_criticalStrip_iff ρ).mp (hG χ ρ hρ).1).2
        rw [h1] at this; norm_num at this)

/-- Finite-sum zero multiplicity bound avoiding `(χ₁, β₁)` by `rayClassFamilyZeroCountExcept`. -/
theorem rayClassFamilyZeroCountExcept_bound {d : ℕ} (hd : d ≠ 0)
    (χ₁ : RayClassCharacter (ratModulus d hd)) {β₁ σ T : ℝ}
    (G : RayClassCharacter (ratModulus d hd) → Finset ℂ)
    (hG : ∀ χ, ∀ ρ ∈ G χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T ∧ (χ, ρ) ≠ (χ₁, (β₁ : ℂ))) :
    (∑ χ : RayClassCharacter (ratModulus d hd),
        ∑ ρ ∈ G χ, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
      (rayClassFamilyZeroCountExcept ℚ (ratModulus d hd) χ₁ β₁ σ T : ℝ) := by
  classical
  rw [rayClassFamilyZeroCountExcept_def, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  exact_mod_cast (by
    split_ifs with hχ
    · subst hχ
      exact sum_nat_analyticOrderNatAt_le_zeroCount hd χ
        ((isBounded_zeroBox σ T).subset sdiff_subset) (G χ)
        (fun ρ hρ ↦ by
          obtain ⟨hcs, hσ, hT, hne⟩ := hG χ ρ hρ
          refine ⟨(mem_zeroBox_iff σ T ρ).mpr
            ⟨hσ, (mem_criticalStrip_iff ρ).mp hcs |>.2.le, hT⟩, fun hmem ↦ hne ?_⟩
          rw [Set.mem_singleton_iff] at hmem; exact Prod.ext rfl hmem)
        fun ρ hρ h1 ↦ by
          have := ((mem_criticalStrip_iff ρ).mp (hG χ ρ hρ).1).2
          rw [h1] at this; norm_num at this
    · rw [rayClassZeroCount_def]
      exact sum_nat_analyticOrderNatAt_le_zeroCount hd χ (isBounded_zeroBox σ T) (G χ)
        (fun ρ hρ ↦ by
          obtain ⟨hcs, hσ, hT, _⟩ := hG χ ρ hρ
          exact (mem_zeroBox_iff σ T ρ).mpr ⟨hσ, (mem_criticalStrip_iff ρ).mp hcs |>.2.le, hT⟩)
        fun ρ hρ h1 ↦ by
          have := ((mem_criticalStrip_iff ρ).mp (hG χ ρ hρ).1).2
          rw [h1] at this; norm_num at this)

/-- Comparison `min 1 ((1 - β₁) * log (d * T)) ≤ 3 * T * min 1 ((1 - β₁) * log d)` for `d ≥ 2`,
`β₁ < 1`, `T ≥ 1`. -/
theorem min_one_log_mul_le {d : ℕ} (hd2 : 2 ≤ d) {β₁ T : ℝ} (hβ1 : β₁ < 1) (hT : 1 ≤ T) :
    min 1 ((1 - β₁) * Real.log ((d : ℝ) * T)) ≤ 3 * T * min 1 ((1 - β₁) * Real.log (d : ℝ)) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2
  have hlogd : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hd_ge2]
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]
  have hlog_mul : Real.log ((d : ℝ) * T) ≤ 3 * T * Real.log (d : ℝ) := by
    rw [Real.log_mul (by linarith) (by linarith)]
    have h1 : Real.log (d : ℝ) ≤ T * Real.log (d : ℝ) := le_mul_of_one_le_left (by linarith) hT
    have h2 : Real.log T ≤ 2 * T * Real.log (d : ℝ) := by nlinarith
    linarith
  rcases le_or_gt 1 ((1 - β₁) * Real.log (d : ℝ)) with hge | hlt
  · rw [min_eq_left hge, mul_one]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hlt.le]
    exact (min_le_right _ _).trans (by
      rw [show 3 * T * ((1 - β₁) * Real.log (d : ℝ)) = (1 - β₁) * (3 * T * Real.log (d : ℝ)) by
        ring]
      exact mul_le_mul_of_nonneg_left hlog_mul (by linarith))

end TauCeti.LFunctions
