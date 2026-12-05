module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereProfiles

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Space-Form Quermassintegrals: Hyperbolic & de Sitter Profiles and Double-Factorial Limits

Derivations under standard Lean axioms of derivatives, continuity, strict monotonicity, asymptotic
limits, center/isometry invariance, and inverse mean-radius evaluations for the hyperbolic
geodesic-ball profiles `hypBallProfile` and de Sitter coordinate-slice profiles
`deSitterSliceProfile`, together with the closed-form double-factorial limit constants
`sphereHalfLimit` and `deSitterZeroLimit`.

## Main declarations

* **Hyperbolic profiles & mean radii**: `SpaceForm.hasDerivAt_hypBallProfile`,
  `SpaceForm.continuousOn_hypBallProfile`, `SpaceForm.strictMonoOn_hypBallProfile`,
  `SpaceForm.tendsto_hypBallProfile_atTop`, `SpaceForm.hypQuermass_geodesicBall`,
  `SpaceForm.hypMeanRadius_geodesicBall`, `SpaceForm.apply_hypBallProfile_meanRadius`,
  `SpaceForm.hasDerivWithinAt_hypMeanRadius`, `SpaceForm.hasDerivAt_hypMeanRadius`,
  `SpaceForm.tendsto_hypMeanRadius_zero`.
* **De Sitter profiles & mean radii**: `SpaceForm.hasDerivAt_deSitterSliceProfile`,
  `SpaceForm.continuousOn_deSitterSliceProfile`, `SpaceForm.strictMonoOn_deSitterSliceProfile`,
  `SpaceForm.tendsto_deSitterSliceProfile_atTop`, `SpaceForm.deSitterQuermass_coordSlabConst`,
  `SpaceForm.deSitterMeanRadius_coordSlabConst`, `SpaceForm.apply_deSitterSliceProfile_meanRadius`.
* **Double-factorial limits**: `SpaceForm.roundSphereVolume_succ_div`,
  `SpaceForm.sphereHalfLimit`, `SpaceForm.tendsto_sphereBallProfile_nhdsLT_pi_div_two`,
  `SpaceForm.deSitterZeroLimit`, `SpaceForm.tendsto_deSitterSliceProfile_nhdsGT_zero`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

namespace SpaceForm

/-! ### 1. Hyperbolic Ball Profiles and Mean Radii -/

private lemma hyp_singleton_measure_zero {n : ℕ} (hn : 1 ≤ n) (x : HypAmbient n) :
    μHE[n] ({x} : Set (HypAmbient n)) = 0 := by
  have h1 : (μH[0] ({x} : Set (HypAmbient n)) : ℝ≥0∞) ≠ ⊤ :=
    ((Measure.hausdorffMeasure_le_one_of_subsingleton (d := 0)
      subsingleton_singleton le_rfl).trans_lt ENNReal.one_lt_top).ne
  have h0 : μH[(n : ℝ)] ({x} : Set (HypAmbient n)) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (by positivity : (0 : ℝ) < n) {x}).resolve_right h1
  rw [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply, h0, smul_zero]

private lemma hyp_singleton_vol_zero {n : ℕ} (x : HypAmbient n) :
    μHE[n + 1] ({x} : Set (HypAmbient n)) = 0 := by
  have h1 : (μH[0] ({x} : Set (HypAmbient n)) : ℝ≥0∞) ≠ ⊤ :=
    ((Measure.hausdorffMeasure_le_one_of_subsingleton (d := 0)
      subsingleton_singleton le_rfl).trans_lt ENNReal.one_lt_top).ne
  have h0 : μH[((n + 1 : ℕ) : ℝ)] ({x} : Set (HypAmbient n)) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      {x}).resolve_right h1
  rw [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply, h0, smul_zero]

/-- Hyperbolic geodesic-ball profile satisfies `hypBallProfile n k 0 = 0` (`1 ≤ n`, `k ≤ n`). -/
@[simp, grind =] theorem hypBallProfile_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    hypBallProfile n k 0 = 0 := by
  rw [hypBallProfile_def, hypGeodesicBall_def, Metric.closedBall_zero]
  have hfr : frontier ({(HyperbolicSpace.origin : HypAmbient n)} : Set (HypAmbient n)) ⊆
      {HyperbolicSpace.origin} := isClosed_singleton.frontier_subset
  have h0 : μHE[n] (frontier ({(HyperbolicSpace.origin : HypAmbient n)} :
      Set (HypAmbient n))) = 0 :=
    measure_mono_null hfr (hyp_singleton_measure_zero hn _)
  have hv : μHE[n + 1] ({(HyperbolicSpace.origin : HypAmbient n)} : Set (HypAmbient n)) = 0 :=
    hyp_singleton_vol_zero _
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [hypVol_def, hv]
    · simp [hypArea_def, h0]
    · have ih_m := ih m (by omega) (by omega)
      rw [hypQuermass_add_two, hypCurvIntegral_def,
        MeasureTheory.Measure.restrict_eq_zero.mpr h0, MeasureTheory.integral_zero_measure,
        ih_m, mul_zero, mul_zero, sub_zero]

/-- Derivative of `hypBallProfile n k` for `s > 0` (`1 ≤ n`, `k ≤ n`). -/
theorem hasDerivAt_hypBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (hypBallProfile n k)
      (((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
        (TauCeti.roundSphereVolume n * (Real.sinh s ^ (n - k) * Real.cosh s ^ k))) s := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · have hcongr : hypBallProfile n 0 =ᶠ[𝓝 s] fun t ↦
          TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..t, Real.sinh u ^ n :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ by
          rw [hypBallProfile_def, hypQuermass_zero, hypVol_geodesicBall hn _ ht]
      have hint : IntervalIntegrable (fun u : ℝ ↦ Real.sinh u ^ n) volume 0 s :=
        (by fun_prop : Continuous _).intervalIntegrable 0 s
      have hd_int : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, Real.sinh u ^ n)
          (Real.sinh s ^ n) s :=
        intervalIntegral.integral_hasDerivAt_right hint
          ((by fun_prop : Continuous _).stronglyMeasurableAtFilter _ _)
          (by fun_prop : Continuous _).continuousAt
      refine ((hd_int.const_mul (TauCeti.roundSphereVolume n)).congr_of_eventuallyEq
        hcongr).congr_deriv ?_
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_zero, Nat.sub_zero, sub_zero, pow_zero, mul_one]
      field_simp [hn0]
    · have hcongr : hypBallProfile n 1 =ᶠ[𝓝 s] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sinh t ^ n) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ by
          rw [hypBallProfile_def, hypQuermass_one, hypArea_geodesicBall hn _ ht]
      have hd_pow : HasDerivAt (fun t ↦ Real.sinh t ^ n)
          ((n : ℝ) * Real.sinh s ^ (n - 1) * Real.cosh s) s :=
        ((hasDerivAt_pow n (Real.sinh s)).comp s (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
      refine (((hd_pow.const_mul (TauCeti.roundSphereVolume n)).const_mul
        ((n : ℝ) + 1)⁻¹).congr_of_eventuallyEq hcongr).congr_deriv ?_
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_one, pow_one]
      field_simp [hn0]
      ring
    · have hm1 : m + 1 ≤ n := by omega
      have hcongr : hypBallProfile n (m + 2) =ᶠ[𝓝 s] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
              (Real.sinh t ^ (n - (m + 1)) * Real.cosh t ^ (m + 1))) -
            (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * hypBallProfile n m t :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ by
          rw [hypBallProfile_def, hypQuermass_add_two,
            hypCurvIntegral_geodesicBall hn hm1 _ ht, ← hypBallProfile_def]
      have hd_sinh : HasDerivAt (fun t ↦ Real.sinh t ^ (n - (m + 1)))
          (((n - (m + 1) : ℕ) : ℝ) * Real.sinh s ^ (n - (m + 1) - 1) * Real.cosh s) s :=
        ((hasDerivAt_pow (n - (m + 1)) (Real.sinh s)).comp s
          (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
      have hd_cosh : HasDerivAt (fun t ↦ Real.cosh t ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * Real.cosh s ^ m * Real.sinh s) s :=
        ((hasDerivAt_pow (m + 1) (Real.cosh s)).comp s (Real.hasDerivAt_cosh s)).congr_deriv (by
          simp only [Nat.add_sub_cancel])
      have hd_prod := hd_sinh.mul hd_cosh
      have hd_term1 := (hd_prod.const_mul (TauCeti.roundSphereVolume n)).const_mul ((n : ℝ) + 1)⁻¹
      have hd_m := (ih m (by omega) (by omega)).const_mul (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ)))
      refine ((hd_term1.sub hd_m).congr_of_eventuallyEq hcongr).congr_deriv ?_
      have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnm_pos : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr (by omega); linarith
      have hsub1 : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_add, Nat.cast_one]; ring
      have hpow_sinh : Real.sinh s ^ (n - m) = Real.sinh s ^ (n - (m + 1)) * Real.sinh s := by
        rw [← pow_succ, show n - (m + 1) + 1 = n - m by omega]
      have hpow_cosh : Real.cosh s ^ (m + 2) = Real.cosh s ^ m * Real.cosh s ^ 2 := by
        rw [← pow_add]
      have hcosh2 : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq s]
      rcases eq_or_lt_of_le hm1 with heq | hlt
      · have hnm0 : n - (m + 1) = 0 := by omega
        have hnm2 : n - (m + 2) = 0 := by omega
        have hm_eq : (m : ℝ) + 1 = n := by exact_mod_cast heq
        rw [hnm0, hnm2, Nat.cast_zero]
        simp only [pow_zero, zero_mul, one_mul, zero_add]
        rw [hpow_sinh, hnm0, pow_zero, one_mul, hpow_cosh]
        simp only [Nat.cast_add, Nat.cast_one]
        rw [show (n : ℝ) + 1 - ((m : ℝ) + 1 + 1) = 0 by linarith, zero_div, zero_mul]
        field_simp [hnpos, hnm_pos]
        rw [← hm_eq]
        ring
      · have hpow_sinh' : Real.sinh s ^ (n - (m + 1)) =
            Real.sinh s ^ (n - (m + 1) - 1) * Real.sinh s := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hpow_sinh2 : Real.sinh s ^ (n - (m + 2)) = Real.sinh s ^ (n - (m + 1) - 1) := by
          rw [show n - (m + 2) = n - (m + 1) - 1 by omega]
        rw [hsub1, hpow_sinh2, hpow_sinh, hpow_sinh', hpow_cosh]
        simp only [Nat.cast_add, Nat.cast_one]
        field_simp [hnpos, hnm_pos]
        ring_nf

/-- Continuity of `hypBallProfile n k` on `[0, ∞)` (`1 ≤ n`, `k ≤ n`). -/
theorem continuousOn_hypBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ContinuousOn (hypBallProfile n k) (Ici (0 : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · have heq : EqOn (hypBallProfile n 0)
          (fun t ↦ TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..t, Real.sinh u ^ n)
          (Ici (0 : ℝ)) := fun t ht ↦ by
        rcases ht.eq_or_lt with rfl | hpos
        · simp [hypBallProfile_zero hn hk]
        · rw [hypBallProfile_def, hypQuermass_zero, hypVol_geodesicBall hn _ hpos]
      have hcont : Continuous (fun t ↦ TauCeti.roundSphereVolume n *
          ∫ u in (0 : ℝ)..t, Real.sinh u ^ n) :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0)
      exact hcont.continuousOn.congr heq
    · have heq : EqOn (hypBallProfile n 1)
          (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sinh t ^ n))
          (Ici (0 : ℝ)) := fun t ht ↦ by
        rcases ht.eq_or_lt with rfl | hpos
        · simp [hypBallProfile_zero hn hk, show n ≠ 0 by omega]
        · rw [hypBallProfile_def, hypQuermass_one, hypArea_geodesicBall hn _ hpos]
      exact (by fun_prop : Continuous _).continuousOn.congr heq
    · have hm1 : m + 1 ≤ n := by omega
      have heq : EqOn (hypBallProfile n (m + 2))
          (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
              (Real.sinh t ^ (n - (m + 1)) * Real.cosh t ^ (m + 1))) -
            (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * hypBallProfile n m t)
          (Ici (0 : ℝ)) := fun t ht ↦ by
        rcases ht.eq_or_lt with rfl | hpos
        · simp [hypBallProfile_zero hn hk, hypBallProfile_zero hn (by omega : m ≤ n),
            show n - (m + 1) ≠ 0 by omega]
        · rw [hypBallProfile_def, hypQuermass_add_two,
            hypCurvIntegral_geodesicBall hn hm1 _ hpos, ← hypBallProfile_def]
      exact (((by fun_prop : Continuous _).continuousOn).sub
        (continuousOn_const.mul (ih m (by omega) (by omega)))).congr heq

/-- Continuity of `hypBallProfile n k` at every `s > 0` (`1 ≤ n`, `k ≤ n`). -/
theorem continuousAt_hypBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (hypBallProfile n k) s :=
  (continuousOn_hypBallProfile hn hk).continuousAt (Ici_mem_nhds hs)

/-- Strict monotonicity of `hypBallProfile n k` on `[0, ∞)` (`1 ≤ n`, `k ≤ n`). -/
theorem strictMonoOn_hypBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    StrictMonoOn (hypBallProfile n k) (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuousOn_hypBallProfile hn hk)
    (f' := fun s ↦ ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * (Real.sinh s ^ (n - k) * Real.cosh s ^ k)))
    (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [interior_Ici] at hs
    exact (hasDerivAt_hypBallProfile hn hk hs).hasDerivWithinAt
  · rw [interior_Ici] at hs
    have h1 : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith
    have h2 := TauCeti.roundSphereVolume_pos n
    have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hcosh : 0 < Real.cosh s := Real.cosh_pos s
    positivity

/-- Unbounded growth `hypBallProfile n k r → +∞` as `r → +∞` (`1 ≤ n`, `k ≤ n`). -/
theorem tendsto_hypBallProfile_atTop {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Tendsto (hypBallProfile n k) atTop atTop := by
  have hc : 0 < ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * (Real.sinh 1 ^ (n - k) * Real.cosh 1 ^ k)) := by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith
    have h2 := TauCeti.roundSphereVolume_pos n
    have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    have hcosh : 0 < Real.cosh 1 := Real.cosh_pos 1
    positivity
  set c := ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
    (TauCeti.roundSphereVolume n * (Real.sinh 1 ^ (n - k) * Real.cosh 1 ^ k))
  have hlin : Tendsto (fun r : ℝ ↦ hypBallProfile n k 1 + c * (r - 1)) atTop atTop := by
    have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun b ↦ ⟨b + 1, fun r hr ↦ by linarith⟩
    have hmul : Tendsto (fun r : ℝ ↦ c * (r - 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc hsub
    rw [tendsto_atTop_atTop] at hmul ⊢
    intro b
    obtain ⟨M, hM⟩ := hmul (b - hypBallProfile n k 1)
    exact ⟨M, fun r hr ↦ by linarith [hM r hr]⟩
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rcases hr.eq_or_lt with rfl | hgt
  · simp
  · have hmvt : ∃ ξ ∈ Ioo (1 : ℝ) r,
        ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
          (TauCeti.roundSphereVolume n * (Real.sinh ξ ^ (n - k) * Real.cosh ξ ^ k)) =
          (hypBallProfile n k r - hypBallProfile n k 1) / (r - 1) :=
      exists_hasDerivAt_eq_slope (hypBallProfile n k) _ hgt
        ((continuousOn_hypBallProfile hn hk).mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr zero_le_one)))
        fun x hx ↦ hasDerivAt_hypBallProfile hn hk (zero_lt_one.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    have hsinh_le : Real.sinh 1 ≤ Real.sinh ξ := Real.sinh_le_sinh.mpr hξ.1.le
    have hcosh_le : Real.cosh 1 ≤ Real.cosh ξ := by
      rw [Real.cosh_le_cosh, abs_of_pos zero_lt_one, abs_of_pos (zero_lt_one.trans hξ.1)]
      exact hξ.1.le
    have hder_le : c ≤ ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
        (TauCeti.roundSphereVolume n * (Real.sinh ξ ^ (n - k) * Real.cosh ξ ^ k)) := by
      have h1 : (0 : ℝ) < ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) := by
        have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        exact div_pos (by linarith) (by positivity)
      have h2 := TauCeti.roundSphereVolume_pos n
      have hpow1 : Real.sinh 1 ^ (n - k) ≤ Real.sinh ξ ^ (n - k) :=
        pow_le_pow_left₀ (Real.sinh_pos_iff.mpr zero_lt_one).le hsinh_le _
      have hpow2 : Real.cosh 1 ^ k ≤ Real.cosh ξ ^ k :=
        pow_le_pow_left₀ (Real.cosh_pos 1).le hcosh_le _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul hpow1 hpow2 (pow_nonneg (Real.cosh_pos 1).le _)
          (pow_nonneg (Real.sinh_pos_iff.mpr (zero_lt_one.trans hξ.1)).le _)) h2.le) h1.le
    rw [hslope, le_div_iff₀ (sub_pos.mpr hgt)] at hder_le
    linarith

/-- Center-invariance of hyperbolic quermassintegrals of geodesic balls (`r ≥ 0`, `1 ≤ n`,
`k ≤ n`). -/
theorem hypQuermass_geodesicBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (z : HypAmbient n)
    {r : ℝ} (hr : 0 ≤ r) :
    hypQuermass n k (hypGeodesicBall z r) = hypBallProfile n k r := by
  rw [hypBallProfile_def]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases hr.eq_or_lt with rfl | hpos
    · have h0z : μHE[n] (frontier (hypGeodesicBall z 0)) = 0 := by
        rw [hypGeodesicBall_def, Metric.closedBall_zero]
        exact measure_mono_null isClosed_singleton.frontier_subset
          (hyp_singleton_measure_zero hn z)
      have hvz : μHE[n + 1] (hypGeodesicBall z 0) = 0 := by
        rw [hypGeodesicBall_def, Metric.closedBall_zero]
        exact hyp_singleton_vol_zero z
      have hz : hypQuermass n k (hypGeodesicBall z 0) = 0 := by
        rcases k with _ | _ | m
        · simp [hypVol_def, hvz]
        · simp [hypArea_def, h0z]
        · rw [hypQuermass_add_two, hypCurvIntegral_def,
            MeasureTheory.Measure.restrict_eq_zero.mpr h0z, MeasureTheory.integral_zero_measure,
            ih m (by omega) (by omega), ← hypBallProfile_def, hypBallProfile_zero hn (by omega),
            mul_zero, mul_zero, sub_zero]
      rw [hz, ← hypBallProfile_def, hypBallProfile_zero hn hk]
    · rcases k with _ | _ | m
      · simp [hypVol_geodesicBall hn _ hpos]
      · simp [hypArea_geodesicBall hn _ hpos]
      · rw [hypQuermass_add_two, hypQuermass_add_two,
          hypCurvIntegral_geodesicBall hn (by omega) z hpos,
          hypCurvIntegral_geodesicBall hn (by omega) HyperbolicSpace.origin hpos,
          ih m (by omega) (by omega)]

/-- Nonnegativity of `hypMeanRadius n k K` whenever `W_k(K) ≥ 0`. -/
theorem hypMeanRadius_nonneg {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (K : Set (HypAmbient n))
    (h0 : 0 ≤ hypQuermass n k K) : 0 ≤ hypMeanRadius n k K := by
  rw [hypMeanRadius_def]
  have hne : {r ∈ Ici (0 : ℝ) | hypBallProfile n k r ≤ hypQuermass n k K}.Nonempty :=
    ⟨0, le_rfl, by rwa [hypBallProfile_zero hn hk]⟩
  have hbdd : BddAbove {r ∈ Ici (0 : ℝ) | hypBallProfile n k r ≤ hypQuermass n k K} := by
    obtain ⟨R, hR⟩ := (tendsto_hypBallProfile_atTop hn hk).eventually_gt_atTop (hypQuermass n k K)
      |>.exists_forall_of_atTop
    refine ⟨max R 0, fun r hr ↦ ?_⟩
    by_contra! hgt
    have hRle : R ≤ r := (le_max_left R 0).trans hgt.le
    exact (not_lt.mpr hr.2) (hR r hRle)
  exact le_csSup hbdd ⟨le_rfl, by rwa [hypBallProfile_zero hn hk]⟩

/-- Inverse identity `f_k(ζ_k(K)) = W_k(K)` whenever `W_k(K) ≥ 0` (`1 ≤ n`, `k ≤ n`). -/
theorem apply_hypBallProfile_meanRadius {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : Set (HypAmbient n)) (h0 : 0 ≤ hypQuermass n k K) :
    hypBallProfile n k (hypMeanRadius n k K) = hypQuermass n k K := by
  have hζ0 : 0 ≤ hypMeanRadius n k K := hypMeanRadius_nonneg hn hk K h0
  rw [hypMeanRadius_def] at hζ0 ⊢
  set S := {r ∈ Ici (0 : ℝ) | hypBallProfile n k r ≤ hypQuermass n k K}
  have hne : S.Nonempty := ⟨0, le_rfl, by rwa [hypBallProfile_zero hn hk]⟩
  have hbdd : BddAbove S := by
    obtain ⟨R, hR⟩ := (tendsto_hypBallProfile_atTop hn hk).eventually_gt_atTop (hypQuermass n k K)
      |>.exists_forall_of_atTop
    refine ⟨max R 0, fun r hr ↦ ?_⟩
    by_contra! hgt
    exact (not_lt.mpr hr.2) (hR r ((le_max_left R 0).trans hgt.le))
  have hle : hypBallProfile n k (sSup S) ≤ hypQuermass n k K := by
    by_contra! hgt
    have hcont : ContinuousWithinAt (hypBallProfile n k) (Ici 0) (sSup S) :=
      continuousOn_hypBallProfile hn hk _ hζ0
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (hcont.tendsto.eventually (lt_mem_nhds hgt))
    obtain ⟨s, hs_in, hs_gt⟩ := exists_lt_of_lt_csSup hne (show sSup S - δ / 2 < sSup S by linarith)
    have hs_dist : s ∈ Metric.ball (sSup S) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (le_csSup hbdd hs_in))]
      linarith
    exact (not_lt.mpr hs_in.2) (hδ_prop ⟨hs_dist, hs_in.1⟩)
  refine le_antisymm hle ?_
  by_contra! hlt
  have hcont : ContinuousWithinAt (hypBallProfile n k) (Ici 0) (sSup S) :=
    continuousOn_hypBallProfile hn hk _ hζ0
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (hcont.tendsto.eventually (gt_mem_nhds hlt))
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hs_dist : sSup S + δ / 2 ∈ Metric.ball (sSup S) δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ2]
    linarith [hδ]
  have hs_in : sSup S + δ / 2 ∈ S :=
    ⟨add_nonneg hζ0 hδ2.le, (hδ_prop ⟨hs_dist, add_nonneg hζ0 hδ2.le⟩).le⟩
  have hsup : sSup S + δ / 2 ≤ sSup S := le_csSup hbdd hs_in
  linarith

/-- Positivity `ζ_k(K) > 0` whenever `W_k(K) > 0` (`1 ≤ n`, `k ≤ n`). -/
theorem hypMeanRadius_pos_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (K : Set (HypAmbient n))
    (h0 : 0 < hypQuermass n k K) : 0 < hypMeanRadius n k K := by
  refine lt_of_le_of_ne (hypMeanRadius_nonneg hn hk K h0.le) ?_
  intro heq
  have hfa := apply_hypBallProfile_meanRadius hn hk K h0.le
  rw [← heq, hypBallProfile_zero hn hk] at hfa
  linarith

/-- Uniqueness `ζ_k(K) = r` from `W_k(K) = f_k(r)` and `r ≥ 0` (`1 ≤ n`, `k ≤ n`). -/
theorem hypMeanRadius_eq_of_strictMono {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : Set (HypAmbient n)) {r : ℝ} (hr : 0 ≤ r) (heq : hypQuermass n k K = hypBallProfile n k r) :
    hypMeanRadius n k K = r := by
  have h0 : 0 ≤ hypQuermass n k K := by
    rw [heq, ← hypBallProfile_zero hn hk]
    rcases hr.eq_or_lt with rfl | hpos
    · exact le_rfl
    · exact (strictMonoOn_hypBallProfile hn hk le_rfl hr hpos).le
  have hfa := apply_hypBallProfile_meanRadius hn hk K h0
  rw [heq] at hfa
  exact (strictMonoOn_hypBallProfile hn hk).injOn (hypMeanRadius_nonneg hn hk K h0) hr hfa

/-- Exact hyperbolic mean radius of `hypGeodesicBall z r` for `r ≥ 0` (`1 ≤ n`, `k ≤ n`). -/
theorem hypMeanRadius_geodesicBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (z : HypAmbient n)
    {r : ℝ} (hr : 0 ≤ r) : hypMeanRadius n k (hypGeodesicBall z r) = r :=
  hypMeanRadius_eq_of_strictMono hn hk _ hr (hypQuermass_geodesicBall hn hk z hr)

/-- Chain-rule derivative within `I` of `t ↦ hypMeanRadius n k (K t)` at `t₀` when
`W_k(K t)` has positive value and `HasDerivWithinAt` at `t₀` (`1 ≤ n`, `k ≤ n`). -/
theorem hasDerivWithinAt_hypMeanRadius {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : ℝ → Set (HypAmbient n)) {I : Set ℝ} {t₀ w' : ℝ}
    (hw_pos : 0 < hypQuermass n k (K t₀))
    (hdW : HasDerivWithinAt (fun t ↦ hypQuermass n k (K t)) w' I t₀) :
    let r₀ := hypMeanRadius n k (K t₀)
    let f' := ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * (Real.sinh r₀ ^ (n - k) * Real.cosh r₀ ^ k))
    HasDerivWithinAt (fun t ↦ hypMeanRadius n k (K t)) (w' / f') I t₀ := by
  intro r₀ f'
  have hr₀_pos : 0 < r₀ := hypMeanRadius_pos_of_pos hn hk (K t₀) hw_pos
  have hf_der : HasDerivAt (hypBallProfile n k) f' r₀ :=
    hasDerivAt_hypBallProfile hn hk hr₀_pos
  have hf'_pos : 0 < f' := by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith
    have h2 := TauCeti.roundSphereVolume_pos n
    have hsinh : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀_pos
    have hcosh : 0 < Real.cosh r₀ := Real.cosh_pos r₀
    positivity
  have hcontW : ContinuousWithinAt (fun t ↦ hypQuermass n k (K t)) I t₀ := hdW.continuousWithinAt
  have hev_pos : ∀ᶠ t in 𝓝[I] t₀, 0 < hypQuermass n k (K t) :=
    hcontW.eventually (lt_mem_nhds hw_pos)
  have hloc_inv : ∀ᶠ t in 𝓝[I] t₀,
      hypBallProfile n k (hypMeanRadius n k (K t)) = hypQuermass n k (K t) :=
    hev_pos.mono fun t ht ↦ apply_hypBallProfile_meanRadius hn hk (K t) ht.le
  have hcont_r : Tendsto (fun t ↦ hypMeanRadius n k (K t)) (𝓝[I] t₀) (𝓝 r₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let a := max (r₀ - ε / 2) 0
    have ha_lt : a < r₀ := max_lt (by linarith) hr₀_pos
    have hpos_b : (0 : ℝ) ≤ r₀ + ε / 2 := by linarith
    have hfa : hypBallProfile n k a < hypQuermass n k (K t₀) := by
      rw [← apply_hypBallProfile_meanRadius hn hk (K t₀) hw_pos.le]
      exact strictMonoOn_hypBallProfile hn hk (le_max_right _ _) hr₀_pos.le ha_lt
    have hfb : hypQuermass n k (K t₀) < hypBallProfile n k (r₀ + ε / 2) := by
      rw [← apply_hypBallProfile_meanRadius hn hk (K t₀) hw_pos.le]
      exact strictMonoOn_hypBallProfile hn hk hr₀_pos.le hpos_b (by linarith)
    filter_upwards [hev_pos, hcontW.eventually (lt_mem_nhds hfa),
      hcontW.eventually (gt_mem_nhds hfb)] with t ht_pos ht_a ht_b
    have hrt0 : 0 ≤ hypMeanRadius n k (K t) := hypMeanRadius_nonneg hn hk (K t) ht_pos.le
    have hft := apply_hypBallProfile_meanRadius hn hk (K t) ht_pos.le
    have ha_r : a < hypMeanRadius n k (K t) := by
      by_contra! hle
      rcases hle.eq_or_lt with h_eq | h_lt
      · rw [← h_eq, hft] at ht_a; linarith
      · have hle' := (strictMonoOn_hypBallProfile hn hk hrt0 (le_max_right _ _) h_lt).le
        rw [hft] at hle'; linarith
    have hr_b : hypMeanRadius n k (K t) < r₀ + ε / 2 := by
      by_contra! hle
      rcases hle.eq_or_lt with h_eq | h_lt
      · rw [h_eq, hft] at ht_b; linarith
      · have hle' := (strictMonoOn_hypBallProfile hn hk hpos_b hrt0 h_lt).le
        rw [hft] at hle'; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_left (r₀ - ε / 2) 0], by linarith⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hW_slope : Tendsto (slope (fun t ↦ hypQuermass n k (K t)) t₀) (𝓝[I \ {t₀}] t₀) (𝓝 w') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdW
  have hf_slope : Tendsto (slope (hypBallProfile n k) r₀) (𝓝[≠] r₀) (𝓝 f') :=
    hasDerivAt_iff_tendsto_slope.mp hf_der
  let q : ℝ → ℝ := fun x ↦ if x = r₀ then f' else slope (hypBallProfile n k) r₀ x
  have hq_cont : Tendsto q (𝓝 r₀) (𝓝 f') := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (Metric.tendsto_nhds.mp hf_slope ε hε)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx ↦ ?_⟩
    by_cases hxr : x = r₀
    · simp [q, hxr, dist_self, hε]
    · simp only [q, hxr, ↓reduceIte]; exact hδ_prop ⟨hx, hxr⟩
  have hq_comp : Tendsto (fun t ↦ q (hypMeanRadius n k (K t))) (𝓝[I \ {t₀}] t₀) (𝓝 f') :=
    hq_cont.comp (hcont_r.mono_left (nhdsWithin_mono t₀ Set.sdiff_subset))
  refine (hW_slope.div hq_comp hf'_pos.ne').congr' ?_
  filter_upwards [nhdsWithin_mono t₀ Set.sdiff_subset hev_pos,
    nhdsWithin_mono t₀ Set.sdiff_subset hloc_inv, self_mem_nhdsWithin] with t ht_pos ht hmem
  have hne : t ≠ t₀ := hmem.2
  have ht0 : hypBallProfile n k r₀ = hypQuermass n k (K t₀) :=
    apply_hypBallProfile_meanRadius hn hk (K t₀) hw_pos.le
  have hr₀_def : hypMeanRadius n k (K t₀) = r₀ := rfl
  by_cases htr : hypMeanRadius n k (K t) = r₀
  · have hW_eq : hypQuermass n k (K t) = hypQuermass n k (K t₀) := by rw [← ht, htr, ht0]
    simp [slope_def_field, htr, hW_eq, hr₀_def]
  · simp only [Pi.div_apply, q, htr, ↓reduceIte, slope_def_field, ht, ht0, hr₀_def]
    have hdiff_ne : hypMeanRadius n k (K t) - r₀ ≠ 0 := sub_ne_zero.mpr htr
    have hW_ne : hypQuermass n k (K t) - hypQuermass n k (K t₀) ≠ 0 := by
      intro heq
      have heq' : hypBallProfile n k (hypMeanRadius n k (K t)) = hypBallProfile n k r₀ := by
        rw [ht, ht0]; exact sub_eq_zero.mp heq
      exact htr ((strictMonoOn_hypBallProfile hn hk).injOn
        (hypMeanRadius_nonneg hn hk (K t) ht_pos.le) hr₀_pos.le heq')
    field_simp [sub_ne_zero.mpr hne, hdiff_ne, hW_ne]

/-- Chain-rule derivative of `t ↦ hypMeanRadius n k (K t)` at `t₀` when `W_k(K t)` has positive
value and derivative at `t₀` (`1 ≤ n`, `k ≤ n`). -/
theorem hasDerivAt_hypMeanRadius {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : ℝ → Set (HypAmbient n)) {t₀ w' : ℝ}
    (hw_pos : 0 < hypQuermass n k (K t₀))
    (hdW : HasDerivAt (fun t ↦ hypQuermass n k (K t)) w' t₀) :
    let r₀ := hypMeanRadius n k (K t₀)
    let f' := ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * (Real.sinh r₀ ^ (n - k) * Real.cosh r₀ ^ k))
    HasDerivAt (fun t ↦ hypMeanRadius n k (K t)) (w' / f') t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_hypMeanRadius hn hk K hw_pos hdW.hasDerivWithinAt)

/-- Convergence `ζ_k(K t) → 0` when `W_k(K t) ≥ 0` and `W_k(K t) → 0` along a filter `F`
(`1 ≤ n`, `k ≤ n`). -/
theorem tendsto_hypMeanRadius_zero {α : Type*} {F : Filter α} {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {K : α → Set (HypAmbient n)} (h0 : ∀ᶠ a in F, 0 ≤ hypQuermass n k (K a))
    (hlim : Tendsto (fun a ↦ hypQuermass n k (K a)) F (𝓝 0)) :
    Tendsto (fun a ↦ hypMeanRadius n k (K a)) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos_val : 0 < hypBallProfile n k (ε / 2) := by
    rw [← hypBallProfile_zero hn hk]
    exact strictMonoOn_hypBallProfile hn hk le_rfl (half_pos hε).le (half_pos hε)
  filter_upwards [h0, hlim.eventually (gt_mem_nhds hpos_val)] with a ha0 ha_lt
  have hra0 : 0 ≤ hypMeanRadius n k (K a) := hypMeanRadius_nonneg hn hk (K a) ha0
  have hfa := apply_hypBallProfile_meanRadius hn hk (K a) ha0
  have hra_lt : hypMeanRadius n k (K a) < ε / 2 := by
    by_contra! hle
    rcases hle.eq_or_lt with h_eq | h_lt
    · rw [h_eq, hfa] at ha_lt; linarith
    · have hle' := (strictMonoOn_hypBallProfile hn hk (half_pos hε).le hra0 h_lt).le
      rw [hfa] at hle'; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hra0]
  linarith

/-! ### 2. De Sitter Slice Profiles and Mean Radii -/

/-- Exact evaluation `deSitterSliceProfile n 0 0 = 0`. -/
@[simp, grind =] theorem deSitterSliceProfile_zero_zero (n : ℕ) :
    deSitterSliceProfile n 0 0 = 0 := by
  rw [deSitterSliceProfile_def, deSitterQuermass_zero, deSitterVol_coordSlabConst n le_rfl]
  simp

/-- Exact evaluation `deSitterSliceProfile n 1 0 = ω_n / (n + 1)`. -/
@[simp, grind =] theorem deSitterSliceProfile_one_zero (n : ℕ) :
    deSitterSliceProfile n 1 0 = ((n : ℝ) + 1)⁻¹ * TauCeti.roundSphereVolume n := by
  rw [deSitterSliceProfile_def, deSitterQuermass_one, deSitterArea_coordSlabConst n le_rfl]
  simp

/-- Derivative of `deSitterSliceProfile n k` for `s > 0` (`1 ≤ n`, `k ≤ n`). -/
theorem hasDerivAt_deSitterSliceProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deSitterSliceProfile n k)
      (((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
        (TauCeti.roundSphereVolume n * (Real.cosh s ^ (n - k) * Real.sinh s ^ k))) s := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · have hcongr : deSitterSliceProfile n 0 =ᶠ[𝓝 s] fun t ↦
          TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..t, Real.cosh u ^ n :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ by
          rw [deSitterSliceProfile_def, deSitterQuermass_zero,
            deSitterVol_coordSlabConst n ht.le]
      have hint : IntervalIntegrable (fun u : ℝ ↦ Real.cosh u ^ n) volume 0 s :=
        (by fun_prop : Continuous _).intervalIntegrable 0 s
      have hd_int : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, Real.cosh u ^ n)
          (Real.cosh s ^ n) s :=
        intervalIntegral.integral_hasDerivAt_right hint
          ((by fun_prop : Continuous _).stronglyMeasurableAtFilter _ _)
          (by fun_prop : Continuous _).continuousAt
      refine ((hd_int.const_mul (TauCeti.roundSphereVolume n)).congr_of_eventuallyEq
        hcongr).congr_deriv ?_
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_zero, Nat.sub_zero, sub_zero, pow_zero, mul_one]
      field_simp [hn0]
    · have hcongr : deSitterSliceProfile n 1 =ᶠ[𝓝 s] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.cosh t ^ n) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ by
          rw [deSitterSliceProfile_def, deSitterQuermass_one,
            deSitterArea_coordSlabConst n ht.le]
      have hd_pow : HasDerivAt (fun t ↦ Real.cosh t ^ n)
          ((n : ℝ) * Real.cosh s ^ (n - 1) * Real.sinh s) s :=
        ((hasDerivAt_pow n (Real.cosh s)).comp s (Real.hasDerivAt_cosh s)).congr_deriv (by ring)
      refine (((hd_pow.const_mul (TauCeti.roundSphereVolume n)).const_mul
        ((n : ℝ) + 1)⁻¹).congr_of_eventuallyEq hcongr).congr_deriv ?_
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_one, pow_one]
      field_simp [hn0]
      ring
    · have hm1 : m + 1 ≤ n := by omega
      have hcongr : deSitterSliceProfile n (m + 2) =ᶠ[𝓝 s] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
              (Real.cosh t ^ (n - (m + 1)) * Real.sinh t ^ (m + 1))) -
            (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * deSitterSliceProfile n m t :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ by
          rw [deSitterSliceProfile_def, deSitterQuermass_add_two,
            deSitterCurvIntegral_coordSlabConst n (m + 1) hm1 ht.le, ← deSitterSliceProfile_def]
      have hd_cosh : HasDerivAt (fun t ↦ Real.cosh t ^ (n - (m + 1)))
          (((n - (m + 1) : ℕ) : ℝ) * Real.cosh s ^ (n - (m + 1) - 1) * Real.sinh s) s :=
        ((hasDerivAt_pow (n - (m + 1)) (Real.cosh s)).comp s
          (Real.hasDerivAt_cosh s)).congr_deriv (by ring)
      have hd_sinh : HasDerivAt (fun t ↦ Real.sinh t ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * Real.sinh s ^ m * Real.cosh s) s :=
        ((hasDerivAt_pow (m + 1) (Real.sinh s)).comp s (Real.hasDerivAt_sinh s)).congr_deriv (by
          simp only [Nat.add_sub_cancel])
      have hd_prod := hd_cosh.mul hd_sinh
      have hd_term1 := (hd_prod.const_mul (TauCeti.roundSphereVolume n)).const_mul ((n : ℝ) + 1)⁻¹
      have hd_m := (ih m (by omega) (by omega)).const_mul (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ)))
      refine ((hd_term1.sub hd_m).congr_of_eventuallyEq hcongr).congr_deriv ?_
      have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnm_pos : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr (by omega); linarith
      have hsub1 : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_add, Nat.cast_one]; ring
      have hpow_cosh : Real.cosh s ^ (n - m) = Real.cosh s ^ (n - (m + 1)) * Real.cosh s := by
        rw [← pow_succ, show n - (m + 1) + 1 = n - m by omega]
      have hpow_sinh : Real.sinh s ^ (m + 2) = Real.sinh s ^ m * Real.sinh s ^ 2 := by
        rw [← pow_add]
      have hsinh2 : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq s]
      rcases eq_or_lt_of_le hm1 with heq | hlt
      · have hnm0 : n - (m + 1) = 0 := by omega
        have hnm2 : n - (m + 2) = 0 := by omega
        have hm_eq : (m : ℝ) + 1 = n := by exact_mod_cast heq
        rw [hnm0, hnm2, Nat.cast_zero]
        simp only [pow_zero, zero_mul, one_mul, zero_add]
        rw [hpow_cosh, hnm0, pow_zero, one_mul, hpow_sinh]
        simp only [Nat.cast_add, Nat.cast_one]
        rw [show (n : ℝ) + 1 - ((m : ℝ) + 1 + 1) = 0 by linarith, zero_div, zero_mul]
        field_simp [hnpos, hnm_pos]
        rw [← hm_eq]
        ring
      · have hpow_cosh'' : Real.cosh s ^ (n - (m + 1)) =
            Real.cosh s ^ (n - (m + 1) - 1) * Real.cosh s := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hpow_cosh2 : Real.cosh s ^ (n - (m + 2)) = Real.cosh s ^ (n - (m + 1) - 1) := by
          rw [show n - (m + 2) = n - (m + 1) - 1 by omega]
        rw [hsub1, hpow_cosh2, hpow_cosh, hpow_cosh'', hpow_sinh]
        simp only [Nat.cast_add, Nat.cast_one]
        field_simp [hnpos, hnm_pos]
        ring_nf

/-- Continuity of `deSitterSliceProfile n k` on `[0, ∞)` (`k ≤ n`). -/
theorem continuousOn_deSitterSliceProfile {n k : ℕ} (hk : k ≤ n) :
    ContinuousOn (deSitterSliceProfile n k) (Ici (0 : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · have heq : EqOn (deSitterSliceProfile n 0)
          (fun t ↦ TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..t, Real.cosh u ^ n)
          (Ici (0 : ℝ)) := fun t ht ↦ by
        rw [deSitterSliceProfile_def, deSitterQuermass_zero, deSitterVol_coordSlabConst n ht]
      have hcont : Continuous (fun t ↦ TauCeti.roundSphereVolume n *
          ∫ u in (0 : ℝ)..t, Real.cosh u ^ n) :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0)
      exact hcont.continuousOn.congr heq
    · have heq : EqOn (deSitterSliceProfile n 1)
          (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.cosh t ^ n))
          (Ici (0 : ℝ)) := fun t ht ↦ by
        rw [deSitterSliceProfile_def, deSitterQuermass_one, deSitterArea_coordSlabConst n ht]
      exact (by fun_prop : Continuous _).continuousOn.congr heq
    · have hm1 : m + 1 ≤ n := by omega
      have heq : EqOn (deSitterSliceProfile n (m + 2))
          (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
              (Real.cosh t ^ (n - (m + 1)) * Real.sinh t ^ (m + 1))) -
            (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * deSitterSliceProfile n m t)
          (Ici (0 : ℝ)) := fun t ht ↦ by
        rw [deSitterSliceProfile_def, deSitterQuermass_add_two,
          deSitterCurvIntegral_coordSlabConst n (m + 1) hm1 ht, ← deSitterSliceProfile_def]
      exact (((by fun_prop : Continuous _).continuousOn).sub
        (continuousOn_const.mul (ih m (by omega) (by omega)))).congr heq

/-- Strict monotonicity of `deSitterSliceProfile n k` on `[0, ∞)` (`1 ≤ n`, `k ≤ n`). -/
theorem strictMonoOn_deSitterSliceProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    StrictMonoOn (deSitterSliceProfile n k) (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuousOn_deSitterSliceProfile hk)
    (f' := fun s ↦ ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * (Real.cosh s ^ (n - k) * Real.sinh s ^ k)))
    (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [interior_Ici] at hs
    exact (hasDerivAt_deSitterSliceProfile hn hk hs).hasDerivWithinAt
  · rw [interior_Ici] at hs
    have h1 : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith
    have h2 := TauCeti.roundSphereVolume_pos n
    have hcosh : 0 < Real.cosh s := Real.cosh_pos s
    have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    positivity

/-- Unbounded growth `deSitterSliceProfile n k r → +∞` as `r → +∞` (`1 ≤ n`, `k ≤ n`). -/
theorem tendsto_deSitterSliceProfile_atTop {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Tendsto (deSitterSliceProfile n k) atTop atTop := by
  have hc : 0 < ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * (Real.cosh 1 ^ (n - k) * Real.sinh 1 ^ k)) := by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith
    have h2 := TauCeti.roundSphereVolume_pos n
    have hcosh : 0 < Real.cosh 1 := Real.cosh_pos 1
    have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    positivity
  set c := ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
    (TauCeti.roundSphereVolume n * (Real.cosh 1 ^ (n - k) * Real.sinh 1 ^ k))
  have hlin : Tendsto (fun r : ℝ ↦ deSitterSliceProfile n k 1 + c * (r - 1)) atTop atTop := by
    have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun b ↦ ⟨b + 1, fun r hr ↦ by linarith⟩
    have hmul : Tendsto (fun r : ℝ ↦ c * (r - 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc hsub
    rw [tendsto_atTop_atTop] at hmul ⊢
    intro b
    obtain ⟨M, hM⟩ := hmul (b - deSitterSliceProfile n k 1)
    exact ⟨M, fun r hr ↦ by linarith [hM r hr]⟩
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rcases hr.eq_or_lt with rfl | hgt
  · simp
  · have hmvt : ∃ ξ ∈ Ioo (1 : ℝ) r,
        ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
          (TauCeti.roundSphereVolume n * (Real.cosh ξ ^ (n - k) * Real.sinh ξ ^ k)) =
          (deSitterSliceProfile n k r - deSitterSliceProfile n k 1) / (r - 1) :=
      exists_hasDerivAt_eq_slope (deSitterSliceProfile n k) _ hgt
        ((continuousOn_deSitterSliceProfile hk).mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr zero_le_one)))
        fun x hx ↦ hasDerivAt_deSitterSliceProfile hn hk (zero_lt_one.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    have hcosh_le : Real.cosh 1 ≤ Real.cosh ξ := by
      rw [Real.cosh_le_cosh, abs_of_pos zero_lt_one, abs_of_pos (zero_lt_one.trans hξ.1)]
      exact hξ.1.le
    have hsinh_le : Real.sinh 1 ≤ Real.sinh ξ := Real.sinh_le_sinh.mpr hξ.1.le
    have hder_le : c ≤ ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
        (TauCeti.roundSphereVolume n * (Real.cosh ξ ^ (n - k) * Real.sinh ξ ^ k)) := by
      have h1 : (0 : ℝ) < ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) := by
        have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
        exact div_pos (by linarith) (by positivity)
      have h2 := TauCeti.roundSphereVolume_pos n
      have hpow1 : Real.cosh 1 ^ (n - k) ≤ Real.cosh ξ ^ (n - k) :=
        pow_le_pow_left₀ (Real.cosh_pos 1).le hcosh_le _
      have hpow2 : Real.sinh 1 ^ k ≤ Real.sinh ξ ^ k :=
        pow_le_pow_left₀ (Real.sinh_pos_iff.mpr zero_lt_one).le hsinh_le _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul hpow1 hpow2 (by positivity) (by positivity)) h2.le) h1.le
    rw [hslope, le_div_iff₀ (sub_pos.mpr hgt)] at hder_le
    linarith

/-- Definition identity `W_k(B_s^*) = deSitterSliceProfile n k s`. -/
theorem deSitterQuermass_coordSlabConst (n k : ℕ) (s : ℝ) :
    deSitterQuermass n k (deSitterCoordSlabConst n s) = deSitterSliceProfile n k s := rfl

/-- Exact de Sitter mean radius of `deSitterCoordSlabConst n s` for `s ≥ 0` (`1 ≤ n`, `k ≤ n`). -/
theorem deSitterMeanRadius_coordSlabConst {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {s : ℝ}
    (hs : 0 ≤ s) :
    deSitterMeanRadius n k (deSitterCoordSlabConst n s) = s := by
  rw [deSitterMeanRadius_def, deSitterQuermass_coordSlabConst]
  refine le_antisymm (csSup_le ⟨s, hs, le_rfl⟩ fun t ht ↦ ?_)
    (le_csSup ⟨s, fun t ht ↦ ?_⟩ ⟨hs, le_rfl⟩)
  · by_contra! hgt
    exact absurd ((strictMonoOn_deSitterSliceProfile hn hk) hs ht.1 hgt) (not_lt.mpr ht.2)
  · by_contra! hgt
    exact absurd ((strictMonoOn_deSitterSliceProfile hn hk) hs ht.1 hgt) (not_lt.mpr ht.2)

/-- Inverse identity `f_k(ζ_k(K)) = W_k(K)` whenever `W_k(K) ≥ f_k(0)` (`1 ≤ n`, `k ≤ n`). -/
theorem apply_deSitterSliceProfile_meanRadius {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : Set (DeSitterAmbient n)) (h0 : deSitterSliceProfile n k 0 ≤ deSitterQuermass n k K) :
    deSitterSliceProfile n k (deSitterMeanRadius n k K) = deSitterQuermass n k K := by
  have hmem : deSitterMeanRadius n k K ∈ Ici (0 : ℝ) := by
    rw [deSitterMeanRadius_def]
    have hbdd :
        BddAbove {r ∈ Ici (0 : ℝ) | deSitterSliceProfile n k r ≤ deSitterQuermass n k K} := by
      obtain ⟨R, hR⟩ := (tendsto_deSitterSliceProfile_atTop hn hk).eventually_gt_atTop
        (deSitterQuermass n k K) |>.exists_forall_of_atTop
      refine ⟨max R 0, fun r hr ↦ ?_⟩
      by_contra! hgt
      exact (not_lt.mpr hr.2) (hR r ((le_max_left R 0).trans hgt.le))
    exact le_csSup hbdd ⟨le_rfl, h0⟩
  rw [deSitterMeanRadius_def] at hmem ⊢
  set S := {r ∈ Ici (0 : ℝ) | deSitterSliceProfile n k r ≤ deSitterQuermass n k K}
  have hne : S.Nonempty := ⟨0, le_rfl, h0⟩
  have hbdd : BddAbove S := by
    obtain ⟨R, hR⟩ := (tendsto_deSitterSliceProfile_atTop hn hk).eventually_gt_atTop
      (deSitterQuermass n k K) |>.exists_forall_of_atTop
    refine ⟨max R 0, fun r hr ↦ ?_⟩
    by_contra! hgt
    exact (not_lt.mpr hr.2) (hR r ((le_max_left R 0).trans hgt.le))
  have hle : deSitterSliceProfile n k (sSup S) ≤ deSitterQuermass n k K := by
    by_contra! hgt
    have hcont : ContinuousWithinAt (deSitterSliceProfile n k) (Ici 0) (sSup S) :=
      continuousOn_deSitterSliceProfile hk _ hmem
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (hcont.tendsto.eventually (lt_mem_nhds hgt))
    obtain ⟨s, hs_in, hs_gt⟩ := exists_lt_of_lt_csSup hne (show sSup S - δ / 2 < sSup S by linarith)
    have hs_dist : s ∈ Metric.ball (sSup S) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (le_csSup hbdd hs_in))]
      linarith
    exact (not_lt.mpr hs_in.2) (hδ_prop ⟨hs_dist, hs_in.1⟩)
  refine le_antisymm hle ?_
  by_contra! hlt
  have hcont : ContinuousWithinAt (deSitterSliceProfile n k) (Ici 0) (sSup S) :=
    continuousOn_deSitterSliceProfile hk _ hmem
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (hcont.tendsto.eventually (gt_mem_nhds hlt))
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hs_dist : sSup S + δ / 2 ∈ Metric.ball (sSup S) δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ2]
    linarith [hδ]
  have hs_in : sSup S + δ / 2 ∈ S :=
    ⟨add_nonneg hmem hδ2.le, (hδ_prop ⟨hs_dist, add_nonneg hmem hδ2.le⟩).le⟩
  have hsup : sSup S + δ / 2 ≤ sSup S := le_csSup hbdd hs_in
  linarith

/-- Positivity `ζ_k(K) > 0` whenever `W_k(K) > f_k(0)` (`1 ≤ n`, `k ≤ n`). -/
theorem deSitterMeanRadius_pos_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : Set (DeSitterAmbient n)) (hgt : deSitterSliceProfile n k 0 < deSitterQuermass n k K) :
    0 < deSitterMeanRadius n k K := by
  have hmem : 0 ≤ deSitterMeanRadius n k K := by
    rw [deSitterMeanRadius_def]
    have hbdd :
        BddAbove {r ∈ Ici (0 : ℝ) | deSitterSliceProfile n k r ≤ deSitterQuermass n k K} := by
      obtain ⟨R, hR⟩ := (tendsto_deSitterSliceProfile_atTop hn hk).eventually_gt_atTop
        (deSitterQuermass n k K) |>.exists_forall_of_atTop
      refine ⟨max R 0, fun r hr ↦ ?_⟩
      by_contra! hgt'
      exact (not_lt.mpr hr.2) (hR r ((le_max_left R 0).trans hgt'.le))
    exact le_csSup hbdd ⟨le_rfl, hgt.le⟩
  refine lt_of_le_of_ne hmem ?_
  intro heq
  have hfa := apply_deSitterSliceProfile_meanRadius hn hk K hgt.le
  rw [← heq] at hfa
  linarith

/-! ### 3. Double-Factorial Ratios, Spherical Half-Limits, and de Sitter Zero-Limits -/

private lemma doubleFactorial_zero_eq : (0 : ℕ).doubleFactorial = 1 := rfl

private lemma doubleFactorial_one_eq : (1 : ℕ).doubleFactorial = 1 := rfl

private lemma even_add_two_iff (m : ℕ) : Even (m + 2) ↔ Even m := by
  rw [Nat.even_add]; simp

/-- Ratio `ω_{n+1} / ω_n` expressed in terms of double factorials (`n ≥ 0`). -/
theorem roundSphereVolume_succ_div (n : ℕ) :
    TauCeti.roundSphereVolume (n + 1) / TauCeti.roundSphereVolume n =
      (if Even n then Real.pi * ((n - 1 : ℕ).doubleFactorial : ℝ) / ((n : ℕ).doubleFactorial : ℝ)
        else 2 * ((n - 1 : ℕ).doubleFactorial : ℝ) / ((n : ℕ).doubleFactorial : ℝ)) := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hpi : Real.pi ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) =
      Real.pi ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub Real.pi_pos]
    congr 1; push_cast; ring
  have hgam1 : ((((n + 1 : ℕ) : ℝ) + 1) / 2) = ((n : ℝ) + 2) / 2 := by push_cast; ring
  have hgn : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgn2 : Real.Gamma (((n : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_half : Real.pi ^ (1 / 2 : ℝ) = Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow]
  have h_eq : (2 * Real.pi ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2) /
        Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2)) /
      (2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) =
      Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 2) / 2) := by
    calc (2 * Real.pi ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2) / Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2)) /
          (2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2))
        = (Real.pi ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) *
            Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2) := by
          field_simp [hgn, hgn2, hgam1]
      _ = Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 2) / 2) := by
          rw [hpi, hpi_half, hgam1]
  rw [h_eq]
  clear h_eq hpi hgam1 hgn hgn2 hpi_half
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp only [Nat.cast_zero, zero_add, Nat.zero_sub,
        doubleFactorial_zero_eq, Nat.cast_one, mul_one, div_one]
      have h0 : Even 0 := ⟨0, rfl⟩
      simp only [h0, ↓reduceIte]
      rw [Real.Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
        Real.mul_self_sqrt Real.pi_pos.le]
    · simp only [zero_add, Nat.cast_one, Nat.sub_self,
        doubleFactorial_zero_eq, doubleFactorial_one_eq, mul_one, div_one]
      have hne : ¬ Even (0 + 1) := by decide
      simp only [hne, ↓reduceIte]
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
        show ((1 : ℝ) + 2) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsq]
    · have ih_m := ih m (by omega)
      have hrec1 : Real.Gamma ((((m + 2 : ℕ) : ℝ) + 1) / 2) =
          (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
        rw [show ((((m + 2 : ℕ) : ℝ) + 1) / 2) = (((m : ℝ) + 1) / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      have hrec2 : Real.Gamma ((((m + 2 : ℕ) : ℝ) + 2) / 2) =
          (((m : ℝ) + 2) / 2) * Real.Gamma (((m : ℝ) + 2) / 2) := by
        rw [show ((((m + 2 : ℕ) : ℝ) + 2) / 2) = (((m : ℝ) + 2) / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      have hLHS : Real.sqrt Real.pi * Real.Gamma ((((m + 1 + 1 : ℕ) : ℝ) + 1) / 2) /
            Real.Gamma ((((m + 1 + 1 : ℕ) : ℝ) + 2) / 2) =
          (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
            (Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 1) / 2) /
              Real.Gamma (((m : ℝ) + 2) / 2)) := by
        rw [show m + 1 + 1 = m + 2 by omega, hrec1, hrec2]
        field_simp
      rw [hLHS, ih_m]
      rcases m with _ | m'
      · have h21 : (2 - 1 : ℕ).doubleFactorial = 1 := rfl
        have h2 : (2 : ℕ).doubleFactorial = 2 := rfl
        have h0 : Even 0 := ⟨0, rfl⟩
        have h2e : Even (0 + 1 + 1) := ⟨1, rfl⟩
        simp only [h0, h2e, ↓reduceIte, Nat.cast_zero, zero_add, Nat.zero_sub,
          doubleFactorial_zero_eq, Nat.cast_one, mul_one, div_one,
          show 0 + 1 + 1 = 2 by rfl, h21, h2]
        push_cast; ring
      · have hsub : m' + 1 + 2 - 1 = m' + 1 - 1 + 2 := by omega
        have hdf1 : ((m' + 1 + 1 + 1 - 1 : ℕ).doubleFactorial : ℝ) =
            ((m' : ℝ) + 2) * ((m' + 1 - 1 : ℕ).doubleFactorial : ℝ) := by
          rw [show m' + 1 + 1 + 1 - 1 = m' + 1 + 2 - 1 by omega,
            hsub, Nat.doubleFactorial_add_two]; push_cast; ring
        have hdf2 : ((m' + 1 + 1 + 1 : ℕ).doubleFactorial : ℝ) =
            ((m' : ℝ) + 3) * ((m' + 1 : ℕ).doubleFactorial : ℝ) := by
          rw [show m' + 1 + 1 + 1 = m' + 1 + 2 by omega,
            Nat.doubleFactorial_add_two]; push_cast; ring
        have hm3 : (m' : ℝ) + 3 ≠ 0 := by positivity
        have hdfm : ((m' + 1 : ℕ).doubleFactorial : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.doubleFactorial_pos (m' + 1))).ne'
        by_cases hm : Even (m' + 1)
        · have hm2 : Even (m' + 1 + 1 + 1) := (even_add_two_iff _).mpr hm
          simp only [hm, hm2, ↓reduceIte, hdf1, hdf2]
          push_cast; field_simp [hm3, hdfm]; ring
        · have hm2 : ¬ Even (m' + 1 + 1 + 1) := fun h ↦ hm ((even_add_two_iff _).mp h)
          simp only [hm, hm2, ↓reduceIte, hdf1, hdf2]
          push_cast; field_simp [hm3, hdfm]; ring

/-- Exact closed-form limit $\lim_{r \to (\pi/2)^-} W_k(B_r \subset \mathbb{S}^{n+1})$
for `0 ≤ k ≤ n`. -/
def sphereHalfLimit (n k : ℕ) : ℝ :=
  match k with
  | 0 => TauCeti.roundSphereVolume (n + 1) / 2
  | m + 1 =>
      (if Even n ∧ Even (m + 1) then Real.pi / 2 else 1) *
        (TauCeti.roundSphereVolume n / ((n : ℝ) + 1) *
          (((m : ℕ).doubleFactorial : ℝ) * ((n - m : ℕ).doubleFactorial : ℝ) /
            ((n : ℕ).doubleFactorial : ℝ)))

/-- Closed-form limit $\lim_{r^* \to 0^+} W_k(B_{r^*}^* \subset \mathbb{S}_+^{n,1})$
for `0 ≤ k ≤ n`. -/
def deSitterZeroLimit (n k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 =>
      if Even m then
        (-1 : ℝ) ^ (m / 2) * (TauCeti.roundSphereVolume n / ((n : ℝ) + 1) *
          (((m : ℕ).doubleFactorial : ℝ) * ((n - m : ℕ).doubleFactorial : ℝ) /
            ((n : ℕ).doubleFactorial : ℝ)))
      else 0

theorem integral_sin_pow_zero_pi_div_two (n : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ n =
      (if Even n then (Real.pi / 2) *
          (((n - 1 : ℕ).doubleFactorial : ℝ) / ((n : ℕ).doubleFactorial : ℝ))
        else ((n - 1 : ℕ).doubleFactorial : ℝ) / ((n : ℕ).doubleFactorial : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · have h0 : Even 0 := ⟨0, rfl⟩
      simp [h0]
    · have hne : ¬ Even (0 + 1) := by decide
      simp [hne]
    · have ih_m := ih m (by omega)
      have hrec := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi / 2) m
      simp only [Real.sin_zero, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero m),
        zero_mul, mul_zero, sub_self, zero_div, zero_add] at hrec
      rw [show m + 1 + 1 = m + 2 by omega, hrec, ih_m]
      rcases m with _ | m'
      · have h0 : Even 0 := ⟨0, rfl⟩
        have h2e : Even 2 := ⟨1, rfl⟩
        have h21 : (2 - 1 : ℕ).doubleFactorial = 1 := rfl
        have h2 : (2 : ℕ).doubleFactorial = 2 := rfl
        simp only [h0, h2e, ↓reduceIte, Nat.cast_zero, zero_add, Nat.zero_sub,
          doubleFactorial_zero_eq, Nat.cast_one, div_one, mul_one, h21, h2]
        push_cast; ring
      · have hsub : m' + 1 + 2 - 1 = m' + 1 - 1 + 2 := by omega
        have hdf1 : ((m' + 1 + 2 - 1 : ℕ).doubleFactorial : ℝ) =
            ((m' : ℝ) + 2) * ((m' + 1 - 1 : ℕ).doubleFactorial : ℝ) := by
          rw [hsub, Nat.doubleFactorial_add_two]; push_cast; ring
        have hdf2 : ((m' + 1 + 2 : ℕ).doubleFactorial : ℝ) =
            ((m' : ℝ) + 3) * ((m' + 1 : ℕ).doubleFactorial : ℝ) := by
          rw [Nat.doubleFactorial_add_two]; push_cast; ring
        have hm3 : (m' : ℝ) + 3 ≠ 0 := by positivity
        have hdfm : ((m' + 1 : ℕ).doubleFactorial : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.doubleFactorial_pos (m' + 1))).ne'
        by_cases hm : Even (m' + 1)
        · have hm2 : Even (m' + 1 + 2) := (even_add_two_iff _).mpr hm
          simp only [hm, hm2, ↓reduceIte, hdf1, hdf2]
          push_cast; field_simp [hm3, hdfm]; ring
        · have hm2 : ¬ Even (m' + 1 + 2) := fun h ↦ hm ((even_add_two_iff _).mp h)
          simp only [hm, hm2, ↓reduceIte, hdf1, hdf2]
          push_cast; field_simp [hm3, hdfm]; ring

/-- Exact spherical half-limit $\lim_{r \to (\pi/2)^-} f_k(r) = \text{sphereHalfLimit } n\, k$
(`1 ≤ n`, `k ≤ n`). -/
theorem tendsto_sphereBallProfile_nhdsLT_pi_div_two {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Tendsto (sphereBallProfile n k) (𝓝[<] (Real.pi / 2)) (𝓝 (sphereHalfLimit n k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · have hcongr : sphereBallProfile n 0 =ᶠ[𝓝[<] (Real.pi / 2)] fun t ↦
          TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..t, Real.sin u ^ n := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioi.mem_nhds Real.pi_div_two_pos] with t ht ht_lt
        rw [sphereBallProfile_def, sphereQuermass_zero, sphereVol_geodesicBall hn _ ht ht_lt]
      have hcont : Continuous (fun t ↦ TauCeti.roundSphereVolume n *
          ∫ u in (0 : ℝ)..t, Real.sin u ^ n) :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0)
      have hlim := (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm
      have heq_lim : TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin u ^ n =
          sphereHalfLimit n 0 := by
        rw [integral_sin_pow_zero_pi_div_two, sphereHalfLimit]
        have hdiv := roundSphereVolume_succ_div n
        have hω := TauCeti.roundSphereVolume_pos n
        rw [div_eq_iff hω.ne'] at hdiv
        rw [hdiv]
        by_cases hn_ev : Even n <;> simp [hn_ev] <;> ring
      exact heq_lim ▸ hlim
    · have hcongr : sphereBallProfile n 1 =ᶠ[𝓝[<] (Real.pi / 2)] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sin t ^ n) := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioi.mem_nhds Real.pi_div_two_pos] with t ht ht_lt
        rw [sphereBallProfile_def, sphereQuermass_one, sphereArea_geodesicBall hn _ ht ht_lt]
      have hcont : Continuous (fun t ↦ ((n : ℝ) + 1)⁻¹ *
          (TauCeti.roundSphereVolume n * Real.sin t ^ n)) := by fun_prop
      have hlim := (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm
      have heq_lim : ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sin (Real.pi / 2) ^ n) =
          sphereHalfLimit n 1 := by
        have hndf : ((n : ℕ).doubleFactorial : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.doubleFactorial_pos n)).ne'
        have hodd : ¬ Even (0 + 1) := by decide
        simp only [Real.sin_pi_div_two, one_pow, mul_one, sphereHalfLimit, Nat.sub_zero,
          doubleFactorial_zero_eq, Nat.cast_one, one_mul, hodd, and_false, ↓reduceIte]
        field_simp [hndf]
      exact heq_lim ▸ hlim
    · have hm1 : m + 1 ≤ n := by omega
      have hcongr : sphereBallProfile n (m + 2) =ᶠ[𝓝[<] (Real.pi / 2)] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
              (Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1))) +
            (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereBallProfile n m t := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Ioi.mem_nhds Real.pi_div_two_pos] with t ht ht_lt
        rw [sphereBallProfile_def, sphereQuermass_add_two,
          sphereCurvIntegral_geodesicBall hn hm1 _ ht ht_lt, ← sphereBallProfile_def]
      have hlim_curv : Tendsto (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
            (Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1))))
          (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
        have hc : Continuous (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
            (Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1)))) := by fun_prop
        have h0 : ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
            (Real.sin (Real.pi / 2) ^ (n - (m + 1)) * Real.cos (Real.pi / 2) ^ (m + 1))) = 0 := by
          simp [Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero m)]
        exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_m := (ih m (by omega) (by omega)).const_mul
        (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ)))
      have hlim := (hlim_curv.add hlim_m).congr' hcongr.symm
      have heq_lim : 0 + (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereHalfLimit n m =
          sphereHalfLimit n (m + 2) := by
        rw [zero_add]
        rcases m with _ | m'
        · simp only [Nat.cast_zero, zero_add, sub_zero, sphereHalfLimit]
          have hω_div := roundSphereVolume_succ_div n
          have hω_pos := TauCeti.roundSphereVolume_pos n
          rw [div_eq_iff hω_pos.ne'] at hω_div
          rw [hω_div]
          have h1df : ((Nat.doubleFactorial 1 : ℕ) : ℝ) = 1 := by norm_num
          have hev2 : Even (1 + 1) := ⟨1, rfl⟩
          rw [h1df, one_mul]
          have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hndf : ((n : ℕ).doubleFactorial : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (Nat.doubleFactorial_pos n)).ne'
          by_cases hne : Even n <;> simp [hne, hev2] <;> field_simp [hn0, hndf]
        · simp only [sphereHalfLimit]
          have hsub_n : n - m' = (n - (m' + 2)) + 2 := by omega
          have hdf_m : ((m' + 2 : ℕ).doubleFactorial : ℝ) =
              ((m' : ℝ) + 2) * ((m' : ℕ).doubleFactorial : ℝ) := by
            rw [Nat.doubleFactorial_add_two]; push_cast; ring
          have hdf_nm : ((n - m' : ℕ).doubleFactorial : ℝ) =
              ((n : ℝ) - (m' : ℝ)) * ((n - (m' + 2) : ℕ).doubleFactorial : ℝ) := by
            rw [hsub_n, Nat.doubleFactorial_add_two, Nat.cast_mul, Nat.cast_add,
              Nat.cast_sub (by omega)]
            push_cast; ring
          have hnm_pos : (n : ℝ) + 1 - ((m' : ℝ) + 1) ≠ 0 := by
            have : (m' : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m' + 1 ≤ n)
            linarith
          have hn_pos : (n : ℝ) + 1 ≠ 0 := by positivity
          have hndf_pos : ((n : ℕ).doubleFactorial : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (Nat.doubleFactorial_pos n)).ne'
          have h1 : (((m' : ℝ) + 1 + 1) / ((n : ℝ) + 1 - ((m' : ℝ) + 1))) *
              ((if Even n ∧ Even (m' + 1) then Real.pi / 2 else 1) *
                (TauCeti.roundSphereVolume n / ((n : ℝ) + 1) *
                  (((m' : ℕ).doubleFactorial : ℝ) * ((n - m' : ℕ).doubleFactorial : ℝ) /
                    ((n : ℕ).doubleFactorial : ℝ)))) =
              (if Even n ∧ Even (m' + 1) then Real.pi / 2 else 1) *
                (TauCeti.roundSphereVolume n / ((n : ℝ) + 1) *
                  (((m' + 2 : ℕ).doubleFactorial : ℝ) * ((n - (m' + 2) : ℕ).doubleFactorial : ℝ) /
                    ((n : ℕ).doubleFactorial : ℝ))) := by
            rw [hdf_m, hdf_nm]
            field_simp [hnm_pos, hn_pos, hndf_pos]
            ring
          have hev_m : Even (m' + 1 + 1 + 1) ↔ Even (m' + 1) := by
            rw [show m' + 1 + 1 + 1 = (m' + 1) + 2 by omega]; exact even_add_two_iff _
          by_cases hn_ev : Even n <;> by_cases hm_ev : Even (m' + 1)
          · have hm2_ev : Even (m' + 1 + 1 + 1) := hev_m.mpr hm_ev
            simp only [Nat.cast_add, Nat.cast_one, hn_ev, hm_ev, hm2_ev, and_self, ↓reduceIte]
              at h1 ⊢
            simpa [show m' + 1 + 1 = m' + 2 by omega,
              show n - (m' + 1 + 1) = n - (m' + 2) by omega] using h1
          · have hm2_ev : ¬ Even (m' + 1 + 1 + 1) := fun h ↦ hm_ev (hev_m.mp h)
            simp only [Nat.cast_add, Nat.cast_one, hn_ev, hm_ev, hm2_ev, and_false, ↓reduceIte]
              at h1 ⊢
            simpa [show m' + 1 + 1 = m' + 2 by omega,
              show n - (m' + 1 + 1) = n - (m' + 2) by omega] using h1
          · have hm2_ev : Even (m' + 1 + 1 + 1) := hev_m.mpr hm_ev
            simp only [Nat.cast_add, Nat.cast_one, hn_ev, hm_ev, hm2_ev, false_and, ↓reduceIte]
              at h1 ⊢
            simpa [show m' + 1 + 1 = m' + 2 by omega,
              show n - (m' + 1 + 1) = n - (m' + 2) by omega] using h1
          · have hm2_ev : ¬ Even (m' + 1 + 1 + 1) := fun h ↦ hm_ev (hev_m.mp h)
            simp only [Nat.cast_add, Nat.cast_one, hn_ev, hm_ev, hm2_ev, false_and, ↓reduceIte]
              at h1 ⊢
            simpa [show m' + 1 + 1 = m' + 2 by omega,
              show n - (m' + 1 + 1) = n - (m' + 2) by omega] using h1
      exact heq_lim ▸ hlim

/-- Equivalence between `deSitterZeroLimit` and `deSitterSliceProfile n k 0` (`1 ≤ n`, `k ≤ n`). -/
theorem deSitterZeroLimit_eq_profile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    deSitterZeroLimit n k = deSitterSliceProfile n k 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [deSitterZeroLimit, deSitterSliceProfile_zero_zero]
    · have h0 : Even 0 := ⟨0, rfl⟩
      have hndf : ((n : ℕ).doubleFactorial : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.doubleFactorial_pos n)).ne'
      have hdiv0 : (0 : ℕ) / 2 = 0 := rfl
      rw [deSitterSliceProfile_one_zero]
      simp only [deSitterZeroLimit, h0, ↓reduceIte, hdiv0, pow_zero, one_mul, Nat.sub_zero,
        doubleFactorial_zero_eq, Nat.cast_one]
      field_simp [hndf]
    · have hm1 : m + 1 ≤ n := by omega
      have hrec : deSitterSliceProfile n (m + 2) 0 =
          -(((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * deSitterSliceProfile n m 0 := by
        rw [deSitterSliceProfile_def, deSitterQuermass_add_two,
          deSitterCurvIntegral_coordSlabConst n (m + 1) hm1 le_rfl]
        simp [← deSitterSliceProfile_def]
      rw [hrec, ← ih m (by omega) (by omega)]
      rcases m with _ | m'
      · have hodd : ¬ Even 1 := by decide
        simp [deSitterZeroLimit, hodd]
      · simp only [deSitterZeroLimit]
        have hsub_n : n - m' = (n - (m' + 2)) + 2 := by omega
        have hdf_m : ((m' + 2 : ℕ).doubleFactorial : ℝ) =
            ((m' : ℝ) + 2) * ((m' : ℕ).doubleFactorial : ℝ) := by
          rw [Nat.doubleFactorial_add_two]; push_cast; ring
        have hdf_nm : ((n - m' : ℕ).doubleFactorial : ℝ) =
            ((n : ℝ) - (m' : ℝ)) * ((n - (m' + 2) : ℕ).doubleFactorial : ℝ) := by
          rw [hsub_n, Nat.doubleFactorial_add_two, Nat.cast_mul, Nat.cast_add,
            Nat.cast_sub (by omega)]
          push_cast; ring
        have hnm_pos : (n : ℝ) + 1 - ((m' : ℝ) + 1) ≠ 0 := by
          have : (m' : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m' + 1 ≤ n)
          linarith
        have hn_pos : (n : ℝ) + 1 ≠ 0 := by positivity
        have hndf_pos : ((n : ℕ).doubleFactorial : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.doubleFactorial_pos n)).ne'
        by_cases hm' : Even m'
        · have hm2 : Even (m' + 2) := (even_add_two_iff m').mpr hm'
          simp only [hm', hm2, ↓reduceIte]
          have hpow : (-1 : ℝ) ^ ((m' + 2) / 2) = -((-1 : ℝ) ^ (m' / 2)) := by
            rw [show (m' + 2) / 2 = m' / 2 + 1 by omega, pow_succ]; ring
          rw [hpow, hdf_m, hdf_nm]
          simp only [Nat.cast_add, Nat.cast_one]
          field_simp [hnm_pos, hn_pos, hndf_pos]
          ring
        · have hm2 : ¬ Even (m' + 2) := fun h ↦ hm' ((even_add_two_iff m').mp h)
          simp [hm', hm2]

/-- Continuity limit $\lim_{r^* \to 0^+} f_k^*(r^*) = \text{deSitterZeroLimit } n\, k$
(`1 ≤ n`, `k ≤ n`). -/
theorem tendsto_deSitterSliceProfile_nhdsGT_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Tendsto (deSitterSliceProfile n k) (𝓝[>] 0) (𝓝 (deSitterZeroLimit n k)) := by
  rw [deSitterZeroLimit_eq_profile hn hk]
  exact (continuousOn_deSitterSliceProfile hk 0 le_rfl).tendsto.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

end SpaceForm
