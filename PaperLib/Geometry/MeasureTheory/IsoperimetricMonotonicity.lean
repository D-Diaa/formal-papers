module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Isoperimetric Monotonicity, Fubini Ball Averaging, and Layer-Cake Estimates

Reusable geometric measure theory and real-analytic differential inequality infrastructure:

1. **Almgren--Neves isoperimetric monotonicity differential inequalities**:
   Given a monotone volume profile `f` and a nonnegative radial area density `g` linked by the
   coarea inequality `∫ r in a..b, g r ≤ f b - f a` and an almost-everywhere `n`-dimensional
   isoperimetric inequality `f r ≤ A * (g r) ^ (n / (n - 1))`, an absolutely continuous lower
   envelope and the right-slope fencing theorem yield explicit polynomial volume growth lower bounds
   in both the coarse constant-coefficient case (`coarse_isoperimetric_volume_lower_bound`) and the
   perturbed linear-error case (`sharp_isoperimetric_volume_lower_bound_inv`,
   `sharp_isoperimetric_volume_lower_bound`). We complement these with a differential cone
   monotonicity theorem (`cone_monotonicity_of_deriv_le`), a Euclidean saturation witness
   (`euclidean_ball_saturates_isoperimetric_bound`), and a subcritical cone vanishing witness
   (`tendsto_rpow_neg_mul_pow_zero`, `cone_monotonicity_strict_subcritical_witness`).
2. **Fubini ball-averaging measure transfer** (`fubini_ball_averaging_lower_bound`):
   Transfers weighted exponential integrals `∫ exp (-ρ)` between two finite measures on a
   second-countable pseudometric Borel space using uniform lower/upper ball-measure bounds and the
   Lipschitz oscillation of `ρ`.
3. **Three-regime layer-cake tail-to-$L^1$ estimates**:
   Converts three-regime tail bounds on a bounded measurable nonnegative function into an explicit
   $L^1$ integral bound (`integral_le_of_three_regime_tail`), derives the polynomial scaling rate
   `ε ^ (1 / (4 * n) + 1 / (4 * n ^ 2))` for `n ≥ 2` (`three_regime_tail_power_bound_of_two_le`),
   and proves logarithmic failure at `n = 1` (`three_regime_tail_dim_one_log_lower`).

## Main declarations

- `MeasureTheory.coarse_isoperimetric_volume_lower_bound`,
  `MeasureTheory.coarse_isoperimetric_volume_lower_bound_Icc`
- `MeasureTheory.sharp_isoperimetric_volume_lower_bound_inv`,
  `MeasureTheory.sharp_isoperimetric_volume_lower_bound`,
  `MeasureTheory.sharp_isoperimetric_volume_lower_bound_Icc`
- `MeasureTheory.cone_monotonicity_of_deriv_le`,
  `MeasureTheory.tendsto_rpow_neg_mul_pow_zero`,
  `MeasureTheory.euclidean_ball_saturates_isoperimetric_bound`,
  `MeasureTheory.cone_monotonicity_strict_subcritical_witness`
- `MeasureTheory.fubini_ball_averaging_lower_bound`
- `MeasureTheory.integral_le_of_three_regime_tail`,
  `MeasureTheory.three_regime_tail_power_bound_of_two_le`,
  `MeasureTheory.three_regime_tail_dim_one_log_lower`
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Part 1: Almgren--Neves Isoperimetric Monotonicity Differential Inequalities -/

section IsoperimetricMonotonicity

/-- Right-slope fencing step: if a nonnegative monotone integrand `h` on `[a, r]` satisfies
`F x := f a + ∫ s in a..x, h s ≤ f x` and `c * (f x) ^ ((n - 1) / n) ≤ h x` on `[a, r]` with
`0 < f a`, then `c / n * (r - a) ≤ (f r) ^ (1 / n)`. -/
private lemma rpow_primitive_linear_lower_bound {n : ℕ} (hn : 2 ≤ n) {a r c : ℝ}
    (har : a < r) (hc_pos : 0 < c) {f h : ℝ → ℝ}
    (hfa_pos : 0 < f a)
    (hh_mono : MonotoneOn h (Icc a r))
    (hh_nonneg : ∀ s ∈ Icc a r, 0 ≤ h s)
    (hh_int : ∀ u v, a ≤ u → u ≤ v → v ≤ r → IntervalIntegrable h volume u v)
    (hF_le_f : ∀ x ∈ Icc a r, f a + ∫ s in a..x, h s ≤ f x)
    (hh_ge : ∀ x ∈ Icc a r, c * (f x) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ h x) :
    c / (n : ℝ) * (r - a) ≤ (f r) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set p : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hp_pos : 0 < p := div_pos hn1_pos hn_pos
  let F : ℝ → ℝ := fun x ↦ f a + ∫ s in a..x, h s
  have hF_pos : ∀ x ∈ Icc a r, 0 < F x := fun x hx ↦ by
    have h0 : 0 ≤ ∫ s in a..x, h s :=
      intervalIntegral.integral_nonneg hx.1 fun s hs ↦ hh_nonneg s ⟨hs.1, hs.2.trans hx.2⟩
    dsimp only [F]
    linarith
  have hF_cont : ContinuousOn F (Icc a r) := by
    have hh_Icc : IntegrableOn h (Icc a r) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr (hh_int a r le_rfl har.le le_rfl).1
    exact continuousOn_const.add <| (intervalIntegral.continuousOn_primitive hh_Icc).congr
      fun x hx ↦ intervalIntegral.integral_of_le hx.1
  let G : ℝ → ℝ := fun x ↦ (F x) ^ (1 / (n : ℝ))
  have hG_cont : ContinuousOn G (Icc a r) := fun x hx ↦
    (hF_cont x hx).rpow_const (Or.inl (hF_pos x hx).ne')
  let B : ℝ → ℝ := fun x ↦ -(G a + c / (n : ℝ) * (x - a))
  have hB_deriv : ∀ x ∈ Ico a r, HasDerivWithinAt B (-(c / (n : ℝ))) (Ici x) x := fun x _ ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1 : HasDerivAt B (-(c / (n : ℝ) * 1)) x :=
      ((hid.const_mul (c / (n : ℝ))).const_add (G a)).neg
    simpa only [mul_one] using h1.hasDerivWithinAt
  have hfence : ∀ x ∈ Icc a r, -G x ≤ B x := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary hG_cont.neg (by simp [B])
      (by fun_prop) hB_deriv fun x hx t ht ↦ ?_
    let L : ℝ → ℝ := fun z ↦ (F x + h x * (z - x)) ^ (1 / (n : ℝ))
    have hxIcc : x ∈ Icc a r := Ico_subset_Icc_self hx
    have hFx_pos : 0 < F x := hF_pos x hxIcc
    have hL_deriv : HasDerivAt (fun z ↦ -L z)
        (-((1 / (n : ℝ)) * (F x) ^ (1 / (n : ℝ) - 1) * h x)) x := by
      have hlin : HasDerivAt (fun z ↦ F x + h x * (z - x)) (h x) x := by
        simpa using (((hasDerivAt_id x).sub_const x).const_mul (h x)).const_add (F x)
      have hne : F x + h x * (x - x) ≠ 0 := by simpa using hFx_pos.ne'
      have hrpow := (hlin.rpow_const (p := 1 / (n : ℝ)) (Or.inl hne)).fun_neg
      simpa [L, mul_assoc, mul_left_comm, mul_comm] using hrpow
    have hd_le : -((1 / (n : ℝ)) * (F x) ^ (1 / (n : ℝ) - 1) * h x) ≤ -(c / (n : ℝ)) := by
      rw [neg_le_neg_iff]
      have hexp : 1 / (n : ℝ) - 1 = -p := by
        dsimp only [p]
        field_simp [hn_pos.ne']
        ring
      rw [hexp]
      have hmul1 : c * (F x) ^ p ≤ h x :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hFx_pos.le (hF_le_f x hxIcc) hp_pos.le)
          hc_pos.le).trans (hh_ge x hxIcc)
      have hmul2 := mul_le_mul_of_nonneg_left hmul1
        (show 0 ≤ (1 / (n : ℝ)) * (F x) ^ (-p) by positivity)
      have hcancel : (F x) ^ (-p) * (F x) ^ p = 1 := by
        rw [← Real.rpow_add hFx_pos, neg_add_cancel, Real.rpow_zero]
      have heq : (1 / (n : ℝ)) * (F x) ^ (-p) * (c * (F x) ^ p) = c / (n : ℝ) := by
        calc
          (1 / (n : ℝ)) * (F x) ^ (-p) * (c * (F x) ^ p)
              = (c / (n : ℝ)) * ((F x) ^ (-p) * (F x) ^ p) := by ring
          _ = c / (n : ℝ) := by rw [hcancel, mul_one]
      linarith
    have hL_slope : ∀ᶠ z in 𝓝[>] x, slope (fun z ↦ -L z) x z < t :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1
        hL_deriv.hasDerivWithinAt.Ioi_of_Ici (Iio_mem_nhds (lt_of_le_of_lt hd_le ht))
    have h_ev : ∀ᶠ z in 𝓝[>] x, slope (fun z ↦ -G z) x z < t := by
      filter_upwards [hL_slope, Ioc_mem_nhdsGT hx.2] with z hzL hzIoc
      have hxz : 0 < z - x := sub_pos.mpr hzIoc.1
      have hFz_sub : F z - F x = ∫ s in x..z, h s := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hh_int a x le_rfl hx.1 hx.2.le) (hh_int x z hx.1 hzIoc.1.le hzIoc.2)
        dsimp only [F]
        linarith
      have h_int_lb : h x * (z - x) ≤ ∫ s in x..z, h s := by
        rw [← show ∫ _ in x..z, h x = h x * (z - x) by simp [mul_comm]]
        exact intervalIntegral.integral_mono_on hzIoc.1.le intervalIntegrable_const
          (hh_int x z hx.1 hzIoc.1.le hzIoc.2) fun s hs ↦
            hh_mono hxIcc ⟨hx.1.trans hs.1, hs.2.trans hzIoc.2⟩ hs.1
      have hLG : L z ≤ G z := Real.rpow_le_rpow
        (add_nonneg hFx_pos.le (mul_nonneg (hh_nonneg x hxIcc) hxz.le)) (by linarith)
        (by positivity)
      have hLx_eq : L x = G x := by simp [L, G]
      have hslope_le : slope (fun w ↦ -G w) x z ≤ slope (fun w ↦ -L w) x z := by
        rw [slope_def_field, slope_def_field]
        exact div_le_div_of_nonneg_right (by linarith) hxz.le
      exact lt_of_le_of_lt hslope_le hzL
    exact h_ev.frequently
  have hGr := hfence r ⟨har.le, le_rfl⟩
  have hGa_nn : 0 ≤ G a := Real.rpow_nonneg (hF_pos a ⟨le_rfl, har.le⟩).le _
  have hGr_le : G r ≤ (f r) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (hF_pos r ⟨har.le, le_rfl⟩).le (hF_le_f r ⟨har.le, le_rfl⟩) (by positivity)
  dsimp only [B] at hGr
  linarith

/-- Core fixed-left-endpoint step for `coarse_isoperimetric_volume_lower_bound`: on any compact
subinterval `[a, r] ⊆ (lam, R]`, the `1 / n`-th power of `f` grows at least linearly with slope
`A ^ (-((n - 1) / n)) / n`. -/
private lemma coarse_isoperimetric_root_growth {n : ℕ} (hn : 2 ≤ n) {A lam R a r : ℝ}
    (hA : 0 < A) (ha : lam < a) (har : a < r) (hrR : r ≤ R)
    {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc lam R))
    (hf_pos : ∀ s ∈ Ioc lam R, 0 < f s)
    (hg_nonneg : ∀ s ∈ Icc lam R, 0 ≤ g s)
    (hg_int : ∀ u v, lam < u → u ≤ v → v ≤ R → IntervalIntegrable g volume u v)
    (hcoarea : ∀ u v, lam < u → u ≤ v → v ≤ R → ∫ s in u..v, g s ≤ f v - f u)
    (hiso : ∀ᵐ s ∂volume, s ∈ Ioo lam R → f s ≤ A * (g s) ^ ((n : ℝ) / ((n : ℝ) - 1))) :
    A ^ (-(((n : ℝ) - 1) / (n : ℝ))) / (n : ℝ) * (r - a) ≤ (f r) ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set p : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hp_pos : 0 < p := div_pos hn1_pos hn_pos
  set c : ℝ := A ^ (-p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hA (-p)
  let h : ℝ → ℝ := fun s ↦ c * (f s) ^ p
  have hIcc_sub_Ioc : Icc a r ⊆ Ioc lam R := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans hrR⟩
  have hIcc_sub_Icc : Icc a r ⊆ Icc lam R := hIcc_sub_Ioc.trans Ioc_subset_Icc_self
  have hh_mono : MonotoneOn h (Icc a r) := fun u hu v hv huv ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf_pos u (hIcc_sub_Ioc hu)).le
      (hf_mono (hIcc_sub_Icc hu) (hIcc_sub_Icc hv) huv) hp_pos.le) hc_pos.le
  have hh_int : ∀ u v, a ≤ u → u ≤ v → v ≤ r → IntervalIntegrable h volume u v :=
    fun u v hau huv hvr ↦
      (hh_mono.mono (by
        rw [uIcc_of_le huv]
        exact fun s hs ↦ ⟨hau.trans hs.1, hs.2.trans hvr⟩)).intervalIntegrable
  have hh_nonneg : ∀ s ∈ Icc a r, 0 ≤ h s := fun s hs ↦
    mul_nonneg hc_pos.le (Real.rpow_nonneg (hf_pos s (hIcc_sub_Ioc hs)).le p)
  have hh_le_g : ∀ᵐ s ∂volume, s ∈ Ioo lam R → h s ≤ g s := by
    filter_upwards [hiso] with s hs hs_mem
    have hgs_nn : 0 ≤ g s := hg_nonneg s ⟨hs_mem.1.le, hs_mem.2.le⟩
    have hstep1 := Real.rpow_le_rpow (hf_pos s ⟨hs_mem.1, hs_mem.2.le⟩).le (hs hs_mem) hp_pos.le
    have hpow_mul : ((g s) ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ p = g s := by
      rw [← Real.rpow_mul hgs_nn]
      have hmul : (n : ℝ) / ((n : ℝ) - 1) * p = 1 := by
        dsimp only [p]
        field_simp [hn_pos.ne', hn1_pos.ne']
      rw [hmul, Real.rpow_one]
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hgs_nn _), hpow_mul] at hstep1
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 hc_pos.le
    have hcA : c * A ^ p = 1 := by
      dsimp only [c]
      rw [← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero]
    have hstep3 : c * (A ^ p * g s) = g s := by rw [← mul_assoc, hcA, one_mul]
    simpa [h, hstep3] using hstep2
  refine rpow_primitive_linear_lower_bound hn har hc_pos (hf_pos a ⟨ha, har.le.trans hrR⟩)
    hh_mono hh_nonneg hh_int (fun x hx ↦ ?_) (fun _ _ ↦ le_rfl)
  have hint_le : ∫ s in a..x, h s ≤ ∫ s in a..x, g s := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    refine integral_mono_ae (hh_int a x le_rfl hx.1 hx.2).1
      (hg_int a x ha hx.1 (hx.2.trans hrR)).1 ?_
    have hne : ∀ᵐ s ∂volume, s ≠ x := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hh_le_g, ae_restrict_of_ae hne,
      ae_restrict_mem measurableSet_Ioc] with s hs hsn hsIoc
    exact hs ⟨ha.trans hsIoc.1, lt_of_le_of_ne hsIoc.2 hsn |>.trans_le (hx.2.trans hrR)⟩
  linarith [hcoarea a x ha hx.1 (hx.2.trans hrR)]

/-- **Coarse Almgren--Neves isoperimetric volume lower bound**: if a monotone profile `f` and
nonnegative radial density `g` satisfy the coarea inequality `∫ r in a..b, g r ≤ f b - f a` and the
almost-everywhere `n`-dimensional isoperimetric inequality
`f r ≤ A * (g r) ^ (n / (n - 1))` on `(lam, R)` with `2 ≤ n` and `0 < A`, then for every
`r ∈ (lam, R]`,
`n ^ (-n) * A ^ (-(n - 1)) * (r - lam) ^ n ≤ f r`. -/
theorem coarse_isoperimetric_volume_lower_bound {n : ℕ} (hn : 2 ≤ n) {A lam R : ℝ}
    (hA : 0 < A) {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc lam R))
    (hf_pos : ∀ r ∈ Ioc lam R, 0 < f r)
    (hg_nonneg : ∀ r ∈ Icc lam R, 0 ≤ g r)
    (hg_int : ∀ a b, lam < a → a ≤ b → b ≤ R → IntervalIntegrable g volume a b)
    (hcoarea : ∀ a b, lam < a → a ≤ b → b ≤ R → ∫ r in a..b, g r ≤ f b - f a)
    (hiso : ∀ᵐ r ∂volume, r ∈ Ioo lam R → f r ≤ A * (g r) ^ ((n : ℝ) / ((n : ℝ) - 1))) :
    ∀ r ∈ Ioc lam R, (n : ℝ) ^ (-(n : ℝ)) * A ^ (-((n : ℝ) - 1)) * (r - lam) ^ n ≤ f r := by
  intro r hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set c : ℝ := A ^ (-(((n : ℝ) - 1) / (n : ℝ)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hA _
  have hroot_le : c / (n : ℝ) * (r - lam) ≤ (f r) ^ (1 / (n : ℝ)) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min ((r - lam) / 2) (ε / (c / (n : ℝ)))
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hr.1)) (div_pos hε (div_pos hc_pos hn_pos))
    have ha_gt : lam < lam + δ := by linarith
    have ha_lt : lam + δ < r := by
      have : δ ≤ (r - lam) / 2 := min_le_left _ _
      linarith
    have hstep := coarse_isoperimetric_root_growth hn hA ha_gt ha_lt hr.2 hf_mono hf_pos hg_nonneg
      hg_int hcoarea hiso
    have hδ_mul : c / (n : ℝ) * δ ≤ ε := by
      have hle : δ ≤ ε / (c / (n : ℝ)) := min_le_right _ _
      exact (le_div_iff₀' (div_pos hc_pos hn_pos)).mp hle
    have hsub : c / (n : ℝ) * (r - lam) = c / (n : ℝ) * (r - (lam + δ)) + c / (n : ℝ) * δ := by
      ring
    linarith
  have hpow : (c / (n : ℝ) * (r - lam)) ^ n ≤ ((f r) ^ (1 / (n : ℝ))) ^ n :=
    pow_le_pow_left₀ (mul_nonneg (div_nonneg hc_pos.le hn_pos.le) (sub_nonneg.mpr hr.1.le))
      hroot_le n
  have hrhs : ((f r) ^ (1 / (n : ℝ))) ^ n = f r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_pos r hr).le]
    simp [hn_pos.ne']
  have hlhs : (c / (n : ℝ) * (r - lam)) ^ n =
      (n : ℝ) ^ (-(n : ℝ)) * A ^ (-((n : ℝ) - 1)) * (r - lam) ^ n := by
    rw [mul_pow, div_pow, ← Real.rpow_natCast c n, ← Real.rpow_natCast (n : ℝ) n]
    have hcn : c ^ (n : ℝ) = A ^ (-((n : ℝ) - 1)) := by
      dsimp only [c]
      rw [← Real.rpow_mul hA.le]
      congr 1
      field_simp [hn_pos.ne']
    rw [hcn, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    ring
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- Closed-interval form of `coarse_isoperimetric_volume_lower_bound` on `Set.Icc lam R` when
`0 ≤ f lam` (the left-endpoint inequality reduces to `0 ≤ f lam`). -/
theorem coarse_isoperimetric_volume_lower_bound_Icc {n : ℕ} (hn : 2 ≤ n) {A lam R : ℝ}
    (hA : 0 < A) {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc lam R))
    (hf_lam : 0 ≤ f lam)
    (hf_pos : ∀ r ∈ Ioc lam R, 0 < f r)
    (hg_nonneg : ∀ r ∈ Icc lam R, 0 ≤ g r)
    (hg_int : ∀ a b, lam < a → a ≤ b → b ≤ R → IntervalIntegrable g volume a b)
    (hcoarea : ∀ a b, lam < a → a ≤ b → b ≤ R → ∫ r in a..b, g r ≤ f b - f a)
    (hiso : ∀ᵐ r ∂volume, r ∈ Ioo lam R → f r ≤ A * (g r) ^ ((n : ℝ) / ((n : ℝ) - 1))) :
    ∀ r ∈ Icc lam R, (n : ℝ) ^ (-(n : ℝ)) * A ^ (-((n : ℝ) - 1)) * (r - lam) ^ n ≤ f r := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · have hn0 : n ≠ 0 := by omega
    simpa [zero_pow hn0] using hf_lam
  · exact coarse_isoperimetric_volume_lower_bound hn hA hf_mono hf_pos hg_nonneg hg_int
      hcoarea hiso r ⟨hlt, hr.2⟩

/-- **Inverse-factor sharp Almgren--Neves volume lower bound**: under a perturbed isoperimetric
inequality with additive defect `δ` and linear multiplicative factor `1 + K * r` (`0 ≤ K`),
for every `r ∈ (a₀, R]`,
`δ + ω * (1 + K * r) ^ (-(n - 1)) * (r - a₀) ^ n ≤ f r`.
No sign assumption on `a₀` or `δ` and no smallness assumption `K * R ≤ 1` are required. -/
theorem sharp_isoperimetric_volume_lower_bound_inv {n : ℕ} (hn : 2 ≤ n) {ω δ K a₀ R : ℝ}
    (hω : 0 < ω) (hK : 0 ≤ K) {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc a₀ R))
    (hf_pos : ∀ r ∈ Ioc a₀ R, δ < f r)
    (hg_nonneg : ∀ r ∈ Icc a₀ R, 0 ≤ g r)
    (hg_int : ∀ a b, a₀ < a → a ≤ b → b ≤ R → IntervalIntegrable g volume a b)
    (hcoarea : ∀ a b, a₀ < a → a ≤ b → b ≤ R → ∫ r in a..b, g r ≤ f b - f a)
    (hiso : ∀ᵐ r ∂volume, r ∈ Ioo a₀ R →
      f r ≤ δ + (1 + K * r) *
        ((n : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) * ω ^ (-(1 / ((n : ℝ) - 1)))) *
        (g r) ^ ((n : ℝ) / ((n : ℝ) - 1))) :
    ∀ r ∈ Ioc a₀ R, δ + ω * (1 + K * r) ^ (-((n : ℝ) - 1)) * (r - a₀) ^ n ≤ f r := by
  intro r hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set C_iso : ℝ := (n : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) * ω ^ (-(1 / ((n : ℝ) - 1)))
  have hC_pos : 0 < C_iso := by positivity
  have h1Kr_pos : 0 < 1 + K * r := by
    have hvol_pos : volume (Ioo a₀ r) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr.1)).ne'
    have hneBot : (ae (volume.restrict (Ioo a₀ r))).NeBot := by
      rw [ae_neBot]
      simpa using hvol_pos
    have hfreq : ∃ s ∈ Ioo a₀ r,
        f s ≤ δ + (1 + K * s) * C_iso * (g s) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
      have hev : ∀ᵐ s ∂volume.restrict (Ioo a₀ r), s ∈ Ioo a₀ r ∧
          f s ≤ δ + (1 + K * s) * C_iso * (g s) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hiso] with s hs hsi
        exact ⟨hs, hsi ⟨hs.1, hs.2.trans_le hr.2⟩⟩
      exact hev.exists
    rcases hfreq with ⟨s, hsIoo, hs_ineq⟩
    have hfs_gt : 0 < f s - δ := sub_pos.mpr (hf_pos s ⟨hsIoo.1, hsIoo.2.le.trans hr.2⟩)
    have hgs_nn : 0 ≤ (g s) ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
      Real.rpow_nonneg (hg_nonneg s ⟨hsIoo.1.le, hsIoo.2.le.trans hr.2⟩) _
    have hprod_pos : 0 < (1 + K * s) * (C_iso * (g s) ^ ((n : ℝ) / ((n : ℝ) - 1))) := by
      linarith
    have h1Ks_pos : 0 < 1 + K * s := by
      by_contra hle
      push Not at hle
      have : (1 + K * s) * (C_iso * (g s) ^ ((n : ℝ) / ((n : ℝ) - 1))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (mul_nonneg hC_pos.le hgs_nn)
      linarith
    have hKs_le : K * s ≤ K * r := mul_le_mul_of_nonneg_left hsIoo.2.le hK
    linarith
  set A : ℝ := (1 + K * r) * C_iso
  have hA_pos : 0 < A := mul_pos h1Kr_pos hC_pos
  have hcoarse := coarse_isoperimetric_volume_lower_bound hn hA_pos (f := fun s ↦ f s - δ)
    (g := g)
    (fun u hu v hv huv ↦ sub_le_sub_right
      (hf_mono ⟨hu.1, hu.2.trans hr.2⟩ ⟨hv.1, hv.2.trans hr.2⟩ huv) δ)
    (fun s hs ↦ sub_pos.mpr (hf_pos s ⟨hs.1, hs.2.trans hr.2⟩))
    (fun s hs ↦ hg_nonneg s ⟨hs.1, hs.2.trans hr.2⟩)
    (fun a b ha hab hbr ↦ hg_int a b ha hab (hbr.trans hr.2))
    (fun a b ha hab hbr ↦ by
      have := hcoarea a b ha hab (hbr.trans hr.2)
      linarith)
    (by
      filter_upwards [hiso] with s hs hsIoo
      have hs' := hs ⟨hsIoo.1, hsIoo.2.trans_le hr.2⟩
      have hgs_nn : 0 ≤ (g s) ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
        Real.rpow_nonneg (hg_nonneg s ⟨hsIoo.1.le, hsIoo.2.le.trans hr.2⟩) _
      have hKs_le : 1 + K * s ≤ 1 + K * r := by
        linarith [mul_le_mul_of_nonneg_left hsIoo.2.le hK]
      have hmul : (1 + K * s) * C_iso * (g s) ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤
          A * (g s) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
        dsimp only [A]
        gcongr
      linarith)
    r ⟨hr.1, le_rfl⟩
  have hcoeff : (n : ℝ) ^ (-(n : ℝ)) * A ^ (-((n : ℝ) - 1)) =
      ω * (1 + K * r) ^ (-((n : ℝ) - 1)) := by
    dsimp only [A, C_iso]
    rw [Real.mul_rpow h1Kr_pos.le hC_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hω.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hω.le]
    have h1 : -((n : ℝ) / ((n : ℝ) - 1)) * -((n : ℝ) - 1) = (n : ℝ) := by
      field_simp [hn1_pos.ne']
    have h2 : -(1 / ((n : ℝ) - 1)) * -((n : ℝ) - 1) = 1 := by
      field_simp [hn1_pos.ne']
    rw [h1, h2, Real.rpow_one]
    have hn_cancel : (n : ℝ) ^ (-(n : ℝ)) * (n : ℝ) ^ (n : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    calc
      (n : ℝ) ^ (-(n : ℝ)) * ((1 + K * r) ^ (-((n : ℝ) - 1)) * ((n : ℝ) ^ (n : ℝ) * ω))
          = ((n : ℝ) ^ (-(n : ℝ)) * (n : ℝ) ^ (n : ℝ)) *
              (ω * (1 + K * r) ^ (-((n : ℝ) - 1))) := by ring
      _ = ω * (1 + K * r) ^ (-((n : ℝ) - 1)) := by rw [hn_cancel, one_mul]
  rw [hcoeff] at hcoarse
  linarith

/-- **Sharp Almgren--Neves isoperimetric volume lower bound**: under the perturbed isoperimetric
inequality with `0 ≤ δ`, `0 ≤ K`, `0 ≤ a₀`, and `K * R ≤ 1`, every `r ∈ (a₀, R]` satisfies
both the multiplicative error bound `δ + ω * (r - a₀) ^ n * (1 - K * r) ^ n ≤ f r` and the
Bernoulli-linearized bound `ω * (r - a₀) ^ n * (1 - n * K * r) ≤ f r`. -/
theorem sharp_isoperimetric_volume_lower_bound {n : ℕ} (hn : 2 ≤ n) {ω δ K a₀ R : ℝ}
    (hω : 0 < ω) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha₀ : 0 ≤ a₀) (hKR : K * R ≤ 1)
    {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc a₀ R))
    (hf_pos : ∀ r ∈ Ioc a₀ R, δ < f r)
    (hg_nonneg : ∀ r ∈ Icc a₀ R, 0 ≤ g r)
    (hg_int : ∀ a b, a₀ < a → a ≤ b → b ≤ R → IntervalIntegrable g volume a b)
    (hcoarea : ∀ a b, a₀ < a → a ≤ b → b ≤ R → ∫ r in a..b, g r ≤ f b - f a)
    (hiso : ∀ᵐ r ∂volume, r ∈ Ioo a₀ R →
      f r ≤ δ + (1 + K * r) *
        ((n : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) * ω ^ (-(1 / ((n : ℝ) - 1)))) *
        (g r) ^ ((n : ℝ) / ((n : ℝ) - 1))) :
    ∀ r ∈ Ioc a₀ R,
      (δ + ω * (r - a₀) ^ n * (1 - K * r) ^ n ≤ f r) ∧
      (ω * (r - a₀) ^ n * (1 - (n : ℝ) * K * r) ≤ f r) := by
  intro r hr
  have hinv := sharp_isoperimetric_volume_lower_bound_inv hn hω hK hf_mono hf_pos hg_nonneg
    hg_int hcoarea hiso r hr
  have hr_nn : 0 ≤ r := ha₀.trans hr.1.le
  have hKr_nn : 0 ≤ K * r := mul_nonneg hK hr_nn
  have hKr_le : K * r ≤ 1 := (mul_le_mul_of_nonneg_left hr.2 hK).trans hKR
  have h1Kr_ge_one : 1 ≤ 1 + K * r := by linarith
  have h1Kr_pos : 0 < 1 + K * r := by linarith
  have hpow_le : (1 - K * r) ^ n ≤ (1 + K * r) ^ (-((n : ℝ) - 1)) := by
    have h1 : 1 - K * r ≤ (1 + K * r)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1Kr_pos]
      nlinarith
    have h2 : (1 - K * r) ^ n ≤ ((1 + K * r)⁻¹) ^ n :=
      pow_le_pow_left₀ (by linarith) h1 n
    have h3 : ((1 + K * r)⁻¹) ^ n = (1 + K * r) ^ (-(n : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h1Kr_pos.le]
    have h4 : (1 + K * r) ^ (-(n : ℝ)) ≤ (1 + K * r) ^ (-((n : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le h1Kr_ge_one (by linarith)
    exact h2.trans (h3.le.trans h4)
  have hmain : δ + ω * (r - a₀) ^ n * (1 - K * r) ^ n ≤ f r := by
    have hmul : ω * (r - a₀) ^ n * (1 - K * r) ^ n ≤
        ω * (1 + K * r) ^ (-((n : ℝ) - 1)) * (r - a₀) ^ n := by
      have : ω * (1 - K * r) ^ n * (r - a₀) ^ n ≤
          ω * (1 + K * r) ^ (-((n : ℝ) - 1)) * (r - a₀) ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le hω.le)
          (pow_nonneg (sub_nonneg.mpr hr.1.le) n)
      linarith
    linarith
  have hbern : 1 - (n : ℝ) * K * r ≤ (1 - K * r) ^ n := by
    have h := one_add_mul_le_pow (a := -(K * r)) (by linarith) n
    simpa [sub_eq_add_neg, mul_assoc] using h
  have hlin : ω * (r - a₀) ^ n * (1 - (n : ℝ) * K * r) ≤ f r := by
    have hmul : ω * (r - a₀) ^ n * (1 - (n : ℝ) * K * r) ≤
        ω * (r - a₀) ^ n * (1 - K * r) ^ n :=
      mul_le_mul_of_nonneg_left hbern (mul_nonneg hω.le (pow_nonneg (sub_nonneg.mpr hr.1.le) n))
    linarith
  exact ⟨hmain, hlin⟩

/-- Closed-interval form of `sharp_isoperimetric_volume_lower_bound` on `Set.Icc a₀ R` when
`δ ≤ f a₀` (at `r = a₀`, the two inequalities reduce to `δ ≤ f a₀` and `0 ≤ f a₀`). -/
theorem sharp_isoperimetric_volume_lower_bound_Icc {n : ℕ} (hn : 2 ≤ n) {ω δ K a₀ R : ℝ}
    (hω : 0 < ω) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha₀ : 0 ≤ a₀) (hKR : K * R ≤ 1)
    {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc a₀ R))
    (hf_a₀ : δ ≤ f a₀)
    (hf_pos : ∀ r ∈ Ioc a₀ R, δ < f r)
    (hg_nonneg : ∀ r ∈ Icc a₀ R, 0 ≤ g r)
    (hg_int : ∀ a b, a₀ < a → a ≤ b → b ≤ R → IntervalIntegrable g volume a b)
    (hcoarea : ∀ a b, a₀ < a → a ≤ b → b ≤ R → ∫ r in a..b, g r ≤ f b - f a)
    (hiso : ∀ᵐ r ∂volume, r ∈ Ioo a₀ R →
      f r ≤ δ + (1 + K * r) *
        ((n : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) * ω ^ (-(1 / ((n : ℝ) - 1)))) *
        (g r) ^ ((n : ℝ) / ((n : ℝ) - 1))) :
    ∀ r ∈ Icc a₀ R,
      (δ + ω * (r - a₀) ^ n * (1 - K * r) ^ n ≤ f r) ∧
      (ω * (r - a₀) ^ n * (1 - (n : ℝ) * K * r) ≤ f r) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hlt
  · have hn0 : n ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · simpa [zero_pow hn0] using hf_a₀
    · simpa [zero_pow hn0] using hδ.trans hf_a₀
  · exact sharp_isoperimetric_volume_lower_bound hn hω hδ hK ha₀ hKR hf_mono hf_pos hg_nonneg
      hg_int hcoarea hiso r ⟨hlt, hr.2⟩

/-- **Cone monotonicity from a differential inequality**: if `0 < α` and `f : ℝ → ℝ` is continuous
on `(0, R]`, differentiable on `(0, R)`, and satisfies `f r ≤ (r / α) * deriv f r` on `(0, R)`,
then `r ↦ r ^ (-α) * f r` is monotone nondecreasing on `(0, R]`. -/
theorem cone_monotonicity_of_deriv_le {α R : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioc 0 R))
    (hf_diff : DifferentiableOn ℝ f (Ioo 0 R))
    (hderiv : ∀ r ∈ Ioo 0 R, f r ≤ (r / α) * deriv f r) :
    MonotoneOn (fun r ↦ r ^ (-α) * f r) (Ioc 0 R) := by
  have hpow_cont : ContinuousOn (fun r : ℝ ↦ r ^ (-α)) (Ioc 0 R) := fun r hr ↦
    (continuousAt_id.rpow_const (Or.inl hr.1.ne')).continuousWithinAt
  have hderiv_at : ∀ r ∈ Ioo 0 R,
      HasDerivAt (fun x ↦ x ^ (-α) * f x)
        ((-α) * r ^ (-α - 1) * f r + r ^ (-α) * deriv f r) r := by
    intro r hr
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-α)) ((-α) * r ^ (-α - 1)) r := by
      simpa using (hasDerivAt_id r).rpow_const (p := -α) (Or.inl hr.1.ne')
    have hf_at : HasDerivAt f (deriv f r) r :=
      (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    exact hrpow.mul hf_at
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 R) (hpow_cont.mul hf_cont) ?_ ?_
  · rw [interior_Ioc]
    exact fun r hr ↦ (hderiv_at r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro r hr
    rw [(hderiv_at r hr).deriv]
    have hpow_split : r ^ (-α) = r ^ (-α - 1) * r := by
      rw [← Real.rpow_add_one hr.1.ne', sub_add_cancel]
    have hfactor : (-α) * r ^ (-α - 1) * f r + r ^ (-α) * deriv f r =
        α * r ^ (-α - 1) * ((r / α) * deriv f r - f r) := by
      rw [hpow_split]
      field_simp [hα.ne']
      ring
    rw [hfactor]
    have hdiff_nn : 0 ≤ (r / α) * deriv f r - f r := sub_nonneg.mpr (hderiv r hr)
    exact mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hr.1.le _)) hdiff_nn

/-- **Subcritical cone vanishing**: for `α < n`, the weighted volume `r ^ (-α) * (ω * r ^ n)`
tends to `0` as `r → 0⁺`. In particular, a subcritical cone monotonicity bound alone only yields
`0 ≤ r ^ (-α) * f r` and cannot imply a uniform `c * r ^ n` volume lower bound. -/
theorem tendsto_rpow_neg_mul_pow_zero {n : ℕ} {α ω : ℝ} (hα : α < (n : ℝ)) :
    Tendsto (fun r : ℝ ↦ r ^ (-α) * (ω * r ^ n)) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun r : ℝ ↦ r ^ (-α) * (ω * r ^ n)) =ᶠ[𝓝[>] 0]
      (fun r : ℝ ↦ ω * r ^ ((n : ℝ) - α)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← Real.rpow_natCast r n]
    calc
      r ^ (-α) * (ω * r ^ (n : ℝ)) = ω * (r ^ (-α) * r ^ (n : ℝ)) := by ring
      _ = ω * r ^ (-α + (n : ℝ)) := by rw [← Real.rpow_add hr]
      _ = ω * r ^ ((n : ℝ) - α) := by rw [sub_eq_neg_add]
  have hpos : 0 < (n : ℝ) - α := sub_pos.mpr hα
  have hlim : Tendsto (fun r : ℝ ↦ ω * r ^ ((n : ℝ) - α)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ ((n : ℝ) - α)) 0 :=
      continuousAt_id.rpow_const (Or.inr hpos.le)
    have h0 : Tendsto (fun r : ℝ ↦ r ^ ((n : ℝ) - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hpos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.const_mul ω
  exact hlim.congr' heq.symm

/-- **Cone-angle sharpness witness**: for `1 ≤ n` and any opening angle `ε ∈ (0, π / 2)`, the
exponent `α = n * Real.cos ε` satisfies `0 < α < n`, so `r ^ (-α) * (ω * r ^ n) → 0` as `r → 0⁺`. -/
theorem cone_monotonicity_strict_subcritical_witness {n : ℕ} (hn : 1 ≤ n) {ε ω : ℝ}
    (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    let α : ℝ := (n : ℝ) * Real.cos ε
    0 < α ∧ α < (n : ℝ) ∧ Tendsto (fun r : ℝ ↦ r ^ (-α) * (ω * r ^ n)) (𝓝[>] 0) (𝓝 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
  have hcos_lt : Real.cos ε < 1 := by
    have hle : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hne : Real.cos ε ≠ 1 := by
      intro h1
      have hsq := Real.sin_sq_add_cos_sq ε
      have hsin0 : Real.sin ε = 0 := by nlinarith
      have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
      linarith
    exact lt_of_le_of_ne hle hne
  have hα_pos : 0 < (n : ℝ) * Real.cos ε := mul_pos hn_pos hcos_pos
  have hα_lt : (n : ℝ) * Real.cos ε < (n : ℝ) := by nlinarith
  exact ⟨hα_pos, hα_lt, tendsto_rpow_neg_mul_pow_zero hα_lt⟩

/-- **Euclidean saturation witness**: the Euclidean ball volume `f r = ω * r ^ n` and sphere area
`g r = n * ω * r ^ (n - 1)` (`2 ≤ n`, `0 < ω`) attain exact equality in the coarea relation, the
sharp isoperimetric inequality (`δ = 0`, `K = 0`, `a₀ = 0`), and the resulting isoperimetric volume
lower bound on `[0, R]`. -/
theorem euclidean_ball_saturates_isoperimetric_bound {n : ℕ} (hn : 2 ≤ n) {ω R : ℝ}
    (hω : 0 < ω) :
    let f : ℝ → ℝ := fun r ↦ ω * r ^ n
    let g : ℝ → ℝ := fun r ↦ (n : ℝ) * ω * r ^ (n - 1)
    (∀ a b, 0 ≤ a → a ≤ b → b ≤ R → ∫ r in a..b, g r = f b - f a) ∧
    (∀ r ∈ Ioc 0 R, f r =
      0 + (1 + 0 * r) *
        ((n : ℝ) ^ (-((n : ℝ) / ((n : ℝ) - 1))) * ω ^ (-(1 / ((n : ℝ) - 1)))) *
        (g r) ^ ((n : ℝ) / ((n : ℝ) - 1))) ∧
    (∀ r ∈ Icc 0 R, 0 + ω * (r - 0) ^ n * (1 - 0 * r) ^ n = f r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_sub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n))
  refine ⟨?_, ?_, ?_⟩
  · intro a b _ _ _
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun r ↦ ω * r ^ n) ((n : ℝ) * ω * x ^ (n - 1)) x := by
      intro x _
      have h := (hasDerivAt_pow n x).const_mul ω
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have hint : IntervalIntegrable (fun r ↦ (n : ℝ) * ω * r ^ (n - 1)) volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) a b)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  · intro r hr
    have hr_pos : 0 < r := hr.1
    set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    have hg_pow : ((n : ℝ) * ω * r ^ (n - 1)) ^ q =
        (n : ℝ) ^ q * ω ^ q * r ^ (n : ℝ) := by
      rw [Real.mul_rpow (mul_nonneg hn_pos.le hω.le) (pow_nonneg hr_pos.le _),
        Real.mul_rpow hn_pos.le hω.le, ← Real.rpow_natCast r (n - 1),
        ← Real.rpow_mul hr_pos.le, hn_sub_cast]
      have hmul : ((n : ℝ) - 1) * q = (n : ℝ) := by
        dsimp only [q]
        field_simp [hn1_pos.ne']
      rw [hmul]
    simp only [zero_add, zero_mul, add_zero, one_mul]
    rw [hg_pow, Real.rpow_natCast]
    have hn_cancel : (n : ℝ) ^ (-q) * (n : ℝ) ^ q = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    have hω_pow : ω ^ (-(1 / ((n : ℝ) - 1))) * ω ^ q = ω := by
      rw [← Real.rpow_add hω]
      have hexp : -(1 / ((n : ℝ) - 1)) + q = 1 := by
        dsimp only [q]
        field_simp [hn1_pos.ne']
        ring
      rw [hexp, Real.rpow_one]
    calc
      ω * r ^ n = 1 * ω * r ^ n := by ring
      _ = ((n : ℝ) ^ (-q) * (n : ℝ) ^ q) * (ω ^ (-(1 / ((n : ℝ) - 1))) * ω ^ q) * r ^ n := by
        rw [hn_cancel, hω_pow]
      _ = (n : ℝ) ^ (-q) * ω ^ (-(1 / ((n : ℝ) - 1))) * ((n : ℝ) ^ q * ω ^ q * r ^ n) := by
        ring
  · intro r _
    simp

end IsoperimetricMonotonicity

/-! ### Part 2: Fubini Ball-Averaging Measure Transfer -/

section FubiniBallAveraging

/-- **Fubini ball-averaging measure transfer**: on a second-countable pseudometric Borel space `X`
with finite measures `μ₁, μ₂`, measurable sets `S₁, S₂` with `μ₂ S₂ᶜ = 0`, and an `L_ρ`-Lipschitz
potential `ρ : X → ℝ`, uniform lower bounds `m_low ≤ μ₂.real (ball p r)` for `p ∈ S₁` and uniform
upper bounds `μ₁.real (S₁ ∩ ball q r) ≤ m_up` (`0 < m_up`) for `q ∈ S₂` transfer the weighted
integral `∫ p in S₁, exp (-ρ p) ∂μ₁` to `S₂ ∩ {q | infDist q S₁ ≤ r}` with factor
`m_low / (exp (L_ρ * r) * m_up)`. -/
theorem fubini_ball_averaging_lower_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {S₁ S₂ : Set X} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hμ₂_compl : μ₂ S₂ᶜ = 0)
    {L_ρ : ℝ≥0} {ρ : X → ℝ} (hρ : LipschitzWith L_ρ ρ)
    {r m_low m_up : ℝ} (hm_up : 0 < m_up)
    (hint₁ : IntegrableOn (fun p ↦ Real.exp (-ρ p)) S₁ μ₁)
    (hint₂ : IntegrableOn (fun q ↦ Real.exp (-ρ q)) S₂ μ₂)
    (hlow : ∀ p ∈ S₁, m_low ≤ μ₂.real (Metric.ball p r))
    (hup : ∀ q ∈ S₂, μ₁.real (S₁ ∩ Metric.ball q r) ≤ m_up) :
    (m_low / (Real.exp ((L_ρ : ℝ) * r) * m_up)) * ∫ p in S₁, Real.exp (-ρ p) ∂μ₁ ≤
      ∫ q in S₂ ∩ {q | Metric.infDist q S₁ ≤ r}, Real.exp (-ρ q) ∂μ₂ := by
  set T : Set X := S₂ ∩ {q | Metric.infDist q S₁ ≤ r}
  have hT_meas : MeasurableSet T :=
    hS₂.inter (isClosed_le (Metric.continuous_infDist_pt S₁) continuous_const).measurableSet
  have hI₁_nn : 0 ≤ ∫ p in S₁, Real.exp (-ρ p) ∂μ₁ :=
    setIntegral_nonneg hS₁ fun p _ ↦ (Real.exp_pos _).le
  have hI₂_nn : 0 ≤ ∫ q in T, Real.exp (-ρ q) ∂μ₂ :=
    setIntegral_nonneg hT_meas fun q _ ↦ (Real.exp_pos _).le
  have hden_pos : 0 < Real.exp ((L_ρ : ℝ) * r) * m_up := mul_pos (Real.exp_pos _) hm_up
  rcases le_or_gt m_low 0 with hm_nonpos | hm_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hm_nonpos hden_pos.le)
      hI₁_nn).trans hI₂_nn
  set E : Set (X × X) := {z : X × X | z.1 ∈ S₁ ∧ z.2 ∈ S₂ ∧ dist z.1 z.2 < r}
  have hE_meas : MeasurableSet E :=
    (hS₁.preimage measurable_fst).inter <|
      (hS₂.preimage measurable_snd).inter
        (isOpen_lt continuous_dist continuous_const).measurableSet
  have hρ_meas : Measurable ρ := hρ.continuous.measurable
  let K : X × X → ℝ≥0∞ := E.indicator fun z ↦ ENNReal.ofReal (Real.exp (-ρ z.1))
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp hρ_meas.neg).comp measurable_fst)).indicator hE_meas
  have hlower : ENNReal.ofReal m_low * ∫⁻ p in S₁, ENNReal.ofReal (Real.exp (-ρ p)) ∂μ₁ ≤
      ∫⁻ p, (∫⁻ q, K (p, q) ∂μ₂) ∂μ₁ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS₁]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ S₁
    · simp only [indicator_of_mem hp]
      have hK_eq : (fun q ↦ K (p, q)) =
          (S₂ ∩ Metric.ball p r).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-ρ p))) := by
        ext q
        by_cases hq : q ∈ S₂ ∩ Metric.ball p r
        · have hmem : (p, q) ∈ E := ⟨hp, hq.1, by simpa [Metric.mem_ball, dist_comm] using hq.2⟩
          simp [K, hmem, hq]
        · have hnmem : (p, q) ∉ E := fun h ↦
            hq ⟨h.2.1, by simpa [Metric.mem_ball, dist_comm] using h.2.2⟩
          simp [K, hnmem, hq]
      rw [hK_eq, lintegral_indicator (hS₂.inter Metric.isOpen_ball.measurableSet),
        setLIntegral_const]
      have hmeas_eq : μ₂ (S₂ ∩ Metric.ball p r) = μ₂ (Metric.ball p r) := by
        have hdiff : μ₂ (Metric.ball p r \ S₂) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2) hμ₂_compl
        have hadd := measure_inter_add_sdiff (Metric.ball p r) hS₂ (μ := μ₂)
        rw [hdiff, add_zero, inter_comm] at hadd
        exact hadd
      rw [hmeas_eq, mul_comm (ENNReal.ofReal m_low)]
      gcongr
      calc
        ENNReal.ofReal m_low ≤ ENNReal.ofReal (μ₂.real (Metric.ball p r)) :=
          ENNReal.ofReal_le_ofReal (hlow p hp)
        _ = μ₂ (Metric.ball p r) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp [hp]
  have hupper : ∫⁻ q, (∫⁻ p, K (p, q) ∂μ₁) ∂μ₂ ≤
      ENNReal.ofReal (Real.exp ((L_ρ : ℝ) * r) * m_up) *
        ∫⁻ q in T, ENNReal.ofReal (Real.exp (-ρ q)) ∂μ₂ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hT_meas]
    refine lintegral_mono fun q ↦ ?_
    by_cases hqT : q ∈ T
    · simp only [indicator_of_mem hqT]
      have hK_le : ∀ p, K (p, q) ≤ (S₁ ∩ Metric.ball q r).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp ((L_ρ : ℝ) * r) * Real.exp (-ρ q))) p := by
        intro p
        by_cases hp : p ∈ S₁ ∩ Metric.ball q r
        · have hmem : (p, q) ∈ E := ⟨hp.1, hqT.1, by simpa [Metric.mem_ball, dist_comm] using hp.2⟩
          simp only [K, indicator_of_mem hmem, indicator_of_mem hp]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hlip : dist (ρ q) (ρ p) ≤ (L_ρ : ℝ) * dist q p := hρ.dist_le_mul q p
          rw [Real.dist_eq] at hlip
          have hqp : dist q p ≤ r := by
            have hlt : dist p q < r := hp.2
            rw [dist_comm] at hlt
            exact hlt.le
          have hsub : ρ q - ρ p ≤ (L_ρ : ℝ) * r := by
            have h1 : ρ q - ρ p ≤ |ρ q - ρ p| := le_abs_self _
            have h2 : (L_ρ : ℝ) * dist q p ≤ (L_ρ : ℝ) * r :=
              mul_le_mul_of_nonneg_left hqp L_ρ.coe_nonneg
            linarith
          linarith
        · have hnmem : (p, q) ∉ E := fun h ↦
            hp ⟨h.1, by simpa [Metric.mem_ball, dist_comm] using h.2.2⟩
          simp [K, hnmem, hp]
      calc
        ∫⁻ p, K (p, q) ∂μ₁ ≤ ∫⁻ p, (S₁ ∩ Metric.ball q r).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp ((L_ρ : ℝ) * r) * Real.exp (-ρ q))) p ∂μ₁ :=
          lintegral_mono hK_le
        _ = ENNReal.ofReal (Real.exp ((L_ρ : ℝ) * r) * Real.exp (-ρ q)) *
              μ₁ (S₁ ∩ Metric.ball q r) := by
          rw [lintegral_indicator (hS₁.inter Metric.isOpen_ball.measurableSet), setLIntegral_const]
        _ ≤ ENNReal.ofReal (Real.exp ((L_ρ : ℝ) * r) * Real.exp (-ρ q)) * ENNReal.ofReal m_up := by
          gcongr
          calc
            μ₁ (S₁ ∩ Metric.ball q r) = ENNReal.ofReal (μ₁.real (S₁ ∩ Metric.ball q r)) := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            _ ≤ ENNReal.ofReal m_up := ENNReal.ofReal_le_ofReal (hup q hqT.1)
        _ = ENNReal.ofReal (Real.exp ((L_ρ : ℝ) * r) * m_up) *
              ENNReal.ofReal (Real.exp (-ρ q)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
    · simp only [indicator_of_notMem hqT]
      have hzero : ∀ p, K (p, q) = 0 := by
        intro p
        have hnmem : (p, q) ∉ E := by
          intro hE
          apply hqT
          refine ⟨hE.2.1, ?_⟩
          have hdist : Metric.infDist q S₁ ≤ dist q p := Metric.infDist_le_dist_of_mem hE.1
          rw [dist_comm] at hdist
          exact hdist.trans hE.2.2.le
        simp [K, hnmem]
      simp [hzero]
  have hswap : ∫⁻ p, (∫⁻ q, K (p, q) ∂μ₂) ∂μ₁ = ∫⁻ q, (∫⁻ p, K (p, q) ∂μ₁) ∂μ₂ :=
    lintegral_lintegral_swap hK_meas.aemeasurable
  have hmain_enn : ENNReal.ofReal m_low * ∫⁻ p in S₁, ENNReal.ofReal (Real.exp (-ρ p)) ∂μ₁ ≤
      ENNReal.ofReal (Real.exp ((L_ρ : ℝ) * r) * m_up) *
        ∫⁻ q in T, ENNReal.ofReal (Real.exp (-ρ q)) ∂μ₂ :=
    hlower.trans (hswap.le.trans hupper)
  have hintT : IntegrableOn (fun q ↦ Real.exp (-ρ q)) T μ₂ := hint₂.mono_set inter_subset_left
  have hfin₁ : ∫⁻ p in S₁, ENNReal.ofReal (Real.exp (-ρ p)) ∂μ₁ ≠ ⊤ :=
    (Integrable.lintegral_lt_top hint₁).ne
  have hfin₂ : ∫⁻ q in T, ENNReal.ofReal (Real.exp (-ρ q)) ∂μ₂ ≠ ⊤ :=
    (Integrable.lintegral_lt_top hintT).ne
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂) hmain_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_pos.le,
    ENNReal.toReal_ofReal hden_pos.le] at htoReal
  have heq₁ : (∫⁻ p in S₁, ENNReal.ofReal (Real.exp (-ρ p)) ∂μ₁).toReal =
      ∫ p in S₁, Real.exp (-ρ p) ∂μ₁ :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hint₁.aestronglyMeasurable).symm
  have heq₂ : (∫⁻ q in T, ENNReal.ofReal (Real.exp (-ρ q)) ∂μ₂).toReal =
      ∫ q in T, Real.exp (-ρ q) ∂μ₂ :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hintT.aestronglyMeasurable).symm
  rw [heq₁, heq₂] at htoReal
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

end FubiniBallAveraging

/-! ### Part 3: Three-Regime Layer-Cake Tail-to-$L^1$ Integral Estimate -/

section ThreeRegimeLayerCake

/-- **Three-regime layer-cake $L^1$ estimate**: on a finite measure space `(X, μ)`, if a measurable
function `d : X → ℝ` satisfies `0 ≤ d x ≤ R_max` everywhere and obeys three-regime tail bounds on
`(0, r₁]`, `(r₁, r₂]`, and `(r₂, R_max]` (`0 < r₁ ≤ r₂ ≤ R_max`), then
`∫ x, d x ∂μ ≤ C₀ * r₁ + C₁ * (r₁ * log (r₂ / r₁) + (r₂ ^ 2 - r₁ ^ 2) / 2) +`
`C₂ * r₂ * (R_max - r₂)`. -/
theorem integral_le_of_three_regime_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {d : X → ℝ} {r₁ r₂ R_max C₀ C₁ C₂ : ℝ}
    (hd_meas : Measurable d)
    (hd_bound : ∀ x, 0 ≤ d x ∧ d x ≤ R_max)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ ≤ R_max)
    (h0 : ∀ r ∈ Ioc 0 r₁, μ.real {x | r ≤ d x} ≤ C₀)
    (h1 : ∀ r ∈ Ioc r₁ r₂, μ.real {x | r ≤ d x} ≤ C₁ * (r₁ / r + r))
    (h2 : ∀ r ∈ Ioc r₂ R_max, μ.real {x | r ≤ d x} ≤ C₂ * r₂) :
    ∫ x, d x ∂μ ≤
      C₀ * r₁ + C₁ * (r₁ * Real.log (r₂ / r₁) + (r₂ ^ 2 - r₁ ^ 2) / 2) +
        C₂ * r₂ * (R_max - r₂) := by
  have hd_int : Integrable d μ :=
    Integrable.of_bound hd_meas.aestronglyMeasurable R_max <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hd_bound x).1]
        exact (hd_bound x).2
  have hlayer : ∫ x, d x ∂μ = ∫ r in Ioc 0 R_max, μ.real {x | r ≤ d x} :=
    hd_int.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun x ↦ (hd_bound x).1)
      (Eventually.of_forall fun x ↦ (hd_bound x).2)
  let tail : ℝ → ℝ := fun r ↦ μ.real {x | r ≤ d x}
  have htail_anti : Antitone tail := fun a b hab ↦
    measureReal_mono fun x hx ↦ hab.trans hx
  have htail_int : ∀ a b, IntervalIntegrable tail volume a b := fun a b ↦
    htail_anti.intervalIntegrable
  have hR_nn : 0 ≤ R_max := hr₁.le.trans (hr₁₂.trans hr₂R)
  have hsplit : ∫ r in (0 : ℝ)..R_max, tail r =
      (∫ r in (0 : ℝ)..r₁, tail r) + (∫ r in r₁..r₂, tail r) + (∫ r in r₂..R_max, tail r) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (htail_int 0 r₁) (htail_int r₁ r₂)
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (htail_int 0 r₂) (htail_int r₂ R_max)
    linarith
  have hpart0 : ∫ r in (0 : ℝ)..r₁, tail r ≤ C₀ * r₁ := by
    have hconst : ∫ _ in (0 : ℝ)..r₁, C₀ = C₀ * r₁ := by simp [mul_comm]
    rw [← hconst, intervalIntegral.integral_of_le hr₁.le, intervalIntegral.integral_of_le hr₁.le]
    refine integral_mono_ae (htail_int 0 r₁).1 intervalIntegrable_const.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h0 r hr
  have hpart1 : ∫ r in r₁..r₂, tail r ≤
      C₁ * (r₁ * Real.log (r₂ / r₁) + (r₂ ^ 2 - r₁ ^ 2) / 2) := by
    have hr₂_pos : 0 < r₂ := hr₁.trans_le hr₁₂
    have hinv_int : IntervalIntegrable (fun r : ℝ ↦ r₁ / r) volume r₁ r₂ := by
      have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (uIcc r₁ r₂) := by
        refine continuousOn_id.inv₀ fun r hr ↦ ?_
        rw [uIcc_of_le hr₁₂] at hr
        exact (hr₁.trans_le hr.1).ne'
      simpa [div_eq_mul_inv] using (hcont.intervalIntegrable).const_mul r₁
    have hid_int : IntervalIntegrable (fun r : ℝ ↦ r) volume r₁ r₂ :=
      continuous_id.intervalIntegrable r₁ r₂
    have hmid_int : IntervalIntegrable (fun r : ℝ ↦ C₁ * (r₁ / r + r)) volume r₁ r₂ :=
      (hinv_int.add hid_int).const_mul C₁
    have hmid_eval : ∫ r in r₁..r₂, C₁ * (r₁ / r + r) =
        C₁ * (r₁ * Real.log (r₂ / r₁) + (r₂ ^ 2 - r₁ ^ 2) / 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hinv_int hid_int]
      have hinv_eval : ∫ r in r₁..r₂, r₁ / r = r₁ * Real.log (r₂ / r₁) := by
        have heq : (fun r : ℝ ↦ r₁ / r) = fun r ↦ r₁ * r⁻¹ := by
          ext r
          rw [div_eq_mul_inv]
        rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos hr₁ hr₂_pos]
      rw [hinv_eval, integral_id]
    rw [← hmid_eval, intervalIntegral.integral_of_le hr₁₂, intervalIntegral.integral_of_le hr₁₂]
    refine integral_mono_ae (htail_int r₁ r₂).1 hmid_int.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h1 r hr
  have hpart2 : ∫ r in r₂..R_max, tail r ≤ C₂ * r₂ * (R_max - r₂) := by
    have hconst : ∫ _ in r₂..R_max, C₂ * r₂ = C₂ * r₂ * (R_max - r₂) := by
      simp [mul_comm, mul_assoc]
    rw [← hconst, intervalIntegral.integral_of_le hr₂R, intervalIntegral.integral_of_le hr₂R]
    refine integral_mono_ae (htail_int r₂ R_max).1 intervalIntegrable_const.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h2 r hr
  rw [hlayer, ← intervalIntegral.integral_of_le hR_nn]
  dsimp only [tail] at hsplit hpart0 hpart1 hpart2
  linarith

/-- Elementary logarithm-to-power bound: for `0 < x` and `0 < α`, `Real.log x ≤ x ^ α / α`. -/
private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀' hα]
  linarith

/-- Helper bounding the middle logarithmic term in `three_regime_tail_power_bound_of_two_le` by an
explicit constant multiple of `ε ^ (1 / (4 * n) + 1 / (4 * n ^ 2))`. -/
private lemma three_regime_log_term_le {n : ℕ} (hn : 2 ≤ n) {K₁ ε : ℝ}
    (hK₁ : 0 < K₁) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    let δ_exp : ℝ := ((n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
    let r₁ : ℝ := K₁ * ε ^ (1 / (2 * (n : ℝ)))
    let r₂ : ℝ := ε ^ (1 / (4 * (n : ℝ)))
    r₁ * Real.log (r₂ / r₁) ≤
      K₁ * (max (Real.log K₁⁻¹) 0 + 1 / (4 * (n : ℝ) * δ_exp)) *
        ε ^ (1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2)) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set δ_exp : ℝ := ((n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
  have hδ_pos : 0 < δ_exp := by positivity
  set β : ℝ := 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2)
  set r₁ : ℝ := K₁ * ε ^ (1 / (2 * (n : ℝ)))
  set r₂ : ℝ := ε ^ (1 / (4 * (n : ℝ)))
  have hgap1 : 1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ)) = 1 / (4 * (n : ℝ)) := by
    field_simp [hn_pos.ne']
    ring
  have hβ_add : β + δ_exp = 1 / (2 * (n : ℝ)) := by
    dsimp only [β, δ_exp]
    field_simp [hn_pos.ne']
    ring
  have hratio : r₂ / r₁ = K₁⁻¹ * (ε⁻¹) ^ (1 / (4 * (n : ℝ))) := by
    dsimp only [r₁, r₂]
    rw [Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le]
    have hdiv : ε ^ (1 / (4 * (n : ℝ))) / ε ^ (1 / (2 * (n : ℝ))) =
        ε ^ (-(1 / (4 * (n : ℝ)))) := by
      rw [← Real.rpow_sub hε_pos]
      congr 1
      linarith [hgap1]
    calc
      ε ^ (1 / (4 * (n : ℝ))) / (K₁ * ε ^ (1 / (2 * (n : ℝ))))
          = K₁⁻¹ * (ε ^ (1 / (4 * (n : ℝ))) / ε ^ (1 / (2 * (n : ℝ)))) := by
        field_simp [hK₁.ne', (Real.rpow_pos_of_pos hε_pos _).ne']
      _ = K₁⁻¹ * ε ^ (-(1 / (4 * (n : ℝ)))) := by rw [hdiv]
  have hlog_eq : Real.log (r₂ / r₁) =
      Real.log K₁⁻¹ + (1 / (4 * (n : ℝ))) * Real.log ε⁻¹ := by
    have hpow_ne : (ε⁻¹) ^ (1 / (4 * (n : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos (inv_pos.mpr hε_pos) _).ne'
    rw [hratio, Real.log_mul (inv_ne_zero hK₁.ne') hpow_ne, Real.log_rpow (inv_pos.mpr hε_pos)]
  have hlog_inv : Real.log ε⁻¹ ≤ ε ^ (-δ_exp) / δ_exp := by
    have h := log_le_rpow_div (inv_pos.mpr hε_pos) hδ_pos
    rwa [Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le] at h
  have h1_le_neg : 1 ≤ ε ^ (-δ_exp) := by
    simpa [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (show -δ_exp ≤ 0 by linarith)
  have hlog_le : Real.log (r₂ / r₁) ≤
      (max (Real.log K₁⁻¹) 0 + 1 / (4 * (n : ℝ) * δ_exp)) * ε ^ (-δ_exp) := by
    rw [hlog_eq]
    have hpartA : Real.log K₁⁻¹ ≤ max (Real.log K₁⁻¹) 0 * ε ^ (-δ_exp) :=
      (le_max_left _ _).trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le_neg (le_max_right _ _)
    have hpartB : (1 / (4 * (n : ℝ))) * Real.log ε⁻¹ ≤
        (1 / (4 * (n : ℝ) * δ_exp)) * ε ^ (-δ_exp) := by
      have h := mul_le_mul_of_nonneg_left hlog_inv (show (0 : ℝ) ≤ 1 / (4 * (n : ℝ)) by positivity)
      calc
        (1 / (4 * (n : ℝ))) * Real.log ε⁻¹ ≤ (1 / (4 * (n : ℝ))) * (ε ^ (-δ_exp) / δ_exp) := h
        _ = (1 / (4 * (n : ℝ) * δ_exp)) * ε ^ (-δ_exp) := by field_simp [hn_pos.ne', hδ_pos.ne']
    linarith
  have hpow_comb : ε ^ (1 / (2 * (n : ℝ))) * ε ^ (-δ_exp) = ε ^ β := by
    rw [← Real.rpow_add hε_pos]
    congr 1
    linarith [hβ_add]
  calc
    r₁ * Real.log (r₂ / r₁)
        ≤ r₁ * ((max (Real.log K₁⁻¹) 0 + 1 / (4 * (n : ℝ) * δ_exp)) * ε ^ (-δ_exp)) :=
      mul_le_mul_of_nonneg_left hlog_le (by dsimp only [r₁]; positivity)
    _ = K₁ * (max (Real.log K₁⁻¹) 0 + 1 / (4 * (n : ℝ) * δ_exp)) *
          (ε ^ (1 / (2 * (n : ℝ))) * ε ^ (-δ_exp)) := by dsimp only [r₁]; ring
    _ = K₁ * (max (Real.log K₁⁻¹) 0 + 1 / (4 * (n : ℝ) * δ_exp)) * ε ^ β := by rw [hpow_comb]

/-- **Polynomial scaling for three-regime tails in dimension `n ≥ 2`**: for `2 ≤ n` and positive
constants `C₀, C₁, C₂, K₁, K₃`, there exist `ε_max > 0` and `C > 0` such that for all
`0 < ε ≤ ε_max`, the scales `r₁ = K₁ * ε ^ (1 / (2 * n))`, `r₂ = ε ^ (1 / (4 * n))`, and
`R_max = K₃ * ε ^ (1 / (4 * n ^ 2))` satisfy `r₁ ≤ r₂ ≤ R_max` and the three-regime bound is at
most `C * ε ^ (1 / (4 * n) + 1 / (4 * n ^ 2))`. -/
theorem three_regime_tail_power_bound_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {C₀ C₁ C₂ K₁ K₃ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) :
    ∃ ε_max > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε_max →
      let r₁ := K₁ * ε ^ (1 / (2 * n : ℝ))
      let r₂ := ε ^ (1 / (4 * n : ℝ))
      let R_max := K₃ * ε ^ (1 / (4 * n ^ 2 : ℝ))
      r₁ ≤ r₂ ∧ r₂ ≤ R_max ∧
        C₀ * r₁ + C₁ * (r₁ * Real.log (r₂ / r₁) + r₂ ^ 2 / 2) + C₂ * r₂ * R_max ≤
          C * ε ^ (1 / (4 * n : ℝ) + 1 / (4 * n ^ 2 : ℝ)) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set δ_exp : ℝ := ((n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
  have hδ_pos : 0 < δ_exp := by positivity
  set β : ℝ := 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2)
  have hβ_add : β + δ_exp = 1 / (2 * (n : ℝ)) := by
    dsimp only [β, δ_exp]; field_simp [hn_pos.ne']; ring
  have hgap2 : 1 / (4 * (n : ℝ)) - 1 / (4 * (n : ℝ) ^ 2) = δ_exp := by
    dsimp only [δ_exp]; field_simp [hn_pos.ne']
  have hgap1 : 1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ)) = 1 / (4 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  set ε_max : ℝ := min 1 (min (K₁ ^ (-(4 * (n : ℝ)))) (K₃ ^ (1 / δ_exp)))
  have hε_max_pos : 0 < ε_max :=
    lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hK₁ _) (Real.rpow_pos_of_pos hK₃ _))
  set L_const : ℝ := max (Real.log K₁⁻¹) 0 + 1 / (4 * (n : ℝ) * δ_exp)
  have hL_pos : 0 < L_const := by
    have : 0 ≤ max (Real.log K₁⁻¹) 0 := le_max_right _ _
    have : 0 < 1 / (4 * (n : ℝ) * δ_exp) := by positivity
    linarith
  set C : ℝ := C₀ * K₁ + C₁ * K₁ * L_const + C₁ / 2 + C₂ * K₃
  refine ⟨ε_max, hε_max_pos, C, by positivity, fun ε hε_pos hε_le ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_le_K₁ : ε ≤ K₁ ^ (-(4 * (n : ℝ))) :=
    hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_K₃ : ε ≤ K₃ ^ (1 / δ_exp) :=
    hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set r₁ : ℝ := K₁ * ε ^ (1 / (2 * (n : ℝ)))
  set r₂ : ℝ := ε ^ (1 / (4 * (n : ℝ)))
  set R_max : ℝ := K₃ * ε ^ (1 / (4 * (n : ℝ) ^ 2))
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    have hpow : ε ^ (1 / (4 * (n : ℝ))) ≤ K₁⁻¹ := by
      have h1 := Real.rpow_le_rpow hε_pos.le hε_le_K₁
        (show (0 : ℝ) ≤ 1 / (4 * (n : ℝ)) by positivity)
      rw [← Real.rpow_mul hK₁.le] at h1
      have hmul : -(4 * (n : ℝ)) * (1 / (4 * (n : ℝ))) = -1 := by field_simp [hn_pos.ne']
      rwa [hmul, Real.rpow_neg_one] at h1
    have hsplit : ε ^ (1 / (2 * (n : ℝ))) = ε ^ (1 / (4 * (n : ℝ))) * ε ^ (1 / (4 * (n : ℝ))) := by
      rw [← Real.rpow_add hε_pos]; congr 1; linarith [hgap1]
    have hKε : K₁ * ε ^ (1 / (4 * (n : ℝ))) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hpow hK₁.le).trans_eq (mul_inv_cancel₀ hK₁.ne')
    dsimp only [r₁, r₂]
    rw [hsplit, ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hKε (Real.rpow_nonneg hε_pos.le _)
  have hr₂_le_R : r₂ ≤ R_max := by
    have hpow : ε ^ δ_exp ≤ K₃ := by
      have h1 := Real.rpow_le_rpow hε_pos.le hε_le_K₃ hδ_pos.le
      rw [← Real.rpow_mul hK₃.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h1
      exact h1
    have hsplit : ε ^ (1 / (4 * (n : ℝ))) = ε ^ δ_exp * ε ^ (1 / (4 * (n : ℝ) ^ 2)) := by
      rw [← Real.rpow_add hε_pos]; congr 1; linarith [hgap2]
    dsimp only [r₂, R_max]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hε_pos.le _)
  have hε_half_le_β : ε ^ (1 / (2 * (n : ℝ))) ≤ ε ^ β :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (by linarith)
  have hterm0 : C₀ * r₁ ≤ C₀ * K₁ * ε ^ β := by
    dsimp only [r₁]; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hε_half_le_β (mul_nonneg hC₀.le hK₁.le)
  have hterm_sq : C₁ * (r₂ ^ 2 / 2) ≤ (C₁ / 2) * ε ^ β := by
    have hr₂_sq : r₂ ^ 2 = ε ^ (1 / (2 * (n : ℝ))) := by
      dsimp only [r₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]
      congr 1; field_simp [hn_pos.ne']; ring
    rw [hr₂_sq]
    linarith [mul_le_mul_of_nonneg_left hε_half_le_β (show 0 ≤ C₁ / 2 by positivity)]
  have hterm2 : C₂ * r₂ * R_max = C₂ * K₃ * ε ^ β := by
    dsimp only [r₂, R_max, β]; rw [Real.rpow_add hε_pos]; ring
  have hterm_log : C₁ * (r₁ * Real.log (r₂ / r₁)) ≤ C₁ * K₁ * L_const * ε ^ β := by
    have hlog := three_regime_log_term_le hn hK₁ hε_pos hε_le1
    have hmul := mul_le_mul_of_nonneg_left hlog hC₁.le
    dsimp only [r₁, r₂, L_const, β, δ_exp] at hmul ⊢
    linarith
  refine ⟨hr₁_le_r₂, hr₂_le_R, ?_⟩
  have hsum : C₀ * r₁ + C₁ * (r₁ * Real.log (r₂ / r₁) + r₂ ^ 2 / 2) + C₂ * r₂ * R_max =
      C₀ * r₁ + C₁ * (r₁ * Real.log (r₂ / r₁)) + C₁ * (r₂ ^ 2 / 2) + C₂ * r₂ * R_max := by ring
  rw [hsum]
  dsimp only [C]
  linarith

/-- **Dimension-one logarithmic obstruction**: at `n = 1`, the scales `r₁(ε) = ε ^ (1 / 2)` and
`r₂(ε) = ε ^ (1 / 4)` produce a logarithmic divergence `r₁(ε) * log (r₂(ε) / r₁(ε))` that beats
every constant multiple of `ε ^ (1 / 2)` on `(0, 1)`. -/
theorem three_regime_tail_dim_one_log_lower :
    ∀ C : ℝ, ∃ ε ∈ Ioo (0 : ℝ) 1,
      C * ε ^ (1 / 2 : ℝ) <
        ε ^ (1 / 2 : ℝ) * Real.log (ε ^ (1 / 4 : ℝ) / ε ^ (1 / 2 : ℝ)) := by
  intro C
  set M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max C 0 := le_max_right C 0
    linarith
  have hC_lt_M : C < M := by
    have : C ≤ max C 0 := le_max_left C 0
    linarith
  set ε : ℝ := Real.exp (-(4 * M))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt1 : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨ε, ⟨hε_pos, hε_lt1⟩, ?_⟩
  have hdiv : ε ^ (1 / 4 : ℝ) / ε ^ (1 / 2 : ℝ) = ε ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub hε_pos]
    congr 1
    norm_num
  rw [hdiv, Real.log_rpow hε_pos, Real.log_exp]
  have hval : -(1 / 4 : ℝ) * -(4 * M) = M := by ring
  rw [hval, mul_comm (ε ^ (1 / 2 : ℝ)) M]
  exact mul_lt_mul_of_pos_right hC_lt_M (Real.rpow_pos_of_pos hε_pos _)

end ThreeRegimeLayerCake

end MeasureTheory
