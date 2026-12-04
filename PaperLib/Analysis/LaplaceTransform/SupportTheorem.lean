module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Convolution.Titchmarsh.Phragmen
import PaperLib.Analysis.LaplaceTransform.SupportTheorem.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Complex.LaplaceTransform

/-!
# Arendt–Batty–Hieber–Neubrander Support Theorem along Separated Müntz Sequences

This module proves the Arendt–Batty–Hieber–Neubrander support theorem for unilateral Laplace
transforms of bounded measurable functions sampled along uniformly separated Müntz sequences,
its sharp `limsup` support-infimum formula in `EReal`, and concrete positive and sharpness
witnesses.

## Main declarations

* `MeasureTheory.ae_eq_zero_Ioo_of_laplace_exp_bound_muntz`: bounded measurable `H` on `[0, ∞)`
  with `|∫_{Ioi 0} exp (-lam n * t) * H t| ≤ C * exp (-b * lam n)` along a uniformly separated
  Müntz sequence vanishes a.e. on `(0, b)`.
* `MeasureTheory.ae_eq_zero_Ioo_sSup_ae_zero`: nonemptiness, boundedness, and attainment of the
  maximal initial vanishing threshold `b₀ := sSup {b | 0 ≤ b ∧ H =ᵐ[Ioo 0 b] 0}`.
* `MeasureTheory.sSup_ae_zero_eq_neg_limsup_log_laplace_muntz`: sharp identity
  `-(b₀ : EReal) = limsup (fun n ↦ (1 / lam n : ℝ) * log |∫_{Ioi 0} exp (-lam n * t) * H t|)`.
* `MeasureTheory.laplace_support_indicator_Ici_one_witness`: positive witness `H = 1_{[1, ∞)}`,
  `lam n = n + 1` attaining `b₀ = 1`.
* `MeasureTheory.exists_laplace_zero_muntz_counterexample`: bounded oscillatory counterexample along
  `lam n = 2 ^ n` showing Müntz divergence cannot be dropped.
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter Complex
open scoped Topology Interval

/-! ### One-Step Vanishing via Fubini Integration by Parts and Phragmén -/

section OneStepVanishing

private lemma sep_ge_add_nat' {ν : ℕ → ℝ} {δ : ℝ} (hsep : ∀ n, ν n + δ ≤ ν (n + 1)) :
    ∀ n k : ℕ, ν n + (k : ℝ) * δ ≤ ν (n + k) := fun n k ↦ by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc]; push_cast; linarith [hsep (n + k)]

private lemma strictMono_of_sep' {ν : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ n, ν n + δ ≤ ν (n + 1)) : StrictMono ν :=
  strictMono_nat_of_lt_succ fun n ↦ by linarith [hsep n]

private lemma pos_of_sep' {ν : ℕ → ℝ} {δ : ℝ} (h0 : 0 < ν 0) (hδ : 0 < δ)
    (hsep : ∀ n, ν n + δ ≤ ν (n + 1)) (n : ℕ) : 0 < ν n := by
  have h := sep_ge_add_nat' hsep 0 n; rw [zero_add] at h
  have : 0 ≤ (n : ℝ) * δ := by positivity
  linarith

private lemma nonneg_of_ae_abs_le_Ici {H : ℝ → ℝ} {M : ℝ}
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M) : 0 ≤ M := by
  have : NeZero (volume.restrict (Ici (0 : ℝ))) := ⟨by simp [Real.volume_Ici]⟩
  obtain ⟨_, ht⟩ := hH_bdd.exists; exact (abs_nonneg _).trans ht

private lemma qmp_restrict_of_map_ac' {f : ℝ → ℝ} {s t : Set ℝ} (hf : Measurable f)
    (ht : MeasurableSet t) (hac : Measure.map f volume ≪ volume) (hst : s ⊆ f ⁻¹' t) :
    QuasiMeasurePreserving f (volume.restrict s) (volume.restrict t) :=
  ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ by
    rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA)]
    have h0' : volume (A ∩ t) = 0 := by rwa [Measure.restrict_apply hA] at h0
    refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, hst hx2⟩ : f ⁻¹' A ∩ s ⊆ f ⁻¹' (A ∩ t)) ?_
    have := hac h0'; rwa [Measure.map_apply hf (hA.inter ht)] at this⟩

private lemma integrableOn_exp_neg_mul_Ioi {H : ℝ → ℝ} {M r : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ici 0)))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * H t) (Ioi 0) volume := by
  have hM := nonneg_of_ae_abs_le_Ici hH_bdd
  refine ((exp_neg_integrableOn_Ioi 0 hr).const_mul M).mono'
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-r * t)).aestronglyMeasurable.mul
      (hH_meas.mono_set Ioi_subset_Ici_self)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hH_bdd] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

private lemma integral_exp_mul_primitive_eq {H : ℝ → ℝ} {M a : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ici 0)))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M) (ha : 0 ≤ a) (x : ℝ) :
    ∫ t in (0 : ℝ)..a, x * Real.exp (-x * t) * (∫ s in (0 : ℝ)..t, H s) =
      (∫ s in (0 : ℝ)..a, Real.exp (-x * s) * H s) -
        Real.exp (-x * a) * (∫ s in (0 : ℝ)..a, H s) := by
  have hM_nn : 0 ≤ M := nonneg_of_ae_abs_le_Ici hH_bdd
  have hsub : Ioc (0 : ℝ) a ⊆ Ici 0 := fun _ ht ↦ ht.1.le
  have hH_int : IntegrableOn H (Ioc 0 a) volume :=
    (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' (hH_meas.mono_set hsub)
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hH_bdd] with t ht
          simpa [Real.norm_eq_abs] using ht)
  let μ : Measure ℝ := volume.restrict (Ioc 0 a)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let K (t s : ℝ) : ℝ := if s ≤ t then x * Real.exp (-x * t) * H s else 0
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ x * Real.exp (-x * p.1)).aestronglyMeasurable.mul
        (hH_meas.mono_set hsub).comp_snd).indicator
        (isClosed_le continuous_snd continuous_fst).measurableSet).congr
        (.of_forall fun p ↦ by simp [K, Function.uncurry, Set.indicator_apply])
    refine (integrable_const (|x| * Real.exp (|x| * a) * M)).mono' hK_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae_restrict_of_subset hsub hH_bdd)]
      with p hp1 hp2
    dsimp only [Function.uncurry, K]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-x * p.1) ≤ Real.exp (|x| * a) := Real.exp_le_exp.mpr
        ((by nlinarith [neg_le_abs x, hp1.1] : -x * p.1 ≤ |x| * p.1).trans
          (mul_le_mul_of_nonneg_left hp1.2 (abs_nonneg x)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg x)) hp2 (abs_nonneg _)
        (by positivity)
    · rw [norm_zero]; positivity
  have hlhs : ∫ t, (∫ s, K t s ∂μ) ∂μ =
      ∫ t in (0 : ℝ)..a, x * Real.exp (-x * t) * (∫ s in (0 : ℝ)..t, H s) := by
    rw [intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hind : ∀ s ∈ Ioc 0 a,
        K t s = (Ioc 0 t).indicator (fun s ↦ x * Real.exp (-x * t) * H s) s :=
      fun s hs ↦ by
        simp only [K, Set.indicator_apply, Set.mem_Ioc]
        by_cases hst : s ≤ t <;> simp [hst, hs.1]
    rw [setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2), integral_const_mul,
      intervalIntegral.integral_of_le ht.1.le]
  have hrhs : ∫ s, (∫ t, K t s ∂μ) ∂μ = (∫ s in (0 : ℝ)..a, Real.exp (-x * s) * H s) -
      Real.exp (-x * a) * (∫ s in (0 : ℝ)..a, H s) := by
    have heach : ∀ s ∈ Ioc 0 a, ∫ t in Ioc 0 a, K t s =
        Real.exp (-x * s) * H s - Real.exp (-x * a) * H s := fun s hs ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by simp [K, Set.indicator_apply] :
          EqOn (fun t ↦ K t s) ((Ici s).indicator fun t ↦ x * Real.exp (-x * t) * H s) (Ioc 0 a)),
        setIntegral_indicator measurableSet_Ici,
        show Ioc 0 a ∩ Ici s = Icc s a by
          ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩⟩,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_mul_const]
      have hftc : ∫ t in s..a, x * Real.exp (-x * t) = Real.exp (-x * s) - Real.exp (-x * a) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -Real.exp (-x * u))
          (fun t _ ↦ by
            have h1 := ((hasDerivAt_id' t).const_mul (-x)).exp.fun_neg
            simpa [mul_comm, neg_mul] using h1)
          ((by fun_prop : Continuous fun t ↦ x * Real.exp (-x * t)).intervalIntegrable _ _)]; ring
      rw [hftc]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc heach]
    have h1 : IntegrableOn (fun s ↦ Real.exp (-x * s) * H s) (Ioc 0 a) volume :=
      hH_int.bdd_mul (c := Real.exp (|x| * a))
        ((by fun_prop : Continuous fun s ↦ Real.exp (-x * s)).aestronglyMeasurable) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((by nlinarith [neg_le_abs x, hs.1] : -x * s ≤ |x| * s).trans
            (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg x))))
    rw [integral_sub h1 (hH_int.const_mul _), integral_const_mul,
      ← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le ha]
  rw [← hlhs, MeasureTheory.integral_integral_swap hK_int, hrhs]

private lemma ae_eq_zero_Ioo_of_primitive_eq_zero {H : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hH_int : IntervalIntegrable H volume 0 a)
    (hG : ∀ t ∈ Icc 0 a, ∫ s in (0 : ℝ)..t, H s = 0) :
    H =ᵐ[volume.restrict (Ioo 0 a)] 0 := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hH_int.ae_hasDerivAt_integral] with t ht ht_mem
  have h1 := ht (by rw [uIcc_of_le ha.le]; exact ⟨ht_mem.1.le, ht_mem.2.le⟩) 0
    (by rw [uIcc_of_le ha.le]; exact ⟨le_rfl, ha.le⟩)
  have h2 : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, H s) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with y hy; exact hG y ⟨hy.1.le, hy.2.le⟩)
  exact h1.unique h2

private lemma exp_decay_Ioc_of_sep_one_ge_twelve {H : ℝ → ℝ} {ν : ℕ → ℝ} {M C b : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ici 0)))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M)
    (hν0 : 0 < ν 0) (hν_sep : ∀ n, ν n + 1 ≤ ν (n + 1))
    (hν_div : ¬ Summable fun n ↦ 1 / ν n) (hb : 12 ≤ b)
    (h_lap : ∀ n, |∫ t in Ioi (0 : ℝ), Real.exp (-ν n * t) * H t| ≤ C * Real.exp (-b * ν n)) :
    ∀ x : ℝ, 0 < x →
      |∫ t in (0 : ℝ)..b, Real.exp (-x * t) * H t| ≤ M * b * Real.exp (-(b / 8) * x) := by
  have hM_nn : 0 ≤ M := nonneg_of_ae_abs_le_Ici hH_bdd
  have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h_lap 0)) (Real.exp_pos _)
  have hb_pos : 0 < b := by linarith
  have hν_pos : ∀ n, 0 < ν n := pos_of_sep' hν0 one_pos hν_sep
  have hν_sm : StrictMono ν := strictMono_of_sep' one_pos hν_sep
  let φ (w : ℂ) : ℂ := ∫ t in (0 : ℝ)..b, (H t : ℂ) * cexp (-w * (t : ℂ))
  have hφ_bdd : ∀ w : ℂ, 0 ≤ w.re → ‖φ w‖ ≤ M * b := fun w hre ↦ by
    have hle : ‖φ w‖ ≤ ∫ _ in (0 : ℝ)..b, M := by
      refine intervalIntegral.norm_integral_le_of_norm_le hb_pos.le ?_ intervalIntegrable_const
      refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) b ⊆ Ici 0 from fun _ ht ↦ ht.1.le) hH_bdd,
        ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        Complex.re_mul_ofReal, Complex.neg_re]
      exact (mul_le_mul ht (Real.exp_le_one_iff.mpr (by nlinarith [ht_mem.1]))
        (Real.exp_pos _).le hM_nn).trans_eq (mul_one M)
    simpa [hb_pos.le, mul_comm] using hle
  have hφ_real : ∀ r : ℝ, φ (r : ℂ) = ((∫ t in (0 : ℝ)..b, Real.exp (-r * t) * H t : ℝ) : ℂ) :=
    fun r ↦ by
      have hfun : (fun t : ℝ ↦ (H t : ℂ) * cexp (-(r : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ ((Real.exp (-r * t) * H t : ℝ) : ℂ) := by
        ext t; rw [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul, mul_comm]
      dsimp only [φ]; rw [hfun, intervalIntegral.integral_ofReal]
  let K : ℝ := C + M / ν 0
  have hK_nn : 0 ≤ K := by positivity
  have hφ_ν : ∀ n : ℕ, ‖φ (ν n : ℂ)‖ ≤ K * Real.exp (-b * ν n) := fun n ↦ by
    rw [hφ_real, Complex.norm_real, Real.norm_eq_abs]
    have hint := integrableOn_exp_neg_mul_Ioi hH_meas hH_bdd (hν_pos n)
    have hsplit := intervalIntegral.integral_interval_add_Ioi hint
      (hint.mono_set (Ioi_subset_Ioi hb_pos.le))
    have htail : |∫ t in Ioi b, Real.exp (-ν n * t) * H t| ≤ (M / ν 0) * Real.exp (-b * ν n) := by
      have h1 : ‖∫ t in Ioi b, Real.exp (-ν n * t) * H t‖ ≤
          ∫ t in Ioi b, M * Real.exp (-ν n * t) := by
        refine norm_integral_le_of_norm_le
          ((integrableOn_exp_mul_Ioi (by linarith [hν_pos n]) b).const_mul M) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioi b ⊆ Ici 0 from fun _ ht ↦ hb_pos.le.trans ht.le) hH_bdd] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
        exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      rw [Real.norm_eq_abs, integral_const_mul, integral_exp_mul_Ioi (by linarith [hν_pos n]),
        neg_div_neg_eq, show Real.exp (-ν n * b) = Real.exp (-b * ν n) by congr 1; ring] at h1
      have hν_le : ν 0 ≤ ν n := hν_sm.monotone (Nat.zero_le n)
      calc _ ≤ (M / ν n) * Real.exp (-b * ν n) := h1.trans_eq (by ring)
        _ ≤ (M / ν 0) * Real.exp (-b * ν n) := by gcongr
    have htri : |∫ t in (0 : ℝ)..b, Real.exp (-ν n * t) * H t| ≤
        |∫ t in Ioi (0 : ℝ), Real.exp (-ν n * t) * H t| +
        |∫ t in Ioi b, Real.exp (-ν n * t) * H t| := by
      rw [show ∫ t in (0 : ℝ)..b, Real.exp (-ν n * t) * H t =
        (∫ t in Ioi (0 : ℝ), Real.exp (-ν n * t) * H t) -
        ∫ t in Ioi b, Real.exp (-ν n * t) * H t by linarith]; exact abs_sub _ _
    have hsum : C * Real.exp (-b * ν n) + (M / ν 0) * Real.exp (-b * ν n) =
        K * Real.exp (-b * ν n) := by simp only [K]; ring
    linarith [h_lap n]
  intro x hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ_real x]
  have hbound_N : ∀ N : ℕ, max (2 * x + 1) 1 ≤ (N : ℝ) →
      ‖φ (x : ℂ)‖ ≤ M * b * Real.exp (-x * (b / 8 - 1 / (N : ℝ))) +
        4 * K * (Real.exp (-(N : ℝ)) / (1 - Real.exp (-1))) := fun N hN ↦ by
    obtain ⟨n₀, n₁, _, hn₀, hT_ge, hT_le⟩ :=
      exists_Icc_sum_inv_between hν0 hν_sep hν_div hb ((le_max_right _ _).trans hN)
    set S := Finset.Icc n₀ n₁; set T := ∑ j ∈ S, 1 / ν j
    have hS2x : ∀ k ∈ S, 2 * x < ν k := fun k hk ↦ by
      linarith [hν_sm.monotone (Finset.mem_Icc.mp hk).1, (le_max_left _ _).trans hN]
    have hbl : ∏ j ∈ S, (ν j - x) / (ν j + x) ≤ Real.exp (-x * (b / 8 - 1 / (N : ℝ))) := by
      have hbl1 : ∏ j ∈ S, (ν j - x) / (ν j + x) ≤ ∏ j ∈ S, Real.exp (-x / ν j) :=
        Finset.prod_le_prod₀ (fun j hj ↦ div_nonneg (by linarith [hS2x j hj])
          (by linarith [hS2x j hj])) fun j hj ↦ by
          have hj2 := hS2x j hj
          have h1 : (ν j - x) / (ν j + x) = 1 - 2 * x / (ν j + x) := by
            field_simp [(by linarith : ν j + x ≠ 0)]; ring
          have h2 : x / ν j ≤ 2 * x / (ν j + x) :=
            (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
          have h3 := Real.add_one_le_exp (-x / ν j)
          rw [neg_div] at h3 ⊢
          linarith
      refine hbl1.trans ?_
      rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
      have hsum_eq : ∑ j ∈ S, (-x / ν j) = -x * T := by
        simp only [T, div_eq_mul_inv, Finset.mul_sum, neg_mul, one_mul]
      rw [hsum_eq]; nlinarith
    have hsum : ∑ k ∈ S, ‖φ (ν k : ℂ)‖ * ∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j| ≤
        K * (Real.exp (-(N : ℝ)) / (1 - Real.exp (-1))) := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (by rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_le hν_sep hn₀) hK_nn)
      refine (mul_le_mul (hφ_ν k) (blaschke_deriv_prod_bound hν0 hν_sep S k)
        (Finset.prod_nonneg fun j _ ↦ div_nonneg (by linarith [hν_pos k, hν_pos j]) (abs_nonneg _))
        (by positivity)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hν_pos k])) hK_nn
    have hmain := norm_entire_le_of_blaschke_set
      TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul (by positivity) hφ_bdd hx hν_sm hS2x
    exact hmain.trans ((add_le_add (mul_le_mul_of_nonneg_left hbl (by positivity))
      (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring))
  have ht : Tendsto (fun N : ℕ ↦ M * b * Real.exp (-x * (b / 8 - 1 / (N : ℝ))) +
      4 * K * (Real.exp (-(N : ℝ)) / (1 - Real.exp (-1)))) atTop
      (𝓝 (M * b * Real.exp (-(b / 8) * x))) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ -x * (b / 8 - 1 / (N : ℝ))) atTop (𝓝 (-(b / 8) * x)) := by
      simpa [sub_zero, mul_comm] using
        ((tendsto_const_nhds (x := b / 8)).sub hinv).const_mul (-x)
    have h2 : Tendsto (fun N : ℕ ↦ Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using ((Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul (M * b)).add
      ((h2.div_const (1 - Real.exp (-1))).const_mul (4 * K))
  exact ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨⌈max (2 * x + 1) 1⌉₊,
    fun N hN ↦ hbound_N N ((Nat.le_ceil _).trans (by exact_mod_cast hN))⟩)

private lemma ae_eq_zero_Ioo_div_eight_of_sep_one_ge_twelve
    {H : ℝ → ℝ} {ν : ℕ → ℝ} {M C b : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ici 0)))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M)
    (hν0 : 0 < ν 0) (hν_sep : ∀ n, ν n + 1 ≤ ν (n + 1))
    (hν_div : ¬ Summable fun n ↦ 1 / ν n) (hb : 12 ≤ b)
    (h_lap : ∀ n, |∫ t in Ioi (0 : ℝ), Real.exp (-ν n * t) * H t| ≤ C * Real.exp (-b * ν n)) :
    H =ᵐ[volume.restrict (Ioo 0 (b / 8))] 0 := by
  have hM_nn : 0 ≤ M := nonneg_of_ae_abs_le_Ici hH_bdd
  have hexp := exp_decay_Ioc_of_sep_one_ge_twelve hH_meas hH_bdd hν0 hν_sep hν_div hb h_lap
  set a := b / 8 with ha_def
  have ha_pos : 0 < a := by rw [ha_def]; linarith
  have ha_lt_b : a < b := by rw [ha_def]; linarith
  have hH_int_b : IntegrableOn H (Ioc 0 b) volume :=
    (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
      (hH_meas.mono_set (show Ioc (0 : ℝ) b ⊆ Ici 0 from fun _ ht ↦ ht.1.le))
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (show Ioc (0 : ℝ) b ⊆ Ici 0 from fun _ ht ↦ ht.1.le) hH_bdd] with t ht
          simpa [Real.norm_eq_abs] using ht)
  have hH_int_a : IntervalIntegrable H volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).mpr
      (hH_int_b.mono_set (Ioc_subset_Ioc_right ha_lt_b.le))
  let G (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, H s
  have hG_cont : ContinuousOn G (Icc 0 a) := by
    simpa [G, uIcc_of_le ha_pos.le] using
      intervalIntegral.continuousOn_primitive_interval' hH_int_a (by simp [ha_pos.le])
  have hG_bdd : ∀ t ∈ Icc 0 a, |G t| ≤ M * a := fun t ht ↦ by
    rw [← Real.norm_eq_abs]
    have hle : ‖G t‖ ≤ ∫ _ in (0 : ℝ)..t, M := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ intervalIntegrable_const
      refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) t ⊆ Ici 0 from fun _ hs ↦ hs.1.le) hH_bdd] with s hs
      simpa [Real.norm_eq_abs] using hs
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    nlinarith [ht.2]
  have h0a_decay : ∀ x : ℝ, 0 < x →
      |∫ t in (0 : ℝ)..a, Real.exp (-x * t) * H t| ≤ 2 * M * b * Real.exp (-a * x) := fun x hx ↦ by
    have htail : |∫ t in a..b, Real.exp (-x * t) * H t| ≤ M * b * Real.exp (-a * x) := by
      rw [← Real.norm_eq_abs]
      have hle : ‖∫ t in a..b, Real.exp (-x * t) * H t‖ ≤ ∫ _ in a..b, M * Real.exp (-a * x) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ha_lt_b.le ?_ intervalIntegrable_const
        refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioc a b ⊆ Ici 0 from fun _ ht ↦ ha_pos.le.trans ht.1.le) hH_bdd,
          ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht_mem.1])) ht (abs_nonneg _)
          (Real.exp_pos _).le
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_right (by linarith : b - a ≤ b)
        (by positivity)).trans_eq (by ring))
    have hint_uv : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ b →
        IntervalIntegrable (fun t ↦ Real.exp (-x * t) * H t) volume u v := fun u v hu huv hvb ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        ((hH_int_b.mono_set (Ioc_subset_Ioc hu hvb)).bdd_mul (c := 1)
          ((by fun_prop : Continuous fun t ↦ Real.exp (-x * t)).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_uv 0 a le_rfl ha_pos.le ha_lt_b.le) (hint_uv a b ha_pos.le ha_lt_b.le le_rfl)
    rw [show ∫ t in (0 : ℝ)..a, Real.exp (-x * t) * H t =
      (∫ t in (0 : ℝ)..b, Real.exp (-x * t) * H t) - ∫ t in a..b, Real.exp (-x * t) * H t
      by linarith]
    exact (abs_sub _ _).trans (by linarith [hexp x hx])
  have hphr : ∀ σ ≥ 0, |∫ u in (0 : ℝ)..a, Real.exp (σ * u) * G (a - u)| ≤
      max (2 * M * b + M * a) (a * Real.exp a * (M * a)) := fun σ hσ ↦ by
    have hch : ∫ u in (0 : ℝ)..a, Real.exp (σ * u) * G (a - u) =
        ∫ t in (0 : ℝ)..a, Real.exp (σ * (a - t)) * G t := by
      simpa only [sub_zero, sub_self, sub_sub_cancel] using
        intervalIntegral.integral_comp_sub_left
          (fun t ↦ Real.exp (σ * (a - t)) * G t) a (a := 0) (b := a)
    rw [hch]
    rcases le_or_gt σ 1 with hσ1 | hσ1
    · rw [← Real.norm_eq_abs]
      have hle : ‖∫ t in (0 : ℝ)..a, Real.exp (σ * (a - t)) * G t‖ ≤
          ∫ _ in (0 : ℝ)..a, Real.exp a * (M * a) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ha_pos.le ?_ intervalIntegrable_const
        refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
          (hG_bdd t ⟨ht.1.le, ht.2⟩) (abs_nonneg _) (Real.exp_pos _).le
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      exact (hle.trans_eq (by ring)).trans (le_max_right _ _)
    · have hσp : 0 < σ := by linarith
      have hibp := integral_exp_mul_primitive_eq hH_meas hH_bdd ha_pos.le σ
      have hmul_eq : σ * ∫ t in (0 : ℝ)..a, Real.exp (σ * (a - t)) * G t =
          Real.exp (σ * a) * (∫ s in (0 : ℝ)..a, Real.exp (-σ * s) * H s) - G a := by
        have hlhs : σ * ∫ t in (0 : ℝ)..a, Real.exp (σ * (a - t)) * G t =
            Real.exp (σ * a) * ∫ t in (0 : ℝ)..a, σ * Real.exp (-σ * t) * G t := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [show Real.exp (σ * (a - t)) = Real.exp (σ * a) * Real.exp (-σ * t) by
            rw [← Real.exp_add]; congr 1; ring]; ring
        rw [hlhs, hibp]
        have hex0 : Real.exp (σ * a) * Real.exp (-σ * a) = 1 := by
          rw [← Real.exp_add, show σ * a + -σ * a = 0 by ring, Real.exp_zero]
        dsimp only [G]; linear_combination -(∫ s in (0 : ℝ)..a, H s) * hex0
      have hb1 : |σ * ∫ t in (0 : ℝ)..a, Real.exp (σ * (a - t)) * G t| ≤ 2 * M * b + M * a := by
        rw [hmul_eq]
        have h1 : |Real.exp (σ * a) * ∫ s in (0 : ℝ)..a, Real.exp (-σ * s) * H s| ≤ 2 * M * b := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine (mul_le_mul_of_nonneg_left (h0a_decay σ hσp) (Real.exp_pos _).le).trans_eq ?_
          have hex0 : Real.exp (σ * a) * Real.exp (-a * σ) = 1 := by
            rw [← Real.exp_add, show σ * a + -a * σ = 0 by ring, Real.exp_zero]
          linear_combination (2 * M * b) * hex0
        exact (abs_sub _ _).trans (add_le_add h1 (hG_bdd a ⟨ha_pos.le, le_rfl⟩))
      rw [abs_mul, abs_of_pos hσp] at hb1
      exact (show |∫ t in (0 : ℝ)..a, Real.exp (σ * (a - t)) * G t| ≤ 2 * M * b + M * a by
        nlinarith [abs_nonneg (∫ t in (0 : ℝ)..a, Real.exp (σ * (a - t)) * G t)]).trans
        (le_max_left _ _)
  have hg_zero := eqOn_zero_of_abs_integral_exp_mul_le ha_pos
    (hG_cont.comp (continuousOn_const.sub continuousOn_id)
      fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self a hu.1⟩) hphr
  refine ae_eq_zero_Ioo_of_primitive_eq_zero ha_pos hH_int_a fun t ht ↦ ?_
  have h1 := hg_zero (⟨sub_nonneg.mpr ht.2, sub_le_self a ht.1⟩ : a - t ∈ Icc 0 a)
  dsimp only [Function.comp_apply, Pi.sub_apply, id_eq, G, Pi.zero_apply] at h1
  rwa [← ha_def, sub_sub_cancel] at h1

private lemma ae_eq_zero_Ioo_div_eight {H : ℝ → ℝ} {lam : ℕ → ℝ} {M C δ b : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ici 0)))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M)
    (hlam0 : 0 < lam 0) (hδ : 0 < δ) (hlam_sep : ∀ n, lam n + δ ≤ lam (n + 1))
    (hlam_div : ¬ Summable fun n ↦ 1 / lam n) (hb : 0 < b)
    (h_lap : ∀ n, |∫ t in Ioi (0 : ℝ), Real.exp (-lam n * t) * H t| ≤
      C * Real.exp (-b * lam n)) :
    H =ᵐ[volume.restrict (Ioo 0 (b / 8))] 0 := by
  let m : ℕ := max 1 ⌈(12 : ℝ) / (δ * b)⌉₊
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let α : ℝ := (m : ℝ) * δ
  have hα_pos : 0 < α := mul_pos hm_real hδ
  have hb_ge12 : 12 ≤ α * b := by
    have hceil : (12 : ℝ) / (δ * b) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 ⌈(12 : ℝ) / (δ * b)⌉₊))
    have := (div_le_iff₀ (mul_pos hδ hb)).mp hceil
    dsimp only [α]; linarith
  let ν (n : ℕ) : ℝ := lam (m * n) / α
  let H' (t : ℝ) : ℝ := H (t / α)
  have hν0 : 0 < ν 0 := by simpa [ν] using div_pos hlam0 hα_pos
  have hν_sep : ∀ n, ν n + 1 ≤ ν (n + 1) := fun n ↦ by
    have hgap := sep_ge_add_nat' hlam_sep (m * n) m
    rw [show m * n + m = m * (n + 1) by ring] at hgap
    dsimp only [ν, α]; rw [← div_add_same hα_pos.ne']
    exact div_le_div_of_nonneg_right hgap hα_pos.le
  have hν_div : ¬ Summable fun n ↦ 1 / ν n := fun hsum ↦ hlam_div <| by
    have hlam_pos := pos_of_sep' hlam0 hδ hlam_sep
    have hlam_mono := (strictMono_of_sep' hδ hlam_sep).monotone
    have hss := hsum.mul_left (1 / δ)
    refine summable_of_sum_range_le (c := ∑' q, (1 / δ) * (1 / ν q))
      (fun k ↦ by have := hlam_pos k; positivity) fun K ↦ ?_
    have h2 : ∑ k ∈ Finset.range (m * K), 1 / lam k =
        ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range m, 1 / lam (m * q + r) := by
      induction K with
      | zero => simp
      | succ K ih => rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    have h1 : ∑ k ∈ Finset.range K, 1 / lam k ≤ ∑ k ∈ Finset.range (m * K), 1 / lam k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_mul_of_pos_left K hm_pos))
        fun k _ _ ↦ by have := hlam_pos k; positivity
    have h3 : ∑ q ∈ Finset.range K, ∑ r ∈ Finset.range m, 1 / lam (m * q + r) ≤
        ∑ q ∈ Finset.range K, (1 / δ) * (1 / ν q) := Finset.sum_le_sum fun q _ ↦
      (Finset.sum_le_sum fun r _ ↦ one_div_le_one_div_of_le (hlam_pos _)
        (hlam_mono (Nat.le_add_right _ _))).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [ν, α]
        field_simp [hm_real.ne', hδ.ne', (hlam_pos (m * q)).ne'])
    exact (h1.trans_eq h2).trans (h3.trans (hss.sum_le_tsum (Finset.range K)
      fun q _ ↦ by have := pos_of_sep' hν0 one_pos hν_sep q; positivity))
  have hqmp_div : QuasiMeasurePreserving (fun t : ℝ ↦ t / α)
      (volume.restrict (Ici 0)) (volume.restrict (Ici 0)) :=
    qmp_restrict_of_map_ac' (measurable_id.div_const α) measurableSet_Ici
      (by rw [show (fun t : ℝ ↦ t / α) = fun t ↦ α⁻¹ * t by ext; ring,
            Real.map_volume_mul_left (inv_ne_zero hα_pos.ne')]
          exact Measure.smul_absolutelyContinuous)
      (fun t ht ↦ div_nonneg ht hα_pos.le)
  have h_lap' : ∀ n, |∫ t in Ioi (0 : ℝ), Real.exp (-ν n * t) * H' t| ≤
      (α * C) * Real.exp (-(α * b) * ν n) := fun n ↦ by
    have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-lam (m * n) * u) * H u) 0
      (inv_pos.mpr hα_pos)
    rw [mul_zero, inv_inv, smul_eq_mul] at hcomp
    rw [show (fun t : ℝ ↦ Real.exp (-ν n * t) * H' t) =
          fun t ↦ Real.exp (-lam (m * n) * (α⁻¹ * t)) * H (α⁻¹ * t) by
          ext t; simp only [ν, H', div_eq_inv_mul]; congr 2; ring,
      hcomp, abs_mul, abs_of_pos hα_pos]
    exact (mul_le_mul_of_nonneg_left (h_lap (m * n)) hα_pos.le).trans_eq (by
      rw [← mul_assoc]; congr 2; dsimp only [ν]; field_simp [hα_pos.ne'])
  have hzero' := ae_eq_zero_Ioo_div_eight_of_sep_one_ge_twelve
    (hH_meas.comp_quasiMeasurePreserving hqmp_div) (hqmp_div.ae hH_bdd) hν0 hν_sep hν_div
    hb_ge12 h_lap'
  have hqmp_mul : QuasiMeasurePreserving (fun t : ℝ ↦ α * t)
      (volume.restrict (Ioo 0 (b / 8))) (volume.restrict (Ioo 0 (α * b / 8))) :=
    qmp_restrict_of_map_ac' (measurable_const_mul α) measurableSet_Ioo
      (by rw [Real.map_volume_mul_left hα_pos.ne']; exact Measure.smul_absolutelyContinuous)
      (fun t ⟨h1, h2⟩ ↦ ⟨mul_pos hα_pos h1, by nlinarith⟩)
  filter_upwards [hqmp_mul.ae hzero'] with t ht
  simpa [H', mul_div_cancel_left₀ t hα_pos.ne'] using ht

end OneStepVanishing

/-! ### Main Support Theorem and Sharp `limsup` Support Formula -/

section MainTheorems

/-- **Arendt–Batty–Hieber–Neubrander support theorem along separated Müntz sequences**: if
`H : ℝ → ℝ` is bounded and a.e. strongly measurable on `[0, ∞)`, `(lam n)` is a positive sequence
with uniform separation `lam n + δ ≤ lam (n + 1)` (`δ > 0`) and divergent reciprocal sum
`¬ Summable (fun n ↦ 1 / lam n)`, and the unilateral Laplace transform satisfies
`|∫ t in Ioi 0, Real.exp (-lam n * t) * H t| ≤ C * Real.exp (-b * lam n)` for all `n`, then
`H = 0` almost everywhere on `(0, b)`. -/
theorem ae_eq_zero_Ioo_of_laplace_exp_bound_muntz
    {H : ℝ → ℝ} {lam : ℕ → ℝ} {M C δ b : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ici 0)))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M)
    (hlam0 : 0 < lam 0) (hδ : 0 < δ) (hlam_sep : ∀ n, lam n + δ ≤ lam (n + 1))
    (hlam_div : ¬ Summable fun n ↦ 1 / lam n)
    (h_lap : ∀ n, |∫ t in Ioi (0 : ℝ), Real.exp (-lam n * t) * H t| ≤
      C * Real.exp (-b * lam n)) :
    H =ᵐ[volume.restrict (Ioo 0 b)] 0 := by
  by_cases hb : 0 < b
  swap
  · rw [Ioo_eq_empty (not_lt.mpr (not_lt.mp hb)), Measure.restrict_empty]
    simp [Filter.EventuallyEq]
  have hlam_pos : ∀ n, 0 < lam n := pos_of_sep' hlam0 hδ hlam_sep
  have hiter : ∀ k : ℕ, H =ᵐ[volume.restrict (Ioo 0 ((1 - (7 / 8 : ℝ) ^ k) * b))] 0 := by
    intro k; induction k with
    | zero => simp [Filter.EventuallyEq]
    | succ k ih =>
      set a := (1 - (7 / 8 : ℝ) ^ k) * b
      have ha_nn : 0 ≤ a := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
        hb.le
      have ha_lt : a < b := by nlinarith [show (0 : ℝ) < (7 / 8 : ℝ) ^ k by positivity]
      let Ha (t : ℝ) : ℝ := H (t + a)
      have hqmp_add : QuasiMeasurePreserving (fun t : ℝ ↦ t + a)
          (volume.restrict (Ici 0)) (volume.restrict (Ici 0)) :=
        qmp_restrict_of_map_ac' (measurable_id.add_const a) measurableSet_Ici
          (by rw [map_add_right_eq_self]) (fun _ ht ↦ add_nonneg ht ha_nn)
      have hHa_lap : ∀ n, |∫ u in Ioi (0 : ℝ), Real.exp (-lam n * u) * Ha u| ≤
          C * Real.exp (-(b - a) * lam n) := fun n ↦ by
        have hint := integrableOn_exp_neg_mul_Ioi hH_meas hH_bdd (hlam_pos n)
        have hsplit := intervalIntegral.integral_interval_add_Ioi hint
          (hint.mono_set (Ioi_subset_Ioi ha_nn))
        have hfirst : ∫ t in (0 : ℝ)..a, Real.exp (-lam n * t) * H t = 0 := by
          rw [intervalIntegral.integral_of_le ha_nn, integral_Ioc_eq_integral_Ioo]
          exact integral_eq_zero_of_ae (by filter_upwards [ih] with t ht; simp [ht])
        rw [hfirst, zero_add] at hsplit
        have hshift : ∫ t in Ioi a, Real.exp (-lam n * t) * H t =
            Real.exp (-lam n * a) * ∫ u in Ioi (0 : ℝ), Real.exp (-lam n * u) * Ha u := by
          have htr : ∫ t in Ioi a, Real.exp (-lam n * t) * H t =
              ∫ u in Ioi (0 : ℝ), Real.exp (-lam n * (u + a)) * Ha u := by
            rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
              ← integral_add_right_eq_self (fun u ↦ (Ioi a).indicator
                (fun t ↦ Real.exp (-lam n * t) * H t) u) a]
            congr 1 with u; simp only [Set.indicator_apply, mem_Ioi, Ha]
            by_cases hu : 0 < u <;>
              simp [hu, show a < u + a ↔ 0 < u by constructor <;> intro h <;> linarith]
          rw [htr, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        have hmul := h_lap n
        rw [← hsplit, hshift, abs_mul, abs_of_pos (Real.exp_pos _)] at hmul
        exact le_of_mul_le_mul_left (hmul.trans_eq (by
          rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring))
          (Real.exp_pos _)
      have hstep := ae_eq_zero_Ioo_div_eight (hH_meas.comp_quasiMeasurePreserving hqmp_add)
        (hqmp_add.ae hH_bdd) hlam0 hδ hlam_sep hlam_div (sub_pos.mpr ha_lt) hHa_lap
      have hqmp_sub : QuasiMeasurePreserving (fun t : ℝ ↦ t - a)
          (volume.restrict (Ioo a (a + (b - a) / 8))) (volume.restrict (Ioo 0 ((b - a) / 8))) :=
        qmp_restrict_of_map_ac' (measurable_id.sub_const a) measurableSet_Ioo
          (by rw [map_sub_right_eq_self])
          (fun t ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
      have hsecond : H =ᵐ[volume.restrict (Ioo a (a + (b - a) / 8))] 0 := by
        filter_upwards [hqmp_sub.ae hstep] with t ht; simpa [Ha, sub_add_cancel] using ht
      rw [show (1 - (7 / 8 : ℝ) ^ (k + 1)) * b = a + (b - a) / 8 by rw [pow_succ]; ring,
        Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at ih hsecond
      filter_upwards [ih, hsecond, (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ a)]
        with t ht1 ht2 hta ht_mem
      rcases lt_or_gt_of_ne hta with hlt | hgt
      · exact ht1 ⟨ht_mem.1, hlt⟩
      · exact ht2 ⟨hgt, ht_mem.2⟩
  have hunion : Ioo 0 b = ⋃ k : ℕ, Ioo 0 ((1 - (7 / 8 : ℝ) ^ k) * b) := by
    ext t; simp only [Set.mem_Ioo, Set.mem_iUnion]
    refine ⟨fun ⟨ht0, htb⟩ ↦ ?_, fun ⟨k, ht0, htk⟩ ↦
      ⟨ht0, htk.trans_le (by nlinarith [show (0 : ℝ) ≤ (7 / 8 : ℝ) ^ k by positivity])⟩⟩
    have htend : Tendsto (fun k : ℕ ↦ (1 - (7 / 8 : ℝ) ^ k) * b) atTop (𝓝 b) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).mul_const b
    obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds htb)).exists; exact ⟨k, ht0, hk⟩
  rw [hunion, Filter.EventuallyEq, ae_restrict_iUnion_iff]; exact hiter

/-- For any function `H : ℝ → ℝ` that is not almost everywhere zero on `(0, ∞)`, the set of
initial vanishing thresholds `{b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0}` is nonempty and
bounded above, and its supremum `b₀` satisfies `0 ≤ b₀` and
`H =ᵐ[volume.restrict (Ioo 0 b₀)] 0`. -/
theorem ae_eq_zero_Ioo_sSup_ae_zero {H : ℝ → ℝ}
    (hH_ne : ¬ H =ᵐ[volume.restrict (Ioi 0)] 0) :
    let S := {b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0}
    S.Nonempty ∧ BddAbove S ∧ 0 ≤ sSup S ∧ H =ᵐ[volume.restrict (Ioo 0 (sSup S))] 0 := by
  intro S
  have hne : S.Nonempty := ⟨0, le_rfl, by simp [Filter.EventuallyEq]⟩
  have hbdd : BddAbove S := by
    by_contra hnb; rw [not_bddAbove_iff] at hnb; apply hH_ne
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo 0 (n : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
      exact ⟨fun ht ↦ ⟨⌈t⌉₊ + 1, ht, by push_cast; linarith [Nat.le_ceil t]⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hunion, Filter.EventuallyEq, ae_restrict_iUnion_iff]
    intro n; obtain ⟨b, hbS, hlt⟩ := hnb (n : ℝ)
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hlt.le) hbS.2
  have h0_le : 0 ≤ sSup S := le_csSup hbdd ⟨le_rfl, by simp [Filter.EventuallyEq]⟩
  have hae : H =ᵐ[volume.restrict (Ioo 0 (sSup S))] 0 := by
    by_cases hpos : 0 < sSup S
    swap
    · rw [Ioo_eq_empty (not_lt.mpr (not_lt.mp hpos)), Measure.restrict_empty]
      simp [Filter.EventuallyEq]
    choose b hbS hb_gt using fun k : ℕ ↦
      exists_lt_of_lt_csSup hne (show sSup S - 1 / ((k : ℝ) + 1) < sSup S by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    have hunion : Ioo 0 (sSup S) = ⋃ k : ℕ, Ioo 0 (b k) := by
      ext t; simp only [Set.mem_Ioo, Set.mem_iUnion]
      refine ⟨fun ⟨ht0, ht_lt⟩ ↦ ?_,
        fun ⟨k, ht0, htk⟩ ↦ ⟨ht0, htk.trans_le (le_csSup hbdd (hbS k))⟩⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ht_lt)
      exact ⟨k, ht0, by linarith [hb_gt k]⟩
    rw [hunion, Filter.EventuallyEq, ae_restrict_iUnion_iff]; exact fun k ↦ (hbS k).2
  exact ⟨hne, hbdd, h0_le, hae⟩

/-- **Sharp `limsup` support-infimum formula along separated Müntz sequences**: if `H : ℝ → ℝ` is
bounded and a.e. strongly measurable on `[0, ∞)` and not almost everywhere zero on `(0, ∞)`, and
`(lam n)` is a positive uniformly separated Müntz sequence (`lam n + δ ≤ lam (n + 1)` with `δ > 0`
and `¬ Summable (fun n ↦ 1 / lam n)`), then the maximal initial vanishing threshold
`b₀ := sSup {b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0}` satisfies
`-(b₀ : EReal) = limsup (fun n ↦ ((1 / lam n : ℝ) : EReal) *`
`ENNReal.log (ENNReal.ofReal |∫ t in Ioi 0, Real.exp (-lam n * t) * H t|)) atTop`. -/
theorem sSup_ae_zero_eq_neg_limsup_log_laplace_muntz
    {H : ℝ → ℝ} {lam : ℕ → ℝ} {M δ : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ici 0)))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M)
    (hH_ne : ¬ H =ᵐ[volume.restrict (Ioi 0)] 0)
    (hlam0 : 0 < lam 0) (hδ : 0 < δ) (hlam_sep : ∀ n, lam n + δ ≤ lam (n + 1))
    (hlam_div : ¬ Summable fun n ↦ 1 / lam n) :
    -((sSup {b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0} : ℝ) : EReal) =
      limsup (fun n : ℕ ↦ ((1 / lam n : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal |∫ t in Ioi (0 : ℝ), Real.exp (-lam n * t) * H t|)) atTop := by
  let S := {b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0}
  obtain ⟨_, hS_bdd, hb₀_nn, hb₀_ae⟩ := ae_eq_zero_Ioo_sSup_ae_zero hH_ne
  set b₀ := sSup S
  let I (n : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-lam n * t) * H t
  let u (n : ℕ) : EReal := ((1 / lam n : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal |I n|)
  have hlam_pos : ∀ n, 0 < lam n := pos_of_sep' hlam0 hδ hlam_sep
  have hM_pos : 0 < M := lt_of_le_of_ne (nonneg_of_ae_abs_le_Ici hH_bdd) fun hM0 ↦ hH_ne <| by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hH_bdd] with t ht
    rw [← hM0] at ht; exact abs_nonpos_iff.mp ht
  have hlam_atTop : Tendsto lam atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simpa using sep_ge_add_nat' hlam_sep 0 n)
      (tendsto_atTop_add_const_left atTop (lam 0) (tendsto_natCast_atTop_atTop.atTop_mul_const hδ))
  have h_le : limsup u atTop ≤ -(b₀ : EReal) := by
    have hbound : ∀ n : ℕ, |I n| ≤ (M / lam n) * Real.exp (-b₀ * lam n) := fun n ↦ by
      have hint := integrableOn_exp_neg_mul_Ioi hH_meas hH_bdd (hlam_pos n)
      have hsplit := intervalIntegral.integral_interval_add_Ioi hint
        (hint.mono_set (Ioi_subset_Ioi hb₀_nn))
      have hfirst : ∫ t in (0 : ℝ)..b₀, Real.exp (-lam n * t) * H t = 0 := by
        rw [intervalIntegral.integral_of_le hb₀_nn, integral_Ioc_eq_integral_Ioo]
        exact integral_eq_zero_of_ae (by filter_upwards [hb₀_ae] with t ht; simp [ht])
      rw [hfirst, zero_add] at hsplit; dsimp only [I]; rw [← hsplit, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Ioi (by linarith [hlam_pos n] : -lam n < 0) b₀).const_mul M)
        ?_).trans_eq ?_
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioi b₀ ⊆ Ici 0 from fun _ ht ↦ hb₀_nn.trans ht.le) hH_bdd] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
        exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [hlam_pos n]), neg_div_neg_eq,
          show Real.exp (-lam n * b₀) = Real.exp (-b₀ * lam n) by congr 1; ring]; ring
    let v (n : ℕ) : ℝ := Real.log (M / lam n) / lam n - b₀
    have hu_le : ∀ n : ℕ, u n ≤ (v n : EReal) := fun n ↦ by
      have h1 := ENNReal.log_le_log (ENNReal.ofReal_le_ofReal (hbound n))
      rw [ENNReal.log_ofReal_of_pos (mul_pos (div_pos hM_pos (hlam_pos n)) (Real.exp_pos _)),
        Real.log_mul (div_pos hM_pos (hlam_pos n)).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      have hnn : (0 : EReal) ≤ ((1 / lam n : ℝ) : EReal) := by
        exact_mod_cast (show 0 ≤ 1 / lam n by have := hlam_pos n; positivity)
      exact (mul_le_mul_of_nonneg_left h1 hnn).trans_eq (by
        rw [← EReal.coe_mul]; congr 1; dsimp only [v]; field_simp [(hlam_pos n).ne']; ring)
    have hv_tend : Tendsto (fun n ↦ (v n : EReal)) atTop (𝓝 (-(b₀ : EReal))) := by
      have hv_real : Tendsto v atTop (𝓝 (-b₀)) := by
        have hlog1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hloglam : Tendsto (fun n ↦ Real.log (lam n) / lam n) atTop (𝓝 0) :=
          hlog1.comp hlam_atTop
        have hveq : v = fun n ↦ (Real.log M / lam n - Real.log (lam n) / lam n) - b₀ := by
          ext n; dsimp only [v]; rw [Real.log_div hM_pos.ne' (hlam_pos n).ne', sub_div]
        rw [hveq]
        simpa using ((tendsto_const_nhds.div_atTop hlam_atTop).sub hloglam).sub tendsto_const_nhds
      simpa only [Function.comp_def, ← EReal.coe_neg] using
        continuous_coe_real_ereal.continuousAt.tendsto.comp hv_real
    exact (limsup_le_limsup (.of_forall hu_le)).trans_eq hv_tend.limsup_eq
  have h_ge : -(b₀ : EReal) ≤ limsup u atTop := by
    by_contra hlt; rw [not_le, ← EReal.coe_neg] at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    set b' := -r
    have hb'_gt : b₀ < b' := by linarith [EReal.coe_lt_coe_iff.mp hr2]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (eventually_lt_of_limsup_lt (by simpa [b'] using hr1 : limsup u atTop < ((-b' : ℝ) : EReal)))
    let C : ℝ := max 1 (∑ k ∈ Finset.range N, |I k| / Real.exp (-b' * lam k))
    have h_all : ∀ n : ℕ, |I n| ≤ C * Real.exp (-b' * lam n) := fun n ↦ by
      by_cases hn : N ≤ n
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        rw [one_mul]; by_cases hI0 : I n = 0
        · rw [hI0, abs_zero]; exact (Real.exp_pos _).le
        · have hIpos : 0 < |I n| := abs_pos.mpr hI0
          have hun := hN n hn; dsimp only [u] at hun
          rw [ENNReal.log_ofReal_of_pos hIpos, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hun
          have hlog : Real.log |I n| < -b' * lam n := by
            have hmul := mul_lt_mul_of_pos_left hun (hlam_pos n)
            rw [← mul_assoc, mul_one_div_cancel (hlam_pos n).ne', one_mul] at hmul
            linarith
          exact ((Real.log_lt_iff_lt_exp hIpos).mp hlog).le
      · refine (div_le_iff₀ (Real.exp_pos _)).mp ((Finset.single_le_sum (f := fun k ↦
            |I k| / Real.exp (-b' * lam k)) (fun k _ ↦ by positivity)
            (Finset.mem_range.mpr (not_le.mp hn))).trans (le_max_right _ _))
    exact not_lt.mpr (le_csSup hS_bdd ⟨hb₀_nn.trans hb'_gt.le,
      ae_eq_zero_Ioo_of_laplace_exp_bound_muntz hH_meas hH_bdd hlam0 hδ hlam_sep hlam_div h_all⟩)
      hb'_gt
  exact le_antisymm h_ge h_le

end MainTheorems

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `sSup_ae_zero_eq_neg_limsup_log_laplace_muntz`: for the step function
`H = (Ici 1).indicator 1` and the harmonic Müntz sequence `lam n = n + 1`, the maximal initial
vanishing threshold equals `1` and the negated `limsup` formula holds with value `-(1 : EReal)`. -/
theorem laplace_support_indicator_Ici_one_witness :
    let H : ℝ → ℝ := (Ici (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    AEStronglyMeasurable H (volume.restrict (Ici 0)) ∧
    (∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ 1) ∧
    (¬ H =ᵐ[volume.restrict (Ioi 0)] 0) ∧
    0 < lam 0 ∧ (∀ n, lam n + 1 ≤ lam (n + 1)) ∧ (¬ Summable fun n ↦ 1 / lam n) ∧
    sSup {b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0} = 1 ∧
    limsup (fun n : ℕ ↦ ((1 / lam n : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal |∫ t in Ioi (0 : ℝ), Real.exp (-lam n * t) * H t|)) atTop =
      -(1 : EReal) := by
  intro H lam
  have hmeas : AEStronglyMeasurable H (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_const.indicator measurableSet_Ici
  have hbdd : ∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ 1 := .of_forall fun t ↦ by
    dsimp only [H]; by_cases ht : t ∈ Ici (1 : ℝ) <;> simp [ht]
  have hne : ¬ H =ᵐ[volume.restrict (Ioi 0)] 0 := fun h0 ↦ by
    have : NeZero (volume.restrict (Ioo (1 : ℝ) 2)) := ⟨by simp [Real.volume_Ioo]⟩
    obtain ⟨t, ht_eq, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset
      (show Ioo (1 : ℝ) 2 ⊆ Ioi 0 from fun _ ht ↦ zero_lt_one.trans ht.1) h0).and
      (ae_restrict_mem measurableSet_Ioo)).exists
    simp [H, Set.indicator_of_mem (show t ∈ Ici (1 : ℝ) from ht_mem.1.le)] at ht_eq
  have hlam0 : 0 < lam 0 := by simp [lam]
  have hsep : ∀ n, lam n + 1 ≤ lam (n + 1) := fun n ↦ by simp [lam]
  have hdiv : ¬ Summable fun n ↦ 1 / lam n := by
    have h := (summable_nat_add_iff 1 (f := fun n : ℕ ↦ ((n : ℝ))⁻¹)).not.mpr
      Real.not_summable_natCast_inv
    simpa [lam, one_div] using h
  have hsSup : sSup {b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0} = 1 := by
    obtain ⟨_, hS_bdd, _, _⟩ := ae_eq_zero_Ioo_sSup_ae_zero hne
    have h1 : (1 : ℝ) ∈ {b : ℝ | 0 ≤ b ∧ H =ᵐ[volume.restrict (Ioo 0 b)] 0} :=
      ⟨zero_le_one, by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact .of_forall fun t ht ↦ Set.indicator_of_notMem (not_le.mpr ht.2) _⟩
    refine le_antisymm (csSup_le ⟨1, h1⟩ fun b hb ↦ by_contra fun hgt ↦ ?_) (le_csSup hS_bdd h1)
    have hgt' : 1 < b := not_le.mp hgt
    have : NeZero (volume.restrict (Ioo (1 : ℝ) b)) := ⟨by simp [Real.volume_Ioo, hgt']⟩
    obtain ⟨t, ht_eq, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left zero_le_one) hb.2).and (ae_restrict_mem measurableSet_Ioo)).exists
    simp [H, Set.indicator_of_mem (show t ∈ Ici (1 : ℝ) from ht_mem.1.le)] at ht_eq
  have hlim := (sSup_ae_zero_eq_neg_limsup_log_laplace_muntz hmeas hbdd hne hlam0 one_pos hsep
    hdiv).symm
  rw [hsSup] at hlim
  exact ⟨hmeas, hbdd, hne, hlam0, hsep, hdiv, hsSup, by simpa using hlim⟩

/-- Sharpness counterexample showing that the Müntz divergence hypothesis
`¬ Summable (fun n ↦ 1 / lam n)` cannot be dropped: along `lam n = 2 ^ n` (which satisfies
`0 < lam 0`, `lam n + 1 ≤ lam (n + 1)`, and `Summable (fun n ↦ 1 / lam n)`), there exists a
bounded measurable function `H : ℝ → ℝ` whose unilateral Laplace transform vanishes identically at
every `lam n`, yet `H` is not almost everywhere zero on `(0, 1)`. -/
theorem exists_laplace_zero_muntz_counterexample :
    let lam : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    0 < lam 0 ∧ (∀ n, lam n + 1 ≤ lam (n + 1)) ∧ (Summable fun n ↦ 1 / lam n) ∧
    ∃ H : ℝ → ℝ, ∃ M : ℝ,
      AEStronglyMeasurable H (volume.restrict (Ici 0)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M) ∧
      (∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-lam n * t) * H t = 0) ∧
      ¬ H =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
  intro lam
  have hlam0 : 0 < lam 0 := by simp [lam]
  have hsep : ∀ n, lam n + 1 ≤ lam (n + 1) := fun n ↦ by
    dsimp only [lam]; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  have hsum : Summable fun n ↦ 1 / lam n := by
    simpa [lam, one_div, inv_pow] using summable_geometric_two
  let θ (t : ℝ) : ℝ := 2 * Real.pi * Real.log t / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ_shift : ∀ (n : ℕ) (u : ℝ), 0 < u →
      θ (((2 : ℝ) ^ n)⁻¹ * u) = θ u + ((-(n : ℤ)) : ℤ) * (2 * Real.pi) := fun n u hu ↦ by
    dsimp only [θ]
    rw [Real.log_mul (inv_ne_zero (pow_ne_zero n two_ne_zero)) hu.ne', Real.log_inv, Real.log_pow]
    push_cast; field_simp [hlog2.ne']; ring
  have hs_meas : AEStronglyMeasurable (fun t ↦ Real.sin (θ t)) (volume.restrict (Ici 0)) :=
    (Real.continuous_sin.measurable.comp
      ((measurable_const.mul Real.measurable_log).div_const _)).aestronglyMeasurable
  have hc_meas : AEStronglyMeasurable (fun t ↦ Real.cos (θ t)) (volume.restrict (Ici 0)) :=
    (Real.continuous_cos.measurable.comp
      ((measurable_const.mul Real.measurable_log).div_const _)).aestronglyMeasurable
  have hs_int : IntegrableOn (fun u ↦ Real.exp (-u) * Real.sin (θ u)) (Ioi 0) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi hs_meas
      (.of_forall fun t ↦ Real.abs_sin_le_one (θ t)) one_pos
  have hc_int : IntegrableOn (fun u ↦ Real.exp (-u) * Real.cos (θ u)) (Ioi 0) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi hc_meas
      (.of_forall fun t ↦ Real.abs_cos_le_one (θ t)) one_pos
  let Is := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.sin (θ u)
  let Ic := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.cos (θ u)
  have hbuild : ∀ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) → a * Is + b * Ic = 0 →
      ∃ H : ℝ → ℝ, ∃ M : ℝ, AEStronglyMeasurable H (volume.restrict (Ici 0)) ∧
        (∀ᵐ t ∂volume.restrict (Ici 0), |H t| ≤ M) ∧
        (∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-lam n * t) * H t = 0) ∧
        ¬ H =ᵐ[volume.restrict (Ioo 0 1)] 0 := fun a b hab horth ↦ by
    let H (t : ℝ) : ℝ := a * Real.sin (θ t) + b * Real.cos (θ t)
    refine ⟨H, |a| + |b|, (hs_meas.const_mul a).add (hc_meas.const_mul b), .of_forall fun t ↦
      (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))),
      fun n ↦ ?_, fun h0 ↦ ?_⟩
    · have h2n : 0 < (2 : ℝ) ^ n := by positivity
      have hcomp := integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ Real.exp (-u) * H (((2 : ℝ) ^ n)⁻¹ * u)) 0 h2n
      rw [mul_zero, smul_eq_mul] at hcomp
      have hper : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * H (((2 : ℝ) ^ n)⁻¹ * u) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) * H u :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          dsimp only [H]
          rw [hθ_shift n u hu, Real.sin_add_int_mul_two_pi (θ u) (-(n : ℤ)),
            Real.cos_add_int_mul_two_pi (θ u) (-(n : ℤ))]
      rw [show (fun t : ℝ ↦ Real.exp (-lam n * t) * H t) =
            fun t ↦ Real.exp (-((2 : ℝ) ^ n * t)) * H (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * t)) by
            ext t; simp only [lam, inv_mul_cancel_left₀ h2n.ne']; ring_nf, hcomp, hper,
        show (fun u : ℝ ↦ Real.exp (-u) * H u) =
            fun u ↦ a * (Real.exp (-u) * Real.sin (θ u)) + b * (Real.exp (-u) * Real.cos (θ u)) by
            ext u; dsimp only [H]; ring,
        integral_add (hs_int.const_mul a) (hc_int.const_mul b),
        integral_const_mul, integral_const_mul, horth, mul_zero]
    · have hcont : ContinuousOn H (Ioo 0 1) := by
        have hθc : ContinuousOn θ (Ioo 0 1) :=
          (continuousOn_const.mul (Real.continuousOn_log.mono fun t (ht : t ∈ Ioo 0 1) ↦
            ht.1.ne')).div_const _
        exact (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθc)).add
          (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθc))
      have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, H t = 0 := fun t ht ↦ by_contra fun hne ↦ by
        have hpos_m :=
          (hcont.isOpen_inter_preimage isOpen_Ioo isOpen_ne).measure_pos volume ⟨t, ht, hne⟩
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at h0
        exact hpos_m.ne' (measure_mono_null
          (show Ioo (0 : ℝ) 1 ∩ H ⁻¹' {y | y ≠ 0} ⊆ {u | ¬(u ∈ Ioo (0 : ℝ) 1 → H u = 0)} from
            fun u ⟨hu1, hu2⟩ h ↦ hu2 (h hu1)) h0)
      have hθ1 : θ (2⁻¹) = -(2 * Real.pi) := by
        dsimp only [θ]; rw [Real.log_inv]; field_simp [hlog2.ne']
      have hb0 : b = 0 := by
        have h1 := hpt (2⁻¹) ⟨by norm_num, by norm_num⟩
        dsimp only [H] at h1
        rw [hθ1, Real.sin_neg, Real.sin_two_pi, neg_zero, mul_zero, zero_add,
          Real.cos_neg, Real.cos_two_pi, mul_one] at h1
        exact h1
      have hθ2 : θ (Real.exp (-(3 / 4 : ℝ) * Real.log 2)) = -(3 * Real.pi / 2) := by
        dsimp only [θ]; rw [Real.log_exp]; field_simp [hlog2.ne']; ring
      have ha0 : a = 0 := by
        have h2 := hpt _ ⟨Real.exp_pos _,
          Real.exp_lt_one_iff.mpr (by nlinarith : -(3 / 4 : ℝ) * Real.log 2 < 0)⟩
        dsimp only [H] at h2; rw [hθ2, hb0, zero_mul, add_zero, Real.sin_neg,
          show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_two] at h2; linarith
      rcases hab with h | h <;> contradiction
  refine ⟨hlam0, hsep, hsum, ?_⟩
  by_cases h0 : Is = 0 ∧ Ic = 0
  · exact hbuild 1 0 (Or.inl one_ne_zero) (by simp [h0.1, h0.2])
  · exact hbuild Ic (-Is) ((not_and_or.mp h0).symm.imp id neg_ne_zero.mpr) (by ring)

end Witnesses

end MeasureTheory

end
