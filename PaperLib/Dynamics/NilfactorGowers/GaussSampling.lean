module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussKernel
public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.SmoothBump
public import PaperLib.Dynamics.NilfactorGowers.VariationOscillation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Dynamics.NilfactorGowers.PrimePowerError
import PaperLib.Dynamics.NilfactorGowers.ResidueDecoupling
import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Discrete-to-Continuous Anisotropic Gaussian Sampling

This module bridges $Q^{-1}$-periodized anisotropic Gaussian discrete Fourier multipliers on
$\mathbb{Z}^d$ (at scales $k \ge K_0$) to the continuous anisotropic Gaussian averaging operator
`anisoGaussAvg d k` on $\mathbb{R}^d$, transferring both truncated oscillation and jump-counting
$L^p$ bounds with constants independent of $Q$, $K_0$, and the cutoff radius $r$.
-/

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.ContinuousPolyVar
open MeasureTheory.VariationalTransfer MeasureTheory.PrimeReduction
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.GaussSampling

@[expose] public section

/-- Truncated $Q^{-1}$-periodized discrete anisotropic Gaussian multiplier operator. -/
noncomputable def periodicGaussDiscAvg (d Q : ℕ) (r : ℝ) (k : ℕ)
    (f : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  discMult (periodize Q (fun ξ ↦ anisoGaussMult d k ξ * smoothBump d r ξ)) f n

/-- Raw residue-class discrete sampled Gaussian convolution on $\mathbb{Z}^d$. -/
noncomputable def rawGaussDiscAvg (d Q k : ℕ) (h : (Fin d → ℤ) → ℂ) (b : Fin d → ℤ) : ℂ :=
  ∑' a : Fin d → ℤ,
    ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ)) : ℂ) * h a

/-- Piecewise-constant lift of a function on $\mathbb{Z}^d$ to $\mathbb{R}^d$ on $Q$-cubes. -/
noncomputable def stepLift (d Q : ℕ) (h : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  h (fun i ↦ ⌊x i / (Q : ℝ)⌋)

@[simp]
theorem periodicGaussDiscAvg_zero (d Q : ℕ) (r : ℝ) (k : ℕ) (n : Fin d → ℤ) :
    periodicGaussDiscAvg d Q r k 0 n = 0 := by
  rw [periodicGaussDiscAvg, discMult_zero_right]

@[simp]
theorem rawGaussDiscAvg_zero (d Q k : ℕ) (b : Fin d → ℤ) :
    rawGaussDiscAvg d Q k 0 b = 0 := by
  simp [rawGaussDiscAvg]

@[simp]
theorem stepLift_zero (d Q : ℕ) (x : Fin d → ℝ) : stepLift d Q 0 x = 0 := rfl

end

/-! ### 1. Discrete Periodic Gaussian Kernel Formulas and Step A -/

private lemma eLpNorm_tsum_count_le {α ι : Type*} [Countable α] [Countable ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (f : ι → α → ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑' k : ι, f k x) p Measure.count ≤
      ∑' k : ι, eLpNorm (f k) p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [eNorm_eq_self, ← lintegral_count (f := fun k ↦ f k _)]
  refine (TauCeti.lintegral_Lp_lintegral_le (μ := (Measure.count : Measure α))
    (ν := (Measure.count : Measure ι)) (f := fun x k ↦ f k x)
    (measurable_of_countable _).aemeasurable hpr1).trans_eq ?_
  rw [lintegral_count]
  exact tsum_congr fun k ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable]; simp only [eNorm_eq_self]

private lemma eLpNorm_discConv_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (K : (Fin d → ℤ) → ℂ) (h : (Fin d → ℤ) → ℂ) (hh : (Function.support h).Finite) :
    eLpNorm (fun b ↦ ∑' a : Fin d → ℤ, K (b - a) * h a) p Measure.count ≤
      (∑' v : Fin d → ℤ, ‖K v‖ₑ) * eLpNorm h p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hptw : ∀ b : Fin d → ℤ,
      ‖∑' a : Fin d → ℤ, K (b - a) * h a‖ₑ ≤ ∑' v : Fin d → ℤ, ‖K v‖ₑ * ‖h (b - v)‖ₑ := fun b ↦ by
    rw [← (Equiv.subLeft b).tsum_eq]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have hfin : (Function.support fun v : Fin d → ℤ ↦ K v * h (b - v)).Finite :=
      (hh.preimage (Equiv.subLeft b).injective.injOn).subset fun v hv ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv; exact hv.2
    rw [tsum_eq_sum (s := hfin.toFinset) fun v hv ↦
      Function.notMem_support.mp (mt hfin.mem_toFinset.mpr hv)]
    refine (eNorm_sum_le _ _).trans ?_
    simp_rw [eNorm_mul]; exact sum_le_tsum _
  calc
    eLpNorm (fun b ↦ ∑' a : Fin d → ℤ, K (b - a) * h a) p Measure.count
      ≤ eLpNorm (fun b ↦ ∑' v : Fin d → ℤ, ‖K v‖ₑ * ‖h (b - v)‖ₑ) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun b ↦ by
          simpa only [eNorm_eq_self] using hptw b
    _ ≤ ∑' v : Fin d → ℤ, eLpNorm (fun b ↦ ‖K v‖ₑ * ‖h (b - v)‖ₑ) p Measure.count :=
        eLpNorm_tsum_count_le hp hpt _
    _ = ∑' v : Fin d → ℤ, ‖K v‖ₑ * eLpNorm h p Measure.count := tsum_congr fun v ↦ by
        rw [eLpNorm_const_mul_count hp0 hpt]
        congr 1
        rw [eLpNorm_eNorm _ (measurable_of_countable _).aestronglyMeasurable]
        simpa only [sub_eq_add_neg] using eLpNorm_shift_count (-v) hp0 hpt h
    _ = (∑' v : Fin d → ℤ, ‖K v‖ₑ) * eLpNorm h p Measure.count := ENNReal.tsum_mul_right

private lemma anisoGaussMult_eval (d k : ℕ) (ξ : Fin d → ℝ) :
    anisoGaussMult d k ξ =
      (Real.exp (-Real.pi * ∑ j : Fin d, ((2 : ℝ) ^ (k * (j.1 + 1)) * ξ j) ^ 2) : ℂ) := rfl

private lemma periodicGaussDiscAvg_residue_eq_conv {d Q k : ℕ} {r : ℝ}
    (hQ : 0 < Q) (hr : 0 < r) (hrQ : r ≤ 1 / (4 * (Q : ℝ)))
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (r₀ : Fin d → Fin Q) (b : Fin d → ℤ) :
    periodicGaussDiscAvg d Q r k f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) =
      ∑' a : Fin d → ℤ, truncKer d Q k r (b - a) * f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ)) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let m : (Fin d → ℝ) → ℂ := fun ξ ↦ anisoGaussMult d k ξ * smoothBump d r ξ
  have hm_cont : Continuous m :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_smoothBump d r)
  have hm_bd : ∃ C : ℝ, ∀ ξ, ‖m ξ‖ ≤ C := ⟨1, fun ξ ↦ by
    rw [norm_mul]
    have h1 : ‖anisoGaussMult d k ξ‖ ≤ 1 := by
      rw [anisoGaussMult_eval, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (norm_smoothBump_le_one d r ξ)⟩
  have hm_supp : ∀ ξ, (∃ i : Fin d, 1 / (2 * (Q : ℝ)) ≤ |ξ i|) → m ξ = 0 := fun ξ ⟨i, hi⟩ ↦ by
    have h2r : 2 * r ≤ |ξ i| := (calc
      2 * r ≤ 2 * (1 / (4 * (Q : ℝ))) := mul_le_mul_of_nonneg_left hrQ zero_le_two
      _ = 1 / (2 * (Q : ℝ)) := by field_simp [hQpos.ne']; ring).trans hi
    simp [m, smoothBump_eq_zero hr ⟨i, h2r⟩]
  rw [periodicGaussDiscAvg,
    discMult_periodize_residue_open hQ hm_cont.aestronglyMeasurable hm_bd hm_supp hf r₀ b]
  let h : (Fin d → ℤ) → ℂ := fun a ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))
  have hh_fin : (Function.support h).Finite := hf.preimage fun a₁ _ a₂ _ heq ↦ by
    ext i; have hi : (Q : ℤ) * a₁ i + (r₀ i : ℤ) = (Q : ℤ) * a₂ i + (r₀ i : ℤ) := congrFun heq i
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hQ.ne') (by linarith)
  have hdiscF : ∀ ζ : Fin d → ℝ,
      discFourier (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))) ζ =
      ∑ a ∈ hh_fin.toFinset, h a *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ)) := fun ζ ↦
    discFourier_eq_sum (fun _ ha ↦ hh_fin.mem_toFinset.mpr ha) ζ
  have hdist : ∀ ζ : Fin d → ℝ,
      m (fun i ↦ ζ i / (Q : ℝ)) *
        discFourier (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))) ζ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) =
      ∑ a ∈ hh_fin.toFinset, m (fun i ↦ ζ i / (Q : ℝ)) *
        (h a * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) := fun ζ ↦ by
    rw [hdiscF ζ, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hdist]
  have hint_m : Integrable (fun ζ : Fin d → ℝ ↦ m (fun i ↦ ζ i / (Q : ℝ))) volume := by
    have h1d : ∀ i : Fin d, Integrable (fun t : ℝ ↦
        Real.exp (-Real.pi * ((2 : ℝ) ^ (k * (i.1 + 1)) / (Q : ℝ) * t) ^ 2)) volume := fun i ↦ by
      let c : ℝ := (Q : ℝ) / (2 : ℝ) ^ (k * (i.1 + 1))
      have hc : 0 < c := by positivity
      refine ((integrable_gauss1D c hc).const_mul c).congr (ae_of_all _ fun t ↦ ?_)
      simp only [mul_inv_cancel_left₀ hc.ne']; congr 2; dsimp only [c]; field_simp [hQpos.ne']
    have hprod : Integrable (fun ζ : Fin d → ℝ ↦
        ∏ i : Fin d, Real.exp (-Real.pi * ((2 : ℝ) ^ (k * (i.1 + 1)) / (Q : ℝ) * ζ i) ^ 2))
        volume := by rw [volume_pi]; exact MeasureTheory.Integrable.fintype_prod h1d
    refine hprod.mono' (hm_cont.comp (continuous_pi fun i ↦
        (continuous_apply i).div_const _)).aestronglyMeasurable (ae_of_all _ fun ζ ↦ ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_smoothBump_le_one d r _)).trans_eq ?_
    rw [anisoGaussMult_eval, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  rw [integral_finsetSum _ fun a _ ↦ (hint_m.norm.const_mul ‖h a‖).mono' (by
      exact (((hm_cont.comp (continuous_pi fun i ↦ (continuous_apply i).div_const _)).mul
        (continuous_const.mul (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun ζ ↦ by
        have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ))‖ = 1 := by
          rw [show -2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ) =
            2 * Real.pi * Complex.I * ((-∑ i : Fin d, (a i : ℝ) * ζ i : ℝ) : ℂ) by push_cast; ring,
            norm_cexp_two_pi_I]
        have h2 : ‖Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ))‖ = 1 := by
          rw [show ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ) =
            ((∑ i : Fin d, (b i : ℝ) * ζ i : ℝ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I]
        simp only [norm_mul, h1, h2, mul_one]; rw [mul_comm])]
  rw [tsum_eq_sum (s := hh_fin.toFinset) fun a ha ↦ by
    change _ * h a = 0
    rw [Function.notMem_support.mp (mt hh_fin.mem_toFinset.mpr ha), mul_zero]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpull : (fun ζ : Fin d → ℝ ↦ m (fun i ↦ ζ i / (Q : ℝ)) *
      (h a * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ))) =
      fun ζ ↦ (m (fun i ↦ ζ i / (Q : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((b - a) i : ℂ) * (ζ i : ℂ))) *
        h a := by
    ext ζ
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (a i : ℂ) * (ζ i : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (b i : ℂ) * (ζ i : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((b - a) i : ℂ) * (ζ i : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [← hexp]; ring
  rw [hpull, integral_mul_const]; congr 1
  let lam : ℝ := 4 * (Q : ℝ) * r
  have hlam : 0 < lam := by positivity
  let s : Fin d → ℝ := fun i ↦ (2 : ℝ) ^ (k * (i.1 + 1)) / (Q : ℝ)
  have hfact_m : ∀ ζ : Fin d → ℝ,
      m (fun i ↦ ζ i / (Q : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((b - a) i : ℂ) * (ζ i : ℂ)) =
      ∏ i : Fin d, (Real.exp (-Real.pi * (s i * ζ i) ^ 2) : ℂ) * smoothBump1D (ζ i / lam) *
        Complex.exp (2 * Real.pi * Complex.I * ((b - a) i : ℂ) * (ζ i : ℂ)) := fun ζ ↦ by
    dsimp only [m, s, lam]
    rw [anisoGaussMult_eval, smoothBump_def, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod,
      Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; · congr 1; · congr 2; ring
               · congr 1; field_simp [hQpos.ne']
    · congr 1; ring
  have hfact_ker : ∀ w : Fin d → ℝ,
      (∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * w i)) *
        ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (((b - a) i : ℝ) - w i)) : ℂ) =
      ∏ i : Fin d, ((lam : ℂ) * smoothKernel1D (lam * w i)) *
        (g1D (s i) (((b - a) i : ℝ) - w i) : ℂ) := fun w ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul,
      anisoGaussKernel_scaled_eq_prod hQ (fun i ↦ ((b - a) i : ℝ) - w i), Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
  rw [truncKer_def]
  simp_rw [hfact_m]
  have hker_eq : (∫ w : Fin d → ℝ,
        (∏ i : Fin d, ((4 * (Q : ℝ) * r : ℝ) : ℂ) * smoothKernel1D (4 * (Q : ℝ) * r * w i)) *
          ((Q : ℝ) ^ d *
            anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (((b - a) i : ℝ) - w i)) : ℂ)) =
      ∫ w : Fin d → ℝ, ∏ i : Fin d,
        ((lam : ℂ) * smoothKernel1D (lam * w i)) * (g1D (s i) (((b - a) i : ℝ) - w i) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun w ↦ hfact_ker w)
  rw [hker_eq]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
        (Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ) * smoothBump1D (t / lam) *
          Complex.exp (2 * Real.pi * Complex.I * ((b - a) i : ℂ) * (t : ℂ))),
    MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (i : Fin d) (w : ℝ) ↦
      ((lam : ℂ) * smoothKernel1D (lam * w)) * (g1D (s i) (((b - a) i : ℝ) - w) : ℂ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs_pos : 0 < s i := by positivity
  have hint_g : Integrable (fun t : ℝ ↦ (Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ)) volume := by
    have h0 := (integrable_gauss1D (s i)⁻¹ (inv_pos.mpr hs_pos)).const_mul (s i)⁻¹
    exact (h0.congr (ae_of_all _ fun t ↦ by
      simp only [inv_inv, div_inv_eq_mul, inv_mul_cancel_left₀ hs_pos.ne']; congr 2; ring)).ofReal
  have hint_k : Integrable (fun w : ℝ ↦ (lam : ℂ) * smoothKernel1D (lam * w)) volume :=
    (integrable_smoothKernel1D.comp_mul_left' hlam.ne').const_mul _
  have hprod_1d : Integrable (Function.uncurry fun (w t : ℝ) ↦
      ((lam : ℂ) * smoothKernel1D (lam * w)) * (Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((((b - a) i : ℝ) - w : ℝ) : ℂ) * (t : ℂ)))
      (volume.prod volume) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ ((lam : ℂ) * smoothKernel1D (lam * p.1)) *
        (Real.exp (-Real.pi * (s i * p.2) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((b - a) i : ℝ) - p.1 : ℝ) : ℂ) * (p.2 : ℂ)) :=
      ((continuous_const.mul (continuous_smoothKernel1D.comp
        (continuous_const.mul continuous_fst))).mul (by fun_prop)).mul (by fun_prop)
    refine (hint_k.norm.mul_prod hint_g.norm).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul,
      show 2 * Real.pi * Complex.I * ((((b - a) i : ℝ) - p.1 : ℝ) : ℂ) * (p.2 : ℂ) =
        2 * Real.pi * Complex.I * (((((b - a) i : ℝ) - p.1) * p.2 : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_two_pi_I, mul_one]
  have hsw := MeasureTheory.integral_integral_swap hprod_1d
  have hL1 : ∫ t : ℝ, (Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ) * smoothBump1D (t / lam) *
      Complex.exp (2 * Real.pi * Complex.I * ((b - a) i : ℂ) * (t : ℂ)) =
      ∫ t : ℝ, ∫ w : ℝ, ((lam : ℂ) * smoothKernel1D (lam * w)) *
        (Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((((b - a) i : ℝ) - w : ℝ) : ℂ) * (t : ℂ)) :=
    integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only
      rw [← fourier_scaled_smoothKernel1D hlam t, ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (t : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((b - a) i : ℂ) * (t : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((((b - a) i : ℝ) - w : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring)
  have hR1 : ∫ w : ℝ, ∫ t : ℝ, ((lam : ℂ) * smoothKernel1D (lam * w)) *
        (Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((((b - a) i : ℝ) - w : ℝ) : ℂ) * (t : ℂ)) =
      ∫ w : ℝ, ((lam : ℂ) * smoothKernel1D (lam * w)) *
        (g1D (s i) (((b - a) i : ℝ) - w) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only
      have hre : (fun t : ℝ ↦ ((lam : ℂ) * smoothKernel1D (lam * w)) *
            (Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((((b - a) i : ℝ) - w : ℝ) : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ ((lam : ℂ) * smoothKernel1D (lam * w)) *
            ((Real.exp (-Real.pi * (s i * t) ^ 2) : ℂ) *
              Complex.exp
                (2 * Real.pi * Complex.I * ((((b - a) i : ℝ) - w : ℝ) : ℂ) * (t : ℂ))) :=
        funext fun t ↦ mul_assoc _ _ _
      rw [hre, integral_const_mul, fourier_gauss1D hs_pos])
  rw [hL1, ← hsw, hR1]

/-! ### 2. Piecewise-Constant Lift `stepLift`, Tiling, and Step B -/

private def Qbox (d Q : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) (Q : ℝ)

private def Qcell (d Q : ℕ) (b : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i : Fin d ↦ Set.Ico ((Q : ℝ) * (b i : ℝ)) ((Q : ℝ) * ((b i : ℝ) + 1))

private lemma volume_Qbox (d Q : ℕ) : volume (Qbox d Q) = (Q : ℝ≥0∞) ^ d := by
  rw [Qbox, volume_pi, Measure.pi_pi]; simp [Real.volume_Ico]

private lemma measurableSet_Qbox (d Q : ℕ) : MeasurableSet (Qbox d Q) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma measurableSet_Qcell (d Q : ℕ) (b : Fin d → ℤ) : MeasurableSet (Qcell d Q b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma pairwise_disjoint_Qcell {d Q : ℕ} (hQ : 0 < Q) :
    Pairwise fun b₁ b₂ : Fin d → ℤ ↦ Disjoint (Qcell d Q b₁) (Qcell d Q b₂) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  intro b₁ b₂ hne
  rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
  have h1 := hx₁ i (Set.mem_univ i); have h2 := hx₂ i (Set.mem_univ i)
  dsimp only [Set.mem_Ico] at h1 h2
  have ha : b₁ i ≤ ⌊x i / (Q : ℝ)⌋ :=
    Int.le_floor.mpr ((le_div_iff₀ hQpos).mpr (by linarith [h1.1]))
  have hb : ⌊x i / (Q : ℝ)⌋ < b₁ i + 1 :=
    Int.floor_lt.mpr (by rw [div_lt_iff₀ hQpos]; push_cast; linarith [h1.2])
  have hc : b₂ i ≤ ⌊x i / (Q : ℝ)⌋ :=
    Int.le_floor.mpr ((le_div_iff₀ hQpos).mpr (by linarith [h2.1]))
  have hd : ⌊x i / (Q : ℝ)⌋ < b₂ i + 1 :=
    Int.floor_lt.mpr (by rw [div_lt_iff₀ hQpos]; push_cast; linarith [h2.2])
  omega

private lemma mem_Qcell_floor {d Q : ℕ} (hQ : 0 < Q) (x : Fin d → ℝ) :
    x ∈ Qcell d Q (fun i ↦ ⌊x i / (Q : ℝ)⌋) := fun i _ ↦ by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  constructor
  · have := Int.floor_le (x i / (Q : ℝ)); rw [le_div_iff₀ hQpos] at this; linarith
  · have := Int.lt_floor_add_one (x i / (Q : ℝ)); rw [div_lt_iff₀ hQpos] at this; linarith

private lemma mem_Qcell_add_iff {d Q : ℕ} (b : Fin d → ℤ) (y : Fin d → ℝ) :
    ((fun i ↦ (Q : ℝ) * (b i : ℝ)) + y) ∈ Qcell d Q b ↔ y ∈ Qbox d Q := by
  simp only [Qcell, Qbox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, Pi.add_apply]
  exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma lintegral_eq_tsum_setLIntegral_Qbox {d Q : ℕ} (hQ : 0 < Q)
    (F : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x : Fin d → ℝ, F x =
      ∑' b : Fin d → ℤ, ∫⁻ y in Qbox d Q, F (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) := by
  have hunion : (⋃ b : Fin d → ℤ, Qcell d Q b) = Set.univ := by
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ Set.mem_iUnion.mpr ⟨_, mem_Qcell_floor hQ x⟩⟩
  rw [← setLIntegral_univ, ← hunion,
    lintegral_iUnion (measurableSet_Qcell d Q) (pairwise_disjoint_Qcell hQ)]
  refine tsum_congr fun b ↦ ?_
  rw [← lintegral_indicator (measurableSet_Qcell d Q b),
    ← lintegral_add_left_eq_self _ (fun i ↦ (Q : ℝ) * (b i : ℝ)),
    ← lintegral_indicator (measurableSet_Qbox d Q)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Qbox d Q
  · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem ((mem_Qcell_add_iff b y).mpr hy)]; rfl
  · simp only [Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (mt (mem_Qcell_add_iff b y).mp hy)]

private lemma stepLift_Qbox {d Q : ℕ} (hQ : 0 < Q) (h : (Fin d → ℤ) → ℂ) (b : Fin d → ℤ)
    {y : Fin d → ℝ} (hy : y ∈ Qbox d Q) :
    stepLift d Q h (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) = h b := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  dsimp only [stepLift]; congr 1; ext i
  have hyi := hy i (Set.mem_univ i)
  rw [Int.floor_eq_iff, le_div_iff₀ hQpos, div_lt_iff₀ hQpos]
  constructor <;> linarith [hyi.1, hyi.2]

private lemma measurable_stepLift {d Q : ℕ} (h : (Fin d → ℤ) → ℂ) : Measurable (stepLift d Q h) :=
  (measurable_of_countable h).comp
    (Measurable.of_eval fun i ↦ Int.measurable_floor.comp ((measurable_pi_apply i).div_const _))

private lemma eLpNorm_stepLift {d Q : ℕ} (hQ : 0 < Q) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (h : (Fin d → ℤ) → ℂ) :
    eLpNorm (stepLift d Q h) p volume =
      ((Q : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * eLpNorm h p Measure.count := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (measurable_stepLift h).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (measurable_of_countable h).aestronglyMeasurable,
    lintegral_eq_tsum_setLIntegral_Qbox hQ (fun x ↦ ‖stepLift d Q h x‖ₑ ^ p.toReal)]
  simp_rw [show ∀ b : Fin d → ℤ,
      ∫⁻ y in Qbox d Q, ‖stepLift d Q h (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i)‖ₑ ^ p.toReal =
        (Q : ℝ≥0∞) ^ d * ‖h b‖ₑ ^ p.toReal from fun b ↦ by
    rw [setLIntegral_congr_fun (measurableSet_Qbox d Q) fun y hy ↦ by rw [stepLift_Qbox hQ h b hy],
      setLIntegral_const, volume_Qbox, mul_comm]]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), lintegral_count]

private lemma memLp_stepLift {d Q : ℕ} (hQ : 0 < Q) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {h : (Fin d → ℤ) → ℂ} (hh : (Function.support h).Finite) : MemLp (stepLift d Q h) p volume := by
  rw [memLp_iff, eLpNorm_stepLift hQ hp0 hpt h]
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have h1 : ((Q : ℝ≥0∞) ^ d) ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top Q))
  have h2 : eLpNorm h p Measure.count ≠ ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (measurable_of_countable h).aestronglyMeasurable, lintegral_count]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    rw [tsum_eq_sum (s := hh.toFinset) fun a ha ↦ by
      rw [Function.notMem_support.mp (mt hh.mem_toFinset.mpr ha), eNorm_zero,
        ENNReal.zero_rpow_of_pos hpr]]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg hpr.le eNorm_ne_top
  exact ENNReal.mul_lt_top h1.lt_top h2.lt_top

private lemma anisoGaussAvg_stepLift_eq {d Q k : ℕ} (hQ : 0 < Q)
    {h : (Fin d → ℤ) → ℂ} (hh : (Function.support h).Finite) (b : Fin d → ℤ) (y : Fin d → ℝ) :
    anisoGaussAvg d k (stepLift d Q h) (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) =
      ∑' a : Fin d → ℤ, (∫ u in Qbox d Q,
        (anisoGaussKernel d k
          (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ) + u i - y i) : ℂ)) * h a := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let x : Fin d → ℝ := fun i ↦ (Q : ℝ) * (b i : ℝ) + y i
  rw [anisoGaussAvg_def, ← integral_sub_right_eq_self (f := fun z : Fin d → ℝ ↦
    (anisoGaussKernel d k z : ℂ) * stepLift d Q h (x + z)) x]
  simp_rw [add_sub_cancel]
  have hsupp_in : ∀ z : Fin d → ℝ, z ∉ ⋃ a ∈ hh.toFinset, Qcell d Q a →
      (anisoGaussKernel d k (z - x) : ℂ) * stepLift d Q h z = 0 := fun z hz ↦ by
    have hnot : (fun i ↦ ⌊z i / (Q : ℝ)⌋) ∉ hh.toFinset := fun hmem ↦
      hz (Set.mem_biUnion hmem (mem_Qcell_floor hQ z))
    have hzero : h (fun i ↦ ⌊z i / (Q : ℝ)⌋) = 0 := by
      by_contra h0; exact hnot (hh.mem_toFinset.mpr h0)
    simp [stepLift, hzero]
  have hint_cell : ∀ a ∈ hh.toFinset, IntegrableOn (fun z : Fin d → ℝ ↦
      (anisoGaussKernel d k (z - x) : ℂ) * stepLift d Q h z) (Qcell d Q a) volume := fun a _ ↦ by
    have hker_int : Integrable (fun z : Fin d → ℝ ↦ (anisoGaussKernel d k (z - x) : ℂ)) volume :=
      (((integrable_anisoGaussKernelZ d k).comp_sub_right x).congr
        (ae_of_all _ fun z ↦ (anisoGaussKernel_eq_anisoGaussKernelZ d k _).symm)).ofReal
    refine (hker_int.mul_const (h a)).integrableOn.congr_fun
      (fun z hz ↦ ?_) (measurableSet_Qcell d Q a)
    have hfl : (fun i ↦ ⌊z i / (Q : ℝ)⌋) = a := by
      ext i; have hzi := hz i (Set.mem_univ i)
      rw [Int.floor_eq_iff, le_div_iff₀ hQpos, div_lt_iff₀ hQpos]
      constructor <;> linarith [hzi.1, hzi.2]
    simp [stepLift, hfl]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_in,
    integral_biUnion_finset hh.toFinset (fun a _ ↦ measurableSet_Qcell d Q a)
      (fun _ _ _ _ hne ↦ pairwise_disjoint_Qcell hQ hne) hint_cell,
    tsum_eq_sum (s := hh.toFinset) fun a ha ↦ by
      have : h a = 0 := by by_contra h0; exact ha (hh.mem_toFinset.mpr h0)
      simp [this]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← integral_indicator (measurableSet_Qcell d Q a),
    ← integral_add_left_eq_self _ (fun i ↦ (Q : ℝ) * (a i : ℝ)),
    ← integral_mul_const, ← integral_indicator (measurableSet_Qbox d Q)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Qbox d Q
  · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem ((mem_Qcell_add_iff a u).mpr hu)]
    rw [show stepLift d Q h ((fun i ↦ (Q : ℝ) * (a i : ℝ)) + u) = h a from stepLift_Qbox hQ h a hu]
    congr 1; congr 1; congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply, x, Int.cast_sub]; ring
  · simp only [Set.indicator_of_notMem hu,
      Set.indicator_of_notMem (mt (mem_Qcell_add_iff a u).mp hu)]

private lemma exists_eLpNorm_raw_sub_anisoGaussAvg_stepLift_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → ∀ (Q k : ℕ), 0 < Q → (Q : ℝ) ≤ (2 : ℝ) ^ k →
      ∀ {h : (Fin d → ℤ) → ℂ}, (Function.support h).Finite →
      ∀ {y : Fin d → ℝ}, y ∈ Qbox d Q →
      eLpNorm (fun b ↦ rawGaussDiscAvg d Q k h b -
          anisoGaussAvg d k (stepLift d Q h) (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i)) p Measure.count ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ((Q : ℝ) / (2 : ℝ) ^ k) * eLpNorm h p Measure.count := by
  let Cval : ℝ := (16 : ℝ) ^ d * (32 * Real.pi) * (d : ℝ)
  have hCval : 0 ≤ Cval := by positivity
  let Cnn : ℝ≥0 := ⟨Cval, hCval⟩
  have hCnn : (Cnn : ℝ≥0∞) = ENNReal.ofReal Cval := (ENNReal.ofReal_eq_coe_nnreal hCval).symm
  refine ⟨Cnn, fun {p} hp hpt Q k hQ hQk {h} hh {y} hy ↦ ?_⟩
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let Kerr : (Fin d → ℤ) → ℂ := fun v ↦
    ∫ u in Qbox d Q,
      ((anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ)) -
        anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ) + y i - u i) : ℝ) : ℂ)
  have hdiff : ∀ b : Fin d → ℤ,
      rawGaussDiscAvg d Q k h b -
        anisoGaussAvg d k (stepLift d Q h) (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) =
      ∑' a : Fin d → ℤ, Kerr (b - a) * h a := fun b ↦ by
    have hzero : ∀ a ∉ hh.toFinset, h a = 0 := fun a ha ↦
      Function.notMem_support.mp (mt hh.mem_toFinset.mpr ha)
    rw [rawGaussDiscAvg, anisoGaussAvg_stepLift_eq hQ hh b y,
      tsum_eq_sum (s := hh.toFinset) (fun a ha ↦ by rw [hzero a ha, mul_zero]),
      tsum_eq_sum (s := hh.toFinset) (fun a ha ↦ by rw [hzero a ha, mul_zero]),
      tsum_eq_sum (s := hh.toFinset) (fun a ha ↦ by rw [hzero a ha, mul_zero]),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← sub_mul]; congr 1
    have hconst : ((Q : ℝ) ^ d *
          anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ)) : ℂ) =
        ∫ _u in Qbox d Q, (anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ)) : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, Measure.real, volume_Qbox, ENNReal.toReal_pow,
        ENNReal.toReal_natCast, Complex.ofReal_pow]
    have hint1 : IntegrableOn (fun _u : Fin d → ℝ ↦
        (anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ)) : ℂ)) (Qbox d Q) volume :=
      integrableOn_const (by rw [volume_Qbox]; exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top Q))
    have hint2 : IntegrableOn (fun u : Fin d → ℝ ↦
        (anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ) + u i - y i) : ℂ))
        (Qbox d Q) volume :=
      ((Complex.continuous_ofReal.comp ((continuous_anisoGaussKernel d k).comp
        (by fun_prop))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (show Qbox d Q ⊆ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) (Q : ℝ) from
          Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
    rw [hconst, ← integral_sub hint1 hint2]
    refine setIntegral_congr_fun (measurableSet_Qbox d Q) fun u _ ↦ ?_
    have hev1 : anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ)) =
        anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((b - a) i : ℝ)) := by
      rw [← anisoGaussKernel_neg]; congr 1; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub]; ring
    have hev2 : anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ) + u i - y i) =
        anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((b - a) i : ℝ) + y i - u i) := by
      rw [← anisoGaussKernel_neg]; congr 1; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub]; ring
    rw [hev1, hev2, Complex.ofReal_sub]
  have hKerr_sum : ∑' v : Fin d → ℤ, ‖Kerr v‖ₑ ≤
      (Cnn : ℝ≥0∞) * ENNReal.ofReal ((Q : ℝ) / (2 : ℝ) ^ k) := by
    have hQd_pos : (0 : ℝ) < (Q : ℝ) ^ d := by positivity
    have hmeas_v : ∀ v : Fin d → ℤ, Measurable fun u : Fin d → ℝ ↦
        ENNReal.ofReal |(Q : ℝ) ^ d *
          anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - (u i - y i) / (Q : ℝ))) -
          (Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ))| := fun v ↦
      ENNReal.measurable_ofReal.comp ((continuous_const.mul
        ((continuous_anisoGaussKernel d k).comp (by fun_prop))).sub continuous_const).abs.measurable
    have hpt : ∀ v : Fin d → ℤ, ‖Kerr v‖ₑ ≤
        ENNReal.ofReal (((Q : ℝ) ^ d)⁻¹) * ∫⁻ u in Qbox d Q,
          ENNReal.ofReal |(Q : ℝ) ^ d *
            anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - (u i - y i) / (Q : ℝ))) -
            (Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ))| := fun v ↦ by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul _ (hmeas_v v)]
      refine setLIntegral_mono_ae ((hmeas_v v).const_mul _).aemeasurable (ae_of_all _ fun u _ ↦ ?_)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hQd_pos.le)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have harg : (fun i : Fin d ↦ (Q : ℝ) * ((v i : ℝ) - (u i - y i) / (Q : ℝ))) =
          fun i : Fin d ↦ (Q : ℝ) * (v i : ℝ) + y i - u i := by
        ext i; field_simp [hQpos.ne']; ring
      rw [harg, ← mul_sub, abs_mul, abs_of_pos hQd_pos, inv_mul_cancel_left₀ hQd_pos.ne',
        abs_sub_comm]
    calc
      ∑' v : Fin d → ℤ, ‖Kerr v‖ₑ
        ≤ ENNReal.ofReal (((Q : ℝ) ^ d)⁻¹) * ∫⁻ u in Qbox d Q,
            ∑' v : Fin d → ℤ, ENNReal.ofReal |(Q : ℝ) ^ d *
              anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - (u i - y i) / (Q : ℝ))) -
              (Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ))| :=
          (tsum_le_tsum hpt).trans_eq (by
            rw [ENNReal.tsum_mul_left]; congr 1
            exact (lintegral_tsum fun v ↦ (hmeas_v v).aemeasurable).symm)
      _ ≤ ENNReal.ofReal (((Q : ℝ) ^ d)⁻¹) * ∫⁻ _u in Qbox d Q,
            ENNReal.ofReal (Cval * ((Q : ℝ) / (2 : ℝ) ^ k)) := by
          refine mul_le_mul_of_nonneg_left
            (setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun u hu ↦ ?_)) bot_le
          refine (tsum_anisoGauss_shift_sub_le hQ hQk (fun i ↦ (u i - y i) / (Q : ℝ))).trans
            (ENNReal.ofReal_le_ofReal ?_)
          have hsum_le : ∑ j : Fin d, |(u j - y j) / (Q : ℝ)| ≤ (d : ℝ) :=
            (Finset.sum_le_sum fun j _ ↦ by
              have huj := hu j (Set.mem_univ j); have hyj := hy j (Set.mem_univ j)
              rw [abs_div, abs_of_pos hQpos, div_le_one hQpos, abs_le]
              constructor <;> linarith [huj.1, huj.2, hyj.1, hyj.2]).trans_eq (by simp)
          exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
            (by dsimp only [Cval]; ring)
      _ = (Cnn : ℝ≥0∞) * ENNReal.ofReal ((Q : ℝ) / (2 : ℝ) ^ k) := by
          rw [setLIntegral_const, volume_Qbox, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_pow hQpos.le, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ hQd_pos.ne', ENNReal.ofReal_one, mul_one, hCnn,
            ENNReal.ofReal_mul hCval]
  calc
    eLpNorm (fun b ↦ rawGaussDiscAvg d Q k h b -
        anisoGaussAvg d k (stepLift d Q h) (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i)) p Measure.count
      = eLpNorm (fun b ↦ ∑' a : Fin d → ℤ, Kerr (b - a) * h a) p Measure.count := by simp_rw [hdiff]
    _ ≤ (∑' v : Fin d → ℤ, ‖Kerr v‖ₑ) * eLpNorm h p Measure.count :=
        eLpNorm_discConv_le hp hpt _ _ hh
    _ ≤ (Cnn : ℝ≥0∞) * ENNReal.ofReal ((Q : ℝ) / (2 : ℝ) ^ k) *
          eLpNorm h p Measure.count := by gcongr

/-! ### 3. Variational Reduction and Main Discrete-to-Continuous Sampling Theorem -/

private lemma ennreal_rpow_half_add_le (u v : ℝ≥0∞) :
    (u + v) ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) + v ^ (1 / 2 : ℝ) := by
  have hsq : u + v ≤ (u ^ (1 / 2 : ℝ) + v ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, add_sq, ← ENNReal.rpow_two, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
    rw [add_assoc]; exact add_le_add_right le_add_self u
  exact (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)

private lemma exists_oscillation_ge_reduction (K₀ J : ℕ) (hJ : 1 ≤ J)
    {seq : Fin (J + 1) → ℕ} (hseq : StrictMono seq) :
    ∃ (J₁ J₂ : ℕ) (_ : 1 ≤ J₁) (_ : 1 ≤ J₂)
      (seq₁ : Fin (J₁ + 1) → ℕ) (seq₂ : Fin (J₂ + 1) → ℕ)
      (_ : StrictMono seq₁) (_ : StrictMono seq₂)
      (_ : ∀ i, K₀ ≤ seq₁ i) (_ : ∀ i, K₀ ≤ seq₂ i) (kStar : ℕ),
      ∀ a : ℕ → ℂ,
        oscillationOperator {k : ℕ | K₀ ≤ k} J seq a ≤
          oscillationOperator {k : ℕ | K₀ ≤ k} J₁ seq₁ a +
          oscillationOperator {k : ℕ | K₀ ≤ k} J₂ seq₂ a +
          ENNReal.ofReal ‖a K₀‖ + ENNReal.ofReal ‖a kStar‖ := by
  let triv : Fin 2 → ℕ := ![K₀, K₀ + 1]
  have htriv_m : StrictMono triv := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [triv] at h ⊢
  have htriv_ge : ∀ i, K₀ ≤ triv i := fun i ↦ by fin_cases i <;> simp [triv]
  by_cases hhi : seq ⟨J, Nat.lt_succ_self J⟩ ≤ K₀
  · refine ⟨1, 1, le_rfl, le_rfl, triv, triv, htriv_m, htriv_m, htriv_ge, htriv_ge, K₀, fun a ↦ ?_⟩
    have h0 : oscillationOperator {k : ℕ | K₀ ≤ k} J seq a = 0 := by
      rw [oscillationOperator_def]
      have hs0 : ∑ j : Fin J,
          ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | K₀ ≤ k}),
            ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hle : seq j.succ ≤ K₀ := (hseq.monotone (Fin.le_last j.succ)).trans hhi
          exact le_antisymm (iSup_le fun N ↦ iSup_le fun hN ↦ by
            have : K₀ ≤ N := hN.2.2; omega) bot_le
      rw [hs0, ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [h0]; exact bot_le
  · push Not at hhi
    by_cases hlo : K₀ ≤ seq 0
    · refine ⟨J, 1, hJ, le_rfl, seq, triv, hseq, htriv_m,
        fun i ↦ hlo.trans (hseq.monotone (Fin.zero_le i)), htriv_ge, K₀, fun _ ↦
        ((le_self_add.trans le_self_add).trans le_self_add)⟩
    · push Not at hlo
      let S : Finset (Fin (J + 1)) := Finset.univ.filter fun i ↦ K₀ ≤ seq i
      have hSne : S.Nonempty := ⟨⟨J, Nat.lt_succ_self J⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi.le⟩⟩
      let m : Fin (J + 1) := S.min' hSne
      have hm_ge : K₀ ≤ seq m := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hm_pos : 0 < m.1 := by
        by_contra h0
        have hm0 : m.1 = 0 := by omega
        rw [show m = 0 from Fin.ext (by simp [hm0])] at hm_ge; omega
      have hprev_lt : seq ⟨m.1 - 1, by omega⟩ < K₀ := by
        by_contra hge; push Not at hge
        have : m.1 ≤ m.1 - 1 := Finset.min'_le S ⟨m.1 - 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        omega
      let seq₁ : Fin 2 → ℕ := ![K₀, max (seq m) (K₀ + 1)]
      have hseq₁_m : StrictMono seq₁ := fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> simp [seq₁] at h ⊢
      have hseq₁_ge : ∀ i, K₀ ≤ seq₁ i := fun i ↦ by fin_cases i <;> simp [seq₁]
      let J₂ : ℕ := max (J - m.1) 1
      let seq₂ : Fin (J₂ + 1) → ℕ :=
        if hlt : m.1 < J then fun i ↦ seq ⟨m.1 + i.1, by omega⟩ else fun i ↦ K₀ + i.1
      have hseq₂_m : StrictMono seq₂ := by
        dsimp only [seq₂]; split_ifs with hlt
        · exact fun i₁ i₂ h ↦ hseq (by rw [Fin.lt_def]; dsimp only; exact Nat.add_lt_add_left h m.1)
        · exact fun i₁ i₂ h ↦ Nat.add_lt_add_left h K₀
      have hseq₂_ge : ∀ i, K₀ ≤ seq₂ i := fun i ↦ by
        dsimp only [seq₂]; split_ifs with hlt
        · exact hm_ge.trans (hseq.monotone (by rw [Fin.le_def]; dsimp only; omega))
        · exact Nat.le_add_right K₀ i.1
      let kStar : ℕ := seq ⟨m.1 - 1, by omega⟩
      refine ⟨1, J₂, le_rfl, le_max_right _ _, seq₁, seq₂, hseq₁_m, hseq₂_m, hseq₁_ge, hseq₂_ge,
        kStar, fun a ↦ ?_⟩
      let f : Fin J → ℝ≥0∞ := fun j ↦
        ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | K₀ ≤ k}),
          ENNReal.ofReal ‖a N - a (seq j.castSucc)‖ ^ (2 : ℝ)
      let j0 : Fin J := ⟨m.1 - 1, by omega⟩
      let tail : Finset (Fin J) := Finset.univ.filter fun j ↦ m.1 ≤ j.1
      have hsplit : ∑ j : Fin J, f j = f j0 + ∑ j ∈ tail, f j := by
        rw [← Finset.sum_subset (Finset.subset_univ (insert j0 tail)) fun j _ hj ↦ by
            have hjlt : j.1 < m.1 - 1 := by
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.ext_iff, tail, j0, not_or, not_le] at hj; omega
            have hjle : j.succ ≤ (⟨m.1 - 1, by omega⟩ : Fin (J + 1)) := by
              change j.1 + 1 ≤ m.1 - 1; omega
            have hle : seq j.succ ≤ K₀ := (hseq.monotone hjle).trans hprev_lt.le
            exact le_antisymm (iSup_le fun N ↦ iSup_le fun hN ↦ by
              have : K₀ ≤ N := hN.2.2; omega) bot_le,
          Finset.sum_insert (by
            simp only [tail, j0, Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
      have hbd1 : (f j0) ^ (1 / 2 : ℝ) ≤ oscillationOperator {k : ℕ | K₀ ≤ k} 1 seq₁ a +
          ENNReal.ofReal ‖a K₀‖ + ENNReal.ofReal ‖a kStar‖ := by
        have hf1 : f j0 ≤ (oscillationOperator {k : ℕ | K₀ ≤ k} 1 seq₁ a +
            (ENNReal.ofReal ‖a K₀‖ + ENNReal.ofReal ‖a kStar‖)) ^ (2 : ℝ) := by
          have h1 : seq j0.castSucc = kStar := rfl
          have h2 : seq j0.succ = seq m := by congr 1; exact Fin.ext (by simp [j0]; omega)
          simp only [f, h1, h2]
          refine iSup_le fun N ↦ iSup_le fun hN ↦ ENNReal.rpow_le_rpow ?_ zero_le_two
          have hNge : K₀ ≤ N := hN.2.2
          have htri : ‖a N - a kStar‖ ≤ ‖a N - a K₀‖ + (‖a K₀‖ + ‖a kStar‖) := by
            calc ‖a N - a kStar‖ = ‖(a N - a K₀) + (a K₀ - a kStar)‖ := by ring_nf
              _ ≤ ‖a N - a K₀‖ + ‖a K₀ - a kStar‖ := norm_add_le _ _
              _ ≤ ‖a N - a K₀‖ + (‖a K₀‖ + ‖a kStar‖) := by gcongr; exact norm_sub_le _ _
          have hleO : ENNReal.ofReal ‖a N - a K₀‖ ≤
              oscillationOperator {k : ℕ | K₀ ≤ k} 1 seq₁ a := by
            rw [oscillationOperator_def, Fin.sum_univ_one]
            have hcs : seq₁ (0 : Fin 1).castSucc = K₀ := rfl
            have hN1 : seq₁ (0 : Fin 1).castSucc ≤ N ∧ N < seq₁ (0 : Fin 1).succ ∧
                N ∈ {k : ℕ | K₀ ≤ k} :=
              ⟨hNge, lt_of_lt_of_le hN.2.1 (le_max_left _ _), hNge⟩
            calc
              ENNReal.ofReal ‖a N - a K₀‖
                = (ENNReal.ofReal ‖a N - a (seq₁ (0 : Fin 1).castSucc)‖ ^ (2 : ℝ)) ^
                    (1 / 2 : ℝ) := by
                  rw [hcs, ← ENNReal.rpow_mul]; norm_num
              _ ≤ _ := ENNReal.rpow_le_rpow
                  (le_iSup₂_of_le N hN1 le_rfl) (by norm_num)
          exact (ENNReal.ofReal_le_ofReal htri).trans (by
            rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),
              ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            gcongr)
        exact ((ENNReal.rpow_le_rpow hf1 (by norm_num)).trans_eq
          (by rw [← ENNReal.rpow_mul]; norm_num)).trans_eq (add_assoc _ _ _).symm
      have hbd2 : (∑ j ∈ tail, f j) ^ (1 / 2 : ℝ) ≤
          oscillationOperator {k : ℕ | K₀ ≤ k} J₂ seq₂ a := by
        by_cases hlt : m.1 < J
        · rw [oscillationOperator_def]
          refine ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)
          have hJ2 : J₂ = J - m.1 := max_eq_left (by omega)
          refine Finset.sum_bij (fun j hj ↦ (⟨j.1 - m.1, by
              have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin J₂))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
              have hv : j₁.1 - m.1 = j₂.1 - m.1 := congrArg Fin.val h
              exact Fin.ext (by omega))
            (fun i _ ↦ ⟨⟨m.1 + i.1, by have := i.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
            fun j hj ↦ by
              have hjm := (Finset.mem_filter.mp hj).2
              have h1 : seq j.castSucc = seq₂ (⟨j.1 - m.1, by omega⟩ : Fin J₂).castSucc := by
                simp only [seq₂, hlt, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
              have h2 : seq j.succ = seq₂ (⟨j.1 - m.1, by omega⟩ : Fin J₂).succ := by
                simp only [seq₂, hlt, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
              simp only [f, h1, h2]
        · have hemp : tail = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2; omega
          rw [hemp, Finset.sum_empty, ENNReal.zero_rpow_of_pos (by norm_num)]; exact bot_le
      rw [oscillationOperator_def, hsplit]
      calc
        (f j0 + ∑ j ∈ tail, f j) ^ (1 / 2 : ℝ)
          ≤ (f j0) ^ (1 / 2 : ℝ) + (∑ j ∈ tail, f j) ^ (1 / 2 : ℝ) := ennreal_rpow_half_add_le _ _
        _ ≤ (oscillationOperator {k : ℕ | K₀ ≤ k} 1 seq₁ a + ENNReal.ofReal ‖a K₀‖ +
              ENNReal.ofReal ‖a kStar‖) + oscillationOperator {k : ℕ | K₀ ≤ k} J₂ seq₂ a :=
            add_le_add hbd1 hbd2
        _ = _ := by ac_rfl

private lemma rVariation_tail_eLpNorm_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (K₀ : ℕ) (D : ℕ → (Fin d → ℤ) → ℂ) (c E : ℝ≥0∞)
    (hD : ∀ m : ℕ, eLpNorm (D (K₀ + m)) p Measure.count ≤ c * ((2 : ℝ≥0∞)⁻¹ ^ m) * E) :
    eLpNorm (rVariationFunctional {k : ℕ | K₀ ≤ k} 2 D) p Measure.count ≤ 4 * c * E := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hptw : ∀ b : Fin d → ℤ,
      rVariationFunctional {k : ℕ | K₀ ≤ k} 2 D b ≤ 2 * ∑' m : ℕ, ‖D (K₀ + m) b‖ₑ := fun b ↦ by
    classical
    have h1 := (rVariationSeminorm_mono_exp {k : ℕ | K₀ ≤ k} zero_lt_one one_le_two
      (fun k ↦ D k b)).trans (rVariationSeminorm_le_two_mul_lr {k : ℕ | K₀ ≤ k} le_rfl
      (fun k ↦ D k b))
    simp only [ENNReal.rpow_one, div_one] at h1
    refine h1.trans_eq (congrArg (2 * ·) ?_)
    refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ K₀ + m.1)
      (fun m₁ m₂ h ↦ Subtype.ext (Nat.add_left_cancel h))
      (fun k hk ↦ by
        have hk' : (if k ∈ {k : ℕ | K₀ ≤ k} then ENNReal.ofReal ‖D k b‖ else 0) ≠ 0 := hk
        have hkge : K₀ ≤ k := by by_contra hlt; exact hk' (by simp [hlt])
        have hnz : ‖D (K₀ + (k - K₀)) b‖ₑ ≠ 0 := by
          rw [Nat.add_sub_of_le hkge, ← ofReal_norm]
          simpa [hkge] using hk'
        exact ⟨⟨k - K₀, hnz⟩, Nat.add_sub_of_le hkge⟩)
      (fun m ↦ by simp [ofReal_norm])
  calc
    eLpNorm (rVariationFunctional {k : ℕ | K₀ ≤ k} 2 D) p Measure.count
      ≤ 2 * ∑' m : ℕ, eLpNorm (fun b ↦ ‖D (K₀ + m) b‖ₑ) p Measure.count :=
        ((eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun b ↦ by
          simpa only [eNorm_eq_self] using hptw b).trans_eq
          (eLpNorm_const_mul_count hp0 hpt 2 _)).trans
          (by gcongr; exact eLpNorm_tsum_count_le hp hpt _)
    _ ≤ 2 * ((c * E) * ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m) := by
        rw [← ENNReal.tsum_mul_left (a := c * E)]
        refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun m ↦ ?_) (by norm_num : (0 : ℝ≥0∞) ≤ 2)
        rw [eLpNorm_eNorm _ (measurable_of_countable _).aestronglyMeasurable]
        exact (hD m).trans_eq (by ring)
    _ = 4 * c * E := by
        rw [ENNReal.tsum_geometric,
          show (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
              ← ENNReal.ofReal_inv_of_pos zero_lt_two,
              ← ENNReal.ofReal_sub 1 (by norm_num),
              ← ENNReal.ofReal_inv_of_pos (by norm_num)]
            congr 1; norm_num]
        ring

private lemma eLpNorm_tsub_avg_Qbox {d Q : ℕ} (hQ : 0 < Q) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {G : (Fin d → ℝ) → ℝ≥0∞} (hG : Measurable G) {a c B E : ℝ≥0∞}
    (hG_bd : eLpNorm G p volume ≤ B * ((Q : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * E)
    (hptw : ∀ y ∈ Qbox d Q,
      a ≤ eLpNorm (fun b : Fin d → ℤ ↦ G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i)) p Measure.count + c) :
    a ≤ B * E + c := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hQd0 : (Q : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hQ.ne')
  have hQdt : (Q : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top Q)
  set t : ℝ≥0∞ := a - c
  suffices ht : t ≤ B * E from le_tsub_add.trans (add_le_add_left ht c)
  have hpow_le : t ^ p.toReal * (Q : ℝ≥0∞) ^ d ≤ (B * E) ^ p.toReal * (Q : ℝ≥0∞) ^ d := by
    have hty : ∀ y ∈ Qbox d Q,
        t ^ p.toReal ≤ ∑' b : Fin d → ℤ, G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) ^ p.toReal :=
      fun y hy ↦ by
        have h1 : t ≤ eLpNorm (fun b : Fin d → ℤ ↦ G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i))
            p Measure.count := tsub_le_iff_right.mpr (hptw y hy)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (measurable_of_countable _).aestronglyMeasurable, lintegral_count] at h1
        simp only [eNorm_eq_self] at h1
        have h2 := ENNReal.rpow_le_rpow h1 hpr.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h2
    have hG_pow : ∫⁻ x : Fin d → ℝ, G x ^ p.toReal ≤ (B * E) ^ p.toReal * (Q : ℝ≥0∞) ^ d := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG.aestronglyMeasurable] at hG_bd
      simp only [eNorm_eq_self] at hG_bd
      have h2 := ENNReal.rpow_le_rpow hG_bd hpr.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
        show B * ((Q : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * E =
          (B * E) * ((Q : ℝ≥0∞) ^ d) ^ (1 / p.toReal) by ring,
        ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h2
    have hmb : ∀ b : Fin d → ℤ, Measurable fun y : Fin d → ℝ ↦
        G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) ^ p.toReal := fun b ↦
      (hG.comp (Measurable.of_eval fun i ↦
        measurable_const.add (measurable_pi_apply i))).pow_const _
    calc
      t ^ p.toReal * (Q : ℝ≥0∞) ^ d
        = ∫⁻ _y in Qbox d Q, t ^ p.toReal := by rw [setLIntegral_const, volume_Qbox]
      _ ≤ ∫⁻ y in Qbox d Q, ∑' b : Fin d → ℤ, G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) ^ p.toReal :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_Qbox d Q) hty)
      _ = ∫⁻ x : Fin d → ℝ, G x ^ p.toReal := by
          rw [lintegral_tsum fun b ↦ (hmb b).aemeasurable,
            ← lintegral_eq_tsum_setLIntegral_Qbox hQ (fun x ↦ G x ^ p.toReal)]
      _ ≤ (B * E) ^ p.toReal * (Q : ℝ≥0∞) ^ d := hG_pow
  have hcancel : t ^ p.toReal ≤ (B * E) ^ p.toReal := by
    have h := mul_le_mul_of_nonneg_right hpow_le (bot_le : 0 ≤ ((Q : ℝ≥0∞) ^ d)⁻¹)
    rwa [mul_assoc, ENNReal.mul_inv_cancel hQd0 hQdt, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hQd0 hQdt, mul_one] at h
  have hfin := ENNReal.rpow_le_rpow hcancel (by positivity : 0 ≤ 1 / p.toReal)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hfin

private lemma eLpNorm_residue_assemble {d Q : ℕ} (hQ : 0 < Q) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (Φ : (Fin d → ℤ) → ℝ≥0∞) (f : (Fin d → ℤ) → ℂ) (C : ℝ≥0∞)
    (hres : ∀ r₀ : Fin d → Fin Q,
      eLpNorm (fun b : Fin d → ℤ ↦ Φ (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))) p Measure.count ≤
        C * eLpNorm (fun b : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))) p Measure.count) :
    eLpNorm Φ p Measure.count ≤ C * eLpNorm f p Measure.count := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hQ0 : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ.ne'
  have hQpos : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr hQ
  let e : (Fin d → Fin Q) × (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun p i ↦ (Q : ℤ) * p.2 i + (p.1 i : ℤ)
      invFun := fun n ↦ (fun i ↦ ⟨(n i % (Q : ℤ)).toNat, by
          have := Int.emod_nonneg (n i) hQ0; have := Int.emod_lt_of_pos (n i) hQpos; omega⟩,
        fun i ↦ n i / (Q : ℤ))
      left_inv := fun ⟨r₀, b⟩ ↦ by
        ext i
        · simp only
          have hmod : ((Q : ℤ) * b i + (r₀ i : ℤ)) % (Q : ℤ) = (r₀ i : ℤ) := by
            rw [Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (r₀ i).2)]
          rw [hmod]; omega
        · simp only; rw [Int.mul_add_ediv_left _ _ hQ0,
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (r₀ i).2), add_zero]
      right_inv := fun n ↦ by
        ext i
        have h1 := Int.emod_nonneg (n i) hQ0
        have h2 := Int.mul_ediv_add_emod (n i) (Q : ℤ)
        simp only; omega }
  have hsum_eq : ∀ g : (Fin d → ℤ) → ℝ≥0∞, ∑' n : Fin d → ℤ, g n =
      ∑ r₀ : Fin d → Fin Q, ∑' b : Fin d → ℤ, g (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) := fun g ↦ by
    rw [← e.tsum_eq, tsum_prod', tsum_fintype]; rfl
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    lintegral_count, lintegral_count]
  simp only [eNorm_eq_self]
  rw [hsum_eq (fun n ↦ Φ n ^ p.toReal), hsum_eq (fun n ↦ ‖f n‖ₑ ^ p.toReal)]
  have hterm : ∀ r₀ : Fin d → Fin Q,
      ∑' b : Fin d → ℤ, Φ (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) ^ p.toReal ≤
        C ^ p.toReal * ∑' b : Fin d → ℤ, ‖f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))‖ₑ ^ p.toReal :=
    fun r₀ ↦ by
      have h1 := hres r₀
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (measurable_of_countable _).aestronglyMeasurable,
        lintegral_count, lintegral_count] at h1
      simp only [eNorm_eq_self] at h1
      have h2 := ENNReal.rpow_le_rpow h1 hpr.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne',
        ENNReal.rpow_one] at h2
  calc
    _ ≤ (∑ r₀ : Fin d → Fin Q, C ^ p.toReal * ∑' b : Fin d → ℤ,
          ‖f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun r₀ _ ↦ hterm r₀) (by positivity)
    _ = C * (∑ r₀ : Fin d → Fin Q, ∑' b : Fin d → ℤ,
          ‖f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

/-- **Discrete-to-continuous anisotropic Gaussian variational sampling theorem.**

Transfers continuous $L^p(\mathbb{R}^d)$ oscillation and jump-counting bounds for
`anisoGaussAvg d k` to discrete $\ell^p(\mathbb{Z}^d)$ bounds for `periodicGaussDiscAvg d Q r k`
over $\{k : k \ge K_0\}$ with a constant independent of $Q$, $K_0$, and $r$. -/
public theorem exists_periodicGaussDiscAvg_oscillation_jump_le (d : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {B : ℝ≥0}
    (hcont : ∀ F : (Fin d → ℝ) → ℂ, MemLp F p volume →
      (∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ), StrictMono seq →
        eLpNorm (oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg d k F)) p volume ≤
          (B : ℝ≥0∞) * eLpNorm F p volume) ∧
      (∀ lam : ℝ, 0 < lam →
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^
            (1 / 2 : ℝ)) p volume ≤
          (B : ℝ≥0∞) * eLpNorm F p volume)) :
    ∃ C : ℝ≥0, ∀ (Q K₀ : ℕ) (r : ℝ), 0 < Q → 0 < r → r ≤ 1 / (4 * (Q : ℝ)) →
      1 ≤ (2 : ℝ) ^ K₀ * r →
      ∀ (f : (Fin d → ℤ) → ℂ), (Function.support f).Finite →
      (∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ), StrictMono seq →
        eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J seq
          (fun k ↦ periodicGaussDiscAvg d Q r k f)) p Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm f p Measure.count) ∧
      (∀ lam : ℝ, 0 < lam →
        eLpNorm (fun n ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} lam
            (fun k ↦ periodicGaussDiscAvg d Q r k f) n).toENNReal) ^ (1 / 2 : ℝ))
          p Measure.count ≤
          (C : ℝ≥0∞) * eLpNorm f p Measure.count) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  obtain ⟨C₀, hC₀⟩ := exists_tsum_truncKer_le d
  obtain ⟨C₁, hC₁⟩ := exists_tsum_truncKer_sub_raw_le d
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_raw_sub_anisoGaussAvg_stepLift_le d
  let C : ℝ≥0 := 4 * B + 2 * C₀ + 16 * C₁ + 16 * C₂
  refine ⟨C, fun Q K₀ r hQ hr hrQ hK₀r f hf ↦ ?_⟩
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQK₀ : (Q : ℝ) ≤ (2 : ℝ) ^ K₀ := by
    have h4Qr : 4 * (Q : ℝ) * r ≤ 1 :=
      (mul_le_mul_of_nonneg_left hrQ (by positivity)).trans_eq (by field_simp [hQpos.ne'])
    nlinarith [le_of_mul_le_mul_right (h4Qr.trans hK₀r) hr]
  have hQk : ∀ m : ℕ, (Q : ℝ) ≤ (2 : ℝ) ^ (K₀ + m) := fun m ↦
    hQK₀.trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right K₀ m))
  have hres_fin : ∀ r₀ : Fin d → Fin Q,
      (Function.support fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))).Finite :=
    fun r₀ ↦ hf.preimage fun a₁ _ a₂ _ heq ↦ by
      ext i
      have hi : (Q : ℤ) * a₁ i + (r₀ i : ℤ) = (Q : ℤ) * a₂ i + (r₀ i : ℤ) := congrFun heq i
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hQ.ne') (by linarith)
  have hP_bd : ∀ (r₀ : Fin d → Fin Q) (k : ℕ),
      eLpNorm (fun b : Fin d → ℤ ↦
          periodicGaussDiscAvg d Q r k f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)))
        p Measure.count ≤
      (C₀ : ℝ≥0∞) * eLpNorm (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ)))
        p Measure.count := by
    intro r₀ k
    simp_rw [periodicGaussDiscAvg_residue_eq_conv hQ hr hrQ hf r₀]
    exact (eLpNorm_discConv_le hp hpt _ _ (hres_fin r₀)).trans (by gcongr; exact hC₀ Q k hQ hr hrQ)
  have hPR_diff : ∀ (r₀ : Fin d → Fin Q) (m : ℕ),
      eLpNorm (fun b : Fin d → ℤ ↦
          periodicGaussDiscAvg d Q r (K₀ + m) f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) -
          rawGaussDiscAvg d Q (K₀ + m)
            (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))) b)
        p Measure.count ≤
      (C₁ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ m *
        eLpNorm (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))) p Measure.count := by
    intro r₀ m
    let h : (Fin d → ℤ) → ℂ := fun a ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))
    have hh := hres_fin r₀
    have hzero : ∀ a ∉ hh.toFinset, h a = 0 := fun a ha ↦
      Function.notMem_support.mp (mt hh.mem_toFinset.mpr ha)
    have hsub : ∀ b : Fin d → ℤ,
        periodicGaussDiscAvg d Q r (K₀ + m) f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) -
          rawGaussDiscAvg d Q (K₀ + m) h b =
        ∑' a : Fin d → ℤ, (truncKer d Q (K₀ + m) r (b - a) -
            ((Q : ℝ) ^ d * anisoGaussKernel d (K₀ + m) (fun i ↦ (Q : ℝ) * ((b - a) i : ℝ)) : ℂ)) *
          h a := fun b ↦ by
      rw [periodicGaussDiscAvg_residue_eq_conv hQ hr hrQ hf r₀ b, rawGaussDiscAvg,
        tsum_eq_sum (s := hh.toFinset)
          (fun a ha ↦ by change _ * h a = 0; rw [hzero a ha, mul_zero]),
        tsum_eq_sum (s := hh.toFinset)
          (fun a ha ↦ by change _ * h a = 0; rw [hzero a ha, mul_zero]),
        tsum_eq_sum (s := hh.toFinset)
          (fun a ha ↦ by change _ * h a = 0; rw [hzero a ha, mul_zero]),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← sub_mul]; congr 1
      have hev : anisoGaussKernel d (K₀ + m) (fun i ↦ (Q : ℝ) * ((a i - b i : ℤ) : ℝ)) =
          anisoGaussKernel d (K₀ + m) (fun i ↦ (Q : ℝ) * ((b - a) i : ℝ)) := by
        rw [← anisoGaussKernel_neg]; congr 1; ext i
        simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_sub]; ring
      rw [hev]
    change eLpNorm (fun b : Fin d → ℤ ↦
        periodicGaussDiscAvg d Q r (K₀ + m) f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ)) -
          rawGaussDiscAvg d Q (K₀ + m) h b) p Measure.count ≤ _
    simp_rw [hsub]
    have hpow : ENNReal.ofReal (1 / ((2 : ℝ) ^ (K₀ + m) * r)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
      have hrp : 1 / ((2 : ℝ) ^ (K₀ + m) * r) ≤ (2 : ℝ)⁻¹ ^ m := by
        rw [pow_add, mul_right_comm, inv_pow, one_div]
        exact inv_anti₀ (by positivity) ((one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right hK₀r (by positivity)))
      exact (ENNReal.ofReal_le_ofReal hrp).trans_eq (by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat])
    exact (eLpNorm_discConv_le hp hpt _ _ hh).trans
      (mul_le_mul_of_nonneg_right ((hC₁ Q (K₀ + m) hQ hr (hQk m)).trans
        (mul_le_mul_of_nonneg_left hpow bot_le)) bot_le)
  have hRA_diff : ∀ (r₀ : Fin d → Fin Q) {y : Fin d → ℝ}, y ∈ Qbox d Q → ∀ m : ℕ,
      eLpNorm (fun b : Fin d → ℤ ↦ rawGaussDiscAvg d Q (K₀ + m)
            (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))) b -
          anisoGaussAvg d (K₀ + m)
            (stepLift d Q (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))))
            (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i)) p Measure.count ≤
      (C₂ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ m *
        eLpNorm (fun a : Fin d → ℤ ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))) p Measure.count := by
    intro r₀ y hy m
    have hpow : ENNReal.ofReal ((Q : ℝ) / (2 : ℝ) ^ (K₀ + m)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
      have hrp : (Q : ℝ) / (2 : ℝ) ^ (K₀ + m) ≤ (2 : ℝ)⁻¹ ^ m := by
        rw [pow_add, inv_pow, div_le_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ K₀), ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]; exact hQK₀
      exact (ENNReal.ofReal_le_ofReal hrp).trans_eq (by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat])
    exact (hC₂ hp hpt Q (K₀ + m) hQ (hQk m) (hres_fin r₀) hy).trans (by gcongr)
  constructor
  · intro J hJ seq hseq
    obtain ⟨J₁, J₂, hJ₁, hJ₂, seq₁, seq₂, hseq₁, hseq₂, hge₁, hge₂, kStar, hred⟩ :=
      exists_oscillation_ge_reduction K₀ J hJ hseq
    refine eLpNorm_residue_assemble hQ hp0 hpt _ f (C : ℝ≥0∞) fun r₀ ↦ ?_
    let h : (Fin d → ℤ) → ℂ := fun a ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))
    let P : ℕ → (Fin d → ℤ) → ℂ :=
      fun k b ↦ periodicGaussDiscAvg d Q r k f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))
    let R : ℕ → (Fin d → ℤ) → ℂ := fun k b ↦ rawGaussDiscAvg d Q k h b
    have hosc_ge : ∀ (J' : ℕ) (_ : 1 ≤ J') (seq' : Fin (J' + 1) → ℕ) (_ : StrictMono seq')
        (_ : ∀ i, K₀ ≤ seq' i),
        eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' P) p Measure.count ≤
          ((B : ℝ≥0∞) + 4 * (C₁ : ℝ≥0∞) + 4 * (C₂ : ℝ≥0∞)) * eLpNorm h p Measure.count := by
      intro J' hJ' seq' hseq' hge'
      have hPR : eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' P) p Measure.count ≤
          eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' R) p Measure.count +
            4 * (C₁ : ℝ≥0∞) * eLpNorm h p Measure.count := by
        have hadd : ∀ b, oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' P b ≤
            oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' R b +
              rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ P k b - R k b) b := fun b ↦ by
          have h1 := oscillationOperator_add_le {k : ℕ | K₀ ≤ k} J' seq'
            (fun k ↦ R k b) (fun k ↦ P k b - R k b)
          rw [show (fun k ↦ R k b) + (fun k ↦ P k b - R k b) = fun k ↦ P k b by ext k; simp] at h1
          exact h1.trans (add_le_add_right
            (oscillationOperator_le_rVariationSeminorm_two {k : ℕ | K₀ ≤ k} _ hseq'
              (fun j ↦ hge' j) _) _)
        refine (eLpNorm_mono_eNorm (g := fun b ↦
            oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' R b +
            rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ P k b - R k b) b)
          (measurable_of_countable _).aestronglyMeasurable fun b ↦ by
            simpa only [eNorm_eq_self] using hadd b).trans ?_
        exact (eLpNorm_add_le (f := oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' R)
          (g := rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ P k b - R k b)) hp).trans (by
            gcongr; exact rVariation_tail_eLpNorm_le hp hpt K₀ (fun k b ↦ P k b - R k b)
              (C₁ : ℝ≥0∞) (eLpNorm h p Measure.count) (hPR_diff r₀))
      have hR : eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' R) p Measure.count ≤
          (B : ℝ≥0∞) * eLpNorm h p Measure.count + 4 * (C₂ : ℝ≥0∞) * eLpNorm h p Measure.count := by
        let G : (Fin d → ℝ) → ℝ≥0∞ :=
          oscillationFunctional Set.univ J' seq' (fun k ↦ anisoGaussAvg d k (stepLift d Q h))
        have hG_meas : Measurable G := measurable_oscillationFunctional Set.univ J' seq'
          fun k ↦ measurable_anisoGaussAvg d k (measurable_stepLift h)
        have hG_bd : eLpNorm G p volume ≤
            (B : ℝ≥0∞) * ((Q : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * eLpNorm h p Measure.count := by
          have hc := (hcont (stepLift d Q h) (memLp_stepLift hQ hp0 hpt (hres_fin r₀))).1
            J' hJ' seq' hseq'
          rwa [eLpNorm_stepLift hQ hp0 hpt h, ← mul_assoc] at hc
        refine eLpNorm_tsub_avg_Qbox hQ hp0 hpt hG_meas hG_bd fun y hy ↦ ?_
        let Ay : ℕ → (Fin d → ℤ) → ℂ := fun k b ↦
          anisoGaussAvg d k (stepLift d Q h) (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i)
        have hadd : ∀ b, oscillationFunctional {k : ℕ | K₀ ≤ k} J' seq' R b ≤
            G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) +
              rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ R k b - Ay k b) b := fun b ↦ by
          have h1 := oscillationOperator_add_le {k : ℕ | K₀ ≤ k} J' seq'
            (fun k ↦ Ay k b) (fun k ↦ R k b - Ay k b)
          rw [show (fun k ↦ Ay k b) + (fun k ↦ R k b - Ay k b) = fun k ↦ R k b by ext k; simp] at h1
          have hmono : oscillationOperator {k : ℕ | K₀ ≤ k} J' seq' (fun k ↦ Ay k b) ≤
              G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) := by
            rw [oscillationOperator_def]; change _ ≤ oscillationOperator Set.univ J' seq' _
            rw [oscillationOperator_def]
            refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ iSup_le fun N ↦
              iSup_le fun hN ↦ le_iSup_of_le N (le_iSup_of_le ⟨hN.1, hN.2.1, Set.mem_univ N⟩
                le_rfl)) (by norm_num)
          exact h1.trans (add_le_add hmono (oscillationOperator_le_rVariationSeminorm_two
            {k : ℕ | K₀ ≤ k} _ hseq' (fun j ↦ hge' j) _))
        refine (eLpNorm_mono_eNorm (g := fun b ↦ G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) +
            rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ R k b - Ay k b) b)
          (measurable_of_countable _).aestronglyMeasurable fun b ↦ by
            simpa only [eNorm_eq_self] using hadd b).trans ?_
        exact (eLpNorm_add_le (f := fun b ↦ G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i))
          (g := rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ R k b - Ay k b)) hp).trans (by
            gcongr; exact rVariation_tail_eLpNorm_le hp hpt K₀ (fun k b ↦ R k b - Ay k b)
              (C₂ : ℝ≥0∞) (eLpNorm h p Measure.count) (hRA_diff r₀ hy))
      exact (hPR.trans (add_le_add_left hR _)).trans_eq (by ring)
    have hred_b : eLpNorm (fun b ↦ oscillationOperator {k : ℕ | K₀ ≤ k} J seq (fun k ↦ P k b))
        p Measure.count ≤
        eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J₁ seq₁ P) p Measure.count +
        eLpNorm (oscillationFunctional {k : ℕ | K₀ ≤ k} J₂ seq₂ P) p Measure.count +
        eLpNorm (P K₀) p Measure.count + eLpNorm (P kStar) p Measure.count := by
      refine (eLpNorm_mono_eNorm (g := fun b ↦ oscillationFunctional {k : ℕ | K₀ ≤ k} J₁ seq₁ P b +
          oscillationFunctional {k : ℕ | K₀ ≤ k} J₂ seq₂ P b +
          ENNReal.ofReal ‖P K₀ b‖ + ENNReal.ofReal ‖P kStar b‖)
        (measurable_of_countable _).aestronglyMeasurable fun b ↦ by
          simpa only [eNorm_eq_self, oscillationFunctional_apply]
            using hred (fun k ↦ P k b)).trans ?_
      have h1 := eLpNorm_add_le (μ := Measure.count)
        (f := fun b ↦ oscillationFunctional {k : ℕ | K₀ ≤ k} J₁ seq₁ P b +
          oscillationFunctional {k : ℕ | K₀ ≤ k} J₂ seq₂ P b + ENNReal.ofReal ‖P K₀ b‖)
        (g := fun b ↦ ENNReal.ofReal ‖P kStar b‖) hp
      have h2 := eLpNorm_add_le (μ := Measure.count)
        (f := fun b ↦ oscillationFunctional {k : ℕ | K₀ ≤ k} J₁ seq₁ P b +
          oscillationFunctional {k : ℕ | K₀ ≤ k} J₂ seq₂ P b)
        (g := fun b ↦ ENNReal.ofReal ‖P K₀ b‖) hp
      have h3 := eLpNorm_add_le (μ := Measure.count)
        (f := oscillationFunctional {k : ℕ | K₀ ≤ k} J₁ seq₁ P)
        (g := oscillationFunctional {k : ℕ | K₀ ≤ k} J₂ seq₂ P) hp
      have hn : ∀ k : ℕ, eLpNorm (fun b ↦ ENNReal.ofReal ‖P k b‖) p Measure.count =
          eLpNorm (P k) p Measure.count := fun k ↦ by
        simp_rw [ofReal_norm]
        exact eLpNorm_eNorm _ (measurable_of_countable _).aestronglyMeasurable
      refine h1.trans (add_le_add (h2.trans (add_le_add h3 (le_of_eq (hn K₀))))
        (le_of_eq (hn kStar)))
    have hP0 : eLpNorm (P K₀) p Measure.count ≤ (C₀ : ℝ≥0∞) * eLpNorm h p Measure.count :=
      hP_bd r₀ K₀
    have hPstar : eLpNorm (P kStar) p Measure.count ≤ (C₀ : ℝ≥0∞) * eLpNorm h p Measure.count :=
      hP_bd r₀ kStar
    have hcomb := hred_b.trans (add_le_add (add_le_add (add_le_add
      (hosc_ge J₁ hJ₁ seq₁ hseq₁ hge₁) (hosc_ge J₂ hJ₂ seq₂ hseq₂ hge₂)) hP0) hPstar)
    have hcoef : (2 * (B : ℝ≥0∞) + 2 * (C₀ : ℝ≥0∞) + 8 * (C₁ : ℝ≥0∞) + 8 * (C₂ : ℝ≥0∞)) ≤
        (C : ℝ≥0∞) := by
      dsimp only [C]; norm_cast
      change 2 * (B : ℝ) + 2 * C₀ + 8 * C₁ + 8 * C₂ ≤ 4 * B + 2 * C₀ + 16 * C₁ + 16 * C₂
      linarith [B.coe_nonneg, C₀.coe_nonneg, C₁.coe_nonneg, C₂.coe_nonneg]
    exact hcomb.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hcoef bot_le))
  · intro lam hlam
    refine eLpNorm_residue_assemble hQ hp0 hpt _ f (C : ℝ≥0∞) fun r₀ ↦ ?_
    let h : (Fin d → ℤ) → ℂ := fun a ↦ f (fun i ↦ (Q : ℤ) * a i + (r₀ i : ℤ))
    let P : ℕ → (Fin d → ℤ) → ℂ :=
      fun k b ↦ periodicGaussDiscAvg d Q r k f (fun i ↦ (Q : ℤ) * b i + (r₀ i : ℤ))
    let R : ℕ → (Fin d → ℤ) → ℂ := fun k b ↦ rawGaussDiscAvg d Q k h b
    have hjump_split : ∀ (μ : ℝ) (_ : 0 < μ) (a b : ℕ → ℂ),
        ENNReal.ofReal μ *
            (jumpCountingFunction {k : ℕ | K₀ ≤ k} μ (a + b)).toENNReal ^ (1 / 2 : ℝ) ≤
          2 * (ENNReal.ofReal (μ / 2) *
            (jumpCountingFunction {k : ℕ | K₀ ≤ k} (μ / 2) a).toENNReal ^ (1 / 2 : ℝ)) +
          2 * rVariationSeminorm {k : ℕ | K₀ ≤ k} 2 b := fun μ hμ a b ↦ by
      have hμ2 : 0 < μ / 2 := half_pos hμ
      have hjc := jumpCountingFunction_add_le {k : ℕ | K₀ ≤ k} hμ2 a b
      rw [mul_div_cancel₀ μ two_ne_zero] at hjc
      have h2μ : ENNReal.ofReal μ = 2 * ENNReal.ofReal (μ / 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          mul_div_cancel₀ μ two_ne_zero]
      have hto : (jumpCountingFunction {k : ℕ | K₀ ≤ k} μ (a + b)).toENNReal ≤
          (jumpCountingFunction {k : ℕ | K₀ ≤ k} (μ / 2) a).toENNReal +
            (jumpCountingFunction {k : ℕ | K₀ ≤ k} (μ / 2) b).toENNReal :=
        (ENat.toENNReal_mono hjc).trans_eq (ENat.toENNReal_add _ _)
      calc
        ENNReal.ofReal μ *
            (jumpCountingFunction {k : ℕ | K₀ ≤ k} μ (a + b)).toENNReal ^ (1 / 2 : ℝ)
          ≤ 2 * ENNReal.ofReal (μ / 2) *
              ((jumpCountingFunction {k : ℕ | K₀ ≤ k} (μ / 2) a).toENNReal ^ (1 / 2 : ℝ) +
                (jumpCountingFunction {k : ℕ | K₀ ≤ k} (μ / 2) b).toENNReal ^ (1 / 2 : ℝ)) := by
            rw [h2μ]; gcongr
            exact (ENNReal.rpow_le_rpow hto (by norm_num)).trans (ennreal_rpow_half_add_le _ _)
        _ = 2 * (ENNReal.ofReal (μ / 2) *
              (jumpCountingFunction {k : ℕ | K₀ ≤ k} (μ / 2) a).toENNReal ^ (1 / 2 : ℝ)) +
            2 * (ENNReal.ofReal (μ / 2) *
              (jumpCountingFunction {k : ℕ | K₀ ≤ k} (μ / 2) b).toENNReal ^ (1 / 2 : ℝ)) := by ring
        _ ≤ _ := by
            gcongr; exact jump_sqrt_le_rVariationSeminorm_two {k : ℕ | K₀ ≤ k} hμ2 b
    have hPR_jump :
        eLpNorm (fun b ↦ ENNReal.ofReal lam *
            ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} lam P b).toENNReal) ^ (1 / 2 : ℝ))
          p Measure.count ≤
        2 * eLpNorm (fun b ↦ ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2) R b).toENNReal) ^ (1 / 2 : ℝ))
          p Measure.count + 8 * (C₁ : ℝ≥0∞) * eLpNorm h p Measure.count := by
      have hptw : ∀ b : Fin d → ℤ, ENNReal.ofReal lam *
            ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} lam P b).toENNReal) ^ (1 / 2 : ℝ) ≤
          2 * (ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2) R b).toENNReal) ^ (1 / 2 : ℝ)) +
          2 * rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ P k b - R k b) b := fun b ↦ by
        have h1 := hjump_split lam hlam (fun k ↦ R k b) (fun k ↦ P k b - R k b)
        rwa [show (fun k ↦ R k b) + (fun k ↦ P k b - R k b) = fun k ↦ P k b by ext k; simp] at h1
      refine (eLpNorm_mono_eNorm (g := fun b ↦ 2 * (ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2) R b).toENNReal) ^ (1 / 2 : ℝ)) +
          2 * rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ P k b - R k b) b)
        (measurable_of_countable _).aestronglyMeasurable fun b ↦ by
          simpa only [eNorm_eq_self] using hptw b).trans ?_
      refine (eLpNorm_add_le
        (f := fun b ↦ 2 * (ENNReal.ofReal (lam / 2) *
          ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2) R b).toENNReal) ^ (1 / 2 : ℝ)))
        (g := fun b ↦ 2 * rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ P k b - R k b) b)
        hp).trans (add_le_add (by rw [eLpNorm_const_mul_count hp0 hpt 2]) ?_)
      rw [eLpNorm_const_mul_count hp0 hpt 2]
      exact (mul_le_mul_of_nonneg_left (rVariation_tail_eLpNorm_le hp hpt K₀
        (fun k b ↦ P k b - R k b) (C₁ : ℝ≥0∞) (eLpNorm h p Measure.count) (hPR_diff r₀))
        bot_le).trans_eq (by ring)
    have hR_jump :
        eLpNorm (fun b ↦ ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2) R b).toENNReal) ^ (1 / 2 : ℝ))
          p Measure.count ≤
        2 * (B : ℝ≥0∞) * eLpNorm h p Measure.count +
          8 * (C₂ : ℝ≥0∞) * eLpNorm h p Measure.count := by
      let lam4 : ℝ := lam / 4
      have hlam2 : 0 < lam / 2 := half_pos hlam
      have hlam4 : 0 < lam4 := by positivity
      let G0 : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal lam4 *
        ((jumpCountingFunctional Set.univ lam4
          (fun k ↦ anisoGaussAvg d k (stepLift d Q h)) x).toENNReal) ^ (1 / 2 : ℝ)
      have hG0_meas : Measurable G0 := by
        have hj : Measurable
            (jumpCountingFunctional Set.univ lam4 (fun k ↦ anisoGaussAvg d k (stepLift d Q h))) :=
          measurable_jumpCountingFunctional Set.univ lam4
            fun k _ ↦ measurable_anisoGaussAvg d k (measurable_stepLift h)
        have hto : Measurable fun n : ℕ∞ ↦ n.toENNReal := measurable_of_countable _
        exact ((hto.comp hj).pow_const _).const_mul _
      let G : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ 2 * G0 x
      have hG_meas : Measurable G := hG0_meas.const_mul 2
      have hG_bd : eLpNorm G p volume ≤
          (2 * (B : ℝ≥0∞)) * ((Q : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * eLpNorm h p Measure.count := by
        have hc := (hcont (stepLift d Q h) (memLp_stepLift hQ hp0 hpt (hres_fin r₀))).2 lam4 hlam4
        rw [eLpNorm_stepLift hQ hp0 hpt h] at hc
        have h2G : eLpNorm G p volume = 2 * eLpNorm G0 p volume := by
          have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG_meas.aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG0_meas.aestronglyMeasurable]
          simp_rw [G, eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
          rw [lintegral_const_mul _ (hG0_meas.pow_const _),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
        rw [h2G]; exact (mul_le_mul_of_nonneg_left hc bot_le).trans_eq (by ring)
      refine eLpNorm_tsub_avg_Qbox hQ hp0 hpt hG_meas hG_bd fun y hy ↦ ?_
      let Ay : ℕ → (Fin d → ℤ) → ℂ := fun k b ↦
        anisoGaussAvg d k (stepLift d Q h) (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i)
      have hptw : ∀ b : Fin d → ℤ, ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional {k : ℕ | K₀ ≤ k} (lam / 2) R b).toENNReal) ^ (1 / 2 : ℝ) ≤
          G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) +
          2 * rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ R k b - Ay k b) b := fun b ↦ by
        have h1 := hjump_split (lam / 2) hlam2 (fun k ↦ Ay k b) (fun k ↦ R k b - Ay k b)
        rw [show (fun k ↦ Ay k b) + (fun k ↦ R k b - Ay k b) = fun k ↦ R k b by ext k; simp,
          show (lam / 2) / 2 = lam4 by dsimp only [lam4]; ring] at h1
        have hmono : jumpCountingFunction {k : ℕ | K₀ ≤ k} lam4 (fun k ↦ Ay k b) ≤
            jumpCountingFunction Set.univ lam4 (fun k ↦ Ay k b) := by
          rw [jumpCountingFunction_def, jumpCountingFunction_def]
          refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hc ↦
            le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le s (le_iSup_of_le t
              (le_iSup_of_le ⟨fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩, hc.2⟩ le_rfl))))
        exact h1.trans (by dsimp only [G, G0]; rw [rVariationFunctional_apply]; gcongr; exact hmono)
      refine (eLpNorm_mono_eNorm (g := fun b ↦ G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i) +
          2 * rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ R k b - Ay k b) b)
        (measurable_of_countable _).aestronglyMeasurable fun b ↦ by
          simpa only [eNorm_eq_self] using hptw b).trans ?_
      refine (eLpNorm_add_le (f := fun b ↦ G (fun i ↦ (Q : ℝ) * (b i : ℝ) + y i))
        (g := fun b ↦ 2 * rVariationFunctional {k : ℕ | K₀ ≤ k} 2 (fun k b ↦ R k b - Ay k b) b)
        hp).trans (add_le_add_right ?_ _)
      rw [eLpNorm_const_mul_count hp0 hpt 2]
      exact (mul_le_mul_of_nonneg_left (rVariation_tail_eLpNorm_le hp hpt K₀
        (fun k b ↦ R k b - Ay k b) (C₂ : ℝ≥0∞) (eLpNorm h p Measure.count) (hRA_diff r₀ hy))
        bot_le).trans_eq (by ring)
    have hcomb := hPR_jump.trans (add_le_add_left (mul_le_mul_of_nonneg_left hR_jump bot_le) _)
    have hcoef : (4 * (B : ℝ≥0∞) + 16 * (C₂ : ℝ≥0∞) + 8 * (C₁ : ℝ≥0∞)) ≤ (C : ℝ≥0∞) := by
      dsimp only [C]; norm_cast
      change 4 * (B : ℝ) + 16 * C₂ + 8 * C₁ ≤ 4 * B + 2 * C₀ + 16 * C₁ + 16 * C₂
      linarith [B.coe_nonneg, C₀.coe_nonneg, C₁.coe_nonneg, C₂.coe_nonneg]
    exact hcomb.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcoef bot_le))

end MeasureTheory.GaussSampling
