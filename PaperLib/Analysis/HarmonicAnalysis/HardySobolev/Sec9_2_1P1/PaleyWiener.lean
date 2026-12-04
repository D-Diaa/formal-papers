module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P1.HalfPlaneHardy

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The $b$-Line Paley–Wiener Space $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$

This module defines the $b$-line Paley–Wiener space $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$
of weight $a > 1$ and establishes its forward and converse Paley–Wiener characterization:

1. **Sharp Cauchy–Schwarz growth bound** (`norm_intervalMellinEntire_le`):
   for every $u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$ ($a > 1$), its Mellin transform
   $$\mathcal{M}(u)(s) = \int_{-\log a}^0 u(e^\xi) e^{s \xi} \, d\xi$$
   is an entire function (`differentiable_intervalMellinEntire`) satisfying
   $$|\mathcal{M}(u)(s)| \le \left(\int_0^\infty |u(t)|^2 \, \frac{dt}{t}\right)^{1/2}
     \left(\frac{1 - a^{-2 \mathrm{Re}(s)}}{2 \mathrm{Re}(s)}\right)^{1/2}
     \qquad (\mathrm{Re}(s) \ne 0),$$
   and belongs to `IsInPaleyWienerBLine b N a` (`isInPaleyWienerBLine_intervalMellinEntire`).
2. **Left half-plane shift theorem**
   (`isInLeftHalfPlaneHardySobolev_cpow_mul_of_isInPaleyWienerBLine`):
   from the entireness, $H^{2N, 2}(\mathbb{C}_{> b})$ membership, and Paley–Wiener growth bound
   alone, $s \mapsto a^s \Phi(s)$ belongs to $H^{2N, 2}(\mathbb{C}_{< b})$.
3. **Converse Paley–Wiener theorem on $[1/a, 1]$**
   (`exists_intervalSubmodule_of_isInPaleyWienerBLine`):
   every entire function $\Phi$ satisfying `IsInPaleyWienerBLine b N a Φ` is the Mellin transform
   of a unique $u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$, yielding the bundled Hilbert
   space `PaleyWienerBLine b N a`, the linear isometric isomorphism
   `mellinPaleyWienerEquiv : bLineSobolevIntervalSubmodule b N a ≃ₗᵢ[ℂ] PaleyWienerBLine b N a`,
   and almost-everywhere boundary compatibility on the $b$-line
   (`coeFn_mellinPaleyWienerEquiv_derivLp`, `coeFn_mellinPaleyWienerEquiv_toLp`).

## Main declarations

* `HardySobolev.IsInPaleyWienerBLine`, `HardySobolev.intervalMellinEntire`,
  `HardySobolev.differentiable_intervalMellinEntire`, `HardySobolev.norm_intervalMellinEntire_le`,
  `HardySobolev.isInPaleyWienerBLine_intervalMellinEntire`,
  `HardySobolev.isInLeftHalfPlaneHardySobolev_cpow_mul_of_isInPaleyWienerBLine`,
  `HardySobolev.exists_intervalSubmodule_of_isInPaleyWienerBLine`.
* `HardySobolev.PaleyWienerBLine`, `HardySobolev.mellinPaleyWienerEquiv`,
  `HardySobolev.coeFn_mellinPaleyWienerEquiv_derivLp`,
  `HardySobolev.coeFn_mellinPaleyWienerEquiv_toLp`, `HardySobolev.paleyWienerBLineEntire`,
  `HardySobolev.isInPaleyWienerBLine_entire`, `HardySobolev.paleyWienerBLineEntire_derivLp_ae`,
  `HardySobolev.paleyWienerBLineEntire_boundary_ae`,
  `HardySobolev.existsUnique_paleyWienerBLine_of_isIn`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real

open PaperLib.HardySobolev

namespace HardySobolev

/-! ### The $b$-line Paley–Wiener space $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ -/

section PaleyWienerBLine

private lemma mem_Icc_neg_log_zero_of_exp_mem_Icc {a ξ : ℝ} (ha : 0 < a)
    (h : Real.exp ξ ∈ Icc a⁻¹ 1) : ξ ∈ Icc (-Real.log a) 0 := by
  refine ⟨?_, ?_⟩
  · have := Real.log_le_log (inv_pos.mpr ha) h.1
    rwa [Real.log_inv, Real.log_exp] at this
  · have := Real.log_le_log (Real.exp_pos ξ) h.2
    rwa [Real.log_one, Real.log_exp] at this

private lemma notMem_Icc_inv_one_of_notMem_Icc_log {a ξ : ℝ} (ha : 0 < a)
    (h : ξ ∉ Icc (-Real.log a) 0) : Real.exp ξ ∉ Icc a⁻¹ 1 :=
  fun hcc ↦ h (mem_Icc_neg_log_zero_of_exp_mem_Icc ha hcc)

private lemma integral_Ioi_indicator_Ioc_mul (c : ℝ) (f g : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), Set.indicator (Ioc 0 c) f t * g t =
      ∫ t in Ioc 0 c, f t * g t := by
  have hsub : Ioc 0 c ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioc 0 c
  · rw [indicator_of_mem (hsub ht), indicator_of_mem ht, indicator_of_mem ht]
  · by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht0, indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
    · rw [indicator_of_notMem ht0, indicator_of_notMem ht]

private lemma measurePreserving_neg_Icc (c : ℝ) :
    MeasurePreserving Neg.neg (volume.restrict (Icc 0 c)) (volume.restrict (Icc (-c) 0)) := by
  refine ⟨measurable_neg, ?_⟩
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-c) 0 = Icc 0 c := by ext x; simp
  rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Icc, Measure.map_neg_eq_self]

/-- Membership in the $b$-line Paley–Wiener space $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ of
weight $a > 1$:
an entire function $\Phi : \mathbb{C} \to \mathbb{C}$ belonging to $H^{2N, 2}(\mathbb{C}_{> b})$
and satisfying the Paley–Wiener growth bound
$$|\Phi(s)| \le C \left(\frac{1 - a^{-2 \mathrm{Re}(s)}}{\mathrm{Re}(s)}\right)^{1/2}
  \qquad (\mathrm{Re}(s) \ne 0).$$ -/
def IsInPaleyWienerBLine (b : ℝ) (N : ℕ) (a : ℝ) (Φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Φ ∧
    IsInRightHalfPlaneHardySobolev b N Φ ∧
    ∃ C : ℝ, ∀ s : ℂ, s.re ≠ 0 →
      ‖Φ s‖ ≤ C * Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re)

/-- Definitional unfolding of `IsInPaleyWienerBLine b N a Φ`. -/
theorem isInPaleyWienerBLine_def (b : ℝ) (N : ℕ) (a : ℝ) (Φ : ℂ → ℂ) :
    IsInPaleyWienerBLine b N a Φ ↔
      Differentiable ℂ Φ ∧
        IsInRightHalfPlaneHardySobolev b N Φ ∧
        ∃ C : ℝ, ∀ s : ℂ, s.re ≠ 0 →
          ‖Φ s‖ ≤ C * Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) :=
  Iff.rfl

/-- The entire Mellin transform of $u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$ ($a > 1$):
$$\mathcal{M}(u)(s) = \int_{-\log a}^0 u(e^\xi) e^{s \xi} \, d\xi \qquad (s \in \mathbb{C}).$$ -/
def intervalMellinEntire {b : ℝ} {N : ℕ} (a : ℝ) (u : bLineSobolevIntervalSubmodule b N a)
    (s : ℂ) : ℂ :=
  ∫ ξ in Icc (-Real.log a) 0, (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))

theorem intervalMellinEntire_def {b : ℝ} {N : ℕ} (a : ℝ) (u : bLineSobolevIntervalSubmodule b N a)
    (s : ℂ) :
    intervalMellinEntire a u s =
      ∫ ξ in Icc (-Real.log a) 0, (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) := rfl

@[simp]
theorem intervalMellinEntire_zero {b : ℝ} {N : ℕ} (a : ℝ) (s : ℂ) :
    intervalMellinEntire (b := b) (N := N) a 0 s = 0 := by
  rw [intervalMellinEntire_def]
  have hae : (fun ξ : ℝ ↦
        (((0 : bLineSobolevIntervalSubmodule b N a).1 : BLineSobolevSpace b N) : ℝ → ℂ)
          (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)))
      =ᵐ[volume.restrict (Icc (-Real.log a) 0)] fun _ ↦ (0 : ℂ) := by
    have h0 : ∀ᵐ t ∂bLinePolyMeasure b N, ((0 : BLineSobolevSpace b N) : ℝ → ℂ) t = 0 :=
      (Lp.coeFn_zero ℂ 2 (bLinePolyMeasure b N)).mono fun _ ht ↦ ht
    filter_upwards [ae_restrict_of_ae ((volume_ac_logPolyMeasure N).ae_le
      (ae_comp_exp_of_ae_bLineSobolev h0))] with ξ hξ
    change ((0 : BLineSobolevSpace b N) : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) = 0
    rw [hξ, zero_mul]
  rw [integral_congr_ae hae, integral_zero]

/-- For $u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$, the function
$\xi \mapsto u(e^\xi)$ belongs to $L^2([-\log a, 0], d\xi)$. -/
theorem memLp_comp_exp_Icc_of_intervalSubmodule {b : ℝ} {N : ℕ} {a : ℝ}
    (u : bLineSobolevIntervalSubmodule b N a) :
    MemLp (fun ξ : ℝ ↦ (u.1 : ℝ → ℂ) (Real.exp ξ)) 2
      (volume.restrict (Icc (-Real.log a) 0)) := by
  let g : Lp ℂ 2 (logPolyMeasure N) := bLineSobolevLogEquiv b N u.1
  have hg_vol : MemLp (g : ℝ → ℂ) 2 volume :=
    (memLp_pow_mul_of_memLp_logPolyMeasure (Lp.memLp g) (Nat.zero_le N)).ae_eq
      (ae_of_all _ fun ξ ↦ by simp)
  have hcoe := (volume_ac_logPolyMeasure N).ae_eq (coeFn_bLineSobolevLogEquiv b N u.1)
  have hu_ae : (fun ξ : ℝ ↦ (u.1 : ℝ → ℂ) (Real.exp ξ)) =ᵐ[volume.restrict (Icc (-Real.log a) 0)]
      fun ξ : ℝ ↦ ((Real.exp (-b * ξ) : ℝ) : ℂ) * g ξ := by
    filter_upwards [ae_restrict_of_ae hcoe] with ξ hξ
    rw [hξ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -b * ξ + b * ξ = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn (s := Icc (-Real.log a) 0)
  have hmem_prod : MemLp (fun ξ : ℝ ↦ ((Real.exp (-b * ξ) : ℝ) : ℂ) * g ξ) 2
      (volume.restrict (Icc (-Real.log a) 0)) := by
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ((Real.exp (-b * ξ) : ℝ) : ℂ) * g ξ)
        (volume.restrict (Icc (-Real.log a) 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hg_vol.restrict (Icc (-Real.log a) 0)).aestronglyMeasurable
    have hsq := ((memLp_two_iff_integrable_sq_norm hg_vol.aestronglyMeasurable).mp hg_vol).restrict
      (s := Icc (-Real.log a) 0)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
      ((hsq.const_mul (max M 0 ^ 2)).mono' (hmeas.norm.pow 2) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((hM ξ hξ).trans (le_max_left M 0)) 2) (sq_nonneg _)
  exact hmem_prod.ae_eq hu_ae.symm

/-- **Exact Cauchy–Schwarz growth bound**: for every $a > 1$,
$u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$, and $s \in \mathbb{C}$ with
$\mathrm{Re}(s) \ne 0$,
$$|\mathcal{M}(u)(s)| \le \left(\int_0^\infty |u(t)|^2 \, \frac{dt}{t}\right)^{1/2}
  \left(\frac{1 - a^{-2 \mathrm{Re}(s)}}{2 \mathrm{Re}(s)}\right)^{1/2}.$$ -/
theorem norm_intervalMellinEntire_le {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : bLineSobolevIntervalSubmodule b N a) {s : ℂ} (hs : s.re ≠ 0) :
    ‖intervalMellinEntire a u s‖ ≤
      Real.sqrt (∫ t, ‖(u.1 : ℝ → ℂ) t‖ ^ 2 ∂mellinMeasure 0) *
        Real.sqrt ((1 - a ^ (-2 * s.re)) / (2 * s.re)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hu_mem := memLp_comp_exp_Icc_of_intervalSubmodule u
  let μI : Measure ℝ := volume.restrict (Icc (-Real.log a) 0)
  have hexp_mem : MemLp (fun ξ : ℝ ↦ Complex.exp (s * (ξ : ℂ))) 2 μI := by
    have hcont : ContinuousOn (fun ξ : ℝ ↦ Complex.exp (s * (ξ : ℂ))) (Icc (-Real.log a) 0) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ Complex.exp (s * (ξ : ℂ))) μI :=
      hcont.aestronglyMeasurable measurableSet_Icc
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    have hconst : Integrable (fun _ : ℝ ↦ (max M 0) ^ 2) μI :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    refine hconst.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hM ξ hξ).trans (le_max_left M 0)) 2
  have hcs : ‖∫ ξ in Icc (-Real.log a) 0,
        (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))‖ ≤
      Real.sqrt (∫ ξ in Icc (-Real.log a) 0, ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ ^ 2) *
        Real.sqrt (∫ ξ in Icc (-Real.log a) 0, ‖Complex.exp (s * (ξ : ℂ))‖ ^ 2) := by
    have h1 := norm_integral_le_integral_norm
      (f := fun ξ : ℝ ↦ (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) (μ := μI)
    have hf_real : MemLp (fun ξ : ℝ ↦ ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖) 2 μI := hu_mem.norm
    have hg_real : MemLp (fun ξ : ℝ ↦ ‖Complex.exp (s * (ξ : ℂ))‖) 2 μI := hexp_mem.norm
    have hinner : ∫ ξ, ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ * ‖Complex.exp (s * (ξ : ℂ))‖ ∂μI =
        ⟪hf_real.toLp _, hg_real.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_real.coeFn_toLp, hg_real.coeFn_toLp] with ξ h1 h2
      simp [h1, h2, RCLike.inner_apply, mul_comm]
    have hle_inner := real_inner_le_norm (hf_real.toLp _) (hg_real.toLp _)
    have hnf : ‖hf_real.toLp _‖ = Real.sqrt (∫ ξ, ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ ^ 2 ∂μI) := by
      have hsq : ‖hf_real.toLp _‖ ^ 2 = ∫ ξ, ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ ^ 2 ∂μI := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae (hf_real.coeFn_toLp.mono fun ξ hξ ↦ ?_)
        simp [hξ]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hng : ‖hg_real.toLp _‖ = Real.sqrt (∫ ξ, ‖Complex.exp (s * (ξ : ℂ))‖ ^ 2 ∂μI) := by
      have hsq : ‖hg_real.toLp _‖ ^ 2 = ∫ ξ, ‖Complex.exp (s * (ξ : ℂ))‖ ^ 2 ∂μI := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae (hg_real.coeFn_toLp.mono fun ξ hξ ↦ ?_)
        simp [hξ]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    calc
      ‖∫ ξ in Icc (-Real.log a) 0, (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))‖
          ≤ ∫ ξ, ‖(u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))‖ ∂μI := h1
      _ = ∫ ξ, ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ * ‖Complex.exp (s * (ξ : ℂ))‖ ∂μI := by
          simp_rw [norm_mul]
      _ = ⟪hf_real.toLp _, hg_real.toLp _⟫_ℝ := hinner
      _ ≤ ‖hf_real.toLp _‖ * ‖hg_real.toLp _‖ := hle_inner
      _ = Real.sqrt (∫ ξ in Icc (-Real.log a) 0, ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ ^ 2) *
            Real.sqrt (∫ ξ in Icc (-Real.log a) 0, ‖Complex.exp (s * (ξ : ℂ))‖ ^ 2) := by
          rw [hnf, hng]
  have hexp_eval : ∫ ξ in Icc (-Real.log a) 0, ‖Complex.exp (s * (ξ : ℂ))‖ ^ 2 =
      (1 - a ^ (-2 * s.re)) / (2 * s.re) := by
    have hfun : ∀ ξ : ℝ, ‖Complex.exp (s * (ξ : ℂ))‖ ^ 2 = Real.exp ((2 * s.re) * ξ) := fun ξ ↦ by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Nat.cast_ofNat]
      ring_nf
    simp_rw [hfun]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ ξ ∈ Set.uIcc (-Real.log a) 0,
        HasDerivAt (fun x : ℝ ↦ Real.exp ((2 * s.re) * x) / (2 * s.re))
          (Real.exp ((2 * s.re) * ξ)) ξ := fun ξ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 * s.re) * x) (2 * s.re) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (2 * s.re)
      have h2 := (h1.exp).div_const (2 * s.re)
      have hne : (2 * s.re : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hs
      simpa [mul_div_cancel_right₀ _ hne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hpow : Real.exp ((2 * s.re) * (-Real.log a)) = a ^ (-2 * s.re) := by
      rw [Real.rpow_def_of_pos ha0]; congr 1; ring
    rw [mul_zero, Real.exp_zero, hpow, sub_div]
  have hu_norm_eq : ∫ ξ in Icc (-Real.log a) 0, ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ ^ 2 =
      ∫ t, ‖(u.1 : ℝ → ℂ) t‖ ^ 2 ∂mellinMeasure 0 := by
    rw [← measurePreserving_exp_mellinMeasure_zero.integral_comp measurableEmbedding_exp]
    have hu_supp := (mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl _).mp u.2
    have hpull := (volume_ac_logPolyMeasure N).ae_le (ae_comp_exp_of_ae_bLineSobolev hu_supp)
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hpull] with ξ hξ
    by_cases hmem : ξ ∈ Icc (-Real.log a) 0
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem,
        hξ (notMem_Icc_inv_one_of_notMem_Icc_log ha0 hmem), norm_zero, zero_pow two_ne_zero]
  rw [intervalMellinEntire_def]
  refine hcs.trans_eq ?_
  rw [hu_norm_eq, hexp_eval]

/-- Parametric complex differentiation of the entire Mellin transform of
$u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem hasDerivAt_intervalMellinEntire_pow {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : bLineSobolevIntervalSubmodule b N a) (k : ℕ) (s : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ ξ in Icc (-Real.log a) 0,
        ((ξ : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (w * (ξ : ℂ)))
      (∫ ξ in Icc (-Real.log a) 0,
        ((ξ : ℂ) ^ (k + 1)) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) s := by
  have hu_mem := memLp_comp_exp_Icc_of_intervalSubmodule u
  let μI : Measure ℝ := volume.restrict (Icc (-Real.log a) 0)
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hu_int : Integrable (fun ξ : ℝ ↦ (u.1 : ℝ → ℂ) (Real.exp ξ)) μI :=
    hu_mem.integrable one_le_two
  let C0 : ℝ := (max (Real.log a) 1) ^ (k + 1) * Real.exp ((‖s‖ + 1) * Real.log a)
  let bound : ℝ → ℝ := fun ξ ↦ C0 * ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖
  have hbound_int : Integrable bound μI := hu_int.norm.const_mul C0
  have hF_meas : ∀ᶠ w in 𝓝 s,
      AEStronglyMeasurable
        (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (w * (ξ : ℂ)))
        μI := by
    filter_upwards with w
    exact (((Complex.continuous_ofReal.pow k).aestronglyMeasurable).mul
      hu_mem.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hF_int : Integrable
      (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) μI := by
    have hcont : ContinuousOn (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k) * Complex.exp (s * (ξ : ℂ)))
        (Icc (-Real.log a) 0) :=
      ((Complex.continuous_ofReal.pow k).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hu_int.norm.const_mul (max M 0)).mono'
      ((((Complex.continuous_ofReal.pow k).aestronglyMeasurable).mul
        hu_mem.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [show ((ξ : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) =
        (((ξ : ℂ) ^ k) * Complex.exp (s * (ξ : ℂ))) * (u.1 : ℝ → ℂ) (Real.exp ξ) by ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_left M 0)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k + 1)) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)))
      μI :=
    (((Complex.continuous_ofReal.pow (k + 1)).aestronglyMeasurable).mul
      hu_mem.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hderiv : ∀ᵐ (ξ : ℝ) ∂μI, ∀ w ∈ Metric.ball s 1,
      HasDerivAt
        (fun w : ℂ ↦ ((ξ : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (w * (ξ : ℂ)))
        (((ξ : ℂ) ^ (k + 1)) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (w * (ξ : ℂ))) w := by
    refine ae_of_all _ fun ξ w _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (ξ : ℂ)) (ξ : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (ξ : ℂ)
    convert (h1.cexp).const_mul (((ξ : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp ξ)) using 1
    rw [pow_succ]; ring
  have hdom : ∀ᵐ (ξ : ℝ) ∂μI, ∀ w ∈ Metric.ball s 1,
      ‖((ξ : ℂ) ^ (k + 1)) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (w * (ξ : ℂ))‖ ≤
        bound ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ w hw
    have hξ_abs : |ξ| ≤ Real.log a := abs_le.mpr ⟨hξ.1, hξ.2.trans (Real.log_pos ha).le⟩
    have hw_norm : ‖w‖ ≤ ‖s‖ + 1 := by
      have h1 : ‖w - s‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      have h2 := norm_add_le (w - s) s
      rw [sub_add_cancel] at h2
      linarith
    have hexp_bd : Real.exp (w.re * ξ) ≤ Real.exp ((‖s‖ + 1) * Real.log a) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        w.re * ξ ≤ |w.re * ξ| := le_abs_self _
        _ = |w.re| * |ξ| := abs_mul _ _
        _ ≤ ‖w‖ * Real.log a :=
          mul_le_mul (Complex.abs_re_le_norm w) hξ_abs (abs_nonneg _) (norm_nonneg _)
        _ ≤ (‖s‖ + 1) * Real.log a :=
          mul_le_mul_of_nonneg_right hw_norm (Real.log_pos ha).le
    simp only [bound, C0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    calc
      |ξ| ^ (k + 1) * ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ * Real.exp (w.re * ξ)
          = (|ξ| ^ (k + 1) * Real.exp (w.re * ξ)) * ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ := by ring
      _ ≤ ((max (Real.log a) 1) ^ (k + 1) * Real.exp ((‖s‖ + 1) * Real.log a)) *
            ‖(u.1 : ℝ → ℂ) (Real.exp ξ)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul
            (pow_le_pow_left₀ (abs_nonneg ξ) (hξ_abs.trans (le_max_left _ _)) (k + 1))
            hexp_bd (Real.exp_pos _).le (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
    hF_meas hF_int hF'_meas hdom hbound_int hderiv).2

/-- The entire Mellin transform `intervalMellinEntire a u` is holomorphic on all of $\mathbb{C}$. -/
theorem differentiable_intervalMellinEntire {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : bLineSobolevIntervalSubmodule b N a) :
    Differentiable ℂ (intervalMellinEntire a u) := fun s ↦ by
  have h := hasDerivAt_intervalMellinEntire_pow ha u 0 s
  have hfun : (fun w : ℂ ↦ ∫ ξ in Icc (-Real.log a) 0,
      ((ξ : ℂ) ^ 0) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (w * (ξ : ℂ))) =
      intervalMellinEntire a u := by
    ext w; simp [intervalMellinEntire_def]
  rw [hfun] at h
  exact h.differentiableAt

/-- Formula for the $k$-th complex derivative of `intervalMellinEntire a u`. -/
theorem iteratedDeriv_intervalMellinEntire {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : bLineSobolevIntervalSubmodule b N a) (k : ℕ) (s : ℂ) :
    iteratedDeriv k (intervalMellinEntire a u) s =
      ∫ ξ in Icc (-Real.log a) 0,
        ((ξ : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) := by
  induction k generalizing s with
  | zero => simp [intervalMellinEntire_def]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (intervalMellinEntire a u) =
        fun w : ℂ ↦ ∫ ξ in Icc (-Real.log a) 0,
          ((ξ : ℂ) ^ m) * (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (w * (ξ : ℂ)) :=
      funext fun w ↦ ih w
    rw [hfun, (hasDerivAt_intervalMellinEntire_pow ha u m s).deriv]

/-- **Forward Paley–Wiener theorem on $[1/a, 1]$**: for every $a > 1$ and every
$u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$, its entire Mellin transform
`intervalMellinEntire a u` belongs to `IsInPaleyWienerBLine b N a`. -/
theorem isInPaleyWienerBLine_intervalMellinEntire {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : bLineSobolevIntervalSubmodule b N a) :
    IsInPaleyWienerBLine b N a (intervalMellinEntire a u) := by
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hdiff := differentiable_intervalMellinEntire ha u
  have hu_mem := memLp_comp_exp_Icc_of_intervalSubmodule u
  have hright : IsInRightHalfPlaneHardySobolev b N (intervalMellinEntire a u) := by
    refine ⟨hdiff.differentiableOn, fun k _ ↦ ?_⟩
    let σ : ℝ → ℂ := Set.indicator (Ioc 0 (Real.log a))
      (fun t : ℝ ↦ ((-t : ℂ) ^ k) * ((Real.exp (-b * t) : ℝ) : ℂ) *
        (u.1 : ℝ → ℂ) (Real.exp (-t)))
    have hσ_mem : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := by
      have hu_neg : MemLp (fun t : ℝ ↦ (u.1 : ℝ → ℂ) (Real.exp (-t))) 2
          (volume.restrict (Icc 0 (Real.log a))) :=
        hu_mem.comp_measurePreserving (measurePreserving_neg_Icc (Real.log a))
      have hcont : ContinuousOn (fun t : ℝ ↦ ((-t : ℂ) ^ k) * ((Real.exp (-b * t) : ℝ) : ℂ))
          (Icc 0 (Real.log a)) :=
        (by fun_prop : Continuous fun t : ℝ ↦
          ((-t : ℂ) ^ k) * ((Real.exp (-b * t) : ℝ) : ℂ)).continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      have hprod : MemLp (fun t : ℝ ↦ ((-t : ℂ) ^ k) * ((Real.exp (-b * t) : ℝ) : ℂ) *
          (u.1 : ℝ → ℂ) (Real.exp (-t))) 2 (volume.restrict (Icc 0 (Real.log a))) := by
        have hmeas : AEStronglyMeasurable
            (fun t : ℝ ↦ ((-t : ℂ) ^ k) * ((Real.exp (-b * t) : ℝ) : ℂ) *
              (u.1 : ℝ → ℂ) (Real.exp (-t))) (volume.restrict (Icc 0 (Real.log a))) :=
          (Continuous.aestronglyMeasurable (by fun_prop)).mul hu_neg.aestronglyMeasurable
        have hsq := (memLp_two_iff_integrable_sq_norm hu_neg.aestronglyMeasurable).mp hu_neg
        refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
          ((hsq.const_mul (max M 0 ^ 2)).mono' (hmeas.norm.pow 2) ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) ((hM t ht).trans (le_max_left M 0)) 2) (sq_nonneg _)
      have hprod_Ioc := hprod.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      exact ((memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
        hprod_Ioc).restrict (Ioi (0 : ℝ))
    refine ⟨Complex.halfPlaneLaplaceExt σ, Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ_mem,
      fun z hz ↦ ?_⟩
    rw [iteratedDeriv_intervalMellinEntire ha u k ((b : ℂ) + z),
      halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
      Complex.halfPlaneLaplace_def]
    rw [integral_Ioi_indicator_Ioc_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le hlog_pos.le]
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.log a)
      (f := fun x : ℝ ↦ ((x : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp x) *
        Complex.exp (((b : ℂ) + z) * (x : ℂ)))
    rw [neg_zero] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_neg]
    have hexp_eq : ((Real.exp (-b * t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) =
        Complex.exp (((b : ℂ) + z) * (-t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      ((-t : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp (-t)) * Complex.exp (((b : ℂ) + z) * (-t : ℂ))
          = ((-t : ℂ) ^ k) * (u.1 : ℝ → ℂ) (Real.exp (-t)) *
              (((Real.exp (-b * t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) := by rw [hexp_eq]
      _ = ((-t : ℂ) ^ k) * ((Real.exp (-b * t) : ℝ) : ℂ) * (u.1 : ℝ → ℂ) (Real.exp (-t)) *
            Complex.exp (-z * (t : ℂ)) := by ring
  refine ⟨hdiff, hright,
    Real.sqrt (∫ t, ‖(u.1 : ℝ → ℂ) t‖ ^ 2 ∂(mellinMeasure 0)) / Real.sqrt 2,
    fun s hs ↦ ?_⟩
  have hbd := norm_intervalMellinEntire_le ha u hs
  have hq_nonneg : 0 ≤ (1 - a ^ (-2 * s.re)) / s.re := by
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have hge : 1 ≤ a ^ (-2 * s.re) := Real.one_le_rpow ha.le (by linarith)
      exact div_nonneg_of_nonpos (by linarith) hneg.le
    · have hle : a ^ (-2 * s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha.le (by linarith)
      exact div_nonneg (by linarith) hpos.le
  have hsqrt_div : Real.sqrt ((1 - a ^ (-2 * s.re)) / (2 * s.re)) =
      Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) / Real.sqrt 2 := by
    rw [show (1 - a ^ (-2 * s.re)) / (2 * s.re) = ((1 - a ^ (-2 * s.re)) / s.re) / 2 by ring,
      Real.sqrt_div hq_nonneg]
  rw [hsqrt_div] at hbd
  calc
    ‖intervalMellinEntire a u s‖
        ≤ Real.sqrt (∫ t, ‖(u.1 : ℝ → ℂ) t‖ ^ 2 ∂(mellinMeasure 0)) *
          (Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) / Real.sqrt 2) := hbd
    _ = Real.sqrt (∫ t, ‖(u.1 : ℝ → ℂ) t‖ ^ 2 ∂(mellinMeasure 0)) / Real.sqrt 2 *
          Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) := by ring

/-- **Left half-plane shift theorem for $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$**:
if $a > 1$ and $\Phi : \mathbb{C} \to \mathbb{C}$ satisfies `IsInPaleyWienerBLine b N a Φ`, then
the shifted entire function $s \mapsto a^s \Phi(s)$ belongs to
`IsInLeftHalfPlaneHardySobolev b N`. -/
theorem isInLeftHalfPlaneHardySobolev_cpow_mul_of_isInPaleyWienerBLine {b : ℝ} {N : ℕ} {a : ℝ}
    (ha : 1 < a) {Φ : ℂ → ℂ} (hΦ : IsInPaleyWienerBLine b N a Φ) :
    IsInLeftHalfPlaneHardySobolev b N (fun s : ℂ ↦ ((a : ℂ) ^ s) * Φ s) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog : 0 < Real.log a := Real.log_pos ha
  obtain ⟨hdiff, hright, C, hC⟩ := hΦ
  have hquot_pos : ∀ y : ℝ, 0 < y → (1 - a ^ (-2 * y)) / y ≤ 2 * Real.log a := fun y hy ↦ by
    rw [div_le_iff₀ hy]
    have hexp : -2 * y * Real.log a + 1 ≤ Real.exp (-2 * y * Real.log a) :=
      Real.add_one_le_exp (-2 * y * Real.log a)
    have hpow : a ^ (-2 * y) = Real.exp (-2 * y * Real.log a) := by
      rw [Real.rpow_def_of_pos ha0]; congr 1; ring
    rw [hpow]
    linarith
  have hquot : ∀ x : ℝ, x ≠ 0 →
      (1 - a ^ (-2 * x)) / x ≤ (2 * Real.log a) * a ^ (2 * max (-x) 0) := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hy : 0 < -x := neg_pos.mpr hneg
      have h1 := hquot_pos (-x) hy
      have hmax : max (-x) 0 = -x := max_eq_left hy.le
      rw [hmax]
      have hpow_pos : 0 < a ^ (2 * (-x)) := Real.rpow_pos_of_pos ha0 _
      have hprod : a ^ (2 * (-x)) * a ^ (-2 * (-x)) = 1 := by
        rw [← Real.rpow_add ha0, show 2 * (-x) + -2 * (-x) = 0 by ring, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_right h1 hpow_pos.le
      have hrew : (1 - a ^ (-2 * x)) / x = (1 - a ^ (-2 * (-x))) / (-x) * a ^ (2 * (-x)) := by
        rw [div_mul_eq_mul_div, sub_mul, one_mul, mul_comm (a ^ (-2 * (-x))), hprod,
          show -2 * x = 2 * (-x) by ring, div_neg]
        ring
      rw [hrew]
      exact hmul
    · have hmax : max (-x) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, mul_zero, Real.rpow_zero, mul_one]
      exact hquot_pos x hpos
  let C₀ : ℝ := max C 0 * Real.sqrt (2 * Real.log a)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hΦ_ne : ∀ s : ℂ, s.re ≠ 0 → ‖Φ s‖ ≤ C₀ * a ^ (max (-s.re) 0) := fun s hs ↦ by
    have h1 := hC s hs
    have h2 : C * Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) ≤
        max C 0 * Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
    have hsqrt : Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) ≤
        Real.sqrt (2 * Real.log a) * a ^ (max (-s.re) 0) := by
      calc
        Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re)
            ≤ Real.sqrt ((2 * Real.log a) * a ^ (2 * max (-s.re) 0)) :=
              Real.sqrt_le_sqrt (hquot s.re hs)
        _ = Real.sqrt (2 * Real.log a) * Real.sqrt (a ^ (2 * max (-s.re) 0)) :=
              Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * Real.log a) * a ^ (max (-s.re) 0) := by
              congr 1
              have hsq : a ^ (2 * max (-s.re) 0) = (a ^ (max (-s.re) 0)) ^ 2 := by
                rw [mul_comm, Real.rpow_mul ha0.le, Real.rpow_two]
              rw [hsq, Real.sqrt_sq (Real.rpow_nonneg ha0.le _)]
    calc
      ‖Φ s‖ ≤ max C 0 * Real.sqrt ((1 - a ^ (-2 * s.re)) / s.re) := h1.trans h2
      _ ≤ max C 0 * (Real.sqrt (2 * Real.log a) * a ^ (max (-s.re) 0)) :=
            mul_le_mul_of_nonneg_left hsqrt (le_max_right C 0)
      _ = C₀ * a ^ (max (-s.re) 0) := by dsimp only [C₀]; ring
  have hΦ_all : ∀ s : ℂ, ‖Φ s‖ ≤ C₀ * a ^ (max (-s.re) 0) := fun s ↦ by
    by_cases hs : s.re = 0
    · have hmax0 : max (-s.re) 0 = 0 := by simp [hs]
      rw [hmax0, Real.rpow_zero, mul_one]
      let sn : ℕ → ℂ := fun n ↦ s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
      have hsn_tendsto : Tendsto sn atTop (𝓝 s) := by
        have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [sn] using tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0 |>.comp hε)
      have hnorm_t : Tendsto (fun n : ℕ ↦ ‖Φ (sn n)‖) atTop (𝓝 ‖Φ s‖) :=
        (hdiff.continuous.norm.tendsto s).comp hsn_tendsto
      refine le_of_tendsto' hnorm_t fun n ↦ ?_
      have hre_pos : 0 < (sn n).re := by
        simp only [sn, add_re, ofReal_re, hs, zero_add]; positivity
      have hbd := hΦ_ne (sn n) hre_pos.ne'
      have hmn : max (-(sn n).re) 0 = 0 := max_eq_right (by linarith)
      simpa [hmn] using hbd
    · exact hΦ_ne s hs
  let F : ℂ → ℂ := fun s ↦ ((a : ℂ) ^ s) * Φ s
  have hcpow_diff : Differentiable ℂ (fun s : ℂ ↦ (a : ℂ) ^ s) := fun s ↦
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha0.ne'))
  have hF_diff : Differentiable ℂ F := hcpow_diff.mul hdiff
  have hcpow_norm : ∀ w : ℂ, ‖(a : ℂ) ^ w‖ = a ^ w.re := fun w ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
      ← Complex.ofReal_log ha0.le, Complex.norm_exp, Real.rpow_def_of_pos ha0]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  let M₀ : ℝ := C₀ * a ^ (max 0 (b + 1))
  have hF_bdd : ∀ w : ℂ, w.re ≤ b + 1 → ‖F w‖ ≤ M₀ := fun w hw ↦ by
    dsimp only [F, M₀]
    rw [norm_mul, hcpow_norm]
    calc
      a ^ w.re * ‖Φ w‖ ≤ a ^ w.re * (C₀ * a ^ (max (-w.re) 0)) :=
        mul_le_mul_of_nonneg_left (hΦ_all w) (Real.rpow_nonneg ha0.le _)
      _ = C₀ * (a ^ w.re * a ^ (max (-w.re) 0)) := by ring
      _ = C₀ * a ^ (w.re + max (-w.re) 0) := by rw [← Real.rpow_add ha0]
      _ ≤ C₀ * a ^ (max 0 (b + 1)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha.le ?_) hC₀_nonneg
        rcases le_or_gt (-w.re) 0 with h | h
        · rw [max_eq_right h, add_zero]; exact le_trans hw (le_max_right 0 (b + 1))
        · rw [max_eq_left h.le, add_neg_cancel]; exact le_max_left 0 (b + 1)
  have hcpow_iter : ∀ (j : ℕ) (s : ℂ),
      iteratedDeriv j (fun w : ℂ ↦ (a : ℂ) ^ w) s = ((Real.log a : ℂ) ^ j) * (a : ℂ) ^ s := by
    intro j
    induction j with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      rw [iteratedDeriv_succ, funext ih]
      have h1 : HasDerivAt (fun w : ℂ ↦ (a : ℂ) ^ w) ((a : ℂ) ^ s * Complex.log (a : ℂ)) s := by
        simpa using (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha0.ne'))
      have h2 := h1.const_mul ((Real.log a : ℂ) ^ m)
      rw [h2.deriv, ← Complex.ofReal_log ha0.le, pow_succ]
      ring
  have hΦ_deriv_memLp : ∀ m : ℕ, m ≤ N →
      MemLp (fun y : ℝ ↦ iteratedDeriv m Φ ((b : ℂ) - Complex.I * (y : ℂ))) 2 volume := by
    intro m hm
    obtain ⟨G, hG_hardy, hG_eq⟩ := hright.2 m hm
    have hΦm_cont : Continuous (iteratedDeriv m Φ) :=
      hdiff.contDiff.continuous_iteratedDeriv m le_top
    have hG_bdry : ∀ᵐ y : ℝ, G (Complex.I * (y : ℂ)) =
        iteratedDeriv m Φ ((b : ℂ) + Complex.I * (y : ℂ)) :=
      hardy_boundary_eq_of_continuous hG_hardy (hΦm_cont.comp (continuous_const.add continuous_id))
        fun z hz ↦ (hG_eq z hz).symm
    have hsq : Integrable (fun y : ℝ ↦ ‖iteratedDeriv m Φ ((b : ℂ) + Complex.I * (y : ℂ))‖ ^ 2)
        volume :=
      hG_hardy.integrable_sq_boundary.congr (hG_bdry.mono fun y hy ↦ by dsimp only; rw [hy])
    have hmem_pos : MemLp (fun y : ℝ ↦ iteratedDeriv m Φ ((b : ℂ) + Complex.I * (y : ℂ))) 2
        volume :=
      (memLp_two_iff_integrable_sq_norm
        ((hΦm_cont.comp (continuous_const.add
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)).mpr hsq
    have hneg := hmem_pos.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hfun : (fun y : ℝ ↦ iteratedDeriv m Φ ((b : ℂ) + Complex.I * (y : ℂ))) ∘ Neg.neg =
        fun y : ℝ ↦ iteratedDeriv m Φ ((b : ℂ) - Complex.I * (y : ℂ)) := by
      ext y
      simp only [Function.comp_apply, Complex.ofReal_neg, mul_neg, sub_eq_add_neg]
    rwa [hfun] at hneg
  refine ⟨hF_diff.differentiableOn, fun k hk ↦ ?_⟩
  let Hk : ℂ → ℂ := fun z ↦ iteratedDeriv k F ((b : ℂ) - z)
  have hHk_diff : Differentiable ℂ Hk :=
    (hF_diff.contDiff.differentiable_iteratedDeriv' k).comp
      ((differentiable_const (b : ℂ)).sub differentiable_id)
  have hHk_bdd : ∀ z ∈ Complex.closedRightHalfPlane, ‖Hk z‖ ≤ (k.factorial : ℝ) * M₀ := by
    intro z hz
    have hzre : 0 ≤ z.re := Complex.mem_closedRightHalfPlane_iff.mp hz
    refine norm_iteratedDeriv_le_factorial_mul_of_ball hF_diff (fun w hw ↦ hF_bdd w ?_) k
    have hdist : ‖w - ((b : ℂ) - z)‖ ≤ 1 := by
      rw [← Complex.dist_eq]
      exact Metric.mem_closedBall.mp hw
    have hre : (w - ((b : ℂ) - z)).re ≤ 1 := (le_abs_self _).trans
      ((Complex.abs_re_le_norm _).trans hdist)
    simp only [sub_re, ofReal_re] at hre
    linarith
  have hHk_L2 : Integrable (fun y : ℝ ↦ ‖Hk (Complex.I * (y : ℂ))‖ ^ 2) volume := by
    have hleib : ∀ y : ℝ, Hk (Complex.I * (y : ℂ)) =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * ((Real.log a : ℂ) ^ j) *
            ((a : ℂ) ^ ((b : ℂ) - Complex.I * (y : ℂ)))) *
          iteratedDeriv (k - j) Φ ((b : ℂ) - Complex.I * (y : ℂ)) := fun y ↦ by
      dsimp only [Hk, F]
      rw [iteratedDeriv_fun_mul (hcpow_diff.contDiff.contDiffAt.of_le le_top)
        (hdiff.contDiff.contDiffAt.of_le le_top)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcpow_iter j]
      ring
    have hterm_mem : ∀ j ∈ Finset.range (k + 1),
        MemLp (fun y : ℝ ↦
          ((k.choose j : ℂ) * ((Real.log a : ℂ) ^ j) *
            ((a : ℂ) ^ ((b : ℂ) - Complex.I * (y : ℂ)))) *
          iteratedDeriv (k - j) Φ ((b : ℂ) - Complex.I * (y : ℂ))) 2 volume := by
      intro j _
      have hkj : k - j ≤ N := (Nat.sub_le k j).trans hk
      have hbase := hΦ_deriv_memLp (k - j) hkj
      let cfun : ℝ → ℂ := fun y ↦
        (k.choose j : ℂ) * ((Real.log a : ℂ) ^ j) *
          ((a : ℂ) ^ ((b : ℂ) - Complex.I * (y : ℂ)))
      have hcfun_cont : Continuous cfun :=
        continuous_const.mul (hcpow_diff.continuous.comp
          (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))
      have hcfun_norm : ∀ y : ℝ, ‖cfun y‖ = (k.choose j : ℝ) * (Real.log a) ^ j * a ^ b := by
        intro y
        dsimp only [cfun]
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hlog.le, hcpow_norm]
        simp [sub_re, ofReal_re]
      have hmeas : AEStronglyMeasurable
          (fun y : ℝ ↦ cfun y * iteratedDeriv (k - j) Φ ((b : ℂ) - Complex.I * (y : ℂ)))
          volume :=
        hcfun_cont.aestronglyMeasurable.mul hbase.aestronglyMeasurable
      have hsq := (memLp_two_iff_integrable_sq_norm hbase.aestronglyMeasurable).mp hbase
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
        ((hsq.const_mul (((k.choose j : ℝ) * (Real.log a) ^ j * a ^ b) ^ 2)).mono'
          (hmeas.norm.pow 2) (ae_of_all _ fun y ↦ ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, hcfun_norm y, mul_pow]
    have hsum_mem : MemLp (fun y : ℝ ↦ Hk (Complex.I * (y : ℂ))) 2 volume := by
      have h := memLp_finsetSum (Finset.range (k + 1)) hterm_mem
      have hfun : (fun y : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * ((Real.log a : ℂ) ^ j) *
            ((a : ℂ) ^ ((b : ℂ) - Complex.I * (y : ℂ)))) *
          iteratedDeriv (k - j) Φ ((b : ℂ) - Complex.I * (y : ℂ))) =
          fun y : ℝ ↦ Hk (Complex.I * (y : ℂ)) := funext fun y ↦ (hleib y).symm
      rwa [hfun] at h
    exact (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).mp hsum_mem
  exact ⟨Hk, isInHalfPlaneHardy_of_bounded_of_integrable_sq_boundary
    hHk_diff.continuous.continuousOn hHk_diff.differentiableOn
    ⟨(k.factorial : ℝ) * M₀, hHk_bdd⟩ hHk_L2, fun _ _ ↦ rfl⟩

/-- Helper: Fourier transform of the reflected-and-shifted $L^2(\mathbb{R})$ function
$t \mapsto a^{-b} f(\log a - t)$. -/
private lemma fourier_reflect_shift_L2 {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    let hmp : MeasurePreserving (fun t : ℝ ↦ Real.log a - t) volume volume :=
      Measure.measurePreserving_sub_left volume (Real.log a)
    (Lp.fourierTransformₗᵢ ℝ ℂ (((hf.comp_measurePreserving hmp).const_mul
      ((a ^ (-b) : ℝ) : ℂ)).toLp (fun t ↦ ((a ^ (-b) : ℝ) : ℂ) * f (Real.log a - t))) : ℝ → ℂ)
      =ᵐ[volume]
      fun η : ℝ ↦ ((a ^ (-b) : ℝ) : ℂ) *
        Complex.exp (↑(-2 * Real.pi * Real.log a * η) * Complex.I) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f) : ℝ → ℂ) (-η) := by
  intro hmp
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ (((Lp.memLp h).comp_measurePreserving hmp).const_mul
          ((a ^ (-b) : ℝ) : ℂ)).toLp
          (fun t ↦ ((a ^ (-b) : ℝ) : ℂ) * ((h : ℝ → ℂ) ∘ fun u ↦ Real.log a - u) t)
        map_add' := fun h₁ h₂ ↦ by
          apply Lp.ext
          have hm12 := ((Lp.memLp (h₁ + h₂)).comp_measurePreserving hmp).const_mul
            ((a ^ (-b) : ℝ) : ℂ)
          have hm1 := ((Lp.memLp h₁).comp_measurePreserving hmp).const_mul ((a ^ (-b) : ℝ) : ℂ)
          have hm2 := ((Lp.memLp h₂).comp_measurePreserving hmp).const_mul ((a ^ (-b) : ℝ) : ℂ)
          filter_upwards [hm12.coeFn_toLp, Lp.coeFn_add (hm1.toLp _) (hm2.toLp _),
            hm1.coeFn_toLp, hm2.coeFn_toLp,
            hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add h₁ h₂)]
            with t h1 h2 h3 h4 h5
          simp only [Function.comp_apply, Pi.add_apply] at h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          simp only [Function.comp_apply, h5, mul_add]
        map_smul' := fun c h ↦ by
          apply Lp.ext
          have hmc := ((Lp.memLp (c • h)).comp_measurePreserving hmp).const_mul ((a ^ (-b) : ℝ) : ℂ)
          have hm := ((Lp.memLp h).comp_measurePreserving hmp).const_mul ((a ^ (-b) : ℝ) : ℂ)
          filter_upwards [hmc.coeFn_toLp, Lp.coeFn_smul c (hm.toLp _), hm.coeFn_toLp,
            hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c h)] with t h1 h2 h3 h4
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h4
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
          simp only [Function.comp_apply, h4]
          ring }
      (a ^ (-b)) fun h ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
        have hnorm_c : ‖((a ^ (-b) : ℝ) : ℂ)‖ = a ^ (-b) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]
        have h1 : eLpNorm
            (fun t : ℝ ↦ ((a ^ (-b) : ℝ) : ℂ) * ((h : ℝ → ℂ) ∘ fun u ↦ Real.log a - u) t) 2 volume =
            ENNReal.ofReal (a ^ (-b)) *
              eLpNorm ((h : ℝ → ℂ) ∘ fun t ↦ Real.log a - t) 2 volume := by
          have hsmul := eLpNorm_const_smul ((a ^ (-b) : ℝ) : ℂ)
            ((h : ℝ → ℂ) ∘ fun t ↦ Real.log a - t) (p := 2) (μ := volume)
          rw [← ofReal_norm, hnorm_c] at hsmul
          exact hsmul
        rw [h1, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable h) hmp,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le _)]
  let modFun : ℝ → ℂ := fun η ↦ ((a ^ (-b) : ℝ) : ℂ) *
    Complex.exp (↑(-2 * Real.pi * Real.log a * η) * Complex.I)
  have hmod_norm : ∀ η : ℝ, ‖modFun η‖ = a ^ (-b) := fun η ↦ by
    dsimp only [modFun]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmod_mem : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (fun η : ℝ ↦ modFun η * h (-η)) 2 volume := fun h ↦ by
    have hneg := (Lp.memLp h).comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hmeas : AEStronglyMeasurable (fun η : ℝ ↦ modFun η * h (-η)) volume :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hneg.aestronglyMeasurable
    have hsq := (memLp_two_iff_integrable_sq_norm hneg.aestronglyMeasurable).mp hneg
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
      ((hsq.const_mul ((a ^ (-b)) ^ 2)).mono' (hmeas.norm.pow 2) (ae_of_all _ fun η ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, hmod_norm η, mul_pow]
    rfl
  let S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ (hmod_mem h).toLp (fun η ↦ modFun η * h (-η))
        map_add' := fun h₁ h₂ ↦ by
          apply Lp.ext
          filter_upwards [(hmod_mem (h₁ + h₂)).coeFn_toLp,
            Lp.coeFn_add ((hmod_mem h₁).toLp _) ((hmod_mem h₂).toLp _),
            (hmod_mem h₁).coeFn_toLp, (hmod_mem h₂).coeFn_toLp,
            (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_add h₁ h₂)] with η h1 h2 h3 h4 h5
          simp only [Function.comp_apply, Pi.add_apply] at h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, mul_add]
        map_smul' := fun c h ↦ by
          apply Lp.ext
          filter_upwards [(hmod_mem (c • h)).coeFn_toLp, Lp.coeFn_smul c ((hmod_mem h).toLp _),
            (hmod_mem h).coeFn_toLp,
            (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_smul c h)] with η h1 h2 h3 h4
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h4
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
          ring }
      (a ^ (-b)) fun h ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
        have h1 : eLpNorm (fun η : ℝ ↦ modFun η * h (-η)) 2 volume =
            ENNReal.ofReal (a ^ (-b)) * eLpNorm ((h : ℝ → ℂ) ∘ Neg.neg) 2 volume := by
          have hneg_meas : AEStronglyMeasurable ((h : ℝ → ℂ) ∘ Neg.neg) volume :=
            (Lp.aestronglyMeasurable h).comp_measurePreserving
              (Measure.measurePreserving_neg volume)
          have h2 := eLpNorm_const_smul ((a ^ (-b) : ℝ) : ℂ) ((h : ℝ → ℂ) ∘ Neg.neg) (p := 2)
            (μ := volume)
          have hnorm_c : ‖((a ^ (-b) : ℝ) : ℂ)‖ = a ^ (-b) := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]
          rw [← ofReal_norm, hnorm_c] at h2
          have heq_enorm : ∀ η : ℝ,
              ‖modFun η * h (-η)‖ₑ = ‖(((a ^ (-b) : ℝ) : ℂ) • ((h : ℝ → ℂ) ∘ Neg.neg)) η‖ₑ :=
            fun η ↦ by
              rw [← ofReal_norm, ← ofReal_norm, norm_mul, hmod_norm, Pi.smul_apply,
                Function.comp_apply, norm_smul, hnorm_c]
          have hsame : eLpNorm (fun η : ℝ ↦ modFun η * h (-η)) 2 volume =
              eLpNorm (((a ^ (-b) : ℝ) : ℂ) • ((h : ℝ → ℂ) ∘ Neg.neg)) 2 volume :=
            eLpNorm_congr_eNorm_ae (hmod_mem h).aestronglyMeasurable
              (hneg_meas.const_smul ((a ^ (-b) : ℝ) : ℂ)) (ae_of_all _ heq_enorm)
          rw [hsame]
          exact h2
        rw [h1, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable h)
          (Measure.measurePreserving_neg volume), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le _)]
  have hcomm : (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ Lp.fourierTransformₗᵢ ℝ ℂ (T h)) =
      (fun h : Lp ℂ 2 (volume : Measure ℝ) ↦ S (Lp.fourierTransformₗᵢ ℝ ℂ h)) := by
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ)
      (p := 2) (μ := volume) ENNReal.ofNat_ne_top).equalizer
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp T.continuous)
      (S.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous) ?_
    ext1 ψ
    dsimp only [Function.comp_apply]
    have hψ_int : Integrable (ψ : ℝ → ℂ) volume := ψ.integrable
    have hψ_mem : MemLp (ψ : ℝ → ℂ) 2 volume := ψ.memLp 2 volume
    have hTψ_int : Integrable (fun t : ℝ ↦ ((a ^ (-b) : ℝ) : ℂ) * ψ (Real.log a - t)) volume :=
      (hmp.integrable_comp_of_integrable hψ_int).const_mul _
    have hTψ_mem : MemLp (fun t : ℝ ↦ ((a ^ (-b) : ℝ) : ℂ) * ψ (Real.log a - t)) 2 volume :=
      (hψ_mem.comp_measurePreserving hmp).const_mul _
    have hT_eq : T (SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ) = hTψ_mem.toLp _ := by
      apply Lp.ext
      have hm_lhs := ((Lp.memLp (SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ)).comp_measurePreserving
        hmp).const_mul ((a ^ (-b) : ℝ) : ℂ)
      filter_upwards [hm_lhs.coeFn_toLp, hTψ_mem.coeFn_toLp,
        hmp.quasiMeasurePreserving.ae_eq_comp (SchwartzMap.coeFn_toLp ψ 2 volume)] with t h1 h2 h3
      simp only [Function.comp_apply] at h3
      change (hm_lhs.toLp _ : ℝ → ℂ) t = _
      rw [h1, h2]
      simp only [Function.comp_apply]
      change ((a ^ (-b) : ℝ) : ℂ) * ((ψ.toLp 2 volume : ℝ → ℂ) (Real.log a - t)) = _
      rw [h3]
    have hF_eq : Lp.fourierTransformₗᵢ ℝ ℂ (SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ) =
        (hψ_int.memLp_fourier_two hψ_mem).toLp (𝓕 (ψ : ℝ → ℂ)) := by
      have hcoe : SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ = hψ_mem.toLp ψ := by
        apply Lp.ext
        exact (SchwartzMap.coeFn_toLp ψ 2 volume).trans hψ_mem.coeFn_toLp.symm
      rw [hcoe]
      apply Lp.ext
      exact (hψ_int.coeFn_fourier_toLp hψ_mem).trans
        (hψ_int.memLp_fourier_two hψ_mem).coeFn_toLp.symm
    rw [hT_eq, hF_eq]
    apply Lp.ext
    let Fψ : Lp ℂ 2 (volume : Measure ℝ) := (hψ_int.memLp_fourier_two hψ_mem).toLp (𝓕 (ψ : ℝ → ℂ))
    filter_upwards [hTψ_int.coeFn_fourier_toLp hTψ_mem, (hmod_mem Fψ).coeFn_toLp,
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        (hψ_int.memLp_fourier_two hψ_mem).coeFn_toLp] with η h1 h2 h3
    simp only [Function.comp_apply] at h3
    have h1' : (Lp.fourierTransformₗᵢ ℝ ℂ (hTψ_mem.toLp _) : ℝ → ℂ) η =
        𝓕 (fun t : ℝ ↦ ((a ^ (-b) : ℝ) : ℂ) * ψ (Real.log a - t)) η := h1
    change (Lp.fourierTransformₗᵢ ℝ ℂ (hTψ_mem.toLp _) : ℝ → ℂ) η =
      ((hmod_mem Fψ).toLp _ : ℝ → ℂ) η
    rw [h1', h2]
    have h3' : (Fψ : ℝ → ℂ) (-η) = 𝓕 (ψ : ℝ → ℂ) (-η) := h3
    rw [h3', Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    rw [← integral_sub_left_eq_self (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) •
        (((a ^ (-b) : ℝ) : ℂ) * ψ (Real.log a - t))) volume (Real.log a)]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [sub_sub_cancel, smul_eq_mul, modFun]
    have hexp : Complex.exp (↑(-2 * Real.pi * (Real.log a - u) * η) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * Real.log a * η) * Complex.I) *
          Complex.exp (↑(-2 * Real.pi * u * -η) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    ring
  have hT_f : T (hf.toLp f) = ((hf.comp_measurePreserving hmp).const_mul
      ((a ^ (-b) : ℝ) : ℂ)).toLp (fun t ↦ ((a ^ (-b) : ℝ) : ℂ) * f (Real.log a - t)) := by
    apply Lp.ext
    have hm_lhs := ((Lp.memLp (hf.toLp f)).comp_measurePreserving hmp).const_mul
      ((a ^ (-b) : ℝ) : ℂ)
    have hm_rhs := (hf.comp_measurePreserving hmp).const_mul ((a ^ (-b) : ℝ) : ℂ)
    filter_upwards [hm_lhs.coeFn_toLp, hm_rhs.coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with t h1 h2 h3
    simp only [Function.comp_apply] at h3
    change (hm_lhs.toLp _ : ℝ → ℂ) t = (hm_rhs.toLp _ : ℝ → ℂ) t
    rw [h1, h2]
    simp only [Function.comp_apply, h3]
  have happly : Lp.fourierTransformₗᵢ ℝ ℂ (T (hf.toLp f)) =
      S (Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f)) := congrFun hcomm (hf.toLp f)
  rw [hT_f] at happly
  rw [happly]
  exact (hmod_mem _).coeFn_toLp

/-- Helper for converse Paley–Wiener: if $\Phi \in \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ ($a > 1$)
and $\Psi_a \in H^{2N, 2}(\mathbb{C}_{< b})$ represents $s \mapsto a^s \Phi(s)$ on
$\mathbb{C}_{< b}$, then $\Psi_a.\mathrm{toLogPolyLp}$ vanishes almost everywhere on
$(\log a, \infty)$. -/
private lemma toLogPoly_ae_zero_Ioi_log_of_isInPaleyWienerBLine {b : ℝ} {N : ℕ} {a : ℝ}
    (ha : 1 < a) {Φ : ℂ → ℂ} (hΦ : IsInPaleyWienerBLine b N a Φ)
    {Ψa : LeftHalfPlaneHardySobolev b N}
    (hΨa_rep : ∀ s : ℂ, s.re < b → ((a : ℂ) ^ s) * Φ s = leftHalfPlaneHardySobolevExt Ψa s) :
    ∀ᵐ τ ∂volume, Real.log a < τ → (Ψa.1.toLogPolyLp : ℝ → ℂ) τ = 0 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hΦ_cont : Continuous Φ := hΦ.1.continuous
  obtain ⟨G₀, hG₀_hardy, hG₀_eq⟩ := hΦ.2.1.2 0 (Nat.zero_le N)
  obtain ⟨σR, hσR_mem, hσR_rep, _, hσR_bdry, _⟩ := Complex.paleyWiener_converse hG₀_hardy
  have hleft := isInLeftHalfPlaneHardySobolev_cpow_mul_of_isInPaleyWienerBLine ha hΦ
  obtain ⟨GL₀, hGL₀_hardy, hGL₀_eq⟩ := hleft.2 0 (Nat.zero_le N)
  obtain ⟨σL, hσL_mem, hσL_rep, _, hσL_bdry, _⟩ := Complex.paleyWiener_converse hGL₀_hardy
  have hG₀_bdry : ∀ᵐ y : ℝ, G₀ (Complex.I * (y : ℂ)) = Φ ((b : ℂ) + Complex.I * (y : ℂ)) :=
    hardy_boundary_eq_of_continuous hG₀_hardy (hΦ_cont.comp (continuous_const.add continuous_id))
      fun z hz ↦ by simpa [iteratedDeriv_zero] using (hG₀_eq z hz).symm
  have hΦ_a_cont : Continuous (fun s : ℂ ↦ ((a : ℂ) ^ s) * Φ s) :=
    (Continuous.cpow continuous_const continuous_id
      (fun _ ↦ Or.inl (by simpa using ha0))).mul hΦ_cont
  have hGL₀_bdry : ∀ᵐ y : ℝ,
      GL₀ (Complex.I * (y : ℂ)) =
        ((a : ℂ) ^ ((b : ℂ) - Complex.I * (y : ℂ))) * Φ ((b : ℂ) - Complex.I * (y : ℂ)) :=
    hardy_boundary_eq_of_continuous hGL₀_hardy (hΦ_a_cont.comp (continuous_const.sub continuous_id))
      fun z hz ↦ by simpa [iteratedDeriv_zero] using (hGL₀_eq z hz).symm
  let fR : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) σR
  have hfR_mem : MemLp fR 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσR_mem
  let fL : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) σL
  have hfL_mem : MemLp fL 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσL_mem
  let fL_rev : ℝ → ℂ := fun t ↦ ((a ^ (-b) : ℝ) : ℂ) * fL (Real.log a - t)
  have hmp_rev : MeasurePreserving (fun t : ℝ ↦ Real.log a - t) volume volume :=
    Measure.measurePreserving_sub_left volume (Real.log a)
  have hfL_rev_mem : MemLp fL_rev 2 volume :=
    (hfL_mem.comp_measurePreserving hmp_rev).const_mul ((a ^ (-b) : ℝ) : ℂ)
  have hfourier_rev := fourier_reflect_shift_L2 (b := b) ha0 hfL_mem
  have hfourier_eq : Lp.fourierTransformₗᵢ ℝ ℂ (hfL_rev_mem.toLp fL_rev) =
      Lp.fourierTransformₗᵢ ℝ ℂ (hfR_mem.toLp fR) := by
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hqmp : QuasiMeasurePreserving (fun η : ℝ ↦ (2 * Real.pi) * η) volume volume :=
      ⟨by fun_prop, by
        have h1 : (fun η : ℝ ↦ (2 * Real.pi) * η) = (fun η : ℝ ↦ (2 * Real.pi) • η) := by
          ext η; simp [smul_eq_mul]
        rw [h1, Measure.map_addHaar_smul volume h2pi_ne]
        exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    have hqmp_neg : QuasiMeasurePreserving (fun η : ℝ ↦ -(2 * Real.pi) * η) volume volume :=
      ⟨by fun_prop, by
        have h1 : (fun η : ℝ ↦ -(2 * Real.pi) * η) = (fun η : ℝ ↦ (-(2 * Real.pi)) • η) := by
          ext η; simp [smul_eq_mul]
        rw [h1, Measure.map_addHaar_smul volume (neg_ne_zero.mpr h2pi_ne)]
        exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    apply Lp.ext
    filter_upwards [hfourier_rev, hqmp.ae_eq_comp hG₀_bdry, hqmp.ae_eq_comp hσR_bdry,
      hqmp_neg.ae_eq_comp hGL₀_bdry, hqmp_neg.ae_eq_comp hσL_bdry] with η hrev hGR hPR hGL hPL
    simp only [Function.comp_apply] at hGR hPR hGL hPL
    have hFR_eval : (Lp.fourierTransformₗᵢ ℝ ℂ (hfR_mem.toLp fR) : ℝ → ℂ) η =
        Φ ((b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
      have h1 := hGR.symm.trans hPR
      rw [Complex.halfPlaneLaplaceExt_imagAxisParam,
        halfPlaneLaplaceBoundary_eq_fourier hσR_mem] at h1
      have hdiv : (2 * Real.pi * η) / (2 * Real.pi) = η := by field_simp [h2pi_ne]
      rw [hdiv] at h1
      exact h1.symm
    have hFL_eval : (Lp.fourierTransformₗᵢ ℝ ℂ (hfL_mem.toLp fL) : ℝ → ℂ) (-η) =
        ((a : ℂ) ^ ((b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ))) *
          Φ ((b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
      have h1 := hGL.symm.trans hPL
      rw [Complex.halfPlaneLaplaceExt_imagAxisParam,
        halfPlaneLaplaceBoundary_eq_fourier hσL_mem] at h1
      have hdiv : (-(2 * Real.pi) * η) / (2 * Real.pi) = -η := by field_simp [h2pi_ne]
      rw [hdiv] at h1
      have harg : (b : ℂ) - Complex.I * ((-(2 * Real.pi) * η : ℝ) : ℂ) =
          (b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) := by push_cast; ring
      rw [harg] at h1
      exact h1.symm
    rw [hrev, hFL_eval, hFR_eval]
    have hcpow : (a : ℂ) ^ ((b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) =
        ((a ^ b : ℝ) : ℂ) * Complex.exp (↑(2 * Real.pi * Real.log a * η) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
        ← Complex.ofReal_log ha0.le, Real.rpow_def_of_pos ha0, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hcpow]
    have hcancel1 : ((a ^ (-b) : ℝ) : ℂ) * ((a ^ b : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ha0, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    have hcancel2 : Complex.exp (↑(-2 * Real.pi * Real.log a * η) * Complex.I) *
        Complex.exp (↑(2 * Real.pi * Real.log a * η) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h0 : (↑(-2 * Real.pi * Real.log a * η) * Complex.I +
          ↑(2 * Real.pi * Real.log a * η) * Complex.I : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    calc
      ((a ^ (-b) : ℝ) : ℂ) * Complex.exp (↑(-2 * Real.pi * Real.log a * η) * Complex.I) *
          (((a ^ b : ℝ) : ℂ) * Complex.exp (↑(2 * Real.pi * Real.log a * η) * Complex.I) *
            Φ ((b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)))
          = (((a ^ (-b) : ℝ) : ℂ) * ((a ^ b : ℝ) : ℂ)) *
              (Complex.exp (↑(-2 * Real.pi * Real.log a * η) * Complex.I) *
                Complex.exp (↑(2 * Real.pi * Real.log a * η) * Complex.I)) *
              Φ ((b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by ring
      _ = Φ ((b : ℂ) + Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
          rw [hcancel1, hcancel2, one_mul, one_mul]
  have hf_eq : fL_rev =ᵐ[volume] fR := by
    have hlp_eq := (Lp.fourierTransformₗᵢ ℝ ℂ).injective hfourier_eq
    have hae : (hfL_rev_mem.toLp fL_rev : ℝ → ℂ) =ᵐ[volume] (hfR_mem.toLp fR : ℝ → ℂ) := by
      rw [hlp_eq]
    exact hfL_rev_mem.coeFn_toLp.symm.trans (hae.trans hfR_mem.coeFn_toLp)
  have hσL_zero_gt : ∀ᵐ τ ∂volume, Real.log a < τ → σL τ = 0 := by
    filter_upwards [hmp_rev.quasiMeasurePreserving.ae_eq_comp hf_eq] with τ hτ hgt
    simp only [Function.comp_apply, fL_rev, fL, fR] at hτ
    have hsub_neg : Real.log a - τ < 0 := by linarith
    have hτ_pos : 0 < τ := hlog_pos.trans hgt
    rw [sub_sub_cancel, indicator_of_mem hτ_pos, indicator_of_notMem (not_lt.mpr hsub_neg.le)] at hτ
    have hne : ((a ^ (-b) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha0 _).ne'
    exact (mul_eq_zero.mp hτ).resolve_left hne
  have hΨa_eq_σL : (Ψa.1.toLogPolyLp : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] σL := by
    have hmem_Ψ : MemLp (Ψa.1.toLogPolyLp : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      ((memLp_pow_mul_of_memLp_logPolyMeasure (Lp.memLp Ψa.1.toLogPolyLp) (Nat.zero_le N)).ae_eq
        (ae_of_all _ fun ξ ↦ by simp)).restrict (Ioi (0 : ℝ))
    refine Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq hmem_Ψ hσL_mem fun z hz ↦ ?_
    have hz0 : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    have hs : ((b : ℂ) - z).re < b := by simp [hz0]
    have h1 := hΨa_rep ((b : ℂ) - z) hs
    have h2 := hGL₀_eq z hz
    rw [iteratedDeriv_zero] at h2
    have h3 := hσL_rep z hz
    rw [leftHalfPlaneHardySobolevExt_of_re_lt Ψa hs, sub_sub_cancel] at h1
    exact h1.symm.trans (h2.trans h3)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hΨa_eq_σL, hσL_zero_gt] with τ hτ1 hτ2 hgt
  rw [hτ1 (hlog_pos.trans hgt), hτ2 hgt]

/-- Injectivity of the entire Mellin transform `intervalMellinEntire a` on
$M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$ ($a > 1$). -/
theorem intervalMellinEntire_injective {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a) :
    Function.Injective (intervalMellinEntire (b := b) (N := N) a) := fun u' u hEq ↦ by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hdiff_zero : ∀ s : ℂ, intervalMellinEntire a (u' - u) s = 0 := fun s ↦ by
    have hsub_ae : (fun ξ : ℝ ↦ ((u' - u).1 : ℝ → ℂ) (Real.exp ξ))
        =ᵐ[volume.restrict (Icc (-Real.log a) 0)]
        fun ξ : ℝ ↦ (u'.1 : ℝ → ℂ) (Real.exp ξ) - (u.1 : ℝ → ℂ) (Real.exp ξ) :=
      ae_restrict_of_ae ((volume_ac_logPolyMeasure N).ae_eq
        (ae_comp_exp_of_ae_bLineSobolev (Lp.coeFn_sub u'.1 u.1)))
    have h1 := memLp_comp_exp_Icc_of_intervalSubmodule u'
    have h2 := memLp_comp_exp_Icc_of_intervalSubmodule u
    let μI : Measure ℝ := volume.restrict (Icc (-Real.log a) 0)
    have : IsFiniteMeasure μI :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have hce : ContinuousOn (fun ξ : ℝ ↦ Complex.exp (s * (ξ : ℂ))) (Icc (-Real.log a) 0) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hce
    have hi : ∀ v : bLineSobolevIntervalSubmodule b N a, Integrable
        (fun ξ : ℝ ↦ (v.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) μI := fun v ↦ by
      have hv := memLp_comp_exp_Icc_of_intervalSubmodule v
      refine ((hv.integrable one_le_two).norm.const_mul (max M 0)).mono'
        (hv.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_left M 0)) (norm_nonneg _)
    rw [intervalMellinEntire_def]
    have hcongr_sub : ∫ ξ in Icc (-Real.log a) 0,
        ((u' - u).1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) =
        ∫ ξ in Icc (-Real.log a) 0,
          ((u'.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ)) -
            (u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) :=
      integral_congr_ae (hsub_ae.mono fun ξ hξ ↦ by
        dsimp only at hξ ⊢
        rw [hξ, sub_mul])
    rw [hcongr_sub, integral_sub (hi u') (hi u)]
    change intervalMellinEntire a u' s - intervalMellinEntire a u s = 0
    rw [congrFun hEq s, sub_self]
  let σd : ℝ → ℂ := Set.indicator (Ioc 0 (Real.log a))
    (fun t : ℝ ↦ ((u' - u).1 : ℝ → ℂ) (Real.exp (-t)))
  have hσd_mem : MemLp σd 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have hd_neg := (memLp_comp_exp_Icc_of_intervalSubmodule (u' - u)).comp_measurePreserving
      (measurePreserving_neg_Icc (Real.log a))
    have hind := (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
      (hd_neg.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    exact hind.restrict (Ioi (0 : ℝ))
  have hσd_lap0 : ∀ w : ℝ, 0 < w → Complex.halfPlaneLaplace σd (w : ℂ) = 0 := fun w _ ↦ by
    rw [Complex.halfPlaneLaplace_def, integral_Ioi_indicator_Ioc_mul,
      ← intervalIntegral.integral_of_le hlog_pos.le]
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.log a)
      (f := fun x : ℝ ↦ ((u' - u).1 : ℝ → ℂ) (Real.exp x) * Complex.exp ((w : ℂ) * (x : ℂ)))
    rw [neg_zero] at hneg
    have hcongr : ∫ t in (0 : ℝ)..Real.log a,
        ((u' - u).1 : ℝ → ℂ) (Real.exp (-t)) * Complex.exp (-(w : ℂ) * (t : ℂ)) =
        ∫ t in (0 : ℝ)..Real.log a,
          ((u' - u).1 : ℝ → ℂ) (Real.exp (-t)) * Complex.exp ((w : ℂ) * ((-t : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [neg_mul, mul_neg]
    rw [hcongr, hneg, intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact hdiff_zero (w : ℂ)
  have hσd_zero := Complex.ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero hσd_mem hσd_lap0
  have hzero_Ioo : ∀ᵐ ξ : ℝ ∂volume, ξ ∈ Ioo (-Real.log a) 0 →
      ((u' - u).1 : ℝ → ℂ) (Real.exp ξ) = 0 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hcomp := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioi).mp hσd_zero)
    filter_upwards [hcomp] with ξ hξ hmem
    have hneg_pos : 0 < -ξ := neg_pos.mpr hmem.2
    have hneg_mem : -ξ ∈ Ioc 0 (Real.log a) := ⟨hneg_pos, by linarith [hmem.1]⟩
    have h0 : σd (-ξ) = 0 := hξ hneg_pos
    simpa [σd, indicator_of_mem hneg_mem] using h0
  apply Subtype.ext
  apply (bLineSobolevLogEquiv b N).injective
  apply Lp.ext
  have hac_lp_vol : logPolyMeasure N ≪ volume := by
    rw [logPolyMeasure_def]; exact withDensity_absolutelyContinuous volume _
  have hu'_supp := (mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl _).mp u'.2
  have hu_supp := (mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl _).mp u.2
  have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
  have hne_log : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ -Real.log a := by rw [ae_iff]; simp
  filter_upwards [coeFn_bLineSobolevLogEquiv b N u'.1, coeFn_bLineSobolevLogEquiv b N u.1,
    ae_comp_exp_of_ae_bLineSobolev hu'_supp, ae_comp_exp_of_ae_bLineSobolev hu_supp,
    ae_comp_exp_of_ae_bLineSobolev (Lp.coeFn_sub u'.1 u.1),
    hac_lp_vol.ae_le hzero_Ioo, hac_lp_vol.ae_le hne0, hac_lp_vol.ae_le hne_log] with
    ξ h1 h2 hs1 hs2 hsub hz hξ0 hξa
  rw [h1, h2]
  by_cases hmem : ξ ∈ Ioo (-Real.log a) 0
  · have hd : ((u'.1 - u.1 : BLineSobolevSpace b N) : ℝ → ℂ) (Real.exp ξ) = 0 := hz hmem
    rw [hsub, Pi.sub_apply, sub_eq_zero] at hd
    rw [hd]
  · have hnot : Real.exp ξ ∉ Icc a⁻¹ 1 := fun hcc ↦ hmem <| by
      have hcc' := mem_Icc_neg_log_zero_of_exp_mem_Icc ha0 hcc
      exact ⟨lt_of_le_of_ne hcc'.1 hξa.symm, lt_of_le_of_ne hcc'.2 hξ0⟩
    rw [hs1 hnot, hs2 hnot]

/-- **Converse Paley–Wiener theorem on $[1/a, 1]$**: every entire function
$\Phi \in \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ ($a > 1$) is the entire Mellin transform of a
unique $u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem exists_intervalSubmodule_of_isInPaleyWienerBLine {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    {Φ : ℂ → ℂ} (hΦ : IsInPaleyWienerBLine b N a Φ) :
    ∃! u : bLineSobolevIntervalSubmodule b N a,
      ∀ s : ℂ, Φ s = intervalMellinEntire a u s := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  obtain ⟨Ψa, hΨa_rep, _⟩ := exists_leftHalfPlaneHardySobolev_of_isIn
    (isInLeftHalfPlaneHardySobolev_cpow_mul_of_isInPaleyWienerBLine ha hΦ)
  have hΨa_zero_gt := toLogPoly_ae_zero_Ioi_log_of_isInPaleyWienerBLine ha hΦ hΨa_rep
  let gu : ℝ → ℂ := Set.indicator (Ioo (-Real.log a) 0)
    (fun ξ : ℝ ↦ ((a ^ (-b) : ℝ) : ℂ) * (Ψa.1.toLogPolyLp : ℝ → ℂ) (ξ + Real.log a))
  have hgu_log : MemLp gu 2 (logPolyMeasure N) := by
    have hmp : MeasurePreserving (fun ξ : ℝ ↦ ξ + Real.log a) volume volume :=
      measurePreserving_add_right volume (Real.log a)
    have hΨ_vol : MemLp (Ψa.1.toLogPolyLp : ℝ → ℂ) 2 volume :=
      (memLp_pow_mul_of_memLp_logPolyMeasure (Lp.memLp Ψa.1.toLogPolyLp) (Nat.zero_le N)).ae_eq
        (ae_of_all _ fun ξ ↦ by simp)
    have hgu_vol : MemLp gu 2 volume :=
      ((hΨ_vol.comp_measurePreserving hmp).const_mul ((a ^ (-b) : ℝ) : ℂ)).indicator
        measurableSet_Ioo.nullMeasurableSet
    have hac_lp_vol : logPolyMeasure N ≪ volume := by
      rw [logPolyMeasure_def]; exact withDensity_absolutelyContinuous volume _
    refine (memLp_two_iff_integrable_sq_norm
      (hgu_vol.aestronglyMeasurable.mono_ac hac_lp_vol)).mpr ?_
    have hmw : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
      ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
    rw [logPolyMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmw.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_logPolyWeight N).continuousOn (s := Icc (-Real.log a) 0)
    have hsq := (memLp_two_iff_integrable_sq_norm hgu_vol.aestronglyMeasurable).mp hgu_vol
    refine (hsq.const_mul (max Mw 0)).mono'
      (((continuous_logPolyWeight N).aestronglyMeasurable.mul
        (hgu_vol.aestronglyMeasurable.norm.pow 2)).congr (ae_of_all _ fun ξ ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
            ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ)]))
      (ae_of_all _ fun ξ ↦ ?_)
    rw [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ),
      Real.norm_of_nonneg (mul_nonneg (logPolyWeight_nonneg N ξ) (sq_nonneg _))]
    by_cases hξ : ξ ∈ Ioo (-Real.log a) 0
    · exact mul_le_mul_of_nonneg_right
        (((le_abs_self _).trans (by
          simpa [Real.norm_eq_abs] using hMw ξ (Ioo_subset_Icc_self hξ))).trans
          (le_max_left Mw 0)) (sq_nonneg _)
    · simp [gu, indicator_of_notMem hξ]
  let gLp : Lp ℂ 2 (logPolyMeasure N) := hgu_log.toLp gu
  let u_raw : BLineSobolevSpace b N := (bLineSobolevLogEquiv b N).symm gLp
  have hu_mem : u_raw ∈ bLineSobolevIntervalSubmodule b N a := by
    rw [mem_bLineSobolevIntervalSubmodule_iff_ae_zero_compl]
    have h1 := coeFn_bLineSobolevLogEquiv_symm b N gLp
    have h2 := ae_comp_log_of_ae_logPoly (b := b) (N := N) hgu_log.coeFn_toLp
    filter_upwards [h1, h2, ae_pos_bLinePolyMeasure b N] with t ht1 ht2 htpos hnot
    rw [ht1, ite_eq_left_iff.mpr (fun h ↦ (h htpos).elim), ht2]
    have hnot_Ioo : Real.log t ∉ Ioo (-Real.log a) 0 := by
      intro hmem
      apply hnot
      refine ⟨?_, ?_⟩
      · have := Real.exp_le_exp.mpr hmem.1.le
        rwa [Real.exp_neg, Real.exp_log ha0, Real.exp_log htpos] at this
      · have := Real.exp_le_exp.mpr hmem.2.le
        rwa [Real.exp_zero, Real.exp_log htpos] at this
    simp [gu, indicator_of_notMem hnot_Ioo]
  let u : bLineSobolevIntervalSubmodule b N a := ⟨u_raw, hu_mem⟩
  have hu_exp : (fun ξ : ℝ ↦ (u.1 : ℝ → ℂ) (Real.exp ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((Real.exp (-b * ξ) : ℝ) : ℂ) * gu ξ := by
    have h1 : (fun ξ : ℝ ↦ ((bLineSobolevLogEquiv b N u_raw : ℝ → ℂ) ξ)) =ᵐ[logPolyMeasure N]
        fun ξ : ℝ ↦ ((Real.exp (b * ξ) : ℝ) : ℂ) * (u_raw : ℝ → ℂ) (Real.exp ξ) :=
      coeFn_bLineSobolevLogEquiv b N u_raw
    have h2 : (bLineSobolevLogEquiv b N u_raw : ℝ → ℂ) =ᵐ[logPolyMeasure N] gu := by
      have heq : bLineSobolevLogEquiv b N u_raw = gLp :=
        (bLineSobolevLogEquiv b N).apply_symm_apply gLp
      rw [heq]
      exact hgu_log.coeFn_toLp
    filter_upwards [(volume_ac_logPolyMeasure N).ae_eq h1,
      (volume_ac_logPolyMeasure N).ae_eq h2] with ξ hξ1 hξ2
    change (u_raw : ℝ → ℂ) (Real.exp ξ) = _
    have hmul : ((Real.exp (b * ξ) : ℝ) : ℂ) * (u_raw : ℝ → ℂ) (Real.exp ξ) = gu ξ :=
      hξ1.symm.trans hξ2
    have hinv : ((Real.exp (-b * ξ) : ℝ) : ℂ) * ((Real.exp (b * ξ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show -b * ξ + b * ξ = 0 by ring, Real.exp_zero,
        Complex.ofReal_one]
    calc
      (u_raw : ℝ → ℂ) (Real.exp ξ)
          = 1 * (u_raw : ℝ → ℂ) (Real.exp ξ) := (one_mul _).symm
      _ = ((Real.exp (-b * ξ) : ℝ) : ℂ) *
            (((Real.exp (b * ξ) : ℝ) : ℂ) * (u_raw : ℝ → ℂ) (Real.exp ξ)) := by
          rw [← mul_assoc, hinv]
      _ = ((Real.exp (-b * ξ) : ℝ) : ℂ) * gu ξ := by rw [hmul]
  have hrep_left : ∀ s : ℂ, s.re < b → Φ s = intervalMellinEntire a u s := by
    intro s hs
    have hΨ := hΨa_rep s hs
    rw [leftHalfPlaneHardySobolevExt_of_re_lt Ψa hs, Complex.halfPlaneLaplace_def] at hΨ
    have hΨ_int : ∫ τ in Ioi (0 : ℝ), (Ψa.1.toLogPolyLp : ℝ → ℂ) τ *
        Complex.exp (-((b : ℂ) - s) * (τ : ℂ)) =
        ∫ τ in Ioo 0 (Real.log a), (Ψa.1.toLogPolyLp : ℝ → ℂ) τ *
          Complex.exp (-((b : ℂ) - s) * (τ : ℂ)) := by
      have hsub : Ioo 0 (Real.log a) ⊆ Ioi (0 : ℝ) := fun _ h ↦ h.1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hne_log : ∀ᵐ τ : ℝ ∂volume, τ ≠ Real.log a := by rw [ae_iff]; simp
      filter_upwards [hΨa_zero_gt, hne_log] with τ hτ_zero hτlog
      by_cases hmem : τ ∈ Ioo 0 (Real.log a)
      · rw [indicator_of_mem (hsub hmem), indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        by_cases hpos : τ ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hpos]
          have hgt : Real.log a < τ := by
            have hge : Real.log a ≤ τ := by
              by_contra hlt
              exact hmem ⟨hpos, not_le.mp hlt⟩
            exact lt_of_le_of_ne hge hτlog.symm
          rw [hτ_zero hgt, zero_mul]
        · rw [indicator_of_notMem hpos]
    rw [hΨ_int] at hΨ
    have ha_ne : (a : ℂ) ^ s ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne')]
      exact Complex.exp_ne_zero _
    apply mul_left_cancel₀ ha_ne
    rw [hΨ, intervalMellinEntire_def, ← integral_const_mul,
      MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hcongr : ∫ ξ in Ioo (-Real.log a) 0,
        (a : ℂ) ^ s * ((u.1 : ℝ → ℂ) (Real.exp ξ) * Complex.exp (s * (ξ : ℂ))) =
        ∫ ξ in Ioo (-Real.log a) 0,
          (Ψa.1.toLogPolyLp : ℝ → ℂ) (ξ + Real.log a) *
            Complex.exp (-((b : ℂ) - s) * ((ξ + Real.log a : ℝ) : ℂ)) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hu_exp] with ξ hξ hmem
      have hgu_eq : gu ξ =
          ((a ^ (-b) : ℝ) : ℂ) * (Ψa.1.toLogPolyLp : ℝ → ℂ) (ξ + Real.log a) := by
        simp only [gu, indicator_of_mem hmem]
      rw [hξ, hgu_eq]
      have hcpow_s : (a : ℂ) ^ s = Complex.exp (s * (Real.log a : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha0.ne'),
          ← Complex.ofReal_log ha0.le, mul_comm]
      have hcpow_b : ((a ^ (-b) : ℝ) : ℂ) = Complex.exp (-(b : ℂ) * (Real.log a : ℂ)) := by
        rw [Real.rpow_def_of_pos ha0, Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hcpow_s, hcpow_b, Complex.ofReal_exp]
      have hexp_sum : Complex.exp (s * (Real.log a : ℂ)) * Complex.exp ((-b * ξ : ℝ) : ℂ) *
          Complex.exp (-(b : ℂ) * (Real.log a : ℂ)) * Complex.exp (s * (ξ : ℂ)) =
          Complex.exp (-((b : ℂ) - s) * ((ξ + Real.log a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [← hexp_sum]; ring
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlog_pos.le,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun τ : ℝ ↦ (Ψa.1.toLogPolyLp : ℝ → ℂ) τ * Complex.exp (-((b : ℂ) - s) * (τ : ℂ)))
      (Real.log a) (a := -Real.log a) (b := 0)
    simpa [neg_add_cancel, zero_add] using hshift.symm
  have hrep_all : ∀ s : ℂ, Φ s = intervalMellinEntire a u s := by
    have hA1 : AnalyticOnNhd ℂ Φ Set.univ := hΦ.1.differentiableOn.analyticOnNhd isOpen_univ
    have hA2 : AnalyticOnNhd ℂ (intervalMellinEntire a u) Set.univ :=
      (differentiable_intervalMellinEntire ha u).differentiableOn.analyticOnNhd isOpen_univ
    have hopen : IsOpen {s : ℂ | s.re < b} := isOpen_lt Complex.continuous_re continuous_const
    have hz0 : ((b - 1 : ℝ) : ℂ) ∈ {s : ℂ | s.re < b} := by simp
    have hev : Φ =ᶠ[𝓝 ((b - 1 : ℝ) : ℂ)] intervalMellinEntire a u := by
      filter_upwards [hopen.mem_nhds hz0] with w hw
      exact hrep_left w hw
    intro s
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 isPreconnected_univ (mem_univ _) hev
      (mem_univ s)
  exact ⟨u, hrep_all, fun u' hu' ↦
    intervalMellinEntire_injective ha (funext fun s ↦ (hu' s).symm.trans (hrep_all s))⟩

/-- The bundled $b$-line Paley–Wiener Hilbert space $\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$
of weight $a > 1$, realized as the closed subspace of $\mathrm{HS}_b^{2N, 2}(\mathbb{C})$
consisting of Mellin transforms of elements of $M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
def PaleyWienerBLine (b : ℝ) (N : ℕ) (a : ℝ) : Submodule ℂ (BLineHardySobolev b N) :=
  (bLineSobolevIntervalSubmodule b N a).map (bLineMellinEquiv b N).toLinearMap

/-- Definitional unfolding of `PaleyWienerBLine b N a`. -/
theorem paleyWienerBLine_def (b : ℝ) (N : ℕ) (a : ℝ) :
    PaleyWienerBLine b N a =
      (bLineSobolevIntervalSubmodule b N a).map (bLineMellinEquiv b N).toLinearMap := rfl

/-- `PaleyWienerBLine b N a` is a closed subspace of `BLineHardySobolev b N`. -/
theorem isClosed_paleyWienerBLine (b : ℝ) (N : ℕ) (a : ℝ) :
    IsClosed (PaleyWienerBLine b N a : Set (BLineHardySobolev b N)) := by
  have heq : (PaleyWienerBLine b N a : Set (BLineHardySobolev b N)) =
      (bLineMellinEquiv b N).toHomeomorph ''
        (bLineSobolevIntervalSubmodule b N a : Set (BLineSobolevSpace b N)) := rfl
  rw [heq, (bLineMellinEquiv b N).toHomeomorph.isClosed_image, bLineSobolevIntervalSubmodule_def]
  exact isClosed_bLineSobolevSupportSubmodule b N measurableSet_Icc

/-- Linear isometric isomorphism
$M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0}) \simeq_{\ell i} \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$
induced by the Mellin transform. -/
def mellinPaleyWienerEquiv (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineSobolevIntervalSubmodule b N a ≃ₗᵢ[ℂ] PaleyWienerBLine b N a where
  toFun u := ⟨bLineMellinEquiv b N u.1, ⟨u.1, u.2, rfl⟩⟩
  invFun Φ := ⟨(bLineMellinEquiv b N).symm Φ.1, by
    rcases Φ.2 with ⟨u, hu, hueq⟩
    simpa [← hueq] using hu⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv u := Subtype.ext ((bLineMellinEquiv b N).symm_apply_apply u.1)
  right_inv Φ := Subtype.ext ((bLineMellinEquiv b N).apply_symm_apply Φ.1)
  norm_map' u := (bLineMellinEquiv b N).norm_map u.1

/-- **Boundary-trace compatibility for derivatives on the $b$-line**: for every $a > 1$,
$u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$, and $0 \le k \le N$, the $k$-th derivative
component of `mellinPaleyWienerEquiv b N a u` agrees almost everywhere on the $b$-line with
$y \mapsto (\partial_s^k \mathcal{M}(u))(b + i y)$. -/
theorem coeFn_mellinPaleyWienerEquiv_derivLp {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : bLineSobolevIntervalSubmodule b N a) (k : Fin (N + 1)) :
    ((mellinPaleyWienerEquiv b N a u).1.derivLp k : ℝ → ℂ) =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦
        iteratedDeriv (k : ℕ) (intervalMellinEntire a u) ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let gk : ℝ → ℂ := Set.indicator (Icc (-Real.log a) 0)
    (fun ξ : ℝ ↦ ((ξ : ℂ) ^ (k : ℕ)) * (((Real.exp (b * ξ) : ℝ) : ℂ) *
      (u.1 : ℝ → ℂ) (Real.exp ξ)))
  have hinv_ae : (bLineFourierEquiv.symm ((mellinPaleyWienerEquiv b N a u).1.derivLp k) : ℝ → ℂ)
      =ᵐ[volume] gk := by
    have h1 := (mellinPaleyWienerEquiv b N a u).1.fourierInv_derivLp k
    have hcoe_lp : ((mellinPaleyWienerEquiv b N a u).1.toLogPolyLp : ℝ → ℂ) =ᵐ[volume]
        (bLineFourierEquiv.symm (mellinPaleyWienerEquiv b N a u).1.toLp : ℝ → ℂ) :=
      (volume_ac_logPolyMeasure N).ae_eq
        (mellinPaleyWienerEquiv b N a u).1.memLp_fourierInv_logPolyMeasure.coeFn_toLp
    have hlog_eq : (mellinPaleyWienerEquiv b N a u).1.toLogPolyLp = bLineSobolevLogEquiv b N u.1 :=
      toLogPolyLp_bLineMellinEquiv b N u.1
    rw [hlog_eq] at hcoe_lp
    have hlog_coe := (volume_ac_logPolyMeasure N).ae_eq (coeFn_bLineSobolevLogEquiv b N u.1)
    have hu_supp := (mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl _).mp u.2
    have hpull := (volume_ac_logPolyMeasure N).ae_le (ae_comp_exp_of_ae_bLineSobolev hu_supp)
    filter_upwards [h1, hcoe_lp, hlog_coe, hpull] with ξ hξ1 hξ2 hξ3 hξ4
    rw [hξ1, ← hξ2, hξ3]
    by_cases hmem : ξ ∈ Icc (-Real.log a) 0
    · simp only [gk, indicator_of_mem hmem]
    · simp only [gk, indicator_of_notMem hmem]
      rw [hξ4 (notMem_Icc_inv_one_of_notMem_Icc_log ha0 hmem), mul_zero, mul_zero]
  have hgk_mem : MemLp gk 2 volume :=
    (Lp.memLp (bLineFourierEquiv.symm ((mellinPaleyWienerEquiv b N a u).1.derivLp k))).ae_eq hinv_ae
  have hgk_int : Integrable gk volume := by
    have : IsFiniteMeasure (volume.restrict (Icc (-Real.log a) 0)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have hIcc : IntegrableOn gk (Icc (-Real.log a) 0) volume :=
      (hgk_mem.restrict (Icc (-Real.log a) 0)).integrable one_le_two
    have hind : Set.indicator (Icc (-Real.log a) 0) gk = gk := by
      ext ξ; by_cases h : ξ ∈ Icc (-Real.log a) 0 <;> simp [gk, h]
    rw [← hind]
    exact hIcc.integrable_indicator measurableSet_Icc
  have hderiv_eq : (mellinPaleyWienerEquiv b N a u).1.derivLp k =
      bLineFourierEquiv (hgk_mem.toLp gk) := by
    apply bLineFourierEquiv.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    apply Lp.ext
    exact hinv_ae.trans hgk_mem.coeFn_toLp.symm
  rw [hderiv_eq]
  filter_upwards [coeFn_bLineFourierEquiv_of_integrable hgk_int hgk_mem] with y hy
  rw [hy, iteratedDeriv_intervalMellinEntire ha u (k : ℕ), ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  by_cases hmem : ξ ∈ Icc (-Real.log a) 0
  · simp only [gk, indicator_of_mem hmem]
    have hexp : ((Real.exp (b * ξ) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) =
        Complex.exp (((b : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      ((ξ : ℂ) ^ (k : ℕ)) * (((Real.exp (b * ξ) : ℝ) : ℂ) * (u.1 : ℝ → ℂ) (Real.exp ξ)) *
          Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ))
          = ((ξ : ℂ) ^ (k : ℕ)) * (u.1 : ℝ → ℂ) (Real.exp ξ) *
              (((Real.exp (b * ξ) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ))) := by
            ring
      _ = ((ξ : ℂ) ^ (k : ℕ)) * (u.1 : ℝ → ℂ) (Real.exp ξ) *
            Complex.exp (((b : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ)) := by rw [hexp]
  · simp only [gk, indicator_of_notMem hmem, zero_mul]

/-- **Boundary-trace compatibility on the $b$-line**: for every $a > 1$ and
$u \in M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$, the underlying $b$-line $L^2$ function of
`mellinPaleyWienerEquiv b N a u` agrees almost everywhere with
$y \mapsto \mathcal{M}(u)(b + i y)$. -/
theorem coeFn_mellinPaleyWienerEquiv_toLp {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : bLineSobolevIntervalSubmodule b N a) :
    ((mellinPaleyWienerEquiv b N a u).1.toLp : ℝ → ℂ) =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦ intervalMellinEntire a u ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have h0_eq : (mellinPaleyWienerEquiv b N a u).1.derivLp ⟨0, Nat.succ_pos N⟩ =
      (mellinPaleyWienerEquiv b N a u).1.toLp := by
    apply bLineFourierEquiv.symm.injective
    apply Lp.ext
    filter_upwards [(mellinPaleyWienerEquiv b N a u).1.fourierInv_derivLp ⟨0, Nat.succ_pos N⟩]
      with ξ hξ
    rw [hξ, pow_zero, one_mul]
  have h0 := coeFn_mellinPaleyWienerEquiv_derivLp ha u ⟨0, Nat.succ_pos N⟩
  rw [h0_eq] at h0
  simpa [iteratedDeriv_zero] using h0

/-- Completeness of `PaleyWienerBLine b N a`. -/
instance instCompleteSpace_paleyWienerBLine (b : ℝ) (N : ℕ) (a : ℝ) :
    CompleteSpace (PaleyWienerBLine b N a) :=
  (mellinPaleyWienerEquiv b N a).symm.toIsometryEquiv.completeSpace

/-- Canonical entire extension of $\Phi \in \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ ($a > 1$),
satisfying `IsInPaleyWienerBLine b N a`. -/
def paleyWienerBLineEntire {b : ℝ} {N : ℕ} {a : ℝ} (Φ : PaleyWienerBLine b N a) (s : ℂ) : ℂ :=
  intervalMellinEntire a ((mellinPaleyWienerEquiv b N a).symm Φ) s

/-- Definitional unfolding of `paleyWienerBLineEntire Φ s`. -/
theorem paleyWienerBLineEntire_def {b : ℝ} {N : ℕ} {a : ℝ} (Φ : PaleyWienerBLine b N a)
    (s : ℂ) :
    paleyWienerBLineEntire Φ s =
      intervalMellinEntire a ((mellinPaleyWienerEquiv b N a).symm Φ) s := rfl

/-- Every element $\Phi \in \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ ($a > 1$) extends to an entire
function satisfying `IsInPaleyWienerBLine b N a`. -/
theorem isInPaleyWienerBLine_entire {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerBLine b N a) :
    IsInPaleyWienerBLine b N a (paleyWienerBLineEntire Φ) :=
  isInPaleyWienerBLine_intervalMellinEntire ha ((mellinPaleyWienerEquiv b N a).symm Φ)

/-- For every $\Phi \in \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ ($a > 1$) and $0 \le k \le N$,
the $k$-th complex derivative of `paleyWienerBLineEntire Φ` along the $b$-line agrees almost
everywhere with `Φ.1.derivLp k`. -/
theorem paleyWienerBLineEntire_derivLp_ae {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerBLine b N a) (k : Fin (N + 1)) :
    (Φ.1.derivLp k : ℝ → ℂ) =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦
        iteratedDeriv (k : ℕ) (paleyWienerBLineEntire Φ) ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hfun : paleyWienerBLineEntire Φ =
      intervalMellinEntire a ((mellinPaleyWienerEquiv b N a).symm Φ) :=
    funext (paleyWienerBLineEntire_def Φ)
  have h := coeFn_mellinPaleyWienerEquiv_derivLp ha ((mellinPaleyWienerEquiv b N a).symm Φ) k
  rw [hfun]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

/-- For every $\Phi \in \mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ ($a > 1$), the restriction of
`paleyWienerBLineEntire Φ` to the $b$-line agrees almost everywhere with `Φ.1.toLp`. -/
theorem paleyWienerBLineEntire_boundary_ae {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerBLine b N a) :
    (Φ.1.toLp : ℝ → ℂ) =ᵐ[mellinVerticalMeasure]
      fun y : ℝ ↦ paleyWienerBLineEntire Φ ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hfun : paleyWienerBLineEntire Φ =
      intervalMellinEntire a ((mellinPaleyWienerEquiv b N a).symm Φ) :=
    funext (paleyWienerBLineEntire_def Φ)
  have h := coeFn_mellinPaleyWienerEquiv_toLp ha ((mellinPaleyWienerEquiv b N a).symm Φ)
  rw [hfun]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

/-- Bijective correspondence between the bundled Hilbert space `PaleyWienerBLine b N a` and
the unbundled space of entire functions satisfying `IsInPaleyWienerBLine b N a`. -/
theorem existsUnique_paleyWienerBLine_of_isIn {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    {Φ : ℂ → ℂ} (hΦ : IsInPaleyWienerBLine b N a Φ) :
    ∃! Ψ : PaleyWienerBLine b N a, ∀ s : ℂ, Φ s = paleyWienerBLineEntire Ψ s := by
  obtain ⟨u, hu_rep, hu_uniq⟩ := exists_intervalSubmodule_of_isInPaleyWienerBLine ha hΦ
  refine ⟨mellinPaleyWienerEquiv b N a u, fun s ↦ ?_, fun Ψ hΨ ↦ ?_⟩
  · simpa [paleyWienerBLineEntire_def] using hu_rep s
  · have hu' := hu_uniq ((mellinPaleyWienerEquiv b N a).symm Ψ) hΨ
    calc
      Ψ = mellinPaleyWienerEquiv b N a ((mellinPaleyWienerEquiv b N a).symm Ψ) :=
        ((mellinPaleyWienerEquiv b N a).apply_symm_apply Ψ).symm
      _ = mellinPaleyWienerEquiv b N a u := by rw [hu']

end PaleyWienerBLine

end HardySobolev
