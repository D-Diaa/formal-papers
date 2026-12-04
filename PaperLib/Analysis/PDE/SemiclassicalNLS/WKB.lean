module

public import PaperLib.Analysis.Fourier.WienerMultiplier
public import PaperLib.Analysis.PDE.SemiclassicalNLS.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Single-Phase WKB Approximation for the 1D Periodic Semiclassical Cubic NLS

This module establishes the leading-order single-phase weakly nonlinear geometric optics (WKB)
$O(\varepsilon)$ error estimate (Carles 2010, Theorem 6.5) for arbitrary classical $2\pi$-periodic
solutions of the 1D semiclassical cubic nonlinear Schrödinger equation
$i \partial_t u + \frac{\varepsilon}{2} \partial_{xx} u = \lambda |u|^2 u$.

Working in the Galilean–gauge moving frame (`TauCeti.PDE.toMovingFrame`), mode-by-mode Duhamel
integration combined with Katznelson's $C^1(\mathbb{T}) \hookrightarrow A(\mathbb{T})$ embedding,
the cubic Lipschitz estimate in `AddLpOneAlgebra ℤ`, a continuous integral Grönwall inequality,
and a bootstrap argument yields a uniform $O(\varepsilon)$ bound in the Wiener algebra
$A(\mathbb{T})$ (and hence in $L^\infty(\mathbb{T})$) for $0 < \varepsilon \le \varepsilon_0$.
Combining this with a 1D periodic Gagliardo–Nirenberg inequality and mass–energy conservation
extends the uniform $O(\varepsilon)$ sup-norm estimate to all $\varepsilon > 0$ for both
defocusing ($\lambda \ge 0$) and focusing ($\lambda < 0$) nonlinearities.

## Main declarations

* `TauCeti.PDE.continuous_integral_gronwall`: continuous integral Grönwall inequality on $[0, T]$.
* `TauCeti.PDE.periodic_norm_sq_le_l2_h1`: 1D $2\pi$-periodic Gagliardo–Nirenberg $L^\infty$
  bound from $L^2$ and $\dot H^1$ norms.
* `TauCeti.PDE.wienerNorm_shift_mul_carrierWave1D`,
  `TauCeti.PDE.wienerNorm_fromMovingFrame_sub_wkbApprox1D`: Wiener-norm isometry between the
  moving frame and laboratory frame under the Galilean–gauge carrier wave.
* `TauCeti.PDE.exists_movingFrame_wkb_wiener_error_small_eps`,
  `TauCeti.PDE.exists_wkb_wiener_error_small_eps`: uniform $O(\varepsilon)$ Wiener-norm and
  pointwise WKB error bounds for $0 < \varepsilon \le \varepsilon_0$.
* `TauCeti.PDE.exists_wkb_sup_error_all_eps_of_conservation`,
  `TauCeti.PDE.exists_wkb_sup_error_all_eps_of_contDiff`: uniform $O(\varepsilon)$ sup-norm WKB
  error bounds for all $\varepsilon > 0$ via mass–energy conservation.
* `TauCeti.PDE.wkb_planeWave_shift_witness`: nontrivial non-constant plane-wave witness with
  nonzero $O(\varepsilon)$ WKB remainder.
-/

public section

open MeasureTheory Filter Topology
open scoped Real

namespace TauCeti.PDE

/-- Positivity of the period `2π`. -/
local instance instFactTwoPiPosSemiclassicalWKB : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Continuous integral Grönwall inequality and 1D periodic Gagliardo–Nirenberg bound -/

/-- **Continuous integral Grönwall inequality**: if `g` is continuous on `[0, T]` and satisfies
`g t ≤ A + L * ∫ s in 0..t, g s` with `0 ≤ L`, then `g t ≤ A * Real.exp (L * t)` for every
`t ∈ [0, T]`. -/
theorem continuous_integral_gronwall {T A L : ℝ} {g : ℝ → ℝ} (hL : 0 ≤ L)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, g t ≤ A + L * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ A * Real.exp (L * t) := by
  intro t ht
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  let h : ℝ → ℝ := fun u ↦ (A + L * G u) * Real.exp (-L * u)
  have hG_cont : ContinuousOn G (Set.Icc 0 t) := by
    have hint : IntegrableOn g (Set.uIcc 0 t) volume :=
      (hg_cont.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2))
        |>.integrableOn_compact isCompact_uIcc
    simpa [Set.uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval hint
  have hh_cont : ContinuousOn h (Set.Icc 0 t) :=
    (continuousOn_const.add (continuousOn_const.mul hG_cont)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hh_deriv : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt h (L * (g u - (A + L * G u)) * Real.exp (-L * u)) u := fun u hu ↦ by
    have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 T :=
      Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    have hG_d : HasDerivAt G (g u) u :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Set.Icc_subset_Icc_right (hu.2.le.trans ht.2))).intervalIntegrable_of_Icc
          hu.1.le)
        ((hg_cont.mono hsub).stronglyMeasurableAtFilter isOpen_Ioo u hu)
        (hg_cont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) hsub))
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-L * s)) (-L * Real.exp (-L * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-L)).exp
    convert ((hG_d.const_mul L).const_add A).mul hexp_d using 1; ring
  have hh_le : h t ≤ A := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [h, G]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
        (fun u ↦ L * (g u - (A + L * G u)) * Real.exp (-L * u)) ht_pos hh_cont hh_deriv
      have hc_le : L * (g c - (A + L * G c)) * Real.exp (-L * c) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hL
            (sub_nonpos.mpr (hbound c ⟨hc.1.le, hc.2.le.trans ht.2⟩)))
          (Real.exp_pos _).le
      have hsub : h t - h 0 ≤ 0 :=
        (div_nonpos_iff.mp (hslope.symm ▸ hc_le)).elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.1)
      have hh0 : h 0 = A := by simp [h, G]
      linarith
  have hAG : A + L * G t ≤ A * Real.exp (L * t) := by
    have hmul := mul_le_mul_of_nonneg_right hh_le (Real.exp_pos (L * t)).le
    have hexp : Real.exp (-L * t) * Real.exp (L * t) = 1 := by rw [← Real.exp_add]; simp
    calc A + L * G t = (A + L * G t) * (Real.exp (-L * t) * Real.exp (L * t)) := by
          rw [hexp, mul_one]
      _ = h t * Real.exp (L * t) := by simp only [h]; ring
      _ ≤ A * Real.exp (L * t) := hmul
  exact (hbound t ht).trans hAG

private lemma exists_periodic_mem_Icc_twoPi (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ {g : ℝ → ℂ}, Function.Periodic g (2 * Real.pi) → g x = g y := by
  let k : ℤ := ⌊x / (2 * Real.pi)⌋; let y : ℝ := x - k * (2 * Real.pi)
  refine ⟨y, ⟨?_, ?_⟩, fun {g} hg ↦ ?_⟩
  · have := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (x / (2 * Real.pi))); linarith
  · have := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (x / (2 * Real.pi))); linarith
  · rw [show x = y + k * (2 * Real.pi) by simp [y], hg.int_mul k y]

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hu0 : ∀ s, 0 ≤ u s) (hv0 : ∀ s, 0 ≤ v s) :
    ∫ s in a..b, u s * v s ≤
      Real.sqrt (∫ s in a..b, u s ^ 2) * Real.sqrt (∫ s in a..b, v s ^ 2) := by
  set Iu := ∫ s in a..b, u s ^ 2; set Iv := ∫ s in a..b, v s ^ 2
  set Iuv := ∫ s in a..b, u s * v s
  have hIu : 0 ≤ Iu := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hIuv : 0 ≤ Iuv := intervalIntegral.integral_nonneg hab fun s _ ↦ mul_nonneg (hu0 s) (hv0 s)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * Iu - 2 * t * Iuv + Iv := by
    have h0 : 0 ≤ ∫ s in a..b, (t * u s - v s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (t * u s - v s) ^ 2) =
        fun s ↦ (t ^ 2 * u s ^ 2 - 2 * t * (u s * v s)) + v s ^ 2 := by ext s; ring
    rw [hexp,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a b)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a b),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a b)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    exact h0
  have hsq : Iuv ^ 2 ≤ Iu * Iv := by
    rcases eq_or_lt_of_le hIu with hIu0 | hIu_pos
    · have hIuv0 : Iuv = 0 := by
        by_contra hne
        have hbad := hquad ((Iv + 1) / (2 * Iuv))
        rw [← hIu0, mul_zero, zero_sub] at hbad
        have hcancel : 2 * ((Iv + 1) / (2 * Iuv)) * Iuv = Iv + 1 := by field_simp
        linarith
      rw [hIuv0, ← hIu0]; norm_num
    · have hmul := mul_nonneg (hquad (Iuv / Iu)) hIu
      have hsimp : ((Iuv / Iu) ^ 2 * Iu - 2 * (Iuv / Iu) * Iuv + Iv) * Iu =
          Iu * Iv - Iuv ^ 2 := by field_simp; ring
      linarith
  calc Iuv = Real.sqrt (Iuv ^ 2) := (Real.sqrt_sq hIuv).symm
    _ ≤ Real.sqrt (Iu * Iv) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt Iu * Real.sqrt Iv := Real.sqrt_mul hIu Iv

/-- **1D $2\pi$-periodic Gagliardo–Nirenberg inequality**: for any $2\pi$-periodic $C^1$ function
`f : ℝ → ℂ` and any `x : ℝ`, the pointwise squared modulus is controlled by the $L^2$ and
$\dot H^1$ norms on `[0, 2π]`. -/
theorem periodic_norm_sq_le_l2_h1 {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) +
      2 * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) *
        Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), ‖deriv f y‖ ^ 2) := by
  obtain ⟨x₀, hx₀, hxx₀⟩ := exists_periodic_mem_Icc_twoPi x
  rw [hxx₀ hper]
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  let g : ℝ → ℝ := fun s ↦ 2 * (starRingEnd ℂ (f s) * deriv f s).re
  have hg_cont : Continuous g := by fun_prop
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖f x₀‖ ^ 2 ≤ ‖f y‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..(2 * Real.pi), ‖f s‖ * ‖deriv f s‖ := by
    intro y hy
    have hFTC : ∫ s in y..x₀, g s = ‖f x₀‖ ^ 2 - ‖f y‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
        have h := ((hf.differentiable one_ne_zero s).hasDerivAt).norm_sq
        rwa [Complex.inner, mul_comm (deriv f s) (starRingEnd ℂ (f s))] at h)
        (hg_cont.intervalIntegrable y x₀)
    have hsub_uIoc : Set.uIoc y x₀ ⊆ Set.Ioc 0 (2 * Real.pi) := fun s hs ↦ by
      rw [Set.mem_uIoc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_le_of_lt hy.1 h1, h2.trans hx₀.2⟩
      · exact ⟨lt_of_le_of_lt hx₀.1 h1, h2.trans hy.2⟩
    have hbound1 : ‖f x₀‖ ^ 2 - ‖f y‖ ^ 2 ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), ‖g s‖ := calc
      ‖f x₀‖ ^ 2 - ‖f y‖ ^ 2 ≤ |‖f x₀‖ ^ 2 - ‖f y‖ ^ 2| := le_abs_self _
      _ = ‖∫ s in y..x₀, g s‖ := by rw [hFTC, Real.norm_eq_abs]
      _ ≤ ∫ s in Set.uIoc y x₀, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Set.Ioc 0 (2 * Real.pi), ‖g s‖ :=
          setIntegral_mono_set
            ((hg_cont.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall hsub_uIoc)
      _ = ∫ s in (0 : ℝ)..(2 * Real.pi), ‖g s‖ := (intervalIntegral.integral_of_le hpi).symm
    have hbound2 : ∫ s in (0 : ℝ)..(2 * Real.pi), ‖g s‖ ≤
        2 * ∫ s in (0 : ℝ)..(2 * Real.pi), ‖f s‖ * ‖deriv f s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hpi (hg_cont.norm.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _) fun s _ ↦ ?_
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      calc 2 * |(starRingEnd ℂ (f s) * deriv f s).re|
          ≤ 2 * ‖starRingEnd ℂ (f s) * deriv f s‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
        _ = 2 * (‖f s‖ * ‖deriv f s‖) := by rw [norm_mul, RCLike.norm_conj]
    linarith
  have havg := intervalIntegral.integral_mono_on hpi
    (continuous_const.intervalIntegrable (0 : ℝ) (2 * Real.pi))
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) (2 * Real.pi)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at havg
  have hdiv : ‖f x₀‖ ^ 2 ≤ (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) +
      2 * ∫ s in (0 : ℝ)..(2 * Real.pi), ‖f s‖ * ‖deriv f s‖ := by
    have hmul := (le_div_iff₀' Real.two_pi_pos).2 havg
    have hrhs : ((∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) +
        2 * Real.pi * (2 * ∫ s in (0 : ℝ)..(2 * Real.pi), ‖f s‖ * ‖deriv f s‖)) /
        (2 * Real.pi) =
        (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ ^ 2) +
          2 * ∫ s in (0 : ℝ)..(2 * Real.pi), ‖f s‖ * ‖deriv f s‖ := by field_simp
    rwa [hrhs] at hmul
  linarith [intervalIntegral_cauchy_schwarz hpi hf_cont.norm hdf_cont.norm
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)]

/-! ### Frame-transfer Wiener-norm isometry -/

private lemma periodic_deriv_twoPi {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  rw [← deriv_comp_add_const f (2 * Real.pi) x]; congr 1; ext y; exact hper y

/-- **Galilean–gauge Wiener-norm isometry**: shifting by `-κ * t` and multiplying by
`carrierWave1D κ ε t` preserves `AddCircle.wienerNorm` on `AddCircle (2 * Real.pi)` whenever
`κ = K * ε` and `ε ≠ 0`. -/
theorem wienerNorm_shift_mul_carrierWave1D {κ ε t : ℝ} {K : ℤ} (hκ : κ = (K : ℝ) * ε)
    (hε : ε ≠ 0) {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f)
    (hper_g : Function.Periodic (fun x ↦ f (x - κ * t) * carrierWave1D κ ε t x) (2 * Real.pi))
    (hcont_g : Continuous (fun x ↦ f (x - κ * t) * carrierWave1D κ ε t x)) :
    AddCircle.wienerNorm
        (AddCircle.periodicToContinuousMap hper_g hcont_g : AddCircle (2 * Real.pi) → ℂ) =
      AddCircle.wienerNorm
        (AddCircle.periodicToContinuousMap hper hf.continuous : AddCircle (2 * Real.pi) → ℂ) := by
  let F : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.periodicToContinuousMap hper hf.continuous
  let G : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.periodicToContinuousMap hper_g hcont_g
  have hF_mem : F ∈ AddCircle.wienerSubalgebra (2 * Real.pi) :=
    AddCircle.katznelson_mem_wienerSubalgebra hper hf
  let a : DiscreteConvolution.AddLpOneAlgebra ℤ :=
    (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm ⟨F, hF_mem⟩
  have ha_syn : AddCircle.fourierSynthesis (2 * Real.pi) a = F := by
    rw [← AddCircle.coe_fourierSynthesisStarAlgEquiv_apply,
      (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).apply_symm_apply]
  let c : ℂ := Complex.exp (-Complex.I * (((κ ^ 2 * t / 2) / ε : ℝ) : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    simp only [c]
    rw [show -Complex.I * (((κ ^ 2 * t / 2) / ε : ℝ) : ℂ) =
        ((-((κ ^ 2 * t / 2) / ε) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let b : DiscreteConvolution.AddLpOneAlgebra ℤ :=
    c • (DiscreteConvolution.AddLpOneAlgebra.single K 1 *
      DiscreteConvolution.AddLpOneAlgebra.shiftMultiplier (2 * Real.pi) (-κ * t) a)
  have hb_syn : AddCircle.fourierSynthesis (2 * Real.pi) b = G := by
    ext z; refine QuotientAddGroup.induction_on z fun x ↦ ?_
    simp only [b, AddCircle.fourierSynthesis_smul, AddCircle.fourierSynthesis_mul,
      AddCircle.fourierSynthesis_single, one_smul, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, smul_eq_mul, AddCircle.fourierSynthesis_shiftMultiplier_coe,
      ha_syn, F, G, AddCircle.periodicToContinuousMap_coe, fourier_coe_apply]
    rw [show x + -κ * t = x - κ * t by ring, carrierWave1D_def]
    have hexp : c * Complex.exp (2 * Real.pi * Complex.I * K * x / ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((κ * x - κ ^ 2 * t / 2) / ε : ℝ) : ℂ)) := by
      simp only [c, ← Complex.exp_add]; congr 1
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
      rw [hκ]; push_cast; field_simp [h2pi, hεC]; ring
    rw [← mul_assoc, hexp, mul_comm]
  change AddCircle.wienerNorm (G : AddCircle (2 * Real.pi) → ℂ) =
    AddCircle.wienerNorm (F : AddCircle (2 * Real.pi) → ℂ)
  rw [← hb_syn, AddCircle.wienerNorm_fourierSynthesis]
  simp only [b, norm_smul, hc_norm, one_mul,
    DiscreteConvolution.AddLpOneAlgebra.norm_single_one_mul,
    DiscreteConvolution.AddLpOneAlgebra.norm_shiftMultiplier]
  exact AddCircle.norm_fourierSynthesisStarAlgEquiv_symm ⟨F, hF_mem⟩

/-- The Wiener norm of the laboratory-frame WKB remainder `u t - wkbApprox1D κ lam ε a₀ t`
equals the Wiener norm of the moving-frame remainder
`toMovingFrame κ ε u t - envelopeSol 0 lam a₀ t` when `κ = K * ε` and `ε ≠ 0`. -/
theorem wienerNorm_fromMovingFrame_sub_wkbApprox1D {κ lam ε t : ℝ} {K : ℤ} (hκ : κ = (K : ℝ) * ε)
    (hε : ε ≠ 0) {u : ℝ → ℝ → ℂ} {a₀ : ℝ → ℂ}
    (hC1_u : ContDiff ℝ 1 (u t)) (hC1_a : ContDiff ℝ 1 a₀)
    (hper_lab : Function.Periodic (fun x ↦ u t x - wkbApprox1D κ lam ε a₀ t x) (2 * Real.pi))
    (hcont_lab : Continuous (fun x ↦ u t x - wkbApprox1D κ lam ε a₀ t x))
    (hper_mov : Function.Periodic
      (fun x ↦ toMovingFrame κ ε u t x - envelopeSol 0 lam a₀ t x) (2 * Real.pi))
    (hcont_mov : Continuous (fun x ↦ toMovingFrame κ ε u t x - envelopeSol 0 lam a₀ t x)) :
    AddCircle.wienerNorm
        (AddCircle.periodicToContinuousMap hper_lab hcont_lab : AddCircle (2 * Real.pi) → ℂ) =
      AddCircle.wienerNorm
        (AddCircle.periodicToContinuousMap hper_mov hcont_mov : AddCircle (2 * Real.pi) → ℂ) := by
  have hC1_mov : ContDiff ℝ 1 (fun x ↦ toMovingFrame κ ε u t x - envelopeSol 0 lam a₀ t x) := by
    have hE_inv : ContDiff ℝ 1 (fun x : ℝ ↦ (carrierWave1D κ ε t (x + κ * t))⁻¹) := by
      rw [show (fun x : ℝ ↦ (carrierWave1D κ ε t (x + κ * t))⁻¹) = fun x ↦ Complex.exp
          (-(Complex.I * (((κ * (x + κ * t) - κ ^ 2 * t / 2) / ε : ℝ) : ℂ))) from
        funext fun x ↦ by rw [carrierWave1D_def, Complex.exp_neg]]
      exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.mul (contDiff_id.add contDiff_const)).sub contDiff_const).div_const
          ε))).neg
    have htm : ContDiff ℝ 1 (toMovingFrame κ ε u t) := by
      rw [show toMovingFrame κ ε u t = fun x ↦ u t (x + κ * t) *
          (carrierWave1D κ ε t (x + κ * t))⁻¹ from funext fun x ↦ toMovingFrame_def κ ε u t x]
      exact (hC1_u.comp (contDiff_id.add contDiff_const)).mul hE_inv
    exact htm.sub ((contDiff_envelopeSol (κ := 0) (lam := lam) hC1_a).comp
      (contDiff_const.prodMk contDiff_id))
  have hlab_eq : (fun x ↦ u t x - wkbApprox1D κ lam ε a₀ t x) =
      fun x ↦ (toMovingFrame κ ε u t (x - κ * t) - envelopeSol 0 lam a₀ t (x - κ * t)) *
        carrierWave1D κ ε t x := by
    ext x
    rw [sub_mul, ← fromMovingFrame_def, fromMovingFrame_toMovingFrame, wkbApprox1D_def,
      envelopeSol_apply, envelopeSol_apply, show x - κ * t - 0 * t = x - κ * t by ring]
  have hmap_eq :
      (AddCircle.periodicToContinuousMap hper_lab hcont_lab : AddCircle (2 * Real.pi) → ℂ) =
      (AddCircle.periodicToContinuousMap (hlab_eq ▸ hper_lab) (hlab_eq ▸ hcont_lab) :
        AddCircle (2 * Real.pi) → ℂ) := by
    funext z; refine QuotientAddGroup.induction_on z fun x ↦ by
      simp only [AddCircle.periodicToContinuousMap_coe, hlab_eq]
  rw [hmap_eq]
  exact wienerNorm_shift_mul_carrierWave1D hκ hε hper_mov hC1_mov _ _

/-! ### Moving-frame Duhamel inequality and bootstrap in $A(\mathbb{T})$ -/

private noncomputable def twoPiCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) * f x

private noncomputable def twoPiWienerNorm (f : ℝ → ℂ) : ℝ := ∑' k : ℤ, ‖twoPiCoeff f k‖

private lemma twoPiCoeff_eq_fourierCoeff {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : Continuous f) (k : ℤ) :
    twoPiCoeff f k =
      fourierCoeff (AddCircle.periodicToContinuousMap hper hcont :
        AddCircle (2 * Real.pi) → ℂ) k := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add, twoPiCoeff, Complex.real_smul]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [AddCircle.periodicToContinuousMap_coe, smul_eq_mul]

private lemma twoPiWienerNorm_eq_wienerNorm {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : Continuous f) :
    twoPiWienerNorm f =
      AddCircle.wienerNorm (AddCircle.periodicToContinuousMap hper hcont :
        AddCircle (2 * Real.pi) → ℂ) := by
  rw [twoPiWienerNorm, AddCircle.wienerNorm_def]
  exact tsum_congr fun k ↦ by rw [twoPiCoeff_eq_fourierCoeff hper hcont k]

private lemma summable_norm_twoPiCoeff {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hf : ContDiff ℝ 1 f) : Summable fun k : ℤ ↦ ‖twoPiCoeff f k‖ := by
  have hmem := AddCircle.katznelson_mem_wienerSubalgebra hper hf
  simp only [AddCircle.mem_wienerSubalgebra_iff, AddCircle.hasAbsSummableFourier_iff] at hmem
  exact hmem.congr fun k ↦ by rw [twoPiCoeff_eq_fourierCoeff hper hf.continuous k]

private lemma twoPiCoeff_eq_fourierCoeffOn (f : ℝ → ℂ) (k : ℤ) :
    twoPiCoeff f k = fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos) f k := by
  rw [fourierCoeffOn_eq_integral, twoPiCoeff, zero_add, sub_zero, Complex.real_smul]; congr 1

private lemma twoPiCoeff_deriv_deriv {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hf : ContDiff ℝ 2 f) (k : ℤ) :
    twoPiCoeff (deriv (deriv f)) k = -((k : ℂ) ^ 2) * twoPiCoeff f k := by
  have hit : iteratedDeriv 2 f = deriv (deriv f) := by ext x; simp [iteratedDeriv_succ]
  rw [twoPiCoeff_eq_fourierCoeffOn, twoPiCoeff_eq_fourierCoeffOn, ← hit,
    TauCeti.fourierCoeffOn_iteratedDeriv hf hper 0 k le_rfl]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) ^ 2 =
      -((k : ℂ) ^ 2) by push_cast; field_simp [h2pi]; ring_nf; rw [Complex.I_sq]; ring]

private lemma twoPiCoeff_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    twoPiCoeff (fun x ↦ f x + g x) k = twoPiCoeff f k + twoPiCoeff g k := by
  simp only [twoPiCoeff_eq_fourierCoeffOn]
  exact TauCeti.fourierCoeffOn_add _ (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) k

private lemma twoPiCoeff_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    twoPiCoeff (fun x ↦ f x - g x) k = twoPiCoeff f k - twoPiCoeff g k := by
  simp only [twoPiCoeff_eq_fourierCoeffOn]
  exact TauCeti.fourierCoeffOn_sub _ (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) k

private lemma twoPiCoeff_const_mul (c : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    twoPiCoeff (fun x ↦ c * f x) k = c * twoPiCoeff f k := by
  simp only [twoPiCoeff_eq_fourierCoeffOn]; exact fourierCoeffOn.const_mul f c k _

private lemma twoPiWienerNorm_add_le {f g : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g) :
    twoPiWienerNorm (fun x ↦ f x + g x) ≤ twoPiWienerNorm f + twoPiWienerNorm g := by
  have hsf := summable_norm_twoPiCoeff hf_per hf
  have hsg := summable_norm_twoPiCoeff hg_per hg
  have hsfg := summable_norm_twoPiCoeff (hf_per.add hg_per) (hf.add hg)
  rw [twoPiWienerNorm, twoPiWienerNorm, twoPiWienerNorm, ← hsf.tsum_add hsg]
  exact hsfg.tsum_le_tsum (fun k ↦ by
    rw [twoPiCoeff_add hf.continuous hg.continuous k]; exact norm_add_le _ _) (hsf.add hsg)

private lemma twoPiWienerNorm_cubic_sub_eq {f g : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_C1 : ContDiff ℝ 1 f)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_C1 : ContDiff ℝ 1 g) :
    twoPiWienerNorm (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) * f x - ((‖g x‖ ^ 2 : ℝ) : ℂ) * g x) =
      ‖DiscreteConvolution.AddLpOneAlgebra.cubicAlg
          ((AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
            ⟨AddCircle.periodicToContinuousMap hf_per hf_C1.continuous,
              AddCircle.katznelson_mem_wienerSubalgebra hf_per hf_C1⟩) -
        DiscreteConvolution.AddLpOneAlgebra.cubicAlg
          ((AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
            ⟨AddCircle.periodicToContinuousMap hg_per hg_C1.continuous,
              AddCircle.katznelson_mem_wienerSubalgebra hg_per hg_C1⟩)‖ := by
  let fF := AddCircle.periodicToContinuousMap hf_per hf_C1.continuous
  let gF := AddCircle.periodicToContinuousMap hg_per hg_C1.continuous
  let fhat := (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
    ⟨fF, AddCircle.katznelson_mem_wienerSubalgebra hf_per hf_C1⟩
  let ghat := (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
    ⟨gF, AddCircle.katznelson_mem_wienerSubalgebra hg_per hg_C1⟩
  have hf_syn : AddCircle.fourierSynthesis (2 * Real.pi) fhat = fF := by
    rw [← AddCircle.coe_fourierSynthesisStarAlgEquiv_apply,
      (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).apply_symm_apply]
  have hg_syn : AddCircle.fourierSynthesis (2 * Real.pi) ghat = gF := by
    rw [← AddCircle.coe_fourierSynthesisStarAlgEquiv_apply,
      (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).apply_symm_apply]
  have hper_N : Function.Periodic
      (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) * f x - ((‖g x‖ ^ 2 : ℝ) : ℂ) * g x) (2 * Real.pi) :=
    fun x ↦ by dsimp only; rw [hf_per x, hg_per x]
  have hcont_N : Continuous
      (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) * f x - ((‖g x‖ ^ 2 : ℝ) : ℂ) * g x) := by
    have := hf_C1.continuous; have := hg_C1.continuous; fun_prop
  have hsyn : AddCircle.fourierSynthesis (2 * Real.pi)
      (DiscreteConvolution.AddLpOneAlgebra.cubicAlg fhat -
        DiscreteConvolution.AddLpOneAlgebra.cubicAlg ghat) =
      AddCircle.periodicToContinuousMap hper_N hcont_N := by
    ext z; refine QuotientAddGroup.induction_on z fun x ↦ ?_
    rw [sub_eq_add_neg, AddCircle.fourierSynthesis_add,
      show AddCircle.fourierSynthesis (2 * Real.pi)
          (-DiscreteConvolution.AddLpOneAlgebra.cubicAlg ghat) =
        -AddCircle.fourierSynthesis (2 * Real.pi)
          (DiscreteConvolution.AddLpOneAlgebra.cubicAlg ghat) by
        simpa using AddCircle.fourierSynthesis_smul (T := 2 * Real.pi) (-1 : ℂ)
          (DiscreteConvolution.AddLpOneAlgebra.cubicAlg ghat)]
    simp only [DiscreteConvolution.AddLpOneAlgebra.cubicAlg_def, AddCircle.fourierSynthesis_mul,
      AddCircle.fourierSynthesis_star, hf_syn, hg_syn, ContinuousMap.add_apply,
      ContinuousMap.neg_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply,
      AddCircle.periodicToContinuousMap_coe, fF, gF, RCLike.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, sub_eq_add_neg]
  rw [twoPiWienerNorm_eq_wienerNorm hper_N hcont_N, ← hsyn, AddCircle.wienerNorm_fourierSynthesis]

private lemma twoPiWienerNorm_cubic_sub_le {f g : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_C1 : ContDiff ℝ 1 f)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_C1 : ContDiff ℝ 1 g) :
    twoPiWienerNorm (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) * f x - ((‖g x‖ ^ 2 : ℝ) : ℂ) * g x) ≤
      (twoPiWienerNorm f ^ 2 + twoPiWienerNorm f * twoPiWienerNorm g + twoPiWienerNorm g ^ 2) *
        twoPiWienerNorm (fun x ↦ f x - g x) := by
  let fhat := (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
    ⟨AddCircle.periodicToContinuousMap hf_per hf_C1.continuous,
      AddCircle.katznelson_mem_wienerSubalgebra hf_per hf_C1⟩
  let ghat := (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
    ⟨AddCircle.periodicToContinuousMap hg_per hg_C1.continuous,
      AddCircle.katznelson_mem_wienerSubalgebra hg_per hg_C1⟩
  have hf_norm : ‖fhat‖ = twoPiWienerNorm f := by
    rw [twoPiWienerNorm_eq_wienerNorm hf_per hf_C1.continuous]
    exact AddCircle.norm_fourierSynthesisStarAlgEquiv_symm _
  have hg_norm : ‖ghat‖ = twoPiWienerNorm g := by
    rw [twoPiWienerNorm_eq_wienerNorm hg_per hg_C1.continuous]
    exact AddCircle.norm_fourierSynthesisStarAlgEquiv_symm _
  have hsub_per : Function.Periodic (fun x ↦ f x - g x) (2 * Real.pi) := hf_per.sub hg_per
  have hsub_cont : Continuous (fun x ↦ f x - g x) := hf_C1.continuous.sub hg_C1.continuous
  have hsub_norm : ‖fhat - ghat‖ = twoPiWienerNorm (fun x ↦ f x - g x) := by
    rw [twoPiWienerNorm_eq_wienerNorm hsub_per hsub_cont,
      ← AddCircle.wienerNorm_fourierSynthesis (T := 2 * Real.pi) (fhat - ghat)]
    congr 1; ext z; refine QuotientAddGroup.induction_on z fun x ↦ ?_
    rw [sub_eq_add_neg, AddCircle.fourierSynthesis_add,
      show AddCircle.fourierSynthesis (2 * Real.pi) (-ghat) =
        -AddCircle.fourierSynthesis (2 * Real.pi) ghat by
        simpa using AddCircle.fourierSynthesis_smul (T := 2 * Real.pi) (-1 : ℂ) ghat]
    have h1 : AddCircle.fourierSynthesis (2 * Real.pi) fhat =
        AddCircle.periodicToContinuousMap hf_per hf_C1.continuous := by
      rw [← AddCircle.coe_fourierSynthesisStarAlgEquiv_apply,
        (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).apply_symm_apply]
    have h2 : AddCircle.fourierSynthesis (2 * Real.pi) ghat =
        AddCircle.periodicToContinuousMap hg_per hg_C1.continuous := by
      rw [← AddCircle.coe_fourierSynthesisStarAlgEquiv_apply,
        (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).apply_symm_apply]
    simp [h1, h2, sub_eq_add_neg]
  rw [twoPiWienerNorm_cubic_sub_eq hf_per hf_C1 hg_per hg_C1, ← hf_norm, ← hg_norm, ← hsub_norm]
  exact DiscreteConvolution.AddLpOneAlgebra.norm_cubicAlg_sub_le fhat ghat

private lemma continuousOn_twoPiCoeff {T : ℝ} {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) (k : ℤ) :
    ContinuousOn (fun s ↦ twoPiCoeff (f s) k) (Set.Icc 0 T) := by
  let Q : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa [Q] using measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.mono (Set.prod_mono le_rfl (Set.subset_univ _)) :
      ContinuousOn _ (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  rw [show (fun s ↦ twoPiCoeff (f s) k) = fun s ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ x in Q, fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) * f s x by
    ext s; simp only [twoPiCoeff, Q, intervalIntegral.integral_of_le hpi]]
  refine continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (integrable_const M) (Filter.Eventually.of_forall fun x ↦ ?_))
  · have hfs : Continuous (f s) := continuousOn_univ.mp
      (hf.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hs, trivial⟩)
    exact (((fourier (-k)).continuous.comp
      (AddCircle.continuous_mk' _)).mul hfs).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    exact hM (s, x) ⟨hs, Set.Ioc_subset_Icc_self hx⟩
  · exact continuousOn_const.mul
      (hf.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
        fun s hs ↦ ⟨hs, trivial⟩)

private lemma hasDerivAt_twoPiCoeff {T : ℝ} {f f' : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ))
    (hf' : ContinuousOn (Function.uncurry f') (Set.Icc 0 T ×ˢ Set.univ))
    (hderiv : ∀ s ∈ Set.Ioo 0 T, ∀ x : ℝ, HasDerivAt (fun τ ↦ f τ x) (f' s x) s)
    (k : ℤ) {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    HasDerivAt (fun τ ↦ twoPiCoeff (f τ) k) (twoPiCoeff (f' s) k) s := by
  let Q : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa [Q] using measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)⟩
  set δ := min (s / 2) ((T - s) / 2)
  have hδ : 0 < δ := lt_min (by linarith [hs.1]) (by linarith [hs.2])
  have hIcc_sub : Set.Icc (s - δ) (s + δ) ⊆ Set.Ioo 0 T := fun τ hτ ↦
    ⟨by linarith [hτ.1, min_le_left (s / 2) ((T - s) / 2), hs.1],
     by linarith [hτ.2, min_le_right (s / 2) ((T - s) / 2), hs.2]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf'.mono (Set.prod_mono (hIcc_sub.trans Set.Ioo_subset_Icc_self) (Set.subset_univ _)) :
      ContinuousOn _ (Set.Icc (s - δ) (s + δ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
  have hchar : Continuous fun x : ℝ ↦
      fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  have hfs' : Continuous (f' s) := continuousOn_univ.mp
    (hf'.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨Set.Ioo_subset_Icc_self hs, trivial⟩)
  have hnhds : Set.Ioo (s - δ) (s + δ) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x ↦ fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) * f τ x)
    (F' := fun τ x ↦ fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) * f' τ x)
    (x₀ := s) (s := Set.Ioo (s - δ) (s + δ)) (bound := fun _ ↦ M) (μ := volume.restrict Q)
    hnhds
    (Filter.Eventually.mono hnhds fun τ hτ ↦ by
      have hτIcc : τ ∈ Set.Icc 0 T :=
        Set.Ioo_subset_Icc_self (hIcc_sub (Set.Ioo_subset_Icc_self hτ))
      exact (hchar.mul (continuousOn_univ.mp
        (hf.comp ((continuous_const (y := τ)).prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hτIcc, trivial⟩))).aestronglyMeasurable)
    (((hchar.mul (continuousOn_univ.mp
      (hf.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨Set.Ioo_subset_Icc_self hs, trivial⟩))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    (hchar.mul hfs').aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx τ hτ
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      exact hM (τ, x) ⟨Set.Ioo_subset_Icc_self hτ, Set.Ioc_subset_Icc_self hx⟩)
    (integrable_const M)
    (Filter.Eventually.of_forall fun x τ hτ ↦
      (hderiv τ (hIcc_sub (Set.Ioo_subset_Icc_self hτ)) x).const_mul _)
  rw [show (fun τ ↦ twoPiCoeff (f τ) k) = fun τ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ x in Q, fourier (T := 2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) * f τ x by
    ext τ; simp only [twoPiCoeff, Q, intervalIntegral.integral_of_le hpi],
    twoPiCoeff, intervalIntegral.integral_of_le hpi]
  exact hres.2.const_mul _

private lemma continuousOn_fourierAnalysis_Icc {T : ℝ} {f : ℝ → ℝ → ℂ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ))
    (hf_dx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (f p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (f t) (2 * Real.pi))
    (hC1 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (f t)) :
    ContinuousOn (fun t : ℝ ↦
      if ht : t ∈ Set.Icc 0 T then
        (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
          ⟨AddCircle.periodicToContinuousMap (hper t ht) (hC1 t ht).continuous,
            AddCircle.katznelson_mem_wienerSubalgebra (hper t ht) (hC1 t ht)⟩
      else 0) (Set.Icc 0 T) := by
  let K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  let η : ℝ := ε / (4 * AddCircle.katznelsonConst (2 * Real.pi))
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) (AddCircle.katznelsonConst_pos _))
  obtain ⟨δ₀, hδ₀, hbd₀⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hf_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _))))
    η hη
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hf_dx.mono (Set.prod_mono le_rfl (Set.subset_univ _))))
    η hη
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht hdist ↦ ?_⟩
  simp only [ht, ht₀, ↓reduceDIte]
  have hdiff_per : Function.Periodic (fun x ↦ f t x - f t₀ x) (2 * Real.pi) :=
    (hper t ht).sub (hper t₀ ht₀)
  have hdiff_cd : ContDiff ℝ 1 (fun x ↦ f t x - f t₀ x) := (hC1 t ht).sub (hC1 t₀ ht₀)
  have hbd_val (x : ℝ) : ‖f t x - f t₀ x‖ ≤ η := by
    obtain ⟨y, hy, hxy⟩ := exists_periodic_mem_Icc_twoPi x
    rw [hxy hdiff_per, ← dist_eq_norm]
    exact (hbd₀ (t, y) ⟨ht, hy⟩ (t₀, y) ⟨ht₀, hy⟩
      (by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using
        lt_of_lt_of_le hdist (min_le_left _ _))).le
  have hbd_der (x : ℝ) : ‖deriv (fun y ↦ f t y - f t₀ y) x‖ ≤ η := by
    rw [deriv_fun_sub ((hC1 t ht).differentiable one_ne_zero x)
      ((hC1 t₀ ht₀).differentiable one_ne_zero x)]
    obtain ⟨y, hy, hxy⟩ := exists_periodic_mem_Icc_twoPi x
    have hper_der : Function.Periodic (fun z ↦ deriv (f t) z - deriv (f t₀) z) (2 * Real.pi) :=
      (periodic_deriv_twoPi (hper t ht)).sub (periodic_deriv_twoPi (hper t₀ ht₀))
    rw [hxy hper_der, ← dist_eq_norm]
    exact (hbd₁ (t, y) ⟨ht, hy⟩ (t₀, y) ⟨ht₀, hy⟩
      (by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using
        lt_of_lt_of_le hdist (min_le_right _ _))).le
  have hsub_map : AddCircle.periodicToContinuousMap (hper t ht) (hC1 t ht).continuous -
        AddCircle.periodicToContinuousMap (hper t₀ ht₀) (hC1 t₀ ht₀).continuous =
      AddCircle.periodicToContinuousMap hdiff_per hdiff_cd.continuous := by
    ext z; exact QuotientAddGroup.induction_on z fun x ↦ by simp
  rw [dist_eq_norm, ← map_sub, AddCircle.norm_fourierSynthesisStarAlgEquiv_symm,
    show ((((⟨AddCircle.periodicToContinuousMap (hper t ht) (hC1 t ht).continuous,
          AddCircle.katznelson_mem_wienerSubalgebra (hper t ht) (hC1 t ht)⟩ -
        ⟨AddCircle.periodicToContinuousMap (hper t₀ ht₀) (hC1 t₀ ht₀).continuous,
          AddCircle.katznelson_mem_wienerSubalgebra (hper t₀ ht₀) (hC1 t₀ ht₀)⟩ :
          AddCircle.wienerSubalgebra (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℂ)) :
          AddCircle (2 * Real.pi) → ℂ)) =
        (AddCircle.periodicToContinuousMap hdiff_per hdiff_cd.continuous :
          AddCircle (2 * Real.pi) → ℂ) from congrArg DFunLike.coe hsub_map]
  calc AddCircle.wienerNorm (AddCircle.periodicToContinuousMap hdiff_per hdiff_cd.continuous :
          AddCircle (2 * Real.pi) → ℂ)
      ≤ AddCircle.katznelsonConst (2 * Real.pi) * (η + η) :=
        AddCircle.katznelson_wienerNorm_le hdiff_per hdiff_cd hη.le hη.le hbd_val hbd_der
    _ = ε / 2 := by
        have hKpos := (AddCircle.katznelsonConst_pos (2 * Real.pi)).ne'
        simp only [η]; field_simp; ring
    _ < ε := half_lt_self hε

private lemma continuousOn_twoPiWienerNorm_cubic_sub {T : ℝ} {b aTilde : ℝ → ℝ → ℂ}
    (hb_cont : ContinuousOn (Function.uncurry b) (Set.Icc 0 T ×ˢ Set.univ))
    (hb_dx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (b p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hb_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (b t) (2 * Real.pi))
    (hb_C1 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (b t))
    (ha_C1 : ContDiff ℝ 1 (Function.uncurry aTilde))
    (ha_per : ∀ t : ℝ, Function.Periodic (aTilde t) (2 * Real.pi)) :
    ContinuousOn (fun s ↦ twoPiWienerNorm (fun x ↦
      ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x - ((‖aTilde s x‖ ^ 2 : ℝ) : ℂ) * aTilde s x))
      (Set.Icc 0 T) := by
  have hcub : Continuous (DiscreteConvolution.AddLpOneAlgebra.cubicAlg (G := ℤ)) := by
    rw [show (DiscreteConvolution.AddLpOneAlgebra.cubicAlg (G := ℤ)) = fun x ↦ x * star x * x from
      funext fun x ↦ DiscreteConvolution.AddLpOneAlgebra.cubicAlg_def x]; fun_prop
  have hcont_bhat := continuousOn_fourierAnalysis_Icc hb_cont hb_dx hb_per hb_C1
  have hcont_ahat := AddCircle.continuous_fourierAnalysis_of_contDiff ha_C1 ha_per
  refine (((hcub.comp_continuousOn hcont_bhat).sub
    (hcub.comp hcont_ahat).continuousOn).norm).congr fun s hs ↦ ?_
  have hs_eq :
      ‖((DiscreteConvolution.AddLpOneAlgebra.cubicAlg ∘ fun t ↦
          if ht : t ∈ Set.Icc 0 T then
            (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
              ⟨AddCircle.periodicToContinuousMap (hb_per t ht) (hb_C1 t ht).continuous,
                AddCircle.katznelson_mem_wienerSubalgebra (hb_per t ht) (hb_C1 t ht)⟩
          else 0) -
        DiscreteConvolution.AddLpOneAlgebra.cubicAlg ∘ fun t ↦
          (AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
            ⟨AddCircle.periodicToContinuousMap (ha_per t)
                (ha_C1.comp (contDiff_const.prodMk contDiff_id)).continuous,
              AddCircle.katznelson_mem_wienerSubalgebra (ha_per t)
                (ha_C1.comp (contDiff_const.prodMk contDiff_id))⟩) s‖ =
      ‖DiscreteConvolution.AddLpOneAlgebra.cubicAlg
          ((AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
            ⟨AddCircle.periodicToContinuousMap (hb_per s hs) (hb_C1 s hs).continuous,
              AddCircle.katznelson_mem_wienerSubalgebra (hb_per s hs) (hb_C1 s hs)⟩) -
        DiscreteConvolution.AddLpOneAlgebra.cubicAlg
          ((AddCircle.fourierSynthesisStarAlgEquiv (2 * Real.pi)).symm
            ⟨AddCircle.periodicToContinuousMap (ha_per s)
                (ha_C1.comp (contDiff_const.prodMk contDiff_id)).continuous,
              AddCircle.katznelson_mem_wienerSubalgebra (ha_per s)
                (ha_C1.comp (contDiff_const.prodMk contDiff_id))⟩)‖ := by
    simp only [Pi.sub_apply, Function.comp_apply, hs, ↓reduceDIte]
  dsimp only
  rw [hs_eq]
  exact twoPiWienerNorm_cubic_sub_eq (hb_per s hs) (hb_C1 s hs) (ha_per s)
    (ha_C1.comp (contDiff_const.prodMk contDiff_id))

private lemma contDiff_deriv_envelopeSol (lam : ℝ) {a₀ : ℝ → ℂ} (ha₀ : ContDiff ℝ 3 a₀) :
    ContDiff ℝ 2 (Function.uncurry fun t x ↦ deriv (envelopeSol 0 lam a₀ t) x) ∧
    ContDiff ℝ 1 (Function.uncurry fun t x ↦ deriv (deriv (envelopeSol 0 lam a₀ t)) x) := by
  have hC3 : ContDiff ℝ 3 (Function.uncurry (envelopeSol 0 lam a₀)) := contDiff_envelopeSol ha₀
  have hFx : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry (envelopeSol 0 lam a₀)) p (0, 1)) :=
    (hC3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hdx_eq : (Function.uncurry fun t x ↦ deriv (envelopeSol 0 lam a₀ t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (envelopeSol 0 lam a₀)) p (0, 1) := by
    ext ⟨t, x⟩
    have h2 : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((hC3.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt x h2).deriv
  have hdxx_eq : (Function.uncurry fun t x ↦ deriv (deriv (envelopeSol 0 lam a₀ t)) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
        fderiv ℝ (Function.uncurry (envelopeSol 0 lam a₀)) q (0, 1)) p (0, 1) := by
    ext ⟨t, x⟩
    have hfun : deriv (envelopeSol 0 lam a₀ t) = fun y ↦
        fderiv ℝ (Function.uncurry (envelopeSol 0 lam a₀)) (t, y) (0, 1) :=
      funext fun y ↦ congrFun hdx_eq (t, y)
    change deriv (deriv (envelopeSol 0 lam a₀ t)) x = _
    rw [hfun]
    have h2 : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((hFx.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt x h2).deriv
  exact ⟨hdx_eq ▸ hFx, hdxx_eq ▸ (hFx.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const⟩

private lemma hasDerivAt_envelopeSol_zero_time (lam : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) :
    HasDerivAt (fun s ↦ envelopeSol 0 lam a₀ s x)
      (-Complex.I * (lam : ℂ) * ((‖envelopeSol 0 lam a₀ t x‖ ^ 2 : ℝ) : ℂ) *
        envelopeSol 0 lam a₀ t x) t := by
  have hfun : (fun s : ℝ ↦ envelopeSol 0 lam a₀ s x) = fun s : ℝ ↦
      a₀ x * Complex.exp (-Complex.I * (lam : ℂ) * ((‖a₀ x‖ ^ 2 : ℝ) : ℂ) * (s : ℂ)) := by
    ext s; simp [envelopeSol_apply]
  rw [hfun, norm_envelopeSol, envelopeSol_apply]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  convert ((h1.const_mul (-Complex.I * (lam : ℂ) * ((‖a₀ x‖ ^ 2 : ℝ) : ℂ))).cexp).const_mul
    (a₀ x) using 1
  simp; ring

private lemma movingFrame_mode_duhamel_le {ε lam T : ℝ} {a₀ : ℝ → ℂ} {b : ℝ → ℝ → ℂ}
    (hper₀ : Function.Periodic a₀ (2 * Real.pi)) (ha₀ : ContDiff ℝ 3 a₀)
    (hb : IsPeriodicSemiclassicalNLS1D ε lam T b) (hb0 : ∀ x : ℝ, b 0 x = a₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : ℤ) :
    ‖twoPiCoeff (fun x ↦ b t x - envelopeSol 0 lam a₀ t x) k‖ ≤
      ∫ s in (0 : ℝ)..t,
        ((|ε| / 2) * ‖twoPiCoeff (fun x ↦ deriv (deriv (envelopeSol 0 lam a₀ s)) x) k‖ +
          |lam| * ‖twoPiCoeff (fun x ↦ ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x -
            ((‖envelopeSol 0 lam a₀ s x‖ ^ 2 : ℝ) : ℂ) * envelopeSol 0 lam a₀ s x) k‖) := by
  obtain ⟨hb_cont, hb_per, hb_C2, _, hb_dxx, _, hb_dt⟩ :=
    isPeriodicSemiclassicalNLS1D_iff.mp hb
  let aTilde : ℝ → ℝ → ℂ := envelopeSol 0 lam a₀
  let r : ℝ → ℝ → ℂ := fun s x ↦ b s x - aTilde s x
  let N : ℝ → ℝ → ℂ := fun s x ↦
    ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x - ((‖aTilde s x‖ ^ 2 : ℝ) : ℂ) * aTilde s x
  have ha_C3 : ContDiff ℝ 3 (Function.uncurry aTilde) := contDiff_envelopeSol ha₀
  have ha_C2 (s : ℝ) : ContDiff ℝ 2 (aTilde s) :=
    (ha_C3.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have ha_per (s : ℝ) : Function.Periodic (aTilde s) (2 * Real.pi) := periodic_envelopeSol hper₀ s
  have haxx_C1 := (contDiff_deriv_envelopeSol lam ha₀).2
  have hr_cont : Continuous (Function.uncurry r) := by have := ha_C3.continuous; fun_prop
  have hN_cont : Continuous (Function.uncurry N) := by have := ha_C3.continuous; fun_prop
  have hr_C2 (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ContDiff ℝ 2 (r s) := (hb_C2 s hs).sub (ha_C2 s)
  have hr_per (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Function.Periodic (r s) (2 * Real.pi) :=
    (hb_per s hs).sub (ha_per s)
  have hr_dt_cont : ContinuousOn (Function.uncurry fun s x ↦
      Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b s)) x -
        Complex.I * (lam : ℂ) * N s x) (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_const.mul hb_dxx).sub (continuousOn_const.mul hN_cont.continuousOn)
  have hr_dt : ∀ s ∈ Set.Ioo 0 T, ∀ x : ℝ, HasDerivAt (fun τ ↦ r τ x)
      (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b s)) x -
        Complex.I * (lam : ℂ) * N s x) s := fun s hs x ↦ by
    convert (hb_dt s (Set.Ioo_subset_Icc_self hs) x).sub
      (hasDerivAt_envelopeSol_zero_time lam a₀ s x) using 1; simp only [N]; ring
  let E : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (s : ℂ))
  let φ : ℝ → ℂ := fun s ↦ E s * twoPiCoeff (r s) k
  let ψ : ℝ → ℂ := fun s ↦ E s *
    (Complex.I * ((ε / 2 : ℝ) : ℂ) * twoPiCoeff (fun x ↦ deriv (deriv (aTilde s)) x) k -
      Complex.I * (lam : ℂ) * twoPiCoeff (N s) k)
  have hE_norm (s : ℝ) : ‖E s‖ = 1 := by
    simp only [E]
    rw [show Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (s : ℂ) =
        (((ε / 2) * (k : ℝ) ^ 2 * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hE_deriv (s : ℝ) :
      HasDerivAt E (Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * E s) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
    convert (h1.const_mul (Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2)).cexp using 1
    simp only [E]; ring
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    (hE_cont.continuousOn.mul (continuousOn_twoPiCoeff hr_cont.continuousOn k)).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
    (hE_cont.continuousOn.mul
      ((continuousOn_const.mul (continuousOn_twoPiCoeff haxx_C1.continuous.continuousOn k)).sub
        (continuousOn_const.mul (continuousOn_twoPiCoeff hN_cont.continuousOn k)))).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ (ψ s) s := fun s hs ↦ by
    have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hsIcc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hsT
    have hrc := hasDerivAt_twoPiCoeff hr_cont.continuousOn hr_dt_cont hr_dt k hsT
    have hb_dxx_split : deriv (deriv (b s)) =
        fun x ↦ deriv (deriv (r s)) x + deriv (deriv (aTilde s)) x := by
      ext x
      have hsum : b s = fun y ↦ r s y + aTilde s y := by ext y; simp [r]
      have hd1 : deriv (b s) = fun y ↦ deriv (r s) y + deriv (aTilde s) y := by
        ext y; rw [hsum]
        exact deriv_fun_add ((hr_C2 s hsIcc).differentiable (by norm_num) y)
          ((ha_C2 s).differentiable (by norm_num) y)
      rw [hd1]
      exact deriv_fun_add ((hr_C2 s hsIcc).deriv'.differentiable one_ne_zero x)
        ((ha_C2 s).deriv'.differentiable one_ne_zero x)
    have hb_dxx_cont : Continuous (deriv (deriv (b s))) := continuousOn_univ.mp
      (hb_dxx.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hsIcc, trivial⟩)
    have hNs_cont : Continuous (N s) :=
      hN_cont.comp ((continuous_const (y := s)).prodMk continuous_id)
    have hcoeff_eq : twoPiCoeff (fun x ↦ Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b s)) x -
          Complex.I * (lam : ℂ) * N s x) k =
        Complex.I * ((ε / 2 : ℝ) : ℂ) * (-((k : ℂ) ^ 2) * twoPiCoeff (r s) k +
          twoPiCoeff (deriv (deriv (aTilde s))) k) -
        Complex.I * (lam : ℂ) * twoPiCoeff (N s) k := by
      rw [twoPiCoeff_sub (hb_dxx_cont.const_mul _) (hNs_cont.const_mul _),
        twoPiCoeff_const_mul, twoPiCoeff_const_mul, hb_dxx_split,
        twoPiCoeff_add ((hr_C2 s hsIcc).deriv'.continuous_deriv le_rfl)
          ((ha_C2 s).deriv'.continuous_deriv le_rfl),
        twoPiCoeff_deriv_deriv (hr_per s hsIcc) (hr_C2 s hsIcc)]
    convert (hE_deriv s).mul hrc using 1; rw [hcoeff_eq]; simp only [ψ]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hφ_cont hφ_deriv
    (hψ_cont.intervalIntegrable_of_Icc ht.1)
  have hφ0 : φ 0 = 0 := by
    simp only [φ]
    rw [show r 0 = fun _ ↦ (0 : ℂ) by ext x; simp [r, aTilde, hb0]]; simp [twoPiCoeff]
  rw [show ‖twoPiCoeff (r t) k‖ = ‖φ t‖ by simp [φ, hE_norm t],
    show φ t = ∫ s in (0 : ℝ)..t, ψ s by rw [hFTC, hφ0, sub_zero]]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (intervalIntegral.integral_mono_on ht.1 (hψ_cont.norm.intervalIntegrable_of_Icc ht.1)
      ((((continuousOn_const.mul
        (continuousOn_twoPiCoeff haxx_C1.continuous.continuousOn k).norm).add
        (continuousOn_const.mul
          (continuousOn_twoPiCoeff hN_cont.continuousOn k).norm)).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) fun s _ ↦ ?_)
  simp only [ψ, norm_mul, hE_norm s, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (by simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]; exact le_rfl)
    (by simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact le_rfl))

private lemma movingFrame_duhamel_twoPiWienerNorm_le {ε lam T : ℝ} {a₀ : ℝ → ℂ} {b : ℝ → ℝ → ℂ}
    (hper₀ : Function.Periodic a₀ (2 * Real.pi)) (ha₀ : ContDiff ℝ 3 a₀)
    (hb : IsPeriodicSemiclassicalNLS1D ε lam T b) (hb0 : ∀ x : ℝ, b 0 x = a₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    twoPiWienerNorm (fun x ↦ b t x - envelopeSol 0 lam a₀ t x) ≤
      (|ε| / 2) * (∫ s in (0 : ℝ)..t,
        twoPiWienerNorm (fun x ↦ deriv (deriv (envelopeSol 0 lam a₀ s)) x)) +
      |lam| * (∫ s in (0 : ℝ)..t,
        twoPiWienerNorm (fun x ↦ ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x -
          ((‖envelopeSol 0 lam a₀ s x‖ ^ 2 : ℝ) : ℂ) * envelopeSol 0 lam a₀ s x)) := by
  obtain ⟨hb_cont, hb_per, hb_C2, hb_dx, _, _, _⟩ := isPeriodicSemiclassicalNLS1D_iff.mp hb
  let aTilde : ℝ → ℝ → ℂ := envelopeSol 0 lam a₀
  let r : ℝ → ℝ → ℂ := fun s x ↦ b s x - aTilde s x
  let N : ℝ → ℝ → ℂ := fun s x ↦
    ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x - ((‖aTilde s x‖ ^ 2 : ℝ) : ℂ) * aTilde s x
  have ha_C3 : ContDiff ℝ 3 (Function.uncurry aTilde) := contDiff_envelopeSol ha₀
  have ha_C2 (s : ℝ) : ContDiff ℝ 2 (aTilde s) :=
    (ha_C3.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have ha_per (s : ℝ) : Function.Periodic (aTilde s) (2 * Real.pi) := periodic_envelopeSol hper₀ s
  have haxx_C1 := (contDiff_deriv_envelopeSol lam ha₀).2
  have haxx_per (s : ℝ) : Function.Periodic (fun x ↦ deriv (deriv (aTilde s)) x) (2 * Real.pi) :=
    periodic_deriv_twoPi (periodic_deriv_twoPi (ha_per s))
  have hN_cont : Continuous (Function.uncurry N) := by have := ha_C3.continuous; fun_prop
  have hr_C2 (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ContDiff ℝ 2 (r s) := (hb_C2 s hs).sub (ha_C2 s)
  have hr_per (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Function.Periodic (r s) (2 * Real.pi) :=
    (hb_per s hs).sub (ha_per s)
  have hcont_axx : ContinuousOn (fun s ↦ twoPiWienerNorm (fun x ↦ deriv (deriv (aTilde s)) x))
      (Set.Icc 0 T) :=
    (AddCircle.continuous_wienerNorm_of_contDiff haxx_C1 haxx_per).continuousOn.congr fun s _ ↦
      twoPiWienerNorm_eq_wienerNorm (haxx_per s)
        (haxx_C1.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hcont_N := continuousOn_twoPiWienerNorm_cubic_sub hb_cont.continuousOn hb_dx hb_per
    (fun s hs ↦ (hb_C2 s hs).of_le (by norm_num)) (ha_C3.of_le (by norm_num)) ha_per
  rw [twoPiWienerNorm]
  refine le_of_tendsto (summable_norm_twoPiCoeff (hr_per t ht)
    ((hr_C2 t ht).of_le (by norm_num))).hasSum (Filter.Eventually.of_forall fun F ↦ ?_)
  have hint_k : ∀ k ∈ F, IntervalIntegrable (fun s ↦
      (|ε| / 2) * ‖twoPiCoeff (fun x ↦ deriv (deriv (aTilde s)) x) k‖ +
        |lam| * ‖twoPiCoeff (N s) k‖) volume 0 t := fun k _ ↦
    (((continuousOn_const.mul
      (continuousOn_twoPiCoeff haxx_C1.continuous.continuousOn k).norm).add
      (continuousOn_const.mul
        (continuousOn_twoPiCoeff hN_cont.continuousOn k).norm)).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint_axx : IntervalIntegrable (fun s ↦
      twoPiWienerNorm (fun x ↦ deriv (deriv (aTilde s)) x)) volume 0 t :=
    (hcont_axx.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint_N : IntervalIntegrable (fun s ↦ twoPiWienerNorm (N s)) volume 0 t :=
    (hcont_N.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  calc ∑ k ∈ F, ‖twoPiCoeff (r t) k‖
      ≤ ∑ k ∈ F, ∫ s in (0 : ℝ)..t,
          ((|ε| / 2) * ‖twoPiCoeff (fun x ↦ deriv (deriv (aTilde s)) x) k‖ +
            |lam| * ‖twoPiCoeff (N s) k‖) :=
        Finset.sum_le_sum fun k _ ↦ movingFrame_mode_duhamel_le hper₀ ha₀ hb hb0 ht k
    _ = ∫ s in (0 : ℝ)..t, ∑ k ∈ F,
          ((|ε| / 2) * ‖twoPiCoeff (fun x ↦ deriv (deriv (aTilde s)) x) k‖ +
            |lam| * ‖twoPiCoeff (N s) k‖) := (intervalIntegral.integral_finsetSum hint_k).symm
    _ ≤ ∫ s in (0 : ℝ)..t,
          ((|ε| / 2) * twoPiWienerNorm (fun x ↦ deriv (deriv (aTilde s)) x) +
            |lam| * twoPiWienerNorm (N s)) := by
        refine intervalIntegral.integral_mono_on ht.1
          (by convert IntervalIntegrable.sum F hint_k using 1; ext s; simp only [Finset.sum_apply])
          ((hint_axx.const_mul _).add (hint_N.const_mul _)) fun s hs ↦ ?_
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine add_le_add (mul_le_mul_of_nonneg_left
          ((summable_norm_twoPiCoeff (haxx_per s)
            (haxx_C1.comp (contDiff_const.prodMk contDiff_id))).sum_le_tsum F fun _ _ ↦
              norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        have hN_C1 : ContDiff ℝ 1 (N s) := by
          have h1 : ContDiff ℝ 1 (b s) := (hb_C2 s hsT).of_le (by norm_num)
          have h2 : ContDiff ℝ 1 (aTilde s) := (ha_C2 s).of_le (by norm_num)
          exact ((Complex.ofRealCLM.contDiff.comp
            ((contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp h1)).mul h1).sub
            ((Complex.ofRealCLM.contDiff.comp
              ((contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp h2)).mul h2)
        exact (summable_norm_twoPiCoeff (fun x ↦ by simp only [N, hb_per s hsT x, ha_per s x])
          hN_C1).sum_le_tsum F fun _ _ ↦ norm_nonneg _
    _ = (|ε| / 2) * (∫ s in (0 : ℝ)..t, twoPiWienerNorm (fun x ↦ deriv (deriv (aTilde s)) x)) +
          |lam| * (∫ s in (0 : ℝ)..t, twoPiWienerNorm (N s)) := by
        rw [intervalIntegral.integral_add (hint_axx.const_mul _) (hint_N.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma bootstrap_le_one {T : ℝ} {g : ℝ → ℝ} (hT : 0 ≤ T)
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg0 : g 0 = 0)
    (hstep : ∀ t₁ ∈ Set.Icc 0 T, (∀ s ∈ Set.Icc 0 t₁, g s ≤ 1) → g t₁ ≤ 1 / 2) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ 1 := by
  by_contra hnot; push Not at hnot
  obtain ⟨t_bad, ht_bad, hgt_bad⟩ := hnot
  let S : Set ℝ := Set.Icc 0 T ∩ g ⁻¹' Set.Ici 1
  have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, hgt_bad.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hgtStar_ge : 1 ≤ g tStar := htStar_mem.2
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1.1 with h0 | hpos
    · linarith [h0 ▸ hgtStar_ge, hg0]
    · exact hpos
  have hlt_one : ∀ s ∈ Set.Ico 0 tStar, g s < 1 := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hge⟩)
  have hle_one : ∀ s ∈ Set.Icc 0 tStar, g s ≤ 1 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont tStar htStar_mem.1)
        ((g tStar - 1) / 2) (by linarith)
      let s' : ℝ := max 0 (tStar - δ / 2)
      have hs'_Ico : s' ∈ Set.Ico 0 tStar := ⟨le_max_left _ _, max_lt htStar_pos (by linarith)⟩
      have hs'_dist : dist s' tStar < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (tStar - δ / 2)], by linarith [hs'_Ico.2]⟩
      have hg_close := hball ⟨le_max_left _ _, max_le hT (by linarith [htStar_mem.1.2])⟩ hs'_dist
      rw [Real.dist_eq, abs_lt] at hg_close; linarith [hlt_one s' hs'_Ico]
    · exact (hlt_one s ⟨hs.1, hlt⟩).le
  linarith [hstep tStar htStar_mem.1 hle_one]

/-- **Moving-frame small-$\varepsilon$ WKB approximation in $A(\mathbb{T})$ and $L^\infty$**:
for any $2\pi$-periodic $C^3$ initial datum `a₀`, `lam : ℝ`, and `0 ≤ T`, there exist `ε₀ > 0`
and `C > 0` such that for all `0 < ε ≤ ε₀` and every classical moving-frame NLS solution `b`
with `b 0 = a₀`, the remainder `b t - envelopeSol 0 lam a₀ t` is bounded by `C * ε` in both
`AddCircle.wienerNorm` and pointwise modulus uniformly on `[0, T]`. -/
theorem exists_movingFrame_wkb_wiener_error_small_eps (lam : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {a₀ : ℝ → ℂ} (hper₀ : Function.Periodic a₀ (2 * Real.pi)) (ha₀ : ContDiff ℝ 3 a₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ b : ℝ → ℝ → ℂ,
      IsPeriodicSemiclassicalNLS1D ε lam T b → (∀ x : ℝ, b 0 x = a₀ x) →
      (∀ t ∈ Set.Icc 0 T,
        ∀ (hper : Function.Periodic (fun x ↦ b t x - envelopeSol 0 lam a₀ t x) (2 * Real.pi))
          (hcont : Continuous (fun x ↦ b t x - envelopeSol 0 lam a₀ t x)),
        AddCircle.wienerNorm
          (AddCircle.periodicToContinuousMap hper hcont : AddCircle (2 * Real.pi) → ℂ) ≤
          C * ε) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖b t x - envelopeSol 0 lam a₀ t x‖ ≤ C * ε) := by
  let aTilde : ℝ → ℝ → ℂ := envelopeSol 0 lam a₀
  have ha_C3 : ContDiff ℝ 3 (Function.uncurry aTilde) := contDiff_envelopeSol ha₀
  have ha_C1 : ContDiff ℝ 1 (Function.uncurry aTilde) := ha_C3.of_le (by norm_num)
  have ha_per (s : ℝ) : Function.Periodic (aTilde s) (2 * Real.pi) := periodic_envelopeSol hper₀ s
  have haxx_C1 := (contDiff_deriv_envelopeSol lam ha₀).2
  have haxx_per (s : ℝ) : Function.Periodic (fun x ↦ deriv (deriv (aTilde s)) x) (2 * Real.pi) :=
    periodic_deriv_twoPi (periodic_deriv_twoPi (ha_per s))
  have hcont_wa : Continuous fun s ↦ twoPiWienerNorm (aTilde s) :=
    (AddCircle.continuous_wienerNorm_of_contDiff ha_C1 ha_per).congr fun s ↦
      (twoPiWienerNorm_eq_wienerNorm (ha_per s)
        (ha_C1.comp (contDiff_const.prodMk contDiff_id)).continuous).symm
  have hcont_waxx : Continuous fun s ↦ twoPiWienerNorm (fun x ↦ deriv (deriv (aTilde s)) x) :=
    (AddCircle.continuous_wienerNorm_of_contDiff haxx_C1 haxx_per).congr fun s ↦
      (twoPiWienerNorm_eq_wienerNorm (haxx_per s)
        (haxx_C1.comp (contDiff_const.prodMk contDiff_id)).continuous).symm
  obtain ⟨M_a', hM_a'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont_wa.continuousOn
  obtain ⟨M_2', hM_2'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont_waxx.continuousOn
  let M_a : ℝ := max M_a' 0; let M_2 : ℝ := max M_2' 0
  have hMa : 0 ≤ M_a := le_max_right _ _; have hM2 : 0 ≤ M_2 := le_max_right _ _
  have hbd_a : ∀ t ∈ Set.Icc 0 T, twoPiWienerNorm (aTilde t) ≤ M_a := fun t ht ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM_a' t ht).trans (le_max_left _ _))
  have hbd_axx : ∀ t ∈ Set.Icc 0 T,
      twoPiWienerNorm (fun x ↦ deriv (deriv (aTilde t)) x) ≤ M_2 := fun t ht ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM_2' t ht).trans (le_max_left _ _))
  let L : ℝ := |lam| * ((M_a + 1) ^ 2 + (M_a + 1) * M_a + M_a ^ 2)
  have hL : 0 ≤ L := by positivity
  let ε₀ : ℝ := 1 / (M_2 * T * Real.exp (L * T) + 1)
  have hε₀ : 0 < ε₀ := div_pos one_pos (by positivity)
  let C : ℝ := (1 / 2) * M_2 * T * Real.exp (L * T) + 1
  refine ⟨ε₀, hε₀, C, by positivity, fun ε hε hε_le b hb hb0 ↦ ?_⟩
  obtain ⟨hb_cont, hb_per, hb_C2, hb_dx, _, _, _⟩ := isPeriodicSemiclassicalNLS1D_iff.mp hb
  have hr_per (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      Function.Periodic (fun x ↦ b s x - aTilde s x) (2 * Real.pi) := (hb_per s hs).sub (ha_per s)
  have hr_C1 (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ContDiff ℝ 1 (fun x ↦ b s x - aTilde s x) :=
    ((hb_C2 s hs).of_le (by norm_num)).sub (ha_C1.comp (contDiff_const.prodMk contDiff_id))
  have hr_cont_fn : Continuous (Function.uncurry fun s x ↦ b s x - aTilde s x) := by
    have := ha_C3.continuous; fun_prop
  have hr_dx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ b p.1 x - aTilde p.1 x) p.2)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (hb_dx.sub (contDiff_deriv_envelopeSol lam ha₀).1.continuous.continuousOn).congr fun p hp ↦
      deriv_fun_sub ((hb_C2 p.1 hp.1).differentiable (by norm_num) p.2)
        ((ha_C1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2)
  let g : ℝ → ℝ := fun s ↦ twoPiWienerNorm (fun x ↦ b s x - aTilde s x)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (continuousOn_fourierAnalysis_Icc hr_cont_fn.continuousOn hr_dx hr_per hr_C1).norm.congr
      fun s hs ↦ by
        simp only [g, hs, ↓reduceDIte, AddCircle.norm_fourierSynthesisStarAlgEquiv_symm]
        exact twoPiWienerNorm_eq_wienerNorm (hr_per s hs) (hr_C1 s hs).continuous
  have hg0 : g 0 = 0 := by
    change twoPiWienerNorm (fun x ↦ b 0 x - aTilde 0 x) = 0
    rw [show (fun x ↦ b 0 x - aTilde 0 x) = fun _ ↦ (0 : ℂ) by ext x; simp [aTilde, hb0]]
    simp [twoPiWienerNorm, twoPiCoeff]
  have hcont_N := continuousOn_twoPiWienerNorm_cubic_sub hb_cont.continuousOn hb_dx hb_per
    (fun s hs ↦ (hb_C2 s hs).of_le (by norm_num)) ha_C1 ha_per
  have hgronwall_on : ∀ t₁ ∈ Set.Icc 0 T, (∀ s ∈ Set.Icc 0 t₁, g s ≤ 1) →
      ∀ t ∈ Set.Icc 0 t₁, g t ≤ ((ε / 2) * M_2 * T) * Real.exp (L * t) := fun t₁ ht₁ hg1 ↦
    continuous_integral_gronwall hL (hg_cont.mono (Set.Icc_subset_Icc_right ht₁.2)) fun t ht ↦ by
      have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans ht₁.2⟩
      have hduh := movingFrame_duhamel_twoPiWienerNorm_le hper₀ ha₀ hb hb0 htT
      rw [abs_of_pos hε] at hduh
      have hI1 : ∫ s in (0 : ℝ)..t, twoPiWienerNorm (fun x ↦ deriv (deriv (aTilde s)) x) ≤
          M_2 * T := by
        have h1 := intervalIntegral.integral_mono_on ht.1
          (hcont_waxx.intervalIntegrable (μ := volume) 0 t)
          (continuous_const.intervalIntegrable (μ := volume) 0 t)
          fun s hs ↦ hbd_axx s ⟨hs.1, hs.2.trans htT.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
        exact h1.trans (by nlinarith [htT.2])
      have hI2 : ∫ s in (0 : ℝ)..t, twoPiWienerNorm (fun x ↦
            ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x - ((‖aTilde s x‖ ^ 2 : ℝ) : ℂ) * aTilde s x) ≤
          ((M_a + 1) ^ 2 + (M_a + 1) * M_a + M_a ^ 2) * ∫ s in (0 : ℝ)..t, g s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1
          ((hcont_N.mono (Set.Icc_subset_Icc_right htT.2)).intervalIntegrable_of_Icc ht.1)
          (((continuousOn_const.mul hg_cont).mono
            (Set.Icc_subset_Icc_right htT.2)).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans htT.2⟩
        have hb_le : twoPiWienerNorm (b s) ≤ M_a + 1 := by
          have htri := twoPiWienerNorm_add_le (ha_per s)
            (ha_C1.comp (contDiff_const.prodMk contDiff_id)) (hr_per s hsT) (hr_C1 s hsT)
          rw [show (fun x ↦ aTilde s x + (b s x - aTilde s x)) = b s by ext x; ring] at htri
          linarith [hbd_a s hsT, hg1 s ⟨hs.1, hs.2.trans ht.2⟩]
        have ha_le : twoPiWienerNorm (aTilde s) ≤ M_a := hbd_a s hsT
        have hwb0 : 0 ≤ twoPiWienerNorm (b s) := tsum_nonneg fun _ ↦ norm_nonneg _
        have hwa0 : 0 ≤ twoPiWienerNorm (aTilde s) := tsum_nonneg fun _ ↦ norm_nonneg _
        refine (twoPiWienerNorm_cubic_sub_le (hb_per s hsT) ((hb_C2 s hsT).of_le (by norm_num))
          (ha_per s) (ha_C1.comp (contDiff_const.prodMk contDiff_id))).trans ?_
        exact mul_le_mul_of_nonneg_right (by nlinarith) (tsum_nonneg fun _ ↦ norm_nonneg _)
      calc g t ≤ (ε / 2) * (M_2 * T) +
              |lam| * (((M_a + 1) ^ 2 + (M_a + 1) * M_a + M_a ^ 2) * ∫ s in (0 : ℝ)..t, g s) :=
            hduh.trans (add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
              (mul_le_mul_of_nonneg_left hI2 (abs_nonneg _)))
        _ = (ε / 2) * M_2 * T + L * ∫ s in (0 : ℝ)..t, g s := by simp only [L]; ring
  have hg_le_one : ∀ t ∈ Set.Icc 0 T, g t ≤ 1 := bootstrap_le_one hT hg_cont hg0 fun t₁ ht₁ h1 ↦ by
    have hdenom : 0 < M_2 * T * Real.exp (L * T) + 1 := by positivity
    calc g t₁ ≤ ((ε / 2) * M_2 * T) * Real.exp (L * t₁) := hgronwall_on t₁ ht₁ h1 t₁ ⟨ht₁.1, le_rfl⟩
      _ ≤ ((ε / 2) * M_2 * T) * Real.exp (L * T) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₁.2 hL)) (by positivity)
      _ ≤ ((ε₀ / 2) * M_2 * T) * Real.exp (L * T) := by gcongr
      _ = (1 / 2) * (M_2 * T * Real.exp (L * T) / (M_2 * T * Real.exp (L * T) + 1)) := by
            simp only [ε₀]; ring
      _ ≤ (1 / 2) * 1 := by gcongr; rw [div_le_one hdenom]; linarith
      _ = 1 / 2 := by ring
  have hmain : ∀ t ∈ Set.Icc 0 T, g t ≤ C * ε := fun t ht ↦ calc
    g t ≤ ((ε / 2) * M_2 * T) * Real.exp (L * t) := hgronwall_on T ⟨hT, le_rfl⟩ hg_le_one t ht
    _ ≤ ((ε / 2) * M_2 * T) * Real.exp (L * T) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)) (by positivity)
    _ ≤ C * ε := by simp only [C]; nlinarith
  refine ⟨fun t ht hper hcont ↦ by
      rw [← twoPiWienerNorm_eq_wienerNorm hper hcont]; exact hmain t ht,
    fun t ht x ↦ ?_⟩
  have hpt := AddCircle.norm_eval_le_wienerNorm
    (AddCircle.katznelson_mem_wienerSubalgebra (hr_per t ht) (hr_C1 t ht))
    (x : AddCircle (2 * Real.pi))
  rw [AddCircle.periodicToContinuousMap_coe,
    ← twoPiWienerNorm_eq_wienerNorm (hr_per t ht) (hr_C1 t ht).continuous] at hpt
  exact hpt.trans (hmain t ht)

/-! ### Laboratory-frame WKB approximation theorems -/

/-- **Single-phase WKB approximation in $A(\mathbb{T})$ and $L^\infty$ for small $\varepsilon$**:
for any $2\pi$-periodic $C^3$ envelope datum `a₀`, nonlinearity `lam : ℝ`, and horizon `T ≥ 0`,
there exist `ε₀ > 0` and `C > 0` (independent of `κ`, `K`, `ε`, and `u`) such that for every
`0 < ε ≤ ε₀`, every `K : ℤ` with `κ = K * ε`, and every classical solution `u` of the 1D
periodic semiclassical cubic NLS with `u 0 x = a₀ x * carrierWave1D κ ε 0 x`, the WKB remainder
`u t - wkbApprox1D κ lam ε a₀ t` is bounded by `C * ε` in both `AddCircle.wienerNorm` and
pointwise modulus uniformly on `[0, T]`. -/
theorem exists_wkb_wiener_error_small_eps (lam : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {a₀ : ℝ → ℂ} (hper₀ : Function.Periodic a₀ (2 * Real.pi)) (ha₀ : ContDiff ℝ 3 a₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ (κ ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ (K : ℤ), κ = (K : ℝ) * ε →
      ∀ u : ℝ → ℝ → ℂ, IsPeriodicSemiclassicalNLS1D ε lam T u →
        (∀ x : ℝ, u 0 x = a₀ x * carrierWave1D κ ε 0 x) →
        (∀ t ∈ Set.Icc 0 T,
          ∀ (hper : Function.Periodic (fun x ↦ u t x - wkbApprox1D κ lam ε a₀ t x) (2 * Real.pi))
            (hcont : Continuous (fun x ↦ u t x - wkbApprox1D κ lam ε a₀ t x)),
          AddCircle.wienerNorm
            (AddCircle.periodicToContinuousMap hper hcont : AddCircle (2 * Real.pi) → ℂ) ≤
            C * ε) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x - wkbApprox1D κ lam ε a₀ t x‖ ≤ C * ε) := by
  obtain ⟨ε₀, hε₀, C, hC, hmov⟩ := exists_movingFrame_wkb_wiener_error_small_eps lam hT hper₀ ha₀
  refine ⟨ε₀, hε₀, C, hC, fun κ ε hε hε_le K hκ u hu hu0 ↦ ?_⟩
  let b := toMovingFrame κ ε u
  have hb : IsPeriodicSemiclassicalNLS1D ε lam T b := hu.toMovingFrame hκ hε.ne'
  obtain ⟨hwiener, hsup⟩ := hmov ε hε hε_le b hb fun x ↦ by simp [b, toMovingFrame_def, hu0 x]
  refine ⟨fun t ht hper hcont ↦ ?_, fun t ht x ↦ ?_⟩
  · have hper_mov : Function.Periodic
        (fun x ↦ b t x - envelopeSol 0 lam a₀ t x) (2 * Real.pi) :=
      (hb.2.1 t ht).sub (periodic_envelopeSol (κ := 0) (lam := lam) hper₀ t)
    have hcont_mov : Continuous (fun x ↦ b t x - envelopeSol 0 lam a₀ t x) :=
      (hb.2.2.1 t ht).continuous.sub
        ((contDiff_envelopeSol (κ := 0) (lam := lam) ha₀).comp
          (contDiff_const.prodMk contDiff_id)).continuous
    rw [wienerNorm_fromMovingFrame_sub_wkbApprox1D hκ hε.ne'
      ((hu.2.2.1 t ht).of_le (by norm_num)) (ha₀.of_le (by norm_num))
      hper hcont hper_mov hcont_mov]
    exact hwiener t ht hper_mov hcont_mov
  · have heq : u t x - wkbApprox1D κ lam ε a₀ t x =
        (b t (x - κ * t) - envelopeSol 0 lam a₀ t (x - κ * t)) * carrierWave1D κ ε t x := by
      rw [sub_mul, ← fromMovingFrame_def, fromMovingFrame_toMovingFrame, wkbApprox1D_def,
        envelopeSol_apply, envelopeSol_apply, show x - κ * t - 0 * t = x - κ * t by ring]
    rw [heq, norm_mul, norm_carrierWave1D, mul_one]; exact hsup t ht (x - κ * t)

/-- **All-$\varepsilon > 0$ uniform WKB sup-norm approximation under energy conservation**: for
any $2\pi$-periodic $C^3$ initial datum `a₀`, any `lam : ℝ` (defocusing or focusing), and any
`0 ≤ T`, there exists `C > 0` such that for EVERY `ε > 0`, every `K : ℤ` with `κ = K * ε`, and
every classical solution `u` whose moving-frame counterpart `toMovingFrame κ ε u` conserves
`semiclassicalEnergy1D`, the WKB approximation error is bounded by `C * ε` uniformly on
`[0, T] × ℝ`, both against `wkbApprox1D` and against `a t x * carrierWave1D κ ε t x` for any
solution `a` of `IsEnvelopeTransportSol κ lam T a₀ a`. -/
theorem exists_wkb_sup_error_all_eps_of_conservation (lam : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {a₀ : ℝ → ℂ} (hper₀ : Function.Periodic a₀ (2 * Real.pi)) (ha₀ : ContDiff ℝ 3 a₀) :
    ∃ C > 0, ∀ (κ ε : ℝ), 0 < ε → ∀ (K : ℤ), κ = (K : ℝ) * ε →
      ∀ u : ℝ → ℝ → ℂ, IsPeriodicSemiclassicalNLS1D ε lam T u →
        (∀ x : ℝ, u 0 x = a₀ x * carrierWave1D κ ε 0 x) →
        (∀ t ∈ Set.Icc 0 T,
          semiclassicalEnergy1D ε lam (toMovingFrame κ ε u) t =
            semiclassicalEnergy1D ε lam (toMovingFrame κ ε u) 0) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x - wkbApprox1D κ lam ε a₀ t x‖ ≤ C * ε) ∧
        (∀ a : ℝ → ℝ → ℂ, IsEnvelopeTransportSol κ lam T a₀ a →
          ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x - a t x * carrierWave1D κ ε t x‖ ≤ C * ε) := by
  obtain ⟨ε₀, hε₀, C_small, hC_small, hsmall⟩ :=
    exists_wkb_wiener_error_small_eps lam hT hper₀ ha₀
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  obtain ⟨M₀', hM₀'⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      ha₀.continuous.continuousOn
  let M₀ : ℝ := max M₀' 0
  have ha₀_sup (x : ℝ) : ‖a₀ x‖ ≤ M₀ := by
    obtain ⟨y, hy, hxy⟩ := exists_periodic_mem_Icc_twoPi x
    rw [hxy hper₀]; exact (hM₀' y hy).trans (le_max_left _ _)
  let M : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖a₀ x‖ ^ 2
  let K₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv a₀ x‖ ^ 2
  let P₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖a₀ x‖ ^ 4
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _
  have hP₀ : 0 ≤ P₀ := intervalIntegral.integral_nonneg hpi fun _ _ ↦ by positivity
  let C₁ : ℝ := K₀ + (|lam| / ε₀) * P₀ + (|lam| / ε₀) * M ^ 2 / (2 * Real.pi)
  let C₂ : ℝ := (2 * |lam| / ε₀) * M * Real.sqrt M
  let K_max : ℝ := 2 * C₁ + 2 * C₂ ^ 2
  let B_max : ℝ := Real.sqrt (M / (2 * Real.pi) + 2 * Real.sqrt M * Real.sqrt K_max)
  let C : ℝ := max C_small ((B_max + M₀) / ε₀)
  refine ⟨C, lt_of_lt_of_le hC_small (le_max_left _ _), fun κ ε hε K hκ u hu hu0 hE ↦ ?_⟩
  suffices hsup : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x - wkbApprox1D κ lam ε a₀ t x‖ ≤ C * ε by
    refine ⟨hsup, fun a ha t ht x ↦ ?_⟩
    rw [ha.eq_envelopeSol ht x, ← wkbApprox1D_def]; exact hsup t ht x
  by_cases hle : ε ≤ ε₀
  · intro t ht x
    exact ((hsmall κ ε hε hle K hκ u hu hu0).2 t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  · push Not at hle
    let b := toMovingFrame κ ε u
    have hb : IsPeriodicSemiclassicalNLS1D ε lam T b := hu.toMovingFrame hκ hε.ne'
    have hb0 : b 0 = a₀ := funext fun x ↦ by simp [b, toMovingFrame_def, hu0 x]
    have hmass : ∀ t ∈ Set.Icc 0 T, ∫ z in (0 : ℝ)..(2 * Real.pi), ‖b t z‖ ^ 2 = M := fun t ht ↦ by
      simpa [semiclassicalMass1D_def, hb0] using hb.semiclassicalMass1D_eq t ht
    intro t ht x
    let Kt : ℝ := ∫ y in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) y‖ ^ 2
    let Pt : ℝ := ∫ y in (0 : ℝ)..(2 * Real.pi), ‖b t y‖ ^ 4
    have hKt : 0 ≤ Kt := intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _
    have hPt : 0 ≤ Pt := intervalIntegral.integral_nonneg hpi fun _ _ ↦ by positivity
    have hb_C1 : ContDiff ℝ 1 (b t) := (hb.2.2.1 t ht).of_le (by norm_num)
    have hbt_cont : Continuous (b t) := hb_C1.continuous
    have hdbt_cont : Continuous (deriv (b t)) := hb_C1.continuous_deriv le_rfl
    have ha₀_cont : Continuous a₀ := ha₀.continuous
    have hda₀_cont : Continuous (deriv a₀) := (ha₀.of_le (by norm_num)).continuous_deriv le_rfl
    have hgn (y : ℝ) : ‖b t y‖ ^ 2 ≤ M / (2 * Real.pi) + 2 * Real.sqrt M * Real.sqrt Kt := by
      have h1 := periodic_norm_sq_le_l2_h1 (hb.2.1 t ht) hb_C1 y
      rw [hmass t ht] at h1; simpa [Kt, one_div, div_eq_inv_mul] using h1
    have hL4 : Pt ≤ (M / (2 * Real.pi) + 2 * Real.sqrt M * Real.sqrt Kt) * M := by
      have hmono := intervalIntegral.integral_mono_on hpi
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) (2 * Real.pi))
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) (2 * Real.pi))
        (fun y _ ↦ show ‖b t y‖ ^ 4 ≤ (M / (2 * Real.pi) + 2 * Real.sqrt M * Real.sqrt Kt) *
          ‖b t y‖ ^ 2 by
            rw [show ‖b t y‖ ^ 4 = ‖b t y‖ ^ 2 * ‖b t y‖ ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (hgn y) (sq_nonneg _))
      rwa [intervalIntegral.integral_const_mul, hmass t ht] at hmono
    have hEt : semiclassicalEnergy1D ε lam b t = (ε ^ 2 / 2) * Kt + (lam * ε / 2) * Pt := by
      rw [semiclassicalEnergy1D_def,
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) (2 * Real.pi))
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) (2 * Real.pi)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hE0 : semiclassicalEnergy1D ε lam b 0 = (ε ^ 2 / 2) * K₀ + (lam * ε / 2) * P₀ := by
      rw [semiclassicalEnergy1D_def, hb0,
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) (2 * Real.pi))
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) (2 * Real.pi)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hinv_le : |lam| / ε ≤ |lam| / ε₀ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hε₀ hle.le
    have hKt_quad : Kt ≤ C₁ + C₂ * Real.sqrt Kt := by
      have h1 : (ε ^ 2 / 2) * Kt ≤ (ε ^ 2 / 2) * K₀ + (|lam| * ε / 2) * P₀ +
          (|lam| * ε / 2) * Pt := by
        have hEq := hE t ht; rw [hEt, hE0] at hEq
        have hlam1 : lam * ε / 2 * P₀ ≤ |lam| * ε / 2 * P₀ := by
          have : 0 ≤ ε / 2 * P₀ := by positivity
          nlinarith [le_abs_self lam]
        have hlam2 : -(lam * ε / 2 * Pt) ≤ |lam| * ε / 2 * Pt := by
          have : 0 ≤ ε / 2 * Pt := by positivity
          nlinarith [neg_le_abs lam]
        linarith
      have h2 : (ε ^ 2 / 2) * Kt ≤ (ε ^ 2 / 2) * K₀ + (|lam| * ε / 2) * P₀ +
          (|lam| * ε / 2) * ((M / (2 * Real.pi) + 2 * Real.sqrt M * Real.sqrt Kt) * M) :=
        h1.trans (by gcongr)
      have h3 : Kt ≤ K₀ + (|lam| / ε) * P₀ + (|lam| / ε) * M ^ 2 / (2 * Real.pi) +
          (2 * |lam| / ε) * M * Real.sqrt M * Real.sqrt Kt := by
        have hmul := (le_div_iff₀' (show 0 < ε ^ 2 / 2 by positivity)).2 h2
        have hεne : ε ≠ 0 := hε.ne'
        have hrhs : ((ε ^ 2 / 2) * K₀ + (|lam| * ε / 2) * P₀ +
            (|lam| * ε / 2) * ((M / (2 * Real.pi) + 2 * Real.sqrt M * Real.sqrt Kt) * M)) /
            (ε ^ 2 / 2) =
            K₀ + (|lam| / ε) * P₀ + (|lam| / ε) * M ^ 2 / (2 * Real.pi) +
              (2 * |lam| / ε) * M * Real.sqrt M * Real.sqrt Kt := by field_simp [hεne]; ring
        rwa [hrhs] at hmul
      have h4 : (|lam| / ε) * P₀ ≤ (|lam| / ε₀) * P₀ := mul_le_mul_of_nonneg_right hinv_le hP₀
      have h5 : (|lam| / ε) * M ^ 2 / (2 * Real.pi) ≤ (|lam| / ε₀) * M ^ 2 / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)) hpi
      have h6 : (2 * |lam| / ε) * M * Real.sqrt M * Real.sqrt Kt ≤ C₂ * Real.sqrt Kt := by
        have hinv2 : 2 * |lam| / ε ≤ 2 * |lam| / ε₀ := by
          rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hinv_le zero_le_two
        simp only [C₂]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv2 hM) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      simp only [C₁]; linarith
    have hKt_le : Kt ≤ K_max := by
      simp only [K_max]; nlinarith [sq_nonneg (C₂ - Real.sqrt Kt / 2), Real.sq_sqrt hKt]
    have hu_norm : ‖u t x‖ ≤ B_max := by
      have hfrom : u t x = fromMovingFrame κ ε b t x :=
        (fromMovingFrame_toMovingFrame κ ε u t x).symm
      rw [hfrom, norm_fromMovingFrame]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt ((hgn (x - κ * t)).trans (by gcongr)))
    calc ‖u t x - wkbApprox1D κ lam ε a₀ t x‖
        ≤ ‖u t x‖ + ‖wkbApprox1D κ lam ε a₀ t x‖ := norm_sub_le _ _
      _ ≤ B_max + M₀ := add_le_add hu_norm (by rw [norm_wkbApprox1D]; exact ha₀_sup (x - κ * t))
      _ = ((B_max + M₀) / ε₀) * ε₀ := by field_simp [hε₀.ne']
      _ ≤ ((B_max + M₀) / ε₀) * ε :=
          mul_le_mul_of_nonneg_left hle.le
            (div_nonneg (add_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) hε₀.le)
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le

/-- **All-$\varepsilon > 0$ uniform WKB sup-norm approximation for $C^2$ space-time solutions**:
automatic corollary of `exists_wkb_sup_error_all_eps_of_conservation` when `Function.uncurry u`
is `ContDiff ℝ 2` (so energy conservation in the moving frame holds automatically). -/
theorem exists_wkb_sup_error_all_eps_of_contDiff (lam : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {a₀ : ℝ → ℂ} (hper₀ : Function.Periodic a₀ (2 * Real.pi)) (ha₀ : ContDiff ℝ 3 a₀) :
    ∃ C > 0, ∀ (κ ε : ℝ), 0 < ε → ∀ (K : ℤ), κ = (K : ℝ) * ε →
      ∀ u : ℝ → ℝ → ℂ, IsPeriodicSemiclassicalNLS1D ε lam T u →
        ContDiff ℝ 2 (Function.uncurry u) →
        (∀ x : ℝ, u 0 x = a₀ x * carrierWave1D κ ε 0 x) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x - wkbApprox1D κ lam ε a₀ t x‖ ≤ C * ε) ∧
        (∀ a : ℝ → ℝ → ℂ, IsEnvelopeTransportSol κ lam T a₀ a →
          ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x - a t x * carrierWave1D κ ε t x‖ ≤ C * ε) := by
  obtain ⟨C, hC, hall⟩ := exists_wkb_sup_error_all_eps_of_conservation lam hT hper₀ ha₀
  refine ⟨C, hC, fun κ ε hε K hκ u hu hC2 hu0 ↦ hall κ ε hε K hκ u hu hu0 ?_⟩
  have hb := hu.toMovingFrame hκ hε.ne'
  have hb_C2 : ContDiff ℝ 2 (Function.uncurry (toMovingFrame κ ε u)) := by
    rw [show Function.uncurry (toMovingFrame κ ε u) = fun p : ℝ × ℝ ↦
        u p.1 (p.2 + κ * p.1) * Complex.exp (-(Complex.I *
          (((κ * (p.2 + κ * p.1) - κ ^ 2 * p.1 / 2) / ε : ℝ) : ℂ))) from
      funext fun ⟨t, x⟩ ↦ by
        simp only [Function.uncurry, toMovingFrame_def, carrierWave1D_def, Complex.exp_neg]]
    have hshift : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 + κ * p.1)) :=
      contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst))
    have hphase : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
        (κ * (p.2 + κ * p.1) - κ ^ 2 * p.1 / 2) / ε) :=
      (((contDiff_const.mul (contDiff_snd.add (contDiff_const.mul contDiff_fst))).sub
        ((contDiff_const.mul contDiff_fst).div_const 2)).div_const ε)
    exact (hC2.comp hshift).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hphase)).neg)
  exact hb.semiclassicalEnergy1D_eq hb_C2

/-! ### Nontrivial plane-wave witness -/

/-- **Nontrivial witness**: for the non-constant $2\pi$-periodic envelope $a_0(x) = e^{ix}$ and
mode $K \in \mathbb{Z}$, the shifted plane wave
$e^{i((K+1)x - (\frac{\varepsilon}{2}(K+1)^2 + \lambda)t)}$ solves `IsPeriodicSemiclassicalNLS1D`
with initial datum `a₀ x * carrierWave1D (K * ε) ε 0 x`, and its exact WKB error at `(t, x)` is
`‖Complex.exp (-Complex.I * ((ε / 2 * t : ℝ) : ℂ)) - 1‖`, which is genuinely nonzero for
$\varepsilon t \notin 4\pi \mathbb{Z}$ while obeying the uniform $O(\varepsilon)$ bound. -/
theorem wkb_planeWave_shift_witness (lam : ℝ) (K : ℤ) {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) :
    let a₀ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ))
    let u : ℝ → ℝ → ℂ := fun t x ↦
      semiclassicalPlaneWave ε lam (fun _ : Fin 1 ↦ K + 1) 1 t (fun _ ↦ x)
    IsPeriodicSemiclassicalNLS1D ε lam T u ∧
    (∀ x : ℝ, u 0 x = a₀ x * carrierWave1D ((K : ℝ) * ε) ε 0 x) ∧
    (∀ t x : ℝ, ‖u t x - wkbApprox1D ((K : ℝ) * ε) lam ε a₀ t x‖ =
      ‖Complex.exp (-Complex.I * ((ε / 2 * t : ℝ) : ℂ)) - 1‖) := by
  intro a₀ u
  refine ⟨isPeriodicSemiclassicalNLS1D_planeWave hε lam T (K + 1) 1, fun x ↦ ?_, fun t x ↦ ?_⟩
  · simp only [u, a₀, semiclassicalPlaneWave_def, carrierWave1D_def, Fin.sum_univ_one,
      one_mul, mul_zero, sub_zero, ← Complex.exp_add]
    congr 1; have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    push_cast; field_simp [hεC]; ring
  · have hnorm_a₀ (y : ℝ) : ‖a₀ y‖ = 1 := by
      simp only [a₀, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hwkb_eq : wkbApprox1D ((K : ℝ) * ε) lam ε a₀ t x =
        Complex.exp (Complex.I * ((((K : ℝ) + 1) * x -
          ((ε / 2) * ((K : ℝ) ^ 2 + 2 * (K : ℝ)) + lam) * t : ℝ) : ℂ)) := by
      simp only [wkbApprox1D_def, envelopeSol_apply, carrierWave1D_def, a₀, hnorm_a₀, one_pow,
        ← Complex.exp_add]
      congr 1; have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
      push_cast; field_simp [hεC]; ring
    have hu_eq : u t x =
        wkbApprox1D ((K : ℝ) * ε) lam ε a₀ t x *
          Complex.exp (-Complex.I * ((ε / 2 * t : ℝ) : ℂ)) := by
      rw [hwkb_eq]
      simp only [u, semiclassicalPlaneWave_def, Fin.sum_univ_one, one_mul, norm_one, one_pow,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hu_eq, show wkbApprox1D ((K : ℝ) * ε) lam ε a₀ t x *
        Complex.exp (-Complex.I * ((ε / 2 * t : ℝ) : ℂ)) -
        wkbApprox1D ((K : ℝ) * ε) lam ε a₀ t x =
        wkbApprox1D ((K : ℝ) * ε) lam ε a₀ t x *
          (Complex.exp (-Complex.I * ((ε / 2 * t : ℝ) : ℂ)) - 1) by ring,
      norm_mul, norm_wkbApprox1D, hnorm_a₀, one_mul]

end TauCeti.PDE
