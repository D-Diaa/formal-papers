module

public import PaperLib.Analysis.Fourier.Uncertainty.ShiftedMellin
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Beckner's Sharp Two-Dimensional Pitt Inequality

This module establishes Beckner's (1995) sharp two-dimensional Pitt inequality for complex-valued
Schwartz functions on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms, building on the
shifted log-polar Mellin–Plancherel identities and Gamma-ratio bounds from
`PaperLib.Analysis.Fourier.Uncertainty.ShiftedMellin`.

## Main declarations

* `SchwartzMap.beckner_pitt_finTwo`: Beckner's sharp 2D Pitt inequality
  `∫ ξ, ‖ξ‖ ^ (-α) * ‖𝓕 f ξ‖ ^ 2 ≤`
  `π ^ α * (Real.Gamma ((2 - α) / 4) / Real.Gamma ((2 + α) / 4)) ^ 2 * ∫ x, ‖x‖ ^ α * ‖f x‖ ^ 2`
  for `0 ≤ α < 2`.
* `SchwartzMap.beckner_pitt_finTwo_zero`: Plancherel specialization at `α = 0`.
* `SchwartzMap.integral_rpow_norm_mul_norm_gaussian_pi_sq_finTwo`,
  `SchwartzMap.beckner_pitt_gaussian_gt_product`: exact weighted radial moments for the 2D
  self-dual Gaussian `x ↦ exp (-π ‖x‖²)` and strict failure witness for the unnormalized product
  constant `π ^ α * (Real.Gamma ((4 - α) / 4) * Real.Gamma ((4 + α) / 4))`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace LineDeriv

namespace SchwartzMap

private def shiftedPolyGaussian (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 2) ↦ holoCoord s x ^ m)
    (gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := ((π * t : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity))

private lemma shiftedPolyGaussian_apply (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedPolyGaussian m s ht x =
      holoCoord s x ^ m * Complex.exp (-((π * t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ)) := by
  rw [shiftedPolyGaussian, smulLeftCLM_apply_apply (hasTemperateGrowth_holoCoord_pow m s),
    gaussian_apply, smul_eq_mul]
  simp [Complex.ofReal_pow]

private lemma lineDerivOp_shiftedPolyGaussian_add (m : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {t : ℝ} (ht : 0 < t) :
    ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} (shiftedPolyGaussian m s ht) +
        ((s : ℂ) * Complex.I) •
          ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} (shiftedPolyGaussian m s ht) =
      (-(2 * (π : ℂ) * (t : ℂ))) • shiftedPolyGaussian (m + 1) s ht := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := ((π * t : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)
  have hderiv_dir (e x : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
      (hc : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e)) c 0) :
      ∂_{e} (shiftedPolyGaussian m s ht) x =
        ((m : ℂ) * holoCoord s x ^ (m - 1) * c +
          holoCoord s x ^ m * (-(2 * (π * t) * ⟪x, e⟫ : ℝ) : ℂ)) * g x := by
    have hcurve : HasDerivAt (fun r : ℝ ↦ x + r • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hpt0 : x + (0 : ℝ) • e = x := by simp
    have hfderiv : HasFDerivAt (shiftedPolyGaussian m s ht : EuclideanSpace ℝ (Fin 2) → ℂ)
        (fderiv ℝ (shiftedPolyGaussian m s ht : EuclideanSpace ℝ (Fin 2) → ℂ) x)
        (x + (0 : ℝ) • e) := by
      rw [hpt0]
      exact (((shiftedPolyGaussian m s ht).smooth 1).differentiable one_ne_zero x).hasFDerivAt
    have hd1 : HasDerivAt (fun r : ℝ ↦ shiftedPolyGaussian m s ht (x + r • e))
        (∂_{e} (shiftedPolyGaussian m s ht) x) 0 := by
      rw [lineDerivOp_apply_eq_fderiv]; exact hfderiv.comp_hasDerivAt (0 : ℝ) hcurve
    have hpow : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e) ^ m)
        ((m : ℂ) * holoCoord s x ^ (m - 1) * c) 0 := by
      have hg0 : HasDerivAt (fun z : ℂ ↦ z ^ m) ((m : ℂ) * holoCoord s x ^ (m - 1))
          (holoCoord s (x + (0 : ℝ) • e)) := by
        simpa [hpt0] using hasDerivAt_pow m (holoCoord s x)
      exact (hg0.scomp (0 : ℝ) hc).congr_deriv (by rw [smul_eq_mul]; ring)
    have hg_d : HasDerivAt (fun r : ℝ ↦ g (x + r • e))
        ((-(2 * (π * t) * ⟪x, e⟫ : ℝ) : ℂ) * g x) 0 := by
      have hg_f : HasFDerivAt (g : EuclideanSpace ℝ (Fin 2) → ℂ)
          (fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℂ) x) (x + (0 : ℝ) • e) := by
        rw [hpt0]; exact ((g.smooth 1).differentiable one_ne_zero x).hasFDerivAt
      have hdg := hg_f.comp_hasDerivAt (0 : ℝ) hcurve
      rw [← lineDerivOp_apply_eq_fderiv,
        lineDerivOp_gaussian_real_apply (mul_pos Real.pi_pos ht) e x] at hdg
      exact hdg
    have hfun : (fun r : ℝ ↦ shiftedPolyGaussian m s ht (x + r • e)) =
        fun r : ℝ ↦ holoCoord s (x + r • e) ^ m * g (x + r • e) := by
      ext r; rw [shiftedPolyGaussian_apply, gaussian_apply]; simp [Complex.ofReal_pow]
    rw [hfun] at hd1
    have huniq := hd1.unique (hpow.mul hg_d)
    rw [hpt0] at huniq; rw [huniq]; ring
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hc0 : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e0)) 1 0 := by
    have hfun : (fun r : ℝ ↦ holoCoord s (x + r • e0)) = fun r : ℝ ↦ holoCoord s x + (r : ℂ) := by
      ext r; simp [e0]; ring
    rw [hfun]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (holoCoord s x)
  have hc1 : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e1)) ((s : ℂ) * Complex.I) 0 := by
    have hfun : (fun r : ℝ ↦ holoCoord s (x + r • e1)) =
        fun r : ℝ ↦ holoCoord s x + ((s : ℂ) * Complex.I) * (r : ℂ) := by
      ext r; simp [e1]; ring
    rw [hfun]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      ((s : ℂ) * Complex.I)).const_add (holoCoord s x)
  rw [hderiv_dir e0 x 1 hc0, hderiv_dir e1 x ((s : ℂ) * Complex.I) hc1]
  have hi0 : ⟪x, e0⟫ = x 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0]
  have hi1 : ⟪x, e1⟫ = x 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1]
  have hg_val : g x = Complex.exp (-((π * t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ)) := by
    simp [g, gaussian_apply, Complex.ofReal_pow]
  rw [hi0, hi1, shiftedPolyGaussian_apply, hg_val]
  have hsI : ((s : ℂ) * Complex.I) ^ 2 = -1 := by rcases hs with rfl | rfl <;> simp [Complex.I_sq]
  have hps : holoCoord s x ^ (m + 1) = holoCoord s x ^ m * holoCoord s x := pow_succ _ _
  rw [hps]
  push_cast
  simp only [holoCoord_apply]
  linear_combination ((m : ℂ) * ((x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ)) ^ (m - 1) *
    Complex.exp (-((π : ℂ) * (t : ℂ)) * (‖x‖ : ℂ) ^ 2)) * hsI

private lemma fourier_shiftedPolyGaussian_apply (m : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (shiftedPolyGaussian m s ht) ξ =
      (-Complex.I) ^ m * ((t : ℂ)⁻¹ ^ (m + 1)) * holoCoord s ξ ^ m *
        Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
  induction m with
  | zero =>
    have h0 : shiftedPolyGaussian 0 s ht =
        gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := ((π * t : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; positivity) := by
      ext x; rw [shiftedPolyGaussian_apply, pow_zero, one_mul, gaussian_apply]
      simp [Complex.ofReal_pow]
    rw [h0, fourier_gaussian_real_apply (mul_pos Real.pi_pos ht) ξ, gaussian_apply]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hdiv : π / (π * t) = t⁻¹ := by field_simp [Real.pi_ne_zero, ht.ne']
    have hdiv2 : π ^ 2 / (π * t) = π / t := by field_simp [Real.pi_ne_zero, ht.ne']
    rw [hfin, hdiv, hdiv2]; simp [Complex.ofReal_pow]
  | succ m ih =>
    have hD := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) ↦ 𝓕 u ξ)
      (lineDerivOp_shiftedPolyGaussian_add m hs ht)
    rw [FourierAdd.fourier_add, FourierSMul.fourier_smul, FourierSMul.fourier_smul,
      add_apply, smul_apply, smul_apply, fourier_lineDerivOp_apply, fourier_lineDerivOp_apply] at hD
    have hi0 : ⟪ξ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = ξ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    have hi1 : ⟪ξ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = ξ 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    rw [hi0, hi1] at hD
    simp only [smul_eq_mul] at hD
    have hne : (-(2 * (π : ℂ) * (t : ℂ))) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr ht.ne'))
    apply mul_left_cancel₀ hne
    rw [← hD, ih]
    simp only [holoCoord_apply, pow_succ]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [htC]

private lemma integrableOn_Ioc_rpow_zero_one {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun r : ℝ ↦ r ^ s) (Ioc (0 : ℝ) 1) volume := by
  have hG : IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ ((s + 1) - 1)) (Ioc (0 : ℝ) 1) volume :=
    (Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)).mono_set Ioc_subset_Ioi_self
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ r ^ s) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦
      Or.inl (mem_Ioc.mp hr).1.ne').aestronglyMeasurable measurableSet_Ioc
  refine (hG.const_mul (Real.exp 1)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), add_sub_cancel_right]
  calc r ^ s = (Real.exp 1 * Real.exp (-1)) * r ^ s := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ (Real.exp 1 * Real.exp (-r)) * r ^ s := by
        have hexp : Real.exp (-1) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
        gcongr
    _ = Real.exp 1 * (Real.exp (-r) * r ^ s) := by ring

private lemma exists_bound_schwartz_finTwo'' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖f x‖ ≤ C ∧ ‖x‖ ^ 2 * ‖f x‖ ≤ C := by
  let C0 := SchwartzMap.seminorm ℝ 0 0 f
  let C2 := SchwartzMap.seminorm ℝ 2 0 f
  refine ⟨max 0 (max C0 C2), le_max_left _ _, fun x ↦ ?_⟩
  have h0 : ‖f x‖ ≤ C0 := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 f x
  have h2 : ‖x‖ ^ 2 * ‖f x‖ ≤ C2 := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 2 0 f x
  exact ⟨h0.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    h2.trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private lemma integrable_rpow_shifted_mul_finTwo' (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-α / 2 - 1) * ‖g x‖) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_finTwo'' g
  have hIoc : IntegrableOn (fun p : ℝ × ℝ ↦ C * p.1 ^ (-α / 2))
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C * r ^ (-α / 2)) (Ioc (0 : ℝ) 1) volume :=
      (integrableOn_Ioc_rpow_zero_one (show (-1 : ℝ) < -α / 2 by linarith)).const_mul _
    have hmul : Integrable (fun p : ℝ × ℝ ↦ (C * p.1 ^ (-α / 2)) * (1 : ℝ))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hIoi : IntegrableOn (fun p : ℝ × ℝ ↦ C * p.1 ^ (-2 - α / 2))
      (Ioi (1 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C * r ^ (-2 - α / 2)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (show (-2 - α / 2 : ℝ) < -1 by linarith) zero_lt_one).const_mul _
    have hmul : Integrable (fun p : ℝ × ℝ ↦ (C * p.1 ^ (-2 - α / 2)) * (1 : ℝ))
        ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (-π) π))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (‖polarVec2D p.1 p.2‖ ^ (-α / 2 - 1) * ‖g (polarVec2D p.1 p.2)‖))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ‖polarVec2D p.1 p.2‖ ^ (-α / 2 - 1) :=
      (continuous_norm.comp continuous_polarVec2D).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × ℝ ↦ ‖g (polarVec2D p.1 p.2)‖ :=
      (continuous_norm.comp (g.continuous.comp continuous_polarVec2D)).measurable
    exact (measurable_fst.smul (h1.mul h2)).aestronglyMeasurable
  have hunion : Ioi (0 : ℝ) ×ˢ Ioo (-π) π =
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π) ∪ (Ioi (1 : ℝ) ×ˢ Ioo (-π) π) := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hunion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine hIoc.mono' (hm.mono_set (by intro p hp; exact ⟨Ioc_subset_Ioi_self hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := hp.1.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity),
      ← mul_assoc]
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one p.1]
    rw [← Real.rpow_add hr, show (1 : ℝ) + (-α / 2 - 1) = -α / 2 by ring,
      mul_comm (p.1 ^ (-α / 2))]
    gcongr
    exact (hbd (polarVec2D p.1 p.2)).1
  · refine hIoi.mono'
      (hm.mono_set (by intro p hp; exact ⟨Ioi_subset_Ioi zero_le_one hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := zero_lt_one.trans hp.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
    have h2 := (hbd (polarVec2D p.1 p.2)).2
    rw [norm_polarVec2D_of_nonneg hr.le] at h2
    have hpow : p.1 * p.1 ^ (-α / 2 - 1) = p.1 ^ (-2 - α / 2) * p.1 ^ 2 := by
      conv_lhs => arg 1; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr, show p.1 ^ 2 = p.1 ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hr]
      congr 1; ring
    calc p.1 * (p.1 ^ (-α / 2 - 1) * ‖g (polarVec2D p.1 p.2)‖)
        = (p.1 * p.1 ^ (-α / 2 - 1)) * ‖g (polarVec2D p.1 p.2)‖ := by ring
      _ = p.1 ^ (-2 - α / 2) * (p.1 ^ 2 * ‖g (polarVec2D p.1 p.2)‖) := by rw [hpow]; ring
      _ ≤ p.1 ^ (-2 - α / 2) * C := by gcongr
      _ = C * p.1 ^ (-2 - α / 2) := by ring

private lemma integrable_rpow_mul_norm_sq_finTwo' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {β : ℝ} (hβ : -2 < β) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ β * ‖f x‖ ^ 2) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  let N : ℕ := Nat.ceil (max 0 β) + 2
  have hN_two : 2 + max 0 β ≤ (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil (max 0 β)]
  have h0 : 0 ≤ max 0 β := le_max_left 0 β
  have hb : β ≤ max 0 β := le_max_right 0 β
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_beta : β ≤ (N : ℝ) := by linarith
  have hexp_lt : 1 + β - 2 * (N : ℝ) < -1 := by linarith
  let C0 := SchwartzMap.seminorm ℝ 0 0 f
  let CN := SchwartzMap.seminorm ℝ N 0 f
  let C : ℝ := max 0 (max C0 CN)
  have hC : 0 ≤ C := le_max_left _ _
  have hbd0 (x : EuclideanSpace ℝ (Fin 2)) : ‖f x‖ ≤ C := by
    have h0 : ‖f x‖ ≤ C0 := by
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 f x
    exact h0.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hbdN (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ N * ‖f x‖ ≤ C := by
    have hN : ‖x‖ ^ N * ‖f x‖ ≤ CN := by
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ N 0 f x
    exact hN.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hIoc : IntegrableOn (fun p : ℝ × ℝ ↦ C ^ 2 * p.1 ^ (1 + β))
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C ^ 2 * r ^ (1 + β)) (Ioc (0 : ℝ) 1) volume :=
      (integrableOn_Ioc_rpow_zero_one (show (-1 : ℝ) < 1 + β by linarith)).const_mul _
    have hmul : Integrable (fun p : ℝ × ℝ ↦ (C ^ 2 * p.1 ^ (1 + β)) * (1 : ℝ))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hIoi : IntegrableOn (fun p : ℝ × ℝ ↦ C ^ 2 * p.1 ^ (1 + β - 2 * (N : ℝ)))
      (Ioi (1 : ℝ) ×ˢ Ioo (-π) π) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C ^ 2 * r ^ (1 + β - 2 * (N : ℝ))) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one).const_mul _
    have hmul :
        Integrable (fun p : ℝ × ℝ ↦ (C ^ 2 * p.1 ^ (1 + β - 2 * (N : ℝ))) * (1 : ℝ))
          ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (-π) π))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (‖polarVec2D p.1 p.2‖ ^ β * ‖f (polarVec2D p.1 p.2)‖ ^ 2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ‖polarVec2D p.1 p.2‖ ^ β :=
      (continuous_norm.comp continuous_polarVec2D).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × ℝ ↦ ‖f (polarVec2D p.1 p.2)‖ ^ 2 :=
      ((continuous_norm.comp (f.continuous.comp continuous_polarVec2D)).pow 2).measurable
    exact (measurable_fst.smul (h1.mul h2)).aestronglyMeasurable
  have hunion : Ioi (0 : ℝ) ×ˢ Ioo (-π) π =
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π) ∪ (Ioi (1 : ℝ) ×ˢ Ioo (-π) π) := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hunion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine hIoc.mono' (hm.mono_set (by intro p hp; exact ⟨Ioc_subset_Ioi_self hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := hp.1.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity),
      ← mul_assoc]
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one p.1]
    rw [← Real.rpow_add hr, mul_comm (p.1 ^ (1 + β))]
    gcongr
    exact hbd0 (polarVec2D p.1 p.2)
  · refine hIoi.mono'
      (hm.mono_set (by intro p hp; exact ⟨Ioi_subset_Ioi zero_le_one hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := zero_lt_one.trans hp.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
    have h2 := hbdN (polarVec2D p.1 p.2)
    rw [norm_polarVec2D_of_nonneg hr.le] at h2
    have hsq : p.1 ^ (2 * N) * ‖f (polarVec2D p.1 p.2)‖ ^ 2 ≤ C ^ 2 := by
      have hmul : (p.1 ^ N * ‖f (polarVec2D p.1 p.2)‖) ^ 2 ≤ C ^ 2 := by gcongr
      calc p.1 ^ (2 * N) * ‖f (polarVec2D p.1 p.2)‖ ^ 2
          = (p.1 ^ N * ‖f (polarVec2D p.1 p.2)‖) ^ 2 := by rw [pow_mul]; ring
        _ ≤ C ^ 2 := hmul
    have hpow : p.1 * p.1 ^ β = p.1 ^ (1 + β - 2 * (N : ℝ)) * p.1 ^ (2 * N) := by
      conv_lhs => arg 1; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr, show p.1 ^ (2 * N) = p.1 ^ ((2 * N : ℕ) : ℝ) by norm_cast,
        ← Real.rpow_add hr]
      congr 1; push_cast; ring
    calc p.1 * (p.1 ^ β * ‖f (polarVec2D p.1 p.2)‖ ^ 2)
        = (p.1 * p.1 ^ β) * ‖f (polarVec2D p.1 p.2)‖ ^ 2 := by ring
      _ = p.1 ^ (1 + β - 2 * (N : ℝ)) * (p.1 ^ (2 * N) * ‖f (polarVec2D p.1 p.2)‖ ^ 2) := by
          rw [hpow]; ring
      _ ≤ p.1 ^ (1 + β - 2 * (N : ℝ)) * C ^ 2 := by gcongr
      _ = C ^ 2 * p.1 ^ (1 + β - 2 * (N : ℝ)) := by ring

private lemma star_holoCoord_polarVec2D'' {s : ℝ} (hs : s = 1 ∨ s = -1) (r θ : ℝ) :
    star (holoCoord s (polarVec2D r θ)) =
      (r : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ)) := by
  rw [holoCoord_apply, polarVec2D_apply_zero, polarVec2D_apply_one]
  have h1 : ((r * Real.cos θ : ℝ) : ℂ) + (s : ℂ) * Complex.I * ((r * Real.sin θ : ℝ) : ℂ) =
      (r : ℂ) * Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) := by
    rw [show Complex.I * (s : ℂ) * (θ : ℂ) = (((s * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I]
    push_cast
    rcases hs with rfl | rfl <;> simp <;> ring
  rw [h1, star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma integral_shiftedMellin_weighted' (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) (k : ℤ) (τ : ℝ) :
    let m : ℕ := k.natAbs
    let s : ℝ := if 0 ≤ k then 1 else -1
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        g x * (star (holoCoord s x)) ^ m *
          (‖x‖ : ℂ) ^ (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
        g x * (star (holoCoord s x)) ^ m *
          (‖x‖ : ℂ) ^ (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ))) =
        (2 * (π : ℂ)) * shiftedMellinMode g α k τ := by
  intro m s
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hsm : s * (m : ℝ) = (k : ℝ) := by
    dsimp [s, m]
    split_ifs with hk
    · rw [one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg hk]
    · push Not at hk
      rw [neg_one_mul, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hk.le, Int.cast_neg, neg_neg]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      g x * (star (holoCoord s x)) ^ m *
        (‖x‖ : ℂ) ^ (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) volume := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        g x * (star (holoCoord s x)) ^ m *
          (‖x‖ : ℂ) ^ (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) volume :=
      (((g.continuous.measurable.mul
        ((Complex.conjCLE.continuous.comp (continuous_holoCoord s)).pow m).measurable).mul
        ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const
          _))).aestronglyMeasurable
    refine (integrable_rpow_shifted_mul_finTwo' g hα_lo hα_hi).mono' hm
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx
      have hne : -((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [norm_zero, Complex.ofReal_zero, Complex.zero_cpow hne]
      simp only [mul_zero, norm_zero]
      positivity
    · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_mul, norm_mul, norm_pow, norm_star, norm_holoCoord hs,
        Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      have hre : (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ))).re =
          -(m : ℝ) + (-α / 2 - 1) := by simp; ring
      rw [hre, Real.rpow_add hnpos, Real.rpow_neg hnpos.le, Real.rpow_natCast]
      have hcancel : ‖x‖ ^ m * (‖x‖ ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m hnpos.ne')
      calc ‖g x‖ * ‖x‖ ^ m * ((‖x‖ ^ m)⁻¹ * ‖x‖ ^ (-α / 2 - 1))
          = ‖g x‖ * (‖x‖ ^ m * (‖x‖ ^ m)⁻¹) * ‖x‖ ^ (-α / 2 - 1) := by ring
        _ = ‖x‖ ^ (-α / 2 - 1) * ‖g x‖ := by rw [hcancel]; ring
        _ ≤ ‖x‖ ^ (-α / 2 - 1) * ‖g x‖ := le_rfl
  refine ⟨hint, ?_⟩
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hint]
  have hsub := (integral_comp_exp (fun r : ℝ ↦
    r • ∫ θ in (0 : ℝ)..(2 * π), g (polarVec2D r θ) * (star (holoCoord s (polarVec2D r θ))) ^ m *
      (‖polarVec2D r θ‖ : ℂ) ^
        (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ))))).symm
  rw [hsub, shiftedMellinMode_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp.ne'
  have hinner : (∫ θ in (0 : ℝ)..(2 * π),
        g (polarVec2D (Real.exp u) θ) * (star (holoCoord s (polarVec2D (Real.exp u) θ))) ^ m *
          (‖polarVec2D (Real.exp u) θ‖ : ℂ) ^
            (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) =
      ((Real.exp u : ℂ) ^ (-(1 + ((α / 2 : ℝ) : ℂ)) - Complex.I * (τ : ℂ))) *
        ∫ θ in (0 : ℝ)..(2 * π),
          g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [star_holoCoord_polarVec2D'' hs, norm_polarVec2D_of_nonneg hexp.le, mul_pow,
      ← Complex.exp_nat_mul]
    have hpow_r : (Real.exp u : ℂ) ^ m *
        (Real.exp u : ℂ) ^ (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ))) =
        (Real.exp u : ℂ) ^ (-(1 + ((α / 2 : ℝ) : ℂ)) - Complex.I * (τ : ℂ)) := by
      rw [← Complex.cpow_natCast (Real.exp u : ℂ) m, ← Complex.cpow_add _ _ hexp_ne]; congr 1; ring
    have hang : (m : ℂ) * (-Complex.I * (s : ℂ) * (θ : ℂ)) = -Complex.I * (k : ℂ) * (θ : ℂ) := by
      have hsmC : (s : ℂ) * (m : ℂ) = (k : ℂ) := by exact_mod_cast hsm
      linear_combination -Complex.I * (θ : ℂ) * hsmC
    rw [hang]
    calc g (polarVec2D (Real.exp u) θ) *
          ((Real.exp u : ℂ) ^ m * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) *
          (Real.exp u : ℂ) ^ (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)))
        = ((Real.exp u : ℂ) ^ m *
            (Real.exp u : ℂ) ^ (-((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)))) *
            (g (polarVec2D (Real.exp u) θ) *
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
      _ = _ := by rw [hpow_r]
  rw [hinner, shiftedAngularModeLift_apply, angularModeLift_apply, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div]
  have hang_f : (∫ θ in (0 : ℝ)..(2 * π),
        (fourier (-k) (θ : AddCircle (2 * π)) : ℂ) • logPolarLift g u θ) =
      (Real.exp u : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
        g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    rw [fourier_coe_apply, smul_eq_mul, logPolarLift_apply]
    have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hexp_eq : Complex.exp (2 * ↑π * Complex.I * ↑(-k) * ↑θ / ↑(2 * π)) =
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; field_simp [hpi]
    rw [hexp_eq]; ring
  have hpow_u : (Real.exp u : ℂ) *
      (Real.exp u : ℂ) ^ (-(1 + ((α / 2 : ℝ) : ℂ)) - Complex.I * (τ : ℂ)) =
      (Real.exp (-α / 2 * u) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (Real.exp u : ℂ)]
    rw [← Complex.cpow_add _ _ hexp_ne,
      Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log hexp.le, Real.log_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
  calc (Real.exp u : ℂ) * ((Real.exp u : ℂ) *
        ((Real.exp u : ℂ) ^ (-(1 + ((α / 2 : ℝ) : ℂ)) - Complex.I * (τ : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * π),
            g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))))
      = ((Real.exp u : ℂ) *
          (Real.exp u : ℂ) ^ (-(1 + ((α / 2 : ℝ) : ℂ)) - Complex.I * (τ : ℂ))) *
          ((Real.exp u : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            g (polarVec2D (Real.exp u) θ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
    _ = ((Real.exp (-α / 2 * u) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) *
          (∫ θ in (0 : ℝ)..(2 * π),
            (fourier (-k) (θ : AddCircle (2 * π)) : ℂ) • logPolarLift g u θ) := by
        rw [hpow_u, hang_f]
    _ = _ := by
        rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
        have hsub0 : (2 * π - 0 : ℝ) = 2 * π := sub_zero _
        exact congrArg
          (fun T : ℝ ↦ ∫ x in (0 : ℝ)..(2 * π),
            (fourier (-k) (x : AddCircle T) : ℂ) • logPolarLift g u x)
          hsub0.symm

private lemma integrable_gamma_real_scaled'' {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-(c * t)) = c ^ (-r) * Real.Gamma r := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (r - 1)) 0 hc).mpr
    (by simpa using Real.GammaIntegral_convergent hr)
  have hcongr (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      c ^ (-(r - 1)) * (Real.exp (-(c * t)) * (c * t) ^ (r - 1)) =
        t ^ (r - 1) * Real.exp (-(c * t)) := by
    have ht0 : 0 < t := ht
    rw [Real.mul_rpow hc.le ht0.le]
    have hcan : c ^ (-(r - 1)) * c ^ (r - 1) = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc c ^ (-(r - 1)) * (Real.exp (-(c * t)) * (c ^ (r - 1) * t ^ (r - 1)))
        = (c ^ (-(r - 1)) * c ^ (r - 1)) * (t ^ (r - 1) * Real.exp (-(c * t))) := by ring
      _ = _ := by rw [hcan, one_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-(c * t))) (Ioi 0) volume :=
    IntegrableOn.congr_fun (hcomp.const_mul (c ^ (-(r - 1)))) hcongr measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun v : ℝ ↦ Real.exp (-v) * v ^ (r - 1)) 0 hc,
    mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hr, ← mul_assoc, ← Real.rpow_neg_one,
    ← Real.rpow_add hc, show -(r - 1) + -1 = -r by ring]

private lemma integrable_gamma_real_inv_scaled'' {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-r - 1) * Real.exp (-(c / t)) = c ^ (-r) * Real.Gamma r := by
  have hsub_eq (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) :
      (|(-1 : ℝ) * w ^ (-1 - 1 : ℝ)|) •
        ((w ^ (-1 : ℝ)) ^ (-r - 1) * Real.exp (-(c / w ^ (-1 : ℝ)))) =
        w ^ (r - 1) * Real.exp (-(c * w)) := by
    have hw0 : 0 < w := hw
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _), smul_eq_mul,
      ← Real.rpow_mul hw0.le, show (-1 : ℝ) * (-r - 1) = r + 1 by ring, ← mul_assoc,
      ← Real.rpow_add hw0, show (-1 - 1 : ℝ) + (r + 1) = r - 1 by ring, Real.rpow_neg_one,
      div_inv_eq_mul]
  have himg : (fun w : ℝ ↦ w ^ (-1 : ℝ)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨w, hw, rfl⟩; exact Real.rpow_pos_of_pos hw _
    · intro ht; exact ⟨t⁻¹, inv_pos.mpr ht, by rw [Real.rpow_neg_one, inv_inv]⟩
  have hbase := integrable_gamma_real_scaled'' hr hc
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (Ioi 0) volume := by
    rw [← himg]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun w hw ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hw).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn (by norm_num : (-1 : ℝ) ≠ 0)).mono
        (fun w hw ↦ le_of_lt (mem_Ioi.mp hw))) _).mpr ?_
    exact hbase.1.congr_fun (fun w hw ↦ (hsub_eq w hw).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [← integral_comp_rpow_Ioi
    (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (p := (-1 : ℝ)) (by norm_num), ← hbase.2]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := hw
  have h1 := hsub_eq w hw
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _)] at h1
  exact h1

private lemma gamma_integral_scaled'' {a : ℂ} (ha : 0 < a.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-a) * Complex.Gamma a := by
  have hG : Complex.Gamma a = ∫ v in Ioi (0 : ℝ), (Real.exp (-v) : ℂ) * (v : ℂ) ^ (a - 1) := by
    rw [Complex.Gamma_eq_integral ha, Complex.GammaIntegral]
  have hscale := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (Real.exp (-v) : ℂ) * (v : ℂ) ^ (a - 1)) 0 hc
  rw [mul_zero, ← hG, Complex.real_smul] at hscale
  have hpull : (∫ t in Ioi (0 : ℝ), (Real.exp (-(c * t)) : ℂ) * ((c * t : ℝ) : ℂ) ^ (a - 1)) =
      (c : ℂ) ^ (a - 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le ht0.le,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [hpull] at hscale
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hcne) : (c : ℂ) ^ (a - 1) ≠ 0)
  rw [hscale, ← mul_assoc]
  congr 1
  rw [← Complex.cpow_add _ _ hcne, show a - 1 + -a = (-1 : ℂ) by ring,
    Complex.cpow_neg_one, Complex.ofReal_inv]

private lemma gamma_integral_inv_scaled'' {b : ℂ} (hb : 0 < b.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-b - 1) * Complex.exp (-((c / t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-b) * Complex.Gamma b := by
  have hsub := (integral_comp_rpow_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ (-b - 1) * Complex.exp (-((c / t : ℝ) : ℂ)))
    (p := (-1 : ℝ)) (by norm_num)).symm
  rw [hsub, ← gamma_integral_scaled'' hb hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := hw
  rw [abs_neg, abs_one, one_mul, Complex.real_smul, Real.rpow_neg_one, div_inv_eq_mul]
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  have hw2 : ((w ^ (-1 - 1 : ℝ) : ℝ) : ℂ) = (w : ℂ) ^ (-2 : ℂ) := by
    rw [show (-1 - 1 : ℝ) = (-2 : ℝ) by norm_num, Complex.ofReal_cpow hw0.le]; norm_num
  have hwinv : ((w⁻¹ : ℝ) : ℂ) ^ (-b - 1) = (w : ℂ) ^ (b + 1) := by
    rw [Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (inv_ne_zero hw_ne),
      Complex.cpow_def_of_ne_zero hw_ne, ← Complex.ofReal_inv,
      ← Complex.ofReal_log (inv_nonneg.mpr hw0.le), Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log hw0.le]
    congr 1; ring
  rw [hw2, hwinv, ← mul_assoc, ← Complex.cpow_add _ _ hw_ne,
    show (-2 : ℂ) + (b + 1) = b - 1 by ring]

private lemma nonpole_of_re_pos'' {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm
  have h := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

private def pittPhase (m : ℕ) (α τ : ℝ) : ℂ :=
  (-Complex.I) ^ m * (π : ℂ) ^ (((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) *
    Complex.Gamma (((m : ℂ) + 1 - ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)) / 2) /
    Complex.Gamma (((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) / 2)

private lemma norm_pittPhase_le (m : ℕ) {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 2) (τ : ℝ) :
    ‖pittPhase m α τ‖ ≤
      π ^ (α / 2) * (Real.Gamma ((2 - α) / 4) / Real.Gamma ((2 + α) / 4)) := by
  let x : ℝ := ((m : ℝ) + 1 - α / 2) / 2
  let x' : ℝ := ((m : ℝ) + 1 + α / 2) / 2
  let y : ℝ := τ / 2
  have hx : 0 < x := by
    dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hxx' : x ≤ x' := by dsimp [x, x']; linarith
  have hnum_eq : ((m : ℂ) + 1 - ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)) / 2 =
      (x : ℂ) + (y : ℂ) * Complex.I := by
    dsimp [x, y]; push_cast; ring
  have hden_conj : ((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) / 2 =
      star ((x' : ℂ) + (y : ℂ) * Complex.I) := by
    dsimp [x', y]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [pittPhase, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ)).re = α / 2 by simp,
    hnum_eq, hden_conj, RCLike.star_def, Complex.Gamma_conj, Complex.norm_conj,
    mul_div_assoc, ← norm_div]
  have hv := Complex.norm_gamma_div_gamma_le hx hxx' y
  have hu_le : (1 / 2 : ℝ) ≤ ((m : ℝ) + 1) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha := Real.gamma_div_gamma_antitone (show 0 ≤ α / 4 by linarith)
    (show α / 4 < 1 / 2 by linarith) hu_le
  have hx_eq : x = ((m : ℝ) + 1) / 2 - α / 4 := by dsimp [x]; ring
  have hx'_eq : x' = ((m : ℝ) + 1) / 2 + α / 4 := by dsimp [x']; ring
  have h0_sub : (1 / 2 : ℝ) - α / 4 = (2 - α) / 4 := by ring
  have h0_add : (1 / 2 : ℝ) + α / 4 = (2 + α) / 4 := by ring
  rw [hx_eq, hx'_eq] at hv ⊢
  rw [h0_sub, h0_add] at ha
  exact mul_le_mul_of_nonneg_left (hv.trans ha) (Real.rpow_pos_of_pos Real.pi_pos _).le

private lemma rpow_pi_norm_sq_cancel'' {m : ℕ} {α r : ℝ} (hr : r = ((m : ℝ) + 1 + α / 2) / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖x‖ ^ m * (π * ‖x‖ ^ 2) ^ (-r) = π ^ (-r) * ‖x‖ ^ (-α / 2 - 1) := by
  rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖),
    show (‖x‖ ^ 2) ^ (-r) = ‖x‖ ^ (2 * (-r)) by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]; norm_num,
    show 2 * (-r) = -(m : ℝ) + (-α / 2 - 1) by rw [hr]; ring,
    Real.rpow_add (norm_pos_iff.mpr hx), Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  have hcan : ‖x‖ ^ m * (‖x‖ ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m (norm_pos_iff.mpr hx).ne')
  calc ‖x‖ ^ m * (π ^ (-r) * ((‖x‖ ^ m)⁻¹ * ‖x‖ ^ (-α / 2 - 1)))
      = (‖x‖ ^ m * (‖x‖ ^ m)⁻¹) * (π ^ (-r) * ‖x‖ ^ (-α / 2 - 1)) := by ring
    _ = π ^ (-r) * ‖x‖ ^ (-α / 2 - 1) := by rw [hcan, one_mul]

private lemma integrable_pitt_subord_lhs' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (m : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2)
    {a : ℂ} (ha_re : a.re = ((m : ℝ) + 1 - α / 2) / 2) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 : ℂ) ^ (a - 1) * f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have ha_pos : 0 < a.re := by rw [ha_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 : ℂ) ^ (a - 1) * f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.1 : ℂ) ^ (a - 1) :=
      (Complex.continuous_ofReal.comp continuous_fst).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ f p.2 :=
      (f.continuous.comp continuous_snd).measurable
    have h3 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (star (holoCoord s p.2)) ^ m :=
      ((Complex.conjCLE.continuous.comp
        ((continuous_holoCoord s).comp continuous_snd)).pow m).measurable
    have h4 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((π * p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
    exact (((h1.mul h2).mul h3).mul h4).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  have hzero : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hx_prop (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
      Integrable (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))) (volume.restrict (Ioi (0 : ℝ))) ∧
        ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))‖ =
          π ^ (-a.re) * Real.Gamma a.re * (‖x‖ ^ (-(-α) / 2 - 1) * ‖f x‖) := by
    have hc : 0 < π * ‖x‖ ^ 2 := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hx) 2)
    have hbase := integrable_gamma_real_scaled'' ha_pos hc
    have hnorm (t : ℝ) (ht : 0 < t) :
        ‖(t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))‖ =
          (‖f x‖ * ‖x‖ ^ m) * (t ^ (a.re - 1) * Real.exp (-(π * ‖x‖ ^ 2 * t))) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_star, norm_holoCoord hs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        show π * t * ‖x‖ ^ 2 = π * ‖x‖ ^ 2 * t by ring]
      ring
    have ha_re' : a.re = ((m : ℝ) + 1 + (-α) / 2) / 2 := by rw [ha_re]; ring
    refine ⟨(hbase.1.const_mul (‖f x‖ * ‖x‖ ^ m)).mono' ?_ ?_, ?_⟩
    · have hm1 : Measurable fun t : ℝ ↦ (t : ℂ) ^ (a - 1) :=
        Complex.continuous_ofReal.measurable.pow_const _
      have hm2 : Measurable fun t : ℝ ↦ Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
      exact (((hm1.mul measurable_const).mul measurable_const).mul hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [hnorm t ht]
    · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hnorm t ht, integral_const_mul,
        hbase.2, show ‖f x‖ * ‖x‖ ^ m * ((π * ‖x‖ ^ 2) ^ (-a.re) * Real.Gamma a.re) =
          ‖f x‖ * (‖x‖ ^ m * (π * ‖x‖ ^ 2) ^ (-a.re)) * Real.Gamma a.re by ring,
        rpow_pi_norm_sq_cancel'' ha_re' hx]
      ring
  refine ⟨by filter_upwards [hzero] with x hx; exact (hx_prop x hx).1, ?_⟩
  refine ((integrable_rpow_shifted_mul_finTwo' f (α := -α) (by linarith) (by linarith)).const_mul
    (π ^ (-a.re) * Real.Gamma a.re)).congr ?_
  filter_upwards [hzero] with x hx; exact (hx_prop x hx).2.symm

private lemma integrable_pitt_subord_rhs' (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (m : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2)
    {b : ℂ} (hb_re : b.re = ((m : ℝ) + 1 + α / 2) / 2) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Complex.I ^ m * (p.1 : ℂ) ^ (-b - 1) * 𝓕 f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * ‖p.2‖ ^ 2 / p.1 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hb_pos : 0 < b.re := by rw [hb_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Complex.I ^ m * (p.1 : ℂ) ^ (-b - 1) * 𝓕 f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * ‖p.2‖ ^ 2 / p.1 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.1 : ℂ) ^ (-b - 1) :=
      (Complex.continuous_ofReal.comp continuous_fst).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 𝓕 f p.2 :=
      ((𝓕 f).continuous.comp continuous_snd).measurable
    have h3 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (star (holoCoord s p.2)) ^ m :=
      ((Complex.conjCLE.continuous.comp
        ((continuous_holoCoord s).comp continuous_snd)).pow m).measurable
    have h4 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((π * ‖p.2‖ ^ 2 / p.1 : ℝ) : ℂ)) :=
      Complex.continuous_exp.measurable.comp
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul ((continuous_norm.comp continuous_snd).pow 2).measurable).div
            measurable_fst)).neg
    exact ((((measurable_const.mul h1).mul h2).mul h3).mul h4).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  have hzero : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hξ_prop (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ξ ≠ 0) :
      Integrable (fun t : ℝ ↦ Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ *
          (star (holoCoord s ξ)) ^ m * Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)))
          (volume.restrict (Ioi (0 : ℝ))) ∧
        ∫ t in Ioi (0 : ℝ), ‖Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ *
          (star (holoCoord s ξ)) ^ m * Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ))‖ =
          π ^ (-b.re) * Real.Gamma b.re * (‖ξ‖ ^ (-α / 2 - 1) * ‖𝓕 f ξ‖) := by
    have hc : 0 < π * ‖ξ‖ ^ 2 := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hξ) 2)
    have hbase := integrable_gamma_real_inv_scaled'' hb_pos hc
    have hnorm (t : ℝ) (ht : 0 < t) :
        ‖Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ * (star (holoCoord s ξ)) ^ m *
          Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ))‖ =
          (‖𝓕 f ξ‖ * ‖ξ‖ ^ m) * (t ^ (-b.re - 1) * Real.exp (-(π * ‖ξ‖ ^ 2 / t))) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
        norm_pow, norm_star, norm_holoCoord hs, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re]
      ring
    refine ⟨(hbase.1.const_mul (‖𝓕 f ξ‖ * ‖ξ‖ ^ m)).mono' ?_ ?_, ?_⟩
    · have hm1 : Measurable fun t : ℝ ↦ (t : ℂ) ^ (-b - 1) :=
        Complex.continuous_ofReal.measurable.pow_const _
      have hm2 : Measurable fun t : ℝ ↦ Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)) :=
        Complex.continuous_exp.measurable.comp
          (Complex.continuous_ofReal.measurable.comp (measurable_const.div measurable_id)).neg
      exact ((((measurable_const.mul hm1).mul measurable_const).mul measurable_const).mul
        hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [hnorm t ht]
    · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hnorm t ht, integral_const_mul,
        hbase.2, show ‖𝓕 f ξ‖ * ‖ξ‖ ^ m * ((π * ‖ξ‖ ^ 2) ^ (-b.re) * Real.Gamma b.re) =
          ‖𝓕 f ξ‖ * (‖ξ‖ ^ m * (π * ‖ξ‖ ^ 2) ^ (-b.re)) * Real.Gamma b.re by ring,
        rpow_pi_norm_sq_cancel'' hb_re hξ]
      ring
  refine ⟨by filter_upwards [hzero] with ξ hξ; exact (hξ_prop ξ hξ).1, ?_⟩
  refine ((integrable_rpow_shifted_mul_finTwo' (𝓕 f) hα_lo hα_hi).const_mul
    (π ^ (-b.re) * Real.Gamma b.re)).congr ?_
  filter_upwards [hzero] with ξ hξ; exact (hξ_prop ξ hξ).2.symm

private lemma shiftedMellinMode_fourier_neg (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) (k : ℤ) (τ : ℝ) :
    shiftedMellinMode (𝓕 f) α k (-τ) =
      pittPhase k.natAbs α τ * shiftedMellinMode f (-α) k τ := by
  let m : ℕ := k.natAbs
  let s : ℝ := if 0 ≤ k then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  let a : ℂ := ((m : ℂ) + 1 - ((α / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)) / 2
  let b : ℂ := ((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) / 2
  have ha_re : a.re = ((m : ℝ) + 1 - α / 2) / 2 := by simp [a]
  have hb_re : b.re = ((m : ℝ) + 1 + α / 2) / 2 := by simp [b]
  have ha_pos : 0 < a.re := by rw [ha_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb_pos : 0 < b.re := by rw [hb_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let HL : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t x ↦
    (t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
      Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))
  let HR : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t ξ ↦
    Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ * (star (holoCoord s ξ)) ^ m *
      Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ))
  have hparseval_t {t : ℝ} (ht : 0 < t) :
      (∫ x : EuclideanSpace ℝ (Fin 2), HL t x) = ∫ ξ : EuclideanSpace ℝ (Fin 2), HR t ξ := by
    have hp := SchwartzMap.integral_inner_fourier_fourier (shiftedPolyGaussian m s ht) f
    have hL : (∫ x : EuclideanSpace ℝ (Fin 2), HL t x) =
        (t : ℂ) ^ (a - 1) *
          ∫ x : EuclideanSpace ℝ (Fin 2), inner ℂ (shiftedPolyGaussian m s ht x) (f x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [HL]
      rw [RCLike.inner_apply', RCLike.star_def, shiftedPolyGaussian_apply, map_mul, map_pow,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
        ← RCLike.star_def]
      have hexp :
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ)) =
            Complex.exp (-((π * t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ)) := by
        congr 1; push_cast; ring
      rw [hexp]; ring
    have hR : (∫ ξ : EuclideanSpace ℝ (Fin 2), HR t ξ) =
        (t : ℂ) ^ (a - 1) *
          ∫ ξ : EuclideanSpace ℝ (Fin 2), inner ℂ (𝓕 (shiftedPolyGaussian m s ht) ξ) (𝓕 f ξ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [HR]
      rw [RCLike.inner_apply', RCLike.star_def, fourier_shiftedPolyGaussian_apply m hs ht, map_mul,
        map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, Complex.conj_I, neg_neg,
        map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
        Complex.conj_ofReal, ← RCLike.star_def]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hpow_t : (t : ℂ) ^ (a - 1) * ((t : ℂ)⁻¹ ^ (m + 1)) = (t : ℂ) ^ (-b - 1) := by
        rw [inv_pow, ← Complex.cpow_natCast (t : ℂ) (m + 1), ← Complex.cpow_neg,
          ← Complex.cpow_add _ _ htC]
        congr 1; dsimp [a, b]; push_cast; ring
      have hexp :
          Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)) =
            Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
        congr 1; push_cast; ring
      rw [hexp, ← hpow_t]; ring
    rw [hL, hR, hp]
  have hHL_int : Integrable (Function.uncurry HL) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_pitt_subord_lhs' f m hs hα_lo hα_hi ha_re
  have hHR_int : Integrable (Function.uncurry HR) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_pitt_subord_rhs' f m hs hα_lo hα_hi hb_re
  have hEq : (∫ x : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HL t x) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HR t ξ := by
    rw [← integral_integral_swap (f := HL) hHL_int, ← integral_integral_swap (f := HR) hHR_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hparseval_t ht
  have hzero : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hsq_cpow (r : ℝ) (hr : 0 < r) (z : ℂ) : ((r ^ 2 : ℝ) : ℂ) ^ z = (r : ℂ) ^ (2 * z) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hr 2).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log (sq_nonneg r), Real.log_pow, ← Complex.ofReal_log hr.le]
    congr 1; push_cast; ring
  have hLHS_eval : (∫ x : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HL t x) =
      ((π : ℂ) ^ (-a) * Complex.Gamma a) * (2 * (π : ℂ) * shiftedMellinMode f (-α) k τ) := by
    rw [← (integral_shiftedMellin_weighted' f (by linarith) (by linarith) k τ).2,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hzero] with x hx
    have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hc : 0 < π * ‖x‖ ^ 2 := mul_pos Real.pi_pos (pow_pos hnpos 2)
    have hpull : (∫ t in Ioi (0 : ℝ), HL t x) = (f x * (star (holoCoord s x)) ^ m) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((π * ‖x‖ ^ 2 * t : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [HL]; rw [show π * t * ‖x‖ ^ 2 = π * ‖x‖ ^ 2 * t by ring]; ring
    rw [hpull, gamma_integral_scaled'' ha_pos hc, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg ‖x‖), hsq_cpow ‖x‖ hnpos (-a),
      show (2 : ℂ) * (-a) = -((m : ℂ) + 1 + (((-α) / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)) by
        dsimp [a]; push_cast; ring]
    ring
  have hRHS_eval : (∫ ξ : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HR t ξ) =
      (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) *
        (2 * (π : ℂ) * shiftedMellinMode (𝓕 f) α k (-τ)) := by
    rw [← (integral_shiftedMellin_weighted' (𝓕 f) hα_lo hα_hi k (-τ)).2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hzero] with ξ hξ
    have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hc : 0 < π * ‖ξ‖ ^ 2 := mul_pos Real.pi_pos (pow_pos hnpos 2)
    have hpull : (∫ t in Ioi (0 : ℝ), HR t ξ) =
        (Complex.I ^ m * 𝓕 f ξ * (star (holoCoord s ξ)) ^ m) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-b - 1) * Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [HR]; ring
    rw [hpull, gamma_integral_inv_scaled'' hb_pos hc, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg ‖ξ‖), hsq_cpow ‖ξ‖ hnpos (-b),
      show (2 : ℂ) * (-b) = -((m : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) + Complex.I * ((-τ : ℝ) : ℂ)) by
        dsimp [b]; push_cast; ring]
    ring
  rw [hLHS_eval, hRHS_eval] at hEq
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGb : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero (nonpole_of_re_pos'' hb_pos)
  have hfac_ne : (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) * (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m Complex.I_ne_zero)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hpiC))) hGb) h2pi
  apply mul_left_cancel₀ hfac_ne
  rw [show ((Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) * (2 * (π : ℂ))) *
      shiftedMellinMode (𝓕 f) α k (-τ) = (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) *
        (2 * (π : ℂ) * shiftedMellinMode (𝓕 f) α k (-τ)) by ring, ← hEq]
  have hI_cancel : Complex.I ^ m * (-Complex.I) ^ m = 1 := by
    rw [← mul_pow, show Complex.I * (-Complex.I) = 1 by simp [mul_neg, Complex.I_mul_I], one_pow]
  have hpi_pow : (π : ℂ) ^ (-b) * (π : ℂ) ^ (((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) =
      (π : ℂ) ^ (-a) := by
    rw [← Complex.cpow_add _ _ hpiC]; congr 1; dsimp [a, b]; push_cast; ring
  calc ((π : ℂ) ^ (-a) * Complex.Gamma a) * (2 * (π : ℂ) * shiftedMellinMode f (-α) k τ)
      = ((Complex.I ^ m * (-Complex.I) ^ m) *
          ((π : ℂ) ^ (-b) * (π : ℂ) ^ (((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ))) *
          Complex.Gamma a) * (2 * (π : ℂ) * shiftedMellinMode f (-α) k τ) := by
        rw [hI_cancel, one_mul, hpi_pow]
    _ = _ := by
        have hGb' :
            Complex.Gamma
              (((k.natAbs : ℂ) + 1 + ((α / 2 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) / 2) ≠ 0 :=
          hGb
        dsimp only [pittPhase, a, b, m]
        field_simp [hGb']

/-- **Beckner's (1995) sharp two-dimensional Pitt inequality**: for every complex-valued
Schwartz function `f` on `EuclideanSpace ℝ (Fin 2)` and every `0 ≤ α < 2`,
`∫ ξ, ‖ξ‖ ^ (-α) * ‖𝓕 f ξ‖ ^ 2 ≤
  π ^ α * (Real.Gamma ((2 - α) / 4) / Real.Gamma ((2 + α) / 4)) ^ 2 * ∫ x, ‖x‖ ^ α * ‖f x‖ ^ 2`. -/
theorem beckner_pitt_finTwo (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 2) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ (-α) * ‖𝓕 f ξ‖ ^ 2 ≤
      π ^ α * (Real.Gamma ((2 - α) / 4) / Real.Gamma ((2 + α) / 4)) ^ 2 *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ α * ‖f x‖ ^ 2 := by
  let C : ℝ := π ^ α * (Real.Gamma ((2 - α) / 4) / Real.Gamma ((2 + α) / 4)) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hFf := integral_rpow_neg_mul_norm_sq_eq_tsum (𝓕 f) (by linarith) hα_lt
  have hf := integral_rpow_neg_mul_norm_sq_eq_tsum f (α := -α) (by linarith) (by linarith)
  have hf_eq : (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ α * ‖f x‖ ^ 2) =
      ∑' k : ℤ, ∫ τ : ℝ, ‖shiftedMellinMode f (-α) k τ‖ ^ 2 := by
    have hneg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-(-α)) * ‖f x‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ α * ‖f x‖ ^ 2 := by ext x; simp
    rw [← hneg]
    exact hf.2
  rw [hFf.2, hf_eq, ← tsum_mul_left]
  refine hFf.1.tsum_le_tsum (fun k ↦ ?_) (hf.1.mul_left C)
  rw [← integral_const_mul]
  have hint_lhs : Integrable (fun τ : ℝ ↦ ‖shiftedMellinMode (𝓕 f) α k (-τ)‖ ^ 2) volume :=
    (plancherel_shiftedMellinMode_norm_sq (𝓕 f) (by linarith) hα_lt k).1.comp_neg
  have hint_rhs : Integrable (fun τ : ℝ ↦ C * ‖shiftedMellinMode f (-α) k τ‖ ^ 2) volume :=
    (plancherel_shiftedMellinMode_norm_sq f (α := -α) (by linarith) (by linarith) k).1.const_mul C
  rw [← integral_neg_eq_self (fun τ : ℝ ↦ ‖shiftedMellinMode (𝓕 f) α k τ‖ ^ 2)]
  refine integral_mono hint_lhs hint_rhs fun τ ↦ ?_
  rw [shiftedMellinMode_fourier_neg f (by linarith) hα_lt k τ, norm_mul, mul_pow]
  have hph := norm_pittPhase_le k.natAbs hα_nn hα_lt τ
  have hsq : ‖pittPhase k.natAbs α τ‖ ^ 2 ≤ C := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hph 2
    refine h1.trans_eq ?_
    dsimp only [C]
    rw [mul_pow, ← Real.rpow_natCast (π ^ (α / 2)) 2, ← Real.rpow_mul Real.pi_pos.le]
    congr 2
    push_cast; ring
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- At `α = 0`, Beckner's 2D Pitt inequality specializes to Plancherel's `L²` bound
`∫ ξ, ‖𝓕 f ξ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2`. -/
theorem beckner_pitt_finTwo_zero (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 f ξ‖ ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
  have h := beckner_pitt_finTwo f le_rfl two_pos
  have hG : (2 - (0 : ℝ)) / 4 = (2 + (0 : ℝ)) / 4 := by norm_num
  have hC : π ^ (0 : ℝ) * (Real.Gamma ((2 - (0 : ℝ)) / 4) / Real.Gamma ((2 + (0 : ℝ)) / 4)) ^ 2 =
      1 := by
    rw [Real.rpow_zero, one_mul, hG, div_self (Real.Gamma_pos_of_pos (by norm_num)).ne', one_pow]
  rw [hC, one_mul] at h
  simpa using h

/-- Exact weighted radial moment of the 2D self-dual Gaussian `g(x) = exp (-π ‖x‖²)` for
`-2 < β`: `∫ x, ‖x‖ ^ β * ‖g x‖ ^ 2 = (1 / 2) * (2 * π) ^ (-β / 2) * Real.Gamma (1 + β / 2)`. -/
theorem integral_rpow_norm_mul_norm_gaussian_pi_sq_finTwo {β : ℝ} (hβ : -2 < β) :
    let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ β * ‖g x‖ ^ 2 =
      (1 / 2) * (2 * π) ^ (-β / 2) * Real.Gamma (1 + β / 2) := by
  intro g
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ β * ‖g x‖ ^ 2) volume :=
    integrable_rpow_mul_norm_sq_finTwo' g hβ
  have hg_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖g x‖ ^ 2 = Real.exp (-(2 * π * ‖x‖ ^ 2)) := by
    rw [gaussian_apply, Complex.norm_exp, ← Real.exp_nat_mul]
    have hre : (-(π : ℂ) * (‖x‖ : ℂ) ^ 2).re = -(π * ‖x‖ ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre]; congr 1; push_cast; ring
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hint]
  have hpolar : (∫ r in Ioi (0 : ℝ), r • ∫ θ in (0 : ℝ)..(2 * π),
        ‖polarVec2D r θ‖ ^ β * ‖g (polarVec2D r θ)‖ ^ 2) =
      π * ∫ r in Ioi (0 : ℝ),
        ((2 : ℝ) * r ^ ((2 : ℝ) - 1)) •
          ((r ^ (2 : ℝ)) ^ (β / 2) * Real.exp (-(2 * π * r ^ (2 : ℝ)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hθ : (∫ θ in (0 : ℝ)..(2 * π), ‖polarVec2D r θ‖ ^ β * ‖g (polarVec2D r θ)‖ ^ 2) =
        (2 * π) * (r ^ β * Real.exp (-(2 * π * r ^ 2))) := by
      have hconst : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
          ‖polarVec2D r θ‖ ^ β * ‖g (polarVec2D r θ)‖ ^ 2 =
            r ^ β * Real.exp (-(2 * π * r ^ 2)) := fun θ _ ↦ by
        rw [hg_norm, norm_polarVec2D_of_nonneg hr0.le]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
    rw [smul_eq_mul, hθ, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_mul hr0.le, show (2 : ℝ) * (β / 2) = β by ring,
      show r ^ (2 : ℝ) = r ^ (2 : ℕ) by norm_cast]
    ring
  rw [hpolar, integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ (β / 2) * Real.exp (-(2 * π * u))) (p := (2 : ℝ)) (by norm_num)]
  have hgam := integrable_gamma_real_scaled'' (r := 1 + β / 2) (c := 2 * π)
    (by linarith) Real.two_pi_pos
  have hcongr : EqOn (fun u : ℝ ↦ u ^ (β / 2) * Real.exp (-(2 * π * u)))
      (fun u : ℝ ↦ u ^ ((1 + β / 2) - 1) * Real.exp (-(2 * π * u))) (Ioi (0 : ℝ)) := by
    intro u _; rw [show (1 + β / 2) - 1 = β / 2 by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hgam.2,
    show -(1 + β / 2) = -1 + (-β / 2) by ring,
    Real.rpow_add Real.two_pi_pos, Real.rpow_neg_one]
  field_simp [Real.pi_ne_zero]

/-- Sharpness / failure witness: replacing the sharp Pitt ratio
`(Γ((2 - α)/4) / Γ((2 + α)/4))²` by the unnormalized product `Γ((4 - α)/4) * Γ((4 + α)/4)`
violates Pitt's inequality for the 2D self-dual Gaussian `g(x) = exp (-π ‖x‖²)` at `α = 19 / 10`. -/
theorem beckner_pitt_gaussian_gt_product :
    let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    let α : ℝ := 19 / 10
    π ^ α * (Real.Gamma ((4 - α) / 4) * Real.Gamma ((4 + α) / 4)) *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ α * ‖g x‖ ^ 2) <
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ (-α) * ‖𝓕 g ξ‖ ^ 2 := by
  intro g α
  have hFg : 𝓕 g = g := by
    ext ξ
    have h := SchwartzMap.fourier_gaussian_real_apply (E := EuclideanSpace ℝ (Fin 2)) Real.pi_pos ξ
    have hdiv1 : π / π = 1 := div_self Real.pi_ne_zero
    have hdiv2 : π ^ 2 / π = π := by field_simp [Real.pi_ne_zero]
    simp only [g, gaussian_apply] at h ⊢
    rw [hdiv1, hdiv2] at h
    simpa using h
  rw [hFg, integral_rpow_norm_mul_norm_gaussian_pi_sq_finTwo (by dsimp [α]; norm_num),
    integral_rpow_norm_mul_norm_gaussian_pi_sq_finTwo (by dsimp [α]; norm_num)]
  have hLHS_bd :
      π ^ α * (Real.Gamma ((4 - α) / 4) * Real.Gamma ((4 + α) / 4)) *
        ((1 / 2) * (2 * π) ^ (-α / 2) * Real.Gamma (1 + α / 2)) ≤ 4 := by
    have hconv := Real.convexOn_Gamma
    have hG1 : Real.Gamma ((4 - α) / 4) ≤ 2 := by
      have hrec := Real.Gamma_add_one (show (4 - α) / 4 ≠ 0 by dsimp [α]; norm_num)
      have hsec := hconv.le_on_segment' (show (1 : ℝ) ∈ Ioi 0 by norm_num)
        (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show (0 : ℝ) ≤ 1 - (4 - α) / 4 by dsimp [α]; norm_num)
        (show (0 : ℝ) ≤ (4 - α) / 4 by dsimp [α]; norm_num) (by ring)
      simp only [smul_eq_mul, mul_one, Real.Gamma_one, Real.Gamma_two, max_self] at hsec
      have hle1 : Real.Gamma ((4 - α) / 4 + 1) ≤ 1 := by
        have heq : (4 - α) / 4 + 1 = (1 - (4 - α) / 4) + (4 - α) / 4 * 2 := by
          dsimp [α]; norm_num
        rw [heq]
        exact hsec
      have hu_eq : (4 - α) / 4 = 21 / 40 := by dsimp [α]; norm_num
      nlinarith
    have hG2 : Real.Gamma ((4 + α) / 4) ≤ 1 := by
      have hsec := hconv.le_on_segment' (show (1 : ℝ) ∈ Ioi 0 by norm_num)
        (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show (0 : ℝ) ≤ 2 - (4 + α) / 4 by dsimp [α]; norm_num)
        (show (0 : ℝ) ≤ (4 + α) / 4 - 1 by dsimp [α]; norm_num) (by ring)
      simp only [smul_eq_mul, mul_one, Real.Gamma_one, Real.Gamma_two, max_self] at hsec
      convert hsec using 2; dsimp [α]; norm_num
    have hG3 : Real.Gamma (1 + α / 2) ≤ 1 := by
      have hsec := hconv.le_on_segment' (show (1 : ℝ) ∈ Ioi 0 by norm_num)
        (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show (0 : ℝ) ≤ 2 - (1 + α / 2) by dsimp [α]; norm_num)
        (show (0 : ℝ) ≤ (1 + α / 2) - 1 by dsimp [α]; norm_num) (by ring)
      simp only [smul_eq_mul, mul_one, Real.Gamma_one, Real.Gamma_two, max_self] at hsec
      convert hsec using 2; dsimp [α]; norm_num
    have hpi_bd : π ^ α * (2 * π) ^ (-α / 2) ≤ 4 := by
      rw [Real.mul_rpow two_pos.le Real.pi_pos.le,
        ← mul_assoc, mul_right_comm (π ^ α), ← Real.rpow_add Real.pi_pos,
        show α + -α / 2 = α / 2 by ring]
      have h2_le : (2 : ℝ) ^ (-α / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by dsimp [α]; norm_num)
      have hpi_le : π ^ (α / 2) ≤ 4 := by
        calc π ^ (α / 2) ≤ (4 : ℝ) ^ (α / 2) :=
              Real.rpow_le_rpow Real.pi_pos.le (by linarith [Real.pi_le_four])
                (by dsimp [α]; norm_num)
          _ ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [α]; norm_num)
          _ = 4 := Real.rpow_one 4
      nlinarith [Real.rpow_pos_of_pos two_pos (-α / 2), Real.rpow_pos_of_pos Real.pi_pos (α / 2)]
    have hG_nn : 0 ≤ Real.Gamma ((4 - α) / 4) * Real.Gamma ((4 + α) / 4) :=
      mul_nonneg (Real.Gamma_pos_of_pos (by dsimp [α]; norm_num)).le
        (Real.Gamma_pos_of_pos (by dsimp [α]; norm_num)).le
    have hG3_nn : 0 ≤ Real.Gamma (1 + α / 2) :=
      (Real.Gamma_pos_of_pos (by dsimp [α]; norm_num)).le
    have hprod1 : π ^ α * (Real.Gamma ((4 - α) / 4) * Real.Gamma ((4 + α) / 4)) *
        ((1 / 2) * (2 * π) ^ (-α / 2) * Real.Gamma (1 + α / 2)) =
        (π ^ α * (2 * π) ^ (-α / 2)) * (Real.Gamma ((4 - α) / 4) * Real.Gamma ((4 + α) / 4)) *
          ((1 / 2) * Real.Gamma (1 + α / 2)) := by ring
    rw [hprod1]
    nlinarith [mul_le_mul hpi_bd
      (mul_le_mul hG1 hG2 (Real.Gamma_pos_of_pos (by dsimp [α]; norm_num)).le (by norm_num))
      hG_nn (by norm_num)]
  have hRHS_bd :
      5 ≤ (1 / 2) * (2 * π) ^ (-(-α) / 2) * Real.Gamma (1 + (-α) / 2) := by
    have h2pi_ge : 1 ≤ (2 * π) ^ (-(-α) / 2) :=
      Real.one_le_rpow (by linarith [Real.two_le_pi]) (by dsimp [α]; norm_num)
    have hG_low : 10 ≤ Real.Gamma (1 + (-α) / 2) := by
      have hconv := Real.convexOn_Gamma
      have hmid := hconv.2 (show (21 / 20 : ℝ) ∈ Ioi 0 by norm_num)
        (show (19 / 20 : ℝ) ∈ Ioi 0 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have hmid_pt : (1 / 2 : ℝ) • (21 / 20 : ℝ) + (1 / 2 : ℝ) • (19 / 20 : ℝ) = 1 := by
        simp; norm_num
      rw [hmid_pt, Real.Gamma_one] at hmid
      have h39 : Real.Gamma (39 / 20) ≤ 1 := by
        have hsec := hconv.le_on_segment' (show (1 : ℝ) ∈ Ioi 0 by norm_num)
          (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show (0 : ℝ) ≤ 2 - (39 / 20 : ℝ) by norm_num)
          (show (0 : ℝ) ≤ (39 / 20 : ℝ) - 1 by norm_num) (by norm_num)
        simp only [smul_eq_mul, mul_one, Real.Gamma_one, Real.Gamma_two, max_self] at hsec
        convert hsec using 2; norm_num
      have hrec19 : (19 / 20 : ℝ) * Real.Gamma (19 / 20) = Real.Gamma (39 / 20) := by
        have h := Real.Gamma_add_one (show (19 / 20 : ℝ) ≠ 0 by norm_num)
        rw [show (19 / 20 : ℝ) + 1 = 39 / 20 by norm_num] at h
        exact h.symm
      have hrec1 : (1 / 20 : ℝ) * Real.Gamma (1 / 20) = Real.Gamma (21 / 20) := by
        have h := Real.Gamma_add_one (show (1 / 20 : ℝ) ≠ 0 by norm_num)
        rw [show (1 / 20 : ℝ) + 1 = 21 / 20 by norm_num] at h
        exact h.symm
      have heq1 : 1 + (-α) / 2 = 1 / 20 := by dsimp [α]; norm_num
      rw [heq1]
      simp only [smul_eq_mul] at hmid
      linarith
    nlinarith
  linarith

end SchwartzMap
