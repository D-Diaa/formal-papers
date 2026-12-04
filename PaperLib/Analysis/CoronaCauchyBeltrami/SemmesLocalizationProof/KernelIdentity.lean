module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesLocalizationProof.SingularTwbBound
public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbChordArc
public import PaperLib.Analysis.Complex.UniformTWB
public import PaperLib.Analysis.Complex.PlanarCauchyPompeiu

import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiLp
import PaperLib.Analysis.CoronaCauchyBeltrami.GehringReverseHolder
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Pompeiu.Lp
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise and Integrated Semmes–Cauchy–Pompeiu Kernel Identities

This module proves both the **Pointwise Cauchy–Pompeiu Kernel Pullback Identity**
(`Complex.cauchy_kernel_pullback_sub_eq_planarCauchyPompeiu_of_singularTWB`) and the
**Integrated Semmes–Cauchy–Pompeiu Contour-Jump Identity**
(`Complex.contourCauchyIntegral_comp_sub_offCurveCauchyIntegral_eq_planarCauchyPompeiu`) for
compactly supported $k$-Beltrami solutions $\rho : \mathbb{C} \simeq \mathbb{C}$ satisfying
uniform singular-integral TWB real-axis integrability (`Complex.SatisfiesUniformSingularTWB`):

1. **Puncture asymptotics via Gehring–Hölder factorization**: combining Gehring higher
   integrability $\|\partial_z \rho\| \in L^{2p}_{\mathrm{loc}}$ ($p > 1$) with a two-step Hölder
   factorization $1 = \frac{1}{2p} + \frac{1}{u} + \frac{1}{v}$ ($1 < u < 2 < v$) and splitting
   $\mathbb{C}$ into $B(t, \delta)^c$, $B(t, \delta) \setminus B(z, r/2)$, and $B(z, r/2)$ proves
   $(z - t) \cdot \mathcal{T}(\mu \, \partial_z \rho / (\rho(t) - \rho(\cdot))^2)(z) \to 0$ as
   $z \to t$ ($z \neq t$).
2. **Pointwise Cauchy–Pompeiu kernel pullback identity**: ACL weak $\bar\partial$-regularity on
   $\mathbb{C} \setminus \{t\}$, Weyl's lemma, Riemann's removable singularity theorem at $z = t$,
   and Liouville's theorem at $\infty$ yield
   $(\rho(t) - \rho(z_0))^{-1} - (\rho'(t)(t - z_0))^{-1} =
   \mathcal{P}(\mu \, \partial_z \rho / (\rho(t) - \rho(\cdot))^2)(z_0)$ for every
   $t \in \mathbb{R}$ and $z_0 \neq t$.
3. **Integrated Semmes–Cauchy–Pompeiu contour-jump identity**: integrating the pointwise kernel
   identity against $(2\pi i)^{-1} f(\rho(t)) \rho'(t)\, dt$ over
   $s = \mathrm{ofReal}^{-1}(\rho^{-1}(E))$ for closed $E \subseteq \rho(\mathbb{R})$ and
   $f \in L^1(\sigma_E) \cap L^\infty(\sigma_E)$ via Ahlfors–David quadratic off-curve bounds,
   `Complex.exists_weighted_cauchyPompeiu_bound_of_singularTWB`, and Fubini's theorem yields
   $\mathcal{C}^\mathrm{or}_E f(\rho(z_0)) - \mathcal{C}_{\rho^{-1}(E)}(f \circ \rho)(z_0) =
   \mathcal{P}(\mu \, \partial_z(\mathcal{C}^\mathrm{or}_E f \circ \rho))(z_0)$ for every
   $z_0 \in (\rho^{-1}(E))^c$.

## Main declarations

- `Complex.cauchy_kernel_pullback_sub_eq_planarCauchyPompeiu_of_singularTWB`
- `Complex.contourCauchyIntegral_comp_sub_offCurveCauchyIntegral_eq_planarCauchyPompeiu`
-/

@[expose] public section

open MeasureTheory Set Filter Metric Asymptotics Function TopologicalSpace
open scoped ENNReal NNReal Real Topology MeasureTheory ComplexConjugate

namespace Complex

open PaperLib.Complex

/-! ### 1. Puncture Asymptotics for the Weighted Beltrami–Cauchy Transform -/

section PunctureAsymptotics

private lemma integral_norm_sub_rpow_ball_eq (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : -2 < s) :
    IntegrableOn (fun ζ : ℂ ↦ ‖ζ - z‖ ^ s) (Metric.ball z r) volume ∧
      ∫ ζ in Metric.ball z r, ‖ζ - z‖ ^ s = 2 * Real.pi * (r ^ (2 + s) / (2 + s)) := by
  have hs' : -(Module.finrank ℝ ℂ : ℝ) < s := by simpa [Complex.finrank_real_complex] using hs
  have hint : IntegrableOn (fun ζ : ℂ ↦ ‖ζ - z‖ ^ s) (Metric.ball z r) volume := by
    simpa only [norm_sub_rev] using
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs' z (R := r)
  refine ⟨hint, ?_⟩
  have hval := TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs' hr.le z
  have hvol1 : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real_def, Complex.volume_ball]
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat, hvol1] at hval
  have heq : ∫ ζ in Metric.ball z r, ‖ζ - z‖ ^ s = ∫ y in Metric.ball z r, ‖z - y‖ ^ s :=
    setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by rw [norm_sub_rev]
  rw [heq, hval]

private lemma exists_nearBall_singular_cauchy_bound
    {k c₂ : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hc₂ : 0 < c₂)
    (hrad_ub : ∀ (t : ℝ) (z : ℂ), ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖) (t : ℝ)
    (hsing_t : Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - (t : ℂ)‖ * |w.im|)) volume) :
    ∃ (C_near v : ℝ), 0 < C_near ∧ 1 < v ∧
      ∀ z : ℂ, z ≠ (t : ℂ) →
        ‖z - (t : ℂ)‖⁻¹ *
          (∫ ζ in Metric.ball z (‖z - (t : ℂ)‖ / 2),
            ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹) ≤
          C_near *
            (∫ ζ in Metric.ball z (‖z - (t : ℂ)‖ / 2),
              ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  obtain ⟨p, C_geh, hp, hC_geh, hG⟩ :=
    gehring_quasiconformal_higherIntegrability_proved (one_le_maximalDilatation hk)
  have hG_univ : SatisfiesGehringReverseHolder p C_geh ρ Set.univ :=
    hG Set.univ Set.univ isOpen_univ ρ hρ.isQuasiconformalHomeomorphOn
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set q : ℝ := (2 * p) / (2 * p - 1)
  have h2p_conj : (2 * p).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp only [q]; field_simp [(by linarith : 2 * p - 1 ≠ 0)]; ring
  have hq_pos : 0 < q := h2p_conj.symm.pos
  set v : ℝ := (4 * p) / (p - 1)
  have hv_gt1 : 1 < v := by dsimp only [v]; rw [one_lt_div (by linarith)]; linarith
  have hv_pos : 0 < v := zero_lt_one.trans hv_gt1
  set u : ℝ := (4 * p) / (3 * p - 1)
  have hu_gt1 : 1 < u := by dsimp only [u]; rw [one_lt_div (by linarith)]; linarith
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  have hu_lt2 : u < 2 := by dsimp only [u]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hneg_u : -2 < -u := by linarith
  have h2mu_pos : 0 < 2 - u := by linarith
  set u' : ℝ := u / q
  set v' : ℝ := v / q
  have huv'_conj : u'.HolderConjugate v' := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [u', u, q]
      rw [one_lt_div hq_pos, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [inv_div, inv_div]
      dsimp only [u, v, q]
      have h1 : 2 * p - 1 ≠ 0 := by linarith
      have h2 : 3 * p - 1 ≠ 0 := by linarith
      have h3 : p - 1 ≠ 0 := by linarith
      field_simp [h1, h2, h3, hp_pos.ne']; ring
  have hu'_pos : 0 < u' := huv'_conj.pos
  have hv'_pos : 0 < v' := huv'_conj.symm.pos
  have h1mk2_pos : 0 < 1 - k ^ 2 := by nlinarith [hk.nonneg, hk.lt_one]
  set A_img : ℝ := Real.sqrt (Real.pi * (2 * c₂) ^ 2)
  set C_w : ℝ := (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_geh ^ (1 / 2 : ℝ) * A_img
  set C_k : ℝ := (2 * Real.pi / (2 - u)) ^ (1 / u) * (1 / 2 : ℝ) ^ (2 / u - 1)
  set C_μ : ℝ := (9 / 4 : ℝ) ^ (1 / v)
  set C_near : ℝ := C_w * C_k * C_μ + 1
  refine ⟨C_near, v, by positivity, hv_gt1, fun z hzt ↦ ?_⟩
  set r : ℝ := ‖z - (t : ℂ)‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hzt)
  set Bz : Set ℂ := Metric.ball z (r / 2)
  have hBz_meas : MeasurableSet Bz := measurableSet_ball
  set Qz : Set ℂ := axisSquare z r
  have hBz_sub_Qz : Bz ⊆ Qz := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm] at hζ
    exact (mem_axisSquare_iff.mpr ⟨(Complex.abs_re_le_norm (ζ - z)).trans hζ.le,
      (Complex.abs_im_le_norm (ζ - z)).trans hζ.le⟩)
  have harea_Qz : ∫ ζ in Qz, complexJacobian ρ ζ ≤ volume.real (ρ '' Qz) := by
    rw [hρ.isQuasiconformalHomeomorphOn.integral_complexJacobian_eq_volume_real_image
      isOpen_univ (isCompact_axisSquare z r) (Set.subset_univ _)]
  have hw_rpow_Qz := rpow_integral_planarWirtingerDeriv_le_of_satisfiesGehringReverseHolder
    hρ hG_univ hr harea_Qz
  have hzim_le_r : |z.im| ≤ r := by simpa using Complex.abs_im_le_norm (z - (t : ℂ))
  have hvol_Qz : volume.real (ρ '' Qz) ≤ Real.pi * (2 * c₂) ^ 2 * r ^ 2 := by
    have hv := volume_real_image_axisSquare_le_of_radial hc₂.le z (fun ζ ↦ hrad_ub z.re ζ) hr.le
    have hsq : (c₂ * (r / 2 + (r / 2 + |z.im|))) ^ 2 ≤ (2 * c₂ * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    exact hv.trans ((mul_le_mul_of_nonneg_left hsq Real.pi_pos.le).trans_eq (by ring))
  have hw_int_Qz := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder
    hρ hG_univ z r
  have hw_memLp_Bz : MemLp (fun ζ : ℂ ↦ ‖planarWirtingerDeriv ρ ζ‖)
      (ENNReal.ofReal (2 * p)) (volume.restrict Bz) := by
    have hmeas : AEStronglyMeasurable (fun ζ : ℂ ↦ ‖planarWirtingerDeriv ρ ζ‖)
        (volume.restrict Bz) :=
      (continuous_norm.measurable.comp (measurable_planarWirtingerDeriv ρ)).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact (hw_int_Qz.mono_set hBz_sub_Qz).congr_fun
      (fun ζ _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]) hBz_meas
  have hw_bound_Bz :
      (∫ ζ in Bz, ‖planarWirtingerDeriv ρ ζ‖ ^ (2 * p)) ^ (1 / (2 * p)) ≤ C_w * r ^ (1 / p) := by
    have hmono_int : ∫ ζ in Bz, ‖planarWirtingerDeriv ρ ζ‖ ^ (2 * p) ≤
        ∫ ζ in Qz, ‖planarWirtingerDeriv ρ ζ‖ ^ (2 * p) :=
      setIntegral_mono_set hw_int_Qz
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hBz_sub_Qz.eventuallySubset
    have hI_nn : 0 ≤ ∫ ζ in Bz, ‖planarWirtingerDeriv ρ ζ‖ ^ (2 * p) :=
      setIntegral_nonneg hBz_meas fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsqrt_le : (volume.real (ρ '' Qz)) ^ (1 / 2 : ℝ) ≤ A_img * r := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (volume.real (ρ '' Qz))
          ≤ Real.sqrt (Real.pi * (2 * c₂) ^ 2 * r ^ 2) := Real.sqrt_le_sqrt hvol_Qz
        _ = A_img * Real.sqrt (r ^ 2) := Real.sqrt_mul (by positivity) _
        _ = A_img * r := by rw [Real.sqrt_sq hr.le]
    have hr_pow : r ^ (1 / p - 1) * r = r ^ (1 / p) := by
      conv_rhs => rw [show (1 / p : ℝ) = (1 / p - 1) + 1 by ring]
      rw [Real.rpow_add hr, Real.rpow_one]
    calc (∫ ζ in Bz, ‖planarWirtingerDeriv ρ ζ‖ ^ (2 * p)) ^ (1 / (2 * p))
        ≤ (∫ ζ in Qz, ‖planarWirtingerDeriv ρ ζ‖ ^ (2 * p)) ^ (1 / (2 * p)) :=
          Real.rpow_le_rpow hI_nn hmono_int (by positivity)
      _ ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_geh ^ (1 / 2 : ℝ) * r ^ (1 / p - 1) *
            (volume.real (ρ '' Qz)) ^ (1 / 2 : ℝ) := hw_rpow_Qz
      _ ≤ (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_geh ^ (1 / 2 : ℝ) * r ^ (1 / p - 1) *
            (A_img * r) := by gcongr
      _ = C_w * r ^ (1 / p) := by dsimp only [C_w]; rw [← hr_pow]; ring
  obtain ⟨hker_u_int, hker_u_eq⟩ := integral_norm_sub_rpow_ball_eq z (half_pos hr) hneg_u
  have hker_q_memLp : MemLp (fun ζ : ℂ ↦ (‖ζ - z‖⁻¹) ^ q)
      (ENNReal.ofReal u') (volume.restrict Bz) := by
    have hmeas : AEStronglyMeasurable (fun ζ : ℂ ↦ (‖ζ - z‖⁻¹) ^ q) (volume.restrict Bz) :=
      ((Real.continuous_rpow_const hq_pos.le).measurable.comp
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv))
        |>.aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hu'_pos)
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hu'_pos.le]
    refine hker_u_int.congr_fun (fun ζ _ ↦ ?_) hBz_meas
    have hnn : 0 ≤ ‖ζ - z‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn q), ← Real.rpow_mul hnn,
      show q * u' = u by dsimp only [u']; exact mul_div_cancel₀ u hq_pos.ne',
      Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  have hμ_meas_Bz : AEStronglyMeasurable (fun ζ : ℂ ↦ ‖μ ζ‖ ^ q) (volume.restrict Bz) :=
    ((Real.continuous_rpow_const hq_pos.le).comp_aestronglyMeasurable
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm).restrict
  have hμ_v_int : IntegrableOn (fun ζ : ℂ ↦ ‖μ ζ‖ ^ v) Bz volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
      (((Real.continuous_rpow_const hv_pos.le).comp_aestronglyMeasurable
        hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm).restrict) ?_
    filter_upwards [ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with ζ hζ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) v)]
    exact Real.rpow_le_one (norm_nonneg _) (hζ.trans hk.lt_one.le) hv_pos.le
  have hμ_q_memLp : MemLp (fun ζ : ℂ ↦ ‖μ ζ‖ ^ q)
      (ENNReal.ofReal v') (volume.restrict Bz) := by
    refine (integrable_norm_rpow_iff hμ_meas_Bz (ENNReal.ofReal_ne_zero_iff.mpr hv'_pos)
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hv'_pos.le]
    refine hμ_v_int.congr_fun (fun ζ _ ↦ ?_) hBz_meas
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
      ← Real.rpow_mul (norm_nonneg _),
      show q * v' = v by dsimp only [v']; exact mul_div_cancel₀ v hq_pos.ne']
  have hprod_q_int : IntegrableOn (fun ζ : ℂ ↦ ‖μ ζ‖ ^ q * (‖ζ - z‖⁻¹) ^ q) Bz volume := by
    let _ : ENNReal.HolderTriple (ENNReal.ofReal v') (ENNReal.ofReal u') 1 := by
      refine ⟨?_⟩
      rw [inv_one, ← ENNReal.ofReal_inv_of_pos hv'_pos, ← ENNReal.ofReal_inv_of_pos hu'_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hv'_pos.le) (inv_nonneg.mpr hu'_pos.le),
        huv'_conj.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
    have hle := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume.restrict Bz)
      (p := ENNReal.ofReal v') (q := ENNReal.ofReal u') (r := 1)
      (· * ·) 1 continuous_mul hμ_q_memLp.aestronglyMeasurable hker_q_memLp.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by simp [nnNorm_mul])
    have hlt : eLpNorm (fun ζ : ℂ ↦ ‖μ ζ‖ ^ q * (‖ζ - z‖⁻¹) ^ q) 1 (volume.restrict Bz) < ⊤ :=
      hle.trans_lt (by
        simpa only [ENNReal.coe_one, one_mul] using
          ENNReal.mul_lt_top hμ_q_memLp.eLpNorm_lt_top hker_q_memLp.eLpNorm_lt_top)
    exact memLp_one_iff_integrable.mp (memLp_iff.mpr hlt)
  have hμ_ker_memLp : MemLp (fun ζ : ℂ ↦ ‖μ ζ‖ * ‖ζ - z‖⁻¹)
      (ENNReal.ofReal q) (volume.restrict Bz) := by
    have hsm : AEStronglyMeasurable (fun ζ : ℂ ↦ ‖μ ζ‖ * ‖ζ - z‖⁻¹) (volume.restrict Bz) :=
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm.restrict.mul
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv
          |>.aestronglyMeasurable)
    refine (integrable_norm_rpow_iff hsm (ENNReal.ofReal_ne_zero_iff.mpr hq_pos)
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hq_pos.le]
    refine hprod_q_int.congr_fun (fun ζ _ ↦ ?_) hBz_meas
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))),
      Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))]
  have hholder1 := integral_mul_le_Lp_mul_Lq_of_nonneg h2p_conj
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
    hw_memLp_Bz hμ_ker_memLp
  have hholder2 := integral_mul_le_Lp_mul_Lq_of_nonneg huv'_conj.symm
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) q)
    hμ_q_memLp hker_q_memLp
  have hq_norm_le :
      (∫ ζ in Bz, (‖μ ζ‖ * ‖ζ - z‖⁻¹) ^ q) ^ (1 / q) ≤
        (∫ ζ in Bz, ‖μ ζ‖ ^ v) ^ (1 / v) * (∫ ζ in Bz, ‖ζ - z‖ ^ (-u)) ^ (1 / u) := by
    have hmul_eq : ∫ ζ in Bz, (‖μ ζ‖ * ‖ζ - z‖⁻¹) ^ q =
        ∫ ζ in Bz, ‖μ ζ‖ ^ q * (‖ζ - z‖⁻¹) ^ q :=
      setIntegral_congr_fun hBz_meas fun ζ _ ↦
        Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
    have hv_eq : ∫ ζ in Bz, (‖μ ζ‖ ^ q) ^ v' = ∫ ζ in Bz, ‖μ ζ‖ ^ v :=
      setIntegral_congr_fun hBz_meas fun ζ _ ↦ by
        rw [← Real.rpow_mul (norm_nonneg _),
          show q * v' = v by dsimp only [v']; exact mul_div_cancel₀ v hq_pos.ne']
    have hu_eq : ∫ ζ in Bz, ((‖ζ - z‖⁻¹) ^ q) ^ u' = ∫ ζ in Bz, ‖ζ - z‖ ^ (-u) :=
      setIntegral_congr_fun hBz_meas fun ζ _ ↦ by
        have hnn : 0 ≤ ‖ζ - z‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
        rw [← Real.rpow_mul hnn,
          show q * u' = u by dsimp only [u']; exact mul_div_cancel₀ u hq_pos.ne',
          Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    have hI_nn : 0 ≤ ∫ ζ in Bz, ‖μ ζ‖ ^ q * (‖ζ - z‖⁻¹) ^ q :=
      setIntegral_nonneg hBz_meas fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
          (Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) q)
    have hIv_nn : 0 ≤ ∫ ζ in Bz, ‖μ ζ‖ ^ v :=
      setIntegral_nonneg hBz_meas fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) v
    have hIu_nn : 0 ≤ ∫ ζ in Bz, ‖ζ - z‖ ^ (-u) :=
      setIntegral_nonneg hBz_meas fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) (-u)
    rw [hmul_eq]
    calc (∫ ζ in Bz, ‖μ ζ‖ ^ q * (‖ζ - z‖⁻¹) ^ q) ^ (1 / q)
        ≤ ((∫ ζ in Bz, (‖μ ζ‖ ^ q) ^ v') ^ (1 / v') *
            (∫ ζ in Bz, ((‖ζ - z‖⁻¹) ^ q) ^ u') ^ (1 / u')) ^ (1 / q) :=
          Real.rpow_le_rpow hI_nn hholder2 (by positivity)
      _ = ((∫ ζ in Bz, ‖μ ζ‖ ^ v) ^ (1 / v')) ^ (1 / q) *
            ((∫ ζ in Bz, ‖ζ - z‖ ^ (-u)) ^ (1 / u')) ^ (1 / q) := by
          rw [hv_eq, hu_eq, Real.mul_rpow (Real.rpow_nonneg hIv_nn _) (Real.rpow_nonneg hIu_nn _)]
      _ = (∫ ζ in Bz, ‖μ ζ‖ ^ v) ^ (1 / v) * (∫ ζ in Bz, ‖ζ - z‖ ^ (-u)) ^ (1 / u) := by
          rw [← Real.rpow_mul hIv_nn, ← Real.rpow_mul hIu_nn,
            show 1 / v' * (1 / q) = 1 / v by dsimp only [v']; field_simp [hq_pos.ne', hv_pos.ne'],
            show 1 / u' * (1 / q) = 1 / u by dsimp only [u']; field_simp [hq_pos.ne', hu_pos.ne']]
  have hker_u_rpow : (∫ ζ in Bz, ‖ζ - z‖ ^ (-u)) ^ (1 / u) = C_k * r ^ (2 / u - 1) := by
    rw [hker_u_eq]
    have hval : 2 * Real.pi * ((r / 2) ^ (2 + -u) / (2 + -u)) =
        (2 * Real.pi / (2 - u)) * (1 / 2 : ℝ) ^ (2 - u) * r ^ (2 - u) := by
      rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le,
        show 2 + -u = 2 - u by ring]; ring
    rw [hval]
    have h1 : 0 ≤ 2 * Real.pi / (2 - u) := by positivity
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    rw [Real.mul_rpow (mul_nonneg h1 (Real.rpow_nonneg hhalf _)) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow h1 (Real.rpow_nonneg hhalf _), ← Real.rpow_mul hhalf, ← Real.rpow_mul hr.le,
      show (2 - u) * (1 / u) = 2 / u - 1 by field_simp [hu_pos.ne']]
  have hμ_sing_le :
      (∫ ζ in Bz, ‖μ ζ‖ ^ v) ^ (1 / v) ≤
        C_μ * r ^ (2 / v) * (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by
    have hpt_ae : ∀ᵐ ζ : ℂ ∂volume.restrict Bz,
        ‖μ ζ‖ ^ v ≤ (9 / 4 : ℝ) * r ^ 2 * (‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) := by
      filter_upwards [ae_restrict_mem hBz_meas, ae_restrict_of_ae ae_im_ne_zero,
        ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with ζ hζ hζ_im hμζ
      have hdist : ‖ζ - z‖ < r / 2 := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hζ
      have hζt_ub : ‖ζ - (t : ℂ)‖ ≤ (3 / 2 : ℝ) * r := by
        have htri : ‖ζ - (t : ℂ)‖ ≤ ‖ζ - z‖ + ‖z - (t : ℂ)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - (t : ℂ))
        linarith
      have hζim_ge : |ζ.im| ≤ ‖ζ - (t : ℂ)‖ := by simpa using Complex.abs_im_le_norm (ζ - (t : ℂ))
      have hζim_ub : |ζ.im| ≤ (3 / 2 : ℝ) * r := hζim_ge.trans hζt_ub
      have hζim_pos : 0 < |ζ.im| := abs_pos.mpr hζ_im
      have hζt_pos : 0 < ‖ζ - (t : ℂ)‖ := hζim_pos.trans_le hζim_ge
      have hden_ub : ‖ζ - (t : ℂ)‖ * |ζ.im| ≤ (9 / 4 : ℝ) * r ^ 2 := by
        calc ‖ζ - (t : ℂ)‖ * |ζ.im|
            ≤ ((3 / 2 : ℝ) * r) * ((3 / 2 : ℝ) * r) :=
              mul_le_mul hζt_ub hζim_ub hζim_pos.le (by positivity)
          _ = (9 / 4 : ℝ) * r ^ 2 := by ring
      have hμ_v_le : ‖μ ζ‖ ^ v ≤ ‖μ ζ‖ := by
        rcases eq_or_lt_of_le (norm_nonneg (μ ζ)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hv_pos.ne']
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hμζ.trans hk.lt_one.le) hv_gt1.le).trans_eq
            (Real.rpow_one _)
      have h1 : ‖μ ζ‖ ≤ (9 / 4 : ℝ) * r ^ 2 * (‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) := by
        rw [mul_div_assoc', le_div_iff₀ (mul_pos hζt_pos hζim_pos)]
        calc ‖μ ζ‖ * (‖ζ - (t : ℂ)‖ * |ζ.im|)
            ≤ ‖μ ζ‖ * ((9 / 4 : ℝ) * r ^ 2) :=
              mul_le_mul_of_nonneg_left hden_ub (norm_nonneg _)
          _ = (9 / 4 : ℝ) * r ^ 2 * ‖μ ζ‖ := by ring
      exact hμ_v_le.trans h1
    have hint_le : ∫ ζ in Bz, ‖μ ζ‖ ^ v ≤
        (9 / 4 : ℝ) * r ^ 2 * ∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|) := by
      rw [← integral_const_mul]
      exact integral_mono_ae hμ_v_int (hsing_t.integrableOn.const_mul _) hpt_ae
    have hIv_nn : 0 ≤ ∫ ζ in Bz, ‖μ ζ‖ ^ v :=
      setIntegral_nonneg hBz_meas fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) v
    have hIs_nn : 0 ≤ ∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|) :=
      setIntegral_nonneg hBz_meas fun _ _ ↦ by positivity
    calc (∫ ζ in Bz, ‖μ ζ‖ ^ v) ^ (1 / v)
        ≤ ((9 / 4 : ℝ) * r ^ 2 * ∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) :=
          Real.rpow_le_rpow hIv_nn hint_le (by positivity)
      _ = ((9 / 4 : ℝ) * r ^ 2) ^ (1 / v) *
            (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) :=
          Real.mul_rpow (by positivity) hIs_nn
      _ = C_μ * r ^ (2 / v) * (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg r), ← Real.rpow_two, ← Real.rpow_mul hr.le,
            show (2 : ℝ) * (1 / v) = 2 / v by ring]
  have hIs_rpow_nn : 0 ≤ (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) :=
    Real.rpow_nonneg (setIntegral_nonneg hBz_meas fun _ _ ↦ by positivity) _
  have hr_cancel : r ^ (1 / p) * r ^ (2 / u - 1) * r ^ (2 / v) = r := by
    have hpow_sum : 1 / p + (2 / u - 1) + 2 / v = 1 := by
      dsimp only [u, v]
      field_simp [hp_pos.ne', (by linarith : 3 * p - 1 ≠ 0), (by linarith : p - 1 ≠ 0)]; ring
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, hpow_sum, Real.rpow_one]
  have htot : ∫ ζ in Bz, ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹ ≤
      (C_w * C_k * C_μ) * r * (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by
    have hmul_assoc_eq : ∫ ζ in Bz, ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹ =
        ∫ ζ in Bz, ‖planarWirtingerDeriv ρ ζ‖ * (‖μ ζ‖ * ‖ζ - z‖⁻¹) :=
      setIntegral_congr_fun hBz_meas fun _ _ ↦ by ring
    rw [hmul_assoc_eq]
    have hq_nn : 0 ≤ (∫ ζ in Bz, (‖μ ζ‖ * ‖ζ - z‖⁻¹) ^ q) ^ (1 / q) :=
      Real.rpow_nonneg (setIntegral_nonneg hBz_meas fun _ _ ↦
        Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))) q) _
    calc ∫ ζ in Bz, ‖planarWirtingerDeriv ρ ζ‖ * (‖μ ζ‖ * ‖ζ - z‖⁻¹)
        ≤ (∫ ζ in Bz, ‖planarWirtingerDeriv ρ ζ‖ ^ (2 * p)) ^ (1 / (2 * p)) *
            (∫ ζ in Bz, (‖μ ζ‖ * ‖ζ - z‖⁻¹) ^ q) ^ (1 / q) := hholder1
      _ ≤ (C_w * r ^ (1 / p)) * ((∫ ζ in Bz, ‖μ ζ‖ ^ v) ^ (1 / v) * (C_k * r ^ (2 / u - 1))) :=
          mul_le_mul hw_bound_Bz (by simpa only [hker_u_rpow] using hq_norm_le) hq_nn
            (by positivity)
      _ ≤ (C_w * r ^ (1 / p)) *
            ((C_μ * r ^ (2 / v) * (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v)) *
              (C_k * r ^ (2 / u - 1))) := by gcongr
      _ = (C_w * C_k * C_μ) * (r ^ (1 / p) * r ^ (2 / u - 1) * r ^ (2 / v)) *
            (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by ring
      _ = (C_w * C_k * C_μ) * r * (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by
          rw [hr_cancel]
  calc r⁻¹ * ∫ ζ in Bz, ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹
      ≤ r⁻¹ * ((C_w * C_k * C_μ) * r *
          (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hr.le)
    _ = (C_w * C_k * C_μ) * (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by
        field_simp [hr.ne']
    _ ≤ C_near * (∫ ζ in Bz, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ^ (1 / v) := by
        dsimp only [C_near]; nlinarith [hIs_rpow_nn]

private lemma tendsto_setIntegral_ball_nhdsGT_zero {f : ℂ → ℝ} (hf : Integrable f volume) (a : ℂ) :
    Tendsto (fun δ : ℝ ↦ ∫ ζ in Metric.ball a δ, f ζ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine hf.tendsto_setIntegral_nhds_zero ?_
  have hc : Continuous fun δ : ℝ ↦ ENNReal.ofReal δ ^ 2 * (NNReal.pi : ℝ≥0∞) :=
    (ENNReal.continuous_mul_const ENNReal.coe_ne_top).comp
      ((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal)
  exact (by simpa using hc.tendsto 0 :
    Tendsto (fun δ : ℝ ↦ volume (Metric.ball a δ)) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_mul_cauchyTransform_kernelSource_nhdsWithin
    {k c₁ c₂ : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hrad : ∀ (t : ℝ) (z : ℂ),
      c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ z - ρ (t : ℂ)‖ ∧ ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    (t : ℝ)
    (hsing_t : Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - (t : ℂ)‖ * |w.im|)) volume)
    (hgt_int : Integrable (fun ζ : ℂ ↦
      ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) volume)
    (hh_int : Integrable (fun ζ : ℂ ↦
      μ ζ * planarWirtingerDeriv ρ ζ / (ρ (t : ℂ) - ρ ζ) ^ 2) volume) :
    Tendsto
      (fun z : ℂ ↦ (z - (t : ℂ)) *
        TauCeti.cauchyTransform
          (fun ζ : ℂ ↦ μ ζ * planarWirtingerDeriv ρ ζ / (ρ (t : ℂ) - ρ ζ) ^ 2) z)
      (𝓝[≠] (t : ℂ)) (𝓝 0) := by
  set h : ℂ → ℂ := fun ζ ↦ μ ζ * planarWirtingerDeriv ρ ζ / (ρ (t : ℂ) - ρ ζ) ^ 2
  set g_t : ℂ → ℝ := fun ζ ↦ ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)
  set s_t : ℂ → ℝ := fun ζ ↦ ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)
  obtain ⟨C_near, v, hC_near, hv_gt1, hnear⟩ :=
    exists_nearBall_singular_cauchy_bound hρ hc₂ (fun s w ↦ (hrad s w).2) t hsing_t
  have hv_pos : 0 < v := zero_lt_one.trans hv_gt1
  have hh_le_gt : ∀ ζ : ℂ, ζ.im ≠ 0 → ‖h ζ‖ ≤ c₁⁻¹ ^ 2 * g_t ζ := by
    intro ζ hζ_im
    have him_pos : 0 < |ζ.im| := abs_pos.mpr hζ_im
    have him_le : |ζ.im| ≤ ‖ζ - (t : ℂ)‖ := by simpa using Complex.abs_im_le_norm (ζ - (t : ℂ))
    have hzt_pos : 0 < ‖ζ - (t : ℂ)‖ := him_pos.trans_le him_le
    have hrho_lb : c₁ * ‖ζ - (t : ℂ)‖ ≤ ‖ρ (t : ℂ) - ρ ζ‖ := by
      rw [norm_sub_rev (ρ (t : ℂ)) (ρ ζ)]; exact (hrad t ζ).1
    have hden_lb : c₁ ^ 2 * (‖ζ - (t : ℂ)‖ * |ζ.im|) ≤ ‖ρ (t : ℂ) - ρ ζ‖ ^ 2 := by
      calc c₁ ^ 2 * (‖ζ - (t : ℂ)‖ * |ζ.im|)
          ≤ c₁ ^ 2 * (‖ζ - (t : ℂ)‖ * ‖ζ - (t : ℂ)‖) := by gcongr
        _ = (c₁ * ‖ζ - (t : ℂ)‖) ^ 2 := by ring
        _ ≤ ‖ρ (t : ℂ) - ρ ζ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hrho_lb 2
    dsimp only [h, g_t]; rw [norm_div, norm_mul, norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb).trans_eq
      (by rw [inv_pow]; ring)
  have hh_le_sq : ∀ {ζ : ℂ} {r₀ : ℝ}, 0 < r₀ → r₀ ≤ ‖ζ - (t : ℂ)‖ →
      ‖h ζ‖ ≤ (c₁ * r₀)⁻¹ ^ 2 * (‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖) := by
    intro ζ r₀ hr₀ hge
    have hrho_lb : c₁ * r₀ ≤ ‖ρ (t : ℂ) - ρ ζ‖ := by
      rw [norm_sub_rev (ρ (t : ℂ)) (ρ ζ)]
      exact (mul_le_mul_of_nonneg_left hge hc₁.le).trans (hrad t ζ).1
    have hsq_lb : (c₁ * r₀) ^ 2 ≤ ‖ρ (t : ℂ) - ρ ζ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrho_lb 2
    dsimp only [h]; rw [norm_div, norm_mul, norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lb).trans_eq
      (by rw [div_eq_inv_mul, inv_pow])
  have hlim_gt := tendsto_setIntegral_ball_nhdsGT_zero hgt_int (t : ℂ)
  have hlim_st : Tendsto (fun δ : ℝ ↦ (∫ ζ in Metric.ball (t : ℂ) δ, s_t ζ) ^ (1 / v))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / v)).continuousAt.tendsto.comp
      (tendsto_setIntegral_ball_nhdsGT_zero hsing_t (t : ℂ))
    rwa [Real.zero_rpow (one_div_ne_zero hv_pos.ne')] at hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K_mid : ℝ := 2 * Real.pi⁻¹ * c₁⁻¹ ^ 2
  set K_near : ℝ := 4 * Real.pi⁻¹ * c₁⁻¹ ^ 2 * C_near
  have hK_mid_pos : 0 < K_mid := by positivity
  have hK_near_pos : 0 < K_near := by positivity
  obtain ⟨δ, ⟨⟨hδ_gt, hδ_st⟩, hδ_mem⟩⟩ :=
    (((hlim_gt.eventually (Iio_mem_nhds (by positivity : 0 < ε / (3 * K_mid)))).and
      (hlim_st.eventually (Iio_mem_nhds (by positivity : 0 < ε / (3 * K_near))))).and
      self_mem_nhdsWithin).exists
  have hδ_pos : 0 < δ := hδ_mem
  set M_h : ℝ := ∫ ζ : ℂ, ‖h ζ‖
  have hMh_nn : 0 ≤ M_h := integral_nonneg fun _ ↦ norm_nonneg _
  set η_out : ℝ := ε * (3 * Real.pi * δ) / (12 * (M_h + 1))
  have hr₁_pos : 0 < min (δ / 4) η_out := lt_min (by positivity) (by positivity)
  filter_upwards [Filter.inter_mem
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) hr₁_pos)) self_mem_nhdsWithin]
    with z ⟨hz_dist, hzt⟩
  rw [dist_zero_right]
  set r : ℝ := ‖z - (t : ℂ)‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hzt)
  have hr_lt_r₁ : r < min (δ / 4) η_out := by simpa [r, dist_eq_norm] using hz_dist
  have hr_lt_δ4 : r < δ / 4 := hr_lt_r₁.trans_le (min_le_left _ _)
  have hr_lt_η : r < η_out := hr_lt_r₁.trans_le (min_le_right _ _)
  set Bδ : Set ℂ := Metric.ball (t : ℂ) δ
  set Bz : Set ℂ := Metric.ball z (r / 2)
  set S_out : Set ℂ := Bδᶜ
  set S_mid : Set ℂ := Bδ \ Bz
  have hBz_sub_Bδ : Bz ⊆ Bδ := fun ζ hζ ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hζ ⊢
    have htri : ‖ζ - (t : ℂ)‖ ≤ ‖ζ - z‖ + ‖z - (t : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - (t : ℂ))
    linarith
  have hBδ_meas : MeasurableSet Bδ := measurableSet_ball
  have hBz_meas : MeasurableSet Bz := measurableSet_ball
  have hSout_meas : MeasurableSet S_out := hBδ_meas.compl
  have hSmid_meas : MeasurableSet S_mid := hBδ_meas.diff hBz_meas
  set φ : ℂ → ℝ := fun ζ ↦ ‖(z - ζ)⁻¹ • h ζ‖
  have hφ_meas : AEStronglyMeasurable φ volume :=
    (((measurable_const.sub measurable_id).inv).aestronglyMeasurable.smul
      hh_int.aestronglyMeasurable).norm
  have hφ_out_le : ∀ ζ ∈ S_out, φ ζ ≤ (4 / (3 * δ)) * ‖h ζ‖ := by
    intro ζ hζ
    have hζ_ge : δ ≤ ‖ζ - (t : ℂ)‖ := by simpa [S_out, Bδ, Metric.mem_ball, dist_eq_norm] using hζ
    have hzw_ge : 3 * δ / 4 ≤ ‖z - ζ‖ := by
      have htri : ‖ζ - (t : ℂ)‖ ≤ ‖z - ζ‖ + ‖z - (t : ℂ)‖ := by
        calc ‖ζ - (t : ℂ)‖ = ‖(z - (t : ℂ)) - (z - ζ)‖ := by ring_nf
          _ ≤ ‖z - (t : ℂ)‖ + ‖z - ζ‖ := norm_sub_le _ _
          _ = ‖z - ζ‖ + ‖z - (t : ℂ)‖ := add_comm _ _
      linarith
    have hzw_pos : 0 < ‖z - ζ‖ := (by positivity : 0 < 3 * δ / 4).trans_le hzw_ge
    dsimp only [φ]; rw [norm_smul, norm_inv]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_le_iff_one_le_mul₀ hzw_pos]
    have : (4 / (3 * δ)) * (3 * δ / 4) = 1 := by field_simp [hδ_pos.ne']
    nlinarith
  have hφ_out_int : IntegrableOn φ S_out volume :=
    (hh_int.norm.integrableOn.const_mul (4 / (3 * δ))).mono' hφ_meas.restrict
      ((ae_restrict_mem hSout_meas).mono fun ζ hζ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hφ_out_le ζ hζ)
  have hI_out : r * Real.pi⁻¹ * ∫ ζ in S_out, φ ζ < ε / 3 := by
    have hint_le : ∫ ζ in S_out, φ ζ ≤ (4 / (3 * δ)) * M_h :=
      (integral_mono_ae hφ_out_int (hh_int.norm.integrableOn.const_mul _)
        ((ae_restrict_mem hSout_meas).mono hφ_out_le)).trans
        ((integral_const_mul _ _).le.trans (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hh_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
          (by positivity)))
    calc r * Real.pi⁻¹ * ∫ ζ in S_out, φ ζ
        ≤ r * Real.pi⁻¹ * ((4 / (3 * δ)) * (M_h + 1)) :=
          mul_le_mul_of_nonneg_left (hint_le.trans (by gcongr; linarith)) (by positivity)
      _ < η_out * Real.pi⁻¹ * ((4 / (3 * δ)) * (M_h + 1)) :=
          mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_right hr_lt_η (inv_pos.mpr Real.pi_pos)) (by positivity)
      _ = ε / 3 := by
          dsimp only [η_out]
          field_simp [Real.pi_pos.ne', hδ_pos.ne', (by linarith : M_h + 1 ≠ 0)]; ring
  have hφ_mid_ae : ∀ᵐ ζ : ℂ ∂volume.restrict S_mid, φ ζ ≤ (2 / r) * c₁⁻¹ ^ 2 * g_t ζ := by
    filter_upwards [ae_restrict_mem hSmid_meas, ae_restrict_of_ae ae_im_ne_zero] with ζ hζ hζ_im
    have hzw_ge : r / 2 ≤ ‖z - ζ‖ := by
      have hnot : ζ ∉ Bz := hζ.2
      rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
    dsimp only [φ]; rw [norm_smul, norm_inv]
    exact (mul_le_mul (inv_anti₀ (half_pos hr_pos) hzw_ge) (hh_le_gt ζ hζ_im)
      (norm_nonneg _) (by positivity)).trans_eq (by rw [inv_div]; ring)
  have hφ_mid_int : IntegrableOn φ S_mid volume :=
    (hgt_int.integrableOn.const_mul ((2 / r) * c₁⁻¹ ^ 2)).mono' hφ_meas.restrict
      (hφ_mid_ae.mono fun ζ hζ ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have hI_mid : r * Real.pi⁻¹ * ∫ ζ in S_mid, φ ζ < ε / 3 := by
    have hint_le : ∫ ζ in S_mid, φ ζ ≤ (2 / r) * c₁⁻¹ ^ 2 * ∫ ζ in Bδ, g_t ζ :=
      (integral_mono_ae hφ_mid_int (hgt_int.integrableOn.const_mul _) hφ_mid_ae).trans
        ((integral_const_mul _ _).le.trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hgt_int.integrableOn (Eventually.of_forall fun _ ↦ by positivity)
            Set.sdiff_subset.eventuallySubset) (by positivity)))
    calc r * Real.pi⁻¹ * ∫ ζ in S_mid, φ ζ
        ≤ r * Real.pi⁻¹ * ((2 / r) * c₁⁻¹ ^ 2 * ∫ ζ in Bδ, g_t ζ) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = K_mid * ∫ ζ in Bδ, g_t ζ := by
          dsimp only [K_mid]; field_simp [hr_pos.ne', Real.pi_pos.ne']
      _ < K_mid * (ε / (3 * K_mid)) := mul_lt_mul_of_pos_left hδ_gt hK_mid_pos
      _ = ε / 3 := by field_simp [hK_mid_pos.ne']
  have hφ_Bz_le : ∀ ζ ∈ Bz,
      φ ζ ≤ 4 * c₁⁻¹ ^ 2 * r⁻¹ ^ 2 * (‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹) := by
    intro ζ hζ
    have hdist : ‖ζ - z‖ < r / 2 := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hζ
    have hζt_ge : r / 2 ≤ ‖ζ - (t : ℂ)‖ := by
      have htri : ‖z - (t : ℂ)‖ ≤ ‖ζ - (t : ℂ)‖ + ‖ζ - z‖ := by
        calc ‖z - (t : ℂ)‖ = ‖(ζ - (t : ℂ)) - (ζ - z)‖ := by ring_nf
          _ ≤ ‖ζ - (t : ℂ)‖ + ‖ζ - z‖ := norm_sub_le _ _
      linarith
    dsimp only [φ]; rw [norm_smul, norm_inv, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (hh_le_sq (half_pos hr_pos) hζt_ge)
      (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by field_simp [hc₁.ne', hr_pos.ne']; ring)
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  obtain ⟨p_g, _, hp_g, _, hG_g0⟩ :=
    gehring_quasiconformal_higherIntegrability_proved (one_le_maximalDilatation hk)
  have hG_g : SatisfiesGehringReverseHolder p_g _ ρ Set.univ :=
    hG_g0 Set.univ Set.univ isOpen_univ ρ hρ.isQuasiconformalHomeomorphOn
  have h2p_gt2 : (2 : ℝ) < 2 * p_g := by linarith
  have hw_2pg := integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder
    hρ hG_g z (2 * r)
  have hcb_sub_Q : Metric.closedBall z r ⊆ axisSquare z (2 * r) := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    exact mem_axisSquare_iff.mpr ⟨(Complex.abs_re_le_norm (ζ - z)).trans (by linarith),
      (Complex.abs_im_le_norm (ζ - z)).trans (by linarith)⟩
  have hprod_2pg_cb : IntegrableOn
      (fun ζ : ℂ ↦ ‖μ ζ * planarWirtingerDeriv ρ ζ‖ ^ (2 * p_g))
      (Metric.closedBall z r) volume := by
    have hsm : AEStronglyMeasurable
        (fun ζ : ℂ ↦ ‖μ ζ * planarWirtingerDeriv ρ ζ‖ ^ (2 * p_g))
        (volume.restrict (Metric.closedBall z r)) :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * p_g)).comp_aestronglyMeasurable
        (hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul
          (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable).norm).restrict
    refine (hw_2pg.mono_set hcb_sub_Q).mono' hsm ?_
    filter_upwards [ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with ζ hμζ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hμζ.trans hk.lt_one.le))
      (by positivity)
  have hker_mw_int : IntegrableOn
      (fun ζ : ℂ ↦ ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹) Bz volume := by
    let F_cb : ℂ → ℂ := (Metric.closedBall z r).indicator (fun ζ ↦ μ ζ * planarWirtingerDeriv ρ ζ)
    let p_nn : ℝ≥0 := ⟨2 * p_g, by positivity⟩
    have hp1_le : (1 : ℝ≥0∞) ≤ (p_nn : ℝ≥0∞) := by exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * p_g)
    have hp2 : (2 : ℝ≥0∞) < (p_nn : ℝ≥0∞) := by exact_mod_cast h2p_gt2
    have hp_ne0 : (p_nn : ℝ≥0∞) ≠ 0 := by positivity
    have hF_memLp : MemLp F_cb (p_nn : ℝ≥0∞) volume := by
      have hsm : AEStronglyMeasurable F_cb volume :=
        (hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul
          (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable).indicator
          measurableSet_closedBall
      refine (integrable_norm_rpow_iff hsm hp_ne0 ENNReal.coe_ne_top).mp ?_
      change Integrable (fun ζ ↦ ‖F_cb ζ‖ ^ (2 * p_g)) volume
      rw [← integrable_indicator_iff measurableSet_closedBall] at hprod_2pg_cb
      refine hprod_2pg_cb.congr (Eventually.of_forall fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ Metric.closedBall z r
      · simp [F_cb, hζ]
      · simp [F_cb, hζ, Real.zero_rpow (by positivity : (2 * p_g : ℝ) ≠ 0)]
    have hF_supp : Function.support F_cb ⊆ Metric.closedBall 0 (‖z‖ + r) := fun ζ hζ ↦ by
      have hζB : ζ ∈ Metric.closedBall z r := by
        by_contra hnot; exact hζ (Set.indicator_of_notMem hnot _)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hzw : ‖ζ - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζB
      calc ‖ζ‖ = ‖(ζ - z) + z‖ := by ring_nf
        _ ≤ ‖ζ - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + r := by linarith
    have hconj := ENNReal.HolderConjugate.conjExponent hp1_le
    have hq2 : (p_nn : ℝ≥0∞).conjExponent < 2 := by
      have h1 : (p_nn : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.2 hp2
      by_contra hge; push Not at hge
      have hsum : (p_nn : ℝ≥0∞)⁻¹ + (p_nn : ℝ≥0∞).conjExponent⁻¹ < (2 : ℝ≥0∞)⁻¹ + 2⁻¹ :=
        ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.2 (by positivity)) h1
          (ENNReal.inv_le_inv.2 hge)
      rw [hconj.inv_add_inv_eq_one, ENNReal.inv_two_add_inv_two] at hsum
      exact lt_irrefl 1 hsum
    have hint_all := (TauCeti.integrable_sub_inv_smul_of_memLp hq2 hF_memLp hF_supp z).norm
    have hBz_sub_cb : Bz ⊆ Metric.closedBall z r :=
      (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
    refine (hint_all.integrableOn.mono_set hBz_sub_cb).congr_fun (fun ζ hζ ↦ ?_) hBz_meas
    simp only [F_cb, Set.indicator_of_mem (hBz_sub_cb hζ), norm_smul, norm_inv, norm_mul,
      norm_sub_rev]; ring
  have hφ_Bz_int : IntegrableOn φ Bz volume :=
    (hker_mw_int.const_mul (4 * c₁⁻¹ ^ 2 * r⁻¹ ^ 2)).mono' hφ_meas.restrict
      ((ae_restrict_mem hBz_meas).mono fun ζ hζ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hφ_Bz_le ζ hζ)
  have hI_Bz : r * Real.pi⁻¹ * ∫ ζ in Bz, φ ζ < ε / 3 := by
    have hint_le : ∫ ζ in Bz, φ ζ ≤
        4 * c₁⁻¹ ^ 2 * r⁻¹ ^ 2 * ∫ ζ in Bz, ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹ := by
      rw [← integral_const_mul]
      exact integral_mono_ae hφ_Bz_int (hker_mw_int.const_mul _)
        ((ae_restrict_mem hBz_meas).mono hφ_Bz_le)
    have hIs_sub : ∫ ζ in Bz, s_t ζ ≤ ∫ ζ in Bδ, s_t ζ :=
      setIntegral_mono_set hsing_t.integrableOn (Eventually.of_forall fun _ ↦ by positivity)
        hBz_sub_Bδ.eventuallySubset
    have hIs_nn : 0 ≤ ∫ ζ in Bz, s_t ζ := setIntegral_nonneg hBz_meas fun _ _ ↦ by positivity
    calc r * Real.pi⁻¹ * ∫ ζ in Bz, φ ζ
        ≤ r * Real.pi⁻¹ *
            (4 * c₁⁻¹ ^ 2 * r⁻¹ ^ 2 *
              ∫ ζ in Bz, ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 4 * Real.pi⁻¹ * c₁⁻¹ ^ 2 *
            (r⁻¹ * ∫ ζ in Bz, ‖μ ζ‖ * ‖planarWirtingerDeriv ρ ζ‖ * ‖ζ - z‖⁻¹) := by
          field_simp [hr_pos.ne', Real.pi_pos.ne']
      _ ≤ 4 * Real.pi⁻¹ * c₁⁻¹ ^ 2 * (C_near * (∫ ζ in Bz, s_t ζ) ^ (1 / v)) :=
          mul_le_mul_of_nonneg_left (hnear z hzt) (by positivity)
      _ ≤ 4 * Real.pi⁻¹ * c₁⁻¹ ^ 2 * (C_near * (∫ ζ in Bδ, s_t ζ) ^ (1 / v)) := by gcongr
      _ = K_near * (∫ ζ in Bδ, s_t ζ) ^ (1 / v) := by dsimp only [K_near]; ring
      _ < K_near * (ε / (3 * K_near)) := mul_lt_mul_of_pos_left hδ_st hK_near_pos
      _ = ε / 3 := by field_simp [hK_near_pos.ne']
  have hBδ_union : S_mid ∪ Bz = Bδ := Set.sdiff_union_of_subset hBz_sub_Bδ
  have hφ_Bδ_int : IntegrableOn φ Bδ volume := hBδ_union ▸ hφ_mid_int.union hφ_Bz_int
  have hφ_all_int : Integrable φ volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self Bδ]; exact hφ_Bδ_int.union hφ_out_int
  have hsplit_int : ∫ ζ : ℂ, φ ζ =
      (∫ ζ in S_out, φ ζ) + (∫ ζ in S_mid, φ ζ) + ∫ ζ in Bz, φ ζ := by
    have h1 : ∫ ζ : ℂ, φ ζ = (∫ ζ in Bδ, φ ζ) + ∫ ζ in S_out, φ ζ :=
      (integral_add_compl hBδ_meas hφ_all_int).symm
    have h2 : ∫ ζ in Bδ, φ ζ = (∫ ζ in S_mid, φ ζ) + ∫ ζ in Bz, φ ζ := by
      rw [← hBδ_union, setIntegral_union disjoint_sdiff_left hBz_meas hφ_mid_int hφ_Bz_int]
    linarith
  calc ‖(z - (t : ℂ)) * TauCeti.cauchyTransform h z‖
      ≤ r * Real.pi⁻¹ * ∫ ζ : ℂ, φ ζ := by
        rw [norm_mul, TauCeti.cauchyTransform_apply, norm_smul, norm_inv,
          Complex.norm_of_nonneg Real.pi_pos.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = r * Real.pi⁻¹ * (∫ ζ in S_out, φ ζ) + r * Real.pi⁻¹ * (∫ ζ in S_mid, φ ζ) +
          r * Real.pi⁻¹ * (∫ ζ in Bz, φ ζ) := by rw [hsplit_int]; ring
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end PunctureAsymptotics

/-! ### 2. Pointwise Cauchy–Pompeiu Kernel Pullback Identity -/

section PointwiseKernelIdentity

private lemma planarCauchyPompeiu_eq_cauchyTransform (h : ℂ → ℂ) (z₀ : ℂ) :
    planarCauchyPompeiu h z₀ = TauCeti.cauchyTransform h z₀ := by
  rw [planarCauchyPompeiu_apply, TauCeti.cauchyTransform_apply, neg_mul, smul_eq_mul,
    neg_mul_eq_mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, div_eq_mul_inv, mul_comm, ← neg_mul, neg_inv, neg_sub]

/-- **Pointwise Cauchy–Pompeiu kernel pullback identity under singular TWB integrability**:
for every compactly supported $k$-Beltrami solution $\rho : \mathbb{C} \simeq \mathbb{C}$ whose
dilatation $\mu$ satisfies `SatisfiesUniformSingularTWB μ`, every real basepoint $t \in \mathbb{R}$,
and every off-puncture point $z_0 \neq t$,
$$(\rho(t) - \rho(z_0))^{-1} - (\rho'(t)(t - z_0))^{-1} =
  \mathcal{P}\!\left(z \mapsto
    \frac{\mu(z)\,\partial_z \rho(z)}{(\rho(t) - \rho(z))^2}\right)(z_0).$$ -/
theorem cauchy_kernel_pullback_sub_eq_planarCauchyPompeiu_of_singularTWB
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (t : ℝ) {z₀ : ℂ} (hz₀ : z₀ ≠ (t : ℂ)) :
    (ρ (t : ℂ) - ρ z₀)⁻¹ - (deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z₀))⁻¹ =
      planarCauchyPompeiu
        (fun z : ℂ ↦ μ z * planarWirtingerDeriv ρ z / (ρ (t : ℂ) - ρ z) ^ 2) z₀ := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hTWB_plain : SatisfiesUniformTWB μ :=
    hTWB.satisfiesUniformTWB hρ.isCompactBeltramiCoeff.aestronglyMeasurable
  obtain ⟨M_sing, hM_pos, hsing⟩ := hTWB
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hrad⟩ := exists_uniform_radial_biLipschitz hρ hTWB_plain
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨hdiff_t, hderiv_ne⟩ := twb_differentiableAt_and_deriv_ne_zero hρ hTWB_plain t
  obtain ⟨_, _, hreal_wt⟩ := exists_real_weighted_cauchyPompeiu_bound_of_singularTWB hk hc₂
  obtain ⟨hgt_int, -⟩ := hreal_wt μ ρ hρ (fun s z ↦ (hrad s z).2) M_sing hM_pos hsing t
  set h : ℂ → ℂ := fun z ↦ μ z * planarWirtingerDeriv ρ z / (ρ (t : ℂ) - ρ z) ^ 2
  have hh_meas : AEStronglyMeasurable h volume :=
    ((hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul
      (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable).mul
      ((((continuous_const.sub ρ.continuous).pow 2).measurable).inv.aestronglyMeasurable)).congr
      (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
  have hh_int : Integrable h volume := by
    refine (hgt_int.const_mul (c₁⁻¹ ^ 2)).mono' hh_meas ?_
    filter_upwards [ae_im_ne_zero] with z hz_im
    have him_pos : 0 < |z.im| := abs_pos.mpr hz_im
    have him_le : |z.im| ≤ ‖z - (t : ℂ)‖ := by simpa using Complex.abs_im_le_norm (z - (t : ℂ))
    have hzt_pos : 0 < ‖z - (t : ℂ)‖ := him_pos.trans_le him_le
    have hrho_lb : c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ (t : ℂ) - ρ z‖ := by
      rw [norm_sub_rev (ρ (t : ℂ)) (ρ z)]; exact (hrad t z).1
    have hden_lb : c₁ ^ 2 * (‖z - (t : ℂ)‖ * |z.im|) ≤ ‖ρ (t : ℂ) - ρ z‖ ^ 2 := by
      calc c₁ ^ 2 * (‖z - (t : ℂ)‖ * |z.im|)
          ≤ c₁ ^ 2 * (‖z - (t : ℂ)‖ * ‖z - (t : ℂ)‖) := by gcongr
        _ = (c₁ * ‖z - (t : ℂ)‖) ^ 2 := by ring
        _ ≤ ‖ρ (t : ℂ) - ρ z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hrho_lb 2
    dsimp only [h]; rw [norm_div, norm_mul, norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb).trans_eq
      (by rw [inv_pow]; ring)
  have hh_csupp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact
      hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact (fun z hz ↦ subset_tsupport μ ?_)
    intro hμ0; apply hz
    change μ z * planarWirtingerDeriv ρ z / (ρ (t : ℂ) - ρ z) ^ 2 = 0
    rw [hμ0, zero_mul, zero_div]
  let U : Opens ℂ := ⟨{(t : ℂ)}ᶜ, isOpen_compl_singleton⟩
  let g_inv : ℂ → ℂ := fun w ↦ (ρ (t : ℂ) - w)⁻¹
  let u : ℂ → ℂ := g_inv ∘ ρ
  have hg_inv_hol : DifferentiableOn ℂ g_inv {ρ (t : ℂ)}ᶜ := fun w hw ↦
    (((differentiableAt_const (ρ (t : ℂ))).sub differentiableAt_id).inv
      (sub_ne_zero.mpr (Ne.symm hw))).differentiableWithinAt
  have hg_inv_deriv : ∀ w : ℂ, w ≠ ρ (t : ℂ) → HasDerivAt g_inv (1 / (ρ (t : ℂ) - w) ^ 2) w := by
    intro w hw
    have hsub : HasDerivAt (fun x : ℂ ↦ ρ (t : ℂ) - x) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (ρ (t : ℂ))
    have hd := hsub.inv (sub_ne_zero.mpr hw.symm)
    rwa [neg_neg] at hd
  have hmaps_U : MapsTo (ρ : ℂ → ℂ) (U : Set ℂ) {ρ (t : ℂ)}ᶜ := fun z hz h_eq ↦
    hz (ρ.injective h_eq)
  have hu_cont : ContinuousOn u U :=
    (hg_inv_hol.continuousOn).comp ρ.continuous.continuousOn hmaps_U
  have hqc := hρ.isQuasiconformalHomeomorphOn
  have hu_acl : IsACLOn U u :=
    isACLOn_comp_left_contDiffOn (hqc.isACLOn.mono (Set.subset_univ _))
      ρ.continuous.continuousOn hmaps_U
      ((hg_inv_hol.contDiffOn isOpen_compl_singleton).restrict_scalars ℝ) isOpen_compl_singleton
  have hρ_diff_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z := by
    simpa only [Measure.restrict_univ] using hqc.ae_differentiableAt
  have hu_diff_U : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ u z := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet, ae_restrict_of_ae hρ_diff_ae]
      with z hzU hdz
    exact ((hg_inv_deriv (ρ z) (hmaps_U hzU)).differentiableAt.restrictScalars ℝ).comp z hdz
  have hu_grad_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) U volume := by
    rw [locallyIntegrableOn_iff (hs := U.isOpen.isLocallyClosed)]
    intro K hKU hK_comp
    have hDf2_K := hqc.integrableOn_norm_fderiv_sq_of_isCompact hK_comp (Set.subset_univ _)
    have hdg_cont : ContinuousOn (fun z : ℂ ↦ ‖deriv g_inv (ρ z)‖ ^ 2) K := by
      have h1 : ContinuousOn (fun z : ℂ ↦ ‖(1 : ℂ) / (ρ (t : ℂ) - ρ z) ^ 2‖ ^ 2) K := by
        refine ContinuousOn.pow (continuous_norm.comp_continuousOn ?_) 2
        refine continuousOn_const.div ((continuousOn_const.sub ρ.continuous.continuousOn).pow 2)
          fun z hzK ↦ pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm (hmaps_U (hKU hzK))))
      exact h1.congr fun z hzK ↦ by rw [(hg_inv_deriv (ρ z) (hmaps_U (hKU hzK))).deriv]
    obtain ⟨B_K, hBK⟩ := hK_comp.exists_bound_of_continuousOn hdg_cont
    refine (hDf2_K.const_mul (max B_K 0)).mono'
      (((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hK_comp.measurableSet, ae_restrict_of_ae hρ_diff_ae]
      with z hzK hdz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hw_ne : ρ z ≠ ρ (t : ℂ) := hmaps_U (hKU hzK)
    have hgd_c : HasDerivAt g_inv (deriv g_inv (ρ z)) (ρ z) := by
      rw [(hg_inv_deriv (ρ z) hw_ne).deriv]; exact hg_inv_deriv (ρ z) hw_ne
    have hfd_comp : fderiv ℝ u z =
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g_inv (ρ z))).restrictScalars ℝ).comp
          (fderiv ℝ (ρ : ℂ → ℂ) z) :=
      (hgd_c.hasFDerivAt.restrictScalars ℝ |>.comp z hdz.hasFDerivAt).fderiv
    have hop_le : ‖fderiv ℝ u z‖ ≤ ‖deriv g_inv (ρ z)‖ * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ := by
      rw [hfd_comp]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, norm_mul,
        mul_comm ‖_‖ ‖deriv g_inv (ρ z)‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((fderiv ℝ (ρ : ℂ → ℂ) z).le_opNorm v) (norm_nonneg _)
    have hb := hBK z hzK
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
    exact ((pow_le_pow_left₀ (norm_nonneg _) hop_le 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_right (hb.trans (le_max_left _ _)) (sq_nonneg _))
  have hbar_u_ae : planarWirtingerDerivBar u =ᵐ[volume.restrict U] h := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet, ae_restrict_of_ae hρ_diff_ae,
      ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq] with z hzU hdz hbel
    have hd_c := hg_inv_deriv (ρ z) (hmaps_U hzU)
    rw [planarWirtingerDerivBar_comp_of_differentiableAt_left hd_c.differentiableAt hdz,
      hd_c.deriv, hbel]; dsimp only [h]; ring
  obtain ⟨v_hol, hv_hol, huv_ae⟩ :=
    ((hasWeakConjWirtingerDerivOn_of_isACLOn hu_cont hu_acl hu_grad_loc hu_diff_U).congr_ae_deriv
      hbar_u_ae).exists_differentiableOn_ae_eq_cauchyTransform_add hh_int
  obtain ⟨p_g, _, hp_g, _, hG_g0⟩ :=
    gehring_quasiconformal_higherIntegrability_proved (one_le_maximalDilatation hk)
  have hG_g : SatisfiesGehringReverseHolder p_g _ ρ Set.univ :=
    hG_g0 Set.univ Set.univ isOpen_univ ρ hqc
  have hTh_cont_U : ContinuousOn (TauCeti.cauchyTransform h) U := by
    intro w₀ hw₀
    have hw₀_ne : w₀ ≠ (t : ℂ) := hw₀
    set r₀ : ℝ := ‖w₀ - (t : ℂ)‖ / 2
    have hr₀ : 0 < r₀ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw₀_ne))
    have hcb_Q : Metric.closedBall w₀ r₀ ⊆ axisSquare w₀ (2 * r₀) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact mem_axisSquare_iff.mpr ⟨(Complex.abs_re_le_norm (z - w₀)).trans (by linarith),
        (Complex.abs_im_le_norm (z - w₀)).trans (by linarith)⟩
    have hw_rpow_cb := (integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder
      hρ hG_g w₀ (2 * r₀)).mono_set hcb_Q
    have hh_ball : IntegrableOn (fun z : ℂ ↦ ‖h z‖ ^ (2 * p_g))
        (Metric.closedBall w₀ r₀) volume := by
      set B_const : ℝ := ((c₁ * r₀)⁻¹ ^ 2) ^ (2 * p_g)
      refine (hw_rpow_cb.const_mul B_const).mono'
        (((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * p_g)).comp_aestronglyMeasurable
          hh_meas.norm).restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hz_cb hμz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hzw₀ : ‖z - w₀‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb
      have hzt_ge : r₀ ≤ ‖z - (t : ℂ)‖ := by
        have htri : ‖w₀ - (t : ℂ)‖ ≤ ‖z - (t : ℂ)‖ + ‖z - w₀‖ := by
          calc ‖w₀ - (t : ℂ)‖ = ‖(z - (t : ℂ)) - (z - w₀)‖ := by ring_nf
            _ ≤ ‖z - (t : ℂ)‖ + ‖z - w₀‖ := norm_sub_le _ _
        dsimp only [r₀] at hzw₀ ⊢; linarith
      have hrho_lb : c₁ * r₀ ≤ ‖ρ (t : ℂ) - ρ z‖ := by
        rw [norm_sub_rev (ρ (t : ℂ)) (ρ z)]
        exact (mul_le_mul_of_nonneg_left hzt_ge hc₁.le).trans (hrad t z).1
      have hsq_lb : (c₁ * r₀) ^ 2 ≤ ‖ρ (t : ℂ) - ρ z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrho_lb 2
      have hh_ub : ‖h z‖ ≤ (c₁ * r₀)⁻¹ ^ 2 * ‖planarWirtingerDeriv ρ z‖ := by
        dsimp only [h]; rw [norm_div, norm_mul, norm_pow]
        calc ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / ‖ρ (t : ℂ) - ρ z‖ ^ 2
            ≤ ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (c₁ * r₀) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lb
          _ ≤ 1 * ‖planarWirtingerDeriv ρ z‖ / (c₁ * r₀) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hμz.trans hk.lt_one.le) (norm_nonneg _))
                (by positivity)
          _ = (c₁ * r₀)⁻¹ ^ 2 * ‖planarWirtingerDeriv ρ z‖ := by
              rw [one_mul, div_eq_inv_mul, inv_pow]
      exact (Real.rpow_le_rpow (norm_nonneg _) hh_ub (by positivity)).trans_eq
        (Real.mul_rpow (sq_nonneg _) (norm_nonneg _))
    exact (continuousAt_cauchyTransform_of_integrable_of_memLp_ball hh_int hr₀ hp_g
      hh_ball).continuousWithinAt
  have huv_eqOn : Set.EqOn u (TauCeti.cauchyTransform h + v_hol) U :=
    Measure.eqOn_open_of_ae_eq huv_ae U.isOpen hu_cont (hTh_cont_U.add hv_hol.continuousOn)
  let W : ℂ → ℂ := fun z ↦ v_hol z - (deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z))⁻¹
  have hW_eq_on : ∀ z : ℂ, z ≠ (t : ℂ) →
      W z = (ρ (t : ℂ) - ρ z)⁻¹ - (deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z))⁻¹ -
        TauCeti.cauchyTransform h z := by
    intro z hz
    have heq := huv_eqOn hz
    simp only [u, g_inv, Function.comp_apply, Pi.add_apply] at heq
    dsimp only [W]; linear_combination -heq
  have hW_hol_punct : DifferentiableOn ℂ W (Set.univ \ {(t : ℂ)}) := by
    have hv_sub : DifferentiableOn ℂ v_hol (Set.univ \ {(t : ℂ)}) := hv_hol.mono fun _ hz ↦ hz.2
    refine hv_sub.sub fun z hz ↦ ?_
    have hzt : (t : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
    exact (((differentiableAt_const (t : ℂ)).sub differentiableAt_id).const_mul
      (deriv (ρ : ℂ → ℂ) (t : ℂ))).inv (mul_ne_zero hderiv_ne hzt) |>.differentiableWithinAt
  have hdiff_cancel : Tendsto
      (fun z : ℂ ↦ (z - (t : ℂ)) *
        ((ρ (t : ℂ) - ρ z)⁻¹ - (deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z))⁻¹))
      (𝓝[≠] (t : ℂ)) (𝓝 0) := by
    have hslope : Tendsto (fun z : ℂ ↦ (z - (t : ℂ))⁻¹ * (ρ z - ρ (t : ℂ)))
        (𝓝[≠] (t : ℂ)) (𝓝 (deriv (ρ : ℂ → ℂ) (t : ℂ))) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_t.hasDerivAt).congr fun z ↦ by
        simp [slope, vsub_eq_sub, smul_eq_mul]
    have hsub_zero : Tendsto
        (fun z : ℂ ↦ -((z - (t : ℂ))⁻¹ * (ρ z - ρ (t : ℂ)))⁻¹ +
          (deriv (ρ : ℂ → ℂ) (t : ℂ))⁻¹)
        (𝓝[≠] (t : ℂ)) (𝓝 0) := by
      have h1 := (hslope.inv₀ hderiv_ne).neg.add
        (tendsto_const_nhds (x := (deriv (ρ : ℂ → ℂ) (t : ℂ))⁻¹))
      rwa [neg_add_cancel] at h1
    refine hsub_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z ≠ (t : ℂ) := hz
    have hzt1 : z - (t : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
    have hzt2 : (t : ℂ) - z ≠ 0 := sub_ne_zero.mpr hzne.symm
    have hrho_ne : ρ (t : ℂ) - ρ z ≠ 0 := sub_ne_zero.mpr fun h_eq ↦ hzne.symm (ρ.injective h_eq)
    have hrho_ne' : ρ z - ρ (t : ℂ) ≠ 0 := sub_ne_zero.mpr fun h_eq ↦ hzne (ρ.injective h_eq)
    field_simp [hzt1, hzt2, hrho_ne, hrho_ne', hderiv_ne]; ring
  have hTh_punct := tendsto_sub_mul_cauchyTransform_kernelSource_nhdsWithin
    hρ hc₁ hc₂ hrad t (hsing t).1 hgt_int hh_int
  have hW_mul_zero : Tendsto (fun z : ℂ ↦ (z - (t : ℂ)) * (W z - W (t : ℂ)))
      (𝓝[≠] (t : ℂ)) (𝓝 0) := by
    have hW_only : Tendsto (fun z : ℂ ↦ (z - (t : ℂ)) * W z) (𝓝[≠] (t : ℂ)) (𝓝 0) := by
      refine (by simpa using hdiff_cancel.sub hTh_punct :
        Tendsto (fun z : ℂ ↦ (z - (t : ℂ)) *
            ((ρ (t : ℂ) - ρ z)⁻¹ - (deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z))⁻¹) -
          (z - (t : ℂ)) * TauCeti.cauchyTransform h z) (𝓝[≠] (t : ℂ)) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hW_eq_on z hz]; ring
    have hc : Continuous (fun z : ℂ ↦ (z - (t : ℂ)) * W (t : ℂ)) :=
      (continuous_id.sub continuous_const).mul continuous_const
    have ht := hc.tendsto (t : ℂ)
    rw [sub_self, zero_mul] at ht
    simpa [mul_sub] using hW_only.sub (ht.mono_left nhdsWithin_le_nhds)
  have hW_littleO : (fun z : ℂ ↦ W z - W (t : ℂ)) =o[𝓝[≠] (t : ℂ)] fun z ↦ (z - (t : ℂ))⁻¹ := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr
        ((tendsto_zero_iff_norm_tendsto_zero.mp hW_mul_zero).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z _
      rw [div_inv_eq_mul, mul_comm, norm_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz hinv0
      exact absurd (inv_eq_zero.mp hinv0) (sub_ne_zero.mpr hz)
  have hW_upd_entire : Differentiable ℂ (Function.update W (t : ℂ) (limUnder (𝓝[≠] (t : ℂ)) W)) :=
    differentiableOn_univ.mp
      (Complex.differentiableOn_update_limUnder_of_isLittleO
        Filter.univ_mem hW_hol_punct hW_littleO)
  have hW_cocompact : Tendsto (Function.update W (t : ℂ) (limUnder (𝓝[≠] (t : ℂ)) W))
      (cocompact ℂ) (𝓝 0) := by
    have hu_cocompact : Tendsto (fun z : ℂ ↦ (ρ (t : ℂ) - ρ z)⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_inf : Tendsto (fun z : ℂ ↦ ‖ρ (t : ℂ) - ρ z‖) (cocompact ℂ) atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        filter_upwards [(isCompact_closedBall (t : ℂ) ((max B 0 + 1) / c₁)).compl_mem_cocompact]
          with z hz
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hz
        have hlb : max B 0 + 1 ≤ c₁ * ‖z - (t : ℂ)‖ := by
          have := mul_le_mul_of_nonneg_left hz.le hc₁.le
          rwa [mul_div_cancel₀ _ hc₁.ne'] at this
        have hrho : c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ (t : ℂ) - ρ z‖ := by
          rw [norm_sub_rev (ρ (t : ℂ)) (ρ z)]; exact (hrad t z).1
        linarith [le_max_left B 0]
      exact (tendsto_inv_atTop_zero.comp hnorm_inf).congr fun z ↦ (norm_inv _).symm
    have hlin_cocompact : Tendsto
        (fun z : ℂ ↦ (deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z))⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_inf : Tendsto (fun z : ℂ ↦ ‖deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z)‖)
          (cocompact ℂ) atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        have hd_pos : 0 < ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ := norm_pos_iff.mpr hderiv_ne
        filter_upwards [(isCompact_closedBall (t : ℂ)
          ((max B 0 + 1) / ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖)).compl_mem_cocompact] with z hz
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hz
        rw [norm_mul, norm_sub_rev (t : ℂ) z]
        have hlb : max B 0 + 1 ≤ ‖deriv (ρ : ℂ → ℂ) (t : ℂ)‖ * ‖z - (t : ℂ)‖ := by
          have := mul_le_mul_of_nonneg_left hz.le hd_pos.le
          rwa [mul_div_cancel₀ _ hd_pos.ne'] at this
        linarith [le_max_left B 0]
      exact (tendsto_inv_atTop_zero.comp hnorm_inf).congr fun z ↦ (norm_inv _).symm
    have hTh_cocompact : Tendsto (TauCeti.cauchyTransform h) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact hh_csupp.tendsto_cauchyTransform_cobounded hh_int
    refine (by simpa using (hu_cocompact.sub hlin_cocompact).sub hTh_cocompact :
      Tendsto (fun z : ℂ ↦ (ρ (t : ℂ) - ρ z)⁻¹ -
        (deriv (ρ : ℂ → ℂ) (t : ℂ) * ((t : ℂ) - z))⁻¹ - TauCeti.cauchyTransform h z)
        (cocompact ℂ) (𝓝 0)).congr' ?_
    filter_upwards [(isCompact_singleton (x := (t : ℂ))).compl_mem_cocompact] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    rw [Function.update_of_ne hz, ← hW_eq_on z hz]
  have hW_z₀ : W z₀ = 0 := by
    have h0 := hW_upd_entire.apply_eq_of_tendsto_cocompact z₀ hW_cocompact
    rwa [Function.update_of_ne hz₀] at h0
  rw [hW_eq_on z₀ hz₀, sub_eq_zero] at hW_z₀
  rw [hW_z₀, planarCauchyPompeiu_eq_cauchyTransform]

end PointwiseKernelIdentity

/-! ### 3. Integrated Semmes–Cauchy–Pompeiu Contour-Jump Identity -/

section IntegratedSemmesIdentity

/-- **Integrated Semmes–Cauchy–Pompeiu contour-jump identity**:
for every compactly supported $k$-Beltrami solution $\rho : \mathbb{C} \simeq \mathbb{C}$ whose
dilatation $\mu$ satisfies `SatisfiesUniformSingularTWB μ`, every closed set
$E \subseteq \rho(\mathbb{R})$, every $f \in L^1(\sigma_E) \cap L^\infty(\sigma_E)$, and every
off-curve point $z_0 \in (\rho^{-1}(E))^c$, the Cauchy–Pompeiu integrand
$z \mapsto \mu(z) \, \partial_z(\mathcal{C}^\mathrm{or}_E f \circ \rho)(z) / (z - z_0)$ is planar
Lebesgue integrable and
$$\mathcal{C}^\mathrm{or}_E f(\rho(z_0)) - \mathcal{C}_{\rho^{-1}(E)}(f \circ \rho)(z_0) =
  \mathcal{P}\!\left(z \mapsto
    \mu(z) \, \partial_z(\mathcal{C}^\mathrm{or}_E f \circ \rho)(z)\right)(z_0).$$ -/
theorem contourCauchyIntegral_comp_sub_offCurveCauchyIntegral_eq_planarCauchyPompeiu
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    {E : Set ℂ} (hE_closed : IsClosed E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    {f : ℂ → ℂ} (hf_int : Integrable f (curveArcLengthMeasure E))
    (hf_bdd : MemLp f ⊤ (curveArcLengthMeasure E))
    {z₀ : ℂ} (hz₀ : z₀ ∈ (ρ ⁻¹' E)ᶜ) :
    Integrable
      (fun z : ℂ ↦ μ z * planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z / (z - z₀))
      volume ∧
    contourCauchyIntegral ρ E f (ρ z₀) - offCurveCauchyIntegral (ρ ⁻¹' E) (f ∘ ρ) z₀ =
      planarCauchyPompeiu
        (fun z : ℂ ↦ μ z * planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z) z₀ := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  have hTWB_plain : SatisfiesUniformTWB μ :=
    hTWB.satisfiesUniformTWB hρ.isCompactBeltramiCoeff.aestronglyMeasurable
  have ⟨M_sing, hM_pos, hsing⟩ := hTWB
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hrad⟩ := exists_uniform_radial_biLipschitz hρ hTWB_plain
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨L, hL, _, hdiff_C, γ, hγ, hrange⟩ :=
    teichmullerWittichBelinskii_biLipschitz_chordArc_proof hρ hTWB_plain
  set Γ : Set ℂ := ρ '' (Complex.ofReal '' Set.univ)
  have hΓ_ad : IsAhlforsDavidOneRegularSet (2 * L ^ 2) Γ :=
    hrange ▸ isAhlforsDavidOneRegularSet_of_isChordArcCurveParam hγ
  let ρR : ℝ → ℂ := fun u ↦ ρ (u : ℂ)
  have hρR_hasDeriv : ∀ t : ℝ, HasDerivAt ρR (deriv (ρ : ℂ → ℂ) (t : ℂ)) t :=
    fun t ↦ (hdiff_C t).1.hasDerivAt.comp_ofReal
  have hρR_deriv_eq : ∀ t : ℝ, deriv ρR t = deriv (ρ : ℂ → ℂ) (t : ℂ) :=
    fun t ↦ (hρR_hasDeriv t).deriv
  have hρR_diff : ∀ t : ℝ, DifferentiableAt ℝ ρR t := fun t ↦ (hρR_hasDeriv t).differentiableAt
  have hρR_ne : ∀ t : ℝ, deriv ρR t ≠ 0 := fun t ↦ hρR_deriv_eq t ▸ (hdiff_C t).2
  have hρR_bounds : ∀ t : ℝ, c₁ ≤ ‖deriv ρR t‖ ∧ ‖deriv ρR t‖ ≤ c₂ :=
    norm_deriv_rho_ofReal_bounds hrad hρR_diff
  let s : Set ℝ := Complex.ofReal ⁻¹' (ρ ⁻¹' E)
  have hs_meas : MeasurableSet s :=
    ((hE_closed.preimage ρ.continuous).preimage Complex.continuous_ofReal).measurableSet
  have hpre_eq : ρ ⁻¹' E = Complex.ofReal '' s := by
    ext z; refine ⟨fun hz ↦ ?_, fun ⟨t, ht, htz⟩ ↦ htz ▸ ht⟩
    rcases hE_sub hz with ⟨_, ⟨t, -, rfl⟩, hρt⟩
    have hzt : z = (t : ℂ) := ρ.injective hρt.symm
    subst hzt
    exact ⟨t, hz, rfl⟩
  have hE_eq : E = ρ '' (Complex.ofReal '' s) := by
    rw [← hpre_eq, Set.image_preimage_eq E ρ.surjective]
  have hz₀_ne_t : ∀ t ∈ s, z₀ ≠ (t : ℂ) := fun t ht heq ↦ hz₀ (heq ▸ ht)
  let f_tan : ℂ → ℂ := fun ζ ↦ f ζ * unitCurveTangent ρ (ρ.symm ζ).re
  have htan_meas : Measurable (fun ζ : ℂ ↦ unitCurveTangent ρ (ρ.symm ζ).re) := by
    have hm1 : Measurable (fun t : ℝ ↦ deriv ρR t) := measurable_deriv ρR
    exact (hm1.div (Complex.continuous_ofReal.measurable.comp hm1.norm)).comp
      (Complex.continuous_re.measurable.comp ρ.symm.continuous.measurable)
  have hftan_int : Integrable f_tan (curveArcLengthMeasure E) :=
    hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul htan_meas.aestronglyMeasurable)
      (Eventually.of_forall fun ζ ↦ by
        dsimp only [f_tan]; rw [norm_mul, norm_unitCurveTangent (hρR_ne (ρ.symm ζ).re), mul_one])
  set M_f : ℝ := (eLpNormEssSup f (curveArcLengthMeasure E)).toReal
  have hMf_nn : 0 ≤ M_f := ENNReal.toReal_nonneg
  have hess_lt_top : eLpNormEssSup f (curveArcLengthMeasure E) < ⊤ := by
    have hlt := hf_bdd.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hf_bdd.aestronglyMeasurable] at hlt
  have hf_ae_le_s : ∀ᵐ t : ℝ ∂volume.restrict s, ‖f (ρ (t : ℂ))‖ ≤ M_f := by
    have hf_ae_E : ∀ᵐ ζ ∂curveArcLengthMeasure E, ‖f ζ‖ ≤ M_f := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup f (curveArcLengthMeasure E)] with ζ hζ
      have hto := ENNReal.toReal_mono hess_lt_top.ne hζ
      rwa [toReal_eNorm] at hto
    exact (ae_curveArcLengthMeasure_preimage_iff hs_meas hc₁ (fun t _ ↦ hρR_diff t)
      (fun t _ ↦ hρR_bounds t) (fun ζ ↦ ‖f ζ‖ ≤ M_f)).mp (hE_eq ▸ hf_ae_E)
  have hf_real_smul_int : IntegrableOn (fun t : ℝ ↦ ‖deriv ρR t‖ • f (ρ (t : ℂ))) s volume :=
    (integrable_curveArcLengthMeasure_iff_real hs_meas (fun t _ ↦ hρR_diff t)
      (fun t _ ↦ hρR_ne t) f).mp (hE_eq ▸ hf_int)
  have hf_s_int : IntegrableOn (fun t : ℝ ↦ f (ρ (t : ℂ))) s volume := by
    have hmeas_inv : Measurable (fun t : ℝ ↦ ‖deriv ρR t‖⁻¹) :=
      (continuous_norm.measurable.comp (measurable_deriv ρR)).inv
    have hsm : AEStronglyMeasurable (fun t : ℝ ↦ f (ρ (t : ℂ))) (volume.restrict s) := by
      have h1 : AEStronglyMeasurable
          (fun t : ℝ ↦ ‖deriv ρR t‖⁻¹ • (‖deriv ρR t‖ • f (ρ (t : ℂ))))
          (volume.restrict s) :=
        hmeas_inv.aestronglyMeasurable.smul hf_real_smul_int.aestronglyMeasurable
      exact h1.congr (Eventually.of_forall fun t ↦ by
        simp only [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hρR_ne t)), one_smul])
    refine (hf_real_smul_int.norm.const_mul c₁⁻¹).mono' hsm (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖f (ρ (t : ℂ))‖ = c₁⁻¹ * (c₁ * ‖f (ρ (t : ℂ))‖) := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * (‖deriv ρR t‖ * ‖f (ρ (t : ℂ))‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hρR_bounds t).1 (norm_nonneg _)) (inv_nonneg.mpr hc₁.le)
  obtain ⟨r_E, hr_E_pos, hball_E⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl (ρ z₀) hz₀
  obtain ⟨r_pre, hr_pre_pos, hball_pre⟩ :=
    Metric.isOpen_iff.mp (hE_closed.preimage ρ.continuous).isOpen_compl z₀ hz₀
  have hint_lhs1 : IntegrableOn
      (fun t : ℝ ↦ (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z₀)) s volume := by
    have hsm : AEStronglyMeasurable
        (fun t : ℝ ↦ (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z₀)) (volume.restrict s) :=
      ((hf_s_int.aestronglyMeasurable.mul (measurable_deriv ρR).aestronglyMeasurable).mul
        (((ρ.continuous.comp Complex.continuous_ofReal).sub continuous_const).measurable.inv
          |>.aestronglyMeasurable)).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    refine (hf_s_int.norm.const_mul (c₂ * r_E⁻¹)).mono' hsm ?_
    filter_upwards [ae_restrict_mem hs_meas] with t ht
    have hdist_ge : r_E ≤ ‖ρ (t : ℂ) - ρ z₀‖ := by
      by_contra hlt; push Not at hlt
      exact hball_E (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) ht
    rw [norm_div, norm_mul]
    calc ‖f (ρ (t : ℂ))‖ * ‖deriv ρR t‖ / ‖ρ (t : ℂ) - ρ z₀‖
        ≤ ‖f (ρ (t : ℂ))‖ * ‖deriv ρR t‖ / r_E :=
          div_le_div_of_nonneg_left (by positivity) hr_E_pos hdist_ge
      _ ≤ ‖f (ρ (t : ℂ))‖ * c₂ / r_E :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hρR_bounds t).2 (norm_nonneg _)) hr_E_pos.le
      _ = c₂ * r_E⁻¹ * ‖f (ρ (t : ℂ))‖ := by ring
  have hint_lhs2 : IntegrableOn (fun t : ℝ ↦ f (ρ (t : ℂ)) / ((t : ℂ) - z₀)) s volume := by
    have hsm : AEStronglyMeasurable (fun t : ℝ ↦ f (ρ (t : ℂ)) / ((t : ℂ) - z₀))
        (volume.restrict s) :=
      (hf_s_int.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.sub continuous_const).measurable.inv.aestronglyMeasurable))
        |>.congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    refine (hf_s_int.norm.const_mul r_pre⁻¹).mono' hsm ?_
    filter_upwards [ae_restrict_mem hs_meas] with t ht
    have hdist_ge : r_pre ≤ ‖(t : ℂ) - z₀‖ := by
      by_contra hlt; push Not at hlt
      exact hball_pre (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) ht
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hr_pre_pos hdist_ge).trans_eq
      (div_eq_inv_mul _ _)
  have hlhs_int_eq :
      contourCauchyIntegral ρ E f (ρ z₀) - offCurveCauchyIntegral (ρ ⁻¹' E) (f ∘ ρ) z₀ =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∫ t in s, (f (ρ (t : ℂ)) * deriv ρR t) *
            planarCauchyPompeiu
              (fun z : ℂ ↦ μ z * planarWirtingerDeriv ρ z / (ρ (t : ℂ) - ρ z) ^ 2) z₀ := by
    have hc1 : contourCauchyIntegral ρ E f (ρ z₀) =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∫ t in s, (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z₀) := by
      conv_lhs => rw [hE_eq]
      exact contourCauchyIntegral_eq_real_setIntegral hs_meas
        (fun t _ ↦ hρR_diff t) (fun t _ ↦ hρR_ne t) f (ρ z₀)
    have hc2 : offCurveCauchyIntegral (ρ ⁻¹' E) (f ∘ ρ) z₀ =
        (2 * Real.pi * Complex.I)⁻¹ * ∫ t in s, f (ρ (t : ℂ)) / ((t : ℂ) - z₀) := by
      rw [hpre_eq]
      exact offCurveCauchyIntegral_ofReal_eq_real_setIntegral hs_meas (f ∘ ρ) z₀
    rw [hc1, hc2, ← mul_sub, ← integral_sub hint_lhs1 hint_lhs2]
    congr 1
    refine setIntegral_congr_fun hs_meas fun t ht ↦ ?_
    have hpt := cauchy_kernel_pullback_sub_eq_planarCauchyPompeiu_of_singularTWB
      hρ hTWB t (hz₀_ne_t t ht)
    rw [← hρR_deriv_eq t] at hpt
    rw [← hpt]
    calc f (ρ (t : ℂ)) * deriv ρR t / (ρ (t : ℂ) - ρ z₀) - f (ρ (t : ℂ)) / ((t : ℂ) - z₀)
        = f (ρ (t : ℂ)) * deriv ρR t * (ρ (t : ℂ) - ρ z₀)⁻¹ -
            f (ρ (t : ℂ)) * (deriv ρR t * (deriv ρR t)⁻¹) * ((t : ℂ) - z₀)⁻¹ := by
          rw [mul_inv_cancel₀ (hρR_ne t), mul_one, div_eq_mul_inv, div_eq_mul_inv]
      _ = (f (ρ (t : ℂ)) * deriv ρR t) *
            ((ρ (t : ℂ) - ρ z₀)⁻¹ - (deriv ρR t * ((t : ℂ) - z₀))⁻¹) := by
          rw [mul_inv]; ring
  obtain ⟨_, _, _, _, hglobal_wt⟩ := exists_weighted_cauchyPompeiu_bound_of_singularTWB hk hc₂
  obtain ⟨hwt_z₀_int, -⟩ := hglobal_wt μ ρ hρ (fun u z ↦ (hrad u z).2) M_sing hM_pos hsing z₀
  let K_prod : ℝ → ℂ → ℂ := fun t z ↦
    ((f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z) ^ 2) *
      (μ z * planarWirtingerDeriv ρ z / (z - z₀))
  have hK_meas : AEStronglyMeasurable (Function.uncurry K_prod)
      ((volume.restrict s).prod volume) := by
    have hm_t := hf_s_int.aestronglyMeasurable.mul (measurable_deriv ρR).aestronglyMeasurable
    have hm_z : AEStronglyMeasurable (fun z : ℂ ↦ μ z * planarWirtingerDeriv ρ z / (z - z₀))
        volume :=
      ((hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul
        (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable).mul
        ((continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable)).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    have hm_den : Measurable (fun q : ℝ × ℂ ↦ ((ρ (q.1 : ℂ) - ρ q.2) ^ 2)⁻¹) :=
      ((((ρ.continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).sub
        (ρ.continuous.comp continuous_snd)).pow 2).measurable).inv
    exact (hm_z.comp_snd.mul (hm_den.aestronglyMeasurable.mul hm_t.comp_fst)).congr
      (Eventually.of_forall fun q ↦ by
        simp only [Function.uncurry, K_prod, Pi.mul_apply, div_eq_mul_inv]
        ring)
  have hK_prod_int : Integrable (Function.uncurry K_prod) ((volume.restrict s).prod volume) := by
    refine ⟨hK_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hK_meas.eNorm]
    set C_arc : ℝ := M_f * (512 * (2 * L ^ 2) / c₁)
    have hinner_le : ∀ᵐ z : ℂ ∂volume,
        (∫⁻ t : ℝ in s, ‖K_prod t z‖ₑ) ≤
          ENNReal.ofReal
            (C_arc * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|))) := by
      filter_upwards [ae_im_ne_zero] with z hz_im
      by_cases hz_eq : z = z₀
      · subst hz_eq
        have hzero : ∀ t : ℝ, ‖K_prod t z‖ₑ = 0 := fun t ↦ by simp [K_prod]
        simp [hzero]
      have hz_im_pos : 0 < |z.im| := abs_pos.mpr hz_im
      have hzz₀_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_eq)
      have hinf_ge : c₁ * |z.im| ≤ Metric.infDist (ρ z) Γ :=
        (infDist_qcRealCurve_bounds hc₁.le hrad z).1
      have hinf_pos : 0 < Metric.infDist (ρ z) Γ :=
        (mul_pos hc₁ hz_im_pos).trans_le hinf_ge
      obtain ⟨hker_Γ_int, hker_Γ_le⟩ := integral_inv_sq_curveArcLengthMeasure_le hΓ_ad hinf_pos
      have hμ_le : curveArcLengthMeasure E ≤ curveArcLengthMeasure Γ :=
        Measure.restrict_mono hE_sub le_rfl
      have hker_s_int : IntegrableOn
          (fun t : ℝ ↦ ‖deriv ρR t‖ * ‖ρ (t : ℂ) - ρ z‖⁻¹ ^ 2) s volume := by
        simpa only [smul_eq_mul] using
          (integrable_curveArcLengthMeasure_iff_real hs_meas (fun t _ ↦ hρR_diff t)
            (fun t _ ↦ hρR_ne t) (fun ζ : ℂ ↦ ‖ζ - ρ z‖⁻¹ ^ 2)).mp
            (hE_eq ▸ hker_Γ_int.mono_measure hμ_le)
      have hker_s_le : ∫ t in s, ‖deriv ρR t‖ * ‖ρ (t : ℂ) - ρ z‖⁻¹ ^ 2 ≤
          512 * (2 * L ^ 2) / (c₁ * |z.im|) := by
        have harea_eq := integral_curveArcLengthMeasure_eq_real_setIntegral hs_meas
          (fun t _ ↦ hρR_diff t) (fun t _ ↦ hρR_ne t) (fun ζ : ℂ ↦ ‖ζ - ρ z‖⁻¹ ^ 2)
        rw [← hE_eq] at harea_eq; simp only [smul_eq_mul] at harea_eq; rw [← harea_eq]
        exact (integral_mono_measure hμ_le (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hker_Γ_int).trans (hker_Γ_le.trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hinf_ge))
      set Az : ℝ := ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / ‖z - z₀‖
      have hpt_t : ∀ᵐ t : ℝ ∂volume.restrict s,
          ‖K_prod t z‖ₑ ≤
            ENNReal.ofReal (Az * M_f) *
              ENNReal.ofReal (‖deriv ρR t‖ * ‖ρ (t : ℂ) - ρ z‖⁻¹ ^ 2) := by
        filter_upwards [hf_ae_le_s] with t hft
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [K_prod, Az]
        rw [norm_mul, norm_div, norm_mul, norm_pow, norm_div, norm_mul]
        calc ‖f (ρ (t : ℂ))‖ * ‖deriv ρR t‖ / ‖ρ (t : ℂ) - ρ z‖ ^ 2 *
              (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / ‖z - z₀‖)
            = (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / ‖z - z₀‖) *
                ‖f (ρ (t : ℂ))‖ * (‖deriv ρR t‖ * ‖ρ (t : ℂ) - ρ z‖⁻¹ ^ 2) := by
              rw [div_eq_mul_inv (‖f (ρ (t : ℂ))‖ * ‖deriv ρR t‖), inv_pow]; ring
          _ ≤ (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / ‖z - z₀‖) *
                M_f * (‖deriv ρR t‖ * ‖ρ (t : ℂ) - ρ z‖⁻¹ ^ 2) := by gcongr
      calc (∫⁻ t : ℝ in s, ‖K_prod t z‖ₑ)
          ≤ ENNReal.ofReal (Az * M_f) *
              ∫⁻ t : ℝ in s, ENNReal.ofReal (‖deriv ρR t‖ * ‖ρ (t : ℂ) - ρ z‖⁻¹ ^ 2) :=
            (lintegral_mono_ae hpt_t).trans_eq
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        _ = ENNReal.ofReal (Az * M_f) *
              ENNReal.ofReal (∫ t in s, ‖deriv ρR t‖ * ‖ρ (t : ℂ) - ρ z‖⁻¹ ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal hker_s_int
              (Eventually.of_forall fun _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal (Az * M_f) * ENNReal.ofReal (512 * (2 * L ^ 2) / (c₁ * |z.im|)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hker_s_le) _
        _ = ENNReal.ofReal
              (C_arc * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            dsimp only [Az, C_arc]; field_simp [hc₁.ne', hz_im_pos.ne', hzz₀_pos.ne']
    have hdom_int := hwt_z₀_int.const_mul C_arc
    calc (∫⁻ z : ℂ, ∫⁻ t : ℝ in s, ‖K_prod t z‖ₑ)
        ≤ ENNReal.ofReal
            (∫ z : ℂ, C_arc * (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|))) :=
          (lintegral_mono_ae hinner_le).trans_eq
            (ofReal_integral_eq_lintegral_ofReal hdom_int
              (Eventually.of_forall fun _ ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hqc_diff_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z := by
    simpa only [Measure.restrict_univ] using hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hinner_id_ae : ∀ᵐ z : ℂ ∂volume,
      (∫ t in s, K_prod t z) =
        (2 * Real.pi * Complex.I) *
          (μ z * planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z / (z - z₀)) := by
    filter_upwards [ae_im_ne_zero, hqc_diff_ae] with z hz_im hdz
    have hρz_not_E : ρ z ∉ E := fun hmem ↦ by
      rcases hE_sub hmem with ⟨_, ⟨u, -, rfl⟩, hρ_eq⟩
      exact hz_im (by rw [ρ.injective hρ_eq.symm, Complex.ofReal_im])
    have hderiv_CF := hasDerivAt_offCurveCauchyIntegral_of_isClosed hE_closed hftan_int hρz_not_E
    change HasDerivAt (contourCauchyIntegral ρ E f) _ (ρ z) at hderiv_CF
    have hchain := planarWirtingerDeriv_comp_of_differentiableAt_left
      hderiv_CF.differentiableAt hdz
    rw [hderiv_CF.deriv] at hchain
    have harea_deriv :
        ∫ ζ, f_tan ζ / (ζ - ρ z) ^ 2 ∂curveArcLengthMeasure E =
          ∫ t in s, (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z) ^ 2 := by
      rw [hE_eq, integral_curveArcLengthMeasure_eq_real_setIntegral hs_meas
        (fun t _ ↦ hρR_diff t) (fun t _ ↦ hρR_ne t)]
      refine setIntegral_congr_fun hs_meas fun t _ ↦ ?_
      have hd_ne : (‖deriv ρR t‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.mpr (hρR_ne t))
      simp only [f_tan, unitCurveTangent_apply, Complex.real_smul, Homeomorph.symm_apply_apply,
        Complex.ofReal_re]
      change (‖deriv ρR t‖ : ℂ) *
          (f (ρ (t : ℂ)) * (deriv ρR t / (‖deriv ρR t‖ : ℂ)) / (ρ (t : ℂ) - ρ z) ^ 2) =
        (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z) ^ 2
      calc (‖deriv ρR t‖ : ℂ) *
            (f (ρ (t : ℂ)) * (deriv ρR t / (‖deriv ρR t‖ : ℂ)) / (ρ (t : ℂ) - ρ z) ^ 2)
          = f (ρ (t : ℂ)) *
              ((deriv ρR t * (‖deriv ρR t‖ : ℂ)) / (‖deriv ρR t‖ : ℂ)) /
              (ρ (t : ℂ) - ρ z) ^ 2 := by ring
        _ = (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z) ^ 2 := by
            rw [mul_div_cancel_right₀ _ hd_ne]
    rw [harea_deriv] at hchain
    calc (∫ t in s, K_prod t z)
        = (∫ t in s, (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z) ^ 2) *
            (μ z * planarWirtingerDeriv ρ z / (z - z₀)) := by
          dsimp only [K_prod]; rw [← integral_mul_const]
      _ = (2 * Real.pi * Complex.I) *
            (((2 * Real.pi * Complex.I)⁻¹ *
              ∫ t in s, (f (ρ (t : ℂ)) * deriv ρR t) / (ρ (t : ℂ) - ρ z) ^ 2) *
              planarWirtingerDeriv ρ z) * (μ z / (z - z₀)) := by
          rw [mul_div_assoc (μ z)]; field_simp [h2pi_ne]
      _ = (2 * Real.pi * Complex.I) *
            planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z * (μ z / (z - z₀)) := by
          rw [← hchain]
      _ = (2 * Real.pi * Complex.I) *
            (μ z * planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z / (z - z₀)) := by
          ring
  have hrhs_int : Integrable
      (fun z : ℂ ↦ μ z * planarWirtingerDeriv (contourCauchyIntegral ρ E f ∘ ρ) z / (z - z₀))
      volume :=
    (hK_prod_int.integral_prod_right.const_mul (2 * Real.pi * Complex.I)⁻¹).congr
      (hinner_id_ae.mono fun z hz ↦ by
        simp only [Function.uncurry]; rw [hz, inv_mul_cancel_left₀ h2pi_ne])
  refine ⟨hrhs_int, ?_⟩
  have hfubini := integral_integral_swap hK_prod_int
  change (∫ t in s, ∫ z : ℂ, K_prod t z) = ∫ z : ℂ, ∫ t in s, K_prod t z at hfubini
  rw [hlhs_int_eq]
  have hlhs_expand :
      ∫ t in s, (f (ρ (t : ℂ)) * deriv ρR t) *
          planarCauchyPompeiu
            (fun z : ℂ ↦ μ z * planarWirtingerDeriv ρ z / (ρ (t : ℂ) - ρ z) ^ 2) z₀ =
        -(Real.pi : ℂ)⁻¹ * ∫ t in s, ∫ z : ℂ, K_prod t z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hs_meas fun t _ ↦ ?_
    dsimp only [planarCauchyPompeiu_apply, K_prod]
    have hpull :
        (f (ρ (t : ℂ)) * deriv ρR t) *
          (-(Real.pi : ℂ)⁻¹ *
            ∫ z : ℂ, (μ z * planarWirtingerDeriv ρ z / (ρ (t : ℂ) - ρ z) ^ 2) / (z - z₀)) =
          -(Real.pi : ℂ)⁻¹ *
            ((f (ρ (t : ℂ)) * deriv ρR t) *
              ∫ z : ℂ, (μ z * planarWirtingerDeriv ρ z / (ρ (t : ℂ) - ρ z) ^ 2) / (z - z₀)) := by
      ring
    rw [hpull, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hlhs_expand, hfubini, integral_congr_ae hinner_id_ae, integral_const_mul,
    planarCauchyPompeiu_apply]
  field_simp [h2pi_ne, (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]

end IntegratedSemmesIdentity

end Complex

end
