module

public import PaperLib.Analysis.NonlinearKineticDecoupling.TransportGronwall

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# DiPerna–Lions $L^p$ and $L^\infty$ Stability

This module completes the proof of the DiPerna–Lions renormalized stability theorem by combining:

1. **Pass 2 (logarithmic cutoff)** $\eta_R(x) = \varphi(\log(2 + \|x\|^2) / R)$: using the Pass-1
   uniform global $L^1$ bound from `TransportGronwall` to send the $M$-error to $0$ as
   $R \to \infty$, yielding the sharp unweighted Grönwall estimate
   $\int_E v(t, x)\, d\mu(x) \le (\int_E v_0(x)\, d\mu(x)) \exp(\int_0^t D(s)\, ds)$.
2. **$C^1$ renormalizations** $|r|^p$ ($1 < p < \infty$), $\sqrt{r^2 + \delta^2} - \delta$
   ($p = 1$, followed by Fatou as $\delta \to 0^+$), and
   $\mathrm{negSq}(L - r) + \mathrm{negSq}(L + r)$ ($p = \infty$, via Pass-1 vanishing).

## Main declarations

- `MeasureTheory.diPernaLions_renormalized_stability_proof`: combined renormalization, $L^p$
  Grönwall stability ($1 \le p < \infty$), and $L^\infty$ contraction stability.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology Gradient InnerProductSpace RealInnerProductSpace
open scoped Distributions ContDiff

namespace MeasureTheory

section Pass2LogCutoff

section LogCutoffBasic

variable {E : Type*} [NormedAddCommGroup E]

private def logBumpBase : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def logCutoff (R : ℝ) (x : E) : ℝ := logBumpBase (Real.log (2 + ‖x‖ ^ 2) / R)

private lemma logCutoff_nonneg (R : ℝ) (x : E) : 0 ≤ logCutoff R x := logBumpBase.nonneg

private lemma logCutoff_le_one (R : ℝ) (x : E) : logCutoff R x ≤ 1 := logBumpBase.le_one

private lemma logCutoff_eq_one_of_le {R : ℝ} (hR : 0 < R) {x : E}
    (h : Real.log (2 + ‖x‖ ^ 2) / R ≤ 1) : logCutoff R x = 1 :=
  logBumpBase.one_of_mem_closedBall (by
    have hlog_nn : 0 ≤ Real.log (2 + ‖x‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
    change dist (Real.log (2 + ‖x‖ ^ 2) / R) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hR.le)]
    exact h)

end LogCutoffBasic

section LogCutoffGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_logCutoff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (logCutoff R (E := E)) := by
  unfold logCutoff
  exact (logBumpBase.contDiff (n := (⊤ : ℕ∞))).comp
    (((contDiff_const.add (contDiff_norm_sq ℝ)).log
      fun x ↦ (by positivity : (0 : ℝ) < 2 + ‖x‖ ^ 2).ne').div_const R)

private lemma hasCompactSupport_logCutoff [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (logCutoff R (E := E)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (Real.sqrt (Real.exp (2 * R)))) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hsq : Real.exp (2 * R) < ‖x‖ ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.exp (2 * R))]) hgt
    rwa [Real.sq_sqrt (Real.exp_pos _).le] at h1
  have hlog : 2 * R < Real.log (2 + ‖x‖ ^ 2) := by
    rw [← Real.log_exp (2 * R)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hdist : logBumpBase.rOut ≤ dist (Real.log (2 + ‖x‖ ^ 2) / R) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])) hR.le)]
    change 2 ≤ Real.log (2 + ‖x‖ ^ 2) / R
    rw [le_div_iff₀ hR]; linarith
  exact hx (logBumpBase.zero_of_le_dist hdist)

private lemma gradient_logCutoff [CompleteSpace E] (R : ℝ) (x : E) :
    ∇ (logCutoff R) x =
      (deriv logBumpBase (Real.log (2 + ‖x‖ ^ 2) / R) * (2 / (R * (2 + ‖x‖ ^ 2)))) • x := by
  have hpos : 0 < 2 + ‖x‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : E ↦ 2 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 2 using 1
    ext v; simp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log s / R) ((2 + ‖x‖ ^ 2)⁻¹ / R) (2 + ‖x‖ ^ 2) :=
    (Real.hasDerivAt_log hpos.ne').div_const R
  have h3 : HasDerivAt logBumpBase (deriv logBumpBase (Real.log (2 + ‖x‖ ^ 2) / R))
      (Real.log (2 + ‖x‖ ^ 2) / R) :=
    ((logBumpBase.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (logCutoff R)
      ((deriv logBumpBase (Real.log (2 + ‖x‖ ^ 2) / R) * ((2 + ‖x‖ ^ 2)⁻¹ / R)) •
        ((2 : ℝ) • innerSL ℝ x)) x := by
    change HasFDerivAt ((⇑logBumpBase ∘ fun s ↦ Real.log s / R) ∘ fun y : E ↦ 2 + ‖y‖ ^ 2) _ x
    exact (h3.comp (2 + ‖x‖ ^ 2) h2).comp_hasFDerivAt x h1
  have hdual : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ x) = x :=
    (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl
  rw [gradient, hcomp.fderiv, map_smul, map_smul, hdual, smul_smul]
  congr 1; field_simp

private lemma one_add_norm_mul_norm_gradient_logCutoff_le [CompleteSpace E] {Cφ : ℝ}
    (hCφ : ∀ r : ℝ, ‖deriv logBumpBase r‖ ≤ Cφ) {R : ℝ} (hR : 0 < R) (x : E) :
    (1 + ‖x‖) * ‖∇ (logCutoff R) x‖ ≤ 3 * max Cφ 0 / R := by
  rw [gradient_logCutoff R x, norm_smul, Real.norm_eq_abs, abs_mul]
  have hpos : 0 < 2 + ‖x‖ ^ 2 := by positivity
  have h2pos : 0 < 2 / (R * (2 + ‖x‖ ^ 2)) := by positivity
  rw [abs_of_pos h2pos]
  have hquad : 2 * (1 + ‖x‖) * ‖x‖ ≤ 3 * (2 + ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hfrac : (1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖ ≤ 3 / R := by
    have hrew : (1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖ =
        (2 * (1 + ‖x‖) * ‖x‖) / (R * (2 + ‖x‖ ^ 2)) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) hR]
    nlinarith
  have hd : |deriv logBumpBase (Real.log (2 + ‖x‖ ^ 2) / R)| ≤ max Cφ 0 :=
    (hCφ _).trans (le_max_left _ _)
  calc (1 + ‖x‖) * (|deriv logBumpBase (Real.log (2 + ‖x‖ ^ 2) / R)| *
          (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖)
      = |deriv logBumpBase (Real.log (2 + ‖x‖ ^ 2) / R)| *
          ((1 + ‖x‖) * (2 / (R * (2 + ‖x‖ ^ 2))) * ‖x‖) := by ring
    _ ≤ max Cφ 0 * (3 / R) :=
        mul_le_mul hd hfrac (by positivity) (le_max_right _ _)
    _ = 3 * max Cφ 0 / R := by ring

end LogCutoffGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma nonneg_weak_unweighted_gronwall {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (hT : 0 < T) {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E} {M D : ℝ → ℝ}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hM_int : IntegrableOn M (Ioo 0 T) volume)
    (hb_growth : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖))
    (hD_int : IntegrableOn D (Ioo 0 T) volume)
    (hdiv_bound : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ,
      |TauCeti.traceCLM ℝ E (Db p)| ≤ D p.1)
    {v₀ : E → ℝ} {v : ℝ × E → ℝ}
    (hv₀ : MemLp v₀ ∞ μ) (hv₀_int : Integrable v₀ μ)
    (hv : MemLp v ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hv₀_nn : ∀ᵐ x ∂μ, 0 ≤ v₀ x)
    (hv_nn : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, 0 ≤ v p)
    (hweak : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, v₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x ↦ v (t, x)) μ ∧
        ∫ x, v (t, x) ∂μ ≤ (∫ x, v₀ x ∂μ) * Real.exp (∫ s in Ioo 0 t, D s) := by
  have hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ) :=
    fun K hK ↦ integrableOn_drift_of_growth_bound hb_meas hM_int hb_growth hK
  have hM_nn := ae_nonneg_of_growth_bound hb_growth
  have hD_nn := ae_nonneg_of_div_bound hdiv_bound
  obtain ⟨C_glob, hC_nn, hglob⟩ := nonneg_weak_global_L1_bound hT hb_meas hDb_meas hDb_int hM_int
    hb_growth hD_int hdiv_bound hv₀ hv₀_int hv hv₀_nn hv_nn hweak
  obtain ⟨Cφ, hCφ⟩ := (logBumpBase.hasCompactSupport.deriv).exists_bound_of_continuous
    ((logBumpBase.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))
  set η : ℕ → E → ℝ := fun n x ↦ logCutoff ((n : ℝ) + 1) x
  have hη_lim : ∀ x : E, Tendsto (fun n : ℕ ↦ η n x) atTop (𝓝 1) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.log (2 + ‖x‖ ^ 2)))] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : Real.log (2 + ‖x‖ ^ 2) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      have hc : Real.log (2 + ‖x‖ ^ 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      linarith
    exact (logCutoff_eq_one_of_le hpos hle).symm
  have hid_all : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ,
      ∫ x, v (t, x) * η n x ∂μ =
        ∫ x, v₀ x * η n x ∂μ +
          ∫ s in Ioo 0 t,
            (∫ x, v (s, x) * (⟪b (s, x), ∇ (η n) x⟫_ℝ +
              LinearMap.trace ℝ E (Db (s, x)) * η n x) ∂μ) :=
    ae_all_iff.mpr fun n ↦ weak_transport_time_slice_identity hT hb_int hDb_int hv hweak
      (contDiff_logCutoff _) (hasCompactSupport_logCutoff (by positivity))
  have hfield_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x ∂μ, ‖b (t, x)‖ ≤ M t * (1 + ‖x‖)) ∧
        (∀ᵐ x ∂μ, |LinearMap.trace ℝ E (Db (t, x))| ≤ D t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hb_growth,
      Measure.ae_ae_of_ae_prod hdiv_bound] with t htb htd
    exact ⟨htb, htd.mono fun x hx ↦ by simpa [TauCeti.traceCLM_apply] using hx⟩
  set y : ℝ → ℝ := fun t ↦ ∫ x, v (t, x) ∂μ
  have hy_lim_sl : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Tendsto (fun n : ℕ ↦ ∫ x, v (s, x) * η n x ∂μ) atTop (𝓝 (y s)) := by
    filter_upwards [hglob] with s ⟨hs_int, _⟩
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖v (s, x)‖)
      (fun n ↦ hs_int.aestronglyMeasurable.mul
        (contDiff_logCutoff _).continuous.aestronglyMeasurable)
      hs_int.norm (fun n ↦ ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (logCutoff_nonneg _ x)]
        exact mul_le_of_le_one_right (norm_nonneg _) (logCutoff_le_one _ x))
      (ae_of_all _ fun x ↦ by simpa using (hη_lim x).const_mul (v (s, x)))
  have hy_meas : AEStronglyMeasurable y (volume.restrict (Ioo 0 T)) := by
    have hvn : ∀ n : ℕ, AEStronglyMeasurable (fun s ↦ ∫ x, v (s, x) * η n x ∂μ)
        (volume.restrict (Ioo 0 T)) := fun n ↦ by
      set Kn := tsupport (η n)
      have hK_eq : ∀ s, (∫ x, v (s, x) * η n x ∂μ) = ∫ x in Kn, v (s, x) * η n x ∂μ :=
        fun s ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).symm
      simp_rw [hK_eq]
      exact (((hv.aestronglyMeasurable.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).mul
        ((contDiff_logCutoff _).continuous.comp
          continuous_snd).aestronglyMeasurable)).integral_prod_right'
    exact aestronglyMeasurable_of_tendsto_ae atTop hvn hy_lim_sl
  have hy_bdd : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖y t‖ ≤ B := by
    refine ⟨C_glob, ?_⟩
    filter_upwards [hglob, Measure.ae_ae_of_ae_prod hv_nn] with s ⟨_, hs_le⟩ hsnn
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae hsnn)]
    exact hs_le
  have hDy_int : IntegrableOn (fun s ↦ D s * y s) (Ioo 0 T) volume := by
    refine (hD_int.norm.const_mul C_glob).mono' (hD_int.aestronglyMeasurable.mul hy_meas) ?_
    filter_upwards [hglob, Measure.ae_ae_of_ae_prod hv_nn] with s ⟨_, hs_le⟩ hsnn
    rw [norm_mul, Real.norm_of_nonneg (integral_nonneg_of_ae hsnn), mul_comm C_glob]
    exact mul_le_mul_of_nonneg_left hs_le (norm_nonneg _)
  have hgron : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      y t ≤ (∫ x, v₀ x ∂μ) + ∫ s in Ioo 0 t, D s * y s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hid_all, hy_lim_sl] with t ht htid hlhs_lim
    have hstep : ∀ n : ℕ, ∫ x, v (t, x) * η n x ∂μ ≤
        (∫ x, v₀ x ∂μ) + (3 * max Cφ 0 * C_glob * ∫ s in Ioo 0 t, M s) / ((n : ℝ) + 1) +
          ∫ s in Ioo 0 t, D s * y s := fun n ↦ by
      rw [htid n]
      have h0_le : ∫ x, v₀ x * η n x ∂μ ≤ ∫ x, v₀ x ∂μ := by
        have hi0 : Integrable (fun x ↦ v₀ x * η n x) μ := by
          refine hv₀_int.norm.mono'
            (hv₀.aestronglyMeasurable.mul
              (contDiff_logCutoff _).continuous.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (logCutoff_nonneg _ x)]
              exact mul_le_of_le_one_right (norm_nonneg _) (logCutoff_le_one _ x))
        exact integral_mono_ae hi0 hv₀_int
          (hv₀_nn.mono fun x hx ↦ mul_le_of_le_one_right hx (logCutoff_le_one _ x))
      have hs_bound : ∫ s in Ioo 0 t, (∫ x, v (s, x) * (⟪b (s, x), ∇ (η n) x⟫_ℝ +
            LinearMap.trace ℝ E (Db (s, x)) * η n x) ∂μ) ≤
          (3 * max Cφ 0 * C_glob * ∫ s in Ioo 0 t, M s) / ((n : ℝ) + 1) +
            ∫ s in Ioo 0 t, D s * y s := by
        have hM_t : IntegrableOn M (Ioo 0 t) volume :=
          hM_int.mono_set (Ioo_subset_Ioo_right ht.2.le)
        have hDy_t : IntegrableOn (fun s ↦ D s * y s) (Ioo 0 t) volume :=
          hDy_int.mono_set (Ioo_subset_Ioo_right ht.2.le)
        have hrhs_eq : (3 * max Cφ 0 * C_glob * ∫ s in Ioo 0 t, M s) / ((n : ℝ) + 1) +
            ∫ s in Ioo 0 t, D s * y s =
            ∫ s in Ioo 0 t, (3 * max Cφ 0 / ((n : ℝ) + 1) * C_glob * M s + D s * y s) := by
          rw [integral_add (hM_t.const_mul _) hDy_t, integral_const_mul]; ring
        rw [hrhs_eq]
        by_cases hi_s : IntegrableOn (fun s ↦ ∫ x, v (s, x) * (⟪b (s, x), ∇ (η n) x⟫_ℝ +
            LinearMap.trace ℝ E (Db (s, x)) * η n x) ∂μ) (Ioo 0 t) volume
        · refine integral_mono_ae hi_s ((hM_t.const_mul _).add hDy_t) ?_
          refine ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) ?_
          filter_upwards [hglob, hfield_slice, Measure.ae_ae_of_ae_prod hv_nn, hM_nn, hD_nn] with s
            ⟨hs_int, hs_le⟩ ⟨hsb, hsd⟩ hsnn hsM hsD
          have hRpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h_xle : ∫ x, v (s, x) * (⟪b (s, x), ∇ (η n) x⟫_ℝ +
                LinearMap.trace ℝ E (Db (s, x)) * η n x) ∂μ ≤
              (3 * max Cφ 0 / ((n : ℝ) + 1) * M s + D s) * y s := by
            rw [← integral_const_mul]
            by_cases hi_x : Integrable (fun x ↦ v (s, x) * (⟪b (s, x), ∇ (η n) x⟫_ℝ +
                LinearMap.trace ℝ E (Db (s, x)) * η n x)) μ
            · refine integral_mono_ae hi_x (hs_int.const_mul _) ?_
              filter_upwards [hsnn, hsb, hsd] with x hxnn hxb hxd
              have ha : ⟪b (s, x), ∇ (η n) x⟫_ℝ ≤ 3 * max Cφ 0 / ((n : ℝ) + 1) * M s := by
                calc ⟪b (s, x), ∇ (η n) x⟫_ℝ
                    ≤ ‖⟪b (s, x), ∇ (η n) x⟫_ℝ‖ := le_abs_self _
                  _ ≤ ‖b (s, x)‖ * ‖∇ (η n) x‖ := norm_inner_le_norm _ _
                  _ ≤ (M s * (1 + ‖x‖)) * ‖∇ (η n) x‖ :=
                      mul_le_mul_of_nonneg_right hxb (norm_nonneg _)
                  _ = M s * ((1 + ‖x‖) * ‖∇ (η n) x‖) := by ring
                  _ ≤ M s * (3 * max Cφ 0 / ((n : ℝ) + 1)) :=
                      mul_le_mul_of_nonneg_left
                        (one_add_norm_mul_norm_gradient_logCutoff_le hCφ hRpos x) hsM
                  _ = 3 * max Cφ 0 / ((n : ℝ) + 1) * M s := mul_comm _ _
              have hb' : LinearMap.trace ℝ E (Db (s, x)) * η n x ≤ D s :=
                (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hxd)
                  (logCutoff_nonneg _ x)).trans
                  (mul_le_of_le_one_right hsD (logCutoff_le_one _ x))
              calc v (s, x) * (⟪b (s, x), ∇ (η n) x⟫_ℝ +
                      LinearMap.trace ℝ E (Db (s, x)) * η n x)
                  ≤ v (s, x) * (3 * max Cφ 0 / ((n : ℝ) + 1) * M s + D s) :=
                    mul_le_mul_of_nonneg_left (add_le_add ha hb') hxnn
                _ = (3 * max Cφ 0 / ((n : ℝ) + 1) * M s + D s) * v (s, x) := mul_comm _ _
            · rw [integral_undef hi_x]
              exact integral_nonneg_of_ae (hsnn.mono fun x hx ↦ mul_nonneg (by positivity) hx)
          calc ∫ x, v (s, x) * (⟪b (s, x), ∇ (η n) x⟫_ℝ +
                  LinearMap.trace ℝ E (Db (s, x)) * η n x) ∂μ
              ≤ 3 * max Cφ 0 / ((n : ℝ) + 1) * M s * y s + D s * y s := by linarith
            _ ≤ 3 * max Cφ 0 / ((n : ℝ) + 1) * C_glob * M s + D s * y s := by
                have h1 : 0 ≤ 3 * max Cφ 0 / ((n : ℝ) + 1) * M s := by positivity
                nlinarith
        · rw [integral_undef hi_s]
          refine setIntegral_nonneg_of_ae_restrict ?_
          refine ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) ?_
          filter_upwards [hM_nn, hD_nn, Measure.ae_ae_of_ae_prod hv_nn] with s hsM hsD hsnn
          have hynn : 0 ≤ y s := integral_nonneg_of_ae hsnn
          positivity
      linarith
    have hrhs_lim : Tendsto (fun n : ℕ ↦ (∫ x, v₀ x ∂μ) +
          (3 * max Cφ 0 * C_glob * ∫ s in Ioo 0 t, M s) / ((n : ℝ) + 1) +
          ∫ s in Ioo 0 t, D s * y s)
        atTop (𝓝 ((∫ x, v₀ x ∂μ) + ∫ s in Ioo 0 t, D s * y s)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (3 * max Cφ 0 * C_glob * ∫ s in Ioo 0 t, M s) /
          ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds.add hdiv).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep)
  filter_upwards [hglob, ae_le_mul_exp_of_integral_gronwall hT hy_meas hy_bdd
    hD_int hD_nn hgron] with t ⟨ht_int, _⟩ ht_le
  exact ⟨ht_int, ht_le⟩

end Pass2LogCutoff

section RenormalizedStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma contDiff_one_abs_rpow {q : ℝ} (hq : 1 < q) :
    ContDiff ℝ 1 (fun r : ℝ ↦ |r| ^ q) := by
  set d : ℝ → ℝ := fun r ↦ if 0 ≤ r then q * r ^ (q - 1) else -(q * (-r) ^ (q - 1))
  have hderiv : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ |s| ^ q) (d r) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) (q * (-r) ^ (q - 1) * (-1)) r :=
        (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hr).ne')).comp r (hasDerivAt_neg r)
      have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 r] fun s ↦ (-s) ^ q :=
        Eventually.mono (Iio_mem_nhds hr) fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
      simpa [d, not_le.mpr hr] using h1.congr_of_eventuallyEq hev
    · have h0 : d 0 = 0 := by simp [d, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
      rw [h0, hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [abs_zero, Real.zero_rpow (by linarith : q ≠ 0), zero_add, sub_zero, smul_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      have ht : Tendsto (fun h : ℝ ↦ |h| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using
          (continuous_abs.tendsto (0 : ℝ)).rpow_const (Or.inr (by linarith : 0 ≤ q - 1))
      filter_upwards [ht.eventually (Iio_mem_nhds hc)] with h hh
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs]
      have hsplit : |h| ^ q = |h| ^ (q - 1) * |h| := by
        by_cases hh0 : h = 0
        · subst hh0; simp [Real.zero_rpow (by linarith : q ≠ 0)]
        · rw [← Real.rpow_add_one (abs_pos.mpr hh0).ne', sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    · have h1 : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * r ^ (q - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 r] fun s ↦ s ^ q :=
        Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
      simpa [d, hr.le] using h1.congr_of_eventuallyEq hev
  refine contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hderiv r).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ |s| ^ q) = d from funext fun r ↦ (hderiv r).deriv]
  refine Continuous.if_le
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))
    (continuous_const.mul (continuous_neg.rpow_const fun _ ↦ Or.inr (by linarith))).neg
    continuous_const continuous_id
    fun r hr ↦ ?_
  rw [← hr]; simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]

private lemma contDiff_one_smoothAbs {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ Real.sqrt (r ^ 2 + δ ^ 2) - δ) :=
  (((contDiff_id.pow 2).add contDiff_const).sqrt
    fun r ↦ (by positivity : (0 : ℝ) < r ^ 2 + δ ^ 2).ne').sub contDiff_const

private def negSq (r : ℝ) : ℝ := if r ≤ 0 then r ^ 2 else 0

private lemma contDiff_one_negSq : ContDiff ℝ 1 negSq := by
  have hderiv : ∀ r : ℝ, HasDerivAt negSq (if r ≤ 0 then 2 * r else 0) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simpa [hr.le] using (hasDerivAt_pow 2 r).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hr) fun s hs ↦ by simp [negSq, hs.le])
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [negSq, le_refl, ↓reduceIte, zero_pow two_ne_zero, zero_add, sub_zero,
        mul_zero, smul_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
        Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hc) fun h hh ↦ ?_
      rw [Real.dist_eq, sub_zero] at hh; split_ifs
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
        exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
      · rw [norm_zero, Real.norm_eq_abs]; exact mul_nonneg hc.le (abs_nonneg h)
    · simpa [not_le.mpr hr] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦ by simp [negSq, not_le.mpr hs])
  refine contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hderiv r).differentiableAt, ?_⟩
  rw [show deriv negSq = fun r ↦ if r ≤ 0 then 2 * r else 0 from
    funext fun r ↦ (hderiv r).deriv]
  exact Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    fun _ hr ↦ by simp [hr]

private lemma weak_sub {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
    (hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    {u₀₁ u₀₂ : E → ℝ} {u₁ u₂ : ℝ × E → ℝ}
    (hu₀₁ : MemLp u₀₁ ∞ μ) (hu₁ : MemLp u₁ ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak₁ : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, u₁ p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, u₀₁ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    (hu₀₂ : MemLp u₀₂ ∞ μ) (hu₂ : MemLp u₂ ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak₂ : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, u₂ p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, u₀₂ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    (φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    (∫ p in Ioo 0 T ×ˢ univ, (u₁ p - u₂ p) * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
        ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
        LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
      ∫ x, (u₀₁ x - u₀₂ x) * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0 := by
  have hi1 := integrableOn_transport_integrand hb_int hDb_int hu₁ φ
  have hi2 := integrableOn_transport_integrand hb_int hDb_int hu₂ φ
  have hj1 := integrable_init_mul_testFunction hu₀₁ φ
  have hj2 := integrable_init_mul_testFunction hu₀₂ φ
  have hA : ∫ p in Ioo 0 T ×ˢ univ, (u₁ p - u₂ p) *
        (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
      (∫ p in Ioo 0 T ×ˢ univ, u₁ p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) -
      ∫ p in Ioo 0 T ×ˢ univ, u₂ p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p _ ↦ by ring
  have hB : ∫ x, (u₀₁ x - u₀₂ x) * (φ : ℝ × E → ℝ) (0, x) ∂μ =
      (∫ x, u₀₁ x * (φ : ℝ × E → ℝ) (0, x) ∂μ) -
      ∫ x, u₀₂ x * (φ : ℝ × E → ℝ) (0, x) ∂μ := by
    rw [← integral_sub hj1 hj2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hA, hB]; linarith [hweak₁ φ, hweak₂ φ]

/-- **DiPerna–Lions Renormalized Stability Theorem**: every bounded weak transport solution
driven by a DiPerna–Lions velocity field is renormalized, and any two bounded weak solutions
satisfy sharp $L^p$ Grönwall stability ($1 \le p < \infty$) and $L^\infty$ contraction. -/
theorem diPernaLions_renormalized_stability_proof {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (hT : 0 < T)
    {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E} {M D : ℝ → ℝ}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hM_int : IntegrableOn M (Ioo 0 T) volume)
    (hb_growth : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖))
    (hD_int : IntegrableOn D (Ioo 0 T) volume)
    (hdiv_bound : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ,
      |TauCeti.traceCLM ℝ E (Db p)| ≤ D p.1)
    {u₀₁ u₀₂ : E → ℝ} {u₁ u₂ : ℝ × E → ℝ}
    (hu₀₁ : MemLp u₀₁ ∞ μ) (hu₁ : MemLp u₁ ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak₁ : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, u₁ p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, u₀₁ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    (hu₀₂ : MemLp u₀₂ ∞ μ) (hu₂ : MemLp u₂ ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak₂ : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, u₂ p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, u₀₂ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0) :
    (∀ β : ℝ → ℝ, ContDiff ℝ 1 β →
      MemLp (β ∘ u₀₁) ∞ μ ∧ MemLp (β ∘ u₁) ∞ ((volume.restrict (Ioo 0 T)).prod μ) ∧
        ∀ ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
          IntegrableOn (fun p : ℝ × E ↦ (β ∘ u₁) p *
              (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
                ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
                LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p))
            (Ioo 0 T ×ˢ univ) (volume.prod μ) ∧
          Integrable (fun x : E ↦ (β ∘ u₀₁) x * (ψ : ℝ × E → ℝ) (0, x)) μ ∧
          (∫ p in Ioo 0 T ×ˢ univ, (β ∘ u₁) p *
              (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
                ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
                LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
            ∫ x, (β ∘ u₀₁) x * (ψ : ℝ × E → ℝ) (0, x) ∂μ = 0) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ (∞ : ℝ≥0∞) →
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          eLpNorm (fun x ↦ u₁ (t, x) - u₂ (t, x)) p μ ≤
            ENNReal.ofReal (Real.exp ((∫ s in Ioo 0 t, D s) / p.toReal)) *
              eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) p μ) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        eLpNorm (fun x ↦ u₁ (t, x) - u₂ (t, x)) ∞ μ ≤
          eLpNorm (fun x ↦ u₀₁ x - u₀₂ x) ∞ μ) := by
  have hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ) :=
    fun K hK ↦ integrableOn_drift_of_growth_bound hb_meas hM_int hb_growth hK
  set w₀ : E → ℝ := fun x ↦ u₀₁ x - u₀₂ x
  set w : ℝ × E → ℝ := fun p ↦ u₁ p - u₂ p
  have hw₀ : MemLp w₀ ∞ μ := hu₀₁.sub hu₀₂
  have hw : MemLp w ∞ ((volume.restrict (Ioo 0 T)).prod μ) := hu₁.sub hu₂
  have hweak_w : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, w p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, w₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0 :=
    fun φ ↦ weak_sub hb_int hDb_int hu₀₁ hu₁ hweak₁ hu₀₂ hu₂ hweak₂ φ
  have hw_slice_m : ∀ᵐ t ∂volume.restrict (Ioo 0 T), AEStronglyMeasurable (fun x ↦ w (t, x)) μ :=
    (Measure.ae_ae_of_ae_prod hw.aestronglyMeasurable.ae_eq_mk).mono fun t ht ↦
      ⟨fun x ↦ hw.aestronglyMeasurable.mk w (t, x),
        hw.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht⟩
  refine ⟨fun β hβ ↦ transport_isRenormalized_of_isWeak hT hb_meas hDb_meas hDb_weak hb_int
    hDb_int hu₀₁ hu₁ hweak₁ β hβ, ?_, ?_⟩
  -- Part 2: L^p stability for 1 ≤ p < ∞
  · intro p hp1 hp_top
    by_cases hfin : eLpNorm w₀ p μ = (∞ : ℝ≥0∞)
    · filter_upwards with t
      rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      exact le_top
    have hp_ne0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
    have hq_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    rcases eq_or_lt_of_le hq_ge1 with hq1 | hq_gt1
    · -- Case p = 1: smooth approximation β_m(r) = √(r² + δ_m²) - δ_m and Fatou
      have hp_eq1 : p = 1 :=
        (ENNReal.ofReal_toReal hp_top).symm.trans (by rw [← hq1, ENNReal.ofReal_one])
      subst hp_eq1
      have hw₀_int : Integrable w₀ μ := by
        refine ⟨hw₀.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm hw₀.aestronglyMeasurable]
        exact lt_top_iff_ne_top.mpr hfin
      set δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
      have hδ_pos : ∀ m, 0 < δ m := fun m ↦ inv_pos.mpr (by positivity)
      have hδ_lim : Tendsto δ atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      set β : ℕ → ℝ → ℝ := fun m r ↦ Real.sqrt (r ^ 2 + (δ m) ^ 2) - δ m
      have hβ_nn : ∀ m r, 0 ≤ β m r := fun m r ↦ by
        dsimp only [β]
        have h1 : δ m ≤ Real.sqrt (r ^ 2 + (δ m) ^ 2) :=
          (Real.sqrt_sq (hδ_pos m).le).symm.trans_le
            (Real.sqrt_le_sqrt (by linarith [sq_nonneg r]))
        linarith
      have hβ_le : ∀ m r, β m r ≤ |r| := fun m r ↦ by
        dsimp only [β]
        have h1 : Real.sqrt (r ^ 2 + (δ m) ^ 2) ≤ |r| + δ m := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [sq_abs r, abs_nonneg r, (hδ_pos m).le]
        linarith
      have hβ_lim : ∀ r : ℝ, Tendsto (fun m ↦ β m r) atTop (𝓝 |r|) := fun r ↦ by
        have h1 : Tendsto (fun m ↦ Real.sqrt (r ^ 2 + (δ m) ^ 2) - δ m) atTop
            (𝓝 (Real.sqrt (r ^ 2 + 0 ^ 2) - 0)) :=
          ((Real.continuous_sqrt.tendsto _).comp
            (tendsto_const_nhds.add (hδ_lim.pow 2))).sub hδ_lim
        simpa [Real.sqrt_sq_eq_abs] using h1
      have hgron_all : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ m : ℕ,
          Integrable (fun x ↦ β m (w (t, x))) μ ∧
            ∫ x, β m (w (t, x)) ∂μ ≤ (∫ x, β m (w₀ x) ∂μ) * Real.exp (∫ s in Ioo 0 t, D s) := by
        refine ae_all_iff.mpr fun m ↦ ?_
        have hren := transport_isRenormalized_of_isWeak hT hb_meas hDb_meas hDb_weak hb_int
          hDb_int hw₀ hw hweak_w (β m) (contDiff_one_smoothAbs (hδ_pos m))
        have hβw₀_int : Integrable (β m ∘ w₀) μ := by
          refine hw₀_int.norm.mono' hren.1.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Function.comp_apply, Real.norm_of_nonneg (hβ_nn m _), Real.norm_eq_abs]
          exact hβ_le m (w₀ x)
        exact nonneg_weak_unweighted_gronwall hT hb_meas hDb_meas hDb_int hM_int hb_growth hD_int
          hdiv_bound hren.1 hβw₀_int hren.2.1 (ae_of_all _ fun x ↦ hβ_nn m _)
          (ae_of_all _ fun p ↦ hβ_nn m _) (fun φ ↦ (hren.2.2 φ).2.2)
      filter_upwards [hw_slice_m, hgron_all] with t htm htm_all
      rw [eLpNorm_one_eq_lintegral_eNorm htm,
        eLpNorm_one_eq_lintegral_eNorm hw₀.aestronglyMeasurable,
        ENNReal.toReal_one, div_one]
      have hfatou := lintegral_liminf_le' (μ := μ) (u := atTop)
        (f := fun m x ↦ ENNReal.ofReal (β m (w (t, x))))
        (fun m ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((contDiff_one_smoothAbs
            (hδ_pos m)).continuous.comp_aestronglyMeasurable htm).aemeasurable)
      have hlim_eq : (fun x ↦ liminf (fun m ↦ ENNReal.ofReal (β m (w (t, x)))) atTop) =
          fun x ↦ ‖w (t, x)‖ₑ := funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ((ENNReal.continuous_ofReal.tendsto _).comp (hβ_lim (w (t, x)))).liminf_eq
      rw [hlim_eq] at hfatou
      have hw₀_abs : Integrable (fun x ↦ |w₀ x|) μ := by
        simpa [Real.norm_eq_abs] using hw₀_int.norm
      have hrhs_eq : ENNReal.ofReal (Real.exp (∫ s in Ioo 0 t, D s)) * ∫⁻ x, ‖w₀ x‖ₑ ∂μ =
          ENNReal.ofReal ((∫ x, |w₀ x| ∂μ) * Real.exp (∫ s in Ioo 0 t, D s)) := by
        have h1 : ∫⁻ x, ‖w₀ x‖ₑ ∂μ = ENNReal.ofReal (∫ x, |w₀ x| ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hw₀_abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
          exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs (w₀ x)
        rw [h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      rw [hrhs_eq]
      refine hfatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ ?_))
      rw [← ofReal_integral_eq_lintegral_ofReal (htm_all m).1 (ae_of_all _ fun x ↦ hβ_nn m _)]
      refine ENNReal.ofReal_le_ofReal ((htm_all m).2.trans ?_)
      have h0_le : ∫ x, β m (w₀ x) ∂μ ≤ ∫ x, |w₀ x| ∂μ := by
        have hi0 : Integrable (fun x ↦ β m (w₀ x)) μ := by
          refine hw₀_abs.mono'
            ((contDiff_one_smoothAbs (hδ_pos m)).continuous.comp_aestronglyMeasurable
              hw₀.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (hβ_nn m _)]
          exact hβ_le m (w₀ x)
        exact integral_mono hi0 hw₀_abs fun x ↦ hβ_le m (w₀ x)
      exact mul_le_mul_of_nonneg_right h0_le (Real.exp_pos _).le
    · -- Case 1 < p < ∞: β(r) = |r|^q with q = p.toReal
      set q : ℝ := p.toReal
      have hq_pos : 0 < q := by linarith
      set βq : ℝ → ℝ := fun r ↦ |r| ^ q
      have hβq_cd : ContDiff ℝ 1 βq := contDiff_one_abs_rpow hq_gt1
      have hren := transport_isRenormalized_of_isWeak hT hb_meas hDb_meas hDb_weak hb_int
        hDb_int hw₀ hw hweak_w βq hβq_cd
      have hβw₀_int : Integrable (βq ∘ w₀) μ := by
        refine ⟨hren.1.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq : ∫⁻ x, ‖(βq ∘ w₀) x‖ₑ ∂μ = ∫⁻ x, ‖w₀ x‖ₑ ^ q ∂μ :=
          lintegral_congr fun x ↦ by
            simp only [Function.comp_apply, βq,
              Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
              Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
        rw [heq]
        have hlt : eLpNorm w₀ p μ < (∞ : ℝ≥0∞) := lt_top_iff_ne_top.mpr hfin
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hw₀.aestronglyMeasurable] at hlt
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq_pos)] at hlt
        exact lt_irrefl (∞ : ℝ≥0∞) hlt
      have hgron := nonneg_weak_unweighted_gronwall hT hb_meas hDb_meas hDb_int hM_int hb_growth
        hD_int hdiv_bound hren.1 hβw₀_int hren.2.1
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (ae_of_all _ fun p ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (fun φ ↦ (hren.2.2 φ).2.2)
      filter_upwards [hw_slice_m, hgron] with t htm ⟨ht_int, ht_le⟩
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top htm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hw₀.aestronglyMeasurable]
      have hL : ∫⁻ x, ‖w (t, x)‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, βq (w (t, x)) ∂μ) := by
        have ht_int' : Integrable (fun x ↦ βq (w (t, x))) μ := ht_int
        rw [ofReal_integral_eq_lintegral_ofReal ht_int'
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        exact lintegral_congr fun x ↦ by
          simp only [βq, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
      have hR : ∫⁻ x, ‖w₀ x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, βq (w₀ x) ∂μ) := by
        have hβw₀_int' : Integrable (fun x ↦ βq (w₀ x)) μ := hβw₀_int
        rw [ofReal_integral_eq_lintegral_ofReal hβw₀_int'
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        exact lintegral_congr fun x ↦ by
          simp only [βq, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
      have hle_enn : ∫⁻ x, ‖w (t, x)‖ₑ ^ q ∂μ ≤
          ENNReal.ofReal (Real.exp (∫ s in Ioo 0 t, D s)) * ∫⁻ x, ‖w₀ x‖ₑ ^ q ∂μ := by
        rw [hL, hR, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        exact ENNReal.ofReal_le_ofReal ht_le
      calc (∫⁻ x, ‖w (t, x)‖ₑ ^ q ∂μ) ^ (1 / q)
          ≤ (ENNReal.ofReal (Real.exp (∫ s in Ioo 0 t, D s)) *
              ∫⁻ x, ‖w₀ x‖ₑ ^ q ∂μ) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hle_enn (one_div_nonneg.mpr hq_pos.le)
        _ = (ENNReal.ofReal (Real.exp (∫ s in Ioo 0 t, D s))) ^ (1 / q) *
              (∫⁻ x, ‖w₀ x‖ₑ ^ q ∂μ) ^ (1 / q) :=
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le)
        _ = ENNReal.ofReal (Real.exp ((∫ s in Ioo 0 t, D s) / q)) *
              (∫⁻ x, ‖w₀ x‖ₑ ^ q ∂μ) ^ (1 / q) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (one_div_nonneg.mpr hq_pos.le),
              ← Real.exp_mul, mul_one_div]
  -- Part 3: L^∞ contraction stability via Pass-1 zero-initial-data vanishing
  · set L : ℝ := (eLpNorm w₀ ∞ μ).toReal
    set βL : ℝ → ℝ := fun r ↦ negSq (L - r) + negSq (L + r)
    have hβL_cd : ContDiff ℝ 1 βL :=
      (contDiff_one_negSq.comp (contDiff_const.sub contDiff_id)).add
        (contDiff_one_negSq.comp (contDiff_const.add contDiff_id))
    have hns : ∀ s : ℝ, 0 ≤ negSq s := fun s ↦ by
      unfold negSq; split_ifs <;> [exact sq_nonneg s; exact le_rfl]
    have hβL_zero_iff : ∀ r : ℝ, βL r = 0 ↔ |r| ≤ L := fun r ↦ by
      have hns0 : ∀ s : ℝ, negSq s = 0 ↔ 0 ≤ s := fun s ↦ by
        unfold negSq; constructor
        · intro h; by_contra hlt; push Not at hlt
          rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt.le h'] at h; exact (sq_pos_of_neg hlt).ne' h
        · intro h; split_ifs with hle
          · simp [le_antisymm hle h]
          · rfl
      rw [show βL r = 0 ↔ negSq (L - r) = 0 ∧ negSq (L + r) = 0 from
        add_eq_zero_iff_of_nonneg (hns _) (hns _), hns0, hns0, abs_le]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hren := transport_isRenormalized_of_isWeak hT hb_meas hDb_meas hDb_weak hb_int
      hDb_int hw₀ hw hweak_w βL hβL_cd
    have hβL_init0 : ∀ᵐ x ∂μ, (βL ∘ w₀) x = 0 := by
      filter_upwards [ae_norm_le_eLpNorm_top hw₀] with x hx
      exact (hβL_zero_iff (w₀ x)).mpr (by simpa [Real.norm_eq_abs] using hx)
    have hvan := nonneg_weak_ae_zero_of_init_ae_zero hT hb_meas hDb_meas hDb_int hM_int hb_growth
      hD_int hdiv_bound hren.1 hren.2.1 hβL_init0
      (ae_of_all _ fun p ↦ add_nonneg (hns _) (hns _)) (fun φ ↦ (hren.2.2 φ).2.2)
    filter_upwards [hw_slice_m, hvan] with t htm ht0
    have hbound : ∀ᵐ x ∂μ, ‖w (t, x)‖ ≤ L := by
      filter_upwards [ht0] with x hx
      simpa [Real.norm_eq_abs] using (hβL_zero_iff (w (t, x))).mp hx
    rw [eLpNorm_exponent_top htm]
    exact (eLpNormEssSup_le_of_ae_bound hbound).trans (by
      rw [ENNReal.ofReal_toReal hw₀.eLpNorm_ne_top])

end RenormalizedStability

end MeasureTheory
