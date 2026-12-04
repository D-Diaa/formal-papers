module

public import PaperLib.Analysis.NonlinearKineticDecoupling.TransportRenormalization

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Grönwall Estimates for Weak Transport Solutions

This module establishes the first pass of the DiPerna–Lions stability machinery:

1. Pointwise nonnegativity and local integrability consequences of the DiPerna–Lions drift growth
   and divergence bounds.
2. One-dimensional $L^1$ integral Grönwall inequality via absolute continuity of Lebesgue
   primitives (`TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`).
3. Time-slice weak transport identity against arbitrary compactly supported smooth spatial test
   functions $\chi \in C_c^\infty(E)$.
4. Pass 1 weighted Grönwall estimate using the Japanese-bracket weight
   $\omega_\varepsilon(x) = (1 + \varepsilon \|x\|^2)^{-(\dim E / 2 + 1)}$, yielding both:
   - a uniform global $L^1$ bound for nonnegative bounded weak solutions with $v_0 \in L^1(\mu)$,
   - almost-everywhere vanishing for nonnegative bounded weak solutions with $v_0 = 0$ a.e.

## Main declarations

- `MeasureTheory.ae_norm_le_eLpNorm_top`
- `MeasureTheory.ae_nonneg_of_growth_bound`, `MeasureTheory.ae_nonneg_of_div_bound`,
  `MeasureTheory.integrableOn_drift_of_growth_bound`
- `MeasureTheory.ae_le_mul_exp_of_integral_gronwall`
- `MeasureTheory.weak_transport_time_slice_identity`
- `MeasureTheory.nonneg_weak_global_L1_bound`, `MeasureTheory.nonneg_weak_ae_zero_of_init_ae_zero`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology Gradient InnerProductSpace RealInnerProductSpace
open scoped Distributions ContDiff

namespace MeasureTheory

/-- Every function in $L^\infty(\nu)$ has pointwise norm bounded a.e. by
`(\mathrm{eLpNorm}\ f\ \infty\ \nu).\mathrm{toReal}`. -/
theorem ae_norm_le_eLpNorm_top {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ ν) :
    ∀ᵐ x ∂ν, ‖f x‖ ≤ (eLpNorm f ∞ ν).toReal := by
  have hne : eLpNorm f (∞ : ℝ≥0∞) ν ≠ (∞ : ℝ≥0∞) := hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp (by rwa [ofReal_norm])

section FieldBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A drift growth profile $M$ satisfying $\|b(t, x)\| \le M(t)(1 + \|x\|)$ a.e. is nonnegative
almost everywhere on $(0, T)$. -/
theorem ae_nonneg_of_growth_bound {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {M : ℝ → ℝ}
    (hb_growth : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ M t := by
  have hne : (ae μ).NeBot :=
    ae_neBot.mpr fun h ↦ by have hp := isOpen_univ.measure_pos μ univ_nonempty; simp [h] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hb_growth] with t ht
  obtain ⟨x, hx⟩ := ht.exists
  have hpos : 0 < 1 + ‖x‖ := by positivity
  exact nonneg_of_mul_nonneg_left ((norm_nonneg (b (t, x))).trans hx) hpos

/-- A divergence bound $D$ satisfying $|\mathrm{tr}(Db(t, x))| \le D(t)$ a.e. is nonnegative
almost everywhere on $(0, T)$. -/
theorem ae_nonneg_of_div_bound {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {Db : ℝ × E → E →L[ℝ] E} {D : ℝ → ℝ}
    (hdiv_bound : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ,
      |TauCeti.traceCLM ℝ E (Db p)| ≤ D p.1) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ D t := by
  have hne : (ae μ).NeBot :=
    ae_neBot.mpr fun h ↦ by have hp := isOpen_univ.measure_pos μ univ_nonempty; simp [h] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hdiv_bound] with t ht
  obtain ⟨x, hx⟩ := ht.exists
  exact (abs_nonneg _).trans hx

/-- A measurable drift $b$ satisfying $\|b(t, x)\| \le M(t)(1 + \|x\|)$ a.e. with
$M \in L^1(0, T)$ is integrable on $(0, T) \times K$ for every compact $K \subseteq E$. -/
theorem integrableOn_drift_of_growth_bound [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {b : ℝ × E → E} {M : ℝ → ℝ}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hM_int : IntegrableOn M (Ioo 0 T) volume)
    (hb_growth : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖))
    {K : Set E} (hK : IsCompact K) :
    IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ) := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hK_fin : IsFiniteMeasure (μ.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have hdom : Integrable (fun p : ℝ × E ↦ ‖M p.1‖ * (1 + max R 0))
      ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
    simpa [smul_eq_mul] using hM_int.norm.smul_prod (integrable_const (1 + max R 0))
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine hdom.mono' (hb_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)) ?_
  have hmem : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (μ.restrict K), p.2 ∈ K :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd hK.measurableSet)).mpr
      (ae_of_all _ fun _ ↦ ae_restrict_mem hK.measurableSet)
  filter_upwards [ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hb_growth,
    hmem] with p hp hpK
  have hR' : ‖p.2‖ ≤ max R 0 := (hR p.2 hpK).trans (le_max_left R 0)
  have hM_nn : 0 ≤ M p.1 :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (b p)).trans hp) (by positivity)
  calc ‖b p‖ ≤ M p.1 * (1 + ‖p.2‖) := hp
    _ ≤ ‖M p.1‖ * (1 + max R 0) := by
        rw [Real.norm_of_nonneg hM_nn]
        exact mul_le_mul_of_nonneg_left (by linarith) hM_nn

end FieldBounds

section IntegralGronwall

/-- **One-dimensional $L^1$ integral Grönwall inequality**: if $y$ is measurable and essentially
bounded on $(0, T)$, $0 \le k \in L^1(0, T)$, and $y(t) \le c + \int_0^t k(s) y(s)\, ds$
for a.e. $t \in (0, T)$, then $y(t) \le c \exp(\int_0^t k(s)\, ds)$ for a.e. $t \in (0, T)$. -/
theorem ae_le_mul_exp_of_integral_gronwall {T : ℝ} (hT : 0 < T)
    {y k : ℝ → ℝ} {c : ℝ}
    (hy_meas : AEStronglyMeasurable y (volume.restrict (Ioo 0 T)))
    (hy_bdd : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖y t‖ ≤ B)
    (hk_int : IntegrableOn k (Ioo 0 T) volume)
    (hk_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t)
    (hgron : ∀ᵐ t ∂volume.restrict (Ioo 0 T), y t ≤ c + ∫ s in Ioo 0 t, k s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), y t ≤ c * Real.exp (∫ s in Ioo 0 t, k s) := by
  obtain ⟨B, hB⟩ := hy_bdd
  have hky_int : IntegrableOn (fun s ↦ k s * y s) (Ioo 0 T) volume := by
    refine (hk_int.norm.const_mul (max B 0)).mono' (hk_int.aestronglyMeasurable.mul hy_meas) ?_
    filter_upwards [hB] with s hs
    rw [norm_mul, mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left (hs.trans (le_max_left B 0)) (norm_nonneg _)
  have hk_ii : IntervalIntegrable k volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hk_int
  have hky_ii : IntervalIntegrable (fun s ↦ k s * y s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hky_int
  set H : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, k s * y s
  set K : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, k s
  set G : ℝ → ℝ := fun t ↦ H t * Real.exp (-K t)
  set V : ℝ → ℝ := fun s ↦ k s * (y s - H s) * Real.exp (-K s)
  have hH_eq : ∀ t ∈ Ioo 0 T, H t = c + ∫ s in Ioo 0 t, k s * y s := fun t ht ↦ by
    simp only [H, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hK_eq : ∀ t ∈ Ioo 0 T, K t = ∫ s in Ioo 0 t, k s := fun t ht ↦ by
    simp only [K, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hV_le : ∀ᵐ s ∂volume.restrict (Ioo 0 T), V s ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hk_nn, hgron] with s hs hks hys
    have hyH : y s - H s ≤ 0 := by rw [hH_eq s hs]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hks hyH)
      (Real.exp_pos _).le
  have hG_le : ∀ t ∈ Ioo 0 T, G t ≤ c := fun t ht ↦ by
    have ht_mem : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨ht.1.le, ht.2.le⟩
    have hk_t : IntervalIntegrable k volume 0 t :=
      hk_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem)
    have hky_t : IntervalIntegrable (fun s ↦ k s * y s) volume 0 t :=
      hky_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem)
    have hH_ac : AbsolutelyContinuousOnInterval H 0 t :=
      ((contDiff_const (c := c)).contDiffOn.absolutelyContinuousOnInterval).add
        (hky_t.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
    have hK_ac : AbsolutelyContinuousOnInterval K 0 t :=
      hk_t.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hφ_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * Real.exp (-p.2)) :=
      contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd.neg)
    have hG_ac : AbsolutelyContinuousOnInterval G 0 t :=
      (AbsolutelyContinuousOnInterval.prodMk hH_ac hK_ac).comp_of_contDiffAt
        (fun _ _ ↦ hφ_cd.contDiffAt)
    have hder : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt G (V s) s := by
      filter_upwards [hky_t.ae_hasDerivAt_integral, hk_t.ae_hasDerivAt_integral] with s hsH hsK hmem
      have hmem' : s ∈ uIcc 0 t := uIoc_subset_uIcc hmem
      have hdH : HasDerivAt H (k s * y s) s := (hsH hmem' 0 left_mem_uIcc).const_add c
      have hdK : HasDerivAt K (k s) s := hsK hmem' 0 left_mem_uIcc
      have hdE : HasDerivAt (fun r ↦ Real.exp (-K r)) (Real.exp (-K s) * (-k s)) s :=
        hdK.neg.exp
      have hdG := hdH.mul hdE
      convert hdG using 1; dsimp only [V]; ring
    have hftc := hG_ac.integral_eq_sub_of_ae_hasDerivAt hder
    have hG0 : G 0 = c := by simp [G, H, K]
    have hint_le : ∫ s in (0 : ℝ)..t, V s ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      refine integral_nonpos_of_ae ?_
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hV_le
    linarith [hftc, hG0, hint_le]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hgron] with t ht hyt
  have hGt := hG_le t ht
  have hHt : H t ≤ c * Real.exp (K t) := by
    have h1 := mul_le_mul_of_nonneg_right hGt (Real.exp_pos (K t)).le
    have h2 : G t * Real.exp (K t) = H t := by
      simp only [G, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  rw [hH_eq t ht] at hHt
  rw [hK_eq t ht] at hHt
  linarith

end IntegralGronwall

section TimeSliceIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_eq_zero_of_integral_deriv_eq_zero_1d {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo 0 T) volume)
    (horth : ∀ η : 𝓓(⟨Iio T, isOpen_Iio⟩, ℝ), ∫ t in Ioo 0 T, w t * deriv (η : ℝ → ℝ) t = 0) :
    w =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have htest : ∀ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Ioo 0 T → ∫ t, Φ t • w t = 0 := by
    intro Φ hΦ hΦc hΦs
    rcases (tsupport Φ).eq_empty_or_nonempty with hemp | hne
    · simp [show Φ = 0 from funext fun t ↦ by
        by_contra h; exact (hemp ▸ subset_tsupport Φ h : t ∈ (∅ : Set ℝ))]
    · obtain ⟨b, hb_mem, hb_max⟩ := hΦc.exists_isMaxOn hne continuousOn_id
      have hb_lt : b < T := (hΦs hb_mem).2
      set Ψ : ℝ → ℝ := fun t ↦ -∫ u in Icc (0 : ℝ) 1, (T - t) * Φ (t + u * (T - t))
      have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
        (ContDiff.parametric_integral (μ := volume) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
          ((contDiff_const.sub contDiff_fst).mul
            (hΦ.comp (contDiff_fst.add
              (contDiff_snd.mul (contDiff_const.sub contDiff_fst)))))).neg
      have hΨ_eq : ∀ t : ℝ, Ψ t = ∫ s in T..t, Φ s := fun t ↦ by
        simp only [Ψ]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul]
        have h1 : (T - t) * ∫ u in (0 : ℝ)..1, Φ (t + u * (T - t)) = ∫ s in t..T, Φ s := by
          simpa [mul_comm, smul_eq_mul] using
            intervalIntegral.smul_integral_comp_add_mul (f := Φ) (a := (0 : ℝ)) (b := 1) (T - t) t
        rw [h1, intervalIntegral.integral_symm, neg_neg]
      have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (Φ t) t := fun t ↦ by
        rw [show Ψ = fun s ↦ ∫ u in T..s, Φ u from funext hΨ_eq]
        exact intervalIntegral.integral_hasDerivAt_right (hΦ.continuous.intervalIntegrable T t)
          (hΦ.continuous.stronglyMeasurableAtFilter _ _) hΦ.continuous.continuousAt
      let χ : ContDiffBump (T / 2) := ⟨T, 2 * T, hT, by linarith⟩
      set ηfun : ℝ → ℝ := fun t ↦ χ t * Ψ t
      have hΨ0 : ∀ t : ℝ, b < t → t < T → Ψ t = 0 := fun t hbt htT ↦ by
        simp only [Ψ, neg_eq_zero]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
        have hnt : t + u * (T - t) ∉ tsupport Φ := fun hmem ↦ by
          have hle : t + u * (T - t) ≤ b := hb_max hmem
          have hnonneg : 0 ≤ u * (T - t) := mul_nonneg hu.1 (by linarith)
          linarith
        rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
      have hη_tsupp : tsupport ηfun ⊆ Icc (T / 2 - 2 * T) b := by
        refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
        by_contra hnot
        rcases le_or_gt (T / 2 - 2 * T) t with hlo | hlo
        · have hbt : b < t := by by_contra hle; exact hnot ⟨hlo, not_lt.mp hle⟩
          rcases lt_or_ge t T with htT | htT
          · exact ht (by simp [ηfun, hΨ0 t hbt htT])
          · have hΨ0' : Ψ t = 0 := by
              simp only [Ψ, neg_eq_zero]
              refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
              have hge : T ≤ t + u * (T - t) := by nlinarith [hu.1, hu.2]
              have hnt : t + u * (T - t) ∉ tsupport Φ := fun hmem ↦ by
                have h2 : t + u * (T - t) < T := (hΦs hmem).2
                linarith
              rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
            exact ht (by simp [ηfun, hΨ0'])
        · have hdist : 2 * T < dist t (T / 2) := by
            rw [Real.dist_eq]; exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
          exact ht (by simp [ηfun, χ.zero_of_le_dist hdist.le])
      let η : 𝓓(⟨Iio T, isOpen_Iio⟩, ℝ) :=
        ⟨ηfun, χ.contDiff.mul hΨ_cd,
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            ((subset_tsupport _).trans hη_tsupp),
          hη_tsupp.trans fun t ht ↦ lt_of_le_of_lt ht.2 hb_lt⟩
      have hη_deriv : ∀ t ∈ Ioo 0 T, deriv (η : ℝ → ℝ) t = Φ t := fun t ht ↦ by
        have hmem : t ∈ Metric.ball (T / 2) χ.rIn := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by dsimp [χ]; linarith [ht.1, ht.2], by dsimp [χ]; linarith [ht.1, ht.2]⟩
        have heq : (η : ℝ → ℝ) =ᶠ[𝓝 t] Ψ :=
          (χ.eventuallyEq_one_of_mem_ball hmem).mono fun s hs ↦ by simp [η, ηfun, hs]
        exact (heq.hasDerivAt_iff.mpr (hΨ_deriv t)).deriv
      have h0 := horth η
      have h1 : ∫ t, Φ t • w t = ∫ t in Ioo 0 T, w t * deriv (η : ℝ → ℝ) t := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) fun t ht ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hΦs h)), zero_smul]]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [hη_deriv t ht, smul_eq_mul, mul_comm]
      rw [h1, h0]
  have hloc : LocallyIntegrableOn w (Ioo 0 T) volume := hw.locallyIntegrableOn
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc htest
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact hae

/-- **Time-slice weak transport identity**: testing a bounded weak transport solution $(v_0, v)$
against separable test functions $\eta(t)\chi(x)$ recovers the integral identity for
$\int_E v(t, x)\chi(x)\, d\mu(x)$ at a.e. $t \in (0, T)$. -/
theorem weak_transport_time_slice_identity {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (hT : 0 < T) {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
    (hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    {v₀ : E → ℝ} {v : ℝ × E → ℝ}
    (hv : MemLp v ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, v₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫ x, v (t, x) * χ x ∂μ =
        ∫ x, v₀ x * χ x ∂μ +
          ∫ s in Ioo 0 t,
            (∫ x, v (s, x) * (⟪b (s, x), ∇ χ x⟫_ℝ +
              LinearMap.trace ℝ E (Db (s, x)) * χ x) ∂μ) := by
  set K : Set E := tsupport χ
  have hK : IsCompact K := hχc
  set V := (eLpNorm v ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  set Eχ : ℝ → ℝ := fun t ↦ ∫ x, v (t, x) * χ x ∂μ
  set Fχ : ℝ → ℝ := fun t ↦ ∫ x, v (t, x) * (⟪b (t, x), ∇ χ x⟫_ℝ +
    LinearMap.trace ℝ E (Db (t, x)) * χ x) ∂μ
  set E₀ : ℝ := ∫ x, v₀ x * χ x ∂μ
  set P : ℝ → ℝ := fun t ↦ E₀ + ∫ s in (0 : ℝ)..t, Fχ s
  obtain ⟨Cχ, hCχ⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hgrad_cs : HasCompactSupport (∇ χ) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hxK
      exact hx (by simp [gradient, image_eq_zero_of_notMem_tsupport
        fun h ↦ hxK (tsupport_fderiv_subset ℝ h)])
  have hgrad_cont : Continuous (∇ χ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  obtain ⟨Cgχ, hCgχ⟩ := hgrad_cs.exists_bound_of_continuous hgrad_cont
  have hK_fin : IsFiniteMeasure (μ.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have hIoo_fin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hvχ_K : Integrable (fun p : ℝ × E ↦ v p * χ p.2)
      ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
    refine (integrable_const (V * max Cχ 0)).mono'
      ((hv.aestronglyMeasurable.mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)).mul
        (hχ.continuous.comp continuous_snd).aestronglyMeasurable) ?_
    filter_upwards [ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self)
      (ae_norm_le_eLpNorm_top hv)] with p hp
    rw [norm_mul]
    exact mul_le_mul hp ((hCχ p.2).trans (le_max_left _ _)) (norm_nonneg _) ENNReal.toReal_nonneg
  have hbK : Integrable b ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
    simpa [IntegrableOn, ← Measure.prod_restrict] using hb_int K hK
  have hDbK : Integrable Db ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
    simpa [IntegrableOn, ← Measure.prod_restrict] using hDb_int K hK
  have hvF_K : Integrable (fun p : ℝ × E ↦ v p * (⟪b p, ∇ χ p.2⟫_ℝ +
      LinearMap.trace ℝ E (Db p) * χ p.2))
      ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
    have htr_m : AEStronglyMeasurable (fun p : ℝ × E ↦ LinearMap.trace ℝ E (Db p))
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      simp_rw [← TauCeti.traceCLM_apply]
      exact (TauCeti.traceCLM ℝ E).continuous.comp_aestronglyMeasurable hDbK.aestronglyMeasurable
    have hdom : Integrable (fun p : ℝ × E ↦ V * (max Cgχ 0 * ‖b p‖ +
        ‖TauCeti.traceCLM ℝ E‖ * max Cχ 0 * ‖Db p‖))
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) :=
      ((hbK.norm.const_mul (max Cgχ 0)).add
        (hDbK.norm.const_mul (‖TauCeti.traceCLM ℝ E‖ * max Cχ 0))).const_mul V
    refine hdom.mono'
      ((hv.aestronglyMeasurable.mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)).mul
        ((continuous_inner.comp_aestronglyMeasurable
          (hbK.aestronglyMeasurable.prodMk
            (hgrad_cont.comp continuous_snd).aestronglyMeasurable)).add
          (htr_m.mul (hχ.continuous.comp continuous_snd).aestronglyMeasurable))) ?_
    filter_upwards [ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self)
      (ae_norm_le_eLpNorm_top hv)] with p hp
    rw [norm_mul]
    have h1 : ‖⟪b p, ∇ χ p.2⟫_ℝ + LinearMap.trace ℝ E (Db p) * χ p.2‖ ≤
        max Cgχ 0 * ‖b p‖ + ‖TauCeti.traceCLM ℝ E‖ * max Cχ 0 * ‖Db p‖ := by
      have ha : ‖⟪b p, ∇ χ p.2⟫_ℝ‖ ≤ max Cgχ 0 * ‖b p‖ := by
        calc ‖⟪b p, ∇ χ p.2⟫_ℝ‖ ≤ ‖b p‖ * ‖∇ χ p.2‖ := norm_inner_le_norm _ _
          _ ≤ ‖b p‖ * max Cgχ 0 :=
              mul_le_mul_of_nonneg_left ((hCgχ p.2).trans (le_max_left _ _)) (norm_nonneg _)
          _ = max Cgχ 0 * ‖b p‖ := mul_comm _ _
      have hb' : ‖LinearMap.trace ℝ E (Db p) * χ p.2‖ ≤
          ‖TauCeti.traceCLM ℝ E‖ * max Cχ 0 * ‖Db p‖ := by
        rw [norm_mul, ← TauCeti.traceCLM_apply]
        calc ‖TauCeti.traceCLM ℝ E (Db p)‖ * ‖χ p.2‖
            ≤ (‖TauCeti.traceCLM ℝ E‖ * ‖Db p‖) * max Cχ 0 :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _)
                ((hCχ p.2).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
          _ = ‖TauCeti.traceCLM ℝ E‖ * max Cχ 0 * ‖Db p‖ := by ring
      exact (norm_add_le _ _).trans (add_le_add ha hb')
    exact mul_le_mul hp h1 (norm_nonneg _) ENNReal.toReal_nonneg
  have hEχ_eq : ∀ t : ℝ, Eχ t = ∫ x in K, v (t, x) * χ x ∂μ := fun t ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).symm
  have hFχ_eq : ∀ t : ℝ, Fχ t = ∫ x in K, v (t, x) * (⟪b (t, x), ∇ χ x⟫_ℝ +
      LinearMap.trace ℝ E (Db (t, x)) * χ x) ∂μ := fun t ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h0' : ∇ χ x = 0 := by
        simp [gradient, image_eq_zero_of_notMem_tsupport
          fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
      simp [h0, h0']).symm
  have hEχ_int : IntegrableOn Eχ (Ioo 0 T) volume := by
    rw [IntegrableOn]; simpa only [Eχ, ← hEχ_eq] using hvχ_K.integral_prod_left
  have hFχ_int : IntegrableOn Fχ (Ioo 0 T) volume := by
    rw [IntegrableOn]; simpa only [Fχ, ← hFχ_eq] using hvF_K.integral_prod_left
  have hP_cont : ContinuousOn P (Icc 0 T) := by
    rw [← Set.uIcc_of_le hT.le]
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hT.le]; exact hFχ_int.congr_set_ae Ioo_ae_eq_Icc.symm))
  have hP_int : IntegrableOn P (Ioo 0 T) volume :=
    (hP_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have horth : ∀ η : 𝓓(⟨Iio T, isOpen_Iio⟩, ℝ),
      ∫ t in Ioo 0 T, (Eχ t - P t) * deriv (η : ℝ → ℝ) t = 0 := by
    intro η
    set φfun : ℝ × E → ℝ := fun p ↦ (η : ℝ → ℝ) p.1 * χ p.2
    have hφ_tsupp : tsupport φfun ⊆ tsupport (η : ℝ → ℝ) ×ˢ K := by
      refine closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
      exact ⟨subset_tsupport _ fun h0 ↦ hp (by simp [φfun, h0]),
        subset_tsupport _ fun h0 ↦ hp (by simp [φfun, h0])⟩
    let φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ) :=
      ⟨φfun, (η.contDiff.comp contDiff_fst).mul (hχ.comp contDiff_snd),
        HasCompactSupport.of_support_subset_isCompact (η.hasCompactSupport.isCompact.prod hK)
          ((subset_tsupport _).trans hφ_tsupp),
        hφ_tsupp.trans (Set.prod_mono η.tsupport_subset (subset_univ _))⟩
    have hφ_apply : ∀ q : ℝ × E, (φ : ℝ × E → ℝ) q = (η : ℝ → ℝ) q.1 * χ q.2 := fun _ ↦ rfl
    have hφ_dt : ∀ p : ℝ × E, deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 =
        deriv (η : ℝ → ℝ) p.1 * χ p.2 := fun p ↦
      ((η.contDiff.differentiable (by simp) p.1).hasDerivAt.mul_const (χ p.2)).deriv
    have hφ_gr : ∀ p : ℝ × E, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2 =
        (η : ℝ → ℝ) p.1 • ∇ χ p.2 := fun p ↦ by
      have h1 := (hχ.differentiable (by simp) p.2).hasFDerivAt.const_mul ((η : ℝ → ℝ) p.1)
      rw [gradient]; simp_rw [hφ_apply]; rw [h1.fderiv, map_smul]; rfl
    obtain ⟨Cη, hCη⟩ := η.hasCompactSupport.exists_bound_of_continuous η.contDiff.continuous
    obtain ⟨Cdη, hCdη⟩ := (η.hasCompactSupport.deriv).exists_bound_of_continuous
      (η.contDiff.continuous_deriv (by simp))
    have hI1 : Integrable (fun p : ℝ × E ↦ deriv (η : ℝ → ℝ) p.1 * (v p * χ p.2))
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      refine (hvχ_K.norm.const_mul (max Cdη 0)).mono'
        (((η.contDiff.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable.mul
          hvχ_K.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hCdη p.1).trans (le_max_left _ _)) (norm_nonneg _)
    have hI2 : Integrable (fun p : ℝ × E ↦ (η : ℝ → ℝ) p.1 *
        (v p * (⟪b p, ∇ χ p.2⟫_ℝ + LinearMap.trace ℝ E (Db p) * χ p.2)))
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      refine (hvF_K.norm.const_mul (max Cη 0)).mono'
        ((η.contDiff.continuous.comp continuous_fst).aestronglyMeasurable.mul
          hvF_K.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hCη p.1).trans (le_max_left _ _)) (norm_nonneg _)
    have hsplit : ∫ p in Ioo 0 T ×ˢ univ, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
        (∫ t in Ioo 0 T, Eχ t * deriv (η : ℝ → ℝ) t) +
          ∫ t in Ioo 0 T, Fχ t * (η : ℝ → ℝ) t := by
      have hK_eq : ∫ p in Ioo 0 T ×ˢ univ, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
            ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
            LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
          ∫ p in Ioo 0 T ×ˢ K, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
            ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
            LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet
          (Set.prod_mono Subset.rfl (subset_univ K))
          (ae_of_all _ fun p hp ↦ ?_)
        have hxK : p.2 ∉ K := fun h ↦ hp.2 ⟨hp.1.1, h⟩
        have h0 : χ p.2 = 0 := image_eq_zero_of_notMem_tsupport hxK
        have h0' : ∇ χ p.2 = 0 := by
          simp [gradient, image_eq_zero_of_notMem_tsupport
            fun h ↦ hxK (tsupport_fderiv_subset ℝ h)]
        rw [hφ_dt p, hφ_gr p, hφ_apply p]; simp [h0, h0']
      rw [hK_eq, ← Measure.prod_restrict]
      have hcongr : ∫ p, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
            ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
            LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p)
            ∂((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) =
          ∫ p, (deriv (η : ℝ → ℝ) p.1 * (v p * χ p.2) +
            (η : ℝ → ℝ) p.1 * (v p * (⟪b p, ∇ χ p.2⟫_ℝ +
              LinearMap.trace ℝ E (Db p) * χ p.2)))
            ∂((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only; rw [hφ_dt p, hφ_gr p, hφ_apply p, inner_smul_right]; ring
      rw [hcongr, integral_add hI1 hI2, integral_prod _ hI1, integral_prod _ hI2]
      congr 1
      · refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [integral_const_mul, ← hEχ_eq t, mul_comm]
      · refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [integral_const_mul, ← hFχ_eq t, mul_comm]
    have hinit : ∫ x, v₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = E₀ * (η : ℝ → ℝ) 0 := by
      calc ∫ x, v₀ x * ((η : ℝ → ℝ) 0 * χ x) ∂μ
          = ∫ x, (η : ℝ → ℝ) 0 * (v₀ x * χ x) ∂μ :=
            integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        _ = (η : ℝ → ℝ) 0 * E₀ := integral_const_mul _ _
        _ = E₀ * (η : ℝ → ℝ) 0 := mul_comm _ _
    have hwk := hweak φ
    rw [hsplit, hinit] at hwk
    have hηT : (η : ℝ → ℝ) T = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl T (η.tsupport_subset h)
    have h1d := integral_comp_primitive_mul_deriv_eq hT (c := E₀) hFχ_int contDiff_id η.contDiff hηT
    simp only [id_eq, deriv_id, one_mul] at h1d
    change ((∫ t in Ioo 0 T, P t * deriv (η : ℝ → ℝ) t) +
      ∫ t in Ioo 0 T, Fχ t * (η : ℝ → ℝ) t) + E₀ * (η : ℝ → ℝ) 0 = 0 at h1d
    have hi_mul : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioo 0 T) volume →
        IntegrableOn (fun t ↦ f t * deriv (η : ℝ → ℝ) t) (Ioo 0 T) volume := fun hf ↦ by
      refine (hf.norm.const_mul (max Cdη 0)).mono'
        (hf.aestronglyMeasurable.mul
          (η.contDiff.continuous_deriv (by simp)).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
      rw [norm_mul, mul_comm (max Cdη 0)]
      exact mul_le_mul_of_nonneg_left ((hCdη t).trans (le_max_left _ _)) (norm_nonneg _)
    have hsub_eq : ∫ t in Ioo 0 T, (Eχ t - P t) * deriv (η : ℝ → ℝ) t =
        (∫ t in Ioo 0 T, Eχ t * deriv (η : ℝ → ℝ) t) -
          ∫ t in Ioo 0 T, P t * deriv (η : ℝ → ℝ) t := by
      rw [← integral_sub (hi_mul hEχ_int) (hi_mul hP_int)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    rw [hsub_eq]; linarith [hwk, h1d]
  have hae := ae_eq_zero_of_integral_deriv_eq_zero_1d hT (hEχ_int.sub hP_int) horth
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with t ht h0
  have hEq : Eχ t = P t := sub_eq_zero.mp h0
  change Eχ t = _
  rw [hEq]
  simp only [P, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]

end TimeSliceIdentity

section Pass1JapaneseBracket

private def japExp (E : Type*) [AddCommMonoid E] [Module ℝ E] : ℝ :=
  (Module.finrank ℝ E : ℝ) / 2 + 1

private lemma japExp_pos {E : Type*} [AddCommMonoid E] [Module ℝ E] : 0 < japExp E := by
  unfold japExp; positivity

section JapWeightGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def japWeight (ε : ℝ) (x : E) : ℝ :=
  (1 + ε * ‖x‖ ^ 2) ^ (-japExp E)

private lemma japWeight_pos {ε : ℝ} (hε : 0 < ε) (x : E) : 0 < japWeight ε x :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma japWeight_le_one {ε : ℝ} (hε : 0 < ε) (x : E) : japWeight ε x ≤ 1 := by
  unfold japWeight
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖])
    (neg_nonpos.mpr (japExp_pos (E := E)).le)

private lemma contDiff_japWeight {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (japWeight ε (E := E)) := by
  unfold japWeight
  exact (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).rpow_const_of_ne
    fun x ↦ (by positivity : (0 : ℝ) < 1 + ε * ‖x‖ ^ 2).ne'

private lemma gradient_japWeight [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∇ (japWeight ε) x = (-2 * japExp E * ε * (1 + ε * ‖x‖ ^ 2) ^ (-japExp E - 1)) • x := by
  have hg_pos : 0 < 1 + ε * ‖x‖ ^ 2 := by positivity
  have hg : HasFDerivAt (fun y : E ↦ 1 + ε * ‖y‖ ^ 2) (ε • ((2 : ℝ) • innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ε).const_add 1 using 1
    ext v; simp
  have hr : HasDerivAt (fun s : ℝ ↦ s ^ (-japExp E))
      (-japExp E * (1 + ε * ‖x‖ ^ 2) ^ (-japExp E - 1)) (1 + ε * ‖x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hg_pos.ne')
  have hcomp : HasFDerivAt (japWeight ε)
      ((-japExp E * (1 + ε * ‖x‖ ^ 2) ^ (-japExp E - 1)) •
        (ε • ((2 : ℝ) • innerSL ℝ x))) x := by
    unfold japWeight; exact hr.comp_hasFDerivAt x hg
  have hdual : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ x) = x :=
    (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl
  rw [gradient, hcomp.fderiv, map_smul, map_smul, map_smul, hdual, smul_smul, smul_smul]
  congr 1; ring

private lemma one_add_norm_mul_norm_gradient_japWeight_le [CompleteSpace E] {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (x : E) :
    (1 + ‖x‖) * ‖∇ (japWeight ε) x‖ ≤ 4 * japExp E * japWeight ε x := by
  rw [gradient_japWeight hε x, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < 1 + ε * ‖x‖ ^ 2 := by positivity
  have hpow : (1 + ε * ‖x‖ ^ 2) ^ (-japExp E - 1) = japWeight ε x / (1 + ε * ‖x‖ ^ 2) := by
    unfold japWeight; rw [Real.rpow_sub hpos, Real.rpow_one]
  have habs : |-2 * japExp E * ε * (1 + ε * ‖x‖ ^ 2) ^ (-japExp E - 1)| =
      2 * japExp E * ε * japWeight ε x / (1 + ε * ‖x‖ ^ 2) := by
    rw [hpow, abs_of_nonpos]
    · ring
    · have h1 := (japExp_pos (E := E)).le
      have h2 := (japWeight_pos hε x).le
      have hnn : 0 ≤ 2 * japExp E * ε * (japWeight ε x / (1 + ε * ‖x‖ ^ 2)) := by positivity
      linarith
  rw [habs]
  have hquad : ε * ‖x‖ + ε * ‖x‖ ^ 2 ≤ 2 * (1 + ε * ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - 1 / 2), norm_nonneg x]
  have hfrac : (1 + ‖x‖) * (ε * ‖x‖) / (1 + ε * ‖x‖ ^ 2) ≤ 2 := by
    rw [div_le_iff₀ hpos]; linarith
  have hrew : (1 + ‖x‖) * (2 * japExp E * ε * japWeight ε x / (1 + ε * ‖x‖ ^ 2) * ‖x‖) =
      2 * japExp E * japWeight ε x * ((1 + ‖x‖) * (ε * ‖x‖) / (1 + ε * ‖x‖ ^ 2)) := by ring
  rw [hrew]
  have hnn : 0 ≤ 2 * japExp E * japWeight ε x :=
    mul_nonneg (by linarith [japExp_pos (E := E)]) (japWeight_pos hε x).le
  linarith [mul_le_mul_of_nonneg_left hfrac hnn]

end JapWeightGeom

section RadBumpGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def radBumpBase : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def radBump (R : ℝ) (x : E) : ℝ := (radBumpBase (E := E)) (R⁻¹ • x)

private lemma radBump_nonneg (R : ℝ) (x : E) : 0 ≤ radBump R x :=
  (radBumpBase (E := E)).nonneg

private lemma radBump_le_one (R : ℝ) (x : E) : radBump R x ≤ 1 :=
  (radBumpBase (E := E)).le_one

private lemma radBump_eq_one_of_norm_le {R : ℝ} {x : E} (h : ‖R⁻¹ • x‖ ≤ 1) :
    radBump R x = 1 :=
  (radBumpBase (E := E)).one_of_mem_closedBall (by
    change dist (R⁻¹ • x) 0 ≤ 1; rwa [dist_zero_right])

private lemma contDiff_radBump (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radBump R (E := E)) := by
  unfold radBump
  exact ((radBumpBase (E := E)).contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.smul contDiff_id)

private lemma hasCompactSupport_radBump [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radBump R (E := E)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R))
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hle : (radBumpBase (E := E)).rOut ≤ dist (R⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    change 2 ≤ R⁻¹ * ‖x‖; rw [inv_mul_eq_div, le_div_iff₀ hR]; linarith
  exact hx ((radBumpBase (E := E)).zero_of_le_dist hle)

private lemma gradient_radBump [CompleteSpace E] (R : ℝ) (x : E) :
    ∇ (radBump R) x = R⁻¹ • ∇ (radBumpBase (E := E) : E → ℝ) (R⁻¹ • x) := by
  let L : E →L[ℝ] E := R⁻¹ • ContinuousLinearMap.id ℝ E
  have hcomp : HasFDerivAt (radBump R)
      ((fderiv ℝ (radBumpBase (E := E) : E → ℝ) (R⁻¹ • x)).comp L) x := by
    unfold radBump
    exact (((radBumpBase (E := E)).contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
      (R⁻¹ • x)).hasFDerivAt.comp x L.hasFDerivAt
  have hcomp_eq : (fderiv ℝ (radBumpBase (E := E) : E → ℝ) (R⁻¹ • x)).comp L =
      R⁻¹ • fderiv ℝ (radBumpBase (E := E) : E → ℝ) (R⁻¹ • x) := by ext v; simp [L]
  rw [gradient, hcomp.fderiv, hcomp_eq, map_smul]; rfl

private lemma one_add_norm_mul_norm_gradient_radBump_le [CompleteSpace E] {Cζ : ℝ}
    (hCζ : ∀ y : E, ‖∇ (radBumpBase (E := E) : E → ℝ) y‖ ≤ Cζ) {R : ℝ} (hR : 1 ≤ R) (x : E) :
    (1 + ‖x‖) * ‖∇ (radBump R) x‖ ≤ 3 * max Cζ 0 := by
  have hRpos : 0 < R := by linarith
  by_cases hx : ‖x‖ ≤ 2 * R
  · rw [gradient_radBump, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
    have h1 : (1 + ‖x‖) * R⁻¹ ≤ 3 := by rw [mul_inv_le_iff₀ hRpos]; linarith
    calc (1 + ‖x‖) * (R⁻¹ * ‖∇ (radBumpBase (E := E) : E → ℝ) (R⁻¹ • x)‖)
        = ((1 + ‖x‖) * R⁻¹) * ‖∇ (radBumpBase (E := E) : E → ℝ) (R⁻¹ • x)‖ := by ring
      _ ≤ 3 * max Cζ 0 :=
          mul_le_mul h1 ((hCζ _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · push Not at hx
    have hnt : R⁻¹ • x ∉ tsupport (radBumpBase (E := E) : E → ℝ) := fun hmem ↦ by
      have hsub : tsupport (radBumpBase (E := E) : E → ℝ) ⊆ Metric.closedBall 0 2 := by
        rw [tsupport, (radBumpBase (E := E)).support_eq]
        exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      have hle := hsub hmem
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), inv_mul_eq_div, div_le_iff₀ hRpos] at hle
      linarith
    have h0 : ∇ (radBump R) x = 0 := by
      rw [gradient_radBump]
      have hf0 : fderiv ℝ (radBumpBase (E := E) : E → ℝ) (R⁻¹ • x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hnt (tsupport_fderiv_subset ℝ h)
      simp [gradient, hf0]
    rw [h0, norm_zero, mul_zero]; positivity

end RadBumpGeom

private lemma ae_slice_nonneg_memLp_top {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {T : ℝ} {v : ℝ × E → ℝ}
    (hv : MemLp v ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hv_nn : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, 0 ≤ v p) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x ↦ v (t, x)) μ ∧
        (∀ᵐ x ∂μ, ‖v (t, x)‖ ≤ (eLpNorm v ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal) ∧
        (∀ᵐ x ∂μ, 0 ≤ v (t, x)) := by
  have hm := hv.aestronglyMeasurable
  filter_upwards [Measure.ae_ae_of_ae_prod hm.ae_eq_mk,
    Measure.ae_ae_of_ae_prod (ae_norm_le_eLpNorm_top hv),
    Measure.ae_ae_of_ae_prod hv_nn] with t ht1 ht2 ht3
  exact ⟨⟨fun x ↦ hm.mk v (t, x),
    hm.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht1⟩, ht2, ht3⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_japWeight {μ : Measure E} [μ.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (japWeight ε) μ := by
  have hnr : (Module.finrank ℝ E : ℝ) < 2 * japExp E := by unfold japExp; linarith
  have hbase : Integrable (fun x : E ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(2 * japExp E) / 2)) μ :=
    integrable_rpow_neg_one_add_norm_sq hnr
  refine (hbase.const_mul (ε ^ (-japExp E))).mono'
    (contDiff_japWeight hε).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (japWeight_pos hε x).le]
  have hge : ε * (1 + ‖x‖ ^ 2) ≤ 1 + ε * ‖x‖ ^ 2 := by nlinarith
  calc japWeight ε x
      = (1 + ε * ‖x‖ ^ 2) ^ (-japExp E) := rfl
    _ ≤ (ε * (1 + ‖x‖ ^ 2)) ^ (-japExp E) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr (japExp_pos (E := E)).le)
    _ = ε ^ (-japExp E) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(2 * japExp E) / 2) := by
        rw [Real.mul_rpow hε.le (by positivity)]
        congr 2; ring

private lemma nonneg_weak_weighted_gronwall {μ : Measure E} [μ.IsAddHaarMeasure]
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
    (hv₀ : MemLp v₀ ∞ μ) (hv : MemLp v ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hv_nn : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, 0 ≤ v p)
    (hweak : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, v₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫ x, v (t, x) * japWeight ε x ∂μ ≤
        (∫ x, v₀ x * japWeight ε x ∂μ) *
          Real.exp (∫ s in Ioo 0 t, (4 * japExp E * M s + D s)) := by
  have hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ) :=
    fun K hK ↦ integrableOn_drift_of_growth_bound hb_meas hM_int hb_growth hK
  have hM_nn := ae_nonneg_of_growth_bound hb_growth
  have hD_nn := ae_nonneg_of_div_bound hdiv_bound
  set V := (eLpNorm v ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  set V₀ := (eLpNorm v₀ ∞ μ).toReal
  have hω_int : Integrable (japWeight ε) μ := integrable_japWeight hε hε1
  have hω_cd : ContDiff ℝ (⊤ : ℕ∞) (japWeight ε (E := E)) := contDiff_japWeight hε
  obtain ⟨Cζ, hCζ⟩ :=
    (HasCompactSupport.of_support_subset_isCompact (radBumpBase (E := E)).hasCompactSupport
      fun x hx ↦ by
        by_contra h
        exact hx (by simp [image_eq_zero_of_notMem_tsupport
          fun hm ↦ h (tsupport_fderiv_subset ℝ hm)])).exists_bound_of_continuous
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (((radBumpBase (E := E)).contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)))
  set C_all : ℝ := 3 * max Cζ 0 + 4 * japExp E
  set χ : ℕ → E → ℝ := fun n x ↦ radBump ((n : ℝ) + 1) x * japWeight ε x
  have hχ_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (χ n) := fun n ↦ (contDiff_radBump _).mul hω_cd
  have hχ_cs : ∀ n : ℕ, HasCompactSupport (χ n) := fun n ↦
    (hasCompactSupport_radBump (by positivity)).mul_right
  have hχ_grad : ∀ (n : ℕ) (x : E), ∇ (χ n) x =
      japWeight ε x • ∇ (radBump ((n : ℝ) + 1)) x +
        radBump ((n : ℝ) + 1) x • ∇ (japWeight ε) x := fun n x ↦ by
    have h1 := ((contDiff_radBump ((n : ℝ) + 1)).differentiable (by simp) x).hasFDerivAt
    have h2 := (hω_cd.differentiable (by simp) x).hasFDerivAt
    have h3 : HasFDerivAt (χ n)
        (radBump ((n : ℝ) + 1) x • fderiv ℝ (japWeight ε) x +
          japWeight ε x • fderiv ℝ (radBump ((n : ℝ) + 1)) x) x := h1.mul h2
    rw [gradient, h3.fderiv, map_add, map_smul, map_smul, add_comm]; rfl
  have hχ_grad_le : ∀ (n : ℕ) (x : E),
      (1 + ‖x‖) * ‖∇ (χ n) x‖ ≤ C_all * japWeight ε x := fun n x ↦ by
    have hR1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := one_add_norm_mul_norm_gradient_radBump_le hCζ hR1 x
    have h2 := one_add_norm_mul_norm_gradient_japWeight_le hε hε1 x
    have htri : ‖∇ (χ n) x‖ ≤ japWeight ε x * ‖∇ (radBump ((n : ℝ) + 1)) x‖ +
        1 * ‖∇ (japWeight ε) x‖ := by
      rw [hχ_grad n x]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (japWeight_pos hε x).le]
      · rw [norm_smul, Real.norm_of_nonneg (radBump_nonneg _ x)]
        exact mul_le_mul_of_nonneg_right (radBump_le_one _ x) (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 + ‖x‖)
    have hω_nn := (japWeight_pos hε x).le
    nlinarith
  have hχ_lim : ∀ x : E, Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 (japWeight ε x)) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div, div_le_one hpos]
      have hc : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
      linarith
    simp [χ, radBump_eq_one_of_norm_le hle]
  have hχ_grad_lim : ∀ x : E, Tendsto (fun n : ℕ ↦ ∇ (χ n) x) atTop (𝓝 (∇ (japWeight ε) x)) :=
    fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : ‖((n : ℝ) + 1)⁻¹ • x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_eq_div, div_lt_one hpos]
        have hc : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
        linarith
      have h1 : radBump ((n : ℝ) + 1) x = 1 := radBump_eq_one_of_norm_le hlt.le
      have h0 : ∇ (radBump ((n : ℝ) + 1)) x = 0 := by
        rw [gradient_radBump]
        have hev : (radBumpBase (E := E) : E → ℝ) =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] (fun _ ↦ (1 : ℝ)) :=
          (radBumpBase (E := E)).eventuallyEq_one_of_mem_ball (by
            change dist (((n : ℝ) + 1)⁻¹ • x) 0 < 1; rwa [dist_zero_right])
        have hf0 : fderiv ℝ (radBumpBase (E := E) : E → ℝ) (((n : ℝ) + 1)⁻¹ • x) = 0 := by
          simp [hev.fderiv_eq]
        simp [gradient, hf0]
      simp [hχ_grad n x, h1, h0]
  have hv_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x ↦ v (t, x)) μ ∧ (∀ᵐ x ∂μ, ‖v (t, x)‖ ≤ V) ∧
        (∀ᵐ x ∂μ, 0 ≤ v (t, x)) := ae_slice_nonneg_memLp_top hv hv_nn
  have hfield_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x ∂μ, ‖b (t, x)‖ ≤ M t * (1 + ‖x‖)) ∧
        (∀ᵐ x ∂μ, |LinearMap.trace ℝ E (Db (t, x))| ≤ D t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hb_growth,
      Measure.ae_ae_of_ae_prod hdiv_bound] with t htb htd
    exact ⟨htb, htd.mono fun x hx ↦ by simpa [TauCeti.traceCLM_apply] using hx⟩
  have htr_prod : AEStronglyMeasurable (fun p : ℝ × E ↦ LinearMap.trace ℝ E (Db p))
      ((volume.restrict (Ioo 0 T)).prod μ) := by
    simp_rw [← TauCeti.traceCLM_apply]
    exact (TauCeti.traceCLM ℝ E).continuous.comp_aestronglyMeasurable hDb_meas
  have hb_sl : ∀ᵐ s ∂volume.restrict (Ioo 0 T), AEStronglyMeasurable (fun x ↦ b (s, x)) μ :=
    (Measure.ae_ae_of_ae_prod hb_meas.ae_eq_mk).mono fun s hs ↦
      ⟨fun x ↦ hb_meas.mk b (s, x),
        hb_meas.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hs⟩
  have htr_sl : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x ↦ LinearMap.trace ℝ E (Db (s, x))) μ :=
    (Measure.ae_ae_of_ae_prod htr_prod.ae_eq_mk).mono fun s hs ↦
      ⟨fun x ↦ htr_prod.mk _ (s, x),
        htr_prod.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hs⟩
  have hterm_le : ∀ (n : ℕ) (s : ℝ) (x : E), 0 ≤ M s → 0 ≤ D s → ‖v (s, x)‖ ≤ V →
      ‖b (s, x)‖ ≤ M s * (1 + ‖x‖) → |LinearMap.trace ℝ E (Db (s, x))| ≤ D s →
      ‖v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ + LinearMap.trace ℝ E (Db (s, x)) * χ n x)‖ ≤
        V * (C_all * M s + D s) * japWeight ε x := fun n s x hsM hsD hxv hxb hxd ↦ by
    rw [norm_mul]
    have ha : ‖⟪b (s, x), ∇ (χ n) x⟫_ℝ‖ ≤ C_all * M s * japWeight ε x := by
      calc ‖⟪b (s, x), ∇ (χ n) x⟫_ℝ‖
          ≤ ‖b (s, x)‖ * ‖∇ (χ n) x‖ := norm_inner_le_norm _ _
        _ ≤ (M s * (1 + ‖x‖)) * ‖∇ (χ n) x‖ := mul_le_mul_of_nonneg_right hxb (norm_nonneg _)
        _ = M s * ((1 + ‖x‖) * ‖∇ (χ n) x‖) := by ring
        _ ≤ M s * (C_all * japWeight ε x) := mul_le_mul_of_nonneg_left (hχ_grad_le n x) hsM
        _ = C_all * M s * japWeight ε x := by ring
    have hb' : ‖LinearMap.trace ℝ E (Db (s, x)) * χ n x‖ ≤ D s * japWeight ε x := by
      rw [norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (radBump_nonneg _ x) (japWeight_pos hε x).le)]
      calc |LinearMap.trace ℝ E (Db (s, x))| * (radBump ((n : ℝ) + 1) x * japWeight ε x)
          ≤ D s * (1 * japWeight ε x) :=
            mul_le_mul hxd
              (mul_le_mul_of_nonneg_right (radBump_le_one _ x) (japWeight_pos hε x).le)
              (mul_nonneg (radBump_nonneg _ x) (japWeight_pos hε x).le) hsD
        _ = D s * japWeight ε x := by ring
    have h1 : ‖⟪b (s, x), ∇ (χ n) x⟫_ℝ + LinearMap.trace ℝ E (Db (s, x)) * χ n x‖ ≤
        (C_all * M s + D s) * japWeight ε x :=
      (norm_add_le _ _).trans (by linarith)
    calc ‖v (s, x)‖ * ‖⟪b (s, x), ∇ (χ n) x⟫_ℝ + LinearMap.trace ℝ E (Db (s, x)) * χ n x‖
        ≤ V * ((C_all * M s + D s) * japWeight ε x) :=
          mul_le_mul hxv h1 (norm_nonneg _) ENNReal.toReal_nonneg
      _ = V * (C_all * M s + D s) * japWeight ε x := by ring
  set y : ℝ → ℝ := fun t ↦ ∫ x, v (t, x) * japWeight ε x ∂μ
  set k : ℝ → ℝ := fun s ↦ 4 * japExp E * M s + D s
  have hy_lim_sl : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Tendsto (fun n : ℕ ↦ ∫ x, v (s, x) * χ n x ∂μ) atTop (𝓝 (y s)) := by
    filter_upwards [hv_slice] with s ⟨hsvm, hsvb, _⟩
    refine tendsto_integral_of_dominated_convergence (fun x ↦ V * japWeight ε x)
      (fun n ↦ hsvm.mul (hχ_cd n).continuous.aestronglyMeasurable)
      (hω_int.const_mul V) (fun n ↦ ?_) (ae_of_all _ fun x ↦ (hχ_lim x).const_mul (v (s, x)))
    filter_upwards [hsvb] with x hx
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (radBump_nonneg _ x) (japWeight_pos hε x).le)]
    calc ‖v (s, x)‖ * (radBump ((n : ℝ) + 1) x * japWeight ε x)
        ≤ V * (1 * japWeight ε x) :=
          mul_le_mul hx (mul_le_mul_of_nonneg_right (radBump_le_one _ x) (japWeight_pos hε x).le)
            (mul_nonneg (radBump_nonneg _ x) (japWeight_pos hε x).le) ENNReal.toReal_nonneg
      _ = V * japWeight ε x := by ring
  have hy_meas : AEStronglyMeasurable y (volume.restrict (Ioo 0 T)) := by
    have hvn : ∀ n : ℕ, AEStronglyMeasurable (fun s ↦ ∫ x, v (s, x) * χ n x ∂μ)
        (volume.restrict (Ioo 0 T)) := fun n ↦ by
      set Kn := tsupport (χ n)
      have hK_eq : ∀ s, (∫ x, v (s, x) * χ n x ∂μ) = ∫ x in Kn, v (s, x) * χ n x ∂μ :=
        fun s ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).symm
      simp_rw [hK_eq]
      exact ((hv.aestronglyMeasurable.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).mul
        ((hχ_cd n).continuous.comp continuous_snd).aestronglyMeasurable).integral_prod_right'
    exact aestronglyMeasurable_of_tendsto_ae atTop hvn hy_lim_sl
  have hy_norm_le : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖y s‖ ≤ V * ∫ x, japWeight ε x ∂μ := by
    filter_upwards [hv_slice] with s ⟨hsvm, hsvb, _⟩
    rw [← integral_const_mul]
    have hi_s : Integrable (fun x ↦ v (s, x) * japWeight ε x) μ := by
      refine (hω_int.const_mul V).mono' (hsvm.mul hω_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [hsvb] with x hx
      rw [norm_mul, Real.norm_of_nonneg (japWeight_pos hε x).le]
      exact mul_le_mul_of_nonneg_right hx (japWeight_pos hε x).le
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi_s.norm
      (hω_int.const_mul V) ?_)
    filter_upwards [hsvb] with x hx
    rw [norm_mul, Real.norm_of_nonneg (japWeight_pos hε x).le]
    exact mul_le_mul_of_nonneg_right hx (japWeight_pos hε x).le
  have hk_int : IntegrableOn k (Ioo 0 T) volume := (hM_int.const_mul (4 * japExp E)).add hD_int
  have hk_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t := by
    filter_upwards [hM_nn, hD_nn] with t htM htD
    have := (japExp_pos (E := E)).le; dsimp only [k]; positivity
  have hky_int : IntegrableOn (fun s ↦ k s * y s) (Ioo 0 T) volume := by
    refine (hk_int.norm.const_mul (V * ∫ x, japWeight ε x ∂μ)).mono'
      (hk_int.aestronglyMeasurable.mul hy_meas) ?_
    filter_upwards [hy_norm_le] with s hs
    rw [norm_mul, mul_comm (V * ∫ x, japWeight ε x ∂μ)]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hid_all : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ,
      ∫ x, v (t, x) * χ n x ∂μ =
        ∫ x, v₀ x * χ n x ∂μ +
          ∫ s in Ioo 0 t,
            (∫ x, v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
              LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ) :=
    ae_all_iff.mpr fun n ↦ weak_transport_time_slice_identity hT hb_int hDb_int hv hweak
      (hχ_cd n) (hχ_cs n)
  have hinit_lim : Tendsto (fun n : ℕ ↦ ∫ x, v₀ x * χ n x ∂μ) atTop
      (𝓝 (∫ x, v₀ x * japWeight ε x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ V₀ * japWeight ε x)
      (fun n ↦ hv₀.aestronglyMeasurable.mul (hχ_cd n).continuous.aestronglyMeasurable)
      (hω_int.const_mul V₀) (fun n ↦ ?_) (ae_of_all _ fun x ↦ (hχ_lim x).const_mul (v₀ x))
    filter_upwards [ae_norm_le_eLpNorm_top hv₀] with x hx
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (radBump_nonneg _ x) (japWeight_pos hε x).le)]
    calc ‖v₀ x‖ * (radBump ((n : ℝ) + 1) x * japWeight ε x)
        ≤ V₀ * (1 * japWeight ε x) :=
          mul_le_mul hx (mul_le_mul_of_nonneg_right (radBump_le_one _ x) (japWeight_pos hε x).le)
            (mul_nonneg (radBump_nonneg _ x) (japWeight_pos hε x).le) ENNReal.toReal_nonneg
      _ = V₀ * japWeight ε x := by ring
  have hsp_lim_T : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Tendsto (fun n : ℕ ↦ ∫ x, v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ)
        atTop
        (𝓝 (∫ x, v (s, x) * (⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (s, x)) * japWeight ε x) ∂μ)) := by
    filter_upwards [hv_slice, hfield_slice, hb_sl, htr_sl, hM_nn, hD_nn] with s
      ⟨hsvm, hsvb, _⟩ ⟨hsb, hsd⟩ hsb_m hsd_m hsM hsD
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ V * (C_all * M s + D s) * japWeight ε x)
      (fun n ↦ hsvm.mul ((continuous_inner.comp_aestronglyMeasurable
        (hsb_m.prodMk ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hχ_cd n).continuous_fderiv (by simp))).aestronglyMeasurable)).add
        (hsd_m.mul (hχ_cd n).continuous.aestronglyMeasurable)))
      (hω_int.const_mul (V * (C_all * M s + D s))) (fun n ↦ ?_) ?_
    · filter_upwards [hsvb, hsb, hsd] with x hxv hxb hxd
      exact hterm_le n s x hsM hsD hxv hxb hxd
    · refine ae_of_all _ fun x ↦
        (((continuous_inner.tendsto _).comp
          (tendsto_const_nhds.prodMk_nhds (hχ_grad_lim x))).add
          ((hχ_lim x).const_mul _)).const_mul _
  have hsp_meas_T : ∀ n : ℕ, AEStronglyMeasurable (fun s ↦ ∫ x, v (s, x) *
      (⟪b (s, x), ∇ (χ n) x⟫_ℝ + LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ)
      (volume.restrict (Ioo 0 T)) := fun n ↦ by
    set Kn := tsupport (χ n)
    have hK_eq : ∀ s, (∫ x, v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ) =
        ∫ x in Kn, v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ := fun s ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : χ n x = 0 := image_eq_zero_of_notMem_tsupport hx
        have h0' : ∇ (χ n) x = 0 := by
          simp [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
        simp [h0, h0']).symm
    simp_rw [hK_eq]
    have hm_prod : AEStronglyMeasurable (fun p : ℝ × E ↦ v p * (⟪b p, ∇ (χ n) p.2⟫_ℝ +
        LinearMap.trace ℝ E (Db p) * χ n p.2))
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict Kn)) :=
      (hv.aestronglyMeasurable.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).mul
        ((continuous_inner.comp_aestronglyMeasurable
          ((hb_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).prodMk
            (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
              ((hχ_cd n).continuous_fderiv (by simp))).comp
              continuous_snd).aestronglyMeasurable)).add
          ((htr_prod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).mul
            ((hχ_cd n).continuous.comp continuous_snd).aestronglyMeasurable))
    exact hm_prod.integral_prod_right'
  have hsp_bound_T : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖∫ x, v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
        LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ‖ ≤
        V * (C_all * M s + D s) * ∫ x, japWeight ε x ∂μ := fun n ↦ by
    filter_upwards [hv_slice, hfield_slice, hM_nn, hD_nn] with s ⟨_, hsvb, _⟩ ⟨hsb, hsd⟩ hsM hsD
    rw [← integral_const_mul]
    by_cases hi : Integrable (fun x ↦ v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
        LinearMap.trace ℝ E (Db (s, x)) * χ n x)) μ
    · refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm
        (hω_int.const_mul _) ?_)
      filter_upwards [hsvb, hsb, hsd] with x hxv hxb hxd
      exact hterm_le n s x hsM hsD hxv hxb hxd
    · rw [integral_undef hi, norm_zero]
      have h1 : 0 ≤ V * (C_all * M s + D s) := by
        have hCnn : 0 ≤ C_all := by have := (japExp_pos (E := E)).le; positivity
        have hVnn : 0 ≤ V := ENNReal.toReal_nonneg
        positivity
      exact integral_nonneg fun x ↦ mul_nonneg h1 (japWeight_pos hε x).le
  have hdom_T : IntegrableOn (fun s ↦ V * (C_all * M s + D s) * ∫ x, japWeight ε x ∂μ)
      (Ioo 0 T) volume := (((hM_int.const_mul C_all).add hD_int).const_mul V).mul_const _
  have hgron : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      y t ≤ (∫ x, v₀ x * japWeight ε x ∂μ) + ∫ s in Ioo 0 t, k s * y s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hid_all, hy_lim_sl] with t ht htid hlhs_lim
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have hsp_lim := ae_restrict_of_ae_restrict_of_subset hsub hsp_lim_T
    have hsp_int_n : ∀ n : ℕ, AEStronglyMeasurable (fun s ↦ ∫ x, v (s, x) *
        (⟪b (s, x), ∇ (χ n) x⟫_ℝ + LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ)
        (volume.restrict (Ioo 0 t)) := fun n ↦
      (hsp_meas_T n).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hsp_bound : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        ‖∫ x, v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ‖ ≤
          V * (C_all * M s + D s) * ∫ x, japWeight ε x ∂μ := fun n ↦
      ae_restrict_of_ae_restrict_of_subset hsub (hsp_bound_T n)
    have hdom_s : Integrable (fun s ↦ V * (C_all * M s + D s) * ∫ x, japWeight ε x ∂μ)
        (volume.restrict (Ioo 0 t)) := hdom_T.mono_set hsub
    have hrhs_lim : Tendsto (fun n : ℕ ↦ ∫ s in Ioo 0 t,
          ∫ x, v (s, x) * (⟪b (s, x), ∇ (χ n) x⟫_ℝ +
            LinearMap.trace ℝ E (Db (s, x)) * χ n x) ∂μ)
        atTop
        (𝓝 (∫ s in Ioo 0 t, ∫ x, v (s, x) * (⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (s, x)) * japWeight ε x) ∂μ)) :=
      tendsto_integral_of_dominated_convergence _ hsp_int_n hdom_s hsp_bound hsp_lim
    have heq_t : y t = (∫ x, v₀ x * japWeight ε x ∂μ) +
        ∫ s in Ioo 0 t, ∫ x, v (s, x) * (⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (s, x)) * japWeight ε x) ∂μ :=
      tendsto_nhds_unique (hlhs_lim.congr fun n ↦ htid n) (hinit_lim.add hrhs_lim)
    rw [heq_t]
    refine add_le_add le_rfl ?_
    have hlim_int : IntegrableOn (fun s ↦ ∫ x, v (s, x) * (⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ +
        LinearMap.trace ℝ E (Db (s, x)) * japWeight ε x) ∂μ) (Ioo 0 t) volume := by
      refine hdom_s.mono' (aestronglyMeasurable_of_tendsto_ae atTop hsp_int_n hsp_lim) ?_
      filter_upwards [hsp_lim, ae_all_iff.mpr hsp_bound] with s hsl hsle
      exact le_of_tendsto hsl.norm (Eventually.of_forall fun n ↦ hsle n)
    refine integral_mono_ae hlim_int (hky_int.mono_set hsub) ?_
    refine ae_restrict_of_ae_restrict_of_subset hsub ?_
    filter_upwards [hv_slice, hfield_slice, hM_nn, hD_nn] with s ⟨hsvm, hsvb, hsvnn⟩ ⟨hsb, hsd⟩
      hsM hsD
    have hi_y : Integrable (fun x ↦ v (s, x) * japWeight ε x) μ := by
      refine (hω_int.const_mul V).mono' (hsvm.mul hω_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [hsvb] with x hx
      rw [norm_mul, Real.norm_of_nonneg (japWeight_pos hε x).le]
      exact mul_le_mul_of_nonneg_right hx (japWeight_pos hε x).le
    rw [← integral_const_mul]
    by_cases hi_lhs : Integrable (fun x ↦ v (s, x) * (⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ +
        LinearMap.trace ℝ E (Db (s, x)) * japWeight ε x)) μ
    · refine integral_mono_ae hi_lhs (hi_y.const_mul (k s)) ?_
      filter_upwards [hsvnn, hsb, hsd] with x hxnn hxb hxd
      have ha : ⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ ≤ 4 * japExp E * M s * japWeight ε x := by
        calc ⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ
            ≤ ‖⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ‖ := le_abs_self _
          _ ≤ ‖b (s, x)‖ * ‖∇ (japWeight ε) x‖ := norm_inner_le_norm _ _
          _ ≤ (M s * (1 + ‖x‖)) * ‖∇ (japWeight ε) x‖ :=
              mul_le_mul_of_nonneg_right hxb (norm_nonneg _)
          _ = M s * ((1 + ‖x‖) * ‖∇ (japWeight ε) x‖) := by ring
          _ ≤ M s * (4 * japExp E * japWeight ε x) :=
              mul_le_mul_of_nonneg_left
                (one_add_norm_mul_norm_gradient_japWeight_le hε hε1 x) hsM
          _ = 4 * japExp E * M s * japWeight ε x := by ring
      have hb' : LinearMap.trace ℝ E (Db (s, x)) * japWeight ε x ≤ D s * japWeight ε x :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hxd) (japWeight_pos hε x).le
      calc v (s, x) * (⟪b (s, x), ∇ (japWeight ε) x⟫_ℝ +
              LinearMap.trace ℝ E (Db (s, x)) * japWeight ε x)
          ≤ v (s, x) * ((4 * japExp E * M s + D s) * japWeight ε x) :=
            mul_le_mul_of_nonneg_left (by linarith) hxnn
        _ = k s * (v (s, x) * japWeight ε x) := by dsimp only [k]; ring
    · rw [integral_undef hi_lhs]
      have hk_nn' : 0 ≤ k s := by have := (japExp_pos (E := E)).le; dsimp only [k]; positivity
      exact integral_nonneg_of_ae (hsvnn.mono fun x hx ↦
        mul_nonneg hk_nn' (mul_nonneg hx (japWeight_pos hε x).le))
  exact ae_le_mul_exp_of_integral_gronwall hT hy_meas ⟨_, hy_norm_le⟩ hk_int hk_nn hgron

/-- **Pass-1 uniform global $L^1$ bound**: every nonnegative bounded weak transport solution
with $v_0 \in L^1(\mu)$ satisfies a uniform spatial $L^1$ bound on $(0, T)$. -/
theorem nonneg_weak_global_L1_bound {μ : Measure E} [μ.IsAddHaarMeasure]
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
    ∃ C_glob : ℝ, 0 ≤ C_glob ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Integrable (fun x ↦ v (t, x)) μ ∧ ∫ x, v (t, x) ∂μ ≤ C_glob := by
  have hM_nn := ae_nonneg_of_growth_bound hb_growth
  have hD_nn := ae_nonneg_of_div_bound hdiv_bound
  set k : ℝ → ℝ := fun s ↦ 4 * japExp E * M s + D s
  have hk_int : IntegrableOn k (Ioo 0 T) volume := (hM_int.const_mul (4 * japExp E)).add hD_int
  have hk_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ k s := by
    filter_upwards [hM_nn, hD_nn] with s hsM hsD
    have := (japExp_pos (E := E)).le; dsimp only [k]; positivity
  set C_glob : ℝ := (∫ x, v₀ x ∂μ) * Real.exp (∫ s in Ioo 0 T, k s)
  have hC_nn : 0 ≤ C_glob :=
    mul_nonneg (integral_nonneg_of_ae hv₀_nn) (Real.exp_pos _).le
  refine ⟨C_glob, hC_nn, ?_⟩
  set ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_le1 : ∀ n, ε n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hwt_all : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ,
      ∫ x, v (t, x) * japWeight (ε n) x ∂μ ≤
        (∫ x, v₀ x * japWeight (ε n) x ∂μ) * Real.exp (∫ s in Ioo 0 t, k s) :=
    ae_all_iff.mpr fun n ↦
      nonneg_weak_weighted_gronwall hT hb_meas hDb_meas hDb_int hM_int hb_growth hD_int hdiv_bound
        hv₀ hv hv_nn hweak (hε_pos n) (hε_le1 n)
  set V := (eLpNorm v ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  have hv_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x ↦ v (t, x)) μ ∧ (∀ᵐ x ∂μ, ‖v (t, x)‖ ≤ V) ∧
        (∀ᵐ x ∂μ, 0 ≤ v (t, x)) := ae_slice_nonneg_memLp_top hv hv_nn
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hwt_all, hv_slice] with t ht htn
    ⟨hvm, hvb, hvnn⟩
  have hk_mono : ∫ s in Ioo 0 t, k s ≤ ∫ s in Ioo 0 T, k s :=
    setIntegral_mono_set hk_int hk_nn (Eventually.of_forall (Ioo_subset_Ioo_right ht.2.le))
  have hlim_pt : ∀ x : E, Tendsto (fun n : ℕ ↦ ENNReal.ofReal (v (t, x) * japWeight (ε n) x))
      atTop (𝓝 (ENNReal.ofReal (v (t, x)))) := fun x ↦ by
    have hω : Tendsto (fun n : ℕ ↦ japWeight (ε n) x) atTop (𝓝 1) := by
      unfold japWeight
      have h1 : Tendsto (fun n : ℕ ↦ 1 + ε n * ‖x‖ ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hε_lim.mul_const (‖x‖ ^ 2))
      simpa using h1.rpow_const (Or.inl one_ne_zero)
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp (hω.const_mul (v (t, x)))
  have hlint_le : ∫⁻ x, ENNReal.ofReal (v (t, x)) ∂μ ≤ ENNReal.ofReal C_glob := by
    have hfatou := lintegral_liminf_le' (μ := μ) (u := atTop)
      (f := fun n x ↦ ENNReal.ofReal (v (t, x) * japWeight (ε n) x))
      (fun n ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hvm.mul (contDiff_japWeight (hε_pos n)).continuous.aestronglyMeasurable).aemeasurable)
    have hliminf_eq : (fun x ↦ liminf (fun n ↦ ENNReal.ofReal (v (t, x) * japWeight (ε n) x))
        atTop) = fun x ↦ ENNReal.ofReal (v (t, x)) :=
      funext fun x ↦ (hlim_pt x).liminf_eq
    rw [hliminf_eq] at hfatou
    refine hfatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
    have hi_n : Integrable (fun x ↦ v (t, x) * japWeight (ε n) x) μ := by
      refine ((integrable_japWeight (hε_pos n) (hε_le1 n)).const_mul V).mono'
        (hvm.mul (contDiff_japWeight (hε_pos n)).continuous.aestronglyMeasurable) ?_
      filter_upwards [hvb] with x hx
      rw [norm_mul, Real.norm_of_nonneg (japWeight_pos (hε_pos n) x).le]
      exact mul_le_mul_of_nonneg_right hx (japWeight_pos (hε_pos n) x).le
    rw [← ofReal_integral_eq_lintegral_ofReal hi_n
      (hvnn.mono fun x hx ↦ mul_nonneg hx (japWeight_pos (hε_pos n) x).le)]
    refine ENNReal.ofReal_le_ofReal ((htn n).trans ?_)
    have h0_le : ∫ x, v₀ x * japWeight (ε n) x ∂μ ≤ ∫ x, v₀ x ∂μ := by
      have hi0 : Integrable (fun x ↦ v₀ x * japWeight (ε n) x) μ := by
        refine hv₀_int.norm.mono'
          (hv₀.aestronglyMeasurable.mul
            (contDiff_japWeight (hε_pos n)).continuous.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (japWeight_pos (hε_pos n) x).le]
        exact mul_le_of_le_one_right (norm_nonneg _) (japWeight_le_one (hε_pos n) x)
      refine integral_mono_ae hi0 hv₀_int ?_
      filter_upwards [hv₀_nn] with x hx
      exact mul_le_of_le_one_right hx (japWeight_le_one (hε_pos n) x)
    exact mul_le_mul h0_le (Real.exp_le_exp.mpr hk_mono) (Real.exp_pos _).le
      (integral_nonneg_of_ae hv₀_nn)
  have hint_t : Integrable (fun x ↦ v (t, x)) μ := by
    refine ⟨hvm, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x, ‖v (t, x)‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (v (t, x)) ∂μ :=
      lintegral_congr_ae (hvnn.mono fun x hx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal hx])
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_t, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t hvnn] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hlint_le

/-- **Zero-initial-data vanishing**: every nonnegative bounded weak transport solution whose
initial datum vanishes $\mu$-a.e. vanishes $\mu$-a.e. at a.e. time slice $t \in (0, T)$. -/
theorem nonneg_weak_ae_zero_of_init_ae_zero {μ : Measure E} [μ.IsAddHaarMeasure]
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
    (hv₀ : MemLp v₀ ∞ μ) (hv : MemLp v ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hv₀_zero : ∀ᵐ x ∂μ, v₀ x = 0)
    (hv_nn : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, 0 ≤ v p)
    (hweak : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, v p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, v₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂μ, v (t, x) = 0 := by
  have hwt1 := nonneg_weak_weighted_gronwall hT hb_meas hDb_meas hDb_int hM_int hb_growth hD_int
    hdiv_bound hv₀ hv hv_nn hweak zero_lt_one le_rfl
  have hinit0 : ∫ x, v₀ x * japWeight 1 x ∂μ = 0 :=
    integral_eq_zero_of_ae (hv₀_zero.mono fun x hx ↦ by simp [hx])
  set V := (eLpNorm v ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  have hv_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x ↦ v (t, x)) μ ∧ (∀ᵐ x ∂μ, ‖v (t, x)‖ ≤ V) ∧
        (∀ᵐ x ∂μ, 0 ≤ v (t, x)) := ae_slice_nonneg_memLp_top hv hv_nn
  filter_upwards [hv_slice, hwt1] with t ⟨hvm, hvb, hvnn⟩ ht_le
  rw [hinit0, zero_mul] at ht_le
  have hi_t : Integrable (fun x ↦ v (t, x) * japWeight 1 x) μ := by
    refine ((integrable_japWeight zero_lt_one le_rfl).const_mul V).mono'
      (hvm.mul (contDiff_japWeight zero_lt_one).continuous.aestronglyMeasurable) ?_
    filter_upwards [hvb] with x hx
    rw [norm_mul, Real.norm_of_nonneg (japWeight_pos zero_lt_one x).le]
    exact mul_le_mul_of_nonneg_right hx (japWeight_pos zero_lt_one x).le
  have hint_eq0 : ∫ x, v (t, x) * japWeight 1 x ∂μ = 0 :=
    le_antisymm ht_le
      (integral_nonneg_of_ae (hvnn.mono fun x hx ↦ mul_nonneg hx (japWeight_pos zero_lt_one x).le))
  have hae0 : (fun x ↦ v (t, x) * japWeight 1 x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (hvnn.mono fun x hx ↦ mul_nonneg hx (japWeight_pos zero_lt_one x).le) hi_t).mp hint_eq0
  filter_upwards [hae0] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (japWeight_pos zero_lt_one x).ne'

end Pass1JapaneseBracket

end MeasureTheory
