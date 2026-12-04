module

public import PaperLib.Probability.JumpDirichletHeatKernel.KilledSemigroupCompact
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Perron–Frobenius Ground State and Davies–Simon Intrinsic Ultracontractivity

Spectral analysis of the symmetric sub-Markov killed heat semigroup $(P_t^D)_{t > 0}$ on
$L^2(D)$ for any nonempty bounded connected open set $D \subseteq \mathbb{R}^d$ under
`ProbabilityTheory.IsIsotropicStableExitProcess`:

* Perron–Frobenius ground state $\varphi_1 \in C(D) \cap L^\infty(D) \cap L^2(D)$ with
  $\varphi_1 > 0$ everywhere on $D$, $\int_D \varphi_1^2 = 1$, simple top eigenvalue
  $\mu_1 = e^{-\lambda_1} \in (0, 1)$ ($\lambda_1 > 0$), $P_t^D \varphi_1 = e^{-\lambda_1 t}
  \varphi_1$ for all $t > 0$, and spectral gap $\mu_2 < \mu_1$ on $\varphi_1^\perp$.
* Davies–Simon intrinsic ultracontractivity reduction (`exists_groundState_and_iu_criterion`,
  `diag_le_sq_of_survivalProb_le`): diagonal domination $p_D(s, x, x) \le C(s)\,\varphi_1(x)^2$
  (or survival-probability domination $\mathrm{survivalProb}\,p_D\,D\,s\,x \le C(s)\,\varphi_1(x)$)
  implies `ProbabilityTheory.SatisfiesIntrinsicUltracontractivity` at every threshold $T > 0$ with
  eigenvalue `ProbabilityTheory.principalDirichletEigenvalue`.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

section GroundStateAndDaviesSimon

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private theorem killedL2_P1_ne_zero
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D)
    {P₁ : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D)}
    (hP1_coe : ∀ f : Lp ℝ 2 (volume.restrict D),
      (P₁ f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        fun x ↦ ∫ y in D, pD D 1 x y * f y) :
    P₁ ≠ 0 := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  intro h0
  have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict D) :=
    memLp_const 1
  let oneL2 : Lp ℝ 2 (volume.restrict D) := h1_mem.toLp (fun _ ↦ 1)
  have hone_ae : (oneL2 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] fun _ ↦ 1 :=
    MemLp.coeFn_toLp h1_mem
  have hinner0 : ⟪oneL2, P₁ oneL2⟫ = 0 := by rw [h0]; simp
  have hinner_pos : 0 < ⟪oneL2, P₁ oneL2⟫ := by
    rw [l2_inner_eq_setIntegral]
    have hae : (fun x ↦ oneL2 x * (P₁ oneL2) x) =ᵐ[volume.restrict D]
        fun x ↦ survivalProb (pD D) D 1 x volume := by
      filter_upwards [hone_ae, hP1_coe oneL2] with x hx1 hx2
      rw [hx1, hx2, one_mul, survivalProb_apply]
      exact integral_congr_ae (hone_ae.mono fun y hy ↦ by dsimp only; rw [hy, mul_one])
    rw [integral_congr_ae hae]
    have hsurv_int : IntegrableOn (fun x ↦ survivalProb (pD D) D 1 x volume) D volume :=
      (L2.integrable_inner (𝕜 := ℝ) oneL2 (P₁ oneL2)).congr
        (hae.mono fun x hx ↦ by simpa [mul_comm] using hx)
    have hsurv_pos : ∀ x ∈ D, 0 < survivalProb (pD D) D 1 x volume := fun x hx ↦ by
      rw [survivalProb_apply]
      refine setIntegral_pos_of_pos_on_pos_measure hD_open.measurableSet
        (hk.integrableOn one_pos x) (fun y _ ↦ hk.nonneg one_pos x y) ?_
      have hsupp : Function.support (fun y ↦ pD D 1 x y) ∩ D = D := by
        ext y
        simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        exact fun hy ↦ (pD_pos_of_isConnected hsys hD_open hD_conn one_pos hx hy).ne'
      rw [hsupp]; exact hD_open.measure_pos volume hD_ne
    refine setIntegral_pos_of_pos_on_pos_measure hD_open.measurableSet hsurv_int
      (fun x hx ↦ (hsurv_pos x hx).le) ?_
    have hsupp : Function.support (fun x ↦ survivalProb (pD D) D 1 x volume) ∩ D = D := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      exact fun hx ↦ (hsurv_pos x hx).ne'
    rw [hsupp]; exact hD_open.measure_pos volume hD_ne
  linarith

private theorem killedL2_abs_eig
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {P₁ : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D)}
    (hP1_coe : ∀ f : Lp ℝ 2 (volume.restrict D),
      (P₁ f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        fun x ↦ ∫ y in D, pD D 1 x y * f y)
    (hμ₁_pos : 0 < ‖P₁‖)
    (w : Lp ℝ 2 (volume.restrict D)) (hw : P₁ w = ‖P₁‖ • w) :
    P₁ ((Lp.memLp w).abs.toLp (fun x ↦ |w x|)) =
      ‖P₁‖ • ((Lp.memLp w).abs.toLp (fun x ↦ |w x|)) := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  set μ₁ : ℝ := ‖P₁‖
  let wa : Lp ℝ 2 (volume.restrict D) := (Lp.memLp w).abs.toLp (fun x ↦ |w x|)
  have hwa_ae : (wa : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] fun x ↦ |w x| :=
    MemLp.coeFn_toLp (Lp.memLp w).abs
  have hwa_norm : ‖wa‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [l2_norm_sq_eq_setIntegral, l2_norm_sq_eq_setIntegral]
    exact integral_congr_ae (hwa_ae.mono fun x hx ↦ by dsimp only; rw [hx, sq_abs])
  have hwa_ge : μ₁ * ‖w‖ ^ 2 ≤ ⟪wa, P₁ wa⟫ := by
    have hw_eq : μ₁ * ‖w‖ ^ 2 = ⟪w, P₁ w⟫ := by
      rw [hw, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hw_eq, l2_inner_eq_setIntegral, l2_inner_eq_setIntegral]
    have h1 : (∫ x in D, w x * (P₁ w) x) ≤ ∫ x in D, |w x| * |(P₁ w) x| := by
      refine setIntegral_mono_on (L2.integrable_inner (𝕜 := ℝ) w (P₁ w) |>.congr
        (ae_of_all _ fun x ↦ by simp [mul_comm]))
        ((L2.integrable_inner (𝕜 := ℝ) w (P₁ w)).norm.congr
          (ae_of_all _ fun x ↦ by simp [mul_comm]))
        hD_open.measurableSet fun x _ ↦ ?_
      rw [← abs_mul]; exact le_abs_self _
    have h2 : (∫ x in D, |w x| * |(P₁ w) x|) ≤ ∫ x in D, wa x * (P₁ wa) x := by
      refine setIntegral_mono_ae_restrict
        ((L2.integrable_inner (𝕜 := ℝ) w (P₁ w)).norm.congr
          (ae_of_all _ fun x ↦ by simp [mul_comm]))
        (L2.integrable_inner (𝕜 := ℝ) wa (P₁ wa) |>.congr
          (ae_of_all _ fun x ↦ by simp [mul_comm])) ?_
      filter_upwards [hwa_ae, hP1_coe w, hP1_coe wa] with x hxa hxw hxwa
      rw [hxa, hxw, hxwa]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∫ y in D, pD D 1 x y * w y|
          ≤ ∫ y in D, |pD D 1 x y * w y| := abs_integral_le_integral_abs
        _ = ∫ y in D, pD D 1 x y * wa y := by
            refine integral_congr_ae (hwa_ae.mono fun y hy ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (hk.nonneg one_pos x y), hy]
    exact h1.trans h2
  have hdiff0 : ‖P₁ wa - μ₁ • wa‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ₁_pos.le, mul_pow,
      inner_smul_right, real_inner_comm wa (P₁ wa)]
    have hPwa : ‖P₁ wa‖ ^ 2 ≤ μ₁ ^ 2 * ‖wa‖ ^ 2 := by
      have h1 := P₁.le_opNorm wa
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using h2
    nlinarith [hwa_norm, hwa_ge]
  have hnorm0 : ‖P₁ wa - μ₁ • wa‖ = 0 := by
    nlinarith [norm_nonneg (P₁ wa - μ₁ • wa)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private theorem killedL2_rep_pos
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D)
    {μ₁ : ℝ} (hμ₁_pos : 0 < μ₁)
    (w : Lp ℝ 2 (volume.restrict D)) (hw_ne : w ≠ 0)
    (hw_nn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ w x) :
    ∀ x ∈ D, 0 < μ₁⁻¹ * ∫ y in D, pD D 1 x y * w y := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  intro x hx
  refine mul_pos (inv_pos.mpr hμ₁_pos) ?_
  have hw_int : IntegrableOn w D volume := (Lp.memLp w).integrable one_le_two
  obtain ⟨M₁, _, hM₁_bd⟩ := hsys.exists_upperBound one_pos
  have hmul_int : IntegrableOn (fun y ↦ pD D 1 x y * w y) D volume := by
    have hm : Measurable (fun y ↦ pD D 1 x y) :=
      hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine (hw_int.norm.const_mul M₁).mono'
      (hm.aestronglyMeasurable.mul hw_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hk.nonneg one_pos x y)]
    exact mul_le_mul_of_nonneg_right
      ((hsys.killedFamily.le_ambient hD_open one_pos x y).trans (hM₁_bd x y)) (norm_nonneg _)
  have hnn_ae : 0 ≤ᵐ[volume.restrict D] fun y ↦ pD D 1 x y * w y :=
    hw_nn.mono fun y hy ↦ mul_nonneg (hk.nonneg one_pos x y) hy
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hmul_int]
  by_contra h0
  have hvol0 : volume (Function.support (fun y ↦ pD D 1 x y * w y) ∩ D) = 0 :=
    le_antisymm (not_lt.mp h0) bot_le
  have hsub : Function.support w ∩ D ⊆ Function.support (fun y ↦ pD D 1 x y * w y) ∩ D := by
    rintro y ⟨hyw, hyD⟩
    exact ⟨mul_ne_zero (pD_pos_of_isConnected hsys hD_open hD_conn one_pos hx hyD).ne' hyw, hyD⟩
  have hw_zero_ae : w =ᵐ[volume.restrict D] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hset : {y | ¬w y = (0 : EuclideanSpace ℝ (Fin d) → ℝ) y} ∩ D =
        Function.support w ∩ D := by
      ext y; simp [Function.mem_support]
    rw [Measure.restrict_apply' hD_open.measurableSet, hset]
    exact measure_mono_null hsub hvol0
  exact hw_ne (Lp.ext (hw_zero_ae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict D)).symm))

private theorem killedL2_top_eigenvalue_lt_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {μ₁ : ℝ}
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_int : IntegrableOn φ D volume) (hφ2_int : IntegrableOn (fun x ↦ φ x ^ 2) D volume)
    (hφ2_one : (∫ x in D, φ x ^ 2) = 1)
    (hφ_eig1 : ∀ x ∈ D, ∫ y in D, pD D 1 x y * φ y = μ₁ * φ x) :
    μ₁ < 1 := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨R, hR_sub⟩ := hD_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let z₀ : EuclideanSpace ℝ (Fin d) :=
    (max R 1 + 2) • EuclideanSpace.single ⟨0, hsys.one_le_dim⟩ 1
  have hball_sub_compl : Metric.ball z₀ 1 ⊆ Dᶜ := by
    intro w hw hwD
    have hwR : dist w 0 < R := hR_sub hwD
    have hz0_norm : ‖z₀‖ = max R 1 + 2 := by
      simp [z₀, norm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ max R 1 + 2)]
    have hdist_w : dist w z₀ < 1 := Metric.mem_ball.mp hw
    have htri : ‖z₀‖ ≤ ‖w‖ + dist w z₀ := by
      have h1 := norm_add_le (z₀ - w) w
      rw [sub_add_cancel] at h1
      rw [dist_eq_norm, norm_sub_rev]
      linarith
    rw [dist_zero_right] at hwR
    linarith [le_max_left R 1]
  have hp_pos_all : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < p 1 x y := fun x y ↦ by
    have h1 := pD_pos_of_isConnected hsys isOpen_univ isConnected_univ one_pos
      (mem_univ x) (mem_univ y)
    rwa [hsys.killedFamily.pD_univ] at h1
  have hsurv_lt1 : ∀ x ∈ D, survivalProb (pD D) D 1 x volume < 1 := fun x _ ↦ by
    have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
    have hball_pos : 0 < ∫ y in Metric.ball z₀ 1, p 1 x y := by
      refine setIntegral_pos_of_pos_on_pos_measure measurableSet_ball
        (hp_amb.integrableOn_set one_pos x _) (fun y _ ↦ (hp_pos_all x y).le) ?_
      have hsupp : Function.support (fun y ↦ p 1 x y) ∩ Metric.ball z₀ 1 =
          Metric.ball z₀ 1 := by
        ext y; simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        exact fun _ ↦ (hp_pos_all x y).ne'
      rw [hsupp]; exact Metric.measure_ball_pos volume z₀ zero_lt_one
    have hle_D : survivalProb (pD D) D 1 x volume ≤ ∫ y in D, p 1 x y := by
      rw [survivalProb_apply]
      exact setIntegral_mono_on (hk.integrableOn one_pos x)
        (hp_amb.integrableOn_set one_pos x D) hD_open.measurableSet fun y _ ↦
        hsys.killedFamily.le_ambient hD_open one_pos x y
    have hdisj : Disjoint D (Metric.ball z₀ 1) :=
      Set.disjoint_right.mpr fun y hy ↦ hball_sub_compl hy
    have hsum_le : (∫ y in D, p 1 x y) + (∫ y in Metric.ball z₀ 1, p 1 x y) ≤ 1 := by
      rw [← setIntegral_union hdisj measurableSet_ball
        (hp_amb.integrableOn_set one_pos x D) (hp_amb.integrableOn_set one_pos x _)]
      calc ∫ y in D ∪ Metric.ball z₀ 1, p 1 x y
          ≤ ∫ y, p 1 x y := setIntegral_le_integral (hp_amb.integrable one_pos x)
            (ae_of_all _ fun y ↦ hp_amb.nonneg one_pos x y)
        _ = 1 := by simpa [survivalProb_apply] using hsys.killedFamily.conservative one_pos x
    linarith
  have hμ_le_int : μ₁ ≤ ∫ x in D, φ x ^ 2 * survivalProb (pD D) D 1 x volume := by
    have h1 : μ₁ = ∫ x in D, φ x * (μ₁ * φ x) := by
      have hfn : (fun x ↦ φ x * (μ₁ * φ x)) = fun x ↦ μ₁ * φ x ^ 2 := by ext x; ring
      rw [hfn, integral_const_mul, hφ2_one, mul_one]
    obtain ⟨M₁, _, hM₁_bd⟩ := hsys.exists_upperBound one_pos
    have hprod_int : Integrable
        (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D 1 xy.1 xy.2 * φ xy.1 * φ xy.2)
        ((volume.restrict D).prod (volume.restrict D)) := by
      have hmeas : AEStronglyMeasurable
          (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD D 1 xy.1 xy.2 * φ xy.1 * φ xy.2)
          ((volume.restrict D).prod (volume.restrict D)) :=
        (((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
          hφ_meas.aestronglyMeasurable.comp_fst).mul hφ_meas.aestronglyMeasurable.comp_snd
      have hdom := (hφ_int.norm.const_mul M₁).mul_prod hφ_int.norm
      refine hdom.mono' hmeas (ae_of_all _ fun xy ↦ ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hk.nonneg one_pos xy.1 xy.2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hsys.killedFamily.le_ambient hD_open one_pos xy.1 xy.2).trans (hM₁_bd xy.1 xy.2))
        (norm_nonneg _)) (norm_nonneg _)
    have hprod_sq : Integrable
        (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D 1 xy.1 xy.2 * φ xy.1 ^ 2)
        ((volume.restrict D).prod (volume.restrict D)) := by
      have hmeas : AEStronglyMeasurable
          (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD D 1 xy.1 xy.2 * φ xy.1 ^ 2)
          ((volume.restrict D).prod (volume.restrict D)) :=
        ((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
          (hφ_meas.pow_const 2).aestronglyMeasurable.comp_fst
      have hdom := (hφ2_int.const_mul M₁).mul_prod
        (integrableOn_const (μ := volume) (C := (1 : ℝ)) hD_bdd.measure_lt_top.ne)
      refine hdom.mono' hmeas (ae_of_all _ fun xy ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hk.nonneg one_pos xy.1 xy.2) (sq_nonneg _)), mul_one]
      exact mul_le_mul_of_nonneg_right
        ((hsys.killedFamily.le_ambient hD_open one_pos xy.1 xy.2).trans (hM₁_bd xy.1 xy.2))
        (sq_nonneg _)
    have hprod_sq2 : Integrable
        (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D 1 xy.1 xy.2 * φ xy.2 ^ 2)
        ((volume.restrict D).prod (volume.restrict D)) := by
      have hmeas : AEStronglyMeasurable
          (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD D 1 xy.1 xy.2 * φ xy.2 ^ 2)
          ((volume.restrict D).prod (volume.restrict D)) :=
        ((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
          (hφ_meas.pow_const 2).aestronglyMeasurable.comp_snd
      have hdom :=
        (integrableOn_const (μ := volume) (C := (1 : ℝ)) hD_bdd.measure_lt_top.ne).mul_prod
          (hφ2_int.const_mul M₁)
      refine hdom.mono' hmeas (ae_of_all _ fun xy ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hk.nonneg one_pos xy.1 xy.2) (sq_nonneg _)), one_mul]
      exact mul_le_mul_of_nonneg_right
        ((hsys.killedFamily.le_ambient hD_open one_pos xy.1 xy.2).trans (hM₁_bd xy.1 xy.2))
        (sq_nonneg _)
    have hswap : ∫ xy, pD D 1 xy.1 xy.2 * φ xy.2 ^ 2
          ∂((volume.restrict D).prod (volume.restrict D)) =
        ∫ xy, pD D 1 xy.1 xy.2 * φ xy.1 ^ 2
          ∂((volume.restrict D).prod (volume.restrict D)) := by
      rw [integral_prod _ hprod_sq2, integral_prod_symm _ hprod_sq]
      refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      dsimp only
      rw [hk.symm one_pos x y]
    have h2 : ∫ xy, pD D 1 xy.1 xy.2 * φ xy.1 * φ xy.2
          ∂((volume.restrict D).prod (volume.restrict D)) ≤
        ∫ xy, pD D 1 xy.1 xy.2 * ((φ xy.1 ^ 2 + φ xy.2 ^ 2) / 2)
          ∂((volume.restrict D).prod (volume.restrict D)) := by
      refine integral_mono hprod_int ((hprod_sq.add hprod_sq2).div_const 2 |>.congr
        (ae_of_all _ fun xy ↦ by simp only [Pi.add_apply]; ring)) fun xy ↦ ?_
      have hnn := hk.nonneg one_pos xy.1 xy.2
      nlinarith [sq_nonneg (φ xy.1 - φ xy.2)]
    have hL_eq : μ₁ = ∫ xy, pD D 1 xy.1 xy.2 * φ xy.1 * φ xy.2
          ∂((volume.restrict D).prod (volume.restrict D)) := by
      rw [h1, integral_prod _ hprod_int]
      refine setIntegral_congr_fun hD_open.measurableSet fun x hx ↦ ?_
      rw [← hφ_eig1 x hx, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have hR_eq : ∫ xy, pD D 1 xy.1 xy.2 * ((φ xy.1 ^ 2 + φ xy.2 ^ 2) / 2)
          ∂((volume.restrict D).prod (volume.restrict D)) =
        ∫ x in D, φ x ^ 2 * survivalProb (pD D) D 1 x volume := by
      have hsplit : (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D 1 xy.1 xy.2 * ((φ xy.1 ^ 2 + φ xy.2 ^ 2) / 2)) =
          fun xy ↦ (pD D 1 xy.1 xy.2 * φ xy.1 ^ 2 + pD D 1 xy.1 xy.2 * φ xy.2 ^ 2) / 2 := by
        ext xy; ring
      have hdouble : (∫ xy, pD D 1 xy.1 xy.2 * φ xy.1 ^ 2
            ∂((volume.restrict D).prod (volume.restrict D))) +
          (∫ xy, pD D 1 xy.1 xy.2 * φ xy.1 ^ 2
            ∂((volume.restrict D).prod (volume.restrict D))) =
          2 * ∫ xy, pD D 1 xy.1 xy.2 * φ xy.1 ^ 2
            ∂((volume.restrict D).prod (volume.restrict D)) := by ring
      rw [hsplit, integral_div, integral_add hprod_sq hprod_sq2, hswap, hdouble,
        mul_div_cancel_left₀ _ two_ne_zero, integral_prod _ hprod_sq]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_mul_const, survivalProb_apply, mul_comm]
    linarith
  have hsurv_meas : Measurable (fun x ↦ survivalProb (pD D) D 1 x volume) :=
    (hk.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hgap_int : IntegrableOn (fun x ↦ φ x ^ 2 * (1 - survivalProb (pD D) D 1 x volume))
      D volume := by
    refine hφ2_int.mono' ((hφ_meas.pow_const 2).mul (measurable_const.sub
      hsurv_meas)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x _
    have hs0 := hk.survivalProb_nonneg one_pos x
    have hs1 := hk.survivalProb_le_one one_pos x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  have hgap_pos : 0 < ∫ x in D, φ x ^ 2 * (1 - survivalProb (pD D) D 1 x volume) := by
    refine setIntegral_pos_of_pos_on_pos_measure hD_open.measurableSet hgap_int
      (fun x hx ↦ mul_nonneg (sq_nonneg _) (by linarith [hsurv_lt1 x hx])) ?_
    have hsupp : Function.support
        (fun x ↦ φ x ^ 2 * (1 - survivalProb (pD D) D 1 x volume)) ∩ D = D := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      exact fun hx ↦ mul_ne_zero (pow_ne_zero 2 (hφ_pos x hx).ne')
        (sub_pos.mpr (hsurv_lt1 x hx)).ne'
    rw [hsupp]; exact hD_open.measure_pos volume hD_ne
  have hsub_eq : (∫ x in D, φ x ^ 2 * (1 - survivalProb (pD D) D 1 x volume)) =
      1 - ∫ x in D, φ x ^ 2 * survivalProb (pD D) D 1 x volume := by
    have hint2 : IntegrableOn (fun x ↦ φ x ^ 2 * survivalProb (pD D) D 1 x volume) D volume := by
      refine hφ2_int.mono' ((hφ_meas.pow_const 2).mul hsurv_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with x _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hk.survivalProb_nonneg one_pos x))]
      exact mul_le_of_le_one_right (sq_nonneg _) (hk.survivalProb_le_one one_pos x)
    have hfn : (fun x ↦ φ x ^ 2 * (1 - survivalProb (pD D) D 1 x volume)) =
        fun x ↦ φ x ^ 2 - φ x ^ 2 * survivalProb (pD D) D 1 x volume := by ext x; ring
    rw [hfn, integral_sub hφ2_int hint2, hφ2_one]
  linarith

private theorem killedL2_eig_simple
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D)
    {P₁ : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D)}
    (hP1_coe : ∀ f : Lp ℝ 2 (volume.restrict D),
      (P₁ f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        fun x ↦ ∫ y in D, pD D 1 x y * f y)
    (hμ₁_pos : 0 < ‖P₁‖)
    {v₁ : Lp ℝ 2 (volume.restrict D)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₁_norm : ‖v₁‖ = 1) (hv₁_eig : P₁ v₁ = ‖P₁‖ • v₁)
    (hφ_ae : φ =ᵐ[volume.restrict D] v₁) (hφ_pos : ∀ x ∈ D, 0 < φ x) :
    ∀ w : Lp ℝ 2 (volume.restrict D),
      P₁ w = ‖P₁‖ • w → ∃ c : ℝ, w = c • v₁ := by
  set μ₁ : ℝ := ‖P₁‖
  intro w hw
  let u : Lp ℝ 2 (volume.restrict D) := w - ⟪w, v₁⟫ • v₁
  suffices hu0 : u = 0 by
    exact ⟨⟪w, v₁⟫, sub_eq_zero.mp hu0⟩
  by_contra hu_ne
  have hu_eig : P₁ u = μ₁ • u := by
    simp only [u, map_sub, map_smul, hw, hv₁_eig, smul_sub]
    rw [smul_comm ⟪w, v₁⟫ μ₁ v₁]
  have hu_orth : ⟪u, v₁⟫ = 0 := by
    simp [u, inner_sub_left, inner_smul_left, hv₁_norm]
  let ua : Lp ℝ 2 (volume.restrict D) := (Lp.memLp u).abs.toLp (fun x ↦ |u x|)
  have hua_ae : (ua : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] fun x ↦ |u x| :=
    MemLp.coeFn_toLp (Lp.memLp u).abs
  have hua_eig : P₁ ua = μ₁ • ua := killedL2_abs_eig hsys hD_open hP1_coe hμ₁_pos u hu_eig
  let up : Lp ℝ 2 (volume.restrict D) := (2 : ℝ)⁻¹ • (ua + u)
  let um : Lp ℝ 2 (volume.restrict D) := (2 : ℝ)⁻¹ • (ua - u)
  have hup_eig : P₁ up = μ₁ • up := by
    simp only [up, map_smul, map_add, hua_eig, hu_eig, smul_add]
    rw [smul_comm (2 : ℝ)⁻¹ μ₁ ua, smul_comm (2 : ℝ)⁻¹ μ₁ u]
  have hum_eig : P₁ um = μ₁ • um := by
    simp only [um, map_smul, map_sub, hua_eig, hu_eig, smul_sub]
    rw [smul_comm (2 : ℝ)⁻¹ μ₁ ua, smul_comm (2 : ℝ)⁻¹ μ₁ u]
  have hup_nn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ up x := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (ua + u), Lp.coeFn_add ua u, hua_ae] with
      x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3]
    linarith [neg_le_abs (u x)]
  have hum_nn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ um x := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (ua - u), Lp.coeFn_sub ua u, hua_ae] with
      x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3]
    linarith [le_abs_self (u x)]
  have hup_ne : up ≠ 0 := by
    intro hup0
    have hup_zero : (up : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] 0 := by
      rw [hup0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict D)
    have hu_le0 : ∀ᵐ x ∂(volume.restrict D), u x ≤ 0 := by
      filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (ua + u), Lp.coeFn_add ua u,
        hua_ae, hup_zero] with x h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Pi.zero_apply] at h4
      linarith [le_abs_self (u x)]
    have hneg_pos : 0 < ⟪-u, v₁⟫ := by
      rw [l2_inner_eq_setIntegral]
      have hae_neg : (fun x ↦ (-u) x * v₁ x) =ᵐ[volume.restrict D]
          fun x ↦ (-u x) * φ x := by
        filter_upwards [Lp.coeFn_neg u, hφ_ae] with x h1 h2
        rw [h1, Pi.neg_apply, h2]
      rw [integral_congr_ae hae_neg]
      have hint : IntegrableOn (fun x ↦ (-u x) * φ x) D volume :=
        (L2.integrable_inner (𝕜 := ℝ) (-u) v₁).congr
          (hae_neg.mono fun x hx ↦ by simpa [mul_comm] using hx)
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
      · by_contra h0
        have hvol0 : volume (Function.support (fun x ↦ (-u x) * φ x) ∩ D) = 0 :=
          le_antisymm (not_lt.mp h0) bot_le
        have hsub : Function.support u ∩ D ⊆
            Function.support (fun x ↦ (-u x) * φ x) ∩ D := by
          rintro x ⟨hxu, hxD⟩
          exact ⟨mul_ne_zero (neg_ne_zero.mpr hxu) (hφ_pos x hxD).ne', hxD⟩
        have hu_ae0 : u =ᵐ[volume.restrict D] 0 := by
          rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hD_open.measurableSet]
          have hset : {x | ¬u x = (0 : EuclideanSpace ℝ (Fin d) → ℝ) x} ∩ D =
              Function.support u ∩ D := by
            ext x; simp [Function.mem_support]
          rw [hset]; exact measure_mono_null hsub hvol0
        exact hu_ne (Lp.ext (hu_ae0.trans (Lp.coeFn_zero ℝ 2 (volume.restrict D)).symm))
      · filter_upwards [ae_restrict_mem hD_open.measurableSet, hu_le0] with x hx hux
        exact mul_nonneg (by linarith) (hφ_pos x hx).le
    rw [inner_neg_left, hu_orth, neg_zero] at hneg_pos
    exact lt_irrefl 0 hneg_pos
  have hum_ne : um ≠ 0 := by
    intro hum0
    have hum_zero : (um : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D] 0 := by
      rw [hum0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict D)
    have hu_ge0 : ∀ᵐ x ∂(volume.restrict D), 0 ≤ u x := by
      filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (ua - u), Lp.coeFn_sub ua u,
        hua_ae, hum_zero] with x h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Pi.zero_apply] at h4
      linarith [neg_le_abs (u x)]
    have hpos_pos : 0 < ⟪u, v₁⟫ := by
      rw [l2_inner_eq_setIntegral]
      have hae_pos : (fun x ↦ u x * v₁ x) =ᵐ[volume.restrict D] fun x ↦ u x * φ x :=
        hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx]
      rw [integral_congr_ae hae_pos]
      have hint : IntegrableOn (fun x ↦ u x * φ x) D volume :=
        (L2.integrable_inner (𝕜 := ℝ) u v₁).congr
          (hae_pos.mono fun x hx ↦ by simpa [mul_comm] using hx)
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
      · by_contra h0
        have hvol0 : volume (Function.support (fun x ↦ u x * φ x) ∩ D) = 0 :=
          le_antisymm (not_lt.mp h0) bot_le
        have hsub : Function.support u ∩ D ⊆ Function.support (fun x ↦ u x * φ x) ∩ D := by
          rintro x ⟨hxu, hxD⟩
          exact ⟨mul_ne_zero hxu (hφ_pos x hxD).ne', hxD⟩
        have hu_ae0 : u =ᵐ[volume.restrict D] 0 := by
          rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hD_open.measurableSet]
          have hset : {x | ¬u x = (0 : EuclideanSpace ℝ (Fin d) → ℝ) x} ∩ D =
              Function.support u ∩ D := by
            ext x; simp [Function.mem_support]
          rw [hset]; exact measure_mono_null hsub hvol0
        exact hu_ne (Lp.ext (hu_ae0.trans (Lp.coeFn_zero ℝ 2 (volume.restrict D)).symm))
      · filter_upwards [ae_restrict_mem hD_open.measurableSet, hu_ge0] with x hx hux
        exact mul_nonneg hux (hφ_pos x hx).le
    linarith
  have hprod_ae0 : ∀ᵐ x ∂(volume.restrict D), up x * um x = 0 := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (ua + u), Lp.coeFn_add ua u,
      Lp.coeFn_smul (2 : ℝ)⁻¹ (ua - u), Lp.coeFn_sub ua u, hua_ae] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2, h4,
      Pi.add_apply, Pi.sub_apply, h5]
    have hsq_diff : (|u x| + u x) * (|u x| - u x) = 0 := by
      have : (|u x| + u x) * (|u x| - u x) = |u x| ^ 2 - u x ^ 2 := by ring
      rw [this, sq_abs, sub_self]
    linarith
  have hprod_ae_pos : ∀ᵐ x ∂(volume.restrict D), 0 < up x * um x := by
    filter_upwards [ae_restrict_mem hD_open.measurableSet,
      hP1_coe up, Lp.coeFn_smul μ₁ up, hP1_coe um, Lp.coeFn_smul μ₁ um] with
      x hx hPp hsp hPm hsm
    have hEp : (P₁ up) x = (μ₁ • up) x :=
      congrArg (fun f : Lp ℝ 2 (volume.restrict D) ↦ f x) hup_eig
    have hEm : (P₁ um) x = (μ₁ • um) x :=
      congrArg (fun f : Lp ℝ 2 (volume.restrict D) ↦ f x) hum_eig
    have hupx : up x = μ₁⁻¹ * ∫ y in D, pD D 1 x y * up y := by
      rw [← hPp, hEp, hsp, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hμ₁_pos.ne']
    have humx : um x = μ₁⁻¹ * ∫ y in D, pD D 1 x y * um y := by
      rw [← hPm, hEm, hsm, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hμ₁_pos.ne']
    rw [hupx, humx]
    exact mul_pos (killedL2_rep_pos hsys hD_open hD_bdd hD_conn hμ₁_pos up hup_ne hup_nn x hx)
      (killedL2_rep_pos hsys hD_open hD_bdd hD_conn hμ₁_pos um hum_ne hum_nn x hx)
  have hbot : ∀ᵐ _x ∂(volume.restrict D), False := by
    filter_upwards [hprod_ae0, hprod_ae_pos] with x h0 hp
    linarith
  have hD0 : volume D = 0 := by
    rw [ae_iff] at hbot
    simpa [Measure.restrict_apply_univ] using hbot
  exact (hD_open.measure_pos volume hD_ne).ne' hD0

private theorem killedL2_eig_all_times
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {P : ∀ {t : ℝ}, 0 < t →
      Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D)}
    (hP_coe : ∀ {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)),
      (P ht f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        fun x ↦ ∫ y in D, pD D t x y * f y)
    (hP_norm : ∀ {t : ℝ} (ht : 0 < t), ‖P ht‖ ≤ 1)
    (hP_comp : ∀ {s t : ℝ} (hs : 0 < s) (ht : 0 < t),
      (P hs).comp (P ht) = P (add_pos hs ht))
    (hP_pos : ∀ {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)), 0 ≤ ⟪f, P ht f⟫)
    {v₁ : Lp ℝ 2 (volume.restrict D)} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig : ℝ}
    (hv₁_norm : ‖v₁‖ = 1) (hv₁_eig : P one_pos v₁ = Real.exp (-eig) • v₁)
    (hsimple : ∀ w : Lp ℝ 2 (volume.restrict D),
      P one_pos w = Real.exp (-eig) • w → ∃ c : ℝ, w = c • v₁)
    (hφ_ae : φ =ᵐ[volume.restrict D] v₁) (hφ_cont : ContinuousOn φ D)
    (hφ_int : IntegrableOn φ D volume) :
    (∀ {t : ℝ} (ht : 0 < t), P ht v₁ = Real.exp (-eig * t) • v₁) ∧
      (∀ t > 0, ∀ x ∈ D, ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x) := by
  have hex_c : ∀ {t : ℝ} (ht : 0 < t), ∃ c : ℝ, P ht v₁ = c • v₁ := fun {t} ht ↦ by
    refine hsimple (P ht v₁) ?_
    have h1 : P one_pos (P ht v₁) = P (add_pos one_pos ht) v₁ := by
      simpa using (congrFun (congrArg DFunLike.coe (hP_comp one_pos ht)) v₁)
    have h2 : P ht (P one_pos v₁) = P (add_pos ht one_pos) v₁ := by
      simpa using (congrFun (congrArg DFunLike.coe (hP_comp ht one_pos)) v₁)
    have hadd : (1 : ℝ) + t = t + 1 := add_comm 1 t
    have h12 : P one_pos (P ht v₁) = P ht (P one_pos v₁) := by
      rw [h1, h2]
      apply Lp.ext
      filter_upwards [hP_coe (add_pos one_pos ht) v₁, hP_coe (add_pos ht one_pos) v₁] with
        x hx1 hx2
      rw [hx1, hx2, hadd]
    rw [h12, hv₁_eig, map_smul]
  let cFun : ℝ → ℝ := fun t ↦ if ht : 0 < t then ⟪v₁, P ht v₁⟫ else 0
  have hc_eig : ∀ {t : ℝ} (ht : 0 < t), P ht v₁ = cFun t • v₁ := fun {t} ht ↦ by
    obtain ⟨c, hc⟩ := hex_c ht
    have hval : cFun t = c := by
      simp only [cFun, ht, ↓reduceDIte, hc, inner_smul_right, real_inner_self_eq_norm_sq,
        hv₁_norm, one_pow, mul_one]
    rw [hval, hc]
  have hc_le1 : ∀ {t : ℝ} (ht : 0 < t), cFun t ≤ 1 := fun {t} ht ↦ by
    simp only [cFun, ht, ↓reduceDIte]
    calc ⟪v₁, P ht v₁⟫ ≤ ‖v₁‖ * ‖P ht v₁‖ := real_inner_le_norm _ _
      _ ≤ ‖v₁‖ * (‖P ht‖ * ‖v₁‖) :=
        mul_le_mul_of_nonneg_left ((P ht).le_opNorm v₁) (norm_nonneg _)
      _ ≤ 1 := by
        rw [hv₁_norm, one_mul, mul_one]
        exact hP_norm ht
  have hc_nn : ∀ {t : ℝ} (ht : 0 < t), 0 ≤ cFun t := fun {t} ht ↦ by
    simp only [cFun, ht, ↓reduceDIte]
    exact hP_pos ht v₁
  have hc_add : ∀ {s t : ℝ} (hs : 0 < s) (ht : 0 < t), cFun (s + t) = cFun s * cFun t := by
    intro s t hs ht
    have hcomp := congrFun (congrArg DFunLike.coe (hP_comp hs ht)) v₁
    simp only [ContinuousLinearMap.comp_apply, hc_eig ht, map_smul, hc_eig hs,
      hc_eig (add_pos hs ht), smul_smul] at hcomp
    have hinner := congrArg (fun w ↦ ⟪v₁, w⟫) hcomp
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one] at hinner
    exact hinner.symm.trans (mul_comm _ _)
  have hc_one : cFun 1 = Real.exp (-eig) := by
    simp only [cFun, one_pos, ↓reduceDIte, hv₁_eig, inner_smul_right,
      real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one]
  have hc_anti : ∀ {s t : ℝ}, 0 < s → s ≤ t → cFun t ≤ cFun s := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hsub : 0 < t - s := sub_pos.mpr hlt
      rw [show t = s + (t - s) by ring, hc_add hs hsub]
      exact mul_le_of_le_one_right (hc_nn hs) (hc_le1 hsub)
  have hc_nat : ∀ (n : ℕ) (t : ℝ), 0 < n → 0 < t → cFun ((n : ℝ) * t) = cFun t ^ n := by
    intro n t hn ht
    induction n with
    | zero => omega
    | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          rw [Nat.cast_succ, add_mul, one_mul, hc_add (mul_pos (by exact_mod_cast hm_pos) ht) ht,
            ih hm_pos, pow_succ]
  have hc_rat : ∀ q : ℚ, 0 < q → cFun (q : ℝ) = Real.exp (-eig * (q : ℝ)) := by
    intro q hq
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    have hden_pos : 0 < q.den := q.den_pos
    let m : ℕ := q.num.toNat
    have hm_cast : (m : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    have hm_pos : 0 < m := by
      have : (0 : ℤ) < q.num := hnum_pos
      omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq_eq : (q.den : ℝ) * (q : ℝ) = (m : ℝ) := by
      rw [Rat.cast_def, hm_cast]
      have hd0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      field_simp [hd0]
    have hpow : cFun (q : ℝ) ^ q.den = Real.exp (-eig * (q : ℝ)) ^ q.den := by
      rw [← hc_nat q.den (q : ℝ) hden_pos hq_pos, hq_eq,
        show (m : ℝ) = (m : ℝ) * 1 by ring, hc_nat m 1 hm_pos one_pos, hc_one,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; rw [← hq_eq]; ring
    exact (pow_left_inj₀ (hc_nn hq_pos) (Real.exp_pos _).le hden_pos.ne').mp hpow
  have hPt_v1_eig : ∀ {t : ℝ} (ht : 0 < t), P ht v₁ = Real.exp (-eig * t) • v₁ := by
    intro t ht
    rw [hc_eig ht]
    congr 1
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hcont : ContinuousAt (fun s : ℝ ↦ Real.exp (-eig * s)) t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont δ hδ
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show max (t / 2) (t - r) < t by
        exact max_lt (half_lt_self ht) (by linarith))
      have hq_pos_real : (0 : ℝ) < (q : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hq_gt |>.trans_le' (half_pos ht).le
      have hq_pos : 0 < q := by exact_mod_cast hq_pos_real
      have hle1 : cFun t ≤ cFun (q : ℝ) := hc_anti hq_pos_real hq_lt.le
      rw [hc_rat q hq_pos] at hle1
      have hdist : dist (q : ℝ) t < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (t / 2) (t - r)], by linarith⟩
      have hval := hr hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hcont : ContinuousAt (fun s : ℝ ↦ Real.exp (-eig * s)) t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont δ hδ
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show t < t + r by linarith)
      have hq_pos_real : (0 : ℝ) < (q : ℝ) := ht.trans hq_gt
      have hq_pos : 0 < q := by exact_mod_cast hq_pos_real
      have hge1 : cFun (q : ℝ) ≤ cFun t := hc_anti ht hq_gt.le
      rw [hc_rat q hq_pos] at hge1
      have hdist : dist (q : ℝ) t < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hval := hr hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
  refine ⟨hPt_v1_eig, fun t ht ↦ ?_⟩
  refine eq_of_continuousOn_of_ae_eq hD_open
    (continuousOn_killedOp hsys hD_open ht hφ_int)
    (continuousOn_const.mul hφ_cont) ?_
  filter_upwards [hP_coe ht v₁, Lp.coeFn_smul (Real.exp (-eig * t)) v₁, hφ_ae] with
    x hPx hsm hφx
  have h1 : (∫ y in D, pD D t x y * φ y) = ∫ y in D, pD D t x y * v₁ y :=
    integral_congr_ae (hφ_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hEq : (P ht v₁) x = (Real.exp (-eig * t) • v₁) x :=
    congrArg (fun f : Lp ℝ 2 (volume.restrict D) ↦ f x) (hPt_v1_eig ht)
  rw [h1, ← hPx, hEq, hsm, Pi.smul_apply, smul_eq_mul, hφx]

private theorem killedL2_orth_decay
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {P : ∀ {t : ℝ}, 0 < t →
      Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D)}
    (hP_coe : ∀ {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)),
      (P ht f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        fun x ↦ ∫ y in D, pD D t x y * f y)
    (hP_norm : ∀ {t : ℝ} (ht : 0 < t), ‖P ht‖ ≤ 1)
    (hP_symm : ∀ {t : ℝ} (ht : 0 < t), (P ht).toLinearMap.IsSymmetric)
    (hP_comp : ∀ {s t : ℝ} (hs : 0 < s) (ht : 0 < t),
      (P hs).comp (P ht) = P (add_pos hs ht))
    (hP_pos : ∀ {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)), 0 ≤ ⟪f, P ht f⟫)
    (hP1_comp : IsCompactOperator (P one_pos))
    {v₁ : Lp ℝ 2 (volume.restrict D)} {eig : ℝ}
    (heig_pos : 0 < eig) (hv₁_norm : ‖v₁‖ = 1)
    (hμ₁_eq : ‖P one_pos‖ = Real.exp (-eig))
    (hPt_v1_eig : ∀ {t : ℝ} (ht : 0 < t), P ht v₁ = Real.exp (-eig * t) • v₁)
    (hsimple : ∀ w : Lp ℝ 2 (volume.restrict D),
      P one_pos w = Real.exp (-eig) • w → ∃ c : ℝ, w = c • v₁) :
    ∃ eig₂ : ℝ, eig < eig₂ ∧
      (∀ {t : ℝ} (ht : 0 < t), ∀ u ∈ (Submodule.span ℝ {v₁})ᗮ,
        P ht u ∈ (Submodule.span ℝ {v₁})ᗮ) ∧
      (∀ {r : ℝ} (hr : 0 < r), ∀ u ∈ (Submodule.span ℝ {v₁})ᗮ,
        ‖P hr u‖ ≤ Real.exp eig₂ * Real.exp (-eig₂ * r) * ‖u‖) := by
  set μ₁ : ℝ := Real.exp (-eig)
  have hμ₁_pos : 0 < μ₁ := Real.exp_pos _
  let Vsub : Submodule ℝ (Lp ℝ 2 (volume.restrict D)) := (Submodule.span ℝ {v₁})ᗮ
  have hV_inv : ∀ {t : ℝ} (ht : 0 < t), ∀ u ∈ Vsub, P ht u ∈ Vsub := by
    intro t ht u hu
    rw [Submodule.mem_orthogonal] at hu ⊢
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨a, rfl⟩ := hz
    rw [← (hP_symm ht).apply_clm, map_smul, hPt_v1_eig ht, smul_smul, inner_smul_left,
      conj_trivial]
    have h0 : ⟪v₁, u⟫ = 0 := hu v₁ (Submodule.subset_span (mem_singleton v₁))
    rw [h0, mul_zero]
  let Q₁ : Vsub →L[ℝ] Vsub := (P one_pos).restrict (hV_inv one_pos)
  have hQ₁_symm : (Q₁ : Vsub →ₗ[ℝ] Vsub).IsSymmetric := fun u w ↦ by
    change ⟪(P one_pos u.1 : Lp ℝ 2 (volume.restrict D)), w.1⟫ = ⟪u.1, P one_pos w.1⟫
    exact hP_symm one_pos u.1 w.1
  have hQ₁_pos : ∀ u : Vsub, 0 ≤ ⟪u, Q₁ u⟫ := fun u ↦ hP_pos one_pos u.1
  have hQ₁_comp : IsCompactOperator Q₁ := hP1_comp.restrict' (hV_inv one_pos)
  have hQ₁_norm_le : ‖Q₁‖ ≤ μ₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hμ₁_pos.le fun u ↦ ?_
    change ‖P one_pos u.1‖ ≤ μ₁ * ‖u.1‖
    rw [← hμ₁_eq]
    exact (P one_pos).le_opNorm u.1
  have hQ₁_norm_lt : ‖Q₁‖ < μ₁ := by
    rcases eq_or_lt_of_le hQ₁_norm_le with heq | hlt
    · exfalso
      have hQ₁_ne : Q₁ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at heq; exact hμ₁_pos.ne heq
      obtain ⟨_, u, hu_norm, hu_eig⟩ :=
        exists_top_eigenvector_of_isCompact_pos hQ₁_symm hQ₁_pos hQ₁_comp hQ₁_ne
      have hPu : P one_pos u.1 = μ₁ • u.1 := by
        have := congrArg Subtype.val hu_eig
        simpa [Q₁, heq] using this
      obtain ⟨c, hc⟩ := hsimple u.1 hPu
      have horth : ⟪v₁, u.1⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp u.2 v₁ (Submodule.subset_span (mem_singleton v₁))
      rw [hc, inner_smul_right, real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one] at horth
      have hu0 : u.1 = 0 := by rw [hc, horth, zero_smul]
      have hnorm0 : ‖u‖ = 0 := by change ‖u.1‖ = 0; rw [hu0, norm_zero]
      linarith
    · exact hlt
  let μ₂ : ℝ := (‖Q₁‖ + μ₁) / 2
  have hμ₂_pos : 0 < μ₂ := by dsimp only [μ₂]; linarith [norm_nonneg Q₁, hμ₁_pos]
  have hμ₂_lt : μ₂ < μ₁ := by dsimp only [μ₂]; linarith
  have hQ₁_le_μ₂ : ‖Q₁‖ ≤ μ₂ := by dsimp only [μ₂]; linarith
  let eig₂ : ℝ := -Real.log μ₂
  have heig₂_gt : eig < eig₂ := by
    have hlog := Real.log_lt_log hμ₂_pos hμ₂_lt
    simp only [μ₁, Real.log_exp] at hlog
    dsimp only [eig₂]; linarith
  have hexp_eig₂ : Real.exp (-eig₂) = μ₂ := by
    dsimp only [eig₂]; rw [neg_neg, Real.exp_log hμ₂_pos]
  refine ⟨eig₂, heig₂_gt, hV_inv, ?_⟩
  have hPn : ∀ (n : ℕ) (hn : 1 ≤ n), ∀ u ∈ Vsub,
      ‖P (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) u‖ ≤ μ₂ ^ n * ‖u‖ := by
    intro n hn
    revert hn
    induction n with
    | zero => intro hn; omega
    | succ m ih =>
        intro _ u hu
        rcases eq_or_ne m 0 with rfl | hm0
        · have h1 :
              P (by exact_mod_cast (Nat.zero_lt_succ 0) : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)) u =
              P one_pos u := by
            apply Lp.ext
            filter_upwards [hP_coe _ u, hP_coe one_pos u] with x hx1 hx2
            rw [hx1, hx2]; simp
          rw [h1, zero_add, pow_one]
          calc ‖P one_pos u‖ = ‖Q₁ ⟨u, hu⟩‖ := rfl
            _ ≤ ‖Q₁‖ * ‖(⟨u, hu⟩ : Vsub)‖ := Q₁.le_opNorm ⟨u, hu⟩
            _ ≤ μ₂ * ‖u‖ := mul_le_mul_of_nonneg_right hQ₁_le_μ₂ (norm_nonneg _)
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hcomp := congrFun (congrArg DFunLike.coe (hP_comp one_pos hm_pos)) u
          have hstep :
              P (by exact_mod_cast (Nat.zero_lt_succ m) : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) u =
              P one_pos (P hm_pos u) := by
            have hadd : (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [ContinuousLinearMap.comp_apply] at hcomp
            rw [hcomp]
            apply Lp.ext
            filter_upwards [hP_coe _ u, hP_coe (add_pos one_pos hm_pos) u] with x hx1 hx2
            rw [hx1, hx2, hadd]
          rw [hstep]
          calc ‖P one_pos (P hm_pos u)‖
              = ‖Q₁ ⟨P hm_pos u, hV_inv hm_pos u hu⟩‖ := rfl
            _ ≤ ‖Q₁‖ * ‖P hm_pos u‖ := Q₁.le_opNorm _
            _ ≤ μ₂ * (μ₂ ^ m * ‖u‖) :=
                mul_le_mul hQ₁_le_μ₂ (ih hm1 u hu) (norm_nonneg _) hμ₂_pos.le
            _ = μ₂ ^ (m + 1) * ‖u‖ := by rw [pow_succ']; ring
  intro r hr u hu
  let n : ℕ := Nat.floor r
  have hn_le : (n : ℝ) ≤ r := Nat.floor_le hr.le
  have hr_lt : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
  have hexp_ge : μ₂ ^ n ≤ Real.exp eig₂ * Real.exp (-eig₂ * r) := by
    rw [← hexp_eig₂, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have heig₂_pos : 0 < eig₂ := heig_pos.trans heig₂_gt
    nlinarith
  rcases eq_or_ne n 0 with hn0 | hn0
  · have hnorm1 : ‖P hr u‖ ≤ ‖u‖ := by
      calc ‖P hr u‖ ≤ ‖P hr‖ * ‖u‖ := (P hr).le_opNorm u
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (hP_norm hr) (norm_nonneg _)
        _ = ‖u‖ := one_mul _
    rw [hn0, pow_zero] at hexp_ge
    exact hnorm1.trans (by nlinarith [norm_nonneg u])
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hPr_le_Pn : ‖P hr u‖ ≤ ‖P hn_pos u‖ := by
      rcases eq_or_lt_of_le hn_le with heq | hlt
      · have hEq : P hr u = P hn_pos u := by
          apply Lp.ext
          filter_upwards [hP_coe hr u, hP_coe hn_pos u] with x hx1 hx2
          rw [hx1, hx2, heq]
        rw [hEq]
      · have hdiff_pos : 0 < r - (n : ℝ) := sub_pos.mpr hlt
        have hcomp := congrFun (congrArg DFunLike.coe (hP_comp hdiff_pos hn_pos)) u
        have hEq : P hr u = P hdiff_pos (P hn_pos u) := by
          rw [ContinuousLinearMap.comp_apply] at hcomp
          rw [hcomp]
          apply Lp.ext
          filter_upwards [hP_coe hr u, hP_coe (add_pos hdiff_pos hn_pos) u] with x hx1 hx2
          rw [hx1, hx2, sub_add_cancel]
        rw [hEq]
        calc ‖P hdiff_pos (P hn_pos u)‖
            ≤ ‖P hdiff_pos‖ * ‖P hn_pos u‖ := (P hdiff_pos).le_opNorm _
          _ ≤ 1 * ‖P hn_pos u‖ :=
              mul_le_mul_of_nonneg_right (hP_norm hdiff_pos) (norm_nonneg _)
          _ = ‖P hn_pos u‖ := one_mul _
    exact hPr_le_Pn.trans ((hPn n hn1 u hu).trans
      (mul_le_mul_of_nonneg_right hexp_ge (norm_nonneg _)))

private theorem killedL2_davies_simon_asymptotic
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    {P : ∀ {t : ℝ}, 0 < t →
      Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D)}
    (hP_coe : ∀ {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)),
      (P ht f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        fun x ↦ ∫ y in D, pD D t x y * f y)
    {v₁ : Lp ℝ 2 (volume.restrict D)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {eig eig₂ : ℝ} (heig₂_gt : eig < eig₂)
    (hv₁_norm : ‖v₁‖ = 1) (hφ_ae : φ =ᵐ[volume.restrict D] v₁)
    (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hPt_v1_eig : ∀ {t : ℝ} (ht : 0 < t), P ht v₁ = Real.exp (-eig * t) • v₁)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D, ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    (hV_inv : ∀ {t : ℝ} (ht : 0 < t), ∀ u ∈ (Submodule.span ℝ {v₁})ᗮ,
      P ht u ∈ (Submodule.span ℝ {v₁})ᗮ)
    (hPr_orth_bound : ∀ {r : ℝ} (hr : 0 < r), ∀ u ∈ (Submodule.span ℝ {v₁})ᗮ,
      ‖P hr u‖ ≤ Real.exp eig₂ * Real.exp (-eig₂ * r) * ‖u‖)
    (hdiag : ∀ s > 0, ∃ C > 0, ∀ x ∈ D, pD D s x x ≤ C * φ x ^ 2)
    {T : ℝ} (hT : 0 < T) :
    ∃ (A T₀ : ℝ), 0 < A ∧ T ≤ T₀ ∧
      (∀ {t : ℝ}, T ≤ t → ∀ x ∈ D, ∀ y ∈ D,
        pD D t x y ≤ (1 + A) * Real.exp (-eig * t) * φ x * φ y) ∧
      (∀ {t : ℝ}, T₀ ≤ t → ∀ x ∈ D, ∀ y ∈ D,
        (1 / 2) * Real.exp (-eig * t) * φ x * φ y ≤ pD D t x y) := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  let Vsub : Submodule ℝ (Lp ℝ 2 (volume.restrict D)) := (Submodule.span ℝ {v₁})ᗮ
  let s : ℝ := T / 3
  have hs : 0 < s := by dsimp [s]; positivity
  have h2s : 0 < 2 * s := by positivity
  obtain ⟨C₂, hC₂_pos, hC₂_bd⟩ := hdiag (2 * s) h2s
  obtain ⟨Ms, _, hMs_bd⟩ := hsys.exists_upperBound hs
  have hkx_memLp : ∀ x : EuclideanSpace ℝ (Fin d),
      MemLp (fun z ↦ pD D s x z) 2 (volume.restrict D) := fun x ↦ by
    have hm : Measurable (fun z ↦ pD D s x z) :=
      hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    refine (integrableOn_const (C := Ms ^ 2) hD_bdd.measure_lt_top.ne).mono'
      (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hk.nonneg hs x z)
      ((hsys.killedFamily.le_ambient hD_open hs x z).trans (hMs_bd x z)) 2
  let kL2 : EuclideanSpace ℝ (Fin d) → Lp ℝ 2 (volume.restrict D) :=
    fun x ↦ (hkx_memLp x).toLp (fun z ↦ pD D s x z)
  have hkL2_ae : ∀ x, (kL2 x : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      fun z ↦ pD D s x z := fun x ↦ MemLp.coeFn_toLp (hkx_memLp x)
  have hkL2_norm_sq : ∀ x ∈ D, ‖kL2 x‖ ^ 2 ≤ C₂ * φ x ^ 2 := fun x hx ↦ by
    rw [l2_norm_sq_eq_setIntegral]
    have h1 : (∫ z in D, (kL2 x) z ^ 2) = ∫ z in D, pD D s x z * pD D s z x :=
      integral_congr_ae ((hkL2_ae x).mono fun z hz ↦ by
        dsimp only; rw [hz, sq, hk.symm hs z x])
    rw [h1, ← hk.chapmanKolmogorov hs hs x x, show s + s = 2 * s by ring]
    exact hC₂_bd x hx
  have hkL2_inner_v1 : ∀ x ∈ D, ⟪kL2 x, v₁⟫ = Real.exp (-eig * s) * φ x :=
    fun x hx ↦ by
      rw [l2_inner_eq_setIntegral]
      have h1 : (∫ z in D, (kL2 x) z * v₁ z) = ∫ z in D, pD D s x z * φ z :=
        integral_congr_ae (((hkL2_ae x).and hφ_ae).mono fun z ⟨h1, h2⟩ ↦ by
          dsimp only; rw [h1, h2])
      rw [h1, hφ_eigt s hs x hx]
  let uL2 : EuclideanSpace ℝ (Fin d) → Lp ℝ 2 (volume.restrict D) :=
    fun x ↦ kL2 x - (Real.exp (-eig * s) * φ x) • v₁
  have huL2_mem : ∀ x ∈ D, uL2 x ∈ Vsub := fun x hx ↦ by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨a, rfl⟩ := hz
    simp only [uL2, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one]
    rw [real_inner_comm (kL2 x) v₁, hkL2_inner_v1 x hx]
    ring
  have huL2_norm : ∀ x ∈ D, ‖uL2 x‖ ≤ Real.sqrt C₂ * φ x := fun x hx ↦ by
    have hpyth : ‖uL2 x‖ ^ 2 ≤ ‖kL2 x‖ ^ 2 := by
      have h1 : ‖kL2 x‖ ^ 2 =
          ‖uL2 x‖ ^ 2 + ‖(Real.exp (-eig * s) * φ x) • v₁‖ ^ 2 := by
        have horth : ⟪uL2 x, (Real.exp (-eig * s) * φ x) • v₁⟫ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp (huL2_mem x hx) _
            (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v₁)))
        have hsum : kL2 x = uL2 x + (Real.exp (-eig * s) * φ x) • v₁ := by simp [uL2]
        rw [hsum, norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖(Real.exp (-eig * s) * φ x) • v₁‖]
    have hsq : ‖uL2 x‖ ^ 2 ≤ (Real.sqrt C₂ * φ x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC₂_pos.le]
      exact hpyth.trans (hkL2_norm_sq x hx)
    nlinarith [norm_nonneg (uL2 x), mul_nonneg (Real.sqrt_nonneg C₂) (hφ_pos x hx).le]
  have hpD_decomp : ∀ {t : ℝ} (ht : T ≤ t), ∀ x ∈ D, ∀ y ∈ D,
      pD D t x y = Real.exp (-eig * t) * φ x * φ y +
        ⟪uL2 x, P (show 0 < t - 2 * s by dsimp [s]; linarith [hT, ht]) (uL2 y)⟫ := by
    intro t ht x hx y hy
    have hr : 0 < t - 2 * s := by dsimp [s]; linarith [hT, ht]
    have hck : pD D t x y = ⟪kL2 x, P hr (kL2 y)⟫ := by
      rw [l2_inner_eq_setIntegral]
      have h1 : (∫ z in D, (kL2 x) z * (P hr (kL2 y)) z) =
          ∫ z in D, pD D s x z * pD D (t - s) z y := by
        refine integral_congr_ae (((hkL2_ae x).and (hP_coe hr (kL2 y))).mono
          fun z ⟨hz1, hz2⟩ ↦ ?_)
        dsimp only at hz1 hz2 ⊢
        rw [hz1, hz2]
        congr 1
        have h2 : (∫ w in D, pD D (t - 2 * s) z w * (kL2 y) w) =
            ∫ w in D, pD D (t - 2 * s) z w * pD D s w y :=
          integral_congr_ae ((hkL2_ae y).mono fun w hw ↦ by
            dsimp only at hw ⊢; rw [hw, hk.symm hs y w])
        rw [h2, ← hk.chapmanKolmogorov hr hs z y, show t - 2 * s + s = t - s by ring]
      rw [h1, ← hk.chapmanKolmogorov hs (by linarith : 0 < t - s) x y, add_sub_cancel]
    have hk_eq : ∀ z, kL2 z = (Real.exp (-eig * s) * φ z) • v₁ + uL2 z := fun z ↦ by
      simp [uL2]
    rw [hck, hk_eq x, hk_eq y, map_add, map_smul, hPt_v1_eig hr, inner_add_left, inner_add_right,
      inner_add_right]
    have h12 : ⟪(Real.exp (-eig * s) * φ x) • v₁, P hr (uL2 y)⟫ = 0 := by
      rw [inner_smul_left, conj_trivial]
      have h0 : ⟪v₁, P hr (uL2 y)⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (hV_inv hr (uL2 y) (huL2_mem y hy)) v₁
          (Submodule.subset_span (mem_singleton v₁))
      rw [h0, mul_zero]
    have h21 : ⟪uL2 x, (Real.exp (-eig * s) * φ y) •
        (Real.exp (-eig * (t - 2 * s)) • v₁)⟫ = 0 := by
      rw [smul_smul, inner_smul_right, real_inner_comm]
      have h0 : ⟪v₁, uL2 x⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (huL2_mem x hx) v₁
          (Submodule.subset_span (mem_singleton v₁))
      rw [h0, mul_zero]
    rw [h12, h21, add_zero, zero_add, smul_smul, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one]
    congr 1
    calc Real.exp (-eig * s) * φ x * (Real.exp (-eig * s) * φ y * Real.exp (-eig * (t - 2 * s)))
        = (Real.exp (-eig * s) * Real.exp (-eig * s) * Real.exp (-eig * (t - 2 * s))) *
            φ x * φ y := by ring
      _ = Real.exp (-eig * t) * φ x * φ y := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring
  let A : ℝ := C₂ * Real.exp (eig₂ * (1 + 2 * s))
  have hA_pos : 0 < A := by positivity
  have herr_bound : ∀ {t : ℝ} (ht : T ≤ t), ∀ x ∈ D, ∀ y ∈ D,
      |⟪uL2 x, P (show 0 < t - 2 * s by dsimp [s]; linarith [hT, ht]) (uL2 y)⟫| ≤
        A * Real.exp (-(eig₂ - eig) * t) * (Real.exp (-eig * t) * φ x * φ y) := by
    intro t ht x hx y hy
    have hr : 0 < t - 2 * s := by dsimp [s]; linarith [hT, ht]
    calc |⟪uL2 x, P hr (uL2 y)⟫|
        ≤ ‖uL2 x‖ * ‖P hr (uL2 y)‖ := abs_real_inner_le_norm _ _
      _ ≤ (Real.sqrt C₂ * φ x) *
            (Real.exp eig₂ * Real.exp (-eig₂ * (t - 2 * s)) * (Real.sqrt C₂ * φ y)) :=
          mul_le_mul (huL2_norm x hx)
            ((hPr_orth_bound hr (uL2 y) (huL2_mem y hy)).trans
              (mul_le_mul_of_nonneg_left (huL2_norm y hy) (by positivity)))
            (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hφ_pos x hx).le)
      _ = A * Real.exp (-(eig₂ - eig) * t) * (Real.exp (-eig * t) * φ x * φ y) := by
          dsimp only [A]
          have hsqC : Real.sqrt C₂ * Real.sqrt C₂ = C₂ := Real.mul_self_sqrt hC₂_pos.le
          have hexp : Real.exp eig₂ * Real.exp (-eig₂ * (t - 2 * s)) =
              Real.exp (eig₂ * (1 + 2 * s)) * Real.exp (-(eig₂ - eig) * t) *
                Real.exp (-eig * t) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc (Real.sqrt C₂ * φ x) *
                (Real.exp eig₂ * Real.exp (-eig₂ * (t - 2 * s)) * (Real.sqrt C₂ * φ y))
              = (Real.sqrt C₂ * Real.sqrt C₂) *
                  (Real.exp eig₂ * Real.exp (-eig₂ * (t - 2 * s))) * φ x * φ y := by ring
            _ = C₂ * (Real.exp (eig₂ * (1 + 2 * s)) * Real.exp (-(eig₂ - eig) * t) *
                  Real.exp (-eig * t)) * φ x * φ y := by rw [hsqC, hexp]
            _ = C₂ * Real.exp (eig₂ * (1 + 2 * s)) * Real.exp (-(eig₂ - eig) * t) *
                  (Real.exp (-eig * t) * φ x * φ y) := by ring
  let T₀ : ℝ := max T (Real.log (2 * A + 1) / (eig₂ - eig) + 1)
  have hT_le_T₀ : T ≤ T₀ := le_max_left _ _
  have hlarge_lower : ∀ {t : ℝ}, T₀ ≤ t → ∀ x ∈ D, ∀ y ∈ D,
      (1 / 2) * Real.exp (-eig * t) * φ x * φ y ≤ pD D t x y := by
    intro t ht x hx y hy
    have htT : T ≤ t := hT_le_T₀.trans ht
    rw [hpD_decomp htT x hx y hy]
    have herr := herr_bound htT x hx y hy
    have hgap : 0 < eig₂ - eig := sub_pos.mpr heig₂_gt
    have hAexp : A * Real.exp (-(eig₂ - eig) * t) ≤ 1 / 2 := by
      have ht_gt : Real.log (2 * A + 1) / (eig₂ - eig) < t := by
        linarith [le_max_right T (Real.log (2 * A + 1) / (eig₂ - eig) + 1)]
      have hmul : Real.log (2 * A + 1) < (eig₂ - eig) * t := by
        rw [mul_comm (eig₂ - eig) t]; exact (div_lt_iff₀ hgap).mp ht_gt
      have hexp1 : Real.exp (-(eig₂ - eig) * t) ≤ (2 * A + 1)⁻¹ := by
        rw [show -(eig₂ - eig) * t = -((eig₂ - eig) * t) by ring, Real.exp_neg,
          inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        exact (Real.exp_log (by positivity : (0 : ℝ) < 2 * A + 1)).symm.trans_le
          (Real.exp_le_exp.mpr hmul.le)
      calc A * Real.exp (-(eig₂ - eig) * t) ≤ A * (2 * A + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp1 hA_pos.le
        _ ≤ 1 / 2 := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
            linarith
    have h1 := (abs_le.mp herr).1
    have h2 : A * Real.exp (-(eig₂ - eig) * t) * (Real.exp (-eig * t) * φ x * φ y) ≤
        (1 / 2) * (Real.exp (-eig * t) * φ x * φ y) :=
      mul_le_mul_of_nonneg_right hAexp (by positivity [hφ_pos x hx, hφ_pos y hy])
    linarith
  refine ⟨A, T₀, hA_pos, hT_le_T₀, fun {t} ht x hx y hy ↦ ?_, hlarge_lower⟩
  rw [hpD_decomp ht x hx y hy]
  have hexp_le1 : Real.exp (-(eig₂ - eig) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sub_pos.mpr heig₂_gt, hT.trans_le ht])
  have h1 := (abs_le.mp (herr_bound ht x hx y hy)).2
  have h2 : A * Real.exp (-(eig₂ - eig) * t) * (Real.exp (-eig * t) * φ x * φ y) ≤
      A * (Real.exp (-eig * t) * φ x * φ y) :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hexp_le1 hA_pos.le).trans_eq (mul_one A))
      (by positivity [hφ_pos x hx, hφ_pos y hy])
  linarith

private theorem killedL2_davies_simon_iu
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eig T A T₀ : ℝ}
    (heig_pos : 0 < eig) (hT : 0 < T) (hT_le_T₀ : T ≤ T₀)
    (hφ_memLp : MemLp φ 2 (volume.restrict D))
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x ∈ D, 0 < φ x)
    (hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M)
    (hφ_int : IntegrableOn φ D volume) (hφ2_int : IntegrableOn (fun x ↦ φ x ^ 2) D volume)
    (hφ2_one : (∫ x in D, φ x ^ 2) = 1)
    (hφ_eigt : ∀ t > 0, ∀ x ∈ D, ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x)
    (hdiag : ∀ s > 0, ∃ C > 0, ∀ x ∈ D, pD D s x x ≤ C * φ x ^ 2)
    (hupper : ∀ {t : ℝ}, T ≤ t → ∀ x ∈ D, ∀ y ∈ D,
      pD D t x y ≤ (1 + A) * Real.exp (-eig * t) * φ x * φ y)
    (hlarge_lower : ∀ {t : ℝ}, T₀ ≤ t → ∀ x ∈ D, ∀ y ∈ D,
      (1 / 2) * Real.exp (-eig * t) * φ x * φ y ≤ pD D t x y) :
    ∃ c ≥ 1,
      SatisfiesIntrinsicUltracontractivity (pD D) D
        (principalDirichletEigenvalue (pD D) D volume) T c φ := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_isBounded_euclidean hsys.one_le_dim hD_bdd
  let s : ℝ := T / 3
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C₂, hC₂_pos, hC₂_bd⟩ := hdiag (2 * s) (by positivity)
  obtain ⟨Ms, _, hMs_bd⟩ := hsys.exists_upperBound hs
  obtain ⟨Mφ, hMφ_pos, hMφ_bd⟩ := hφ_bdd
  have hkx_memLp : ∀ x : EuclideanSpace ℝ (Fin d),
      MemLp (fun z ↦ pD D s x z) 2 (volume.restrict D) := fun x ↦ by
    have hm : Measurable (fun z ↦ pD D s x z) :=
      hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    refine (integrableOn_const (C := Ms ^ 2) hD_bdd.measure_lt_top.ne).mono'
      (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hk.nonneg hs x z)
      ((hsys.killedFamily.le_ambient hD_open hs x z).trans (hMs_bd x z)) 2
  obtain ⟨x₀, hx₀⟩ := hD_ne
  let Kseq : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ {x | ((m : ℝ) + 1)⁻¹ ≤ boundaryDist D x}
  have hK_sub : ∀ m, Kseq m ⊆ D := fun m x hx ↦
    (boundaryDist_pos_iff hD_open hDc).mp (lt_of_lt_of_le (by positivity) hx)
  have hK_compact : ∀ m, IsCompact (Kseq m) := fun m ↦
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_Ici.preimage (continuous_boundaryDist D)) (hD_bdd.subset (hK_sub m))
  have hdiff_tendsto : Tendsto (fun m ↦ volume.real (D \ Kseq m)) atTop (𝓝 0) := by
    have hanti : Antitone (fun m ↦ D \ Kseq m) := fun m n hmn x hx ↦ by
      refine ⟨hx.1, fun hxn ↦ hx.2 ?_⟩
      change ((n : ℝ) + 1)⁻¹ ≤ boundaryDist D x
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by linarith)
      exact hinv.trans hxn
    have hempty : (⋂ m, D \ Kseq m) = ∅ := by
      ext x
      simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall,
        not_and, not_not]
      by_cases hx : x ∈ D
      · obtain ⟨m, hm⟩ := exists_nat_gt (boundaryDist D x)⁻¹
        refine ⟨m, fun _ ↦ ?_⟩
        change ((m : ℝ) + 1)⁻¹ ≤ boundaryDist D x
        rw [inv_le_comm₀ (by positivity) ((boundaryDist_pos_iff hD_open hDc).mpr hx)]
        linarith
      · exact ⟨0, fun h ↦ absurd h hx⟩
    have hm_t := MeasureTheory.tendsto_measure_iInter_atTop
      (μ := volume) (fun m ↦ (hD_open.measurableSet.diff
        (hK_compact m).isClosed.measurableSet).nullMeasurableSet)
      hanti ⟨0, (measure_mono sdiff_subset |>.trans_lt hD_bdd.measure_lt_top).ne⟩
    rw [hempty, measure_empty] at hm_t
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hm_t
  obtain ⟨m₁, hm₁⟩ := ((tendsto_order.mp hdiff_tendsto).2
    ((Real.exp (-eig * s) / (2 * Real.sqrt C₂ * Mφ)) ^ 2) (by positivity)).exists_forall_of_atTop
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (boundaryDist D x₀)⁻¹
  let m := max m₁ m₂
  let K := Kseq m
  have hK_sub_D : K ⊆ D := hK_sub m
  have hK_comp : IsCompact K := hK_compact m
  have hx₀_K : x₀ ∈ K := by
    change ((m : ℝ) + 1)⁻¹ ≤ boundaryDist D x₀
    rw [inv_le_comm₀ (by positivity) ((boundaryDist_pos_iff hD_open hDc).mpr hx₀)]
    have : (m₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right m₁ m₂
    linarith
  have hDK_small : volume.real (D \ K) ≤ (Real.exp (-eig * s) / (2 * Real.sqrt C₂ * Mφ)) ^ 2 :=
    (hm₁ m (le_max_left m₁ m₂)).le
  let β : ℝ := (2 * Mφ)⁻¹ * Real.exp (-eig * s)
  have hβ_pos : 0 < β := by positivity
  have hK_int_lower : ∀ x ∈ D, β * φ x ≤ ∫ z in K, pD D s x z := by
    intro x hx
    have htail : ∫ z in D \ K, pD D s x z * φ z ≤ (1 / 2) * Real.exp (-eig * s) * φ x := by
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        ((hkx_memLp x).mono_measure (Measure.restrict_mono (sdiff_subset (t := K)) le_rfl))
        (hφ_memLp.mono_measure (Measure.restrict_mono (sdiff_subset (t := K)) le_rfl))
      have h1 : ∫ z in D \ K, pD D s x z ^ 2 ≤ C₂ * φ x ^ 2 := by
        calc ∫ z in D \ K, pD D s x z ^ 2
            ≤ ∫ z in D, pD D s x z ^ 2 := setIntegral_mono_set
              ((memLp_two_iff_integrable_sq (hkx_memLp x).aestronglyMeasurable).mp (hkx_memLp x))
              (ae_of_all _ fun _ ↦ sq_nonneg _) sdiff_subset.eventuallySubset
          _ = ∫ z in D, pD D s x z * pD D s z x :=
              setIntegral_congr_fun hD_open.measurableSet fun z _ ↦ by
                rw [hk.symm hs z x, sq]
          _ = pD D (2 * s) x x := by
              rw [show 2 * s = s + s by ring, hk.chapmanKolmogorov hs hs x x]
          _ ≤ C₂ * φ x ^ 2 := hC₂_bd x hx
      have h2 : ∫ z in D \ K, φ z ^ 2 ≤ Mφ ^ 2 * volume.real (D \ K) := by
        have hm := setIntegral_mono_on (hφ2_int.mono_set sdiff_subset)
          (integrableOn_const (C := Mφ ^ 2) (hD_bdd.subset sdiff_subset).measure_lt_top.ne)
          (hD_open.measurableSet.diff hK_comp.isClosed.measurableSet) fun z hz ↦
          pow_le_pow_left₀ (hφ_pos z hz.1).le (hMφ_bd z hz.1) 2
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at hm
      have hsq_tail : (∫ z in D \ K, pD D s x z * φ z) ^ 2 ≤
          ((1 / 2) * Real.exp (-eig * s) * φ x) ^ 2 := by
        calc (∫ z in D \ K, pD D s x z * φ z) ^ 2
            ≤ (∫ z in D \ K, pD D s x z ^ 2) * (∫ z in D \ K, φ z ^ 2) := hcs
          _ ≤ (C₂ * φ x ^ 2) * (Mφ ^ 2 * volume.real (D \ K)) :=
              mul_le_mul h1 h2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ ≤ (C₂ * φ x ^ 2) *
                (Mφ ^ 2 * (Real.exp (-eig * s) / (2 * Real.sqrt C₂ * Mφ)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hDK_small (sq_nonneg _)) (by positivity)
          _ = ((1 / 2) * Real.exp (-eig * s) * φ x) ^ 2 := by
              have hsqC : Real.sqrt C₂ ^ 2 = C₂ := Real.sq_sqrt hC₂_pos.le
              field_simp [(Real.sqrt_pos.mpr hC₂_pos).ne', hMφ_pos.ne']; rw [hsqC]; ring
      have hnn_tail : 0 ≤ ∫ z in D \ K, pD D s x z * φ z :=
        setIntegral_nonneg (hD_open.measurableSet.diff hK_comp.isClosed.measurableSet)
          fun z hz ↦ mul_nonneg (hk.nonneg hs x z) (hφ_pos z hz.1).le
      have hnn_rhs : 0 ≤ (1 / 2) * Real.exp (-eig * s) * φ x :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos (-eig * s)).le) (hφ_pos x hx).le
      nlinarith
    have hmul_int : IntegrableOn (fun z ↦ pD D s x z * φ z) D volume := by
      have hm : Measurable (fun z ↦ pD D s x z) :=
        hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      refine (hφ_int.norm.const_mul Ms).mono'
        (hm.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hk.nonneg hs x z)]
      exact mul_le_mul_of_nonneg_right
        ((hsys.killedFamily.le_ambient hD_open hs x z).trans (hMs_bd x z)) (norm_nonneg _)
    have hsplit : (∫ z in K, pD D s x z * φ z) + (∫ z in D \ K, pD D s x z * φ z) =
        Real.exp (-eig * s) * φ x := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        (hD_open.measurableSet.diff hK_comp.isClosed.measurableSet)
        (hmul_int.mono_set hK_sub_D) (hmul_int.mono_set sdiff_subset),
        Set.union_sdiff_cancel hK_sub_D, hφ_eigt s hs x hx]
    have hK_le : ∫ z in K, pD D s x z * φ z ≤ Mφ * ∫ z in K, pD D s x z := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hmul_int.mono_set hK_sub_D)
        ((hk.integrableOn_set hs x K).const_mul Mφ) hK_comp.isClosed.measurableSet fun z hz ↦ by
        rw [mul_comm Mφ]
        exact mul_le_mul_of_nonneg_left (hMφ_bd z (hK_sub_D hz)) (hk.nonneg hs x z)
    have hhalf : (1 / 2) * Real.exp (-eig * s) * φ x ≤ Mφ * ∫ z in K, pD D s x z := by
      linarith
    dsimp only [β]
    rw [show (2 * Mφ)⁻¹ * Real.exp (-eig * s) * φ x =
      Mφ⁻¹ * ((1 / 2) * Real.exp (-eig * s) * φ x) by field_simp [hMφ_pos.ne']]
    exact (mul_le_mul_of_nonneg_left hhalf (inv_nonneg.mpr hMφ_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hMφ_pos.ne' _)
  have hI_le : s ≤ T₀ - 2 * s := by dsimp [s]; linarith [hT_le_T₀]
  have hcont_win : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D q.1 q.2.1 q.2.2) (Icc s (T₀ - 2 * s) ×ˢ (K ×ˢ K)) :=
    (hsys.killedFamily.continuousOn hD_open).mono fun q hq ↦
      ⟨lt_of_lt_of_le hs hq.1.1, hK_sub_D hq.2.1, hK_sub_D hq.2.2⟩
  obtain ⟨⟨r_min, z_min, w_min⟩, hmin_mem, hmin⟩ :=
    ((isCompact_Icc (a := s) (b := T₀ - 2 * s)).prod (hK_comp.prod hK_comp)).exists_isMinOn
      ⟨(s, x₀, x₀), ⟨le_rfl, hI_le⟩, hx₀_K, hx₀_K⟩ hcont_win
  let mK : ℝ := pD D r_min z_min w_min
  have hmK_pos : 0 < mK := pD_pos_of_isConnected hsys hD_open hD_conn
    (lt_of_lt_of_le hs hmin_mem.1.1) (hK_sub_D hmin_mem.2.1) (hK_sub_D hmin_mem.2.2)
  have hmK_le : ∀ r ∈ Icc s (T₀ - 2 * s), ∀ z ∈ K, ∀ w ∈ K, mK ≤ pD D r z w :=
    fun r hr z hz w hw ↦ isMinOn_iff.mp hmin (r, z, w) ⟨hr, hz, hw⟩
  have hwin_lower : ∀ {t : ℝ}, t ∈ Icc T T₀ → ∀ x ∈ D, ∀ y ∈ D,
      (mK * β ^ 2) * Real.exp (-eig * t) * φ x * φ y ≤ pD D t x y := by
    intro t ht x hx y hy
    let r : ℝ := t - 2 * s
    have hr_mem : r ∈ Icc s (T₀ - 2 * s) := ⟨by dsimp [r, s]; linarith [ht.1],
      by dsimp [r]; linarith [ht.2]⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hs hr_mem.1
    have hck1 : pD D t x y = ∫ z in D, pD D s x z * pD D (r + s) z y := by
      rw [← hk.chapmanKolmogorov hs (add_pos hr_pos hs) x y,
        show s + (r + s) = t by dsimp [r]; ring]
    have hinner_ge : ∀ z ∈ K, mK * (β * φ y) ≤ pD D (r + s) z y := fun z hz ↦ by
      rw [hk.chapmanKolmogorov hr_pos hs z y]
      calc mK * (β * φ y)
          ≤ mK * ∫ w in K, pD D s y w :=
            mul_le_mul_of_nonneg_left (hK_int_lower y hy) hmK_pos.le
        _ = ∫ w in K, mK * pD D s w y := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [hk.symm hs w y])
        _ ≤ ∫ w in K, pD D r z w * pD D s w y :=
            setIntegral_mono_on
              ((hk.integrableOn_set hs y K).congr (ae_of_all _ fun w ↦ hk.symm hs y w)
                |>.const_mul mK)
              ((hk.integrableOn_mul hr_pos hs z y).mono_set hK_sub_D)
              hK_comp.isClosed.measurableSet fun w hw ↦
              mul_le_mul_of_nonneg_right (hmK_le r hr_mem z hz w hw) (hk.nonneg hs w y)
        _ ≤ ∫ w in D, pD D r z w * pD D s w y :=
            setIntegral_mono_set (hk.integrableOn_mul hr_pos hs z y)
              (ae_of_all _ fun w ↦ mul_nonneg (hk.nonneg hr_pos z w) (hk.nonneg hs w y))
              hK_sub_D.eventuallySubset
    have hge_noexp : mK * β ^ 2 * φ x * φ y ≤ pD D t x y := by
      rw [hck1]
      calc mK * β ^ 2 * φ x * φ y
          = (β * φ x) * (mK * (β * φ y)) := by ring
        _ ≤ (∫ z in K, pD D s x z) * (mK * (β * φ y)) :=
            mul_le_mul_of_nonneg_right (hK_int_lower x hx)
              (mul_nonneg hmK_pos.le (mul_nonneg hβ_pos.le (hφ_pos y hy).le))
        _ = ∫ z in K, pD D s x z * (mK * (β * φ y)) := (integral_mul_const _ _).symm
        _ ≤ ∫ z in K, pD D s x z * pD D (r + s) z y :=
            setIntegral_mono_on ((hk.integrableOn_set hs x K).mul_const _)
              ((hk.integrableOn_mul hs (add_pos hr_pos hs) x y).mono_set hK_sub_D)
              hK_comp.isClosed.measurableSet fun z hz ↦
              mul_le_mul_of_nonneg_left (hinner_ge z hz) (hk.nonneg hs x z)
        _ ≤ ∫ z in D, pD D s x z * pD D (r + s) z y :=
            setIntegral_mono_set (hk.integrableOn_mul hs (add_pos hr_pos hs) x y)
              (ae_of_all _ fun z ↦ mul_nonneg (hk.nonneg hs x z)
                (hk.nonneg (add_pos hr_pos hs) z y)) hK_sub_D.eventuallySubset
    have hexp_le1 : Real.exp (-eig * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [heig_pos, hT.trans_le ht.1])
    calc (mK * β ^ 2) * Real.exp (-eig * t) * φ x * φ y
        = (mK * β ^ 2 * φ x * φ y) * Real.exp (-eig * t) := by ring
      _ ≤ (mK * β ^ 2 * φ x * φ y) * 1 := mul_le_mul_of_nonneg_left hexp_le1
          (by positivity [hφ_pos x hx, hφ_pos y hy])
      _ = mK * β ^ 2 * φ x * φ y := mul_one _
      _ ≤ pD D t x y := hge_noexp
  let c : ℝ := max (1 + A) (max 2 (mK * β ^ 2)⁻¹)
  have hc_ge1 : 1 ≤ c := (le_max_left (2 : ℝ) _).trans (le_max_right _ _) |>.trans' one_le_two
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  have hiu_eig : SatisfiesIntrinsicUltracontractivity (pD D) D eig T c φ := by
    refine ⟨heig_pos, hT, hc_ge1, hφ_meas, hφ_pos, hφ_int, hφ2_int,
      by rw [hφ2_one]; exact zero_lt_one, ?_, ?_⟩
    · intro t ht
      have ht_pos : 0 < t := hT.trans_le ht
      obtain ⟨Mt, _, hMt_bd⟩ := hsys.exists_upperBound ht_pos
      have hm : Measurable (fun x ↦ pD D t x x) :=
        hk.measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_id))
      refine (integrableOn_const (C := Mt) hD_bdd.measure_lt_top.ne).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hk.nonneg ht_pos x x)]
      exact (hsys.killedFamily.le_ambient hD_open ht_pos x x).trans (hMt_bd x x)
    · intro t ht x hx y hy
      refine ⟨?_, ?_⟩
      · rcases le_or_gt T₀ t with hge | hlt
        · have hc_inv : c⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ hc_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            norm_num
            exact (le_max_left 2 _).trans (le_max_right _ _)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_inv (Real.exp_pos _).le)
            (hφ_pos x hx).le) (hφ_pos y hy).le).trans (hlarge_lower hge x hx y hy)
        · have hc_inv : c⁻¹ ≤ mK * β ^ 2 := by
            rw [inv_le_comm₀ hc_pos (by positivity)]
            exact (le_max_right 2 _).trans (le_max_right _ _)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_inv (Real.exp_pos _).le)
            (hφ_pos x hx).le) (hφ_pos y hy).le).trans (hwin_lower ⟨ht, hlt.le⟩ x hx y hy)
      · exact (hupper ht x hx y hy).trans <| by
          have := mul_le_mul_of_nonneg_right (le_max_left (1 + A) (max 2 (mK * β ^ 2)⁻¹))
            (by positivity [hφ_pos x hx, hφ_pos y hy] :
              0 ≤ Real.exp (-eig * t) * φ x * φ y)
          dsimp only [c]; linarith
  refine ⟨c, hc_ge1, ?_⟩
  rwa [hiu_eig.principalDirichletEigenvalue_eq hD_open.measurableSet]

/-- Existence of a strictly positive bounded continuous $L^2$-normalized ground-state eigenfunction
$\varphi_1$ with strictly positive eigenvalue $\lambda_1 > 0$ for the killed semigroup on any
nonempty bounded connected open set $D \subseteq \mathbb{R}^d$, together with the Davies–Simon
intrinsic ultracontractivity reduction from diagonal upper bounds
$p_D(s, x, x) \le C(s)\,\varphi_1(x)^2$. -/
theorem exists_groundState_and_iu_criterion
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_ne : D.Nonempty) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conn : IsConnected D) :
    ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (eig : ℝ),
      0 < eig ∧
      Measurable φ ∧
      ContinuousOn φ D ∧
      (∀ x ∈ D, 0 < φ x) ∧
      (∀ x ∉ D, φ x = 0) ∧
      (∃ M > 0, ∀ x ∈ D, φ x ≤ M) ∧
      IntegrableOn φ D volume ∧
      IntegrableOn (fun x ↦ φ x ^ 2) D volume ∧
      (∫ x in D, φ x ^ 2) = 1 ∧
      (∀ t > 0, ∀ x ∈ D, ∫ y in D, pD D t x y * φ y = Real.exp (-eig * t) * φ x) ∧
      ((∀ s > 0, ∃ C > 0, ∀ x ∈ D, pD D s x x ≤ C * φ x ^ 2) →
        ∀ T > 0, ∃ c ≥ 1,
          SatisfiesIntrinsicUltracontractivity (pD D) D
            (principalDirichletEigenvalue (pD D) D volume) T c φ) := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨P, hP_coe, hP_norm, hP_symm, hP_comp, hP_pos, hP_compact⟩ :=
    exists_killedL2Semigroup hsys hD_open hD_bdd
  have hP1_ne : P one_pos ≠ 0 :=
    killedL2_P1_ne_zero hsys hD_ne hD_open hD_bdd hD_conn (hP_coe one_pos)
  obtain ⟨hμ₁_pos, v₀, hv₀_norm, hv₀_eig⟩ :=
    exists_top_eigenvector_of_isCompact_pos
      (hP_symm one_pos) (hP_pos one_pos) (hP_compact one_pos) hP1_ne
  set μ₁ : ℝ := ‖P one_pos‖
  let v₁ : Lp ℝ 2 (volume.restrict D) := (Lp.memLp v₀).abs.toLp (fun x ↦ |v₀ x|)
  have hv₁_ae : (v₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      fun x ↦ |v₀ x| :=
    MemLp.coeFn_toLp (Lp.memLp v₀).abs
  have hv₁_norm : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = 1 := by
      rw [l2_norm_sq_eq_setIntegral]
      have h1 : (∫ x in D, v₁ x ^ 2) = ∫ x in D, v₀ x ^ 2 :=
        integral_congr_ae (hv₁_ae.mono fun x hx ↦ by dsimp only; rw [hx, sq_abs])
      rw [h1, ← l2_norm_sq_eq_setIntegral, hv₀_norm, one_pow]
    nlinarith [norm_nonneg v₁]
  have hv₁_eig : P one_pos v₁ = μ₁ • v₁ :=
    killedL2_abs_eig hsys hD_open (hP_coe one_pos) hμ₁_pos v₀ hv₀_eig
  have hv₁_nn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ v₁ x :=
    hv₁_ae.mono fun x hx ↦ by rw [hx]; exact abs_nonneg _
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv₁_norm; exact zero_ne_one hv₁_norm
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    D.indicator (fun x ↦ μ₁⁻¹ * ∫ y in D, pD D 1 x y * v₁ y)
  have hφ_ae : φ =ᵐ[volume.restrict D] v₁ := by
    filter_upwards [ae_restrict_mem hD_open.measurableSet,
      hP_coe one_pos v₁, Lp.coeFn_smul μ₁ v₁] with x hx hPx hsm
    have hEq : (P one_pos v₁) x = (μ₁ • v₁) x :=
      congrArg (fun f : Lp ℝ 2 (volume.restrict D) ↦ f x) hv₁_eig
    simp only [φ, Set.indicator_of_mem hx]
    rw [← hPx, hEq, hsm, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hμ₁_pos.ne']
  have hφ_meas : Measurable φ := by
    have h1 : Measurable (fun x ↦ μ₁⁻¹ * ∫ y in D, pD D 1 x y * v₁ y) := by
      have hpm : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D 1 xy.1 xy.2 * (Lp.memLp v₁).aestronglyMeasurable.mk v₁ xy.2) :=
        (hk.measurable.comp (measurable_const.prodMk measurable_id)).mul
          ((Lp.memLp v₁).aestronglyMeasurable.measurable_mk.comp measurable_snd)
      have hEq : (fun x ↦ ∫ y in D, pD D 1 x y * v₁ y) =
          fun x ↦ ∫ y in D, pD D 1 x y * (Lp.memLp v₁).aestronglyMeasurable.mk v₁ y :=
        funext fun x ↦
          integral_congr_ae ((Lp.memLp v₁).aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by
            dsimp only; rw [hy])
      refine measurable_const.mul ?_
      rw [hEq]
      exact hpm.stronglyMeasurable.integral_prod_right'.measurable
    exact h1.indicator hD_open.measurableSet
  have hφ_cont : ContinuousOn φ D :=
    (continuousOn_const.mul
      (continuousOn_killedOp hsys hD_open one_pos ((Lp.memLp v₁).integrable one_le_two))).congr
      fun x hx ↦ Set.indicator_of_mem hx _
  have hφ_pos : ∀ x ∈ D, 0 < φ x := fun x hx ↦ by
    simp only [φ, Set.indicator_of_mem hx]
    exact killedL2_rep_pos hsys hD_open hD_bdd hD_conn hμ₁_pos v₁ hv₁_ne hv₁_nn x hx
  have hφ_zero_out : ∀ x ∉ D, φ x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  have hφ_bdd : ∃ M > 0, ∀ x ∈ D, φ x ≤ M := by
    obtain ⟨M₁, hM₁_pos, hM₁_bd⟩ := hsys.exists_upperBound one_pos
    have hv1_int : IntegrableOn v₁ D volume := (Lp.memLp v₁).integrable one_le_two
    refine ⟨μ₁⁻¹ * (M₁ * (∫ y in D, |v₁ y|) + 1), by
      have : 0 ≤ ∫ y in D, |v₁ y| := integral_nonneg fun _ ↦ abs_nonneg _
      positivity, fun x hx ↦ ?_⟩
    simp only [φ, Set.indicator_of_mem hx]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ₁_pos.le)
    calc ∫ y in D, pD D 1 x y * v₁ y
        ≤ ∫ y in D, M₁ * |v₁ y| := by
          refine setIntegral_mono_on ?_ (hv1_int.norm.const_mul M₁) hD_open.measurableSet
            fun y _ ↦ ?_
          · have hm : Measurable (fun y ↦ pD D 1 x y) :=
              hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            refine (hv1_int.norm.const_mul M₁).mono'
              (hm.aestronglyMeasurable.mul hv1_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
            rw [norm_mul, Real.norm_of_nonneg (hk.nonneg one_pos x y)]
            exact mul_le_mul_of_nonneg_right
              ((hsys.killedFamily.le_ambient hD_open one_pos x y).trans (hM₁_bd x y))
              (norm_nonneg _)
          · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hk.nonneg one_pos x y)).trans
              (mul_le_mul_of_nonneg_right
                ((hsys.killedFamily.le_ambient hD_open one_pos x y).trans (hM₁_bd x y))
                (abs_nonneg _))
      _ = M₁ * ∫ y in D, |v₁ y| := integral_const_mul _ _
      _ ≤ M₁ * (∫ y in D, |v₁ y|) + 1 := by linarith
  have hφ_memLp : MemLp φ 2 (volume.restrict D) := (Lp.memLp v₁).ae_eq hφ_ae.symm
  have hφ_int : IntegrableOn φ D volume := hφ_memLp.integrable one_le_two
  have hφ2_int : IntegrableOn (fun x ↦ φ x ^ 2) D volume :=
    (memLp_two_iff_integrable_sq hφ_memLp.aestronglyMeasurable).mp hφ_memLp
  have hφ2_one : ∫ x in D, φ x ^ 2 = 1 := by
    have hsq_eq : (∫ x in D, φ x ^ 2) = ∫ x in D, v₁ x ^ 2 :=
      integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hsq_eq, ← l2_norm_sq_eq_setIntegral, hv₁_norm, one_pow]
  have hφ_eig1 : ∀ x ∈ D, ∫ y in D, pD D 1 x y * φ y = μ₁ * φ x := fun x hx ↦ by
    have hEq : (∫ y in D, pD D 1 x y * φ y) = ∫ y in D, pD D 1 x y * v₁ y :=
      integral_congr_ae (hφ_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hEq]
    simp only [φ, Set.indicator_of_mem hx]
    field_simp [hμ₁_pos.ne']
  have hμ₁_lt1 : μ₁ < 1 :=
    killedL2_top_eigenvalue_lt_one hsys hD_ne hD_open hD_bdd hφ_meas hφ_pos hφ_int hφ2_int
      hφ2_one hφ_eig1
  let eig : ℝ := -Real.log μ₁
  have heig_pos : 0 < eig := neg_pos.mpr (Real.log_neg hμ₁_pos hμ₁_lt1)
  have hexp_eig : Real.exp (-eig) = μ₁ := by
    dsimp only [eig]; rw [neg_neg, Real.exp_log hμ₁_pos]
  have hsimple : ∀ w : Lp ℝ 2 (volume.restrict D),
      P one_pos w = Real.exp (-eig) • w → ∃ c : ℝ, w = c • v₁ := by
    rw [hexp_eig]
    exact killedL2_eig_simple hsys hD_ne hD_open hD_bdd hD_conn (hP_coe one_pos)
      hμ₁_pos hv₁_norm hv₁_eig hφ_ae hφ_pos
  obtain ⟨hPt_v1_eig, hφ_eigt⟩ :=
    killedL2_eig_all_times hsys hD_open hP_coe hP_norm hP_comp hP_pos hv₁_norm
      (by rwa [hexp_eig]) hsimple hφ_ae hφ_cont hφ_int
  obtain ⟨eig₂, heig₂_gt, hV_inv, hPr_orth_bound⟩ :=
    killedL2_orth_decay hP_coe hP_norm hP_symm hP_comp hP_pos (hP_compact one_pos)
      heig_pos hv₁_norm hexp_eig.symm hPt_v1_eig hsimple
  refine ⟨φ, eig, heig_pos, hφ_meas, hφ_cont, hφ_pos, hφ_zero_out, hφ_bdd, hφ_int,
    hφ2_int, hφ2_one, hφ_eigt, ?_⟩
  intro hdiag T hT
  obtain ⟨_, _, _, hT_le, hupper, hlarge⟩ :=
    killedL2_davies_simon_asymptotic hsys hD_open hD_bdd hP_coe heig₂_gt hv₁_norm hφ_ae hφ_pos
      hPt_v1_eig hφ_eigt hV_inv hPr_orth_bound hdiag hT
  exact killedL2_davies_simon_iu hsys hD_ne hD_open hD_bdd hD_conn heig_pos hT hT_le hφ_memLp
    hφ_meas hφ_pos hφ_bdd hφ_int hφ2_int hφ2_one hφ_eigt hdiag hupper hlarge

/-- Diagonal square domination $p_D(s, x, x) \le C(s)\,\varphi(x)^2$ follows immediately from
survival-probability domination $\mathrm{survivalProb}\,p_D\,D\,s\,x \le C(s)\,\varphi(x)$ via two
applications of Chapman–Kolmogorov and the ambient upper bound at time $s / 3$. -/
theorem diag_le_sq_of_survivalProb_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsurv : ∀ s > 0, ∃ C > 0, ∀ x ∈ D, survivalProb (pD D) D s x volume ≤ C * φ x) :
    ∀ s > 0, ∃ C > 0, ∀ x ∈ D, pD D s x x ≤ C * φ x ^ 2 := by
  intro s hs
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hs3 : 0 < s / 3 := by positivity
  obtain ⟨M, hM_pos, hM_bd⟩ := hsys.exists_upperBound hs3
  obtain ⟨C, hC_pos, hC_bd⟩ := hsurv (s / 3) hs3
  refine ⟨M * C ^ 2, by positivity, fun x hx ↦ ?_⟩
  have hck1 : pD D s x x = ∫ z in D, pD D (s / 3) x z * pD D (2 * (s / 3)) z x := by
    rw [← hk.chapmanKolmogorov hs3 (by positivity : 0 < 2 * (s / 3)) x x,
      show s / 3 + 2 * (s / 3) = s by ring]
  have hinner_le : ∀ z ∈ D,
      pD D (2 * (s / 3)) z x ≤ M * survivalProb (pD D) D (s / 3) x volume :=
    fun z _ ↦ by
      rw [show 2 * (s / 3) = s / 3 + s / 3 by ring, hk.chapmanKolmogorov hs3 hs3 z x,
        survivalProb_apply, ← integral_const_mul]
      refine setIntegral_mono_on (hk.integrableOn_mul hs3 hs3 z x)
        ((hk.integrableOn hs3 x).const_mul M) hD_open.measurableSet fun w _ ↦ ?_
      rw [hk.symm hs3 w x]
      exact mul_le_mul_of_nonneg_right
        ((hsys.killedFamily.le_ambient hD_open hs3 z w).trans (hM_bd z w)) (hk.nonneg hs3 x w)
  rw [hck1]
  calc ∫ z in D, pD D (s / 3) x z * pD D (2 * (s / 3)) z x
      ≤ ∫ z in D, pD D (s / 3) x z * (M * survivalProb (pD D) D (s / 3) x volume) :=
        setIntegral_mono_on (hk.integrableOn_mul hs3 (by positivity) x x)
          ((hk.integrableOn hs3 x).mul_const _) hD_open.measurableSet fun z hz ↦
          mul_le_mul_of_nonneg_left (hinner_le z hz) (hk.nonneg hs3 x z)
    _ = M * survivalProb (pD D) D (s / 3) x volume ^ 2 := by
        rw [integral_mul_const, ← survivalProb_apply]; ring
    _ ≤ M * (C * φ x) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hk.survivalProb_nonneg hs3 x) (hC_bd x hx) 2) hM_pos.le
    _ = (M * C ^ 2) * φ x ^ 2 := by ring

end GroundStateAndDaviesSimon

end ProbabilityTheory
