module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDirichletFatou
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashScale

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Global Ultracontractivity for Jump Hunt Heat Kernels

Global on-diagonal and off-diagonal ultracontractivity upper bound
$p_D(D, t, x, y) \le p(t, x, y) \le C_{\mathrm{diag}} \min(t, 1)^{-d/\alpha}$ derived from the
global small-time Nash inequality and dyadic-cube Fatou energy control.

## Main declarations

* `ProbabilityTheory.exists_global_heatKernel_upper_bound`: global ultracontractivity bound
  for any pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 4. Global Ultracontractivity from Global Small-Time Nash Inequality -/

section GlobalUltracontractivity

/-- Partition-based power-decay comparison requiring no differentiability: if $y : \mathbb{R} \to
\mathbb{R}$ is continuous and antitone on $(0, T]$ with $y(T) > 0$ and satisfies the backward
difference inequality $(y(s) - y(t))/(t - s) \ge \kappa\,y(t)^{1 + \theta}$ for all
$0 < s < t \le T$ ($\theta, \kappa > 0$), then $y(T) \le (\theta \kappa T)^{-1/\theta}$. -/
private lemma power_decay_of_antitone_diff {T θ κ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (hκ : 0 < κ)
    {y : ℝ → ℝ} (hcont : ContinuousOn y (Ioc 0 T)) (hanti : AntitoneOn y (Ioc 0 T))
    (hdiff : ∀ s t, 0 < s → s < t → t ≤ T → κ * y t ^ (1 + θ) ≤ (y s - y t) / (t - s))
    (hyT : 0 < y T) :
    y T ≤ (θ * κ * T) ^ (-1 / θ) := by
  have hy_pos : ∀ r ∈ Ioc 0 T, 0 < y r := fun r hr ↦
    hyT.trans_le (hanti hr ⟨hT, le_rfl⟩ hr.2)
  have hstep_eps : ∀ ε ∈ Ioo 0 T, θ * κ * (T - ε) ≤ y T ^ (-θ) := fun ε hε ↦ by
    have hcomp : IsCompact (Icc ε T) := isCompact_Icc
    have hcont_Icc : ContinuousOn y (Icc ε T) :=
      hcont.mono fun r hr ↦ ⟨hε.1.trans_le hr.1, hr.2⟩
    have hunif := hcomp.uniformContinuousOn_of_continuous hcont_Icc
    -- Show ∀ δ ∈ (0, 1), (1 - δ)^(1 + θ) * θ * κ * (T - ε) ≤ y T ^ (-θ)
    suffices happrox : ∀ η > 0, (1 - min η (1 / 2)) ^ (1 + θ) * (θ * κ * (T - ε)) ≤ y T ^ (-θ) by
      have htend : Tendsto (fun n : ℕ ↦ (1 - min (((n : ℝ) + 1)⁻¹) (1 / 2)) ^ (1 + θ) *
          (θ * κ * (T - ε))) atTop (nhds (θ * κ * (T - ε))) := by
        have h0 : Tendsto (fun n : ℕ ↦ min (((n : ℝ) + 1)⁻¹) (1 / 2)) atTop (nhds 0) := by
          simpa only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), Function.comp_apply] using
            (tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
                (tendsto_const_nhds (x := (1 : ℝ))))).min
              (tendsto_const_nhds (x := (1 / 2 : ℝ)))
        have h1 : Tendsto (fun n : ℕ ↦ (1 - min (((n : ℝ) + 1)⁻¹) (1 / 2)) ^ (1 + θ)) atTop
            (nhds ((1 - 0) ^ (1 + θ))) :=
          (Real.continuous_rpow_const (by positivity : 0 ≤ 1 + θ)).continuousAt.tendsto.comp
            (tendsto_const_nhds.sub h0)
        rw [sub_zero, Real.one_rpow] at h1
        simpa only [one_mul] using h1.mul_const _
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦ happrox _ (by positivity))
    intro η hη
    let δ : ℝ := min η (1 / 2)
    have hδ_pos : 0 < δ := lt_min hη (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hunif (δ * y T) (mul_pos hδ_pos hyT)
    obtain ⟨N, hN⟩ := exists_nat_gt ((T - ε) / ρ + 1)
    have hN_pos : 0 < N := by
      have : (1 : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt (by linarith [div_pos (sub_pos.mpr hε.2) hρ_pos]) hN
      exact_mod_cast (zero_lt_one.trans this)
    let t : ℕ → ℝ := fun k ↦ ε + (k : ℝ) * ((T - ε) / (N : ℝ))
    have ht_mem : ∀ k ≤ N, t k ∈ Icc ε T := fun k hk ↦ by
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      refine ⟨by
        dsimp only [t]
        have hnn : 0 ≤ (k : ℝ) * ((T - ε) / (N : ℝ)) := by
          have := sub_pos.mpr hε.2; positivity
        linarith, ?_⟩
      dsimp only [t]
      have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      have hmul : (k : ℝ) * ((T - ε) / (N : ℝ)) ≤ T - ε := by
        rw [mul_div_assoc', div_le_iff₀ hN_real]; nlinarith [sub_pos.mpr hε.2]
      linarith
    have hstep_k : ∀ k < N,
        (1 - δ) ^ (1 + θ) * (θ * κ * ((T - ε) / (N : ℝ))) ≤
          y (t (k + 1)) ^ (-θ) - y (t k) ^ (-θ) := fun k hk ↦ by
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have htk_mem := ht_mem k hk.le
      have htk1_mem := ht_mem (k + 1) hk
      have htk_lt : t k < t (k + 1) := by
        dsimp only [t]; push_cast; nlinarith [div_pos (sub_pos.mpr hε.2) hN_real]
      have hdt : t (k + 1) - t k = (T - ε) / (N : ℝ) := by dsimp only [t]; push_cast; ring
      have hdist : dist (t k) (t (k + 1)) < ρ := by
        rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub, hdt, div_lt_iff₀ hN_real]
        have : (T - ε) / ρ < (N : ℝ) := by linarith
        rwa [div_lt_iff₀ hρ_pos, mul_comm] at this
      have hydiff_lt : |y (t k) - y (t (k + 1))| < δ * y T := by
        simpa only [Real.dist_eq] using hρ (t k) htk_mem (t (k + 1)) htk1_mem hdist
      have hyk_pos : 0 < y (t k) := hy_pos (t k) ⟨hε.1.trans_le htk_mem.1, htk_mem.2⟩
      have hyk1_pos : 0 < y (t (k + 1)) := hy_pos (t (k + 1)) ⟨hε.1.trans_le htk1_mem.1, htk1_mem.2⟩
      have hyk1_le : y (t (k + 1)) ≤ y (t k) :=
        hanti ⟨hε.1.trans_le htk_mem.1, htk_mem.2⟩ ⟨hε.1.trans_le htk1_mem.1, htk1_mem.2⟩ htk_lt.le
      have hyT_le : y T ≤ y (t k) :=
        hanti ⟨hε.1.trans_le htk_mem.1, htk_mem.2⟩ ⟨hT, le_rfl⟩ htk_mem.2
      have hratio : 1 - δ ≤ y (t (k + 1)) / y (t k) := by
        have hsub : y (t k) - y (t (k + 1)) < δ * y (t k) :=
          ((abs_of_nonneg (sub_nonneg.mpr hyk1_le)).symm.trans_lt hydiff_lt).trans_le
            (mul_le_mul_of_nonneg_left hyT_le hδ_pos.le)
        rw [le_div_iff₀ hyk_pos]; linarith
      have hmvt : θ * y (t k) ^ (-(1 + θ)) * (y (t k) - y (t (k + 1))) ≤
          y (t (k + 1)) ^ (-θ) - y (t k) ^ (-θ) := by
        rcases hyk1_le.eq_or_lt with heq | hlt
        · simp [heq]
        · have hderiv : ∀ u ∈ Ioo (y (t (k + 1))) (y (t k)),
              HasDerivAt (fun z : ℝ ↦ z ^ (-θ)) ((-θ) * u ^ (-θ - 1)) u := fun u hu ↦
            Real.hasDerivAt_rpow_const (Or.inl (hyk1_pos.trans hu.1).ne')
          have hcont_pow : ContinuousOn (fun z : ℝ ↦ z ^ (-θ)) (Icc (y (t (k + 1))) (y (t k))) :=
            fun u hu ↦ (Real.continuousAt_rpow_const u (-θ)
              (Or.inl (hyk1_pos.trans_le hu.1).ne')).continuousWithinAt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (-θ))
            (fun u ↦ (-θ) * u ^ (-θ - 1)) hlt hcont_pow hderiv
          have hc_pos : 0 < c := hyk1_pos.trans hc.1
          have heq_mvt : y (t (k + 1)) ^ (-θ) - y (t k) ^ (-θ) =
              θ * c ^ (-(1 + θ)) * (y (t k) - y (t (k + 1))) := by
            rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
            have hexp : -θ - 1 = -(1 + θ) := by ring
            rw [hexp] at hslope
            linarith
          rw [heq_mvt]
          have hpow_le : y (t k) ^ (-(1 + θ)) ≤ c ^ (-(1 + θ)) :=
            Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hθ.le)
            (sub_nonneg.mpr hyk1_le)
      have hdiff_k := hdiff (t k) (t (k + 1)) (hε.1.trans_le htk_mem.1) htk_lt htk1_mem.2
      rw [hdt, le_div_iff₀ (div_pos (sub_pos.mpr hε.2) hN_real)] at hdiff_k
      have hpow_ratio : (1 - δ) ^ (1 + θ) ≤ y (t k) ^ (-(1 + θ)) * y (t (k + 1)) ^ (1 + θ) := by
        have h1 := Real.rpow_le_rpow (by linarith : 0 ≤ 1 - δ) hratio (by positivity : 0 ≤ 1 + θ)
        rw [Real.div_rpow hyk1_pos.le hyk_pos.le, div_eq_inv_mul,
          ← Real.rpow_neg hyk_pos.le] at h1
        exact h1
      calc (1 - δ) ^ (1 + θ) * (θ * κ * ((T - ε) / (N : ℝ)))
          = θ * ((1 - δ) ^ (1 + θ) * (κ * ((T - ε) / (N : ℝ)))) := by ring
        _ ≤ θ * ((y (t k) ^ (-(1 + θ)) * y (t (k + 1)) ^ (1 + θ)) *
              (κ * ((T - ε) / (N : ℝ)))) := by
            have := div_pos (sub_pos.mpr hε.2) hN_real; gcongr
        _ = θ * y (t k) ^ (-(1 + θ)) * (κ * y (t (k + 1)) ^ (1 + θ) * ((T - ε) / (N : ℝ))) := by
            ring
        _ ≤ θ * y (t k) ^ (-(1 + θ)) * (y (t k) - y (t (k + 1))) := by gcongr
        _ ≤ y (t (k + 1)) ^ (-θ) - y (t k) ^ (-θ) := hmvt
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun k hk ↦
      hstep_k k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun k ↦ y (t k) ^ (-θ))] at hsum
    have ht0 : t 0 = ε := by dsimp only [t]; simp
    have htN : t N = T := by
      dsimp only [t]
      have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN_real]; ring
    rw [ht0, htN] at hsum
    have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hcancel : (N : ℝ) * ((1 - δ) ^ (1 + θ) * (θ * κ * ((T - ε) / (N : ℝ)))) =
        (1 - δ) ^ (1 + θ) * (θ * κ * (T - ε)) := by field_simp [hN_real]
    rw [hcancel] at hsum
    have hyε_nn : 0 ≤ y ε ^ (-θ) := Real.rpow_nonneg (hy_pos ε ⟨hε.1, hε.2.le⟩).le _
    linarith
  have hge_T : θ * κ * T ≤ y T ^ (-θ) := by
    have htend :
        Tendsto (fun n : ℕ ↦ θ * κ * (T - T / ((n : ℝ) + 2))) atTop (nhds (θ * κ * T)) := by
      have h0 : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using (tendsto_const_nhds.sub h0).const_mul (θ * κ)
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ hstep_eps _ ⟨?_, ?_⟩)
    · exact div_pos hT (by positivity)
    · exact div_lt_self hT (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < θ * κ * T) hge_T
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hθ.le)
  rwa [← Real.rpow_mul hyT.le, show -θ * (-1 / θ) = 1 by field_simp [hθ.ne'],
    Real.rpow_one] at hrpow

/-- Continuity of $P_t f$ on $\mathbb{R}^d$ for compactly supported continuous $f$ and $t > 0$. -/
private lemma continuous_ambientSemigroup_of_hasCompactSupport {d : ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hkf : IsConservativeKilledHeatKernelFamily p pD) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) :
    Continuous (killedSemigroupOp pD Set.univ t f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport f
  have hK_comp : IsCompact K := hf_supp
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hB_comp : IsCompact (Metric.closedBall x₀ 1) := isCompact_closedBall x₀ 1
  have hcont_prod : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pD Set.univ t q.1 q.2 * f q.2)
      (Metric.closedBall x₀ 1 ×ˢ K) := by
    have hp_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD Set.univ t q.1 q.2) (Metric.closedBall x₀ 1 ×ˢ K) :=
      (hkf.continuousOn isOpen_univ).comp (continuous_const.prodMk continuous_id).continuousOn
        fun q _ ↦ ⟨ht, ⟨trivial, trivial⟩⟩
    exact hp_cont.mul (hf_cont.comp continuous_snd).continuousOn
  obtain ⟨M, hM⟩ := (hB_comp.prod hK_comp).exists_bound_of_continuousOn hcont_prod
  have hEq : ∀ x, killedSemigroupOp pD Set.univ t f x =
      ∫ y in K, pD Set.univ t x y * f y := fun x ↦ by
    rw [killedSemigroup_of_pos ht, setIntegral_univ, ← integral_indicator hK_comp.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ K
    · simp [hy]
    · rw [Set.indicator_of_notMem hy]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hcont_at : ContinuousAt (fun x ↦ ∫ y in K, pD Set.univ t x y * f y) x₀ := by
    refine continuousAt_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_
      (integrableOn_const hK_fin) ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hp_y : Continuous (fun y ↦ pD Set.univ t x y) :=
        continuousOn_univ.mp ((hkf.continuousOn isOpen_univ).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          fun _ _ ↦ ⟨ht, ⟨trivial, trivial⟩⟩)
      exact (hp_y.mul hf_cont).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
      filter_upwards [ae_restrict_mem hK_comp.measurableSet] with y hy
      exact (hM (x, y) ⟨hx, hy⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem hK_comp.measurableSet] with y _
      have hp_x : Continuous (fun x ↦ pD Set.univ t x y) :=
        continuousOn_univ.mp ((hkf.continuousOn isOpen_univ).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          fun _ _ ↦ ⟨ht, ⟨trivial, trivial⟩⟩)
      exact (hp_x.mul_const (f y)).continuousAt
  simpa only [funext hEq] using hcont_at

/-- **Global ultracontractivity bound**: there exists $C_{\mathrm{diag}} > 0$ depending only on the
admissible jump-kernel parameters such that for all $t > 0$, all open $D \subseteq \mathbb{R}^d$,
and all $x, y \in \mathbb{R}^d$,
$$p_D(D, t, x, y) \le p(t, x, y) \le C_{\mathrm{diag}}\,\min(t, 1)^{-d/\alpha}.$$ -/
theorem exists_global_heatKernel_upper_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C_diag > 0, ∀ {t : ℝ}, 0 < t → ∀ (x y : EuclideanSpace ℝ (Fin d)),
      p t x y ≤ C_diag * (min t 1) ^ (-(d : ℝ) / α) ∧
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        pD D t x y ≤ C_diag * (min t 1) ^ (-(d : ℝ) / α) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hsys.killedFamily.one_le_dim
  have hα₀ := hsys.admissible.alpha_pos
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ
  obtain ⟨C_N, hC_N, hNash⟩ := exists_univ_smallTime_nash hsys.admissible
  let β₀ : ℝ := α / (d : ℝ)
  have hβ₀_pos : 0 < β₀ := div_pos hα₀ hd_pos
  -- Step 1: L^1 → L^2 bound for all compactly supported Lipschitz f and all T > 0.
  have hL1L2 : ∀ {K_f : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ},
      HasCompactSupport f → LipschitzWith K_f f →
      ∀ {T : ℝ}, 0 < T →
        ∫ x, killedSemigroupOp pD Set.univ T f x ^ 2 ≤
          Real.exp (2 * T) * (C_N / (2 * β₀ * T)) ^ ((d : ℝ) / α) * (∫ x, |f x|) ^ 2 := by
    intro K_f f hf_supp hf_lip T hT
    have hf_cont : Continuous f := hf_lip.continuous
    have hf_meas : Measurable f := hf_cont.measurable
    have hf1 : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
    have hf2 : IntegrableOn (fun x ↦ f x ^ 2) Set.univ volume :=
      ((hf_cont.pow 2).integrable_of_hasCompactSupport
        (hf_supp.comp_left (zero_pow two_ne_zero))).integrableOn
    by_cases hL1_zero : ∫ x, |f x| = 0
    · have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hf1.abs).mp hL1_zero
      have hP0 : ∀ x, killedSemigroupOp pD Set.univ T f x = 0 := fun x ↦ by
        rw [killedSemigroup_of_pos hT, setIntegral_univ]
        refine integral_eq_zero_of_ae (hae0.mono fun y hy ↦ ?_)
        have : f y = 0 := abs_eq_zero.mp hy
        simp [this]
      simp only [hP0, zero_pow two_ne_zero, integral_zero]; positivity
    have hL1_pos : 0 < ∫ x, |f x| :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) (Ne.symm hL1_zero)
    let φ : ℝ → ℝ := fun r ↦ ∫ x in Set.univ, f x * killedSemigroupOp pD Set.univ (2 * r) f x
    let y : ℝ → ℝ := fun r ↦ Real.exp (-2 * r) * φ r
    obtain ⟨hψ_nn, hψ_anti, hψ_conv⟩ := convexOn_semigroup_inner hp hf_meas hf2
    have hφ_eq : ∀ r ≥ 0, φ r = ∫ x, killedSemigroupOp pD Set.univ r f x ^ 2 := fun r hr ↦ by
      dsimp only [φ]
      have hcomp : killedSemigroupOp pD Set.univ (2 * r) f =
          killedSemigroupOp pD Set.univ r (killedSemigroupOp pD Set.univ r f) := by
        ext x; rw [killedSemigroup_add hp hr hr hf_meas hf2 x, two_mul]
      rw [hcomp, killedSemigroup_symm hp hr hf_meas (measurable_killedSemigroup hp r hf_meas) hf2
        (killedSemigroup_l2_contraction hp hr hf_meas hf2).1, setIntegral_univ]
      simp_rw [sq]
    by_cases hyT0 : y T ≤ 0
    · have hφT0 : ∫ x, killedSemigroupOp pD Set.univ T f x ^ 2 ≤ 0 := by
        have hnn : 0 ≤ Real.exp (-2 * T) := (Real.exp_pos _).le
        have h0 : φ T ≤ 0 := nonpos_of_mul_nonpos_right hyT0 (Real.exp_pos _)
        rwa [hφ_eq T hT.le] at h0
      exact hφT0.trans (by positivity)
    push Not at hyT0
    have hφ_conv : ConvexOn ℝ (Ici (0 : ℝ)) φ := by
      refine ⟨convex_Ici 0, fun a ha b hb u v hu hv huv ↦ ?_⟩
      have h := hψ_conv.2 (x := 2 * a) (y := 2 * b)
        (mem_Ici.mpr (by linarith [mem_Ici.mp ha]))
        (mem_Ici.mpr (by linarith [mem_Ici.mp hb])) hu hv huv
      simpa only [φ, smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm (2 : ℝ)] using h
    have hφ_cont : ContinuousOn φ (Ioc 0 T) :=
      hφ_conv.continuousOn_interior.mono fun r hr ↦ by
        rw [interior_Ici]; exact hr.1
    have hy_cont : ContinuousOn y (Ioc 0 T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hφ_cont
    have hy_anti : AntitoneOn y (Ioc 0 T) := fun s hs t ht hst ↦
      mul_le_mul (Real.exp_le_exp.mpr (by linarith))
        (hψ_anti (mem_Ici.mpr (by linarith [hs.1])) (mem_Ici.mpr (by linarith [ht.1]))
          (by linarith))
        (hψ_nn (2 * t) (by linarith [ht.1])) (Real.exp_pos _).le
    let κ_ode : ℝ := 2 / (C_N * (∫ x, |f x|) ^ (2 * β₀))
    have hκ_pos : 0 < κ_ode := by positivity
    have hdiff : ∀ s t, 0 < s → s < t → t ≤ T →
        κ_ode * y t ^ (1 + β₀) ≤ (y s - y t) / (t - s) := fun s t hs hst htT ↦ by
      have hPt_l2 := killedSemigroup_l2_contraction hp (hs.trans hst).le hf_meas hf2
      have hPt_l1 := killedSemigroup_l1_contraction hp (hs.trans hst) hf_meas hf1.integrableOn
      have hPt_meas := measurable_killedSemigroup hp t hf_meas
      have hPt_cont := continuous_ambientSemigroup_of_hasCompactSupport hsys.killedFamily
        (hs.trans hst) hf_supp hf_cont
      -- Bound approxDirichletForm (P_t f) by (φ s - φ t) / (2 * (t - s))
      have happrox_le : ∀ h > 0,
          approxDirichletForm pD Set.univ h (killedSemigroupOp pD Set.univ t f)
            (killedSemigroupOp pD Set.univ t f) ≤ (φ s - φ t) / (2 * (t - s)) := fun h hh ↦ by
        rw [approxDirichletForm_eq_sub hp hh hPt_meas hPt_meas hPt_l2.1 hPt_l2.1]
        have h1 : ∫ x in Set.univ, killedSemigroupOp pD Set.univ t f x *
            killedSemigroupOp pD Set.univ t f x = φ t := by
          rw [hφ_eq t (hs.trans hst).le, setIntegral_univ]; simp_rw [sq]
        have h2 : ∫ x in Set.univ, killedSemigroupOp pD Set.univ t f x *
            killedSemigroupOp pD Set.univ h (killedSemigroupOp pD Set.univ t f) x =
            φ (t + h / 2) := by
          have ha : killedSemigroupOp pD Set.univ h (killedSemigroupOp pD Set.univ t f) =
              killedSemigroupOp pD Set.univ (h + t) f := by
            ext x; exact killedSemigroup_add hp hh.le (hs.trans hst).le hf_meas hf2 x
          have hb : killedSemigroupOp pD Set.univ (2 * (t + h / 2)) f =
              killedSemigroupOp pD Set.univ t (killedSemigroupOp pD Set.univ (h + t) f) := by
            ext x
            rw [killedSemigroup_add hp (hs.trans hst).le (by linarith) hf_meas hf2 x]
            congr 1; ring
          dsimp only [φ]
          rw [ha, hb, killedSemigroup_symm hp (hs.trans hst).le hf_meas
            (measurable_killedSemigroup hp (h + t) hf_meas) hf2
            (killedSemigroup_l2_contraction hp (by linarith) hf_meas hf2).1]
        rw [h1, h2]
        have hslope := hφ_conv.slope_mono_adjacent (x := s) (y := t) (z := t + h / 2)
          (mem_Ici.mpr hs.le) (mem_Ici.mpr (by linarith)) hst (by linarith)
        rw [add_sub_cancel_left] at hslope
        have hneg := neg_le_neg hslope
        have hrew : -((φ (t + h / 2) - φ t) / (h / 2)) = 2 * (h⁻¹ * (φ t - φ (t + h / 2))) := by
          field_simp [hh.ne']; ring
        have hrew2 : -((φ t - φ s) / (t - s)) = (φ s - φ t) / (t - s) := by ring
        rw [hrew, hrew2] at hneg
        have hhalf : (φ s - φ t) / (2 * (t - s)) = ((φ s - φ t) / (t - s)) / 2 := by
          rw [div_div, mul_comm (t - s) 2]
        rw [hhalf]
        linarith
      have hME_nn : 0 ≤ (φ s - φ t) / (2 * (t - s)) :=
        div_nonneg (sub_nonneg.mpr (hψ_anti (mem_Ici.mpr (by linarith))
          (mem_Ici.mpr (by linarith)) (by linarith))) (by linarith)
      obtain ⟨hPt_dom, hPt_E⟩ := mem_dirichletDomain_and_form_le_of_approxDirichletForm_le
        hsys isOpen_univ hPt_cont.continuousOn hPt_meas hPt_l2.1 hME_nn happrox_le
      have hN_apply := hNash (killedSemigroupOp pD Set.univ t f)
        ⟨hPt_dom, by simpa only [integrableOn_univ] using hPt_l2.1,
          by simpa only [integrableOn_univ] using hPt_l1.1⟩
      dsimp only at hN_apply
      have h2ν : 2 / (2 * (d : ℝ) / α) = β₀ := by dsimp only [β₀]; field_simp [hd_pos.ne', hα₀.ne']
      have h4ν : 4 / (2 * (d : ℝ) / α) = 2 * β₀ := by
        dsimp only [β₀]; field_simp [hd_pos.ne', hα₀.ne']; ring
      rw [h2ν, h4ν, ← hφ_eq t (hs.trans hst).le] at hN_apply
      have hsq_eq : (∫ x, killedSemigroupOp pD Set.univ t f x *
          killedSemigroupOp pD Set.univ t f x) = φ t := by
        rw [hφ_eq t (hs.trans hst).le]; simp_rw [sq]
      rw [hsq_eq] at hN_apply
      have hL1_le : (∫ x, |killedSemigroupOp pD Set.univ t f x|) ^ (2 * β₀) ≤
          (∫ x, |f x|) ^ (2 * β₀) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _)
          (by simpa only [setIntegral_univ] using hPt_l1.2) (by positivity)
      have hform_nn : 0 ≤ (1 / 2 : ℝ) *
          nonlocalEuclideanDirichletForm β α ψ κ Set.univ (killedSemigroupOp pD Set.univ t f)
            (killedSemigroupOp pD Set.univ t f) + φ t :=
        add_nonneg (mul_nonneg (by norm_num) (nonlocalEuclideanDirichletForm_self_nonneg
          hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff _ _))
          (hψ_nn (2 * t) (by linarith))
      have hN_ub : φ t ^ (1 + β₀) ≤
          C_N * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (killedSemigroupOp pD Set.univ t f) (killedSemigroupOp pD Set.univ t f) + φ t) *
            (∫ x, |f x|) ^ (2 * β₀) :=
        hN_apply.trans (mul_le_mul_of_nonneg_left hL1_le (mul_nonneg hC_N.le hform_nn))
      have hexp_diff : 2 * (t - s) * Real.exp (-2 * t) ≤ Real.exp (-2 * s) - Real.exp (-2 * t) := by
        have h1 := Real.add_one_le_exp (2 * (t - s))
        have h2 : Real.exp (-2 * s) = Real.exp (-2 * t) * Real.exp (2 * (t - s)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2]; nlinarith [Real.exp_pos (-2 * t)]
      have hy_diff : 2 * (t - s) * Real.exp (-2 * t) *
          ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (killedSemigroupOp pD Set.univ t f) (killedSemigroupOp pD Set.univ t f) + φ t) ≤
          y s - y t := by
        have hφ_sub : 0 ≤ φ s - φ t :=
          sub_nonneg.mpr (hψ_anti (mem_Ici.mpr (by linarith))
            (mem_Ici.mpr (by linarith)) (by linarith))
        have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-2 * s) := Real.exp_le_exp.mpr (by linarith)
        have hE_mul : (t - s) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (killedSemigroupOp pD Set.univ t f) (killedSemigroupOp pD Set.univ t f) ≤
              φ s - φ t := by
          rw [le_div_iff₀ (by linarith : 0 < 2 * (t - s))] at hPt_E
          linarith
        dsimp only [y]
        calc 2 * (t - s) * Real.exp (-2 * t) *
              ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
                (killedSemigroupOp pD Set.univ t f) (killedSemigroupOp pD Set.univ t f) + φ t)
            = Real.exp (-2 * t) * ((t - s) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
                (killedSemigroupOp pD Set.univ t f) (killedSemigroupOp pD Set.univ t f)) +
              (2 * (t - s) * Real.exp (-2 * t)) * φ t := by ring
          _ ≤ Real.exp (-2 * s) * (φ s - φ t) + (Real.exp (-2 * s) - Real.exp (-2 * t)) * φ t :=
              add_le_add (mul_le_mul hexp_le hE_mul
                (mul_nonneg (by linarith) (nonlocalEuclideanDirichletForm_self_nonneg
                  hsys.admissible.hasTemperingProfile
                  hsys.admissible.hasEllipticHolderJumpCoeff _ _))
                (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_right hexp_diff (hψ_nn (2 * t) (by linarith)))
          _ = Real.exp (-2 * s) * φ s - Real.exp (-2 * t) * φ t := by ring
      have hyt_pow : y t ^ (1 + β₀) ≤ Real.exp (-2 * t) * φ t ^ (1 + β₀) := by
        dsimp only [y]
        rw [Real.mul_rpow (Real.exp_pos _).le (hψ_nn (2 * t) (by linarith)),
          ← Real.exp_mul]
        have hexp_le : Real.exp (-2 * t * (1 + β₀)) ≤ Real.exp (-2 * t) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.trans hst, hβ₀_pos])
        exact mul_le_mul_of_nonneg_right hexp_le
          (Real.rpow_nonneg (hψ_nn (2 * t) (by linarith)) _)
      rw [le_div_iff₀ (sub_pos.mpr hst)]
      have h1 : κ_ode * y t ^ (1 + β₀) * (t - s) ≤
          2 * (t - s) * Real.exp (-2 * t) *
            ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (killedSemigroupOp pD Set.univ t f) (killedSemigroupOp pD Set.univ t f) + φ t) := by
        have hC_pos : 0 < C_N * (∫ x, |f x|) ^ (2 * β₀) := by positivity
        dsimp only [κ_ode]
        have hN_div : φ t ^ (1 + β₀) / (C_N * (∫ x, |f x|) ^ (2 * β₀)) ≤
            (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
              (killedSemigroupOp pD Set.univ t f) (killedSemigroupOp pD Set.univ t f) + φ t := by
          rw [div_le_iff₀ hC_pos]; linarith
        calc 2 / (C_N * (∫ x, |f x|) ^ (2 * β₀)) * y t ^ (1 + β₀) * (t - s)
            ≤ 2 / (C_N * (∫ x, |f x|) ^ (2 * β₀)) * (Real.exp (-2 * t) * φ t ^ (1 + β₀)) *
                (t - s) := by
              have := sub_pos.mpr hst; gcongr
          _ = 2 * (t - s) * Real.exp (-2 * t) *
                (φ t ^ (1 + β₀) / (C_N * (∫ x, |f x|) ^ (2 * β₀))) := by ring
          _ ≤ 2 * (t - s) * Real.exp (-2 * t) *
                ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
                  (killedSemigroupOp pD Set.univ t f)
                  (killedSemigroupOp pD Set.univ t f) + φ t) := by
              have := sub_pos.mpr hst; have := Real.exp_pos (-2 * t); gcongr
      exact h1.trans hy_diff
    have hdecay := power_decay_of_antitone_diff hT hβ₀_pos hκ_pos hy_cont hy_anti hdiff hyT0
    have hrhs_eq : (β₀ * κ_ode * T) ^ (-1 / β₀) =
        (C_N / (2 * β₀ * T)) ^ ((d : ℝ) / α) * (∫ x, |f x|) ^ 2 := by
      have hinv : -1 / β₀ = -((d : ℝ) / α) := by dsimp only [β₀]; field_simp [hd_pos.ne', hα₀.ne']
      rw [hinv, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      have harg : (β₀ * κ_ode * T)⁻¹ = (C_N / (2 * β₀ * T)) * (∫ x, |f x|) ^ (2 * β₀) := by
        dsimp only [κ_ode]
        field_simp [hβ₀_pos.ne', hT.ne', hC_N.ne', (Real.rpow_pos_of_pos hL1_pos (2 * β₀)).ne']
      rw [harg, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL1_pos.le,
        show 2 * β₀ * ((d : ℝ) / α) = 2 by dsimp only [β₀]; field_simp [hd_pos.ne', hα₀.ne'],
        Real.rpow_two]
    rw [hrhs_eq] at hdecay
    have hmul := mul_le_mul_of_nonneg_left hdecay (Real.exp_pos (2 * T)).le
    have hLHS : Real.exp (2 * T) * y T = ∫ x, killedSemigroupOp pD Set.univ T f x ^ 2 := by
      dsimp only [y]
      rw [← mul_assoc, ← Real.exp_add, show 2 * T + -2 * T = 0 by ring, Real.exp_zero, one_mul,
        hφ_eq T hT.le]
    rw [hLHS] at hmul
    linarith
  -- Step 2: Pointwise bound for t ∈ (0, 1] by duality and normalized radial tents.
  let C_diag : ℝ := Real.exp 1 * (C_N / β₀) ^ ((d : ℝ) / α)
  have hC_diag_pos : 0 < C_diag := by positivity
  have hsmall : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C_diag * t ^ (-(d : ℝ) / α) := fun {t} ht ht1 x y ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hp_cont : ContinuousAt
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2) (x, y) := by
      have h1 := (hsys.killedFamily.continuousOn isOpen_univ).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (s := Set.univ) fun _ _ ↦ ⟨ht, ⟨trivial, trivial⟩⟩
      rw [hsys.killedFamily.pD_univ] at h1
      exact h1.continuousAt Filter.univ_mem
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hp_cont ε hε
    let tent : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z u ↦ max 0 (1 - r⁻¹ * dist u z)
    have htent_lip : ∀ z, LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr_pos.le⟩ (tent z) := fun z ↦
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        dsimp only [tent, NNReal.coe_mk]
        rw [Real.dist_eq]
        calc |max (0 : ℝ) (1 - r⁻¹ * dist u z) - max (0 : ℝ) (1 - r⁻¹ * dist v z)|
            ≤ |(1 - r⁻¹ * dist u z) - (1 - r⁻¹ * dist v z)| :=
              (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
          _ = r⁻¹ * |dist u z - dist v z| := by
              rw [show (1 - r⁻¹ * dist u z) - (1 - r⁻¹ * dist v z) =
                -(r⁻¹ * (dist u z - dist v z)) by ring, abs_neg, abs_mul,
                abs_of_pos (inv_pos.mpr hr_pos)]
          _ ≤ r⁻¹ * dist u v := mul_le_mul_of_nonneg_left (abs_dist_sub_le u v z)
              (inv_nonneg.mpr hr_pos.le)
    have htent_supp : ∀ z, HasCompactSupport (tent z) := fun z ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z r) fun u hu ↦ by
        by_contra hnot
        have hgt : r < dist u z := not_le.mp (by simpa only [Metric.mem_closedBall] using hnot)
        have h1 : 1 - r⁻¹ * dist u z ≤ 0 := by
          have : 1 < r⁻¹ * dist u z := by rwa [inv_mul_eq_div, one_lt_div hr_pos]
          linarith
        exact hu (by dsimp only [tent]; exact max_eq_left h1)
    have htent_pos_int : ∀ z, 0 < ∫ u, tent z u := fun z ↦ by
      have hint : Integrable (tent z) volume :=
        (htent_lip z).continuous.integrable_of_hasCompactSupport (htent_supp z)
      have hball : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ))
          (Metric.ball z (r / 2)) volume :=
        integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      have hle : ∫ u in Metric.ball z (r / 2), (1 / 2 : ℝ) ≤ ∫ u, tent z u := by
        refine (setIntegral_mono_on hball hint.integrableOn Metric.isOpen_ball.measurableSet
          fun u hu ↦ ?_).trans (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ le_max_left _ _))
        have hdu : dist u z < r / 2 := Metric.mem_ball.mp hu
        have h1 : 1 / 2 ≤ 1 - r⁻¹ * dist u z := by
          have : r⁻¹ * dist u z < 1 / 2 := by
            rw [inv_mul_eq_div, div_lt_div_iff₀ hr_pos zero_lt_two]; linarith
          linarith
        exact h1.trans (le_max_right _ _)
      rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d z (half_pos hr_pos)] at hle
      have := volume_real_unitBall_pos d
      have hpos : 0 < (r / 2) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (1 / 2 : ℝ) := by positivity
      linarith
    let f_x : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (∫ w, tent x w)⁻¹ * tent x u
    let f_y : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (∫ w, tent y w)⁻¹ * tent y v
    have hfx_int1 : ∫ u, f_x u = 1 := by
      dsimp only [f_x]; rw [integral_const_mul, inv_mul_cancel₀ (htent_pos_int x).ne']
    have hfy_int1 : ∫ v, f_y v = 1 := by
      dsimp only [f_y]; rw [integral_const_mul, inv_mul_cancel₀ (htent_pos_int y).ne']
    have hfx_abs1 : ∫ u, |f_x u| = 1 := by
      rw [show (fun u ↦ |f_x u|) = f_x by ext u; exact abs_of_nonneg (mul_nonneg
        (inv_nonneg.mpr (htent_pos_int x).le) (le_max_left _ _)), hfx_int1]
    have hfy_abs1 : ∫ v, |f_y v| = 1 := by
      rw [show (fun v ↦ |f_y v|) = f_y by ext v; exact abs_of_nonneg (mul_nonneg
        (inv_nonneg.mpr (htent_pos_int y).le) (le_max_left _ _)), hfy_int1]
    let cx : ℝ≥0 := ⟨(∫ w, tent x w)⁻¹, inv_nonneg.mpr (htent_pos_int x).le⟩
    let cy : ℝ≥0 := ⟨(∫ w, tent y w)⁻¹, inv_nonneg.mpr (htent_pos_int y).le⟩
    let cr : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr_pos.le⟩
    have hfx_lip : LipschitzWith (cx * cr) f_x :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        dsimp only [f_x]
        rw [NNReal.coe_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (htent_pos_int x).le), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((htent_lip x).dist_le_mul u v)
          (inv_nonneg.mpr (htent_pos_int x).le)
    have hfy_lip : LipschitzWith (cy * cr) f_y :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        dsimp only [f_y]
        rw [NNReal.coe_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (htent_pos_int y).le), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((htent_lip y).dist_le_mul u v)
          (inv_nonneg.mpr (htent_pos_int y).le)
    have hfx_supp : HasCompactSupport f_x := (htent_supp x).mul_left
    have hfy_supp : HasCompactSupport f_y := (htent_supp y).mul_left
    have hfx_meas : Measurable f_x := hfx_lip.continuous.measurable
    have hfy_meas : Measurable f_y := hfy_lip.continuous.measurable
    have hfx2 : IntegrableOn (fun u ↦ f_x u ^ 2) Set.univ volume :=
      ((hfx_lip.continuous.pow 2).integrable_of_hasCompactSupport
        (hfx_supp.comp_left (zero_pow two_ne_zero))).integrableOn
    have hfy2 : IntegrableOn (fun v ↦ f_y v ^ 2) Set.univ volume :=
      ((hfy_lip.continuous.pow 2).integrable_of_hasCompactSupport
        (hfy_supp.comp_left (zero_pow two_ne_zero))).integrableOn
    have hprod_int := integrableOn_prod_mul_pD hp ht hfx_meas hfy_meas hfx2 hfy2
    rw [Set.univ_prod_univ, integrableOn_univ] at hprod_int
    have hlower : p t x y - ε ≤ ∫ u, f_x u * killedSemigroupOp pD Set.univ t f_y u := by
      have h1 : p t x y - ε = ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (p t x y - ε) * (f_x q.1 * f_y q.2) ∂(volume.prod volume) := by
        rw [integral_const_mul, integral_prod_mul, hfx_int1, hfy_int1, mul_one, mul_one]
      have h2 : ∫ u, f_x u * killedSemigroupOp pD Set.univ t f_y u =
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            f_x q.1 * f_y q.2 * p t q.1 q.2 ∂(volume.prod volume) := by
        rw [← hsys.killedFamily.pD_univ, integral_prod _ hprod_int]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [killedSemigroup_of_pos ht, setIntegral_univ, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
      rw [h1, h2]
      have hfx1 : Integrable f_x volume :=
        hfx_lip.continuous.integrable_of_hasCompactSupport hfx_supp
      have hfy1 : Integrable f_y volume :=
        hfy_lip.continuous.integrable_of_hasCompactSupport hfy_supp
      refine integral_mono ((hfx1.mul_prod hfy1).const_mul (p t x y - ε))
        (by simpa only [hsys.killedFamily.pD_univ] using hprod_int) fun q ↦ ?_
      by_cases hball : dist q.1 x < r ∧ dist q.2 y < r
      · have hdq : dist q (x, y) < r := by rw [Prod.dist_eq]; exact max_lt hball.1 hball.2
        have hp_ge : p t x y - ε < p t q.1 q.2 := by
          have := hr hdq; rw [Real.dist_eq] at this; linarith [(abs_sub_lt_iff.mp this).2]
        have hnn : 0 ≤ f_x q.1 * f_y q.2 := mul_nonneg
          (mul_nonneg (inv_nonneg.mpr (htent_pos_int x).le) (le_max_left _ _))
          (mul_nonneg (inv_nonneg.mpr (htent_pos_int y).le) (le_max_left _ _))
        rw [mul_comm (p t x y - ε)]
        exact mul_le_mul_of_nonneg_left hp_ge.le hnn
      · have hzero : f_x q.1 * f_y q.2 = 0 := by
          rw [not_and_or] at hball
          rcases hball with h1 | h2
          · push Not at h1
            have : 1 - r⁻¹ * dist q.1 x ≤ 0 := by
              have : 1 ≤ r⁻¹ * dist q.1 x := by rwa [inv_mul_eq_div, one_le_div hr_pos]
              linarith
            simp [f_x, tent, max_eq_left this]
          · push Not at h2
            have : 1 - r⁻¹ * dist q.2 y ≤ 0 := by
              have : 1 ≤ r⁻¹ * dist q.2 y := by rwa [inv_mul_eq_div, one_le_div hr_pos]
              linarith
            simp [f_y, tent, max_eq_left this]
        simp [hzero]
    have hupper : ∫ u, f_x u * killedSemigroupOp pD Set.univ t f_y u ≤
        C_diag * t ^ (-(d : ℝ) / α) := by
      have hcomp : killedSemigroupOp pD Set.univ t f_y =
          killedSemigroupOp pD Set.univ (t / 2) (killedSemigroupOp pD Set.univ (t / 2) f_y) := by
        ext u; rw [killedSemigroup_add hp (half_pos ht).le (half_pos ht).le hfy_meas hfy2 u,
          add_halves]
      have hsymm : ∫ u, f_x u * killedSemigroupOp pD Set.univ t f_y u =
          ∫ u, killedSemigroupOp pD Set.univ (t / 2) f_x u *
            killedSemigroupOp pD Set.univ (t / 2) f_y u := by
        rw [← setIntegral_univ, hcomp, killedSemigroup_symm hp (half_pos ht).le hfx_meas
          (measurable_killedSemigroup hp (t / 2) hfy_meas) hfx2
          (killedSemigroup_l2_contraction hp (half_pos ht).le hfy_meas hfy2).1, setIntegral_univ]
      rw [hsymm]
      have hPx_2 := (killedSemigroup_l2_contraction hp (half_pos ht).le hfx_meas hfx2).1
      have hPy_2 := (killedSemigroup_l2_contraction hp (half_pos ht).le hfy_meas hfy2).1
      rw [integrableOn_univ] at hPx_2 hPy_2
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        ((memLp_two_iff_integrable_sq
          (measurable_killedSemigroup hp (t / 2) hfx_meas).aestronglyMeasurable).mpr hPx_2)
        ((memLp_two_iff_integrable_sq
          (measurable_killedSemigroup hp (t / 2) hfy_meas).aestronglyMeasurable).mpr hPy_2)
      have hbx := hL1L2 hfx_supp hfx_lip (half_pos ht)
      have hby := hL1L2 hfy_supp hfy_lip (half_pos ht)
      rw [hfx_abs1, one_pow, mul_one] at hbx
      rw [hfy_abs1, one_pow, mul_one] at hby
      have hB_eq : Real.exp (2 * (t / 2)) * (C_N / (2 * β₀ * (t / 2))) ^ ((d : ℝ) / α) =
          Real.exp t * (C_N / β₀) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) := by
        have h2t : 2 * (t / 2) = t := by ring
        have h2βt : 2 * β₀ * (t / 2) = β₀ * t := by ring
        rw [h2t, h2βt, show C_N / (β₀ * t) = (C_N / β₀) * t⁻¹ by field_simp [hβ₀_pos.ne', ht.ne'],
          Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le),
          Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]
        ring
      rw [hB_eq] at hbx hby
      have hB_le : Real.exp t * (C_N / β₀) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) ≤
          C_diag * t ^ (-(d : ℝ) / α) := by
        dsimp only [C_diag]
        have hexp : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
        gcongr
      have hsq_le : (∫ u, killedSemigroupOp pD Set.univ (t / 2) f_x u *
          killedSemigroupOp pD Set.univ (t / 2) f_y u) ^ 2 ≤
          (C_diag * t ^ (-(d : ℝ) / α)) ^ 2 := by
        rw [sq (C_diag * t ^ (-(d : ℝ) / α))]
        exact hcs.trans (mul_le_mul (hbx.trans hB_le) (hby.trans hB_le)
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
      exact le_of_sq_le_sq hsq_le (by positivity)
    linarith
  -- Step 3: Extend to all t > 0 via Chapman–Kolmogorov at time 1 + (t - 1).
  refine ⟨C_diag, hC_diag_pos, fun {t} ht x y ↦ ?_⟩
  have hp_le : p t x y ≤ C_diag * (min t 1) ^ (-(d : ℝ) / α) := by
    by_cases ht1 : t ≤ 1
    · rw [min_eq_left ht1]; exact hsmall ht ht1 x y
    · push Not at ht1
      rw [min_eq_right ht1.le, Real.one_rpow, mul_one]
      have hck := (hsys.killedFamily.isSymmetricSubMarkovDensity_ambient).chapmanKolmogorov
        zero_lt_one (sub_pos.mpr ht1) x y
      rw [add_sub_cancel] at hck
      rw [hck]
      have h1 : ∀ z, p 1 x z * p (t - 1) z y ≤ C_diag * p (t - 1) y z := fun z ↦ by
        rw [(hsys.killedFamily.isSymmetricSubMarkovDensity_ambient).symm (sub_pos.mpr ht1) z y]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.one_rpow, mul_one] using hsmall zero_lt_one le_rfl x z)
          ((hsys.killedFamily.isSymmetricSubMarkovDensity_ambient).nonneg (sub_pos.mpr ht1) y z)
      have hint1 := (hsys.killedFamily.isSymmetricSubMarkovDensity_ambient).integrableOn_mul
        zero_lt_one (sub_pos.mpr ht1) x y
      have hint2 := ((hsys.killedFamily.isSymmetricSubMarkovDensity_ambient).integrableOn
        (sub_pos.mpr ht1) y).const_mul C_diag
      calc ∫ z in Set.univ, p 1 x z * p (t - 1) z y
          ≤ ∫ z in Set.univ, C_diag * p (t - 1) y z := integral_mono hint1 hint2 h1
        _ = C_diag * survivalProb p Set.univ (t - 1) y volume := by
            rw [integral_const_mul, survivalProb_apply]
        _ ≤ C_diag := mul_le_of_le_one_right hC_diag_pos.le
            ((hsys.killedFamily.isSymmetricSubMarkovDensity_ambient).survivalProb_le_one
              (sub_pos.mpr ht1) y)
  exact ⟨hp_le, fun hD ↦ (hsys.killedFamily.le_ambient hD ht x y).trans hp_le⟩

end GlobalUltracontractivity

end ProbabilityTheory
