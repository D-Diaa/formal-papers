module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliLines
public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Removable Singularities, Subharmonic Liouville Theorem, and Total Vanishing Order Bound

Proves three key ingredients for Bharali–Stensønes bivariate bumping:
1. **Continuous 1-point and finite-set removable singularities** for plurisubharmonic functions on
   any complex normed space (`isPlurisubharmonicOn_of_sdiff_singleton`,
   `isPlurisubharmonicOn_of_sdiff_finset`), via the planar Poisson integral and the compact
   boundary maximum principle.
2. **Subharmonic Liouville theorem** (`eq_const_of_isPlurisubharmonicOn_bddAbove_complex`): every
   continuous real-valued subharmonic function bounded above on `ℂ` is constant.
3. **Log-subharmonicity of `u(z, 1)`** (`isPlurisubharmonicOn_log_circAvgPoly_slice`) and the
   strict total vanishing-order inequality **`sum_mult_lt_k`**: `∑ j : Fin r, p j < k` whenever
   `P = hermitianPart Q` has no homogeneous holomorphic harmonic level curve.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Topology

namespace Complex

section RemovableAndLiouville

/-- On `ℂ`, the real Laplacian `Laplacian.laplacian g z` equals `4 * (leviForm g z 1 1).re`. -/
theorem laplacian_eq_four_mul_re_leviForm (g : ℂ → ℝ) (z : ℂ) :
    Laplacian.laplacian g z = 4 * (TauCeti.leviForm g z 1 1).re := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    Complex.orthonormalBasisOneI) z, Fin.sum_univ_two, TauCeti.re_leviForm_apply]
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    iteratedFDeriv_two_apply, smul_eq_mul, mul_one]
  ring

/-- The Levi form of a planar harmonic function vanishes identically on its open domain. -/
theorem re_leviForm_eq_zero_of_harmonicOnNhd_complex {g : ℂ → ℝ} {U : Set ℂ}
    (hharm : InnerProductSpace.HarmonicOnNhd g U) {z : ℂ} (hz : z ∈ U) (w : ℂ) :
    (TauCeti.leviForm g z w w).re = 0 := by
  have hΔ0 : Laplacian.laplacian g z = 0 := (hharm z hz).2.self_of_nhds
  have hlap := laplacian_eq_four_mul_re_leviForm g z
  have hhom : TauCeti.leviForm g z w w = ((‖w‖ ^ 2 : ℝ) : ℂ) * TauCeti.leviForm g z 1 1 := by
    conv_lhs => rw [show w = w • (1 : ℂ) by simp]
    rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hhom, Complex.re_ofReal_mul, show (TauCeti.leviForm g z 1 1).re = 0 by linarith, mul_zero]

/-- Both `g` and `-g` are plurisubharmonic on an open set `U ⊆ ℂ` whenever `g` is harmonic there. -/
theorem isPlurisubharmonicOn_neg_of_harmonicOnNhd_complex {g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hharm : InnerProductSpace.HarmonicOnNhd g U) :
    IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-g ζ : EReal)) U :=
  (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hharm.contDiffOn.neg).2 fun ζ hζ v ↦ by
    change 0 ≤ (TauCeti.leviForm (-g) ζ v v).re
    rw [TauCeti.leviForm_neg, LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re,
      re_leviForm_eq_zero_of_harmonicOnNhd_complex hharm hζ v, neg_zero]

/-- `z ↦ Real.log ‖z - a‖` is harmonic on `({a} : Set ℂ)ᶜ`. -/
theorem harmonicOnNhd_log_norm_sub (a : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z - a‖) ({a} : Set ℂ)ᶜ := by
  intro w hw
  have hwa : w - a ≠ 0 := sub_ne_zero.mpr (by simpa using hw)
  let c : ℂ := (w - a)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hwa
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let F : ℂ → ℂ := fun z ↦ Complex.log (c * (z - a))
  have h1_slit : c * (w - a) ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hwa]
    exact Or.inl zero_lt_one
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ c * (z - a)) w :=
    (analyticAt_const (v := c)).mul ((analyticAt_id (𝕜 := ℂ)).sub (analyticAt_const (v := a)))
  have hF_an : AnalyticAt ℂ F w := hlin.clog h1_slit
  have hF_harm : InnerProductSpace.HarmonicAt (fun z ↦ (F z).re - Real.log ‖c‖) w :=
    hF_an.harmonicAt_re.sub (InnerProductSpace.harmonicAt_const (Real.log ‖c‖))
  have heq : (fun z : ℂ ↦ (F z).re - Real.log ‖c‖) =ᶠ[𝓝 w] fun z ↦ Real.log ‖z - a‖ := by
    have hopen : IsOpen ({z : ℂ | z ≠ a}) := isOpen_ne
    filter_upwards [hopen.mem_nhds (by simpa using hw)] with z hz
    have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
    dsimp only [F]
    rw [Complex.log_re, norm_mul, Real.log_mul hc_pos.ne' (norm_pos_iff.mpr hza).ne']
    ring
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).mp hF_harm

/-- `z ↦ -Real.log ‖z - a‖` is plurisubharmonic on `({a} : Set ℂ)ᶜ`. -/
theorem isPlurisubharmonicOn_neg_log_norm_sub (a : ℂ) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (-Real.log ‖z - a‖ : EReal)) ({a} : Set ℂ)ᶜ :=
  isPlurisubharmonicOn_neg_of_harmonicOnNhd_complex isOpen_compl_singleton
    (harmonicOnNhd_log_norm_sub a)

/-- One-point punctured unit-disc subharmonicity: if `φ : ℂ → ℝ` is continuous on `closedBall 0 1`
and subharmonic on `ball 0 1 \ {p₀}`, then `φ 0 ≤ Real.circleAverage φ 0 1`. -/
private lemma subharmonic_zero_of_continuousOn_punctured_one {φ : ℂ → ℝ}
    (hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1)) (p₀ : ℂ)
    (hφ_psh : IsPlurisubharmonicOn (fun ζ ↦ (φ ζ : EReal)) (ball (0 : ℂ) 1 \ {p₀})) :
    φ 0 ≤ Real.circleAverage φ 0 1 := by
  classical
  have hφ_sph : ContinuousOn φ (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]; exact hφ_cont.mono sphere_subset_closedBall
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral φ 0 1) φ
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral φ 0 1 ζ :=
    fun _ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = φ ζ := fun _ hζ ↦
    piecewise_eq_of_notMem _ _ _ (by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl 1)
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (ball (0 : ℂ) 1) := fun ζ hζ ↦
    (InnerProductSpace.harmonicAt_congr_nhds (by
      filter_upwards [isOpen_ball.mem_nhds hζ] with w hw using hPb w hw)).2
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hφ_sph.circleIntegrable' ζ (by
        simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
        exact (mem_ball_zero_iff.1 hζ).ne))
  have hP_cont : ContinuousOn P (closedBall (0 : ℂ) 1) := fun ζ hζ ↦ by
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · exact (hP_harm ζ hζb).1.continuousAt.continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hφ_sph (by simpa using hζs)
      simp only [abs_one] at ht
      have ht_ball : Tendsto P (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 (φ ζ)) :=
        ht.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))
      have ht_sph : Tendsto P (𝓝[sphere (0 : ℂ) 1] ζ) (𝓝 (φ ζ)) :=
        (hφ_cont.mono sphere_subset_closedBall ζ hζs).tendsto.congr'
          (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun w hw ↦ (hPs w hw).symm))
      exact ht_ball.sup ht_sph
  have hP0 : P 0 = Real.circleAverage φ 0 1 := by
    rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    exact Real.circleAverage_congr_sphere fun ζ hζ ↦ by
      have hzn : ‖ζ‖ = 1 := by simpa using hζ
      simp [poissonKernel_def, hzn]
  have hnegP_psh := isPlurisubharmonicOn_neg_of_harmonicOnNhd_complex isOpen_ball hP_harm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hφ_cont.sub hP_cont)
  let c : ℝ := max (Real.log (1 + ‖p₀‖)) 0
  have hc_nn : 0 ≤ c := le_max_right _ _
  have hle_punct : ∀ ζ₀ ∈ ball (0 : ℂ) 1 \ {p₀}, φ ζ₀ ≤ P ζ₀ := by
    intro ζ₀ ⟨hζ₀_ball, hζ₀_ne⟩
    have hne : ζ₀ ≠ p₀ := by simpa using hζ₀_ne
    have hdist_pos : 0 < ‖ζ₀ - p₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hη_bound : ∀ η : ℝ, 0 < η → φ ζ₀ - P ζ₀ + η * (Real.log ‖ζ₀ - p₀‖ - c) ≤ 0 := by
      intro η hη
      let r : ℝ := min (Real.exp (-((max M 0 + 1) / η))) (‖ζ₀ - p₀‖ / 2)
      have hr_pos : 0 < r := lt_min (Real.exp_pos _) (half_pos hdist_pos)
      let K : Set ℂ := closedBall (0 : ℂ) 1 \ ball p₀ r
      have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
      have hK_ne : ∀ z ∈ K, z ≠ p₀ := fun z hz h ↦ hz.2 (h ▸ mem_ball_self hr_pos)
      have hζ₀_K : ζ₀ ∈ K := ⟨ball_subset_closedBall hζ₀_ball, fun hb ↦ by
        rw [mem_ball, dist_eq_norm] at hb
        linarith [min_le_right (Real.exp (-((max M 0 + 1) / η))) (‖ζ₀ - p₀‖ / 2)]⟩
      have hK_int : interior K ⊆ ball (0 : ℂ) 1 \ {p₀} := fun z hz ↦
        ⟨by have h1 := interior_mono (sdiff_subset : K ⊆ closedBall (0 : ℂ) 1)
            rw [interior_closedBall (0 : ℂ) one_ne_zero] at h1; exact h1 hz,
         fun hm ↦ hK_ne z (interior_subset hz) (by simpa using hm)⟩
      let v : ℂ → ℝ := fun ζ ↦ φ ζ - P ζ + η * (Real.log ‖ζ - p₀‖ - c)
      have hv_cont : ContinuousOn v K :=
        ((hφ_cont.sub hP_cont).mono sdiff_subset).add (continuousOn_const.mul
          (((continuous_id.sub continuous_const).norm.continuousOn.log
            fun z hz ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 (hK_ne z hz))).sub
            continuousOn_const))
      have hv_psh : IsPlurisubharmonicOn (fun ζ ↦ (v ζ : EReal)) (interior K) := by
        have hlogp : IsPlurisubharmonicOn
            (fun z : ℂ ↦ (η : EReal) * ENNReal.log (ENNReal.ofReal ‖z - p₀‖)) (interior K) :=
          (((isPlurisubharmonicOn_log_ofReal_norm isOpen_univ (differentiable_id.sub
            (differentiable_const p₀)).differentiableOn).const_mul hη.le).mono
            (subset_univ (interior K))).congr fun _ _ ↦ rfl
        refine (((hφ_psh.mono hK_int).add (hnegP_psh.mono (hK_int.trans sdiff_subset))).add
          hlogp).add (isPlurisubharmonicOn_coe_const (-(η * c)) (interior K)) |>.congr
            fun z hz ↦ ?_
        have hzne := hK_ne z (interior_subset hz)
        simp only [Pi.add_apply, v, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hzne)),
          ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
      obtain ⟨z_star, hz_fr, hz_max⟩ := hv_psh.exists_mem_frontier_forall_le hK_comp ⟨ζ₀, hζ₀_K⟩
        ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hv_cont).upperSemicontinuousOn
      have hz_K : z_star ∈ K := hK_comp.isClosed.frontier_subset hz_fr
      have hlog_le : Real.log ‖z_star - p₀‖ ≤ c :=
        (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (hK_ne z_star hz_K)))
          ((norm_sub_le z_star p₀).trans
            (add_le_add (mem_closedBall_zero_iff.1 hz_K.1) le_rfl))).trans (le_max_left _ _)
      refine (EReal.coe_le_coe_iff.1 (hz_max ζ₀ hζ₀_K)).trans ?_
      change v z_star ≤ 0
      by_cases hnorm1 : ‖z_star‖ = 1
      · dsimp only [v]
        rw [hPs z_star (mem_sphere_zero_iff_norm.2 hnorm1), sub_self, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.2 hlog_le)
      · have hz_ball : z_star ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz_K.1) hnorm1)
        have hnear : ‖z_star - p₀‖ ≤ r := by
          by_contra! hgt
          apply (hK_comp.isClosed.frontier_eq ▸ hz_fr).2
          refine mem_interior.2 ⟨ball (0 : ℂ) 1 ∩ (closedBall p₀ r)ᶜ,
            fun w ⟨hwb, hwc⟩ ↦
              ⟨ball_subset_closedBall hwb, fun hb ↦ hwc (ball_subset_closedBall hb)⟩,
            isOpen_ball.inter isClosed_closedBall.isOpen_compl,
            ⟨hz_ball, by simpa [mem_closedBall, dist_eq_norm] using hgt⟩⟩
        have hM_z : |φ z_star - P z_star| ≤ M := by simpa [Real.norm_eq_abs] using hM z_star hz_K.1
        have hdiff_le : φ z_star - P z_star ≤ max M 0 :=
          (le_abs_self _).trans (hM_z.trans (le_max_left M 0))
        have hlog_r : Real.log r ≤ -((max M 0 + 1) / η) :=
          (Real.log_le_log hr_pos (min_le_left _ _)).trans_eq (Real.log_exp _)
        have hlog_z : Real.log ‖z_star - p₀‖ - c ≤ -((max M 0 + 1) / η) := by
          have := (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (hK_ne z_star hz_K)))
            hnear).trans hlog_r
          linarith
        have hmul_eq : η * -((max M 0 + 1) / η) = -(max M 0 + 1) := by field_simp [hη.ne']
        dsimp only [v]; linarith [mul_le_mul_of_nonneg_left hlog_z hη.le]
    by_contra! hgt
    set B : ℝ := |Real.log ‖ζ₀ - p₀‖ - c| + 1
    have hB : 0 < B := by positivity
    have hη_pos : 0 < (φ ζ₀ - P ζ₀) / (2 * B) := div_pos (sub_pos.2 hgt) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [neg_abs_le (Real.log ‖ζ₀ - p₀‖ - c)] : -B ≤ Real.log ‖ζ₀ - p₀‖ - c) hη_pos.le
    have h2 : (φ ζ₀ - P ζ₀) / (2 * B) * (-B) = -((φ ζ₀ - P ζ₀) / 2) := by field_simp [hB.ne']
    linarith [hη_bound _ hη_pos]
  rw [← hP0]
  let seq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hseq_lim : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hne_ev : ∀ᶠ n in atTop, seq n ≠ p₀ := by
    by_cases h0 : p₀ = 0
    · exact Eventually.of_forall fun n ↦ by
        rw [h0]; simp only [seq, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]; positivity
    · exact hseq_lim.eventually_ne (Ne.symm h0)
  have hev : ∀ᶠ n in atTop, seq n ∈ ball (0 : ℂ) 1 \ {p₀} := by
    filter_upwards [hseq_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
      hne_ev] with n hb hne using ⟨hb, by simpa using hne⟩
  exact le_of_tendsto_of_tendsto
    ((hφ_cont.continuousAt (closedBall_mem_nhds 0 zero_lt_one)).tendsto.comp hseq_lim)
    ((hP_cont.continuousAt (closedBall_mem_nhds 0 zero_lt_one)).tendsto.comp hseq_lim)
    (hev.mono fun n hn ↦ hle_punct (seq n) hn)

/-- **Continuous 1-point removable singularity for PSH functions** on any complex normed space. -/
theorem isPlurisubharmonicOn_of_sdiff_singleton {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {U : Set V} {z₀ : V} {φ : V → ℝ}
    (hφ_cont : ContinuousOn φ U)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) (U \ {z₀})) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U := by
  rw [isPlurisubharmonicOn_coe_iff hφ_cont]
  intro c hc v hD
  by_cases hv : v = 0
  · subst hv; simp [Real.circleAverage_const]
  · let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    have hL_apply : ∀ ζ : ℂ, L ζ + c = c + ζ • v := fun ζ ↦ by
      simp [L, add_comm]
    let g : ℂ → ℝ := fun ζ ↦ φ (c + ζ • v)
    have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) :=
      hφ_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun ζ hζ ↦ hD ⟨ζ, hζ, rfl⟩
    by_cases hex : ∃ ζ₀ : ℂ, c + ζ₀ • v = z₀
    · obtain ⟨ζ₀, hζ₀⟩ := hex
      have hg_psh : IsPlurisubharmonicOn (fun ζ ↦ (g ζ : EReal)) (ball (0 : ℂ) 1 \ {ζ₀}) := by
        have hpull := hφ_psh.comp_continuousLinearMap_add_const L c
        have hsub : ball (0 : ℂ) 1 \ {ζ₀} ⊆ {ζ : ℂ | L ζ + c ∈ U \ {z₀}} := fun ζ ⟨hζb, hζne⟩ ↦ by
          change L ζ + c ∈ U \ {z₀}
          rw [hL_apply]
          refine ⟨hD ⟨ζ, ball_subset_closedBall hζb, rfl⟩, ?_⟩
          intro heq
          have h1 : ζ • v = ζ₀ • v := by
            have : c + ζ • v = c + ζ₀ • v := heq.trans hζ₀.symm
            exact add_left_cancel this
          have h2 : (ζ - ζ₀) • v = 0 := by rw [sub_smul, h1, sub_self]
          exact hζne (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv))
        exact (hpull.mono hsub).congr fun ζ _ ↦ by simp [g, hL_apply]
      simpa [g] using subharmonic_zero_of_continuousOn_punctured_one hg_cont ζ₀ hg_psh
    · have hD' : (fun ζ : ℂ ↦ c + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ U \ {z₀} := by
        rintro _ ⟨ζ, hζ, rfl⟩
        exact ⟨hD ⟨ζ, hζ, rfl⟩, fun hm ↦ hex ⟨ζ, by simpa using hm⟩⟩
      have hc' : c ∈ U \ {z₀} := ⟨hc, fun hm ↦ hex ⟨0, by simpa using hm⟩⟩
      exact hφ_psh.le_circleAverage (hφ_cont.mono sdiff_subset) hc' hD'

/-- **Continuous finite-set removable singularity** for plurisubharmonic functions on any complex
normed space. -/
theorem isPlurisubharmonicOn_of_sdiff_finset {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {U : Set V} (S : Finset V) {φ : V → ℝ}
    (hφ_cont : ContinuousOn φ U)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) (U \ (S : Set V))) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U := by
  classical
  induction S using Finset.induction with
  | empty => simpa using hφ_psh
  | insert a s ha ih =>
    apply ih
    have hcont_s : ContinuousOn φ (U \ (s : Set V)) := hφ_cont.mono sdiff_subset
    apply isPlurisubharmonicOn_of_sdiff_singleton (z₀ := a) hcont_s
    have heq : (U \ (s : Set V)) \ {a} = U \ ((insert a s : Finset V) : Set V) := by
      ext z; simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
      tauto
    rwa [heq]

/-- **Subharmonic Liouville theorem**: any continuous subharmonic function on `ℂ` that is bounded
above is constant. -/
theorem eq_const_of_isPlurisubharmonicOn_bddAbove_complex {W : ℂ → ℝ}
    (hW_cont : Continuous W)
    (hW_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (W z : EReal)) univ)
    {M : ℝ} (hW_bdd : ∀ z : ℂ, W z ≤ M) (z₁ z₂ : ℂ) : W z₁ = W z₂ := by
  have hle : ∀ a b : ℂ, W a ≤ W b := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    · have hdist_pos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp (hW_cont.continuousAt (x := b))
        (ε / 2) (half_pos hε)
      let δ : ℝ := min (δ₁ / 2) (‖a - b‖ / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos hdist_pos)
      have hδ_lt_a : δ < ‖a - b‖ := (min_le_right _ _).trans_lt (half_lt_self hdist_pos)
      have hδ_lt_δ1 : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
      let m : ℝ := W b + ε / 2
      let M' : ℝ := max M m
      have hm_le_M' : m ≤ M' := le_max_right _ _
      have hW_le_M' : ∀ z, W z ≤ M' := fun z ↦ (hW_bdd z).trans (le_max_left _ _)
      have hlog_a_pos : 0 < Real.log (‖a - b‖ / δ) :=
        Real.log_pos ((one_lt_div hδ_pos).mpr hδ_lt_a)
      let R : ℝ := max (‖a - b‖ + 1)
        (δ * Real.exp ((M' - m) * Real.log (‖a - b‖ / δ) / (ε / 2) + 1))
      have hR_gt_a : ‖a - b‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hR_gt_δ : δ < R := hδ_lt_a.trans hR_gt_a
      have hR_pos : 0 < R := hδ_pos.trans hR_gt_δ
      have hlogR_pos : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ_pos).mpr hR_gt_δ)
      have hlogR_ge : (M' - m) * Real.log (‖a - b‖ / δ) / (ε / 2) + 1 ≤ Real.log (R / δ) := by
        have h1 : Real.exp ((M' - m) * Real.log (‖a - b‖ / δ) / (ε / 2) + 1) ≤ R / δ := by
          rw [le_div_iff₀ hδ_pos, mul_comm]; exact le_max_right _ _
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
      let cR : ℝ := (M' - m) / Real.log (R / δ)
      have hcR_nn : 0 ≤ cR := div_nonneg (sub_nonneg.mpr hm_le_M') hlogR_pos.le
      let K : Set ℂ := closedBall b R \ ball b δ
      have hK_comp : IsCompact K := (isCompact_closedBall b R).diff isOpen_ball
      have ha_K : a ∈ K := by
        refine ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hR_gt_a.le), fun hb ↦ ?_⟩
        rw [mem_ball, dist_eq_norm] at hb; linarith
      have hK_ne : ∀ w ∈ K, w ≠ b := fun w hw h ↦ hw.2 (h ▸ mem_ball_self hδ_pos)
      have hK_int_ne : interior K ⊆ ({b} : Set ℂ)ᶜ := fun w hw h ↦
        hK_ne w (interior_subset hw) (by simpa using h)
      let ψ : ℂ → ℝ := fun w ↦ W w - m - cR * (Real.log ‖w - b‖ - Real.log δ)
      have hψ_cont : ContinuousOn ψ K :=
        (hW_cont.continuousOn.sub continuousOn_const).sub
          (continuousOn_const.mul
            (((continuous_id.sub continuous_const).norm.continuousOn.log
              fun w hw ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 (hK_ne w hw))).sub
              continuousOn_const))
      have hψ_psh : IsPlurisubharmonicOn (fun w ↦ (ψ w : EReal)) (interior K) := by
        have hneg_log : IsPlurisubharmonicOn
            (fun w : ℂ ↦ (cR : EReal) * (-Real.log ‖w - b‖ : EReal)) (interior K) :=
          ((isPlurisubharmonicOn_neg_log_norm_sub b).mono hK_int_ne).const_mul hcR_nn
        refine (((hW_psh.mono (subset_univ _)).add
          (isPlurisubharmonicOn_coe_const (-m + cR * Real.log δ) (interior K))).add
          hneg_log).congr fun w _ ↦ ?_
        simp only [Pi.add_apply, ψ, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
      obtain ⟨z_star, hz_fr, hz_max⟩ := hψ_psh.exists_mem_frontier_forall_le hK_comp ⟨a, ha_K⟩
        ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hψ_cont).upperSemicontinuousOn
      have hz_K : z_star ∈ K := hK_comp.isClosed.frontier_subset hz_fr
      have hψ_le_zero : ψ z_star ≤ 0 := by
        by_cases houter : ‖z_star - b‖ = R
        · have hlog : Real.log ‖z_star - b‖ - Real.log δ = Real.log (R / δ) := by
            rw [houter, Real.log_div hR_pos.ne' hδ_pos.ne']
          dsimp only [ψ]; rw [hlog]
          have hcm : cR * Real.log (R / δ) = M' - m := div_mul_cancel₀ _ hlogR_pos.ne'
          linarith [hW_le_M' z_star]
        · have hz_ball : z_star ∈ ball b R :=
            mem_ball.mpr (lt_of_le_of_ne (by simpa [mem_closedBall, dist_eq_norm] using hz_K.1)
              (by simpa [dist_eq_norm] using houter))
          have hinner : ‖z_star - b‖ = δ := by
            have hge : δ ≤ ‖z_star - b‖ := by
              have := hz_K.2; simpa [mem_ball, dist_eq_norm] using this
            refine le_antisymm ?_ hge
            by_contra! hgt
            apply (hK_comp.isClosed.frontier_eq ▸ hz_fr).2
            refine mem_interior.2 ⟨ball b R ∩ (closedBall b δ)ᶜ,
              fun w ⟨hwb, hwc⟩ ↦ ⟨ball_subset_closedBall hwb, fun hb ↦
                hwc (ball_subset_closedBall hb)⟩,
              isOpen_ball.inter isClosed_closedBall.isOpen_compl,
              ⟨hz_ball, by simpa [mem_closedBall, dist_eq_norm] using hgt⟩⟩
          dsimp only [ψ, m]; rw [hinner, sub_self, mul_zero, sub_zero]
          have hdist_lt : dist z_star b < δ₁ := by rw [dist_eq_norm, hinner]; exact hδ_lt_δ1
          have hlt := hclose hdist_lt
          rw [Real.dist_eq] at hlt
          linarith [(abs_lt.mp hlt).2]
      have hψa : ψ a ≤ 0 := (EReal.coe_le_coe_iff.1 (hz_max a ha_K)).trans hψ_le_zero
      have hlog_a : Real.log ‖a - b‖ - Real.log δ = Real.log (‖a - b‖ / δ) :=
        (Real.log_div hdist_pos.ne' hδ_pos.ne').symm
      dsimp only [ψ, m] at hψa
      rw [hlog_a] at hψa
      have hterm : cR * Real.log (‖a - b‖ / δ) ≤ ε / 2 := by
        dsimp only [cR]
        rw [div_mul_eq_mul_div, div_le_iff₀ hlogR_pos]
        have hmul : (M' - m) * Real.log (‖a - b‖ / δ) ≤
            (ε / 2) * ((M' - m) * Real.log (‖a - b‖ / δ) / (ε / 2) + 1) := by
          have heq : (ε / 2) * ((M' - m) * Real.log (‖a - b‖ / δ) / (ε / 2)) =
              (M' - m) * Real.log (‖a - b‖ / δ) := mul_div_cancel₀ _ (half_pos hε).ne'
          linarith [mul_add (ε / 2) ((M' - m) * Real.log (‖a - b‖ / δ) / (ε / 2)) 1]
        exact hmul.trans (mul_le_mul_of_nonneg_left hlogR_ge (half_pos hε).le)
      linarith
  exact le_antisymm (hle z₁ z₂) (hle z₂ z₁)

end RemovableAndLiouville

section LogCircAvgSubharmonic

/-- One-variable calculus identity: for `C²` `g : ℝ → ℝ` with `g 0 > 0` and
`a = -deriv g 0 / g 0`, the second derivative of `s ↦ exp(a * s) * g s` at `0` equals
`g 0 * deriv (deriv (Real.log ∘ g)) 0`. -/
private lemma deriv_deriv_exp_mul_eq {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (hg0 : 0 < g 0) :
    let a : ℝ := -(deriv g 0) / g 0
    deriv (deriv (fun s : ℝ ↦ Real.exp (a * s) * g s)) 0 =
      g 0 * deriv (deriv (fun s : ℝ ↦ Real.log (g s))) 0 := by
  intro a
  have hg_cont : ContinuousAt g 0 := hg.continuousAt
  have hpos_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < g s := hg_cont.eventually (Ioi_mem_nhds hg0)
  have hdiff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s :=
    (hg.eventually (by norm_num)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
  have hg'_c1 : ContDiffAt ℝ 1 (deriv g) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (m := 1) (by norm_num)
    exact (h1.clm_apply contDiffAt_const).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)
  have hg'_diff : DifferentiableAt ℝ (deriv g) 0 := hg'_c1.differentiableAt (by norm_num)
  have hF_d1 : deriv (fun s : ℝ ↦ Real.exp (a * s) * g s) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ Real.exp (a * s) * (a * g s + deriv g s) := by
    filter_upwards [hdiff_ev] with s hds
    have h1 : HasDerivAt (fun t ↦ Real.exp (a * t)) (Real.exp (a * s) * a) s := by
      have := ((hasDerivAt_id' s).const_mul a).exp
      simpa [mul_one] using this
    have hm := (h1.mul hds.hasDerivAt).deriv
    change deriv (fun t ↦ Real.exp (a * t) * g t) s = _ at hm
    rw [hm]; ring
  have hF_d2 : deriv (deriv (fun s : ℝ ↦ Real.exp (a * s) * g s)) 0 =
      a ^ 2 * g 0 + 2 * a * deriv g 0 + deriv (deriv g) 0 := by
    rw [hF_d1.deriv_eq]
    have h1 : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * 0) * a) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp
      simpa [mul_one] using this
    have h2 : HasDerivAt (fun s ↦ a * g s + deriv g s)
        (a * deriv g 0 + deriv (deriv g) 0) 0 :=
      ((hg.differentiableAt (by norm_num)).hasDerivAt.const_mul a).add hg'_diff.hasDerivAt
    have hm := (h1.mul h2).deriv
    change deriv (fun s ↦ Real.exp (a * s) * (a * g s + deriv g s)) 0 = _ at hm
    rw [hm]
    simp only [mul_zero, Real.exp_zero, one_mul]
    ring
  have hL_d1 : deriv (fun s : ℝ ↦ Real.log (g s)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ deriv g s / g s := by
    filter_upwards [hpos_ev, hdiff_ev] with s hps hds
    exact (hds.hasDerivAt.log hps.ne').deriv
  have hL_d2 : deriv (deriv (fun s : ℝ ↦ Real.log (g s))) 0 =
      (deriv (deriv g) 0 * g 0 - deriv g 0 ^ 2) / g 0 ^ 2 := by
    rw [hL_d1.deriv_eq]
    have hq := (hg'_diff.hasDerivAt.div (hg.differentiableAt (by norm_num)).hasDerivAt
      hg0.ne').deriv
    change deriv (fun s ↦ deriv g s / g s) 0 = _ at hq
    rw [hq]; ring
  rw [hF_d2, hL_d2]
  dsimp only [a]
  field_simp [hg0.ne']
  ring

/-- Local second directional derivative along `z₀ + t • v` equals `iteratedDeriv 2` for
`ContDiffAt`. -/
private lemma fderiv_fderiv_apply_eq_deriv_deriv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : V → ℝ} {z₀ : V} (hφ : ContDiffAt ℝ 2 φ z₀) (v : V) :
    fderiv ℝ (fderiv ℝ φ) z₀ v v = deriv (deriv (fun t : ℝ ↦ φ (z₀ + t • v))) 0 := by
  let γ : ℝ → V := fun t ↦ z₀ + t • v
  have hγ_sm : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h1 := (hasDerivAt_const t z₀).add ((hasDerivAt_id t).smul_const v)
    change HasDerivAt γ (0 + 1 • v) t at h1
    simpa only [zero_add, one_smul] using h1
  have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 φ (γ t) := by
    have hcont : ContinuousAt γ 0 := hγ_sm.continuous.continuousAt
    have hev : ∀ᶠ x in 𝓝 z₀, ContDiffAt ℝ 1 φ x :=
      (hφ.eventually (by norm_num)).mono fun x hx ↦ hx.of_le (by norm_num)
    exact hcont.eventually (by simpa [γ] using hev)
  have hd1 : deriv (φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ φ (γ t) v := by
    filter_upwards [hφ_ev] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)).deriv
  have hd2 : HasDerivAt (fun t ↦ fderiv ℝ φ (γ t) v) (fderiv ℝ (fderiv ℝ φ) z₀ v v) 0 := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ φ) z₀ :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z₀) (γ 0) := by
      rw [hγ0]; exact hf1.hasFDerivAt
    have hcomp : HasDerivAt (fun t ↦ fderiv ℝ φ (γ t)) (fderiv ℝ (fderiv ℝ φ) z₀ v) 0 :=
      hfd.comp_hasDerivAt 0 (hγ_d 0)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  simpa [Function.comp_def, γ] using (hd1.deriv_eq.trans hd2.deriv).symm

/-- For `u = hermitianPart (circAvgPoly k Q)`, `z ↦ Real.log (u (z, 1))` is subharmonic on the open
set `{z : ℂ | 0 < u (z, 1)}`. -/
theorem isPlurisubharmonicOn_log_circAvgPoly_slice {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ) :
    let u : EuclideanSpace ℂ (Fin 2) → ℝ := hermitianPart (circAvgPoly k Q)
    let f : ℂ → ℝ := fun z ↦ u (WithLp.toLp 2 ![z, 1])
    IsPlurisubharmonicOn (fun z : ℂ ↦ (Real.log (f z) : EReal)) {z : ℂ | 0 < f z} := by
  dsimp only
  let u : EuclideanSpace ℂ (Fin 2) → ℝ := hermitianPart (circAvgPoly k Q)
  let f : ℂ → ℝ := fun z ↦ u (WithLp.toLp 2 ![z, 1])
  let U : Set ℂ := {z : ℂ | 0 < f z}
  have hu_sm : ContDiff ℝ ∞ u := contDiff_hermitianPart (circAvgPoly k Q)
  have hu_c2 : ContDiff ℝ 2 u := hu_sm.of_le (by simp)
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ :=
    isPlurisubharmonicOn_circAvgPoly hk hQ_pf hQ_deg hQ_psh
  have hinc_c : ContDiff ℂ ∞ (fun z : ℂ ↦ (WithLp.toLp 2 ![z, 1] : EuclideanSpace ℂ (Fin 2))) :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const)
  have hf_sm : ContDiff ℝ ∞ f := hu_sm.comp (hinc_c.restrict_scalars ℝ)
  have hU_open : IsOpen U := isOpen_Ioi.preimage hf_sm.continuous
  have hlog_c2 : ContDiffOn ℝ 2 (fun z : ℂ ↦ Real.log (f z)) U :=
    (hf_sm.of_le (by simp)).contDiffOn.log fun z hz ↦ (hz : 0 < f z).ne'
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU_open hlog_c2]
  intro z₀ hz₀ v
  have hf0_pos : 0 < f z₀ := hz₀
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  let gx : ℝ → ℝ := fun s ↦ f (z₀ + (s : ℂ))
  let gy : ℝ → ℝ := fun t ↦ f (z₀ + (t : ℂ) * I)
  have hgx_c2 : ContDiffAt ℝ 2 gx 0 :=
    ((hf_sm.of_le (by simp)).comp (contDiff_const.add Complex.ofRealCLM.contDiff)).contDiffAt
  have hgy_c2 : ContDiffAt ℝ 2 gy 0 :=
    ((hf_sm.of_le (by simp)).comp
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))).contDiffAt
  let c₁ : ℝ := -(deriv gx 0) / (2 * (k : ℝ) * f z₀)
  let c₂ : ℝ := -(deriv gy 0) / (2 * (k : ℝ) * f z₀)
  let b : ℂ := (c₁ : ℂ) - (c₂ : ℂ) * I
  let γ : ℂ → EuclideanSpace ℂ (Fin 2) := fun ζ ↦
    Complex.exp (b * ζ) • WithLp.toLp 2 ![z₀ + ζ, 1]
  have hγ_c2 : ContDiff ℂ 2 γ :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul
      ((EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact contDiff_const.add contDiff_id
        · exact contDiff_const))
  let φ : ℂ → ℝ := u ∘ γ
  have hφ_c2 : ContDiff ℝ 2 φ := hu_c2.comp (hγ_c2.restrict_scalars ℝ)
  have hφ_eq : ∀ ζ : ℂ, φ ζ = Real.exp (2 * (k : ℝ) * (b * ζ).re) * f (z₀ + ζ) := fun ζ ↦ by
    dsimp only [φ, γ, u, f, Function.comp_apply]
    rw [hermitianPart_circAvgPoly_smul, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hφ_levi_nn : 0 ≤ (TauCeti.leviForm φ 0 1 1).re := by
    rw [show φ = u ∘ γ from rfl, TauCeti.leviForm_comp_apply hu_c2.contDiffAt hγ_c2.contDiffAt]
    exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hu_c2.contDiffOn).1
      hu_psh _ (mem_univ _) _
  have hφ_re := TauCeti.re_leviForm_apply φ 0 1 1
  have hlog_c2_at : ContDiffAt ℝ 2 (fun z : ℂ ↦ Real.log (f z)) z₀ :=
    hlog_c2.contDiffAt (hU_open.mem_nhds hz₀)
  have hlog_re := TauCeti.re_leviForm_apply (fun z : ℂ ↦ Real.log (f z)) z₀ 1 1
  have hφx : (fun s : ℝ ↦ φ (0 + s • (1 : ℂ))) =
      fun s : ℝ ↦ Real.exp ((-(deriv gx 0) / gx 0) * s) * gx s := by
    funext s
    rw [zero_add, hφ_eq]
    have hs : (s • (1 : ℂ)) = (s : ℂ) := by simp [Complex.real_smul]
    have hre : (b * (s : ℂ)).re = c₁ * s := by
      simp [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hgx0 : gx 0 = f z₀ := by simp [gx]
    rw [hs, hre]
    congr 2
    dsimp only [c₁]; rw [hgx0]; field_simp [h2k_pos.ne', hf0_pos.ne']
  have hφy : (fun t : ℝ ↦ φ (0 + t • (I • (1 : ℂ)))) =
      fun t : ℝ ↦ Real.exp ((-(deriv gy 0) / gy 0) * t) * gy t := by
    funext t
    rw [zero_add, hφ_eq]
    have ht : t • (I • (1 : ℂ)) = (t : ℂ) * I := by simp [Complex.real_smul]
    have hre : (b * ((t : ℂ) * I)).re = c₂ * t := by
      simp [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have hgy0 : gy 0 = f z₀ := by simp [gy]
    rw [ht, hre]
    congr 2
    dsimp only [c₂]; rw [hgy0]; field_simp [h2k_pos.ne', hf0_pos.ne']
  have hdx_φ : fderiv ℝ (fderiv ℝ φ) 0 1 1 =
      f z₀ * deriv (deriv (fun s : ℝ ↦ Real.log (gx s))) 0 := by
    rw [fderiv_fderiv_apply_eq_deriv_deriv hφ_c2.contDiffAt 1, hφx]
    have hgx0 : gx 0 = f z₀ := by simp [gx]
    rw [← hgx0]
    exact deriv_deriv_exp_mul_eq hgx_c2 (by rwa [hgx0])
  have hdy_φ : fderiv ℝ (fderiv ℝ φ) 0 (I • 1) (I • 1) =
      f z₀ * deriv (deriv (fun t : ℝ ↦ Real.log (gy t))) 0 := by
    rw [fderiv_fderiv_apply_eq_deriv_deriv hφ_c2.contDiffAt (I • 1), hφy]
    have hgy0 : gy 0 = f z₀ := by simp [gy]
    rw [← hgy0]
    exact deriv_deriv_exp_mul_eq hgy_c2 (by rwa [hgy0])
  have hdx_log : fderiv ℝ (fderiv ℝ (fun z : ℂ ↦ Real.log (f z))) z₀ 1 1 =
      deriv (deriv (fun s : ℝ ↦ Real.log (gx s))) 0 := by
    rw [fderiv_fderiv_apply_eq_deriv_deriv hlog_c2_at 1]
    congr 1; ext s; simp [gx, Complex.real_smul]
  have hdy_log : fderiv ℝ (fderiv ℝ (fun z : ℂ ↦ Real.log (f z))) z₀ (I • 1) (I • 1) =
      deriv (deriv (fun t : ℝ ↦ Real.log (gy t))) 0 := by
    rw [fderiv_fderiv_apply_eq_deriv_deriv hlog_c2_at (I • 1)]
    congr 1; ext t; simp [gy, Complex.real_smul]
  have hL1 : 0 ≤ (TauCeti.leviForm (fun z : ℂ ↦ Real.log (f z)) z₀ 1 1).re := by
    rw [hlog_re]
    have hsum : 0 ≤ f z₀ * (deriv (deriv (fun s : ℝ ↦ Real.log (gx s))) 0 +
        deriv (deriv (fun t : ℝ ↦ Real.log (gy t))) 0) := by
      linarith [hφ_re, hdx_φ, hdy_φ, hφ_levi_nn]
    have hsum' : 0 ≤ deriv (deriv (fun s : ℝ ↦ Real.log (gx s))) 0 +
        deriv (deriv (fun t : ℝ ↦ Real.log (gy t))) 0 :=
      nonneg_of_mul_nonneg_right hsum hf0_pos
    rw [hdx_log, hdy_log]; linarith
  conv_rhs => rw [show v = v • (1 : ℂ) by simp]
  rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg ‖v‖) hL1

end LogCircAvgSubharmonic

section TotalOrderBound

/-- When `u = hermitianPart (circAvgPoly k Q)` equals `c₀ * ‖g(z, w)‖ ^ 2` for a homogeneous
polynomial `g` of degree `k` with `g(1, 0) = 1`, `P = hermitianPart Q` admits a homogeneous
holomorphic harmonic level curve `{g = 1}`, contradicting `hQ_nc`. -/
private lemma hasHomogeneousHolomorphicHarmonicCurve_of_circAvgPoly_eq_norm_sq {k : ℕ}
    (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    {r : ℕ} (α : Fin r → ℂ) (p : Fin r → ℕ) (hsum : ∑ j : Fin r, p j = k)
    {c₀ : ℝ}
    (hu_eq : ∀ z : EuclideanSpace ℂ (Fin 2),
      hermitianPart (circAvgPoly k Q) z =
        c₀ * ‖∏ j : Fin r, (z.ofLp 0 - α j * z.ofLp 1) ^ p j‖ ^ 2) :
    HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q) := by
  let g : EuclideanSpace ℂ (Fin 2) → ℂ := fun zw ↦
    ∏ j : Fin r, (zw.ofLp 0 - α j * zw.ofLp 1) ^ p j
  have hg_diff : Differentiable ℂ g := by
    have hp0 : Differentiable ℂ (fun zw : EuclideanSpace ℂ (Fin 2) ↦ zw.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
    have hp1 : Differentiable ℂ (fun zw : EuclideanSpace ℂ (Fin 2) ↦ zw.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable
    have hprod : ∀ T : Finset (Fin r),
        Differentiable ℂ (fun zw : EuclideanSpace ℂ (Fin 2) ↦
          ∏ j ∈ T, (zw.ofLp 0 - α j * zw.ofLp 1) ^ p j) := fun T ↦ by
      induction T using Finset.cons_induction with
      | empty => simp [differentiable_const]
      | cons j T hj ih =>
        have hfac : Differentiable ℂ (fun zw : EuclideanSpace ℂ (Fin 2) ↦
            (zw.ofLp 0 - α j * zw.ofLp 1) ^ p j) :=
          (hp0.sub ((differentiable_const (α j)).mul hp1)).pow (p j)
        have hmul : Differentiable ℂ (fun zw : EuclideanSpace ℂ (Fin 2) ↦
            (zw.ofLp 0 - α j * zw.ofLp 1) ^ p j *
              ∏ x ∈ T, (zw.ofLp 0 - α x * zw.ofLp 1) ^ p x) := hfac.mul ih
        have heq : (fun zw : EuclideanSpace ℂ (Fin 2) ↦
            ∏ x ∈ Finset.cons j T hj, (zw.ofLp 0 - α x * zw.ofLp 1) ^ p x) =
            fun zw ↦ (zw.ofLp 0 - α j * zw.ofLp 1) ^ p j *
              ∏ x ∈ T, (zw.ofLp 0 - α x * zw.ofLp 1) ^ p x :=
          funext fun zw ↦ Finset.prod_cons hj
        rw [heq]; exact hmul
    exact hprod Finset.univ
  have hg_hom : ∀ (ζ : ℂ) (zw : EuclideanSpace ℂ (Fin 2)), g (ζ • zw) = ζ ^ k * g zw := by
    intro ζ zw
    dsimp only [g]
    have hfac : ∀ j : Fin r, ((ζ • zw).ofLp 0 - α j * (ζ • zw).ofLp 1) ^ p j =
        ζ ^ p j * (zw.ofLp 0 - α j * zw.ofLp 1) ^ p j := fun j ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [show ζ * zw.ofLp 0 - α j * (ζ * zw.ofLp 1) = ζ * (zw.ofLp 0 - α j * zw.ofLp 1) by ring,
        mul_pow]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  let g1 : ℂ → ℂ := fun w ↦ g (WithLp.toLp 2 ![1, w])
  have hg1_an : AnalyticOnNhd ℂ g1 univ := by
    have hprod : ∀ T : Finset (Fin r),
        AnalyticOnNhd ℂ (fun w : ℂ ↦ ∏ j ∈ T, (1 - α j * w) ^ p j) univ := fun T ↦ by
      induction T using Finset.cons_induction with
      | empty => simpa using analyticOnNhd_const (v := (1 : ℂ))
      | cons j T hj ih =>
        intro w hw
        have hfac : AnalyticAt ℂ (fun ξ : ℂ ↦ (1 - α j * ξ) ^ p j) w :=
          (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow (p j)
        have hmul : AnalyticAt ℂ (fun ξ : ℂ ↦ (1 - α j * ξ) ^ p j *
            ∏ x ∈ T, (1 - α x * ξ) ^ p x) w := hfac.mul (ih w hw)
        have heq : (fun ξ : ℂ ↦ ∏ x ∈ Finset.cons j T hj, (1 - α x * ξ) ^ p x) =
            fun ξ ↦ (1 - α j * ξ) ^ p j * ∏ x ∈ T, (1 - α x * ξ) ^ p x :=
          funext fun ξ ↦ Finset.prod_cons hj
        rw [heq]; exact hmul
    intro w _
    simpa [g1, g] using hprod Finset.univ w (mem_univ w)
  have hg1_0 : g1 0 = 1 := by simp [g1, g]
  have hopen_re : IsOpen {w : ℂ | 0 < (g1 w).re} :=
    isOpen_Ioi.preimage (Complex.continuous_re.comp (continuousOn_univ.mp hg1_an.continuousOn))
  obtain ⟨δ, hδ_pos, hδ_re⟩ := Metric.isOpen_iff.mp hopen_re 0 (by simp [hg1_0])
  let U : Set ℂ := ball (0 : ℂ) δ
  let lam : ℂ → ℂ := fun w ↦ Complex.exp (-Complex.log (g1 w) / (k : ℂ))
  let ψ : ℂ → EuclideanSpace ℂ (Fin 2) := fun w ↦ lam w • WithLp.toLp 2 ![1, w]
  have hlam_an : AnalyticOnNhd ℂ lam U := fun w hw ↦ by
    have hslit : g1 w ∈ Complex.slitPlane := Or.inl (hδ_re hw)
    exact ((analyticAt_clog hslit).comp (hg1_an w (mem_univ _))).neg.div
      analyticAt_const (Nat.cast_ne_zero.mpr (by omega)) |>.cexp
  have hψ_an : AnalyticOnNhd ℂ ψ U := fun w hw ↦ by
    have hpi : AnalyticAt ℂ (fun ξ : ℂ ↦ (![1, ξ] : Fin 2 → ℂ)) w :=
      analyticAt_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact analyticAt_const; exact analyticAt_id]
    have hinc_an : AnalyticAt ℂ (fun ξ : ℂ ↦
        (WithLp.toLp 2 ![1, ξ] : EuclideanSpace ℂ (Fin 2))) w :=
      ((EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.analyticAt _).comp hpi
    exact (hlam_an w hw).smul hinc_an
  have hlam0 : lam 0 = 1 := by simp [lam, hg1_0]
  have hderiv_ne : deriv ψ 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
    have hd_coord : deriv (fun w : ℂ ↦ (ψ w).ofLp 1) 0 = (deriv ψ 0).ofLp 1 :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
        (hψ_an 0 (mem_ball_self hδ_pos)).differentiableAt.hasDerivAt).deriv
    have hfun : (fun w : ℂ ↦ (ψ w).ofLp 1) = fun w ↦ lam w * w := by
      funext w; simp [ψ, PiLp.smul_apply, smul_eq_mul]
    have hd_mul : HasDerivAt (fun w : ℂ ↦ lam w * w) (deriv lam 0 * 0 + lam 0 * 1) 0 :=
      (hlam_an 0 (mem_ball_self hδ_pos)).differentiableAt.hasDerivAt.mul (hasDerivAt_id' 0)
    rw [hfun, hd_mul.deriv, mul_zero, zero_add, hlam0, mul_one] at hd_coord
    rw [h1] at hd_coord
    simp at hd_coord
  have hlevel : ∀ w ∈ U, g (ψ w) = 1 := fun w hw ↦ by
    dsimp only [ψ]
    rw [hg_hom]
    have hne : g1 w ≠ 0 := fun h0 ↦ by
      have hpos : 0 < (g1 w).re := hδ_re hw
      rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    have hpow : lam w ^ k = (g1 w)⁻¹ := by
      dsimp only [lam]
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        Complex.exp_neg, Complex.exp_log hne]
    exact by dsimp only [g1] at hpow; rw [hpow, inv_mul_cancel₀ hne]
  have hharm : InnerProductSpace.HarmonicOnNhd (hermitianPart Q ∘ ψ) U := by
    have hP_c2 : ContDiff ℝ 2 (hermitianPart Q) := (contDiff_hermitianPart Q).of_le (by simp)
    have hψ_c2 : ∀ w ∈ U, ContDiffAt ℂ 2 ψ w := fun w hw ↦ (hψ_an w hw).contDiffAt
    have hzero_all : ∀ w ∈ U, Laplacian.laplacian (hermitianPart Q ∘ ψ) w = 0 := by
      intro w hw
      rw [laplacian_eq_four_mul_re_leviForm]
      set w0 : ℂ := primRoot2k k
      have hu_const : (hermitianPart (circAvgPoly k Q) ∘ ψ) =ᶠ[𝓝 w] fun _ ↦ c₀ := by
        filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
        rw [Function.comp_apply, hu_eq]
        change c₀ * ‖g (ψ ζ)‖ ^ 2 = c₀
        rw [hlevel ζ hζ, norm_one, one_pow, mul_one]
      have hgs_c2 : ∀ s : ℕ, ContDiffAt ℂ 2 (fun ζ : ℂ ↦ w0 ^ s • ψ ζ) w := fun s ↦
        (hψ_c2 w hw).const_smul (w0 ^ s)
      have hterm_c2 : ∀ s : ℕ, ContDiffAt ℝ 2 (fun ζ : ℂ ↦ hermitianPart Q (w0 ^ s • ψ ζ)) w :=
        fun s ↦ hP_c2.contDiffAt.comp w ((hgs_c2 s).restrict_scalars ℝ)
      have hterm_nn : ∀ s : ℕ,
          0 ≤ (TauCeti.leviForm (fun ζ : ℂ ↦ hermitianPart Q (w0 ^ s • ψ ζ)) w 1 1).re := by
        intro s
        change 0 ≤ (TauCeti.leviForm (hermitianPart Q ∘ fun ζ ↦ w0 ^ s • ψ ζ) w 1 1).re
        rw [TauCeti.leviForm_comp_apply hP_c2.contDiffAt (hgs_c2 s)]
        exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hP_c2.contDiffOn).1
          hQ_psh _ (mem_univ _) _
      have hu_levi0 : (TauCeti.leviForm (hermitianPart (circAvgPoly k Q) ∘ ψ) w 1 1).re = 0 := by
        have hfd1 : fderiv ℝ (hermitianPart (circAvgPoly k Q) ∘ ψ) =ᶠ[𝓝 w]
            fderiv ℝ (fun _ : ℂ ↦ c₀) := hu_const.fderiv
        have hfd2 : fderiv ℝ (fderiv ℝ (hermitianPart (circAvgPoly k Q) ∘ ψ)) w =
            fderiv ℝ (fderiv ℝ (fun _ : ℂ ↦ c₀)) w := hfd1.fderiv_eq
        rw [TauCeti.re_leviForm_apply, hfd2]
        simp
      have hsum_eq : (TauCeti.leviForm (hermitianPart (circAvgPoly k Q) ∘ ψ) w 1 1).re =
          (1 / (2 * (k : ℝ))) * ∑ s ∈ Finset.range (2 * k),
            (TauCeti.leviForm (fun ζ : ℂ ↦ hermitianPart Q (w0 ^ s • ψ ζ)) w 1 1).re := by
        have hfn : (hermitianPart (circAvgPoly k Q) ∘ ψ) =
            (1 / (2 * (k : ℝ))) • fun ζ ↦ ∑ s ∈ Finset.range (2 * k),
              hermitianPart Q (w0 ^ s • ψ ζ) := by
          ext ζ; exact hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg (ψ ζ)
        rw [hfn, TauCeti.leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
          Complex.re_ofReal_mul]
        congr 1
        have hsum_add : ∀ S : Finset ℕ,
            (TauCeti.leviForm (fun ζ ↦ ∑ s ∈ S, hermitianPart Q (w0 ^ s • ψ ζ)) w 1 1).re =
            ∑ s ∈ S, (TauCeti.leviForm (fun ζ ↦ hermitianPart Q (w0 ^ s • ψ ζ)) w 1 1).re := by
          intro S
          induction S using Finset.cons_induction with
          | empty =>
            simp only [Finset.sum_empty]
            rw [TauCeti.re_leviForm_apply]
            simp
          | cons s S hs ih =>
            have hS_c2 : ContDiffAt ℝ 2 (fun ζ ↦ ∑ j ∈ S, hermitianPart Q (w0 ^ j • ψ ζ)) w :=
              ContDiffAt.sum fun j _ ↦ hterm_c2 j
            have hfun_add : (fun ζ ↦ ∑ j ∈ Finset.cons s S hs,
                hermitianPart Q (w0 ^ j • ψ ζ)) =
                (fun ζ ↦ hermitianPart Q (w0 ^ s • ψ ζ)) +
                  (fun ζ ↦ ∑ j ∈ S, hermitianPart Q (w0 ^ j • ψ ζ)) := by
              ext ζ; exact Finset.sum_cons hs
            rw [hfun_add, TauCeti.leviForm_add (hterm_c2 s) hS_c2, LinearMap.add_apply,
              LinearMap.add_apply, Complex.add_re, ih, Finset.sum_cons]
        exact hsum_add (Finset.range (2 * k))
      rw [hsum_eq] at hu_levi0
      have hpos_inv : (1 / (2 * (k : ℝ))) ≠ 0 := by positivity
      have hsum0 : ∑ s ∈ Finset.range (2 * k),
          (TauCeti.leviForm (fun ζ : ℂ ↦ hermitianPart Q (w0 ^ s • ψ ζ)) w 1 1).re = 0 :=
        (mul_eq_zero.mp hu_levi0).resolve_left hpos_inv
      have h0_mem : 0 ∈ Finset.range (2 * k) := Finset.mem_range.mpr (by omega)
      have hterm0 : (TauCeti.leviForm (fun ζ : ℂ ↦ hermitianPart Q (w0 ^ 0 • ψ ζ)) w 1 1).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hterm_nn s)).mp hsum0 0 h0_mem
      have hsimp : (fun ζ : ℂ ↦ hermitianPart Q (w0 ^ 0 • ψ ζ)) = hermitianPart Q ∘ ψ := by
        ext ζ; simp
      rw [hsimp] at hterm0
      rw [hterm0, mul_zero]
    intro w hw
    exact ⟨hP_c2.contDiffAt.comp w ((hψ_c2 w hw).restrict_scalars ℝ),
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, isOpen_ball.mem_nhds hw, hzero_all⟩⟩
  exact ⟨k, g, U, ψ, hk, hg_diff, hg_hom, isOpen_ball, hψ_an, ⟨0, mem_ball_self hδ_pos, hderiv_ne⟩,
    hlevel, hharm⟩

/-- **Strict total vanishing-order bound**: if `P = hermitianPart Q` has no homogeneous holomorphic
harmonic level curve and `u(1, 0) > 0`, and `α : Fin r → ℂ` lists the distinct harmonic slopes
with positive leading vanishing orders `2 * p j`, then **`∑ j : Fin r, p j < k`**. -/
theorem sum_mult_lt_k {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0]))
    {r : ℕ} {α : Fin r → ℂ} (hα_inj : Function.Injective α)
    (hα_mem : ∀ w : ℂ, hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) = 0 ↔
      ∃ j : Fin r, w = α j)
    {p : Fin r → ℕ} {A : Fin r → ℝ} {C_rem : Fin r → ℝ}
    (hA_pos : ∀ j, 0 < A j)
    (hu_asymp : ∀ j : Fin r, ∀ w : ℂ, ‖w - α j‖ ≤ 1 →
      |hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) -
        A j * ‖w - α j‖ ^ (2 * p j)| ≤ C_rem j * ‖w - α j‖ ^ (2 * p j + 1)) :
    ∑ j : Fin r, p j < k := by
  classical
  let u : EuclideanSpace ℂ (Fin 2) → ℝ := hermitianPart (circAvgPoly k Q)
  let f : ℂ → ℝ := fun w ↦ u (WithLp.toLp 2 ![w, 1])
  let S : Finset ℂ := Finset.univ.image α
  let D : ℕ := ∑ j : Fin r, p j
  let c₀ : ℝ := u (WithLp.toLp 2 ![1, 0])
  have hc₀_pos : 0 < c₀ := hu_pos
  have hu_nn : ∀ z, 0 ≤ u z := hermitianPart_circAvgPoly_nonneg hk hQ_pf hQ_deg hQ_psh
  have hu_cont : Continuous u := (contDiff_hermitianPart (circAvgPoly k Q)).continuous
  have hf_cont : Continuous f :=
    hu_cont.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop))
  have hf_pos : ∀ w : ℂ, w ∉ S → 0 < f w := fun w hw ↦ by
    have hnn := hu_nn (WithLp.toLp 2 ![w, 1])
    refine lt_of_le_of_ne hnn fun h0 ↦ hw ?_
    obtain ⟨j, rfl⟩ := (hα_mem w).mp h0.symm
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let W : ℂ → ℝ := fun w ↦
    if h : ∃ j : Fin r, w = α j then
      Real.log (A h.choose / ∏ i ∈ Finset.univ.erase h.choose, ‖α h.choose - α i‖ ^ (2 * p i))
    else
      Real.log (f w / ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i))
  have hW_off : ∀ w ∉ S,
      W w = Real.log (f w) - ∑ i : Fin r, (2 * p i : ℝ) * Real.log ‖w - α i‖ := by
    intro w hw
    have hnot : ¬ ∃ j : Fin r, w = α j := fun ⟨j, hj⟩ ↦
      hw (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
    dsimp only [W]; simp only [hnot, ↓reduceDIte]
    have hne : ∀ i : Fin r, ‖w - α i‖ ≠ 0 := fun i ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      fun heq ↦ hnot ⟨i, heq⟩)
    have hprod_pos : 0 < ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i) :=
      Finset.prod_pos fun i _ ↦ pow_pos (lt_of_le_of_ne (norm_nonneg _) (hne i).symm) _
    rw [Real.log_div (hf_pos w hw).ne' hprod_pos.ne',
      Real.log_prod fun i _ ↦ pow_ne_zero _ (hne i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_pow]; push_cast; ring
  have hW_at : ∀ j : Fin r,
      W (α j) = Real.log (A j / ∏ i ∈ Finset.univ.erase j, ‖α j - α i‖ ^ (2 * p i)) := by
    intro j
    have hex : ∃ i : Fin r, α j = α i := ⟨j, rfl⟩
    dsimp only [W]; simp only [hex, ↓reduceDIte]
    have hch : hex.choose = j := hα_inj hex.choose_spec.symm
    rw [hch]
  -- Step 1: `W` is continuous on all of `ℂ`.
  have hW_cont : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro w₀
    by_cases hw₀ : w₀ ∈ S
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw₀
      have hprod_pos : 0 < ∏ i ∈ Finset.univ.erase j, ‖α j - α i‖ ^ (2 * p i) :=
        Finset.prod_pos fun i hi ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
          fun h ↦ (Finset.mem_erase.mp hi).1 (hα_inj h.symm))) _
      have hsep : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i : Fin r, i ≠ j → δ ≤ ‖α j - α i‖ := by
        by_cases hemp : (Finset.univ.erase j : Finset (Fin r)).Nonempty
        · let dmin : ℝ := (Finset.univ.erase j).inf' hemp fun i ↦ ‖α j - α i‖
          have hd_pos : 0 < dmin := by
            rw [Finset.lt_inf'_iff]
            intro i hi; exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
              (Finset.mem_erase.mp hi).1 (hα_inj h.symm))
          refine ⟨min 1 dmin, lt_min zero_lt_one hd_pos, min_le_left _ _, fun i hi ↦
            (min_le_right _ _).trans (Finset.inf'_le _
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))⟩
        · refine ⟨1, zero_lt_one, le_rfl, fun i hi ↦ ?_⟩
          exact absurd ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩ hemp
      obtain ⟨δ, hδ_pos, hδ_le1, hδ_sep⟩ := hsep
      have hq_lim : Tendsto (fun w ↦ f w / ‖w - α j‖ ^ (2 * p j)) (𝓝[≠] α j) (𝓝 (A j)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let δ' : ℝ := min δ (ε / (max (C_rem j) 0 + 1))
        have hδ'_pos : 0 < δ' := lt_min hδ_pos (div_pos hε (by positivity))
        filter_upwards
          [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (α j) hδ'_pos),
            self_mem_nhdsWithin] with w hwb hwne
        have hdist : ‖w - α j‖ < δ' := by simpa [Metric.mem_ball, dist_eq_norm] using hwb
        have hle1 : ‖w - α j‖ ≤ 1 := hdist.le.trans ((min_le_left _ _).trans hδ_le1)
        have hpos : 0 < ‖w - α j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
        have hpow_pos : 0 < ‖w - α j‖ ^ (2 * p j) := pow_pos hpos _
        have hbd : |f w - A j * ‖w - α j‖ ^ (2 * p j)| ≤
            C_rem j * ‖w - α j‖ ^ (2 * p j + 1) := hu_asymp j w hle1
        rw [Real.dist_eq]
        have heq : f w / ‖w - α j‖ ^ (2 * p j) - A j =
            (f w - A j * ‖w - α j‖ ^ (2 * p j)) / ‖w - α j‖ ^ (2 * p j) := by
          field_simp [hpow_pos.ne']
        rw [heq, abs_div, abs_of_pos hpow_pos, div_lt_iff₀ hpow_pos]
        have h1 : |f w - A j * ‖w - α j‖ ^ (2 * p j)| ≤
            C_rem j * ‖w - α j‖ * ‖w - α j‖ ^ (2 * p j) := by
          rw [pow_succ] at hbd; linarith
        have h2 : C_rem j * ‖w - α j‖ < ε := by
          have hlt : ‖w - α j‖ < ε / (max (C_rem j) 0 + 1) := hdist.trans_le (min_le_right _ _)
          have hmul : (max (C_rem j) 0 + 1) * ‖w - α j‖ < ε := by
            rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < max (C_rem j) 0 + 1), mul_comm] at hlt
          have : C_rem j * ‖w - α j‖ ≤ max (C_rem j) 0 * ‖w - α j‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
          linarith
        exact h1.trans_lt (mul_lt_mul_of_pos_right h2 hpow_pos)
      have hp_lim : Tendsto (fun w ↦ ∏ i ∈ Finset.univ.erase j, ‖w - α i‖ ^ (2 * p i))
          (𝓝[≠] α j) (𝓝 (∏ i ∈ Finset.univ.erase j, ‖α j - α i‖ ^ (2 * p i))) := by
        have hcont : Continuous (fun w : ℂ ↦ ∏ i ∈ Finset.univ.erase j, ‖w - α i‖ ^ (2 * p i)) :=
          by fun_prop
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hdiv_lim := (hq_lim.div hp_lim hprod_pos.ne').log (div_pos (hA_pos j) hprod_pos).ne'
      have hW_ev : W =ᶠ[𝓝[≠] α j]
          fun w ↦ Real.log ((f w / ‖w - α j‖ ^ (2 * p j)) /
            ∏ i ∈ Finset.univ.erase j, ‖w - α i‖ ^ (2 * p i)) := by
        filter_upwards
          [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (α j) hδ_pos),
            self_mem_nhdsWithin] with w hwb hwne
        have hnot : ¬ ∃ i : Fin r, w = α i := by
          rintro ⟨i, rfl⟩
          have hij : i ≠ j := fun h ↦ hwne (congrArg α h)
          have hdist : ‖α i - α j‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hwb
          rw [norm_sub_rev] at hdist
          linarith [hδ_sep i hij]
        dsimp only [W]; simp only [hnot, ↓reduceDIte]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖w - α i‖ ^ (2 * p i))
          (Finset.mem_univ j), div_div]
      have hlim_ne : Tendsto W (𝓝[≠] α j) (𝓝 (W (α j))) := by
        rw [hW_at j]; exact hdiv_lim.congr' hW_ev.symm
      have hnhds : 𝓝 (α j) = pure (α j) ⊔ 𝓝[≠] (α j) := by
        rw [← nhdsWithin_insert,
          show insert (α j) {α j}ᶜ = univ by ext x; simp [em], nhdsWithin_univ]
      rw [ContinuousAt, hnhds, tendsto_sup]
      exact ⟨tendsto_pure_nhds W (α j), hlim_ne⟩
    · have hopen : IsOpen (S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
      have hEq : W =ᶠ[𝓝 w₀] fun w ↦ Real.log (f w / ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i)) := by
        filter_upwards [hopen.mem_nhds hw₀] with w hw
        have hnot : ¬ ∃ j : Fin r, w = α j := fun ⟨j, hj⟩ ↦
          hw (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
        dsimp only [W]; simp only [hnot, ↓reduceDIte]
      have hprod_pos : 0 < ∏ i : Fin r, ‖w₀ - α i‖ ^ (2 * p i) :=
        Finset.prod_pos fun i _ ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
          hw₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))) _
      have hq_cont : ContinuousAt
          (fun w : ℂ ↦ f w / ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i)) w₀ :=
        hf_cont.continuousAt.div
          ((by fun_prop : Continuous fun w : ℂ ↦ ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i)).continuousAt)
          hprod_pos.ne'
      have hcont_at : ContinuousAt (fun w ↦ Real.log (f w / ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i)))
          w₀ :=
        hq_cont.log (div_pos (hf_pos w₀ hw₀) hprod_pos).ne'
      exact hcont_at.congr hEq.symm
  -- Step 2: `W` is subharmonic off `S`, hence on all of `ℂ` by finite-set removable singularity.
  have hW_psh_off : IsPlurisubharmonicOn (fun z ↦ (W z : EReal)) (univ \ (S : Set ℂ)) := by
    have hlogf_psh : IsPlurisubharmonicOn (fun z ↦ (Real.log (f z) : EReal)) (univ \ (S : Set ℂ)) :=
      (isPlurisubharmonicOn_log_circAvgPoly_slice hk hQ_pf hQ_deg hQ_psh).mono fun z hz ↦
        hf_pos z (by simpa using hz)
    have hsum_psh : ∀ T : Finset (Fin r),
        IsPlurisubharmonicOn
          (fun z : ℂ ↦ ((∑ i ∈ T, -(2 * p i : ℝ) * Real.log ‖z - α i‖ : ℝ) : EReal))
          (univ \ (S : Set ℂ)) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simpa using isPlurisubharmonicOn_coe_const 0 (univ \ (S : Set ℂ))
      | cons j T hj ih =>
        have hsub : univ \ (S : Set ℂ) ⊆ ({α j} : Set ℂ)ᶜ := fun z hz heq ↦
          hz.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨j, Finset.mem_univ j, (by simpa using heq : z = α j).symm⟩))
        have hj_psh : IsPlurisubharmonicOn
            (fun z : ℂ ↦ ((2 * p j : ℝ) : EReal) * (-Real.log ‖z - α j‖ : EReal))
            (univ \ (S : Set ℂ)) :=
          ((isPlurisubharmonicOn_neg_log_norm_sub (α j)).mono hsub).const_mul (by positivity)
        refine (hj_psh.add ih).congr fun z _ ↦ ?_
        simp only [Pi.add_apply, Finset.sum_cons, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
    refine (hlogf_psh.add (hsum_psh Finset.univ)).congr fun z hz ↦ ?_
    have hzS : z ∉ S := by simpa using hz
    rw [Pi.add_apply, ← EReal.coe_add, hW_off z hzS]
    congr 1
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hW_psh : IsPlurisubharmonicOn (fun z ↦ (W z : EReal)) univ :=
    isPlurisubharmonicOn_of_sdiff_finset S hW_cont.continuousOn hW_psh_off
  -- Step 3: Asymptotic expansion of `W w` as `‖w‖ → ∞`.
  let R_S : ℝ := (∑ j : Fin r, ‖α j‖) + 1
  have hR_S_pos : 0 < R_S := by positivity
  have halpha_le : ∀ j : Fin r, ‖α j‖ < R_S := fun j ↦ by
    have : ‖α j‖ ≤ ∑ i : Fin r, ‖α i‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)
    linarith
  have hW_asymp : ∀ w : ℂ, R_S < ‖w‖ →
      W w = 2 * ((k : ℝ) - (D : ℝ)) * Real.log ‖w‖ +
        Real.log (u (WithLp.toLp 2 ![1, w⁻¹]) /
          ∏ i : Fin r, ‖1 - α i * w⁻¹‖ ^ (2 * p i)) := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := hR_S_pos.trans hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hw_notS : w ∉ S := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      linarith [halpha_le j, hj ▸ hw]
    have hsm : (WithLp.toLp 2 ![w, 1] : EuclideanSpace ℂ (Fin 2)) =
        w • WithLp.toLp 2 ![1, w⁻¹] := by
      ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel₀ hw_ne]
    have hf_eq : f w = ‖w‖ ^ (2 * k) * u (WithLp.toLp 2 ![1, w⁻¹]) := by
      dsimp only [f, u]; rw [hsm, hermitianPart_circAvgPoly_smul]
    have hprod_eq : ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i) =
        ‖w‖ ^ (2 * D) * ∏ i : Fin r, ‖1 - α i * w⁻¹‖ ^ (2 * p i) := by
      have hfac : ∀ i : Fin r, ‖w - α i‖ ^ (2 * p i) =
          ‖w‖ ^ (2 * p i) * ‖1 - α i * w⁻¹‖ ^ (2 * p i) := fun i ↦ by
        rw [← mul_pow, ← norm_mul]
        congr 2; field_simp [hw_ne]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      rfl
    have hu_inv_pos : 0 < u (WithLp.toLp 2 ![1, w⁻¹]) := by
      have := hf_pos w hw_notS; rw [hf_eq] at this
      exact pos_of_mul_pos_right this (pow_nonneg hw_pos.le _)
    have hp_inv_pos : 0 < ∏ i : Fin r, ‖1 - α i * w⁻¹‖ ^ (2 * p i) := by
      refine Finset.prod_pos fun i _ ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)) _
      have h1 : ‖α i * w⁻¹‖ = 1 := by rw [← h, norm_one]
      rw [norm_mul, norm_inv] at h1
      have : ‖α i‖ = ‖w‖ := by
        field_simp [hw_pos.ne'] at h1; linarith
      linarith [halpha_le i]
    have hnot : ¬ ∃ j : Fin r, w = α j := fun ⟨j, hj⟩ ↦
      hw_notS (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
    dsimp only [W]; simp only [hnot, ↓reduceDIte]; rw [hf_eq, hprod_eq]
    have hdiv_eq : (‖w‖ ^ (2 * k) * u (WithLp.toLp 2 ![1, w⁻¹])) /
        (‖w‖ ^ (2 * D) * ∏ i : Fin r, ‖1 - α i * w⁻¹‖ ^ (2 * p i)) =
        (‖w‖ ^ (2 * k) / ‖w‖ ^ (2 * D)) *
          (u (WithLp.toLp 2 ![1, w⁻¹]) / ∏ i : Fin r, ‖1 - α i * w⁻¹‖ ^ (2 * p i)) := by
      field_simp [hw_pos.ne', hp_inv_pos.ne']
    rw [hdiv_eq, Real.log_mul (div_pos (pow_pos hw_pos _) (pow_pos hw_pos _)).ne'
      (div_pos hu_inv_pos hp_inv_pos).ne',
      Real.log_div (pow_pos hw_pos _).ne' (pow_pos hw_pos _).ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hbasis : (Filter.cocompact ℂ).HasBasis (fun _ : ℝ ↦ True) (fun R ↦ {w : ℂ | R < ‖w‖}) := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa [Set.compl_def, mem_closedBall_zero_iff, not_le] using
      Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)
  have hrem_lim : Tendsto (fun w : ℂ ↦
      Real.log (u (WithLp.toLp 2 ![1, w⁻¹]) / ∏ i : Fin r, ‖1 - α i * w⁻¹‖ ^ (2 * p i)))
      (Filter.cocompact ℂ) (𝓝 (Real.log c₀)) := by
    have hinv_lim : Tendsto (fun w : ℂ ↦ w⁻¹) (Filter.cocompact ℂ) (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹) (Filter.cocompact ℂ) (𝓝 0) :=
        (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop
      exact h1.congr fun w ↦ (norm_inv w).symm
    have hg_cont : ContinuousAt
        (fun ξ : ℂ ↦ Real.log (u (WithLp.toLp 2 ![1, ξ]) /
          ∏ i : Fin r, ‖1 - α i * ξ‖ ^ (2 * p i))) 0 := by
      have h1 : Continuous (fun ξ : ℂ ↦ u (WithLp.toLp 2 ![1, ξ])) :=
        hu_cont.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop))
      have h2 : Continuous (fun ξ : ℂ ↦ ∏ i : Fin r, ‖1 - α i * ξ‖ ^ (2 * p i)) := by fun_prop
      exact (h1.continuousAt.div h2.continuousAt (by simp)).log (by simpa [c₀] using hc₀_pos.ne')
    have hcomp := hg_cont.tendsto.comp hinv_lim
    simpa only [Function.comp_def, inv_zero, mul_zero, sub_zero, norm_one, one_pow,
      Finset.prod_const_one, div_one, c₀] using hcomp
  -- Step 4: Rule out `k < D` (where `W → -∞`) and `D = k` (where `W ≡ log c₀`).
  by_contra hge
  push Not at hge
  rcases lt_or_eq_of_le hge with hlt | heq
  · -- Case `k < D`: `W w → -∞` as `‖w‖ → ∞`, contradicting maximum principle on `closedBall 0 R`.
    have hev_rem : ∀ᶠ w in Filter.cocompact ℂ,
        Real.log (u (WithLp.toLp 2 ![1, w⁻¹]) / ∏ i : Fin r, ‖1 - α i * w⁻¹‖ ^ (2 * p i)) <
          Real.log c₀ + 1 :=
      hrem_lim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨R₁, _, hR₁⟩ := hbasis.eventually_iff.mp hev_rem
    let M0 : ℝ := |W 0| + |Real.log c₀| + 2
    let R : ℝ := max (max (R₁ + 1) (R_S + 1)) (Real.exp M0)
    have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    obtain ⟨z_star, hz_fr, hz_max⟩ := (hW_psh.mono (subset_univ _)).exists_mem_frontier_forall_le
      (isCompact_closedBall 0 R) ⟨0, mem_closedBall_self hR_pos.le⟩
      ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hW_cont.continuousOn
        ).upperSemicontinuousOn
    have hznorm : ‖z_star‖ = R := by
      rw [frontier_closedBall (0 : ℂ) hR_pos.ne'] at hz_fr
      simpa [mem_sphere_zero_iff_norm] using hz_fr
    have hgt_RS : R_S < ‖z_star‖ := by
      rw [hznorm]
      exact lt_of_lt_of_le (by linarith) ((le_max_right (R₁ + 1) (R_S + 1)).trans (le_max_left _ _))
    have hgt_R1 : R₁ < ‖z_star‖ := by
      rw [hznorm]
      exact lt_of_lt_of_le (by linarith) ((le_max_left (R₁ + 1) (R_S + 1)).trans (le_max_left _ _))
    have hlog_ge : M0 ≤ Real.log R := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos M0) (le_max_right _ _)
    have hrem_lt : Real.log (u (WithLp.toLp 2 ![1, z_star⁻¹]) /
        ∏ i : Fin r, ‖1 - α i * z_star⁻¹‖ ^ (2 * p i)) < Real.log c₀ + 1 := hR₁ hgt_R1
    have hkd : 2 * ((k : ℝ) - (D : ℝ)) ≤ -2 := by
      have : (k : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hlt
      linarith
    have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
    have hlogR_nn : 0 ≤ Real.log R := hM0_nn.trans hlog_ge
    have hmul_le : 2 * ((k : ℝ) - (D : ℝ)) * Real.log R ≤ -2 * M0 := by
      calc 2 * ((k : ℝ) - (D : ℝ)) * Real.log R
          ≤ (-2) * Real.log R := mul_le_mul_of_nonneg_right hkd hlogR_nn
        _ ≤ (-2) * M0 := by linarith
    have hWz : W z_star = 2 * ((k : ℝ) - (D : ℝ)) * Real.log R +
        Real.log (u (WithLp.toLp 2 ![1, z_star⁻¹]) /
          ∏ i : Fin r, ‖1 - α i * z_star⁻¹‖ ^ (2 * p i)) := by
      rw [hW_asymp z_star hgt_RS, hznorm]
    have hle_max : W 0 ≤ W z_star :=
      EReal.coe_le_coe_iff.mp (hz_max 0 (mem_closedBall_self hR_pos.le))
    have habs_W0 : -|W 0| ≤ W 0 := neg_abs_le _
    have habs_c0 : Real.log c₀ ≤ |Real.log c₀| := le_abs_self _
    have : 0 ≤ |W 0| := abs_nonneg _
    have : 0 ≤ |Real.log c₀| := abs_nonneg _
    dsimp only [M0] at hmul_le
    linarith
  · -- Case `D = k`: `W w → Real.log c₀` as `‖w‖ → ∞`, so `W` is bounded above ⇒ constant ⇒ curve!
    have hW_lim : Tendsto W (Filter.cocompact ℂ) (𝓝 (Real.log c₀)) := by
      refine hrem_lim.congr' ?_
      refine hbasis.eventually_iff.mpr ⟨R_S, trivial, fun w hw ↦ ?_⟩
      rw [hW_asymp w hw, heq, sub_self, mul_zero, zero_mul, zero_add]
    have hW_bdd : ∃ M : ℝ, ∀ z : ℂ, W z ≤ M := by
      obtain ⟨R₁, _, hR₁⟩ := hbasis.eventually_iff.mp
        (hW_lim.eventually (Iio_mem_nhds (show Real.log c₀ < Real.log c₀ + 1 by linarith)))
      obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
        hW_cont.continuousOn
      refine ⟨max M₀ (Real.log c₀ + 1), fun z ↦ ?_⟩
      by_cases hz : ‖z‖ ≤ R₁
      · have hbd : |W z| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ z (mem_closedBall_zero_iff.mpr hz)
        exact ((le_abs_self _).trans hbd).trans (le_max_left _ _)
      · exact (hR₁ (lt_of_not_ge hz)).le.trans (le_max_right _ _)
    obtain ⟨M, hM⟩ := hW_bdd
    have hW_const : ∀ z : ℂ, W z = W 0 := fun z ↦
      eq_const_of_isPlurisubharmonicOn_bddAbove_complex hW_cont hW_psh hM z 0
    have hW0_eq : W 0 = Real.log c₀ := by
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ)) atTop (Filter.cocompact ℂ) := by
        rw [hbasis.tendsto_right_iff]
        intro R _
        obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        simp only [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
        have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact (le_max_left R 0).trans_lt (hN.trans_le hnR)
      have h1 : Tendsto (fun n : ℕ ↦ W ((n : ℝ) : ℂ)) atTop (𝓝 (Real.log c₀)) :=
        hW_lim.comp hseq
      have h2 : (fun n : ℕ ↦ W ((n : ℝ) : ℂ)) = fun _ ↦ W 0 := funext fun n ↦ hW_const _
      rw [h2] at h1
      exact tendsto_nhds_unique tendsto_const_nhds h1
    have hinv_nat : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hf_eq_prod : ∀ w : ℂ, f w = c₀ * ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i) := by
      have hoff : ∀ w : ℂ, w ∉ S → f w = c₀ * ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i) := by
        intro w hw
        have hnot : ¬ ∃ j : Fin r, w = α j := fun ⟨j, hj⟩ ↦
          hw (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
        have hWw : W w = Real.log c₀ := (hW_const w).trans hW0_eq
        dsimp only [W] at hWw; simp only [hnot, ↓reduceDIte] at hWw
        have hprod_pos : 0 < ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i) :=
          Finset.prod_pos fun i _ ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
            hnot ⟨i, h⟩)) _
        have hdiv_eq := Real.log_injOn_pos (div_pos (hf_pos w hw) hprod_pos) hc₀_pos hWw
        exact (div_eq_iff hprod_pos.ne').mp hdiv_eq
      have hg_cont : Continuous (fun w : ℂ ↦ c₀ * ∏ i : Fin r, ‖w - α i‖ ^ (2 * p i)) := by
        fun_prop
      intro w
      let seq : ℕ → ℂ := fun n ↦ w + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
      have hseq_lim : Tendsto seq atTop (𝓝 w) := by
        simpa [seq] using tendsto_const_nhds.add hinv_nat
      have hseq_notS : ∀ᶠ n in atTop, seq n ∉ S := by
        have hall : ∀ a ∈ S, ∀ᶠ n in atTop, seq n ≠ a := fun a _ ↦ by
          by_cases haw : a = w
          · subst haw
            exact Eventually.of_forall fun n ↦ by
              simp only [seq, ne_eq, add_eq_left, Complex.ofReal_eq_zero, inv_eq_zero]
              positivity
          · exact hseq_lim.eventually_ne (Ne.symm haw)
        have hfin := (Filter.eventually_all_finset (I := S)).mpr hall
        exact hfin.mono fun n hn hmem ↦ hn (seq n) hmem rfl
      exact tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hseq_lim)
        ((hg_cont.continuousAt.tendsto.comp hseq_lim).congr'
          (hseq_notS.mono fun n hn ↦ (hoff (seq n) hn).symm))
    have hu_eq : ∀ z : EuclideanSpace ℂ (Fin 2),
        u z = c₀ * ‖∏ j : Fin r, (z.ofLp 0 - α j * z.ofLp 1) ^ p j‖ ^ 2 := by
      have hnz : ∀ z : EuclideanSpace ℂ (Fin 2), z.ofLp 1 ≠ 0 →
          u z = c₀ * ‖∏ j : Fin r, (z.ofLp 0 - α j * z.ofLp 1) ^ p j‖ ^ 2 := by
        intro z hz1
        have hsm : z = z.ofLp 1 • WithLp.toLp 2 ![z.ofLp 0 / z.ofLp 1, 1] := by
          ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hz1]
        conv_lhs => rw [hsm]
        rw [show u (z.ofLp 1 • WithLp.toLp 2 ![z.ofLp 0 / z.ofLp 1, 1]) =
            ‖z.ofLp 1‖ ^ (2 * k) * f (z.ofLp 0 / z.ofLp 1) from
          hermitianPart_circAvgPoly_smul k Q _ _]
        rw [hf_eq_prod]
        rw [norm_prod, ← Finset.prod_pow]
        have hfac : ∀ i : Fin r, ‖z.ofLp 0 - α i * z.ofLp 1‖ ^ (2 * p i) =
            ‖z.ofLp 1‖ ^ (2 * p i) * ‖z.ofLp 0 / z.ofLp 1 - α i‖ ^ (2 * p i) := fun i ↦ by
          rw [← mul_pow, ← norm_mul]
          congr 2; field_simp [hz1]
        have hprod_eq : ∏ j : Fin r, ‖(z.ofLp 0 - α j * z.ofLp 1) ^ p j‖ ^ 2 =
            ∏ j : Fin r, ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [norm_pow, ← pow_mul, mul_comm (p j) 2]
        rw [hprod_eq]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, heq]
        ring
      intro z
      have hcont_rhs : Continuous (fun w : EuclideanSpace ℂ (Fin 2) ↦
          c₀ * ‖∏ j : Fin r, (w.ofLp 0 - α j * w.ofLp 1) ^ p j‖ ^ 2) := by
        have hproj0 : Continuous (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) :=
          (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous
        have hproj1 : Continuous (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1) :=
          (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous
        fun_prop
      let seq : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦
        WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1 + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)]
      have h1 : Tendsto (fun n : ℕ ↦ z.ofLp 1 + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop
          (𝓝 (z.ofLp 1)) := by simpa using tendsto_const_nhds.add hinv_nat
      have hseq_lim : Tendsto seq atTop (𝓝 z) := by
        have hpi : Tendsto (fun n : ℕ ↦ ![z.ofLp 0, z.ofLp 1 + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)])
            atTop (𝓝 ![z.ofLp 0, z.ofLp 1]) :=
          tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> [exact tendsto_const_nhds; exact h1]
        have hz_eq : WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] = z := by
          ext i; fin_cases i <;> rfl
        exact hz_eq ▸ (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hpi
      have hseq_ne : ∀ᶠ n in atTop, (seq n).ofLp 1 ≠ 0 := by
        by_cases hz1 : z.ofLp 1 = 0
        · exact Eventually.of_forall fun n ↦ by
            change z.ofLp 1 + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0
            rw [hz1, zero_add]
            exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
        · exact h1.eventually_ne hz1
      exact tendsto_nhds_unique (hu_cont.continuousAt.tendsto.comp hseq_lim)
        ((hcont_rhs.continuousAt.tendsto.comp hseq_lim).congr'
          (hseq_ne.mono fun n hn ↦ (hnz (seq n) hn).symm))
    exact hQ_nc (hasHomogeneousHolomorphicHarmonicCurve_of_circAvgPoly_eq_norm_sq
      hk hQ_pf hQ_deg hQ_psh α p heq.symm hu_eq)

/-- Bundled corollary combining `finite_harmonic_slopes`, `leading_term_at_slope`, and
`sum_mult_lt_k`: every harmonic slope `α j` carries its exact local leading term `h j` with
coprime `(a j, b j)`, `1 ≤ p j`, and strict total order bound `∑ j : Fin r, p j < k`. -/
theorem exists_harmonic_slopes_sum_lt_k {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0])) :
    ∃ (r : ℕ) (α : Fin r → ℂ) (p l a b : Fin r → ℕ)
      (h : Fin r → ℂ → ℝ) (c : Fin r → ℕ → ℂ) (C_rem C_P : Fin r → ℝ),
      Function.Injective α ∧
      (∀ w : ℂ, hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) = 0 ↔
        ∃ j : Fin r, w = α j) ∧
      (∑ j : Fin r, p j < k) ∧
      (∀ j : Fin r,
        1 ≤ p j ∧ 2 * p j < 2 * k ∧ 1 ≤ l j ∧ 1 ≤ a j ∧ 1 ≤ b j ∧
        2 * p j = 2 * l j * a j ∧ 2 * k - 2 * p j = 2 * l j * b j ∧
        Nat.Coprime (a j) (b j) ∧ 0 < (c j (l j)).re ∧ 0 ≤ C_rem j ∧ 0 ≤ C_P j ∧
        (∀ ζ, h j ζ = univarMixedEval (2 * l j) (c j) ζ) ∧
        (∀ m ∈ Finset.Ico 1 (2 * l j), c j (2 * l j - m) = conj (c j m)) ∧
        ContDiff ℝ ∞ (h j) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, h j (t • ζ) = t ^ (2 * l j) * h j ζ) ∧
        IsPlurisubharmonicOn (fun ζ : ℂ ↦ (h j ζ : EReal)) univ ∧
        (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
          |hermitianPart Q z - h j ((z.ofLp 0 - α j * z.ofLp 1) ^ a j * z.ofLp 1 ^ b j)| ≤
            C_rem j * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j + 1) *
              ‖z.ofLp 1‖ ^ (2 * k - 2 * p j - 1)) ∧
        (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
          |hermitianPart Q z| ≤
            C_P j * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) *
              ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)) ∧
        (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
          |hermitianPart (circAvgPoly k Q) z -
            (c j (l j)).re * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j) *
              ‖z.ofLp 1‖ ^ (2 * k - 2 * p j)| ≤
            C_rem j * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p j + 1) *
              ‖z.ofLp 1‖ ^ (2 * k - 2 * p j - 1))) := by
  obtain ⟨r, α, hα_inj, hα_mem⟩ :=
    finite_harmonic_slopes hk hQ_pf hQ_deg hQ_psh hQ_nc hu_pos
  have hdata : ∀ j : Fin r,
      ∃ (p l a b : ℕ) (h : ℂ → ℝ) (c : ℕ → ℂ) (C_rem C_P : ℝ),
        1 ≤ p ∧ 2 * p < 2 * k ∧ 1 ≤ l ∧ 1 ≤ a ∧ 1 ≤ b ∧
        2 * p = 2 * l * a ∧ 2 * k - 2 * p = 2 * l * b ∧
        Nat.Coprime a b ∧ 0 < (c l).re ∧ 0 ≤ C_rem ∧ 0 ≤ C_P ∧
        (∀ ζ, h ζ = univarMixedEval (2 * l) c ζ) ∧
        (∀ m ∈ Finset.Ico 1 (2 * l), c (2 * l - m) = conj (c m)) ∧
        ContDiff ℝ ∞ h ∧
        (∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, h (t • ζ) = t ^ (2 * l) * h ζ) ∧
        IsPlurisubharmonicOn (fun ζ : ℂ ↦ (h ζ : EReal)) univ ∧
        (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
          |hermitianPart Q z - h ((z.ofLp 0 - α j * z.ofLp 1) ^ a * z.ofLp 1 ^ b)| ≤
            C_rem * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p + 1) *
              ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) ∧
        (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
          |hermitianPart Q z| ≤
            C_P * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)) ∧
        (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α j * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
          |hermitianPart (circAvgPoly k Q) z -
            (c l).re * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)| ≤
            C_rem * ‖z.ofLp 0 - α j * z.ofLp 1‖ ^ (2 * p + 1) *
              ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) := fun j ↦
    leading_term_at_slope hk hQ_pf hQ_deg hQ_psh hQ_nc ((hα_mem (α j)).mpr ⟨j, rfl⟩)
  choose p l a b h c C_rem C_P hspec using hdata
  have hsum : ∑ j : Fin r, p j < k := by
    refine sum_mult_lt_k hk hQ_pf hQ_deg hQ_psh hQ_nc hu_pos hα_inj hα_mem
      (p := p) (A := fun j ↦ (c j (l j)).re) (C_rem := C_rem)
      (fun j ↦ (hspec j).2.2.2.2.2.2.2.2.1) (fun j w hw ↦ ?_)
    have hbd := (hspec j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (WithLp.toLp 2 ![w, 1])
      (by simpa using hw)
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hbd
  exact ⟨r, α, p, l, a, b, h, c, C_rem, C_P, hα_inj, hα_mem, hsum, hspec⟩

end TotalOrderBound

end Complex
