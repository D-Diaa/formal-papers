module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpGreenTime
import PaperLib.Probability.JumpDirichletHeatKernel.BoundaryGreenIntegral

/-!
# Small-Time Ball Concentration and Diagonal Green Vanishing
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section SmallTimeAndDiag

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma measurable_nonlocalGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable u) :
    Measurable (nonlocalGenerator β α ψ κ u) := by
  have hrad_m : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
      continuous_norm.measurable
  obtain ⟨_, _, _, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hκ_m : Measurable (Function.uncurry κ) := hκ.2.2.2.1
  have hκ_diag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
    hκ_m.comp (measurable_id.prodMk measurable_id)
  have hf2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u (p.1 + p.2) + u (p.1 - p.2) - 2 * u p.1) *
        stableLikeRadialProfile β d α ψ ‖p.2‖) := by
    have ha : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u (p.1 + p.2)) := hu.comp (measurable_fst.add measurable_snd)
    have hb : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u (p.1 - p.2)) := hu.comp (measurable_fst.sub measurable_snd)
    have hc : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * u p.1) := measurable_const.mul (hu.comp measurable_fst)
    exact ((ha.add hb).sub hc).mul (hrad_m.comp measurable_snd)
  have hf1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u (p.1 + p.2) - u p.1) * (κ p.1 (p.1 + p.2) - κ p.1 p.1) *
        stableLikeRadialProfile β d α ψ ‖p.2‖) := by
    have hdu : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u (p.1 + p.2) - u p.1) :=
      (hu.comp (measurable_fst.add measurable_snd)).sub (hu.comp measurable_fst)
    have hdκ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        κ p.1 (p.1 + p.2) - κ p.1 p.1) :=
      (hκ_m.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).sub
        (hκ_diag.comp measurable_fst)
    exact (hdu.mul hdκ).mul (hrad_m.comp measurable_snd)
  have hi2 : Measurable (fun x ↦ ∫ h,
      (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) :=
    hf2.stronglyMeasurable.integral_prod_right.measurable
  have hi1 : Measurable (fun x ↦ ∫ h,
      (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖) :=
    hf1.stronglyMeasurable.integral_prod_right.measurable
  change Measurable (fun x ↦ (1 / 2 : ℝ) * κ x x *
      (∫ h, (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
      ∫ h, (u (x + h) - u x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖)
  exact ((measurable_const.mul hκ_diag).mul hi2).add hi1

private lemma exists_nonlocalGenerator_unitQuinticBump_small_bound
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C₀ ≥ 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ x : EuclideanSpace ℝ (Fin d),
        |nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x| ≤ C₀ * r ^ (-α) := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₂, hC₂, Cρ, hCρ, Ctail, hCtail, hbound⟩ :=
    nonlocalGenerator_integrable_and_bound hadm hκ
  have hρ_pos : 0 < ρ := lt_trans (half_pos hadm.alpha_pos) hκ.half_lt_rho
  let C₀ : ℝ := (1 / 2 : ℝ) * L₃ * (1952 * C₂ + 4 * Ctail) +
    (16 * L₄ * Cρ + 4 * L₃ * Ctail)
  have hC₀_nn : 0 ≤ C₀ := by
    have := hκ.L₃_pos.le; have := hκ.L₄_pos.le
    positivity
  refine ⟨C₀, hC₀_nn, fun x₀ {r} hr hr1 x ↦ ?_⟩
  have hlip := (lipschitzWith_unitQuinticBump x₀ hr).continuous
  have hbd := (hbound hlip.measurable (M₀ := 1) (M₁ := 16 / r) (M₂ := 1952 / r ^ 2)
    (δ := r) zero_le_one (by positivity) (by positivity) hr hr1 (x := x)
    (fun y ↦ abs_unitQuinticBump_le_one x₀ r y)
    (fun h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).1)
    (fun h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).2)).2.2
  have h2r : (1952 / r ^ 2) * C₂ * r ^ (2 - α) = 1952 * C₂ * r ^ (-α) := by
    rw [show (2 - α : ℝ) = ((2 : ℕ) : ℝ) + (-α) by push_cast; ring,
      Real.rpow_add hr, Real.rpow_natCast]
    field_simp [hr.ne']
  have h1r : (16 / r) * L₄ * Cρ * r ^ (1 + ρ - α) ≤ 16 * L₄ * Cρ * r ^ (-α) := by
    have hpow : r ^ (1 + ρ - α) = r * r ^ ρ * r ^ (-α) := by
      rw [show (1 + ρ - α : ℝ) = (1 + ρ) + (-α) by ring, Real.rpow_add hr,
        Real.rpow_add hr, Real.rpow_one]
    rw [hpow]
    have hrρ : r ^ ρ ≤ 1 := Real.rpow_le_one hr.le hr1 hρ_pos.le
    have hid : (16 / r) * L₄ * Cρ * (r * r ^ ρ * r ^ (-α)) =
        (16 * L₄ * Cρ * r ^ (-α)) * r ^ ρ := by field_simp [hr.ne']
    rw [hid]
    exact mul_le_of_le_one_right (by have := hκ.L₄_pos.le; positivity) hrρ
  refine hbd.trans ?_
  rw [h2r]
  calc (1 / 2 : ℝ) * L₃ * (1952 * C₂ * r ^ (-α) + 4 * 1 * Ctail * r ^ (-α)) +
        ((16 / r) * L₄ * Cρ * r ^ (1 + ρ - α) + 4 * 1 * L₃ * Ctail * r ^ (-α))
      ≤ (1 / 2 : ℝ) * L₃ * (1952 * C₂ * r ^ (-α) + 4 * 1 * Ctail * r ^ (-α)) +
          (16 * L₄ * Cρ * r ^ (-α) + 4 * 1 * L₃ * Ctail * r ^ (-α)) := by linarith
    _ = C₀ * r ^ (-α) := by dsimp only [C₀]; ring

private lemma inner_dirichletSemigroup_unitQuinticBump_small_sub_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r C₀ : ℝ} (hr : 0 < r) (_hr1 : r ≤ 1)
    (hgen_bd : ∀ x : EuclideanSpace ℝ (Fin d),
      |nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x| ≤ C₀ * r ^ (-α))
    (zφ : ↥(dirichletFormSpace hadm Set.univ))
    (hfu_ae : ((dirichletFormFst hadm Set.univ zφ :
      ↥(dirichletL2Submodule d Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        unitQuinticBump x₀ r)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (v : ↥(dirichletL2Submodule d Set.univ))
    (hv_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (v.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_int : Integrable (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hv_int_eq : ∫ x, (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 1) :
    ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, dirichletFormFst hadm Set.univ zφ⟫ -
        t * (C₀ * r ^ (-α)) ≤
      ⟪(dirichletSemigroup hadm isOpen_univ).op (t + ε) v,
        dirichletFormFst hadm Set.univ zφ⟫ := by
  have hφ_lip := lipschitzWith_unitQuinticBump x₀ hr
  have hφ_supp := hasCompactSupport_unitQuinticBump x₀ hr
  have hφ_dom : unitQuinticBump x₀ r ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hφ_supp hφ_lip
  have hfu_dom : ((dirichletFormFst hadm Set.univ zφ :
      ↥(dirichletL2Submodule d Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    (dirichletFormSpace_mem_nonlocalDomain hadm zφ).1
  let F : ℝ → ℝ := fun s ↦
    ⟪(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, dirichletFormFst hadm Set.univ zφ⟫
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    have hadd : Continuous (fun s : ℝ ↦ s + ε) := continuous_id.add continuous_const
    have horb : ContinuousOn (fun s : ℝ ↦
        (dirichletSemigroup hadm isOpen_univ).op (s + ε) v) (Icc 0 t) :=
      ((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit v).comp hadd.continuousOn
        fun s hs ↦ by change 0 ≤ s + ε; linarith [hs.1]
    exact horb.inner continuousOn_const
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t, ∃ dF : ℝ,
      HasDerivAt F dF s ∧ |dF| ≤ C₀ * r ^ (-α) := by
    intro s hs
    have hsε : 0 < s + ε := add_pos hs.1 hε
    have hmem_s : (dirichletSemigroup hadm isOpen_univ).op (s + ε) v ∈
        (dirichletGenerator hadm isOpen_univ).domain :=
      (dirichletSemigroup_op_mem_generator_domain_and_norm_le hadm isOpen_univ hsε v).1
    obtain ⟨zw, hzw_eq, hgen_inner⟩ :=
      dirichletGenerator_inner_dirichletFormFst hadm isOpen_univ ⟨_, hmem_s⟩ zφ
    have hd_op := dirichletSemigroup_hasDerivAt_add hadm isOpen_univ hs.1 hε v hmem_s
    have hderiv_F : HasDerivAt F
        ⟪dirichletGenerator hadm isOpen_univ
          ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩,
          dirichletFormFst hadm Set.univ zφ⟫ s := by
      simpa only [inner_zero_right, zero_add] using
        hd_op.inner ℝ (hasDerivAt_const s (dirichletFormFst hadm Set.univ zφ))
    let w_fn : EuclideanSpace ℝ (Fin d) → ℝ :=
      ((dirichletSemigroup hadm isOpen_univ).op (s + ε) v).1
    have hw_eq_zw : w_fn = ((dirichletFormFst hadm Set.univ zw :
        ↥(dirichletL2Submodule d Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
      dsimp only [w_fn]; rw [hzw_eq]
    have hw_dom : w_fn ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      rw [hw_eq_zw]; exact (dirichletFormSpace_mem_nonlocalDomain hadm zw).1
    have hL1 := dirichletSemigroup_l1_integral_le hadm isOpen_univ hsε.le hv_nn hv_int
    have hw_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] w_fn :=
      dirichletSemigroup_nonneg hadm isOpen_univ hsε.le hv_nn
    have hw_int : Integrable w_fn volume := hL1.1
    have hw_int_le : ∫ x, |w_fn x| ≤ 1 := by
      have hae : (fun x ↦ |w_fn x|) =ᵐ[volume] w_fn := by
        filter_upwards [hw_nn] with x hx; exact abs_of_nonneg hx
      rw [integral_congr_ae hae]
      exact hL1.2.trans_eq hv_int_eq
    have hgreen := half_dirichletForm_eq_neg_integral_nonlocalGenerator hadm
      hφ_dom hw_dom hw_int (S := Set.univ) (fun _ hx ↦ absurd (mem_univ _) hx)
      zero_le_one (by positivity : 0 ≤ 16 / r) (by positivity : 0 ≤ 1952 / r ^ 2)
      hr (fun y ↦ abs_unitQuinticBump_le_one x₀ r y)
      (fun x _ h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).1)
      (fun x _ h _ ↦ (unitQuinticBump_diff_bounds x₀ hr x h).2)
    have hform_eq : ⟪dirichletGenerator hadm isOpen_univ
          ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩,
          dirichletFormFst hadm Set.univ zφ⟫ =
        ∫ x, w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x := by
      rw [hgen_inner, ← hw_eq_zw,
        nonlocalDirichletForm_congr_right_ae hadm hw_dom hfu_dom hφ_dom hfu_ae,
        nonlocalEuclideanDirichletForm_symm, neg_mul, hgreen, neg_neg]
    have hint_prod : Integrable
        (fun x ↦ w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x) volume := by
      refine (hw_int.norm.const_mul (C₀ * r ^ (-α))).mono' ?_ ?_
      · have hm1 := (Lp.stronglyMeasurable
          ((dirichletSemigroup hadm isOpen_univ).op (s + ε) v).1).measurable
        have hm2 := measurable_nonlocalGenerator hadm hφ_lip.continuous.measurable
        exact (hm1.mul hm2).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, mul_comm |w_fn x|, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hgen_bd x) (abs_nonneg _)
    have hderiv_bd : |⟪dirichletGenerator hadm isOpen_univ
          ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩,
          dirichletFormFst hadm Set.univ zφ⟫| ≤ C₀ * r ^ (-α) := by
      rw [hform_eq]
      calc |∫ x, w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x|
          ≤ ∫ x, |w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ r) x| :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ x, (C₀ * r ^ (-α)) * |w_fn x| := by
            refine integral_mono hint_prod.abs (hw_int.abs.const_mul _) fun x ↦ ?_
            rw [abs_mul, mul_comm |w_fn x|]
            exact mul_le_mul_of_nonneg_right (hgen_bd x) (abs_nonneg _)
        _ = (C₀ * r ^ (-α)) * ∫ x, |w_fn x| := integral_const_mul _ _
        _ ≤ C₀ * r ^ (-α) := by
            have hc_nn : 0 ≤ C₀ * r ^ (-α) := (abs_nonneg _).trans (hgen_bd 0)
            exact (mul_le_mul_of_nonneg_left hw_int_le hc_nn).trans_eq (mul_one _)
    exact ⟨_, hderiv_F, hderiv_bd⟩
  choose dF hdF_at hdF_bd using fun s (hs : s ∈ Ioo 0 t) ↦ hF_deriv s hs
  let dF' : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioo 0 t then dF s hs else 0
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F dF' ht hF_cont
    (fun s hs ↦ by
      have heq : dF' s = dF s hs := by simp only [dF', hs, ↓reduceDIte]
      rw [heq]; exact hdF_at s hs)
  have hdFc : dF' c = dF c hc := by simp only [dF', hc, ↓reduceDIte]
  rw [hdFc] at hslope
  have hF_diff : F t - F 0 = dF c hc * t := by rw [hslope, sub_zero, div_mul_cancel₀ _ ht.ne']
  have hneg : -(C₀ * r ^ (-α)) ≤ dF c hc := (abs_le.mp (hdF_bd c hc)).1
  have hF0 : F 0 =
      ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, dirichletFormFst hadm Set.univ zφ⟫ := by
    dsimp only [F]; rw [zero_add]
  have hFt_ge : F 0 - t * (C₀ * r ^ (-α)) ≤ F t := by nlinarith
  rwa [hF0] at hFt_ge

/-- Small-time ball mass lower bound for `pCan`: for `0 < r ≤ 1` and `0 < t`,
`1 - C₀ * r ^ (-α) * t ≤ ∫ y in B(x₀, r), pCan hadm t x₀ y`. -/
theorem exists_pCan_ball_integral_sub_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C₀ ≥ 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ {t : ℝ}, 0 < t →
        1 - C₀ * r ^ (-α) * t ≤ ∫ y in Metric.ball x₀ r, pCan hadm t x₀ y := by
  obtain ⟨C₀, hC₀_nn, hgen_bd⟩ := exists_nonlocalGenerator_unitQuinticBump_small_bound hadm
  refine ⟨C₀, hC₀_nn, fun x₀ {r} hr hr1 {t} ht ↦ ?_⟩
  let φr : EuclideanSpace ℝ (Fin d) → ℝ := unitQuinticBump x₀ r
  have hφ_lip := lipschitzWith_unitQuinticBump x₀ hr
  have hφ_supp := hasCompactSupport_unitQuinticBump x₀ hr
  have hφ_mem : MemLp φr 2 volume := hφ_lip.continuous.memLp_of_hasCompactSupport hφ_supp
  have hφ_dom : φr ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hφ_supp hφ_lip
  let zφ : ↥(dirichletFormSpace hadm Set.univ) :=
    ⟨toJumpEnergySpace hadm hφ_mem hφ_dom,
      Submodule.le_topologicalClosure _ ⟨_, φr, hφ_supp, hφ_lip, subset_univ _, rfl⟩⟩
  let fu : ↥(dirichletL2Submodule d Set.univ) := dirichletFormFst hadm Set.univ zφ
  have hfu_ae : (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] φr :=
    MemLp.coeFn_toLp hφ_mem
  have hbound_s : ∀ {s : ℝ}, 0 < s →
      ⟪ballAvgSubmodule isOpen_univ x₀ s, fu⟫ - t * (C₀ * r ^ (-α)) ≤
        ⟪ballAvgSubmodule isOpen_univ x₀ s,
          (dirichletSemigroup hadm isOpen_univ).op t fu⟫ := by
    intro s hs
    let v : ↥(dirichletL2Submodule d Set.univ) := ballAvgSubmodule isOpen_univ x₀ s
    have hv_ae : (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (Metric.ball x₀ s).indicator (fun _ ↦ (volume.real (Metric.ball x₀ s))⁻¹) := by
      filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ s] with x hx
      simpa [inter_univ] using hx
    have hv_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [hv_ae] with x hx
      dsimp only [Pi.zero_apply]; rw [hx]
      exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) x
    have hv_int : Integrable (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
      ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator
        Metric.isOpen_ball.measurableSet).congr hv_ae.symm
    have hv_int_eq : ∫ x, (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 := by
      rw [integral_congr_ae hv_ae, integral_indicator Metric.isOpen_ball.measurableSet,
        setIntegral_const, smul_eq_mul]
      have hpos : 0 < volume.real (Metric.ball x₀ s) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hs).ne' measure_ball_lt_top.ne
      exact mul_inv_cancel₀ hpos.ne'
    have hbound_eps : ∀ {ε : ℝ}, 0 < ε →
        ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ - t * (C₀ * r ^ (-α)) ≤
          ⟪(dirichletSemigroup hadm isOpen_univ).op (t + ε) v, fu⟫ := fun hε ↦
      inner_dirichletSemigroup_unitQuinticBump_small_sub_le hadm x₀ hr hr1
        (hgen_bd x₀ hr hr1) zφ hfu_ae ht hε v hv_nn hv_int hv_int_eq
    have h0_lim : Tendsto (fun ε : ℝ ↦
          ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ - t * (C₀ * r ^ (-α)))
        (nhdsWithin 0 (Ioi 0)) (nhds (⟪v, fu⟫ - t * (C₀ * r ^ (-α)))) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (dirichletSemigroup hadm isOpen_univ).op ε v)
          (nhdsWithin 0 (Ioi 0)) (nhds v) := by
        have ho := (((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit
          v).continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto
        rw [(dirichletSemigroup hadm isOpen_univ).op_zero_apply] at ho
        exact ho.mono_left (nhdsWithin_mono 0 fun _ h ↦ h.le)
      exact (h1.inner tendsto_const_nhds).sub tendsto_const_nhds
    have ht_lim : Tendsto (fun ε : ℝ ↦
          ⟪(dirichletSemigroup hadm isOpen_univ).op (t + ε) v, fu⟫)
        (nhdsWithin 0 (Ioi 0))
        (nhds ⟪v, (dirichletSemigroup hadm isOpen_univ).op t fu⟫) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (dirichletSemigroup hadm isOpen_univ).op (t + ε) v)
          (nhdsWithin 0 (Ioi 0)) (nhds ((dirichletSemigroup hadm isOpen_univ).op t v)) := by
        have ho := (((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit
          v).continuousWithinAt (mem_Ici.mpr ht.le)).tendsto
        have hadd : Tendsto (fun ε : ℝ ↦ t + ε) (nhdsWithin 0 (Ioi 0))
            (nhdsWithin t (Ici 0)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hcont : Continuous (fun ε : ℝ ↦ t + ε) := continuous_const.add continuous_id
            simpa only [add_zero] using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            change 0 ≤ t + ε; linarith [ht.le, hε.out]
        exact ho.comp hadd
      have h2 := Filter.Tendsto.inner (𝕜 := ℝ) h1 (tendsto_const_nhds (x := fu))
      have hsym : ⟪(dirichletSemigroup hadm isOpen_univ).op t v, fu⟫ =
          ⟪v, (dirichletSemigroup hadm isOpen_univ).op t fu⟫ :=
        (dirichletSemigroup hadm isOpen_univ).symm ht.le v fu
      rwa [hsym] at h2
    exact le_of_tendsto_of_tendsto h0_lim ht_lim
      (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound_eps hε)
  have hL_lim : Tendsto (fun s : ℝ ↦
        ⟪ballAvgSubmodule isOpen_univ x₀ s, fu⟫ - t * (C₀ * r ^ (-α)))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 - t * (C₀ * r ^ (-α)))) := by
    have hφ_x0 : unitQuinticBump x₀ r x₀ = 1 := unitQuinticBump_self x₀ r
    have h1 : Tendsto (fun s : ℝ ↦ ⟪ballAvgSubmodule isOpen_univ x₀ s, fu⟫)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hloc_φ : ∀ s > 0, IntegrableOn (unitQuinticBump x₀ r) (Metric.ball x₀ s) volume :=
        fun s _ ↦ (hφ_lip.continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall x₀ s)).mono_set Metric.ball_subset_closedBall
      have havg := tendsto_setAverage_ball_of_continuousWithinAt hadm isOpen_univ
        (mem_univ x₀) hφ_lip.continuous.continuousWithinAt hloc_φ
      rw [hφ_x0] at havg
      refine havg.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
      symm
      change ⟪(ballAvgSubmodule isOpen_univ x₀ s).1, fu.1⟫ = _
      rw [dirichletL2_inner_eq]
      have hae : (fun z ↦ ((ballAvgSubmodule isOpen_univ x₀ s).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) z *
          (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) z) =ᵐ[volume]
          (Metric.ball x₀ s).indicator
            (fun z ↦ (volume.real (Metric.ball x₀ s))⁻¹ * φr z) := by
        filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ s, hfu_ae] with z hz1 hz2
        rw [hz1, hz2, univ_inter]
        by_cases hzb : z ∈ Metric.ball x₀ s <;> simp [hzb]
      rw [integral_congr_ae hae, integral_indicator Metric.isOpen_ball.measurableSet,
        integral_const_mul, setAverage_eq, smul_eq_mul]
    exact h1.sub tendsto_const_nhds
  have hR_lim : Tendsto (fun s : ℝ ↦
        ⟪ballAvgSubmodule isOpen_univ x₀ s, (dirichletSemigroup hadm isOpen_univ).op t fu⟫)
      (nhdsWithin 0 (Ioi 0)) (nhds (dirichletSemigroupRep hadm isOpen_univ t fu x₀)) := by
    have hcont : ContinuousWithinAt (dirichletSemigroupRep hadm isOpen_univ t fu) Set.univ x₀ :=
      continuousOn_dirichletSemigroupRep hadm isOpen_univ ht fu x₀ (mem_univ x₀)
    have hloc : ∀ s > 0, IntegrableOn (dirichletSemigroupRep hadm isOpen_univ t fu)
        (Metric.ball x₀ s) volume := fun s _ ↦
      (((Lp.memLp ((dirichletSemigroup hadm isOpen_univ).op t fu).1).ae_eq
        (dirichletSemigroupRep_ae_eq hadm isOpen_univ ht fu).symm).locallyIntegrable
        one_le_two).integrableOn_isCompact (isCompact_closedBall x₀ s)
        |>.mono_set Metric.ball_subset_closedBall
    have havg := tendsto_setAverage_ball_of_continuousWithinAt hadm isOpen_univ
      (mem_univ x₀) hcont hloc
    refine havg.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    symm
    change ⟪(ballAvgSubmodule isOpen_univ x₀ s).1,
      ((dirichletSemigroup hadm isOpen_univ).op t fu).1⟫ = _
    rw [dirichletL2_inner_eq]
    have hae : (fun z ↦ ((ballAvgSubmodule isOpen_univ x₀ s).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) z *
          (((dirichletSemigroup hadm isOpen_univ).op t fu).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) z) =ᵐ[volume]
        (Metric.ball x₀ s).indicator (fun z ↦ (volume.real (Metric.ball x₀ s))⁻¹ *
          dirichletSemigroupRep hadm isOpen_univ t fu z) := by
      filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ s,
        dirichletSemigroupRep_ae_eq hadm isOpen_univ ht fu] with z hz1 hz2
      rw [hz1, ← hz2, univ_inter]
      by_cases hzb : z ∈ Metric.ball x₀ s <;> simp [hzb]
    rw [integral_congr_ae hae, integral_indicator Metric.isOpen_ball.measurableSet,
      integral_const_mul, setAverage_eq, smul_eq_mul]
  have hrep_le : dirichletSemigroupRep hadm isOpen_univ t fu x₀ ≤
      ∫ y in Metric.ball x₀ r, pCan hadm t x₀ y := by
    rw [← integral_pDCan_mul_eq_rep hadm isOpen_univ ht x₀ fu]
    have hint_p := pCan_integrable hadm ht x₀
    have hae_mul : (fun y ↦ pDCan hadm Set.univ t x₀ y *
        (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[volume]
        fun y ↦ pCan hadm t x₀ y * φr y := by
      filter_upwards [hfu_ae] with y hy; rw [hy]; rfl
    rw [setIntegral_univ, integral_congr_ae hae_mul]
    have hp_nn : ∀ y, 0 ≤ pCan hadm t x₀ y := fun y ↦ pCan_nonneg hadm t x₀ y
    have heq_ball : ∫ y, pCan hadm t x₀ y * φr y =
        ∫ y in Metric.ball x₀ r, pCan hadm t x₀ y * φr y := by
      rw [← setIntegral_univ, ← union_compl_self (Metric.ball x₀ r),
        setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl]
      · have hzero : ∫ y in (Metric.ball x₀ r)ᶜ, pCan hadm t x₀ y * φr y = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          have hnorm : 3 / 4 * r ≤ ‖y - x₀‖ := by
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy; linarith
          dsimp only [φr]; rw [unitQuinticBump_eq_zero_of_le_norm hr hnorm, mul_zero]
        rw [hzero, add_zero]
      · refine (hint_p.norm.mono'
            ((pDCan_memLp_two hadm isOpen_univ ht x₀).aestronglyMeasurable.mul
              hφ_lip.continuous.measurable.aestronglyMeasurable) ?_).integrableOn
        filter_upwards with y
        rw [← pCan_def, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn y),
          Real.norm_of_nonneg (hp_nn y)]
        exact (mul_le_mul_of_nonneg_left (abs_unitQuinticBump_le_one x₀ r y)
          (hp_nn y)).trans_eq (mul_one _)
      · refine (integrable_zero (EuclideanSpace ℝ (Fin d)) ℝ _).integrableOn.congr_fun
          (fun y hy ↦ ?_) Metric.isOpen_ball.measurableSet.compl
        have hnorm : 3 / 4 * r ≤ ‖y - x₀‖ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy; linarith
        dsimp only [φr]; rw [unitQuinticBump_eq_zero_of_le_norm hr hnorm, mul_zero]; rfl
    rw [heq_ball]
    have hi : IntegrableOn (fun y ↦ pCan hadm t x₀ y * φr y) (Metric.ball x₀ r) volume := by
      refine hint_p.integrableOn.mono'
        ((pDCan_memLp_two hadm isOpen_univ ht x₀).aestronglyMeasurable.mul
          hφ_lip.continuous.measurable.aestronglyMeasurable).restrict ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (hp_nn y) (unitQuinticBump_nonneg x₀ r y))]
      exact (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y)
        (hp_nn y)).trans_eq (mul_one _)
    refine setIntegral_mono_on hi hint_p.integrableOn Metric.isOpen_ball.measurableSet
      fun y _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (unitQuinticBump_le_one x₀ r y)
      (hp_nn y)).trans_eq (mul_one _)
  have hstep := (le_of_tendsto_of_tendsto hL_lim hR_lim
    (eventually_nhdsWithin_of_forall fun s hs ↦ hbound_s hs)).trans hrep_le
  simpa only [mul_assoc, mul_comm t (C₀ * r ^ (-α))] using hstep

lemma tendsto_integral_ball_compl_pCan_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ ∫ y in (Metric.ball x r)ᶜ, pCan hadm t x y)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨C₀, _, hball⟩ := exists_pCan_ball_integral_sub_le hadm
  let r' : ℝ := min r 1
  have hr' : 0 < r' := lt_min hr zero_lt_one
  have hr'1 : r' ≤ 1 := min_le_right r 1
  refine squeeze_zero' (g := fun t : ℝ ↦ C₀ * r' ^ (-α) * t)
    (eventually_nhdsWithin_of_forall fun t _ ↦
      setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl fun y _ ↦
        pCan_nonneg hadm t x y)
    (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) ?_
  · have hsum : (∫ y in Metric.ball x r, pCan hadm t x y) +
        ∫ y in (Metric.ball x r)ᶜ, pCan hadm t x y = 1 := by
      rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
        (pCan_integrable hadm ht x).integrableOn (pCan_integrable hadm ht x).integrableOn,
        union_compl_self, setIntegral_univ, integral_pCan_eq_one hadm ht x]
    have hsub : ∫ y in Metric.ball x r', pCan hadm t x y ≤
        ∫ y in Metric.ball x r, pCan hadm t x y :=
      setIntegral_mono_set (pCan_integrable hadm ht x).integrableOn
        (ae_of_all _ fun y ↦ pCan_nonneg hadm t x y)
        (Eventually.of_forall (Metric.ball_subset_ball (min_le_left r 1)))
    have hlow := hball x hr' hr'1 ht
    linarith
  · have hc : Continuous (fun t : ℝ ↦ C₀ * r' ^ (-α) * t) :=
      continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_integral_pCan_mul_of_continuousAt (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ y, |f y| ≤ M) {x : EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousAt f x) :
    Tendsto (fun t : ℝ ↦ ∫ y, pCan hadm t x y * f y) (nhdsWithin 0 (Ioi 0)) (nhds (f x)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  have hlim_c := (Metric.tendsto_nhds.mp (tendsto_integral_ball_compl_pCan_zero hadm x hr))
    (ε / (4 * (M + 1))) (by positivity)
  rw [eventually_nhdsWithin_iff] at hlim_c ⊢
  filter_upwards [hlim_c] with t ht_imp ht_pos
  have hint_p := pCan_integrable hadm ht_pos x
  have hint_pf : Integrable (fun y ↦ pCan hadm t x y * f y) volume := by
    refine (hint_p.const_mul M).mono'
      (((measurable_pCan hadm).comp ((measurable_const (a := t)).prodMk
        ((measurable_const (a := x)).prodMk measurable_id))).mul hf_meas).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x y), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf_bdd y) (pCan_nonneg hadm t x y)
  have hsub_eq : (∫ y, pCan hadm t x y * f y) - f x =
      ∫ y, pCan hadm t x y * (f y - f x) := by
    have hfx : f x = ∫ y, pCan hadm t x y * f x := by
      rw [integral_mul_const, integral_pCan_eq_one hadm ht_pos x, one_mul]
    nth_rw 1 [hfx]
    rw [← integral_sub hint_pf (hint_p.mul_const (f x))]
    congr 1; ext y; ring
  have hint_diff : Integrable (fun y ↦ pCan hadm t x y * (f y - f x)) volume :=
    (hint_pf.sub (hint_p.mul_const (f x))).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply]; ring)
  have hsplit : ∫ y, pCan hadm t x y * (f y - f x) =
      (∫ y in Metric.ball x r, pCan hadm t x y * (f y - f x)) +
        ∫ y in (Metric.ball x r)ᶜ, pCan hadm t x y * (f y - f x) := by
    rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
      hint_diff.integrableOn hint_diff.integrableOn, union_compl_self, setIntegral_univ]
  have h1 : |∫ y in Metric.ball x r, pCan hadm t x y * (f y - f x)| ≤ ε / 2 := by
    calc |∫ y in Metric.ball x r, pCan hadm t x y * (f y - f x)|
        ≤ ∫ y in Metric.ball x r, ‖pCan hadm t x y * (f y - f x)‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ y in Metric.ball x r, pCan hadm t x y * (ε / 2) := by
          refine setIntegral_mono_on hint_diff.integrableOn.norm
            (hint_p.integrableOn.mul_const _) Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x y)]
          exact mul_le_mul_of_nonneg_left (hr_ball (Metric.mem_ball.mp hy)).le
            (pCan_nonneg hadm t x y)
      _ = (∫ y in Metric.ball x r, pCan hadm t x y) * (ε / 2) := integral_mul_const _ _
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ∫ y in Metric.ball x r, pCan hadm t x y
              ≤ ∫ y, pCan hadm t x y :=
                setIntegral_le_integral hint_p (ae_of_all _ fun y ↦ pCan_nonneg hadm t x y)
            _ = 1 := integral_pCan_eq_one hadm ht_pos x
      _ = ε / 2 := one_mul _
  have hc_lt := ht_imp ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
    Metric.isOpen_ball.measurableSet.compl fun y _ ↦ pCan_nonneg hadm t x y)] at hc_lt
  have h2 : |∫ y in (Metric.ball x r)ᶜ, pCan hadm t x y * (f y - f x)| < ε / 2 := by
    calc |∫ y in (Metric.ball x r)ᶜ, pCan hadm t x y * (f y - f x)|
        ≤ ∫ y in (Metric.ball x r)ᶜ, ‖pCan hadm t x y * (f y - f x)‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ y in (Metric.ball x r)ᶜ, pCan hadm t x y * (2 * (M + 1)) := by
          refine setIntegral_mono_on hint_diff.integrableOn.norm
            (hint_p.integrableOn.mul_const _) Metric.isOpen_ball.measurableSet.compl fun y _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x y)]
          have htri : |f y - f x| ≤ 2 * (M + 1) := by
            have := hf_bdd y; have := hf_bdd x
            rw [abs_le] at *; exact ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_left htri (pCan_nonneg hadm t x y)
      _ = (∫ y in (Metric.ball x r)ᶜ, pCan hadm t x y) * (2 * (M + 1)) := integral_mul_const _ _
      _ < (ε / (4 * (M + 1))) * (2 * (M + 1)) := mul_lt_mul_of_pos_right hc_lt (by positivity)
      _ = ε / 2 := by field_simp; norm_num
  rw [Real.dist_eq, hsub_eq, hsplit]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt h1 h2).trans_eq (add_halves ε))

theorem pCan_diag_smallTime_lower (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ c_diag > 0, ∃ t₀ > 0, ∀ {t : ℝ}, t ∈ Ioc 0 t₀ →
      ∀ x : EuclideanSpace ℝ (Fin d), c_diag * t ^ (-(d : ℝ) / α) ≤ pCan hadm t x x := by
  obtain ⟨C₀, hC₀_nn, hball⟩ := exists_pCan_ball_integral_sub_le hadm
  have hα_pos : 0 < α := hadm.alpha_pos
  let A : ℝ := 2 * (C₀ + 1)
  have hA_pos : 0 < A := by positivity
  let t₀ : ℝ := 2 * A⁻¹
  have ht₀_pos : 0 < t₀ := by positivity
  let c₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let c_diag : ℝ := (1 / 4 : ℝ) * (c₀ * (A / 2) ^ ((d : ℝ) / α))⁻¹
  have hc_diag_pos : 0 < c_diag := by positivity
  refine ⟨c_diag, hc_diag_pos, t₀, ht₀_pos, fun {t} ht x ↦ ?_⟩
  let s : ℝ := t / 2
  have hs_pos : 0 < s := half_pos ht.1
  have hs_le : s ≤ A⁻¹ := by dsimp only [s, t₀] at ht ⊢; linarith [ht.2]
  let r : ℝ := (A * s) ^ α⁻¹
  have hAs_pos : 0 < A * s := mul_pos hA_pos hs_pos
  have hAs_le1 : A * s ≤ 1 := (mul_le_mul_of_nonneg_left hs_le hA_pos.le).trans_eq
    (mul_inv_cancel₀ hA_pos.ne')
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hAs_pos _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one hAs_pos.le hAs_le1 (inv_pos.mpr hα_pos).le
  have hr_pow : r ^ (-α) = (A * s)⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_mul hAs_pos.le, mul_neg, inv_mul_cancel₀ hα_pos.ne', Real.rpow_neg_one]
  have hlow := hball x hr_pos hr_le1 hs_pos
  have herr : C₀ * r ^ (-α) * s ≤ 1 / 2 := by
    rw [hr_pow]
    calc C₀ * (A * s)⁻¹ * s = C₀ / A := by field_simp [hA_pos.ne', hs_pos.ne']
      _ ≤ (C₀ + 1) / (2 * (C₀ + 1)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  have hhalf : (1 / 2 : ℝ) ≤ ∫ y in Metric.ball x r, pCan hadm s x y := by linarith
  have hp_mem : MemLp (fun y ↦ pCan hadm s x y) 2 volume :=
    pDCan_memLp_two hadm isOpen_univ hs_pos x
  let V : ℝ := volume.real (Metric.ball x r)
  have hV_pos : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
  let I : ℝ := ∫ y in Metric.ball x r, pCan hadm s x y
  let c : ℝ := I / V
  have hp_sq_int : Integrable (fun y ↦ pCan hadm s x y ^ 2) volume := hp_mem.integrable_sq
  have hp_int_B : IntegrableOn (fun y ↦ pCan hadm s x y) (Metric.ball x r) volume :=
    (pCan_integrable hadm hs_pos x).integrableOn
  have hp_sq_int_B : IntegrableOn (fun y ↦ pCan hadm s x y ^ 2) (Metric.ball x r) volume :=
    hp_sq_int.integrableOn
  have hquad : 0 ≤ ∫ y in Metric.ball x r, (pCan hadm s x y - c) ^ 2 :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ sq_nonneg _
  have hquad_exp : ∫ y in Metric.ball x r, (pCan hadm s x y - c) ^ 2 =
      (∫ y in Metric.ball x r, pCan hadm s x y ^ 2) - 2 * c * I + c ^ 2 * V := by
    have hfun : (fun y ↦ (pCan hadm s x y - c) ^ 2) =
        fun y ↦ pCan hadm s x y ^ 2 - (2 * c) * pCan hadm s x y + c ^ 2 := by ext y; ring
    have hsub_int : IntegrableOn (fun y ↦ pCan hadm s x y ^ 2 - (2 * c) * pCan hadm s x y)
        (Metric.ball x r) volume := hp_sq_int_B.sub (hp_int_B.const_mul (2 * c))
    rw [hfun, integral_add hsub_int (integrableOn_const measure_ball_lt_top.ne),
      integral_sub hp_sq_int_B (hp_int_B.const_mul (2 * c)), integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_comm V (c ^ 2)]
  have hcs : I ^ 2 ≤ V * ∫ y in Metric.ball x r, pCan hadm s x y ^ 2 := by
    have hid : (∫ y in Metric.ball x r, pCan hadm s x y ^ 2) - 2 * c * I + c ^ 2 * V =
        (∫ y in Metric.ball x r, pCan hadm s x y ^ 2) - I ^ 2 / V := by
      dsimp only [c]; field_simp [hV_pos.ne']; ring
    have h1 : I ^ 2 / V ≤ ∫ y in Metric.ball x r, pCan hadm s x y ^ 2 := by
      linarith [hquad, hquad_exp]
    calc I ^ 2 = (I ^ 2 / V) * V := by field_simp [hV_pos.ne']
      _ ≤ V * ∫ y in Metric.ball x r, pCan hadm s x y ^ 2 :=
          (mul_le_mul_of_nonneg_right h1 hV_pos.le).trans_eq (mul_comm _ _)
  have hp_sq_le_diag : ∫ y in Metric.ball x r, pCan hadm s x y ^ 2 ≤ pCan hadm t x x := by
    have hle : ∫ y in Metric.ball x r, pCan hadm s x y ^ 2 ≤ ∫ y, pCan hadm s x y ^ 2 :=
      setIntegral_le_integral hp_sq_int (ae_of_all _ fun y ↦ sq_nonneg (pCan hadm s x y))
    have hchap := pCan_chapman hadm hs_pos hs_pos x x
    rw [show s + s = t by dsimp only [s]; ring] at hchap
    refine hle.trans_eq ?_
    rw [← hchap]; congr 1; ext y; rw [sq, pCan_symm hadm s y x]
  have hV_eq : V = c₀ * (A / 2) ^ ((d : ℝ) / α) * t ^ ((d : ℝ) / α) := by
    have h1 : V = r ^ d * c₀ := by
      dsimp only [V, c₀]; rw [volume_ball_eq_rpow_mul hadm.one_le_dim x hr_pos.le]
    have h2 : r ^ d = (A * s) ^ ((d : ℝ) / α) := by
      rw [← Real.rpow_natCast r d]
      dsimp only [r]
      rw [← Real.rpow_mul hAs_pos.le, inv_mul_eq_div]
    rw [h1, h2, show A * s = (A / 2) * t by dsimp only [s]; ring,
      Real.mul_rpow (by positivity) ht.1.le]
    ring
  have hdiv := div_le_div_of_nonneg_right
    ((by nlinarith [hhalf] : (1 / 4 : ℝ) ≤ I ^ 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hp_sq_le_diag hV_pos.le))) hV_pos.le
  rw [mul_div_cancel_left₀ _ hV_pos.ne'] at hdiv
  refine le_trans ?_ hdiv
  have ht_pow : (t ^ ((d : ℝ) / α))⁻¹ = t ^ (-(d : ℝ) / α) := by
    rw [← Real.rpow_neg ht.1.le, neg_div]
  have heq_diag : c_diag * t ^ (-(d : ℝ) / α) = (1 / 4 : ℝ) / V := by
    dsimp only [c_diag]
    rw [← ht_pow, hV_eq, div_eq_mul_inv]
    simp only [mul_inv, mul_assoc]
    ring
  exact le_of_eq heq_diag

/-- Under the transience condition `(if β = 0 then α else 2) < d`, the canonical Green function
vanishes on the diagonal (`greenFunction (pCan hadm) x x = 0`), because `pCan hadm t x x` is
not integrable on `(0, ∞)`. -/
theorem greenFunction_pCan_diag_eq_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    greenFunction (pCan hadm) x x = 0 := by
  rw [greenFunction_apply]
  refine integral_undef ?_
  intro hint
  obtain ⟨c_diag, hc_diag, t₀, ht₀, hlow⟩ := pCan_diag_smallTime_lower hadm
  have hα_lt_d : α < (d : ℝ) := by
    by_cases hβ : β = 0
    · simpa [hβ] using htrans
    · exact hadm.alpha_lt_two.trans (by simpa [hβ] using htrans)
  have h1_le_exp : 1 ≤ (d : ℝ) / α := ((one_lt_div hadm.alpha_pos).mpr hα_lt_d).le
  let a : ℝ := min t₀ 1
  have ha_pos : 0 < a := lt_min ht₀ zero_lt_one
  have ha_le1 : a ≤ 1 := min_le_right t₀ 1
  let L : ℝ := ∫ t in Ioi (0 : ℝ), pCan hadm t x x
  have hL_nn : 0 ≤ L := setIntegral_nonneg measurableSet_Ioi fun t _ ↦ pCan_nonneg hadm t x x
  let ε : ℝ := a * Real.exp (-(L / c_diag + 1))
  have hexp_lt : Real.exp (-(L / c_diag + 1)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have h1 : 0 ≤ L / c_diag := div_nonneg hL_nn hc_diag.le
    linarith
  have hε_pos : 0 < ε := mul_pos ha_pos (Real.exp_pos _)
  have hε_lt_a : ε < a := mul_lt_of_lt_one_right ha_pos hexp_lt
  have hsub_ioc : Ioc ε a ⊆ Ioi (0 : ℝ) := fun t ht ↦ hε_pos.trans ht.1
  have hIoc_le_L : ∫ t in Ioc ε a, c_diag * t⁻¹ ≤ L := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc ε a) :=
      (continuousOn_id (s := Icc ε a)).inv₀ fun t ht ↦ ne_of_gt (hε_pos.trans_le ht.1)
    have hint_inv : IntegrableOn (fun t : ℝ ↦ c_diag * t⁻¹) (Ioc ε a) volume :=
      (hcont.intervalIntegrable_of_Icc hε_lt_a.le).1.const_mul c_diag
    calc ∫ t in Ioc ε a, c_diag * t⁻¹
        ≤ ∫ t in Ioc ε a, pCan hadm t x x := by
          refine setIntegral_mono_on hint_inv (IntegrableOn.mono_set hint hsub_ioc)
            measurableSet_Ioc fun t ht ↦ ?_
          have ht_pos : 0 < t := hε_pos.trans ht.1
          have ht_t0 : t ∈ Ioc 0 t₀ := ⟨ht_pos, ht.2.trans (min_le_left t₀ 1)⟩
          have hrpow_le : t⁻¹ ≤ t ^ (-(d : ℝ) / α) := by
            rw [← Real.rpow_neg_one t, neg_div]
            exact Real.rpow_le_rpow_of_exponent_ge ht_pos (ht.2.trans ha_le1)
              (by rw [neg_le_neg_iff]; exact h1_le_exp)
          exact (mul_le_mul_of_nonneg_left hrpow_le hc_diag.le).trans (hlow ht_t0 x)
      _ ≤ ∫ t in Ioi (0 : ℝ), pCan hadm t x x :=
          setIntegral_mono_set hint (ae_of_all _ fun t ↦ pCan_nonneg hadm t x x)
            (Eventually.of_forall hsub_ioc)
  have hIoc_eq : ∫ t in Ioc ε a, c_diag * t⁻¹ = L + c_diag := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hε_lt_a.le,
      integral_inv_of_pos hε_pos ha_pos]
    have hlog : Real.log (a / ε) = L / c_diag + 1 := by
      have hid : a / ε = Real.exp (L / c_diag + 1) := by
        dsimp only [ε]
        rw [div_mul_eq_div_div, div_self ha_pos.ne', one_div, Real.exp_neg, inv_inv]
      rw [hid, Real.log_exp]
    rw [hlog]; field_simp [hc_diag.ne']
  linarith

end SmallTimeAndDiag

end ProbabilityTheory
