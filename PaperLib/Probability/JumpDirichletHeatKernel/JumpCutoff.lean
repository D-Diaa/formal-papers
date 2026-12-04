module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTruncDuhamel
public import PaperLib.Probability.JumpDirichletHeatKernel.DaviesTilting

/-!
# Truncated Cutoff Properties and Domain Range Bridge

Provides helper infrastructure for exponential tilting of `truncCanSemigroup`:
- `mem_range_dirichletFormFst_univ_of_mem_nonlocalDomain`: every $u \in L^2(\mathbb{R}^d)$ with
  a measurable representative in $\mathcal{F}(\mathbb{R}^d)$ lies in
  `Set.range (dirichletFormFst hadm Set.univ)`;
- `truncatedNonlocalGenerator_unitQuinticBump_bound_aux`: $O(m^{-1})$ decay of
  $\mathcal{L}_\rho(b_{0, m})$;
- `tilted_cutoff_properties_aux`: $L^2$, domain, regularity, and generator bounds for the
  cutoff tilted weight $\psi_R = b_{0, R} e^\varphi$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

section CutoffHelpers

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma lipschitzWith_of_diff_bound_aux
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x h, |φ (x + h) - φ x| ≤ L * ‖h‖) :
    LipschitzWith L.toNNReal φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm]
  have h := hφ y (x - y)
  rwa [show y + (x - y) = x by abel] at h

lemma lipschitzWith_exp_comp_aux
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ Lφ : ℝ}
    (hLφ : 0 ≤ Lφ) (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖) :
    LipschitzWith (Lφ * Real.exp Mφ).toNNReal (fun x ↦ Real.exp (φ x)) := by
  have hL_nn : 0 ≤ Lφ * Real.exp Mφ := mul_nonneg hLφ (Real.exp_nonneg Mφ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hL_nn, dist_eq_norm]
  have hdiff : |φ x - φ y| ≤ Lφ * ‖x - y‖ := by
    have h := hφ_lip y (x - y)
    rwa [show y + (x - y) = x by abel] at h
  rcases eq_or_ne (φ x) (φ y) with heq | hne
  · rw [heq, sub_self, abs_zero]; positivity
  · have hstep : ∀ u v : ℝ, u < v → |u| ≤ Mφ → |v| ≤ Mφ →
        |Real.exp v - Real.exp u| ≤ Real.exp Mφ * (v - u) := by
      intro u v huv hu hv
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp huv
        Real.continuous_exp.continuousOn (fun r _ ↦ Real.hasDerivAt_exp r)
      rw [eq_div_iff (sub_pos.mpr huv).ne'] at hslope
      rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr huv)), ← hslope]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (hc.2.le.trans ((le_abs_self v).trans hv)))
        (sub_nonneg.mpr huv.le)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm]
      have h1 := hstep (φ x) (φ y) hlt (hφ_bdd x) (hφ_bdd y)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdiff
      calc |Real.exp (φ y) - Real.exp (φ x)| ≤ Real.exp Mφ * (φ y - φ x) := h1
        _ ≤ Real.exp Mφ * (Lφ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg Mφ)
        _ = Lφ * Real.exp Mφ * ‖x - y‖ := by ring
    · have h1 := hstep (φ y) (φ x) hgt (hφ_bdd y) (hφ_bdd x)
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdiff
      calc |Real.exp (φ x) - Real.exp (φ y)| ≤ Real.exp Mφ * (φ x - φ y) := h1
        _ ≤ Real.exp Mφ * (Lφ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg Mφ)
        _ = Lφ * Real.exp Mφ * ‖x - y‖ := by ring

/-- Any $u \in L^2(\mathbb{R}^d)$ with a measurable representative
$u_0 \in \mathcal{F}(\mathbb{R}^d)$ lies in `Set.range (dirichletFormFst hadm Set.univ)`. -/
theorem mem_range_dirichletFormFst_univ_of_mem_nonlocalDomain
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu₀_ae : u₀ =ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    u ∈ Set.range (dirichletFormFst hadm Set.univ) := by
  have hu₀_mem : MemLp u₀ 2 volume := (Lp.memLp u.1).ae_eq hu₀_ae.symm
  let zu : jumpEnergySpace d β α ψ κ := toJumpEnergySpace hadm hu₀_mem hu₀_dom
  have hzu_mem : zu ∈ dirichletFormSpace hadm Set.univ := by
    rw [mem_dirichletFormSpace_iff_mem_closure, Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε ^ 2 / 4) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    obtain ⟨v, K, hv_supp, hv_lip, hv_L2, hv_E⟩ :=
      exists_ccLip_approx_ambient hadm hu₀_mem hu₀_dom hδ
    have hv_mem : MemLp v 2 volume := hv_lip.continuous.memLp_of_hasCompactSupport hv_supp
    have hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hv_supp hv_lip
    let zv : jumpEnergySpace d β α ψ κ := toJumpEnergySpace hadm hv_mem hv_dom
    have hzv_core :
        zv ∈ (dirichletCoreSpace hadm Set.univ : Set (jumpEnergySpace d β α ψ κ)) :=
      ⟨K, v, hv_supp, hv_lip, fun _ _ ↦ trivial, rfl⟩
    have hneg_mem : MemLp ((-1 : ℝ) • u₀) 2 volume := hu₀_mem.const_smul (-1 : ℝ)
    have hneg_dom :
        (-1 : ℝ) • u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      have hrew : (-1 : ℝ) • u₀ = fun x ↦ -u₀ x := by ext x; simp
      rw [hrew]
      exact mem_nonlocalEuclideanDirichletDomain_neg hu₀_dom
    have hsub_dom : v - u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff hv_dom hu₀_dom
    have hadd_dom :
        v + (-1 : ℝ) • u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      have hrew : v + (-1 : ℝ) • u₀ = v - u₀ := by ext x; simp [sub_eq_add_neg]
      rwa [hrew]
    have hadd_mem : MemLp (v + (-1 : ℝ) • u₀) 2 volume := hv_mem.add hneg_mem
    have hdiff_eq :
        zv - zu = toJumpEnergySpace hadm (hv_mem.sub hu₀_mem) hsub_dom := by
      have h1 : zv - zu = zv + (-1 : ℝ) • zu := by rw [neg_one_smul, sub_eq_add_neg]
      rw [h1]
      dsimp only [zv, zu]
      rw [toJumpEnergySpace_smul hadm (-1 : ℝ) hu₀_mem hu₀_dom hneg_mem hneg_dom,
        toJumpEnergySpace_add hadm hv_mem hneg_mem hv_dom hneg_dom hadd_mem hadd_dom]
      have hcongr_v : v + (-1 : ℝ) • u₀ = v - u₀ := by ext x; simp [sub_eq_add_neg]
      simp_rw [hcongr_v]
    have hsq : ‖zu - zv‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_rev, hdiff_eq, toJumpEnergySpace_norm_sq]
      have h1 : (∫ x, ((v - u₀) x) ^ 2) < ε ^ 2 / 4 := by
        simpa only [Pi.sub_apply] using hv_L2.trans_le (min_le_left _ _)
      have h2 : nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          (v - u₀) (v - u₀) < ε ^ 2 / 4 := by
        simpa only [Pi.sub_def] using hv_E.trans_le (min_le_left _ _)
      have h3 : (∫ x, ((v - u₀) x) ^ 2) +
          (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
            (v - u₀) (v - u₀) <
          ε ^ 2 / 4 + (1 / 2 : ℝ) * (ε ^ 2 / 4) :=
        add_lt_add h1 (mul_lt_mul_of_pos_left h2 (by norm_num))
      have h4 : ε ^ 2 / 4 + (1 / 2 : ℝ) * (ε ^ 2 / 4) < ε ^ 2 := by
        have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε
        linarith
      exact h3.trans h4
    have hdist : dist zu zv < ε := by
      rw [dist_eq_norm, ← abs_of_nonneg (norm_nonneg (zu - zv)), ← abs_of_pos hε]
      exact sq_lt_sq.mp (by simpa [sq_abs] using hsq)
    exact ⟨zv, hzv_core, hdist⟩
  refine ⟨⟨zu, hzu_mem⟩, Subtype.ext (Lp.ext ?_)⟩
  change (hu₀_mem.toLp u₀ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
    (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)
  exact (MemLp.coeFn_toLp hu₀_mem).trans hu₀_ae

lemma truncatedNonlocalGenerator_unitQuinticBump_bound_aux
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ 0, ∀ {m : ℝ}, 1 ≤ m → ∀ x : EuclideanSpace ℝ (Fin d),
      |truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 m) x| ≤ C / m := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
  have h1ρ : α < 1 + ρ_κ := by linarith [hadm.alpha_lt_two, hκ.half_lt_rho]
  obtain ⟨C₂, _, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  obtain ⟨Cρ, _, hballρ⟩ := radialProfile_ball_rpow_bound hadm h1ρ
  obtain ⟨Ctail, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  have hρ1 : 0 < ρ + 1 := by linarith
  obtain ⟨hb2_int, hb2_le⟩ := hball2 hρ1
  obtain ⟨hbρ_int, hbρ_le⟩ := hballρ one_pos
  obtain ⟨hc1_int, hc1_le⟩ := hcompl one_pos
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ
  have hB_sub : B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d),
      0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ := fun h ↦
    stableLikeRadialProfile_nonneg d α hψ ‖h‖
  set C : ℝ := (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) +
    16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
      2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α)))
  have hC_nn : 0 ≤ C := by
    have hL₃ := hκ.L₃_pos.le; have hL₄ := hκ.L₄_pos.le; positivity
  refine ⟨C, hC_nn, fun {m} hm x ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hb_meas : Measurable (unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) m) :=
    (lipschitzWith_unitQuinticBump 0 hm_pos).continuous.measurable
  have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  have hterm1 : |(1 / 2 : ℝ) * κ x x * ∫ h in B,
      (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
        2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
      (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) / m := by
    have hI_le : |∫ h in B,
        (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
          2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
        (1952 / m) * (C₂ * (ρ + 1) ^ (2 - α)) := by
      have hdom_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
          (1952 / m) * (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖))
          B volume :=
        (hb2_int.mono_set hB_sub).const_mul (1952 / m)
      calc |∫ h in B, (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
              2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖|
          ≤ ∫ h in B, |(unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
              2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ h in B, (1952 / m) *
              (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
            have hpt : ∀ h, |(unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
                  2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
                (1952 / m) *
                  (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
              intro h
              rw [abs_mul, abs_of_nonneg (hj_nn h), Real.rpow_two]
              have hbd :=
                (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hm_pos x h).2
              have hinv : 1952 / m ^ 2 ≤ 1952 / m := by
                have hmsq : m ≤ m ^ 2 := by nlinarith
                exact div_le_div_of_nonneg_left (by norm_num) hm_pos hmsq
              calc |unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
                      2 * unitQuinticBump 0 m x| * stableLikeRadialProfile β d α ψ ‖h‖
                  ≤ (1952 / m ^ 2 * ‖h‖ ^ 2) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                    mul_le_mul_of_nonneg_right hbd (hj_nn h)
                _ ≤ (1952 / m * ‖h‖ ^ 2) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)) (hj_nn h)
                _ = 1952 / m * (‖h‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
            have hf_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
                |(unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
                  2 * unitQuinticBump 0 m x) *
                  stableLikeRadialProfile β d α ψ ‖h‖|) B volume := by
              refine hdom_int.mono'
                (continuous_abs.measurable.comp ((((hb_meas.comp
                  (measurable_const.add measurable_id)).add
                  (hb_meas.comp (measurable_const.sub measurable_id))).sub
                  measurable_const).mul hj_meas)).aestronglyMeasurable
                (ae_of_all _ fun h ↦ ?_)
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              exact hpt h
            refine setIntegral_mono_on hf_int hdom_int
              Metric.isClosed_closedBall.measurableSet fun h _ ↦ hpt h
        _ = (1952 / m) *
              ∫ h in B, ‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖ :=
            integral_const_mul _ _
        _ ≤ (1952 / m) * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + 1),
              ‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_set hb2_int
              (ae_of_all _ fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
              hB_sub.eventuallySubset
        _ ≤ (1952 / m) * (C₂ * (ρ + 1) ^ (2 - α)) :=
            mul_le_mul_of_nonneg_left hb2_le (by positivity)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (hκ.nonneg x x))]
    calc (1 / 2 : ℝ) * κ x x * |∫ h in B,
            (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
              2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖|
        ≤ ((1 / 2 : ℝ) * L₃) * ((1952 / m) * (C₂ * (ρ + 1) ^ (2 - α))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hκ.le_upper x x) (by positivity)) hI_le
            (abs_nonneg _) (mul_nonneg (by positivity) hκ.L₃_pos.le)
      _ = (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) / m := by ring
  have hterm2 : |∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
        (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
      16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
        2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) / m := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
      (16 / m) * (if ‖h‖ < 1 then
        L₄ * (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)
        else 2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖)
    have hB1_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        L₄ * (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖))
        (Metric.ball 0 1) volume := hbρ_int.const_mul L₄
    have hB1c_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖) (Metric.ball 0 1)ᶜ volume :=
      hc1_int.const_mul (2 * L₃ * ρ)
    have hrew_g : g = fun h ↦ (16 / m) *
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun h ↦ L₄ *
            (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)) h +
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ.indicator
          (fun h ↦ 2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖) h) := by
      ext h; dsimp only [g]
      by_cases hh : ‖h‖ < 1
      · have hm1 : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hh
        simp [hh, hm1]
      · have hm1 : h ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hh
        simp [hh, hm1]
    have hg_int_full : Integrable g volume := by
      rw [hrew_g]
      exact ((hB1_int.integrable_indicator Metric.isOpen_ball.measurableSet).add
        (hB1c_int.integrable_indicator Metric.isOpen_ball.measurableSet.compl)).const_mul (16 / m)
    have hg_nn : ∀ h, 0 ≤ g h := fun h ↦ by
      dsimp only [g]; refine mul_nonneg (by positivity) ?_; split_ifs
      · exact mul_nonneg hκ.L₄_pos.le
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
      · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ.L₃_pos.le) hρ.le) (hj_nn h)
    have hpt_le : ∀ h ∈ B, |(unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
        (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤ g h := by
      intro h hhB
      have hhρ : ‖h‖ ≤ ρ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hhB
      have hlip := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hm_pos x h).1
      rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
      dsimp only [g]; split_ifs with hh1
      · have hdist : ‖x - (x + h)‖ < 1 := by
          rw [show x - (x + h) = -h by abel, norm_neg]; exact hh1
        have hκh := hκ.holder_bound hdist
        rw [show x - (x + h) = -h by abel, norm_neg] at hκh
        have hpow : ‖h‖ * ‖h‖ ^ ρ_κ = ‖h‖ ^ (1 + ρ_κ) := by
          rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
          · rw [← h0, zero_mul, Real.zero_rpow (by linarith [hadm.alpha_pos, h1ρ])]
          · rw [Real.rpow_add hpos, Real.rpow_one]
        calc |unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x| * |κ x (x + h) - κ x x| *
                stableLikeRadialProfile β d α ψ ‖h‖
            ≤ ((16 / m) * ‖h‖) * (L₄ * ‖h‖ ^ ρ_κ) *
                stableLikeRadialProfile β d α ψ ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hlip hκh (abs_nonneg _) (by positivity)) (hj_nn h)
          _ = (16 / m) * (L₄ * ((‖h‖ * ‖h‖ ^ ρ_κ) *
                stableLikeRadialProfile β d α ψ ‖h‖)) := by
              ring
          _ = (16 / m) * (L₄ * (‖h‖ ^ (1 + ρ_κ) *
                stableLikeRadialProfile β d α ψ ‖h‖)) := by
              rw [hpow]
      · have hκb : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
          rw [abs_le]
          constructor <;> linarith [hκ.nonneg x (x + h), hκ.le_upper x (x + h),
            hκ.nonneg x x, hκ.le_upper x x]
        calc |unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x| * |κ x (x + h) - κ x x| *
                stableLikeRadialProfile β d α ψ ‖h‖
            ≤ ((16 / m) * ‖h‖) * (2 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hlip hκb (abs_nonneg _) (by positivity)) (hj_nn h)
          _ ≤ ((16 / m) * ρ) * (2 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hhρ (by positivity))
                (mul_nonneg zero_le_two hκ.L₃_pos.le)) (hj_nn h)
          _ = (16 / m) * (2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
    have hf_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        |(unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖|) B volume := by
      refine hg_int_full.integrableOn.mono'
        (continuous_abs.measurable.comp ((((hb_meas.comp
          (measurable_const.add measurable_id)).sub measurable_const).mul
          ((hκ.measurable_uncurry.comp (measurable_const.prodMk
            (measurable_const.add measurable_id))).sub measurable_const)).mul
          hj_meas)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
        (ae_of_all _ fun h hhB ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_le h hhB
    have hint_g : ∫ h, g h ≤ (16 / m) *
        (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
          2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) := by
      rw [hrew_g, integral_const_mul,
        integral_add (hB1_int.integrable_indicator Metric.isOpen_ball.measurableSet)
          (hB1c_int.integrable_indicator Metric.isOpen_ball.measurableSet.compl),
        integral_indicator Metric.isOpen_ball.measurableSet,
        integral_indicator Metric.isOpen_ball.measurableSet.compl,
        integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hbρ_le hκ.L₄_pos.le)
        (mul_le_mul_of_nonneg_left hc1_le
          (mul_nonneg (mul_nonneg zero_le_two hκ.L₃_pos.le) hρ.le))
    calc |∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖|
        ≤ ∫ h in B, |(unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ h in B, g h :=
          setIntegral_mono_on hf_int hg_int_full.integrableOn
            Metric.isClosed_closedBall.measurableSet hpt_le
      _ ≤ ∫ h, g h := setIntegral_le_integral hg_int_full (ae_of_all _ hg_nn)
      _ ≤ (16 / m) * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
            2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) := hint_g
      _ = 16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
            2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) / m := by ring
  rw [truncatedNonlocalGenerator_def]
  calc |(1 / 2 : ℝ) * κ x x * (∫ h in B,
          (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
            2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖) +
          ∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖|
      ≤ |(1 / 2 : ℝ) * κ x x * (∫ h in B,
          (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
            2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖)| +
        |∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| := abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) / m +
          16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
            2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) / m := add_le_add hterm1 hterm2
    _ = C / m := by dsimp only [C]; ring

lemma truncatedNonlocalGenerator_measurable_and_bdd_aux
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M₀ M₁ M₂ δ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hf_bdd : ∀ x, |f x| ≤ M₀)
    (hf_lip : ∀ x h, ‖h‖ < δ → |f (x + h) - f x| ≤ M₁ * ‖h‖)
    (hf_c2 : ∀ x h, ‖h‖ < δ → |f (x + h) + f (x - h) - 2 * f x| ≤ M₂ * ‖h‖ ^ 2) :
    Measurable (truncatedNonlocalGenerator β α ψ κ ρ f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |truncatedNonlocalGenerator β α ψ κ ρ f x| ≤ B := by
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₂, _, Cρ, _, Ctail, _, hgen_ib⟩ :=
    nonlocalGenerator_integrable_and_bound hadm hκ
  obtain ⟨Λ, hΛ⟩ := exists_tailRate_bound hadm hρ
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  set B : ℝ :=
    (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α)) +
      (M₁ * L₄ * Cρ * δ' ^ (1 + ρ_κ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α)) +
      2 * (Λ : ℝ) * M₀
  have hB_nn : 0 ≤ B := by
    have hL₃ := hκ.L₃_pos.le; have hL₄ := hκ.L₄_pos.le; positivity
  have hj_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖z‖) :=
    (measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
      continuous_norm.measurable
  have hmeas : Measurable (truncatedNonlocalGenerator β α ψ κ ρ f) := by
    have hsm2 : StronglyMeasurable
        (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦
          (f (x + z) + f (x - z) - 2 * f x) * stableLikeRadialProfile β d α ψ ‖z‖) :=
      ((((hf_meas.comp (measurable_fst.add measurable_snd)).add
        (hf_meas.comp (measurable_fst.sub measurable_snd))).sub
        (measurable_const.mul (hf_meas.comp measurable_fst))).mul
        (hj_meas.comp measurable_snd)).stronglyMeasurable
    have hsm1 : StronglyMeasurable
        (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦
          (f (x + z) - f x) * (κ x (x + z) - κ x x) *
            stableLikeRadialProfile β d α ψ ‖z‖) :=
      ((((hf_meas.comp (measurable_fst.add measurable_snd)).sub
        (hf_meas.comp measurable_fst)).mul
        ((hκ.measurable_uncurry.comp (measurable_fst.prodMk
          (measurable_fst.add measurable_snd))).sub
          (hκ.measurable_uncurry.comp (measurable_fst.prodMk measurable_fst)))).mul
        (hj_meas.comp measurable_snd)).stronglyMeasurable
    have hdiag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
      hκ.measurable_uncurry.comp (measurable_id.prodMk measurable_id)
    have heq : truncatedNonlocalGenerator β α ψ κ ρ f = fun x ↦
        (1 / 2 : ℝ) * κ x x *
          (∫ z in Metric.closedBall 0 ρ, (f (x + z) + f (x - z) - 2 * f x) *
            stableLikeRadialProfile β d α ψ ‖z‖) +
        ∫ z in Metric.closedBall 0 ρ, (f (x + z) - f x) * (κ x (x + z) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖z‖ := by
      ext x; exact truncatedNonlocalGenerator_def β α ψ κ ρ f x
    rw [heq]
    exact ((measurable_const.mul hdiag).mul hsm2.integral_prod_right.measurable).add
      hsm1.integral_prod_right.measurable
  refine ⟨hmeas, B, hB_nn, fun x ↦ ?_⟩
  have hdecomp := nonlocalGenerator_sub_tail_eq_truncated hadm hρ hf_meas hM₀ hM₁ hM₂ hδ
    hf_bdd (hf_lip x) (hf_c2 x)
  have hng_bd := (hgen_ib hf_meas hM₀ hM₁ hM₂ hδ'_pos hδ'_le1 hf_bdd
    (fun z hz ↦ hf_lip x z (lt_of_lt_of_le hz (min_le_left δ 1)))
    (fun z hz ↦ hf_c2 x z (lt_of_lt_of_le hz (min_le_left δ 1)))).2.2
  have hK_bd : |∫ y, tailJumpKernel β α ψ κ ρ x y * f y| ≤ (Λ : ℝ) * M₀ := by
    have hJ_int := (hΛ x).1
    have hJ_nn : ∀ y, 0 ≤ tailJumpKernel β α ψ κ ρ x y := fun y ↦
      tailJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ x y
    calc |∫ y, tailJumpKernel β α ψ κ ρ x y * f y|
        ≤ ∫ y, |tailJumpKernel β α ψ κ ρ x y * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, tailJumpKernel β α ψ κ ρ x y * M₀ := by
          refine integral_mono_ae ?_ (hJ_int.mul_const M₀) (ae_of_all _ fun y ↦ ?_)
          · refine (hJ_int.mul_const M₀).mono'
              (continuous_abs.comp_aestronglyMeasurable
                (hJ_int.aestronglyMeasurable.mul hf_meas.aestronglyMeasurable))
              (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (hJ_nn y)]
            exact mul_le_mul_of_nonneg_left (hf_bdd y) (hJ_nn y)
          · dsimp only; rw [abs_mul, abs_of_nonneg (hJ_nn y)]
            exact mul_le_mul_of_nonneg_left (hf_bdd y) (hJ_nn y)
      _ = tailRate β α ψ κ ρ x * M₀ := by rw [integral_mul_const, tailRate_def]
      _ ≤ (Λ : ℝ) * M₀ := mul_le_mul_of_nonneg_right (hΛ x).2 hM₀
  have hR_bd : |tailRate β α ψ κ ρ x * f x| ≤ (Λ : ℝ) * M₀ := by
    rw [abs_mul, abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff ρ x)]
    exact mul_le_mul (hΛ x).2 (hf_bdd x) (abs_nonneg _) (NNReal.coe_nonneg Λ)
  rw [← hdecomp]
  have h1 := abs_sub (nonlocalGenerator β α ψ κ f x)
    ((∫ y, tailJumpKernel β α ψ κ ρ x y * f y) - tailRate β α ψ κ ρ x * f x)
  have h2 :=
    abs_sub (∫ y, tailJumpKernel β α ψ κ ρ x y * f y) (tailRate β α ψ κ ρ x * f x)
  dsimp only [B]; linarith

lemma tilted_cutoff_properties_aux (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ K₀ Lφ M₂ M_L1 C_bump R : ℝ}
    (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ) (hM₂ : 0 ≤ M₂)
    (hM_L1 : 0 ≤ M_L1) (hCbump_nn : 0 ≤ C_bump)
    (hR : 4 * (K₀ + ρ + 1) ≤ R)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    (hCbump : ∀ x, |truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 R) x| ≤
      C_bump / R) :
    let ψR : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ unitQuinticBump 0 R x * Real.exp (φ x)
    (∀ x, |ψR x| ≤ Real.exp Mφ) ∧
      HasCompactSupport ψR ∧
      (∃ Kψ : ℝ≥0, LipschitzWith Kψ ψR) ∧
      MemLp ψR 2 volume ∧
      ψR ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∃ M₁ M₂' δ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂' ∧ 0 < δ ∧
        (∀ x h, ‖h‖ < δ → |ψR (x + h) - ψR x| ≤ M₁ * ‖h‖) ∧
        (∀ x h, ‖h‖ < δ →
          |ψR (x + h) + ψR (x - h) - 2 * ψR x| ≤ M₂' * ‖h‖ ^ 2)) ∧
      (∀ x, truncatedNonlocalGenerator β α ψ κ ρ ψR x ≤
        M_L1 * Real.exp (φ x) + C_bump / R) := by
  intro ψR
  have hR_pos : 0 < R := by linarith
  have hexp_lip := lipschitzWith_exp_comp_aux hLφ hφ_bdd hφ_lip
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) := hexp_lip.continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  have hbdd : ∀ x, |ψR x| ≤ Real.exp Mφ := fun x ↦ by
    dsimp only [ψR]; rw [abs_mul]
    calc |unitQuinticBump 0 R x| * |Real.exp (φ x)|
        ≤ 1 * Real.exp Mφ := mul_le_mul (abs_unitQuinticBump_le_one 0 R x)
          (hexp_bdd x) (abs_nonneg _) zero_le_one
      _ = Real.exp Mφ := one_mul _
  have hsupp : HasCompactSupport ψR := (hasCompactSupport_unitQuinticBump 0 hR_pos).mul_right
  have hmem2 : MemLp ψR 2 volume :=
    ((lipschitzWith_unitQuinticBump 0 hR_pos).continuous.mul
      hexp_cont).memLp_of_hasCompactSupport hsupp
  have hlip_ψ : ∀ x y,
      |ψR x - ψR y| ≤ ((16 / R + Lφ) * Real.exp Mφ) * ‖x - y‖ := fun x y ↦ by
    dsimp only [ψR]
    have hsplit : unitQuinticBump 0 R x * Real.exp (φ x) -
        unitQuinticBump 0 R y * Real.exp (φ y) =
        (unitQuinticBump 0 R x - unitQuinticBump 0 R y) * Real.exp (φ x) +
        unitQuinticBump 0 R y * (Real.exp (φ x) - Real.exp (φ y)) := by ring
    rw [hsplit]
    have hb_diff : |unitQuinticBump 0 R x - unitQuinticBump 0 R y| ≤ (16 / R) * ‖x - y‖ := by
      have h := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hR_pos y (x - y)).1
      rwa [show y + (x - y) = x by abel] at h
    have he_diff : |Real.exp (φ x) - Real.exp (φ y)| ≤ Lφ * Real.exp Mφ * ‖x - y‖ := by
      have h := hexp_lip.dist_le_mul x y
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hLφ (Real.exp_nonneg Mφ))]
        at h
      exact h
    calc |(unitQuinticBump 0 R x - unitQuinticBump 0 R y) * Real.exp (φ x) +
            unitQuinticBump 0 R y * (Real.exp (φ x) - Real.exp (φ y))|
        ≤ |(unitQuinticBump 0 R x - unitQuinticBump 0 R y) * Real.exp (φ x)| +
            |unitQuinticBump 0 R y * (Real.exp (φ x) - Real.exp (φ y))| := abs_add_le _ _
      _ = |unitQuinticBump 0 R x - unitQuinticBump 0 R y| * |Real.exp (φ x)| +
            |unitQuinticBump 0 R y| * |Real.exp (φ x) - Real.exp (φ y)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (16 / R * ‖x - y‖) * Real.exp Mφ + 1 * (Lφ * Real.exp Mφ * ‖x - y‖) :=
          add_le_add (mul_le_mul hb_diff (hexp_bdd x) (abs_nonneg _) (by positivity))
            (mul_le_mul (abs_unitQuinticBump_le_one 0 R y) he_diff (abs_nonneg _) zero_le_one)
      _ = ((16 / R + Lφ) * Real.exp Mφ) * ‖x - y‖ := by ring
  have hlipW : LipschitzWith ((16 / R + Lφ) * Real.exp Mφ).toNNReal ψR := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    exact hlip_ψ x y
  have hdom : ψR ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hsupp hlipW
  have hdiff : ∃ M₁ M₂' δ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂' ∧ 0 < δ ∧
      (∀ x h, ‖h‖ < δ → |ψR (x + h) - ψR x| ≤ M₁ * ‖h‖) ∧
      (∀ x h, ‖h‖ < δ →
        |ψR (x + h) + ψR (x - h) - 2 * ψR x| ≤ M₂' * ‖h‖ ^ 2) := by
    set δ : ℝ := min 1 (1 / (Lφ + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    set M₁ : ℝ := (16 / R + Lφ) * Real.exp Mφ
    set M₂' : ℝ := (1952 / R ^ 2 + Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂ +
        32 / R * Lφ) * Real.exp Mφ
    refine ⟨M₁, M₂', δ, by positivity, by positivity, hδ_pos, ?_, ?_⟩
    · intro x h _
      have h1 := hlip_ψ (x + h) x
      rwa [add_sub_cancel_left] at h1
    · intro x h hh
      dsimp only [ψR]
      set b := unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R
      set E : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (φ y)
      have hid : b (x + h) * E (x + h) + b (x - h) * E (x - h) - 2 * (b x * E x) =
          (b (x + h) + b (x - h) - 2 * b x) * E x +
          b x * (E (x + h) + E (x - h) - 2 * E x) +
          (b (x + h) - b x) * (E (x + h) - E x) +
          (b (x - h) - b x) * (E (x - h) - E x) := by ring
      rw [hid]
      have hLh_le1 : Lφ * ‖h‖ ≤ 1 := by
        have hh2 : ‖h‖ < 1 / (Lφ + 1) := hh.trans_le (min_le_right _ _)
        have hpos : 0 < Lφ + 1 := by linarith
        have hmul : (Lφ + 1) * ‖h‖ < 1 := by
          have := (lt_div_iff₀ hpos).mp hh2; linarith
        nlinarith [norm_nonneg h]
      have hb_diff := unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hR_pos x h
      have hb_neg : |b (x - h) - b x| ≤ 16 / R * ‖h‖ := by
        have h1 := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hR_pos x (-h)).1
        simpa only [← sub_eq_add_neg, norm_neg] using h1
      have hE_c2 : |E (x + h) + E (x - h) - 2 * E x| ≤
          (Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ * ‖h‖ ^ 2 := by
        have hfac : E (x + h) + E (x - h) - 2 * E x =
            Real.exp (φ x) *
              (Real.exp (φ (x + h) - φ x) + Real.exp (φ (x - h) - φ x) - 2) := by
          dsimp only [E]
          rw [mul_sub, mul_add, ← Real.exp_add, ← Real.exp_add, add_sub_cancel, add_sub_cancel]
          ring
        rw [hfac, abs_mul]
        have ha : |φ (x + h) - φ x| ≤ Lφ * ‖h‖ := hφ_lip x h
        have hb' : |φ (x - h) - φ x| ≤ Lφ * ‖h‖ := by
          have h1 := hφ_lip x (-h); simpa only [← sub_eq_add_neg, norm_neg] using h1
        have hab : |(φ (x + h) - φ x) + (φ (x - h) - φ x)| ≤ M₂ * ‖h‖ ^ 2 := by
          simpa only [show (φ (x + h) - φ x) + (φ (x - h) - φ x) =
            φ (x + h) + φ (x - h) - 2 * φ x by ring] using hφ_c2 x h
        have h2 := abs_exp_add_exp_sub_two_le hLh_le1 ha hb' hab
        calc |Real.exp (φ x)| * |Real.exp (φ (x + h) - φ x) + Real.exp (φ (x - h) - φ x) - 2|
            ≤ Real.exp Mφ *
                (Real.exp 3 * (Lφ * ‖h‖) ^ 2 + Real.exp 1 * (M₂ * ‖h‖ ^ 2)) :=
              mul_le_mul (hexp_bdd x) h2 (abs_nonneg _) (Real.exp_nonneg Mφ)
          _ = (Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ * ‖h‖ ^ 2 := by ring
      have hE_pos : |E (x + h) - E x| ≤ Lφ * Real.exp Mφ * ‖h‖ := by
        have h1 := hexp_lip.dist_le_mul (x + h) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
          Real.coe_toNNReal _ (mul_nonneg hLφ (Real.exp_nonneg Mφ))] at h1
        exact h1
      have hE_neg : |E (x - h) - E x| ≤ Lφ * Real.exp Mφ * ‖h‖ := by
        have h1 := hexp_lip.dist_le_mul (x - h) x
        rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          Real.coe_toNNReal _ (mul_nonneg hLφ (Real.exp_nonneg Mφ))] at h1
        exact h1
      have h1 : |(b (x + h) + b (x - h) - 2 * b x) * E x| ≤
          (1952 / R ^ 2 * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b (x + h) + b (x - h) - 2 * b x| * |E x|
            ≤ (1952 / R ^ 2 * ‖h‖ ^ 2) * Real.exp Mφ :=
              mul_le_mul hb_diff.2 (hexp_bdd x) (abs_nonneg _) (by positivity)
          _ = (1952 / R ^ 2 * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      have h2 : |b x * (E (x + h) + E (x - h) - 2 * E x)| ≤
          ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b x| * |E (x + h) + E (x - h) - 2 * E x|
            ≤ 1 * ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ * ‖h‖ ^ 2) :=
              mul_le_mul (abs_unitQuinticBump_le_one 0 R x) hE_c2 (abs_nonneg _) zero_le_one
          _ = ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      have h3 : |(b (x + h) - b x) * (E (x + h) - E x)| ≤
          (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b (x + h) - b x| * |E (x + h) - E x|
            ≤ (16 / R * ‖h‖) * (Lφ * Real.exp Mφ * ‖h‖) :=
              mul_le_mul hb_diff.1 hE_pos (abs_nonneg _) (by positivity)
          _ = (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      have h4 : |(b (x - h) - b x) * (E (x - h) - E x)| ≤
          (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b (x - h) - b x| * |E (x - h) - E x|
            ≤ (16 / R * ‖h‖) * (Lφ * Real.exp Mφ * ‖h‖) :=
              mul_le_mul hb_neg hE_neg (abs_nonneg _) (by positivity)
          _ = (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      have htri : |(b (x + h) + b (x - h) - 2 * b x) * E x +
            b x * (E (x + h) + E (x - h) - 2 * E x) +
            (b (x + h) - b x) * (E (x + h) - E x) +
            (b (x - h) - b x) * (E (x - h) - E x)| ≤
          |(b (x + h) + b (x - h) - 2 * b x) * E x| +
            |b x * (E (x + h) + E (x - h) - 2 * E x)| +
            |(b (x + h) - b x) * (E (x + h) - E x)| +
            |(b (x - h) - b x) * (E (x - h) - E x)| :=
        (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have hsum : (1952 / R ^ 2 * Real.exp Mφ) * ‖h‖ ^ 2 +
          ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ) * ‖h‖ ^ 2 +
          (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 +
          (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 = M₂' * ‖h‖ ^ 2 := by
        dsimp only [M₂']; ring
      linarith
  have hgen_le : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ ψR x ≤
      M_L1 * Real.exp (φ x) + C_bump / R := by
    intro x
    by_cases hx : ‖x‖ ≤ R / 2 - ρ
    · have hcoinc : truncatedNonlocalGenerator β α ψ κ ρ ψR x =
          truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x := by
        rw [truncatedNonlocalGenerator_def, truncatedNonlocalGenerator_def]
        have hx0 : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R x = 1 :=
          unitQuinticBump_eq_one_of_norm_le hR_pos
            (by simpa only [sub_zero] using (show ‖x‖ ≤ R / 2 by linarith))
        congr 1
        · congr 1
          refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hxp : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R (x + h) = 1 :=
            unitQuinticBump_eq_one_of_norm_le hR_pos (by
              rw [sub_zero]; exact (norm_add_le x h).trans (by linarith))
          have hxm : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R (x - h) = 1 :=
            unitQuinticBump_eq_one_of_norm_le hR_pos (by
              rw [sub_zero]; exact (norm_sub_le x h).trans (by linarith))
          dsimp only [ψR]; rw [hxp, hxm, hx0, one_mul, one_mul, one_mul]
        · refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hxp : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R (x + h) = 1 :=
            unitQuinticBump_eq_one_of_norm_le hR_pos (by
              rw [sub_zero]; exact (norm_add_le x h).trans (by linarith))
          dsimp only [ψR]; rw [hxp, hx0, one_mul, one_mul]
      rw [hcoinc]
      have h2 : 0 ≤ C_bump / R := div_nonneg hCbump_nn hR_pos.le
      linarith [hM_L1_bd x]
    · push Not at hx
      have hfar : K₀ + ρ < ‖x‖ := by linarith
      have hcoinc : truncatedNonlocalGenerator β α ψ κ ρ ψR x =
          truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 R) x := by
        rw [truncatedNonlocalGenerator_def, truncatedNonlocalGenerator_def]
        have hφx : φ x = 0 := hφ_supp x (by linarith)
        congr 1
        · congr 1
          refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hφp : φ (x + h) = 0 := hφ_supp (x + h) (by
            have htri := norm_add_le (x + h) (-h)
            rw [add_neg_cancel_right, norm_neg] at htri; linarith)
          have hφm : φ (x - h) = 0 := hφ_supp (x - h) (by
            have htri := norm_add_le (x - h) h
            rw [sub_add_cancel] at htri; linarith)
          dsimp only [ψR]; rw [hφp, hφm, hφx, Real.exp_zero, mul_one, mul_one, mul_one]
        · refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hφp : φ (x + h) = 0 := hφ_supp (x + h) (by
            have htri := norm_add_le (x + h) (-h)
            rw [add_neg_cancel_right, norm_neg] at htri; linarith)
          dsimp only [ψR]; rw [hφp, hφx, Real.exp_zero, mul_one, mul_one]
      rw [hcoinc]
      have hbd := (le_abs_self _).trans (hCbump x)
      have h1 : 0 ≤ M_L1 * Real.exp (φ x) := mul_nonneg hM_L1 (Real.exp_nonneg _)
      linarith
  exact ⟨hbdd, hsupp, ⟨_, hlipW⟩, hmem2, hdom, hdiff, hgen_le⟩

end CutoffHelpers

end ProbabilityTheory
