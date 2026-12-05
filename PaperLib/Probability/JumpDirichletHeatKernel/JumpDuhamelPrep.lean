module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelRealize
import PaperLib.Probability.JumpDirichletHeatKernel.BallSurvival
import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormIdentity
import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelConserv
import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator
import PaperLib.Probability.JumpDirichletHeatKernel.TruncatedSemigroup
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Ikeda–Watanabe Lower Bound for the Canonical Killed Jump Heat Kernel

Proves Clause 4 of `ProbabilityTheory.IsJumpHuntHeatKernel` for `(pCan hadm, pDCan hadm)`:
for open sets $U \subseteq D$ and measurable $V' \subseteq V \subseteq D$ disjoint from $U$,
`SatisfiesIkedaWatanabeLowerBound (pDCan hadm U) (pDCan hadm D) (stableLikeJumpKernel β α ψ κ)`
holds on `(U, V', V, volume)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section DuhamelIkedaWatanabe

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### 1. Disjoint-Support Generator Bump Estimate -/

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

lemma pCan_nonneg_prep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ pCan hadm t x y :=
  pDCan_nonneg hadm Set.univ t x y

lemma measurable_pCan_uncurry (hadm : IsAdmissibleJumpKernel β α ψ κ) (h : ℝ) :
    Measurable (Function.uncurry fun x y ↦ pCan hadm h x y) :=
  (measurable_pDCan hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).comp
    (measurable_const.prodMk measurable_id)

lemma measurable_pCan_right (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y ↦ pCan hadm h x y) :=
  (measurable_pDCan hadm (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma inner_pCan_eq_setIntegral (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (v fu : ↥(dirichletL2Submodule d Set.univ))
    (hv_ae : (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℝ)))
    (hfu_ae : (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g)
    {h : ℝ} (hh : 0 < h) :
    ⟪(dirichletSemigroup hadm isOpen_univ).op h v, fu⟫ =
      ∫ x in S, ∫ y, pCan hadm h x y * g y := by
  rw [(dirichletSemigroup hadm isOpen_univ).symm hh.le v fu]
  change ⟪v.1, ((dirichletSemigroup hadm isOpen_univ).op h fu).1⟫ = _
  rw [dirichletL2_inner_eq]
  have hrep := dirichletSemigroupRep_ae_eq hadm isOpen_univ hh fu
  have hae : (fun x ↦ (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (((dirichletSemigroup hadm isOpen_univ).op h fu).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume]
      S.indicator (fun x ↦ ∫ y, pCan hadm h x y * g y) := by
    filter_upwards [hv_ae, hrep] with x hxv hxr
    rw [hxv]
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS, one_mul]
      rw [← hxr, ← integral_pDCan_mul_eq_rep hadm isOpen_univ hh x fu, setIntegral_univ]
      apply integral_congr_ae
      filter_upwards [hfu_ae] with y hy
      rw [hy]; rfl
    · simp [hxS]
  rw [integral_congr_ae hae, integral_indicator hS]

private lemma inner_pCan_unitQuinticBump_le_of_disjoint
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ C_b ≥ 0, ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → Disjoint S (Metric.ball c r) →
      ∀ {h : ℝ}, 0 < h →
        ∫ x in S, ∫ y, pCan hadm h x y * unitQuinticBump c r y ≤ C_b * h * volume.real S := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₂, hC₂, Cρ, hCρ, Ctail, hCtail, hgen_loc⟩ :=
    nonlocalGenerator_integrable_and_bound hadm hκ
  set C_b : ℝ := (1 / 2 : ℝ) * L₃ * ((1952 / r ^ 2) * C₂ + 4 * Ctail) +
    ((16 / r) * L₄ * Cρ + 4 * L₃ * Ctail)
  have hCb_nn : 0 ≤ C_b := by
    have := hκ.L₃_pos.le; have := hκ.L₄_pos.le; positivity
  have hφ_lip := lipschitzWith_unitQuinticBump c hr
  have hφ_supp := hasCompactSupport_unitQuinticBump c hr
  have hφ_dom : unitQuinticBump c r ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hφ_supp hφ_lip
  have hgen_bd : ∀ x : EuclideanSpace ℝ (Fin d),
      |nonlocalGenerator β α ψ κ (unitQuinticBump c r) x| ≤ C_b := fun x ↦ by
    have hbd := (hgen_loc hφ_lip.continuous.measurable zero_le_one
      (by positivity : 0 ≤ 16 / r) (by positivity : 0 ≤ 1952 / r ^ 2)
      zero_lt_one le_rfl (x := x)
      (fun y ↦ abs_unitQuinticBump_le_one c r y)
      (fun h _ ↦ (unitQuinticBump_diff_bounds c hr x h).1)
      (fun h _ ↦ (unitQuinticBump_diff_bounds c hr x h).2)).2.2
    simpa [Real.one_rpow, mul_one, C_b] using hbd
  refine ⟨C_b, hCb_nn, fun {S} hS hS_lt hdisj {h} hh ↦ ?_⟩
  obtain ⟨zφ, hfu_ae⟩ : ∃ zφ : ↥(dirichletFormSpace hadm Set.univ),
      ((dirichletFormFst hadm Set.univ zφ :
        ↥(dirichletL2Submodule d Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        unitQuinticBump c r :=
    ⟨⟨toJumpEnergySpace hadm (hφ_lip.continuous.memLp_of_hasCompactSupport hφ_supp) hφ_dom,
      Submodule.le_topologicalClosure _ ⟨_, unitQuinticBump c r, hφ_supp, hφ_lip,
        subset_univ _, rfl⟩⟩,
      MemLp.coeFn_toLp (hφ_lip.continuous.memLp_of_hasCompactSupport hφ_supp)⟩
  let fu : ↥(dirichletL2Submodule d Set.univ) := dirichletFormFst hadm Set.univ zφ
  have hfu_dom : (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    (dirichletFormSpace_mem_nonlocalDomain hadm zφ).1
  have hv_mem : MemLp (S.indicator (fun _ ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hS_lt)
  obtain ⟨v, hv_ae⟩ : ∃ v : ↥(dirichletL2Submodule d Set.univ),
      (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℝ)) :=
    ⟨⟨hv_mem.toLp (S.indicator (fun _ ↦ (1 : ℝ))),
      by rw [mem_dirichletL2Submodule_iff]; exact ae_of_all _ fun x hx ↦ absurd (mem_univ x) hx⟩,
      MemLp.coeFn_toLp hv_mem⟩
  have hv_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hv_ae] with x hx
    rw [hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hv_int : Integrable (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    (integrable_indicator_iff hS |>.mpr (integrableOn_const hS_lt)).congr hv_ae.symm
  have hv_int_eq : ∫ x, (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = volume.real S := by
    rw [integral_congr_ae hv_ae, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have hinner_v_fu : ⟪v, fu⟫ = 0 := by
    change ⟪v.1, fu.1⟫ = 0
    rw [dirichletL2_inner_eq]
    have hae0 : (fun x ↦ (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hv_ae, hfu_ae] with x hxv hxf
      rw [hxv, hxf]
      by_cases hxS : x ∈ S
      · have hx_not : x ∉ Metric.ball c r := hdisj.notMem_of_mem_left hxS
        have hzero : unitQuinticBump c r x = 0 := by
          by_contra hne
          exact hx_not (tsupport_unitQuinticBump_subset_ball c hr (subset_tsupport _ hne))
        rw [Set.indicator_of_mem hxS, hzero, mul_zero]
      · simp [hxS]
    rw [integral_congr_ae hae0, integral_zero]
  have hbound_eps : ∀ {ε : ℝ}, 0 < ε →
      ⟪(dirichletSemigroup hadm isOpen_univ).op (h + ε) v, fu⟫ ≤
        ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ + C_b * h * volume.real S := by
    intro ε hε
    let F : ℝ → ℝ := fun s ↦ ⟪(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, fu⟫
    have hF_cont : ContinuousOn F (Icc 0 h) := by
      have hadd : Continuous (fun s : ℝ ↦ s + ε) := continuous_id.add continuous_const
      have horb : ContinuousOn (fun s : ℝ ↦
          (dirichletSemigroup hadm isOpen_univ).op (s + ε) v) (Icc 0 h) :=
        ((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit v).comp hadd.continuousOn
          fun s hs ↦ by change 0 ≤ s + ε; linarith [hs.1]
      exact horb.inner continuousOn_const
    have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) h, ∃ dF : ℝ,
        HasDerivAt F dF s ∧ dF ≤ C_b * volume.real S := by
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
            ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩, fu⟫ s := by
        simpa only [inner_zero_right, zero_add] using
          hd_op.inner ℝ (hasDerivAt_const s fu)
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
      have hw_int_le : ∫ x, |w_fn x| ≤ volume.real S := by
        have hae : (fun x ↦ |w_fn x|) =ᵐ[volume] w_fn := by
          filter_upwards [hw_nn] with x hx; exact abs_of_nonneg hx
        rw [integral_congr_ae hae]
        exact hL1.2.trans_eq hv_int_eq
      have hgreen := half_dirichletForm_eq_neg_integral_nonlocalGenerator hadm
        hφ_dom hw_dom hw_int (S := Set.univ) (fun _ hx ↦ absurd (mem_univ _) hx)
        zero_le_one (by positivity : 0 ≤ 16 / r) (by positivity : 0 ≤ 1952 / r ^ 2)
        hr (fun y ↦ abs_unitQuinticBump_le_one c r y)
        (fun x _ g _ ↦ (unitQuinticBump_diff_bounds c hr x g).1)
        (fun x _ g _ ↦ (unitQuinticBump_diff_bounds c hr x g).2)
      have hform_eq : ⟪dirichletGenerator hadm isOpen_univ
            ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩, fu⟫ =
          ∫ x, w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump c r) x := by
        rw [hgen_inner, ← hw_eq_zw,
          nonlocalDirichletForm_congr_right_ae hadm hw_dom hfu_dom hφ_dom hfu_ae,
          nonlocalEuclideanDirichletForm_symm, neg_mul, hgreen, neg_neg]
      have hint_prod : Integrable
          (fun x ↦ w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump c r) x) volume := by
        refine (hw_int.norm.const_mul C_b).mono' ?_ ?_
        · have hm1 := (Lp.stronglyMeasurable
            ((dirichletSemigroup hadm isOpen_univ).op (s + ε) v).1).measurable
          have hm2 := measurable_nonlocalGenerator hadm hφ_lip.continuous.measurable
          exact (hm1.mul hm2).aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul, mul_comm |w_fn x|, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hgen_bd x) (abs_nonneg _)
      have hderiv_bd : ⟪dirichletGenerator hadm isOpen_univ
            ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩, fu⟫ ≤
          C_b * volume.real S := by
        rw [hform_eq]
        calc ∫ x, w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump c r) x
            ≤ ∫ x, |w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump c r) x| :=
              integral_mono hint_prod hint_prod.abs fun x ↦ le_abs_self _
          _ ≤ ∫ x, C_b * |w_fn x| := by
              refine integral_mono hint_prod.abs (hw_int.abs.const_mul C_b) fun x ↦ ?_
              rw [abs_mul, mul_comm |w_fn x|]
              exact mul_le_mul_of_nonneg_right (hgen_bd x) (abs_nonneg _)
          _ = C_b * ∫ x, |w_fn x| := integral_const_mul _ _
          _ ≤ C_b * volume.real S := mul_le_mul_of_nonneg_left hw_int_le hCb_nn
      exact ⟨_, hderiv_F, hderiv_bd⟩
    choose dF hdF_at hdF_bd using fun s (hs : s ∈ Ioo 0 h) ↦ hF_deriv s hs
    let dF' : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioo 0 h then dF s hs else 0
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F dF' hh hF_cont
      (fun s hs ↦ by simp only [dF', hs, ↓reduceDIte]; exact hdF_at s hs)
    have hdFξ : dF' ξ = dF ξ hξ := by simp only [dF', hξ, ↓reduceDIte]
    rw [hdFξ] at hslope
    have hF_diff : F h - F 0 = dF ξ hξ * h := by
      rw [hslope, sub_zero, div_mul_cancel₀ _ hh.ne']
    have hF0 : F 0 = ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ := by
      dsimp only [F]; rw [zero_add]
    have hmul : dF ξ hξ * h ≤ (C_b * volume.real S) * h :=
      mul_le_mul_of_nonneg_right (hdF_bd ξ hξ) hh.le
    calc F h = F 0 + dF ξ hξ * h := by rw [← hF_diff]; ring
      _ ≤ ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ + C_b * h * volume.real S := by
          rw [← hF0]; calc F 0 + dF ξ hξ * h ≤ F 0 + (C_b * volume.real S) * h :=
              add_le_add_right hmul _
            _ = F 0 + C_b * h * volume.real S := by ring
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ⟪(dirichletSemigroup hadm isOpen_univ).op (h + ε) v, fu⟫)
      (nhdsWithin 0 (Ioi 0))
      (nhds ⟪(dirichletSemigroup hadm isOpen_univ).op h v, fu⟫) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (dirichletSemigroup hadm isOpen_univ).op (h + ε) v)
        (nhdsWithin 0 (Ioi 0)) (nhds ((dirichletSemigroup hadm isOpen_univ).op h v)) := by
      have ho := (((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit
        v).continuousWithinAt (mem_Ici.mpr hh.le)).tendsto
      have hadd : Tendsto (fun ε : ℝ ↦ h + ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin h (Ici 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : Continuous (fun ε : ℝ ↦ h + ε) := continuous_const.add continuous_id
          simpa only [add_zero] using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          change 0 ≤ h + ε; linarith [hh.le, hε.out]
      exact ho.comp hadd
    exact h1.inner tendsto_const_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
        ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ + C_b * h * volume.real S)
      (nhdsWithin 0 (Ioi 0)) (nhds (⟪v, fu⟫ + C_b * h * volume.real S)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (dirichletSemigroup hadm isOpen_univ).op ε v)
        (nhdsWithin 0 (Ioi 0)) (nhds v) := by
      have ho := (((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit
        v).continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto
      rw [(dirichletSemigroup hadm isOpen_univ).op_zero_apply] at ho
      exact ho.mono_left (nhdsWithin_mono 0 fun _ h ↦ h.le)
    exact (h1.inner tendsto_const_nhds).add tendsto_const_nhds
  have hinner_le : ⟪(dirichletSemigroup hadm isOpen_univ).op h v, fu⟫ ≤
      C_b * h * volume.real S := by
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound_eps hε)
    have hrhs : ⟪v, fu⟫ + C_b * h * volume.real S = C_b * h * volume.real S := by
      rw [hinner_v_fu, zero_add]
    exact hle.trans_eq hrhs
  have hinner_eq : ⟪(dirichletSemigroup hadm isOpen_univ).op h v, fu⟫ =
      ∫ x in S, ∫ y, pCan hadm h x y * unitQuinticBump c r y :=
    inner_pCan_eq_setIntegral hadm hS v fu hv_ae hfu_ae hh
  exact hinner_eq ▸ hinner_le

private lemma integrable_sum_of_mem {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_of_mem {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

lemma exists_compact_nbhd_bump_bound
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_K ≥ 0, ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O → (∀ x ∈ S, δ ≤ Metric.infDist x K) →
      O ⊆ {y | Metric.infDist y K < δ / 4} →
      ∀ {h : ℝ}, 0 < h →
        ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K * h * volume.real S := by
  by_cases hKne : K.Nonempty
  · have hcov : K ⊆ ⋃ c ∈ K, Metric.ball c (δ / 4) := fun z hz ↦
      Set.mem_biUnion hz (Metric.mem_ball_self (by positivity))
    obtain ⟨t_set, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image
      (fun c _ ↦ Metric.isOpen_ball) hcov
    let t : Finset (EuclideanSpace ℝ (Fin d)) := htfin.toFinset
    have hcb : ∀ c : EuclideanSpace ℝ (Fin d), ∃ C_b ≥ 0,
        ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
          MeasurableSet S → volume S ≠ ⊤ → Disjoint S (Metric.ball c δ) →
          ∀ {h : ℝ}, 0 < h →
            ∫ x in S, ∫ y, pCan hadm h x y * unitQuinticBump c δ y ≤ C_b * h * volume.real S :=
      fun c ↦ inner_pCan_unitQuinticBump_le_of_disjoint hadm c hδ
    choose C_f hC_f_nn hC_f using hcb
    refine ⟨∑ c ∈ t, C_f c, Finset.sum_nonneg fun c _ ↦ hC_f_nn c,
      fun {S O} hS hS_lt hO_meas hdist hO {h} hh ↦ ?_⟩
    have hdisj_c : ∀ c ∈ t, Disjoint S (Metric.ball c δ) := fun c hc ↦ by
      rw [Set.disjoint_left]
      intro x hxS hxB
      have hcK : c ∈ K := htK (htfin.mem_toFinset.mp hc)
      have hlt : Metric.infDist x K < δ :=
        lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hcK) (Metric.mem_ball.mp hxB)
      exact absurd hlt (not_lt.mpr (hdist x hxS))
    let F : EuclideanSpace ℝ (Fin d) → ℝ := ∑ c ∈ t, unitQuinticBump c δ
    have hF_ge : ∀ y ∈ O, (1 : ℝ) ≤ F y := fun y hyO ↦ by
      have hy_lt : Metric.infDist y K < δ / 4 := hO hyO
      obtain ⟨z, hzK, hz_dist⟩ := hK.exists_infDist_eq_dist hKne y
      have hz_lt : dist y z < δ / 4 := by rw [← hz_dist]; exact hy_lt
      have hz_cov := htcov hzK
      simp only [Set.mem_iUnion, exists_prop] at hz_cov
      obtain ⟨c, hc_mem, hzc⟩ := hz_cov
      have hc_t : c ∈ t := htfin.mem_toFinset.mpr hc_mem
      have hyc : ‖y - c‖ ≤ δ / 2 := by
        rw [← dist_eq_norm]
        exact (dist_triangle y z c).trans (by linarith [Metric.mem_ball.mp hzc])
      have hone := unitQuinticBump_eq_one_of_norm_le hδ hyc
      dsimp only [F]
      rw [Finset.sum_apply, ← hone]
      exact Finset.single_le_sum (fun b _ ↦ unitQuinticBump_nonneg b δ y) hc_t
    have hF_nn : ∀ y, 0 ≤ F y := fun y ↦ by
      dsimp only [F]; rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun b _ ↦ unitQuinticBump_nonneg b δ y
    have hp_int : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun y ↦ pCan hadm h x y) volume :=
      fun x ↦ by
        rw [← integrableOn_univ]
        exact (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh x).1
    have hterm_int : ∀ x : EuclideanSpace ℝ (Fin d), ∀ c ∈ t,
        Integrable (fun y ↦ pCan hadm h x y * unitQuinticBump c δ y) volume := fun x c _ ↦ by
      have hm_y : Measurable (fun y ↦ pCan hadm h x y) := measurable_pCan_right hadm h x
      refine (hp_int x).mono' (hm_y.mul
        (lipschitzWith_unitQuinticBump c hδ).continuous.measurable).aestronglyMeasurable ?_
      filter_upwards with y
      have hpnn : 0 ≤ pCan hadm h x y := pCan_nonneg_prep hadm h x y
      have hmul_nn : 0 ≤ pCan hadm h x y * unitQuinticBump c δ y :=
        mul_nonneg hpnn (unitQuinticBump_nonneg c δ y)
      rw [Real.norm_of_nonneg hmul_nn]
      exact mul_le_of_le_one_right hpnn (unitQuinticBump_le_one c δ y)
    have hpt_x : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ y in O, pCan hadm h x y ≤ ∑ c ∈ t, ∫ y, pCan hadm h x y * unitQuinticBump c δ y := by
      intro x
      have heq_sum : (fun y ↦ pCan hadm h x y * F y) =
          fun y ↦ ∑ c ∈ t, pCan hadm h x y * unitQuinticBump c δ y := by
        ext y; dsimp only [F]; rw [Finset.sum_apply, Finset.mul_sum]
      have hsum_int : Integrable (fun y ↦ pCan hadm h x y * F y) volume := by
        rw [heq_sum]; exact integrable_sum_of_mem t (hterm_int x)
      calc ∫ y in O, pCan hadm h x y
          ≤ ∫ y in O, pCan hadm h x y * F y := by
            refine setIntegral_mono_on (hp_int x).integrableOn hsum_int.integrableOn hO_meas
              fun y hyO ↦ le_mul_of_one_le_right (pDCan_nonneg hadm Set.univ h x y) (hF_ge y hyO)
        _ ≤ ∫ y, pCan hadm h x y * F y :=
            setIntegral_le_integral hsum_int (ae_of_all _ fun y ↦
              mul_nonneg (pDCan_nonneg hadm Set.univ h x y) (hF_nn y))
        _ = ∑ c ∈ t, ∫ y, pCan hadm h x y * unitQuinticBump c δ y := by
            rw [heq_sum]; exact integral_sum_of_mem t (hterm_int x)
    have hp_univ_le : ∀ x : EuclideanSpace ℝ (Fin d), ∫ y, pCan hadm h x y ≤ 1 := fun x ↦ by
      have hs := (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh x).2
      simpa [survivalProb_apply, pCan_def, setIntegral_univ] using hs
    have h1_int : IntegrableOn (fun x ↦ ∫ y in O, pCan hadm h x y) S volume := by
      refine (integrableOn_const hS_lt (C := 1)).mono' ?_ ?_
      · have hs1 := (measurable_pCan_uncurry hadm h).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict O)
        exact hs1.measurable.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hS] with x _
        have hnn : 0 ≤ ∫ y in O, pCan hadm h x y :=
          setIntegral_nonneg hO_meas (fun _ _ ↦ pDCan_nonneg hadm Set.univ h x _)
        rw [Real.norm_of_nonneg hnn]
        calc ∫ y in O, pCan hadm h x y
            ≤ ∫ y, pCan hadm h x y :=
              setIntegral_le_integral (hp_int x) (ae_of_all _ fun _ ↦ pDCan_nonneg hadm _ h x _)
          _ ≤ 1 := hp_univ_le x
    have hterm_outer_int : ∀ c ∈ t,
        IntegrableOn (fun x ↦ ∫ y, pCan hadm h x y * unitQuinticBump c δ y) S volume :=
      fun c _ ↦ by
        refine (integrableOn_const hS_lt (C := 1)).mono' ?_ ?_
        · have hpm : Measurable (Function.uncurry fun x y ↦
              pCan hadm h x y * unitQuinticBump c δ y) := by
            have hb0 := (lipschitzWith_unitQuinticBump c hδ).continuous.measurable
            exact (measurable_pCan_uncurry hadm h).mul (hb0.comp measurable_snd)
          exact hpm.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hS] with x _
          have hnn : 0 ≤ ∫ y, pCan hadm h x y * unitQuinticBump c δ y :=
            integral_nonneg fun y ↦
              mul_nonneg (pDCan_nonneg hadm _ h x y) (unitQuinticBump_nonneg c δ y)
          rw [Real.norm_of_nonneg hnn]
          calc ∫ y, pCan hadm h x y * unitQuinticBump c δ y
              ≤ ∫ y, pCan hadm h x y :=
                integral_mono (hterm_int x c ‹_›) (hp_int x) fun y ↦
                  mul_le_of_le_one_right (pDCan_nonneg hadm _ h x y) (unitQuinticBump_le_one c δ y)
            _ ≤ 1 := hp_univ_le x
    have hsum_outer_int :
        IntegrableOn (fun x ↦ ∑ c ∈ t, ∫ y, pCan hadm h x y * unitQuinticBump c δ y) S volume :=
      integrable_sum_of_mem t hterm_outer_int
    calc ∫ x in S, ∫ y in O, pCan hadm h x y
        ≤ ∫ x in S, ∑ c ∈ t, ∫ y, pCan hadm h x y * unitQuinticBump c δ y :=
          setIntegral_mono_on h1_int hsum_outer_int hS fun x _ ↦ hpt_x x
      _ = ∑ c ∈ t, ∫ x in S, ∫ y, pCan hadm h x y * unitQuinticBump c δ y :=
          integral_sum_of_mem t hterm_outer_int
      _ ≤ ∑ c ∈ t, C_f c * h * volume.real S :=
          Finset.sum_le_sum fun c hc ↦ hC_f c hS hS_lt (hdisj_c c hc) hh
      _ = (∑ c ∈ t, C_f c) * h * volume.real S := by
          simp only [Finset.sum_mul]
  · refine ⟨0, le_rfl, fun {S O} _ _ _ hdist _ {h} _ ↦ ?_⟩
    have hKne' : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    have hS_empty : S = ∅ := Set.eq_empty_of_forall_notMem fun x hxS ↦ by
      have h1 := hdist x hxS
      rw [hKne', Metric.infDist_empty] at h1
      linarith
    simp [hS_empty]

/-! ### 2. Elementary Compact Lipschitz Approximation -/

lemma exists_lipschitz_compact_approx
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u K)
    {M_u : ℝ} (hu_nn : ∀ z ∈ K, 0 ≤ u z) (hu_le : ∀ z ∈ K, u z ≤ M_u)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ (K_φ : ℝ≥0) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport φ ∧ LipschitzWith K_φ φ ∧
      tsupport φ ⊆ {y | Metric.infDist y K ≤ r} ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ M_u) ∧
      (∀ z ∈ K, u z ≤ φ z ∧ φ z ≤ u z + 2 * ε) := by
  have hM_nn : 0 ≤ M_u :=
    let ⟨z₀, hz₀⟩ := hKne
    (hu_nn z₀ hz₀).trans (hu_le z₀ hz₀)
  have hu_unif : UniformContinuousOn u K := hK.uniformContinuousOn_of_continuous hu_cont
  rw [Metric.uniformContinuousOn_iff] at hu_unif
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := hu_unif ε hε
  have hcov : K ⊆ ⋃ c ∈ K, Metric.ball c (δ / 2) := fun z hz ↦
    Set.mem_biUnion hz (Metric.mem_ball_self (half_pos hδ_pos))
  obtain ⟨t_set, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image
    (fun c _ ↦ Metric.isOpen_ball) hcov
  let t : Finset (EuclideanSpace ℝ (Fin d)) := htfin.toFinset
  have ht_ne : t.Nonempty := by
    let ⟨z₀, hz₀⟩ := hKne
    have hz_cov := htcov hz₀
    simp only [Set.mem_iUnion, exists_prop] at hz_cov
    exact let ⟨c, hc, _⟩ := hz_cov; ⟨c, htfin.mem_toFinset.mpr hc⟩
  let L : ℝ := 4 * M_u / δ
  have hL_nn : 0 ≤ L := by positivity
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun c y ↦ (u c + ε) + L * max (dist y c - δ / 2) 0
  have hg_lip : ∀ c : EuclideanSpace ℝ (Fin d), LipschitzWith L.toNNReal (g c) := fun c ↦ by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.coe_toNNReal L hL_nn, Real.dist_eq]
    dsimp only [g]
    have heq : (u c + ε + L * max (dist x c - δ / 2) 0) -
        (u c + ε + L * max (dist y c - δ / 2) 0) =
        L * (max (dist x c - δ / 2) 0 - max (dist y c - δ / 2) 0) := by ring
    rw [heq, abs_mul, abs_of_nonneg hL_nn]
    refine mul_le_mul_of_nonneg_left ?_ hL_nn
    calc |max (dist x c - δ / 2) 0 - max (dist y c - δ / 2) 0|
        ≤ |(dist x c - δ / 2) - (dist y c - δ / 2)| := by
          let u₁ : ℝ := dist x c - δ / 2
          let u₂ : ℝ := dist y c - δ / 2
          have h1 : u₁ - u₂ ≤ |u₁ - u₂| := le_abs_self (u₁ - u₂)
          have h2 : -(u₁ - u₂) ≤ |u₁ - u₂| := neg_le_abs (u₁ - u₂)
          rw [abs_sub_le_iff]
          constructor <;> cases le_total u₁ 0 <;> cases le_total u₂ 0 <;>
            simp_all [u₁, u₂] <;> linarith
      _ = |dist x c - dist y c| := by ring_nf
      _ ≤ dist x y := abs_dist_sub_le x y c
  let g_inf : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ t.inf' ht_ne (fun c ↦ g c y)
  have hg_inf_lip : LipschitzWith L.toNNReal g_inf := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor
    · obtain ⟨c, hc, hcx⟩ := t.exists_mem_eq_inf' ht_ne (fun c ↦ g c y)
      have hmin : g_inf x ≤ g c x := Finset.inf'_le (fun b ↦ g b x) hc
      have hl := (lipschitzWith_iff_dist_le_mul.mp (hg_lip c)) x y
      rw [Real.dist_eq, abs_sub_le_iff] at hl
      dsimp only [g_inf]; rw [hcx]; linarith [hl.1]
    · obtain ⟨c, hc, hcx⟩ := t.exists_mem_eq_inf' ht_ne (fun c ↦ g c x)
      have hmin : g_inf y ≤ g c y := Finset.inf'_le (fun b ↦ g b y) hc
      have hl := (lipschitzWith_iff_dist_le_mul.mp (hg_lip c)) x y
      rw [Real.dist_eq, abs_sub_le_iff] at hl
      dsimp only [g_inf]; rw [hcx]; linarith [hl.2]
  let g_clamp : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ min (g_inf y) M_u
  have hgc_lip : LipschitzWith L.toNNReal g_clamp := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have h1 : |min (g_inf x) M_u - min (g_inf y) M_u| ≤ |g_inf x - g_inf y| := by
      have ha := le_abs_self (g_inf x - g_inf y)
      have hb := neg_le_abs (g_inf x - g_inf y)
      rw [abs_sub_le_iff]
      constructor <;> cases le_total (g_inf x) M_u <;> cases le_total (g_inf y) M_u <;>
        simp_all <;> linarith
    have hl := lipschitzWith_iff_dist_le_mul.mp hg_inf_lip x y
    rw [Real.dist_eq] at ⊢ hl
    exact h1.trans hl
  have hgc_bounds : ∀ y, 0 ≤ g_clamp y ∧ g_clamp y ≤ M_u := fun y ↦ by
    refine ⟨le_min ?_ hM_nn, min_le_right _ _⟩
    dsimp only [g_inf]
    rw [Finset.le_inf'_iff]
    intro c hc
    have huc := hu_nn c (htK (htfin.mem_toFinset.mp hc))
    have : 0 ≤ L * max (dist y c - δ / 2) 0 := mul_nonneg hL_nn (le_max_right _ _)
    dsimp only [g]; linarith
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max 0 (1 - r⁻¹ * Metric.infDist y K)
  have hχ_lip : LipschitzWith r⁻¹.toNNReal χ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.coe_toNNReal r⁻¹ (inv_nonneg.mpr hr.le)]
    have hinf_abs : |Metric.infDist x K - Metric.infDist y K| ≤ dist x y := by
      rw [abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add'.mpr (Metric.infDist_le_infDist_add_dist),
        sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩
    calc dist (χ x) (χ y)
        ≤ dist (1 - r⁻¹ * Metric.infDist x K) (1 - r⁻¹ * Metric.infDist y K) := by
          let a : ℝ := 1 - r⁻¹ * Metric.infDist x K
          let b : ℝ := 1 - r⁻¹ * Metric.infDist y K
          have h1 : a - b ≤ |a - b| := le_abs_self (a - b)
          have h2 : -(a - b) ≤ |a - b| := neg_le_abs (a - b)
          rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
          constructor <;> cases le_total 0 a <;> cases le_total 0 b <;>
            simp_all [χ, a, b] <;> linarith
      _ = r⁻¹ * |Metric.infDist x K - Metric.infDist y K| := by
          rw [Real.dist_eq, show (1 - r⁻¹ * Metric.infDist x K) - (1 - r⁻¹ * Metric.infDist y K) =
              -(r⁻¹ * (Metric.infDist x K - Metric.infDist y K)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      _ ≤ r⁻¹ * dist x y := mul_le_mul_of_nonneg_left hinf_abs (inv_nonneg.mpr hr.le)
  have hχ_bounds : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y ↦ by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have : 0 ≤ r⁻¹ * Metric.infDist y K := mul_nonneg (inv_nonneg.mpr hr.le) Metric.infDist_nonneg
    linarith
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g_clamp y * χ y
  have hφ_lip : LipschitzWith (L.toNNReal * 1 + M_u.toNNReal * r⁻¹.toNNReal) φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one, mul_one,
      Real.coe_toNNReal L hL_nn, Real.coe_toNNReal M_u hM_nn,
      Real.coe_toNNReal r⁻¹ (inv_nonneg.mpr hr.le), Real.dist_eq]
    have heq : g_clamp x * χ x - g_clamp y * χ y =
        (g_clamp x - g_clamp y) * χ x + g_clamp y * (χ x - χ y) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ_bounds x).1, abs_of_nonneg (hgc_bounds y).1]
    have hl1 := (lipschitzWith_iff_dist_le_mul.mp hgc_lip x y)
    have hl2 := (lipschitzWith_iff_dist_le_mul.mp hχ_lip x y)
    rw [Real.dist_eq, Real.coe_toNNReal L hL_nn] at hl1
    rw [Real.dist_eq, Real.coe_toNNReal r⁻¹ (inv_nonneg.mpr hr.le)] at hl2
    calc |g_clamp x - g_clamp y| * χ x + g_clamp y * |χ x - χ y|
        ≤ (L * dist x y) * 1 + M_u * (r⁻¹ * dist x y) :=
          add_le_add (mul_le_mul hl1 (hχ_bounds x).2 (hχ_bounds x).1 (mul_nonneg hL_nn dist_nonneg))
            (mul_le_mul (hgc_bounds y).2 hl2 (abs_nonneg _) hM_nn)
      _ = (L + M_u * r⁻¹) * dist x y := by ring
  have hsupp_sub : Function.support φ ⊆ {y | Metric.infDist y K ≤ r} := by
    intro y hy
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have hχ0 : χ y = 0 := by
      dsimp only [χ]
      rw [max_eq_left]
      have h1 : 1 < r⁻¹ * Metric.infDist y K := by
        rw [inv_mul_eq_div, one_lt_div hr]; exact hlt
      linarith
    exact hy (by dsimp only [φ]; rw [hχ0, mul_zero])
  have hclosed_nbhd : IsClosed {y | Metric.infDist y K ≤ r} :=
    isClosed_le (Metric.continuous_infDist_pt K) continuous_const
  have hbdd_nbhd : Bornology.IsBounded {y | Metric.infDist y K ≤ r} := by
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := r + R₀)).subset fun y hy ↦ ?_
    obtain ⟨z, hzK, hz_eq⟩ := hK.exists_infDist_eq_dist hKne y
    rw [Metric.mem_closedBall]
    calc dist y 0 ≤ dist y z + dist z 0 := dist_triangle y z 0
      _ = Metric.infDist y K + dist z 0 := by rw [hz_eq]
      _ ≤ r + R₀ := add_le_add hy (Metric.mem_closedBall.mp (hR₀ hzK))
  have hcomp_nbhd : IsCompact {y | Metric.infDist y K ≤ r} :=
    Metric.isCompact_of_isClosed_isBounded hclosed_nbhd hbdd_nbhd
  refine ⟨_, φ, HasCompactSupport.of_support_subset_isCompact hcomp_nbhd hsupp_sub, hφ_lip,
    closure_minimal hsupp_sub hclosed_nbhd, fun y ↦ ?_, fun z hz ↦ ?_⟩
  · refine ⟨mul_nonneg (hgc_bounds y).1 (hχ_bounds y).1, ?_⟩
    exact (mul_le_of_le_one_right (hgc_bounds y).1 (hχ_bounds y).2).trans (hgc_bounds y).2
  · have hχz : χ z = 1 := by
      dsimp only [χ]
      rw [Metric.infDist_zero_of_mem hz, mul_zero, sub_zero]
      exact max_eq_right zero_le_one
    have hφz : φ z = g_clamp z := by dsimp only [φ]; rw [hχz, mul_one]
    rw [hφz]
    constructor
    · refine le_min ?_ (hu_le z hz)
      dsimp only [g_inf]
      rw [Finset.le_inf'_iff]
      intro c hc
      have hcK : c ∈ K := htK (htfin.mem_toFinset.mp hc)
      by_cases hdc : dist z c < δ
      · have hdiff := hδ_unif z hz c hcK hdc
        rw [Real.dist_eq, abs_lt] at hdiff
        have hnn : 0 ≤ L * max (dist z c - δ / 2) 0 := mul_nonneg hL_nn (le_max_right _ _)
        dsimp only [g]; linarith
      · rw [not_lt] at hdc
        have hmax : δ / 2 ≤ max (dist z c - δ / 2) 0 := le_max_of_le_left (by linarith)
        have hL_ge : 2 * M_u ≤ L * max (dist z c - δ / 2) 0 := by
          calc 2 * M_u = L * (δ / 2) := by
                dsimp only [L]; field_simp [hδ_pos.ne']; ring
            _ ≤ L * max (dist z c - δ / 2) 0 := mul_le_mul_of_nonneg_left hmax hL_nn
        have huc := hu_nn c hcK
        have huz := hu_le z hz
        dsimp only [g]; linarith
    · refine (min_le_left _ _).trans ?_
      have hz_cov := htcov hz
      simp only [Set.mem_iUnion, exists_prop] at hz_cov
      obtain ⟨c, hc, hzc⟩ := hz_cov
      have hc_t : c ∈ t := htfin.mem_toFinset.mpr hc
      refine (Finset.inf'_le (fun b ↦ g b z) hc_t).trans ?_
      have hzc_lt : dist z c < δ / 2 := Metric.mem_ball.mp hzc
      have hmax0 : max (dist z c - δ / 2) 0 = 0 := max_eq_right (by linarith)
      have hdiff := hδ_unif z hz c (htK hc) (hzc_lt.trans (half_lt_self hδ_pos))
      rw [Real.dist_eq, abs_lt] at hdiff
      dsimp only [g]; rw [hmax0, mul_zero, add_zero]; linarith

/-! ### 3. Short-Time Disjoint-Support Limit for Lipschitz Functions -/

/-- Natural inclusion `L²(U) → L²(D)` for `U ⊆ D` extending by zero outside `U`. -/
noncomputable def embedL2Submodule
    {U D : Set (EuclideanSpace ℝ (Fin d))} (hUD : U ⊆ D)
    (u : ↥(dirichletL2Submodule d U)) : ↥(dirichletL2Submodule d D) :=
  ⟨u.1, by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [(mem_dirichletL2Submodule_iff d U).mp u.2] with x hx hxD
    exact hx fun hxU ↦ hxD (hUD hxU)⟩

lemma exists_bounded_jumpKernel_of_compact_disjoint
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) :
    ∃ δ₀ > 0, ∃ M_J ≥ 0,
      (∀ z ∈ K₁, ∀ w ∈ K₂, δ₀ ≤ dist z w) ∧
      (∀ z ∈ K₁, ∀ w ∈ K₂, stableLikeJumpKernel β α ψ κ z w ≤ M_J) := by
  obtain ⟨L₃, _, _, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  by_cases h1 : K₁.Nonempty
  · by_cases h2 : K₂.Nonempty
    · obtain ⟨⟨z₀, w₀⟩, hz₀w₀, hmin⟩ :=
        (hK₁.prod hK₂).exists_isMinOn (h1.prod h2)
          (continuous_fst.dist continuous_snd).continuousOn
      have hmin' : ∀ z ∈ K₁, ∀ w ∈ K₂, dist z₀ w₀ ≤ dist z w := fun z hz w hw ↦
        (isMinOn_iff.mp hmin) (z, w) (Set.mk_mem_prod hz hw)
      have hne : z₀ ≠ w₀ := fun heq ↦ hdisj.notMem_of_mem_left hz₀w₀.1 (heq ▸ hz₀w₀.2)
      have hδ₀ : 0 < dist z₀ w₀ := dist_pos.mpr hne
      let M_J : ℝ := L₃ * dist z₀ w₀ ^ (-(d : ℝ) - α)
      refine ⟨dist z₀ w₀, hδ₀, M_J, mul_nonneg hκ.L₃_pos.le (by positivity), hmin',
        fun z hz w hw ↦ ?_⟩
      have hdzw : dist z₀ w₀ ≤ ‖z - w‖ := by
        simpa [dist_eq_norm] using hmin' z hz w hw
      have hpos : 0 < ‖z - w‖ := hδ₀.trans_le hdzw
      have hprof : stableLikeRadialProfile β d α ψ ‖z - w‖ ≤
          dist z₀ w₀ ^ (-(d : ℝ) - α) := by
        refine (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile hpos).trans ?_
        exact Real.rpow_le_rpow_of_nonpos hδ₀ hdzw
          (by linarith [hadm.alpha_pos, Nat.cast_nonneg (α := ℝ) d])
      rw [stableLikeJumpKernel_apply]
      exact mul_le_mul (hκ.le_upper z w) hprof
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _) hκ.L₃_pos.le
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      exact ⟨1, zero_lt_one, 0, le_rfl, fun _ _ _ hw ↦ (h2 ▸ hw).elim,
        fun _ _ _ hw ↦ (h2 ▸ hw).elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    exact ⟨1, zero_lt_one, 0, le_rfl, fun _ hz ↦ (h1 ▸ hz).elim,
      fun _ hz ↦ (h1 ▸ hz).elim⟩

lemma tendsto_volume_thickening_sdiff
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty) :
    Tendsto (fun r : ℝ ↦ volume.real ({y | Metric.infDist y K ≤ r} \ K))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {y | Metric.infDist y K ≤ (1 : ℝ) / ((n : ℝ) + 1)} \ K
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (isClosed_le (Metric.continuous_infDist_pt K) continuous_const).measurableSet.diff
      hK.isClosed.measurableSet
  have hS_anti : Antitone S := fun m n hmn y hy ↦ by
    have hy1 : Metric.infDist y K ≤ (1 : ℝ) / ((n : ℝ) + 1) := hy.1
    refine ⟨le_trans hy1 ?_, hy.2⟩
    exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hS0_lt : volume (S 0) ≠ ⊤ := by
    have hclosed : IsClosed {y | Metric.infDist y K ≤ (1 : ℝ)} :=
      isClosed_le (Metric.continuous_infDist_pt K) continuous_const
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
    have hbdd : Bornology.IsBounded {y | Metric.infDist y K ≤ (1 : ℝ)} := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
        (r := 1 + R₀)).subset fun y hy ↦ ?_
      obtain ⟨z, hzK, hz_eq⟩ := hK.exists_infDist_eq_dist hKne y
      rw [Metric.mem_closedBall]
      calc dist y 0 ≤ dist y z + dist z 0 := dist_triangle y z 0
        _ = Metric.infDist y K + dist z 0 := by rw [hz_eq]
        _ ≤ 1 + R₀ := add_le_add hy (Metric.mem_closedBall.mp (hR₀ hzK))
    have hcomp : IsCompact {y | Metric.infDist y K ≤ (1 : ℝ)} :=
      Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    exact ((measure_mono Set.sdiff_subset).trans_lt (by simpa using hcomp.measure_lt_top)).ne
  have hinter : ⋂ n, S n = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hyK : y ∈ K
    · exact ⟨0, fun h ↦ h.2 hyK⟩
    · have hpos : 0 < Metric.infDist y K := by
        by_contra hle
        rw [not_lt] at hle
        have hz : Metric.infDist y K = 0 := le_antisymm hle Metric.infDist_nonneg
        exact hyK ((hK.isClosed.mem_iff_infDist_zero hKne).mpr hz)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, fun h ↦ ?_⟩
      have h1 : Metric.infDist y K ≤ (1 : ℝ) / ((n : ℝ) + 1) := h.1
      linarith
  have hlim_n : Tendsto (fun n : ℕ ↦ volume.real (S n)) atTop (nhds 0) := by
    have hm := tendsto_measure_iInter_atTop (fun n ↦ (hS_meas n).nullMeasurableSet)
      hS_anti ⟨0, hS0_lt⟩
    rw [hinter, measure_empty] at hm
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_n ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  have hsub : {y | Metric.infDist y K ≤ r} \ K ⊆ S N := fun y hy ↦
    ⟨hy.1.trans hr_dist.le, hy.2⟩
  have hSN_lt : volume (S N) < ⊤ :=
    (measure_mono (hS_anti (Nat.zero_le N))).trans_lt (lt_top_iff_ne_top.mpr hS0_lt)
  have hle : volume.real ({y | Metric.infDist y K ≤ r} \ K) ≤ volume.real (S N) :=
    measureReal_mono hsub hSN_lt.ne
  have hN_lt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hle.trans_lt hN_lt

theorem tendsto_pDCan_disjoint_lipschitz (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K₁ K₂ : ℝ≥0} {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁_supp : HasCompactSupport φ₁) (hφ₂_supp : HasCompactSupport φ₂)
    (hφ₁_lip : LipschitzWith K₁ φ₁) (hφ₂_lip : LipschitzWith K₂ φ₂)
    (hφ₁_D : tsupport φ₁ ⊆ D) (hφ₂_D : tsupport φ₂ ⊆ D)
    (hdisj : Disjoint (tsupport φ₁) (tsupport φ₂)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in D, φ₁ x * ∫ y in D, pDCan hadm D h x y * φ₂ y)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume))) := by
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  obtain ⟨_, _, M_J, hMJ_nn, _, hJ_bd⟩ := exists_bounded_jumpKernel_of_compact_disjoint
    hadm hφ₁_supp hφ₂_supp hdisj
  obtain ⟨C₁₀, hC₁₀⟩ := hφ₁_supp.isCompact.exists_bound_of_continuousOn
    hφ₁_lip.continuous.continuousOn
  obtain ⟨C₂₀, hC₂₀⟩ := hφ₂_supp.isCompact.exists_bound_of_continuousOn
    hφ₂_lip.continuous.continuousOn
  let C₁ : ℝ := max C₁₀ 0
  let C₂ : ℝ := max C₂₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hC₂_nn : 0 ≤ C₂ := le_max_right _ _
  have hC₁ : ∀ x, ‖φ₁ x‖ ≤ C₁ := fun x ↦ by
    by_cases hx : x ∈ tsupport φ₁
    · exact (hC₁₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact hC₁_nn
  have hC₂ : ∀ x, ‖φ₂ x‖ ≤ C₂ := fun x ↦ by
    by_cases hx : x ∈ tsupport φ₂
    · exact (hC₂₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact hC₂_nn
  have hsep : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
      ((hφ₁_lip.continuous.measurable.comp measurable_fst).mul
        (hφ₂_lip.continuous.measurable.comp measurable_snd)).mul hJ_meas
    let S_prod := tsupport φ₁ ×ˢ tsupport φ₂
    have hS_comp : IsCompact S_prod := hφ₁_supp.prod hφ₂_supp
    have hS_lt : (volume.prod volume) S_prod < ⊤ := hS_comp.measure_lt_top
    have hint_c : Integrable (S_prod.indicator fun _ ↦ C₁ * C₂ * M_J) (volume.prod volume) :=
      (integrableOn_const hS_lt.ne).integrable_indicator hS_comp.isClosed.measurableSet
    refine hint_c.mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hq : q ∈ S_prod
    · rw [Set.indicator_of_mem hq, abs_mul, abs_mul,
        abs_of_nonneg (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff q.1 q.2)]
      exact mul_le_mul (mul_le_mul (hC₁ q.1) (hC₂ q.2) (abs_nonneg _) hC₁_nn)
        (hJ_bd q.1 hq.1 q.2 hq.2) (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff q.1 q.2) (mul_nonneg hC₁_nn hC₂_nn)
    · rw [Set.indicator_of_notMem hq]
      have h0 : φ₁ q.1 * φ₂ q.2 = 0 := by
        by_contra hne
        have h1 : q.1 ∈ tsupport φ₁ := subset_tsupport _ (left_ne_zero_of_mul hne)
        have h2 : q.2 ∈ tsupport φ₂ := subset_tsupport _ (right_ne_zero_of_mul hne)
        exact hq ⟨h1, h2⟩
      rw [h0, zero_mul, abs_zero]
  have hmp := Measure.measurePreserving_swap
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hswap : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ₁ q.2 * φ₂ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have hcomp : Integrable ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) ∘ Prod.swap)
        (volume.prod volume) :=
      (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hsep
    refine hcomp.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap]; rw [hJ_symm q.2 q.1]
  have hswap_eq : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      φ₁ q.2 * φ₂ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    have hcomp := hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [Prod.swap]; rw [hJ_symm q.2 q.1]
  have hform_eq : -(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ₁ φ₂ =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    have hφ₁_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm
      Set.univ hφ₁_supp hφ₁_lip
    have hφ₂_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm
      Set.univ hφ₂_supp hφ₂_lip
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hφ₁_dom hφ₂_dom, Set.univ_prod_univ, setIntegral_univ]
    have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (φ₁ q.1 - φ₁ q.2) * (φ₂ q.1 - φ₂ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2 =
        -(φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          φ₁ q.2 * φ₂ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) := fun q ↦ by
      have hz : ∀ x : EuclideanSpace ℝ (Fin d), φ₁ x * φ₂ x = 0 := fun x ↦ by
        by_cases hx1 : x ∈ tsupport φ₁
        · have hx2 : x ∉ tsupport φ₂ := hdisj.notMem_of_mem_left hx1
          rw [image_eq_zero_of_notMem_tsupport hx2, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hx1, zero_mul]
      have h1 := hz q.1
      have h2 := hz q.2
      calc (φ₁ q.1 - φ₁ q.2) * (φ₂ q.1 - φ₂ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
          = ((φ₁ q.1 * φ₂ q.1 + φ₁ q.2 * φ₂ q.2) - (φ₁ q.1 * φ₂ q.2 + φ₁ q.2 * φ₂ q.1)) *
              stableLikeJumpKernel β α ψ κ q.1 q.2 := by ring
        _ = -(φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
              φ₁ q.2 * φ₂ q.1 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
            rw [h1, h2]; ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_neg, integral_add hsep hswap, hswap_eq]
    ring
  have hlim := (tendsto_dirichletForm_pDCan hadm hD hφ₁_supp hφ₂_supp hφ₁_lip hφ₂_lip
    hφ₁_D hφ₂_D).neg
  rw [← neg_mul, hform_eq] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
  have hzero : ∀ x : EuclideanSpace ℝ (Fin d),
      φ₁ x * (φ₂ x - ∫ y in D, pDCan hadm D h x y * φ₂ y) =
      -(φ₁ x * ∫ y in D, pDCan hadm D h x y * φ₂ y) := fun x ↦ by
    have h12 : φ₁ x * φ₂ x = 0 := by
      by_cases hx1 : x ∈ tsupport φ₁
      · rw [image_eq_zero_of_notMem_tsupport (hdisj.notMem_of_mem_left hx1), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx1, zero_mul]
    calc φ₁ x * (φ₂ x - ∫ y in D, pDCan hadm D h x y * φ₂ y)
        = φ₁ x * φ₂ x - φ₁ x * ∫ y in D, pDCan hadm D h x y * φ₂ y := by ring
      _ = -(φ₁ x * ∫ y in D, pDCan hadm D h x y * φ₂ y) := by rw [h12, zero_sub]
  simp_rw [hzero, integral_neg, mul_neg, neg_neg]

end DuhamelIkedaWatanabe

end ProbabilityTheory
