module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpPenalized

import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator

/-!
# Variational Limit and Domain Comparison for Penalized Resolvents

Proves that the $c \to \infty$ monotone limit of `penalizedResolvent` on a closed
$\varepsilon$-neighborhood $F = \{z : \mathrm{dist}(z, K) \le \varepsilon\}$ of a closed set
$K$ is bounded above by `openResolvent hadm Kᶜ lam f` on $Kᶜ$ (and vanishes identically on
$\mathbb{R}^d$ when $f$ vanishes on $Kᶜ$).
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section PenalizedComparison

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma abs_clamp_sub_clamp_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
    (min 1 a) (min 1 b)
  rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b)]
  refine h1.trans ?_
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma integral_jumpProd_eta_mul_sq_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_meas : Measurable η)
    {R : ℝ} (hR : 0 < R)
    (hη_bd : ∀ x y, (η x - η y) ^ 2 ≤ min ((‖x - y‖ / R) ^ (2 : ℝ)) 1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (htail_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      min ((‖z‖ / R) ^ (2 : ℝ)) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume)
    (htail_le : ∫ z : EuclideanSpace ℝ (Fin d),
      min ((‖z‖ / R) ^ (2 : ℝ)) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤
        C₀ * R ^ (-α))
    {L₃ : ℝ} (hL₃ : 0 < L₃)
    (hκ_le : ∀ x y, stableLikeJumpKernel β α ψ κ x y ≤
      L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖)
    {e : EuclideanSpace ℝ (Fin d) → ℝ} (he_mem : MemLp e 2 volume) :
    ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (((η q.1 - η q.2) * e q.2) ^ 2) ∂(jumpProdMeasure β α ψ κ) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * L₃ * (C₀ * R ^ (-α)) * ∫ y, (e y) ^ 2) := by
  let wJ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((1 / 2 : ℝ) * stableLikeJumpKernel β α ψ κ q.1 q.2)
  have hwJ_meas : Measurable wJ :=
    (measurable_const.mul (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff)).ennreal_ofReal
  have heta_e_aem :
      AEMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (((η q.1 - η q.2) * e q.2) ^ 2)) (volume.prod volume) :=
    ((((hη_meas.comp measurable_fst).sub (hη_meas.comp measurable_snd)).aemeasurable.mul
      (he_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume))).aemeasurable).pow_const
          2).ennreal_ofReal
  have hprod_meas :
      AEMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        wJ q * ENNReal.ofReal (((η q.1 - η q.2) * e q.2) ^ 2)) (volume.prod volume) :=
    hwJ_meas.aemeasurable.mul heta_e_aem
  rw [jumpProdMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hwJ_meas.aemeasurable]
  swap
  · exact heta_e_aem
  have hswap := lintegral_prod_symm (μ := volume) (ν := volume)
    (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      wJ q * ENNReal.ofReal (((η q.1 - η q.2) * e q.2) ^ 2)) hprod_meas
  have hconv : ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        wJ q * ENNReal.ofReal (((η q.1 - η q.2) * e q.2) ^ 2) ∂(volume.prod volume) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((e y) ^ 2) *
        ∫⁻ x : EuclideanSpace ℝ (Fin d),
          wJ (x, y) * ENNReal.ofReal ((η x - η y) ^ 2) := by
    rw [hswap]
    refine lintegral_congr fun y ↦ ?_
    have hm_x : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        wJ (x, y) * ENNReal.ofReal ((η x - η y) ^ 2)) :=
      (hwJ_meas.comp (measurable_id.prodMk measurable_const)).mul
        (((hη_meas.sub measurable_const).pow_const 2).ennreal_ofReal)
    rw [← lintegral_const_mul _ hm_x]
    refine lintegral_congr fun x ↦ ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc,
      mul_comm (ENNReal.ofReal ((e y) ^ 2)), mul_assoc]
  dsimp only [Pi.mul_apply]
  rw [hconv]
  let C_η : ℝ := (1 / 2 : ℝ) * L₃ * (C₀ * R ^ (-α))
  have hCη_nn : 0 ≤ C_η := mul_nonneg (mul_nonneg (by norm_num) hL₃.le)
    (mul_nonneg hC₀ (Real.rpow_nonneg hR.le _))
  have hinner_le : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ x : EuclideanSpace ℝ (Fin d), wJ (x, y) * ENNReal.ofReal ((η x - η y) ^ 2) ≤
        ENNReal.ofReal C_η := fun y ↦ by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        wJ (x, y) * ENNReal.ofReal ((η x - η y) ^ 2) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * L₃) *
            ENNReal.ofReal (min ((‖x - y‖ / R) ^ (2 : ℝ)) 1 *
              stableLikeRadialProfile β d α ψ ‖x - y‖) := fun x ↦ by
      have hj_nn : 0 ≤ stableLikeRadialProfile β d α ψ ‖x - y‖ :=
        stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _
      have h1 : wJ (x, y) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * L₃ *
          stableLikeRadialProfile β d α ψ ‖x - y‖) := by
        rw [mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hκ_le x y) (by norm_num))
      have h2 : ENNReal.ofReal ((η x - η y) ^ 2) ≤
          ENNReal.ofReal (min ((‖x - y‖ / R) ^ (2 : ℝ)) 1) :=
        ENNReal.ofReal_le_ofReal (hη_bd x y)
      calc wJ (x, y) * ENNReal.ofReal ((η x - η y) ^ 2)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * L₃ *
                stableLikeRadialProfile β d α ψ ‖x - y‖) *
              ENNReal.ofReal (min ((‖x - y‖ / R) ^ (2 : ℝ)) 1) := mul_le_mul' h1 h2
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * L₃) *
              ENNReal.ofReal (min ((‖x - y‖ / R) ^ (2 : ℝ)) 1 *
                stableLikeRadialProfile β d α ψ ‖x - y‖) := by
            have h01 : 0 ≤ (1 / 2 : ℝ) * L₃ *
                stableLikeRadialProfile β d α ψ ‖x - y‖ :=
              mul_nonneg (mul_nonneg (by norm_num) hL₃.le) hj_nn
            have h02 : 0 ≤ (1 / 2 : ℝ) * L₃ := mul_nonneg (by norm_num) hL₃.le
            rw [← ENNReal.ofReal_mul h01, ← ENNReal.ofReal_mul h02]
            congr 1; ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul']
    swap; · exact ENNReal.ofReal_ne_top
    have hsub_mp := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) y)
    have hshift : ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (min ((‖x - y‖ / R) ^ (2 : ℝ)) 1 *
            stableLikeRadialProfile β d α ψ ‖x - y‖) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (min ((‖z‖ / R) ^ (2 : ℝ)) 1 *
            stableLikeRadialProfile β d α ψ ‖z‖) :=
      hsub_mp.lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding
        (fun z ↦ ENNReal.ofReal (min ((‖z‖ / R) ^ (2 : ℝ)) 1 *
          stableLikeRadialProfile β d α ψ ‖z‖))
    rw [hshift, ← ofReal_integral_eq_lintegral_ofReal htail_int
      (ae_of_all _ fun z ↦ mul_nonneg (le_min (Real.rpow_nonneg (by positivity) _) zero_le_one)
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hL₃.le)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htail_le (by positivity))
  calc ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((e y) ^ 2) *
        ∫⁻ x : EuclideanSpace ℝ (Fin d), wJ (x, y) * ENNReal.ofReal ((η x - η y) ^ 2)
      ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((e y) ^ 2) * ENNReal.ofReal C_η :=
        lintegral_mono fun y ↦ mul_le_mul_of_nonneg_left (hinner_le y) zero_le
    _ = ENNReal.ofReal C_η *
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((e y) ^ 2) := by
        simp_rw [mul_comm _ (ENNReal.ofReal C_η)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C_η * ∫ y, (e y) ^ 2) := by
        have he_sq_int : Integrable (fun y ↦ (e y) ^ 2) volume :=
          (memLp_two_iff_integrable_sq he_mem.aestronglyMeasurable).mp he_mem
        rw [← ofReal_integral_eq_lintegral_ofReal he_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_mul hCη_nn]

private lemma snd_toJumpEnergySpace (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_mem : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    (WithLp.ofLp (toJumpEnergySpace hadm hu_mem hu_dom)).snd =
      (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1.toLp (fun p ↦ u p.1 - u p.2) := rfl

lemma mem_dirichletFormSpace_compl_of_ae_zero_neighborhood
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    {ε : ℝ} (hε : 0 < ε)
    {w : jumpEnergySpace d β α ψ κ} (hw : w ∈ dirichletFormSpace hadm Set.univ)
    (hw_zero : ∀ᵐ x ∂volume, Metric.infDist x K ≤ ε → (WithLp.ofLp w).fst x = 0) :
    w ∈ dirichletFormSpace hadm Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simpa only [Set.compl_empty] using hw
  let R : ℝ := ε / 3
  have hR : 0 < R := by positivity
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    max 0 (min 1 ((Metric.infDist x K - R) / R))
  have hη_nn : ∀ x, 0 ≤ η x := fun x ↦ le_max_left _ _
  have hη_le_one : ∀ x, η x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  have hη_lip : LipschitzWith ⟨3 / ε, by positivity⟩ η := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    refine (abs_clamp_sub_clamp_le _ _).trans ?_
    rw [show (Metric.infDist x K - R) / R - (Metric.infDist y K - R) / R =
        (3 / ε) * (Metric.infDist x K - Metric.infDist y K) by dsimp only [R]; field_simp; ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / ε)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add'.mpr (Metric.infDist_le_infDist_add_dist),
      sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩
  have hη_meas : Measurable η := hη_lip.continuous.measurable
  have hη_eq_one : ∀ x, ε < Metric.infDist x K → η x = 1 := fun x hx ↦ by
    have h1 : 1 ≤ (Metric.infDist x K - R) / R := by
      dsimp only [R]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε / 3)]; linarith
    dsimp only [η]; rw [min_eq_left h1, max_eq_right zero_le_one]
  have hη_eq_zero : ∀ x, Metric.infDist x K < R → η x = 0 := fun x hx ↦ by
    have h0 : (Metric.infDist x K - R) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) hR.le
    dsimp only [η]; rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
  have hη_bd : ∀ x y,
      (η x - η y) ^ 2 ≤ min ((‖x - y‖ / R) ^ (2 : ℝ)) 1 := fun x y ↦ by
    rw [Real.rpow_two]
    refine le_min ?_ ?_
    · have hdist : |η x - η y| ≤ ‖x - y‖ / R := by
        have hdl := hη_lip.dist_le_mul x y
        rw [Real.dist_eq, dist_eq_norm] at hdl
        change |η x - η y| ≤ (3 / ε) * ‖x - y‖ at hdl
        refine hdl.trans_eq ?_
        dsimp only [R]; field_simp
      rw [← sq_abs (η x - η y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    · have h1 : |η x - η y| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hη_nn x, hη_le_one x, hη_nn y, hη_le_one y]
      rw [← sq_abs (η x - η y)]
      simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
  obtain ⟨C₀, hC₀, htail⟩ := radialProfile_rpow_tail_bound hadm hadm.alpha_lt_two
  obtain ⟨htail_int, htail_le⟩ := htail hR
  obtain ⟨L₃, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hκ_le : ∀ x y, stableLikeJumpKernel β α ψ κ x y ≤
      L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖ := fun x y ↦ by
    change κ x y * stableLikeRadialProfile β d α ψ ‖x - y‖ ≤
      L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖
    exact mul_le_mul_of_nonneg_right (hκ.le_upper x y)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hηw_ae : (fun x ↦ η x * (WithLp.ofLp w).fst x) =ᵐ[volume]
      (WithLp.ofLp w).fst := by
    filter_upwards [hw_zero] with x hx
    by_cases hdist : Metric.infDist x K ≤ ε
    · rw [hx hdist, mul_zero]
    · rw [hη_eq_one x (not_le.mp hdist), one_mul]
  have hηw_ae1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hηw_ae)
  have hηw_ae2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hηw_ae)
  have hw_snd_ae := dirichletFormSpace_snd_ae_eq_sub hadm hw
  let C_η : ℝ := (1 / 2 : ℝ) * L₃ * (C₀ * R ^ (-α))
  have hCη_nn : 0 ≤ C_η := mul_nonneg (mul_nonneg (by norm_num) hκ.L₃_pos.le)
    (mul_nonneg hC₀ (Real.rpow_nonneg hR.le _))
  rw [mem_dirichletFormSpace_iff_mem_closure, Metric.mem_closure_iff]
  intro δ hδ
  let δ₀ : ℝ := δ / (2 * Real.sqrt (3 + 2 * C_η))
  have hδ₀ : 0 < δ₀ := div_pos hδ (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
  have hw_cl :
      w ∈ closure (dirichletCoreSpace hadm Set.univ : Set (jumpEnergySpace d β α ψ κ)) := by
    simpa only [← mem_dirichletFormSpace_iff_mem_closure] using hw
  obtain ⟨u_core, hu_core_mem, hu_dist⟩ := Metric.mem_closure_iff.mp hw_cl δ₀ hδ₀
  obtain ⟨K_u, u, hus, hul, _, rfl⟩ := hu_core_mem
  have hu_mem := hul.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hus
  have hu_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hus hul
  obtain ⟨M_u, hMu_bd⟩ := hul.continuous.bounded_above_of_compact_support hus
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * u x
  have hv_supp : HasCompactSupport v := hus.mul_left
  let K_v : ℝ≥0 := ⟨(K_u : ℝ) + (3 / ε) * max M_u 0, by
    have := hMu_bd 0; positivity⟩
  have hv_lip : LipschitzWith K_v v := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    change |v x - v y| ≤ ((K_u : ℝ) + (3 / ε) * max M_u 0) * dist x y
    dsimp only [v]
    have hsplit : η x * u x - η y * u y = η x * (u x - u y) + (η x - η y) * u y := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    have h1 : |η x| * |u x - u y| ≤ (K_u : ℝ) * dist x y := by
      have hη1 : |η x| ≤ 1 := by rw [abs_of_nonneg (hη_nn x)]; exact hη_le_one x
      have hu1 : |u x - u y| ≤ (K_u : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hul.dist_le_mul x y
      exact (mul_le_mul hη1 hu1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |η x - η y| * |u y| ≤ ((3 / ε) * max M_u 0) * dist x y := by
      have hηd : |η x - η y| ≤ (3 / ε) * dist x y := by
        have hdl := hη_lip.dist_le_mul x y
        rw [Real.dist_eq] at hdl
        exact hdl
      have hud : |u y| ≤ max M_u 0 := (hMu_bd y).trans (le_max_left _ _)
      exact (mul_le_mul hηd hud (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact add_le_add h1 h2
  have hv_mem := hv_lip.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hv_supp
  have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hv_supp hv_lip
  have hv_sub : tsupport v ⊆ Kᶜ := by
    intro x hxt hxK
    have hinf_lip :
        LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist z K) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist,
        sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K < R} :=
      isOpen_Iio.preimage hinf_lip.continuous
    have hx_mem : x ∈ {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K < R} := by
      change Metric.infDist x K < R
      rw [Metric.infDist_zero_of_mem hxK]; exact hR
    have hev : ∀ᶠ z in nhds x, v z = 0 := by
      filter_upwards [hopen.mem_nhds hx_mem] with z hz
      dsimp only [v]
      rw [hη_eq_zero z hz, zero_mul]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hxt
  let z_η : jumpEnergySpace d β α ψ κ := toJumpEnergySpace hadm hv_mem hv_dom
  refine ⟨z_η, ⟨K_v, v, hv_supp, hv_lip, hv_sub, rfl⟩, ?_⟩
  let u_core : jumpEnergySpace d β α ψ κ := toJumpEnergySpace hadm hu_mem hu_dom
  change dist w z_η < δ
  rw [dist_comm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
  have hnorm_diff : ‖z_η - w‖ ^ 2 =
      ‖(WithLp.ofLp (z_η - w)).fst‖ ^ 2 + ‖(WithLp.ofLp (z_η - w)).snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  let e : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - (WithLp.ofLp w).fst x
  have he_mem : MemLp e 2 volume := hu_mem.sub (Lp.memLp _)
  have he_sq_int : Integrable (fun x ↦ (e x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq he_mem.aestronglyMeasurable).mp he_mem
  have hfst_sq_eq : ‖(WithLp.ofLp (u_core - w)).fst‖ ^ 2 = ∫ x, (e x) ^ 2 := by
    rw [dirichletL2_norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (WithLp.ofLp u_core).fst (WithLp.ofLp w).fst,
      MemLp.coeFn_toLp hu_mem] with x hx_sub hx_u
    rw [show (WithLp.ofLp (u_core - w)).fst =
      (WithLp.ofLp u_core).fst - (WithLp.ofLp w).fst from rfl, hx_sub, Pi.sub_apply]
    have hfst_u : (WithLp.ofLp u_core).fst = hu_mem.toLp u := rfl
    rw [hfst_u, hx_u]
  have hfst_lt : ∫ x, (e x) ^ 2 < δ₀ ^ 2 := by
    rw [← hfst_sq_eq]
    have h1 : ‖(WithLp.ofLp (u_core - w)).fst‖ ≤ ‖u_core - w‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 : ‖u_core - w‖ < δ₀ := by rwa [← dist_eq_norm, dist_comm]
    exact pow_lt_pow_left₀ (h1.trans_lt h2) (norm_nonneg _) two_ne_zero
  have hfst_eta_le : ‖(WithLp.ofLp (z_η - w)).fst‖ ^ 2 ≤ ∫ x, (e x) ^ 2 := by
    rw [dirichletL2_norm_sq_eq]
    have hcongr : ∫ x, ((WithLp.ofLp (z_η - w)).fst x) ^ 2 = ∫ x, (η x * e x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (WithLp.ofLp z_η).fst (WithLp.ofLp w).fst,
        MemLp.coeFn_toLp hv_mem, hηw_ae] with x hx_sub hx_v hx_eta
      rw [show (WithLp.ofLp (z_η - w)).fst =
        (WithLp.ofLp z_η).fst - (WithLp.ofLp w).fst from rfl, hx_sub, Pi.sub_apply]
      have hfst_z : (WithLp.ofLp z_η).fst = hv_mem.toLp v := rfl
      rw [hfst_z, hx_v, ← hx_eta]
      dsimp only [v, e]; ring
    rw [hcongr]
    have hint_eta : Integrable (fun x ↦ (η x * e x) ^ 2) volume := by
      refine he_sq_int.mono'
        ((hη_meas.aestronglyMeasurable.mul he_mem.aestronglyMeasurable).pow 2)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : (η x) ^ 2 ≤ 1 := by nlinarith [hη_nn x, hη_le_one x]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
    refine integral_mono hint_eta he_sq_int fun x ↦ ?_
    rw [mul_pow]
    have h1 : (η x) ^ 2 ≤ 1 := by nlinarith [hη_nn x, hη_le_one x]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
  have hsnd_u_lt : ‖(WithLp.ofLp (u_core - w)).snd‖ ^ 2 < δ₀ ^ 2 := by
    have h1 : ‖(WithLp.ofLp (u_core - w)).snd‖ ≤ ‖u_core - w‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h2 : ‖u_core - w‖ < δ₀ := by rwa [← dist_eq_norm, dist_comm]
    exact pow_lt_pow_left₀ (h1.trans_lt h2) (norm_nonneg _) two_ne_zero
  have hu_snd_ae : ((WithLp.ofLp (u_core - w)).snd :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[jumpProdMeasure β α ψ κ] fun q ↦ e q.1 - e q.2 := by
    filter_upwards [Lp.coeFn_sub (WithLp.ofLp u_core).snd (WithLp.ofLp w).snd,
      MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hu_dom).1,
      hw_snd_ae] with q hq_sub hq_u hq_w
    rw [show (WithLp.ofLp (u_core - w)).snd =
      (WithLp.ofLp u_core).snd - (WithLp.ofLp w).snd from rfl, hq_sub, Pi.sub_apply]
    rw [snd_toJumpEnergySpace hadm hu_mem hu_dom, hq_u, hq_w]
    dsimp only [e]; ring
  have hzw_snd_ae : ((WithLp.ofLp (z_η - w)).snd :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[jumpProdMeasure β α ψ κ]
      fun q ↦ η q.1 * (e q.1 - e q.2) + (η q.1 - η q.2) * e q.2 := by
    filter_upwards [Lp.coeFn_sub (WithLp.ofLp z_η).snd (WithLp.ofLp w).snd,
      MemLp.coeFn_toLp (memLp_jumpProdMeasure_of_mem_domain hadm hv_dom).1,
      hw_snd_ae, hηw_ae1, hηw_ae2] with q hq_sub hq_v hq_w hq1 hq2
    rw [show (WithLp.ofLp (z_η - w)).snd =
      (WithLp.ofLp z_η).snd - (WithLp.ofLp w).snd from rfl, hq_sub, Pi.sub_apply]
    rw [snd_toJumpEnergySpace hadm hv_mem hv_dom, hq_v, hq_w]
    dsimp only [v, e]
    have hl1 : η q.1 * u q.1 - η q.2 * u q.2 -
        ((WithLp.ofLp w).fst q.1 - (WithLp.ofLp w).fst q.2) =
        η q.1 * u q.1 - η q.2 * u q.2 -
          (η q.1 * (WithLp.ofLp w).fst q.1 - η q.2 * (WithLp.ofLp w).fst q.2) := by
      rw [hq1, hq2]
    rw [hl1]; ring
  have hsnd_u_eq : ‖(WithLp.ofLp (u_core - w)).snd‖ ^ 2 =
      ∫ q, (e q.1 - e q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_snd_ae] with q hq
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hq]
  have hsnd_eta_le : ‖(WithLp.ofLp (z_η - w)).snd‖ ^ 2 ≤
      2 * δ₀ ^ 2 + 2 * (C_η * δ₀ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ q, ⟪(WithLp.ofLp (z_η - w)).snd q,
          (WithLp.ofLp (z_η - w)).snd q⟫ ∂(jumpProdMeasure β α ψ κ) =
        ∫ q, (η q.1 * (e q.1 - e q.2) + (η q.1 - η q.2) * e q.2) ^ 2
          ∂(jumpProdMeasure β α ψ κ) := by
      refine integral_congr_ae ?_
      filter_upwards [hzw_snd_ae] with q hq
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hq]
    rw [hcongr]
    have hm_u : MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        e q.1 - e q.2) 2 (jumpProdMeasure β α ψ κ) :=
      (Lp.memLp (WithLp.ofLp (u_core - w)).snd).ae_eq hu_snd_ae
    have hm_t1 : MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        η q.1 * (e q.1 - e q.2)) 2 (jumpProdMeasure β α ψ κ) := by
      refine hm_u.mono (((hη_meas.comp measurable_fst).aestronglyMeasurable).mul
        hm_u.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have h1 : |η q.1| ≤ 1 := by rw [abs_of_nonneg (hη_nn q.1)]; exact hη_le_one q.1
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (one_mul _)
    have hm_sum : MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        η q.1 * (e q.1 - e q.2) + (η q.1 - η q.2) * e q.2) 2 (jumpProdMeasure β α ψ κ) :=
      (Lp.memLp (WithLp.ofLp (z_η - w)).snd).ae_eq hzw_snd_ae
    have hm_t2 : MemLp (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (η q.1 - η q.2) * e q.2) 2 (jumpProdMeasure β α ψ κ) := by
      refine (hm_sum.sub hm_t1).ae_eq (ae_of_all _ fun q ↦ ?_)
      dsimp only [Pi.sub_apply]; ring
    have hi1 : Integrable (fun q ↦ (η q.1 * (e q.1 - e q.2)) ^ 2)
        (jumpProdMeasure β α ψ κ) :=
      (memLp_two_iff_integrable_sq hm_t1.aestronglyMeasurable).mp hm_t1
    have hi2 : Integrable (fun q ↦ ((η q.1 - η q.2) * e q.2) ^ 2)
        (jumpProdMeasure β α ψ κ) :=
      (memLp_two_iff_integrable_sq hm_t2.aestronglyMeasurable).mp hm_t2
    have hi_sum : Integrable (fun q ↦
        (η q.1 * (e q.1 - e q.2) + (η q.1 - η q.2) * e q.2) ^ 2)
        (jumpProdMeasure β α ψ κ) :=
      (memLp_two_iff_integrable_sq hm_sum.aestronglyMeasurable).mp hm_sum
    have hpt_le : ∫ q, (η q.1 * (e q.1 - e q.2) + (η q.1 - η q.2) * e q.2) ^ 2
          ∂(jumpProdMeasure β α ψ κ) ≤
        2 * ∫ q, (η q.1 * (e q.1 - e q.2)) ^ 2 ∂(jumpProdMeasure β α ψ κ) +
          2 * ∫ q, ((η q.1 - η q.2) * e q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
      refine integral_mono hi_sum ((hi1.const_mul 2).add (hi2.const_mul 2)) fun q ↦ ?_
      have hsq : 0 ≤ (η q.1 * (e q.1 - e q.2) - (η q.1 - η q.2) * e q.2) ^ 2 := sq_nonneg _
      linarith
    have hI1_le : ∫ q, (η q.1 * (e q.1 - e q.2)) ^ 2
        ∂(jumpProdMeasure β α ψ κ) ≤ δ₀ ^ 2 := by
      have hi_e : Integrable (fun q ↦ (e q.1 - e q.2) ^ 2) (jumpProdMeasure β α ψ κ) :=
        (memLp_two_iff_integrable_sq hm_u.aestronglyMeasurable).mp hm_u
      refine (integral_mono hi1 hi_e fun q ↦ ?_).trans (by
        rw [← hsnd_u_eq]; exact hsnd_u_lt.le)
      rw [mul_pow]
      have h1 : (η q.1) ^ 2 ≤ 1 := by nlinarith [hη_nn q.1, hη_le_one q.1]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
    have hI2_le : ∫ q, ((η q.1 - η q.2) * e q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) ≤
        C_η * δ₀ ^ 2 := by
      have hl_eq : ∫ q, ((η q.1 - η q.2) * e q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) =
          (∫⁻ q, ENNReal.ofReal (((η q.1 - η q.2) * e q.2) ^ 2)
            ∂(jumpProdMeasure β α ψ κ)).toReal := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ ↦ sq_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hl_bd := integral_jumpProd_eta_mul_sq_le hadm hη_meas hR hη_bd hC₀ htail_int htail_le
        hκ.L₃_pos hκ_le he_mem
      have htoReal : ∫ q, ((η q.1 - η q.2) * e q.2) ^ 2 ∂(jumpProdMeasure β α ψ κ) ≤
          C_η * ∫ y, (e y) ^ 2 := by
        rw [hl_eq]
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl_bd).trans_eq ?_
        rw [ENNReal.toReal_ofReal (mul_nonneg hCη_nn (integral_nonneg fun _ ↦ sq_nonneg _))]
      exact htoReal.trans (mul_le_mul_of_nonneg_left hfst_lt.le hCη_nn)
    linarith
  rw [hnorm_diff]
  calc ‖(WithLp.ofLp (z_η - w)).fst‖ ^ 2 + ‖(WithLp.ofLp (z_η - w)).snd‖ ^ 2
      ≤ δ₀ ^ 2 + (2 * δ₀ ^ 2 + 2 * (C_η * δ₀ ^ 2)) :=
        add_le_add (hfst_eta_le.trans hfst_lt.le) hsnd_eta_le
    _ = (3 + 2 * C_η) * δ₀ ^ 2 := by ring
    _ = δ ^ 2 / 4 := by
        dsimp only [δ₀]
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        field_simp; norm_num
    _ < δ ^ 2 := by linarith [sq_pos_of_pos hδ]

lemma penalizedResolvent_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam 0 f x = pointwiseResolvent hadm lam f x := by
  have h := penalizedResolvent_eq_pointwiseResolvent_sub hadm hF hlam le_rfl hf_meas hM hf_bdd x
  simpa only [zero_mul, sub_zero] using h

private lemma posPart_sub_mul_le (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 ≤ (a - b) * (max a 0 - max b 0) := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; norm_num
  · rw [max_eq_right ha, max_eq_left hb]; nlinarith
  · rw [max_eq_left ha, max_eq_right hb]; nlinarith
  · rw [max_eq_left ha, max_eq_left hb, sq]

private lemma measurableSet_infDist_le (K : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsClosed {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} ∧
      MeasurableSet {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} := by
  have hinf_lip :
      LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist z K) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist,
      sub_le_iff_le_add'.mpr (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩
  have hcl : IsClosed {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} :=
    isClosed_Iic.preimage hinf_lip.continuous
  exact ⟨hcl, hcl.measurableSet⟩

private lemma penalized_variational_limit (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_mem : MemLp f 2 volume) :
    let u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n ↦ penalizedResolvent hadm F lam (n : ℝ) f
    let u_inf : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⨅ n : ℕ, u n x
    (∀ x, 0 ≤ u_inf x) ∧
    (∀ n x, u_inf x ≤ u n x) ∧
    Measurable u_inf ∧
    MemLp u_inf 2 volume ∧
    ∃ z_inf ∈ dirichletFormSpace hadm Set.univ,
      ((WithLp.ofLp z_inf).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] u_inf ∧
      (∀ᵐ x ∂volume, x ∈ F → u_inf x = 0) ∧
      ∀ v : ↥(dirichletFormSpace hadm Set.univ),
        (∀ᵐ x ∂volume, x ∈ F →
          ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x = 0) →
        lam * ⟪(WithLp.ofLp z_inf).fst, (WithLp.ofLp v.1).fst⟫ +
          ⟪(WithLp.ofLp z_inf).snd, (WithLp.ofLp v.1).snd⟫ =
          ∫ x, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := by
  intro u u_inf
  have hu_nn : ∀ n x, 0 ≤ u n x := fun n x ↦
    penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg n) hf_nn x
  have hu_anti : ∀ {m n : ℕ}, m ≤ n → ∀ x, u n x ≤ u m x := fun {m n} hmn x ↦
    penalizedResolvent_antitone_c hadm hF hlam (Nat.cast_nonneg m)
      (Nat.cast_le.mpr hmn) hf_meas hM hf_bdd hf_nn x
  have hu_meas : ∀ n : ℕ, Measurable (u n) := fun n ↦
    measurable_penalizedResolvent hadm hF hlam (Nat.cast_nonneg n) hf_meas hM hf_bdd
  have hu_bdd : ∀ n x, |u n x| ≤ M / lam := fun n x ↦
    abs_penalizedResolvent_le hadm hF hlam (Nat.cast_nonneg n) hf_meas hM hf_bdd x
  have hu0_open : u 0 = openResolvent hadm Set.univ lam f := by
    ext x
    change penalizedResolvent hadm F lam ((0 : ℕ) : ℝ) f x = _
    rw [Nat.cast_zero, penalizedResolvent_zero hadm hF hlam hf_meas hM hf_bdd x,
      openResolvent_univ]
  obtain ⟨hu0_open_mem, _⟩ := openResolvent_memLp_and_eq_dirichletResolvent
    hadm isOpen_univ hlam hf_meas hM hf_bdd hf_mem
  have hu0_mem : MemLp (u 0) 2 volume := by rwa [hu0_open]
  have hu_mem : ∀ n : ℕ, MemLp (u n) 2 volume := fun n ↦ by
    refine hu0_mem.mono (hu_meas n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hu_nn n x),
      abs_of_nonneg (hu_nn 0 x)]
    exact hu_anti (Nat.zero_le n) x
  have hu_inf_nn : ∀ x, 0 ≤ u_inf x := fun x ↦
    le_ciInf fun n ↦ hu_nn n x
  have hu_inf_le : ∀ n x, u_inf x ≤ u n x := fun n x ↦
    ciInf_le ⟨0, Set.forall_mem_range.mpr fun m ↦ hu_nn m x⟩ n
  have hu_tend : ∀ x, Tendsto (fun n : ℕ ↦ u n x) atTop (nhds (u_inf x)) := fun x ↦
    tendsto_atTop_ciInf (fun _ _ hmn ↦ hu_anti hmn x)
      ⟨0, Set.forall_mem_range.mpr fun m ↦ hu_nn m x⟩
  have hu_inf_meas : Measurable u_inf := by
    refine measurable_of_tendsto_metrizable hu_meas ?_
    rw [tendsto_pi_nhds]; exact hu_tend
  have hu_inf_mem : MemLp u_inf 2 volume := by
    refine hu0_mem.mono hu_inf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hu_inf_nn x),
      abs_of_nonneg (hu_nn 0 x)]
    exact hu_inf_le 0 x
  have hz_seq : ∀ n : ℕ, ∃ z : ↥(dirichletFormSpace hadm Set.univ),
      ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] u n ∧
      ∀ v : ↥(dirichletFormSpace hadm Set.univ),
        lam * ⟪(WithLp.ofLp z.1).fst, (WithLp.ofLp v.1).fst⟫ +
          ⟪(WithLp.ofLp z.1).snd, (WithLp.ofLp v.1).snd⟫ +
          (n : ℝ) * ∫ x in F, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
            u n x =
          ∫ x, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := by
    intro n
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - (n : ℝ) * F.indicator (u n) x
    have hg_meas : Measurable g := hf_meas.sub (((hu_meas n).indicator hF).const_mul (n : ℝ))
    let Mg : ℝ := M + (n : ℝ) * (M / lam)
    have hMg : 0 ≤ Mg := by positivity
    have hg_bdd : ∀ x, |g x| ≤ Mg := fun x ↦ by
      refine (abs_sub _ _).trans (add_le_add (hf_bdd x) ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      by_cases hx : x ∈ F
      · rw [Set.indicator_of_mem hx]; exact hu_bdd n x
      · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
    have h_ind_mem : MemLp (F.indicator (u n)) 2 volume :=
      (hu_mem n).indicator hF.nullMeasurableSet
    have hg_mem : MemLp g 2 volume := hf_mem.sub (h_ind_mem.const_mul (n : ℝ))
    obtain ⟨hg_res_mem, hg_res_eq⟩ := openResolvent_memLp_and_eq_dirichletResolvent
      hadm isOpen_univ hlam hg_meas hMg hg_bdd hg_mem
    have h_eq_un : openResolvent hadm Set.univ lam g = u n := by
      ext x
      rw [openResolvent_univ]
      exact (penalizedResolvent_eq_pointwiseResolvent_sub hadm hF hlam (Nat.cast_nonneg n)
        hf_meas hM hf_bdd x).symm
    obtain ⟨z, hz_fst, hz_var⟩ := dirichletGenerator_resolvent_variational hadm isOpen_univ hlam
      (restrictDirichletL2 MeasurableSet.univ (hg_mem.toLp g))
    have hz_lp : (WithLp.ofLp z.1).fst = hg_res_mem.toLp (openResolvent hadm Set.univ lam g) := by
      have h1 : (dirichletFormFst hadm Set.univ z : ↥(dirichletL2Submodule d Set.univ)) =
          ⟨hg_res_mem.toLp (openResolvent hadm Set.univ lam g), _⟩ :=
        hz_fst.trans hg_res_eq.symm
      exact congrArg Subtype.val h1
    refine ⟨z, ?_, fun v ↦ ?_⟩
    · filter_upwards [MemLp.coeFn_toLp hg_res_mem] with x hx
      rw [hz_lp, hx, h_eq_un]
    · have hvar := hz_var v
      have hcomm : ⟪dirichletFormFst hadm Set.univ v, dirichletFormFst hadm Set.univ z⟫ =
          ⟪dirichletFormFst hadm Set.univ z, dirichletFormFst hadm Set.univ v⟫ :=
        real_inner_comm _ _
      rw [hcomm] at hvar
      have hlhs : ⟪dirichletFormFst hadm Set.univ z, dirichletFormFst hadm Set.univ v⟫ =
          ⟪(WithLp.ofLp z.1).fst, (WithLp.ofLp v.1).fst⟫ :=
        dirichletL2_inner_eq _ _ _ ▸ rfl
      have hrhs : ⟪dirichletFormFst hadm Set.univ v,
            restrictDirichletL2 MeasurableSet.univ (hg_mem.toLp g)⟫ =
          (∫ x, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x) -
            (n : ℝ) * ∫ x in F,
              ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * u n x := by
        have hin : ⟪dirichletFormFst hadm Set.univ v,
              restrictDirichletL2 MeasurableSet.univ (hg_mem.toLp g)⟫ =
            ∫ x, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * g x := by
          change ⟪(WithLp.ofLp v.1).fst,
            (restrictDirichletL2 MeasurableSet.univ (hg_mem.toLp g)).1⟫ = _
          rw [dirichletL2_inner_eq]
          refine integral_congr_ae ?_
          filter_upwards [restrictDirichletL2_ae MeasurableSet.univ (hg_mem.toLp g),
            MemLp.coeFn_toLp hg_mem] with x hx1 hx2
          rw [hx1, Set.indicator_of_mem (mem_univ x), hx2]
        rw [hin]
        have hi1 : Integrable (fun x ↦
            ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x) volume :=
          (Lp.memLp (WithLp.ofLp v.1).fst).integrable_mul hf_mem
        have hi2 : Integrable (fun x ↦
            ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
              ((n : ℝ) * F.indicator (u n) x)) volume :=
          (Lp.memLp (WithLp.ofLp v.1).fst).integrable_mul (h_ind_mem.const_mul (n : ℝ))
        have hsplit : (fun x ↦
            ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * g x) =
            fun x ↦ ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x -
              ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
                ((n : ℝ) * F.indicator (u n) x) := funext fun x ↦ by
          dsimp only [g]; ring
        rw [hsplit, integral_sub hi1 hi2]
        congr 1
        have hpull : (fun x ↦ ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
              ((n : ℝ) * F.indicator (u n) x)) =
            fun x ↦ (n : ℝ) * F.indicator (fun y ↦
              ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) y * u n y) x :=
          funext fun x ↦ by
            by_cases hx : x ∈ F <;> simp [hx, mul_comm, mul_assoc]
        rw [hpull, integral_const_mul, integral_indicator hF]
      have hvar' : lam * ⟪(WithLp.ofLp z.1).fst, (WithLp.ofLp v.1).fst⟫ +
          ⟪(WithLp.ofLp z.1).snd, (WithLp.ofLp v.1).snd⟫ =
          (∫ x, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x) -
            (n : ℝ) * ∫ x in F,
              ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * u n x := by
        rw [← hrhs]
        rw [real_inner_comm (WithLp.ofLp z.1).snd (WithLp.ofLp v.1).snd] at hvar
        exact hvar
      rw [hvar']
      ring
  choose z hz_fst_ae hz_var using hz_seq
  have huf_int : Integrable (fun x ↦ u 0 x * f x) volume :=
    hu0_mem.integrable_mul hf_mem
  have huF_bound :
      ∀ n : ℕ, (n : ℝ) * ∫ x in F, (u n x) ^ 2 ≤ ∫ x, u 0 x * f x := fun n ↦ by
    have hv := hz_var n (z n)
    have hnn1 : 0 ≤ lam * ⟪(WithLp.ofLp (z n).1).fst, (WithLp.ofLp (z n).1).fst⟫ :=
      mul_nonneg hlam.le (real_inner_self_nonneg)
    have hnn2 : 0 ≤ ⟪(WithLp.ofLp (z n).1).snd, (WithLp.ofLp (z n).1).snd⟫ :=
      real_inner_self_nonneg
    have hF_eq : ∫ x in F, ((WithLp.ofLp (z n).1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
          u n x = ∫ x in F, (u n x) ^ 2 := by
      refine setIntegral_congr_ae hF ?_
      filter_upwards [hz_fst_ae n] with x hx _
      rw [hx, sq]
    have hR_le : ∫ x, ((WithLp.ofLp (z n).1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x ≤
        ∫ x, u 0 x * f x := by
      refine integral_mono_ae ((Lp.memLp (WithLp.ofLp (z n).1).fst).integrable_mul hf_mem)
        huf_int ?_
      filter_upwards [hz_fst_ae n] with x hx
      rw [hx]
      exact mul_le_mul_of_nonneg_right (hu_anti (Nat.zero_le n) x) (hf_nn x)
    rw [hF_eq] at hv
    linarith
  have hu_inf_F_zero : ∀ᵐ x ∂volume, x ∈ F → u_inf x = 0 := by
    have hsq_int : Integrable (fun x ↦ (u 0 x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hu0_mem.aestronglyMeasurable).mp hu0_mem
    have hinf_sq_int : Integrable (fun x ↦ (u_inf x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hu_inf_mem.aestronglyMeasurable).mp hu_inf_mem
    have hF_zero : ∫ x in F, (u_inf x) ^ 2 = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg hF fun _ _ ↦ sq_nonneg _)
      have h_le_div : ∀ n : ℕ, 0 < n →
          ∫ x in F, (u_inf x) ^ 2 ≤ (∫ x, u 0 x * f x) / (n : ℝ) := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hn_sq_int : Integrable (fun x ↦ (u n x) ^ 2) volume :=
          (memLp_two_iff_integrable_sq (hu_mem n).aestronglyMeasurable).mp (hu_mem n)
        have hmono : ∫ x in F, (u_inf x) ^ 2 ≤ ∫ x in F, (u n x) ^ 2 := by
          refine setIntegral_mono_on hinf_sq_int.integrableOn hn_sq_int.integrableOn hF
            fun x _ ↦ ?_
          exact pow_le_pow_left₀ (hu_inf_nn x) (hu_inf_le n x) 2
        calc ∫ x in F, (u_inf x) ^ 2
            ≤ ∫ x in F, (u n x) ^ 2 := hmono
          _ ≤ (∫ x, u 0 x * f x) / (n : ℝ) := (le_div_iff₀' hn_pos).mpr (huF_bound n)
      have hlim : Tendsto (fun n : ℕ ↦ (∫ x, u 0 x * f x) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn ↦ h_le_div n hn⟩)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hF fun _ _ ↦ sq_nonneg _) hinf_sq_int.integrableOn).mp hF_zero
    filter_upwards [(ae_restrict_iff' hF).mp hae] with x hx hxF
    exact sq_eq_zero_iff.mp (hx hxF)
  have hu_diff_lim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |∫ x, (u m x - u n x) * f x| < δ := by
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ∫ x, (u n x - u_inf x) * f x) atTop (nhds 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ ∫ x, (u n x - u_inf x) * f x) atTop
          (nhds (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) :=
        tendsto_integral_of_dominated_convergence
          (fun x ↦ u 0 x * f x)
          (fun n ↦ (((hu_meas n).sub hu_inf_meas).mul hf_meas).aestronglyMeasurable)
          huf_int
          (fun n ↦ ae_of_all _ fun x ↦ by
            have h0 : 0 ≤ u n x - u_inf x := sub_nonneg.mpr (hu_inf_le n x)
            rw [Real.norm_of_nonneg (mul_nonneg h0 (hf_nn x))]
            refine mul_le_mul_of_nonneg_right ?_ (hf_nn x)
            linarith [hu_anti (Nat.zero_le n) x, hu_inf_nn x])
          (ae_of_all _ fun x ↦ by
            simpa only [sub_self, zero_mul] using
              ((hu_tend x).sub_const (u_inf x)).mul_const (f x))
      rwa [integral_zero] at hlim
    rw [Metric.tendsto_atTop] at hnorm_lim
    intro δ hδ
    obtain ⟨N, hN⟩ := hnorm_lim (δ / 2) (half_pos hδ)
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have hm' := hN m hm
    have hn' := hN n hn
    rw [Real.dist_eq, sub_zero] at hm' hn'
    have hsplit : ∫ x, (u m x - u n x) * f x =
        (∫ x, (u m x - u_inf x) * f x) - ∫ x, (u n x - u_inf x) * f x := by
      have hi_m : Integrable (fun x ↦ (u m x - u_inf x) * f x) volume :=
        ((hu_mem m).sub hu_inf_mem).integrable_mul hf_mem
      have hi_n : Integrable (fun x ↦ (u n x - u_inf x) * f x) volume :=
        ((hu_mem n).sub hu_inf_mem).integrable_mul hf_mem
      rw [← integral_sub hi_m hi_n]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    rw [hsplit]
    exact (abs_sub _ _).trans_lt (add_lt_add hm' hn' |>.trans_eq (add_halves δ))
  have hz_cauchy : CauchySeq z := by
    let c0 : ℝ := min lam 1
    have hc0 : 0 < c0 := lt_min hlam zero_lt_one
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu_diff_lim (c0 * ε ^ 2) (mul_pos hc0 (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn_bound :
        ∀ a b : ℕ, a ≤ b → N ≤ a → N ≤ b → dist (z a) (z b) < ε := by
      intro a b hab ha hb
      have hdiff_val :
          lam * ‖(WithLp.ofLp (z b - z a).1).fst‖ ^ 2 +
            ‖(WithLp.ofLp (z b - z a).1).snd‖ ^ 2 =
          (lam * ⟪(WithLp.ofLp (z b).1).fst, (WithLp.ofLp (z b).1).fst⟫ +
            ⟪(WithLp.ofLp (z b).1).snd, (WithLp.ofLp (z b).1).snd⟫) +
          (lam * ⟪(WithLp.ofLp (z a).1).fst, (WithLp.ofLp (z a).1).fst⟫ +
            ⟪(WithLp.ofLp (z a).1).snd, (WithLp.ofLp (z a).1).snd⟫) -
          2 * (lam * ⟪(WithLp.ofLp (z a).1).fst, (WithLp.ofLp (z b).1).fst⟫ +
            ⟪(WithLp.ofLp (z a).1).snd, (WithLp.ofLp (z b).1).snd⟫) := by
        have h1 : (WithLp.ofLp (z b - z a).1).fst =
            (WithLp.ofLp (z b).1).fst - (WithLp.ofLp (z a).1).fst := rfl
        have h2 : (WithLp.ofLp (z b - z a).1).snd =
            (WithLp.ofLp (z b).1).snd - (WithLp.ofLp (z a).1).snd := rfl
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1, h2,
          real_inner_sub_sub_self, real_inner_sub_sub_self]
        rw [real_inner_comm (WithLp.ofLp (z b).1).fst (WithLp.ofLp (z a).1).fst,
          real_inner_comm (WithLp.ofLp (z b).1).snd (WithLp.ofLp (z a).1).snd]
        ring
      have hvb := hz_var b (z b)
      have hva := hz_var a (z a)
      have hvab := hz_var a (z b)
      have hF_bb : ∫ x in F, ((WithLp.ofLp (z b).1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
            u b x = ∫ x in F, (u b x) ^ 2 := by
        refine setIntegral_congr_ae hF ?_
        filter_upwards [hz_fst_ae b] with x hx _
        rw [hx, sq]
      have hF_aa : ∫ x in F, ((WithLp.ofLp (z a).1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
            u a x = ∫ x in F, (u a x) ^ 2 := by
        refine setIntegral_congr_ae hF ?_
        filter_upwards [hz_fst_ae a] with x hx _
        rw [hx, sq]
      have hF_ab : ∫ x in F, ((WithLp.ofLp (z b).1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x *
            u a x = ∫ x in F, u b x * u a x := by
        refine setIntegral_congr_ae hF ?_
        filter_upwards [hz_fst_ae b] with x hx _
        rw [hx]
      have hf_b : ∫ x, ((WithLp.ofLp (z b).1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x =
          ∫ x, u b x * f x := by
        refine integral_congr_ae ?_
        filter_upwards [hz_fst_ae b] with x hx
        rw [hx]
      have hf_a : ∫ x, ((WithLp.ofLp (z a).1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x =
          ∫ x, u a x * f x := by
        refine integral_congr_ae ?_
        filter_upwards [hz_fst_ae a] with x hx
        rw [hx]
      rw [hF_bb, hf_b] at hvb
      rw [hF_aa, hf_a] at hva
      rw [hF_ab, hf_b] at hvab
      have hi_aa : IntegrableOn (fun x ↦ (u a x) ^ 2) F volume :=
        ((memLp_two_iff_integrable_sq (hu_mem a).aestronglyMeasurable).mp (hu_mem a)).integrableOn
      have hi_bb : IntegrableOn (fun x ↦ (u b x) ^ 2) F volume :=
        ((memLp_two_iff_integrable_sq (hu_mem b).aestronglyMeasurable).mp (hu_mem b)).integrableOn
      have hi_ab : IntegrableOn (fun x ↦ u b x * u a x) F volume :=
        ((hu_mem b).integrable_mul (hu_mem a)).integrableOn
      have hi_sq : IntegrableOn (fun x ↦ (u a x - u b x) ^ 2) F volume :=
        ((memLp_two_iff_integrable_sq
          ((hu_mem a).sub (hu_mem b)).aestronglyMeasurable).mp
            ((hu_mem a).sub (hu_mem b))).integrableOn
      have hF_comb :
          -((b : ℝ) * (∫ x in F, (u b x) ^ 2)) - (a : ℝ) * (∫ x in F, (u a x) ^ 2) +
            2 * ((a : ℝ) * (∫ x in F, u b x * u a x)) =
          ((a : ℝ) - (b : ℝ)) * (∫ x in F, (u b x) ^ 2) -
            (a : ℝ) * (∫ x in F, (u a x - u b x) ^ 2) := by
        have hid : ∫ x in F, (u a x - u b x) ^ 2 =
            (∫ x in F, (u a x) ^ 2) - 2 * (∫ x in F, u b x * u a x) +
              ∫ x in F, (u b x) ^ 2 := by
          have hpt : (fun x ↦ (u a x - u b x) ^ 2) =
              fun x ↦ (u a x) ^ 2 - 2 * (u b x * u a x) + (u b x) ^ 2 :=
            funext fun x ↦ by ring
          have hi_2ab : IntegrableOn (fun x ↦ 2 * (u b x * u a x)) F volume :=
            hi_ab.const_mul 2
          have hi_sub : IntegrableOn (fun x ↦ (u a x) ^ 2 - 2 * (u b x * u a x)) F volume :=
            hi_aa.sub hi_2ab
          rw [hpt, integral_add hi_sub hi_bb, integral_sub hi_aa hi_2ab, integral_const_mul]
        rw [hid]; ring
      have hF_nonpos :
          ((a : ℝ) - (b : ℝ)) * (∫ x in F, (u b x) ^ 2) -
            (a : ℝ) * (∫ x in F, (u a x - u b x) ^ 2) ≤ 0 := by
        have h1 : ((a : ℝ) - (b : ℝ)) * (∫ x in F, (u b x) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hab))
            (setIntegral_nonneg hF fun _ _ ↦ sq_nonneg _)
        have h2 : 0 ≤ (a : ℝ) * (∫ x in F, (u a x - u b x) ^ 2) :=
          mul_nonneg (Nat.cast_nonneg a) (setIntegral_nonneg hF fun _ _ ↦ sq_nonneg _)
        linarith
      have hf_comb :
          (∫ x, u b x * f x) + (∫ x, u a x * f x) - 2 * (∫ x, u b x * f x) =
          ∫ x, (u a x - u b x) * f x := by
        have hia : Integrable (fun x ↦ u a x * f x) volume := (hu_mem a).integrable_mul hf_mem
        have hib : Integrable (fun x ↦ u b x * f x) volume := (hu_mem b).integrable_mul hf_mem
        have hpt : (fun x ↦ (u a x - u b x) * f x) = fun x ↦ u a x * f x - u b x * f x :=
          funext fun x ↦ by ring
        rw [hpt, integral_sub hia hib]
        ring
      have hle_diff :
          lam * ‖(WithLp.ofLp (z b - z a).1).fst‖ ^ 2 +
            ‖(WithLp.ofLp (z b - z a).1).snd‖ ^ 2 ≤
          ∫ x, (u a x - u b x) * f x := by
        have h1 : lam * ⟪(WithLp.ofLp (z b).1).fst, (WithLp.ofLp (z b).1).fst⟫ +
            ⟪(WithLp.ofLp (z b).1).snd, (WithLp.ofLp (z b).1).snd⟫ =
            (∫ x, u b x * f x) - (b : ℝ) * (∫ x in F, (u b x) ^ 2) := eq_sub_of_add_eq hvb
        have h2 : lam * ⟪(WithLp.ofLp (z a).1).fst, (WithLp.ofLp (z a).1).fst⟫ +
            ⟪(WithLp.ofLp (z a).1).snd, (WithLp.ofLp (z a).1).snd⟫ =
            (∫ x, u a x * f x) - (a : ℝ) * (∫ x in F, (u a x) ^ 2) := eq_sub_of_add_eq hva
        have h3 : lam * ⟪(WithLp.ofLp (z a).1).fst, (WithLp.ofLp (z b).1).fst⟫ +
            ⟪(WithLp.ofLp (z a).1).snd, (WithLp.ofLp (z b).1).snd⟫ =
            (∫ x, u b x * f x) - (a : ℝ) * (∫ x in F, u b x * u a x) := eq_sub_of_add_eq hvab
        rw [hdiff_val]
        calc lam * ⟪(WithLp.ofLp (z b).1).fst, (WithLp.ofLp (z b).1).fst⟫ +
              ⟪(WithLp.ofLp (z b).1).snd, (WithLp.ofLp (z b).1).snd⟫ +
              (lam * ⟪(WithLp.ofLp (z a).1).fst, (WithLp.ofLp (z a).1).fst⟫ +
                ⟪(WithLp.ofLp (z a).1).snd, (WithLp.ofLp (z a).1).snd⟫) -
              2 * (lam * ⟪(WithLp.ofLp (z a).1).fst, (WithLp.ofLp (z b).1).fst⟫ +
                ⟪(WithLp.ofLp (z a).1).snd, (WithLp.ofLp (z b).1).snd⟫)
            = ((∫ x, u b x * f x) - (b : ℝ) * (∫ x in F, (u b x) ^ 2)) +
                ((∫ x, u a x * f x) - (a : ℝ) * (∫ x in F, (u a x) ^ 2)) -
                2 * ((∫ x, u b x * f x) - (a : ℝ) * (∫ x in F, u b x * u a x)) := by
                rw [h1, h2, h3]
          _ = ((∫ x, u b x * f x) + (∫ x, u a x * f x) - 2 * (∫ x, u b x * f x)) +
                (-((b : ℝ) * (∫ x in F, (u b x) ^ 2)) - (a : ℝ) * (∫ x in F, (u a x) ^ 2) +
                  2 * ((a : ℝ) * (∫ x in F, u b x * u a x))) := by ring
          _ = (∫ x, (u a x - u b x) * f x) +
                (((a : ℝ) - (b : ℝ)) * (∫ x in F, (u b x) ^ 2) -
                  (a : ℝ) * (∫ x in F, (u a x - u b x) ^ 2)) := by
                rw [hf_comb, hF_comb]
          _ ≤ ∫ x, (u a x - u b x) * f x := add_le_of_nonpos_right hF_nonpos
      have hdist_f := hN a b ha hb
      have hnorm_sq : ‖z b - z a‖ ^ 2 =
          ‖(WithLp.ofLp (z b - z a).1).fst‖ ^ 2 +
            ‖(WithLp.ofLp (z b - z a).1).snd‖ ^ 2 := by
        change ‖(z b - z a).1‖ ^ 2 = _
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      have h_c0_le : c0 * ‖z b - z a‖ ^ 2 ≤
          lam * ‖(WithLp.ofLp (z b - z a).1).fst‖ ^ 2 +
            ‖(WithLp.ofLp (z b - z a).1).snd‖ ^ 2 := by
        rw [hnorm_sq, mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _))
      have hsq_lt : ‖z b - z a‖ ^ 2 < ε ^ 2 := by
        have hmul_lt : c0 * ‖z b - z a‖ ^ 2 < c0 * ε ^ 2 :=
          h_c0_le.trans_lt (hle_diff.trans_lt ((le_abs_self _).trans_lt hdist_f))
        exact lt_of_mul_lt_mul_left hmul_lt hc0.le
      rw [dist_comm, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
    rcases le_total m n with hmn | hnm
    · exact hmn_bound m n hmn hm hn
    · rw [dist_comm]
      exact hmn_bound n m hnm hn hm
  obtain ⟨z_inf, hz_tend⟩ := cauchySeq_tendsto_of_complete hz_cauchy
  have hcont_fst : Continuous (fun w : ↥(dirichletFormSpace hadm Set.univ) ↦
      (WithLp.ofLp w.1).fst) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst).comp continuous_subtype_val
  have hcont_snd : Continuous (fun w : ↥(dirichletFormSpace hadm Set.univ) ↦
      (WithLp.ofLp w.1).snd) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd).comp continuous_subtype_val
  have hf_tend : Tendsto (fun n ↦ (WithLp.ofLp (z n).1).fst) atTop
      (nhds (WithLp.ofLp z_inf.1).fst) := (hcont_fst.tendsto z_inf).comp hz_tend
  have hs_tend : Tendsto (fun n ↦ (WithLp.ofLp (z n).1).snd) atTop
      (nhds (WithLp.ofLp z_inf.1).snd) := (hcont_snd.tendsto z_inf).comp hz_tend
  have hu_lp_tend : Tendsto (fun n ↦ (WithLp.ofLp (z n).1).fst) atTop
      (nhds (hu_inf_mem.toLp u_inf)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsq_lim : Tendsto (fun n ↦ ∫ x, (u n x - u_inf x) ^ 2) atTop (nhds 0) := by
      have h0_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) volume :=
        integrable_zero _ _ _
      have hlim : Tendsto (fun n ↦ ∫ x, (u n x - u_inf x) ^ 2) atTop
          (nhds (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) :=
        tendsto_integral_of_dominated_convergence
          (fun x ↦ (u 0 x) ^ 2)
          (fun n ↦ (((hu_meas n).sub hu_inf_meas).pow_const 2).aestronglyMeasurable)
          ((memLp_two_iff_integrable_sq hu0_mem.aestronglyMeasurable).mp hu0_mem)
          (fun n ↦ ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h1 : 0 ≤ u n x - u_inf x := sub_nonneg.mpr (hu_inf_le n x)
            have h2 : u n x - u_inf x ≤ u 0 x := by
              linarith [hu_anti (Nat.zero_le n) x, hu_inf_nn x]
            exact pow_le_pow_left₀ h1 h2 2)
          (ae_of_all _ fun x ↦ by
            simpa only [sub_self, zero_pow two_ne_zero] using
              ((hu_tend x).sub_const (u_inf x)).pow 2)
      simpa only [integral_zero] using hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq_lim) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hN_n := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hN_n
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have hnorm_eq : ‖(WithLp.ofLp (z n).1).fst - hu_inf_mem.toLp u_inf‖ ^ 2 =
        ∫ x, (u n x - u_inf x) ^ 2 := by
      rw [dirichletL2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (WithLp.ofLp (z n).1).fst (hu_inf_mem.toLp u_inf),
        hz_fst_ae n, MemLp.coeFn_toLp hu_inf_mem] with x hx_sub hx_zn hx_inf
      rw [hx_sub, Pi.sub_apply, hx_zn, hx_inf]
    rwa [hnorm_eq]
  have hfst_eq : (WithLp.ofLp z_inf.1).fst = hu_inf_mem.toLp u_inf :=
    tendsto_nhds_unique hf_tend hu_lp_tend
  have hz_inf_ae :
      ((WithLp.ofLp z_inf.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] u_inf := by
    rw [hfst_eq]
    exact MemLp.coeFn_toLp hu_inf_mem
  refine ⟨hu_inf_nn, hu_inf_le, hu_inf_meas, hu_inf_mem, z_inf.1, z_inf.2, hz_inf_ae,
    hu_inf_F_zero, fun v hv_F ↦ ?_⟩
  have hvar_eq : ∀ n : ℕ,
      lam * ⟪(WithLp.ofLp (z n).1).fst, (WithLp.ofLp v.1).fst⟫ +
        ⟪(WithLp.ofLp (z n).1).snd, (WithLp.ofLp v.1).snd⟫ =
        ∫ x, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := fun n ↦ by
    have h0 :
        ∫ x in F, ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * u n x = 0 := by
      have h_ae : (fun x ↦ ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * u n x)
          =ᵐ[volume.restrict F] 0 := by
        filter_upwards [(ae_restrict_iff' hF).mpr hv_F] with x hx
        change ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * u n x = 0
        rw [hx, zero_mul]
      exact integral_eq_zero_of_ae h_ae
    have hvn := hz_var n v
    rw [h0, mul_zero, add_zero] at hvn
    exact hvn
  have hlim_lhs : Tendsto (fun n : ℕ ↦
        lam * ⟪(WithLp.ofLp (z n).1).fst, (WithLp.ofLp v.1).fst⟫ +
          ⟪(WithLp.ofLp (z n).1).snd, (WithLp.ofLp v.1).snd⟫) atTop
      (nhds (lam * ⟪(WithLp.ofLp z_inf.1).fst, (WithLp.ofLp v.1).fst⟫ +
        ⟪(WithLp.ofLp z_inf.1).snd, (WithLp.ofLp v.1).snd⟫)) := by
    have h1 := (Tendsto.inner (𝕜 := ℝ) hf_tend
      (tendsto_const_nhds (x := (WithLp.ofLp v.1).fst))).const_mul lam
    have h2 := Tendsto.inner (𝕜 := ℝ) hs_tend
      (tendsto_const_nhds (x := (WithLp.ofLp v.1).snd))
    exact h1.add h2
  exact tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.congr fun n ↦ (hvar_eq n).symm)

private lemma penalized_limit_ae_le_openResolvent
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_mem : MemLp f 2 volume) :
    (fun x ↦ ⨅ n : ℕ, penalizedResolvent hadm
      {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} lam (n : ℝ) f x)
      ≤ᵐ[volume] openResolvent hadm Kᶜ lam f := by
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε}
  have hF : MeasurableSet F := (measurableSet_infDist_le K ε).2
  obtain ⟨_, _, _, _, z_inf, hz_inf_mem, hz_inf_ae, hu_inf_F_zero, hz_inf_var⟩ :=
    penalized_variational_limit hadm hF hlam hf_meas hM hf_bdd hf_nn hf_mem
  let r : EuclideanSpace ℝ (Fin d) → ℝ := openResolvent hadm Kᶜ lam f
  obtain ⟨hr_mem, hr_eq⟩ := openResolvent_memLp_and_eq_dirichletResolvent
    hadm hK.isOpen_compl hlam hf_meas hM hf_bdd hf_mem
  obtain ⟨zr, hzr_fst, hzr_var⟩ := dirichletGenerator_resolvent_variational hadm
    hK.isOpen_compl hlam (restrictDirichletL2 hK.isOpen_compl.measurableSet (hf_mem.toLp f))
  have hzr_lp : (WithLp.ofLp zr.1).fst = hr_mem.toLp r := by
    have h1 : (dirichletFormFst hadm Kᶜ zr : ↥(dirichletL2Submodule d Kᶜ)) =
        ⟨hr_mem.toLp r, _⟩ :=
      hzr_fst.trans hr_eq.symm
    exact congrArg Subtype.val h1
  have hzr_ae :
      ((WithLp.ofLp zr.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] r := by
    rw [hzr_lp]
    exact MemLp.coeFn_toLp hr_mem
  have hzr_nn : 0 ≤ (WithLp.ofLp zr.1).fst := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hzr_ae] with x hxr
    rw [hxr]
    exact openResolvent_nonneg hadm Kᶜ lam hf_nn x
  have hzr_univ : zr.1 ∈ dirichletFormSpace hadm Set.univ :=
    dirichletFormSpace_mono_domain hadm (Set.subset_univ Kᶜ) zr.2
  obtain ⟨w, hw_univ, hw_ae⟩ := mem_dirichletFormSpace_posPart_sub
    hadm hz_inf_mem zr.2 hzr_nn
  have hw_F_zero : ∀ᵐ x ∂volume, x ∈ F →
      ((WithLp.ofLp w).fst : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    filter_upwards [hw_ae, hz_inf_ae, hzr_ae, hu_inf_F_zero] with x hwx hzx hrx hxF0 hxF
    have hzx0 : ((WithLp.ofLp z_inf).fst : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      hzx.trans (hxF0 hxF)
    have hr_nn : 0 ≤ ((WithLp.ofLp zr.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [hrx]; exact openResolvent_nonneg hadm Kᶜ lam hf_nn x
    rw [hwx, hzx0, zero_sub, max_eq_right (neg_nonpos.mpr hr_nn)]
  have hw_Kc : w ∈ dirichletFormSpace hadm Kᶜ :=
    mem_dirichletFormSpace_compl_of_ae_zero_neighborhood hadm hK hε hw_univ hw_F_zero
  have h_eq1 := hz_inf_var ⟨w, hw_univ⟩ hw_F_zero
  have h_eq2 : lam * ⟪(WithLp.ofLp zr.1).fst, (WithLp.ofLp w).fst⟫ +
      ⟪(WithLp.ofLp zr.1).snd, (WithLp.ofLp w).snd⟫ =
      ∫ x, ((WithLp.ofLp w).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := by
    have hv := hzr_var ⟨w, hw_Kc⟩
    have hlhs : ⟪dirichletFormFst hadm Kᶜ ⟨w, hw_Kc⟩, dirichletFormFst hadm Kᶜ zr⟫ =
        ⟪(WithLp.ofLp zr.1).fst, (WithLp.ofLp w).fst⟫ := by
      rw [real_inner_comm]
      rfl
    have hsnd : ⟪(WithLp.ofLp w).snd, (WithLp.ofLp zr.1).snd⟫ =
        ⟪(WithLp.ofLp zr.1).snd, (WithLp.ofLp w).snd⟫ :=
      real_inner_comm _ _
    have hmem_Kc := (mem_dirichletL2Submodule_iff d Kᶜ).mp
      (dirichletFormFst hadm Kᶜ ⟨w, hw_Kc⟩).2
    have hrhs : ⟪dirichletFormFst hadm Kᶜ ⟨w, hw_Kc⟩,
          restrictDirichletL2 hK.isOpen_compl.measurableSet (hf_mem.toLp f)⟫ =
        ∫ x, ((WithLp.ofLp w).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * f x := by
      change ⟪(WithLp.ofLp w).fst,
        (restrictDirichletL2 hK.isOpen_compl.measurableSet (hf_mem.toLp f)).1⟫ = _
      rw [dirichletL2_inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [restrictDirichletL2_ae hK.isOpen_compl.measurableSet (hf_mem.toLp f),
        MemLp.coeFn_toLp hf_mem, hmem_Kc] with x hx1 hx2 hxK
      rw [hx1]
      by_cases hx : x ∈ Kᶜ
      · rw [Set.indicator_of_mem hx, hx2]
      · have hw0 : ((WithLp.ofLp w).fst : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := hxK hx
        change ((WithLp.ofLp w).fst : EuclideanSpace ℝ (Fin d) → ℝ) x * _ = _
        rw [hw0, zero_mul, zero_mul]
    rw [hlhs, hsnd, hrhs] at hv
    exact hv
  have hdiff_eq :
      lam * ⟪(WithLp.ofLp z_inf).fst - (WithLp.ofLp zr.1).fst, (WithLp.ofLp w).fst⟫ +
        ⟪(WithLp.ofLp z_inf).snd - (WithLp.ofLp zr.1).snd, (WithLp.ofLp w).snd⟫ = 0 := by
    rw [inner_sub_left, inner_sub_left]
    linarith [h_eq1, h_eq2]
  have h_inn : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b ↦ mul_comm b a
  have hfst_le : ‖(WithLp.ofLp w).fst‖ ^ 2 ≤
      ⟪(WithLp.ofLp z_inf).fst - (WithLp.ofLp zr.1).fst, (WithLp.ofLp w).fst⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    simp_rw [h_inn]
    refine integral_mono_ae
      ((Lp.memLp (WithLp.ofLp w).fst).integrable_mul (Lp.memLp (WithLp.ofLp w).fst))
      ((Lp.memLp ((WithLp.ofLp z_inf).fst - (WithLp.ofLp zr.1).fst)).integrable_mul
        (Lp.memLp (WithLp.ofLp w).fst)) ?_
    filter_upwards [hw_ae, Lp.coeFn_sub (WithLp.ofLp z_inf).fst (WithLp.ofLp zr.1).fst]
      with x hwx hx_sub
    rw [hx_sub, Pi.sub_apply, hwx, ← sq]
    simpa only [sub_zero, max_eq_right (le_refl (0 : ℝ)), mul_comm] using
      posPart_sub_mul_le ((WithLp.ofLp z_inf).fst x - (WithLp.ofLp zr.1).fst x) 0
  have hdiff_mem : z_inf - zr.1 ∈ dirichletFormSpace hadm Set.univ :=
    (dirichletFormSpace hadm Set.univ).sub_mem hz_inf_mem hzr_univ
  have hsnd_diff_ae := dirichletFormSpace_snd_ae_eq_sub hadm hdiff_mem
  have hsnd_w_ae := dirichletFormSpace_snd_ae_eq_sub hadm hw_univ
  have hw_ae1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hw_ae)
  have hw_ae2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hw_ae)
  have hsub_ae1 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae
      (Lp.coeFn_sub (WithLp.ofLp z_inf).fst (WithLp.ofLp zr.1).fst))
  have hsub_ae2 := (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
    ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae
      (Lp.coeFn_sub (WithLp.ofLp z_inf).fst (WithLp.ofLp zr.1).fst))
  have hsnd_le : ‖(WithLp.ofLp w).snd‖ ^ 2 ≤
      ⟪(WithLp.ofLp z_inf).snd - (WithLp.ofLp zr.1).snd, (WithLp.ofLp w).snd⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    simp_rw [h_inn]
    refine integral_mono_ae
      ((Lp.memLp (WithLp.ofLp w).snd).integrable_mul (Lp.memLp (WithLp.ofLp w).snd))
      ((Lp.memLp ((WithLp.ofLp z_inf).snd - (WithLp.ofLp zr.1).snd)).integrable_mul
        (Lp.memLp (WithLp.ofLp w).snd)) ?_
    filter_upwards [Lp.coeFn_sub (WithLp.ofLp z_inf).snd (WithLp.ofLp zr.1).snd,
      hsnd_diff_ae, hsnd_w_ae, hw_ae1, hw_ae2, hsub_ae1, hsub_ae2]
      with q hq_lp hq_diff hq_w hqw1 hqw2 hqs1 hqs2
    have hdiff_fst : (WithLp.ofLp (z_inf - zr.1)).fst =
        (WithLp.ofLp z_inf).fst - (WithLp.ofLp zr.1).fst := rfl
    have hdiff_snd : (WithLp.ofLp (z_inf - zr.1)).snd =
        (WithLp.ofLp z_inf).snd - (WithLp.ofLp zr.1).snd := rfl
    rw [← hdiff_snd, hq_diff, hdiff_fst, hqs1, hqs2, hq_w, hqw1, hqw2, ← sq]
    simp_rw [Pi.sub_apply]
    simpa only [mul_comm] using posPart_sub_mul_le
      ((WithLp.ofLp z_inf).fst q.1 - (WithLp.ofLp zr.1).fst q.1)
      ((WithLp.ofLp z_inf).fst q.2 - (WithLp.ofLp zr.1).fst q.2)
  have hnorm_zero : ‖(WithLp.ofLp w).fst‖ = 0 := by
    have h_le0 : lam * ‖(WithLp.ofLp w).fst‖ ^ 2 + ‖(WithLp.ofLp w).snd‖ ^ 2 ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left hfst_le hlam.le
      linarith
    have hsq0 : ‖(WithLp.ofLp w).fst‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(WithLp.ofLp w).fst‖, sq_nonneg ‖(WithLp.ofLp w).snd‖]
    exact sq_eq_zero_iff.mp hsq0
  have hw_lp_zero : (WithLp.ofLp w).fst = 0 := norm_eq_zero.mp hnorm_zero
  have hw_zero_ae : ((WithLp.ofLp w).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    rw [hw_lp_zero]
    exact Lp.coeFn_zero ℝ 2 volume
  filter_upwards [hw_zero_ae, hw_ae, hz_inf_ae, hzr_ae] with x hx0 hwx hzx hrx
  have hmax0 : max ((⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) f x) - r x) 0 = 0 := by
    rw [← hzx, ← hrx, ← hwx, hx0]; rfl
  exact sub_nonpos.mp (le_trans (le_max_left _ _) hmax0.le)

private lemma penalized_limit_remainder_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) (hf_nn : ∀ z, 0 ≤ f z)
    (y : EuclideanSpace ℝ (Fin d)) :
    let u_inf : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) f x
    (∀ x, 0 ≤ u_inf x) ∧
    Measurable u_inf ∧
    (∀ x, |u_inf x| ≤ M / lam) ∧
    u_inf y ≤ s * M + Real.exp (-(lam * s)) * pointwiseSemigroup hadm s u_inf y := by
  intro u_inf
  let u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ penalizedResolvent hadm F lam (n : ℝ) f
  have hu_nn : ∀ n x, 0 ≤ u n x := fun n x ↦
    penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg n) hf_nn x
  have hu_anti : ∀ {m n : ℕ}, m ≤ n → ∀ x, u n x ≤ u m x := fun {m n} hmn x ↦
    penalizedResolvent_antitone_c hadm hF hlam (Nat.cast_nonneg m)
      (Nat.cast_le.mpr hmn) hf_meas hM hf_bdd hf_nn x
  have hu_meas : ∀ n : ℕ, Measurable (u n) := fun n ↦
    measurable_penalizedResolvent hadm hF hlam (Nat.cast_nonneg n) hf_meas hM hf_bdd
  have hu_bdd : ∀ n x, |u n x| ≤ M / lam := fun n x ↦
    abs_penalizedResolvent_le hadm hF hlam (Nat.cast_nonneg n) hf_meas hM hf_bdd x
  have hu_inf_nn : ∀ x, 0 ≤ u_inf x := fun x ↦ le_ciInf fun n ↦ hu_nn n x
  have hu_inf_le : ∀ n x, u_inf x ≤ u n x := fun n x ↦
    ciInf_le ⟨0, Set.forall_mem_range.mpr fun m ↦ hu_nn m x⟩ n
  have hu_tend : ∀ x, Tendsto (fun n : ℕ ↦ u n x) atTop (nhds (u_inf x)) := fun x ↦
    tendsto_atTop_ciInf (fun _ _ hmn ↦ hu_anti hmn x)
      ⟨0, Set.forall_mem_range.mpr fun m ↦ hu_nn m x⟩
  have hu_inf_meas : Measurable u_inf := by
    refine measurable_of_tendsto_metrizable hu_meas ?_
    rw [tendsto_pi_nhds]; exact hu_tend
  have hu_inf_bdd : ∀ x, |u_inf x| ≤ M / lam := fun x ↦ by
    rw [abs_of_nonneg (hu_inf_nn x)]
    exact (hu_inf_le 0 x).trans (le_trans (le_abs_self _) (hu_bdd 0 x))
  refine ⟨hu_inf_nn, hu_inf_meas, hu_inf_bdd, ?_⟩
  have hn_bound : ∀ n : ℕ,
      u_inf y ≤ s * M + Real.exp (-(lam * s)) * pointwiseSemigroup hadm s (u n) y := by
    intro n
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - (n : ℝ) * F.indicator (u n) x
    have hg_meas : Measurable g := hf_meas.sub (((hu_meas n).indicator hF).const_mul (n : ℝ))
    let Mg : ℝ := M + (n : ℝ) * (M / lam)
    have hMg : 0 ≤ Mg := by positivity
    have hg_bdd : ∀ x, |g x| ≤ Mg := fun x ↦ by
      refine (abs_sub _ _).trans (add_le_add (hf_bdd x) ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      by_cases hx : x ∈ F
      · rw [Set.indicator_of_mem hx]; exact hu_bdd n x
      · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
    have hg_le_M : ∀ x, g x ≤ M := fun x ↦ by
      have hsub : g x ≤ f x := by
        dsimp only [g]
        linarith [mul_nonneg (Nat.cast_nonneg n)
          (Set.indicator_nonneg (s := F) (fun z _ ↦ hu_nn n z) x)]
      exact hsub.trans ((le_abs_self _).trans (hf_bdd x))
    have hrem := pointwiseResolvent_remainder hadm hlam hs hg_meas hMg hg_bdd y
    have h_eq_un : pointwiseResolvent hadm lam g y = u n y :=
      (penalizedResolvent_eq_pointwiseResolvent_sub hadm hF hlam (Nat.cast_nonneg n)
        hf_meas hM hf_bdd y).symm
    have h_eq_pr : pointwiseResolvent hadm lam g = u n := funext fun x ↦
      (penalizedResolvent_eq_pointwiseResolvent_sub hadm hF hlam (Nat.cast_nonneg n)
        hf_meas hM hf_bdd x).symm
    rw [h_eq_un, h_eq_pr] at hrem
    have hIoc_le : ∫ τ in Ioc (0 : ℝ) s,
        Real.exp (-(lam * τ)) * pointwiseSemigroup hadm τ g y ≤ s * M := by
      have hint1 : IntegrableOn (fun τ : ℝ ↦
          Real.exp (-(lam * τ)) * pointwiseSemigroup hadm τ g y) (Ioc 0 s) volume :=
        (integrableOn_exp_pointwiseSemigroup hadm hlam hg_meas hMg hg_bdd y).mono_set
          Ioc_subset_Ioi_self
      have hint2 : IntegrableOn (fun _ : ℝ ↦ M) (Ioc (0 : ℝ) s) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      calc ∫ τ in Ioc (0 : ℝ) s,
            Real.exp (-(lam * τ)) * pointwiseSemigroup hadm τ g y
          ≤ ∫ _ in Ioc (0 : ℝ) s, M := by
            refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun τ hτ ↦ ?_
            have hsem_le : pointwiseSemigroup hadm τ g y ≤ M := by
              have h1 := pCan_mul_integrable hadm hτ.1 y hg_meas hg_bdd
              have h2 := (pCan_integrable hadm hτ.1 y).mul_const M
              calc pointwiseSemigroup hadm τ g y
                  ≤ ∫ z, pCan hadm τ y z * M :=
                    integral_mono h1 h2 fun z ↦
                      mul_le_mul_of_nonneg_left (hg_le_M z) (pCan_nonneg hadm τ y z)
                _ = M := by rw [integral_mul_const, integral_pCan_eq_one hadm hτ.1 y, one_mul]
            have hexp_le : Real.exp (-(lam * τ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hτ.1.le))
            exact (mul_le_mul_of_nonneg_left hsem_le (Real.exp_nonneg _)).trans
              (mul_le_of_le_one_left hM hexp_le)
        _ = s * M := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hs.le, sub_zero, smul_eq_mul]
    have hu_le := hu_inf_le n y
    linarith
  have hsem_tend : Tendsto (fun n : ℕ ↦ pointwiseSemigroup hadm s (u n) y) atTop
      (nhds (pointwiseSemigroup hadm s u_inf y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ pCan hadm s y z * (M / lam))
      (fun n ↦ (((measurable_pCan hadm).comp ((measurable_const (a := s)).prodMk
        ((measurable_const (a := y)).prodMk measurable_id))).mul
        (hu_meas n)).aestronglyMeasurable)
      ((pCan_integrable hadm hs y).mul_const (M / lam))
      (fun n ↦ ae_of_all _ fun z ↦ ?_)
      (ae_of_all _ fun z ↦ (hu_tend z).const_mul (pCan hadm s y z))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm s y z)]
    exact mul_le_mul_of_nonneg_left (hu_bdd n z) (pCan_nonneg hadm s y z)
  have hrhs_tend : Tendsto (fun n : ℕ ↦
        s * M + Real.exp (-(lam * s)) * pointwiseSemigroup hadm s (u n) y) atTop
      (nhds (s * M + Real.exp (-(lam * s)) * pointwiseSemigroup hadm s u_inf y)) :=
    tendsto_const_nhds.add (hsem_tend.const_mul _)
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall hn_bound)

lemma penalized_limit_le_openResolvent
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_mem : MemLp f 2 volume)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Kᶜ) :
    ⨅ n : ℕ, penalizedResolvent hadm
        {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} lam (n : ℝ) f y ≤
      openResolvent hadm Kᶜ lam f y := by
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε}
  have hF : MeasurableSet F := (measurableSet_infDist_le K ε).2
  let u_inf : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) f x
  let r : EuclideanSpace ℝ (Fin d) → ℝ := openResolvent hadm Kᶜ lam f
  have hae_le := penalized_limit_ae_le_openResolvent hadm hK hε hlam hf_meas hM hf_bdd hf_nn hf_mem
  have hs_r_bound : ∀ s > 0,
      u_inf y ≤ s * M + Real.exp (-(lam * s)) * pointwiseSemigroup hadm s r y := by
    intro s hs
    obtain ⟨_, hu_inf_meas, hu_inf_bdd, hs_bound⟩ :=
      penalized_limit_remainder_le hadm hF hlam hs hf_meas hM hf_bdd hf_nn y
    have hmono : pointwiseSemigroup hadm s u_inf y ≤ pointwiseSemigroup hadm s r y := by
      refine integral_mono_ae
        (pCan_mul_integrable hadm hs y hu_inf_meas hu_inf_bdd)
        (pCan_mul_integrable hadm hs y (measurable_openResolvent hadm Kᶜ lam hf_meas)
          (abs_openResolvent_le hadm hK.isOpen_compl hlam hf_meas hM hf_bdd)) ?_
      filter_upwards [hae_le] with z hz
      exact mul_le_mul_of_nonneg_left hz (pCan_nonneg hadm s y z)
    exact hs_bound.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _)) _)
  have hcont_r : ContinuousAt r y :=
    (continuousOn_openResolvent hadm hK.isOpen_compl hlam hf_meas hM hf_bdd y hy).continuousAt
      (hK.isOpen_compl.mem_nhds hy)
  have hr_tend : Tendsto (fun s : ℝ ↦ pointwiseSemigroup hadm s r y)
      (nhdsWithin 0 (Ioi 0)) (nhds (r y)) :=
    tendsto_integral_pCan_mul_of_continuousAt hadm
      (measurable_openResolvent hadm Kᶜ lam hf_meas)
      (abs_openResolvent_le hadm hK.isOpen_compl hlam hf_meas hM hf_bdd) hcont_r
  have hexp_tend : Tendsto (fun s : ℝ ↦ Real.exp (-(lam * s)))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-(lam * s))) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
    simpa only [mul_zero, neg_zero, Real.exp_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hsM_tend : Tendsto (fun s : ℝ ↦ s * M) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [id_eq, zero_mul] using
      ((continuous_id.mul_const M).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_lim : Tendsto (fun s : ℝ ↦
        s * M + Real.exp (-(lam * s)) * pointwiseSemigroup hadm s r y)
      (nhdsWithin 0 (Ioi 0)) (nhds (r y)) := by
    simpa only [zero_add, one_mul] using hsM_tend.add (hexp_tend.mul hr_tend)
  exact ge_of_tendsto hrhs_lim (eventually_nhdsWithin_of_forall fun s hs ↦ hs_r_bound s hs)

lemma penalized_limit_eq_zero_of_compl
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_nn : ∀ z, 0 ≤ f z) (hf_mem : MemLp f 2 volume)
    (hf_zero : ∀ z ∈ Kᶜ, f z = 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    ⨅ n : ℕ, penalizedResolvent hadm
        {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} lam (n : ℝ) f y = 0 := by
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε}
  have hF : MeasurableSet F := (measurableSet_infDist_le K ε).2
  let u_inf : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) f x
  have hu_inf_nn : ∀ x, 0 ≤ u_inf x := fun x ↦
    le_ciInf fun n ↦ penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg n) hf_nn x
  have hr_zero : openResolvent hadm Kᶜ lam f = 0 := by
    ext x
    have hdef : openResolvent hadm Kᶜ lam f x =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * ∫ z, pDCan hadm Kᶜ t x z * f z := rfl
    rw [hdef, Pi.zero_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hz : ∀ z, pDCan hadm Kᶜ t x z * f z = 0 := fun z ↦ by
      by_cases hz_mem : z ∈ Kᶜ
      · rw [hf_zero z hz_mem, mul_zero]
      · rw [pDCan_eq_zero_of_not_mem hadm hK.isOpen_compl ht.out (Or.inr hz_mem), zero_mul]
    simp_rw [hz, integral_zero, mul_zero]
  have hae_zero : u_inf =ᵐ[volume] 0 := by
    have hae_le := penalized_limit_ae_le_openResolvent hadm hK hε hlam
      hf_meas hM hf_bdd hf_nn hf_mem
    filter_upwards [hae_le] with x hx
    rw [hr_zero] at hx
    exact le_antisymm hx (hu_inf_nn x)
  have hs_le : ∀ s > 0, u_inf y ≤ s * M := by
    intro s hs
    have hsem0 : pointwiseSemigroup hadm s u_inf y = 0 := by
      have hsem_def : pointwiseSemigroup hadm s u_inf y = ∫ z, pCan hadm s y z * u_inf z := rfl
      rw [hsem_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_zero] with z hz
      rw [hz, Pi.zero_apply, mul_zero]
    have hs_bd := (penalized_limit_remainder_le hadm hF hlam hs hf_meas hM hf_bdd hf_nn y).2.2.2
    rw [hsem0, mul_zero, add_zero] at hs_bd
    exact hs_bd
  have hsM_tend : Tendsto (fun s : ℝ ↦ s * M) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [id_eq, zero_mul] using
      ((continuous_id.mul_const M).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_antisymm
    (ge_of_tendsto hsM_tend (eventually_nhdsWithin_of_forall fun s hs ↦ hs_le s hs))
    (hu_inf_nn y)

lemma penalized_limit_one_le_openResolvent_one
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Kᶜ) :
    ⨅ n : ℕ, penalizedResolvent hadm
        {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} lam (n : ℝ) 1 y ≤
      openResolvent hadm Kᶜ lam 1 y := by
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε}
  have hF : MeasurableSet F := (measurableSet_infDist_le K ε).2
  let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  let ψk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k z ↦ 1 - χ k z
  have hχ_meas : ∀ k : ℕ, Measurable (χ k) := fun k ↦
    measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hψ_meas : ∀ k : ℕ, Measurable (ψk k) := fun k ↦ measurable_const.sub (hχ_meas k)
  have hχ_nn : ∀ k z, 0 ≤ χ k z := fun k z ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hχ_le1 : ∀ k z, χ k z ≤ 1 := fun k z ↦ by
    dsimp only [χ]
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]; exact zero_le_one
  have hχ_bdd : ∀ k z, |χ k z| ≤ 1 := fun k z ↦ by
    rw [abs_of_nonneg (hχ_nn k z)]; exact hχ_le1 k z
  have hψ_nn : ∀ k z, 0 ≤ ψk k z := fun k z ↦ sub_nonneg.mpr (hχ_le1 k z)
  have hψ_bdd : ∀ k z, |ψk k z| ≤ 1 := fun k z ↦ by
    rw [abs_of_nonneg (hψ_nn k z)]; linarith [hχ_nn k z]
  have hχ_mem : ∀ k : ℕ, MemLp (χ k) 2 volume := fun k ↦
    memLp_indicator_const 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  have hk_bound : ∀ k : ℕ,
      (⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) 1 y) ≤
        openResolvent hadm Kᶜ lam 1 y + pointwiseResolvent hadm lam (ψk k) y := by
    intro k
    have hn_le : ∀ n : ℕ,
        (⨅ m : ℕ, penalizedResolvent hadm F lam (m : ℝ) 1 y) -
          pointwiseResolvent hadm lam (ψk k) y ≤
          penalizedResolvent hadm F lam (n : ℝ) (χ k) y := by
      intro n
      have h1_split : (1 : EuclideanSpace ℝ (Fin d) → ℝ) = fun z ↦ χ k z + ψk k z :=
        funext fun z ↦ by simp [ψk]
      have hadd := penalizedResolvent_add hadm hF hlam (Nat.cast_nonneg n)
        (hχ_meas k) zero_le_one (hχ_bdd k) (hψ_meas k) zero_le_one (hψ_bdd k) y
      rw [← h1_split] at hadd
      have hanti : penalizedResolvent hadm F lam (n : ℝ) (ψk k) y ≤
          pointwiseResolvent hadm lam (ψk k) y := by
        rw [← penalizedResolvent_zero hadm hF hlam (hψ_meas k) zero_le_one (hψ_bdd k) y]
        exact penalizedResolvent_antitone_c hadm hF hlam le_rfl (Nat.cast_nonneg n)
          (hψ_meas k) zero_le_one (hψ_bdd k) (hψ_nn k) y
      have hinf_le := ciInf_le ⟨0, Set.forall_mem_range.mpr fun m ↦
        penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg m) (fun _ ↦ zero_le_one) y⟩ n
      have hinf_le' : ⨅ m : ℕ, penalizedResolvent hadm F lam (m : ℝ) 1 y ≤
          penalizedResolvent hadm F lam (n : ℝ) 1 y := hinf_le
      linarith
    have hinf_chi : (⨅ m : ℕ, penalizedResolvent hadm F lam (m : ℝ) 1 y) -
          pointwiseResolvent hadm lam (ψk k) y ≤
        ⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) (χ k) y := le_ciInf hn_le
    have hchi_le : ⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) (χ k) y ≤
        openResolvent hadm Kᶜ lam (χ k) y :=
      penalized_limit_le_openResolvent hadm hK hε hlam (hχ_meas k) zero_le_one (hχ_bdd k)
        (hχ_nn k) (hχ_mem k) hy
    have hopen_le : openResolvent hadm Kᶜ lam (χ k) y ≤ openResolvent hadm Kᶜ lam 1 y :=
      openResolvent_mono hadm hK.isOpen_compl hlam (hχ_meas k) zero_le_one (hχ_bdd k)
        measurable_const zero_le_one (fun _ ↦ by norm_num) (hχ_le1 k) y
    linarith
  have hψ_pt : ∀ z : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k : ℕ ↦ ψk k z) atTop (nhds 0) := by
    intro z
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖z‖
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hk₀.trans_le (Nat.cast_le.mpr hk)
    dsimp only [ψk, χ]
    rw [Set.indicator_of_mem hz_ball, sub_self]
  have hres_tend :
      Tendsto (fun k : ℕ ↦ pointwiseResolvent hadm lam (ψk k) y) atTop (nhds 0) := by
    change Tendsto (fun k : ℕ ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * pointwiseSemigroup hadm t (ψk k) y)
      atTop (nhds 0)
    have hlim : Tendsto (fun k : ℕ ↦
          ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * pointwiseSemigroup hadm t (ψk k) y)
        atTop (nhds (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun t : ℝ ↦ Real.exp (-(lam * t)))
        (fun k ↦ (((measurable_const.mul measurable_id).neg.exp).mul
          ((measurable_pointwiseSemigroup hadm (hψ_meas k)).comp
            (measurable_id.prodMk measurable_const))).aestronglyMeasurable.restrict)
        (integrableOn_exp_Ioi_val hlam).1
        (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (abs_pointwiseSemigroup_le hadm ht y (hψ_meas k) zero_le_one (hψ_bdd k))
      · have hinner_tend : Tendsto (fun k : ℕ ↦ pointwiseSemigroup hadm t (ψk k) y)
            atTop (nhds 0) := by
          change Tendsto (fun k : ℕ ↦ ∫ z, pCan hadm t y z * ψk k z) atTop (nhds 0)
          have hin : Tendsto (fun k : ℕ ↦ ∫ z, pCan hadm t y z * ψk k z)
              atTop (nhds (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) :=
            tendsto_integral_of_dominated_convergence
              (fun z ↦ pCan hadm t y z)
              (fun k ↦ (((measurable_pCan hadm).comp ((measurable_const (a := t)).prodMk
                ((measurable_const (a := y)).prodMk measurable_id))).mul
                (hψ_meas k)).aestronglyMeasurable)
              (pCan_integrable hadm ht y)
              (fun k ↦ ae_of_all _ fun z ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t y z)]
                exact mul_le_of_le_one_right (pCan_nonneg hadm t y z) (hψ_bdd k z))
              (ae_of_all _ fun z ↦ by
                simpa only [mul_zero] using (hψ_pt z).const_mul (pCan hadm t y z))
          simpa only [integral_zero] using hin
        simpa only [mul_zero] using hinner_tend.const_mul (Real.exp (-(lam * t)))
    simpa only [integral_zero] using hlim
  have hrhs_tend : Tendsto (fun k : ℕ ↦
        openResolvent hadm Kᶜ lam 1 y + pointwiseResolvent hadm lam (ψk k) y)
      atTop (nhds (openResolvent hadm Kᶜ lam 1 y)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres_tend
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall hk_bound)

end PenalizedComparison

end ProbabilityTheory
