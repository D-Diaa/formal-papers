module

public import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
public import PaperLib.Analysis.StokesOseenExterior.PlanarOseen.Oseenlet

/-!
# Spatial Decay and Lamb's Matching Limits for the Planar Oseenlet

This module proves spatial decay at infinity (`cocompact`) and Lamb's pointwise and uniform
spherical small-Reynolds-number inner matching limits against the planar logarithmic Stokeslet
for the two-dimensional Oseenlet velocity tensor `TauCeti.PDE.oseenletVel2`.

## Main declarations

* `TauCeti.PDE.tendsto_oseenletVel2_cocompact`: spatial decay `oseenletVel2 ν U F x → 0` as
  `‖x‖ → +∞` (`cocompact`).
* `TauCeti.PDE.tendsto_oseenletVel2_lamb_matching`: Lamb's pointwise small-Reynolds-number inner
  matching limit against the planar logarithmic Stokeslet velocity tensor as `U → 0⁺`.
* `TauCeti.PDE.tendsto_sSup_sphere_oseenletVel2_lamb_matching`: Lamb's uniform spherical
  small-Reynolds-number inner matching limit over `Metric.sphere 0 a` as `U → 0⁺`.
-/

public section

noncomputable section

open Filter Set InnerProductSpace
open scoped Topology Real

/-! ### Spatial decay and Lamb's small-Reynolds-number inner matching for the planar Oseenlet -/

namespace TauCeti.PDE

section TwoDimOseenletAsymptotics

private lemma two_dim_lamb_vector_identity {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (x F : EuclideanSpace ℝ (Fin 2)) :
    (⟪x, F⟫_ℝ * ⟪e, x⟫_ℝ) • e + (⟪e, F⟫_ℝ * ⟪e, x⟫_ℝ) • x - (⟪e, x⟫_ℝ ^ 2) • F =
      ⟪x, F⟫_ℝ • x - (‖x‖ ^ 2) • (F - ⟪e, F⟫_ℝ • e) := by
  have he_sq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e
    rw [he, one_pow, Fin.sum_univ_two] at h
    simpa using h.symm
  have hx_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq x
  ext i
  fin_cases i
  · change ((⟪x, F⟫_ℝ * ⟪e, x⟫_ℝ) • e + (⟪e, F⟫_ℝ * ⟪e, x⟫_ℝ) • x - (⟪e, x⟫_ℝ ^ 2) • F) 0 =
        (⟪x, F⟫_ℝ • x - (‖x‖ ^ 2) • (F - ⟪e, F⟫_ℝ • e)) 0
    simp only [hx_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    linear_combination (-(x 1) ^ 2 * F 0 + x 0 * x 1 * F 1) * he_sq
  · change ((⟪x, F⟫_ℝ * ⟪e, x⟫_ℝ) • e + (⟪e, F⟫_ℝ * ⟪e, x⟫_ℝ) • x - (⟪e, x⟫_ℝ ^ 2) • F) 1 =
        (⟪x, F⟫_ℝ • x - (‖x‖ ^ 2) • (F - ⟪e, F⟫_ℝ • e)) 1
    simp only [hx_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    linear_combination (-(x 0) ^ 2 * F 1 + x 0 * x 1 * F 0) * he_sq

private def oseenCombCLM2 (U e F : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ‖U‖⁻¹ •
    (((innerSL ℝ F).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight e +
      ⟪e, F⟫_ℝ • ContinuousLinearMap.fst ℝ _ _ -
      ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight F) +
    (⟪e, F⟫_ℝ • ContinuousLinearMap.snd ℝ _ _).smulRight e

/-- Spatial decay `oseenletVel2 ν U F x → 0` as `‖x‖ → +∞` (`cocompact`). -/
theorem tendsto_oseenletVel2_cocompact {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (oseenletVel2 ν U F) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  set κ : ℝ := ‖U‖ / (2 * ν)
  have hκ_pos : 0 < κ := div_pos (norm_pos_iff.mpr hU) (by positivity)
  have hkr_top : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ κ * ‖x‖) (cocompact _) atTop :=
    tendsto_norm_cocompact_atTop.const_mul_atTop hκ_pos
  have hK0_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (⟪U, x⟫_ℝ / (2 * ν)) * Real.besselK 0 (κ * ‖x‖)) (cocompact _) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((PaperLib.Real.tendsto_exp_mul_besselK_atTop 0).comp hkr_top)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with x hx
    have hkr : 0 < κ * ‖x‖ := mul_pos hκ_pos hx
    rw [Function.comp_apply,
      Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.besselK_pos 0 hkr)).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.besselK_pos 0 hkr).le
    dsimp [κ]; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (real_inner_le_norm U x) (by positivity)
  have hG2_tend : Tendsto (oseenScalarKernel2 ν U) (cocompact _) (𝓝 0) := by
    have hm := hK0_tend.const_mul (2 * Real.pi * ν)⁻¹
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx
    rw [oseenScalarKernel2_of_ne_zero _ _ hx0]
    dsimp [κ]; rw [mul_div_right_comm]; ring
  have hW_tend : Tendsto (oseenAuxGrad2 ν U) (cocompact _) (𝓝 0) := by
    have hrad : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((1 - κ * ‖x‖ * Real.exp ⟪(2 * ν)⁻¹ • U, x⟫_ℝ * Real.besselK 1 (κ * ‖x‖)) / ‖x‖ ^ 2) • x)
        (cocompact _) (𝓝 0) := by
      have hmaj : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖x‖⁻¹ + κ * (Real.exp (κ * ‖x‖) * Real.besselK 1 (κ * ‖x‖))) (cocompact _) (𝓝 0) := by
        have h1 : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹) (cocompact _) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
        have h2 : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
            κ * (Real.exp (κ * ‖x‖) * Real.besselK 1 (κ * ‖x‖))) (cocompact _) (𝓝 0) := by
          simpa using ((PaperLib.Real.tendsto_exp_mul_besselK_atTop 1).comp hkr_top).const_mul κ
        simpa using h1.add h2
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with x hx
      have hkr : 0 < κ * ‖x‖ := mul_pos hκ_pos hx
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_sq]
      have htri : |1 - κ * ‖x‖ * Real.exp ⟪(2 * ν)⁻¹ • U, x⟫_ℝ * Real.besselK 1 (κ * ‖x‖)| ≤
          1 + κ * ‖x‖ * (Real.exp (κ * ‖x‖) * Real.besselK 1 (κ * ‖x‖)) := by
        have hpos : 0 ≤ κ * ‖x‖ * Real.exp ⟪(2 * ν)⁻¹ • U, x⟫_ℝ * Real.besselK 1 (κ * ‖x‖) :=
          mul_nonneg (mul_nonneg hkr.le (Real.exp_pos _).le) (Real.besselK_pos 1 hkr).le
        have hexp_le : Real.exp ⟪(2 * ν)⁻¹ • U, x⟫_ℝ ≤ Real.exp (κ * ‖x‖) := by
          rw [real_inner_smul_left]
          refine Real.exp_le_exp.mpr ?_
          dsimp [κ]
          calc (2 * ν)⁻¹ * ⟪U, x⟫_ℝ ≤ (2 * ν)⁻¹ * (‖U‖ * ‖x‖) :=
                mul_le_mul_of_nonneg_left (real_inner_le_norm U x) (by positivity)
            _ = ‖U‖ / (2 * ν) * ‖x‖ := by ring
        have hle2 : κ * ‖x‖ * Real.exp ⟪(2 * ν)⁻¹ • U, x⟫_ℝ * Real.besselK 1 (κ * ‖x‖) ≤
            κ * ‖x‖ * (Real.exp (κ * ‖x‖) * Real.besselK 1 (κ * ‖x‖)) := by
          rw [mul_assoc (κ * ‖x‖)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le (Real.besselK_pos 1 hkr).le) hkr.le
        exact (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg hpos]; linarith)
      calc _ ≤ (1 + κ * ‖x‖ * (Real.exp (κ * ‖x‖) * Real.besselK 1 (κ * ‖x‖))) / ‖x‖ ^ 2 * ‖x‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htri (sq_nonneg _)) hx.le
        _ = ‖x‖⁻¹ + κ * (Real.exp (κ * ‖x‖) * Real.besselK 1 (κ * ‖x‖)) := by
            field_simp [hx.ne']
    have hk_term : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Real.exp ⟪(2 * ν)⁻¹ • U, x⟫_ℝ * Real.besselK 0 (κ * ‖x‖)) • ((2 * ν)⁻¹ • U))
        (cocompact _) (𝓝 0) := by
      have hm := hK0_tend.smul_const ((2 * ν)⁻¹ • U)
      rw [zero_smul] at hm
      refine hm.congr fun x ↦ ?_
      simp [real_inner_smul_left, div_eq_inv_mul]
    have hcomb := (hrad.add hk_term).const_smul (-(2 * Real.pi)⁻¹)
    rw [add_zero, smul_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx
    simp [oseenAuxGrad2_def, hx0, κ]
  set e := ‖U‖⁻¹ • U
  let L := oseenCombCLM2 U e F
  have h1 : Tendsto (L ∘ fun x ↦ (oseenAuxGrad2 ν U x, oseenScalarKernel2 ν U x))
      (cocompact _) (𝓝 0) := by
    have h0 : L (0, 0) = 0 := map_zero L
    rw [← h0]
    exact (L.continuous.tendsto (0, 0)).comp (hW_tend.prodMk_nhds hG2_tend)
  refine h1.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx
  simp only [Function.comp_apply, L, oseenCombCLM2, oseenletVel2_def, hx0, ↓reduceIte,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, e]
  rw [real_inner_comm F (oseenAuxGrad2 ν U x),
    real_inner_comm (‖U‖⁻¹ • U) (oseenAuxGrad2 ν U x),
    mul_comm _ (oseenScalarKernel2 ν U x)]

private def oseenLambRadialErr (z : ℝ) : ℝ :=
  5 * |(1 - z * Real.besselK 1 z) / z| +
    |Real.besselK 0 z + Real.log (z / 2) + Real.eulerMascheroniConstant| +
    2 * z * Real.besselK 0 z + 3 * z

private lemma tendsto_oseenLambRadialErr_nhdsGT_zero :
    Tendsto oseenLambRadialErr (𝓝[>] 0) (𝓝 0) := by
  have hB : Tendsto (fun z : ℝ ↦ 5 * |(1 - z * Real.besselK 1 z) / z|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (PaperLib.Real.tendsto_one_sub_mul_besselK_one_div_nhdsGT_zero.abs).const_mul 5
  have hA : Tendsto (fun z : ℝ ↦
      |Real.besselK 0 z + Real.log (z / 2) + Real.eulerMascheroniConstant|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero.add_const
      Real.eulerMascheroniConstant
    rw [neg_add_cancel] at h1
    simpa using h1.abs
  have hK0 : Tendsto (fun z : ℝ ↦ 2 * z * Real.besselK 0 z) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ z * (Real.besselK 0 z + Real.log (z / 2))) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hid.mul PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero
    have h2 : Tendsto (fun z : ℝ ↦ 2 * (Real.log (z / 2) * (z / 2) ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hhalf : Tendsto (fun z : ℝ ↦ z / 2) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ (hz : 0 < _) ↦ half_pos hz⟩
      simpa using ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hhalf).const_mul 2
    have hsub := (h1.sub h2).const_mul 2
    rw [sub_zero, mul_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [Real.rpow_one]; ring
  have hz_tend : Tendsto (fun z : ℝ ↦ 3 * z) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.const_mul 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have htot := ((hB.add hA).add hK0).add hz_tend
  rw [add_zero, add_zero, add_zero] at htot
  exact htot.congr fun _ ↦ rfl

private lemma norm_oseenletVel2_lamb_diff_le {ν U : ℝ} (hν : 0 < ν) (hU : 0 < U)
    {e F x : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (hx : x ≠ 0)
    (hz_le : U * ‖x‖ / (2 * ν) ≤ 1 / 2) :
    ‖oseenletVel2 ν (U • e) F x -
        (4 * Real.pi * ν)⁻¹ •
          ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e) -
        (4 * Real.pi * ν)⁻¹ • ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x)‖ ≤
      (4 * Real.pi * ν)⁻¹ * ‖F‖ * oseenLambRadialErr (U * ‖x‖ / (2 * ν)) := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  set z : ℝ := U * r / (2 * ν)
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hUe_norm : ‖U • e‖ = U := by rw [norm_smul, Real.norm_of_nonneg hU.le, he, mul_one]
  have he_unit : ‖U • e‖⁻¹ • (U • e) = e := by
    rw [hUe_norm, smul_smul, inv_mul_cancel₀ hU.ne', one_smul]
  set ξ : ℝ := ⟪e, x⟫_ℝ / r
  have hξ_abs : |ξ| ≤ 1 := by
    dsimp [ξ]
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    simpa [he] using abs_real_inner_le_norm e x
  have hzt_abs : |z * ξ| ≤ 1 := by
    rw [abs_mul, abs_of_pos hz_pos]
    calc z * |ξ| ≤ (1 / 2) * 1 := mul_le_mul hz_le hξ_abs (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  set B : ℝ := (1 - z * Real.besselK 1 z) / z
  set A : ℝ := Real.besselK 0 z + Real.log (z / 2) + Real.eulerMascheroniConstant
  set E1 : ℝ := Real.exp (z * ξ) - 1
  set E2 : ℝ := Real.exp (z * ξ) - 1 - z * ξ
  set R1 : ℝ := B + ξ * (1 - z * Real.besselK 1 z) - (E2 / z) * (z * Real.besselK 1 z)
  set R2 : ℝ := A + E1 * Real.besselK 0 z
  set L : ℝ := Real.log (4 * ν / U) - Real.eulerMascheroniConstant - Real.log r
  have hlog_z2 : -Real.log (z / 2) - Real.eulerMascheroniConstant = L := by
    have hz2_eq : z / 2 = r / (4 * ν / U) := by
      dsimp [z]; field_simp [hU.ne', hν.ne']; ring
    rw [hz2_eq, Real.log_div hr.ne' (by positivity)]
    dsimp [L]; ring
  have hW_div_U : U⁻¹ • oseenAuxGrad2 ν (U • e) x =
      (4 * Real.pi * ν)⁻¹ • (((⟪e, x⟫_ℝ / r ^ 2) • x - L • e) -
        ((R1 / r) • x + R2 • e)) := by
    rw [oseenAuxGrad2_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim, hUe_norm]
    have hkx : ⟪(2 * ν)⁻¹ • (U • e), x⟫_ℝ = z * ξ := by
      rw [smul_smul, real_inner_smul_left]
      dsimp [z, ξ]; field_simp [hr.ne', hν.ne']
    have hkr : U / (2 * ν) * r = z := by dsimp [z]; ring
    change U⁻¹ • (-(2 * Real.pi)⁻¹) •
        (((1 - (U / (2 * ν)) * r * Real.exp ⟪(2 * ν)⁻¹ • (U • e), x⟫_ℝ *
            Real.besselK 1 ((U / (2 * ν)) * r)) / r ^ 2) • x +
          (Real.exp ⟪(2 * ν)⁻¹ • (U • e), x⟫_ℝ * Real.besselK 0 ((U / (2 * ν)) * r)) •
            ((2 * ν)⁻¹ • (U • e))) = _
    rw [hkx, hkr]
    have hc1 : U⁻¹ * (-(2 * Real.pi)⁻¹) * ((1 - z * Real.exp (z * ξ) * Real.besselK 1 z) / r ^ 2) =
        (4 * Real.pi * ν)⁻¹ * (⟪e, x⟫_ℝ / r ^ 2 - R1 / r) := by
      have hexp_split : 1 - z * Real.exp (z * ξ) * Real.besselK 1 z =
          -z * ξ + z * R1 := by
        dsimp [R1, B, E2]; field_simp [hz_pos.ne']; ring
      have hU_inv : U⁻¹ = r / (2 * ν * z) := by
        dsimp [z]; field_simp [hU.ne', hν.ne', hr.ne']
      rw [hexp_split, hU_inv]
      dsimp [ξ]; field_simp [hν.ne', hr.ne', hz_pos.ne', Real.pi_ne_zero]; ring
    have hc2 : U⁻¹ * (-(2 * Real.pi)⁻¹) * (Real.exp (z * ξ) * Real.besselK 0 z) *
        ((2 * ν)⁻¹ * U) = (4 * Real.pi * ν)⁻¹ * (-L - R2) := by
      rw [← hlog_z2]
      dsimp [R2, A, E1]; field_simp [hU.ne', hν.ne', Real.pi_ne_zero]; ring
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination x i * hc1 + e i * hc2
  have hG_eq : oseenScalarKernel2 ν (U • e) x =
      (4 * Real.pi * ν)⁻¹ * (2 * L + 2 * R2) := by
    rw [oseenScalarKernel2_of_ne_zero _ _ hx, hUe_norm]
    have hkx : ⟪U • e, x⟫_ℝ / (2 * ν) = z * ξ := by
      rw [real_inner_smul_left]; dsimp [z, ξ]; field_simp [hr.ne', hν.ne']
    have hkr : U * r / (2 * ν) = z := rfl
    rw [hkx, hkr, ← hlog_z2]
    dsimp [R2, A, E1]; field_simp [hν.ne', Real.pi_ne_zero]; ring
  have hu_eq : oseenletVel2 ν (U • e) F x -
      (4 * Real.pi * ν)⁻¹ •
        ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e) -
      (4 * Real.pi * ν)⁻¹ • ((-Real.log r) • F + (r ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x) =
      (4 * Real.pi * ν)⁻¹ •
        (-(⟪(R1 / r) • x + R2 • e, F⟫_ℝ • e + ⟪e, F⟫_ℝ • ((R1 / r) • x + R2 • e) -
            ⟪(R1 / r) • x + R2 • e, e⟫_ℝ • F) + (2 * R2 * ⟪e, F⟫_ℝ) • e) := by
    rw [oseenletVel2_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    change (‖U • e‖⁻¹ • (⟪oseenAuxGrad2 ν (U • e) x, F⟫_ℝ • (‖U • e‖⁻¹ • (U • e)) +
        ⟪‖U • e‖⁻¹ • (U • e), F⟫_ℝ • oseenAuxGrad2 ν (U • e) x -
        ⟪oseenAuxGrad2 ν (U • e) x, ‖U • e‖⁻¹ • (U • e)⟫_ℝ • F) +
        (oseenScalarKernel2 ν (U • e) x * ⟪‖U • e‖⁻¹ • (U • e), F⟫_ℝ) • (‖U • e‖⁻¹ • (U • e))) -
      (4 * Real.pi * ν)⁻¹ •
        ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e) -
      (4 * Real.pi * ν)⁻¹ • ((-Real.log r) • F + (r ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x) = _
    rw [he_unit, hUe_norm]
    have hW_push : U⁻¹ • (⟪oseenAuxGrad2 ν (U • e) x, F⟫_ℝ • e +
        ⟪e, F⟫_ℝ • oseenAuxGrad2 ν (U • e) x - ⟪oseenAuxGrad2 ν (U • e) x, e⟫_ℝ • F) =
        ⟪U⁻¹ • oseenAuxGrad2 ν (U • e) x, F⟫_ℝ • e +
          ⟪e, F⟫_ℝ • (U⁻¹ • oseenAuxGrad2 ν (U • e) x) -
          ⟪U⁻¹ • oseenAuxGrad2 ν (U • e) x, e⟫_ℝ • F := by
      simp [real_inner_smul_left, smul_add, smul_sub, smul_smul, mul_comm]
    rw [hW_push, hW_div_U, hG_eq]
    have hv_id := two_dim_lamb_vector_identity he x F
    have hr_neg2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
    have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    rw [hr_neg2]
    have hxe : ⟪x, e⟫_ℝ = ⟪e, x⟫_ℝ := real_inner_comm e x
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hee, hxe]
    ext i
    have hv_i := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) hv_id
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul] at hv_i ⊢
    dsimp [L, r] at hv_i ⊢
    field_simp [hr.ne', hν.ne', Real.pi_ne_zero]
    linear_combination hv_i
  rw [hu_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  set Vrem := (R1 / r) • x + R2 • e
  have hR2_cancel : -(⟪Vrem, F⟫_ℝ • e + ⟪e, F⟫_ℝ • Vrem - ⟪Vrem, e⟫_ℝ • F) +
      (2 * R2 * ⟪e, F⟫_ℝ) • e =
      -((R1 / r * ⟪x, F⟫_ℝ) • e + (⟪e, F⟫_ℝ * (R1 / r)) • x - (R1 / r * ⟪x, e⟫_ℝ) • F) +
        R2 • F := by
    have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    dsimp [Vrem]
    simp only [inner_add_left, real_inner_smul_left, hee]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hR2_cancel]
  have hvec_le : ‖-((R1 / r * ⟪x, F⟫_ℝ) • e + (⟪e, F⟫_ℝ * (R1 / r)) • x -
      (R1 / r * ⟪x, e⟫_ℝ) • F) + R2 • F‖ ≤ (3 * |R1| + |R2|) * ‖F‖ := by
    have ht1 : ‖(R1 / r * ⟪x, F⟫_ℝ) • e‖ ≤ |R1| * ‖F‖ := by
      rw [norm_smul, Real.norm_eq_abs, he, mul_one, abs_mul, abs_div, abs_of_pos hr]
      calc |R1| / r * |⟪x, F⟫_ℝ| ≤ |R1| / r * (r * ‖F‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x F) (by positivity)
        _ = |R1| * ‖F‖ := by field_simp [hr.ne']
    have ht2 : ‖(⟪e, F⟫_ℝ * (R1 / r)) • x‖ ≤ |R1| * ‖F‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr]
      have heF : |⟪e, F⟫_ℝ| ≤ ‖F‖ := by simpa [he] using abs_real_inner_le_norm e F
      calc |⟪e, F⟫_ℝ| * (|R1| / r) * r = |⟪e, F⟫_ℝ| * |R1| := by field_simp [hr.ne']
        _ ≤ ‖F‖ * |R1| := mul_le_mul_of_nonneg_right heF (abs_nonneg R1)
        _ = |R1| * ‖F‖ := mul_comm _ _
    have ht3 : ‖(R1 / r * ⟪x, e⟫_ℝ) • F‖ ≤ |R1| * ‖F‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr]
      have hxe : |⟪x, e⟫_ℝ| ≤ r := by simpa [he] using abs_real_inner_le_norm x e
      have h1 : |R1| / r * |⟪x, e⟫_ℝ| ≤ |R1| := by
        calc |R1| / r * |⟪x, e⟫_ℝ| ≤ |R1| / r * r :=
              mul_le_mul_of_nonneg_left hxe (by positivity)
          _ = |R1| := div_mul_cancel₀ _ hr.ne'
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg F)
    have ht4 : ‖R2 • F‖ ≤ |R2| * ‖F‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h123 : ‖-((R1 / r * ⟪x, F⟫_ℝ) • e + (⟪e, F⟫_ℝ * (R1 / r)) • x -
        (R1 / r * ⟪x, e⟫_ℝ) • F)‖ ≤ 3 * |R1| * ‖F‖ := by
      rw [norm_neg]
      have hs := (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
      linarith
    calc _ ≤ 3 * |R1| * ‖F‖ + |R2| * ‖F‖ := (norm_add_le _ _).trans (add_le_add h123 ht4)
      _ = (3 * |R1| + |R2|) * ‖F‖ := by ring
  have hK1_bounds := PaperLib.Real.one_sub_mul_besselK_one_bounds hz_pos hz_le
  have hzK1_nn : 0 ≤ z * Real.besselK 1 z := mul_nonneg hz_pos.le (Real.besselK_pos 1 hz_pos).le
  have hzK1_le1 : z * Real.besselK 1 z ≤ 1 := by linarith [hK1_bounds.1]
  have hE2_le : |E2| / z ≤ z := by
    have h1 : |E2| ≤ (z * ξ) ^ 2 := Real.abs_exp_sub_one_sub_id_le hzt_abs
    have h2 : (z * ξ) ^ 2 ≤ z ^ 2 := by
      have hsq : ξ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ]
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg z) hsq
    rw [div_le_iff₀ hz_pos, ← sq]
    exact h1.trans h2
  have hR1_le : |R1| ≤ |B| + z * |B| + z := by
    dsimp [R1]
    have htri1 := (abs_sub (B + ξ * (1 - z * Real.besselK 1 z))
      (E2 / z * (z * Real.besselK 1 z))).trans
      (add_le_add (abs_add_le B (ξ * (1 - z * Real.besselK 1 z))) (le_rfl))
    have hmid : |ξ * (1 - z * Real.besselK 1 z)| ≤ z * |B| := by
      have h1z : 1 - z * Real.besselK 1 z = z * B := by dsimp [B]; field_simp [hz_pos.ne']
      rw [h1z, abs_mul, abs_mul, abs_of_pos hz_pos]
      exact mul_le_of_le_one_left (mul_nonneg hz_pos.le (abs_nonneg B)) hξ_abs
    have hlast : |E2 / z * (z * Real.besselK 1 z)| ≤ z := by
      rw [abs_mul, abs_div, abs_of_pos hz_pos, abs_of_nonneg hzK1_nn]
      calc |E2| / z * (z * Real.besselK 1 z) ≤ z * 1 :=
            mul_le_mul hE2_le hzK1_le1 hzK1_nn hz_pos.le
        _ = z := mul_one z
    linarith
  have hR2_le : |R2| ≤ |A| + 2 * z * Real.besselK 0 z := by
    dsimp [R2]
    have hE1 : |E1| ≤ 2 * z := by
      calc |E1| ≤ 2 * |z * ξ| := Real.abs_exp_sub_one_le hzt_abs
        _ = 2 * z * |ξ| := by rw [abs_mul, abs_of_pos hz_pos]; ring
        _ ≤ 2 * z * 1 := mul_le_mul_of_nonneg_left hξ_abs (by positivity)
        _ = 2 * z := mul_one _
    have hK0_pos := (Real.besselK_pos 0 hz_pos).le
    have hprod : |E1 * Real.besselK 0 z| ≤ 2 * z * Real.besselK 0 z := by
      rw [abs_mul, abs_of_nonneg hK0_pos]
      exact mul_le_mul_of_nonneg_right hE1 hK0_pos
    linarith [abs_add_le A (E1 * Real.besselK 0 z)]
  have hrad_le : 3 * |R1| + |R2| ≤ oseenLambRadialErr z := by
    dsimp [oseenLambRadialErr]
    have hzB : z * |B| ≤ (1 / 2) * |B| := mul_le_mul_of_nonneg_right hz_le (abs_nonneg B)
    linarith [abs_nonneg B]
  calc (4 * Real.pi * ν)⁻¹ * _
      ≤ (4 * Real.pi * ν)⁻¹ * ((3 * |R1| + |R2|) * ‖F‖) :=
        mul_le_mul_of_nonneg_left hvec_le (by positivity)
    _ ≤ (4 * Real.pi * ν)⁻¹ * (oseenLambRadialErr z * ‖F‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrad_le (norm_nonneg F))
          (by positivity)
    _ = (4 * Real.pi * ν)⁻¹ * ‖F‖ * oseenLambRadialErr z := by ring

private lemma tendsto_mul_div_two_nu_nhdsGT_zero {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    Tendsto (fun U : ℝ ↦ U * r / (2 * ν)) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hc : Continuous (fun U : ℝ ↦ U * r / (2 * ν)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun U (hU : 0 < U) ↦ div_pos (mul_pos hU hr) (by positivity)⟩

/-- **Lamb's small-Reynolds-number inner matching limit**: for `0 < ν`, `‖e‖ = 1`,
`F : EuclideanSpace ℝ (Fin 2)`, and `x ≠ 0`, subtracting Lamb's logarithmic drift-dependent
constant from `oseenletVel2 ν (U • e) F x` converges as `U → 0⁺` to the planar logarithmic
Stokeslet velocity tensor. -/
theorem tendsto_oseenletVel2_lamb_matching {ν : ℝ} (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (F : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Tendsto (fun U : ℝ ↦
        oseenletVel2 ν (U • e) F x -
          (4 * Real.pi * ν)⁻¹ •
            ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e))
      (𝓝[>] 0)
      (𝓝 ((4 * Real.pi * ν)⁻¹ • ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x))) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [← tendsto_sub_nhds_zero_iff]
  have hmaj : Tendsto (fun U : ℝ ↦
      (4 * Real.pi * ν)⁻¹ * ‖F‖ * oseenLambRadialErr (U * ‖x‖ / (2 * ν))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_oseenLambRadialErr_nhdsGT_zero.comp
        (tendsto_mul_div_two_nu_nhdsGT_zero hν hx_pos)).const_mul ((4 * Real.pi * ν)⁻¹ * ‖F‖)
  refine squeeze_zero_norm' ?_ hmaj
  have hsmall : ∀ᶠ U : ℝ in 𝓝[>] 0, U * ‖x‖ / (2 * ν) < 1 / 2 :=
    (tendsto_mul_div_two_nu_nhdsGT_zero hν hx_pos).eventually
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  filter_upwards [self_mem_nhdsWithin, hsmall] with U (hU : 0 < U) hU_lt
  exact norm_oseenletVel2_lamb_diff_le hν hU he hx hU_lt.le

/-- **Uniform spherical Lamb matching limit**: for `0 < ν`, `0 < a`, `‖e‖ = 1`, and
`F : EuclideanSpace ℝ (Fin 2)`, the supremum over `x ∈ Metric.sphere 0 a` of the norm of the
difference between `oseenletVel2 ν (U • e) F x - (4 π ν)⁻¹ • ((log(4 ν / U) - γ - 1) • F +
⟪e, F⟫ • e)` and the planar logarithmic Stokeslet tends to `0` as `U → 0⁺`. -/
theorem tendsto_sSup_sphere_oseenletVel2_lamb_matching {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (F : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun U : ℝ ↦
        sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖oseenletVel2 ν (U • e) F x -
            (4 * Real.pi * ν)⁻¹ •
              ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e) -
            (4 * Real.pi * ν)⁻¹ •
              ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x)‖) ''
          Metric.sphere 0 a))
      (𝓝[>] 0) (𝓝 0) := by
  let x0 : EuclideanSpace ℝ (Fin 2) := a • EuclideanSpace.single 0 1
  have hx0_mem : x0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) a := by
    simp [x0, norm_smul, abs_of_pos ha]
  have hmaj : Tendsto (fun U : ℝ ↦
      (4 * Real.pi * ν)⁻¹ * ‖F‖ * oseenLambRadialErr (U * a / (2 * ν))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_oseenLambRadialErr_nhdsGT_zero.comp
        (tendsto_mul_div_two_nu_nhdsGT_zero hν ha)).const_mul ((4 * Real.pi * ν)⁻¹ * ‖F‖)
  have hsmall : ∀ᶠ U : ℝ in 𝓝[>] 0, U * a / (2 * ν) < 1 / 2 :=
    (tendsto_mul_div_two_nu_nhdsGT_zero hν ha).eventually
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [self_mem_nhdsWithin, hsmall] with U (hU : 0 < U) hU_lt
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖oseenletVel2 ν (U • e) F x -
        (4 * Real.pi * ν)⁻¹ •
          ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e) -
        (4 * Real.pi * ν)⁻¹ • ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x)‖
    have hbdd : BddAbove (g '' Metric.sphere 0 a) := by
      refine ⟨(4 * Real.pi * ν)⁻¹ * ‖F‖ * oseenLambRadialErr (U * a / (2 * ν)), ?_⟩
      rintro _ ⟨x, hx_sph, rfl⟩
      have hx_norm : ‖x‖ = a := by simpa using hx_sph
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx_norm.trans_ne ha.ne')
      simpa [g, hx_norm] using
        norm_oseenletVel2_lamb_diff_le hν hU he hx_ne (hx_norm.symm ▸ hU_lt.le)
    exact le_trans (norm_nonneg _) (le_csSup hbdd (mem_image_of_mem g hx0_mem))
  · filter_upwards [self_mem_nhdsWithin, hsmall] with U (hU : 0 < U) hU_lt
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖oseenletVel2 ν (U • e) F x -
        (4 * Real.pi * ν)⁻¹ •
          ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e) -
        (4 * Real.pi * ν)⁻¹ • ((-Real.log ‖x‖) • F + (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) • x)‖
    refine csSup_le ⟨g x0, mem_image_of_mem g hx0_mem⟩ ?_
    rintro _ ⟨x, hx_sph, rfl⟩
    have hx_norm : ‖x‖ = a := by simpa using hx_sph
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx_norm.trans_ne ha.ne')
    simpa [g, hx_norm] using
      norm_oseenletVel2_lamb_diff_le hν hU he hx_ne (hx_norm.symm ▸ hU_lt.le)

end TwoDimOseenletAsymptotics

end TauCeti.PDE

end
