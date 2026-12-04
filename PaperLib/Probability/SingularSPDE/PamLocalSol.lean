module

public import PaperLib.Probability.SingularSPDE.PamFixedPoint

/-!
# Local Paracontrolled Mild Solutions for 2D PAM

Regularity bootstrap for $u^\sharp$, equivalence of fixed points and mild solutions, automatic
$\mathcal{C}^{\alpha/2}_t L^\infty$ bounds, and local Picard existence, linear growth, and
uniqueness for the 2D Parabolic Anderson Model on $\mathbb{T}^2$.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory
/-! ### Section 3: $\mathcal{C}^{2\alpha}$ Remainder Bootstrap and Fixed Point to Mild Solution -/

section BootstrapAndMild

/-- **$\mathcal{C}^{2\alpha}$ regularity bootstrap for the paracontrolled remainder**:
any regular bounded pair $(u, u^\sharp)$ satisfying the paracontrolled decomposition
$u = u \prec X + u^\sharp$ on $(0, T_0]$ and the mild equation on $[0, T_0]$ automatically has
$u^\sharp \in C((0, T_0]; \mathcal{C}^{2\alpha}(\mathbb{T}^2))$. -/
theorem isContOnTorusBesov_uSharp_bootstrap {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₀ B : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₀ : 0 < T₀) (hB : 0 ≤ B)
    {u₀ ξ Ξ : TorusDistribution 2}
    (hu₀ : MemTorusBesovHolder χ ϱ α u₀)
    (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    {u uSharp : ℝ → TorusDistribution 2}
    (hreg : IsPamRegPair χ ϱ α T₀ u uSharp)
    (hbd : IsPamBoundedPair χ ϱ α T₀ B u uSharp)
    (hpara : ∀ t ∈ Set.Ioc 0 T₀, u t = torusParaproduct χ ϱ (u t) (torusBesselInv ξ) + uSharp t)
    (hmild : ∀ t ∈ Set.Icc 0 T₀, u t = torusHeatSemigroup t u₀ + pamPicardLin χ ϱ ξ Ξ u uSharp t) :
    IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T₀) uSharp := by
  let X := torusBesselInv ξ
  have hα0 : 0 < α := by linarith
  have h3α : 0 < 3 * α - 2 := by linarith
  have hξ0 := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
  have hX0 := torusBesovNorm_nonneg χ ϱ α X
  have hpcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hB hB hE hreg hbd.1 hbd.2.2
  obtain ⟨Cpα, hCpα, hParaα⟩ := exists_paraproduct_pos_const hLP hα0 α
  obtain ⟨Cpξ, hCpξ, hParaξ⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Cr, hCr, hRep⟩ := exists_paraproduct_rep_bound_const hLP (α - 2)
  obtain ⟨Clc, hClc, hLC⟩ := exists_laplacian_paraproduct_comm_const hLP hα_hi
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (by linarith : 0 < 2 * α + (α - 2))
  obtain ⟨Csub, hCsub, hSub⟩ := exists_heat_sub_id_besov_const
  obtain ⟨Cth, hCth, hTh⟩ := exists_duhamel_time_holder_rep_const hα0 hα_hi hT₀
  obtain ⟨Cw_r, hCw_r, hW_r⟩ := exists_duhamel_schauder_weighted_const (γ := 0)
    (δ := 2 - 3 * α / 2) (T := T₀) zero_lt_one (by linarith) (by linarith) hT₀
  obtain ⟨Cw_0, hCw_0, hW_0⟩ := exists_duhamel_schauder_weighted_const (γ := 0)
    (δ := 0) (T := T₀) zero_lt_one le_rfl two_pos hT₀
  obtain ⟨Cg2, _, hG2⟩ := exists_duhamel_schauder_gain2_const
  have hr1 : (2 : ℝ) ^ (-(α / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr2 : (2 : ℝ) ^ (-(3 * α - 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let Crep1 : ℝ := (2 : ℝ) ^ (α / 2) + (1 - (2 : ℝ) ^ (-(α / 2)))⁻¹
  let Crep2 : ℝ := (2 : ℝ) ^ (3 * α - 2) + (1 - (2 : ℝ) ^ (-(3 * α - 2)))⁻¹
  have hCrep1 : 0 < Crep1 := by have : 0 < 1 - (2 : ℝ) ^ (-(α / 2)) := sub_pos.mpr hr1; positivity
  have hCrep2 : 0 < Crep2 := by
    have : 0 < 1 - (2 : ℝ) ^ (-(3 * α - 2)) := sub_pos.mpr hr2; positivity
  let K_noise : ℝ := torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ + torusBesovNorm χ ϱ (2 * α - 2) Ξ
  have hK_noise : 0 ≤ K_noise := by
    have := torusBesovNorm_nonneg χ ϱ (2 * α - 2) Ξ
    positivity
  -- Local `C^(3α/4)_t L^∞` regularity of `u` on `[ε₀, T₀]` via the 6-term cancellation
  have hloc_lip : ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < T₀ →
      ∃ γ K : ℝ, α / 2 < γ ∧ 0 ≤ K ∧
        ∀ s ∈ Set.Icc ε₀ T₀, ∀ t ∈ Set.Icc ε₀ T₀, ∀ y : UnitAddTorus (Fin 2),
          ‖torusContinuousRep χ ϱ (u s - u t) y‖ ≤ K * |s - t| ^ γ := by
    intro ε₀ hε₀ _
    let M_uS : ℝ := B * ε₀ ^ (-(α / 2))
    have hM_uS : 0 ≤ M_uS := mul_nonneg hB (Real.rpow_nonneg hε₀.le _)
    let K : ℝ := Crep1 * Csub * M_uS +
      Cth * Cr * B * torusBesovNorm χ ϱ (α - 2) ξ * T₀ ^ (α / 4) +
      Crep1 * Cw_r * ((2 : ℝ) ^ (2 - α) * Cpα * B * torusBesovNorm χ ϱ α X) +
      Crep1 * Cw_r * (Clc * B * torusBesovNorm χ ϱ α X) +
      Crep1 * Cw_r * (Crem * B * K_noise) +
      Crep2 * Cw_0 * (Cres * M_uS * torusBesovNorm χ ϱ (α - 2) ξ) * T₀ ^ (1 - 3 * α / 4)
    have hK : 0 ≤ K := by positivity
    -- Ordered increment bound for `ε₀ ≤ a ≤ b ≤ T₀`
    have hord : ∀ {a b : ℝ}, ε₀ ≤ a → a ≤ b → b ≤ T₀ → ∀ y : UnitAddTorus (Fin 2),
        ‖torusContinuousRep χ ϱ (u b - u a) y‖ ≤ K * (b - a) ^ (3 * α / 4) := by
      intro a b ha hab hb y
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp only [sub_self, torusContinuousRep_zero, Pi.zero_apply, norm_zero]; positivity
      let τ : ℝ := b - a
      have hτ : 0 < τ := sub_pos.mpr hlt
      have ha_pos : 0 < a := lt_of_lt_of_le hε₀ ha
      have haT : a ≤ T₀ := hab.trans hb
      have hτT₀ : τ ≤ T₀ := by dsimp only [τ]; linarith
      have ha_Icc : a ∈ Set.Icc 0 T₀ := ⟨ha_pos.le, haT⟩
      have hb_Icc : b ∈ Set.Icc 0 T₀ := ⟨ha_pos.le.trans hab, hb⟩
      have ha_Ioc : a ∈ Set.Ioc 0 T₀ := ⟨ha_pos, haT⟩
      have haτ : a + τ = b := add_sub_cancel a b
      have hsp_a := hpcs.2.2.2.1 a ha_Icc
      have hsp_b := hpcs.2.2.2.1 b hb_Icc
      have hsh := hpcs.2.2.2.2.1 a ha_Icc τ hτ.le (by linarith)
      have hadd_t := torusDuhamelIntegral_add_time ha_pos.le hτ.le
        (haτ.symm ▸ hsp_b.2.2.2.1) hsp_a.2.2.2.1 hsh.2.2.2.1
      rw [haτ] at hadd_t
      have hub_sub : u b - u a = (torusHeatSemigroup τ (u a) - u a) +
          torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r)) ξ) τ +
          torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (a + r))) τ +
          torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (a + r)) ξ) τ := by
        rw [hmild b hb_Icc, hmild a ha_Icc, pamPicardLin_apply, pamPicardLin_apply]
        have hht : torusHeatSemigroup b u₀ = torusHeatSemigroup τ (torusHeatSemigroup a u₀) := by
          rw [← haτ, add_comm a τ, torusHeatSemigroup_add hτ.le ha_pos.le]
        rw [hht, hadd_t, hsh.2.2.2.2, torusHeatSemigroup_add_dist]
        abel
      -- Apply exact cancellation `(e^{τΔ}-1)(u(a) ≺ X) + I(u(a) ≺ ξ)(τ) = I(u(a) ≺ X) + I(comm)`
      have hconst := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα_hi hτ.le
        (hbd.1 a ha_Icc).1 hE.2.1
      have hdiff_eq : Set.EqOn
          (fun r ↦ torusParaproduct χ ϱ (u (a + r)) ξ - torusParaproduct χ ϱ (u a) ξ)
          (fun r ↦ torusParaproduct χ ϱ (u (a + r) - u a) ξ) (Set.Ioc 0 τ) := fun r hr ↦
        (torusParaproduct_sub_left hLP
          (hbd.1 (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).1 (hbd.1 a ha_Icc).1 hE.1).symm
      have hhas_diff := hasTorusDuhamelIntegral_congr hdiff_eq
        (hasTorusDuhamelIntegral_sub hsh.1 hconst.1)
      have hpara_split : torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r)) ξ) τ =
          torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r) - u a) ξ) τ +
          torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u a) ξ) τ := by
        have hd : torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r) - u a) ξ) τ =
            torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r)) ξ) τ -
            torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u a) ξ) τ := by
          rw [← torusDuhamelIntegral_congr hdiff_eq (hasTorusDuhamelIntegral_sub hsh.1 hconst.1),
            torusDuhamelIntegral_sub hsh.1 hconst.1]
        rw [hd]; abel
      have hha : torusHeatSemigroup τ (u a) - u a =
          (torusHeatSemigroup τ (uSharp a) - uSharp a) +
          (torusHeatSemigroup τ (torusParaproduct χ ϱ (u a) X) -
            torusParaproduct χ ϱ (u a) X) := by
        conv_lhs => rw [hpara a ha_Ioc, torusHeatSemigroup_add_dist]
        abel
      have h6split : u b - u a =
          (torusHeatSemigroup τ (uSharp a) - uSharp a) +
          torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r) - u a) ξ) τ +
          torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u a) X) τ +
          torusDuhamelIntegral
            (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u a) X) -
              torusParaproduct χ ϱ (u a) (torusLaplacian X)) τ +
          torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (a + r))) τ +
          torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (a + r)) ξ) τ := by
        have hce : torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u a) ξ) τ =
            torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u a) X) τ +
            torusDuhamelIntegral (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u a) X) -
              torusParaproduct χ ϱ (u a) (torusLaplacian X)) τ -
            (torusHeatSemigroup τ (torusParaproduct χ ϱ (u a) X) -
              torusParaproduct χ ϱ (u a) X) := by
          rw [hconst.2.2.2]; abel
        rw [hub_sub, hpara_split, hha, hce]; abel
      -- Bound each of the 6 pieces in `C^(β_m)` and `L^∞`
      have huS_a_le : torusBesovNorm χ ϱ (2 * α) (uSharp a) ≤ M_uS := by
        have hm := mul_le_mul_of_nonneg_right (hbd.2.2 a ha_Ioc).2
          (Real.rpow_nonneg ha_pos.le (-(α / 2)))
        rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add ha_pos,
          add_neg_cancel, Real.rpow_zero, one_mul] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hε₀ ha (by linarith)) hB)
      -- Piece 1: `(e^{τΔ} - 1)(uSharp a)`
      have hP1 := hSub hLP (2 * α) (θ := 3 * α / 4) (by linarith) (by linarith) hτ.le
        (hbd.2.2 a ha_Ioc).1
      rw [show 2 * α - 2 * (3 * α / 4) = α / 2 by ring] at hP1
      have hP1_bd : ‖torusContinuousRep χ ϱ (torusHeatSemigroup τ (uSharp a) - uSharp a) y‖ ≤
          Crep1 * Csub * M_uS * τ ^ (3 * α / 4) := by
        have h1 := (norm_torusContinuousRep_le (by linarith : 0 < α / 2) hP1.1 y).trans
          (mul_le_mul_of_nonneg_left hP1.2 hCrep1.le)
        calc ‖torusContinuousRep χ ϱ _ y‖
            ≤ Crep1 * (Csub * τ ^ (3 * α / 4) * torusBesovNorm χ ϱ (2 * α) (uSharp a)) := h1
          _ ≤ Crep1 * (Csub * τ ^ (3 * α / 4) * M_uS) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huS_a_le (by positivity))
                hCrep1.le
          _ = _ := by ring
      -- Piece 2: `I(r ↦ (u(a + r) - u a) ≺ ξ)(τ)`
      have hP2_hyp : ∀ r ∈ Set.Ioc 0 τ,
          MemTorusBesovHolder χ ϱ (α - 2) (torusParaproduct χ ϱ (u (a + r) - u a) ξ) ∧
          torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u (a + r) - u a) ξ) ≤
            Cr * (B * τ ^ (α / 2)) * torusBesovNorm χ ϱ (α - 2) ξ := fun r hr ↦ by
        have harC : a + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        exact hRep hα0 ((hbd.1 (a + r) harC).1.sub (hbd.1 a ha_Icc).1) hE.1
          fun z ↦ (hbd.2.1 a ha_Icc (a + r) harC z).trans <| by
            rw [add_sub_cancel_left, abs_of_nonneg hr.1.le]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1.le hr.2 (by linarith)) hB
      have hP2_mem : MemTorusBesovHolder χ ϱ α
          (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r) - u a) ξ) τ) := by
        simpa only [show α - 2 + 2 = α by ring] using
          (hG2 hLP (α - 2) hτ.le (by positivity) hhas_diff hP2_hyp).1
      have hP2_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (a + r) - u a) ξ) τ) y‖ ≤
          Cth * Cr * B * torusBesovNorm χ ϱ (α - 2) ξ * T₀ ^ (α / 4) * τ ^ (3 * α / 4) := by
        have h1 := hTh hLP hτ.le hτT₀ (by positivity) hhas_diff hP2_hyp y
        have hτ_sp : τ ^ (α / 2) * τ ^ (α / 2) ≤ T₀ ^ (α / 4) * τ ^ (3 * α / 4) := by
          rw [← Real.rpow_add hτ, show α / 2 + α / 2 = α / 4 + 3 * α / 4 by ring,
            Real.rpow_add hτ]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hτ.le hτT₀ (by linarith)) (Real.rpow_nonneg hτ.le _)
        calc ‖torusContinuousRep χ ϱ _ y‖
            ≤ Cth * τ ^ (α / 2) * (Cr * (B * τ ^ (α / 2)) * torusBesovNorm χ ϱ (α - 2) ξ) := h1
          _ = (Cth * Cr * B * torusBesovNorm χ ϱ (α - 2) ξ) * (τ ^ (α / 2) * τ ^ (α / 2)) := by
              ring
          _ ≤ (Cth * Cr * B * torusBesovNorm χ ϱ (α - 2) ξ) *
                (T₀ ^ (α / 4) * τ ^ (3 * α / 4)) := mul_le_mul_of_nonneg_left hτ_sp (by positivity)
          _ = _ := by ring
      -- Piece 3: `I(r ↦ u(a) ≺ X)(τ)`
      have huX := hParaα (hbd.1 a ha_Icc).1 hE.2.1
      have hP3 := hW_r hLP (2 * α - 2) hτ hτT₀
        (by positivity : 0 ≤ (2 : ℝ) ^ (2 - α) * Cpα * B * torusBesovNorm χ ϱ α X)
        hconst.2.1 fun _ _ ↦ by
          refine ⟨huX.1.mono (by linarith), ?_⟩
          simp only [neg_zero, Real.rpow_zero, mul_one]
          have hm := torusBesovNorm_le_of_le (by linarith : 2 * α - 2 ≤ α) huX.1
          rw [show α - (2 * α - 2) = 2 - α by ring] at hm
          exact hm.trans (mul_le_mul_of_nonneg_left (huX.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd.1 a ha_Icc).2 hCpα.le) hX0)) (by positivity))
            |>.trans_eq (by ring)
      rw [show 2 * α - 2 + (2 - 3 * α / 2) = α / 2 by ring,
        show 1 - 0 - (2 - 3 * α / 2) / 2 = 3 * α / 4 by ring] at hP3
      have hP3_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u a) X) τ) y‖ ≤
          Crep1 * Cw_r * ((2 : ℝ) ^ (2 - α) * Cpα * B * torusBesovNorm χ ϱ α X) *
            τ ^ (3 * α / 4) := by
        have h1 := (norm_torusContinuousRep_le (by linarith : 0 < α / 2) hP3.1 y).trans
          (mul_le_mul_of_nonneg_left hP3.2 hCrep1.le)
        linarith
      -- Piece 4: `I(r ↦ Δ(u(a) ≺ X) - u(a) ≺ ΔX)(τ)`
      have hlc := hLC (hbd.1 a ha_Icc).1 hE.2.1
      have hP4 := hW_r hLP (2 * α - 2) hτ hτT₀
        (by positivity : 0 ≤ Clc * B * torusBesovNorm χ ϱ α X) hconst.2.2.1 fun _ _ ↦ by
          refine ⟨hlc.1, ?_⟩
          simp only [neg_zero, Real.rpow_zero, mul_one]
          exact hlc.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd.1 a ha_Icc).2 hClc.le) hX0)
      rw [show 2 * α - 2 + (2 - 3 * α / 2) = α / 2 by ring,
        show 1 - 0 - (2 - 3 * α / 2) / 2 = 3 * α / 4 by ring] at hP4
      have hP4_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u a) X) -
            torusParaproduct χ ϱ (u a) (torusLaplacian X)) τ) y‖ ≤
          Crep1 * Cw_r * (Clc * B * torusBesovNorm χ ϱ α X) * τ ^ (3 * α / 4) := by
        have h1 := (norm_torusContinuousRep_le (by linarith : 0 < α / 2) hP4.1 y).trans
          (mul_le_mul_of_nonneg_left hP4.2 hCrep1.le)
        linarith
      -- Piece 5: `I(r ↦ pamRem₁(u(a + r)))(τ)`
      have hP5 := hW_r hLP (2 * α - 2) hτ hτT₀ (by positivity : 0 ≤ Crem * B * K_noise) hsh.2.1
        fun r hr ↦ by
          have harC : a + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
          have hrem := hRem hE.2.1 hE.1 hE.2.2 (hbd.1 (a + r) harC).1
          refine ⟨hrem.1, ?_⟩
          simp only [neg_zero, Real.rpow_zero, mul_one]
          exact hrem.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd.1 (a + r) harC).2 hCrem.le) hK_noise)
      rw [show 2 * α - 2 + (2 - 3 * α / 2) = α / 2 by ring,
        show 1 - 0 - (2 - 3 * α / 2) / 2 = 3 * α / 4 by ring] at hP5
      have hP5_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (a + r))) τ) y‖ ≤
          Crep1 * Cw_r * (Crem * B * K_noise) * τ ^ (3 * α / 4) := by
        have h1 := (norm_torusContinuousRep_le (by linarith : 0 < α / 2) hP5.1 y).trans
          (mul_le_mul_of_nonneg_left hP5.2 hCrep1.le)
        linarith
      -- Piece 6: `I(r ↦ uSharp(a + r) ∘ ξ)(τ)`
      have hP6 := hW_0 hLP (3 * α - 2) hτ hτT₀
        (by positivity : 0 ≤ Cres * M_uS * torusBesovNorm χ ϱ (α - 2) ξ) hsh.2.2.1 fun r hr ↦ by
          have harT : a + r ∈ Set.Ioc 0 T₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
          have hr_res := hRes (hbd.2.2 (a + r) harT).1 hE.1
          rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hr_res
          have huS_r : torusBesovNorm χ ϱ (2 * α) (uSharp (a + r)) ≤ M_uS := by
            have hm := mul_le_mul_of_nonneg_right (hbd.2.2 (a + r) harT).2
              (Real.rpow_nonneg harT.1.le (-(α / 2)))
            rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc,
              ← Real.rpow_add harT.1, add_neg_cancel, Real.rpow_zero, one_mul] at hm
            exact hm.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hε₀ (by linarith [hr.1]) (by linarith)) hB)
          refine ⟨hr_res.2.1, ?_⟩
          simp only [neg_zero, Real.rpow_zero, mul_one]
          exact hr_res.2.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left huS_r hCres.le) hξ0)
      rw [add_zero, show 1 - (0 : ℝ) - 0 / 2 = 1 by ring, Real.rpow_one] at hP6
      have hP6_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (a + r)) ξ) τ) y‖ ≤
          Crep2 * Cw_0 * (Cres * M_uS * torusBesovNorm χ ϱ (α - 2) ξ) *
            T₀ ^ (1 - 3 * α / 4) * τ ^ (3 * α / 4) := by
        have h1 := (norm_torusContinuousRep_le h3α hP6.1 y).trans
          (mul_le_mul_of_nonneg_left hP6.2 hCrep2.le)
        have hτ1 : τ ≤ T₀ ^ (1 - 3 * α / 4) * τ ^ (3 * α / 4) := by
          conv_lhs => rw [← Real.rpow_one τ,
            show (1 : ℝ) = (1 - 3 * α / 4) + 3 * α / 4 by ring, Real.rpow_add hτ]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hτ.le hτT₀ (by linarith)) (Real.rpow_nonneg hτ.le _)
        calc ‖torusContinuousRep χ ϱ _ y‖
            ≤ Crep2 * (Cw_0 * τ * (Cres * M_uS * torusBesovNorm χ ϱ (α - 2) ξ)) := h1
          _ = (Crep2 * Cw_0 * (Cres * M_uS * torusBesovNorm χ ϱ (α - 2) ξ)) * τ := by ring
          _ ≤ (Crep2 * Cw_0 * (Cres * M_uS * torusBesovNorm χ ϱ (α - 2) ξ)) *
                (T₀ ^ (1 - 3 * α / 4) * τ ^ (3 * α / 4)) :=
              mul_le_mul_of_nonneg_left hτ1 (by positivity)
          _ = _ := by ring
      -- Combine all 6 pieces via `torusContinuousRep_add` at `β_m = min (α / 2) (3 * α - 2)`
      let β_m : ℝ := min (α / 2) (3 * α - 2)
      have hβ_m : 0 < β_m := lt_min (by linarith) h3α
      have hm1 : MemTorusBesovHolder χ ϱ β_m _ := hP1.1.mono (min_le_left _ _)
      have hm2 : MemTorusBesovHolder χ ϱ β_m _ :=
        hP2_mem.mono ((min_le_left _ _).trans (by linarith))
      have hm3 : MemTorusBesovHolder χ ϱ β_m _ := hP3.1.mono (min_le_left _ _)
      have hm4 : MemTorusBesovHolder χ ϱ β_m _ := hP4.1.mono (min_le_left _ _)
      have hm5 : MemTorusBesovHolder χ ϱ β_m _ := hP5.1.mono (min_le_left _ _)
      have hm6 : MemTorusBesovHolder χ ϱ β_m _ := hP6.1.mono (min_le_right _ _)
      rw [h6split,
        torusContinuousRep_add hβ_m ((((hm1.add hm2).add hm3).add hm4).add hm5) hm6,
        torusContinuousRep_add hβ_m (((hm1.add hm2).add hm3).add hm4) hm5,
        torusContinuousRep_add hβ_m ((hm1.add hm2).add hm3) hm4,
        torusContinuousRep_add hβ_m (hm1.add hm2) hm3,
        torusContinuousRep_add hβ_m hm1 hm2]
      have hK_eq : K * τ ^ (3 * α / 4) =
          Crep1 * Csub * M_uS * τ ^ (3 * α / 4) +
          Cth * Cr * B * torusBesovNorm χ ϱ (α - 2) ξ * T₀ ^ (α / 4) * τ ^ (3 * α / 4) +
          Crep1 * Cw_r * ((2 : ℝ) ^ (2 - α) * Cpα * B * torusBesovNorm χ ϱ α X) *
            τ ^ (3 * α / 4) +
          Crep1 * Cw_r * (Clc * B * torusBesovNorm χ ϱ α X) * τ ^ (3 * α / 4) +
          Crep1 * Cw_r * (Crem * B * K_noise) * τ ^ (3 * α / 4) +
          Crep2 * Cw_0 * (Cres * M_uS * torusBesovNorm χ ϱ (α - 2) ξ) *
            T₀ ^ (1 - 3 * α / 4) * τ ^ (3 * α / 4) := by dsimp only [K]; ring
      refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans ?_
      linarith [hP1_bd, hP2_bd, hP3_bd, hP4_bd, hP5_bd, hP6_bd, hK_eq]
    refine ⟨3 * α / 4, K, by linarith, hK, fun s hs t ht y ↦ ?_⟩
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hord ht.1 hts hs.2 y
    · have hsC : s ∈ Set.Icc 0 T₀ := ⟨hε₀.le.trans hs.1, hs.2⟩
      have htC : t ∈ Set.Icc 0 T₀ := ⟨hε₀.le.trans ht.1, ht.2⟩
      rw [torusContinuousRep_sub hα0 (hbd.1 s hsC).1 (hbd.1 t htC).1 y, norm_sub_rev,
        ← torusContinuousRep_sub hα0 (hbd.1 t htC).1 (hbd.1 s hsC).1 y,
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact hord hs.1 hst ht.2 y
  -- Assemble `C^(2α)` continuity of the 4 terms of `uSharp`
  have hT1 : IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T₀) (fun t ↦ torusHeatSemigroup t u₀) := by
    simpa only [show α + α = 2 * α by ring] using
      isContOnTorusBesov_heat_Ioc hLP (γ := α) hα0.le hT₀ hu₀
  have hT2 := isContOnTorusBesov_duhamel_paraproduct_comm_Ioc hLP hα0 hα_hi hT₀ hB
    hE.1 hE.2.1 hreg.1 (fun s hs ↦ (hbd.1 s ⟨hs.1.le, hs.2⟩).2) hloc_lip
  have hT3 : IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T₀)
      (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s))) := by
    simpa only [show 2 * α - 2 + 2 = 2 * α by ring] using
      isContOnTorusBesov_duhamel_Ioc_gain2 hLP le_rfl zero_lt_one hT₀
        (by positivity : 0 ≤ Crem * B * K_noise) hpcs.2.1 fun s hs ↦ by
          simp only [neg_zero, Real.rpow_zero, mul_one]
          exact (hRem hE.2.1 hE.1 hE.2.2 (hbd.1 s ⟨hs.1.le, hs.2⟩).1).2.trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbd.1 s ⟨hs.1.le, hs.2⟩).2 hCrem.le) hK_noise)
  have hT4 : IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T₀)
      (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ)) := by
    let M3 : ℝ := (2 : ℝ) ^ ((3 * α - 2) / 2) * Cres * B * torusBesovNorm χ ϱ (α - 2) ξ
    simpa only [show (3 * α - 2) / 2 + (α + 2) / 2 = 2 * α by ring] using
      isContOnTorusBesov_duhamel_Ioc_weighted hLP (by linarith : 0 ≤ α / 2)
        (by linarith : α / 2 < 1) (by linarith : 0 ≤ (α + 2) / 2)
        (by linarith : (α + 2) / 2 < 2) hT₀ (by positivity : 0 ≤ M3) hpcs.2.2.1 fun s hs ↦ by
          have hr_res := hRes (hbd.2.2 s hs).1 hE.1
          rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hr_res
          have hle := torusBesovNorm_le_of_le (by linarith : (3 * α - 2) / 2 ≤ 3 * α - 2)
            hr_res.2.1
          rw [show (3 * α - 2) - (3 * α - 2) / 2 = (3 * α - 2) / 2 by ring] at hle
          have huS_le : torusBesovNorm χ ϱ (2 * α) (uSharp s) ≤ B * s ^ (-(α / 2)) := by
            have hm := mul_le_mul_of_nonneg_right (hbd.2.2 s hs).2
              (Real.rpow_nonneg hs.1.le (-(α / 2)))
            rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc,
              ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, one_mul] at hm
            exact hm
          calc torusBesovNorm χ ϱ ((3 * α - 2) / 2) (torusResonant χ ϱ (uSharp s) ξ)
              ≤ (2 : ℝ) ^ ((3 * α - 2) / 2) * (Cres * (B * s ^ (-(α / 2))) *
                  torusBesovNorm χ ϱ (α - 2) ξ) :=
                hle.trans (mul_le_mul_of_nonneg_left (hr_res.2.2.trans
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huS_le hCres.le) hξ0))
                  (by positivity))
            _ = M3 * s ^ (-(α / 2)) := by dsimp only [M3]; ring
  exact (((hT1.add hT2).add hT3).add hT4).congr fun t ht ↦ by
    have hsp := (hpcs.2.2.2.1 t ⟨ht.1.le, ht.2⟩).2.2.2.2
    have hm := hmild t ⟨ht.1.le, ht.2⟩
    have hp := hpara t ht
    rw [hsp] at hm
    have hsub : uSharp t = u t - torusParaproduct χ ϱ (u t) X := (sub_eq_of_eq_add' hp).symm
    have hre : torusHeatSemigroup t u₀ +
          (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
            torusParaproduct χ ϱ (u t) X) +
          torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
          torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t =
        (torusHeatSemigroup t u₀ +
          (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t +
            torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
            torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t)) -
          torusParaproduct χ ϱ (u t) X := by abel
    rw [← hm] at hre; exact hre.trans hsub.symm

/-- **Fixed point to full `IsPamMildSolution`**: verifies all 8 conjuncts of `IsPamMildSolution`
(including $\mathcal{C}^{\alpha'}$ continuity on $[0, T_0]$ for all $\alpha' < \alpha$, sharp
little-Besov $\mathcal{C}^\alpha$ continuity at $t = 0$, and $\mathcal{C}^{2\alpha}$ continuity of
$u^\sharp$) for any regular bounded fixed point $(u, u^\sharp)$. -/
theorem isPamMildSolution_of_fixedPoint {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₀ B : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₀ : 0 < T₀) (hB : 0 ≤ B)
    {u₀ ξ Ξ : TorusDistribution 2}
    (hu₀ : MemTorusBesovHolder χ ϱ α u₀)
    (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    {u uSharp : ℝ → TorusDistribution 2}
    (hreg : IsPamRegPair χ ϱ α T₀ u uSharp)
    (hbd : IsPamBoundedPair χ ϱ α T₀ B u uSharp)
    (hpara : ∀ t ∈ Set.Ioc 0 T₀, u t = torusParaproduct χ ϱ (u t) (torusBesselInv ξ) + uSharp t)
    (hmild : ∀ t ∈ Set.Icc 0 T₀, u t = torusHeatSemigroup t u₀ + pamPicardLin χ ϱ ξ Ξ u uSharp t) :
    IsPamMildSolution χ ϱ α T₀ u₀ ξ Ξ u uSharp := by
  let X := torusBesselInv ξ
  have hα0 : 0 < α := by linarith
  have hξ0 := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
  have hX0 := torusBesovNorm_nonneg χ ϱ α X
  have hpcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hB hB hE hreg hbd.1 hbd.2.2
  have hu0_eq : u 0 = u₀ := by
    have h0 := hmild 0 ⟨le_rfl, hT₀.le⟩
    rwa [torusHeatSemigroup_zero, pamPicardLin_zero_time, add_zero] at h0
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (by linarith : 0 < 2 * α + (α - 2))
  obtain ⟨Cw1, hCw1, hW1⟩ := exists_duhamel_schauder_weighted_const (γ := 0) (δ := 2 - α)
    (T := T₀) zero_lt_one (by linarith) (by linarith) hT₀
  obtain ⟨Cw2, hCw2, hW2⟩ := exists_duhamel_schauder_weighted_const (γ := α / 2) (δ := 2 - 2 * α)
    (T := T₀) (by linarith) (by linarith) (by linarith) hT₀
  let K_noise : ℝ := torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ + torusBesovNorm χ ϱ (2 * α - 2) Ξ
  have hK_noise : 0 ≤ K_noise := by have := torusBesovNorm_nonneg χ ϱ (2 * α - 2) Ξ; positivity
  -- `O(t^(α/2))` decay in `C^α` for `I(pamRem₁ u)(t)` and `I(uSharp ∘ ξ)(t)`
  have hI2_bd : ∀ t ∈ Set.Ioc 0 T₀,
      MemTorusBesovHolder χ ϱ α (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t) ∧
      torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t) ≤
        Cw1 * t ^ (α / 2) * (Crem * B * K_noise) := fun t ht ↦ by
    have h := hW1 hLP (2 * α - 2) ht.1 ht.2 (by positivity : 0 ≤ Crem * B * K_noise)
      (hpcs.2.2.2.1 t ⟨ht.1.le, ht.2⟩).2.1 fun s hs ↦ by
        have hr := hRem hE.2.1 hE.1 hE.2.2 (hbd.1 s ⟨hs.1.le, hs.2.trans ht.2⟩).1
        refine ⟨hr.1, ?_⟩
        simp only [neg_zero, Real.rpow_zero, mul_one]
        exact hr.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbd.1 s ⟨hs.1.le, hs.2.trans ht.2⟩).2 hCrem.le) hK_noise)
    simpa only [show 2 * α - 2 + (2 - α) = α by ring,
      show 1 - (0 : ℝ) - (2 - α) / 2 = α / 2 by ring] using h
  have hI3_bd : ∀ t ∈ Set.Ioc 0 T₀,
      MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t) ∧
      torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t) ≤
        Cw2 * t ^ (α / 2) * (Cres * B * torusBesovNorm χ ϱ (α - 2) ξ) := fun t ht ↦ by
    have h := hW2 hLP (3 * α - 2) ht.1 ht.2
      (by positivity : 0 ≤ Cres * B * torusBesovNorm χ ϱ (α - 2) ξ)
      (hpcs.2.2.2.1 t ⟨ht.1.le, ht.2⟩).2.2.1 fun s hs ↦ by
        have hsT : s ∈ Set.Ioc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
        have hr := hRes (hbd.2.2 s hsT).1 hE.1
        rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hr
        have huS_le : torusBesovNorm χ ϱ (2 * α) (uSharp s) ≤ B * s ^ (-(α / 2)) := by
          have hm := mul_le_mul_of_nonneg_right (hbd.2.2 s hsT).2
            (Real.rpow_nonneg hs.1.le (-(α / 2)))
          rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc,
            ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, one_mul] at hm
          exact hm
        refine ⟨hr.2.1, hr.2.2.trans ?_⟩
        calc Cres * torusBesovNorm χ ϱ (2 * α) (uSharp s) * torusBesovNorm χ ϱ (α - 2) ξ
            ≤ Cres * (B * s ^ (-(α / 2))) * torusBesovNorm χ ϱ (α - 2) ξ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huS_le hCres.le) hξ0
          _ = Cres * B * torusBesovNorm χ ϱ (α - 2) ξ * s ^ (-(α / 2)) := by ring
    simpa only [show 3 * α - 2 + (2 - 2 * α) = α by ring,
      show 1 - α / 2 - (2 - 2 * α) / 2 = α / 2 by ring] using h
  have hI2_lim : Tendsto (fun t : ℝ ↦
      torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have htr : Tendsto (fun t : ℝ ↦ Cw1 * t ^ (α / 2) * (Crem * B * K_noise))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const (by linarith : 0 ≤ α / 2)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [Real.zero_rpow (by linarith)] at hc
      simpa only [mul_zero, zero_mul] using (hc.const_mul Cw1).mul_const (Crem * B * K_noise)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _) ?_ htr
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT₀)] with t ht0 htT
    exact (hI2_bd t ⟨ht0, htT.le⟩).2
  have hI3_lim : Tendsto (fun t : ℝ ↦
      torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have htr : Tendsto (fun t : ℝ ↦
        Cw2 * t ^ (α / 2) * (Cres * B * torusBesovNorm χ ϱ (α - 2) ξ))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const (by linarith : 0 ≤ α / 2)).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [Real.zero_rpow (by linarith)] at hc
      simpa only [mul_zero, zero_mul] using
        (hc.const_mul Cw2).mul_const (Cres * B * torusBesovNorm χ ϱ (α - 2) ξ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _) ?_ htr
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT₀)] with t ht0 htT
    exact (hI3_bd t ⟨ht0, htT.le⟩).2
  -- Build all 8 conjuncts of `IsPamMildSolution`
  refine ⟨⟨B, hB, hbd.1⟩, hreg.1, ?_, ?_,
    isContOnTorusBesov_uSharp_bootstrap hLP hα_lo hα_hi hT₀ hB hu₀ hE hreg hbd hpara hmild,
    ⟨B, fun _ ⟨t, ht, hteq⟩ ↦ hteq ▸ (hbd.2.2 t ht).2⟩, hpara, fun t ht ↦
      ⟨(hpcs.2.2.2.1 t ht).2.2.2.1, hmild t ht⟩⟩
  · -- Conjunct 3: `C^(α')` continuity on `[0, T₀]` for every `α' < α`
    intro α' hα'
    refine isContOnTorusBesov_Icc_of_Ioc_and_tendsto_zero (hreg.1.mono_exponent hα'.le)
      (hu0_eq ▸ hu₀.mono hα'.le) ?_
    let α'' : ℝ := max α' (α - 1)
    have hα'_le : α' ≤ α'' := le_max_left _ _
    have hα''_lt : α'' < α := max_lt hα' (by linarith)
    have hδ0 : 0 ≤ α'' - (α - 2) := by
      have : α - 1 ≤ α'' := le_max_right _ _
      linarith
    have hδ2 : α'' - (α - 2) < 2 := by linarith
    obtain ⟨Cw0, hCw0, hW0⟩ := exists_duhamel_schauder_weighted_const (γ := 0)
      (δ := α'' - (α - 2)) (T := T₀) zero_lt_one hδ0 hδ2 hT₀
    have hheat_lim : Tendsto (fun t : ℝ ↦ torusBesovNorm χ ϱ α' (torusHeatSemigroup t u₀ - u₀))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
      (tendsto_torusHeatSemigroup_sub_zero_of_little hLP
        (hu₀.memLittleTorusBesovHolder_of_lt hα')).mono_left
          (nhdsWithin_mono 0 fun _ h ↦ le_of_lt h)
    have hI1_lim : Tendsto (fun t : ℝ ↦
        torusBesovNorm χ ϱ α' (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have hexp : 0 < 1 - (0 : ℝ) - (α'' - (α - 2)) / 2 := by linarith
      have htr : Tendsto (fun t : ℝ ↦
          (2 : ℝ) ^ (α'' - α') * (Cw0 * t ^ (1 - (0 : ℝ) - (α'' - (α - 2)) / 2) *
            (Cp * B * torusBesovNorm χ ϱ (α - 2) ξ))) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
        have hc := ((Real.continuous_rpow_const hexp.le).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rw [Real.zero_rpow hexp.ne'] at hc
        simpa only [mul_zero, zero_mul] using
          ((hc.const_mul Cw0).mul_const (Cp * B * torusBesovNorm χ ϱ (α - 2) ξ)).const_mul
            ((2 : ℝ) ^ (α'' - α'))
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
        ?_ htr
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT₀)] with t ht0 htT
      have hw := hW0 hLP (α - 2) ht0 htT.le
        (by positivity : 0 ≤ Cp * B * torusBesovNorm χ ϱ (α - 2) ξ)
        (hpcs.2.2.2.1 t ⟨ht0.le, htT.le⟩).1 fun s hs ↦ by
          have hp := hPara (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).1 hE.1
          refine ⟨hp.1, ?_⟩
          simp only [neg_zero, Real.rpow_zero, mul_one]
          exact hp.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).2 hCp.le) hξ0)
      rw [show α - 2 + (α'' - (α - 2)) = α'' by ring] at hw
      exact (torusBesovNorm_le_of_le hα'_le hw.1).trans
        (mul_le_mul_of_nonneg_left hw.2 (by positivity))
    have hsum_lim : Tendsto (fun t : ℝ ↦
        torusBesovNorm χ ϱ α' (torusHeatSemigroup t u₀ - u₀) +
        torusBesovNorm χ ϱ α' (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) +
        (2 : ℝ) ^ (α - α') * torusBesovNorm χ ϱ α
          (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t) +
        (2 : ℝ) ^ (α - α') * torusBesovNorm χ ϱ α
          (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      simpa only [add_zero, mul_zero] using
        ((hheat_lim.add hI1_lim).add (hI2_lim.const_mul ((2 : ℝ) ^ (α - α')))).add
          (hI3_lim.const_mul ((2 : ℝ) ^ (α - α')))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      ?_ hsum_lim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT₀)] with t ht0 htT
    obtain ⟨_, _, hSelf⟩ := exists_heat_self_bound_const
    obtain ⟨_, _, hG2⟩ := exists_duhamel_schauder_gain2_const
    have hsp := (hpcs.2.2.2.1 t ⟨ht0.le, htT.le⟩).2.2.2.2
    have hdiff : u t - u 0 = (torusHeatSemigroup t u₀ - u₀) +
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t +
        torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t := by
      rw [hmild t ⟨ht0.le, htT.le⟩, hu0_eq, hsp]; abel
    have hmH : MemTorusBesovHolder χ ϱ α' (torusHeatSemigroup t u₀ - u₀) :=
      ((hSelf hLP α ht0.le hu₀).1.sub hu₀).mono hα'.le
    have hm1 : MemTorusBesovHolder χ ϱ α'
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) := by
      have hg := (hG2 hLP (α - 2) ht0.le (by positivity : 0 ≤ Cp * B * torusBesovNorm χ ϱ (α - 2) ξ)
        (hpcs.2.2.2.1 t ⟨ht0.le, htT.le⟩).1 fun s hs ↦
          ⟨(hPara (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).1 hE.1).1,
           (hPara (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).1 hE.1).2.trans
             (mul_le_mul_of_nonneg_right
               (mul_le_mul_of_nonneg_left (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).2 hCp.le) hξ0)⟩).1
      rw [show α - 2 + 2 = α by ring] at hg
      exact hg.mono hα'.le
    have hm2 := (hI2_bd t ⟨ht0, htT.le⟩).1
    have hm3 := (hI3_bd t ⟨ht0, htT.le⟩).1
    rw [hdiff]
    have htri1 := torusBesovNorm_add_le α' ((hmH.add hm1).add (hm2.mono hα'.le)) (hm3.mono hα'.le)
    have htri2 := torusBesovNorm_add_le α' (hmH.add hm1) (hm2.mono hα'.le)
    have htri3 := torusBesovNorm_add_le α' hmH hm1
    have h2le := torusBesovNorm_le_of_le hα'.le hm2
    have h3le := torusBesovNorm_le_of_le hα'.le hm3
    linarith
  · -- Conjunct 4: sharp little-Besov `C^α` continuity on `[0, T₀]`
    intro hu₀_lit hX_lit
    refine isContOnTorusBesov_Icc_of_Ioc_and_tendsto_zero hreg.1 (hu0_eq ▸ hu₀) ?_
    have hheat_lim : Tendsto (fun t : ℝ ↦ torusBesovNorm χ ϱ α (torusHeatSemigroup t u₀ - u₀))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
      (tendsto_torusHeatSemigroup_sub_zero_of_little hLP hu₀_lit).mono_left
        (nhdsWithin_mono 0 fun _ h ↦ le_of_lt h)
    have hI1_lim := tendsto_duhamel_paraproduct_zero_of_little hLP hα0 hT₀ hB
      (memLittleTorusBesovHolder_of_besselInv hLP hX_lit)
      (fun s hs ↦ hbd.1 s ⟨hs.1.le, hs.2⟩) (fun t ht ↦ (hpcs.2.2.2.1 t ⟨ht.1.le, ht.2⟩).1)
    have hsum_lim : Tendsto (fun t : ℝ ↦
        torusBesovNorm χ ϱ α (torusHeatSemigroup t u₀ - u₀) +
        torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) +
        torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t) +
        torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      simpa only [add_zero] using ((hheat_lim.add hI1_lim).add hI2_lim).add hI3_lim
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      ?_ hsum_lim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT₀)] with t ht0 htT
    obtain ⟨_, _, hSelf⟩ := exists_heat_self_bound_const
    obtain ⟨_, _, hG2⟩ := exists_duhamel_schauder_gain2_const
    have hsp := (hpcs.2.2.2.1 t ⟨ht0.le, htT.le⟩).2.2.2.2
    have hdiff : u t - u 0 = (torusHeatSemigroup t u₀ - u₀) +
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t +
        torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t := by
      rw [hmild t ⟨ht0.le, htT.le⟩, hu0_eq, hsp]; abel
    have hmH : MemTorusBesovHolder χ ϱ α (torusHeatSemigroup t u₀ - u₀) :=
      (hSelf hLP α ht0.le hu₀).1.sub hu₀
    have hm1 : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) := by
      have hg := (hG2 hLP (α - 2) ht0.le (by positivity : 0 ≤ Cp * B * torusBesovNorm χ ϱ (α - 2) ξ)
        (hpcs.2.2.2.1 t ⟨ht0.le, htT.le⟩).1 fun s hs ↦
          ⟨(hPara (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).1 hE.1).1,
           (hPara (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).1 hE.1).2.trans
             (mul_le_mul_of_nonneg_right
               (mul_le_mul_of_nonneg_left (hbd.1 s ⟨hs.1.le, hs.2.trans htT.le⟩).2 hCp.le) hξ0)⟩).1
      simpa only [show α - 2 + 2 = α by ring] using hg
    have hm2 := (hI2_bd t ⟨ht0, htT.le⟩).1
    have hm3 := (hI3_bd t ⟨ht0, htT.le⟩).1
    rw [hdiff]
    have htri1 := torusBesovNorm_add_le α ((hmH.add hm1).add hm2) hm3
    have htri2 := torusBesovNorm_add_le α (hmH.add hm1) hm2
    have htri3 := torusBesovNorm_add_le α hmH hm1
    linarith

end BootstrapAndMild

/-! ### Section 2: Automatic Mild-Solution Bounds, Local Uniqueness, and Picard Iteration -/

section LocalWellPosedness

/-- **Automatic regularity and `IsPamBoundedPair` for any mild solution**:
every `IsPamMildSolution` on $[0, T]$ automatically satisfies `IsPamRegPair` and
`IsPamBoundedPair χ ϱ α T B` (including $\mathcal{C}^{\alpha/2}_t L^\infty$ regularity). -/
theorem isPamBoundedPair_of_isPamMildSolution {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T)
    {u₀ ξ Ξ : TorusDistribution 2}
    (hu₀ : MemTorusBesovHolder χ ϱ α u₀)
    (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    {v vSharp : ℝ → TorusDistribution 2}
    (hsol : IsPamMildSolution χ ϱ α T u₀ ξ Ξ v vSharp) :
    IsPamRegPair χ ϱ α T v vSharp ∧
      ∃ B : ℝ, 0 ≤ B ∧ IsPamBoundedPair χ ϱ α T B v vSharp := by
  let X := torusBesselInv ξ
  have hα0 : 0 < α := by linarith
  have h3α : 0 < 3 * α - 2 := by linarith
  have hξ0 := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
  have hX0 := torusBesovNorm_nonneg χ ϱ α X
  have hreg : IsPamRegPair χ ϱ α T v vSharp :=
    ⟨hsol.2.1, hsol.2.2.2.2.1.mono_exponent (by linarith)⟩
  obtain ⟨M, hM, hv_bd⟩ := hsol.1
  obtain ⟨Ms₀, hMs₀⟩ := hsol.2.2.2.2.2.1
  let Ms : ℝ := max Ms₀ 0
  have hMs : 0 ≤ Ms := le_max_right _ _
  have hvS_bd : ∀ t ∈ Set.Ioc 0 T, MemTorusBesovHolder χ ϱ (2 * α) (vSharp t) ∧
      t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (vSharp t) ≤ Ms := fun t ht ↦
    ⟨hsol.2.2.2.2.1.1 t ht, (hMs₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  have hpcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT hM hMs hE hreg hv_bd hvS_bd
  obtain ⟨Cs, hCs, hSelf⟩ := exists_heat_self_bound_const
  obtain ⟨Cht, hCht, hHt⟩ := exists_heat_time_holder_rep_const hα0 hα_hi
  obtain ⟨Cth, hCth, hTh⟩ := exists_duhamel_time_holder_rep_const hα0 hα_hi hT
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (by linarith : 0 < 2 * α + (α - 2))
  obtain ⟨Cg2, _, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cw1, hCw1, hW1⟩ := exists_duhamel_schauder_weighted_const (γ := 0) (δ := 2 - α)
    (T := T) zero_lt_one (by linarith) (by linarith) hT
  obtain ⟨Cw4, hCw4, hW4⟩ := exists_duhamel_schauder_weighted_const (γ := α / 2) (δ := 0)
    (T := T) (by linarith) le_rfl two_pos hT
  have hrα : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr3 : (2 : ℝ) ^ (-(3 * α - 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let Crepα : ℝ := (2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹
  let Crep3 : ℝ := (2 : ℝ) ^ (3 * α - 2) + (1 - (2 : ℝ) ^ (-(3 * α - 2)))⁻¹
  have hCrepα : 0 < Crepα := by have : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hrα; positivity
  have hCrep3 : 0 < Crep3 := by
    have : 0 < 1 - (2 : ℝ) ^ (-(3 * α - 2)) := sub_pos.mpr hr3; positivity
  let K_noise : ℝ := torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ + torusBesovNorm χ ϱ (2 * α - 2) Ξ
  have hK_noise : 0 ≤ K_noise := by have := torusBesovNorm_nonneg χ ϱ (2 * α - 2) Ξ; positivity
  let H : ℝ := Cht * torusBesovNorm χ ϱ α u₀ +
    Cht * (M + Cs * torusBesovNorm χ ϱ α u₀) +
    Cth * (Cp * M * torusBesovNorm χ ϱ (α - 2) ξ) +
    Crepα * Cw1 * (Crem * M * K_noise) +
    Crep3 * Cw4 * (Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ) * T ^ (1 - α)
  have hH : 0 ≤ H := by
    have := torusBesovNorm_nonneg χ ϱ α u₀
    positivity
  have hord : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ y : UnitAddTorus (Fin 2),
      ‖torusContinuousRep χ ϱ (v t - v s) y‖ ≤ H * (t - s) ^ (α / 2) := by
    intro s t hs hst htT y
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp only [sub_self, torusContinuousRep_zero, Pi.zero_apply, norm_zero]; positivity
    let τ : ℝ := t - s
    have hτ : 0 < τ := sub_pos.mpr hlt
    have hsτ : s + τ = t := add_sub_cancel s t
    have hτT : τ ≤ T := by dsimp only [τ]; linarith
    have hsC : s ∈ Set.Icc 0 T := ⟨hs, hst.trans htT⟩
    have htC : t ∈ Set.Icc 0 T := ⟨hs.trans hst, htT⟩
    have hsp_s := hpcs.2.2.2.1 s hsC
    have hsp_t := hpcs.2.2.2.1 t htC
    have hsh := hpcs.2.2.2.2.1 s hsC τ hτ.le (by linarith)
    have hadd := torusDuhamelIntegral_add_time hs hτ.le
      (hsτ.symm ▸ hsp_t.2.2.2.1) hsp_s.2.2.2.1 hsh.2.2.2.1
    rw [hsτ] at hadd
    have hIw_eq : pamPicardLin χ ϱ ξ Ξ v vSharp s = v s - torusHeatSemigroup s u₀ := by
      rw [pamPicardLin_apply]
      exact (sub_eq_of_eq_add' (hsol.2.2.2.2.2.2.2 s hsC).2).symm
    have hIw_mem : MemTorusBesovHolder χ ϱ α (pamPicardLin χ ϱ ξ Ξ v vSharp s) := by
      rw [hIw_eq]; exact (hv_bd s hsC).1.sub (hSelf hLP α hs hu₀).1
    have hIw_bd : torusBesovNorm χ ϱ α (pamPicardLin χ ϱ ξ Ξ v vSharp s) ≤
        M + Cs * torusBesovNorm χ ϱ α u₀ := by
      rw [hIw_eq]
      have htri := torusBesovNorm_sub_le α (hv_bd s hsC).1 (hSelf hLP α hs hu₀).1
      linarith [(hv_bd s hsC).2, (hSelf hLP α hs hu₀).2]
    have hv_diff : v t - v s =
        (torusHeatSemigroup t u₀ - torusHeatSemigroup s u₀) +
        (torusHeatSemigroup τ (pamPicardLin χ ϱ ξ Ξ v vSharp s) -
          pamPicardLin χ ϱ ξ Ξ v vSharp s) +
        torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (v (s + r)) ξ) τ +
        torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (v (s + r))) τ +
        torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (vSharp (s + r)) ξ) τ := by
      rw [(hsol.2.2.2.2.2.2.2 t htC).2, (hsol.2.2.2.2.2.2.2 s hsC).2]
      rw [hadd, hsh.2.2.2.2, pamPicardLin_apply]
      abel
    have hT1_mem : MemTorusBesovHolder χ ϱ α (torusHeatSemigroup t u₀ - torusHeatSemigroup s u₀) :=
      (hSelf hLP α htC.1 hu₀).1.sub (hSelf hLP α hs hu₀).1
    have hT1_bd : ‖torusContinuousRep χ ϱ (torusHeatSemigroup t u₀ - torusHeatSemigroup s u₀) y‖ ≤
        Cht * torusBesovNorm χ ϱ α u₀ * τ ^ (α / 2) := by
      have h := hHt hLP hs hst hu₀ y
      linarith
    have hT2_mem : MemTorusBesovHolder χ ϱ α
        (torusHeatSemigroup τ (pamPicardLin χ ϱ ξ Ξ v vSharp s) -
          pamPicardLin χ ϱ ξ Ξ v vSharp s) := (hSelf hLP α hτ.le hIw_mem).1.sub hIw_mem
    have hT2_bd : ‖torusContinuousRep χ ϱ
        (torusHeatSemigroup τ (pamPicardLin χ ϱ ξ Ξ v vSharp s) -
          pamPicardLin χ ϱ ξ Ξ v vSharp s) y‖ ≤
        Cht * (M + Cs * torusBesovNorm χ ϱ α u₀) * τ ^ (α / 2) := by
      have h := hHt hLP le_rfl hτ.le hIw_mem y
      rw [torusHeatSemigroup_zero, sub_zero] at h
      calc ‖torusContinuousRep χ ϱ _ y‖
          ≤ Cht * τ ^ (α / 2) * torusBesovNorm χ ϱ α (pamPicardLin χ ϱ ξ Ξ v vSharp s) := h
        _ ≤ Cht * τ ^ (α / 2) * (M + Cs * torusBesovNorm χ ϱ α u₀) :=
            mul_le_mul_of_nonneg_left hIw_bd (by positivity)
        _ = _ := by ring
    have hT3_hyp : ∀ r ∈ Set.Ioc 0 τ,
        MemTorusBesovHolder χ ϱ (α - 2) (torusParaproduct χ ϱ (v (s + r)) ξ) ∧
        torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (v (s + r)) ξ) ≤
          Cp * M * torusBesovNorm χ ϱ (α - 2) ξ := fun r hr ↦ by
      have hsrC : s + r ∈ Set.Icc 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hp := hPara (hv_bd (s + r) hsrC).1 hE.1
      exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hv_bd (s + r) hsrC).2 hCp.le) hξ0)⟩
    have hT3_mem : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (v (s + r)) ξ) τ) := by
      simpa only [show α - 2 + 2 = α by ring] using
        (hG2 hLP (α - 2) hτ.le (by positivity) hsh.1 hT3_hyp).1
    have hT3_bd : ‖torusContinuousRep χ ϱ
        (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (v (s + r)) ξ) τ) y‖ ≤
        Cth * (Cp * M * torusBesovNorm χ ϱ (α - 2) ξ) * τ ^ (α / 2) := by
      have h := hTh hLP hτ.le hτT (by positivity) hsh.1 hT3_hyp y
      linarith
    have hT4 := hW1 hLP (2 * α - 2) hτ hτT (by positivity : 0 ≤ Crem * M * K_noise) hsh.2.1
      fun r hr ↦ by
        have hsrC : s + r ∈ Set.Icc 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hrem := hRem hE.2.1 hE.1 hE.2.2 (hv_bd (s + r) hsrC).1
        refine ⟨hrem.1, ?_⟩
        simp only [neg_zero, Real.rpow_zero, mul_one]
        exact hrem.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hv_bd (s + r) hsrC).2 hCrem.le) hK_noise)
    rw [show 2 * α - 2 + (2 - α) = α by ring, show 1 - (0 : ℝ) - (2 - α) / 2 = α / 2 by ring] at hT4
    have hT4_bd : ‖torusContinuousRep χ ϱ
        (torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (v (s + r))) τ) y‖ ≤
        Crepα * Cw1 * (Crem * M * K_noise) * τ ^ (α / 2) := by
      have h1 := (norm_torusContinuousRep_le hα0 hT4.1 y).trans
        (mul_le_mul_of_nonneg_left hT4.2 hCrepα.le)
      linarith
    have hT5 := hW4 hLP (3 * α - 2) hτ hτT
      (by positivity : 0 ≤ Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ) hsh.2.2.1 fun r hr ↦ by
        have hsrT : s + r ∈ Set.Ioc 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hr_res := hRes (hvS_bd (s + r) hsrT).1 hE.1
        rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hr_res
        have hvS_le : torusBesovNorm χ ϱ (2 * α) (vSharp (s + r)) ≤ Ms * r ^ (-(α / 2)) := by
          have hm := mul_le_mul_of_nonneg_right (hvS_bd (s + r) hsrT).2
            (Real.rpow_nonneg hsrT.1.le (-(α / 2)))
          rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc,
            ← Real.rpow_add hsrT.1, add_neg_cancel, Real.rpow_zero, one_mul] at hm
          exact hm.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr.1 (by linarith) (by linarith)) hMs)
        refine ⟨hr_res.2.1, hr_res.2.2.trans ?_⟩
        calc Cres * torusBesovNorm χ ϱ (2 * α) (vSharp (s + r)) * torusBesovNorm χ ϱ (α - 2) ξ
            ≤ Cres * (Ms * r ^ (-(α / 2))) * torusBesovNorm χ ϱ (α - 2) ξ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvS_le hCres.le) hξ0
          _ = Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ * r ^ (-(α / 2)) := by ring
    rw [add_zero, show 1 - α / 2 - 0 / 2 = 1 - α / 2 by ring] at hT5
    have hT5_bd : ‖torusContinuousRep χ ϱ
        (torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (vSharp (s + r)) ξ) τ) y‖ ≤
        Crep3 * Cw4 * (Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ) * T ^ (1 - α) * τ ^ (α / 2) := by
      have h1 := (norm_torusContinuousRep_le h3α hT5.1 y).trans
        (mul_le_mul_of_nonneg_left hT5.2 hCrep3.le)
      have hτ_sp : τ ^ (1 - α / 2) ≤ T ^ (1 - α) * τ ^ (α / 2) := by
        rw [show 1 - α / 2 = (1 - α) + α / 2 by ring, Real.rpow_add hτ]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hτ.le hτT (by linarith)) (Real.rpow_nonneg hτ.le _)
      calc ‖torusContinuousRep χ ϱ _ y‖
          ≤ Crep3 * (Cw4 * τ ^ (1 - α / 2) * (Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ)) := h1
        _ = (Crep3 * Cw4 * (Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ)) * τ ^ (1 - α / 2) := by ring
        _ ≤ (Crep3 * Cw4 * (Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ)) *
              (T ^ (1 - α) * τ ^ (α / 2)) := mul_le_mul_of_nonneg_left hτ_sp (by positivity)
        _ = _ := by ring
    let β_m : ℝ := min α (3 * α - 2)
    have hβ_m : 0 < β_m := lt_min hα0 h3α
    have hm1 := hT1_mem.mono (min_le_left α (3 * α - 2))
    have hm2 := hT2_mem.mono (min_le_left α (3 * α - 2))
    have hm3 := hT3_mem.mono (min_le_left α (3 * α - 2))
    have hm4 := hT4.1.mono (min_le_left α (3 * α - 2))
    have hm5 := hT5.1.mono (min_le_right α (3 * α - 2))
    rw [hv_diff,
      torusContinuousRep_add hβ_m (((hm1.add hm2).add hm3).add hm4) hm5,
      torusContinuousRep_add hβ_m ((hm1.add hm2).add hm3) hm4,
      torusContinuousRep_add hβ_m (hm1.add hm2) hm3,
      torusContinuousRep_add hβ_m hm1 hm2]
    have hH_eq : H * τ ^ (α / 2) =
        Cht * torusBesovNorm χ ϱ α u₀ * τ ^ (α / 2) +
        Cht * (M + Cs * torusBesovNorm χ ϱ α u₀) * τ ^ (α / 2) +
        Cth * (Cp * M * torusBesovNorm χ ϱ (α - 2) ξ) * τ ^ (α / 2) +
        Crepα * Cw1 * (Crem * M * K_noise) * τ ^ (α / 2) +
        Crep3 * Cw4 * (Cres * Ms * torusBesovNorm χ ϱ (α - 2) ξ) * T ^ (1 - α) * τ ^ (α / 2) := by
      dsimp only [H]; ring
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        le_rfl)) le_rfl)).trans ?_
    linarith
  let B : ℝ := max (max M Ms) H
  refine ⟨hreg, B, le_trans hH (le_max_right _ _),
    fun t ht ↦ ⟨(hv_bd t ht).1, (hv_bd t ht).2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩,
    fun s hs t ht y ↦ ?_,
    fun t ht ↦ ⟨(hvS_bd t ht).1,
      (hvS_bd t ht).2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (hord hs.1 hst ht.2 y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
  · rw [torusContinuousRep_sub hα0 (hv_bd t ht).1 (hv_bd s hs).1 y, norm_sub_rev,
      ← torusContinuousRep_sub hα0 (hv_bd s hs).1 (hv_bd t ht).1 y,
      abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact (hord ht.1 hts hs.2 y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (sub_nonneg.mpr hts) _))

/-- **Local well-posedness (existence with linear growth bound + uniqueness) under contraction**:
for every radius $R \ge 0$, there exist $C_{\mathrm{init}}, C_{\mathrm{con}}, C_{\mathrm{grow}} > 0$
such that on any short interval $0 < T_0 \le \min(T, 1)$ with
$C_{\mathrm{con}} T_0^{\min(\alpha/4, 1 - \alpha)} \le 1/2$, every enhanced noise of norm $\le R$
and initial datum $u_0 \in \mathcal{C}^\alpha$ admits a unique `IsPamMildSolution` on $[0, T_0]$
satisfying `IsPamBoundedPair χ ϱ α T₀ (C_grow * ‖u₀‖_{C^\alpha})`. -/
theorem exists_local_pam_wellPosed {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) :
    ∃ C_init C_con C_grow : ℝ, 0 < C_init ∧ 0 < C_con ∧ 0 < C_grow ∧
      (∀ {T₀ B : ℝ}, 0 < T₀ → T₀ ≤ min T 1 → 0 ≤ B →
        ∀ {ξ Ξ : TorusDistribution 2}, IsPamEnhancedNoise χ ϱ α ξ Ξ →
          torusBesovNorm χ ϱ (α - 2) ξ ≤ R →
          torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R →
          torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R →
          ∀ {u uSharp : ℝ → TorusDistribution 2},
            IsPamRegPair χ ϱ α T₀ u uSharp →
            IsPamBoundedPair χ ϱ α T₀ B u uSharp →
              IsPamBoundedPair χ ϱ α T₀
                (C_init * torusBesovNorm χ ϱ α (u 0) +
                  C_con * T₀ ^ (min (α / 4) (1 - α)) * B)
                (pamPicardLin χ ϱ ξ Ξ u uSharp) (pamPicardLinSharp χ ϱ ξ Ξ u uSharp) ∧
              IsPamRegPair χ ϱ α T₀
                (pamPicardLin χ ϱ ξ Ξ u uSharp) (pamPicardLinSharp χ ϱ ξ Ξ u uSharp)) ∧
      (∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ min T 1 →
        C_con * T₀ ^ (min (α / 4) (1 - α)) ≤ 1 / 2 →
        ∀ {u₀ ξ Ξ : TorusDistribution 2},
          MemTorusBesovHolder χ ϱ α u₀ → IsPamEnhancedNoise χ ϱ α ξ Ξ →
          torusBesovNorm χ ϱ (α - 2) ξ ≤ R →
          torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R →
          torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R →
            (∃ u uSharp : ℝ → TorusDistribution 2,
              IsPamMildSolution χ ϱ α T₀ u₀ ξ Ξ u uSharp ∧
              IsPamBoundedPair χ ϱ α T₀ (C_grow * torusBesovNorm χ ϱ α u₀) u uSharp) ∧
            (∀ v₁ v₁S v₂ v₂S : ℝ → TorusDistribution 2,
              IsPamMildSolution χ ϱ α T₀ u₀ ξ Ξ v₁ v₁S →
              IsPamMildSolution χ ϱ α T₀ u₀ ξ Ξ v₂ v₂S →
                Set.EqOn v₁ v₂ (Set.Icc 0 T₀) ∧ Set.EqOn v₁S v₂S (Set.Ioc 0 T₀))) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨Ch, hCh, hHeat⟩ := exists_heat_boundedPair_const hLP hα_lo hα_hi hT
  obtain ⟨C_init, C_con, hC_init, hC_con, hCon⟩ :=
    exists_pamPicardLin_contraction_const hLP hα_lo hα_hi hT hR
  let C_grow : ℝ := 2 * Ch + 2 * C_init
  refine ⟨C_init, C_con, C_grow, hC_init, hC_con, by positivity, hCon,
    fun {T₀} hT₀ hT₀m hcontr {u₀ ξ Ξ} hu₀ hE bξ bX bΞ ↦ ⟨?_, ?_⟩⟩
  · -- Part 1: Local existence via Picard iteration
    have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
    have hht := hHeat hT₀ hT₀T hu₀
    let B_heat : ℝ := Ch * torusBesovNorm χ ϱ α u₀
    let B₀ : ℝ := (C_init + Ch / 2) * torusBesovNorm χ ϱ α u₀
    have hB_heat : 0 ≤ B_heat := mul_nonneg hCh.le (torusBesovNorm_nonneg _ _ _ _)
    have hB₀ : 0 ≤ B₀ := mul_nonneg (by positivity) (torusBesovNorm_nonneg _ _ _ _)
    have hBg_eq : B_heat + 2 * B₀ = C_grow * torusBesovNorm χ ϱ α u₀ := by
      dsimp only [B_heat, B₀, C_grow]; ring
    let pic : ℕ → (ℝ → TorusDistribution 2) × (ℝ → TorusDistribution 2) :=
      Nat.rec (fun t ↦ torusHeatSemigroup t u₀, fun t ↦ torusHeatSemigroup t u₀)
        fun _ p ↦ (pamPicardMap χ ϱ u₀ ξ Ξ p.1 p.2, pamPicardSharp χ ϱ u₀ ξ Ξ p.1 p.2)
    let uSeq : ℕ → ℝ → TorusDistribution 2 := fun n ↦ (pic n).1
    let uSSeq : ℕ → ℝ → TorusDistribution 2 := fun n ↦ (pic n).2
    have hpic_step : ∀ n : ℕ,
        uSeq (n + 1) = pamPicardMap χ ϱ u₀ ξ Ξ (uSeq n) (uSSeq n) ∧
        uSSeq (n + 1) = pamPicardSharp χ ϱ u₀ ξ Ξ (uSeq n) (uSSeq n) := fun _ ↦ ⟨rfl, rfl⟩
    -- Inductive bounds on iterates and consecutive differences
    have hind : ∀ n : ℕ,
        IsPamRegPair χ ϱ α T₀ (uSeq n) (uSSeq n) ∧
        IsPamBoundedPair χ ϱ α T₀ (B_heat + 2 * (1 - (1 / 2 : ℝ) ^ n) * B₀) (uSeq n) (uSSeq n) ∧
        uSeq n 0 = u₀ ∧
        IsPamBoundedPair χ ϱ α T₀ ((1 / 2 : ℝ) ^ n * B₀)
          (fun t ↦ uSeq (n + 1) t - uSeq n t) (fun t ↦ uSSeq (n + 1) t - uSSeq n t) := by
      intro n
      induction n with
      | zero =>
        have hc0 := hCon hT₀ hT₀m hB_heat hE bξ bX bΞ hht.2 hht.1
        have h0_le : C_init * torusBesovNorm χ ϱ α (torusHeatSemigroup 0 u₀) +
            C_con * T₀ ^ (min (α / 4) (1 - α)) * B_heat ≤ B₀ := by
          rw [torusHeatSemigroup_zero]
          have h1 := mul_le_mul_of_nonneg_right hcontr hB_heat
          dsimp only [B_heat, B₀]; linarith
        have hdiff0 : (fun t ↦ uSeq 1 t - uSeq 0 t) = pamPicardLin χ ϱ ξ Ξ (uSeq 0) (uSSeq 0) := by
          funext t; change (torusHeatSemigroup t u₀ + pamPicardLin _ _ _ _ _ _ t) -
            torusHeatSemigroup t u₀ = _; abel
        have hdiffS0 : (fun t ↦ uSSeq 1 t - uSSeq 0 t) =
            pamPicardLinSharp χ ϱ ξ Ξ (uSeq 0) (uSSeq 0) := by
          funext t; change (torusHeatSemigroup t u₀ + pamPicardLinSharp _ _ _ _ _ _ t) -
            torusHeatSemigroup t u₀ = _; abel
        refine ⟨hht.2, ?_, torusHeatSemigroup_zero u₀, ?_⟩
        · rw [pow_zero, sub_self, mul_zero, zero_mul, add_zero]; exact hht.1
        · simp only [Nat.zero_add, pow_zero, one_mul]
          rw [hdiff0, hdiffS0]; exact hc0.1.mono_B h0_le
      | succ n ih =>
        have hBn0 : 0 ≤ B_heat + 2 * (1 - (1 / 2 : ℝ) ^ n) * B₀ := by
          have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have hc_n := hCon hT₀ hT₀m hBn0 hE bξ bX bΞ ih.1 ih.2.1
        have hreg_s : IsPamRegPair χ ϱ α T₀ (uSeq (n + 1)) (uSSeq (n + 1)) :=
          hht.2.add hc_n.2
        have hbd_s : IsPamBoundedPair χ ϱ α T₀
            (B_heat + 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * B₀) (uSeq (n + 1)) (uSSeq (n + 1)) := by
          have hsum_eq : (B_heat + 2 * (1 - (1 / 2 : ℝ) ^ n) * B₀) + (1 / 2 : ℝ) ^ n * B₀ =
              B_heat + 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * B₀ := by ring
          have hadd := ih.2.1.add hα0 ih.2.2.2
          rw [hsum_eq] at hadd
          have heq1 : (fun t ↦ uSeq n t + (uSeq (n + 1) t - uSeq n t)) = uSeq (n + 1) := by
            funext t; abel
          have heq2 : (fun t ↦ uSSeq n t + (uSSeq (n + 1) t - uSSeq n t)) = uSSeq (n + 1) := by
            funext t; abel
          rwa [heq1, heq2] at hadd
        have hu0_s : uSeq (n + 1) 0 = u₀ := pamPicardMap_zero_time _ _ _ _ _ _ _
        have hBs0 : 0 ≤ B_heat + 2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) * B₀ := by
          have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have hc_diff := hCon hT₀ hT₀m (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n * B₀)
          hE bξ bX bΞ (hreg_s.sub ih.1) ih.2.2.2
        have hlin_sub := pamPicardLin_sub hLP hα_lo hα_hi hT₀ hBs0 hBs0 hBn0 hBn0 hE
          hreg_s ih.1 hbd_s.1 hbd_s.2.2 ih.2.1.1 ih.2.1.2.2
        have hdiff_le : C_init * torusBesovNorm χ ϱ α (uSeq (n + 1) 0 - uSeq n 0) +
            C_con * T₀ ^ (min (α / 4) (1 - α)) * ((1 / 2 : ℝ) ^ n * B₀) ≤
            (1 / 2 : ℝ) ^ (n + 1) * B₀ := by
          rw [hu0_s, ih.2.2.1, sub_self, torusBesovNorm_zero, mul_zero, zero_add]
          calc C_con * T₀ ^ (min (α / 4) (1 - α)) * ((1 / 2 : ℝ) ^ n * B₀)
              ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * B₀) :=
                mul_le_mul_of_nonneg_right hcontr (by positivity)
            _ = (1 / 2 : ℝ) ^ (n + 1) * B₀ := by ring
        have hcd := hc_diff.1.mono_B hdiff_le
        refine ⟨hreg_s, hbd_s, hu0_s, ?_, ?_, ?_⟩
        · intro t ht
          have heq : uSeq (n + 1 + 1) t - uSeq (n + 1) t =
              pamPicardLin χ ϱ ξ Ξ (fun s ↦ uSeq (n + 1) s - uSeq n s)
                (fun s ↦ uSSeq (n + 1) s - uSSeq n s) t := by
            rw [← (hlin_sub t ht).1]; change (torusHeatSemigroup t u₀ + _) -
              (torusHeatSemigroup t u₀ + _) = _; abel
          dsimp only; rw [heq]; exact hcd.1 t ht
        · intro s hs t ht y
          have heqt : uSeq (n + 1 + 1) t - uSeq (n + 1) t =
              pamPicardLin χ ϱ ξ Ξ (fun r ↦ uSeq (n + 1) r - uSeq n r)
                (fun r ↦ uSSeq (n + 1) r - uSSeq n r) t := by
            rw [← (hlin_sub t ht).1]; change (torusHeatSemigroup t u₀ + _) -
              (torusHeatSemigroup t u₀ + _) = _; abel
          have heqs : uSeq (n + 1 + 1) s - uSeq (n + 1) s =
              pamPicardLin χ ϱ ξ Ξ (fun r ↦ uSeq (n + 1) r - uSeq n r)
                (fun r ↦ uSSeq (n + 1) r - uSSeq n r) s := by
            rw [← (hlin_sub s hs).1]; change (torusHeatSemigroup s u₀ + _) -
              (torusHeatSemigroup s u₀ + _) = _; abel
          dsimp only; rw [heqt, heqs]; exact hcd.2.1 s hs t ht y
        · intro t ht
          have heq : uSSeq (n + 1 + 1) t - uSSeq (n + 1) t =
              pamPicardLinSharp χ ϱ ξ Ξ (fun s ↦ uSeq (n + 1) s - uSeq n s)
                (fun s ↦ uSSeq (n + 1) s - uSSeq n s) t := by
            rw [← (hlin_sub t ⟨ht.1.le, ht.2⟩).2]; change (torusHeatSemigroup t u₀ + _) -
              (torusHeatSemigroup t u₀ + _) = _; abel
          dsimp only; rw [heq]; exact hcd.2.2 t ht
    -- Telescoping Cauchy bound for `n ≤ m`
    have hteles : ∀ n k : ℕ,
        IsPamBoundedPair χ ϱ α T₀ (2 * (1 / 2 : ℝ) ^ n * B₀)
          (fun t ↦ uSeq (n + k) t - uSeq n t) (fun t ↦ uSSeq (n + k) t - uSSeq n t) := by
      intro n k
      suffices h : IsPamBoundedPair χ ϱ α T₀
          (2 * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) * B₀)
          (fun t ↦ uSeq (n + k) t - uSeq n t) (fun t ↦ uSSeq (n + k) t - uSSeq n t) by
        refine h.mono_B ?_
        have h1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
        have h2 : 0 ≤ 2 * (1 / 2 : ℝ) ^ n * B₀ := by positivity
        nlinarith
      induction k with
      | zero =>
        simp only [Nat.add_zero, sub_self, pow_zero, mul_zero, zero_mul]
        exact ⟨fun _ _ ↦ ⟨MemTorusBesovHolder.zero _ _ _, by simp⟩,
          fun _ _ _ _ _ ↦ by simp, fun _ _ ↦ ⟨MemTorusBesovHolder.zero _ _ _, by simp⟩⟩
      | succ k ihk =>
        have hadd := ihk.add hα0 (hind (n + k)).2.2.2
        have hsum_eq : 2 * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) * B₀ +
            (1 / 2 : ℝ) ^ (n + k) * B₀ =
            2 * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1)) * B₀ := by
          rw [pow_add]; ring
        rw [hsum_eq] at hadd
        have h1 : (fun t ↦ (uSeq (n + k) t - uSeq n t) + (uSeq (n + k + 1) t - uSeq (n + k) t)) =
            (fun t ↦ uSeq (n + (k + 1)) t - uSeq n t) := by
          funext t; rw [Nat.add_assoc]; abel
        have h2 : (fun t ↦ (uSSeq (n + k) t - uSSeq n t) +
              (uSSeq (n + k + 1) t - uSSeq (n + k) t)) =
            (fun t ↦ uSSeq (n + (k + 1)) t - uSSeq n t) := by
          funext t; rw [Nat.add_assoc]; abel
        rwa [h1, h2] at hadd
    have hpow_lim : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * B₀) atTop (𝓝 0) := by
      have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa only [mul_zero, zero_mul] using (hhalf.const_mul 2).mul_const B₀
    -- Pass to the uniform limit `u` in `C^α` on `[0, T₀]`
    have hu_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T₀,
        torusBesovNorm χ ϱ α (uSeq m t - uSeq n t) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
      refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
      have hNlt : 2 * (1 / 2 : ℝ) ^ N * B₀ < ε := by
        have h := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      rcases le_total n m with hnm | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        have hb := ((hteles n k).1 t ht).2
        have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        have : 2 * (1 / 2 : ℝ) ^ n * B₀ ≤ 2 * (1 / 2 : ℝ) ^ N * B₀ := by nlinarith
        linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        have hb := ((hteles m k).1 t ht).2
        rw [show uSeq m t - uSeq (m + k) t = -(uSeq (m + k) t - uSeq m t) by abel,
          torusBesovNorm_neg]
        have hle : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        have : 2 * (1 / 2 : ℝ) ^ m * B₀ ≤ 2 * (1 / 2 : ℝ) ^ N * B₀ := by nlinarith
        linarith
    obtain ⟨u, hu_mem, hu_unif, _⟩ := exists_limit_of_uniform_cauchy_besov hLP α
      (fun n t ht ↦ ((hind n).2.1.1 t ht).1) hu_cauchy
    have hu_cont_Ioc : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀) u := by
      refine ⟨fun t ht ↦ hu_mem t ⟨ht.1.le, ht.2⟩, fun t₀ ht₀ ↦ ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := hu_unif (ε / 3) (by positivity)
      obtain ⟨δ, hδ, hball⟩ := (Metric.tendsto_nhdsWithin_nhds.mp ((hind N).1.1.2 t₀ ht₀))
        (ε / 3) (by positivity)
      refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
      have h1 := hN N le_rfl t ⟨ht.1.le, ht.2⟩
      have h2 := hN N le_rfl t₀ ⟨ht₀.1.le, ht₀.2⟩
      have h3 := hball ht hdt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at h3
      have htri1 := torusBesovNorm_add_le α ((hu_mem t ⟨ht.1.le, ht.2⟩).sub
        ((hind N).2.1.1 t ⟨ht.1.le, ht.2⟩).1)
        (((hind N).2.1.1 t ⟨ht.1.le, ht.2⟩).1.sub (hu_mem t₀ ⟨ht₀.1.le, ht₀.2⟩))
      have htri2 := torusBesovNorm_add_le α (((hind N).2.1.1 t ⟨ht.1.le, ht.2⟩).1.sub
        ((hind N).2.1.1 t₀ ⟨ht₀.1.le, ht₀.2⟩).1)
        (((hind N).2.1.1 t₀ ⟨ht₀.1.le, ht₀.2⟩).1.sub (hu_mem t₀ ⟨ht₀.1.le, ht₀.2⟩))
      rw [show (u t - uSeq N t) + (uSeq N t - u t₀) = u t - u t₀ by abel] at htri1
      rw [show (uSeq N t - uSeq N t₀) + (uSeq N t₀ - u t₀) = uSeq N t - u t₀ by abel] at htri2
      rw [show u t - uSeq N t = -(uSeq N t - u t) by abel, torusBesovNorm_neg] at htri1
      linarith
    -- Pass to the weighted uniform limit `vLim` and define `uSharp t = t^(-α/2) • vLim t`
    let vSeq : ℕ → ℝ → TorusDistribution 2 := fun n t ↦ ((t ^ (α / 2) : ℝ) : ℂ) • uSSeq n t
    have hv_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Set.Ioc 0 T₀,
        torusBesovNorm χ ϱ (2 * α) (vSeq m t - vSeq n t) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
      refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
      have hNlt : 2 * (1 / 2 : ℝ) ^ N * B₀ < ε := by
        have h := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      have hsm : torusBesovNorm χ ϱ (2 * α) (vSeq m t - vSeq n t) ≤
          t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (uSSeq m t - uSSeq n t) := by
        have heq : vSeq m t - vSeq n t = ((t ^ (α / 2) : ℝ) : ℂ) • (uSSeq m t - uSSeq n t) := by
          dsimp only [vSeq]; rw [smul_sub]
        rw [heq]
        refine (torusBesovNorm_smul_le (2 * α) _ (((hind m).2.1.2.2 t ht).1.sub
          ((hind n).2.1.2.2 t ht).1)).trans_eq ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      rcases le_total n m with hnm | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        have hb := ((hteles n k).2.2 t ht).2
        have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        have : 2 * (1 / 2 : ℝ) ^ n * B₀ ≤ 2 * (1 / 2 : ℝ) ^ N * B₀ := by nlinarith
        linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        have hb := ((hteles m k).2.2 t ht).2
        rw [show uSSeq m t - uSSeq (m + k) t = -(uSSeq (m + k) t - uSSeq m t) by abel,
          torusBesovNorm_neg] at hsm
        have hle : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        have : 2 * (1 / 2 : ℝ) ^ m * B₀ ≤ 2 * (1 / 2 : ℝ) ^ N * B₀ := by nlinarith
        linarith
    obtain ⟨vLim, hv_mem, hv_unif, _⟩ := exists_limit_of_uniform_cauchy_besov hLP (2 * α)
      (fun n t ht ↦ ((hind n).2.1.2.2 t ht).1.smul _) hv_cauchy
    let uSharp : ℝ → TorusDistribution 2 := fun t ↦ ((t ^ (-(α / 2)) : ℝ) : ℂ) • vLim t
    have huS_mem : ∀ t ∈ Set.Ioc 0 T₀, MemTorusBesovHolder χ ϱ (2 * α) (uSharp t) := fun t ht ↦
      (hv_mem t ht).smul _
    have hv_diff_le : ∀ n : ℕ, ∀ t ∈ Set.Ioc 0 T₀,
        t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (uSSeq n t - uSharp t) ≤
          torusBesovNorm χ ϱ (2 * α) (vSeq n t - vLim t) := fun n t ht ↦ by
      have heq : uSSeq n t - uSharp t = ((t ^ (-(α / 2)) : ℝ) : ℂ) • (vSeq n t - vLim t) := by
        dsimp only [vSeq, uSharp]
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add ht.1, neg_add_cancel,
          Real.rpow_zero, Complex.ofReal_one, one_smul]
      rw [heq]
      have h1 := torusBesovNorm_smul_le (2 * α) ((t ^ (-(α / 2)) : ℝ) : ℂ)
        ((((hind n).2.1.2.2 t ht).1.smul ((t ^ (α / 2) : ℝ) : ℂ)).sub (hv_mem t ht))
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h1
      calc t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
            (((t ^ (-(α / 2)) : ℝ) : ℂ) • (vSeq n t - vLim t))
          ≤ t ^ (α / 2) * (t ^ (-(α / 2)) * torusBesovNorm χ ϱ (2 * α) (vSeq n t - vLim t)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.1.le _)
        _ = (t ^ (α / 2) * t ^ (-(α / 2))) * torusBesovNorm χ ϱ (2 * α) (vSeq n t - vLim t) := by
            ring
        _ = torusBesovNorm χ ϱ (2 * α) (vSeq n t - vLim t) := by
            rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, one_mul]
    -- Quantitative error bound `IsPamBoundedPair ... (2 * (1/2)^n * B₀)` for the limit error
    have herr_bd : ∀ n : ℕ, IsPamBoundedPair χ ϱ α T₀ (2 * (1 / 2 : ℝ) ^ n * B₀)
        (fun t ↦ uSeq n t - u t) (fun t ↦ uSSeq n t - uSharp t) := by
      intro n
      refine ⟨fun t ht ↦ ⟨((hind n).2.1.1 t ht).1.sub (hu_mem t ht), ?_⟩,
        fun s hs t ht y ↦ ?_,
        fun t ht ↦ ⟨((hind n).2.1.2.2 t ht).1.sub (huS_mem t ht), ?_⟩⟩
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := hu_unif ε hε
        let m : ℕ := max n N
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left n N)
        have hm_eq : m = n + k := hk
        have htri := torusBesovNorm_add_le α (((hind n).2.1.1 t ht).1.sub ((hind m).2.1.1 t ht).1)
          (((hind m).2.1.1 t ht).1.sub (hu_mem t ht))
        rw [show (uSeq n t - uSeq m t) + (uSeq m t - u t) = uSeq n t - u t by abel] at htri
        have h1 : torusBesovNorm χ ϱ α (uSeq n t - uSeq m t) ≤ 2 * (1 / 2 : ℝ) ^ n * B₀ := by
          rw [hm_eq, show uSeq n t - uSeq (n + k) t = -(uSeq (n + k) t - uSeq n t) by abel,
            torusBesovNorm_neg]
          exact ((hteles n k).1 t ht).2
        linarith [hN m (le_max_right n N) t ht]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hrα : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
        let Crep : ℝ := (2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹
        have hCrep : 0 < Crep := by have : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hrα; positivity
        obtain ⟨N, hN⟩ := hu_unif (ε / (2 * Crep)) (by positivity)
        let m : ℕ := max n N
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left n N)
        have hm_eq : m = n + k := hk
        have hsplit : (uSeq n t - u t) - (uSeq n s - u s) =
            -((uSeq m t - uSeq n t) - (uSeq m s - uSeq n s)) +
            ((uSeq m t - u t) - (uSeq m s - u s)) := by abel
        have hmemA : MemTorusBesovHolder χ ϱ α ((uSeq m t - uSeq n t) - (uSeq m s - uSeq n s)) :=
          (((hind m).2.1.1 t ht).1.sub ((hind n).2.1.1 t ht).1).sub
            (((hind m).2.1.1 s hs).1.sub ((hind n).2.1.1 s hs).1)
        have hmemB : MemTorusBesovHolder χ ϱ α ((uSeq m t - u t) - (uSeq m s - u s)) :=
          (((hind m).2.1.1 t ht).1.sub (hu_mem t ht)).sub
            (((hind m).2.1.1 s hs).1.sub (hu_mem s hs))
        rw [hsplit, torusContinuousRep_add hα0 hmemA.neg hmemB]
        have hneg_rep : torusContinuousRep χ ϱ
            (-((uSeq m t - uSeq n t) - (uSeq m s - uSeq n s))) y =
            -torusContinuousRep χ ϱ ((uSeq m t - uSeq n t) - (uSeq m s - uSeq n s)) y := by
          have h := torusContinuousRep_sub hα0 (MemTorusBesovHolder.zero χ ϱ α) hmemA y
          simpa using h
        have hA : ‖torusContinuousRep χ ϱ
            (-((uSeq m t - uSeq n t) - (uSeq m s - uSeq n s))) y‖ ≤
            2 * (1 / 2 : ℝ) ^ n * B₀ * |t - s| ^ (α / 2) := by
          rw [hneg_rep, norm_neg, hm_eq]
          exact (hteles n k).2.1 s hs t ht y
        have hB : ‖torusContinuousRep χ ϱ ((uSeq m t - u t) - (uSeq m s - u s)) y‖ ≤ ε := by
          rw [torusContinuousRep_sub hα0 (((hind m).2.1.1 t ht).1.sub (hu_mem t ht))
            (((hind m).2.1.1 s hs).1.sub (hu_mem s hs)) y]
          have ht1 :=
            (norm_torusContinuousRep_le hα0 (((hind m).2.1.1 t ht).1.sub (hu_mem t ht)) y).trans
              (mul_le_mul_of_nonneg_left (hN m (le_max_right n N) t ht) hCrep.le)
          have hs1 :=
            (norm_torusContinuousRep_le hα0 (((hind m).2.1.1 s hs).1.sub (hu_mem s hs)) y).trans
              (mul_le_mul_of_nonneg_left (hN m (le_max_right n N) s hs) hCrep.le)
          have hcalc : Crep * (ε / (2 * Crep)) = ε / 2 := by field_simp [hCrep.ne']
          linarith [norm_sub_le (torusContinuousRep χ ϱ (uSeq m t - u t) y)
            (torusContinuousRep χ ϱ (uSeq m s - u s) y)]
        exact (norm_add_le _ _).trans (add_le_add hA hB)
      · refine (hv_diff_le n t ht).trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        obtain ⟨N, hN⟩ := hv_unif ε hε
        let m : ℕ := max n N
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left n N)
        let c : ℂ := ((t ^ (α / 2) : ℝ) : ℂ)
        have htri := torusBesovNorm_add_le (2 * α)
          ((((hind n).2.1.2.2 t ht).1.smul c).sub (((hind m).2.1.2.2 t ht).1.smul c))
          ((((hind m).2.1.2.2 t ht).1.smul c).sub (hv_mem t ht))
        rw [show (vSeq n t - vSeq m t) + (vSeq m t - vLim t) = vSeq n t - vLim t by abel] at htri
        have h1 : torusBesovNorm χ ϱ (2 * α) (vSeq n t - vSeq m t) ≤ 2 * (1 / 2 : ℝ) ^ n * B₀ := by
          have hm_eq : m = n + k := hk
          have heq : vSeq n t - vSeq m t = -(c • (uSSeq m t - uSSeq n t)) := by
            dsimp only [vSeq, c]; rw [smul_sub, neg_sub]
          rw [heq, torusBesovNorm_neg, hm_eq]
          refine (torusBesovNorm_smul_le (2 * α) c (((hteles n k).2.2 t ht).1)).trans ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le (α / 2))]
          exact ((hteles n k).2.2 t ht).2
        linarith [hN m (le_max_right n N) t ht]
    -- Boundedness and regularity of `(u, uSharp)`
    have hu_bd : IsPamBoundedPair χ ϱ α T₀ (C_grow * torusBesovNorm χ ϱ α u₀) u uSharp := by
      rw [← hBg_eq]
      have hadd := hht.1.add hα0 (herr_bd 0)
      have heq1 : (fun t ↦ torusHeatSemigroup t u₀ - (uSeq 0 t - u t)) = u := by
        funext t; change torusHeatSemigroup t u₀ - (torusHeatSemigroup t u₀ - u t) = u t; abel
      have heq2 : (fun t ↦ torusHeatSemigroup t u₀ - (uSSeq 0 t - uSharp t)) = uSharp := by
        funext t; change torusHeatSemigroup t u₀ - (torusHeatSemigroup t u₀ - uSharp t) = uSharp t
        abel
      have hsub := hht.1.sub hα0 (herr_bd 0)
      rw [heq1, heq2, pow_zero, mul_one] at hsub
      exact hsub
    have huS_cont_mid : IsContOnTorusBesov χ ϱ ((α + 2) / 2) (Set.Ioc 0 T₀) uSharp := by
      refine ⟨fun t ht ↦ (huS_mem t ht).mono (by linarith), fun t₀ ht₀ ↦ ?_⟩
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let K_sc : ℝ := (2 : ℝ) ^ (2 * α - (α + 2) / 2) * (t₀ / 2) ^ (-(α / 2))
      have hK_sc : 0 < K_sc := by have : 0 < t₀ / 2 := half_pos ht₀.1; positivity
      obtain ⟨N, hN⟩ := hv_unif (ε / (3 * K_sc)) (by positivity)
      obtain ⟨δ, hδ, hball⟩ := (Metric.tendsto_nhdsWithin_nhds.mp ((hind N).1.2.2 t₀ ht₀))
        (ε / 3) (by positivity)
      refine ⟨min (t₀ / 2) δ, lt_min (half_pos ht₀.1) hδ, fun t ht hdt ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
      rw [Real.dist_eq] at hdt
      have ht_lo : t₀ / 2 < t := by
        have := lt_of_lt_of_le hdt (min_le_left _ _); rw [abs_lt] at this; linarith
      have hdt_δ : dist t t₀ < δ := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hdt (min_le_right _ _)
      have hbd_pt : ∀ s ∈ Set.Ioc 0 T₀, t₀ / 2 ≤ s →
          torusBesovNorm χ ϱ ((α + 2) / 2) (uSSeq N s - uSharp s) ≤ ε / 3 := fun s hs hslo ↦ by
        have h1 := torusBesovNorm_le_of_le (by linarith : (α + 2) / 2 ≤ 2 * α)
          (((hind N).2.1.2.2 s hs).1.sub (huS_mem s hs))
        have h2 := (hv_diff_le N s hs).trans (hN N le_rfl s hs)
        have h3 : torusBesovNorm χ ϱ (2 * α) (uSSeq N s - uSharp s) ≤
            (t₀ / 2) ^ (-(α / 2)) * (ε / (3 * K_sc)) := by
          have hm := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs.1.le (-(α / 2)))
          rw [← mul_assoc, ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, one_mul] at hm
          exact hm.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (half_pos ht₀.1) hslo (by linarith)) (by positivity))
        calc torusBesovNorm χ ϱ ((α + 2) / 2) (uSSeq N s - uSharp s)
            ≤ (2 : ℝ) ^ (2 * α - (α + 2) / 2) * ((t₀ / 2) ^ (-(α / 2)) * (ε / (3 * K_sc))) :=
              h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = K_sc * (ε / (3 * K_sc)) := by dsimp only [K_sc]; ring
          _ = ε / 3 := by field_simp [hK_sc.ne']
      have h1 := hbd_pt t ht ht_lo.le
      have h2 := hbd_pt t₀ ht₀ (by linarith [ht₀.1])
      have h3 := hball ht hdt_δ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at h3
      have htri1 := torusBesovNorm_add_le ((α + 2) / 2)
        (((huS_mem t ht).mono (by linarith)).sub ((hind N).1.2.1 t ht))
        (((hind N).1.2.1 t ht).sub ((huS_mem t₀ ht₀).mono (by linarith)))
      have htri2 := torusBesovNorm_add_le ((α + 2) / 2)
        (((hind N).1.2.1 t ht).sub ((hind N).1.2.1 t₀ ht₀))
        (((hind N).1.2.1 t₀ ht₀).sub ((huS_mem t₀ ht₀).mono (by linarith)))
      rw [show (uSharp t - uSSeq N t) + (uSSeq N t - uSharp t₀) = uSharp t - uSharp t₀ by abel]
        at htri1
      rw [show (uSSeq N t - uSSeq N t₀) + (uSSeq N t₀ - uSharp t₀) = uSSeq N t - uSharp t₀ by abel]
        at htri2
      rw [show uSharp t - uSSeq N t = -(uSSeq N t - uSharp t) by abel, torusBesovNorm_neg] at htri1
      linarith
    have hu_reg : IsPamRegPair χ ϱ α T₀ u uSharp := ⟨hu_cont_Ioc, huS_cont_mid⟩
    have hu0_eq : u 0 = u₀ := by
      have h0 : torusBesovNorm χ ϱ α (u₀ - u 0) = 0 := by
        refine le_antisymm ?_ (torusBesovNorm_nonneg _ _ _ _)
        refine ge_of_tendsto' hpow_lim fun n ↦ ?_
        rw [← (hind n).2.2.1]
        exact ((herr_bd n).1 0 ⟨le_rfl, hT₀.le⟩).2
      exact (sub_eq_zero.mp (eq_zero_of_torusBesovNorm_eq_zero hLP
        (hu₀.sub (hu_mem 0 ⟨le_rfl, hT₀.le⟩)) h0)).symm
    -- Fixed point identities via contraction applied to `(uSeq n - u, uSSeq n - uSharp)`
    have hBg0 : 0 ≤ C_grow * torusBesovNorm χ ϱ α u₀ :=
      mul_nonneg (by positivity) (torusBesovNorm_nonneg _ _ _ _)
    have hcon_u := hCon hT₀ hT₀m hBg0 hE bξ bX bΞ hu_reg hu_bd
    have hmild : ∀ t ∈ Set.Icc 0 T₀,
        u t = torusHeatSemigroup t u₀ + pamPicardLin χ ϱ ξ Ξ u uSharp t := by
      intro t ht
      have hmem_rhs : MemTorusBesovHolder χ ϱ α (pamPicardMap χ ϱ u₀ ξ Ξ u uSharp t) :=
        (hht.1.1 t ht).1.add (hcon_u.1.1 t ht).1
      have hzero : torusBesovNorm χ ϱ α (u t - pamPicardMap χ ϱ u₀ ξ Ξ u uSharp t) = 0 := by
        refine le_antisymm ?_ (torusBesovNorm_nonneg _ _ _ _)
        refine ge_of_tendsto' hpow_lim fun n ↦ ?_
        have hBn0 : 0 ≤ B_heat + 2 * (1 - (1 / 2 : ℝ) ^ n) * B₀ := by
          have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have hsub_lin := (pamPicardLin_sub hLP hα_lo hα_hi hT₀ hBn0 hBn0 hBg0 hBg0 hE
          (hind n).1 hu_reg (hind n).2.1.1 (hind n).2.1.2.2 hu_bd.1 hu_bd.2.2 t ht).1
        have hce := (hCon hT₀ hT₀m (by positivity : 0 ≤ 2 * (1 / 2 : ℝ) ^ n * B₀)
          hE bξ bX bΞ ((hind n).1.sub hu_reg) (herr_bd n)).1.1 t ht
        have heq_map : uSeq (n + 1) t - pamPicardMap χ ϱ u₀ ξ Ξ u uSharp t =
            pamPicardLin χ ϱ ξ Ξ (fun s ↦ uSeq n s - u s) (fun s ↦ uSSeq n s - uSharp s) t := by
          rw [← hsub_lin]; change (torusHeatSemigroup t u₀ + _) -
            (torusHeatSemigroup t u₀ + _) = _; abel
        have h1 : torusBesovNorm χ ϱ α (uSeq (n + 1) t - pamPicardMap χ ϱ u₀ ξ Ξ u uSharp t) ≤
            (1 / 2 : ℝ) ^ n * B₀ := by
          rw [heq_map]
          refine hce.2.trans ?_
          rw [(hind n).2.2.1, hu0_eq, sub_self, torusBesovNorm_zero, mul_zero, zero_add]
          calc C_con * T₀ ^ (min (α / 4) (1 - α)) * (2 * (1 / 2 : ℝ) ^ n * B₀)
              ≤ (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ n * B₀) :=
                mul_le_mul_of_nonneg_right hcontr (by positivity)
            _ = (1 / 2 : ℝ) ^ n * B₀ := by ring
        have h2 : torusBesovNorm χ ϱ α (u t - uSeq (n + 1) t) ≤ (1 / 2 : ℝ) ^ n * B₀ := by
          rw [show u t - uSeq (n + 1) t = -(uSeq (n + 1) t - u t) by abel, torusBesovNorm_neg]
          refine ((herr_bd (n + 1)).1 t ht).2.trans_eq (by ring)
        have htri := torusBesovNorm_add_le α ((hu_mem t ht).sub ((hind (n + 1)).2.1.1 t ht).1)
          (((hind (n + 1)).2.1.1 t ht).1.sub hmem_rhs)
        rw [show (u t - uSeq (n + 1) t) + (uSeq (n + 1) t - pamPicardMap χ ϱ u₀ ξ Ξ u uSharp t) =
          u t - pamPicardMap χ ϱ u₀ ξ Ξ u uSharp t by abel] at htri
        linarith
      exact sub_eq_zero.mp
        (eq_zero_of_torusBesovNorm_eq_zero hLP ((hu_mem t ht).sub hmem_rhs) hzero)
    have hpara : ∀ t ∈ Set.Ioc 0 T₀,
        u t = torusParaproduct χ ϱ (u t) (torusBesselInv ξ) + uSharp t := by
      intro t ht
      have hmem_rhs : MemTorusBesovHolder χ ϱ (2 * α) (pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t) :=
        (hht.1.2.2 t ht).1.add (hcon_u.1.2.2 t ht).1
      have hzero : t ^ (α / 2) *
          torusBesovNorm χ ϱ (2 * α) (uSharp t - pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t) = 0 := by
        refine le_antisymm ?_ (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (torusBesovNorm_nonneg _ _ _ _))
        refine ge_of_tendsto' hpow_lim fun n ↦ ?_
        have hBn0 : 0 ≤ B_heat + 2 * (1 - (1 / 2 : ℝ) ^ n) * B₀ := by
          have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have hsub_sh := (pamPicardLin_sub hLP hα_lo hα_hi hT₀ hBn0 hBn0 hBg0 hBg0 hE
          (hind n).1 hu_reg (hind n).2.1.1 (hind n).2.1.2.2 hu_bd.1 hu_bd.2.2 t
          ⟨ht.1.le, ht.2⟩).2
        have hce := (hCon hT₀ hT₀m (by positivity : 0 ≤ 2 * (1 / 2 : ℝ) ^ n * B₀)
          hE bξ bX bΞ ((hind n).1.sub hu_reg) (herr_bd n)).1.2.2 t ht
        have heq_sh : uSSeq (n + 1) t - pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t =
            pamPicardLinSharp χ ϱ ξ Ξ (fun s ↦ uSeq n s - u s)
              (fun s ↦ uSSeq n s - uSharp s) t := by
          rw [← hsub_sh]; change (torusHeatSemigroup t u₀ + _) -
            (torusHeatSemigroup t u₀ + _) = _; abel
        have h1 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
            (uSSeq (n + 1) t - pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t) ≤ (1 / 2 : ℝ) ^ n * B₀ := by
          rw [heq_sh]
          refine hce.2.trans ?_
          rw [(hind n).2.2.1, hu0_eq, sub_self, torusBesovNorm_zero, mul_zero, zero_add]
          calc C_con * T₀ ^ (min (α / 4) (1 - α)) * (2 * (1 / 2 : ℝ) ^ n * B₀)
              ≤ (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ n * B₀) :=
                mul_le_mul_of_nonneg_right hcontr (by positivity)
            _ = (1 / 2 : ℝ) ^ n * B₀ := by ring
        have h2 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (uSharp t - uSSeq (n + 1) t) ≤
            (1 / 2 : ℝ) ^ n * B₀ := by
          rw [show uSharp t - uSSeq (n + 1) t = -(uSSeq (n + 1) t - uSharp t) by abel,
            torusBesovNorm_neg]
          refine ((herr_bd (n + 1)).2.2 t ht).2.trans_eq (by ring)
        have htri := mul_le_mul_of_nonneg_left
          (torusBesovNorm_add_le (2 * α) ((huS_mem t ht).sub ((hind (n + 1)).2.1.2.2 t ht).1)
            (((hind (n + 1)).2.1.2.2 t ht).1.sub hmem_rhs)) (Real.rpow_nonneg ht.1.le (α / 2))
        rw [show (uSharp t - uSSeq (n + 1) t) +
            (uSSeq (n + 1) t - pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t) =
            uSharp t - pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t by abel] at htri
        linarith
      have hnorm0 : torusBesovNorm χ ϱ (2 * α)
          (uSharp t - pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos ht.1 _).ne'
      have huS_eq : uSharp t = pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t :=
        sub_eq_zero.mp (eq_zero_of_torusBesovNorm_eq_zero hLP ((huS_mem t ht).sub hmem_rhs) hnorm0)
      rw [huS_eq, pamPicardSharp_apply, pamPicardLinSharp_apply, hmild t ⟨ht.1.le, ht.2⟩]; abel
    exact ⟨u, uSharp, isPamMildSolution_of_fixedPoint hLP hα_lo hα_hi hT₀ hBg0 hu₀ hE hu_reg hu_bd
      hpara hmild, hu_bd⟩
  · -- Part 2: Local uniqueness via contraction on the difference `(v₁ - v₂, v₁S - v₂S)`
    intro v₁ v₁S v₂ v₂S hsol₁ hsol₂
    obtain ⟨hr₁, B₁, hB₁, hb₁⟩ :=
      isPamBoundedPair_of_isPamMildSolution hLP hα_lo hα_hi hT₀ hu₀ hE hsol₁
    obtain ⟨hr₂, B₂, hB₂, hb₂⟩ :=
      isPamBoundedPair_of_isPamMildSolution hLP hα_lo hα_hi hT₀ hu₀ hE hsol₂
    let w : ℝ → TorusDistribution 2 := fun t ↦ v₁ t - v₂ t
    let wS : ℝ → TorusDistribution 2 := fun t ↦ v₁S t - v₂S t
    let B₀ : ℝ := B₁ + B₂
    have hB₀ : 0 ≤ B₀ := add_nonneg hB₁ hB₂
    have hw_reg : IsPamRegPair χ ϱ α T₀ w wS := hr₁.sub hr₂
    have hw_bd0 : IsPamBoundedPair χ ϱ α T₀ B₀ w wS := hb₁.sub hα0 hb₂
    have hw0 : w 0 = 0 := by
      dsimp only [w]; rw [hsol₁.initial_eq hT₀.le, hsol₂.initial_eq hT₀.le, sub_self]
    have hsub := pamPicardLin_sub hLP hα_lo hα_hi hT₀ hB₁ hB₁ hB₂ hB₂ hE hr₁ hr₂
      hb₁.1 hb₁.2.2 hb₂.1 hb₂.2.2
    have hw_eq : ∀ t ∈ Set.Icc 0 T₀, w t = pamPicardLin χ ϱ ξ Ξ w wS t := fun t ht ↦ by
      rw [← (hsub t ht).1, pamPicardLin_apply, pamPicardLin_apply]
      dsimp only [w]
      rw [(hsol₁.2.2.2.2.2.2.2 t ht).2, (hsol₂.2.2.2.2.2.2.2 t ht).2]; abel
    have hwS_eq : ∀ t ∈ Set.Ioc 0 T₀, wS t = pamPicardLinSharp χ ϱ ξ Ξ w wS t := fun t ht ↦ by
      rw [← (hsub t ⟨ht.1.le, ht.2⟩).2, pamPicardLinSharp_apply, pamPicardLinSharp_apply,
        pamPicardLin_apply, pamPicardLin_apply]
      dsimp only [wS]
      have hp1 : v₁S t = v₁ t - torusParaproduct χ ϱ (v₁ t) (torusBesselInv ξ) :=
        (sub_eq_of_eq_add' (hsol₁.2.2.2.2.2.2.1 t ht)).symm
      have hp2 : v₂S t = v₂ t - torusParaproduct χ ϱ (v₂ t) (torusBesselInv ξ) :=
        (sub_eq_of_eq_add' (hsol₂.2.2.2.2.2.2.1 t ht)).symm
      rw [hp1, hp2, (hsol₁.2.2.2.2.2.2.2 t ⟨ht.1.le, ht.2⟩).2,
        (hsol₂.2.2.2.2.2.2.2 t ⟨ht.1.le, ht.2⟩).2]
      abel
    have hiter : ∀ n : ℕ, IsPamBoundedPair χ ϱ α T₀ ((1 / 2 : ℝ) ^ n * B₀) w wS := by
      intro n
      induction n with
      | zero => simpa using hw_bd0
      | succ n ihn =>
        have hc := (hCon hT₀ hT₀m (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n * B₀) hE bξ bX bΞ
          hw_reg ihn).1
        have hle : C_init * torusBesovNorm χ ϱ α (w 0) +
            C_con * T₀ ^ (min (α / 4) (1 - α)) * ((1 / 2 : ℝ) ^ n * B₀) ≤
            (1 / 2 : ℝ) ^ (n + 1) * B₀ := by
          rw [hw0, torusBesovNorm_zero, mul_zero, zero_add]
          calc C_con * T₀ ^ (min (α / 4) (1 - α)) * ((1 / 2 : ℝ) ^ n * B₀)
              ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * B₀) :=
                mul_le_mul_of_nonneg_right hcontr (by positivity)
            _ = (1 / 2 : ℝ) ^ (n + 1) * B₀ := by ring
        have hcm := hc.mono_B hle
        exact ⟨fun t ht ↦ hw_eq t ht ▸ hcm.1 t ht,
          fun s hs t ht y ↦ hw_eq s hs ▸ hw_eq t ht ▸ hcm.2.1 s hs t ht y,
          fun t ht ↦ hwS_eq t ht ▸ hcm.2.2 t ht⟩
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * B₀) atTop (𝓝 0) := by
      have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa only [zero_mul] using hhalf.mul_const B₀
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 : torusBesovNorm χ ϱ α (w t) = 0 :=
        le_antisymm (ge_of_tendsto' hlim fun n ↦ ((hiter n).1 t ht).2)
          (torusBesovNorm_nonneg _ _ _ _)
      exact sub_eq_zero.mp (eq_zero_of_torusBesovNorm_eq_zero hLP (hw_bd0.1 t ht).1 h0)
    · have h0 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (wS t) = 0 :=
        le_antisymm (ge_of_tendsto' hlim fun n ↦ ((hiter n).2.2 t ht).2)
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (torusBesovNorm_nonneg _ _ _ _))
      have hn0 : torusBesovNorm χ ϱ (2 * α) (wS t) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos ht.1 _).ne'
      exact sub_eq_zero.mp (eq_zero_of_torusBesovNorm_eq_zero hLP (hw_bd0.2.2 t ht).1 hn0)

end LocalWellPosedness

end ProbabilityTheory
