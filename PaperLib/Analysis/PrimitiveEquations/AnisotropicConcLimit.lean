module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicConcGalerkin

/-!
# Spectral Limit for the $\varepsilon$-Anisotropic Concentration

This module proves the uniform $O(1/(N+1)^2)$ $L^2$ Cauchy bound for the linear concentration
Galerkin approximations (`concGalerkinSol_l2_cauchy`) and passes to the local spectral limit on
`[0, T]` (`exists_spectralConcLocalSol`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.PrimitiveEquations

@[expose] public section

/-! ### 1. Uniform-in-time $O(1/(N+1)^2)$ $L^2$ Cauchy bound -/

section ConcCauchy

private lemma continuous_concState_apply (N : ℕ) (k : ModeBoxSub N) :
    Continuous (fun x : ConcState N ↦ x k) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact norm_le_pi_norm (x - y) k).continuous

/-- Uniform-in-$t \in [0, T]$ $O(1/(N+1)^2)$ $L^2$ Cauchy bound for the unclamped linear
concentration Galerkin solutions. -/
theorem concGalerkinSol_l2_cauchy {K₁ K₂ K₃ L₁ L₂ h ε T Ba S2 C0 U Ca : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hT : 0 ≤ T)
    (hBa : 0 ≤ Ba) (hS2 : 0 ≤ S2) (hC0 : 0 ≤ C0) (hU : 0 ≤ U) (hCa : 0 ≤ Ca)
    {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ}
    (ha_bdd : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), ‖a t i k‖ ≤ U)
    (ha_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3),
      ‖a t₁ i k - a t₂ i k‖ ≤ Ca * |t₁ - t₂|)
    (ha_herm : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), a t i (-k) = starRingEnd ℂ (a t i k))
    (ha_even0 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 0 (modeVertReflect k) = a t 0 k)
    (ha_even1 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 1 (modeVertReflect k) = a t 1 k)
    (ha_odd2 : ∀ t ∈ Icc 0 T, ∀ k : Mode3, a t 2 (modeVertReflect k) = -a t 2 k)
    (ha_div : ∀ t ∈ Icc 0 T, ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a t 2 k = 0)
    (ha_h2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)
    (ha_h2_le : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Ba)
    (hs_herm : ∀ k : Mode3, sHat (-k) = starRingEnd ℂ (sHat k))
    (hs_odd : ∀ k : Mode3, sHat (modeVertReflect k) = -sHat k)
    (hs_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2)
    (hs_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2) ≤ S2)
    (hc_herm : ∀ k : Mode3, c₀ (-k) = starRingEnd ℂ (c₀ k))
    (hc_odd : ∀ k : Mode3, c₀ (modeVertReflect k) = -c₀ k)
    (hc_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c₀ k‖ ^ 2)
    (hc_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖c₀ k‖ ^ 2) ≤ C0) :
    let Kmin : ℝ := min (ε * K₁) (min K₂ K₃)
    let C_lin : ℝ := Kmin + 9 * h1ProdConst L₁ L₂ h * Ba * Kmin⁻¹ + 1
    let C_f : ℝ := 2 * ((1 / h) ^ 2 * Ba + S2)
    let M_E2 : ℝ := (C0 + T * C_f) * Real.exp (T * C_lin)
    let R : ℝ := Real.sqrt (M_E2 + 1)
    let sol := fun N ↦ concGalerkinSol L₁ L₂ (R := R) hK₁ hK₂ hK₃ hh hε0 hT (Real.sqrt_nonneg _)
      hU hCa N sHat c₀ ha_bdd ha_lip
    ∃ C_cauchy : ℝ, 0 ≤ C_cauchy ∧
      ∀ {N M : ℕ}, N ≤ M → ∀ t ∈ Icc 0 T,
        (∑' k : Mode3, ‖embedBox M (sol M t) k - embedBox N (sol N t) k‖ ^ 2) ≤
          C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹ := by
  intro Kmin C_lin C_f M_E2 R sol
  have hKmin_pos : 0 < Kmin := lt_min (mul_pos hε0 hK₁) (lt_min hK₂ hK₃)
  have hS_nn : 0 ≤ sobolevConst L₁ L₂ h := sobolevConst_nonneg L₁ L₂ h
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hM_E2_nn : 0 ≤ M_E2 := by
    have := h1ProdConst_nonneg hL₁ hL₂ hh; positivity
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hub : ∀ N : ℕ,
      (∀ t ∈ Icc 0 T, concStateEnergy L₁ L₂ h 2 N (sol N t) ≤ M_E2) ∧
      (∀ t ∈ Icc 0 T, ballRetract R (sol N t) = sol N t) ∧
      (∫ s in Icc 0 T, concStateEnergy L₁ L₂ h 3 N (sol N s)) ≤ (T + Kmin⁻¹) * M_E2 :=
    concGalerkinSol_uniform_bounds hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 hT hBa hS2 hC0 hU hCa
      ha_bdd ha_lip ha_herm ha_even0 ha_even1 ha_odd2 ha_h2 ha_h2_le hs_herm hs_odd hs_h2 hs_le
      hc_herm hc_odd hc_h2 hc_le
  let S : ℝ := sobolevConst L₁ L₂ h
  let I3 : ℝ := (T + Kmin⁻¹) * M_E2
  let C_cauchy : ℝ := M_E2 + Real.exp (2 * T) * (9 * S * Ba * (T * M_E2 + I3))
  have hC_nn : 0 ≤ C_cauchy := by positivity
  refine ⟨C_cauchy, hC_nn, ?_⟩
  intro N M hNM t ht
  let κN : ℝ := (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹
  have hκN_nn : 0 ≤ κN := by positivity
  have hsub_box : modeBox N ⊆ modeBox M := modeBox_mono hNM
  let E_lo : ℝ → ℝ := fun τ ↦
    ∑ k : ModeBoxSub N, ‖sol M τ ⟨k.1, hsub_box k.2⟩ - sol N τ k‖ ^ 2
  have hsolM_cont : Continuous (sol M) := continuous_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT
    hR_nn hU hCa M sHat c₀ ha_bdd ha_lip
  have hsolN_cont : Continuous (sol N) := continuous_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT
    hR_nn hU hCa N sHat c₀ ha_bdd ha_lip
  have hcontS : ∀ k : ModeBoxSub N,
      Continuous (fun τ ↦ sol M τ ⟨k.1, hsub_box k.2⟩ - sol N τ k) := fun k ↦
    ((continuous_concState_apply M ⟨k.1, hsub_box k.2⟩).comp hsolM_cont).sub
      ((continuous_concState_apply N k).comp hsolN_cont)
  have hElo_cont : Continuous E_lo := continuous_finsetSum _ fun k _ ↦
    (continuous_pow 2).comp (continuous_norm.comp (hcontS k))
  let g3N : ℝ → ℝ := fun τ ↦ concStateEnergy L₁ L₂ h 3 N (sol N τ)
  have hg3N_cont : Continuous g3N := continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((continuous_pow 2).comp
      (continuous_norm.comp ((continuous_concState_apply N k).comp hsolN_cont)))
  -- Tail helper for any sequence `f` with `H²` norm `≤ B` supported on `modeBox M`
  have htail_le : ∀ {f : Mode3 → ℂ} {B : ℝ},
      (∀ k, k ∉ modeBox M → f k = 0) →
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) ≤ B →
      let q : Mode3 → ℂ := fun k ↦ if k ∈ modeBox N then 0 else f k
      (∑' k : Mode3, ‖q k‖ ^ 2) ≤ κN * B ∧
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q k‖ ^ 2) ≤ κN * B := fun {f B} hf_supp hfB ↦ by
    intro q
    have hfs : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by simp [hf_supp k hk]
    have hqs0 : Summable fun k ↦ ‖q k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by simp [q, hf_supp k hk]
    have hqs1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖q k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by simp [q, hf_supp k hk]
    have hpt0 : ∀ k : Mode3, ‖q k‖ ^ 2 ≤ κN * (modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) := fun k ↦ by
      by_cases hk : k ∈ modeBox N
      · simp only [q, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg hκN_nn (mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      · simp only [q, hk, ↓reduceIte]
        have hf := poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hk
        have hmw : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
        have h1 : 1 ≤ κN * modeWeight L₁ L₂ h 2 k := by
          dsimp only [κN]; rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hf.trans hmw
        nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f k‖)]
    have hpt1 : ∀ k : Mode3,
        modeFreqSq L₁ L₂ h k * ‖q k‖ ^ 2 ≤ κN * (modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) := fun k ↦ by
      by_cases hk : k ∈ modeBox N
      · simp only [q, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg hκN_nn (mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      · simp only [q, hk, ↓reduceIte]
        have hf := poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hk
        have hmw : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
        have h1 : modeFreqSq L₁ L₂ h k ≤ κN * modeWeight L₁ L₂ h 2 k := by
          dsimp only [κN]
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_left hf
            (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
          nlinarith only [hm, hmw]
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f k‖)
        linarith only [h2]
    refine ⟨(hqs0.tsum_le_tsum hpt0 (hfs.mul_left κN)).trans ?_,
      (hqs1.tsum_le_tsum hpt1 (hfs.mul_left κN)).trans ?_⟩
    · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hfB hκN_nn
    · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hfB hκN_nn
  -- Derivative inequality for `E_lo` on `[0, T]`
  have hElo_deriv : ∀ s ∈ Icc 0 T,
      HasDerivAt E_lo (2 * ∑ k : ModeBoxSub N,
        (((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2 ⟨k.1, hsub_box k.2⟩ -
          (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) *
          starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re) s ∧
      2 * (∑ k : ModeBoxSub N,
        (((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2 ⟨k.1, hsub_box k.2⟩ -
          (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) *
          starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re) ≤
        2 * E_lo s + κN * (9 * S * Ba * (M_E2 + g3N s)) := by
    intro s hs
    have hhas : HasDerivAt E_lo (2 * ∑ k : ModeBoxSub N,
        (((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2 ⟨k.1, hsub_box k.2⟩ -
          (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) *
          starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re) s := by
      have hcomp : ∀ k : ModeBoxSub N,
          HasDerivAt (fun τ ↦ ‖sol M τ ⟨k.1, hsub_box k.2⟩ - sol N τ k‖ ^ 2)
            (2 * (((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2
                ⟨k.1, hsub_box k.2⟩ -
              (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) *
              starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re) s := fun k ↦ by
        let LM : ConcState M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ x ⟨k.1, hsub_box k.2⟩, map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl }
        let LN : ConcState N →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
          { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hdM : HasDerivAt (fun τ ↦ sol M τ ⟨k.1, hsub_box k.2⟩)
            ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2
              ⟨k.1, hsub_box k.2⟩) s :=
          LM.hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn hU hCa M sHat c₀ ha_bdd
              ha_lip s)
        have hdN : HasDerivAt (fun τ ↦ sol N τ k)
            ((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) s :=
          LN.hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn hU hCa N sHat c₀ ha_bdd
              ha_lip s)
        exact hasDerivAt_norm_sq_complex (hdM.sub hdN)
      simpa only [E_lo, Finset.mul_sum] using
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hcomp k
    refine ⟨hhas, ?_⟩
    let uM := concVelTrunc M T a s
    let uN := concVelTrunc N T a s
    let cM := embedBox M (sol M s)
    let cN := embedBox N (sol N s)
    let e_lo : Mode3 → ℂ := fun k ↦ if k ∈ modeBox N then cM k - cN k else 0
    let e_hi : Mode3 → ℂ := fun k ↦ if k ∈ modeBox N then 0 else cM k
    let du : Fin 3 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else uM i k
    have hclampM : ballRetract R (sol M s) = sol M s := (hub M).2.1 s hs
    have hclampN : ballRetract R (sol N s) = sol N s := (hub N).2.1 s hs
    have hclamp_s : concClampTime T s = s := concClampTime_eq_self hs
    have hu_diff_eq : ∀ i k, uM i k - uN i k = du i k := fun i k ↦ by
      by_cases hk : k ∈ modeBox N
      · simp only [du, hk, ↓reduceIte, uM, uN,
          concVelTrunc_apply_of_mem i (hsub_box hk), concVelTrunc_apply_of_mem i hk, sub_self]
      · simp only [du, hk, ↓reduceIte, uM, uN, concVelTrunc_apply_of_not_mem i hk, sub_zero]
    have hcM_split : cM = cN + e_lo + e_hi := by
      ext k; simp only [Pi.add_apply, e_lo, e_hi]
      by_cases hk : k ∈ modeBox N
      · simp only [hk, ↓reduceIte]; ring
      · simp only [hk, ↓reduceIte, cN, embedBox_apply_of_not_mem _ hk, zero_add]
    have huM_h2 : ∀ i : Fin 3,
        (Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) ≤ Ba := fun i ↦ by
      have hsM : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by
          simp [uM, concVelTrunc_apply_of_not_mem i hk]
      refine ⟨hsM, ?_⟩
      rw [tsum_eq_sum_modeBox (N := M) fun k hk ↦ by simp [uM, concVelTrunc_apply_of_not_mem i hk]]
      have heq : (∑ k ∈ modeBox M, modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) =
          ∑ k ∈ modeBox M, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [uM, concVelTrunc_apply_of_mem i hk, hclamp_s]
      rw [heq]
      exact ((ha_h2 s hs i).sum_le_tsum (modeBox M) fun k _ ↦
        mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)).trans (ha_h2_le s hs i)
    -- Convection difference split at mode `k ∈ modeBox N`
    have hconv_split : ∀ k : Mode3,
        convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) cM k -
          convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) cN k =
        convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_lo k +
          convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k +
          convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k := fun k ↦ by
      have huM_l2 : ∀ j : Fin 2, Summable fun m ↦ ‖anisoHoriz uM j m‖ ^ 2 := fun j ↦
        summable_of_ne_finset_zero (s := modeBox M) fun m hm ↦ by
          fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, uM, hm]
      have huN_l2 : ∀ j : Fin 2, Summable fun m ↦ ‖anisoHoriz uN j m‖ ^ 2 := fun j ↦
        summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by
          fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, uN, hm]
      have hdu_l2 : ∀ j : Fin 2, Summable fun m ↦ ‖anisoHoriz du j m‖ ^ 2 := fun j ↦
        summable_of_ne_finset_zero (s := modeBox M) fun m hm ↦ by
          fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, du, uM, hm]
      have huM2_l2 : Summable fun m ↦ ‖uM 2 m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M) fun m hm ↦ by simp [uM, hm]
      have huN2_l2 : Summable fun m ↦ ‖uN 2 m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [uN, hm]
      have hdu2_l2 : Summable fun m ↦ ‖du 2 m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M) fun m hm ↦ by simp [du, uM, hm]
      have hcN_h1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖cN m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [cN, hm]
      have helo_h1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖e_lo m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [e_lo, hm]
      have hehi_h1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖e_hi m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M) fun m hm ↦ by simp [e_hi, cM, hm]
      have hcN_elo_h1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖(cN + e_lo) m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [cN, e_lo, hm]
      have h1 : convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) cM k =
          convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) cN k +
            convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_lo k +
            convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k := by
        conv_lhs => rw [hcM_split]
        rw [convect3DCoeff_add_right huM_l2 huM2_l2 hcN_elo_h1 hehi_h1 k,
          convect3DCoeff_add_right huM_l2 huM2_l2 hcN_h1 helo_h1 k]
      have huM_eq : anisoHoriz uM = anisoHoriz uN + anisoHoriz du := by
        ext j m; fin_cases j
        · change anisoHoriz uM 0 m = anisoHoriz uN 0 m + anisoHoriz du 0 m
          simp only [anisoHoriz_zero]; linear_combination hu_diff_eq 0 m
        · change anisoHoriz uM 1 m = anisoHoriz uN 1 m + anisoHoriz du 1 m
          simp only [anisoHoriz_one]; linear_combination hu_diff_eq 1 m
      have huM2_eq : uM 2 = uN 2 + du 2 := by
        ext m; simp only [Pi.add_apply]; linear_combination hu_diff_eq 2 m
      have h2 : convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) cN k =
          convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) cN k +
            convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k := by
        conv_lhs => rw [huM_eq, huM2_eq]
        exact convect3DCoeff_add_vel huN_l2 hdu_l2 huN2_l2 hdu2_l2 hcN_h1 k
      rw [h1, h2]; ring
    -- Skew-symmetry kills `conv(uM, e_lo)` paired with `e_lo`
    have hskew : (∑ k : ModeBoxSub N,
        (convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_lo k.1 *
          starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re) = 0 := by
      have heq_tsum : (∑ k : ModeBoxSub N,
          (convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_lo k.1 *
            starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re) =
          ∑' k : Mode3, (convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_lo k *
            starRingEnd ℂ (e_lo k)).re := by
        rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [e_lo, hk],
          ← Finset.sum_coe_sort (modeBox N)]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp only [e_lo, k.2, ↓reduceIte, cM, cN,
            embedBox_apply_of_mem _ (hsub_box k.2), embedBox_apply_of_mem _ k.2]
      rw [heq_tsum]
      have huM_herm : ∀ (i : Fin 3) (k : Mode3), uM i (-k) = starRingEnd ℂ (uM i k) := fun i k ↦ by
        by_cases hk : k ∈ modeBox M
        · have hnk := neg_mem_modeBox hk
          simp only [uM, concVelTrunc_apply_of_mem i hk, concVelTrunc_apply_of_mem i hnk, hclamp_s]
          exact ha_herm s hs i k
        · have hnk : -k ∉ modeBox M := fun h ↦ hk (by simpa using neg_mem_modeBox h)
          simp only [uM, concVelTrunc_apply_of_not_mem i hk, concVelTrunc_apply_of_not_mem i hnk,
            map_zero]
      have huM_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * anisoHoriz uM 0 k +
          (modeFreq L₁ L₂ h k 1 : ℂ) * anisoHoriz uM 1 k +
          (modeFreq L₁ L₂ h k 2 : ℂ) * uM 2 k = 0 := fun k ↦ by
        simp only [anisoHoriz_zero, anisoHoriz_one]
        by_cases hk : k ∈ modeBox M
        · simp only [uM, concVelTrunc_apply_of_mem _ hk, hclamp_s]; exact ha_div s hs k
        · simp only [uM, concVelTrunc_apply_of_not_mem _ hk, mul_zero, add_zero]
      exact tsum_convect3DCoeff_re_mul_conj_eq_zero
        (fun j k ↦ by
          fin_cases j
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using huM_herm 0 k
          · simpa only [Fin.mk_one, anisoHoriz_one] using huM_herm 1 k)
        (huM_herm 2) huM_div
        (fun j ↦ summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by
          fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, uM, hk])
        (summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by simp [uM, hk])
        (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [e_lo, hk])
        (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [e_lo, hk])
    -- Bound the two error terms `‖conv(uM, e_hi)‖²` and `‖conv(du, cN)‖²`
    have hc1_le : (∑ k : ModeBoxSub N,
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1‖ ^ 2) ≤
        9 * S * Ba * (κN * M_E2) := by
      have huM2_h : ∀ j : Fin 2,
          Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖anisoHoriz uM j k‖ ^ 2 := fun j ↦ by
          fin_cases j
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using (huM_h2 0).1
          · simpa only [Fin.mk_one, anisoHoriz_one] using (huM_h2 1).1
      have hehi_h1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖e_hi k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by simp [e_hi, cM, hk]
      obtain ⟨hcs, hcb⟩ := convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh huM2_h (huM_h2 2).1 hehi_h1
      have hsum_le : (∑ k : ModeBoxSub N,
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1‖ ^ 2) ≤
          ∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k‖ ^ 2 := by
        rw [Finset.sum_coe_sort (modeBox N)
          (fun k ↦ ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k‖ ^ 2)]
        exact hcs.sum_le_tsum (modeBox N) fun _ _ ↦ sq_nonneg _
      have hehi_bd : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖e_hi k‖ ^ 2) ≤ κN * M_E2 :=
        (htail_le (f := cM) (B := M_E2) (fun k hk ↦ embedBox_apply_of_not_mem _ hk) (by
          rw [← concStateEnergy_eq_tsum L₁ L₂ h 2 M (sol M s)]; exact (hub M).1 s hs)).2
      have hsum3 : (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz uM 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz uM 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖uM 2 k‖ ^ 2) ≤ 3 * Ba := by
        simp only [anisoHoriz_zero, anisoHoriz_one]
        linarith only [(huM_h2 0).2, (huM_h2 1).2, (huM_h2 2).2]
      have h3S : 0 ≤ 3 * S := by positivity
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsum3 h3S) hehi_bd
        (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _)) (by positivity)
      exact hsum_le.trans (hcb.trans (hmul.trans_eq (by dsimp only [S]; ring)))
    have hc2_le : (∑ k : ModeBoxSub N,
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1‖ ^ 2) ≤
        9 * S * Ba * (κN * g3N s) := by
      have hdu_l2_h : ∀ j : Fin 2, Summable fun k ↦ ‖anisoHoriz du j k‖ ^ 2 := fun j ↦
        summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by
          fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, du, uM, hk]
      have hdu2_l2 : Summable fun k ↦ ‖du 2 k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by simp [du, uM, hk]
      have hcN_h3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖cN k‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [cN, hk]
      obtain ⟨hcs, hcb⟩ := convect3DCoeff_l2_bound_grad_h2 hL₁ hL₂ hh hdu_l2_h hdu2_l2 hcN_h3
      have hsum_le : (∑ k : ModeBoxSub N,
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1‖ ^ 2) ≤
          ∑' k : Mode3, ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k‖ ^ 2 := by
        rw [Finset.sum_coe_sort (modeBox N)
          (fun k ↦ ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k‖ ^ 2)]
        exact hcs.sum_le_tsum (modeBox N) fun _ _ ↦ sq_nonneg _
      have hdu_bd : ∀ i : Fin 3, (∑' k : Mode3, ‖du i k‖ ^ 2) ≤ κN * Ba := fun i ↦
        (htail_le (f := uM i) (B := Ba) (fun k hk ↦ concVelTrunc_apply_of_not_mem i hk)
          (huM_h2 i).2).1
      have hsum3 : (∑' k, ‖anisoHoriz du 0 k‖ ^ 2) + (∑' k, ‖anisoHoriz du 1 k‖ ^ 2) +
          (∑' k, ‖du 2 k‖ ^ 2) ≤ 3 * (κN * Ba) := by
        simp only [anisoHoriz_zero, anisoHoriz_one]
        linarith only [hdu_bd 0, hdu_bd 1, hdu_bd 2]
      have hcN_eq : (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖cN k‖ ^ 2) = g3N s :=
        (concStateEnergy_eq_tsum L₁ L₂ h 3 N (sol N s)).symm
      have h3S : 0 ≤ 3 * S := by positivity
      have hcN_nn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖cN k‖ ^ 2 :=
        tsum_nonneg fun k ↦ mul_nonneg
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum3 h3S) hcN_nn
      rw [hcN_eq] at hcb hmul
      exact hsum_le.trans (hcb.trans (hmul.trans_eq (by dsimp only [S]; ring)))
    -- Assemble modewise inequality on `ModeBoxSub N`
    have hmode : ∀ k : ModeBoxSub N,
        2 * (((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2
              ⟨k.1, hsub_box k.2⟩ -
            (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) *
            starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re ≤
        -2 * (convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_lo k.1 *
            starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re +
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1‖ ^ 2 +
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1‖ ^ 2 +
          2 * ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖ ^ 2 := fun k ↦ by
      have hdiff_k : (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2
              ⟨k.1, hsub_box k.2⟩ -
            (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k =
          -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) *
              (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k) -
            convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_lo k.1 -
            convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1 -
            convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1 := by
        simp only [concGalerkinField_snd, hclampM, hclampN]
        have hu_eq : concVelTrunc M T a s 2 k.1 = concVelTrunc N T a s 2 k.1 := by
          simp only [concVelTrunc_apply_of_mem 2 (hsub_box k.2), concVelTrunc_apply_of_mem 2 k.2]
        have hc := hconv_split k.1
        dsimp only [uM, uN, cM, cN] at hc
        linear_combination -hc + ((1 / h : ℝ) : ℂ) * hu_eq
      rw [hdiff_k]
      simp only [sub_mul, Complex.sub_re]
      have hv_re : (-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 : ℂ) *
            (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k) *
            starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re =
          -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 *
            ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖ ^ 2) := by
        rw [mul_assoc, Complex.mul_conj', neg_mul, Complex.neg_re, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hv_re]
      have hv_nn : 0 ≤ anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k.1 *
          ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖ ^ 2 :=
        mul_nonneg (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k.1)
          (sq_nonneg _)
      have hy1 : 2 * -(convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1 *
            starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re ≤
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1‖ ^ 2 +
            ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖ ^ 2 := by
        have habs : -(convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1 *
              starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re ≤
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1‖ *
              ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖ :=
          (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by
            rw [norm_mul, RCLike.norm_conj]))
        have hsq := sq_nonneg (‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1‖ -
          ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖)
        nlinarith only [habs, hsq]
      have hy2 : 2 * -(convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1 *
            starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re ≤
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1‖ ^ 2 +
            ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖ ^ 2 := by
        have habs : -(convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1 *
              starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re ≤
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1‖ *
              ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖ :=
          (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (by
            rw [norm_mul, RCLike.norm_conj]))
        have hsq := sq_nonneg (‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1‖ -
          ‖sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k‖)
        nlinarith only [habs, hsq]
      linarith only [hv_nn, hy1, hy2]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmode k
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hskew, mul_zero, zero_add] at hsum
    change 2 * (∑ k : ModeBoxSub N, _) ≤
      (∑ k : ModeBoxSub N, ‖convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) e_hi k.1‖ ^ 2) +
      (∑ k : ModeBoxSub N, ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) cN k.1‖ ^ 2) +
      2 * E_lo s at hsum
    linarith only [hsum, hc1_le, hc2_le]
  -- Apply Grönwall to `E_lo` on `[0, T]` with `E_lo 0 = 0`
  have hElo_zero : E_lo 0 = 0 := by
    dsimp only [E_lo, sol]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [concGalerkinSol_zero, concGalerkinSol_zero]
    simp [truncBox_apply]
  have hElo_ineq : ∀ τ ∈ Icc 0 T,
      E_lo τ + (∫ s in Ioo 0 τ, (0 : ℝ)) ≤
        E_lo 0 + (∫ s in Ioo 0 τ, κN * (9 * S * Ba * (M_E2 + g3N s))) +
        ∫ s in Ioo 0 τ, 2 * E_lo s := by
    intro τ hτ
    simp only [integral_zero, add_zero]
    have hlipM := (exists_lipschitz_concGalerkinField (L₁ := L₁) (L₂ := L₂) hK₁ hK₂ hK₃ hh hε0 hT
      hR_nn hU hCa M sHat ha_bdd ha_lip).choose_spec
    have hlipN := (exists_lipschitz_concGalerkinField (L₁ := L₁) (L₂ := L₂) hK₁ hK₂ hK₃ hh hε0 hT
      hR_nn hU hCa N sHat ha_bdd ha_lip).choose_spec
    have hcontM : ∀ k : ModeBoxSub N, Continuous (fun s ↦
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2
          ⟨k.1, hsub_box k.2⟩) := fun k ↦
      (continuous_concState_apply M ⟨k.1, hsub_box k.2⟩).comp
        (continuous_snd.comp (hlipM.continuous.comp (continuous_id.prodMk hsolM_cont)))
    have hcontN : ∀ k : ModeBoxSub N, Continuous (fun s ↦
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) := fun k ↦
      (continuous_concState_apply N k).comp
        (continuous_snd.comp (hlipN.continuous.comp (continuous_id.prodMk hsolN_cont)))
    have hcont_rhs : Continuous (fun s ↦ 2 * ∑ k : ModeBoxSub N,
        (((concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R M a sHat (s, sol M s)).2 ⟨k.1, hsub_box k.2⟩ -
          (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 k) *
          starRingEnd ℂ (sol M s ⟨k.1, hsub_box k.2⟩ - sol N s k)).re) :=
      continuous_const.mul (continuous_finsetSum _ fun k _ ↦ Complex.continuous_re.comp
        (((hcontM k).sub (hcontN k)).mul (Complex.continuous_conj.comp (hcontS k))))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [uIcc_of_le hτ.1] at hs
        exact (hElo_deriv s ⟨hs.1, hs.2.trans hτ.2⟩).1)
      (hcont_rhs.intervalIntegrable 0 τ)
    rw [intervalIntegral.integral_of_le hτ.1, integral_Ioc_eq_integral_Ioo] at hftc
    have h2E_cont : Continuous (fun s ↦ 2 * E_lo s) := continuous_const.mul hElo_cont
    have hb_cont : Continuous (fun s ↦ κN * (9 * S * Ba * (M_E2 + g3N s))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.add hg3N_cont))
    have hint_r : IntegrableOn (fun s ↦ 2 * E_lo s + κN * (9 * S * Ba * (M_E2 + g3N s)))
        (Ioo 0 τ) volume := (h2E_cont.add hb_cont).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
    have hmono := setIntegral_mono_on
      (hcont_rhs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hint_r
      measurableSet_Ioo fun s hs ↦ (hElo_deriv s ⟨hs.1.le, hs.2.le.trans hτ.2⟩).2
    rw [integral_add (h2E_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hb_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)] at hmono
    linarith only [hftc, hmono]
  obtain ⟨M_loc, hM_loc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := E_lo) hElo_cont.continuousOn
  have hElo_bdd : ∀ τ ∈ Icc 0 T, E_lo τ ≤ M_loc := fun τ hτ ↦
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM_loc τ hτ)
  have hgron := gronwall_integral_with_dissipation (y := E_lo) (d := fun _ ↦ 0)
    (a := fun _ ↦ 2) (b := fun s ↦ κN * (9 * S * Ba * (M_E2 + g3N s))) (T := T) (M := M_loc)
    hElo_bdd (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_two)
    (fun s _ ↦ by
      have := concStateEnergy_nonneg L₁ L₂ h 3 N (sol N s); positivity)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    ((continuous_const.mul (continuous_const.mul
      (continuous_const.add hg3N_cont))).continuousOn.integrableOn_Icc)
    ((continuous_const.mul hElo_cont).continuousOn.integrableOn_Icc) hElo_ineq t ht
  simp only [integral_zero, add_zero, hElo_zero, zero_add] at hgron
  have hb_int_le : (∫ s in Ioo 0 t, κN * (9 * S * Ba * (M_E2 + g3N s))) ≤
      κN * (9 * S * Ba * (T * M_E2 + I3)) := by
    have hmono : (∫ s in Ioo 0 t, κN * (9 * S * Ba * (M_E2 + g3N s))) ≤
        ∫ s in Icc 0 T, κN * (9 * S * Ba * (M_E2 + g3N s)) :=
      setIntegral_mono_set
        ((continuous_const.mul (continuous_const.mul
          (continuous_const.add hg3N_cont))).continuousOn.integrableOn_Icc)
        (ae_of_all _ fun s ↦ by
          have := concStateEnergy_nonneg L₁ L₂ h 3 N (sol N s); positivity)
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)).eventuallySubset
    refine hmono.trans ?_
    rw [integral_const_mul, integral_const_mul,
      integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hg3N_cont.continuousOn.integrableOn_Icc,
      setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT,
      smul_eq_mul]
    have h9SBa : 0 ≤ 9 * S * Ba := by positivity
    have hI3_N : (∫ s in Icc 0 T, g3N s) ≤ I3 := (hub N).2.2
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_right hI3_N (T * M_E2)) h9SBa) hκN_nn
  have ha_int_le : (∫ _ in Ioo 0 t, (2 : ℝ)) ≤ 2 * T := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1,
      smul_eq_mul]
    linarith only [ht.2]
  have hElo_le : E_lo t ≤ Real.exp (2 * T) * (9 * S * Ba * (T * M_E2 + I3)) * κN := by
    have h1 := hgron.trans (mul_le_mul hb_int_le (Real.exp_le_exp.mpr ha_int_le)
      (Real.exp_pos _).le (by positivity))
    linarith only [h1]
  -- Add the high-frequency tail `k ∉ modeBox N`
  have hhi_le : (∑' k : Mode3, ‖if k ∈ modeBox N then 0 else embedBox M (sol M t) k‖ ^ 2) ≤
      κN * M_E2 :=
    (htail_le (f := embedBox M (sol M t)) (B := M_E2) (fun k hk ↦ embedBox_apply_of_not_mem _ hk)
      (by rw [← concStateEnergy_eq_tsum L₁ L₂ h 2 M (sol M t)]; exact (hub M).1 t ht)).1
  have hsplit_tot : (∑' k : Mode3, ‖embedBox M (sol M t) k - embedBox N (sol N t) k‖ ^ 2) =
      E_lo t + ∑' k : Mode3, ‖if k ∈ modeBox N then 0 else embedBox M (sol M t) k‖ ^ 2 := by
    have h1 : Summable fun k : Mode3 ↦
        if k ∈ modeBox N then ‖embedBox M (sol M t) k - embedBox N (sol N t) k‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk]
    have h2 : Summable fun k : Mode3 ↦ ‖if k ∈ modeBox N then 0 else embedBox M (sol M t) k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox M) fun k hk ↦ by simp [hk]
    have hpt : ∀ k : Mode3, ‖embedBox M (sol M t) k - embedBox N (sol N t) k‖ ^ 2 =
        (if k ∈ modeBox N then ‖embedBox M (sol M t) k - embedBox N (sol N t) k‖ ^ 2 else 0) +
        ‖if k ∈ modeBox N then 0 else embedBox M (sol M t) k‖ ^ 2 := fun k ↦ by
      by_cases hk : k ∈ modeBox N
      · simp [hk]
      · simp [hk]
    rw [tsum_congr hpt, h1.tsum_add h2]
    congr 1
    rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hk], ← Finset.sum_coe_sort (modeBox N)]
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp only [k.2, ↓reduceIte, embedBox_apply_of_mem _ (hsub_box k.2),
        embedBox_apply_of_mem _ k.2]
  rw [hsplit_tot]
  dsimp only [C_cauchy]
  linarith only [hElo_le, hhi_le]

end ConcCauchy

/-! ### 2. Spectral limit, unconditional linear uniqueness, and global existence -/

section ConcSpectralLimit

/-- Zero-order Sobolev mode weight equals `1`. -/
theorem modeWeight_zero {L₁ L₂ h : ℝ} (k : Mode3) : modeWeight L₁ L₂ h 0 k = 1 := by
  rw [modeWeight_def, pow_zero]

/-- Squared mode frequency is bounded by the first-order Sobolev mode weight. -/
theorem modeFreqSq_le_modeWeight_one {L₁ L₂ h : ℝ} (k : Mode3) :
    modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k := by
  rw [modeWeight_def, pow_one]; linarith

/-- A spectral $H^2 / L^2 H^3$ strong solution of the shifted $\varepsilon$-anisotropic
concentration equation driven by a velocity `a` on `[0, T]`. -/
structure IsSpectralConcLocalSol (K₁ K₂ K₃ L₁ L₂ h ε T : ℝ)
    (a : ℝ → Fin 3 → Mode3 → ℂ) (sHat c₀ : Mode3 → ℂ) (c : ℝ → Mode3 → ℂ) : Prop where
  init : c 0 = c₀
  herm : ∀ t ∈ Icc 0 T, ∀ k, c t (-k) = starRingEnd ℂ (c t k)
  odd : ∀ t ∈ Icc 0 T, ∀ k, c t (modeVertReflect k) = -c t k
  cont : ∀ k, ContinuousOn (fun t ↦ c t k) (Icc 0 T)
  h2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2
  h2_bdd : ∃ B : ℝ, ∀ t ∈ Icc 0 T, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2) ≤ B
  h3_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c t k‖ ^ 2
  h3_int : IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c t k‖ ^ 2)
    (Icc 0 T) volume
  rhs_int : ∀ k, IntegrableOn (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k)
    (Icc 0 T) volume
  eq_int : ∀ t ∈ Icc 0 T, ∀ k,
    c t k = c₀ k + ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k

theorem IsSpectralConcLocalSol.restrict_le {K₁ K₂ K₃ L₁ L₂ h ε T₁ T₂ : ℝ}
    {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ} {c : ℝ → Mode3 → ℂ}
    (hsol : IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T₂ a sHat c₀ c) (hT : T₁ ≤ T₂) :
    IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T₁ a sHat c₀ c := by
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  obtain ⟨B, hB⟩ := hsol.h2_bdd
  exact ⟨hsol.init, fun t ht ↦ hsol.herm t (hsub ht), fun t ht ↦ hsol.odd t (hsub ht),
    fun k ↦ (hsol.cont k).mono hsub, fun t ht ↦ hsol.h2 t (hsub ht),
    ⟨B, fun t ht ↦ hB t (hsub ht)⟩,
    ae_restrict_of_ae_restrict_of_subset hsub hsol.h3_ae,
    hsol.h3_int.mono_set hsub, fun k ↦ (hsol.rhs_int k).mono_set hsub,
    fun t ht ↦ hsol.eq_int t (hsub ht)⟩

theorem IsSpectralConcLocalSol.congr {K₁ K₂ K₃ L₁ L₂ h ε T : ℝ} (hT : 0 ≤ T)
    {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ} {c₁ c₂ : ℝ → Mode3 → ℂ}
    (hc : IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T a sHat c₀ c₁)
    (heq : ∀ t ∈ Icc 0 T, c₂ t = c₁ t) :
    IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T a sHat c₀ c₂ := by
  obtain ⟨B, hB⟩ := hc.h2_bdd
  refine ⟨by rw [heq 0 ⟨le_rfl, hT⟩, hc.init],
    fun t ht ↦ by rw [heq t ht]; exact hc.herm t ht,
    fun t ht ↦ by rw [heq t ht]; exact hc.odd t ht,
    fun k ↦ (hc.cont k).congr fun t ht ↦ by rw [heq t ht],
    fun t ht ↦ by rw [heq t ht]; exact hc.h2 t ht,
    ⟨B, fun t ht ↦ by rw [heq t ht]; exact hB t ht⟩,
    ?_,
    hc.h3_int.congr_fun (fun t ht ↦ by rw [heq t ht]) measurableSet_Icc,
    fun k ↦ (hc.rhs_int k).congr_fun (fun t ht ↦ by rw [heq t ht]) measurableSet_Icc,
    fun t ht k ↦ ?_⟩
  · filter_upwards [hc.h3_ae, ae_restrict_mem measurableSet_Icc] with t ht_sum ht
    rw [heq t ht]; exact ht_sum
  · rw [heq t ht, hc.eq_int t ht k]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [heq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]

private lemma conc_norm_fourierConv_sq_le {f g : Mode3 → ℂ}
    (hf : Summable fun m ↦ ‖f m‖ ^ 2) (hg : Summable fun m ↦ ‖g m‖ ^ 2) (k : Mode3) :
    ‖fourierConv f g k‖ ^ 2 ≤ (∑' m : Mode3, ‖f m‖ ^ 2) * (∑' m : Mode3, ‖g m‖ ^ 2) := by
  have hg_sh : Summable fun m ↦ ‖g (k - m)‖ ^ 2 := (Equiv.subLeft k).summable_iff.mpr hg
  have hprod : Summable fun m ↦ ‖f m * g (k - m)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((hf.add hg_sh).mul_left (1 / 2))
    rw [norm_mul]
    nlinarith [sq_nonneg (‖f m‖ - ‖g (k - m)‖)]
  have hnorm_le : ‖fourierConv f g k‖ ≤ ∑' m : Mode3, ‖f m * g (k - m)‖ := by
    rw [fourierConv_def]
    exact norm_tsum_le_tsum_norm hprod
  have htsum_sq : (∑' m : Mode3, ‖f m * g (k - m)‖) ^ 2 ≤
      (∑' m : Mode3, ‖f m‖ ^ 2) * (∑' m : Mode3, ‖g (k - m)‖ ^ 2) := by
    have hlim : Tendsto (fun N : ℕ ↦ (∑ m ∈ modeBox N, ‖f m * g (k - m)‖) ^ 2) atTop
        (𝓝 ((∑' m : Mode3, ‖f m * g (k - m)‖) ^ 2)) :=
      (tendsto_sum_modeBox hprod).pow 2
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    have hcs : (∑ m ∈ modeBox N, ‖f m‖ * ‖g (k - m)‖) ^ 2 ≤
        (∑ m ∈ modeBox N, ‖f m‖ ^ 2) * (∑ m ∈ modeBox N, ‖g (k - m)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (modeBox N) (fun m ↦ ‖f m‖) (fun m ↦ ‖g (k - m)‖)
    simp_rw [norm_mul]
    exact hcs.trans (mul_le_mul
      (hf.sum_le_tsum (modeBox N) fun _ _ ↦ sq_nonneg _)
      (hg_sh.sum_le_tsum (modeBox N) fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hsh_eq : (∑' m : Mode3, ‖g (k - m)‖ ^ 2) = ∑' m : Mode3, ‖g m‖ ^ 2 :=
    (Equiv.subLeft k).tsum_eq (fun m ↦ ‖g m‖ ^ 2)
  rw [hsh_eq] at htsum_sq
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans htsum_sq

private lemma conc_norm_convect3D_le_sqrt {L₁ L₂ h : ℝ}
    {u : Fin 3 → Mode3 → ℂ} {g : Mode3 → ℂ} {Bu Bg : ℝ}
    (hBu : 0 ≤ Bu) (hBg : 0 ≤ Bg)
    (hu_l2 : ∀ i : Fin 3, Summable fun m ↦ ‖u i m‖ ^ 2)
    (hu_le : ∀ i : Fin 3, (∑' m : Mode3, ‖u i m‖ ^ 2) ≤ Bu)
    (hg_h1 : Summable fun m ↦ modeWeight L₁ L₂ h 1 m * ‖g m‖ ^ 2)
    (hg_le : (∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖g m‖ ^ 2) ≤ Bg) (k : Mode3) :
    ‖convect3DCoeff L₁ L₂ h (anisoHoriz u) (u 2) g k‖ ≤ 3 * Real.sqrt (Bu * Bg) := by
  have hd : ∀ j : Fin 3,
      Summable (fun m ↦ ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2) ∧
      (∑' m : Mode3, ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2) ≤ Bg := fun j ↦ by
    have hpt : ∀ m, ‖fourierDerivCoeff L₁ L₂ h j g m‖ ^ 2 ≤ modeWeight L₁ L₂ h 1 m * ‖g m‖ ^ 2 := by
      intro m
      rw [norm_fourierDerivCoeff, mul_pow, sq_abs, modeWeight_def, pow_one, modeFreqSq_def]
      have hle : modeFreq L₁ L₂ h m j ^ 2 ≤ 1 + ∑ r : Fin 3, modeFreq L₁ L₂ h m r ^ 2 := by
        linarith [Finset.single_le_sum (fun r _ ↦ sq_nonneg (modeFreq L₁ L₂ h m r))
          (Finset.mem_univ j)]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hg_h1
    exact ⟨hs, (hs.tsum_le_tsum hpt hg_h1).trans hg_le⟩
  have hterm : ∀ j : Fin 3,
      ‖fourierConv (u j) (fourierDerivCoeff L₁ L₂ h j g) k‖ ≤ Real.sqrt (Bu * Bg) := fun j ↦ by
    have hsq := (conc_norm_fourierConv_sq_le (hu_l2 j) (hd j).1 k).trans
      (mul_le_mul (hu_le j) (hd j).2 (tsum_nonneg fun _ ↦ sq_nonneg _) hBu)
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hBu hBg)).mpr hsq
  rw [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one]
  have htri : ‖fourierConv (u 0) (fourierDerivCoeff L₁ L₂ h 0 g) k +
        fourierConv (u 1) (fourierDerivCoeff L₁ L₂ h 1 g) k +
        fourierConv (u 2) (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ≤
      ‖fourierConv (u 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ +
        ‖fourierConv (u 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ +
        ‖fourierConv (u 2) (fourierDerivCoeff L₁ L₂ h 2 g) k‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith only [htri, hterm 0, hterm 1, hterm 2]

private lemma concModalRHS_tendstoUniformlyOn {K₁ K₂ K₃ L₁ L₂ h ε T Ba M_E2 C_cauchy : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε)
    (hBa_nn : 0 ≤ Ba) (hM_E2_nn : 0 ≤ M_E2) (hC_nn : 0 ≤ C_cauchy)
    {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat : Mode3 → ℂ}
    {cN : ℕ → ℝ → Mode3 → ℂ} {c : ℝ → Mode3 → ℂ}
    (ha_h2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)
    (ha_h2_le : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Ba)
    (hcN_supp : ∀ N t k, k ∉ modeBox N → cN N t k = 0)
    (hcN_h2_le : ∀ N, ∀ t ∈ Icc 0 T,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖cN N t k‖ ^ 2) ≤ M_E2)
    (hc_h2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2)
    (hc_h2_le : ∀ t ∈ Icc 0 T, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2) ≤ M_E2)
    (hc_l2_dist : ∀ N, ∀ t ∈ Icc 0 T,
      Summable (fun k ↦ ‖c t k - cN N t k‖ ^ 2) ∧
      (∑' k : Mode3, ‖c t k - cN N t k‖ ^ 2) ≤
        C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹) (k : Mode3) :
    TendstoUniformlyOn
      (fun N s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k)
      (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k) atTop (Icc 0 T) := by
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  let D : ℝ := C_cauchy / poincareFreqSq L₁ L₂ h
  have hD_nn : 0 ≤ D := div_nonneg hC_nn hP_pos.le
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨Nk, hNk⟩ := exists_mem_modeBox k
  let νk : ℝ := anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k
  have hνk_nn : 0 ≤ νk := anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 * (νk + 1) * Real.sqrt D / η)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (9 * Real.sqrt (Ba * M_E2 / poincareFreqSq L₁ L₂ h) / η)
  let δ : ℝ := (η / 9) ^ 2 / (Ba + 1)
  have hδ_pos : 0 < δ := by positivity
  let lam : ℝ := (4 * M_E2 + 1) / δ
  have hlam_pos : 0 < lam := by positivity
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (Real.sqrt (lam * D / δ))
  refine eventually_atTop.mpr ⟨max Nk (max N₁ (max N₂ N₃)), fun N hN s hs ↦ ?_⟩
  have hkN : k ∈ modeBox N := modeBox_mono ((le_max_left _ _).trans hN) hNk
  have hN_ge1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ge2 : N₂ ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN_ge3 : N₃ ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  let κN : ℝ := (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹
  have hκN_pos : 0 < κN := by positivity
  let uN := concVelTrunc N T a s
  have hcl_s : concClampTime T s = s := concClampTime_eq_self hs
  have hu_eq_k : uN 2 k = a s 2 k := by
    simp only [uN, concVelTrunc_apply_of_mem 2 hkN, hcl_s]
  have hdiff_eq : concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k -
        concModalRHS K₁ K₂ K₃ L₁ L₂ h ε uN sHat (cN N s) k =
      -(νk : ℂ) * (c s k - cN N s k) +
        (convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (cN N s) k -
          convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (c s) k) := by
    simp only [concModalRHS_apply, νk, hu_eq_k]; ring
  rw [dist_eq_norm, hdiff_eq]
  have hvisc_lt : ‖-(νk : ℂ) * (c s k - cN N s k)‖ < η / 3 := by
    have hsq := ((hc_l2_dist N s hs).1.le_tsum k fun _ _ ↦ sq_nonneg _).trans
      (hc_l2_dist N s hs).2
    have hrew : C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹ =
        (Real.sqrt D / ((N : ℝ) + 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hD_nn]; dsimp only [D]; field_simp [hP_pos.ne']
    rw [hrew] at hsq
    have hck : ‖c s k - cN N s k‖ ≤ Real.sqrt D / ((N : ℝ) + 1) := by
      nlinarith only [hsq, norm_nonneg (c s k - cN N s k),
        div_nonneg (Real.sqrt_nonneg D) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hνk_nn]
    have h1 : νk * ‖c s k - cN N s k‖ ≤ (νk + 1) * (Real.sqrt D / ((N : ℝ) + 1)) :=
      mul_le_mul (by linarith only) hck (norm_nonneg _) (by linarith only [hνk_nn])
    refine h1.trans_lt ?_
    have hlt : 3 * (νk + 1) * Real.sqrt D / η < (N : ℝ) + 1 := by
      have : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge1; linarith only [hN₁, this]
    have hm := (div_lt_iff₀ hη).mp hlt
    have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hdiv : 3 * (νk + 1) * Real.sqrt D / ((N : ℝ) + 1) < η :=
      (div_lt_iff₀ hden).mpr (by linarith only [hm])
    have heq : (νk + 1) * (Real.sqrt D / ((N : ℝ) + 1)) =
        (3 * (νk + 1) * Real.sqrt D / ((N : ℝ) + 1)) / 3 := by ring
    linarith only [hdiv, heq]
  let du : Fin 3 → Mode3 → ℂ := fun i m ↦ uN i m - a s i m
  let dc : Mode3 → ℂ := fun m ↦ cN N s m - c s m
  have ha_l2 : ∀ i : Fin 3, Summable fun m ↦ ‖a s i m‖ ^ 2 := fun i ↦ by
    simpa only [modeWeight_zero, one_mul] using summable_modeWeight_mono (by decide : 0 ≤ 2)
      (ha_h2 s hs i)
  have ha_l2_le : ∀ i : Fin 3, (∑' m : Mode3, ‖a s i m‖ ^ 2) ≤ Ba := fun i ↦ by
    calc (∑' m : Mode3, ‖a s i m‖ ^ 2)
        = ∑' m : Mode3, modeWeight L₁ L₂ h 0 m * ‖a s i m‖ ^ 2 := by simp [modeWeight_zero]
      _ ≤ ∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖a s i m‖ ^ 2 :=
          tsum_modeWeight_mono (by decide : 0 ≤ 2) (ha_h2 s hs i)
      _ ≤ Ba := ha_h2_le s hs i
  have hdu_l2 : ∀ i : Fin 3, Summable fun m ↦ ‖du i m‖ ^ 2 := fun i ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) (ha_l2 i)
    by_cases hm : m ∈ modeBox N
    · simp only [du, uN, concVelTrunc_apply_of_mem i hm, hcl_s, sub_self, norm_zero,
        zero_pow two_ne_zero]
      exact sq_nonneg _
    · simp [du, uN, concVelTrunc_apply_of_not_mem i hm]
  have hdu_le : ∀ i : Fin 3, (∑' m : Mode3, ‖du i m‖ ^ 2) ≤ κN * Ba := fun i ↦ by
    have hpt : ∀ m, ‖du i m‖ ^ 2 ≤ κN * (modeWeight L₁ L₂ h 2 m * ‖a s i m‖ ^ 2) := fun m ↦ by
      by_cases hm : m ∈ modeBox N
      · simp only [du, uN, concVelTrunc_apply_of_mem i hm, hcl_s, sub_self, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg hκN_pos.le (mul_nonneg
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 m).le (sq_nonneg _))
      · simp only [du, uN, concVelTrunc_apply_of_not_mem i hm, zero_sub, norm_neg]
        have hmf : poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2 ≤ modeFreqSq L₁ L₂ h m :=
          poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hm
        have h1 : 1 ≤ κN * modeWeight L₁ L₂ h 2 m := by
          have hmw : poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2 ≤ modeWeight L₁ L₂ h 2 m :=
            hmf.trans ((modeFreqSq_le_modeWeight_one m).trans
              (modeWeight_mono_order (by decide : 1 ≤ 2) m))
          have := mul_le_mul_of_nonneg_left hmw hκN_pos.le
          rwa [inv_mul_cancel₀ (by positivity)] at this
        exact (le_mul_of_one_le_left (sq_nonneg _) h1).trans_eq (by ring)
    exact ((hdu_l2 i).tsum_le_tsum hpt ((ha_h2 s hs i).mul_left κN)).trans
      (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (ha_h2_le s hs i) hκN_pos.le)
  have hcN_h2 : Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖cN N s m‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [hcN_supp N s m hm]
  have hcN_h1 : Summable fun m ↦ modeWeight L₁ L₂ h 1 m * ‖cN N s m‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 1 ≤ 2) hcN_h2
  have hcN_h1_le : (∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖cN N s m‖ ^ 2) ≤ M_E2 :=
    (tsum_modeWeight_mono (by decide : 1 ≤ 2) hcN_h2).trans (hcN_h2_le N s hs)
  have hdc_h2_pair : Summable (fun m ↦ modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2) ∧
      (∑' m : Mode3, modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2) ≤ 4 * M_E2 := by
    have hpt : ∀ m, modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2 ≤
        2 * (modeWeight L₁ L₂ h 2 m * ‖cN N s m‖ ^ 2) +
          2 * (modeWeight L₁ L₂ h 2 m * ‖c s m‖ ^ 2) := fun m ↦ by
      have htri := norm_sub_le (cN N s m) (c s m)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : ‖dc m‖ ^ 2 ≤ 2 * ‖cN N s m‖ ^ 2 + 2 * ‖c s m‖ ^ 2 := by
        dsimp only [dc]; nlinarith only [hsq, sq_nonneg (‖cN N s m‖ - ‖c s m‖)]
      have hw2 : 0 ≤ modeWeight L₁ L₂ h 2 m := (modeWeight_pos 2 m).le
      exact (mul_le_mul_of_nonneg_left h2 hw2).trans_eq (by ring)
    have hdom := (hcN_h2.mul_left 2).add ((hc_h2 s hs).mul_left 2)
    have hsum := Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (modeWeight_pos 2 m).le (sq_nonneg _)) hpt hdom
    refine ⟨hsum, (hsum.tsum_le_tsum hpt hdom).trans ?_⟩
    rw [(hcN_h2.mul_left 2).tsum_add ((hc_h2 s hs).mul_left 2), tsum_mul_left, tsum_mul_left]
    linarith only [hcN_h2_le N s hs, hc_h2_le s hs]
  have hdc_h1 : Summable fun m ↦ modeWeight L₁ L₂ h 1 m * ‖dc m‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 1 ≤ 2) hdc_h2_pair.1
  have hdc_h1_lt : (∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖dc m‖ ^ 2) < δ := by
    have hdc_eq : (fun m ↦ ‖dc m‖ ^ 2) = fun m ↦ ‖c s m - cN N s m‖ ^ 2 :=
      funext fun m ↦ by dsimp only [dc]; rw [norm_sub_rev]
    have hdc_l2 : Summable fun m ↦ ‖dc m‖ ^ 2 := by
      rw [hdc_eq]; exact (hc_l2_dist N s hs).1
    have hdc_l2_le : (∑' m : Mode3, ‖dc m‖ ^ 2) ≤ C_cauchy * κN := by
      rw [hdc_eq]; exact (hc_l2_dist N s hs).2
    have hpt : ∀ m, modeWeight L₁ L₂ h 1 m * ‖dc m‖ ^ 2 ≤
        (lam / 2) * ‖dc m‖ ^ 2 + (2 * lam)⁻¹ * (modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2) := fun m ↦ by
      have hmw2 : modeWeight L₁ L₂ h 2 m = (modeWeight L₁ L₂ h 1 m) ^ 2 := by
        rw [modeWeight_def, modeWeight_def, pow_one]
      have hsq := sq_nonneg (lam * ‖dc m‖ - modeWeight L₁ L₂ h 1 m * ‖dc m‖)
      have h2 : 2 * lam * (modeWeight L₁ L₂ h 1 m * ‖dc m‖ ^ 2) ≤
          lam ^ 2 * ‖dc m‖ ^ 2 + modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2 := by
        rw [hmw2]; nlinarith only [hsq]
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * lam))
      have hcan : (2 * lam)⁻¹ * (2 * lam * (modeWeight L₁ L₂ h 1 m * ‖dc m‖ ^ 2)) =
          modeWeight L₁ L₂ h 1 m * ‖dc m‖ ^ 2 := by field_simp [hlam_pos.ne']
      have hrhs : (2 * lam)⁻¹ * (lam ^ 2 * ‖dc m‖ ^ 2 + modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2) =
          (lam / 2) * ‖dc m‖ ^ 2 + (2 * lam)⁻¹ * (modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2) := by
        field_simp [hlam_pos.ne']
      linarith only [h3, hcan, hrhs]
    have hdom := (hdc_l2.mul_left (lam / 2)).add (hdc_h2_pair.1.mul_left (2 * lam)⁻¹)
    have hle := hdc_h1.tsum_le_tsum hpt hdom
    rw [(hdc_l2.mul_left (lam / 2)).tsum_add (hdc_h2_pair.1.mul_left (2 * lam)⁻¹),
      tsum_mul_left, tsum_mul_left] at hle
    have hpart2 : (2 * lam)⁻¹ * (∑' m, modeWeight L₁ L₂ h 2 m * ‖dc m‖ ^ 2) < δ / 2 := by
      have hm := mul_le_mul_of_nonneg_left hdc_h2_pair.2 (inv_nonneg.mpr (by positivity :
        (0 : ℝ) ≤ 2 * lam))
      refine hm.trans_lt ?_
      have hrew : (2 * lam)⁻¹ * (4 * M_E2) = (4 * M_E2 / (4 * M_E2 + 1)) * (δ / 2) := by
        dsimp only [lam]; field_simp [hδ_pos.ne']
      rw [hrew]
      have hlt1 : 4 * M_E2 / (4 * M_E2 + 1) < 1 :=
        (div_lt_one (by positivity : (0 : ℝ) < 4 * M_E2 + 1)).mpr (by linarith only)
      nlinarith only [hlt1, hδ_pos]
    have hpart1 : (lam / 2) * (∑' m, ‖dc m‖ ^ 2) < δ / 2 := by
      have hm := mul_le_mul_of_nonneg_left hdc_l2_le (by positivity : 0 ≤ lam / 2)
      refine hm.trans_lt ?_
      have hNlt : Real.sqrt (lam * D / δ) < (N : ℝ) + 1 := by
        have : (N₃ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge3; linarith only [hN₃, this]
      have hsq := pow_lt_pow_left₀ hNlt (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at hsq
      have h1 := (div_lt_iff₀ hδ_pos).mp hsq
      have hrew : (lam / 2) * (C_cauchy * κN) = (lam * D / ((N : ℝ) + 1) ^ 2) / 2 := by
        dsimp only [D, κN]; field_simp [hP_pos.ne']
      rw [hrew]
      have hdiv : lam * D / ((N : ℝ) + 1) ^ 2 < δ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2)).mpr (by linarith only [h1])
      linarith only [hdiv]
    linarith only [hle, hpart1, hpart2]
  have hconv_split : convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (cN N s) k -
        convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (c s) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) (cN N s) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) dc k := by
    have huN_eq : anisoHoriz uN = anisoHoriz (a s) + anisoHoriz du := by
      ext j m; fin_cases j
      · simp [anisoHoriz_zero, du]
      · simp [anisoHoriz_one, du]
    have huN2_eq : uN 2 = a s 2 + du 2 := by ext m; simp [du]
    have hcN_eq : cN N s = c s + dc := by ext m; simp [dc]
    have hc_h1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖c s m‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one m) (sq_nonneg _))
        (summable_modeWeight_mono (by decide : 1 ≤ 2) (hc_h2 s hs))
    have hdc_f1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖dc m‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one m) (sq_nonneg _))
        hdc_h1
    have hcN_f1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖cN N s m‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one m) (sq_nonneg _))
        hcN_h1
    have ha_h_l2 : ∀ j : Fin 2, Summable fun m ↦ ‖anisoHoriz (a s) j m‖ ^ 2 := fun j ↦ by
      fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, ha_l2]
    have hdu_h_l2 : ∀ j : Fin 2, Summable fun m ↦ ‖anisoHoriz du j m‖ ^ 2 := fun j ↦ by
      fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hdu_l2]
    have h1 : convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (cN N s) k =
        convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (cN N s) k +
          convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) (cN N s) k := by
      conv_lhs => rw [huN_eq, huN2_eq]
      exact convect3DCoeff_add_vel ha_h_l2 hdu_h_l2 (ha_l2 2) (hdu_l2 2) hcN_f1 k
    have h2 : convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (cN N s) k =
        convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (c s) k +
          convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) dc k := by
      conv_lhs => rw [hcN_eq]
      exact convect3DCoeff_add_right ha_h_l2 (ha_l2 2) hc_h1 hdc_f1 k
    rw [h1, h2]; ring
  have hconv1_lt : ‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) (cN N s) k‖ < η / 3 := by
    have h1 := conc_norm_convect3D_le_sqrt (mul_nonneg hκN_pos.le hBa_nn) hM_E2_nn
      hdu_l2 hdu_le hcN_h1 hcN_h1_le k
    refine h1.trans_lt ?_
    have hrew : κN * Ba * M_E2 = (Ba * M_E2 / poincareFreqSq L₁ L₂ h) / ((N : ℝ) + 1) ^ 2 := by
      dsimp only [κN]; field_simp [hP_pos.ne']
    rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    have hlt : 9 * Real.sqrt (Ba * M_E2 / poincareFreqSq L₁ L₂ h) / η < (N : ℝ) + 1 := by
      have : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge2; linarith only [hN₂, this]
    have hm := (div_lt_iff₀ hη).mp hlt
    have hdiv : 9 * Real.sqrt (Ba * M_E2 / poincareFreqSq L₁ L₂ h) / ((N : ℝ) + 1) < η :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by linarith only [hm])
    have heq : 3 * (Real.sqrt (Ba * M_E2 / poincareFreqSq L₁ L₂ h) / ((N : ℝ) + 1)) =
        (9 * Real.sqrt (Ba * M_E2 / poincareFreqSq L₁ L₂ h) / ((N : ℝ) + 1)) / 3 := by ring
    linarith only [hdiv, heq]
  have hconv2_lt : ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) dc k‖ < η / 3 := by
    have h1 := conc_norm_convect3D_le_sqrt hBa_nn hδ_pos.le ha_l2 ha_l2_le hdc_h1 hdc_h1_lt.le k
    refine h1.trans_lt ?_
    have hlt : Ba * δ < (η / 9) ^ 2 := by
      have hle : Ba / (Ba + 1) < 1 := (div_lt_one (by positivity : (0 : ℝ) < Ba + 1)).mpr
        (by linarith only)
      have heq : Ba * δ = (Ba / (Ba + 1)) * (η / 9) ^ 2 := by dsimp only [δ]; ring
      rw [heq]; nlinarith only [hle, sq_pos_of_pos (by positivity : 0 < η / 9)]
    have hsq : Real.sqrt (Ba * δ) < η / 9 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hlt
    linarith only [hsq]
  rw [hconv_split]
  have htri : ‖-(νk : ℂ) * (c s k - cN N s k) +
        (convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) (cN N s) k +
          convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) dc k)‖ ≤
      ‖-(νk : ℂ) * (c s k - cN N s k)‖ +
        (‖convect3DCoeff L₁ L₂ h (anisoHoriz du) (du 2) (cN N s) k‖ +
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) dc k‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  linarith only [htri, hvisc_lt, hconv1_lt, hconv2_lt]

/-- Constructive existence of a spectral $H^2 / L^2 H^3$ concentration solution on `[0, T]` driven
by any spectral anisotropic velocity solution `a` on `[0, T]`. -/
theorem exists_spectralConcLocalSol {ν₁ ν₂ ν₃ K₁ K₂ K₃ γ L₁ L₂ h ε T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 0 ≤ T)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a)
    (hs_herm : ∀ k : Mode3, sHat (-k) = starRingEnd ℂ (sHat k))
    (hs_odd : ∀ k : Mode3, sHat (modeVertReflect k) = -sHat k)
    (hs_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2)
    (hc_herm : ∀ k : Mode3, c₀ (-k) = starRingEnd ℂ (c₀ k))
    (hc_odd : ∀ k : Mode3, c₀ (modeVertReflect k) = -c₀ k)
    (hc_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c₀ k‖ ^ 2) :
    ∃ c : ℝ → Mode3 → ℂ, IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T a sHat c₀ c := by
  obtain ⟨B_raw, hB_raw⟩ := ha.h2_bdd
  let Ba : ℝ := (ε ^ 2)⁻¹ * max B_raw 0
  have hBa_nn : 0 ≤ Ba := by positivity
  have ha_h2_le : ∀ t ∈ Icc 0 T, ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t j k‖ ^ 2) ≤ Ba := fun t ht j ↦ by
    have h1 := Finset.single_le_sum
      (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a t m k‖ ^ 2)
      (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      (Finset.mem_univ j)
    have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a t j k‖ ^ 2 ≤ max B_raw 0 :=
      (mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
        (h1.trans ((hB_raw t ht).trans (le_max_left _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
  obtain ⟨U, Ca, hU_nn, hCa_nn, ha_bdd, ha_lip⟩ :=
    anisoLocalSol_mode_lipschitz hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 ha
  let S2 : ℝ := ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2
  let C0 : ℝ := ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖c₀ k‖ ^ 2
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hC0_nn : 0 ≤ C0 := tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  let Kmin : ℝ := min (ε * K₁) (min K₂ K₃)
  let C_lin : ℝ := Kmin + 9 * h1ProdConst L₁ L₂ h * Ba * Kmin⁻¹ + 1
  let C_f : ℝ := 2 * ((1 / h) ^ 2 * Ba + S2)
  let M_E2 : ℝ := (C0 + T * C_f) * Real.exp (T * C_lin)
  let R : ℝ := Real.sqrt (M_E2 + 1)
  have hKmin_pos : 0 < Kmin := lt_min (mul_pos hε0 hK₁) (lt_min hK₂ hK₃)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hM_E2_nn : 0 ≤ M_E2 := by
    have := h1ProdConst_nonneg hL₁ hL₂ hh; positivity
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let sol := fun N ↦ concGalerkinSol L₁ L₂ (R := R) hK₁ hK₂ hK₃ hh hε0 hT hR_nn
    hU_nn hCa_nn N sHat c₀ ha_bdd ha_lip
  let cN : ℕ → ℝ → Mode3 → ℂ := fun N t ↦ embedBox N (sol N t)
  have hub : ∀ N : ℕ,
      (∀ t ∈ Icc 0 T, concStateEnergy L₁ L₂ h 2 N (sol N t) ≤ M_E2) ∧
      (∀ t ∈ Icc 0 T, ballRetract R (sol N t) = sol N t) ∧
      (∫ s in Icc 0 T, concStateEnergy L₁ L₂ h 3 N (sol N s)) ≤ (T + Kmin⁻¹) * M_E2 :=
    concGalerkinSol_uniform_bounds hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 hT hBa_nn hS2_nn hC0_nn
      hU_nn hCa_nn ha_bdd ha_lip ha.herm ha.even0 ha.even1 ha.odd2 ha.h2 ha_h2_le
      hs_herm hs_odd hs_h2 le_rfl hc_herm hc_odd hc_h2 le_rfl
  obtain ⟨C_cauchy, hC_nn, hcauchy⟩ :=
    concGalerkinSol_l2_cauchy hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 hT hBa_nn hS2_nn hC0_nn hU_nn hCa_nn
      ha_bdd ha_lip ha.herm ha.even0 ha.even1 ha.odd2 ha.div ha.h2 ha_h2_le
      hs_herm hs_odd hs_h2 le_rfl hc_herm hc_odd hc_h2 le_rfl
  have hcauchy' : ∀ {N M : ℕ}, N ≤ M → ∀ t ∈ Icc 0 T,
      (∑' k : Mode3, ‖cN M t k - cN N t k‖ ^ 2) ≤
        C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹ :=
    fun hNM t ht ↦ hcauchy hNM t ht
  have hsol_cont : ∀ N : ℕ, Continuous (sol N) := fun N ↦
    continuous_concGalerkinSol L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn hU_nn hCa_nn N sHat c₀
      ha_bdd ha_lip
  have hcN_cont : ∀ N k, Continuous (fun t ↦ cN N t k) := fun N k ↦ by
    by_cases hk : k ∈ modeBox N
    · have heq : (fun t ↦ cN N t k) = fun t ↦ sol N t ⟨k, hk⟩ :=
        funext fun t ↦ embedBox_apply_of_mem _ hk
      rw [heq]; exact (continuous_concState_apply N ⟨k, hk⟩).comp (hsol_cont N)
    · have heq : (fun t ↦ cN N t k) = fun _ ↦ 0 :=
        funext fun t ↦ embedBox_apply_of_not_mem _ hk
      rw [heq]; exact continuous_const
  -- Modewise Cauchy sequence on `Icc 0 T` with rate `sqrt(C_cauchy / P) / (N + 1)`
  let D : ℝ := C_cauchy / poincareFreqSq L₁ L₂ h
  have hD_nn : 0 ≤ D := div_nonneg hC_nn hP_pos.le
  have hmode_cauchy : ∀ {N M : ℕ}, N ≤ M → ∀ t ∈ Icc 0 T, ∀ k : Mode3,
      ‖cN M t k - cN N t k‖ ≤ Real.sqrt D / ((N : ℝ) + 1) := fun {N M} hNM t ht k ↦ by
    have hsum_diff : Summable fun m ↦ ‖cN M t m - cN N t m‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox M) fun m hm ↦ by
        have hmN : m ∉ modeBox N := fun h ↦ hm (modeBox_mono hNM h)
        simp [cN, hm, hmN]
    have hsq := (hsum_diff.le_tsum k fun _ _ ↦ sq_nonneg _).trans (hcauchy' hNM t ht)
    have hrew : C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹ =
        (Real.sqrt D / ((N : ℝ) + 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hD_nn]; dsimp only [D]; field_simp [hP_pos.ne']
    rw [hrew] at hsq
    nlinarith [norm_nonneg (cN M t k - cN N t k),
      div_nonneg (Real.sqrt_nonneg D) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
  have hex_lim : ∀ t ∈ Icc 0 T, ∀ k : Mode3,
      ∃ z : ℂ, Tendsto (fun N ↦ cN N t k) atTop (𝓝 z) := fun t ht k ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt D / η)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hle : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hle)
    rw [dist_eq_norm]
    refine (hmode_cauchy hle t ht k).trans_lt ?_
    have hn1 : Real.sqrt D / η < (n : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have h1 := (div_lt_iff₀ hη).mp hn1
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  let c : ℝ → Mode3 → ℂ := fun t k ↦
    if ht : t ∈ Icc 0 T then (hex_lim t ht k).choose else 0
  have hc_lim : ∀ t ∈ Icc 0 T, ∀ k : Mode3, Tendsto (fun N ↦ cN N t k) atTop (𝓝 (c t k)) :=
    fun t ht k ↦ by simp only [c, ht, ↓reduceDIte]; exact (hex_lim t ht k).choose_spec
  have hc_l2_dist : ∀ N, ∀ t ∈ Icc 0 T,
      Summable (fun k ↦ ‖c t k - cN N t k‖ ^ 2) ∧
      (∑' k : Mode3, ‖c t k - cN N t k‖ ^ 2) ≤
        C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹ := fun N t ht ↦ by
    have h := summable_and_tsum_le_of_tendsto_modes (W := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (a_seq := fun M k ↦ cN (M + N) t k - cN N t k) (a := fun k ↦ c t k - cN N t k)
      (M := C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹)
      (fun k ↦ ((hc_lim t ht k).comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds)
      (fun M ↦ by
        simp only [one_mul]
        exact summable_of_ne_finset_zero (s := modeBox (M + N)) fun m hm ↦ by
          have hmN : m ∉ modeBox N := fun h ↦ hm (modeBox_mono (Nat.le_add_left N M) h)
          simp [cN, hm, hmN])
      (fun M ↦ by
        simp only [one_mul]
        exact hcauchy' (Nat.le_add_left N M) t ht)
    simpa only [one_mul] using h
  have hc_unif : ∀ k : Mode3, TendstoUniformlyOn (fun N t ↦ cN N t k) (fun t ↦ c t k)
      atTop (Icc 0 T) := fun k ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt D / η)
    refine eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq := ((hc_l2_dist N t ht).1.le_tsum k fun _ _ ↦ sq_nonneg _).trans (hc_l2_dist N t ht).2
    have hrew : C_cauchy * (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹ =
        (Real.sqrt D / ((N : ℝ) + 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hD_nn]; dsimp only [D]; field_simp [hP_pos.ne']
    rw [hrew] at hsq
    have hle : ‖c t k - cN N t k‖ ≤ Real.sqrt D / ((N : ℝ) + 1) := by
      nlinarith [norm_nonneg (c t k - cN N t k),
        div_nonneg (Real.sqrt_nonneg D) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    refine hle.trans_lt ?_
    have hN1 : Real.sqrt D / η < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    have h1 := (div_lt_iff₀ hη).mp hN1
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by linarith)
  -- Initial condition, continuity, symmetries, `H²` bound, and `L²(H³)` bound
  have hc_init : c 0 = c₀ := by
    ext k
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    have hev : ∀ᶠ N in atTop, cN N 0 k = c₀ k := eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
      simp only [cN, embedBox_apply_of_mem _ hkN, sol, concGalerkinSol_zero, truncBox_apply]⟩
    exact tendsto_nhds_unique (hc_lim 0 h0 k)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hc_cont : ∀ k, ContinuousOn (fun t ↦ c t k) (Icc 0 T) := fun k ↦
    (hc_unif k).continuousOn (Eventually.of_forall fun N ↦ (hcN_cont N k).continuousOn).frequently
  have hc_t_herm : ∀ t ∈ Icc 0 T, ∀ k, c t (-k) = starRingEnd ℂ (c t k) := fun t ht k ↦ by
    have h1 : Tendsto (fun N ↦ cN N t (-k)) atTop (𝓝 (starRingEnd ℂ (c t k))) := by
      have hconj := (Complex.continuous_conj.tendsto (c t k)).comp (hc_lim t ht k)
      exact hconj.congr fun N ↦ ((concGalerkinSol_symmetries L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn
        hU_nn hCa_nn N ha_bdd ha_lip ha.herm ha.even0 ha.even1 ha.odd2 hs_herm hs_odd hc_herm
        hc_odd t).1 k).symm
    exact tendsto_nhds_unique (hc_lim t ht (-k)) h1
  have hc_t_odd : ∀ t ∈ Icc 0 T, ∀ k, c t (modeVertReflect k) = -c t k := fun t ht k ↦ by
    have h1 : Tendsto (fun N ↦ cN N t (modeVertReflect k)) atTop (𝓝 (-c t k)) := by
      have hneg := (continuous_neg.tendsto (c t k)).comp (hc_lim t ht k)
      exact hneg.congr fun N ↦ ((concGalerkinSol_symmetries L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn
        hU_nn hCa_nn N ha_bdd ha_lip ha.herm ha.even0 ha.even1 ha.odd2 hs_herm hs_odd hc_herm
        hc_odd t).2 k).symm
    exact tendsto_nhds_unique (hc_lim t ht (modeVertReflect k)) h1
  have hc_h2_pair : ∀ t ∈ Icc 0 T,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2) ≤ M_E2 := fun t ht ↦
    summable_and_tsum_le_of_tendsto_modes (W := modeWeight L₁ L₂ h 2)
      (fun k ↦ (modeWeight_pos 2 k).le) (hc_lim t ht)
      (fun N ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [cN, hk])
      (fun N ↦ by rw [← concStateEnergy_eq_tsum L₁ L₂ h 2 N (sol N t)]; exact (hub N).1 t ht)
  have hc_h2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2 :=
    fun t ht ↦ (hc_h2_pair t ht).1
  have hc_h2_le : ∀ t ∈ Icc 0 T, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖c t k‖ ^ 2) ≤ M_E2 :=
    fun t ht ↦ (hc_h2_pair t ht).2
  have hc_h3_pair : (∀ᵐ t ∂volume.restrict (Icc 0 T),
        Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c t k‖ ^ 2) ∧
      IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c t k‖ ^ 2)
        (Icc 0 T) volume := by
    have hE3_int : ∀ N : ℕ,
        IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖cN N t k‖ ^ 2)
          (Icc 0 T) volume := fun N ↦ by
      have heq : (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖cN N t k‖ ^ 2) =
          fun t ↦ ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 3 k * ‖cN N t k‖ ^ 2 := funext fun t ↦
        tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [cN, hk]
      rw [heq]
      exact (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((continuous_pow 2).comp
          (continuous_norm.comp (hcN_cont N k)))).continuousOn.integrableOn_Icc
    have hfat := integrableOn_tsum_le_of_tendsto_modes (T := T) (M := (T + Kmin⁻¹) * M_E2)
      (W := modeWeight L₁ L₂ h 3) (fun k ↦ (modeWeight_pos 3 k).le)
      (a_seq := cN) (a := c)
      (fun k ↦ (hc_cont k).aestronglyMeasurable measurableSet_Icc)
      (fun N k ↦ (hcN_cont N k).continuousOn.aestronglyMeasurable measurableSet_Icc)
      hc_lim
      (fun N _ _ ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [cN, hk])
      hE3_int
      (fun N ↦ by
        have heq : (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖cN N t k‖ ^ 2) =
            fun t ↦ concStateEnergy L₁ L₂ h 3 N (sol N t) := funext fun t ↦
          (concStateEnergy_eq_tsum L₁ L₂ h 3 N (sol N t)).symm
        rw [heq]; exact (hub N).2.2)
    exact ⟨hfat.1, hfat.2.1⟩
  have hrhs_unif : ∀ k : Mode3, TendstoUniformlyOn
      (fun N s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k)
      (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k) atTop (Icc 0 T) :=
    concModalRHS_tendstoUniformlyOn hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 hBa_nn hM_E2_nn hC_nn
      ha.h2 ha_h2_le (fun N t k hk ↦ embedBox_apply_of_not_mem _ hk)
      (fun N t ht ↦ by rw [← concStateEnergy_eq_tsum L₁ L₂ h 2 N (sol N t)]; exact (hub N).1 t ht)
      hc_h2 hc_h2_le hc_l2_dist
  -- Continuity of the Galerkin modal RHS and passing the integral equation to the limit
  have hcN_rhs_cont : ∀ k : Mode3, ∃ N₀ : ℕ, ∀ N ≥ N₀, ContinuousOn
      (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k)
      (Icc 0 T) := fun k ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
    have hlipN := (exists_lipschitz_concGalerkinField (L₁ := L₁) (L₂ := L₂) hK₁ hK₂ hK₃ hh hε0 hT
      hR_nn hU_nn hCa_nn N sHat ha_bdd ha_lip).choose_spec
    have hcontN : Continuous (fun s ↦
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 ⟨k, hkN⟩) :=
      (continuous_concState_apply N ⟨k, hkN⟩).comp
        (continuous_snd.comp (hlipN.continuous.comp (continuous_id.prodMk (hsol_cont N))))
    refine hcontN.continuousOn.congr fun s hs ↦ ?_
    simp only [concGalerkinField_snd, (hub N).2.1 s hs, concModalRHS_apply, cN,
      embedBox_apply_of_mem _ hkN]
  have hrhs_cont : ∀ k : Mode3,
      ContinuousOn (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k) (Icc 0 T) :=
    fun k ↦ by
      obtain ⟨N₀, hN₀⟩ := hcN_rhs_cont k
      exact (hrhs_unif k).continuousOn (eventually_atTop.mpr ⟨N₀, hN₀⟩).frequently
  have hc_eq_int : ∀ t ∈ Icc 0 T, ∀ k : Mode3,
      c t k = c₀ k + ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k := by
    intro t ht k
    obtain ⟨Nc, hNc⟩ := hcN_rhs_cont k
    obtain ⟨Nk, hNk⟩ := exists_mem_modeBox k
    have hev_eq : ∀ᶠ N in atTop, cN N t k = c₀ k +
        ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k := by
      refine eventually_atTop.mpr ⟨Nk, fun N hN ↦ ?_⟩
      have hkN : k ∈ modeBox N := modeBox_mono hN hNk
      have h1 := concGalerkinSol_eq_add_integral L₁ L₂ hK₁ hK₂ hK₃ hh hε0 hT hR_nn hU_nn hCa_nn
        N sHat c₀ ha_bdd ha_lip ⟨k, hkN⟩ ht.1
      change sol N t ⟨k, hkN⟩ = c₀ k + ∫ s in Ioo 0 t,
        (concGalerkinField K₁ K₂ K₃ L₁ L₂ h ε T R N a sHat (s, sol N s)).2 ⟨k, hkN⟩ at h1
      rw [show cN N t k = sol N t ⟨k, hkN⟩ from embedBox_apply_of_mem _ hkN, h1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      simp only [concGalerkinField_snd, (hub N).2.1 s hsT, concModalRHS_apply, cN,
        embedBox_apply_of_mem _ hkN]
    have hint_lim : Tendsto (fun N ↦ c₀ k +
        ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k)
        atTop (𝓝 (c₀ k +
          ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k)) := by
      refine tendsto_const_nhds.add (Metric.tendsto_atTop.mpr fun η hη ↦ ?_)
      have hη' : 0 < η / (T + 1) := by positivity
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp (hrhs_unif k)) (η / (T + 1)) hη')
      refine ⟨max Nc N₁, fun N hN ↦ ?_⟩
      have hintN : IntegrableOn
          (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k)
          (Ioo 0 t) volume :=
        (hNc N ((le_max_left _ _).trans hN)).integrableOn_Icc.mono_set
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
      have hintA : IntegrableOn
          (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k) (Ioo 0 t) volume :=
        (hrhs_cont k).integrableOn_Icc.mono_set
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
      rw [dist_eq_norm, ← integral_sub hintN hintA]
      calc ‖∫ s in Ioo 0 t, (concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k
              - concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k)‖
          ≤ ∫ s in Ioo 0 t, ‖concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (concVelTrunc N T a s) sHat (cN N s) k
              - concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo 0 t, (η / (T + 1)) := by
            refine setIntegral_mono_on (hintN.sub hintA).norm
              (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo
              fun s hs ↦ ?_
            have hlt := hN₁ N ((le_max_right _ _).trans hN) s ⟨hs.1.le, hs.2.le.trans ht.2⟩
            rw [dist_eq_norm, norm_sub_rev] at hlt
            exact hlt.le
        _ = t * (η / (T + 1)) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal ht.1, smul_eq_mul]
        _ ≤ T * (η / (T + 1)) := mul_le_mul_of_nonneg_right ht.2 hη'.le
        _ < η := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < T + 1)]
            nlinarith only [hη, hT]
    exact tendsto_nhds_unique (hc_lim t ht k) (hint_lim.congr' (hev_eq.mono fun _ h ↦ h.symm))
  exact ⟨c, ⟨hc_init, hc_t_herm, hc_t_odd, hc_cont, hc_h2, ⟨M_E2, hc_h2_le⟩, hc_h3_pair.1,
    hc_h3_pair.2, fun k ↦ (hrhs_cont k).integrableOn_Icc, hc_eq_int⟩⟩

end ConcSpectralLimit

end

end TauCeti.PDE

end
