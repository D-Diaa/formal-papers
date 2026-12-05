module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicLocal
public import PaperLib.Analysis.PrimitiveEquations.PeriodicPEModal

/-!
# Uniform $O(1/(N+1)^2)$ $L^2$ Cauchy Estimate for 3D $\varepsilon$-Anisotropic NS

This module proves the uniform-in-time $O(1/(N+1)^2)$ $\varepsilon$-weighted $L^2$ Cauchy bound
between Galerkin truncations `N ≤ M'` of the 3D $\varepsilon$-anisotropic periodic Navier–Stokes
system on `[0, anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M]`.

## Main declarations

* `TauCeti.PDE.anisoGalerkinSol_l2_cauchy`: uniform-in-time $O(1/(N+1)^2)$ $\varepsilon$-weighted
  $L^2$ Cauchy estimate between Galerkin truncations `N ≤ M'`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section AnisoCauchyEstimate

private lemma aniso_neg_two_re_mul_conj_le_young {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    -(2 * (z * starRingEnd ℂ w).re) ≤ α * ‖z‖ ^ 2 + α⁻¹ * ‖w‖ ^ 2 := by
  have h1 : -(z * starRingEnd ℂ w).re ≤ ‖z‖ * ‖w‖ := by
    have hre : |(z * starRingEnd ℂ w).re| ≤ ‖z * starRingEnd ℂ w‖ :=
      Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_conj] at hre
    linarith [neg_abs_le (z * starRingEnd ℂ w).re]
  have hsq : 0 ≤ (α * ‖z‖ - ‖w‖) ^ 2 := sq_nonneg _
  have hmul : 2 * α * (‖z‖ * ‖w‖) ≤ α ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 := by nlinarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
  have hL : α⁻¹ * (2 * α * (‖z‖ * ‖w‖)) = 2 * (‖z‖ * ‖w‖) := by
    field_simp [hα.ne']
  have hR : α⁻¹ * (α ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2) = α * ‖z‖ ^ 2 + α⁻¹ * ‖w‖ ^ 2 := by
    field_simp [hα.ne']
  linarith

private lemma aniso_l2_inner_young {α : ℝ} (hα : 0 < α) (ε : ℝ) (N : ℕ)
    {g : Fin 3 → Mode3 → ℂ} (hg : ∀ i, Summable fun k ↦ ‖g i k‖ ^ 2)
    (p : AnisoState N) :
    (∑ k : ModeBoxSub N,
      -(2 * ∑ i : Fin 3, epsCompWeight ε i * (g i k.1 * starRingEnd ℂ (p i k)).re)) ≤
      α * (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖g i k‖ ^ 2) +
        α⁻¹ * (∑ i : Fin 3, epsCompWeight ε i * ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) := by
  have hpt : ∀ k : ModeBoxSub N,
      -(2 * ∑ i : Fin 3, epsCompWeight ε i * (g i k.1 * starRingEnd ℂ (p i k)).re) ≤
        ∑ i : Fin 3, epsCompWeight ε i * (α * ‖g i k.1‖ ^ 2 + α⁻¹ * ‖p i k‖ ^ 2) :=
    fun k ↦ by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hy := aniso_neg_two_re_mul_conj_le_young hα (g i k.1) (p i k)
      have hrew : -(2 * (epsCompWeight ε i * (g i k.1 * starRingEnd ℂ (p i k)).re)) =
          epsCompWeight ε i * (-(2 * (g i k.1 * starRingEnd ℂ (p i k)).re)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hy (epsCompWeight_nonneg ε i)
  have hrew_sum :
      (∑ i : Fin 3, ∑ k : ModeBoxSub N,
          epsCompWeight ε i * (α * ‖g i k.1‖ ^ 2 + α⁻¹ * ‖p i k‖ ^ 2)) =
        α * (∑ i : Fin 3, epsCompWeight ε i * ∑ k ∈ modeBox N, ‖g i k‖ ^ 2) +
          α⁻¹ * (∑ i : Fin 3, epsCompWeight ε i * ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort (modeBox N) (fun k ↦ ‖g i k‖ ^ 2),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  calc (∑ k : ModeBoxSub N,
          -(2 * ∑ i : Fin 3, epsCompWeight ε i * (g i k.1 * starRingEnd ℂ (p i k)).re))
      ≤ ∑ k : ModeBoxSub N,
          ∑ i : Fin 3, epsCompWeight ε i * (α * ‖g i k.1‖ ^ 2 + α⁻¹ * ‖p i k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
    _ = ∑ i : Fin 3, ∑ k : ModeBoxSub N,
          epsCompWeight ε i * (α * ‖g i k.1‖ ^ 2 + α⁻¹ * ‖p i k‖ ^ 2) :=
        Finset.sum_comm
    _ = α * (∑ i : Fin 3, epsCompWeight ε i * ∑ k ∈ modeBox N, ‖g i k‖ ^ 2) +
          α⁻¹ * (∑ i : Fin 3, epsCompWeight ε i * ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) :=
        hrew_sum
    _ ≤ α * (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖g i k‖ ^ 2) +
          α⁻¹ * (∑ i : Fin 3, epsCompWeight ε i * ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            ((hg i).sum_le_tsum (modeBox N) fun _ _ ↦ sq_nonneg _)
            (epsCompWeight_nonneg ε i)) hα.le) le_rfl

private lemma anisoCauchy_tail_bounds {L₁ L₂ h ε B : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N M' : ℕ} {xM : AnisoState M'}
    (hE2M : anisoStateEnergy L₁ L₂ h ε 2 M' xM ≤ B) :
    let uM : Fin 3 → Mode3 → ℂ := anisoEmbed M' xM
    let q : Fin 3 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else uM i k
    let κN : ℝ := (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹
    (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖q i k‖ ^ 2) ≤ κN * B ∧
      (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2) ≤ κN * B ∧
      (∑' k : Mode3, ‖q 0 k‖ ^ 2) + (∑' k : Mode3, ‖q 1 k‖ ^ 2) +
        (∑' k : Mode3, ‖q 2 k‖ ^ 2) ≤ (ε ^ 2)⁻¹ * (κN * B) := by
  intro uM q κN
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hκN_nn : 0 ≤ κN := by positivity
  have huM_summ : ∀ i : Fin 3,
      Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2 := fun i ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [uM, hk]
  have hq_summ0 : ∀ i : Fin 3, Summable fun k : Mode3 ↦ ‖q i k‖ ^ 2 := fun i ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk]
  have hq_summ1 : ∀ i : Fin 3,
      Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2 := fun i ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk]
  have hq_pt0 : ∀ (i : Fin 3) (k : Mode3),
      ‖q i k‖ ^ 2 ≤ κN * (modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) := fun i k ↦ by
    by_cases hk : k ∈ modeBox N
    · simp only [q, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hκN_nn (mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
    · simp only [q, hk, ↓reduceIte]
      have hf := poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hk
      have hmw : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 2 k :=
        (show modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 2) k)
      have h1 : 1 ≤ κN * modeWeight L₁ L₂ h 2 k := by
        dsimp only [κN]
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact hf.trans hmw
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖uM i k‖)]
  have hq_pt1 : ∀ (i : Fin 3) (k : Mode3),
      modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2 ≤
        κN * (modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) := fun i k ↦ by
    by_cases hk : k ∈ modeBox N
    · simp only [q, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg hκN_nn (mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
    · simp only [q, hk, ↓reduceIte]
      have hf := poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hk
      have hf_nn : 0 ≤ modeFreqSq L₁ L₂ h k := modeFreqSq_nonneg k
      have hsq : poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2 * modeFreqSq L₁ L₂ h k ≤
          modeWeight L₁ L₂ h 2 k := by
        have h2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]; nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hf hf_nn]
      have h1 : modeFreqSq L₁ L₂ h k ≤ κN * modeWeight L₁ L₂ h 2 k := by
        dsimp only [κN]
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖uM i k‖)]
  have hE2 : (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) ≤ B := by
    rw [← anisoStateEnergy_eq_tsum L₁ L₂ h ε 2 M' xM]; exact hE2M
  have hpull : (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, κN * (modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2)) =
      κN * ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [tsum_mul_left]; ring
  have hb0 : (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖q i k‖ ^ 2) ≤ κN * B := by
    calc _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, κN * (modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((hq_summ0 i).tsum_le_tsum (hq_pt0 i) ((huM_summ i).mul_left κN))
            (epsCompWeight_nonneg ε i)
      _ = κN * ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2 := hpull
      _ ≤ κN * B := mul_le_mul_of_nonneg_left hE2 hκN_nn
  have hb1 : (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2) ≤ κN * B := by
    calc _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, κN * (modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((hq_summ1 i).tsum_le_tsum (hq_pt1 i) ((huM_summ i).mul_left κN))
            (epsCompWeight_nonneg ε i)
      _ = κN * ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uM i k‖ ^ 2 := hpull
      _ ≤ κN * B := mul_le_mul_of_nonneg_left hE2 hκN_nn
  have hbunw : (∑' k : Mode3, ‖q 0 k‖ ^ 2) + (∑' k : Mode3, ‖q 1 k‖ ^ 2) +
      (∑' k : Mode3, ‖q 2 k‖ ^ 2) ≤ (ε ^ 2)⁻¹ * (κN * B) := by
    have hinv_ge : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hε0)).mpr (by nlinarith)
    have hnn : ∀ i : Fin 3, 0 ≤ ∑' k : Mode3, ‖q i k‖ ^ 2 :=
      fun i ↦ tsum_nonneg fun _ ↦ sq_nonneg _
    have hcan : (ε ^ 2)⁻¹ * (ε ^ 2 * ∑' k : Mode3, ‖q 2 k‖ ^ 2) =
        ∑' k : Mode3, ‖q 2 k‖ ^ 2 := by field_simp [hε0.ne']
    have hb0' := mul_le_mul_of_nonneg_left hb0 (inv_nonneg.mpr (sq_nonneg ε))
    rw [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
      one_mul, one_mul] at hb0'
    nlinarith [hnn 0, hnn 1, hnn 2]
  exact ⟨hb0, hb1, hbunw⟩

private lemma anisoCauchy_convect_split {L₁ L₂ h : ℝ} {N M' : ℕ} (hNM' : N ≤ M')
    (xN : AnisoState N) (xM : AnisoState M') (i : Fin 3) (k : Mode3) :
    let uN : Fin 3 → Mode3 → ℂ := anisoEmbed N xN
    let uM : Fin 3 → Mode3 → ℂ := anisoEmbed M' xM
    let p : AnisoState N := fun j m ↦ xM j ⟨m.1, modeBox_mono hNM' m.2⟩ - xN j m
    let pE : Fin 3 → Mode3 → ℂ := anisoEmbed N p
    let q : Fin 3 → Mode3 → ℂ := fun j m ↦ if m ∈ modeBox N then 0 else uM j m
    convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) (uM i) k -
        convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (uN i) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (pE i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (q i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz pE) (pE 2) (uM i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz q) (q 2) (uM i) k := by
  intro uN uM p pE q
  have hsplit : ∀ j m, uM j m = uN j m + (pE j m + q j m) := fun j m ↦ by
    by_cases hm : m ∈ modeBox N
    · simp only [uM, uN, pE, q, p, hm, ↓reduceIte, anisoEmbed_apply_of_mem _ _ hm,
        anisoEmbed_apply_of_mem _ _ (modeBox_mono hNM' hm)]; ring
    · simp only [uN, pE, q, hm, ↓reduceIte, anisoEmbed_apply_of_not_mem _ _ hm]; ring
  have hsuN : ∀ j, Summable fun m ↦ ‖uN j m‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [uN, hm]
  have hspE : ∀ j, Summable fun m ↦ ‖pE j m‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [pE, hm]
  have hsq : ∀ j, Summable fun m ↦ ‖q j m‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by simp [q, uM, hm]
  have hsfuN : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖uN i m‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [uN, hm]
  have hsfpE : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖pE i m‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox N) fun m hm ↦ by simp [pE, hm]
  have hsfq : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖q i m‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by simp [q, uM, hm]
  have hsfuM : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖uM i m‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by simp [uM, hm]
  have hvel_eq : anisoHoriz uM = anisoHoriz uN + (anisoHoriz pE + anisoHoriz q) := by
    ext j m; fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hsplit]
  have huM2 : uM 2 = uN 2 + (pE 2 + q 2) := funext fun m ↦ hsplit 2 m
  have huMi : uM i = uN i + (pE i + q i) := funext fun m ↦ hsplit i m
  have hspq_l2 : ∀ j, Summable fun m ↦ ‖(pE j + q j) m‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by
      have hmN : m ∉ modeBox N := fun h ↦ hm (modeBox_mono hNM' h)
      simp [pE, q, uM, hm, hmN]
  have hspq_f1 : Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖(pE i + q i) m‖ ^ 2 :=
    summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by
      have hmN : m ∉ modeBox N := fun h ↦ hm (modeBox_mono hNM' h)
      simp [pE, q, uM, hm, hmN]
  have h1 : convect3DCoeff L₁ L₂ h (anisoHoriz uM) (uM 2) (uM i) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (uM i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz pE + anisoHoriz q) (pE 2 + q 2) (uM i) k := by
    rw [hvel_eq, huM2]
    exact convect3DCoeff_add_vel
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hsuN])
      (fun j ↦ by fin_cases j <;> simpa [anisoHoriz_zero, anisoHoriz_one] using hspq_l2 _)
      (hsuN 2) (hspq_l2 2) hsfuM k
  have h2 : convect3DCoeff L₁ L₂ h (anisoHoriz pE + anisoHoriz q) (pE 2 + q 2) (uM i) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz pE) (pE 2) (uM i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz q) (q 2) (uM i) k :=
    convect3DCoeff_add_vel
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hspE])
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hsq])
      (hspE 2) (hsq 2) hsfuM k
  have h3 : convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (uM i) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (uN i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (pE i + q i) k := by
    rw [huMi]
    exact convect3DCoeff_add_right
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hsuN])
      (hsuN 2) hsfuN hspq_f1 k
  have h4 : convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (pE i + q i) k =
      convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (pE i) k +
        convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (q i) k :=
    convect3DCoeff_add_right
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hsuN])
      (hsuN 2) hsfpE hsfq k
  rw [h1, h2, h3, h4]; ring

private lemma anisoCauchy_pointwise_step {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R B : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 < B)
    {N M' : ℕ} (hNM' : N ≤ M') {xN : AnisoState N} {xM : AnisoState M'}
    (hEN : anisoStateEnergy L₁ L₂ h ε 2 N xN ≤ B)
    (hEM : anisoStateEnergy L₁ L₂ h ε 2 M' xM ≤ B)
    (hclN : ballRetract R xN = xN) (hclM : ballRetract R xM = xM)
    (hN_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * anisoEmbed N xN 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * anisoEmbed N xN 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * anisoEmbed N xN 2 k = 0)
    (hM_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * anisoEmbed M' xM 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * anisoEmbed M' xM 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * anisoEmbed M' xM 2 k = 0) :
    let νmin := min ν₁ (min ν₂ ν₃)
    let S := sobolevConst L₁ L₂ h
    let K := 3 * S * ((ε ^ 2)⁻¹ * B)
    let α := 2 * νmin / (K + 1)
    let κN := (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹
    let p : AnisoState N := fun i k ↦ xM i ⟨k.1, modeBox_mono hNM' k.2⟩ - xN i k
    let df : AnisoState N := fun i k ↦
      anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R M' xM i
          ⟨k.1, modeBox_mono hNM' k.2⟩ -
        anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N xN i k
    (∑ k : ModeBoxSub N,
      2 * ∑ i : Fin 3, epsCompWeight ε i * (df i k * starRingEnd ℂ (p i k)).re) ≤
      κN * (K * B + 3 * S * (ε ^ 2)⁻¹ * B * anisoStateEnergy L₁ L₂ h ε 3 M' xM) +
        (α⁻¹ + 3 + 3 * S * (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 3 M' xM) *
          anisoStateEnergy L₁ L₂ h ε 0 N p := by
  intro νmin S K α κN p df
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hK_nn : 0 ≤ K := by positivity
  have hα_pos : 0 < α := by positivity
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hκN_nn : 0 ≤ κN := by positivity
  let uN := anisoEmbed N xN
  let uM := anisoEmbed M' xM
  let pE := anisoEmbed N p
  let q : Fin 3 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else uM i k
  have hp_div : ∀ k : ModeBoxSub N, (modeFreq L₁ L₂ h k.1 0 : ℂ) * p 0 k +
      (modeFreq L₁ L₂ h k.1 1 : ℂ) * p 1 k +
      (modeFreq L₁ L₂ h k.1 2 : ℂ) * p 2 k = 0 := fun k ↦ by
    have h1 := hM_div k.1
    have h2 := hN_div k.1
    rw [anisoEmbed_apply_of_mem _ 0 (modeBox_mono hNM' k.2),
      anisoEmbed_apply_of_mem _ 1 (modeBox_mono hNM' k.2),
      anisoEmbed_apply_of_mem _ 2 (modeBox_mono hNM' k.2)] at h1
    rw [anisoEmbed_apply_of_mem _ 0 k.2, anisoEmbed_apply_of_mem _ 1 k.2,
      anisoEmbed_apply_of_mem _ 2 k.2] at h2
    dsimp only [p]; linear_combination h1 - h2
  let g₁ : Fin 3 → Mode3 → ℂ :=
    fun i k ↦ convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (pE i) k
  let g₂ : Fin 3 → Mode3 → ℂ :=
    fun i k ↦ convect3DCoeff L₁ L₂ h (anisoHoriz uN) (uN 2) (q i) k
  let g₃ : Fin 3 → Mode3 → ℂ :=
    fun i k ↦ convect3DCoeff L₁ L₂ h (anisoHoriz pE) (pE 2) (uM i) k
  let g₄ : Fin 3 → Mode3 → ℂ :=
    fun i k ↦ convect3DCoeff L₁ L₂ h (anisoHoriz q) (q 2) (uM i) k
  have hinner_eq : ∀ k : ModeBoxSub N,
      2 * (∑ i : Fin 3, epsCompWeight ε i * (df i k * starRingEnd ℂ (p i k)).re) =
        -(2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 *
            ∑ i : Fin 3, epsCompWeight ε i * ‖p i k‖ ^ 2) +
          (-(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₁ i k.1 * starRingEnd ℂ (p i k)).re)) +
          (-(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₂ i k.1 * starRingEnd ℂ (p i k)).re)) +
          (-(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₃ i k.1 * starRingEnd ℂ (p i k)).re)) +
          (-(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₄ i k.1 * starRingEnd ℂ (p i k)).re)) := by
    intro k
    have hdf_eq : ∀ i : Fin 3, df i k = leray3DEps L₁ L₂ h ε k.1
        (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uM j k.1 -
          anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uN j k.1) i := fun i ↦ by
      dsimp only [df]
      rw [anisoGalerkinField_eq_anisoModalRHS hclM i ⟨k.1, modeBox_mono hNM' k.2⟩,
        anisoGalerkinField_eq_anisoModalRHS hclN i k]
      change leray3DEps L₁ L₂ h ε k.1
          (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uM j k.1) i -
        leray3DEps L₁ L₂ h ε k.1
          (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uN j k.1) i = _
      rw [← leray3DEps_sub]; rfl
    have hdrop := congrArg Complex.re (leray3DEps_epsInner_eq hε0.ne' k.1
      (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uM j k.1 -
        anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uN j k.1)
      (fun j ↦ p j k) (hp_div k))
    have hre_sum : ∀ (v : Fin 3 → ℂ),
        (∑ i : Fin 3, (epsCompWeight ε i : ℂ) * v i * starRingEnd ℂ (p i k)).re =
          ∑ i : Fin 3, epsCompWeight ε i * (v i * starRingEnd ℂ (p i k)).re := fun v ↦ by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hre_sum, hre_sum] at hdrop
    have hL : (∑ i : Fin 3, epsCompWeight ε i * (df i k * starRingEnd ℂ (p i k)).re) =
        ∑ i : Fin 3, epsCompWeight ε i *
          ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uM i k.1 -
            anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uN i k.1) *
            starRingEnd ℂ (p i k)).re := by
      rw [← hdrop]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hdf_eq i]
    rw [hL]
    have hraw : ∀ i : Fin 3,
        anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uM i k.1 -
            anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uN i k.1 =
          -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p i k -
            coriolis3DCoeff γ pE i k.1 -
            (g₁ i k.1 + g₂ i k.1 + g₃ i k.1 + g₄ i k.1) := fun i ↦ by
      have hp_eq : uM i k.1 - uN i k.1 = p i k := by
        simp only [uM, uN, p, anisoEmbed_apply_of_mem _ _ k.2,
          anisoEmbed_apply_of_mem _ _ (modeBox_mono hNM' k.2)]
      have hcor : coriolis3DCoeff γ uM i k.1 - coriolis3DCoeff γ uN i k.1 =
          coriolis3DCoeff γ pE i k.1 := by
        fin_cases i
        · simp only [Fin.zero_eta, coriolis3DCoeff_zero, pE, anisoEmbed_apply_of_mem _ _ k.2,
            uM, uN, p, anisoEmbed_apply_of_mem _ _ (modeBox_mono hNM' k.2)]; ring
        · simp only [Fin.mk_one, coriolis3DCoeff_one, pE, anisoEmbed_apply_of_mem _ _ k.2,
            uM, uN, p, anisoEmbed_apply_of_mem _ _ (modeBox_mono hNM' k.2)]; ring
        · simp only [Fin.reduceFinMk, coriolis3DCoeff_two, sub_self]
      have hcs := anisoCauchy_convect_split (L₁ := L₁) (L₂ := L₂) (h := h) hNM' xN xM i k.1
      simp only [anisoRawTerm_apply]
      linear_combination
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * hp_eq - hcor - hcs
    have hterm : ∀ i : Fin 3,
        ((anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uM i k.1 -
            anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h uN i k.1) * starRingEnd ℂ (p i k)).re =
          -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * ‖p i k‖ ^ 2) -
            (coriolis3DCoeff γ pE i k.1 * starRingEnd ℂ (pE i k.1)).re -
            (g₁ i k.1 * starRingEnd ℂ (p i k)).re -
            (g₂ i k.1 * starRingEnd ℂ (p i k)).re -
            (g₃ i k.1 * starRingEnd ℂ (p i k)).re -
            (g₄ i k.1 * starRingEnd ℂ (p i k)).re := by
      intro i
      rw [hraw i]
      have hvisc : (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p i k *
          starRingEnd ℂ (p i k)).re =
          -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * ‖p i k‖ ^ 2) := by
        rw [neg_mul, neg_mul, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul,
          Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hpE_k : pE i k.1 = p i k := anisoEmbed_apply_of_mem p i k.2
      rw [hpE_k]
      simp only [sub_mul, add_mul, Complex.sub_re, Complex.add_re, hvisc]
      ring
    have hcor0 := coriolis3DCoeff_epsInner_re_eq_zero γ ε pE k.1
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [hcor0]
    have hvf : (∑ i : Fin 3, epsCompWeight ε i *
          (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * ‖p i k‖ ^ 2)) =
        anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 *
          ∑ i : Fin 3, epsCompWeight ε i * ‖p i k‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hvf]; ring
  have hsum_eq : (∑ k : ModeBoxSub N,
        2 * ∑ i : Fin 3, epsCompWeight ε i * (df i k * starRingEnd ℂ (p i k)).re) =
      -(∑ k : ModeBoxSub N, 2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 *
          ∑ i : Fin 3, epsCompWeight ε i * ‖p i k‖ ^ 2) +
        (∑ k : ModeBoxSub N,
          -(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₁ i k.1 * starRingEnd ℂ (p i k)).re)) +
        (∑ k : ModeBoxSub N,
          -(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₂ i k.1 * starRingEnd ℂ (p i k)).re)) +
        (∑ k : ModeBoxSub N,
          -(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₃ i k.1 * starRingEnd ℂ (p i k)).re)) +
        (∑ k : ModeBoxSub N,
          -(2 * ∑ i : Fin 3, epsCompWeight ε i *
            (g₄ i k.1 * starRingEnd ℂ (p i k)).re)) := by
    simp_rw [hinner_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hvisc_le : 2 * νmin * anisoStateDissip L₁ L₂ h ε 0 N p ≤
      ∑ k : ModeBoxSub N, 2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 *
        ∑ i : Fin 3, epsCompWeight ε i * ‖p i k‖ ^ 2 := by
    have hD0 : 2 * νmin * anisoStateDissip L₁ L₂ h ε 0 N p =
        ∑ k : ModeBoxSub N, 2 * (νmin * modeFreqSq L₁ L₂ h k.1) *
          ∑ i : Fin 3, epsCompWeight ε i * ‖p i k‖ ^ 2 := by
      rw [anisoStateDissip_def, Finset.mul_sum]
      trans ∑ i : Fin 3, ∑ k : ModeBoxSub N,
          2 * (νmin * modeFreqSq L₁ L₂ h k.1) * (epsCompWeight ε i * ‖p i k‖ ^ 2)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [modeWeight_def, pow_zero, one_mul]; ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
    rw [hD0]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (min_mul_modeFreqSq_le_anisoViscCoeff L₁ L₂ h k.1) zero_le_two)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i) (sq_nonneg _))
  have hE0_eq : (∑ i : Fin 3, epsCompWeight ε i * ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) =
      anisoStateEnergy L₁ L₂ h ε 0 N p := by
    rw [anisoStateEnergy_def]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (epsCompWeight ε i * ·)
      (Finset.sum_congr rfl fun k _ ↦ by rw [modeWeight_def, pow_zero, one_mul])
  have huN_h2 : ∀ j : Fin 3,
      Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uN j k‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [uN, hk]
  have huM_h3 : ∀ j : Fin 3,
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖uM j k‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [uM, hk]
  have hpE_l2 : ∀ j : Fin 3, Summable fun k ↦ ‖pE j k‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [pE, hk]
  have hpE_f1 : ∀ j : Fin 3,
      Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖pE j k‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [pE, hk]
  have hq_l2 : ∀ j : Fin 3, Summable fun k ↦ ‖q j k‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk]
  have hq_f1 : ∀ j : Fin 3,
      Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖q j k‖ ^ 2 := fun j ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk]
  have huN_unw : (∑' k, modeWeight L₁ L₂ h 2 k * ‖uN 0 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 2 k * ‖uN 1 k‖ ^ 2) +
      (∑' k, modeWeight L₁ L₂ h 2 k * ‖uN 2 k‖ ^ 2) ≤ (ε ^ 2)⁻¹ * B :=
    (anisoStateEnergy_unweighted_le hε0 hε1 2 N xN).trans
      (mul_le_mul_of_nonneg_left hEN (by positivity))
  have hpE_unw : (∑' k, ‖pE 0 k‖ ^ 2) + (∑' k, ‖pE 1 k‖ ^ 2) +
      (∑' k, ‖pE 2 k‖ ^ 2) ≤ (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 0 N p := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      anisoStateEnergy_unweighted_le (L₁ := L₁) (L₂ := L₂) (h := h) hε0 hε1 0 N p
  obtain ⟨_, hq_f1_bd, hq_unw⟩ := anisoCauchy_tail_bounds hL₁ hL₂ hh hε0 hε1 (N := N) hEM
  have hcb1 : ∀ i : Fin 3, Summable (fun k ↦ ‖g₁ i k‖ ^ 2) ∧
      (∑' k, ‖g₁ i k‖ ^ 2) ≤ K * ∑' k, modeFreqSq L₁ L₂ h k * ‖pE i k‖ ^ 2 := fun i ↦ by
    obtain ⟨hs, hb⟩ := convect3DCoeff_l2_bound_vel_h2 (uh := anisoHoriz uN) (u3 := uN 2)
      (g := pE i) hL₁ hL₂ hh
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, huN_h2])
      (huN_h2 2) (hpE_f1 i)
    refine ⟨hs, hb.trans ?_⟩
    simp only [anisoHoriz_zero, anisoHoriz_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huN_unw (by positivity))
      (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
  have hcb2 : ∀ i : Fin 3, Summable (fun k ↦ ‖g₂ i k‖ ^ 2) ∧
      (∑' k, ‖g₂ i k‖ ^ 2) ≤ K * ∑' k, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2 := fun i ↦ by
    obtain ⟨hs, hb⟩ := convect3DCoeff_l2_bound_vel_h2 (uh := anisoHoriz uN) (u3 := uN 2)
      (g := q i) hL₁ hL₂ hh
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, huN_h2])
      (huN_h2 2) (hq_f1 i)
    refine ⟨hs, hb.trans ?_⟩
    simp only [anisoHoriz_zero, anisoHoriz_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huN_unw (by positivity))
      (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
  have hcb3 : ∀ i : Fin 3, Summable (fun k ↦ ‖g₃ i k‖ ^ 2) ∧
      (∑' k, ‖g₃ i k‖ ^ 2) ≤
        3 * S * ((ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 0 N p) *
          ∑' k, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2 := fun i ↦ by
    obtain ⟨hs, hb⟩ := convect3DCoeff_l2_bound_grad_h2 (uh := anisoHoriz pE) (u3 := pE 2)
      (g := uM i) hL₁ hL₂ hh
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hpE_l2])
      (hpE_l2 2) (huM_h3 i)
    refine ⟨hs, hb.trans ?_⟩
    simp only [anisoHoriz_zero, anisoHoriz_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpE_unw (by positivity))
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
  have hcb4 : ∀ i : Fin 3, Summable (fun k ↦ ‖g₄ i k‖ ^ 2) ∧
      (∑' k, ‖g₄ i k‖ ^ 2) ≤ 3 * S * ((ε ^ 2)⁻¹ * (κN * B)) *
        ∑' k, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2 := fun i ↦ by
    obtain ⟨hs, hb⟩ := convect3DCoeff_l2_bound_grad_h2 (uh := anisoHoriz q) (u3 := q 2)
      (g := uM i) hL₁ hL₂ hh
      (fun j ↦ by fin_cases j <;> simp [anisoHoriz_zero, anisoHoriz_one, hq_l2])
      (hq_l2 2) (huM_h3 i)
    refine ⟨hs, hb.trans ?_⟩
    simp only [anisoHoriz_zero, anisoHoriz_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_unw (by positivity))
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
  have hg1_bd : (∑ k : ModeBoxSub N,
        -(2 * ∑ i : Fin 3, epsCompWeight ε i * (g₁ i k.1 * starRingEnd ℂ (p i k)).re)) ≤
      2 * νmin * anisoStateDissip L₁ L₂ h ε 0 N p +
        α⁻¹ * anisoStateEnergy L₁ L₂ h ε 0 N p := by
    have hy := aniso_l2_inner_young hα_pos ε N (fun i ↦ (hcb1 i).1) p
    rw [hE0_eq] at hy
    have hsum1 : (∑ i : Fin 3, epsCompWeight ε i * ∑' k, ‖g₁ i k‖ ^ 2) ≤
        K * anisoStateDissip L₁ L₂ h ε 0 N p := by
      calc _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
              (K * ∑' k, modeFreqSq L₁ L₂ h k * ‖pE i k‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hcb1 i).2 (epsCompWeight_nonneg ε i)
        _ = K * anisoStateDissip L₁ L₂ h ε 0 N p := by
            rw [anisoStateDissip_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hts : (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖pE i k‖ ^ 2) =
                ∑ k : ModeBoxSub N, modeWeight L₁ L₂ h 0 k.1 * modeFreqSq L₁ L₂ h k.1 *
                  ‖p i k‖ ^ 2 := by
              rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [pE, hk],
                ← Finset.sum_coe_sort (modeBox N)]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [pE]
              rw [modeWeight_def, pow_zero, one_mul, anisoEmbed_apply_of_mem p i k.2]
            rw [hts]; ring
    have hαK : α * K ≤ 2 * νmin := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < K + 1)]
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hsum1 hα_pos.le
    have h2 := mul_le_mul_of_nonneg_right hαK (anisoStateDissip_nonneg L₁ L₂ h ε 0 N p)
    linarith
  have hg2_bd : (∑ k : ModeBoxSub N,
        -(2 * ∑ i : Fin 3, epsCompWeight ε i * (g₂ i k.1 * starRingEnd ℂ (p i k)).re)) ≤
      κN * (K * B) + anisoStateEnergy L₁ L₂ h ε 0 N p := by
    have hy := aniso_l2_inner_young zero_lt_one ε N (fun i ↦ (hcb2 i).1) p
    rw [hE0_eq, one_mul, inv_one, one_mul] at hy
    have hsum2 : (∑ i : Fin 3, epsCompWeight ε i * ∑' k, ‖g₂ i k‖ ^ 2) ≤
        κN * (K * B) := by
      calc _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
              (K * ∑' k, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hcb2 i).2 (epsCompWeight_nonneg ε i)
        _ = K * ∑ i : Fin 3, epsCompWeight ε i *
              ∑' k, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ K * (κN * B) := mul_le_mul_of_nonneg_left hq_f1_bd hK_nn
        _ = κN * (K * B) := by ring
    linarith
  have hg3_bd : (∑ k : ModeBoxSub N,
        -(2 * ∑ i : Fin 3, epsCompWeight ε i * (g₃ i k.1 * starRingEnd ℂ (p i k)).re)) ≤
      3 * S * (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 3 M' xM *
        anisoStateEnergy L₁ L₂ h ε 0 N p + anisoStateEnergy L₁ L₂ h ε 0 N p := by
    have hy := aniso_l2_inner_young zero_lt_one ε N (fun i ↦ (hcb3 i).1) p
    rw [hE0_eq, one_mul, inv_one, one_mul] at hy
    have hsum3 : (∑ i : Fin 3, epsCompWeight ε i * ∑' k, ‖g₃ i k‖ ^ 2) ≤
        3 * S * (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 3 M' xM *
          anisoStateEnergy L₁ L₂ h ε 0 N p := by
      calc _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
              (3 * S * ((ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 0 N p) *
                ∑' k, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hcb3 i).2 (epsCompWeight_nonneg ε i)
        _ = 3 * S * (ε ^ 2)⁻¹ * anisoStateEnergy L₁ L₂ h ε 3 M' xM *
              anisoStateEnergy L₁ L₂ h ε 0 N p := by
            rw [anisoStateEnergy_eq_tsum L₁ L₂ h ε 3 M' xM, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hg4_bd : (∑ k : ModeBoxSub N,
        -(2 * ∑ i : Fin 3, epsCompWeight ε i * (g₄ i k.1 * starRingEnd ℂ (p i k)).re)) ≤
      κN * (3 * S * (ε ^ 2)⁻¹ * B * anisoStateEnergy L₁ L₂ h ε 3 M' xM) +
        anisoStateEnergy L₁ L₂ h ε 0 N p := by
    have hy := aniso_l2_inner_young zero_lt_one ε N (fun i ↦ (hcb4 i).1) p
    rw [hE0_eq, one_mul, inv_one, one_mul] at hy
    have hsum4 : (∑ i : Fin 3, epsCompWeight ε i * ∑' k, ‖g₄ i k‖ ^ 2) ≤
        κN * (3 * S * (ε ^ 2)⁻¹ * B * anisoStateEnergy L₁ L₂ h ε 3 M' xM) := by
      calc _ ≤ ∑ i : Fin 3, epsCompWeight ε i *
              (3 * S * ((ε ^ 2)⁻¹ * (κN * B)) *
                ∑' k, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hcb4 i).2 (epsCompWeight_nonneg ε i)
        _ = κN * (3 * S * (ε ^ 2)⁻¹ * B * anisoStateEnergy L₁ L₂ h ε 3 M' xM) := by
            rw [anisoStateEnergy_eq_tsum L₁ L₂ h ε 3 M' xM, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hsum_eq]
  linarith

private lemma anisoCauchy_Ep_eq_int {L₁ L₂ h ε δ : ℝ} {N : ℕ}
    {p df : ℝ → AnisoState N} (hcont_p : Continuous p) (hcont_df : Continuous df)
    (hp0 : ∀ i k, p 0 i k = 0)
    (hp_int : ∀ i k, ∀ r ∈ Icc 0 δ, p r i k = ∫ s in Ioo 0 r, df s i k)
    {t : ℝ} (ht : t ∈ Icc 0 δ) :
    anisoStateEnergy L₁ L₂ h ε 0 N (p t) =
      ∫ s in Ioo 0 t,
        ∑ k : ModeBoxSub N, 2 * ∑ i : Fin 3, epsCompWeight ε i *
          (df s i k * starRingEnd ℂ (p s i k)).re := by
  have hmode : ∀ (i : Fin 3) (k : ModeBoxSub N),
      ‖p t i k‖ ^ 2 =
        2 * ∫ s in Ioo 0 t, (df s i k * starRingEnd ℂ (p s i k)).re := fun i k ↦ by
    have hint : IntegrableOn (fun s ↦ df s i k) (Icc 0 t) volume :=
      ((continuous_apply_apply i k).comp hcont_df).continuousOn.integrableOn_Icc
    have hid := norm_sq_sub_eq_two_integral_complex (a := fun s ↦ p s i k) hint
      (fun s hs ↦ by
        rw [hp0 i k, zero_add]; exact hp_int i k s ⟨hs.1, hs.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
    rw [hp0 i k, norm_zero, zero_pow two_ne_zero, sub_zero] at hid
    exact hid
  have hint_ik : ∀ (i : Fin 3) (k : ModeBoxSub N),
      IntegrableOn (fun s ↦ 2 * (epsCompWeight ε i *
        (df s i k * starRingEnd ℂ (p s i k)).re)) (Ioo 0 t) volume := fun i k ↦
    (continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp <|
      ((continuous_apply_apply i k).comp hcont_df).mul
      (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hcont_p))))
      ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : anisoStateEnergy L₁ L₂ h ε 0 N (p t) =
      ∑ i : Fin 3, ∑ k : ModeBoxSub N, ∫ s in Ioo 0 t,
        2 * (epsCompWeight ε i * (df s i k * starRingEnd ℂ (p s i k)).re) := by
    rw [anisoStateEnergy_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [modeWeight_def, pow_zero, one_mul, hmode i k, integral_const_mul,
      integral_const_mul]
    ring
  rw [h1]
  have h2 : (∑ i : Fin 3, ∑ k : ModeBoxSub N, ∫ s in Ioo 0 t,
        2 * (epsCompWeight ε i * (df s i k * starRingEnd ℂ (p s i k)).re)) =
      ∫ s in Ioo 0 t, ∑ i : Fin 3, ∑ k : ModeBoxSub N,
        2 * (epsCompWeight ε i * (df s i k * starRingEnd ℂ (p s i k)).re) := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ
      fun k _ ↦ hint_ik i k)]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum Finset.univ fun k _ ↦ hint_ik i k).symm
  rw [h2]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]

private lemma anisoCauchy_gronwall_core {ν₁ ν₂ ν₃ γ L₁ L₂ h ε R B δ I3 : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hB : 0 < B) (hδ : 0 < δ) (hI3 : 0 ≤ I3) {N M' : ℕ} (hNM' : N ≤ M')
    {solN : ℝ → AnisoState N} {solM : ℝ → AnisoState M'}
    (hcontN : Continuous solN) (hcontM : Continuous solM)
    (hcontFN : Continuous (fun s ↦ anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N (solN s)))
    (hcontFM : Continuous (fun s ↦ anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R M' (solM s)))
    (h0_eq : ∀ (i : Fin 3) (k : ModeBoxSub N),
      solM 0 i ⟨k.1, modeBox_mono hNM' k.2⟩ = solN 0 i k)
    (hN_int : ∀ (i : Fin 3) (k : ModeBoxSub N) {r : ℝ}, 0 ≤ r →
      solN r i k = solN 0 i k +
        ∫ s in Ioo 0 r, anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N (solN s) i k)
    (hM_int : ∀ (i : Fin 3) (k : ModeBoxSub M') {r : ℝ}, 0 ≤ r →
      solM r i k = solM 0 i k +
        ∫ s in Ioo 0 r, anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R M' (solM s) i k)
    (hEN_le : ∀ t ∈ Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 2 N (solN t) ≤ B)
    (hEM_le : ∀ t ∈ Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 2 M' (solM t) ≤ B)
    (hclN : ∀ t ∈ Icc 0 δ, ballRetract R (solN t) = solN t)
    (hclM : ∀ t ∈ Icc 0 δ, ballRetract R (solM t) = solM t)
    (hE3M_int : ∫ s in Icc 0 δ, anisoStateEnergy L₁ L₂ h ε 3 M' (solM s) ≤ I3)
    (hN_div : ∀ s (k : Mode3),
      (modeFreq L₁ L₂ h k 0 : ℂ) * anisoEmbed N (solN s) 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * anisoEmbed N (solN s) 1 k +
        (modeFreq L₁ L₂ h k 2 : ℂ) * anisoEmbed N (solN s) 2 k = 0)
    (hM_div : ∀ s (k : Mode3),
      (modeFreq L₁ L₂ h k 0 : ℂ) * anisoEmbed M' (solM s) 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * anisoEmbed M' (solM s) 1 k +
        (modeFreq L₁ L₂ h k 2 : ℂ) * anisoEmbed M' (solM s) 2 k = 0) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let S : ℝ := sobolevConst L₁ L₂ h
    let K : ℝ := 3 * S * ((ε ^ 2)⁻¹ * B)
    let α : ℝ := 2 * νmin / (K + 1)
    let A_tot : ℝ := δ * (α⁻¹ + 3) + 3 * S * (ε ^ 2)⁻¹ * I3
    let B_tot : ℝ := (δ * (K * B) + 3 * S * (ε ^ 2)⁻¹ * B * I3) / poincareFreqSq L₁ L₂ h
    let C_tot : ℝ := B_tot * Real.exp A_tot + B / poincareFreqSq L₁ L₂ h
    ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3,
        ‖anisoEmbed M' (solM t) i k - anisoEmbed N (solN t) i k‖ ^ 2) ≤
        C_tot / ((N : ℝ) + 1) ^ 2 := by
  intro νmin S K α A_tot B_tot C_tot
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hK_nn : 0 ≤ K := by positivity
  have hα_pos : 0 < α := by positivity
  let fN := anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R N
  let fM := anisoGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h ε R M'
  let p : ℝ → AnisoState N :=
    fun s i k ↦ solM s i ⟨k.1, modeBox_mono hNM' k.2⟩ - solN s i k
  let df : ℝ → AnisoState N :=
    fun s i k ↦ fM (solM s) i ⟨k.1, modeBox_mono hNM' k.2⟩ - fN (solN s) i k
  let Ep : ℝ → ℝ := fun s ↦ anisoStateEnergy L₁ L₂ h ε 0 N (p s)
  let E3M : ℝ → ℝ := fun s ↦ anisoStateEnergy L₁ L₂ h ε 3 M' (solM s)
  let κN : ℝ := (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹
  have hκN_nn : 0 ≤ κN := by positivity
  let aG : ℝ → ℝ := fun s ↦ α⁻¹ + 3 + 3 * S * (ε ^ 2)⁻¹ * E3M s
  let bG : ℝ → ℝ := fun s ↦ κN * (K * B + 3 * S * (ε ^ 2)⁻¹ * B * E3M s)
  have hcont_p : Continuous p := continuous_pi fun i ↦ continuous_pi fun k ↦ by
    let kM : ModeBoxSub M' := ⟨k.1, modeBox_mono hNM' k.2⟩
    exact ((continuous_apply_apply i kM).comp hcontM).sub ((continuous_apply_apply i k).comp hcontN)
  have hcont_df : Continuous df := continuous_pi fun i ↦ continuous_pi fun k ↦ by
    let kM : ModeBoxSub M' := ⟨k.1, modeBox_mono hNM' k.2⟩
    exact ((continuous_apply_apply i kM).comp hcontFM).sub
      ((continuous_apply_apply i k).comp hcontFN)
  have hEp_cont : Continuous Ep :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hcont_p).norm.pow 2))
  have hE3M_cont : Continuous E3M :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (((continuous_apply_apply i k).comp hcontM).norm.pow 2))
  have haG_cont : Continuous aG := continuous_const.add (continuous_const.mul hE3M_cont)
  have hbG_cont : Continuous bG :=
    continuous_const.mul (continuous_const.add (continuous_const.mul hE3M_cont))
  have hp0 : ∀ i k, p 0 i k = 0 := fun i k ↦ sub_eq_zero.mpr (h0_eq i k)
  have hp_int : ∀ i k, ∀ r ∈ Icc 0 δ, p r i k = ∫ s in Ioo 0 r, df s i k := fun i k r hr ↦ by
    let kM : ModeBoxSub M' := ⟨k.1, modeBox_mono hNM' k.2⟩
    have h1 := hM_int i kM hr.1
    have h2 := hN_int i k hr.1
    have hi1 : IntegrableOn (fun s ↦ fM (solM s) i kM) (Ioo 0 r) volume :=
      (((continuous_apply_apply i kM).comp hcontFM).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun s ↦ fN (solN s) i k) (Ioo 0 r) volume :=
      (((continuous_apply_apply i k).comp hcontFN).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    change solM r i kM - solN r i k = ∫ s in Ioo 0 r, (fM (solM s) i kM - fN (solN s) i k)
    rw [h1, h2, h0_eq i k, integral_sub hi1 hi2]
    ring
  have hpt_bd : ∀ s ∈ Icc 0 δ,
      (∑ k : ModeBoxSub N, 2 * ∑ i : Fin 3, epsCompWeight ε i *
        (df s i k * starRingEnd ℂ (p s i k)).re) ≤ bG s + aG s * Ep s := fun s hs ↦
    anisoCauchy_pointwise_step (γ := γ) (R := R) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hB hNM'
      (hEN_le s hs) (hEM_le s hs) (hclN s hs) (hclM s hs) (hN_div s) (hM_div s)
  obtain ⟨Mep, hMep⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hEp_cont.continuousOn (s := Icc 0 δ))
  have hEp_bdd : ∀ t ∈ Icc 0 δ, Ep t ≤ Mep := fun t ht ↦ by
    have h1 := hMep t ht
    rw [Real.norm_of_nonneg (anisoStateEnergy_nonneg L₁ L₂ h ε 0 N (p t))] at h1
    exact h1
  have hEp_int_ineq : ∀ t ∈ Icc 0 δ, Ep t + (∫ _ in Ioo 0 t, (0 : ℝ)) ≤
      Ep 0 + (∫ s in Ioo 0 t, bG s) + ∫ s in Ioo 0 t, aG s * Ep s := by
    intro t ht
    rw [integral_zero, add_zero]
    have hEp0 : Ep 0 = 0 := by simp [Ep, hp0]
    rw [hEp0, zero_add, show Ep t = _ from anisoCauchy_Ep_eq_int hcont_p hcont_df hp0 hp_int ht]
    have hcont_L : Continuous (fun s ↦ ∑ k : ModeBoxSub N, 2 * ∑ i : Fin 3,
        epsCompWeight ε i * (df s i k * starRingEnd ℂ (p s i k)).re) :=
      continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (Complex.continuous_re.comp <|
          ((continuous_apply_apply i k).comp hcont_df).mul
            (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hcont_p))))
    have hint_L : IntegrableOn (fun s ↦ ∑ k : ModeBoxSub N, 2 * ∑ i : Fin 3,
        epsCompWeight ε i * (df s i k * starRingEnd ℂ (p s i k)).re) (Ioo 0 t) volume :=
      (hcont_L.continuousOn.integrableOn_Icc (a := 0) (b := t) (μ := volume)).mono_set
        Ioo_subset_Icc_self
    have hint_b : IntegrableOn bG (Ioo 0 t) volume :=
      (hbG_cont.continuousOn.integrableOn_Icc (a := 0) (b := t) (μ := volume)).mono_set
        Ioo_subset_Icc_self
    have hint_aE : IntegrableOn (fun s ↦ aG s * Ep s) (Ioo 0 t) volume :=
      ((haG_cont.mul hEp_cont).continuousOn.integrableOn_Icc
        (a := 0) (b := t) (μ := volume)).mono_set Ioo_subset_Icc_self
    rw [← integral_add hint_b hint_aE]
    exact setIntegral_mono_on hint_L (hint_b.add hint_aE) measurableSet_Ioo
      fun s hs ↦ hpt_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hgron := gronwall_integral_with_dissipation hEp_bdd (fun _ _ ↦ le_rfl)
    (fun s _ ↦ by
      have := anisoStateEnergy_nonneg L₁ L₂ h ε 3 M' (solM s); dsimp only [aG, E3M]; positivity)
    (fun s _ ↦ by
      have := anisoStateEnergy_nonneg L₁ L₂ h ε 3 M' (solM s); dsimp only [bG, E3M]; positivity)
    haG_cont.continuousOn.integrableOn_Icc
    hbG_cont.continuousOn.integrableOn_Icc
    (haG_cont.mul hEp_cont).continuousOn.integrableOn_Icc
    hEp_int_ineq
  intro t ht
  have hE3M_t : (∫ s in Ioo 0 t, E3M s) ≤ I3 := by
    have hsub := setIntegral_mono_set
      (hE3M_cont.continuousOn.integrableOn_Icc (a := 0) (b := δ) (μ := volume))
      (ae_of_all _ fun s ↦ anisoStateEnergy_nonneg L₁ L₂ h ε 3 M' (solM s))
      (Eventually.of_forall (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    exact hsub.trans hE3M_int
  have hint_const : ∀ c : ℝ, (∫ _ in Ioo 0 t, c) = t * c := fun c ↦ by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht.1, smul_eq_mul]
  have hint_E3 : IntegrableOn E3M (Ioo 0 t) volume :=
    (hE3M_cont.continuousOn.integrableOn_Icc (a := 0) (b := t) (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hint_a_le : (∫ s in Ioo 0 t, aG s) ≤ A_tot := by
    have heq : (∫ s in Ioo 0 t, aG s) =
        t * (α⁻¹ + 3) + 3 * S * (ε ^ 2)⁻¹ * ∫ s in Ioo 0 t, E3M s := by
      rw [show aG = fun s ↦ (α⁻¹ + 3) + 3 * S * (ε ^ 2)⁻¹ * E3M s from rfl,
        integral_add (integrableOn_const (hs := by simp [Real.volume_Ioo]))
          (hint_E3.const_mul _),
        hint_const, integral_const_mul]
    rw [heq]
    have h1 : t * (α⁻¹ + 3) ≤ δ * (α⁻¹ + 3) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have h2 : 3 * S * (ε ^ 2)⁻¹ * ∫ s in Ioo 0 t, E3M s ≤ 3 * S * (ε ^ 2)⁻¹ * I3 :=
      mul_le_mul_of_nonneg_left hE3M_t (by positivity)
    linarith
  have hint_b_le : (∫ s in Ioo 0 t, bG s) ≤ B_tot / ((N : ℝ) + 1) ^ 2 := by
    have heq : (∫ s in Ioo 0 t, bG s) =
        κN * (t * (K * B) + 3 * S * (ε ^ 2)⁻¹ * B * ∫ s in Ioo 0 t, E3M s) := by
      rw [show bG = fun s ↦ κN * (K * B + 3 * S * (ε ^ 2)⁻¹ * B * E3M s) from rfl,
        integral_const_mul, integral_add (integrableOn_const (hs := by simp [Real.volume_Ioo]))
          (hint_E3.const_mul _),
        hint_const, integral_const_mul]
    rw [heq]
    have h1 : t * (K * B) ≤ δ * (K * B) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have h2 : 3 * S * (ε ^ 2)⁻¹ * B * ∫ s in Ioo 0 t, E3M s ≤ 3 * S * (ε ^ 2)⁻¹ * B * I3 :=
      mul_le_mul_of_nonneg_left hE3M_t (by positivity)
    have h3 : κN * (t * (K * B) + 3 * S * (ε ^ 2)⁻¹ * B * ∫ s in Ioo 0 t, E3M s) ≤
        κN * (δ * (K * B) + 3 * S * (ε ^ 2)⁻¹ * B * I3) :=
      mul_le_mul_of_nonneg_left (by linarith) hκN_nn
    refine h3.trans_eq ?_
    dsimp only [κN, B_tot]
    field_simp [hP_pos.ne']
  have hEp_le : Ep t ≤ B_tot * Real.exp A_tot / ((N : ℝ) + 1) ^ 2 := by
    have hgt := hgron t ht
    have hEp0 : Ep 0 = 0 := by simp [Ep, hp0]
    rw [integral_zero, add_zero, hEp0, zero_add] at hgt
    have hle := hgt.trans (mul_le_mul hint_b_le (Real.exp_le_exp.mpr hint_a_le)
      (Real.exp_pos _).le (by positivity))
    linarith [show B_tot / ((N : ℝ) + 1) ^ 2 * Real.exp A_tot =
      B_tot * Real.exp A_tot / ((N : ℝ) + 1) ^ 2 by ring]
  let q : Fin 3 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else anisoEmbed M' (solM t) i k
  have hdiff_split : (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3,
        ‖anisoEmbed M' (solM t) i k - anisoEmbed N (solN t) i k‖ ^ 2) =
      Ep t + ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖q i k‖ ^ 2 := by
    dsimp only [Ep]
    rw [anisoStateEnergy_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add]
    congr 1
    have hsp_s : Summable fun k : Mode3 ↦
        if hk : k ∈ modeBox N then ‖p t i ⟨k, hk⟩‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk]
    have hsq_s : Summable fun k : Mode3 ↦ ‖q i k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, hk]
    have heq_f : (fun k : Mode3 ↦ ‖anisoEmbed M' (solM t) i k - anisoEmbed N (solN t) i k‖ ^ 2) =
        fun k ↦ (if hk : k ∈ modeBox N then ‖p t i ⟨k, hk⟩‖ ^ 2 else 0) + ‖q i k‖ ^ 2 := by
      ext k
      by_cases hk : k ∈ modeBox N
      · simp only [hk, ↓reduceDIte, ↓reduceIte, q, p, anisoEmbed_apply_of_mem _ _ hk,
          anisoEmbed_apply_of_mem _ _ (modeBox_mono hNM' hk), norm_zero, zero_pow two_ne_zero,
          add_zero]
      · simp only [hk, ↓reduceDIte, ↓reduceIte, q, anisoEmbed_apply_of_not_mem _ _ hk, sub_zero,
          zero_add]
    rw [heq_f, hsp_s.tsum_add hsq_s]
    congr 1
    rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hk],
      ← Finset.sum_coe_sort (modeBox N)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [modeWeight_def]
  rw [hdiff_split]
  have hq0 := (anisoCauchy_tail_bounds hL₁ hL₂ hh hε0 hε1 (N := N) (hEM_le t ht)).1
  have hκB : κN * B = (B / poincareFreqSq L₁ L₂ h) / ((N : ℝ) + 1) ^ 2 := by
    dsimp only [κN]
    field_simp [hP_pos.ne']
  dsimp only [C_tot]
  linarith [add_div (B_tot * Real.exp A_tot) (B / poincareFreqSq L₁ L₂ h) (((N : ℝ) + 1) ^ 2)]

/-- Constructive uniform-in-time $O(1/(N+1)^2)$ $\varepsilon$-weighted $L^2$ Cauchy bound between
Galerkin approximations `N ≤ M'` of the 3D $\varepsilon$-anisotropic Navier–Stokes equations on
`[0, anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M]`. -/
theorem anisoGalerkinSol_l2_cauchy {ν₁ ν₂ ν₃ γ L₁ L₂ h ε M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    {a₀ : Fin 3 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even0 : ∀ k, a₀ 0 (modeVertReflect k) = a₀ 0 k)
    (h0_even1 : ∀ k, a₀ 1 (modeVertReflect k) = a₀ 1 k)
    (h0_odd2 : ∀ k, a₀ 2 (modeVertReflect k) = -a₀ 2 k)
    (h0_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a₀ 2 k = 0)
    (h0_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2)
    (h0_le : (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2) ≤ M) :
    let δ := anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M
    let R := ε⁻¹ * Real.sqrt (2 * M + 1)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M' : ℕ}, N ≤ M' → ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3,
        ‖anisoEmbed M' (anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
            (R := R) hL₁ hL₂ hh hε0 hε1 (by positivity) M' a₀ t) i k -
          anisoEmbed N (anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
            (R := R) hL₁ hL₂ hh hε0 hε1 (by positivity) N a₀ t) i k‖ ^ 2) ≤
        C / ((N : ℝ) + 1) ^ 2 := by
  intro δ R
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hδ_pos : 0 < δ := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hM
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  let S : ℝ := sobolevConst L₁ L₂ h
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  let B : ℝ := 2 * M + 1
  have hB_pos : 0 < B := by positivity
  let K : ℝ := 3 * S * ((ε ^ 2)⁻¹ * B)
  have hK_nn : 0 ≤ K := by positivity
  let α : ℝ := 2 * νmin / (K + 1)
  have hα_pos : 0 < α := by positivity
  let I3 : ℝ := (δ + νmin⁻¹) * B
  have hI3_nn : 0 ≤ I3 := by positivity
  let A_tot : ℝ := δ * (α⁻¹ + 3) + 3 * S * (ε ^ 2)⁻¹ * I3
  let B_tot : ℝ := (δ * (K * B) + 3 * S * (ε ^ 2)⁻¹ * B * I3) / poincareFreqSq L₁ L₂ h
  let C_tot : ℝ := B_tot * Real.exp A_tot + B / poincareFreqSq L₁ L₂ h
  have hR_nn : 0 ≤ R := by positivity
  refine ⟨C_tot, by positivity, ?_⟩
  intro N M' hNM'
  have hcontN := continuous_anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N a₀
  have hcontM := continuous_anisoGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn M' a₀
  have hlipN := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N).choose_spec
  have hlipM := (exists_lipschitz_anisoGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn M').choose_spec
  obtain ⟨hEN_le, hclN, _⟩ := anisoGalerkinSol_uniform_bounds (γ := γ)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM h0_herm h0_even0 h0_even1 h0_odd2 h0_div h0_h2 h0_le N
  obtain ⟨hEM_le, hclM, hE3M_int⟩ := anisoGalerkinSol_uniform_bounds (γ := γ)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM h0_herm h0_even0 h0_even1 h0_odd2 h0_div h0_h2 h0_le M'
  exact anisoCauchy_gronwall_core (γ := γ) (R := R) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
    hB_pos hδ_pos hI3_nn hNM' hcontN hcontM (hlipN.continuous.comp hcontN)
    (hlipM.continuous.comp hcontM)
    (fun i k ↦ by
      rw [anisoGalerkinSol_zero, anisoGalerkinSol_zero, anisoTrunc_apply, anisoTrunc_apply])
    (fun i k {r} hr ↦ by
      rw [anisoGalerkinSol_zero, anisoTrunc_apply]
      exact anisoGalerkinSol_eq_add_integral hL₁ hL₂ hh hε0 hε1 hR_nn N a₀ i k hr)
    (fun i k {r} hr ↦ by
      rw [anisoGalerkinSol_zero, anisoTrunc_apply]
      exact anisoGalerkinSol_eq_add_integral hL₁ hL₂ hh hε0 hε1 hR_nn M' a₀ i k hr)
    hEN_le hEM_le hclN hclM hE3M_int
    (fun s ↦ (anisoGalerkinSol_symmetries (γ := γ) (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn N
      h0_herm h0_even0 h0_even1 h0_odd2 h0_div s).2.2.2.2)
    (fun s ↦ (anisoGalerkinSol_symmetries (γ := γ) (R := R) hL₁ hL₂ hh hε0 hε1 hR_nn M'
      h0_herm h0_even0 h0_even1 h0_odd2 h0_div s).2.2.2.2)

end AnisoCauchyEstimate

end TauCeti.PDE

end

end
