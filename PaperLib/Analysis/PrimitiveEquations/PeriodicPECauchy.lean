module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPEModal

/-!
# Constructive `O(1/(N+1)²)` `L²` Cauchy Estimate for Periodic PE Galerkin Trajectories

This module proves the uniform-in-time `O(1/(N+1)²)` `L²` Cauchy bound between Galerkin
approximations `peGalerkinSol` of the 3D viscous periodic primitive equations on
`[0, peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M]`.

## Main declarations

* `TauCeti.PDE.peGalerkinSol_l2_cauchy`: uniform-in-time $O(1/(N+1)^2)$ $L^2$ Cauchy bound
  between Galerkin truncations `N ≤ M'`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section PECauchyEstimate

private lemma neg_two_re_mul_conj_le_young {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    -(2 * (z * starRingEnd ℂ w).re) ≤ α * ‖z‖ ^ 2 + α⁻¹ * ‖w‖ ^ 2 := by
  have h1 : -(z * starRingEnd ℂ w).re ≤ ‖z‖ * ‖w‖ := by
    have hre : |(z * starRingEnd ℂ w).re| ≤ ‖z * starRingEnd ℂ w‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_conj] at hre
    linarith [neg_abs_le (z * starRingEnd ℂ w).re]
  have hsq : 0 ≤ (α * ‖z‖ - ‖w‖) ^ 2 := sq_nonneg _
  have hmul : 2 * α * (‖z‖ * ‖w‖) ≤ α ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 := by nlinarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα.le)
  have hL : α⁻¹ * (2 * α * (‖z‖ * ‖w‖)) = 2 * (‖z‖ * ‖w‖) := by field_simp [hα.ne']
  have hR : α⁻¹ * (α ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2) = α * ‖z‖ ^ 2 + α⁻¹ * ‖w‖ ^ 2 := by
    field_simp [hα.ne']
  linarith

private lemma pe_l2_inner_young {α : ℝ} (hα : 0 < α) (N : ℕ)
    {g : Fin 2 → Mode3 → ℂ} (hg : ∀ i, Summable fun k ↦ ‖g i k‖ ^ 2) (p : PEState N) :
    ∑ k : ModeBoxSub N, -(2 * ∑ i : Fin 2, (g i k.1 * starRingEnd ℂ (p i k)).re) ≤
      α * (∑ i : Fin 2, ∑' k : Mode3, ‖g i k‖ ^ 2) +
        α⁻¹ * (∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) := by
  have hpt : ∀ k : ModeBoxSub N,
      -(2 * ∑ i : Fin 2, (g i k.1 * starRingEnd ℂ (p i k)).re) ≤
        ∑ i : Fin 2, (α * ‖g i k.1‖ ^ 2 + α⁻¹ * ‖p i k‖ ^ 2) := fun k ↦ by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ neg_two_re_mul_conj_le_young hα (g i k.1) (p i k)
  calc ∑ k : ModeBoxSub N, -(2 * ∑ i : Fin 2, (g i k.1 * starRingEnd ℂ (p i k)).re)
      ≤ ∑ k : ModeBoxSub N, ∑ i : Fin 2, (α * ‖g i k.1‖ ^ 2 + α⁻¹ * ‖p i k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
    _ = ∑ i : Fin 2, ∑ k : ModeBoxSub N, (α * ‖g i k.1‖ ^ 2 + α⁻¹ * ‖p i k‖ ^ 2) :=
        Finset.sum_comm
    _ = α * (∑ i : Fin 2, ∑ k ∈ modeBox N, ‖g i k‖ ^ 2) +
          α⁻¹ * (∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine congrArg (· + _) (congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
        exact Finset.sum_coe_sort (modeBox N) (fun k ↦ ‖g i k‖ ^ 2)
    _ ≤ α * (∑ i : Fin 2, ∑' k : Mode3, ‖g i k‖ ^ 2) +
          α⁻¹ * (∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) := by
        gcongr with i _
        exact (hg i).sum_le_tsum (modeBox N) fun _ _ ↦ sq_nonneg _

/-- Elementary Cauchy–Schwarz bound `‖z - w‖² ≤ 2 ‖z‖² + 2 ‖w‖²`. -/
theorem norm_sub_sq_le_two_add (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have := norm_sub_le z w
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg (z - w)]

private lemma peCauchy_tail_bounds {L₁ L₂ h B : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N M' : ℕ} {xM : PEState M'}
    (hE3M : peStateEnergy L₁ L₂ h 3 M' xM ≤ B) :
    let uM : Fin 2 → Mode3 → ℂ := peEmbed M' xM
    let q : Fin 2 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else uM i k
    let κN : ℝ := (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹
    (∑ i : Fin 2, ∑' k : Mode3, ‖q i k‖ ^ 2) ≤ κN * B ∧
      (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2) ≤ κN * B ∧
      (∑' k : Mode3, ‖baroclinicCoeff L₁ L₂ h q k‖ ^ 2) ≤ h ^ 2 * κN * B := by
  intro uM q κN
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hκN_nn : 0 ≤ κN := by positivity
  have huM_summ : ∀ i : Fin 2,
      Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2 := fun i ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [uM, hk]
  have hq_summ0 : ∀ i : Fin 2, Summable fun k : Mode3 ↦ ‖q i k‖ ^ 2 := fun i ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk]
  have hq_summ1 : ∀ i : Fin 2,
      Summable fun k : Mode3 ↦ modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2 := fun i ↦
    summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk]
  have hq_pt0 : ∀ (i : Fin 2) (k : Mode3),
      ‖q i k‖ ^ 2 ≤ κN * (modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) := fun i k ↦ by
    by_cases hk : k ∈ modeBox N
    · simp only [q, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hκN_nn (mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
    · simp only [q, hk, ↓reduceIte]
      have hf := poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hk
      have hmw : modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 3 k :=
        (show modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 3) k)
      have h1 : 1 ≤ κN * modeWeight L₁ L₂ h 3 k := by
        dsimp only [κN]
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact hf.trans hmw
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖uM i k‖)]
  have hq_pt1 : ∀ (i : Fin 2) (k : Mode3),
      modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2 ≤
        κN * (modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) := fun i k ↦ by
    by_cases hk : k ∈ modeBox N
    · simp only [q, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg hκN_nn (mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
    · simp only [q, hk, ↓reduceIte]
      have hf := poincareFreqSq_mul_succ_sq_le_modeFreqSq hL₁ hL₂ hh hk
      have hf_nn : 0 ≤ modeFreqSq L₁ L₂ h k := modeFreqSq_nonneg k
      have hsq : poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2 * modeFreqSq L₁ L₂ h k ≤
          modeWeight L₁ L₂ h 3 k := by
        have h2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
          rw [modeWeight_def]; nlinarith
        have h23 : modeWeight L₁ L₂ h 2 k ≤ modeWeight L₁ L₂ h 3 k :=
          modeWeight_mono_order (by decide : 2 ≤ 3) k
        nlinarith [mul_le_mul_of_nonneg_right hf hf_nn]
      have h1 : modeFreqSq L₁ L₂ h k ≤ κN * modeWeight L₁ L₂ h 3 k := by
        dsimp only [κN]
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖uM i k‖)]
  have hE3 :
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) ≤ B := by
    rw [← peStateEnergy_eq_tsum L₁ L₂ h 3 M' xM]; exact hE3M
  have hb0 : (∑ i : Fin 2, ∑' k : Mode3, ‖q i k‖ ^ 2) ≤ κN * B := by
    calc _ ≤ ∑ i : Fin 2, ∑' k : Mode3,
            κN * (modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            (hq_summ0 i).tsum_le_tsum (hq_pt0 i) ((huM_summ i).mul_left κN)
      _ = κN * ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2 := by
          simp_rw [tsum_mul_left, Finset.mul_sum]
      _ ≤ κN * B := mul_le_mul_of_nonneg_left hE3 hκN_nn
  have hb1 : (∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2) ≤ κN * B := by
    calc _ ≤ ∑ i : Fin 2, ∑' k : Mode3,
            κN * (modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            (hq_summ1 i).tsum_le_tsum (hq_pt1 i) ((huM_summ i).mul_left κN)
      _ = κN * ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2 := by
          simp_rw [tsum_mul_left, Finset.mul_sum]
      _ ≤ κN * B := mul_le_mul_of_nonneg_left hE3 hκN_nn
  have hbw : (∑' k : Mode3, ‖baroclinicCoeff L₁ L₂ h q k‖ ^ 2) ≤ h ^ 2 * κN * B := by
    have h1 := (baroclinic_l2_le_freq hh hq_summ1).2
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hb1 (sq_nonneg h))
    linarith
  exact ⟨hb0, hb1, hbw⟩

private lemma peCauchy_convect_split {L₁ L₂ h : ℝ} {N M' : ℕ} (hNM' : N ≤ M')
    (xN : PEState N) (xM : PEState M') (j : Fin 2) (k : Mode3) :
    let uN : Fin 2 → Mode3 → ℂ := peEmbed N xN
    let uM : Fin 2 → Mode3 → ℂ := peEmbed M' xM
    let p : PEState N := fun i m ↦ xM i ⟨m.1, modeBox_mono hNM' m.2⟩ - xN i m
    let q : Fin 2 → Mode3 → ℂ := fun i m ↦ if m ∈ modeBox N then 0 else uM i m
    convect3DCoeff L₁ L₂ h uM (baroclinicCoeff L₁ L₂ h uM) (uM j) k -
        convect3DCoeff L₁ L₂ h uN (baroclinicCoeff L₁ L₂ h uN) (uN j) k =
      convect3DCoeff L₁ L₂ h uN (baroclinicCoeff L₁ L₂ h uN) (peEmbed N p j) k +
        convect3DCoeff L₁ L₂ h uN (baroclinicCoeff L₁ L₂ h uN) (q j) k +
        convect3DCoeff L₁ L₂ h (peEmbed N p) (baroclinicCoeff L₁ L₂ h (peEmbed N p)) (uM j) k +
        convect3DCoeff L₁ L₂ h q (baroclinicCoeff L₁ L₂ h q) (uM j) k := by
  intro uN uM p q
  let wN := baroclinicCoeff L₁ L₂ h uN
  let wM := baroclinicCoeff L₁ L₂ h uM
  let wp := baroclinicCoeff L₁ L₂ h (peEmbed N p)
  let wq := baroclinicCoeff L₁ L₂ h q
  have hsplit_u : ∀ i m, uM i m = uN i m + (peEmbed N p i m + q i m) := fun i m ↦ by
    by_cases hm : m ∈ modeBox N
    · simp only [uM, uN, p, q, hm, ↓reduceIte, peEmbed_apply_of_mem _ _ hm,
        peEmbed_apply_of_mem _ _ (modeBox_mono hNM' hm)]
      ring
    · simp only [uM, uN, q, hm, ↓reduceIte, peEmbed_apply_of_not_mem _ _ hm, zero_add]
  have hfin_l2 : ∀ (v : Mode3 → ℂ), (∀ m, m ∉ modeBox M' → v m = 0) →
      Summable fun m ↦ ‖v m‖ ^ 2 := fun v hv ↦
    summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by simp [hv m hm]
  have hfin_h1 : ∀ (v : Mode3 → ℂ), (∀ m, m ∉ modeBox M' → v m = 0) →
      Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖v m‖ ^ 2 := fun v hv ↦
    summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by simp [hv m hm]
  have hsuN : ∀ i m, m ∉ modeBox M' → uN i m = 0 := fun i m hm ↦
    peEmbed_apply_of_not_mem _ _ fun hmem ↦ hm (modeBox_mono hNM' hmem)
  have hsp : ∀ i m, m ∉ modeBox M' → peEmbed N p i m = 0 := fun i m hm ↦
    peEmbed_apply_of_not_mem _ _ fun hmem ↦ hm (modeBox_mono hNM' hmem)
  have hsq : ∀ i m, m ∉ modeBox M' → q i m = 0 := fun i m hm ↦ by simp [q, uM, hm]
  have hsuM : ∀ i m, m ∉ modeBox M' → uM i m = 0 := fun i m hm ↦
    peEmbed_apply_of_not_mem _ _ hm
  have hswN : ∀ m, m ∉ modeBox M' → wN m = 0 := fun m hm ↦ by
    simp [wN, baroclinicCoeff_def, hsuN 0 m hm, hsuN 1 m hm]
  have hswp : ∀ m, m ∉ modeBox M' → wp m = 0 := fun m hm ↦ by
    simp [wp, baroclinicCoeff_def, hsp 0 m hm, hsp 1 m hm]
  have hswq : ∀ m, m ∉ modeBox M' → wq m = 0 := fun m hm ↦ by
    simp [wq, baroclinicCoeff_def, hsq 0 m hm, hsq 1 m hm]
  have huM_eq : uM = uN + (peEmbed N p + q) := by
    ext i m; simp only [Pi.add_apply]; exact hsplit_u i m
  have hwM_eq : wM = wN + (wp + wq) := by
    ext m; simp only [Pi.add_apply, wM, wN, wp, wq, huM_eq, baroclinicCoeff_add]
  have huMj_eq : uM j = uN j + (peEmbed N p j + q j) := by
    ext m; simp only [Pi.add_apply]; exact hsplit_u j m
  have hspq : ∀ i m, m ∉ modeBox M' → (peEmbed N p + q) i m = 0 := fun i m hm ↦ by
    simp [hsp i m hm, hsq i m hm]
  have hswpq : ∀ m, m ∉ modeBox M' → (wp + wq) m = 0 := fun m hm ↦ by
    simp [hswp m hm, hswq m hm]
  have h1 : convect3DCoeff L₁ L₂ h uM wM (uM j) k =
      convect3DCoeff L₁ L₂ h uN wN (uM j) k +
        convect3DCoeff L₁ L₂ h (peEmbed N p + q) (wp + wq) (uM j) k := by
    have hadd := convect3DCoeff_add_vel (L₁ := L₁) (L₂ := L₂) (h := h)
      (uh₁ := uN) (uh₂ := peEmbed N p + q) (u3₁ := wN) (u3₂ := wp + wq) (g := uM j)
      (fun i ↦ hfin_l2 _ (hsuN i)) (fun i ↦ hfin_l2 _ (hspq i))
      (hfin_l2 _ hswN) (hfin_l2 _ hswpq) (hfin_h1 _ (hsuM j)) k
    rwa [← huM_eq, ← hwM_eq] at hadd
  have h2 : convect3DCoeff L₁ L₂ h (peEmbed N p + q) (wp + wq) (uM j) k =
      convect3DCoeff L₁ L₂ h (peEmbed N p) wp (uM j) k +
        convect3DCoeff L₁ L₂ h q wq (uM j) k :=
    convect3DCoeff_add_vel (L₁ := L₁) (L₂ := L₂) (h := h)
      (uh₁ := peEmbed N p) (uh₂ := q) (u3₁ := wp) (u3₂ := wq) (g := uM j)
      (fun i ↦ hfin_l2 _ (hsp i)) (fun i ↦ hfin_l2 _ (hsq i))
      (hfin_l2 _ hswp) (hfin_l2 _ hswq) (hfin_h1 _ (hsuM j)) k
  have h3a := convect3DCoeff_add_right (L₁ := L₁) (L₂ := L₂) (h := h)
    (uh := uN) (u3 := wN) (g₁ := uN j) (g₂ := peEmbed N p j + q j)
    (fun i ↦ hfin_l2 _ (hsuN i)) (hfin_l2 _ hswN)
    (hfin_h1 _ (hsuN j)) (hfin_h1 _ fun m hm ↦ by simp [hsp j m hm, hsq j m hm]) k
  have h3b := convect3DCoeff_add_right (L₁ := L₁) (L₂ := L₂) (h := h)
    (uh := uN) (u3 := wN) (g₁ := peEmbed N p j) (g₂ := q j)
    (fun i ↦ hfin_l2 _ (hsuN i)) (hfin_l2 _ hswN)
    (hfin_h1 _ (hsp j)) (hfin_h1 _ (hsq j)) k
  have h3 : convect3DCoeff L₁ L₂ h uN wN (uM j) k =
      convect3DCoeff L₁ L₂ h uN wN (uN j) k +
        (convect3DCoeff L₁ L₂ h uN wN (peEmbed N p j) k +
          convect3DCoeff L₁ L₂ h uN wN (q j) k) := by
    rw [huMj_eq, h3a, h3b]
  change convect3DCoeff L₁ L₂ h uM wM (uM j) k - convect3DCoeff L₁ L₂ h uN wN (uN j) k = _
  rw [h1, h2, h3]; ring

private lemma peCauchy_inner_eq {ν₁ ν₂ ν₃ γ L₁ L₂ h R : ℝ} (hh : 0 < h)
    {N M' : ℕ} (hNM' : N ≤ M') {xN : PEState N} {xM : PEState M'}
    (hclN : ballRetract R xN = xN) (hclM : ballRetract R xM = xM)
    (hN_herm : ∀ i k, peEmbed N xN i (-k) = starRingEnd ℂ (peEmbed N xN i k))
    (hN_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * peEmbed N xN 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * peEmbed N xN 1 k = 0)
    (hM_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * peEmbed M' xM 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * peEmbed M' xM 1 k = 0) :
    let uN : Fin 2 → Mode3 → ℂ := peEmbed N xN
    let uM : Fin 2 → Mode3 → ℂ := peEmbed M' xM
    let p : PEState N := fun i k ↦ xM i ⟨k.1, modeBox_mono hNM' k.2⟩ - xN i k
    let q : Fin 2 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else uM i k
    let df : PEState N := fun i k ↦
      peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R M' xM i ⟨k.1, modeBox_mono hNM' k.2⟩ -
        peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N xN i k
    let g2 : Fin 2 → Mode3 → ℂ :=
      fun i k ↦ convect3DCoeff L₁ L₂ h uN (baroclinicCoeff L₁ L₂ h uN) (q i) k
    let g3 : Fin 2 → Mode3 → ℂ :=
      fun i k ↦ convect3DCoeff L₁ L₂ h (peEmbed N p)
        (baroclinicCoeff L₁ L₂ h (peEmbed N p)) (uM i) k
    let g4 : Fin 2 → Mode3 → ℂ :=
      fun i k ↦ convect3DCoeff L₁ L₂ h q (baroclinicCoeff L₁ L₂ h q) (uM i) k
    (∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (df i k * starRingEnd ℂ (p i k)).re) =
      (∑ k : ModeBoxSub N,
        -2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 2, ‖p i k‖ ^ 2)) +
      (∑ k : ModeBoxSub N, -(2 * ∑ i : Fin 2, (g2 i k.1 * starRingEnd ℂ (p i k)).re)) +
      (∑ k : ModeBoxSub N, -(2 * ∑ i : Fin 2, (g3 i k.1 * starRingEnd ℂ (p i k)).re)) +
      (∑ k : ModeBoxSub N, -(2 * ∑ i : Fin 2, (g4 i k.1 * starRingEnd ℂ (p i k)).re)) := by
  intro uN uM p q df g2 g3 g4
  let wN := baroclinicCoeff L₁ L₂ h uN
  let g1 : Fin 2 → Mode3 → ℂ := fun i k ↦ convect3DCoeff L₁ L₂ h uN wN (peEmbed N p i) k
  have hp_div : ∀ k : ModeBoxSub N, k.1 2 = 0 →
      (modeFreq L₁ L₂ h k.1 0 : ℂ) * p 0 k + (modeFreq L₁ L₂ h k.1 1 : ℂ) * p 1 k = 0 := by
    intro k hk
    have h1 := hM_div k.1 hk
    have h2 := hN_div k.1 hk
    simp only [peEmbed_apply_of_mem _ _ k.2,
      peEmbed_apply_of_mem _ _ (modeBox_mono hNM' k.2)] at h1 h2
    change _ * (xM 0 ⟨k.1, modeBox_mono hNM' k.2⟩ - xN 0 k) +
      _ * (xM 1 ⟨k.1, modeBox_mono hNM' k.2⟩ - xN 1 k) = 0
    linear_combination h1 - h2
  have hmode_eq : ∀ k : ModeBoxSub N,
      2 * (∑ i : Fin 2, (df i k * starRingEnd ℂ (p i k)).re) =
        -2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 2, ‖p i k‖ ^ 2) -
        2 * (∑ i : Fin 2, (g1 i k.1 * starRingEnd ℂ (p i k)).re) -
        2 * (∑ i : Fin 2, (g2 i k.1 * starRingEnd ℂ (p i k)).re) -
        2 * (∑ i : Fin 2, (g3 i k.1 * starRingEnd ℂ (p i k)).re) -
        2 * (∑ i : Fin 2, (g4 i k.1 * starRingEnd ℂ (p i k)).re) := fun k ↦ by
    have hdf_eq : ∀ i : Fin 2, df i k = leray2D L₁ L₂ h k.1 (fun j ↦
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p j k -
          coriolisCoeff γ (peEmbed N p) j k.1 -
          (g1 j k.1 + g2 j k.1 + g3 j k.1 + g4 j k.1)) i := fun i ↦ by
      dsimp only [df]
      rw [peGalerkinField_eq_peModalRHS hclM i ⟨k.1, modeBox_mono hNM' k.2⟩,
        peGalerkinField_eq_peModalRHS hclN i k, peModalRHS_def, peModalRHS_def,
        ← leray2D_sub]
      congr 1; ext j
      have hcor : coriolisCoeff γ uM j k.1 - coriolisCoeff γ uN j k.1 =
          coriolisCoeff γ (peEmbed N p) j k.1 := by
        fin_cases j
        · change coriolisCoeff γ uM 0 k.1 - coriolisCoeff γ uN 0 k.1 =
            coriolisCoeff γ (peEmbed N p) 0 k.1
          simp only [coriolisCoeff_zero, uM, uN, p, peEmbed_apply_of_mem _ _ k.2,
            peEmbed_apply_of_mem _ _ (modeBox_mono hNM' k.2)]
          ring
        · change coriolisCoeff γ uM 1 k.1 - coriolisCoeff γ uN 1 k.1 =
            coriolisCoeff γ (peEmbed N p) 1 k.1
          simp only [coriolisCoeff_one, uM, uN, p, peEmbed_apply_of_mem _ _ k.2,
            peEmbed_apply_of_mem _ _ (modeBox_mono hNM' k.2)]
          ring
      have hdiff_u : uM j k.1 - uN j k.1 = p j k := by
        simp only [uM, uN, p, peEmbed_apply_of_mem _ _ k.2,
          peEmbed_apply_of_mem _ _ (modeBox_mono hNM' k.2)]
      rw [Pi.sub_apply]
      have hconv := peCauchy_convect_split (L₁ := L₁) (L₂ := L₂) (h := h) hNM' xN xM j k.1
      linear_combination
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * hdiff_u - hcor - hconv
    have hinner := leray2D_inner_eq L₁ L₂ h k.1 (fun j ↦
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p j k -
          coriolisCoeff γ (peEmbed N p) j k.1 -
          (g1 j k.1 + g2 j k.1 + g3 j k.1 + g4 j k.1)) (fun j ↦ p j k) (hp_div k)
    have hre_inner : (∑ i : Fin 2, (df i k * starRingEnd ℂ (p i k)).re) =
        (∑ i : Fin 2, ((-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p i k -
          coriolisCoeff γ (peEmbed N p) i k.1 -
          (g1 i k.1 + g2 i k.1 + g3 i k.1 + g4 i k.1)) * starRingEnd ℂ (p i k)).re) := by
      have hsum_c : (∑ i : Fin 2, df i k * starRingEnd ℂ (p i k)) =
          ∑ i : Fin 2, (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p i k -
            coriolisCoeff γ (peEmbed N p) i k.1 -
            (g1 i k.1 + g2 i k.1 + g3 i k.1 + g4 i k.1)) * starRingEnd ℂ (p i k) := by
        simp_rw [hdf_eq]; exact hinner
      rw [← Complex.re_sum, ← Complex.re_sum, hsum_c]
    rw [hre_inner]
    have hcor0 : (∑ i : Fin 2,
        (coriolisCoeff γ (peEmbed N p) i k.1 * starRingEnd ℂ (p i k)).re) = 0 := by
      simpa only [peEmbed_apply_of_mem _ _ k.2] using
        coriolisCoeff_inner_re_eq_zero γ (peEmbed N p) k.1
    have hvisc : ∀ i : Fin 2,
        ((-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p i k) *
          starRingEnd ℂ (p i k)).re =
          -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * ‖p i k‖ ^ 2 := fun i ↦ by
      rw [mul_assoc, Complex.mul_conj', neg_mul, Complex.neg_re, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul]
    have hexp : ∀ i : Fin 2,
        ((-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 : ℂ) * p i k -
          coriolisCoeff γ (peEmbed N p) i k.1 -
          (g1 i k.1 + g2 i k.1 + g3 i k.1 + g4 i k.1)) * starRingEnd ℂ (p i k)).re =
        -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * ‖p i k‖ ^ 2 -
          (coriolisCoeff γ (peEmbed N p) i k.1 * starRingEnd ℂ (p i k)).re -
          (g1 i k.1 * starRingEnd ℂ (p i k)).re -
          (g2 i k.1 * starRingEnd ℂ (p i k)).re -
          (g3 i k.1 * starRingEnd ℂ (p i k)).re -
          (g4 i k.1 * starRingEnd ℂ (p i k)).re := fun i ↦ by
      rw [← hvisc i]; simp only [sub_mul, add_mul, Complex.sub_re, Complex.add_re]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hcor0]
    ring
  have hg1_zero : (∑ k : ModeBoxSub N,
      2 * ∑ i : Fin 2, (g1 i k.1 * starRingEnd ℂ (p i k)).re) = 0 := by
    have hsw :
        (∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (g1 i k.1 * starRingEnd ℂ (p i k)).re) =
          2 * ∑ i : Fin 2, ∑' k : Mode3, (g1 i k * starRingEnd ℂ (peEmbed N p i k)).re := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [peEmbed_apply_of_not_mem _ _ hk],
        ← Finset.sum_coe_sort (modeBox N)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [peEmbed_apply_of_mem _ _ k.2]
    rw [hsw]
    have hi0 : ∀ i : Fin 2,
        (∑' k : Mode3, (g1 i k * starRingEnd ℂ (peEmbed N p i k)).re) = 0 := fun i ↦
      tsum_convect3DCoeff_re_mul_conj_eq_zero hN_herm
        (baroclinicCoeff_herm hN_herm)
        (baroclinic_div3D_eq_zero hh hN_div)
        (fun j ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [uN, hk])
        (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
          simp [wN, baroclinicCoeff_def, uN, hk])
        (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk])
        (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk])
    simp only [hi0, Finset.sum_const_zero, mul_zero]
  simp_rw [hmode_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linarith [hg1_zero]

private lemma peCauchy_pointwise_step {ν₁ ν₂ ν₃ γ L₁ L₂ h R B : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB : 0 < B)
    {N M' : ℕ} (hNM' : N ≤ M') {xN : PEState N} {xM : PEState M'}
    (hEN : peStateEnergy L₁ L₂ h 3 N xN ≤ B)
    (hEM : peStateEnergy L₁ L₂ h 3 M' xM ≤ B)
    (hclN : ballRetract R xN = xN) (hclM : ballRetract R xM = xM)
    (hN_herm : ∀ i k, peEmbed N xN i (-k) = starRingEnd ℂ (peEmbed N xN i k))
    (hN_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * peEmbed N xN 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * peEmbed N xN 1 k = 0)
    (hM_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * peEmbed M' xM 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * peEmbed M' xM 1 k = 0) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let S : ℝ := sobolevConst L₁ L₂ h
    let α : ℝ := 2 * νmin / (3 * S * B * h ^ 2 + 1)
    let C_force : ℝ := 6 * S * (1 + h ^ 2) * B ^ 2 / poincareFreqSq L₁ L₂ h
    let C_gron : ℝ := 2 + α * (3 * S * B) + α⁻¹
    let p : PEState N := fun i k ↦ xM i ⟨k.1, modeBox_mono hNM' k.2⟩ - xN i k
    let df : PEState N := fun i k ↦
      peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R M' xM i ⟨k.1, modeBox_mono hNM' k.2⟩ -
        peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N xN i k
    (∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (df i k * starRingEnd ℂ (p i k)).re) ≤
      C_force / ((N : ℝ) + 1) ^ 2 + C_gron * (∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2) := by
  intro νmin S α C_force C_gron p df
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hα_pos : 0 < α := by positivity
  let uN : Fin 2 → Mode3 → ℂ := peEmbed N xN
  let uM : Fin 2 → Mode3 → ℂ := peEmbed M' xM
  let q : Fin 2 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else uM i k
  let κN : ℝ := (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹
  have hκN_nn : 0 ≤ κN := by positivity
  let wN := baroclinicCoeff L₁ L₂ h uN
  let wp := baroclinicCoeff L₁ L₂ h (peEmbed N p)
  let wq := baroclinicCoeff L₁ L₂ h q
  let g2 : Fin 2 → Mode3 → ℂ := fun i k ↦ convect3DCoeff L₁ L₂ h uN wN (q i) k
  let g3 : Fin 2 → Mode3 → ℂ := fun i k ↦ convect3DCoeff L₁ L₂ h (peEmbed N p) wp (uM i) k
  let g4 : Fin 2 → Mode3 → ℂ := fun i k ↦ convect3DCoeff L₁ L₂ h q wq (uM i) k
  have hsum_all := peCauchy_inner_eq (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
    (L₁ := L₁) (L₂ := L₂) (R := R) hh hNM' hclN hclM hN_herm hN_div hM_div
  have hvisc_le : (∑ k : ModeBoxSub N,
      -2 * anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k.1 * (∑ i : Fin 2, ‖p i k‖ ^ 2)) ≤
      -2 * νmin * peStateDissip L₁ L₂ h 0 N p := by
    have hrew : -2 * νmin * peStateDissip L₁ L₂ h 0 N p =
        ∑ k : ModeBoxSub N,
          -2 * νmin * modeFreqSq L₁ L₂ h k.1 * (∑ i : Fin 2, ‖p i k‖ ^ 2) := by
      rw [peStateDissip_def, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [modeWeight_def, pow_zero]; ring
    rw [hrew]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hv := min_mul_modeFreqSq_le_anisoViscCoeff (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
      L₁ L₂ h k.1
    have hnn : 0 ≤ ∑ i : Fin 2, ‖p i k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  obtain ⟨hq0_le, hq1_le, hqw_le⟩ := peCauchy_tail_bounds hL₁ hL₂ hh (N := N) hEM
  have hE3N : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uN i k‖ ^ 2) ≤ B := by
    rw [← peStateEnergy_eq_tsum L₁ L₂ h 3 N xN]; exact hEN
  have huN_h2 := (baroclinic_h2_le_h3 hh
    (fun i ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [uN, hk])
    hE3N).2
  have hg2_bd : (∀ i, Summable fun k ↦ ‖g2 i k‖ ^ 2) ∧
      (∑ i : Fin 2, ∑' k : Mode3, ‖g2 i k‖ ^ 2) ≤ 3 * S * (1 + h ^ 2) * B ^ 2 * κN := by
    have hbd : ∀ i : Fin 2, Summable (fun k ↦ ‖g2 i k‖ ^ 2) ∧
        (∑' k : Mode3, ‖g2 i k‖ ^ 2) ≤ 3 * S * ((1 + h ^ 2) * B) *
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2) := fun i ↦ by
      obtain ⟨hs_i, hb_i⟩ := convect3DCoeff_l2_bound_vel_h2 (uh := uN) (u3 := wN) (g := q i)
        hL₁ hL₂ hh
        (fun j ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [uN, hk])
        (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
          simp [wN, baroclinicCoeff_def, uN, hk])
        (summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk])
      refine ⟨hs_i, hb_i.trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left huN_h2 (by positivity))
        (tsum_nonneg fun _ ↦ mul_nonneg (modeFreqSq_nonneg _) (sq_nonneg _))
    refine ⟨fun i ↦ (hbd i).1, ?_⟩
    calc ∑ i : Fin 2, ∑' k : Mode3, ‖g2 i k‖ ^ 2
        ≤ ∑ i : Fin 2, 3 * S * ((1 + h ^ 2) * B) *
            (∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ (hbd i).2
      _ = 3 * S * ((1 + h ^ 2) * B) *
            ∑ i : Fin 2, ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖q i k‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * S * ((1 + h ^ 2) * B) * (κN * B) :=
          mul_le_mul_of_nonneg_left hq1_le (by positivity)
      _ = 3 * S * (1 + h ^ 2) * B ^ 2 * κN := by ring
  have hE3M : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) ≤ B := by
    rw [← peStateEnergy_eq_tsum L₁ L₂ h 3 M' xM]; exact hEM
  let Ep : ℝ := ∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p i k‖ ^ 2
  have hg3_bd : (∀ i, Summable fun k ↦ ‖g3 i k‖ ^ 2) ∧
      (∑ i : Fin 2, ∑' k : Mode3, ‖g3 i k‖ ^ 2) ≤
        3 * S * B * (Ep + h ^ 2 * peStateDissip L₁ L₂ h 0 N p) := by
    have hp_l2 : (∑' k : Mode3, ‖peEmbed N p 0 k‖ ^ 2) +
        (∑' k : Mode3, ‖peEmbed N p 1 k‖ ^ 2) = Ep := by
      have h0 := peStateEnergy_eq_tsum L₁ L₂ h 0 N p
      simp only [peStateEnergy_def, modeWeight_def, pow_zero, one_mul, Fin.sum_univ_two] at h0
      dsimp only [Ep]; rw [Fin.sum_univ_two]; exact h0.symm
    have hwp_le : (∑' k : Mode3, ‖wp k‖ ^ 2) ≤ h ^ 2 * peStateDissip L₁ L₂ h 0 N p := by
      have h1 := (baroclinic_l2_le_freq (L₁ := L₁) (L₂ := L₂) hh (u := peEmbed N p)
        (fun i ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk])).2
      refine h1.trans_eq ?_
      congr 1
      rw [peStateDissip_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hk],
        ← Finset.sum_coe_sort (modeBox N)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [modeWeight_def]
    have hbd : ∀ i : Fin 2, Summable (fun k ↦ ‖g3 i k‖ ^ 2) ∧
        (∑' k : Mode3, ‖g3 i k‖ ^ 2) ≤
          3 * S * (Ep + h ^ 2 * peStateDissip L₁ L₂ h 0 N p) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) := fun i ↦ by
      obtain ⟨hs_i, hb_i⟩ := convect3DCoeff_l2_bound_grad_h2 (uh := peEmbed N p) (u3 := wp)
        (g := uM i) hL₁ hL₂ hh
        (fun j ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk])
        (summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
          simp [wp, baroclinicCoeff_def, hk])
        (summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [uM, hk])
      refine ⟨hs_i, hb_i.trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (tsum_nonneg fun _ ↦ mul_nonneg (modeWeight_pos 3 _).le (sq_nonneg _))
    refine ⟨fun i ↦ (hbd i).1, ?_⟩
    calc ∑ i : Fin 2, ∑' k : Mode3, ‖g3 i k‖ ^ 2
        ≤ ∑ i : Fin 2, 3 * S * (Ep + h ^ 2 * peStateDissip L₁ L₂ h 0 N p) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ (hbd i).2
      _ = 3 * S * (Ep + h ^ 2 * peStateDissip L₁ L₂ h 0 N p) *
            ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * S * (Ep + h ^ 2 * peStateDissip L₁ L₂ h 0 N p) * B :=
          mul_le_mul_of_nonneg_left hE3M (by
            have := peStateDissip_nonneg L₁ L₂ h 0 N p
            have : 0 ≤ Ep :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            positivity)
      _ = 3 * S * B * (Ep + h ^ 2 * peStateDissip L₁ L₂ h 0 N p) := by ring
  have hg4_bd : (∀ i, Summable fun k ↦ ‖g4 i k‖ ^ 2) ∧
      (∑ i : Fin 2, ∑' k : Mode3, ‖g4 i k‖ ^ 2) ≤ 3 * S * (1 + h ^ 2) * B ^ 2 * κN := by
    have hbd : ∀ i : Fin 2, Summable (fun k ↦ ‖g4 i k‖ ^ 2) ∧
        (∑' k : Mode3, ‖g4 i k‖ ^ 2) ≤ 3 * S * ((1 + h ^ 2) * κN * B) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) := fun i ↦ by
      obtain ⟨hs_i, hb_i⟩ := convect3DCoeff_l2_bound_grad_h2 (uh := q) (u3 := wq) (g := uM i)
        hL₁ hL₂ hh
        (fun j ↦ summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, uM, hk])
        (summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by
          simp [wq, baroclinicCoeff_def, q, uM, hk])
        (summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [uM, hk])
      refine ⟨hs_i, hb_i.trans ?_⟩
      rw [Fin.sum_univ_two] at hq0_le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (tsum_nonneg fun _ ↦ mul_nonneg (modeWeight_pos 3 _).le (sq_nonneg _))
    refine ⟨fun i ↦ (hbd i).1, ?_⟩
    calc ∑ i : Fin 2, ∑' k : Mode3, ‖g4 i k‖ ^ 2
        ≤ ∑ i : Fin 2, 3 * S * ((1 + h ^ 2) * κN * B) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ (hbd i).2
      _ = 3 * S * ((1 + h ^ 2) * κN * B) *
            ∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖uM i k‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * S * ((1 + h ^ 2) * κN * B) * B :=
          mul_le_mul_of_nonneg_left hE3M (by positivity)
      _ = 3 * S * (1 + h ^ 2) * B ^ 2 * κN := by ring
  have hy2 := pe_l2_inner_young zero_lt_one N hg2_bd.1 p
  have hy3 := pe_l2_inner_young hα_pos N hg3_bd.1 p
  have hy4 := pe_l2_inner_young zero_lt_one N hg4_bd.1 p
  simp only [one_mul, inv_one] at hy2 hy4
  have hαD : α * (3 * S * B * h ^ 2) ≤ 2 * νmin := by
    dsimp only [α]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hD_nn := peStateDissip_nonneg L₁ L₂ h 0 N p
  have hCf_eq : C_force / ((N : ℝ) + 1) ^ 2 = 6 * S * (1 + h ^ 2) * B ^ 2 * κN := by
    dsimp only [C_force, κN]; field_simp [hP_pos.ne']
  have h3_scaled := mul_le_mul_of_nonneg_left hg3_bd.2 hα_pos.le
  have hD_abs : α * (3 * S * B * h ^ 2) * peStateDissip L₁ L₂ h 0 N p ≤
      2 * νmin * peStateDissip L₁ L₂ h 0 N p :=
    mul_le_mul_of_nonneg_right hαD hD_nn
  rw [hsum_all]
  dsimp only [C_gron, Ep] at hy2 hy3 hy4 ⊢
  linarith [hvisc_le, hy2, hy3, hy4, hg2_bd.2, hg4_bd.2, h3_scaled, hD_abs, hCf_eq]

private lemma peCauchy_Ep_eq_int {N : ℕ} {δ : ℝ} {p df : ℝ → PEState N}
    (hp_cont : Continuous p) (hdf_cont : Continuous df)
    (hp0 : ∀ i k, p 0 i k = 0)
    (hp_int : ∀ (i : Fin 2) (k : ModeBoxSub N), ∀ r ∈ Icc 0 δ,
      p r i k = ∫ s in Ioo 0 r, df s i k)
    {t : ℝ} (ht : t ∈ Icc 0 δ) :
    (∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p t i k‖ ^ 2) =
      ∫ s in Ioo 0 t,
        ∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (df s i k * starRingEnd ℂ (p s i k)).re := by
  have hmode : ∀ (i : Fin 2) (k : ModeBoxSub N),
      ‖p t i k‖ ^ 2 =
        2 * ∫ s in Ioo 0 t, (df s i k * starRingEnd ℂ (p s i k)).re := fun i k ↦ by
    have hint_df : IntegrableOn (fun s ↦ df s i k) (Icc 0 t) volume :=
      ((continuous_apply_apply i k).comp hdf_cont).continuousOn.integrableOn_Icc
    have heq := norm_sq_sub_eq_two_integral_complex (a := fun r ↦ p r i k) hint_df
      (fun r hr ↦ by
        rw [hp0 i k, zero_add]
        exact hp_int i k r ⟨hr.1, hr.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
    rw [hp0 i k, norm_zero, zero_pow two_ne_zero, sub_zero] at heq
    exact heq
  have hre_cont : ∀ (i : Fin 2) (k : ModeBoxSub N),
      Continuous (fun s ↦ 2 * (df s i k * starRingEnd ℂ (p s i k)).re) := fun i k ↦
    continuous_const.mul (Complex.continuous_re.comp <|
      ((continuous_apply_apply i k).comp hdf_cont).mul
      (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hp_cont)))
  have h1 : (∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p t i k‖ ^ 2) = ∑ k : ModeBoxSub N,
      ∫ s in Ioo 0 t, ∑ i : Fin 2, 2 * (df s i k * starRingEnd ℂ (p s i k)).re := by
    rw [show (∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p t i k‖ ^ 2) = ∑ i : Fin 2, ∑ k : ModeBoxSub N,
        ∫ s in Ioo 0 t, 2 * (df s i k * starRingEnd ℂ (p s i k)).re from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [hmode i k, ← integral_const_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_finsetSum _ fun i _ ↦
      (hre_cont i k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self]
  rw [h1, ← integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun i _ ↦
      (hre_cont i k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

private lemma peCauchy_gronwall_core {ν₁ ν₂ ν₃ γ L₁ L₂ h R B δ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB : 0 < B) (hδ : 0 < δ)
    {N M' : ℕ} (hNM' : N ≤ M') {solN : ℝ → PEState N} {solM : ℝ → PEState M'}
    (hcontN : Continuous solN) (hcontM : Continuous solM)
    (hcontFN : Continuous fun s ↦ peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N (solN s))
    (hcontFM : Continuous fun s ↦ peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R M' (solM s))
    (h0_eq : ∀ (i : Fin 2) (k : ModeBoxSub N),
      solM 0 i ⟨k.1, modeBox_mono hNM' k.2⟩ = solN 0 i k)
    (hN_int : ∀ (i : Fin 2) (k : ModeBoxSub N) {r : ℝ}, 0 ≤ r →
      solN r i k = solN 0 i k +
        ∫ s in Ioo 0 r, peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N (solN s) i k)
    (hM_int : ∀ (i : Fin 2) (k : ModeBoxSub M') {r : ℝ}, 0 ≤ r →
      solM r i k = solM 0 i k +
        ∫ s in Ioo 0 r, peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R M' (solM s) i k)
    (hEN_le : ∀ t ∈ Icc 0 δ, peStateEnergy L₁ L₂ h 3 N (solN t) ≤ B)
    (hEM_le : ∀ t ∈ Icc 0 δ, peStateEnergy L₁ L₂ h 3 M' (solM t) ≤ B)
    (hclN : ∀ t ∈ Icc 0 δ, ballRetract R (solN t) = solN t)
    (hclM : ∀ t ∈ Icc 0 δ, ballRetract R (solM t) = solM t)
    (hN_herm : ∀ s i k, peEmbed N (solN s) i (-k) = starRingEnd ℂ (peEmbed N (solN s) i k))
    (hN_div : ∀ s (k : Mode3), k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * peEmbed N (solN s) 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * peEmbed N (solN s) 1 k = 0)
    (hM_div : ∀ s (k : Mode3), k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * peEmbed M' (solM s) 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * peEmbed M' (solM s) 1 k = 0) :
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    let S : ℝ := sobolevConst L₁ L₂ h
    let α : ℝ := 2 * νmin / (3 * S * B * h ^ 2 + 1)
    let C_force : ℝ := 6 * S * (1 + h ^ 2) * B ^ 2 / poincareFreqSq L₁ L₂ h
    let C_gron : ℝ := 2 + α * (3 * S * B) + α⁻¹
    let C_tot : ℝ := δ * C_force * Real.exp (δ * C_gron) + B / poincareFreqSq L₁ L₂ h
    ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 2, ∑' k : Mode3,
        ‖peEmbed M' (solM t) i k - peEmbed N (solN t) i k‖ ^ 2) ≤
        C_tot / ((N : ℝ) + 1) ^ 2 := by
  intro νmin S α C_force C_gron C_tot
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hα_pos : 0 < α := by positivity
  have hCf_nn : 0 ≤ C_force := by positivity
  have hCg_nn : 0 ≤ C_gron := by positivity
  let p : ℝ → PEState N := fun t i k ↦ solM t i ⟨k.1, modeBox_mono hNM' k.2⟩ - solN t i k
  let fN := peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N
  let fM := peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R M'
  let df : ℝ → PEState N := fun s i k ↦
    fM (solM s) i ⟨k.1, modeBox_mono hNM' k.2⟩ - fN (solN s) i k
  have hp0 : ∀ i k, p 0 i k = 0 := fun i k ↦ sub_eq_zero.mpr (h0_eq i k)
  have hcont_p : Continuous p := continuous_pi fun i ↦ continuous_pi fun k ↦ by
    let kM : ModeBoxSub M' := ⟨k.1, modeBox_mono hNM' k.2⟩
    exact ((continuous_apply_apply i kM).comp hcontM).sub ((continuous_apply_apply i k).comp hcontN)
  have hcont_df : Continuous df := continuous_pi fun i ↦ continuous_pi fun k ↦ by
    let kM : ModeBoxSub M' := ⟨k.1, modeBox_mono hNM' k.2⟩
    exact ((continuous_apply_apply i kM).comp hcontFM).sub
      ((continuous_apply_apply i k).comp hcontFN)
  let Ep : ℝ → ℝ := fun t ↦ ∑ i : Fin 2, ∑ k : ModeBoxSub N, ‖p t i k‖ ^ 2
  have hEp_cont : Continuous Ep := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun k _ ↦ (((continuous_apply_apply i k).comp hcont_p).norm.pow 2)
  have hp_int : ∀ (i : Fin 2) (k : ModeBoxSub N), ∀ r ∈ Icc 0 δ,
      p r i k = ∫ s in Ioo 0 r, df s i k := fun i k r hr ↦ by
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
    rw [h1, h2, h0_eq i k, integral_sub hi1 hi2]; ring
  have hEp_eq_int : ∀ t ∈ Icc 0 δ, Ep t =
      ∫ s in Ioo 0 t,
        ∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (df s i k * starRingEnd ℂ (p s i k)).re :=
    fun t ht ↦ peCauchy_Ep_eq_int hcont_p hcont_df hp0 hp_int ht
  have hpt_bd : ∀ s ∈ Icc 0 δ,
      (∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (df s i k * starRingEnd ℂ (p s i k)).re) ≤
        C_force / ((N : ℝ) + 1) ^ 2 + C_gron * Ep s := fun s hs ↦
    peCauchy_pointwise_step (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hB hNM'
      (hEN_le s hs) (hEM_le s hs) (hclN s hs) (hclM s hs) (hN_herm s) (hN_div s) (hM_div s)
  obtain ⟨Mep, hMep⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hEp_cont.continuousOn (s := Icc 0 δ))
  have hEp_bdd : ∀ t ∈ Icc 0 δ, Ep t ≤ Mep := fun t ht ↦ by
    have h1 := hMep t ht
    rw [Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1
  have hEp_int_ineq : ∀ t ∈ Icc 0 δ, Ep t + (∫ _ in Ioo 0 t, (0 : ℝ)) ≤
      Ep 0 + (∫ _ in Ioo 0 t, C_force / ((N : ℝ) + 1) ^ 2) +
        ∫ s in Ioo 0 t, C_gron * Ep s := by
    intro t ht
    rw [integral_zero, add_zero, hEp_eq_int t ht]
    have hEp0 : Ep 0 = 0 := by simp [Ep, hp0]
    rw [hEp0, zero_add]
    have hcont_L : Continuous (fun s ↦
        ∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (df s i k * starRingEnd ℂ (p s i k)).re) :=
      continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        Complex.continuous_re.comp <| ((continuous_apply_apply i k).comp hcont_df).mul
          (Complex.continuous_conj.comp ((continuous_apply_apply i k).comp hcont_p)))
    have hint_L : IntegrableOn (fun s ↦
        ∑ k : ModeBoxSub N, 2 * ∑ i : Fin 2, (df s i k * starRingEnd ℂ (p s i k)).re)
        (Ioo 0 t) volume :=
      hcont_L.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_c : IntegrableOn (fun _ : ℝ ↦ C_force / ((N : ℝ) + 1) ^ 2) (Ioo 0 t) volume :=
      integrableOn_const (hs := by simp [Real.volume_Ioo])
    have hint_E : IntegrableOn (fun s ↦ C_gron * Ep s) (Ioo 0 t) volume :=
      (hEp_cont.const_mul C_gron).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← integral_add hint_c hint_E]
    exact setIntegral_mono_on hint_L (hint_c.add hint_E) measurableSet_Ioo
      fun s hs ↦ hpt_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hgron := gronwall_integral_with_dissipation hEp_bdd (fun _ _ ↦ le_rfl) (fun _ _ ↦ hCg_nn)
    (fun _ _ ↦ by positivity)
    (integrableOn_const (hs := by simp [Real.volume_Icc]))
    (integrableOn_const (hs := by simp [Real.volume_Icc]))
    ((hEp_cont.const_mul C_gron).continuousOn.integrableOn_Icc) hEp_int_ineq
  intro t ht
  have hEp_le : Ep t ≤ δ * C_force * Real.exp (δ * C_gron) / ((N : ℝ) + 1) ^ 2 := by
    have hgt := hgron t ht
    have hEp0 : Ep 0 = 0 := by simp [Ep, hp0]
    rw [integral_zero, add_zero, hEp0, zero_add] at hgt
    have h1 : (∫ _ in Ioo 0 t, C_force / ((N : ℝ) + 1) ^ 2) =
        t * (C_force / ((N : ℝ) + 1) ^ 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1, smul_eq_mul]
    have h2 : (∫ _ in Ioo 0 t, C_gron) = t * C_gron := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1, smul_eq_mul]
    rw [h1, h2] at hgt
    have hle1 : t * (C_force / ((N : ℝ) + 1) ^ 2) ≤ δ * (C_force / ((N : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have hle2 : Real.exp (t * C_gron) ≤ Real.exp (δ * C_gron) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hCg_nn)
    have hle := hgt.trans (mul_le_mul hle1 hle2 (Real.exp_pos _).le (by positivity))
    linarith [show δ * (C_force / ((N : ℝ) + 1) ^ 2) * Real.exp (δ * C_gron) =
      δ * C_force * Real.exp (δ * C_gron) / ((N : ℝ) + 1) ^ 2 by ring]
  let q : Fin 2 → Mode3 → ℂ := fun i k ↦ if k ∈ modeBox N then 0 else peEmbed M' (solM t) i k
  have hdiff_split : (∑ i : Fin 2, ∑' k : Mode3,
      ‖peEmbed M' (solM t) i k - peEmbed N (solN t) i k‖ ^ 2) =
      Ep t + ∑ i : Fin 2, ∑' k : Mode3, ‖q i k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsp_s : Summable fun k : Mode3 ↦
        if hk : k ∈ modeBox N then ‖p t i ⟨k, hk⟩‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [hk]
    have hsq_s : Summable fun k : Mode3 ↦ ‖q i k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox M') fun k hk ↦ by simp [q, hk]
    have heq_f : (fun k : Mode3 ↦ ‖peEmbed M' (solM t) i k - peEmbed N (solN t) i k‖ ^ 2) =
        fun k ↦ (if hk : k ∈ modeBox N then ‖p t i ⟨k, hk⟩‖ ^ 2 else 0) + ‖q i k‖ ^ 2 := by
      ext k
      by_cases hk : k ∈ modeBox N
      · simp only [hk, ↓reduceDIte, ↓reduceIte, q, p, peEmbed_apply_of_mem _ _ hk,
          peEmbed_apply_of_mem _ _ (modeBox_mono hNM' hk), norm_zero, zero_pow two_ne_zero,
          add_zero]
      · simp only [hk, ↓reduceDIte, ↓reduceIte, q, peEmbed_apply_of_not_mem _ _ hk, sub_zero,
          zero_add]
    rw [heq_f, hsp_s.tsum_add hsq_s]
    congr 1
    rw [tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [hk],
      ← Finset.sum_coe_sort (modeBox N)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hdiff_split]
  have hq0 := (peCauchy_tail_bounds hL₁ hL₂ hh (N := N) (hEM_le t ht)).1
  have hκB : (poincareFreqSq L₁ L₂ h * ((N : ℝ) + 1) ^ 2)⁻¹ * B =
      (B / poincareFreqSq L₁ L₂ h) / ((N : ℝ) + 1) ^ 2 := by
    field_simp [hP_pos.ne']
  dsimp only [C_tot]
  linarith [add_div (δ * C_force * Real.exp (δ * C_gron)) (B / poincareFreqSq L₁ L₂ h)
    (((N : ℝ) + 1) ^ 2)]

/-- Constructive uniform-in-time `O(1/(N+1)²)` `L²` Cauchy bound between Galerkin PE
truncations `N ≤ M'` on `[0, peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M]`. -/
theorem peGalerkinSol_l2_cauchy {ν₁ ν₂ ν₃ γ L₁ L₂ h M : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hM : 0 ≤ M)
    {a₀ : Fin 2 → Mode3 → ℂ}
    (h0_herm : ∀ i k, a₀ i (-k) = starRingEnd ℂ (a₀ i k))
    (h0_even : ∀ i k, a₀ i (modeVertReflect k) = a₀ i k)
    (h0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a₀ 1 k = 0)
    (h0_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2)
    (h0_le :
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a₀ i k‖ ^ 2) ≤ M) :
    let δ := peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M
    let R := Real.sqrt (2 * M + 1)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M' : ℕ}, N ≤ M' → ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 2, ∑' k : Mode3,
        ‖peEmbed M' (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
            (L₁ := L₁) (L₂ := L₂) (R := R) hh (Real.sqrt_nonneg (2 * M + 1)) M' a₀ t) i k -
          peEmbed N (peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
            (L₁ := L₁) (L₂ := L₂) (R := R) hh (Real.sqrt_nonneg (2 * M + 1)) N a₀ t) i k‖ ^ 2) ≤
        C / ((N : ℝ) + 1) ^ 2 := by
  intro δ R
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hδ_pos : 0 < δ := peLocalStep_pos hν₁ hν₂ hν₃ hM
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  let S : ℝ := sobolevConst L₁ L₂ h
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  let B : ℝ := 2 * M + 1
  have hB_pos : 0 < B := by positivity
  let α : ℝ := 2 * νmin / (3 * S * B * h ^ 2 + 1)
  have hα_pos : 0 < α := by positivity
  let C_force : ℝ := 6 * S * (1 + h ^ 2) * B ^ 2 / poincareFreqSq L₁ L₂ h
  let C_gron : ℝ := 2 + α * (3 * S * B) + α⁻¹
  let C_tot : ℝ := δ * C_force * Real.exp (δ * C_gron) + B / poincareFreqSq L₁ L₂ h
  have hCf_nn : 0 ≤ C_force := by positivity
  have hCg_nn : 0 ≤ C_gron := by positivity
  refine ⟨C_tot, by positivity, ?_⟩
  intro N M' hNM'
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg (2 * M + 1)
  have hcontN := continuous_peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
    (γ := γ) (L₁ := L₁) (L₂ := L₂) (R := R) hh hR_nn N a₀
  have hcontM := continuous_peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
    (γ := γ) (L₁ := L₁) (L₂ := L₂) (R := R) hh hR_nn M' a₀
  have hlipN := (exists_lipschitz_peGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
    (γ := γ) (L₁ := L₁) (L₂ := L₂) (R := R) hh hR_nn N).choose_spec
  have hlipM := (exists_lipschitz_peGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃)
    (γ := γ) (L₁ := L₁) (L₂ := L₂) (R := R) hh hR_nn M').choose_spec
  obtain ⟨hEN_le, hclN, _⟩ := peGalerkinSol_uniform_bounds (γ := γ)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hM h0_herm h0_even h0_div h0_h3 h0_le N
  obtain ⟨hEM_le, hclM, _⟩ := peGalerkinSol_uniform_bounds (γ := γ)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hM h0_herm h0_even h0_div h0_h3 h0_le M'
  exact peCauchy_gronwall_core (γ := γ) (R := R) hν₁ hν₂ hν₃ hL₁ hL₂ hh hB_pos hδ_pos hNM'
    hcontN hcontM (hlipN.continuous.comp hcontN) (hlipM.continuous.comp hcontM)
    (fun i k ↦ by
      rw [peGalerkinSol_zero, peGalerkinSol_zero, peTrunc_apply, peTrunc_apply])
    (fun i k {r} hr ↦ by
      rw [peGalerkinSol_zero, peTrunc_apply]
      exact peGalerkinSol_eq_add_integral hh hR_nn N a₀ i k hr)
    (fun i k {r} hr ↦ by
      rw [peGalerkinSol_zero, peTrunc_apply]
      exact peGalerkinSol_eq_add_integral hh hR_nn M' a₀ i k hr)
    hEN_le hEM_le hclN hclM
    (fun s ↦ (peGalerkinSol_symmetries (γ := γ) (R := R) hh hR_nn N h0_herm h0_even h0_div s).1)
    (fun s ↦ (peGalerkinSol_symmetries (γ := γ) (R := R) hh hR_nn N h0_herm h0_even h0_div s).2.2)
    (fun s ↦ (peGalerkinSol_symmetries (γ := γ) (R := R) hh hR_nn M' h0_herm h0_even h0_div s).2.2)

end PECauchyEstimate

end TauCeti.PDE
