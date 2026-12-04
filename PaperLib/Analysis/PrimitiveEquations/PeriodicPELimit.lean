module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPECauchy

/-!
# Constructive Spectral Local Strong Solutions of the 3D Periodic Primitive Equations

This module upgrades the uniform-in-time $O(1/(N+1)^2)$ $L^2$ Cauchy estimate of
`peGalerkinSol_l2_cauchy` to uniform-in-time $H^1$ convergence, Fatou $H^3$ and $L^2 H^4$
regularity, and uniform modal convergence of `peModalRHS`, yielding a constructive spectral local
strong solution on `[0, peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M]`.

## Main declarations

* `TauCeti.PDE.exists_spectralPELocalSol`: constructive local existence on
  `[0, peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M]` with explicit $H^3$ bound `≤ 2 * M + 1`.
-/

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

section PELocalExistence

private lemma peConvect_sub_norm_lt {L₁ L₂ h B ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB : 0 < B) (hε : 0 < ε)
    (j : Fin 2) (k : Mode3) {u a : Fin 2 → Mode3 → ℂ}
    (hu3 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 3 m * ‖u r m‖ ^ 2)
    (ha3 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 3 m * ‖a r m‖ ^ 2)
    (huB : (∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 3 m * ‖u r m‖ ^ 2) ≤ B)
    (haB : (∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 3 m * ‖a r m‖ ^ 2) ≤ B)
    (hd1 : (∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖u r m - a r m‖ ^ 2) <
      (ε / 8) ^ 2 / (12 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B + 1)) :
    ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u j) k -
      convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ < ε / 4 := by
  let S : ℝ := sobolevConst L₁ L₂ h
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  let C_nl : ℝ := 12 * S * (1 + h ^ 2) * B + 1
  have hCnl_pos : 0 < C_nl := by positivity
  let η : ℝ := (ε / 8) ^ 2 / C_nl
  have hη_pos : 0 < η := by positivity
  let d : Fin 2 → Mode3 → ℂ := fun r m ↦ u r m - a r m
  have hd_summ1 : ∀ r : Fin 2,
      Summable fun m : Mode3 ↦ modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 := fun r ↦ by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _)) (fun m ↦ ?_)
      (((summable_modeWeight_mono (by decide : 1 ≤ 3) (hu3 r)).mul_left 2).add
        ((summable_modeWeight_mono (by decide : 1 ≤ 3) (ha3 r)).mul_left 2))
    have hsub := norm_sub_sq_le_two_add (u r m) (a r m)
    nlinarith [mul_le_mul_of_nonneg_left hsub
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 m).le]
  have hu_l2 : ∀ r, Summable fun m ↦ ‖u r m‖ ^ 2 := fun r ↦ by
    have h0 := summable_modeWeight_mono (Nat.zero_le 3) (hu3 r)
    simpa only [modeWeight_def, pow_zero, one_mul] using h0
  have ha_l2 : ∀ r, Summable fun m ↦ ‖a r m‖ ^ 2 := fun r ↦ by
    have h0 := summable_modeWeight_mono (Nat.zero_le 3) (ha3 r)
    simpa only [modeWeight_def, pow_zero, one_mul] using h0
  have hd_l2 : ∀ r, Summable fun m ↦ ‖d r m‖ ^ 2 := fun r ↦ by
    have h0 := summable_modeWeight_mono (Nat.zero_le 1) (hd_summ1 r)
    simpa only [modeWeight_def, pow_zero, one_mul] using h0
  have hd_f1 : ∀ r, Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖d r m‖ ^ 2 := fun r ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right
        (by rw [modeWeight_def, pow_one]; linarith) (sq_nonneg _)) (hd_summ1 r)
  have ha_f1 : ∀ r, Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖a r m‖ ^ 2 := fun r ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right
        ((show modeFreqSq L₁ L₂ h m ≤ modeWeight L₁ L₂ h 1 m by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 3) m)) (sq_nonneg _)) (ha3 r)
  have hu_f1 : ∀ r, Summable fun m ↦ modeFreqSq L₁ L₂ h m * ‖u r m‖ ^ 2 := fun r ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right
        ((show modeFreqSq L₁ L₂ h m ≤ modeWeight L₁ L₂ h 1 m by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 3) m)) (sq_nonneg _)) (hu3 r)
  have hwu_l2 := (baroclinic_l2_le_freq hh hu_f1).1
  have hwa_l2 := (baroclinic_l2_le_freq hh ha_f1).1
  have hwd_pair := baroclinic_l2_le_freq hh hd_f1
  have hu_eq : u = a + d := by ext r m; simp [d]
  have hwu_eq : baroclinicCoeff L₁ L₂ h u =
      baroclinicCoeff L₁ L₂ h a + baroclinicCoeff L₁ L₂ h d := by
    ext m; simp only [Pi.add_apply, hu_eq, baroclinicCoeff_add]
  have huj_eq : u j = a j + d j := by ext m; simp [d]
  have hsplit : convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u j) k -
      convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k =
      convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (d j) k +
        convect3DCoeff L₁ L₂ h d (baroclinicCoeff L₁ L₂ h d) (a j) k := by
    have h1 := convect3DCoeff_add_right (L₁ := L₁) (L₂ := L₂) (h := h) hu_l2 hwu_l2
      (ha_f1 j) (hd_f1 j) k
    have h2 := convect3DCoeff_add_vel (L₁ := L₁) (L₂ := L₂) (h := h) ha_l2 hd_l2
      hwa_l2 hwd_pair.1 (ha_f1 j) k
    rw [huj_eq, h1]
    have h2' : convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (a j) k =
        convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k +
          convect3DCoeff L₁ L₂ h d (baroclinicCoeff L₁ L₂ h d) (a j) k := by
      rw [hwu_eq, hu_eq]; exact h2
    rw [h2']; ring
  rw [hsplit]
  obtain ⟨hwu_h2_s, hu_h2⟩ := baroclinic_h2_le_h3 hh hu3 huB
  obtain ⟨hs1, hb1⟩ := convect3DCoeff_l2_bound_vel_h2 (uh := u) (u3 := baroclinicCoeff L₁ L₂ h u)
    (g := d j) hL₁ hL₂ hh (fun r ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (hu3 r))
    hwu_h2_s (hd_f1 j)
  obtain ⟨hs2, hb2⟩ := convect3DCoeff_l2_bound_grad_h2 (uh := d) (u3 := baroclinicCoeff L₁ L₂ h d)
    (g := a j) hL₁ hL₂ hh hd_l2 hwd_pair.1 (ha3 j)
  have hd_f1_le : ∀ r, (∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖d r m‖ ^ 2) ≤
      ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 := fun r ↦
    (hd_f1 r).tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
      (by rw [modeWeight_def, pow_one]; linarith) (sq_nonneg _)) (hd_summ1 r)
  have hd_l2_le : ∀ r, (∑' m : Mode3, ‖d r m‖ ^ 2) ≤
      ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 := fun r ↦
    (hd_l2 r).tsum_le_tsum (fun m ↦ by
      have hge : 1 ≤ modeWeight L₁ L₂ h 1 m := by
        rw [modeWeight_def, pow_one]
        linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) m]
      nlinarith [mul_le_mul_of_nonneg_right hge (sq_nonneg ‖d r m‖)]) (hd_summ1 r)
  have hwd_le : (∑' m : Mode3, ‖baroclinicCoeff L₁ L₂ h d m‖ ^ 2) ≤
      h ^ 2 * ∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 :=
    hwd_pair.2.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun r _ ↦ hd_f1_le r) (sq_nonneg h))
  have hη_eq : C_nl * η = (ε / 8) ^ 2 := mul_div_cancel₀ _ hCnl_pos.ne'
  set t1 := convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (d j) k
  set t2 := convect3DCoeff L₁ L₂ h d (baroclinicCoeff L₁ L₂ h d) (a j) k
  have ht1_sq : ‖t1‖ ^ 2 < (ε / 8) ^ 2 := by
    have h1 := (hs1.le_tsum k fun _ _ ↦ sq_nonneg _).trans hb1
    have hdj_lt : (∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖d j m‖ ^ 2) < η :=
      ((hd_f1_le j).trans (Finset.single_le_sum
        (f := fun r ↦ ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _))
        (Finset.mem_univ j))).trans_lt hd1
    have hbd_c : 3 * S * ((1 + h ^ 2) * B) *
        (∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖d j m‖ ^ 2) < C_nl * η := by
      have hle1 : 3 * S * ((1 + h ^ 2) * B) ≤ C_nl := by dsimp only [C_nl]; nlinarith
      have hnn : 0 ≤ ∑' m : Mode3, modeFreqSq L₁ L₂ h m * ‖d j m‖ ^ 2 :=
        tsum_nonneg fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right hle1 hnn).trans_lt (mul_lt_mul_of_pos_left hdj_lt hCnl_pos)
    have hmul1 : 3 * S * ((∑' m, modeWeight L₁ L₂ h 2 m * ‖u 0 m‖ ^ 2) +
        (∑' m, modeWeight L₁ L₂ h 2 m * ‖u 1 m‖ ^ 2) +
        (∑' m, modeWeight L₁ L₂ h 2 m * ‖baroclinicCoeff L₁ L₂ h u m‖ ^ 2)) *
        (∑' m, modeFreqSq L₁ L₂ h m * ‖d j m‖ ^ 2) ≤
        3 * S * ((1 + h ^ 2) * B) * (∑' m, modeFreqSq L₁ L₂ h m * ‖d j m‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_h2 (by positivity))
        (tsum_nonneg fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
    exact ((h1.trans hmul1).trans_lt hbd_c).trans_eq hη_eq
  have ht2_sq : ‖t2‖ ^ 2 < (ε / 8) ^ 2 := by
    have h1 := (hs2.le_tsum k fun _ _ ↦ sq_nonneg _).trans hb2
    have haj_le : (∑' m : Mode3, modeWeight L₁ L₂ h 3 m * ‖a j m‖ ^ 2) ≤ B :=
      (Finset.single_le_sum
        (f := fun r ↦ ∑' m : Mode3, modeWeight L₁ L₂ h 3 m * ‖a r m‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 3 m).le (sq_nonneg _))
        (Finset.mem_univ j)).trans haB
    have hsum_d : (∑' m : Mode3, ‖d 0 m‖ ^ 2) + (∑' m : Mode3, ‖d 1 m‖ ^ 2) +
        (∑' m : Mode3, ‖baroclinicCoeff L₁ L₂ h d m‖ ^ 2) < (1 + h ^ 2) * η := by
      have h12 : (∑' m : Mode3, ‖d 0 m‖ ^ 2) + (∑' m : Mode3, ‖d 1 m‖ ^ 2) ≤
          ∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 := by
        rw [Fin.sum_univ_two]; exact add_le_add (hd_l2_le 0) (hd_l2_le 1)
      have htot : (∑' m : Mode3, ‖d 0 m‖ ^ 2) + (∑' m : Mode3, ‖d 1 m‖ ^ 2) +
          (∑' m : Mode3, ‖baroclinicCoeff L₁ L₂ h d m‖ ^ 2) ≤
          (1 + h ^ 2) * ∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2 := by
        linarith
      exact htot.trans_lt (mul_lt_mul_of_pos_left hd1 (by positivity))
    have hmul2 : 3 * S * ((∑' m, ‖d 0 m‖ ^ 2) + (∑' m, ‖d 1 m‖ ^ 2) +
        (∑' m, ‖baroclinicCoeff L₁ L₂ h d m‖ ^ 2)) *
        (∑' m, modeWeight L₁ L₂ h 3 m * ‖a j m‖ ^ 2) < C_nl * η := by
      have hle1 : 3 * S * ((∑' m, ‖d 0 m‖ ^ 2) + (∑' m, ‖d 1 m‖ ^ 2) +
          (∑' m, ‖baroclinicCoeff L₁ L₂ h d m‖ ^ 2)) *
          (∑' m, modeWeight L₁ L₂ h 3 m * ‖a j m‖ ^ 2) ≤
          3 * S * ((1 + h ^ 2) * η) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_d.le (by positivity)) haj_le
          (tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 3 m).le (sq_nonneg _))
          (by positivity)
      have hlt2 : 3 * S * ((1 + h ^ 2) * η) * B < C_nl * η := by
        have : 3 * S * (1 + h ^ 2) * B < C_nl := by dsimp only [C_nl]; nlinarith
        nlinarith
      exact hle1.trans_lt hlt2
    exact (h1.trans_lt hmul2).trans_eq hη_eq
  have ht1 : ‖t1‖ < ε / 8 := by nlinarith [norm_nonneg t1]
  have ht2 : ‖t2‖ < ε / 8 := by nlinarith [norm_nonneg t2]
  exact (norm_add_le t1 t2).trans_lt (by linarith)

private lemma peModalRHS_sub_norm_lt {ν₁ ν₂ ν₃ γ L₁ L₂ h B ε : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB : 0 < B) (hε : 0 < ε)
    (i : Fin 2) (k : Mode3) {u a : Fin 2 → Mode3 → ℂ}
    (hu3 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 3 m * ‖u r m‖ ^ 2)
    (ha3 : ∀ r, Summable fun m ↦ modeWeight L₁ L₂ h 3 m * ‖a r m‖ ^ 2)
    (huB : (∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 3 m * ‖u r m‖ ^ 2) ≤ B)
    (haB : (∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 3 m * ‖a r m‖ ^ 2) ≤ B)
    (hd1 : (∑ r : Fin 2, ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖u r m - a r m‖ ^ 2) <
      min ((ε / (8 * (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ| + 1))) ^ 2)
        ((ε / 8) ^ 2 / (12 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B + 1))) :
    ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h u i k - peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h a i k‖ < ε := by
  let L_lin : ℝ := anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ| + 1
  have hL_pos : 0 < L_lin := by
    have := anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k; positivity
  let d : Fin 2 → Mode3 → ℂ := fun j m ↦ u j m - a j m
  have hd_summ1 : ∀ j : Fin 2,
      Summable fun m : Mode3 ↦ modeWeight L₁ L₂ h 1 m * ‖d j m‖ ^ 2 := fun j ↦ by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _)) (fun m ↦ ?_)
      (((summable_modeWeight_mono (by decide : 1 ≤ 3) (hu3 j)).mul_left 2).add
        ((summable_modeWeight_mono (by decide : 1 ≤ 3) (ha3 j)).mul_left 2))
    have hsub := norm_sub_sq_le_two_add (u j m) (a j m)
    nlinarith [mul_le_mul_of_nonneg_left hsub
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 m).le]
  have hd_pt : ∀ j : Fin 2, ‖d j k‖ < ε / (8 * L_lin) := fun j ↦ by
    have h1 : ‖d j k‖ ^ 2 ≤ modeWeight L₁ L₂ h 1 k * ‖d j k‖ ^ 2 := by
      have hge : 1 ≤ modeWeight L₁ L₂ h 1 k := by
        rw [modeWeight_def, pow_one]
        linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
      nlinarith [mul_le_mul_of_nonneg_right hge (sq_nonneg ‖d j k‖)]
    have h2 := h1.trans ((hd_summ1 j).le_tsum k fun m _ ↦
      mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _))
    have h3 := h2.trans (Finset.single_le_sum
      (f := fun r ↦ ∑' m : Mode3, modeWeight L₁ L₂ h 1 m * ‖d r m‖ ^ 2)
      (fun _ _ ↦ tsum_nonneg fun m ↦ mul_nonneg (modeWeight_pos 1 m).le (sq_nonneg _))
      (Finset.mem_univ j))
    have hlt : ‖d j k‖ ^ 2 < (ε / (8 * L_lin)) ^ 2 :=
      (h3.trans_lt hd1).trans_le (min_le_left _ _)
    nlinarith [norm_nonneg (d j k), show 0 < ε / (8 * L_lin) by positivity]
  have hnl_j : ∀ j : Fin 2,
      ‖convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u j) k -
        convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k‖ < ε / 4 := fun j ↦
    peConvect_sub_norm_lt hL₁ hL₂ hh hB hε j k hu3 ha3 huB haB
      (hd1.trans_le (min_le_right _ _))
  let diffVec : Fin 2 → ℂ := fun j ↦
    (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * u j k - coriolisCoeff γ u j k -
        convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u j) k) -
      (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a j k - coriolisCoeff γ a j k -
        convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k)
  have hcomp_lt : ∀ j : Fin 2, ‖diffVec j‖ < ε / 2 := fun j ↦ by
    have hrew : diffVec j =
        -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k -
          (coriolisCoeff γ u j k - coriolisCoeff γ a j k) -
          (convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u j) k -
            convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k) := by
      dsimp only [diffVec, d]; ring
    rw [hrew]
    have hlin1 : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k‖ ≤
        anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖d j k‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k)]
    have hlin2 : ‖coriolisCoeff γ u j k - coriolisCoeff γ a j k‖ ≤
        |γ| * (‖d 0 k‖ + ‖d 1 k‖) := by
      fin_cases j
      · change ‖coriolisCoeff γ u 0 k - coriolisCoeff γ a 0 k‖ ≤ _
        rw [coriolisCoeff_zero, coriolisCoeff_zero,
          show -(γ : ℂ) * u 1 k - -(γ : ℂ) * a 1 k = -(γ : ℂ) * d 1 k by dsimp only [d]; ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg γ, norm_nonneg (d 0 k)]
      · change ‖coriolisCoeff γ u 1 k - coriolisCoeff γ a 1 k‖ ≤ _
        rw [coriolisCoeff_one, coriolisCoeff_one,
          show (γ : ℂ) * u 0 k - (γ : ℂ) * a 0 k = (γ : ℂ) * d 0 k by dsimp only [d]; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg γ, norm_nonneg (d 1 k)]
    have hlin_sum : ‖-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k‖ +
        ‖coriolisCoeff γ u j k - coriolisCoeff γ a j k‖ < ε / 4 := by
      have hdj_le : ‖d j k‖ ≤ ‖d 0 k‖ + ‖d 1 k‖ := by
        fin_cases j
        · change ‖d 0 k‖ ≤ ‖d 0 k‖ + ‖d 1 k‖; linarith [norm_nonneg (d 1 k)]
        · change ‖d 1 k‖ ≤ ‖d 0 k‖ + ‖d 1 k‖; linarith [norm_nonneg (d 0 k)]
      have h1 : ‖d 0 k‖ + ‖d 1 k‖ < ε / (4 * L_lin) := by
        have h0 := hd_pt 0
        have h1' := hd_pt 1
        have hadd : ε / (8 * L_lin) + ε / (8 * L_lin) = ε / (4 * L_lin) := by
          field_simp [hL_pos.ne']; ring
        linarith
      have h2 : anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ| ≤ L_lin := by
        dsimp only [L_lin]; linarith
      have h3 : (anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ|) * (‖d 0 k‖ + ‖d 1 k‖) <
          L_lin * (ε / (4 * L_lin)) :=
        (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_lt
          (mul_lt_mul_of_pos_left h1 hL_pos)
      have h4 : L_lin * (ε / (4 * L_lin)) = ε / 4 := by field_simp [hL_pos.ne']
      nlinarith [anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k]
    have htri1 := norm_sub_le
      (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k -
        (coriolisCoeff γ u j k - coriolisCoeff γ a j k))
      (convect3DCoeff L₁ L₂ h u (baroclinicCoeff L₁ L₂ h u) (u j) k -
        convect3DCoeff L₁ L₂ h a (baroclinicCoeff L₁ L₂ h a) (a j) k)
    have htri2 := norm_sub_le
      (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * d j k)
      (coriolisCoeff γ u j k - coriolisCoeff γ a j k)
    linarith [hnl_j j]
  rw [peModalRHS_def, peModalRHS_def, ← leray2D_sub]
  change ‖leray2D L₁ L₂ h k diffVec i‖ < ε
  have hler := leray2D_norm_sq_le L₁ L₂ h k diffVec
  have hi_le : ‖leray2D L₁ L₂ h k diffVec i‖ ^ 2 ≤
      ∑ j : Fin 2, ‖leray2D L₁ L₂ h k diffVec j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖leray2D L₁ L₂ h k diffVec j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hler
  rw [Fin.sum_univ_two] at hi_le
  have hsq_lt : ‖leray2D L₁ L₂ h k diffVec i‖ ^ 2 < ε ^ 2 := by
    nlinarith [hcomp_lt 0, hcomp_lt 1, norm_nonneg (diffVec 0), norm_nonneg (diffVec 1)]
  nlinarith [norm_nonneg (leray2D L₁ L₂ h k diffVec i)]

private lemma peLimit_diff_h1_unif {L₁ L₂ h δ B C : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hB : 0 < B) (hC : 0 ≤ C)
    {u : ℕ → ℝ → Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (hmode_dist : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i k,
      ‖a t i k - u N t i k‖ ≤ Real.sqrt C / ((N : ℝ) + 1))
    (hu_h3 : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i,
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u N t i k‖ ^ 2)
    (hu_le : ∀ N, ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t i k‖ ^ 2) ≤ B)
    (ha_h3 : ∀ t ∈ Icc 0 δ, ∀ i,
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2)
    (ha_le : ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖u N t i k - a t i k‖ ^ 2) < ε := by
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (16 * B / (ε * poincareFreqSq L₁ L₂ h)))
  have htail_lt : (1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2)⁻¹ * (8 * B) < ε / 2 := by
    have hden_pos : 0 < 1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2 := by positivity
    rw [inv_mul_eq_div, div_lt_iff₀ hden_pos]
    have hK1 : Real.sqrt (16 * B / (ε * poincareFreqSq L₁ L₂ h)) < (K : ℝ) + 1 := by linarith
    have hsq : 16 * B / (ε * poincareFreqSq L₁ L₂ h) < ((K : ℝ) + 1) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hK1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul := (div_lt_iff₀ (by positivity : 0 < ε * poincareFreqSq L₁ L₂ h)).mp hsq
    nlinarith
  let Wk : ℝ := ∑ k ∈ modeBox K, modeWeight L₁ L₂ h 1 k
  have hWk_nn : 0 ≤ Wk := Finset.sum_nonneg fun k _ ↦ (modeWeight_pos 1 k).le
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt (4 * Wk * C / ε))
  refine ⟨N₀, fun N hN t ht ↦ ?_⟩
  have hdiff_h2 : ∀ i : Fin 2,
      Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖u N t i k - a t i k‖ ^ 2) ∧
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k - a t i k‖ ^ 2) ≤ 4 * B := fun i ↦ by
    have hsN : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2 :=
      summable_modeWeight_mono (by decide : 2 ≤ 3) (hu_h3 N t ht i)
    have hsA : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2 :=
      summable_modeWeight_mono (by decide : 2 ≤ 3) (ha_h3 t ht i)
    have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k - a t i k‖ ^ 2 ≤
        2 * (modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) +
          2 * (modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) := fun k ↦ by
      have hsub := norm_sub_sq_le_two_add (u N t i k) (a t i k)
      nlinarith [mul_le_mul_of_nonneg_left hsub
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le]
    have hs := Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) hpt
      ((hsN.mul_left 2).add (hsA.mul_left 2))
    refine ⟨hs, ?_⟩
    have hN_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) ≤ B := by
      have h23 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t i k‖ ^ 2 :=
        hsN.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (modeWeight_mono_order (by decide : 2 ≤ 3) k) (sq_nonneg _)) (hu_h3 N t ht i)
      exact (h23.trans (Finset.single_le_sum
        (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t j k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        (Finset.mem_univ i))).trans (hu_le N t ht)
    have hA_le : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ B := by
      have h23 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2 :=
        hsA.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          (modeWeight_mono_order (by decide : 2 ≤ 3) k) (sq_nonneg _)) (ha_h3 t ht i)
      exact (h23.trans (Finset.single_le_sum
        (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t j k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        (Finset.mem_univ i))).trans (ha_le t ht)
    calc _ ≤ ∑' k : Mode3, (2 * (modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) +
            2 * (modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)) :=
          hs.tsum_le_tsum hpt ((hsN.mul_left 2).add (hsA.mul_left 2))
      _ = 2 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u N t i k‖ ^ 2) +
            2 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) := by
          rw [(hsN.mul_left 2).tsum_add (hsA.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 4 * B := by linarith
  have hi_le : ∀ i : Fin 2,
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖u N t i k - a t i k‖ ^ 2) ≤
        Wk * (C / ((N : ℝ) + 1) ^ 2) +
          (1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2)⁻¹ * (4 * B) := fun i ↦ by
    have hsp := tsum_modeWeight_le_finite_add_tail hL₁ hL₂ hh 1 K (hdiff_h2 i).1
    have hfin_le : (∑ k ∈ modeBox K, modeWeight L₁ L₂ h 1 k * ‖u N t i k - a t i k‖ ^ 2) ≤
        Wk * (C / ((N : ℝ) + 1) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ?_ (modeWeight_pos 1 k).le
      rw [norm_sub_rev]
      have hd := hmode_dist N t ht i k
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
      rwa [div_pow, Real.sq_sqrt hC] at hsq
    have ht_le := mul_le_mul_of_nonneg_left (hdiff_h2 i).2
      (inv_nonneg.mpr (by positivity :
        (0 : ℝ) ≤ 1 + poincareFreqSq L₁ L₂ h * ((K : ℝ) + 1) ^ 2))
    linarith
  have hfin_lt : 2 * (Wk * (C / ((N : ℝ) + 1) ^ 2)) < ε / 2 := by
    have hN1 : Real.sqrt (4 * Wk * C / ε) < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    have hsq : 4 * Wk * C / ε < ((N : ℝ) + 1) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hN1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul := (div_lt_iff₀ hε).mp hsq
    have hden_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    have h2 : 4 * Wk * C / ((N : ℝ) + 1) ^ 2 < ε :=
      (div_lt_iff₀ hden_pos).mpr (by linarith)
    have hrew : 2 * (Wk * (C / ((N : ℝ) + 1) ^ 2)) =
        (4 * Wk * C / ((N : ℝ) + 1) ^ 2) / 2 := by ring
    linarith
  rw [Fin.sum_univ_two]
  linarith [hi_le 0, hi_le 1]

private lemma peLimit_rhs_cont_and_eq_int {ν₁ ν₂ ν₃ γ L₁ L₂ h δ : ℝ} (hδ : 0 < δ)
    {a₀ : Fin 2 → Mode3 → ℂ} {u : ℕ → ℝ → Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 2 → Mode3 → ℂ}
    (ha_lim : ∀ t ∈ Icc 0 δ, ∀ i k, Tendsto (fun N ↦ u N t i k) atTop (𝓝 (a t i k)))
    (hrhs_unif : ∀ i k, TendstoUniformlyOn
      (fun N s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k)
      (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k) atTop (Icc 0 δ))
    (hu_rhs_cont : ∀ (i : Fin 2) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ContinuousOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k) (Icc 0 δ))
    (hu_eq_int : ∀ (t : ℝ), t ∈ Icc 0 δ → ∀ (i : Fin 2) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      u N t i k = a₀ i k + ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k) :
    (∀ i k, ContinuousOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k) (Icc 0 δ)) ∧
      ∀ t ∈ Icc 0 δ, ∀ i k,
        a t i k = a₀ i k + ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k := by
  have hrhs_cont : ∀ i k,
      ContinuousOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k) (Icc 0 δ) := by
    intro i k
    obtain ⟨N₀, hN₀⟩ := hu_rhs_cont i k
    exact (hrhs_unif i k).continuousOn (eventually_atTop.mpr ⟨N₀, hN₀⟩).frequently
  refine ⟨hrhs_cont, fun t ht i k ↦ ?_⟩
  obtain ⟨Nc, hNc⟩ := hu_rhs_cont i k
  obtain ⟨Ne, hNe⟩ := hu_eq_int t ht i k
  have hint_lim : Tendsto (fun N ↦ a₀ i k +
      ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k) atTop
      (𝓝 (a₀ i k + ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k)) := by
    refine tendsto_const_nhds.add ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (δ + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp (hrhs_unif i k)) (ε / (δ + 1)) hε')
    refine ⟨max Nc N₁, fun N hN ↦ ?_⟩
    have hintN : IntegrableOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k)
        (Ioo 0 t) volume :=
      (hNc N ((le_max_left _ _).trans hN)).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    have hintA : IntegrableOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k)
        (Ioo 0 t) volume :=
      (hrhs_cont i k).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    rw [dist_eq_norm, ← integral_sub hintN hintA]
    calc ‖∫ s in Ioo 0 t, (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k -
            peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k)‖
        ≤ ∫ s in Ioo 0 t, ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k -
            peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo 0 t, (ε / (δ + 1)) := by
          refine setIntegral_mono_on (hintN.sub hintA).norm
            (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo
            fun s hs ↦ ?_
          have hlt := hN₁ N ((le_max_right _ _).trans hN) s ⟨hs.1.le, hs.2.le.trans ht.2⟩
          rw [dist_eq_norm, norm_sub_rev] at hlt
          exact hlt.le
      _ = t * (ε / (δ + 1)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal ht.1, smul_eq_mul]
      _ ≤ δ * (ε / (δ + 1)) := mul_le_mul_of_nonneg_right ht.2 hε'.le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < δ + 1)]
          nlinarith
  have hev_eq : ∀ᶠ N in atTop, u N t i k = a₀ i k +
      ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k :=
    eventually_atTop.mpr ⟨Ne, hNe⟩
  exact tendsto_nhds_unique (ha_lim t ht i k) (hint_lim.congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- Constructive local existence of a spectral $H^3 / H^4$ strong solution of the 3D viscous
periodic primitive equations on `[0, peLocalStep ν₁ ν₂ ν₃ L₁ L₂ h M]`. -/
public theorem exists_spectralPELocalSol {ν₁ ν₂ ν₃ γ L₁ L₂ h M : ℝ}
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
    ∃ a : ℝ → Fin 2 → Mode3 → ℂ,
      IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h δ a₀ a ∧
      ∀ t ∈ Icc 0 δ,
        (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ 2 * M + 1 := by
  intro δ
  let R : ℝ := Real.sqrt (2 * M + 1)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg (2 * M + 1)
  have hδ_pos : 0 < δ := peLocalStep_pos hν₁ hν₂ hν₃ hM
  let B : ℝ := 2 * M + 1
  have hB_pos : 0 < B := by positivity
  set sol : (N : ℕ) → ℝ → PEState N := fun N ↦
    peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ) (L₁ := L₁) (L₂ := L₂)
      (R := R) hh hR_nn N a₀ with hsol_def
  let u : ℕ → ℝ → Fin 2 → Mode3 → ℂ := fun N t ↦ peEmbed N (sol N t)
  have hsol_cont : ∀ N, Continuous (sol N) := fun N ↦
    continuous_peGalerkinSol (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (L₁ := L₁) (L₂ := L₂) (R := R) hh hR_nn N a₀
  have hu_cont : ∀ N i k, Continuous (fun t ↦ u N t i k) := fun N i k ↦ by
    by_cases hk : k ∈ modeBox N
    · let kN : ModeBoxSub N := ⟨k, hk⟩
      have heq : (fun t ↦ u N t i k) = fun t ↦ sol N t i kN :=
        funext fun t ↦ peEmbed_apply_of_mem (sol N t) i hk
      rw [heq]; exact (continuous_apply_apply i kN).comp (hsol_cont N)
    · have heq : (fun t ↦ u N t i k) = fun _ ↦ 0 :=
        funext fun t ↦ peEmbed_apply_of_not_mem (sol N t) i hk
      rw [heq]; exact continuous_const
  obtain ⟨C, hC_nn, hCauchy⟩ := peGalerkinSol_l2_cauchy (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hM
    h0_herm h0_even h0_div h0_h3 h0_le
  have hmode_cauchy : ∀ {N M' : ℕ}, N ≤ M' → ∀ t ∈ Icc 0 δ, ∀ i k,
      ‖u M' t i k - u N t i k‖ ≤ Real.sqrt C / ((N : ℝ) + 1) :=
    fun {N M'} hNM' t ht i k ↦ by
      have hsum := hCauchy hNM' t ht
      have hsumm : Summable fun m : Mode3 ↦ ‖u M' t i m - u N t i m‖ ^ 2 :=
        summable_of_ne_finset_zero (s := modeBox M') fun m hm ↦ by
          have hmN : m ∉ modeBox N := fun h ↦ hm (modeBox_mono hNM' h)
          simp [u, hm, hmN]
      have h1 : ‖u M' t i k - u N t i k‖ ^ 2 ≤ ∑' m : Mode3, ‖u M' t i m - u N t i m‖ ^ 2 :=
        hsumm.le_tsum k fun _ _ ↦ sq_nonneg _
      have h2 : (∑' m : Mode3, ‖u M' t i m - u N t i m‖ ^ 2) ≤
          ∑ j : Fin 2, ∑' m : Mode3, ‖u M' t j m - u N t j m‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ∑' m : Mode3, ‖u M' t j m - u N t j m‖ ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hsq : ‖u M' t i k - u N t i k‖ ^ 2 ≤ (Real.sqrt C / ((N : ℝ) + 1)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hC_nn]
        exact (h1.trans h2).trans hsum
      exact le_of_sq_le_sq hsq (by positivity)
  have hcauchy_seq : ∀ t ∈ Icc 0 δ, ∀ i k, CauchySeq (fun N ↦ u N t i k) :=
    fun t ht i k ↦ by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt C / ε)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hbd : ∀ {p q : ℕ}, N₀ ≤ p → p ≤ q → ‖u q t i k - u p t i k‖ < ε :=
        fun {p q} hp hpq ↦ by
          have h1 := hmode_cauchy hpq t ht i k
          have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
          have hlt : Real.sqrt C / ((p : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ hp_pos]
            have hgt : Real.sqrt C / ε < (p : ℝ) + 1 := by
              have : (N₀ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
              linarith
            exact (div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _)
          exact h1.trans_lt hlt
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev]; exact hbd hm hmn
      · exact hbd hn hnm
  let a : ℝ → Fin 2 → Mode3 → ℂ := fun t i k ↦
    if ht : t ∈ Icc 0 δ then (cauchySeq_tendsto_of_complete (hcauchy_seq t ht i k)).choose
    else 0
  have ha_lim : ∀ t ∈ Icc 0 δ, ∀ i k, Tendsto (fun N ↦ u N t i k) atTop (𝓝 (a t i k)) :=
    fun t ht i k ↦ by
      simp only [a, ht, ↓reduceDIte]
      exact (cauchySeq_tendsto_of_complete (hcauchy_seq t ht i k)).choose_spec
  have ha_zero : a 0 = a₀ := by
    ext i k
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    have hev : ∀ᶠ N in atTop, u N 0 i k = a₀ i k := by
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
      dsimp only [u]
      rw [peEmbed_apply_of_mem _ _ hkN]
      change peGalerkinSol hh hR_nn N a₀ 0 i ⟨k, hkN⟩ = a₀ i k
      rw [peGalerkinSol_zero, peTrunc_apply]
    exact tendsto_nhds_unique (ha_lim 0 ⟨le_rfl, hδ_pos.le⟩ i k)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hmode_dist : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i k,
      ‖a t i k - u N t i k‖ ≤ Real.sqrt C / ((N : ℝ) + 1) := fun N t ht i k ↦ by
    have hlim : Tendsto (fun M' ↦ ‖u M' t i k - u N t i k‖) atTop (𝓝 ‖a t i k - u N t i k‖) :=
      ((ha_lim t ht i k).sub_const _).norm
    exact le_of_tendsto hlim
      (eventually_atTop.mpr ⟨N, fun M' hNM' ↦ hmode_cauchy hNM' t ht i k⟩)
  have ha_unif : ∀ i k,
      TendstoUniformlyOn (fun N t ↦ u N t i k) (fun t ↦ a t i k) atTop (Icc 0 δ) := by
    intro i k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt C / ε)
    refine eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hmode_dist N t ht i k
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlt : Real.sqrt C / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hN_pos]
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      have hgt : Real.sqrt C / ε < (N : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _)
    exact h1.trans_lt hlt
  have ha_cont : ∀ i k, ContinuousOn (fun t ↦ a t i k) (Icc 0 δ) := fun i k ↦
    (ha_unif i k).continuousOn
      (Eventually.of_forall fun N ↦ (hu_cont N i k).continuousOn).frequently
  have ha_herm : ∀ t ∈ Icc 0 δ, ∀ i k, a t i (-k) = starRingEnd ℂ (a t i k) :=
    fun t ht i k ↦ by
      have h1 : Tendsto (fun N ↦ u N t i (-k)) atTop (𝓝 (a t i (-k))) := ha_lim t ht i (-k)
      have h2 : Tendsto (fun N ↦ starRingEnd ℂ (u N t i k)) atTop
          (𝓝 (starRingEnd ℂ (a t i k))) :=
        Complex.continuous_conj.continuousAt.tendsto.comp (ha_lim t ht i k)
      have heq : (fun N ↦ u N t i (-k)) = fun N ↦ starRingEnd ℂ (u N t i k) := funext fun N ↦
        (peGalerkinSol_symmetries (γ := γ) (R := R) hh hR_nn N h0_herm h0_even h0_div t).1 i k
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
  have ha_even : ∀ t ∈ Icc 0 δ, ∀ i k, a t i (modeVertReflect k) = a t i k :=
    fun t ht i k ↦ by
      have h1 := ha_lim t ht i (modeVertReflect k)
      have heq : (fun N ↦ u N t i (modeVertReflect k)) = fun N ↦ u N t i k := funext fun N ↦
        (peGalerkinSol_symmetries (γ := γ) (R := R) hh hR_nn N
          h0_herm h0_even h0_div t).2.1 i k
      rw [heq] at h1
      exact tendsto_nhds_unique h1 (ha_lim t ht i k)
  have ha_div : ∀ t ∈ Icc 0 δ, ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k = 0 := by
    intro t ht k hk
    have hlim : Tendsto (fun N ↦ (modeFreq L₁ L₂ h k 0 : ℂ) * u N t 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * u N t 1 k) atTop
        (𝓝 ((modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k)) :=
      ((ha_lim t ht 0 k).const_mul _).add ((ha_lim t ht 1 k).const_mul _)
    have hzero : (fun N ↦ (modeFreq L₁ L₂ h k 0 : ℂ) * u N t 0 k +
        (modeFreq L₁ L₂ h k 1 : ℂ) * u N t 1 k) = fun _ ↦ 0 := funext fun N ↦
      (peGalerkinSol_symmetries (γ := γ) (R := R) hh hR_nn N
        h0_herm h0_even h0_div t).2.2 k hk
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hu_bounds : ∀ N, (∀ t ∈ Icc 0 δ, peStateEnergy L₁ L₂ h 3 N (sol N t) ≤ B) ∧
      (∀ t ∈ Icc 0 δ, ballRetract R (sol N t) = sol N t) ∧
      ∫ s in Icc 0 δ, peStateEnergy L₁ L₂ h 4 N (sol N s) ≤
        (δ + (min ν₁ (min ν₂ ν₃))⁻¹) * B := fun N ↦
    peGalerkinSol_uniform_bounds (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hM
      h0_herm h0_even h0_div h0_h3 h0_le N
  have hu_h3 : ∀ N, ∀ t ∈ Icc 0 δ, ∀ i,
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u N t i k‖ ^ 2 := fun N _ _ i ↦
    summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [u, hk]
  have hu_h3_le : ∀ N, ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t i k‖ ^ 2) ≤ B :=
    fun N t ht ↦ by rw [← peStateEnergy_eq_tsum L₁ L₂ h 3 N (sol N t)]; exact (hu_bounds N).1 t ht
  have ha_h3 : ∀ t ∈ Icc 0 δ, ∀ i,
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2 := fun t ht i ↦
    (summable_and_tsum_le_of_tendsto_modes (W := modeWeight L₁ L₂ h 3) (M := B)
      (fun k ↦ (modeWeight_pos 3 k).le) (ha_lim t ht i) (fun N ↦ hu_h3 N t ht i)
      (fun N ↦ (Finset.single_le_sum
        (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u N t j k‖ ^ 2)
        (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        (Finset.mem_univ i)).trans (hu_h3_le N t ht))).1
  have ha_h3_le : ∀ t ∈ Icc 0 δ,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ B := by
    intro t ht
    have hfin : ∀ K : ℕ,
        (∑ i : Fin 2, ∑ k ∈ modeBox K, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) ≤ B :=
      fun K ↦ by
        have hlim : Tendsto (fun N ↦ ∑ i : Fin 2, ∑ k ∈ modeBox K,
            modeWeight L₁ L₂ h 3 k * ‖u N t i k‖ ^ 2) atTop
            (𝓝 (∑ i : Fin 2, ∑ k ∈ modeBox K, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2)) :=
          tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun k _ ↦
            ((ha_lim t ht i k).norm.pow 2).const_mul _
        refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hu_h3_le N t ht)
        exact (hu_h3 N t ht i).sum_le_tsum (modeBox K)
          fun k _ ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
    have hK_lim : Tendsto (fun K ↦ ∑ i : Fin 2, ∑ k ∈ modeBox K,
        modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2) atTop
        (𝓝 (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a t i k‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_sum_modeBox (ha_h3 t ht i)
    exact le_of_tendsto hK_lim (Eventually.of_forall hfin)
  have ha_h4 : ∀ i : Fin 2,
      (∀ᵐ t ∂volume.restrict (Icc 0 δ),
        Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖a t i k‖ ^ 2) ∧
      IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖a t i k‖ ^ 2)
        (Icc 0 δ) volume := by
    intro i
    have hE4_int : ∀ (N : ℕ) (j : Fin 2),
        IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖u N t j k‖ ^ 2)
          (Icc 0 δ) volume := fun N j ↦ by
      have heq : (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖u N t j k‖ ^ 2) =
          fun t ↦ ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 4 k * ‖u N t j k‖ ^ 2 := funext fun t ↦
        tsum_eq_sum_modeBox (N := N) fun k hk ↦ by simp [u, hk]
      rw [heq]
      exact (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((hu_cont N j k).norm.pow 2)).continuousOn.integrableOn_Icc
    have hres := integrableOn_tsum_le_of_tendsto_modes (T := δ)
      (M := (δ + (min ν₁ (min ν₂ ν₃))⁻¹) * B) (W := modeWeight L₁ L₂ h 4)
      (fun k ↦ (modeWeight_pos 4 k).le)
      (a_seq := fun N t k ↦ u N t i k) (a := fun t k ↦ a t i k)
      (fun k ↦ (ha_cont i k).aestronglyMeasurable measurableSet_Icc)
      (fun N k ↦ (hu_cont N i k).continuousOn.aestronglyMeasurable measurableSet_Icc)
      (fun t ht k ↦ ha_lim t ht i k)
      (fun N _ _ ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [u, hk])
      (fun N ↦ hE4_int N i)
      (fun N ↦ by
        have hsum_int : IntegrableOn (fun t ↦ peStateEnergy L₁ L₂ h 4 N (sol N t))
            (Icc 0 δ) volume :=
          IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun j _ ↦ hE4_int N j)
            (fun t _ ↦ (peStateEnergy_eq_tsum L₁ L₂ h 4 N (sol N t)).symm) measurableSet_Icc
        have hmono : (∫ t in Icc 0 δ, ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖u N t i k‖ ^ 2) ≤
            ∫ t in Icc 0 δ, peStateEnergy L₁ L₂ h 4 N (sol N t) := by
          refine setIntegral_mono_on (hE4_int N i) hsum_int measurableSet_Icc fun t _ ↦ ?_
          rw [peStateEnergy_eq_tsum]
          exact Finset.single_le_sum
            (f := fun j ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 4 k * ‖u N t j k‖ ^ 2)
            (fun _ _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 4 k).le (sq_nonneg _))
            (Finset.mem_univ i)
        exact hmono.trans (hu_bounds N).2.2)
    exact ⟨hres.1, hres.2.1⟩
  have hrhs_unif : ∀ i k, TendstoUniformlyOn
      (fun N s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k)
      (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k) atTop (Icc 0 δ) := by
    intro i k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let L_lin : ℝ := anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k + |γ| + 1
    have hL_pos : 0 < L_lin := by
      have := anisoViscCoeff_nonneg hν₁.le hν₂.le hν₃.le L₁ L₂ h k; positivity
    let C_nl : ℝ := 12 * sobolevConst L₁ L₂ h * (1 + h ^ 2) * B + 1
    have hCnl_pos : 0 < C_nl := by
      have := sobolevConst_nonneg L₁ L₂ h; positivity
    let η : ℝ := min ((ε / (8 * L_lin)) ^ 2) ((ε / 8) ^ 2 / C_nl)
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₀, hN₀⟩ := peLimit_diff_h1_unif hL₁ hL₂ hh hB_pos hC_nn
      hmode_dist hu_h3 hu_h3_le ha_h3 ha_h3_le hη_pos
    refine eventually_atTop.mpr ⟨N₀, fun N hN s hs ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact peModalRHS_sub_norm_lt hν₁ hν₂ hν₃ hL₁ hL₂ hh hB_pos hε i k
      (hu_h3 N s hs) (ha_h3 s hs) (hu_h3_le N s hs) (ha_h3_le s hs) (hN₀ N hN s hs)
  have hu_rhs_cont : ∀ (i : Fin 2) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ContinuousOn (fun s ↦ peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k) (Icc 0 δ) := by
    intro i k
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
    have hlipN := (exists_lipschitz_peGalerkinField (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (L₁ := L₁) (L₂ := L₂) (R := R) hh hR_nn N).choose_spec
    let kN : ModeBoxSub N := ⟨k, hkN⟩
    have hcontN : Continuous
        (fun s ↦ peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N (sol N s) i kN) :=
      (continuous_apply_apply i kN).comp (hlipN.continuous.comp (hsol_cont N))
    exact hcontN.continuousOn.congr fun s hs ↦
      (peGalerkinField_eq_peModalRHS ((hu_bounds N).2.1 s hs) i kN).symm
  have hu_eq_int : ∀ (t : ℝ), t ∈ Icc 0 δ → ∀ (i : Fin 2) (k : Mode3), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      u N t i k = a₀ i k + ∫ s in Ioo 0 t, peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u N s) i k := by
    intro t ht i k
    obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
    have h1 := peGalerkinSol_eq_add_integral (ν₁ := ν₁) (ν₂ := ν₂) (ν₃ := ν₃) (γ := γ)
      (L₁ := L₁) (L₂ := L₂) (R := R) hh hR_nn N a₀ i ⟨k, hkN⟩ ht.1
    change sol N t i ⟨k, hkN⟩ = a₀ i k + ∫ s in Ioo 0 t,
      peGalerkinField ν₁ ν₂ ν₃ γ L₁ L₂ h R N (sol N s) i ⟨k, hkN⟩ at h1
    rw [show u N t i k = sol N t i ⟨k, hkN⟩ from peEmbed_apply_of_mem _ _ hkN, h1]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      peGalerkinField_eq_peModalRHS
        ((hu_bounds N).2.1 s ⟨hs.1.le, hs.2.le.trans ht.2⟩) i ⟨k, hkN⟩
  obtain ⟨hrhs_cont, ha_eq_int⟩ :=
    peLimit_rhs_cont_and_eq_int hδ_pos ha_lim hrhs_unif hu_rhs_cont hu_eq_int
  refine ⟨a, ⟨ha_zero, ha_herm, ha_even, ha_div, ha_cont, ha_h3, ⟨B, ha_h3_le⟩, ?_,
    fun i ↦ (ha_h4 i).2, fun i k ↦ (hrhs_cont i k).integrableOn_Icc, ha_eq_int⟩, ha_h3_le⟩
  filter_upwards [(ha_h4 0).1, (ha_h4 1).1] with t ht0 ht1 i
  fin_cases i
  · exact ht0
  · exact ht1

end PELocalExistence

end TauCeti.PDE
