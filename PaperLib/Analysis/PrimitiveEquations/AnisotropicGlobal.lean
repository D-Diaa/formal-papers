module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicBootstrap
public import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall

/-!
# Global Li–Titi Difference Bootstrap and Spectral Flow for 3D $\varepsilon$-Anisotropic NS

This module integrates `anisoDiff_pointwise_bound` via `weighted_tsum_norm_sq_sub_eq` and applies
`liTiti_barrier_bootstrap` to obtain uniform-in-$(\varepsilon, T)$ $O(\varepsilon^2)$ $H^2$
difference energy/dissipation estimates and a uniform $H^2$ a priori bound `≤ M_aniso`, then chains
`exists_spectralAnisoLocalSol` via `IsSpectralAnisoLocalSol.append` into a global spectral
solution on `[0, ∞)` for every `0 < ε < ε₀`.

## Main declarations

* `TauCeti.PDE.anisoLocalSol_liTiti_bootstrap`: global Li–Titi barrier bootstrap yielding uniform
  $O(\varepsilon^2)$ difference energy/dissipation bounds and uniform $H^2$ a priori control.
* `TauCeti.PDE.exists_spectralAnisoGlobalSol`: global spectral $\varepsilon$-anisotropic strong
  solution family for `0 < ε < ε₀` coupled to a global spectral PE solution.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

/-! ### 1. Integrated difference energy inequality and Li–Titi barrier bootstrap -/

section AnisoDiffBootstrap

private lemma anisoDiff_dom_and_D_int {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T M₃ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM₃ : 0 ≤ M₃)
    {u₀ : Fin 2 → Mode3 → ℂ} {u : ℝ → Fin 2 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (hu : IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T u₀ u)
    (hu3_le : ∀ t ∈ Icc 0 T,
      (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u t i k‖ ^ 2) ≤ M₃)
    (hgPE_int : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s i k‖ ^ 2) (Icc 0 T) volume)
    (hdtPE_int : IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
      (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
        ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) i k‖ ^ 2) (Icc 0 T) volume)
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T (peToAniso3 L₁ L₂ h u₀) a) :
    let U : ℝ → Fin 3 → Mode3 → ℂ := fun t i k ↦ a t i k - peToAniso3 L₁ L₂ h (u t) i k
    let b : ℝ → Fin 3 → Mode3 → ℂ := fun s i k ↦
      anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k -
        peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k
    let D : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2
    IntegrableOn D (Icc 0 T) volume ∧
    (∀ i : Fin 3,
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖) ∧
      IntegrableOn (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖)
        (Icc 0 T) volume) := by
  intro U b D
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  let gPE : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
    modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s i k‖ ^ 2
  let dtPE : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
    (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
      ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) i k‖ ^ 2
  let h3a : ℝ → ℝ := fun s ↦ ∑ j : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s j k‖ ^ 2
  have hh3a_int : IntegrableOn h3a (Icc 0 T) volume :=
    integrable_finsetSum _ fun j _ ↦ ha.h3_int j
  obtain ⟨B_raw, hB_raw⟩ := ha.h2_bdd
  let B : ℝ := max B_raw 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  let Ba : ℝ := (ε ^ 2)⁻¹ * B
  have hBa_nn : 0 ≤ Ba := by positivity
  let Bv : ℝ := (1 + h ^ 2) * M₃
  have hBv_nn : 0 ≤ Bv := by positivity
  have heps_lb : ∀ j : Fin 3, ε ^ 2 ≤ epsCompWeight ε j := fun j ↦ by
    fin_cases j
    · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith
    · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith
    · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
  have heps_ub : ∀ j : Fin 3, epsCompWeight ε j ≤ 1 := fun j ↦ by
    fin_cases j
    · change epsCompWeight ε 0 ≤ 1; rw [epsCompWeight_zero]
    · change epsCompWeight ε 1 ≤ 1; rw [epsCompWeight_one]
    · change epsCompWeight ε 2 ≤ 1; rw [epsCompWeight_two]; nlinarith
  have ha2_le : ∀ s ∈ Icc 0 T, ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2) ≤ Ba := fun s hs j ↦ by
    have h1 := Finset.single_le_sum
      (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s m k‖ ^ 2)
      (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      (Finset.mem_univ j)
    have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2 ≤ B :=
      (mul_le_mul_of_nonneg_right (heps_lb j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
        (h1.trans ((hB_raw s hs).trans (le_max_left _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
  have hzero_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs _
    exact hs
  have hgood : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      s ∈ Ioc 0 T ∧ (∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 4 k * ‖u s j k‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hzero_ae, hu.h4_ae] with s hs hne hu4
    exact ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm hne), hs.2⟩, hu4⟩
  have hpe_int_eq := peToAniso3_rhs_int_and_eq_int hu
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hU_cont : ∀ i k, ContinuousOn (fun s ↦ U s i k) (Icc 0 T) := fun i k ↦ by
    refine (ha.cont i k).sub ?_
    have hv_cont : ContinuousOn (fun s ↦ peToAniso3 L₁ L₂ h (u s) i k) (Icc 0 T) :=
      continuousOn_of_eq_add_integral (hpe_int_eq.1 i k)
        (fun t ht ↦ by rw [hu.init]; exact hpe_int_eq.2 t ht i k)
    exact hv_cont
  have hb_int : ∀ i k, IntegrableOn (fun s ↦ b s i k) (Icc 0 T) volume :=
    fun i k ↦ (ha.rhs_int i k).sub (hpe_int_eq.1 i k)
  let C_raw_a : ℝ := 3 * (νmax ^ 2 + γ ^ 2 + 36 * S * Ba)
  let C_raw_v : ℝ := 3 * (νmax ^ 2 + γ ^ 2 + 36 * S * Bv)
  let C_r3 : ℝ := 3 * νmax ^ 2 * h ^ 2 + 72 * S * (1 + h ^ 2) * h ^ 2 * M₃
  let g_dom : ℝ → ℝ := fun s ↦
    (ε ^ 2)⁻¹ * (3 * (C_raw_a * h3a s + 108 * S * Ba ^ 2)) +
      2 * (C_raw_v * (M₃ + h ^ 2 * gPE s) + 108 * S * Bv ^ 2) +
      2 * (C_r3 * gPE s + 3 * h ^ 2 * dtPE s) +
      (h3a s + (M₃ + h ^ 2 * gPE s))
  have hg_dom_int : IntegrableOn g_dom (Icc 0 T) volume := by
    have hconst : ∀ c : ℝ, IntegrableOn (fun _ : ℝ ↦ c) (Icc 0 T) volume :=
      fun c ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hv_sum_int : IntegrableOn (fun s ↦ M₃ + h ^ 2 * gPE s) (Icc 0 T) volume :=
      (hconst M₃).add (hgPE_int.const_mul (h ^ 2))
    refine ((((((hh3a_int.const_mul C_raw_a).add (hconst _)).const_mul 3).const_mul
      ((ε ^ 2)⁻¹)).add
      (((hv_sum_int.const_mul C_raw_v).add (hconst _)).const_mul 2)).add
      (((hgPE_int.const_mul C_r3).add (hdtPE_int.const_mul (3 * h ^ 2))).const_mul 2)).add
      (hh3a_int.add hv_sum_int)
  have hgood_bounds : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (∀ i : Fin 3,
        (Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2) ∧
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2) ≤
          2 * h3a s + 2 * (M₃ + h ^ 2 * gPE s) ∧
        (Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖) ≤ g_dom s) := by
    filter_upwards [hgood] with s ⟨hs_oc, hu4⟩
    have hs_cc : s ∈ Icc 0 T := ⟨hs_oc.1.le, hs_oc.2⟩
    have ha3 := ha.h3_pos s hs_oc
    have hu3 : ∀ j : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u s j k‖ ^ 2 :=
      fun j ↦ summable_modeWeight_mono (by decide : 3 ≤ 4) (hu4 j)
    have hu_g3 : ∀ j : Fin 2, Summable fun k ↦
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s j k‖ ^ 2 := fun j ↦
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le)
          (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 3 k)
          (sq_nonneg _)) (hu4 j)
    let v := peToAniso3 L₁ L₂ h (u s)
    obtain ⟨hv2_h3, hv2_h3_le⟩ := baroclinic_modeWeight_le_grad (L₁ := L₁) (L₂ := L₂) hh 3 hu_g3
    obtain ⟨hv2_h2, hv2_h2_le⟩ := baroclinic_h2_le_h3 hh hu3 (hu3_le s hs_cc)
    have hv3 : ∀ j : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖v j k‖ ^ 2 := fun j ↦ by
      fin_cases j
      · exact hu3 0
      · exact hu3 1
      · exact hv2_h3
    have hv3_sum_le : (∑ j : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖v j k‖ ^ 2) ≤
        M₃ + h ^ 2 * gPE s := by
      rw [Fin.sum_univ_three]
      have h01 := hu3_le s hs_cc
      rw [Fin.sum_univ_two] at h01
      dsimp only [v, peToAniso3_zero, peToAniso3_one, peToAniso3_two, gPE] at hv2_h3_le ⊢
      linarith
    have hv2_le : ∀ j : Fin 3, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖v j k‖ ^ 2) ≤ Bv := by
      have h2_all : (∑' k, modeWeight L₁ L₂ h 2 k * ‖v 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖v 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2) ≤ Bv := hv2_h2_le
      intro j
      have hnn : ∀ m : Fin 3, 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖v m k‖ ^ 2 := fun m ↦
        tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
      fin_cases j
      · change (∑' k, modeWeight L₁ L₂ h 2 k * ‖v 0 k‖ ^ 2) ≤ Bv
        linarith only [h2_all, hnn 1, hnn 2]
      · change (∑' k, modeWeight L₁ L₂ h 2 k * ‖v 1 k‖ ^ 2) ≤ Bv
        linarith only [h2_all, hnn 0, hnn 2]
      · change (∑' k, modeWeight L₁ L₂ h 2 k * ‖v 2 k‖ ^ 2) ≤ Bv
        linarith only [h2_all, hnn 0, hnn 1]
    have hU3 : ∀ i : Fin 3,
        (Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖U s i k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖U s i k‖ ^ 2) ≤
          2 * h3a s + 2 * (M₃ + h ^ 2 * gPE s) := fun i ↦ by
      have hpt : ∀ k, modeWeight L₁ L₂ h 3 k * ‖U s i k‖ ^ 2 ≤
          2 * (modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) +
            2 * (modeWeight L₁ L₂ h 3 k * ‖v i k‖ ^ 2) := fun k ↦ by
        have h1 : ‖a s i k - v i k‖ ^ 2 ≤ 2 * ‖a s i k‖ ^ 2 + 2 * ‖v i k‖ ^ 2 := by
          have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a s i k) (v i k)) 2
          nlinarith only [hn, sq_nonneg (‖a s i k‖ - ‖v i k‖)]
        have hm := mul_le_mul_of_nonneg_left h1
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le
        linarith only [hm]
      have hdom := ((ha3 i).mul_left 2).add ((hv3 i).mul_left 2)
      have hs := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
        hpt hdom
      refine ⟨hs, ?_⟩
      have hle := hs.tsum_le_tsum hpt hdom
      rw [((ha3 i).mul_left 2).tsum_add ((hv3 i).mul_left 2), tsum_mul_left, tsum_mul_left] at hle
      have ha_le : (∑' k, modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) ≤ h3a s :=
        Finset.single_le_sum (f := fun m ↦ ∑' k, modeWeight L₁ L₂ h 3 k * ‖a s m k‖ ^ 2)
          (fun m _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
          (Finset.mem_univ i)
      have hv_le : (∑' k, modeWeight L₁ L₂ h 3 k * ‖v i k‖ ^ 2) ≤ M₃ + h ^ 2 * gPE s :=
        (Finset.single_le_sum (f := fun m ↦ ∑' k, modeWeight L₁ L₂ h 3 k * ‖v m k‖ ^ 2)
          (fun m _ ↦ tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _))
          (Finset.mem_univ i)).trans hv3_sum_le
      linarith only [hle, ha_le, hv_le]
    have hraw_a := fun j ↦ anisoRawTerm_h1_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hBa_nn
      ha3 (ha2_le s hs_cc) j
    have hraw_v := fun j ↦ anisoRawTerm_h1_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hBv_nn
      hv3 hv2_le j
    have hr3 := anisoDiff_res3_h1_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hM₃ hu4 (hu3_le s hs_cc)
    have hraw_v_le : ∀ j : Fin 3,
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v j k‖ ^ 2) ≤
          C_raw_v * (M₃ + h ^ 2 * gPE s) + 108 * S * Bv ^ 2 := fun j ↦ by
      have hC_nn : 0 ≤ C_raw_v := by dsimp only [C_raw_v]; positivity
      have h1 := (hraw_v j).2
      have h2 := mul_le_mul_of_nonneg_left hv3_sum_le hC_nn
      dsimp only [C_raw_v, νmax, S] at h2 ⊢
      linarith only [h1, h2]
    have hba_h1 : ∀ i : Fin 3,
        (Summable fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
          ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2) ≤
          (ε ^ 2)⁻¹ * (3 * (C_raw_a * h3a s + 108 * S * Ba ^ 2)) := fun i ↦ by
      have hpt : ∀ k, modeWeight L₁ L₂ h 1 k *
            ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 ≤
          (ε ^ 2)⁻¹ * ∑ j : Fin 3, modeWeight L₁ L₂ h 1 k *
            ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 := fun k ↦ by
        have hler := leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k
          (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k)
        have h1 : ε ^ 2 * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 ≤
            ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 := by
          have hl1 := mul_le_mul_of_nonneg_right (heps_lb i)
            (sq_nonneg ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖)
          have hl2 := Finset.single_le_sum
            (f := fun j ↦ epsCompWeight ε j *
              ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) j k‖ ^ 2)
            (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i)
          have hr2 : (∑ j : Fin 3, epsCompWeight ε j *
                ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
              ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by
              have hm := mul_le_mul_of_nonneg_right (heps_ub j) (sq_nonneg
                ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖)
              linarith only [hm]
          exact hl1.trans (hl2.trans (hler.trans hr2))
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h2
        have h3 := mul_le_mul_of_nonneg_left h2
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
        rw [mul_left_comm, Finset.mul_sum] at h3
        exact h3
      have hsum_raw : Summable fun k : Mode3 ↦ ∑ j : Fin 3,
          modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 :=
        summable_sum fun j _ ↦ (hraw_a j).1
      have hdom := hsum_raw.mul_left ((ε ^ 2)⁻¹)
      have hs := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
        hpt hdom
      refine ⟨hs, ?_⟩
      have hle := hs.tsum_le_tsum hpt hdom
      rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ (hraw_a j).1] at hle
      have hsum3 : (∑ j : Fin 3, ∑' k, modeWeight L₁ L₂ h 1 k *
            ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
          3 * (C_raw_a * h3a s + 108 * S * Ba ^ 2) := by
        rw [Fin.sum_univ_three]
        dsimp only [C_raw_a, νmax, S, h3a]
        linarith only [(hraw_a 0).2, (hraw_a 1).2, (hraw_a 2).2]
      exact hle.trans (mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr (sq_nonneg ε)))
    have hbu_h1 : ∀ i : Fin 3,
        (Summable fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
          ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k‖ ^ 2) ≤
          2 * (C_raw_v * (M₃ + h ^ 2 * gPE s) + 108 * S * Bv ^ 2) +
            2 * (C_r3 * gPE s + 3 * h ^ 2 * dtPE s) := fun i ↦ by
      have hC_r3_nn : 0 ≤ C_r3 * gPE s + 3 * h ^ 2 * dtPE s := by
        have hg_nn : 0 ≤ gPE s := Finset.sum_nonneg fun m _ ↦
          tsum_nonneg fun k ↦ mul_nonneg
            (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le) (sq_nonneg _)
        have hdt_nn : 0 ≤ dtPE s := Finset.sum_nonneg fun m _ ↦
          tsum_nonneg fun k ↦ by
            split_ifs
            · simp
            · exact mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
        dsimp only [C_r3]; positivity
      have hbu_horiz : ∀ m : Fin 2,
          (Summable fun k ↦ modeWeight L₁ L₂ h 1 k *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) m k‖ ^ 2) ∧
          (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) m k‖ ^ 2) ≤
            2 * (C_raw_v * (M₃ + h ^ 2 * gPE s) + 108 * S * Bv ^ 2) +
              2 * (C_r3 * gPE s + 3 * h ^ 2 * dtPE s) := fun m ↦ by
        have hpt : ∀ k, modeWeight L₁ L₂ h 1 k *
              ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) m k‖ ^ 2 ≤
            modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 0 k‖ ^ 2 +
              modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 1 k‖ ^ 2 := fun k ↦ by
          rw [peModalRHS_eq_leray2D_anisoRawTerm]
          have hler := leray2D_norm_sq_le L₁ L₂ h k
            (fun j : Fin 2 ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v j.castSucc k)
          have h1 : ‖leray2D L₁ L₂ h k
                (fun j : Fin 2 ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v j.castSucc k) m‖ ^ 2 ≤
              ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 0 k‖ ^ 2 +
                ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 1 k‖ ^ 2 := by
            have hsingle := Finset.single_le_sum
              (f := fun j : Fin 2 ↦ ‖leray2D L₁ L₂ h k
                (fun r : Fin 2 ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v r.castSucc k) j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
            have hle' := hsingle.trans hler
            rw [Fin.sum_univ_two] at hle'
            simpa only [Fin.castSucc_zero, Fin.castSucc_one] using hle'
          have hm := mul_le_mul_of_nonneg_left h1
            (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
          linarith only [hm]
        have hs := Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)) hpt
          ((hraw_v 0).1.add (hraw_v 1).1)
        refine ⟨hs, ?_⟩
        have hle := hs.tsum_le_tsum hpt ((hraw_v 0).1.add (hraw_v 1).1)
        rw [(hraw_v 0).1.tsum_add (hraw_v 1).1] at hle
        linarith only [hle, hraw_v_le 0, hraw_v_le 1, hC_r3_nn]
      fin_cases i
      · simpa only [Fin.zero_eta, peToAniso3_zero] using hbu_horiz 0
      · simpa only [Fin.mk_one, peToAniso3_one] using hbu_horiz 1
      · change (Summable fun k ↦ modeWeight L₁ L₂ h 1 k *
            ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) 2 k‖ ^ 2) ∧
          (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
            ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) 2 k‖ ^ 2) ≤
            2 * (C_raw_v * (M₃ + h ^ 2 * gPE s) + 108 * S * Bv ^ 2) +
              2 * (C_r3 * gPE s + 3 * h ^ 2 * dtPE s)
        have hpt : ∀ k, modeWeight L₁ L₂ h 1 k *
              ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) 2 k‖ ^ 2 ≤
            2 * (modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 2 k‖ ^ 2) +
              2 * (modeWeight L₁ L₂ h 1 k *
                ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 2 k -
                  baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) k‖ ^ 2) :=
          fun k ↦ by
            simp only [peToAniso3_two]
            set z₁ : ℂ := anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h v 2 k
            set z₂ : ℂ := z₁ - baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) k
            have hrew : baroclinicCoeff L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) k =
                z₁ - z₂ := by dsimp only [z₂]; ring
            rw [hrew]
            have h1 : ‖z₁ - z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
              have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z₁ z₂) 2
              nlinarith only [hn, sq_nonneg (‖z₁‖ - ‖z₂‖)]
            have hm := mul_le_mul_of_nonneg_left h1
              (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
            linarith only [hm]
        have hdom := ((hraw_v 2).1.mul_left 2).add (hr3.1.mul_left 2)
        have hs := Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)) hpt hdom
        refine ⟨hs, ?_⟩
        have hle := hs.tsum_le_tsum hpt hdom
        rw [((hraw_v 2).1.mul_left 2).tsum_add (hr3.1.mul_left 2),
          tsum_mul_left, tsum_mul_left] at hle
        dsimp only [C_r3, νmax, S, gPE, dtPE]
        linarith only [hle, hraw_v_le 2, hr3.2]
    intro i
    have hUg2_s : Summable fun k ↦
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
          (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k)
          (sq_nonneg _)) (hU3 i).1
    have hUg2_le : (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2) ≤
        2 * h3a s + 2 * (M₃ + h ^ 2 * gPE s) :=
      (hUg2_s.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k) (sq_nonneg _)) (hU3 i).1).trans (hU3 i).2
    have hdom_pt : ∀ k, modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖ ≤
        (modeWeight L₁ L₂ h 1 k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 +
          modeWeight L₁ L₂ h 1 k *
            ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k‖ ^ 2) +
        (1 / 2 : ℝ) * (modeWeight L₁ L₂ h 3 k * ‖U s i k‖ ^ 2) := fun k ↦ by
      have hw_sq : modeWeight L₁ L₂ h 2 k ^ 2 =
          modeWeight L₁ L₂ h 1 k * modeWeight L₁ L₂ h 3 k := by
        simp only [modeWeight_def]; ring
      have hb_sq : ‖b s i k‖ ^ 2 ≤
          2 * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 +
            2 * ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k‖ ^ 2 := by
        have hn := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k)
            (peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k)) 2
        nlinarith only [hn, sq_nonneg (‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ -
          ‖peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k‖)]
      have hw1_nn : 0 ≤ modeWeight L₁ L₂ h 1 k := (modeWeight_pos 1 k).le
      have hw3_nn : 0 ≤ modeWeight L₁ L₂ h 3 k := (modeWeight_pos 3 k).le
      have ham : modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖ ≤
          (1 / 2 : ℝ) * (modeWeight L₁ L₂ h 1 k * ‖b s i k‖ ^ 2 +
            modeWeight L₁ L₂ h 3 k * ‖U s i k‖ ^ 2) := by
        have hsq := sq_nonneg (Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖b s i k‖ -
          Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖U s i k‖)
        have hprod : Real.sqrt (modeWeight L₁ L₂ h 1 k) * Real.sqrt (modeWeight L₁ L₂ h 3 k) =
            modeWeight L₁ L₂ h 2 k := by
          rw [← Real.sqrt_mul hw1_nn, ← hw_sq, Real.sqrt_sq (modeWeight_pos 2 k).le]
        have hs1 : (Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖b s i k‖) ^ 2 =
            modeWeight L₁ L₂ h 1 k * ‖b s i k‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hw1_nn]
        have hs3 : (Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖U s i k‖) ^ 2 =
            modeWeight L₁ L₂ h 3 k * ‖U s i k‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hw3_nn]
        have hcross : (Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖b s i k‖ -
              Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖U s i k‖) ^ 2 =
            modeWeight L₁ L₂ h 1 k * ‖b s i k‖ ^ 2 + modeWeight L₁ L₂ h 3 k * ‖U s i k‖ ^ 2 -
              2 * (modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖) := by
          linear_combination hs1 + hs3 - 2 * ‖b s i k‖ * ‖U s i k‖ * hprod
        linarith only [hsq, hcross]
      have hmul_b := mul_le_mul_of_nonneg_left hb_sq hw1_nn
      linarith only [ham, hmul_b]
    have hdom_s := ((hba_h1 i).1.add (hbu_h1 i).1).add ((hU3 i).1.mul_left (1 / 2))
    have hs_dom := Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeWeight_pos 2 k).le (norm_nonneg _)) (norm_nonneg _))
      hdom_pt hdom_s
    refine ⟨hUg2_s, hUg2_le, hs_dom, ?_⟩
    have hle := hs_dom.tsum_le_tsum hdom_pt hdom_s
    rw [((hba_h1 i).1.add (hbu_h1 i).1).tsum_add ((hU3 i).1.mul_left (1 / 2)),
      (hba_h1 i).1.tsum_add (hbu_h1 i).1, tsum_mul_left] at hle
    dsimp only [g_dom]
    linarith only [hle, (hba_h1 i).2, (hbu_h1 i).2, (hU3 i).2]
  have hD_int : IntegrableOn D (Icc 0 T) volume := by
    refine integrable_finsetSum _ fun i _ ↦ (Integrable.const_mul ?_ (epsCompWeight ε i))
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2)
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_tsum_of_modeBox
        (fun k ↦ (((continuous_norm.pow 2).comp_continuousOn (hU_cont i k)).aestronglyMeasurable
          measurableSet_Icc).const_mul _)
        (hgood_bounds.mono fun s hs ↦ (hs i).1)
    have hbound_int : IntegrableOn (fun s ↦ 2 * h3a s + 2 * (M₃ + h ^ 2 * gPE s))
        (Icc 0 T) volume :=
      (hh3a_int.const_mul 2).add
        (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
          (hgPE_int.const_mul (h ^ 2))).const_mul 2)
    refine Integrable.mono' hbound_int hmeas ?_
    filter_upwards [hgood_bounds] with s hs
    rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg
      (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le) (sq_nonneg _))]
    exact (hs i).2.1
  refine ⟨hD_int, fun i ↦ ⟨hgood_bounds.mono fun s hs ↦ (hs i).2.2.1, ?_⟩⟩
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖)
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_tsum_of_modeBox
      (fun k ↦ (((hb_int i k).aestronglyMeasurable.norm.const_mul _).mul
        ((continuous_norm.comp_continuousOn (hU_cont i k)).aestronglyMeasurable
          measurableSet_Icc)))
      (hgood_bounds.mono fun s hs ↦ (hs i).2.2.1)
  refine Integrable.mono' hg_dom_int hmeas ?_
  filter_upwards [hgood_bounds] with s hs
  rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg
    (mul_nonneg (modeWeight_pos 2 k).le (norm_nonneg _)) (norm_nonneg _))]
  exact (hs i).2.2.2

/-- Global Li–Titi barrier bootstrap: produces uniform-in-$(\varepsilon, T)$ constants
`0 < ε₀ ≤ 1`, `κ_spec ≥ 0`, and `M_aniso ≥ (1 + h²) M₃` such that any spectral local solution of
the 3D $\varepsilon$-anisotropic Navier–Stokes system with `0 < ε < ε₀` starting from
`peToAniso3 L₁ L₂ h u₀` obeys the $O(\varepsilon^2)$ $H^2$ difference energy/dissipation estimate
and the uniform $H^2$ bound `≤ M_aniso` on `[0, T]`. -/
theorem anisoLocalSol_liTiti_bootstrap {ν₁ ν₂ ν₃ γ L₁ L₂ h M₃ C_glob : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hM₃ : 0 ≤ M₃) (hC_glob : 0 ≤ C_glob) :
    ∃ (ε₀ κ_spec M_aniso : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 ≤ κ_spec ∧ (1 + h ^ 2) * M₃ ≤ M_aniso ∧
      ∀ {ε T : ℝ} {u₀ : Fin 2 → Mode3 → ℂ} {u : ℝ → Fin 2 → Mode3 → ℂ}
        {a : ℝ → Fin 3 → Mode3 → ℂ},
        0 < ε → ε < ε₀ → 0 ≤ T →
        IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T u₀ u →
        (∀ t ∈ Icc 0 T,
          (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u t i k‖ ^ 2) ≤ M₃) →
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s i k‖ ^ 2) (Icc 0 T) volume →
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s i k‖ ^ 2) ≤ C_glob →
        IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) i k‖ ^ 2) (Icc 0 T) volume →
        (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
          (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
            ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) i k‖ ^ 2) ≤ C_glob →
        IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T (peToAniso3 L₁ L₂ h u₀) a →
        let νmin : ℝ := min ν₁ (min ν₂ ν₃)
        let U : ℝ → Fin 3 → Mode3 → ℂ := fun t i k ↦ a t i k - peToAniso3 L₁ L₂ h (u t) i k
        let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2
        let D : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2
        IntegrableOn D (Icc 0 T) volume ∧
        (∀ t ∈ Icc 0 T, E t + (νmin / 2) * ∫ s in Ioo 0 t, D s ≤ κ_spec * ε ^ 2) ∧
        (∀ t ∈ Icc 0 T, (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ M_aniso) := by
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  let C_P : ℝ := 1 + (poincareFreqSq L₁ L₂ h)⁻¹
  let C_a : ℝ := (120 * S * (1 + h ^ 2) +
    4 * C_P * (48 * S * (1 + h ^ 2) + 12 * S * (2 + h ^ 2) * h ^ 2)) / νmin
  let K_nl : ℝ := 12 * Real.sqrt (24 * S * (1 + h ^ 2)) + 1
  let C_b1 : ℝ := (4 / νmin) * C_P *
    (3 * νmax ^ 2 * h ^ 2 + 72 * S * (1 + h ^ 2) * h ^ 2 * M₃)
  let C_b2 : ℝ := (4 / νmin) * C_P * (3 * h ^ 2)
  have hν_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hP_pos : 0 < poincareFreqSq L₁ L₂ h := poincareFreqSq_pos hL₁ hL₂ hh
  have hCP_pos : 0 < C_P := by positivity
  have hCa_nn : 0 ≤ C_a := by dsimp only [C_a]; positivity
  have hK_pos : 0 < K_nl := by dsimp only [K_nl]; positivity
  have hCb1_nn : 0 ≤ C_b1 := by dsimp only [C_b1]; positivity
  have hCb2_nn : 0 ≤ C_b2 := by dsimp only [C_b2]; positivity
  let A_tot : ℝ := C_a * C_glob
  let B_tot : ℝ := (C_b1 + C_b2) * C_glob
  let κ_spec : ℝ := B_tot * Real.exp A_tot
  let R : ℝ := (νmin / (2 * K_nl)) ^ 2
  let ε₀ : ℝ := min 1 (Real.sqrt (R / (2 * (κ_spec + 1))))
  let M_aniso : ℝ := 2 * κ_spec + 2 * (1 + h ^ 2) * M₃
  have hκ_nn : 0 ≤ κ_spec := by dsimp only [κ_spec, B_tot]; positivity
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hM_ge : (1 + h ^ 2) * M₃ ≤ M_aniso := by
    dsimp only [M_aniso]; nlinarith [sq_nonneg h]
  refine ⟨ε₀, κ_spec, M_aniso, hε₀_pos, hε₀_le1, hκ_nn, hM_ge, ?_⟩
  intro ε T u₀ u a hε0 hε_lt hT hu hu3_le hgPE_int hgPE_le hdtPE_int hdtPE_le ha
  have hε1 : ε ≤ 1 := (hε_lt.trans_le hε₀_le1).le
  let U : ℝ → Fin 3 → Mode3 → ℂ := fun t i k ↦ a t i k - peToAniso3 L₁ L₂ h (u t) i k
  let b : ℝ → Fin 3 → Mode3 → ℂ := fun s i k ↦
    anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k -
      peToAniso3 L₁ L₂ h (peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s)) i k
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2
  let D : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2
  let gPE : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
    modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s i k‖ ^ 2
  let dtPE : ℝ → ℝ := fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
    (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
      ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) i k‖ ^ 2
  obtain ⟨hD_int, hdom_all⟩ := anisoDiff_dom_and_D_int hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM₃
    hu hu3_le hgPE_int hdtPE_int ha
  have hpe_int_eq := peToAniso3_rhs_int_and_eq_int hu
  have hU_h2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2 := fun t ht i ↦ by
    obtain ⟨hv2_h2, _⟩ := baroclinic_h2_le_h3 hh (hu.h3 t ht) (hu3_le t ht)
    have hv_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2 := by
      fin_cases i
      · exact summable_modeWeight_mono (by decide : 2 ≤ 3) (hu.h3 t ht 0)
      · exact summable_modeWeight_mono (by decide : 2 ≤ 3) (hu.h3 t ht 1)
      · exact hv2_h2
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      (fun k ↦ ?_) (((ha.h2 t ht i).mul_left 2).add (hv_h2.mul_left 2))
    have h1 : ‖a t i k - peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2 ≤
        2 * ‖a t i k‖ ^ 2 + 2 * ‖peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2 := by
      have hn := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (a t i k) (peToAniso3 L₁ L₂ h (u t) i k)) 2
      nlinarith only [hn, sq_nonneg (‖a t i k‖ - ‖peToAniso3 L₁ L₂ h (u t) i k‖)]
    have hm := mul_le_mul_of_nonneg_left h1
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    linarith only [hm]
  have hU0 : ∀ i k, U 0 i k = 0 := fun i k ↦ by
    simp only [U, ha.init, hu.init, sub_self]
  have hU_eq : ∀ i k, ∀ t ∈ Icc 0 T, U t i k = U 0 i k + ∫ s in Ioo 0 t, b s i k :=
    fun i k t ht ↦ by
      rw [hU0 i k, zero_add]
      have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      rw [integral_sub ((ha.rhs_int i k).mono_set hsub) ((hpe_int_eq.1 i k).mono_set hsub)]
      dsimp only [U]
      rw [ha.eq_int t ht i k, hpe_int_eq.2 t ht i k]
      ring
  have hcomp_id : ∀ i : Fin 3,
      ContinuousOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2) =
          2 * ∫ s in Ioo 0 t, ∑' k : Mode3,
            modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re := fun i ↦ by
    have hwt := weighted_tsum_norm_sq_sub_eq
      (W := fun k ↦ modeWeight L₁ L₂ h 2 k) (fun k ↦ (modeWeight_pos 2 k).le)
      (a := fun t k ↦ U t i k) (b := fun s k ↦ b s i k)
      (fun t ht ↦ hU_h2 t ht i)
      (fun k ↦ (ha.rhs_int i k).sub (hpe_int_eq.1 i k))
      (hU_eq i) (hdom_all i).1 (hdom_all i).2
    refine ⟨hwt.1, fun t ht ↦ ?_⟩
    have h0 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U 0 i k‖ ^ 2) = 0 := by
      simp [hU0]
    linarith only [hwt.2 t ht, h0]
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hfun : E = fun t ↦ epsCompWeight ε 0 *
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t 0 k‖ ^ 2) +
        epsCompWeight ε 1 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t 1 k‖ ^ 2) +
        epsCompWeight ε 2 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t 2 k‖ ^ 2) :=
      funext fun t ↦ by dsimp only [E]; rw [Fin.sum_univ_three]
    rw [hfun]
    exact ((continuousOn_const.mul (hcomp_id 0).1).add
      (continuousOn_const.mul (hcomp_id 1).1)).add (continuousOn_const.mul (hcomp_id 2).1)
  have hE0 : E 0 = 0 := by simp [E, hU0]
  have hE_nn : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
  have hD_nn : ∀ t ∈ Icc 0 T, 0 ≤ D t := fun t _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg
        (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le) (sq_nonneg _))
  let a_c : ℝ → ℝ := fun s ↦ C_a * gPE s
  let b_c : ℝ → ℝ := fun s ↦ ε ^ 2 * (C_b1 * gPE s + C_b2 * dtPE s)
  have hgPE_nn : ∀ s, 0 ≤ gPE s := fun s ↦ Finset.sum_nonneg fun i _ ↦
    tsum_nonneg fun k ↦ mul_nonneg
      (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 3 k).le) (sq_nonneg _)
  have hdtPE_nn : ∀ s, 0 ≤ dtPE s := fun s ↦ Finset.sum_nonneg fun i _ ↦
    tsum_nonneg fun k ↦ by
      split_ifs
      · simp
      · exact mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have ha_nn : ∀ s ∈ Icc 0 T, 0 ≤ a_c s := fun s _ ↦ mul_nonneg hCa_nn (hgPE_nn s)
  have hb_nn : ∀ s ∈ Icc 0 T, 0 ≤ b_c s := fun s _ ↦
    mul_nonneg (sq_nonneg ε) (add_nonneg (mul_nonneg hCb1_nn (hgPE_nn s))
      (mul_nonneg hCb2_nn (hdtPE_nn s)))
  have ha_int : IntegrableOn a_c (Icc 0 T) volume := hgPE_int.const_mul C_a
  have hb_int : IntegrableOn b_c (Icc 0 T) volume :=
    ((hgPE_int.const_mul C_b1).add (hdtPE_int.const_mul C_b2)).const_mul (ε ^ 2)
  have ha_int_le : (∫ s in Ioo 0 T, a_c s) ≤ A_tot := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc]
    dsimp only [a_c, A_tot]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgPE_le hCa_nn
  have hb_int_le : (∫ s in Ioo 0 T, b_c s) ≤ κ_spec * ε ^ 2 / Real.exp A_tot := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc]
    dsimp only [b_c, κ_spec, B_tot]
    rw [integral_const_mul, integral_add (hgPE_int.const_mul C_b1) (hdtPE_int.const_mul C_b2),
      integral_const_mul, integral_const_mul, mul_div_right_comm, mul_div_cancel_right₀ _
        (Real.exp_pos A_tot).ne']
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hgPE_le hCb1_nn)
      (mul_le_mul_of_nonneg_left hdtPE_le hCb2_nn)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    linarith only [h2]
  have hprod_le : (∫ s in Ioo 0 T, b_c s) * Real.exp (∫ s in Ioo 0 T, a_c s) ≤ κ_spec * ε ^ 2 := by
    have h1 := mul_le_mul hb_int_le (Real.exp_le_exp.mpr ha_int_le) (Real.exp_pos _).le
      (by positivity)
    rwa [div_mul_cancel₀ _ (Real.exp_pos A_tot).ne'] at h1
  have hsmall : (∫ s in Ioo 0 T, b_c s) * Real.exp (∫ s in Ioo 0 T, a_c s) <
      (νmin / (2 * K_nl)) ^ 2 := by
    have hε_sq : ε ^ 2 < R / (2 * (κ_spec + 1)) := by
      have h1 : ε < Real.sqrt (R / (2 * (κ_spec + 1))) := hε_lt.trans_le (min_le_right _ _)
      have h2 := pow_lt_pow_left₀ h1 hε0.le (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h2
    have h3 : κ_spec * ε ^ 2 < R := by
      have hκ1_pos : 0 < κ_spec + 1 := by linarith only [hκ_nn]
      calc κ_spec * ε ^ 2 ≤ (κ_spec + 1) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only) (sq_nonneg ε)
        _ < (κ_spec + 1) * (R / (2 * (κ_spec + 1))) :=
            mul_lt_mul_of_pos_left hε_sq hκ1_pos
        _ = R / 2 := by field_simp [hκ1_pos.ne']
        _ < R := half_lt_self hR_pos
    exact hprod_le.trans_lt h3
  have hzero_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs _
    exact hs
  have hre_int : ∀ i : Fin 3, IntegrableOn
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re)
      (Icc 0 T) volume := fun i ↦ by
    have hterm : ∀ s k, |modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re| ≤
        modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖ := fun s k ↦ by
      rw [abs_mul, abs_of_nonneg (modeWeight_pos 2 k).le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (modeWeight_pos 2 k).le
      calc |(b s i k * starRingEnd ℂ (U s i k)).re|
          ≤ ‖b s i k * starRingEnd ℂ (U s i k)‖ := Complex.abs_re_le_norm _
        _ = ‖b s i k‖ * ‖U s i k‖ := by rw [norm_mul, RCLike.norm_conj]
    have hsum_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), Summable fun k ↦
        modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re := by
      filter_upwards [(hdom_all i).1] with s hs
      exact Summable.of_norm_bounded hs fun k ↦ by rw [Real.norm_eq_abs]; exact hterm s k
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re)
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_tsum_of_modeBox
        (fun k ↦ (Complex.reCLM.continuous.comp_aestronglyMeasurable
          (((ha.rhs_int i k).sub (hpe_int_eq.1 i k)).aestronglyMeasurable.mul
            (((Complex.conjCLE.continuous.comp_continuousOn
              (continuousOn_of_eq_add_integral ((ha.rhs_int i k).sub (hpe_int_eq.1 i k))
                (hU_eq i k))).aestronglyMeasurable measurableSet_Icc)))).const_mul _)
        hsum_ae
    refine Integrable.mono' (hdom_all i).2 hmeas ?_
    filter_upwards [(hdom_all i).1] with s hs
    have hnorm_s : Summable fun k : Mode3 ↦
        ‖modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs]; exact hterm s k) hs
    exact (norm_tsum_le_tsum_norm hnorm_s).trans
      (hnorm_s.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact hterm s k) hs)
  obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  have hE_bdd : ∀ t ∈ Icc 0 T, E t ≤ ME := fun t ht ↦ by
    have := hME t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (hE_nn t ht)] at this
  have haE_int : IntegrableOn (fun s ↦ a_c s * E s) (Icc 0 T) volume := by
    refine Integrable.mono' (ha_int.norm.const_mul ME)
      (ha_int.aestronglyMeasurable.mul (hE_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, Real.norm_of_nonneg (hE_nn s hs), mul_comm]
    exact mul_le_mul_of_nonneg_right (hE_bdd s hs) (norm_nonneg _)
  have hED_int : IntegrableOn (fun s ↦ K_nl * Real.sqrt (E s) * D s) (Icc 0 T) volume := by
    refine Integrable.mono' (hD_int.norm.const_mul (K_nl * Real.sqrt ME))
      (((continuous_const.mul Real.continuous_sqrt).comp_continuousOn hE_cont
        |>.aestronglyMeasurable measurableSet_Icc).mul hD_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hK_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE_bdd s hs)) hK_pos.le) (norm_nonneg _)
  have hineq : ∀ t ∈ Icc 0 T,
      E t + νmin * ∫ s in Ioo 0 t, D s ≤
        ∫ s in Ioo 0 t, (a_c s * E s + K_nl * Real.sqrt (E s) * D s + b_c s) := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hE_eq : E t = ∫ s in Ioo 0 t, 2 * ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re := by
      dsimp only [E]
      have h1 : (∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2) =
          2 * ∑ i : Fin 3, ∫ s in Ioo 0 t, epsCompWeight ε i *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hcomp_id i).2 t ht, integral_const_mul]; ring
      rw [h1, ← integral_finsetSum _ fun i _ ↦ ((hre_int i).mono_set hsub).const_mul _,
        ← integral_const_mul]
    have hpt_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        (2 * ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re) ≤
        -νmin * D s + (a_c s * E s + K_nl * Real.sqrt (E s) * D s + b_c s) := by
      have hdom0 := ae_restrict_of_ae_restrict_of_subset hsub (hdom_all 0).1
      have hdom1 := ae_restrict_of_ae_restrict_of_subset hsub (hdom_all 1).1
      have hdom2 := ae_restrict_of_ae_restrict_of_subset hsub (hdom_all 2).1
      have hu4_ae := ae_restrict_of_ae_restrict_of_subset hsub hu.h4_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hdom0, hdom1, hdom2, hu4_ae]
        with s hs hd0 hd1 hd2 hu4
      have hs_oc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hsum_i : ∀ i : Fin 3, Summable fun k ↦
          modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re := fun i ↦ by
        have hdi : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖b s i k‖ * ‖U s i k‖ := by
          fin_cases i
          · exact hd0
          · exact hd1
          · exact hd2
        refine Summable.of_norm_bounded hdi fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (modeWeight_pos 2 k).le, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (modeWeight_pos 2 k).le
        calc |(b s i k * starRingEnd ℂ (U s i k)).re|
            ≤ ‖b s i k * starRingEnd ℂ (U s i k)‖ := Complex.abs_re_le_norm _
          _ = ‖b s i k‖ * ‖U s i k‖ := by rw [norm_mul, RCLike.norm_conj]
      have hpt := anisoDiff_pointwise_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 hM₃
        (ha.herm s hs_cc) (ha.odd2 s hs_cc) (ha.div s hs_cc) (ha.h3_pos s hs_oc)
        (hu.herm s hs_cc) (hu.even s hs_cc) (hu.div s hs_cc) hu4 (hu3_le s hs_cc) hsum_i
      linarith only [hpt]
    have hlhs_int : IntegrableOn (fun s ↦ 2 * ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * (b s i k * starRingEnd ℂ (U s i k)).re)
        (Ioo 0 t) volume :=
      (integrable_finsetSum _ fun i _ ↦ ((hre_int i).mono_set hsub).const_mul _).const_mul 2
    have hrhs_int : IntegrableOn (fun s ↦ -νmin * D s +
        (a_c s * E s + K_nl * Real.sqrt (E s) * D s + b_c s)) (Ioo 0 t) volume :=
      ((hD_int.mono_set hsub).const_mul (-νmin)).add
        (((haE_int.mono_set hsub).add (hED_int.mono_set hsub)).add (hb_int.mono_set hsub))
    have hmono := integral_mono_ae hlhs_int hrhs_int hpt_ae
    have hsplit : (∫ s in Ioo 0 t, -νmin * D s +
          (a_c s * E s + K_nl * Real.sqrt (E s) * D s + b_c s)) =
        (-νmin) * (∫ s in Ioo 0 t, D s) +
          ∫ s in Ioo 0 t, a_c s * E s + K_nl * Real.sqrt (E s) * D s + b_c s := by
      have hadd := integral_add ((hD_int.mono_set hsub).const_mul (-νmin))
        (((haE_int.mono_set hsub).add (hED_int.mono_set hsub)).add (hb_int.mono_set hsub))
      have hcm : (∫ s in Ioo 0 t, (-νmin) * D s) = (-νmin) * ∫ s in Ioo 0 t, D s :=
        integral_const_mul (-νmin) D
      simpa only [Pi.add_apply, neg_mul] using hadd.trans (congrArg (· + _) hcm)
    linarith only [hE_eq, hmono, hsplit]
  have hboot := liTiti_barrier_bootstrap hT hν_pos hK_pos hE_cont hE0 hE_nn hD_nn ha_nn hb_nn
    hD_int ha_int hb_int hsmall hineq
  refine ⟨hD_int, fun t ht ↦ (hboot t ht).trans hprod_le, fun t ht ↦ ?_⟩
  have hEt : E t ≤ κ_spec := by
    have hD_int_nn : 0 ≤ (νmin / 2) * ∫ s in Ioo 0 t, D s :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        hD_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have h1 : E t ≤ κ_spec * ε ^ 2 := by
      have hbp := (hboot t ht).trans hprod_le
      linarith only [hbp, hD_int_nn]
    have hε_sq_le : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
    exact h1.trans (by nlinarith only [hκ_nn, hε_sq_le])
  obtain ⟨hv2_h2, hv_h2_le⟩ := baroclinic_h2_le_h3 hh (hu.h3 t ht) (hu3_le t ht)
  have hvt_le : (∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2) ≤
      (1 + h ^ 2) * M₃ := by
    rw [Fin.sum_univ_three]
    simp only [epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two, one_mul,
      peToAniso3_zero, peToAniso3_one, peToAniso3_two]
    have h2_nn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        ‖baroclinicCoeff L₁ L₂ h (u t) k‖ ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
    have hε_sq_le : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
    have h3 : ε ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        ‖baroclinicCoeff L₁ L₂ h (u t) k‖ ^ 2 ≤
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖baroclinicCoeff L₁ L₂ h (u t) k‖ ^ 2 := by
      nlinarith only [hε_sq_le, h2_nn]
    have h01 : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u t 0 k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u t 1 k‖ ^ 2) ≤ M₃ := by
      have hle_i : ∀ i : Fin 2, (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u t i k‖ ^ 2) ≤
          ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u t i k‖ ^ 2 := fun i ↦
        (summable_modeWeight_mono (by decide : 2 ≤ 3) (hu.h3 t ht i)).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_right (modeWeight_mono_order (by decide : 2 ≤ 3) k)
            (sq_nonneg _)) (hu.h3 t ht i)
      have hu3t := hu3_le t ht
      rw [Fin.sum_univ_two] at hu3t
      linarith only [hle_i 0, hle_i 1, hu3t]
    nlinarith only [h01, h3, hv_h2_le]
  have ha_split : (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤
      2 * E t + 2 * (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hv_h2_i : Summable fun k ↦
        modeWeight L₁ L₂ h 2 k * ‖peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2 := by
      fin_cases i
      · exact summable_modeWeight_mono (by decide : 2 ≤ 3) (hu.h3 t ht 0)
      · exact summable_modeWeight_mono (by decide : 2 ≤ 3) (hu.h3 t ht 1)
      · exact hv2_h2
    have hpt : ∀ k, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2 ≤
        2 * (modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2) +
          2 * (modeWeight L₁ L₂ h 2 k * ‖peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2) := fun k ↦ by
      have hrew : a t i k = U t i k + peToAniso3 L₁ L₂ h (u t) i k := by dsimp only [U]; ring
      rw [hrew]
      have h1 : ‖U t i k + peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2 ≤
          2 * ‖U t i k‖ ^ 2 + 2 * ‖peToAniso3 L₁ L₂ h (u t) i k‖ ^ 2 := by
        have hn := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (U t i k) (peToAniso3 L₁ L₂ h (u t) i k)) 2
        nlinarith only [hn, sq_nonneg (‖U t i k‖ - ‖peToAniso3 L₁ L₂ h (u t) i k‖)]
      have hm := mul_le_mul_of_nonneg_left h1
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
      linarith only [hm]
    have hle := (ha.h2 t ht i).tsum_le_tsum hpt
      (((hU_h2 t ht i).mul_left 2).add (hv_h2_i.mul_left 2))
    rw [((hU_h2 t ht i).mul_left 2).tsum_add (hv_h2_i.mul_left 2),
      tsum_mul_left, tsum_mul_left] at hle
    have hm := mul_le_mul_of_nonneg_left hle (epsCompWeight_nonneg ε i)
    linarith only [hm]
  dsimp only [M_aniso]
  linarith only [ha_split, hEt, hvt_le]

end AnisoDiffBootstrap

/-! ### 2. Global spectral chaining on `[0, ∞)` for `0 < ε < ε₀` -/

section SpectralAnisoGlobal

/-- Global spectral existence and uniform-in-$(\varepsilon, T)$ $O(\varepsilon^2)$ $H^2$ difference
bounds for the 3D $\varepsilon$-anisotropic periodic Navier–Stokes system coupled to a global
spectral periodic primitive-equation solution `u`. -/
theorem exists_spectralAnisoGlobalSol {ν₁ ν₂ ν₃ γ L₁ L₂ h M₃ C_glob : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hM₃ : 0 ≤ M₃) (hC_glob : 0 ≤ C_glob)
    {u₀ : Fin 2 → Mode3 → ℂ} {u : ℝ → Fin 2 → Mode3 → ℂ}
    (hu_glob : ∀ T : ℝ, 0 ≤ T →
      IsSpectralPELocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h T u₀ u ∧
      (∀ t ∈ Icc 0 T,
        (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u t i k‖ ^ 2) ≤ M₃) ∧
      IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s i k‖ ^ 2) (Icc 0 T) volume ∧
      (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖u s i k‖ ^ 2) ≤ C_glob ∧
      IntegrableOn (fun s ↦ ∑ i : Fin 2, ∑' k : Mode3,
        (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) i k‖ ^ 2) (Icc 0 T) volume ∧
      (∫ s in Icc 0 T, ∑ i : Fin 2, ∑' k : Mode3,
        (if k = 0 then (0 : ℝ) else modeWeight L₁ L₂ h 2 k) *
          ‖peModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h (u s) i k‖ ^ 2) ≤ C_glob) :
    ∃ (ε₀ κ_spec M_aniso : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 ≤ κ_spec ∧ 0 ≤ M_aniso ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ a : ℝ → Fin 3 → Mode3 → ℂ,
          ∀ T : ℝ, 0 ≤ T →
            let νmin : ℝ := min ν₁ (min ν₂ ν₃)
            let U : ℝ → Fin 3 → Mode3 → ℂ := fun t i k ↦ a t i k - peToAniso3 L₁ L₂ h (u t) i k
            let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖U t i k‖ ^ 2
            let D : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖U s i k‖ ^ 2
            IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T (peToAniso3 L₁ L₂ h u₀) a ∧
            IntegrableOn D (Icc 0 T) volume ∧
            (∀ t ∈ Icc 0 T, E t + (νmin / 2) * ∫ s in Ioo 0 t, D s ≤ κ_spec * ε ^ 2) ∧
            (∀ t ∈ Icc 0 T, (∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ M_aniso) := by
  obtain ⟨ε₀, κ_spec, M_aniso, hε₀_pos, hε₀_le1, hκ_nn, hM_ge, hboot⟩ :=
    anisoLocalSol_liTiti_bootstrap (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hM₃ hC_glob
  have hM_nn : 0 ≤ M_aniso := le_trans (by positivity) hM_ge
  refine ⟨ε₀, κ_spec, M_aniso, hε₀_pos, hε₀_le1, hκ_nn, hM_nn, fun ε hε0 hε_lt ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε_lt.trans_le hε₀_le1).le
  let a₀ : Fin 3 → Mode3 → ℂ := peToAniso3 L₁ L₂ h u₀
  have hu0 := (hu_glob 0 le_rfl).1
  have hu0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  have hu0_herm : ∀ i k, u₀ i (-k) = starRingEnd ℂ (u₀ i k) := by
    rw [← hu0.init]; exact hu0.herm 0 hu0_mem
  have hu0_even : ∀ i k, u₀ i (modeVertReflect k) = u₀ i k := by
    rw [← hu0.init]; exact hu0.even 0 hu0_mem
  have hu0_div : ∀ k : Mode3, k 2 = 0 →
      (modeFreq L₁ L₂ h k 0 : ℂ) * u₀ 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * u₀ 1 k = 0 := by
    rw [← hu0.init]; exact hu0.div 0 hu0_mem
  have hu0_h3 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖u₀ i k‖ ^ 2 := by
    rw [← hu0.init]; exact hu0.h3 0 hu0_mem
  have hu0_le : (∑ i : Fin 2, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖u₀ i k‖ ^ 2) ≤ M₃ := by
    rw [← hu0.init]; exact (hu_glob 0 le_rfl).2.1 0 hu0_mem
  obtain ⟨ha0_2_h2, _⟩ := baroclinic_h2_le_h3 hh hu0_h3 hu0_le
  have ha0_h2 : ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2 := fun i ↦ by
    fin_cases i
    · exact summable_modeWeight_mono (by decide : 2 ≤ 3) (hu0_h3 0)
    · exact summable_modeWeight_mono (by decide : 2 ≤ 3) (hu0_h3 1)
    · exact ha0_2_h2
  let δ : ℝ := anisoLocalStep ν₁ ν₂ ν₃ L₁ L₂ h ε M_aniso
  have hδ_pos : 0 < δ := anisoLocalStep_pos hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hM_nn
  let P : ℕ → (ℝ → Fin 3 → Mode3 → ℂ) → Prop := fun n a ↦
    IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε ((n : ℝ) * δ) a₀ a
  have hbase : P 0 (fun _ ↦ a₀) := by
    dsimp only [P]; rw [Nat.cast_zero, zero_mul]
    exact isSpectralAnisoLocalSol_zero
      (peToAniso3_herm hu0_herm) (peToAniso3_even0 hu0_even)
      (peToAniso3_even1 hu0_even) (peToAniso3_odd2 hu0_even)
      (peToAniso3_div hh hu0_div) ha0_h2
  have hstep : ∀ (n : ℕ) (a : ℝ → Fin 3 → Mode3 → ℂ), P n a →
      ∃ c : ℝ → Fin 3 → Mode3 → ℂ, P (n + 1) c ∧ ∀ t ≤ (n : ℝ) * δ, c t = a t := by
    intro n a ha
    have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ_pos.le
    have hmem : (n : ℝ) * δ ∈ Icc 0 ((n : ℝ) * δ) := ⟨hnδ, le_rfl⟩
    obtain ⟨huT, hu3_le, hgPE_int, hgPE_le, hdtPE_int, hdtPE_le⟩ := hu_glob ((n : ℝ) * δ) hnδ
    have hboot_n := hboot hε0 hε_lt hnδ huT hu3_le hgPE_int hgPE_le hdtPE_int hdtPE_le ha
    have hM_end : (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a ((n : ℝ) * δ) i k‖ ^ 2) ≤ M_aniso :=
      hboot_n.2.2 ((n : ℝ) * δ) hmem
    obtain ⟨b, hb, _, _⟩ := exists_spectralAnisoLocalSol (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
      hM_nn (ha.herm _ hmem) (ha.even0 _ hmem) (ha.even1 _ hmem) (ha.odd2 _ hmem)
      (ha.div _ hmem) (ha.h2 _ hmem) hM_end
    let c : ℝ → Fin 3 → Mode3 → ℂ := fun t ↦ if t ≤ (n : ℝ) * δ then a t else b (t - (n : ℝ) * δ)
    refine ⟨c, ?_, fun t ht ↦ by simp only [c, ht, ↓reduceIte]⟩
    have hsum : (n : ℝ) * δ + δ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    have happ := ha.append hnδ hδ_pos.le hb
    dsimp only [P]
    rwa [← hsum]
  let seq : (n : ℕ) → { a : ℝ → Fin 3 → Mode3 → ℂ // P n a } := fun n ↦
    Nat.rec ⟨fun _ ↦ a₀, hbase⟩
      (fun k ih ↦ ⟨Classical.choose (hstep k ih.1 ih.2),
        (Classical.choose_spec (hstep k ih.1 ih.2)).1⟩) n
  have hseq_succ : ∀ (k : ℕ) (t : ℝ), t ≤ (k : ℝ) * δ →
      (seq (k + 1)).1 t = (seq k).1 t := fun k t ht ↦
    (Classical.choose_spec (hstep k (seq k).1 (seq k).2)).2 t ht
  have hseq_mono : ∀ {m n : ℕ}, m ≤ n → ∀ t ≤ (m : ℝ) * δ,
      (seq n).1 t = (seq m).1 t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have htk : t ≤ (k : ℝ) * δ := ht.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hmk) hδ_pos.le)
      rw [hseq_succ k t htk, ih t ht]
  let a : ℝ → Fin 3 → Mode3 → ℂ := fun t ↦ (seq (Nat.floor (max t 0 / δ) + 1)).1 t
  have ha_eq : ∀ (n : ℕ) (t : ℝ), t ≤ (n : ℝ) * δ → a t = (seq n).1 t := by
    intro n t ht
    let m : ℕ := Nat.floor (max t 0 / δ) + 1
    change (seq m).1 t = (seq n).1 t
    rcases le_total m n with hmn | hnm
    · have hlt : max t 0 / δ < (m : ℝ) := by
        dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
      have htm : t ≤ (m : ℝ) * δ := (le_max_left t 0).trans ((div_lt_iff₀ hδ_pos).mp hlt).le
      exact (hseq_mono hmn t htm).symm
    · exact hseq_mono hnm t ht
  refine ⟨a, fun T hT ↦ ?_⟩
  let n : ℕ := Nat.ceil (T / δ)
  have hTn : T ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (T / δ))
  have hsol_n : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ (seq n).1 :=
    (seq n).2.restrict_le hTn
  have hsol : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a :=
    hsol_n.congr hT fun t ht ↦ ha_eq n t (ht.2.trans hTn)
  obtain ⟨huT, hu3_le, hgPE_int, hgPE_le, hdtPE_int, hdtPE_le⟩ := hu_glob T hT
  exact ⟨hsol, hboot hε0 hε_lt hT huT hu3_le hgPE_int hgPE_le hdtPE_int hdtPE_le hsol⟩

end SpectralAnisoGlobal

end TauCeti.PDE

end

end


