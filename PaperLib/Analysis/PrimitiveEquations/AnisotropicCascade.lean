module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicGradBounds

/-!
# Four-Stage Cao–Titi $u_3$-Regularity Cascade for 3D $\varepsilon$-Anisotropic NS

This module executes the four-stage energy cascade ($L^2 \to \nabla_h \to \partial_z \to H^2$)
built on `AnisotropicRegularity` and `AnisotropicGradBounds`, proving
`anisoLocalSol_h2_bound_of_u3_h3_int`: any spectral local strong solution on `[0, T]`
($0 \le T \le T_{\max}$) with bounded initial $H^2$ energy and
$\int_0^T \|u_3(s)\|_{H^3}^2\,ds \le U_3$ satisfies a uniform $H^2$ bound independent of $T$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology PaperLib.Analysis.PDE
open scoped BigOperators ENNReal

section AnisoCascadeMaster

/-- **Cao–Titi $u_3$-only regularity criterion for 3D $\varepsilon$-anisotropic NS**:
for any `0 < ε ≤ 1`, `Tmax ≥ 0`, `M0 ≥ 0`, `U3 ≥ 0`, there exists a uniform constant `K ≥ 0`
(depending only on `ν₁, ν₂, ν₃, L₁, L₂, h, ε, Tmax, M0, U3` and independent of `T` and `a`) such
that every `IsSpectralAnisoLocalSol` on `[0, T]` (`0 ≤ T ≤ Tmax`) with initial `H^2` energy `≤ M0`
and `∫_0^T ‖a s 2‖_{H^3}^2 ds ≤ U3` obeys `E_2(a t) ≤ K` for all `t ∈ [0, T]`. -/
theorem anisoLocalSol_h2_bound_of_u3_h3_int {ν₁ ν₂ ν₃ γ L₁ L₂ h ε Tmax M0 U3 : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM0 : 0 ≤ M0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {T : ℝ} {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ},
        0 ≤ T → T ≤ Tmax →
        IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a →
        (∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2) ≤ M0 →
        (∫ s in Icc 0 T, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s 2 k‖ ^ 2) ≤ U3 →
        ∀ t ∈ Icc 0 T,
          (∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ K := by
  let νmin : ℝ := min ν₁ (min ν₂ ν₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  let vol : ℝ := boxVolume L₁ L₂ h
  let L6 : ℝ := loomisSixConst L₁ L₂ h
  have hνmin : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hvol_nn : 0 ≤ vol := (boxVolume_pos hL₁ hL₂ hh).le
  have hL6_nn : 0 ≤ Real.sqrt L6 := Real.sqrt_nonneg _
  let Kh : ℝ := (M0 + M0 / νmin) * Real.exp (4 * Tmax + 6 * S * U3)
  have hKh_nn : 0 ≤ Kh := by positivity
  let Kz : ℝ := M0 * Real.exp ((3 + νmin) * Tmax + 4 * S * U3 +
    (16 / νmin) * Real.sqrt L6 * vol * (Tmax * Kh + Kh / (2 * νmin)))
  have hKz_nn : 0 ≤ Kz := by positivity
  let C3 : ℝ := νmin⁻¹ * (21 * S + 18 * vol * Real.sqrt L6) * (ε ^ 2)⁻¹
  have hC3_nn : 0 ≤ C3 := by positivity
  let K : ℝ := M0 * Real.exp (νmin * Tmax +
    C3 * (Tmax * (M0 + 2 * (Kh + Kz)) + Kh / (2 * νmin) + Kz / νmin))
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, ?_⟩
  intro T a₀ a hT hT_le ha hM0_le hU3_le
  have hpos_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 < s := by
    have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton 0
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs h0
    exact lt_of_le_of_ne hs.1 (Ne.symm h0)
  have hpos_ae_Ioo : ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ∈ Ioc 0 T := fun {t} ht ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ⟨hs.1, hs.2.le.trans ht.2⟩
  let u3H3 : ℝ → ℝ := fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s 2 k‖ ^ 2
  have hu3_nn : ∀ s, 0 ≤ u3H3 s := fun s ↦
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 3 k).le (sq_nonneg _)
  have hu3_int : IntegrableOn u3H3 (Icc 0 T) volume := ha.h3_int 2
  have hu3_Ioo_le : ∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, u3H3 s) ≤ U3 := fun t ht ↦ by
    have h1 : (∫ s in Ioo 0 t, u3H3 s) ≤ ∫ s in Icc 0 T, u3H3 s :=
      setIntegral_mono_set hu3_int (ae_of_all _ hu3_nn)
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)).eventuallySubset
    exact h1.trans hU3_le
  have hinit_W : ∀ {W : Mode3 → ℝ}, (∀ k, 0 ≤ W k) → (∀ k, W k ≤ modeWeight L₁ L₂ h 2 k) →
      (∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, W k * ‖a 0 i k‖ ^ 2) ≤ M0 := by
    intro W hW0 hW2
    rw [ha.init]
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
      (epsCompWeight_nonneg ε i)).trans hM0_le
    have ha0_h2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a₀ i k‖ ^ 2 := by
      rw [← ha.init]; exact ha.h2 0 ⟨le_rfl, hT⟩ i
    have hsW : Summable fun k : Mode3 ↦ W k * ‖a₀ i k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW0 k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hW2 k) (sq_nonneg _)) ha0_h2
    exact hsW.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hW2 k) (sq_nonneg _)) ha0_h2
  -- Stage 0: L² energy and dissipation bound
  let E0 : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, ‖a t i k‖ ^ 2
  let D0 : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  have hW0_id := anisoLocalSol_weighted_energy_id (W := fun _ ↦ (1 : ℝ)) (C_W := 1)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 zero_le_one (fun _ ↦ zero_le_one)
    (fun k ↦ by
      rw [one_mul, modeWeight_def]
      nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) ha
  have hE0_nn : ∀ t, 0 ≤ E0 t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hD0_nn : ∀ s, 0 ≤ D0 s := fun s ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
  have hE0_0 : E0 0 ≤ M0 := by
    simpa only [one_mul] using hinit_W (W := fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun k ↦ by
      rw [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k])
  have hStage0 : ∀ t ∈ Icc 0 T, E0 t + 2 * νmin * (∫ s in Ioo 0 t, D0 s) ≤ M0 := by
    intro t ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hid := hW0_id.2.2.2.1 t ht
    simp only [one_mul] at hid
    have hF_le : (2 * ∫ s in Ioo 0 t, ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
            starRingEnd ℂ (a s i k)).re) ≤
        -(2 * νmin) * ∫ s in Ioo 0 t, D0 s := by
      rw [← integral_const_mul, ← integral_const_mul]
      have hI1 : IntegrableOn (fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
            starRingEnd ℂ (a s i k)).re) (Ioo 0 t) volume := by
        simpa only [one_mul] using hW0_id.2.2.1.mono_set hsub
      have hI2 : IntegrableOn D0 (Ioo 0 t) volume := by
        simpa only [one_mul] using hW0_id.2.1.mono_set hsub
      refine setIntegral_mono_ae_restrict (hI1.const_mul 2) (hI2.const_mul (-(2 * νmin))) ?_
      filter_upwards [hpos_ae_Ioo ht] with s hs
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hpw := hW0_id.2.2.2.2 s hs
      simp only [one_mul] at hpw
      have hconv0 : ∀ i : Fin 3,
          (∑' k : Mode3, (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
            starRingEnd ℂ (a s i k)).re) = 0 := fun i ↦ by
        have ha2s := ha.h2 s hs_cc
        have hl1 : ∀ j : Fin 3, Summable fun k ↦ ‖a s j k‖ :=
          fun j ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha2s j)
        have hl2 : Summable fun k ↦ ‖a s i k‖ ^ 2 := by
          simpa only [modeWeight_def, pow_zero, one_mul] using
            summable_modeWeight_mono (Nat.zero_le 2) (ha2s i)
        have hfreq : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
            (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_two L₁ L₂ h k)
              (sq_nonneg _)) (ha2s i)
        exact tsum_convect3DCoeff_re_mul_conj_eq_zero
          (fun j ↦ ha.herm s hs_cc j.castSucc) (ha.herm s hs_cc 2) (ha.div s hs_cc)
          (fun j ↦ hl1 j.castSucc) (hl1 2) hl2 hfreq
      simp_rw [hconv0, mul_zero, Finset.sum_const_zero, mul_zero, sub_zero] at hpw
      dsimp only [D0]; linarith only [hpw]
    dsimp only [E0] at hE0_0 ⊢; linarith only [hid, hF_le, hE0_0]
  have hE0_le : ∀ t ∈ Icc 0 T, E0 t ≤ M0 := fun t ht ↦ by
    have hnn : 0 ≤ 2 * νmin * ∫ s in Ioo 0 t, D0 s :=
      mul_nonneg (by positivity) (integral_nonneg fun s ↦ hD0_nn s)
    linarith only [hStage0 t ht, hnn]
  have hD0_int_le : ∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, D0 s) ≤ M0 / (2 * νmin) := fun t ht ↦ by
    have h1 : 2 * νmin * (∫ s in Ioo 0 t, D0 s) ≤ M0 := by linarith only [hStage0 t ht, hE0_nn t]
    exact (le_div_iff₀' (by positivity : 0 < 2 * νmin)).mpr h1
  have hD0_int : IntegrableOn D0 (Icc 0 T) volume := by simpa only [one_mul] using hW0_id.2.1
  -- Stage 1: Horizontal gradient Eh + 2 νmin ∫ Dh ≤ Kh
  let Eh : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * ‖a t i k‖ ^ 2
  let Dh : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  have hWh_id := anisoLocalSol_weighted_energy_id (W := anisoHorizFreqSq L₁ L₂ h) (C_W := 1)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 zero_le_one (anisoHorizFreqSq_nonneg L₁ L₂ h)
    (fun k ↦ by rw [one_mul]; exact anisoHorizFreqSq_le_modeWeight_two L₁ L₂ h k) ha
  have hEh_nn : ∀ t, 0 ≤ Eh t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (sq_nonneg _))
  have hDh_nn : ∀ s, 0 ≤ Dh s := fun s ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg
        (mul_nonneg (anisoHorizFreqSq_nonneg L₁ L₂ h k) (modeFreqSq_nonneg k)) (sq_nonneg _))
  have hEh_0 : Eh 0 ≤ M0 :=
    hinit_W (anisoHorizFreqSq_nonneg L₁ L₂ h) (anisoHorizFreqSq_le_modeWeight_two L₁ L₂ h)
  obtain ⟨MEh, hMEh⟩ := isCompact_Icc.exists_bound_of_continuousOn hWh_id.1
  have hEh_bdd : ∀ t ∈ Icc 0 T, Eh t ≤ MEh := fun t ht ↦ by
    have := hMEh t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (hEh_nn t)] at this
  let a1 : ℝ → ℝ := fun s ↦ 4 + 6 * S * u3H3 s
  let b1 : ℝ → ℝ := fun s ↦ 2 * D0 s
  have ha1_nn : ∀ s ∈ Icc 0 T, 0 ≤ a1 s := fun s _ ↦ by
    dsimp only [a1]; have := hu3_nn s; positivity
  have hb1_nn : ∀ s ∈ Icc 0 T, 0 ≤ b1 s := fun s _ ↦ mul_nonneg zero_le_two (hD0_nn s)
  have ha1_int : IntegrableOn a1 (Icc 0 T) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hu3_int.const_mul (6 * S))
  have hb1_int : IntegrableOn b1 (Icc 0 T) volume := hD0_int.const_mul 2
  have ha1Eh_int : IntegrableOn (fun s ↦ a1 s * Eh s) (Icc 0 T) volume := by
    refine (ha1_int.const_mul (max MEh 0)).mono'
      (ha1_int.aestronglyMeasurable.mul (hWh_id.1.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (ha1_nn s hs) (hEh_nn s)), mul_comm (max MEh 0)]
    exact mul_le_mul_of_nonneg_left ((hEh_bdd s hs).trans (le_max_left _ _)) (ha1_nn s hs)
  have hStage1_ineq : ∀ t ∈ Icc 0 T,
      Eh t + (∫ s in Ioo 0 t, 2 * νmin * Dh s) ≤
        Eh 0 + (∫ s in Ioo 0 t, b1 s) + ∫ s in Ioo 0 t, a1 s * Eh s := by
    intro t ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hid := hWh_id.2.2.2.1 t ht
    have hneg : IntegrableOn (fun s ↦ -(2 * νmin * Dh s)) (Ioo 0 t) volume :=
      ((hWh_id.2.1.mono_set hsub).const_mul (2 * νmin)).neg
    have hnegb : IntegrableOn (fun s ↦ -(2 * νmin * Dh s) + b1 s) (Ioo 0 t) volume :=
      hneg.add (hb1_int.mono_set hsub)
    have hRHS_int : IntegrableOn (fun s ↦ -(2 * νmin * Dh s) + b1 s + a1 s * Eh s)
        (Ioo 0 t) volume := hnegb.add (ha1Eh_int.mono_set hsub)
    have hmono : (2 * ∫ s in Ioo 0 t, ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, anisoHorizFreqSq L₁ L₂ h k *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) ≤
        ∫ s in Ioo 0 t, (-(2 * νmin * Dh s) + b1 s + a1 s * Eh s) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict ((hWh_id.2.2.1.mono_set hsub).const_mul 2) hRHS_int ?_
      filter_upwards [hpos_ae_Ioo ht] with s hs
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hpw := hWh_id.2.2.2.2 s hs
      have hcb := aniso_horizGrad_convect_bound hL₁ hL₂ hh hε0 hε1
        (ha.herm s hs_cc) (ha.div s hs_cc) (ha.h3_pos s hs)
      dsimp only [a1, b1, Eh, Dh, D0, u3H3, S] at hpw hcb ⊢
      linarith only [hpw, hcb]
    rw [integral_add hnegb (ha1Eh_int.mono_set hsub),
      integral_add hneg (hb1_int.mono_set hsub), integral_neg] at hmono
    dsimp only [Eh] at hid ⊢; linarith only [hid, hmono]
  have hStage1_gron := gronwall_integral_with_dissipation hEh_bdd
    (fun s _ ↦ mul_nonneg (by positivity) (hDh_nn s)) ha1_nn hb1_nn ha1_int hb1_int ha1Eh_int
    hStage1_ineq
  have hIoo_le : ∀ {f : ℝ → ℝ} {C : ℝ}, 0 ≤ C → IntegrableOn f (Icc 0 T) volume →
      (∀ s ∈ Icc 0 T, f s ≤ C) → ∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, f s) ≤ Tmax * C := by
    intro f C hC hf hle t ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hm := setIntegral_mono_on (hf.mono_set hsub)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
      fun s hs ↦ hle s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht.1] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (ht.2.trans hT_le) hC)
  have hStage1 : ∀ t ∈ Icc 0 T, Eh t + 2 * νmin * (∫ s in Ioo 0 t, Dh s) ≤ Kh := by
    intro t ht
    have h1 := hStage1_gron t ht
    rw [integral_const_mul] at h1
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hb1_le : (∫ s in Ioo 0 t, b1 s) ≤ M0 / νmin := by
      dsimp only [b1]; rw [integral_const_mul]
      have h2 := mul_le_mul_of_nonneg_left (hD0_int_le t ht) zero_le_two
      have heq : 2 * (M0 / (2 * νmin)) = M0 / νmin := by field_simp [hνmin.ne']
      linarith only [h2, heq]
    have ha1_le : (∫ s in Ioo 0 t, a1 s) ≤ 4 * Tmax + 6 * S * U3 := by
      dsimp only [a1]
      have h6u : IntegrableOn (fun s ↦ 6 * S * u3H3 s) (Ioo 0 t) volume :=
        (hu3_int.mono_set hsub).const_mul (6 * S)
      rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) h6u,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1, integral_const_mul]
      have hu := mul_le_mul_of_nonneg_left (hu3_Ioo_le t ht) (by positivity : 0 ≤ 6 * S)
      linarith only [hu, ht.2, hT_le]
    have hexp := Real.exp_le_exp.mpr ha1_le
    have hbase : Eh 0 + ∫ s in Ioo 0 t, b1 s ≤ M0 + M0 / νmin := by linarith only [hEh_0, hb1_le]
    have hbase_nn : 0 ≤ Eh 0 + ∫ s in Ioo 0 t, b1 s :=
      add_nonneg (hEh_nn 0) (integral_nonneg fun s ↦ mul_nonneg zero_le_two (hD0_nn s))
    exact h1.trans (mul_le_mul hbase hexp (Real.exp_pos _).le (by positivity))
  have hEh_le : ∀ t ∈ Icc 0 T, Eh t ≤ Kh := fun t ht ↦ by
    have hnn : 0 ≤ 2 * νmin * ∫ s in Ioo 0 t, Dh s :=
      mul_nonneg (by positivity) (integral_nonneg fun s ↦ hDh_nn s)
    linarith only [hStage1 t ht, hnn]
  have hDh_int_le : ∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, Dh s) ≤ Kh / (2 * νmin) := fun t ht ↦ by
    have h1 : 2 * νmin * (∫ s in Ioo 0 t, Dh s) ≤ Kh := by linarith only [hStage1 t ht, hEh_nn t]
    exact (le_div_iff₀' (by positivity : 0 < 2 * νmin)).mpr h1
  -- Stage 2: Vertical gradient Ez + νmin ∫ Dz ≤ Kz
  let Ez : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖a t i k‖ ^ 2
  let Dz : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  have hWz_id := anisoLocalSol_weighted_energy_id
    (W := fun k ↦ modeFreq L₁ L₂ h k 2 ^ 2) (C_W := 1)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 zero_le_one (fun _ ↦ sq_nonneg _)
    (fun k ↦ by rw [one_mul]; exact vertFreqSq_le_modeWeight_two L₁ L₂ h k) ha
  have hEz_nn : ∀ t, 0 ≤ Ez t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hDz_nn : ∀ s, 0 ≤ Dz s := fun s ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i) (tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (modeFreqSq_nonneg k)) (sq_nonneg _))
  have hEz_0 : Ez 0 ≤ M0 := hinit_W (fun _ ↦ sq_nonneg _) (vertFreqSq_le_modeWeight_two L₁ L₂ h)
  obtain ⟨MEz, hMEz⟩ := isCompact_Icc.exists_bound_of_continuousOn hWz_id.1
  have hEz_bdd : ∀ t ∈ Icc 0 T, Ez t ≤ MEz := fun t ht ↦ by
    have := hMEz t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (hEz_nn t)] at this
  let a2 : ℝ → ℝ := fun s ↦
    3 + νmin + 4 * S * u3H3 s + (16 / νmin) * Real.sqrt L6 * vol * (Eh s + Dh s)
  have ha2_nn : ∀ s ∈ Icc 0 T, 0 ≤ a2 s := fun s _ ↦ by
    dsimp only [a2]
    have h1 := hu3_nn s; have h2 := hEh_nn s; have h3 := hDh_nn s
    positivity
  have hEh_int : IntegrableOn Eh (Icc 0 T) volume := hWh_id.1.integrableOn_Icc
  have hDh_int : IntegrableOn Dh (Icc 0 T) volume := hWh_id.2.1
  have ha2_int : IntegrableOn a2 (Icc 0 T) volume :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hu3_int.const_mul (4 * S))).add
      ((hEh_int.add hDh_int).const_mul ((16 / νmin) * Real.sqrt L6 * vol))
  have ha2Ez_int : IntegrableOn (fun s ↦ a2 s * Ez s) (Icc 0 T) volume := by
    refine (ha2_int.const_mul (max MEz 0)).mono'
      (ha2_int.aestronglyMeasurable.mul (hWz_id.1.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (ha2_nn s hs) (hEz_nn s)), mul_comm (max MEz 0)]
    exact mul_le_mul_of_nonneg_left ((hEz_bdd s hs).trans (le_max_left _ _)) (ha2_nn s hs)
  have hStage2_ineq : ∀ t ∈ Icc 0 T,
      Ez t + (∫ s in Ioo 0 t, νmin * Dz s) ≤
        Ez 0 + (∫ s in Ioo 0 t, (0 : ℝ)) + ∫ s in Ioo 0 t, a2 s * Ez s := by
    intro t ht
    rw [integral_zero, add_zero]
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hid := hWz_id.2.2.2.1 t ht
    have hneg : IntegrableOn (fun s ↦ -(νmin * Dz s)) (Ioo 0 t) volume :=
      ((hWz_id.2.1.mono_set hsub).const_mul νmin).neg
    have hRHS_int : IntegrableOn (fun s ↦ -(νmin * Dz s) + a2 s * Ez s) (Ioo 0 t) volume :=
      hneg.add (ha2Ez_int.mono_set hsub)
    have hmono : (2 * ∫ s in Ioo 0 t, ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) ≤
        ∫ s in Ioo 0 t, (-(νmin * Dz s) + a2 s * Ez s) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict ((hWz_id.2.2.1.mono_set hsub).const_mul 2) hRHS_int ?_
      filter_upwards [hpos_ae_Ioo ht] with s hs
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hpw := hWz_id.2.2.2.2 s hs
      have hcb := aniso_vertGrad_convect_bound hνmin hL₁ hL₂ hh hε0 hε1
        (ha.herm s hs_cc) (ha.div s hs_cc) (ha.h3_pos s hs)
      dsimp only [a2, Eh, Dh, Ez, Dz, u3H3, S, L6, vol] at hpw hcb ⊢
      linarith only [hpw, hcb]
    rw [integral_add hneg (ha2Ez_int.mono_set hsub), integral_neg] at hmono
    dsimp only [Ez] at hid ⊢; linarith only [hid, hmono]
  have hStage2_gron := gronwall_integral_with_dissipation hEz_bdd
    (fun s _ ↦ mul_nonneg hνmin.le (hDz_nn s)) ha2_nn (fun _ _ ↦ le_rfl) ha2_int
    integrableOn_zero ha2Ez_int hStage2_ineq
  have hStage2 : ∀ t ∈ Icc 0 T, Ez t + νmin * (∫ s in Ioo 0 t, Dz s) ≤ Kz := by
    intro t ht
    have h1 := hStage2_gron t ht
    rw [integral_const_mul, integral_zero, add_zero] at h1
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hEh_Ioo : (∫ s in Ioo 0 t, Eh s) ≤ Tmax * Kh := hIoo_le hKh_nn hEh_int hEh_le t ht
    have ha2_le : (∫ s in Ioo 0 t, a2 s) ≤ (3 + νmin) * Tmax + 4 * S * U3 +
        (16 / νmin) * Real.sqrt L6 * vol * (Tmax * Kh + Kh / (2 * νmin)) := by
      dsimp only [a2]
      have h4u : IntegrableOn (fun s ↦ 4 * S * u3H3 s) (Ioo 0 t) volume :=
        (hu3_int.mono_set hsub).const_mul (4 * S)
      have hleft : IntegrableOn (fun s ↦ 3 + νmin + 4 * S * u3H3 s) (Ioo 0 t) volume :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add h4u
      have hED : IntegrableOn (fun s ↦ Eh s + Dh s) (Ioo 0 t) volume :=
        (hEh_int.mono_set hsub).add (hDh_int.mono_set hsub)
      have hright : IntegrableOn (fun s ↦ (16 / νmin) * Real.sqrt L6 * vol * (Eh s + Dh s))
          (Ioo 0 t) volume := hED.const_mul _
      rw [integral_add hleft hright,
        integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) h4u,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.1, integral_const_mul, integral_const_mul,
        integral_add (hEh_int.mono_set hsub) (hDh_int.mono_set hsub)]
      have hc1 : t * (3 + νmin) ≤ (3 + νmin) * Tmax := by nlinarith only [ht.2, hT_le, hνmin]
      have hc2 := mul_le_mul_of_nonneg_left (hu3_Ioo_le t ht) (by positivity : 0 ≤ 4 * S)
      have hc3 := mul_le_mul_of_nonneg_left (add_le_add hEh_Ioo (hDh_int_le t ht))
        (by positivity : 0 ≤ (16 / νmin) * Real.sqrt L6 * vol)
      linarith only [hc1, hc2, hc3]
    exact h1.trans (mul_le_mul hEz_0 (Real.exp_le_exp.mpr ha2_le) (Real.exp_pos _).le hM0)
  have hEz_le : ∀ t ∈ Icc 0 T, Ez t ≤ Kz := fun t ht ↦ by
    have hnn : 0 ≤ νmin * ∫ s in Ioo 0 t, Dz s :=
      mul_nonneg hνmin.le (integral_nonneg fun s ↦ hDz_nn s)
    linarith only [hStage2 t ht, hnn]
  have hDz_int_le : ∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, Dz s) ≤ Kz / νmin := fun t ht ↦ by
    have h1 : νmin * (∫ s in Ioo 0 t, Dz s) ≤ Kz := by linarith only [hStage2 t ht, hEz_nn t]
    exact (le_div_iff₀' hνmin).mpr h1
  -- Stage 3: Full H² bound E2 ≤ K
  let E2 : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2
  let D2 : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
    ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
  have hW2_id := anisoLocalSol_weighted_energy_id (W := modeWeight L₁ L₂ h 2) (C_W := 1)
    hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 zero_le_one (fun k ↦ (modeWeight_pos 2 k).le)
    (fun k ↦ by rw [one_mul]) ha
  have hE2_nn : ∀ t, 0 ≤ E2 t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
  have hD2_nn : ∀ s, 0 ≤ D2 s := fun s ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i)
      (tsum_nonneg fun k ↦ mul_nonneg
        (mul_nonneg (modeWeight_pos 2 k).le (modeFreqSq_nonneg k)) (sq_nonneg _))
  have hE2_0 : E2 0 ≤ M0 := by dsimp only [E2]; rw [ha.init]; exact hM0_le
  obtain ⟨ME2, hME2⟩ := isCompact_Icc.exists_bound_of_continuousOn hW2_id.1
  have hE2_bdd : ∀ t ∈ Icc 0 T, E2 t ≤ ME2 := fun t ht ↦ by
    have := hME2 t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (hE2_nn t)] at this
  have hE0_int : IntegrableOn E0 (Icc 0 T) volume :=
    (by simpa only [one_mul] using hW0_id.1 : ContinuousOn E0 (Icc 0 T)).integrableOn_Icc
  have hEz_int : IntegrableOn Ez (Icc 0 T) volume := hWz_id.1.integrableOn_Icc
  have hDz_int : IntegrableOn Dz (Icc 0 T) volume := hWz_id.2.1
  let a3 : ℝ → ℝ := fun s ↦ νmin + C3 * (E0 s + 2 * (Eh s + Ez s) + (Dh s + Dz s))
  have ha3_nn : ∀ s ∈ Icc 0 T, 0 ≤ a3 s := fun s _ ↦ by
    dsimp only [a3]
    have h1 := hE0_nn s; have h2 := hEh_nn s; have h3 := hEz_nn s
    have h4 := hDh_nn s; have h5 := hDz_nn s
    positivity
  have ha3_int : IntegrableOn a3 (Icc 0 T) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (((hE0_int.add ((hEh_int.add hEz_int).const_mul 2)).add (hDh_int.add hDz_int)).const_mul C3)
  have ha3E2_int : IntegrableOn (fun s ↦ a3 s * E2 s) (Icc 0 T) volume := by
    refine (ha3_int.const_mul (max ME2 0)).mono'
      (ha3_int.aestronglyMeasurable.mul (hW2_id.1.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (ha3_nn s hs) (hE2_nn s)), mul_comm (max ME2 0)]
    exact mul_le_mul_of_nonneg_left ((hE2_bdd s hs).trans (le_max_left _ _)) (ha3_nn s hs)
  have hStage3_ineq : ∀ t ∈ Icc 0 T,
      E2 t + (∫ s in Ioo 0 t, νmin * D2 s) ≤
        E2 0 + (∫ s in Ioo 0 t, (0 : ℝ)) + ∫ s in Ioo 0 t, a3 s * E2 s := by
    intro t ht
    rw [integral_zero, add_zero]
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hid := hW2_id.2.2.2.1 t ht
    have hneg : IntegrableOn (fun s ↦ -(νmin * D2 s)) (Ioo 0 t) volume :=
      ((hW2_id.2.1.mono_set hsub).const_mul νmin).neg
    have hRHS_int : IntegrableOn (fun s ↦ -(νmin * D2 s) + a3 s * E2 s) (Ioo 0 t) volume :=
      hneg.add (ha3E2_int.mono_set hsub)
    have hmono : (2 * ∫ s in Ioo 0 t, ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) ≤
        ∫ s in Ioo 0 t, (-(νmin * D2 s) + a3 s * E2 s) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict ((hW2_id.2.2.1.mono_set hsub).const_mul 2) hRHS_int ?_
      filter_upwards [hpos_ae_Ioo ht] with s hs
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hpw := hW2_id.2.2.2.2 s hs
      have hcb := aniso_convect_h1_bound_h2 hL₁ hL₂ hh hε0 hε1
        (ha.herm s hs_cc) (ha.h3_pos s hs)
      have hyoung_i : ∀ i : Fin 3,
          -2 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
              (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
                starRingEnd ℂ (a s i k)).re) ≤
          νmin * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2) +
            νmin * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) +
            νmin⁻¹ * (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
              ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2) := by
        intro i
        have hc1 : Summable fun k ↦ modeWeight L₁ L₂ h 1 k *
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2 :=
          summable_modeWeight_mono (by decide : 1 ≤ 2)
            (convect3DCoeff_h2_bound hL₁ hL₂ hh (fun j ↦ ha.h2 s hs_cc j.castSucc)
              (ha.h2 s hs_cc 2) (ha.h3_pos s hs i)).1
        have ha3i := ha.h3_pos s hs i
        have hdom_s : Summable fun k ↦ νmin * (modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) +
            νmin⁻¹ * (modeWeight L₁ L₂ h 1 k *
              ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2) :=
          (ha3i.mul_left νmin).add (hc1.mul_left νmin⁻¹)
        have hbound : ∀ k : Mode3,
            2 * modeWeight L₁ L₂ h 2 k *
              (‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ * ‖a s i k‖) ≤
            νmin * (modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) +
              νmin⁻¹ * (modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2) := fun k ↦ by
          have hsr : Real.sqrt (modeWeight L₁ L₂ h 1 k) * Real.sqrt (modeWeight L₁ L₂ h 3 k) =
              modeWeight L₁ L₂ h 2 k := by
            rw [← Real.sqrt_mul (modeWeight_pos 1 k).le]
            have heq : modeWeight L₁ L₂ h 1 k * modeWeight L₁ L₂ h 3 k =
                modeWeight L₁ L₂ h 2 k ^ 2 := by simp only [modeWeight_def]; ring
            rw [heq, Real.sqrt_sq (modeWeight_pos 2 k).le]
          have hsq := sq_nonneg (Real.sqrt (modeWeight L₁ L₂ h 1 k) *
              ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ -
            νmin * Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖)
          have h1 : 2 * νmin * modeWeight L₁ L₂ h 2 k *
              (‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ * ‖a s i k‖) ≤
              modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2 +
              νmin ^ 2 * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2 := by
            have hexp : (Real.sqrt (modeWeight L₁ L₂ h 1 k) *
                  ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ -
                νmin * Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖) ^ 2 =
                modeWeight L₁ L₂ h 1 k *
                  ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2 +
                νmin ^ 2 * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2 -
                2 * νmin * (Real.sqrt (modeWeight L₁ L₂ h 1 k) *
                  Real.sqrt (modeWeight L₁ L₂ h 3 k)) *
                  (‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ *
                    ‖a s i k‖) := by
              rw [sub_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (modeWeight_pos 1 k).le,
                Real.sq_sqrt (modeWeight_pos 3 k).le]; ring
            rw [hsr] at hexp; linarith only [hsq, hexp]
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hνmin.le)
          have hL : νmin⁻¹ * (2 * νmin * modeWeight L₁ L₂ h 2 k *
              (‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ * ‖a s i k‖)) =
              2 * modeWeight L₁ L₂ h 2 k *
                (‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ * ‖a s i k‖) := by
            field_simp [hνmin.ne']
          have hR : νmin⁻¹ * (modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2 +
              νmin ^ 2 * modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) =
              νmin * (modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) +
              νmin⁻¹ * (modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2) := by
            field_simp [hνmin.ne']; ring
          linarith only [h2, hL, hR]
        have hre_abs : ∀ k : Mode3, |(convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
            starRingEnd ℂ (a s i k)).re| ≤
            ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ * ‖a s i k‖ := fun k ↦
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
        have hpt : ∀ k : Mode3, -2 * (modeWeight L₁ L₂ h 2 k *
              (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
                starRingEnd ℂ (a s i k)).re) ≤
            νmin * (modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) +
              νmin⁻¹ * (modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2) := fun k ↦ by
          have hm := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hre_abs k))
            (mul_nonneg zero_le_two (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le)
          linarith only [hm, hbound k]
        have hsum_L : Summable fun k : Mode3 ↦ -2 * (modeWeight L₁ L₂ h 2 k *
            (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
              starRingEnd ℂ (a s i k)).re) := by
          refine Summable.of_norm_bounded hdom_s fun k ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
            abs_mul, abs_of_nonneg (modeWeight_pos 2 k).le]
          have hm := mul_le_mul_of_nonneg_left (hre_abs k)
            (mul_nonneg zero_le_two (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le)
          linarith only [hm, hbound k]
        have hts := hsum_L.tsum_le_tsum hpt hdom_s
        rw [tsum_mul_left, (ha3i.mul_left νmin).tsum_add (hc1.mul_left νmin⁻¹),
          tsum_mul_left, tsum_mul_left] at hts
        have hD2i : Summable fun k : Mode3 ↦
            modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
              (mul_nonneg (modeWeight_pos 2 k).le (modeFreqSq_nonneg k)) (sq_nonneg _))
            (fun k ↦ by
              have h1 := modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k
              have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a s i k‖)
              linarith only [h2]) ha3i
        have hw3_split : (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) =
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) := by
          rw [← (ha.h2 s hs_cc i).tsum_add hD2i]
          exact tsum_congr fun k ↦ by simp only [modeWeight_def]; ring
        rw [hw3_split] at hts; linarith only [hts]
      have hyoung_all : -2 * (∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
              (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
                starRingEnd ℂ (a s i k)).re) ≤
          νmin * E2 s + νmin * D2 s +
            νmin⁻¹ * (∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2) := by
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_left (hyoung_i i) (epsCompWeight_nonneg ε i)
        simp_rw [mul_add, Finset.sum_add_distrib] at hsum
        have hL : (∑ i : Fin 3, epsCompWeight ε i * (-2 * ∑' k : Mode3,
              modeWeight L₁ L₂ h 2 k *
                (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
                  starRingEnd ℂ (a s i k)).re)) =
            -2 * ∑ i : Fin 3, epsCompWeight ε i * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
              (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
                starRingEnd ℂ (a s i k)).re := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hR1 : (∑ i : Fin 3, epsCompWeight ε i *
              (νmin * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2)) = νmin * E2 s := by
          dsimp only [E2]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hR2 : (∑ i : Fin 3, epsCompWeight ε i *
              (νmin * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * modeFreqSq L₁ L₂ h k *
                ‖a s i k‖ ^ 2)) = νmin * D2 s := by
          dsimp only [D2]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hR3 : (∑ i : Fin 3, epsCompWeight ε i *
              (νmin⁻¹ * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2)) =
            νmin⁻¹ * ∑ i : Fin 3, epsCompWeight ε i *
              ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
                ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith only [hsum, hL, hR1, hR2, hR3]
      have hcb_mul := mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr hνmin.le)
      dsimp only [a3, C3, E2, D2, E0, Eh, Ez, Dh, Dz, S, vol, L6] at hpw hyoung_all hcb_mul ⊢
      linarith only [hpw, hyoung_all, hcb_mul]
    rw [integral_add hneg (ha3E2_int.mono_set hsub), integral_neg] at hmono
    dsimp only [E2] at hid ⊢; linarith only [hid, hmono]
  have hStage3_gron := gronwall_integral_with_dissipation hE2_bdd
    (fun s _ ↦ mul_nonneg hνmin.le (hD2_nn s)) ha3_nn (fun _ _ ↦ le_rfl) ha3_int
    integrableOn_zero ha3E2_int hStage3_ineq
  intro t ht
  have h1 := hStage3_gron t ht
  rw [integral_zero, add_zero] at h1
  have hD2_nn_int : 0 ≤ ∫ s in Ioo 0 t, νmin * D2 s :=
    integral_nonneg fun s ↦ mul_nonneg hνmin.le (hD2_nn s)
  have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hE0_Ioo : (∫ s in Ioo 0 t, E0 s) ≤ Tmax * M0 := hIoo_le hM0 hE0_int hE0_le t ht
  have hEh_Ioo : (∫ s in Ioo 0 t, Eh s) ≤ Tmax * Kh := hIoo_le hKh_nn hEh_int hEh_le t ht
  have hEz_Ioo : (∫ s in Ioo 0 t, Ez s) ≤ Tmax * Kz := hIoo_le hKz_nn hEz_int hEz_le t ht
  have ha3_le : (∫ s in Ioo 0 t, a3 s) ≤ νmin * Tmax +
      C3 * (Tmax * (M0 + 2 * (Kh + Kz)) + Kh / (2 * νmin) + Kz / νmin) := by
    dsimp only [a3]
    have hE0' := hE0_int.mono_set hsub
    have hEh' := hEh_int.mono_set hsub
    have hEz' := hEz_int.mono_set hsub
    have hDh' := hDh_int.mono_set hsub
    have hDz' := hDz_int.mono_set hsub
    have hEhz : IntegrableOn (fun s ↦ Eh s + Ez s) (Ioo 0 t) volume := hEh'.add hEz'
    have h2Ehz : IntegrableOn (fun s ↦ 2 * (Eh s + Ez s)) (Ioo 0 t) volume := hEhz.const_mul 2
    have hE0hz : IntegrableOn (fun s ↦ E0 s + 2 * (Eh s + Ez s)) (Ioo 0 t) volume := hE0'.add h2Ehz
    have hDhz : IntegrableOn (fun s ↦ Dh s + Dz s) (Ioo 0 t) volume := hDh'.add hDz'
    have hSum : IntegrableOn (fun s ↦ E0 s + 2 * (Eh s + Ez s) + (Dh s + Dz s)) (Ioo 0 t) volume :=
      hE0hz.add hDhz
    have hC3S : IntegrableOn (fun s ↦ C3 * (E0 s + 2 * (Eh s + Ez s) + (Dh s + Dz s)))
        (Ioo 0 t) volume := hSum.const_mul C3
    rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hC3S,
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht.1, integral_const_mul,
      integral_add hE0hz hDhz, integral_add hE0' h2Ehz, integral_const_mul,
      integral_add hEh' hEz', integral_add hDh' hDz']
    have hc1 : t * νmin ≤ νmin * Tmax := by nlinarith only [ht.2, hT_le, hνmin]
    have hc2 : (∫ s in Ioo 0 t, E0 s) + 2 * ((∫ s in Ioo 0 t, Eh s) + ∫ s in Ioo 0 t, Ez s) +
        ((∫ s in Ioo 0 t, Dh s) + ∫ s in Ioo 0 t, Dz s) ≤
        Tmax * (M0 + 2 * (Kh + Kz)) + Kh / (2 * νmin) + Kz / νmin := by
      linarith only [hE0_Ioo, hEh_Ioo, hEz_Ioo, hDh_int_le t ht, hDz_int_le t ht]
    have hc3 := mul_le_mul_of_nonneg_left hc2 hC3_nn
    linarith only [hc1, hc3]
  have hE2_t : E2 t ≤ E2 0 * Real.exp (∫ s in Ioo 0 t, a3 s) := by linarith only [h1, hD2_nn_int]
  exact hE2_t.trans (mul_le_mul hE2_0 (Real.exp_le_exp.mpr ha3_le) (Real.exp_pos _).le hM0)

end AnisoCascadeMaster

end TauCeti.PDE

end

end
