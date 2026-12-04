module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicConcLimit
public import PaperLib.Analysis.PrimitiveEquations.AnisotropicUniqueness

/-!
# Global Existence, Synthesis, and Uniqueness for the Anisotropic Concentration

This module proves unconditional linear $L^2$ uniqueness (`spectralConc_unique_on_Icc`), glues
local spectral concentration solutions into a global solution on `[0, ∞)`
(`exists_spectralConcGlobalSol`), synthesizes physical-space concentration solutions satisfying the
$\varepsilon$-anisotropic shifted concentration equation (`exists_periodicAnisoConc`), and
establishes unconditional uniqueness in physical space (`anisotropic_conc_unique`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.PrimitiveEquations

@[expose] public section

/-! ### 1. Spectral Uniqueness and Global Gluing -/

section ConcSpectralGlobal

private lemma summable_modeWeight_sub_sq {L₁ L₂ h : ℝ} {s : ℕ} {f g : Mode3 → ℂ}
    (hf : Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖f k‖ ^ 2)
    (hg : Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖g k‖ ^ 2) :
    Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖f k - g k‖ ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) s k).le (sq_nonneg _))
    (fun k ↦ ?_) ((hf.mul_left 2).add (hg.mul_left 2))
  have htri := norm_sub_le (f k) (g k)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : ‖f k - g k‖ ^ 2 ≤ 2 * ‖f k‖ ^ 2 + 2 * ‖g k‖ ^ 2 := by
    nlinarith only [hsq, sq_nonneg (‖f k‖ - ‖g k‖)]
  have hw := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) s k).le
  exact (mul_le_mul_of_nonneg_left h2 hw).trans_eq (by ring)

/-- Unconditional linear $L^2$ uniqueness for spectral concentration solutions on `[0, T]`, using
only `H²` membership at each `t`, `L²(0, T; H³)` integrability, and the modal integral equation. -/
theorem spectralConc_unique_on_Icc {K₁ K₂ K₃ L₁ L₂ h ε T : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε)
    {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ} {c₁ c₂ : ℝ → Mode3 → ℂ}
    (ha_herm : ∀ t ∈ Icc 0 T, ∀ (i : Fin 3) (k : Mode3), a t i (-k) = starRingEnd ℂ (a t i k))
    (ha_div : ∀ t ∈ Icc 0 T, ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a t 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a t 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a t 2 k = 0)
    (ha_h2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)
    (ha_h2_bdd : ∃ Ba : ℝ, ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Ba)
    (hc1_init : c₁ 0 = c₀) (hc2_init : c₂ 0 = c₀)
    (hc1_h2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c₁ t k‖ ^ 2)
    (hc2_h2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c₂ t k‖ ^ 2)
    (hc1_h3_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c₁ t k‖ ^ 2)
    (hc2_h3_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c₂ t k‖ ^ 2)
    (hc1_h3_int : IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c₁ t k‖ ^ 2)
      (Icc 0 T) volume)
    (hc2_h3_int : IntegrableOn (fun t ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c₂ t k‖ ^ 2)
      (Icc 0 T) volume)
    (hc1_rhs_int : ∀ k, IntegrableOn (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₁ s) k)
      (Icc 0 T) volume)
    (hc2_rhs_int : ∀ k, IntegrableOn (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₂ s) k)
      (Icc 0 T) volume)
    (hc1_eq : ∀ t ∈ Icc 0 T, ∀ k,
      c₁ t k = c₀ k + ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₁ s) k)
    (hc2_eq : ∀ t ∈ Icc 0 T, ∀ k,
      c₂ t k = c₀ k + ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₂ s) k) :
    ∀ t ∈ Icc 0 T, c₁ t = c₂ t := by
  obtain ⟨Ba_raw, hBa_raw⟩ := ha_h2_bdd
  let Ba : ℝ := max Ba_raw 0
  have hBa_nn : 0 ≤ Ba := le_max_right _ _
  have ha_h2_le : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Ba := fun t ht i ↦
    (hBa_raw t ht i).trans (le_max_left _ _)
  let d : ℝ → Mode3 → ℂ := fun t k ↦ c₁ t k - c₂ t k
  let b : ℝ → Mode3 → ℂ := fun s k ↦
    concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₁ s) k -
      concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₂ s) k
  have hd_zero : ∀ k, d 0 k = 0 := fun k ↦ by simp [d, hc1_init, hc2_init]
  have hb_int : ∀ k, IntegrableOn (fun s ↦ b s k) (Icc 0 T) volume := fun k ↦
    (hc1_rhs_int k).sub (hc2_rhs_int k)
  have hd_eq : ∀ k, ∀ t ∈ Icc 0 T, d t k = d 0 k + ∫ s in Ioo 0 t, b s k := fun k t ht ↦ by
    have hi1 : IntegrableOn (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₁ s) k)
        (Ioo 0 t) volume :=
      (hc1_rhs_int k).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    have hi2 : IntegrableOn (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c₂ s) k)
        (Ioo 0 t) volume :=
      (hc2_rhs_int k).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    rw [hd_zero, zero_add, integral_sub hi1 hi2]
    dsimp only [d]
    rw [hc1_eq t ht k, hc2_eq t ht k]; ring
  have hd_h2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖d t k‖ ^ 2 := fun t ht ↦
    summable_modeWeight_sub_sq (hc1_h2 t ht) (hc2_h2 t ht)
  have hd_l2 : ∀ t ∈ Icc 0 T, Summable fun k ↦ 1 * ‖d t k‖ ^ 2 := fun t ht ↦ by
    simpa only [modeWeight_zero] using summable_modeWeight_mono (by decide : 0 ≤ 2) (hd_h2 t ht)
  have hb_eq : ∀ s ∈ Icc 0 T, ∀ k : Mode3,
      b s k = -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * d s k -
        convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k := fun s hs k ↦ by
    have ha_l2 : ∀ j : Fin 2, Summable fun m ↦ ‖anisoHoriz (a s) j m‖ ^ 2 := fun j ↦ by
      fin_cases j
      · simpa only [Fin.zero_eta, anisoHoriz_zero, modeWeight_zero, one_mul] using
          summable_modeWeight_mono (by decide : 0 ≤ 2) (ha_h2 s hs 0)
      · simpa only [Fin.mk_one, anisoHoriz_one, modeWeight_zero, one_mul] using
          summable_modeWeight_mono (by decide : 0 ≤ 2) (ha_h2 s hs 1)
    have ha2_l2 : Summable fun m ↦ ‖a s 2 m‖ ^ 2 := by
      simpa only [modeWeight_zero, one_mul] using
        summable_modeWeight_mono (by decide : 0 ≤ 2) (ha_h2 s hs 2)
    have hf1 : ∀ g : Mode3 → ℂ, Summable (fun m ↦ modeWeight L₁ L₂ h 2 m * ‖g m‖ ^ 2) →
        Summable (fun m ↦ modeFreqSq L₁ L₂ h m * ‖g m‖ ^ 2) := fun g hg ↦
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one m) (sq_nonneg _))
        (summable_modeWeight_mono (by decide : 1 ≤ 2) hg)
    have hc1_eq_sum : c₁ s = c₂ s + d s := by ext m; simp [d]
    have hconv := convect3DCoeff_add_right ha_l2 ha2_l2 (hf1 (c₂ s) (hc2_h2 s hs))
      (hf1 (d s) (hd_h2 s hs)) k
    rw [← hc1_eq_sum] at hconv
    simp only [b, concModalRHS_apply, hconv, d]; ring
  -- Domination of `∑' k, ‖b s k‖ * ‖d s k‖` by `C_dom * (‖c₁ s‖_{H³}² + ‖c₂ s‖_{H³}²)`
  let Kmax : ℝ := max (ε * K₁) (max K₂ K₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  let C_dom : ℝ := 2 * (Kmax ^ 2 + 9 * S * Ba + 1)
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le (mul_pos hε0 hK₁) (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hC_dom_nn : 0 ≤ C_dom := by positivity
  have hdom_pt : ∀ s ∈ Icc 0 T,
      Summable (fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c₁ s k‖ ^ 2) →
      Summable (fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c₂ s k‖ ^ 2) →
      Summable (fun k ↦ 1 * ‖b s k‖ * ‖d s k‖) ∧
      (∑' k : Mode3, 1 * ‖b s k‖ * ‖d s k‖) ≤
        C_dom * ((∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c₁ s k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c₂ s k‖ ^ 2)) := fun s hs h1_3 h2_3 ↦ by
    have hd_3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 :=
      summable_modeWeight_sub_sq h1_3 h2_3
    have hd_3_le : (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2) ≤
        2 * ((∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c₁ s k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c₂ s k‖ ^ 2)) := by
      have hpt : ∀ k, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 ≤
          2 * (modeWeight L₁ L₂ h 3 k * ‖c₁ s k‖ ^ 2) +
            2 * (modeWeight L₁ L₂ h 3 k * ‖c₂ s k‖ ^ 2) := fun k ↦ by
        have htri := norm_sub_le (c₁ s k) (c₂ s k)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : ‖d s k‖ ^ 2 ≤ 2 * ‖c₁ s k‖ ^ 2 + 2 * ‖c₂ s k‖ ^ 2 := by
          dsimp only [d]; nlinarith only [hsq, sq_nonneg (‖c₁ s k‖ - ‖c₂ s k‖)]
        have hw3 : 0 ≤ modeWeight L₁ L₂ h 3 k :=
          (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le
        exact (mul_le_mul_of_nonneg_left h2 hw3).trans_eq (by ring)
      have hdom := (h1_3.mul_left 2).add (h2_3.mul_left 2)
      exact (hd_3.tsum_le_tsum hpt hdom).trans_eq (by
        rw [(h1_3.mul_left 2).tsum_add (h2_3.mul_left 2), tsum_mul_left, tsum_mul_left]; ring)
    have hd_f1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖d s k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one k) (sq_nonneg _))
        (summable_modeWeight_mono (by decide : 1 ≤ 3) hd_3)
    have hcb := convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
      (uh := anisoHoriz (a s)) (u3 := a s 2) (g := d s)
      (fun j ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha_h2 s hs 0
        · simpa only [Fin.mk_one, anisoHoriz_one] using ha_h2 s hs 1)
      (ha_h2 s hs 2) hd_f1
    have hvisc_l2 : Summable (fun k ↦ ‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) *
          d s k‖ ^ 2) ∧
        (∑' k : Mode3, ‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * d s k‖ ^ 2) ≤
          Kmax ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 := by
      have hpt : ∀ k, ‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * d s k‖ ^ 2 ≤
          Kmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2) := fun k ↦ by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k),
          mul_pow]
        have hv1 := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ε * K₁) (ν₂ := K₂) (ν₃ := K₃)
          L₁ L₂ h k
        have hv2 : anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k ^ 2 ≤
            Kmax ^ 2 * modeFreqSq L₁ L₂ h k ^ 2 := by
          have := pow_le_pow_left₀
            (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k) hv1 2
          rwa [mul_pow] at this
        have hmw : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 3 k := by
          have h2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
            rw [modeWeight_def]; nlinarith only [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
          exact h2.trans (modeWeight_mono_order (by decide : 2 ≤ 3) k)
        have hmul := mul_le_mul_of_nonneg_right
          (hv2.trans (mul_le_mul_of_nonneg_left hmw (sq_nonneg Kmax))) (sq_nonneg ‖d s k‖)
        exact hmul.trans_eq (by ring)
      have hs_v := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hd_3.mul_left (Kmax ^ 2))
      exact ⟨hs_v, (hs_v.tsum_le_tsum hpt (hd_3.mul_left (Kmax ^ 2))).trans_eq
        (tsum_mul_left)⟩
    have hb_l2 : Summable (fun k ↦ ‖b s k‖ ^ 2) ∧
        (∑' k : Mode3, ‖b s k‖ ^ 2) ≤
          2 * (Kmax ^ 2 + 9 * S * Ba) * ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 := by
      have hpt : ∀ k, ‖b s k‖ ^ 2 ≤
          2 * ‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * d s k‖ ^ 2 +
            2 * ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k‖ ^ 2 := fun k ↦ by
        rw [hb_eq s hs k]
        have htri := norm_sub_le (-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * d s k)
          (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hsq, sq_nonneg (‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * d s k‖ -
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k‖)]
      have hdom := (hvisc_l2.1.mul_left 2).add (hcb.1.mul_left 2)
      have hs_b := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
      refine ⟨hs_b, (hs_b.tsum_le_tsum hpt hdom).trans ?_⟩
      rw [(hvisc_l2.1.mul_left 2).tsum_add (hcb.1.mul_left 2), tsum_mul_left, tsum_mul_left]
      have hsum_a : (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz (a s) 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz (a s) 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 2 k‖ ^ 2) ≤ 3 * Ba := by
        simp only [anisoHoriz_zero, anisoHoriz_one]
        linarith only [ha_h2_le s hs 0, ha_h2_le s hs 1, ha_h2_le s hs 2]
      have hf1_le : (∑' k, modeFreqSq L₁ L₂ h k * ‖d s k‖ ^ 2) ≤
          ∑' k, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 :=
        hd_f1.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
          ((modeFreqSq_le_modeWeight_one k).trans (modeWeight_mono_order (by decide : 1 ≤ 3) k))
          (sq_nonneg _)) hd_3
      have h3S : 0 ≤ 3 * S := by positivity
      have hconv_le : (∑' k, ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k‖ ^ 2) ≤
          9 * S * Ba * ∑' k, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 :=
        hcb.2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsum_a h3S) hf1_le
          (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (by positivity)).trans_eq (by dsimp only [S]; ring))
      linarith only [hvisc_l2.2, hconv_le]
    have hpt_bd : ∀ k, 1 * ‖b s k‖ * ‖d s k‖ ≤ (1 / 2) * ‖b s k‖ ^ 2 +
        (1 / 2) * (modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2) := fun k ↦ by
      have hmw : 1 ≤ modeWeight L₁ L₂ h 3 k := by
        simpa only [modeWeight_zero] using modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h)
          (by decide : 0 ≤ 3) k
      have hd1 : ‖d s k‖ ^ 2 ≤ modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hmw
      nlinarith only [sq_nonneg (‖b s k‖ - ‖d s k‖), hd1]
    have hdom_bd := (hb_l2.1.mul_left (1 / 2)).add (hd_3.mul_left (1 / 2))
    have hs_bd := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt_bd hdom_bd
    refine ⟨hs_bd, (hs_bd.tsum_le_tsum hpt_bd hdom_bd).trans ?_⟩
    rw [(hb_l2.1.mul_left (1 / 2)).tsum_add (hd_3.mul_left (1 / 2)), tsum_mul_left, tsum_mul_left]
    have hd_3_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 :=
      tsum_nonneg fun k ↦
        mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le (sq_nonneg _)
    have h1 : (1 / 2) * (∑' k, ‖b s k‖ ^ 2) + (1 / 2) * (∑' k, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2)
        ≤ (Kmax ^ 2 + 9 * S * Ba + 1) * ∑' k, modeWeight L₁ L₂ h 3 k * ‖d s k‖ ^ 2 := by
      linarith only [hb_l2.2, hd_3_nn]
    have h2 := mul_le_mul_of_nonneg_left hd_3_le (by positivity : 0 ≤ Kmax ^ 2 + 9 * S * Ba + 1)
    exact h1.trans (h2.trans_eq (by dsimp only [C_dom]; ring))
  have hdom_sum : ∀ᵐ s ∂volume.restrict (Icc 0 T), Summable fun k ↦ 1 * ‖b s k‖ * ‖d s k‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hc1_h3_ae, hc2_h3_ae] with s hs h1 h2
    exact (hdom_pt s hs h1 h2).1
  have hdom_int : IntegrableOn (fun s ↦ ∑' k : Mode3, 1 * ‖b s k‖ * ‖d s k‖) (Icc 0 T) volume := by
    have hmeas : AEStronglyMeasurable (fun s ↦ ∑' k : Mode3, 1 * ‖b s k‖ * ‖d s k‖)
        (volume.restrict (Icc 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N s ↦ ∑ k ∈ modeBox N, 1 * ‖b s k‖ * ‖d s k‖) (fun N ↦ ?_) ?_
      · refine Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦ ?_
        have hd_cont : ContinuousOn (fun s ↦ d s k) (Icc 0 T) :=
          continuousOn_of_eq_add_integral (hb_int k) (hd_eq k)
        exact ((hb_int k).aestronglyMeasurable.norm.const_mul 1).mul
          (hd_cont.norm.aestronglyMeasurable measurableSet_Icc)
      · filter_upwards [hdom_sum] with s hs
        exact tendsto_sum_modeBox hs
    refine ((hc1_h3_int.add hc2_h3_int).const_mul C_dom).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hc1_h3_ae, hc2_h3_ae] with s hs h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    exact (hdom_pt s hs h1 h2).2
  have hweq := (weighted_tsum_norm_sq_sub_eq (W := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    hd_l2 hb_int hd_eq hdom_sum hdom_int).2
  intro t ht
  have hteq := hweq t ht
  have h0_sum : (∑' k : Mode3, (1 : ℝ) * ‖d 0 k‖ ^ 2) = 0 := by simp [hd_zero]
  rw [h0_sum, sub_zero] at hteq
  have hint_nonpos : (∫ s in Ioo 0 t, ∑' k : Mode3, (1 : ℝ) * (b s k * starRingEnd ℂ (d s k)).re)
      ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        hc1_h3_ae,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        hc2_h3_ae] with s hs h1_3 h2_3
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    simp only [one_mul]
    have hskew : (∑' k : Mode3,
        (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k *
          starRingEnd ℂ (d s k)).re) = 0 :=
      tsum_convect3DCoeff_re_mul_conj_eq_zero
        (fun j k ↦ by
          fin_cases j
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha_herm s hsT 0 k
          · simpa only [Fin.mk_one, anisoHoriz_one] using ha_herm s hsT 1 k)
        (ha_herm s hsT 2)
        (fun k ↦ by simpa only [anisoHoriz_zero, anisoHoriz_one] using ha_div s hsT k)
        (fun j ↦ by
          fin_cases j
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using
              summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha_h2 s hsT 0)
          · simpa only [Fin.mk_one, anisoHoriz_one] using
              summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha_h2 s hsT 1))
        (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha_h2 s hsT 2))
        (by simpa only [modeWeight_zero, one_mul] using
          summable_modeWeight_mono (by decide : 0 ≤ 2) (hd_h2 s hsT))
        (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one k) (sq_nonneg _))
          (summable_modeWeight_mono (by decide : 1 ≤ 2) (hd_h2 s hsT)))
    have hv_sum : Summable fun k : Mode3 ↦
        -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k * ‖d s k‖ ^ 2) := by
      refine (Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k)
          (sq_nonneg _))
        (fun k ↦ by
          have hv1 := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ε * K₁) (ν₂ := K₂) (ν₃ := K₃)
            L₁ L₂ h k
          have h1 := hv1.trans (mul_le_mul_of_nonneg_left
            ((modeFreqSq_le_modeWeight_one k).trans (modeWeight_mono_order (by decide : 1 ≤ 2) k))
            hKmax_pos.le)
          exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring))
        ((hd_h2 s hsT).mul_left Kmax)).neg
    have hconv_sum : Summable fun k : Mode3 ↦
        (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k *
          starRingEnd ℂ (d s k)).re := by
      have hcb := convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
        (uh := anisoHoriz (a s)) (u3 := a s 2) (g := d s)
        (fun j ↦ by
          fin_cases j
          · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha_h2 s hsT 0
          · simpa only [Fin.mk_one, anisoHoriz_one] using ha_h2 s hsT 1)
        (ha_h2 s hsT 2)
        (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one k) (sq_nonneg _))
          (summable_modeWeight_mono (by decide : 1 ≤ 2) (hd_h2 s hsT)))
      refine Summable.of_norm_bounded (g := fun k ↦
        (1 / 2) * ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k‖ ^ 2 +
          (1 / 2) * ‖d s k‖ ^ 2)
        ((hcb.1.mul_left (1 / 2)).add
          ((by simpa only [one_mul] using hd_l2 s hsT : Summable fun k ↦ ‖d s k‖ ^ 2).mul_left
            (1 / 2)))
        fun k ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 : |(convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k *
            starRingEnd ℂ (d s k)).re| ≤
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k‖ * ‖d s k‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
      nlinarith only [h1, sq_nonneg (‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k‖ -
        ‖d s k‖)]
    have hsplit : (fun k : Mode3 ↦ (b s k * starRingEnd ℂ (d s k)).re) = fun k ↦
        -(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k * ‖d s k‖ ^ 2) -
          (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (d s) k *
            starRingEnd ℂ (d s k)).re := funext fun k ↦ by
      rw [hb_eq s hsT k, sub_mul, Complex.sub_re]
      congr 1
      rw [mul_assoc, Complex.mul_conj', neg_mul, Complex.neg_re, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hsplit, hv_sum.tsum_sub hconv_sum, hskew, sub_zero]
    exact tsum_nonpos fun k ↦ neg_nonpos.mpr
      (mul_nonneg (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k)
        (sq_nonneg _))
  have hsum_nonpos : (∑' k : Mode3, (1 : ℝ) * ‖d t k‖ ^ 2) ≤ 0 := by
    linarith only [hteq, hint_nonpos]
  ext k
  have hk_le : ‖d t k‖ ^ 2 ≤ 0 := by
    have h1 := (hd_l2 t ht).le_tsum k fun _ _ ↦ by positivity
    simpa only [one_mul] using h1.trans hsum_nonpos
  have hk0 : d t k = 0 := norm_eq_zero.mp (by nlinarith only [norm_nonneg (d t k), hk_le])
  exact sub_eq_zero.mp hk0

private lemma anisoLocalSol_comp_h2_bdd {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a) :
    ∃ Ba : ℝ, ∀ s ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2) ≤ Ba := by
  obtain ⟨B_raw, hB_raw⟩ := ha.h2_bdd
  refine ⟨(ε ^ 2)⁻¹ * max B_raw 0, fun s hs i ↦ ?_⟩
  have h1 := Finset.single_le_sum
    (f := fun j ↦ epsCompWeight ε j * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2)
    (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j)
      (tsum_nonneg fun k ↦
        mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le (sq_nonneg _)))
    (Finset.mem_univ i)
  have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s i k‖ ^ 2 ≤ max B_raw 0 :=
    (mul_le_mul_of_nonneg_right (eps_sq_le_epsCompWeight hε0.le hε1 i)
      (tsum_nonneg fun k ↦
        mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
          (sq_nonneg _))).trans
      (h1.trans ((hB_raw s hs).trans (le_max_left _ _)))
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
  rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3

/-- Global existence of a spectral $H^2 / L^2 H^3$ concentration solution on `[0, ∞)` obtained by
gluing local solutions over `[0, n]` via `spectralConc_unique_on_Icc`. -/
theorem exists_spectralConcGlobalSol {ν₁ ν₂ ν₃ K₁ K₂ K₃ γ L₁ L₂ h ε : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ}
    (ha : ∀ T ≥ 0, IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a)
    (hs_herm : ∀ k : Mode3, sHat (-k) = starRingEnd ℂ (sHat k))
    (hs_odd : ∀ k : Mode3, sHat (modeVertReflect k) = -sHat k)
    (hs_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2)
    (hc_herm : ∀ k : Mode3, c₀ (-k) = starRingEnd ℂ (c₀ k))
    (hc_odd : ∀ k : Mode3, c₀ (modeVertReflect k) = -c₀ k)
    (hc_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c₀ k‖ ^ 2) :
    ∃ c : ℝ → Mode3 → ℂ, ∀ T ≥ 0,
      IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T a sHat c₀ c := by
  have hex : ∀ n : ℕ, ∃ c : ℝ → Mode3 → ℂ,
      IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε (n : ℝ) a sHat c₀ c := fun n ↦
    exists_spectralConcLocalSol hν₁ hν₂ hν₃ hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 hε1 (Nat.cast_nonneg n)
      (ha (n : ℝ) (Nat.cast_nonneg n)) hs_herm hs_odd hs_h2 hc_herm hc_odd hc_h2
  let cLoc : ℕ → ℝ → Mode3 → ℂ := fun n ↦ (hex n).choose
  have hcLoc : ∀ n : ℕ, IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε (n : ℝ) a sHat c₀ (cLoc n) :=
    fun n ↦ (hex n).choose_spec
  have hagree : ∀ {n m : ℕ}, n ≤ m → ∀ t ∈ Icc 0 (n : ℝ), cLoc n t = cLoc m t := by
    intro n m hnm t ht
    have han := ha (n : ℝ) (Nat.cast_nonneg n)
    have ha_bdd := anisoLocalSol_comp_h2_bdd hε0 hε1 han
    have hm_res := (hcLoc m).restrict_le (Nat.cast_le.mpr hnm)
    exact spectralConc_unique_on_Icc hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0
      han.herm han.div han.h2 ha_bdd (hcLoc n).init hm_res.init (hcLoc n).h2 hm_res.h2
      (hcLoc n).h3_ae hm_res.h3_ae (hcLoc n).h3_int hm_res.h3_int (hcLoc n).rhs_int hm_res.rhs_int
      (hcLoc n).eq_int hm_res.eq_int t ht
  let c : ℝ → Mode3 → ℂ := fun t ↦ cLoc (Nat.ceil (max t 0) + 1) t
  refine ⟨c, fun T hT ↦ ?_⟩
  let M : ℕ := Nat.ceil T + 1
  have hTM : T ≤ (M : ℝ) := by
    have h1 : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
    have h2 : (M : ℝ) = (Nat.ceil T : ℝ) + 1 := by simp [M]
    linarith
  refine ((hcLoc M).restrict_le hTM).congr hT fun t ht ↦ ?_
  have hnM : Nat.ceil (max t 0) + 1 ≤ M := by
    dsimp only [M]
    exact Nat.add_le_add_right (Nat.ceil_mono (max_le ht.2 hT)) 1
  have htn : t ∈ Icc 0 ((Nat.ceil (max t 0) + 1 : ℕ) : ℝ) := by
    refine ⟨ht.1, ?_⟩
    have h1 : t ≤ (Nat.ceil (max t 0) : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
    push_cast; linarith
  exact hagree hnM t htn

end ConcSpectralGlobal

/-! ### 2. Modal RHS regularity and physical-space residual bridge -/

section ConcPhysicalBridge

private lemma norm_sq_add4_le (x₁ x₂ x₃ x₄ : ℂ) :
    ‖x₁ - x₂ + x₃ + x₄‖ ^ 2 ≤ 4 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2) := by
  have h1 : ‖x₁ - x₂ + x₃ + x₄‖ ≤ ‖x₁ - x₂‖ + ‖x₃ + x₄‖ := by
    have heq : x₁ - x₂ + x₃ + x₄ = (x₁ - x₂) + (x₃ + x₄) := by ring
    rw [heq]; exact norm_add_le _ _
  have h2 : ‖x₁ - x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_sub_le _ _
  have h3 : ‖x₃ + x₄‖ ≤ ‖x₃‖ + ‖x₄‖ := norm_add_le _ _
  have h4 : ‖x₁ - x₂ + x₃ + x₄‖ ≤ (‖x₁‖ + ‖x₂‖) + (‖x₃‖ + ‖x₄‖) :=
    h1.trans (add_le_add h2 h3)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith only [hsq, sq_nonneg (‖x₁‖ - ‖x₂‖), sq_nonneg (‖x₃‖ - ‖x₄‖),
    sq_nonneg ((‖x₁‖ + ‖x₂‖) - (‖x₃‖ + ‖x₄‖))]

/-- Hermitian symmetry and $H^1$ summability of `concModalRHS` whenever the velocity modes are in
$H^2$, the source modes are in $H^2$, and the concentration modes are in $H^3$. -/
theorem concModalRHS_props {K₁ K₂ K₃ L₁ L₂ h ε : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε)
    {a : Fin 3 → Mode3 → ℂ} {sHat c : Mode3 → ℂ}
    (ha_herm : ∀ i k, a i (-k) = starRingEnd ℂ (a i k))
    (hs_herm : ∀ k, sHat (-k) = starRingEnd ℂ (sHat k))
    (hc_herm : ∀ k, c (-k) = starRingEnd ℂ (c k))
    (ha_h2 : ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a i k‖ ^ 2)
    (hs_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2)
    (hc_h3 : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c k‖ ^ 2) :
    (∀ k : Mode3, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat c (-k) =
      starRingEnd ℂ (concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat c k)) ∧
    Summable fun k : Mode3 ↦
      modeWeight L₁ L₂ h 1 k * ‖concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat c k‖ ^ 2 := by
  have hherm_r : ∀ k : Mode3, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat c (-k) =
      starRingEnd ℂ (concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat c k) := fun k ↦ by
    have hch := convect3DCoeff_herm L₁ L₂ h (uh := anisoHoriz a)
      (fun j m ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha_herm 0 m
        · simpa only [Fin.mk_one, anisoHoriz_one] using ha_herm 1 m)
      (ha_herm 2) hc_herm k
    simp only [concModalRHS_apply, anisoViscCoeff_neg, hc_herm, hch, ha_herm 2, hs_herm,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal]
  refine ⟨hherm_r, ?_⟩
  let Kmax : ℝ := max (ε * K₁) (max K₂ K₃)
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le (mul_pos hε0 hK₁) (le_max_left _ _)
  have hc_g2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖c k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k)
        (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k) (sq_nonneg _))
      hc_h3
  have hconv_h1 : Summable fun k ↦
      modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) c k‖ ^ 2 :=
    (convect3DCoeff_h1_bound_h1_h2 hL₁ hL₂ hh (uh := anisoHoriz a) (u3 := a 2) (g := c)
      (fun j ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha_h2 0
        · simpa only [Fin.mk_one, anisoHoriz_one] using ha_h2 1)
      (ha_h2 2) hc_g2).1
  have ha2_h1 : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖a 2 k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 1 ≤ 2) (ha_h2 2)
  have hs_h1 : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖sHat k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 1 ≤ 2) hs_h2
  have hdom : Summable fun k : Mode3 ↦
      4 * (Kmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖c k‖ ^ 2) +
        modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) c k‖ ^ 2 +
        (1 / h) ^ 2 * (modeWeight L₁ L₂ h 1 k * ‖a 2 k‖ ^ 2) +
        modeWeight L₁ L₂ h 1 k * ‖sHat k‖ ^ 2) :=
    ((((hc_h3.mul_left (Kmax ^ 2)).add hconv_h1).add
      (ha2_h1.mul_left ((1 / h) ^ 2))).add hs_h1).mul_left 4
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le (sq_nonneg _))
    (fun k ↦ ?_) hdom
  rw [concModalRHS_apply]
  have h4 := norm_sq_add4_le (-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * c k)
    (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) c k) (((1 / h : ℝ) : ℂ) * a 2 k) (sHat k)
  have hv_le : modeWeight L₁ L₂ h 1 k *
        ‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * c k‖ ^ 2 ≤
      Kmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖c k‖ ^ 2) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k),
      mul_pow]
    have hv1 := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ε * K₁) (ν₂ := K₂) (ν₃ := K₃)
      L₁ L₂ h k
    have hv2 : anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k ^ 2 ≤
        Kmax ^ 2 * modeWeight L₁ L₂ h 2 k := by
      have hsq := pow_le_pow_left₀
        (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k) hv1 2
      rw [mul_pow] at hsq
      have hmw2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
        rw [modeWeight_def]; nlinarith only [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
      exact hsq.trans (mul_le_mul_of_nonneg_left hmw2 (sq_nonneg Kmax))
    have hmw3 : modeWeight L₁ L₂ h 1 k * modeWeight L₁ L₂ h 2 k = modeWeight L₁ L₂ h 3 k := by
      rw [modeWeight_def, modeWeight_def, modeWeight_def]; ring
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv2 (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le)
      (sq_nonneg ‖c k‖)
    calc modeWeight L₁ L₂ h 1 k * (anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k ^ 2 * ‖c k‖ ^ 2)
        = (modeWeight L₁ L₂ h 1 k * anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k ^ 2) * ‖c k‖ ^ 2 := by
          ring
      _ ≤ (modeWeight L₁ L₂ h 1 k * (Kmax ^ 2 * modeWeight L₁ L₂ h 2 k)) * ‖c k‖ ^ 2 := hm
      _ = Kmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖c k‖ ^ 2) := by rw [← hmw3]; ring
  have hu3_eq : ‖((1 / h : ℝ) : ℂ) * a 2 k‖ ^ 2 = (1 / h) ^ 2 * ‖a 2 k‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hh.le), mul_pow]
  have hm := mul_le_mul_of_nonneg_left h4 (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
  rw [hu3_eq] at hm
  linarith only [hm, hv_le]

/-- $L^2$-in-time integrability of the spectral $L^2$ norm of `concModalRHS` for any local spectral
concentration solution on `[0, T]`. -/
theorem concLocalSol_rhs_l2_int {K₁ K₂ K₃ L₁ L₂ h ε T : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε)
    {a : ℝ → Fin 3 → Mode3 → ℂ} {sHat c₀ : Mode3 → ℂ} {c : ℝ → Mode3 → ℂ}
    (ha_h2 : ∀ t ∈ Icc 0 T, ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2)
    (ha_h2_bdd : ∃ Ba : ℝ, ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Ba)
    (hs_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2)
    (hc : IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T a sHat c₀ c) :
    IntegrableOn
      (fun s ↦ ∑' k : Mode3, ‖concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k‖ ^ 2)
      (Icc 0 T) volume := by
  obtain ⟨Ba_raw, hBa_raw⟩ := ha_h2_bdd
  let Ba : ℝ := max Ba_raw 0
  have hBa_nn : 0 ≤ Ba := le_max_right _ _
  have ha_h2_le : ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a t i k‖ ^ 2) ≤ Ba := fun t ht i ↦
    (hBa_raw t ht i).trans (le_max_left _ _)
  let Kmax : ℝ := max (ε * K₁) (max K₂ K₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  let S2 : ℝ := ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le (mul_pos hε0 hK₁) (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun k ↦
    mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le (sq_nonneg _)
  let C₁ : ℝ := 4 * (Kmax ^ 2 + 9 * S * Ba)
  let C₂ : ℝ := 4 * ((1 / h) ^ 2 * Ba + S2)
  have hdom_int : IntegrableOn
      (fun s ↦ C₁ * (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c s k‖ ^ 2) + C₂)
      (Icc 0 T) volume :=
    (hc.h3_int.const_mul C₁).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hpt_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (Summable fun k : Mode3 ↦ ‖concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k‖ ^ 2) ∧
      (∑' k : Mode3, ‖concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k‖ ^ 2) ≤
        C₁ * (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c s k‖ ^ 2) + C₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hc.h3_ae] with s hs hc3
    have hc_f1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖c s k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (modeFreqSq_le_modeWeight_one k) (sq_nonneg _))
        (summable_modeWeight_mono (by decide : 1 ≤ 3) hc3)
    have hcb := convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
      (uh := anisoHoriz (a s)) (u3 := a s 2) (g := c s)
      (fun j ↦ by
        fin_cases j
        · simpa only [Fin.zero_eta, anisoHoriz_zero] using ha_h2 s hs 0
        · simpa only [Fin.mk_one, anisoHoriz_one] using ha_h2 s hs 1)
      (ha_h2 s hs 2) hc_f1
    have ha2_l2 : Summable fun k ↦ ‖a s 2 k‖ ^ 2 := by
      simpa only [modeWeight_zero, one_mul] using
        summable_modeWeight_mono (by decide : 0 ≤ 2) (ha_h2 s hs 2)
    have hs_l2 : Summable fun k ↦ ‖sHat k‖ ^ 2 := by
      simpa only [modeWeight_zero, one_mul] using
        summable_modeWeight_mono (by decide : 0 ≤ 2) hs_h2
    have hpt : ∀ k, ‖concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k‖ ^ 2 ≤
        4 * (Kmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖c s k‖ ^ 2) +
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (c s) k‖ ^ 2 +
          (1 / h) ^ 2 * ‖a s 2 k‖ ^ 2 + ‖sHat k‖ ^ 2) := fun k ↦ by
      rw [concModalRHS_apply]
      have h4 := norm_sq_add4_le (-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * c s k)
        (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (c s) k)
        (((1 / h : ℝ) : ℂ) * a s 2 k) (sHat k)
      have hv_le : ‖-(anisoViscCoeff (ε * K₁) K₂ K₃ L₁ L₂ h k : ℂ) * c s k‖ ^ 2 ≤
          Kmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖c s k‖ ^ 2) := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k),
          mul_pow]
        have hv1 := anisoViscCoeff_le_max_mul_modeFreqSq (ν₁ := ε * K₁) (ν₂ := K₂) (ν₃ := K₃)
          L₁ L₂ h k
        have hsq := pow_le_pow_left₀
          (anisoViscCoeff_nonneg (mul_pos hε0 hK₁).le hK₂.le hK₃.le L₁ L₂ h k) hv1 2
        rw [mul_pow] at hsq
        have hmw3 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 3 k := by
          have h2 : modeFreqSq L₁ L₂ h k ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
            rw [modeWeight_def]; nlinarith only [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
          exact h2.trans (modeWeight_mono_order (by decide : 2 ≤ 3) k)
        exact ((mul_le_mul_of_nonneg_right
          (hsq.trans (mul_le_mul_of_nonneg_left hmw3 (sq_nonneg Kmax))) (sq_nonneg _)).trans_eq
          (by ring))
      have hu3_eq : ‖((1 / h : ℝ) : ℂ) * a s 2 k‖ ^ 2 = (1 / h) ^ 2 * ‖a s 2 k‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hh.le),
          mul_pow]
      rw [hu3_eq] at h4
      linarith only [h4, hv_le]
    have hdom_s : Summable fun k : Mode3 ↦
        4 * (Kmax ^ 2 * (modeWeight L₁ L₂ h 3 k * ‖c s k‖ ^ 2) +
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (c s) k‖ ^ 2 +
          (1 / h) ^ 2 * ‖a s 2 k‖ ^ 2 + ‖sHat k‖ ^ 2) :=
      ((((hc3.mul_left (Kmax ^ 2)).add hcb.1).add
        (ha2_l2.mul_left ((1 / h) ^ 2))).add hs_l2).mul_left 4
    have hss := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom_s
    refine ⟨hss, (hss.tsum_le_tsum hpt hdom_s).trans ?_⟩
    rw [tsum_mul_left,
      (((hc3.mul_left (Kmax ^ 2)).add hcb.1).add (ha2_l2.mul_left ((1 / h) ^ 2))).tsum_add hs_l2,
      ((hc3.mul_left (Kmax ^ 2)).add hcb.1).tsum_add (ha2_l2.mul_left ((1 / h) ^ 2)),
      (hc3.mul_left (Kmax ^ 2)).tsum_add hcb.1, tsum_mul_left, tsum_mul_left]
    have hsum_a : (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz (a s) 0 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖anisoHoriz (a s) 1 k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k * ‖a s 2 k‖ ^ 2) ≤ 3 * Ba := by
      simp only [anisoHoriz_zero, anisoHoriz_one]
      linarith only [ha_h2_le s hs 0, ha_h2_le s hs 1, ha_h2_le s hs 2]
    have hf1_le : (∑' k, modeFreqSq L₁ L₂ h k * ‖c s k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 3 k * ‖c s k‖ ^ 2 :=
      hc_f1.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
        ((modeFreqSq_le_modeWeight_one k).trans (modeWeight_mono_order (by decide : 1 ≤ 3) k))
        (sq_nonneg _)) hc3
    have hconv_le : (∑' k, ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (c s) k‖ ^ 2) ≤
        9 * S * Ba * ∑' k, modeWeight L₁ L₂ h 3 k * ‖c s k‖ ^ 2 :=
      hcb.2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsum_a (by positivity : 0 ≤ 3 * S))
        hf1_le (tsum_nonneg fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
        (by positivity)).trans_eq (by dsimp only [S]; ring))
    have ha2_le : (∑' k, ‖a s 2 k‖ ^ 2) ≤ Ba := by
      have h1 : (∑' k, ‖a s 2 k‖ ^ 2) = ∑' k, modeWeight L₁ L₂ h 0 k * ‖a s 2 k‖ ^ 2 := by
        simp [modeWeight_zero]
      rw [h1]
      exact (tsum_modeWeight_mono (by decide : 0 ≤ 2) (ha_h2 s hs 2)).trans (ha_h2_le s hs 2)
    have hs_le : (∑' k, ‖sHat k‖ ^ 2) ≤ S2 := by
      have h1 : (∑' k, ‖sHat k‖ ^ 2) = ∑' k, modeWeight L₁ L₂ h 0 k * ‖sHat k‖ ^ 2 := by
        simp [modeWeight_zero]
      rw [h1]; exact tsum_modeWeight_mono (by decide : 0 ≤ 2) hs_h2
    have hha : (1 / h) ^ 2 * (∑' k, ‖a s 2 k‖ ^ 2) ≤ (1 / h) ^ 2 * Ba :=
      mul_le_mul_of_nonneg_left ha2_le (sq_nonneg _)
    dsimp only [C₁, C₂]
    linarith only [hconv_le, hha, hs_le]
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ∑' k : Mode3, ‖concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c s) k‖ ^ 2)
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_tsum_of_modeBox
      (fun k ↦ (hc.rhs_int k).aestronglyMeasurable.norm.pow 2) (hpt_ae.mono fun _ h ↦ h.1)
  refine hdom_int.mono' hmeas ?_
  filter_upwards [hpt_ae] with s hs
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact hs.2

private lemma perFourierCoeff_shiftedConcResidual {K₁ K₂ K₃ L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 c dtC sEps : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : Fin 3 → Mode3 → ℂ} {sHat cHat bHat : Mode3 → ℂ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hc : MemPeriodicDomainHk L₁ L₂ h 2 c) (hc_per : IsBoxPeriodic L₁ L₂ h c)
    (hdtC : MemPeriodicDomainHk L₁ L₂ h 1 dtC)
    (hs : MemPeriodicDomainHk L₁ L₂ h 2 sEps)
    (huh_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k = a i.castSucc k)
    (hu3_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k = a 2 k)
    (hc_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h c k = cHat k)
    (hdtC_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h dtC k = bHat k)
    (hs_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h sEps k = sHat k) :
    MemLp (fun x ↦ dtC x + weakConvect3D (periodicBox L₁ L₂ h) uh u3 c x - (1 / h) * u3 x -
      ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
        (weakPartialDeriv (periodicBox L₁ L₂ h) 0 c) x -
      (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 c) x +
        K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 c) x) - sEps x)
      2 (volume.restrict (periodicBox L₁ L₂ h)) ∧
    ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h (fun x ↦ dtC x + weakConvect3D (periodicBox L₁ L₂ h) uh u3 c x -
        (1 / h) * u3 x -
        ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
          (weakPartialDeriv (periodicBox L₁ L₂ h) 0 c) x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 c) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 c) x) - sEps x) k =
      bHat k - concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat cHat k := by
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have hdtC_lp : MemLp dtC 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hdtC.1.mono (by decide))
  have hconv_lp : MemLp (weakConvect3D (periodicBox L₁ L₂ h) uh u3 c) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per (hc.1.mono (by decide))
  have hu3_lp : MemLp u3 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hu3.1.mono (by decide))
  have hlap_lp : MemLp (weakAnisotropicLaplacian (ε * K₁) K₂ K₃ (periodicBox L₁ L₂ h) c) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    memLp_weakAnisotropicLaplacian hc.1
  have hs_lp : MemLp sEps 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp hΩ).mp (hs.1.mono (by decide))
  have hfun_eq : (fun x ↦ dtC x + weakConvect3D (periodicBox L₁ L₂ h) uh u3 c x - (1 / h) * u3 x -
        ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
          (weakPartialDeriv (periodicBox L₁ L₂ h) 0 c) x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 c) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 c) x) - sEps x) =
      (((dtC + weakConvect3D (periodicBox L₁ L₂ h) uh u3 c) - (fun x ↦ (1 / h) * u3 x)) -
        weakAnisotropicLaplacian (ε * K₁) K₂ K₃ (periodicBox L₁ L₂ h) c) - sEps := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, weakAnisotropicLaplacian_apply]
    ring
  rw [hfun_eq]
  refine ⟨(((hdtC_lp.add hconv_lp).sub (hu3_lp.const_mul (1 / h))).sub hlap_lp).sub hs_lp,
    fun k ↦ ?_⟩
  have hah_eq : (fun j : Fin 2 ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x j)) = anisoHoriz a :=
    funext fun j ↦ funext fun m ↦ huh_fc j m
  have ha2_eq : perFourierCoeff L₁ L₂ h u3 = a 2 := funext hu3_fc
  have hc_eq : perFourierCoeff L₁ L₂ h c = cHat := funext hc_fc
  rw [perFourierCoeff_sub (((hdtC_lp.add hconv_lp).sub (hu3_lp.const_mul (1 / h))).sub hlap_lp)
      hs_lp,
    perFourierCoeff_sub ((hdtC_lp.add hconv_lp).sub (hu3_lp.const_mul (1 / h))) hlap_lp,
    perFourierCoeff_sub (hdtC_lp.add hconv_lp) (hu3_lp.const_mul (1 / h)),
    perFourierCoeff_add hdtC_lp hconv_lp,
    hdtC_fc k, perFourierCoeff_weakConvect3D hL₁ hL₂ hh huh huh_per hu3 hu3_per
      (hc.mono (by decide)) hc_per k,
    hah_eq, ha2_eq, hc_eq, perFourierCoeff_const_mul (1 / h) k, hu3_fc k,
    perFourierCoeff_weakAnisotropicLaplacian hL₁ hL₂ hh hc hc_per k, hc_fc k, hs_fc k,
    concModalRHS_apply]
  push_cast
  ring

/-- Forward bridge: matching Fourier modes with `concModalRHS` implies a.e. vanishing of the
shifted anisotropic concentration residual. -/
theorem concResidual_ae_zero_of_fourier {K₁ K₂ K₃ L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 c dtC sEps : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : Fin 3 → Mode3 → ℂ} {sHat cHat : Mode3 → ℂ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hc : MemPeriodicDomainHk L₁ L₂ h 2 c) (hc_per : IsBoxPeriodic L₁ L₂ h c)
    (hdtC : MemPeriodicDomainHk L₁ L₂ h 1 dtC)
    (hs : MemPeriodicDomainHk L₁ L₂ h 2 sEps)
    (huh_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k = a i.castSucc k)
    (hu3_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k = a 2 k)
    (hc_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h c k = cHat k)
    (hdtC_fc : ∀ k : Mode3,
      perFourierCoeff L₁ L₂ h dtC k = concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat cHat k)
    (hs_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h sEps k = sHat k) :
    (fun x ↦ dtC x + weakConvect3D (periodicBox L₁ L₂ h) uh u3 c x - (1 / h) * u3 x -
      ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
        (weakPartialDeriv (periodicBox L₁ L₂ h) 0 c) x -
      (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 c) x +
        K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 c) x) - sEps x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
  obtain ⟨hlp, hfc⟩ := perFourierCoeff_shiftedConcResidual hL₁ hL₂ hh huh huh_per hu3 hu3_per
    hc hc_per hdtC hs huh_fc hu3_fc hc_fc hdtC_fc hs_fc
  refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hlp MemLp.zero fun k ↦ ?_
  rw [hfc k, sub_self, perFourierCoeff_zero]

/-- Backward bridge: a.e. vanishing of the shifted anisotropic concentration residual identifies
the Fourier modes of `dtC` with `concModalRHS`. -/
theorem concModalRHS_eq_of_residual_ae_zero {K₁ K₂ K₃ L₁ L₂ h ε : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 c dtC sEps : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : Fin 3 → Mode3 → ℂ} {sHat cHat bHat : Mode3 → ℂ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hc : MemPeriodicDomainHk L₁ L₂ h 2 c) (hc_per : IsBoxPeriodic L₁ L₂ h c)
    (hdtC : MemPeriodicDomainHk L₁ L₂ h 1 dtC)
    (hs : MemPeriodicDomainHk L₁ L₂ h 2 sEps)
    (huh_fc : ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uh x i) k = a i.castSucc k)
    (hu3_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u3 k = a 2 k)
    (hc_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h c k = cHat k)
    (hdtC_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h dtC k = bHat k)
    (hs_fc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h sEps k = sHat k)
    (hres : (fun x ↦ dtC x + weakConvect3D (periodicBox L₁ L₂ h) uh u3 c x - (1 / h) * u3 x -
      ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
        (weakPartialDeriv (periodicBox L₁ L₂ h) 0 c) x -
      (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 c) x +
        K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 c) x) - sEps x)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) :
    ∀ k : Mode3, bHat k = concModalRHS K₁ K₂ K₃ L₁ L₂ h ε a sHat cHat k := fun k ↦ by
  obtain ⟨_, hfc⟩ := perFourierCoeff_shiftedConcResidual hL₁ hL₂ hh huh huh_per hu3 hu3_per
    hc hc_per hdtC hs huh_fc hu3_fc hc_fc hdtC_fc hs_fc
  have h0 := perFourierCoeff_congr_ae (L₁ := L₁) (L₂ := L₂) (h := h) hres k
  rw [hfc k, perFourierCoeff_zero] at h0
  exact sub_eq_zero.mp h0

end ConcPhysicalBridge

/-! ### 3. Physical-space concentration synthesis and unconditional uniqueness -/

section ConcPhysicalGlobal

/-- Global synthesis of a parity-symmetric periodic strong concentration solution `(cA, dtCA)`
driven by a constructed $\varepsilon$-anisotropic velocity `(uhA, u3A)` with spectral modes `a`. -/
theorem exists_periodicAnisoConc {ν₁ ν₂ ν₃ K₁ K₂ K₃ γ L₁ L₂ h ε : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    {uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₀ sEps : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ T, 0 ≤ T → IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a)
    (huhA_h3 : ∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uhA t))
    (huhA_per : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (uhA t))
    (hu3A_h2 : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3A t))
    (hu3A_per : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (u3A t))
    (huhA_fc : ∀ t, 0 ≤ t → ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uhA t x i) k = a t i.castSucc k)
    (hu3A_fc : ∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3A t) k = a t 2 k)
    (hc₀_mem : MemPeriodicDomainHk L₁ L₂ h 2 c₀)
    (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀) (hc₀_odd : IsOddInZ c₀)
    (hs_mem : MemPeriodicDomainHk L₁ L₂ h 2 sEps)
    (hs_per : IsBoxPeriodic L₁ L₂ h sEps) (hs_odd : IsOddInZ sEps) :
    ∃ (cA dtCA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (cSpec : ℝ → Mode3 → ℂ),
      (∀ T, 0 ≤ T → IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T a
        (perFourierCoeff L₁ L₂ h sEps) (perFourierCoeff L₁ L₂ h c₀) cSpec) ∧
      (∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (cA t) k = cSpec t k) ∧
      cA 0 = c₀ ∧
      (∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (cA t) ∧ IsOddInZ (cA t)) ∧
      (∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (cA t)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (cA t)) ∧
      (∀ T, 0 ≤ T → IntegrableOn
        (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (cA t)) (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (dtCA t)) ∧
      HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) cA dtCA ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        (fun x ↦ dtCA t x + weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (cA t) x -
          (1 / h) * u3A t x -
          ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
            (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (cA t)) x -
          (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
              (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cA t)) x +
            K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cA t)) x) - sEps x)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
  classical
  let sHat : Mode3 → ℂ := perFourierCoeff L₁ L₂ h sEps
  let c₀Hat : Mode3 → ℂ := perFourierCoeff L₁ L₂ h c₀
  have hs_herm : ∀ k : Mode3, sHat (-k) = starRingEnd ℂ (sHat k) := perFourierCoeff_neg sEps
  have hs_odd_hat : ∀ k : Mode3, sHat (modeVertReflect k) = -sHat k :=
    perFourierCoeff_vertReflect_of_odd hs_odd
  have hs_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖sHat k‖ ^ 2 :=
    summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hs_mem hs_per.isBoxPeriodicAE
  have hc₀_herm : ∀ k : Mode3, c₀Hat (-k) = starRingEnd ℂ (c₀Hat k) := perFourierCoeff_neg c₀
  have hc₀_odd_hat : ∀ k : Mode3, c₀Hat (modeVertReflect k) = -c₀Hat k :=
    perFourierCoeff_vertReflect_of_odd hc₀_odd
  have hc₀_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c₀Hat k‖ ^ 2 :=
    summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hc₀_mem hc₀_per.isBoxPeriodicAE
  obtain ⟨cSpec, hcSpec⟩ := exists_spectralConcGlobalSol hν₁ hν₂ hν₃ hK₁ hK₂ hK₃ hL₁ hL₂ hh
    hε0 hε1 ha hs_herm hs_odd_hat hs_h2 hc₀_herm hc₀_odd_hat hc₀_h2
  let cA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    if t = 0 then c₀ else fourierEval L₁ L₂ h (cSpec t)
  have hrhs_ex : ∀ (t : ℝ),
      0 < t ∧ Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖cSpec t k‖ ^ 2) →
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
        MemPeriodicDomainHk L₁ L₂ h 1 f ∧ IsBoxPeriodicAE L₁ L₂ h f ∧
        ∀ k : Mode3, perFourierCoeff L₁ L₂ h f k =
          concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a t) sHat (cSpec t) k := fun t ht ↦ by
    have htm : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
    have ha_t := ha t ht.1.le
    have hc_t := hcSpec t ht.1.le
    have hprops := concModalRHS_props hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 (ha_t.herm t htm) hs_herm
      (hc_t.herm t htm) (ha_t.h2 t htm) hs_h2 ht.2
    obtain ⟨f, hf1, hfper, hffc, _⟩ := exists_memPeriodicDomainHk_of_summable_modeWeight
      hL₁ hL₂ hh 1 hprops.1 hprops.2
    exact ⟨f, hf1, hfper, hffc⟩
  let dtCA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    if ht : 0 < t ∧ Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖cSpec t k‖ ^ 2) then
      Classical.choose (hrhs_ex t ht)
    else 0
  have hpos_ae_Icc : ∀ {T : ℝ}, 0 ≤ T → ∀ᵐ t ∂volume.restrict (Icc 0 T), (0 : ℝ) < t :=
    fun {T} _ ↦ by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton (0 : ℝ))
      exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp ht.1) ht.2.1)
  have hgood_Icc : ∀ {T : ℝ}, 0 ≤ T → ∀ᵐ t ∂volume.restrict (Icc 0 T),
      0 < t ∧ Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖cSpec t k‖ ^ 2) :=
    fun {T} hT ↦ (hpos_ae_Icc hT).and (hcSpec T hT).h3_ae
  have hgood_Ici : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      0 < t ∧ Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖cSpec t k‖ ^ 2) :=
    ae_restrict_Ici_of_forall_Icc fun n ↦ hgood_Icc (by positivity)
  have hcA_props : ∀ t, 0 ≤ t →
      IsBoxPeriodic L₁ L₂ h (cA t) ∧ IsOddInZ (cA t) ∧ MemPeriodicDomainHk L₁ L₂ h 2 (cA t) ∧
      ∀ k : Mode3, perFourierCoeff L₁ L₂ h (cA t) k = cSpec t k := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [cA, ↓reduceIte, (hcSpec 0 le_rfl).init]
      exact ⟨hc₀_per, hc₀_odd, hc₀_mem, fun _ ↦ rfl⟩
    · simp only [cA, ht0, ↓reduceIte]
      have hct := hcSpec t ht
      have htm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
      obtain ⟨hm, _, hp, hfc⟩ := fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl
        (hct.herm t htm) (hct.h2 t htm)
      exact ⟨hp, isOddInZ_fourierEval (hct.odd t htm), hm, hfc⟩
  have hcA_h3_of_good : ∀ {t : ℝ},
      0 < t ∧ Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖cSpec t k‖ ^ 2) →
      MemPeriodicDomainHk L₁ L₂ h 3 (cA t) := fun {t} ht ↦ by
    simp only [cA, ht.1.ne', ↓reduceIte]
    have hct := hcSpec t ht.1.le
    exact (fourierEval_props hL₁ hL₂ hh (s := 3) (by decide) (hct.herm t ⟨ht.1.le, le_rfl⟩) ht.2).1
  have hdtCA_of_good : ∀ {t : ℝ},
      0 < t ∧ Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖cSpec t k‖ ^ 2) →
      MemPeriodicDomainHk L₁ L₂ h 1 (dtCA t) ∧
      ∀ k : Mode3, perFourierCoeff L₁ L₂ h (dtCA t) k =
        concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a t) sHat (cSpec t) k := fun {t} ht ↦ by
    have hsp := Classical.choose_spec (hrhs_ex t ht)
    simp only [dtCA, ht]
    exact ⟨hsp.1, hsp.2.2⟩
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have hcA_h3_int : ∀ T, 0 ≤ T → IntegrableOn
      (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (cA t)) (Icc 0 T) volume := by
    intro T hT
    have hmeas : AEStronglyMeasurable
        (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (cA t))
        (volume.restrict (Icc 0 T)) :=
      aestronglyMeasurable_domainHkNormSq_of_fourier hL₁ hL₂ hh (s := 3) (a := cSpec)
        (fun k ↦ ((hcSpec T hT).cont k).aestronglyMeasurable measurableSet_Icc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc, hgood_Icc hT] with t ht hgt
          exact ⟨hcA_h3_of_good hgt, (hcA_props t ht.1).1.isBoxPeriodicAE,
            (hcA_props t ht.1).2.2.2⟩)
    refine ((hcSpec T hT).h3_int.const_mul (boxVolume L₁ L₂ h)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgood_Icc hT] with t ht hgt
    rw [Real.norm_of_nonneg (domainHkNormSq_nonneg _ _ _)]
    have hle := domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh (hcA_h3_of_good hgt)
      (hcA_props t ht.1).1.isBoxPeriodicAE
    rw [fourierHkSq_def] at hle
    exact hle.trans_eq (by
      congr 1; exact tsum_congr fun k ↦ by rw [(hcA_props t ht.1).2.2.2 k])
  have hwt_cA : HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) cA dtCA := by
    intro T hT
    have haT := ha T hT
    have hcT := hcSpec T hT
    have ha_bdd := anisoLocalSol_comp_h2_bdd hε0 hε1 haT
    refine hasScalarWeakTimeDerivOn_of_modal_integral hL₁ hL₂ hh hT
      (fun t ht ↦ (memDomainHk_zero_iff_memLp hΩ).mp
        ((hcA_props t ht.1).2.2.1.1.mono (by decide)))
      ((hgood_Icc hT).mono fun s hgs ↦ (memDomainHk_zero_iff_memLp hΩ).mp
        ((hdtCA_of_good hgs).1.1.mono (by decide)))
      ?_ (fun k ↦ ?_) (fun k t ht ↦ ?_) T ⟨hT, le_rfl⟩
    · refine (concLocalSol_rhs_l2_int hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0 haT.h2 ha_bdd hs_h2 hcT).congr ?_
      filter_upwards [hgood_Icc hT] with s hgs
      exact tsum_congr fun k ↦ by rw [(hdtCA_of_good hgs).2 k]
    · refine (hcT.rhs_int k).congr ?_
      filter_upwards [hgood_Icc hT] with s hgs
      exact ((hdtCA_of_good hgs).2 k).symm
    · rw [(hcA_props t ht.1).2.2.2 k, (hcA_props 0 le_rfl).2.2.2 k, hcT.eq_int t ht k, hcT.init]
      congr 1
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      have hae_oo : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
          0 < s ∧ Summable (fun m : Mode3 ↦ modeWeight L₁ L₂ h 3 m * ‖cSpec s m‖ ^ 2) :=
        ae_mono (Measure.restrict_mono hsub le_rfl) (hgood_Icc hT)
      exact ((ae_restrict_iff' measurableSet_Ioo).mp hae_oo).mono
        fun s hs_oo hs_mem ↦ ((hdtCA_of_good (hs_oo hs_mem)).2 k).symm
  have hres_ae : ∀ᵐ t ∂volume.restrict (Ici 0),
      (fun x ↦ dtCA t x + weakConvect3D (periodicBox L₁ L₂ h) (uhA t) (u3A t) (cA t) x -
        (1 / h) * u3A t x -
        ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
          (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (cA t)) x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cA t)) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cA t)) x) - sEps x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
    filter_upwards [hgood_Ici] with t hgt
    have hc_p := hcA_props t hgt.1.le
    have hdt_p := hdtCA_of_good hgt
    exact concResidual_ae_zero_of_fourier hL₁ hL₂ hh
      ((huhA_h3 t hgt.1.le).mono (by decide)) (huhA_per t hgt.1.le)
      (hu3A_h2 t hgt.1.le) (hu3A_per t hgt.1.le)
      hc_p.2.2.1 hc_p.1 hdt_p.1 hs_mem
      (huhA_fc t hgt.1.le) (hu3A_fc t hgt.1.le) hc_p.2.2.2 hdt_p.2 (fun _ ↦ rfl)
  exact ⟨cA, dtCA, cSpec, hcSpec, fun t ht ↦ (hcA_props t ht).2.2.2, by simp [cA],
    fun t ht ↦ ⟨(hcA_props t ht).1, (hcA_props t ht).2.1⟩,
    fun t ht ↦ (hcA_props t ht).2.2.1, hgood_Ici.mono fun _ hgt ↦ hcA_h3_of_good hgt,
    hcA_h3_int, hgood_Ici.mono fun _ hgt ↦ (hdtCA_of_good hgt).1, hwt_cA, hres_ae⟩

/-- Unconditional almost-everywhere uniqueness of the physical concentration field `c'` for any
periodic $\varepsilon$-anisotropic strong solution whose velocity agrees a.e. with `(uhA, u3A)`. -/
theorem anisotropic_conc_unique {ν₁ ν₂ ν₃ K₁ K₂ K₃ γ L₁ L₂ h ε : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    {uhA : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3A cA : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {cSpec : ℝ → Mode3 → ℂ} {c₀ sEps : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ T, 0 ≤ T → IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a)
    (hcSpec : ∀ T, 0 ≤ T → IsSpectralConcLocalSol K₁ K₂ K₃ L₁ L₂ h ε T a
      (perFourierCoeff L₁ L₂ h sEps) (perFourierCoeff L₁ L₂ h c₀) cSpec)
    (huhA_fc : ∀ t, 0 ≤ t → ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uhA t x i) k = a t i.castSucc k)
    (hu3A_fc : ∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3A t) k = a t 2 k)
    (hcA_fc : ∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (cA t) k = cSpec t k)
    (hcA_h2 : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (cA t))
    (hs_mem : MemPeriodicDomainHk L₁ L₂ h 2 sEps)
    {uh' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3' c' dtC' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hvel_eq : ∀ t, 0 ≤ t →
      uh' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] uhA t ∧
      u3' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u3A t)
    (huh'_h3 : ∀ t, 0 ≤ t → MemPeriodicHorizHk L₁ L₂ h 3 (uh' t))
    (huh'_per : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (uh' t))
    (hu3'_h2 : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (u3' t))
    (hu3'_per : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (u3' t))
    (hc'0 : c' 0 = c₀)
    (hc'_per : ∀ t, 0 ≤ t → IsBoxPeriodic L₁ L₂ h (c' t))
    (hc'_h2 : ∀ t, 0 ≤ t → MemPeriodicDomainHk L₁ L₂ h 2 (c' t))
    (hc'_h3_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 3 (c' t))
    (hc'_h3_int : ∀ T, 0 ≤ T → IntegrableOn
      (fun t ↦ domainHkNormSq (periodicBox L₁ L₂ h) 3 (c' t)) (Icc 0 T))
    (hdtC'_ae : ∀ᵐ t ∂volume.restrict (Ici 0), MemPeriodicDomainHk L₁ L₂ h 1 (dtC' t))
    (hwt_c' : HasScalarWeakTimeDerivGlobal (periodicBox L₁ L₂ h) c' dtC')
    (hres' : ∀ᵐ t ∂volume.restrict (Ici 0),
      (fun x ↦ dtC' t x + weakConvect3D (periodicBox L₁ L₂ h) (uh' t) (u3' t) (c' t) x -
        (1 / h) * u3' t x -
        ε * K₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
          (weakPartialDeriv (periodicBox L₁ L₂ h) 0 (c' t)) x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c' t)) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c' t)) x) - sEps x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) :
    ∀ t : ℝ, 0 ≤ t → c' t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] cA t := by
  intro T hT
  have hΩ := isOpen_periodicBox L₁ L₂ h
  have hvol_pos := boxVolume_pos hL₁ hL₂ hh
  have haT := ha T hT
  have hcT := hcSpec T hT
  let sHat : Mode3 → ℂ := perFourierCoeff L₁ L₂ h sEps
  let c₀Hat : Mode3 → ℂ := perFourierCoeff L₁ L₂ h c₀
  let c'Hat : ℝ → Mode3 → ℂ := fun t ↦ perFourierCoeff L₁ L₂ h (c' t)
  let b'Hat : ℝ → Mode3 → ℂ := fun t ↦ perFourierCoeff L₁ L₂ h (dtC' t)
  have hsubIcc : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ ht ↦ ht.1
  have hc'_lp : ∀ t ∈ Icc 0 T, MemLp (c' t) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    fun t ht ↦ (memDomainHk_zero_iff_memLp hΩ).mp ((hc'_h2 t ht.1).1.mono (by decide))
  have hdtC'_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      MemLp (dtC' s) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsubIcc le_rfl) hdtC'_ae] with s hs
    exact (memDomainHk_zero_iff_memLp hΩ).mp (hs.1.mono (by decide))
  have hwt_on : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c' dtC' :=
    fun t ht ↦ hwt_c' t ht.1
  have hb'_eq_int : ∀ k : Mode3,
      IntegrableOn (fun s ↦ b'Hat s k) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, c'Hat t k = c'Hat 0 k + ∫ s in Ioo 0 t, b'Hat s k := fun k ↦
    perFourierCoeff_sub_eq_integral_of_hasScalarWeakTimeDerivOn hT hwt_on hc'_lp hdtC'_lp k
  have hc'0_hat : c'Hat 0 = c₀Hat := by ext k; dsimp only [c'Hat, c₀Hat]; rw [hc'0]
  have huh'_fc : ∀ t, 0 ≤ t → ∀ (i : Fin 2) (k : Mode3),
      perFourierCoeff L₁ L₂ h (fun x ↦ uh' t x i) k = a t i.castSucc k := fun t ht i k ↦ by
    have hae_i : (fun x ↦ uh' t x i) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        (fun x ↦ uhA t x i) :=
      (hvel_eq t ht).1.mono fun x hx ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hx
    rw [perFourierCoeff_congr_ae hae_i k, huhA_fc t ht i k]
  have hu3'_fc : ∀ t, 0 ≤ t → ∀ k : Mode3, perFourierCoeff L₁ L₂ h (u3' t) k = a t 2 k :=
    fun t ht k ↦ by rw [perFourierCoeff_congr_ae (hvel_eq t ht).2 k, hu3A_fc t ht k]
  have hb'_eq_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ k : Mode3,
      b'Hat s k = concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c'Hat s) k := by
    have hdt_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hdtC'_ae
    have hres_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hres'
    filter_upwards [ae_restrict_mem measurableSet_Icc, hdt_T, hres_T] with s hs hdt_s hres_s
    exact concModalRHS_eq_of_residual_ae_zero hL₁ hL₂ hh
      ((huh'_h3 s hs.1).mono (by decide)) (huh'_per s hs.1)
      (hu3'_h2 s hs.1) (hu3'_per s hs.1)
      (hc'_h2 s hs.1) (hc'_per s hs.1) hdt_s hs_mem
      (huh'_fc s hs.1) (hu3'_fc s hs.1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hres_s
  have hc'_rhs_int : ∀ k : Mode3,
      IntegrableOn (fun s ↦ concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c'Hat s) k)
        (Icc 0 T) volume := fun k ↦
    (hb'_eq_int k).1.congr (hb'_eq_ae.mono fun _ hs ↦ hs k)
  have hc'_eq_rhs : ∀ t ∈ Icc 0 T, ∀ k : Mode3,
      c'Hat t k = c₀Hat k +
        ∫ s in Ioo 0 t, concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c'Hat s) k := fun t ht k ↦ by
    rw [(hb'_eq_int k).2 t ht, hc'0_hat]
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hae_oo : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        ∀ k : Mode3, b'Hat s k = concModalRHS K₁ K₂ K₃ L₁ L₂ h ε (a s) sHat (c'Hat s) k :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hb'_eq_ae
    exact ((ae_restrict_iff' measurableSet_Ioo).mp hae_oo).mono fun s hs_oo hs_mem ↦ hs_oo hs_mem k
  have hc'_h2_hat : ∀ t ∈ Icc 0 T, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖c'Hat t k‖ ^ 2 :=
    fun t ht ↦ summable_modeWeight_perFourierCoeff hL₁ hL₂ hh (hc'_h2 t ht.1)
      (hc'_per t ht.1).isBoxPeriodicAE
  have hc'_h3_hat_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖c'Hat s k‖ ^ 2 := by
    have h3_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hc'_h3_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, h3_T] with s hs h3_s
    exact summable_modeWeight_perFourierCoeff hL₁ hL₂ hh h3_s (hc'_per s hs.1).isBoxPeriodicAE
  have hc'_h3_hat_int : IntegrableOn
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c'Hat s k‖ ^ 2) (Icc 0 T) volume := by
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖c'Hat s k‖ ^ 2)
        (volume.restrict (Icc 0 T)) := by
      refine aestronglyMeasurable_tsum_of_modeBox (fun k ↦ ?_) hc'_h3_hat_ae
      have hcont : ContinuousOn (fun s ↦ c'Hat s k) (Icc 0 T) :=
        continuousOn_of_eq_add_integral (hb'_eq_int k).1 fun s hs ↦ (hb'_eq_int k).2 s hs
      exact ((hcont.norm.pow 2).const_mul (modeWeight L₁ L₂ h 3 k)).aestronglyMeasurable
        measurableSet_Icc
    let C3 : ℝ := (6 : ℝ) ^ 3 / boxVolume L₁ L₂ h
    refine ((hc'_h3_int T hT).const_mul C3).mono' hmeas ?_
    have h3_T := ae_mono (Measure.restrict_mono hsubIcc le_rfl) hc'_h3_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, h3_T] with s hs h3_s
    rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦
      mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 3 k).le (sq_nonneg _))]
    have hbd := fourierHkSq_le_mul_domainHkNormSq hL₁ hL₂ hh h3_s (hc'_per s hs.1).isBoxPeriodicAE
    rw [fourierHkSq_def] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hvol_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by dsimp only [C3]; ring)
  have ha_bdd := anisoLocalSol_comp_h2_bdd hε0 hε1 haT
  have hspec_eq := spectralConc_unique_on_Icc hK₁ hK₂ hK₃ hL₁ hL₂ hh hε0
    haT.herm haT.div haT.h2 ha_bdd hc'0_hat hcT.init hc'_h2_hat hcT.h2
    hc'_h3_hat_ae hcT.h3_ae hc'_h3_hat_int hcT.h3_int hc'_rhs_int hcT.rhs_int
    hc'_eq_rhs hcT.eq_int T ⟨hT, le_rfl⟩
  refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh (hc'_lp T ⟨hT, le_rfl⟩)
    ((memDomainHk_zero_iff_memLp hΩ).mp ((hcA_h2 T hT).1.mono (by decide))) fun k ↦ ?_
  rw [hcA_fc T hT k]
  exact congrFun hspec_eq k

end ConcPhysicalGlobal

end

end TauCeti.PDE

end
