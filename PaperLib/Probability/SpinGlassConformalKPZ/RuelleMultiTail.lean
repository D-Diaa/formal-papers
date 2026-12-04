module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleMulti

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Vector-Leaf Ruelle Cascade Uniform Small-`t` and Large-`t` Tail Bounds

Generalizes `ruelle_one_sub_exp_le` and `ruelle_exp_neg_le` to vector-valued Gaussian
increments `RuelleVecState k B M` uniformly over all positive branching vectors `B : Fin k → ℕ`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Uniform small-`t` upper bound for `ruelleVecTreeZ` -/

section VecSmallTBound

private lemma integral_one_sub_ruelleVec {k M : ℕ} (B : Fin k → ℕ) (f : RuelleVecState k B M → ℝ)
    (hf : Integrable f (ruelleVecMeasure k B M)) :
    ∫ ω : RuelleVecState k B M, (1 - f ω) ∂ruelleVecMeasure k B M =
      1 - ∫ ω : RuelleVecState k B M, f ω ∂ruelleVecMeasure k B M := by
  rw [integral_sub (integrable_const_ruelleVec B 1) hf, integral_const_ruelleVec]

/-- Uniform small-`t` upper bound on `𝔼[1 - exp(-t * ruelleVecTreeZ)]` across all branching
vectors `B` (`PosBranching B`). -/
theorem ruelleVec_one_sub_exp_le :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ)
      {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ},
      StrictRuelleWeights m → AdmissibleVecLeaf G A C →
      ∃ D₀ ≥ 0, ∀ (B : Fin k → ℕ), PosBranching B →
        ∀ (x : Fin M → ℝ) {t : ℝ}, 0 ≤ t →
        ∫ ω : RuelleVecState k B M, (1 - Real.exp (-t * ruelleVecTreeZ m a B G x ω))
          ∂ruelleVecMeasure k B M ≤
          D₀ * Real.exp (∑ j : Fin M, C j * |x j|) * t ^ topWeight k m
  | 0, M, _, _, G, A, C, _, hG =>
      ⟨Real.exp A, (Real.exp_pos _).le, fun B _ x t ht ↦ by
        simp only [ruelleVecMeasure, ruelleVecTreeZ, topWeight, Real.rpow_one]
        rw [integral_dirac _ (0 : RuelleVecState 0 B M)]
        have h1 : 1 - Real.exp (-t * G x) ≤ t * G x := by
          linarith [Real.add_one_le_exp (-t * G x)]
        have h2 : t * G x ≤ Real.exp A * Real.exp (∑ j : Fin M, C j * |x j|) * t := by
          have hg := (hG.2.2 x).2
          rw [Real.exp_add] at hg
          nlinarith [Real.exp_pos A, Real.exp_pos (∑ j : Fin M, C j * |x j|)]
        exact h1.trans h2⟩
  | k + 1, M, m, a, G, A, C, hm, hG => by
      let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → Fin M → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      obtain ⟨D_sub, hD_sub_nn, hsub⟩ := ruelleVec_one_sub_exp_le m' a' hm' hG
      have hm0 : 0 < m 0 := (hm.1 0).1
      have hm0_lt_one : m 0 < 1 := (hm.1 0).2
      have hm0_lt_top : m 0 < topWeight k m' := by
        cases k with
        | zero => exact hm0_lt_one
        | succ k' => exact hm.2 (Fin.succ_pos 0)
      set C_pow := (paretoPowConst (m 0))⁻¹ * (D_sub / (topWeight k m' - m 0) + 1 / m 0)
      have hC_pow_nn : 0 ≤ C_pow := by
        have hp := paretoPowConst_pos hm0 hm0_lt_one
        have hd : 0 < topWeight k m' - m 0 := sub_pos.mpr hm0_lt_top
        positivity
      set I_z := ∫ z : Fin M → ℝ, Real.exp (∑ j : Fin M, (C j * |a 0 j|) * |z j|) ∂γM
      have hIz_nn : 0 ≤ I_z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      refine ⟨Real.Gamma (1 - m 0) * C_pow * I_z,
        mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hm0_lt_one)).le hC_pow_nn)
          hIz_nn, fun B hB x t ht ↦ ?_⟩
      let B' := B ∘ Fin.succ
      have hB' : PosBranching B' := posBranching_succ hB
      have hrpow_bound (y : Fin M → ℝ) :
          Integrable (fun ω' ↦ ruelleVecTreeZ m' a' B' G y ω' ^ m 0)
              (ruelleVecMeasure k B' M) ∧
            ∫ ω', ruelleVecTreeZ m' a' B' G y ω' ^ m 0 ∂ruelleVecMeasure k B' M ≤
              C_pow * Real.exp (∑ j : Fin M, C j * |y j|) := by
        let μ₁ := ruelleVecMeasure k B' M
        let μ₂ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
        let F : RuelleVecState k B' M × ℝ → ℝ := fun q ↦
          q.2 ^ (-m 0 - 1) * (1 - Real.exp (-q.2 * ruelleVecTreeZ m' a' B' G y q.1))
        have hF_meas : Measurable F :=
          (measurable_snd.pow_const (-m 0 - 1)).mul
            (measurable_const.sub (Real.measurable_exp.comp
              ((measurable_snd.neg).mul ((measurable_ruelleVecTreeZ m' a' B' hG.1 y).comp
                measurable_fst))))
        have h1_ioc : IntegrableOn (fun s : ℝ ↦ (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) *
            s ^ (topWeight k m' - m 0 - 1)) (Set.Ioc 0 1) volume :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < topWeight k m' - m 0 - 1)).1.const_mul _
        have h2_ioi : IntegrableOn (fun s : ℝ ↦ s ^ (-m 0 - 1)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
          ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
          · intro hs; exact (le_or_gt s 1).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ h)
          · rintro (⟨hs, _⟩ | hs)
            · exact hs
            · linarith
        have hint_ioc : IntegrableOn (fun s : ℝ ↦
            if s ≤ 1 then
              (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
            else s ^ (-m 0 - 1)) (Set.Ioc 0 1) volume :=
          h1_ioc.congr_fun (fun s hs ↦ by dsimp only; simp [hs.2]) measurableSet_Ioc
        have hint_ioi : IntegrableOn (fun s : ℝ ↦
            if s ≤ 1 then
              (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
            else s ^ (-m 0 - 1)) (Set.Ioi 1) volume :=
          h2_ioi.congr_fun (fun s hs ↦ by dsimp only; simp [not_le.mpr hs]) measurableSet_Ioi
        have hbound_int : IntegrableOn (fun s : ℝ ↦
            if s ≤ 1 then
              (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
            else s ^ (-m 0 - 1)) (Set.Ioi (0 : ℝ)) volume := by
          rw [hsplit]
          exact hint_ioc.union hint_ioi
        have hbound_val : ∫ s in Set.Ioi (0 : ℝ),
            (if s ≤ 1 then
              (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
             else s ^ (-m 0 - 1)) =
            D_sub * Real.exp (∑ j : Fin M, C j * |y j|) / (topWeight k m' - m 0) + 1 / m 0 := by
          have hI1 : ∫ s in Set.Ioc (0 : ℝ) 1,
              (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1) =
              D_sub * Real.exp (∑ j : Fin M, C j * |y j|) / (topWeight k m' - m 0) := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
              _root_.integral_rpow (Or.inl (by linarith))]
            have hne : topWeight k m' - m 0 ≠ 0 := (sub_pos.mpr hm0_lt_top).ne'
            have hex : topWeight k m' - m 0 - 1 + 1 = topWeight k m' - m 0 := by ring
            rw [hex, Real.one_rpow, Real.zero_rpow hne]; ring
          have hI2 : ∫ s in Set.Ioi (1 : ℝ), s ^ (-m 0 - 1) = 1 / m 0 := by
            have := integral_Ioi_rpow_of_lt (a := -m 0 - 1) (c := 1) (by linarith) zero_lt_one
            rw [this, Real.one_rpow]
            have hne : m 0 ≠ 0 := hm0.ne'
            field_simp [hne]; ring
          have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
            Set.disjoint_left.mpr fun s hs1 hs2 ↦ by linarith [hs1.2, Set.mem_Ioi.mp hs2]
          have hc1 : ∫ s in Set.Ioc (0 : ℝ) 1,
              (if s ≤ 1 then
                (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
               else s ^ (-m 0 - 1)) =
              ∫ s in Set.Ioc (0 : ℝ) 1,
                (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1) :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.2]
          have hc2 : ∫ s in Set.Ioi (1 : ℝ),
              (if s ≤ 1 then
                (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
               else s ^ (-m 0 - 1)) =
              ∫ s in Set.Ioi (1 : ℝ), s ^ (-m 0 - 1) :=
            setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by simp [not_le.mpr hs]
          rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi,
            hc1, hc2, hI1, hI2]
        have hF_lint : ∫⁻ q, ‖F q‖ₑ ∂(μ₁.prod μ₂) < ⊤ := by
          rw [lintegral_prod_symm (fun q ↦ ‖F q‖ₑ) hF_meas.eNorm.aemeasurable]
          have hinner_le : ∀ s ∈ Set.Ioi (0 : ℝ),
              ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ ≤ ENNReal.ofReal (if s ≤ 1 then
                (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
                else s ^ (-m 0 - 1)) := by
            intro s hs
            have hs0 : 0 < s := hs
            have hs_int : Integrable (fun ω' ↦ F (ω', s)) μ₁ :=
              ((integrable_const (1 : ℝ)).sub (integrable_ruelleVec_exp_neg m' a' B' hG.1
                (admissibleVecLeaf_pos hG) hB' y hs0.le)).const_mul (s ^ (-m 0 - 1))
            have hae_nn : ∀ᵐ ω' ∂μ₁, 0 ≤ F (ω', s) :=
              (ae_ruelleVecTreeZ_pos m' a' B' (admissibleVecLeaf_pos hG) hB' y).mono
                fun ω' hω' ↦ by
                refine mul_nonneg (Real.rpow_nonneg hs0.le _) ?_
                have hneg : -s * ruelleVecTreeZ m' a' B' G y ω' ≤ 0 := by nlinarith
                linarith [Real.exp_le_one_iff.mpr hneg]
            have heq : ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ =
                ENNReal.ofReal (∫ ω', F (ω', s) ∂μ₁) := by
              calc ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁
                  = ∫⁻ ω', ENNReal.ofReal (F (ω', s)) ∂μ₁ := by
                    refine lintegral_congr_ae (hae_nn.mono fun ω' hω' ↦ ?_)
                    dsimp only
                    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω']
                _ = ENNReal.ofReal (∫ ω', F (ω', s) ∂μ₁) :=
                    (ofReal_integral_eq_lintegral_ofReal hs_int hae_nn).symm
            rw [heq]
            apply ENNReal.ofReal_le_ofReal
            have hid : ∫ ω', F (ω', s) ∂μ₁ =
                s ^ (-m 0 - 1) *
                  ∫ ω', (1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω')) ∂μ₁ := by
              dsimp only [F]
              rw [integral_const_mul]
            rw [hid]
            split_ifs with hs1
            · have hsub_s := hsub B' hB' y hs0.le
              have hle :=
                mul_le_mul_of_nonneg_left hsub_s (Real.rpow_nonneg hs0.le (-m 0 - 1))
              refine hle.trans_eq ?_
              have hpow : s ^ (-m 0 - 1) * s ^ topWeight k m' = s ^ (topWeight k m' - m 0 - 1) := by
                rw [← Real.rpow_add hs0]; ring_nf
              calc s ^ (-m 0 - 1) *
                    (D_sub * Real.exp (∑ j : Fin M, C j * |y j|) * s ^ topWeight k m')
                  = (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) *
                      (s ^ (-m 0 - 1) * s ^ topWeight k m') := by ring
                _ = (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) *
                      s ^ (topWeight k m' - m 0 - 1) := by rw [hpow]
            · have hle1 :
                  ∫ ω', (1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω')) ∂μ₁ ≤ 1 := by
                have hpt :
                    ∀ᵐ ω' ∂μ₁, 1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω') ≤ 1 :=
                  (ae_ruelleVecTreeZ_pos m' a' B' (admissibleVecLeaf_pos hG) hB' y).mono
                    fun ω' _ ↦ by linarith [Real.exp_pos (-s * ruelleVecTreeZ m' a' B' G y ω')]
                have hint1 := (integrable_const (1 : ℝ)).sub
                  (integrable_ruelleVec_exp_neg m' a' B' hG.1
                    (admissibleVecLeaf_pos hG) hB' y hs0.le)
                exact (integral_mono_ae hint1 (integrable_const _) hpt).trans_eq (by
                  rw [integral_const, probReal_univ, one_smul])
              nlinarith [Real.rpow_nonneg hs0.le (-m 0 - 1)]
          calc ∫⁻ s, ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ ∂μ₂
              ≤ ∫⁻ s, ENNReal.ofReal (if s ≤ 1 then
                  (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
                  else s ^ (-m 0 - 1)) ∂μ₂ :=
                lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_le)
            _ < ⊤ := by
                rw [← ofReal_integral_eq_lintegral_ofReal hbound_int
                  (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
                    dsimp only
                    split_ifs
                    · exact mul_nonneg (mul_nonneg hD_sub_nn (Real.exp_pos _).le)
                        (Real.rpow_nonneg hs.le _)
                    · exact Real.rpow_nonneg hs.le _)]
                exact ENNReal.ofReal_lt_top
        have hF_int : Integrable F (μ₁.prod μ₂) := ⟨hF_meas.aestronglyMeasurable, hF_lint⟩
        have hleft :
            (fun ω' ↦ paretoPowConst (m 0) * ruelleVecTreeZ m' a' B' G y ω' ^ m 0) =ᵐ[μ₁]
            fun ω' ↦ ∫ s, F (ω', s) ∂μ₂ := by
          filter_upwards [ae_ruelleVecTreeZ_pos m' a' B' (admissibleVecLeaf_pos hG) hB' y]
            with ω' hω'
          exact (integral_rpow_one_sub_exp hm0 hm0_lt_one hω'.le).symm
        have hint_pow : Integrable (fun ω' ↦ ruelleVecTreeZ m' a' B' G y ω' ^ m 0) μ₁ := by
          have := (hF_int.integral_prod_left).congr hleft.symm
            |>.const_mul (paretoPowConst (m 0))⁻¹
          refine this.congr (ae_of_all _ fun ω' ↦ ?_)
          have hp := (paretoPowConst_pos hm0 hm0_lt_one).ne'
          field_simp [hp]
        refine ⟨hint_pow, ?_⟩
        have heq_pow : ∫ ω', ruelleVecTreeZ m' a' B' G y ω' ^ m 0 ∂μ₁ =
            (paretoPowConst (m 0))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
              s ^ (-m 0 - 1) *
                ∫ ω', (1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω')) ∂μ₁ := by
          calc ∫ ω', ruelleVecTreeZ m' a' B' G y ω' ^ m 0 ∂μ₁
              = (paretoPowConst (m 0))⁻¹ * ∫ ω',
                  paretoPowConst (m 0) * ruelleVecTreeZ m' a' B' G y ω' ^ m 0 ∂μ₁ := by
                  rw [integral_const_mul]; field_simp [(paretoPowConst_pos hm0 hm0_lt_one).ne']
            _ = (paretoPowConst (m 0))⁻¹ * ∫ ω', ∫ s, F (ω', s) ∂μ₂ ∂μ₁ := by
                  rw [integral_congr_ae hleft]
            _ = (paretoPowConst (m 0))⁻¹ * ∫ s, ∫ ω', F (ω', s) ∂μ₁ ∂μ₂ := by
                  rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
            _ = _ := by
                  congr 1
                  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
                  dsimp only [F]
                  exact integral_const_mul _ _
        rw [heq_pow]
        have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (-m 0 - 1) *
            ∫ ω', (1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω')) ∂μ₁)
            (Set.Ioi 0) volume :=
          hF_int.integral_prod_right.congr
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by
            dsimp only [F]
            exact integral_const_mul _ _)
        have hmono_s : ∫ s in Set.Ioi (0 : ℝ),
            s ^ (-m 0 - 1) *
              ∫ ω', (1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω')) ∂μ₁ ≤
            ∫ s in Set.Ioi (0 : ℝ), (if s ≤ 1 then
              (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) * s ^ (topWeight k m' - m 0 - 1)
              else s ^ (-m 0 - 1)) := by
          refine setIntegral_mono_on hint_s hbound_int measurableSet_Ioi fun s hs ↦ ?_
          have hs0 : 0 < s := hs
          split_ifs with hs1
          · have hle :=
              mul_le_mul_of_nonneg_left (hsub B' hB' y hs0.le) (Real.rpow_nonneg hs0.le (-m 0 - 1))
            refine hle.trans_eq ?_
            have hpow : s ^ (-m 0 - 1) * s ^ topWeight k m' = s ^ (topWeight k m' - m 0 - 1) := by
              rw [← Real.rpow_add hs0]; ring_nf
            calc s ^ (-m 0 - 1) *
                  (D_sub * Real.exp (∑ j : Fin M, C j * |y j|) * s ^ topWeight k m')
                = (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) *
                    (s ^ (-m 0 - 1) * s ^ topWeight k m') := by ring
              _ = (D_sub * Real.exp (∑ j : Fin M, C j * |y j|)) *
                    s ^ (topWeight k m' - m 0 - 1) := by rw [hpow]
          · have hle1 :
                ∫ ω', (1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω')) ∂μ₁ ≤ 1 := by
              have hpt :
                  ∀ᵐ ω' ∂μ₁, 1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω') ≤ 1 :=
                (ae_ruelleVecTreeZ_pos m' a' B' (admissibleVecLeaf_pos hG) hB' y).mono
                  fun ω' _ ↦ by linarith [Real.exp_pos (-s * ruelleVecTreeZ m' a' B' G y ω')]
              have hint1 := (integrable_const (1 : ℝ)).sub
                (integrable_ruelleVec_exp_neg m' a' B' hG.1
                  (admissibleVecLeaf_pos hG) hB' y hs0.le)
              exact (integral_mono_ae hint1 (integrable_const _) hpt).trans_eq (by
                rw [integral_const, probReal_univ, one_smul])
            nlinarith [Real.rpow_nonneg hs0.le (-m 0 - 1)]
        have hexp_ge : 1 ≤ Real.exp (∑ j : Fin M, C j * |y j|) :=
          Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG.2.1 j) (abs_nonneg (y j)))
        calc (paretoPowConst (m 0))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
              s ^ (-m 0 - 1) * ∫ ω', (1 - Real.exp (-s * ruelleVecTreeZ m' a' B' G y ω')) ∂μ₁
            ≤ (paretoPowConst (m 0))⁻¹ *
                (D_sub * Real.exp (∑ j : Fin M, C j * |y j|) /
                  (topWeight k m' - m 0) + 1 / m 0) := by
              rw [← hbound_val]
              exact mul_le_mul_of_nonneg_left hmono_s
                (inv_nonneg.mpr (paretoPowConst_pos hm0 hm0_lt_one).le)
          _ ≤ C_pow * Real.exp (∑ j : Fin M, C j * |y j|) := by
              dsimp only [C_pow]
              have hle_e : 1 / m 0 ≤ (1 / m 0) * Real.exp (∑ j : Fin M, C j * |y j|) :=
                le_mul_of_one_le_right (by positivity) hexp_ge
              have hstep1 : (paretoPowConst (m 0))⁻¹ *
                  (D_sub * Real.exp (∑ j : Fin M, C j * |y j|) / (topWeight k m' - m 0) +
                    1 / m 0) ≤
                  (paretoPowConst (m 0))⁻¹ *
                    (D_sub * Real.exp (∑ j : Fin M, C j * |y j|) / (topWeight k m' - m 0) +
                      (1 / m 0) * Real.exp (∑ j : Fin M, C j * |y j|)) :=
                mul_le_mul_of_nonneg_left (by linarith)
                  (inv_nonneg.mpr (paretoPowConst_pos hm0 hm0_lt_one).le)
              have hstep2 : (paretoPowConst (m 0))⁻¹ *
                  (D_sub * Real.exp (∑ j : Fin M, C j * |y j|) / (topWeight k m' - m 0) +
                    (1 / m 0) * Real.exp (∑ j : Fin M, C j * |y j|)) =
                  (paretoPowConst (m 0))⁻¹ * (D_sub / (topWeight k m' - m 0) + 1 / m 0) *
                    Real.exp (∑ j : Fin M, C j * |y j|) := by ring
              linarith
      let μ₂ : Measure ((Fin M → ℝ) × RuelleVecState k B' M) :=
        γM.prod (ruelleVecMeasure k B' M)
      let μ₀ : Measure (ℝ × (Fin M → ℝ) × RuelleVecState k B' M) := unitIntervalMeasure.prod μ₂
      let f : ℝ × (Fin M → ℝ) × RuelleVecState k B' M → ℝ := fun q ↦
        Real.exp (-t * paretoWeight (m 0) (B 0) q.1 *
          ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * q.2.1 j) q.2.2)
      have hf_int : Integrable f μ₀ :=
        integrable_ruelleVec_exp_neg_child m a B hG.1 (admissibleVecLeaf_pos hG) hB x ht
      let p : ℝ := 1 - ∫ q, f q ∂μ₀
      have hp_eq_int : p = ∫ q, (1 - f q) ∂μ₀ := by
        dsimp only [p]
        rw [integral_sub (integrable_const (1 : ℝ)) hf_int, integral_const, probReal_univ,
          one_smul]
      have hf_le_one : ∀ᵐ q ∂μ₀, f q ≤ 1 := by
        have h1 : ∀ᵐ q ∂μ₀, q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        have h2 : ∀ᵐ q ∂μ₀, RuelleVecGood q.2.2 :=
          Measure.quasiMeasurePreserving_snd.ae
            (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood B'))
        filter_upwards [h1, h2] with q hq1 hq2
        have hw := paretoWeight_pos (α := m 0) (hB 0) hq1.1
        have hz := ruelleVecTreeZ_pos_of_good m' a' B' (admissibleVecLeaf_pos hG) hB'
          (fun j ↦ x j + a 0 j * q.2.1 j) hq2
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos hw hz]
      have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨sub_nonneg.mpr ?_,
          sub_le_self 1 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)⟩
        exact (integral_mono_ae hf_int (integrable_const (1 : ℝ)) hf_le_one).trans_eq (by
          rw [integral_const, probReal_univ, one_smul])
      have hLHS_le :
          ∫ ω : RuelleVecState (k + 1) B M,
              (1 - Real.exp (-t * ruelleVecTreeZ m a B G x ω))
              ∂ruelleVecMeasure (k + 1) B M ≤ (B 0 : ℝ) * p := by
        rw [integral_one_sub_ruelleVec B _
            (integrable_ruelleVec_exp_neg m a B hG.1 (admissibleVecLeaf_pos hG) hB x ht),
          ruelleVec_exp_neg_succ_prod_eq]
        have heq : 1 - (∫ q, f q ∂μ₀) ^ (B 0) = 1 - (1 - p) ^ (B 0) := by
          simp only [p, sub_sub_cancel]
        rw [heq]
        exact one_sub_pow_le_mul_of_mem_Icc (B 0) hp_mem
      let Gpow : (Fin M → ℝ) × RuelleVecState k B' M → ℝ :=
        fun q2 ↦ ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * q2.1 j) q2.2 ^ m 0
      have hx_meas : Measurable (fun q2 : (Fin M → ℝ) × RuelleVecState k B' M ↦
          fun j : Fin M ↦ x j + a 0 j * q2.1 j) :=
        measurable_pi_iff.mpr fun j ↦
          measurable_const.add
            (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst))
      have hGpow_meas : Measurable Gpow :=
        ((measurable_ruelleVecTreeZ_pair m' a' B' hG.1).comp
          (hx_meas.prodMk measurable_snd)).pow_const (m 0)
      have htri_bound (z : Fin M → ℝ) :
          C_pow * Real.exp (∑ j : Fin M, C j * |x j + a 0 j * z j|) ≤
            C_pow * Real.exp (∑ j : Fin M, C j * |x j|) *
              Real.exp (∑ j : Fin M, (C j * |a 0 j|) * |z j|) := by
        rw [mul_assoc C_pow, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pow_nn
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have htri : |x j + a 0 j * z j| ≤ |x j| + |a 0 j| * |z j| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
        have hm := mul_le_mul_of_nonneg_left htri (hG.2.1 j)
        linarith
      have hGpow_int : Integrable Gpow μ₂ := by
        refine ⟨hGpow_meas.aestronglyMeasurable, ?_⟩
        dsimp only [HasFiniteIntegral]
        rw [lintegral_prod _ hGpow_meas.eNorm.aemeasurable]
        have hinner : ∀ z : Fin M → ℝ,
            ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleVecMeasure k B' M ≤
              ENNReal.ofReal (C_pow * Real.exp (∑ j : Fin M, C j * |x j|) *
                Real.exp (∑ j : Fin M, (C j * |a 0 j|) * |z j|)) := by
          intro z
          have hae_nn : ∀ᵐ ω' ∂ruelleVecMeasure k B' M, 0 ≤ Gpow (z, ω') :=
            (ae_ruelleVecTreeZ_pos m' a' B' (admissibleVecLeaf_pos hG) hB' _).mono fun ω' hω' ↦ by
              dsimp only [Gpow]
              exact Real.rpow_nonneg hω'.le _
          rw [show (∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleVecMeasure k B' M) =
                ENNReal.ofReal (∫ ω', Gpow (z, ω') ∂ruelleVecMeasure k B' M) from by
              calc ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleVecMeasure k B' M
                  = ∫⁻ ω', ENNReal.ofReal (Gpow (z, ω')) ∂ruelleVecMeasure k B' M := by
                    refine lintegral_congr_ae (hae_nn.mono fun ω' hω' ↦ ?_)
                    dsimp only
                    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω']
                _ = ENNReal.ofReal (∫ ω', Gpow (z, ω') ∂ruelleVecMeasure k B' M) :=
                    (ofReal_integral_eq_lintegral_ofReal
                      (hrpow_bound (fun j ↦ x j + a 0 j * z j)).1 hae_nn).symm]
          exact ENNReal.ofReal_le_ofReal
            ((hrpow_bound (fun j ↦ x j + a 0 j * z j)).2.trans (htri_bound z))
        have hdom_g : Integrable (fun z : Fin M → ℝ ↦
            C_pow * Real.exp (∑ j : Fin M, C j * |x j|) *
              Real.exp (∑ j : Fin M, (C j * |a 0 j|) * |z j|)) γM :=
          (integrable_exp_sum_abs_gaussianPi (fun j ↦ C j * |a 0 j|)).const_mul _
        calc ∫⁻ z, ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleVecMeasure k B' M ∂γM
            ≤ ∫⁻ z, ENNReal.ofReal (C_pow * Real.exp (∑ j : Fin M, C j * |x j|) *
                Real.exp (∑ j : Fin M, (C j * |a 0 j|) * |z j|)) ∂γM :=
              lintegral_mono hinner
          _ < ⊤ := by
              rw [← ofReal_integral_eq_lintegral_ofReal hdom_g
                (ae_of_all _ fun z ↦ by positivity)]
              exact ENNReal.ofReal_lt_top
      have hGpow_le :
          ∫ q2, Gpow q2 ∂μ₂ ≤ C_pow * Real.exp (∑ j : Fin M, C j * |x j|) * I_z := by
        rw [integral_prod _ hGpow_int]
        have h1 : ∀ z : Fin M → ℝ,
            ∫ ω', Gpow (z, ω') ∂ruelleVecMeasure k B' M ≤
              C_pow * Real.exp (∑ j : Fin M, C j * |x j|) *
                Real.exp (∑ j : Fin M, (C j * |a 0 j|) * |z j|) := fun z ↦
          (hrpow_bound (fun j ↦ x j + a 0 j * z j)).2.trans (htri_bound z)
        have hint1 : Integrable (fun z : Fin M → ℝ ↦
            ∫ ω', Gpow (z, ω') ∂ruelleVecMeasure k B' M) γM :=
          hGpow_int.integral_prod_left
        have hdom_g : Integrable (fun z : Fin M → ℝ ↦
            C_pow * Real.exp (∑ j : Fin M, C j * |x j|) *
              Real.exp (∑ j : Fin M, (C j * |a 0 j|) * |z j|)) γM :=
          (integrable_exp_sum_abs_gaussianPi (fun j ↦ C j * |a 0 j|)).const_mul _
        refine (integral_mono hint1 hdom_g h1).trans_eq ?_
        rw [integral_const_mul]
      have hp_fubini : p =
          ∫ q2 : (Fin M → ℝ) × RuelleVecState k B' M,
            (∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) ∂μ₂ := by
        rw [hp_eq_int]
        exact integral_prod_symm _ ((integrable_const (1 : ℝ)).sub hf_int)
      have hp_int_u : Integrable (fun q2 : (Fin M → ℝ) × RuelleVecState k B' M ↦
          ∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) μ₂ :=
        ((integrable_const (1 : ℝ)).sub hf_int).integral_prod_right
      have hp_bound_ae : ∀ᵐ q2 ∂μ₂,
          (B 0 : ℝ) * (∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) ≤
            (Real.Gamma (1 - m 0) * t ^ m 0) * Gpow q2 := by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood B')] with q2 hq2
        have hz : 0 < ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * q2.1 j) q2.2 :=
          ruelleVecTreeZ_pos_of_good m' a' B' (admissibleVecLeaf_pos hG) hB' _ hq2
        have hpar := pareto_zero_moment_le hm0 hm0_lt_one (hB 0) (mul_nonneg ht hz.le)
        have heq_f : ∀ u : ℝ,
            1 - Real.exp (-(t * ruelleVecTreeZ m' a' B' G
                (fun j ↦ x j + a 0 j * q2.1 j) q2.2) *
              paretoWeight (m 0) (B 0) u) = 1 - f (u, q2) := by
          intro u; dsimp only [f]; ring_nf
        simp only [unitIntervalMeasure_def]
        have hpar' : (B 0 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - f (u, q2)) ≤
            Real.Gamma (1 - m 0) *
              (t * ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * q2.1 j) q2.2) ^ m 0 := by
          simpa only [heq_f] using hpar
        refine hpar'.trans_eq ?_
        rw [Real.mul_rpow ht hz.le]
        dsimp only [Gpow]
        ring
      have hBp_le : (B 0 : ℝ) * p ≤
          Real.Gamma (1 - m 0) * C_pow * I_z * Real.exp (∑ j : Fin M, C j * |x j|) *
            t ^ topWeight (k + 1) m := by
        rw [hp_fubini]
        have hmono := integral_mono_ae (hp_int_u.const_mul (B 0 : ℝ))
          (hGpow_int.const_mul (Real.Gamma (1 - m 0) * t ^ m 0)) hp_bound_ae
        simp_rw [integral_const_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hGpow_le
          (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hm0_lt_one)).le
            (Real.rpow_nonneg ht (m 0)))
        refine hmono.trans (hmul.trans_eq ?_)
        change (Real.Gamma (1 - m 0) * t ^ m 0) *
            (C_pow * Real.exp (∑ j : Fin M, C j * |x j|) * I_z) =
          Real.Gamma (1 - m 0) * C_pow * I_z * Real.exp (∑ j : Fin M, C j * |x j|) * t ^ m 0
        ring
      exact hLHS_le.trans hBp_le

end VecSmallTBound

/-! ### Uniform large-`t` Laplace tail decay for `ruelleVecTreeZ` -/

section VecLargeTTail

private lemma exp_neg_le_rpow' {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    Real.exp (-u) ≤ ((Nat.ceil p + 1 : ℕ) : ℝ) ^ (Nat.ceil p + 1) * u ^ (-p) := by
  set n : ℕ := Nat.ceil p + 1
  have hn1 : 1 ≤ n := by omega
  have hnp_cast : p ≤ (n : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnn_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn1)
  rcases lt_or_ge u 1 with hu1 | hu1
  · have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hup : 1 ≤ u ^ (-p) := by
      have := Real.rpow_le_rpow_of_exponent_ge hu hu1.le (neg_nonpos.mpr hp)
      simpa using this
    exact hexp.trans (by nlinarith)
  · have hadd : 1 + u / (n : ℝ) ≤ Real.exp (u / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (u / (n : ℝ))]
    have hpow : (u / (n : ℝ)) ^ n ≤ Real.exp u := by
      have h1 : u / (n : ℝ) ≤ 1 + u / (n : ℝ) := by linarith
      have hpow1 := pow_le_pow_left₀ (by positivity) (h1.trans hadd) n
      rw [← Real.exp_nat_mul] at hpow1
      have harg : (n : ℝ) * (u / (n : ℝ)) = u := by field_simp [hn_pos.ne']
      rwa [harg] at hpow1
    have hexp_le : Real.exp (-u) ≤ ((u / (n : ℝ)) ^ n)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (pow_pos (div_pos hu hn_pos) n) hpow
    have hinv : ((u / (n : ℝ)) ^ n)⁻¹ = (n : ℝ) ^ n * u ^ (-(n : ℝ)) := by
      rw [div_pow, inv_div, div_eq_mul_inv, Real.rpow_neg hu.le, Real.rpow_natCast]
    have hup_le : u ^ (-(n : ℝ)) ≤ u ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    exact hexp_le.trans (hinv ▸ mul_le_mul_of_nonneg_left hup_le (by positivity))

private lemma gaussianReal_Icc_neg_one_one_pos' :
    0 < (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) := by
  have hne : gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) ≠ 0 := by
    intro h0
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Icc] at hv
    norm_num at hv
  rw [Measure.real_def]
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

private lemma gaussianPi_box_pos (M : ℕ) :
    0 < (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1).real
      (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (-1 : ℝ) 1) := by
  let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  have hpi : γM (Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (-1 : ℝ) 1) =
      (gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)) ^ M := by
    rw [Measure.pi_pi]
    simp
  rw [Measure.real_def, hpi, ENNReal.toReal_pow, ← Measure.real_def]
  exact pow_pos gaussianReal_Icc_neg_one_one_pos' M

/-- Uniform large-`t` power-law decay of `𝔼[exp (-t * ruelleVecTreeZ)]` across all branching
vectors `B` with `PosBranching B`, for every exponent `p ≥ 0`. -/
theorem ruelleVec_exp_neg_le :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ)
      {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ},
      StrictRuelleWeights m → AdmissibleVecLeaf G A C →
      ∀ p : ℝ, 0 ≤ p →
        ∃ K : ℝ, ∃ cM : Fin M → ℝ, 0 ≤ K ∧ (∀ j, 0 ≤ cM j) ∧
          ∀ (B : Fin k → ℕ), PosBranching B → ∀ (x : Fin M → ℝ) (t : ℝ), 0 < t →
            (∫ ω : RuelleVecState k B M, Real.exp (-t * ruelleVecTreeZ m a B G x ω)
                ∂ruelleVecMeasure k B M) ≤
              K * Real.exp (∑ j : Fin M, cM j * |x j|) * t ^ (-p)
  | 0, M, _, _, G, A, C, _, hG, p, hp => by
      set C_exp : ℝ := ((Nat.ceil p + 1 : ℕ) : ℝ) ^ (Nat.ceil p + 1)
      refine ⟨C_exp * Real.exp (p * max A 0), fun j ↦ p * C j,
        mul_nonneg (by positivity) (Real.exp_pos _).le,
        fun j ↦ mul_nonneg hp (hG.2.1 j), fun B _ x t ht ↦ ?_⟩
      simp_rw [ruelleVecTreeZ_zero]
      rw [integral_const, @probReal_univ _ _ (ruelleVecMeasure 0 B M)
        (instIsProbabilityMeasureRuelleVecMeasure 0 B M), one_smul]
      have hG_pos : 0 < G x := admissibleVecLeaf_pos hG x
      have hexp := exp_neg_le_rpow' hp (mul_pos ht hG_pos)
      rw [Real.mul_rpow ht.le hG_pos.le] at hexp
      have hG_low : Real.exp (-A - ∑ j : Fin M, C j * |x j|) ≤ G x := (hG.2.2 x).1
      have hG_rpow :
          G x ^ (-p) ≤ Real.exp (p * max A 0) * Real.exp (∑ j : Fin M, (p * C j) * |x j|) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hG_low (neg_nonpos.mpr hp)
        rw [← Real.exp_mul] at h1
        have hsum : (∑ j : Fin M, C j * |x j|) * p = ∑ j : Fin M, (p * C j) * |x j| := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hex : (-A - ∑ j : Fin M, C j * |x j|) * (-p) ≤
            p * max A 0 + ∑ j : Fin M, (p * C j) * |x j| := by
          have hA : A ≤ max A 0 := le_max_left _ _
          have hmulA : (-A) * (-p) ≤ p * max A 0 := by nlinarith
          have hneg : (-A - ∑ j : Fin M, C j * |x j|) * (-p) =
              (-A) * (-p) + (∑ j : Fin M, C j * |x j|) * p := by ring
          linarith
        exact h1.trans ((Real.exp_le_exp.mpr hex).trans_eq (Real.exp_add _ _))
      calc Real.exp (-t * G x)
          = Real.exp (-(t * G x)) := by ring_nf
        _ ≤ C_exp * (t ^ (-p) * G x ^ (-p)) := hexp
        _ ≤ C_exp * (t ^ (-p) *
              (Real.exp (p * max A 0) * Real.exp (∑ j : Fin M, (p * C j) * |x j|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_rpow (by positivity))
              (by positivity)
        _ = (C_exp * Real.exp (p * max A 0)) *
              Real.exp (∑ j : Fin M, (p * C j) * |x j|) * t ^ (-p) := by ring
  | k + 1, M, m, a, G, A, C, hm, hG, p, hp => by
      let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → Fin M → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      have hm0 : 0 < m 0 := (hm.1 0).1
      set q : ℝ := max (2 * p) 1
      have hq_nn : 0 ≤ q := le_trans zero_le_one (le_max_right _ _)
      have h2p_le_q : 2 * p ≤ q := le_max_left _ _
      obtain ⟨K_sub, M_sub, hK_nn, hM_nn, hsub⟩ := ruelleVec_exp_neg_le m' a' hm' hG q hq_nn
      set I₁ : ℝ := ∫ z : Fin M → ℝ, Real.exp (∑ j : Fin M, (M_sub j * |a 0 j|) * |z j|) ∂γM
      have hI₁_int :
          Integrable (fun z : Fin M → ℝ ↦
            Real.exp (∑ j : Fin M, (M_sub j * |a 0 j|) * |z j|)) γM :=
        integrable_exp_sum_abs_gaussianPi _
      let S_box : Set (Fin M → ℝ) := Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (-1 : ℝ) 1
      have hS_box_meas : MeasurableSet S_box :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      set c₀ : ℝ := (1 / 2 : ℝ) * γM.real S_box
      have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (gaussianPi_box_pos M)
      set r : ℝ := 2 * p / m 0
      have hr_nn : 0 ≤ r := div_nonneg (by positivity) hm0.le
      set C_exp : ℝ := ((Nat.ceil r + 1 : ℕ) : ℝ) ^ (Nat.ceil r + 1)
      set K : ℝ := max 1 (max (K_sub * I₁)
        (max (2 * K_sub * Real.exp (∑ j : Fin M, M_sub j * |a 0 j|)) (C_exp * c₀ ^ (-r))))
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨K, M_sub, hK_pos.le, hM_nn, fun B hB x t ht ↦ ?_⟩
      have hLHS_le_one :
          (∫ ω : RuelleVecState (k + 1) B M, Real.exp (-t * ruelleVecTreeZ m a B G x ω)
              ∂ruelleVecMeasure (k + 1) B M) ≤ 1 := by
        have hint := integrable_ruelleVec_exp_neg m a B hG.1 (admissibleVecLeaf_pos hG) hB x ht.le
        refine (integral_mono_ae hint (integrable_const_ruelleVec B 1) ?_).trans_eq ?_
        · filter_upwards [ae_ruelleVecTreeZ_pos m a B (admissibleVecLeaf_pos hG) hB x] with ω hω
          rw [Real.exp_le_one_iff]
          nlinarith
        · exact integral_const_ruelleVec B 1
      rcases le_or_gt t 1 with ht1 | ht1
      · have htp : 1 ≤ t ^ (-p) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_nonpos.mpr hp)
        have hexp_ge : 1 ≤ Real.exp (∑ j : Fin M, M_sub j * |x j|) :=
          Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn j) (abs_nonneg (x j)))
        have h1_le_K : 1 ≤ K := le_max_left _ _
        calc (∫ ω, Real.exp (-t * ruelleVecTreeZ m a B G x ω) ∂ruelleVecMeasure (k + 1) B M)
            ≤ 1 := hLHS_le_one
          _ ≤ K * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) := by
              have h12 : 1 ≤ K * Real.exp (∑ j : Fin M, M_sub j * |x j|) :=
                one_le_mul_of_one_le_of_one_le h1_le_K hexp_ge
              exact one_le_mul_of_one_le_of_one_le h12 htp
      · let B' := B ∘ Fin.succ
        have hB' : PosBranching B' := posBranching_succ hB
        have hsucc := ruelleVec_exp_neg_succ_eq m a B hG.1 (admissibleVecLeaf_pos hG) hB x ht.le
        let inner : ℝ → (Fin M → ℝ) → ℝ := fun u z ↦
          ∫ ω' : RuelleVecState k B' M, Real.exp (-t * paretoWeight (m 0) (B 0) u *
            ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * z j) ω') ∂ruelleVecMeasure k B' M
        let I_val : ℝ :=
          ∫ u : ℝ, (∫ z : Fin M → ℝ, inner u z ∂γM) ∂unitIntervalMeasure
        have hI_nonneg : 0 ≤ I_val :=
          integral_nonneg fun u ↦ integral_nonneg fun z ↦
            integral_nonneg fun ω' ↦ (Real.exp_pos _).le
        have hf_child :=
          integrable_ruelleVec_exp_neg_child m a B hG.1 (admissibleVecLeaf_pos hG) hB x ht.le
        have hf_child' : Integrable
            (fun p : ℝ × (Fin M → ℝ) × RuelleVecState k B' M ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
                ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * p.2.1 j) p.2.2))
            (unitIntervalMeasure.prod (γM.prod (ruelleVecMeasure k B' M))) :=
          hf_child
        have hu_joint_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            Integrable (fun p : (Fin M → ℝ) × RuelleVecState k B' M ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) u *
                ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * p.1 j) p.2))
              (γM.prod (ruelleVecMeasure k B' M)) := by
          intro u hu
          have hsub_m := measurable_ruelleVecTreeZ_pair m' a' B' hG.1
          have hx_m : Measurable (fun p : (Fin M → ℝ) × RuelleVecState k B' M ↦
              fun j : Fin M ↦ x j + a 0 j * p.1 j) :=
            measurable_pi_iff.mpr fun j ↦
              measurable_const.add
                (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst))
          have hu_meas : Measurable (fun p : (Fin M → ℝ) × RuelleVecState k B' M ↦
              Real.exp (-t * paretoWeight (m 0) (B 0) u *
                ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * p.1 j) p.2)) :=
            Real.measurable_exp.comp
              (measurable_const.mul (hsub_m.comp (hx_m.prodMk measurable_snd)))
          refine Integrable.of_bound hu_meas.aestronglyMeasurable 1
            ((Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood B')).mono fun p hp ↦ ?_)
          have hz := ruelleVecTreeZ_pos_of_good m' a' B' (admissibleVecLeaf_pos hG) hB'
            (fun j ↦ x j + a 0 j * p.1 j) hp
          have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [mul_pos hw hz]
        have hI_le_one : I_val ≤ 1 := by
          have hprod : I_val =
              ∫ p : ℝ × (Fin M → ℝ) × RuelleVecState k B' M,
                Real.exp (-t * paretoWeight (m 0) (B 0) p.1 *
                  ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * p.2.1 j) p.2.2)
                ∂(unitIntervalMeasure.prod (γM.prod (ruelleVecMeasure k B' M))) := by
            rw [integral_prod _ hf_child']
            dsimp only [I_val, inner]
            refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
            exact (integral_prod _ (hu_joint_int u hu)).symm
          rw [hprod]
          refine (integral_mono_ae hf_child' (integrable_const 1) ?_).trans_eq (by simp)
          have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod (γM.prod (ruelleVecMeasure k B' M))),
              p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
          have h2 : ∀ᵐ p ∂(unitIntervalMeasure.prod (γM.prod (ruelleVecMeasure k B' M))),
              RuelleVecGood p.2.2 :=
            Measure.quasiMeasurePreserving_snd.ae
              (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood B'))
          filter_upwards [h1, h2] with q hq1 hq2
          have hw := paretoWeight_pos (α := m 0) (hB 0) hq1.1
          have hz := ruelleVecTreeZ_pos_of_good m' a' B' (admissibleVecLeaf_pos hG) hB'
            (fun j ↦ x j + a 0 j * q.2.1 j) hq2
          rw [Real.exp_le_one_iff]
          nlinarith [mul_pos hw hz]
        have hu_int_fn : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            Integrable (fun z ↦ inner u z) γM :=
          fun u hu ↦ (hu_joint_int u hu).integral_prod_left
        have hI_int : Integrable (fun u : ℝ ↦ ∫ z : Fin M → ℝ, inner u z ∂γM)
            unitIntervalMeasure := by
          have hmeas : AEStronglyMeasurable
              (fun u : ℝ ↦ ∫ z : Fin M → ℝ, inner u z ∂γM) unitIntervalMeasure := by
            have h1 := hf_child'.integral_prod_left.aestronglyMeasurable
            refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
            dsimp only [inner]
            exact integral_prod _ (hu_joint_int u hu)
          refine Integrable.of_bound hmeas 1
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z ↦
            integral_nonneg fun ω' ↦ (Real.exp_pos _).le)]
          refine (integral_mono_ae (hu_int_fn u hu) (integrable_const 1)
            (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
          have heq : inner u z =
              ∫ ω' : RuelleVecState k B' M, Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * z j) ω')
                ∂ruelleVecMeasure k B' M := by
            dsimp only [inner]; ring_nf
          dsimp only
          rw [heq]
          have hint_ω := integrable_ruelleVec_exp_neg m' a' B' hG.1 (admissibleVecLeaf_pos hG) hB'
            (fun j ↦ x j + a 0 j * z j)
            (mul_nonneg ht.le (paretoWeight_pos (α := m 0) (hB 0) hu.1).le)
          refine (integral_mono_ae hint_ω (integrable_const_ruelleVec B' 1) ?_).trans_eq ?_
          · filter_upwards [ae_ruelleVecTreeZ_pos m' a' B' (admissibleVecLeaf_pos hG) hB'
              (fun j ↦ x j + a 0 j * z j)] with ω' hω'
            rw [Real.exp_le_one_iff]
            have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
            nlinarith [mul_pos hw hω']
          · exact integral_const_ruelleVec B' 1
        have hBp : (0 : ℝ) < B 0 := Nat.cast_pos.mpr (hB 0)
        rcases le_or_gt (B 0 : ℝ) (t ^ (m 0 / 2)) with hBt | hBt
        · have hI_pow : I_val ^ B 0 ≤ I_val :=
            pow_le_of_le_one hI_nonneg hI_le_one (Nat.ne_of_gt (hB 0))
          have hbound_uz : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : Fin M → ℝ,
              inner u z ≤ K_sub * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) *
                Real.exp (∑ j : Fin M, (M_sub j * |a 0 j|) * |z j|) := by
            intro u hu z
            have hw_ge : t ^ (-(1 / 2 : ℝ)) ≤ paretoWeight (m 0) (B 0) u := by
              have hBu : (B 0 : ℝ) * u ≤ t ^ (m 0 / 2) := by nlinarith [hu.2]
              have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hBp hu.1) hBu
                (by rw [neg_div, neg_nonpos]; positivity : -1 / m 0 ≤ 0)
              have hexp : (t ^ (m 0 / 2)) ^ (-1 / m 0) = t ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hm0.ne']
              simpa [paretoWeight_def, hexp] using hrpow
            have htw_ge : t ^ (1 / 2 : ℝ) ≤ t * paretoWeight (m 0) (B 0) u := by
              have hexp : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
                nth_rw 2 [← Real.rpow_one t]
                rw [← Real.rpow_add ht]; congr 1; norm_num
              rw [hexp]
              exact mul_le_mul_of_nonneg_left hw_ge ht.le
            have htw_pos : 0 < t * paretoWeight (m 0) (B 0) u :=
              mul_pos ht (paretoWeight_pos (hB 0) hu.1)
            have hsub_yz := hsub B' hB' (fun j ↦ x j + a 0 j * z j)
              (t * paretoWeight (m 0) (B 0) u) htw_pos
            have hpow_le : (t * paretoWeight (m 0) (B 0) u) ^ (-q) ≤ t ^ (-p) := by
              have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) htw_ge
                (neg_nonpos.mpr hq_nn)
              have h2 : (t ^ (1 / 2 : ℝ)) ^ (-q) = t ^ (-q / 2) := by
                rw [← Real.rpow_mul ht.le]; congr 1; ring
              have h3 : t ^ (-q / 2) ≤ t ^ (-p) :=
                Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
              exact h1.trans (h2 ▸ h3)
            have hexp_tri : Real.exp (∑ j : Fin M, M_sub j * |x j + a 0 j * z j|) ≤
                Real.exp (∑ j : Fin M, M_sub j * |x j|) *
                  Real.exp (∑ j : Fin M, (M_sub j * |a 0 j|) * |z j|) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have htri : |x j + a 0 j * z j| ≤ |x j| + |a 0 j| * |z j| :=
                (abs_add_le _ _).trans (by rw [abs_mul])
              have := mul_le_mul_of_nonneg_left htri (hM_nn j)
              linarith
            have heq : inner u z =
                ∫ ω' : RuelleVecState k B' M, Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                  ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * z j) ω')
                  ∂ruelleVecMeasure k B' M := by
              dsimp only [inner]; ring_nf
            rw [heq]
            calc (∫ ω', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                  ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * z j) ω')
                  ∂ruelleVecMeasure k B' M)
                ≤ K_sub * Real.exp (∑ j : Fin M, M_sub j * |x j + a 0 j * z j|) *
                    (t * paretoWeight (m 0) (B 0) u) ^ (-q) := hsub_yz
              _ ≤ K_sub * (Real.exp (∑ j : Fin M, M_sub j * |x j|) *
                    Real.exp (∑ j : Fin M, (M_sub j * |a 0 j|) * |z j|)) * t ^ (-p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_tri hK_nn) hpow_le
                    (by positivity) (by positivity)
              _ = K_sub * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) *
                    Real.exp (∑ j : Fin M, (M_sub j * |a 0 j|) * |z j|) := by
                  ring
          have hI_bound :
              I_val ≤ (K_sub * I₁) * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) := by
            have hu_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
                ∫ z : Fin M → ℝ, inner u z ∂γM ≤
                  (K_sub * I₁) * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) := by
              intro u hu
              have hm := integral_mono (hu_int_fn u hu) (hI₁_int.const_mul _) (hbound_uz u hu)
              rw [integral_const_mul] at hm
              exact hm.trans_eq (by dsimp only [I₁]; ring)
            refine (integral_mono_ae hI_int (integrable_const _)
              (ae_restrict_of_forall_mem measurableSet_Ioo hu_le)).trans_eq ?_
            simp
          have hKI_le : K_sub * I₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
          have hK_mul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKI_le (Real.exp_pos (∑ j : Fin M, M_sub j * |x j|)).le)
            (by positivity : 0 ≤ t ^ (-p))
          exact hsucc.symm ▸ hI_pow.trans (hI_bound.trans hK_mul)
        · rcases le_or_gt (t ^ (q / 2))
              (2 * K_sub * Real.exp ((∑ j : Fin M, M_sub j * |x j|) +
                (∑ j : Fin M, M_sub j * |a 0 j|))) with htq | htq
          · have htp_le : t ^ p ≤ t ^ (q / 2) :=
              Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
            have h1_eq : (1 : ℝ) = t ^ p * t ^ (-p) := by
              rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
            have hK2_le : 2 * K_sub * Real.exp (∑ j : Fin M, M_sub j * |a 0 j|) ≤ K :=
              (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            have hrearr :
                2 * K_sub * Real.exp ((∑ j : Fin M, M_sub j * |x j|) +
                    (∑ j : Fin M, M_sub j * |a 0 j|)) =
                  (2 * K_sub * Real.exp (∑ j : Fin M, M_sub j * |a 0 j|)) *
                    Real.exp (∑ j : Fin M, M_sub j * |x j|) := by
              rw [Real.exp_add]; ring
            calc (∫ ω, Real.exp (-t * ruelleVecTreeZ m a B G x ω) ∂ruelleVecMeasure (k + 1) B M)
                ≤ 1 := hLHS_le_one
              _ = t ^ p * t ^ (-p) := h1_eq
              _ ≤ (t ^ (q / 2)) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right htp_le (by positivity)
              _ ≤ ((2 * K_sub * Real.exp (∑ j : Fin M, M_sub j * |a 0 j|)) *
                    Real.exp (∑ j : Fin M, M_sub j * |x j|)) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right (htq.trans_eq hrearr) (by positivity)
              _ ≤ K * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hK2_le (Real.exp_pos _).le) (by positivity)
          · set δ : ℝ := t ^ (m 0 / 2) / (B 0 : ℝ)
            have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos ht _) hBp
            have hδ_lt_one : δ < 1 := (div_lt_one hBp).mpr hBt
            have hinner_half : ∀ u ∈ Set.Ioo (0 : ℝ) δ, ∀ z ∈ S_box,
                inner u z ≤ 1 / 2 := by
              intro u hu z hz
              have hw_ge : t ^ (-(1 / 2 : ℝ)) ≤ paretoWeight (m 0) (B 0) u := by
                have hBu : (B 0 : ℝ) * u < t ^ (m 0 / 2) := by
                  have h1 := hu.2
                  dsimp only [δ] at h1
                  rwa [lt_div_iff₀ hBp, mul_comm] at h1
                have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hBp hu.1) hBu.le
                  (by rw [neg_div, neg_nonpos]; positivity : -1 / m 0 ≤ 0)
                have hexp : (t ^ (m 0 / 2)) ^ (-1 / m 0) = t ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hm0.ne']
                simpa [paretoWeight_def, hexp] using hrpow
              have htw_ge : t ^ (1 / 2 : ℝ) ≤ t * paretoWeight (m 0) (B 0) u := by
                have hexp : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
                  nth_rw 2 [← Real.rpow_one t]
                  rw [← Real.rpow_add ht]; congr 1; norm_num
                rw [hexp]
                exact mul_le_mul_of_nonneg_left hw_ge ht.le
              have htw_pos : 0 < t * paretoWeight (m 0) (B 0) u :=
                mul_pos ht (paretoWeight_pos (hB 0) hu.1)
              have hsub_yz := hsub B' hB' (fun j ↦ x j + a 0 j * z j)
                (t * paretoWeight (m 0) (B 0) u) htw_pos
              have hpow_le : (t * paretoWeight (m 0) (B 0) u) ^ (-q) ≤ t ^ (-(q / 2)) := by
                have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) htw_ge
                  (neg_nonpos.mpr hq_nn)
                have h2 : (t ^ (1 / 2 : ℝ)) ^ (-q) = t ^ (-(q / 2)) := by
                  rw [← Real.rpow_mul ht.le]; congr 1; ring
                exact h1.trans_eq h2
              have hz_abs (j : Fin M) : |z j| ≤ 1 := abs_le.mpr (hz j (Set.mem_univ j))
              have hexp_le :
                  Real.exp (∑ j : Fin M, M_sub j * |x j + a 0 j * z j|) ≤
                    Real.exp ((∑ j : Fin M, M_sub j * |x j|) +
                      (∑ j : Fin M, M_sub j * |a 0 j|)) := by
                refine Real.exp_le_exp.mpr ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have htri : |x j + a 0 j * z j| ≤ |x j| + |a 0 j| * |z j| :=
                  (abs_add_le _ _).trans (by rw [abs_mul])
                have htri' : |x j + a 0 j * z j| ≤ |x j| + |a 0 j| :=
                  htri.trans (by nlinarith [hz_abs j, abs_nonneg (a 0 j)])
                exact (mul_le_mul_of_nonneg_left htri' (hM_nn j)).trans_eq (mul_add _ _ _)
              have heq : inner u z =
                  ∫ ω' : RuelleVecState k B' M, Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * z j) ω')
                    ∂ruelleVecMeasure k B' M := by
                dsimp only [inner]; ring_nf
              rw [heq]
              have hq2_pos : 0 < t ^ (q / 2) := Real.rpow_pos_of_pos ht _
              calc (∫ ω', Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * z j) ω')
                    ∂ruelleVecMeasure k B' M)
                  ≤ K_sub * Real.exp (∑ j : Fin M, M_sub j * |x j + a 0 j * z j|) *
                      (t * paretoWeight (m 0) (B 0) u) ^ (-q) := hsub_yz
                _ ≤ K_sub * Real.exp ((∑ j : Fin M, M_sub j * |x j|) +
                      (∑ j : Fin M, M_sub j * |a 0 j|)) * t ^ (-(q / 2)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hK_nn) hpow_le
                      (by positivity) (by positivity)
                _ = K_sub * Real.exp ((∑ j : Fin M, M_sub j * |x j|) +
                      (∑ j : Fin M, M_sub j * |a 0 j|)) / t ^ (q / 2) := by
                    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
                _ ≤ 1 / 2 := by
                    rw [div_le_iff₀ hq2_pos]
                    linarith
            have hz_le_one : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : Fin M → ℝ, inner u z ≤ 1 := by
              intro u hu z
              have heq : inner u z =
                  ∫ ω' : RuelleVecState k B' M, Real.exp (-(t * paretoWeight (m 0) (B 0) u) *
                    ruelleVecTreeZ m' a' B' G (fun j ↦ x j + a 0 j * z j) ω')
                    ∂ruelleVecMeasure k B' M := by
                dsimp only [inner]; ring_nf
              rw [heq]
              have hint_ω := integrable_ruelleVec_exp_neg m' a' B' hG.1 (admissibleVecLeaf_pos hG)
                hB' (fun j ↦ x j + a 0 j * z j)
                (mul_nonneg ht.le (paretoWeight_pos (α := m 0) (hB 0) hu.1).le)
              refine (integral_mono_ae hint_ω (integrable_const_ruelleVec B' 1) ?_).trans_eq ?_
              · filter_upwards [ae_ruelleVecTreeZ_pos m' a' B' (admissibleVecLeaf_pos hG) hB'
                  (fun j ↦ x j + a 0 j * z j)] with ω' hω'
                rw [Real.exp_le_one_iff]
                have hw := paretoWeight_pos (α := m 0) (hB 0) hu.1
                nlinarith [mul_pos hw hω']
              · exact integral_const_ruelleVec B' 1
            have hu_c0 : ∀ u ∈ Set.Ioo (0 : ℝ) δ,
                ∫ z : Fin M → ℝ, inner u z ∂γM ≤ 1 - c₀ := by
              intro u hu
              have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hδ_lt_one⟩
              let g_z : (Fin M → ℝ) → ℝ :=
                fun z ↦ 1 - (1 / 2 : ℝ) * S_box.indicator (fun _ ↦ 1) z
              have hg_int : Integrable g_z γM :=
                (integrable_const 1).sub
                  (((integrable_const (1 : ℝ)).indicator hS_box_meas).const_mul (1 / 2))
              have hmono := integral_mono (hu_int_fn u hu1) hg_int (fun z ↦ by
                dsimp only [g_z]
                by_cases hz : z ∈ S_box
                · simp only [Set.indicator_of_mem hz, mul_one]
                  linarith [hinner_half u hu z hz]
                · simp only [Set.indicator_of_notMem hz, mul_zero, sub_zero]
                  exact hz_le_one u hu1 z)
              refine hmono.trans_eq ?_
              dsimp only [g_z]
              rw [integral_sub (integrable_const 1)
                  (((integrable_const (1 : ℝ)).indicator hS_box_meas).const_mul _),
                integral_const, probReal_univ, one_smul, integral_const_mul,
                integral_indicator hS_box_meas]
              simp [c₀, Measure.real_def]
            have hu_one : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
                ∫ z : Fin M → ℝ, inner u z ∂γM ≤ 1 := by
              intro u hu
              exact (integral_mono (hu_int_fn u hu) (integrable_const 1)
                (hz_le_one u hu)).trans_eq (by simp)
            have hI_c0 : I_val ≤ 1 - c₀ * δ := by
              let g_u : ℝ → ℝ :=
                fun u ↦ 1 - c₀ * (Set.Ioo (0 : ℝ) δ).indicator (fun _ ↦ 1) u
              have hg_int : Integrable g_u unitIntervalMeasure :=
                (integrable_const 1).sub
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul c₀)
              have hmono := integral_mono_ae hI_int hg_int
                (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
                  dsimp only [g_u]
                  by_cases hud : u ∈ Set.Ioo (0 : ℝ) δ
                  · simp only [Set.indicator_of_mem hud, mul_one]
                    exact hu_c0 u hud
                  · simp only [Set.indicator_of_notMem hud, mul_zero, sub_zero]
                    exact hu_one u hu)
              refine hmono.trans_eq ?_
              dsimp only [g_u]
              rw [integral_sub (integrable_const 1)
                  (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul _),
                integral_const, probReal_univ, one_smul, integral_const_mul,
                integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def, unitIntervalMeasure_def,
                Measure.restrict_apply measurableSet_Ioo,
                Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hδ_lt_one.le), Real.volume_Ioo,
                sub_zero, ENNReal.toReal_ofReal hδ_pos.le]
            have hI_exp : I_val ≤ Real.exp (-(c₀ * δ)) :=
              hI_c0.trans (by linarith [Real.add_one_le_exp (-(c₀ * δ))])
            have hI_pow : I_val ^ B 0 ≤ Real.exp (-(c₀ * t ^ (m 0 / 2))) := by
              have hpow := pow_le_pow_left₀ hI_nonneg hI_exp (B 0)
              rw [← Real.exp_nat_mul] at hpow
              refine hpow.trans_eq ?_
              congr 1
              dsimp only [δ]
              field_simp [hBp.ne']
            have hexp_tail := exp_neg_le_rpow' hr_nn
              (mul_pos hc₀_pos (Real.rpow_pos_of_pos ht (m 0 / 2)))
            have hexp_t : (c₀ * t ^ (m 0 / 2)) ^ (-r) = c₀ ^ (-r) * t ^ (-p) := by
              rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
              congr 2
              dsimp only [r]
              field_simp [hm0.ne']
            have hexp_x : 1 ≤ Real.exp (∑ j : Fin M, M_sub j * |x j|) :=
              Real.one_le_exp
                (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn j) (abs_nonneg (x j)))
            have hKc_le : C_exp * c₀ ^ (-r) ≤ K :=
              (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            calc (∫ ω, Real.exp (-t * ruelleVecTreeZ m a B G x ω) ∂ruelleVecMeasure (k + 1) B M)
                = I_val ^ B 0 := hsucc
              _ ≤ Real.exp (-(c₀ * t ^ (m 0 / 2))) := hI_pow
              _ ≤ C_exp * (c₀ * t ^ (m 0 / 2)) ^ (-r) := hexp_tail
              _ = (C_exp * c₀ ^ (-r)) * t ^ (-p) := by rw [hexp_t]; ring
              _ ≤ (C_exp * c₀ ^ (-r)) * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) := by
                  have h1 : C_exp * c₀ ^ (-r) ≤
                      C_exp * c₀ ^ (-r) * Real.exp (∑ j : Fin M, M_sub j * |x j|) := by
                    have := mul_le_mul_of_nonneg_left hexp_x
                      (by positivity : 0 ≤ C_exp * c₀ ^ (-r))
                    linarith
                  exact mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t ^ (-p))
              _ ≤ K * Real.exp (∑ j : Fin M, M_sub j * |x j|) * t ^ (-p) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hKc_le (Real.exp_pos _).le) (by positivity)

end VecLargeTTail

end ProbabilityTheory
