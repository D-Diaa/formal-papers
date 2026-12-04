module

public import PaperLib.Dynamics.NilfactorGowers.ContPolySquare

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Dyadic Maximal Theorem and Full $L^p$ Difference Square Function for Continuous Polynomial Curves

This module proves:

1. Exponentially decaying $L^2$ Littlewood–Paley piece bounds
   (`exists_dyadic_diff_gaussDiff_sq_two_le`).
2. Summing geometric piece bounds via Gaussian telescoping to obtain the uniform-in-$K$ dyadic
   difference square-function bound at exponent $1 < p < \infty$.
3. **Theorem 1** (`exists_contPolyMaximal_le`): Stein–Wainger bootstrap establishing the $L^p$
   boundedness of `contPolyMaximal d` for every $1 < p < \infty$ ($1 \le d$).
4. **Full $L^p$ Dyadic Difference Square-Function Bound**
   (`exists_contPolyAvg_sub_anisoGaussAvg_sq_le`) for every $1 < p < \infty$.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox
  PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ContPolyCurve

public section

/-! ### 1. Littlewood–Paley Pieces at $L^2$ -/

/-- Measurability of `gaussDiff d j F`. -/
theorem measurable_gaussDiff {d : ℕ} (j : ℤ) {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) :
    Measurable (gaussDiff d j F) := by
  have haux : ∀ k : ℤ, Measurable (anisoGaussAvgZ d k F) := fun k ↦ by
    have hm : StronglyMeasurable (Function.uncurry fun (x y : Fin d → ℝ) ↦
        (anisoGaussKernelZ d k y : ℂ) * F (x + y)) :=
      ((Complex.continuous_ofReal.measurable.comp
          (continuous_anisoGaussKernelZ d k).measurable |>.comp measurable_snd).mul
        (hF.comp (measurable_fst.add measurable_snd))).stronglyMeasurable
    exact hm.integral_prod_right.measurable
  rw [show gaussDiff d j F = fun x ↦ anisoGaussAvgZ d (j - 1) F x - anisoGaussAvgZ d j F x from
    funext (gaussDiff_apply d j F)]
  exact (haux (j - 1)).sub (haux j)

/-- $L^p$ boundedness of `gaussDiff d j` with constant $2$ ($1 \le p < \infty$). -/
theorem eLpNorm_gaussDiff_le {d : ℕ} (j : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) :
    eLpNorm (gaussDiff d j F) p volume ≤ 2 * eLpNorm F p volume := by
  calc eLpNorm (gaussDiff d j F) p volume
      = eLpNorm (anisoGaussAvgZ d (j - 1) F - anisoGaussAvgZ d j F) p volume := by
          rw [show gaussDiff d j F = anisoGaussAvgZ d (j - 1) F - anisoGaussAvgZ d j F from
            funext (gaussDiff_apply d j F)]
    _ ≤ eLpNorm (anisoGaussAvgZ d (j - 1) F) p volume +
          eLpNorm (anisoGaussAvgZ d j F) p volume := eLpNorm_sub_le hp
    _ ≤ eLpNorm F p volume + eLpNorm F p volume :=
        add_le_add (eLpNorm_anisoGaussAvgZ_le d (j - 1) hp hpt hF)
          (eLpNorm_anisoGaussAvgZ_le d j hp hpt hF)
    _ = 2 * eLpNorm F p volume := (two_mul _).symm

/-- Decaying $L^2$ square-function bound for the Littlewood–Paley frequency pieces
`(contPolyAvg d (2^k) - anisoGaussAvg d k) (gaussDiff d (k + n) F)`. -/
theorem exists_dyadic_diff_gaussDiff_sq_two_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (n : ℤ) (F : (Fin d → ℝ) → ℂ),
      Measurable F → MemLp F 2 volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) F) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2)) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (C * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs)) *
          eLpNorm F 2 volume := by
  obtain ⟨C₀, hC₀, hsum⟩ := exists_dyadic_diff_gaussDiff_sq_sum_le hd
  refine ⟨C₀, hC₀, fun K n F hF hFLp ↦ ?_⟩
  set B : ℝ := C₀ * ((2 : ℝ) ^ (-(1 / (d : ℝ)))) ^ n.natAbs
  have hB : 0 ≤ B := by positivity
  let piece : Fin K → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ := fun k g x ↦
    contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
      anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x
  let S : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ := fun g x ↦
    Real.sqrt (∑ k : Fin K, ‖piece k g x‖ ^ 2)
  have hpiece_meas : ∀ (k : Fin K) {g : (Fin d → ℝ) → ℂ}, Measurable g →
      Measurable (piece k g) := fun k _ hg ↦
    (measurable_contPolyAvg d _ (measurable_gaussDiff _ hg)).sub
      (measurable_anisoGaussAvg d k.1 (measurable_gaussDiff _ hg))
  have hS_smooth : ∀ G : (Fin d → ℝ) → ℂ, Continuous G → Integrable G volume →
      Integrable (contFourier G) volume →
      eLpNorm (S G) 2 volume ≤ ENNReal.ofReal (Real.sqrt B) * eLpNorm G 2 volume := by
    intro G hGc hGi hGfi
    let m : Fin K → (Fin d → ℝ) → ℂ := fun k ξ ↦
      (contPolyMult d ((2 : ℝ) ^ (k.1 : ℤ)) ξ - anisoGaussMultZ d (k.1 : ℤ) ξ) *
        gaussDiffMult d ((k.1 : ℤ) + n) ξ
    have hm_meas : ∀ k : Fin K, Measurable (m k) := fun k ↦ by
      have h2 : Continuous (gaussDiffMult d ((k.1 : ℤ) + n)) := by
        rw [show gaussDiffMult d ((k.1 : ℤ) + n) = fun ξ ↦
            anisoGaussMultZ d ((k.1 : ℤ) + n - 1) ξ - anisoGaussMultZ d ((k.1 : ℤ) + n) ξ from
          funext (gaussDiffMult_apply d _)]
        exact (continuous_anisoGaussMultZ d ((k.1 : ℤ) + n - 1)).sub
          (continuous_anisoGaussMultZ d ((k.1 : ℤ) + n))
      exact (((continuous_contPolyMult d _).sub (continuous_anisoGaussMultZ d _)).mul h2).measurable
    have hm_sum : ∀ ξ : Fin d → ℝ, ∑ k : Fin K, ‖m k ξ‖ ^ 2 ≤ B := fun ξ ↦ by
      dsimp only [m]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ‖(contPolyMult d ((2 : ℝ) ^ (k : ℤ)) ξ - anisoGaussMultZ d (k : ℤ) ξ) *
          gaussDiffMult d ((k : ℤ) + n) ξ‖ ^ 2)]
      exact hsum K n ξ
    have hcm_eq : ∀ (k : Fin K) (x : Fin d → ℝ), contMult (m k) G x = piece k G x := by
      intro k x
      set j : ℤ := (k.1 : ℤ) + n
      let H : (Fin d → ℝ) → ℂ := gaussDiff d j G
      have hH_eq : H = fun y ↦ anisoGaussAvgZ d (j - 1) G y - anisoGaussAvgZ d j G y :=
        funext (gaussDiff_apply d j G)
      have hG_bd : ∃ M : ℝ, ∀ y : Fin d → ℝ, ‖G y‖ ≤ M := by
        refine ⟨∫ ξ : Fin d → ℝ, ‖contFourier G ξ‖, fun y ↦ ?_⟩
        rw [← contFourierInv_contFourier_eq hGc hGi hGfi y]
        calc ‖contFourierInv (contFourier G) y‖
            = ‖∫ ξ : Fin d → ℝ, contFourier G ξ * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ := rfl
          _ ≤ ∫ ξ : Fin d → ℝ, ‖contFourier G ξ * Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ := norm_integral_le_integral_norm _
          _ = ∫ ξ : Fin d → ℝ, ‖contFourier G ξ‖ := by
              refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
              have h1 := norm_exp_pi_I_sum 2 y ξ
              norm_num at h1; dsimp only; rw [norm_mul, h1, mul_one]
      obtain ⟨MG, hMG⟩ := hG_bd
      have hGA_cont : ∀ r : ℤ, Continuous (anisoGaussAvgZ d r G) := fun r ↦ by
        refine continuous_of_dominated
          (bound := fun y : Fin d → ℝ ↦ anisoGaussKernelZ d r y * MG) ?_ ?_
          ((integrable_anisoGaussKernelZ d r).mul_const MG) ?_
        · intro u
          exact ((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d r)).mul
            (hGc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
        · intro u
          refine ae_of_all _ fun y ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d r y)]
          exact mul_le_mul_of_nonneg_left (hMG (u + y)) (anisoGaussKernelZ_nonneg d r y)
        · refine ae_of_all _ fun y ↦
            continuous_const.mul (hGc.comp (continuous_id.add continuous_const))
      have hGA_int : ∀ r : ℤ, Integrable (anisoGaussAvgZ d r G) volume := fun r ↦ by
        refine ⟨(hGA_cont r).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hle := lintegral_enorm_anisoGaussAvgZ_rpow_le d r le_rfl hGc.measurable
        simp only [ENNReal.rpow_one] at hle
        exact lt_of_le_of_lt hle hGi.2
      have hH_cont : Continuous H := hH_eq.symm ▸ (hGA_cont (j - 1)).sub (hGA_cont j)
      have hH_int : Integrable H volume := hH_eq.symm ▸ (hGA_int (j - 1)).sub (hGA_int j)
      have hH_cf : ∀ ξ : Fin d → ℝ, contFourier H ξ = gaussDiffMult d j ξ * contFourier G ξ := by
        intro ξ
        have hexp_m : Continuous fun y : Fin d → ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) := by
          fun_prop
        have hgi : ∀ r : ℤ, Integrable (fun y : Fin d → ℝ ↦ anisoGaussAvgZ d r G y *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) volume :=
          fun r ↦ (hGA_int r).norm.mono'
            ((hGA_cont r).aestronglyMeasurable.mul hexp_m.aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by
              have h1 := norm_exp_pi_I_sum (-2) y ξ
              norm_num at h1
              rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I *
                  ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ) =
                -(2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) by ring,
                h1, mul_one])
        have hsub : contFourier H ξ =
            contFourier (anisoGaussAvgZ d (j - 1) G) ξ - contFourier (anisoGaussAvgZ d j G) ξ := by
          change (∫ y : Fin d → ℝ,
              H y *
                Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) =
            (∫ y : Fin d → ℝ, anisoGaussAvgZ d (j - 1) G y *
                Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) -
            (∫ y : Fin d → ℝ, anisoGaussAvgZ d j G y *
                Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)))
          simp_rw [hH_eq]
          refine (integral_congr_ae (ae_of_all _ fun y ↦ sub_mul _ _ _)).trans
            (integral_sub (hgi (j - 1)) (hgi j))
        rw [hsub, contFourier_anisoGaussAvgZ (j - 1) hGi ξ, contFourier_anisoGaussAvgZ j hGi ξ,
          gaussDiffMult_apply, sub_mul]
      have hH_fint : Integrable (contFourier H) volume := by
        refine hGfi.norm.mono' (continuous_contFourier hH_int).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ ?_)
        rw [hH_cf ξ, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_gaussDiffMult_le_one d j ξ)
      have h1 : contMult (contPolyMult d ((2 : ℝ) ^ k.1)) H x =
          contPolyAvg d ((2 : ℝ) ^ k.1) H x :=
        contMult_contPolyMult_eq_contPolyAvg ((2 : ℝ) ^ k.1) hH_cont hH_int hH_fint x
      have h2 : contMult (anisoGaussMultZ d (k.1 : ℤ)) H x = anisoGaussAvg d k.1 H x := by
        rw [anisoGaussAvg_eq_anisoGaussAvgZ]
        exact contMult_anisoGaussMultZ_eq_anisoGaussAvgZ (k.1 : ℤ) hH_int x
      have hexp_c : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      have hpm_int : Integrable (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ k.1) ξ * contFourier H ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume :=
        hH_fint.norm.mono'
          (((continuous_contPolyMult d _).aestronglyMeasurable.mul hH_fint.aestronglyMeasurable).mul
            hexp_c.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            have hn := norm_exp_pi_I_sum 2 x ξ
            norm_num at hn; rw [norm_mul, norm_mul, hn, mul_one]
            exact mul_le_of_le_one_left (norm_nonneg _) (norm_contPolyMult_le_one d _ ξ))
      have hgm_int : Integrable (fun ξ ↦ anisoGaussMultZ d (k.1 : ℤ) ξ * contFourier H ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume :=
        hH_fint.norm.mono'
          (((continuous_anisoGaussMultZ d _).aestronglyMeasurable.mul
            hH_fint.aestronglyMeasurable).mul hexp_c.aestronglyMeasurable)
          (ae_of_all _ fun ξ ↦ by
            have hn := norm_exp_pi_I_sum 2 x ξ
            norm_num at hn; rw [norm_mul, norm_mul, hn, mul_one]
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            change ‖(Real.exp (-Real.pi *
              ∑ i : Fin d, (anisoScaleZ i (k.1 : ℤ) * ξ i) ^ 2) : ℂ)‖ ≤ 1
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
            have : 0 ≤ Real.pi * ∑ i : Fin d, (anisoScaleZ i (k.1 : ℤ) * ξ i) ^ 2 :=
              mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            linarith)
      have hsub_cm : contMult (m k) G x =
          contMult (contPolyMult d ((2 : ℝ) ^ k.1)) H x -
            contMult (anisoGaussMultZ d (k.1 : ℤ)) H x := by
        change (∫ ξ : Fin d → ℝ,
            (contPolyMult d ((2 : ℝ) ^ (k.1 : ℤ)) ξ - anisoGaussMultZ d (k.1 : ℤ) ξ) *
              gaussDiffMult d ((k.1 : ℤ) + n) ξ * contFourier G ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
          (∫ ξ : Fin d → ℝ, contPolyMult d ((2 : ℝ) ^ k.1) ξ * contFourier H ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) -
          (∫ ξ : Fin d → ℝ, anisoGaussMultZ d (k.1 : ℤ) ξ * contFourier H ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))
        refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans (integral_sub hpm_int hgm_int)
        rw [hH_cf ξ, zpow_natCast]; ring
      rw [hsub_cm, h1, h2]
    have hbd := eLpNorm_sq_contMult_two_le m hm_meas hB hm_sum hGc hGi hGfi
    simpa only [S, hcm_eq] using hbd
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hscale_ne : (ENNReal.ofReal (Real.sqrt B) + 4 * (K : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hscale_top : (ENNReal.ofReal (Real.sqrt B) + 4 * (K : ℝ≥0∞) + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top K)⟩, ENNReal.one_ne_top⟩
  set ε : ℝ≥0∞ := (δ : ℝ≥0∞) / (ENNReal.ofReal (Real.sqrt B) + 4 * (K : ℝ≥0∞) + 1)
  have hε : ε ≠ 0 := by
    intro h0
    rcases ENNReal.div_eq_zero_iff.mp h0 with h | h
    · exact (ENNReal.coe_pos.mpr hδ).ne' h
    · exact hscale_top h
  obtain ⟨G, hGc, hGi, hGfi, hFG⟩ :=
    exists_smooth_fourier_approx (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hFLp hε
  have hG_Lp : MemLp G 2 volume :=
    memLp_of_continuous_integrable_fourier hGc hGi hGfi (by norm_num)
  have hsub_Lp : MemLp (F - G) 2 volume := hFLp.sub hG_Lp
  have hS_tri : eLpNorm (S F) 2 volume ≤ eLpNorm (S (F - G)) 2 volume + eLpNorm (S G) 2 volume := by
    have hae : ∀ k : Fin K, ∀ᵐ x : Fin d → ℝ,
        piece k F x = piece k (F - G) x + piece k G x := fun k ↦ by
      set j : ℤ := (k.1 : ℤ) + n
      have hgd_add : ∀ᵐ u : Fin d → ℝ,
          gaussDiff d j F u = gaussDiff d j (F - G) u + gaussDiff d j G u := by
        have h1 := anisoGaussAvgZ_add_ae_of_memLp d (j - 1) (by norm_num) ENNReal.ofNat_ne_top
          (by norm_num) ENNReal.ofNat_ne_top (hF.sub hGc.measurable) hGc.measurable hsub_Lp hG_Lp
        have h2 := anisoGaussAvgZ_add_ae_of_memLp d j (by norm_num) ENNReal.ofNat_ne_top
          (by norm_num) ENNReal.ofNat_ne_top (hF.sub hGc.measurable) hGc.measurable hsub_Lp hG_Lp
        have heq : (F - G) + G = F := by ext u; simp
        filter_upwards [h1, h2] with u hu1 hu2
        rw [heq] at hu1 hu2
        simp only [gaussDiff_apply, Pi.add_apply] at hu1 hu2 ⊢; rw [hu1, hu2]; ring
      have hgd_Lp1 : MemLp (gaussDiff d j (F - G)) 2 volume :=
        memLp_iff.mpr (lt_of_le_of_lt
          (eLpNorm_gaussDiff_le j (by norm_num) ENNReal.ofNat_ne_top (hF.sub hGc.measurable))
          (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hsub_Lp.eLpNorm_lt_top))
      have hgd_Lp2 : MemLp (gaussDiff d j G) 2 volume :=
        memLp_iff.mpr (lt_of_le_of_lt
          (eLpNorm_gaussDiff_le j (by norm_num) ENNReal.ofNat_ne_top hGc.measurable)
          (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hG_Lp.eLpNorm_lt_top))
      have hdiff0_m : Measurable (gaussDiff d j F - (gaussDiff d j (F - G) + gaussDiff d j G)) :=
        (measurable_gaussDiff j hF).sub
          ((measurable_gaussDiff j (hF.sub hGc.measurable)).add
            (measurable_gaussDiff j hGc.measurable))
      have h0 : eLpNorm (gaussDiff d j F - (gaussDiff d j (F - G) + gaussDiff d j G))
          2 volume = 0 := by
        rw [eLpNorm_eq_zero_iff two_ne_zero]
        filter_upwards [hgd_add] with u hu
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, hu, sub_self]
      have hcpa_congr : ∀ᵐ x : Fin d → ℝ,
          contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d j F) x =
          contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d j (F - G) + gaussDiff d j G) x := by
        have hdiff0 : eLpNorm (contPolyAvg d ((2 : ℝ) ^ k.1)
            (gaussDiff d j F - (gaussDiff d j (F - G) + gaussDiff d j G))) 2 volume = 0 := by
          have hle := eLpNorm_contPolyAvg_le d ((2 : ℝ) ^ k.1) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            ENNReal.ofNat_ne_top hdiff0_m
          rw [h0] at hle; exact le_antisymm hle zero_le
        have hzero := (eLpNorm_eq_zero_iff two_ne_zero).mp hdiff0
        have hlin := contPolyAvg_add_ae d ((2 : ℝ) ^ k.1) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          ENNReal.ofNat_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) ENNReal.ofNat_ne_top hdiff0_m
          ((measurable_gaussDiff j (hF.sub hGc.measurable)).add
            (measurable_gaussDiff j hGc.measurable))
          (memLp_iff.mpr (by rw [h0]; exact ENNReal.zero_lt_top))
          (hgd_Lp1.add hgd_Lp2)
        have hsum_eq : (gaussDiff d j F - (gaussDiff d j (F - G) + gaussDiff d j G)) +
            (gaussDiff d j (F - G) + gaussDiff d j G) = gaussDiff d j F := by ext u; simp
        filter_upwards [hzero, hlin] with x hx0 hxl
        rw [hsum_eq] at hxl
        simp only [Pi.add_apply, Pi.zero_apply] at hxl hx0
        rw [hxl, hx0, zero_add]
      have hga_congr : ∀ᵐ x : Fin d → ℝ,
          anisoGaussAvg d k.1 (gaussDiff d j F) x =
          anisoGaussAvg d k.1 (gaussDiff d j (F - G) + gaussDiff d j G) x := by
        refine ae_of_all _ fun x ↦ ?_
        simp only [anisoGaussAvg_eq_anisoGaussAvgZ]
        change ∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k.1 : ℤ) y : ℂ) * gaussDiff d j F (x + y) =
          ∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k.1 : ℤ) y : ℂ) *
            (gaussDiff d j (F - G) + gaussDiff d j G) (x + y)
        refine integral_congr_ae ?_
        have hsh := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae hgd_add
        filter_upwards [hsh] with y hy; simp only [Pi.add_apply] at hy ⊢; rw [hy]
      have hcpa_add := contPolyAvg_add_ae d ((2 : ℝ) ^ k.1) (by norm_num) ENNReal.ofNat_ne_top
        (by norm_num) ENNReal.ofNat_ne_top (measurable_gaussDiff j (hF.sub hGc.measurable))
        (measurable_gaussDiff j hGc.measurable) hgd_Lp1 hgd_Lp2
      have hga_add := anisoGaussAvgZ_add_ae_of_memLp d (k.1 : ℤ) (by norm_num) ENNReal.ofNat_ne_top
        (by norm_num) ENNReal.ofNat_ne_top (measurable_gaussDiff j (hF.sub hGc.measurable))
        (measurable_gaussDiff j hGc.measurable) hgd_Lp1 hgd_Lp2
      filter_upwards [hcpa_congr, hga_congr, hcpa_add, hga_add] with x h1 h2 h3 h4
      dsimp only [piece]
      rw [h1, h2, h3, anisoGaussAvg_eq_anisoGaussAvgZ, h4]
      simp only [Pi.add_apply, anisoGaussAvg_eq_anisoGaussAvgZ]; ring
    have hae_all : ∀ᵐ x : Fin d → ℝ, S F x =
        Real.sqrt (∑ k : Fin K, ‖piece k (F - G) x + piece k G x‖ ^ 2) := by
      filter_upwards [ae_all_iff.mpr hae] with x hx
      dsimp only [S]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
    rw [eLpNorm_congr_ae hae_all]
    exact eLpNorm_sq_add_le (by norm_num)
      (fun k ↦ hpiece_meas k (hF.sub hGc.measurable)) (fun k ↦ hpiece_meas k hGc.measurable)
  have hS_err : eLpNorm (S (F - G)) 2 volume ≤ 4 * (K : ℝ≥0∞) * eLpNorm (F - G) 2 volume := by
    have hS_m : Measurable (S (F - G)) := Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ (hpiece_meas k (hF.sub hGc.measurable)).norm.pow_const 2)
    have hpt : ∀ x : Fin d → ℝ, ‖S (F - G) x‖ₑ ≤ ‖∑ k : Fin K, ‖piece k (F - G) x‖‖ₑ := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc S (F - G) x ≤ Real.sqrt ((∑ k : Fin K, ‖piece k (F - G) x‖) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
        _ = _ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hsum_le : ∀ s : Finset (Fin K),
        eLpNorm (fun x ↦ ∑ k ∈ s, ‖piece k (F - G) x‖) 2 volume ≤
          (s.card : ℝ≥0∞) * (4 * eLpNorm (F - G) 2 volume) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        simp only [Finset.sum_insert has, Finset.card_insert_of_notMem has, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        have h1 : eLpNorm (fun x ↦ ‖piece a (F - G) x‖) 2 volume ≤
            4 * eLpNorm (F - G) 2 volume := by
          rw [eLpNorm_norm]
          · calc eLpNorm (piece a (F - G)) 2 volume
                ≤ eLpNorm (contPolyAvg d ((2 : ℝ) ^ a.1)
                    (gaussDiff d ((a.1 : ℤ) + n) (F - G))) 2 volume +
                  eLpNorm (anisoGaussAvg d a.1
                    (gaussDiff d ((a.1 : ℤ) + n) (F - G))) 2 volume :=
                  eLpNorm_sub_le (by norm_num)
              _ ≤ eLpNorm (gaussDiff d ((a.1 : ℤ) + n) (F - G)) 2 volume +
                  eLpNorm (gaussDiff d ((a.1 : ℤ) + n) (F - G)) 2 volume := by
                  refine add_le_add (eLpNorm_contPolyAvg_le d _ (by norm_num)
                    ENNReal.ofNat_ne_top (measurable_gaussDiff _ (hF.sub hGc.measurable))) ?_
                  have hga : anisoGaussAvg d a.1 (gaussDiff d ((a.1 : ℤ) + n) (F - G)) =
                      anisoGaussAvgZ d (a.1 : ℤ) (gaussDiff d ((a.1 : ℤ) + n) (F - G)) :=
                    funext fun x ↦ anisoGaussAvg_eq_anisoGaussAvgZ d a.1 _ x
                  rw [hga]
                  exact eLpNorm_anisoGaussAvgZ_le d (a.1 : ℤ) (by norm_num)
                    ENNReal.ofNat_ne_top (measurable_gaussDiff _ (hF.sub hGc.measurable))
              _ = 2 * eLpNorm (gaussDiff d ((a.1 : ℤ) + n) (F - G)) 2 volume := (two_mul _).symm
              _ ≤ 2 * (2 * eLpNorm (F - G) 2 volume) :=
                  mul_le_mul_right (eLpNorm_gaussDiff_le _ (by norm_num) ENNReal.ofNat_ne_top
                    (hF.sub hGc.measurable)) _
              _ = 4 * eLpNorm (F - G) 2 volume := by ring
          · exact (hpiece_meas a (hF.sub hGc.measurable)).aestronglyMeasurable
        calc eLpNorm (fun x ↦ ‖piece a (F - G) x‖ + ∑ k ∈ s, ‖piece k (F - G) x‖) 2 volume
            ≤ eLpNorm (fun x ↦ ‖piece a (F - G) x‖) 2 volume +
              eLpNorm (fun x ↦ ∑ k ∈ s, ‖piece k (F - G) x‖) 2 volume :=
              eLpNorm_add_le (f := fun x ↦ ‖piece a (F - G) x‖)
                (g := fun x ↦ ∑ k ∈ s, ‖piece k (F - G) x‖) (by norm_num)
          _ ≤ 4 * eLpNorm (F - G) 2 volume +
                (s.card : ℝ≥0∞) * (4 * eLpNorm (F - G) 2 volume) := add_le_add h1 ih
          _ = (s.card : ℝ≥0∞) * (4 * eLpNorm (F - G) 2 volume) +
                4 * eLpNorm (F - G) 2 volume := add_comm _ _
    calc eLpNorm (S (F - G)) 2 volume
        ≤ eLpNorm (fun x ↦ ∑ k : Fin K, ‖piece k (F - G) x‖) 2 volume :=
          eLpNorm_mono_eNorm hS_m.aestronglyMeasurable hpt
      _ ≤ (K : ℝ≥0∞) * (4 * eLpNorm (F - G) 2 volume) := by simpa using hsum_le Finset.univ
      _ = 4 * (K : ℝ≥0∞) * eLpNorm (F - G) 2 volume := by ring
  have hG_le : eLpNorm G 2 volume ≤ eLpNorm F 2 volume + eLpNorm (F - G) 2 volume := by
    have heq : G = F + (G - F) := by ext x; simp
    have hneg : eLpNorm (G - F) 2 volume = eLpNorm (F - G) 2 volume := by
      have : G - F = -(F - G) := by ext x; simp
      rw [this, eLpNorm_neg]
    calc eLpNorm G 2 volume = eLpNorm (F + (G - F)) 2 volume := by conv_lhs => rw [heq]
      _ ≤ eLpNorm F 2 volume + eLpNorm (G - F) 2 volume := eLpNorm_add_le (by norm_num)
      _ = eLpNorm F 2 volume + eLpNorm (F - G) 2 volume := by rw [hneg]
  have hmul_eps : (ENNReal.ofReal (Real.sqrt B) + 4 * (K : ℝ≥0∞)) * ε ≤ (δ : ℝ≥0∞) := by
    calc (ENNReal.ofReal (Real.sqrt B) + 4 * (K : ℝ≥0∞)) * ε
        ≤ (ENNReal.ofReal (Real.sqrt B) + 4 * (K : ℝ≥0∞) + 1) * ε :=
          mul_le_mul_left le_self_add _
      _ = (δ : ℝ≥0∞) := ENNReal.mul_div_cancel hscale_ne hscale_top
  calc eLpNorm (S F) 2 volume
      ≤ 4 * (K : ℝ≥0∞) * eLpNorm (F - G) 2 volume +
          ENNReal.ofReal (Real.sqrt B) * eLpNorm G 2 volume :=
        hS_tri.trans (add_le_add hS_err (hS_smooth G hGc hGi hGfi))
    _ ≤ 4 * (K : ℝ≥0∞) * ε + ENNReal.ofReal (Real.sqrt B) * (eLpNorm F 2 volume + ε) :=
        add_le_add (mul_le_mul_right hFG _)
          (mul_le_mul_right (hG_le.trans (add_le_add_right hFG _)) _)
    _ = ENNReal.ofReal (Real.sqrt B) * eLpNorm F 2 volume +
          (ENNReal.ofReal (Real.sqrt B) + 4 * (K : ℝ≥0∞)) * ε := by rw [mul_add]; ring
    _ ≤ ENNReal.ofReal (Real.sqrt B) * eLpNorm F 2 volume + (δ : ℝ≥0∞) :=
        add_le_add_right hmul_eps _

/-! ### 2. Telescoping Littlewood–Paley Pieces and Interpolation Helpers -/

private lemma eLpNorm_dyadic_diff_sq_of_piece_decay {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 < p)
    {A ρ : ℝ} (hA : 0 < A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpiece : ∀ (K : ℕ) (n : ℤ) (F : (Fin d → ℝ) → ℂ), Measurable F →
      MemLp F (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) F) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2))
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (A * ρ ^ n.natAbs) * eLpNorm F (ENNReal.ofReal p) volume)
    (K : ℕ) (F : (Fin d → ℝ) → ℂ) (hF : Measurable F) (hFLp : MemLp F (ENNReal.ofReal p) volume) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
        ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2))
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * A / (1 - ρ)) * eLpNorm F (ENNReal.ofReal p) volume := by
  have hp_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp1
  have hp_le1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := hp_gt1.le
  let D : Fin K → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ := fun k g x ↦
    contPolyAvg d ((2 : ℝ) ^ k.1) g x - anisoGaussAvg d k.1 g x
  have hD_meas : ∀ (k : Fin K) {g : (Fin d → ℝ) → ℂ}, Measurable g → Measurable (D k g) :=
    fun k _ hg ↦ (measurable_contPolyAvg d _ hg).sub (measurable_anisoGaussAvg d k.1 hg)
  have hD_norm : ∀ (k : Fin K) {g : (Fin d → ℝ) → ℂ}, Measurable g →
      eLpNorm (D k g) (ENNReal.ofReal p) volume ≤ 2 * eLpNorm g (ENNReal.ofReal p) volume := by
    intro k g hg
    calc eLpNorm (D k g) (ENNReal.ofReal p) volume
        ≤ eLpNorm (contPolyAvg d ((2 : ℝ) ^ k.1) g) (ENNReal.ofReal p) volume +
            eLpNorm (anisoGaussAvg d k.1 g) (ENNReal.ofReal p) volume := eLpNorm_sub_le hp_le1
      _ ≤ eLpNorm g (ENNReal.ofReal p) volume + eLpNorm g (ENNReal.ofReal p) volume := by
          refine add_le_add (eLpNorm_contPolyAvg_le d _ hp_le1 ENNReal.ofReal_ne_top hg) ?_
          have hga : anisoGaussAvg d k.1 g = anisoGaussAvgZ d (k.1 : ℤ) g :=
            funext fun x ↦ anisoGaussAvg_eq_anisoGaussAvgZ d k.1 g x
          rw [hga]
          exact eLpNorm_anisoGaussAvgZ_le d (k.1 : ℤ) hp_le1 ENNReal.ofReal_ne_top hg
      _ = 2 * eLpNorm g (ENNReal.ofReal p) volume := (two_mul _).symm
  have hD_add_ae : ∀ (k : Fin K) {g₁ g₂ : (Fin d → ℝ) → ℂ}, Measurable g₁ → Measurable g₂ →
      MemLp g₁ (ENNReal.ofReal p) volume → MemLp g₂ (ENNReal.ofReal p) volume →
      ∀ᵐ x : Fin d → ℝ, D k (g₁ + g₂) x = D k g₁ x + D k g₂ x := by
    intro k g₁ g₂ hg₁ hg₂ hL₁ hL₂
    have h1 := contPolyAvg_add_ae d ((2 : ℝ) ^ k.1) hp_le1 ENNReal.ofReal_ne_top hp_le1
      ENNReal.ofReal_ne_top hg₁ hg₂ hL₁ hL₂
    have h2 := anisoGaussAvgZ_add_ae_of_memLp d (k.1 : ℤ) hp_le1 ENNReal.ofReal_ne_top hp_le1
      ENNReal.ofReal_ne_top hg₁ hg₂ hL₁ hL₂
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [D]
    simp only [anisoGaussAvg_eq_anisoGaussAvgZ]
    rw [hx1, hx2]; simp only [Pi.add_apply]; ring
  have hN_bound : ∀ N : ℕ,
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖D k F x‖ ^ 2)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (2 * A / (1 - ρ)) * eLpNorm F (ENNReal.ofReal p) volume +
          ∑ k : Fin K, (2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F)
              (ENNReal.ofReal p) volume +
            2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F)
              (ENNReal.ofReal p) volume) := by
    intro N
    set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let FN : Fin K → (Fin d → ℝ) → ℂ := fun k x ↦ ∑ n ∈ I, gaussDiff d ((k.1 : ℤ) + n) F x
    have hFN_tele : ∀ (k : Fin K) (x : Fin d → ℝ),
        FN k x = anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F x -
          anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F x := fun k x ↦ by
      let g : ℕ → ℂ := fun m ↦ anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1 + (m : ℤ)) F x
      have htele : ∀ M : ℕ, ∑ m ∈ Finset.range M, (g m - g (m + 1)) = g 0 - g M := fun M ↦ by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      let φ : ℕ → ℤ := fun m ↦ -(N : ℤ) + (m : ℤ)
      have hbij : ∑ n ∈ I, gaussDiff d ((k.1 : ℤ) + n) F x =
          ∑ m ∈ Finset.range (2 * N + 1), (g m - g (m + 1)) := by
        refine (Finset.sum_nbij φ ?_ ?_ ?_ ?_).symm
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; dsimp only [φ]; omega
        · intro a _ b _ hab; dsimp only [φ] at hab; omega
        · intro n hn; rw [Finset.mem_coe, Finset.mem_Icc] at hn
          refine ⟨(n + (N : ℤ)).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          dsimp only [φ]; omega
        · intro m _
          dsimp only [g, φ]
          rw [gaussDiff_apply]
          have h1 : (k.1 : ℤ) - (N : ℤ) - 1 + (m : ℤ) = (k.1 : ℤ) + (-(N : ℤ) + (m : ℤ)) - 1 := by
            ring
          have h2 : (k.1 : ℤ) - (N : ℤ) - 1 + ((m + 1 : ℕ) : ℤ) =
              (k.1 : ℤ) + (-(N : ℤ) + (m : ℤ)) := by push_cast; ring
          rw [h1, h2]
      rw [show FN k x = ∑ n ∈ I, gaussDiff d ((k.1 : ℤ) + n) F x from rfl, hbij, htele]
      dsimp only [g]
      have h0 : (k.1 : ℤ) - (N : ℤ) - 1 + ((0 : ℕ) : ℤ) = (k.1 : ℤ) - (N : ℤ) - 1 := by ring
      have h1 : (k.1 : ℤ) - (N : ℤ) - 1 + ((2 * N + 1 : ℕ) : ℤ) = (k.1 : ℤ) + (N : ℤ) := by
        push_cast; ring
      rw [h0, h1]
    have hFN_m : ∀ k : Fin K, Measurable (FN k) := fun k ↦
      Finset.measurable_sum _ fun n _ ↦ measurable_gaussDiff _ hF
    have hsum_Lp : ∀ (k : Fin K) (s : Finset ℤ),
        MemLp (fun x ↦ ∑ n ∈ s, gaussDiff d ((k.1 : ℤ) + n) F x) (ENNReal.ofReal p) volume := by
      intro k s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        simp only [Finset.sum_insert has]
        have ha : MemLp (gaussDiff d ((k.1 : ℤ) + a) F) (ENNReal.ofReal p) volume :=
          memLp_iff.mpr (lt_of_le_of_lt
            (eLpNorm_gaussDiff_le _ hp_le1 ENNReal.ofReal_ne_top hF)
            (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hFLp.eLpNorm_lt_top))
        exact ha.add ih
    have hFN_Lp : ∀ k : Fin K, MemLp (FN k) (ENNReal.ofReal p) volume := fun k ↦ hsum_Lp k I
    have hDFN_ae : ∀ k : Fin K, ∀ᵐ x : Fin d → ℝ,
        D k (FN k) x = ∑ n ∈ I, D k (gaussDiff d ((k.1 : ℤ) + n) F) x := fun k ↦ by
      have hgen : ∀ s : Finset ℤ,
          ∀ᵐ x : Fin d → ℝ,
            D k (fun u ↦ ∑ n ∈ s, gaussDiff d ((k.1 : ℤ) + n) F u) x =
              ∑ n ∈ s, D k (gaussDiff d ((k.1 : ℤ) + n) F) x := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          refine ae_of_all _ fun x ↦ ?_
          simp only [Finset.sum_empty, D, contPolyAvg_apply, anisoGaussAvg_eq_anisoGaussAvgZ]
          change (∫ _ in (0 : ℝ)..1, (0 : ℂ)) -
            (∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k.1 : ℤ) y : ℂ) * 0) = 0
          simp
        | insert a s has ih =>
          simp only [Finset.sum_insert has]
          have ha_m := measurable_gaussDiff ((k.1 : ℤ) + a) hF
          have hs_m : Measurable fun u ↦ ∑ n ∈ s, gaussDiff d ((k.1 : ℤ) + n) F u :=
            Finset.measurable_sum _ fun n _ ↦ measurable_gaussDiff _ hF
          have ha_Lp : MemLp (gaussDiff d ((k.1 : ℤ) + a) F) (ENNReal.ofReal p) volume :=
            memLp_iff.mpr (lt_of_le_of_lt
              (eLpNorm_gaussDiff_le _ hp_le1 ENNReal.ofReal_ne_top hF)
              (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hFLp.eLpNorm_lt_top))
          have hadd := hD_add_ae k ha_m hs_m ha_Lp (hsum_Lp k s)
          filter_upwards [hadd, ih] with x hx1 hx2
          change D k (gaussDiff d ((k.1 : ℤ) + a) F +
              fun u ↦ ∑ n ∈ s, gaussDiff d ((k.1 : ℤ) + n) F u) x = _
          rw [hx1, hx2]
      exact hgen I
    have hsplit_ae : ∀ᵐ x : Fin d → ℝ,
        Real.sqrt (∑ k : Fin K, ‖D k F x‖ ^ 2) =
        Real.sqrt (∑ k : Fin K, ‖D k (FN k) x + D k (F - FN k) x‖ ^ 2) := by
      have hae : ∀ k : Fin K, ∀ᵐ x : Fin d → ℝ, D k F x = D k (FN k) x + D k (F - FN k) x := by
        intro k
        have h := hD_add_ae k (hFN_m k) (hF.sub (hFN_m k)) (hFN_Lp k) (hFLp.sub (hFN_Lp k))
        have heq : FN k + (F - FN k) = F := by ext u; simp
        filter_upwards [h] with x hx; rwa [heq] at hx
      filter_upwards [ae_all_iff.mpr hae] with x hx
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
    have htri : eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖D k F x‖ ^ 2)) (ENNReal.ofReal p) volume ≤
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖D k (FN k) x‖ ^ 2)) (ENNReal.ofReal p) volume +
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖D k (F - FN k) x‖ ^ 2))
          (ENNReal.ofReal p) volume := by
      rw [eLpNorm_congr_ae hsplit_ae]
      exact eLpNorm_sq_add_le hp_le1 (fun k ↦ hD_meas k (hFN_m k))
        (fun k ↦ hD_meas k (hF.sub (hFN_m k)))
    have hmain_part : eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖D k (FN k) x‖ ^ 2))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (2 * A / (1 - ρ)) * eLpNorm F (ENNReal.ofReal p) volume := by
      have hae_eq : ∀ᵐ x : Fin d → ℝ,
          Real.sqrt (∑ k : Fin K, ‖D k (FN k) x‖ ^ 2) =
          Real.sqrt (∑ k : Fin K, ‖∑ n ∈ I, D k (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2) := by
        filter_upwards [ae_all_iff.mpr hDFN_ae] with x hx
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
      rw [eLpNorm_congr_ae hae_eq]
      have hsum_sq : ∀ s : Finset ℤ,
          eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
              ‖∑ n ∈ s, D k (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2)) (ENNReal.ofReal p) volume ≤
            ∑ n ∈ s, eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
              ‖D k (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2)) (ENNReal.ofReal p) volume := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          simp only [Finset.sum_insert has]
          exact (eLpNorm_sq_add_le hp_le1
            (fun k ↦ hD_meas k (measurable_gaussDiff _ hF))
            (fun k ↦ Finset.measurable_sum _ fun n _ ↦
              hD_meas k (measurable_gaussDiff _ hF))).trans (add_le_add_right ih _)
      have hgeom_I : ∑ n ∈ I, A * ρ ^ n.natAbs ≤ 2 * A / (1 - ρ) := by
        have hpos : ∑ n ∈ I.filter (fun n : ℤ ↦ 0 ≤ n), ρ ^ n.natAbs ≤
            ∑ m ∈ Finset.range (N + 1), ρ ^ m := by
          have hinj : Set.InjOn Int.natAbs ↑(I.filter (fun n : ℤ ↦ 0 ≤ n)) := by
            intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            omega
          have hsub : (I.filter (fun n : ℤ ↦ 0 ≤ n)).image Int.natAbs ⊆ Finset.range (N + 1) := by
            intro m hm; rw [Finset.mem_image] at hm; obtain ⟨n, hn, rfl⟩ := hm
            rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
          rw [← Finset.sum_image (f := fun m ↦ ρ ^ m) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _
        have hneg : ∑ n ∈ I.filter (fun n : ℤ ↦ ¬ 0 ≤ n), ρ ^ n.natAbs ≤
            ∑ m ∈ Finset.range (N + 1), ρ ^ m := by
          have hinj : Set.InjOn Int.natAbs ↑(I.filter (fun n : ℤ ↦ ¬ 0 ≤ n)) := by
            intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            omega
          have hsub : (I.filter (fun n : ℤ ↦ ¬ 0 ≤ n)).image Int.natAbs ⊆ Finset.range (N + 1) := by
            intro m hm; rw [Finset.mem_image] at hm; obtain ⟨n, hn, rfl⟩ := hm
            rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
          rw [← Finset.sum_image (f := fun m ↦ ρ ^ m) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _
        have hgeom : ∑ m ∈ Finset.range (N + 1), ρ ^ m ≤ 1 / (1 - ρ) := by
          rw [geom_sum_eq hρ1.ne, one_div, ← neg_div_neg_eq, neg_sub, neg_sub,
            div_le_iff₀ (by linarith)]
          have : (1 - ρ)⁻¹ * (1 - ρ) = 1 := inv_mul_cancel₀ (by linarith)
          linarith [pow_nonneg hρ0 (N + 1)]
        have hsplit : ∑ n ∈ I, ρ ^ n.natAbs ≤ 2 * (1 / (1 - ρ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not I (fun n : ℤ ↦ 0 ≤ n)]
          linarith
        calc ∑ n ∈ I, A * ρ ^ n.natAbs = A * ∑ n ∈ I, ρ ^ n.natAbs := (Finset.mul_sum _ _ _).symm
          _ ≤ A * (2 * (1 / (1 - ρ))) := mul_le_mul_of_nonneg_left hsplit hA.le
          _ = 2 * A / (1 - ρ) := by ring
      calc eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
              ‖∑ n ∈ I, D k (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2)) (ENNReal.ofReal p) volume
          ≤ ∑ n ∈ I, eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
              ‖D k (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2)) (ENNReal.ofReal p) volume :=
            hsum_sq I
        _ ≤ ∑ n ∈ I, ENNReal.ofReal (A * ρ ^ n.natAbs) * eLpNorm F (ENNReal.ofReal p) volume :=
            Finset.sum_le_sum fun n _ ↦ hpiece K n F hF hFLp
        _ = (∑ n ∈ I, ENNReal.ofReal (A * ρ ^ n.natAbs)) * eLpNorm F (ENNReal.ofReal p) volume :=
            (Finset.sum_mul _ _ _).symm
        _ = ENNReal.ofReal (∑ n ∈ I, A * ρ ^ n.natAbs) * eLpNorm F (ENNReal.ofReal p) volume := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg hA.le (pow_nonneg hρ0 _)]
        _ ≤ ENNReal.ofReal (2 * A / (1 - ρ)) * eLpNorm F (ENNReal.ofReal p) volume :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hgeom_I) _
    have hrem_part : eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖D k (F - FN k) x‖ ^ 2))
          (ENNReal.ofReal p) volume ≤
        ∑ k : Fin K, (2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal p) volume +
          2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F) (ENNReal.ofReal p) volume) := by
      have hrem_m : Measurable fun x ↦ Real.sqrt (∑ k : Fin K, ‖D k (F - FN k) x‖ ^ 2) :=
        Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum _ fun k _ ↦ (hD_meas k (hF.sub (hFN_m k))).norm.pow_const 2)
      have hpt : ∀ x : Fin d → ℝ,
          ‖Real.sqrt (∑ k : Fin K, ‖D k (F - FN k) x‖ ^ 2)‖ₑ ≤
            ‖∑ k : Fin K, ‖D k (F - FN k) x‖‖ₑ := fun x ↦ by
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.sqrt (∑ k : Fin K, ‖D k (F - FN k) x‖ ^ 2)
            ≤ Real.sqrt ((∑ k : Fin K, ‖D k (F - FN k) x‖) ^ 2) :=
              Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
          _ = _ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hsum_eLp : ∀ s : Finset (Fin K),
          eLpNorm (fun x ↦ ∑ k ∈ s, ‖D k (F - FN k) x‖) (ENNReal.ofReal p) volume ≤
            ∑ k ∈ s, eLpNorm (D k (F - FN k)) (ENNReal.ofReal p) volume := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          simp only [Finset.sum_insert has]
          calc eLpNorm (fun x ↦ ‖D a (F - FN a) x‖ + ∑ k ∈ s, ‖D k (F - FN k) x‖)
                (ENNReal.ofReal p) volume
              ≤ eLpNorm (fun x ↦ ‖D a (F - FN a) x‖) (ENNReal.ofReal p) volume +
                eLpNorm (fun x ↦ ∑ k ∈ s, ‖D k (F - FN k) x‖) (ENNReal.ofReal p) volume :=
                eLpNorm_add_le (f := fun x ↦ ‖D a (F - FN a) x‖)
                  (g := fun x ↦ ∑ k ∈ s, ‖D k (F - FN k) x‖) hp_le1
            _ ≤ eLpNorm (D a (F - FN a)) (ENNReal.ofReal p) volume +
                ∑ k ∈ s, eLpNorm (D k (F - FN k)) (ENNReal.ofReal p) volume := by
                rw [eLpNorm_norm]
                · exact add_le_add_right ih _
                · exact (hD_meas a (hF.sub (hFN_m a))).aestronglyMeasurable
      have hterm : ∀ k : Fin K, eLpNorm (D k (F - FN k)) (ENNReal.ofReal p) volume ≤
          2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F)
              (ENNReal.ofReal p) volume +
            2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F)
              (ENNReal.ofReal p) volume := fun k ↦ by
        have hdiff_eq : F - FN k =
            -(anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F) +
              anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F := by
          ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, hFN_tele k x]; ring
        calc eLpNorm (D k (F - FN k)) (ENNReal.ofReal p) volume
            ≤ 2 * eLpNorm (F - FN k) (ENNReal.ofReal p) volume := hD_norm k (hF.sub (hFN_m k))
          _ ≤ 2 * (eLpNorm (-(anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F))
                (ENNReal.ofReal p) volume +
              eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F) (ENNReal.ofReal p) volume) := by
              rw [hdiff_eq]; exact mul_le_mul_right (eLpNorm_add_le hp_le1) _
          _ = _ := by rw [eLpNorm_neg, mul_add]
      exact (eLpNorm_mono_eNorm hrem_m.aestronglyMeasurable hpt).trans
        ((hsum_eLp Finset.univ).trans (Finset.sum_le_sum fun k _ ↦ hterm k))
    exact htri.trans (add_le_add hmain_part hrem_part)
  have htend_rem : Tendsto (fun N : ℕ ↦
      ∑ k : Fin K, (2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F)
          (ENNReal.ofReal p) volume +
        2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F) (ENNReal.ofReal p) volume))
      atTop (𝓝 0) := by
    have hterm_tend : ∀ k : Fin K, Tendsto (fun N : ℕ ↦
        2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F) (ENNReal.ofReal p) volume +
        2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := fun k ↦ by
      have h1 : Tendsto (fun N : ℕ ↦
          2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
        have hbase := tendsto_eLpNorm_anisoGaussAvgZ_neg_memLp hp_gt1 ENNReal.ofReal_ne_top hF hFLp
        have hshift : Tendsto (fun N : ℕ ↦ N + 1 - k.1) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k.1, fun n hn ↦ by omega⟩
        have hmul : Tendsto (fun N : ℕ ↦
            2 * eLpNorm (anisoGaussAvgZ d (-((N + 1 - k.1 : ℕ) : ℤ)) F - F)
              (ENNReal.ofReal p) volume) atTop (𝓝 (2 * 0)) :=
          ENNReal.Tendsto.const_mul (hbase.comp hshift) (Or.inr ENNReal.ofNat_ne_top)
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop k.1] with N hN
        have hidx : -((N + 1 - k.1 : ℕ) : ℤ) = (k.1 : ℤ) - (N : ℤ) - 1 := by omega
        rw [hidx]
      have h2 : Tendsto (fun N : ℕ ↦
          2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F) (ENNReal.ofReal p) volume)
          atTop (𝓝 0) := by
        have hbase :=
          tendsto_eLpNorm_anisoGaussAvgZ_pos_memLp hd hp_gt1 ENNReal.ofReal_ne_top hF hFLp
        have hshift : Tendsto (fun N : ℕ ↦ k.1 + N) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
        have hmul : Tendsto (fun N : ℕ ↦
            2 * eLpNorm (anisoGaussAvgZ d ((k.1 + N : ℕ) : ℤ) F) (ENNReal.ofReal p) volume)
            atTop (𝓝 (2 * 0)) :=
          ENNReal.Tendsto.const_mul (hbase.comp hshift) (Or.inr ENNReal.ofNat_ne_top)
        rw [mul_zero] at hmul
        exact hmul.congr fun N ↦ by push_cast; rfl
      simpa only [add_zero] using h1.add h2
    have hsum_tend : ∀ s : Finset (Fin K), Tendsto (fun N : ℕ ↦
        ∑ k ∈ s, (2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal p) volume +
          2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F) (ENNReal.ofReal p) volume))
        atTop (𝓝 0) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        simp only [Finset.sum_insert has]
        simpa only [add_zero] using (hterm_tend a).add ih
    exact hsum_tend Finset.univ
  have htend_rhs : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (2 * A / (1 - ρ)) * eLpNorm F (ENNReal.ofReal p) volume +
        ∑ k : Fin K, (2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) - (N : ℤ) - 1) F - F)
            (ENNReal.ofReal p) volume +
          2 * eLpNorm (anisoGaussAvgZ d ((k.1 : ℤ) + (N : ℤ)) F) (ENNReal.ofReal p) volume))
      atTop (𝓝 (ENNReal.ofReal (2 * A / (1 - ρ)) * eLpNorm F (ENNReal.ofReal p) volume)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htend_rem
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hN_bound)

private lemma dyadic_diff_gaussDiff_piece_subadd {d K : ℕ} (n : ℤ) {p₀ p₁ : ℝ}
    (hp₀ : 1 < p₀) (hp₁ : 1 < p₁) {g₁ g₂ : (Fin d → ℝ) → ℂ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hL₁ : MemLp g₁ (ENNReal.ofReal p₀) volume) (hL₂ : MemLp g₂ (ENNReal.ofReal p₁) volume) :
    (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k : Fin K,
      ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) (g₁ + g₂)) x -
       anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) (g₁ + g₂)) x‖ ^ 2))) ≤ᵐ[volume]
    (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k : Fin K,
      ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g₁) x -
       anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g₁) x‖ ^ 2))) +
    (fun x ↦ ENNReal.ofReal (Real.sqrt (∑ k : Fin K,
      ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g₂) x -
       anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g₂) x‖ ^ 2))) := by
  have hp₀_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₀ := (ENNReal.one_lt_ofReal.mpr hp₀).le
  have hp₁_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₁ := (ENNReal.one_lt_ofReal.mpr hp₁).le
  have hae_k : ∀ k : Fin K, ∀ᵐ x : Fin d → ℝ,
      (contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) (g₁ + g₂)) x -
        anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) (g₁ + g₂)) x) =
      (contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g₁) x -
        anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g₁) x) +
      (contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g₂) x -
        anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g₂) x) := fun k ↦ by
    set j : ℤ := (k.1 : ℤ) + n
    have hgd_add : ∀ᵐ u : Fin d → ℝ,
        gaussDiff d j (g₁ + g₂) u = gaussDiff d j g₁ u + gaussDiff d j g₂ u := by
      have h1 := anisoGaussAvgZ_add_ae_of_memLp d (j - 1) hp₀_ge1 ENNReal.ofReal_ne_top hp₁_ge1
        ENNReal.ofReal_ne_top hg₁ hg₂ hL₁ hL₂
      have h2 := anisoGaussAvgZ_add_ae_of_memLp d j hp₀_ge1 ENNReal.ofReal_ne_top hp₁_ge1
        ENNReal.ofReal_ne_top hg₁ hg₂ hL₁ hL₂
      filter_upwards [h1, h2] with u hu1 hu2
      simp only [gaussDiff_apply, Pi.add_apply] at hu1 hu2 ⊢; rw [hu1, hu2]; ring
    have hgd₁_Lp : MemLp (gaussDiff d j g₁) (ENNReal.ofReal p₀) volume :=
      memLp_iff.mpr (lt_of_le_of_lt
        (eLpNorm_gaussDiff_le j hp₀_ge1 ENNReal.ofReal_ne_top hg₁)
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hL₁.eLpNorm_lt_top))
    have hgd₂_Lp : MemLp (gaussDiff d j g₂) (ENNReal.ofReal p₁) volume :=
      memLp_iff.mpr (lt_of_le_of_lt
        (eLpNorm_gaussDiff_le j hp₁_ge1 ENNReal.ofReal_ne_top hg₂)
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hL₂.eLpNorm_lt_top))
    have hcpa_congr : ∀ᵐ x : Fin d → ℝ,
        contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d j (g₁ + g₂)) x =
        contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d j g₁ + gaussDiff d j g₂) x := by
      have hsh : ∀ᵐ x : Fin d → ℝ, ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 1)),
          gaussDiff d j (g₁ + g₂) (fun i ↦ x i + ((2 : ℝ) ^ k.1 * s) ^ (i.1 + 1)) =
          (gaussDiff d j g₁ + gaussDiff d j g₂)
            (fun i ↦ x i + ((2 : ℝ) ^ k.1 * s) ^ (i.1 + 1)) := by
        let S : Set ((Fin d → ℝ) × ℝ) := {p |
          gaussDiff d j (g₁ + g₂) (fun i ↦ p.1 i + ((2 : ℝ) ^ k.1 * p.2) ^ (i.1 + 1)) ≠
          (gaussDiff d j g₁ + gaussDiff d j g₂)
            (fun i ↦ p.1 i + ((2 : ℝ) ^ k.1 * p.2) ^ (i.1 + 1))}
        have hm_map : Measurable fun p : (Fin d → ℝ) × ℝ ↦
            fun i : Fin d ↦ p.1 i + ((2 : ℝ) ^ k.1 * p.2) ^ (i.1 + 1) :=
          measurable_pi_iff.mpr fun i ↦
            ((measurable_pi_apply i).comp measurable_fst).add
              ((measurable_const.mul measurable_snd).pow_const (i.1 + 1))
        have hSm : MeasurableSet S :=
          (measurableSet_eq_fun ((measurable_gaussDiff j (hg₁.add hg₂)).comp hm_map)
            (((measurable_gaussDiff j hg₁).add (measurable_gaussDiff j hg₂)).comp hm_map)).compl
        have hzero : ∫⁻ x : Fin d → ℝ, ∫⁻ s : ℝ in Ioc 0 1,
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, s) = 0 := by
          have hunc : AEMeasurable
              (Function.uncurry fun x s ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, s))
              (volume.prod (volume.restrict (Ioc 0 1))) :=
            (measurable_const.indicator hSm).aemeasurable
          rw [lintegral_lintegral_swap hunc]
          refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_left'
            (measurable_const.indicator hSm))).mpr (ae_of_all _ fun s ↦ ?_)
          let S₀ : Set (Fin d → ℝ) := {u |
            gaussDiff d j (g₁ + g₂) u ≠ (gaussDiff d j g₁ + gaussDiff d j g₂) u}
          have hS₀m : MeasurableSet S₀ :=
            (measurableSet_eq_fun (measurable_gaussDiff j (hg₁.add hg₂))
              ((measurable_gaussDiff j hg₁).add (measurable_gaussDiff j hg₂))).compl
          have htr := lintegral_add_right_eq_self (μ := volume)
            (fun u : Fin d → ℝ ↦ S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) u)
            (fun i : Fin d ↦ ((2 : ℝ) ^ k.1 * s) ^ (i.1 + 1))
          calc ∫⁻ x : Fin d → ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, s)
              = ∫⁻ x : Fin d → ℝ, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞))
                  (x + fun i : Fin d ↦ ((2 : ℝ) ^ k.1 * s) ^ (i.1 + 1)) := by
                refine lintegral_congr fun x ↦ ?_; rfl
            _ = ∫⁻ u : Fin d → ℝ, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := htr
            _ = 0 := by
                rw [lintegral_eq_zero_iff (measurable_const.indicator hS₀m)]
                filter_upwards [hgd_add] with u hu
                have hnot : u ∉ S₀ := not_not.mpr hu
                simp [Set.indicator_of_notMem hnot]
        have hz_ae := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
          (measurable_const.indicator hSm))).mp hzero
        filter_upwards [hz_ae] with x hx
        have hin := (lintegral_eq_zero_iff ((measurable_const.indicator hSm).comp
          (measurable_const.prodMk measurable_id))).mp hx
        filter_upwards [hin] with s hs
        by_contra hne
        have hmem : (x, s) ∈ S := hne
        simp [Set.indicator_of_mem hmem] at hs
      filter_upwards [hsh] with x hx
      simp only [contPolyAvg_apply, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_congr_ae hx
    have hga_congr : ∀ᵐ x : Fin d → ℝ,
        anisoGaussAvg d k.1 (gaussDiff d j (g₁ + g₂)) x =
        anisoGaussAvg d k.1 (gaussDiff d j g₁ + gaussDiff d j g₂) x := by
      refine ae_of_all _ fun x ↦ ?_
      simp only [anisoGaussAvg_eq_anisoGaussAvgZ]
      change ∫ y : Fin d → ℝ,
          (anisoGaussKernelZ d (k.1 : ℤ) y : ℂ) * gaussDiff d j (g₁ + g₂) (x + y) =
        ∫ y : Fin d → ℝ,
          (anisoGaussKernelZ d (k.1 : ℤ) y : ℂ) * (gaussDiff d j g₁ + gaussDiff d j g₂) (x + y)
      refine integral_congr_ae ?_
      have hsh := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae hgd_add
      filter_upwards [hsh] with y hy; simp only [Pi.add_apply] at hy ⊢; rw [hy]
    have hcpa_add := contPolyAvg_add_ae d ((2 : ℝ) ^ k.1) hp₀_ge1 ENNReal.ofReal_ne_top hp₁_ge1
      ENNReal.ofReal_ne_top (measurable_gaussDiff j hg₁) (measurable_gaussDiff j hg₂)
      hgd₁_Lp hgd₂_Lp
    have hga_add := anisoGaussAvgZ_add_ae_of_memLp d (k.1 : ℤ) hp₀_ge1 ENNReal.ofReal_ne_top
      hp₁_ge1 ENNReal.ofReal_ne_top (measurable_gaussDiff j hg₁) (measurable_gaussDiff j hg₂)
      hgd₁_Lp hgd₂_Lp
    filter_upwards [hcpa_congr, hga_congr, hcpa_add, hga_add] with x h1 h2 h3 h4
    rw [h1, h2, h3, anisoGaussAvg_eq_anisoGaussAvgZ, h4]
    simp only [Pi.add_apply, anisoGaussAvg_eq_anisoGaussAvgZ]; ring
  filter_upwards [ae_all_iff.mpr hae_k] with x hx
  rw [Pi.add_apply, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq_sum : ∑ k : Fin K,
      ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) (g₁ + g₂)) x -
        anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) (g₁ + g₂)) x‖ ^ 2 =
      ∑ k : Fin K,
      ‖(contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g₁) x -
        anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g₁) x) +
       (contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g₂) x -
        anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g₂) x)‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
  rw [heq_sum]
  exact sqrt_sum_add_sq_le _ _

private lemma dyadic_diff_gaussDiff_piece_lp_bound {d K : ℕ} (n : ℤ) {q : ℝ} (hq1 : 1 < q)
    {Cmax Cg Clp : ℝ≥0}
    (hcp_vec : ∀ (h : Fin K → (Fin d → ℝ) → ℂ), (∀ k, Measurable (h k)) →
      (∀ k, MemLp (h k) (ENNReal.ofReal q) volume) →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖convAvg (contPolyMeasure d k.1) (h k) x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
          eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2)) (ENNReal.ofReal q) volume)
    (hag_vec : ∀ (h : Fin K → (Fin d → ℝ) → ℂ), (∀ k, Measurable (h k)) →
      (∀ k, MemLp (h k) (ENNReal.ofReal q) volume) →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖convAvg (anisoGaussMeasure d k.1) (h k) x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Real.sqrt (Cg : ℝ)) *
          eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2)) (ENNReal.ofReal q) volume)
    (hClp : ∀ (S : Finset ℤ) (g : (Fin d → ℝ) → ℂ), Measurable g →
      MemLp g (ENNReal.ofReal q) volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ j ∈ S, ‖gaussDiff d j g x‖ ^ 2)) (ENNReal.ofReal q) volume ≤
        (Clp : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume)
    {g : (Fin d → ℝ) → ℂ} (hg : Measurable g) (hgLp : MemLp g (ENNReal.ofReal q) volume) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
        ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
         anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x‖ ^ 2))
      (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((Real.sqrt (Cmax : ℝ) + Real.sqrt (Cg : ℝ)) * (Clp : ℝ) + 1) *
        eLpNorm g (ENNReal.ofReal q) volume := by
  let h : Fin K → (Fin d → ℝ) → ℂ := fun k ↦ gaussDiff d ((k.1 : ℤ) + n) g
  have hh_m : ∀ k, Measurable (h k) := fun k ↦ measurable_gaussDiff _ hg
  have hh_Lp : ∀ k, MemLp (h k) (ENNReal.ofReal q) volume := fun k ↦
    memLp_iff.mpr (lt_of_le_of_lt
      (eLpNorm_gaussDiff_le _ (ENNReal.one_lt_ofReal.mpr hq1).le ENNReal.ofReal_ne_top hg)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hgLp.eLpNorm_lt_top))
  have hcp := hcp_vec h hh_m hh_Lp
  have hag := hag_vec h hh_m hh_Lp
  have hcp_eq : ∀ (k : Fin K) (x : Fin d → ℝ),
      convAvg (contPolyMeasure d k.1) (h k) x = contPolyAvg d ((2 : ℝ) ^ k.1) (h k) x :=
    fun k x ↦ convAvg_contPolyMeasure (hh_m k) x
  have hag_eq : ∀ (k : Fin K) (x : Fin d → ℝ),
      convAvg (anisoGaussMeasure d k.1) (h k) x = anisoGaussAvg d k.1 (h k) x :=
    fun k x ↦ convAvg_anisoGaussMeasure x
  simp_rw [hcp_eq] at hcp
  simp_rw [hag_eq] at hag
  have htri : eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
        ‖contPolyAvg d ((2 : ℝ) ^ k.1) (h k) x - anisoGaussAvg d k.1 (h k) x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
        ‖contPolyAvg d ((2 : ℝ) ^ k.1) (h k) x‖ ^ 2)) (ENNReal.ofReal q) volume +
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
        ‖anisoGaussAvg d k.1 (h k) x‖ ^ 2)) (ENNReal.ofReal q) volume := by
    have hsub : ∀ x : Fin d → ℝ,
        Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (h k) x - anisoGaussAvg d k.1 (h k) x‖ ^ 2) =
        Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (h k) x + (-(anisoGaussAvg d k.1 (h k) x))‖ ^ 2) :=
      fun x ↦ by simp_rw [sub_eq_add_neg]
    have hneg : ∀ x : Fin d → ℝ,
        Real.sqrt (∑ k : Fin K, ‖-(anisoGaussAvg d k.1 (h k) x)‖ ^ 2) =
        Real.sqrt (∑ k : Fin K, ‖anisoGaussAvg d k.1 (h k) x‖ ^ 2) :=
      fun x ↦ by simp_rw [norm_neg]
    simp_rw [hsub]
    have hb := eLpNorm_sq_add_le (μ := volume) (ENNReal.one_lt_ofReal.mpr hq1).le
      (fun k ↦ measurable_contPolyAvg d ((2 : ℝ) ^ k.1) (hh_m k))
      (fun k ↦ (measurable_anisoGaussAvg d k.1 (hh_m k)).neg)
    simpa only [Pi.neg_apply, hneg] using hb
  let S : Finset ℤ := Finset.univ.image (fun k : Fin K ↦ (k.1 : ℤ) + n)
  have hS_eq : ∀ x : Fin d → ℝ,
      ∑ k : Fin K, ‖h k x‖ ^ 2 = ∑ j ∈ S, ‖gaussDiff d j g x‖ ^ 2 := fun x ↦ by
    have hinj : Set.InjOn (fun k : Fin K ↦ (k.1 : ℤ) + n) (Finset.univ : Finset (Fin K)) := by
      intro a _ b _ hab
      dsimp only at hab
      have h1 : (a.1 : ℤ) = (b.1 : ℤ) := by omega
      exact Fin.ext (Int.ofNat.inj h1)
    exact (Finset.sum_image (f := fun j ↦ ‖gaussDiff d j g x‖ ^ 2) hinj).symm
  have hlp := hClp S g hg hgLp
  simp_rw [← hS_eq] at hlp
  calc eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (h k) x - anisoGaussAvg d k.1 (h k) x‖ ^ 2))
          (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
          eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2)) (ENNReal.ofReal q) volume +
        ENNReal.ofReal (Real.sqrt (Cg : ℝ)) *
          eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2)) (ENNReal.ofReal q) volume :=
        htri.trans (add_le_add hcp hag)
    _ = ENNReal.ofReal (Real.sqrt (Cmax : ℝ) + Real.sqrt (Cg : ℝ)) *
          eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2)) (ENNReal.ofReal q) volume := by
        rw [← add_mul, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.sqrt (Cmax : ℝ) + Real.sqrt (Cg : ℝ)) *
          ((Clp : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume) :=
        mul_le_mul_right hlp _
    _ = ENNReal.ofReal ((Real.sqrt (Cmax : ℝ) + Real.sqrt (Cg : ℝ)) * (Clp : ℝ)) *
          eLpNorm g (ENNReal.ofReal q) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _ ≤ ENNReal.ofReal ((Real.sqrt (Cmax : ℝ) + Real.sqrt (Cg : ℝ)) * (Clp : ℝ) + 1) *
          eLpNorm g (ENNReal.ofReal q) volume :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

private lemma rpow_sqrt_mul_pow {C₂ r θ : ℝ} (hC₂ : 0 < C₂) (hr : 0 < r) (k : ℕ) :
    (Real.sqrt (C₂ * r ^ k)) ^ θ = (Real.sqrt C₂) ^ θ * ((Real.sqrt r) ^ θ) ^ k := by
  rw [Real.sqrt_mul hC₂.le, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast r k, ← Real.rpow_mul hr.le,
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_natCast (r ^ (1 / 2 * θ)) k,
    ← Real.rpow_mul hr.le]
  congr 1; ring

private lemma exists_dyadic_diff_sq_of_max_lt_two {d : ℕ} (hd : 1 ≤ d)
    {p₀ p : ℝ} (hp₀1 : 1 < p₀) (hlt : p₀ < p) (hp2 : p < 2) {Cmax : ℝ≥0}
    (hmax : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (contPolyMaximal d w) (ENNReal.ofReal (p₀ / (2 - p₀))) volume ≤
        (Cmax : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal (p₀ / (2 - p₀))) volume) :
    ∃ C : ℝ≥0, ∀ (K : ℕ) (F : (Fin d → ℝ) → ℂ), Measurable F →
      MemLp F (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm F (ENNReal.ofReal p) volume := by
  have hs1 : 1 < p₀ / (2 - p₀) := by rw [one_lt_div (by linarith)]; linarith
  obtain ⟨Cg, hCg⟩ := exists_anisoGaussMaximal_le (d := d)
    (ENNReal.one_lt_ofReal.mpr hs1) ENNReal.ofReal_ne_top
  obtain ⟨Clp, hClp⟩ := exists_gaussDiff_sq_le (d := d)
    (ENNReal.one_lt_ofReal.mpr hp₀1) ENNReal.ofReal_ne_top
  obtain ⟨C₂, hC₂_pos, htwo⟩ := exists_dyadic_diff_gaussDiff_sq_two_le hd
  set M₀ : ℝ := (Real.sqrt (Cmax : ℝ) + Real.sqrt (Cg : ℝ)) * (Clp : ℝ) + 1
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  set θ : ℝ := 2 * (p - p₀) / (p * (2 - p₀))
  have hθ_pos : 0 < θ :=
    div_pos (mul_pos two_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  set r : ℝ := (2 : ℝ) ^ (-(1 / (d : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  set ρ : ℝ := (Real.sqrt r) ^ θ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (Real.sqrt_nonneg _)
    (by rw [Real.sqrt_lt' one_pos]; simpa using hr_lt1) hθ_pos
  set K_interp : ℝ := (p * (2 : ℝ) ^ p₀ / (p - p₀) + p * (2 : ℝ) ^ (2 : ℝ) / (2 - p)) ^ (1 / p)
  set A : ℝ := K_interp * M₀ ^ (p₀ * (2 - p) / (p * (2 - p₀))) * (Real.sqrt C₂) ^ θ
  have hA_pos : 0 < A := by
    have hK : 0 < K_interp := by
      dsimp only [K_interp]
      have h1 : 0 < p - p₀ := by linarith
      have h2 : 0 < 2 - p := by linarith
      have h3 : 0 < p := by linarith
      positivity
    have hC2r : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr hC₂_pos
    positivity
  have hpiece : ∀ (K : ℕ) (n : ℤ) (F : (Fin d → ℝ) → ℂ), Measurable F →
      MemLp F (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) F) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2))
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (A * ρ ^ n.natAbs) * eLpNorm F (ENNReal.ofReal p) volume := by
    intro K n F hF hFLp
    let T : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞ := fun g x ↦
      ENNReal.ofReal (Real.sqrt (∑ k : Fin K,
        ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
         anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x‖ ^ 2))
    have hT_meas : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → Measurable (T g) := fun g hg ↦
      (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        ((measurable_contPolyAvg d _ (measurable_gaussDiff _ hg)).sub
          (measurable_anisoGaussAvg d k.1
            (measurable_gaussDiff _ hg))).norm.pow_const 2)).ennreal_ofReal
    have hT_eLp_eq : ∀ {q : ℝ} (hq : 0 < q) {g : (Fin d → ℝ) → ℂ} (hg : Measurable g),
        eLpNorm (T g) (ENNReal.ofReal q) volume =
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x‖ ^ 2))
          (ENNReal.ofReal q) volume := fun {q} hq {g} hg ↦ by
      have hm : Measurable fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x‖ ^ 2) :=
        Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
          ((measurable_contPolyAvg d _ (measurable_gaussDiff _ hg)).sub
            (measurable_anisoGaussAvg d k.1 (measurable_gaussDiff _ hg))).norm.pow_const 2)
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
          (hT_meas g hg).aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
          hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hstrong₀ : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → MemLp g (ENNReal.ofReal p₀) volume →
        eLpNorm (T g) (ENNReal.ofReal p₀) volume ≤
          ENNReal.ofReal M₀ * eLpNorm g (ENNReal.ofReal p₀) volume := fun g hg hgLp ↦ by
      rw [hT_eLp_eq (by linarith) hg]
      have hprob_cp := isProbabilityMeasure_contPolyMeasure d
      have hprob_ag := isProbabilityMeasure_anisoGaussMeasure d
      exact dyadic_diff_gaussDiff_piece_lp_bound n hp₀1
        (fun h hhm hhL ↦ @eLpNorm_sq_convAvg_le_of_convMax_lt_two d
          (contPolyMeasure d) hprob_cp p₀ hp₀1 (hlt.trans hp2) Cmax (fun w hw ↦ by
            rw [show convMax (contPolyMeasure d) w = contPolyMaximal d w from
              funext fun x ↦ convMax_contPolyMeasure hw x]; exact hmax w hw) K h hhm hhL)
        (fun h hhm hhL ↦ @eLpNorm_sq_convAvg_le_of_convMax_lt_two d
          (anisoGaussMeasure d) hprob_ag p₀ hp₀1 (hlt.trans hp2) Cg (fun w hw ↦ by
            rw [show convMax (anisoGaussMeasure d) w = anisoGaussMaximal d w from
              funext fun x ↦ convMax_anisoGaussMeasure hw x]; exact hCg w hw) K h hhm hhL)
        hClp hg hgLp
    have hstrong₁ : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → MemLp g (ENNReal.ofReal 2) volume →
        eLpNorm (T g) (ENNReal.ofReal 2) volume ≤
          ENNReal.ofReal (Real.sqrt (C₂ * r ^ n.natAbs)) * eLpNorm g (ENNReal.ofReal 2) volume :=
      fun g hg hgLp ↦ by
        rw [hT_eLp_eq two_pos hg]
        rw [show ENNReal.ofReal 2 = 2 by norm_num] at hgLp ⊢
        simpa only [r] using htwo K n g hg hgLp
    have hM₁_pos : 0 < Real.sqrt (C₂ * r ^ n.natAbs) := Real.sqrt_pos.mpr (by positivity)
    have hint := eLpNorm_le_interp_strong_type (by linarith : 0 < p₀) hlt hp2 hM₀_pos hM₁_pos
      T hT_meas (fun _ _ hg₁ hg₂ hL₁ hL₂ ↦ dyadic_diff_gaussDiff_piece_subadd n hp₀1
        (by norm_num) hg₁ hg₂ hL₁ hL₂) hstrong₀ hstrong₁ hF
    rw [hT_eLp_eq (by linarith) hF] at hint
    refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _)
    have hsplit := rpow_sqrt_mul_pow hC₂_pos hr_pos n.natAbs (θ := θ)
    dsimp only [A, K_interp, ρ]
    rw [show 2 * (p - p₀) / (p * (2 - p₀)) = θ from rfl, hsplit]; ring
  let C : ℝ≥0 := ⟨2 * A / (1 - ρ), div_nonneg (mul_nonneg zero_le_two hA_pos.le) (by linarith)⟩
  refine ⟨C, fun K F hF hFLp ↦ ?_⟩
  have hCeq : ENNReal.ofReal (2 * A / (1 - ρ)) = (C : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [← hCeq]
  exact eLpNorm_dyadic_diff_sq_of_piece_decay hd (hp₀1.trans hlt) hA_pos hρ0 hρ1 hpiece K F hF hFLp

private lemma exists_dyadic_diff_sq_of_max_gt_two {d : ℕ} (hd : 1 ≤ d)
    {p p₁ : ℝ} (hp2 : 2 < p) (hlt : p < p₁) {Cmax : ℝ≥0}
    (hmax : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (contPolyMaximal d w) (ENNReal.ofReal (p₁ / (p₁ - 2))) volume ≤
        (Cmax : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal (p₁ / (p₁ - 2))) volume) :
    ∃ C : ℝ≥0, ∀ (K : ℕ) (F : (Fin d → ℝ) → ℂ), Measurable F →
      MemLp F (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm F (ENNReal.ofReal p) volume := by
  have hp₁2 : 2 < p₁ := hp2.trans hlt
  have hs1 : 1 < p₁ / (p₁ - 2) := by rw [one_lt_div (by linarith)]; linarith
  obtain ⟨Cg, hCg⟩ := exists_anisoGaussMaximal_le (d := d)
    (ENNReal.one_lt_ofReal.mpr hs1) ENNReal.ofReal_ne_top
  obtain ⟨Clp, hClp⟩ := exists_gaussDiff_sq_le (d := d)
    (ENNReal.one_lt_ofReal.mpr (by linarith : 1 < p₁)) ENNReal.ofReal_ne_top
  obtain ⟨C₂, hC₂_pos, htwo⟩ := exists_dyadic_diff_gaussDiff_sq_two_le hd
  set M₁ : ℝ := (Real.sqrt (Cmax : ℝ) + Real.sqrt (Cg : ℝ)) * (Clp : ℝ) + 1
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  set θ : ℝ := 2 * (p₁ - p) / (p * (p₁ - 2))
  have hθ_pos : 0 < θ :=
    div_pos (mul_pos two_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  set r : ℝ := (2 : ℝ) ^ (-(1 / (d : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
  set ρ : ℝ := (Real.sqrt r) ^ θ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (Real.sqrt_nonneg _)
    (by rw [Real.sqrt_lt' one_pos]; simpa using hr_lt1) hθ_pos
  set K_interp : ℝ := (p * (2 : ℝ) ^ (2 : ℝ) / (p - 2) + p * (2 : ℝ) ^ p₁ / (p₁ - p)) ^ (1 / p)
  set A : ℝ := K_interp * (Real.sqrt C₂) ^ θ * M₁ ^ (p₁ * (p - 2) / (p * (p₁ - 2)))
  have hA_pos : 0 < A := by
    have hK : 0 < K_interp := by
      dsimp only [K_interp]
      have h1 : 0 < p - 2 := by linarith
      have h2 : 0 < p₁ - p := by linarith
      have h3 : 0 < p := by linarith
      positivity
    have hC2r : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr hC₂_pos
    positivity
  have hpiece : ∀ (K : ℕ) (n : ℤ) (F : (Fin d → ℝ) → ℂ), Measurable F →
      MemLp F (ENNReal.ofReal p) volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) F) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) F) x‖ ^ 2))
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (A * ρ ^ n.natAbs) * eLpNorm F (ENNReal.ofReal p) volume := by
    intro K n F hF hFLp
    let T : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞ := fun g x ↦
      ENNReal.ofReal (Real.sqrt (∑ k : Fin K,
        ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
         anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x‖ ^ 2))
    have hT_meas : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → Measurable (T g) := fun g hg ↦
      (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        ((measurable_contPolyAvg d _ (measurable_gaussDiff _ hg)).sub
          (measurable_anisoGaussAvg d k.1
            (measurable_gaussDiff _ hg))).norm.pow_const 2)).ennreal_ofReal
    have hT_eLp_eq : ∀ {q : ℝ} (hq : 0 < q) {g : (Fin d → ℝ) → ℂ} (hg : Measurable g),
        eLpNorm (T g) (ENNReal.ofReal q) volume =
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x‖ ^ 2))
          (ENNReal.ofReal q) volume := fun {q} hq {g} hg ↦ by
      have hm : Measurable fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) (gaussDiff d ((k.1 : ℤ) + n) g) x -
           anisoGaussAvg d k.1 (gaussDiff d ((k.1 : ℤ) + n) g) x‖ ^ 2) :=
        Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
          ((measurable_contPolyAvg d _ (measurable_gaussDiff _ hg)).sub
            (measurable_anisoGaussAvg d k.1 (measurable_gaussDiff _ hg))).norm.pow_const 2)
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
          (hT_meas g hg).aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
          hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hstrong₀ : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → MemLp g (ENNReal.ofReal 2) volume →
        eLpNorm (T g) (ENNReal.ofReal 2) volume ≤
          ENNReal.ofReal (Real.sqrt (C₂ * r ^ n.natAbs)) * eLpNorm g (ENNReal.ofReal 2) volume :=
      fun g hg hgLp ↦ by
        rw [hT_eLp_eq two_pos hg]
        rw [show ENNReal.ofReal 2 = 2 by norm_num] at hgLp ⊢
        simpa only [r] using htwo K n g hg hgLp
    have hstrong₁ : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → MemLp g (ENNReal.ofReal p₁) volume →
        eLpNorm (T g) (ENNReal.ofReal p₁) volume ≤
          ENNReal.ofReal M₁ * eLpNorm g (ENNReal.ofReal p₁) volume := fun g hg hgLp ↦ by
      rw [hT_eLp_eq (by linarith) hg]
      have hprob_cp := isProbabilityMeasure_contPolyMeasure d
      have hprob_ag := isProbabilityMeasure_anisoGaussMeasure d
      exact dyadic_diff_gaussDiff_piece_lp_bound n (by linarith)
        (fun h hhm hhL ↦ @eLpNorm_sq_convAvg_le_of_convMax_gt_two d
          (contPolyMeasure d) hprob_cp p₁ hp₁2 Cmax (fun w hw ↦ by
            rw [show convMax (contPolyMeasure d) w = contPolyMaximal d w from
              funext fun x ↦ convMax_contPolyMeasure hw x]; exact hmax w hw) K h hhm hhL)
        (fun h hhm hhL ↦ @eLpNorm_sq_convAvg_le_of_convMax_gt_two d
          (anisoGaussMeasure d) hprob_ag p₁ hp₁2 Cg (fun w hw ↦ by
            rw [show convMax (anisoGaussMeasure d) w = anisoGaussMaximal d w from
              funext fun x ↦ convMax_anisoGaussMeasure hw x]; exact hCg w hw) K h hhm hhL)
        hClp hg hgLp
    have hM₀_pos : 0 < Real.sqrt (C₂ * r ^ n.natAbs) := Real.sqrt_pos.mpr (by positivity)
    have hint := eLpNorm_le_interp_strong_type two_pos hp2 hlt hM₀_pos hM₁_pos
      T hT_meas (fun _ _ hg₁ hg₂ hL₁ hL₂ ↦ dyadic_diff_gaussDiff_piece_subadd n
        (by norm_num) (by linarith) hg₁ hg₂ hL₁ hL₂) hstrong₀ hstrong₁ hF
    rw [hT_eLp_eq (by linarith) hF] at hint
    refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _)
    have hsplit := rpow_sqrt_mul_pow hC₂_pos hr_pos n.natAbs (θ := θ)
    dsimp only [A, K_interp, ρ]
    rw [show 2 * (p₁ - p) / (p * (p₁ - 2)) = θ from rfl, hsplit]; ring
  let C : ℝ≥0 := ⟨2 * A / (1 - ρ), div_nonneg (mul_nonneg zero_le_two hA_pos.le) (by linarith)⟩
  refine ⟨C, fun K F hF hFLp ↦ ?_⟩
  have hCeq : ENNReal.ofReal (2 * A / (1 - ρ)) = (C : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [← hCeq]
  exact eLpNorm_dyadic_diff_sq_of_piece_decay hd (by linarith) hA_pos hρ0 hρ1 hpiece K F hF hFLp

/-! ### 3. Stein–Wainger Bootstrap and Full $L^p$ Maximal & Square-Function Theorems -/

/-- **Theorem 1 (Dyadic Maximal Theorem for Continuous Polynomial Curves)**:
for $1 \le d$ and every $1 < p < \infty$, the dyadic maximal operator `contPolyMaximal d` is
bounded on $L^p(\mathbb{R}^d)$. -/
theorem exists_contPolyMaximal_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (contPolyMaximal d w) p volume ≤ (C : ℝ≥0∞) * eLpNorm w p volume := by
  let seq : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - 1)
  have hseq_gt1 : ∀ m : ℕ, 1 < seq m := fun m ↦ by
    dsimp only [seq]
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    rw [one_lt_div (by linarith)]; linarith
  have hseq_lt2 : ∀ m : ℕ, 0 < m → seq m < 2 := fun m hm ↦ by
    dsimp only [seq]
    have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have : 4 ≤ 2 ^ (m + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hboot : ∀ m : ℕ, ∀ q : ℝ, seq m < q →
      ∃ C : ℝ≥0, ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
        eLpNorm (contPolyMaximal d w) (ENNReal.ofReal q) volume ≤
          (C : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal q) volume := by
    intro m
    induction m with
    | zero =>
      intro q hq
      have hseq0 : seq 0 = 2 := by norm_num [seq]
      rw [hseq0] at hq
      exact exists_contPolyMaximal_ge_two hd hq.le
    | succ m ih =>
      intro q hq
      by_cases hq2 : 2 ≤ q
      · exact exists_contPolyMaximal_ge_two hd hq2
      · have hq2lt : q < 2 := not_le.mp hq2
        set p₀ : ℝ := (seq (m + 1) + q) / 2
        have hp₀1 : 1 < p₀ := by dsimp only [p₀]; linarith [hseq_gt1 (m + 1)]
        have hp₀_lt_q : p₀ < q := by dsimp only [p₀]; linarith
        have hp₀_gt_seq : seq (m + 1) < p₀ := by dsimp only [p₀]; linarith
        have hs_gt : seq m < p₀ / (2 - p₀) := by
          have hseq_id : seq (m + 1) / (2 - seq (m + 1)) = seq m := by
            dsimp only [seq]
            have hpow : (2 : ℝ) ^ (m + 1 + 1) = 2 * (2 : ℝ) ^ (m + 1) := by ring
            have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
              have : 2 ≤ 2 ^ (m + 1) := by
                calc 2 = 2 ^ 1 := (pow_one 2).symm
                  _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast this
            have hd1 : 2 * (2 : ℝ) ^ (m + 1) - 1 ≠ 0 := by linarith
            rw [hpow]
            have hsub : 2 - 2 * (2 : ℝ) ^ (m + 1) / (2 * (2 : ℝ) ^ (m + 1) - 1) =
                (2 * (2 : ℝ) ^ (m + 1) - 2) / (2 * (2 : ℝ) ^ (m + 1) - 1) := by
              field_simp [hd1]; ring
            rw [hsub, div_div_div_cancel_right₀ hd1]
            have hfac : 2 * (2 : ℝ) ^ (m + 1) - 2 = 2 * ((2 : ℝ) ^ (m + 1) - 1) := by ring
            rw [hfac, mul_div_mul_left _ _ two_ne_zero]
          rw [← hseq_id]
          have h1 : 0 < 2 - seq (m + 1) := by linarith [hseq_lt2 (m + 1) (Nat.succ_pos m)]
          have h2 : 0 < 2 - p₀ := by linarith
          rw [div_lt_div_iff₀ h1 h2]
          nlinarith
        obtain ⟨Cmax, hmax⟩ := ih (p₀ / (2 - p₀)) hs_gt
        obtain ⟨Cdiff, hdiff⟩ := exists_dyadic_diff_sq_of_max_lt_two hd hp₀1 hp₀_lt_q hq2lt hmax
        obtain ⟨Cg, hgauss⟩ := exists_anisoGaussMaximal_le (d := d)
          (ENNReal.one_lt_ofReal.mpr (hp₀1.trans hp₀_lt_q)) ENNReal.ofReal_ne_top
        exact ⟨Cdiff + Cg + 1, fun w hw ↦
          eLpNorm_contPolyMaximal_le_of_diff_sq
            (ENNReal.one_lt_ofReal.mpr (hp₀1.trans hp₀_lt_q)) ENNReal.ofReal_ne_top
            hdiff hgauss hw⟩
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (p.toReal - 1) + 1)
  have hseq_lt : seq m < p.toReal := by
    dsimp only [seq]
    have h2m_gt : (m + 1 : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.lt_two_pow_self (n := m + 1)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) - 1 := by linarith
    have hgt : 1 / (p.toReal - 1) < (2 : ℝ) ^ (m + 1) - 1 := by linarith
    rw [div_lt_iff₀ (by linarith : 0 < p.toReal - 1)] at hgt
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  obtain ⟨C, hC⟩ := hboot m p.toReal hseq_lt
  rw [hp_eq]; exact ⟨C, hC⟩

/-- **Full $L^p$ Dyadic Difference Square-Function Bound**:
for $1 \le d$ and every $1 < p < \infty$, the dyadic difference square function
`fun x ↦ √(∑ k : Fin K, ‖contPolyAvg d (2^k) F x - anisoGaussAvg d k F x‖^2)` is bounded on
$L^p(\mathbb{R}^d)$ uniformly in $K$. -/
theorem exists_contPolyAvg_sub_anisoGaussAvg_sq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (K : ℕ) (F : (Fin d → ℝ) → ℂ), Measurable F → MemLp F p volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm F p volume := by
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  rw [hp_eq]
  rcases lt_trichotomy p.toReal 2 with hlt | heq | hgt
  · set p₀ : ℝ := (1 + p.toReal) / 2
    have hp₀1 : 1 < p₀ := by dsimp only [p₀]; linarith
    have hp₀_lt : p₀ < p.toReal := by dsimp only [p₀]; linarith
    have hs1 : 1 < p₀ / (2 - p₀) := by rw [one_lt_div (by linarith)]; linarith
    obtain ⟨Cmax, hmax⟩ := exists_contPolyMaximal_le hd
      (ENNReal.one_lt_ofReal.mpr hs1) ENNReal.ofReal_ne_top
    exact exists_dyadic_diff_sq_of_max_lt_two hd hp₀1 hp₀_lt hlt hmax
  · rw [heq, show ENNReal.ofReal 2 = 2 by norm_num]
    exact exists_dyadic_diff_sq_two_le hd
  · set p₁ : ℝ := p.toReal + 1
    have hlt₁ : p.toReal < p₁ := by dsimp only [p₁]; linarith
    have hs1 : 1 < p₁ / (p₁ - 2) := by rw [one_lt_div (by linarith)]; linarith
    obtain ⟨Cmax, hmax⟩ := exists_contPolyMaximal_le hd
      (ENNReal.one_lt_ofReal.mpr hs1) ENNReal.ofReal_ne_top
    exact exists_dyadic_diff_sq_of_max_gt_two hd hgt hlt₁ hmax

end

end MeasureTheory.ContPolyCurve
