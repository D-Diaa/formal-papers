module

public import PaperLib.Dynamics.NilfactorGowers.ContPolyMaximal

import PaperLib.Dynamics.NilfactorGowers.AnisoGaussVariation
import PaperLib.Dynamics.NilfactorGowers.LatticeTransference
import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dyadic Square-Function, Oscillation, Jump, and $r$-Variation Theorems for Polynomial Curves

This module assembles the main variational and oscillatory theorems for the dyadic continuous
polynomial-curve averaging operators `contPolyAvg d (2 ^ k)` on $\mathbb{R}^d$ ($1 \le d$), for
every $1 < p < \infty$:

1. Full $\ell^2$ difference square-function and $2$-variation bounds for
   `contPolyAvg d (2 ^ k) - anisoGaussAvg d k`
   (`exists_contPolyAvg_sub_anisoGaussAvg_tsum_sq_le`,
   `exists_contPolyAvg_sub_anisoGaussAvg_rVar_two_le`).
2. Subsequence dyadic square-function bounds for `contPolyAvg` and `contPolyMult`
   (`exists_contPolyAvg_dyadic_diff_sq_le_memLp`, `exists_contPolyMult_dyadic_diff_sq_le`).
3. Uniform $L^p$ dyadic oscillation and $\lambda$-jump bounds
   (`exists_contPolyAvg_dyadic_oscillation_le`, `exists_contPolyAvg_dyadic_jump_le`).
4. Uniform $L^p$ dyadic $r$-variation bound for every $2 < r$
   (`exists_contPolyAvg_dyadic_rVariation_le`), together with the complex dyadic maximal bound
   (`exists_contPolyAvg_dyadic_maximal_le`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox
  MeasureTheory.VariationalTransfer MeasureTheory.LatticeTransference
  PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ContPolyCurve

public section

/-! ### 1. Full $\ell^2$ Difference Square Function and $2$-Variation -/

private lemma iSup_rpow_eq {ι : Type*} (f : ι → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    (⨆ i, f i) ^ s = ⨆ i, f i ^ s :=
  OrderIso.map_iSup ⟨⟨fun z : ℝ≥0∞ ↦ z ^ s, fun z ↦ z ^ (1 / s),
    fun z ↦ by dsimp only; rw [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one],
    fun z ↦ by dsimp only; rw [← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one]⟩,
    fun {a b} ↦ ⟨fun h ↦ by
      change a ^ s ≤ b ^ s at h
      have h2 := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hs.le)
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne',
        ENNReal.rpow_one, ENNReal.rpow_one] at h2,
    fun h ↦ ENNReal.rpow_le_rpow h hs.le⟩⟩ f

/-- Full infinite-sum $\ell^2$ dyadic difference square-function bound on $L^p(\mathbb{R}^d)$
($1 \le d$, $1 < p < \infty$). -/
theorem exists_contPolyAvg_sub_anisoGaussAvg_tsum_sq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ F : (Fin d → ℝ) → ℂ, Measurable F → MemLp F p volume →
      eLpNorm (fun x ↦ (∑' k : ℕ,
          ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
        p volume ≤ (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_contPolyAvg_sub_anisoGaussAvg_sq_le hd hp hpt
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  refine ⟨C, fun F hF hFLp ↦ ?_⟩
  let gK : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun K x ↦
    (∑ k ∈ Finset.range K,
      ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hgK_m : ∀ K, Measurable (gK K) := fun K ↦
    (Finset.measurable_sum _ fun k _ ↦
      ((measurable_contPolyAvg d _ hF).sub (measurable_anisoGaussAvg d k hF)).eNorm.pow_const
        (2 : ℝ)).pow_const (1 / 2 : ℝ)
  have hgK_mono : Monotone gK := fun m n hmn x ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by norm_num)
  have htsum_eq : (fun x : Fin d → ℝ ↦
      (∑' k : ℕ, ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ)) = fun x ↦ ⨆ K : ℕ, gK K x := by
    ext x
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_rpow_eq _ (by norm_num)
  have hgK_bd : ∀ K : ℕ, eLpNorm (gK K) p volume ≤ (C : ℝ≥0∞) * eLpNorm F p volume := fun K ↦ by
    have hK := hC K F hF hFLp
    have hreal_m : Measurable fun x : Fin d → ℝ ↦
        Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        ((measurable_contPolyAvg d _ hF).sub (measurable_anisoGaussAvg d k.1 hF)).norm.pow_const 2)
    have hpoint : ∀ x : Fin d → ℝ,
        gK K x = ‖Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2)‖ₑ := fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      dsimp only [gK]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^ (2 : ℝ))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ofReal_norm, ← Real.rpow_two,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    have heq : eLpNorm (gK K) p volume =
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K,
          ‖contPolyAvg d ((2 : ℝ) ^ k.1) F x - anisoGaussAvg d k.1 F x‖ ^ 2)) p volume := by
      rw [eLpNorm_eq_eLpNorm' hp0 hpt (hgK_m K).aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' hp0 hpt hreal_m.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [eNorm_eq_self, hpoint x]
    rwa [heq]
  have hsup_m : Measurable fun x ↦ ⨆ K : ℕ, gK K x := Measurable.iSup hgK_m
  rw [htsum_eq, eLpNorm_eq_eLpNorm' hp0 hpt hsup_m.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]
  have hpow_mono : Monotone fun K x ↦ gK K x ^ p.toReal :=
    fun m n hmn x ↦ ENNReal.rpow_le_rpow (hgK_mono hmn x) hpr0.le
  have hpow_eq : ∀ x, ‖⨆ K : ℕ, gK K x‖ₑ ^ p.toReal = ⨆ K : ℕ, gK K x ^ p.toReal := fun x ↦ by
    rw [eNorm_eq_self]
    exact iSup_rpow_eq (fun K ↦ gK K x) hpr0
  simp_rw [hpow_eq]
  rw [lintegral_iSup (fun K ↦ (hgK_m K).pow_const p.toReal) hpow_mono,
    iSup_rpow_eq _ (one_div_pos.mpr hpr0)]
  refine iSup_le fun K ↦ ?_
  have h1 := hgK_bd K
  rw [eLpNorm_eq_eLpNorm' hp0 hpt (hgK_m K).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm] at h1
  simpa only [eNorm_eq_self] using h1

/-- $L^p$ $2$-variation bound for the dyadic difference sequence
`fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F` ($1 \le d$, $1 < p < \infty$). -/
theorem exists_contPolyAvg_sub_anisoGaussAvg_rVar_two_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ F : (Fin d → ℝ) → ℂ, Measurable F → MemLp F p volume →
      eLpNorm (rVariationFunctional Set.univ 2
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_contPolyAvg_sub_anisoGaussAvg_tsum_sq_le hd hp hpt
  refine ⟨2 * C, fun F hF hFLp ↦ ?_⟩
  have hrm : Measurable (rVariationFunctional Set.univ 2
      (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F)) :=
    measurable_rVariationFunctional Set.univ 2 fun k _ ↦
      (measurable_contPolyAvg d _ hF).sub (measurable_anisoGaussAvg d k hF)
  have hpoint : ∀ x : Fin d → ℝ,
      ‖rVariationFunctional Set.univ 2
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) x‖ₑ ≤
      ‖2 * (∑' k : ℕ, ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^
        (2 : ℝ)) ^ (1 / 2 : ℝ)‖ₑ := fun x ↦ by
    simp only [eNorm_eq_self, rVariationFunctional_apply]
    have h := rVariationSeminorm_le_two_mul_lr Set.univ (by norm_num : (1 : ℝ) ≤ 2)
      (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x)
    refine h.trans (le_of_eq ?_)
    congr 2; refine tsum_congr fun k ↦ ?_
    simp [← ofReal_norm]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have htsum_m : Measurable fun x : Fin d → ℝ ↦
      (∑' k : ℕ, ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) :=
    (Measurable.tsum fun k ↦
      ((measurable_contPolyAvg d _ hF).sub (measurable_anisoGaussAvg d k hF)).eNorm.pow_const
        (2 : ℝ)).pow_const (1 / 2 : ℝ)
  calc eLpNorm (rVariationFunctional Set.univ 2
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F)) p volume
      ≤ eLpNorm (fun x ↦ (2 : ℝ≥0∞) * (∑' k : ℕ,
          ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          p volume := eLpNorm_mono_eNorm hrm.aestronglyMeasurable hpoint
    _ = 2 * eLpNorm (fun x ↦ (∑' k : ℕ,
          ‖contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          p volume := by
        rw [eLpNorm_eq_eLpNorm' hp0 hpt (htsum_m.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable,
          eLpNorm_eq_eLpNorm' hp0 hpt htsum_m.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
        simp only [eNorm_eq_self]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
        rw [lintegral_const_mul _ (htsum_m.pow_const p.toReal),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr0.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
    _ ≤ 2 * ((C : ℝ≥0∞) * eLpNorm F p volume) := mul_le_mul_right (hC F hF hFLp) 2
    _ = ((2 * C : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by push_cast; ring

/-! ### 2. Subsequence Dyadic Square-Function Theorems -/

/-- Subsequence dyadic square-function bound for `contPolyAvg d (2 ^ k)` on general measurable
$F \in L^p(\mathbb{R}^d)$ ($1 \le d$, $1 < p < \infty$). -/
theorem exists_contPolyAvg_dyadic_diff_sq_le_memLp {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) (ks : Fin (M + 1) → ℕ), StrictMono ks →
      ∀ F : (Fin d → ℝ) → ℂ, Measurable F → MemLp F p volume →
        eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖contPolyAvg d ((2 : ℝ) ^ ks m.succ) F x -
            contPolyAvg d ((2 : ℝ) ^ ks m.castSucc) F x‖ ^ 2)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨Cd, hCd⟩ := exists_contPolyAvg_sub_anisoGaussAvg_rVar_two_le hd hp hpt
  obtain ⟨Cg, hCg⟩ := exists_anisoGaussAvg_diff_sq_le_memLp (d := d) hp hpt
  refine ⟨Cd + Cg, fun M ks hks F hF hFLp ↦ ?_⟩
  let u : Fin M → (Fin d → ℝ) → ℂ := fun m x ↦
    (contPolyAvg d ((2 : ℝ) ^ ks m.succ) F x - anisoGaussAvg d (ks m.succ) F x) -
    (contPolyAvg d ((2 : ℝ) ^ ks m.castSucc) F x - anisoGaussAvg d (ks m.castSucc) F x)
  let v : Fin M → (Fin d → ℝ) → ℂ := fun m x ↦
    anisoGaussAvg d (ks m.succ) F x - anisoGaussAvg d (ks m.castSucc) F x
  have hu_m : ∀ m, Measurable (u m) := fun m ↦
    ((measurable_contPolyAvg d _ hF).sub (measurable_anisoGaussAvg d _ hF)).sub
      ((measurable_contPolyAvg d _ hF).sub (measurable_anisoGaussAvg d _ hF))
  have hv_m : ∀ m, Measurable (v m) := fun m ↦
    (measurable_anisoGaussAvg d _ hF).sub (measurable_anisoGaussAvg d _ hF)
  have hsplit : (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contPolyAvg d ((2 : ℝ) ^ ks m.succ) F x -
        contPolyAvg d ((2 : ℝ) ^ ks m.castSucc) F x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ m : Fin M, ‖u m x + v m x‖ ^ 2) := by
    ext x; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [u, v]; ring_nf
  have hu_bd : eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M, ‖u m x‖ ^ 2)) p volume ≤
      (Cd : ℝ≥0∞) * eLpNorm F p volume := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have hmu : Measurable fun x ↦ Real.sqrt (∑ m : Fin M, ‖u m x‖ ^ 2) :=
        Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum _ fun m _ ↦ (hu_m m).norm.pow_const 2)
      have hpt : ∀ x : Fin d → ℝ,
          ‖Real.sqrt (∑ m : Fin M, ‖u m x‖ ^ 2)‖ₑ ≤
          ‖rVariationFunctional Set.univ 2
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) x‖ₑ := fun x ↦ by
        rw [eNorm_eq_self, rVariationFunctional_apply, ← ofReal_norm,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        have hvar := sum_rpow_le_rVariationSeminorm_rpow Set.univ (r := 2) two_pos
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x)
          hM hks (fun _ ↦ Set.mem_univ _)
        have hsum_eq : ∑ m : Fin M, ENNReal.ofReal (‖u m x‖ ^ 2) =
            ∑ m : Fin M, ENNReal.ofReal ‖u m x‖ ^ (2 : ℝ) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        rw [hsum_eq]
        calc (∑ m : Fin M, ENNReal.ofReal ‖u m x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
            ≤ (rVariationSeminorm Set.univ 2
                (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x) ^ (2 : ℝ)) ^
                (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hvar (by norm_num)
          _ = rVariationSeminorm Set.univ 2
                (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x) := by
              rw [← ENNReal.rpow_mul]; norm_num
      exact (eLpNorm_mono_eNorm hmu.aestronglyMeasurable hpt).trans (hCd F hF hFLp)
  rw [hsplit]
  calc eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M, ‖u m x + v m x‖ ^ 2)) p volume
      ≤ eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M, ‖u m x‖ ^ 2)) p volume +
          eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M, ‖v m x‖ ^ 2)) p volume :=
        eLpNorm_sq_add_le hp.le hu_m hv_m
    _ ≤ (Cd : ℝ≥0∞) * eLpNorm F p volume + (Cg : ℝ≥0∞) * eLpNorm F p volume :=
        add_le_add hu_bd (hCg M ks hks F hFLp)
    _ = ((Cd + Cg : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by push_cast; ring

/-- Subsequence dyadic square-function bound for the Fourier multipliers `contPolyMult d (2 ^ k)`
on continuous Fourier-integrable $F \in L^1(\mathbb{R}^d)$ ($1 \le d$, $1 < p < \infty$). -/
theorem exists_contPolyMult_dyadic_diff_sq_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) (ks : Fin (M + 1) → ℕ), StrictMono ks →
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖contMult (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
            contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) F x‖ ^ 2)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_contPolyAvg_dyadic_diff_sq_le_memLp hd hp hpt
  refine ⟨C, fun M ks hks F hFc hFi hFfi ↦ ?_⟩
  have hFLp : MemLp F p volume := memLp_of_continuous_integrable_fourier hFc hFi hFfi hp.le
  have hEq : (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contMult (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
        contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) F x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ m : Fin M,
        ‖contPolyAvg d ((2 : ℝ) ^ ks m.succ) F x -
          contPolyAvg d ((2 : ℝ) ^ ks m.castSucc) F x‖ ^ 2) := by
    ext x; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp_c : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
      fun_prop
    have hint_t : ∀ t : ℝ, Integrable (fun ξ : Fin d → ℝ ↦ contPolyMult d t ξ * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume :=
      fun t ↦ hFfi.norm.mono'
        (((continuous_contPolyMult d t).aestronglyMeasurable.mul hFfi.aestronglyMeasurable).mul
          hexp_c.aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ by
          have hn := norm_exp_pi_I_sum 2 x ξ
          norm_num at hn; rw [norm_mul, norm_mul, hn, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_contPolyMult_le_one d t ξ))
    have hcm_sub : contMult (fun ξ ↦ contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
        contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) F x =
        contMult (contPolyMult d ((2 : ℝ) ^ ks m.succ)) F x -
          contMult (contPolyMult d ((2 : ℝ) ^ ks m.castSucc)) F x := by
      change (∫ ξ : Fin d → ℝ,
          (contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ -
            contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ) * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
        (∫ ξ : Fin d → ℝ, contPolyMult d ((2 : ℝ) ^ ks m.succ) ξ * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) -
        (∫ ξ : Fin d → ℝ, contPolyMult d ((2 : ℝ) ^ ks m.castSucc) ξ * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))
      exact (integral_congr_ae (ae_of_all _ fun ξ ↦ by rw [sub_mul, sub_mul])).trans
        (integral_sub (hint_t _) (hint_t _))
    rw [hcm_sub, contMult_contPolyMult_eq_contPolyAvg _ hFc hFi hFfi x,
      contMult_contPolyMult_eq_contPolyAvg _ hFc hFi hFfi x]
  rw [hEq]; exact hC M ks hks F hFc.measurable hFLp

/-! ### 3. Uniform $L^p$ Dyadic Oscillation, $\lambda$-Jump, $r$-Variation, and Maximal Theorems -/

/-- Uniform $L^p$ dyadic oscillation bound for `contPolyAvg d (2 ^ k)` ($1 \le d$,
$1 < p < \infty$). -/
theorem exists_contPolyAvg_dyadic_oscillation_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (J : ℕ), 1 ≤ J → ∀ (seq : Fin (J + 1) → ℕ), StrictMono seq →
      ∀ F : (Fin d → ℝ) → ℂ, Measurable F → MemLp F p volume →
        eLpNorm (oscillationFunctional Set.univ J seq
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨Cd, hCd⟩ := exists_contPolyAvg_sub_anisoGaussAvg_rVar_two_le hd hp hpt
  obtain ⟨B, hB⟩ := exists_anisoGaussAvg_oscillation_jump_le d hp hpt
  refine ⟨Cd + B, fun J _hJ seq hseq F hF hFLp ↦ ?_⟩
  have hosc_m : Measurable (oscillationFunctional Set.univ J seq
      (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F)) :=
    measurable_oscillationFunctional Set.univ J seq fun k ↦
      measurable_contPolyAvg d ((2 : ℝ) ^ k) hF
  have hpt : ∀ x : Fin d → ℝ,
      ‖oscillationFunctional Set.univ J seq (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F) x‖ₑ ≤
      ‖rVariationFunctional Set.univ 2
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) x +
        oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg d k F) x‖ₑ := fun x ↦ by
    simp only [eNorm_eq_self, rVariationFunctional_apply]
    change oscillationOperator Set.univ J seq (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x) ≤ _
    have hsplit : (fun k : ℕ ↦ contPolyAvg d ((2 : ℝ) ^ k) F x) =
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x) +
          (fun k ↦ anisoGaussAvg d k F x) := by ext k; simp
    rw [hsplit]
    exact (VariationalTransfer.oscillationOperator_add_le Set.univ J seq _ _).trans
      (add_le_add_left (oscillationOperator_le_rVariationSeminorm_two Set.univ J hseq
        (fun _ ↦ Set.mem_univ _) _) _)
  calc eLpNorm (oscillationFunctional Set.univ J seq
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F)) p volume
      ≤ eLpNorm (rVariationFunctional Set.univ 2
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) +
          oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg d k F)) p volume :=
        eLpNorm_mono_eNorm hosc_m.aestronglyMeasurable hpt
    _ ≤ eLpNorm (rVariationFunctional Set.univ 2
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F)) p volume +
          eLpNorm (oscillationFunctional Set.univ J seq (fun k ↦ anisoGaussAvg d k F)) p volume :=
        eLpNorm_add_le hp.le
    _ ≤ (Cd : ℝ≥0∞) * eLpNorm F p volume + (B : ℝ≥0∞) * eLpNorm F p volume :=
        add_le_add (hCd F hF hFLp) ((hB F hFLp).1 J seq hseq)
    _ = ((Cd + B : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by push_cast; ring

/-- Uniform $L^p$ dyadic $\lambda$-jump bound for `contPolyAvg d (2 ^ k)` ($1 \le d$,
$1 < p < \infty$). -/
theorem exists_contPolyAvg_dyadic_jump_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (lam : ℝ), 0 < lam →
      ∀ F : (Fin d → ℝ) → ℂ, Measurable F → MemLp F p volume →
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F) x).toENNReal) ^ (1 / 2 : ℝ)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨Cd, hCd⟩ := exists_contPolyAvg_sub_anisoGaussAvg_rVar_two_le hd hp hpt
  obtain ⟨B, hB⟩ := exists_anisoGaussAvg_oscillation_jump_le d hp hpt
  refine ⟨2 * Cd + 2 * B, fun lam hlam F hF hFLp ↦ ?_⟩
  have hlam2 : 0 < lam / 2 := half_pos hlam
  have hjm : Measurable fun x ↦ ENNReal.ofReal lam *
      ((jumpCountingFunctional Set.univ lam
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F) x).toENNReal) ^ (1 / 2 : ℝ) :=
    measurable_const.mul (((measurable_of_countable ENat.toENNReal).comp
      (measurable_jumpCountingFunctional Set.univ lam fun k _ ↦
        measurable_contPolyAvg d _ hF)).pow_const _)
  have hpoint : ∀ x : Fin d → ℝ,
      ‖ENNReal.ofReal lam * ((jumpCountingFunctional Set.univ lam
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F) x).toENNReal) ^ (1 / 2 : ℝ)‖ₑ ≤
      ‖2 * rVariationFunctional Set.univ 2
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) x +
        2 * (ENNReal.ofReal (lam / 2) * ((jumpCountingFunctional Set.univ (lam / 2)
          (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^ (1 / 2 : ℝ))‖ₑ := fun x ↦ by
    simp only [eNorm_eq_self, rVariationFunctional_apply]
    have hsplit : (fun k : ℕ ↦ contPolyAvg d ((2 : ℝ) ^ k) F x) =
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x) +
          (fun k ↦ anisoGaussAvg d k F x) := by ext k; simp
    have hsub : jumpCountingFunction Set.univ lam (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x) ≤
        jumpCountingFunction Set.univ (lam / 2)
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x) +
        jumpCountingFunction Set.univ (lam / 2) (fun k ↦ anisoGaussAvg d k F x) := by
      have h := jumpCountingFunction_add_le Set.univ hlam2
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x)
        (fun k ↦ anisoGaussAvg d k F x)
      rw [mul_div_cancel₀ lam two_ne_zero, ← hsplit] at h; exact h
    have hsqrt_add : ∀ a b : ℝ≥0∞, (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) :=
      fun a b ↦ by
        have hsq : a + b ≤ (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two, sq, add_mul, mul_add, mul_add, ← sq, ← sq,
            show (a ^ (1 / 2 : ℝ)) ^ 2 = a by
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num,
            show (b ^ (1 / 2 : ℝ)) ^ 2 = b by
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num]
          exact add_le_add le_self_add le_add_self
        calc (a + b) ^ (1 / 2 : ℝ)
            ≤ ((a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow hsq (by norm_num)
          _ = a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    have hto : (jumpCountingFunction Set.univ lam
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x)).toENNReal ≤
        (jumpCountingFunction Set.univ (lam / 2)
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x)).toENNReal +
        (jumpCountingFunction Set.univ (lam / 2)
          (fun k ↦ anisoGaussAvg d k F x)).toENNReal := by
      calc _ ≤ ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x) +
              jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoGaussAvg d k F x)).toENNReal) := ENat.toENNReal_mono hsub
        _ = _ := ENat.toENNReal_add _ _
    have hlam_eq : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        mul_div_cancel₀ lam two_ne_zero]
    have hvar := jump_sqrt_le_rVariationSeminorm_two Set.univ hlam2
      (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x)
    calc ENNReal.ofReal lam *
            ((jumpCountingFunction Set.univ lam
              (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x)).toENNReal) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal lam *
            (((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x)).toENNReal) ^
                (1 / 2 : ℝ) +
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoGaussAvg d k F x)).toENNReal) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_right ((ENNReal.rpow_le_rpow hto (by norm_num)).trans (hsqrt_add _ _)) _
      _ = 2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x)).toENNReal) ^
                (1 / 2 : ℝ)) +
            2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoGaussAvg d k F x)).toENNReal) ^ (1 / 2 : ℝ)) := by
          rw [hlam_eq, mul_add, mul_assoc, mul_assoc]
      _ ≤ 2 * rVariationSeminorm Set.univ 2
              (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F x - anisoGaussAvg d k F x) +
            2 * (ENNReal.ofReal (lam / 2) *
              ((jumpCountingFunction Set.univ (lam / 2)
                (fun k ↦ anisoGaussAvg d k F x)).toENNReal) ^ (1 / 2 : ℝ)) :=
          add_le_add_left (mul_le_mul_right hvar 2) _
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hsmul2 : ∀ f : (Fin d → ℝ) → ℝ≥0∞, Measurable f →
      eLpNorm (fun x ↦ (2 : ℝ≥0∞) * f x) p volume = 2 * eLpNorm f p volume := fun f hf ↦ by
    rw [eLpNorm_eq_eLpNorm' hp0 hpt (hf.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hp0 hpt hf.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    simp only [eNorm_eq_self]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
    rw [lintegral_const_mul _ (hf.pow_const p.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr0.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
  have hrm : Measurable (rVariationFunctional Set.univ 2
      (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F)) :=
    measurable_rVariationFunctional Set.univ 2 fun k _ ↦
      (measurable_contPolyAvg d _ hF).sub (measurable_anisoGaussAvg d k hF)
  have hjgm : Measurable fun x ↦ ENNReal.ofReal (lam / 2) *
      ((jumpCountingFunctional Set.univ (lam / 2)
        (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^ (1 / 2 : ℝ) :=
    measurable_const.mul (((measurable_of_countable ENat.toENNReal).comp
      (measurable_jumpCountingFunctional Set.univ (lam / 2) fun k _ ↦
        measurable_anisoGaussAvg d k hF)).pow_const _)
  calc eLpNorm (fun x ↦ ENNReal.ofReal lam * ((jumpCountingFunctional Set.univ lam
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F) x).toENNReal) ^ (1 / 2 : ℝ)) p volume
      ≤ eLpNorm (fun x ↦ (2 : ℝ≥0∞) * rVariationFunctional Set.univ 2
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) x +
          (2 : ℝ≥0∞) * (ENNReal.ofReal (lam / 2) * ((jumpCountingFunctional Set.univ (lam / 2)
            (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^ (1 / 2 : ℝ))) p volume :=
        eLpNorm_mono_eNorm hjm.aestronglyMeasurable hpoint
    _ ≤ eLpNorm (fun x ↦ (2 : ℝ≥0∞) * rVariationFunctional Set.univ 2
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) x) p volume +
          eLpNorm (fun x ↦ (2 : ℝ≥0∞) * (ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional Set.univ (lam / 2)
              (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^ (1 / 2 : ℝ))) p volume :=
        eLpNorm_add_le (f := fun x ↦ (2 : ℝ≥0∞) * rVariationFunctional Set.univ 2
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F) x)
          (g := fun x ↦ (2 : ℝ≥0∞) * (ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional Set.univ (lam / 2)
              (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^ (1 / 2 : ℝ))) hp.le
    _ = 2 * eLpNorm (rVariationFunctional Set.univ 2
            (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F - anisoGaussAvg d k F)) p volume +
          2 * eLpNorm (fun x ↦ ENNReal.ofReal (lam / 2) *
            ((jumpCountingFunctional Set.univ (lam / 2)
              (fun k ↦ anisoGaussAvg d k F) x).toENNReal) ^ (1 / 2 : ℝ)) p volume := by
        rw [hsmul2 _ hrm, hsmul2 _ hjgm]
    _ ≤ 2 * ((Cd : ℝ≥0∞) * eLpNorm F p volume) + 2 * ((B : ℝ≥0∞) * eLpNorm F p volume) :=
        add_le_add (mul_le_mul_right (hCd F hF hFLp) 2)
          (mul_le_mul_right ((hB F hFLp).2.1 (lam / 2) hlam2) 2)
    _ = ((2 * Cd + 2 * B : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by push_cast; ring

/-- **Main Variational Theorem (Dyadic $r$-Variation for Continuous Polynomial Curves)**:
for $1 \le d$, every $1 < p < \infty$, and every $2 < r$, the dyadic $r$-variation operator
`rVariationFunctional Set.univ r (fun k ↦ contPolyAvg d (2 ^ k) F)` is bounded on
$L^p(\mathbb{R}^d)$. -/
theorem exists_contPolyAvg_dyadic_rVariation_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {r : ℝ} (hr : 2 < r) :
    ∃ C : ℝ≥0, ∀ F : (Fin d → ℝ) → ℂ, Measurable F → MemLp F p volume →
      eLpNorm (rVariationFunctional Set.univ r (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm F p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  set p₀ : ℝ := (1 + p.toReal) / 2
  set p₁ : ℝ := p.toReal + 1
  have hp₀_gt1 : 1 < p₀ := by dsimp only [p₀]; linarith
  have hlt₀ : p₀ < p.toReal := by dsimp only [p₀]; linarith
  have hlt₁ : p.toReal < p₁ := by dsimp only [p₁]; linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₁_pos : 0 < p₁ := by linarith
  obtain ⟨B₀, hB₀⟩ := exists_contPolyAvg_dyadic_jump_le hd
    (ENNReal.one_lt_ofReal.mpr hp₀_gt1) ENNReal.ofReal_ne_top
  obtain ⟨B₁, hB₁⟩ := exists_contPolyAvg_dyadic_jump_le hd
    (ENNReal.one_lt_ofReal.mpr (by linarith : 1 < p₁)) ENNReal.ofReal_ne_top
  let V : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞ :=
    fun f ↦ rVariationFunctional Set.univ r (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) f)
  have hV_meas : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → Measurable (V g) := fun g hg ↦
    measurable_rVariationFunctional Set.univ r fun k _ ↦ measurable_contPolyAvg d _ hg
  have hV_add : ∀ g₁ g₂ : (Fin d → ℝ) → ℂ, Measurable g₁ → Measurable g₂ →
      MemLp g₁ (ENNReal.ofReal p₀) volume → MemLp g₂ (ENNReal.ofReal p₁) volume →
      V (g₁ + g₂) ≤ᵐ[volume] V g₁ + V g₂ := fun g₁ g₂ hg₁ hg₂ hg₁Lp hg₂Lp ↦ by
    have hae : ∀ k : ℕ, contPolyAvg d ((2 : ℝ) ^ k) (g₁ + g₂) =ᵐ[volume]
        contPolyAvg d ((2 : ℝ) ^ k) g₁ + contPolyAvg d ((2 : ℝ) ^ k) g₂ := fun k ↦
      contPolyAvg_add_ae d ((2 : ℝ) ^ k) (ENNReal.one_lt_ofReal.mpr hp₀_gt1).le
        ENNReal.ofReal_ne_top (ENNReal.one_lt_ofReal.mpr (by linarith : 1 < p₁)).le
        ENNReal.ofReal_ne_top hg₁ hg₂ hg₁Lp hg₂Lp
    filter_upwards [ae_all_iff.mpr hae] with x hx
    have hfun : (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) (g₁ + g₂) x) =
        (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) g₁ x) +
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) g₂ x) := by ext k; exact hx k
    change rVariationSeminorm Set.univ r (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) (g₁ + g₂) x) ≤
      rVariationSeminorm Set.univ r (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) g₁ x) +
        rVariationSeminorm Set.univ r (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) g₂ x)
    rw [hfun]
    exact rVariationSeminorm_add_le Set.univ (by linarith) _ _
  have hweak_of : ∀ {q : ℝ} (hq : 0 < q) (B : ℝ≥0),
      (∀ (lam : ℝ), 0 < lam → ∀ g : (Fin d → ℝ) → ℂ, Measurable g →
        MemLp g (ENNReal.ofReal q) volume →
        eLpNorm (fun x ↦ ENNReal.ofReal lam * ((jumpCountingFunctional Set.univ lam
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) g) x).toENNReal) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal q) volume ≤ (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume) →
      ∀ g : (Fin d → ℝ) → ℂ, Measurable g → MemLp g (ENNReal.ofReal q) volume → ∀ s : ℝ≥0∞,
        s ^ q * volume {x | s < V g x} ≤
          weakTypeJumpConst q r * ((B : ℝ≥0∞) ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q := by
    intro q hq B hj g hg hgLp s
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    refine weak_type_rVariation_of_jump_bound Set.univ hq hr
      (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) g) (fun k _ ↦ measurable_contPolyAvg d _ hg)
      (fun lam hlam ↦ ?_) s
    have h1 := hj lam hlam g hg hgLp
    have hjm : Measurable fun x ↦ ENNReal.ofReal lam *
        ((jumpCountingFunctional Set.univ lam
          (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) g) x).toENNReal) ^ (1 / 2 : ℝ) :=
      measurable_const.mul (((measurable_of_countable ENat.toENNReal).comp
        (measurable_jumpCountingFunctional Set.univ lam fun k _ ↦
          measurable_contPolyAvg d _ hg)).pow_const _)
    rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hjm.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le] at h1
    simp only [eNorm_eq_self] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h2
  set M_tot : ℝ≥0∞ :=
    ENNReal.ofReal (p.toReal * (1 : ℝ) ^ (p₀ - p.toReal) / (p.toReal - p₀)) *
      (ENNReal.ofReal ((2 : ℝ) ^ p₀) * (weakTypeJumpConst p₀ r * ((B₀ : ℝ≥0∞) ^ p₀))) +
    ENNReal.ofReal (p.toReal * (1 : ℝ) ^ (p₁ - p.toReal) / (p₁ - p.toReal)) *
      (ENNReal.ofReal ((2 : ℝ) ^ p₁) * (weakTypeJumpConst p₁ r * ((B₁ : ℝ≥0∞) ^ p₁)))
  have hM_ne : M_tot ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (weakTypeJumpConst_ne_top p₀ r)
        (ENNReal.rpow_ne_top_of_nonneg hp₀_pos.le ENNReal.coe_ne_top))),
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (weakTypeJumpConst_ne_top p₁ r)
        (ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le ENNReal.coe_ne_top)))⟩
  set C : ℝ≥0 := (M_tot ^ (1 / p.toReal)).toNNReal
  have hC_eq : (C : ℝ≥0∞) = M_tot ^ (1 / p.toReal) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hM_ne)
  refine ⟨C, fun F hF hFLp ↦ ?_⟩
  have hFLp' : MemLp F (ENNReal.ofReal p.toReal) volume := by rwa [← hp_eq]
  have hlint := lintegral_rpow_le_interp_weak_type hp₀_pos hlt₀ hlt₁ one_pos V hV_meas hV_add
    (hweak_of hp₀_pos B₀ hB₀) (hweak_of hp₁_pos B₁ hB₁) hF hFLp'
  rw [eLpNorm_eq_eLpNorm' hp0 hpt (hV_meas F hF).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hpt hF.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, hC_eq]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, V F x ^ p.toReal) ^ (1 / p.toReal)
      ≤ (M_tot * ∫⁻ x, ‖F x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = M_tot ^ (1 / p.toReal) * (∫⁻ x, ‖F x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- Complex-valued dyadic maximal theorem for `contPolyAvg d (2 ^ k)` on $L^p(\mathbb{R}^d)$
($1 \le d$, $1 < p < \infty$). -/
theorem exists_contPolyAvg_dyadic_maximal_le {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ F : (Fin d → ℝ) → ℂ, Measurable F →
      eLpNorm (maximalSupFunctional Set.univ (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_contPolyMaximal_le hd hp hpt
  refine ⟨C, fun F hF ↦ ?_⟩
  have hmax_m : Measurable
      (maximalSupFunctional Set.univ (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F)) :=
    measurable_maximalSupFunctional Set.univ fun k _ ↦ measurable_contPolyAvg d _ hF
  have hpoint : ∀ x : Fin d → ℝ,
      ‖maximalSupFunctional Set.univ (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F) x‖ₑ ≤
      ‖contPolyMaximal d (fun u ↦ ‖F u‖ₑ) x‖ₑ := fun x ↦ by
    simp only [eNorm_eq_self, contPolyMaximal_apply]
    change (⨆ (k : ℕ) (_ : k ∈ Set.univ), ENNReal.ofReal ‖contPolyAvg d ((2 : ℝ) ^ k) F x‖) ≤ _
    refine iSup_le fun k ↦ iSup_le fun _ ↦ ?_
    refine le_iSup_of_le k ?_
    rw [contPolyAvg_apply, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ofReal_norm]
    exact eNorm_integral_le_lintegral_eNorm _
  have heq : eLpNorm (fun u : Fin d → ℝ ↦ ‖F u‖ₑ) p volume = eLpNorm F p volume := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hF.eNorm.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hp0 hpt hF.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    simp only [eNorm_eq_self]
  calc eLpNorm (maximalSupFunctional Set.univ (fun k ↦ contPolyAvg d ((2 : ℝ) ^ k) F)) p volume
      ≤ eLpNorm (contPolyMaximal d (fun u ↦ ‖F u‖ₑ)) p volume :=
        eLpNorm_mono_eNorm hmax_m.aestronglyMeasurable hpoint
    _ ≤ (C : ℝ≥0∞) * eLpNorm (fun u ↦ ‖F u‖ₑ) p volume := hC (fun u ↦ ‖F u‖ₑ) hF.eNorm
    _ = (C : ℝ≥0∞) * eLpNorm F p volume := by rw [heq]

end

end MeasureTheory.ContPolyCurve
