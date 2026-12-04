/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.Basic
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction

import PaperLib.Analysis.GammaRadonifying.GaussianKahane

/-!
# Hilbert-Output Factorization, `1 < a ≤ 2` NCK Upper Bound, and `γ`-Tensor Extension

This module develops Hilbert-valued `L^q` tensorization (`2 ≤ q ≤ ∞`), Schatten column and row
square-function `L^q` factorization bounds for `1 < a ≤ 2`, the full `1 < a ≤ 2` column/row
noncommutative Khintchine upper bound, and the abstract continuous extension of tensor operators
`GammaRadonifying H X →L[ℂ] Lp X q ν` from finite orthonormal sums.

## Main declarations

* `TauCeti.aestronglyMeasurable_sum_apply_smul`, `TauCeti.eLpNorm_sum_apply_smul_hilbert_le`,
  `TauCeti.memLp_sum_apply_smul_hilbert`, `TauCeti.eLpNorm_sum_smul_schattenTwo_le`,
  `TauCeti.complexGaussianSecondMoment_schattenTwo`: Hilbert- and `S^2`-target `L^q` tensorization.
* `TauCeti.gauge_schatten_colSquare_add_le`, `TauCeti.gauge_schatten_rowSquare_add_le`,
  `TauCeti.gauge_schatten_colSquare_le_sum`, `TauCeti.gauge_schatten_rowSquare_le_sum`:
  block-operator subadditivity and triangle bounds for discrete column and row square functions.
* `TauCeti.eLpNorm_sum_smul_le_colSquare`, `TauCeti.eLpNorm_sum_smul_le_rowSquare`,
  `TauCeti.eLpNorm_sum_smul_le_colSquare_add_rowSquare`: `1 < a ≤ 2` factorization bounds.
* `TauCeti.complexGaussianSecondMoment_le_colSquare`,
  `TauCeti.complexGaussianSecondMoment_le_rowSquare`, `TauCeti.nck_le_two_upper`: full
  `1 < a ≤ 2` noncommutative Khintchine upper bound.
* `TauCeti.gammaTensor`, `TauCeti.gammaTensor_rankOne`, `TauCeti.norm_gammaTensor_le`,
  `TauCeti.gammaTensor_unique`, `TauCeti.exists_gammaTensor_of_orthonormal_bound`,
  `TauCeti.hilbertOutputFactorization_two`, `TauCeti.hilbertOutputFactorization_of_nck_le_two`:
  abstract `γ`-tensor extension and `S^2` / `S^a` Hilbert-output factorization operators.
-/

public section
noncomputable section

open Complex Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace lp

namespace TauCeti

/-! ### Section 1: Hilbert-Target and `S^2`-Target `L^q` Tensorization (`2 ≤ q ≤ ∞`) -/

section HilbertTensorization

variable {H Y M ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace M] {ν : Measure M}

private lemma coeFn_lp_finset_sum {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    (s : Finset ι) (f : ι → Lp E q ν) :
    (⇑(∑ j ∈ s, f j) : M → E) =ᵐ[ν] fun m ↦ ∑ j ∈ s, f j m := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E q ν] with m hm; simpa using hm
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with m h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact h1.trans (by change f a m + (∑ j ∈ s, f j) m = _; rw [h2])

private lemma coeFn_lp_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ℝ≥0∞} (s : Finset ι) (c : ι → ℂ) (f : ι → Lp E q ν) :
    (⇑(∑ j ∈ s, c j • f j) : M → E) =ᵐ[ν] fun m ↦ ∑ j ∈ s, c j • f j m := by
  filter_upwards [coeFn_lp_finset_sum s (fun j ↦ c j • f j),
    (ae_ball_iff s.countable_toSet).2 fun j _ ↦ Lp.coeFn_smul (c j) (f j)] with m h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun j hj ↦ h2 j hj

variable [Fintype ι]

/-- Strong measurability of a finite linear combination `m ↦ ∑ j, (T (e j) m) • u j`. -/
theorem aestronglyMeasurable_sum_apply_smul [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν) (e : ι → H) (u : ι → Y) :
    AEStronglyMeasurable (fun m ↦ ∑ j, (T (e j) m) • u j) ν :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (Lp.aestronglyMeasurable (T (e j))).smul_const (u j)

private lemma eLpNorm_sum_mul_apply_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : H →L[ℂ] Lp ℂ q ν) {e : ι → H} (he : Orthonormal ℂ e) (c : ι → ℂ) :
    eLpNorm (fun m ↦ ∑ j, c j * T (e j) m) q ν ≤
      ENNReal.ofReal (‖T‖ * Real.sqrt (∑ j, ‖c j‖ ^ 2)) := by
  classical
  set h : H := ∑ j, c j • e j
  have hh_sq : ‖h‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, map_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 i]
      simp [Complex.sq_norm, Complex.normSq_apply]
    · intro k _ hki; rw [inner_smul_left, inner_smul_right, he.2 hki.symm]; simp
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hmap : T h = ∑ j, c j • T (e j) := by
    dsimp only [h]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul T _ _
  rw [← eLpNorm_congr_ae (hmap ▸ coeFn_lp_sum_smul Finset.univ c (fun j ↦ T (e j)))]
  have h1 := T.le_opNorm h
  rw [Lp.norm_def, ← Real.sqrt_sq (norm_nonneg h), hh_sq] at h1
  simpa only [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] using ENNReal.ofReal_le_ofReal h1

private lemma eLpNorm_sum_mul_star_of_scalar_bound {q : ℝ≥0∞} {f : ι → M → ℂ}
    (hf_meas : ∀ j, AEStronglyMeasurable (f j) ν) {C : ℝ}
    (hf : ∀ c : ι → ℂ,
      eLpNorm (fun m ↦ ∑ j, c j * f j m) q ν ≤ ENNReal.ofReal (C * Real.sqrt (∑ j, ‖c j‖ ^ 2)))
    (c : ι → ℂ) :
    eLpNorm (fun m ↦ ∑ j, c j * star (f j m)) q ν ≤
      ENNReal.ofReal (C * Real.sqrt (∑ j, ‖c j‖ ^ 2)) := by
  have hm1 : AEStronglyMeasurable (fun m ↦ ∑ j, c j * star (f j m)) ν :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (hf_meas j)).const_mul (c j)
  have hm2 : AEStronglyMeasurable (fun m ↦ ∑ j, star (c j) * f j m) ν :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hf_meas j).const_mul (star (c j))
  rw [eLpNorm_congr_norm_ae hm1 hm2 (.of_forall fun m ↦ by
      rw [← norm_star (∑ j, star (c j) * f j m), star_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul, star_star, mul_comm])]
  simpa only [norm_star] using hf (fun j ↦ star (c j))

private lemma eLpNorm_sq_eq_eLpNorm_norm_sq {E' : Type*} [NormedAddCommGroup E']
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hq_top : q ≠ ∞) {g : M → E'} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g q ν ^ 2 = eLpNorm (fun m ↦ ‖g m‖ ^ 2) (ENNReal.ofReal (q.toReal / 2)) ν := by
  have hqr_ge2 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_of_lt_of_le (by norm_num) hq).ne' hq_top hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top ((continuous_pow 2).comp_aestronglyMeasurable hg.norm),
    ENNReal.toReal_ofReal (by linarith), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show 1 / q.toReal * ((2 : ℕ) : ℝ) = 1 / (q.toReal / 2) by
      push_cast; field_simp [show q.toReal ≠ 0 by linarith]]
  congr 1; refine lintegral_congr fun m ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1; push_cast; ring

private lemma eLpNorm_sum_smul_hilbert_of_scalar_bound
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {q : ℝ≥0∞} (hq : 2 ≤ q) {f : ι → M → ℂ} (hf_meas : ∀ j, AEStronglyMeasurable (f j) ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ c : ι → ℂ,
      eLpNorm (fun m ↦ ∑ j, c j * f j m) q ν ≤ ENNReal.ofReal (C * Real.sqrt (∑ j, ‖c j‖ ^ 2)))
    (u : ι → Y) :
    eLpNorm (fun m ↦ ∑ j, f j m • u j) q ν ≤
      ENNReal.ofReal (C * Real.sqrt (∑ j, ‖u j‖ ^ 2)) := by
  set F : M → Y := fun m ↦ ∑ j, f j m • u j
  have hF_meas : AEStronglyMeasurable F ν :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hf_meas j).smul_const (u j)
  rcases eq_or_ne q ∞ with rfl | hq_top
  · let E : Type _ := EuclideanSpace ℂ ι
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
    have h_ae : ∀ᵐ m ∂ν, ∀ c : ι → ℂ, ‖∑ j, c j * f j m‖ ≤ C * Real.sqrt (∑ j, ‖c j‖ ^ 2) := by
      have h_pt (d : E) : ∀ᵐ m ∂ν, ‖∑ j, d.ofLp j * f j m‖ ≤ C * ‖d‖ := by
        have heLp := hf (fun j ↦ d.ofLp j)
        rw [eLpNorm_exponent_top (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hf_meas j).const_mul (d.ofLp j)), ← EuclideanSpace.norm_eq d] at heLp
        filter_upwards [ae_le_eLpNormEssSup (f := fun m ↦ ∑ j, d.ofLp j * f j m) (μ := ν)] with m hm
        have hm' := hm.trans heLp; rw [← ofReal_norm] at hm'
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg d))).1 hm'
      filter_upwards [(ae_ball_iff hD_cnt).2 fun d _ ↦ h_pt d] with m hm c
      let cE : E := WithLp.toLp 2 c
      rw [← (by rw [EuclideanSpace.norm_eq] : ‖cE‖ = Real.sqrt (∑ j, ‖c j‖ ^ 2))]
      have hsub : D ⊆ {x : E | ‖∑ j, (EuclideanSpace.proj j x) * f j m‖ ≤ C * ‖x‖} := fun d hd ↦ by
        simpa only [Set.mem_ofPred_eq, EuclideanSpace.coe_proj] using hm d hd
      exact (isClosed_le (by fun_prop) (continuous_const.mul continuous_norm)).closure_subset_iff.2
        hsub (hD_dense cE)
    rw [eLpNorm_exponent_top hF_meas]; refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [h_ae] with m hm
    by_cases hFm : ‖F m‖ = 0
    · rw [hFm]; exact mul_nonneg hC (Real.sqrt_nonneg _)
    · have hle1 : ‖F m‖ ^ 2 ≤ ‖∑ j, ⟪F m, u j⟫_ℂ * f j m‖ := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (F m),
          show ⟪F m, F m⟫_ℂ = ∑ j, ⟪F m, u j⟫_ℂ * f j m by
            dsimp only [F]; rw [inner_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]]
        exact Complex.re_le_norm _
      have hcs : Real.sqrt (∑ j, ‖⟪F m, u j⟫_ℂ‖ ^ 2) ≤ ‖F m‖ * Real.sqrt (∑ j, ‖u j‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (F m)), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2)
      have hle3 : ‖F m‖ ^ 2 ≤ (C * Real.sqrt (∑ j, ‖u j‖ ^ 2)) * ‖F m‖ :=
        (hle1.trans (hm fun j ↦ ⟪F m, u j⟫_ℂ)).trans
          ((mul_le_mul_of_nonneg_left hcs hC).trans_eq (by ring))
      exact le_of_mul_le_mul_right (by simpa only [sq] using hle3)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hFm))
  · have hqr_ge2 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    set V : Submodule ℂ Y := Submodule.span ℂ (Set.range u)
    have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
    let b := stdOrthonormalBasis ℂ V
    let d := Module.finrank ℂ V
    let fk : Fin d → M → ℂ := fun k m ↦ ∑ j, ⟪(b k : Y), u j⟫_ℂ * f j m
    have hnorm_V (w : V) : ‖(w : Y)‖ ^ 2 = ∑ k : Fin d, ‖⟪(b k : Y), (w : Y)⟫_ℂ‖ ^ 2 := by
      have hrepr := congrArg (· ^ 2) (b.repr.norm_map w)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrepr
      exact hrepr.symm.trans (Finset.sum_congr rfl fun k _ ↦ by simp [b.repr_apply_apply])
    have hF_sq_eq : (fun m ↦ ‖F m‖ ^ 2) = ∑ k : Fin d, fun m ↦ ‖fk k m‖ ^ 2 := by
      ext m; simp only [Finset.sum_apply]
      let w : V := ⟨F m, Submodule.sum_mem V fun j _ ↦
        Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      rw [show ‖F m‖ ^ 2 = ‖(w : Y)‖ ^ 2 from rfl, hnorm_V w]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (‖·‖ ^ 2) ?_
      change ⟪(b k : Y), ∑ j, f j m • u j⟫_ℂ = _
      rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
    have htri : eLpNorm F q ν ^ 2 ≤ ∑ k : Fin d, eLpNorm (fk k) q ν ^ 2 := by
      rw [eLpNorm_sq_eq_eLpNorm_norm_sq hq hq_top hF_meas, hF_sq_eq]
      exact (eLpNorm_sum_le (p := ENNReal.ofReal (q.toReal / 2)) (μ := ν)
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith))).trans_eq
        (Finset.sum_congr rfl fun k _ ↦
          (eLpNorm_sq_eq_eLpNorm_norm_sq hq hq_top (Finset.aestronglyMeasurable_fun_sum
            Finset.univ fun j _ ↦ (hf_meas j).const_mul _)).symm)
    have hsq_ofReal {r : ℝ} (hr : 0 ≤ r) :
        (ENNReal.ofReal (C * Real.sqrt r)) ^ 2 = ENNReal.ofReal (C ^ 2) * ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_pow (mul_nonneg hC (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt hr, ENNReal.ofReal_mul (sq_nonneg C)]
    have hsum_sq : eLpNorm F q ν ^ 2 ≤ (ENNReal.ofReal (C * Real.sqrt (∑ j, ‖u j‖ ^ 2))) ^ 2 :=
      calc eLpNorm F q ν ^ 2
          ≤ ∑ k : Fin d,
              ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (∑ j, ‖⟪(b k : Y), u j⟫_ℂ‖ ^ 2) :=
            htri.trans (Finset.sum_le_sum fun k _ ↦
              (pow_le_pow_left' (hf (fun j ↦ ⟪(b k : Y), u j⟫_ℂ)) 2).trans_eq
                (hsq_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        _ = ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (∑ j, ‖u j‖ ^ 2) := by
            rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_comm]; congr 2
            exact Finset.sum_congr rfl fun j _ ↦
              (hnorm_V ⟨u j, Submodule.subset_span ⟨j, rfl⟩⟩).symm
        _ = (ENNReal.ofReal (C * Real.sqrt (∑ j, ‖u j‖ ^ 2))) ^ 2 :=
            (hsq_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    have hsq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    simpa only [hsq_half] using ENNReal.rpow_le_rpow hsum_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- **Hilbert-target `L^q` tensorization (`2 ≤ q ≤ ∞`).** Every bounded `ℂ`-linear operator
`T : H →L[ℂ] Lp ℂ q ν` (`2 ≤ q`) tensorizes with `I_Y` on any complex inner product space `Y`
with exact operator-norm bound `‖T‖`. -/
theorem eLpNorm_sum_apply_smul_hilbert_le [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)]
    (T : H →L[ℂ] Lp ℂ q ν) {e : ι → H} (he : Orthonormal ℂ e) (u : ι → Y) :
    eLpNorm (fun m ↦ ∑ j, (T (e j) m) • u j) q ν ≤
      ENNReal.ofReal (‖T‖ * Real.sqrt (∑ j, ‖u j‖ ^ 2)) :=
  eLpNorm_sum_smul_hilbert_of_scalar_bound hq
    (fun j ↦ Lp.aestronglyMeasurable (T (e j))) (norm_nonneg T) (eLpNorm_sum_mul_apply_le T he) u

/-- Membership in `MemLp Y q ν` for a finite Hilbert-valued combination (`2 ≤ q ≤ ∞`). -/
theorem memLp_sum_apply_smul_hilbert [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)]
    (T : H →L[ℂ] Lp ℂ q ν) {e : ι → H} (he : Orthonormal ℂ e) (u : ι → Y) :
    MemLp (fun m ↦ ∑ j, (T (e j) m) • u j) q ν :=
  (eLpNorm_sum_apply_smul_hilbert_le hq T he u).trans_lt ENNReal.ofReal_lt_top

section SchattenTwoBridge

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def schattenTwoToL2 {s : Type*} (b : HilbertBasis s ℂ K) :
    SchattenEnd ℂ K 2 one_le_two →ₗᵢ[ℂ] ℓ²(s, K) :=
  have hmem (A : SchattenEnd ℂ K 2 one_le_two) :
      Memℓp (fun k ↦ A.toContinuousLinearMap (b k)) 2 :=
    (A.toContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_memℓp b).1
      ((OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).1
        (by simpa only [OperatorIdealFamily.schatten_two] using A.mem_finiteSubmodule))
  { toFun A := ⟨fun k ↦ A.toContinuousLinearMap (b k), hmem A⟩
    map_add' _ _ := by ext k; rfl
    map_smul' _ _ := by ext k; rfl
    norm_map' A := by
      let f : ℓ²(s, K) := ⟨fun k ↦ A.toContinuousLinearMap (b k), hmem A⟩
      change ‖f‖ = ‖A‖
      rw [← b.hilbertSchmidtNorm_columnOperator f, b.columnOperator_mk _ f.2,
        ← SchattenSpace.norm_two_eq_hilbertSchmidtNorm A] }

private lemma eLpNorm_sum_smul_schattenTwo_of_scalar_bound
    {q : ℝ≥0∞} (hq : 2 ≤ q) {f : ι → M → ℂ} (hf_meas : ∀ j, AEStronglyMeasurable (f j) ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ c : ι → ℂ,
      eLpNorm (fun m ↦ ∑ j, c j * f j m) q ν ≤ ENNReal.ofReal (C * Real.sqrt (∑ j, ‖c j‖ ^ 2)))
    (y : ι → SchattenEnd ℂ K 2 one_le_two) :
    eLpNorm (fun m ↦ ∑ j, f j m • y j) q ν ≤
      ENNReal.ofReal (C * Real.sqrt (∑ j, ‖y j‖ ^ 2)) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ K
  let Φ := schattenTwoToL2 b
  rw [eLpNorm_congr_norm_ae
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hf_meas j).smul_const (y j))
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hf_meas j).smul_const (Φ (y j)))
    (.of_forall fun m ↦ by rw [← Φ.norm_map (∑ j, f j m • y j), map_sum]; rfl)]
  simpa only [Φ.norm_map] using
    eLpNorm_sum_smul_hilbert_of_scalar_bound hq hf_meas hC hf (fun j ↦ Φ (y j))

/-- **`S^2`-target `L^q` tensorization (`2 ≤ q ≤ ∞`)** without separability assumptions on `H`
or `K`. -/
theorem eLpNorm_sum_smul_schattenTwo_le {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)]
    (T : H →L[ℂ] Lp ℂ q ν) {e : ι → H} (he : Orthonormal ℂ e)
    (y : ι → SchattenEnd ℂ K 2 one_le_two) :
    eLpNorm (fun m ↦ ∑ j, (T (e j) m) • y j) q ν ≤
      ENNReal.ofReal (‖T‖ * Real.sqrt (∑ j, ‖y j‖ ^ 2)) :=
  eLpNorm_sum_smul_schattenTwo_of_scalar_bound hq
    (fun j ↦ Lp.aestronglyMeasurable (T (e j))) (norm_nonneg T) (eLpNorm_sum_mul_apply_le T he) y

/-- Exact circular complex Gaussian second moment in `S^2(K)`:
`complexGaussianSecondMoment y = √(∑ j, ‖y j‖^2)`. -/
theorem complexGaussianSecondMoment_schattenTwo (y : ι → SchattenEnd ℂ K 2 one_le_two) :
    complexGaussianSecondMoment y = Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ K
  let Φ := schattenTwoToL2 b
  have hsq : complexGaussianSecondMoment y ^ 2 =
      complexGaussianSecondMoment (fun j ↦ Φ (y j)) ^ 2 := by
    rw [complexGaussianSecondMoment_sq, complexGaussianSecondMoment_sq]
    exact integral_congr_ae (.of_forall fun g ↦ by
      dsimp only; rw [← Φ.norm_map (∑ j, _ • y j), map_sum]; rfl)
  rw [(sq_eq_sq₀ (complexGaussianSecondMoment_nonneg _)
    (complexGaussianSecondMoment_nonneg _)).1 hsq, complexGaussianSecondMoment_innerProductSpace]
  simp only [Φ.norm_map]

end SchattenTwoBridge

end HilbertTensorization

/-! ### Section 2: Column and Row Square-Function `L^q` Factorization (`1 < a ≤ 2`, `2 ≤ q ≤ ∞`) -/

section SquareFunctionFactorization

variable {H K M ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [MeasurableSpace M] {ν : Measure M} [Fintype ι]

private def colBlockOp (A : ι → K →L[ℂ] K) :
    K →L[ℂ] PiLp 2 (fun _ : Fin (Fintype.card ι) ↦ K) :=
  let σ := (Fintype.equivFin ι).symm
  LinearMap.mkContinuous
    { toFun u := WithLp.toLp 2 (fun k ↦ A (σ k) u)
      map_add' _ _ := by ext k; simp
      map_smul' _ _ := by ext k; simp }
    (Real.sqrt (∑ k : Fin (Fintype.card ι), ‖A (σ k)‖ ^ 2)) fun u ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) two_ne_zero).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((A (σ k)).le_opNorm u) 2

variable [CompleteSpace K]

private lemma gauge_schatten_colSquare_eq_colBlockOp (p : ℝ) (hp : 1 ≤ p) (A : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge (colSquare A) =
      (OperatorIdealFamily.schatten ℂ p hp).gauge (colBlockOp A) := by
  have hmod : colSquare A = (colBlockOp A).modulus := by
    rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.1 (colSquare_nonneg A), ?_⟩
    rw [colSquare_comp_colSquare]
    ext u; refine ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
      FunLike.coe_sum, Finset.sum_apply, inner_sum, ← Equiv.sum_comp (Fintype.equivFin ι).symm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [hmod, gauge_schatten_modulus]

/-- Subadditivity of the Schatten `p`-gauge on discrete column square functions (`1 ≤ p`). -/
theorem gauge_schatten_colSquare_add_le (p : ℝ) (hp : 1 ≤ p) (A B : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge (colSquare (A + B)) ≤
      (OperatorIdealFamily.schatten ℂ p hp).gauge (colSquare A) +
        (OperatorIdealFamily.schatten ℂ p hp).gauge (colSquare B) := by
  rw [gauge_schatten_colSquare_eq_colBlockOp, gauge_schatten_colSquare_eq_colBlockOp,
    gauge_schatten_colSquare_eq_colBlockOp,
    show colBlockOp (A + B) = colBlockOp A + colBlockOp B by ext u k; rfl]
  exact (OperatorIdealFamily.schatten ℂ p hp).gauge_add_le _ _

/-- Subadditivity of the Schatten `p`-gauge on discrete row square functions (`1 ≤ p`). -/
theorem gauge_schatten_rowSquare_add_le (p : ℝ) (hp : 1 ≤ p) (A B : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge (rowSquare (A + B)) ≤
      (OperatorIdealFamily.schatten ℂ p hp).gauge (rowSquare A) +
        (OperatorIdealFamily.schatten ℂ p hp).gauge (rowSquare B) := by
  simp_rw [rowSquare_eq_colSquare_adjoint]
  rw [show (fun i ↦ ContinuousLinearMap.adjoint ((A + B) i)) =
      (fun i ↦ ContinuousLinearMap.adjoint (A i)) +
        fun i ↦ ContinuousLinearMap.adjoint (B i) by ext i u; simp]
  exact gauge_schatten_colSquare_add_le p hp _ _

/-- Triangle domination of the column square function by the sum of Schatten `p`-gauges. -/
theorem gauge_schatten_colSquare_le_sum (p : ℝ) (hp : 1 ≤ p) (A : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge (colSquare A) ≤
      ∑ i, (OperatorIdealFamily.schatten ℂ p hp).gauge (A i) := by
  classical
  let σ := (Fintype.equivFin ι).symm
  let ιK (k : Fin (Fintype.card ι)) : K →L[ℂ] PiLp 2 (fun _ : Fin (Fintype.card ι) ↦ K) :=
    LinearMap.mkContinuous
      { toFun v := WithLp.toLp 2 (Pi.single (M := fun _ ↦ K) k v)
        map_add' _ _ := by ext j; by_cases h : j = k <;> simp [h]
        map_smul' _ _ := by ext j; by_cases h : j = k <;> simp [h] }
      1 fun v ↦ by
        rw [one_mul, PiLp.norm_eq_of_L2, Finset.sum_eq_single k]
        · simp [Real.sqrt_sq (norm_nonneg v)]
        · intro j _ hjk; change ‖Pi.single (M := fun _ ↦ K) k v j‖ ^ 2 = 0
          rw [Pi.single_eq_of_ne (M := fun _ ↦ K) hjk, norm_zero, zero_pow two_ne_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hsum_op : colBlockOp A = ∑ k : Fin (Fintype.card ι), (ιK k).comp (A (σ k)) := by
    ext u j; change A (σ j) u = _
    rw [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply j Finset.univ
      (fun k ↦ ((ιK k).comp (A (σ k)) u).ofLp), Finset.sum_eq_single j]
    · change A (σ j) u = Pi.single (M := fun _ ↦ K) j (A (σ j) u) j; simp
    · intro k _ hkj; change Pi.single (M := fun _ ↦ K) k (A (σ k) u) j = 0
      exact Pi.single_eq_of_ne (M := fun _ ↦ K) hkj.symm _
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [gauge_schatten_colSquare_eq_colBlockOp, hsum_op]
  have hsum (s : Finset (Fin (Fintype.card ι))) :
      (OperatorIdealFamily.schatten ℂ p hp).gauge (∑ k ∈ s, (ιK k).comp (A (σ k))) ≤
        ∑ k ∈ s, (OperatorIdealFamily.schatten ℂ p hp).gauge ((ιK k).comp (A (σ k))) := by
    induction s using Finset.induction_on with
    | empty => simp [← OperatorIdealFamily.operatorGauge_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ((OperatorIdealFamily.schatten ℂ p hp).gauge_add_le _ _).trans (add_le_add le_rfl ih)
  refine (hsum Finset.univ).trans ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_le_sum fun k _ ↦
    ((OperatorIdealFamily.schatten ℂ p hp).gauge_comp_left_le (ιK k) (A (σ k))).trans
      (mul_le_of_le_one_left' ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ zero_le_one _)

/-- Triangle domination of the row square function by the sum of Schatten `p`-gauges. -/
theorem gauge_schatten_rowSquare_le_sum (p : ℝ) (hp : 1 ≤ p) (A : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge (rowSquare A) ≤
      ∑ i, (OperatorIdealFamily.schatten ℂ p hp).gauge (A i) := by
  rw [rowSquare_eq_colSquare_adjoint]
  exact (gauge_schatten_colSquare_le_sum p hp _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ gauge_schatten_adjoint p hp (A i))

private lemma toContinuousLinearMap_sum_smul {p : ℝ} {hp : 1 ≤ p}
    (c : ι → ℂ) (x : ι → SchattenEnd ℂ K p hp) :
    (∑ j, c j • x j).toContinuousLinearMap = ∑ j, c j • (x j).toContinuousLinearMap := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, OperatorGauge.Carrier.toContinuousLinearMap_add,
    OperatorGauge.Carrier.toContinuousLinearMap_smul, ih]

private lemma eLpNorm_sum_smul_colSquare_of_scalar_bound
    {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2) {q : ℝ≥0∞} (hq : 2 ≤ q)
    {f : ι → M → ℂ} (hf_meas : ∀ j, AEStronglyMeasurable (f j) ν) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ c : ι → ℂ,
      eLpNorm (fun m ↦ ∑ j, c j * f j m) q ν ≤ ENNReal.ofReal (C * Real.sqrt (∑ j, ‖c j‖ ^ 2)))
    (x : ι → SchattenEnd ℂ K a ha1.le) :
    eLpNorm (fun m ↦ ∑ j, f j m • x j) q ν ≤
      ENNReal.ofReal (C * ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
        (colSquare fun j ↦ (x j).toContinuousLinearMap)).toReal) := by
  rcases eq_or_lt_of_le ha2 with rfl | ha_lt
  · obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ K
    let σ := (Fintype.equivFin ι).symm
    have hE : (colBlockOp fun i ↦ (x i).toContinuousLinearMap).hilbertSchmidtEnergy b =
        ∑ i, (x i).toContinuousLinearMap.hilbertSchmidtEnergy b := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      simp_rw [show ∀ k : s, ‖colBlockOp (fun i ↦ (x i).toContinuousLinearMap) (b k)‖ₑ ^ 2 =
          ∑' j : Fin (Fintype.card ι), ‖(x (σ j)).toContinuousLinearMap (b k)‖ₑ ^ 2 from fun k ↦ by
        rw [tsum_fintype, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl]
      rw [tsum_comm, tsum_fintype, ← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun j _ ↦ (ContinuousLinearMap.hilbertSchmidtEnergy_def _ b).symm
    have hxi (i : ι) : (x i).toContinuousLinearMap.hilbertSchmidtEnergy b =
        ENNReal.ofReal (‖x i‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, SchattenSpace.enorm_eq_gauge,
        congrArg (fun Φ : OperatorIdealFamily ℂ ↦ Φ.gauge _)
          (OperatorIdealFamily.schatten_two (𝕜 := ℂ)),
        OperatorIdealFamily.gauge_hilbertSchmidt _ b, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have htwo : ((OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
          (colSquare fun i ↦ (x i).toContinuousLinearMap)).toReal =
        Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
      rw [gauge_schatten_colSquare_eq_colBlockOp,
        congrArg (fun Φ : OperatorIdealFamily ℂ ↦ Φ.gauge _)
          (OperatorIdealFamily.schatten_two (𝕜 := ℂ)),
        OperatorIdealFamily.gauge_hilbertSchmidt _ b, hE]
      simp_rw [hxi, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_eq_rpow]
    rw [htwo]; exact eLpNorm_sum_smul_schattenTwo_of_scalar_bound hq hf_meas hC hf x
  · by_cases hι : IsEmpty ι
    · simp [Finset.univ_eq_empty]
    · classical
      have hq1 : 1 ≤ q := le_trans one_le_two hq
      have h2ma : 0 < 2 - a := by linarith
      have hcard_pos : (0 : ℝ) < Fintype.card ι :=
        Nat.cast_pos.2 (Fintype.card_pos_iff.2 (not_isEmpty_iff.1 hι))
      let Φ : (ι → K →L[ℂ] K) → ℝ≥0∞ :=
        fun A ↦ (OperatorIdealFamily.schatten ℂ a ha1.le).gauge (colSquare A)
      have hΦ_lt (z : ι → SchattenEnd ℂ K a ha1.le) :
          Φ (fun j ↦ (z j).toContinuousLinearMap) < ∞ :=
        (gauge_schatten_colSquare_le_sum a ha1.le _).trans_lt <|
          ENNReal.sum_lt_top.2 fun j _ ↦ by
            rw [← OperatorIdealFamily.operatorGauge_apply]; exact (z j).gauge_lt_top
      have hsingle (j : ι) (v : SchattenEnd ℂ K a ha1.le) :
          eLpNorm (fun m ↦ f j m • v) q ν ≤ ENNReal.ofReal (C * ‖v‖) := by
        have hfj := hf (Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ))
        rw [show (fun m ↦ ∑ i, Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) i * f i m) = f j by
            ext m; rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne hij]
            · intro hj; exact (hj (Finset.mem_univ j)).elim,
          show Real.sqrt (∑ i, ‖Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ) i‖ ^ 2) = 1 by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne hij]
            · intro hj; exact (hj (Finset.mem_univ j)).elim,
          mul_one] at hfj
        have hpt (m : M) : ‖f j m • v‖ₑ ≤ ‖(‖v‖ : ℝ) • f j m‖ₑ := by
          rw [eNorm_smul, eNorm_smul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            Real.norm_of_nonneg (norm_nonneg v), mul_comm]
        refine (eLpNorm_mono_eNorm ((hf_meas j).smul_const v) hpt).trans ?_
        change eLpNorm ((‖v‖ : ℝ) • f j) q ν ≤ _
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg v),
          ENNReal.ofReal_mul hC, mul_comm]
        exact mul_le_mul_left hfj _
      have hfin_bd (r' : ι → SchattenEnd ℂ K a ha1.le)
          (hr_fin : ∀ j,
            Module.Finite ℂ (LinearMap.range ((r' j).toContinuousLinearMap : K →ₗ[ℂ] K))) :
          eLpNorm (fun m ↦ ∑ j, f j m • r' j) q ν ≤
            ENNReal.ofReal (C * (Φ fun j ↦ (r' j).toContinuousLinearMap).toReal) := by
        set rad : ℝ := 2 * a / (2 - a)
        have hr1 : 1 ≤ rad := by dsimp only [rad]; rw [le_div_iff₀ h2ma]; linarith
        have har : 1 / a = 1 / 2 + 1 / rad := by
          dsimp only [rad]; field_simp [show a ≠ 0 by linarith, h2ma.ne']; ring
        obtain ⟨y, B, hy_fin, hB_fin, hfac, hy_norm, hB_norm⟩ :=
          exists_finiteRank_colSquare_factorization hr_fin ha1 ha_lt
        let y' : ι → SchattenEnd ℂ K 2 one_le_two := fun j ↦
          ⟨y j, mem_schatten_of_finiteRank 2 one_le_two (hy_fin j)⟩
        let B' : SchattenEnd ℂ K rad hr1 := ⟨B, mem_schatten_of_finiteRank rad hr1 hB_fin⟩
        set s := (Φ fun j ↦ (r' j).toContinuousLinearMap).toReal
        set cB := ((OperatorIdealFamily.schatten ℂ rad hr1).gauge B).toReal
        have hB_lt : (OperatorIdealFamily.schatten ℂ rad hr1).gauge B < ∞ := by
          simpa only [← OperatorIdealFamily.operatorGauge_apply] using B'.gauge_lt_top
        have hpt (m : M) : ‖∑ j, f j m • r' j‖ₑ ≤ ‖(cB : ℝ) • ∑ j, f j m • y' j‖ₑ := by
          have hcomp : (∑ j, f j m • r' j).toContinuousLinearMap =
              (∑ j, f j m • y' j).toContinuousLinearMap.comp B := by
            rw [toContinuousLinearMap_sum_smul, toContinuousLinearMap_sum_smul]; ext u
            simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
              ContinuousLinearMap.comp_apply]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hfac j]; rfl
          rw [SchattenSpace.enorm_eq_gauge, hcomp, eNorm_smul, ← ofReal_norm,
            Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB_lt.ne,
            SchattenSpace.enorm_eq_gauge, mul_comm]
          exact OperatorIdealFamily.gauge_schatten_comp_le one_le_two hr1 ha1.le har _ B
        have h1 : eLpNorm (fun m ↦ ∑ j, f j m • r' j) q ν ≤
            ENNReal.ofReal cB * eLpNorm (fun m ↦ ∑ j, f j m • y' j) q ν := by
          refine (eLpNorm_mono_eNorm
            (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hf_meas j).smul_const _)
            hpt).trans ?_
          change eLpNorm ((cB : ℝ) • fun m ↦ ∑ j, f j m • y' j) q ν ≤ _
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
        have hprod : cB * (C * Real.sqrt (∑ j, ‖y' j‖ ^ 2)) = C * s := by
          rw [show ∑ j, ‖y' j‖ ^ 2 = s ^ a by
              simpa only [SchattenSpace.norm_two_eq_hilbertSchmidtNorm] using hy_norm,
            hB_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul hs_nn]
          rcases eq_or_lt_of_le hs_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow (by positivity : a / rad ≠ 0)]; ring
          · rw [mul_left_comm, ← Real.rpow_add hpos,
              show a / rad + a * (1 / 2) = 1 by
                dsimp only [rad]; field_simp [show a ≠ 0 by linarith, h2ma.ne']; ring,
              Real.rpow_one]
        exact (h1.trans (mul_le_mul_right
          (eLpNorm_sum_smul_schattenTwo_of_scalar_bound hq hf_meas hC hf y') _)).trans_eq
          (by rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hprod])
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      set δ : ℝ := (ε : ℝ) / (2 * (C + 1) * Fintype.card ι)
      have hδ_pos : 0 < δ := by positivity
      choose r hr_fin hr_lt using fun j : ι ↦ (x j).exists_finiteRank_norm_sub_lt hδ_pos
      have htri1 : eLpNorm (fun m ↦ ∑ j, f j m • x j) q ν ≤
          eLpNorm (fun m ↦ ∑ j, f j m • r j) q ν +
            eLpNorm (fun m ↦ ∑ j, f j m • (x j - r j)) q ν := by
        rw [show (fun m ↦ ∑ j, f j m • x j) =
            (fun m ↦ ∑ j, f j m • r j) + fun m ↦ ∑ j, f j m • (x j - r j) by
          ext m; simp [Pi.add_apply, ← Finset.sum_add_distrib, ← smul_add]]
        exact eLpNorm_add_le hq1
      have hrem_bd : eLpNorm (fun m ↦ ∑ j, f j m • (x j - r j)) q ν ≤
          ENNReal.ofReal (C * ∑ j, ‖x j - r j‖) := by
        rw [show (fun m ↦ ∑ j, f j m • (x j - r j)) =
            ∑ j : ι, fun m ↦ f j m • (x j - r j) by ext m; simp]
        refine (eLpNorm_sum_le (p := q) (μ := ν) hq1).trans <|
          (Finset.sum_le_sum fun j _ ↦ hsingle j (x j - r j)).trans_eq ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hC (norm_nonneg _), Finset.mul_sum]
      have hΦ_diff : (Φ fun j ↦ (r j).toContinuousLinearMap).toReal ≤
          (Φ fun j ↦ (x j).toContinuousLinearMap).toReal + ∑ j, ‖x j - r j‖ := by
        have hreq : (fun j ↦ (r j).toContinuousLinearMap) =
            (fun j ↦ (x j).toContinuousLinearMap) +
              fun j ↦ (r j - x j).toContinuousLinearMap := by ext j u; simp
        have h3 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨(hΦ_lt x).ne, (hΦ_lt (fun j ↦ r j - x j)).ne⟩)
          (hreq ▸ gauge_schatten_colSquare_add_le a ha1.le
            (fun j ↦ (x j).toContinuousLinearMap) (fun j ↦ (r j - x j).toContinuousLinearMap))
        rw [ENNReal.toReal_add (hΦ_lt x).ne (hΦ_lt (fun j ↦ r j - x j)).ne] at h3
        have hsum_ne : ∀ j ∈ (Finset.univ : Finset ι),
            (OperatorIdealFamily.schatten ℂ a ha1.le).gauge
              (r j - x j).toContinuousLinearMap ≠ ∞ := fun j _ ↦ by
          rw [← OperatorIdealFamily.operatorGauge_apply]; exact (r j - x j).gauge_lt_top.ne
        have h4 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hsum_ne)
          (gauge_schatten_colSquare_le_sum a ha1.le (fun j ↦ (r j - x j).toContinuousLinearMap))
        rw [ENNReal.toReal_sum hsum_ne] at h4
        exact h3.trans (add_le_add le_rfl (h4.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [← SchattenSpace.norm_def, norm_sub_rev])))
      have hsum_δ : ∑ j : ι, ‖x j - r j‖ ≤ Fintype.card ι * δ :=
        (Finset.sum_le_sum fun j _ ↦ (hr_lt j).le).trans_eq (by simp)
      have h2Cδ : 2 * C * (∑ j : ι, ‖x j - r j‖) ≤ (ε : ℝ) :=
        calc 2 * C * (∑ j : ι, ‖x j - r j‖)
            ≤ 2 * C * (Fintype.card ι * δ) := by gcongr
          _ ≤ 2 * (C + 1) * Fintype.card ι * δ := by nlinarith [hδ_pos, hcard_pos]
          _ = (ε : ℝ) := by
              dsimp only [δ]; field_simp [show (2 * (C + 1) * Fintype.card ι : ℝ) ≠ 0 by positivity]
      calc eLpNorm (fun m ↦ ∑ j, f j m • x j) q ν
          ≤ ENNReal.ofReal (C * (Φ fun j ↦ (r j).toContinuousLinearMap).toReal) +
              ENNReal.ofReal (C * ∑ j, ‖x j - r j‖) :=
            htri1.trans (add_le_add (hfin_bd r hr_fin) hrem_bd)
        _ ≤ ENNReal.ofReal (C * (Φ fun j ↦ (x j).toContinuousLinearMap).toReal + (ε : ℝ)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hC ENNReal.toReal_nonneg)
              (mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
            exact ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = ENNReal.ofReal (C * (Φ fun j ↦ (x j).toContinuousLinearMap).toReal) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (mul_nonneg hC ENNReal.toReal_nonneg) hε_pos.le,
              ENNReal.ofReal_coe_nnreal]

private lemma eLpNorm_sum_smul_rowSquare_of_scalar_bound
    {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2) {q : ℝ≥0∞} (hq : 2 ≤ q)
    {f : ι → M → ℂ} (hf_meas : ∀ j, AEStronglyMeasurable (f j) ν) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ c : ι → ℂ,
      eLpNorm (fun m ↦ ∑ j, c j * f j m) q ν ≤ ENNReal.ofReal (C * Real.sqrt (∑ j, ‖c j‖ ^ 2)))
    (x : ι → SchattenEnd ℂ K a ha1.le) :
    eLpNorm (fun m ↦ ∑ j, f j m • x j) q ν ≤
      ENNReal.ofReal (C * ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
        (rowSquare fun j ↦ (x j).toContinuousLinearMap)).toReal) := by
  have hm1 : AEStronglyMeasurable (fun m ↦ ∑ j, f j m • x j) ν :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hf_meas j).smul_const (x j)
  have hf_star_meas (j : ι) : AEStronglyMeasurable (fun m ↦ star (f j m)) ν :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable (hf_meas j)
  have hm2 : AEStronglyMeasurable (fun m ↦ ∑ j, star (f j m) • (x j).adjoint) ν :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hf_star_meas j).smul_const (x j).adjoint
  rw [eLpNorm_congr_norm_ae hm1 hm2 (.of_forall fun m ↦ by
      rw [← ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
        SchattenSpace.enorm_eq_gauge, SchattenSpace.enorm_eq_gauge,
        toContinuousLinearMap_sum_smul, toContinuousLinearMap_sum_smul,
        ← gauge_schatten_adjoint a ha1.le]
      congr 1; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smulₛₗ, starRingEnd_apply, SchattenSpace.toContinuousLinearMap_adjoint]),
    rowSquare_eq_colSquare_adjoint]
  simpa only [SchattenSpace.toContinuousLinearMap_adjoint] using
    eLpNorm_sum_smul_colSquare_of_scalar_bound ha1 ha2 hq hf_star_meas hC
      (eLpNorm_sum_mul_star_of_scalar_bound hf_meas hf) (fun j ↦ (x j).adjoint)

private lemma eLpNorm_sum_smul_colSquare_add_rowSquare_of_scalar_bound
    {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2) {q : ℝ≥0∞} (hq : 2 ≤ q)
    {f : ι → M → ℂ} (hf_meas : ∀ j, AEStronglyMeasurable (f j) ν) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ c : ι → ℂ,
      eLpNorm (fun m ↦ ∑ j, c j * f j m) q ν ≤ ENNReal.ofReal (C * Real.sqrt (∑ j, ‖c j‖ ^ 2)))
    {x y z : ι → SchattenEnd ℂ K a ha1.le} (hxyz : ∀ j, x j = y j + z j) :
    eLpNorm (fun m ↦ ∑ j, f j m • x j) q ν ≤
      ENNReal.ofReal (C *
        (((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
            (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
          ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
            (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal)) := by
  rw [show (fun m ↦ ∑ j, f j m • x j) =
      (fun m ↦ ∑ j, f j m • y j) + fun m ↦ ∑ j, f j m • z j by
        ext m; simp [Pi.add_apply, ← Finset.sum_add_distrib, ← smul_add, hxyz],
    mul_add, ENNReal.ofReal_add (mul_nonneg hC ENNReal.toReal_nonneg)
      (mul_nonneg hC ENNReal.toReal_nonneg)]
  exact (eLpNorm_add_le (le_trans one_le_two hq)).trans
    (add_le_add (eLpNorm_sum_smul_colSquare_of_scalar_bound ha1 ha2 hq hf_meas hC hf y)
      (eLpNorm_sum_smul_rowSquare_of_scalar_bound ha1 ha2 hq hf_meas hC hf z))

/-- **Column square-function `L^q` factorization bound (`1 < a ≤ 2`, `2 ≤ q ≤ ∞`).** -/
theorem eLpNorm_sum_smul_le_colSquare {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {e : ι → H} (he : Orthonormal ℂ e) (x : ι → SchattenEnd ℂ K a ha1.le) :
    eLpNorm (fun m ↦ ∑ j, (T (e j) m) • x j) q ν ≤
      ENNReal.ofReal (‖T‖ * ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
        (colSquare fun j ↦ (x j).toContinuousLinearMap)).toReal) :=
  eLpNorm_sum_smul_colSquare_of_scalar_bound ha1 ha2 hq
    (fun j ↦ Lp.aestronglyMeasurable (T (e j))) (norm_nonneg T) (eLpNorm_sum_mul_apply_le T he) x

/-- **Row square-function `L^q` factorization bound (`1 < a ≤ 2`, `2 ≤ q ≤ ∞`).** -/
theorem eLpNorm_sum_smul_le_rowSquare {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {e : ι → H} (he : Orthonormal ℂ e) (x : ι → SchattenEnd ℂ K a ha1.le) :
    eLpNorm (fun m ↦ ∑ j, (T (e j) m) • x j) q ν ≤
      ENNReal.ofReal (‖T‖ * ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
        (rowSquare fun j ↦ (x j).toContinuousLinearMap)).toReal) :=
  eLpNorm_sum_smul_rowSquare_of_scalar_bound ha1 ha2 hq
    (fun j ↦ Lp.aestronglyMeasurable (T (e j))) (norm_nonneg T) (eLpNorm_sum_mul_apply_le T he) x

/-- **Column-plus-row decomposition `L^q` bound (`1 < a ≤ 2`, `2 ≤ q ≤ ∞`):** for every
decomposition `x j = y j + z j` in `SchattenEnd ℂ K a ha1.le`,
`‖∑ j, (T (e j)) • x j‖_{L^q} ≤ ‖T‖ * (‖colSquare y‖_{S^a} + ‖rowSquare z‖_{S^a})`. -/
theorem eLpNorm_sum_smul_le_colSquare_add_rowSquare {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {e : ι → H} (he : Orthonormal ℂ e) {x y z : ι → SchattenEnd ℂ K a ha1.le}
    (hxyz : ∀ j, x j = y j + z j) :
    eLpNorm (fun m ↦ ∑ j, (T (e j) m) • x j) q ν ≤
      ENNReal.ofReal (‖T‖ *
        (((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
            (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
          ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
            (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal)) :=
  eLpNorm_sum_smul_colSquare_add_rowSquare_of_scalar_bound ha1 ha2 hq
    (fun j ↦ Lp.aestronglyMeasurable (T (e j))) (norm_nonneg T) (eLpNorm_sum_mul_apply_le T he) hxyz

end SquareFunctionFactorization

/-! ### Section 3: Noncommutative Khintchine Upper Bound for `1 < a ≤ 2` -/

section NckLeTwoUpper

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype ι]

private lemma eLpNorm_sum_circGauss_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : ι → X) :
    eLpNorm (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ j, circGauss g j • x j) 2
        (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) =
      ENNReal.ofReal (complexGaussianSecondMoment x) := by
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  let v : ι × Fin 2 → X := fun p ↦
    if p.2 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) • x p.1 else (Complex.I / Real.sqrt 2) • x p.1
  have hsum_eq (g : EuclideanSpace ℝ (ι × Fin 2)) :
      (∑ j, circGauss g j • x j) = ∑ p : ι × Fin 2, g p • v p := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, circGauss_def]
    rw [← Complex.coe_smul (g (j, 0)), ← Complex.coe_smul (g (j, 1)), smul_smul, smul_smul,
      ← add_smul]
    congr 1; push_cast; ring
  have hint : Integrable
      (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ‖∑ j, circGauss g j • x j‖ ^ 2) μ := by
    simpa only [hsum_eq] using integrable_norm_sq_gaussianSum v
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (memLp_circGauss j 2 (by simp)).aestronglyMeasurable.smul_const (x j)),
    ENNReal.toReal_ofNat, ← Real.sqrt_sq (complexGaussianSecondMoment_nonneg x),
    ← show ∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ j, circGauss g j • x j‖ ^ 2 ∂μ =
        complexGaussianSecondMoment x ^ 2 by
      rw [complexGaussianSecondMoment_sq]
      exact integral_congr_ae (.of_forall fun g ↦ by simp only [circGauss_def]),
    Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1; refine lintegral_congr fun g ↦ ?_
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma eLpNorm_sum_mul_circGauss_le (c : ι → ℂ) :
    eLpNorm (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ j, c j * circGauss g j) 2
        (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ≤
      ENNReal.ofReal (1 * Real.sqrt (∑ j, ‖c j‖ ^ 2)) := by
  rw [show (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ ∑ j, c j * circGauss g j) =
      fun g ↦ ∑ j, circGauss g j • c j by ext g; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _,
    eLpNorm_sum_circGauss_eq c, complexGaussianSecondMoment_innerProductSpace, one_mul]

/-- **Column noncommutative Khintchine upper bound (`1 < a ≤ 2`):**
`complexGaussianSecondMoment x ≤ ‖colSquare x‖_{S^a}`. -/
theorem complexGaussianSecondMoment_le_colSquare {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    (x : ι → SchattenEnd ℂ K a ha1.le) :
    complexGaussianSecondMoment x ≤
      ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
        (colSquare fun j ↦ (x j).toContinuousLinearMap)).toReal := by
  have h := eLpNorm_sum_smul_colSquare_of_scalar_bound ha1 ha2 (q := 2) le_rfl
    (fun j ↦ (memLp_circGauss j 2 (by simp)).aestronglyMeasurable) zero_le_one
    eLpNorm_sum_mul_circGauss_le x
  rw [eLpNorm_sum_circGauss_eq x, one_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h

/-- **Row noncommutative Khintchine upper bound (`1 < a ≤ 2`):**
`complexGaussianSecondMoment x ≤ ‖rowSquare x‖_{S^a}`. -/
theorem complexGaussianSecondMoment_le_rowSquare {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    (x : ι → SchattenEnd ℂ K a ha1.le) :
    complexGaussianSecondMoment x ≤
      ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
        (rowSquare fun j ↦ (x j).toContinuousLinearMap)).toReal := by
  have h := eLpNorm_sum_smul_rowSquare_of_scalar_bound ha1 ha2 (q := 2) le_rfl
    (fun j ↦ (memLp_circGauss j 2 (by simp)).aestronglyMeasurable) zero_le_one
    eLpNorm_sum_mul_circGauss_le x
  rw [eLpNorm_sum_circGauss_eq x, one_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h

/-- **Full `1 < a ≤ 2` noncommutative Khintchine upper bound:** for every decomposition
`x j = y j + z j` in `SchattenEnd ℂ K a ha1.le`,
`complexGaussianSecondMoment x ≤ ‖colSquare y‖_{S^a} + ‖rowSquare z‖_{S^a}`. -/
theorem nck_le_two_upper {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    {x y z : ι → SchattenEnd ℂ K a ha1.le} (hxyz : ∀ j, x j = y j + z j) :
    complexGaussianSecondMoment x ≤
      ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
        ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal := by
  rw [show x = y + z from funext hxyz]
  exact (complexGaussianSecondMoment_add_le y z).trans
    (add_le_add (complexGaussianSecondMoment_le_colSquare ha1 ha2 y)
      (complexGaussianSecondMoment_le_rowSquare ha1 ha2 z))

end NckLeTwoUpper

/-! ### Section 4: Continuous Extension `GammaRadonifying H X →L[ℂ] Lp X q ν` -/

section GammaTensorExtension

variable {H X M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [MeasurableSpace M] {ν : Measure M}

private lemma memLp_rankOne {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν) (h : H) (x : X) :
    MemLp (fun m ↦ star ((T h) m) • x) q ν := by
  have hmeas : AEStronglyMeasurable (fun m ↦ star ((T h) m) • x) ν :=
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (T h))).smul_const x
  have hpt (m : M) : ‖star ((T h) m) • x‖ₑ ≤ ‖(‖x‖ : ℝ) • (T h) m‖ₑ := by
    rw [eNorm_smul, eNorm_smul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      norm_star, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
  exact (eLpNorm_mono_eNorm hmeas hpt).trans_lt <| by
    change eLpNorm ((‖x‖ : ℝ) • ⇑(T h)) q ν < ∞
    rw [eLpNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top (Lp.eLpNorm_lt_top (T h))

private def rankOneLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν) (h : H) (x : X) :
    Lp X q ν :=
  (memLp_rankOne T h x).toLp (fun m ↦ star ((T h) m) • x)

private lemma rankOneLp_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν) (h : H) (x : X) :
    (rankOneLp T h x : M → X) =ᵐ[ν] fun m ↦ star ((T h) m) • x :=
  MemLp.coeFn_toLp (memLp_rankOne T h x)

private def freeToGamma : ((H × X) →₀ ℂ) →ₗ[ℂ] GammaRadonifying H X :=
  Finsupp.linearCombination ℂ fun p : H × X ↦ GammaRadonifying.rankOne p.1 p.2

private def freeToLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν) :
    ((H × X) →₀ ℂ) →ₗ[ℂ] Lp X q ν :=
  Finsupp.linearCombination ℂ fun p : H × X ↦ rankOneLp T p.1 p.2

private lemma denseRange_freeToGamma : DenseRange (freeToGamma (H := H) (X := X)) := by
  rw [Metric.denseRange_iff]; intro S r hr
  obtain ⟨n, e, v, -, hlt⟩ := GammaRadonifying.exists_orthonormal_sum_norm_sub_lt S hr
  refine ⟨∑ i : Fin n, Finsupp.single (e i, v i) (1 : ℂ), ?_⟩
  rw [map_sum, dist_eq_norm, show (∑ i : Fin n, freeToGamma (H := H) (X := X)
      (Finsupp.single (e i, v i) 1)) = ∑ i : Fin n, GammaRadonifying.rankOne (e i) (v i) from
    Finset.sum_congr rfl fun i _ ↦ by simp [freeToGamma, Finsupp.linearCombination_single]]
  exact hlt

private lemma norm_freeToLp_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (e : Fin n → H) (x : Fin n → X), Orthonormal ℂ e →
      eLpNorm (fun m ↦ ∑ j, star (T (e j) m) • x j) q ν ≤
        ENNReal.ofReal (C * complexGaussianSecondMoment x))
    (z : (H × X) →₀ ℂ) :
    ‖freeToLp T z‖ ≤ C * ‖freeToGamma (H := H) (X := X) z‖ := by
  classical
  set s : Finset (H × X) := z.support
  set V : Submodule ℂ H := Submodule.span ℂ ((s.image Prod.fst : Finset H) : Set H)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  let b := stdOrthonormalBasis ℂ V
  let d := Module.finrank ℂ V
  let e : Fin d → H := fun i ↦ (b i : H)
  have he : Orthonormal ℂ e := ⟨fun i ↦ b.orthonormal.1 i, fun _ _ h ↦ b.orthonormal.2 h⟩
  let v : Fin d → X := fun i ↦ ∑ p ∈ s, (z p * star ⟪e i, p.1⟫_ℂ) • p.2
  have hp_exp (p : H × X) (hp : p ∈ s) : p.1 = ∑ i : Fin d, ⟪e i, p.1⟫_ℂ • e i := by
    have hmem : p.1 ∈ V :=
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem Prod.fst hp))
    simpa [e, b.repr_apply_apply] using congrArg Subtype.val (b.sum_repr ⟨p.1, hmem⟩).symm
  have hreord (c : Fin d → ℂ) :
      ∑ p ∈ s, ∑ i : Fin d, (c i * (z p * star ⟪e i, p.1⟫_ℂ)) • p.2 =
        ∑ i : Fin d, c i • v i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [v, Finset.smul_sum, smul_smul]
  have hgamma_eq : freeToGamma (H := H) (X := X) z =
      ∑ i : Fin d, GammaRadonifying.rankOne (e i) (v i) := by
    rw [freeToGamma, Finsupp.linearCombination_apply, Finsupp.sum]; ext u
    simp only [GammaRadonifying.sum_apply, GammaRadonifying.smul_apply,
      GammaRadonifying.rankOne_apply]
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (hreord fun i ↦ ⟪e i, u⟫_ℂ)
    conv_lhs => rw [hp_exp p hp, sum_inner]
    rw [Finset.sum_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, smul_smul]; congr 1
    change z p * (star ⟪e i, p.1⟫_ℂ * ⟪e i, u⟫_ℂ) = _; ring
  have hsum_r1 : (⇑(∑ i : Fin d, rankOneLp T (e i) (v i)) : M → X) =ᵐ[ν]
      fun m ↦ ∑ i : Fin d, star (T (e i) m) • v i := by
    filter_upwards [coeFn_lp_finset_sum Finset.univ (fun i ↦ rankOneLp T (e i) (v i)),
      (ae_ball_iff Finset.univ.countable_toSet).2 fun i _ ↦ rankOneLp_ae T (e i) (v i)] with m h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i hi ↦ h2 i hi
  have hlp_eq : freeToLp T z = ∑ i : Fin d, rankOneLp T (e i) (v i) := by
    rw [freeToLp, Finsupp.linearCombination_apply, Finsupp.sum]
    have hlhs : (⇑(∑ p ∈ s, z p • rankOneLp T p.1 p.2) : M → X) =ᵐ[ν]
        fun m ↦ ∑ p ∈ s, z p • (star (T p.1 m) • p.2) := by
      filter_upwards [coeFn_lp_sum_smul s z (fun p ↦ rankOneLp T p.1 p.2),
        (ae_ball_iff s.countable_toSet).2 fun p _ ↦ rankOneLp_ae T p.1 p.2] with m h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun p hp ↦ by rw [h2 p hp]
    have hTp_all : ∀ᵐ m ∂ν, ∀ p ∈ s, T p.1 m = ∑ i : Fin d, ⟪e i, p.1⟫_ℂ * T (e i) m :=
      (ae_ball_iff s.countable_toSet).2 fun p hp ↦ by
        have hmap : T p.1 = ∑ i : Fin d, ⟪e i, p.1⟫_ℂ • T (e i) := by
          conv_lhs => rw [hp_exp p hp]
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul T _ _
        exact hmap ▸ coeFn_lp_sum_smul Finset.univ (fun i ↦ ⟪e i, p.1⟫_ℂ) (fun i ↦ T (e i))
    apply Lp.ext
    filter_upwards [hlhs, hTp_all, hsum_r1] with m hm_lhs hm_T hm_rhs
    rw [hm_lhs, hm_rhs]
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (hreord fun i ↦ star (T (e i) m))
    rw [hm_T p hp, star_sum, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, smul_smul]; congr 1; ring
  rw [hgamma_eq, GammaRadonifying.norm_sum_rankOne_orthonormal he v, hlp_eq, Lp.norm_def,
    eLpNorm_congr_ae hsum_r1]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound d e v he)
  rwa [ENNReal.toReal_ofReal (mul_nonneg hC (complexGaussianSecondMoment_nonneg v))] at h2

section CompleteTarget

variable [CompleteSpace X]

/-- **Abstract `γ`-tensor continuous linear extension.** For `T : H →L[ℂ] Lp ℂ q ν` (`1 ≤ q ≤ ∞`),
`gammaTensor T` is the canonical `LinearMap.extendOfNorm` extension
`GammaRadonifying H X →L[ℂ] Lp X q ν` of the rank-one assignment
`GammaRadonifying.rankOne h x ↦ (m ↦ star ((T h) m) • x)` (conjugate-linear in `h` and `ℂ`-linear
in `x`, matching `GammaRadonifying.rankOne h x u = ⟪h, u⟫_ℂ • x`). -/
def gammaTensor {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν) :
    GammaRadonifying H X →L[ℂ] Lp X q ν :=
  (freeToLp (X := X) T).extendOfNorm (freeToGamma (H := H) (X := X))

/-- Action of `gammaTensor` on rank-one operators under an orthonormal-sum bound. -/
theorem gammaTensor_rankOne {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (e : Fin n → H) (x : Fin n → X), Orthonormal ℂ e →
      eLpNorm (fun m ↦ ∑ j, star (T (e j) m) • x j) q ν ≤
        ENNReal.ofReal (C * complexGaussianSecondMoment x))
    (h : H) (x : X) :
    (gammaTensor T (GammaRadonifying.rankOne h x) : M → X) =ᵐ[ν]
      fun m ↦ star ((T h) m) • x := by
  have heq : gammaTensor T (GammaRadonifying.rankOne h x) = rankOneLp T h x := by
    simpa only [gammaTensor, freeToGamma, freeToLp, Finsupp.linearCombination_single, one_smul]
      using LinearMap.extendOfNorm_eq (f := freeToLp (X := X) T)
        (e := freeToGamma (H := H) (X := X)) denseRange_freeToGamma
        ⟨C, norm_freeToLp_le T hC hbound⟩ (Finsupp.single (h, x) (1 : ℂ))
  rw [heq]; exact rankOneLp_ae T h x

/-- Operator-norm bound `‖gammaTensor T‖ ≤ C` under an orthonormal-sum bound with constant `C`. -/
theorem norm_gammaTensor_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (e : Fin n → H) (x : Fin n → X), Orthonormal ℂ e →
      eLpNorm (fun m ↦ ∑ j, star (T (e j) m) • x j) q ν ≤
        ENNReal.ofReal (C * complexGaussianSecondMoment x)) :
    ‖gammaTensor (X := X) T‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le denseRange_freeToGamma hC (norm_freeToLp_le T hC hbound)

/-- Uniqueness of `gammaTensor`: any continuous `ℂ`-linear map agreeing a.e. with
`m ↦ star ((T h) m) • x` on every rank-one operator equals `gammaTensor T`. -/
theorem gammaTensor_unique {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (e : Fin n → H) (x : Fin n → X), Orthonormal ℂ e →
      eLpNorm (fun m ↦ ∑ j, star (T (e j) m) • x j) q ν ≤
        ENNReal.ofReal (C * complexGaussianSecondMoment x))
    (Φ : GammaRadonifying H X →L[ℂ] Lp X q ν)
    (hΦ : ∀ h x, (Φ (GammaRadonifying.rankOne h x) : M → X) =ᵐ[ν] fun m ↦ star ((T h) m) • x) :
    Φ = gammaTensor T := by
  symm
  refine LinearMap.extendOfNorm_unique denseRange_freeToGamma C (norm_freeToLp_le T hC hbound) Φ
    (Finsupp.lhom_ext' fun ⟨h, x⟩ ↦ LinearMap.ext_ring ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ContinuousLinearMap.coe_coe,
    freeToGamma, freeToLp, Finsupp.linearCombination_single, one_smul]
  exact Lp.ext ((hΦ h x).trans (rankOneLp_ae T h x).symm)

/-- Existential form of the abstract `γ`-tensor continuous linear extension. -/
theorem exists_gammaTensor_of_orthonormal_bound {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (e : Fin n → H) (x : Fin n → X), Orthonormal ℂ e →
      eLpNorm (fun m ↦ ∑ j, star (T (e j) m) • x j) q ν ≤
        ENNReal.ofReal (C * complexGaussianSecondMoment x)) :
    ∃ Φ : GammaRadonifying H X →L[ℂ] Lp X q ν,
      (∀ h x, (Φ (GammaRadonifying.rankOne h x) : M → X) =ᵐ[ν] fun m ↦ star ((T h) m) • x) ∧
      ‖Φ‖ ≤ C :=
  ⟨gammaTensor T, gammaTensor_rankOne T hC hbound, norm_gammaTensor_le T hC hbound⟩

end CompleteTarget

section HilbertOutputSpecializations

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Unconditional Hilbert-output factorization for `S^2(K)` (`2 ≤ q ≤ ∞`):**
every bounded linear operator `T : H →L[ℂ] Lp ℂ q ν` extends uniquely to a bounded linear
operator `GammaRadonifying H (SchattenEnd ℂ K 2 one_le_two) →L[ℂ]`
`Lp (SchattenEnd ℂ K 2 one_le_two) q ν` of norm at most `‖T‖` acting on rank-one operators by
`rankOne h x ↦ (m ↦ star ((T h) m) • x)`. -/
theorem hilbertOutputFactorization_two {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)]
    (T : H →L[ℂ] Lp ℂ q ν) :
    ∃ Φ : GammaRadonifying H (SchattenEnd ℂ K 2 one_le_two) →L[ℂ]
        Lp (SchattenEnd ℂ K 2 one_le_two) q ν,
      (∀ h x, (Φ (GammaRadonifying.rankOne h x) : M → SchattenEnd ℂ K 2 one_le_two) =ᵐ[ν]
        fun m ↦ star ((T h) m) • x) ∧
      ‖Φ‖ ≤ ‖T‖ :=
  exists_gammaTensor_of_orthonormal_bound T (norm_nonneg T) fun _ e x he ↦ by
    rw [complexGaussianSecondMoment_schattenTwo]
    exact eLpNorm_sum_smul_schattenTwo_of_scalar_bound hq
      (fun j ↦ Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (T (e j))))
      (norm_nonneg T)
      (eLpNorm_sum_mul_star_of_scalar_bound (fun j ↦ Lp.aestronglyMeasurable (T (e j)))
        (eLpNorm_sum_mul_apply_le T he)) x

/-- **Hilbert-output factorization for `1 < a ≤ 2` and `2 ≤ q ≤ ∞`** conditional on the
`1 < a ≤ 2` noncommutative Khintchine lower bound with constant `C_a ≥ 0`:
every bounded linear operator `T : H →L[ℂ] Lp ℂ q ν` extends to a bounded linear operator
`GammaRadonifying H (SchattenEnd ℂ K a ha1.le) →L[ℂ] Lp (SchattenEnd ℂ K a ha1.le) q ν`
of norm at most `C_a * ‖T‖`. -/
theorem hilbertOutputFactorization_of_nck_le_two {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)] (T : H →L[ℂ] Lp ℂ q ν)
    {C_a : ℝ} (hC_a : 0 ≤ C_a)
    (hnck : ∀ (n : ℕ) (x : Fin n → SchattenEnd ℂ K a ha1.le) {ε : ℝ}, 0 < ε →
      ∃ y z : Fin n → SchattenEnd ℂ K a ha1.le,
        (∀ j, x j = y j + z j) ∧
        ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
            (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
          ((OperatorIdealFamily.schatten ℂ a ha1.le).gauge
            (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal ≤
          C_a * complexGaussianSecondMoment x + ε) :
    ∃ Φ : GammaRadonifying H (SchattenEnd ℂ K a ha1.le) →L[ℂ]
        Lp (SchattenEnd ℂ K a ha1.le) q ν,
      (∀ h x, (Φ (GammaRadonifying.rankOne h x) : M → SchattenEnd ℂ K a ha1.le) =ᵐ[ν]
        fun m ↦ star ((T h) m) • x) ∧
      ‖Φ‖ ≤ C_a * ‖T‖ := by
  refine exists_gammaTensor_of_orthonormal_bound T (mul_nonneg hC_a (norm_nonneg T))
    fun n e x he ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  set δ : ℝ := (ε : ℝ) / (‖T‖ + 1)
  obtain ⟨y, z, hxyz, hbd⟩ := hnck n x (by positivity : 0 < δ)
  have hTδ : ‖T‖ * δ ≤ (ε : ℝ) := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < ‖T‖ + 1)]
    nlinarith [norm_nonneg T]
  have h1 := eLpNorm_sum_smul_colSquare_add_rowSquare_of_scalar_bound ha1 ha2 hq
    (fun j ↦ Complex.conjCLE.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (T (e j))))
    (norm_nonneg T)
    (eLpNorm_sum_mul_star_of_scalar_bound (fun j ↦ Lp.aestronglyMeasurable (T (e j)))
      (eLpNorm_sum_mul_apply_le T he)) hxyz
  calc eLpNorm (fun m ↦ ∑ j, star (T (e j) m) • x j) q ν
      ≤ ENNReal.ofReal (‖T‖ * (C_a * complexGaussianSecondMoment x + δ)) :=
        h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbd (norm_nonneg T)))
    _ ≤ ENNReal.ofReal (C_a * ‖T‖ * complexGaussianSecondMoment x + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (C_a * ‖T‖ * complexGaussianSecondMoment x) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add
            (mul_nonneg (mul_nonneg hC_a (norm_nonneg T)) (complexGaussianSecondMoment_nonneg x))
            hε_pos.le,
          ENNReal.ofReal_coe_nnreal]

end HilbertOutputSpecializations

end GammaTensorExtension

end TauCeti
