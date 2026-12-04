module

public import PaperLib.Analysis.Polynomial.BivariateSublevelBase

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Pointwise Sublevel Set Measure Estimates for Homogeneous Binary Forms

This module builds on `PaperLib.Analysis.Polynomial.BivariateSublevelBase` to prove sharp
pointwise sublevel set measure estimates on `[-1, 1]²` for real homogeneous binary forms
$P(s, t) = \sum_{k=0}^d f_k s^{d-k} t^k$ (`AlgebraicGeometry.evalBinaryForm d f s t`).

## Main declarations

- `Polynomial.volume_sublevel_of_clustered_pairing`: explicit clustered-Farkas sublevel reduction
  from unit linear factorizations with inter-cluster separation `D₀`.
- `Polynomial.volume_sublevel_binaryForm_wellCurved`: well-curved sublevel estimate
  $O_P(\delta^{2/d} \max(1, \log(1/\delta)))$ when `2 * maxComplexRootMult d f ≤ d`.
- `Polynomial.volume_sublevel_binaryForm_highMult`: flat/high-multiplicity sublevel estimate
  $O_P(\delta^{1/m})$ when `d < 2 * maxComplexRootMult d f`.
- `Polynomial.volume_sublevel_linear_form_mul_max_rpow`: global sublevel set bound on `ℝ²` for
  $\|a s + b t\|^m \max(|s|, |t|)^{d - m} \le \delta$ when `1 ≤ m` and `2 * m < d`.
- `Polynomial.volume_sublevel_binaryForm_strictlyWellCurved`: log-free sublevel estimate
  $O_P(\delta^{2/d})$ when `2 * maxComplexRootMult d f < d`.
-/

public section

open scoped BigOperators Matrix Polynomial ComplexConjugate
open MeasureTheory Set

namespace Polynomial

/-! ### Section 1: Clustered Pairing Sublevel Reduction -/

section ClusteredReduction

private lemma exists_pair_le_of_prod_le {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i)
    {g : ι → ℝ} {t : ℝ} (ht : 0 < t)
    (hprod : ∏ i ∈ s, g i ^ w i ≤ t) :
    ∃ i ∈ s, 0 < w i ∧ g i ≤ t ^ (1 / ∑ j ∈ s, w j) := by
  by_contra hno
  push Not at hno
  let W := ∑ j ∈ s, w j
  have hlt_all : ∀ i ∈ s, 0 < w i → (t ^ (1 / W)) ^ w i < g i ^ w i := fun i hi hpos ↦
    Real.rpow_lt_rpow (by positivity) (hno i hi hpos) hpos
  have hle : ∀ i ∈ s, (t ^ (1 / W)) ^ w i ≤ g i ^ w i := fun i hi ↦ by
    rcases eq_or_lt_of_le (hw i hi) with h0 | hpos
    · simp [← h0]
    · exact (hlt_all i hi hpos).le
  obtain ⟨i₀, hi₀, hw₀⟩ : ∃ i ∈ s, 0 < w i := by
    by_contra hall; push Not at hall
    have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hw i hi)
    linarith
  have hgt : ∏ i ∈ s, (t ^ (1 / W)) ^ w i < ∏ i ∈ s, g i ^ w i := by
    classical
    rw [← Finset.mul_prod_erase s _ hi₀, ← Finset.mul_prod_erase s _ hi₀]
    have hrest_pos : 0 < ∏ i ∈ s.erase i₀, (t ^ (1 / W)) ^ w i :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ht _) _
    have hrest_le : ∏ i ∈ s.erase i₀, (t ^ (1 / W)) ^ w i ≤ ∏ i ∈ s.erase i₀, g i ^ w i :=
      Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (Real.rpow_nonneg ht.le _) _)
        (fun i hi ↦ hle i (Finset.mem_of_mem_erase hi))
    have hi0_lt : (t ^ (1 / W)) ^ w i₀ < g i₀ ^ w i₀ := hlt_all i₀ hi₀ hw₀
    have hi0_pos : 0 < g i₀ ^ w i₀ :=
      lt_trans (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ht _) _) hi0_lt
    calc (t ^ (1 / W)) ^ w i₀ * ∏ i ∈ s.erase i₀, (t ^ (1 / W)) ^ w i
        < g i₀ ^ w i₀ * ∏ i ∈ s.erase i₀, (t ^ (1 / W)) ^ w i :=
          mul_lt_mul_of_pos_right hi0_lt hrest_pos
      _ ≤ g i₀ ^ w i₀ * ∏ i ∈ s.erase i₀, g i ^ w i :=
          mul_le_mul_of_nonneg_left hrest_le hi0_pos.le
  have hpow : ∏ i ∈ s, (t ^ (1 / W)) ^ w i = t := by
    simp_rw [← Real.rpow_mul ht.le]
    rw [← Real.rpow_sum_of_pos ht]
    have hexp : ∑ i ∈ s, 1 / W * w i = 1 := by
      rw [← Finset.mul_sum, one_div_mul_cancel hW.ne']
    rw [hexp, Real.rpow_one]
  linarith

private lemma logPlus_div_rpow_le {d : ℕ} (hd : 1 ≤ d) {C_c δ : ℝ} (hc : 0 < C_c) (hδ : 0 < δ) :
    logPlus (4 / (δ / C_c) ^ ((2 : ℝ) / d)) ≤
      (1 + logPlus (4 * C_c ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) * logPlus (1 / δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d : (0 : ℝ) < 2 / (d : ℝ) := by positivity
  let A : ℝ := 4 * C_c ^ ((2 : ℝ) / d)
  have hApos : 0 < A := by positivity
  let δ' : ℝ := (δ / C_c) ^ ((2 : ℝ) / d)
  have hM2 : 4 / δ' = A * (1 / δ) ^ ((2 : ℝ) / d) := by
    simp only [δ', A, div_eq_mul_inv, Real.mul_rpow hδ.le (inv_nonneg.mpr hc.le),
      Real.inv_rpow hc.le, Real.inv_rpow hδ.le, one_mul]
    field_simp [Real.rpow_pos_of_pos hc _, Real.rpow_pos_of_pos hδ _]
  have hpow_log : logPlus ((1 / δ) ^ ((2 : ℝ) / d)) ≤ (2 / (d : ℝ) + 1) * logPlus (1 / δ) := by
    rw [logPlus_def]
    refine max_le ?_ ?_
    · have h1 := one_le_logPlus (1 / δ); nlinarith
    · rw [Real.log_rpow (one_div_pos.mpr hδ)]
      have h1 := log_le_logPlus (1 / δ)
      have h2 := one_le_logPlus (1 / δ); nlinarith
  have hlogA_nn : 1 ≤ 1 + logPlus A := by linarith [one_le_logPlus A]
  by_cases hA1 : 1 ≤ A
  · rw [hM2]
    calc logPlus (A * (1 / δ) ^ ((2 : ℝ) / d))
        ≤ (1 + Real.log A) * logPlus ((1 / δ) ^ ((2 : ℝ) / d)) :=
          logPlus_mul_le hA1 (Real.rpow_pos_of_pos (one_div_pos.mpr hδ) _)
      _ ≤ (1 + logPlus A) * ((2 / (d : ℝ) + 1) * logPlus (1 / δ)) :=
          mul_le_mul (by linarith [log_le_logPlus A]) hpow_log
            (logPlus_pos _).le (by linarith)
      _ = (1 + logPlus A) * (2 / (d : ℝ) + 1) * logPlus (1 / δ) := by ring
  · push Not at hA1
    have hle1 : 4 / δ' ≤ (1 / δ) ^ ((2 : ℝ) / d) := by
      rw [hM2]
      have : 0 < (1 / δ) ^ ((2 : ℝ) / d) := Real.rpow_pos_of_pos (one_div_pos.mpr hδ) _
      nlinarith
    calc logPlus (4 / δ')
        ≤ logPlus ((1 / δ) ^ ((2 : ℝ) / d)) :=
          logPlus_mono (div_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hδ hc) _)) hle1
      _ ≤ (2 / (d : ℝ) + 1) * logPlus (1 / δ) := hpow_log
      _ ≤ (1 + logPlus A) * ((2 / (d : ℝ) + 1) * logPlus (1 / δ)) := by
          have : 0 ≤ (2 / (d : ℝ) + 1) * logPlus (1 / δ) :=
            mul_nonneg (by positivity) (logPlus_pos _).le
          nlinarith
      _ = (1 + logPlus A) * (2 / (d : ℝ) + 1) * logPlus (1 / δ) := by ring

/-- Explicit sublevel set measure estimate for a degree-`d` real binary form admitting a unit
complex linear factorization with a symmetric inter-cluster Farkas pairing `α` and inter-cluster
determinant lower bound `D₀ > 0`. -/
theorem volume_sublevel_of_clustered_pairing {d : ℕ} (hd : 1 ≤ d)
    {c : ℂ} (hc : 0 < ‖c‖) {a b : Fin d → ℂ} (hnorm : ∀ i, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 = 1)
    {cls : Fin d → Fin d} {α : Fin d → Fin d → ℝ}
    (hα0 : ∀ i j, 0 ≤ α i j) (hαcls : ∀ i j, cls i = cls j → α i j = 0)
    (hαsym : ∀ i j, α i j = α j i) (hαrow : ∀ i, ∑ j, α i j = 1)
    {D₀ : ℝ} (hD₀ : 0 < D₀)
    (hsep : ∀ i j, cls i ≠ cls j → D₀ ≤ ‖a i * b j - a j * b i‖)
    {f : Fin (d + 1) → ℝ}
    (hfac : ∀ s t : ℝ, Complex.ofReal (AlgebraicGeometry.evalBinaryForm d f s t) =
      c * ∏ i : Fin d, (a i * (s : ℂ) + b i * (t : ℂ)))
    {δ : ℝ} (hδ : 0 < δ) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * (32 / D₀) *
        (1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
        (1 / ‖c‖) ^ ((2 : ℝ) / d) * δ ^ ((2 : ℝ) / d) * logPlus (1 / δ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ cls p.1 ≠ cls p.2
  have hsum_α : ∑ p ∈ pairs, α p.1 p.2 = (d : ℝ) := by
    have h1 : ∑ p ∈ pairs, α p.1 p.2 = ∑ p : Fin d × Fin d, α p.1 p.2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      exact hαcls p.1 p.2 hp
    rw [h1, Fintype.sum_prod_type]
    simp [hαrow]
  let δ' : ℝ := (δ / ‖c‖) ^ ((2 : ℝ) / d)
  have hδ'_pos : 0 < δ' := Real.rpow_pos_of_pos (div_pos hδ hc) _
  have hcov : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
      |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ⊆
      ⋃ ij ∈ pairs, {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        ‖a ij.1 * (p.1 : ℂ) + b ij.1 * (p.2 : ℂ)‖ *
          ‖a ij.2 * (p.1 : ℂ) + b ij.2 * (p.2 : ℂ)‖ ≤ δ'} := by
    intro p ⟨hp1, hp2, hP⟩
    let L : Fin d → ℝ := fun i ↦ ‖a i * (p.1 : ℂ) + b i * (p.2 : ℂ)‖
    have hPnorm : ‖c‖ * ∏ i : Fin d, L i = |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| := by
      have h := congrArg norm (hfac p.1 p.2)
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_prod] at h
      exact h.symm
    have hprodL : ∏ i : Fin d, L i ≤ δ / ‖c‖ :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm, hPnorm]; exact hP)
    by_cases hzero : ∃ ij ∈ pairs, L ij.1 * L ij.2 = 0
    · rcases hzero with ⟨ij, hij, h0⟩
      exact Set.mem_biUnion hij ⟨hp1, hp2, by simp only [L] at h0; linarith⟩
    · push Not at hzero
      have hprod_sq : ∏ ij ∈ pairs, (L ij.1 * L ij.2) ^ (α ij.1 ij.2 / 2) ≤ δ / ‖c‖ := by
        have heq : ∏ ij ∈ pairs, (L ij.1 * L ij.2) ^ (α ij.1 ij.2 / 2) = ∏ i : Fin d, L i := by
          have hmul : ∀ ij ∈ pairs, (L ij.1 * L ij.2) ^ (α ij.1 ij.2 / 2) =
              L ij.1 ^ (α ij.1 ij.2 / 2) * L ij.2 ^ (α ij.1 ij.2 / 2) := fun ij _ ↦
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
          rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib]
          have hsym_prod : ∏ ij ∈ pairs, L ij.2 ^ (α ij.1 ij.2 / 2) =
              ∏ ij ∈ pairs, L ij.1 ^ (α ij.1 ij.2 / 2) := by
            refine Finset.prod_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_ ?_
            · intro ij hij
              simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
              exact hij.symm
            · intro ij₁ _ ij₂ _ h
              exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · intro ij hij
              refine ⟨(ij.2, ij.1), ?_, by simp⟩
              simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
              exact hij.symm
            · intro ij _; rw [hαsym ij.1 ij.2]
          rw [hsym_prod, ← Finset.prod_mul_distrib]
          have hall_eq :
              ∏ ij ∈ pairs, (L ij.1 ^ (α ij.1 ij.2 / 2) * L ij.1 ^ (α ij.1 ij.2 / 2)) =
              ∏ ij : Fin d × Fin d, L ij.1 ^ α ij.1 ij.2 := by
            have h1 : ∀ ij ∈ pairs, L ij.1 ^ (α ij.1 ij.2 / 2) * L ij.1 ^ (α ij.1 ij.2 / 2) =
                L ij.1 ^ α ij.1 ij.2 := fun ij hij ↦ by
              have hpos : 0 < L ij.1 :=
                lt_of_le_of_ne (norm_nonneg _) (fun h ↦ hzero ij hij (by simp [← h]))
              rw [← Real.rpow_add hpos, add_halves]
            rw [Finset.prod_congr rfl h1]
            refine Finset.prod_subset (Finset.filter_subset _ _) fun ij _ hij ↦ ?_
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hij
            rw [hαcls ij.1 ij.2 hij, Real.rpow_zero]
          rw [hall_eq, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hLi : L i = 0
          · obtain ⟨j, hj⟩ : ∃ j, 0 < α i j := by
              by_contra hall; push Not at hall
              have : ∑ j, α i j = 0 :=
                Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hα0 i j)
              linarith [hαrow i]
            have hcls_ne : cls i ≠ cls j := fun h ↦ by linarith [hαcls i j h]
            exact absurd (by simp [hLi])
              (hzero (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcls_ne⟩))
          · have hpos : 0 < L i := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLi)
            rw [← Real.rpow_sum_of_pos hpos, hαrow i, Real.rpow_one]
        rw [heq]; exact hprodL
      have hW : ∑ ij ∈ pairs, α ij.1 ij.2 / 2 = (d : ℝ) / 2 := by
        rw [← Finset.sum_div, hsum_α]
      obtain ⟨ij, hij, _, hle⟩ := exists_pair_le_of_prod_le
        (fun ij _ ↦ div_nonneg (hα0 ij.1 ij.2) zero_le_two)
        (by rw [hW]; positivity) (div_pos hδ hc) hprod_sq
      rw [hW, one_div_div] at hle
      exact Set.mem_biUnion hij ⟨hp1, hp2, hle⟩
  have hnorm_sum : ∀ i : Fin d, ‖a i‖ + ‖b i‖ ≤ 2 := fun i ↦ by
    have h1 : ‖a i‖ ≤ 1 := by nlinarith [hnorm i, norm_nonneg (a i), norm_nonneg (b i)]
    have h2 : ‖b i‖ ≤ 1 := by nlinarith [hnorm i, norm_nonneg (a i), norm_nonneg (b i)]
    linarith
  have hpair_bound : ∀ ij ∈ pairs,
      volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        ‖a ij.1 * (p.1 : ℂ) + b ij.1 * (p.2 : ℂ)‖ *
          ‖a ij.2 * (p.1 : ℂ) + b ij.2 * (p.2 : ℂ)‖ ≤ δ'} ≤
      ENNReal.ofReal (32 / D₀ * (1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
        (1 / ‖c‖) ^ ((2 : ℝ) / d) * δ ^ ((2 : ℝ) / d) * logPlus (1 / δ)) := by
    intro ij hij
    have hcls : cls ij.1 ≠ cls ij.2 := (Finset.mem_filter.mp hij).2
    have hDlb : D₀ ≤ ‖a ij.1 * b ij.2 - a ij.2 * b ij.1‖ := hsep ij.1 ij.2 hcls
    have hDne : a ij.1 * b ij.2 - a ij.2 * b ij.1 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hD₀ hDlb)
    refine (volume_sublevel_two_linear_forms hDne hδ'_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    let Mij : ℝ := max 1 (max (‖a ij.1‖ + ‖b ij.1‖) (‖a ij.2‖ + ‖b ij.2‖))
    have hMij_le : Mij ≤ 2 := max_le (by norm_num) (max_le (hnorm_sum ij.1) (hnorm_sum ij.2))
    have hMij_pos : 0 < Mij := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hM2_le : Mij ^ 2 / δ' ≤ 4 / δ' :=
      div_le_div_of_nonneg_right (by nlinarith) hδ'_pos.le
    have hlog1 : logPlus (Mij ^ 2 / δ') ≤ logPlus (4 / δ') :=
      logPlus_mono (div_pos (sq_pos_of_pos hMij_pos) hδ'_pos) hM2_le
    have hlog2 := logPlus_div_rpow_le hd hc hδ
    have hdiv_le : 32 / ‖a ij.1 * b ij.2 - a ij.2 * b ij.1‖ ≤ 32 / D₀ :=
      div_le_div_of_nonneg_left (by norm_num) hD₀ hDlb
    have hδ'_eq : δ' = (1 / ‖c‖) ^ ((2 : ℝ) / d) * δ ^ ((2 : ℝ) / d) := by
      simp only [δ', div_eq_mul_inv, one_mul, Real.mul_rpow hδ.le (inv_nonneg.mpr hc.le)]
      ring
    have hstep1 : 32 / ‖a ij.1 * b ij.2 - a ij.2 * b ij.1‖ * δ' * logPlus (Mij ^ 2 / δ') ≤
        32 / D₀ * δ' * logPlus (4 / δ') :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdiv_le hδ'_pos.le) hlog1
        (logPlus_pos _).le (by positivity)
    have hstep2 : 32 / D₀ * δ' * logPlus (4 / δ') ≤
        32 / D₀ * δ' * ((1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
          logPlus (1 / δ)) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    calc 32 / ‖a ij.1 * b ij.2 - a ij.2 * b ij.1‖ * δ' * logPlus (Mij ^ 2 / δ')
        ≤ 32 / D₀ * δ' * ((1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
            logPlus (1 / δ)) := hstep1.trans hstep2
      _ = 32 / D₀ * (1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
            (1 / ‖c‖) ^ ((2 : ℝ) / d) * δ ^ ((2 : ℝ) / d) * logPlus (1 / δ) := by
          rw [hδ'_eq]; ring
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  let B : ℝ := 32 / D₀ * (1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
    (1 / ‖c‖) ^ ((2 : ℝ) / d) * δ ^ ((2 : ℝ) / d) * logPlus (1 / δ)
  have hB_nn : 0 ≤ B := by
    have : 0 < 1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d)) := by
      linarith [logPlus_pos (4 * ‖c‖ ^ ((2 : ℝ) / d))]
    have : 0 < logPlus (1 / δ) := logPlus_pos _
    positivity
  calc ∑ ij ∈ pairs, volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        ‖a ij.1 * (p.1 : ℂ) + b ij.1 * (p.2 : ℂ)‖ *
          ‖a ij.2 * (p.1 : ℂ) + b ij.2 * (p.2 : ℂ)‖ ≤ δ'}
      ≤ ∑ _ij ∈ pairs, ENNReal.ofReal B := Finset.sum_le_sum hpair_bound
    _ = (pairs.card : ENNReal) * ENNReal.ofReal B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((pairs.card : ℝ) * B) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * B) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hB_nn)
        have hcard : pairs.card ≤ d * d := by
          calc pairs.card ≤ (Finset.univ : Finset (Fin d × Fin d)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = d * d := by simp
        have hcardR : (pairs.card : ℝ) ≤ (d : ℝ) * (d : ℝ) := by exact_mod_cast hcard
        linarith [sq (d : ℝ)]
    _ = ENNReal.ofReal ((d : ℝ) ^ 2 * (32 / D₀) *
          (1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) *
          (1 / ‖c‖) ^ ((2 : ℝ) / d) * δ ^ ((2 : ℝ) / d) * logPlus (1 / δ)) := by
        congr 1; simp only [B]; ring

end ClusteredReduction

/-! ### Section 2: Pointwise Sublevel Set Estimates for Real Binary Forms -/

section BinaryFormSublevel

private lemma evalBinaryForm_ofReal_eq_prod {d : ℕ} {f : Fin (d + 1) → ℝ}
    {c : ℂ} {a b : Fin d → ℂ}
    (hfacC : ∀ s t : ℂ, AlgebraicGeometry.evalBinaryForm d (fun k ↦ (f k : ℂ)) s t =
      c * ∏ i : Fin d, (a i * s + b i * t))
    (s t : ℝ) :
    Complex.ofReal (AlgebraicGeometry.evalBinaryForm d f s t) =
      c * ∏ i : Fin d, (a i * (s : ℂ) + b i * (t : ℂ)) := by
  have hmap : Complex.ofReal (AlgebraicGeometry.evalBinaryForm d f s t) =
      AlgebraicGeometry.evalBinaryForm d (fun k ↦ (f k : ℂ)) (s : ℂ) (t : ℂ) := by
    simpa using AlgebraicGeometry.evalBinaryForm_map (algebraMap ℝ ℂ) d f s t
  rw [hmap, hfacC]

/-- **Well-curved binary form sublevel set estimate.** If `1 ≤ d`, `f : Fin (d + 1) → ℝ` is
nonzero, and every complex projective root of `f` has multiplicity at most `d / 2`
(`2 * maxComplexRootMult d f ≤ d`), then there exists `C > 0` such that for all `δ > 0`,
$$|\{(s, t) \in [-1, 1]^2 : |P(s, t)| \le \delta\}| \le C \delta^{2/d} \max(1, \log(1/\delta)).$$ -/
theorem volume_sublevel_binaryForm_wellCurved {d : ℕ} (hd : 1 ≤ d)
    (f : Fin (d + 1) → ℝ) (hf : f ≠ 0) (hm : 2 * maxComplexRootMult d f ≤ d) :
    ∃ C > 0, ∀ δ > 0,
      volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ≤
        ENNReal.ofReal (C * δ ^ ((2 : ℝ) / d) * max 1 (Real.log (1 / δ))) := by
  let fC : Fin (d + 1) → ℂ := fun k ↦ (f k : ℂ)
  have hfC : fC ≠ 0 := fun h ↦ hf (_root_.funext fun k ↦ Complex.ofReal_injective (congrFun h k))
  obtain ⟨c, a, b, hc_ne, hnorm, hfacC, hmult⟩ := exists_unit_linear_factorization fC hfC
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  obtain ⟨cls, hcls_iff, _⟩ := exists_canonical_root_classes a b hnorm
  have hcluster_le : ∀ r : Fin d,
      2 * (Finset.univ.filter fun i : Fin d ↦ cls i = r).card ≤ d := by
    intro r
    by_cases hne : (Finset.univ.filter fun i : Fin d ↦ cls i = r).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_cls : cls i₀ = r := (Finset.mem_filter.mp hi₀).2
      let u : ℂ := -b i₀
      let v : ℂ := a i₀
      have huv : (u, v) ≠ (0, 0) := by
        intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hb0 : b i₀ = 0 := neg_eq_zero.mp h1
        have ha0 : a i₀ = 0 := h2
        have := hnorm i₀; simp [ha0, hb0] at this
      have hcard_eq : (Finset.univ.filter fun i : Fin d ↦ cls i = r).card =
          binaryFormRootMult d fC u v := by
        rw [hmult u v huv]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, v]
        rw [← hi₀_cls, hcls_iff i i₀]
        constructor <;> intro h <;> linear_combination -h
      rw [hcard_eq]
      exact (Nat.mul_le_mul_left 2 (binaryFormRootMult_le_maxRootMult d fC huv)).trans hm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  obtain ⟨α, hα0, hαcls, hαsym, hαrow⟩ := exists_clustered_farkas_pairing cls (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) (fun r ↦ by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcluster_le r)
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ cls p.1 ≠ cls p.2
  have hpairs_ne : pairs.Nonempty := by
    have hrow0 := hαrow ⟨0, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, 0 < α ⟨0, by omega⟩ j := by
      by_contra hall; push Not at hall
      have : ∑ j, α ⟨0, by omega⟩ j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hα0 _ j)
      linarith
    exact ⟨(⟨0, by omega⟩, j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ by linarith [hαcls _ j h]⟩⟩
  let detNorm : Fin d × Fin d → ℝ := fun p ↦ ‖a p.1 * b p.2 - a p.2 * b p.1‖
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image pairs detNorm hpairs_ne
  let D₀ : ℝ := detNorm p₀
  have hD₀_pos : 0 < D₀ := by
    have hne : cls p₀.1 ≠ cls p₀.2 := (Finset.mem_filter.mp hp₀_mem).2
    exact norm_pos_iff.mpr (mt (hcls_iff p₀.1 p₀.2).mpr hne)
  have hsep : ∀ i j, cls i ≠ cls j → D₀ ≤ ‖a i * b j - a j * b i‖ := fun i j hij ↦
    hp₀_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  let C : ℝ := (d : ℝ) ^ 2 * (32 / D₀) *
    (1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d))) * (2 / (d : ℝ) + 1) * (1 / ‖c‖) ^ ((2 : ℝ) / d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C := by
    have : 0 < 1 + logPlus (4 * ‖c‖ ^ ((2 : ℝ) / d)) := by
      linarith [logPlus_pos (4 * ‖c‖ ^ ((2 : ℝ) / d))]
    positivity
  refine ⟨C, hC_pos, fun δ hδ ↦ ?_⟩
  simpa only [C, logPlus_def, mul_assoc] using volume_sublevel_of_clustered_pairing hd hc_pos hnorm
    hα0 hαcls hαsym hαrow hD₀_pos hsep (evalBinaryForm_ofReal_eq_prod hfacC) hδ

/-- **High-multiplicity (flat) binary form sublevel set estimate.** If `1 ≤ d`,
`f : Fin (d + 1) → ℝ` is nonzero, and `m = maxComplexRootMult d f` satisfies `d < 2 * m`, then
there exists `C > 0` such that for all `δ > 0`,
$$|\{(s, t) \in [-1, 1]^2 : |P(s, t)| \le \delta\}| \le C \delta^{1/m}.$$ -/
theorem volume_sublevel_binaryForm_highMult {d : ℕ} (hd : 1 ≤ d)
    (f : Fin (d + 1) → ℝ) (hf : f ≠ 0) (hm : d < 2 * maxComplexRootMult d f) :
    ∃ C > 0, ∀ δ > 0,
      volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ≤
        ENNReal.ofReal (C * δ ^ ((1 : ℝ) / maxComplexRootMult d f)) := by
  let m : ℕ := maxComplexRootMult d f
  have hm_pos : 1 ≤ m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let fC : Fin (d + 1) → ℂ := fun k ↦ (f k : ℂ)
  have hfC : fC ≠ 0 := fun h ↦ hf (_root_.funext fun k ↦ Complex.ofReal_injective (congrFun h k))
  have hm_le : m ≤ d := maxRootMult_le d fC
  obtain ⟨c, a, b, hc_ne, hnorm, hfacC, hmult⟩ := exists_unit_linear_factorization fC hfC
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hfacR := evalBinaryForm_ofReal_eq_prod hfacC
  obtain ⟨u₀, v₀, huv₀, hmult₀⟩ := (le_maxRootMult_iff fC m).mpr le_rfl
  let S₀ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ a i * u₀ + b i * v₀ = 0
  have hS₀_card : S₀.card = m := by
    have h1 : binaryFormRootMult d fC u₀ v₀ = S₀.card := hmult u₀ v₀ huv₀
    have h2 : binaryFormRootMult d fC u₀ v₀ ≤ m := binaryFormRootMult_le_maxRootMult d fC huv₀
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < S₀.card by omega)
  have hi₀_ne : (a i₀, b i₀) ≠ (0, 0) := by
    intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; have := hnorm i₀; simp [h1, h2] at this
  have hS₀_norm : ∀ i ∈ S₀, ∀ s t : ℝ,
      ‖a i * (s : ℂ) + b i * (t : ℂ)‖ = ‖a i₀ * (s : ℂ) + b i₀ * (t : ℂ)‖ := by
    intro i hi s t
    have h1 : a i * u₀ + b i * v₀ = 0 := (Finset.mem_filter.mp hi).2
    have h2 : a i₀ * u₀ + b i₀ * v₀ = 0 := (Finset.mem_filter.mp hi₀).2
    have hdet : a i * b i₀ - a i₀ * b i = 0 := by
      have huv' : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
        by_contra h; push Not at h; exact huv₀ (Prod.ext h.1 h.2)
      rcases huv' with hu | hv
      · exact mul_right_cancel₀ hu (by linear_combination b i₀ * h1 - b i * h2)
      · exact mul_right_cancel₀ hv (by linear_combination -a i₀ * h1 + a i * h2)
    obtain ⟨z, hz, ha_eq, hb_eq⟩ :=
      unit_linear_proportional_of_det_zero (hnorm i) (hnorm i₀) hdet
    rw [ha_eq, hb_eq, show z * a i₀ * (s : ℂ) + z * b i₀ * (t : ℂ) =
      z * (a i₀ * (s : ℂ) + b i₀ * (t : ℂ)) by ring, norm_mul, hz, one_mul]
  let S₁ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ a i * u₀ + b i * v₀ ≠ 0
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro i h0 h1
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hS_union : S₀ ∪ S₁ = Finset.univ := by
    ext i; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact em _
  have hS₁_card : S₁.card = d - m := by
    have hsum := Finset.card_union_of_disjoint hS_disj
    rw [hS_union, Finset.card_univ, Fintype.card_fin, hS₀_card] at hsum
    omega
  by_cases hS₁_emp : S₁ = ∅
  · let C₁ : ℝ := 16 * max 1 (‖a i₀‖ + ‖b i₀‖) / max ‖a i₀‖ ‖b i₀‖
    have hmax_pos : 0 < max ‖a i₀‖ ‖b i₀‖ := by
      by_contra h; push Not at h
      exact hi₀_ne (Prod.ext (norm_le_zero_iff.mp ((le_max_left _ _).trans h))
        (norm_le_zero_iff.mp ((le_max_right _ _).trans h)))
    have hC₁_pos : 0 < C₁ := by
      have : (0 : ℝ) < max 1 (‖a i₀‖ + ‖b i₀‖) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      positivity
    refine ⟨C₁ * (1 / ‖c‖) ^ ((1 : ℝ) / m), by positivity, fun δ hδ ↦ ?_⟩
    have hsub : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ⊆
        {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          ‖a i₀ * (p.1 : ℂ) + b i₀ * (p.2 : ℂ)‖ ≤ (δ / ‖c‖) ^ ((1 : ℝ) / m)} := by
      intro p ⟨hp1, hp2, hP⟩
      refine ⟨hp1, hp2, ?_⟩
      have hPnorm : ‖c‖ * ‖a i₀ * (p.1 : ℂ) + b i₀ * (p.2 : ℂ)‖ ^ m =
          |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| := by
        have h := congrArg norm (hfacR p.1 p.2)
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_prod] at h
        rw [← hS_union, hS₁_emp, Finset.union_empty] at h
        rw [Finset.prod_congr rfl (fun i hi ↦ hS₀_norm i hi p.1 p.2), Finset.prod_const,
          hS₀_card] at h
        exact h.symm
      have hpow_le : ‖a i₀ * (p.1 : ℂ) + b i₀ * (p.2 : ℂ)‖ ^ (m : ℝ) ≤ δ / ‖c‖ := by
        rw [Real.rpow_natCast]
        exact (le_div_iff₀ hc_pos).mpr (by rw [mul_comm, hPnorm]; exact hP)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le
        (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hmR_pos.ne', Real.rpow_one] at h2
    refine (measure_mono hsub).trans ?_
    refine (volume_sublevel_one_linear_form hi₀_ne
      (Real.rpow_pos_of_pos (div_pos hδ hc_pos) _)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (δ / ‖c‖) ^ ((1 : ℝ) / m) = (1 / ‖c‖) ^ ((1 : ℝ) / m) * δ ^ ((1 : ℝ) / m) := by
      rw [div_eq_mul_inv, Real.mul_rpow hδ.le (inv_nonneg.mpr hc_pos.le), mul_comm]
      simp [one_div]
    rw [hpow]; simp only [C₁, mul_assoc]; exact le_rfl
  · have hS₁_pos : 0 < S₁.card := Finset.nonempty_iff_ne_empty.mpr hS₁_emp |>.card_pos
    have hS₁_lt : S₁.card < m := by omega
    let μ : ℝ := (m : ℝ) / (S₁.card : ℝ)
    have hμ_gt : 1 < μ := (one_lt_div (Nat.cast_pos.mpr hS₁_pos)).mpr (by exact_mod_cast hS₁_lt)
    have hdet_ne : ∀ j ∈ S₁, a i₀ * b j - a j * b i₀ ≠ 0 := by
      intro j hj h0
      have h2 : a i₀ * u₀ + b i₀ * v₀ = 0 := (Finset.mem_filter.mp hi₀).2
      have hj_ne : a j * u₀ + b j * v₀ ≠ 0 := (Finset.mem_filter.mp hj).2
      apply hj_ne
      by_cases ha0 : a i₀ = 0
      · have hb0 : b i₀ ≠ 0 := fun hb ↦ hi₀_ne (Prod.ext ha0 hb)
        have hv0 : v₀ = 0 := by
          rw [ha0, zero_mul, zero_add] at h2; exact (mul_eq_zero.mp h2).resolve_left hb0
        have haj : a j = 0 := by
          rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_right hb0
        simp [hv0, haj]
      · exact mul_left_cancel₀ ha0 (by linear_combination a j * h2 + v₀ * h0)
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image S₁
      (fun j ↦ ‖a i₀ * b j - a j * b i₀‖) (Finset.nonempty_iff_ne_empty.mpr hS₁_emp)
    let D₀ : ℝ := ‖a i₀ * b j₀ - a j₀ * b i₀‖
    have hD₀_pos : 0 < D₀ := norm_pos_iff.mpr (hdet_ne j₀ hj₀_mem)
    let C₀ : ℝ := (S₁.card : ℝ) * (16 / D₀) * (2 : ℝ) ^ (1 - 1 / μ) *
      (1 + 1 / (1 - 1 / μ)) * (1 / ‖c‖) ^ ((1 : ℝ) / m)
    have h1sub : 0 < 1 - 1 / μ := sub_pos.mpr (by rw [div_lt_one (by linarith)]; exact hμ_gt)
    have hC₀_pos : 0 < C₀ := by positivity
    refine ⟨C₀, hC₀_pos, fun δ hδ ↦ ?_⟩
    let δ' : ℝ := (δ / ‖c‖) ^ (1 / (S₁.card : ℝ))
    have hδ'_pos : 0 < δ' := Real.rpow_pos_of_pos (div_pos hδ hc_pos) _
    have hcov : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
        |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ⊆
        ⋃ j ∈ S₁, {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          ‖a i₀ * (p.1 : ℂ) + b i₀ * (p.2 : ℂ)‖ ^ μ *
            ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖ ^ (1 : ℝ) ≤ δ'} := by
      intro p ⟨hp1, hp2, hP⟩
      let L₀ : ℝ := ‖a i₀ * (p.1 : ℂ) + b i₀ * (p.2 : ℂ)‖
      let L : Fin d → ℝ := fun j ↦ ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖
      have hPnorm : ‖c‖ * (L₀ ^ m * ∏ j ∈ S₁, L j) =
          |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| := by
        have h := congrArg norm (hfacR p.1 p.2)
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_prod] at h
        rw [← hS_union, Finset.prod_union hS_disj,
          Finset.prod_congr rfl (fun i hi ↦ hS₀_norm i hi p.1 p.2),
          Finset.prod_const, hS₀_card] at h
        exact h.symm
      have hprod_le : ∏ j ∈ S₁, (L₀ ^ μ * L j ^ (1 : ℝ)) ≤ δ / ‖c‖ := by
        have h1 : ∏ j ∈ S₁, (L₀ ^ μ * L j ^ (1 : ℝ)) =
            (∏ _j ∈ S₁, L₀ ^ μ) * ∏ j ∈ S₁, L j := by
          rw [Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_one _
        rw [h1, Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        have hexp : μ * (S₁.card : ℝ) = (m : ℝ) :=
          div_mul_cancel₀ (m : ℝ) (Nat.cast_ne_zero.mpr hS₁_pos.ne')
        rw [hexp, Real.rpow_natCast]
        exact (le_div_iff₀ hc_pos).mpr (by rw [mul_comm, hPnorm]; exact hP)
      have hprod_rpow : ∏ j ∈ S₁, (L₀ ^ μ * L j ^ (1 : ℝ)) ^ (1 : ℝ) ≤ δ / ‖c‖ := by
        simpa [Real.rpow_one] using hprod_le
      obtain ⟨j, hj, _, hj_le⟩ := exists_pair_le_of_prod_le
        (fun _ _ ↦ zero_le_one) (by simp [hS₁_pos]) (div_pos hδ hc_pos) hprod_rpow
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hj_le
      exact Set.mem_biUnion hj ⟨hp1, hp2, hj_le⟩
    have hnorm_sum : ∀ i : Fin d, ‖a i‖ + ‖b i‖ ≤ 2 := fun i ↦ by
      have h1 : ‖a i‖ ≤ 1 := by nlinarith [hnorm i, norm_nonneg (a i), norm_nonneg (b i)]
      have h2 : ‖b i‖ ≤ 1 := by nlinarith [hnorm i, norm_nonneg (a i), norm_nonneg (b i)]
      linarith
    have hδ'_pow : δ' ^ (1 / μ) = (1 / ‖c‖) ^ ((1 : ℝ) / m) * δ ^ ((1 : ℝ) / m) := by
      simp only [δ', ← Real.rpow_mul (div_nonneg hδ.le hc_pos.le)]
      have hexp : 1 / (S₁.card : ℝ) * (1 / μ) = (1 : ℝ) / (m : ℝ) := by
        simp only [μ]; field_simp [hmR_pos.ne', (Nat.cast_pos.mpr hS₁_pos).ne']
      rw [hexp, div_eq_mul_inv, Real.mul_rpow hδ.le (inv_nonneg.mpr hc_pos.le), mul_comm]
      simp [one_div]
    have hj_bound : ∀ j ∈ S₁,
        volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          ‖a i₀ * (p.1 : ℂ) + b i₀ * (p.2 : ℂ)‖ ^ μ *
            ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖ ^ (1 : ℝ) ≤ δ'} ≤
        ENNReal.ofReal (16 / D₀ * (2 : ℝ) ^ (1 - 1 / μ) *
          (1 + 1 / (1 - 1 / μ)) * (1 / ‖c‖) ^ ((1 : ℝ) / m) * δ ^ ((1 : ℝ) / m)) := by
      intro j hj
      refine (volume_sublevel_two_linear_forms_rpow (hdet_ne j hj) zero_lt_one hμ_gt
        hδ'_pos).trans (ENNReal.ofReal_le_ofReal ?_)
      let Mj : ℝ := max 1 (max (‖a i₀‖ + ‖b i₀‖) (‖a j‖ + ‖b j‖))
      have hMj_le : Mj ≤ 2 := max_le (by norm_num) (max_le (hnorm_sum i₀) (hnorm_sum j))
      have hMj_nn : 0 ≤ Mj := le_trans zero_le_one (le_max_left 1 _)
      have hMj_pow : Mj ^ (1 - 1 / μ) ≤ (2 : ℝ) ^ (1 - 1 / μ) :=
        Real.rpow_le_rpow hMj_nn hMj_le h1sub.le
      have hdiv_le : 16 / ‖a i₀ * b j - a j * b i₀‖ ≤ 16 / D₀ :=
        div_le_div_of_nonneg_left (by norm_num) hD₀_pos (hj₀_min j hj)
      rw [hδ'_pow]
      have h1 : 16 / ‖a i₀ * b j - a j * b i₀‖ * Mj ^ (1 - 1 / μ) ≤
          16 / D₀ * (2 : ℝ) ^ (1 - 1 / μ) :=
        mul_le_mul hdiv_le hMj_pow (Real.rpow_nonneg hMj_nn _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ (1 + 1 / (1 - 1 / μ)) * ((1 / ‖c‖) ^ ((1 : ℝ) / m) * δ ^ ((1 : ℝ) / m)) by
          positivity)
      linarith
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    let B : ℝ := 16 / D₀ * (2 : ℝ) ^ (1 - 1 / μ) *
      (1 + 1 / (1 - 1 / μ)) * (1 / ‖c‖) ^ ((1 : ℝ) / m) * δ ^ ((1 : ℝ) / m)
    calc ∑ j ∈ S₁, volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          ‖a i₀ * (p.1 : ℂ) + b i₀ * (p.2 : ℂ)‖ ^ μ *
            ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖ ^ (1 : ℝ) ≤ δ'}
        ≤ ∑ _j ∈ S₁, ENNReal.ofReal B := Finset.sum_le_sum hj_bound
      _ = (S₁.card : ENNReal) * ENNReal.ofReal B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S₁.card : ℝ) * B) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (C₀ * δ ^ ((1 : ℝ) / m)) := by congr 1; simp only [C₀, B]; ring

private lemma volume_coord_mul_max_rpow {m d : ℕ} (hm : 1 ≤ m) (hmd : 2 * m < d)
    {η : ℝ} (hη : 0 < η) :
    volume {q : ℝ × ℝ | |q.1| ^ m * (max |q.1| |q.2|) ^ (d - m) ≤ η} ≤
      ENNReal.ofReal ((4 + 4 * (m : ℝ) / ((d : ℝ) - 2 * (m : ℝ))) * η ^ ((2 : ℝ) / d)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsubR : (0 : ℝ) < (d : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (d : ℝ) := by exact_mod_cast hmd
    linarith
  let α : ℝ := ((d - m : ℕ) : ℝ) / (m : ℝ)
  have hα_eq : α = ((d : ℝ) - (m : ℝ)) / (m : ℝ) := by
    simp only [α, Nat.cast_sub (by omega : m ≤ d)]
  have hα_gt : 1 < α := by
    rw [hα_eq, one_lt_div hmR]; linarith
  have hα_sub : α - 1 = ((d : ℝ) - 2 * (m : ℝ)) / (m : ℝ) := by
    rw [hα_eq]; field_simp [hmR.ne']; ring
  let R : ℝ := η ^ ((1 : ℝ) / d)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hη _
  let S₁ : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  let S₂ : Set (ℝ × ℝ) := {q | R < |q.2| ∧ |q.1| ≤ η ^ ((1 : ℝ) / m) * |q.2| ^ (-α)}
  have hcov : {q : ℝ × ℝ | |q.1| ^ m * (max |q.1| |q.2|) ^ (d - m) ≤ η} ⊆ S₁ ∪ S₂ := by
    intro q hq
    by_cases h1 : |q.1| ≤ R ∧ |q.2| ≤ R
    · exact Or.inl ⟨abs_le.mp h1.1, abs_le.mp h1.2⟩
    · right
      have hmax_gt : R < max |q.1| |q.2| := by
        by_contra hle; push Not at hle
        exact h1 ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
      have hq2_gt : R < |q.2| := by
        by_contra hle; push Not at hle
        have hq1_gt : R < |q.1| := by
          rcases le_total |q.1| |q.2| with h | h
          · rw [max_eq_right h] at hmax_gt; linarith
          · rw [max_eq_left h] at hmax_gt; exact hmax_gt
        have hpow_d : |q.1| ^ d ≤ η := by
          have h1' : |q.1| ^ (d - m) ≤ (max |q.1| |q.2|) ^ (d - m) :=
            pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
          have h2' : |q.1| ^ d = |q.1| ^ m * |q.1| ^ (d - m) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ d)]
          calc |q.1| ^ d = |q.1| ^ m * |q.1| ^ (d - m) := h2'
            _ ≤ |q.1| ^ m * (max |q.1| |q.2|) ^ (d - m) :=
                mul_le_mul_of_nonneg_left h1' (pow_nonneg (abs_nonneg _) _)
            _ ≤ η := hq
        have hlt_pow : η < |q.1| ^ d := by
          have h := Real.rpow_lt_rpow hR_pos.le hq1_gt hdR
          simp only [R, Real.rpow_natCast, ← Real.rpow_mul hη.le, one_div_mul_cancel hdR.ne',
            Real.rpow_one] at h
          exact h
        linarith
      refine ⟨hq2_gt, ?_⟩
      have hq2_pos : 0 < |q.2| := lt_trans hR_pos hq2_gt
      have hmul : |q.1| ^ m * |q.2| ^ (d - m) ≤ η := by
        have h1' : |q.2| ^ (d - m) ≤ (max |q.1| |q.2|) ^ (d - m) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        exact (mul_le_mul_of_nonneg_left h1' (pow_nonneg (abs_nonneg _) _)).trans hq
      have hpow_le : |q.1| ^ (m : ℝ) ≤ η * |q.2| ^ (-((d - m : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, Real.rpow_neg hq2_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hq2_pos _)]
        exact hmul
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg q.1) _) hpow_le
        (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      rw [← Real.rpow_mul (abs_nonneg q.1), mul_one_div_cancel hmR.ne', Real.rpow_one,
        Real.mul_rpow hη.le (Real.rpow_nonneg hq2_pos.le _), ← Real.rpow_mul hq2_pos.le,
        show -((d - m : ℕ) : ℝ) * (1 / (m : ℝ)) = -α by simp only [α]; ring] at h2
      exact h2
  have hS₁ : volume S₁ = ENNReal.ofReal (4 * η ^ ((2 : ℝ) / d)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have hRsq : R * R = η ^ ((2 : ℝ) / d) := by
      simp only [R, ← Real.rpow_add hη]
      congr 1; ring
    linarith
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd)).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_fst)
        (measurable_const.mul ((continuous_abs.measurable.comp measurable_snd).pow_const (-α))))
  have hS₂ : volume S₂ ≤
      ENNReal.ofReal (4 * (m : ℝ) / ((d : ℝ) - 2 * (m : ℝ)) * η ^ ((2 : ℝ) / d)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS₂_meas]
    let g : ℝ → ENNReal := fun y ↦
      (Ioi R).indicator (fun y ↦ ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * y ^ (-α))) y +
      (Iio (-R)).indicator (fun y ↦ ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * (-y) ^ (-α))) y
    have hslice : ∀ y : ℝ, volume {x : ℝ | (x, y) ∈ S₂} ≤ g y := by
      intro y
      by_cases hy : R < |y|
      · have hset : {x : ℝ | (x, y) ∈ S₂} =
            Icc (-(η ^ ((1 : ℝ) / m) * |y| ^ (-α))) (η ^ ((1 : ℝ) / m) * |y| ^ (-α)) := by
          ext x; simp only [S₂, mem_ofPred_eq, mem_Icc, abs_le]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩
        rw [hset, Real.volume_Icc,
          show η ^ ((1 : ℝ) / m) * |y| ^ (-α) - -(η ^ ((1 : ℝ) / m) * |y| ^ (-α)) =
            2 * η ^ ((1 : ℝ) / m) * |y| ^ (-α) by ring]
        rcases le_or_gt 0 y with h0 | h0
        · have h1 : y ∈ Ioi R := by rwa [abs_of_nonneg h0] at hy
          have h2 : y ∉ Iio (-R) := fun hc ↦ by simp only [mem_Iio] at hc; linarith
          simp only [g, indicator_of_mem h1, indicator_of_notMem h2, add_zero, abs_of_nonneg h0]
          exact le_rfl
        · have h2 : y ∈ Iio (-R) := by
            rw [abs_of_neg h0] at hy; simp only [mem_Iio]; linarith
          have h1 : y ∉ Ioi R := fun hc ↦ by simp only [mem_Ioi] at hc; linarith
          simp only [g, indicator_of_notMem h1, indicator_of_mem h2, zero_add, abs_of_neg h0]
          exact le_rfl
      · have hemp : {x : ℝ | (x, y) ∈ S₂} = ∅ := by
          ext x; simp only [S₂, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, _⟩; exact hy h1
        rw [hemp, measure_empty]; exact bot_le
    refine (lintegral_mono hslice).trans ?_
    change ∫⁻ y, ((Ioi R).indicator (fun y ↦ ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * y ^ (-α))) y +
        (Iio (-R)).indicator
          (fun y ↦ ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * (-y) ^ (-α))) y) ≤ _
    rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Iio]
    have hpow_comb : η ^ ((1 : ℝ) / m) * R ^ (-α + 1) = η ^ ((2 : ℝ) / d) := by
      simp only [R, ← Real.rpow_mul hη.le, ← Real.rpow_add hη]
      congr 1; rw [hα_eq]; field_simp [hmR.ne', hdR.ne']; ring
    have hint_pos : ∫⁻ y in Ioi R, ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * y ^ (-α)) =
        ENNReal.ofReal (2 * (m : ℝ) / ((d : ℝ) - 2 * (m : ℝ)) * η ^ ((2 : ℝ) / d)) := by
      have hint_on : IntegrableOn (fun y : ℝ ↦ 2 * η ^ ((1 : ℝ) / m) * y ^ (-α)) (Ioi R) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hR_pos).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans hR_pos hy).le _)),
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hR_pos]
      congr 1
      have h1 : 2 * η ^ ((1 : ℝ) / m) * (-R ^ (-α + 1) / (-α + 1)) =
          2 / (α - 1) * (η ^ ((1 : ℝ) / m) * R ^ (-α + 1)) := by
        have hne : α - 1 ≠ 0 := (sub_pos.mpr hα_gt).ne'
        have hne' : -α + 1 ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1, hpow_comb, hα_sub]
      field_simp [hmR.ne', hsubR.ne']
    have hint_neg : ∫⁻ y in Iio (-R), ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * (-y) ^ (-α)) =
        ENNReal.ofReal (2 * (m : ℝ) / ((d : ℝ) - 2 * (m : ℝ)) * η ^ ((2 : ℝ) / d)) := by
      have hneg_meas : Measure.map Neg.neg (volume : Measure ℝ) = volume :=
        Measure.IsNegInvariant.neg_eq_self
      have hpre : Neg.neg ⁻¹' Ioi R = Iio (-R) := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
      have heq_neg : ∫⁻ y in Iio (-R), ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * (-y) ^ (-α)) =
          ∫⁻ y in Ioi R, ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * y ^ (-α)) := by
        symm
        calc ∫⁻ y in Ioi R, ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * y ^ (-α))
            = ∫⁻ y in Ioi R, ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * y ^ (-α))
                ∂Measure.map Neg.neg volume := by rw [hneg_meas]
          _ = ∫⁻ x in Neg.neg ⁻¹' Ioi R,
                ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * (-x) ^ (-α)) :=
              setLIntegral_map measurableSet_Ioi (by fun_prop) measurable_neg
          _ = ∫⁻ x in Iio (-R), ENNReal.ofReal (2 * η ^ ((1 : ℝ) / m) * (-x) ^ (-α)) := by
              rw [hpre]
      rw [heq_neg, hint_pos]
    rw [hint_pos, hint_neg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; ring_nf; exact le_rfl
  refine (measure_mono hcov).trans ((measure_union_le S₁ S₂).trans ?_)
  rw [hS₁]
  refine (add_le_add le_rfl hS₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_; ring_nf; exact le_rfl

/-- Global sublevel set bound on `ℝ²` for a unit-norm complex linear form raised to power `m` times
`(max |s| |t|)^(d - m)` when `1 ≤ m` and `2 * m < d` (no logarithmic loss). -/
theorem volume_sublevel_linear_form_mul_max_rpow {m d : ℕ} (hm : 1 ≤ m) (hmd : 2 * m < d)
    {a b : ℂ} (hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) :
    volume {p : ℝ × ℝ |
        ‖a * (p.1 : ℂ) + b * (p.2 : ℂ)‖ ^ m * (max |p.1| |p.2|) ^ (d - m) ≤ δ} ≤
      ENNReal.ofReal (4 * (4 + 4 * (m : ℝ) / ((d : ℝ) - 2 * (m : ℝ))) *
        ((2 : ℝ) ^ (d - m) * δ) ^ ((2 : ℝ) / d)) := by
  have hmax_ab : (1 : ℝ) / 2 ≤ max ‖a‖ ‖b‖ := by
    by_contra h; push Not at h
    have ha : ‖a‖ < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) h
    have hb : ‖b‖ < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) h
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hsum_ab : ‖a‖ + ‖b‖ ≤ 2 := by
    have ha : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
    have hb : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
    linarith
  obtain ⟨c₁, c₂, hmaxc, hsumc, hle⟩ := exists_real_part_linear_form a b
  have hmaxc_lb : (1 : ℝ) / 4 ≤ max |c₁| |c₂| := by linarith
  let u₂ : ℝ := if |c₂| ≤ |c₁| then 0 else 1
  let v₂ : ℝ := if |c₂| ≤ |c₁| then 1 else 0
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (c₁ * p.1 + c₂ * p.2, u₂ * p.1 + v₂ * p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }
  have hdet : |LinearMap.det T| = max |c₁| |c₂| := by
    rw [det_prod_linearMap]
    by_cases h : |c₂| ≤ |c₁|
    · simp [u₂, v₂, h]
    · push Not at h; simp [u₂, v₂, h.not_ge, max_eq_right h.le]
  have hdet_ne : LinearMap.det T ≠ 0 := abs_pos.mp (by rw [hdet]; linarith)
  let η : ℝ := (2 : ℝ) ^ (d - m) * δ
  have hη : 0 < η := by positivity
  have hsub : {p : ℝ × ℝ |
      ‖a * (p.1 : ℂ) + b * (p.2 : ℂ)‖ ^ m * (max |p.1| |p.2|) ^ (d - m) ≤ δ} ⊆
      T ⁻¹' {q : ℝ × ℝ | |q.1| ^ m * (max |q.1| |q.2|) ^ (d - m) ≤ η} := by
    intro p hp
    have hq1 : |(T p).1| ≤ 2 * max |p.1| |p.2| := by
      change |c₁ * p.1 + c₂ * p.2| ≤ 2 * max |p.1| |p.2|
      calc |c₁ * p.1 + c₂ * p.2| ≤ |c₁| * |p.1| + |c₂| * |p.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |c₁| * max |p.1| |p.2| + |c₂| * max |p.1| |p.2| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
        _ = (|c₁| + |c₂|) * max |p.1| |p.2| := by ring
        _ ≤ 2 * max |p.1| |p.2| :=
            mul_le_mul_of_nonneg_right (hsumc.trans hsum_ab)
              (le_trans (abs_nonneg _) (le_max_left _ _))
    have hq2 : |(T p).2| ≤ 2 * max |p.1| |p.2| := by
      change |u₂ * p.1 + v₂ * p.2| ≤ 2 * max |p.1| |p.2|
      have hmax_nn : 0 ≤ max |p.1| |p.2| := le_trans (abs_nonneg _) (le_max_left _ _)
      by_cases h : |c₂| ≤ |c₁|
      · simp only [u₂, v₂, h, ↓reduceIte, zero_mul, one_mul, zero_add]
        linarith [le_max_right |p.1| |p.2|]
      · simp only [u₂, v₂, h, ↓reduceIte, one_mul, zero_mul, add_zero]
        linarith [le_max_left |p.1| |p.2|]
    have hmax_q : max |(T p).1| |(T p).2| ≤ 2 * max |p.1| |p.2| := max_le hq1 hq2
    have h1 : |(T p).1| ^ m ≤ ‖a * (p.1 : ℂ) + b * (p.2 : ℂ)‖ ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) (hle p.1 p.2) m
    have h2 : (max |(T p).1| |(T p).2|) ^ (d - m) ≤
        (2 : ℝ) ^ (d - m) * (max |p.1| |p.2|) ^ (d - m) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax_q _
    calc |(T p).1| ^ m * (max |(T p).1| |(T p).2|) ^ (d - m)
        ≤ ‖a * (p.1 : ℂ) + b * (p.2 : ℂ)‖ ^ m *
            ((2 : ℝ) ^ (d - m) * (max |p.1| |p.2|) ^ (d - m)) :=
          mul_le_mul h1 h2 (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
            (pow_nonneg (norm_nonneg _) _)
      _ = (2 : ℝ) ^ (d - m) *
            (‖a * (p.1 : ℂ) + b * (p.2 : ℂ)‖ ^ m * (max |p.1| |p.2|) ^ (d - m)) := by ring
      _ ≤ (2 : ℝ) ^ (d - m) * δ := mul_le_mul_of_nonneg_left hp (by positivity)
  refine (measure_mono hsub).trans ?_
  rw [volume_preimage_linearMap_prod T hdet_ne]
  refine (mul_le_mul_of_nonneg_left (volume_coord_mul_max_rpow hm hmd hη) bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_inv, hdet]
  have hinv : (max |c₁| |c₂|)⁻¹ ≤ 4 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hmaxc_lb
    norm_num at this; exact this
  have hsubR : (0 : ℝ) < (d : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (d : ℝ) := by exact_mod_cast hmd
    linarith
  have hpos_rhs : 0 ≤ (4 + 4 * (m : ℝ) / ((d : ℝ) - 2 * (m : ℝ))) * η ^ ((2 : ℝ) / d) := by
    positivity
  simpa only [mul_assoc, η] using mul_le_mul_of_nonneg_right hinv hpos_rhs

/-- **Strictly well-curved binary form sublevel set estimate without log loss.** If `1 ≤ d`,
`f : Fin (d + 1) → ℝ` is nonzero, and every complex projective root of `f` has multiplicity
strictly smaller than `d / 2` (`2 * maxComplexRootMult d f < d`), then there exists `C > 0` such
that for all `δ > 0`,
$$|\{(s, t) \in [-1, 1]^2 : |P(s, t)| \le \delta\}| \le C \delta^{2/d}.$$ -/
theorem volume_sublevel_binaryForm_strictlyWellCurved {d : ℕ} (hd : 1 ≤ d)
    (f : Fin (d + 1) → ℝ) (hf : f ≠ 0) (hm : 2 * maxComplexRootMult d f < d) :
    ∃ C > 0, ∀ δ > 0,
      volume {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
          |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ≤
        ENNReal.ofReal (C * δ ^ ((2 : ℝ) / d)) := by
  let fC : Fin (d + 1) → ℂ := fun k ↦ (f k : ℂ)
  have hfC : fC ≠ 0 := fun h ↦ hf (_root_.funext fun k ↦ Complex.ofReal_injective (congrFun h k))
  obtain ⟨c, a, b, hc_ne, hnorm, hfacC, hmult⟩ := exists_unit_linear_factorization fC hfC
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  obtain ⟨cls, hcls_iff, hcls_idem⟩ := exists_canonical_root_classes a b hnorm
  have hfacR := evalBinaryForm_ofReal_eq_prod hfacC
  let R : Finset (Fin d) := Finset.univ.image cls
  have hR_ne : R.Nonempty := ⟨cls ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hR_idem : ∀ r ∈ R, cls r = r := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact hcls_idem i
  let cluster : Fin d → Finset (Fin d) := fun r ↦ Finset.univ.filter fun i ↦ cls i = r
  have hcluster_pos : ∀ r ∈ R, 1 ≤ (cluster r).card := fun r hr ↦ by
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_idem r hr⟩⟩
  have hcluster_lt : ∀ r ∈ R, 2 * (cluster r).card < d := by
    intro r hr
    let u : ℂ := -b r
    let v : ℂ := a r
    have huv : (u, v) ≠ (0, 0) := by
      intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hb0 : b r = 0 := neg_eq_zero.mp h1
      have ha0 : a r = 0 := h2
      have := hnorm r; simp [ha0, hb0] at this
    have hcard_eq : (cluster r).card = binaryFormRootMult d fC u v := by
      rw [hmult u v huv]
      congr 1; ext i; simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and, u, v]
      rw [show (cls i = r) ↔ (cls i = cls r) by rw [hR_idem r hr], hcls_iff i r]
      constructor <;> intro h <;> linear_combination -h
    rw [hcard_eq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (binaryFormRootMult_le_maxRootMult d fC huv)) hm
  have hcluster_norm : ∀ r ∈ R, ∀ i ∈ cluster r, ∀ s t : ℝ,
      ‖a i * (s : ℂ) + b i * (t : ℂ)‖ = ‖a r * (s : ℂ) + b r * (t : ℂ)‖ := by
    intro r hr i hi s t
    have hdet : a i * b r - a r * b i = 0 :=
      (hcls_iff i r).mp ((Finset.mem_filter.mp hi).2.trans (hR_idem r hr).symm)
    obtain ⟨z, hz, ha_eq, hb_eq⟩ :=
      unit_linear_proportional_of_det_zero (hnorm i) (hnorm r) hdet
    rw [ha_eq, hb_eq, show z * a r * (s : ℂ) + z * b r * (t : ℂ) =
      z * (a r * (s : ℂ) + b r * (t : ℂ)) by ring, norm_mul, hz, one_mul]
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ cls p.1 ≠ cls p.2
  have hpairs_ne : pairs.Nonempty := by
    let r₀ := cls ⟨0, by omega⟩
    have hr₀ : r₀ ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hlt : (cluster r₀).card < d := by have := hcluster_lt r₀ hr₀; omega
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa [Finset.card_univ] using hlt :
        (cluster r₀).card < (Finset.univ : Finset (Fin d)).card)
    have hcls_ne : cls r₀ ≠ cls j := by
      rw [hR_idem r₀ hr₀]; intro heq
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
    exact ⟨(r₀, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcls_ne⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image pairs
    (fun p ↦ ‖a p.1 * b p.2 - a p.2 * b p.1‖) hpairs_ne
  let D₀ : ℝ := ‖a p₀.1 * b p₀.2 - a p₀.2 * b p₀.1‖
  have hD₀_pos : 0 < D₀ := norm_pos_iff.mpr
    (mt (hcls_iff p₀.1 p₀.2).mpr (Finset.mem_filter.mp hp₀_mem).2)
  have hsep : ∀ i j, cls i ≠ cls j → D₀ ≤ ‖a i * b j - a j * b i‖ := fun i j hij ↦
    hp₀_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  have ha_le1 : ∀ i, ‖a i‖ ≤ 1 := fun i ↦ by
    nlinarith [hnorm i, norm_nonneg (a i), norm_nonneg (b i)]
  have hb_le1 : ∀ i, ‖b i‖ ≤ 1 := fun i ↦ by
    nlinarith [hnorm i, norm_nonneg (a i), norm_nonneg (b i)]
  have hdet_coord : ∀ i j : Fin d, ∀ s t : ℝ,
      ‖a i * b j - a j * b i‖ * max |s| |t| ≤
        ‖a i * (s : ℂ) + b i * (t : ℂ)‖ + ‖a j * (s : ℂ) + b j * (t : ℂ)‖ := by
    intro i j s t
    have hs : ‖a i * b j - a j * b i‖ * |s| ≤
        ‖a i * (s : ℂ) + b i * (t : ℂ)‖ + ‖a j * (s : ℂ) + b j * (t : ℂ)‖ := by
      have hid : (a i * b j - a j * b i) * (s : ℂ) =
          b j * (a i * (s : ℂ) + b i * (t : ℂ)) - b i * (a j * (s : ℂ) + b j * (t : ℂ)) := by ring
      calc ‖a i * b j - a j * b i‖ * |s|
          = ‖(a i * b j - a j * b i) * (s : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖b j * (a i * (s : ℂ) + b i * (t : ℂ))‖ + ‖b i * (a j * (s : ℂ) + b j * (t : ℂ))‖ := by
            rw [hid]; exact norm_sub_le _ _
        _ = ‖b j‖ * ‖a i * (s : ℂ) + b i * (t : ℂ)‖ + ‖b i‖ * ‖a j * (s : ℂ) + b j * (t : ℂ)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖a i * (s : ℂ) + b i * (t : ℂ)‖ + 1 * ‖a j * (s : ℂ) + b j * (t : ℂ)‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hb_le1 j) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hb_le1 i) (norm_nonneg _))
        _ = ‖a i * (s : ℂ) + b i * (t : ℂ)‖ + ‖a j * (s : ℂ) + b j * (t : ℂ)‖ := by ring
    have ht : ‖a i * b j - a j * b i‖ * |t| ≤
        ‖a i * (s : ℂ) + b i * (t : ℂ)‖ + ‖a j * (s : ℂ) + b j * (t : ℂ)‖ := by
      have hid : (a i * b j - a j * b i) * (t : ℂ) =
          a i * (a j * (s : ℂ) + b j * (t : ℂ)) - a j * (a i * (s : ℂ) + b i * (t : ℂ)) := by ring
      calc ‖a i * b j - a j * b i‖ * |t|
          = ‖(a i * b j - a j * b i) * (t : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖a i * (a j * (s : ℂ) + b j * (t : ℂ))‖ + ‖a j * (a i * (s : ℂ) + b i * (t : ℂ))‖ := by
            rw [hid]; exact norm_sub_le _ _
        _ = ‖a i‖ * ‖a j * (s : ℂ) + b j * (t : ℂ)‖ + ‖a j‖ * ‖a i * (s : ℂ) + b i * (t : ℂ)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖a j * (s : ℂ) + b j * (t : ℂ)‖ + 1 * ‖a i * (s : ℂ) + b i * (t : ℂ)‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (ha_le1 i) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (ha_le1 j) (norm_nonneg _))
        _ = ‖a i * (s : ℂ) + b i * (t : ℂ)‖ + ‖a j * (s : ℂ) + b j * (t : ℂ)‖ := by ring
    rcases le_total |s| |t| with hst | hts
    · rwa [max_eq_right hst]
    · rwa [max_eq_left hts]
  let coeff_r : Fin d → ℝ := fun r ↦
    4 * (4 + 4 * ((cluster r).card : ℝ) / ((d : ℝ) - 2 * ((cluster r).card : ℝ))) *
      ((2 : ℝ) ^ (d - (cluster r).card) /
        (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))) ^ ((2 : ℝ) / d)
  let C : ℝ := ∑ r ∈ R, coeff_r r
  have hcoeff_pos : ∀ r ∈ R, 0 < coeff_r r := fun r hr ↦ by
    have hlt := hcluster_lt r hr
    have hsub : (0 : ℝ) < (d : ℝ) - 2 * ((cluster r).card : ℝ) := by
      have : (2 * (cluster r).card : ℝ) < (d : ℝ) := by exact_mod_cast hlt
      linarith
    have hden : 0 < ‖c‖ * (D₀ / 2) ^ (d - (cluster r).card) := by positivity
    positivity
  have hC_pos : 0 < C := Finset.sum_pos hcoeff_pos hR_ne
  refine ⟨C, hC_pos, fun δ hδ ↦ ?_⟩
  have hcov : {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1 ∧
      |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| ≤ δ} ⊆
      ⋃ r ∈ R, {p : ℝ × ℝ |
        ‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ^ (cluster r).card *
          (max |p.1| |p.2|) ^ (d - (cluster r).card) ≤
        δ / (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))} := by
    intro p ⟨_, _, hP⟩
    obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image R
      (fun r ↦ ‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖) hR_ne
    refine Set.mem_biUnion hr_mem ?_
    let S₁ : Finset (Fin d) := Finset.univ.filter fun j ↦ cls j ≠ r
    have hdisj : Disjoint (cluster r) S₁ := by
      rw [Finset.disjoint_left]; intro i h0 h1
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    have hunion : cluster r ∪ S₁ = Finset.univ := by
      ext i; simp only [cluster, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hS₁_card : S₁.card = d - (cluster r).card := by
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum; omega
    have hother_lb : ∀ j ∈ S₁, D₀ / 2 * max |p.1| |p.2| ≤ ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖ := by
      intro j hj
      have hj_ne : cls j ≠ r := (Finset.mem_filter.mp hj).2
      have hcls_ne : cls r ≠ cls j := by rw [hR_idem r hr_mem]; exact hj_ne.symm
      have hDlb : D₀ ≤ ‖a r * b j - a j * b r‖ := hsep r j hcls_ne
      have hmax_nn : 0 ≤ max |p.1| |p.2| := le_trans (abs_nonneg _) (le_max_left _ _)
      have hmin_le : ‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ≤
          ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖ := by
        have hcj : cls j ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h1 := hr_min (cls j) hcj
        have h2 := hcluster_norm (cls j) hcj j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          p.1 p.2
        linarith
      have h3 := hdet_coord r j p.1 p.2
      have h4 : D₀ * max |p.1| |p.2| ≤ ‖a r * b j - a j * b r‖ * max |p.1| |p.2| :=
        mul_le_mul_of_nonneg_right hDlb hmax_nn
      linarith
    have hPnorm : ‖c‖ * (‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ^ (cluster r).card *
        ∏ j ∈ S₁, ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖) =
        |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| := by
      have h := congrArg norm (hfacR p.1 p.2)
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_prod] at h
      rw [← hunion, Finset.prod_union hdisj,
        Finset.prod_congr rfl (fun i hi ↦ hcluster_norm r hr_mem i hi p.1 p.2),
        Finset.prod_const] at h
      exact h.symm
    have hprod_lb : (D₀ / 2 * max |p.1| |p.2|) ^ (d - (cluster r).card) ≤
        ∏ j ∈ S₁, ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖ := by
      rw [← hS₁_card, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by
        have : 0 ≤ max |p.1| |p.2| := le_trans (abs_nonneg _) (le_max_left _ _)
        positivity) hother_lb
    have hden_pos : 0 < ‖c‖ * (D₀ / 2) ^ (d - (cluster r).card) := by positivity
    rw [mem_ofPred_eq, le_div_iff₀ hden_pos]
    calc ‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ^ (cluster r).card *
          (max |p.1| |p.2|) ^ (d - (cluster r).card) *
          (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))
        = ‖c‖ * (‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ^ (cluster r).card *
            (D₀ / 2 * max |p.1| |p.2|) ^ (d - (cluster r).card)) := by rw [mul_pow]; ring
      _ ≤ ‖c‖ * (‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ^ (cluster r).card *
            ∏ j ∈ S₁, ‖a j * (p.1 : ℂ) + b j * (p.2 : ℂ)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprod_lb (pow_nonneg (norm_nonneg _) _)) hc_pos.le
      _ = |AlgebraicGeometry.evalBinaryForm d f p.1 p.2| := hPnorm
      _ ≤ δ := hP
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hr_bound : ∀ r ∈ R,
      volume {p : ℝ × ℝ |
        ‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ^ (cluster r).card *
          (max |p.1| |p.2|) ^ (d - (cluster r).card) ≤
        δ / (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))} ≤
      ENNReal.ofReal (coeff_r r * δ ^ ((2 : ℝ) / d)) := by
    intro r hr
    have hden_pos : 0 < ‖c‖ * (D₀ / 2) ^ (d - (cluster r).card) := by positivity
    refine (volume_sublevel_linear_form_mul_max_rpow (hcluster_pos r hr) (hcluster_lt r hr)
      (hnorm r) (div_pos hδ hden_pos)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hfac_pow : ((2 : ℝ) ^ (d - (cluster r).card) *
        (δ / (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card)))) ^ ((2 : ℝ) / d) =
        ((2 : ℝ) ^ (d - (cluster r).card) /
          (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))) ^ ((2 : ℝ) / d) * δ ^ ((2 : ℝ) / d) := by
      rw [show (2 : ℝ) ^ (d - (cluster r).card) *
          (δ / (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))) =
          ((2 : ℝ) ^ (d - (cluster r).card) /
            (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))) * δ by ring,
        Real.mul_rpow (by positivity) hδ.le]
    rw [hfac_pow]; simp only [coeff_r, mul_assoc]; exact le_rfl
  calc ∑ r ∈ R, volume {p : ℝ × ℝ |
        ‖a r * (p.1 : ℂ) + b r * (p.2 : ℂ)‖ ^ (cluster r).card *
          (max |p.1| |p.2|) ^ (d - (cluster r).card) ≤
        δ / (‖c‖ * (D₀ / 2) ^ (d - (cluster r).card))}
      ≤ ∑ r ∈ R, ENNReal.ofReal (coeff_r r * δ ^ ((2 : ℝ) / d)) := Finset.sum_le_sum hr_bound
    _ = ENNReal.ofReal (∑ r ∈ R, coeff_r r * δ ^ ((2 : ℝ) / d)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun r hr ↦ mul_nonneg (hcoeff_pos r hr).le (by positivity)]
    _ = ENNReal.ofReal (C * δ ^ ((2 : ℝ) / d)) := by
        congr 1; simp only [C, Finset.sum_mul]

end BinaryFormSublevel

end Polynomial
