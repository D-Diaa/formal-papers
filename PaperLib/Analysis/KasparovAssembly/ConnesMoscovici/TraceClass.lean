/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.SpectralResidue
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Subalgebra
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Trace-Class Operator Calculus, Diagonal Operators, and Eigenvector Functional Calculus

Trace-class calculus on complex Hilbert spaces, diagonal operators `hilbertDiag` in a Hilbert
basis, and eigenvector evaluation of the continuous functional calculus.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
namespace ConnesMoscovici

/-! ### 1. Trace-Class Calculus and Diagonal Operators on Hilbert Bases -/

section TraceClassCalculus

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every finite sum of nonnegative entries is bounded by the initial partial sum of its
decreasing rearrangement. -/
private theorem sum_le_sum_decreasingRearrangement {ι : Type*} {r : ι → ℝ}
    (hr : BddAbove (Set.range r)) (s : Finset ι) :
    ∑ i ∈ s, r i ≤ ∑ k ∈ Finset.range s.card, TauCeti.decreasingRearrangement r k := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : Fin s.card → ℝ := fun k ↦ r (e k)
  let σ := Tuple.sortDesc f
  let g : Fin s.card ↪ ι :=
    σ.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hgk (k : Fin s.card) : g k = (e (σ k) : ι) := by simp [g]
  have hg : Antitone (r ∘ g) := Tuple.antitone_sortDesc f
  have hle (k : Fin s.card) : r (g k) ≤ TauCeti.decreasingRearrangement r k := by
    apply TauCeti.le_decreasingRearrangement hr (s := (Finset.Iic k).map g)
    · simp
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact hg (Finset.mem_Iic.mp hj)
  have hsum_eq : ∑ i ∈ s, r i = ∑ k : Fin s.card, r (g k) := by
    rw [← Finset.sum_coe_sort s]
    refine (Fintype.sum_equiv (σ.trans e) _ _ fun k ↦ ?_).symm
    simp [hgk]
  rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun k _ ↦ hle k

omit [CompleteSpace H] in
/-- Elementary Parseval + AM-GM estimate: `∑' k, ‖⟪b k, y⟫‖ * ‖⟪x, b k⟫‖ ≤ ‖y‖ * ‖x‖`. -/
private theorem summable_and_tsum_norm_inner_mul_le {κ : Type*}
    (b : HilbertBasis κ ℂ H) (y x : H) :
    Summable (fun k ↦ ‖⟪b k, y⟫_ℂ‖ * ‖⟪x, b k⟫_ℂ‖) ∧
      ∑' k, ‖⟪b k, y⟫_ℂ‖ * ‖⟪x, b k⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ := by
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hx : x = 0
  · subst hx; simp
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h2xy : 0 < 2 * ‖x‖ * ‖y‖ := by positivity
  have hdom : ∀ k : κ, ‖⟪b k, y⟫_ℂ‖ * ‖⟪x, b k⟫_ℂ‖ ≤
      (‖x‖ ^ 2 * ‖⟪b k, y⟫_ℂ‖ ^ 2 + ‖y‖ ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2) / (2 * ‖x‖ * ‖y‖) := by
    intro k
    rw [le_div_iff₀ h2xy, norm_inner_symm x (b k)]
    have hsq : 0 ≤ (‖x‖ * ‖⟪b k, y⟫_ℂ‖ - ‖y‖ * ‖⟪b k, x⟫_ℂ‖) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_dom : Summable (fun k ↦
      (‖x‖ ^ 2 * ‖⟪b k, y⟫_ℂ‖ ^ 2 + ‖y‖ ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2) / (2 * ‖x‖ * ‖y‖)) :=
    (((b.summable_norm_sq_inner y).mul_left (‖x‖ ^ 2)).add
      ((b.summable_norm_sq_inner x).mul_left (‖y‖ ^ 2))).div_const (2 * ‖x‖ * ‖y‖)
  have hsumm : Summable (fun k ↦ ‖⟪b k, y⟫_ℂ‖ * ‖⟪x, b k⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hsum_dom
  refine ⟨hsumm, (hsumm.tsum_le_tsum hdom hsum_dom).trans ?_⟩
  rw [tsum_div_const, Summable.tsum_add ((b.summable_norm_sq_inner y).mul_left _)
      ((b.summable_norm_sq_inner x).mul_left _),
    tsum_mul_left, tsum_mul_left, b.tsum_norm_sq_inner y, b.tsum_norm_sq_inner x]
  rw [div_le_iff₀ h2xy]
  nlinarith

private lemma summable_prod_swap_comm {ι κ : Type*} (f : κ → ι → ℂ)
    (hcol : ∀ i, Summable (fun k ↦ ‖f k i‖))
    (htsum_col : Summable (fun i ↦ ∑' k, ‖f k i‖)) :
    (∀ k, Summable (fun i ↦ ‖f k i‖)) ∧
      Summable (fun k ↦ ∑' i, ‖f k i‖) ∧
      (∑' k, ∑' i, ‖f k i‖ = ∑' i, ∑' k, ‖f k i‖) ∧
      (∑' k, ∑' i, f k i = ∑' i, ∑' k, f k i) := by
  have hprod_norm' : Summable (fun q : ι × κ ↦ ‖f q.2 q.1‖) :=
    (summable_prod_of_nonneg (f := fun q : ι × κ ↦ ‖f q.2 q.1‖)
      (fun _ ↦ norm_nonneg _)).mpr ⟨hcol, htsum_col⟩
  have hprod_norm : Summable (fun p : κ × ι ↦ ‖f p.1 p.2‖) :=
    (Equiv.prodComm κ ι).summable_iff.mpr hprod_norm'
  obtain ⟨hrow, hsum_row⟩ :=
    (summable_prod_of_nonneg (f := fun p : κ × ι ↦ ‖f p.1 p.2‖)
      (fun _ ↦ norm_nonneg _)).mp hprod_norm
  have hprod : Summable (fun p : κ × ι ↦ f p.1 p.2) := hprod_norm.of_norm
  have hprod' : Summable (fun q : ι × κ ↦ f q.2 q.1) := hprod_norm'.of_norm
  refine ⟨hrow, hsum_row, ?_, ?_⟩
  · calc ∑' k, ∑' i, ‖f k i‖
        = ∑' p : κ × ι, ‖f p.1 p.2‖ := (hprod_norm.tsum_prod' hrow).symm
      _ = ∑' q : ι × κ, ‖f q.2 q.1‖ :=
          (Equiv.prodComm κ ι).tsum_eq (fun q : ι × κ ↦ ‖f q.2 q.1‖)
      _ = ∑' i, ∑' k, ‖f k i‖ := hprod_norm'.tsum_prod' hcol
  · calc ∑' k, ∑' i, f k i
        = ∑' p : κ × ι, f p.1 p.2 := (hprod.tsum_prod' fun k ↦ (hrow k).of_norm).symm
      _ = ∑' q : ι × κ, f q.2 q.1 :=
          (Equiv.prodComm κ ι).tsum_eq (fun q : ι × κ ↦ f q.2 q.1)
      _ = ∑' i, ∑' k, f k i := hprod'.tsum_prod' fun i ↦ (hcol i).of_norm

omit [CompleteSpace H] in
/-- If `T` is a rank-one series `∑' i, |yᵢ⟩⟨xᵢ|` with `∑' i, ‖yᵢ‖ ‖xᵢ‖ < ∞`, then in every
Hilbert basis `b` the diagonal entries are absolutely summable, `operatorTraceOn b T` equals
`∑' i, ⟪xᵢ, yᵢ⟫`, and the absolute trace sum is bounded by `∑' i, ‖yᵢ‖ ‖xᵢ‖`. -/
theorem operatorTraceOn_of_hasSum_rankOne {ι κ : Type*} {y x : ι → H} {T : H →L[ℂ] H}
    (hT : HasSum (fun i ↦ rankOne ℂ (y i) (x i)) T)
    (hnorm : Summable (fun i ↦ ‖y i‖ * ‖x i‖))
    (b : HilbertBasis κ ℂ H) :
    Summable (fun k ↦ ‖⟪b k, T (b k)⟫_ℂ‖) ∧
      operatorTraceOn b T = ∑' i, ⟪x i, y i⟫_ℂ ∧
      ∑' k, ‖⟪b k, T (b k)⟫_ℂ‖ ≤ ∑' i, ‖y i‖ * ‖x i‖ := by
  have hrow (k : κ) : HasSum (fun i ↦ ⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ) ⟪b k, T (b k)⟫_ℂ := by
    let evk : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H (b k)
    have h1 : HasSum (fun i ↦ rankOne ℂ (y i) (x i) (b k)) (T (b k)) :=
      hT.map evk.toLinearMap.toAddMonoidHom evk.continuous
    have h2 : HasSum (fun i ↦ ⟪b k, rankOne ℂ (y i) (x i) (b k)⟫_ℂ) ⟪b k, T (b k)⟫_ℂ :=
      h1.map (innerSL ℂ (b k)).toLinearMap.toAddMonoidHom (innerSL ℂ (b k)).continuous
    refine h2.congr_fun fun i ↦ ?_
    simp [rankOne_apply, mul_comm]
  have hcol_norm (i : ι) : Summable (fun k ↦ ‖⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ‖) := by
    simpa only [norm_mul] using (summable_and_tsum_norm_inner_mul_le b (y i) (x i)).1
  have hcol_bound (i : ι) : ∑' k, ‖⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ‖ ≤ ‖y i‖ * ‖x i‖ := by
    simpa only [norm_mul] using (summable_and_tsum_norm_inner_mul_le b (y i) (x i)).2
  have htsum_col : Summable (fun i ↦ ∑' k, ‖⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hcol_bound hnorm
  obtain ⟨hrow_norm, hsum_row_norm, hcomm_norm, hcomm⟩ :=
    summable_prod_swap_comm (fun k i ↦ ⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ) hcol_norm htsum_col
  have hdiag_le (k : κ) : ‖⟪b k, T (b k)⟫_ℂ‖ ≤ ∑' i, ‖⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ‖ := by
    rw [← (hrow k).tsum_eq]
    exact norm_tsum_le_tsum_norm (hrow_norm k)
  have hsumm_diag : Summable (fun k ↦ ‖⟪b k, T (b k)⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiag_le hsum_row_norm
  have hle_total : ∑' k, ‖⟪b k, T (b k)⟫_ℂ‖ ≤ ∑' i, ‖y i‖ * ‖x i‖ := by
    calc ∑' k, ‖⟪b k, T (b k)⟫_ℂ‖
        ≤ ∑' k, ∑' i, ‖⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ‖ :=
            hsumm_diag.tsum_le_tsum hdiag_le hsum_row_norm
      _ = ∑' i, ∑' k, ‖⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ‖ := hcomm_norm
      _ ≤ ∑' i, ‖y i‖ * ‖x i‖ := htsum_col.tsum_le_tsum hcol_bound hnorm
  have htr : operatorTraceOn b T = ∑' i, ⟪x i, y i⟫_ℂ := by
    rw [operatorTraceOn_def]
    calc ∑' k, ⟪b k, T (b k)⟫_ℂ
        = ∑' k, ∑' i, ⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ := tsum_congr fun k ↦ (hrow k).tsum_eq.symm
      _ = ∑' i, ∑' k, ⟪b k, y i⟫_ℂ * ⟪x i, b k⟫_ℂ := hcomm
      _ = ∑' i, ⟪x i, y i⟫_ℂ := by
          refine tsum_congr fun i ↦ ?_
          have hp := b.hasSum_inner_mul_inner (x i) (y i)
          simpa only [mul_comm] using hp.tsum_eq
  exact ⟨hsumm_diag, htr, hle_total⟩

/-- Characterization of `IsTraceClass` via finiteness of the nuclear gauge. -/
theorem isTraceClass_iff_nuclearENorm_ne_top (T : H →L[ℂ] H) :
    IsTraceClass T ↔ T.nuclearENorm ≠ ∞ := by
  rw [isTraceClass_iff, ← ContinuousLinearMap.nuclearENorm_ne_top_iff_summable]

/-- Nuclear gauge of a trace-class operator is finite. -/
theorem isTraceClass_nuclearENorm_ne_top {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    T.nuclearENorm ≠ ∞ :=
  (isTraceClass_iff_nuclearENorm_ne_top T).mp hT

/-- Every trace-class operator admits a rank-one expansion `∑' i, |yᵢ⟩⟨xᵢ|` with
`∑' i, ‖yᵢ‖ ‖xᵢ‖ ≤ T.nuclearENorm.toReal`. -/
theorem isTraceClass_exists_hasSum_rankOne {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ∃ (ι : Type u) (y x : ι → H),
      HasSum (fun i ↦ rankOne ℂ (y i) (x i)) T ∧
      Summable (fun i ↦ ‖y i‖ * ‖x i‖) ∧
      ∑' i, ‖y i‖ * ‖x i‖ ≤ T.nuclearENorm.toReal := by
  have hcomp : IsCompactOperator T :=
    isCompactOperator_of_nuclearENorm_ne_top (isTraceClass_nuclearENorm_ne_top hT)
  obtain ⟨ι, e, f, σ, _, he, hf, hσpos, hσ0, hsum, hsing⟩ := hcomp.exists_orthonormal_hasSum_rankOne
  have hsumm_sv : Summable (fun n ↦ (T.singularValue n : ℝ)) :=
    NNReal.summable_coe.mpr ((isTraceClass_iff T).mp hT)
  have htr_sv : ∑' n, (T.singularValue n : ℝ) = T.nuclearENorm.toReal := by
    rw [nuclearENorm_def, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.coe_ne_top)]
    rfl
  have hσ_summ : Summable σ := by
    refine summable_of_sum_le (c := T.nuclearENorm.toReal) (fun i ↦ (hσpos i).le) fun s ↦ ?_
    calc ∑ i ∈ s, σ i
        ≤ ∑ k ∈ Finset.range s.card, TauCeti.decreasingRearrangement σ k :=
          sum_le_sum_decreasingRearrangement hσ0.bddAbove_range_of_cofinite s
      _ = ∑ k ∈ Finset.range s.card, (T.singularValue k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ (hsing k).symm
      _ ≤ ∑' k, (T.singularValue k : ℝ) :=
          hsumm_sv.sum_le_tsum (Finset.range s.card) (fun _ _ ↦ NNReal.coe_nonneg _)
      _ = T.nuclearENorm.toReal := htr_sv
  have hσ_le : ∑' i, σ i ≤ T.nuclearENorm.toReal := by
    refine hσ_summ.tsum_le_of_sum_le fun s ↦ ?_
    calc ∑ i ∈ s, σ i
        ≤ ∑ k ∈ Finset.range s.card, TauCeti.decreasingRearrangement σ k :=
          sum_le_sum_decreasingRearrangement hσ0.bddAbove_range_of_cofinite s
      _ = ∑ k ∈ Finset.range s.card, (T.singularValue k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ (hsing k).symm
      _ ≤ ∑' k, (T.singularValue k : ℝ) :=
          hsumm_sv.sum_le_tsum (Finset.range s.card) (fun _ _ ↦ NNReal.coe_nonneg _)
      _ = T.nuclearENorm.toReal := htr_sv
  refine ⟨ι, fun i ↦ (σ i : ℂ) • f i, e, ?_, ?_, ?_⟩
  · refine hsum.congr_fun fun i ↦ ?_
    ext v; simp [rankOne_apply]
  · refine hσ_summ.congr fun i ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσpos i).le, hf.1 i, he.1 i,
      mul_one, mul_one]
  · convert hσ_le using 1
    refine tsum_congr fun i ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσpos i).le, hf.1 i, he.1 i,
      mul_one, mul_one]

/-- Trace-class operators are closed under addition. -/
theorem isTraceClass_add {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    IsTraceClass (S + T) := by
  rw [isTraceClass_iff_nuclearENorm_ne_top]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨isTraceClass_nuclearENorm_ne_top hS,
      isTraceClass_nuclearENorm_ne_top hT⟩)
    (nuclearENorm_add_le S T)

/-- Trace-class operators are closed under scalar multiplication. -/
theorem isTraceClass_smul (c : ℂ) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (c • T) := by
  rw [isTraceClass_iff_nuclearENorm_ne_top, nuclearENorm_smul]
  exact ENNReal.mul_ne_top eNorm_ne_top (isTraceClass_nuclearENorm_ne_top hT)

/-- Trace-class operators are closed under negation. -/
theorem isTraceClass_neg {T : H →L[ℂ] H} (hT : IsTraceClass T) : IsTraceClass (-T) := by
  rw [isTraceClass_iff_nuclearENorm_ne_top, nuclearENorm_neg]
  exact isTraceClass_nuclearENorm_ne_top hT

/-- Trace-class operators are closed under subtraction. -/
theorem isTraceClass_sub {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    IsTraceClass (S - T) := by
  simpa only [sub_eq_add_neg] using isTraceClass_add hS (isTraceClass_neg hT)

/-- Trace-class operators are closed under finite sums. -/
theorem isTraceClass_sum {ι : Type*} (s : Finset ι) {T : ι → H →L[ℂ] H}
    (hT : ∀ i ∈ s, IsTraceClass (T i)) : IsTraceClass (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isTraceClass_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isTraceClass_add (hT a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

/-- Left ideal property of trace-class operators. -/
theorem isTraceClass_mul_left (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (A * T) := by
  rw [isTraceClass_iff_nuclearENorm_ne_top]
  have hle := nuclearENorm_comp_comp_le A T (ContinuousLinearMap.id ℂ H)
  have hne : ‖A‖ₑ * T.nuclearENorm * ‖ContinuousLinearMap.id ℂ H‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top eNorm_ne_top (isTraceClass_nuclearENorm_ne_top hT)) eNorm_ne_top
  exact ne_top_of_le_ne_top hne (by simpa [mul_def] using hle)

/-- Right ideal property of trace-class operators. -/
theorem isTraceClass_mul_right {T : H →L[ℂ] H} (hT : IsTraceClass T) (B : H →L[ℂ] H) :
    IsTraceClass (T * B) := by
  rw [isTraceClass_iff_nuclearENorm_ne_top]
  have hle := nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H) T B
  have hne : ‖ContinuousLinearMap.id ℂ H‖ₑ * T.nuclearENorm * ‖B‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top eNorm_ne_top (isTraceClass_nuclearENorm_ne_top hT)) eNorm_ne_top
  exact ne_top_of_le_ne_top hne (by simpa [mul_def] using hle)

/-- Two-sided nuclear norm bound in `ℝ`. -/
theorem nuclearENorm_toReal_mul_le (A T B : H →L[ℂ] H) (hT : IsTraceClass T) :
    (A * T * B).nuclearENorm.toReal ≤ ‖A‖ * T.nuclearENorm.toReal * ‖B‖ := by
  have hle : (A * T * B).nuclearENorm ≤ ‖A‖ₑ * T.nuclearENorm * ‖B‖ₑ := by
    simpa [mul_def, ContinuousLinearMap.comp_assoc] using nuclearENorm_comp_comp_le A T B
  have hne : ‖A‖ₑ * T.nuclearENorm * ‖B‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top eNorm_ne_top (isTraceClass_nuclearENorm_ne_top hT)) eNorm_ne_top
  have := ENNReal.toReal_mono hne hle
  simpa [ENNReal.toReal_mul] using this

/-- Adjoint invariance of `IsTraceClass`. -/
theorem isTraceClass_adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) : IsTraceClass T.adjoint := by
  rw [isTraceClass_iff_nuclearENorm_ne_top, nuclearENorm_adjoint]
  exact isTraceClass_nuclearENorm_ne_top hT

/-- Absolute summability of diagonal matrix entries of a trace-class operator in any basis. -/
theorem isTraceClass_summable_norm_inner {κ : Type*} {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (b : HilbertBasis κ ℂ H) : Summable (fun k ↦ ‖⟪b k, T (b k)⟫_ℂ‖) := by
  obtain ⟨_, _, _, hsum, hnorm, _⟩ := isTraceClass_exists_hasSum_rankOne hT
  exact (operatorTraceOn_of_hasSum_rankOne hsum hnorm b).1

/-- Summability of diagonal matrix entries of a trace-class operator in any basis. -/
theorem isTraceClass_summable_inner {κ : Type*} {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (b : HilbertBasis κ ℂ H) : Summable (fun k ↦ ⟪b k, T (b k)⟫_ℂ) :=
  (isTraceClass_summable_norm_inner hT b).of_norm

/-- Basis independence of the operator trace on trace-class operators. -/
theorem operatorTraceOn_eq_hilbertTrace {κ : Type*} {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (b : HilbertBasis κ ℂ H) :
    operatorTraceOn b T = hilbertTrace T := by
  obtain ⟨_, _, _, hsum, hnorm, _⟩ := isTraceClass_exists_hasSum_rankOne hT
  rw [hilbertTrace_def, (operatorTraceOn_of_hasSum_rankOne hsum hnorm b).2.1,
    (operatorTraceOn_of_hasSum_rankOne hsum hnorm _).2.1]

/-- Nuclear norm bound on the Hilbert trace: `‖Tr(T)‖ ≤ ν(T)`. -/
theorem norm_hilbertTrace_le {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ‖hilbertTrace T‖ ≤ T.nuclearENorm.toReal := by
  obtain ⟨_, _, _, hsum, hnorm, hle⟩ := isTraceClass_exists_hasSum_rankOne hT
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have htr := operatorTraceOn_of_hasSum_rankOne hsum hnorm b
  rw [hilbertTrace_def, operatorTraceOn_def]
  exact (norm_tsum_le_tsum_norm htr.1).trans (htr.2.2.trans hle)

/-- Additivity of `hilbertTrace` on trace-class operators. -/
theorem hilbertTrace_add {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    hilbertTrace (S + T) = hilbertTrace S + hilbertTrace T := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  simp only [hilbertTrace_def, operatorTraceOn_def, add_apply, inner_add_right]
  exact (isTraceClass_summable_inner hS b).tsum_add (isTraceClass_summable_inner hT b)

/-- Scalar linearity of `hilbertTrace`. -/
theorem hilbertTrace_smul (c : ℂ) (T : H →L[ℂ] H) :
    hilbertTrace (c • T) = c * hilbertTrace T := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  simp only [hilbertTrace_def, operatorTraceOn_def, smul_apply, inner_smul_right, tsum_mul_left]

/-- Negation of `hilbertTrace`. -/
theorem hilbertTrace_neg (T : H →L[ℂ] H) : hilbertTrace (-T) = -hilbertTrace T := by
  simpa using hilbertTrace_smul (-1 : ℂ) T

/-- Subtraction of `hilbertTrace` on trace-class operators. -/
theorem hilbertTrace_sub {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    hilbertTrace (S - T) = hilbertTrace S - hilbertTrace T := by
  rw [sub_eq_add_neg, hilbertTrace_add hS (isTraceClass_neg hT), hilbertTrace_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `hilbertTrace` on trace-class operators. -/
theorem hilbertTrace_sum {ι : Type*} (s : Finset ι) {T : ι → H →L[ℂ] H}
    (hT : ∀ i ∈ s, IsTraceClass (T i)) :
    hilbertTrace (∑ i ∈ s, T i) = ∑ i ∈ s, hilbertTrace (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hilbertTrace_add (hT a (Finset.mem_insert_self a s))
          (isTraceClass_sum s fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)]

/-- **Cyclicity of the Hilbert trace**: `Tr(A T) = Tr(T A)` for bounded `A` and trace-class `T`. -/
theorem hilbertTrace_mul_comm (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    hilbertTrace (A * T) = hilbertTrace (T * A) := by
  obtain ⟨ι, y, x, hsum, hnorm, _⟩ := isTraceClass_exists_hasSum_rankOne hT
  have hAT : HasSum (fun i ↦ rankOne ℂ (A (y i)) (x i)) (A * T) := by
    let lmul : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) A
    have h := hsum.map lmul.toLinearMap.toAddMonoidHom lmul.continuous
    refine h.congr_fun fun i ↦ ?_
    ext v; simp [lmul, mul_apply_eq_comp, rankOne_apply]
  have hAT_norm : Summable (fun i ↦ ‖A (y i)‖ * ‖x i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun i ↦ mul_le_mul_of_nonneg_right (A.le_opNorm (y i)) (norm_nonneg _))
      (hnorm.mul_left ‖A‖ |> fun h ↦ by simpa only [mul_assoc] using h)
  have hTA : HasSum (fun i ↦ rankOne ℂ (y i) (A.adjoint (x i))) (T * A) := by
    let rmul : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip A
    have h := hsum.map rmul.toLinearMap.toAddMonoidHom rmul.continuous
    refine h.congr_fun fun i ↦ ?_
    ext v; simp [rmul, mul_apply_eq_comp, rankOne_apply, adjoint_inner_left]
  have hTA_norm : Summable (fun i ↦ ‖y i‖ * ‖A.adjoint (x i)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun i ↦ mul_le_mul_of_nonneg_left
        ((A.adjoint.le_opNorm (x i)).trans (by rw [LinearIsometryEquiv.norm_map]))
        (norm_nonneg _))
      (hnorm.mul_left ‖A‖ |> fun h ↦ by
        refine h.congr fun i ↦ ?_; ring)
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  rw [hilbertTrace_def, hilbertTrace_def,
    (operatorTraceOn_of_hasSum_rankOne hAT hAT_norm b).2.1,
    (operatorTraceOn_of_hasSum_rankOne hTA hTA_norm b).2.1]
  refine tsum_congr fun i ↦ ?_
  rw [adjoint_inner_left]

/-- Continuous linear functional `W ↦ Tr(W * K)` for a fixed trace-class operator `K`. -/
@[expose] def traceMulCLM (K : H →L[ℂ] H) (hK : IsTraceClass K) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun W := hilbertTrace (W * K)
      map_add' W₁ W₂ := by
        rw [add_mul, hilbertTrace_add (isTraceClass_mul_left W₁ hK) (isTraceClass_mul_left W₂ hK)]
      map_smul' c W := by
        rw [smul_mul_assoc, hilbertTrace_smul]; rfl }
    K.nuclearENorm.toReal
    fun W ↦ by
      change ‖hilbertTrace (W * K)‖ ≤ K.nuclearENorm.toReal * ‖W‖
      calc ‖hilbertTrace (W * K)‖
          ≤ (W * K).nuclearENorm.toReal := norm_hilbertTrace_le (isTraceClass_mul_left W hK)
        _ ≤ ‖W‖ * K.nuclearENorm.toReal * ‖(1 : H →L[ℂ] H)‖ := by
            simpa only [mul_one] using nuclearENorm_toReal_mul_le W K 1 hK
        _ ≤ K.nuclearENorm.toReal * ‖W‖ := by
            have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
            have hnn : 0 ≤ ‖W‖ * K.nuclearENorm.toReal := by positivity
            nlinarith

@[simp] theorem traceMulCLM_apply (K : H →L[ℂ] H) (hK : IsTraceClass K) (W : H →L[ℂ] H) :
    traceMulCLM K hK W = hilbertTrace (W * K) := rfl

/-- Continuous linear functional `W ↦ Tr(K * W)` for a fixed trace-class operator `K`. -/
@[expose] def mulTraceCLM (K : H →L[ℂ] H) (hK : IsTraceClass K) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun W := hilbertTrace (K * W)
      map_add' W₁ W₂ := by
        rw [mul_add, hilbertTrace_add (isTraceClass_mul_right hK W₁) (isTraceClass_mul_right hK W₂)]
      map_smul' c W := by
        rw [mul_smul_comm, hilbertTrace_smul]; rfl }
    K.nuclearENorm.toReal
    fun W ↦ by
      change ‖hilbertTrace (K * W)‖ ≤ K.nuclearENorm.toReal * ‖W‖
      rw [← hilbertTrace_mul_comm W hK]
      simpa using (traceMulCLM K hK).le_opNorm W |> le_trans <|
        mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _)
          (norm_nonneg W)

@[simp] theorem mulTraceCLM_apply (K : H →L[ℂ] H) (hK : IsTraceClass K) (W : H →L[ℂ] H) :
    mulTraceCLM K hK W = hilbertTrace (K * W) := rfl

/-- Finite-rank operators are trace-class. -/
theorem isTraceClass_of_finiteDimensional_range {T : H →L[ℂ] H}
    (hT : FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))) : IsTraceClass T := by
  rw [isTraceClass_iff_nuclearENorm_ne_top]
  exact nuclearENorm_ne_top_of_rank_le T (k := Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)))
    (by rw [LinearMap.rank, Module.finrank_eq_rank])

/-- Construct an `ℓ^∞` sequence from a bounded family `c : κ → ℂ`. -/
@[expose] def mkLinfty {κ : Type*} (c : κ → ℂ) {M : ℝ} (hM : ∀ k, ‖c k‖ ≤ M) : ℓ^∞(κ, ℂ) :=
  ⟨c, _root_.memℓp_infty ⟨M, Set.forall_mem_range.mpr hM⟩⟩

@[simp] theorem mkLinfty_apply {κ : Type*} (c : κ → ℂ) {M : ℝ} (hM : ∀ k, ‖c k‖ ≤ M) (k : κ) :
    mkLinfty c hM k = c k := rfl

/-- Bounded diagonal operator on `H` with eigenvalues `d : ℓ^∞(κ, ℂ)` in a Hilbert basis `b`. -/
@[expose] def hilbertDiag {κ : Type*} (b : HilbertBasis κ ℂ H) (d : ℓ^∞(κ, ℂ)) : H →L[ℂ] H :=
  b.repr.symm.conjStarAlgEquiv (lp.diagonalCLM (p := 2) d)

theorem hilbertDiag_def {κ : Type*} (b : HilbertBasis κ ℂ H) (d : ℓ^∞(κ, ℂ)) :
    hilbertDiag b d = b.repr.symm.conjStarAlgEquiv (lp.diagonalCLM (p := 2) d) := rfl

@[simp] theorem hilbertDiag_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H)
    (d : ℓ^∞(κ, ℂ)) (k : κ) :
    hilbertDiag b d (b k) = d k • b k := by
  classical
  rw [hilbertDiag_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have h1 : b.repr (b k) = lp.single 2 k 1 := by
    ext j
    rw [b.repr_apply_apply, lp.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp [b.orthonormal.1 j]
    · simp [hjk, b.orthonormal.inner_eq_zero hjk]
  simp only [LinearIsometryEquiv.symm_symm, h1, lp.diagonalCLM_single, mul_one]
  have h2 : lp.single (E := fun _ : κ ↦ ℂ) 2 k (d k) =
      d k • lp.single (E := fun _ : κ ↦ ℂ) 2 k (1 : ℂ) := by
    ext j
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    by_cases hjk : j = k <;> simp [hjk]
  rw [h2, map_smul, ← h1, b.repr.symm_apply_apply]

theorem inner_basis_hilbertDiag {κ : Type*} (b : HilbertBasis κ ℂ H)
    (d : ℓ^∞(κ, ℂ)) (k : κ) (x : H) :
    ⟪b k, hilbertDiag b d x⟫_ℂ = d k * ⟪b k, x⟫_ℂ := by
  rw [hilbertDiag_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    ← b.repr_apply_apply, b.repr.apply_symm_apply, LinearIsometryEquiv.symm_symm,
    lp.diagonalCLM_apply, b.repr_apply_apply]

@[simp] theorem norm_hilbertDiag {κ : Type*} (b : HilbertBasis κ ℂ H) (d : ℓ^∞(κ, ℂ)) :
    ‖hilbertDiag b d‖ = ‖d‖ := by
  rw [hilbertDiag_def]
  have hle1 : ‖b.repr.symm.conjStarAlgEquiv (lp.diagonalCLM (p := 2) d)‖ ≤
      ‖lp.diagonalCLM (p := 2) d‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map]
      simpa [LinearIsometryEquiv.norm_map] using (lp.diagonalCLM (p := 2) d).le_opNorm (b.repr x)
  have hle2 : ‖lp.diagonalCLM (p := 2) d‖ ≤
      ‖b.repr.symm.conjStarAlgEquiv (lp.diagonalCLM (p := 2) d)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have h := (b.repr.symm.conjStarAlgEquiv (lp.diagonalCLM (p := 2) d)).le_opNorm (b.repr.symm x)
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
        b.repr.apply_symm_apply, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
      exact h
  exact (le_antisymm hle1 hle2).trans (lp.norm_diagonalCLM d)

theorem norm_hilbertDiag_le {κ : Type*} (b : HilbertBasis κ ℂ H) (d : ℓ^∞(κ, ℂ))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k, ‖d k‖ ≤ M) : ‖hilbertDiag b d‖ ≤ M := by
  rw [norm_hilbertDiag]
  exact lp.norm_le_of_forall_le hM0 hM

@[simp] theorem hilbertDiag_mul {κ : Type*} (b : HilbertBasis κ ℂ H) (d₁ d₂ : ℓ^∞(κ, ℂ)) :
    hilbertDiag b d₁ * hilbertDiag b d₂ = hilbertDiag b (d₁ * d₂) := by
  rw [hilbertDiag_def, hilbertDiag_def, hilbertDiag_def, ← map_mul, mul_def, ← lp.diagonalCLM_mul]

@[simp] theorem hilbertDiag_add {κ : Type*} (b : HilbertBasis κ ℂ H) (d₁ d₂ : ℓ^∞(κ, ℂ)) :
    hilbertDiag b d₁ + hilbertDiag b d₂ = hilbertDiag b (d₁ + d₂) := by
  rw [hilbertDiag_def, hilbertDiag_def, hilbertDiag_def, ← map_add, ← lp.diagonalCLM_add]

@[simp] theorem hilbertDiag_smul {κ : Type*} (b : HilbertBasis κ ℂ H) (c : ℂ) (d : ℓ^∞(κ, ℂ)) :
    c • hilbertDiag b d = hilbertDiag b (c • d) := by
  rw [hilbertDiag_def, hilbertDiag_def, ← map_smul, ← lp.diagonalCLM_smul]

@[simp] theorem hilbertDiag_one {κ : Type*} (b : HilbertBasis κ ℂ H) :
    hilbertDiag b (1 : ℓ^∞(κ, ℂ)) = 1 := by
  rw [hilbertDiag_def, lp.diagonalCLM_one]
  exact map_one b.repr.symm.conjStarAlgEquiv

omit [CompleteSpace H] in
/-- Extensionality of bounded operators on a Hilbert basis. -/
theorem ext_on_hilbertBasis {κ : Type*} (b : HilbertBasis κ ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ k, S (b k) = T (b k)) : S = T := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hS := (b.hasSum_repr x).map S.toLinearMap.toAddMonoidHom S.continuous
  have hT := (b.hasSum_repr x).map T.toLinearMap.toAddMonoidHom T.continuous
  exact hS.unique (hT.congr_fun fun k ↦ by
    change S (b.repr x k • b k) = T (b.repr x k • b k)
    rw [map_smul, map_smul, h k])

/-- Adjoint of `hilbertDiag b d` has conjugated eigenvalues. -/
theorem hilbertDiag_adjoint {κ : Type*} (b : HilbertBasis κ ℂ H) (d : ℓ^∞(κ, ℂ))
    (hd : ℓ^∞(κ, ℂ)) (heq : ∀ k, hd k = star (d k)) :
    (hilbertDiag b d).adjoint = hilbertDiag b hd := by
  refine ContinuousLinearMap.ext fun x ↦ b.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, adjoint_inner_right, hilbertDiag_apply_basis,
    inner_smul_left, inner_basis_hilbertDiag, heq k, RCLike.star_def]

/-- A diagonal operator with summable eigenvalues is a norm-convergent rank-one sum, is
trace-class, has nuclear norm at most `∑' k, ‖d k‖`, and has trace `∑' k, d k`. -/
theorem hasSum_rankOne_hilbertDiag {κ : Type*} (b : HilbertBasis κ ℂ H) (d : ℓ^∞(κ, ℂ))
    (hs : Summable (fun k ↦ ‖d k‖)) :
    HasSum (fun k ↦ rankOne ℂ (d k • b k) (b k)) (hilbertDiag b d) := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hnull : Tendsto (fun k ↦ ‖d k‖) cofinite (𝓝 0) := hs.tendsto_cofinite_zero
  have hfin : {k : κ | ε / 2 ≤ ‖d k‖}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hnull.eventually_lt_const (half_pos hε)
  refine ⟨hfin.toFinset, fun s hs' ↦ ?_⟩
  have hsub : hilbertDiag b d - ∑ k ∈ s, rankOne ℂ (d k • b k) (b k) =
      hilbertDiag b (mkLinfty (fun k ↦ if k ∈ s then 0 else d k) (M := ‖d‖) fun k ↦ by
        split_ifs
        · exact norm_zero.le.trans (norm_nonneg d)
        · exact lp.norm_apply_le_norm ENNReal.top_ne_zero d k) := by
    refine ext_on_hilbertBasis b fun k ↦ ?_
    simp only [sub_apply, sum_apply, hilbertDiag_apply_basis, rankOne_apply, mkLinfty_apply]
    have hsum_k : ∑ j ∈ s, ⟪b j, b k⟫_ℂ • (d j • b j) =
        if k ∈ s then d k • b k else 0 := by
      by_cases hk : k ∈ s
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp [b.orthonormal.1 k]
        · intro j _ hjk; simp [b.orthonormal.inner_eq_zero hjk]
        · intro h; exact absurd hk h
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        simp [b.orthonormal.inner_eq_zero hjk]
    rw [hsum_k]
    split_ifs <;> simp
  rw [dist_eq_norm, norm_sub_rev, hsub]
  refine (norm_hilbertDiag_le b _ (half_pos hε).le fun k ↦ ?_).trans_lt (half_lt_self hε)
  simp only [mkLinfty_apply]
  split_ifs with hk
  · exact norm_zero.le.trans (half_pos hε).le
  · have hnot : k ∉ hfin.toFinset := fun h ↦ hk (hs' h)
    exact le_of_lt (lt_of_not_ge (by simpa using hnot))

/-- Trace-class membership, nuclear norm bound, and exact trace of a summable diagonal operator. -/
theorem isTraceClass_hilbertDiag {κ : Type*} (b : HilbertBasis κ ℂ H) (d : ℓ^∞(κ, ℂ))
    (hs : Summable (fun k ↦ ‖d k‖)) :
    IsTraceClass (hilbertDiag b d) ∧
      (hilbertDiag b d).nuclearENorm.toReal ≤ ∑' k, ‖d k‖ ∧
      hilbertTrace (hilbertDiag b d) = ∑' k, d k := by
  have hsum := hasSum_rankOne_hilbertDiag b d hs
  have hnucl : (hilbertDiag b d).nuclearENorm ≤ ∑' k, ‖d k‖ₑ := by
    refine (nuclearENorm_le_tsum_of_hasSum hsum).trans ?_
    refine le_of_eq (tsum_congr fun k ↦ ?_)
    have hrank : rankOne ℂ (d k • b k) (b k) =
        (innerSL ℂ (b k)).smulRight (d k • b k) := by
      ext v
      rw [rankOne_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [hrank, nuclearENorm_smulRight]
    have h1 : ‖innerSL ℂ (b k)‖ₑ = 1 := by
      rw [← ofReal_norm, innerSL_apply_norm, b.orthonormal.1 k, ENNReal.ofReal_one]
    rw [h1, one_mul, eNorm_smul, ← ofReal_norm (b k), b.orthonormal.1 k, ENNReal.ofReal_one,
      mul_one]
  have hfin : (∑' k, ‖d k‖ₑ) ≠ ∞ := by
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have htc : IsTraceClass (hilbertDiag b d) :=
    (isTraceClass_iff_nuclearENorm_ne_top _).mpr (ne_top_of_le_ne_top hfin hnucl)
  have hle : (hilbertDiag b d).nuclearENorm.toReal ≤ ∑' k, ‖d k‖ := by
    have := ENNReal.toReal_mono hfin hnucl
    simp_rw [← ofReal_norm] at this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)] at this
    exact this
  have htr : hilbertTrace (hilbertDiag b d) = ∑' k, d k := by
    rw [← operatorTraceOn_eq_hilbertTrace htc b, operatorTraceOn_def]
    refine tsum_congr fun k ↦ ?_
    rw [hilbertDiag_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp
  exact ⟨htc, hle, htr⟩

end TraceClassCalculus

/-! ### 2. Continuous Functional Calculus on Eigenvectors -/

section CFCEigenvector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed `⋆`-subalgebra of operators commuting with the rank-one projection `|v⟩⟨v|`. -/
private def commutantRankOne (v : H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {X : H →L[ℂ] H | Commute X (rankOne ℂ v v)}
  mul_mem' hX hY := hX.mul_left hY
  one_mem' := Commute.one_left _
  add_mem' hX hY := hX.add_left hY
  zero_mem' := Commute.zero_left _
  algebraMap_mem' c := by
    change Commute (algebraMap ℂ (H →L[ℂ] H) c) (rankOne ℂ v v)
    exact Algebra.commute_algebraMap_left c _
  star_mem' {X} hX := by
    have hP : star (rankOne ℂ v v) = rankOne ℂ v v := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
      rw [adjoint_inner_right, rankOne_apply, rankOne_apply, inner_smul_left, inner_smul_right]
      rw [← inner_conj_symm x v, mul_comm]
    have hX' : X * rankOne ℂ v v = rankOne ℂ v v * X := hX
    change star X * rankOne ℂ v v = rankOne ℂ v v * star X
    rw [← hP, ← star_mul, ← star_mul, hX']

/-- Real `⋆`-subalgebra of operators commuting with the rank-one projection `|v⟩⟨v|`. -/
private def commutantRankOneReal (v : H) : StarSubalgebra ℝ (H →L[ℂ] H) where
  carrier := {X : H →L[ℂ] H | Commute X (rankOne ℂ v v)}
  mul_mem' hX hY := hX.mul_left hY
  one_mem' := Commute.one_left _
  add_mem' hX hY := hX.add_left hY
  zero_mem' := Commute.zero_left _
  algebraMap_mem' r := by
    change Commute (algebraMap ℝ (H →L[ℂ] H) r) (rankOne ℂ v v)
    exact Algebra.commute_algebraMap_left r _
  star_mem' {X} hX := (commutantRankOne v).star_mem' hX

private theorem isClosed_commutantRankOne (v : H) :
    IsClosed (commutantRankOne v : Set (H →L[ℂ] H)) := by
  have h : (commutantRankOne v : Set (H →L[ℂ] H)) =
      {X : H →L[ℂ] H | X * rankOne ℂ v v = rankOne ℂ v v * X} := rfl
  rw [h]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

private theorem isClosed_commutantRankOneReal (v : H) :
    IsClosed (commutantRankOneReal v : Set (H →L[ℂ] H)) :=
  isClosed_commutantRankOne v

/-- Evaluation `X ↦ ⟪v, X v⟫_ℂ` is a continuous unital `⋆`-algebra homomorphism on the commutant
of `|v⟩⟨v|` for a unit vector `v`. -/
private def evalCommutantRankOne {v : H} (hv : ‖v‖ = 1) :
    commutantRankOne v →⋆ₐ[ℂ] ℂ where
  toFun X := ⟪v, X.1 v⟫_ℂ
  map_one' := by simp [inner_self_eq_norm_sq_to_K, hv]
  map_mul' X Y := by
    change ⟪v, X.1 (Y.1 v)⟫_ℂ = ⟪v, X.1 v⟫_ℂ * ⟪v, Y.1 v⟫_ℂ
    have hYv : Y.1 v = ⟪v, Y.1 v⟫_ℂ • v := by
      have hcomm := congrArg (fun L : H →L[ℂ] H ↦ L v) Y.2
      simp only [mul_apply_eq_comp, rankOne_apply, inner_self_eq_norm_sq_to_K, hv] at hcomm
      simpa using hcomm
    conv_lhs => rw [hYv]
    rw [map_smul, inner_smul_right, mul_comm]
  map_zero' := by simp
  map_add' X Y := by change ⟪v, X.1 v + Y.1 v⟫_ℂ = _; exact inner_add_right _ _ _
  commutes' c := by
    change ⟪v, (algebraMap ℂ (H →L[ℂ] H) c) v⟫_ℂ = c
    simp [ContinuousLinearMap.algebraMap_apply, inner_self_eq_norm_sq_to_K, hv]
  map_star' X := by
    change ⟪v, (star X.1) v⟫_ℂ = star ⟪v, X.1 v⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_right, RCLike.star_def, inner_conj_symm]

private def evalCommutantRankOneReal {v : H} (hv : ‖v‖ = 1) :
    commutantRankOneReal v →⋆ₐ[ℝ] ℂ where
  toFun X := ⟪v, X.1 v⟫_ℂ
  map_one' := (evalCommutantRankOne hv).map_one'
  map_mul' X Y := (evalCommutantRankOne hv).map_mul' ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩
  map_zero' := (evalCommutantRankOne hv).map_zero'
  map_add' X Y := (evalCommutantRankOne hv).map_add' ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩
  commutes' r := by
    change ⟪v, (algebraMap ℝ (H →L[ℂ] H) r) v⟫_ℂ = algebraMap ℝ ℂ r
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H)]
    simp [ContinuousLinearMap.algebraMap_apply, inner_self_eq_norm_sq_to_K, hv]
  map_star' X := (evalCommutantRankOne hv).map_star' ⟨X.1, X.2⟩

private theorem continuous_evalCommutantRankOne {v : H} (hv : ‖v‖ = 1) :
    Continuous (evalCommutantRankOne hv) :=
  (innerSL ℂ v).continuous.comp
    ((ContinuousLinearMap.apply ℂ H v).continuous.comp continuous_subtype_val)

private theorem continuous_evalCommutantRankOneReal {v : H} (hv : ‖v‖ = 1) :
    Continuous (evalCommutantRankOneReal hv) :=
  (innerSL ℂ v).continuous.comp
    ((ContinuousLinearMap.apply ℂ H v).continuous.comp continuous_subtype_val)

private theorem mem_commutantRankOne_of_selfAdjoint_eigenvector {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {v : H} {μ : ℝ} (heig : T v = (μ : ℂ) • v) :
    T ∈ commutantRankOne v := by
  change T * rankOne ℂ v v = rankOne ℂ v v * T
  ext x
  simp only [mul_apply_eq_comp, rankOne_apply, map_smul, heig]
  have hadj : ⟪v, T x⟫_ℂ = (μ : ℂ) * ⟪v, x⟫_ℂ := by
    have h1 : T.adjoint = T := by rw [← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
    rw [← adjoint_inner_left, h1, heig, inner_smul_left, Complex.conj_ofReal]
  rw [hadj, smul_smul, mul_comm]

/-- Complex continuous functional calculus on an eigenvector of a self-adjoint operator. -/
theorem cfc_apply_of_apply_eq_smul {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {v : H} (hv : ‖v‖ = 1) {μ : ℝ} (heig : T v = (μ : ℂ) • v)
    (f : ℂ → ℂ) (hf : ContinuousOn f (spectrum ℂ T)) :
    cfc f T v = f (μ : ℂ) • v := by
  have hcl : IsClosed (commutantRankOne v : Set (H →L[ℂ] H)) := isClosed_commutantRankOne v
  let := (commutantRankOne v).continuousFunctionalCalculus (𝕜 := ℂ) (q := IsStarNormal)
  let T' : commutantRankOne v := ⟨T, mem_commutantRankOne_of_selfAdjoint_eigenvector hT heig⟩
  have hT'_norm : IsStarNormal (T' : H →L[ℂ] H) := hT.isStarNormal
  have hsp : spectrum ℂ T' = spectrum ℂ T :=
    (commutantRankOne v).spectrum_eq_of_predicate (𝕜 := ℂ) (q := IsStarNormal) hT'_norm
  have hf' : ContinuousOn f (spectrum ℂ T') := hsp.symm ▸ hf
  have hmap := (evalCommutantRankOne hv).map_cfc f T' hf' (continuous_evalCommutantRankOne hv)
    hT'_norm (inferInstance : IsStarNormal (evalCommutantRankOne hv T'))
  have hval : evalCommutantRankOne hv T' = (μ : ℂ) := by
    change ⟪v, T v⟫_ℂ = (μ : ℂ)
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  have hcoe : ((cfc f T' : commutantRankOne v) : H →L[ℂ] H) = cfc f T :=
    (commutantRankOne v).coe_cfc (𝕜 := ℂ) (q := IsStarNormal) f T'
  have hcfc_eval : ⟪v, cfc f T v⟫_ℂ = f (μ : ℂ) := by
    have h1 : evalCommutantRankOne hv (cfc f T') = cfc f (μ : ℂ) := hval ▸ hmap
    change ⟪v, ((cfc f T' : commutantRankOne v) : H →L[ℂ] H) v⟫_ℂ = _ at h1
    rw [hcoe] at h1
    rw [h1]
    simpa using cfc_algebraMap (R := ℂ) (A := ℂ) (μ : ℂ) f
  have hcomm : Commute (cfc f T) (rankOne ℂ v v) := hcoe ▸ (cfc f T').2
  have hcv := congrArg (fun L : H →L[ℂ] H ↦ L v) hcomm
  simp only [mul_apply_eq_comp, rankOne_apply, inner_self_eq_norm_sq_to_K, hv] at hcv
  simpa [hcfc_eval] using hcv

/-- Real continuous functional calculus on an eigenvector of a self-adjoint operator. -/
theorem cfc_real_apply_of_apply_eq_smul {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {v : H} (hv : ‖v‖ = 1) {μ : ℝ} (heig : T v = (μ : ℂ) • v)
    (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ T)) :
    cfc f T v = (f μ : ℂ) • v := by
  have hclR : IsClosed (commutantRankOneReal v : Set (H →L[ℂ] H)) := isClosed_commutantRankOneReal v
  let S := commutantRankOneReal v
  let := S.continuousFunctionalCalculus (𝕜 := ℝ) (q := IsSelfAdjoint)
  let T' : S := ⟨T, mem_commutantRankOne_of_selfAdjoint_eigenvector hT heig⟩
  have hsp : spectrum ℝ T' = spectrum ℝ T :=
    S.spectrum_eq_of_predicate (𝕜 := ℝ) (q := IsSelfAdjoint) hT
  have hf' : ContinuousOn f (spectrum ℝ T') := hsp.symm ▸ hf
  let evR : S →⋆ₐ[ℝ] ℂ := evalCommutantRankOneReal hv
  have hevR : Continuous evR := continuous_evalCommutantRankOneReal hv
  have hmap := evR.map_cfc f T' hf' hevR hT
    (by
      change IsSelfAdjoint (⟪v, T v⟫_ℂ)
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp [IsSelfAdjoint])
  have hval : evR T' = (μ : ℂ) := by
    change ⟪v, T v⟫_ℂ = (μ : ℂ)
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  have hcoe : ((cfc f T' : S) : H →L[ℂ] H) = cfc f T :=
    S.coe_cfc (𝕜 := ℝ) (q := IsSelfAdjoint) f T'
  have hcfc_eval : ⟪v, cfc f T v⟫_ℂ = (f μ : ℂ) := by
    have h1 : evR (cfc f T') = cfc f (μ : ℂ) := hval ▸ hmap
    change ⟪v, ((cfc f T' : S) : H →L[ℂ] H) v⟫_ℂ = _ at h1
    rw [hcoe] at h1
    rw [h1]
    have hcfc_r : cfc f (algebraMap ℝ ℂ μ) = algebraMap ℝ ℂ (f μ) := by
      rw [cfc_algebraMap (R := ℝ) (A := ℂ) μ f]
    simpa using hcfc_r
  have hcomm : Commute (cfc f T) (rankOne ℂ v v) := hcoe ▸ (cfc f T').2
  have hcv := congrArg (fun L : H →L[ℂ] H ↦ L v) hcomm
  simp only [mul_apply_eq_comp, rankOne_apply, inner_self_eq_norm_sq_to_K, hv] at hcv
  simpa [hcfc_eval] using hcv

/-- `CFC.sqrt` on an eigenvector of a positive operator. -/
theorem cfc_sqrt_apply_of_apply_eq_smul {T : H →L[ℂ] H} (hT : 0 ≤ T)
    {v : H} (hv : ‖v‖ = 1) {μ : ℝ} (_hμ : 0 ≤ μ) (heig : T v = (μ : ℂ) • v) :
    CFC.sqrt T v = (Real.sqrt μ : ℂ) • v := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  rw [CFC.sqrt_eq_real_sqrt (a := T) hT,
    cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
  exact cfc_real_apply_of_apply_eq_smul hsa hv heig Real.sqrt
    Real.continuous_sqrt.continuousOn

end CFCEigenvector

end ConnesMoscovici
end TauCeti
