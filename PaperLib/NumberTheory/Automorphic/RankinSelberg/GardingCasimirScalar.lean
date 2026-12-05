/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanSmoothJet
public import PaperLib.RepresentationTheory.ClassicalGroups.PlancherelFormalDegree.HilbertSchurLemma
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

import PaperLib.NumberTheory.Automorphic.RankinSelberg.EnvelopingSmoothJet
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothAutomorphicConv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Bergman–Parseval Compactness and Archimedean Central Enveloping Scalars

Bergman–Parseval Hilbert–Schmidt compactness of Gårding convolution operators `adelicConvOp`,
nonzero finite-dimensional positive self-adjoint eigenspaces, nonvanishing archimedean factorized
convolutions, Gårding orbit smoothing of factorized convolutions, and the Central Enveloping Scalar
Theorem at every real and complex archimedean place $w$ of a number field $F$ under topological
irreducibility `IsTopologicallyIrreducible`.

## Main declarations

- `sum_normSq_le_of_bergman_parseval`, `isCompactOperator_of_orthonormal_sum_le`,
  `isCompactOperator_of_bergman_parseval`, `isCompactOperator_adelicConvOp`,
  `exists_pos_eigenvalue_finiteDimensional_eigenspace`.
- `exists_placeFactorKernel_adelicConvOp_ne_zero`,
  `adelicRealPlace_central_enveloping_scalar`,
  `adelicComplexPlace_central_enveloping_scalar`.

## Source clarifications

None.
-/
public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm hiding
  glOfAdicCompletion_val_apply glOfAdicCompletion_val_snd_of_ne
  glOfCompletion_val_apply glOfCompletion_val_fst_of_ne

open BoundedContinuousFunction Complex Filter Function IsDedekindDomain Matrix
open MeasureTheory hiding RightCosetQuotient
open NumberField PaperLib.PlancherelFormalDegree.HilbertSchurLemma Set TopologicalSpace Topology
open TauCeti
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open scoped MatrixGroups NNReal NumberField Pointwise Topology

namespace PaperLib

open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.GardingCasimir

/-! ### 1. Bergman–Parseval Hilbert–Schmidt Compactness and Positive Self-Adjoint Eigenspaces -/
section BergmanParsevalCompactness

private lemma integral_finset_sum_real {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) μ ∧
      (∫ z, (∑ i ∈ s, f i z) ∂μ) = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨hint_t, heq_t⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha := hf a (Finset.mem_insert_self a t)
    simp_rw [Finset.sum_insert hat]
    exact ⟨ha.add hint_t, (integral_add ha hint_t).trans (congrArg _ heq_t)⟩

private lemma norm_sq_sum_smul_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} {e : Fin d → H} (he : Orthonormal ℂ e) (c : Fin d → ℂ) :
    ‖∑ i : Fin d, c i • e i‖ ^ 2 = ∑ i : Fin d, ‖c i‖ ^ 2 := by
  have hinner : ⟪∑ i : Fin d, c i • e i, ∑ j : Fin d, c j • e j⟫_ℂ =
      (∑ i : Fin d, ‖c i‖ ^ 2 : ℝ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hrow : ∑ j : Fin d, ⟪c i • e i, c j • e j⟫_ℂ =
        ∑ j : Fin d, (starRingEnd ℂ (c i) * c j) * (if i = j then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he i j, mul_assoc]
    rw [hrow]
    simp [Complex.conj_mul']
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
  exact Complex.ofReal_re _

/-- **Bergman–Parseval Orthonormal Square-Sum Bound**: if $F : H \to_{\mathbb{C}} (X \to
\mathbb{C})$ has measurable outputs on a finite measure space $(X, \mu)$, satisfies
$\int_X \|F x z\|^2 \, \mathrm{d}\mu = C \|T x\|^2$ ($C > 0$) and $\|F x z\| \le B \|x\|$
pointwise, then $\sum_{i : \mathrm{Fin}\, d} \|T(e_i)\|^2 \le B^2 \mu(X) / C$ for every finite
orthonormal family $e : \mathrm{Fin}\, d \to H$. -/
theorem sum_normSq_le_of_bergman_parseval {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (F : H →ₗ[ℂ] (X → ℂ)) {C B : ℝ} (hC : 0 < C)
    (hmeas : ∀ x : H, Measurable (F x))
    (hl2 : ∀ x : H, (∫ z, ‖F x z‖ ^ 2 ∂μ) = C * ‖T x‖ ^ 2)
    (hsup : ∀ (x : H) (z : X), ‖F x z‖ ≤ B * ‖x‖)
    {d : ℕ} {e : Fin d → H} (he : Orthonormal ℂ e) :
    ∑ i : Fin d, ‖T (e i)‖ ^ 2 ≤ (B ^ 2 * (μ Set.univ).toReal) / C := by
  have hpt_le (z : X) : ∑ i : Fin d, ‖F (e i) z‖ ^ 2 ≤ B ^ 2 := by
    let vz : H := ∑ i : Fin d, starRingEnd ℂ (F (e i) z) • e i
    have hvz_sq : ‖vz‖ ^ 2 = ∑ i : Fin d, ‖F (e i) z‖ ^ 2 := by
      rw [norm_sq_sum_smul_orthonormal he]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hFvz : F vz z = (∑ i : Fin d, ‖F (e i) z‖ ^ 2 : ℝ) := by
      dsimp only [vz]
      rw [map_sum, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have hnorm_F : ‖F vz z‖ = ∑ i : Fin d, ‖F (e i) z‖ ^ 2 := by
      rw [hFvz, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsq_bound :
        (∑ i : Fin d, ‖F (e i) z‖ ^ 2) ^ 2 ≤ B ^ 2 * (∑ i : Fin d, ‖F (e i) z‖ ^ 2) := by
      calc (∑ i : Fin d, ‖F (e i) z‖ ^ 2) ^ 2
          = ‖F vz z‖ ^ 2 := by rw [hnorm_F]
        _ ≤ (|B| * ‖vz‖) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)]
            exact (hsup vz z).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _)))
        _ = B ^ 2 * ‖vz‖ ^ 2 := by rw [mul_pow, sq_abs]
        _ = B ^ 2 * (∑ i : Fin d, ‖F (e i) z‖ ^ 2) := by rw [hvz_sq]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖F (e i) z‖) with h0 | hpos
    · rw [← h0]
      exact sq_nonneg B
    · exact le_of_mul_le_mul_right (by rwa [sq] at hsq_bound) hpos
  have hint (i : Fin d) : Integrable (fun z ↦ ‖F (e i) z‖ ^ 2) μ :=
    Integrable.of_bound (((hmeas (e i)).norm).pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖F (e j) z‖) (Finset.mem_univ i)).trans
          (hpt_le z))
  obtain ⟨hint_sum, heq_sum⟩ := integral_finset_sum_real μ Finset.univ fun i _ ↦ hint i
  have hsum_int : C * ∑ i : Fin d, ‖T (e i)‖ ^ 2 ≤ B ^ 2 * (μ Set.univ).toReal := by
    calc C * ∑ i : Fin d, ‖T (e i)‖ ^ 2
        = ∑ i : Fin d, C * ‖T (e i)‖ ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ i : Fin d, ∫ z, ‖F (e i) z‖ ^ 2 ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ (hl2 (e i)).symm
      _ = ∫ z, (∑ i : Fin d, ‖F (e i) z‖ ^ 2) ∂μ := heq_sum.symm
      _ ≤ ∫ _z, B ^ 2 ∂μ := integral_mono_ae hint_sum
          (integrable_const (B ^ 2)) (Eventually.of_forall hpt_le)
      _ = B ^ 2 * (μ Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
  exact (le_div_iff₀ hC).mpr (by linarith)

private lemma orthonormal_fin_cons {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} {e : Fin k → H} (he : Orthonormal ℂ e) {u : H} (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ i : Fin k, ⟪e i, u⟫_ℂ = 0) :
    Orthonormal ℂ (Fin.cons u e) := by
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [hu_norm]
    · have h0 : ⟪u, e j'⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hu_orth j', map_zero]
      simp [Fin.cons_zero, Fin.cons_succ, Ne.symm (Fin.succ_ne_zero j'), h0]
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, hu_orth i']
    · simp only [Fin.cons_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp he i' j'

private lemma exists_finite_orthonormal_tail_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {M : ℝ}
    (hsum : ∀ (d : ℕ) (e : Fin d → H), Orthonormal ℂ e → ∑ i : Fin d, ‖T (e i)‖ ^ 2 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (e : Fin d → H), Orthonormal ℂ e ∧
      ∀ y ∈ (Submodule.span ℂ (Set.range e))ᗮ, ‖T y‖ ≤ ε * ‖y‖ := by
  have hstep : ∀ k : ℕ,
      (∃ (d : ℕ) (e : Fin d → H), Orthonormal ℂ e ∧
        ∀ y ∈ (Submodule.span ℂ (Set.range e))ᗮ, ‖T y‖ ≤ ε * ‖y‖) ∨
      (∃ e : Fin k → H, Orthonormal ℂ e ∧ ∀ i : Fin k, ε < ‖T (e i)‖) := by
    intro k
    induction k with
    | zero =>
      exact Or.inr ⟨Fin.elim0, orthonormal_iff_ite.mpr fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      rcases ih with hdone | ⟨e, he, hgt⟩
      · exact Or.inl hdone
      · by_cases hstop : ∀ y ∈ (Submodule.span ℂ (Set.range e))ᗮ, ‖T y‖ ≤ ε * ‖y‖
        · exact Or.inl ⟨k, e, he, hstop⟩
        · push Not at hstop
          obtain ⟨y, hy_orth, hy_gt⟩ := hstop
          have hy_ne : y ≠ 0 := by
            rintro rfl
            simp at hy_gt
          have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
          let u : H := ((‖y‖ : ℂ)⁻¹) • y
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy_pos.le,
              inv_mul_cancel₀ hy_pos.ne']
          have hu_orth (i : Fin k) : ⟪e i, u⟫_ℂ = 0 := by
            dsimp only [u]
            rw [inner_smul_right, (Submodule.mem_orthogonal _ _).mp hy_orth (e i)
              (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
          have hu_gt : ε < ‖T u‖ := by
            dsimp only [u]
            rw [T.map_smul, norm_smul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hy_pos.le, ← div_eq_inv_mul]
            exact (lt_div_iff₀ hy_pos).mpr hy_gt
          refine Or.inr ⟨Fin.cons u e, orthonormal_fin_cons he hu_norm hu_orth, fun i ↦ ?_⟩
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa using hu_gt
          · simpa using hgt j
  let N : ℕ := Nat.floor (M / ε ^ 2) + 1
  rcases hstep N with hdone | ⟨e, he, hgt⟩
  · exact hdone
  · exfalso
    have hlow : (N : ℝ) * ε ^ 2 ≤ ∑ i : Fin N, ‖T (e i)‖ ^ 2 := by
      calc (N : ℝ) * ε ^ 2 = ∑ _i : Fin N, ε ^ 2 := by simp
        _ ≤ ∑ i : Fin N, ‖T (e i)‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            sq_le_sq.mpr (by
              rw [abs_of_pos hε, abs_of_nonneg (norm_nonneg _)]
              exact (hgt i).le)
    have hhigh : ∑ i : Fin N, ‖T (e i)‖ ^ 2 ≤ M := hsum N e he
    have hN_gt : M / ε ^ 2 < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (M / ε ^ 2)
    have hM_lt : M < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN_gt
    linarith

/-- Any bounded operator on a complex Hilbert space whose square-norms over finite orthonormal
systems are uniformly bounded is a compact operator (`IsCompactOperator`). -/
theorem isCompactOperator_of_orthonormal_sum_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) {M : ℝ}
    (hsum : ∀ (d : ℕ) (e : Fin d → H), Orthonormal ℂ e → ∑ i : Fin d, ‖T (e i)‖ ^ 2 ≤ M) :
    IsCompactOperator T := by
  suffices hmem : T ∈ closure { S : H →L[ℂ] H | IsCompactOperator S } by
    rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨d, e, he, htail⟩ := exists_finite_orthonormal_tail_le T hsum (half_pos hε)
  let P : H →L[ℂ] H := ∑ i : Fin d,
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (e i)).comp (innerSL ℂ (e i))
  have hP_comp : IsCompactOperator P := by
    change P ∈ compactOperator (RingHom.id ℂ) H H
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (e i))).clm_comp
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (e i))
  let S : H →L[ℂ] H := T.comp P
  have hS_comp : IsCompactOperator S := hP_comp.clm_comp T
  refine ⟨S, hS_comp, ?_⟩
  rw [dist_eq_norm]
  have hop : ‖T - S‖ ≤ ε / 2 := ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ by
    have hPx (v : H) : P v = ∑ i : Fin d, ⟪e i, v⟫_ℂ • e i := by
      simp [P]
    have hy_orth_gen (j : Fin d) : ⟪e j, x - P x⟫_ℂ = 0 := by
      rw [inner_sub_right, hPx x, inner_sum]
      have hsum_eq : ∑ i : Fin d, ⟪e j, ⟪e i, x⟫_ℂ • e i⟫_ℂ = ⟪e j, x⟫_ℂ := by
        calc ∑ i : Fin d, ⟪e j, ⟪e i, x⟫_ℂ • e i⟫_ℂ
            = ∑ i : Fin d, ⟪e i, x⟫_ℂ * (if j = i then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [inner_smul_right, orthonormal_iff_ite.mp he j i]
          _ = ⟪e j, x⟫_ℂ := by simp
      rw [hsum_eq, sub_self]
    have hy_orth : x - P x ∈ (Submodule.span ℂ (Set.range e))ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
        rintro _ ⟨j, rfl⟩
        exact hy_orth_gen j
    have hPx_mem : P x ∈ Submodule.span ℂ (Set.range e) := by
      rw [hPx x]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hpyth : ‖x - P x‖ ≤ ‖x‖ := by
      have horth_inner : ⟪P x, x - P x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hy_orth (P x) hPx_mem
      have hsq : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
        calc ‖x‖ ^ 2 = ‖P x + (x - P x)‖ ^ 2 := by rw [add_sub_cancel]
          _ = ‖P x + (x - P x)‖ * ‖P x + (x - P x)‖ := sq _
          _ = ‖P x‖ * ‖P x‖ + ‖x - P x‖ * ‖x - P x‖ :=
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) horth_inner
          _ = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by rw [← sq, ← sq]
      nlinarith [sq_nonneg ‖P x‖, norm_nonneg x, norm_nonneg (x - P x)]
    calc ‖(T - S) x‖ = ‖T (x - P x)‖ := by simp [S, map_sub]
      _ ≤ (ε / 2) * ‖x - P x‖ := htail (x - P x) hy_orth
      _ ≤ (ε / 2) * ‖x‖ := mul_le_mul_of_nonneg_left hpyth (half_pos hε).le
  exact hop.trans_lt (half_lt_self hε)

/-- **Bergman–Parseval Compactness Theorem**: under the hypotheses of
`sum_normSq_le_of_bergman_parseval` on a complete complex Hilbert space $H$, $T$ is a compact
operator. -/
theorem isCompactOperator_of_bergman_parseval {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (F : H →ₗ[ℂ] (X → ℂ)) {C B : ℝ} (hC : 0 < C)
    (hmeas : ∀ x : H, Measurable (F x))
    (hl2 : ∀ x : H, (∫ z, ‖F x z‖ ^ 2 ∂μ) = C * ‖T x‖ ^ 2)
    (hsup : ∀ (x : H) (z : X), ‖F x z‖ ≤ B * ‖x‖) :
    IsCompactOperator T :=
  isCompactOperator_of_orthonormal_sum_le T fun _ _ he ↦
    sum_normSq_le_of_bergman_parseval μ T F hC hmeas hl2 hsup he

/-- **Gelfand–Piatetski-Shapiro Compactness of Adelic Convolution Operators**: any compactly
supported continuous kernel $\Phi$ whose smoothed automorphic convolution on dense $W \le H$ is
uniformly bounded in $L^\infty$ defines a compact operator $\pi(\Phi)$ on $H$. -/
theorem isCompactOperator_adelicConvOp {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F} (hω : ω.shift = 0)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h))
    (hι_cont : ∀ w : W, Continuous (ι w))
    (hγ : ∀ (w : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g)
    (hz : ∀ (w : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι w g)
    {C : ℝ} (hC : 0 < C)
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
    (hΦ_supp : HasCompactSupport Φ)
    {B : ℝ} (hbound : ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖smoothAutomorphicConv μG ι Φ w g‖ ≤ B * ‖w.1‖) :
    IsCompactOperator (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp) := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let Q_sub := QuotientHaar.projectiveQuotientSubgroup F n
  let Q := RightCosetQuotient Q_sub
  obtain ⟨sec, hsec⟩ := @MeasureTheory.exists_isBorelRightInverse_of_isOpenMap G Q
    _ (QuotientHaar.polishSpace_adelicGL F n) _ inferInstance
    _ (t2Space_projectiveQuotient F n).t1Space _ inferInstance
    (Quotient.mk (QuotientGroup.rightRel Q_sub))
    continuous_quot_mk (QuotientHaar.isOpenMap_rightCosetMk Q_sub) Quotient.mk_surjective
  let F_ext := adelicExtendedConv μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound
  let F_sec : H →ₗ[ℂ] (Q → ℂ) :=
    { toFun x q := F_ext x (sec q)
      map_add' x y := funext fun q ↦ by simp [map_add]
      map_smul' c x := funext fun q ↦ by simp }
  refine isCompactOperator_of_bergman_parseval μQ
    (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp) F_sec hC
    (fun x ↦ (F_ext x).continuous.measurable.comp hsec.measurable)
    (fun x ↦ ?_)
    (fun x q ↦ norm_adelicExtendedConv_le μG hW_dense ι hι_cont Φ hΦ_cont hΦ_supp hbound x (sec q))
  have heqv := adelicExtendedConv_automorphic_equivariant μG hW_dense ι hι_cont hγ hz Φ hΦ_cont
    hΦ_supp hbound x
  have hinv := isLeftInv_normSq_of_equivariant hω heqv.1 heqv.2
  have hlce (q : Q) : ‖F_sec x q‖ ^ 2 =
      leftCosetEval Q_sub (fun g ↦ (‖F_ext x g‖ ^ 2 : ℝ)) q := by
    conv_rhs => rw [← hsec.apply_eq q]
    exact (leftCosetEval_mk hinv (sec q)).symm
  simp_rw [hlce]
  exact (integral_normSq_adelicExtendedConv μG hω π hunit hcont μQ hW_inv ι hι_eqv hι_cont hγ hz
    hint_sq hl2_sq hW_dense Φ hΦ_cont hΦ_supp hbound x).2

/-- **Positive Compact Self-Adjoint Eigenspace Theorem**: for any nonzero compact operator
$T : H \to_L[\mathbb{C}] H$ on a complex Hilbert space $H$, $A := T \circ T^\dagger$ admits a
strictly positive eigenvalue $\lambda_0 > 0$ whose eigenspace $\ker(A - \lambda_0 I)$ is nonzero
and finite-dimensional. -/
theorem exists_pos_eigenvalue_finiteDimensional_eigenspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT_comp : IsCompactOperator T) (hT_ne : T ≠ 0) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      FiniteDimensional ℂ (LinearMap.ker ((T.comp T.adjoint - (lam₀ : ℂ) • 1).toLinearMap)) ∧
      0 < Module.finrank ℂ (LinearMap.ker ((T.comp T.adjoint - (lam₀ : ℂ) • 1).toLinearMap)) := by
  let A : H →L[ℂ] H := T.comp T.adjoint
  have hA_comp : IsCompactOperator A := hT_comp.comp_clm T.adjoint
  have hA_symm : (A : H →ₗ[ℂ] H).IsSymmetric := fun x y ↦ by
    change ⟪T (T.adjoint x), y⟫_ℂ = ⟪x, T (T.adjoint y)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hA_ne : A ≠ 0 := fun h0 ↦ hT_ne (by
    have hadj0 : T.adjoint = 0 := ContinuousLinearMap.ext fun y ↦ by
      have hy : ⟪A y, y⟫_ℂ = 0 := by simp [h0]
      change ⟪T (T.adjoint y), y⟫_ℂ = 0 at hy
      rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at hy
      exact hy
    rw [← ContinuousLinearMap.adjoint_adjoint T, hadj0, map_zero])
  have hex_eig : ∃ μ : ℂ, Module.End.HasEigenvalue (A : Module.End ℂ H) μ ∧ μ ≠ 0 := by
    by_contra! hall
    exact hA_ne ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hA_comp hA_symm).mp
      hall)
  obtain ⟨μ, hμ_eig, hμ_ne⟩ := hex_eig
  have hμ_real : (μ.re : ℂ) = μ :=
    RCLike.conj_eq_iff_re.mp (hA_symm.conj_eigenvalue_eq_self hμ_eig)
  let lam₀ : ℝ := μ.re
  have hlam₀_eig : Module.End.HasEigenvalue (A : Module.End ℂ H) (lam₀ : ℂ) :=
    hμ_real.symm ▸ hμ_eig
  have hlam₀_ne : lam₀ ≠ 0 := fun h0 : μ.re = 0 ↦ hμ_ne (by rw [← hμ_real, h0, Complex.ofReal_zero])
  have hlam₀_nonneg : 0 ≤ lam₀ := eigenvalue_nonneg_of_nonneg hlam₀_eig fun x ↦ by
    change 0 ≤ RCLike.re ⟪x, T (T.adjoint x)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    exact sq_nonneg ‖T.adjoint x‖
  have hlam₀_pos : 0 < lam₀ := lt_of_le_of_ne hlam₀_nonneg hlam₀_ne.symm
  have hker_eq : LinearMap.ker ((T.comp T.adjoint - (lam₀ : ℂ) • 1).toLinearMap) =
      Module.End.eigenspace (A : Module.End ℂ H) (lam₀ : ℂ) := by
    ext x
    simp [A, sub_eq_zero]
  have instFD : FiniteDimensional ℂ (Module.End.eigenspace (A : Module.End ℂ H) (lam₀ : ℂ)) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hA_comp (lam₀ : ℂ)
      (Complex.ofReal_ne_zero.mpr hlam₀_ne)
  have instNT : Nontrivial (Module.End.eigenspace (A : Module.End ℂ H) (lam₀ : ℂ)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hlam₀_eig)
  refine ⟨lam₀, hlam₀_pos, ?_, ?_⟩
  · rwa [hker_eq]
  · rw [hker_eq]
    exact Module.finrank_pos
end BergmanParsevalCompactness

/-! ### 2. Nonvanishing Smooth Factorized Convolutions -/
section PeakingFactorizedKernel

open scoped Matrix.Norms.Operator
attribute [local instance] TauCeti.normedAlgebraRatOfReal
/-- **Existence of Nonvanishing Smooth Factorized Convolutions**: at any archimedean place $w$
with topological ring isomorphism $e : F_w \simeq_{+*} \mathbb{K}$ ($\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$), on a nontrivial Hilbert space $H$ with $\mu_G$ positive on nonempty open sets,
there exist $\varphi_0 \in \mathrm{smoothUGLSubmodule}\ \mathbb{K}\ n$ and $\psi_0 \in C_c(G^w)$
such that $\pi(\varphi_0 \otimes_e \psi_0) \neq 0$. -/
theorem exists_placeFactorKernel_adelicConvOp_ne_zero {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (w : InfinitePlace F) {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [Measure.IsOpenPosMeasure μG]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x)) :
    ∃ (φ₀ : smoothUGLSubmodule 𝕂 n) (ψ₀ : AwayArchFinGL F n w → ℂ)
      (hψ₀_cont : Continuous ψ₀) (hψ₀_supp : HasCompactSupport ψ₀),
      adelicConvOp μG π hunit hcont (placeFactorKernel e φ₀.1 ψ₀)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp) ≠ 0 := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have : T2Space (AwayArchFinGL F n w) := t2Space_awayArchFinGL F n w
  have : LocallyCompactSpace (AwayArchFinGL F n w) := locallyCompactSpace_awayArchFinGL F n w
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let c₀ : ℝ := ‖x₀‖ ^ 2 / 2
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hc₀_pos : 0 < c₀ := half_pos (sq_pos_of_pos hx₀_pos)
  let f_re : G → ℝ := fun g ↦ RCLike.re ⟪x₀, π g x₀⟫_ℂ
  have hf_re_cont : Continuous f_re :=
    Complex.reCLM.continuous.comp (continuous_const.inner (hcont x₀))
  have hf_re_one : c₀ < f_re 1 := by
    change ‖x₀‖ ^ 2 / 2 < RCLike.re ⟪x₀, π 1 x₀⟫_ℂ
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos hx₀_pos]
  let U_G : Set G := { g : G | c₀ < f_re g }
  have hU_G_open : IsOpen U_G := isOpen_lt continuous_const hf_re_cont
  let ι_GL : GL (Fin n) 𝕂 →* GL (Fin n) w.Completion :=
    Matrix.GeneralLinearGroup.map (n := Fin n) e.symm.toRingHom
  have hι_GL_cont : Continuous ι_GL :=
    Units.continuous_iff.mpr
      ⟨Units.continuous_val.matrix_map he_symm,
        (Units.continuous_val.comp continuous_inv).matrix_map he_symm⟩
  let splitMap : GL (Fin n) 𝕂 × AwayArchFinGL F n w → G :=
    fun p ↦ (adelicGLPlaceSplitHomeomorph F n w).symm (ι_GL p.1, p.2)
  have hsplit_cont : Continuous splitMap :=
    (adelicGLPlaceSplitHomeomorph F n w).symm.continuous.comp
      ((hι_GL_cont.comp continuous_fst).prodMk continuous_snd)
  have hsplit_one : splitMap (1, 1) = 1 := by
    have h1 : adelicGLPlaceSplitHomeomorph F n w 1 = (1, 1) := by
      simp [adelicGLPlaceSplitHomeomorph_apply, map_one]
    dsimp only [splitMap]
    rw [map_one, ← h1, Homeomorph.symm_apply_apply]
  have h11_mem : ((1 : GL (Fin n) 𝕂), (1 : AwayArchFinGL F n w)) ∈ splitMap ⁻¹' U_G := by
    change c₀ < f_re (splitMap (1, 1))
    rwa [hsplit_one]
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, h1_U₁, h1_U₂, hprod_sub⟩ :=
    isOpen_prod_iff.mp (hU_G_open.preimage hsplit_cont) 1 1 h11_mem
  obtain ⟨W₁, hW₁_open, rfl⟩ :=
    Units.isInducing_embedProduct.isOpen_iff.mp hU₁_open
  let invPair : Matrix (Fin n) (Fin n) 𝕂 →
      Matrix (Fin n) (Fin n) 𝕂 × (Matrix (Fin n) (Fin n) 𝕂)ᵐᵒᵖ :=
    fun M ↦ (M, MulOpposite.op (Ring.inverse M))
  let V₁ : Set (Matrix (Fin n) (Fin n) 𝕂) := matUGL 𝕂 n ∩ invPair ⁻¹' W₁
  have hV₁_open : IsOpen V₁ := by
    rw [isOpen_iff_mem_nhds]
    rintro M ⟨⟨u, rfl⟩, hMW⟩
    have hinv_cont : ContinuousAt invPair u.val :=
      continuousAt_id.prodMk
        (MulOpposite.continuous_op.continuousAt.comp
          (contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞)) u).continuousAt)
    exact Filter.inter_mem ((isOpen_matUGL 𝕂 n).mem_nhds ⟨u, rfl⟩)
      (hinv_cont.preimage_mem_nhds (hW₁_open.mem_nhds hMW))
  have h1_V₁ : (1 : Matrix (Fin n) (Fin n) 𝕂) ∈ V₁ := by
    refine ⟨isUnit_one, ?_⟩
    have hmem : Units.embedProduct _ (1 : GL (Fin n) 𝕂) ∈ W₁ := h1_U₁
    rw [map_one] at hmem
    have hpair : invPair 1 = 1 := Prod.ext rfl (by dsimp only [invPair]; simp)
    change invPair 1 ∈ W₁
    rwa [hpair]
  obtain ⟨φR, hφR_tsupp, hφR_supp, hφR_cd, hφR_range, hφR_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hV₁_open.mem_nhds h1_V₁)
  have hts_φ₀ : tsupport (fun M ↦ (φR M : ℂ)) ⊆ tsupport φR :=
    closure_mono fun M hM ↦ Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hM (by simp [h0])
  let φ₀ : smoothUGLSubmodule 𝕂 n :=
    ⟨fun M ↦ (φR M : ℂ), Complex.ofRealCLM.contDiff.comp hφR_cd,
      IsCompact.of_isClosed_subset hφR_supp (isClosed_tsupport _) hts_φ₀,
      hts_φ₀.trans (hφR_tsupp.trans Set.inter_subset_left)⟩
  obtain ⟨ψR, hψR_one_set, hψR_supp, hψR_tsupp, hψR_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (K := ({1} : Set (AwayArchFinGL F n w))) isCompact_singleton hU₂_open
      (Set.singleton_subset_iff.mpr h1_U₂)
  let ψ₀ : AwayArchFinGL F n w → ℂ := fun z ↦ (ψR z : ℂ)
  have hψ₀_cont : Continuous ψ₀ := Complex.continuous_ofReal.comp ψR.continuous
  have hψ₀_supp : HasCompactSupport ψ₀ :=
    IsCompact.of_isClosed_subset hψR_supp (isClosed_tsupport _)
      (closure_mono fun z hz ↦ Function.mem_support.mpr fun h0 ↦
        Function.mem_support.mp hz (by simp [ψ₀, h0]))
  refine ⟨φ₀, ψ₀, hψ₀_cont, hψ₀_supp, ?_⟩
  let Φ₀ := placeFactorKernel e φ₀.1 ψ₀
  have hΦ₀_cont := continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont
  have hΦ₀_supp := hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp
  let ΦR : G → ℝ := fun g ↦
    φR ((glProjCompletion F n w g).val.map e) * ψR (awayPlaceGLProj F n w g)
  have hΦ₀_eq (g : G) : Φ₀ g = (ΦR g : ℂ) := by
    simp [Φ₀, ΦR, placeFactorKernel_apply, φ₀, ψ₀]
  have hΦR_cont : Continuous ΦR :=
    (Complex.reCLM.continuous.comp hΦ₀_cont).congr fun g ↦ by
      change (Φ₀ g).re = ΦR g
      rw [hΦ₀_eq g, Complex.ofReal_re]
  have hΦR_int : Integrable ΦR μG :=
    (Complex.reCLM.integrable_comp (hΦ₀_cont.integrable_of_hasCompactSupport hΦ₀_supp)).congr
      (Eventually.of_forall fun g ↦ by
        change (Φ₀ g).re = ΦR g
        rw [hΦ₀_eq g, Complex.ofReal_re])
  have hΦR_nn (g : G) : 0 ≤ ΦR g :=
    mul_nonneg (hφR_range ⟨_, rfl⟩).1 (hψR_Icc _).1
  have hΦR_one : ΦR 1 = 1 := by
    have hm1 : ((glProjCompletion F n w 1).val).map e = 1 := by
      ext i j
      rw [map_one]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.one_apply_ne hij]
    dsimp only [ΦR]
    rw [hm1, hφR_one, map_one, hψR_one_set (Set.mem_singleton 1), Pi.one_apply, mul_one]
  have hsupp_ne : (Function.support ΦR).Nonempty :=
    ⟨1, Function.mem_support.mpr (by rw [hΦR_one]; exact one_ne_zero)⟩
  have hint_pos : 0 < ∫ g : G, ΦR g ∂μG := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hΦR_nn hΦR_int]
    exact hΦR_cont.isOpen_support.measure_pos μG hsupp_ne
  have hpt_ge (g : G) : ΦR g * c₀ ≤ ΦR g * f_re g := by
    by_cases hg0 : ΦR g = 0
    · simp [hg0]
    · have hφ_ne : φR ((glProjCompletion F n w g).val.map e) ≠ 0 := left_ne_zero_of_mul hg0
      have hψ_ne : ψR (awayPlaceGLProj F n w g) ≠ 0 := right_ne_zero_of_mul hg0
      let u_g : GL (Fin n) 𝕂 := Matrix.GeneralLinearGroup.map e.toRingHom (glProjCompletion F n w g)
      have hu_V₁ : u_g.val ∈ V₁ :=
        hφR_tsupp (subset_tsupport φR (Function.mem_support.mpr hφ_ne))
      have hu_U₁ : u_g ∈ (Units.embedProduct _) ⁻¹' W₁ := by
        simpa [V₁, invPair, Units.embedProduct] using hu_V₁.2
      have hz_U₂ : awayPlaceGLProj F n w g ∈ U₂ :=
        hψR_tsupp (subset_tsupport ψR (Function.mem_support.mpr hψ_ne))
      have hsp_eq : splitMap (u_g, awayPlaceGLProj F n w g) = g := by
        have hι_u : ι_GL u_g = glProjCompletion F n w g :=
          Units.ext <| Matrix.ext fun i j ↦ e.symm_apply_apply _
        dsimp only [splitMap]
        rw [hι_u, ← adelicGLPlaceSplitHomeomorph_apply]
        exact (adelicGLPlaceSplitHomeomorph F n w).symm_apply_apply g
      have hg_UG : g ∈ U_G := hsp_eq ▸ hprod_sub ⟨hu_U₁, hz_U₂⟩
      exact mul_le_mul_of_nonneg_left (le_of_lt hg_UG) (hΦR_nn g)
  intro hzero
  have hre0 : RCLike.re ⟪x₀, adelicConvOp μG π hunit hcont Φ₀ hΦ₀_cont hΦ₀_supp x₀⟫_ℂ = 0 := by
    rw [congrArg (fun T : H →L[ℂ] H ↦ T x₀) hzero, zero_apply, inner_zero_right, map_zero]
  have hvec_int : Integrable (fun g : G ↦ Φ₀ g • π g x₀) μG :=
    (hΦ₀_cont.smul (hcont x₀)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hΦ₀_supp (isClosed_tsupport _)
        (closure_mono fun g hg ↦ Function.mem_support.mpr fun h0 : Φ₀ g = 0 ↦
          Function.mem_support.mp hg (by change Φ₀ g • π g x₀ = 0; rw [h0, zero_smul])))
  have hre_int : RCLike.re ⟪x₀, adelicConvOp μG π hunit hcont Φ₀ hΦ₀_cont hΦ₀_supp x₀⟫_ℂ =
      ∫ g : G, ΦR g * f_re g ∂μG := by
    rw [adelicConvOp_apply]
    have hc := (Complex.reCLM.comp ((innerSL ℂ x₀).restrictScalars ℝ)).integral_comp_comm hvec_int
    refine hc.symm.trans (integral_congr_ae (Eventually.of_forall fun g ↦ ?_))
    change (⟪x₀, Φ₀ g • π g x₀⟫_ℂ).re = ΦR g * (⟪x₀, π g x₀⟫_ℂ).re
    rw [inner_smul_right, hΦ₀_eq g, Complex.re_ofReal_mul]
  have hprod_int : Integrable (fun g : G ↦ ΦR g * f_re g) μG :=
    ((Complex.reCLM.comp ((innerSL ℂ x₀).restrictScalars ℝ)).integrable_comp hvec_int).congr
      (Eventually.of_forall fun g ↦ by
        change (⟪x₀, Φ₀ g • π g x₀⟫_ℂ).re = ΦR g * (⟪x₀, π g x₀⟫_ℂ).re
        rw [inner_smul_right, hΦ₀_eq g, Complex.re_ofReal_mul])
  have hlow : (∫ g : G, ΦR g ∂μG) * c₀ ≤ ∫ g : G, ΦR g * f_re g ∂μG := by
    rw [← integral_mul_const]
    exact integral_mono_ae (hΦR_int.mul_const c₀) hprod_int (Eventually.of_forall hpt_ge)
  linarith [mul_pos hint_pos hc₀_pos]
end PeakingFactorizedKernel

/-! ### 3. Gårding Smoothing of Factorized Convolutions and Central Enveloping Scalars -/
section CentralEnvelopingScalar

open scoped Matrix.Norms.Operator
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma fderiv_eq_of_top_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    {t₁ t₂ : TopologicalSpace E} (ht : t₁ = t₂) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x v : E) :
    (@fderiv ℝ _ E _ _ t₁ F _ _ _ g x) v = (@fderiv ℝ _ E _ _ t₂ F _ _ _ g x) v := by
  subst ht
  rfl
section FactorizedOrbitCalculus

variable {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
variable [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
variable (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F))) [IsFiniteMeasureOnCompacts μG]
variable (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
variable (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
variable (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
variable {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
private lemma fderiv_archOrbitMap_placeFactorKernel_one [μG.IsMulLeftInvariant] (he : Continuous e)
    (he_symm : Continuous e.symm)
    (φ : smoothUGLSubmodule 𝕂 n) (X : Matrix (Fin n) (Fin n) 𝕂)
    {ψ : AwayArchFinGL F n w → ℂ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (x : H) :
    fderiv ℝ (archOrbitMap e π
        (adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
          (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
          (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x)) 1 X =
      adelicConvOp μG π hunit hcont (placeFactorKernel e (matLeftLieEnd X φ).1 ψ)
        (continuous_placeFactorKernel he
          (contDiff_smoothUGL (matLeftLieEnd X φ)).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm (matLeftLieEnd X φ) hψ_supp) x := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have : T2Space G := QuotientHaar.t2Space_adelicGL F n
  have : SecondCountableTopology G := QuotientHaar.secondCountableTopology_adelicGL F n
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  let v₀ := adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
    (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
    (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x
  have hv₀_sm : v₀ ∈ archSmoothSubmodule e π :=
    placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule he he_symm μG π hunit hcont φ hψ_cont
      hψ_supp x
  have hf_diff : DifferentiableAt ℝ (archOrbitMap e π v₀) 1 :=
    (((mem_archSmoothSubmodule_iff e π v₀).mp hv₀_sm).contDiffAt
      ((isOpen_matUGL 𝕂 n).mem_nhds isUnit_one)).differentiableAt (by simp)
  have hexp0 : NormedSpace.exp ((0 : ℝ) • X) = 1 := by simp
  have hf_fderiv : HasFDerivAt (archOrbitMap e π v₀) (fderiv ℝ (archOrbitMap e π v₀) 1)
      (NormedSpace.exp ((0 : ℝ) • X)) := by
    rw [hexp0]
    exact hf_diff.hasFDerivAt
  have hd_exp0 : HasDerivAt (fun t : ℝ ↦ (matExpGL X t).val) X 0 := by
    simp_rw [coe_matExpGL]
    exact (hasDerivAt_exp_smul_const' X (0 : ℝ)).congr_deriv
      (by rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one])
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ archOrbitMap e π v₀ (matExpGL X t).val)
      (fderiv ℝ (archOrbitMap e π v₀) 1 X) 0 :=
    ((coe_matExpGL X (0 : ℝ)).symm ▸ hf_fderiv).comp_hasDerivAt (0 : ℝ) hd_exp0
  let Φ := placeFactorKernel e φ.1 ψ
  let Φ' := placeFactorKernel e (matLeftLieEnd X φ).1 ψ
  have hΦ_cont := continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont
  have hΦ_supp := hasCompactSupport_placeFactorKernel he_symm φ hψ_supp
  have hΦ'_cont :=
    continuous_placeFactorKernel he (contDiff_smoothUGL (matLeftLieEnd X φ)).continuous hψ_cont
  have hΦ'_supp := hasCompactSupport_placeFactorKernel he_symm (matLeftLieEnd X φ) hψ_supp
  let γ : ℝ → G := fun t ↦ archPlaceIsoGLEmb e (matExpGL X t)
  have hη_cont : Continuous (archPlaceIsoGLEmb (n := n) e) :=
    ((continuous_archPlaceGLEmb F n w).comp
      (Units.continuous_iff.mpr
        ⟨(Units.continuous_val.matrix_map he_symm).congr fun u ↦ by
            ext i j; simp,
          ((Units.continuous_val.comp continuous_inv).matrix_map he_symm).congr fun u ↦ by
            change (u⁻¹).val.map e.symm =
              ((Matrix.GeneralLinearGroup.map e.symm.toRingHom u)⁻¹).val
            rw [← map_inv]
            rfl⟩)).congr
      fun u ↦ (archPlaceIsoGLEmb_apply e u).symm
  have hexp_cont : Continuous (matExpGL X) :=
    Units.continuous_iff.mpr
      ⟨(NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).congr fun t ↦
          (coe_matExpGL X t).symm,
        (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).congr fun t ↦
          (coe_matExpGL_inv X t).symm⟩
  have hγ_cont : Continuous γ := hη_cont.comp hexp_cont
  have hγ0 : γ 0 = 1 := by
    change archPlaceIsoGLEmb e (matExpGL X 0) = 1
    have h0 : matExpGL X 0 = 1 := Units.ext (by simp [coe_matExpGL])
    rw [h0, map_one]
  have hpt_deriv (h : G) (s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Φ ((γ t)⁻¹ * h) • π h x) (Φ' ((γ s)⁻¹ * h) • π h x) s := by
    let Mh := (glProjCompletion F n w h).val.map e
    let rmul : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] Matrix (Fin n) (Fin n) 𝕂 :=
      LinearMap.mkContinuous
        { toFun M := M * Mh
          map_add' A B := Matrix.add_mul A B Mh
          map_smul' r A := Matrix.smul_mul r A Mh }
        ‖Mh‖ fun M ↦ (norm_mul_le M Mh).trans_eq (mul_comm ‖M‖ ‖Mh‖)
    have hd_e : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-X)) * Mh)
        (-X * (NormedSpace.exp (s • (-X)) * Mh)) s := by
      have hd0 := rmul.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (-X) s)
      exact hd0.congr_deriv (by
        change (-X * NormedSpace.exp (s • (-X))) * Mh = _
        rw [Matrix.mul_assoc])
    have hd_φ : HasDerivAt (fun t : ℝ ↦ φ.1 (NormedSpace.exp (t • (-X)) * Mh))
        ((matLeftLieEnd X φ).1 (NormedSpace.exp (s • (-X)) * Mh)) s := by
      have hf := ((contDiff_smoothUGL φ).contDiffAt.differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt s hd_e
      exact hf.congr_deriv (by
        rw [matLeftLieEnd_apply, matLeftLieDeriv_apply, Matrix.neg_mul, map_neg]
        exact congrArg Neg.neg
          (fderiv_eq_of_top_eq (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) 𝕂).symm
            φ.1 _ _))
    have hd_mul : HasDerivAt
        (fun t : ℝ ↦ φ.1 (NormedSpace.exp (t • (-X)) * Mh) * ψ (awayPlaceGLProj F n w h))
        ((matLeftLieEnd X φ).1 (NormedSpace.exp (s • (-X)) * Mh) *
          ψ (awayPlaceGLProj F n w h)) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply'] using
        (((ContinuousLinearMap.mul ℝ ℂ).flip (ψ (awayPlaceGLProj F n w h))).hasFDerivAt
          |>.comp_hasDerivAt s hd_φ)
    have hker_eq (φ₀ : Matrix (Fin n) (Fin n) 𝕂 → ℂ) (t : ℝ) :
        placeFactorKernel e φ₀ ψ ((γ t)⁻¹ * h) =
          φ₀ (NormedSpace.exp (t • (-X)) * Mh) * ψ (awayPlaceGLProj F n w h) := by
      rw [placeFactorKernel_inv_archPlaceIsoGLEmb_mul, coe_matExpGL_inv, neg_smul, smul_neg]
    let smul_v : ℂ →L[ℝ] H :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (π h x)).restrictScalars ℝ
    have hd_vec := smul_v.hasFDerivAt.comp_hasDerivAt s hd_mul
    simpa only [Function.comp_def, Φ, Φ', hker_eq, smul_v, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hd_vec
  let I_ball : Set ℝ := Metric.closedBall 0 1
  let K_u : Set G := tsupport Φ ∪ tsupport Φ'
  let K_big : Set G := (fun p : ℝ × G ↦ γ p.1 * p.2) '' (I_ball ×ˢ K_u)
  have hK_big : IsCompact K_big :=
    ((isCompact_closedBall (0 : ℝ) 1).prod (hΦ_supp.union hΦ'_supp)).image
      ((hγ_cont.comp continuous_fst).mul continuous_snd)
  have hcont_b : Continuous (fun p : ℝ × G ↦ ‖Φ' ((γ p.1)⁻¹ * p.2)‖ * ‖x‖) :=
    (continuous_norm.comp (hΦ'_cont.comp (((hγ_cont.comp continuous_fst).inv).mul
      continuous_snd))).mul continuous_const
  obtain ⟨Mb, hMb⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod hK_big).exists_bound_of_continuousOn
    hcont_b.continuousOn
  let bfn : G → ℝ := K_big.indicator fun _ ↦ max Mb 0
  have hbfn_int : Integrable bfn μG :=
    (integrableOn_const hK_big.measure_lt_top.ne).integrable_indicator hK_big.measurableSet
  have hshift_supp : HasCompactSupport (fun h : G ↦ Φ ((γ 0)⁻¹ * h)) := by
    simpa only [Function.comp_def, Homeomorph.coe_mulLeft] using
      hΦ_supp.comp_homeomorph (Homeomorph.mulLeft (γ 0)⁻¹)
  have h0_int : Integrable (fun h : G ↦ Φ ((γ 0)⁻¹ * h) • π h x) μG :=
    ((hΦ_cont.comp (continuous_const_mul (γ 0)⁻¹)).smul (hcont x)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hshift_supp (isClosed_tsupport _)
        (closure_mono fun h hh ↦ Function.mem_support.mpr fun h0 : Φ ((γ 0)⁻¹ * h) = 0 ↦
          Function.mem_support.mp hh (by change Φ ((γ 0)⁻¹ * h) • π h x = 0; rw [h0, zero_smul])))
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ ∫ h : G, Φ ((γ t)⁻¹ * h) • π h x ∂μG)
      (∫ h : G, Φ' ((γ 0)⁻¹ * h) • π h x ∂μG) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun t ↦
        ((hΦ_cont.comp (continuous_const_mul (γ t)⁻¹)).smul (hcont x)).aestronglyMeasurable)
      h0_int
      (((hΦ'_cont.comp (continuous_const_mul (γ 0)⁻¹)).smul (hcont x)).aestronglyMeasurable)
      (Eventually.of_forall fun h t ht ↦ ?_) hbfn_int
      (Eventually.of_forall fun h t _ ↦ hpt_deriv h t)).2
    by_cases hh : h ∈ K_big
    · simp only [bfn, Set.indicator_of_mem hh]
      rw [norm_smul, hu.norm_map]
      exact (le_abs_self _).trans ((hMb (t, h) ⟨ht, hh⟩).trans (le_max_left _ _))
    · have hnot : (γ t)⁻¹ * h ∉ K_u := fun hm ↦
        hh ⟨(t, (γ t)⁻¹ * h), ⟨ht, hm⟩, mul_inv_cancel_left (γ t) h⟩
      have h0 : Φ' ((γ t)⁻¹ * h) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr hm)
      simp [bfn, Set.indicator_of_notMem hh, h0]
  have hd_rhs' : HasDerivAt (fun t : ℝ ↦ archOrbitMap e π v₀ (matExpGL X t).val)
      (adelicConvOp μG π hunit hcont Φ' hΦ'_cont hΦ'_supp x) 0 := by
    have heq_fn (t : ℝ) :
        archOrbitMap e π v₀ (matExpGL X t).val = ∫ h : G, Φ ((γ t)⁻¹ * h) • π h x ∂μG :=
      archOrbitMap_placeFactorKernel_unit_eq he he_symm μG π hunit hcont φ hψ_cont hψ_supp x
        (matExpGL X t)
    have hrhs_eq : (∫ h : G, Φ' ((γ 0)⁻¹ * h) • π h x ∂μG) =
        adelicConvOp μG π hunit hcont Φ' hΦ'_cont hΦ'_supp x := by
      simp only [hγ0, inv_one, one_mul, adelicConvOp_apply]
      rfl
    exact (hrhs_eq ▸ hd_rhs).congr_of_eventuallyEq (Eventually.of_forall heq_fn)
  exact hd_lhs.unique hd_rhs'

private lemma adelicConvOp_placeFactorKernel_add (he : Continuous e)
    (he_symm : Continuous e.symm)
    (φ₁ φ₂ : smoothUGLSubmodule 𝕂 n) {ψ : AwayArchFinGL F n w → ℂ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H) :
    adelicConvOp μG π hunit hcont (placeFactorKernel e (φ₁ + φ₂).1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL (φ₁ + φ₂)).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm (φ₁ + φ₂) hψ_supp) x =
      adelicConvOp μG π hunit hcont (placeFactorKernel e φ₁.1 ψ)
          (continuous_placeFactorKernel he (contDiff_smoothUGL φ₁).continuous hψ_cont)
          (hasCompactSupport_placeFactorKernel he_symm φ₁ hψ_supp) x +
        adelicConvOp μG π hunit hcont (placeFactorKernel e φ₂.1 ψ)
          (continuous_placeFactorKernel he (contDiff_smoothUGL φ₂).continuous hψ_cont)
          (hasCompactSupport_placeFactorKernel he_symm φ₂ hψ_supp) x := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have hint (φ₀ : smoothUGLSubmodule 𝕂 n) :
      Integrable (fun g : G ↦ placeFactorKernel e φ₀.1 ψ g • π g x) μG :=
    ((continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ_cont).smul
      (hcont x)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset (hasCompactSupport_placeFactorKernel he_symm φ₀ hψ_supp)
        (isClosed_tsupport _)
        (closure_mono fun g hg ↦ Function.mem_support.mpr
          fun h0 : placeFactorKernel e φ₀.1 ψ g = 0 ↦
            Function.mem_support.mp hg
              (by change placeFactorKernel e φ₀.1 ψ g • π g x = 0; rw [h0, zero_smul])))
  simp only [adelicConvOp_apply]
  rw [← integral_add (hint φ₁) (hint φ₂)]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  simp only [placeFactorKernel_apply, Submodule.coe_add, Pi.add_apply, add_mul, add_smul]

private lemma adelicConvOp_placeFactorKernel_smul (he : Continuous e)
    (he_symm : Continuous e.symm)
    (c : ℂ) (φ : smoothUGLSubmodule 𝕂 n) {ψ : AwayArchFinGL F n w → ℂ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H) :
    adelicConvOp μG π hunit hcont (placeFactorKernel e (c • φ).1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL (c • φ)).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm (c • φ) hψ_supp) x =
      c • adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x := by
  simp only [adelicConvOp_apply, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  simp only [placeFactorKernel_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    mul_assoc, mul_smul]

private lemma archUEA_placeFactorKernel_adelicConvOp_aux [μG.IsMulLeftInvariant] (he : Continuous e)
    (he_symm : Continuous e.symm)
    (D_orb : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (archSmoothSubmodule e π))
    (D_mat : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (smoothUGLSubmodule 𝕂 n))
    {c₁ c₂ : ℂ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) 𝕂}
    (hD_orb_ι : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (v : archSmoothSubmodule e π),
      (D_orb (UniversalEnvelopingAlgebra.ι ℂ X) v).1 =
        c₁ • fderiv ℝ (archOrbitMap e π v.1) 1 (A₁ X) +
          c₂ • fderiv ℝ (archOrbitMap e π v.1) 1 (A₂ X))
    (hD_mat_ι : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (φ : smoothUGLSubmodule 𝕂 n),
      D_mat (UniversalEnvelopingAlgebra.ι ℂ X) φ =
        c₁ • matLeftLieEnd (A₁ X) φ + c₂ • matLeftLieEnd (A₂ X) φ)
    {ψ : AwayArchFinGL F n w → ℂ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ∀ (φ : smoothUGLSubmodule 𝕂 n) (x : H),
      (D_orb Z ⟨adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x,
        placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule
          he he_symm μG π hunit hcont φ hψ_cont hψ_supp x⟩).1 =
      adelicConvOp μG π hunit hcont (placeFactorKernel e (D_mat Z φ).1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat Z φ)).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm (D_mat Z φ) hψ_supp) x := by
  refine uea_induction
    (P := fun Z ↦ ∀ (φ : smoothUGLSubmodule 𝕂 n) (x : H),
      (D_orb Z ⟨adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x,
        placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule
          he he_symm μG π hunit hcont φ hψ_cont hψ_supp x⟩).1 =
      adelicConvOp μG π hunit hcont (placeFactorKernel e (D_mat Z φ).1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat Z φ)).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm (D_mat Z φ) hψ_supp) x)
    (fun r φ x ↦ by
      simp only [AlgHom.commutes, Module.algebraMap_end_apply, Submodule.coe_smul_of_tower]
      exact (adelicConvOp_placeFactorKernel_smul μG π hunit hcont he he_symm r φ hψ_cont hψ_supp
        x).symm)
    (fun X φ x ↦ ?_)
    (fun a b ha hb φ x ↦ ?_)
    (fun a b ha hb φ x ↦ ?_) Z
  · rw [hD_orb_ι,
      fderiv_archOrbitMap_placeFactorKernel_one μG π hunit hcont he he_symm φ (A₁ X) hψ_cont
        hψ_supp x,
      fderiv_archOrbitMap_placeFactorKernel_one μG π hunit hcont he he_symm φ (A₂ X) hψ_cont
        hψ_supp x]
    simp_rw [hD_mat_ι X φ]
    rw [adelicConvOp_placeFactorKernel_add μG π hunit hcont he he_symm _ _ hψ_cont hψ_supp x,
      adelicConvOp_placeFactorKernel_smul μG π hunit hcont he he_symm _ _ hψ_cont hψ_supp x,
      adelicConvOp_placeFactorKernel_smul μG π hunit hcont he he_symm _ _ hψ_cont hψ_supp x]
  · have hb_sub : D_orb b
        ⟨adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ) _ _ x, _⟩ =
        ⟨adelicConvOp μG π hunit hcont (placeFactorKernel e (D_mat b φ).1 ψ) _ _ x,
          placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule
            he he_symm μG π hunit hcont (D_mat b φ) hψ_cont hψ_supp x⟩ :=
      Subtype.ext (hb φ x)
    simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hb_sub, ha (D_mat b φ) x]
  · simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ha φ x, hb φ x]
    exact (adelicConvOp_placeFactorKernel_add μG π hunit hcont he he_symm (D_mat a φ) (D_mat b φ)
      hψ_cont hψ_supp x).symm
end FactorizedOrbitCalculus

section ScalarTheorem

private lemma adelicArchPlace_central_enveloping_scalar_aux
    {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F}
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] [Measure.IsOpenPosMeasure μQ]
    (hω : ω.shift = 0) (hirr : IsTopologicallyIrreducible π)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (u : W), π g u.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (u : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hu' : π h u.1 ∈ W),
      ι ⟨π h u.1, hu'⟩ g = ι u (g * h))
    (hι_cont : ∀ u : W, Continuous (ι u))
    (hγ : ∀ (u : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι u (rationalGLHom (𝓞 F) F n γ * g) = ι u g)
    (hz : ∀ (u : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι u (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι u g)
    {C : ℝ} (hC : 0 < C)
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (hex_smooth_op : ∃ (φ₀ : smoothUGLSubmodule 𝕂 n) (ψ₀ : AwayArchFinGL F n w → ℂ)
      (hψ₀_cont : Continuous ψ₀) (hψ₀_supp : HasCompactSupport ψ₀) (B₀ : ℝ),
      adelicConvOp μG π hunit hcont (placeFactorKernel e φ₀.1 ψ₀)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp) ≠ 0 ∧
      ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        ‖smoothAutomorphicConv μG ι (placeFactorKernel e φ₀.1 ψ₀) u g‖ ≤ B₀ * ‖u.1‖)
    (D_orb : Module.End ℂ (archSmoothSubmodule e π))
    (D_mat : Module.End ℂ (smoothUGLSubmodule 𝕂 n))
    (hD_map : ∀ (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) (v : archSmoothSubmodule e π),
      (D_orb ⟨π g₀ v.1, map_mem_archSmoothSubmodule e π g₀ v.2⟩).1 = π g₀ (D_orb v).1)
    (hD_conv : ∀ (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
      (hΦ_supp : HasCompactSupport Φ) (v : archSmoothSubmodule e π),
      (D_orb ⟨adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp v.1,
        adelicConvOp_mem_archSmoothSubmodule he μG π hunit hcont Φ hΦ_cont hΦ_supp v.2⟩).1 =
        adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp (D_orb v).1)
    (hD_adj : ∀ (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) (hΦ_cont : Continuous Φ)
      (hΦ_supp : HasCompactSupport Φ) (v : archSmoothSubmodule e π),
      (D_orb ⟨(adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint v.1,
        adelicConvOp_adjoint_mem_archSmoothSubmodule he μG π hunit hcont Φ hΦ_cont hΦ_supp v.2⟩).1 =
        (adelicConvOp μG π hunit hcont Φ hΦ_cont hΦ_supp).adjoint (D_orb v).1)
    (hD_pf : ∀ (φ : smoothUGLSubmodule 𝕂 n) (ψ : AwayArchFinGL F n w → ℂ)
      (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H),
      (D_orb ⟨adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x,
        placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule
          he he_symm μG π hunit hcont φ hψ_cont hψ_supp x⟩).1 =
      adelicConvOp μG π hunit hcont (placeFactorKernel e (D_mat φ).1 ψ)
        (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat φ)).continuous hψ_cont)
        (hasCompactSupport_placeFactorKernel he_symm (D_mat φ) hψ_supp) x) :
    ∃ χZ : ℂ,
      (∀ (φ : smoothUGLSubmodule 𝕂 n) (ψ : AwayArchFinGL F n w → ℂ)
          (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H),
        adelicConvOp μG π hunit hcont (placeFactorKernel e (D_mat φ).1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat φ)).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm (D_mat φ) hψ_supp) x =
          χZ • adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x) ∧
      (∀ (φ : smoothUGLSubmodule 𝕂 n) (ψ : AwayArchFinGL F n w → ℂ)
          (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) {B B' : ℝ}
          (hbound : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
            ‖smoothAutomorphicConv μG ι (placeFactorKernel e φ.1 ψ) u g‖ ≤ B * ‖u.1‖)
          (hbound' : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
            ‖smoothAutomorphicConv μG ι (placeFactorKernel e (D_mat φ).1 ψ) u g‖ ≤ B' * ‖u.1‖)
          (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        adelicExtendedConv μG hW_dense ι hι_cont (placeFactorKernel e (D_mat φ).1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat φ)).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm (D_mat φ) hψ_supp) hbound' x g =
          χZ * adelicExtendedConv μG hW_dense ι hι_cont (placeFactorKernel e φ.1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) hbound x g) := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have : T2Space G := QuotientHaar.t2Space_adelicGL F n
  obtain ⟨φ₀, ψ₀, hψ₀_cont, hψ₀_supp, B₀, hT₀_ne, hB₀⟩ := hex_smooth_op
  let Φ₀ := placeFactorKernel e φ₀.1 ψ₀
  have hΦ₀_cont := continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont
  have hΦ₀_supp := hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp
  let T₀ := adelicConvOp μG π hunit hcont Φ₀ hΦ₀_cont hΦ₀_supp
  have hT₀_comp : IsCompactOperator T₀ :=
    isCompactOperator_adelicConvOp μG hω π hunit hcont μQ hW_inv ι hι_eqv hι_cont hγ hz hC
      hint_sq hl2_sq hW_dense Φ₀ hΦ₀_cont hΦ₀_supp hB₀
  obtain ⟨lam₀, hlam₀_pos, hE₀_fd, hE₀_pos⟩ :=
    exists_pos_eigenvalue_finiteDimensional_eigenspace hT₀_comp hT₀_ne
  let E₀ := LinearMap.ker ((T₀.comp T₀.adjoint - (lam₀ : ℂ) • 1).toLinearMap)
  have : FiniteDimensional ℂ E₀ := hE₀_fd
  have : Nontrivial E₀ := Module.nontrivial_of_finrank_pos hE₀_pos
  have hlam₀_c_ne : (lam₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₀_pos.ne'
  have hE₀_eq (v : E₀) : T₀ (T₀.adjoint v.1) = (lam₀ : ℂ) • v.1 := sub_eq_zero.mp v.2
  have hE₀_smooth (v : E₀) : v.1 ∈ archSmoothSubmodule e π := by
    have hv_eq : v.1 = (lam₀ : ℂ)⁻¹ • T₀ (T₀.adjoint v.1) := by
      rw [hE₀_eq v, inv_smul_smul₀ hlam₀_c_ne]
    rw [hv_eq]
    exact Submodule.smul_mem _ _
      (placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule
        he he_symm μG π hunit hcont φ₀ hψ₀_cont hψ₀_supp (T₀.adjoint v.1))
  have hDZ_mem (v : E₀) : (D_orb ⟨v.1, hE₀_smooth v⟩).1 ∈ E₀ := by
    let vs : archSmoothSubmodule e π := ⟨v.1, hE₀_smooth v⟩
    have h1 := hD_adj Φ₀ hΦ₀_cont hΦ₀_supp vs
    have h2 := hD_conv Φ₀ hΦ₀_cont hΦ₀_supp
      ⟨T₀.adjoint v.1,
        adelicConvOp_adjoint_mem_archSmoothSubmodule he μG π hunit hcont Φ₀ hΦ₀_cont hΦ₀_supp vs.2⟩
    let w_sm : archSmoothSubmodule e π :=
      ⟨T₀ (T₀.adjoint v.1),
        adelicConvOp_mem_archSmoothSubmodule he μG π hunit hcont Φ₀ hΦ₀_cont hΦ₀_supp
          (adelicConvOp_adjoint_mem_archSmoothSubmodule he μG π hunit hcont Φ₀ hΦ₀_cont hΦ₀_supp
            vs.2)⟩
    have hcomm : T₀ (T₀.adjoint (D_orb vs).1) = (D_orb w_sm).1 := by
      dsimp only [T₀, w_sm] at h1 h2 ⊢
      rw [← h1, ← h2]
    have hsv : w_sm = (lam₀ : ℂ) • vs := Subtype.ext (hE₀_eq v)
    change T₀ (T₀.adjoint (D_orb vs).1) - (lam₀ : ℂ) • (D_orb vs).1 = 0
    rw [hcomm, hsv, LinearMap.map_smul, Submodule.coe_smul_of_tower, sub_self]
  let DZ_E₀ : Module.End ℂ E₀ :=
    { toFun v := ⟨(D_orb ⟨v.1, hE₀_smooth v⟩).1, hDZ_mem v⟩
      map_add' v₁ v₂ := Subtype.ext <| by
        have h12 : (⟨(v₁ + v₂).1, hE₀_smooth (v₁ + v₂)⟩ : archSmoothSubmodule e π) =
            ⟨v₁.1, hE₀_smooth v₁⟩ + ⟨v₂.1, hE₀_smooth v₂⟩ := rfl
        change (D_orb ⟨(v₁ + v₂).1, hE₀_smooth (v₁ + v₂)⟩).1 =
          (D_orb ⟨v₁.1, hE₀_smooth v₁⟩).1 + (D_orb ⟨v₂.1, hE₀_smooth v₂⟩).1
        rw [h12, map_add, Submodule.coe_add]
      map_smul' c v := Subtype.ext <| by
        have hcv : (⟨(c • v).1, hE₀_smooth (c • v)⟩ : archSmoothSubmodule e π) =
            c • ⟨v.1, hE₀_smooth v⟩ := rfl
        change (D_orb ⟨(c • v).1, hE₀_smooth (c • v)⟩).1 = c • (D_orb ⟨v.1, hE₀_smooth v⟩).1
        rw [hcv, LinearMap.map_smul, Submodule.coe_smul_of_tower] }
  obtain ⟨χZ, hχZ_eig⟩ := Module.End.exists_eigenvalue DZ_E₀
  obtain ⟨v₀, hv₀_eig, hv₀_ne⟩ := hχZ_eig.exists_hasEigenvector
  rw [Module.End.mem_genEigenspace_one] at hv₀_eig
  have hv₀_H_ne : v₀.1 ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
  have hv₀_Z : (D_orb ⟨v₀.1, hE₀_smooth v₀⟩).1 = χZ • v₀.1 := congrArg Subtype.val hv₀_eig
  let eigSub : Submodule ℂ H :=
    (LinearMap.ker (D_orb - χZ • LinearMap.id)).map (archSmoothSubmodule e π).subtype
  have hv₀_mem_eig : v₀.1 ∈ eigSub :=
    ⟨⟨v₀.1, hE₀_smooth v₀⟩, LinearMap.mem_ker.mpr (Subtype.ext (by simp [hv₀_Z])), rfl⟩
  have heigSub_inv : ∀ (g₀ : G), ∀ u ∈ eigSub, π g₀ u ∈ eigSub := by
    rintro g₀ _ ⟨us, hus, rfl⟩
    have hus_eq : (D_orb us).1 = χZ • us.1 :=
      sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hus))
    refine ⟨⟨π g₀ us.1, map_mem_archSmoothSubmodule e π g₀ us.2⟩,
      LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
    change (D_orb ⟨π g₀ us.1, _⟩).1 - χZ • π g₀ us.1 = 0
    rw [hD_map g₀ us, hus_eq, ContinuousLinearMap.map_smul, sub_self]
  have horb_le : orbitSpan π v₀.1 ≤ eigSub :=
    orbitSpan_le_of_invariant π heigSub_inv hv₀_mem_eig
  have horb_dense : Dense (orbitSpan π v₀.1 : Set H) :=
    ((isTopologicallyIrreducible_iff_dense_span_orbit π).mp hirr).2 v₀.1 hv₀_H_ne
  have hop_all (φ : smoothUGLSubmodule 𝕂 n) (ψ : AwayArchFinGL F n w → ℂ)
      (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H) :
      adelicConvOp μG π hunit hcont (placeFactorKernel e (D_mat φ).1 ψ)
          (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat φ)).continuous hψ_cont)
          (hasCompactSupport_placeFactorKernel he_symm (D_mat φ) hψ_supp) x =
        χZ • adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
          (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
          (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x := by
    let L₁ := adelicConvOp μG π hunit hcont (placeFactorKernel e (D_mat φ).1 ψ)
      (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat φ)).continuous hψ_cont)
      (hasCompactSupport_placeFactorKernel he_symm (D_mat φ) hψ_supp)
    let L₀ := adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
      (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
      (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp)
    have hd_orb : DenseRange (orbitSpan π v₀.1).subtypeL := by
      simpa [Subtype.range_coe] using horb_dense
    refine hd_orb.induction_on x (isClosed_eq L₁.continuous (continuous_const.smul L₀.continuous))
      fun u ↦ ?_
    obtain ⟨us, hus, hus_val⟩ := horb_le u.2
    have hus_eq : (D_orb us).1 = χZ • us.1 :=
      sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hus))
    change L₁ u.1 = χZ • L₀ u.1
    rw [← hus_val, Submodule.subtype_apply]
    dsimp only [L₁, L₀]
    rw [← hD_pf φ ψ hψ_cont hψ_supp us.1]
    have hsub_eq : (⟨adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ) _ _ us.1,
          placeFactorKernel_adelicConvOp_mem_archSmoothSubmodule
            he he_symm μG π hunit hcont φ hψ_cont hψ_supp us.1⟩ : archSmoothSubmodule e π) =
        ⟨adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ) _ _ us.1,
          adelicConvOp_mem_archSmoothSubmodule he μG π hunit hcont (placeFactorKernel e φ.1 ψ) _ _
            us.2⟩ := rfl
    rw [hsub_eq, hD_conv (placeFactorKernel e φ.1 ψ) _ _ us, hus_eq, ContinuousLinearMap.map_smul]
  refine ⟨χZ, hop_all, fun φ ψ hψ_cont hψ_supp {B B'} hbound hbound' x g ↦ ?_⟩
  let Φ₁ := placeFactorKernel e (D_mat φ).1 ψ
  let Φ₀' := placeFactorKernel e φ.1 ψ
  have hΦ₁_c := continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat φ)).continuous hψ_cont
  have hΦ₁_s := hasCompactSupport_placeFactorKernel he_symm (D_mat φ) hψ_supp
  have hΦ₀'_c := continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont
  have hΦ₀'_s := hasCompactSupport_placeFactorKernel he_symm φ hψ_supp
  let Φ_d : G → ℂ := fun h ↦ Φ₁ h - χZ * Φ₀' h
  have hΦ_d_c : Continuous Φ_d := hΦ₁_c.sub (continuous_const.mul hΦ₀'_c)
  have hΦ_d_s : HasCompactSupport Φ_d :=
    IsCompact.of_isClosed_subset (hΦ₁_s.union hΦ₀'_s) (isClosed_tsupport _)
      (closure_minimal (fun h hh ↦ by
        by_contra hnot
        have h1 : Φ₁ h = 0 := image_eq_zero_of_notMem_tsupport fun m ↦ hnot (Or.inl m)
        have h2 : Φ₀' h = 0 := image_eq_zero_of_notMem_tsupport fun m ↦ hnot (Or.inr m)
        exact Function.mem_support.mp hh (by simp [Φ_d, h1, h2]))
        ((isClosed_tsupport _).union (isClosed_tsupport _)))
  have hsm_sub (u : W) (h : G) :
      smoothAutomorphicConv μG ι Φ_d u h =
        smoothAutomorphicConv μG ι Φ₁ u h - χZ * smoothAutomorphicConv μG ι Φ₀' u h := by
    have hint (Φ : G → ℂ) (hc : Continuous Φ) (hs : HasCompactSupport Φ) :
        Integrable (fun y : G ↦ Φ y * ι u (h * y)) μG :=
      (hc.mul ((hι_cont u).comp (continuous_const.mul continuous_id)))
        |>.integrable_of_hasCompactSupport
        (IsCompact.of_isClosed_subset hs (isClosed_tsupport _)
          (closure_mono fun y hy ↦ Function.mem_support.mpr fun h0 : Φ y = 0 ↦
            Function.mem_support.mp hy (by change Φ y * ι u (h * y) = 0; rw [h0, zero_mul])))
    simp only [smoothAutomorphicConv_apply, Φ_d]
    have heq_i (y : G) : (Φ₁ y - χZ * Φ₀' y) * ι u (h * y) =
        Φ₁ y * ι u (h * y) - χZ * (Φ₀' y * ι u (h * y)) := by ring
    simp_rw [heq_i]
    rw [integral_sub (hint Φ₁ hΦ₁_c hΦ₁_s) ((hint Φ₀' hΦ₀'_c hΦ₀'_s).const_mul χZ),
      integral_const_mul]
  have hbound_d : ∀ (u : W) (h : G),
      ‖smoothAutomorphicConv μG ι Φ_d u h‖ ≤ (max B' 0 + ‖χZ‖ * max B 0) * ‖u.1‖ := fun u h ↦ by
    rw [hsm_sub]
    calc ‖smoothAutomorphicConv μG ι Φ₁ u h - χZ * smoothAutomorphicConv μG ι Φ₀' u h‖
        ≤ ‖smoothAutomorphicConv μG ι Φ₁ u h‖ + ‖χZ‖ * ‖smoothAutomorphicConv μG ι Φ₀' u h‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ max B' 0 * ‖u.1‖ + ‖χZ‖ * (max B 0 * ‖u.1‖) := by
          gcongr
          · exact (hbound' u h).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          · exact (hbound u h).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ = (max B' 0 + ‖χZ‖ * max B 0) * ‖u.1‖ := by ring
  have hop_d : adelicConvOp μG π hunit hcont Φ_d hΦ_d_c hΦ_d_s x = 0 := by
    have hint (Φ : G → ℂ) (hc : Continuous Φ) (hs : HasCompactSupport Φ) :
        Integrable (fun y : G ↦ Φ y • π y x) μG :=
      (hc.smul (hcont x)).integrable_of_hasCompactSupport
        (IsCompact.of_isClosed_subset hs (isClosed_tsupport _)
          (closure_mono fun y hy ↦ Function.mem_support.mpr fun h0 : Φ y = 0 ↦
            Function.mem_support.mp hy (by change Φ y • π y x = 0; rw [h0, zero_smul])))
    have heq : adelicConvOp μG π hunit hcont Φ_d hΦ_d_c hΦ_d_s x =
        adelicConvOp μG π hunit hcont Φ₁ hΦ₁_c hΦ₁_s x -
          χZ • adelicConvOp μG π hunit hcont Φ₀' hΦ₀'_c hΦ₀'_s x := by
      simp only [adelicConvOp_apply, Φ_d, sub_smul, mul_smul]
      rw [← integral_smul]
      exact integral_sub (hint Φ₁ hΦ₁_c hΦ₁_s) ((hint Φ₀' hΦ₀'_c hΦ₀'_s).smul χZ)
    rw [heq, hop_all φ ψ hψ_cont hψ_supp x, sub_self]
  have hmem_d : adelicConvOp μG π hunit hcont Φ_d hΦ_d_c hΦ_d_s x ∈ W := hop_d ▸ W.zero_mem
  have hzero_d :
      adelicExtendedConv μG hW_dense ι hι_cont Φ_d hΦ_d_c hΦ_d_s hbound_d x g = 0 := by
    rw [adelicExtendedConv_eq_iota_of_mem μG hω π hunit hcont μQ hW_inv ι hι_eqv hι_cont hγ hz
      hint_sq hl2_sq hW_dense Φ_d hΦ_d_c hΦ_d_s hbound_d x hmem_d g]
    have hsub0 : (⟨adelicConvOp μG π hunit hcont Φ_d hΦ_d_c hΦ_d_s x, hmem_d⟩ : W) = 0 :=
      Subtype.ext hop_d
    rw [hsub0, map_zero, Pi.zero_apply]
  have hd : DenseRange W.subtypeL := by simpa [Subtype.range_coe] using hW_dense
  let ev_g : BoundedContinuousFunction G ℂ →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ g
  have hlin_all : ∀ y : H,
      adelicExtendedConv μG hW_dense ι hι_cont Φ_d hΦ_d_c hΦ_d_s hbound_d y g =
        adelicExtendedConv μG hW_dense ι hι_cont Φ₁ hΦ₁_c hΦ₁_s hbound' y g -
          χZ * adelicExtendedConv μG hW_dense ι hι_cont Φ₀' hΦ₀'_c hΦ₀'_s hbound y g := by
    intro y
    refine hd.induction_on y
      (isClosed_eq
        (ev_g.continuous.comp (adelicExtendedConv μG hW_dense ι hι_cont Φ_d hΦ_d_c hΦ_d_s
          hbound_d).continuous)
        ((ev_g.continuous.comp (adelicExtendedConv μG hW_dense ι hι_cont Φ₁ hΦ₁_c hΦ₁_s
          hbound').continuous).sub
          (continuous_const.mul (ev_g.continuous.comp (adelicExtendedConv μG hW_dense ι hι_cont
            Φ₀' hΦ₀'_c hΦ₀'_s hbound).continuous))))
      fun u ↦ ?_
    change adelicExtendedConv _ _ _ _ Φ_d _ _ _ u.1 g =
      adelicExtendedConv _ _ _ _ Φ₁ _ _ _ u.1 g - χZ * adelicExtendedConv _ _ _ _ Φ₀' _ _ _ u.1 g
    simp_rw [adelicExtendedConv_coe_mem]
    exact hsm_sub u g
  exact sub_eq_zero.mp ((hlin_all x).symm.trans hzero_d)

/-- **Archimedean Central Enveloping Scalar Theorem (Real Place)**: on a topologically irreducible
unitary representation $\pi$ admitting an $L^2(\mu_Q)$-isometric realization on dense $W \le H$ with
a nonzero smooth factorized convolution bounded in $L^\infty$, every
$\mathrm{Ad}(\mathrm{GL}_n(\mathbb{R}))$-invariant element $Z \in U(\mathfrak{gl}_n(\mathbb{C}))$
acts by a single scalar $\chi_Z \in \mathbb{C}$ on all smooth factorized convolutions
$\pi(\varphi \otimes_e \psi)$ and extended automorphic convolutions $F_{\varphi \otimes_e \psi, x}$
at any real place $e : F_w \simeq_{+*} \mathbb{R}$. -/
theorem adelicRealPlace_central_enveloping_scalar
    {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F}
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] [Measure.IsOpenPosMeasure μQ]
    (hω : ω.shift = 0) (hirr : IsTopologicallyIrreducible π)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (u : W), π g u.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (u : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hu' : π h u.1 ∈ W),
      ι ⟨π h u.1, hu'⟩ g = ι u (g * h))
    (hι_cont : ∀ u : W, Continuous (ι u))
    (hγ : ∀ (u : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι u (rationalGLHom (𝓞 F) F n γ * g) = ι u g)
    (hz : ∀ (u : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι u (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι u g)
    {C : ℝ} (hC : 0 < C)
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    {e : w.Completion ≃+* ℝ} (he : Continuous e) (he_symm : Continuous e.symm)
    (hex_smooth_op : ∃ (φ₀ : smoothUGLSubmodule ℝ n) (ψ₀ : AwayArchFinGL F n w → ℂ)
      (hψ₀_cont : Continuous ψ₀) (hψ₀_supp : HasCompactSupport ψ₀) (B₀ : ℝ),
      adelicConvOp μG π hunit hcont (placeFactorKernel e φ₀.1 ψ₀)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp) ≠ 0 ∧
      ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        ‖smoothAutomorphicConv μG ι (placeFactorKernel e φ₀.1 ψ₀) u g‖ ≤ B₀ * ‖u.1‖)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℝ, ueaAdjointReal u Z = Z) :
    ∃ χZ : ℂ,
      (∀ (φ : smoothUGLSubmodule ℝ n) (ψ : AwayArchFinGL F n w → ℂ)
          (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H),
        adelicConvOp μG π hunit hcont
            (placeFactorKernel e (ueaMatEndReal n Z φ).1 ψ)
            (continuous_placeFactorKernel he
              (contDiff_smoothUGL (ueaMatEndReal n Z φ)).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm (ueaMatEndReal n Z φ) hψ_supp) x =
          χZ • adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x) ∧
      (∀ (φ : smoothUGLSubmodule ℝ n) (ψ : AwayArchFinGL F n w → ℂ)
          (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) {B B' : ℝ}
          (hbound : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
            ‖smoothAutomorphicConv μG ι (placeFactorKernel e φ.1 ψ) u g‖ ≤ B * ‖u.1‖)
          (hbound' : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
            ‖smoothAutomorphicConv μG ι
              (placeFactorKernel e (ueaMatEndReal n Z φ).1 ψ) u g‖ ≤ B' * ‖u.1‖)
          (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        adelicExtendedConv μG hW_dense ι hι_cont
            (placeFactorKernel e (ueaMatEndReal n Z φ).1 ψ)
            (continuous_placeFactorKernel he
              (contDiff_smoothUGL (ueaMatEndReal n Z φ)).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm (ueaMatEndReal n Z φ) hψ_supp)
            hbound' x g =
          χZ * adelicExtendedConv μG hW_dense ι hι_cont (placeFactorKernel e φ.1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) hbound x g) :=
  adelicArchPlace_central_enveloping_scalar_aux μG π μQ hω hirr hunit hcont hW_inv ι
    hι_eqv hι_cont hγ hz hC hint_sq hl2_sq hW_dense he he_symm hex_smooth_op
    (archUEAEndReal e π Z) (ueaMatEndReal n Z)
    (archUEAEndReal_map_of_adInvariant e π hZ)
    (fun Φ hc hs v ↦ archUEAEndReal_adelicConvOp_of_adInvariant he μG π hunit hcont Φ hc hs hZ v)
    (fun Φ hc hs v ↦
      archUEAEndReal_adelicConvOp_adjoint_of_adInvariant he μG π hunit hcont Φ hc hs hZ v)
    (fun φ ψ hc hs x ↦ archUEA_placeFactorKernel_adelicConvOp_aux μG π hunit hcont he he_symm
      (archUEAEndReal e π) (ueaMatEndReal n)
      (c₁ := 1) (c₂ := Complex.I) (A₁ := fun X ↦ X.map Complex.re) (A₂ := fun X ↦ X.map Complex.im)
      (fun X v ↦ by rw [archUEAEndReal_ι_apply, one_smul]; rfl)
      (fun X φ₀ ↦ by rw [ueaMatEndReal_ι, LinearMap.add_apply, LinearMap.smul_apply, one_smul])
      hc hs Z φ x)

/-- **Archimedean Central Enveloping Scalar Theorem (Complex Place)**: on a topologically
irreducible unitary representation $\pi$ admitting an $L^2(\mu_Q)$-isometric realization on dense
$W \le H$ with a nonzero smooth factorized convolution bounded in $L^\infty$, every
$\mathrm{Ad}(\mathrm{GL}_n(\mathbb{C}))$-invariant element $Z \in U(\mathfrak{gl}_n(\mathbb{C}))$
acts by a single scalar $\chi_Z \in \mathbb{C}$ on all smooth factorized convolutions
$\pi(\varphi \otimes_e \psi)$ and extended automorphic convolutions
$F_{\varphi \otimes_e \psi, x}$ (for the holomorphic Wirtinger enveloping action `ueaMatEndHol`) at
any complex place $e : F_w \simeq_{+*} \mathbb{C}$. -/
theorem adelicComplexPlace_central_enveloping_scalar
    {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    [BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F))]
    (μG : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)))
    [IsFiniteMeasureOnCompacts μG] [μG.IsMulLeftInvariant]
    {ω : TauCeti.GlobalNumberFields.HeckeCharacter F}
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    [MeasurableSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n))]
    (μQ : Measure (RightCosetQuotient (QuotientHaar.projectiveQuotientSubgroup F n)))
    [IsFiniteMeasure μQ] [Measure.IsOpenPosMeasure μQ]
    (hω : ω.shift = 0) (hirr : IsTopologicallyIrreducible π)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hcont : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    {W : Submodule ℂ H}
    (hW_inv : ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (u : W), π g u.1 ∈ W)
    (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
    (hι_eqv : ∀ (u : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hu' : π h u.1 ∈ W),
      ι ⟨π h u.1, hu'⟩ g = ι u (g * h))
    (hι_cont : ∀ u : W, Continuous (ι u))
    (hγ : ∀ (u : W) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι u (rationalGLHom (𝓞 F) F n γ * g) = ι u g)
    (hz : ∀ (u : W) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ι u (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * ι u g)
    {C : ℝ} (hC : 0 < C)
    (hint_sq : ∀ u : W, Integrable (leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ))) μQ)
    (hl2_sq : ∀ u : W, (∫ q, leftCosetEval (QuotientHaar.projectiveQuotientSubgroup F n)
      (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) q ∂μQ) = C * ‖u.1‖ ^ 2)
    (hW_dense : Dense (W : Set H))
    {e : w.Completion ≃+* ℂ} (he : Continuous e) (he_symm : Continuous e.symm)
    (hex_smooth_op : ∃ (φ₀ : smoothUGLSubmodule ℂ n) (ψ₀ : AwayArchFinGL F n w → ℂ)
      (hψ₀_cont : Continuous ψ₀) (hψ₀_supp : HasCompactSupport ψ₀) (B₀ : ℝ),
      adelicConvOp μG π hunit hcont (placeFactorKernel e φ₀.1 ψ₀)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp) ≠ 0 ∧
      ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        ‖smoothAutomorphicConv μG ι (placeFactorKernel e φ₀.1 ψ₀) u g‖ ≤ B₀ * ‖u.1‖)
    {Z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hZ : ∀ u : GL (Fin n) ℂ, ueaAdjoint u Z = Z) :
    ∃ χZ : ℂ,
      (∀ (φ : smoothUGLSubmodule ℂ n) (ψ : AwayArchFinGL F n w → ℂ)
          (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (x : H),
        adelicConvOp μG π hunit hcont
            (placeFactorKernel e (ueaMatEndHol n Z φ).1 ψ)
            (continuous_placeFactorKernel he
              (contDiff_smoothUGL (ueaMatEndHol n Z φ)).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm (ueaMatEndHol n Z φ) hψ_supp) x =
          χZ • adelicConvOp μG π hunit hcont (placeFactorKernel e φ.1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) x) ∧
      (∀ (φ : smoothUGLSubmodule ℂ n) (ψ : AwayArchFinGL F n w → ℂ)
          (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) {B B' : ℝ}
          (hbound : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
            ‖smoothAutomorphicConv μG ι (placeFactorKernel e φ.1 ψ) u g‖ ≤ B * ‖u.1‖)
          (hbound' : ∀ (u : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
            ‖smoothAutomorphicConv μG ι
              (placeFactorKernel e (ueaMatEndHol n Z φ).1 ψ) u g‖ ≤ B' * ‖u.1‖)
          (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        adelicExtendedConv μG hW_dense ι hι_cont
            (placeFactorKernel e (ueaMatEndHol n Z φ).1 ψ)
            (continuous_placeFactorKernel he
              (contDiff_smoothUGL (ueaMatEndHol n Z φ)).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm (ueaMatEndHol n Z φ) hψ_supp)
            hbound' x g =
          χZ * adelicExtendedConv μG hW_dense ι hι_cont (placeFactorKernel e φ.1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) hbound x g) :=
  adelicArchPlace_central_enveloping_scalar_aux μG π μQ hω hirr hunit hcont hW_inv ι
    hι_eqv hι_cont hγ hz hC hint_sq hl2_sq hW_dense he he_symm hex_smooth_op
    (archUEAEndHol e π Z) (ueaMatEndHol n Z)
    (archUEAEndHol_map_of_adInvariant e π hZ)
    (fun Φ hc hs v ↦ archUEAEndHol_adelicConvOp_of_adInvariant he μG π hunit hcont Φ hc hs hZ v)
    (fun Φ hc hs v ↦
      archUEAEndHol_adelicConvOp_adjoint_of_adInvariant he μG π hunit hcont Φ hc hs hZ v)
    (fun φ ψ hc hs x ↦ archUEA_placeFactorKernel_adelicConvOp_aux μG π hunit hcont he he_symm
      (archUEAEndHol e π) (ueaMatEndHol n)
      (c₁ := 2⁻¹) (c₂ := -(2⁻¹ * Complex.I)) (A₁ := id) (A₂ := fun X ↦ Complex.I • X)
      (fun X v ↦ by rw [archUEAEndHol_ι_apply, smul_sub, sub_eq_add_neg, smul_smul, neg_smul]; rfl)
      (fun X φ₀ ↦ by
        rw [ueaMatEndHol_ι, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_sub, sub_eq_add_neg, smul_smul,
          neg_smul (2⁻¹ * Complex.I) (matLeftLieEnd (Complex.I • X) φ₀)]
        rfl) hc hs Z φ x)
end ScalarTheorem

end CentralEnvelopingScalar

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.GardingCasimir

end PaperLib
