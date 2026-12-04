/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Weighted Shift Commutators and the Generalized Berger--Shaw Trace Formula

This module develops trace-class commutator calculus on complex Hilbert spaces, characterizes
trace-class membership and canonical traces for diagonal operators and unilateral weighted shifts
with respect to a countable orthonormal Hilbert basis, evaluates anti-Wick monomial commutator
traces, and proves the generalized Berger--Shaw commutator trace formula for polynomial functional
calculus.

## Main declarations

* `ContinuousLinearMap.diagCLM`, `ContinuousLinearMap.diagCLM_apply_basis`,
  `ContinuousLinearMap.norm_diagCLM_le`, `ContinuousLinearMap.diagCLM_mem_traceClass_iff`,
  `ContinuousLinearMap.diagCLM_operatorTrace`:
  diagonal operators on countable-basis Hilbert spaces, trace-class criterion, and trace sum.
* `ContinuousLinearMap.commutator_mem_traceClass_of_mem_traceClass`,
  `ContinuousLinearMap.polyCommutator_mem_traceClass_of_mem_traceClass`:
  trace-class ideal closure for power and polynomial commutators.
* `ContinuousLinearMap.weightedShift`, `ContinuousLinearMap.weightedShift_apply_basis`,
  `ContinuousLinearMap.norm_weightedShift_le`,
  `ContinuousLinearMap.adjoint_weightedShift_apply_basis_zero`,
  `ContinuousLinearMap.adjoint_weightedShift_apply_basis_succ`:
  unilateral weighted shift operators `S_r` and their Hilbert-space adjoints.
* `ContinuousLinearMap.weightedShiftCommutator_mem_traceClass_iff`,
  `ContinuousLinearMap.polyWeightedShiftCommutator_mem_traceClass`,
  `ContinuousLinearMap.antiWick_monomial_commutator_mem_traceClass`,
  `ContinuousLinearMap.operatorTrace_antiWick_commutator`,
  `ContinuousLinearMap.operatorTrace_polyWeightedShiftCommutator`:
  trace-class criterion for `[S_r†, S_r]`, anti-Wick monomial commutator traces, and the
  generalized Berger--Shaw commutator trace formula.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

namespace ContinuousLinearMap

/-! ### Section 1: Diagonal Operators and Trace-Class Commutator Ideal Closure -/

section DiagonalAndIdeal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded diagonal operator on a complete complex Hilbert space `H` with respect to a
countable Hilbert basis `b`, scaling `b n` by `d n`. -/
def diagCLM (b : HilbertBasis ℕ ℂ H) (d : ℕ → ℂ)
    (hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖)) : H →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) ⟨d, memℓp_infty hd⟩).comp
      b.repr.toLinearIsometry.toContinuousLinearMap)

omit [CompleteSpace H] in
/-- Action of `diagCLM b d hd` on a basis vector `b n`. -/
@[simp]
theorem diagCLM_apply_basis (b : HilbertBasis ℕ ℂ H) (d : ℕ → ℂ)
    (hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖)) (n : ℕ) :
    diagCLM b d hd (b n) = d n • b n := by
  change b.repr.symm ((lp.diagonalCLM (p := 2) ⟨d, memℓp_infty hd⟩) (b.repr (b n))) = d n • b n
  have h1 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((⟨d, memℓp_infty hd⟩ : ℓ^∞(ℕ, ℂ)) n * 1)) =
      d n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
    ext m
    simp [Pi.single_apply]
  rw [HilbertBasis.repr_self, lp.diagonalCLM_single, h1, map_smul, HilbertBasis.repr_symm_single]

omit [CompleteSpace H] in
/-- Operator-norm bound for `diagCLM b d hd`. -/
theorem norm_diagCLM_le (b : HilbertBasis ℕ ℂ H) (d : ℕ → ℂ)
    (hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖)) {C : ℝ} (hC : 0 ≤ C)
    (hdC : ∀ n : ℕ, ‖d n‖ ≤ C) :
    ‖diagCLM b d hd‖ ≤ C := by
  refine opNorm_le_bound _ hC fun x ↦ ?_
  change ‖b.repr.symm ((lp.diagonalCLM (p := 2) ⟨d, memℓp_infty hd⟩) (b.repr x))‖ ≤ C * ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  have hle := (lp.diagonalCLM (p := 2) ⟨d, memℓp_infty hd⟩).le_opNorm (b.repr x)
  rw [lp.norm_diagonalCLM, LinearIsometryEquiv.norm_map] at hle
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  exact lp.norm_le_of_forall_le hC fun n ↦ hdC n

/-- Membership of `diagCLM b d hd` in the trace-class ideal is equivalent to `ℓ¹`-summability of
the diagonal sequence `d`. -/
theorem diagCLM_mem_traceClass_iff (b : HilbertBasis ℕ ℂ H) (d : ℕ → ℂ)
    (hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖)) :
    diagCLM b d hd ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ↔
      Summable (fun n : ℕ ↦ ‖d n‖) := by
  refine ⟨fun hT ↦ ?_, fun hsum ↦ ?_⟩
  · have hs := summable_norm_inner_apply_of_mem_traceClass hT b
    refine hs.congr fun n ↦ ?_
    rw [diagCLM_apply_basis, inner_smul_right,
      (orthonormal_iff_ite.mp b.orthonormal) n n, ite_eq_left rfl, mul_one]
  · let R : ℕ → H →L[ℂ] H := fun n ↦ d n • InnerProductSpace.rankOne ℂ (b n) (b n)
    have hR_norm : ∀ n : ℕ, ‖R n‖ ≤ ‖d n‖ := fun n ↦ by
      rw [norm_smul, InnerProductSpace.rankOne_def, norm_smulRight_apply,
        innerSL_apply_norm, b.orthonormal.norm_eq_one n, mul_one, mul_one]
    have hR_sum : Summable R := .of_norm_bounded hsum hR_norm
    have hR_hasSum : HasSum R (diagCLM b d hd) := by
      suffices h_eq : (∑' n : ℕ, R n) = diagCLM b d hd from h_eq ▸ hR_sum.hasSum
      refine ext fun x ↦ ?_
      refine ((b.hasSum_repr x).mapL (∑' n : ℕ, R n)).unique ?_
      have hx := (b.hasSum_repr x).mapL (diagCLM b d hd)
      refine hx.congr_fun fun k ↦ ?_
      have hk : (∑' n : ℕ, R n) (b k) = d k • b k := by
        refine (hR_sum.hasSum.mapL (apply ℂ H (b k))).unique ?_
        convert hasSum_ite_eq k (d k • b k) with n
        simp only [R, apply_apply, smul_apply,
          InnerProductSpace.rankOne_apply, (orthonormal_iff_ite.mp b.orthonormal) n k]
        split_ifs with hnk
        · subst hnk; simp
        · simp
      rw [(diagCLM b d hd).map_smul, diagCLM_apply_basis, (∑' n : ℕ, R n).map_smul, hk]
    have hle := nuclearENorm_le_tsum_of_hasSum hR_hasSum
    have hR_nuc : ∀ n : ℕ, (R n).nuclearENorm = ENNReal.ofReal ‖d n‖ := fun n ↦ by
      rw [nuclearENorm_smul, nuclearENorm_rankOne,
        ← ofReal_norm (b n), b.orthonormal.norm_eq_one n, ENNReal.ofReal_one, mul_one, mul_one,
        ofReal_norm]
    simp_rw [hR_nuc] at hle
    have hfin : (diagCLM b d hd).nuclearENorm < ∞ :=
      hle.trans_lt (lt_of_le_of_ne le_top hsum.tsum_ofReal_ne_top)
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]

/-- Canonical trace of a trace-class diagonal operator `diagCLM b d hd`. -/
theorem diagCLM_operatorTrace (b : HilbertBasis ℕ ℂ H) (d : ℕ → ℂ)
    (hd : BddAbove (Set.range fun n : ℕ ↦ ‖d n‖))
    (hsum : Summable (fun n : ℕ ↦ ‖d n‖)) :
    (diagCLM b d hd).operatorTrace = ∑' n : ℕ, d n := by
  have hT := (diagCLM_mem_traceClass_iff b d hd).2 hsum
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b]
  refine tsum_congr fun n ↦ ?_
  rw [diagCLM_apply_basis, inner_smul_right,
    (orthonormal_iff_ite.mp b.orthonormal) n n, ite_eq_left rfl, mul_one]

private lemma mem_traceClass_iff_nuclearENorm_lt_top (T : H →L[ℂ] H) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ↔
      T.nuclearENorm < ∞ := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

private lemma comp_left_mem_traceClass {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (L : H →L[ℂ] H) :
    L ∘L T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  comp_left_mem_traceClass_of_nuclearENorm_lt_top
    ((mem_traceClass_iff_nuclearENorm_lt_top T).1 hT) L

private lemma comp_right_mem_traceClass {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (R : H →L[ℂ] H) :
    T ∘L R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  comp_right_mem_traceClass_of_nuclearENorm_lt_top
    ((mem_traceClass_iff_nuclearENorm_lt_top T).1 hT) R

private lemma hasSummableDiagonalTrace_of_mem_traceClass' {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    T.HasSummableDiagonalTrace (exists_hilbertBasis ℂ H).choose_spec.choose :=
  .of_norm (summable_norm_inner_apply_of_mem_traceClass hT _)

private lemma operatorTrace_finset_sum_of_mem_traceClass {ι : Type*} (s : Finset ι)
    (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s,
      f i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace :=
  operatorTrace_finset_sum
    fun i hi ↦ hasSummableDiagonalTrace_of_mem_traceClass' (hf i hi)

private lemma commutator_pow_left_mem_traceClass {A B : H →L[ℂ] H}
    (hAB : A ∘L B - B ∘L A ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (k : ℕ) :
    (A ^ k) ∘L B - B ∘L (A ^ k) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  induction k with
  | zero =>
    have h0 : (A ^ 0) ∘L B - B ∘L (A ^ 0) = 0 := by ext x; simp
    rw [h0]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hid : (A ^ (k + 1)) ∘L B - B ∘L (A ^ (k + 1)) =
        (A ^ k) ∘L (A ∘L B - B ∘L A) + ((A ^ k) ∘L B - B ∘L (A ^ k)) ∘L A := by
      ext x
      simp only [pow_succ, mul_def, sub_apply, add_apply, comp_apply, map_sub]
      abel
    rw [hid]
    exact Submodule.add_mem _ (comp_left_mem_traceClass hAB (A ^ k))
      (comp_right_mem_traceClass ih A)

/-- If `[A, B]` is trace class, then `[A ^ k, B ^ m]` is trace class for all `k, m : ℕ`. -/
theorem commutator_mem_traceClass_of_mem_traceClass {A B : H →L[ℂ] H}
    (hAB : A ∘L B - B ∘L A ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (k m : ℕ) :
    (A ^ k) ∘L (B ^ m) - (B ^ m) ∘L (A ^ k) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have hk := commutator_pow_left_mem_traceClass hAB k
  induction m with
  | zero =>
    have h0 : (A ^ k) ∘L (B ^ 0) - (B ^ 0) ∘L (A ^ k) = 0 := by ext x; simp
    rw [h0]
    exact Submodule.zero_mem _
  | succ m ih =>
    have hid : (A ^ k) ∘L (B ^ (m + 1)) - (B ^ (m + 1)) ∘L (A ^ k) =
        ((A ^ k) ∘L (B ^ m) - (B ^ m) ∘L (A ^ k)) ∘L B +
          (B ^ m) ∘L ((A ^ k) ∘L B - B ∘L (A ^ k)) := by
      ext x
      simp only [pow_succ, mul_def, sub_apply, add_apply, comp_apply, map_sub]
      abel
    rw [hid]
    exact Submodule.add_mem _ (comp_right_mem_traceClass ih B)
      (comp_left_mem_traceClass hk (B ^ m))

omit [CompleteSpace H] in
private lemma aeval_clm_eq_sum_range (T : H →L[ℂ] H) (f : Polynomial ℂ) :
    Polynomial.aeval T f = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • T ^ i := by
  conv_lhs => rw [f.as_sum_range]
  simp only [map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- If `[A, B]` is trace class, then `[g(A), f(B)]` is trace class for all `f, g : Polynomial ℂ`.
-/
theorem polyCommutator_mem_traceClass_of_mem_traceClass {A B : H →L[ℂ] H}
    (hAB : A ∘L B - B ∘L A ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (f g : Polynomial ℂ) :
    Polynomial.aeval A g ∘L Polynomial.aeval B f -
        Polynomial.aeval B f ∘L Polynomial.aeval A g ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [aeval_clm_eq_sum_range A g, aeval_clm_eq_sum_range B f]
  have hsum : (∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k • A ^ k) ∘L
      (∑ m ∈ Finset.range (f.natDegree + 1), f.coeff m • B ^ m) -
      (∑ m ∈ Finset.range (f.natDegree + 1), f.coeff m • B ^ m) ∘L
      (∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k • A ^ k) =
      ∑ k ∈ Finset.range (g.natDegree + 1), ∑ m ∈ Finset.range (f.natDegree + 1),
        (g.coeff k * f.coeff m) • ((A ^ k) ∘L (B ^ m) - (B ^ m) ∘L (A ^ k)) := by
    ext x
    simp only [sub_apply, comp_apply, sum_apply, smul_apply, map_sum,
      map_smul, Finset.smul_sum, smul_sub, smul_smul, mul_comm (f.coeff _) (g.coeff _)]
    rw [Finset.sum_comm (s := Finset.range (f.natDegree + 1))]
    simp only [← Finset.sum_sub_distrib]
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ _ (commutator_mem_traceClass_of_mem_traceClass hAB k m)

omit [CompleteSpace H] in
private lemma clm_eq_of_inner_eq {S T : H →L[ℂ] H}
    (h : ∀ y x : H, ⟪y, S x⟫_ℂ = ⟪y, T x⟫_ℂ) : S = T := by
  ext x
  apply sub_eq_zero.mp
  apply (@inner_self_eq_zero ℂ).mp
  rw [inner_sub_right, h (S x - T x) x, sub_self]

private lemma adjoint_one_clm :
    adjoint (1 : H →L[ℂ] H) = 1 :=
  clm_eq_of_inner_eq fun y x ↦ by
    rw [adjoint_inner_right, one_apply_eq_self, one_apply_eq_self]

private lemma adjoint_smul_clm (a : ℂ) (T : H →L[ℂ] H) :
    adjoint (a • T) = star a • adjoint T :=
  clm_eq_of_inner_eq fun y x ↦ by
    rw [adjoint_inner_right, smul_apply, inner_smul_left,
      smul_apply, inner_smul_right, adjoint_inner_right, Complex.star_def]

private lemma adjoint_pow_clm (T : H →L[ℂ] H) (n : ℕ) :
    adjoint (T ^ n) = adjoint T ^ n := by
  induction n with
  | zero => exact adjoint_one_clm
  | succ n ih =>
    rw [pow_succ, pow_succ', mul_def, mul_def, adjoint_comp, ih]

private lemma adjoint_aeval_clm (T : H →L[ℂ] H) (g : Polynomial ℂ) :
    adjoint (Polynomial.aeval T g) =
      Polynomial.aeval (adjoint T) (g.map (starRingEnd ℂ)) := by
  induction g using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.map_C, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      adjoint_smul_clm, adjoint_one_clm, starRingEnd_apply]
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a _ =>
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      mul_def, starRingEnd_apply]
    rw [adjoint_comp, adjoint_smul_clm, adjoint_one_clm, adjoint_pow_clm]
    ext x; simp

end DiagonalAndIdeal

/-! ### Section 2: General Unilateral Weighted Shifts and Berger--Shaw Trace Formula -/

section WeightedShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def lpWeightedShiftStep (r : ℕ → ℂ) (x : ℓ²(ℕ, ℂ)) : ℕ → ℂ
  | 0 => 0
  | n + 1 => r n * x n

private lemma lpWeightedShiftStep_memℓp (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) (x : ℓ²(ℕ, ℂ)) :
    Memℓp (lpWeightedShiftStep r x) 2 := by
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hx : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    (hx.mul_left ((⨆ k : ℕ, ‖r k‖) ^ 2))
  change ‖r n * x n‖ ^ 2 ≤ (⨆ k : ℕ, ‖r k‖) ^ 2 * ‖x n‖ ^ 2
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hr n) 2) (sq_nonneg _)

private def lpWeightedShift (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨lpWeightedShiftStep r x, lpWeightedShiftStep_memℓp r hr x⟩
      map_add' := fun x y ↦ by
        ext m; cases m with
        | zero => change (0 : ℂ) = (0 : ℂ) + (0 : ℂ); ring
        | succ n => change r n * (x n + y n) = r n * x n + r n * y n; ring
      map_smul' := fun c x ↦ by
        ext m; cases m with
        | zero => change (0 : ℂ) = c * (0 : ℂ); ring
        | succ n => change r n * (c * x n) = c * (r n * x n); ring }
    (⨆ n : ℕ, ‖r n‖)
    (fun x ↦ by
      set M : ℝ := ⨆ n : ℕ, ‖r n‖
      have hM : 0 ≤ M := le_trans (norm_nonneg (r 0)) (le_ciSup hr 0)
      have hx : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hy : Summable fun m : ℕ ↦ ‖lpWeightedShiftStep r x m‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lpWeightedShiftStep_memℓp r hr x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hsq : ‖(⟨lpWeightedShiftStep r x, lpWeightedShiftStep_memℓp r hr x⟩ : ℓ²(ℕ, ℂ))‖ ^ 2 ≤
          M ^ 2 * ‖x‖ ^ 2 := by
        have hnx := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
        have hny := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
          (⟨lpWeightedShiftStep r x, lpWeightedShiftStep_memℓp r hr x⟩ : ℓ²(ℕ, ℂ))
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnx hny
        rw [hny, hnx, ← hy.sum_add_tsum_nat_add 1, ← tsum_mul_left, Finset.sum_range_one]
        change ‖(0 : ℂ)‖ ^ 2 + ∑' n : ℕ, ‖r n * x n‖ ^ 2 ≤ ∑' n : ℕ, M ^ 2 * ‖x n‖ ^ 2
        rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
        refine ((summable_nat_add_iff 1).2 hy).tsum_le_tsum (fun n ↦ ?_)
          (hx.mul_left (M ^ 2))
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hr n) 2) (sq_nonneg _)
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hM (norm_nonneg x)),
        mul_pow]
      exact Real.sqrt_le_sqrt hsq)

/-- Unilateral weighted shift operator `S_r` on a complete complex Hilbert space `H` with respect
to a countable Hilbert basis `b` and bounded weight sequence `r : ℕ → ℂ`, mapping
`b n ↦ r n • b (n + 1)`. -/
def weightedShift (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) : H →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lpWeightedShift r hr).comp b.repr.toLinearIsometry.toContinuousLinearMap)

omit [CompleteSpace H] in
/-- Action of `weightedShift b r hr` on a basis vector `b n`. -/
@[simp]
theorem weightedShift_apply_basis (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) (n : ℕ) :
    weightedShift b r hr (b n) = r n • b (n + 1) := by
  change b.repr.symm (lpWeightedShift r hr (b.repr (b n))) = r n • b (n + 1)
  have h1 : lpWeightedShift r hr (b.repr (b n)) =
      r n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1 := by
    ext m
    rw [HilbertBasis.repr_self]
    cases m with
    | zero => simp [lpWeightedShift, lpWeightedShiftStep, lp.single_apply]
    | succ k =>
      change r k * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 k) =
        (r n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1) (k + 1)
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn]
  rw [h1, map_smul, HilbertBasis.repr_symm_single]

omit [CompleteSpace H] in
/-- Operator-norm bound `‖weightedShift b r hr‖ ≤ ⨆ n : ℕ, ‖r n‖`. -/
theorem norm_weightedShift_le (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) :
    ‖weightedShift b r hr‖ ≤ ⨆ n : ℕ, ‖r n‖ := by
  have hM : 0 ≤ ⨆ n : ℕ, ‖r n‖ := le_trans (norm_nonneg (r 0)) (le_ciSup hr 0)
  refine opNorm_le_bound _ hM fun x ↦ ?_
  change ‖b.repr.symm (lpWeightedShift r hr (b.repr x))‖ ≤ (⨆ n : ℕ, ‖r n‖) * ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  have hlp : ‖lpWeightedShift r hr‖ ≤ ⨆ n : ℕ, ‖r n‖ :=
    LinearMap.mkContinuous_norm_le _ hM _
  calc
    ‖lpWeightedShift r hr (b.repr x)‖ ≤ ‖lpWeightedShift r hr‖ * ‖b.repr x‖ :=
      (lpWeightedShift r hr).le_opNorm (b.repr x)
    _ ≤ (⨆ n : ℕ, ‖r n‖) * ‖x‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hlp (norm_nonneg x)

omit [CompleteSpace H] in
private lemma eq_of_inner_basis_eq (b : HilbertBasis ℕ ℂ H) {x y : H}
    (h : ∀ m : ℕ, ⟪b m, x⟫_ℂ = ⟪b m, y⟫_ℂ) : x = y := by
  refine b.repr.injective ?_
  ext m
  simpa [b.repr_apply_apply] using h m

/-- Adjoint of `weightedShift b r hr` annihilates `b 0`. -/
@[simp]
theorem adjoint_weightedShift_apply_basis_zero (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) :
    adjoint (weightedShift b r hr) (b 0) = 0 := by
  refine eq_of_inner_basis_eq b fun m ↦ ?_
  rw [adjoint_inner_right, weightedShift_apply_basis, inner_smul_left,
    (orthonormal_iff_ite.mp b.orthonormal) (m + 1) 0,
    ite_eq_right (Nat.succ_ne_zero m), mul_zero, inner_zero_right]

/-- Action of `ContinuousLinearMap.adjoint (weightedShift b r hr)` on `b (n + 1)`. -/
@[simp]
theorem adjoint_weightedShift_apply_basis_succ (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) (n : ℕ) :
    adjoint (weightedShift b r hr) (b (n + 1)) = star (r n) • b n := by
  refine eq_of_inner_basis_eq b fun m ↦ ?_
  rw [adjoint_inner_right, weightedShift_apply_basis, inner_smul_left,
    inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) (m + 1) (n + 1),
    (orthonormal_iff_ite.mp b.orthonormal) m n]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

private def weightedShiftCommutatorDiag (r : ℕ → ℂ) : ℕ → ℂ
  | 0 => ((‖r 0‖ ^ 2 : ℝ) : ℂ)
  | m + 1 => ((‖r (m + 1)‖ ^ 2 - ‖r m‖ ^ 2 : ℝ) : ℂ)

private lemma weightedShiftCommutator_eq_diagCLM (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) :
    ∃ hd : BddAbove (Set.range fun n : ℕ ↦ ‖weightedShiftCommutatorDiag r n‖),
      adjoint (weightedShift b r hr) ∘L weightedShift b r hr -
        weightedShift b r hr ∘L adjoint (weightedShift b r hr) =
        diagCLM b (weightedShiftCommutatorDiag r) hd := by
  have hM_ex : ∃ M, M ∈ upperBounds (Set.range fun n : ℕ ↦ ‖r n‖) := hr
  obtain ⟨M, hM⟩ := hM_ex
  have hd : BddAbove (Set.range fun n : ℕ ↦ ‖weightedShiftCommutatorDiag r n‖) := by
    refine ⟨2 * M ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
      simp only [weightedShiftCommutatorDiag, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
      have h0 : ‖r 0‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM ⟨0, rfl⟩) 2
      nlinarith [sq_nonneg M]
    | succ m =>
      simp only [weightedShiftCommutatorDiag, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖r (m + 1)‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM ⟨m + 1, rfl⟩) 2
      have h2 : ‖r m‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM ⟨m, rfl⟩) 2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (‖r (m + 1)‖), sq_nonneg (‖r m‖)]
  refine ⟨hd, ext fun x ↦ ?_⟩
  refine ((b.hasSum_repr x).mapL _).unique ?_
  have hx := (b.hasSum_repr x).mapL (diagCLM b (weightedShiftCommutatorDiag r) hd)
  refine hx.congr_fun fun n ↦ ?_
  rw [map_smul, map_smul, diagCLM_apply_basis]
  congr 1
  cases n with
  | zero =>
    simp only [weightedShiftCommutatorDiag, sub_apply, comp_apply,
      weightedShift_apply_basis, map_smul, adjoint_weightedShift_apply_basis_succ,
      adjoint_weightedShift_apply_basis_zero, map_zero, sub_zero, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  | succ m =>
    simp only [weightedShiftCommutatorDiag, sub_apply, comp_apply,
      weightedShift_apply_basis, map_smul, adjoint_weightedShift_apply_basis_succ, smul_smul,
      ← sub_smul]
    congr 1
    rw [Complex.star_def, Complex.mul_conj, mul_comm ((starRingEnd ℂ) (r m)) (r m),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub]

/-- Trace-class characterization for the self-commutator of a unilateral weighted shift:
`[S_r†, S_r]` is trace class iff `∑' n, |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2| < ∞`. -/
theorem weightedShiftCommutator_mem_traceClass_iff (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) :
    (adjoint (weightedShift b r hr) ∘L weightedShift b r hr -
      weightedShift b r hr ∘L adjoint (weightedShift b r hr)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ↔
      Summable (fun n : ℕ ↦ |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2|) := by
  obtain ⟨hd, hdiag⟩ := weightedShiftCommutator_eq_diagCLM b r hr
  rw [hdiag, diagCLM_mem_traceClass_iff, ← summable_nat_add_iff 1]
  refine summable_congr fun n ↦ ?_
  dsimp only [weightedShiftCommutatorDiag]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- Polynomial commutator ideal membership for unilateral weighted shifts with trace-class
self-commutator. -/
theorem polyWeightedShiftCommutator_mem_traceClass (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖))
    (hsum : Summable (fun n : ℕ ↦ |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2|))
    (f g : Polynomial ℂ) :
    adjoint (Polynomial.aeval (weightedShift b r hr) g) ∘L
        Polynomial.aeval (weightedShift b r hr) f -
      Polynomial.aeval (weightedShift b r hr) f ∘L
        adjoint (Polynomial.aeval (weightedShift b r hr) g) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [adjoint_aeval_clm]
  exact polyCommutator_mem_traceClass_of_mem_traceClass
    ((weightedShiftCommutator_mem_traceClass_iff b r hr).2 hsum) f (g.map (starRingEnd ℂ))

omit [CompleteSpace H] in
private lemma weightedShift_pow_apply_basis (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) (p n : ℕ) :
    (weightedShift b r hr ^ p) (b n) = (∏ s ∈ Finset.Ico n (n + p), r s) • b (n + p) := by
  induction p with
  | zero =>
    change ContinuousLinearMap.id ℂ H (b n) = _
    simp
  | succ p ih =>
    rw [pow_succ', mul_def, comp_apply, ih, map_smul, weightedShift_apply_basis, smul_smul]
    congr 1
    rw [← add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right n p)]

private lemma adjoint_weightedShift_pow_apply_basis_lt (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) {p n : ℕ} (hpn : n < p) :
    (adjoint (weightedShift b r hr) ^ p) (b n) = 0 := by
  induction p generalizing n with
  | zero => omega
  | succ p ih =>
    rw [pow_succ, mul_def, comp_apply]
    cases n with
    | zero =>
      rw [adjoint_weightedShift_apply_basis_zero, map_zero]
    | succ m =>
      rw [adjoint_weightedShift_apply_basis_succ, map_smul, ih (by omega), smul_zero]

private lemma adjoint_weightedShift_pow_apply_basis_le (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) {p n : ℕ} (hpn : p ≤ n) :
    (adjoint (weightedShift b r hr) ^ p) (b n) =
      (∏ s ∈ Finset.Ico (n - p) n, star (r s)) • b (n - p) := by
  induction p generalizing n with
  | zero =>
    change ContinuousLinearMap.id ℂ H (b n) = _
    simp
  | succ p ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ, mul_def, comp_apply,
      adjoint_weightedShift_apply_basis_succ, map_smul, ih (by omega), smul_smul]
    congr 1
    · have hico : Finset.Ico (m + 1 - (p + 1)) (m + 1) =
          insert m (Finset.Ico (m - p) m) := by
        ext s
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.prod_insert Finset.right_notMem_Ico]
    · congr 1; omega

/-- Commutator of anti-Wick monomials `[T^{j₁} (T†)^{k₁}, T^{j₂} (T†)^{k₂}]` is trace class
whenever `[T†, T]` is trace class. -/
theorem antiWick_monomial_commutator_mem_traceClass
    (T : H →L[ℂ] H)
    (hT : adjoint T ∘L T - T ∘L adjoint T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (j₁ k₁ j₂ k₂ : ℕ) :
    ((T ^ j₁) ∘L (adjoint T ^ k₁)) ∘L ((T ^ j₂) ∘L (adjoint T ^ k₂)) -
      ((T ^ j₂) ∘L (adjoint T ^ k₂)) ∘L ((T ^ j₁) ∘L (adjoint T ^ k₁)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  set S_adj := adjoint T
  have h1 : ((T ^ j₁) ∘L (S_adj ^ k₁)) ∘L ((T ^ j₂) ∘L (S_adj ^ k₂)) -
      (T ^ (j₁ + j₂)) ∘L (S_adj ^ (k₁ + k₂)) =
      (T ^ j₁) ∘L ((S_adj ^ k₁) ∘L (T ^ j₂) - (T ^ j₂) ∘L (S_adj ^ k₁)) ∘L (S_adj ^ k₂) := by
    ext x
    simp only [pow_add, mul_def, sub_apply, comp_apply, map_sub]
  have h2 : ((T ^ j₂) ∘L (S_adj ^ k₂)) ∘L ((T ^ j₁) ∘L (S_adj ^ k₁)) -
      (T ^ (j₁ + j₂)) ∘L (S_adj ^ (k₁ + k₂)) =
      (T ^ j₂) ∘L ((S_adj ^ k₂) ∘L (T ^ j₁) - (T ^ j₁) ∘L (S_adj ^ k₂)) ∘L (S_adj ^ k₁) := by
    ext x
    simp only [pow_add, add_comm j₁ j₂, add_comm k₁ k₂, mul_def, sub_apply, comp_apply, map_sub]
  have hm1 : ((T ^ j₁) ∘L (S_adj ^ k₁)) ∘L ((T ^ j₂) ∘L (S_adj ^ k₂)) -
      (T ^ (j₁ + j₂)) ∘L (S_adj ^ (k₁ + k₂)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [h1]
    exact comp_left_mem_traceClass
      (comp_right_mem_traceClass (commutator_mem_traceClass_of_mem_traceClass hT k₁ j₂)
        (S_adj ^ k₂))
      (T ^ j₁)
  have hm2 : ((T ^ j₂) ∘L (S_adj ^ k₂)) ∘L ((T ^ j₁) ∘L (S_adj ^ k₁)) -
      (T ^ (j₁ + j₂)) ∘L (S_adj ^ (k₁ + k₂)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [h2]
    exact comp_left_mem_traceClass
      (comp_right_mem_traceClass (commutator_mem_traceClass_of_mem_traceClass hT k₂ j₁)
        (S_adj ^ k₁))
      (T ^ j₂)
  have hsub : ((T ^ j₁) ∘L (S_adj ^ k₁)) ∘L ((T ^ j₂) ∘L (S_adj ^ k₂)) -
      ((T ^ j₂) ∘L (S_adj ^ k₂)) ∘L ((T ^ j₁) ∘L (S_adj ^ k₁)) =
      (((T ^ j₁) ∘L (S_adj ^ k₁)) ∘L ((T ^ j₂) ∘L (S_adj ^ k₂)) -
        (T ^ (j₁ + j₂)) ∘L (S_adj ^ (k₁ + k₂))) -
      (((T ^ j₂) ∘L (S_adj ^ k₂)) ∘L ((T ^ j₁) ∘L (S_adj ^ k₁)) -
        (T ^ (j₁ + j₂)) ∘L (S_adj ^ (k₁ + k₂))) := by
    abel
  rw [hsub]
  exact Submodule.sub_mem _ hm1 hm2

private lemma inner_antiWick_prod_eq_zero_of_ne (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖))
    {j₁ k₁ j₂ k₂ : ℕ} (hne : j₁ + j₂ ≠ k₁ + k₂) (n : ℕ) :
    ⟪b n, (((weightedShift b r hr ^ j₁) ∘L
        (adjoint (weightedShift b r hr) ^ k₁)) ∘L
      ((weightedShift b r hr ^ j₂) ∘L
        (adjoint (weightedShift b r hr) ^ k₂))) (b n)⟫_ℂ = 0 := by
  simp only [comp_apply]
  by_cases hn2 : n < k₂
  · rw [adjoint_weightedShift_pow_apply_basis_lt b r hr hn2, map_zero, map_zero, map_zero,
      inner_zero_right]
  · have hle2 : k₂ ≤ n := not_lt.mp hn2
    rw [adjoint_weightedShift_pow_apply_basis_le b r hr hle2, map_smul,
      weightedShift_pow_apply_basis]
    simp only [map_smul, inner_smul_right]
    by_cases hn1 : n - k₂ + j₂ < k₁
    · rw [adjoint_weightedShift_pow_apply_basis_lt b r hr hn1, map_zero, inner_zero_right,
        mul_zero, mul_zero]
    · have hle1 : k₁ ≤ n - k₂ + j₂ := not_lt.mp hn1
      rw [adjoint_weightedShift_pow_apply_basis_le b r hr hle1, map_smul,
        weightedShift_pow_apply_basis]
      simp only [inner_smul_right,
        (orthonormal_iff_ite.mp b.orthonormal) n (n - k₂ + j₂ - k₁ + j₁)]
      rw [ite_eq_right (by omega), mul_zero, mul_zero, mul_zero, mul_zero]

private lemma inner_antiWick_prod_self_of_ge (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) (k j d n : ℕ) :
    ⟪b n, (((weightedShift b r hr ^ j) ∘L
        (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
      ((weightedShift b r hr ^ (k + d)) ∘L
        (adjoint (weightedShift b r hr) ^ k))) (b n)⟫_ℂ =
      if max k j ≤ n then
        (∏ s ∈ Finset.Ico (n - j) n, ((‖r s‖ ^ 2 : ℝ) : ℂ)) *
          (∏ s ∈ Finset.Ico (n - k) n, ((‖r s‖ ^ 2 : ℝ) : ℂ)) *
          (∏ s ∈ Finset.Ico n (n + d), ((‖r s‖ ^ 2 : ℝ) : ℂ))
      else 0 := by
  set u : ℕ → ℂ := fun s ↦ ((‖r s‖ ^ 2 : ℝ) : ℂ)
  have hu_mul : ∀ s : ℕ, star (r s) * r s = u s := fun s ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [comp_apply]
  by_cases hnk : n < k
  · have hnot : ¬ max k j ≤ n := by omega
    rw [ite_eq_right hnot, adjoint_weightedShift_pow_apply_basis_lt b r hr hnk,
      map_zero, map_zero, map_zero, inner_zero_right]
  · have hlek : k ≤ n := not_lt.mp hnk
    rw [adjoint_weightedShift_pow_apply_basis_le b r hr hlek, map_smul,
      weightedShift_pow_apply_basis]
    simp only [map_smul, inner_smul_right]
    by_cases hnj : n < j
    · have hlt2 : n - k + (k + d) < j + d := by omega
      have hnot : ¬ max k j ≤ n := by omega
      rw [ite_eq_right hnot, adjoint_weightedShift_pow_apply_basis_lt b r hr hlt2,
        map_zero, inner_zero_right, mul_zero, mul_zero]
    · have hlej : j ≤ n := not_lt.mp hnj
      have hmax : max k j ≤ n := max_le hlek hlej
      have hle2 : j + d ≤ n - k + (k + d) := by omega
      rw [ite_eq_left hmax, adjoint_weightedShift_pow_apply_basis_le b r hr hle2,
        map_smul, weightedShift_pow_apply_basis]
      simp only [inner_smul_right]
      have hid1 : n - k + (k + d) = n + d := by omega
      have hid2 : n + d - (j + d) = n - j := by omega
      have hid3 : n - j + j = n := by omega
      rw [hid1, hid2, hid3,
        (orthonormal_iff_ite.mp b.orthonormal) n n, ite_eq_left rfl, mul_one]
      have hp1 : ∏ s ∈ Finset.Ico (n - k) (n + d), r s =
          (∏ s ∈ Finset.Ico (n - k) n, r s) * (∏ s ∈ Finset.Ico n (n + d), r s) :=
        (Finset.prod_Ico_consecutive r (Nat.sub_le n k) (Nat.le_add_right n d)).symm
      have hp2 : ∏ s ∈ Finset.Ico (n - j) (n + d), star (r s) =
          (∏ s ∈ Finset.Ico (n - j) n, star (r s)) *
            (∏ s ∈ Finset.Ico n (n + d), star (r s)) :=
        (Finset.prod_Ico_consecutive (fun s ↦ star (r s))
          (Nat.sub_le n j) (Nat.le_add_right n d)).symm
      rw [hp1, hp2]
      have hprod_k : (∏ s ∈ Finset.Ico (n - k) n, star (r s)) *
          (∏ s ∈ Finset.Ico (n - k) n, r s) = ∏ s ∈ Finset.Ico (n - k) n, u s := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ hu_mul s
      have hprod_j : (∏ s ∈ Finset.Ico (n - j) n, star (r s)) *
          (∏ s ∈ Finset.Ico (n - j) n, r s) = ∏ s ∈ Finset.Ico (n - j) n, u s := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ hu_mul s
      have hprod_d : (∏ s ∈ Finset.Ico n (n + d), star (r s)) *
          (∏ s ∈ Finset.Ico n (n + d), r s) = ∏ s ∈ Finset.Ico n (n + d), u s := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ hu_mul s
      calc
        (∏ s ∈ Finset.Ico (n - k) n, star (r s)) *
            (((∏ s ∈ Finset.Ico (n - k) n, r s) * (∏ s ∈ Finset.Ico n (n + d), r s)) *
              (((∏ s ∈ Finset.Ico (n - j) n, star (r s)) *
                (∏ s ∈ Finset.Ico n (n + d), star (r s))) *
                (∏ s ∈ Finset.Ico (n - j) n, r s)))
          = ((∏ s ∈ Finset.Ico (n - j) n, star (r s)) *
              (∏ s ∈ Finset.Ico (n - j) n, r s)) *
            ((∏ s ∈ Finset.Ico (n - k) n, star (r s)) *
              (∏ s ∈ Finset.Ico (n - k) n, r s)) *
            ((∏ s ∈ Finset.Ico n (n + d), star (r s)) *
              (∏ s ∈ Finset.Ico n (n + d), r s)) := by ring
        _ = (∏ s ∈ Finset.Ico (n - j) n, u s) * (∏ s ∈ Finset.Ico (n - k) n, u s) *
              (∏ s ∈ Finset.Ico n (n + d), u s) := by
            rw [hprod_j, hprod_k, hprod_d]

private lemma inner_antiWick_prod_symm_of_ge (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖)) (k j d n : ℕ) :
    ⟪b n, (((weightedShift b r hr ^ (k + d)) ∘L
        (adjoint (weightedShift b r hr) ^ k)) ∘L
      ((weightedShift b r hr ^ j) ∘L
        (adjoint (weightedShift b r hr) ^ (j + d)))) (b n)⟫_ℂ =
      if max k j + d ≤ n then
        (∏ s ∈ Finset.Ico (n - d - j) (n - d), ((‖r s‖ ^ 2 : ℝ) : ℂ)) *
          (∏ s ∈ Finset.Ico (n - d - k) (n - d), ((‖r s‖ ^ 2 : ℝ) : ℂ)) *
          (∏ s ∈ Finset.Ico (n - d) n, ((‖r s‖ ^ 2 : ℝ) : ℂ))
      else 0 := by
  set u : ℕ → ℂ := fun s ↦ ((‖r s‖ ^ 2 : ℝ) : ℂ)
  have hu_mul : ∀ s : ℕ, star (r s) * r s = u s := fun s ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [comp_apply]
  by_cases hnj : n < j + d
  · have hnot : ¬ max k j + d ≤ n := by omega
    rw [ite_eq_right hnot, adjoint_weightedShift_pow_apply_basis_lt b r hr hnj,
      map_zero, map_zero, map_zero, inner_zero_right]
  · have hlej : j + d ≤ n := not_lt.mp hnj
    rw [adjoint_weightedShift_pow_apply_basis_le b r hr hlej, map_smul,
      weightedShift_pow_apply_basis]
    simp only [map_smul, inner_smul_right]
    by_cases hnk : n - (j + d) + j < k
    · have hnot : ¬ max k j + d ≤ n := by omega
      rw [ite_eq_right hnot, adjoint_weightedShift_pow_apply_basis_lt b r hr hnk,
        map_zero, inner_zero_right, mul_zero, mul_zero]
    · have hlek : k ≤ n - (j + d) + j := not_lt.mp hnk
      have hmax : max k j + d ≤ n := by omega
      rw [ite_eq_left hmax, adjoint_weightedShift_pow_apply_basis_le b r hr hlek,
        map_smul, weightedShift_pow_apply_basis]
      simp only [inner_smul_right]
      have hid1 : n - (j + d) = n - d - j := by omega
      have hid2 : n - d - j + j = n - d := by omega
      have hid3 : n - d - k + (k + d) = n := by omega
      rw [hid1, hid2, hid3,
        (orthonormal_iff_ite.mp b.orthonormal) n n, ite_eq_left rfl, mul_one]
      have hp1 : ∏ s ∈ Finset.Ico (n - d - j) n, star (r s) =
          (∏ s ∈ Finset.Ico (n - d - j) (n - d), star (r s)) *
            (∏ s ∈ Finset.Ico (n - d) n, star (r s)) :=
        (Finset.prod_Ico_consecutive (fun s ↦ star (r s))
          (Nat.sub_le (n - d) j) (Nat.sub_le n d)).symm
      have hp2 : ∏ s ∈ Finset.Ico (n - d - k) n, r s =
          (∏ s ∈ Finset.Ico (n - d - k) (n - d), r s) *
            (∏ s ∈ Finset.Ico (n - d) n, r s) :=
        (Finset.prod_Ico_consecutive r (Nat.sub_le (n - d) k) (Nat.sub_le n d)).symm
      rw [hp1, hp2]
      have hprod_j : (∏ s ∈ Finset.Ico (n - d - j) (n - d), star (r s)) *
          (∏ s ∈ Finset.Ico (n - d - j) (n - d), r s) =
          ∏ s ∈ Finset.Ico (n - d - j) (n - d), u s := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ hu_mul s
      have hprod_k : (∏ s ∈ Finset.Ico (n - d - k) (n - d), star (r s)) *
          (∏ s ∈ Finset.Ico (n - d - k) (n - d), r s) =
          ∏ s ∈ Finset.Ico (n - d - k) (n - d), u s := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ hu_mul s
      have hprod_d : (∏ s ∈ Finset.Ico (n - d) n, star (r s)) *
          (∏ s ∈ Finset.Ico (n - d) n, r s) = ∏ s ∈ Finset.Ico (n - d) n, u s := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ ↦ hu_mul s
      calc
        ((∏ s ∈ Finset.Ico (n - d - j) (n - d), star (r s)) *
            (∏ s ∈ Finset.Ico (n - d) n, star (r s))) *
            ((∏ s ∈ Finset.Ico (n - d - j) (n - d), r s) *
              ((∏ s ∈ Finset.Ico (n - d - k) (n - d), star (r s)) *
                ((∏ s ∈ Finset.Ico (n - d - k) (n - d), r s) *
                  (∏ s ∈ Finset.Ico (n - d) n, r s))))
          = ((∏ s ∈ Finset.Ico (n - d - j) (n - d), star (r s)) *
              (∏ s ∈ Finset.Ico (n - d - j) (n - d), r s)) *
            ((∏ s ∈ Finset.Ico (n - d - k) (n - d), star (r s)) *
              (∏ s ∈ Finset.Ico (n - d - k) (n - d), r s)) *
            ((∏ s ∈ Finset.Ico (n - d) n, star (r s)) *
              (∏ s ∈ Finset.Ico (n - d) n, r s)) := by ring
        _ = (∏ s ∈ Finset.Ico (n - d - j) (n - d), u s) *
              (∏ s ∈ Finset.Ico (n - d - k) (n - d), u s) *
              (∏ s ∈ Finset.Ico (n - d) n, u s) := by
            rw [hprod_j, hprod_k, hprod_d]

private lemma tendsto_prod_range_one {α : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] (f : ℕ → ℕ → α) (hf : ∀ i : ℕ, Tendsto (f i) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range k, f i m) atTop (𝓝 1) := by
  induction k with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    simp only [Finset.prod_range_succ]
    simpa using ih.mul (hf k)

private lemma tendsto_prod_Ico_sub_one (u : ℕ → ℂ) (hu : Tendsto u atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ ∏ s ∈ Finset.Ico (m - k) m, u s) atTop (𝓝 1) := by
  have hcongr : (fun m : ℕ ↦ ∏ s ∈ Finset.Ico (m - k) m, u s) =ᶠ[atTop]
      fun m : ℕ ↦ ∏ i ∈ Finset.range k, u (m - k + i) := by
    filter_upwards [eventually_ge_atTop k] with m hm
    rw [Finset.prod_Ico_eq_prod_range, Nat.sub_sub_self hm]
  rw [tendsto_congr' hcongr]
  exact tendsto_prod_range_one (fun i m ↦ u (m - k + i))
    (fun i ↦ hu.comp ((tendsto_add_atTop_nat i).comp (tendsto_sub_atTop_nat k))) k

private lemma tendsto_prod_Ico_add_one (u : ℕ → ℂ) (hu : Tendsto u atTop (𝓝 1)) (d : ℕ) :
    Tendsto (fun m : ℕ ↦ ∏ s ∈ Finset.Ico m (m + d), u s) atTop (𝓝 1) := by
  have hcongr : (fun m : ℕ ↦ ∏ s ∈ Finset.Ico m (m + d), u s) =
      fun m : ℕ ↦ ∏ i ∈ Finset.range d, u (m + i) := by
    ext m
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  rw [hcongr]
  exact tendsto_prod_range_one (fun i m ↦ u (m + i))
    (fun i ↦ hu.comp (tendsto_add_atTop_nat i)) d

private lemma tendsto_sum_range_shift_one (P : ℕ → ℂ) (hP : Tendsto P atTop (𝓝 1)) (d : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range d, P (N + 1 - d + i)) atTop (𝓝 (d : ℂ)) := by
  induction d with
  | zero => simp
  | succ d' ih =>
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have h1 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range d', P (N + 1 - (d' + 1) + i))
        atTop (𝓝 (d' : ℂ)) := by
      refine (ih.comp (tendsto_sub_atTop_nat 1)).congr' ?_
      filter_upwards [eventually_ge_atTop (d' + 1)] with N hN
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; omega
    have h2 : Tendsto (fun N : ℕ ↦ P (N + 1 - (d' + 1) + d')) atTop (𝓝 1) :=
      hP.comp ((tendsto_add_atTop_nat d').comp
        ((tendsto_sub_atTop_nat (d' + 1)).comp (tendsto_add_atTop_nat 1)))
    exact h1.add h2

private lemma operatorTrace_antiWick_commutator_aux (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖))
    (htend : Tendsto (fun n : ℕ ↦ ‖r n‖) atTop (𝓝 1))
    (hsum : Summable (fun n : ℕ ↦ |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2|))
    (k j d : ℕ) :
    (((weightedShift b r hr ^ (k + d)) ∘L
        (adjoint (weightedShift b r hr) ^ k)) ∘L
      ((weightedShift b r hr ^ j) ∘L
        (adjoint (weightedShift b r hr) ^ (j + d))) -
      ((weightedShift b r hr ^ j) ∘L
        (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
      ((weightedShift b r hr ^ (k + d)) ∘L
        (adjoint (weightedShift b r hr) ^ k))).operatorTrace =
      -(d : ℂ) := by
  have htc :
      (((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k)) ∘L
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) -
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
        ((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k))) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    antiWick_monomial_commutator_mem_traceClass (weightedShift b r hr)
      ((weightedShiftCommutator_mem_traceClass_iff b r hr).2 hsum) (k + d) k j (j + d)
  have hhasSum : HasSum (fun n : ℕ ↦
      ⟪b n, (((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k)) ∘L
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) -
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
        ((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k))) (b n)⟫_ℂ)
      (((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k)) ∘L
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) -
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
        ((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k))).operatorTrace := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
    exact (hasSummableDiagonalTrace_of_mem_traceClass htc b).hasSum
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        ⟪b n, (((weightedShift b r hr ^ (k + d)) ∘L
            (adjoint (weightedShift b r hr) ^ k)) ∘L
          ((weightedShift b r hr ^ j) ∘L
            (adjoint (weightedShift b r hr) ^ (j + d))) -
          ((weightedShift b r hr ^ j) ∘L
            (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
          ((weightedShift b r hr ^ (k + d)) ∘L
            (adjoint (weightedShift b r hr) ^ k))) (b n)⟫_ℂ)
      atTop
      (𝓝 (((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k)) ∘L
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) -
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
        ((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k))).operatorTrace) :=
    hhasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  set u : ℕ → ℂ := fun s ↦ ((‖r s‖ ^ 2 : ℝ) : ℂ)
  set P : ℕ → ℂ := fun m ↦
    (∏ s ∈ Finset.Ico (m - j) m, u s) * (∏ s ∈ Finset.Ico (m - k) m, u s) *
      (∏ s ∈ Finset.Ico m (m + d), u s)
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℕ ↦ ((‖r s‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (((1 ^ 2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto (1 ^ 2)).comp (htend.pow 2)
    simpa [u] using h1
  have hP_tend : Tendsto P atTop (𝓝 1) := by
    simpa [P] using
      ((tendsto_prod_Ico_sub_one u hu_tend j).mul (tendsto_prod_Ico_sub_one u hu_tend k)).mul
        (tendsto_prod_Ico_add_one u hu_tend d)
  set M₀ : ℕ := max k j
  have hsum_ev : (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
      ⟪b n, (((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k)) ∘L
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) -
        ((weightedShift b r hr ^ j) ∘L
          (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
        ((weightedShift b r hr ^ (k + d)) ∘L
          (adjoint (weightedShift b r hr) ^ k))) (b n)⟫_ℂ) =ᶠ[atTop]
      fun N : ℕ ↦ - ∑ i ∈ Finset.range d, P (N + 1 - d + i) := by
    filter_upwards [eventually_ge_atTop (M₀ + d)] with N hN
    have hterm : ∀ n : ℕ,
        ⟪b n, (((weightedShift b r hr ^ (k + d)) ∘L
            (adjoint (weightedShift b r hr) ^ k)) ∘L
          ((weightedShift b r hr ^ j) ∘L
            (adjoint (weightedShift b r hr) ^ (j + d))) -
          ((weightedShift b r hr ^ j) ∘L
            (adjoint (weightedShift b r hr) ^ (j + d))) ∘L
          ((weightedShift b r hr ^ (k + d)) ∘L
            (adjoint (weightedShift b r hr) ^ k))) (b n)⟫_ℂ =
        (if M₀ + d ≤ n then P (n - d) else 0) - (if M₀ ≤ n then P n else 0) := fun n ↦ by
      rw [sub_apply, inner_sub_right, inner_antiWick_prod_symm_of_ge b r hr k j d n,
        inner_antiWick_prod_self_of_ge b r hr k j d n]
      simp only [M₀, P, u]
      split_ifs with h1 h2
      · rw [Nat.sub_add_cancel (by omega : d ≤ n)]
      · exact absurd (le_trans (Nat.le_add_right M₀ d) h1) h2
      · rfl
      · rfl
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hs1 : (∑ n ∈ Finset.range (N + 1), if M₀ + d ≤ n then P (n - d) else 0) =
        ∑ m ∈ Finset.Ico M₀ (N + 1 - d), P m := by
      have hico1 : (∑ n ∈ Finset.range (N + 1), if M₀ + d ≤ n then P (n - d) else 0) =
          ∑ n ∈ Finset.Ico (M₀ + d) (N + 1), P (n - d) := by
        rw [← Finset.sum_filter]
        congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hico1]
      let g : ℕ → ℂ := fun x ↦ if d ≤ x then P (x - d) else 0
      have hg1 : (∑ n ∈ Finset.Ico (M₀ + d) (N + 1), P (n - d)) =
          ∑ n ∈ Finset.Ico (M₀ + d) (N + 1), g n :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hdn : d ≤ n := by rw [Finset.mem_Ico] at hn; omega
          simp [g, hdn]
      have hg2 : (∑ m ∈ Finset.Ico M₀ (N + 1 - d), P m) =
          ∑ m ∈ Finset.Ico M₀ (N + 1 - d), g (m + d) :=
        Finset.sum_congr rfl fun m _ ↦ by simp [g]
      rw [hg1, hg2, Finset.sum_Ico_add' g M₀ (N + 1 - d) d, Nat.sub_add_cancel (by omega)]
    have hs2 : (∑ n ∈ Finset.range (N + 1), if M₀ ≤ n then P n else 0) =
        ∑ m ∈ Finset.Ico M₀ (N + 1), P m := by
      rw [← Finset.sum_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hsplit : (∑ m ∈ Finset.Ico M₀ (N + 1), P m) =
        (∑ m ∈ Finset.Ico M₀ (N + 1 - d), P m) +
          (∑ m ∈ Finset.Ico (N + 1 - d) (N + 1), P m) :=
      (Finset.sum_Ico_consecutive P (by omega : M₀ ≤ N + 1 - d)
        (Nat.sub_le (N + 1) d)).symm
    have htail : (∑ m ∈ Finset.Ico (N + 1 - d) (N + 1), P m) =
        ∑ i ∈ Finset.range d, P (N + 1 - d + i) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [Nat.sub_sub_self (by omega : d ≤ N + 1)]
    rw [hs1, hs2, hsplit, htail]
    ring
  have htend_rhs : Tendsto (fun N : ℕ ↦ - ∑ i ∈ Finset.range d, P (N + 1 - d + i))
      atTop (𝓝 (-(d : ℂ))) :=
    (tendsto_sum_range_shift_one P hP_tend d).neg
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr' hsum_ev.symm)

/-- **Anti-Wick monomial commutator trace formula for weighted shifts.**
If `S_r = weightedShift b r hr` satisfies `‖r n‖ → 1` and
`∑' n, |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2| < ∞`, then for all `j₁, k₁, j₂, k₂ : ℕ`,
`([S_r^{j₁} (S_r†)^{k₁}, S_r^{j₂} (S_r†)^{k₂}]).operatorTrace =
  if j₁ + j₂ = k₁ + k₂ then (k₁ : ℂ) - (j₁ : ℂ) else 0`. -/
theorem operatorTrace_antiWick_commutator (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖))
    (htend : Tendsto (fun n : ℕ ↦ ‖r n‖) atTop (𝓝 1))
    (hsum : Summable (fun n : ℕ ↦ |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2|))
    (j₁ k₁ j₂ k₂ : ℕ) :
    (((weightedShift b r hr ^ j₁) ∘L
        (adjoint (weightedShift b r hr) ^ k₁)) ∘L
      ((weightedShift b r hr ^ j₂) ∘L
        (adjoint (weightedShift b r hr) ^ k₂)) -
      ((weightedShift b r hr ^ j₂) ∘L
        (adjoint (weightedShift b r hr) ^ k₂)) ∘L
      ((weightedShift b r hr ^ j₁) ∘L
        (adjoint (weightedShift b r hr) ^ k₁))).operatorTrace =
      if j₁ + j₂ = k₁ + k₂ then (k₁ : ℂ) - (j₁ : ℂ) else 0 := by
  split_ifs with heq
  · by_cases hkj : k₁ ≤ j₁
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      have hk2 : k₂ = j₂ + d := by omega
      subst hk2
      rw [operatorTrace_antiWick_commutator_aux b r hr htend hsum k₁ j₂ d]
      push_cast; ring
    · have hjk : j₁ ≤ k₁ := le_of_not_ge hkj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      have hj2 : j₂ = k₂ + d := by omega
      subst hj2
      set S := weightedShift b r hr
      set S_adj := adjoint S
      have hneg :
          ((S ^ j₁) ∘L (S_adj ^ (j₁ + d))) ∘L ((S ^ (k₂ + d)) ∘L (S_adj ^ k₂)) -
            ((S ^ (k₂ + d)) ∘L (S_adj ^ k₂)) ∘L ((S ^ j₁) ∘L (S_adj ^ (j₁ + d))) =
          -(((S ^ (k₂ + d)) ∘L (S_adj ^ k₂)) ∘L ((S ^ j₁) ∘L (S_adj ^ (j₁ + d))) -
            ((S ^ j₁) ∘L (S_adj ^ (j₁ + d))) ∘L ((S ^ (k₂ + d)) ∘L (S_adj ^ k₂))) := by
        abel
      rw [hneg, operatorTrace_neg,
        operatorTrace_antiWick_commutator_aux b r hr htend hsum k₂ j₁ d]
      push_cast; ring
  · have htc :
        (((weightedShift b r hr ^ j₁) ∘L
            (adjoint (weightedShift b r hr) ^ k₁)) ∘L
          ((weightedShift b r hr ^ j₂) ∘L
            (adjoint (weightedShift b r hr) ^ k₂)) -
          ((weightedShift b r hr ^ j₂) ∘L
            (adjoint (weightedShift b r hr) ^ k₂)) ∘L
          ((weightedShift b r hr ^ j₁) ∘L
            (adjoint (weightedShift b r hr) ^ k₁))) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      antiWick_monomial_commutator_mem_traceClass (weightedShift b r hr)
        ((weightedShiftCommutator_mem_traceClass_iff b r hr).2 hsum) j₁ k₁ j₂ k₂
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
    have heq' : j₂ + j₁ ≠ k₂ + k₁ := fun h ↦ heq (by omega)
    simp only [sub_apply, inner_sub_right, inner_antiWick_prod_eq_zero_of_ne b r hr heq,
      inner_antiWick_prod_eq_zero_of_ne b r hr heq', sub_self, tsum_zero]

private lemma deriv_eval_poly_eq_sum (f : Polynomial ℂ) (z : ℂ) :
    deriv f.eval z =
      ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * ((k : ℂ) * z ^ (k - 1)) := by
  have hfun : f.eval =
      fun w : ℂ ↦ ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * w ^ k := by
    ext w
    exact f.eval_eq_sum_range w
  rw [hfun]
  have hsum := HasDerivAt.sum (u := Finset.range (f.natDegree + 1))
    fun k _ ↦ (hasDerivAt_pow k z).const_mul (f.coeff k)
  have heq : (∑ k ∈ Finset.range (f.natDegree + 1), fun w : ℂ ↦ f.coeff k * w ^ k) =
      fun w : ℂ ↦ ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * w ^ k :=
    funext fun w ↦ Finset.sum_apply w _ _
  rw [heq] at hsum
  exact hsum.deriv

private lemma integrable_pow_mul_star_pow_diskAreaMeasure (a b : ℕ) :
    Integrable (fun z : ℂ ↦ z ^ a * star (z ^ b)) Complex.diskAreaMeasure := by
  rw [Complex.integrable_diskAreaMeasure_iff]
  have hcont : Continuous (fun z : ℂ ↦ z ^ a * star (z ^ b)) := by fun_prop
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

private lemma integral_pow_mul_star_pow_diskAreaMeasure (a b : ℕ) :
    ∫ z : ℂ, z ^ a * star (z ^ b) ∂Complex.diskAreaMeasure =
      if a = b then ((a + 1 : ℂ))⁻¹ else 0 := by
  rw [← Measure.restrict_eq_self_of_ae_mem Complex.ae_mem_ball_diskAreaMeasure]
  have hcomm : ∫ z in Metric.ball (0 : ℂ) 1, z ^ a * star (z ^ b) ∂Complex.diskAreaMeasure =
      ∫ z in Metric.ball (0 : ℂ) 1, star (z ^ b) * z ^ a ∂Complex.diskAreaMeasure :=
    MeasureTheory.setIntegral_congr_fun measurableSet_ball fun z _ ↦ mul_comm _ _
  rw [hcomm, Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl b a]
  split_ifs with hab hab' hab'
  · subst hab; simp
  · exact absurd hab.symm hab'
  · exact absurd hab'.symm hab
  · rfl

private lemma integral_deriv_monomial_diskAreaMeasure (k m : ℕ) :
    ∫ z : ℂ, ((k : ℂ) * z ^ (k - 1)) * star ((m : ℂ) * z ^ (m - 1))
        ∂Complex.diskAreaMeasure =
      if k = m then (k : ℂ) else 0 := by
  cases k with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, MeasureTheory.integral_zero]
    by_cases hm : 0 = m
    · subst hm; simp
    · simp [hm]
  | succ k' =>
    cases m with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, star_zero, mul_zero,
        MeasureTheory.integral_zero]
      simp
    | succ m' =>
      have hpt : (fun z : ℂ ↦
          (((k' + 1 : ℕ) : ℂ) * z ^ (k' + 1 - 1)) *
            star (((m' + 1 : ℕ) : ℂ) * z ^ (m' + 1 - 1))) =
          fun z : ℂ ↦ (((k' + 1 : ℂ) * (m' + 1 : ℂ)) • (z ^ k' * star (z ^ m'))) := by
        ext z
        simp only [Nat.add_sub_cancel, star_mul', Complex.star_def, Complex.conj_natCast,
          smul_eq_mul]
        push_cast
        ring
      rw [hpt, MeasureTheory.integral_smul, integral_pow_mul_star_pow_diskAreaMeasure, smul_eq_mul]
      by_cases hkm : k' = m'
      · subst hkm
        simp only [↓reduceIte]
        have hne : (k' : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k'
        push_cast
        field_simp [hne]
      · simp [hkm]

/-- **Generalized Berger--Shaw commutator trace formula for unilateral weighted shifts.**
If `S_r = weightedShift b r hr` satisfies `‖r n‖ → 1` and
`∑' n, |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2| < ∞`, then for all `f, g : Polynomial ℂ`,
`([g(S_r)†, f(S_r)]).operatorTrace = ∫ z, deriv f.eval z * star (deriv g.eval z) ∂diskAreaMeasure`.
-/
theorem operatorTrace_polyWeightedShiftCommutator (b : HilbertBasis ℕ ℂ H) (r : ℕ → ℂ)
    (hr : BddAbove (Set.range fun n : ℕ ↦ ‖r n‖))
    (htend : Tendsto (fun n : ℕ ↦ ‖r n‖) atTop (𝓝 1))
    (hsum : Summable (fun n : ℕ ↦ |‖r (n + 1)‖ ^ 2 - ‖r n‖ ^ 2|))
    (f g : Polynomial ℂ) :
    (adjoint (Polynomial.aeval (weightedShift b r hr) g) ∘L
        Polynomial.aeval (weightedShift b r hr) f -
      Polynomial.aeval (weightedShift b r hr) f ∘L
        adjoint (Polynomial.aeval (weightedShift b r hr) g)).operatorTrace =
      ∫ z, deriv f.eval z * star (deriv g.eval z) ∂Complex.diskAreaMeasure := by
  set S := weightedShift b r hr
  set S_adj := adjoint S
  have hS_comm := (weightedShiftCommutator_mem_traceClass_iff b r hr).2 hsum
  rw [adjoint_aeval_clm, aeval_clm_eq_sum_range S_adj (g.map (starRingEnd ℂ)),
    aeval_clm_eq_sum_range S f]
  have hcomm_expand : (∑ m ∈ Finset.range ((g.map (starRingEnd ℂ)).natDegree + 1),
      (g.map (starRingEnd ℂ)).coeff m • S_adj ^ m) ∘L
      (∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • S ^ k) -
      (∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • S ^ k) ∘L
      (∑ m ∈ Finset.range ((g.map (starRingEnd ℂ)).natDegree + 1),
        (g.map (starRingEnd ℂ)).coeff m • S_adj ^ m) =
      ∑ k ∈ Finset.range (f.natDegree + 1),
        ∑ m ∈ Finset.range ((g.map (starRingEnd ℂ)).natDegree + 1),
          (f.coeff k * star (g.coeff m)) • ((S_adj ^ m) ∘L (S ^ k) - (S ^ k) ∘L (S_adj ^ m)) := by
    ext x
    simp only [sub_apply, comp_apply, sum_apply, smul_apply, map_sum,
      map_smul, Finset.smul_sum, smul_sub, smul_smul, Polynomial.coeff_map, Complex.star_def,
      mul_comm ((starRingEnd ℂ) (g.coeff _)) (f.coeff _)]
    rw [Finset.sum_comm (s := Finset.range ((g.map (starRingEnd ℂ)).natDegree + 1))]
    simp only [← Finset.sum_sub_distrib]
  have hterm_tc : ∀ k m : ℕ,
      (f.coeff k * star (g.coeff m)) • ((S_adj ^ m) ∘L (S ^ k) - (S ^ k) ∘L (S_adj ^ m)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    fun k m ↦ Submodule.smul_mem _ _ (commutator_mem_traceClass_of_mem_traceClass hS_comm m k)
  rw [hcomm_expand, operatorTrace_finset_sum_of_mem_traceClass _ _
    fun k _ ↦ Submodule.sum_mem _ fun m _ ↦ hterm_tc k m]
  have h_lhs : (∑ k ∈ Finset.range (f.natDegree + 1),
      (∑ m ∈ Finset.range ((g.map (starRingEnd ℂ)).natDegree + 1),
        (f.coeff k * star (g.coeff m)) •
          ((S_adj ^ m) ∘L (S ^ k) - (S ^ k) ∘L (S_adj ^ m))).operatorTrace) =
      ∑ k ∈ Finset.range (f.natDegree + 1),
        ∑ m ∈ Finset.range (g.natDegree + 1),
          f.coeff k * star (g.coeff m) * (if k = m then (k : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [operatorTrace_finset_sum_of_mem_traceClass _ _ fun m _ ↦ hterm_tc k m,
      Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [operatorTrace_smul]
    congr 1
    have hneg : (S_adj ^ m) ∘L (S ^ k) - (S ^ k) ∘L (S_adj ^ m) =
        -(((S ^ k) ∘L (S_adj ^ 0)) ∘L ((S ^ 0) ∘L (S_adj ^ m)) -
          ((S ^ 0) ∘L (S_adj ^ m)) ∘L ((S ^ k) ∘L (S_adj ^ 0))) := by
      ext x
      simp only [pow_zero, neg_apply, sub_apply, comp_apply, one_apply_eq_self]
      abel
    rw [hneg, operatorTrace_neg,
      operatorTrace_antiWick_commutator b r hr htend hsum k 0 0 m]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (by omega) h2
    · exact absurd (by omega) h1
    · simp
  rw [h_lhs]
  have hint_term : ∀ k m : ℕ, Integrable
      (fun z : ℂ ↦ (f.coeff k * star (g.coeff m)) •
        (((k : ℂ) * z ^ (k - 1)) * star ((m : ℂ) * z ^ (m - 1))))
      Complex.diskAreaMeasure := fun k m ↦ by
    cases k with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, smul_zero]
      exact integrable_zero ℂ ℂ Complex.diskAreaMeasure
    | succ k' =>
      cases m with
      | zero =>
        simp only [CharP.cast_eq_zero, zero_mul, star_zero, mul_zero, smul_zero]
        exact integrable_zero ℂ ℂ Complex.diskAreaMeasure
      | succ m' =>
        have hpt : (fun z : ℂ ↦ (f.coeff (k' + 1) * star (g.coeff (m' + 1))) •
            ((((k' + 1 : ℕ) : ℂ) * z ^ (k' + 1 - 1)) *
              star (((m' + 1 : ℕ) : ℂ) * z ^ (m' + 1 - 1)))) =
            fun z : ℂ ↦ (f.coeff (k' + 1) * star (g.coeff (m' + 1)) *
              ((k' + 1 : ℂ) * (m' + 1 : ℂ))) • (z ^ k' * star (z ^ m')) := by
          ext z
          simp only [Nat.add_sub_cancel, star_mul', Complex.star_def, Complex.conj_natCast,
            smul_eq_mul]
          push_cast
          ring
        rw [hpt]
        exact (integrable_pow_mul_star_pow_diskAreaMeasure k' m').smul
          (f.coeff (k' + 1) * star (g.coeff (m' + 1)) * ((k' + 1 : ℂ) * (m' + 1 : ℂ)))
  have hrhs_expand : (fun z : ℂ ↦ deriv f.eval z * star (deriv g.eval z)) =
      fun z : ℂ ↦ ∑ k ∈ Finset.range (f.natDegree + 1),
        ∑ m ∈ Finset.range (g.natDegree + 1),
          (f.coeff k * star (g.coeff m)) •
            (((k : ℂ) * z ^ (k - 1)) * star ((m : ℂ) * z ^ (m - 1))) := by
    ext z
    rw [deriv_eval_poly_eq_sum f z, deriv_eval_poly_eq_sum g z, star_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [star_mul', smul_eq_mul]
    ring
  have hint_sum : ∀ (s : Finset ℕ) (h : ℕ → ℂ → ℂ),
      (∀ i ∈ s, Integrable (h i) Complex.diskAreaMeasure) →
      Integrable (fun z ↦ ∑ i ∈ s, h i z) Complex.diskAreaMeasure := by
    intro s h hh
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert a s ha ih =>
      have hcongr : (fun z ↦ ∑ i ∈ insert a s, h i z) = fun z ↦ h a z + ∑ i ∈ s, h i z := by
        ext z; exact Finset.sum_insert ha
      rw [hcongr]
      exact (hh a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))
  have hint_finset : ∀ (s : Finset ℕ) (h : ℕ → ℂ → ℂ),
      (∀ i ∈ s, Integrable (h i) Complex.diskAreaMeasure) →
      ∫ z, ∑ i ∈ s, h i z ∂Complex.diskAreaMeasure =
        ∑ i ∈ s, ∫ z, h i z ∂Complex.diskAreaMeasure := by
    intro s h hh
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hh a (Finset.mem_insert_self a s))
        (hint_sum s h fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)]
  rw [hrhs_expand, hint_finset _ _ fun k _ ↦ hint_sum _ _ fun m _ ↦ hint_term k m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hint_finset _ _ fun m _ ↦ hint_term k m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_smul, integral_deriv_monomial_diskAreaMeasure, smul_eq_mul]

end WeightedShift

end ContinuousLinearMap
