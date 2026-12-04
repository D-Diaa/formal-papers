/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Basic

import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Nested Orthogonal Filtrations and Haar Martingale Multipliers

This module develops the Banach `⋆`-algebra calculus of bounded-symbol martingale multipliers
along nested orthogonal projection filtrations `P n ∘L P m = P (min n m)` on complete Hilbert
spaces, together with its concrete instantiation on `L²([0, 1])` via
`TauCeti.unitInterval.dyadicProj ℝ 2`. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.ContinuousLinearMap.martingaleDiffProj`: the `n`-th martingale-difference operator
  `D_n = P (n + 1) - P n : H →L[𝕜] H`.
* `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc`: the `N`-th truncated martingale
  multiplier `T_{ε, N} = ∑ n ∈ Finset.range N, ε n • D_n`.
* `PaperLib.ContinuousLinearMap.IsNestedOrthogonalFiltration`: predicate for a sequence of
  self-adjoint operators satisfying `P n ∘L P m = P (min n m)`.
* `PaperLib.ContinuousLinearMap.martingaleMultiplier`: the strong-operator limit `T_ε : H →L[𝕜] H`
  for a nested orthogonal filtration `P` and bounded symbol `ε : ℓ^∞(ℕ, 𝕜)` (totalized to `0`
  when `P` is not a nested orthogonal filtration).

## Main results

* `PaperLib.ContinuousLinearMap.sum_range_martingaleDiffProj`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_zero`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_succ`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_one_symbol`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_zero_symbol`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_add`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_smul`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_neg`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc_sub`: telescoping and symbol-linearity
  identities for finite multiplier truncations.
* `PaperLib.ContinuousLinearMap.isNestedOrthogonalFiltration_iff`,
  `PaperLib.ContinuousLinearMap.IsNestedOrthogonalFiltration.isSelfAdjoint`,
  `PaperLib.ContinuousLinearMap.IsNestedOrthogonalFiltration.comp`,
  `PaperLib.ContinuousLinearMap.IsNestedOrthogonalFiltration.comp_apply`,
  `PaperLib.ContinuousLinearMap.IsNestedOrthogonalFiltration.comp_self`,
  `PaperLib.ContinuousLinearMap.IsNestedOrthogonalFiltration.opNorm_le_one`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_martingaleDiffProj`,
  `PaperLib.ContinuousLinearMap.martingaleDiffProj_comp_self`,
  `PaperLib.ContinuousLinearMap.martingaleDiffProj_comp_of_ne`,
  `PaperLib.ContinuousLinearMap.opNorm_martingaleDiffProj_le`: self-adjointness, idempotence,
  contractive bounds, and pairwise orthogonality `D_n ∘L D_m = 0` (`n ≠ m`).
* `PaperLib.ContinuousLinearMap.norm_martingaleMultiplierTrunc_apply_sq`,
  `PaperLib.ContinuousLinearMap.norm_martingaleMultiplierTrunc_apply_le`,
  `PaperLib.ContinuousLinearMap.opNorm_martingaleMultiplierTrunc_le`: exact Pythagorean identity
  and uniform operator-norm bound `‖T_{ε, N}‖ ≤ ‖ε‖`.
* `PaperLib.ContinuousLinearMap.hasSum_martingaleMultiplier_apply`,
  `PaperLib.ContinuousLinearMap.tendsto_martingaleMultiplierTrunc`,
  `PaperLib.ContinuousLinearMap.opNorm_martingaleMultiplier_le`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplier_one`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplier_add`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplier_smul`,
  `PaperLib.ContinuousLinearMap.martingaleMultiplier_mul`,
  `PaperLib.ContinuousLinearMap.adjoint_martingaleMultiplier`,
  `PaperLib.ContinuousLinearMap.mem_unitary_martingaleMultiplier`,
  `PaperLib.ContinuousLinearMap.isometry_martingaleMultiplier`,
  `PaperLib.ContinuousLinearMap.bijective_martingaleMultiplier`: unconditional strong convergence,
  contractive `⋆`-algebra laws, and unitary/isometric action for unimodular symbols.
* `PaperLib.MeasureTheory.isSelfAdjoint_dyadicProj_two`,
  `PaperLib.MeasureTheory.isNestedOrthogonalFiltration_dyadicProj_two`,
  `PaperLib.MeasureTheory.not_isNestedOrthogonalFiltration_two_smul_id`,
  `PaperLib.MeasureTheory.isometry_martingaleMultiplier_dyadicProj_two`,
  `PaperLib.MeasureTheory.bijective_martingaleMultiplier_dyadicProj_two`: concrete dyadic Haar
  filtration instantiation and separation witness on `Lp ℝ 2 (volume : Measure unitInterval)`.

## References

* [J. B. Conway, *A Course in Functional Analysis*][conway1990] (1990), 2nd ed., Graduate Texts in
  Mathematics 96, Springer-Verlag, New York, Chapters II and IX, ISBN 0-387-97245-5,
  Zbl 0706.46003.
* [T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach
  Spaces*][Hytonen_VanNeerven_Veraar_Wies_2016] (2016), Springer, Cham, Chapters 3–4,
  ISBN 978-3-319-48520-1, doi:10.1007/978-3-319-48520-1.
* [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016),
  2nd ed., Graduate Texts in Mathematics 233, Springer, Cham, §6.1, ISBN 3-319-31557-9.

## Tags

martingale multiplier, orthogonal filtration, orthogonal projection, Haar basis, Hilbert space
-/

public section

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology unitInterval InnerProductSpace lp

/-! ### Nested Orthogonal Filtrations and Haar Martingale Multipliers -/

namespace PaperLib.ContinuousLinearMap

section PreHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `n`-th **martingale-difference operator** `D_n = P (n + 1) - P n : H →L[𝕜] H`. -/
def martingaleDiffProj (P : ℕ → H →L[𝕜] H) (n : ℕ) : H →L[𝕜] H := P (n + 1) - P n

/-- Definitional formula for `PaperLib.ContinuousLinearMap.martingaleDiffProj`. -/
theorem martingaleDiffProj_def (P : ℕ → H →L[𝕜] H) (n : ℕ) :
    martingaleDiffProj P n = P (n + 1) - P n := by rfl

/-- Pointwise action of `PaperLib.ContinuousLinearMap.martingaleDiffProj`:
`martingaleDiffProj P n x = P (n + 1) x - P n x`. -/
@[grind =]
theorem martingaleDiffProj_apply (P : ℕ → H →L[𝕜] H) (n : ℕ) (x : H) :
    martingaleDiffProj P n x = P (n + 1) x - P n x := by rfl

/-- Telescoping sum `∑ n ∈ Finset.range N, martingaleDiffProj P n = P N - P 0`. -/
@[simp, grind =]
theorem sum_range_martingaleDiffProj (P : ℕ → H →L[𝕜] H) (N : ℕ) :
    ∑ n ∈ Finset.range N, martingaleDiffProj P n = P N - P 0 :=
  Finset.sum_range_sub (fun n ↦ P n) N

/-- The `N`-th **truncated martingale multiplier**
`T_{ε, N} = ∑ n ∈ Finset.range N, ε n • (P (n + 1) - P n) : H →L[𝕜] H`. -/
def martingaleMultiplierTrunc (P : ℕ → H →L[𝕜] H) (ε : ℕ → 𝕜) (N : ℕ) : H →L[𝕜] H :=
  ∑ n ∈ Finset.range N, ε n • martingaleDiffProj P n

/-- Definitional formula for `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc`. -/
theorem martingaleMultiplierTrunc_def (P : ℕ → H →L[𝕜] H) (ε : ℕ → 𝕜) (N : ℕ) :
    martingaleMultiplierTrunc P ε N = ∑ n ∈ Finset.range N, ε n • martingaleDiffProj P n := by rfl

/-- The zeroth truncated martingale multiplier vanishes identically. -/
@[simp, grind =]
theorem martingaleMultiplierTrunc_zero (P : ℕ → H →L[𝕜] H) (ε : ℕ → 𝕜) :
    martingaleMultiplierTrunc P ε 0 = 0 := by
  simp only [martingaleMultiplierTrunc_def, Finset.range_zero, Finset.sum_empty]

/-- Step-by-step recurrence for `PaperLib.ContinuousLinearMap.martingaleMultiplierTrunc`. -/
@[simp, grind =]
theorem martingaleMultiplierTrunc_succ (P : ℕ → H →L[𝕜] H) (ε : ℕ → 𝕜) (N : ℕ) :
    martingaleMultiplierTrunc P ε (N + 1) =
      martingaleMultiplierTrunc P ε N + ε N • martingaleDiffProj P N :=
  Finset.sum_range_succ _ N

/-- Evaluating `martingaleMultiplierTrunc` at the constant symbol `1` yields `P N - P 0`. -/
@[simp, grind =]
theorem martingaleMultiplierTrunc_one_symbol (P : ℕ → H →L[𝕜] H) (N : ℕ) :
    martingaleMultiplierTrunc P 1 N = P N - P 0 := by
  simp only [martingaleMultiplierTrunc_def, Pi.one_apply, one_smul, sum_range_martingaleDiffProj]

/-- Evaluating `martingaleMultiplierTrunc` at the zero symbol `0` yields `0`. -/
@[simp, grind =]
theorem martingaleMultiplierTrunc_zero_symbol (P : ℕ → H →L[𝕜] H) (N : ℕ) :
    martingaleMultiplierTrunc P 0 N = 0 := by
  simp only [martingaleMultiplierTrunc_def, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Linearity of `martingaleMultiplierTrunc` in the symbol (addition). -/
theorem martingaleMultiplierTrunc_add (P : ℕ → H →L[𝕜] H) (ε η : ℕ → 𝕜) (N : ℕ) :
    martingaleMultiplierTrunc P (ε + η) N =
      martingaleMultiplierTrunc P ε N + martingaleMultiplierTrunc P η N := by
  simp only [martingaleMultiplierTrunc_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Linearity of `martingaleMultiplierTrunc` in the symbol (scalar multiplication). -/
theorem martingaleMultiplierTrunc_smul (P : ℕ → H →L[𝕜] H) (c : 𝕜) (ε : ℕ → 𝕜) (N : ℕ) :
    martingaleMultiplierTrunc P (c • ε) N = c • martingaleMultiplierTrunc P ε N := by
  simp only [martingaleMultiplierTrunc_def, Pi.smul_apply, mul_smul, smul_eq_mul, Finset.smul_sum]

/-- Linearity of `martingaleMultiplierTrunc` in the symbol (negation). -/
theorem martingaleMultiplierTrunc_neg (P : ℕ → H →L[𝕜] H) (ε : ℕ → 𝕜) (N : ℕ) :
    martingaleMultiplierTrunc P (-ε) N = -martingaleMultiplierTrunc P ε N := by
  simpa only [neg_one_smul] using martingaleMultiplierTrunc_smul P (-1) ε N

/-- Linearity of `martingaleMultiplierTrunc` in the symbol (subtraction). -/
theorem martingaleMultiplierTrunc_sub (P : ℕ → H →L[𝕜] H) (ε η : ℕ → 𝕜) (N : ℕ) :
    martingaleMultiplierTrunc P (ε - η) N =
      martingaleMultiplierTrunc P ε N - martingaleMultiplierTrunc P η N := by
  rw [sub_eq_add_neg, martingaleMultiplierTrunc_add, martingaleMultiplierTrunc_neg, sub_eq_add_neg]

end PreHilbert

section Hilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A sequence of bounded linear operators `P : ℕ → H →L[𝕜] H` on a Hilbert space `H` is a
**nested orthogonal filtration** if every `P n` is self-adjoint and `P n ∘L P m = P (min n m)`. -/
def IsNestedOrthogonalFiltration (P : ℕ → H →L[𝕜] H) : Prop :=
  (∀ n, IsSelfAdjoint (P n)) ∧ ∀ n m, (P n).comp (P m) = P (min n m)

/-- Equivalence characterizing `PaperLib.ContinuousLinearMap.IsNestedOrthogonalFiltration`. -/
theorem isNestedOrthogonalFiltration_iff {P : ℕ → H →L[𝕜] H} :
    IsNestedOrthogonalFiltration P ↔
      (∀ n, IsSelfAdjoint (P n)) ∧ ∀ n m, (P n).comp (P m) = P (min n m) := Iff.rfl

/-- Every operator in a nested orthogonal filtration is self-adjoint. -/
theorem IsNestedOrthogonalFiltration.isSelfAdjoint {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n : ℕ) : IsSelfAdjoint (P n) :=
  hP.1 n

/-- Composition law `P n ∘L P m = P (min n m)` for a nested orthogonal filtration. -/
theorem IsNestedOrthogonalFiltration.comp {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n m : ℕ) : (P n).comp (P m) = P (min n m) :=
  hP.2 n m

/-- Pointwise composition law `P n (P m x) = P (min n m) x` for a nested orthogonal filtration. -/
theorem IsNestedOrthogonalFiltration.comp_apply {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n m : ℕ) (x : H) : P n (P m x) = P (min n m) x :=
  DFunLike.congr_fun (hP.comp n m) x

/-- Every operator in a nested orthogonal filtration is idempotent (`P n ∘L P n = P n`). -/
theorem IsNestedOrthogonalFiltration.comp_self {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n : ℕ) : (P n).comp (P n) = P n := by
  rw [hP.comp, min_self]

/-- Every operator in a nested orthogonal filtration is an orthogonal projection
(`IsStarProjection`). -/
private lemma IsNestedOrthogonalFiltration.isStarProjection {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n : ℕ) : IsStarProjection (P n) :=
  ⟨hP.comp_self n, hP.isSelfAdjoint n⟩

/-- Every operator in a nested orthogonal filtration is a contraction (`‖P n‖ ≤ 1`). -/
theorem IsNestedOrthogonalFiltration.opNorm_le_one {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n : ℕ) : ‖P n‖ ≤ 1 :=
  (hP.isStarProjection n).norm_le

/-- Each martingale-difference operator `D_n = P_{n + 1} - P_n` is self-adjoint. -/
theorem isSelfAdjoint_martingaleDiffProj {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n : ℕ) : IsSelfAdjoint (martingaleDiffProj P n) :=
  (hP.isSelfAdjoint (n + 1)).sub (hP.isSelfAdjoint n)

/-- Each martingale-difference operator `D_n = P_{n + 1} - P_n` is idempotent. -/
theorem martingaleDiffProj_comp_self {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n : ℕ) :
    (martingaleDiffProj P n).comp (martingaleDiffProj P n) = martingaleDiffProj P n := by
  simp only [martingaleDiffProj_def, sub_comp, comp_sub, hP.comp, min_self,
    Nat.min_eq_left (Nat.le_succ n), Nat.min_eq_right (Nat.le_succ n)]
  abel

/-- Each martingale-difference operator `D_n = P_{n + 1} - P_n` is a contraction (`‖D_n‖ ≤ 1`). -/
theorem opNorm_martingaleDiffProj_le {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (n : ℕ) : ‖martingaleDiffProj P n‖ ≤ 1 :=
  (⟨martingaleDiffProj_comp_self hP n, isSelfAdjoint_martingaleDiffProj hP n⟩ :
    IsStarProjection (martingaleDiffProj P n)).norm_le

/-- Pairwise operator orthogonality: `D_n ∘L D_m = 0` for `n ≠ m`. -/
theorem martingaleDiffProj_comp_of_ne {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) {n m : ℕ} (hnm : n ≠ m) :
    (martingaleDiffProj P n).comp (martingaleDiffProj P m) = 0 := by
  wlog hlt : n < m generalizing n m
  · simpa only [adjoint_comp, (isSelfAdjoint_martingaleDiffProj hP n).adjoint_eq,
      (isSelfAdjoint_martingaleDiffProj hP m).adjoint_eq, map_zero] using
      congrArg ContinuousLinearMap.adjoint
        (this hnm.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hnm.symm))
  simp only [martingaleDiffProj_def, sub_comp, comp_sub, hP.comp,
    Nat.min_eq_left (Nat.succ_le_succ hlt.le), Nat.min_eq_left hlt,
    Nat.min_eq_left (hlt.le.trans (Nat.le_succ m)), Nat.min_eq_left hlt.le]
  abel

private lemma pairwise_inner_smul_martingaleDiffProj_eq_zero {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℕ → 𝕜) (x : H) :
    Pairwise fun i j ↦
      ⟪(ε i • martingaleDiffProj P i) x, (ε j • martingaleDiffProj P j) x⟫_𝕜 = 0 :=
  fun i j hij ↦ by
    dsimp only
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, ← adjoint_inner_right,
      (isSelfAdjoint_martingaleDiffProj hP i).adjoint_eq, ← comp_apply,
      martingaleDiffProj_comp_of_ne hP hij, zero_apply, inner_zero_right, mul_zero, mul_zero]

/-- **Exact Pythagorean identity** for truncated martingale multipliers:
`‖martingaleMultiplierTrunc P ε N x‖ ^ 2 = ∑ n ∈ Finset.range N, ‖ε n‖ ^ 2 * ‖D_n x‖ ^ 2`. -/
theorem norm_martingaleMultiplierTrunc_apply_sq {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℕ → 𝕜) (N : ℕ) (x : H) :
    ‖martingaleMultiplierTrunc P ε N x‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖ε n‖ ^ 2 * ‖martingaleDiffProj P n x‖ ^ 2 := by
  rw [martingaleMultiplierTrunc_def, sum_apply,
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      ((pairwise_inner_smul_martingaleDiffProj_eq_zero hP ε x).set_pairwise _)]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_apply, norm_smul, mul_pow]

private lemma sum_range_norm_martingaleDiffProj_sq_le {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (N : ℕ) (x : H) :
    ∑ n ∈ Finset.range N, ‖martingaleDiffProj P n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 := (norm_martingaleMultiplierTrunc_apply_sq hP 1 N x).symm
  simp only [martingaleMultiplierTrunc_one_symbol, Pi.one_apply, norm_one, one_pow, one_mul] at h1
  have hQ : IsStarProjection (P N - P 0) :=
    (hP.isStarProjection 0).sub_of_mul_eq_left (hP.isStarProjection N)
      (by rw [mul_def, hP.comp, Nat.min_eq_left (Nat.zero_le N)])
  rw [h1]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_opNorm (P N - P 0) x).trans (mul_le_of_le_one_left (norm_nonneg x) hQ.norm_le)) 2

/-- Uniform pointwise norm bound for `martingaleMultiplierTrunc` with `ε : ℓ^∞(ℕ, 𝕜)`. -/
theorem norm_martingaleMultiplierTrunc_apply_le {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℓ^∞(ℕ, 𝕜)) (N : ℕ) (x : H) :
    ‖martingaleMultiplierTrunc P ε N x‖ ≤ ‖ε‖ * ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg ε) (norm_nonneg _)) ?_
  rw [norm_martingaleMultiplierTrunc_apply_sq hP ε N x, mul_pow]
  refine (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero ε n) 2)
    (sq_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_range_norm_martingaleDiffProj_sq_le hP N x) (sq_nonneg _)

/-- Uniform operator-norm bound `‖martingaleMultiplierTrunc P ε N‖ ≤ ‖ε‖`. -/
theorem opNorm_martingaleMultiplierTrunc_le {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℓ^∞(ℕ, 𝕜)) (N : ℕ) :
    ‖martingaleMultiplierTrunc P ε N‖ ≤ ‖ε‖ :=
  opNorm_le_bound _ (norm_nonneg ε) (norm_martingaleMultiplierTrunc_apply_le hP ε N)

private lemma summable_smul_martingaleDiffProj_apply {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℓ^∞(ℕ, 𝕜)) (x : H) :
    Summable fun n ↦ (ε n • martingaleDiffProj P n) x := by
  have horth := TauCeti.orthogonalFamily_span_singleton_iff.mpr
    (pairwise_inner_smul_martingaleDiffProj_eq_zero hP ε x)
  rw [show (fun n ↦ (ε n • martingaleDiffProj P n) x) = fun n ↦
        (𝕜 ∙ (ε n • martingaleDiffProj P n) x).subtypeₗᵢ
          ⟨(ε n • martingaleDiffProj P n) x, Submodule.mem_span_singleton_self _⟩ from rfl,
    horth.summable_iff_norm_sq_summable]
  have hsum := (summable_of_sum_range_le (c := ‖x‖ ^ 2) (fun _ ↦ sq_nonneg _)
    (fun N ↦ sum_range_norm_martingaleDiffProj_sq_le hP N x)).mul_left (‖ε‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum
  rw [← Submodule.norm_coe, smul_apply, norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero ε n) 2)
    (sq_nonneg _)

/-- The **Haar / martingale multiplier operator** `T_ε : H →L[𝕜] H` associated with a nested
orthogonal filtration `P : ℕ → H →L[𝕜] H` and bounded symbol `ε : ℓ^∞(ℕ, 𝕜)`, defined as
`x ↦ ∑' n, (ε n • martingaleDiffProj P n) x` when `IsNestedOrthogonalFiltration P` holds and `0`
otherwise. -/
def martingaleMultiplier (P : ℕ → H →L[𝕜] H) (ε : ℓ^∞(ℕ, 𝕜)) : H →L[𝕜] H :=
  @dite _ (IsNestedOrthogonalFiltration P) (Classical.propDecidable _)
    (fun hP ↦ LinearMap.mkContinuous
      { toFun x := ∑' n : ℕ, (ε n • martingaleDiffProj P n) x
        map_add' x y := by
          simp_rw [map_add]
          exact (summable_smul_martingaleDiffProj_apply hP ε x).tsum_add
            (summable_smul_martingaleDiffProj_apply hP ε y)
        map_smul' c x := by
          simp_rw [map_smul, RingHom.id_apply]
          exact (summable_smul_martingaleDiffProj_apply hP ε x).tsum_const_smul c }
      ‖ε‖ fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hs := (summable_smul_martingaleDiffProj_apply hP ε x).hasSum.tendsto_sum_nat
        have hnorm : Tendsto (fun N ↦ ‖martingaleMultiplierTrunc P ε N x‖) atTop
            (𝓝 ‖∑' n : ℕ, (ε n • martingaleDiffProj P n) x‖) := by
          simpa only [martingaleMultiplierTrunc_def, sum_apply] using hs.norm
        exact le_of_tendsto hnorm
          (Eventually.of_forall fun N ↦ norm_martingaleMultiplierTrunc_apply_le hP ε N x))
    (fun _ ↦ 0)

/-- Evaluation formula for `martingaleMultiplier` on a nested orthogonal filtration. -/
theorem martingaleMultiplier_apply {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℓ^∞(ℕ, 𝕜)) (x : H) :
    martingaleMultiplier P ε x = ∑' n : ℕ, (ε n • martingaleDiffProj P n) x := by
  simp only [martingaleMultiplier, dite_eq_left hP]
  rfl

/-- Totalized fallback value `0` of `martingaleMultiplier` outside nested orthogonal filtrations. -/
theorem martingaleMultiplier_of_not_isNestedOrthogonalFiltration {P : ℕ → H →L[𝕜] H}
    (hP : ¬ IsNestedOrthogonalFiltration P) (ε : ℓ^∞(ℕ, 𝕜)) :
    martingaleMultiplier P ε = 0 := by
  simp only [martingaleMultiplier, dite_eq_right hP]

/-- Unconditional series convergence `(ε n • D_n) x` to `martingaleMultiplier P ε x`. -/
theorem hasSum_martingaleMultiplier_apply {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℓ^∞(ℕ, 𝕜)) (x : H) :
    HasSum (fun n ↦ (ε n • martingaleDiffProj P n) x) (martingaleMultiplier P ε x) :=
  martingaleMultiplier_apply hP ε x ▸ (summable_smul_martingaleDiffProj_apply hP ε x).hasSum

/-- **Strong operator convergence**: `martingaleMultiplierTrunc P ε N x` tends to
`martingaleMultiplier P ε x` as `N → ∞` for every `x : H`. -/
theorem tendsto_martingaleMultiplierTrunc {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε : ℓ^∞(ℕ, 𝕜)) (x : H) :
    Tendsto (fun N ↦ martingaleMultiplierTrunc P ε N x) atTop (𝓝 (martingaleMultiplier P ε x)) := by
  simpa only [martingaleMultiplierTrunc_def, sum_apply] using
    (hasSum_martingaleMultiplier_apply hP ε x).tendsto_sum_nat

/-- Operator-norm contractivity `‖martingaleMultiplier P ε‖ ≤ ‖ε‖` (holding unconditionally). -/
theorem opNorm_martingaleMultiplier_le (P : ℕ → H →L[𝕜] H) (ε : ℓ^∞(ℕ, 𝕜)) :
    ‖martingaleMultiplier P ε‖ ≤ ‖ε‖ := by
  by_cases hP : IsNestedOrthogonalFiltration P
  · simp only [martingaleMultiplier, dite_eq_left hP]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg ε) _
  · rw [martingaleMultiplier_of_not_isNestedOrthogonalFiltration hP, norm_zero]
    exact norm_nonneg ε

/-- Evaluating `martingaleMultiplier` at the zero symbol `0` yields `0`. -/
@[simp, grind =]
theorem martingaleMultiplier_zero (P : ℕ → H →L[𝕜] H) :
    martingaleMultiplier P (0 : ℓ^∞(ℕ, 𝕜)) = 0 := by
  by_cases hP : IsNestedOrthogonalFiltration P
  · ext x
    simp only [martingaleMultiplier_apply hP, lp.coeFn_zero, Pi.zero_apply, zero_smul,
      zero_apply, tsum_zero]
  · exact martingaleMultiplier_of_not_isNestedOrthogonalFiltration hP 0

/-- When `P 0 = 0` and `P N → id` strongly on `H`, `martingaleMultiplier P 1 = .id 𝕜 H`. -/
theorem martingaleMultiplier_one {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (hP0 : P 0 = 0)
    (htend : ∀ x, Tendsto (fun N ↦ P N x) atTop (𝓝 x)) :
    martingaleMultiplier P 1 = .id 𝕜 H := by
  ext x
  rw [id_apply]
  refine tendsto_nhds_unique (tendsto_martingaleMultiplierTrunc hP 1 x) ?_
  have heq : (fun N ↦ martingaleMultiplierTrunc P (1 : ℓ^∞(ℕ, 𝕜)) N x) = fun N ↦ P N x :=
    funext fun N ↦ by
      rw [lp.infty_coeFn_one, martingaleMultiplierTrunc_one_symbol, hP0, sub_zero]
  exact heq ▸ htend x

/-- Additivity of `martingaleMultiplier` in the symbol `ε`. -/
theorem martingaleMultiplier_add (P : ℕ → H →L[𝕜] H) (ε η : ℓ^∞(ℕ, 𝕜)) :
    martingaleMultiplier P (ε + η) = martingaleMultiplier P ε + martingaleMultiplier P η := by
  by_cases hP : IsNestedOrthogonalFiltration P
  · ext x
    have hsum : (fun N ↦ martingaleMultiplierTrunc P (ε + η : ℓ^∞(ℕ, 𝕜)) N x) =
        fun N ↦ martingaleMultiplierTrunc P ε N x + martingaleMultiplierTrunc P η N x :=
      funext fun N ↦ by rw [lp.coeFn_add, martingaleMultiplierTrunc_add, add_apply]
    exact tendsto_nhds_unique (hsum ▸ tendsto_martingaleMultiplierTrunc hP (ε + η) x)
      ((tendsto_martingaleMultiplierTrunc hP ε x).add (tendsto_martingaleMultiplierTrunc hP η x))
  · simp only [martingaleMultiplier_of_not_isNestedOrthogonalFiltration hP, add_zero]

/-- Scalar homogeneity of `martingaleMultiplier` in the symbol `ε`. -/
theorem martingaleMultiplier_smul (P : ℕ → H →L[𝕜] H) (c : 𝕜) (ε : ℓ^∞(ℕ, 𝕜)) :
    martingaleMultiplier P (c • ε) = c • martingaleMultiplier P ε := by
  by_cases hP : IsNestedOrthogonalFiltration P
  · ext x
    have hsmul : (fun N ↦ martingaleMultiplierTrunc P (c • ε : ℓ^∞(ℕ, 𝕜)) N x) =
        fun N ↦ c • martingaleMultiplierTrunc P ε N x :=
      funext fun N ↦ by rw [lp.coeFn_smul, martingaleMultiplierTrunc_smul, smul_apply]
    exact tendsto_nhds_unique (hsmul ▸ tendsto_martingaleMultiplierTrunc hP (c • ε) x)
      ((tendsto_martingaleMultiplierTrunc hP ε x).const_smul c)
  · simp only [martingaleMultiplier_of_not_isNestedOrthogonalFiltration hP, smul_zero]

/-- Negation compatibility of `martingaleMultiplier` in the symbol `ε`. -/
theorem martingaleMultiplier_neg (P : ℕ → H →L[𝕜] H) (ε : ℓ^∞(ℕ, 𝕜)) :
    martingaleMultiplier P (-ε) = -martingaleMultiplier P ε := by
  simpa only [neg_one_smul] using martingaleMultiplier_smul P (-1) ε

/-- Subtraction compatibility of `martingaleMultiplier` in the symbol `ε`. -/
theorem martingaleMultiplier_sub (P : ℕ → H →L[𝕜] H) (ε η : ℓ^∞(ℕ, 𝕜)) :
    martingaleMultiplier P (ε - η) = martingaleMultiplier P ε - martingaleMultiplier P η := by
  rw [sub_eq_add_neg, martingaleMultiplier_add, martingaleMultiplier_neg, sub_eq_add_neg]

/-- Multiplicativity of `martingaleMultiplier`: `T_{ε * η} = T_ε ∘L T_η`. -/
theorem martingaleMultiplier_mul {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (ε η : ℓ^∞(ℕ, 𝕜)) :
    martingaleMultiplier P (ε * η) =
      (martingaleMultiplier P ε).comp (martingaleMultiplier P η) := by
  ext x
  have hcomp_n (n : ℕ) : (martingaleMultiplier P ε) ((η n • martingaleDiffProj P n) x) =
      ((ε * η : ℓ^∞(ℕ, 𝕜)) n • martingaleDiffProj P n) x := by
    rw [smul_apply, map_smul, martingaleMultiplier_apply hP, tsum_eq_single n fun m hmn ↦ by
      rw [smul_apply, ← comp_apply, martingaleDiffProj_comp_of_ne hP hmn, zero_apply, smul_zero]]
    have hmul_apply : ((ε * η : ℓ^∞(ℕ, 𝕜)) : ℕ → 𝕜) n = ε n * η n := rfl
    rw [smul_apply, ← comp_apply, martingaleDiffProj_comp_self hP n, smul_smul,
      mul_comm (η n) (ε n), ← hmul_apply, ← smul_apply]
  have hs := (hasSum_martingaleMultiplier_apply hP η x).map (martingaleMultiplier P ε)
    (martingaleMultiplier P ε).continuous
  simp_rw [Function.comp_def, hcomp_n] at hs
  exact (hasSum_martingaleMultiplier_apply hP (ε * η) x).unique hs

/-- Star-compatibility of `martingaleMultiplier`: `(T_ε)† = T_{star ε}`. -/
@[simp, grind =]
theorem adjoint_martingaleMultiplier (P : ℕ → H →L[𝕜] H) (ε : ℓ^∞(ℕ, 𝕜)) :
    (martingaleMultiplier P ε).adjoint = martingaleMultiplier P (star ε) := by
  by_cases hP : IsNestedOrthogonalFiltration P
  · symm
    rw [eq_adjoint_iff]
    intro x y
    refine tendsto_nhds_unique
      ((tendsto_martingaleMultiplierTrunc hP (star ε) x).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (tendsto_martingaleMultiplierTrunc hP ε y)).congr'
        (Eventually.of_forall fun N ↦ ?_))
    rw [← adjoint_inner_left]
    congr 1
    simp only [martingaleMultiplierTrunc_def, map_sum, map_smulₛₗ, starRingEnd_apply,
      (isSelfAdjoint_martingaleDiffProj hP _).adjoint_eq, lp.coeFn_star, Pi.star_apply]
  · simp only [martingaleMultiplier_of_not_isNestedOrthogonalFiltration hP, map_zero]

/-- Self-adjointness of `martingaleMultiplier P ε` for `IsSelfAdjoint ε` symbols. -/
theorem isSelfAdjoint_martingaleMultiplier (P : ℕ → H →L[𝕜] H) {ε : ℓ^∞(ℕ, 𝕜)}
    (hε : IsSelfAdjoint ε) : IsSelfAdjoint (martingaleMultiplier P ε) := by
  rw [isSelfAdjoint_iff', adjoint_martingaleMultiplier, hε.star_eq]

/-- **Unitary Haar sign multiplier theorem**: if `∀ n, ‖ε n‖ = 1`, `P 0 = 0`, and `P N → id`
strongly on `H`, then `martingaleMultiplier P ε` belongs to `unitary (H →L[𝕜] H)`. -/
theorem mem_unitary_martingaleMultiplier {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (hP0 : P 0 = 0)
    (htend : ∀ x, Tendsto (fun N ↦ P N x) atTop (𝓝 x))
    {ε : ℓ^∞(ℕ, 𝕜)} (hε : ∀ n, ‖ε n‖ = 1) :
    martingaleMultiplier P ε ∈ unitary (H →L[𝕜] H) := by
  have hstar_mul : star ε * ε = 1 := by
    ext n
    simp only [lp.infty_coeFn_mul, lp.coeFn_star, Pi.mul_apply, Pi.star_apply, RCLike.star_def,
      RCLike.conj_mul, hε n, one_pow, RCLike.ofReal_one, lp.infty_coeFn_one, Pi.one_apply]
  rw [Unitary.mem_iff]
  exact ⟨by rw [star_eq_adjoint, ContinuousLinearMap.mul_def, adjoint_martingaleMultiplier,
              ← martingaleMultiplier_mul hP, hstar_mul, martingaleMultiplier_one hP hP0 htend,
              one_def],
         by rw [star_eq_adjoint, ContinuousLinearMap.mul_def, adjoint_martingaleMultiplier,
              ← martingaleMultiplier_mul hP, mul_comm ε (star ε), hstar_mul,
              martingaleMultiplier_one hP hP0 htend, one_def]⟩

/-- Under the hypotheses of `mem_unitary_martingaleMultiplier`, `martingaleMultiplier P ε` is a
global isometry on `H`. -/
theorem isometry_martingaleMultiplier {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (hP0 : P 0 = 0)
    (htend : ∀ x, Tendsto (fun N ↦ P N x) atTop (𝓝 x))
    {ε : ℓ^∞(ℕ, 𝕜)} (hε : ∀ n, ‖ε n‖ = 1) :
    Isometry (martingaleMultiplier P ε) :=
  AddMonoidHomClass.isometry_of_norm _
    (norm_map_of_mem_unitary (mem_unitary_martingaleMultiplier hP hP0 htend hε))

/-- Under the hypotheses of `mem_unitary_martingaleMultiplier`, `martingaleMultiplier P ε` is
bijective on `H`. -/
theorem bijective_martingaleMultiplier {P : ℕ → H →L[𝕜] H}
    (hP : IsNestedOrthogonalFiltration P) (hP0 : P 0 = 0)
    (htend : ∀ x, Tendsto (fun N ↦ P N x) atTop (𝓝 x))
    {ε : ℓ^∞(ℕ, 𝕜)} (hε : ∀ n, ‖ε n‖ = 1) :
    Function.Bijective (martingaleMultiplier P ε) :=
  (Unitary.linearIsometryEquiv
    ⟨martingaleMultiplier P ε, mem_unitary_martingaleMultiplier hP hP0 htend hε⟩).bijective

end Hilbert

end PaperLib.ContinuousLinearMap

/-! ### Concrete Instantiation on `L²([0, 1])` via Dyadic Haar Projections -/

namespace PaperLib.MeasureTheory

open PaperLib.ContinuousLinearMap

section HaarMultiplierL2

/-- Self-adjointness of `TauCeti.unitInterval.dyadicProj ℝ 2 N` on `Lp ℝ 2 (volume : Measure I)`. -/
theorem isSelfAdjoint_dyadicProj_two (N : ℕ) :
    IsSelfAdjoint (TauCeti.unitInterval.dyadicProj ℝ 2 N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  rcases eq_or_ne N 0 with rfl | hN
  · rw [TauCeti.unitInterval.dyadicProj_zero]
    exact LinearMap.IsSymmetric.zero
  have hL2 (f : Lp ℝ 2 (volume : Measure I)) : TauCeti.unitInterval.dyadicProj ℝ 2 N f =
      (condExpL2 ℝ ℝ (TauCeti.unitInterval.dyadicFiltration.le N) f :
        Lp ℝ 2 (volume : Measure I)) :=
    Lp.ext <| (TauCeti.unitInterval.dyadicProj_ae_eq hN f).trans <| by
      simpa only [Lp.toLp_coeFn f (Lp.memLp f)] using
        ((Lp.memLp f).condExpL2_ae_eq_condExp (TauCeti.unitInterval.dyadicFiltration.le N)).symm
  intro f g
  simp only [ContinuousLinearMap.coe_coe, hL2]
  exact inner_condExpL2_left_eq_right (TauCeti.unitInterval.dyadicFiltration.le N)

/-- Concrete Hilbert-space instantiation: `TauCeti.unitInterval.dyadicProj ℝ 2` forms a nested
orthogonal filtration on `Lp ℝ 2 (volume : Measure unitInterval)` with `P 0 = 0` and strong
convergence to the identity. -/
theorem isNestedOrthogonalFiltration_dyadicProj_two :
    IsNestedOrthogonalFiltration (TauCeti.unitInterval.dyadicProj ℝ 2) :=
  ⟨isSelfAdjoint_dyadicProj_two, TauCeti.unitInterval.dyadicProj_comp_dyadicProj ℝ 2⟩

/-- Nontrivial separation counterexample for `IsNestedOrthogonalFiltration` on
`Lp ℝ 2 (volume : Measure unitInterval)`: `fun _ ↦ (2 : ℝ) • id` is self-adjoint at every index
yet fails idempotence, hence is not a nested orthogonal filtration. -/
theorem not_isNestedOrthogonalFiltration_two_smul_id :
    ¬ IsNestedOrthogonalFiltration
      (Function.const ℕ ((2 : ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I)))) := by
  intro h
  let e₀ := (TauCeti.unitInterval.memLp_haarFun 2 0).toLp (TauCeti.unitInterval.haarFun 0)
  have h1 := DFunLike.congr_fun (h.comp_self 0) e₀
  simp only [Function.const_apply, comp_apply, smul_apply, id_apply, smul_smul] at h1
  have hne : e₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨_, hx⟩ := ((TauCeti.unitInterval.memLp_haarFun 2 0).coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp h0)).exists
    simp only [TauCeti.unitInterval.haarFun_zero, Pi.one_apply, Pi.zero_apply, one_ne_zero] at hx
  have hsub : ((2 : ℝ) * 2 - 2) • e₀ = 0 := by rw [sub_smul, h1, sub_self]
  exact hne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- Every `±1`-valued (unimodular) bounded sequence `ε : ℓ^∞(ℕ, ℝ)` (`∀ n, ‖ε n‖ = 1`)
induces an isometric Haar martingale multiplier on `Lp ℝ 2 (volume : Measure unitInterval)`. -/
theorem isometry_martingaleMultiplier_dyadicProj_two
    {ε : ℓ^∞(ℕ, ℝ)} (hε : ∀ n, ‖ε n‖ = 1) :
    Isometry (martingaleMultiplier (TauCeti.unitInterval.dyadicProj ℝ 2) ε) :=
  isometry_martingaleMultiplier isNestedOrthogonalFiltration_dyadicProj_two
    (TauCeti.unitInterval.dyadicProj_zero ℝ 2)
    (TauCeti.unitInterval.tendsto_dyadicProj ENNReal.ofNat_ne_top) hε

/-- Every `±1`-valued (unimodular) bounded sequence `ε : ℓ^∞(ℕ, ℝ)` (`∀ n, ‖ε n‖ = 1`)
induces a bijective Haar martingale multiplier on `Lp ℝ 2 (volume : Measure unitInterval)`. -/
theorem bijective_martingaleMultiplier_dyadicProj_two
    {ε : ℓ^∞(ℕ, ℝ)} (hε : ∀ n, ‖ε n‖ = 1) :
    Function.Bijective (martingaleMultiplier (TauCeti.unitInterval.dyadicProj ℝ 2) ε) :=
  bijective_martingaleMultiplier isNestedOrthogonalFiltration_dyadicProj_two
    (TauCeti.unitInterval.dyadicProj_zero ℝ 2)
    (TauCeti.unitInterval.tendsto_dyadicProj ENNReal.ofNat_ne_top) hε

end HaarMultiplierL2

end PaperLib.MeasureTheory

end
