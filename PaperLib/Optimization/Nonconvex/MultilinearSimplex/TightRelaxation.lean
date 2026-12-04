/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.MultilinearSimplex.GradientParam
public import PaperLib.LinearAlgebra.TensorProduct.TensorRing.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Tightness of Product-Simplex Relaxations for Multilinear Polyadic Tensors

This module proves that minimizing or maximizing a multilinear polyadic tensor form
`F : MultilinearSimplexForm d I R_terms` over the continuous product of probability simplices
`∏ k : Fin d, Optimization.stdSimplex (Fin (I k))` is **exact**: the continuous extremal values
coincide with the discrete extremal tensor entries over `(k : Fin d) → Fin (I k)`, and any feasible
product-simplex point can be constructively rounded mode-by-mode to a Dirac vertex tuple without
worsening the objective.

## Main declarations

- `PaperLib.Optimization.InProductSimplex`,
  `PaperLib.Optimization.diracTuple_mem_inProductSimplex`,
  `PaperLib.Optimization.inProductSimplex_update`: product-simplex feasibility predicate and
  Dirac/update closure lemmas.
- `PaperLib.Optimization.MultilinearSimplexForm.tensorEntry`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_diracTuple`: discrete tensor evaluation at
  multi-indices and identity with `F.eval` on Dirac tuples.
- `PaperLib.Optimization.MultilinearSimplexForm.exists_dirac_update_le_eval`,
  `PaperLib.Optimization.MultilinearSimplexForm.exists_eval_le_dirac_update`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_update_dirac_eq_of_mode_min`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_update_dirac_eq_of_mode_max`: single-mode
  simplex extremal vertex attainment and support-constancy characterization for mode-optimal points.
- `PaperLib.Optimization.MultilinearSimplexForm.exists_dirac_prefix_le_eval`,
  `PaperLib.Optimization.MultilinearSimplexForm.exists_dirac_le_eval`,
  `PaperLib.Optimization.MultilinearSimplexForm.exists_eval_le_dirac`: constructive mode-by-mode
  Dirac rounding without objective degradation.
- `PaperLib.Optimization.MultilinearSimplexForm.isLeast_eval_simplex_iff`,
  `PaperLib.Optimization.MultilinearSimplexForm.isGreatest_eval_simplex_iff`,
  `PaperLib.Optimization.MultilinearSimplexForm.exists_isLeast_eval_simplex`,
  `PaperLib.Optimization.MultilinearSimplexForm.exists_isGreatest_eval_simplex`,
  `PaperLib.Optimization.MultilinearSimplexForm.exists_dirac_minimizer_of_eval_simplex`,
  `PaperLib.Optimization.MultilinearSimplexForm.exists_dirac_maximizer_of_eval_simplex`:
  equivalence between continuous product-simplex extrema and discrete tensor entry extrema,
  attainment, and exact rounding of continuous optimizers.
- `PaperLib.Optimization.MultilinearSimplexForm.ofTucker`,
  `PaperLib.Optimization.MultilinearSimplexForm.ofTT`,
  `PaperLib.Optimization.MultilinearSimplexForm.ofTR`,
  `PaperLib.Optimization.MultilinearSimplexForm.isLeast_eval_ofTucker_iff`,
  `PaperLib.Optimization.MultilinearSimplexForm.isLeast_eval_ofTT_iff`,
  `PaperLib.Optimization.MultilinearSimplexForm.isLeast_eval_ofTR_iff`: polyadic conversions and
  exact continuous product-simplex relaxation equivalence for Tucker, MLSVD, Tensor-Train, and
  Tensor Ring decompositions.
- `PaperLib.Optimization.tightRelaxationWitnessForm`,
  `PaperLib.Optimization.tightRelaxationWitnessForm_interior_gt_min`,
  `PaperLib.Optimization.tightRelaxationWitnessForm_isLeast_simplex`: concrete `2 × 2` rank-2
  witness comparing a strictly suboptimal interior simplex point against the attained global
  minimum.

## References

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI: 10.1017/CBO9780511804441.
- T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*, SIAM Review 51 (2009),
  no. 3, 455–500, DOI: 10.1137/07070111X.
- L. Qi, *Eigenvalues of a real supersymmetric tensor*, J. Symbolic Comput. 40 (2005), no. 6,
  1302–1324, DOI: 10.1016/j.jsc.2005.05.007.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: 10.1515/9781400873173.
-/

public section

open Filter Set
open scoped Topology Matrix InnerProductSpace
open Optimization (mem_stdSimplex_iff)

namespace PaperLib.Optimization

section ProductSimplexFeasibility

/-- Feasibility predicate `∀ k : Fin d, p k ∈ Optimization.stdSimplex (Fin (I k))` on tuples of
mode vectors. -/
@[expose] def InProductSimplex {d : ℕ} (I : Fin d → ℕ)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) : Prop :=
  ∀ k : Fin d, p k ∈ Optimization.stdSimplex (Fin (I k))

theorem InProductSimplex_def {d : ℕ} (I : Fin d → ℕ)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) :
    InProductSimplex I p ↔ ∀ k : Fin d, p k ∈ Optimization.stdSimplex (Fin (I k)) :=
  Iff.rfl

theorem InProductSimplex_iff {d : ℕ} (I : Fin d → ℕ)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) :
    InProductSimplex I p ↔ ∀ k : Fin d, p k ∈ Optimization.stdSimplex (Fin (I k)) :=
  Iff.rfl

/-- Every tuple of Dirac vertices `k ↦ diracSimplex (idx k)` lies in `InProductSimplex I`. -/
theorem diracTuple_mem_inProductSimplex {d : ℕ} {I : Fin d → ℕ}
    (idx : (k : Fin d) → Fin (I k)) :
    InProductSimplex I (fun k ↦ diracSimplex (idx k)) :=
  fun k ↦ diracSimplex_mem_stdSimplex (idx k)

/-- Replacing a single mode `k` of `p` (`InProductSimplex I p`) by
`q ∈ Optimization.stdSimplex (Fin (I k))` preserves `InProductSimplex I`. -/
theorem inProductSimplex_update {d : ℕ} {I : Fin d → ℕ}
    {p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))} (hp : InProductSimplex I p)
    (k : Fin d) {q : EuclideanSpace ℝ (Fin (I k))} (hq : q ∈ Optimization.stdSimplex (Fin (I k))) :
    InProductSimplex I (Function.update p k q) := by
  intro m
  by_cases hm : m = k
  · subst hm; simpa using hq
  · rw [Function.update_of_ne hm]; exact hp m

end ProductSimplexFeasibility

namespace MultilinearSimplexForm

section TensorEntryAndModeRounding

variable {d : ℕ} {I : Fin d → ℕ} {R_terms : ℕ}

/-- Discrete tensor entry `∑ r, ∏ k, F.factors k (idx k) r` of `F` at multi-index `idx`. -/
@[expose] def tensorEntry (F : MultilinearSimplexForm d I R_terms)
    (idx : (k : Fin d) → Fin (I k)) : ℝ :=
  ∑ r : Fin R_terms, ∏ k : Fin d, F.factors k (idx k) r

theorem tensorEntry_def (F : MultilinearSimplexForm d I R_terms)
    (idx : (k : Fin d) → Fin (I k)) :
    F.tensorEntry idx = ∑ r : Fin R_terms, ∏ k : Fin d, F.factors k (idx k) r :=
  rfl

@[simp, grind =]
theorem tensorEntry_apply (F : MultilinearSimplexForm d I R_terms)
    (idx : (k : Fin d) → Fin (I k)) :
    F.tensorEntry idx = ∑ r : Fin R_terms, ∏ k : Fin d, F.factors k (idx k) r :=
  rfl

/-- Evaluating `F` at the Dirac tuple `k ↦ diracSimplex (idx k)` equals `F.tensorEntry idx`. -/
theorem eval_diracTuple (F : MultilinearSimplexForm d I R_terms)
    (idx : (k : Fin d) → Fin (I k)) :
    F.eval (fun k ↦ diracSimplex (idx k)) = F.tensorEntry idx :=
  F.eval_diracSimplex idx

private lemma eval_update_diracSimplex (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) (i : Fin (I k)) :
    F.eval (Function.update p k (diracSimplex i)) = F.modeGrad p k i := by
  rw [F.eval_update_eq_inner_modeGrad p k (diracSimplex i), PiLp.inner_apply]
  have hterm : ∀ j : Fin (I k),
      ⟪diracSimplex i j, F.modeGrad p k j⟫_ℝ = if j = i then F.modeGrad p k i else 0 := by
    intro j
    rw [diracSimplex_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Single-mode Dirac rounding (minimization): if `p k ∈ Optimization.stdSimplex (Fin (I k))` and
`Nonempty (Fin (I k))`, there exists `iMin : Fin (I k)` achieving the minimum of `F.modeGrad p k`
such that updating mode `k` to `diracSimplex iMin` does not increase `F.eval`. -/
theorem exists_dirac_update_le_eval (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    [Nonempty (Fin (I k))] (hpk : p k ∈ Optimization.stdSimplex (Fin (I k))) :
    ∃ iMin : Fin (I k),
      F.eval (Function.update p k (diracSimplex iMin)) =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ F.modeGrad p k i) ∧
      F.eval (Function.update p k (diracSimplex iMin)) ≤ F.eval p := by
  rw [mem_stdSimplex_iff] at hpk
  rcases hpk with ⟨hnn, hsum⟩
  obtain ⟨iMin, -, hiMin⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ F.modeGrad p k i)
  refine ⟨iMin, ?_, ?_⟩
  · rw [F.eval_update_diracSimplex p k iMin, ← hiMin]
  · rw [F.eval_update_diracSimplex p k iMin, F.eval_eq_sum_modeGrad p k]
    calc F.modeGrad p k iMin
        = (∑ i : Fin (I k), p k i) * F.modeGrad p k iMin := by rw [hsum, one_mul]
      _ = ∑ i : Fin (I k), p k i * F.modeGrad p k iMin := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin (I k), p k i * F.modeGrad p k i := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
          rw [← hiMin]
          exact Finset.inf'_le (fun j ↦ F.modeGrad p k j) (Finset.mem_univ i)

/-- Single-mode Dirac rounding (maximization): if `p k ∈ Optimization.stdSimplex (Fin (I k))` and
`Nonempty (Fin (I k))`, there exists `iMax : Fin (I k)` achieving the maximum of `F.modeGrad p k`
such that updating mode `k` to `diracSimplex iMax` does not decrease `F.eval`. -/
theorem exists_eval_le_dirac_update (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    [Nonempty (Fin (I k))] (hpk : p k ∈ Optimization.stdSimplex (Fin (I k))) :
    ∃ iMax : Fin (I k),
      F.eval (Function.update p k (diracSimplex iMax)) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ F.modeGrad p k i) ∧
      F.eval p ≤ F.eval (Function.update p k (diracSimplex iMax)) := by
  rw [mem_stdSimplex_iff] at hpk
  rcases hpk with ⟨hnn, hsum⟩
  obtain ⟨iMax, -, hiMax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ F.modeGrad p k i)
  refine ⟨iMax, ?_, ?_⟩
  · rw [F.eval_update_diracSimplex p k iMax, ← hiMax]
  · rw [F.eval_update_diracSimplex p k iMax, F.eval_eq_sum_modeGrad p k]
    calc (∑ i : Fin (I k), p k i * F.modeGrad p k i)
        ≤ ∑ i : Fin (I k), p k i * F.modeGrad p k iMax := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
          rw [← hiMax]
          exact Finset.le_sup' (fun j ↦ F.modeGrad p k j) (Finset.mem_univ i)
      _ = (∑ i : Fin (I k), p k i) * F.modeGrad p k iMax := (Finset.sum_mul _ _ _).symm
      _ = F.modeGrad p k iMax := by rw [hsum, one_mul]

/-- Support characterization for mode-wise minimizers: if
`p k ∈ Optimization.stdSimplex (Fin (I k))` and no Dirac update on mode `k` strictly improves
`F.eval p`, then every support index `i` with `0 < p k i` achieves the exact same objective
`F.eval p` upon Dirac rounding. -/
theorem eval_update_dirac_eq_of_mode_min (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    (hpk : p k ∈ Optimization.stdSimplex (Fin (I k)))
    (hmin : ∀ i : Fin (I k), F.eval p ≤ F.eval (Function.update p k (diracSimplex i)))
    {i : Fin (I k)} (hi : 0 < p k i) :
    F.eval (Function.update p k (diracSimplex i)) = F.eval p := by
  rw [mem_stdSimplex_iff] at hpk
  rcases hpk with ⟨hnn, hsum⟩
  have hge : ∀ j : Fin (I k), F.eval p ≤ F.modeGrad p k j := fun j ↦ by
    rw [← F.eval_update_diracSimplex p k j]; exact hmin j
  have hdiff_nn : ∀ j ∈ (Finset.univ : Finset (Fin (I k))),
      0 ≤ p k j * (F.modeGrad p k j - F.eval p) := fun j _ ↦
    mul_nonneg (hnn j) (sub_nonneg.mpr (hge j))
  have hdiff_eq : (∑ j : Fin (I k), p k j * (F.modeGrad p k j - F.eval p)) = 0 := by
    calc (∑ j : Fin (I k), p k j * (F.modeGrad p k j - F.eval p))
        = (∑ j : Fin (I k), p k j * F.modeGrad p k j) -
            (∑ j : Fin (I k), p k j) * F.eval p := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = F.eval p - 1 * F.eval p := by rw [← F.eval_eq_sum_modeGrad p k, hsum]
      _ = 0 := by ring
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_eq i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi0 with hpi | hgi
  · exact absurd hpi hi.ne'
  · rw [F.eval_update_diracSimplex p k i]
    exact sub_eq_zero.mp hgi

/-- Support characterization for mode-wise maximizers: if
`p k ∈ Optimization.stdSimplex (Fin (I k))` and no Dirac update on mode `k` strictly increases
`F.eval p`, then every support index `i` with `0 < p k i` achieves `F.eval p` upon Dirac
rounding. -/
theorem eval_update_dirac_eq_of_mode_max (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    (hpk : p k ∈ Optimization.stdSimplex (Fin (I k)))
    (hmax : ∀ i : Fin (I k), F.eval (Function.update p k (diracSimplex i)) ≤ F.eval p)
    {i : Fin (I k)} (hi : 0 < p k i) :
    F.eval (Function.update p k (diracSimplex i)) = F.eval p := by
  rw [mem_stdSimplex_iff] at hpk
  rcases hpk with ⟨hnn, hsum⟩
  have hle : ∀ j : Fin (I k), F.modeGrad p k j ≤ F.eval p := fun j ↦ by
    rw [← F.eval_update_diracSimplex p k j]; exact hmax j
  have hdiff_nn : ∀ j ∈ (Finset.univ : Finset (Fin (I k))),
      0 ≤ p k j * (F.eval p - F.modeGrad p k j) := fun j _ ↦
    mul_nonneg (hnn j) (sub_nonneg.mpr (hle j))
  have hdiff_eq : (∑ j : Fin (I k), p k j * (F.eval p - F.modeGrad p k j)) = 0 := by
    calc (∑ j : Fin (I k), p k j * (F.eval p - F.modeGrad p k j))
        = (∑ j : Fin (I k), p k j) * F.eval p -
            ∑ j : Fin (I k), p k j * F.modeGrad p k j := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 1 * F.eval p - F.eval p := by rw [hsum, ← F.eval_eq_sum_modeGrad p k]
      _ = 0 := by ring
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_eq i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi0 with hpi | hgi
  · exact absurd hpi hi.ne'
  · rw [F.eval_update_diracSimplex p k i]
    exact (sub_eq_zero.mp hgi).symm

/-- Inductive prefix Dirac rounding (minimization): rounding the first `m` modes of any
`p` (`InProductSimplex I p`) yields a Dirac-rounded prefix tuple in `InProductSimplex I` with
objective value `≤ F.eval p`. -/
theorem exists_dirac_prefix_le_eval (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))]
    {p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))} (hp : InProductSimplex I p)
    (m : ℕ) :
    ∃ idx : (k : Fin d) → Fin (I k),
      let q : (k : Fin d) → EuclideanSpace ℝ (Fin (I k)) :=
        fun k ↦ if k.1 < m then diracSimplex (idx k) else p k
      InProductSimplex I q ∧ F.eval q ≤ F.eval p := by
  induction m with
  | zero =>
    refine ⟨fun k ↦ (inferInstance : Nonempty (Fin (I k))).some, ?_⟩
    simpa using hp
  | succ m ih =>
    obtain ⟨idx₀, hq₀, heval₀⟩ := ih
    let q₀ : (k : Fin d) → EuclideanSpace ℝ (Fin (I k)) :=
      fun k ↦ if k.1 < m then diracSimplex (idx₀ k) else p k
    by_cases hm : m < d
    · let k₀ : Fin d := ⟨m, hm⟩
      obtain ⟨i₀, -, hi₀⟩ := F.exists_dirac_update_le_eval q₀ k₀ (hq₀ k₀)
      let idx : (k : Fin d) → Fin (I k) := Function.update idx₀ k₀ i₀
      have hupd : Function.update q₀ k₀ (diracSimplex i₀) =
          fun k ↦ if k.1 < m + 1 then diracSimplex (idx k) else p k := by
        ext k j
        by_cases hk : k = k₀
        · subst hk
          have hlt : (k₀ : ℕ) < m + 1 := Nat.lt_succ_self m
          simp [idx, hlt]
        · have hkval : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext h)
          have hlt_iff : (k : ℕ) < m + 1 ↔ (k : ℕ) < m := by omega
          rw [Function.update_of_ne hk]
          simp [q₀, idx, hk, hlt_iff]
      refine ⟨idx, ?_, ?_⟩
      · simpa only [← hupd] using
          inProductSimplex_update hq₀ k₀ (diracSimplex_mem_stdSimplex i₀)
      · simpa only [← hupd] using hi₀.trans heval₀
    · refine ⟨idx₀, ?_⟩
      have hlt_iff : ∀ k : Fin d, ((k : ℕ) < m + 1 ↔ (k : ℕ) < m) := fun k ↦ by
        have hkd : (k : ℕ) < d := k.2
        omega
      simpa [hlt_iff] using ⟨hq₀, heval₀⟩

/-- Inductive prefix Dirac rounding (maximization): rounding the first `m` modes of any
`p` (`InProductSimplex I p`) yields a Dirac-rounded prefix tuple in `InProductSimplex I` with
objective value `≥ F.eval p`. -/
theorem exists_dirac_prefix_ge_eval (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))]
    {p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))} (hp : InProductSimplex I p)
    (m : ℕ) :
    ∃ idx : (k : Fin d) → Fin (I k),
      let q : (k : Fin d) → EuclideanSpace ℝ (Fin (I k)) :=
        fun k ↦ if k.1 < m then diracSimplex (idx k) else p k
      InProductSimplex I q ∧ F.eval p ≤ F.eval q := by
  induction m with
  | zero =>
    refine ⟨fun k ↦ (inferInstance : Nonempty (Fin (I k))).some, ?_⟩
    simpa using hp
  | succ m ih =>
    obtain ⟨idx₀, hq₀, heval₀⟩ := ih
    let q₀ : (k : Fin d) → EuclideanSpace ℝ (Fin (I k)) :=
      fun k ↦ if k.1 < m then diracSimplex (idx₀ k) else p k
    by_cases hm : m < d
    · let k₀ : Fin d := ⟨m, hm⟩
      obtain ⟨i₀, -, hi₀⟩ := F.exists_eval_le_dirac_update q₀ k₀ (hq₀ k₀)
      let idx : (k : Fin d) → Fin (I k) := Function.update idx₀ k₀ i₀
      have hupd : Function.update q₀ k₀ (diracSimplex i₀) =
          fun k ↦ if k.1 < m + 1 then diracSimplex (idx k) else p k := by
        ext k j
        by_cases hk : k = k₀
        · subst hk
          have hlt : (k₀ : ℕ) < m + 1 := Nat.lt_succ_self m
          simp [idx, hlt]
        · have hkval : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext h)
          have hlt_iff : (k : ℕ) < m + 1 ↔ (k : ℕ) < m := by omega
          rw [Function.update_of_ne hk]
          simp [q₀, idx, hk, hlt_iff]
      refine ⟨idx, ?_, ?_⟩
      · simpa only [← hupd] using
          inProductSimplex_update hq₀ k₀ (diracSimplex_mem_stdSimplex i₀)
      · simpa only [← hupd] using heval₀.trans hi₀
    · refine ⟨idx₀, ?_⟩
      have hlt_iff : ∀ k : Fin d, ((k : ℕ) < m + 1 ↔ (k : ℕ) < m) := fun k ↦ by
        have hkd : (k : ℕ) < d := k.2
        omega
      simpa [hlt_iff] using ⟨hq₀, heval₀⟩

/-- Full mode-by-mode Dirac rounding (minimization): every `p` with `InProductSimplex I p`
bounds from above some discrete tensor entry `F.tensorEntry idx ≤ F.eval p`. -/
theorem exists_dirac_le_eval (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))]
    {p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))} (hp : InProductSimplex I p) :
    ∃ idx : (k : Fin d) → Fin (I k), F.tensorEntry idx ≤ F.eval p := by
  obtain ⟨idx, -, hle⟩ := F.exists_dirac_prefix_le_eval hp d
  have hfun : (fun k : Fin d ↦ if (k : ℕ) < d then diracSimplex (idx k) else p k) =
      fun k : Fin d ↦ diracSimplex (idx k) := by
    ext k j
    simp [k.2]
  rw [hfun, F.eval_diracTuple] at hle
  exact ⟨idx, hle⟩

/-- Full mode-by-mode Dirac rounding (maximization): every `p` with `InProductSimplex I p`
bounds from below some discrete tensor entry `F.eval p ≤ F.tensorEntry idx`. -/
theorem exists_eval_le_dirac (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))]
    {p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))} (hp : InProductSimplex I p) :
    ∃ idx : (k : Fin d) → Fin (I k), F.eval p ≤ F.tensorEntry idx := by
  obtain ⟨idx, -, hle⟩ := F.exists_dirac_prefix_ge_eval hp d
  have hfun : (fun k : Fin d ↦ if (k : ℕ) < d then diracSimplex (idx k) else p k) =
      fun k : Fin d ↦ diracSimplex (idx k) := by
    ext k j
    simp [k.2]
  rw [hfun, F.eval_diracTuple] at hle
  exact ⟨idx, hle⟩

end TensorEntryAndModeRounding

section TightRelaxationEquivalence

variable {d : ℕ} {I : Fin d → ℕ} {R_terms : ℕ}

/-- **Exactness of continuous product-simplex minimization**: a real number `v` is the global
minimum (`IsLeast`) of `F.eval` over `InProductSimplex I` if and only if `v` is the global
minimum of the discrete tensor entries `F.tensorEntry`. -/
theorem isLeast_eval_simplex_iff (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))] (v : ℝ) :
    IsLeast {z : ℝ | ∃ p, InProductSimplex I p ∧ F.eval p = z} v ↔
      IsLeast (Set.range F.tensorEntry) v := by
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hlb⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨idx, hle⟩ := F.exists_dirac_le_eval hp
      have hge : F.eval p ≤ F.tensorEntry idx :=
        hlb ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
          F.eval_diracTuple idx⟩
      exact ⟨idx, le_antisymm hle hge⟩
    · rintro _ ⟨idx, rfl⟩
      exact hlb ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
        F.eval_diracTuple idx⟩
  · rintro ⟨⟨idx, rfl⟩, hlb⟩
    refine ⟨?_, ?_⟩
    · exact ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
        F.eval_diracTuple idx⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨idx', hle⟩ := F.exists_dirac_le_eval hp
      exact (hlb ⟨idx', rfl⟩).trans hle

/-- **Exactness of continuous product-simplex maximization**: a real number `v` is the global
maximum (`IsGreatest`) of `F.eval` over `InProductSimplex I` if and only if `v` is the global
maximum of the discrete tensor entries `F.tensorEntry`. -/
theorem isGreatest_eval_simplex_iff (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))] (v : ℝ) :
    IsGreatest {z : ℝ | ∃ p, InProductSimplex I p ∧ F.eval p = z} v ↔
      IsGreatest (Set.range F.tensorEntry) v := by
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hub⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨idx, hge⟩ := F.exists_eval_le_dirac hp
      have hle : F.tensorEntry idx ≤ F.eval p :=
        hub ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
          F.eval_diracTuple idx⟩
      exact ⟨idx, le_antisymm hle hge⟩
    · rintro _ ⟨idx, rfl⟩
      exact hub ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
        F.eval_diracTuple idx⟩
  · rintro ⟨⟨idx, rfl⟩, hub⟩
    refine ⟨?_, ?_⟩
    · exact ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
        F.eval_diracTuple idx⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨idx', hge⟩ := F.exists_eval_le_dirac hp
      exact hge.trans (hub ⟨idx', rfl⟩)

/-- Existence and Dirac-vertex attainment of the global minimum of `F.eval` over
`InProductSimplex I`. -/
theorem exists_isLeast_eval_simplex (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))] :
    ∃ idx : (k : Fin d) → Fin (I k),
      IsLeast {z : ℝ | ∃ p, InProductSimplex I p ∧ F.eval p = z} (F.tensorEntry idx) ∧
      IsLeast (Set.range F.tensorEntry) (F.tensorEntry idx) := by
  let S : Finset ℝ := Finset.univ.image F.tensorEntry
  have hSne : S.Nonempty := Finset.univ_nonempty.image F.tensorEntry
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S id hSne
  obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hvS
  have hleast : IsLeast (Set.range F.tensorEntry) (F.tensorEntry idx) := by
    refine ⟨⟨idx, rfl⟩, ?_⟩
    rintro _ ⟨idx', rfl⟩
    exact hvmin (F.tensorEntry idx') (Finset.mem_image_of_mem F.tensorEntry (Finset.mem_univ idx'))
  exact ⟨idx, (F.isLeast_eval_simplex_iff (F.tensorEntry idx)).mpr hleast, hleast⟩

/-- Existence and Dirac-vertex attainment of the global maximum of `F.eval` over
`InProductSimplex I`. -/
theorem exists_isGreatest_eval_simplex (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))] :
    ∃ idx : (k : Fin d) → Fin (I k),
      IsGreatest {z : ℝ | ∃ p, InProductSimplex I p ∧ F.eval p = z} (F.tensorEntry idx) ∧
      IsGreatest (Set.range F.tensorEntry) (F.tensorEntry idx) := by
  let S : Finset ℝ := Finset.univ.image F.tensorEntry
  have hSne : S.Nonempty := Finset.univ_nonempty.image F.tensorEntry
  obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S id hSne
  obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hvS
  have hgreat : IsGreatest (Set.range F.tensorEntry) (F.tensorEntry idx) := by
    refine ⟨⟨idx, rfl⟩, ?_⟩
    rintro _ ⟨idx', rfl⟩
    exact hvmax (F.tensorEntry idx') (Finset.mem_image_of_mem F.tensorEntry (Finset.mem_univ idx'))
  exact ⟨idx, (F.isGreatest_eval_simplex_iff (F.tensorEntry idx)).mpr hgreat, hgreat⟩

/-- Any continuous product-simplex minimizer `p` (`InProductSimplex I p`) can be rounded to a
discrete multi-index `idx` achieving the exact same objective value and minimizing
`F.tensorEntry`. -/
theorem exists_dirac_minimizer_of_eval_simplex (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))]
    {p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))} (hp : InProductSimplex I p)
    (hmin : IsLeast {z : ℝ | ∃ q, InProductSimplex I q ∧ F.eval q = z} (F.eval p)) :
    ∃ idx : (k : Fin d) → Fin (I k),
      F.tensorEntry idx = F.eval p ∧
      F.eval (fun k ↦ diracSimplex (idx k)) = F.eval p ∧
      IsLeast (Set.range F.tensorEntry) (F.tensorEntry idx) := by
  obtain ⟨idx, hle⟩ := F.exists_dirac_le_eval hp
  have hge : F.eval p ≤ F.tensorEntry idx :=
    hmin.2 ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
      F.eval_diracTuple idx⟩
  have heq : F.tensorEntry idx = F.eval p := le_antisymm hle hge
  refine ⟨idx, heq, (F.eval_diracTuple idx).trans heq, ?_⟩
  rw [heq]
  exact (F.isLeast_eval_simplex_iff (F.eval p)).mp hmin

/-- Any continuous product-simplex maximizer `p` (`InProductSimplex I p`) can be rounded to a
discrete multi-index `idx` achieving the exact same objective value and maximizing
`F.tensorEntry`. -/
theorem exists_dirac_maximizer_of_eval_simplex (F : MultilinearSimplexForm d I R_terms)
    [∀ k, Nonempty (Fin (I k))]
    {p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))} (hp : InProductSimplex I p)
    (hmax : IsGreatest {z : ℝ | ∃ q, InProductSimplex I q ∧ F.eval q = z} (F.eval p)) :
    ∃ idx : (k : Fin d) → Fin (I k),
      F.tensorEntry idx = F.eval p ∧
      F.eval (fun k ↦ diracSimplex (idx k)) = F.eval p ∧
      IsGreatest (Set.range F.tensorEntry) (F.tensorEntry idx) := by
  obtain ⟨idx, hge⟩ := F.exists_eval_le_dirac hp
  have hle : F.tensorEntry idx ≤ F.eval p :=
    hmax.2 ⟨fun k ↦ diracSimplex (idx k), diracTuple_mem_inProductSimplex idx,
      F.eval_diracTuple idx⟩
  have heq : F.tensorEntry idx = F.eval p := le_antisymm hle hge
  refine ⟨idx, heq, (F.eval_diracTuple idx).trans heq, ?_⟩
  rw [heq]
  exact (F.isGreatest_eval_simplex_iff (F.eval p)).mp hmax

end TightRelaxationEquivalence

section StructuredTensorRelaxations

/-- Polyadic form associated with an order-`d` Tucker / MLSVD decomposition `T` (`0 < d`),
absorbing the core tensor entries into mode `⟨0, hd⟩`. -/
@[expose] noncomputable def ofTucker {d : ℕ} (hd : 0 < d) {I r : Fin d → ℕ}
    (T : Matrix.TuckerDecomp d I r ℝ) :
    MultilinearSimplexForm d I (Fintype.card ((k : Fin d) → Fin (r k))) where
  factors k i t :=
    let α := (Fintype.equivFin ((m : Fin d) → Fin (r m))).symm t
    if k = ⟨0, hd⟩ then T.core α * T.factors k i (α k) else T.factors k i (α k)

theorem ofTucker_def {d : ℕ} (hd : 0 < d) {I r : Fin d → ℕ}
    (T : Matrix.TuckerDecomp d I r ℝ) :
    ofTucker hd T =
      { factors := fun k i t ↦
          let α := (Fintype.equivFin ((m : Fin d) → Fin (r m))).symm t
          if k = ⟨0, hd⟩ then T.core α * T.factors k i (α k) else T.factors k i (α k) } :=
  rfl

@[simp, grind =]
theorem ofTucker_factors {d : ℕ} (hd : 0 < d) {I r : Fin d → ℕ}
    (T : Matrix.TuckerDecomp d I r ℝ) (k : Fin d) (i : Fin (I k))
    (t : Fin (Fintype.card ((m : Fin d) → Fin (r m)))) :
    (ofTucker hd T).factors k i t =
      let α := (Fintype.equivFin ((m : Fin d) → Fin (r m))).symm t
      if k = ⟨0, hd⟩ then T.core α * T.factors k i (α k) else T.factors k i (α k) :=
  rfl

/-- Discrete tensor entries of `ofTucker hd T` match `T.eval` entrywise. -/
theorem ofTucker_tensorEntry {d : ℕ} (hd : 0 < d) {I r : Fin d → ℕ}
    (T : Matrix.TuckerDecomp d I r ℝ) (idx : (k : Fin d) → Fin (I k)) :
    (ofTucker hd T).tensorEntry idx = T.eval idx := by
  rw [tensorEntry_apply, Matrix.TuckerDecomp.eval_apply]
  let e := Fintype.equivFin ((m : Fin d) → Fin (r m))
  refine Fintype.sum_equiv e.symm _ _ fun t ↦ ?_
  dsimp only [e]
  set α := (Fintype.equivFin ((m : Fin d) → Fin (r m))).symm t
  let k₀ : Fin d := ⟨0, hd⟩
  have hprod : (∏ k : Fin d, (ofTucker hd T).factors k (idx k) t) =
      T.core α * ∏ k : Fin d, T.factors k (idx k) (α k) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin d ↦ (ofTucker hd T).factors k (idx k) t) (Finset.mem_univ k₀)]
    have h0 : (ofTucker hd T).factors k₀ (idx k₀) t = T.core α * T.factors k₀ (idx k₀) (α k₀) := by
      rw [ofTucker_factors, ite_eq_left rfl]
    have hrest : (∏ k ∈ Finset.univ.erase k₀, (ofTucker hd T).factors k (idx k) t) =
        ∏ k ∈ Finset.univ.erase k₀, T.factors k (idx k) (α k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [ofTucker_factors, ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [h0, hrest, mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun k : Fin d ↦ T.factors k (idx k) (α k))
        (Finset.mem_univ k₀)]
  simpa [mul_comm] using hprod

/-- Exactness of continuous product-simplex minimization for Tucker / MLSVD decompositions
(`0 < d`). -/
theorem isLeast_eval_ofTucker_iff {d : ℕ} (hd : 0 < d) {I r : Fin d → ℕ}
    [∀ k, Nonempty (Fin (I k))] (T : Matrix.TuckerDecomp d I r ℝ) (v : ℝ) :
    IsLeast {z : ℝ | ∃ p, InProductSimplex I p ∧ (ofTucker hd T).eval p = z} v ↔
      IsLeast (Set.range T.eval) v := by
  rw [(ofTucker hd T).isLeast_eval_simplex_iff v,
    show (ofTucker hd T).tensorEntry = T.eval from funext (ofTucker_tensorEntry hd T)]

/-- Polyadic form associated with an order-`d` Tensor-Train core family
`T : Matrix.TTCore ℝ I r`. -/
@[expose] noncomputable def ofTT {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : Matrix.TTCore ℝ I r) :
    MultilinearSimplexForm d I (Fintype.card ((j : Fin (d + 1)) → Fin (r j))) where
  factors k i t :=
    let α := (Fintype.equivFin ((j : Fin (d + 1)) → Fin (r j))).symm t
    T.core k (α ⟨k.1, Nat.lt_succ_of_lt k.2⟩) i (α ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)

theorem ofTT_def {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : Matrix.TTCore ℝ I r) :
    ofTT T =
      { factors := fun k i t ↦
          let α := (Fintype.equivFin ((j : Fin (d + 1)) → Fin (r j))).symm t
          T.core k (α ⟨k.1, Nat.lt_succ_of_lt k.2⟩) i (α ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) } :=
  rfl

@[simp, grind =]
theorem ofTT_factors {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : Matrix.TTCore ℝ I r) (k : Fin d) (i : Fin (I k))
    (t : Fin (Fintype.card ((j : Fin (d + 1)) → Fin (r j)))) :
    (ofTT T).factors k i t =
      let α := (Fintype.equivFin ((j : Fin (d + 1)) → Fin (r j))).symm t
      T.core k (α ⟨k.1, Nat.lt_succ_of_lt k.2⟩) i (α ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) :=
  rfl

/-- Discrete tensor entries of `ofTT T` match `Matrix.ttReconstruct T` entrywise. -/
theorem ofTT_tensorEntry {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : Matrix.TTCore ℝ I r) (idx : (k : Fin d) → Fin (I k)) :
    (ofTT T).tensorEntry idx = Matrix.ttReconstruct T idx := by
  rw [tensorEntry_apply, Matrix.ttReconstruct_def]
  let e := Fintype.equivFin ((j : Fin (d + 1)) → Fin (r j))
  refine Fintype.sum_equiv e.symm _ _ fun t ↦ ?_
  simp [ofTT_factors, e]

/-- Exactness of continuous product-simplex minimization for Tensor-Train decompositions. -/
theorem isLeast_eval_ofTT_iff {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [∀ k, Nonempty (Fin (I k))] (T : Matrix.TTCore ℝ I r) (v : ℝ) :
    IsLeast {z : ℝ | ∃ p, InProductSimplex I p ∧ (ofTT T).eval p = z} v ↔
      IsLeast (Set.range (Matrix.ttReconstruct T)) v := by
  rw [(ofTT T).isLeast_eval_simplex_iff v,
    show (ofTT T).tensorEntry = Matrix.ttReconstruct T from funext (ofTT_tensorEntry T)]

/-- Polyadic form associated with an order-`d` Tensor Ring core family
`T : PaperLib.Matrix.TRCore ℝ I r`. -/
@[expose] noncomputable def ofTR {d : ℕ} {I r : Fin d → ℕ}
    (T : PaperLib.Matrix.TRCore ℝ I r) :
    MultilinearSimplexForm d I (Fintype.card ((k : Fin d) → Fin (r k))) where
  factors k i t :=
    let α := (Fintype.equivFin ((m : Fin d) → Fin (r m))).symm t
    T.core k (α k) i (α (PaperLib.Matrix.TRCore.nextIdx k))

theorem ofTR_def {d : ℕ} {I r : Fin d → ℕ}
    (T : PaperLib.Matrix.TRCore ℝ I r) :
    ofTR T =
      { factors := fun k i t ↦
          let α := (Fintype.equivFin ((m : Fin d) → Fin (r m))).symm t
          T.core k (α k) i (α (PaperLib.Matrix.TRCore.nextIdx k)) } :=
  rfl

@[simp, grind =]
theorem ofTR_factors {d : ℕ} {I r : Fin d → ℕ}
    (T : PaperLib.Matrix.TRCore ℝ I r) (k : Fin d) (i : Fin (I k))
    (t : Fin (Fintype.card ((m : Fin d) → Fin (r m)))) :
    (ofTR T).factors k i t =
      let α := (Fintype.equivFin ((m : Fin d) → Fin (r m))).symm t
      T.core k (α k) i (α (PaperLib.Matrix.TRCore.nextIdx k)) :=
  rfl

/-- Discrete tensor entries of `ofTR T` match `PaperLib.Matrix.trReconstruct T` entrywise. -/
theorem ofTR_tensorEntry {d : ℕ} {I r : Fin d → ℕ}
    (T : PaperLib.Matrix.TRCore ℝ I r) (idx : (k : Fin d) → Fin (I k)) :
    (ofTR T).tensorEntry idx = PaperLib.Matrix.trReconstruct T idx := by
  rw [tensorEntry_apply, PaperLib.Matrix.trReconstruct_apply]
  let e := Fintype.equivFin ((m : Fin d) → Fin (r m))
  refine Fintype.sum_equiv e.symm _ _ fun t ↦ ?_
  simp [ofTR_factors, e]

/-- Exactness of continuous product-simplex minimization for Tensor Ring decompositions. -/
theorem isLeast_eval_ofTR_iff {d : ℕ} {I r : Fin d → ℕ}
    [∀ k, Nonempty (Fin (I k))] (T : PaperLib.Matrix.TRCore ℝ I r) (v : ℝ) :
    IsLeast {z : ℝ | ∃ p, InProductSimplex I p ∧ (ofTR T).eval p = z} v ↔
      IsLeast (Set.range (PaperLib.Matrix.trReconstruct T)) v := by
  rw [(ofTR T).isLeast_eval_simplex_iff v,
    show (ofTR T).tensorEntry = PaperLib.Matrix.trReconstruct T from funext (ofTR_tensorEntry T)]

end StructuredTensorRelaxations

end MultilinearSimplexForm

section Witness

/-- Concrete `2`-mode rank-`2` form whose tensor entries are `[[-3, 5], [7, 1]]` (`A₀ = I₂`,
`A₁ = [[-3, 7], [5, 1]]`), having global minimum `-3` at `(0, 0)` and interior uniform simplex
value `5 / 2 > -3`. -/
@[expose] def tightRelaxationWitnessForm : MultilinearSimplexForm 2 (fun _ ↦ 2) 2 where
  factors
    | 0 => Matrix.of fun i r : Fin 2 ↦ if i = r then 1 else 0
    | 1 => Matrix.of fun j r : Fin 2 ↦ if r = 0 then (if j = 0 then -3 else 5)
                                      else (if j = 0 then 7 else 1)

theorem tightRelaxationWitnessForm_def :
    tightRelaxationWitnessForm =
      { factors := fun k : Fin 2 ↦ match k with
          | 0 => Matrix.of fun i r : Fin 2 ↦ if i = r then 1 else 0
          | 1 => Matrix.of fun j r : Fin 2 ↦ if r = 0 then (if j = 0 then -3 else 5)
                                            else (if j = 0 then 7 else 1) } :=
  rfl

@[simp, grind =]
theorem tightRelaxationWitnessForm_factors_zero (i r : Fin 2) :
    tightRelaxationWitnessForm.factors 0 i r = if i = r then 1 else 0 :=
  rfl

@[simp, grind =]
theorem tightRelaxationWitnessForm_factors_one (j r : Fin 2) :
    tightRelaxationWitnessForm.factors 1 j r =
      if r = 0 then (if j = 0 then -3 else 5) else (if j = 0 then 7 else 1) :=
  rfl

/-- At the uniform interior simplex point `p k = !₂[1 / 2, 1 / 2]`, `tightRelaxationWitnessForm`
is feasible and evaluates to `5 / 2 > -3`. -/
theorem tightRelaxationWitnessForm_interior_gt_min :
    let p : (k : Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1 / 2, 1 / 2]
    InProductSimplex (fun _ ↦ 2) p ∧ tightRelaxationWitnessForm.eval p = 5 / 2 := by
  intro p
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [mem_stdSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  · simp [MultilinearSimplexForm.eval_apply, Fin.sum_univ_two, Fin.prod_univ_two, p]
    norm_num

/-- Global discrete and continuous simplex minimum `-3` of `tightRelaxationWitnessForm`, attained at
multi-index `(0, 0)`. -/
theorem tightRelaxationWitnessForm_isLeast_simplex :
    IsLeast {z : ℝ | ∃ p, InProductSimplex (fun _ ↦ 2) p ∧ tightRelaxationWitnessForm.eval p = z}
      (-3) := by
  rw [tightRelaxationWitnessForm.isLeast_eval_simplex_iff (-3)]
  refine ⟨⟨fun _ ↦ 0, ?_⟩, ?_⟩
  · simp [MultilinearSimplexForm.tensorEntry_apply, Fin.sum_univ_two, Fin.prod_univ_two]
  · rintro _ ⟨idx, rfl⟩
    simp only [MultilinearSimplexForm.tensorEntry_apply, Fin.sum_univ_two, Fin.prod_univ_two]
    have h0 : idx 0 = 0 ∨ idx 0 = 1 := by omega
    have h1 : idx 1 = 0 ∨ idx 1 = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> simp
    all_goals norm_num

end Witness

end PaperLib.Optimization
