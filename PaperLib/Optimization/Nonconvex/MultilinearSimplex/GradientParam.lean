/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multilinear Simplex Forms, Leave-One-Out Mode Gradients, and Simplex Parametrizations

Multilinear CP-tensor forms `MultilinearSimplexForm d I R_terms` over products of probability
simplices `∏ k : Fin d, stdSimplex (Fin (I k))`, leave-one-out products, mode-wise Euclidean
gradients, zero-safe division-free evaluation, Fréchet differential calculus, smooth/quadratic
simplex parametrizations (`diracSimplex`, `hadamardSimplex`, `amplitudeSimplex`, `softmaxSimplex`,
and `discreteGaussianSimplex`) with exact chain rules, and the order-2 (`d = 2`) joint gradient
Lipschitz bound in terms of `PaperLib.Matrix.maxSingularValue`.

## Main declarations

- `PaperLib.Optimization.MultilinearSimplexForm`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval`, `PaperLib.Optimization.diracSimplex`,
  `PaperLib.Optimization.diracSimplex_mem_stdSimplex`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_diracSimplex`: multilinear CP-form
  evaluation and Dirac vertex embeddings into `Optimization.stdSimplex`.
- `PaperLib.Optimization.MultilinearSimplexForm.leaveOneOutVec`,
  `PaperLib.Optimization.MultilinearSimplexForm.modeGrad`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_eq_sum_modeGrad`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_eq_inner_modeGrad`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_update_eq_inner_modeGrad`,
  `PaperLib.Optimization.MultilinearSimplexForm.leaveOneOutVec_eq_zeroSafe`,
  `PaperLib.Optimization.MultilinearSimplexForm.hasFDerivAt_eval_update`,
  `PaperLib.Optimization.MultilinearSimplexForm.hasFDerivAt_eval`: leave-one-out products, mode-wise
  gradients, zero-safe branch formula, and Fréchet derivatives.
- `PaperLib.Optimization.hadamardSimplex`,
  `PaperLib.Optimization.hadamardSimplex_mem_stdSimplex_iff`,
  `PaperLib.Optimization.hasDerivAt_hadamardSimplex_coord`,
  `PaperLib.Optimization.hasFDerivAt_hadamardSimplex_coord`,
  `PaperLib.Optimization.hasDerivAt_comp_hadamardSimplex_coord`,
  `PaperLib.Optimization.amplitudeSimplex`,
  `PaperLib.Optimization.amplitudeSimplex_mem_stdSimplex_iff`,
  `PaperLib.Optimization.softmaxSimplex`, `PaperLib.Optimization.softmaxSimplex_pos`,
  `PaperLib.Optimization.softmaxSimplex_mem_stdSimplex`,
  `PaperLib.Optimization.hasFDerivAt_softmaxSimplex`,
  `PaperLib.Optimization.hasDerivAt_comp_softmaxSimplex_coord`,
  `PaperLib.Optimization.discreteGaussianPot`, `PaperLib.Optimization.discreteGaussianSimplex`,
  `PaperLib.Optimization.discreteGaussianSimplex_mem_stdSimplex`,
  `PaperLib.Optimization.hasDerivAt_comp_discreteGaussian_mu`,
  `PaperLib.Optimization.hasDerivAt_comp_discreteGaussian_sigma`: Hadamard, complex-amplitude,
  softmax, and discrete-Gaussian simplex parametrizations and chain rules.
- `PaperLib.Optimization.MultilinearSimplexForm.gramMatrixFinTwo`,
  `PaperLib.Optimization.MultilinearSimplexForm.eval_fin_two_eq_inner`,
  `PaperLib.Optimization.MultilinearSimplexForm.modeGrad_fin_two_zero`,
  `PaperLib.Optimization.MultilinearSimplexForm.modeGrad_fin_two_one`,
  `PaperLib.Optimization.MultilinearSimplexForm.norm_modeGrad_fin_two_sub_le`: bilinear Gram matrix
  representation and spectral-norm joint gradient Lipschitz bound for `d = 2`.
- `PaperLib.Optimization.multilinearFormWitness22`: concrete `2`-mode rank-`2` non-vacuity and
  sharpness witness.

## References

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI: 10.1017/CBO9780511804441.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI: 10.1017/CBO9781139020411.
- T. G. Kolda and B. W. Bader, *Tensor Decompositions and Applications*, SIAM Review 51 (2009),
  no. 3, 455–500, DOI: 10.1137/07070111X.
- L. Qi, *Eigenvalues of a real supersymmetric tensor*, J. Symbolic Comput. 40 (2005), no. 6,
  1302–1324, DOI: 10.1016/j.jsc.2005.05.007.
-/

public section

open Filter Set
open scoped Topology Matrix InnerProductSpace
open Optimization (mem_stdSimplex_iff diagCLM diagCLM_apply rankOneCLM rankOneCLM_apply)

namespace PaperLib.Optimization

section FormAndDirac

/-- Multilinear CP-form of order `d`, mode dimensions `I : Fin d → ℕ`, and rank `R_terms`,
represented by factor matrices `factors k : Matrix (Fin (I k)) (Fin R_terms) ℝ`. -/
@[ext]
structure MultilinearSimplexForm (d : ℕ) (I : Fin d → ℕ) (R_terms : ℕ) where
  /-- Mode factor matrices `factors k` of shape `I k × R_terms`. -/
  factors : (k : Fin d) → Matrix (Fin (I k)) (Fin R_terms) ℝ

/-- Dirac vertex vector `e_i ∈ EuclideanSpace ℝ m` with `1` at coordinate `i` and `0` elsewhere. -/
@[expose] noncomputable def diracSimplex {m : Type*} [DecidableEq m] (i : m) :
    EuclideanSpace ℝ m :=
  EuclideanSpace.single i 1

theorem diracSimplex_def {m : Type*} [DecidableEq m] (i : m) :
    diracSimplex i = EuclideanSpace.single i 1 :=
  rfl

@[simp, grind =]
theorem diracSimplex_apply {m : Type*} [DecidableEq m] (i j : m) :
    diracSimplex i j = if j = i then 1 else 0 := by
  simp [diracSimplex]

/-- Every Dirac vertex `diracSimplex i` belongs to `Optimization.stdSimplex m`. -/
theorem diracSimplex_mem_stdSimplex {m : Type*} [Fintype m] [DecidableEq m] (i : m) :
    diracSimplex i ∈ Optimization.stdSimplex m := by
  rw [mem_stdSimplex_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [diracSimplex_apply]
    split_ifs <;> norm_num
  · simp [diracSimplex_apply]

namespace MultilinearSimplexForm

variable {d : ℕ} {I : Fin d → ℕ} {R_terms : ℕ}

/-- Evaluation of a multilinear CP-form `F` on a tuple of mode vectors `p`:
`F.eval p = ∑ r, ∏ k, ∑ i, p k i * F.factors k i r`. -/
@[expose] def eval (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) : ℝ :=
  ∑ r : Fin R_terms, ∏ k : Fin d, ∑ i : Fin (I k), p k i * F.factors k i r

theorem eval_def (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) :
    F.eval p = ∑ r : Fin R_terms, ∏ k : Fin d, ∑ i : Fin (I k), p k i * F.factors k i r :=
  rfl

@[simp, grind =]
theorem eval_apply (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) :
    F.eval p = ∑ r : Fin R_terms, ∏ k : Fin d, ∑ i : Fin (I k), p k i * F.factors k i r :=
  rfl

/-- Evaluating `F` on Dirac vertices `k ↦ diracSimplex (idx k)` recovers the tensor entry
`∑ r, ∏ k, F.factors k (idx k) r`. -/
theorem eval_diracSimplex (F : MultilinearSimplexForm d I R_terms)
    (idx : (k : Fin d) → Fin (I k)) :
    F.eval (fun k ↦ diracSimplex (idx k)) =
      ∑ r : Fin R_terms, ∏ k : Fin d, F.factors k (idx k) r := by
  rw [eval_apply]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  simp [diracSimplex_apply]

end MultilinearSimplexForm

end FormAndDirac

section LeaveOneOutAndModeGrad

namespace MultilinearSimplexForm

variable {d : ℕ} {I : Fin d → ℕ} {R_terms : ℕ}

/-- Leave-one-out product across all modes `m ≠ k` for rank component `r`:
`∏ m ∈ Finset.univ.erase k, ∑ i : Fin (I m), p m i * F.factors m i r`. -/
@[expose] def leaveOneOutVec (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) (r : Fin R_terms) : ℝ :=
  ∏ m ∈ Finset.univ.erase k, ∑ i : Fin (I m), p m i * F.factors m i r

theorem leaveOneOutVec_def (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) (r : Fin R_terms) :
    F.leaveOneOutVec p k r =
      ∏ m ∈ Finset.univ.erase k, ∑ i : Fin (I m), p m i * F.factors m i r :=
  rfl

@[simp, grind =]
theorem leaveOneOutVec_apply (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) (r : Fin R_terms) :
    F.leaveOneOutVec p k r =
      ∏ m ∈ Finset.univ.erase k, ∑ i : Fin (I m), p m i * F.factors m i r :=
  rfl

/-- Mode-`k` Euclidean gradient of `F` at `p`, with `i`-th entry
`∑ r, F.factors k i r * F.leaveOneOutVec p k r`. -/
@[expose] def modeGrad (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) :
    EuclideanSpace ℝ (Fin (I k)) :=
  WithLp.toLp 2 fun i ↦ ∑ r : Fin R_terms, F.factors k i r * F.leaveOneOutVec p k r

theorem modeGrad_def (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) :
    F.modeGrad p k =
      WithLp.toLp 2 fun i ↦ ∑ r : Fin R_terms, F.factors k i r * F.leaveOneOutVec p k r :=
  rfl

@[simp, grind =]
theorem modeGrad_apply (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) (i : Fin (I k)) :
    F.modeGrad p k i = ∑ r : Fin R_terms, F.factors k i r * F.leaveOneOutVec p k r :=
  rfl

private lemma leaveOneOutVec_update (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    (q : EuclideanSpace ℝ (Fin (I k))) (r : Fin R_terms) :
    F.leaveOneOutVec (Function.update p k q) k r = F.leaveOneOutVec p k r := by
  simp only [leaveOneOutVec_apply]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

private lemma modeGrad_update (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    (q : EuclideanSpace ℝ (Fin (I k))) :
    F.modeGrad (Function.update p k q) k = F.modeGrad p k := by
  ext i
  rw [modeGrad_apply, modeGrad_apply]
  simp_rw [F.leaveOneOutVec_update p k q]

/-- Sum form of multilinear contraction along mode `k`:
`F.eval p = ∑ i, p k i * F.modeGrad p k i`. -/
theorem eval_eq_sum_modeGrad (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) :
    F.eval p = ∑ i : Fin (I k), p k i * F.modeGrad p k i := by
  rw [eval_apply]
  have hterm : ∀ r : Fin R_terms,
      (∏ m : Fin d, ∑ i : Fin (I m), p m i * F.factors m i r) =
        ∑ i : Fin (I k), p k i * (F.factors k i r * F.leaveOneOutVec p k r) := fun r ↦ by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun m ↦ ∑ i : Fin (I m), p m i * F.factors m i r) (Finset.mem_univ k),
      ← leaveOneOutVec_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modeGrad_apply, Finset.mul_sum]

/-- Inner-product form of multilinear contraction along mode `k`:
`F.eval p = ⟪p k, F.modeGrad p k⟫_ℝ`. -/
theorem eval_eq_inner_modeGrad (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) :
    F.eval p = ⟪p k, F.modeGrad p k⟫_ℝ := by
  rw [F.eval_eq_sum_modeGrad p k, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Evaluating `F` after updating mode `k` to `q` equals `⟪q, F.modeGrad p k⟫_ℝ`. -/
theorem eval_update_eq_inner_modeGrad (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    (q : EuclideanSpace ℝ (Fin (I k))) :
    F.eval (Function.update p k q) = ⟪q, F.modeGrad p k⟫_ℝ := by
  rw [F.eval_eq_inner_modeGrad (Function.update p k q) k, Function.update_self,
    F.modeGrad_update p k q]

/-- Zero-safe leave-one-out product formula handling zero, one, or multiple vanishing mode
inner products without division-by-zero ambiguity. -/
theorem leaveOneOutVec_eq_zeroSafe (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d) (r : Fin R_terms) :
    let s : Fin d → ℝ := fun m ↦ ∑ i : Fin (I m), p m i * F.factors m i r
    let fullProd : ℝ := ∏ m : Fin d, s m
    let zeroSet : Finset (Fin d) := Finset.univ.filter fun m ↦ s m = 0
    let nzProd : ℝ := ∏ m ∈ Finset.univ.filter fun m ↦ s m ≠ 0, s m
    F.leaveOneOutVec p k r =
      if zeroSet.card = 0 then fullProd / s k
      else if s k = 0 ∧ zeroSet.card = 1 then nzProd
      else 0 := by
  classical
  intro s fullProd zeroSet nzProd
  have hfull : fullProd = s k * F.leaveOneOutVec p k r := by
    rw [leaveOneOutVec_apply]
    exact (Finset.mul_prod_erase Finset.univ s (Finset.mem_univ k)).symm
  split_ifs with h0 h1
  · have hk_ne : s k ≠ 0 := by
      intro hk0
      have hk_mem : k ∈ zeroSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
      have hpos : 0 < zeroSet.card := Finset.card_pos.mpr ⟨k, hk_mem⟩
      omega
    rw [hfull, mul_div_cancel_left₀ _ hk_ne]
  · rcases h1 with ⟨hk0, hcard1⟩
    have hk_mem : k ∈ zeroSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
    obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hcard1
    have hmk : m₀ = k := (Finset.mem_singleton.mp (hm₀ ▸ hk_mem)).symm
    have hzero_eq : zeroSet = {k} := hmk ▸ hm₀
    have hfilt : (Finset.univ.filter fun m ↦ s m ≠ 0) = Finset.univ.erase k := by
      ext m
      have hm_iff : s m = 0 ↔ m = k := by
        simpa [zeroSet] using Finset.ext_iff.mp hzero_eq m
      simp [hm_iff, and_comm]
    rw [leaveOneOutVec_apply]
    dsimp [nzProd]
    rw [hfilt]
  · have hpos : 0 < zeroSet.card := Nat.pos_of_ne_zero h0
    obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hpos
    have hm₀_zero : s m₀ = 0 := (Finset.mem_filter.mp hm₀).2
    by_cases hk0 : s k = 0
    · have hk_mem : k ∈ zeroSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
      have hcard_ne1 : zeroSet.card ≠ 1 := fun hc ↦ h1 ⟨hk0, hc⟩
      have hcard_gt1 : 1 < zeroSet.card := by
        have h1le : 1 ≤ zeroSet.card := Finset.one_le_card.mpr ⟨k, hk_mem⟩
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_gt1
      by_cases hak : a = k
      · have hbk : b ≠ k := fun h ↦ hab (hak.trans h.symm)
        have hb_zero : s b = 0 := (Finset.mem_filter.mp hb).2
        rw [leaveOneOutVec_apply]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ b⟩) hb_zero
      · have ha_zero : s a = 0 := (Finset.mem_filter.mp ha).2
        rw [leaveOneOutVec_apply]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hak, Finset.mem_univ a⟩) ha_zero
    · have hm₀k : m₀ ≠ k := fun h ↦ hk0 (h ▸ hm₀_zero)
      rw [leaveOneOutVec_apply]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm₀k, Finset.mem_univ m₀⟩) hm₀_zero

/-- Fréchet derivative of the single-mode slice `x ↦ F.eval (Function.update p k x)` at `q`. -/
theorem hasFDerivAt_eval_update (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) (k : Fin d)
    (q : EuclideanSpace ℝ (Fin (I k))) :
    HasFDerivAt (fun x ↦ F.eval (Function.update p k x))
      (innerSL ℝ (F.modeGrad p k)) q := by
  have hfun : (fun x ↦ F.eval (Function.update p k x)) =
      ⇑(innerSL ℝ (F.modeGrad p k)) := by
    ext x
    rw [F.eval_update_eq_inner_modeGrad, innerSL_apply_apply, real_inner_comm]
  rw [hfun]
  exact (innerSL ℝ (F.modeGrad p k)).hasFDerivAt

/-- Joint Fréchet derivative of `F.eval` on `(k : Fin d) → EuclideanSpace ℝ (Fin (I k))` at `p`. -/
theorem hasFDerivAt_eval (F : MultilinearSimplexForm d I R_terms)
    (p : (k : Fin d) → EuclideanSpace ℝ (Fin (I k))) :
    HasFDerivAt F.eval
      (∑ k : Fin d, (innerSL ℝ (F.modeGrad p k)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun m : Fin d ↦ EuclideanSpace ℝ (Fin (I m))) k)) p := by
  let E := (k : Fin d) → EuclideanSpace ℝ (Fin (I k))
  let factorCLM : Fin R_terms → (m : Fin d) → E →L[ℝ] ℝ := fun r m ↦
    (innerSL ℝ (WithLp.toLp 2 fun i : Fin (I m) ↦ F.factors m i r)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k : Fin d ↦ EuclideanSpace ℝ (Fin (I k))) m)
  have hfactor : ∀ (r : Fin R_terms) (m : Fin d) (q : E),
      factorCLM r m q = ∑ i : Fin (I m), q m i * F.factors m i r := by
    intro r m q
    simp only [factorCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  have hterm : ∀ r ∈ (Finset.univ : Finset (Fin R_terms)),
      HasFDerivAt (fun q : E ↦ ∏ m : Fin d, factorCLM r m q)
        (∑ m : Fin d, F.leaveOneOutVec p m r • factorCLM r m) p := by
    intro r _
    have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
      (fun m _ ↦ (factorCLM r m).hasFDerivAt (x := p))
    refine hprod.congr_fderiv ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
  have hsum := HasFDerivAt.fun_sum hterm
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
  · simp_rw [eval_apply, hfactor]
  · ext v
    simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [hfactor]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinner : ∑ i : Fin (I m), v m i * F.modeGrad p m i =
        ∑ r : Fin R_terms, F.leaveOneOutVec p m r * ∑ i : Fin (I m), v m i * F.factors m i r := by
      simp_rw [modeGrad_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    exact hinner.symm

end MultilinearSimplexForm

end LeaveOneOutAndModeGrad

section SimplexParametrizations

private noncomputable def curvePiLpCLM {m : Type*} (v' : m → ℝ) :
    ℝ →L[ℝ] EuclideanSpace ℝ m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j : m ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' j)

private lemma curvePiLpCLM_apply {m : Type*} (v' : m → ℝ) (u : ℝ) (j : m) :
    curvePiLpCLM v' u j = u * v' j :=
  rfl

private lemma hasFDerivAt_piLp_curve {m : Type*} [Finite m]
    {γ : ℝ → EuclideanSpace ℝ m} (v' : m → ℝ) {t₀ : ℝ}
    (h : ∀ j : m, HasDerivAt (fun t : ℝ ↦ γ t j) (v' j) t₀) :
    HasFDerivAt γ (curvePiLpCLM v') t₀ := by
  have := Fintype.ofFinite m
  have hpi : HasFDerivAt (fun t : ℝ ↦ fun j : m ↦ γ t j)
      (ContinuousLinearMap.pi fun j : m ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' j)) t₀ := by
    rw [hasFDerivAt_pi']
    intro j
    exact (h j).hasFDerivAt
  exact (PiLp.hasFDerivAt_toLp 2 (fun j : m ↦ γ t₀ j)).comp t₀ hpi

section HadamardAndAmplitude

variable {m : Type*}

/-- Hadamard square simplex parametrization `s ↦ (s_i ^ 2)_i` on `EuclideanSpace ℝ m`. -/
@[expose] def hadamardSimplex (s : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ (s i) ^ 2

theorem hadamardSimplex_def (s : EuclideanSpace ℝ m) :
    hadamardSimplex s = WithLp.toLp 2 fun i ↦ (s i) ^ 2 :=
  rfl

@[simp, grind =]
theorem hadamardSimplex_apply (s : EuclideanSpace ℝ m) (i : m) :
    hadamardSimplex s i = (s i) ^ 2 :=
  rfl

/-- The coordinate sum of `hadamardSimplex s` equals `‖s‖ ^ 2`. -/
theorem sum_hadamardSimplex_eq_norm_sq [Fintype m] (s : EuclideanSpace ℝ m) :
    ∑ i, hadamardSimplex s i = ‖s‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- `hadamardSimplex s` lies in `Optimization.stdSimplex m` if and only if `‖s‖ = 1`. -/
theorem hadamardSimplex_mem_stdSimplex_iff [Fintype m] (s : EuclideanSpace ℝ m) :
    hadamardSimplex s ∈ Optimization.stdSimplex m ↔ ‖s‖ = 1 := by
  rw [mem_stdSimplex_iff, sum_hadamardSimplex_eq_norm_sq]
  have hnn : ∀ i, 0 ≤ hadamardSimplex s i := fun i ↦ sq_nonneg (s i)
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hnn, by rw [h, one_pow]⟩⟩
  nlinarith [norm_nonneg s]

/-- Coordinate-wise scalar derivative of `hadamardSimplex` along coordinate `i` at `s i`. -/
theorem hasDerivAt_hadamardSimplex_coord [DecidableEq m]
    (s : EuclideanSpace ℝ m) (i j : m) :
    HasDerivAt (fun t : ℝ ↦ hadamardSimplex (WithLp.toLp 2 (Function.update s i t)) j)
      (if j = i then 2 * s i else 0) (s i) := by
  by_cases hj : j = i
  · subst hj
    have hfun : (fun t : ℝ ↦ hadamardSimplex (WithLp.toLp 2 (Function.update s j t)) j) =
        fun t : ℝ ↦ t ^ 2 := by
      ext t
      simp
    rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact (hasDerivAt_pow 2 (s j)).congr_deriv (by ring)
  · have hfun : (fun t : ℝ ↦ hadamardSimplex (WithLp.toLp 2 (Function.update s i t)) j) =
        fun _ : ℝ ↦ (s j) ^ 2 := by
      ext t
      simp [hj]
    rw [hfun, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    exact hasDerivAt_const (s i) ((s j) ^ 2)

/-- Curve Fréchet derivative of `t ↦ hadamardSimplex (WithLp.toLp 2 (Function.update s i t))`
at `s i`. -/
theorem hasFDerivAt_hadamardSimplex_coord [Finite m] [DecidableEq m]
    (s : EuclideanSpace ℝ m) (i : m) :
    HasFDerivAt (fun t : ℝ ↦ hadamardSimplex (WithLp.toLp 2 (Function.update s i t)))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun j : m ↦
          ContinuousLinearMap.toSpanSingleton ℝ (if j = i then 2 * s i else 0)) (s i) :=
  hasFDerivAt_piLp_curve (fun j : m ↦ if j = i then 2 * s i else 0)
    fun j ↦ hasDerivAt_hadamardSimplex_coord s i j

/-- Chain rule for `φ ∘ hadamardSimplex` along coordinate `s i`: the derivative equals
`2 * s i * g i` where `g` is the gradient of `φ` at `hadamardSimplex s`. -/
theorem hasDerivAt_comp_hadamardSimplex_coord [Fintype m] [DecidableEq m]
    {φ : EuclideanSpace ℝ m → ℝ} {g : EuclideanSpace ℝ m}
    (s : EuclideanSpace ℝ m) (i : m)
    (hφ : HasFDerivAt φ (innerSL ℝ g) (hadamardSimplex s)) :
    HasDerivAt (fun t : ℝ ↦ φ (hadamardSimplex (WithLp.toLp 2 (Function.update s i t))))
      (2 * s i * g i) (s i) := by
  have hs0 : hadamardSimplex (WithLp.toLp 2 (Function.update s i (s i))) = hadamardSimplex s := by
    ext j
    simp
  have hφ' : HasFDerivAt φ (innerSL ℝ g)
      (hadamardSimplex (WithLp.toLp 2 (Function.update s i (s i)))) := by
    rwa [hs0]
  have hcomp := (hφ'.comp (s i) (hasFDerivAt_hadamardSimplex_coord s i)).hasDerivAt
  refine hcomp.congr_deriv ?_
  change (innerSL ℝ g ∘L curvePiLpCLM (fun j : m ↦ if j = i then 2 * s i else 0)) 1 =
    2 * s i * g i
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply]
  have hterm : ∀ j : m,
      ⟪g j, curvePiLpCLM (fun j : m ↦ if j = i then 2 * s i else 0) 1 j⟫_ℝ =
        if j = i then 2 * s i * g i else 0 := by
    intro j
    rw [curvePiLpCLM_apply]
    by_cases hj : j = i
    · subst hj; simp [mul_comm]
    · simp [hj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Complex amplitude-squared simplex parametrization `s ↦ (‖s_i‖ ^ 2)_i`. -/
@[expose] noncomputable def amplitudeSimplex (s : EuclideanSpace ℂ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ ‖s i‖ ^ 2

theorem amplitudeSimplex_def (s : EuclideanSpace ℂ m) :
    amplitudeSimplex s = WithLp.toLp 2 fun i ↦ ‖s i‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem amplitudeSimplex_apply (s : EuclideanSpace ℂ m) (i : m) :
    amplitudeSimplex s i = ‖s i‖ ^ 2 :=
  rfl

/-- The coordinate sum of `amplitudeSimplex s` equals `‖s‖ ^ 2`. -/
theorem sum_amplitudeSimplex_eq_norm_sq [Fintype m] (s : EuclideanSpace ℂ m) :
    ∑ i, amplitudeSimplex s i = ‖s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- `amplitudeSimplex s` lies in `Optimization.stdSimplex m` if and only if `‖s‖ = 1`. -/
theorem amplitudeSimplex_mem_stdSimplex_iff [Fintype m] (s : EuclideanSpace ℂ m) :
    amplitudeSimplex s ∈ Optimization.stdSimplex m ↔ ‖s‖ = 1 := by
  rw [mem_stdSimplex_iff, sum_amplitudeSimplex_eq_norm_sq]
  have hnn : ∀ i, 0 ≤ amplitudeSimplex s i := fun i ↦ sq_nonneg ‖s i‖
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hnn, by rw [h, one_pow]⟩⟩
  nlinarith [norm_nonneg s]

end HadamardAndAmplitude

section SoftmaxAndDiscreteGaussian

variable {m : Type*}

/-- Softmax map `v ↦ (exp (v_i) / ∑ j, exp (v_j))_i` on `EuclideanSpace ℝ m`. -/
@[expose] noncomputable def softmaxSimplex [Fintype m] (v : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ Real.exp (v i) / ∑ j, Real.exp (v j)

theorem softmaxSimplex_def [Fintype m] (v : EuclideanSpace ℝ m) :
    softmaxSimplex v = WithLp.toLp 2 fun i ↦ Real.exp (v i) / ∑ j, Real.exp (v j) :=
  rfl

@[simp, grind =]
theorem softmaxSimplex_apply [Fintype m] (v : EuclideanSpace ℝ m) (i : m) :
    softmaxSimplex v i = Real.exp (v i) / ∑ j, Real.exp (v j) :=
  rfl

/-- Every coordinate of `softmaxSimplex v` is strictly positive. -/
theorem softmaxSimplex_pos [Fintype m] (v : EuclideanSpace ℝ m) (i : m) :
    0 < softmaxSimplex v i := by
  rw [softmaxSimplex_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

/-- For nonempty `m`, `softmaxSimplex v` belongs to `Optimization.stdSimplex m`. -/
theorem softmaxSimplex_mem_stdSimplex [Fintype m] [Nonempty m] (v : EuclideanSpace ℝ m) :
    softmaxSimplex v ∈ Optimization.stdSimplex m := by
  rw [mem_stdSimplex_iff]
  refine ⟨fun i ↦ (softmaxSimplex_pos v i).le, ?_⟩
  simp only [softmaxSimplex_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Full Fréchet derivative `diagCLM p - rankOneCLM p p` of `softmaxSimplex` at `v`, where
`p = softmaxSimplex v`. -/
theorem hasFDerivAt_softmaxSimplex [Fintype m] (v : EuclideanSpace ℝ m) :
    HasFDerivAt softmaxSimplex
      (diagCLM (fun i ↦ softmaxSimplex v i) -
        rankOneCLM (softmaxSimplex v) (softmaxSimplex v)) v := by
  let p := softmaxSimplex v
  let L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
    diagCLM (fun i ↦ p i) - rankOneCLM p p
  let Z : EuclideanSpace ℝ m → ℝ := fun w ↦ ∑ j, Real.exp (w j)
  have hexp : ∀ j : m, HasFDerivAt (fun w : EuclideanSpace ℝ m ↦ Real.exp (w j))
      (Real.exp (v j) • PiLp.proj 2 (fun _ : m ↦ ℝ) j) v := fun j ↦
    (PiLp.hasFDerivAt_apply 2 v j).exp
  have hZ : HasFDerivAt Z (∑ j : m, Real.exp (v j) • PiLp.proj 2 (fun _ : m ↦ ℝ) j) v :=
    HasFDerivAt.fun_sum fun j _ ↦ hexp j
  have hcoord : ∀ i : m, HasFDerivAt (fun w : EuclideanSpace ℝ m ↦ softmaxSimplex w i)
      (PiLp.proj 2 (fun _ : m ↦ ℝ) i ∘L L) v := by
    intro i
    have hZ_ne : Z v ≠ 0 :=
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'
    have hinv : HasFDerivAt (fun w : EuclideanSpace ℝ m ↦ (Z w)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(Z v ^ 2)⁻¹)).comp
          (∑ j : m, Real.exp (v j) • PiLp.proj 2 (fun _ : m ↦ ℝ) j)) v :=
      (hasFDerivAt_inv hZ_ne).comp v hZ
    have hmul := (hexp i).mul hinv
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · simp [softmaxSimplex_apply, Z, div_eq_mul_inv]
    · ext u
      dsimp only [L, p, Z]
      simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, sum_apply,
        sub_apply, PiLp.sub_apply, diagCLM_apply, rankOneCLM_apply, PiLp.smul_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, softmaxSimplex_apply]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      have h1 :
          (∑ x : m, Real.exp (v i) * (Real.exp (v x) * u x * -((∑ j, Real.exp (v j)) ^ 2)⁻¹)) =
          -(∑ x : m, (Real.exp (v x) / ∑ j, Real.exp (v j)) * u x *
            (Real.exp (v i) / ∑ j, Real.exp (v j))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        field_simp [hZ_ne]
      have h2 : (∑ j, Real.exp (v j))⁻¹ * (Real.exp (v i) * u i) =
          (Real.exp (v i) / ∑ j, Real.exp (v j)) * u i := by
        field_simp [hZ_ne]
      rw [h1, h2, add_comm, ← sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
  have hpi : HasFDerivAt (fun w : EuclideanSpace ℝ m ↦ fun i : m ↦ softmaxSimplex w i)
      (ContinuousLinearMap.pi fun i : m ↦ PiLp.proj 2 (fun _ : m ↦ ℝ) i ∘L L) v :=
    hasFDerivAt_pi'.mpr hcoord
  have hcomp := (PiLp.hasFDerivAt_toLp 2 (fun i : m ↦ softmaxSimplex v i)).comp v hpi
  refine hcomp.congr_fderiv ?_
  ext u i
  rfl

private lemma hasDerivAt_comp_softmaxSimplex_curve [Fintype m]
    {γ : ℝ → EuclideanSpace ℝ m} (v' : m → ℝ) {t₀ : ℝ}
    {φ : EuclideanSpace ℝ m → ℝ} {g : EuclideanSpace ℝ m}
    (hγ : ∀ j : m, HasDerivAt (fun t : ℝ ↦ γ t j) (v' j) t₀)
    (hφ : HasFDerivAt φ (innerSL ℝ g) (softmaxSimplex (γ t₀))) :
    HasDerivAt (fun t : ℝ ↦ φ (softmaxSimplex (γ t)))
      (∑ i, softmaxSimplex (γ t₀) i * v' i * (g i - ⟪softmaxSimplex (γ t₀), g⟫_ℝ)) t₀ := by
  have hsoft : HasFDerivAt (fun t : ℝ ↦ softmaxSimplex (γ t))
      ((diagCLM (fun i ↦ softmaxSimplex (γ t₀) i) -
        rankOneCLM (softmaxSimplex (γ t₀)) (softmaxSimplex (γ t₀))) ∘L curvePiLpCLM v') t₀ :=
    (hasFDerivAt_softmaxSimplex (γ t₀)).comp t₀ (hasFDerivAt_piLp_curve v' hγ)
  have hcomp := (hφ.comp t₀ hsoft).hasDerivAt
  refine hcomp.congr_deriv ?_
  let p := softmaxSimplex (γ t₀)
  change (innerSL ℝ g ∘L ((diagCLM (fun i ↦ p i) - rankOneCLM p p) ∘L curvePiLpCLM v')) 1 =
    ∑ i, p i * v' i * (g i - ⟪p, g⟫_ℝ)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, sub_apply, PiLp.sub_apply,
    diagCLM_apply, rankOneCLM_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, curvePiLpCLM_apply, one_mul]
  calc ∑ i, (p i * v' i - (∑ j, v' j * p j) * p i) * g i
      = (∑ i, p i * v' i * g i) - ∑ i, (∑ j, v' j * p j) * p i * g i := by
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib]
    _ = (∑ i, p i * v' i * g i) - (∑ i, p i * v' i) * (∑ j, g j * p j) := by
          congr 1
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ i, p i * v' i * (g i - ∑ j, g j * p j) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- Coordinate-wise chain rule for `φ ∘ softmaxSimplex` wrt logit `v i`:
the derivative equals `p i * (g i - ⟪p, g⟫_ℝ)` where `p = softmaxSimplex v` and `g` is the
gradient of `φ` at `p`. -/
theorem hasDerivAt_comp_softmaxSimplex_coord [Fintype m] [DecidableEq m]
    {φ : EuclideanSpace ℝ m → ℝ} {g : EuclideanSpace ℝ m}
    (v : EuclideanSpace ℝ m) (i : m)
    (hφ : HasFDerivAt φ (innerSL ℝ g) (softmaxSimplex v)) :
    HasDerivAt (fun t : ℝ ↦ φ (softmaxSimplex (WithLp.toLp 2 (Function.update v i t))))
      (softmaxSimplex v i * (g i - ⟪softmaxSimplex v, g⟫_ℝ)) (v i) := by
  let γ : ℝ → EuclideanSpace ℝ m := fun t ↦ WithLp.toLp 2 (Function.update v i t)
  have hγ : ∀ j : m, HasDerivAt (fun t : ℝ ↦ γ t j) (if j = i then 1 else 0) (v i) := by
    intro j
    by_cases hj : j = i
    · subst hj
      have hfun : (fun t : ℝ ↦ γ t j) = id := by
        ext t
        simp [γ]
      rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact hasDerivAt_id (v j)
    · have hfun : (fun t : ℝ ↦ γ t j) = fun _ : ℝ ↦ v j := by
        ext t
        simp [γ, hj]
      rw [hfun, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      exact hasDerivAt_const (v i) (v j)
  have hsv : γ (v i) = v := by
    ext j
    simp [γ]
  have hφ' : HasFDerivAt φ (innerSL ℝ g) (softmaxSimplex (γ (v i))) := by rwa [hsv]
  have hcurve := hasDerivAt_comp_softmaxSimplex_curve (fun j : m ↦ if j = i then (1 : ℝ) else 0)
    hγ hφ'
  rw [hsv] at hcurve
  refine hcurve.congr_deriv ?_
  have hterm : ∀ j : m,
      softmaxSimplex v j * (if j = i then (1 : ℝ) else 0) * (g j - ⟪softmaxSimplex v, g⟫_ℝ) =
        if j = i then softmaxSimplex v i * (g i - ⟪softmaxSimplex v, g⟫_ℝ) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Discrete Gaussian log-potential `i ↦ -((coord i - μ) / σ) ^ 2`. -/
@[expose] noncomputable def discreteGaussianPot (coord : m → ℝ) (μ σ : ℝ) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ -((coord i - μ) / σ) ^ 2

theorem discreteGaussianPot_def (coord : m → ℝ) (μ σ : ℝ) :
    discreteGaussianPot coord μ σ = WithLp.toLp 2 fun i ↦ -((coord i - μ) / σ) ^ 2 :=
  rfl

@[simp, grind =]
theorem discreteGaussianPot_apply (coord : m → ℝ) (μ σ : ℝ) (i : m) :
    discreteGaussianPot coord μ σ i = -((coord i - μ) / σ) ^ 2 :=
  rfl

/-- Discrete Gaussian simplex parametrization `softmaxSimplex (discreteGaussianPot coord μ σ)`. -/
@[expose] noncomputable def discreteGaussianSimplex [Fintype m] (coord : m → ℝ) (μ σ : ℝ) :
    EuclideanSpace ℝ m :=
  softmaxSimplex (discreteGaussianPot coord μ σ)

theorem discreteGaussianSimplex_def [Fintype m] (coord : m → ℝ) (μ σ : ℝ) :
    discreteGaussianSimplex coord μ σ = softmaxSimplex (discreteGaussianPot coord μ σ) :=
  rfl

@[simp, grind =]
theorem discreteGaussianSimplex_apply [Fintype m] (coord : m → ℝ) (μ σ : ℝ) (i : m) :
    discreteGaussianSimplex coord μ σ i =
      (Real.exp (((coord i - μ) / σ) ^ 2))⁻¹ /
        ∑ j, (Real.exp (((coord j - μ) / σ) ^ 2))⁻¹ := by
  simp [discreteGaussianSimplex, softmaxSimplex_apply, Real.exp_neg]

/-- For nonempty `m`, `discreteGaussianSimplex coord μ σ` belongs to `Optimization.stdSimplex m`. -/
theorem discreteGaussianSimplex_mem_stdSimplex [Fintype m] [Nonempty m]
    (coord : m → ℝ) (μ σ : ℝ) :
    discreteGaussianSimplex coord μ σ ∈ Optimization.stdSimplex m :=
  softmaxSimplex_mem_stdSimplex _

/-- Chain rule wrt location parameter `μ` for `φ (discreteGaussianSimplex coord μ σ)` (`σ ≠ 0`). -/
theorem hasDerivAt_comp_discreteGaussian_mu [Fintype m]
    {φ : EuclideanSpace ℝ m → ℝ} {g : EuclideanSpace ℝ m}
    (coord : m → ℝ) (μ σ : ℝ) (hσ : σ ≠ 0)
    (hφ : HasFDerivAt φ (innerSL ℝ g) (discreteGaussianSimplex coord μ σ)) :
    HasDerivAt (fun t : ℝ ↦ φ (discreteGaussianSimplex coord t σ))
      ((2 / σ ^ 2) * ∑ i, discreteGaussianSimplex coord μ σ i *
        (coord i - μ) * (g i - ⟪discreteGaussianSimplex coord μ σ, g⟫_ℝ)) μ := by
  have hpot : ∀ i : m, HasDerivAt (fun t : ℝ ↦ discreteGaussianPot coord t σ i)
      (2 * (coord i - μ) / σ ^ 2) μ := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ ↦ (coord i - t) / σ) (-1 / σ) μ := by
      simpa using ((hasDerivAt_id μ).const_sub (coord i)).div_const σ
    have h2 : HasDerivAt (fun t : ℝ ↦ -((coord i - t) / σ) ^ 2)
        (-(2 * ((coord i - μ) / σ) * (-1 / σ))) μ :=
      ((h1.fun_pow 2).fun_neg).congr_deriv (by ring)
    refine h2.congr_deriv ?_
    change -(2 * ((coord i - μ) / σ) * (-1 / σ)) = 2 * (coord i - μ) / σ ^ 2
    field_simp [hσ]
  have hcurve := hasDerivAt_comp_softmaxSimplex_curve
    (fun i : m ↦ 2 * (coord i - μ) / σ ^ 2) hpot hφ
  refine hcurve.congr_deriv ?_
  change (∑ i, discreteGaussianSimplex coord μ σ i * (2 * (coord i - μ) / σ ^ 2) *
      (g i - ⟪discreteGaussianSimplex coord μ σ, g⟫_ℝ)) =
    (2 / σ ^ 2) * ∑ i, discreteGaussianSimplex coord μ σ i *
      (coord i - μ) * (g i - ⟪discreteGaussianSimplex coord μ σ, g⟫_ℝ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Chain rule wrt scale parameter `σ` for `φ (discreteGaussianSimplex coord μ σ)` (`σ ≠ 0`). -/
theorem hasDerivAt_comp_discreteGaussian_sigma [Fintype m]
    {φ : EuclideanSpace ℝ m → ℝ} {g : EuclideanSpace ℝ m}
    (coord : m → ℝ) (μ σ : ℝ) (hσ : σ ≠ 0)
    (hφ : HasFDerivAt φ (innerSL ℝ g) (discreteGaussianSimplex coord μ σ)) :
    HasDerivAt (fun s : ℝ ↦ φ (discreteGaussianSimplex coord μ s))
      ((2 / σ ^ 3) * ∑ i, discreteGaussianSimplex coord μ σ i *
        (coord i - μ) ^ 2 * (g i - ⟪discreteGaussianSimplex coord μ σ, g⟫_ℝ)) σ := by
  have hpot : ∀ i : m, HasDerivAt (fun s : ℝ ↦ discreteGaussianPot coord μ s i)
      (2 * (coord i - μ) ^ 2 / σ ^ 3) σ := by
    intro i
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(σ ^ 2)⁻¹) σ := hasDerivAt_inv hσ
    have hdiv : HasDerivAt (fun s : ℝ ↦ (coord i - μ) / s) ((coord i - μ) * -(σ ^ 2)⁻¹) σ := by
      simpa [div_eq_mul_inv] using hinv.const_mul (coord i - μ)
    have hsq : HasDerivAt (fun s : ℝ ↦ -((coord i - μ) / s) ^ 2)
        (-(2 * ((coord i - μ) / σ) * ((coord i - μ) * -(σ ^ 2)⁻¹))) σ :=
      ((hdiv.fun_pow 2).fun_neg).congr_deriv (by ring)
    refine hsq.congr_deriv ?_
    change -(2 * ((coord i - μ) / σ) * ((coord i - μ) * -(σ ^ 2)⁻¹)) =
      2 * (coord i - μ) ^ 2 / σ ^ 3
    field_simp [hσ]
  have hcurve := hasDerivAt_comp_softmaxSimplex_curve
    (fun i : m ↦ 2 * (coord i - μ) ^ 2 / σ ^ 3) hpot hφ
  refine hcurve.congr_deriv ?_
  change (∑ i, discreteGaussianSimplex coord μ σ i * (2 * (coord i - μ) ^ 2 / σ ^ 3) *
      (g i - ⟪discreteGaussianSimplex coord μ σ, g⟫_ℝ)) =
    (2 / σ ^ 3) * ∑ i, discreteGaussianSimplex coord μ σ i *
      (coord i - μ) ^ 2 * (g i - ⟪discreteGaussianSimplex coord μ σ, g⟫_ℝ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end SoftmaxAndDiscreteGaussian

end SimplexParametrizations

section OrderTwoLipschitz

namespace MultilinearSimplexForm

variable {I : Fin 2 → ℕ} {R_terms : ℕ}

/-- Bilinear Gram matrix `F.factors 0 * (F.factors 1)ᵀ` for an order-`2` form `F`. -/
@[expose] def gramMatrixFinTwo (F : MultilinearSimplexForm 2 I R_terms) :
    Matrix (Fin (I 0)) (Fin (I 1)) ℝ :=
  F.factors 0 * (F.factors 1)ᵀ

theorem gramMatrixFinTwo_def (F : MultilinearSimplexForm 2 I R_terms) :
    F.gramMatrixFinTwo = F.factors 0 * (F.factors 1)ᵀ :=
  rfl

@[simp, grind =]
theorem gramMatrixFinTwo_apply (F : MultilinearSimplexForm 2 I R_terms)
    (i : Fin (I 0)) (j : Fin (I 1)) :
    F.gramMatrixFinTwo i j = ∑ r : Fin R_terms, F.factors 0 i r * F.factors 1 j r := by
  simp [gramMatrixFinTwo, Matrix.mul_apply]

/-- Mode-`0` gradient of an order-`2` form equals `F.gramMatrixFinTwo.toEuclideanLin (p 1)`. -/
theorem modeGrad_fin_two_zero (F : MultilinearSimplexForm 2 I R_terms)
    (p : (k : Fin 2) → EuclideanSpace ℝ (Fin (I k))) :
    F.modeGrad p 0 = F.gramMatrixFinTwo.toEuclideanLin (p 1) := by
  ext i
  have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  simp only [modeGrad_apply, leaveOneOutVec_apply, herase, Finset.prod_singleton]
  change (∑ r : Fin R_terms, F.factors 0 i r * ∑ j : Fin (I 1), p 1 j * F.factors 1 j r) =
    ∑ j : Fin (I 1), F.gramMatrixFinTwo i j * p 1 j
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gramMatrixFinTwo_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Mode-`1` gradient of an order-`2` form equals `F.gramMatrixFinTwoᵀ.toEuclideanLin (p 0)`. -/
theorem modeGrad_fin_two_one (F : MultilinearSimplexForm 2 I R_terms)
    (p : (k : Fin 2) → EuclideanSpace ℝ (Fin (I k))) :
    F.modeGrad p 1 = F.gramMatrixFinTwoᵀ.toEuclideanLin (p 0) := by
  ext j
  have herase : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  simp only [modeGrad_apply, leaveOneOutVec_apply, herase, Finset.prod_singleton]
  change (∑ r : Fin R_terms, F.factors 1 j r * ∑ i : Fin (I 0), p 0 i * F.factors 0 i r) =
    ∑ i : Fin (I 0), F.gramMatrixFinTwoᵀ j i * p 0 i
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, gramMatrixFinTwo_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Order-`2` evaluation equals the bilinear inner product
`⟪p 0, F.gramMatrixFinTwo.toEuclideanLin (p 1)⟫_ℝ`. -/
theorem eval_fin_two_eq_inner (F : MultilinearSimplexForm 2 I R_terms)
    (p : (k : Fin 2) → EuclideanSpace ℝ (Fin (I k))) :
    F.eval p = ⟪p 0, F.gramMatrixFinTwo.toEuclideanLin (p 1)⟫_ℝ := by
  rw [F.eval_eq_inner_modeGrad p 0, F.modeGrad_fin_two_zero p]

/-- Joint gradient Lipschitz bound for order-`2` multilinear forms in terms of the spectral norm
`PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo`:
`‖F.modeGrad p 0 - F.modeGrad q 0‖ ^ 2 + ‖F.modeGrad p 1 - F.modeGrad q 1‖ ^ 2 ≤
  PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 *
    (‖p 0 - q 0‖ ^ 2 + ‖p 1 - q 1‖ ^ 2)`. -/
theorem norm_modeGrad_fin_two_sub_le (F : MultilinearSimplexForm 2 I R_terms)
    (p q : (k : Fin 2) → EuclideanSpace ℝ (Fin (I k))) :
    ‖F.modeGrad p 0 - F.modeGrad q 0‖ ^ 2 + ‖F.modeGrad p 1 - F.modeGrad q 1‖ ^ 2 ≤
      PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 *
        (‖p 0 - q 0‖ ^ 2 + ‖p 1 - q 1‖ ^ 2) := by
  have h0 : ‖F.modeGrad p 0 - F.modeGrad q 0‖ ^ 2 ≤
      PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 * ‖p 1 - q 1‖ ^ 2 := by
    rw [F.modeGrad_fin_two_zero p, F.modeGrad_fin_two_zero q, ← map_sub]
    calc ‖F.gramMatrixFinTwo.toEuclideanLin (p 1 - q 1)‖ ^ 2
        ≤ (PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo * ‖p 1 - q 1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (PaperLib.Matrix.norm_toEuclideanLin_le_maxSingularValue F.gramMatrixFinTwo
              (p 1 - q 1)) 2
      _ = PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 * ‖p 1 - q 1‖ ^ 2 := by ring
  have h1 : ‖F.modeGrad p 1 - F.modeGrad q 1‖ ^ 2 ≤
      PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 * ‖p 0 - q 0‖ ^ 2 := by
    rw [F.modeGrad_fin_two_one p, F.modeGrad_fin_two_one q, ← map_sub]
    calc ‖F.gramMatrixFinTwoᵀ.toEuclideanLin (p 0 - q 0)‖ ^ 2
        ≤ (PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo * ‖p 0 - q 0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (PaperLib.Matrix.norm_toEuclideanLin_transpose_le F.gramMatrixFinTwo (p 0 - q 0)) 2
      _ = PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 * ‖p 0 - q 0‖ ^ 2 := by ring
  calc ‖F.modeGrad p 0 - F.modeGrad q 0‖ ^ 2 + ‖F.modeGrad p 1 - F.modeGrad q 1‖ ^ 2
      ≤ PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 * ‖p 1 - q 1‖ ^ 2 +
          PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 * ‖p 0 - q 0‖ ^ 2 :=
        add_le_add h0 h1
    _ = PaperLib.Matrix.maxSingularValue F.gramMatrixFinTwo ^ 2 *
          (‖p 0 - q 0‖ ^ 2 + ‖p 1 - q 1‖ ^ 2) := by ring

end MultilinearSimplexForm

end OrderTwoLipschitz

section Witnesses

/-- Concrete `2`-mode rank-`2` multilinear form witness with non-identity diagonal factors
`diag(3, 2)` and `diag(1, 2)`, whose Gram matrix is `diag(3, 4)`. -/
@[expose] def multilinearFormWitness22 : MultilinearSimplexForm 2 (fun _ ↦ 2) 2 where
  factors
    | 0 => !![3, 0; 0, 2]
    | 1 => !![1, 0; 0, 2]

theorem multilinearFormWitness22_def :
    multilinearFormWitness22 =
      ⟨fun k : Fin 2 ↦ match k with | 0 => !![3, 0; 0, 2] | 1 => !![1, 0; 0, 2]⟩ :=
  rfl

@[simp, grind =]
theorem multilinearFormWitness22_factors_zero :
    multilinearFormWitness22.factors 0 = !![3, 0; 0, 2] :=
  rfl

@[simp, grind =]
theorem multilinearFormWitness22_factors_one :
    multilinearFormWitness22.factors 1 = !![1, 0; 0, 2] :=
  rfl

/-- The Gram matrix of `multilinearFormWitness22` is `Matrix.diagonal ![3, 4]`. -/
theorem gramMatrixFinTwo_multilinearFormWitness22 :
    multilinearFormWitness22.gramMatrixFinTwo = Matrix.diagonal ![3, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MultilinearSimplexForm.gramMatrixFinTwo_apply, Fin.sum_univ_two]; norm_num

/-- The spectral norm of `multilinearFormWitness22.gramMatrixFinTwo` equals `4`. -/
theorem maxSingularValue_gramMatrixFinTwo_multilinearFormWitness22 :
    PaperLib.Matrix.maxSingularValue multilinearFormWitness22.gramMatrixFinTwo = 4 := by
  open scoped Matrix.Norms.L2Operator in
  rw [gramMatrixFinTwo_multilinearFormWitness22, PaperLib.Matrix.maxSingularValue_eq_l2OpNorm,
    Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  · calc (4 : ℝ) = ‖(![3, 4] : Fin 2 → ℝ) 1‖ := by norm_num
      _ ≤ ‖(![3, 4] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 1

/-- Non-vacuity and nonzero mode-gradient evaluation of `multilinearFormWitness22` at interior
simplex points `p 0 = !₂[1 / 2, 1 / 2]` and `p 1 = !₂[1 / 3, 2 / 3]`. -/
theorem eval_and_modeGrad_multilinearFormWitness22_interior :
    let p : (k : Fin 2) → EuclideanSpace ℝ (Fin 2)
      | 0 => !₂[1 / 2, 1 / 2]
      | 1 => !₂[1 / 3, 2 / 3]
    p 0 ∈ Optimization.stdSimplex (Fin 2) ∧
      p 1 ∈ Optimization.stdSimplex (Fin 2) ∧
      multilinearFormWitness22.eval p = 11 / 6 ∧
      multilinearFormWitness22.modeGrad p 0 = !₂[1, 8 / 3] ∧
      multilinearFormWitness22.modeGrad p 1 = !₂[3 / 2, 2] := by
  intro p
  have herase0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_stdSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  · rw [mem_stdSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  · simp [p, Fin.sum_univ_two, Fin.prod_univ_two]
    norm_num
  · ext i
    fin_cases i <;> simp [p, herase0, Fin.sum_univ_two]; norm_num
  · ext i
    fin_cases i <;> simp [p, herase1, Fin.sum_univ_two]; norm_num

/-- Sharpness of `norm_modeGrad_fin_two_sub_le` on `multilinearFormWitness22`: equality holds
between `p = (diracSimplex 1, diracSimplex 1)` and `q = (0, 0)`. -/
theorem norm_modeGrad_multilinearFormWitness22_sharp :
    let p : (k : Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ diracSimplex 1
    let q : (k : Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ‖multilinearFormWitness22.modeGrad p 0 - multilinearFormWitness22.modeGrad q 0‖ ^ 2 +
        ‖multilinearFormWitness22.modeGrad p 1 - multilinearFormWitness22.modeGrad q 1‖ ^ 2 =
      PaperLib.Matrix.maxSingularValue multilinearFormWitness22.gramMatrixFinTwo ^ 2 *
        (‖p 0 - q 0‖ ^ 2 + ‖p 1 - q 1‖ ^ 2) := by
  intro p q
  have herase0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  rw [maxSingularValue_gramMatrixFinTwo_multilinearFormWitness22]
  have hp0 : multilinearFormWitness22.modeGrad p 0 = !₂[0, 4] := by
    ext i; fin_cases i <;> simp [p, herase0, Fin.sum_univ_two]; norm_num
  have hp1 : multilinearFormWitness22.modeGrad p 1 = !₂[0, 4] := by
    ext i; fin_cases i <;> simp [p, herase1, Fin.sum_univ_two]; norm_num
  have hq0 : multilinearFormWitness22.modeGrad q 0 = 0 := by
    ext i; fin_cases i <;> simp [q]
  have hq1 : multilinearFormWitness22.modeGrad q 1 = 0 := by
    ext i; fin_cases i <;> simp [q]
  rw [hp0, hp1, hq0, hq1]
  simp only [p, q, sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

end Witnesses

end PaperLib.Optimization
