/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.CriticalRegion
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Convex.HoffmanConstant
import TauCeti.Topology.PL.Lipschitz

/-!
# Parametric Quadratic Programming: Lipschitz Continuity and Linear KKT Bounds

Lipschitz regularity and bounded KKT multiplier selection for strictly convex finite-dimensional
multiparametric quadratic programs (`PaperLib.Optimization.mpqpOptSol` on
`PaperLib.Optimization.mpqpFeasibleParams`):
$$\min_{z \in \mathbb{R}^{\iota_z}} \; \tfrac{1}{2} z^\top P z + (F x + c)^\top z
  \qquad \text{subject to} \qquad G z \le W + S x.$$

## Main declarations

- `PaperLib.Optimization.lipschitzOnWith_mpqpOptSol_of_posDef`: `LipschitzOnWith` regularity of
  `mpqpOptSol` on `mpqpFeasibleParams` derived from `isPiecewiseAffineOn_mpqpOptSol`,
  `convex_mpqpFeasibleParams`, and `TauCeti.IsPiecewiseAffineOn.exists_lipschitzOnWith`.
- `PaperLib.Optimization.exists_lipschitz_mpqpOptSol_of_posDef`: global Euclidean
  (`WithLp.toLp 2`) Lipschitz bound for `mpqpOptSol` on `mpqpFeasibleParams`.
- `PaperLib.Optimization.zero_mem_mpqpFeasibleParams_of_nonneg`,
  `PaperLib.Optimization.mpqpOptSol_zero_eq_zero`: feasibility and vanishing of the origin
  solution when `c = 0` and `0 ≤ W`.
- `PaperLib.Optimization.exists_isQPKKT_mpqpOptSol_norm_le_of_posDef`: linear Hoffman bound
  `‖WithLp.toLp 2 lam‖ ≤ L₁ * ‖WithLp.toLp 2 x‖` for a KKT multiplier of `mpqpOptSol` when
  `P.PosDef`, `c = 0`, and `0 ≤ W`.
- `PaperLib.Optimization.exists_mpqpOptSol_lipschitz_witness_fin2`,
  `PaperLib.Optimization.exists_noncontinuous_posSemidef_mpqp_witness_fin2`: coupled `Fin 2`
  non-vacuity and `P.PosDef` sharpness witnesses.

## References

- A. Bemporad, M. Morari, V. Dua, E. N. Pistikopoulos, *The explicit linear quadratic regulator for
  constrained systems*, Automatica **38** (2002), no. 1, 3–20,
  DOI `10.1016/S0005-1098(01)00174-1`.
- W. W. Hager, *Lipschitz continuity for constrained processes*, SIAM J. Control Optim. **17**
  (1979), no. 3, 321–338, DOI `10.1137/0317026`.
- O. L. Mangasarian, T.-H. Shiau, *Lipschitz continuity of solutions of linear inequalities,
  programs and complementarity problems*, SIAM J. Control Optim. **25** (1987), no. 3, 583–595,
  DOI `10.1137/0325033`.
- F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, DOI `10.1017/9781139061759`.
- J. F. Bonnans, A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer Series in
  Operations Research and Financial Engineering, Springer, 2000,
  DOI `10.1007/978-1-4612-1394-9`.
-/

public section

open Matrix Set
open scoped Topology BigOperators

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### 1. Global Lipschitz Continuity of `PaperLib.Optimization.mpqpOptSol` -/

section LipschitzSensitivity

private lemma pi_norm_le_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) i

private lemma norm_toLp_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card ι) * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsum : ∑ i : ι, ‖(WithLp.toLp 2 v).ofLp i‖ ^ 2 ≤ ∑ _i : ι, ‖v‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        exact sq_le_sq.mpr (by simpa only [Real.norm_eq_abs, abs_norm] using norm_le_pi_norm v i)
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Under `P.PosDef` and finitely many inequality constraints, `PaperLib.Optimization.mpqpOptSol`
is globally Lipschitz on the convex feasible parameter set
`PaperLib.Optimization.mpqpFeasibleParams G W S`. -/
theorem lipschitzOnWith_mpqpOptSol_of_posDef {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]
    [Finite ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (mpqpOptSol P F c G W S) (mpqpFeasibleParams G W S) :=
  (isPiecewiseAffineOn_mpqpOptSol hP F c G W S).exists_lipschitzOnWith
    (convex_mpqpFeasibleParams G W S)

/-- Under `P.PosDef` and finitely many inequality constraints, `PaperLib.Optimization.mpqpOptSol`
is globally Lipschitz in the Euclidean norm (`WithLp.toLp 2`) on `mpqpFeasibleParams G W S`. -/
theorem exists_lipschitz_mpqpOptSol_of_posDef {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]
    [Finite ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ mpqpFeasibleParams G W S, ∀ y ∈ mpqpFeasibleParams G W S,
      ‖WithLp.toLp 2 (mpqpOptSol P F c G W S x - mpqpOptSol P F c G W S y)‖ ≤
        L * ‖WithLp.toLp 2 (x - y)‖ := by
  obtain ⟨K, hLip⟩ := lipschitzOnWith_mpqpOptSol_of_posDef hP F c G W S
  refine ⟨Real.sqrt (Fintype.card ιz) * (K : ℝ),
    mul_nonneg (Real.sqrt_nonneg _) K.coe_nonneg, fun x hx y hy ↦ ?_⟩
  have hpi : ‖mpqpOptSol P F c G W S x - mpqpOptSol P F c G W S y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x hx y hy
  calc ‖WithLp.toLp 2 (mpqpOptSol P F c G W S x - mpqpOptSol P F c G W S y)‖
      ≤ Real.sqrt (Fintype.card ιz) * ‖mpqpOptSol P F c G W S x - mpqpOptSol P F c G W S y‖ :=
        norm_toLp_le_sqrt_card_mul_norm _
    _ ≤ Real.sqrt (Fintype.card ιz) * ((K : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card ιz) * ((K : ℝ) * ‖WithLp.toLp 2 (x - y)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pi_norm_le_norm_toLp _) K.coe_nonneg)
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt (Fintype.card ιz) * (K : ℝ)) * ‖WithLp.toLp 2 (x - y)‖ := by ring

/-- When `0 ≤ W`, the zero parameter lies in
`PaperLib.Optimization.mpqpFeasibleParams G W S`. -/
theorem zero_mem_mpqpFeasibleParams_of_nonneg {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]
    (G : Matrix ιq ιz ℝ) {W : ιq → ℝ} (S : Matrix ιq ιx ℝ) (hW : ∀ i, 0 ≤ W i) :
    (0 : ιx → ℝ) ∈ mpqpFeasibleParams G W S :=
  mem_mpqpFeasibleParams_iff.mpr ⟨0, isMPQPFeasible_iff.mpr fun i ↦ by
    rw [mulVec_zero, mulVec_zero, Pi.zero_apply, add_zero]; exact hW i⟩

/-- When `P.PosDef`, `c = 0`, and `0 ≤ W`, the mpQP optimizer vanishes at `x = 0`. -/
theorem mpqpOptSol_zero_eq_zero {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]
    {P : Matrix ιz ιz ℝ} (hP : P.PosDef) (F : Matrix ιz ιx ℝ) (G : Matrix ιq ιz ℝ)
    {W : ιq → ℝ} (S : Matrix ιq ιx ℝ) (hW : ∀ i, 0 ≤ W i) :
    mpqpOptSol P F 0 G W S 0 = 0 := by
  have hopt : IsMPQPOpt P F 0 0 G W S 0 0 := by
    refine isMPQPOpt_iff.mpr ⟨isMPQPFeasible_iff.mpr fun i ↦ by
      rw [mulVec_zero, mulVec_zero, Pi.zero_apply, add_zero]; exact hW i, fun w _ ↦ ?_⟩
    rw [mpqpObj_zero, mpqpObj_def, mulVec_zero, mulVec_zero, add_zero, zero_dotProduct,
      zero_dotProduct, mul_zero, add_zero, add_zero]
    exact mul_nonneg (by norm_num)
      (by simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg w)
  exact (eq_mpqpOptSol_of_isMPQPOpt hP hopt).symm

end LipschitzSensitivity

/-! ### 2. Linearly Bounded KKT Multiplier Selection via Hoffman's Error Bound -/

section MultiplierBound

private lemma norm_toLp_eq_sqrt {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : ι, (v i) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

private noncomputable def frobNorm {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ℝ :=
  Real.sqrt (∑ i : α, ∑ j : β, (M i j) ^ 2)

private lemma norm_toLp_mulVec_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ frobNorm M * ‖WithLp.toLp 2 v‖ := by
  have hsq : ∑ i : α, ((M *ᵥ v) i) ^ 2 ≤
      (∑ i : α, ∑ j : β, (M i j) ^ 2) * (∑ j : β, (v j) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v
  have hM : 0 ≤ ∑ i : α, ∑ j : β, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [norm_toLp_eq_sqrt, frobNorm, norm_toLp_eq_sqrt, ← Real.sqrt_mul hM]
  exact Real.sqrt_le_sqrt hsq

private def hoffmanMulMat {ι κ : Type*} [DecidableEq κ] (A : Matrix κ ι ℝ) (I : Finset κ) :
    Matrix (κ ⊕ κ ⊕ ι ⊕ ι) κ ℝ :=
  Matrix.of fun k j ↦ match k with
    | Sum.inl i => if j = i then -1 else 0
    | Sum.inr (Sum.inl i) => if i ∉ I ∧ j = i then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl r)) => A j r
    | Sum.inr (Sum.inr (Sum.inr r)) => -(A j r)

private def hoffmanMulRhs {ι κ : Type*} (v : ι → ℝ) : κ ⊕ κ ⊕ ι ⊕ ι → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim v (-v)))

private lemma mem_halfspacePolyhedron_hoffmanMulMat_iff {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (I : Finset κ) (v : ι → ℝ) (lam : κ → ℝ) :
    lam ∈ (hoffmanMulMat A I).halfspacePolyhedron (hoffmanMulRhs v) ↔
      (∀ i, 0 ≤ lam i) ∧ (∀ i, i ∉ I → lam i = 0) ∧ Aᵀ *ᵥ lam = v := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall, Sum.forall, Sum.forall]
  have h1 : ∀ i, (hoffmanMulMat A I *ᵥ lam) (Sum.inl i) = -lam i := fun i ↦ by
    simp [hoffmanMulMat, mulVec, dotProduct, ite_mul]
  have h2 : ∀ i, (hoffmanMulMat A I *ᵥ lam) (Sum.inr (Sum.inl i)) =
      if i ∉ I then lam i else 0 := fun i ↦ by
    by_cases hi : i ∈ I <;> simp [hoffmanMulMat, mulVec, dotProduct, hi]
  have hsum : ∀ r, (∑ j : κ, -(A j r) * lam j) = -((Aᵀ *ᵥ lam) r) := fun r ↦ by
    simp [mulVec, dotProduct, transpose_apply, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    have hnn : ∀ i, 0 ≤ lam i := fun i ↦ by
      have hi := ha i; rw [h1 i] at hi; change -lam i ≤ 0 at hi; linarith
    refine ⟨hnn, fun i hi ↦ le_antisymm ?_ (hnn i), funext fun r ↦ le_antisymm ?_ ?_⟩
    · have h2i := hb i; rwa [h2 i, ite_eq_left_iff.mpr fun hn ↦ absurd hi hn] at h2i
    · simpa [hoffmanMulMat, hoffmanMulRhs, mulVec, dotProduct, transpose_apply] using hc r
    · have h4r := hd r; simp only [hoffmanMulMat, hoffmanMulRhs, mulVec, dotProduct,
        Matrix.of_apply, Sum.elim_inr, Pi.neg_apply] at h4r; rwa [hsum r, neg_le_neg_iff] at h4r
  · rintro ⟨hnn, hout, hAt⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
    · rw [h1 i]; change -lam i ≤ 0; linarith [hnn i]
    · rw [h2 i]; change (if i ∉ I then lam i else 0) ≤ 0
      by_cases hi : i ∈ I
      · simp only [hi, not_true_eq_false, ↓reduceIte, le_refl]
      · simp only [hi, not_false_eq_true, ↓reduceIte]; exact (hout i hi).le
    · simpa [hoffmanMulMat, hoffmanMulRhs, mulVec, dotProduct, transpose_apply]
        using (congr_fun hAt r).le
    · simp only [hoffmanMulMat, hoffmanMulRhs, mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
        Pi.neg_apply]; rw [hsum r, neg_le_neg_iff]; exact (congr_fun hAt r).ge

private lemma hoffman_rhs_violation_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (I : Finset κ) (v : ι → ℝ) :
    ∑ k : κ ⊕ κ ⊕ ι ⊕ ι,
      (max 0 ((hoffmanMulMat A I *ᵥ (0 : κ → ℝ)) k - hoffmanMulRhs v k)) ^ 2 =
      ∑ r : ι, (v r) ^ 2 := by
  simp only [mulVec_zero, Pi.zero_apply, zero_sub, Fintype.sum_sum_type, hoffmanMulRhs,
    Sum.elim_inl, Sum.elim_inr, neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (max 0 (-v r)) ^ 2 + (max 0 (-(-v) r)) ^ 2 = (v r) ^ 2; rw [Pi.neg_apply, neg_neg]
  rcases le_total 0 (v r) with h | h
  · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h]; ring
  · rw [max_eq_right (neg_nonneg.mpr h), max_eq_left h]; ring

/-- **Linearly bounded KKT multiplier selection via Hoffman's error bound:** when `P.PosDef`,
`c = 0`, and `0 ≤ W`, there exists `L₁ ≥ 0` such that every `x ∈ mpqpFeasibleParams G W S` admits
a KKT multiplier `lam` for `mpqpOptSol P F 0 G W S x` satisfying
`‖WithLp.toLp 2 lam‖ ≤ L₁ * ‖WithLp.toLp 2 x‖`. -/
theorem exists_isQPKKT_mpqpOptSol_norm_le_of_posDef {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]
    [Fintype ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) {W : ιq → ℝ} (S : Matrix ιq ιx ℝ) (hW : ∀ i, 0 ≤ W i) :
    ∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ x ∈ mpqpFeasibleParams G W S,
      ∃ lam : ιq → ℝ,
        IsQPKKT P (F *ᵥ x) G (W + S *ᵥ x) (mpqpOptSol P F 0 G W S x) lam ∧
        ‖WithLp.toLp 2 lam‖ ≤ L₁ * ‖WithLp.toLp 2 x‖ := by
  classical
  obtain ⟨Lp, hLp_nn, hLp⟩ := exists_lipschitz_mpqpOptSol_of_posDef hP F 0 G W S
  have h0_feas := zero_mem_mpqpFeasibleParams_of_nonneg G S hW
  have hu0 := mpqpOptSol_zero_eq_zero hP F G S hW
  let Cw : ℝ := frobNorm F + frobNorm P * Lp
  have hCw_nn : 0 ≤ Cw := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hLp_nn)
  let Hmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun I : Finset ιq ↦ LinearProgramming.hoffmanConstant (hoffmanMulMat G I)
  have hHmax_nn : 0 ≤ Hmax := (LinearProgramming.hoffmanConstant_nonneg _).trans
    (Finset.le_sup' (fun I : Finset ιq ↦ LinearProgramming.hoffmanConstant (hoffmanMulMat G I))
      (Finset.mem_univ (∅ : Finset ιq)))
  refine ⟨Hmax * Cw, mul_nonneg hHmax_nn hCw_nn, fun x hx ↦ ?_⟩
  let z := mpqpOptSol P F 0 G W S x
  have hz_norm : ‖WithLp.toLp 2 z‖ ≤ Lp * ‖WithLp.toLp 2 x‖ := by
    simpa [z, hu0] using hLp x hx 0 h0_feas
  let w : ιz → ℝ := -(F *ᵥ x + P *ᵥ z)
  have hw_norm : ‖WithLp.toLp 2 w‖ ≤ Cw * ‖WithLp.toLp 2 x‖ := by
    have htri : WithLp.toLp 2 w = -(WithLp.toLp 2 (F *ᵥ x) + WithLp.toLp 2 (P *ᵥ z)) := by
      apply WithLp.ofLp_injective; ext r; simp [w]
    rw [htri, norm_neg]
    exact ((norm_add_le _ _).trans (add_le_add (norm_toLp_mulVec_le F x)
      ((norm_toLp_mulVec_le P z).trans (mul_le_mul_of_nonneg_left hz_norm
        (Real.sqrt_nonneg _))))).trans_eq (by dsimp [Cw]; ring)
  have hzopt : IsQPPrimalOpt P (F *ᵥ x) G (W + S *ᵥ x) z := by
    simpa only [add_zero] using isQPPrimalOpt_mpqpOptSol hP F 0 G W S hx
  have hsym : P.IsSymm := by
    ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hP.isHermitian.eq i) j
  obtain ⟨lam₀, hkkt₀⟩ := exists_isQPKKT_of_isQPPrimalOpt hsym hzopt
  let I : Finset ιq := Finset.univ.filter fun i ↦ (G *ᵥ z) i = (W + S *ᵥ x) i
  have hne : ((hoffmanMulMat G I).halfspacePolyhedron (hoffmanMulRhs w)).Nonempty :=
    ⟨lam₀, (mem_halfspacePolyhedron_hoffmanMulMat_iff G I w lam₀).mpr ⟨hkkt₀.lam_nonneg,
      fun i hi ↦ (mul_eq_zero.mp (hkkt₀.comp_slack i)).resolve_right
        (sub_ne_zero.mpr fun hact ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hact⟩)),
      eq_neg_of_add_eq_zero_right hkkt₀.stationarity⟩⟩
  obtain ⟨lam, hlam_mem, hlam_bound⟩ :=
    LinearProgramming.hoffman_error_bound (hoffmanMulMat G I) (hoffmanMulRhs w) hne 0
  obtain ⟨hlam_nn, hlam_out, hlam_Gt⟩ :=
    (mem_halfspacePolyhedron_hoffmanMulMat_iff G I w lam).mp hlam_mem
  refine ⟨lam, ⟨hzopt.feasible, hlam_nn, fun i ↦ ?_, ?_⟩, ?_⟩
  · by_cases hi : i ∈ I
    · rw [(Finset.mem_filter.mp hi).2, sub_self, mul_zero]
    · rw [hlam_out i hi, zero_mul]
  · rw [hlam_Gt]; change F *ᵥ x + P *ᵥ z + -(F *ᵥ x + P *ᵥ z) = 0; abel
  · rw [hoffman_rhs_violation_sq] at hlam_bound; simp only [Pi.zero_apply, sub_zero] at hlam_bound
    rw [← norm_toLp_eq_sqrt lam, ← norm_toLp_eq_sqrt w] at hlam_bound
    exact hlam_bound.trans ((mul_le_mul (Finset.le_sup' (fun K ↦
      LinearProgramming.hoffmanConstant (hoffmanMulMat G K)) (Finset.mem_univ I))
      hw_norm (norm_nonneg _) hHmax_nn).trans_eq (by ring))

end MultiplierBound

/-! ### 3. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def mpqpWitnessP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma mpqpWitnessP_posDef : mpqpWitnessP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mpqpWitnessP, Matrix.conjTranspose]
  · have hquad : star x ⬝ᵥ (mpqpWitnessP *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [mpqpWitnessP, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rw [hquad]; rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Coupled `Fin 2` positive witness on `mpqpOptSol` and `mpqpFeasibleParams`: `mpqpWitnessP` is
positive definite, `0 ≤ W`, at `x = (1, 1)` the unique optimizer `(1, 1)` has an active
constraint with multiplier `(3, 0)`, and both global Lipschitz continuity and the linear Hoffman
KKT multiplier bound hold. -/
theorem exists_mpqpOptSol_lipschitz_witness_fin2 :
    ∃ (P F G S : Matrix (Fin 2) (Fin 2) ℝ) (W x zStar lam : Fin 2 → ℝ),
      P.PosDef ∧ (∀ i, 0 ≤ W i) ∧ x ∈ mpqpFeasibleParams G W S ∧
      IsQPKKT P (F *ᵥ x) G (W + S *ᵥ x) zStar lam ∧
      mpqpOptSol P F 0 G W S x = zStar ∧
      (G *ᵥ zStar) 0 = (W + S *ᵥ x) 0 ∧ 0 < lam 0 ∧
      (∃ L ≥ 0, ∀ x₁ ∈ mpqpFeasibleParams G W S, ∀ x₂ ∈ mpqpFeasibleParams G W S,
        ‖WithLp.toLp 2 (mpqpOptSol P F 0 G W S x₁ - mpqpOptSol P F 0 G W S x₂)‖ ≤
          L * ‖WithLp.toLp 2 (x₁ - x₂)‖) ∧
      (∃ L₁ ≥ 0, ∀ y ∈ mpqpFeasibleParams G W S, ∃ μ : Fin 2 → ℝ,
        IsQPKKT P (F *ᵥ y) G (W + S *ᵥ y) (mpqpOptSol P F 0 G W S y) μ ∧
        ‖WithLp.toLp 2 μ‖ ≤ L₁ * ‖WithLp.toLp 2 y‖) := by
  let P := mpqpWitnessP
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -6 else 0
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let W : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let x : Fin 2 → ℝ := fun _ ↦ 1; let zStar : Fin 2 → ℝ := fun _ ↦ 1
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 0
  have hW : ∀ i, 0 ≤ W i := fun i ↦ by fin_cases i <;> norm_num [W]
  have hkkt : IsQPKKT P (F *ᵥ x) G (W + S *ᵥ x) zStar lam := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [G, S, W, x, zStar, mulVec, dotProduct]
    · fin_cases i <;> simp [lam]
    · fin_cases i <;> simp [G, S, W, x, zStar, lam, mulVec, dotProduct]
    · ext i; fin_cases i <;>
        simp [P, mpqpWitnessP, F, G, x, zStar, lam, mulVec, dotProduct] <;> norm_num
  have hopt : IsMPQPOpt P F 0 0 G W S x zStar :=
    isMPQPOpt_iff_isQPPrimalOpt.mpr
      (isQPPrimalOpt_of_isQPKKT mpqpWitnessP_posDef.posSemidef
        (by simpa only [add_zero] using hkkt))
  exact ⟨P, F, G, S, W, x, zStar, lam, mpqpWitnessP_posDef, hW,
    mem_mpqpFeasibleParams_iff.mpr ⟨zStar, (isMPQPFeasible_def ..).mpr hkkt.feasible⟩, hkkt,
    mpqpOptSol_eq_of_isMPQPOpt mpqpWitnessP_posDef hopt,
    by simp [G, S, W, x, zStar, mulVec, dotProduct], by simp [lam],
    exists_lipschitz_mpqpOptSol_of_posDef mpqpWitnessP_posDef F 0 G W S,
    exists_isQPKKT_mpqpOptSol_norm_le_of_posDef mpqpWitnessP_posDef F G S hW⟩

/-- Sharpness witness for `P.PosDef`: when `P = 0` (`PosSemidef` not `PosDef`), a feasible
`Fin 2` mpQP with `mpqpFeasibleParams G W S = Set.univ` admits multiple minimizers at `x = 0`
and no primal-optimal selector continuous at `x = 0`. -/
theorem exists_noncontinuous_posSemidef_mpqp_witness_fin2 :
    ∃ (P F G S : Matrix (Fin 2) (Fin 2) ℝ) (W z₁ z₂ : Fin 2 → ℝ),
      P.PosSemidef ∧ ¬ P.PosDef ∧ mpqpFeasibleParams G W S = Set.univ ∧
      IsMPQPOpt P F 0 0 G W S 0 z₁ ∧ IsMPQPOpt P F 0 0 G W S 0 z₂ ∧ z₁ ≠ z₂ ∧
      ∀ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
        (∀ x ∈ mpqpFeasibleParams G W S, IsMPQPOpt P F 0 0 G W S x (f x)) →
        ¬ ContinuousAt f 0 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 0; let S : Matrix (Fin 2) (Fin 2) ℝ := 0
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then -1 else 1) else 0
  let W : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let z₁ : Fin 2 → ℝ := fun _ ↦ 0; let z₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hP_not_pd : ¬ P.PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos (x := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
      (fun h0 ↦ by have h := congr_fun h0 0; simp at h)
    simp [P] at hpos
  have hfeas_iff : ∀ x z : Fin 2 → ℝ, IsMPQPFeasible G W S x z ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 := by
    intro x z; rw [isMPQPFeasible_iff, Fin.forall_fin_two]
    simp only [G, S, W, Matrix.zero_apply, mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, neg_mul, one_mul, zero_mul, add_zero, one_ne_zero]
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  have hfeas_univ : mpqpFeasibleParams G W S = Set.univ := by
    ext x; simp only [mem_mpqpFeasibleParams_iff, Set.mem_univ, iff_true]
    exact ⟨0, (hfeas_iff x 0).mpr ⟨le_rfl, zero_le_one⟩⟩
  have hobj : ∀ x z : Fin 2 → ℝ, mpqpObj P F 0 0 x z = -(x 0) * z 0 := fun x z ↦ by
    simp [P, F, mpqpObj_def, mulVec, dotProduct, Fin.sum_univ_two]
  have hobj0 : ∀ z : Fin 2 → ℝ, mpqpObj P F 0 0 0 z = 0 := fun z ↦ by rw [hobj]; simp
  refine ⟨P, F, G, S, W, z₁, z₂, Matrix.PosSemidef.zero, hP_not_pd, hfeas_univ,
    isMPQPOpt_iff.mpr ⟨(hfeas_iff 0 z₁).mpr ⟨le_rfl, zero_le_one⟩, fun q _ ↦ by rw [hobj0, hobj0]⟩,
    isMPQPOpt_iff.mpr ⟨(hfeas_iff 0 z₂).mpr ⟨zero_le_one, le_rfl⟩, fun q _ ↦ by rw [hobj0, hobj0]⟩,
    fun h ↦ by have h0 := congr_fun h 0; simp [z₁, z₂] at h0, fun f hf hcont ↦ ?_⟩
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (1 / 2 : ℝ) (by norm_num)
  let xNeg : Fin 2 → ℝ := fun i ↦ if i = 0 then -(δ / 2) else 0
  let xPos : Fin 2 → ℝ := fun i ↦ if i = 0 then δ / 2 else 0
  have hdist : ∀ s : ℝ, |s| < δ → dist (fun i : Fin 2 ↦ if i = 0 then s else 0) 0 < δ := by
    intro s hs; rw [dist_zero_right]
    refine ((pi_norm_le_iff_of_nonneg (abs_nonneg s)).mpr
      (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)).trans_lt hs
    · rw [show (if (0 : Fin 2) = 0 then s else 0) = s from rfl, Real.norm_eq_abs]
    · rw [show (if (1 : Fin 2) = 0 then s else 0) = 0 from rfl, norm_zero]; exact abs_nonneg s
  have hxNeg_dist : dist xNeg 0 < δ :=
    hdist (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith)
  have hxPos_dist : dist xPos 0 < δ :=
    hdist (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith)
  have hopt_neg := hf xNeg (hfeas_univ ▸ Set.mem_univ xNeg)
  have hopt_pos := hf xPos (hfeas_univ ▸ Set.mem_univ xPos)
  have hf_neg0 : (f xNeg) 0 = 0 := by
    have hle := hopt_neg.le_of_feasible ((hfeas_iff xNeg z₁).mpr ⟨le_rfl, zero_le_one⟩)
    have hnn := ((hfeas_iff xNeg (f xNeg)).mp hopt_neg.feasible).1
    rw [hobj, hobj] at hle; simp only [xNeg, z₁, ↓reduceIte, neg_neg, mul_zero] at hle; nlinarith
  have hf_pos0 : (f xPos) 0 = 1 := by
    have hle := hopt_pos.le_of_feasible ((hfeas_iff xPos z₂).mpr ⟨zero_le_one, le_rfl⟩)
    have hle1 := ((hfeas_iff xPos (f xPos)).mp hopt_pos.feasible).2
    rw [hobj, hobj] at hle; simp only [xPos, z₂, ↓reduceIte, mul_one] at hle; nlinarith
  have hd_neg : |(f xNeg) 0 - (f 0) 0| < 1 / 2 :=
    (norm_le_pi_norm (f xNeg - f 0) 0).trans_lt (by simpa [dist_eq_norm] using hδ hxNeg_dist)
  have hd_pos : |(f xPos) 0 - (f 0) 0| < 1 / 2 :=
    (norm_le_pi_norm (f xPos - f 0) 0).trans_lt (by simpa [dist_eq_norm] using hδ hxPos_dist)
  rw [hf_neg0] at hd_neg; rw [hf_pos0] at hd_pos; linarith [abs_lt.mp hd_neg, abs_lt.mp hd_pos]

end Witnesses

end PaperLib.Optimization
