/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.GeneralizedHyperbolic.Defs
public import PaperLib.Dynamics.Hyperbolic.GeneralizedHyperbolic.FiniteShadowing

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Robustness of Sequence Generalized Hyperbolicity

This module proves quantitative and periodic robustness of sequence generalized hyperbolicity on
real Banach spaces under small uniform operator-norm perturbations (`[TikhomirovGH, Lemma 35]`).
Using a half-line weighted Perron fixed-point operator on `ℕ →ᵇ E` inverted via `Units.oneSub`,
we construct Lipschitz-close stable and unstable graph maps `H_s` and `H_u`, package them into an
invertible conjugacy `Φ_k = 1 + H_s k + H_u k`, and obtain perturbed projections
`P' k := Φ_k ∘L P k ∘L Φ_k⁻¹` and `Q' k := Φ_k ∘L Q k ∘L Φ_k⁻¹` with constants `C₁ > 0` and
`eps > 0` depending only on `(C, lam, lam', R)` and preserving arbitrary positive periods `m`.

## Main declarations

* `PaperLib.Dynamics.exists_seqGeneralizedHyperbolic_of_norm_sub_lt`: unified quantitative and
  periodic robustness theorem for sequence generalized hyperbolicity under small uniform
  operator-norm perturbations.
* `PaperLib.Dynamics.exists_hasSeqGeneralizedHyperbolicityWith_of_norm_sub_lt`,
  `PaperLib.Dynamics.exists_hasPeriodicSeqGeneralizedHyperbolicityWith_of_norm_sub_lt`,
  `PaperLib.Dynamics.exists_hasSeqGeneralizedHyperbolicityWith_equiv_of_norm_sub_lt`,
  `PaperLib.Dynamics.exists_hasPeriodicSeqGeneralizedHyperbolicityWith_equiv_of_norm_sub_lt`: split
  corollaries for general and periodic operator and automorphism sequences.
* `PaperLib.Dynamics.hasPeriodicSeqGeneralizedHyperbolicityWith_doubleCLE`,
  `PaperLib.Dynamics.exists_nontrivial_perturbed_doubleCLE`,
  `PaperLib.Dynamics.not_hasSeqGeneralizedHyperbolicity_const_refl`,
  `PaperLib.Dynamics.exists_nontrivial_seqPerturbation_sharpness`: `[Nontrivial]` positive and
  sharpness witnesses on `doubleCLE` and `ContinuousLinearMap.id ℝ E`.
-/

public section

open Filter
open scoped BoundedContinuousFunction Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Projection, cocycle, and geometric-sum helpers -/
section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma proj_self_apply {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (v : E) :
    P (P v) = P v := DFunLike.congr_fun hP.eq v

private lemma proj_compl_apply_left {P Q : E →L[ℝ] E}
    (hP : IsIdempotentElem P) (hadd : P + Q = 1) (v : E) : P (Q v) = 0 := by
  have hQ : Q v = v - P v := eq_sub_of_add_eq' (DFunLike.congr_fun hadd v)
  rw [hQ, map_sub, proj_self_apply hP, sub_self]

private lemma proj_compl_apply_right {P Q : E →L[ℝ] E}
    (hP : IsIdempotentElem P) (hadd : P + Q = 1) (v : E) : Q (P v) = 0 := by
  have hQ : Q (P v) = P v - P (P v) := eq_sub_of_add_eq' (DFunLike.congr_fun hadd (P v))
  rw [hQ, proj_self_apply hP, sub_self]

private lemma seqCocycleFwd_one (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (v : E) :
    seqCocycleFwd A k 1 v = A k v := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, seqCocycleFwd_succ, seqCocycleFwd_zero,
    ContinuousLinearEquiv.refl_apply, Nat.cast_zero, add_zero]

private lemma seqCocycleBwd_one (A : ℤ → (E ≃L[ℝ] E)) (k : ℤ) (v : E) :
    seqCocycleBwd A k 1 v = (A (k - 1)).symm v := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, seqCocycleBwd_succ, seqCocycleBwd_zero,
    ContinuousLinearEquiv.refl_apply, Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one]

private lemma seqCocycleFwd_add_period {A : ℤ → (E ≃L[ℝ] E)} {m : ℕ}
    (hA : ∀ k : ℤ, A (k + (m : ℤ)) = A k) (k : ℤ) (n : ℕ) :
    seqCocycleFwd A (k + (m : ℤ)) n = seqCocycleFwd A k n := by
  induction n with
  | zero => simp only [seqCocycleFwd_zero]
  | succ n ih =>
    ext v; rw [seqCocycleFwd_succ, seqCocycleFwd_succ, ih,
      show k + (m : ℤ) + (n : ℤ) = (k + (n : ℤ)) + (m : ℤ) by ring, hA]

private lemma seqCocycleBwd_add_period {A : ℤ → (E ≃L[ℝ] E)} {m : ℕ}
    (hA : ∀ k : ℤ, A (k + (m : ℤ)) = A k) (k : ℤ) (n : ℕ) :
    seqCocycleBwd A (k + (m : ℤ)) n = seqCocycleBwd A k n := by
  induction n with
  | zero => simp only [seqCocycleBwd_zero]
  | succ n ih =>
    ext v; rw [seqCocycleBwd_succ, seqCocycleBwd_succ, ih,
      show k + (m : ℤ) - ((n + 1 : ℕ) : ℤ) = (k - ((n + 1 : ℕ) : ℤ)) + (m : ℤ) by ring, hA]

private lemma seqCocycleFwd_eq_of_step {B : ℤ → (E ≃L[ℝ] E)} {k : ℤ} {x : ℕ → E}
    (hstep : ∀ n : ℕ, x (n + 1) = B (k + (n : ℤ)) (x n)) (n : ℕ) :
    seqCocycleFwd B k n (x 0) = x n := by
  induction n with
  | zero => rw [seqCocycleFwd_zero, ContinuousLinearEquiv.refl_apply]
  | succ n ih => rw [seqCocycleFwd_succ, ih, hstep n]

private lemma seqCocycleBwd_eq_of_step {B : ℤ → (E ≃L[ℝ] E)} {k : ℤ} {u : ℕ → E}
    (hstep : ∀ n : ℕ, u (n + 1) = (B (k - (n : ℤ) - 1)).symm (u n)) (n : ℕ) :
    seqCocycleBwd B k n (u 0) = u n := by
  induction n with
  | zero => rw [seqCocycleBwd_zero, ContinuousLinearEquiv.refl_apply]
  | succ n ih =>
    rw [seqCocycleBwd_succ, ih,
      show k - ((n + 1 : ℕ) : ℤ) = k - (n : ℤ) - 1 by push_cast; ring, hstep n]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma sum_ratio_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ (m - j - 1) ≤ (1 - r)⁻¹ := by
  have heq : ∑ j ∈ Finset.range m, r ^ (m - j - 1) = ∑ j ∈ Finset.range m, r ^ (m - 1 - j) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.sub_right_comm]
  rw [heq, Finset.sum_range_reflect (fun i ↦ r ^ i) m]
  exact ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range m)
    fun _ _ ↦ pow_nonneg hr0 _).trans_eq (tsum_geometric_of_lt_one hr0 hr1)

end Helpers

/-! ### Section 2: Abstract discrete Perron operator, inversion, step, and shift -/
section PerronOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def evalZeroCLM : (ℕ →ᵇ E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun y ↦ show ‖y 0‖ ≤ 1 * ‖y‖ from (y.norm_coe_le_norm 0).trans_eq (one_mul _).symm

private lemma evalZeroCLM_apply (y : ℕ →ᵇ E) : evalZeroCLM y = y 0 := rfl

private lemma etaOf_norm_le {lam lam' : ℝ} (hlam0 : 0 < lam) (hlam' : lam < lam')
    {M : ℕ → E →L[ℝ] E} {v : E} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ m, ‖M m v‖ ≤ B * lam ^ m) (m : ℕ) : ‖(lam')⁻¹ ^ m • M m v‖ ≤ B := by
  have hlam'0 : 0 < lam' := hlam0.trans hlam'
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam'0.le) m)]
  have hr : (lam / lam') ^ m ≤ 1 :=
    pow_le_one₀ (div_nonneg hlam0.le hlam'0.le) ((div_le_one hlam'0).mpr hlam'.le)
  calc (lam')⁻¹ ^ m * ‖M m v‖
      ≤ (lam')⁻¹ ^ m * (B * lam ^ m) :=
        mul_le_mul_of_nonneg_left (hM m) (pow_nonneg (inv_nonneg.mpr hlam'0.le) m)
    _ = B * (lam / lam') ^ m := by rw [div_pow, div_eq_mul_inv, inv_pow]; ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hr hB
    _ = B := mul_one _

private noncomputable def etaOf {C lam lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') (M : ℕ → E →L[ℝ] E)
    (hM : ∀ m v, ‖M m v‖ ≤ C ^ 2 * lam ^ m * ‖v‖) : E →L[ℝ] (ℕ →ᵇ E) :=
  have hbd : ∀ (v : E) (m : ℕ), ‖(lam')⁻¹ ^ m • M m v‖ ≤ C ^ 2 * ‖v‖ := fun v m ↦
    etaOf_norm_le hlam0 hlam' (mul_nonneg (sq_nonneg C) (norm_nonneg v))
      (fun n ↦ (hM n v).trans_eq (by ring)) m
  LinearMap.mkContinuous
    { toFun := fun v ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun m : ℕ ↦ (lam')⁻¹ ^ m • M m v) (C ^ 2 * ‖v‖) (hbd v)
      map_add' := fun v₁ v₂ ↦ by
        ext m; change (lam')⁻¹ ^ m • M m (v₁ + v₂) = _; simp only [map_add, smul_add]; rfl
      map_smul' := fun c v ↦ by
        ext m; change (lam')⁻¹ ^ m • M m (c • v) = _; simp only [map_smul, smul_comm _ c]; rfl }
    (C ^ 2) fun v ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr (hbd v)

private lemma etaOf_apply {C lam lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam')
    (M : ℕ → E →L[ℝ] E) (hM : ∀ m v, ‖M m v‖ ≤ C ^ 2 * lam ^ m * ‖v‖) (v : E) (m : ℕ) :
    etaOf hC hlam0 hlam' M hM v m = (lam')⁻¹ ^ m • M m v := rfl

private lemma norm_etaOf_le {C lam lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam')
    (M : ℕ → E →L[ℝ] E) (hM : ∀ m v, ‖M m v‖ ≤ C ^ 2 * lam ^ m * ‖v‖) :
    ‖etaOf hC hlam0 hlam' M hM‖ ≤ C ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg C) fun v ↦
    (BoundedContinuousFunction.norm_le (mul_nonneg (sq_nonneg C) (norm_nonneg v))).mpr fun m ↦
      etaOf_norm_le hlam0 hlam' (mul_nonneg (sq_nonneg C) (norm_nonneg v))
        (fun n ↦ (hM n v).trans_eq (by ring)) m

private noncomputable def perronConst (C lam lam' : ℝ) : ℝ :=
  C ^ 2 / (lam' - lam) + C ^ 2 * lam / (1 - lam * lam')

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma perronConst_pos {C lam lam' : ℝ}
    (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1) :
    0 < perronConst C lam lam' := by
  have hdiff : 0 < lam' - lam := sub_pos.mpr hlam'
  have hprod : 0 < 1 - lam * lam' := by nlinarith
  dsimp only [perronConst]; positivity

private lemma perronFwd_norm_le {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') (Fwd : ℕ → ℕ → (E →L[ℝ] E))
    (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ) (y : ℕ →ᵇ E) (m : ℕ) :
    (lam')⁻¹ ^ m * ‖∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j))‖ ≤
      (C ^ 2 / (lam' - lam)) * δ * ‖y‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg (D 0)).trans (hD 0)
  have hlam'0 : 0 < lam' := hlam0.trans hlam'
  have hr0 : 0 ≤ lam / lam' := div_nonneg hlam0.le hlam'0.le
  have hr1 : lam / lam' < 1 := (div_lt_one hlam'0).mpr hlam'
  have hterm : ∀ j ∈ Finset.range m,
      (lam')⁻¹ ^ m * ‖Fwd j (m - j - 1) (lam' ^ j • D j (y j))‖ ≤
        (C ^ 2 / lam' * δ * ‖y‖) * (lam / lam') ^ (m - j - 1) := fun j hj ↦ by
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hexp : m = (m - j - 1) + 1 + j := by omega
    have h2 : ‖lam' ^ j • D j (y j)‖ ≤ lam' ^ j * (δ * ‖y‖) := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam'0.le _)]
      exact mul_le_mul_of_nonneg_left ((D j).le_opNorm_of_le (y.norm_coe_le_norm j) |>.trans
        (mul_le_mul_of_nonneg_right (hD j) (norm_nonneg y))) (pow_nonneg hlam'0.le _)
    refine (mul_le_mul_of_nonneg_left ((hFwd _ _ _).trans (mul_le_mul_of_nonneg_left h2
      (by positivity))) (pow_nonneg (inv_nonneg.mpr hlam'0.le) m)).trans_eq ?_
    conv_lhs => lhs; rw [hexp, pow_add, pow_add, pow_one]
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    have hcancel : (lam')⁻¹ ^ j * lam' ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hlam'0.ne', one_pow]
    calc (lam')⁻¹ ^ (m - j - 1) * (lam')⁻¹ * (lam')⁻¹ ^ j *
          (C ^ 2 * lam ^ (m - j - 1) * (lam' ^ j * (δ * ‖y‖)))
        = (C ^ 2 * (lam')⁻¹ * δ * ‖y‖) * (lam ^ (m - j - 1) * (lam')⁻¹ ^ (m - j - 1)) *
            ((lam')⁻¹ ^ j * lam' ^ j) := by ring
      _ = _ := by rw [hcancel, mul_one]
  calc (lam')⁻¹ ^ m * ‖∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j))‖
      ≤ (lam')⁻¹ ^ m * ∑ j ∈ Finset.range m, ‖Fwd j (m - j - 1) (lam' ^ j • D j (y j))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (inv_nonneg.mpr hlam'0.le) m)
    _ = ∑ j ∈ Finset.range m, (lam')⁻¹ ^ m * ‖Fwd j (m - j - 1) (lam' ^ j • D j (y j))‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range m, (C ^ 2 / lam' * δ * ‖y‖) * (lam / lam') ^ (m - j - 1) :=
        Finset.sum_le_sum hterm
    _ = (C ^ 2 / lam' * δ * ‖y‖) * ∑ j ∈ Finset.range m, (lam / lam') ^ (m - j - 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C ^ 2 / lam' * δ * ‖y‖) * (1 - lam / lam')⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_ratio_pow_le hr0 hr1 m) (by positivity)
    _ = (C ^ 2 / (lam' - lam)) * δ * ‖y‖ := by
        have hdiff : lam' - lam ≠ 0 := (sub_pos.mpr hlam').ne'
        field_simp [hlam'0.ne', hdiff]

section PerronInversion

variable [CompleteSpace E]

private lemma perronTail_summable
    {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1)
    (Bwd : ℕ → ℕ → (E →L[ℝ] E)) (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ) (y : ℕ →ᵇ E) (m : ℕ) :
    Summable (fun j : ℕ ↦ Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))) ∧
      (lam')⁻¹ ^ m * ‖∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))‖ ≤
        (C ^ 2 * lam / (1 - lam * lam')) * δ * ‖y‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg (D 0)).trans (hD 0)
  have hlam'0 : 0 < lam' := hlam0.trans hlam'
  have hprod0 : 0 ≤ lam * lam' := mul_nonneg hlam0.le hlam'0.le
  have hprod1 : lam * lam' < 1 := by nlinarith
  have hgeom : Summable fun j : ℕ ↦ (C ^ 2 * lam * δ * ‖y‖ * lam' ^ m) * (lam * lam') ^ j :=
    (summable_geometric_of_lt_one hprod0 hprod1).mul_left _
  have hterm_le : ∀ j : ℕ, ‖Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))‖ ≤
      (C ^ 2 * lam * δ * ‖y‖ * lam' ^ m) * (lam * lam') ^ j := fun j ↦ by
    have h2 : ‖lam' ^ (m + j) • D (m + j) (y (m + j))‖ ≤ lam' ^ (m + j) * (δ * ‖y‖) := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam'0.le _)]
      exact mul_le_mul_of_nonneg_left ((D _).le_opNorm_of_le (y.norm_coe_le_norm _) |>.trans
        (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg y))) (pow_nonneg hlam'0.le _)
    refine ((hBwd m j _).trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    rw [pow_succ', pow_add, mul_pow]; ring
  have hsn : Summable fun j : ℕ ↦ ‖Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  refine ⟨Summable.of_norm hsn, ?_⟩
  have htsum_le : ‖∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))‖ ≤
      (C ^ 2 * lam * δ * ‖y‖ * lam' ^ m) * (1 - lam * lam')⁻¹ :=
    (norm_tsum_le_tsum_norm hsn).trans <| (hsn.tsum_le_tsum hterm_le hgeom).trans_eq <| by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hprod0 hprod1]
  refine (mul_le_mul_of_nonneg_left htsum_le (pow_nonneg (inv_nonneg.mpr hlam'0.le) m)).trans_eq ?_
  calc (lam')⁻¹ ^ m * ((C ^ 2 * lam * δ * ‖y‖ * lam' ^ m) * (1 - lam * lam')⁻¹)
      = (lam'⁻¹ ^ m * lam' ^ m) * (C ^ 2 * lam / (1 - lam * lam') * δ * ‖y‖) := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hlam'0.ne', one_pow, one_mul]

private lemma perronOp_norm_apply_le {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') (hlam'1 : lam' < 1) (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E))
    (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ) (y : ℕ →ᵇ E) (m : ℕ) :
    ‖(lam')⁻¹ ^ m • (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) -
        ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j))))‖ ≤
      (perronConst C lam lam' * δ) * ‖y‖ := by
  have hlam'0 : 0 < lam' := hlam0.trans hlam'
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam'0.le) m)]
  have hf := perronFwd_norm_le hC hlam0 hlam' Fwd hFwd D hD y m
  have hb := (perronTail_summable hC hlam0 hlam' hlam'1 Bwd hBwd D hD y m).2
  calc (lam')⁻¹ ^ m * ‖∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) -
        ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))‖
      ≤ (lam')⁻¹ ^ m * (‖∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j))‖ +
          ‖∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (inv_nonneg.mpr hlam'0.le) m)
    _ ≤ (C ^ 2 / (lam' - lam)) * δ * ‖y‖ + (C ^ 2 * lam / (1 - lam * lam')) * δ * ‖y‖ := by
        rw [mul_add]; exact add_le_add hf hb
    _ = (perronConst C lam lam' * δ) * ‖y‖ := by simp only [perronConst]; ring

private noncomputable def perronOp {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') (hlam'1 : lam' < 1) (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E))
    (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ) : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E) :=
  have hδ : 0 ≤ δ := (norm_nonneg (D 0)).trans (hD 0)
  have hKpos : 0 < perronConst C lam lam' := perronConst_pos hC hlam0 hlam' hlam'1
  LinearMap.mkContinuous
    { toFun := fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun m : ℕ ↦ (lam')⁻¹ ^ m •
          (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) -
            ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))))
        ((perronConst C lam lam' * δ) * ‖y‖)
        (perronOp_norm_apply_le hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD y)
      map_add' := fun y₁ y₂ ↦ by
        ext m
        have hs1 := (perronTail_summable hC hlam0 hlam' hlam'1 Bwd hBwd D hD y₁ m).1
        have hs2 := (perronTail_summable hC hlam0 hlam' hlam'1 Bwd hBwd D hD y₂ m).1
        change (lam')⁻¹ ^ m • (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j
            ((y₁ + y₂) j)) - ∑' j, Bwd m j (lam' ^ (m + j) • D (m + j) ((y₁ + y₂) (m + j)))) =
          (lam')⁻¹ ^ m • (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y₁ j)) -
              ∑' j, Bwd m j (lam' ^ (m + j) • D (m + j) (y₁ (m + j)))) +
          (lam')⁻¹ ^ m • (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y₂ j)) -
              ∑' j, Bwd m j (lam' ^ (m + j) • D (m + j) (y₂ (m + j))))
        simp only [add_apply, map_add, smul_add, Finset.sum_add_distrib]
        rw [hs1.tsum_add hs2, ← smul_add]; congr 1; abel
      map_smul' := fun c y ↦ by
        ext m
        change (lam')⁻¹ ^ m • (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j
            ((c • y) j)) - ∑' j, Bwd m j (lam' ^ (m + j) • D (m + j) ((c • y) (m + j)))) =
          c • ((lam')⁻¹ ^ m • (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) -
              ∑' j, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))))
        have h1 : ∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j ((c • y) j)) =
            c • ∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_apply, map_smul, smul_comm _ c]
        have h2 : ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) ((c • y) (m + j))) =
            c • ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j))) := by
          rw [← tsum_const_smul'' c]
          exact tsum_congr fun j ↦ by simp only [smul_apply, map_smul, smul_comm _ c]
        rw [h1, h2, ← smul_sub, smul_comm] }
    (perronConst C lam lam' * δ) fun y ↦ (BoundedContinuousFunction.norm_le (mul_nonneg
      (mul_nonneg hKpos.le hδ) (norm_nonneg y))).mpr
        (perronOp_norm_apply_le hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD y)

private lemma perronOp_apply {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') (hlam'1 : lam' < 1) (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E))
    (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ) (y : ℕ →ᵇ E) (m : ℕ) :
    perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD y m =
      (lam')⁻¹ ^ m • (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) -
        ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))) := rfl

private lemma norm_perronOp_le {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') (hlam'1 : lam' < 1) (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E))
    (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ) :
    ‖perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD‖ ≤ perronConst C lam lam' * δ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (perronConst_pos hC hlam0 hlam' hlam'1).le
    ((norm_nonneg (D 0)).trans (hD 0))) fun y ↦ (BoundedContinuousFunction.norm_le (mul_nonneg
      (mul_nonneg (perronConst_pos hC hlam0 hlam' hlam'1).le ((norm_nonneg (D 0)).trans (hD 0)))
      (norm_nonneg y))).mpr fun m ↦ by
        rw [perronOp_apply]
        exact perronOp_norm_apply_le hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD y m

private lemma perronOp_congr
    {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1)
    {Fwd₁ Fwd₂ Bwd₁ Bwd₂ : ℕ → ℕ → (E →L[ℝ] E)}
    {hFwd₁ : ∀ j n w, ‖Fwd₁ j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖}
    {hBwd₁ : ∀ i j w, ‖Bwd₁ i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖}
    {hFwd₂ : ∀ j n w, ‖Fwd₂ j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖}
    {hBwd₂ : ∀ i j w, ‖Bwd₂ i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖}
    {D₁ D₂ : ℕ → (E →L[ℝ] E)} {hD₁ : ∀ i, ‖D₁ i‖ ≤ δ} {hD₂ : ∀ i, ‖D₂ i‖ ≤ δ}
    (hF : ∀ j n, Fwd₁ j n = Fwd₂ j n) (hB : ∀ m j, Bwd₁ m j = Bwd₂ m j) (hD : ∀ j, D₁ j = D₂ j) :
    perronOp hC hlam0 hlam' hlam'1 Fwd₁ Bwd₁ hFwd₁ hBwd₁ D₁ hD₁ =
      perronOp hC hlam0 hlam' hlam'1 Fwd₂ Bwd₂ hFwd₂ hBwd₂ D₂ hD₂ := by
  ext y n
  rw [perronOp_apply, perronOp_apply]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [hF, hD]
  · exact tsum_congr fun j ↦ by rw [hB, hD]

private noncomputable def perronInv
    (L : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)) (hL : ‖L‖ < 1) : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E) :=
  ((Units.oneSub L hL)⁻¹ : ((ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E))ˣ)

private lemma perronInv_eq_of_op_eq {L₁ L₂ : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)}
    (hL₁ : ‖L₁‖ < 1) (hL₂ : ‖L₂‖ < 1) (heq : L₁ = L₂) :
    perronInv L₁ hL₁ = perronInv L₂ hL₂ := by
  have hu : Units.oneSub L₁ hL₁ = Units.oneSub L₂ hL₂ := by
    ext1; rw [Units.val_oneSub, Units.val_oneSub, heq]
  simp only [perronInv, hu]

private lemma perronInv_fixed_point
    (L : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)) (hL : ‖L‖ < 1) (η : ℕ →ᵇ E) :
    perronInv L hL η = η + L (perronInv L hL η) := by
  have hid : ((1 - L) * perronInv L hL) η = η := by
    have hmul : (1 - L) * perronInv L hL = 1 := by
      change (Units.oneSub L hL : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)) * ↑(Units.oneSub L hL)⁻¹ = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, one_apply_eq_self]
  have hsub : perronInv L hL η - L (perronInv L hL η) = η := by
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] using hid
  exact eq_add_of_sub_eq hsub

private lemma perronInv_eq_of_eq
    {L : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)} (hL : ‖L‖ < 1) {η y : ℕ →ᵇ E} (hy : y = η + L y) :
    y = perronInv L hL η := by
  have hsub : (1 - L) y = η := by change y - L y = η; exact sub_eq_of_eq_add hy
  have hmul : perronInv L hL * (1 - L) = 1 := by
    change (↑(Units.oneSub L hL)⁻¹ : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)) * (Units.oneSub L hL : _) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc y = (perronInv L hL * (1 - L)) y := by rw [hmul, one_apply_eq_self]
    _ = perronInv L hL ((1 - L) y) := rfl
    _ = perronInv L hL η := by rw [hsub]

private lemma norm_perronInv_le
    {L : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)} (hL : ‖L‖ ≤ 1 / 4) (η : ℕ →ᵇ E) :
    ‖perronInv L (hL.trans_lt (by norm_num)) η‖ ≤ 2 * ‖η‖ := by
  have hL1 : ‖L‖ < 1 := hL.trans_lt (by norm_num)
  set y := perronInv L hL1 η
  have hbd : ‖y‖ ≤ ‖η‖ + (1 / 4) * ‖y‖ := by
    calc ‖y‖ = ‖η + L y‖ := congrArg norm (perronInv_fixed_point L hL1 η)
      _ ≤ ‖η‖ + ‖L y‖ := norm_add_le _ _
      _ ≤ ‖η‖ + ‖L‖ * ‖y‖ := add_le_add le_rfl (L.le_opNorm y)
      _ ≤ ‖η‖ + (1 / 4) * ‖y‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hL (norm_nonneg y))
  linarith [norm_nonneg η]

private lemma perronInv_zero_sub_apply
    {L : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)} (hL : ‖L‖ < 1) (η : ℕ →ᵇ E) :
    perronInv L hL η 0 - η 0 = L (perronInv L hL η) 0 := by
  have h := congrArg (fun f : ℕ →ᵇ E ↦ f 0) (perronInv_fixed_point L hL η)
  change perronInv L hL η 0 = η 0 + L (perronInv L hL η) 0 at h
  exact sub_eq_of_eq_add' h

private lemma perronInv_proj_sub_zero
    {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1)
    (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E)) (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ)
    (hL : ‖perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD‖ < 1)
    (η : ℕ →ᵇ E) (P₀ : E →L[ℝ] E) (hkill : ∀ j w, P₀ (Bwd 0 j w) = 0) :
    P₀ (perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD) hL η 0 - η 0) = 0 := by
  set y := perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD) hL η
  rw [perronInv_zero_sub_apply hL η, perronOp_apply]
  simp only [pow_zero, one_smul, Finset.range_zero, Finset.sum_empty, zero_sub, map_neg,
    neg_eq_zero]
  have hs := (perronTail_summable hC hlam0 hlam' hlam'1 Bwd hBwd D hD y 0).1
  rw [P₀.map_tsum hs, tsum_congr fun j ↦ hkill j _, tsum_zero]

private lemma perron_scaled_eq
    {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1)
    (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E)) (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ)
    (hL : ‖perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD‖ < 1) (η : ℕ →ᵇ E) (m : ℕ) :
    let y := perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD) hL η
    let x : ℕ → E := fun n ↦ lam' ^ n • y n
    x m = lam' ^ m • η m + ∑ j ∈ Finset.range m, Fwd j (m - j - 1) (D j (x j)) -
      ∑' j : ℕ, Bwd m j (D (m + j) (x (m + j))) := by
  intro y x
  have hlam'0 : 0 < lam' := hlam0.trans hlam'
  have hfp := congrArg (fun f : ℕ →ᵇ E ↦ f m) (perronInv_fixed_point _ hL η)
  change y m = η m + perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD y m at hfp
  rw [perronOp_apply] at hfp
  have hmul : lam' ^ m * (lam')⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow]
  have hf : ∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) =
      ∑ j ∈ Finset.range m, Fwd j (m - j - 1) (D j (x j)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [x, map_smul]
  have hb : ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j))) =
      ∑' j : ℕ, Bwd m j (D (m + j) (x (m + j))) := by
    congr 1; ext j; simp only [x, map_smul]
  calc x m = lam' ^ m • y m := rfl
    _ = lam' ^ m • η m + (lam' ^ m * (lam')⁻¹ ^ m) •
          (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (lam' ^ j • D j (y j)) -
            ∑' j : ℕ, Bwd m j (lam' ^ (m + j) • D (m + j) (y (m + j)))) := by
        rw [hfp, smul_add, smul_smul]
    _ = _ := by rw [hmul, one_smul, hf, hb, add_sub_assoc]

private lemma perron_traj_step
    {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1)
    (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E)) (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ)
    (hL : ‖perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD‖ < 1)
    (η : ℕ →ᵇ E) (T : ℕ → E ≃L[ℝ] E) (P₀ Q₀ : ℕ → E →L[ℝ] E)
    (hη_step : ∀ m : ℕ, lam' ^ (m + 1) • η (m + 1) = T m (lam' ^ m • η m))
    (hFwd_zero : ∀ m w, Fwd m 0 w = P₀ m w)
    (hFwd_step : ∀ m j w, j < m → Fwd j (m + 1 - j - 1) w = T m (Fwd j (m - j - 1) w))
    (hBwd_zero : ∀ m w, T m (Bwd m 0 w) = Q₀ m w)
    (hBwd_step : ∀ m j w, T m (Bwd m (j + 1) w) = Bwd (m + 1) j w)
    (hPQ : ∀ m, P₀ m + Q₀ m = 1) (m : ℕ) :
    let y := perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD) hL η
    let x : ℕ → E := fun n ↦ lam' ^ n • y n
    x (m + 1) = T m (x m) + D m (x m) := by
  intro y x
  have hxm := perron_scaled_eq hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD hL η m
  have hxm1 := perron_scaled_eq hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD hL η (m + 1)
  change x m = lam' ^ m • η m + ∑ j ∈ Finset.range m, Fwd j (m - j - 1) (D j (x j)) -
    ∑' j : ℕ, Bwd m j (D (m + j) (x (m + j))) at hxm
  change x (m + 1) = lam' ^ (m + 1) • η (m + 1) +
    ∑ j ∈ Finset.range (m + 1), Fwd j (m + 1 - j - 1) (D j (x j)) -
    ∑' j : ℕ, Bwd (m + 1) j (D (m + 1 + j) (x (m + 1 + j))) at hxm1
  have hsum_step :
      ∑ j ∈ Finset.range (m + 1), Fwd j (m + 1 - j - 1) (D j (x j)) =
        T m (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (D j (x j))) + P₀ m (D m (x m)) := by
    rw [Finset.sum_range_succ, map_sum, show m + 1 - m - 1 = 0 by omega, hFwd_zero, add_left_inj]
    exact Finset.sum_congr rfl fun j hj ↦ hFwd_step m j _ (Finset.mem_range.mp hj)
  have hs_tail : Summable fun j : ℕ ↦ Bwd m j (D (m + j) (x (m + j))) :=
    ((perronTail_summable hC hlam0 hlam' hlam'1 Bwd hBwd D hD y m).1).congr fun j ↦ by
      simp only [x, map_smul]
  have htail_step :
      (T m : E →L[ℝ] E) (∑' j : ℕ, Bwd m j (D (m + j) (x (m + j)))) =
        Q₀ m (D m (x m)) + ∑' j : ℕ, Bwd (m + 1) j (D (m + 1 + j) (x (m + 1 + j))) := by
    rw [(T m : E →L[ℝ] E).map_tsum hs_tail,
      ((T m : E →L[ℝ] E).summable hs_tail).tsum_eq_zero_add]
    congr 1
    · exact hBwd_zero m (D m (x m))
    · exact tsum_congr fun j ↦ by rw [show m + 1 + j = m + (j + 1) by omega]; exact hBwd_step m j _
  have hPQm : P₀ m (D m (x m)) + Q₀ m (D m (x m)) = D m (x m) := by
    rw [← add_apply, hPQ m, one_apply_eq_self]
  have hTm_exp : (T m : E →L[ℝ] E) (x m) =
      T m (lam' ^ m • η m) + T m (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (D j (x j))) -
        (T m : E →L[ℝ] E) (∑' j : ℕ, Bwd m j (D (m + j) (x (m + j)))) := by
    rw [hxm, map_sub, map_add]; rfl
  rw [htail_step] at hTm_exp; rw [hxm1, hη_step m, hsum_step]
  calc T m (lam' ^ m • η m) +
        (T m (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (D j (x j))) + P₀ m (D m (x m))) -
        ∑' j : ℕ, Bwd (m + 1) j (D (m + 1 + j) (x (m + 1 + j)))
      = (T m (lam' ^ m • η m) +
          T m (∑ j ∈ Finset.range m, Fwd j (m - j - 1) (D j (x j))) -
          (Q₀ m (D m (x m)) +
            ∑' j : ℕ, Bwd (m + 1) j (D (m + 1 + j) (x (m + 1 + j))))) +
        (P₀ m (D m (x m)) + Q₀ m (D m (x m))) := by abel
    _ = (T m : E →L[ℝ] E) (x m) + D m (x m) := by rw [← hTm_exp, hPQm]
    _ = T m (x m) + D m (x m) := rfl

private lemma perron_proj_step1
    {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1)
    (Fwd Bwd : ℕ → ℕ → (E →L[ℝ] E)) (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ)
    (hL : ‖perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD‖ < 1)
    (η : ℕ →ᵇ E) (P₁ : E →L[ℝ] E) (hP₁_idem : IsIdempotentElem P₁)
    (hP₁_eta : P₁ (lam' • η 1) = lam' • η 1) (hFwd0 : ∀ w, Fwd 0 0 w = P₁ w)
    (hP₁_kill : ∀ j w, P₁ (Bwd 1 j w) = 0) :
    let y := perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD) hL η
    P₁ (lam' • y 1) = lam' • η 1 + P₁ (D 0 (y 0)) := by
  intro y
  have hy1 := perron_scaled_eq hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD hL η 1
  dsimp only at hy1
  rw [pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, one_smul, hFwd0] at hy1
  have htail1 : Summable fun j : ℕ ↦ Bwd 1 j (D (1 + j) (lam' ^ (1 + j) • y (1 + j))) :=
    ((perronTail_summable hC hlam0 hlam' hlam'1 Bwd hBwd D hD y 1).1).congr fun j ↦ by
      simp only [map_smul]
  rw [hy1, map_sub, map_add, hP₁_eta, proj_self_apply hP₁_idem, P₁.map_tsum htail1,
    tsum_congr fun j ↦ hP₁_kill j _, tsum_zero, sub_zero]

private lemma perron_shift_eq
    {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam' : lam < lam') (hlam'1 : lam' < 1)
    (Fwd Bwd Fwd' Bwd' : ℕ → ℕ → (E →L[ℝ] E))
    (hFwd : ∀ j n w, ‖Fwd j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd : ∀ i j w, ‖Bwd i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (hFwd' : ∀ j n w, ‖Fwd' j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖)
    (hBwd' : ∀ i j w, ‖Bwd' i j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖)
    (D D' : ℕ → (E →L[ℝ] E)) (hD : ∀ i, ‖D i‖ ≤ δ) (hD' : ∀ i, ‖D' i‖ ≤ δ)
    (hL : ‖perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD‖ < 1)
    (hL' : ‖perronOp hC hlam0 hlam' hlam'1 Fwd' Bwd' hFwd' hBwd' D' hD'‖ < 1)
    (η η' : ℕ →ᵇ E)
    (hFwd_eq : ∀ j n, Fwd (j + 1) n = Fwd' j n) (hBwd_eq : ∀ m j, Bwd (m + 1) j = Bwd' m j)
    (hD_eq : ∀ j, D (j + 1) = D' j)
    (hη_eq : ∀ m : ℕ, lam' ^ (m + 1) • η (m + 1) +
        Fwd 0 m (D 0 (perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD)
          hL η 0)) = lam' ^ m • η' m) :
    let y := perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD) hL η
    lam' • y 1 = perronInv (perronOp hC hlam0 hlam' hlam'1 Fwd' Bwd' hFwd' hBwd' D' hD')
      hL' η' 0 := by
  intro y
  have hlam'0 : 0 < lam' := hlam0.trans hlam'
  have hy'_bd : ∀ m : ℕ, ‖lam' • y (m + 1)‖ ≤ lam' * ‖y‖ := fun m ↦ by
    rw [norm_smul, Real.norm_of_nonneg hlam'0.le]
    exact mul_le_mul_of_nonneg_left (y.norm_coe_le_norm (m + 1)) hlam'0.le
  let y' : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m : ℕ ↦ lam' • y (m + 1)) (lam' * ‖y‖) hy'_bd
  have hy'_sol : y' = η' + perronOp hC hlam0 hlam' hlam'1 Fwd' Bwd' hFwd' hBwd' D' hD' y' := by
    ext m
    have hx_m1 := perron_scaled_eq hC hlam0 hlam' hlam'1 Fwd Bwd hFwd hBwd D hD hL η (m + 1)
    dsimp only at hx_m1
    have hsmul : ∀ j : ℕ, lam' ^ (j + 1) • y (j + 1) = lam' ^ j • y' j := fun j ↦ by
      change lam' ^ (j + 1) • y (j + 1) = lam' ^ j • (lam' • y (j + 1))
      rw [smul_smul, pow_succ', mul_comm]
    have hsum :
        ∑ j ∈ Finset.range (m + 1), Fwd j (m + 1 - j - 1) (D j (lam' ^ j • y j)) =
          Fwd 0 m (D 0 (y 0)) +
          ∑ j ∈ Finset.range m, Fwd' j (m - j - 1) (D' j (lam' ^ j • y' j)) := by
      rw [Finset.sum_range_succ', add_comm]; congr 1
      · simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, one_smul]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show m + 1 - (j + 1) - 1 = m - j - 1 by omega, hFwd_eq, hD_eq, hsmul j]
    have htail :
        ∑' j : ℕ, Bwd (m + 1) j (D (m + 1 + j) (lam' ^ (m + 1 + j) • y (m + 1 + j))) =
          ∑' j : ℕ, Bwd' m j (D' (m + j) (lam' ^ (m + j) • y' (m + j))) :=
      tsum_congr fun j ↦ by
        rw [show m + 1 + j = m + j + 1 by omega, hBwd_eq, hD_eq, hsmul (m + j)]
    rw [hsmul m, hsum, htail] at hx_m1
    have hxm : lam' ^ m • y' m =
        lam' ^ m • (η' + perronOp hC hlam0 hlam' hlam'1 Fwd' Bwd' hFwd' hBwd' D' hD' y') m := by
      rw [add_apply, hx_m1, ← add_assoc, hη_eq m, perronOp_apply]
      have hmul : lam' ^ m * (lam')⁻¹ ^ m = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow]
      simp only [smul_add, smul_sub, smul_smul, hmul, one_smul, map_smul, add_sub_assoc]
    have hinv := congrArg (fun z : E ↦ (lam' ^ m)⁻¹ • z) hxm
    simpa only [smul_smul, inv_mul_cancel₀ (pow_pos hlam'0 m).ne', one_smul] using hinv
  have hy0 := congrArg (fun f : ℕ →ᵇ E ↦ f 0) (perronInv_eq_of_eq hL' hy'_sol)
  simpa only [y', BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] using hy0

end PerronInversion

end PerronOperator

/-! ### Section 3: Invertibility and inverse-difference bounds for perturbed operators -/
section PerturbedInverses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exists_perturbed_equiv_bounds
    {A : ℤ → (E ≃L[ℝ] E)} {R eps : ℝ} (hR : 0 < R)
    (hA_bd : ∀ k : ℤ, ‖(A k : E →L[ℝ] E)‖ ≤ R ∧ ‖((A k).symm : E →L[ℝ] E)‖ ≤ R)
    (hepsR : eps ≤ (2 * R)⁻¹) {B : ℤ → (E →L[ℝ] E)}
    (hB : ∀ k : ℤ, ‖B k - (A k : E →L[ℝ] E)‖ < eps) :
    ∃ B_eq : ℤ → (E ≃L[ℝ] E), (∀ k : ℤ, (B_eq k : E →L[ℝ] E) = B k) ∧
      (∀ k : ℤ, ‖((B_eq k).symm : E →L[ℝ] E)‖ ≤ 2 * R) ∧
      (∀ k : ℤ, ‖((B_eq k).symm : E →L[ℝ] E) - ((A k).symm : E →L[ℝ] E)‖ ≤ 2 * R ^ 2 * eps) := by
  have hmul_half : ∀ k : ℤ, R * ‖B k - (A k : E →L[ℝ] E)‖ ≤ 1 / 2 := fun k ↦ by
    have h3 : R * (2 * R)⁻¹ = 1 / 2 := by field_simp [hR.ne']
    linarith [mul_le_mul_of_nonneg_left (hB k).le hR.le, mul_le_mul_of_nonneg_left hepsR hR.le]
  have hM : ∀ k : ℤ, ‖(A k : E →L[ℝ] E).inverse‖ ≤ R := fun k ↦ by
    rw [ContinuousLinearMap.inverse_equiv]; exact (hA_bd k).2
  have hinv : ∀ k : ℤ, (B k).IsInvertible := fun k ↦
    (ContinuousLinearMap.isInvertible_equiv).of_mul_norm_sub_lt (hM k)
      ((hmul_half k).trans_lt (by norm_num))
  let B_eq : ℤ → (E ≃L[ℝ] E) := fun k ↦ Classical.choose (hinv k)
  have hcoe : ∀ k : ℤ, (B_eq k : E →L[ℝ] E) = B k := fun k ↦ Classical.choose_spec (hinv k)
  have hsymm_bd : ∀ k : ℤ, ‖((B_eq k).symm : E →L[ℝ] E)‖ ≤ 2 * R := fun k ↦ by
    have hne := (ContinuousLinearMap.isInvertible_equiv (f := A k)
      ).norm_inverse_le_of_mul_norm_sub_lt (hM k) ((hmul_half k).trans_lt (by norm_num))
    rw [show (B k).inverse = ((B_eq k).symm : E →L[ℝ] E) by
      rw [← hcoe k, ContinuousLinearMap.inverse_equiv]] at hne
    exact hne.trans <| (div_le_div_of_nonneg_left hR.le (by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 - R * ‖B k - (A k : E →L[ℝ] E)‖ by linarith [hmul_half k])).trans_eq
        (by ring)
  have hdiff_bd : ∀ k : ℤ,
      ‖((B_eq k).symm : E →L[ℝ] E) - ((A k).symm : E →L[ℝ] E)‖ ≤ 2 * R ^ 2 * eps := fun k ↦ by
    have hid : ((B_eq k).symm : E →L[ℝ] E) - ((A k).symm : E →L[ℝ] E) =
        ((B_eq k).symm : E →L[ℝ] E).comp
          (((A k : E →L[ℝ] E) - B k).comp ((A k).symm : E →L[ℝ] E)) := by
      ext v
      have hv : B k ((A k).symm v) = (B_eq k : E →L[ℝ] E) ((A k).symm v) := by rw [hcoe k]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        map_sub, ContinuousLinearEquiv.apply_symm_apply, hv, ContinuousLinearEquiv.symm_apply_apply]
    rw [hid]
    have hBA : ‖(A k : E →L[ℝ] E) - B k‖ ≤ eps := by rw [norm_sub_rev]; exact (hB k).le
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
    exact (mul_le_mul (hsymm_bd k) (mul_le_mul hBA (hA_bd k).2 (norm_nonneg _)
      ((norm_nonneg _).trans hBA)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity)).trans_eq (by ring)
  exact ⟨B_eq, hcoe, hsymm_bd, hdiff_bd⟩

end PerturbedInverses

/-! ### Section 4: Kernels, conjugacy bounds, and graph helpers -/
section GraphKernels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def fwdKernelS (A : ℤ → (E ≃L[ℝ] E)) (P : ℤ → E →L[ℝ] E)
    (k : ℤ) (j n : ℕ) : E →L[ℝ] E :=
  (seqCocycleFwd A (k + (j : ℤ) + 1) n : E →L[ℝ] E).comp (P (k + (j : ℤ) + 1))

private noncomputable def bwdKernelS (A : ℤ → (E ≃L[ℝ] E)) (Q : ℤ → E →L[ℝ] E)
    (k : ℤ) (m j : ℕ) : E →L[ℝ] E :=
  (seqCocycleBwd A (k + (m : ℤ) + (j : ℤ) + 1) (j + 1) : E →L[ℝ] E).comp
    (Q (k + (m : ℤ) + (j : ℤ) + 1))

private noncomputable def fwdKernelU (A : ℤ → (E ≃L[ℝ] E)) (Q : ℤ → E →L[ℝ] E)
    (k : ℤ) (j n : ℕ) : E →L[ℝ] E :=
  (seqCocycleBwd A (k - (j : ℤ) - 1) n : E →L[ℝ] E).comp (Q (k - (j : ℤ) - 1))

private noncomputable def bwdKernelU (A : ℤ → (E ≃L[ℝ] E)) (P : ℤ → E →L[ℝ] E)
    (k : ℤ) (m j : ℕ) : E →L[ℝ] E :=
  (seqCocycleFwd A (k - (m : ℤ) - (j : ℤ) - 1) (j + 1) : E →L[ℝ] E).comp
    (P (k - (m : ℤ) - (j : ℤ) - 1))

private lemma norm_fwd_proj_le {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ}
    (hGH : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (n : ℕ) (w : E) :
    ‖seqCocycleFwd A k n (P k w)‖ ≤ C ^ 2 * lam ^ n * ‖w‖ := by
  have h2 : ‖P k w‖ ≤ C * ‖w‖ := (P k).le_opNorm w |>.trans
    (mul_le_mul_of_nonneg_right (hGH.norm_stable_proj_le k) (norm_nonneg w))
  exact ((hGH.norm_seqCocycleFwd_stable_le k n w).trans (mul_le_mul_of_nonneg_left h2
    (mul_nonneg hGH.const_pos.le (pow_nonneg hGH.rate_pos.le n)))).trans_eq (by ring)

private lemma norm_bwd_proj_le {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ}
    (hGH : HasSeqGeneralizedHyperbolicityWith A P Q C lam) (k : ℤ) (n : ℕ) (w : E) :
    ‖seqCocycleBwd A k n (Q k w)‖ ≤ C ^ 2 * lam ^ n * ‖w‖ := by
  have h2 : ‖Q k w‖ ≤ C * ‖w‖ := (Q k).le_opNorm w |>.trans
    (mul_le_mul_of_nonneg_right (hGH.norm_unstable_proj_le k) (norm_nonneg w))
  exact ((hGH.norm_seqCocycleBwd_unstable_le k n w).trans (mul_le_mul_of_nonneg_left h2
    (mul_nonneg hGH.const_pos.le (pow_nonneg hGH.rate_pos.le n)))).trans_eq (by ring)

private lemma norm_etaOf_proj_le {C lam lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') {M : ℕ → E →L[ℝ] E} (hM : ∀ m v, ‖M m v‖ ≤ C ^ 2 * lam ^ m * ‖v‖)
    {P₀ : E →L[ℝ] E} (hMP : ∀ m v, ‖M m v‖ ≤ C * lam ^ m * ‖P₀ v‖) (v : E) :
    ‖etaOf hC hlam0 hlam' M hM v‖ ≤ C * ‖P₀ v‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg hC.le (norm_nonneg _))).mpr fun m ↦
    etaOf_norm_le hlam0 hlam' (mul_nonneg hC.le (norm_nonneg _))
      (fun n ↦ (hMP n v).trans_eq (by ring)) m

private lemma norm_graphH_le [CompleteSpace E] {C lam lam' δ : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hlam' : lam < lam') (hlam'1 : lam' < 1) (hδ : 0 ≤ δ) (L : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E))
    (hL : ‖L‖ ≤ 1 / 4) (hL_bd : ‖L‖ ≤ perronConst C lam lam' * δ)
    (η : E →L[ℝ] (ℕ →ᵇ E)) (hη : ‖η‖ ≤ C ^ 2) (P₀ : E →L[ℝ] E) (hη0 : ∀ v, η v 0 = P₀ v) :
    ‖evalZeroCLM.comp ((perronInv L (hL.trans_lt (by norm_num))).comp η) - P₀‖ ≤
      2 * C ^ 2 * (perronConst C lam lam' * δ) := by
  have hK := perronConst_pos hC hlam0 hlam' hlam'1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hL1 : ‖L‖ < 1 := hL.trans_lt (by norm_num)
  set y := perronInv L hL1 (η v)
  have hsub : evalZeroCLM y - P₀ v = L y 0 := by
    rw [evalZeroCLM_apply, ← hη0 v]; exact perronInv_zero_sub_apply hL1 (η v)
  change ‖evalZeroCLM y - P₀ v‖ ≤ _; rw [hsub]
  have hy_bd : ‖y‖ ≤ 2 * (C ^ 2 * ‖v‖) := (norm_perronInv_le hL (η v)).trans
    (mul_le_mul_of_nonneg_left ((η.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg v))) (by norm_num))
  calc ‖L y 0‖ ≤ ‖L y‖ := (L y).norm_coe_le_norm 0
    _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
    _ ≤ (perronConst C lam lam' * δ) * (2 * (C ^ 2 * ‖v‖)) :=
        mul_le_mul hL_bd hy_bd (norm_nonneg y) (mul_nonneg hK.le hδ)
    _ = 2 * C ^ 2 * (perronConst C lam lam' * δ) * ‖v‖ := by ring

private lemma norm_conj_proj_le {Φ : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C C₁ : ℝ}
    (hC : 0 < C) (hΦ : ‖(Φ : E →L[ℝ] E)‖ ≤ 3 / 2)
    (hΦs : ‖(Φ.symm : E →L[ℝ] E)‖ ≤ 2) (hP : ‖P‖ ≤ C) (hC₁ : 3 * C ≤ C₁) :
    ‖(Φ : E →L[ℝ] E).comp (P.comp (Φ.symm : E →L[ℝ] E))‖ ≤ C₁ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)).trans ?_
  have h3C : ‖(Φ : E →L[ℝ] E)‖ * (‖P‖ * ‖(Φ.symm : E →L[ℝ] E)‖) ≤ 3 * C :=
    (mul_le_mul hΦ (mul_le_mul hP hΦs (norm_nonneg _) hC.le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans_eq (by ring)
  exact h3C.trans hC₁

private lemma norm_perron_cocycle_le [CompleteSpace E] {C lam' C₁ : ℝ} (hC : 0 < C)
    (hlam'0 : 0 < lam') (hC₁ : 2 * C ^ 2 ≤ C₁) {L : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)}
    (hL : ‖L‖ ≤ 1 / 4) {η : ℕ →ᵇ E} {w₁ w₂ : E} (hη : ‖η‖ ≤ C * ‖w₁‖)
    (hw₁ : ‖w₁‖ ≤ C * ‖w₂‖) (n : ℕ) :
    ‖lam' ^ n • perronInv L (hL.trans_lt (by norm_num)) η n‖ ≤ C₁ * lam' ^ n * ‖w₂‖ := by
  set y := perronInv L (hL.trans_lt (by norm_num)) η
  have hy_bd : ‖y‖ ≤ 2 * (C * (C * ‖w₂‖)) := (norm_perronInv_le hL η).trans
    (mul_le_mul_of_nonneg_left (hη.trans (mul_le_mul_of_nonneg_left hw₁ hC.le)) (by norm_num))
  calc ‖lam' ^ n • y n‖ = lam' ^ n * ‖y n‖ := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam'0.le n)]
    _ ≤ lam' ^ n * ‖y‖ := mul_le_mul_of_nonneg_left (y.norm_coe_le_norm n) (pow_nonneg hlam'0.le n)
    _ ≤ lam' ^ n * (2 * (C * (C * ‖w₂‖))) :=
        mul_le_mul_of_nonneg_left hy_bd (pow_nonneg hlam'0.le n)
    _ = 2 * C ^ 2 * lam' ^ n * ‖w₂‖ := by ring
    _ ≤ C₁ * lam' ^ n * ‖w₂‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁ (pow_nonneg hlam'0.le n)) (norm_nonneg w₂)

end GraphKernels

/-! ### Section 5: Main robustness theorem and split corollaries -/
section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Unified quantitative and periodic robustness of sequence generalized hyperbolicity:
given constants `C > 0`, `0 < lam < lam' < 1`, and `R > 0`, there exist uniform constants `C₁ > 0`
and `eps > 0` (independent of `A, P, Q, B`, and the period `m`) such that for every sequence
`A : ℤ → (E ≃L[ℝ] E)` with `‖A k‖, ‖(A k)⁻¹‖ ≤ R` satisfying sequence generalized hyperbolicity
`(P, Q, C, lam)` and every `B : ℤ → (E →L[ℝ] E)` within `eps` of `A`, `B` lifts to
`B_eq : ℤ → (E ≃L[ℝ] E)` with sequence generalized hyperbolicity `(P', Q', C₁, lam')`, preserving
any positive period `m` of `(A, P, Q)` and `B`. -/
theorem exists_seqGeneralizedHyperbolic_of_norm_sub_lt
    {C lam R lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hR : 0 < R) (hlam'_gt : lam < lam') (hlam'_lt : lam' < 1) :
    ∃ C₁ > 0, ∃ eps > 0,
      ∀ {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E},
        HasSeqGeneralizedHyperbolicityWith A P Q C lam →
        (∀ k : ℤ, ‖(A k : E →L[ℝ] E)‖ ≤ R ∧ ‖((A k).symm : E →L[ℝ] E)‖ ≤ R) →
        ∀ B : ℤ → (E →L[ℝ] E),
          (∀ k : ℤ, ‖B k - (A k : E →L[ℝ] E)‖ < eps) →
          ∃ (B_eq : ℤ → (E ≃L[ℝ] E)) (P' Q' : ℤ → E →L[ℝ] E),
            (∀ k : ℤ, (B_eq k : E →L[ℝ] E) = B k) ∧
            HasSeqGeneralizedHyperbolicityWith B_eq P' Q' C₁ lam' ∧
            (∀ m : ℕ, HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam →
              (∀ k : ℤ, B (k + (m : ℤ)) = B k) →
              HasPeriodicSeqGeneralizedHyperbolicityWith m B_eq P' Q' C₁ lam') := by
  have hlam'0 : 0 < lam' := hlam0.trans hlam'_gt
  let Ks : ℝ := perronConst C lam lam'
  have hKs : 0 < Ks := perronConst_pos hC hlam0 hlam'_gt hlam'_lt
  let Ku : ℝ := 2 * R ^ 2 * Ks
  have hKu : 0 < Ku := by positivity
  let C₁ : ℝ := max (3 * C) (2 * C ^ 2)
  let eps : ℝ := min ((2 * R)⁻¹) (min ((4 * Ks)⁻¹) (min ((4 * Ku)⁻¹) ((8 * C ^ 2 * (Ks + Ku))⁻¹)))
  have heps_pos : 0 < eps :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _), eps, heps_pos,
    fun {A P Q} hGH hA_bd B hB_close ↦ ?_⟩
  have hepsR : eps ≤ (2 * R)⁻¹ := min_le_left _ _
  have hKs_eps : Ks * eps ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hKs.le).trans_eq
      (by field_simp [hKs.ne'])
  have hKu_eps : Ks * (2 * R ^ 2 * eps) ≤ 1 / 4 := by
    have h1 : eps ≤ (4 * Ku)⁻¹ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [show Ks * (2 * R ^ 2 * eps) = Ku * eps by simp only [Ku]; ring]
    exact (mul_le_mul_of_nonneg_left h1 hKu.le).trans_eq (by field_simp [hKu.ne'])
  have hH_eps : 2 * C ^ 2 * (Ks * eps) + 2 * C ^ 2 * (Ks * (2 * R ^ 2 * eps)) ≤ 1 / 4 := by
    have h1 : eps ≤ (8 * C ^ 2 * (Ks + Ku))⁻¹ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hne : 8 * C ^ 2 * (Ks + Ku) ≠ 0 := by positivity
    rw [show 2 * C ^ 2 * (Ks * eps) + 2 * C ^ 2 * (Ks * (2 * R ^ 2 * eps)) =
      2 * C ^ 2 * (Ks + Ku) * eps by simp only [Ku]; ring]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hne]; norm_num)
  obtain ⟨B_eq, hB_coe, _, hB_symm_diff⟩ :=
    exists_perturbed_equiv_bounds hR hA_bd hepsR hB_close
  have hDs_bd : ∀ i : ℤ, ‖B i - (A i : E →L[ℝ] E)‖ ≤ eps := fun i ↦ (hB_close i).le
  have hδu : 0 ≤ 2 * R ^ 2 * eps := by positivity
  let Ds : ℤ → ℕ → E →L[ℝ] E := fun k j ↦ B (k + (j : ℤ)) - (A (k + (j : ℤ)) : E →L[ℝ] E)
  let Du : ℤ → ℕ → E →L[ℝ] E := fun k j ↦
    ((B_eq (k - (j : ℤ) - 1)).symm : E →L[ℝ] E) - ((A (k - (j : ℤ) - 1)).symm : E →L[ℝ] E)
  have hFwdS_bd : ∀ k j n w, ‖fwdKernelS A P k j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖ :=
    fun k j n w ↦ norm_fwd_proj_le hGH (k + (j : ℤ) + 1) n w
  have hBwdS_bd : ∀ k m j w, ‖bwdKernelS A Q k m j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖ :=
    fun k m j w ↦ norm_bwd_proj_le hGH (k + (m : ℤ) + (j : ℤ) + 1) (j + 1) w
  have hFwdU_bd : ∀ k j n w, ‖fwdKernelU A Q k j n w‖ ≤ C ^ 2 * lam ^ n * ‖w‖ :=
    fun k j n w ↦ norm_bwd_proj_le hGH (k - (j : ℤ) - 1) n w
  have hBwdU_bd : ∀ k m j w, ‖bwdKernelU A P k m j w‖ ≤ C ^ 2 * lam ^ (j + 1) * ‖w‖ :=
    fun k m j w ↦ norm_fwd_proj_le hGH (k - (m : ℤ) - (j : ℤ) - 1) (j + 1) w
  let Ls : ℤ → (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E) := fun k ↦ perronOp hC hlam0 hlam'_gt hlam'_lt
    (fwdKernelS A P k) (bwdKernelS A Q k) (hFwdS_bd k) (hBwdS_bd k)
    (Ds k) (fun j ↦ hDs_bd (k + (j : ℤ)))
  let Lu : ℤ → (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E) := fun k ↦ perronOp hC hlam0 hlam'_gt hlam'_lt
    (fwdKernelU A Q k) (bwdKernelU A P k) (hFwdU_bd k) (hBwdU_bd k)
    (Du k) (fun j ↦ hB_symm_diff (k - (j : ℤ) - 1))
  have hLs_op : ∀ k, ‖Ls k‖ ≤ Ks * eps := fun k ↦ norm_perronOp_le _ _ _ _ _ _ _ _ _ _
  have hLu_op : ∀ k, ‖Lu k‖ ≤ Ks * (2 * R ^ 2 * eps) := fun k ↦ norm_perronOp_le _ _ _ _ _ _ _ _ _ _
  have hLs_bd : ∀ k, ‖Ls k‖ ≤ 1 / 4 := fun k ↦ (hLs_op k).trans hKs_eps
  have hLu_bd : ∀ k, ‖Lu k‖ ≤ 1 / 4 := fun k ↦ (hLu_op k).trans hKu_eps
  have hLs1 : ∀ k, ‖Ls k‖ < 1 := fun k ↦ (hLs_bd k).trans_lt (by norm_num)
  have hLu1 : ∀ k, ‖Lu k‖ < 1 := fun k ↦ (hLu_bd k).trans_lt (by norm_num)
  let etaS : ℤ → E →L[ℝ] (ℕ →ᵇ E) := fun k ↦ etaOf hC hlam0 hlam'_gt
    (fun m ↦ (seqCocycleFwd A k m : E →L[ℝ] E).comp (P k)) (fun m w ↦ norm_fwd_proj_le hGH k m w)
  let etaU : ℤ → E →L[ℝ] (ℕ →ᵇ E) := fun k ↦ etaOf hC hlam0 hlam'_gt
    (fun m ↦ (seqCocycleBwd A k m : E →L[ℝ] E).comp (Q k)) (fun m w ↦ norm_bwd_proj_le hGH k m w)
  let Hs : ℤ → E →L[ℝ] E :=
    fun k ↦ evalZeroCLM.comp ((perronInv (Ls k) (hLs1 k)).comp (etaS k)) - P k
  let Hu : ℤ → E →L[ℝ] E :=
    fun k ↦ evalZeroCLM.comp ((perronInv (Lu k) (hLu1 k)).comp (etaU k)) - Q k
  have hetaS0 : ∀ k v, etaS k v 0 = P k v := fun k v ↦ by
    change (lam')⁻¹ ^ 0 • seqCocycleFwd A k 0 (P k v) = P k v
    rw [pow_zero, one_smul, seqCocycleFwd_zero, ContinuousLinearEquiv.refl_apply]
  have hetaU0 : ∀ k v, etaU k v 0 = Q k v := fun k v ↦ by
    change (lam')⁻¹ ^ 0 • seqCocycleBwd A k 0 (Q k v) = Q k v
    rw [pow_zero, one_smul, seqCocycleBwd_zero, ContinuousLinearEquiv.refl_apply]
  have hHs_bd : ∀ k, ‖Hs k‖ ≤ 2 * C ^ 2 * (Ks * eps) := fun k ↦ norm_graphH_le hC hlam0 hlam'_gt
    hlam'_lt heps_pos.le (Ls k) (hLs_bd k) (hLs_op k) (etaS k) (norm_etaOf_le _ _ _ _ _)
    (P k) (hetaS0 k)
  have hHu_bd : ∀ k, ‖Hu k‖ ≤ 2 * C ^ 2 * (Ks * (2 * R ^ 2 * eps)) := fun k ↦ norm_graphH_le hC
    hlam0 hlam'_gt hlam'_lt hδu (Lu k) (hLu_bd k) (hLu_op k) (etaU k) (norm_etaOf_le _ _ _ _ _)
    (Q k) (hetaU0 k)
  have hys0 : ∀ k v, P k v + Hs k v = perronInv (Ls k) (hLs1 k) (etaS k v) 0 := fun k v ↦ by
    simp only [Hs, sub_apply, ContinuousLinearMap.comp_apply, evalZeroCLM_apply]; abel
  have hyu0 : ∀ k v, Q k v + Hu k v = perronInv (Lu k) (hLu1 k) (etaU k v) 0 := fun k v ↦ by
    simp only [Hu, sub_apply, ContinuousLinearMap.comp_apply, evalZeroCLM_apply]; abel
  have hHsP : ∀ k v, Hs k (P k v) = Hs k v := fun k v ↦ by
    have heta : etaS k (P k v) = etaS k v := by
      ext m; change (lam')⁻¹ ^ m • seqCocycleFwd A k m (P k (P k v)) = _
      rw [proj_self_apply (hGH.isIdempotentElem_stable k)]; rfl
    simp only [Hs, sub_apply, ContinuousLinearMap.comp_apply, evalZeroCLM_apply, heta,
      proj_self_apply (hGH.isIdempotentElem_stable k)]
  have hHuQ : ∀ k v, Hu k (Q k v) = Hu k v := fun k v ↦ by
    have heta : etaU k (Q k v) = etaU k v := by
      ext m; change (lam')⁻¹ ^ m • seqCocycleBwd A k m (Q k (Q k v)) = _
      rw [proj_self_apply (hGH.isIdempotentElem_unstable k)]; rfl
    simp only [Hu, sub_apply, ContinuousLinearMap.comp_apply, evalZeroCLM_apply, heta,
      proj_self_apply (hGH.isIdempotentElem_unstable k)]
  have hPHs : ∀ k v, P k (Hs k v) = 0 := fun k v ↦ by
    have h0 : Hs k v = perronInv (Ls k) (hLs1 k) (etaS k v) 0 - etaS k v 0 := by
      simp only [Hs, sub_apply, ContinuousLinearMap.comp_apply, evalZeroCLM_apply, hetaS0 k v]
    rw [h0]
    exact perronInv_proj_sub_zero hC hlam0 hlam'_gt hlam'_lt (fwdKernelS A P k) (bwdKernelS A Q k)
      (hFwdS_bd k) (hBwdS_bd k) (Ds k) (fun j ↦ hDs_bd (k + (j : ℤ))) (hLs1 k) (etaS k v) (P k)
      fun j w ↦ by
        simp only [bwdKernelS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Nat.cast_zero, add_zero]
        have hQ := hGH.seqCocycleBwd_unstable_proj_eq (k + (j : ℤ) + 1) (j + 1) w
        rw [show k + (j : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) = k by push_cast; ring] at hQ
        rw [← hQ]; exact proj_compl_apply_left (hGH.isIdempotentElem_stable k)
          (hGH.proj_add_proj_eq_one k) _
  have hQHu : ∀ k v, Q k (Hu k v) = 0 := fun k v ↦ by
    have h0 : Hu k v = perronInv (Lu k) (hLu1 k) (etaU k v) 0 - etaU k v 0 := by
      simp only [Hu, sub_apply, ContinuousLinearMap.comp_apply, evalZeroCLM_apply, hetaU0 k v]
    rw [h0]
    exact perronInv_proj_sub_zero hC hlam0 hlam'_gt hlam'_lt (fwdKernelU A Q k) (bwdKernelU A P k)
      (hFwdU_bd k) (hBwdU_bd k) (Du k) (fun j ↦ hB_symm_diff (k - (j : ℤ) - 1)) (hLu1 k)
      (etaU k v) (Q k) fun j w ↦ by
        simp only [bwdKernelU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Nat.cast_zero, sub_zero]
        have hP := hGH.seqCocycleFwd_stable_proj_eq (k - (j : ℤ) - 1) (j + 1) w
        rw [show k - (j : ℤ) - 1 + ((j + 1 : ℕ) : ℤ) = k by push_cast; ring] at hP
        rw [← hP]; exact proj_compl_apply_right (hGH.isIdempotentElem_stable k)
          (hGH.proj_add_proj_eq_one k) _
  have hs_step : ∀ k v m,
      lam' ^ (m + 1) • perronInv (Ls k) (hLs1 k) (etaS k v) (m + 1) =
        B (k + (m : ℤ)) (lam' ^ m • perronInv (Ls k) (hLs1 k) (etaS k v) m) := fun k v m ↦ by
    have hst := perron_traj_step hC hlam0 hlam'_gt hlam'_lt (fwdKernelS A P k) (bwdKernelS A Q k)
      (hFwdS_bd k) (hBwdS_bd k) (Ds k) (fun j ↦ hDs_bd (k + (j : ℤ))) (hLs1 k) (etaS k v)
      (fun j ↦ A (k + (j : ℤ))) (fun j ↦ P (k + (j : ℤ) + 1)) (fun j ↦ Q (k + (j : ℤ) + 1))
      (fun j ↦ by
        change lam' ^ (j + 1) • ((lam')⁻¹ ^ (j + 1) • seqCocycleFwd A k (j + 1) (P k v)) =
          A (k + (j : ℤ)) (lam' ^ j • ((lam')⁻¹ ^ j • seqCocycleFwd A k j (P k v)))
        simp only [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow, one_smul,
          seqCocycleFwd_succ])
      (fun j w ↦ by simp only [fwdKernelS, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, seqCocycleFwd_zero, ContinuousLinearEquiv.refl_apply])
      (fun m' j w hj ↦ by
        simp only [fwdKernelS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          show m' + 1 - j - 1 = (m' - j - 1) + 1 by omega, seqCocycleFwd_succ,
          show k + (j : ℤ) + 1 + ((m' - j - 1 : ℕ) : ℤ) = k + (m' : ℤ) by omega])
      (fun m' w ↦ by
        simp only [bwdKernelS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Nat.cast_zero, add_zero, zero_add, seqCocycleBwd_succ,
          show k + (m' : ℤ) + 1 - ((0 + 1 : ℕ) : ℤ) = k + (m' : ℤ) by push_cast; ring,
          seqCocycleBwd_zero, ContinuousLinearEquiv.refl_apply,
          ContinuousLinearEquiv.apply_symm_apply])
      (fun m' j w ↦ by
        simp only [bwdKernelS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          seqCocycleBwd_succ,
          show k + (m' : ℤ) + ((j + 1 : ℕ) : ℤ) + 1 - (((j + 1) + 1 : ℕ) : ℤ) =
            k + (m' : ℤ) by push_cast; ring,
          ContinuousLinearEquiv.apply_symm_apply,
          show k + ((m' + 1 : ℕ) : ℤ) + (j : ℤ) + 1 =
            k + (m' : ℤ) + ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring])
      (fun m' ↦ hGH.proj_add_proj_eq_one (k + (m' : ℤ) + 1)) m
    dsimp only at hst; rw [hst]; simp only [Ds, sub_apply, ContinuousLinearEquiv.coe_coe]; abel
  have hu_step : ∀ k v m,
      lam' ^ (m + 1) • perronInv (Lu k) (hLu1 k) (etaU k v) (m + 1) =
        (B_eq (k - (m : ℤ) - 1)).symm (lam' ^ m • perronInv (Lu k) (hLu1 k) (etaU k v) m) :=
    fun k v m ↦ by
    have hst := perron_traj_step hC hlam0 hlam'_gt hlam'_lt (fwdKernelU A Q k) (bwdKernelU A P k)
      (hFwdU_bd k) (hBwdU_bd k) (Du k) (fun j ↦ hB_symm_diff (k - (j : ℤ) - 1)) (hLu1 k) (etaU k v)
      (fun j ↦ (A (k - (j : ℤ) - 1)).symm) (fun j ↦ Q (k - (j : ℤ) - 1))
      (fun j ↦ P (k - (j : ℤ) - 1))
      (fun j ↦ by
        change lam' ^ (j + 1) • ((lam')⁻¹ ^ (j + 1) • seqCocycleBwd A k (j + 1) (Q k v)) =
          (A (k - (j : ℤ) - 1)).symm (lam' ^ j • ((lam')⁻¹ ^ j • seqCocycleBwd A k j (Q k v)))
        simp only [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow, one_smul,
          seqCocycleBwd_succ, show k - ((j + 1 : ℕ) : ℤ) = k - (j : ℤ) - 1 by push_cast; ring])
      (fun j w ↦ by simp only [fwdKernelU, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, seqCocycleBwd_zero, ContinuousLinearEquiv.refl_apply])
      (fun m' j w hj ↦ by
        simp only [fwdKernelU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          show m' + 1 - j - 1 = (m' - j - 1) + 1 by omega, seqCocycleBwd_succ,
          show k - (j : ℤ) - 1 - (((m' - j - 1) + 1 : ℕ) : ℤ) = k - (m' : ℤ) - 1 by
            push_cast; omega])
      (fun m' w ↦ by
        simp only [bwdKernelU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Nat.cast_zero, sub_zero, zero_add, seqCocycleFwd_succ, add_zero, seqCocycleFwd_zero,
          ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_apply_apply])
      (fun m' j w ↦ by
        simp only [bwdKernelU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          seqCocycleFwd_succ,
          show k - (m' : ℤ) - ((j + 1 : ℕ) : ℤ) - 1 + ((j + 1 : ℕ) : ℤ) =
            k - (m' : ℤ) - 1 by push_cast; ring,
          ContinuousLinearEquiv.symm_apply_apply,
          show k - ((m' + 1 : ℕ) : ℤ) - (j : ℤ) - 1 =
            k - (m' : ℤ) - ((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring])
      (fun m' ↦ by rw [add_comm]; exact hGH.proj_add_proj_eq_one (k - (m' : ℤ) - 1)) m
    dsimp only at hst; rw [hst]; simp only [Du, sub_apply, ContinuousLinearEquiv.coe_coe]; abel
  have hHs_shift : ∀ k v, ∃ z : E, B k (P k v + Hs k v) = P (k + 1) z + Hs (k + 1) (P (k + 1) z) :=
    fun k v ↦ by
      set y := perronInv (Ls k) (hLs1 k) (etaS k v)
      have hx1 : lam' • y 1 = B k (P k v + Hs k v) := by
        have hs0 := hs_step k v 0
        rwa [Nat.cast_zero, add_zero, pow_zero, pow_one, one_smul, ← hys0 k v] at hs0
      refine ⟨lam' • y 1, ?_⟩
      have hP1 : P (k + 1) (lam' • y 1) = A k (P k v) + P (k + 1) (Ds k 0 (y 0)) := by
        have heta1 : lam' • etaS k v 1 = A k (P k v) := by
          change lam' • ((lam')⁻¹ ^ 1 • seqCocycleFwd A k 1 (P k v)) = A k (P k v)
          rw [pow_one, smul_smul, mul_inv_cancel₀ hlam'0.ne', one_smul, seqCocycleFwd_one]
        have hstep1 := perron_proj_step1 hC hlam0 hlam'_gt hlam'_lt
          (fwdKernelS A P k) (bwdKernelS A Q k) (hFwdS_bd k) (hBwdS_bd k)
          (Ds k) (fun j ↦ hDs_bd (k + (j : ℤ))) (hLs1 k) (etaS k v) (P (k + 1))
          (hGH.isIdempotentElem_stable (k + 1)) (by rw [heta1]; exact hGH.stable_invariant k v)
          (fun w ↦ by simp only [fwdKernelS, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, Nat.cast_zero, add_zero, seqCocycleFwd_zero,
            ContinuousLinearEquiv.refl_apply])
          (fun j w ↦ by
            simp only [bwdKernelS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
            have hQ := hGH.seqCocycleBwd_unstable_proj_eq (k + (1 : ℕ) + (j : ℤ) + 1) (j + 1) w
            rw [show k + ((1 : ℕ) : ℤ) + (j : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) = k + 1 by
              push_cast; ring] at hQ
            rw [← hQ]; exact proj_compl_apply_left (hGH.isIdempotentElem_stable (k + 1))
              (hGH.proj_add_proj_eq_one (k + 1)) _)
        rwa [heta1] at hstep1
      have hsh := perron_shift_eq hC hlam0 hlam'_gt hlam'_lt
        (fwdKernelS A P k) (bwdKernelS A Q k) (fwdKernelS A P (k + 1)) (bwdKernelS A Q (k + 1))
        (hFwdS_bd k) (hBwdS_bd k) (hFwdS_bd (k + 1)) (hBwdS_bd (k + 1))
        (Ds k) (Ds (k + 1)) (fun j ↦ hDs_bd (k + (j : ℤ))) (fun j ↦ hDs_bd (k + 1 + (j : ℤ)))
        (hLs1 k) (hLs1 (k + 1)) (etaS k v) (etaS (k + 1) (lam' • y 1))
        (fun j n ↦ by simp only [fwdKernelS,
          show k + ((j + 1 : ℕ) : ℤ) + 1 = k + 1 + (j : ℤ) + 1 by push_cast; ring])
        (fun m j ↦ by simp only [bwdKernelS,
          show k + ((m + 1 : ℕ) : ℤ) + (j : ℤ) + 1 = k + 1 + (m : ℤ) + (j : ℤ) + 1 by
            push_cast; ring])
        (fun j ↦ by simp only [Ds, show k + ((j + 1 : ℕ) : ℤ) = k + 1 + (j : ℤ) by
          push_cast; ring])
        (fun m ↦ by
          have heta1 : lam' ^ (m + 1) • etaS k v (m + 1) =
              seqCocycleFwd A (k + 1) m (A k (P k v)) := by
            change lam' ^ (m + 1) • ((lam')⁻¹ ^ (m + 1) • seqCocycleFwd A k (m + 1) (P k v)) = _
            rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow, one_smul,
              seqCocycleFwd_succ_left, ContinuousLinearEquiv.trans_apply]
          have heta2 : lam' ^ m • etaS (k + 1) (lam' • y 1) m =
              seqCocycleFwd A (k + 1) m (P (k + 1) (lam' • y 1)) := by
            change lam' ^ m •
                ((lam')⁻¹ ^ m • seqCocycleFwd A (k + 1) m (P (k + 1) (lam' • y 1))) = _
            rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow, one_smul]
          change lam' ^ (m + 1) • etaS k v (m + 1) + fwdKernelS A P k 0 m (Ds k 0 (y 0)) =
            lam' ^ m • etaS (k + 1) (lam' • y 1) m
          rw [heta1, heta2]
          simp only [fwdKernelS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            Nat.cast_zero, add_zero, ← map_add, ← hP1])
      change lam' • y 1 = perronInv (Ls (k + 1)) (hLs1 (k + 1)) (etaS (k + 1) (lam' • y 1)) 0 at hsh
      rw [← hx1, hHsP (k + 1) (lam' • y 1), hys0 (k + 1) (lam' • y 1), ← hsh]
  have hHu_shift : ∀ k v,
      ∃ z : E, (B_eq k).symm (Q (k + 1) v + Hu (k + 1) v) = Q k z + Hu k (Q k z) := fun k v ↦ by
    set y := perronInv (Lu (k + 1)) (hLu1 (k + 1)) (etaU (k + 1) v)
    have hu1 : lam' • y 1 = (B_eq k).symm (Q (k + 1) v + Hu (k + 1) v) := by
      have hu0 := hu_step (k + 1) v 0
      rwa [Nat.cast_zero, sub_zero, add_sub_cancel_right, pow_zero, pow_one, one_smul,
        ← hyu0 (k + 1) v] at hu0
    refine ⟨lam' • y 1, ?_⟩
    have hQ0 : Q k (lam' • y 1) = (A k).symm (Q (k + 1) v) + Q k (Du (k + 1) 0 (y 0)) := by
      have heta1 : lam' • etaU (k + 1) v 1 = (A k).symm (Q (k + 1) v) := by
        change lam' • ((lam')⁻¹ ^ 1 • seqCocycleBwd A (k + 1) 1 (Q (k + 1) v)) =
          (A k).symm (Q (k + 1) v)
        rw [pow_one, smul_smul, mul_inv_cancel₀ hlam'0.ne', one_smul, seqCocycleBwd_one,
          add_sub_cancel_right]
      have hstep1 := perron_proj_step1 hC hlam0 hlam'_gt hlam'_lt
        (fwdKernelU A Q (k + 1)) (bwdKernelU A P (k + 1)) (hFwdU_bd (k + 1)) (hBwdU_bd (k + 1))
        (Du (k + 1)) (fun j ↦ hB_symm_diff (k + 1 - (j : ℤ) - 1)) (hLu1 (k + 1))
        (etaU (k + 1) v) (Q k) (hGH.isIdempotentElem_unstable k)
        (by rw [heta1]; exact hGH.unstable_invariant k v)
        (fun w ↦ by simp only [fwdKernelU, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, Nat.cast_zero, sub_zero, add_sub_cancel_right,
          seqCocycleBwd_zero, ContinuousLinearEquiv.refl_apply])
        (fun j w ↦ by
          simp only [bwdKernelU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
          have hP := hGH.seqCocycleFwd_stable_proj_eq (k + 1 - ((1 : ℕ) : ℤ) - (j : ℤ) - 1)
            (j + 1) w
          rw [show k + 1 - ((1 : ℕ) : ℤ) - (j : ℤ) - 1 + ((j + 1 : ℕ) : ℤ) = k by
            push_cast; ring] at hP
          rw [← hP]; exact proj_compl_apply_right (hGH.isIdempotentElem_stable k)
            (hGH.proj_add_proj_eq_one k) _)
      rwa [heta1] at hstep1
    have hsh := perron_shift_eq hC hlam0 hlam'_gt hlam'_lt
      (fwdKernelU A Q (k + 1)) (bwdKernelU A P (k + 1)) (fwdKernelU A Q k) (bwdKernelU A P k)
      (hFwdU_bd (k + 1)) (hBwdU_bd (k + 1)) (hFwdU_bd k) (hBwdU_bd k)
      (Du (k + 1)) (Du k) (fun j ↦ hB_symm_diff (k + 1 - (j : ℤ) - 1))
      (fun j ↦ hB_symm_diff (k - (j : ℤ) - 1)) (hLu1 (k + 1)) (hLu1 k)
      (etaU (k + 1) v) (etaU k (lam' • y 1))
      (fun j n ↦ by simp only [fwdKernelU,
        show k + 1 - ((j + 1 : ℕ) : ℤ) - 1 = k - (j : ℤ) - 1 by push_cast; ring])
      (fun m j ↦ by simp only [bwdKernelU,
        show k + 1 - ((m + 1 : ℕ) : ℤ) - (j : ℤ) - 1 = k - (m : ℤ) - (j : ℤ) - 1 by
          push_cast; ring])
      (fun j ↦ by simp only [Du,
        show k + 1 - ((j + 1 : ℕ) : ℤ) - 1 = k - (j : ℤ) - 1 by push_cast; ring])
      (fun m ↦ by
        have heta1 : lam' ^ (m + 1) • etaU (k + 1) v (m + 1) =
            seqCocycleBwd A k m ((A k).symm (Q (k + 1) v)) := by
          change lam' ^ (m + 1) •
              ((lam')⁻¹ ^ (m + 1) • seqCocycleBwd A (k + 1) (m + 1) (Q (k + 1) v)) = _
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow, one_smul,
            seqCocycleBwd_succ_left, ContinuousLinearEquiv.trans_apply, add_sub_cancel_right]
        have heta2 : lam' ^ m • etaU k (lam' • y 1) m =
            seqCocycleBwd A k m (Q k (lam' • y 1)) := by
          change lam' ^ m • ((lam')⁻¹ ^ m • seqCocycleBwd A k m (Q k (lam' • y 1))) = _
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam'0.ne', one_pow, one_smul]
        change lam' ^ (m + 1) • etaU (k + 1) v (m + 1) +
            fwdKernelU A Q (k + 1) 0 m (Du (k + 1) 0 (y 0)) =
          lam' ^ m • etaU k (lam' • y 1) m
        rw [heta1, heta2]
        simp only [fwdKernelU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          Nat.cast_zero, sub_zero, add_sub_cancel_right, ← map_add, ← hQ0])
    change lam' • y 1 = perronInv (Lu k) (hLu1 k) (etaU k (lam' • y 1)) 0 at hsh
    rw [← hu1, hHuQ k (lam' • y 1), hyu0 k (lam' • y 1), ← hsh]
  let Δ : ℤ → E →L[ℝ] E := fun k ↦ -(Hs k + Hu k)
  have hΔ_bd : ∀ k : ℤ, ‖Δ k‖ ≤ 1 / 4 := fun k ↦ by
    dsimp only [Δ]; rw [norm_neg]
    exact (norm_add_le _ _).trans ((add_le_add (hHs_bd k) (hHu_bd k)).trans hH_eps)
  have hΔ1 : ∀ k : ℤ, ‖Δ k‖ < 1 := fun k ↦ (hΔ_bd k).trans_lt (by norm_num)
  let Φ : ℤ → (E ≃L[ℝ] E) := fun k ↦ ContinuousLinearEquiv.ofUnit (Units.oneSub (Δ k) (hΔ1 k))
  have hΦ_coe : ∀ k : ℤ, (Φ k : E →L[ℝ] E) = 1 + Hs k + Hu k := fun k ↦ by
    change (Units.oneSub (Δ k) (hΔ1 k) : E →L[ℝ] E) = 1 + Hs k + Hu k
    rw [Units.val_oneSub]; simp only [Δ, sub_neg_eq_add, add_assoc]
  have hΦ_norm : ∀ k : ℤ, ‖(Φ k : E →L[ℝ] E)‖ ≤ 3 / 2 := fun k ↦ by
    change ‖(Units.oneSub (Δ k) (hΔ1 k) : E →L[ℝ] E)‖ ≤ 3 / 2
    rw [Units.val_oneSub]
    have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (by linarith [hΔ_bd k])
  have hΦ_symm_norm : ∀ k : ℤ, ‖((Φ k).symm : E →L[ℝ] E)‖ ≤ 2 := fun k ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    change ‖(Φ k).symm w‖ ≤ 2 * ‖w‖
    set v := (Φ k).symm w
    have hΦv : v - Δ k v = w := by
      have hvw : (Φ k : E →L[ℝ] E) v = w := (Φ k).apply_symm_apply w
      change (Units.oneSub (Δ k) (hΔ1 k) : E →L[ℝ] E) v = w at hvw
      rwa [Units.val_oneSub, sub_apply, one_apply_eq_self] at hvw
    have hv_eq : v = w + Δ k v := eq_add_of_sub_eq hΦv
    have hdv : ‖Δ k v‖ ≤ (1 / 4) * ‖v‖ :=
      ((Δ k).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hΔ_bd k) (norm_nonneg v))
    have hle : ‖v‖ ≤ ‖w‖ + (1 / 4) * ‖v‖ :=
      (congrArg norm hv_eq ▸ norm_add_le w (Δ k v)).trans (add_le_add le_rfl hdv)
    linarith [norm_nonneg w]
  have hΦ_P : ∀ k v, (Φ k) (P k v) = P k v + Hs k v := fun k v ↦ by
    change (Φ k : E →L[ℝ] E) (P k v) = P k v + Hs k v
    rw [hΦ_coe, add_apply, add_apply, one_apply_eq_self, hHsP k v,
      ← hHuQ k (P k v), proj_compl_apply_right (hGH.isIdempotentElem_stable k)
        (hGH.proj_add_proj_eq_one k) v, map_zero, add_zero]
  have hΦ_Q : ∀ k v, (Φ k) (Q k v) = Q k v + Hu k v := fun k v ↦ by
    change (Φ k : E →L[ℝ] E) (Q k v) = Q k v + Hu k v
    rw [hΦ_coe, add_apply, add_apply, one_apply_eq_self, hHuQ k v,
      ← hHsP k (Q k v), proj_compl_apply_left (hGH.isIdempotentElem_stable k)
        (hGH.proj_add_proj_eq_one k) v, map_zero, add_zero]
  let P' : ℤ → E →L[ℝ] E := fun k ↦ (Φ k : E →L[ℝ] E).comp ((P k).comp ((Φ k).symm : E →L[ℝ] E))
  let Q' : ℤ → E →L[ℝ] E := fun k ↦ (Φ k : E →L[ℝ] E).comp ((Q k).comp ((Φ k).symm : E →L[ℝ] E))
  have hGH' : HasSeqGeneralizedHyperbolicityWith B_eq P' Q' C₁ lam' := by
    refine hasSeqGeneralizedHyperbolicityWith_iff.mpr
      ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), hlam'0, hlam'_lt, fun k ↦ ?_,
        fun k w ↦ ?_, fun k w ↦ ?_, fun k n w ↦ ?_, fun k n w ↦ ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [IsIdempotentElem]; ext v
        simp only [P', mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
          proj_self_apply (hGH.isIdempotentElem_stable k)]
      · rw [IsIdempotentElem]; ext v
        simp only [Q', mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
          proj_self_apply (hGH.isIdempotentElem_unstable k)]
      · ext v
        change (Φ k) (P k ((Φ k).symm v)) + (Φ k) (Q k ((Φ k).symm v)) = v
        rw [← map_add, ← add_apply, hGH.proj_add_proj_eq_one k, one_apply_eq_self,
          (Φ k).apply_symm_apply]
      · exact norm_conj_proj_le hC (hΦ_norm k) (hΦ_symm_norm k) (hGH.norm_stable_proj_le k)
          (le_max_left _ _)
      · exact norm_conj_proj_le hC (hΦ_norm k) (hΦ_symm_norm k) (hGH.norm_unstable_proj_le k)
          (le_max_left _ _)
    · set v := (Φ k).symm w
      have hPw : P' k w = P k v + Hs k v := hΦ_P k v
      have hBeq : B_eq k (P' k w) = B k (P' k w) := by rw [← hB_coe k]; rfl
      rw [hBeq, hPw]
      obtain ⟨z, hz⟩ := hHs_shift k v
      rw [hz, hHsP (k + 1) z, ← hΦ_P (k + 1) z]
      change P' (k + 1) ((Φ (k + 1)) (P (k + 1) z)) = (Φ (k + 1)) (P (k + 1) z)
      simp only [P', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply,
        proj_self_apply (hGH.isIdempotentElem_stable (k + 1))]
    · set v := (Φ (k + 1)).symm w
      rw [show Q' (k + 1) w = Q (k + 1) v + Hu (k + 1) v from hΦ_Q (k + 1) v]
      obtain ⟨z, hz⟩ := hHu_shift k v
      rw [hz, hHuQ k z, ← hΦ_Q k z]
      simp only [Q', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, proj_self_apply (hGH.isIdempotentElem_unstable k)]
    · set v := (Φ k).symm w
      have hPw : P' k w = P k v + Hs k v := hΦ_P k v
      let y := perronInv (Ls k) (hLs1 k) (etaS k v)
      let x : ℕ → E := fun j ↦ lam' ^ j • y j
      have hx_step : ∀ j : ℕ, x (j + 1) = B_eq (k + (j : ℤ)) (x j) := fun j ↦ by
        have hBj : (B_eq (k + (j : ℤ)) : E →L[ℝ] E) = B (k + (j : ℤ)) := hB_coe _
        change x (j + 1) = (B_eq (k + (j : ℤ)) : E →L[ℝ] E) (x j)
        rw [hBj]; exact hs_step k v j
      have hcoc : seqCocycleFwd B_eq k n (P' k w) = x n := by
        rw [show P' k w = x 0 by change _ = lam' ^ 0 • y 0; rw [pow_zero, one_smul, ← hys0 k v,
          hPw]]
        exact seqCocycleFwd_eq_of_step hx_step n
      have hPv_bd : ‖P k v‖ ≤ C * ‖P' k w‖ := by
        rw [show P k v = P k (P' k w) by
          rw [hPw, map_add, proj_self_apply (hGH.isIdempotentElem_stable k), hPHs k v, add_zero]]
        exact (P k).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hGH.norm_stable_proj_le k) (norm_nonneg _))
      rw [hcoc]; exact norm_perron_cocycle_le hC hlam'0 (le_max_right _ _) (hLs_bd k)
        (norm_etaOf_proj_le hC hlam0 hlam'_gt (fun m x ↦ norm_fwd_proj_le hGH k m x)
          (fun m x ↦ hGH.norm_seqCocycleFwd_stable_le k m x) v) hPv_bd n
    · set v := (Φ k).symm w
      have hQw : Q' k w = Q k v + Hu k v := hΦ_Q k v
      let y := perronInv (Lu k) (hLu1 k) (etaU k v)
      let u : ℕ → E := fun j ↦ lam' ^ j • y j
      have hcoc : seqCocycleBwd B_eq k n (Q' k w) = u n := by
        rw [show Q' k w = u 0 by change _ = lam' ^ 0 • y 0; rw [pow_zero, one_smul, ← hyu0 k v,
          hQw]]
        exact seqCocycleBwd_eq_of_step (hu_step k v) n
      have hQv_bd : ‖Q k v‖ ≤ C * ‖Q' k w‖ := by
        rw [show Q k v = Q k (Q' k w) by
          rw [hQw, map_add, proj_self_apply (hGH.isIdempotentElem_unstable k), hQHu k v, add_zero]]
        exact (Q k).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hGH.norm_unstable_proj_le k) (norm_nonneg _))
      rw [hcoc]; exact norm_perron_cocycle_le hC hlam'0 (le_max_right _ _) (hLu_bd k)
        (norm_etaOf_proj_le hC hlam0 hlam'_gt (fun m x ↦ norm_bwd_proj_le hGH k m x)
          (fun m x ↦ hGH.norm_seqCocycleBwd_unstable_le k m x) v) hQv_bd n
  refine ⟨B_eq, P', Q', hB_coe, hGH', fun m hper hB_per ↦ ?_⟩
  have hA_per := hper.periodic_op
  have hP_per := hper.periodic_stable_proj
  have hQ_per := hper.periodic_unstable_proj
  have hB_eq_per : ∀ k : ℤ, B_eq (k + (m : ℤ)) = B_eq k := fun k ↦ by
    ext v
    have h1 : (B_eq (k + (m : ℤ)) : E →L[ℝ] E) v = B (k + (m : ℤ)) v := by rw [hB_coe]
    have h2 : (B_eq k : E →L[ℝ] E) v = B k v := by rw [hB_coe]
    change (B_eq (k + (m : ℤ)) : E →L[ℝ] E) v = (B_eq k : E →L[ℝ] E) v
    rw [h1, h2, hB_per k]
  have hetaS_per : ∀ k : ℤ, etaS (k + (m : ℤ)) = etaS k := fun k ↦ by
    ext v n
    change (lam')⁻¹ ^ n • seqCocycleFwd A (k + (m : ℤ)) n (P (k + (m : ℤ)) v) =
      (lam')⁻¹ ^ n • seqCocycleFwd A k n (P k v)
    rw [seqCocycleFwd_add_period hA_per, hP_per k]
  have hetaU_per : ∀ k : ℤ, etaU (k + (m : ℤ)) = etaU k := fun k ↦ by
    ext v n
    change (lam')⁻¹ ^ n • seqCocycleBwd A (k + (m : ℤ)) n (Q (k + (m : ℤ)) v) =
      (lam')⁻¹ ^ n • seqCocycleBwd A k n (Q k v)
    rw [seqCocycleBwd_add_period hA_per, hQ_per k]
  have hLs_per : ∀ k : ℤ, Ls (k + (m : ℤ)) = Ls k := fun k ↦
    perronOp_congr hC hlam0 hlam'_gt hlam'_lt
      (fun j n ↦ by
        simp only [fwdKernelS, show k + (m : ℤ) + (j : ℤ) + 1 = (k + (j : ℤ) + 1) + (m : ℤ) by
          ring, seqCocycleFwd_add_period hA_per, hP_per])
      (fun n j ↦ by
        simp only [bwdKernelS, show k + (m : ℤ) + (n : ℤ) + (j : ℤ) + 1 =
          (k + (n : ℤ) + (j : ℤ) + 1) + (m : ℤ) by ring, seqCocycleBwd_add_period hA_per, hQ_per])
      (fun j ↦ by
        simp only [Ds, show k + (m : ℤ) + (j : ℤ) = (k + (j : ℤ)) + (m : ℤ) by ring,
          hB_per, hA_per])
  have hLu_per : ∀ k : ℤ, Lu (k + (m : ℤ)) = Lu k := fun k ↦
    perronOp_congr hC hlam0 hlam'_gt hlam'_lt
      (fun j n ↦ by
        simp only [fwdKernelU, show k + (m : ℤ) - (j : ℤ) - 1 = (k - (j : ℤ) - 1) + (m : ℤ) by
          ring, seqCocycleBwd_add_period hA_per, hQ_per])
      (fun n j ↦ by
        simp only [bwdKernelU, show k + (m : ℤ) - (n : ℤ) - (j : ℤ) - 1 =
          (k - (n : ℤ) - (j : ℤ) - 1) + (m : ℤ) by ring, seqCocycleFwd_add_period hA_per, hP_per])
      (fun j ↦ by
        simp only [Du, show k + (m : ℤ) - (j : ℤ) - 1 = (k - (j : ℤ) - 1) + (m : ℤ) by ring,
          hB_eq_per, hA_per])
  have hHs_per : ∀ k : ℤ, Hs (k + (m : ℤ)) = Hs k := fun k ↦ by
    dsimp only [Hs]
    rw [perronInv_eq_of_op_eq (hLs1 (k + (m : ℤ))) (hLs1 k) (hLs_per k), hetaS_per k, hP_per k]
  have hHu_per : ∀ k : ℤ, Hu (k + (m : ℤ)) = Hu k := fun k ↦ by
    dsimp only [Hu]
    rw [perronInv_eq_of_op_eq (hLu1 (k + (m : ℤ))) (hLu1 k) (hLu_per k), hetaU_per k, hQ_per k]
  have hΦ_per : ∀ k : ℤ, Φ (k + (m : ℤ)) = Φ k := fun k ↦ by
    ext v; exact DFunLike.congr_fun
      (show (Φ (k + (m : ℤ)) : E →L[ℝ] E) = (Φ k : E →L[ℝ] E) by
        rw [hΦ_coe, hΦ_coe, hHs_per k, hHu_per k]) v
  exact hasPeriodicSeqGeneralizedHyperbolicityWith_iff.mpr
    ⟨hper.pos_period, hB_eq_per, fun k ↦ by dsimp only [P']; rw [hΦ_per k, hP_per k],
      fun k ↦ by dsimp only [Q']; rw [hΦ_per k, hQ_per k], hGH'⟩

/-- Uniform quantitative robustness of `PaperLib.Dynamics.HasSeqGeneralizedHyperbolicityWith` for
operator sequences `B : ℤ → (E →L[ℝ] E)` on a real Banach space. -/
theorem exists_hasSeqGeneralizedHyperbolicityWith_of_norm_sub_lt
    {C lam R lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hR : 0 < R) (hlam'_gt : lam < lam') (hlam'_lt : lam' < 1) :
    ∃ C₁ > 0, ∃ eps > 0, ∀ {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E},
      HasSeqGeneralizedHyperbolicityWith A P Q C lam →
      (∀ k : ℤ, ‖(A k : E →L[ℝ] E)‖ ≤ R ∧ ‖((A k).symm : E →L[ℝ] E)‖ ≤ R) →
      ∀ B : ℤ → (E →L[ℝ] E), (∀ k : ℤ, ‖B k - (A k : E →L[ℝ] E)‖ < eps) →
        ∃ (B_eq : ℤ → (E ≃L[ℝ] E)) (P' Q' : ℤ → E →L[ℝ] E),
          (∀ k : ℤ, (B_eq k : E →L[ℝ] E) = B k) ∧
          HasSeqGeneralizedHyperbolicityWith B_eq P' Q' C₁ lam' := by
  obtain ⟨C₁, hC₁, eps, heps, hmain⟩ :=
    exists_seqGeneralizedHyperbolic_of_norm_sub_lt (E := E) hC hlam0 hR hlam'_gt hlam'_lt
  refine ⟨C₁, hC₁, eps, heps, fun {A P Q} hGH hA_bd B hB ↦ ?_⟩
  obtain ⟨B_eq, P', Q', hcoe, hGH', -⟩ := hmain hGH hA_bd B hB
  exact ⟨B_eq, P', Q', hcoe, hGH'⟩

/-- Uniform quantitative robustness of
`PaperLib.Dynamics.HasPeriodicSeqGeneralizedHyperbolicityWith` for `m`-periodic operator sequences
`B : ℤ → (E →L[ℝ] E)` on a real Banach space. -/
theorem exists_hasPeriodicSeqGeneralizedHyperbolicityWith_of_norm_sub_lt
    {C lam R lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hR : 0 < R) (hlam'_gt : lam < lam') (hlam'_lt : lam' < 1) :
    ∃ C₁ > 0, ∃ eps > 0, ∀ {m : ℕ} {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E},
      HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam →
      (∀ k : ℤ, ‖(A k : E →L[ℝ] E)‖ ≤ R ∧ ‖((A k).symm : E →L[ℝ] E)‖ ≤ R) →
      ∀ B : ℤ → (E →L[ℝ] E), (∀ k : ℤ, B (k + (m : ℤ)) = B k) →
        (∀ k : ℤ, ‖B k - (A k : E →L[ℝ] E)‖ < eps) →
        ∃ (B_eq : ℤ → (E ≃L[ℝ] E)) (P' Q' : ℤ → E →L[ℝ] E),
          (∀ k : ℤ, (B_eq k : E →L[ℝ] E) = B k) ∧
          HasPeriodicSeqGeneralizedHyperbolicityWith m B_eq P' Q' C₁ lam' := by
  obtain ⟨C₁, hC₁, eps, heps, hmain⟩ :=
    exists_seqGeneralizedHyperbolic_of_norm_sub_lt (E := E) hC hlam0 hR hlam'_gt hlam'_lt
  refine ⟨C₁, hC₁, eps, heps, fun {m A P Q} hGH hA_bd B hB_per hB ↦ ?_⟩
  obtain ⟨B_eq, P', Q', hcoe, -, hper'⟩ :=
    hmain hGH.hasSeqGeneralizedHyperbolicityWith hA_bd B hB
  exact ⟨B_eq, P', Q', hcoe, hper' m hGH hB_per⟩

/-- Uniform quantitative robustness of `PaperLib.Dynamics.HasSeqGeneralizedHyperbolicityWith` for
automorphism sequences `B : ℤ → (E ≃L[ℝ] E)` on a real Banach space. -/
theorem exists_hasSeqGeneralizedHyperbolicityWith_equiv_of_norm_sub_lt
    {C lam R lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hR : 0 < R) (hlam'_gt : lam < lam') (hlam'_lt : lam' < 1) :
    ∃ C₁ > 0, ∃ eps > 0, ∀ {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E},
      HasSeqGeneralizedHyperbolicityWith A P Q C lam →
      (∀ k : ℤ, ‖(A k : E →L[ℝ] E)‖ ≤ R ∧ ‖((A k).symm : E →L[ℝ] E)‖ ≤ R) →
      ∀ B : ℤ → (E ≃L[ℝ] E), (∀ k : ℤ, ‖(B k : E →L[ℝ] E) - (A k : E →L[ℝ] E)‖ < eps) →
        ∃ P' Q' : ℤ → E →L[ℝ] E, HasSeqGeneralizedHyperbolicityWith B P' Q' C₁ lam' := by
  obtain ⟨C₁, hC₁, eps, heps, hmain⟩ :=
    exists_seqGeneralizedHyperbolic_of_norm_sub_lt (E := E) hC hlam0 hR hlam'_gt hlam'_lt
  refine ⟨C₁, hC₁, eps, heps, fun {A P Q} hGH hA_bd B hB ↦ ?_⟩
  obtain ⟨B_eq, P', Q', hcoe, hGH', -⟩ := hmain hGH hA_bd (fun k ↦ (B k : E →L[ℝ] E)) hB
  have hBeq : B_eq = B := funext fun k ↦ by ext v; exact DFunLike.congr_fun (hcoe k) v
  rw [hBeq] at hGH'; exact ⟨P', Q', hGH'⟩

/-- Uniform quantitative robustness of
`PaperLib.Dynamics.HasPeriodicSeqGeneralizedHyperbolicityWith` for `m`-periodic automorphism
sequences `B : ℤ → (E ≃L[ℝ] E)` on a real Banach space. -/
theorem exists_hasPeriodicSeqGeneralizedHyperbolicityWith_equiv_of_norm_sub_lt
    {C lam R lam' : ℝ} (hC : 0 < C) (hlam0 : 0 < lam)
    (hR : 0 < R) (hlam'_gt : lam < lam') (hlam'_lt : lam' < 1) :
    ∃ C₁ > 0, ∃ eps > 0, ∀ {m : ℕ} {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E},
      HasPeriodicSeqGeneralizedHyperbolicityWith m A P Q C lam →
      (∀ k : ℤ, ‖(A k : E →L[ℝ] E)‖ ≤ R ∧ ‖((A k).symm : E →L[ℝ] E)‖ ≤ R) →
      ∀ B : ℤ → (E ≃L[ℝ] E), (∀ k : ℤ, B (k + (m : ℤ)) = B k) →
        (∀ k : ℤ, ‖(B k : E →L[ℝ] E) - (A k : E →L[ℝ] E)‖ < eps) →
        ∃ P' Q' : ℤ → E →L[ℝ] E,
          HasPeriodicSeqGeneralizedHyperbolicityWith m B P' Q' C₁ lam' := by
  obtain ⟨C₁, hC₁, eps, heps, hmain⟩ :=
    exists_seqGeneralizedHyperbolic_of_norm_sub_lt (E := E) hC hlam0 hR hlam'_gt hlam'_lt
  refine ⟨C₁, hC₁, eps, heps, fun {m A P Q} hGH hA_bd B hB_per hB ↦ ?_⟩
  obtain ⟨B_eq, P', Q', hcoe, -, hper'⟩ :=
    hmain hGH.hasSeqGeneralizedHyperbolicityWith hA_bd (fun k ↦ (B k : E →L[ℝ] E)) hB
  have hBeq : B_eq = B := funext fun k ↦ by ext v; exact DFunLike.congr_fun (hcoe k) v
  have hper_B := hper' m hGH (fun k ↦ by rw [hB_per k])
  rw [hBeq] at hper_B; exact ⟨P', Q', hper_B⟩

end MainTheorems

/-! ### Section 6: Nontrivial positive and sharpness witnesses -/
section Witnesses

private lemma seqCocycleBwd_const_doubleCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℤ) (n : ℕ) (v : E) :
    seqCocycleBwd (fun _ : ℤ ↦ doubleCLE E) k n v = (1 / 2 : ℝ) ^ n • v := by
  induction n with
  | zero => simp only [seqCocycleBwd_zero, ContinuousLinearEquiv.refl_apply, pow_zero, one_smul]
  | succ n ih =>
    rw [seqCocycleBwd_succ, ih, doubleCLE_symm_apply, smul_smul, pow_succ', one_div]

private lemma norm_doubleCLE_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖(doubleCLE E : E →L[ℝ] E)‖ ≤ 2 ∧ ‖((doubleCLE E).symm : E →L[ℝ] E)‖ ≤ 2 := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_⟩
  · change ‖doubleCLE E v‖ ≤ 2 * ‖v‖
    rw [doubleCLE_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · change ‖(doubleCLE E).symm v‖ ≤ 2 * ‖v‖
    rw [doubleCLE_symm_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg v)

/-- The constant sequence `k ↦ doubleCLE E` satisfies `1`-periodic sequence generalized
hyperbolicity with `P = 0`, `Q = 1`, constant `1`, and rate `1 / 2`. -/
theorem hasPeriodicSeqGeneralizedHyperbolicityWith_doubleCLE
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasPeriodicSeqGeneralizedHyperbolicityWith 1 (fun _ : ℤ ↦ doubleCLE E)
      0 (fun _ : ℤ ↦ ContinuousLinearMap.id ℝ E) 1 (1 / 2) := by
  refine hasPeriodicSeqGeneralizedHyperbolicityWith_iff.mpr
    ⟨one_pos, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  refine hasSeqGeneralizedHyperbolicityWith_iff.mpr
    ⟨one_pos, by norm_num, by norm_num, fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun _ _ _ ↦ ?_, fun k n v ↦ ?_⟩
  · refine ⟨rfl, ContinuousLinearMap.ext fun _ ↦ rfl, zero_add 1, ?_,
      ContinuousLinearMap.norm_id_le⟩
    rw [Pi.zero_apply, norm_zero]; exact zero_le_one
  · simp only [Pi.zero_apply, zero_apply, map_zero]
  · simp only [ContinuousLinearMap.id_apply]
  · simp only [Pi.zero_apply, zero_apply, map_zero, norm_zero, mul_zero, le_refl]
  · rw [ContinuousLinearMap.id_apply, seqCocycleBwd_const_doubleCLE, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by norm_num) n), one_mul]

/-- Positive `[Nontrivial]` witness: a small non-zero scalar perturbation of the constant
`doubleCLE E` sequence yields a distinct `1`-periodic automorphism sequence satisfying
`HasPeriodicSeqGeneralizedHyperbolicityWith 1`. -/
theorem exists_nontrivial_perturbed_doubleCLE
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (B : ℤ → (E ≃L[ℝ] E)) (P Q : ℤ → E →L[ℝ] E) (C lam : ℝ),
      B ≠ (fun _ : ℤ ↦ doubleCLE E) ∧
      (∀ k : ℤ, ‖(B k : E →L[ℝ] E) - (doubleCLE E : E →L[ℝ] E)‖ < 1 / 2) ∧
      HasPeriodicSeqGeneralizedHyperbolicityWith 1 B P Q C lam := by
  let A : ℤ → (E ≃L[ℝ] E) := fun _ ↦ doubleCLE E
  have hA := hasPeriodicSeqGeneralizedHyperbolicityWith_doubleCLE E
  obtain ⟨C₁, -, eps, heps, hrob⟩ :=
    exists_hasPeriodicSeqGeneralizedHyperbolicityWith_of_norm_sub_lt (E := E) one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) two_pos (by norm_num : (1 / 2 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)
  let δ : ℝ := min (eps / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos heps) (by norm_num)
  have hδ_eps : δ < eps := (min_le_left _ _).trans_lt (half_lt_self heps)
  have hδ_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let B_op : ℤ → (E →L[ℝ] E) := fun _ ↦ (doubleCLE E : E →L[ℝ] E) + δ • ContinuousLinearMap.id ℝ E
  have hB_close : ∀ k : ℤ, ‖B_op k - (A k : E →L[ℝ] E)‖ < eps := fun _ ↦ by
    dsimp only [B_op, A]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    exact (mul_le_of_le_one_right hδ_pos.le ContinuousLinearMap.norm_id_le).trans_lt hδ_eps
  obtain ⟨B, P, Q, hcoe, hper⟩ :=
    hrob hA (fun _ ↦ norm_doubleCLE_le E) B_op (fun _ ↦ rfl) hB_close
  have hB_ne : B ≠ A := by
    intro heq; obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv0 : (B 0 : E →L[ℝ] E) v = (A 0 : E →L[ℝ] E) v := by rw [heq]
    rw [hcoe 0] at hv0
    have hsmul : δ • v = 0 := by
      dsimp only [B_op, A] at hv0
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply] at hv0
      exact add_eq_left.mp hv0
    exact hv ((smul_eq_zero.mp hsmul).resolve_left hδ_pos.ne')
  have hdist : ∀ k : ℤ, ‖(B k : E →L[ℝ] E) - (doubleCLE E : E →L[ℝ] E)‖ < 1 / 2 := fun k ↦ by
    rw [hcoe k]; dsimp only [B_op]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    exact (mul_le_of_le_one_right hδ_pos.le ContinuousLinearMap.norm_id_le).trans_lt hδ_half
  exact ⟨B, P, Q, C₁, 3 / 4, hB_ne, hdist, hper⟩

/-- Negative witness: on any nontrivial real normed space `E`, the constant identity sequence
`fun _ ↦ ContinuousLinearEquiv.refl ℝ E` fails `HasSeqGeneralizedHyperbolicity`. -/
theorem not_hasSeqGeneralizedHyperbolicity_const_refl
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ¬ HasSeqGeneralizedHyperbolicity (fun _ : ℤ ↦ ContinuousLinearEquiv.refl ℝ E) := by
  rw [hasSeqGeneralizedHyperbolicity_iff]; rintro ⟨P, Q, C, lam, hGH⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hsum : P 0 v₀ + Q 0 v₀ = v₀ := DFunLike.congr_fun (hGH.proj_add_proj_eq_one 0) v₀
  have hne : P 0 v₀ ≠ 0 ∨ Q 0 v₀ ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hv₀; rw [← hsum, hboth.1, hboth.2, add_zero]
  have hlim : Tendsto (fun n : ℕ ↦ C * lam ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hGH.rate_pos.le hGH.rate_lt_one).const_mul C
  have hfwd_id : ∀ n : ℕ,
      seqCocycleFwd (fun _ : ℤ ↦ ContinuousLinearEquiv.refl ℝ E) 0 n (P 0 v₀) = P 0 v₀ :=
    fun n ↦ by induction n with
      | zero => rw [seqCocycleFwd_zero, ContinuousLinearEquiv.refl_apply]
      | succ n ih => rw [seqCocycleFwd_succ, ih, ContinuousLinearEquiv.refl_apply]
  have hbwd_id : ∀ n : ℕ,
      seqCocycleBwd (fun _ : ℤ ↦ ContinuousLinearEquiv.refl ℝ E) 0 n (Q 0 v₀) = Q 0 v₀ :=
    fun n ↦ by induction n with
      | zero => rw [seqCocycleBwd_zero, ContinuousLinearEquiv.refl_apply]
      | succ n ih =>
        rw [seqCocycleBwd_succ, ih, ContinuousLinearEquiv.refl_symm,
          ContinuousLinearEquiv.refl_apply]
  have hge_one : ∀ n : ℕ, 1 ≤ C * lam ^ n := fun n ↦ by
    rcases hne with hP | hQ
    · have hbd := hGH.norm_seqCocycleFwd_stable_le 0 n v₀; rw [hfwd_id n] at hbd
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using hbd) (norm_pos_iff.mpr hP)
    · have hbd := hGH.norm_seqCocycleBwd_unstable_le 0 n v₀; rw [hbwd_id n] at hbd
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using hbd) (norm_pos_iff.mpr hQ)
  have h01 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge_one); norm_num at h01

/-- Sharpness witness on any nontrivial real normed space `E`: perturbing the constant `doubleCLE E`
sequence by `-ContinuousLinearMap.id ℝ E` (operator-norm distance `1`) produces the constant
identity sequence `ContinuousLinearMap.id ℝ E`, which fails `HasSeqGeneralizedHyperbolicity`. -/
theorem exists_nontrivial_seqPerturbation_sharpness
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (A B : ℤ → (E ≃L[ℝ] E)), HasPeriodicSeqGeneralizedHyperbolicity 1 A ∧
      (∀ k : ℤ, (B k : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E) ∧
      (∀ k : ℤ, ‖(B k : E →L[ℝ] E) - (A k : E →L[ℝ] E)‖ = 1) ∧
      ¬ HasSeqGeneralizedHyperbolicity B := by
  let A : ℤ → (E ≃L[ℝ] E) := fun _ ↦ doubleCLE E
  let B : ℤ → (E ≃L[ℝ] E) := fun _ ↦ ContinuousLinearEquiv.refl ℝ E
  refine ⟨A, B, (hasPeriodicSeqGeneralizedHyperbolicityWith_doubleCLE
      E).hasPeriodicSeqGeneralizedHyperbolicity, fun _ ↦ rfl, fun _ ↦ ?_,
    not_hasSeqGeneralizedHyperbolicity_const_refl E⟩
  have hsub : (B 0 : E →L[ℝ] E) - (A 0 : E →L[ℝ] E) = -(ContinuousLinearMap.id ℝ E) := by
    ext v; simp only [B, A, sub_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_apply, doubleCLE_apply, neg_apply, ContinuousLinearMap.id_apply]
    rw [two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  change ‖(B 0 : E →L[ℝ] E) - (A 0 : E →L[ℝ] E)‖ = 1
  rw [hsub, norm_neg, ContinuousLinearMap.norm_id]

end Witnesses
end PaperLib.Dynamics
