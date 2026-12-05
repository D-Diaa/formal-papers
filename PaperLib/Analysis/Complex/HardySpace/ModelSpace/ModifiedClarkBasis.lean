/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.FiniteBlaschkeBoundary
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.TruncatedToeplitz

import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Boundary Rank-One Operators, Symbol Reduction, Modified Clark Bases, and Normal Matrices

Finite Blaschke Hardy model-space operator theory on $K_\theta$ ($\theta = B_{u, as}$):
1. Sarason's boundary rank-one theorem: $k_\zeta^\theta \otimes k_\zeta^\theta \in
   \mathcal{T}_\theta$ for every $\zeta \in S^1$.
2. Symbol reduction ($L^\infty$ symbols), $C_\theta$-symmetry, and the dimension bound
   $\dim_{\mathbb{C}} \mathcal{T}_\theta \le 2n - 1$ ($\deg \theta = n \ge 1$).
3. $[0, 2\pi)$ argument convention and $C_\theta$-real modified Clark orthonormal bases.
4. Generalized Clark unitary operators $U_{t, \alpha}$ ($t \in \mathbb{D}$, $\alpha \in S^1$).
5. Cima–Garcia–Ross–Wogen theorem: every complex normal $n \times n$ matrix ($n > 0$) is
   unitarily equivalent to a truncated Toeplitz operator on an $n$-dimensional model space.

## Main declarations

- `HardyModelSpace.rankOne_boundaryModelKernel_mem_truncatedToeplitzSubmodule`
- `HardyModelSpace.isTruncatedToeplitzOp_blaschke_iff_exists_compressedMultiplier`,
  `HardyModelSpace.isCSymmetric_of_isTruncatedToeplitzOp_blaschke`,
  `HardyModelSpace.finrank_truncatedToeplitzSubmodule_le`
- `HardyModelSpace.argZeroTwoPi`, `HardyModelSpace.halfArgSqrt`, `HardyModelSpace.clarkTarget`,
  `HardyModelSpace.modifiedClarkPhase`, `HardyModelSpace.modifiedClarkCoeff`,
  `HardyModelSpace.modifiedClarkBasis`, `HardyModelSpace.isCRealBasis_modifiedClarkBasis`,
  `HardyModelSpace.exists_modifiedClarkBasis_points`
- `HardyModelSpace.frostmanShift`, `HardyModelSpace.generalizedClarkOp`,
  `HardyModelSpace.generalizedClarkOp_apply_boundaryModelKernel`,
  `HardyModelSpace.generalizedClarkOp_apply_modifiedClarkBasis`,
  `HardyModelSpace.generalizedClarkOp_isUnitary`
- `HardyModelSpace.exists_unitary_equiv_truncatedToeplitzOp_of_isNormal`
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set Polynomial
open PaperLib
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma circle_mul_conj (ζ : Circle) : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Circle.norm_coe, one_pow, Complex.ofReal_one]

private lemma circle_conj_mul (ζ : Circle) : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [mul_comm, circle_mul_conj]

private lemma norm_one_sub_conj_mul_ge {a z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z)
  rw [norm_one, norm_mul, Complex.norm_conj] at h
  linarith [mul_le_of_le_one_right (norm_nonneg a) hz]

private lemma one_sub_conj_circle_mul_ne_zero {ζ : Circle} {z : ℂ} (hne : z ≠ (ζ : ℂ)) :
    1 - starRingEnd ℂ (ζ : ℂ) * z ≠ 0 := fun h0 ↦ hne <| by
  have h1 : starRingEnd ℂ (ζ : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
  calc z = ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * z := by rw [circle_mul_conj, one_mul]
    _ = (ζ : ℂ) * (starRingEnd ℂ (ζ : ℂ) * z) := by ring
    _ = (ζ : ℂ) := by rw [h1, mul_one]

private lemma one_lpSMul (x : L2T) : (1 : LinfT) • x = x := by
  rw [← Lp.multiplicationOperator_apply,
    show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm,
    Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]

private lemma lpSMul_add_left (a b : LinfT) (x : L2T) : (a + b) • x = a • x + b • x := by
  rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_add, add_apply,
    Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]

private lemma lpSMul_smul_left (c : ℂ) (a : LinfT) (x : L2T) : (c • a) • x = c • (a • x) := by
  rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul, smul_apply,
    Lp.multiplicationOperator_apply]

private lemma lpSMul_sub_left (a b : LinfT) (x : L2T) : (a - b) • x = a • x - b • x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b, lpSMul_add_left, lpSMul_smul_left, neg_one_smul,
    ← sub_eq_add_neg]

private lemma haarAddCircle_singleton_zero (t₀ : UnitAddCircle) : μT {t₀} = 0 := by
  have hvol : (volume : Measure UnitAddCircle) {t₀} = 0 := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp
  have hv := congrArg (fun m : Measure UnitAddCircle ↦ m {t₀})
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  rw [hvol, ENNReal.ofReal_one, one_smul] at hv
  exact hv.symm

private lemma ae_toCircle_ne (ζ : Circle) :
    ∀ᵐ t : UnitAddCircle ∂μT, (AddCircle.toCircle t : ℂ) ≠ (ζ : ℂ) := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : UnitAddCircle, AddCircle.toCircle t₀ = ζ := by
    refine ⟨((Complex.arg (ζ : ℂ)) / (2 * Real.pi) : ℝ), Subtype.ext ?_⟩
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [← fourier_one (T := 1), fourier_one_coe_apply,
      show 2 * Real.pi * (Complex.arg (ζ : ℂ) / (2 * Real.pi)) / 1 = Complex.arg (ζ : ℂ) by
        field_simp [hpi]]
    have hp := Complex.norm_mul_cos_add_sin_mul_I (ζ : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hp
    simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using hp
  have hmeas : μT {t : UnitAddCircle | AddCircle.toCircle t = ζ} = 0 := by
    have hset : {t : UnitAddCircle | AddCircle.toCircle t = ζ} = {t₀} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ AddCircle.injective_toCircle one_ne_zero (h.trans ht₀.symm), fun h ↦ h ▸ ht₀⟩
    rw [hset, haarAddCircle_singleton_zero t₀]
  rw [ae_iff]; convert hmeas using 2
  ext t; simp only [Set.mem_ofPred_eq, not_not]; exact ⟨Subtype.ext, congrArg Subtype.val⟩

private lemma blaschkeDenomPoly_natDegree_le (as : List (Metric.ball (0 : ℂ) 1)) :
    (blaschkeDenomPoly as).natDegree ≤ as.length := by
  induction as with
  | nil => simp [blaschkeDenomPoly_def]
  | cons a as ih =>
    rw [blaschkeDenomPoly_def, List.map_cons, List.prod_cons, ← blaschkeDenomPoly_def,
      List.length_cons]
    have hlin : ((1 : Polynomial ℂ) - Polynomial.C (starRingEnd ℂ a.1) *
        Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma coe_hardyBasis_zero_ae :
    (((hardyBasis 0 : HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
  rw [coe_hardyBasis, coe_fourierBasis]
  filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t ht
  simpa only [Nat.cast_zero, fourier_zero] using ht

private lemma integral_coe_hardyShift_eq_zero (h : HardySpace) :
    ∫ t : UnitAddCircle, ((hardyShift h : HardySpace) : L2T) t ∂μT = 0 := by
  have h0 : ⟪((hardyBasis 0 : HardySpace) : L2T), ((hardyShift h : HardySpace) : L2T)⟫_ℂ = 0 := by
    change ⟪hardyBasis 0, hardyShift h⟫_ℂ = 0
    rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, coe_hardyShift_apply,
      fourierCoeff_fourierLp_smul, Nat.cast_zero, zero_sub]
    exact (mem_hardySubmodule_iff (h : L2T)).mp h.property (-1) (by omega)
  rw [L2.inner_def] at h0; rw [← h0]; refine integral_congr_ae ?_
  filter_upwards [coe_hardyBasis_zero_ae] with t ht
  change ((hardyShift h : HardySpace) : L2T) t =
    ⟪((hardyBasis 0 : HardySpace) : L2T) t, ((hardyShift h : HardySpace) : L2T) t⟫_ℂ
  rw [RCLike.inner_apply, ht, map_one, mul_one]

private lemma mem_hardyMultiplierAlgebra_of_ae_eq_hardySpace {f : HardySpace} {fInf : LinfT}
    (hf : (fInf : UnitAddCircle → ℂ) =ᵐ[μT] ((f : HardySpace) : L2T)) :
    fInf ∈ hardyMultiplierAlgebra := by
  rw [mem_hardyMultiplierAlgebra_iff]; intro n hn
  rw [congrFun (fourierCoeff_congr_ae hf) n]; exact HardySpace.fourierCoeff_eq_zero f hn

private lemma ae_reproducingKernel_eq (w : Metric.ball (0 : ℂ) 1) :
    ((HardySpace.reproducingKernel w : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (1 - starRingEnd ℂ (w : ℂ) * fourier (T := 1) 1 t)⁻¹ := by
  have hrel : HardySpace.reproducingKernel w -
      starRingEnd ℂ (w : ℂ) • hardyShift (HardySpace.reproducingKernel w) = hardyBasis 0 := by
    apply hardyBasis.repr.injective; ext n
    rcases n with _ | k
    · have h0 : hardyBasis.repr (hardyShift (HardySpace.reproducingKernel w)) 0 = 0 := by
        rw [hardyBasis_repr, coe_hardyShift_apply, fourierCoeff_fourierLp_smul, Nat.cast_zero,
          zero_sub]
        exact (mem_hardySubmodule_iff _).mp (HardySpace.reproducingKernel w).property (-1)
          (by omega)
      simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, HardySpace.hardyBasis_repr_reproducingKernel, pow_zero,
        HilbertBasis.repr_self, lp.coeFn_single, Pi.single_eq_same, h0, mul_zero, sub_zero]
    · have hs : hardyBasis.repr (hardyShift (HardySpace.reproducingKernel w)) (k + 1) =
          hardyBasis.repr (HardySpace.reproducingKernel w) k := by
        rw [hardyBasis_repr, hardyBasis_repr, coe_hardyShift_apply, fourierCoeff_fourierLp_smul]
        congr 1; push_cast; ring
      simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hs, HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self,
        lp.coeFn_single, Pi.single_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, pow_succ', sub_self]
  have hrel_l2 : (HardySpace.reproducingKernel w : L2T) -
      starRingEnd ℂ (w : ℂ) • (fourierLp (T := 1) ∞ 1 • (HardySpace.reproducingKernel w : L2T)) =
      ((hardyBasis 0 : HardySpace) : L2T) := by
    simpa only [Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply] using
      congrArg (fun u : HardySpace ↦ (u : L2T)) hrel
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun u : L2T ↦ (u : UnitAddCircle → ℂ))
      hrel_l2),
    Lp.coeFn_sub (HardySpace.reproducingKernel w : L2T)
      (starRingEnd ℂ (w : ℂ) • (fourierLp (T := 1) ∞ 1 •
        (HardySpace.reproducingKernel w : L2T))),
    Lp.coeFn_smul (starRingEnd ℂ (w : ℂ))
      (fourierLp (T := 1) ∞ 1 • (HardySpace.reproducingKernel w : L2T)),
    Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) (HardySpace.reproducingKernel w : L2T),
    coeFn_fourierLp (T := 1) ∞ 1, coe_hardyBasis_zero_ae]
    with t heq hsub hsm hmul hf1 h0
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul, Pi.smul_apply', hf1,
    smul_eq_mul, h0] at heq
  exact eq_inv_of_mul_eq_one_right (by linear_combination heq)

/-! ### Section 1: Boundary Rank-One Truncated Toeplitz Operators -/

section BoundaryRankOne

private lemma exists_boundary_difference_quotient (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ []) (ζ : Circle)
    (f : hardyModelSpace (blaschkeProductMultiplier u as)) :
    ∃ h : hardyModelSpace (blaschkeProductMultiplier u as),
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        modelSpaceEval u as f z = modelSpaceEval u as f (ζ : ℂ) +
          (1 - starRingEnd ℂ (ζ : ℂ) * z) * modelSpaceEval u as h z := by
  let P := (polyEquivModelSpace u as).symm f
  let fζ := modelSpaceEval u as f (ζ : ℂ)
  let Q := blaschkeDenomPoly as
  have hQζ : Q.eval (ζ : ℂ) ≠ 0 :=
    blaschkeDenomPoly_eval_ne_zero as (by simp [Circle.norm_coe])
  have hR_root : (P.1 - Polynomial.C fζ * Q).IsRoot (ζ : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      show fζ = P.1.eval (ζ : ℂ) / Q.eval (ζ : ℂ) by simp [fζ, modelSpaceEval_def, P, Q],
      div_mul_cancel₀ _ hQζ, sub_self]
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
  let H := Polynomial.C (-(ζ : ℂ)) * S
  have hH_deg : H ∈ Polynomial.degreeLT ℂ as.length := by
    rw [Polynomial.mem_degreeLT]
    by_cases hS0 : S = 0
    · simp only [H, hS0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hP_deg : P.1.natDegree < as.length := by
        rcases eq_or_ne P.1 0 with hP0 | hPne
        · rw [hP0, Polynomial.natDegree_zero]; exact List.length_pos_of_ne_nil has
        · have hd := Polynomial.mem_degreeLT.mp P.2
          rw [Polynomial.degree_eq_natDegree hPne] at hd; exact_mod_cast hd
      have hR_deg : (P.1 - Polynomial.C fζ * Q).natDegree ≤ as.length :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hP_deg.le
          ((Polynomial.natDegree_C_mul_le _ _).trans (blaschkeDenomPoly_natDegree_le as)))
      have hR_nat : (P.1 - Polynomial.C fζ * Q).natDegree = 1 + S.natDegree := by
        rw [hS, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (ζ : ℂ)) hS0,
          Polynomial.natDegree_X_sub_C]
      by_cases hH0 : H = 0
      · rw [hH0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hH0]
        exact_mod_cast (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega : S.natDegree < _)
  refine ⟨polyEquivModelSpace u as ⟨H, hH_deg⟩, fun z hz ↦ ?_⟩
  have hQz : Q.eval z ≠ 0 := blaschkeDenomPoly_eval_ne_zero as hz
  have hfz : modelSpaceEval u as f z = P.1.eval z / Q.eval z := by
    conv_lhs => rw [← (polyEquivModelSpace u as).apply_symm_apply f,
      modelSpaceEval_polyEquivModelSpace]
  have hhz : modelSpaceEval u as (polyEquivModelSpace u as ⟨H, hH_deg⟩) z =
      H.eval z / Q.eval z := by
    dsimp only [Q]; simp only [modelSpaceEval_polyEquivModelSpace]
  have hRz : P.1.eval z - fζ * Q.eval z = (z - (ζ : ℂ)) * S.eval z := by
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] using
      congrArg (Polynomial.eval z) hS
  have hfac : (1 - starRingEnd ℂ (ζ : ℂ) * z) * -(ζ : ℂ) = z - (ζ : ℂ) := by
    calc (1 - starRingEnd ℂ (ζ : ℂ) * z) * -(ζ : ℂ)
        = -(ζ : ℂ) + ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * z := by ring
      _ = z - (ζ : ℂ) := by rw [circle_mul_conj, one_mul]; ring
  have hpoly : P.1.eval z = fζ * Q.eval z + (1 - starRingEnd ℂ (ζ : ℂ) * z) * H.eval z := by
    calc P.1.eval z = fζ * Q.eval z + (P.1.eval z - fζ * Q.eval z) := by ring
      _ = fζ * Q.eval z + (z - (ζ : ℂ)) * S.eval z := by rw [hRz]
      _ = fζ * Q.eval z + (1 - starRingEnd ℂ (ζ : ℂ) * z) * (-(ζ : ℂ) * S.eval z) := by
          rw [← hfac]; ring
      _ = fζ * Q.eval z + (1 - starRingEnd ℂ (ζ : ℂ) * z) * H.eval z := by simp [H]
  rw [hfz, hhz, hpoly, add_div, mul_div_cancel_right₀ _ hQz, mul_div_assoc]

private lemma ae_boundaryModelKernel_eval (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) (kInf : LinfT)
    (hkInf : (kInf : UnitAddCircle → ℂ) =ᵐ[μT]
      (((boundaryModelKernel u as ζ : hardyModelSpace (blaschkeProductMultiplier u as)) :
        HardySpace) : L2T)) :
    (kInf : UnitAddCircle → ℂ) =ᵐ[μT] fun s ↦
      (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
        blaschkeProductEval u as (toC s)) / (1 - starRingEnd ℂ (ζ : ℂ) * toC s) := by
  filter_upwards [hkInf, modelSpaceEval_ae_eq_coeFn u as (boundaryModelKernel u as ζ),
    ae_toCircle_ne ζ] with s h1 h2 hne
  rw [h1, h2, fourier_one]
  exact modelSpaceEval_boundaryModelKernel_of_ne u as ζ (by simp [Circle.norm_coe]) hne

private lemma lpSMul_boundaryModelKernel_eq (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) (kInf : LinfT)
    (hk_ae : (kInf : UnitAddCircle → ℂ) =ᵐ[μT] fun s ↦
      (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
        blaschkeProductEval u as (toC s)) / (1 - starRingEnd ℂ (ζ : ℂ) * toC s))
    (b hb : hardyModelSpace (blaschkeProductMultiplier u as))
    (hb_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, modelSpaceEval u as b z =
      modelSpaceEval u as b (ζ : ℂ) +
        (1 - starRingEnd ℂ (ζ : ℂ) * z) * modelSpaceEval u as hb z) :
    (kInf • ((b : HardySpace) : L2T) : L2T) =
      modelSpaceEval u as b (ζ : ℂ) • ((boundaryModelKernel u as ζ : HardySpace) : L2T) +
        ((hb : HardySpace) : L2T) -
        starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) •
          ((toeplitz (blaschkeProductMultiplier u as) (hb : HardySpace) : HardySpace) : L2T) := by
  apply Lp.ext
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) kInf ((b : HardySpace) : L2T),
    Lp.coeFn_sub
      (modelSpaceEval u as b (ζ : ℂ) • ((boundaryModelKernel u as ζ : HardySpace) : L2T) +
        ((hb : HardySpace) : L2T))
      (starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) •
        (Lp.multiplicationOperator (blaschkeProductMultiplier u as)
          ((hb : HardySpace) : L2T) : L2T)),
    Lp.coeFn_add (modelSpaceEval u as b (ζ : ℂ) • ((boundaryModelKernel u as ζ : HardySpace) : L2T))
      ((hb : HardySpace) : L2T),
    Lp.coeFn_smul (modelSpaceEval u as b (ζ : ℂ))
      ((boundaryModelKernel u as ζ : HardySpace) : L2T),
    Lp.coeFn_smul (starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)))
      (Lp.multiplicationOperator (blaschkeProductMultiplier u as)
        ((hb : HardySpace) : L2T) : L2T),
    Lp.multiplicationOperator_ae (blaschkeProductMultiplier u as) ((hb : HardySpace) : L2T),
    hk_ae, modelSpaceEval_ae_eq_coeFn u as (boundaryModelKernel u as ζ),
    modelSpaceEval_ae_eq_coeFn u as b, modelSpaceEval_ae_eq_coeFn u as hb,
    blaschkeProductEval_ae_eq_coeFn u as, ae_toCircle_ne ζ]
    with s hkb hsub hadd hsm1 hsm2 hmul hk_s hk_ev hb_ev hhb_ev hB_s hne
  rw [hkb, Pi.smul_apply', smul_eq_mul, hsub, Pi.sub_apply, hadd, Pi.add_apply, hsm1,
    Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul, hmul, smul_eq_mul, hk_s,
    hk_ev, hb_ev, hhb_ev, hB_s, fourier_one, hb_eq (toC s) (by simp [Circle.norm_coe]),
    modelSpaceEval_boundaryModelKernel_of_ne u as ζ (by simp [Circle.norm_coe]) hne]
  field_simp [one_sub_conj_circle_mul_ne_zero hne]; ring

private lemma inner_boundaryModelKernel_lpSMul (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) (kInf : LinfT)
    (hk_ae : (kInf : UnitAddCircle → ℂ) =ᵐ[μT] fun s ↦
      (1 - starRingEnd ℂ (blaschkeProductEval u as (ζ : ℂ)) *
        blaschkeProductEval u as (toC s)) / (1 - starRingEnd ℂ (ζ : ℂ) * toC s))
    (a b hb : hardyModelSpace (blaschkeProductMultiplier u as))
    (hb_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, modelSpaceEval u as b z =
      modelSpaceEval u as b (ζ : ℂ) +
        (1 - starRingEnd ℂ (ζ : ℂ) * z) * modelSpaceEval u as hb z) :
    ⟪((a : HardySpace) : L2T), kInf • ((b : HardySpace) : L2T)⟫_ℂ =
      modelSpaceEval u as b (ζ : ℂ) * starRingEnd ℂ (modelSpaceEval u as a (ζ : ℂ)) +
        ⟪((a : HardySpace) : L2T), ((hb : HardySpace) : L2T)⟫_ℂ := by
  rw [lpSMul_boundaryModelKernel_eq u as ζ kInf hk_ae b hb hb_eq, inner_sub_right,
    inner_add_right, inner_smul_right, inner_smul_right]
  have h1 : ⟪((a : HardySpace) : L2T), ((boundaryModelKernel u as ζ : HardySpace) : L2T)⟫_ℂ =
      starRingEnd ℂ (modelSpaceEval u as a (ζ : ℂ)) := by
    change ⟪a, boundaryModelKernel u as ζ⟫_ℂ = _; rw [← inner_conj_symm, inner_boundaryModelKernel]
  have h2 : ⟪((a : HardySpace) : L2T), ((toeplitz (blaschkeProductMultiplier u as)
      (hb : HardySpace) : HardySpace) : L2T)⟫_ℂ = 0 := by
    change ⟪(a : HardySpace), toeplitz (blaschkeProductMultiplier u as) (hb : HardySpace)⟫_ℂ = 0
    rw [← inner_conj_symm, (mem_hardyModelSpace_iff.mp a.property) (hb : HardySpace), map_zero]
  rw [h1, h2, mul_zero, sub_zero]

private lemma diffQuot_circle_alg (z ζ fζ gζ hf hg : ℂ)
    (hz : z * starRingEnd ℂ z = 1) (hζ : ζ * starRingEnd ℂ ζ = 1) :
    hf * starRingEnd ℂ (gζ + (1 - starRingEnd ℂ ζ * z) * hg) +
        (fζ + (1 - starRingEnd ℂ ζ * z) * hf) * starRingEnd ℂ hg -
        (fζ + (1 - starRingEnd ℂ ζ * z) * hf) *
          starRingEnd ℂ (gζ + (1 - starRingEnd ℂ ζ * z) * hg) =
      starRingEnd ℂ gζ * starRingEnd ℂ ζ * (z * hf) +
        fζ * ζ * starRingEnd ℂ (z * hg) - fζ * starRingEnd ℂ gζ := by
  simp only [map_add, map_mul, map_sub, map_one, Complex.conj_conj]
  calc _ = (starRingEnd ℂ gζ * starRingEnd ℂ ζ * (z * hf) +
        fζ * ζ * (starRingEnd ℂ z * starRingEnd ℂ hg) - fζ * starRingEnd ℂ gζ) +
      hf * starRingEnd ℂ hg * (1 - (ζ * starRingEnd ℂ ζ) * (z * starRingEnd ℂ z)) := by ring
    _ = _ := by rw [hζ, hz]; ring

private lemma inner_boundary_diffQuot_combo (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ζ : Circle) (f g hf hg : hardyModelSpace (blaschkeProductMultiplier u as))
    (hf_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, modelSpaceEval u as f z =
      modelSpaceEval u as f (ζ : ℂ) +
        (1 - starRingEnd ℂ (ζ : ℂ) * z) * modelSpaceEval u as hf z)
    (hg_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, modelSpaceEval u as g z =
      modelSpaceEval u as g (ζ : ℂ) +
        (1 - starRingEnd ℂ (ζ : ℂ) * z) * modelSpaceEval u as hg z) :
    ⟪((g : HardySpace) : L2T), ((hf : HardySpace) : L2T)⟫_ℂ +
      ⟪((hg : HardySpace) : L2T), ((f : HardySpace) : L2T)⟫_ℂ -
      ⟪((g : HardySpace) : L2T), ((f : HardySpace) : L2T)⟫_ℂ =
      -(modelSpaceEval u as f (ζ : ℂ) * starRingEnd ℂ (modelSpaceEval u as g (ζ : ℂ))) := by
  let fL : L2T := ((f : HardySpace) : L2T); let gL : L2T := ((g : HardySpace) : L2T)
  let hfL : L2T := ((hf : HardySpace) : L2T); let hgL : L2T := ((hg : HardySpace) : L2T)
  let shf : UnitAddCircle → ℂ := fun s ↦ ((hardyShift (hf : HardySpace) : HardySpace) : L2T) s
  let shg : UnitAddCircle → ℂ := fun s ↦ ((hardyShift (hg : HardySpace) : HardySpace) : L2T) s
  have hshf_int : Integrable shf μT :=
    (Lp.memLp ((hardyShift (hf : HardySpace) : HardySpace) : L2T)).integrable one_le_two
  have hshg_cint : Integrable (fun s ↦ starRingEnd ℂ (shg s)) μT :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((Lp.memLp ((hardyShift (hg : HardySpace) : HardySpace) : L2T)).integrable one_le_two)
  have hshf_0 : ∫ s, shf s ∂μT = 0 := integral_coe_hardyShift_eq_zero _
  have hshg_0 : ∫ s, starRingEnd ℂ (shg s) ∂μT = 0 := by
    simpa only [integral_conj, map_zero] using
      congrArg (starRingEnd ℂ) (integral_coe_hardyShift_eq_zero (hg : HardySpace))
  let c1 := starRingEnd ℂ (modelSpaceEval u as g (ζ : ℂ)) * starRingEnd ℂ (ζ : ℂ)
  let c2 := modelSpaceEval u as f (ζ : ℂ) * (ζ : ℂ)
  let c3 := modelSpaceEval u as f (ζ : ℂ) * starRingEnd ℂ (modelSpaceEval u as g (ζ : ℂ))
  have hae : (fun s ↦ ⟪gL s, hfL s⟫_ℂ + ⟪hgL s, fL s⟫_ℂ - ⟪gL s, fL s⟫_ℂ) =ᵐ[μT]
      fun s ↦ c1 * shf s + c2 * starRingEnd ℂ (shg s) - c3 := by
    filter_upwards [modelSpaceEval_ae_eq_coeFn u as f, modelSpaceEval_ae_eq_coeFn u as g,
      modelSpaceEval_ae_eq_coeFn u as hf, modelSpaceEval_ae_eq_coeFn u as hg,
      coeFn_fourierLp_smul (T := 1) 1 hfL, coeFn_fourierLp_smul (T := 1) 1 hgL]
      with s hfs hgs hhfs hhgs hshfs hshgs
    have hsf_val : shf s = toC s * modelSpaceEval u as hf (toC s) := by
      dsimp only [shf]; rw [coe_hardyShift_apply, hshfs, hhfs, fourier_one]
    have hsg_val : shg s = toC s * modelSpaceEval u as hg (toC s) := by
      dsimp only [shg]; rw [coe_hardyShift_apply, hshgs, hhgs, fourier_one]
    dsimp only [fL, gL, hfL, hgL, c1, c2, c3]
    rw [hfs, hgs, hhfs, hhgs, fourier_one, hsf_val, hsg_val,
      hf_eq (toC s) (by simp [Circle.norm_coe]), hg_eq (toC s) (by simp [Circle.norm_coe])]
    simp only [RCLike.inner_apply]
    exact diffQuot_circle_alg (toC s) (ζ : ℂ) _ _ _ _
      (circle_mul_conj (AddCircle.toCircle s)) (circle_mul_conj ζ)
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner gL hfL) (L2.integrable_inner hgL fL),
    ← integral_sub ((L2.integrable_inner gL hfL).add (L2.integrable_inner hgL fL))
      (L2.integrable_inner gL fL),
    integral_congr_ae hae]
  change ∫ s : UnitAddCircle,
    ((fun s ↦ c1 * shf s) + (fun s ↦ c2 * starRingEnd ℂ (shg s))) s - c3 ∂μT = -c3
  rw [integral_sub ((hshf_int.const_mul c1).add (hshg_cint.const_mul c2)) (integrable_const c3)]
  simp only [Pi.add_apply]
  rw [integral_add (hshf_int.const_mul c1) (hshg_cint.const_mul c2), integral_const_mul,
    integral_const_mul, hshf_0, hshg_0, mul_zero, mul_zero, add_zero, zero_sub, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma inner_compressedMultiplier_boundaryKernel_eval
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ []) (ζ : Circle)
    (kInf : LinfT)
    (hkInf : (kInf : UnitAddCircle → ℂ) =ᵐ[μT]
      (((boundaryModelKernel u as ζ : hardyModelSpace (blaschkeProductMultiplier u as)) :
        HardySpace) : L2T))
    (f g : hardyModelSpace (blaschkeProductMultiplier u as)) :
    ⟪g, compressedMultiplier (blaschkeProductMultiplier u as) (kInf + star kInf - 1) f⟫_ℂ =
      modelSpaceEval u as f (ζ : ℂ) * starRingEnd ℂ (modelSpaceEval u as g (ζ : ℂ)) := by
  obtain ⟨hf_mem, hf_eq⟩ := exists_boundary_difference_quotient u as has ζ f
  obtain ⟨hg_mem, hg_eq⟩ := exists_boundary_difference_quotient u as has ζ g
  have hk_ae := ae_boundaryModelKernel_eval u as ζ kInf hkInf
  have h1 := inner_boundaryModelKernel_lpSMul u as ζ kInf hk_ae g f hf_mem hf_eq
  have h2 : ⟪((g : HardySpace) : L2T), (star kInf) • ((f : HardySpace) : L2T)⟫_ℂ =
      modelSpaceEval u as f (ζ : ℂ) * starRingEnd ℂ (modelSpaceEval u as g (ζ : ℂ)) +
        ⟪((hg_mem : HardySpace) : L2T), ((f : HardySpace) : L2T)⟫_ℂ := by
    have hadj : ⟪((g : HardySpace) : L2T), (star kInf) • ((f : HardySpace) : L2T)⟫_ℂ =
        ⟪kInf • ((g : HardySpace) : L2T), ((f : HardySpace) : L2T)⟫_ℂ := by
      rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
        ← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_right]
    rw [hadj, ← inner_conj_symm,
      inner_boundaryModelKernel_lpSMul u as ζ kInf hk_ae f g hg_mem hg_eq,
      map_add, map_mul, Complex.conj_conj, inner_conj_symm, mul_comm]
  have h3 := inner_boundary_diffQuot_combo u as ζ f g hf_mem hg_mem hf_eq hg_eq
  rw [← modelL2Projection_smul_eq_compressedMultiplier, inner_modelL2Projection_eq,
    lpSMul_sub_left, lpSMul_add_left, one_lpSMul, inner_sub_right, inner_add_right, h1, h2]
  linear_combination h3

private lemma exists_compressedMultiplier_eq_rankOne_boundaryModelKernel
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ []) (ζ : Circle) :
    ∃ ψ : LinfT, ∀ f : hardyModelSpace (blaschkeProductMultiplier u as),
      InnerProductSpace.rankOne ℂ (boundaryModelKernel u as ζ) (boundaryModelKernel u as ζ) f =
        compressedMultiplier (blaschkeProductMultiplier u as) ψ f := by
  have hk_ex := exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as (boundaryModelKernel u as ζ)
  let kInf := hk_ex.choose
  refine ⟨kInf + star kInf - 1, fun f ↦ ext_inner_left ℂ fun g ↦ ?_⟩
  have hL : ⟪g, InnerProductSpace.rankOne ℂ (boundaryModelKernel u as ζ)
      (boundaryModelKernel u as ζ) f⟫_ℂ =
      modelSpaceEval u as f (ζ : ℂ) * starRingEnd ℂ (modelSpaceEval u as g (ζ : ℂ)) := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_boundaryModelKernel,
      ← inner_conj_symm g (boundaryModelKernel u as ζ), inner_boundaryModelKernel]
  exact hL.trans
    (inner_compressedMultiplier_boundaryKernel_eval u as has ζ kInf hk_ex.choose_spec f g).symm

private lemma mem_truncatedToeplitzSubmodule_of_apply_eq
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    {A : hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
      hardyModelSpace (blaschkeProductMultiplier u as)}
    (h : ∃ ψ : LinfT, ∀ f : hardyModelSpace (blaschkeProductMultiplier u as),
      A f = compressedMultiplier (blaschkeProductMultiplier u as) ψ f) :
    A ∈ truncatedToeplitzSubmodule (blaschkeProductMultiplier u as) := by
  obtain ⟨ψ, hψ⟩ := h
  have hcm := isTruncatedToeplitzOp_compressedMultiplier (blaschkeProductMultiplier u as) ψ
  rw [isTruncatedToeplitzOp_iff] at hcm; obtain ⟨φ, hφ⟩ := hcm
  rw [mem_truncatedToeplitzSubmodule_iff, isTruncatedToeplitzOp_iff]
  exact ⟨φ, fun f fInf hfInf ↦ (hψ f).trans (hφ f fInf hfInf)⟩

/-- **Sarason's boundary rank-one theorem**: for every finite Blaschke product
$\theta = B_{u, as}$ and every boundary point $\zeta \in S^1$, the rank-one operator
$k_\zeta^\theta \otimes k_\zeta^\theta$ is a truncated Toeplitz operator on $K_\theta$. -/
theorem rankOne_boundaryModelKernel_mem_truncatedToeplitzSubmodule
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (ζ : Circle) :
    InnerProductSpace.rankOne ℂ (boundaryModelKernel u as ζ) (boundaryModelKernel u as ζ) ∈
      truncatedToeplitzSubmodule (blaschkeProductMultiplier u as) := by
  by_cases has : as = []
  · subst has
    have : FiniteDimensional ℂ (hardyModelSpace (blaschkeProductMultiplier u [])) :=
      finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u []
    have hsub : Subsingleton (hardyModelSpace (blaschkeProductMultiplier u [])) := by
      rw [← Module.finrank_zero_iff (R := ℂ)]
      exact finrank_hardyModelSpace_blaschkeProductMultiplier u []
    rw [show InnerProductSpace.rankOne ℂ (boundaryModelKernel u [] ζ)
        (boundaryModelKernel u [] ζ) = 0 from
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _]
    exact Submodule.zero_mem _
  · exact mem_truncatedToeplitzSubmodule_of_apply_eq u as
      (exists_compressedMultiplier_eq_rankOne_boundaryModelKernel u as has ζ)

end BoundaryRankOne

/-! ### Section 2: Symbol Reduction and Dimension Bound $\dim \mathcal{T}_\theta \le 2n - 1$ -/

section SymbolReductionAndDimension

private lemma l2_smul_toeplitz_inner_eq_zero {θ fInf : LinfT} (hθ : IsInnerMultiplier θ)
    (hf_alg : fInf ∈ hardyMultiplierAlgebra) (g : hardyModelSpace θ) (r : HardySpace) :
    ⟪((g : HardySpace) : L2T), fInf • ((toeplitz θ r : HardySpace) : L2T)⟫_ℂ = 0 := by
  have heq : (fInf • ((toeplitz θ r : HardySpace) : L2T) : L2T) =
      ((toeplitz θ (toeplitz fInf r) : HardySpace) : L2T) := by
    apply Lp.ext
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra r,
      coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra _,
      coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hf_alg r]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) fInf (Lp.multiplicationOperator θ (r : L2T)),
      Lp.multiplicationOperator_ae θ (r : L2T),
      Lp.multiplicationOperator_ae θ (Lp.multiplicationOperator fInf (r : L2T)),
      Lp.multiplicationOperator_ae fInf (r : L2T)] with s h1 h2 h3 h4
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, smul_eq_mul, h3, smul_eq_mul, h4, smul_eq_mul]; ring
  rw [heq]; change ⟪(g : HardySpace), toeplitz θ (toeplitz fInf r)⟫_ℂ = 0
  rw [← inner_conj_symm, (mem_hardyModelSpace_iff.mp g.property) _, map_zero]

private lemma l2_smul_star_toeplitz_inner_eq_zero {θ fInf gInf : LinfT}
    (hθ : IsInnerMultiplier θ) (hg_alg : gInf ∈ hardyMultiplierAlgebra)
    {f g : hardyModelSpace θ} (hfInf : (fInf : UnitAddCircle → ℂ) =ᵐ[μT] ((f : HardySpace) : L2T))
    (hgInf : (gInf : UnitAddCircle → ℂ) =ᵐ[μT] ((g : HardySpace) : L2T)) (r : HardySpace) :
    ⟪((g : HardySpace) : L2T), fInf • star ((toeplitz θ r : HardySpace) : L2T)⟫_ℂ = 0 := by
  have heq : ⟪((g : HardySpace) : L2T), fInf • star ((toeplitz θ r : HardySpace) : L2T)⟫_ℂ =
      ⟪((toeplitz θ (toeplitz gInf r) : HardySpace) : L2T), ((f : HardySpace) : L2T)⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def,
      coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra r,
      coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra _,
      coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hg_alg r]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) fInf (star (Lp.multiplicationOperator θ (r : L2T))),
      Lp.coeFn_star (Lp.multiplicationOperator θ (r : L2T)),
      Lp.multiplicationOperator_ae θ (r : L2T),
      Lp.multiplicationOperator_ae θ (Lp.multiplicationOperator gInf (r : L2T)),
      Lp.multiplicationOperator_ae gInf (r : L2T), hfInf, hgInf]
      with s hfh hst hθr hθg hgr hfs hgs
    rw [hfh, Pi.smul_apply', smul_eq_mul, hst, Pi.star_apply, RCLike.star_def,
      hθr, smul_eq_mul, hθg, smul_eq_mul, hgr, smul_eq_mul, hfs, ← hgs]
    simp only [RCLike.inner_apply, map_mul]; ring
  rw [heq]; change ⟪toeplitz θ (toeplitz gInf r), (f : HardySpace)⟫_ℂ = 0
  exact (mem_hardyModelSpace_iff.mp f.property) _

private lemma l2_smul_add_star_eq {fInf ψInf χInf : LinfT} {f ψ χ : HardySpace}
    (hfInf : (fInf : UnitAddCircle → ℂ) =ᵐ[μT] (f : L2T))
    (hψInf : (ψInf : UnitAddCircle → ℂ) =ᵐ[μT] (ψ : L2T))
    (hχInf : (χInf : UnitAddCircle → ℂ) =ᵐ[μT] (χ : L2T)) :
    (fInf • ((ψ : L2T) + star (χ : L2T)) : L2T) = (ψInf + star χInf) • (f : L2T) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) fInf ((ψ : L2T) + star (χ : L2T)),
    Lp.coeFn_add (ψ : L2T) (star (χ : L2T)), Lp.coeFn_star (χ : L2T),
    Lp.coeFn_lpSMul (r := 2) (ψInf + star χInf) (f : L2T),
    Lp.coeFn_add ψInf (star χInf), Lp.coeFn_star χInf, hfInf, hψInf, hχInf]
    with s hL haddL hstL hR haddR hstR hfs hψs hχs
  rw [hL, Pi.smul_apply', smul_eq_mul, haddL, Pi.add_apply, hstL, Pi.star_apply, RCLike.star_def,
    hR, Pi.smul_apply', smul_eq_mul, haddR, Pi.add_apply, hstR, Pi.star_apply, RCLike.star_def,
    hfs, hψs, hχs]; ring

private lemma exists_compressedMultiplier_of_isTruncatedToeplitzOp_aux
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    {A : hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
      hardyModelSpace (blaschkeProductMultiplier u as)}
    (hA : IsTruncatedToeplitzOp (blaschkeProductMultiplier u as) A) :
    ∃ ψ χ : hardyModelSpace (blaschkeProductMultiplier u as),
      ∃ ψInf χInf : LinfT,
        (ψInf : UnitAddCircle → ℂ) =ᵐ[μT] ((ψ : HardySpace) : L2T) ∧
        (χInf : UnitAddCircle → ℂ) =ᵐ[μT] ((χ : HardySpace) : L2T) ∧
        A = compressedMultiplier (blaschkeProductMultiplier u as) (ψInf + star χInf) := by
  let θ := blaschkeProductMultiplier u as
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  rw [isTruncatedToeplitzOp_iff] at hA; obtain ⟨φ, hφ⟩ := hA
  let φPlusProj : hardySubmodule := hardySubmodule.orthogonalProjectionOnto φ
  let φMinus : L2T := φ - (φPlusProj : L2T)
  have hφMinus_orth : φMinus ∈ hardySubmoduleᗮ := by
    dsimp only [φMinus, φPlusProj]; rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.sub_starProjection_mem_orthogonal φ
  have hstar_mem : star φMinus ∈ hardySubmodule := by
    rw [mem_hardySubmodule_iff]; intro n hn; rw [Lp.fourierCoeff_star]
    obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    rw [hk_eq, (mem_hardySubmodule_orthogonal_iff φMinus).mp hφMinus_orth k, star_zero]
  let u₁ : HardySpace := ⟨(φPlusProj : L2T), φPlusProj.property⟩
  let u₂ : HardySpace := ⟨star φMinus, hstar_mem⟩
  let ψ : hardyModelSpace θ := (hardyModelSpace θ).orthogonalProjectionOnto u₁
  let χ : hardyModelSpace θ := (hardyModelSpace θ).orthogonalProjectionOnto u₂
  let r₁ : HardySpace := toeplitz (star θ) u₁; let r₂ : HardySpace := toeplitz (star θ) u₂
  have hproj (v : HardySpace) : (v : L2T) =
      (((hardyModelSpace θ).orthogonalProjectionOnto v : hardyModelSpace θ) : HardySpace) +
        ((toeplitz θ (toeplitz (star θ) v) : HardySpace) : L2T) := by
    have hp := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T v)
      (starProjection_hardyModelSpace_of_isInnerMultiplier hθ)
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ← Submodule.coe_orthogonalProjectionOnto_apply] at hp
    simpa only [Submodule.coe_add] using congrArg (fun x : HardySpace ↦ (x : L2T))
      (show v = (((hardyModelSpace θ).orthogonalProjectionOnto v : hardyModelSpace θ) :
          HardySpace) + toeplitz θ (toeplitz (star θ) v) from by
        dsimp only [θ]; rw [hp, sub_add_cancel])
  obtain ⟨ψInf, hψInf⟩ := exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ
  obtain ⟨χInf, hχInf⟩ := exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as χ
  refine ⟨ψ, χ, ψInf, χInf, hψInf, hχInf,
    ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_⟩
  obtain ⟨fInf, hfInf⟩ := exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as f
  obtain ⟨gInf, hgInf⟩ := exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as g
  have hφ_eq : φ = (((ψ : HardySpace) : L2T) + star ((χ : HardySpace) : L2T)) +
      ((toeplitz θ r₁ : HardySpace) : L2T) + star ((toeplitz θ r₂ : HardySpace) : L2T) := by
    have hsum : φ = (u₁ : L2T) + star (u₂ : L2T) := by
      change φ = (φPlusProj : L2T) + star (star φMinus); rw [star_star]; dsimp only [φMinus]; abel
    rw [hsum, hproj u₁, hproj u₂, star_add]; abel
  have hsplit : fInf • φ = fInf • (((ψ : HardySpace) : L2T) + star ((χ : HardySpace) : L2T)) +
      fInf • ((toeplitz θ r₁ : HardySpace) : L2T) +
      fInf • star ((toeplitz θ r₂ : HardySpace) : L2T) := by
    rw [hφ_eq, ← Lp.multiplicationOperator_apply, map_add, map_add,
      Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply,
      Lp.multiplicationOperator_apply]
  rw [hφ f fInf hfInf, inner_modelL2Projection_eq, ← modelL2Projection_smul_eq_compressedMultiplier,
    inner_modelL2Projection_eq, hsplit, inner_add_right, inner_add_right,
    l2_smul_toeplitz_inner_eq_zero hθ (mem_hardyMultiplierAlgebra_of_ae_eq_hardySpace hfInf) g r₁,
    l2_smul_star_toeplitz_inner_eq_zero hθ (mem_hardyMultiplierAlgebra_of_ae_eq_hardySpace hgInf)
      hfInf hgInf r₂,
    add_zero, add_zero, l2_smul_add_star_eq hfInf hψInf hχInf]

/-- **Sarason's symbol reduction theorem** for finite Blaschke products: an operator on $K_\theta$
is a truncated Toeplitz operator if and only if it is a compressed multiplier $\varphi(S_\theta)$
with essentially bounded symbol $\varphi \in L^\infty(\mathbb{T})$. -/
theorem isTruncatedToeplitzOp_blaschke_iff_exists_compressedMultiplier
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (A : hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
      hardyModelSpace (blaschkeProductMultiplier u as)) :
    IsTruncatedToeplitzOp (blaschkeProductMultiplier u as) A ↔
      ∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        A = compressedMultiplier (blaschkeProductMultiplier u as) φ := by
  constructor
  · intro hA
    obtain ⟨_, _, ψInf, χInf, _, _, hEq⟩ :=
      exists_compressedMultiplier_of_isTruncatedToeplitzOp_aux u as hA
    exact ⟨ψInf + star χInf, hEq⟩
  · rintro ⟨φ, rfl⟩; exact isTruncatedToeplitzOp_compressedMultiplier _ φ

/-- Every truncated Toeplitz operator on a finite Blaschke model space $K_\theta$ is
$C_\theta$-symmetric. -/
theorem isCSymmetric_of_isTruncatedToeplitzOp_blaschke
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    {A : hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
      hardyModelSpace (blaschkeProductMultiplier u as)}
    (hA : IsTruncatedToeplitzOp (blaschkeProductMultiplier u as) A) :
    ContinuousLinearMap.IsCSymmetric
      (modelConjugationEquiv _ (isInnerMultiplier_blaschkeProductMultiplier u as)) A :=
  isCSymmetric_of_isTruncatedToeplitzOp_of_forall_memLp_top
    (isInnerMultiplier_blaschkeProductMultiplier u as)
    (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as) hA

private def modelLpTop (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    hardyModelSpace (blaschkeProductMultiplier u as) →ₗ[ℂ] LinfT where
  toFun ψ := Classical.choose (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ)
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [Classical.choose_spec (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as _),
      Classical.choose_spec (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ₁),
      Classical.choose_spec (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ₂),
      Lp.coeFn_add (Classical.choose (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ₁))
        (Classical.choose (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ₂)),
      Lp.coeFn_add ((ψ₁ : HardySpace) : L2T) ((ψ₂ : HardySpace) : L2T)]
      with s hs12 hs1 hs2 hadd1 hadd2
    rw [hs12, show (((ψ₁ + ψ₂ : hardyModelSpace (blaschkeProductMultiplier u as)) : HardySpace) :
        L2T) s = ((ψ₁ : HardySpace) : L2T) s + ((ψ₂ : HardySpace) : L2T) s from
      (hadd2.trans (Pi.add_apply _ _ s)), hadd1, Pi.add_apply, hs1, hs2]
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [Classical.choose_spec (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as _),
      Classical.choose_spec (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ),
      Lp.coeFn_smul c (Classical.choose (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ)),
      Lp.coeFn_smul c ((ψ : HardySpace) : L2T)] with s hcs hs hsm1 hsm2
    rw [hcs, show (((c • ψ : hardyModelSpace (blaschkeProductMultiplier u as)) : HardySpace) :
        L2T) s = c * ((ψ : HardySpace) : L2T) s from
      (hsm2.trans (by simp [Pi.smul_apply, smul_eq_mul])),
      RingHom.id_apply, hsm1, Pi.smul_apply, smul_eq_mul, hs]

private lemma modelLpTop_ae (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (ψ : hardyModelSpace (blaschkeProductMultiplier u as)) :
    (modelLpTop u as ψ : UnitAddCircle → ℂ) =ᵐ[μT] ((ψ : HardySpace) : L2T) :=
  Classical.choose_spec (exists_lpTop_ae_eq_of_mem_blaschkeModelSpace u as ψ)

private lemma compressedMultiplier_add (θ φ₁ φ₂ : LinfT) :
    compressedMultiplier θ (φ₁ + φ₂) =
      compressedMultiplier θ φ₁ + compressedMultiplier θ φ₂ :=
  ContinuousLinearMap.ext fun f ↦ by
    simp only [compressedMultiplier_apply, add_apply]
    rw [map_add (toeplitz : LinfT →L[ℂ] HardySpace →L[ℂ] HardySpace), add_apply, map_add]

private lemma compressedMultiplier_smul (θ : LinfT) (c : ℂ) (φ : LinfT) :
    compressedMultiplier θ (c • φ) = c • compressedMultiplier θ φ :=
  ContinuousLinearMap.ext fun f ↦ by
    simp only [compressedMultiplier_apply, smul_apply]
    rw [map_smul (toeplitz : LinfT →L[ℂ] HardySpace →L[ℂ] HardySpace), smul_apply, map_smul]

private lemma compressedMultiplier_one_sub_smul_sub_star (θ : LinfT) (c : ℂ) :
    compressedMultiplier θ ((1 - starRingEnd ℂ c • θ) - star (1 - starRingEnd ℂ c • θ)) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  have hsym : (1 - starRingEnd ℂ c • θ) - star (1 - starRingEnd ℂ c • θ) =
      c • star θ - starRingEnd ℂ c • θ := by
    rw [star_sub, star_one, star_smul, RCLike.star_def, Complex.conj_conj,
      sub_sub_sub_cancel_left]
  have htf (x : hardyModelSpace θ) :
      hardySubmodule.orthogonalProjectionOnto (θ • ((x : HardySpace) : L2T)) =
        toeplitz θ (x : HardySpace) := by
    rw [toeplitz_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]
  have h1 : ⟪((g : HardySpace) : L2T), (star θ) • ((f : HardySpace) : L2T)⟫_ℂ = 0 := by
    rw [← Lp.multiplicationOperator_apply, ← Lp.adjoint_multiplicationOperator,
      ContinuousLinearMap.adjoint_inner_right, Lp.multiplicationOperator_apply,
      ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (f : HardySpace)]
    change ⟪hardySubmodule.orthogonalProjectionOnto (θ • ((g : HardySpace) : L2T)),
      (f : HardySpace)⟫_ℂ = 0
    rw [htf g]; exact (mem_hardyModelSpace_iff.mp f.property) (g : HardySpace)
  have h2 : ⟪((g : HardySpace) : L2T), θ • ((f : HardySpace) : L2T)⟫_ℂ = 0 := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (g : HardySpace)]
    change ⟪(g : HardySpace),
      hardySubmodule.orthogonalProjectionOnto (θ • ((f : HardySpace) : L2T))⟫_ℂ = 0
    rw [htf f, ← inner_conj_symm,
      (mem_hardyModelSpace_iff.mp g.property) (f : HardySpace), map_zero]
  rw [← modelL2Projection_smul_eq_compressedMultiplier, inner_modelL2Projection_eq, zero_apply,
    inner_zero_right, hsym, lpSMul_sub_left, lpSMul_smul_left, lpSMul_smul_left, inner_sub_right,
    inner_smul_right, inner_smul_right, h1, h2, mul_zero, mul_zero, sub_zero]

private lemma modelLpTop_kernel_zero (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) :
    modelLpTop u as (modelReproducingKernel (blaschkeProductMultiplier u as)
        ⟨0, Metric.mem_ball_self zero_lt_one⟩) =
      (1 : LinfT) - starRingEnd ℂ (blaschkeProductEval u as 0) •
        blaschkeProductMultiplier u as := by
  let z0 : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let θ := blaschkeProductMultiplier u as
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  have hrk0 : HardySpace.reproducingKernel z0 = hardyBasis 0 := by
    apply hardyBasis.repr.injective; ext m
    rw [HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self, lp.coeFn_single,
      Pi.single_apply]
    rcases m with _ | m' <;> simp [z0]
  have hk0_coe := coe_modelReproducingKernel_of_isInnerMultiplier hθ z0
  rw [hrk0, ← blaschkeProductEval_eq_diskFunction_toeplitz u as (by simp [z0])] at hk0_coe
  have hk0_l2 : ((modelReproducingKernel θ z0 : HardySpace) : L2T) =
      ((hardyBasis 0 : HardySpace) : L2T) - starRingEnd ℂ (blaschkeProductEval u as 0) •
        ((toeplitz θ (hardyBasis 0) : HardySpace) : L2T) := by
    simpa only [Submodule.coe_sub, Submodule.coe_smul] using
      congrArg (fun x : HardySpace ↦ (x : L2T)) hk0_coe
  have hspec := modelLpTop_ae u as (modelReproducingKernel θ z0)
  rw [hk0_l2, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
    at hspec
  apply Lp.ext
  filter_upwards [hspec,
    Lp.coeFn_sub (1 : LinfT) (starRingEnd ℂ (blaschkeProductEval u as 0) • θ),
    Lp.coeFn_one (E := ℂ) (μ := μT),
    Lp.coeFn_smul (starRingEnd ℂ (blaschkeProductEval u as 0)) θ,
    Lp.coeFn_sub ((hardyBasis 0 : HardySpace) : L2T)
      (starRingEnd ℂ (blaschkeProductEval u as 0) •
        (Lp.multiplicationOperator θ ((hardyBasis 0 : HardySpace) : L2T) : L2T)),
    Lp.coeFn_smul (starRingEnd ℂ (blaschkeProductEval u as 0))
      (Lp.multiplicationOperator θ ((hardyBasis 0 : HardySpace) : L2T) : L2T),
    Lp.multiplicationOperator_ae θ ((hardyBasis 0 : HardySpace) : L2T),
    coe_hardyBasis_zero_ae] with s hs hsubR h1 hsmR hsubL hsmL hmul h0
  rw [hs, hsubR, Pi.sub_apply, h1, Pi.one_apply, hsmR, Pi.smul_apply, smul_eq_mul,
    hsubL, Pi.sub_apply, h0, hsmL, Pi.smul_apply, smul_eq_mul, hmul, smul_eq_mul, h0, mul_one]

/-- **Sarason's dimension bound**: for a nonconstant finite Blaschke product
$\theta = B_{u, as}$ of degree $n = |as| \ge 1$, the complex dimension of the truncated Toeplitz
space $\mathcal{T}_\theta$ is at most $2n - 1$. -/
theorem finrank_truncatedToeplitzSubmodule_le
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ []) :
    Module.finrank ℂ (truncatedToeplitzSubmodule (blaschkeProductMultiplier u as)) ≤
      2 * as.length - 1 := by
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  let Cθ := modelConjugation (blaschkeProductMultiplier u as) hθ
  let Φ : (hardyModelSpace (blaschkeProductMultiplier u as) ×
        hardyModelSpace (blaschkeProductMultiplier u as)) →ₗ[ℂ]
      (hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
        hardyModelSpace (blaschkeProductMultiplier u as)) :=
    { toFun p := compressedMultiplier (blaschkeProductMultiplier u as)
        (modelLpTop u as p.1 + star (modelLpTop u as (Cθ p.2)))
      map_add' p q := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, star_add, compressedMultiplier_add]; abel
      map_smul' c p := by
        have h1 : modelLpTop u as (c • p).1 = c • modelLpTop u as p.1 := map_smul _ c p.1
        have h2 : star (modelLpTop u as (Cθ (c • p).2)) = c • star (modelLpTop u as (Cθ p.2)) := by
          change star (modelLpTop u as (Cθ (c • p.2))) = _
          rw [map_smulₛₗ, map_smul, star_smul, RCLike.star_def, Complex.conj_conj]
        rw [h1, h2, compressedMultiplier_add, compressedMultiplier_add, compressedMultiplier_smul,
          compressedMultiplier_smul, RingHom.id_apply, smul_add] }
  have hle_range :
      truncatedToeplitzSubmodule (blaschkeProductMultiplier u as) ≤ LinearMap.range Φ := by
    intro A hA; rw [mem_truncatedToeplitzSubmodule_iff] at hA
    obtain ⟨ψ, χ, ψInf, χInf, hψInf, hχInf, rfl⟩ :=
      exists_compressedMultiplier_of_isTruncatedToeplitzOp_aux u as hA
    refine ⟨(ψ, Cθ χ), ?_⟩
    change compressedMultiplier _ (modelLpTop u as ψ + star (modelLpTop u as (Cθ (Cθ χ)))) = _
    rw [modelConjugation_modelConjugation hθ χ,
      Lp.ext ((modelLpTop_ae u as ψ).trans hψInf.symm),
      Lp.ext ((modelLpTop_ae u as χ).trans hχInf.symm)]
  let k0 := modelReproducingKernel (blaschkeProductMultiplier u as)
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hk0_ne : k0 ≠ 0 := fun hk0 ↦ by
    have hnorm := norm_modelReproducingKernel_sq_of_isInnerMultiplier hθ
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
    rw [← blaschkeProductEval_eq_diskFunction_toeplitz u as (by simp)] at hnorm
    have hlt := norm_blaschkeProductEval_lt_one u as has (Metric.mem_ball_self zero_lt_one)
    have hpos : 0 < 1 - ‖blaschkeProductEval u as 0‖ ^ 2 := by
      nlinarith [norm_nonneg (blaschkeProductEval u as 0)]
    change ‖k0‖ ^ 2 = _ at hnorm
    rw [hk0, norm_zero, zero_pow two_ne_zero] at hnorm
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, div_one] at hnorm; linarith
  have hker_mem : (k0, -(Cθ k0)) ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker]
    change compressedMultiplier (blaschkeProductMultiplier u as)
      (modelLpTop u as k0 + star (modelLpTop u as (Cθ (-Cθ k0)))) = 0
    rw [show Cθ (-Cθ k0) = -k0 by rw [map_neg, modelConjugation_modelConjugation],
      map_neg, star_neg, ← sub_eq_add_neg, modelLpTop_kernel_zero]
    exact compressedMultiplier_one_sub_smul_sub_star _ _
  have : FiniteDimensional ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) :=
    finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u as
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Φ) :=
    Module.finrank_pos_iff.mpr (nontrivial_iff.mpr ⟨⟨(k0, -(Cθ k0)), hker_mem⟩, 0, fun h ↦
      hk0_ne (congrArg (fun p : LinearMap.ker Φ ↦ p.1.1) h)⟩)
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  have hprod : Module.finrank ℂ (hardyModelSpace (blaschkeProductMultiplier u as) ×
        hardyModelSpace (blaschkeProductMultiplier u as)) = 2 * as.length := by
    rw [Module.finrank_prod, finrank_hardyModelSpace_blaschkeProductMultiplier]; ring
  have hle1 := Submodule.finrank_mono hle_range
  omega

end SymbolReductionAndDimension

/-! ### Section 3: Argument Convention and Modified Clark Orthonormal Bases -/

section ModifiedClarkBasis

/-- Argument of a complex number $z$ taken in $[0, 2\pi)$ rather than $(-\pi, \pi]$. -/
def argZeroTwoPi (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Definitional formula for `HardyModelSpace.argZeroTwoPi`. -/
theorem argZeroTwoPi_def (z : ℂ) :
    argZeroTwoPi z = if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi :=
  (rfl)

/-- Every value of `HardyModelSpace.argZeroTwoPi` lies in $[0, 2\pi)$. -/
theorem argZeroTwoPi_mem_Ico (z : ℂ) : argZeroTwoPi z ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [argZeroTwoPi_def]; have hgt := Complex.neg_pi_lt_arg z; have hle := Complex.arg_le_pi z
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

/-- Exponential recovery $e^{i \arg_{[0, 2\pi)}(z)} = z$ for every unimodular $z \in \mathbb{C}$. -/
theorem exp_I_mul_argZeroTwoPi_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * argZeroTwoPi z) = z := by
  rw [argZeroTwoPi_def]
  have hpolar : Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul, mul_comm (z.arg : ℂ) Complex.I] at h
  split_ifs
  · exact hpolar
  · push_cast; rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * (Real.pi : ℂ)),
      Complex.exp_two_pi_mul_I, mul_one, hpolar]

/-- Half-angle unimodular square root $\exp(\frac{i}{2} \arg_{[0, 2\pi)}(z))$. -/
def halfArgSqrt (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (argZeroTwoPi z / 2))

/-- Definitional formula for `HardyModelSpace.halfArgSqrt`. -/
theorem halfArgSqrt_def (z : ℂ) :
    halfArgSqrt z = Complex.exp (Complex.I * (argZeroTwoPi z / 2)) :=
  (rfl)

/-- `HardyModelSpace.halfArgSqrt` always has norm $1$. -/
@[simp]
theorem norm_halfArgSqrt (z : ℂ) : ‖halfArgSqrt z‖ = 1 := by
  rw [halfArgSqrt_def, mul_comm Complex.I _]; norm_cast; exact Complex.norm_exp_ofReal_mul_I _

/-- `HardyModelSpace.halfArgSqrt` is always nonzero. -/
theorem halfArgSqrt_ne_zero (z : ℂ) : halfArgSqrt z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Squaring `HardyModelSpace.halfArgSqrt z` recovers $z$ when $|z| = 1$. -/
theorem halfArgSqrt_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : halfArgSqrt z ^ 2 = z := by
  rw [halfArgSqrt_def, sq, ← Complex.exp_add]
  convert exp_I_mul_argZeroTwoPi_of_norm_eq_one hz using 2; ring

private lemma norm_clarkTarget_eq_one (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α : Circle) :
    ‖((α : ℂ) + blaschkeProductEval u as t.1) /
        (1 + starRingEnd ℂ (blaschkeProductEval u as t.1) * (α : ℂ))‖ = 1 := by
  set w : ℂ := blaschkeProductEval u as t.1
  have hw : ‖w‖ < 1 := norm_blaschkeProductEval_lt_one u as has t.2
  have hne : (α : ℂ) + w ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_neg, Circle.norm_coe] at hn; linarith
  rw [show 1 + starRingEnd ℂ w * (α : ℂ) = (α : ℂ) * starRingEnd ℂ ((α : ℂ) + w) by
      rw [map_add, mul_add, circle_mul_conj]; ring,
    norm_div, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hne)]

/-- Modified Clark unimodular target value
$\gamma_{t, \alpha} = \frac{\alpha + \theta(t)}{1 + \overline{\theta(t)}\,\alpha} \in S^1$. -/
def clarkTarget (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) : Circle :=
  ⟨((α : ℂ) + blaschkeProductEval u as t.1) /
      (1 + starRingEnd ℂ (blaschkeProductEval u as t.1) * (α : ℂ)),
    mem_sphere_zero_iff_norm.mpr (norm_clarkTarget_eq_one u as has t α)⟩

/-- Coercion of `HardyModelSpace.clarkTarget` to $\mathbb{C}$. -/
@[simp]
theorem coe_clarkTarget (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) :
    ((clarkTarget u as has t α : Circle) : ℂ) =
      ((α : ℂ) + blaschkeProductEval u as t.1) /
        (1 + starRingEnd ℂ (blaschkeProductEval u as t.1) * (α : ℂ)) :=
  (rfl)

/-- Unimodular phase factor
$e^{\frac{i}{2}(\arg_{[0, 2\pi)}(\bar{\zeta}) + \arg_{[0, 2\pi)}(\gamma_{t, \alpha}))}$
used in the modified Clark orthonormal basis. -/
def modifiedClarkPhase (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle) : ℂ :=
  halfArgSqrt (starRingEnd ℂ (ζ : ℂ)) * halfArgSqrt (clarkTarget u as has t α : ℂ)

/-- Definitional formula for `HardyModelSpace.modifiedClarkPhase`. -/
theorem modifiedClarkPhase_def (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle) :
    modifiedClarkPhase u as has t α ζ =
      halfArgSqrt (starRingEnd ℂ (ζ : ℂ)) * halfArgSqrt (clarkTarget u as has t α : ℂ) :=
  (rfl)

/-- Normalization coefficient of a modified Clark basis vector at boundary point $\zeta \in S^1$. -/
def modifiedClarkCoeff (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle) : ℂ :=
  modifiedClarkPhase u as has t α ζ / (‖boundaryModelKernel u as ζ‖ : ℂ)

/-- Definitional formula for `HardyModelSpace.modifiedClarkCoeff`. -/
theorem modifiedClarkCoeff_def (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle) :
    modifiedClarkCoeff u as has t α ζ =
      modifiedClarkPhase u as has t α ζ / (‖boundaryModelKernel u as ζ‖ : ℂ) :=
  (rfl)

/-- Every `HardyModelSpace.modifiedClarkPhase` has norm $1$. -/
@[simp]
theorem norm_modifiedClarkPhase (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle) :
    ‖modifiedClarkPhase u as has t α ζ‖ = 1 := by
  rw [modifiedClarkPhase_def, norm_mul, norm_halfArgSqrt, norm_halfArgSqrt, mul_one]

/-- Squaring `HardyModelSpace.modifiedClarkPhase` yields $\bar{\zeta} \gamma_{t, \alpha}$. -/
theorem modifiedClarkPhase_sq (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle) :
    modifiedClarkPhase u as has t α ζ ^ 2 =
      starRingEnd ℂ (ζ : ℂ) * (clarkTarget u as has t α : ℂ) := by
  rw [modifiedClarkPhase_def, mul_pow,
    halfArgSqrt_sq_of_norm_eq_one (by rw [Complex.norm_conj, Circle.norm_coe]),
    halfArgSqrt_sq_of_norm_eq_one (Circle.norm_coe _)]

/-- Conjugate ratio identity for modified Clark coefficients. -/
theorem star_div_modifiedClarkCoeff (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ₁ ζ₂ : Circle) :
    starRingEnd ℂ (modifiedClarkCoeff u as has t α ζ₁ / modifiedClarkCoeff u as has t α ζ₂) =
      ((‖boundaryModelKernel u as ζ₂‖ / ‖boundaryModelKernel u as ζ₁‖ : ℝ) : ℂ) *
        (halfArgSqrt (starRingEnd ℂ (ζ₂ : ℂ)) / halfArgSqrt (starRingEnd ℂ (ζ₁ : ℂ))) := by
  have hk1 : ‖boundaryModelKernel u as ζ₁‖ ≠ 0 := (norm_boundaryModelKernel_pos u as has ζ₁).ne'
  have hk2 : ‖boundaryModelKernel u as ζ₂‖ ≠ 0 := (norm_boundaryModelKernel_pos u as has ζ₂).ne'
  have hγ : halfArgSqrt (clarkTarget u as has t α : ℂ) ≠ 0 := halfArgSqrt_ne_zero _
  have h1 : halfArgSqrt (starRingEnd ℂ (ζ₁ : ℂ)) ≠ 0 := halfArgSqrt_ne_zero _
  have h2 : halfArgSqrt (starRingEnd ℂ (ζ₂ : ℂ)) ≠ 0 := halfArgSqrt_ne_zero _
  have hconj (z : ℂ) : starRingEnd ℂ (halfArgSqrt z) = (halfArgSqrt z)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', norm_halfArgSqrt, Complex.ofReal_one,
      one_pow])
  rw [modifiedClarkCoeff_def, modifiedClarkCoeff_def, modifiedClarkPhase_def,
    modifiedClarkPhase_def,
    show (halfArgSqrt (starRingEnd ℂ (ζ₁ : ℂ)) * halfArgSqrt (clarkTarget u as has t α : ℂ) /
          (‖boundaryModelKernel u as ζ₁‖ : ℂ)) /
        (halfArgSqrt (starRingEnd ℂ (ζ₂ : ℂ)) * halfArgSqrt (clarkTarget u as has t α : ℂ) /
          (‖boundaryModelKernel u as ζ₂‖ : ℂ)) =
        ((‖boundaryModelKernel u as ζ₂‖ / ‖boundaryModelKernel u as ζ₁‖ : ℝ) : ℂ) *
          (halfArgSqrt (starRingEnd ℂ (ζ₁ : ℂ)) / halfArgSqrt (starRingEnd ℂ (ζ₂ : ℂ))) by
      push_cast; field_simp [hk1, hk2, hγ, h2],
    map_mul, map_div₀, Complex.conj_ofReal, hconj, hconj]
  field_simp [h1, h2]

private def modifiedClarkVec (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle) :
    hardyModelSpace (blaschkeProductMultiplier u as) :=
  modifiedClarkCoeff u as has t α ζ • boundaryModelKernel u as ζ

private lemma orthonormal_modifiedClarkVec (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α : Circle)
    (η : Fin as.length → Circle) (hη_inj : Function.Injective η)
    (hη_eq : ∀ i, blaschkeProductEval u as (η i : ℂ) = (clarkTarget u as has t α : ℂ)) :
    Orthonormal ℂ (fun i : Fin as.length ↦ modifiedClarkVec u as has t α (η i)) := by
  rw [orthonormal_iff_ite]; intro i j; dsimp only [modifiedClarkVec]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, modifiedClarkCoeff_def, map_div₀, Complex.conj_ofReal]
    have hph : starRingEnd ℂ (modifiedClarkPhase u as has t α (η i)) *
        modifiedClarkPhase u as has t α (η i) = 1 := by
      rw [Complex.conj_mul', norm_modifiedClarkPhase, Complex.ofReal_one, one_pow]
    have hk_ne : (‖boundaryModelKernel u as (η i)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_boundaryModelKernel_pos u as has (η i)).ne'
    field_simp [hk_ne]; rw [hph, one_mul]; rfl
  · simp only [hij, ↓reduceIte, inner_smul_left, inner_smul_right,
      inner_boundaryModelKernel_eq_zero_of_eq u as (hη_inj.ne hij)
        ((hη_eq i).trans (hη_eq j).symm), mul_zero]

/-- **Modified Clark orthonormal basis** of $K_\theta$ attached to parameters
$t \in \mathbb{D}$, $\alpha \in S^1$, and an enumeration $\eta$ of the $n$ distinct boundary
preimages of $\gamma_{t, \alpha}$. -/
def modifiedClarkBasis (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (η : Fin as.length → Circle)
    (hη_inj : Function.Injective η)
    (hη_eq : ∀ i, blaschkeProductEval u as (η i : ℂ) = (clarkTarget u as has t α : ℂ)) :
    OrthonormalBasis (Fin as.length) ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) :=
  have hon := orthonormal_modifiedClarkVec u as has t α η hη_inj hη_eq
  have : FiniteDimensional ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) :=
    finiteDimensional_hardyModelSpace_blaschkeProductMultiplier u as
  have hsp : ⊤ ≤ Submodule.span ℂ
      (Set.range (fun i : Fin as.length ↦ modifiedClarkVec u as has t α (η i))) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_hardyModelSpace_blaschkeProductMultiplier])).ge
  OrthonormalBasis.mk hon hsp

/-- Evaluation of `HardyModelSpace.modifiedClarkBasis` at index `i`. -/
@[simp]
theorem modifiedClarkBasis_apply (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α : Circle)
    (η : Fin as.length → Circle) (hη_inj : Function.Injective η)
    (hη_eq : ∀ i, blaschkeProductEval u as (η i : ℂ) = (clarkTarget u as has t α : ℂ))
    (i : Fin as.length) :
    modifiedClarkBasis u as has t α η hη_inj hη_eq i =
      modifiedClarkCoeff u as has t α (η i) • boundaryModelKernel u as (η i) := by
  dsimp only [modifiedClarkBasis]; rw [OrthonormalBasis.coe_mk]; rfl

/-- Every modified Clark orthonormal basis is $C_\theta$-real. -/
theorem isCRealBasis_modifiedClarkBasis (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α : Circle)
    (η : Fin as.length → Circle) (hη_inj : Function.Injective η)
    (hη_eq : ∀ i, blaschkeProductEval u as (η i : ℂ) = (clarkTarget u as has t α : ℂ)) :
    IsCRealBasis (modelConjugationEquiv _ (isInnerMultiplier_blaschkeProductMultiplier u as))
      (modifiedClarkBasis u as has t α η hη_inj hη_eq) := by
  rw [isCRealBasis_iff]; intro i
  rw [modifiedClarkBasis_apply, modelConjugationEquiv_apply, map_smulₛₗ,
    modelConjugation_boundaryModelKernel, hη_eq i, smul_smul]; congr 1
  rw [modifiedClarkCoeff_def, map_div₀, Complex.conj_ofReal]
  have hph_ne : modifiedClarkPhase u as has t α (η i) ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0; rw [norm_modifiedClarkPhase, norm_zero] at hn; norm_num at hn
  have hconj_ph : starRingEnd ℂ (modifiedClarkPhase u as has t α (η i)) =
      (modifiedClarkPhase u as has t α (η i))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      rw [Complex.mul_conj', norm_modifiedClarkPhase, Complex.ofReal_one, one_pow])
  rw [hconj_ph, div_mul_eq_mul_div, mul_comm (clarkTarget u as has t α : ℂ),
    ← modifiedClarkPhase_sq, sq, ← mul_assoc, inv_mul_cancel₀ hph_ne, one_mul]

/-- Existence of the $n$ distinct boundary preimages defining a modified Clark orthonormal
basis. -/
theorem exists_modifiedClarkBasis_points (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α : Circle) :
    ∃ η : Fin as.length → Circle,
      Function.Injective η ∧
      ∀ i, blaschkeProductEval u as (η i : ℂ) = (clarkTarget u as has t α : ℂ) := by
  obtain ⟨η, hη_inj, hη_eq, -⟩ :=
    exists_bijective_preimages_blaschkeProductEval u as has (clarkTarget u as has t α)
  exact ⟨η, hη_inj, hη_eq⟩

end ModifiedClarkBasis

/-! ### Section 4: Generalized Clark Unitary Operators $U_{t, \alpha}$ -/

section GeneralizedClarkOp

/-- Frostman compressed shift $S_{\theta, t} \coloneqq b_t(S_\theta)$ on $K_\theta$ for
$t \in \mathbb{D}$. -/
def frostmanShift (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (t : Metric.ball (0 : ℂ) 1) :
    hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
      hardyModelSpace (blaschkeProductMultiplier u as) :=
  compressedMultiplier (blaschkeProductMultiplier u as) (blaschkeFactorLp t.1)

/-- Definitional formula for `HardyModelSpace.frostmanShift`. -/
theorem frostmanShift_def (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (t : Metric.ball (0 : ℂ) 1) :
    frostmanShift u as t =
      compressedMultiplier (blaschkeProductMultiplier u as) (blaschkeFactorLp t.1) :=
  (rfl)

/-- Generalized Clark unitary rank-one perturbation
$U_{t, \alpha} \coloneqq b_t(S_\theta) + \frac{\alpha + \theta(t)}{\|k_t^\theta\|^2}
(k_t^\theta \otimes C_\theta k_t^\theta)$ on $K_\theta$. -/
def generalizedClarkOp (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) :
    hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
      hardyModelSpace (blaschkeProductMultiplier u as) :=
  frostmanShift u as t +
    (((α : ℂ) + blaschkeProductEval u as t.1) /
      (‖modelReproducingKernel (blaschkeProductMultiplier u as) t‖ ^ 2 : ℂ)) •
      InnerProductSpace.rankOne ℂ (modelReproducingKernel (blaschkeProductMultiplier u as) t)
        (modelConjugation _ (isInnerMultiplier_blaschkeProductMultiplier u as)
          (modelReproducingKernel (blaschkeProductMultiplier u as) t))

/-- Definitional formula for `HardyModelSpace.generalizedClarkOp`. -/
theorem generalizedClarkOp_def (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) :
    generalizedClarkOp u as t α =
      frostmanShift u as t +
        (((α : ℂ) + blaschkeProductEval u as t.1) /
          (‖modelReproducingKernel (blaschkeProductMultiplier u as) t‖ ^ 2 : ℂ)) •
          InnerProductSpace.rankOne ℂ (modelReproducingKernel (blaschkeProductMultiplier u as) t)
            (modelConjugation _ (isInnerMultiplier_blaschkeProductMultiplier u as)
              (modelReproducingKernel (blaschkeProductMultiplier u as) t)) :=
  (rfl)

private lemma frostman_pointwise_alg {z t ζ γ θz nt2 : ℂ}
    (h1 : 1 - starRingEnd ℂ t * z ≠ 0) (h2 : 1 - starRingEnd ℂ ζ * z ≠ 0)
    (h3 : 1 - starRingEnd ℂ t * ζ ≠ 0) (ht : t * starRingEnd ℂ t = nt2)
    (hζ : ζ * starRingEnd ℂ ζ = 1) :
    ((z - t) / (1 - starRingEnd ℂ t * z)) *
        ((1 - starRingEnd ℂ γ * θz) / (1 - starRingEnd ℂ ζ * z)) -
      ((ζ - t) / (1 - starRingEnd ℂ t * ζ)) *
        ((1 - starRingEnd ℂ γ * θz) / (1 - starRingEnd ℂ ζ * z)) =
      (-(ζ * (1 - nt2) / (1 - starRingEnd ℂ t * ζ))) * (1 - starRingEnd ℂ t * z)⁻¹ -
        (-(ζ * (1 - nt2) / (1 - starRingEnd ℂ t * ζ))) * starRingEnd ℂ γ *
          (θz * (1 - starRingEnd ℂ t * z)⁻¹) := by
  have hquo : (z - ζ) / (1 - starRingEnd ℂ ζ * z) = -ζ := by
    rw [div_eq_iff h2]; calc z - ζ = (ζ * starRingEnd ℂ ζ) * z - ζ := by rw [hζ, one_mul]
      _ = -ζ * (1 - starRingEnd ℂ ζ * z) := by ring
  rw [← sub_mul, div_sub_div _ _ h1 h3, ← ht]
  calc ((z - t) * (1 - starRingEnd ℂ t * ζ) - (1 - starRingEnd ℂ t * z) * (ζ - t)) /
          ((1 - starRingEnd ℂ t * z) * (1 - starRingEnd ℂ t * ζ)) *
        ((1 - starRingEnd ℂ γ * θz) / (1 - starRingEnd ℂ ζ * z))
      = (1 - t * starRingEnd ℂ t) * ((z - ζ) / (1 - starRingEnd ℂ ζ * z)) *
          (1 - starRingEnd ℂ γ * θz) /
          ((1 - starRingEnd ℂ t * z) * (1 - starRingEnd ℂ t * ζ)) := by ring
    _ = _ := by rw [hquo, ht]; field_simp [h1, h3]; ring

private lemma frostmanShift_sub_eigen_kernel (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α ζ : Circle)
    (hζ : blaschkeProductEval u as (ζ : ℂ) = (clarkTarget u as has t α : ℂ)) :
    frostmanShift u as t (boundaryModelKernel u as ζ) -
        Complex.blaschkeFactor t.1 (ζ : ℂ) • boundaryModelKernel u as ζ =
      (-((ζ : ℂ) * (1 - (‖t.1‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ t.1 * (ζ : ℂ)))) •
        modelReproducingKernel (blaschkeProductMultiplier u as) t := by
  let θ := blaschkeProductMultiplier u as
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  let kζ := boundaryModelKernel u as ζ; let γ := clarkTarget u as has t α
  let c0 : ℂ := -((ζ : ℂ) * (1 - (‖t.1‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ t.1 * (ζ : ℂ)))
  have ht_lt : ‖t.1‖ < 1 := mem_ball_zero_iff.mp t.2
  have hden_tζ : 1 - starRingEnd ℂ t.1 * (ζ : ℂ) ≠ 0 := norm_pos_iff.mp
    (by linarith [norm_one_sub_conj_mul_ge (a := t.1) (z := (ζ : ℂ)) (by rw [Circle.norm_coe])])
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [frostmanShift_def, inner_sub_right, inner_smul_right,
    ← modelL2Projection_smul_eq_compressedMultiplier, inner_modelL2Projection_eq]
  change _ - _ * ⟪((g : HardySpace) : L2T), ((kζ : HardySpace) : L2T)⟫_ℂ = _
  rw [← inner_smul_right, ← inner_sub_right]
  have hdiff_l2 :
      blaschkeFactorLp t.1 • ((kζ : HardySpace) : L2T) -
          Complex.blaschkeFactor t.1 (ζ : ℂ) • ((kζ : HardySpace) : L2T) =
        c0 • ((HardySpace.reproducingKernel t : HardySpace) : L2T) -
          (c0 * starRingEnd ℂ (γ : ℂ)) •
            ((toeplitz θ (HardySpace.reproducingKernel t) : HardySpace) : L2T) := by
    apply Lp.ext
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
    filter_upwards [
      Lp.coeFn_sub (blaschkeFactorLp t.1 • ((kζ : HardySpace) : L2T))
        (Complex.blaschkeFactor t.1 (ζ : ℂ) • ((kζ : HardySpace) : L2T)),
      Lp.coeFn_lpSMul (r := 2) (blaschkeFactorLp t.1) ((kζ : HardySpace) : L2T),
      Lp.coeFn_smul (Complex.blaschkeFactor t.1 (ζ : ℂ)) ((kζ : HardySpace) : L2T),
      Lp.coeFn_sub (c0 • ((HardySpace.reproducingKernel t : HardySpace) : L2T))
        ((c0 * starRingEnd ℂ (γ : ℂ)) •
          (Lp.multiplicationOperator θ (HardySpace.reproducingKernel t : L2T) : L2T)),
      Lp.coeFn_smul c0 ((HardySpace.reproducingKernel t : HardySpace) : L2T),
      Lp.coeFn_smul (c0 * starRingEnd ℂ (γ : ℂ))
        (Lp.multiplicationOperator θ (HardySpace.reproducingKernel t : L2T) : L2T),
      Lp.multiplicationOperator_ae θ (HardySpace.reproducingKernel t : L2T),
      coeFn_blaschkeFactorLp ht_lt, modelSpaceEval_ae_eq_coeFn u as kζ,
      ae_reproducingKernel_eq t, blaschkeProductEval_ae_eq_coeFn u as, ae_toCircle_ne ζ]
      with s hsL hmulL hsmL hsR hsm1R hsm2R hmulTrk hbt hkζs hrks hθs hne
    rw [hsL, Pi.sub_apply, hmulL, Pi.smul_apply', smul_eq_mul, hsmL, Pi.smul_apply, smul_eq_mul,
      hsR, Pi.sub_apply, hsm1R, Pi.smul_apply, smul_eq_mul, hsm2R, Pi.smul_apply, smul_eq_mul,
      hmulTrk, smul_eq_mul, hbt, hkζs, hrks, hθs, fourier_one,
      modelSpaceEval_boundaryModelKernel_of_ne u as ζ (by simp [Circle.norm_coe]) hne, hζ]
    have hden_ts : 1 - starRingEnd ℂ t.1 * toC s ≠ 0 := norm_pos_iff.mp
      (by linarith [norm_one_sub_conj_mul_ge (a := t.1) (z := toC s) (by rw [Circle.norm_coe])])
    exact frostman_pointwise_alg hden_ts (one_sub_conj_circle_mul_ne_zero hne) hden_tζ
      (Complex.mul_conj' t.1) (circle_mul_conj ζ)
  have hgrk : ⟪((g : HardySpace) : L2T), ((HardySpace.reproducingKernel t : HardySpace) : L2T)⟫_ℂ =
      ⟪g, modelReproducingKernel θ t⟫_ℂ := by
    change ⟪(g : HardySpace), HardySpace.reproducingKernel t⟫_ℂ = ⟪g, modelReproducingKernel θ t⟫_ℂ
    rw [← inner_conj_symm, HardySpace.inner_reproducingKernel t (g : HardySpace),
      ← inner_modelReproducingKernel θ t g, inner_conj_symm]
  have hgTrk : ⟪((g : HardySpace) : L2T),
      ((toeplitz θ (HardySpace.reproducingKernel t) : HardySpace) : L2T)⟫_ℂ = 0 := by
    change ⟪(g : HardySpace), toeplitz θ (HardySpace.reproducingKernel t)⟫_ℂ = 0
    rw [← inner_conj_symm, (mem_hardyModelSpace_iff.mp g.property) _, map_zero]
  rw [hdiff_l2, inner_sub_right, inner_smul_right, inner_smul_right, hgrk, hgTrk, mul_zero,
    sub_zero, inner_smul_right]

private lemma clark_rankOne_coeff_eq (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1) (α ζ : Circle)
    (hζ : blaschkeProductEval u as (ζ : ℂ) = (clarkTarget u as has t α : ℂ)) :
    (((α : ℂ) + blaschkeProductEval u as t.1) /
        (‖modelReproducingKernel (blaschkeProductMultiplier u as) t‖ ^ 2 : ℂ)) *
        ⟪modelConjugation (blaschkeProductMultiplier u as)
            (isInnerMultiplier_blaschkeProductMultiplier u as)
            (modelReproducingKernel (blaschkeProductMultiplier u as) t),
          boundaryModelKernel u as ζ⟫_ℂ =
      (ζ : ℂ) * (1 - (‖t.1‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ t.1 * (ζ : ℂ)) := by
  let θ := blaschkeProductMultiplier u as
  have hθ := isInnerMultiplier_blaschkeProductMultiplier u as
  let kt := modelReproducingKernel θ t; let kζ := boundaryModelKernel u as ζ
  let γ : Circle := clarkTarget u as has t α
  have ht_lt : ‖t.1‖ < 1 := mem_ball_zero_iff.mp t.2
  have hden_tζ : 1 - starRingEnd ℂ t.1 * (ζ : ℂ) ≠ 0 := norm_pos_iff.mp
    (by linarith [norm_one_sub_conj_mul_ge (a := t.1) (z := (ζ : ℂ)) (by rw [Circle.norm_coe])])
  have hinner_Ckt_kζ : ⟪modelConjugation θ hθ kt, kζ⟫_ℂ =
      (ζ : ℂ) * (starRingEnd ℂ (γ : ℂ) - starRingEnd ℂ (blaschkeProductEval u as t.1)) /
        (1 - starRingEnd ℂ t.1 * (ζ : ℂ)) := by
    rw [← inner_conj_symm, inner_boundaryModelKernel, modelSpaceEval_modelConjugation, hζ]
    have h1 : modelSpaceEval u as kt (ζ : ℂ) = starRingEnd ℂ (modelSpaceEval u as kζ t.1) := by
      rw [← inner_boundaryModelKernel, ← inner_conj_symm, inner_modelReproducingKernel,
        ← modelSpaceEval_eq_diskFunction u as kζ ht_lt]
    rw [h1, modelSpaceEval_boundaryModelKernel_of_ne u as ζ (Metric.ball_subset_closedBall t.2)
      (fun heq ↦ by have hn := congrArg norm heq; rw [Circle.norm_coe] at hn; linarith), hζ]
    dsimp only [γ]; simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_conj]
    have hden_ζt : 1 - (ζ : ℂ) * starRingEnd ℂ t.1 ≠ 0 := by rw [mul_comm]; exact hden_tζ
    field_simp [hden_tζ, hden_ζt]
    calc starRingEnd ℂ (γ : ℂ) * (1 - (γ : ℂ) * starRingEnd ℂ (blaschkeProductEval u as t.1))
        = starRingEnd ℂ (γ : ℂ) -
            (starRingEnd ℂ (γ : ℂ) * (γ : ℂ)) * starRingEnd ℂ (blaschkeProductEval u as t.1) := by
          ring
      _ = _ := by rw [circle_conj_mul γ, one_mul]
  have hkt_norm : (‖kt‖ ^ 2 : ℂ) =
      (1 - blaschkeProductEval u as t.1 * starRingEnd ℂ (blaschkeProductEval u as t.1)) /
        (1 - (‖t.1‖ : ℂ) ^ 2) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ))
      (norm_modelReproducingKernel_sq_of_isInnerMultiplier hθ t)
    rw [← blaschkeProductEval_eq_diskFunction_toeplitz u as ht_lt] at h
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.mul_conj'] using h
  have hθt_lt : ‖blaschkeProductEval u as t.1‖ < 1 :=
    norm_blaschkeProductEval_lt_one u as has t.2
  have hnum_ne : ((α : ℂ) + blaschkeProductEval u as t.1) ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_neg, Circle.norm_coe] at hn; linarith
  have hγ_conj_id : (((α : ℂ) + blaschkeProductEval u as t.1) *
      (starRingEnd ℂ (γ : ℂ) - starRingEnd ℂ (blaschkeProductEval u as t.1))) =
      1 - blaschkeProductEval u as t.1 * starRingEnd ℂ (blaschkeProductEval u as t.1) := by
    have hαc : starRingEnd ℂ (α : ℂ) ≠ 0 := fun h0 ↦ by
      have hn := congrArg norm h0
      rw [Complex.norm_conj, Circle.norm_coe, norm_zero] at hn; norm_num at hn
    have hγc : starRingEnd ℂ (γ : ℂ) =
        (1 + (α : ℂ) * starRingEnd ℂ (blaschkeProductEval u as t.1)) /
          ((α : ℂ) + blaschkeProductEval u as t.1) := by
      dsimp only [γ]; rw [coe_clarkTarget]
      simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_conj]
      rw [show starRingEnd ℂ (α : ℂ) + starRingEnd ℂ (blaschkeProductEval u as t.1) =
            starRingEnd ℂ (α : ℂ) * (1 + (α : ℂ) * starRingEnd ℂ (blaschkeProductEval u as t.1))
          by rw [mul_add, mul_one, ← mul_assoc, circle_conj_mul, one_mul],
        show 1 + blaschkeProductEval u as t.1 * starRingEnd ℂ (α : ℂ) =
            starRingEnd ℂ (α : ℂ) * ((α : ℂ) + blaschkeProductEval u as t.1)
          by rw [mul_add, circle_conj_mul]; ring,
        mul_div_mul_left _ _ hαc]
    rw [hγc]; field_simp [hnum_ne]; ring
  have h1θ_ne : 1 - blaschkeProductEval u as t.1 *
      starRingEnd ℂ (blaschkeProductEval u as t.1) ≠ 0 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact_mod_cast (by nlinarith [norm_nonneg (blaschkeProductEval u as t.1)] :
      1 - ‖blaschkeProductEval u as t.1‖ ^ 2 ≠ 0)
  have h1t_ne : (1 - (‖t.1‖ : ℂ) ^ 2) ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact_mod_cast (by nlinarith [norm_nonneg t.1] : 1 - ‖t.1‖ ^ 2 ≠ 0)
  rw [hkt_norm, hinner_Ckt_kζ]
  field_simp [h1θ_ne, h1t_ne, hden_tζ]
  rw [hγ_conj_id]

/-- Boundary reproducing kernels in the $\gamma_{t, \alpha}$-fiber of $\theta$ are eigenvectors
of $U_{t, \alpha}$ with eigenvalue $b_t(\zeta)$. -/
theorem generalizedClarkOp_apply_boundaryModelKernel
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) (ζ : Circle)
    (hζ : blaschkeProductEval u as (ζ : ℂ) = (clarkTarget u as has t α : ℂ)) :
    generalizedClarkOp u as t α (boundaryModelKernel u as ζ) =
      Complex.blaschkeFactor t.1 (ζ : ℂ) • boundaryModelKernel u as ζ := by
  have hfrost := frostmanShift_sub_eigen_kernel u as has t α ζ hζ
  rw [generalizedClarkOp_def, add_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul,
    clark_rankOne_coeff_eq u as has t α ζ hζ,
    show frostmanShift u as t (boundaryModelKernel u as ζ) =
      Complex.blaschkeFactor t.1 (ζ : ℂ) • boundaryModelKernel u as ζ +
        (-((ζ : ℂ) * (1 - (‖t.1‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ t.1 * (ζ : ℂ)))) •
          modelReproducingKernel (blaschkeProductMultiplier u as) t by
      rw [← hfrost]; abel,
    add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

/-- The generalized Clark operator $U_{t, \alpha}$ acts diagonally on every modified Clark
orthonormal basis with unimodular eigenvalues $b_t(\eta_i)$. -/
theorem generalizedClarkOp_apply_modifiedClarkBasis
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle)
    (η : Fin as.length → Circle) (hη_inj : Function.Injective η)
    (hη_eq : ∀ i, blaschkeProductEval u as (η i : ℂ) = (clarkTarget u as has t α : ℂ))
    (i : Fin as.length) :
    generalizedClarkOp u as t α (modifiedClarkBasis u as has t α η hη_inj hη_eq i) =
      Complex.blaschkeFactor t.1 (η i : ℂ) •
        modifiedClarkBasis u as has t α η hη_inj hη_eq i := by
  rw [modifiedClarkBasis_apply, map_smul,
    generalizedClarkOp_apply_boundaryModelKernel u as has t α (η i) (hη_eq i), smul_comm]

private lemma unitary_of_diag {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : OrthonormalBasis ι ℂ H) (U : H →L[ℂ] H)
    (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) (hUb : ∀ i, U (b i) = d i • b i) :
    U.adjoint.comp U = ContinuousLinearMap.id ℂ H ∧
      U.comp U.adjoint = ContinuousLinearMap.id ℂ H := by
  classical
  have hUadj (i : ι) : U.adjoint (b i) = starRingEnd ℂ (d i) • b i := by
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [← b.sum_repr' y, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_right, hUb j,
      inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hext (T : H →L[ℂ] H) (hT : ∀ i, T (b i) = b i) : T = ContinuousLinearMap.id ℂ H :=
    ContinuousLinearMap.ext fun x ↦ by
      rw [← b.sum_repr' x, map_sum, ContinuousLinearMap.id_apply]; simp_rw [map_smul, hT]
  refine ⟨hext _ fun i ↦ ?_, hext _ fun i ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hUb, map_smul, hUadj, smul_smul,
      Complex.mul_conj', hd i, Complex.ofReal_one, one_pow, one_smul]
  · rw [ContinuousLinearMap.comp_apply, hUadj, map_smul, hUb, smul_smul,
      Complex.conj_mul', hd i, Complex.ofReal_one, one_pow, one_smul]

/-- Every generalized Clark operator $U_{t, \alpha}$ ($|as| \ge 1$) is unitary on $K_\theta$. -/
theorem generalizedClarkOp_isUnitary
    (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ [])
    (t : Metric.ball (0 : ℂ) 1) (α : Circle) :
    (generalizedClarkOp u as t α).adjoint.comp (generalizedClarkOp u as t α) =
      ContinuousLinearMap.id ℂ _ ∧
    (generalizedClarkOp u as t α).comp (generalizedClarkOp u as t α).adjoint =
      ContinuousLinearMap.id ℂ _ := by
  obtain ⟨η, hη_inj, hη_eq⟩ := exists_modifiedClarkBasis_points u as has t α
  exact unitary_of_diag (modifiedClarkBasis u as has t α η hη_inj hη_eq)
    (generalizedClarkOp u as t α) (fun i ↦ Complex.blaschkeFactor t.1 (η i : ℂ))
    (fun i ↦ Complex.norm_blaschkeFactor_eq_one (mem_ball_zero_iff.mp t.2)
      (by simp [Circle.norm_coe]))
    (fun i ↦ generalizedClarkOp_apply_modifiedClarkBasis u as has t α η hη_inj hη_eq i)

end GeneralizedClarkOp

/-! ### Section 5: Unitary Equivalence of Normal Matrices to Truncated Toeplitz Operators -/

section NormalMatrices

private lemma unitaryConj_diag_eq_sum_rankOne {ι H₁ H₂ : Type*} [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₁) (b : OrthonormalBasis ι ℂ H₁) (cb : OrthonormalBasis ι ℂ H₂)
    (d : ι → ℂ) (hb : ∀ i, T (b i) = d i • b i) :
    LinearIsometryEquiv.unitaryConj (b.repr.trans cb.repr.symm) T =
      ∑ i : ι, d i • InnerProductSpace.rankOne ℂ (cb i) (cb i) := by
  classical
  let U : H₁ ≃ₗᵢ[ℂ] H₂ := b.repr.trans cb.repr.symm
  have hUbi (i : ι) : U (b i) = cb i := by
    dsimp only [U]; rw [LinearIsometryEquiv.trans_apply, b.repr_self, cb.repr_symm_single]
  have hUcb (i : ι) : U.symm (cb i) = b i := U.symm_apply_eq.mpr (hUbi i).symm
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]; conv_lhs => rw [← cb.sum_repr' x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, InnerProductSpace.rankOne_apply, LinearIsometryEquiv.unitaryConj_apply,
    hUcb, show (U : H₁ → H₂) (T (b i)) = d i • cb i by rw [show T (b i) = d i • b i from hb i,
      map_smul, hUbi], smul_comm]

private lemma rankOne_smul_blaschke (u : Circle) (as : List (Metric.ball (0 : ℂ) 1))
    (c : ℂ) (x : hardyModelSpace (blaschkeProductMultiplier u as)) :
    InnerProductSpace.rankOne ℂ (c • x) (c • x) =
      (c * starRingEnd ℂ c) • InnerProductSpace.rankOne ℂ x x :=
  ContinuousLinearMap.ext fun v ↦ by
    simp only [InnerProductSpace.rankOne_apply, smul_apply, inner_smul_left, smul_smul]; ring_nf

private lemma rankOne_reindex_modifiedClark_mem (u : Circle)
    (as : List (Metric.ball (0 : ℂ) 1)) (has : as ≠ []) (t : Metric.ball (0 : ℂ) 1)
    (α : Circle) (η : Fin as.length → Circle) (hη_inj : Function.Injective η)
    (hη_eq : ∀ i, blaschkeProductEval u as (η i : ℂ) = (clarkTarget u as has t α : ℂ))
    {n : ℕ} (hlen : as.length = n) (i : Fin n) :
    InnerProductSpace.rankOne ℂ
        ((modifiedClarkBasis u as has t α η hη_inj hη_eq).reindex
          (Fin.castOrderIso hlen).toEquiv i)
        ((modifiedClarkBasis u as has t α η hη_inj hη_eq).reindex
          (Fin.castOrderIso hlen).toEquiv i) ∈
      truncatedToeplitzSubmodule (blaschkeProductMultiplier u as) := by
  let j : Fin as.length := (Fin.castOrderIso hlen).toEquiv.symm i
  have hcb : (modifiedClarkBasis u as has t α η hη_inj hη_eq).reindex
        (Fin.castOrderIso hlen).toEquiv i =
      modifiedClarkCoeff u as has t α (η j) • boundaryModelKernel u as (η j) := by
    rw [OrthonormalBasis.reindex_apply, modifiedClarkBasis_apply]
  have hrank :
      InnerProductSpace.rankOne ℂ
          ((modifiedClarkBasis u as has t α η hη_inj hη_eq).reindex
            (Fin.castOrderIso hlen).toEquiv i)
          ((modifiedClarkBasis u as has t α η hη_inj hη_eq).reindex
            (Fin.castOrderIso hlen).toEquiv i) =
        (modifiedClarkCoeff u as has t α (η j) *
            starRingEnd ℂ (modifiedClarkCoeff u as has t α (η j))) •
          InnerProductSpace.rankOne ℂ (boundaryModelKernel u as (η j))
            (boundaryModelKernel u as (η j)) :=
    (congrArg (fun x : hardyModelSpace (blaschkeProductMultiplier u as) ↦
      InnerProductSpace.rankOne ℂ x x) hcb).trans
      (rankOne_smul_blaschke u as _ (boundaryModelKernel u as (η j)))
  have hmem := Submodule.smul_mem (truncatedToeplitzSubmodule (blaschkeProductMultiplier u as))
    (modifiedClarkCoeff u as has t α (η j) *
      starRingEnd ℂ (modifiedClarkCoeff u as has t α (η j)))
    (rankOne_boundaryModelKernel_mem_truncatedToeplitzSubmodule u as (η j))
  exact hrank.symm ▸ hmem

/-- **Cima–Garcia–Ross–Wogen unitary representation theorem**: every $n \times n$ complex normal
matrix ($n > 0$) is unitarily equivalent to a truncated Toeplitz operator on a finite Blaschke
model space of dimension $n$. -/
theorem exists_unitary_equiv_truncatedToeplitzOp_of_isNormal {n : ℕ} (hn : 0 < n)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S * S.conjTranspose = S.conjTranspose * S) :
    ∃ (u : Circle) (as : List (Metric.ball (0 : ℂ) 1)) (_ : as.length = n)
      (A : hardyModelSpace (blaschkeProductMultiplier u as) →L[ℂ]
        hardyModelSpace (blaschkeProductMultiplier u as))
      (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ]
        hardyModelSpace (blaschkeProductMultiplier u as)),
      IsTruncatedToeplitzOp (blaschkeProductMultiplier u as) A ∧
        LinearIsometryEquiv.unitaryConj U (Matrix.toEuclideanLin S).toContinuousLinearMap = A := by
  let u : Circle := 1; let z0 : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let as : List (Metric.ball (0 : ℂ) 1) := List.replicate n z0
  have hlen : as.length = n := List.length_replicate
  have has : as ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  let α : Circle := 1
  obtain ⟨η, hη_inj, hη_eq⟩ := exists_modifiedClarkBasis_points u as has z0 α
  let cb : OrthonormalBasis (Fin n) ℂ (hardyModelSpace (blaschkeProductMultiplier u as)) :=
    (modifiedClarkBasis u as has z0 α η hη_inj hη_eq).reindex (Fin.castOrderIso hlen).toEquiv
  have hT_norm : IsStarNormal (Matrix.toEuclideanLin S) := ⟨by
    rw [commute_iff_eq, LinearMap.star_eq_adjoint,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, hS]⟩
  obtain ⟨b, d, hb⟩ :=
    LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
      (Matrix.toEuclideanLin S) (ι := Fin n) (by simp)
  refine ⟨u, as, hlen, ∑ i : Fin n, d i • InnerProductSpace.rankOne ℂ (cb i) (cb i),
    b.repr.trans cb.repr.symm, ?_,
    unitaryConj_diag_eq_sum_rankOne (Matrix.toEuclideanLin S).toContinuousLinearMap b cb d
      fun i ↦ hb i⟩
  rw [← mem_truncatedToeplitzSubmodule_iff]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (rankOne_reindex_modifiedClark_mem u as has z0 α η hη_inj hη_eq hlen i)

end NormalMatrices

end HardyModelSpace
