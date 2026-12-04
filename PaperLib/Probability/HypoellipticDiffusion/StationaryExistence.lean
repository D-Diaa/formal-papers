module

public import PaperLib.Probability.HypoellipticDiffusion.LinearLyapunov
public import PaperLib.Probability.HypoellipticDiffusion.RadialCutoff

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Stationary Measure Existence and All-Order Polynomial Moment Bootstrap

This module proves Pillar 1B for parabolic-hypoelliptic linear-bulk boundary-driven Langevin
diffusions on $\iota \to \mathbb{R}$:

1. **Polynomial moment bootstrap & admissible extension**: every finite measure $\nu$ annihilating
   $L_0^{(0)} \varphi$ for all $\varphi \in C_c^\infty$ integrates every continuous
   polynomial-growth observable, and every such probability measure satisfies
   `IsGeneratorStationaryMeasure B ν`.
2. **Stationary measure existence**: via geometric Hahn–Banach separation on
   `C(OnePoint (ι → ℝ), ℝ)` (using the quadratic Lyapunov function and the positive maximum
   principle) and Riesz–Markov–Kakutani representation on `C_c(ι → ℝ, ℝ)`, there exists a
   generator-stationary probability measure `μ_ss` with all polynomial moments finite.

## Main declarations

- `BoundaryLangevinDiffusion.integrable_of_hasPolynomialGrowth_of_compactly_supported`:
  all-order polynomial moment integrability from compactly supported weak stationarity.
- `BoundaryLangevinDiffusion.isGeneratorStationaryMeasure_of_compactly_supported`:
  promotion of compactly supported weak stationarity to `IsGeneratorStationaryMeasure B ν`.
- `BoundaryLangevinDiffusion.exists_isGeneratorStationaryMeasure`:
  existence of a generator-stationary probability measure with all polynomial moments.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal CompactlySupported Matrix

namespace ProbabilityTheory

section MomentBootstrap

private def rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i : ι, (x i) ^ 2

private lemma rSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ rSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sq_le_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    (x i) ^ 2 ≤ rSq x :=
  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma abs_le_sqrt_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ Real.sqrt (rSq x) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_rSq x i)

private lemma norm_sq_le_rSq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖x‖ ^ 2 ≤ rSq x := by
  have h1 : ‖x‖ ≤ Real.sqrt (rSq x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using abs_le_sqrt_rSq x i
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (rSq x)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) h1 2
    _ = rSq x := Real.sq_sqrt (rSq_nonneg x)

private lemma contDiff_rSq {ι : Type*} [Fintype ι] : ContDiff ℝ ∞ (rSq (ι := ι)) := by
  unfold rSq
  refine ContDiff.sum fun i _ ↦ ?_
  let pi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact pi.contDiff.pow 2

private lemma coordPartial_rSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : ι → ℝ) : coordPartial i rSq x = 2 * x i := by
  rw [coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦ rSq (Function.update x i t)) =
      fun t ↦ t ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
    ext t
    simp only [rSq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2)
      (2 * x i) (x i) := by
    simpa [pow_one] using
      (hasDerivAt_pow 2 (x i)).add_const (∑ j ∈ Finset.univ.erase i, (x j) ^ 2)
  exact hd.deriv

private lemma vecFieldAct_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) {ψ : ℝ → ℝ} {g : E → ℝ} {x : E}
    (hψ : DifferentiableAt ℝ ψ (g x)) (hg : DifferentiableAt ℝ g x) :
    vecFieldAct M (fun y ↦ ψ (g y)) x = deriv ψ (g x) * vecFieldAct M g x := by
  have hcomp : HasFDerivAt (fun y ↦ ψ (g y)) ((deriv ψ (g x)) • fderiv ℝ g x) x :=
    (hψ.hasDerivAt.hasFDerivAt.comp x hg.hasFDerivAt).congr_fderiv (by
      ext v; simp [mul_comm])
  rw [vecFieldAct_eq_fderiv M hcomp.differentiableAt, hcomp.fderiv,
    vecFieldAct_eq_fderiv M hg]
  simp [smul_eq_mul]

private lemma hasDerivAt_trunc {ε v : ℝ} (hpos : 0 < 1 + ε * v) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + ε * t)) (1 / (1 + ε * v) ^ 2) v := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + ε * t) ε v := by
    simpa using (hasDerivAt_const v (1 : ℝ)).fun_add ((hasDerivAt_id v).const_mul ε)
  exact ((hasDerivAt_id v).fun_div h1 hpos.ne').congr_deriv (by
    simp only [id_eq]; field_simp [hpos.ne']; ring)

private lemma hasDerivAt_deriv_trunc {ε v : ℝ} (hpos : 0 < 1 + ε * v) :
    HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / (1 + ε * t) ^ 2)
      (-(2 * ε) / (1 + ε * v) ^ 3) v := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + ε * t) ε v := by
    simpa using (hasDerivAt_const v (1 : ℝ)).fun_add ((hasDerivAt_id v).const_mul ε)
  have h2 : HasDerivAt (fun t : ℝ ↦ ((1 : ℝ) + ε * t) ^ 2) (2 * (1 + ε * v) * ε) v := by
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using h1.fun_pow 2
  have h := (hasDerivAt_const v (1 : ℝ)).fun_div h2 (pow_ne_zero 2 hpos.ne')
  convert h using 1
  field_simp [hpos.ne']
  ring

private lemma vecFieldAct_trunc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) {V : E → ℝ} {ε : ℝ} {x : E} (hV : ContDiff ℝ ∞ V) (hpos : 0 < 1 + ε * V x) :
    vecFieldAct M (fun y ↦ V y / (1 + ε * V y)) x =
      (1 / (1 + ε * V x) ^ 2) * vecFieldAct M V x := by
  have hd := hasDerivAt_trunc hpos
  rw [vecFieldAct_comp_real M hd.differentiableAt ((hV.differentiable (by simp)) x), hd.deriv]

private lemma vecFieldAct_self_trunc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → E) {V : E → ℝ} {ε : ℝ} {x : E} (hε : 0 < ε) (hV : ContDiff ℝ ∞ V)
    (hV_nn : ∀ y, 0 ≤ V y) (hM : ContDiff ℝ ∞ M) :
    vecFieldAct M (vecFieldAct M (fun y ↦ V y / (1 + ε * V y))) x ≤
      (1 / (1 + ε * V x) ^ 2) * vecFieldAct M (vecFieldAct M V) x := by
  have hpos : ∀ y, 0 < 1 + ε * V y := fun y ↦ by nlinarith [hV_nn y]
  have h1 : vecFieldAct M (fun y ↦ V y / (1 + ε * V y)) =
      fun y ↦ (1 / (1 + ε * V y) ^ 2) * vecFieldAct M V y :=
    funext fun y ↦ vecFieldAct_trunc_eq M hV (hpos y)
  rw [h1]
  have hden : ContDiff ℝ ∞ (fun y ↦ (1 : ℝ) / (1 + ε * V y) ^ 2) :=
    contDiff_const.div ((contDiff_const.add (contDiff_const.mul hV)).pow 2)
      fun y ↦ pow_ne_zero 2 (hpos y).ne'
  have hMV : ContDiff ℝ ∞ (vecFieldAct M V) := contDiff_vecFieldAct hM hV
  rw [vecFieldAct_mul M ((hden.differentiable (by simp)) x) ((hMV.differentiable (by simp)) x)]
  have hd2 := hasDerivAt_deriv_trunc (hpos x)
  have hleft : vecFieldAct M (fun y ↦ (1 : ℝ) / (1 + ε * V y) ^ 2) x =
      (-(2 * ε) / (1 + ε * V x) ^ 3) * vecFieldAct M V x := by
    rw [vecFieldAct_comp_real M hd2.differentiableAt ((hV.differentiable (by simp)) x), hd2.deriv]
  rw [hleft]
  have hnonpos : (-(2 * ε) / (1 + ε * V x) ^ 3) * vecFieldAct M V x * vecFieldAct M V x ≤ 0 := by
    have : (-(2 * ε) / (1 + ε * V x) ^ 3) * vecFieldAct M V x * vecFieldAct M V x =
        (-(2 * ε) / (1 + ε * V x) ^ 3) * (vecFieldAct M V x) ^ 2 := by ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (hpos x).le 3)) (sq_nonneg _)
  linarith

private lemma unscaledGeneratorAt_trunc_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) {V : (ι → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hV : ContDiff ℝ ∞ V) (hV_nn : ∀ y, 0 ≤ V y) (x : ι → ℝ) :
    B.unscaledGeneratorAt 0 (fun y ↦ V y / (1 + ε * V y)) x ≤
      (1 / (1 + ε * V x) ^ 2) * B.unscaledGeneratorAt 0 V x := by
  have hpos : ∀ y, 0 < 1 + ε * V y := fun y ↦ by nlinarith [hV_nn y]
  have h1 : ∀ M : (ι → ℝ) → (ι → ℝ),
      vecFieldAct M (fun y ↦ V y / (1 + ε * V y)) x =
        (1 / (1 + ε * V x) ^ 2) * vecFieldAct M V x := fun M ↦
    vecFieldAct_trunc_eq M hV (hpos x)
  have hcp1 : ∀ i : ι, coordPartial i (fun y ↦ V y / (1 + ε * V y)) x =
      (1 / (1 + ε * V x) ^ 2) * coordPartial i V x := fun i ↦ h1 (fun _ ↦ Pi.single i 1)
  have hcp2 : ∀ i : ι, coordPartial i (coordPartial i (fun y ↦ V y / (1 + ε * V y))) x ≤
      (1 / (1 + ε * V x) ^ 2) * coordPartial i (coordPartial i V) x := fun i ↦
    vecFieldAct_self_trunc_le (fun _ ↦ Pi.single i 1) hε hV hV_nn contDiff_const
  have hbulk : ∑ k : κ,
      vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ V y / (1 + ε * V y))) x ≤
      (1 / (1 + ε * V x) ^ 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) V) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ vecFieldAct_self_trunc_le (B.X k) hε hV hV_nn (B.contDiff_X k)
  have hb_mul : (B.γ / 2) * ∑ k : κ,
      vecFieldAct (B.X k) (vecFieldAct (B.X k) (fun y ↦ V y / (1 + ε * V y))) x ≤
      (1 / (1 + ε * V x) ^ 2) *
        ((B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) V) x) := by
    have := mul_le_mul_of_nonneg_left hbulk (div_nonneg B.γ_nonneg zero_le_two)
    linarith
  have hou : ∀ (i : ι) (T : ℝ≥0),
      coordOrnsteinUhlenbeck i T (fun y ↦ V y / (1 + ε * V y)) x ≤
        (1 / (1 + ε * V x) ^ 2) * coordOrnsteinUhlenbeck i T V x := fun i T ↦ by
    rw [coordOrnsteinUhlenbeck_apply, coordOrnsteinUhlenbeck_apply, hcp1 i]
    have := mul_le_mul_of_nonneg_left (hcp2 i) (NNReal.coe_nonneg T)
    linarith
  have hou_mul : (B.γTilde / 2) *
      (coordOrnsteinUhlenbeck B.iMinus B.TMinus (fun y ↦ V y / (1 + ε * V y)) x +
        coordOrnsteinUhlenbeck B.iPlus B.TPlus (fun y ↦ V y / (1 + ε * V y)) x) ≤
      (1 / (1 + ε * V x) ^ 2) * ((B.γTilde / 2) *
        (coordOrnsteinUhlenbeck B.iMinus B.TMinus V x +
          coordOrnsteinUhlenbeck B.iPlus B.TPlus V x)) := by
    have hsum := add_le_add (hou B.iMinus B.TMinus) (hou B.iPlus B.TPlus)
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg B.γTilde_pos.le zero_le_two)
    linarith
  rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply,
    BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, h1 (B.driftAt 0)]
  linarith

private lemma coordPartial_poly_lyapunov_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQT : Qᵀ = Q) (k : ℕ) (i : ι) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ι → ℝ,
      |coordPartial i (fun y ↦ (rSq y) ^ k * (y ⬝ᵥ Q.mulVec y)) x| ≤
        A * (1 + (rSq x) ^ (k + 1)) := by
  set CQ : ℝ := ∑ a : ι, ∑ b : ι, |Q a b|
  have hCQ_nn : 0 ≤ CQ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hq_le : ∀ x : ι → ℝ, |x ⬝ᵥ Q.mulVec x| ≤ CQ * rSq x := fun x ↦ by
    calc |x ⬝ᵥ Q.mulVec x|
        = |∑ a, ∑ b, x a * (Q a b * x b)| := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ a, |∑ b, x a * (Q a b * x b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, |x a * (Q a b * x b)| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, |Q a b| * rSq x := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_mul]
          have hsq : Real.sqrt (rSq x) * Real.sqrt (rSq x) = rSq x :=
            Real.mul_self_sqrt (rSq_nonneg x)
          have hprod : |x a| * |x b| ≤ rSq x := by
            calc |x a| * |x b| ≤ Real.sqrt (rSq x) * Real.sqrt (rSq x) :=
                  mul_le_mul (abs_le_sqrt_rSq x a) (abs_le_sqrt_rSq x b)
                    (abs_nonneg _) (Real.sqrt_nonneg _)
              _ = rSq x := hsq
          calc |x a| * (|Q a b| * |x b|) = |Q a b| * (|x a| * |x b|) := by ring
            _ ≤ |Q a b| * rSq x := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = CQ * rSq x := by simp only [← Finset.sum_mul, CQ]
  have hmv_le : ∀ x : ι → ℝ, |Q.mulVec x i| ≤ CQ * Real.sqrt (rSq x) := fun x ↦ by
    have hrow : ∑ b, |Q i b| ≤ CQ :=
      Finset.single_le_sum (f := fun a ↦ ∑ b, |Q a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc |Q.mulVec x i| = |∑ b, Q i b * x b| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ b, |Q i b * x b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, |Q i b| * Real.sqrt (rSq x) := Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_sqrt_rSq x b) (abs_nonneg _)
      _ = (∑ b, |Q i b|) * Real.sqrt (rSq x) := (Finset.sum_mul _ _ _).symm
      _ ≤ CQ * Real.sqrt (rSq x) := mul_le_mul_of_nonneg_right hrow (Real.sqrt_nonneg _)
  have hcont_q : ContDiff ℝ ∞ (fun y : ι → ℝ ↦ y ⬝ᵥ Q.mulVec y) := by
    have heq : (fun y : ι → ℝ ↦ y ⬝ᵥ Q.mulVec y) =
        fun y ↦ ∑ a, ∑ b, Q a b * (y a * y b) := by
      ext y
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
    refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
    let pa : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
    let pb : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj b
    exact contDiff_const.mul (pa.contDiff.mul pb.contDiff)
  have hcp_q : ∀ x : ι → ℝ, coordPartial i (fun y ↦ y ⬝ᵥ Q.mulVec y) x = 2 * Q.mulVec x i := by
    intro x
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ Function.update x i t ⬝ᵥ Q.mulVec (Function.update x i t)) =
        fun t ↦ Q i i * t ^ 2 + (2 * (∑ j ∈ Finset.univ.erase i, Q i j * x j)) * t +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * (Q a b * x b) := by
      ext t
      have hQji : ∀ j, Q j i = Q i j := fun j ↦ by
        have := congrFun (congrFun hQT i) j; simpa [Matrix.transpose_apply] using this
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      have hrest : ∑ a ∈ Finset.univ.erase i,
          ∑ b, Function.update x i t a * (Q a b * Function.update x i t b) =
          (∑ a ∈ Finset.univ.erase i, t * (Q i a * x a)) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * (Q a b * x b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hai : a ≠ i := (Finset.mem_erase.mp ha).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
          Function.update_of_ne hai, hQji a]
        have hinner : ∑ b ∈ Finset.univ.erase i,
            x a * (Q a b * Function.update x i t b) =
            ∑ b ∈ Finset.univ.erase i, x a * (Q a b * x b) :=
          Finset.sum_congr rfl fun b hb ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
        rw [hinner]; ring
      have hmid : ∑ b ∈ Finset.univ.erase i, t * (Q i b * Function.update x i t b) =
          ∑ b ∈ Finset.univ.erase i, t * (Q i b * x b) :=
        Finset.sum_congr rfl fun b hb ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
      rw [hrest, hmid]
      simp only [← Finset.mul_sum]; ring
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ Q i i * t ^ 2 +
        (2 * ∑ j ∈ Finset.univ.erase i, Q i j * x j) * t +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * (Q a b * x b))
        (Q i i * (2 * x i) + 2 * ∑ j ∈ Finset.univ.erase i, Q i j * x j) (x i) := by
      have h1 := ((hasDerivAt_pow 2 (x i)).const_mul (Q i i))
      have h2 := (hasDerivAt_id (x i)).const_mul (2 * ∑ j ∈ Finset.univ.erase i, Q i j * x j)
      simpa using (h1.fun_add h2).add_const
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * (Q a b * x b))
    rw [hd.deriv]
    have hmv : Q.mulVec x i = Q i i * x i + ∑ j ∈ Finset.univ.erase i, Q i j * x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hmv]; ring
  have hcp_rk : ∀ x : ι → ℝ,
      |coordPartial i (fun y ↦ (rSq y) ^ k) x| ≤
        2 * (k : ℝ) * Real.sqrt (rSq x) * (rSq x) ^ (k - 1) := by
    intro x
    cases k with
    | zero =>
      have h0 : coordPartial i (fun _ : ι → ℝ ↦ (1 : ℝ)) x = 0 := by
        rw [coordPartial_eq_deriv_update]; simp
      simp [h0]
    | succ m =>
      have hpow : coordPartial i (fun y ↦ (rSq y) ^ (m + 1)) x =
          ((m + 1 : ℕ) : ℝ) * (rSq x) ^ m * (2 * x i) := by
        change vecFieldAct (fun _ ↦ Pi.single i 1)
          (fun y ↦ (fun t : ℝ ↦ t ^ (m + 1)) (rSq y)) x = _
        rw [vecFieldAct_comp_real _ (hasDerivAt_pow (m + 1) (rSq x)).differentiableAt
          ((contDiff_rSq.differentiable (by simp)) x), (hasDerivAt_pow (m + 1) (rSq x)).deriv]
        change _ * coordPartial i rSq x = _
        rw [coordPartial_rSq, Nat.add_sub_cancel]
      rw [hpow]
      have hr_nn := rSq_nonneg x
      have heq : ((m + 1 : ℕ) : ℝ) * (rSq x) ^ m * (2 * x i) =
          2 * ((m + 1 : ℕ) : ℝ) * x i * (rSq x) ^ m := by ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ)),
        abs_of_nonneg (pow_nonneg hr_nn m), Nat.add_sub_cancel]
      have hxi := abs_le_sqrt_rSq x i
      gcongr
  refine ⟨(2 * (k : ℝ) + 2) * CQ, by positivity, fun x ↦ ?_⟩
  have hr_nn := rSq_nonneg x
  have hprod : coordPartial i (fun y ↦ (rSq y) ^ k * (y ⬝ᵥ Q.mulVec y)) x =
      coordPartial i (fun y ↦ (rSq y) ^ k) x * (x ⬝ᵥ Q.mulVec x) +
        (rSq x) ^ k * (2 * Q.mulVec x i) := by
    change vecFieldAct (fun _ ↦ Pi.single i 1) _ x = _
    rw [vecFieldAct_mul _ (((contDiff_rSq.pow k).differentiable (by simp)) x)
      ((hcont_q.differentiable (by simp)) x)]
    change _ + (rSq x) ^ k * coordPartial i (fun y ↦ y ⬝ᵥ Q.mulVec y) x = _
    rw [hcp_q x]; rfl
  rw [hprod]
  have hsqrt_le : (rSq x) ^ k * Real.sqrt (rSq x) ≤ 1 + (rSq x) ^ (k + 1) := by
    by_cases h1 : rSq x ≤ 1
    · have hp : (rSq x) ^ k ≤ 1 := pow_le_one₀ hr_nn h1
      have hs : Real.sqrt (rSq x) ≤ 1 := Real.sqrt_le_one.mpr h1
      have hmul : (rSq x) ^ k * Real.sqrt (rSq x) ≤ 1 * 1 :=
        mul_le_mul hp hs (Real.sqrt_nonneg _) zero_le_one
      nlinarith [pow_nonneg hr_nn (k + 1)]
    · push Not at h1
      have hs : Real.sqrt (rSq x) ≤ rSq x := by
        have hsq : (Real.sqrt (rSq x)) ^ 2 ≤ (rSq x) ^ 2 := by
          rw [Real.sq_sqrt hr_nn]; nlinarith
        nlinarith [Real.sqrt_nonneg (rSq x)]
      calc (rSq x) ^ k * Real.sqrt (rSq x)
          ≤ (rSq x) ^ k * rSq x := mul_le_mul_of_nonneg_left hs (pow_nonneg hr_nn k)
        _ = (rSq x) ^ (k + 1) := by ring
        _ ≤ 1 + (rSq x) ^ (k + 1) := by linarith
  have hterm1 : |coordPartial i (fun y ↦ (rSq y) ^ k) x * (x ⬝ᵥ Q.mulVec x)| ≤
      2 * (k : ℝ) * CQ * (1 + (rSq x) ^ (k + 1)) := by
    cases k with
    | zero =>
      have : coordPartial i (fun _ : ι → ℝ ↦ (1 : ℝ)) x = 0 := by
        rw [coordPartial_eq_deriv_update]; simp
      simp [this]
    | succ m =>
      rw [abs_mul]
      have h1 := hcp_rk x
      rw [Nat.add_sub_cancel] at h1
      calc |coordPartial i (fun y ↦ (rSq y) ^ (m + 1)) x| * |x ⬝ᵥ Q.mulVec x|
          ≤ (2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (rSq x) * (rSq x) ^ m) * (CQ * rSq x) :=
            mul_le_mul h1 (hq_le x) (abs_nonneg _) (by positivity)
        _ = 2 * ((m + 1 : ℕ) : ℝ) * CQ * ((rSq x) ^ (m + 1) * Real.sqrt (rSq x)) := by ring
        _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * CQ * (1 + (rSq x) ^ (m + 1 + 1)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hterm2 : |(rSq x) ^ k * (2 * Q.mulVec x i)| ≤ 2 * CQ * (1 + (rSq x) ^ (k + 1)) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr_nn k), abs_mul, abs_of_nonneg zero_le_two]
    calc (rSq x) ^ k * (2 * |Q.mulVec x i|)
        ≤ (rSq x) ^ k * (2 * (CQ * Real.sqrt (rSq x))) := by gcongr; exact hmv_le x
      _ = 2 * CQ * ((rSq x) ^ k * Real.sqrt (rSq x)) := by ring
      _ ≤ 2 * CQ * (1 + (rSq x) ^ (k + 1)) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  calc |coordPartial i (fun y ↦ (rSq y) ^ k) x * (x ⬝ᵥ Q.mulVec x) +
          (rSq x) ^ k * (2 * Q.mulVec x i)|
      ≤ |coordPartial i (fun y ↦ (rSq y) ^ k) x * (x ⬝ᵥ Q.mulVec x)| +
          |(rSq x) ^ k * (2 * Q.mulVec x i)| := abs_add_le _ _
    _ ≤ 2 * (k : ℝ) * CQ * (1 + (rSq x) ^ (k + 1)) + 2 * CQ * (1 + (rSq x) ^ (k + 1)) :=
        add_le_add hterm1 hterm2
    _ = (2 * (k : ℝ) + 2) * CQ * (1 + (rSq x) ^ (k + 1)) := by ring

private lemma abs_cutoff_commutator_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) {χ : (ι → ℝ) → ℝ} {Cχ : ℝ}
    {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hCχ : 0 ≤ Cχ)
    (hm : |coordPartial B.iMinus χ x| ≤ Cχ ∧ |x B.iMinus * coordPartial B.iMinus χ x| ≤ Cχ ∧
      |coordPartial B.iMinus (coordPartial B.iMinus χ) x| ≤ Cχ)
    (hp : |coordPartial B.iPlus χ x| ≤ Cχ ∧ |x B.iPlus * coordPartial B.iPlus χ x| ≤ Cχ ∧
      |coordPartial B.iPlus (coordPartial B.iPlus χ) x| ≤ Cχ) :
    |B.τExt 0 * coordPartial B.iPlus χ x * F x +
      (B.γTilde / 2) *
        ((B.TMinus : ℝ) * (2 * coordPartial B.iMinus χ x * coordPartial B.iMinus F x +
            coordPartial B.iMinus (coordPartial B.iMinus χ) x * F x) -
          x B.iMinus * coordPartial B.iMinus χ x * F x +
        ((B.TPlus : ℝ) * (2 * coordPartial B.iPlus χ x * coordPartial B.iPlus F x +
            coordPartial B.iPlus (coordPartial B.iPlus χ) x * F x) -
          x B.iPlus * coordPartial B.iPlus χ x * F x))| ≤
      (|B.τExt 0| * Cχ + (B.γTilde / 2) * (((B.TMinus : ℝ) + (B.TPlus : ℝ) + 2) * Cχ)) * |F x| +
      ((B.γTilde / 2) * (2 * ((B.TMinus : ℝ) + (B.TPlus : ℝ)) * Cχ)) *
        (|coordPartial B.iMinus F x| + |coordPartial B.iPlus F x|) := by
  have hB : |B.τExt 0 * coordPartial B.iPlus χ x * F x| ≤ |B.τExt 0| * Cχ * |F x| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _)) (abs_nonneg _)
  have hou : ∀ (i : ι) (T : ℝ≥0),
      |coordPartial i χ x| ≤ Cχ → |x i * coordPartial i χ x| ≤ Cχ →
      |coordPartial i (coordPartial i χ) x| ≤ Cχ →
      |(T : ℝ) * (2 * coordPartial i χ x * coordPartial i F x +
          coordPartial i (coordPartial i χ) x * F x) - x i * coordPartial i χ x * F x| ≤
        (T : ℝ) * (2 * Cχ * |coordPartial i F x| + Cχ * |F x|) + Cχ * |F x| :=
    fun i T h1 h2 h3 ↦ by
      have ha : |2 * coordPartial i χ x * coordPartial i F x| ≤ 2 * Cχ * |coordPartial i F x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 zero_le_two) (abs_nonneg _)
      have hb : |coordPartial i (coordPartial i χ) x * F x| ≤ Cχ * |F x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      have hc : |x i * coordPartial i χ x * F x| ≤ Cχ * |F x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      calc _ ≤ |(T : ℝ) * (2 * coordPartial i χ x * coordPartial i F x +
                  coordPartial i (coordPartial i χ) x * F x)| +
                |x i * coordPartial i χ x * F x| := abs_sub _ _
        _ ≤ _ := by
            rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg T)]
            exact add_le_add (mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add ha hb)) (NNReal.coe_nonneg T)) hc
  have hCm := hou B.iMinus B.TMinus hm.1 hm.2.1 hm.2.2
  have hCp := hou B.iPlus B.TPlus hp.1 hp.2.1 hp.2.2
  have hC : |(B.γTilde / 2) *
      (((B.TMinus : ℝ) * (2 * coordPartial B.iMinus χ x * coordPartial B.iMinus F x +
            coordPartial B.iMinus (coordPartial B.iMinus χ) x * F x) -
          x B.iMinus * coordPartial B.iMinus χ x * F x) +
        ((B.TPlus : ℝ) * (2 * coordPartial B.iPlus χ x * coordPartial B.iPlus F x +
            coordPartial B.iPlus (coordPartial B.iPlus χ) x * F x) -
          x B.iPlus * coordPartial B.iPlus χ x * F x))| ≤
      (B.γTilde / 2) * (((B.TMinus : ℝ) + (B.TPlus : ℝ) + 2) * Cχ * |F x| +
        2 * ((B.TMinus : ℝ) + (B.TPlus : ℝ)) * Cχ *
          (|coordPartial B.iMinus F x| + |coordPartial B.iPlus F x|)) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg B.γTilde_pos.le zero_le_two)]
    have hsum := (abs_add_le _ _).trans (add_le_add hCm hCp)
    have h1 : 0 ≤ (B.TMinus : ℝ) * (2 * Cχ * |coordPartial B.iPlus F x|) := by positivity
    have h2 : 0 ≤ (B.TPlus : ℝ) * (2 * Cχ * |coordPartial B.iMinus F x|) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg B.γTilde_pos.le zero_le_two)
  have htri := (abs_add_le _ _).trans (add_le_add hB hC)
  linarith

private lemma integrable_rSq_pow_of_compactly_supported {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hν : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, B.unscaledGeneratorAt 0 φ x ∂ν = 0) (m : ℕ) :
    Integrable (fun x : ι → ℝ ↦ (rSq x) ^ m) ν := by
  cases m with
  | zero => simp
  | succ k =>
    obtain ⟨Q, μ, hQT, hμ_pos, hcont_q, hray, hlyap⟩ := B.exists_poly_lyapunov hA₀ hX
    obtain ⟨D, hD_nn, hD⟩ := hlyap k
    obtain ⟨χ, Cχ, hCχ_nn, hχ_sm, hχ_bd, hχ_supp, hχ_one, _, hχ_der, hχ_zero_der, _, hχ_prod⟩ :=
      B.exists_radial_cutoff_family
    obtain ⟨Am, hAm_nn, hAm⟩ := coordPartial_poly_lyapunov_bound Q hQT k B.iMinus
    obtain ⟨Ap, hAp_nn, hAp⟩ := coordPartial_poly_lyapunov_bound Q hQT k B.iPlus
    let V : (ι → ℝ) → ℝ := fun y ↦ (rSq y) ^ k * (y ⬝ᵥ Q.mulVec y)
    have hV_cont : ContDiff ℝ ∞ V := (contDiff_rSq.pow k).mul hcont_q
    have hV_ge : ∀ x, μ * (rSq x) ^ (k + 1) ≤ V x := fun x ↦ by
      have h : (rSq x) ^ k * (μ * rSq x) ≤ (rSq x) ^ k * (x ⬝ᵥ Q.mulVec x) :=
        mul_le_mul_of_nonneg_left (hray x) (pow_nonneg (rSq_nonneg x) k)
      calc μ * (rSq x) ^ (k + 1) = (rSq x) ^ k * (μ * rSq x) := by ring
        _ ≤ V x := h
    have hV_nn : ∀ x, 0 ≤ V x := fun x ↦
      (mul_nonneg hμ_pos.le (pow_nonneg (rSq_nonneg x) (k + 1))).trans (hV_ge x)
    have hstep : ∀ ε : ℝ, 0 < ε →
        ∫ x, (rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2 ∂ν ≤ 2 * D * ν.real Set.univ := by
      intro ε hε
      let u : (ι → ℝ) → ℝ := fun y ↦ V y / (1 + ε * V y)
      have hpos : ∀ x, 0 < 1 + ε * V x := fun x ↦ by nlinarith [hV_nn x]
      have hden_ge1 : ∀ x, 1 ≤ 1 + ε * V x := fun x ↦ by nlinarith [hV_nn x]
      have hu_cont : ContDiff ℝ ∞ u :=
        hV_cont.div (contDiff_const.add (contDiff_const.mul hV_cont)) fun x ↦ (hpos x).ne'
      have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ div_nonneg (hV_nn x) (hpos x).le
      have hu_le : ∀ x, u x ≤ 1 / ε := fun x ↦ by
        rw [div_le_div_iff₀ (hpos x) hε]; nlinarith [hV_nn x]
      have hfrac_le : ∀ x, (rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2 ≤ 1 / (ε * μ) := fun x ↦ by
        have h1 : ε * μ * (rSq x) ^ (k + 1) ≤ 1 + ε * V x := by
          have := mul_le_mul_of_nonneg_left (hV_ge x) hε.le; linarith
        have h2 : ε * μ * (rSq x) ^ (k + 1) ≤ (1 + ε * V x) ^ 2 := by
          have := hden_ge1 x; nlinarith [hpos x]
        rw [div_le_div_iff₀ (pow_pos (hpos x) 2) (mul_pos hε hμ_pos)]; linarith
      have hdu_bd : ∀ (i : ι) (A : ℝ), 0 ≤ A →
          (∀ x, |coordPartial i V x| ≤ A * (1 + (rSq x) ^ (k + 1))) →
          ∀ x, |coordPartial i u x| ≤ A * (1 + 1 / (ε * μ)) := fun i A hA hAi x ↦ by
        have hcp : coordPartial i u x = (1 / (1 + ε * V x) ^ 2) * coordPartial i V x :=
          vecFieldAct_trunc_eq (fun _ ↦ Pi.single i 1) hV_cont (hpos x)
        rw [hcp, abs_mul, abs_of_pos (div_pos zero_lt_one (pow_pos (hpos x) 2))]
        have h1sq : 1 / (1 + ε * V x) ^ 2 ≤ 1 :=
          (div_le_one (pow_pos (hpos x) 2)).mpr (by nlinarith [hden_ge1 x])
        calc 1 / (1 + ε * V x) ^ 2 * |coordPartial i V x|
            ≤ 1 / (1 + ε * V x) ^ 2 * (A * (1 + (rSq x) ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left (hAi x) (by positivity)
          _ = A * (1 / (1 + ε * V x) ^ 2 + (rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2) := by ring
          _ ≤ A * (1 + 1 / (ε * μ)) := mul_le_mul_of_nonneg_left (add_le_add h1sq (hfrac_le x)) hA
      let E_err : ℝ → (ι → ℝ) → ℝ := fun R x ↦
        B.unscaledGeneratorAt 0 (fun y ↦ χ R y * u y) x -
          χ R x * B.unscaledGeneratorAt 0 u x
      have hE_cont : ∀ R, Continuous (E_err R) := fun R ↦
        (B.contDiff_unscaledGeneratorAt 0 ((hχ_sm R).mul hu_cont)).continuous.sub
          ((hχ_sm R).continuous.mul (B.contDiff_unscaledGeneratorAt 0 hu_cont).continuous)
      set K₀ : ℝ := |B.τExt 0| * Cχ + (B.γTilde / 2) * (((B.TMinus : ℝ) + (B.TPlus : ℝ) + 2) * Cχ)
      set K₁ : ℝ := (B.γTilde / 2) * (2 * ((B.TMinus : ℝ) + (B.TPlus : ℝ)) * Cχ)
      set M_err : ℝ := K₀ * (1 / ε) + K₁ * ((Am + Ap) * (1 + 1 / (ε * μ)))
      have hE_le : ∀ {R : ℝ}, 1 ≤ R → ∀ x, |E_err R x| ≤ M_err := fun {R} hR x ↦ by
        have hRpos : 0 < R := zero_lt_one.trans_le hR
        have hRinv : Cχ / R ≤ Cχ := div_le_self hCχ_nn hR
        have hR2inv : Cχ / R ^ 2 ≤ Cχ := div_le_self hCχ_nn (by nlinarith)
        obtain ⟨hm1, hm2, hm3⟩ := hχ_der hRpos B.iMinus x
        obtain ⟨hp1, hp2, hp3⟩ := hχ_der hRpos B.iPlus x
        have hE_eq : E_err R x =
            B.τExt 0 * coordPartial B.iPlus (χ R) x * u x +
            (B.γTilde / 2) *
              ((B.TMinus : ℝ) * (2 * coordPartial B.iMinus (χ R) x * coordPartial B.iMinus u x +
                  coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x * u x) -
                x B.iMinus * coordPartial B.iMinus (χ R) x * u x +
              ((B.TPlus : ℝ) * (2 * coordPartial B.iPlus (χ R) x * coordPartial B.iPlus u x +
                  coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x * u x) -
                x B.iPlus * coordPartial B.iPlus (χ R) x * u x)) := by
          dsimp only [E_err]; rw [hχ_prod R hu_cont x]; ring
        rw [hE_eq]
        have hbd := abs_cutoff_commutator_le B hCχ_nn
          ⟨hm1.trans hRinv, hm2, hm3.trans hR2inv⟩ ⟨hp1.trans hRinv, hp2, hp3.trans hR2inv⟩
          (F := u)
        have hu_abs : |u x| ≤ 1 / ε := by rw [abs_of_nonneg (hu_nn x)]; exact hu_le x
        have hdu_sum : |coordPartial B.iMinus u x| + |coordPartial B.iPlus u x| ≤
            (Am + Ap) * (1 + 1 / (ε * μ)) := by
          have h1 := hdu_bd B.iMinus Am hAm_nn hAm x
          have h2 := hdu_bd B.iPlus Ap hAp_nn hAp x
          linarith
        have hK₀_nn : 0 ≤ K₀ := by
          have := B.γTilde_pos; have := NNReal.coe_nonneg B.TMinus
          have := NNReal.coe_nonneg B.TPlus; dsimp only [K₀]; positivity
        have hK₁_nn : 0 ≤ K₁ := by
          have := B.γTilde_pos; have := NNReal.coe_nonneg B.TMinus
          have := NNReal.coe_nonneg B.TPlus; dsimp only [K₁]; positivity
        exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_left hu_abs hK₀_nn)
          (mul_le_mul_of_nonneg_left hdu_sum hK₁_nn))
      have hR_ineq : ∀ n : ℕ,
          ∫ x, χ ((n + 1 : ℕ) : ℝ) x *
            ((1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2)) ∂ν ≤
          D * ν.real Set.univ + ∫ x, E_err ((n + 1 : ℕ) : ℝ) x ∂ν := by
        intro n
        set R : ℝ := ((n + 1 : ℕ) : ℝ)
        have hR1 : 1 ≤ R := by dsimp only [R]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have hR : 0 < R := zero_lt_one.trans_le hR1
        have hφ_cont : ContDiff ℝ ∞ (fun y ↦ χ R y * u y) := (hχ_sm R).mul hu_cont
        have hφ_supp : HasCompactSupport (fun y ↦ χ R y * u y) := (hχ_supp hR).mul_right
        have hL0 : ∫ x, B.unscaledGeneratorAt 0 (fun y ↦ χ R y * u y) x ∂ν = 0 :=
          hν _ hφ_cont hφ_supp
        have hpt : ∀ x, χ R x * ((1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2)) ≤
            D + E_err R x - B.unscaledGeneratorAt 0 (fun y ↦ χ R y * u y) x := fun x ↦ by
          have hLu : B.unscaledGeneratorAt 0 u x ≤
              -(1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2) + D := by
            have h1 := unscaledGeneratorAt_trunc_le B hε hV_cont hV_nn x
            have h2 : B.unscaledGeneratorAt 0 V x ≤ -(1 / 2 : ℝ) * (rSq x) ^ (k + 1) + D := hD x
            have h3 := mul_le_mul_of_nonneg_left h2
              (div_nonneg zero_le_one (sq_nonneg (1 + ε * V x)))
            have h1sq : 1 / (1 + ε * V x) ^ 2 ≤ 1 :=
              (div_le_one (pow_pos (hpos x) 2)).mpr (by nlinarith [hden_ge1 x])
            have hD1 : 1 / (1 + ε * V x) ^ 2 * D ≤ D := by nlinarith
            have heq : 1 / (1 + ε * V x) ^ 2 * (-(1 / 2 : ℝ) * (rSq x) ^ (k + 1) + D) =
                -(1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2) +
                  1 / (1 + ε * V x) ^ 2 * D := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left hLu (hχ_bd R x).1
          have hχD : χ R x * D ≤ D := by nlinarith [(hχ_bd R x).2]
          dsimp only [E_err]; linarith
        have hint_lhs : Integrable (fun x ↦ χ R x *
            ((1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2))) ν :=
          ((hχ_sm R).continuous.mul (continuous_const.mul
            ((contDiff_rSq.pow (k + 1)).continuous.div
              (((contDiff_const.add (contDiff_const.mul hV_cont)).pow 2).continuous)
              fun x ↦ pow_ne_zero 2 (hpos x).ne'))).integrable_of_hasCompactSupport
            ((hχ_supp hR).mul_right)
        have hint_E : Integrable (E_err R) ν :=
          Integrable.mono' (integrable_const M_err) (hE_cont R).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hE_le hR1 x)
        have hint_L : Integrable (B.unscaledGeneratorAt 0 (fun y ↦ χ R y * u y)) ν :=
          ((B.contDiff_unscaledGeneratorAt 0 hφ_cont).continuous).integrable_of_hasCompactSupport
            (B.hasCompactSupport_unscaledGeneratorAt hφ_supp)
        have hDE : Integrable (fun x ↦ D + E_err R x) ν := (integrable_const D).add hint_E
        have hDEL : Integrable
            (fun x ↦ (D + E_err R x) - B.unscaledGeneratorAt 0 (fun y ↦ χ R y * u y) x) ν :=
          hDE.sub hint_L
        have hle := integral_mono hint_lhs hDEL hpt
        rw [integral_sub hDE hint_L,
          integral_add (integrable_const D) hint_E, hL0, sub_zero,
          integral_const, smul_eq_mul, mul_comm] at hle
        exact hle
      have hlhs_tend : Tendsto (fun n : ℕ ↦
          ∫ x, χ ((n + 1 : ℕ) : ℝ) x *
            ((1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2)) ∂ν) atTop
          (𝓝 (∫ x, (1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2) ∂ν)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ) * (1 / (ε * μ)))
          (fun n ↦ ((hχ_sm _).continuous.mul (continuous_const.mul
            ((contDiff_rSq.pow (k + 1)).continuous.div
              (((contDiff_const.add (contDiff_const.mul hV_cont)).pow 2).continuous)
              fun x ↦ pow_ne_zero 2 (hpos x).ne'))).aestronglyMeasurable)
          (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ_bd _ x).1
            (mul_nonneg (by positivity) (div_nonneg (pow_nonneg (rSq_nonneg x) (k + 1))
              (sq_nonneg _))))]
          calc χ ((n + 1 : ℕ) : ℝ) x *
                ((1 / 2 : ℝ) * ((rSq x) ^ (k + 1) / (1 + ε * V x) ^ 2))
              ≤ 1 * ((1 / 2 : ℝ) * (1 / (ε * μ))) :=
                mul_le_mul (hχ_bd _ x).2
                  (mul_le_mul_of_nonneg_left (hfrac_le x) (by positivity))
                  (mul_nonneg (by positivity)
                    (div_nonneg (pow_nonneg (rSq_nonneg x) (k + 1)) (sq_nonneg _))) zero_le_one
            _ = (1 / 2 : ℝ) * (1 / (ε * μ)) := one_mul _
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (Nat.ceil (Real.sqrt (rSq x)))] with n hn
          have hR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
          have hle : rSq x ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
            have h1 : Real.sqrt (rSq x) ≤ ((n + 1 : ℕ) : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ_of_le hn.le)
            calc rSq x = (Real.sqrt (rSq x)) ^ 2 := (Real.sq_sqrt (rSq_nonneg x)).symm
              _ ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rw [hχ_one hR x hle, one_mul]
      have hE_tend : Tendsto (fun n : ℕ ↦ ∫ x, E_err ((n + 1 : ℕ) : ℝ) x ∂ν) atTop (𝓝 0) := by
        have h0 : ∫ _ : ι → ℝ, (0 : ℝ) ∂ν = 0 := integral_zero _ _
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_err)
          (fun n ↦ (hE_cont _).aestronglyMeasurable) (integrable_const M_err)
          (fun n ↦ ae_of_all _ fun x ↦ by
            simpa [Real.norm_eq_abs] using
              hE_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) x)
          (ae_of_all _ fun x ↦ ?_)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (Nat.ceil (Real.sqrt (rSq x)))] with n hn
        have hR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlt : rSq x < (((n + 1 : ℕ) : ℝ)) ^ 2 := by
          have h1 : Real.sqrt (rSq x) < ((n + 1 : ℕ) : ℝ) := by
            have hc : Real.sqrt (rSq x) ≤ (Nat.ceil (Real.sqrt (rSq x)) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (Real.sqrt (rSq x)) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.lt_succ_of_lt hn
            linarith
          calc rSq x = (Real.sqrt (rSq x)) ^ 2 := (Real.sq_sqrt (rSq_nonneg x)).symm
            _ < (((n + 1 : ℕ) : ℝ)) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        obtain ⟨h0m, h02m⟩ := hχ_zero_der hR B.iMinus x hlt
        obtain ⟨h0p, h02p⟩ := hχ_zero_der hR B.iPlus x hlt
        dsimp only [E_err]
        rw [hχ_prod _ hu_cont x, h0m, h0p, h02m, h02p]; ring
      have hlim := le_of_tendsto_of_tendsto hlhs_tend
        (by simpa only [add_zero] using tendsto_const_nhds.add hE_tend)
        (Eventually.of_forall hR_ineq)
      rw [integral_const_mul] at hlim
      linarith
    -- Monotone convergence as ε = 1/(n+1) ↓ 0
    let g : ℕ → (ι → ℝ) → ℝ≥0∞ := fun n x ↦
      ENNReal.ofReal ((rSq x) ^ (k + 1) / (1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x) ^ 2)
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      (((contDiff_rSq.pow (k + 1)).continuous.div
        (((contDiff_const.add (contDiff_const.mul hV_cont)).pow 2).continuous)
        fun x ↦ pow_ne_zero 2 (by have := hV_nn x; positivity :
          0 < 1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x).ne').measurable).ennreal_ofReal
    have hg_mono : Monotone g := fun m n hmn x ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hm1 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      have hle : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (((m + 1 : ℕ) : ℝ)⁻¹) :=
        inv_anti₀ hm1 (by exact_mod_cast Nat.succ_le_succ hmn)
      have hden1 : 0 < 1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x := by have := hV_nn x; positivity
      have hden_le : 1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x ≤ 1 + (((m + 1 : ℕ) : ℝ)⁻¹) * V x := by
        nlinarith [hV_nn x]
      exact div_le_div_of_nonneg_left (pow_nonneg (rSq_nonneg x) (k + 1)) (pow_pos hden1 2)
        (pow_le_pow_left₀ hden1.le hden_le 2)
    have hsup_eq : (fun x ↦ ⨆ n, g n x) = fun x ↦ ENNReal.ofReal ((rSq x) ^ (k + 1)) := by
      ext x
      have htend : Tendsto (fun n : ℕ ↦
          (rSq x) ^ (k + 1) / (1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x) ^ 2) atTop
          (𝓝 ((rSq x) ^ (k + 1))) := by
        have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hden : Tendsto (fun n : ℕ ↦ (1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x) ^ 2) atTop (𝓝 1) := by
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.mul_const (V x))).pow 2
          simpa using h1
        have hdiv : Tendsto (fun n : ℕ ↦
            (rSq x) ^ (k + 1) / (1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x) ^ 2) atTop
            (𝓝 ((rSq x) ^ (k + 1) / 1)) :=
          tendsto_const_nhds.div hden one_ne_zero
        rwa [div_one] at hdiv
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn x)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend)
    have hlint_le : ∫⁻ x, ENNReal.ofReal ((rSq x) ^ (k + 1)) ∂ν ≤
        ENNReal.ofReal (2 * D * ν.real Set.univ) := by
      rw [← hsup_eq, lintegral_iSup hg_meas hg_mono]
      refine iSup_le fun n ↦ ?_
      have hε : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := by positivity
      have hfn_nn : ∀ x, 0 ≤ (rSq x) ^ (k + 1) / (1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x) ^ 2 :=
        fun x ↦ div_nonneg (pow_nonneg (rSq_nonneg x) (k + 1)) (sq_nonneg _)
      have hfn_int : Integrable (fun x ↦
          (rSq x) ^ (k + 1) / (1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x) ^ 2) ν := by
        refine Integrable.mono' (integrable_const (1 / ((((n + 1 : ℕ) : ℝ)⁻¹) * μ)))
          ((contDiff_rSq.pow (k + 1)).continuous.div
            (((contDiff_const.add (contDiff_const.mul hV_cont)).pow 2).continuous)
            fun x ↦ pow_ne_zero 2 (by have := hV_nn x; positivity :
              0 < 1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x).ne').aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hfn_nn x)]
        have h1 : (((n + 1 : ℕ) : ℝ)⁻¹) * μ * (rSq x) ^ (k + 1) ≤
            1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x := by
          have := mul_le_mul_of_nonneg_left (hV_ge x) hε.le; linarith
        have hden : 1 ≤ 1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x := by nlinarith [hV_nn x]
        have h2 : (((n + 1 : ℕ) : ℝ)⁻¹) * μ * (rSq x) ^ (k + 1) ≤
            (1 + (((n + 1 : ℕ) : ℝ)⁻¹) * V x) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (mul_pos hε hμ_pos)]; linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hfn_int (ae_of_all _ hfn_nn)]
      exact ENNReal.ofReal_le_ofReal (hstep _ hε)
    refine ⟨(contDiff_rSq.pow (k + 1)).continuous.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun x : ι → ℝ ↦ ‖(rSq x) ^ (k + 1)‖ₑ) =
        fun x ↦ ENNReal.ofReal ((rSq x) ^ (k + 1)) := by
      ext x; rw [Real.eNorm_eq_ofReal (pow_nonneg (rSq_nonneg x) (k + 1))]
    rw [hnorm]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top

/-- Every finite measure on $\iota \to \mathbb{R}$ annihilating $L_0^{(0)} \varphi$ for all
$\varphi \in C_c^\infty$ integrates every continuous polynomial-growth observable. -/
theorem BoundaryLangevinDiffusion.integrable_of_hasPolynomialGrowth_of_compactly_supported
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hν : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, B.unscaledGeneratorAt 0 φ x ∂ν = 0)
    {F : (ι → ℝ) → ℝ} (hFc : Continuous F) (hFp : HasPolynomialGrowth F) :
    Integrable F ν := by
  obtain ⟨C, k, hC_nn, hC⟩ := hFp
  have hint_dom : Integrable (fun x : ι → ℝ ↦ C * (2 + (rSq x) ^ k)) ν :=
    ((integrable_const (2 : ℝ)).add
      (integrable_rSq_pow_of_compactly_supported B hA₀ hX hν k)).const_mul C
  refine Integrable.mono' hint_dom hFc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnorm_k : ‖x‖ ^ k ≤ 1 + (rSq x) ^ k := by
    by_cases h1 : ‖x‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg x) h1).trans (by linarith [pow_nonneg (rSq_nonneg x) k])
    · push Not at h1
      have h2 : ‖x‖ ≤ rSq x := by have := norm_sq_le_rSq x; nlinarith
      exact (pow_le_pow_left₀ (norm_nonneg x) h2 k).trans (by linarith)
  calc ‖F x‖ ≤ C * (1 + ‖x‖ ^ k) := hC x
    _ ≤ C * (1 + (1 + (rSq x) ^ k)) := mul_le_mul_of_nonneg_left (by linarith) hC_nn
    _ = C * (2 + (rSq x) ^ k) := by ring

/-- Any probability measure annihilating `B.unscaledGeneratorAt 0 φ` on all compactly supported
smooth test functions `φ` is a generator-stationary probability measure
`IsGeneratorStationaryMeasure B ν`. -/
theorem BoundaryLangevinDiffusion.isGeneratorStationaryMeasure_of_compactly_supported
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, B.unscaledGeneratorAt 0 φ x ∂ν = 0) :
    IsGeneratorStationaryMeasure B ν := by
  rw [isGeneratorStationaryMeasure_iff]
  refine ⟨inferInstance, fun {F} hF ↦ ?_⟩
  have hgen_int : Integrable (B.generatorAt 0 F) ν :=
    B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX hν
      (B.continuous_generatorAt 0 hF.contDiff) (B.hasPolynomialGrowth_generatorAt 0 hF)
  refine ⟨hgen_int, ?_⟩
  simp only [BoundaryLangevinDiffusion.generatorAt_apply, integral_const_mul]
  suffices h0 : ∫ x, B.unscaledGeneratorAt 0 F x ∂ν = 0 by rw [h0, mul_zero]
  obtain ⟨χ, Cχ, hCχ_nn, hχ_sm, hχ_bd, hχ_supp, hχ_one, _, hχ_der, hχ_zero_der, _, hχ_prod⟩ :=
    B.exists_radial_cutoff_family
  have hF_int : Integrable (fun x ↦ |F x|) ν :=
    (B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX hν
      hF.contDiff.continuous hF.hasPolynomialGrowth).abs
  have hcp_poly : ∀ i : ι, HasPolynomialGrowth (coordPartial i F) := fun i ↦ by
    refine HasPolynomialGrowth.of_le hF.2.2.1 fun x ↦ ?_
    rw [coordPartial_apply, ((hF.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
    calc |fderiv ℝ F x (Pi.single i 1)| ≤ ‖fderiv ℝ F x‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ :=
          (fderiv ℝ F x).le_opNorm _
      _ ≤ ‖fderiv ℝ F x‖ * 1 := mul_le_mul_of_nonneg_left (by simp [Pi.norm_single]) (norm_nonneg _)
      _ = ‖fderiv ℝ F x‖ := mul_one _
  have hdm_int : Integrable (fun x ↦ |coordPartial B.iMinus F x|) ν :=
    (B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX hν
      (contDiff_coordPartial B.iMinus hF.contDiff).continuous (hcp_poly B.iMinus)).abs
  have hdp_int : Integrable (fun x ↦ |coordPartial B.iPlus F x|) ν :=
    (B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX hν
      (contDiff_coordPartial B.iPlus hF.contDiff).continuous (hcp_poly B.iPlus)).abs
  have hLF_int : Integrable (fun x ↦ |B.unscaledGeneratorAt 0 F x|) ν :=
    (B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX hν
      (B.contDiff_unscaledGeneratorAt 0 hF.contDiff).continuous
      (B.hasPolynomialGrowth_unscaledGeneratorAt 0 hF)).abs
  set K₀ : ℝ := |B.τExt 0| * Cχ + (B.γTilde / 2) * (((B.TMinus : ℝ) + (B.TPlus : ℝ) + 2) * Cχ)
  set K₁ : ℝ := (B.γTilde / 2) * (2 * ((B.TMinus : ℝ) + (B.TPlus : ℝ)) * Cχ)
  let bound : (ι → ℝ) → ℝ := fun x ↦
    |B.unscaledGeneratorAt 0 F x| + K₀ * |F x| +
      K₁ * (|coordPartial B.iMinus F x| + |coordPartial B.iPlus F x|)
  have hbound_int : Integrable bound ν :=
    (hLF_int.add (hF_int.const_mul K₀)).add ((hdm_int.add hdp_int).const_mul K₁)
  have htend : Tendsto (fun n : ℕ ↦
      ∫ x, B.unscaledGeneratorAt 0 (fun y ↦ χ ((n + 1 : ℕ) : ℝ) y * F y) x ∂ν)
      atTop (𝓝 (∫ x, B.unscaledGeneratorAt 0 F x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (B.contDiff_unscaledGeneratorAt 0
        ((hχ_sm _).mul hF.contDiff)).continuous.aestronglyMeasurable)
      hbound_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · set R : ℝ := ((n + 1 : ℕ) : ℝ)
      have hR1 : 1 ≤ R := by dsimp only [R]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hR : 0 < R := zero_lt_one.trans_le hR1
      have hRinv : Cχ / R ≤ Cχ := div_le_self hCχ_nn hR1
      have hR2inv : Cχ / R ^ 2 ≤ Cχ := div_le_self hCχ_nn (by nlinarith)
      obtain ⟨hm1, hm2, hm3⟩ := hχ_der hR B.iMinus x
      obtain ⟨hp1, hp2, hp3⟩ := hχ_der hR B.iPlus x
      rw [Real.norm_eq_abs, hχ_prod R hF.contDiff x]
      have hA : |χ R x * B.unscaledGeneratorAt 0 F x| ≤ |B.unscaledGeneratorAt 0 F x| := by
        rw [abs_mul, abs_of_nonneg (hχ_bd R x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bd R x).2
      have hcomm := abs_cutoff_commutator_le B hCχ_nn
        ⟨hm1.trans hRinv, hm2, hm3.trans hR2inv⟩ ⟨hp1.trans hRinv, hp2, hp3.trans hR2inv⟩
        (F := F)
      have hreassoc : χ R x * B.unscaledGeneratorAt 0 F x +
          B.τExt 0 * coordPartial B.iPlus (χ R) x * F x +
          (B.γTilde / 2) *
            ((B.TMinus : ℝ) * (2 * coordPartial B.iMinus (χ R) x * coordPartial B.iMinus F x +
                coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x * F x) -
              x B.iMinus * coordPartial B.iMinus (χ R) x * F x +
            ((B.TPlus : ℝ) * (2 * coordPartial B.iPlus (χ R) x * coordPartial B.iPlus F x +
                coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x * F x) -
              x B.iPlus * coordPartial B.iPlus (χ R) x * F x)) =
          χ R x * B.unscaledGeneratorAt 0 F x +
          (B.τExt 0 * coordPartial B.iPlus (χ R) x * F x +
          (B.γTilde / 2) *
            ((B.TMinus : ℝ) * (2 * coordPartial B.iMinus (χ R) x * coordPartial B.iMinus F x +
                coordPartial B.iMinus (coordPartial B.iMinus (χ R)) x * F x) -
              x B.iMinus * coordPartial B.iMinus (χ R) x * F x +
            ((B.TPlus : ℝ) * (2 * coordPartial B.iPlus (χ R) x * coordPartial B.iPlus F x +
                coordPartial B.iPlus (coordPartial B.iPlus (χ R)) x * F x) -
              x B.iPlus * coordPartial B.iPlus (χ R) x * F x))) := by ring
      rw [hreassoc]
      have htri := (abs_add_le _ _).trans (add_le_add hA hcomm)
      dsimp only [bound, K₀, K₁]
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil (Real.sqrt (rSq x)))] with n hn
      have hR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlt : rSq x < (((n + 1 : ℕ) : ℝ)) ^ 2 := by
        have h1 : Real.sqrt (rSq x) < ((n + 1 : ℕ) : ℝ) := by
          have hc : Real.sqrt (rSq x) ≤ (Nat.ceil (Real.sqrt (rSq x)) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (Real.sqrt (rSq x)) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.lt_succ_of_lt hn
          linarith
        calc rSq x = (Real.sqrt (rSq x)) ^ 2 := (Real.sq_sqrt (rSq_nonneg x)).symm
          _ < (((n + 1 : ℕ) : ℝ)) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      obtain ⟨h0m, h02m⟩ := hχ_zero_der hR B.iMinus x hlt
      obtain ⟨h0p, h02p⟩ := hχ_zero_der hR B.iPlus x hlt
      rw [hχ_prod _ hF.contDiff x, hχ_one hR x hlt.le, h0m, h0p, h02m, h02p]; ring
  have hzero : ∀ n : ℕ,
      ∫ x, B.unscaledGeneratorAt 0 (fun y ↦ χ ((n + 1 : ℕ) : ℝ) y * F y) x ∂ν = 0 :=
    fun n ↦ hν _ ((hχ_sm _).mul hF.contDiff) ((hχ_supp (by positivity)).mul_right)
  exact tendsto_nhds_unique htend (by simpa only [hzero] using tendsto_const_nhds)

end MomentBootstrap

section StationaryMeasureExistence

private noncomputable def extendZeroOnePoint {ι : Type*} (f : C_c(ι → ℝ, ℝ)) :
    C(OnePoint (ι → ℝ), ℝ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    have hmem : (tsupport (f : (ι → ℝ) → ℝ))ᶜ ∈ coclosedCompact (ι → ℝ) :=
      f.hasCompactSupport.compl_mem_coclosedCompact_of_isClosed (isClosed_tsupport _)
    have hev : (fun x ↦ f x) =ᶠ[coclosedCompact (ι → ℝ)] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset hmem fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    exact tendsto_const_nhds.congr' hev.symm

private lemma extendZeroOnePoint_some {ι : Type*} (f : C_c(ι → ℝ, ℝ)) (x : ι → ℝ) :
    extendZeroOnePoint f (OnePoint.some x) = f x := rfl

private lemma extendZeroOnePoint_infty {ι : Type*} (f : C_c(ι → ℝ, ℝ)) :
    extendZeroOnePoint f OnePoint.infty = 0 := rfl

private lemma extendZeroOnePoint_add {ι : Type*} (f g : C_c(ι → ℝ, ℝ)) :
    extendZeroOnePoint (f + g) = extendZeroOnePoint f + extendZeroOnePoint g := by
  ext z; induction z using OnePoint.rec with
  | infty => simp [extendZeroOnePoint_infty]
  | coe x => simp [extendZeroOnePoint_some]

private lemma extendZeroOnePoint_smul {ι : Type*} (c : ℝ) (f : C_c(ι → ℝ, ℝ)) :
    extendZeroOnePoint (c • f) = c • extendZeroOnePoint f := by
  ext z; induction z using OnePoint.rec with
  | infty => simp [extendZeroOnePoint_infty]
  | coe x => simp [extendZeroOnePoint_some]

private lemma extendZeroOnePoint_nonneg {ι : Type*} {f : C_c(ι → ℝ, ℝ)}
    (hf : ∀ x, 0 ≤ f x) : ∀ z, 0 ≤ extendZeroOnePoint f z := fun z ↦ by
  induction z using OnePoint.rec with
  | infty => simp [extendZeroOnePoint_infty]
  | coe x => exact hf x

private lemma hasCompactSupport_div_of_hasCompactSupport {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ f x / g x) := by
  have heq : (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ := funext fun x ↦ div_eq_mul_inv _ _
  rw [heq]; exact hf.mul_right

private lemma exists_global_max_of_tendsto_neg_atTop {ι : Type*} [Fintype ι]
    {u : (ι → ℝ) → ℝ} (hu : Continuous u)
    (hlim : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x : ι → ℝ, R < ‖x‖ → u x < M) :
    ∃ x₀ : ι → ℝ, ∀ x : ι → ℝ, u x ≤ u x₀ := by
  obtain ⟨R, hR, hbd⟩ := hlim (u 0)
  have hcomp : IsCompact (Metric.closedBall (0 : ι → ℝ) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : ι → ℝ) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne hu.continuousOn
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : ι → ℝ) R
  · exact hmax hx
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact (hbd x hx).le.trans (hmax (Metric.mem_closedBall_self hR.le))

/-- Existence of a generator-stationary probability measure for every parabolic-hypoelliptic
linear-bulk `BoundaryLangevinDiffusion`, via Hahn–Banach separation on `C(OnePoint (ι → ℝ), ℝ)`,
Riesz–Markov–Kakutani representation on `C_c(ι → ℝ, ℝ)`, and the polynomial Lyapunov moment
bootstrap. -/
theorem BoundaryLangevinDiffusion.exists_isGeneratorStationaryMeasure {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ μ_ss : Measure (ι → ℝ), IsGeneratorStationaryMeasure B μ_ss ∧
      ∀ {F : (ι → ℝ) → ℝ}, Continuous F → HasPolynomialGrowth F → Integrable F μ_ss := by
  obtain ⟨Q, μ_ray, _, hμ_pos, hcont_q, hray, hlyap⟩ := B.exists_poly_lyapunov hA₀ hX
  obtain ⟨D₀, hD₀_nn, hD₀⟩ := hlyap 0
  obtain ⟨χ, _, _, hχ_sm, hχ_bd, hχ_supp, hχ_one, _, _, _, _, _⟩ := B.exists_radial_cutoff_family
  let V₀ : (ι → ℝ) → ℝ := fun y ↦ y ⬝ᵥ Q.mulVec y
  have hV₀_eq : (fun y : ι → ℝ ↦ (∑ i : ι, (y i) ^ 2) ^ 0 * (y ⬝ᵥ Q.mulVec y)) = V₀ := by
    ext y; simp [V₀]
  have hLV₀ : ∀ x, B.unscaledGeneratorAt 0 V₀ x ≤ -(1 / 2 : ℝ) * rSq x + D₀ := fun x ↦ by
    simpa [hV₀_eq, rSq] using hD₀ x
  let W : (ι → ℝ) → ℝ := fun x ↦ 1 + D₀ - B.unscaledGeneratorAt 0 V₀ x
  have hW_ge : ∀ x, 1 + (1 / 2 : ℝ) * rSq x ≤ W x := fun x ↦ by
    dsimp only [W]; linarith [hLV₀ x]
  have hW_pos : ∀ x, 0 < W x := fun x ↦ by
    have := hW_ge x; linarith [rSq_nonneg x]
  have hW_cont : Continuous W :=
    continuous_const.sub (B.contDiff_unscaledGeneratorAt 0 hcont_q).continuous
  let w : (ι → ℝ) → ℝ := fun x ↦ (1 + D₀) / W x
  have hw_cont : Continuous w := continuous_const.div hW_cont fun x ↦ (hW_pos x).ne'
  have hw_pos : ∀ x, 0 < w x := fun x ↦ div_pos (by linarith) (hW_pos x)
  have hw_tendsto : Tendsto w (coclosedCompact (ι → ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set R : ℝ := Real.sqrt (2 * ((1 + D₀) / ε)) + 1
    have hmem : (Metric.closedBall (0 : ι → ℝ) R)ᶜ ∈ coclosedCompact (ι → ℝ) :=
      (isCompact_closedBall (0 : ι → ℝ) R).compl_mem_coclosedCompact_of_isClosed
        Metric.isClosed_closedBall
    refine Filter.mem_of_superset hmem fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    change dist (w x) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (hw_pos x)]
    have hr_gt : 2 * ((1 + D₀) / ε) < rSq x := by
      have h1 : Real.sqrt (2 * ((1 + D₀) / ε)) < ‖x‖ := by linarith
      have h2 : (Real.sqrt (2 * ((1 + D₀) / ε))) ^ 2 < ‖x‖ ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at h2
      exact h2.trans_le (norm_sq_le_rSq x)
    have hW_gt : (1 + D₀) / ε < W x := by linarith [hW_ge x]
    dsimp only [w]
    exact (div_lt_iff₀ (hW_pos x)).mpr ((div_lt_iff₀ hε).mp hW_gt |>.trans_eq (mul_comm _ _))
  let K := OnePoint (ι → ℝ)
  let wTilde : C(K, ℝ) := OnePoint.continuousMapMk ⟨w, hw_cont⟩ 0 hw_tendsto
  let h0Tilde : C(K, ℝ) := wTilde - 1
  have hh0_some : ∀ x : ι → ℝ,
      h0Tilde (OnePoint.some x) = B.unscaledGeneratorAt 0 V₀ x / W x := fun x ↦ by
    change w x - 1 = B.unscaledGeneratorAt 0 V₀ x / W x
    dsimp only [w, W]
    have hne : (1 + D₀ - B.unscaledGeneratorAt 0 V₀ x) ≠ 0 := (hW_pos x).ne'
    field_simp [hne]; ring
  have hh0_infty : h0Tilde OnePoint.infty = -1 := by
    change (0 : ℝ) - 1 = -1; ring
  let gMap : ∀ (φ : (ι → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → C(K, ℝ) :=
    fun φ hφ hsupp ↦ extendZeroOnePoint ⟨⟨fun x ↦ B.unscaledGeneratorAt 0 φ x / W x,
      (B.contDiff_unscaledGeneratorAt 0 hφ).continuous.div hW_cont fun x ↦ (hW_pos x).ne'⟩,
      hasCompactSupport_div_of_hasCompactSupport (B.hasCompactSupport_unscaledGeneratorAt hsupp)⟩
  have hgMap_infty : ∀ (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ),
      gMap φ hφ hsupp OnePoint.infty = 0 := fun _ _ _ ↦ rfl
  have hgMap_coe : ∀ (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
      (x : ι → ℝ), gMap φ hφ hsupp (x : K) = B.unscaledGeneratorAt 0 φ x / W x :=
    fun _ _ _ _ ↦ rfl
  let M : Set C(K, ℝ) := {f : C(K, ℝ) | ∃ (c : ℝ) (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ), f = c • h0Tilde + gMap φ hφ hsupp}
  have hM_zero : (0 : C(K, ℝ)) ∈ M := by
    refine ⟨0, fun _ ↦ 0, contDiff_const, HasCompactSupport.zero, ?_⟩
    ext z; induction z using OnePoint.rec with
    | infty =>
      simp only [ContinuousMap.zero_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, zero_mul, zero_add, hgMap_infty]
    | coe x =>
      have hL0 : B.unscaledGeneratorAt 0 (fun _ ↦ (0 : ℝ)) x = 0 := by
        have := B.unscaledGeneratorAt_const_mul 0 (F := fun _ ↦ (0 : ℝ)) x
        simpa using this
      simp only [ContinuousMap.zero_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, zero_mul, zero_add, hgMap_coe, hL0, zero_div]
  have hM_add : ∀ {f₁ f₂}, f₁ ∈ M → f₂ ∈ M → f₁ + f₂ ∈ M := by
    rintro f₁ f₂ ⟨c₁, φ₁, hφ₁, hs₁, rfl⟩ ⟨c₂, φ₂, hφ₂, hs₂, rfl⟩
    refine ⟨c₁ + c₂, fun y ↦ φ₁ y + φ₂ y, hφ₁.add hφ₂, hs₁.add hs₂, ?_⟩
    ext z; induction z using OnePoint.rec with
    | infty =>
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hgMap_infty]; ring
    | coe x =>
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hgMap_coe,
        B.unscaledGeneratorAt_add hφ₁ hφ₂ x]
      ring
  have hM_smul : ∀ (a : ℝ) {f}, f ∈ M → a • f ∈ M := by
    rintro a f ⟨c, φ, hφ, hs, rfl⟩
    refine ⟨a * c, fun y ↦ a * φ y, contDiff_const.mul hφ, hs.mul_left, ?_⟩
    ext z; induction z using OnePoint.rec with
    | infty =>
      simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, hgMap_infty]; ring
    | coe x =>
      simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, hgMap_coe,
        B.unscaledGeneratorAt_const_mul a x]
      ring
  have hM_conv : Convex ℝ M := fun f₁ hf₁ f₂ hf₂ a b _ _ _ ↦
    hM_add (hM_smul a hf₁) (hM_smul b hf₂)
  let s : Set C(K, ℝ) := {f : C(K, ℝ) | ∀ z : K, 0 < f z}
  have hs_conv : Convex ℝ s := fun f₁ hf₁ f₂ hf₂ a b ha hb hab z ↦ by
    change 0 < a * f₁ z + b * f₂ z
    by_cases ha0 : a = 0
    · rw [ha0] at hab; rw [ha0, zero_mul, zero_add]; nlinarith [hf₂ z]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hf₁ z, hf₂ z]
  have hs_open : IsOpen s := by
    rw [Metric.isOpen_iff]
    intro f hf
    obtain ⟨z₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
      ⟨(OnePoint.infty : K), Set.mem_univ _⟩ f.continuous.continuousOn
    refine ⟨f z₀, hf z₀, fun g hg z ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    have hle : |g z - f z| ≤ ‖g - f‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g - f) z
    have hfz : f z₀ ≤ f z := hmin (Set.mem_univ z)
    linarith [abs_sub_le_iff.mp hle]
  have hdisj : Disjoint s M := by
    rw [Set.disjoint_left]
    rintro f hf ⟨c, φ, hφ, hs, rfl⟩
    have hfinfty : 0 < (c • h0Tilde + gMap φ hφ hs) OnePoint.infty := hf OnePoint.infty
    have hginfty : gMap φ hφ hs OnePoint.infty = 0 := hgMap_infty φ hφ hs
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hh0_infty,
      hginfty, add_zero] at hfinfty
    have hc_neg : c < 0 := by linarith
    let u : (ι → ℝ) → ℝ := fun x ↦ c * V₀ x + φ x
    have hu_cont : ContDiff ℝ ∞ u := (contDiff_const.mul hcont_q).add hφ
    obtain ⟨Bφ, hBφ⟩ := hφ.continuous.bounded_above_of_compact_support hs
    obtain ⟨x₀, hmax⟩ := exists_global_max_of_tendsto_neg_atTop hu_cont.continuous fun M_lim ↦ by
      set R : ℝ := Real.sqrt (max 0 ((Bφ - M_lim) / ((-c) * μ_ray))) + 1
      refine ⟨R, by positivity, fun x hx ↦ ?_⟩
      have hpos_cm : 0 < (-c) * μ_ray := mul_pos (by linarith) hμ_pos
      have hr : (Bφ - M_lim) / ((-c) * μ_ray) < rSq x := by
        have h1 : Real.sqrt (max 0 ((Bφ - M_lim) / ((-c) * μ_ray))) < ‖x‖ := by linarith
        have h2 : (Real.sqrt (max 0 ((Bφ - M_lim) / ((-c) * μ_ray)))) ^ 2 < ‖x‖ ^ 2 :=
          pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        rw [Real.sq_sqrt (le_max_left _ _)] at h2
        exact (le_max_right _ _).trans_lt (h2.trans_le (norm_sq_le_rSq x))
      have hV : μ_ray * rSq x ≤ V₀ x := hray x
      have hφx : φ x ≤ Bφ := (le_abs_self _).trans (hBφ x)
      have hcm := (div_lt_iff₀ hpos_cm).mp hr
      have hcV : c * V₀ x ≤ c * (μ_ray * rSq x) := mul_le_mul_of_nonpos_left hV hc_neg.le
      dsimp only [u]; linarith
    have hpmp : B.unscaledGeneratorAt 0 u x₀ ≤ 0 :=
      B.unscaledGeneratorAt_nonpos_of_isMax (hu_cont.of_le (by simp)) hmax
    have hLu : B.unscaledGeneratorAt 0 u x₀ =
        c * B.unscaledGeneratorAt 0 V₀ x₀ + B.unscaledGeneratorAt 0 φ x₀ := by
      dsimp only [u]
      rw [B.unscaledGeneratorAt_add (contDiff_const.mul hcont_q) hφ x₀,
        B.unscaledGeneratorAt_const_mul c x₀]
    have hpos_f : 0 < (c • h0Tilde + gMap φ hφ hs) (OnePoint.some x₀) := hf (OnePoint.some x₀)
    have hgsome : gMap φ hφ hs (OnePoint.some x₀) = B.unscaledGeneratorAt 0 φ x₀ / W x₀ := rfl
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hh0_some,
      hgsome] at hpos_f
    have hmul : 0 < W x₀ * (c * (B.unscaledGeneratorAt 0 V₀ x₀ / W x₀) +
        B.unscaledGeneratorAt 0 φ x₀ / W x₀) := mul_pos (hW_pos x₀) hpos_f
    have heq : W x₀ * (c * (B.unscaledGeneratorAt 0 V₀ x₀ / W x₀) +
        B.unscaledGeneratorAt 0 φ x₀ / W x₀) = B.unscaledGeneratorAt 0 u x₀ := by
      rw [hLu]; have hne := (hW_pos x₀).ne'; field_simp [hne]
    linarith
  obtain ⟨Λ, u_sep, hΛs, hΛM⟩ := geometric_hahn_banach_open hs_conv hs_open hM_conv hdisj
  have hΛM_zero : ∀ f ∈ M, Λ f = 0 := fun f hf ↦ by
    by_contra hne
    have hneg := hΛM (((u_sep - 1) / Λ f) • f) (hM_smul _ hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hneg
    linarith
  have hu_nonpos : u_sep ≤ 0 := by
    have := hΛM 0 hM_zero; rwa [map_zero] at this
  have hL_pos_strict : ∀ f ∈ s, 0 < -Λ f := fun f hf ↦ by linarith [hΛs f hf]
  have hL1_pos : 0 < -Λ 1 := hL_pos_strict 1 fun _ ↦ zero_lt_one
  let L : C(K, ℝ) →ₗ[ℝ] ℝ := (-Λ 1)⁻¹ • (-Λ.toLinearMap)
  have hL1 : L 1 = 1 := by
    simp only [L, LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul]
    exact inv_mul_cancel₀ hL1_pos.ne'
  have hLM : ∀ f ∈ M, L f = 0 := fun f hf ↦ by
    simp only [L, LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      hΛM_zero f hf, neg_zero, smul_zero]
  have hL_nonneg : ∀ f : C(K, ℝ), (∀ z, 0 ≤ f z) → 0 ≤ L f := fun f hf ↦ by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := -(L f) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hmem : f + δ • (1 : C(K, ℝ)) ∈ s := fun z ↦ by
      change 0 < f z + δ * 1; linarith [hf z]
    have hpos : 0 < L (f + δ • (1 : C(K, ℝ))) := by
      simp only [L, LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
        smul_eq_mul]
      exact mul_pos (inv_pos.mpr hL1_pos) (hL_pos_strict _ hmem)
    rw [map_add, map_smul, smul_eq_mul, hL1, mul_one] at hpos
    dsimp only [δ] at hpos
    linarith
  have hL_norm : ∀ f : C(K, ℝ), |L f| ≤ ‖f‖ := fun f ↦ by
    have h1 : 0 ≤ L (‖f‖ • (1 : C(K, ℝ)) - f) := hL_nonneg _ fun z ↦ by
      change 0 ≤ ‖f‖ * 1 - f z
      have := (le_abs_self (f z)).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z)
      linarith
    have h2 : 0 ≤ L (‖f‖ • (1 : C(K, ℝ)) + f) := hL_nonneg _ fun z ↦ by
      change 0 ≤ ‖f‖ * 1 + f z
      have := (neg_le_abs (f z)).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z)
      linarith
    rw [map_sub, map_smul, smul_eq_mul, hL1, mul_one] at h1
    rw [map_add, map_smul, smul_eq_mul, hL1, mul_one] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let Λcc : C_c(ι → ℝ, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f ↦ L (extendZeroOnePoint f)
      map_add' := fun f g ↦ by rw [extendZeroOnePoint_add, map_add]
      map_smul' := fun c f ↦ by rw [extendZeroOnePoint_smul, map_smul, RingHom.id_apply] }
    fun f hf ↦ hL_nonneg _ (extendZeroOnePoint_nonneg hf)
  let ν₀ : Measure (ι → ℝ) := RealRMK.rieszMeasure Λcc
  have hν₀_int : ∀ f : C_c(ι → ℝ, ℝ), ∫ x, f x ∂ν₀ = L (extendZeroOnePoint f) :=
    fun f ↦ RealRMK.integral_rieszMeasure Λcc f
  have hLw : L wTilde = 1 := by
    have hh0_in : h0Tilde ∈ M := by
      refine ⟨1, fun _ ↦ 0, contDiff_const, HasCompactSupport.zero, ?_⟩
      ext z; induction z using OnePoint.rec with
      | infty =>
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, one_mul,
          hgMap_infty, add_zero]
      | coe x =>
        have hL0 : B.unscaledGeneratorAt 0 (fun _ ↦ (0 : ℝ)) x = 0 := by
          have := B.unscaledGeneratorAt_const_mul 0 (F := fun _ ↦ (0 : ℝ)) x
          simpa using this
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, one_mul,
          hgMap_coe, hL0, zero_div, add_zero]
    have h0 := hLM h0Tilde hh0_in
    have hsub : h0Tilde = wTilde - 1 := rfl
    rw [hsub, map_sub, hL1] at h0
    linarith
  have hw_lint : ∫⁻ x, ENNReal.ofReal (w x) ∂ν₀ = 1 := by
    let w_cut : ℕ → C_c(ι → ℝ, ℝ) := fun n ↦
      ⟨⟨fun x ↦ χ ((n + 1 : ℕ) : ℝ) x * w x, (hχ_sm _).continuous.mul hw_cont⟩,
        (hχ_supp (by positivity)).mul_right⟩
    have hw_cut_tend : Tendsto (fun n : ℕ ↦ L (extendZeroOnePoint (w_cut n))) atTop (𝓝 1) := by
      rw [← hLw, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [eventually_gt_atTop (Nat.ceil (Real.sqrt (2 * ((1 + D₀) / ε))))] with n hn
      rw [Real.dist_eq, ← map_sub]
      refine (hL_norm _).trans_lt ?_
      rw [ContinuousMap.norm_lt_iff _ hε]
      intro z
      induction z using OnePoint.rec with
      | infty =>
        have h1 : extendZeroOnePoint (w_cut n) OnePoint.infty = 0 := extendZeroOnePoint_infty _
        have h2 : wTilde OnePoint.infty = 0 := rfl
        rw [ContinuousMap.sub_apply, h1, h2, sub_self, norm_zero]
        exact hε
      | coe x =>
        change |χ ((n + 1 : ℕ) : ℝ) x * w x - w x| < ε
        have hR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
        by_cases hx : rSq x ≤ (((n + 1 : ℕ) : ℝ)) ^ 2
        · rw [hχ_one hR x hx, one_mul, sub_self, abs_zero]; exact hε
        · push Not at hx
          have h1 : |χ ((n + 1 : ℕ) : ℝ) x * w x - w x| ≤ w x := by
            have hle1 := (hχ_bd ((n + 1 : ℕ) : ℝ) x).2
            have hnn := (hχ_bd ((n + 1 : ℕ) : ℝ) x).1
            have hwp := hw_pos x
            rw [abs_le]; constructor <;> nlinarith
          have hgt : 2 * ((1 + D₀) / ε) < rSq x := by
            have hn' : Real.sqrt (2 * ((1 + D₀) / ε)) < ((n + 1 : ℕ) : ℝ) := by
              have hc : Real.sqrt (2 * ((1 + D₀) / ε)) ≤
                  (Nat.ceil (Real.sqrt (2 * ((1 + D₀) / ε))) : ℝ) := Nat.le_ceil _
              have hlt : (Nat.ceil (Real.sqrt (2 * ((1 + D₀) / ε))) : ℝ) <
                  ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt hn
              linarith
            have hsq : (Real.sqrt (2 * ((1 + D₀) / ε))) ^ 2 < (((n + 1 : ℕ) : ℝ)) ^ 2 :=
              pow_lt_pow_left₀ hn' (Real.sqrt_nonneg _) two_ne_zero
            rw [Real.sq_sqrt (by positivity)] at hsq
            linarith
          have hW_gt : (1 + D₀) / ε < W x := by linarith [hW_ge x]
          have hw_lt : w x < ε := by
            dsimp only [w]
            exact (div_lt_iff₀ (hW_pos x)).mpr
              (((div_lt_iff₀ hε).mp hW_gt).trans_eq (mul_comm _ _))
          exact h1.trans_lt hw_lt
    have hge1 : 1 ≤ ∫⁻ x, ENNReal.ofReal (w x) ∂ν₀ := by
      have hle_n : ∀ n : ℕ, ENNReal.ofReal (L (extendZeroOnePoint (w_cut n))) ≤
          ∫⁻ x, ENNReal.ofReal (w x) ∂ν₀ := fun n ↦ by
        have hint : Integrable (w_cut n) ν₀ :=
          (w_cut n).continuous.integrable_of_hasCompactSupport (w_cut n).hasCompactSupport
        have hnn : ∀ x, 0 ≤ w_cut n x := fun x ↦ mul_nonneg (hχ_bd _ x).1 (hw_pos x).le
        rw [← hν₀_int (w_cut n), ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
        refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
        exact mul_le_of_le_one_left (hw_pos x).le (hχ_bd _ x).2
      have hlim := le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hw_cut_tend)
        (Eventually.of_forall hle_n)
      simpa using hlim
    have hle1 : ∫⁻ x, ENNReal.ofReal (w x) ∂ν₀ ≤ 1 := by
      let f_ind : ℕ → (ι → ℝ) → ℝ≥0∞ := fun n x ↦
        Set.indicator {y | rSq y ≤ (((n + 1 : ℕ) : ℝ)) ^ 2}
          (fun y ↦ ENNReal.ofReal (w y)) x
      have hf_meas : ∀ n, Measurable (f_ind n) := fun n ↦
        hw_cont.measurable.ennreal_ofReal.indicator
          (isClosed_le contDiff_rSq.continuous continuous_const).measurableSet
      have hf_mono : Monotone f_ind := fun m n hmn x ↦ by
        dsimp only [f_ind]
        by_cases hx : rSq x ≤ (((m + 1 : ℕ) : ℝ)) ^ 2
        · have hx' : rSq x ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
            have hle : (((m + 1 : ℕ) : ℝ)) ≤ (((n + 1 : ℕ) : ℝ)) := by
              exact_mod_cast Nat.succ_le_succ hmn
            have : (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle 2
            linarith
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · rw [Set.indicator_of_notMem hx]; exact bot_le
      have hsup : (fun x ↦ ⨆ n, f_ind n x) = fun x ↦ ENNReal.ofReal (w x) := by
        ext x
        apply le_antisymm
        · exact iSup_le fun n ↦ Set.indicator_le_self _ _ x
        · set n := Nat.ceil (Real.sqrt (rSq x))
          have hmem : rSq x ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
            have h1 : Real.sqrt (rSq x) ≤ ((n + 1 : ℕ) : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ n)
            calc rSq x = (Real.sqrt (rSq x)) ^ 2 := (Real.sq_sqrt (rSq_nonneg x)).symm
              _ ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          calc ENNReal.ofReal (w x) = f_ind n x := by
                dsimp only [f_ind]; rw [Set.indicator_of_mem hmem]
            _ ≤ ⨆ k, f_ind k x := le_iSup (fun k ↦ f_ind k x) n
      rw [← hsup, lintegral_iSup hf_meas hf_mono]
      refine iSup_le fun n ↦ ?_
      have hint : Integrable (w_cut n) ν₀ :=
        (w_cut n).continuous.integrable_of_hasCompactSupport (w_cut n).hasCompactSupport
      have hnn : ∀ x, 0 ≤ w_cut n x := fun x ↦ mul_nonneg (hχ_bd _ x).1 (hw_pos x).le
      have hpt : ∀ x, f_ind n x ≤ ENNReal.ofReal (w_cut n x) := fun x ↦ by
        dsimp only [f_ind]
        by_cases hx : rSq x ≤ (((n + 1 : ℕ) : ℝ)) ^ 2
        · rw [Set.indicator_of_mem hx]
          change ENNReal.ofReal (w x) ≤ ENNReal.ofReal (χ ((n + 1 : ℕ) : ℝ) x * w x)
          rw [hχ_one (by positivity) x hx, one_mul]
        · rw [Set.indicator_of_notMem hx]; exact bot_le
      calc ∫⁻ x, f_ind n x ∂ν₀
          ≤ ∫⁻ x, ENNReal.ofReal (w_cut n x) ∂ν₀ := lintegral_mono hpt
        _ = ENNReal.ofReal (∫ x, w_cut n x ∂ν₀) :=
            (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
        _ = ENNReal.ofReal (L (extendZeroOnePoint (w_cut n))) := by rw [hν₀_int]
        _ ≤ ENNReal.ofReal (L wTilde) := ENNReal.ofReal_le_ofReal <| by
            have hdiff : 0 ≤ L (wTilde - extendZeroOnePoint (w_cut n)) := hL_nonneg _ fun z ↦ by
              induction z using OnePoint.rec with
              | infty =>
                have h1 : extendZeroOnePoint (w_cut n) OnePoint.infty = 0 :=
                  extendZeroOnePoint_infty _
                have h2 : wTilde OnePoint.infty = 0 := rfl
                rw [ContinuousMap.sub_apply, h1, h2, sub_self]
              | coe x =>
                change 0 ≤ w x - χ ((n + 1 : ℕ) : ℝ) x * w x
                nlinarith [(hχ_bd ((n + 1 : ℕ) : ℝ) x).2, hw_pos x]
            rw [map_sub] at hdiff; linarith
        _ = 1 := by rw [hLw, ENNReal.ofReal_one]
    exact le_antisymm hle1 hge1
  let μ_ss : Measure (ι → ℝ) := ν₀.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hprob : IsProbabilityMeasure μ_ss := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hw_lint⟩
  have hμ_weak : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, B.unscaledGeneratorAt 0 φ x ∂μ_ss = 0 := by
    intro φ hφ hsupp
    have hmeas : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (w x)) :=
      hw_cont.measurable.ennreal_ofReal
    have hlt : ∀ᵐ x ∂ν₀, ENNReal.ofReal (w x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    let gφ : C_c(ι → ℝ, ℝ) :=
      ⟨⟨fun x ↦ B.unscaledGeneratorAt 0 φ x / W x,
        (B.contDiff_unscaledGeneratorAt 0 hφ).continuous.div hW_cont fun x ↦ (hW_pos x).ne'⟩,
        hasCompactSupport_div_of_hasCompactSupport (B.hasCompactSupport_unscaledGeneratorAt hsupp)⟩
    have hfun : (fun x : ι → ℝ ↦ (ENNReal.ofReal (w x)).toReal •
          B.unscaledGeneratorAt 0 φ x) = fun x ↦ (1 + D₀) * gφ x := by
      ext x
      rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul]
      dsimp only [w, gφ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
      ring
    rw [hfun, integral_const_mul, hν₀_int gφ]
    have hg_in : extendZeroOnePoint gφ ∈ M := by
      refine ⟨0, φ, hφ, hsupp, ?_⟩
      ext z; simp [gMap, gφ]
    rw [hLM _ hg_in, mul_zero]
  exact ⟨μ_ss, B.isGeneratorStationaryMeasure_of_compactly_supported hA₀ hX hμ_weak,
    fun hFc hFp ↦ B.integrable_of_hasPolynomialGrowth_of_compactly_supported hA₀ hX hμ_weak hFc hFp⟩

end StationaryMeasureExistence

end ProbabilityTheory
