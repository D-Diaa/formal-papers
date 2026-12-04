/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C1DomainSobolev
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Quantitative Finite-Order Leibniz Rule and Differentiated Elliptic Equations

Establishes quantitative norm-controlled assembly of `W^{k,p}` functions from orthonormal basis
directional derivatives, quantitative finite-order `C^k` multiplication estimates in `W^{k,p}`
with constants independent of the Sobolev argument, and the finite-order differentiated weak
equation for divergence-form elliptic operators with lower-order drift and mass coefficients.

## Main declarations

* `TauCeti.Wkp.exists_value_eq_and_norm_le_of_forall_hasWeakLineDerivOn`: quantitative assembly
  of a `W^{k+1,p}` function from orthonormal-basis weak directional derivatives in `W^{k,p}`.
* `TauCeti.W1p.exists_lowerOrder_eq_and_norm_le_of_forall_hasWeakLineDerivOn`: sharp quantitative
  `W^{2,p}` assembly from `L^p` second weak directional derivatives of `∇u`.
* `TauCeti.Wkp.exists_norm_le_value_ae_eq_mul_of_contDiffOn`: quantitative finite-order `C^k`
  multiplication bound in `W^{k,p}` on compactly contained subdomains.
* `EllipticPDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`: finite-order
  differentiated weak equation for `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` with `a ∈ C²` and
  `b, c ∈ C¹`.
* `EllipticPDE.exists_const_differentiated_wkp_step`: quantitative `W^{k,2}` forcing bound for the
  differentiated equation uniform over unit-ball directions `‖e‖ ≤ 1`.
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.Wkp

/-! ### Section 1: Quantitative `W^{k,p}` assembly from basis directional derivatives -/

section Assembly

private theorem norm_compLp_le_of_opNorm_le_one {X F G : Type*} [MeasurableSpace X]
    {ν : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) (hT : ‖T‖ ≤ 1) (f : Lp F p ν) :
    ‖T.compLp f‖ ≤ ‖f‖ :=
  (((T.compLpL p ν).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le T) (norm_nonneg f))).trans
    (mul_le_of_le_one_left (norm_nonneg f) hT)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def insertL (e : E) : (j : ℕ) → IteratedGradient E j →L[ℝ] IteratedGradient E (j + 1)
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun w : E ↦ (innerSL ℝ w).smulRight e
        map_add' := fun w w' ↦ by ext; simp [add_smul]
        map_smul' := fun c w ↦ by ext; simp [smul_smul] }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (insertL e j)

private theorem opNorm_insertL_le (e : E) : ∀ j : ℕ, ‖insertL e j‖ ≤ ‖e‖
  | 0 => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) fun w ↦ by
      change ‖(innerSL ℝ w).smulRight e‖ ≤ ‖e‖ * ‖w‖
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  | j + 1 => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) fun A ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_insertL_le e j) (norm_nonneg A))

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

private theorem exists_w1p_value_eq_gradient_norm_le (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) (d : ι → Lp ℝ p (mu.restrict Omega))
    (hd : ∀ i, HasWeakLineDerivOn mu Omega u (d i) (b i)) :
    ∃ w : W1p mu Omega p, W1p.value w = u ∧
      W1p.gradient w = ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i) ∧
      ‖w‖ ≤ ‖u‖ + ∑ i, ‖d i‖ := by
  classical
  set g := ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i)
  have hg : ∀ k, (fun x ↦ innerSL ℝ (g x) (b k)) =ᵐ[mu.restrict Omega] d k := fun k ↦ by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (d i),
      ae_all_iff.mpr fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLp (d i)]
      with x hsum hcomp
    rw [hsum, innerSL_apply_apply, sum_inner]
    simp [hcomp, inner_smul_left, OrthonormalBasis.inner_eq_ite]
  have hw : HasWeakFDerivOn mu Omega u (fun x ↦ innerSL ℝ (g x)) :=
    b.toBasis.hasWeakFDerivOn_of_forall (Lp.locallyIntegrableOn u Fact.out) fun k ↦ by
      simpa only [OrthonormalBasis.coe_toBasis] using (hd k).congr_ae_deriv (hg k).symm
  refine ⟨W1p.mk u g hw, W1p.value_mk u g hw, W1p.gradient_mk u g hw, ?_⟩
  have hg_le : ‖g‖ ≤ ∑ i, ‖d i‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
      norm_compLp_le_of_opNorm_le_one _
        (by rw [ContinuousLinearMap.norm_toSpanSingleton, b.orthonormal.1 i]) (d i)
  have hle := W1p.norm_le_norm_value_add_norm_gradient (W1p.mk u g hw)
  rw [W1p.value_mk, W1p.gradient_mk] at hle; linarith

private theorem exists_wkp_succ_norm_le (b : OrthonormalBasis ι ℝ E)
    (u : Lp ℝ p (mu.restrict Omega)) :
    ∀ (k : ℕ) (d : ι → Wkp mu Omega p (k + 1)),
      (∀ i, HasWeakLineDerivOn mu Omega u (Wkp.value (k + 1) (d i)) (b i)) →
      ∃ w : Wkp mu Omega p (k + 2), Wkp.value (k + 2) w = u ∧
        Wkp.iteratedGradient (k + 1) w =
          ∑ i, (insertL (b i) k).compLp (Wkp.iteratedGradient k (d i)) ∧
        ‖w‖ ≤ ‖u‖ + ((k : ℝ) + 2) * ∑ i, ‖d i‖
  | 0, d, hd => by
      obtain ⟨w₁, hw₁, hg₁, hnw₁⟩ :=
        exists_w1p_value_eq_gradient_norm_le b u (fun i ↦ Wkp.value 1 (d i)) hd
      let w₁' : Wkp mu Omega p 1 := w₁
      set D := ∑ i, (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i))
      have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient 0 w₁') D := by
        have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ ↦
          (Wkp.hasWeakFDerivOn_value (d i)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b i))
        rw [Wkp.iteratedGradient_zero w₁', hg₁]
        refine (hsum.congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
              fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLp (Wkp.value 1 (d i)),
            ae_all_iff.mpr fun i ↦
              (ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLp (Wkp.value 1 (d i))]
            with x hsum hcomp; simp only [hsum, hcomp]
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
              fun i ↦ (insertL (b i) 0).compLp (Wkp.iteratedGradient 0 (d i)),
            ae_all_iff.mpr fun i ↦ (insertL (b i) 0).coeFn_compLp (Wkp.iteratedGradient 0 (d i))]
            with x hsum hcomp
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum.symm
          ext h; rw [hcomp i]; simp [insertL]
      refine ⟨Wkp.mk 0 w₁' D hD, ?_, Wkp.iteratedGradient_mk 0 w₁' D hD, ?_⟩
      · rw [Wkp.value_mk 0 w₁' D hD, Wkp.value_one w₁', hw₁]
      · have hD_le : ‖D‖ ≤ ∑ i, ‖d i‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
          (norm_compLp_le_of_opNorm_le_one _ ((opNorm_insertL_le (b i) 0).trans_eq
            (b.orthonormal.1 i)) _).trans (Wkp.norm_iteratedGradient_le 0 (d i))
        have hval_le : ∑ i, ‖Wkp.value 1 (d i)‖ ≤ ∑ i, ‖d i‖ :=
          Finset.sum_le_sum fun i _ ↦ Wkp.norm_value_le 1 (d i)
        have hnw₁' : ‖w₁'‖ ≤ ‖u‖ + ∑ i, ‖Wkp.value 1 (d i)‖ := hnw₁
        have hle := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (Wkp.mk 0 w₁' D hD)
        rw [Wkp.lowerOrder_mk 0 w₁' D hD, Wkp.iteratedGradient_mk 0 w₁' D hD] at hle
        push_cast; linarith
  | k + 1, d, hd => by
      obtain ⟨w, hw, hwk, hnw⟩ := exists_wkp_succ_norm_le b u k
        (fun i ↦ Wkp.lowerOrder (k + 1) (d i)) fun i ↦ by simpa only [← Wkp.value_succ] using hd i
      set D := ∑ i, (insertL (b i) (k + 1)).compLp (Wkp.iteratedGradient (k + 1) (d i))
      have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient (k + 1) w) D := by
        have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ ↦
          (Wkp.hasWeakFDerivOn_iteratedGradient k (d i)).clm_comp (insertL (b i) k)
        rw [hwk]
        refine (hsum.congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦
              (insertL (b i) k).compLp (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (d i))),
            ae_all_iff.mpr fun i ↦ (insertL (b i) k).coeFn_compLp
              (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) (d i)))]
            with x hsum hcomp; simp only [hsum, hcomp]
        · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦
              (insertL (b i) (k + 1)).compLp (Wkp.iteratedGradient (k + 1) (d i)),
            ae_all_iff.mpr fun i ↦
              (insertL (b i) (k + 1)).coeFn_compLp (Wkp.iteratedGradient (k + 1) (d i))]
            with x hsum hcomp
          rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcomp i]; rfl
      refine ⟨Wkp.mk (k + 1) w D hD, ?_, Wkp.iteratedGradient_mk (k + 1) w D hD, ?_⟩
      · rw [Wkp.value_mk, hw]
      · have hD_le : ‖D‖ ≤ ∑ i, ‖d i‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
          (norm_compLp_le_of_opNorm_le_one _ ((opNorm_insertL_le (b i) (k + 1)).trans_eq
            (b.orthonormal.1 i)) _).trans (Wkp.norm_iteratedGradient_le (k + 1) (d i))
        have hlow_le : ∑ i, ‖Wkp.lowerOrder (k + 1) (d i)‖ ≤ ∑ i, ‖d i‖ :=
          Finset.sum_le_sum fun i _ ↦ Wkp.norm_lowerOrder_le (k + 1) (d i)
        have hle := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient (k + 2)
          (Wkp.mk (k + 1) w D hD)
        rw [Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk] at hle
        have hmul := mul_le_mul_of_nonneg_left hlow_le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
        push_cast; linarith

/-- **Quantitative assembly of `W^{k+1,p}` functions from basis directional derivatives.**
Given an orthonormal basis `b` of `E` and `k : ℕ`, there exists a constant `C > 0` depending only
on `k` such that any `u ∈ L^p(Ω)` whose weak derivatives along `b i` lie in `W^{k,p}(Ω)` is the
value of an element `w ∈ W^{k+1,p}(Ω)` with `‖w‖ ≤ C * (‖u‖ + ∑ i, ‖d i‖)`. -/
theorem exists_value_eq_and_norm_le_of_forall_hasWeakLineDerivOn
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℝ p (mu.restrict Omega)) (d : ι → Wkp mu Omega p k),
      (∀ i, HasWeakLineDerivOn mu Omega u (Wkp.value k (d i)) (b i)) →
      ∃ w : Wkp mu Omega p (k + 1), Wkp.value (k + 1) w = u ∧
        ‖w‖ ≤ C * (‖u‖ + ∑ i, ‖d i‖) := by
  refine ⟨(k : ℝ) + 1, by positivity, fun u d hd ↦ ?_⟩
  cases k with
  | zero =>
      obtain ⟨w, hw, -, hnw⟩ := exists_w1p_value_eq_gradient_norm_le b u d fun i ↦ by
        simpa only [Wkp.value_zero] using hd i
      let w' : Wkp mu Omega p 1 := w
      have hnw' : ‖w'‖ ≤ ‖u‖ + ∑ i, ‖d i‖ := hnw
      exact ⟨w', (Wkp.value_one w').trans hw, by push_cast; linarith⟩
  | succ k =>
      obtain ⟨w, hw, -, hnw⟩ := exists_wkp_succ_norm_le b u k d hd
      refine ⟨w, hw, hnw.trans ?_⟩
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; nlinarith

end Assembly

end TauCeti.Wkp

namespace TauCeti.W1p

section SecondOrderAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- **Quantitative second-order assembly from componentwise gradient weak derivatives.**
If `u ∈ W^{1,p}(Ω)` and for an orthonormal basis `b` every gradient component `⟪∇u, b j⟫` has weak
directional derivative `g i j ∈ L^p(Ω)` along `b i`, then `u` is the first-order part of an element
`U ∈ W^{2,p}(Ω)` satisfying `‖U‖ ≤ ‖u‖ + ∑ i, ∑ j, ‖g i j‖`. -/
theorem exists_lowerOrder_eq_and_norm_le_of_forall_hasWeakLineDerivOn
    (u : W1p mu Omega p) (b : OrthonormalBasis ι ℝ E)
    (g : ι → ι → Lp ℝ p (mu.restrict Omega))
    (hg : ∀ i j, HasWeakLineDerivOn mu Omega
      (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) (g i j) (b i)) :
    ∃ U : Wkp mu Omega p 2, Wkp.lowerOrder 1 U = u ∧
      ‖U‖ ≤ ‖u‖ + ∑ i, ∑ j, ‖g i j‖ := by
  classical
  let u' : Wkp mu Omega p 1 := u
  let R : ι → ι → ℝ →L[ℝ] (E →L[ℝ] E) := fun i j ↦
    ContinuousLinearMap.toSpanSingleton ℝ ((innerSL ℝ (b i)).smulRight (b j))
  have hR_norm : ∀ i j, ‖R i j‖ ≤ 1 := fun i j ↦ by
    change ‖ContinuousLinearMap.toSpanSingleton ℝ ((innerSL ℝ (b i)).smulRight (b j))‖ ≤ 1
    rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_smulRight_apply,
      innerSL_apply_norm, b.orthonormal.1 i, b.orthonormal.1 j, mul_one]
  set D : Lp (IteratedGradient E 1) p (mu.restrict Omega) :=
    ∑ i, ∑ j, (R i j).compLp (g i j)
  have hcomp : ∀ j, HasWeakFDerivOn mu Omega (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ)
      (fun x ↦ ∑ i, g i j x • innerSL ℝ (b i)) := fun j ↦ by
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) Omega mu := by
      simpa only [innerSL_apply_apply] using
        ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv
    refine b.toBasis.hasWeakFDerivOn_of_forall hloc fun k ↦
      (hg k j).congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [OrthonormalBasis.coe_toBasis, OrthonormalBasis.inner_eq_ite]
  have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient 0 u') D := by
    have hsum := HasWeakFDerivOn.sum Finset.univ fun j _ ↦
      (hcomp j).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b j))
    rw [Wkp.iteratedGradient_zero u']
    refine (hsum.congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv ?_
    · simpa only [ContinuousLinearMap.toSpanSingleton_apply, real_inner_comm] using
        b.sum_repr' (W1p.gradient u x)
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ ∑ j, (R i j).compLp (g i j),
        ae_all_iff.mpr fun i ↦ Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ (R i j).compLp (g i j),
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (R i j).coeFn_compLp (g i j)]
        with x h1 h2 h3
      rw [h1]
      trans ∑ j, ∑ i, (R i j) (g i j x)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext h; simp [R, ContinuousLinearMap.comp_apply, smul_smul]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦
          (Finset.sum_congr rfl fun j _ ↦ (h3 i j).symm).trans (h2 i).symm
  refine ⟨Wkp.mk 0 u' D hD, Wkp.lowerOrder_mk 0 u' D hD, ?_⟩
  have hD_le : ‖D‖ ≤ ∑ i, ∑ j, ‖g i j‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
      ((((R i j).compLpL p (mu.restrict Omega)).le_opNorm (g i j)).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _)
          (norm_nonneg _))).trans (mul_le_of_le_one_left (norm_nonneg _) (hR_norm i j))
  have hle := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (Wkp.mk 0 u' D hD)
  rw [Wkp.lowerOrder_mk 0 u' D hD, Wkp.iteratedGradient_mk 0 u' D hD] at hle
  have hu' : ‖u'‖ = ‖u‖ := rfl
  linarith

end SecondOrderAssembly

end TauCeti.W1p

/-! ### Section 2: Quantitative finite-order `C^k` multiplication in `W^{k,p}` -/

namespace TauCeti.Wkp

section FiniteOrderMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
private theorem exists_lp_norm_le_mul_of_continuousOn {U : Set E}
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U)
    {phi : E → ℝ} (hphi : ContinuousOn phi U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Lp ℝ p (mu.restrict Omega),
      ∃ g : Lp ℝ p (mu.restrict Omega),
        (g : E → ℝ) =ᵐ[mu.restrict Omega] (fun x ↦ phi x * f x) ∧ ‖g‖ ≤ M * ‖f‖ := by
  obtain ⟨M₀, hM₀⟩ :=
    (hΩ.image_of_continuousOn (continuous_norm.comp_continuousOn (hphi.mono hΩU))).bddAbove
  let M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left 0 M₀
  have hbound : ∀ᵐ x ∂mu.restrict Omega, ‖phi x‖ ≤ M :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦
      (hM₀ ⟨x, subset_closure hx, rfl⟩).trans (le_max_right 0 M₀)
  have hphi_top : MemLp phi ⊤ (mu.restrict Omega) :=
    memLp_top_of_bound ((hphi.mono (subset_closure.trans hΩU)).aestronglyMeasurable
      Omega.isOpen.measurableSet) M hbound
  refine ⟨M, hM, fun f ↦ ?_⟩
  have hmem : MemLp (fun x ↦ phi x * f x) p (mu.restrict Omega) := hphi_top.fun_mul (Lp.memLp f)
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  have hnorm : ‖hmem.toLp _‖ ≤ ‖M • f‖ := Lp.norm_le_norm_of_ae_le <| by
    filter_upwards [hmem.coeFn_toLp, hbound, Lp.coeFn_smul M f] with x hx hbx hsm
    rw [hx, hsm, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hbx (norm_nonneg _)
  rwa [norm_smul, Real.norm_of_nonneg hM] at hnorm

/-- **Quantitative finite-order `C^k` multiplication in `W^{k,p}`.** Let `Ω` have compact closure
contained in an open set `U` and let `ψ ∈ C^k(U)`. Then there exists a constant `C ≥ 0`
(independent of `u`) such that for every `u ∈ W^{k,p}(Ω)`, the product `ψ u` belongs to
`W^{k,p}(Ω)` with `‖ψ u‖_{W^{k,p}(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}`. -/
theorem exists_norm_le_value_ae_eq_mul_of_contDiffOn {U : Set E} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U)
    (k : ℕ) {psi : E → ℝ} (hpsi : ContDiffOn ℝ (k : ℕ∞) psi U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Wkp mu Omega p k,
      ∃ w : Wkp mu Omega p k,
        (Wkp.value k w : E → ℝ) =ᵐ[mu.restrict Omega] (fun x ↦ psi x * Wkp.value k u x) ∧
        ‖w‖ ≤ C * ‖u‖ := by
  induction k generalizing psi with
  | zero =>
      obtain ⟨M, hM, hmul⟩ := exists_lp_norm_le_mul_of_continuousOn
        (mu := mu) (Omega := Omega) (p := p) hΩ hΩU hpsi.continuousOn
      exact ⟨M, hM, fun u ↦ by simpa only [Wkp.value_zero] using hmul u⟩
  | succ k ih =>
      set b := stdOrthonormalBasis ℝ E
      obtain ⟨M₀, hM₀, hLp⟩ := exists_lp_norm_le_mul_of_continuousOn
        (mu := mu) (Omega := Omega) (p := p) hΩ hΩU hpsi.continuousOn
      obtain ⟨C₁, hC₁, hmul₁⟩ := ih (hpsi.of_le (by exact_mod_cast Nat.le_succ k))
      choose C₂ hC₂ hmul₂ using fun i ↦ ih
        ((hpsi.fderiv_of_isOpen hU (by push_cast; exact le_rfl)).clm_apply
          (contDiffOn_const (c := b i)))
      obtain ⟨C_asm, hC_asm, hasm⟩ := exists_value_eq_and_norm_le_of_forall_hasWeakLineDerivOn
        (mu := mu) (Omega := Omega) (p := p) b k
      let N := fun i ↦ ‖Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := p) (b i) k‖
      let C : ℝ := C_asm * (M₀ + ∑ i, (C₁ * N i + C₂ i))
      refine ⟨C, mul_nonneg hC_asm.le (add_nonneg hM₀ (Finset.sum_nonneg fun i _ ↦
        add_nonneg (mul_nonneg hC₁ (norm_nonneg _)) (hC₂ i))), fun u ↦ ?_⟩
      obtain ⟨g, hg, hgn⟩ := hLp (Wkp.value (k + 1) u)
      choose w₁ hw₁ hnw₁ using fun i ↦ hmul₁ (Wkp.lineDerivL (b i) k u)
      choose w₂ hw₂ hnw₂ using fun i ↦ hmul₂ i (Wkp.lowerOrder k u)
      have hderiv : ∀ i, HasWeakLineDerivOn mu Omega g (Wkp.value k (w₁ i + w₂ i)) (b i) :=
        fun i ↦ by
          have hleib := (Wkp.hasWeakLineDerivOn_lineDerivL (b i) k u).contDiffOn_smul_of_ne_zero
            (hpsi.mono (subset_closure.trans hΩU)) (by simp)
          refine (hleib.congr_ae ?_).congr_ae_deriv ?_
          · filter_upwards [hg] with x hx; rw [hx, smul_eq_mul]
          · filter_upwards [Wkp.value_add k (w₁ i) (w₂ i) ▸
              Lp.coeFn_add (Wkp.value k (w₁ i)) (Wkp.value k (w₂ i)), hw₁ i, hw₂ i]
              with x hx h1 h2
            rw [hx, Pi.add_apply, h1, h2, ← Wkp.value_succ, smul_eq_mul, smul_eq_mul]
      obtain ⟨w, hwg, hnw⟩ := hasm g (fun i ↦ w₁ i + w₂ i) hderiv
      refine ⟨w, hwg ▸ hg, hnw.trans ?_⟩
      have hgn' : ‖g‖ ≤ M₀ * ‖u‖ :=
        hgn.trans (mul_le_mul_of_nonneg_left (Wkp.norm_value_le (k + 1) u) hM₀)
      have hsum_le : ∑ i, ‖w₁ i + w₂ i‖ ≤ (∑ i, (C₁ * N i + C₂ i)) * ‖u‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ (norm_add_le _ _).trans ?_
        have h1 : ‖w₁ i‖ ≤ C₁ * N i * ‖u‖ := (hnw₁ i).trans <| by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((Wkp.lineDerivL (b i) k).le_opNorm u) hC₁
        have h2 : ‖w₂ i‖ ≤ C₂ i * ‖u‖ :=
          (hnw₂ i).trans (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le k u) (hC₂ i))
        linarith
      exact (mul_le_mul_of_nonneg_left (add_le_add hgn' hsum_le) hC_asm.le).trans_eq
        (by simp only [C]; ring)

private theorem norm_firstOrder_le :
    ∀ (k : ℕ) (w : Wkp mu Omega p (k + 1)), ‖Wkp.firstOrder k w‖ ≤ ‖w‖
  | 0, w => by rw [Wkp.firstOrder_zero]; exact le_rfl
  | k + 1, w => by
      rw [Wkp.firstOrder_succ]
      exact (norm_firstOrder_le k (Wkp.lowerOrder (k + 1) w)).trans
        (Wkp.norm_lowerOrder_le (k + 1) w)

private theorem lineDerivL_eq_sum_basis {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ E)
    (k : ℕ) (e : E) (u : Wkp mu Omega p (k + 1)) :
    Wkp.lineDerivL e k u = ∑ l, ⟪e, B l⟫_ℝ • Wkp.lineDerivL (B l) k u := by
  apply Wkp.ext k; apply Lp.ext
  have hu1 : W1p.value (Wkp.firstOrder k u) = Wkp.value (k + 1) u := Wkp.value_firstOrder k u
  have hweak : ∀ v : E, Wkp.value k (Wkp.lineDerivL v k u) =ᵐ[mu.restrict Omega]
      fun x ↦ ⟪W1p.gradient (Wkp.firstOrder k u) x, v⟫_ℝ := fun v ↦ by
    have hv := (W1p.hasWeakFDerivOn (Wkp.firstOrder k u)).hasWeakLineDerivOn v
    rw [hu1] at hv; exact (Wkp.hasWeakLineDerivOn_lineDerivL v k u).ae_eq hv
  filter_upwards [hweak e,
    Wkp.value_finsetSum_ae k Finset.univ (fun l ↦ ⟪e, B l⟫_ℝ • Wkp.lineDerivL (B l) k u),
    ae_all_iff.mpr fun l ↦ Lp.coeFn_smul ⟪e, B l⟫_ℝ (Wkp.value k (Wkp.lineDerivL (B l) k u)),
    ae_all_iff.mpr fun l ↦ hweak (B l)] with x hxe hsum hsmul hbl
  rw [hxe, hsum]
  conv_lhs => rw [(B.sum_repr' e).symm, inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Wkp.value_smul, hsmul l, Pi.smul_apply, smul_eq_mul, hbl l, inner_smul_right,
    real_inner_comm (B l) e]

end FiniteOrderMul

end TauCeti.Wkp

/-! ### Section 3: Finite-order differentiated equation with lower-order terms -/

namespace EllipticPDE

open TauCeti TauCeti.PDE

section DifferentiatedEquation

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

private theorem energyFormH1_ofTestFunctionₗ_eq_sum_sum
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContinuousOn (fun x ↦ a x i j) Omega)
    (w : W1p mu Omega 2) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.basisFun ι ℝ i) •
        (a x i j • innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun ι ℝ j)) ∂mu := by
  set B := EuclideanSpace.basisFun ι ℝ
  have hloc : ∀ i j, LocallyIntegrableOn
      (fun x ↦ a x i j • innerSL ℝ (W1p.gradient w x) (B j)) Omega mu := fun i j ↦
    ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (B j)).locallyIntegrableOn_deriv.continuousOn_smul
      Omega.isOpen.isLocallyClosed (ha i j)
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient w x) ∂mu
      = ∫ x in Omega, ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (B i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (B j)) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx]
        simp only [B, innerSL_apply_apply, matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
          Finset.mul_sum, smul_eq_mul, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          ← inner_gradient_left, EuclideanSpace.inner_basisFun_real]
    _ = ∑ i, ∑ j, ∫ x in Omega, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (B i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (B j)) ∂mu := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (B i)).restrict]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (B i)).restrict
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (B i)

private theorem energyFormH1_ofTestFunctionₗ_split
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (ha : ∀ i j, ContinuousOn (fun x ↦ a x i j) Omega)
    (hb : ∀ i, ContinuousOn (fun x ↦ b x i) Omega) (hc : ContinuousOn c Omega)
    (w : W1p mu Omega 2) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a b c w (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ mu Omega 2 φ) +
      (∑ i, ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x •
        (b x i • innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun ι ℝ i)) ∂mu) +
      ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • (c x • W1p.value w x) ∂mu := by
  set B := EuclideanSpace.basisFun ι ℝ
  have hΩc := Omega.isOpen.isLocallyClosed
  have hloc_b : ∀ i, LocallyIntegrableOn
      (fun x ↦ b x i • innerSL ℝ (W1p.gradient w x) (B i)) Omega mu := fun i ↦
    ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (B i)).locallyIntegrableOn_deriv.continuousOn_smul
      hΩc (hb i)
  have hdrift_ae : (fun x ↦ driftForm (b x) (W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x)
      (W1p.gradient w x)) =ᵐ[mu.restrict Omega]
      fun x ↦ ∑ i, (φ : EuclideanSpace ℝ ι → ℝ) x •
        (b x i • innerSL ℝ (W1p.gradient w x) (B i)) := by
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx
    rw [hx, driftForm_apply, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [B, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real, RCLike.inner_apply,
      conj_trivial, smul_eq_mul]; ring
  have hmass_ae : (fun x ↦ massForm (c x) (W1p.value w x)
      (W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x)) =ᵐ[mu.restrict Omega]
      fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x • (c x • W1p.value w x) := by
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx
    rw [hx, massForm_apply]; simp only [smul_eq_mul]; ring
  have hint_a : IntegrableOn (fun x ↦ matrixBilinearForm (a x)
      (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient w x)) Omega mu := by
    have hsum : IntegrableOn (fun x ↦ ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (B i) •
        (a x i j • innerSL ℝ (W1p.gradient w x) (B j))) Omega mu :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_lineDeriv_smul_of_locallyIntegrableOn
          (((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (B j)).locallyIntegrableOn_deriv
            |>.continuousOn_smul hΩc (ha i j)) φ (B i)).restrict
    refine hsum.congr ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]
    simp only [B, innerSL_apply_apply, matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, smul_eq_mul, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← inner_gradient_left, EuclideanSpace.inner_basisFun_real]
  have hint_b : IntegrableOn (fun x ↦ driftForm (b x)
      (W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient w x)) Omega mu :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (φ.integrable_smul (hloc_b i)).restrict).congr hdrift_ae.symm
  have hint_c : IntegrableOn (fun x ↦ massForm (c x) (W1p.value w x)
      (W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x)) Omega mu :=
    (φ.integrable_smul ((Lp.locallyIntegrableOn (W1p.value w) Fact.out).continuousOn_smul
      hΩc hc)).restrict.congr hmass_ae.symm
  have hint_ab : IntegrableOn (fun x ↦ matrixBilinearForm (a x)
      (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient w x) +
      driftForm (b x) (W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x)
        (W1p.gradient w x)) Omega mu := hint_a.add hint_b
  rw [energyFormH1_def]; simp only [energyIntegrand_apply, jetField_apply]
  rw [integral_add hint_ab hint_c, integral_add hint_a hint_b,
    ← energyFormH1_zero_zero_eq_setIntegral, integral_congr_ae hdrift_ae,
    integral_finsetSum _ fun i _ ↦ (φ.integrable_smul (hloc_b i)).restrict,
    integral_congr_ae hmass_ae, setIntegral_smul_eq_integral_smul φ]
  simp_rw [setIntegral_smul_eq_integral_smul φ]

private theorem energyFormH1_principal_move_deriv_c1
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    {u d : W1p mu Omega 2} {e : EuclideanSpace ℝ ι}
    (hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 (∂_{e} φ)) -
        energyFormH1 (fun x i j ↦ fderiv ℝ (fun y ↦ a y i j) x e) 0 0 u
          (W1p.ofTestFunctionₗ mu Omega 2 φ) := by
  have hΩ := Omega.isOpen.isLocallyClosed
  have hda : ∀ i j, ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x e) Omega := fun i j ↦
    ((ha i j).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply continuousOn_const
  rw [energyFormH1_ofTestFunctionₗ_eq_sum_sum (fun i j ↦ (ha i j).continuousOn),
    energyFormH1_ofTestFunctionₗ_eq_sum_sum (fun i j ↦ (ha i j).continuousOn),
    energyFormH1_ofTestFunctionₗ_eq_sum_sum hda]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  set B := EuclideanSpace.basisFun ι ℝ
  have hcomm : ∀ j, HasWeakLineDerivOn mu Omega (fun x ↦ innerSL ℝ (W1p.gradient u x) (B j))
      (fun x ↦ innerSL ℝ (W1p.gradient d x) (B j)) e := fun j ↦
    hd.comm ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (B j))
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (B j))
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := ((hcomm j).contDiffOn_smul_of_ne_zero (ha i j) one_ne_zero)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{B i} φ)
  have h1 := TestFunction.integrable_smul (∂_{B i} φ)
    ((hcomm j).locallyIntegrableOn_deriv.continuousOn_smul hΩ (ha i j).continuousOn)
  have h2 := TestFunction.integrable_smul (∂_{B i} φ)
    ((hcomm j).locallyIntegrableOn.continuousOn_smul hΩ (hda i j))
  simp only [smul_add] at h; rw [integral_add h1 h2] at h
  simp only [TestFunction.lineDerivOp_apply,
    TestFunction.lineDeriv_lineDerivOp_comm φ (B i) e] at h ⊢
  linear_combination h

private theorem energyFormH1_principal_commutator_c1
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) Omega)
    {u : W1p mu Omega 2} {D : ι → W1p mu Omega 2}
    (hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j)) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -∫ x in Omega, (∑ i, ∑ j,
        (fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.basisFun ι ℝ i) *
            ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
          A x i j * ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ)) * φ x ∂mu := by
  set B := EuclideanSpace.basisFun ι ℝ
  have hL : ∀ i j, HasWeakLineDerivOn mu Omega
      (fun x ↦ A x i j • innerSL ℝ (W1p.gradient u x) (B j))
      (fun x ↦ A x i j • innerSL ℝ (W1p.gradient (D j) x) (B i) +
        fderiv ℝ (fun y ↦ A y i j) x (B i) • innerSL ℝ (W1p.gradient u x) (B j)) (B i) :=
    fun i j ↦ (((W1p.hasWeakFDerivOn (D j)).hasWeakLineDerivOn _).congr_ae
      ((hD j).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn _))).contDiffOn_smul_of_ne_zero
      (hA i j) one_ne_zero
  have hint : ∀ i j, Integrable (fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x •
      (A x i j • innerSL ℝ (W1p.gradient (D j) x) (B i) +
        fderiv ℝ (fun y ↦ A y i j) x (B i) • innerSL ℝ (W1p.gradient u x) (B j))) mu :=
    fun i j ↦ φ.integrable_smul (hL i j).locallyIntegrableOn_deriv
  rw [energyFormH1_ofTestFunctionₗ_eq_sum_sum (fun i j ↦ (hA i j).continuousOn),
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (hL i j).integral_lineDeriv_smul_eq_neg_integral_smul φ]
  simp only [Finset.sum_neg_distrib, neg_inj]
  rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm,
    ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)]]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, innerSL_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Finite-order differentiated equation with lower-order terms.** Let `a ∈ C²(Ω)` and
`b, c ∈ C¹(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f` against test functions on `Ω`. If the basis weak derivatives
`D j = ∂ⱼu` lie in `H¹(Ω)`, `d = ∂ₑu ∈ H¹(Ω)`, and `g = ∂ₑf`, then `d` satisfies the
differentiated weak equation against every test function `φ ∈ C_c^∞(Ω)` with forcing
`g + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu) - ∑ᵢ (∂ₑbⁱ) ∂ᵢu - (∂ₑc) u`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f g : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) Omega)
    (hb : ∀ i, ContDiffOn ℝ 1 (fun x ↦ b x i) Omega)
    (hc : ContDiffOn ℝ 1 c Omega)
    {u d : W1p mu Omega 2} {D : ι → W1p mu Omega 2} {e : EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) = ∫ x in Omega, f x * φ x ∂mu)
    (hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e)
    (hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j))
    (hf : HasWeakLineDerivOn mu Omega f g e) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a b c d (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, (g x +
        ∑ i, ∑ j,
          (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) x (EuclideanSpace.basisFun ι ℝ i) *
              ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
            fderiv ℝ (fun y ↦ a y i j) x e *
              ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ) -
        ∑ i, fderiv ℝ (fun y ↦ b y i) x e *
          ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ -
        fderiv ℝ c x e * W1p.value u x) * φ x ∂mu := by
  set B := EuclideanSpace.basisFun ι ℝ
  have hΩc := Omega.isOpen.isLocallyClosed
  have ha1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega := fun i j ↦ (ha i j).of_le one_le_two
  have hda1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x e) Omega := fun i j ↦
    ((ha i j).fderiv_of_isOpen Omega.isOpen (by norm_num)).clm_apply contDiffOn_const
  have hdb_cont : ∀ i, ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ b y i) x e) Omega := fun i ↦
    ((hb i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply continuousOn_const
  have hdc_cont : ContinuousOn (fun x ↦ fderiv ℝ c x e) Omega :=
    (hc.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply continuousOn_const
  have hcomm : ∀ i, HasWeakLineDerivOn mu Omega (fun x ↦ innerSL ℝ (W1p.gradient u x) (B i))
      (fun x ↦ innerSL ℝ (W1p.gradient d x) (B i)) e := fun i ↦
    hd.comm ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (B i))
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (B i))
  have hmove : ∀ {v w ψ : EuclideanSpace ℝ ι → ℝ},
      HasWeakLineDerivOn mu Omega v w e → ContDiffOn ℝ 1 ψ Omega →
      ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • (ψ x • w x) ∂mu =
        -(∫ x, (∂_{e} φ : 𝓓(Omega, ℝ)) x • (ψ x • v x) ∂mu) -
        ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • (fderiv ℝ ψ x e • v x) ∂mu := by
    intro v w ψ hvw hψ
    have hψ' := (hψ.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      (continuousOn_const (c := e))
    have h := (hvw.contDiffOn_smul_of_ne_zero hψ one_ne_zero)
      |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have h1 := φ.integrable_smul
      (hvw.locallyIntegrableOn_deriv.continuousOn_smul hΩc hψ.continuousOn)
    have h2 := φ.integrable_smul (hvw.locallyIntegrableOn.continuousOn_smul hΩc hψ')
    simp only [smul_add, TestFunction.lineDerivOp_apply] at h ⊢
    rw [integral_add h1 h2] at h; linarith
  have hdrift : ∀ i, ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x •
        (b x i • innerSL ℝ (W1p.gradient d x) (B i)) ∂mu =
      -(∫ x, (∂_{e} φ : 𝓓(Omega, ℝ)) x • (b x i • innerSL ℝ (W1p.gradient u x) (B i)) ∂mu) -
      ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ (fun y ↦ b y i) x e • innerSL ℝ (W1p.gradient u x) (B i)) ∂mu :=
    fun i ↦ hmove (hcomm i) (hb i)
  have hmass : ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • (c x • W1p.value d x) ∂mu =
      -(∫ x, (∂_{e} φ : 𝓓(Omega, ℝ)) x • (c x • W1p.value u x) ∂mu) -
      ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • (fderiv ℝ c x e • W1p.value u x) ∂mu :=
    hmove hd hc
  have hfφ : ∫ x in Omega, f x * (∂_{e} φ : 𝓓(Omega, ℝ)) x ∂mu =
      -∫ x in Omega, g x * φ x ∂mu := by
    have h := hf.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul] at h
    simpa only [TestFunction.lineDerivOp_apply, smul_eq_mul, mul_comm] using h
  rw [energyFormH1_ofTestFunctionₗ_split (fun i j ↦ (ha1 i j).continuousOn)
      (fun i ↦ (hb i).continuousOn) hc.continuousOn d φ,
    energyFormH1_principal_move_deriv_c1 ha1 hd φ,
    energyFormH1_principal_commutator_c1 hda1 hD φ, hmass]
  rw [Finset.sum_congr rfl fun i _ ↦ hdrift i, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hsplit_u := energyFormH1_ofTestFunctionₗ_split (fun i j ↦ (ha1 i j).continuousOn)
    (fun i ↦ (hb i).continuousOn) hc.continuousOn u (∂_{e} φ)
  rw [hu (∂_{e} φ), hfφ] at hsplit_u
  let Fa : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∑ i, ∑ j,
    (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) x (B i) * ⟪W1p.gradient u x, B j⟫_ℝ +
      fderiv ℝ (fun y ↦ a y i j) x e * ⟪W1p.gradient (D j) x, B i⟫_ℝ)
  let Fb : EuclideanSpace ℝ ι → ℝ := fun x ↦
    ∑ i, fderiv ℝ (fun y ↦ b y i) x e * ⟪W1p.gradient u x, B i⟫_ℝ
  let Fc : EuclideanSpace ℝ ι → ℝ := fun x ↦ fderiv ℝ c x e * W1p.value u x
  have hI_g : IntegrableOn (fun x ↦ g x * φ x) Omega mu :=
    (φ.integrable_smul hf.locallyIntegrableOn_deriv).restrict.congr
      (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hI_a_term : ∀ i j, IntegrableOn (fun x ↦
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) x (B i) * ⟪W1p.gradient u x, B j⟫_ℝ +
        fderiv ℝ (fun y ↦ a y i j) x e * ⟪W1p.gradient (D j) x, B i⟫_ℝ) * φ x) Omega mu := by
    intro i j
    have hc1 := ((hda1 i j).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      (continuousOn_const (c := B i))
    have h1 : IntegrableOn (fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) x (B i) •
          innerSL ℝ (W1p.gradient u x) (B j))) Omega mu :=
      (φ.integrable_smul (((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
        (B j)).locallyIntegrableOn_deriv.continuousOn_smul hΩc hc1)).restrict
    have h2 : IntegrableOn (fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ (fun y ↦ a y i j) x e •
          innerSL ℝ (W1p.gradient (D j) x) (B i))) Omega mu :=
      (φ.integrable_smul (((W1p.hasWeakFDerivOn (D j)).hasWeakLineDerivOn
        (B i)).locallyIntegrableOn_deriv.continuousOn_smul hΩc (hda1 i j).continuousOn)).restrict
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, innerSL_apply_apply, smul_eq_mul]; ring)
  have hI_a : IntegrableOn (fun x ↦ Fa x * φ x) Omega mu :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hI_a_term i j).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Fa, Finset.sum_mul])
  have hIb_term : ∀ i, IntegrableOn (fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x •
      (fderiv ℝ (fun y ↦ b y i) x e • innerSL ℝ (W1p.gradient u x) (B i))) Omega mu := fun i ↦
    (φ.integrable_smul ((hcomm i).locallyIntegrableOn.continuousOn_smul hΩc (hdb_cont i))).restrict
  have hI_b : IntegrableOn (fun x ↦ Fb x * φ x) Omega mu :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hIb_term i).congr
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Fb, Finset.sum_mul, innerSL_apply_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hI_c : IntegrableOn (fun x ↦ Fc x * φ x) Omega mu :=
    (φ.integrable_smul (hd.locallyIntegrableOn.continuousOn_smul hΩc hdc_cont)).restrict.congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Fc, smul_eq_mul]; ring)
  have hEq_b : ∑ i, ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x •
        (fderiv ℝ (fun y ↦ b y i) x e • innerSL ℝ (W1p.gradient u x) (B i)) ∂mu =
      ∫ x in Omega, Fb x * φ x ∂mu := by
    rw [Finset.sum_congr rfl fun i _ ↦ (setIntegral_smul_eq_integral_smul φ).symm,
      ← integral_finsetSum _ fun i _ ↦ hIb_term i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Fb, Finset.sum_mul, innerSL_apply_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hEq_c : ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • (fderiv ℝ c x e • W1p.value u x) ∂mu =
      ∫ x in Omega, Fc x * φ x ∂mu := by
    rw [← setIntegral_smul_eq_integral_smul φ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [Fc, smul_eq_mul]; ring)
  have hcomb : ∫ x in Omega, (g x + Fa x - Fb x - Fc x) * φ x ∂mu =
      (∫ x in Omega, g x * φ x ∂mu) + (∫ x in Omega, Fa x * φ x ∂mu) -
      (∫ x in Omega, Fb x * φ x ∂mu) - (∫ x in Omega, Fc x * φ x ∂mu) := by
    have h1 : (fun x ↦ (g x + Fa x - Fb x - Fc x) * φ x) =
        fun x ↦ ((g x * φ x + Fa x * φ x) - Fb x * φ x) - Fc x * φ x := by
      funext x; ring
    rw [h1, integral_sub ((hI_g.fun_add hI_a).fun_sub hI_b) hI_c,
      integral_sub (hI_g.fun_add hI_a) hI_b, integral_add hI_g hI_a]
  rw [hEq_b, hEq_c]
  change _ = ∫ x in Omega, (g x + Fa x - Fb x - Fc x) * φ x ∂mu
  rw [hcomb]
  dsimp only [Fa, B] at hsplit_u ⊢
  linarith

private theorem fderiv_apply_eq_sum_basis {f : EuclideanSpace ℝ ι → ℝ}
    (e x : EuclideanSpace ℝ ι) :
    fderiv ℝ f x e = ∑ l, ⟪e, EuclideanSpace.basisFun ι ℝ l⟫_ℝ *
      fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ l) := by
  set B := EuclideanSpace.basisFun ι ℝ
  conv_lhs => rw [(B.sum_repr' e).symm, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul, real_inner_comm]

private theorem fderiv_fderiv_apply_eq_sum_basis {f : EuclideanSpace ℝ ι → ℝ}
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (e v : EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ U) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y e) x v =
      ∑ l, ⟪e, EuclideanSpace.basisFun ι ℝ l⟫_ℝ *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun ι ℝ l)) x v := by
  set B := EuclideanSpace.basisFun ι ℝ
  have hfn : (fun y ↦ fderiv ℝ f y e) =
      fun y ↦ ∑ l, ⟪e, B l⟫_ℝ * fderiv ℝ f y (B l) := funext fun y ↦ fderiv_apply_eq_sum_basis e y
  have hd : ∀ l, DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (B l)) x := fun l ↦
    (((hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hx)
  rw [hfn, fderiv_fun_sum fun l _ ↦ (hd l).const_mul _]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [fderiv_const_mul (hd l), smul_apply, smul_eq_mul]

private theorem exists_wkp_sum_smul_mul {κ : Type*} [Fintype κ]
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hΩU : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U) (k : ℕ)
    (ψ : ι → κ → EuclideanSpace ℝ ι → ℝ) (hψ : ∀ l r, ContDiffOn ℝ (k : ℕ∞) (ψ l r) U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : ι → ℝ), (∀ l, |α l| ≤ 1) → ∀ (v : κ → Wkp mu Omega 2 k) (B : ℝ),
        (∀ r, ‖v r‖ ≤ B) →
        ∃ S : Wkp mu Omega 2 k,
          (∀ᵐ x ∂mu.restrict Omega,
            Wkp.value k S x = ∑ r, (∑ l, α l * ψ l r x) * Wkp.value k (v r) x) ∧
          ‖S‖ ≤ C * B := by
  choose C₀ hC₀ hM using fun l r ↦ Wkp.exists_norm_le_value_ae_eq_mul_of_contDiffOn
    (mu := mu) (Omega := Omega) (p := 2) hU hΩ hΩU k (hψ l r)
  refine ⟨∑ l, ∑ r, C₀ l r, Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun r _ ↦ hC₀ l r,
    fun α hα v B hv ↦ ?_⟩
  choose M hM_ae hM_n using fun l r ↦ hM l r (v r)
  refine ⟨∑ l, α l • ∑ r, M l r, ?_, ?_⟩
  · filter_upwards [Wkp.value_finsetSum_ae k Finset.univ (fun l ↦ α l • ∑ r, M l r),
      ae_all_iff.mpr fun l ↦ Lp.coeFn_smul (α l) (Wkp.value k (∑ r, M l r)),
      ae_all_iff.mpr fun l ↦ Wkp.value_finsetSum_ae k Finset.univ (fun r ↦ M l r),
      ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun r ↦ hM_ae l r] with x hsum hsm hsr hMa
    rw [hsum]
    trans ∑ l, ∑ r, α l * (ψ l r x * Wkp.value k (v r) x)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Wkp.value_smul, hsm l, Pi.smul_apply, smul_eq_mul, hsr l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hMa l r]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · refine (norm_sum_le _ _).trans ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hα l)).trans <| (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun r _ ↦ (hM_n l r).trans (mul_le_mul_of_nonneg_left (hv r) (hC₀ l r))

/-- **Quantitative `W^{k,2}` step for the differentiated equation.** Let `Ω` have compact closure
contained in an open set `U`, with `a^{ij} ∈ C^{k+2}(U)` and `b^i, c ∈ C^{k+1}(U)`. Then there
exists a constant `C ≥ 0` (independent of `F`, `u`, `w`, and `e`) such that whenever
`u ∈ H¹(Ω)` agrees with `w ∈ W^{k+2,2}(Ω)` and solves `L u = F` against test functions for
`F ∈ W^{k+1,2}(Ω)`, every direction `e` with `‖e‖ ≤ 1` yields `d = ∂ₑu ∈ H¹(Ω)` and
`G ∈ W^{k,2}(Ω)` solving `L d = G` against test functions with `‖d‖_{L²} ≤ ‖w‖` and
`‖G‖_{W^{k,2}} ≤ C (‖F‖_{W^{k+1,2}} + ‖w‖_{W^{k+2,2}})`. -/
theorem exists_const_differentiated_wkp_step
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hΩU : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U) (k : ℕ)
    (ha : ∀ i j, ContDiffOn ℝ ((k + 2 : ℕ) : ℕ∞) (fun x ↦ a x i j) U)
    (hb : ∀ i, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun x ↦ b x i) U)
    (hc : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) c U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Wkp mu Omega 2 (k + 1)) (u : W1p mu Omega 2) (w : Wkp mu Omega 2 (k + 2)),
        Wkp.value (k + 2) w = W1p.value u →
        (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
          ∫ x in Omega, Wkp.value (k + 1) F x * φ x ∂mu) →
        ∀ e : EuclideanSpace ℝ ι, ‖e‖ ≤ 1 →
          ∃ (d : W1p mu Omega 2) (G : Wkp mu Omega 2 k),
            HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e ∧
            ‖W1p.value d‖ ≤ ‖w‖ ∧
            ‖G‖ ≤ C * (‖F‖ + ‖w‖) ∧
            ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c d (W1p.ofTestFunctionₗ mu Omega 2 φ) =
              ∫ x in Omega, Wkp.value k G x * φ x ∂mu := by
  set B := EuclideanSpace.basisFun ι ℝ
  have hΩsub : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U := subset_closure.trans hΩU
  have hda_k1 : ∀ l i j, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun x ↦ fderiv ℝ (fun z ↦ a z i j) x (B l)) U := fun l i j ↦
    ((ha i j).fderiv_of_isOpen hU (by push_cast; exact le_rfl)).clm_apply contDiffOn_const
  obtain ⟨C₁, hC₁, hS₁⟩ := exists_wkp_sum_smul_mul (mu := mu) (Omega := Omega) hU hΩ hΩU k
    (fun l (p : ι × ι) x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z p.1 p.2) y (B l)) x (B p.1))
    fun l p ↦ ((hda_k1 l p.1 p.2).fderiv_of_isOpen hU (by push_cast; exact le_rfl)).clm_apply
      contDiffOn_const
  obtain ⟨C₂, hC₂, hS₂⟩ := exists_wkp_sum_smul_mul (mu := mu) (Omega := Omega) hU hΩ hΩU k
    (fun l (p : ι × ι) x ↦ fderiv ℝ (fun z ↦ a z p.1 p.2) x (B l))
    fun l p ↦ (hda_k1 l p.1 p.2).of_le (by exact_mod_cast Nat.le_succ k)
  obtain ⟨C₃, hC₃, hS₃⟩ := exists_wkp_sum_smul_mul (mu := mu) (Omega := Omega) hU hΩ hΩU k
    (fun l i x ↦ fderiv ℝ (fun y ↦ b y i) x (B l))
    fun l i ↦ ((hb i).fderiv_of_isOpen hU (by push_cast; exact le_rfl)).clm_apply contDiffOn_const
  obtain ⟨C₄, hC₄, hS₄⟩ := exists_wkp_sum_smul_mul (mu := mu) (Omega := Omega) hU hΩ hΩU k
    (fun l (_ : Unit) x ↦ fderiv ℝ c x (B l))
    fun l _ ↦ (hc.fderiv_of_isOpen hU (by push_cast; exact le_rfl)).clm_apply contDiffOn_const
  let L₀ : ℝ := ∑ l, ‖Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := 2) (B l) k‖
  let L₁ : ℝ := ∑ l, ‖Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := 2) (B l) (k + 1)‖
  have hL₀ : 0 ≤ L₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL₀_le : ∀ l, ‖Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := 2) (B l) k‖ ≤ L₀ :=
    fun l ↦ Finset.single_le_sum (f := fun m ↦ ‖Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := 2)
      (B m) k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
  have hL₁_le : ∀ l, ‖Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := 2) (B l) (k + 1)‖ ≤ L₁ :=
    fun l ↦ Finset.single_le_sum (f := fun m ↦ ‖Wkp.lineDerivL (mu := mu) (Omega := Omega) (p := 2)
      (B m) (k + 1)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
  let Cw : ℝ := C₁ * L₁ + C₂ * (L₀ * L₁) + C₃ * L₁ + C₄
  let C : ℝ := max L₀ Cw
  refine ⟨C, hL₀.trans (le_max_left _ _), fun F u w hw hu e he ↦ ?_⟩
  let α : ι → ℝ := fun l ↦ ⟪e, B l⟫_ℝ
  have hα : ∀ l, |α l| ≤ 1 := fun l ↦
    (abs_real_inner_le_norm e (B l)).trans (by rw [B.orthonormal.1 l, mul_one]; exact he)
  let Fe : Wkp mu Omega 2 k := Wkp.lineDerivL e k F
  let d : W1p mu Omega 2 := Wkp.firstOrder k (Wkp.lineDerivL e (k + 1) w)
  let D : ι → Wkp mu Omega 2 (k + 1) := fun j ↦ Wkp.lineDerivL (B j) (k + 1) w
  let E2 : ι → ι → Wkp mu Omega 2 k := fun i j ↦ Wkp.lineDerivL (B i) k (D j)
  have hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e := by
    rw [← hw, Wkp.value_firstOrder]; exact Wkp.hasWeakLineDerivOn_lineDerivL e (k + 1) w
  have hD' : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u)
      (W1p.value (Wkp.firstOrder k (D j))) (B j) := fun j ↦ by
    rw [← hw, Wkp.value_firstOrder]; exact Wkp.hasWeakLineDerivOn_lineDerivL (B j) (k + 1) w
  have hFe : HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) F) (Wkp.value k Fe) e :=
    Wkp.hasWeakLineDerivOn_lineDerivL e k F
  have hdn : ‖W1p.value d‖ ≤ ‖w‖ := by
    have hu_eq : Wkp.firstOrder (k + 1) w = u := W1p.ext_value ((Wkp.value_firstOrder _ w).trans hw)
    have h1 : ‖W1p.value d‖ ≤ ‖W1p.gradient u‖ := Lp.norm_le_norm_of_ae_le <|
      (hd.ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn e)).mono fun x hx ↦ by
        rw [hx, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
    exact h1.trans <| (W1p.norm_gradient_le u).trans <| hu_eq ▸ Wkp.norm_firstOrder_le (k + 1) w
  have hD_bd : ∀ j, ‖Wkp.lowerOrder k (D j)‖ ≤ L₁ * ‖w‖ := fun j ↦
    (Wkp.norm_lowerOrder_le k (D j)).trans <|
      ((Wkp.lineDerivL (B j) (k + 1)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hL₁_le j) (norm_nonneg w))
  have hE2_bd : ∀ p : ι × ι, ‖E2 p.1 p.2‖ ≤ L₀ * L₁ * ‖w‖ := fun p ↦ by
    have h1 : ‖E2 p.1 p.2‖ ≤ L₀ * ‖D p.2‖ := ((Wkp.lineDerivL (B p.1) k).le_opNorm (D p.2)).trans
      (mul_le_mul_of_nonneg_right (hL₀_le p.1) (norm_nonneg _))
    have h2 : ‖D p.2‖ ≤ L₁ * ‖w‖ := ((Wkp.lineDerivL (B p.2) (k + 1)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hL₁_le p.2) (norm_nonneg w))
    exact h1.trans <| (mul_le_mul_of_nonneg_left h2 hL₀).trans_eq (by ring)
  obtain ⟨S₁, hS₁_ae, hS₁_n⟩ := hS₁ α hα (fun p ↦ Wkp.lowerOrder k (D p.2)) (L₁ * ‖w‖) fun p ↦
    hD_bd p.2
  obtain ⟨S₂, hS₂_ae, hS₂_n⟩ := hS₂ α hα (fun p ↦ E2 p.1 p.2) (L₀ * L₁ * ‖w‖) hE2_bd
  obtain ⟨S₃, hS₃_ae, hS₃_n⟩ := hS₃ α hα (fun i ↦ Wkp.lowerOrder k (D i)) (L₁ * ‖w‖) hD_bd
  obtain ⟨S₄, hS₄_ae, hS₄_n⟩ := hS₄ α hα (fun _ ↦ Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) w)) ‖w‖
    fun _ ↦ (Wkp.norm_lowerOrder_le k _).trans (Wkp.norm_lowerOrder_le (k + 1) w)
  let G : Wkp mu Omega 2 k := Fe + (S₁ + S₂) - S₃ - S₄
  have hFe_n : ‖Fe‖ ≤ L₀ * ‖F‖ := by
    rw [show Fe = ∑ l, α l • Wkp.lineDerivL (B l) k F from Wkp.lineDerivL_eq_sum_basis B k e F]
    refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hα l)).trans
      ((Wkp.lineDerivL (B l) k).le_opNorm F)
  have hG_n : ‖G‖ ≤ C * (‖F‖ + ‖w‖) := by
    have htri : ‖G‖ ≤ ‖Fe‖ + ‖S₁‖ + ‖S₂‖ + ‖S₃‖ + ‖S₄‖ := by
      calc ‖G‖ ≤ ‖Fe + (S₁ + S₂) - S₃‖ + ‖S₄‖ := norm_sub_le _ _
        _ ≤ ‖Fe + (S₁ + S₂)‖ + ‖S₃‖ + ‖S₄‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖Fe‖ + ‖S₁ + S₂‖ + ‖S₃‖ + ‖S₄‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖Fe‖ + (‖S₁‖ + ‖S₂‖) + ‖S₃‖ + ‖S₄‖ := by gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have h1 : ‖Fe‖ + ‖S₁‖ + ‖S₂‖ + ‖S₃‖ + ‖S₄‖ ≤ L₀ * ‖F‖ + Cw * ‖w‖ := by
      simp only [Cw]; linarith
    exact htri.trans <| h1.trans <| (mul_add C ‖F‖ ‖w‖).symm ▸
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hD_ae : ∀ j, Wkp.value (k + 1) (D j) =ᵐ[mu.restrict Omega]
      fun x ↦ ⟪W1p.gradient u x, B j⟫_ℝ := fun j ↦ by
    have h := hD' j; rw [Wkp.value_firstOrder] at h
    exact h.ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (B j))
  have hE2_ae : ∀ i j, Wkp.value k (E2 i j) =ᵐ[mu.restrict Omega]
      fun x ↦ ⟪W1p.gradient (Wkp.firstOrder k (D j)) x, B i⟫_ℝ := fun i j ↦ by
    have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder k (D j))).hasWeakLineDerivOn (B i)
    rw [Wkp.value_firstOrder] at h
    exact (Wkp.hasWeakLineDerivOn_lineDerivL (B i) k (D j)).ae_eq h
  have h2le : (2 : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞) :=
    WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : 2 ≤ k + 2))
  have h1le : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) :=
    WithTop.coe_le_coe.mpr (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hG_val : ∀ᵐ x ∂mu.restrict Omega, Wkp.value k G x =
      Wkp.value k Fe x +
        ∑ i, ∑ j,
          (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) x (B i) * ⟪W1p.gradient u x, B j⟫_ℝ +
            fderiv ℝ (fun y ↦ a y i j) x e * ⟪W1p.gradient (Wkp.firstOrder k (D j)) x, B i⟫_ℝ) -
        ∑ i, fderiv ℝ (fun y ↦ b y i) x e * ⟪W1p.gradient u x, B i⟫_ℝ -
        fderiv ℝ c x e * W1p.value u x := by
    have hval_lin : Wkp.value k G =
        Wkp.value k Fe + (Wkp.value k S₁ + Wkp.value k S₂) - Wkp.value k S₃ - Wkp.value k S₄ := by
      simp only [G, ← Wkp.valueL_apply, map_sub, map_add]
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet,
      Lp.coeFn_sub (Wkp.value k Fe + (Wkp.value k S₁ + Wkp.value k S₂) - Wkp.value k S₃)
        (Wkp.value k S₄),
      Lp.coeFn_sub (Wkp.value k Fe + (Wkp.value k S₁ + Wkp.value k S₂)) (Wkp.value k S₃),
      Lp.coeFn_add (Wkp.value k Fe) (Wkp.value k S₁ + Wkp.value k S₂),
      Lp.coeFn_add (Wkp.value k S₁) (Wkp.value k S₂),
      hS₁_ae, hS₂_ae, hS₃_ae, hS₄_ae, ae_all_iff.mpr hD_ae,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hE2_ae i j]
      with x hx hs4 hs3 ha1 ha2 h1 h2 h3 h4 hDa hEa
    rw [hval_lin, hs4, Pi.sub_apply, hs3, Pi.sub_apply, ha1, Pi.add_apply, ha2, Pi.add_apply,
      h1, h2, h3, h4, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h4u : (∑ _ : Unit, (∑ l, α l * fderiv ℝ c x (B l)) *
        Wkp.value k (Wkp.lowerOrder k (Wkp.lowerOrder (k + 1) w)) x) =
        fderiv ℝ c x e * W1p.value u x := by
      rw [Finset.univ_unique, Finset.sum_singleton, ← Wkp.value_succ, ← Wkp.value_succ, hw]
      congr 1; exact (fderiv_apply_eq_sum_basis e x).symm
    have h1' : ∑ i, ∑ j, (∑ l, α l *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y (B l)) x (B i)) *
          Wkp.value k (Wkp.lowerOrder k (D j)) x =
        ∑ i, ∑ j, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y e) x (B i) *
          ⟪W1p.gradient u x, B j⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← Wkp.value_succ, hDa j,
          fderiv_fderiv_apply_eq_sum_basis hU ((ha i j).of_le h2le) e (B i) (hΩsub hx)]
    have h2' : ∑ i, ∑ j, (∑ l, α l * fderiv ℝ (fun z ↦ a z i j) x (B l)) *
          Wkp.value k (E2 i j) x =
        ∑ i, ∑ j, fderiv ℝ (fun y ↦ a y i j) x e *
          ⟪W1p.gradient (Wkp.firstOrder k (D j)) x, B i⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hEa i j, ← fderiv_apply_eq_sum_basis e x]
    have h3' : ∑ i, (∑ l, α l * fderiv ℝ (fun y ↦ b y i) x (B l)) *
          Wkp.value k (Wkp.lowerOrder k (D i)) x =
        ∑ i, fderiv ℝ (fun y ↦ b y i) x e * ⟪W1p.gradient u x, B i⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Wkp.value_succ, hDa i, ← fderiv_apply_eq_sum_basis e x]
    rw [h1', h2', h3', h4u, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
  refine ⟨d, G, hd, hdn, hG_n, fun φ ↦ ?_⟩
  rw [energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
    (fun i j ↦ ((ha i j).mono hΩsub).of_le h2le)
    (fun i ↦ ((hb i).mono hΩsub).of_le h1le) ((hc.mono hΩsub).of_le h1le) hu hd hD' hFe φ]
  exact integral_congr_ae (hG_val.mono fun x hx ↦ by dsimp only; rw [← hx])

end DifferentiatedEquation

end EllipticPDE
