/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainAtlas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication

/-!
# Higher-Order Complex Sobolev Spaces and Differential Operators

Higher-order weak directional derivatives, coordinate partial derivatives, weak Laplacians,
weak biharmonic operators, and order-lowering embeddings on `TauCeti.Wkp`, together with the
complex arbitrary-order Sobolev space `ComplexSobolev.WkpComplex μ Ω p k` on an open subset
`Ω` of a finite-dimensional real inner product space `E` with additive Haar measure `μ`.

For `k ≥ 2` or `p ≠ 2`, `TauCeti.Wkp μ Ω p k` is a real Banach space whose norm violates the
parallelogram law; hence `ComplexSobolev.WkpComplex` wraps
`TauCeti.Complexification (TauCeti.Wkp μ Ω p k)` equipped with the Taylor norm, yielding a
complex Banach space (`NormedSpace ℂ`, `CompleteSpace`) and norm-preserving operator lifting.

## Main declarations

* Real `Wkp` operators: `ComplexSobolev.wkpDirectionalDerivL`,
  `ComplexSobolev.hasWeakLineDerivOn_wkpDirectionalDerivL`,
  `ComplexSobolev.eq_wkpDirectionalDerivL_iff`, `ComplexSobolev.wkpDirectionalDerivL_lowerOrder`,
  `ComplexSobolev.norm_wkpDirectionalDerivL_le`, `ComplexSobolev.norm_wkpDirectionalDerivL_two_le`,
  `ComplexSobolev.wkpDirectionalDerivL_ofContDiffOn_ae`, `ComplexSobolev.wkpDirectionalDerivL_comm`,
  `ComplexSobolev.restrictL_wkpDirectionalDerivL`, `ComplexSobolev.wkpCastLEL`,
  `ComplexSobolev.wkpPartialDerivL`, `ComplexSobolev.wkpLaplacianL`,
  `ComplexSobolev.wkpBiharmonicL`, `ComplexSobolev.value_wkpLaplacianL_ae_of_contDiffOn`,
  `ComplexSobolev.value_wkpBiharmonicL_ae_of_contDiffOn`.
* Complex Sobolev spaces and operators: `ComplexSobolev.WkpComplex`,
  `ComplexSobolev.WkpComplex.ofPair`, `ComplexSobolev.WkpComplex.re`,
  `ComplexSobolev.WkpComplex.im`, `ComplexSobolev.WkpComplex.ext_re_im`,
  `ComplexSobolev.WkpComplex.toComplexₗᵢ`, `ComplexSobolev.WkpComplex.reL`,
  `ComplexSobolev.WkpComplex.imL`, `ComplexSobolev.WkpComplex.ofRealL`,
  `ComplexSobolev.WkpComplex.valueL`, `ComplexSobolev.WkpComplex.value`,
  `ComplexSobolev.WkpComplex.valueL_injective`, `ComplexSobolev.WkpComplex.lowerOrderL`,
  `ComplexSobolev.WkpComplex.castLEL`, `ComplexSobolev.WkpComplex.restrictL`,
  `ComplexSobolev.WkpComplex.directionalDerivL`, `ComplexSobolev.WkpComplex.partialDerivL`,
  `ComplexSobolev.WkpComplex.laplacianL`, `ComplexSobolev.WkpComplex.biharmonicL`,
  `ComplexSobolev.WkpComplex.contDiffOnSMulL`.
* Classical lifts, density, and non-vacuity: `ComplexSobolev.WkpComplex.ofContDiffOnOfIsCompact`,
  `ComplexSobolev.WkpComplex.ofComplexTestFunction`,
  `ComplexSobolev.denseRange_restrictL_ofComplexTestFunction_smoothDomain`,
  `ComplexSobolev.exists_nonzero_wkpComplex_of_nonempty`,
  `ComplexSobolev.WkpComplex.instNontrivialBall`.
-/

public section

noncomputable section

namespace ComplexSobolev

open Filter MeasureTheory PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian NNReal Topology

/-! ### Section 1: Higher-Order Weak Directional Derivatives and Order-Lowering Maps -/

section WkpDirectional

private lemma sq_add_sq_mul_le {a b c a₀ b₀ u : ℝ} (hc : 0 ≤ c) (ha : a ≤ c * a₀)
    (hb : b ≤ c * b₀) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hu : 0 ≤ u) (hsq : a₀ ^ 2 + b₀ ^ 2 = u ^ 2)
    {x : ℝ} (hx : x ^ 2 = a ^ 2 + b ^ 2) : x ≤ c * u :=
  le_of_sq_le_sq (by
    calc x ^ 2 = a ^ 2 + b ^ 2 := hx
      _ ≤ (c * a₀) ^ 2 + (c * b₀) ^ 2 :=
        add_le_add (pow_le_pow_left₀ ha0 ha 2) (pow_le_pow_left₀ hb0 hb 2)
      _ = (c * u) ^ 2 := by linear_combination c ^ 2 * hsq) (mul_nonneg hc hu)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def contractL (v : E) :
    (j : ℕ) → TauCeti.IteratedGradient E (j + 1) →L[ℝ] TauCeti.IteratedGradient E j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : E →L[ℝ] E ↦ ContinuousLinearMap.adjoint A v
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractL v j)

private theorem inner_contractL_zero (v : E) (A : E →L[ℝ] E) (h : E) :
    ⟪contractL v 0 A, h⟫_ℝ = ⟪v, A h⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A h v

private theorem norm_contractL_le (v : E) :
    ∀ (j : ℕ) (A : TauCeti.IteratedGradient E (j + 1)), ‖contractL v j A‖ ≤ ‖v‖ * ‖A‖
  | 0, A => (ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint A) v).trans_eq
      (by rw [ContinuousLinearMap.adjoint.norm_map, mul_comm])
  | j + 1, A => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (norm_contractL_le v j))
      (norm_nonneg A))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem norm_compLp_contractL_le_of_op {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace E]
    {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : G →L[ℝ] H) {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ x, ‖L x‖ ≤ c * ‖x‖) (g : Lp G p μ) : ‖L.compLp g‖ ≤ c * ‖g‖ :=
  ((L.compLpL p μ).le_opNorm g).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.norm_compLpL_le _).trans (ContinuousLinearMap.opNorm_le_bound _ hc hL))
    (norm_nonneg g))

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def wkpDirZero (v : E) : TauCeti.Wkp μ Ω p 1 →L[ℝ] TauCeti.Wkp μ Ω p 0 :=
  ((innerSL ℝ v).compLpL p (μ.restrict Ω)).comp (TauCeti.Wkp.iteratedGradientL 0)

private theorem norm_wkpDirZero_le (v : E) (u : TauCeti.Wkp μ Ω p 1) :
    ‖wkpDirZero (μ := μ) (Ω := Ω) (p := p) v u‖ ≤ ‖v‖ * ‖u‖ := by
  rw [wkpDirZero, ContinuousLinearMap.comp_apply, TauCeti.Wkp.iteratedGradientL_apply]
  exact (norm_compLp_contractL_le_of_op (innerSL ℝ v) (norm_nonneg v) (fun x ↦ by
    simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v x)
    (TauCeti.Wkp.iteratedGradient 0 u)).trans (mul_le_mul_of_nonneg_left
      (TauCeti.Wkp.norm_iteratedGradient_le 0 u) (norm_nonneg v))

private theorem hasWeakLineDerivOn_wkpDirZero (v : E) (u : TauCeti.Wkp μ Ω p 1) :
    TauCeti.HasWeakLineDerivOn μ Ω (TauCeti.Wkp.value 1 u)
      (TauCeti.Wkp.value 0 (wkpDirZero (μ := μ) (Ω := Ω) (p := p) v u)) v := by
  rw [TauCeti.Wkp.value_zero]
  refine ((TauCeti.Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v).congr_ae_deriv ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLp (TauCeti.Wkp.iteratedGradient 0 u)] with x hx
  dsimp only [wkpDirZero, ContinuousLinearMap.comp_apply]; rw [TauCeti.Wkp.iteratedGradientL_apply]
  change _ = ((innerSL ℝ v).compLp (TauCeti.Wkp.iteratedGradient 0 u)) x
  rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

private def wkpDirSuccPkg (v : E) : (k : ℕ) → (u : TauCeti.Wkp μ Ω p (k + 2)) →
    { d : TauCeti.Wkp μ Ω p (k + 1) //
      TauCeti.HasWeakLineDerivOn μ Ω (TauCeti.Wkp.value (k + 2) u)
        (TauCeti.Wkp.value (k + 1) d) v ∧
      TauCeti.Wkp.iteratedGradient k d =
        (contractL v k).compLp (TauCeti.Wkp.iteratedGradient (k + 1) u) }
  | 0, u => by
      let u₁ := TauCeti.Wkp.lowerOrder 1 u
      have hd : TauCeti.HasWeakFDerivOn μ Ω
          ((innerSL ℝ v).compLp (TauCeti.Wkp.iteratedGradient 0 u₁))
          (fun x ↦ innerSL ℝ ((contractL v 0).compLp (TauCeti.Wkp.iteratedGradient 1 u) x)) := by
        refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp
          (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [(innerSL ℝ v).coeFn_compLp (TauCeti.Wkp.iteratedGradient 0 u₁)] with x hx
          exact hx.symm
        · filter_upwards [(contractL v 0).coeFn_compLp (TauCeti.Wkp.iteratedGradient 1 u)]
            with x hx
          ext h; rw [hx, innerSL_apply_apply, inner_contractL_zero, ContinuousLinearMap.comp_apply,
            innerSL_apply_apply]
      let d : TauCeti.Wkp μ Ω p 1 := TauCeti.W1p.mk _ _ hd
      have hw : TauCeti.HasWeakLineDerivOn μ Ω (TauCeti.Wkp.value 2 u)
          (TauCeti.Wkp.value 1 d) v := by
        rw [TauCeti.Wkp.value_one d, TauCeti.W1p.value_mk, TauCeti.Wkp.value_succ]
        refine ((TauCeti.Wkp.hasWeakFDerivOn_value u₁).hasWeakLineDerivOn v).congr_ae_deriv ?_
        filter_upwards [(innerSL ℝ v).coeFn_compLp (TauCeti.Wkp.iteratedGradient 0 u₁)] with x hx
        rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
      exact ⟨d, hw, (TauCeti.Wkp.iteratedGradient_zero d).trans (TauCeti.W1p.gradient_mk _ _ hd)⟩
  | k + 1, u => by
      obtain ⟨d, hd, hdk⟩ := wkpDirSuccPkg v k (TauCeti.Wkp.lowerOrder (k + 2) u)
      have hD : TauCeti.HasWeakFDerivOn μ Ω (TauCeti.Wkp.iteratedGradient k d)
          ((contractL v (k + 1)).compLp (TauCeti.Wkp.iteratedGradient (k + 2) u)) := by
        rw [hdk]
        refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
          (contractL v k)).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [(contractL v k).coeFn_compLp
            (TauCeti.Wkp.iteratedGradient (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u))] with x hx
          exact hx.symm
        · filter_upwards [(contractL v (k + 1)).coeFn_compLp
            (TauCeti.Wkp.iteratedGradient (k + 2) u)] with x hx
          rw [hx]; rfl
      exact ⟨TauCeti.Wkp.mk k d _ hD,
        by rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_succ (k + 2) u]; exact hd,
        TauCeti.Wkp.iteratedGradient_mk k d _ hD⟩

private def wkpDirFun (v : E) : (k : ℕ) → TauCeti.Wkp μ Ω p (k + 1) → TauCeti.Wkp μ Ω p k
  | 0, u => wkpDirZero v u
  | k + 1, u => (wkpDirSuccPkg v k u).1

private theorem hasWeakLineDerivOn_wkpDirFun (v : E) :
    ∀ (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 1)),
      TauCeti.HasWeakLineDerivOn μ Ω (TauCeti.Wkp.value (k + 1) u)
        (TauCeti.Wkp.value k (wkpDirFun v k u)) v
  | 0, u => hasWeakLineDerivOn_wkpDirZero v u
  | k + 1, u => (wkpDirSuccPkg v k u).2.1

private theorem lowerOrder_wkpDirFun (v : E) (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 2)) :
    TauCeti.Wkp.lowerOrder k (wkpDirFun (μ := μ) (Ω := Ω) (p := p) v (k + 1) u) =
      wkpDirFun v k (TauCeti.Wkp.lowerOrder (k + 1) u) := by
  refine TauCeti.Wkp.ext k (Lp.ext ?_); rw [← TauCeti.Wkp.value_succ]
  have h2 := hasWeakLineDerivOn_wkpDirFun v k (TauCeti.Wkp.lowerOrder (k + 1) u)
  rw [← TauCeti.Wkp.value_succ] at h2; exact (hasWeakLineDerivOn_wkpDirFun v (k + 1) u).ae_eq h2

private theorem norm_wkpDirFun_le (v : E) :
    ∀ (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 1)),
      ‖wkpDirFun (μ := μ) (Ω := Ω) (p := p) v k u‖ ≤ 2 * ‖v‖ * ‖u‖
  | 0, u => by
      have h0 := norm_wkpDirZero_le (μ := μ) (Ω := Ω) (p := p) v u
      have hv : 0 ≤ ‖v‖ * ‖u‖ := mul_nonneg (norm_nonneg v) (norm_nonneg u)
      change ‖wkpDirZero v u‖ ≤ 2 * ‖v‖ * ‖u‖; linarith
  | 1, u => by
      set d := wkpDirFun (μ := μ) (Ω := Ω) (p := p) v 1 u
      have hgrad : TauCeti.Wkp.iteratedGradient 0 d =
          (contractL v 0).compLp (TauCeti.Wkp.iteratedGradient 1 u) := (wkpDirSuccPkg v 0 u).2.2
      calc ‖d‖ ≤ ‖TauCeti.Wkp.lowerOrder 0 d‖ + ‖TauCeti.Wkp.iteratedGradient 0 d‖ :=
            TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 d
        _ ≤ ‖v‖ * ‖TauCeti.Wkp.lowerOrder 1 u‖ + ‖v‖ * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
            rw [lowerOrder_wkpDirFun v 0 u, hgrad]
            exact add_le_add (norm_wkpDirZero_le v _) (norm_compLp_contractL_le_of_op
              (contractL v 0) (norm_nonneg v) (norm_contractL_le v 0)
              (TauCeti.Wkp.iteratedGradient 1 u))
        _ ≤ ‖v‖ * ‖u‖ + ‖v‖ * ‖u‖ := add_le_add
            (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_lowerOrder_le 1 u) (norm_nonneg v))
            (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_iteratedGradient_le 1 u) (norm_nonneg v))
        _ = 2 * ‖v‖ * ‖u‖ := by ring
  | k + 2, u => by
      set d := wkpDirFun (μ := μ) (Ω := Ω) (p := p) v (k + 2) u
      have h1 := norm_wkpDirFun_le v (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u)
      have h2 : ‖(contractL v (k + 1)).compLp (TauCeti.Wkp.iteratedGradient (k + 2) u)‖ ≤
          2 * ‖v‖ * ‖TauCeti.Wkp.iteratedGradient (k + 2) u‖ := by
        have h := norm_compLp_contractL_le_of_op (contractL v (k + 1)) (norm_nonneg v)
          (norm_contractL_le v (k + 1)) (TauCeti.Wkp.iteratedGradient (k + 2) u)
        nlinarith [norm_nonneg v, norm_nonneg (TauCeti.Wkp.iteratedGradient (k + 2) u)]
      have hgrad : TauCeti.Wkp.iteratedGradient (k + 1) d =
          (contractL v (k + 1)).compLp (TauCeti.Wkp.iteratedGradient (k + 2) u) :=
        (wkpDirSuccPkg v (k + 1) u).2.2
      refine sq_add_sq_mul_le (by positivity) h1 h2 (norm_nonneg _) (norm_nonneg _) (norm_nonneg u)
        (TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ
          (k + 1) u).symm ?_
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k d,
        lowerOrder_wkpDirFun v (k + 1) u, hgrad]

/-- Continuous `ℝ`-linear weak directional derivative `∂_v : W^{k+1,p}(Ω, μ) →L[ℝ] W^{k,p}(Ω, μ)`
along `v : E`. -/
def wkpDirectionalDerivL (v : E) (k : ℕ) : TauCeti.Wkp μ Ω p (k + 1) →L[ℝ] TauCeti.Wkp μ Ω p k :=
  LinearMap.mkContinuous
    { toFun := wkpDirFun v k
      map_add' := fun u₁ u₂ ↦ TauCeti.Wkp.ext k (Lp.ext (by
        have hae : (TauCeti.Wkp.value (k + 1) (u₁ + u₂) : E → ℝ) =ᵐ[μ.restrict Ω]
            (TauCeti.Wkp.value (k + 1) u₁ : E → ℝ) + (TauCeti.Wkp.value (k + 1) u₂ : E → ℝ) := by
          rw [TauCeti.Wkp.value_add]; exact Lp.coeFn_add _ _
        have hae' : (TauCeti.Wkp.value k (wkpDirFun v k u₁ + wkpDirFun v k u₂) : E → ℝ)
            =ᵐ[μ.restrict Ω] (TauCeti.Wkp.value k (wkpDirFun v k u₁) : E → ℝ) +
              (TauCeti.Wkp.value k (wkpDirFun v k u₂) : E → ℝ) := by
          rw [TauCeti.Wkp.value_add]; exact Lp.coeFn_add _ _
        exact ((hasWeakLineDerivOn_wkpDirFun v k (u₁ + u₂)).ae_eq
          (((hasWeakLineDerivOn_wkpDirFun v k u₁).add
            (hasWeakLineDerivOn_wkpDirFun v k u₂)).congr_ae hae.symm)).trans hae'.symm))
      map_smul' := fun c u ↦ TauCeti.Wkp.ext k (Lp.ext (by
        have hae : (TauCeti.Wkp.value (k + 1) (c • u) : E → ℝ) =ᵐ[μ.restrict Ω]
            c • (TauCeti.Wkp.value (k + 1) u : E → ℝ) := by
          rw [TauCeti.Wkp.value_smul]; exact Lp.coeFn_smul _ _
        have hae' : (TauCeti.Wkp.value k (c • wkpDirFun v k u) : E → ℝ) =ᵐ[μ.restrict Ω]
            c • (TauCeti.Wkp.value k (wkpDirFun v k u) : E → ℝ) := by
          rw [TauCeti.Wkp.value_smul]; exact Lp.coeFn_smul _ _
        exact ((hasWeakLineDerivOn_wkpDirFun v k (c • u)).ae_eq
          (((hasWeakLineDerivOn_wkpDirFun v k u).const_smul c).congr_ae
            hae.symm)).trans hae'.symm)) }
    (2 * ‖v‖) (norm_wkpDirFun_le v k)

/-- The `Lᵖ` value of `wkpDirectionalDerivL v k u` is the weak directional derivative of
`Wkp.value (k + 1) u` along `v`. -/
theorem hasWeakLineDerivOn_wkpDirectionalDerivL (v : E) (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 1)) :
    TauCeti.HasWeakLineDerivOn μ Ω (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value k (wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k u)) v :=
  hasWeakLineDerivOn_wkpDirFun v k u

/-- Uniqueness characterization of `wkpDirectionalDerivL`. -/
theorem eq_wkpDirectionalDerivL_iff {v : E} {k : ℕ} {u : TauCeti.Wkp μ Ω p (k + 1)}
    {w : TauCeti.Wkp μ Ω p k} :
    w = wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k u ↔
      TauCeti.HasWeakLineDerivOn μ Ω (TauCeti.Wkp.value (k + 1) u) (TauCeti.Wkp.value k w) v :=
  ⟨fun h ↦ h ▸ hasWeakLineDerivOn_wkpDirectionalDerivL v k u,
    fun h ↦ TauCeti.Wkp.ext k (Lp.ext (h.ae_eq (hasWeakLineDerivOn_wkpDirectionalDerivL v k u)))⟩

/-- Weak directional differentiation commutes with `TauCeti.Wkp.lowerOrder`. -/
theorem wkpDirectionalDerivL_lowerOrder (v : E) (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 2)) :
    wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k (TauCeti.Wkp.lowerOrder (k + 1) u) =
      TauCeti.Wkp.lowerOrder k (wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v (k + 1) u) :=
  (lowerOrder_wkpDirFun v k u).symm

/-- Operator norm bound for `wkpDirectionalDerivL` at arbitrary exponent `1 ≤ p ≤ ∞`. -/
theorem norm_wkpDirectionalDerivL_le (v : E) (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 1)) :
    ‖wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k u‖ ≤ 2 * ‖v‖ * ‖u‖ :=
  norm_wkpDirFun_le v k u

/-- Sharp unit-constant operator norm bound for `wkpDirectionalDerivL` when `p = 2`. -/
theorem norm_wkpDirectionalDerivL_two_le (v : E) :
    ∀ (k : ℕ) (u : TauCeti.Wkp μ Ω 2 (k + 1)),
      ‖wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := 2) v k u‖ ≤ ‖v‖ * ‖u‖
  | 0, u => norm_wkpDirZero_le v u
  | k + 1, u => by
      set d := wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := 2) v (k + 1) u
      have h1 := norm_wkpDirectionalDerivL_two_le v k (TauCeti.Wkp.lowerOrder (k + 1) u)
      have h2 := norm_compLp_contractL_le_of_op (contractL v k) (norm_nonneg v)
        (norm_contractL_le v k) (TauCeti.Wkp.iteratedGradient (k + 1) u)
      have hgrad : TauCeti.Wkp.iteratedGradient k d =
          (contractL v k).compLp (TauCeti.Wkp.iteratedGradient (k + 1) u) :=
        (wkpDirSuccPkg v k u).2.2
      refine sq_add_sq_mul_le (norm_nonneg v) h1 h2 (norm_nonneg _) (norm_nonneg _) (norm_nonneg u)
        (TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) u).symm ?_
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k d,
        ← wkpDirectionalDerivL_lowerOrder v k u, hgrad]

/-- On `C¹` representatives, `wkpDirectionalDerivL` agrees a.e. with `fderiv ℝ f · v`. -/
theorem wkpDirectionalDerivL_ofContDiffOn_ae (v : E) (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 1))
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hu : (TauCeti.Wkp.value (k + 1) u : E → ℝ) =ᵐ[μ.restrict Ω] f) :
    (TauCeti.Wkp.value k
      (wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k u) : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ fderiv ℝ f x v :=
  ((hasWeakLineDerivOn_wkpDirectionalDerivL v k u).congr_ae hu).ae_eq
    ((TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
        Ω.isOpen.measurableSet)
      fun x hx ↦
        (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasWeakLineDerivOn v)

/-- Symmetry of iterated weak directional derivatives: `∂_v ∂_w u = ∂_w ∂_v u` on `W^{k+2,p}`. -/
theorem wkpDirectionalDerivL_comm (v w : E) (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 2)) :
    wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k (wkpDirectionalDerivL w (k + 1) u) =
      wkpDirectionalDerivL w k (wkpDirectionalDerivL v (k + 1) u) := by
  rw [eq_wkpDirectionalDerivL_iff]
  exact (hasWeakLineDerivOn_wkpDirectionalDerivL w (k + 1) u).comm
    (hasWeakLineDerivOn_wkpDirectionalDerivL v k (wkpDirectionalDerivL w (k + 1) u))
    (hasWeakLineDerivOn_wkpDirectionalDerivL v (k + 1) u)

/-- Weak directional differentiation commutes with domain restriction. -/
theorem restrictL_wkpDirectionalDerivL {U : Opens E} (hU : U ≤ Ω) (v : E) (k : ℕ)
    (u : TauCeti.Wkp μ Ω p (k + 1)) :
    TauCeti.Wkp.restrictL hU k (wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k u) =
      wkpDirectionalDerivL v k (TauCeti.Wkp.restrictL hU (k + 1) u) := by
  rw [eq_wkpDirectionalDerivL_iff]
  exact (((hasWeakLineDerivOn_wkpDirectionalDerivL v k u).mono hU).congr_ae
    (TauCeti.Wkp.value_restrictL_ae hU (k + 1) u).symm).congr_ae_deriv
    (TauCeti.Wkp.value_restrictL_ae hU k _).symm

end WkpDirectional

section WkpCastLE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def wkpCastEqL {a b : ℕ} (h : a = b) : TauCeti.Wkp μ Ω p a →L[ℝ] TauCeti.Wkp μ Ω p b :=
  h ▸ ContinuousLinearMap.id ℝ (TauCeti.Wkp μ Ω p a)

/-- Order-lowering embedding `W^{m,p}(Ω, μ) →L[ℝ] W^{k,p}(Ω, μ)` for `k ≤ m`. -/
def wkpCastLEL : ∀ {k m : ℕ}, k ≤ m → (TauCeti.Wkp μ Ω p m →L[ℝ] TauCeti.Wkp μ Ω p k)
  | _, 0, hkm => wkpCastEqL (Nat.le_zero.mp hkm).symm
  | k, m + 1, hkm =>
      if h : k = m + 1 then wkpCastEqL h.symm
      else (wkpCastLEL (Nat.le_of_lt_succ (lt_of_le_of_ne hkm h))).comp
        (TauCeti.Wkp.lowerOrderL m)

@[simp] theorem wkpCastLEL_refl (k : ℕ) :
    wkpCastLEL (μ := μ) (Ω := Ω) (p := p) (le_refl k) = ContinuousLinearMap.id ℝ _ := by
  cases k <;> simp [wkpCastLEL, wkpCastEqL]

theorem wkpCastLEL_succ {k m : ℕ} (hkm : k ≤ m) :
    wkpCastLEL (μ := μ) (Ω := Ω) (p := p) (Nat.le_succ_of_le hkm) =
      (wkpCastLEL hkm).comp (TauCeti.Wkp.lowerOrderL m) := by
  conv_lhs => unfold wkpCastLEL
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

theorem wkpCastLEL_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (wkpCastLEL (μ := μ) (Ω := Ω) (p := p) hkl).comp (wkpCastLEL hlm) =
      wkpCastLEL (hkl.trans hlm) := by
  induction m with
  | zero =>
      obtain rfl := Nat.le_zero.mp hlm; obtain rfl := Nat.le_zero.mp hkl; simp [wkpCastLEL_refl]
  | succ m ih =>
      by_cases h : l = m + 1
      · subst h; rw [wkpCastLEL_refl, ContinuousLinearMap.comp_id]
      · have hlm' : l ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hlm h)
        rw [wkpCastLEL_succ hlm', wkpCastLEL_succ (hkl.trans hlm'),
          ← ContinuousLinearMap.comp_assoc, ih hlm']

theorem norm_wkpCastLEL_le : ∀ {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp μ Ω p m),
    ‖wkpCastLEL (μ := μ) (Ω := Ω) (p := p) hkm u‖ ≤ ‖u‖
  | _, 0, hkm, u => by obtain rfl := Nat.le_zero.mp hkm; simp [wkpCastLEL_refl]
  | k, m + 1, hkm, u => by
      by_cases h : k = m + 1
      · subst h; simp [wkpCastLEL_refl]
      · have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)
        rw [wkpCastLEL_succ hkm', ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply]
        exact (norm_wkpCastLEL_le hkm' _).trans (TauCeti.Wkp.norm_lowerOrder_le m u)

theorem value_wkpCastLEL : ∀ {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp μ Ω p m),
    TauCeti.Wkp.value k (wkpCastLEL (μ := μ) (Ω := Ω) (p := p) hkm u) = TauCeti.Wkp.value m u
  | _, 0, hkm, u => by obtain rfl := Nat.le_zero.mp hkm; simp [wkpCastLEL_refl]
  | k, m + 1, hkm, u => by
      by_cases h : k = m + 1
      · subst h; simp [wkpCastLEL_refl]
      · have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm h)
        rw [wkpCastLEL_succ hkm', ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply,
          value_wkpCastLEL hkm', TauCeti.Wkp.value_succ]

end WkpCastLE

section EuclideanWkpOperators

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Weak `j`-th coordinate partial derivative `∂_j : W^{k+1,p}(Ω, μ) →L[ℝ] W^{k,p}(Ω, μ)`. -/
def wkpPartialDerivL (j : Fin d) (k : ℕ) : TauCeti.Wkp μ Ω p (k + 1) →L[ℝ] TauCeti.Wkp μ Ω p k :=
  wkpDirectionalDerivL (EuclideanSpace.single j (1 : ℝ)) k

/-- Weak Laplacian `Δ = ∑_j ∂_j² : W^{k+2,p}(Ω, μ) →L[ℝ] W^{k,p}(Ω, μ)`. -/
def wkpLaplacianL (k : ℕ) : TauCeti.Wkp μ Ω p (k + 2) →L[ℝ] TauCeti.Wkp μ Ω p k :=
  ∑ j : Fin d, (wkpPartialDerivL j k).comp (wkpPartialDerivL j (k + 1))

/-- Weak biharmonic operator `Δ² = Δ ∘ Δ : W^{k+4,p}(Ω, μ) →L[ℝ] W^{k,p}(Ω, μ)`. -/
def wkpBiharmonicL (k : ℕ) : TauCeti.Wkp μ Ω p (k + 4) →L[ℝ] TauCeti.Wkp μ Ω p k :=
  (wkpLaplacianL k).comp (wkpLaplacianL (k + 2))

theorem wkpPartialDerivL_def (j : Fin d) (k : ℕ) :
    wkpPartialDerivL (μ := μ) (Ω := Ω) (p := p) j k =
      wkpDirectionalDerivL (EuclideanSpace.single j (1 : ℝ)) k := by rfl

theorem wkpLaplacianL_def (k : ℕ) : wkpLaplacianL (μ := μ) (Ω := Ω) (p := p) k =
    ∑ j : Fin d, (wkpPartialDerivL j k).comp (wkpPartialDerivL j (k + 1)) := by rfl

theorem wkpBiharmonicL_def (k : ℕ) : wkpBiharmonicL (μ := μ) (Ω := Ω) (p := p) k =
    (wkpLaplacianL k).comp (wkpLaplacianL (k + 2)) := by rfl

/-- On `C¹` representatives, `wkpPartialDerivL` agrees a.e. with
`PaperLib.Analysis.PDE.partialDeriv`. -/
theorem value_wkpPartialDerivL_ae_of_contDiffOn (j : Fin d) (k : ℕ)
    (u : TauCeti.Wkp μ Ω p (k + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hu : (TauCeti.Wkp.value (k + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω] f) :
    (TauCeti.Wkp.value k (wkpPartialDerivL j k u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω]
      PaperLib.Analysis.PDE.partialDeriv j f :=
  wkpDirectionalDerivL_ofContDiffOn_ae (EuclideanSpace.single j (1 : ℝ)) k u hf hu

/-- The Laplacian `Δ f` of a `C^{m+2}` function on an open set `U` is `C^m` on `U`. -/
theorem contDiffOn_laplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (m + 2) f U) : ContDiffOn ℝ m (Δ f) U :=
  (ContDiffOn.sum fun j _ ↦
    ContDiffOn.partialDeriv (ContDiffOn.partialDeriv hf hU (m := (m + 1 : ℕ)) (by norm_cast) j)
      hU (m := m) (by norm_cast) j).congr fun _ hx ↦
    PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
      ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))

/-- On `C²` representatives, `wkpLaplacianL` agrees a.e. with Mathlib's `Δ f`. -/
theorem value_wkpLaplacianL_ae_of_contDiffOn (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (hu : (TauCeti.Wkp.value (k + 2) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω] f) :
    (TauCeti.Wkp.value k (wkpLaplacianL k u) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω] Δ f := by
  have h2 (j : Fin d) := value_wkpPartialDerivL_ae_of_contDiffOn j k (wkpPartialDerivL j (k + 1) u)
    (ContDiffOn.partialDeriv hf Ω.isOpen (by norm_num) j)
    (value_wkpPartialDerivL_ae_of_contDiffOn j (k + 1) u (hf.of_le (by norm_num)) hu)
  have hsum : TauCeti.Wkp.value k (wkpLaplacianL k u) =
      ∑ j : Fin d, TauCeti.Wkp.value k (wkpPartialDerivL j k (wkpPartialDerivL j (k + 1) u)) := by
    rw [wkpLaplacianL_def, sum_apply, ← TauCeti.Wkp.valueL_apply, map_sum]
    simp only [TauCeti.Wkp.valueL_apply, ContinuousLinearMap.comp_apply]
  rw [hsum]
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin d ↦
      TauCeti.Wkp.value k (wkpPartialDerivL j k (wkpPartialDerivL j (k + 1) u))),
    ae_all_iff.mpr h2] with x hxΩ hxsum hx2
  have hlap := PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
    (hf.contDiffAt (Ω.isOpen.mem_nhds hxΩ))
  rw [hxsum, Finset.sum_congr rfl fun j _ ↦ hx2 j, ← hlap]

/-- On `C⁴` representatives, `wkpBiharmonicL` agrees a.e. with
`PaperLib.Analysis.PDE.biharmonic f`. -/
theorem value_wkpBiharmonicL_ae_of_contDiffOn (k : ℕ) (u : TauCeti.Wkp μ Ω p (k + 4))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 4 f Ω)
    (hu : (TauCeti.Wkp.value (k + 4) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω] f) :
    (TauCeti.Wkp.value k (wkpBiharmonicL k u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω]
      PaperLib.Analysis.PDE.biharmonic f := by
  have hΔ := value_wkpLaplacianL_ae_of_contDiffOn (k + 2) u (hf.of_le (by norm_num)) hu
  have hf4 : ContDiffOn ℝ ((2 : ℕ) + 2) f Ω := by norm_num at hf ⊢; exact hf
  rw [wkpBiharmonicL_def, ContinuousLinearMap.comp_apply]
  exact value_wkpLaplacianL_ae_of_contDiffOn k (wkpLaplacianL (k + 2) u)
    (contDiffOn_laplacian Ω.isOpen hf4) hΔ

end EuclideanWkpOperators

/-! ### Section 2: The Complex Sobolev Space `WkpComplex` -/

section WkpComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The complex arbitrary-order Sobolev space `W^{k,p}(Ω, μ; ℂ)`, constructed as the
Taylor-norm Banach complexification `TauCeti.Complexification (TauCeti.Wkp μ Ω p k)`. -/
@[ext]
structure WkpComplex (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) where
  /-- The underlying element of `TauCeti.Complexification (TauCeti.Wkp μ Ω p k)`. -/
  toComplex : TauCeti.Complexification (TauCeti.Wkp μ Ω p k)

namespace WkpComplex

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

section Instances

instance instZero : Zero (WkpComplex μ Ω p k) := ⟨⟨0⟩⟩

instance instAdd : Add (WkpComplex μ Ω p k) := ⟨fun u v ↦ ⟨u.toComplex + v.toComplex⟩⟩

instance instNeg : Neg (WkpComplex μ Ω p k) := ⟨fun u ↦ ⟨-u.toComplex⟩⟩

instance instSub : Sub (WkpComplex μ Ω p k) := ⟨fun u v ↦ ⟨u.toComplex - v.toComplex⟩⟩

instance instSMulNat : SMul ℕ (WkpComplex μ Ω p k) := ⟨fun n u ↦ ⟨n • u.toComplex⟩⟩

instance instSMulInt : SMul ℤ (WkpComplex μ Ω p k) := ⟨fun n u ↦ ⟨n • u.toComplex⟩⟩

instance instSMulComplex : SMul ℂ (WkpComplex μ Ω p k) := ⟨fun c u ↦ ⟨c • u.toComplex⟩⟩

instance instNorm : Norm (WkpComplex μ Ω p k) := ⟨fun u ↦ ‖u.toComplex‖⟩

instance instAddCommGroup : AddCommGroup (WkpComplex μ Ω p k) :=
  Function.Injective.addCommGroup toComplex (fun _ _ h ↦ WkpComplex.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplex : Module ℂ (WkpComplex μ Ω p k) :=
  Function.Injective.module ℂ
    ({ toFun := toComplex, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      WkpComplex μ Ω p k →+ TauCeti.Complexification (TauCeti.Wkp μ Ω p k))
    (fun _ _ h ↦ WkpComplex.ext h) fun _ _ ↦ rfl

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (WkpComplex μ Ω p k) :=
  SeminormedAddCommGroup.ofCore
    ({ norm_nonneg := fun u ↦ norm_nonneg u.toComplex
       norm_smul := fun (c : ℂ) u ↦ norm_smul c u.toComplex
       norm_triangle := fun u v ↦ norm_add_le u.toComplex v.toComplex } :
      SeminormedSpace.Core ℂ (WkpComplex μ Ω p k))

instance instNormedAddCommGroup : NormedAddCommGroup (WkpComplex μ Ω p k) where
  eq_of_dist_eq_zero {u v} h := by
    rw [dist_eq_norm] at h
    change ‖u.toComplex - v.toComplex‖ = 0 at h
    exact WkpComplex.ext (sub_eq_zero.mp (norm_eq_zero.mp h))

instance instNormedSpaceComplex : NormedSpace ℂ (WkpComplex μ Ω p k) where
  norm_smul_le c u := by
    change ‖c • u.toComplex‖ ≤ ‖c‖ * ‖u.toComplex‖; exact norm_smul_le c u.toComplex

end Instances

/-- Construct an element of `W^{k,p}(Ω, μ; ℂ)` from its real and imaginary parts. -/
def ofPair (uRe uIm : TauCeti.Wkp μ Ω p k) : WkpComplex μ Ω p k := ⟨⟨uRe, uIm⟩⟩

/-- Real part of an element of `W^{k,p}(Ω, μ; ℂ)`. -/
def re (u : WkpComplex μ Ω p k) : TauCeti.Wkp μ Ω p k := u.toComplex.re

/-- Imaginary part of an element of `W^{k,p}(Ω, μ; ℂ)`. -/
def im (u : WkpComplex μ Ω p k) : TauCeti.Wkp μ Ω p k := u.toComplex.im

theorem ofPair_def (uRe uIm : TauCeti.Wkp μ Ω p k) : ofPair uRe uIm = ⟨⟨uRe, uIm⟩⟩ := by rfl

theorem re_def (u : WkpComplex μ Ω p k) : u.re = u.toComplex.re := by rfl

theorem im_def (u : WkpComplex μ Ω p k) : u.im = u.toComplex.im := by rfl

@[simp, grind =] theorem re_ofPair (uRe uIm : TauCeti.Wkp μ Ω p k) :
    (ofPair uRe uIm).re = uRe := by rfl

@[simp, grind =] theorem im_ofPair (uRe uIm : TauCeti.Wkp μ Ω p k) :
    (ofPair uRe uIm).im = uIm := by rfl

@[simp, grind =] theorem ofPair_re_im (u : WkpComplex μ Ω p k) : ofPair u.re u.im = u := by rfl

@[ext] theorem ext_re_im {u v : WkpComplex μ Ω p k} (hre : u.re = v.re) (him : u.im = v.im) :
    u = v := WkpComplex.ext (TauCeti.Complexification.ext hre him)

/-- The underlying `ℂ`-linear isometric equivalence onto `TauCeti.Complexification`. -/
def toComplexₗᵢ : WkpComplex μ Ω p k ≃ₗᵢ[ℂ] TauCeti.Complexification (TauCeti.Wkp μ Ω p k) where
  toFun := toComplex; invFun := fun z ↦ ⟨z⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace (WkpComplex μ Ω p k) :=
  toComplexₗᵢ.toIsometryEquiv.completeSpace

@[simp] theorem re_zero : (0 : WkpComplex μ Ω p k).re = 0 := by rfl

@[simp] theorem im_zero : (0 : WkpComplex μ Ω p k).im = 0 := by rfl

@[simp] theorem re_add (u v : WkpComplex μ Ω p k) : (u + v).re = u.re + v.re := by rfl

@[simp] theorem im_add (u v : WkpComplex μ Ω p k) : (u + v).im = u.im + v.im := by rfl

@[simp] theorem re_sub (u v : WkpComplex μ Ω p k) : (u - v).re = u.re - v.re := by rfl

@[simp] theorem im_sub (u v : WkpComplex μ Ω p k) : (u - v).im = u.im - v.im := by rfl

@[simp] theorem re_neg (u : WkpComplex μ Ω p k) : (-u).re = -u.re := by rfl

@[simp] theorem im_neg (u : WkpComplex μ Ω p k) : (-u).im = -u.im := by rfl

@[simp] theorem re_smul (c : ℂ) (u : WkpComplex μ Ω p k) :
    (c • u).re = c.re • u.re - c.im • u.im := by rfl

@[simp] theorem im_smul (c : ℂ) (u : WkpComplex μ Ω p k) :
    (c • u).im = c.im • u.re + c.re • u.im := by rfl

@[simp] theorem re_real_smul (r : ℝ) (u : WkpComplex μ Ω p k) : (r • u).re = r • u.re := by
  rw [re_def, re_def]; exact TauCeti.Complexification.real_smul_re r u.toComplex

@[simp] theorem im_real_smul (r : ℝ) (u : WkpComplex μ Ω p k) : (r • u).im = r • u.im := by
  rw [im_def, im_def]; exact TauCeti.Complexification.real_smul_im r u.toComplex

theorem norm_toComplex (u : WkpComplex μ Ω p k) : ‖u‖ = ‖u.toComplex‖ := by rfl

theorem norm_re_le (u : WkpComplex μ Ω p k) : ‖u.re‖ ≤ ‖u‖ :=
  TauCeti.Complexification.norm_re_le u.toComplex

theorem norm_im_le (u : WkpComplex μ Ω p k) : ‖u.im‖ ≤ ‖u‖ :=
  TauCeti.Complexification.norm_im_le u.toComplex

theorem norm_le_norm_re_add_norm_im (u : WkpComplex μ Ω p k) : ‖u‖ ≤ ‖u.re‖ + ‖u.im‖ :=
  TauCeti.Complexification.norm_le_norm_re_add_norm_im u.toComplex

/-- Real-part projection `WkpComplex μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k`. -/
def reL (k : ℕ) : WkpComplex μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k :=
  (TauCeti.Complexification.reCLM _).comp
    ((toComplexₗᵢ (k := k)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

/-- Imaginary-part projection `WkpComplex μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k`. -/
def imL (k : ℕ) : WkpComplex μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k :=
  (TauCeti.Complexification.imCLM _).comp
    ((toComplexₗᵢ (k := k)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

/-- Real inclusion `TauCeti.Wkp μ Ω p k →L[ℝ] WkpComplex μ Ω p k`. -/
def ofRealL (k : ℕ) : TauCeti.Wkp μ Ω p k →L[ℝ] WkpComplex μ Ω p k :=
  ((toComplexₗᵢ (k := k)).symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    (TauCeti.Complexification.ofRealLI _).toContinuousLinearMap

@[simp, grind =] theorem reL_apply (k : ℕ) (u : WkpComplex μ Ω p k) : reL k u = u.re := by
  simp [reL, re_def, toComplexₗᵢ]

@[simp, grind =] theorem imL_apply (k : ℕ) (u : WkpComplex μ Ω p k) : imL k u = u.im := by
  simp [imL, im_def, toComplexₗᵢ]

@[simp, grind =] theorem ofRealL_apply (k : ℕ) (w : TauCeti.Wkp μ Ω p k) :
    ofRealL k w = ofPair w 0 := by
  have hre : (ofRealL (μ := μ) (Ω := Ω) (p := p) k w).re =
      (TauCeti.Complexification.ofRealLI _ w).re := rfl
  have him : (ofRealL (μ := μ) (Ω := Ω) (p := p) k w).im =
      (TauCeti.Complexification.ofRealLI _ w).im := rfl
  refine ext_re_im ?_ ?_
  · rw [hre, TauCeti.Complexification.ofRealLI_apply, TauCeti.Complexification.ofReal_re,
      re_ofPair]
  · rw [him, TauCeti.Complexification.ofRealLI_apply, TauCeti.Complexification.ofReal_im,
      im_ofPair]

theorem tendsto_iff_re_im {ι : Type*} {l : Filter ι} {v : ι → WkpComplex μ Ω p k}
    {u : WkpComplex μ Ω p k} :
    Tendsto v l (𝓝 u) ↔
      Tendsto (fun i ↦ (v i).re) l (𝓝 u.re) ∧ Tendsto (fun i ↦ (v i).im) l (𝓝 u.im) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, reL_apply] using
      ((reL (μ := μ) (Ω := Ω) (p := p) k).continuous.tendsto u).comp h
  · simpa only [Function.comp_def, imL_apply] using
      ((imL (μ := μ) (Ω := Ω) (p := p) k).continuous.tendsto u).comp h
  · rw [tendsto_iff_norm_sub_tendsto_zero] at hre him ⊢
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ (norm_le_norm_re_add_norm_im (v i - u)).trans_eq (by rw [re_sub, im_sub]))
      (by simpa using hre.add him)

section ValueMap

private def valueRealL (k : ℕ) : WkpComplex μ Ω p k →L[ℝ] Lp ℂ p (μ.restrict Ω) :=
  ((Complex.ofRealCLM.compLpL p (μ.restrict Ω)).comp ((TauCeti.Wkp.valueL k).comp (reL k))) +
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL p (μ.restrict Ω)).comp
      ((TauCeti.Wkp.valueL k).comp (imL k)))

private lemma valueRealL_apply_ae (k : ℕ) (u : WkpComplex μ Ω p k) :
    ∀ᵐ x ∂μ.restrict Ω, valueRealL k u x =
      (TauCeti.Wkp.value k u.re x : ℂ) + Complex.I * (TauCeti.Wkp.value k u.im x : ℂ) := by
  have h1 : valueRealL k u = Complex.ofRealCLM.compLpL p (μ.restrict Ω) (TauCeti.Wkp.value k u.re) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL p (μ.restrict Ω)
        (TauCeti.Wkp.value k u.im) := by
    simp only [valueRealL, add_apply, ContinuousLinearMap.comp_apply, reL_apply, imL_apply,
      TauCeti.Wkp.valueL_apply]
  rw [h1]
  filter_upwards [Lp.coeFn_add
      (Complex.ofRealCLM.compLpL p (μ.restrict Ω) (TauCeti.Wkp.value k u.re))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL p (μ.restrict Ω)
        (TauCeti.Wkp.value k u.im)),
    Complex.ofRealCLM.coeFn_compLpL (TauCeti.Wkp.value k u.re),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := p) (μ := μ.restrict Ω)
      (TauCeti.Wkp.value k u.im)] with x hadd hre him
  rw [hadd, Pi.add_apply, hre, him]; simp [Complex.real_smul, mul_comm]

/-- Continuous `ℂ`-linear value embedding `W^{k,p}(Ω, μ; ℂ) →L[ℂ] Lᵖ(Ω, μ; ℂ)`. -/
def valueL (k : ℕ) : WkpComplex μ Ω p k →L[ℂ] Lp ℂ p (μ.restrict Ω) where
  toFun := valueRealL k
  map_add' := (valueRealL k).map_add
  map_smul' c u := by
    apply Lp.ext
    have hre1 : (TauCeti.Wkp.value k (c • u).re : E → ℝ) =ᵐ[μ.restrict Ω]
        fun x ↦ c.re * TauCeti.Wkp.value k u.re x - c.im * TauCeti.Wkp.value k u.im x := by
      rw [re_smul, ← TauCeti.Wkp.valueL_apply, map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (c.re • TauCeti.Wkp.valueL k u.re)
          (c.im • TauCeti.Wkp.valueL k u.im),
        Lp.coeFn_smul c.re (TauCeti.Wkp.valueL k u.re),
        Lp.coeFn_smul c.im (TauCeti.Wkp.valueL k u.im)] with x hsub hs1 hs2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
    have him1 : (TauCeti.Wkp.value k (c • u).im : E → ℝ) =ᵐ[μ.restrict Ω]
        fun x ↦ c.im * TauCeti.Wkp.value k u.re x + c.re * TauCeti.Wkp.value k u.im x := by
      rw [im_smul, ← TauCeti.Wkp.valueL_apply, map_add, map_smul, map_smul]
      filter_upwards [Lp.coeFn_add (c.im • TauCeti.Wkp.valueL k u.re)
          (c.re • TauCeti.Wkp.valueL k u.im),
        Lp.coeFn_smul c.im (TauCeti.Wkp.valueL k u.re),
        Lp.coeFn_smul c.re (TauCeti.Wkp.valueL k u.im)] with x hadd hs3 hs4
      rw [hadd, Pi.add_apply, hs3, hs4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
    filter_upwards [valueRealL_apply_ae k (c • u), Lp.coeFn_smul c (valueRealL k u),
      valueRealL_apply_ae k u, hre1, him1] with x hcu hsm hu hr hi
    change valueRealL k (c • u) x = (c • valueRealL k u) x
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    apply Complex.ext
    · simp
    · simp; ring
  cont := (valueRealL k).continuous

/-- Underlying `Lᵖ(Ω, μ; ℂ)` function of `u ∈ W^{k,p}(Ω, μ; ℂ)`. -/
def value (k : ℕ) (u : WkpComplex μ Ω p k) : Lp ℂ p (μ.restrict Ω) := valueL k u

@[simp, grind =] theorem valueL_apply (k : ℕ) (u : WkpComplex μ Ω p k) :
    valueL k u = value k u := by rfl

theorem value_apply_ae (k : ℕ) (u : WkpComplex μ Ω p k) :
    ∀ᵐ x ∂μ.restrict Ω, value k u x =
      (TauCeti.Wkp.value k u.re x : ℂ) + Complex.I * (TauCeti.Wkp.value k u.im x : ℂ) :=
  valueRealL_apply_ae k u

theorem re_value_apply_ae (k : ℕ) (u : WkpComplex μ Ω p k) :
    ∀ᵐ x ∂μ.restrict Ω, (value k u x).re = TauCeti.Wkp.value k u.re x := by
  filter_upwards [value_apply_ae k u] with x hx; rw [hx]; simp

theorem im_value_apply_ae (k : ℕ) (u : WkpComplex μ Ω p k) :
    ∀ᵐ x ∂μ.restrict Ω, (value k u x).im = TauCeti.Wkp.value k u.im x := by
  filter_upwards [value_apply_ae k u] with x hx; rw [hx]; simp

/-- The value map `WkpComplex.valueL k` is injective at every order `k`. -/
theorem valueL_injective (k : ℕ) : Function.Injective (valueL (μ := μ) (Ω := Ω) (p := p) k) := by
  intro u v huv
  have hae : ⇑(value k u) =ᵐ[μ.restrict Ω] ⇑(value k v) := Lp.ext_iff.mp huv
  refine ext_re_im (TauCeti.Wkp.ext k (Lp.ext ?_)) (TauCeti.Wkp.ext k (Lp.ext ?_))
  · filter_upwards [re_value_apply_ae k u, re_value_apply_ae k v, hae] with x hu hv heq
    rw [← hu, ← hv, heq]
  · filter_upwards [im_value_apply_ae k u, im_value_apply_ae k v, hae] with x hu hv heq
    rw [← hu, ← hv, heq]

theorem ext_value (k : ℕ) {u v : WkpComplex μ Ω p k} (h : value k u = value k v) : u = v :=
  valueL_injective k h

end ValueMap

/-! ### Section 3: Complex Lowering, Restriction, Differential, and Multiplier Operators -/

private def liftComplexOp {Ω₁ Ω₂ : Opens E} {k₁ k₂ : ℕ}
    (T : TauCeti.Wkp μ Ω₁ p k₁ →L[ℝ] TauCeti.Wkp μ Ω₂ p k₂) :
    WkpComplex μ Ω₁ p k₁ →L[ℂ] WkpComplex μ Ω₂ p k₂ :=
  let e₂ := (toComplexₗᵢ (μ := μ) (Ω := Ω₂) (p := p) (k := k₂)).symm.toLinearIsometry
  let e₁ := (toComplexₗᵢ (μ := μ) (Ω := Ω₁) (p := p) (k := k₁)).toLinearIsometry
  (e₂.toContinuousLinearMap.comp T.complexify).comp e₁.toContinuousLinearMap

private lemma liftComplexOp_re {Ω₁ Ω₂ : Opens E} {k₁ k₂ : ℕ}
    (T : TauCeti.Wkp μ Ω₁ p k₁ →L[ℝ] TauCeti.Wkp μ Ω₂ p k₂) (u : WkpComplex μ Ω₁ p k₁) :
    (liftComplexOp T u).re = T u.re :=
  ContinuousLinearMap.complexify_apply_re T u.toComplex

private lemma liftComplexOp_im {Ω₁ Ω₂ : Opens E} {k₁ k₂ : ℕ}
    (T : TauCeti.Wkp μ Ω₁ p k₁ →L[ℝ] TauCeti.Wkp μ Ω₂ p k₂) (u : WkpComplex μ Ω₁ p k₁) :
    (liftComplexOp T u).im = T u.im :=
  ContinuousLinearMap.complexify_apply_im T u.toComplex

private lemma norm_liftComplexOp_le {Ω₁ Ω₂ : Opens E} {k₁ k₂ : ℕ}
    (T : TauCeti.Wkp μ Ω₁ p k₁ →L[ℝ] TauCeti.Wkp μ Ω₂ p k₂) (u : WkpComplex μ Ω₁ p k₁) :
    ‖liftComplexOp T u‖ ≤ ‖T‖ * ‖u‖ := by
  change ‖T.complexify u.toComplex‖ ≤ ‖T‖ * ‖u.toComplex‖
  calc ‖T.complexify u.toComplex‖ ≤ ‖T.complexify‖ * ‖u.toComplex‖ := T.complexify.le_opNorm _
    _ = ‖T‖ * ‖u.toComplex‖ := by rw [ContinuousLinearMap.norm_complexify]

/-- Complex one-step order-lowering projection `W^{k+1,p}(Ω, μ; ℂ) →L[ℂ] W^{k,p}(Ω, μ; ℂ)`. -/
def lowerOrderL (k : ℕ) : WkpComplex μ Ω p (k + 1) →L[ℂ] WkpComplex μ Ω p k :=
  liftComplexOp (TauCeti.Wkp.lowerOrderL k)

@[simp] theorem re_lowerOrderL (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    (lowerOrderL k u).re = TauCeti.Wkp.lowerOrder k u.re :=
  (liftComplexOp_re _ u).trans (TauCeti.Wkp.lowerOrderL_apply k u.re)

@[simp] theorem im_lowerOrderL (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    (lowerOrderL k u).im = TauCeti.Wkp.lowerOrder k u.im :=
  (liftComplexOp_im _ u).trans (TauCeti.Wkp.lowerOrderL_apply k u.im)

theorem value_lowerOrderL (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    value k (lowerOrderL k u) = value (k + 1) u := by
  apply Lp.ext
  filter_upwards [value_apply_ae k (lowerOrderL k u), value_apply_ae (k + 1) u] with x h1 h2
  rw [h1, h2, re_lowerOrderL, im_lowerOrderL, TauCeti.Wkp.value_succ, TauCeti.Wkp.value_succ]

/-- Complex order-lowering embedding `W^{m,p}(Ω, μ; ℂ) →L[ℂ] W^{k,p}(Ω, μ; ℂ)` for `k ≤ m`. -/
def castLEL {k m : ℕ} (hkm : k ≤ m) : WkpComplex μ Ω p m →L[ℂ] WkpComplex μ Ω p k :=
  liftComplexOp (wkpCastLEL hkm)

@[simp] theorem re_castLEL {k m : ℕ} (hkm : k ≤ m) (u : WkpComplex μ Ω p m) :
    (castLEL hkm u).re = wkpCastLEL hkm u.re := liftComplexOp_re _ u

@[simp] theorem im_castLEL {k m : ℕ} (hkm : k ≤ m) (u : WkpComplex μ Ω p m) :
    (castLEL hkm u).im = wkpCastLEL hkm u.im := liftComplexOp_im _ u

@[simp] theorem castLEL_refl (k : ℕ) :
    castLEL (μ := μ) (Ω := Ω) (p := p) (le_refl k) = ContinuousLinearMap.id ℂ _ := by
  ext u <;> simp [wkpCastLEL_refl]

theorem castLEL_succ {k m : ℕ} (hkm : k ≤ m) :
    castLEL (μ := μ) (Ω := Ω) (p := p) (Nat.le_succ_of_le hkm) =
      (castLEL hkm).comp (lowerOrderL m) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_re_im ?_ ?_
  · rw [re_castLEL, ContinuousLinearMap.comp_apply, re_castLEL, re_lowerOrderL, wkpCastLEL_succ,
      ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply]
  · rw [im_castLEL, ContinuousLinearMap.comp_apply, im_castLEL, im_lowerOrderL, wkpCastLEL_succ,
      ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply]

theorem castLEL_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (castLEL (μ := μ) (Ω := Ω) (p := p) hkl).comp (castLEL hlm) = castLEL (hkl.trans hlm) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_re_im ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, re_castLEL, re_castLEL, re_castLEL,
      ← ContinuousLinearMap.comp_apply, wkpCastLEL_comp]
  · rw [ContinuousLinearMap.comp_apply, im_castLEL, im_castLEL, im_castLEL,
      ← ContinuousLinearMap.comp_apply, wkpCastLEL_comp]

theorem value_castLEL {k m : ℕ} (hkm : k ≤ m) (u : WkpComplex μ Ω p m) :
    value k (castLEL hkm u) = value m u := by
  apply Lp.ext
  filter_upwards [value_apply_ae k (castLEL hkm u), value_apply_ae m u] with x h1 h2
  rw [h1, h2, re_castLEL, im_castLEL, value_wkpCastLEL, value_wkpCastLEL]

theorem norm_castLEL_le {k m : ℕ} (hkm : k ≤ m) (u : WkpComplex μ Ω p m) : ‖castLEL hkm u‖ ≤ ‖u‖ :=
  (norm_liftComplexOp_le _ u).trans (by
    have hT : ‖wkpCastLEL (μ := μ) (Ω := Ω) (p := p) hkm‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa only [one_mul] using norm_wkpCastLEL_le hkm w
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg u))

/-- Complex Sobolev restriction `W^{k,p}(Ω, μ; ℂ) →L[ℂ] W^{k,p}(U, μ; ℂ)` for `U ≤ Ω`. -/
def restrictL {U : Opens E} (hU : U ≤ Ω) (k : ℕ) : WkpComplex μ Ω p k →L[ℂ] WkpComplex μ U p k :=
  liftComplexOp (TauCeti.Wkp.restrictL hU k)

@[simp] theorem re_restrictL {U : Opens E} (hU : U ≤ Ω) (k : ℕ) (u : WkpComplex μ Ω p k) :
    (restrictL hU k u).re = TauCeti.Wkp.restrictL hU k u.re := liftComplexOp_re _ u

@[simp] theorem im_restrictL {U : Opens E} (hU : U ≤ Ω) (k : ℕ) (u : WkpComplex μ Ω p k) :
    (restrictL hU k u).im = TauCeti.Wkp.restrictL hU k u.im := liftComplexOp_im _ u

theorem value_restrictL_ae {U : Opens E} (hU : U ≤ Ω) (k : ℕ) (u : WkpComplex μ Ω p k) :
    (value k (restrictL hU k u) : E → ℂ) =ᵐ[μ.restrict U] value k u := by
  filter_upwards [value_apply_ae k (restrictL hU k u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU) (value_apply_ae k u),
    TauCeti.Wkp.value_restrictL_ae hU k u.re, TauCeti.Wkp.value_restrictL_ae hU k u.im]
    with x hres hval hre him
  rw [hres, hval, re_restrictL, im_restrictL, hre, him]

/-- Complex weak directional derivative `∂_v : W^{k+1,p}(Ω, μ; ℂ) →L[ℂ] W^{k,p}(Ω, μ; ℂ)`. -/
def directionalDerivL (v : E) (k : ℕ) : WkpComplex μ Ω p (k + 1) →L[ℂ] WkpComplex μ Ω p k :=
  liftComplexOp (wkpDirectionalDerivL v k)

@[simp] theorem re_directionalDerivL (v : E) (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    (directionalDerivL v k u).re = wkpDirectionalDerivL v k u.re := liftComplexOp_re _ u

@[simp] theorem im_directionalDerivL (v : E) (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    (directionalDerivL v k u).im = wkpDirectionalDerivL v k u.im := liftComplexOp_im _ u

theorem norm_directionalDerivL_le (v : E) (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    ‖directionalDerivL v k u‖ ≤ 2 * ‖v‖ * ‖u‖ :=
  (norm_liftComplexOp_le _ u).trans (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_wkpDirectionalDerivL_le v k))
    (norm_nonneg u))

theorem norm_directionalDerivL_two_le (v : E) (k : ℕ) (u : WkpComplex μ Ω 2 (k + 1)) :
    ‖directionalDerivL v k u‖ ≤ ‖v‖ * ‖u‖ :=
  (norm_liftComplexOp_le _ u).trans (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (norm_wkpDirectionalDerivL_two_le v k))
    (norm_nonneg u))

theorem directionalDerivL_comm (v w : E) (k : ℕ) (u : WkpComplex μ Ω p (k + 2)) :
    directionalDerivL v k (directionalDerivL w (k + 1) u) =
      directionalDerivL w k (directionalDerivL v (k + 1) u) := by
  refine ext_re_im ?_ ?_
  · rw [re_directionalDerivL, re_directionalDerivL, re_directionalDerivL, re_directionalDerivL,
      wkpDirectionalDerivL_comm]
  · rw [im_directionalDerivL, im_directionalDerivL, im_directionalDerivL, im_directionalDerivL,
      wkpDirectionalDerivL_comm]

theorem value_directionalDerivL_ae_of_contDiffOn (v : E) (k : ℕ) (u : WkpComplex μ Ω p (k + 1))
    {f : E → ℂ} (hf : ContDiffOn ℝ 1 f Ω)
    (hu : (value (k + 1) u : E → ℂ) =ᵐ[μ.restrict Ω] f) :
    (value k (directionalDerivL v k u) : E → ℂ) =ᵐ[μ.restrict Ω] fun x ↦ fderiv ℝ f x v := by
  have huRe : (TauCeti.Wkp.value (k + 1) u.re : E → ℝ) =ᵐ[μ.restrict Ω] fun x ↦ (f x).re := by
    filter_upwards [re_value_apply_ae (k + 1) u, hu] with x h1 h2; rw [← h1, h2]
  have huIm : (TauCeti.Wkp.value (k + 1) u.im : E → ℝ) =ᵐ[μ.restrict Ω] fun x ↦ (f x).im := by
    filter_upwards [im_value_apply_ae (k + 1) u, hu] with x h1 h2; rw [← h1, h2]
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    value_apply_ae k (directionalDerivL v k u),
    wkpDirectionalDerivL_ofContDiffOn_ae v k u.re (Complex.reCLM.contDiff.comp_contDiffOn hf) huRe,
    wkpDirectionalDerivL_ofContDiffOn_ae v k u.im (Complex.imCLM.contDiff.comp_contDiffOn hf) huIm]
    with x hxΩ hval hre him
  have hd := (hf.contDiffAt (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp)
  have hdfRe : fderiv ℝ (Complex.reCLM ∘ f) x v = (fderiv ℝ f x v).re :=
    congrArg (· v) (Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hdfIm : fderiv ℝ (Complex.imCLM ∘ f) x v = (fderiv ℝ f x v).im :=
    congrArg (· v) (Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hval, re_directionalDerivL, im_directionalDerivL, hre, him, hdfRe, hdfIm]
  simp [mul_comm Complex.I]

/-- Smooth complex multiplication on `W^{k,p}(Ω, μ; ℂ)` by `ψ ∈ C^∞(U; ℂ)` when `closure Ω ⊆ U`
is compact. -/
def contDiffOnSMulL {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E)))
    (hΩU : closure (Ω : Set E) ⊆ U) (k : ℕ) {ψ : E → ℂ} (hψ : ContDiffOn ℝ ∞ ψ U) :
    WkpComplex μ Ω p k →L[ℂ] WkpComplex μ Ω p k :=
  liftComplexOp (TauCeti.Wkp.contDiffOnSMulL (mu := μ) (Omega := Ω) (p := p) hU.uniqueDiffOn hΩ
    hΩU k (Complex.reCLM.contDiff.comp_contDiffOn hψ)) +
    Complex.I • liftComplexOp (TauCeti.Wkp.contDiffOnSMulL (mu := μ) (Omega := Ω) (p := p)
      hU.uniqueDiffOn hΩ hΩU k (Complex.imCLM.contDiff.comp_contDiffOn hψ))

theorem value_contDiffOnSMulL_ae {U : Set E} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U) (k : ℕ)
    {ψ : E → ℂ} (hψ : ContDiffOn ℝ ∞ ψ U) (u : WkpComplex μ Ω p k) :
    ∀ᵐ x ∂μ.restrict Ω, value k (contDiffOnSMulL hU hΩ hΩU k hψ u) x = ψ x * value k u x := by
  let hψRe := Complex.reCLM.contDiff.comp_contDiffOn hψ
  let hψIm := Complex.imCLM.contDiff.comp_contDiffOn hψ
  let mRe := TauCeti.Wkp.contDiffOnSMulL (mu := μ) (Omega := Ω) (p := p)
    hU.uniqueDiffOn hΩ hΩU k hψRe
  let mIm := TauCeti.Wkp.contDiffOnSMulL (mu := μ) (Omega := Ω) (p := p)
    hU.uniqueDiffOn hΩ hΩU k hψIm
  have hre_op : (contDiffOnSMulL hU hΩ hΩU k hψ u).re = mRe u.re - mIm u.im := by
    change (liftComplexOp mRe u + Complex.I • liftComplexOp mIm u).re = mRe u.re - mIm u.im
    rw [re_add, re_smul, liftComplexOp_re, liftComplexOp_re, liftComplexOp_im, Complex.I_re,
      Complex.I_im, zero_smul, one_smul, zero_sub, sub_eq_add_neg]
  have him_op : (contDiffOnSMulL hU hΩ hΩU k hψ u).im = mIm u.re + mRe u.im := by
    change (liftComplexOp mRe u + Complex.I • liftComplexOp mIm u).im = mIm u.re + mRe u.im
    rw [im_add, im_smul, liftComplexOp_im, liftComplexOp_im, liftComplexOp_re, Complex.I_re,
      Complex.I_im, one_smul, zero_smul, add_zero, add_comm]
  have hre_val : (TauCeti.Wkp.value k (mRe u.re - mIm u.im) : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ (ψ x).re * TauCeti.Wkp.value k u.re x - (ψ x).im * TauCeti.Wkp.value k u.im x := by
    rw [← TauCeti.Wkp.valueL_apply, map_sub]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.valueL k (mRe u.re))
        (TauCeti.Wkp.valueL k (mIm u.im)),
      TauCeti.Wkp.value_contDiffOnSMulL_ae hU.uniqueDiffOn hΩ hΩU k hψRe u.re,
      TauCeti.Wkp.value_contDiffOnSMulL_ae hU.uniqueDiffOn hΩ hΩU k hψIm u.im] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply, h1, h2]; rfl
  have him_val : (TauCeti.Wkp.value k (mIm u.re + mRe u.im) : E → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ (ψ x).im * TauCeti.Wkp.value k u.re x + (ψ x).re * TauCeti.Wkp.value k u.im x := by
    rw [← TauCeti.Wkp.valueL_apply, map_add]
    filter_upwards [Lp.coeFn_add (TauCeti.Wkp.valueL k (mIm u.re))
        (TauCeti.Wkp.valueL k (mRe u.im)),
      TauCeti.Wkp.value_contDiffOnSMulL_ae hU.uniqueDiffOn hΩ hΩU k hψIm u.re,
      TauCeti.Wkp.value_contDiffOnSMulL_ae hU.uniqueDiffOn hΩ hΩU k hψRe u.im] with x hadd h1 h2
    rw [hadd, Pi.add_apply, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply, h1, h2]; rfl
  filter_upwards [value_apply_ae k (contDiffOnSMulL hU hΩ hΩU k hψ u),
    value_apply_ae k u, hre_val, him_val] with x h1 h2 h3 h4
  rw [h1, hre_op, him_op, h3, h4, h2]
  apply Complex.ext
  · simp
  · simp; ring

end WkpComplex

end WkpComplexSpace

/-! ### Section 4: Euclidean Complex Operators, Classical Lifts, Density, and Non-Vacuity -/

section EuclideanComplex

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace WkpComplex

/-- Complex weak `j`-th coordinate partial derivative `∂_j : W^{k+1,p} →L[ℂ] W^{k,p}`. -/
def partialDerivL (j : Fin d) (k : ℕ) : WkpComplex μ Ω p (k + 1) →L[ℂ] WkpComplex μ Ω p k :=
  directionalDerivL (EuclideanSpace.single j (1 : ℝ)) k

/-- Complex weak Laplacian `Δ = ∑_j ∂_j² : W^{k+2,p}(Ω, μ; ℂ) →L[ℂ] W^{k,p}(Ω, μ; ℂ)`. -/
def laplacianL (k : ℕ) : WkpComplex μ Ω p (k + 2) →L[ℂ] WkpComplex μ Ω p k :=
  ∑ j : Fin d, (partialDerivL j k).comp (partialDerivL j (k + 1))

/-- Complex weak biharmonic operator `Δ² = Δ ∘ Δ : W^{k+4,p}(Ω, μ; ℂ) →L[ℂ] W^{k,p}(Ω, μ; ℂ)`. -/
def biharmonicL (k : ℕ) : WkpComplex μ Ω p (k + 4) →L[ℂ] WkpComplex μ Ω p k :=
  (laplacianL k).comp (laplacianL (k + 2))

@[simp] theorem re_partialDerivL (j : Fin d) (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    (partialDerivL j k u).re = wkpPartialDerivL j k u.re := re_directionalDerivL _ k u

@[simp] theorem im_partialDerivL (j : Fin d) (k : ℕ) (u : WkpComplex μ Ω p (k + 1)) :
    (partialDerivL j k u).im = wkpPartialDerivL j k u.im := im_directionalDerivL _ k u

@[simp] theorem re_laplacianL (k : ℕ) (u : WkpComplex μ Ω p (k + 2)) :
    (laplacianL k u).re = wkpLaplacianL k u.re := by
  rw [← reL_apply k]
  change (reL (μ := μ) (Ω := Ω) (p := p) k)
    ((∑ j : Fin d, (partialDerivL j k).comp (partialDerivL j (k + 1))) u) = _
  rw [sum_apply, map_sum, wkpLaplacianL_def, sum_apply]
  simp only [reL_apply, ContinuousLinearMap.comp_apply, re_partialDerivL]

@[simp] theorem im_laplacianL (k : ℕ) (u : WkpComplex μ Ω p (k + 2)) :
    (laplacianL k u).im = wkpLaplacianL k u.im := by
  rw [← imL_apply k]
  change (imL (μ := μ) (Ω := Ω) (p := p) k)
    ((∑ j : Fin d, (partialDerivL j k).comp (partialDerivL j (k + 1))) u) = _
  rw [sum_apply, map_sum, wkpLaplacianL_def, sum_apply]
  simp only [imL_apply, ContinuousLinearMap.comp_apply, im_partialDerivL]

@[simp] theorem re_biharmonicL (k : ℕ) (u : WkpComplex μ Ω p (k + 4)) :
    (biharmonicL k u).re = wkpBiharmonicL k u.re := by
  change (laplacianL k (laplacianL (k + 2) u)).re = wkpBiharmonicL k u.re
  rw [re_laplacianL, re_laplacianL]; rfl

@[simp] theorem im_biharmonicL (k : ℕ) (u : WkpComplex μ Ω p (k + 4)) :
    (biharmonicL k u).im = wkpBiharmonicL k u.im := by
  change (laplacianL k (laplacianL (k + 2) u)).im = wkpBiharmonicL k u.im
  rw [im_laplacianL, im_laplacianL]; rfl

/-- On `C¹` representatives, `partialDerivL` agrees a.e. with
`PaperLib.Analysis.PDE.partialDeriv`. -/
theorem value_partialDerivL_ae_of_contDiffOn (j : Fin d) (k : ℕ)
    (u : WkpComplex μ Ω p (k + 1)) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ 1 f Ω)
    (hu : (value (k + 1) u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ.restrict Ω] f) :
    (value k (partialDerivL j k u) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ.restrict Ω]
      PaperLib.Analysis.PDE.partialDeriv j f :=
  value_directionalDerivL_ae_of_contDiffOn (EuclideanSpace.single j (1 : ℝ)) k u hf hu

/-- On `C²` representatives, `laplacianL` agrees a.e. with Mathlib's `Δ f`. -/
theorem value_laplacianL_ae_of_contDiffOn (k : ℕ) (u : WkpComplex μ Ω p (k + 2))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ 2 f Ω)
    (hu : (value (k + 2) u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ.restrict Ω] f) :
    (value k (laplacianL k u) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ.restrict Ω] Δ f := by
  have huRe : (TauCeti.Wkp.value (k + 2) u.re : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ (f x).re := by
    filter_upwards [re_value_apply_ae (k + 2) u, hu] with x h1 h2; rw [← h1, h2]
  have huIm : (TauCeti.Wkp.value (k + 2) u.im : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ (f x).im := by
    filter_upwards [im_value_apply_ae (k + 2) u, hu] with x h1 h2; rw [← h1, h2]
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, value_apply_ae k (laplacianL k u),
    value_wkpLaplacianL_ae_of_contDiffOn k u.re (Complex.reCLM.contDiff.comp_contDiffOn hf) huRe,
    value_wkpLaplacianL_ae_of_contDiffOn k u.im (Complex.imCLM.contDiff.comp_contDiffOn hf) huIm]
    with x hxΩ hval hre him
  have h2 := hf.contDiffAt (Ω.isOpen.mem_nhds hxΩ)
  have hΔre : Δ (Complex.reCLM ∘ f) x = (Δ f x).re := h2.laplacian_CLM_comp_left
  have hΔim : Δ (Complex.imCLM ∘ f) x = (Δ f x).im := h2.laplacian_CLM_comp_left
  rw [hval, re_laplacianL, im_laplacianL, hre, him, hΔre, hΔim]
  simp [mul_comm Complex.I]

/-- On `C⁴` representatives, `biharmonicL` agrees a.e. with
`PaperLib.Analysis.PDE.biharmonic f`. -/
theorem value_biharmonicL_ae_of_contDiffOn (k : ℕ) (u : WkpComplex μ Ω p (k + 4))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ 4 f Ω)
    (hu : (value (k + 4) u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ.restrict Ω] f) :
    (value k (biharmonicL k u) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ.restrict Ω]
      PaperLib.Analysis.PDE.biharmonic f := by
  have hΔ := value_laplacianL_ae_of_contDiffOn (k + 2) u (hf.of_le (by norm_num)) hu
  have hf4 : ContDiffOn ℝ ((2 : ℕ) + 2) f Ω := by norm_num at hf ⊢; exact hf
  change (value k (laplacianL k (laplacianL (k + 2) u)) :
    EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ.restrict Ω] Δ (Δ f)
  exact value_laplacianL_ae_of_contDiffOn k (laplacianL (k + 2) u)
    (contDiffOn_laplacian Ω.isOpen hf4) hΔ

end WkpComplex

end EuclideanComplex

/-! ### Section 5: Classical Smooth Lifts, Test Functions, Density, and Non-Vacuity -/

section LiftsAndDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace WkpComplex

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Lift a `C^k` complex function on an open neighborhood `U` of a compact set `K ⊇ Ω` into
`W^{k,p}(Ω, μ; ℂ)`. -/
def ofContDiffOnOfIsCompact {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hΩK : (Ω : Set E) ⊆ K) (hKU : K ⊆ U) (k : ℕ) {f : E → ℂ} (hf : ContDiffOn ℝ k f U) :
    WkpComplex μ Ω p k :=
  ofPair
    (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k hU
      (Complex.reCLM.contDiff.comp_contDiffOn hf) hK hΩK hKU).choose
    (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k hU
      (Complex.imCLM.contDiff.comp_contDiffOn hf) hK hΩK hKU).choose

theorem value_ofContDiffOnOfIsCompact_ae {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hΩK : (Ω : Set E) ⊆ K) (hKU : K ⊆ U) (k : ℕ) {f : E → ℂ} (hf : ContDiffOn ℝ k f U) :
    ∀ᵐ x ∂μ.restrict Ω,
      value k (ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k hf) x =
        f x := by
  have hre := (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := μ) (Omega := Ω)
    (p := p) k hU (Complex.reCLM.contDiff.comp_contDiffOn hf) hK hΩK hKU).choose_spec
  have him := (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := μ) (Omega := Ω)
    (p := p) k hU (Complex.imCLM.contDiff.comp_contDiffOn hf) hK hΩK hKU).choose_spec
  filter_upwards [value_apply_ae k
      (ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k hf),
    hre, him] with x hx h1 h2
  rw [hx, ofContDiffOnOfIsCompact, re_ofPair, im_ofPair, h1, h2]
  simp [mul_comm Complex.I]

end WkpComplex

end LiftsAndDensity

section TestFunctionLifts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace WkpComplex

/-- Embed a pair of real test functions `(φ₁, φ₂) ∈ 𝓓(U, ℝ) × 𝓓(U, ℝ)` as `φ₁ + i φ₂`. -/
def ofComplexTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (φ : 𝓓(U, ℝ) × 𝓓(U, ℝ)) : WkpComplex μ U p k :=
  ofPair (TauCeti.Wkp.ofTestFunctionₗ k φ.1) (TauCeti.Wkp.ofTestFunctionₗ k φ.2)

@[simp] theorem re_ofComplexTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (φ : 𝓓(U, ℝ) × 𝓓(U, ℝ)) :
    (ofComplexTestFunction μ U p k φ).re = TauCeti.Wkp.ofTestFunctionₗ k φ.1 := by rfl

@[simp] theorem im_ofComplexTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (φ : 𝓓(U, ℝ) × 𝓓(U, ℝ)) :
    (ofComplexTestFunction μ U p k φ).im = TauCeti.Wkp.ofTestFunctionₗ k φ.2 := by rfl

theorem value_ofComplexTestFunction_ae (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (φ : 𝓓(U, ℝ) × 𝓓(U, ℝ)) :
    ∀ᵐ x ∂μ.restrict U,
      value k (ofComplexTestFunction μ U p k φ) x = (φ.1 x : ℂ) + Complex.I * (φ.2 x : ℂ) := by
  filter_upwards [value_apply_ae k (ofComplexTestFunction μ U p k φ),
    TauCeti.testFunctionLp_apply_ae (mu := μ) (Omega := U) p φ.1,
    TauCeti.testFunctionLp_apply_ae (mu := μ) (Omega := U) p φ.2] with x hx h1 h2
  rw [hx, re_ofComplexTestFunction, im_ofComplexTestFunction,
    TauCeti.Wkp.value_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ, h1, h2]

end WkpComplex

end TestFunctionLifts

section LiftsAndDensityTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section SmoothLiftCompat

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem partialDerivL_ofContDiffOnOfIsCompact
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K)
    (hΩK : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hKU : K ⊆ U) (j : Fin d) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ (k + 1) f U) :
    WkpComplex.partialDerivL j k (WkpComplex.ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p)
        hU hK hΩK hKU (k + 1) (f := f) (by exact_mod_cast hf)) =
      WkpComplex.ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k
        (ContDiffOn.partialDeriv hf hU (by norm_cast) j) := by
  refine WkpComplex.ext_value k (Lp.ext ?_)
  have h1 : ContDiffOn ℝ 1 f Ω :=
    (hf.mono (hΩK.trans hKU)).of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  filter_upwards [WkpComplex.value_partialDerivL_ae_of_contDiffOn j k _ h1
      (WkpComplex.value_ofContDiffOnOfIsCompact_ae (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU
        (k + 1) (f := f) (by exact_mod_cast hf)),
    WkpComplex.value_ofContDiffOnOfIsCompact_ae (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k
      (ContDiffOn.partialDeriv hf hU (by norm_cast) j)] with x hx1 hx2
  exact hx1.trans hx2.symm

theorem laplacianL_ofContDiffOnOfIsCompact
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K)
    (hΩK : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hKU : K ⊆ U) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ (k + 2) f U) :
    WkpComplex.laplacianL k (WkpComplex.ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p)
        hU hK hΩK hKU (k + 2) (f := f) (by exact_mod_cast hf)) =
      WkpComplex.ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k
        (contDiffOn_laplacian hU hf) := by
  refine WkpComplex.ext_value k (Lp.ext ?_)
  have h2 : ContDiffOn ℝ 2 f Ω :=
    (hf.mono (hΩK.trans hKU)).of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))
  filter_upwards [WkpComplex.value_laplacianL_ae_of_contDiffOn k _ h2
      (WkpComplex.value_ofContDiffOnOfIsCompact_ae (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU
        (k + 2) (f := f) (by exact_mod_cast hf)),
    WkpComplex.value_ofContDiffOnOfIsCompact_ae (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k
      (contDiffOn_laplacian hU hf)] with x hx1 hx2
  exact hx1.trans hx2.symm

theorem biharmonicL_ofContDiffOnOfIsCompact
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K)
    (hΩK : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hKU : K ⊆ U) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ (k + 4) f U) :
    WkpComplex.biharmonicL k (WkpComplex.ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p)
        hU hK hΩK hKU (k + 4) (f := f) (by exact_mod_cast hf)) =
      WkpComplex.ofContDiffOnOfIsCompact (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k
        (contDiffOn_laplacian hU (contDiffOn_laplacian hU (f := f) (by exact_mod_cast hf))) := by
  refine WkpComplex.ext_value k (Lp.ext ?_)
  have h4 : ContDiffOn ℝ 4 f Ω :=
    (hf.mono (hΩK.trans hKU)).of_le (by exact_mod_cast (by omega : 4 ≤ k + 4))
  filter_upwards [WkpComplex.value_biharmonicL_ae_of_contDiffOn k _ h4
      (WkpComplex.value_ofContDiffOnOfIsCompact_ae (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU
        (k + 4) (f := f) (by exact_mod_cast hf)),
    WkpComplex.value_ofContDiffOnOfIsCompact_ae (μ := μ) (Ω := Ω) (p := p) hU hK hΩK hKU k
      (contDiffOn_laplacian hU (contDiffOn_laplacian hU (f := f) (by exact_mod_cast hf)))]
    with x hx1 hx2
  exact hx1.trans hx2.symm

end SmoothLiftCompat

/-- On any smooth bounded domain `Ω ⊆ ℝ^d` (`d ≥ 2`), restrictions of global complex test
functions `𝓓(ℝ^d, ℝ) × 𝓓(ℝ^d, ℝ)` are dense in `W^{k,2}(Ω; ℂ)` for every `k : ℕ`. -/
theorem denseRange_restrictL_ofComplexTestFunction_smoothDomain {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    DenseRange (fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ×
        𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      WkpComplex.restrictL (le_top : Ω ≤ ⊤) k (WkpComplex.ofComplexTestFunction
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 k ψ)) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  have hdense := Metric.denseRange_iff.mp
    (TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hd hΩ k)
  obtain ⟨ψ₁, hψ₁⟩ := hdense u.re (ε / 2) (half_pos hε)
  obtain ⟨ψ₂, hψ₂⟩ := hdense u.im (ε / 2) (half_pos hε)
  refine ⟨(ψ₁, ψ₂), ?_⟩
  rw [dist_eq_norm] at hψ₁ hψ₂ ⊢
  calc ‖u - WkpComplex.restrictL (le_top : Ω ≤ ⊤) k
          (WkpComplex.ofComplexTestFunction volume ⊤ 2 k (ψ₁, ψ₂))‖
      ≤ ‖(u - WkpComplex.restrictL (le_top : Ω ≤ ⊤) k
            (WkpComplex.ofComplexTestFunction volume ⊤ 2 k (ψ₁, ψ₂))).re‖ +
          ‖(u - WkpComplex.restrictL (le_top : Ω ≤ ⊤) k
            (WkpComplex.ofComplexTestFunction volume ⊤ 2 k (ψ₁, ψ₂))).im‖ :=
        WkpComplex.norm_le_norm_re_add_norm_im _
    _ = ‖u.re - TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k (TauCeti.Wkp.ofTestFunctionₗ k ψ₁)‖ +
          ‖u.im - TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k (TauCeti.Wkp.ofTestFunctionₗ k ψ₂)‖ := by
        rw [WkpComplex.re_sub, WkpComplex.im_sub, WkpComplex.re_restrictL, WkpComplex.im_restrictL,
          WkpComplex.re_ofComplexTestFunction, WkpComplex.im_ofComplexTestFunction]
    _ < ε / 2 + ε / 2 := add_lt_add hψ₁ hψ₂
    _ = ε := add_halves ε

/-- Non-vacuity witness: on every nonempty open set `Ω ⊆ E`, `W^{k,p}(Ω, μ; ℂ)` is nontrivial. -/
theorem exists_nonzero_wkpComplex_of_nonempty {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hΩ : (Ω : Set E).Nonempty) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    ∃ u : WkpComplex μ Ω p k, u ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let b : ContDiffBump x₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hsupp : tsupport (b : E → ℝ) ⊆ (Ω : Set E) := by
    rw [b.tsupport_eq]; exact (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hsupp⟩
  refine ⟨WkpComplex.ofComplexTestFunction μ Ω p k (φ, 0), fun hzero ↦ ?_⟩
  have hre : TauCeti.Wkp.ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p) k φ = 0 := by
    simpa using congrArg WkpComplex.re hzero
  have hφ0 : φ = 0 := TauCeti.Wkp.ofTestFunctionₗ_injective k (by simpa using hre)
  have hval : φ x₀ = 0 := congrArg (fun f : 𝓓(Ω, ℝ) ↦ f x₀) hφ0
  have hone : φ x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  linarith

instance WkpComplex.instNontrivialBall (μ : Measure E) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Nontrivial (WkpComplex μ ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩ p k) := by
  obtain ⟨u, hu⟩ := exists_nonzero_wkpComplex_of_nonempty (μ := μ)
    (Ω := ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩) ⟨0, Metric.mem_ball_self zero_lt_one⟩ p k
  exact ⟨⟨u, 0, hu⟩⟩

end LiftsAndDensityTail

end ComplexSobolev
