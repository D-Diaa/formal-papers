/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.UniformApproximation
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Regularity on Cubes and Parameter-Budget ReLU Approximation

This module establishes (under standard Lean axioms) sharp Lipschitz and interior `C^{β - 1, 1}`
regularity bridges for functions in the higher-order Sobolev space
`TauCeti.Wkp volume (openCubeOpens z R) ∞ β` (`β ≥ 1`) agreeing almost everywhere with a continuous
function `g` on `closedCube z R`, and derives the parameter- and depth-budgeted Yarotsky-type
uniform ReLU approximation rate `O((W / log W) ^ (-β / z))` on `closedCube z R`.

## Main declarations

- `NeuralNetwork.lipschitzOn_closedCube_of_wkp`, `NeuralNetwork.lipschitzOnWith_of_wkp_cube`:
  sharp global Lipschitz bound `|g x - g y| ≤ ‖u‖ * ‖x - y‖` on `closedCube z R` for `u ∈ W^{β, ∞}`
  (`β ≥ 1`) agreeing a.e. with continuous `g`.
- `NeuralNetwork.unitToCube`, `NeuralNetwork.unitToCube_def`, `NeuralNetwork.unitToCube_apply`,
  `NeuralNetwork.cubeToUnit`, `NeuralNetwork.cubeToUnit_def`, `NeuralNetwork.cubeToUnit_apply`:
  explicit affine bijection `[0, 1]^z ↔ [-R, R]^z` and its inverse.
- `NeuralNetwork.inInteriorCkHolderClass_of_wkp_closedCube`: rescaling bridge placing
  `g ∘ unitToCube z R` in `InInteriorCkHolderClass z (β - 1) 1 (B + max (2 * R) 1 ^ β * S_β)`.
- `NeuralNetwork.exists_ann_wkp_cube_yarotsky_approx`: parameter- and depth-budgeted uniform
  rectifier approximation on `closedCube z R` achieving global bound `≤ B` and uniform error
  `≤ C_app * (W / log W) ^ (-β / z)` for `W ≥ W₀` and `D ≥ C_D * (Nat.log 2 W + 1)`.

## References

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*,
  Neural Networks 94 (2017), 103–114.
- J. Lu, Z. Shen, H. Yang, S. Zhang, *Deep network approximation for smooth functions*,
  SIAM J. Math. Anal. 53 (2021), 5465–5506.
-/

public section

noncomputable section

open scoped Matrix BigOperators ENNReal NNReal ContDiff Topology InnerProductSpace
open MeasureTheory Filter Set

namespace NeuralNetwork

private lemma radialWeight_spec :
    (∀ n : ℕ, 0 < (1 - 1 / ((n : ℝ) + 2)) ∧ (1 - 1 / ((n : ℝ) + 2)) < 1) ∧
      Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp; push_cast; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma norm_firstOrder_le_wkp {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {Ω : TopologicalSpace.Opens E} :
    ∀ (k : ℕ) (u : TauCeti.Wkp (volume : Measure E) Ω ∞ (k + 1)),
      ‖TauCeti.Wkp.firstOrder k u‖ ≤ ‖u‖
  | 0, u => by rw [TauCeti.Wkp.firstOrder_zero]; exact le_rfl
  | k + 1, u => by
    rw [TauCeti.Wkp.firstOrder_succ]
    exact (norm_firstOrder_le_wkp k (TauCeti.Wkp.lowerOrder (k + 1) u)).trans
      (TauCeti.Wkp.norm_lowerOrder_le (k + 1) u)

private lemma lipschitz_on_open_convex_of_w1p {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : TopologicalSpace.Opens E} (hconv : Convex ℝ (Ω : Set E))
    {g : E → ℝ} (hg : ContinuousOn g Ω) (u : TauCeti.W1p (volume : Measure E) Ω ∞)
    (hu : (TauCeti.W1p.value u : E → ℝ) =ᵐ[volume.restrict Ω] g) :
    ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), |g x - g y| ≤ ‖TauCeti.W1p.gradient u‖ * ‖x - y‖ := by
  have heq := Measure.eqOn_open_of_ae_eq (hu.symm.trans (TauCeti.W1p.ae_eq_preciseRepresentative u))
    Ω.isOpen hg (TauCeti.W1p.continuousOn_preciseRepresentative (ENNReal.natCast_lt_top _) u)
  have hlip := (TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex u hconv
    subset_rfl).dist_le_mul
  intro x hx y hy; simpa [Real.dist_eq, dist_eq_norm, heq hx, heq hy] using hlip x hx y hy

/-- **Sharp `W^{β, ∞}` Lipschitz bound on `closedCube z R`.** If `β ≥ 1`, `R > 0`, `g` is
continuous on `closedCube z R`, and `u : TauCeti.Wkp volume (openCubeOpens z R) ∞ β` agrees a.e.
on `openCube z R` with `g`, then `|g x - g y| ≤ ‖u‖ * ‖x - y‖` for all `x, y ∈ closedCube z R`. -/
theorem lipschitzOn_closedCube_of_wkp {z β : ℕ} (hβ : 1 ≤ β) {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin z) → ℝ} (hg : ContinuousOn g (closedCube z R))
    (u : TauCeti.Wkp volume (openCubeOpens z R) ∞ β)
    (hu : (TauCeti.Wkp.value β u : _ → ℝ) =ᵐ[volume.restrict (openCubeOpens z R)] g) :
    ∀ x ∈ closedCube z R, ∀ y ∈ closedCube z R, |g x - g y| ≤ ‖u‖ * ‖x - y‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  let u₁ := TauCeti.Wkp.firstOrder k u
  have hu₁_ae : (TauCeti.W1p.value u₁ : _ → ℝ) =ᵐ[volume.restrict (openCubeOpens z R)] g := by
    simpa only [u₁, TauCeti.Wkp.value_firstOrder] using hu
  have hnorm_u₁ : ‖TauCeti.W1p.gradient u₁‖ ≤ ‖u‖ :=
    (TauCeti.W1p.norm_gradient_le u₁).trans (norm_firstOrder_le_wkp k u)
  have hopen_lip := lipschitz_on_open_convex_of_w1p
    (coe_openCubeOpens z R ▸ convex_openCube z R)
    (coe_openCubeOpens z R ▸ hg.mono (openCube_subset_closedCube z R)) u₁ hu₁_ae
  intro x hx y hy
  let θ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  obtain ⟨hθ, hθ_tend⟩ := radialWeight_spec
  have hmem_open : ∀ {p : EuclideanSpace ℝ (Fin z)}, p ∈ closedCube z R → ∀ n,
      θ n • p ∈ openCube z R := fun {p} hp n ↦ mem_openCube_iff.mpr fun i ↦ by
    have hpi := mem_closedCube_iff.mp hp i
    have hθn := hθ n
    simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Ioo]
    exact ⟨by nlinarith [hpi.1, hθn.1, hθn.2, hR], by nlinarith [hpi.2, hθn.1, hθn.2, hR]⟩
  have hlim : ∀ {p : EuclideanSpace ℝ (Fin z)} (hp : p ∈ closedCube z R),
      Tendsto (fun n ↦ g (θ n • p)) atTop (𝓝 (g p)) := fun {p} hp ↦ by
    have hst : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 ((1 : ℝ) • p)) :=
      hθ_tend.smul (tendsto_const_nhds (x := p))
    rw [one_smul] at hst
    exact (hg p hp).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hst
      (Eventually.of_forall fun n ↦ openCube_subset_closedCube z R (hmem_open hp n)))
  refine le_of_tendsto' (((hlim hx).sub (hlim hy)).abs) fun n ↦ ?_
  have hθn := hθ n
  have hdist : ‖θ n • x - θ n • y‖ ≤ ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hθn.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hθn.2.le
  exact (hopen_lip (θ n • x) (coe_openCubeOpens z R ▸ hmem_open hx n)
      (θ n • y) (coe_openCubeOpens z R ▸ hmem_open hy n)).trans
    (mul_le_mul hnorm_u₁ hdist (norm_nonneg _) (norm_nonneg u))

/-- Bundled `LipschitzOnWith ‖u‖₊` formulation of `lipschitzOn_closedCube_of_wkp`. -/
theorem lipschitzOnWith_of_wkp_cube {z β : ℕ} (hβ : 1 ≤ β) {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin z) → ℝ} (hg : ContinuousOn g (closedCube z R))
    (u : TauCeti.Wkp volume (openCubeOpens z R) ∞ β)
    (hu : (TauCeti.Wkp.value β u : _ → ℝ) =ᵐ[volume.restrict (openCubeOpens z R)] g) :
    LipschitzOnWith ‖u‖₊ g (closedCube z R) :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [Real.dist_eq, dist_eq_norm, coe_nnNorm] using
      lipschitzOn_closedCube_of_wkp hβ hR hg u hu x hx y hy

/-- Affine bijection `[0, 1]^z → [-R, R]^z` given coordinatewise by `y_i ↦ R * (2 * y_i - 1)`. -/
def unitToCube (z : ℕ) (R : ℝ) (y : EuclideanSpace ℝ (Fin z)) : EuclideanSpace ℝ (Fin z) :=
  WithLp.toLp 2 (fun i ↦ R * (2 * y i - 1))

lemma unitToCube_def (z : ℕ) (R : ℝ) (y : EuclideanSpace ℝ (Fin z)) :
    unitToCube z R y = WithLp.toLp 2 (fun i ↦ R * (2 * y i - 1)) := by
  unfold unitToCube; rfl

@[simp, grind =]
theorem unitToCube_apply (z : ℕ) (R : ℝ) (y : EuclideanSpace ℝ (Fin z)) (i : Fin z) :
    unitToCube z R y i = R * (2 * y i - 1) := by
  unfold unitToCube; rfl

/-- Inverse affine bijection `[-R, R]^z → [0, 1]^z` given coordinatewise by
`x_i ↦ (x_i / R + 1) / 2`. -/
def cubeToUnit (z : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin z)) : EuclideanSpace ℝ (Fin z) :=
  WithLp.toLp 2 (fun i ↦ (x i / R + 1) / 2)

lemma cubeToUnit_def (z : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin z)) :
    cubeToUnit z R x = WithLp.toLp 2 (fun i ↦ (x i / R + 1) / 2) := by
  unfold cubeToUnit; rfl

@[simp, grind =]
theorem cubeToUnit_apply (z : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin z)) (i : Fin z) :
    cubeToUnit z R x i = (x i / R + 1) / 2 := by
  unfold cubeToUnit; rfl

private lemma exists_contDiffOn_ae_eq_wkp_top {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : TopologicalSpace.Opens E} :
    ∀ (s : ℕ) (u : TauCeti.Wkp (volume : Measure E) Ω ∞ (s + 1)),
      ∃ g : E → ℝ, ContDiffOn ℝ s g Ω ∧
        (TauCeti.Wkp.value (s + 1) u : E → ℝ) =ᵐ[volume.restrict Ω] g
  | 0, u => by
    let u₁ := TauCeti.Wkp.firstOrder 0 u
    refine ⟨_, contDiffOn_zero.mpr
      (TauCeti.W1p.continuousOn_preciseRepresentative (ENNReal.natCast_lt_top _) u₁), ?_⟩
    rw [← TauCeti.Wkp.value_firstOrder 0 u]
    exact TauCeti.W1p.ae_eq_preciseRepresentative u₁
  | s + 1, u => by
    let u₁ : TauCeti.W1p (volume : Measure E) Ω ∞ := TauCeti.Wkp.firstOrder (s + 1) u
    have hu₁ : (TauCeti.Wkp.value (s + 1 + 1) u : E → ℝ) =ᵐ[volume.restrict Ω]
        TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u₁ : E → ℝ) := by
      rw [← TauCeti.Wkp.value_firstOrder (s + 1) u]
      exact TauCeti.W1p.ae_eq_preciseRepresentative u₁
    let g := TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u₁ : E → ℝ)
    have hg : ContinuousOn g Ω :=
      TauCeti.W1p.continuousOn_preciseRepresentative (ENNReal.natCast_lt_top _) u₁
    let b := stdOrthonormalBasis ℝ E
    have hd : ∀ i, ∃ gi : E → ℝ, ContDiffOn ℝ s gi Ω ∧
        TauCeti.HasWeakLineDerivOn volume Ω g gi (b i) := fun i ↦ by
      obtain ⟨d, hd⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value (s + 1) u (b i)
      obtain ⟨gi, hgi, hdgi⟩ := exists_contDiffOn_ae_eq_wkp_top s d
      exact ⟨gi, hgi, (hd.congr_ae hu₁).congr_ae_deriv hdgi⟩
    choose G hG hdG using hd
    obtain ⟨hD, hgD⟩ := TauCeti.contDiffOn_sum_innerSL_and_hasWeakFDerivOn hG
      (hg.locallyIntegrableOn Ω.isOpen.measurableSet) hdG
    exact ⟨g, by exact_mod_cast hgD.contDiffOn_succ hg hD, hu₁⟩

private def evalIteratedGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (m : ℕ) → (Fin (m + 1) → E) → TauCeti.IteratedGradient E m →L[ℝ] ℝ
  | 0, v => innerSL ℝ (v 0)
  | m + 1, v => (evalIteratedGrad m (Fin.tail v)).comp
      (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient E m) (v 0))

private lemma norm_evalIteratedGrad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ (m : ℕ) (v : Fin (m + 1) → E), ‖evalIteratedGrad m v‖ ≤ ∏ r : Fin (m + 1), ‖v r‖
  | 0, v => by simp [evalIteratedGrad]
  | m + 1, v => by
    rw [evalIteratedGrad, Fin.prod_univ_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hap : ‖ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient E m) (v 0)‖ ≤ ‖v 0‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (v 0)) fun f ↦ by
        simpa [mul_comm] using f.le_opNorm (v 0)
    exact (mul_le_mul (norm_evalIteratedGrad_le m (Fin.tail v)) hap (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (mul_comm _ _)

private lemma evalIteratedGrad_chain_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∀ (m : ℕ) {g : E → ℝ} {x : E}, ContDiffAt ℝ (m + 1 : ℕ∞) g x →
      ∀ v : Fin (m + 1) → E,
        evalIteratedGrad m v (TauCeti.iteratedGradientChain g m x) =
          iteratedFDeriv ℝ (m + 1) g x v
  | 0, g, x, _, v => by
    rw [evalIteratedGrad, TauCeti.iteratedGradientChain_zero, innerSL_apply_apply, real_inner_comm]
    have h1 : ⟪gradient g x, v 0⟫_ℝ = fderiv ℝ g x (v 0) :=
      congrArg (fun L : E →L[ℝ] ℝ ↦ L (v 0)) toDual_gradient
    rw [h1, iteratedFDeriv_one_apply]
  | m + 1, g, x, hg, v => by
    let L := evalIteratedGrad m (Fin.tail v)
    have hd_ig : DifferentiableAt ℝ (TauCeti.iteratedGradientChain g m) x :=
      (TauCeti.contDiffAt_iteratedGradientChain hg m (m := 1)
        (by exact_mod_cast (show 1 + m + 1 ≤ m + 1 + 1 by omega))).differentiableAt one_ne_zero
    have hcomp : L (fderiv ℝ (TauCeti.iteratedGradientChain g m) x (v 0)) =
        fderiv ℝ (fun y ↦ L (TauCeti.iteratedGradientChain g m y)) x (v 0) :=
      (congrArg (fun T : E →L[ℝ] ℝ ↦ T (v 0)) (L.hasFDerivAt.comp x hd_ig.hasFDerivAt).fderiv).symm
    have hev : (fun y ↦ L (TauCeti.iteratedGradientChain g m y)) =ᶠ[𝓝 x]
        (fun y ↦ iteratedFDeriv ℝ (m + 1) g y (Fin.tail v)) :=
      (hg.eventually (by simp)).mono fun y hy ↦
        evalIteratedGrad_chain_eq m (hy.of_le (by exact_mod_cast Nat.le_succ (m + 1))) (Fin.tail v)
    rw [evalIteratedGrad, TauCeti.iteratedGradientChain_succ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, hcomp, hev.fderiv_eq,
      (hg.differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self (m + 1))).iteratedFDeriv_succ_apply_left']

/-- **Cube `W^{β, ∞}` to `InInteriorCkHolderClass` rescaling theorem.** If `β ≥ 1`, `R > 0`,
`B, S_β ≥ 0`, `g` is continuous and bounded by `B` on `closedCube z R`, and
`u : TauCeti.Wkp volume (openCubeOpens z R) ∞ β` agrees a.e. with `g` on `openCube z R` with
`‖u‖ ≤ S_β`, then `g ∘ unitToCube z R` belongs to
`InInteriorCkHolderClass z (β - 1) 1 (B + max (2 * R) 1 ^ β * S_β)`. -/
theorem inInteriorCkHolderClass_of_wkp_closedCube {z β : ℕ} (hβ : 1 ≤ β)
    {R S_β B : ℝ} (hR : 0 < R) (hS : 0 ≤ S_β) (hB : 0 ≤ B)
    {g : EuclideanSpace ℝ (Fin z) → ℝ} (hg_cont : ContinuousOn g (closedCube z R))
    (hg_bd : ∀ x ∈ closedCube z R, |g x| ≤ B)
    (u : TauCeti.Wkp volume (openCubeOpens z R) ∞ β)
    (hu_ae : (TauCeti.Wkp.value β u : _ → ℝ) =ᵐ[volume.restrict (openCubeOpens z R)] g)
    (hu_norm : ‖u‖ ≤ S_β) :
    InInteriorCkHolderClass z (β - 1) 1 (B + max (2 * R) 1 ^ β * S_β)
      (g ∘ unitToCube z R) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  simp only [Nat.add_sub_cancel]
  let E := EuclideanSpace ℝ (Fin z)
  let Ω := openCubeOpens z R
  have hΩ_coe : (Ω : Set E) = openCube z R := coe_openCubeOpens z R
  obtain ⟨g₀, hg₀_diff, hg₀_ae⟩ := exists_contDiffOn_ae_eq_wkp_top s u
  have hg_diff : ContDiffOn ℝ s g Ω :=
    hg₀_diff.congr (Measure.eqOn_open_of_ae_eq (hu_ae.symm.trans hg₀_ae) Ω.isOpen
      (hΩ_coe ▸ hg_cont.mono (openCube_subset_closedCube z R)) hg₀_diff.continuousOn)
  have hg_deriv_le : ∀ k ≤ s, ∀ x ∈ openCube z R, ‖iteratedFDeriv ℝ k g x‖ ≤ S_β := by
    intro k hk x hx
    let u_s := TauCeti.Wkp.lowerOrder s u
    have hu_s_ae : (TauCeti.Wkp.value s u_s : E → ℝ) =ᵐ[volume.restrict Ω] g := by
      simpa only [u_s, TauCeti.Wkp.value_succ] using hu_ae
    have hae : ∀ᵐ y ∂volume.restrict Ω, ‖iteratedFDeriv ℝ k g y‖ ≤ S_β :=
      (ae_le_lpNorm_exponent_top
        (TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn s u_s hg_diff hu_s_ae k hk)).mono fun y hy ↦
        hy.trans ((TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn s u_s hg_diff hu_s_ae k hk
          ).trans ((TauCeti.Wkp.norm_lowerOrder_le s u).trans hu_norm))
    by_contra! hgt
    obtain ⟨V, hV_open, hVO⟩ := continuousOn_iff'.mp
      (ContinuousOn.continuousOn_iteratedFDeriv hg_diff Ω.isOpen (by exact_mod_cast hk)).norm
      (Set.Ioi S_β) isOpen_Ioi
    have hpos : volume (V ∩ (Ω : Set E)) ≠ 0 :=
      (hV_open.inter Ω.isOpen).measure_ne_zero volume ⟨x, hVO ▸ ⟨hgt, hΩ_coe ▸ hx⟩⟩
    exact hpos (measure_mono_null (fun y hy ↦ by
      have hy' : y ∈ (fun y ↦ ‖iteratedFDeriv ℝ k g y‖) ⁻¹' Set.Ioi S_β ∩ (Ω : Set E) :=
        hVO.symm ▸ hy
      exact fun h ↦ not_le_of_gt hy'.1 (h hy'.2))
      (ae_iff.mp ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hae)))
  have hg_top_lip : ∀ x ∈ openCube z R, ∀ y ∈ openCube z R,
      ‖iteratedFDeriv ℝ s g x - iteratedFDeriv ℝ s g y‖ ≤ S_β * ‖x - y‖ := by
    cases s with
    | zero =>
      intro x hx y hy
      have hnorm0 : ‖iteratedFDeriv ℝ 0 g x - iteratedFDeriv ℝ 0 g y‖ = |g x - g y| := by
        rw [show iteratedFDeriv ℝ 0 g x - iteratedFDeriv ℝ 0 g y =
            ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ E) (g x - g y) by
            ext; simp [iteratedFDeriv_zero_apply],
          ContinuousMultilinearMap.norm_constOfIsEmpty, Real.norm_eq_abs]
      rw [hnorm0]
      exact (lipschitzOn_closedCube_of_wkp (by omega) hR hg_cont u hu_ae x
        (openCube_subset_closedCube z R hx) y (openCube_subset_closedCube z R hy)).trans
        (mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _))
    | succ m =>
      intro x hx y hy
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      set L := evalIteratedGrad m v
      let φ : E → ℝ := fun p ↦ iteratedFDeriv ℝ (m + 1) g p v
      have hφ_cont : ContinuousOn φ Ω :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) ℝ v).continuous
          |>.comp_continuousOn (ContinuousOn.continuousOn_iteratedFDeriv hg_diff Ω.isOpen (by simp))
      let u_m1 := TauCeti.Wkp.lowerOrder (m + 1) u
      have hu_m1_ae : (TauCeti.Wkp.value (m + 1) u_m1 : E → ℝ) =ᵐ[volume.restrict Ω] g := by
        simpa only [u_m1, TauCeti.Wkp.value_succ] using hu_ae
      have hφ_ae : (fun p ↦ L (TauCeti.Wkp.iteratedGradient m u_m1 p)) =ᵐ[volume.restrict Ω] φ := by
        filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn m u_m1 hg_diff hu_m1_ae,
          ae_restrict_mem Ω.isOpen.measurableSet] with p hp hpΩ
        rw [hp]; exact evalIteratedGrad_chain_eq m (hg_diff.contDiffAt (Ω.isOpen.mem_nhds hpΩ)) v
      have hφ_mem : MemLp φ ∞ (volume.restrict Ω) :=
        memLp_top_of_bound (hφ_cont.aestronglyMeasurable Ω.isOpen.measurableSet)
          (S_β * ∏ r, ‖v r‖) ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun p hp ↦
            ((iteratedFDeriv ℝ (m + 1) g p).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hg_deriv_le (m + 1) le_rfl p (hΩ_coe ▸ hp))
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
      let Dφ : E → E →L[ℝ] ℝ := fun p ↦ L.comp (TauCeti.Wkp.iteratedGradient (m + 1) u p)
      have hD_ae_bd : ∀ᵐ p ∂volume.restrict Ω, ‖Dφ p‖ ≤ (∏ r, ‖v r‖) * S_β :=
        (Lp.ae_norm_le_norm_top (TauCeti.Wkp.iteratedGradient (m + 1) u)).mono fun p hp ↦
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_evalIteratedGrad_le m v)
            (hp.trans ((TauCeti.Wkp.norm_iteratedGradient_le (m + 1) u).trans hu_norm))
            (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      have hD_mem : MemLp Dφ ∞ (volume.restrict Ω) :=
        memLp_top_of_bound
          ((ContinuousLinearMap.compL ℝ E (TauCeti.IteratedGradient E m) ℝ L).continuous
            |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
          ((∏ r, ‖v r‖) * S_β) hD_ae_bd
      obtain ⟨w, hw_val, hw_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
        hφ_mem hD_mem
        (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient m u).clm_comp L).congr_ae hφ_ae)
      have hw_norm : ‖TauCeti.W1p.gradient w‖ ≤ (∏ r, ‖v r‖) * S_β :=
        Lp.norm_top_le_of_ae_bound (by positivity) (by
          filter_upwards [hw_grad, hD_ae_bd] with p hp hbd; rwa [hp, LinearIsometryEquiv.norm_map])
      have hlip := lipschitz_on_open_convex_of_w1p (hΩ_coe ▸ convex_openCube z R)
        hφ_cont w hw_val x (hΩ_coe ▸ hx) y (hΩ_coe ▸ hy)
      rw [sub_apply, Real.norm_eq_abs]
      exact hlip.trans ((mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)).trans_eq (by ring))
  let c_shift : E := WithLp.toLp 2 (fun _ : Fin z ↦ -R)
  have hunit_eq : ∀ y : E, unitToCube z R y = (2 * R) • y + c_shift := fun y ↦ by
    ext i; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitToCube_apply]
    change R * (2 * y i - 1) = (2 * R) * y i + (-R); ring
  have hmaps_closed : Set.MapsTo (unitToCube z R) (unitCube z) (closedCube z R) :=
    fun y hy ↦ mem_closedCube_iff.mpr fun i ↦ by
      have hyi := mem_unitCube_iff.mp hy i
      simp only [unitToCube_apply, Set.mem_Icc]
      exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
  have hmaps_open : Set.MapsTo (unitToCube z R)
      {p : E | ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1} (openCube z R) :=
    fun y hy ↦ mem_openCube_iff.mpr fun i ↦ by
      have hyi := hy i
      simp only [unitToCube_apply, Set.mem_Ioo]
      exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
  have hunit_smooth : ContDiff ℝ (s : ℕ∞) (unitToCube z R) := by
    rw [show unitToCube z R = fun y ↦ (2 * R) • y + c_shift from funext hunit_eq]
    exact (contDiff_const_smul (2 * R)).add contDiff_const
  have hifd : ∀ k y, iteratedFDeriv ℝ k (g ∘ unitToCube z R) y =
      (2 * R) ^ k • iteratedFDeriv ℝ k g (unitToCube z R y) := fun k y ↦ by
    rw [show g ∘ unitToCube z R = fun u ↦ (fun w ↦ g (w + c_shift)) ((2 * R) • u) from
      funext fun u ↦ congrArg g (hunit_eq u)]
    rw [TauCeti.iteratedFDeriv_comp_const_smul_apply (fun w ↦ g (w + c_shift)) (2 * R) y k,
      iteratedFDeriv_comp_add_right, ← hunit_eq y]
  have h2R_le : ∀ k ≤ s + 1, (2 * R) ^ k ≤ max (2 * R) 1 ^ (s + 1) := fun k hk ↦
    (pow_le_pow_left₀ (by positivity) (le_max_left _ _) k).trans
      (pow_le_pow_right₀ (le_max_right _ _) hk)
  rw [inInteriorCkHolderClass_iff]; refine ⟨
    hg_cont.comp hunit_smooth.continuous.continuousOn hmaps_closed,
    fun y hy ↦ (hg_bd _ (hmaps_closed hy)).trans
      (by linarith [show 0 ≤ max (2 * R) 1 ^ (s + 1) * S_β by positivity]),
    (hΩ_coe ▸ hg_diff).comp hunit_smooth.contDiffOn hmaps_open,
    fun k hk y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hifd k y, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (h2R_le k (by omega)) (hg_deriv_le k hk _ (hmaps_open hy))
      (norm_nonneg _) (by positivity)).trans (by linarith)
  · rw [hifd s x, hifd s y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.rpow_one]
    have hdiff : ‖unitToCube z R x - unitToCube z R y‖ = (2 * R) * ‖x - y‖ := by
      rw [hunit_eq x, hunit_eq y, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    have hbound := mul_le_mul_of_nonneg_left
      ((hg_top_lip _ (hmaps_open hx) _ (hmaps_open hy)).trans_eq (by rw [hdiff]))
      (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * R) s)
    rw [show (2 * R) ^ s * (S_β * ((2 * R) * ‖x - y‖)) = (2 * R) ^ (s + 1) * S_β * ‖x - y‖ by
      rw [pow_succ]; ring] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (h2R_le (s + 1) le_rfl) hS).trans (by linarith)) (norm_nonneg _))

private lemma sq_le_two_pow_of_ge_four : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by norm_num
  | n + 5, _ => by
    have ih := sq_le_two_pow_of_ge_four (n + 4) (by omega)
    have : 2 ^ (n + 5) = 2 * 2 ^ (n + 4) := by rw [pow_succ]; ring
    nlinarith

private lemma yarotsky_budget_error_le {z β C_P W Q K m : ℕ} {C_err0 : ℝ}
    (hz : 1 ≤ z) (hβ : 1 ≤ β) (hCP : 1 ≤ C_P) (hW16 : 16 ≤ W) (hK4 : 4 ≤ K)
    (hCerr0 : 0 < C_err0) (hQ : Q = W / (2 * C_P)) (hK1_gt : Q < (K + 1) ^ z)
    (hm : m = β * (Nat.log 2 W + 1)) :
    C_err0 * ((K : ℝ) ^ (-(β : ℝ)) + (4⁻¹ : ℝ) ^ m) ≤
      (C_err0 * ((2 : ℝ) ^ β * ((2 * (C_P : ℝ)) ^ ((β : ℝ) / (z : ℝ))) + 1)) *
        ((W : ℝ) / Real.log (W : ℝ)) ^ (-(β : ℝ) / (z : ℝ)) := by
  have hWpos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hCP_r : (0 : ℝ) < 2 * (C_P : ℝ) := by positivity
  have hK_low : (W : ℝ) / (2 * (C_P : ℝ)) < (2 * (K : ℝ)) ^ z := by
    have hQ1 : (W : ℝ) / (2 * (C_P : ℝ)) < (Q : ℝ) + 1 := by
      have hlt : W < (Q + 1) * (2 * C_P) := by
        rw [hQ, mul_comm]; exact Nat.lt_mul_div_succ W (by omega)
      rw [div_lt_iff₀ hCP_r]; exact_mod_cast hlt
    have hK1_le : (Q : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) ^ z := by exact_mod_cast hK1_gt
    have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have h2K : ((K + 1 : ℕ) : ℝ) ^ z ≤ (2 * (K : ℝ)) ^ z :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) z
    linarith
  have hK_pow : (K : ℝ) ^ (-(β : ℝ)) ≤
      (2 : ℝ) ^ β * (2 * (C_P : ℝ)) ^ ((β : ℝ) / (z : ℝ)) * (W : ℝ) ^ (-(β : ℝ) / (z : ℝ)) := by
    have h1 : ((W : ℝ) / (2 * (C_P : ℝ))) ^ ((1 : ℝ) / (z : ℝ)) ≤ 2 * (K : ℝ) := by
      have hlt :=
        Real.rpow_le_rpow (by positivity) hK_low.le (by positivity : (0 : ℝ) ≤ 1 / (z : ℝ))
      rwa [← Real.rpow_natCast (2 * (K : ℝ)) z, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by exact_mod_cast (by omega : z ≠ 0)), Real.rpow_one] at hlt
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr (Nat.cast_nonneg β))
    rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hKpos.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      Real.div_rpow hWpos.le hCP_r.le,
      show (1 / (z : ℝ)) * -(β : ℝ) = -(β : ℝ) / (z : ℝ) by ring] at h2
    have h2' := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) β)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2'
    refine h2'.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hCP_r.le, neg_div, neg_neg]; ring
  have h4m_le : (4⁻¹ : ℝ) ^ m ≤ (W : ℝ) ^ (-(β : ℝ) / (z : ℝ)) := by
    have hW_lt : (W : ℝ) < (2 : ℝ) ^ (Nat.log 2 W + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) W
    have h4m_eq : (4⁻¹ : ℝ) ^ m = (((2 : ℝ) ^ (Nat.log 2 W + 1)) ^ (2 * β))⁻¹ := by
      rw [inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      congr 2; rw [hm]; ring
    have hinv : (4⁻¹ : ℝ) ^ m ≤ (W : ℝ) ^ (-(β : ℝ)) := by
      rw [h4m_eq, Real.rpow_neg hWpos.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ hWpos.le hW_lt.le β).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)))
    have hexp : -(β : ℝ) ≤ -(β : ℝ) / (z : ℝ) := by
      rw [neg_div]; linarith [div_le_self (Nat.cast_nonneg β) (by exact_mod_cast hz : (1 : ℝ) ≤ z)]
    exact hinv.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ W)) hexp)
  have hlog_gt1 : (1 : ℝ) < Real.log (W : ℝ) := by
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ W)))
  have hW_rpow : (W : ℝ) ^ (-(β : ℝ) / (z : ℝ)) ≤
      ((W : ℝ) / Real.log (W : ℝ)) ^ (-(β : ℝ) / (z : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (div_le_self hWpos.le hlog_gt1.le)
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  calc C_err0 * ((K : ℝ) ^ (-(β : ℝ)) + (4⁻¹ : ℝ) ^ m)
      ≤ C_err0 * (((2 : ℝ) ^ β * (2 * (C_P : ℝ)) ^ ((β : ℝ) / (z : ℝ)) + 1) *
          (W : ℝ) ^ (-(β : ℝ) / (z : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith [hK_pow, h4m_le]) hCerr0.le
    _ = (C_err0 * ((2 : ℝ) ^ β * ((2 * (C_P : ℝ)) ^ ((β : ℝ) / (z : ℝ))) + 1)) *
          (W : ℝ) ^ (-(β : ℝ) / (z : ℝ)) := by ring
    _ ≤ (C_err0 * ((2 : ℝ) ^ β * ((2 * (C_P : ℝ)) ^ ((β : ℝ) / (z : ℝ))) + 1)) *
          ((W : ℝ) / Real.log (W : ℝ)) ^ (-(β : ℝ) / (z : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_rpow (by positivity)

/-- **Parameter-budget uniform ReLU approximation theorem for `W^{β, ∞}` functions on cubes.**
For `z ≥ 1`, `β ≥ 1`, `R > 0`, `S_β ≥ 0`, `B > 0`, there exist constants `C_app > 0`, `C_D : ℕ`,
and `W₀ ≥ 3` depending only on `(z, β, R, S_β, B)` such that for every `W ≥ W₀`,
`D ≥ C_D * (Nat.log 2 W + 1)`, and every continuous `g` bounded by `B` on `closedCube z R`
admitting `u : TauCeti.Wkp volume (openCubeOpens z R) ∞ β` with `u =ᵐ g` and `‖u‖ ≤ S_β`, there is
a ReLU network `Φ : ANN` (`inDim = z`, `outDim = 1`, `length ≤ D`, `paramCount ≤ W`, global bound
`≤ B`) achieving uniform error `≤ C_app * (W / log W) ^ (-β / z)` on `closedCube z R`. -/
theorem exists_ann_wkp_cube_yarotsky_approx {z β : ℕ} (hz : 1 ≤ z) (hβ : 1 ≤ β)
    {R S_β B : ℝ} (hR : 0 < R) (hS : 0 ≤ S_β) (hB : 0 < B) :
    ∃ (C_app : ℝ) (C_D W₀ : ℕ), 0 < C_app ∧ 3 ≤ W₀ ∧
      ∀ {W D : ℕ}, W₀ ≤ W → C_D * (Nat.log 2 W + 1) ≤ D →
      ∀ {g : EuclideanSpace ℝ (Fin z) → ℝ},
        ContinuousOn g (closedCube z R) →
        (∀ x ∈ closedCube z R, |g x| ≤ B) →
        (∃ u : TauCeti.Wkp volume (openCubeOpens z R) ∞ β,
          (TauCeti.Wkp.value β u : _ → ℝ) =ᵐ[volume.restrict (openCubeOpens z R)] g ∧
          ‖u‖ ≤ S_β) →
        ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
          Φ.length ≤ D ∧ Φ.paramCount ≤ W ∧
          (∀ x : EuclideanSpace ℝ (Fin z), |Φ.realizeAt relu hin hout x.ofLp 0| ≤ B) ∧
          (∀ x ∈ closedCube z R,
            |Φ.realizeAt relu hin hout x.ofLp 0 - g x| ≤
              C_app * ((W : ℝ) / Real.log (W : ℝ)) ^ (-(β : ℝ) / (z : ℝ))) ∧
          (∀ x ∈ closedCube z R,
            |max (-B) (min B (Φ.realizeAt relu hin hout x.ofLp 0)) - g x| ≤
              C_app * ((W : ℝ) / Real.log (W : ℝ)) ^ (-(β : ℝ) / (z : ℝ))) := by
  let s : ℕ := β - 1
  have hs1 : s + 1 = β := Nat.sub_add_cancel hβ
  let B₀ : ℝ := B + max (2 * R) 1 ^ β * S_β
  have hB₀ : 0 < B₀ := by positivity
  let M : ℕ := taylorTermCount z s
  let U : ℕ := M * (2 * s + 12) + 2
  let D₀ : ℕ := M + 3 * z + 6
  let C_L : ℕ := z * (2 * z + 1) + 3 * s + 13
  let C_P0 : ℕ :=
    2 * (2 * z + 1) ^ 2 *
      (2 * (U * (M + z + 1) + 2 * (U ^ 2 + U) * (s + 1) + U + 1) + 140 * D₀ ^ 2) +
      128 * (z + 1) ^ 4
  let C_P : ℕ := 2 * C_P0 + 14
  have hCP_pos : 1 ≤ C_P := Nat.le_add_left 1 _
  let C_err0 : ℝ := ((3 * Real.sqrt (z : ℝ)) ^ (s + 1) + (M : ℝ) * ((s + 1 : ℕ) : ℝ)) * B₀
  have hCerr0_pos : 0 < C_err0 := by
    have : (0 : ℝ) < Real.sqrt (z : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hz)
    positivity
  let C_app : ℝ := C_err0 * ((2 : ℝ) ^ β * ((2 * (C_P : ℝ)) ^ ((β : ℝ) / (z : ℝ))) + 1)
  let C_D : ℕ := (C_L + 2) * (β + 1)
  let W₀ : ℕ := max (max 16 (2 * C_P * 4 ^ z)) ((16 * C_P * β) ^ 2)
  refine ⟨C_app, C_D, W₀, by positivity,
    le_trans (by decide : 3 ≤ 16) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro W D hW hD g hg_cont hg_bd ⟨u, hu_ae, hu_norm⟩
  have hW16 : 16 ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hW_4z : 2 * C_P * 4 ^ z ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  have hW_sq : (16 * C_P * β) ^ 2 ≤ W := le_trans (le_max_right _ _) hW
  let m : ℕ := β * (Nat.log 2 W + 1)
  let Q : ℕ := W / (2 * C_P)
  have hQ_ge : 4 ^ z ≤ Q := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hCP_pos)).mpr
    (by simpa [mul_comm] using hW_4z)
  let K : ℕ := Nat.findGreatest (fun k ↦ k ^ z ≤ Q) Q
  have hK4 : 4 ≤ K := Nat.le_findGreatest
    ((Nat.le_self_pow (by omega : z ≠ 0) 4).trans hQ_ge) hQ_ge
  have hKz_le : K ^ z ≤ Q := Nat.findGreatest_spec (P := fun k ↦ k ^ z ≤ Q) (Nat.zero_le Q)
    (by rw [Nat.zero_pow (by omega : 0 < z)]; exact Nat.zero_le Q)
  have hK1_gt : Q < (K + 1) ^ z := by
    by_cases hKQ : K + 1 ≤ Q
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun k ↦ k ^ z ≤ Q)
        (Nat.lt_succ_self K) hKQ)
    · exact (by omega : Q < K + 1).trans_le (Nat.le_self_pow (by omega : z ≠ 0) (K + 1))
  have hf :=
    inInteriorCkHolderClass_of_wkp_closedCube hβ hR hS hB.le hg_cont hg_bd u hu_ae hu_norm
  obtain ⟨Φ₀, hin₀, hout₀, hlen₀, hpc₀, -, herr₀⟩ :=
    exists_ann_interiorCkHolder_uniform_approx hz hK4 (Nat.mul_pos hβ (Nat.succ_pos _))
      zero_lt_one le_rfl hB₀ hf
  change Φ₀.length ≤ C_L * (m + 1) at hlen₀
  change Φ₀.paramCount ≤ C_P0 * (K ^ z + m + 1) at hpc₀
  let A_mat : Matrix (Fin z) (Fin z) ℝ := Matrix.of fun i j ↦ if i = j then (2 * R)⁻¹ else 0
  let b_vec : Fin z → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let Φ₁ : ANN := Φ₀.comp (ANN.affineANN A_mat b_vec) (by rw [hin₀, ANN.outDim_affineANN])
  have hΦ₁_in : Φ₁.inDim = z := rfl
  have hΦ₁_out : Φ₁.outDim = 1 := hout₀
  have hΦ₁_dims : Φ₁.dims = Φ₀.dims := by
    rw [ANN.dims_comp, ANN.dims_affineANN, List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_singleton, List.singleton_append]
    cases hd : Φ₀.dims with
    | nil =>
      have hlen_d := congrArg List.length hd; rw [ANN.length_dims] at hlen_d; simp at hlen_d
    | cons a l =>
      have ha : a = z := by
        have h0 := ANN.dimAt_def Φ₀ 0; rw [ANN.dimAt_zero, hin₀, hd] at h0; exact h0.symm
      subst ha; rfl
  have hΦ₁_len : Φ₁.length = Φ₀.length := by
    rw [ANN.length_comp, ANN.length_affineANN]; have := Φ₀.one_le_length; omega
  have hΦ₁_pc : Φ₁.paramCount = Φ₀.paramCount := ANN.paramCount_eq_of_dims_eq hΦ₁_dims
  let Φ : ANN := ANN.concRelu (ANN.clipRelu B) Φ₁ (ANN.inDim_clipRelu B) hΦ₁_out
  have hin : Φ.inDim = z := by rw [ANN.inDim_concRelu]; exact hΦ₁_in
  have hout : Φ.outDim = 1 := by rw [ANN.outDim_concRelu, ANN.outDim_clipRelu]
  have hΦ_eval : ∀ x : EuclideanSpace ℝ (Fin z),
      Φ.realizeAt relu hin hout x.ofLp 0 =
        max (-B) (min B (Φ₀.realizeAt relu hin₀ hout₀ (cubeToUnit z R x).ofLp 0)) := fun x ↦ by
    have h1 := congrFun (ANN.realizeAt_concRelu (ANN.clipRelu B) Φ₁ (ANN.inDim_clipRelu B)
      (ANN.outDim_clipRelu B) hΦ₁_in hΦ₁_out x.ofLp) 0
    have h2 : Φ₁.realizeAt relu hΦ₁_in hΦ₁_out x.ofLp =
        Φ₀.realizeAt relu hin₀ hout₀ ((ANN.affineANN A_mat b_vec).realizeAt relu
          (ANN.inDim_affineANN A_mat b_vec) (ANN.outDim_affineANN A_mat b_vec) x.ofLp) :=
      ANN.realizeAt_comp Φ₀ (ANN.affineANN A_mat b_vec) _ relu _ _ hin₀ hout₀ x.ofLp
    have haff : (ANN.affineANN A_mat b_vec).realizeAt relu (ANN.inDim_affineANN A_mat b_vec)
        (ANN.outDim_affineANN A_mat b_vec) x.ofLp = (cubeToUnit z R x).ofLp := by
      ext i
      change (ANN.affineANN A_mat b_vec).realize relu x.ofLp i = (cubeToUnit z R x).ofLp i
      rw [ANN.realize_affineANN, cubeToUnit_def]
      simp only [A_mat, b_vec, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
      field_simp [hR.ne']
    rw [h1, ANN.realizeAt_clipRelu hB.le, h2, haff]
  have hΦ_bd : ∀ x : EuclideanSpace ℝ (Fin z),
      |Φ.realizeAt relu hin hout x.ofLp 0| ≤ B := fun x ↦ by
    rw [hΦ_eval x]; exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hlog_ge4 : 4 ≤ Nat.log 2 W := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; exact hW16
  have hlog_sq : (Nat.log 2 W) ^ 2 ≤ W :=
    (sq_le_two_pow_of_ge_four (Nat.log 2 W) hlog_ge4).trans
      (Nat.pow_log_le_self 2 (by omega : W ≠ 0))
  have hm_bd : C_P * (m + 1) ≤ W / 2 := by
    have h1 : m + 1 ≤ 2 * β * Nat.log 2 W := by
      have hadd : m + 1 ≤ β * (Nat.log 2 W + 1) + β := Nat.add_le_add_left hβ _
      have hmul : β * (Nat.log 2 W + 1) + β = β * (Nat.log 2 W + 2) := by ring
      have hlog2 : Nat.log 2 W + 2 ≤ 2 * Nat.log 2 W := by omega
      calc m + 1 ≤ β * (Nat.log 2 W + 2) := hadd.trans_eq hmul
        _ ≤ β * (2 * Nat.log 2 W) := Nat.mul_le_mul_left β hlog2
        _ = 2 * β * Nat.log 2 W := by ring
    have h2 : 2 * C_P * (m + 1) ≤ 4 * C_P * β * Nat.log 2 W :=
      (Nat.mul_le_mul_left (2 * C_P) h1).trans_eq (by ring)
    have h16 : (4 * C_P * β) ^ 2 ≤ W :=
      (Nat.pow_le_pow_left (by
        simpa [mul_assoc] using Nat.mul_le_mul_right (C_P * β) (by decide : 4 ≤ 16)) 2).trans hW_sq
    have h3 : (2 * C_P * (m + 1)) ^ 2 ≤ W ^ 2 := by
      calc (2 * C_P * (m + 1)) ^ 2 ≤ (4 * C_P * β * Nat.log 2 W) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = (4 * C_P * β) ^ 2 * (Nat.log 2 W) ^ 2 := by ring
        _ ≤ W * W := Nat.mul_le_mul h16 hlog_sq
        _ = W ^ 2 := (sq W).symm
    have h4 : 2 * C_P * (m + 1) ≤ W := by
      by_contra! hgt; have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0); omega
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm, ← mul_assoc]; exact h4)
  have hmain_err : ∀ x ∈ closedCube z R,
      |Φ.realizeAt relu hin hout x.ofLp 0 - g x| ≤
        C_app * ((W : ℝ) / Real.log (W : ℝ)) ^ (-(β : ℝ) / (z : ℝ)) := fun x hx ↦ by
    have hy_unit : cubeToUnit z R x ∈ unitCube z := mem_unitCube_iff.mpr fun i ↦ by
      have hxi := mem_closedCube_iff.mp hx i
      simp only [cubeToUnit_apply, Set.mem_Icc]
      have hlo : -1 ≤ x i / R := by rw [le_div_iff₀ hR]; linarith [hxi.1]
      have hhi : x i / R ≤ 1 := (div_le_one hR).mpr hxi.2
      exact ⟨by linarith, by linarith⟩
    have hunit_cube : unitToCube z R (cubeToUnit z R x) = x := by
      ext i; simp only [unitToCube_apply, cubeToUnit_apply]; field_simp [hR.ne']; ring
    have herr_x : |Φ.realizeAt relu hin hout x.ofLp 0 - g x| ≤
        C_err0 * ((K : ℝ) ^ (-(β : ℝ)) + (4⁻¹ : ℝ) ^ m) := by
      rw [hΦ_eval x]
      have hc := ANN.abs_realizeAt_clipRelu_sub_le hB.le
        ![Φ₀.realizeAt relu hin₀ hout₀ (cubeToUnit z R x).ofLp 0] (hg_bd x hx)
      rw [ANN.realizeAt_clipRelu hB.le] at hc
      have h0 := herr₀ (cubeToUnit z R x) hy_unit
      rw [Function.comp_apply, hunit_cube,
        show ((s : ℝ) + (1 : ℝ)) = (β : ℝ) by exact_mod_cast hs1] at h0
      exact hc.trans h0
    exact herr_x.trans (yarotsky_budget_error_le hz hβ hCP_pos hW16 hK4 hCerr0_pos rfl hK1_gt rfl)
  refine ⟨Φ, hin, hout, ?_, ?_, hΦ_bd, hmain_err, fun x hx ↦ ?_⟩
  · rw [ANN.length_concRelu, ANN.length_clipRelu, hΦ₁_len]
    have hm1_le : m + 1 ≤ (β + 1) * (Nat.log 2 W + 1) := by
      dsimp [m]; nlinarith [Nat.succ_pos (Nat.log 2 W)]
    calc 2 + Φ₀.length ≤ 2 * (m + 1) + C_L * (m + 1) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right 2 (Nat.succ_pos m)) hlen₀
      _ = (C_L + 2) * (m + 1) := by ring
      _ ≤ (C_L + 2) * ((β + 1) * (Nat.log 2 W + 1)) := Nat.mul_le_mul_left _ hm1_le
      _ = C_D * (Nat.log 2 W + 1) := by ring
      _ ≤ D := hD
  · have hpc_c := ANN.paramCount_concRelu_le (ANN.clipRelu B) Φ₁ (ANN.inDim_clipRelu B) hΦ₁_out
    rw [ANN.paramCount_clipRelu, hΦ₁_pc] at hpc_c
    have hKz_W : C_P * K ^ z ≤ W / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by
        have h1 : 2 * C_P * K ^ z ≤ 2 * C_P * Q := Nat.mul_le_mul_left _ hKz_le
        have h2 : 2 * C_P * Q ≤ W := Nat.mul_div_le W (2 * C_P)
        rw [mul_comm, ← mul_assoc]; exact h1.trans h2)
    have h1 : 2 * (7 + Φ₀.paramCount) ≤ C_P * (K ^ z + m + 1) := by
      have h14 : 14 ≤ 14 * (K ^ z + m + 1) := Nat.le_mul_of_pos_right 14 (Nat.succ_pos _)
      have h2p : 2 * Φ₀.paramCount ≤ 2 * C_P0 * (K ^ z + m + 1) :=
        (Nat.mul_le_mul_left 2 hpc₀).trans_eq (by ring)
      dsimp [C_P]; linarith
    calc Φ.paramCount ≤ C_P * (K ^ z + m + 1) := hpc_c.trans h1
      _ = C_P * K ^ z + C_P * (m + 1) := by ring
      _ ≤ W / 2 + W / 2 := Nat.add_le_add hKz_W hm_bd
      _ ≤ W := by omega
  · have h := abs_le.mp (hΦ_bd x); rw [min_eq_right h.2, max_eq_right h.1]; exact hmain_err x hx

end NeuralNetwork

end

end
