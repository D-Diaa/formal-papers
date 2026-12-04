/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicSpaceLimit
public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicBernstein
import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicL1Stability
import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicEnergyBounds
import PaperLib.Analysis.ParabolicCauchyRegularity.LinearParabolicSolver
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Linear divergence-form parabolic flow on `X_d`

For a uniformly elliptic diffusion family `A(y, v)` satisfying `DiffusionBoundsOn U K A lam Lam C_A`
and a Lipschitz parameter curve `y : [t₀, t₁] → K`, this module constructs the linear parabolic
evolution flow on the nonnegative cone of `X_d = L¹₁(ℝ^d) ∩ H¹(ℝ^d)` and proves the `L_y`- and
`H¹`-independent two-curve stability estimate in `weightedSpaceLNorm 1`.

## Main declarations

- `TauCeti.PDE.weightedFlowBoundConst`, `TauCeti.PDE.weightedFlowStabConst`: explicit
  horizon-dependent growth and two-curve stability constants, with positivity, nonnegativity,
  and horizon-monotonicity lemmas (`l1StabilityConst_mono`, `weightedFlowStabConst_mono`, etc.).
- `TauCeti.PDE.LinearParabolicFlow`: bundled solution structure on `[t₀, t₁]` encoding the initial
  datum, `X_d`-membership, a.e. nonnegativity, `X_d`-continuity, and weak parabolic solvability.
- `TauCeti.PDE.exists_linearParabolicFlow`: existence of a `LinearParabolicFlow` on `[t₀, t₁]` with
  the `L_y`-independent `weightedSpaceLNorm 1` growth bound.
- `TauCeti.PDE.linearParabolicFlow_weightedSpaceLNorm_sub_le`: `L_y`- and `H¹`-independent
  two-curve stability estimate in `weightedSpaceLNorm 1`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.SpecialFunctions PaperLib.PDE
open PaperLib.Analysis.ParabolicCauchyRegularity
open scoped ENNReal NNReal Topology InnerProductSpace Matrix

/-- The weighted `L¹_γ ∩ L²` seminorm of the zero function vanishes. -/
theorem weightedSpaceLNorm_zero {d : ℕ} (γ : ℝ) :
    weightedSpaceLNorm γ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  rw [(memWeightedSpaceL_zero γ).weightedSpaceLNorm_eq_toReal, weightedSpaceLENorm_apply]; simp

/-! ### 1. Quantitative flow constants -/

/-- Horizon-dependent `L¹₁ ∩ L²` growth constant for the linear parabolic flow. -/
def weightedFlowBoundConst (d : ℕ) (Lam C_A T : ℝ) : ℝ :=
  Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * T)

/-- Unfolding identity for `weightedFlowBoundConst`. -/
@[simp]
theorem weightedFlowBoundConst_apply (d : ℕ) (Lam C_A T : ℝ) :
    weightedFlowBoundConst d Lam C_A T = Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * T) := by rfl

/-- Strict positivity of `weightedFlowBoundConst`. -/
theorem weightedFlowBoundConst_pos (d : ℕ) (Lam C_A T : ℝ) :
    0 < weightedFlowBoundConst d Lam C_A T := Real.exp_pos _

/-- Lower bound `1 ≤ weightedFlowBoundConst` for `Lam, C_A, T ≥ 0`. -/
theorem one_le_weightedFlowBoundConst (d : ℕ) {Lam C_A T : ℝ}
    (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT : 0 ≤ T) :
    1 ≤ weightedFlowBoundConst d Lam C_A T := Real.one_le_exp (by positivity)

/-- Horizon monotonicity of `weightedFlowBoundConst` for `Lam, C_A ≥ 0`. -/
theorem weightedFlowBoundConst_mono (d : ℕ) {Lam C_A T₁ T₂ : ℝ}
    (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT : T₁ ≤ T₂) :
    weightedFlowBoundConst d Lam C_A T₁ ≤ weightedFlowBoundConst d Lam C_A T₂ :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT (by positivity))

/-- `L_y`- and `H¹`-independent two-curve stability constant in `weightedSpaceLNorm 1`. -/
def weightedFlowStabConst (d : ℕ) (lam Lam C_A T : ℝ) : ℝ :=
  (l1StabilityConst d lam Lam C_A T + (d : ℝ) / lam) * C_A

/-- Unfolding identity for `weightedFlowStabConst`. -/
@[simp]
theorem weightedFlowStabConst_apply (d : ℕ) (lam Lam C_A T : ℝ) :
    weightedFlowStabConst d lam Lam C_A T =
      (l1StabilityConst d lam Lam C_A T + (d : ℝ) / lam) * C_A := by rfl

/-- Horizon monotonicity of `l1StabilityConst` for `lam > 0` and `Lam, C_A, T₁ ≥ 0`. -/
theorem l1StabilityConst_mono (d : ℕ) {lam Lam C_A T₁ T₂ : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) :
    l1StabilityConst d lam Lam C_A T₁ ≤ l1StabilityConst d lam Lam C_A T₂ := by
  have hB1 := bernsteinConst_nonneg d lam Lam C_A T₁
  have hB := bernsteinConst_mono (d := d) hlam hLam hCA hT₁ hT
  have hB2 := hB1.trans hB
  have hE1 : 0 ≤ l1GradExponent d lam Lam C_A T₁ := by rw [l1GradExponent_apply]; positivity
  have hE : l1GradExponent d lam Lam C_A T₁ ≤ l1GradExponent d lam Lam C_A T₂ := by
    rw [l1GradExponent_apply, l1GradExponent_apply]
    exact pow_le_pow_left₀ (by positivity) (by
      linarith [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 16 * (d : ℝ) ^ 2 * C_A)]) 2
  have hG1 := l1GradConst_nonneg d lam Lam C_A T₁
  have hG : l1GradConst d lam Lam C_A T₁ ≤ l1GradConst d lam Lam C_A T₂ := by
    rw [l1GradConst_apply, l1GradConst_apply]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul hE hT hT₁ (hE1.trans hE)))
      (Real.exp_pos _).le (by positivity)
  rw [l1StabilityConst_apply, l1StabilityConst_apply]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hG hG1 (by positivity)

/-- Horizon monotonicity of `weightedFlowStabConst` for `lam > 0` and `Lam, C_A, T₁ ≥ 0`. -/
theorem weightedFlowStabConst_mono (d : ℕ) {lam Lam C_A T₁ T₂ : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) :
    weightedFlowStabConst d lam Lam C_A T₁ ≤ weightedFlowStabConst d lam Lam C_A T₂ := by
  rw [weightedFlowStabConst_apply, weightedFlowStabConst_apply]
  exact mul_le_mul_of_nonneg_right (by linarith [l1StabilityConst_mono d hlam hLam hCA hT₁ hT]) hCA

/-- Nonnegativity of `weightedFlowStabConst` for `lam > 0` and `Lam, C_A, T ≥ 0`. -/
theorem weightedFlowStabConst_nonneg (d : ℕ) {lam Lam C_A T : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT : 0 ≤ T) :
    0 ≤ weightedFlowStabConst d lam Lam C_A T := by
  have h0 : 0 ≤ weightedFlowStabConst d lam Lam C_A 0 := by
    have := l1StabilityConst_nonneg d lam Lam C_A 0; rw [weightedFlowStabConst_apply]; positivity
  exact h0.trans (weightedFlowStabConst_mono d hlam hLam hCA le_rfl hT)

/-! ### 2. Weak PDE and `X_d`-continuity of regularized forward solutions -/

private lemma gradient_apply_eq_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    gradient f x i = partialDeriv i f x := by
  rw [partialDeriv_apply, ← gradient_inner_eq_fderiv hf, EuclideanSpace.inner_single_right,
    one_mul, conj_trivial]

private lemma decayingForwardSolution_isWeakParabolicDivSolutionOnIoo {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g) :
    IsWeakParabolicDivSolutionOnIoo t₀ t₁
      (fun t v ↦ mollifyDiffusion (mollifierBump d hε) (A (y t)) v) sol.u := by
  set T : ℝ := t₁ - t₀
  let uS : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s v ↦ sol.u (t₀ + s) v
  let AS : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun s v ↦ mollifyDiffusion (mollifierBump d hε) (A (y (t₀ + s))) v
  have hslab_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      slabMk p.2 (projIcc t₀ t₁ ht.le (t₀ + p.1))) :=
    continuous_slabMk.comp (continuous_snd.prodMk
      ((continuous_projIcc (a := t₀) (b := t₁) (h := ht.le)).comp
        (continuous_const.add continuous_fst)))
  have hbr_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket p.2 ^ (-((d : ℝ) + 3))) :=
    (contDiff_japaneseBracket_rpow (-((d : ℝ) + 3))).continuous.comp continuous_snd
  have hderiv_uS : ∀ s ∈ Ioo 0 T, ∀ v, HasDerivAt (fun τ ↦ uS τ v) (sol.ut (t₀ + s) v) s :=
    fun s hs v ↦ by
      have hmem : t₀ + s ∈ Ioo t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa only [uS, Function.comp_def, mul_one] using
        (sol.hasDerivAt_u v hmem).comp s ((hasDerivAt_id s).const_add t₀)
  have hclass : IsClassicalParabolicDivSolutionOn T AS uS := by
    refine ⟨fun s _ ↦ sol.contDiff_u (t₀ + s),
      fun s hs v ↦ (hderiv_uS s hs v).differentiableAt, ?_, ?_, ?_, ?_⟩
    · refine Continuous.continuousOn ?_
      rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ uS p.1 p.2) = fun p ↦
          japaneseBracket p.2 ^ (-((d : ℝ) + 3)) *
            sol.v (slabMk p.2 (projIcc t₀ t₁ ht.le (t₀ + p.1))) from
        funext fun p ↦ sol.u_apply (t₀ + p.1) p.2]
      exact hbr_cont.mul ((valueL sol.v).continuous.comp hslab_cont)
    · refine ContinuousOn.congr (Continuous.continuousOn ?_)
        (fun p hp ↦ (hderiv_uS p.1 hp.1 p.2).deriv)
      rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ sol.ut (t₀ + p.1) p.2) = fun p ↦
          japaneseBracket p.2 ^ (-((d : ℝ) + 3)) *
            (timeDerivL sol.v) (slabMk p.2 (projIcc t₀ t₁ ht.le (t₀ + p.1))) from
        funext fun p ↦ sol.ut_apply (t₀ + p.1) p.2]
      exact hbr_cont.mul ((timeDerivL sol.v).continuous.comp hslab_cont)
    · intro i
      refine ContinuousOn.congr (Continuous.continuousOn ?_) fun p _ ↦
        gradient_apply_eq_partialDeriv ((sol.contDiff_u (t₀ + p.1)).differentiable (by simp) p.2) i
      rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          partialDeriv i (sol.u (t₀ + p.1)) p.2) = fun p ↦
          dLogJapaneseBracket (-((d : ℝ) + 3)) i p.2 * japaneseBracket p.2 ^ (-((d : ℝ) + 3)) *
            sol.v (slabMk p.2 (projIcc t₀ t₁ ht.le (t₀ + p.1))) +
          japaneseBracket p.2 ^ (-((d : ℝ) + 3)) *
            sol.dv i (slabMk p.2 (projIcc t₀ t₁ ht.le (t₀ + p.1))) from
        funext fun p ↦ sol.partialDeriv_u_eq i (t₀ + p.1) p.2]
      have hdlog : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          dLogJapaneseBracket (-((d : ℝ) + 3)) i p.2) := by
        simp_rw [← fderiv_logJapaneseBracket_single]
        exact (((contDiff_logJapaneseBracket _).continuous_fderiv (by simp)).clm_apply
          continuous_const).comp continuous_snd
      exact ((hdlog.mul hbr_cont).mul ((valueL sol.v).continuous.comp hslab_cont)).add
        (hbr_cont.mul ((valueL (sol.dv i)).continuous.comp hslab_cont))
    · intro s hs v
      have hmem : t₀ + s ∈ Icc t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [(hderiv_uS s hs v).deriv, sol.ut_eq_div hB hmem (hyK _ hmem) v]
      have hcomp_eq : ∀ i : Fin d,
          (fun w ↦ ((AS s w).toEuclideanLin (gradient (uS s) w)) i) = fun w ↦
            ∑ j : Fin d, mollifyDiffusionEntry (mollifierBump d hε) (A (y (t₀ + s))) i j w *
              partialDeriv j (sol.u (t₀ + s)) w := fun i ↦ funext fun w ↦ by
        simp only [AS, uS, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mollifyDiffusion_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [gradient_apply_eq_partialDeriv ((sol.contDiff_u (t₀ + s)).differentiable (by simp) w) j]
      have hflux_diff :
          DifferentiableAt ℝ (fun w ↦ (AS s w).toEuclideanLin (gradient (uS s) w)) v := by
        have hcomp : ∀ i : Fin d, DifferentiableAt ℝ
            (fun w ↦ ((AS s w).toEuclideanLin (gradient (uS s) w)) i) v := fun i ↦ by
          rw [hcomp_eq i]
          exact DifferentiableAt.fun_sum fun j _ ↦
            ((hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) (hyK _ hmem)
              i j).differentiable (by simp) v).mul
              (((sol.contDiff_partialDeriv_u j (t₀ + s)).differentiable (by simp)) v)
        have hpi : DifferentiableAt ℝ (fun w ↦ (EuclideanSpace.equiv (Fin d) ℝ)
            ((AS s w).toEuclideanLin (gradient (uS s) w))) v := differentiableAt_pi.mpr hcomp
        simpa [Function.comp_def] using
          (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt.comp v hpi
      rw [pointwiseDiv_eq_sum hflux_diff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcomp_eq i, partialDeriv_apply]
  have hH1 : ∀ s ∈ Ioo 0 T, MemWholeSpaceSobolevH1 (uS s) := fun s hs ↦
    (sol.memParabolicInitialSpace_u ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
  have hA_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ AS p.1 p.2 i j) (Ioo 0 T ×ˢ univ) := fun i j ↦ by
    refine ((sol.coeffs.a i j).continuous.comp hslab_cont).continuousOn.congr fun p hp ↦ ?_
    have hmem : t₀ + p.1 ∈ Icc t₀ t₁ := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    simp only [AS, mollifyDiffusion_apply]
    simpa [projIcc_of_mem ht.le hmem] using (sol.coeffs.a_eq i j p.2 ⟨t₀ + p.1, hmem⟩).symm
  have hA_c1 : ∀ s ∈ Ioo 0 T, ∀ i j, ContDiff ℝ 1 (fun w ↦ AS s w i j) := fun s hs i j ↦ by
    have hmem : t₀ + s ∈ Icc t₀ t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa only [AS, mollifyDiffusion_apply] using
      (hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) (hyK _ hmem) i j).of_le (by simp)
  have hsh := ((isWeakParabolicDivSolutionOn_iff_Ioo).mp
    (hclass.isWeakParabolicDivSolutionOn hH1 hA_cont hA_c1)).shift (c := -t₀)
  rw [show (0 : ℝ) - -t₀ = t₀ by ring, show T - -t₀ = t₁ by simp only [T]; ring] at hsh
  have hfunA : (fun t ↦ AS (t + -t₀)) =
      fun t v ↦ mollifyDiffusion (mollifierBump d hε) (A (y t)) v := by
    ext t v i j; simp only [AS]; ring_nf
  have hfunU : (fun t ↦ uS (t + -t₀)) = sol.u := by ext t v; simp only [uS]; ring_nf
  rwa [hfunA, hfunU] at hsh

private lemma decayingForwardSolution_continuousOn_X {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) {t₀' : ℝ} (ht₀' : t₀' ∈ Icc t₀ t₁) :
    Tendsto (fun t ↦ parabolicInitialSpaceNorm (sol.u t - sol.u t₀')) (𝓝[Icc t₀ t₁] t₀') (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := sol.exists_decay_bound
  have hL1 : Tendsto (fun t ↦ ∫ x, japaneseBracket x * |sol.u t x - sol.u t₀' x|)
      (𝓝[Icc t₀ t₁] t₀') (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (F := fun t x ↦ japaneseBracket x * |sol.u t x - sol.u t₀' x|) (f := fun _ ↦ (0 : ℝ))
      (bound := fun x ↦ (2 * C) * japaneseBracket x ^ (-((d : ℝ) + 2)))
      (Eventually.of_forall fun t ↦ (continuous_japaneseBracket.mul
        ((sol.contDiff_u t).continuous.sub
          (sol.contDiff_u t₀').continuous).abs).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with t htmem
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _))]
        have hdiff : |sol.u t x - sol.u t₀' x| ≤ (2 * C) * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
          (abs_sub _ _).trans (by linarith [(hbd t htmem x).1, (hbd t₀' ht₀' x).1])
        calc japaneseBracket x * |sol.u t x - sol.u t₀' x|
            ≤ japaneseBracket x * ((2 * C) * japaneseBracket x ^ (-((d : ℝ) + 3))) :=
              mul_le_mul_of_nonneg_left hdiff (japaneseBracket_nonneg x)
          _ = (2 * C) * (japaneseBracket x ^ (1 : ℝ) * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
              rw [Real.rpow_one]; ring
          _ = (2 * C) * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
              rw [← Real.rpow_add (japaneseBracket_pos x)]; congr 2; ring)
      ((integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul _)
      (Eventually.of_forall fun x ↦ by
        have hcont : Continuous (fun t ↦ japaneseBracket x * |sol.u t x - sol.u t₀' x|) :=
          continuous_const.mul (((sol.continuous_time_fields x).1.sub continuous_const).abs)
        simpa using (hcont.tendsto t₀').mono_left nhdsWithin_le_nhds)
  have hL2 : Tendsto (fun t ↦ ∫ x, (sol.u t x - sol.u t₀' x) ^ 2) (𝓝[Icc t₀ t₁] t₀') (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (F := fun t x ↦ (sol.u t x - sol.u t₀' x) ^ 2) (f := fun _ ↦ (0 : ℝ))
      (bound := fun x ↦ (2 * C) ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3)))
      (Eventually.of_forall fun t ↦ (((sol.contDiff_u t).continuous.sub
        (sol.contDiff_u t₀').continuous).pow 2).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with t htmem
        refine Eventually.of_forall fun x ↦ ?_
        have hdiff : |sol.u t x - sol.u t₀' x| ≤ (2 * C) * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
          (abs_sub _ _).trans (by linarith [(hbd t htmem x).1, (hbd t₀' ht₀' x).1])
        rw [sq]; exact sq_abs_le_rpow_of_decay (by positivity) hdiff hdiff)
      ((integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 3) (by linarith)).const_mul _)
      (Eventually.of_forall fun x ↦ by
        have hcont : Continuous (fun t ↦ (sol.u t x - sol.u t₀' x) ^ 2) :=
          ((sol.continuous_time_fields x).1.sub continuous_const).pow 2
        simpa using (hcont.tendsto t₀').mono_left nhdsWithin_le_nhds)
  have hH1 : Tendsto (fun t ↦ ∫ x, ∑ k : Fin d,
      (partialDeriv k (sol.u t) x - partialDeriv k (sol.u t₀') x) ^ 2)
      (𝓝[Icc t₀ t₁] t₀') (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (F := fun t x ↦ ∑ k : Fin d, (partialDeriv k (sol.u t) x - partialDeriv k (sol.u t₀') x) ^ 2)
      (f := fun _ ↦ (0 : ℝ))
      (bound := fun x ↦ ((d : ℝ) * (2 * C) ^ 2) * japaneseBracket x ^ (-((d : ℝ) + 3)))
      (Eventually.of_forall fun t ↦ (continuous_finsetSum _ fun k _ ↦
        ((sol.contDiff_partialDeriv_u k t).continuous.sub
          (sol.contDiff_partialDeriv_u k t₀').continuous).pow 2).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with t htmem
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ k : Fin d, (partialDeriv k (sol.u t) x - partialDeriv k (sol.u t₀') x) ^ 2
            ≤ ∑ _k : Fin d, (2 * C) ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [sq, ← Real.norm_of_nonneg (mul_self_nonneg _)]
                have hdiff : |partialDeriv k (sol.u t) x - partialDeriv k (sol.u t₀') x| ≤
                    (2 * C) * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
                  (abs_sub _ _).trans
                    (by linarith [(hbd t htmem x).2.2.1 k, (hbd t₀' ht₀' x).2.2.1 k])
                exact sq_abs_le_rpow_of_decay (by positivity) hdiff hdiff
          _ = ((d : ℝ) * (2 * C) ^ 2) * japaneseBracket x ^ (-((d : ℝ) + 3)) := by simp [mul_assoc])
      ((integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 3) (by linarith)).const_mul _)
      (Eventually.of_forall fun x ↦ by
        have hcont : Continuous (fun t ↦ ∑ k : Fin d,
            (partialDeriv k (sol.u t) x - partialDeriv k (sol.u t₀') x) ^ 2) :=
          continuous_finsetSum _ fun k _ ↦
            (((sol.continuous_time_fields x).2.2.1 k).sub continuous_const).pow 2
        simpa using (hcont.tendsto t₀').mono_left nhdsWithin_le_nhds)
  have hsum : Tendsto (fun t ↦ (∫ x, japaneseBracket x * |sol.u t x - sol.u t₀' x|) +
      Real.sqrt (∫ x, (sol.u t x - sol.u t₀' x) ^ 2) +
      Real.sqrt (∫ x, ∑ k : Fin d,
        (partialDeriv k (sol.u t) x - partialDeriv k (sol.u t₀') x) ^ 2))
      (𝓝[Icc t₀ t₁] t₀') (𝓝 0) := by
    simpa [Real.sqrt_zero] using (hL1.add ((Real.continuous_sqrt.tendsto 0).comp hL2)).add
      ((Real.continuous_sqrt.tendsto 0).comp hH1)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t htmem
  exact (parabolicInitialSpaceNorm_sub_eq_integrals
    ((sol.contDiff_u t).of_le one_le_two) ((sol.contDiff_u t₀').of_le one_le_two)
    (sol.memParabolicInitialSpace_u htmem) (sol.memParabolicInitialSpace_u ht₀')).symm

/-! ### 3. Quantitative bounds for regularized solutions -/

private lemma mollifyDiffusion_regularity_and_bounds {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hε : 0 < ε)
    {t₀ t₁ : ℝ} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K) :
    (∀ s ∈ Icc t₀ t₁, ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤
        inner ℝ ξ ((mollifyDiffusion (mollifierBump d hε) (A (y s)) x).toEuclideanLin ξ)) ∧
    (∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d,
      ContDiff ℝ 2 (fun x ↦ mollifyDiffusion (mollifierBump d hε) (A (y s)) x i j)) ∧
    (∀ s ∈ Icc t₀ t₁, ∀ k i j : Fin d, ∀ x,
      |partialDeriv k (fun w ↦ mollifyDiffusion (mollifierBump d hε) (A (y s)) w i j) x| ≤
        C_A) ∧
    (∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x,
      |mollifyDiffusion (mollifierBump d hε) (A (y s)) x i j| ≤ max Lam C_A ∧
      ∀ a : Fin d,
        |partialDeriv a (fun w ↦ mollifyDiffusion (mollifierBump d hε) (A (y s)) w i j) x| ≤
          max Lam C_A ∧
        ∀ b : Fin d,
          |partialDeriv a (partialDeriv b
            (fun w ↦ mollifyDiffusion (mollifierBump d hε) (A (y s)) w i j)) x| ≤
            max Lam C_A) := by
  refine ⟨fun s hs x ξ ↦ (hB.mollifyDiffusion_elliptic (mollifierBump d hε) (hyK s hs) x ξ).1,
    fun s hs i j ↦ by
      simpa only [mollifyDiffusion_apply] using
        (hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) (hyK s hs) i j).of_le (by simp),
    fun s hs k i j x ↦ ?_, fun s hs i j x ↦ ⟨?_, fun a ↦ ⟨?_, fun b ↦ ?_⟩⟩⟩
  · simpa only [partialDeriv_apply, mollifyDiffusion_apply, PiLp.norm_single, norm_one, mul_one]
      using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) (hyK s hs) i j x
        (EuclideanSpace.single k 1)
  · simpa only [mollifyDiffusion_apply] using
      (hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε) (hyK s hs) i j x).trans
        (le_max_left _ _)
  · simpa only [partialDeriv_apply, mollifyDiffusion_apply, PiLp.norm_single, norm_one, mul_one]
      using (hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) (hyK s hs) i j x
        (EuclideanSpace.single a 1)).trans (le_max_right _ _)
  · have hfn : partialDeriv b (fun w ↦ mollifyDiffusion (mollifierBump d hε) (A (y s)) w i j) =
        fun w ↦ fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w
          (EuclideanSpace.single b 1) :=
      funext fun w ↦ by simp only [partialDeriv_apply, mollifyDiffusion_apply]
    rw [hfn, partialDeriv_apply]
    simpa only [PiLp.norm_single, norm_one, mul_one] using
      (hB.mollifyDiffusionEntry_abs_fderiv_fderiv_le (mollifierBump d hε) (hyK s hs) i j x
        (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)).trans (le_max_right _ _)

private lemma decayingForwardSolution_isH1 {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g) :
    PaperLib.Analysis.ParabolicCauchyRegularity.IsH1DecayingParabolicDivSolution
      (fun s x ↦ mollifyDiffusion (mollifierBump d hε) (A (y s)) x)
      t₀ t₁ sol.u sol.ut sol.dkt := by
  obtain ⟨C, hC, hbd⟩ := sol.exists_decay_bound
  exact
    { contDiff_u := fun s _ ↦ sol.contDiff_u s
      continuous_ut := fun s _ ↦ continuous_ut sol s
      continuousOn_u := fun x ↦ (sol.continuous_time_fields x).1.continuousOn
      continuousOn_partialDeriv_u := fun i x ↦ ((sol.continuous_time_fields x).2.2.1 i).continuousOn
      continuousOn_ut := fun x ↦ (sol.continuous_time_fields x).2.1.continuousOn
      hasDerivAt_u := fun x s hs ↦ sol.hasDerivAt_u x hs
      exists_decay_bound := ⟨C, hC, fun s hs x ↦
        ⟨(hbd s hs x).1, (hbd s hs x).2.1, (hbd s hs x).2.2.1, (hbd s hs x).2.2.2.2.1⟩⟩
      ut_eq_div := fun s hs x ↦ by
        simpa only [mollifyDiffusion_apply] using
          sol.ut_eq_div hB (Ioo_subset_Icc_self hs) (hyK s (Ioo_subset_Icc_self hs)) x
      contDiff_partialDeriv_u := fun k s _ ↦ sol.contDiff_partialDeriv_u k s
      continuous_dkt := fun k s _ ↦ continuous_dkt sol k s
      continuousOn_dkt := fun k x ↦ ((sol.continuous_time_fields x).2.2.2.1 k).continuousOn
      continuousOn_partialDeriv_partialDeriv_u := fun i k x ↦
        ((sol.continuous_time_fields x).2.2.2.2 i k).continuousOn
      hasDerivAt_partialDeriv_u := fun k x s hs ↦ sol.hasDerivAt_partialDeriv_u k x hs
      exists_h1_decay_bound := sol.exists_decay_bound }

private lemma decayingForwardSolution_l2_energy_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, (sol.u t x) ^ 2) +
      2 * lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d, (partialDeriv i (sol.u s) x) ^ 2 ≤
      ∫ x, (g x) ^ 2 := by
  have ⟨hell, hcd, _, hbd⟩ := mollifyDiffusion_regularity_and_bounds hB hε hyK
  have h := PaperLib.Analysis.ParabolicCauchyRegularity.l2_energy_le ht hB.lam_pos hell
    (fun s hs i j ↦ (hcd s hs i j).of_le one_le_two)
    ⟨max Lam C_A, le_max_of_le_left hB.Lam_pos.le, fun s hs i j x ↦
      ⟨(hbd s hs i j x).1, fun a ↦ ((hbd s hs i j x).2 a).1⟩⟩
    (decayingForwardSolution_isH1 hB hyK sol).toIsDecayingParabolicDivSolution htmem
  rwa [funext sol.u_init] at h

private lemma decayingForwardSolution_l2_diff_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)} {ε₁ ε₂ : ℝ} {hε₁ : 0 < ε₁} {hε₂ : 0 < ε₂}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hy₁K : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ K) (hy₂K : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ K)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol₁ : DecayingForwardSolution A y₁ hε₁ ht g₁)
    (sol₂ : DecayingForwardSolution A y₂ hε₂ ht g₂) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hAdiff : ∀ s ∈ Icc t₀ t₁, ∀ i j x,
      |mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s)) i j x -
        mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s)) i j x| ≤ Δ)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, (sol₁.u t x - sol₂.u t x) ^ 2) +
      lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d,
        (partialDeriv i (sol₁.u s) x - partialDeriv i (sol₂.u s) x) ^ 2 ≤
      (∫ x, (g₁ x - g₂ x) ^ 2) + ((d : ℝ) ^ 2 * Δ ^ 2 / lam) *
        ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j (sol₂.u s) x) ^ 2 := by
  have ⟨hell₁, hcd₁, _, hbd₁⟩ := mollifyDiffusion_regularity_and_bounds hB hε₁ hy₁K
  have ⟨_, hcd₂, _, hbd₂⟩ := mollifyDiffusion_regularity_and_bounds hB hε₂ hy₂K
  have h := PaperLib.Analysis.ParabolicCauchyRegularity.l2_diff_le ht hB.lam_pos hell₁
    (fun s hs i j ↦ (hcd₁ s hs i j).of_le one_le_two)
    (fun s hs i j ↦ (hcd₂ s hs i j).of_le one_le_two)
    ⟨max Lam C_A, le_max_of_le_left hB.Lam_pos.le, fun s hs i j x ↦
      ⟨(hbd₁ s hs i j x).1, fun a ↦ ((hbd₁ s hs i j x).2 a).1⟩⟩
    ⟨max Lam C_A, le_max_of_le_left hB.Lam_pos.le, fun s hs i j x ↦
      ⟨(hbd₂ s hs i j x).1, fun a ↦ ((hbd₂ s hs i j x).2 a).1⟩⟩
    (decayingForwardSolution_isH1 hB hy₁K sol₁).toIsDecayingParabolicDivSolution
    (decayingForwardSolution_isH1 hB hy₂K sol₂).toIsDecayingParabolicDivSolution
    hΔ (fun s hs i j x ↦ by simpa only [mollifyDiffusion_apply] using hAdiff s hs i j x) htmem
  rwa [funext sol₁.u_init, funext sol₂.u_init] at h

private lemma decayingForwardSolution_h1_energy_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, ∑ k : Fin d, (partialDeriv k (sol.u t) x) ^ 2) +
      lam * ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ i : Fin d,
        (partialDeriv i (partialDeriv k (sol.u s)) x) ^ 2 ≤
      Real.exp (((d : ℝ) ^ 3 * C_A ^ 2 / lam) * (t - t₀)) *
        ∫ x, ∑ k : Fin d, (partialDeriv k g x) ^ 2 := by
  have ⟨hell, hcd, hd1, hbd⟩ := mollifyDiffusion_regularity_and_bounds hB hε hyK
  have h := PaperLib.Analysis.ParabolicCauchyRegularity.h1_energy_le ht hB.lam_pos hB.C_A_nonneg
    hell hcd hd1 ⟨max Lam C_A, le_max_of_le_left hB.Lam_pos.le, fun s hs i j x ↦
      ⟨(hbd s hs i j x).1, fun a b ↦ ((hbd s hs i j x).2 a).2 b⟩⟩
    (decayingForwardSolution_isH1 hB hyK sol) htmem
  rwa [funext sol.u_init] at h

private lemma decayingForwardSolution_h1_diff_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)} {ε₁ ε₂ : ℝ} {hε₁ : 0 < ε₁} {hε₂ : 0 < ε₂}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hy₁K : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ K)
    (hy₂K : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ K) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol₁ : DecayingForwardSolution A y₁ hε₁ ht g₁)
    (sol₂ : DecayingForwardSolution A y₂ hε₂ ht g₂) {Δ₀ Δ₁ : ℝ} (hΔ₀ : 0 ≤ Δ₀) (hΔ₁ : 0 ≤ Δ₁)
    (hAdiff0 : ∀ s ∈ Icc t₀ t₁, ∀ i j x,
      |mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s)) i j x -
        mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s)) i j x| ≤ Δ₀)
    (hAdiff1 : ∀ s ∈ Icc t₀ t₁, ∀ k i j x,
      |partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s)) i j) x -
        partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s)) i j) x| ≤ Δ₁)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, ∑ k : Fin d, (partialDeriv k (sol₁.u t) x - partialDeriv k (sol₂.u t) x) ^ 2) +
      lam * ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ i : Fin d,
        (partialDeriv i (partialDeriv k (sol₁.u s)) x -
          partialDeriv i (partialDeriv k (sol₂.u s)) x) ^ 2 ≤
      Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * (t - t₀)) *
        ((∫ x, ∑ k : Fin d, (partialDeriv k g₁ x - partialDeriv k g₂ x) ^ 2) +
          ((3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam) * ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ j : Fin d,
            (partialDeriv j (partialDeriv k (sol₂.u s)) x) ^ 2) +
          (3 * (d : ℝ) ^ 3 * Δ₁ ^ 2 / lam) *
            ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j (sol₂.u s) x) ^ 2) := by
  have ⟨hell₁, hcd₁, hd1₁, hbd₁⟩ := mollifyDiffusion_regularity_and_bounds hB hε₁ hy₁K
  have ⟨_, hcd₂, _, hbd₂⟩ := mollifyDiffusion_regularity_and_bounds hB hε₂ hy₂K
  have h := PaperLib.Analysis.ParabolicCauchyRegularity.h1_diff_le ht hB.lam_pos hB.C_A_nonneg
    hell₁ hcd₁ hcd₂ hd1₁ ⟨max Lam C_A, le_max_of_le_left hB.Lam_pos.le, fun s hs i j x ↦
      ⟨(hbd₁ s hs i j x).1, fun a b ↦ ((hbd₁ s hs i j x).2 a).2 b⟩⟩
    ⟨max Lam C_A, le_max_of_le_left hB.Lam_pos.le, fun s hs i j x ↦ hbd₂ s hs i j x⟩
    (decayingForwardSolution_isH1 hB hy₁K sol₁) (decayingForwardSolution_isH1 hB hy₂K sol₂) hΔ₀ hΔ₁
    (fun s hs i j x ↦ by simpa only [mollifyDiffusion_apply] using hAdiff0 s hs i j x)
    (fun s hs k i j x ↦ by
      rw [show (fun w ↦ mollifyDiffusion (mollifierBump d hε₁) (A (y₁ s)) w i j) =
            mollifyDiffusionEntry (mollifierBump d hε₁) (A (y₁ s)) i j from
          funext fun w ↦ mollifyDiffusion_apply ..,
        show (fun w ↦ mollifyDiffusion (mollifierBump d hε₂) (A (y₂ s)) w i j) =
            mollifyDiffusionEntry (mollifierBump d hε₂) (A (y₂ s)) i j from
          funext fun w ↦ mollifyDiffusion_apply ..]
      exact hAdiff1 s hs k i j x) htmem
  rwa [funext sol₁.u_init, funext sol₂.u_init] at h

private lemma decayingForwardSolution_memParabolicInitialSpace_init {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g) :
    MemParabolicInitialSpace g := by
  have h0 := sol.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)
  rwa [show sol.u t₀ = g from funext sol.u_init] at h0

private lemma decayingForwardSolution_weightedSpaceLNorm_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    weightedSpaceLNorm 1 (sol.u t) ≤
      weightedFlowBoundConst d Lam C_A (t₁ - t₀) * weightedSpaceLNorm 1 g := by
  have hL1 := sol.integral_japaneseBracket_abs_le hB hU_open hLy0 hyK hyLip htmem
  have hexp_le : Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t - t₀)) ≤
      weightedFlowBoundConst d Lam C_A (t₁ - t₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htmem.2])
      (by have := hB.Lam_pos.le; have := hB.C_A_nonneg; positivity))
  have hL1' : ∫ x, japaneseBracket x * |sol.u t x| ≤
      weightedFlowBoundConst d Lam C_A (t₁ - t₀) * ∫ x, japaneseBracket x * |g x| :=
    hL1.trans (mul_le_mul_of_nonneg_right hexp_le
      (integral_nonneg fun x ↦ mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)))
  have hL2_sq : ∫ x, (sol.u t x) ^ 2 ≤ ∫ x, (g x) ^ 2 := by
    have he := decayingForwardSolution_l2_energy_le hB hyK sol htmem
    have hdiss : 0 ≤ 2 * lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d, (partialDeriv i (sol.u s) x) ^ 2 :=
      mul_nonneg (by linarith [hB.lam_pos]) (intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hL2 := Real.sqrt_le_sqrt hL2_sq
  have h1le := one_le_weightedFlowBoundConst d hB.Lam_pos.le hB.C_A_nonneg (sub_pos.mpr ht).le
  rw [weightedSpaceLNorm_one_eq_integrals (sol.memParabolicInitialSpace_u htmem).1,
    weightedSpaceLNorm_one_eq_integrals
      (decayingForwardSolution_memParabolicInitialSpace_init sol).1]
  have : 0 ≤ Real.sqrt (∫ x, (g x) ^ 2) := Real.sqrt_nonneg _
  nlinarith

private lemma decayingForwardSolution_two_curves_weighted_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)} {L_y₁ L_y₂ : ℝ} (hLy₁ : 0 ≤ L_y₁) (hLy₂ : 0 ≤ L_y₂)
    {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hy₁K : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ K) (hy₂K : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ K)
    (hy₁Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₁ t - y₁ s‖ ≤ L_y₁ * |t - s|)
    (hy₂Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₂ t - y₂ s‖ ≤ L_y₂ * |t - s|)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol₁ : DecayingForwardSolution A y₁ hε ht g) (sol₂ : DecayingForwardSolution A y₂ hε ht g)
    {δ : ℝ} (hδ : 0 ≤ δ) (hy_diff : ∀ s ∈ Icc t₀ t₁, ‖y₁ s - y₂ s‖ ≤ δ)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    weightedSpaceLNorm 1 (sol₁.u t - sol₂.u t) ≤
      weightedFlowStabConst d lam Lam C_A (t₁ - t₀) * δ * weightedSpaceLNorm 1 g := by
  have hΔ_nn : 0 ≤ C_A * δ := mul_nonneg hB.C_A_nonneg hδ
  have hAdiff : ∀ s ∈ Icc t₀ t₁, ∀ i j x,
      |mollifyDiffusionEntry (mollifierBump d hε) (A (y₁ s)) i j x -
        mollifyDiffusionEntry (mollifierBump d hε) (A (y₂ s)) i j x| ≤ C_A * δ :=
    fun s hs i j x ↦ (hB.mollifyDiffusionEntry_param_sub_le hU_open (mollifierBump d hε)
      (hy₁K s hs) (hy₂K s hs) i j x).trans
      (mul_le_mul_of_nonneg_left (hy_diff s hs) hB.C_A_nonneg)
  have hL1 := sol₁.integral_japaneseBracket_abs_sub_two_curves_le hB hU_open hLy₁ hLy₂
    hy₁K hy₂K hy₁Lip hy₂Lip sol₂ hΔ_nn hAdiff htmem
  simp only [sub_self, abs_zero, mul_zero, integral_zero, zero_add] at hL1
  have hL2_sq : ∫ x, (sol₁.u t x - sol₂.u t x) ^ 2 ≤
      ((d : ℝ) * (C_A * δ) / lam) ^ 2 * ∫ x, (g x) ^ 2 := by
    have hdiff := decayingForwardSolution_l2_diff_le hB hy₁K hy₂K sol₁ sol₂ hΔ_nn hAdiff htmem
    have he₂ := decayingForwardSolution_l2_energy_le hB hy₂K sol₂ htmem
    have hdiss1 : 0 ≤ lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d,
        (partialDeriv i (sol₁.u s) x - partialDeriv i (sol₂.u s) x) ^ 2 :=
      mul_nonneg hB.lam_pos.le (intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hu2_nn : 0 ≤ ∫ x, (sol₂.u t x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hgrad2_le : ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j (sol₂.u s) x) ^ 2 ≤
        (1 / (2 * lam)) * ∫ x, (g x) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith [hB.lam_pos])]; linarith
    simp only [sub_self, zero_pow two_ne_zero, integral_zero, zero_add] at hdiff
    have h1 : ∫ x, (sol₁.u t x - sol₂.u t x) ^ 2 ≤
        (((d : ℝ) ^ 2 * (C_A * δ) ^ 2 / lam) * (1 / (2 * lam))) * ∫ x, (g x) ^ 2 := by
      rw [mul_assoc]
      exact (by linarith : ∫ x, (sol₁.u t x - sol₂.u t x) ^ 2 ≤ _).trans
        (mul_le_mul_of_nonneg_left hgrad2_le (by have := hB.lam_pos; positivity))
    have hcoef : ((d : ℝ) ^ 2 * (C_A * δ) ^ 2 / lam) * (1 / (2 * lam)) ≤
        ((d : ℝ) * (C_A * δ) / lam) ^ 2 := by
      have hlam_ne := hB.lam_pos.ne'; have := sq_nonneg ((d : ℝ) * (C_A * δ) / lam)
      have heq : ((d : ℝ) ^ 2 * (C_A * δ) ^ 2 / lam) * (1 / (2 * lam)) =
          (1 / 2) * ((d : ℝ) * (C_A * δ) / lam) ^ 2 := by field_simp
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef (integral_nonneg fun _ ↦ sq_nonneg _))
  have hL2 : Real.sqrt (∫ x, (sol₁.u t x - sol₂.u t x) ^ 2) ≤
      ((d : ℝ) / lam * C_A * δ) * Real.sqrt (∫ x, (g x) ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hL2_sq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := hB.lam_pos; positivity)] at h1
    convert h1 using 2; ring
  have hsub_mem :=
    (sol₁.memParabolicInitialSpace_u htmem).1.sub (sol₂.memParabolicInitialSpace_u htmem).1
  rw [weightedSpaceLNorm_one_eq_integrals hsub_mem,
    weightedSpaceLNorm_one_eq_integrals
      (decayingForwardSolution_memParabolicInitialSpace_init sol₁).1,
    weightedFlowStabConst_apply]
  simp only [Pi.sub_apply]
  have hL1c_nn := l1StabilityConst_nonneg d lam Lam C_A (t₁ - t₀)
  have hd_nn : 0 ≤ (d : ℝ) / lam := div_nonneg (Nat.cast_nonneg d) hB.lam_pos.le
  have hI1_nn : 0 ≤ ∫ x, japaneseBracket x * |g x| :=
    integral_nonneg fun x ↦ mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)
  have h1 : l1StabilityConst d lam Lam C_A (t₁ - t₀) * (C_A * δ) *
      (∫ x, japaneseBracket x * |g x|) ≤
      (l1StabilityConst d lam Lam C_A (t₁ - t₀) + (d : ℝ) / lam) * C_A * δ *
        (∫ x, japaneseBracket x * |g x|) := by
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hd_nn hB.C_A_nonneg) hδ) hI1_nn]
  have h2 : ((d : ℝ) / lam * C_A * δ) * Real.sqrt (∫ x, (g x) ^ 2) ≤
      (l1StabilityConst d lam Lam C_A (t₁ - t₀) + (d : ℝ) / lam) * C_A * δ *
        Real.sqrt (∫ x, (g x) ^ 2) := by
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hL1c_nn hB.C_A_nonneg) hδ)
      (Real.sqrt_nonneg (∫ x, (g x) ^ 2))]
  linarith [add_le_add (hL1.trans h1) (hL2.trans h2)]

private def sameCurveXConst (d : ℕ) (lam Lam C_A T : ℝ) : ℝ :=
  weightedFlowBoundConst d Lam C_A T + 1 +
    Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / (2 * lam)) * T)

private lemma decayingForwardSolution_same_curve_X_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁_cd : ContDiff ℝ 1 g₁) (hg₂_cd : ContDiff ℝ 1 g₂)
    (sol₁ : DecayingForwardSolution A y hε ht g₁) (sol₂ : DecayingForwardSolution A y hε ht g₂)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    parabolicInitialSpaceNorm (sol₁.u t - sol₂.u t) ≤
      sameCurveXConst d lam Lam C_A (t₁ - t₀) * parabolicInitialSpaceNorm (g₁ - g₂) := by
  have hAd0 : ∀ s ∈ Icc t₀ t₁, ∀ i j x,
      |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x -
        mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x| ≤ 0 := fun _ _ _ _ _ ↦ by simp
  have hAd1 : ∀ s ∈ Icc t₀ t₁, ∀ k i j x,
      |partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x -
        partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| ≤ 0 :=
    fun _ _ _ _ _ _ ↦ by simp
  have hL1 := sol₁.integral_japaneseBracket_abs_sub_two_curves_le hB hU_open hLy0 hLy0
    hyK hyK hyLip hyLip sol₂ le_rfl hAd0 htmem
  simp only [mul_zero, zero_mul, add_zero] at hL1
  have hL1' : ∫ x, japaneseBracket x * |sol₁.u t x - sol₂.u t x| ≤
      weightedFlowBoundConst d Lam C_A (t₁ - t₀) * ∫ x, japaneseBracket x * |g₁ x - g₂ x| :=
    hL1.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htmem.2])
        (by have := hB.Lam_pos.le; have := hB.C_A_nonneg; positivity)))
      (integral_nonneg fun x ↦ mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)))
  have hL2_sq : ∫ x, (sol₁.u t x - sol₂.u t x) ^ 2 ≤ ∫ x, (g₁ x - g₂ x) ^ 2 := by
    have h := decayingForwardSolution_l2_diff_le hB hyK hyK sol₁ sol₂ le_rfl hAd0 htmem
    have hdiss : 0 ≤ lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d,
        (partialDeriv i (sol₁.u s) x - partialDeriv i (sol₂.u s) x) ^ 2 :=
      mul_nonneg hB.lam_pos.le (intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, zero_mul, add_zero] at h
    linarith
  have hH1_sq : ∫ x, ∑ k : Fin d, (partialDeriv k (sol₁.u t) x - partialDeriv k (sol₂.u t) x) ^ 2 ≤
      Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * (t₁ - t₀)) *
        ∫ x, ∑ k : Fin d, (partialDeriv k g₁ x - partialDeriv k g₂ x) ^ 2 := by
    have h :=
      decayingForwardSolution_h1_diff_le hB hyK hyK sol₁ sol₂ le_rfl le_rfl hAd0 hAd1 htmem
    have hdiss : 0 ≤ lam * ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ i : Fin d,
        (partialDeriv i (partialDeriv k (sol₁.u s)) x -
          partialDeriv i (partialDeriv k (sol₂.u s)) x) ^ 2 :=
      mul_nonneg hB.lam_pos.le (intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, zero_mul, add_zero] at h
    have hexp : Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * (t - t₀)) ≤
        Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * (t₁ - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htmem.2])
        (by have := hB.lam_pos; positivity))
    exact (by linarith : ∫ x, ∑ k : Fin d,
        (partialDeriv k (sol₁.u t) x - partialDeriv k (sol₂.u t) x) ^ 2 ≤ _).trans
      (mul_le_mul_of_nonneg_right hexp
        (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hH1 : Real.sqrt (∫ x, ∑ k : Fin d,
        (partialDeriv k (sol₁.u t) x - partialDeriv k (sol₂.u t) x) ^ 2) ≤
      Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / (2 * lam)) * (t₁ - t₀)) *
        Real.sqrt (∫ x, ∑ k : Fin d, (partialDeriv k g₁ x - partialDeriv k g₂ x) ^ 2) := by
    have hsq := Real.sqrt_le_sqrt hH1_sq
    rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half] at hsq
    convert hsq using 3; ring
  rw [parabolicInitialSpaceNorm_sub_eq_integrals
      ((sol₁.contDiff_u t).of_le one_le_two) ((sol₂.contDiff_u t).of_le one_le_two)
      (sol₁.memParabolicInitialSpace_u htmem) (sol₂.memParabolicInitialSpace_u htmem),
    parabolicInitialSpaceNorm_sub_eq_integrals hg₁_cd hg₂_cd
      (decayingForwardSolution_memParabolicInitialSpace_init sol₁)
      (decayingForwardSolution_memParabolicInitialSpace_init sol₂)]
  have hL2 := Real.sqrt_le_sqrt hL2_sq
  have ha : 0 ≤ ∫ x, japaneseBracket x * |g₁ x - g₂ x| :=
    integral_nonneg fun x ↦ mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)
  have hb : 0 ≤ Real.sqrt (∫ x, (g₁ x - g₂ x) ^ 2) := Real.sqrt_nonneg _
  have hc : 0 ≤ Real.sqrt (∫ x, ∑ k : Fin d, (partialDeriv k g₁ x - partialDeriv k g₂ x) ^ 2) :=
    Real.sqrt_nonneg _
  have := weightedFlowBoundConst_pos d Lam C_A (t₁ - t₀)
  have := Real.exp_pos (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / (2 * lam)) * (t₁ - t₀))
  dsimp only [sameCurveXConst]; nlinarith

/-! ### 4. Smooth compactly supported flow via vanishing mollification `ε_n → 0⁺` -/

private structure SmoothFlowData {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t₀ t₁ : ℝ) (ht : t₀ < t₁)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) where
  solSeq : (n : ℕ) → DecayingForwardSolution A y (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    ht g
  u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  mem_X : ∀ t ∈ Icc t₀ t₁, MemParabolicInitialSpace (u t)
  nonneg : ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ u t v
  cont_X : ∀ t₀' ∈ Icc t₀ t₁,
    Tendsto (fun t ↦ parabolicInitialSpaceNorm (u t - u t₀')) (𝓝[Icc t₀ t₁] t₀') (𝓝 0)
  conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
    parabolicInitialSpaceNorm ((solSeq n).u t - u t) ≤ ε
  u_init_ae : u t₀ =ᵐ[volume] g
  weak_sol : IsWeakParabolicDivSolutionOnIoo t₀ t₁ (fun t v ↦ A (y t) v) u

private lemma diffusion_param_equicont {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {t₀' : ℝ} (ht₀' : t₀' ∈ Ioo t₀ t₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀', ∀ i j v, |A (y t) v i j - A (y t₀') v i j| ≤ ε := by
  have hball : Metric.ball t₀' (ε / (C_A * L_y + 1)) ∈ 𝓝 t₀' :=
    Metric.ball_mem_nhds t₀' (div_pos hε (by have := hB.C_A_nonneg; positivity))
  filter_upwards [isOpen_Ioo.mem_nhds ht₀', hball] with t htmem hdist i j v
  have hlip := hB.abs_sub_param_le hU_open (hyK t (Ioo_subset_Icc_self htmem))
    (hyK t₀' (Ioo_subset_Icc_self ht₀')) i j v
  have hyt := hyLip t (Ioo_subset_Icc_self htmem) t₀' (Ioo_subset_Icc_self ht₀')
  have hd : |t - t₀'| < ε / (C_A * L_y + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using hdist
  calc |A (y t) v i j - A (y t₀') v i j|
      ≤ C_A * ‖y t - y t₀'‖ := hlip
    _ ≤ C_A * (L_y * |t - t₀'|) := mul_le_mul_of_nonneg_left hyt hB.C_A_nonneg
    _ ≤ (C_A * L_y + 1) * |t - t₀'| := by have : 0 ≤ |t - t₀'| := abs_nonneg _; nlinarith
    _ ≤ (C_A * L_y + 1) * (ε / (C_A * L_y + 1)) :=
        mul_le_mul_of_nonneg_left hd.le (by have := hB.C_A_nonneg; positivity)
    _ = ε := mul_div_cancel₀ ε (by have := hB.C_A_nonneg; positivity)

private lemma ae_eq_of_parabolicInitialSpaceNorm_sub_eq_zero {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemParabolicInitialSpace f) (hg : MemParabolicInitialSpace g)
    (h0 : parabolicInitialSpaceNorm (f - g) = 0) : f =ᵐ[volume] g := by
  have hL2_zero : lpNorm (f - g) 2 volume = 0 := by
    rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply] at h0
    have : 0 ≤ lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (f - g) v) 1 volume := lpNorm_nonneg
    have : 0 ≤ lpNorm (f - g) 2 volume := lpNorm_nonneg
    have : 0 ≤ lpNorm (wholeSpaceWeakGradient (f - g)) 2 volume := lpNorm_nonneg
    linarith
  have heLp : eLpNorm (f - g) 2 volume = 0 := by
    rw [lpNorm] at hL2_zero
    exact (ENNReal.toReal_eq_zero_iff _).mp hL2_zero |>.resolve_right
      (hf.1.2.sub hg.1.2).eLpNorm_lt_top.ne
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp heLp] with v hv
  exact sub_eq_zero.mp hv

private lemma inv_nat_add_one_sum_lt {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, A * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * A / ε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm1 : 2 * A / ε < (m : ℝ) + 1 := by
    have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  have hn1 : 2 * A / ε < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have hinv_m : 1 / ((m : ℝ) + 1) < ε / (2 * A) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [(div_lt_iff₀ hε).mp hm1]
  have hinv_n : 1 / ((n : ℝ) + 1) < ε / (2 * A) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [(div_lt_iff₀ hε).mp hn1]
  calc A * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1))
      < A * (ε / (2 * A) + ε / (2 * A)) := mul_lt_mul_of_pos_left (add_lt_add hinv_m hinv_n) hA
  _ = ε := by have hne := hA.ne'; field_simp; norm_num

private lemma exists_smoothFlowData {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_cpt : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x) :
    Nonempty (SmoothFlowData A y t₀ t₁ ht g) := by
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  let solSeq : (n : ℕ) → DecayingForwardSolution A y (hε_pos n) ht g := fun n ↦
    (exists_decayingForwardSolution hB hU_open ht hLy0 hyK hyLip (hε_pos n) hg_cd hg_cpt).some
  set M_L1 : ℝ := ∫ x, japaneseBracket x * |g x|
  set M_L2 : ℝ := ∫ x, (g x) ^ 2
  set M_H1 : ℝ := ∫ x, ∑ k : Fin d, (partialDeriv k g x) ^ 2
  have hML1_nn : 0 ≤ M_L1 :=
    integral_nonneg fun x ↦ mul_nonneg (japaneseBracket_nonneg x) (abs_nonneg _)
  have hML2_nn : 0 ≤ M_L2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hMH1_nn : 0 ≤ M_H1 := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set C_1 : ℝ := l1StabilityConst d lam Lam C_A (t₁ - t₀) * C_A * M_L1
  set C_2 : ℝ := ((d : ℝ) * C_A / lam) * Real.sqrt M_L2
  set E_h1 : ℝ := Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * (t₁ - t₀))
  set E_g1 : ℝ := Real.exp (((d : ℝ) ^ 3 * C_A ^ 2 / lam) * (t₁ - t₀))
  set C_3 : ℝ := Real.sqrt (E_h1 * (((3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam ^ 2) * E_g1 * M_H1) +
    (3 * (d : ℝ) ^ 3 * C_A ^ 2 / (2 * lam ^ 2)) * M_L2))
  set C_tot : ℝ := C_1 + C_2 + C_3
  have hCtot_nn : 0 ≤ C_tot := by
    have hL1c := l1StabilityConst_nonneg d lam Lam C_A (t₁ - t₀)
    have hC1 : 0 ≤ C_1 := mul_nonneg (mul_nonneg hL1c hB.C_A_nonneg) hML1_nn
    have hC2 : 0 ≤ C_2 := mul_nonneg (by have := hB.lam_pos; have := hB.C_A_nonneg; positivity)
      (Real.sqrt_nonneg _)
    exact add_nonneg (add_nonneg hC1 hC2) (Real.sqrt_nonneg _)
  have hdiff_bound : ∀ m n : ℕ, ∀ t ∈ Icc t₀ t₁,
      parabolicInitialSpaceNorm ((solSeq m).u t - (solSeq n).u t) ≤
        C_tot * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := fun m n t htmem ↦ by
    set δ : ℝ := 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    have hδ_nn : 0 ≤ δ := by positivity
    set Δ : ℝ := C_A * δ
    have hΔ_nn : 0 ≤ Δ := mul_nonneg hB.C_A_nonneg hδ_nn
    have hΔ_eq : C_A * (1 / ((m : ℝ) + 1)) + C_A * (1 / ((n : ℝ) + 1)) = Δ := by
      simp [Δ, δ]; ring
    have hAd0 : ∀ s ∈ Icc t₀ t₁, ∀ i j x,
        |mollifyDiffusionEntry (mollifierBump d (hε_pos m)) (A (y s)) i j x -
          mollifyDiffusionEntry (mollifierBump d (hε_pos n)) (A (y s)) i j x| ≤ Δ :=
      fun s hs i j x ↦ by
        have hm := hB.mollifyDiffusionEntry_approx_le (mollifierBump d (hε_pos m)) (hyK s hs) i j x
        have hn := hB.mollifyDiffusionEntry_approx_le (mollifierBump d (hε_pos n)) (hyK s hs) i j x
        simp only [mollifierBump_rOut] at hm hn
        have htri := abs_sub_le (mollifyDiffusionEntry (mollifierBump d (hε_pos m)) (A (y s)) i j x)
          (A (y s) x i j) (mollifyDiffusionEntry (mollifierBump d (hε_pos n)) (A (y s)) i j x)
        rw [abs_sub_comm (A (y s) x i j)] at htri; linarith
    have hAd1 : ∀ s ∈ Icc t₀ t₁, ∀ k i j x,
        |partialDeriv k (mollifyDiffusionEntry (mollifierBump d (hε_pos m)) (A (y s)) i j) x -
          partialDeriv k (mollifyDiffusionEntry (mollifierBump d (hε_pos n)) (A (y s)) i j) x| ≤
          Δ := fun s hs k i j x ↦ by
      simp only [partialDeriv_apply]
      have hm :=
        hB.mollifyDiffusionEntry_fderiv_approx_le (mollifierBump d (hε_pos m)) (hyK s hs) i j k x
      have hn :=
        hB.mollifyDiffusionEntry_fderiv_approx_le (mollifierBump d (hε_pos n)) (hyK s hs) i j k x
      simp only [mollifierBump_rOut] at hm hn
      have htri := abs_sub_le
        (fderiv ℝ (mollifyDiffusionEntry (mollifierBump d (hε_pos m)) (A (y s)) i j) x
          (EuclideanSpace.single k 1))
        (fderiv ℝ (fun w ↦ A (y s) w i j) x (EuclideanSpace.single k 1))
        (fderiv ℝ (mollifyDiffusionEntry (mollifierBump d (hε_pos n)) (A (y s)) i j) x
          (EuclideanSpace.single k 1))
      rw [abs_sub_comm (fderiv ℝ (fun w ↦ A (y s) w i j) x (EuclideanSpace.single k 1))] at htri
      linarith
    have hL1 := (solSeq m).integral_japaneseBracket_abs_sub_two_curves_le hB hU_open hLy0 hLy0
      hyK hyK hyLip hyLip (solSeq n) hΔ_nn hAd0 htmem
    simp only [sub_self, abs_zero, mul_zero, integral_zero, zero_add] at hL1
    have hL1' : ∫ x, japaneseBracket x * |(solSeq m).u t x - (solSeq n).u t x| ≤ C_1 * δ := by
      linarith [show l1StabilityConst d lam Lam C_A (t₁ - t₀) * Δ * M_L1 = C_1 * δ by
        simp [C_1, Δ]; ring]
    have he2 := decayingForwardSolution_l2_energy_le hB hyK (solSeq n) htmem
    have hgrad2_le : ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j ((solSeq n).u s) x) ^ 2 ≤
        (1 / (2 * lam)) * M_L2 := by
      have : 0 ≤ ∫ x, ((solSeq n).u t x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      rw [show (1 / (2 * lam)) * M_L2 = M_L2 / (2 * lam) by ring,
        le_div_iff₀ (by linarith [hB.lam_pos])]; linarith
    have hL2 : Real.sqrt (∫ x, ((solSeq m).u t x - (solSeq n).u t x) ^ 2) ≤ C_2 * δ := by
      have hdiff :=
        decayingForwardSolution_l2_diff_le hB hyK hyK (solSeq m) (solSeq n) hΔ_nn hAd0 htmem
      simp only [sub_self, zero_pow two_ne_zero, integral_zero, zero_add] at hdiff
      have hdiss : 0 ≤ lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d,
          (partialDeriv i ((solSeq m).u s) x - partialDeriv i ((solSeq n).u s) x) ^ 2 :=
        mul_nonneg hB.lam_pos.le (intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦
          integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsq : ∫ x, ((solSeq m).u t x - (solSeq n).u t x) ^ 2 ≤ (C_2 * δ) ^ 2 := by
        have h1 := (le_of_add_le_of_nonneg_left hdiff hdiss).trans
          (mul_le_mul_of_nonneg_left hgrad2_le (by have := hB.lam_pos; positivity))
        have hlam_ne := hB.lam_pos.ne'
        have heq : (C_2 * δ) ^ 2 = ((d : ℝ) ^ 2 * Δ ^ 2 / lam ^ 2) * M_L2 := by
          simp only [C_2, Δ]; rw [mul_assoc, mul_pow, mul_pow, Real.sq_sqrt hML2_nn]; field_simp
        have heq' : ((d : ℝ) ^ 2 * Δ ^ 2 / lam) * ((1 / (2 * lam)) * M_L2) =
            (1 / 2) * (((d : ℝ) ^ 2 * Δ ^ 2 / lam ^ 2) * M_L2) := by field_simp
        have : 0 ≤ ((d : ℝ) ^ 2 * Δ ^ 2 / lam ^ 2) * M_L2 := by have := hB.lam_pos; positivity
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg
        (mul_nonneg (by have := hB.lam_pos; have := hB.C_A_nonneg; positivity)
          (Real.sqrt_nonneg _)) hδ_nn))
    have hH1 : Real.sqrt (∫ x, ∑ k : Fin d,
          (partialDeriv k ((solSeq m).u t) x - partialDeriv k ((solSeq n).u t) x) ^ 2) ≤
        C_3 * δ := by
      have he_h1 := decayingForwardSolution_h1_energy_le hB hyK (solSeq n) htmem
      have hhess_le : ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ i : Fin d,
            (partialDeriv i (partialDeriv k ((solSeq n).u s)) x) ^ 2 ≤
          (1 / lam) * (E_g1 * M_H1) := by
        have : 0 ≤ ∫ x, ∑ k : Fin d, (partialDeriv k ((solSeq n).u t) x) ^ 2 :=
          integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : Real.exp (((d : ℝ) ^ 3 * C_A ^ 2 / lam) * (t - t₀)) ≤ E_g1 :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htmem.2])
            (by have := hB.lam_pos; positivity))
        rw [show (1 / lam) * (E_g1 * M_H1) = (E_g1 * M_H1) / lam by ring, le_div_iff₀ hB.lam_pos]
        linarith [mul_le_mul_of_nonneg_right hexp hMH1_nn]
      have hdiff := decayingForwardSolution_h1_diff_le hB hyK hyK (solSeq m) (solSeq n)
        hΔ_nn hΔ_nn hAd0 hAd1 htmem
      simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, integral_zero,
        zero_add] at hdiff
      have hdiss : 0 ≤ lam * ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ i : Fin d,
          (partialDeriv i (partialDeriv k ((solSeq m).u s)) x -
            partialDeriv i (partialDeriv k ((solSeq n).u s)) x) ^ 2 :=
        mul_nonneg hB.lam_pos.le (intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦
          integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hexp : Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * (t - t₀)) ≤ E_h1 :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htmem.2])
          (by have := hB.lam_pos; positivity))
      have hinner : ((3 * (d : ℝ) ^ 2 * Δ ^ 2 / lam) * ∫ s in t₀..t, ∫ x, ∑ k : Fin d,
            ∑ j : Fin d, (partialDeriv j (partialDeriv k ((solSeq n).u s)) x) ^ 2) +
          (3 * (d : ℝ) ^ 3 * Δ ^ 2 / lam) *
            ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j ((solSeq n).u s) x) ^ 2 ≤
          (((3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam ^ 2) * E_g1 * M_H1) +
            (3 * (d : ℝ) ^ 3 * C_A ^ 2 / (2 * lam ^ 2)) * M_L2) * δ ^ 2 := by
        have hA1 := mul_le_mul_of_nonneg_left hhess_le
          (by have := hB.lam_pos; positivity : 0 ≤ 3 * (d : ℝ) ^ 2 * Δ ^ 2 / lam)
        have hA2 := mul_le_mul_of_nonneg_left hgrad2_le
          (by have := hB.lam_pos; positivity : 0 ≤ 3 * (d : ℝ) ^ 3 * Δ ^ 2 / lam)
        have hlam_ne := hB.lam_pos.ne'
        have heq1 : (3 * (d : ℝ) ^ 2 * Δ ^ 2 / lam) * ((1 / lam) * (E_g1 * M_H1)) =
            (3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam ^ 2) * E_g1 * M_H1 * δ ^ 2 := by
          simp only [Δ]; field_simp
        have heq2 : (3 * (d : ℝ) ^ 3 * Δ ^ 2 / lam) * ((1 / (2 * lam)) * M_L2) =
            (3 * (d : ℝ) ^ 3 * C_A ^ 2 / (2 * lam ^ 2)) * M_L2 * δ ^ 2 := by
          simp only [Δ]; field_simp
        linarith
      have hsq : ∫ x, ∑ k : Fin d,
            (partialDeriv k ((solSeq m).u t) x - partialDeriv k ((solSeq n).u t) x) ^ 2 ≤
          (C_3 * δ) ^ 2 := by
        have hbase_nn : 0 ≤ E_h1 * (((3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam ^ 2) * E_g1 * M_H1) +
            (3 * (d : ℝ) ^ 3 * C_A ^ 2 / (2 * lam ^ 2)) * M_L2) := by
          have := hB.lam_pos; positivity
        have hi1 : 0 ≤ ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ j : Fin d,
            (partialDeriv j (partialDeriv k ((solSeq n).u s)) x) ^ 2 :=
          intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦ integral_nonneg fun _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hi2 : 0 ≤ ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j ((solSeq n).u s) x) ^ 2 :=
          intervalIntegral.integral_nonneg htmem.1 fun _ _ ↦ integral_nonneg fun _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 := (le_of_add_le_of_nonneg_left hdiff hdiss).trans
          (mul_le_mul hexp hinner (add_nonneg
            (mul_nonneg (by have := hB.lam_pos; positivity) hi1)
            (mul_nonneg (by have := hB.lam_pos; positivity) hi2)) (Real.exp_pos _).le)
        rw [mul_pow, Real.sq_sqrt hbase_nn]; linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hδ_nn))
    rw [parabolicInitialSpaceNorm_sub_eq_integrals
      (((solSeq m).contDiff_u t).of_le one_le_two) (((solSeq n).contDiff_u t).of_le one_le_two)
      ((solSeq m).memParabolicInitialSpace_u htmem) ((solSeq n).memParabolicInitialSpace_u htmem)]
    dsimp only [C_tot]; linarith
  have hu_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
      parabolicInitialSpaceNorm ((solSeq m).u t - (solSeq n).u t) < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := inv_nat_add_one_sum_lt (A := C_tot + 1) (by linarith) hε
    exact ⟨N, fun m hm n hn t htmem ↦ (hdiff_bound m n t htmem).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_lt (hN m hm n hn))⟩
  obtain ⟨U, hU_mem, hU_cont, hU_conv, hU_nn_fn⟩ := exists_parabolicInitialSpace_limit
    (fun n t htmem ↦ (solSeq n).memParabolicInitialSpace_u htmem)
    (fun n _ ht₀' ↦ decayingForwardSolution_continuousOn_X (solSeq n) ht₀') hu_cauchy
  have hU_nn : ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ U t v :=
    hU_nn_fn fun n t htmem ↦ Eventually.of_forall fun v ↦ (solSeq n).u_nonneg hB hyK hg_nn htmem v
  have hU_init_ae : U t₀ =ᵐ[volume] g := by
    refine (ae_eq_of_parabolicInitialSpaceNorm_sub_eq_zero
      (decayingForwardSolution_memParabolicInitialSpace_init (solSeq 0))
      (hU_mem t₀ (left_mem_Icc.2 ht.le)) ?_).symm
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (parabolicInitialSpaceNorm_nonneg _)
    obtain ⟨N, hN⟩ := hU_conv ε hε
    have h := hN N le_rfl t₀ (left_mem_Icc.2 ht.le)
    rw [show (solSeq N).u t₀ = g from funext (solSeq N).u_init] at h; linarith
  have hU_weak : IsWeakParabolicDivSolutionOnIoo t₀ t₁ (fun t v ↦ A (y t) v) U :=
    isWeakParabolicDivSolutionOnIoo_of_tendsto (M_A := (d : ℝ) * Lam)
      (mul_nonneg (Nat.cast_nonneg d) hB.Lam_pos.le)
      (fun n t htmem v ξ ↦ norm_toEuclideanLin_le_of_entry_le hB.Lam_pos.le (fun i j ↦ by
        simpa only [mollifyDiffusion_apply] using hB.mollifyDiffusionEntry_abs_le
          (mollifierBump d (hε_pos n)) (hyK t (Ioo_subset_Icc_self htmem)) i j v) ξ)
      (fun t htmem v ξ ↦ norm_toEuclideanLin_le_of_entry_le hB.Lam_pos.le
        (fun i j ↦ hB.abs_entry_le (hyK t (Ioo_subset_Icc_self htmem)) v i j) ξ)
      (fun n t htmem i j ↦ by
        simpa only [mollifyDiffusion_apply] using (hB.mollifyDiffusionEntry_contDiff
          (mollifierBump d (hε_pos n)) (hyK t (Ioo_subset_Icc_self htmem)) i j).continuous)
      (fun t htmem i j ↦ (hB.contDiff_space (hyK t (Ioo_subset_Icc_self htmem)) i j).continuous)
      (fun _ ht₀' _ hε ↦ diffusion_param_equicont hB hU_open hLy0 hyK hyLip ht₀' hε)
      (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := inv_nat_add_one_sum_lt (A := C_A + 1) (by linarith [hB.C_A_nonneg]) hε
        refine ⟨N, fun n hn t htmem i j v ↦ ?_⟩
        have happrox :
            |mollifyDiffusion (mollifierBump d (hε_pos n)) (A (y t)) v i j - A (y t) v i j| ≤
              C_A * (1 / ((n : ℝ) + 1)) := by
          simpa only [mollifyDiffusion_apply, mollifierBump_rOut] using
            hB.mollifyDiffusionEntry_approx_le (mollifierBump d (hε_pos n))
              (hyK t (Ioo_subset_Icc_self htmem)) i j v
        exact happrox.trans ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
          ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
            (by linarith [hB.C_A_nonneg])).trans (hN n hn n hn).le)))
      (fun n t htmem ↦ (solSeq n).memParabolicInitialSpace_u (Ioo_subset_Icc_self htmem))
      (fun t htmem ↦ hU_mem t (Ioo_subset_Icc_self htmem))
      (fun t₀' ht₀' ↦ (hU_cont t₀' (Ioo_subset_Icc_self ht₀')).mono_left
        (nhdsWithin_mono t₀' Ioo_subset_Icc_self))
      (fun ε hε ↦ let ⟨N, hN⟩ := hU_conv ε hε; ⟨N, fun n hn t htmem ↦
        hN n hn t (Ioo_subset_Icc_self htmem)⟩)
      (fun n ↦ decayingForwardSolution_isWeakParabolicDivSolutionOnIoo hB hyK (solSeq n))
  exact ⟨⟨solSeq, U, hU_mem, hU_nn, hU_cont, hU_conv, hU_init_ae, hU_weak⟩⟩

private lemma smoothFlowData_weightedSpaceLNorm_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sf : SmoothFlowData A y t₀ t₁ ht g)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    weightedSpaceLNorm 1 (sf.u t) ≤
      weightedFlowBoundConst d Lam C_A (t₁ - t₀) * weightedSpaceLNorm 1 g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := sf.conv ε hε
  have h1 := decayingForwardSolution_weightedSpaceLNorm_le hB hU_open hLy0 hyK hyLip (sf.solSeq N)
    htmem
  have h2 := hN N le_rfl t htmem
  have htri : weightedSpaceLNorm 1 (sf.u t) ≤ weightedSpaceLNorm 1 ((sf.solSeq N).u t) +
      weightedSpaceLNorm 1 ((sf.solSeq N).u t - sf.u t) := by
    conv_lhs => rw [show sf.u t = (sf.solSeq N).u t - ((sf.solSeq N).u t - sf.u t) by ext x; simp]
    exact weightedSpaceLNorm_one_sub_le ((sf.solSeq N).memParabolicInitialSpace_u htmem).1
      (((sf.solSeq N).memParabolicInitialSpace_u htmem).1.sub (sf.mem_X t htmem).1)
  have h3 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm
    ((sf.solSeq N).u t - sf.u t)).trans h2
  linarith

private lemma parabolicInitialSpaceNorm_sub_comm {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWholeSpaceSobolevH1 f) (hg : MemWholeSpaceSobolevH1 g) :
    parabolicInitialSpaceNorm (f - g) = parabolicInitialSpaceNorm (g - f) := by
  rw [← parabolicInitialSpaceNorm_neg (hf.sub hg)]; congr 1; ext x; simp

private lemma weightedSpaceLNorm_one_sub_comm {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} :
    weightedSpaceLNorm 1 (f - g) = weightedSpaceLNorm 1 (g - f) := by
  rw [← weightedSpaceLNorm_one_neg]; congr 1; ext x; simp

private lemma weightedSpaceLNorm_one_three_sub_le {d : ℕ} {u v a b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemWeightedSpaceL 1 u) (hv : MemWeightedSpaceL 1 v)
    (ha : MemWeightedSpaceL 1 a) (hb : MemWeightedSpaceL 1 b) :
    weightedSpaceLNorm 1 (u - v) ≤ weightedSpaceLNorm 1 (a - u) +
      weightedSpaceLNorm 1 (a - b) + weightedSpaceLNorm 1 (b - v) := by
  rw [show u - v = (u - a) + ((a - b) + (b - v)) by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  have ht1 := weightedSpaceLNorm_one_add_le (hu.sub ha) ((ha.sub hb).add (hb.sub hv))
  have ht2 := weightedSpaceLNorm_one_add_le (ha.sub hb) (hb.sub hv)
  rw [weightedSpaceLNorm_one_sub_comm (f := u)] at ht1; linarith

private lemma smoothFlowData_same_curve_X_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁_cd : ContDiff ℝ 1 g₁) (hg₂_cd : ContDiff ℝ 1 g₂)
    (sf₁ : SmoothFlowData A y t₀ t₁ ht g₁) (sf₂ : SmoothFlowData A y t₀ t₁ ht g₂)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    parabolicInitialSpaceNorm (sf₁.u t - sf₂.u t) ≤
      sameCurveXConst d lam Lam C_A (t₁ - t₀) * parabolicInitialSpaceNorm (g₁ - g₂) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := sf₁.conv (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := sf₂.conv (ε / 2) (half_pos hε)
  set N := max N₁ N₂
  have hmid := decayingForwardSolution_same_curve_X_sub_le hB hU_open hLy0 hyK hyLip
    hg₁_cd hg₂_cd (sf₁.solSeq N) (sf₂.solSeq N) htmem
  have h1 := hN₁ N (le_max_left _ _) t htmem
  have h2 := hN₂ N (le_max_right _ _) t htmem
  have hm1 := sf₁.mem_X t htmem
  have hm2 := sf₂.mem_X t htmem
  have hms1 := (sf₁.solSeq N).memParabolicInitialSpace_u htmem
  have hms2 := (sf₂.solSeq N).memParabolicInitialSpace_u htmem
  rw [show sf₁.u t - sf₂.u t = (sf₁.u t - (sf₁.solSeq N).u t) +
      (((sf₁.solSeq N).u t - (sf₂.solSeq N).u t) + ((sf₂.solSeq N).u t - sf₂.u t)) by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  have ht1 := parabolicInitialSpaceNorm_add_le (hm1.sub hms1) ((hms1.sub hms2).add (hms2.sub hm2))
  have ht2 := parabolicInitialSpaceNorm_add_le (hms1.sub hms2) (hms2.sub hm2)
  rw [parabolicInitialSpaceNorm_sub_comm hm1.2 hms1.2] at ht1
  linarith

private lemma smoothFlowData_two_curves_weighted_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)} {L_y₁ L_y₂ : ℝ} (hLy₁ : 0 ≤ L_y₁) (hLy₂ : 0 ≤ L_y₂)
    (hy₁K : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ K) (hy₂K : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ K)
    (hy₁Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₁ t - y₁ s‖ ≤ L_y₁ * |t - s|)
    (hy₂Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₂ t - y₂ s‖ ≤ L_y₂ * |t - s|)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sf₁ : SmoothFlowData A y₁ t₀ t₁ ht g) (sf₂ : SmoothFlowData A y₂ t₀ t₁ ht g)
    {δ : ℝ} (hδ : 0 ≤ δ) (hy_diff : ∀ s ∈ Icc t₀ t₁, ‖y₁ s - y₂ s‖ ≤ δ)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    weightedSpaceLNorm 1 (sf₁.u t - sf₂.u t) ≤
      weightedFlowStabConst d lam Lam C_A (t₁ - t₀) * δ * weightedSpaceLNorm 1 g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := sf₁.conv (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := sf₂.conv (ε / 2) (half_pos hε)
  set N := max N₁ N₂
  have hmid := decayingForwardSolution_two_curves_weighted_sub_le hB hU_open hLy₁ hLy₂
    hy₁K hy₂K hy₁Lip hy₂Lip (sf₁.solSeq N) (sf₂.solSeq N) hδ hy_diff htmem
  have h1 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm
    ((sf₁.solSeq N).u t - sf₁.u t)).trans (hN₁ N (le_max_left _ _) t htmem)
  have h2 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm
    ((sf₂.solSeq N).u t - sf₂.u t)).trans (hN₂ N (le_max_right _ _) t htmem)
  have htri := weightedSpaceLNorm_one_three_sub_le (sf₁.mem_X t htmem).1 (sf₂.mem_X t htmem).1
    ((sf₁.solSeq N).memParabolicInitialSpace_u htmem).1
    ((sf₂.solSeq N).memParabolicInitialSpace_u htmem).1
  linarith

/-! ### 5. General `X_d` flow and two-curve `weightedSpaceLNorm 1` stability -/

/-- Solution structure for the linear divergence-form parabolic flow on `[t₀, t₁]`. -/
structure LinearParabolicFlow {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t₀ t₁ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Time-dependent parabolic profile `u(t, v)`. -/
  u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Initial condition `u(t₀) = u₀`. -/
  u_init : u t₀ = u₀
  /-- Membership `u(t) ∈ X_d` for every `t ∈ [t₀, t₁]`. -/
  mem_X : ∀ t ∈ Icc t₀ t₁, MemParabolicInitialSpace (u t)
  /-- Almost-everywhere nonnegativity `0 ≤ u(t, v)` for every `t ∈ [t₀, t₁]`. -/
  nonneg : ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ u t v
  /-- Continuity of `t ↦ u(t)` in the `X_d`-norm on `[t₀, t₁]`. -/
  cont_X : ∀ t₀' ∈ Icc t₀ t₁,
    Tendsto (fun t ↦ parabolicInitialSpaceNorm (u t - u t₀')) (𝓝[Icc t₀ t₁] t₀') (𝓝 0)
  /-- Weak divergence-form parabolic solvability on `(t₀, t₁)` with diffusion `A(y(t), v)`. -/
  weak_sol : IsWeakParabolicDivSolutionOnIoo t₀ t₁ (fun t v ↦ A (y t) v) u

/-- Simplification rule rewriting `flow.u t₀` to the initial datum `u₀`. -/
@[simp]
theorem LinearParabolicFlow.u_init_apply {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ t₁ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (flow : LinearParabolicFlow A y t₀ t₁ u₀) : flow.u t₀ = u₀ := flow.u_init

private lemma exists_general_flow_from_approx {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemParabolicInitialSpace u₀)
    (hu₀_nn : ∀ᵐ v ∂volume, 0 ≤ u₀ v)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) (hg_cpt : ∀ n, HasCompactSupport (g n))
    (hg_nn : ∀ n v, 0 ≤ g n v) (hg_mem : ∀ n, MemParabolicInitialSpace (g n))
    (hg_tend : Tendsto (fun n ↦ parabolicInitialSpaceNorm (g n - u₀)) atTop (𝓝 0)) :
    ∃ (sf : (n : ℕ) → SmoothFlowData A y t₀ t₁ ht (g n))
      (flow : LinearParabolicFlow A y t₀ t₁ u₀),
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
        parabolicInitialSpaceNorm ((sf n).u t - flow.u t) ≤ ε) ∧
      (∀ t ∈ Icc t₀ t₁, weightedSpaceLNorm 1 (flow.u t) ≤
        weightedFlowBoundConst d Lam C_A (t₁ - t₀) * weightedSpaceLNorm 1 u₀) := by
  let sf : (n : ℕ) → SmoothFlowData A y t₀ t₁ ht (g n) := fun n ↦
    (exists_smoothFlowData hB hU_open ht hLy0 hyK hyLip (hg_cd n) (hg_cpt n) (hg_nn n)).some
  set C_X : ℝ := sameCurveXConst d lam Lam C_A (t₁ - t₀)
  have hCX_pos : 0 < C_X := by
    dsimp only [C_X, sameCurveXConst]
    linarith [weightedFlowBoundConst_pos d Lam C_A (t₁ - t₀),
      Real.exp_pos (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / (2 * lam)) * (t₁ - t₀))]
  have hu_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
      parabolicInitialSpaceNorm ((sf m).u t - (sf n).u t) < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_tend (ε / (2 * C_X)) (by positivity)
    refine ⟨N, fun m hm n hn t htmem ↦ ?_⟩
    have hm' : parabolicInitialSpaceNorm (g m - u₀) < ε / (2 * C_X) := by
      have h := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at h
      exact h
    have hn' : parabolicInitialSpaceNorm (g n - u₀) < ε / (2 * C_X) := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at h
      exact h
    have hg_diff : parabolicInitialSpaceNorm (g m - g n) < ε / C_X := by
      rw [show g m - g n = (g m - u₀) + (u₀ - g n) by ext x; simp]
      have htri := parabolicInitialSpaceNorm_add_le ((hg_mem m).sub hu₀) (hu₀.sub (hg_mem n))
      rw [parabolicInitialSpaceNorm_sub_comm hu₀.2 (hg_mem n).2] at htri
      linarith [show ε / (2 * C_X) + ε / (2 * C_X) = ε / C_X by ring]
    calc parabolicInitialSpaceNorm ((sf m).u t - (sf n).u t)
        ≤ C_X * parabolicInitialSpaceNorm (g m - g n) :=
          smoothFlowData_same_curve_X_sub_le hB hU_open hLy0 hyK hyLip
            ((hg_cd m).of_le (by simp)) ((hg_cd n).of_le (by simp)) (sf m) (sf n) htmem
      _ < C_X * (ε / C_X) := mul_lt_mul_of_pos_left hg_diff hCX_pos
      _ = ε := mul_div_cancel₀ ε hCX_pos.ne'
  obtain ⟨U, hU_mem, hU_cont, hU_conv, hU_nn_fn⟩ := exists_parabolicInitialSpace_limit
    (fun n t htmem ↦ (sf n).mem_X t htmem) (fun n _ ht₀' ↦ (sf n).cont_X _ ht₀') hu_cauchy
  have hU_nn : ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ U t v :=
    hU_nn_fn fun n t htmem ↦ (sf n).nonneg t htmem
  have hU_init_ae : U t₀ =ᵐ[volume] u₀ := by
    refine ae_eq_of_parabolicInitialSpaceNorm_sub_eq_zero (hU_mem t₀ (left_mem_Icc.2 ht.le)) hu₀ ?_
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (parabolicInitialSpaceNorm_nonneg _)
    obtain ⟨N₁, hN₁⟩ := hU_conv (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hg_tend (ε / 2) (half_pos hε)
    set N := max N₁ N₂
    have h1 := hN₁ N (le_max_left _ _) t₀ (left_mem_Icc.2 ht.le)
    have h2 : parabolicInitialSpaceNorm (g N - u₀) < ε / 2 := by
      have h := hN₂ N (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at h
      exact h
    rw [show U t₀ - u₀ = (U t₀ - (sf N).u t₀) + ((sf N).u t₀ - u₀) by ext x; simp]
    have htri := parabolicInitialSpaceNorm_add_le
      ((hU_mem t₀ (left_mem_Icc.2 ht.le)).sub ((sf N).mem_X t₀ (left_mem_Icc.2 ht.le)))
      (((sf N).mem_X t₀ (left_mem_Icc.2 ht.le)).sub hu₀)
    have h1' : parabolicInitialSpaceNorm (U t₀ - (sf N).u t₀) =
        parabolicInitialSpaceNorm ((sf N).u t₀ - U t₀) :=
      parabolicInitialSpaceNorm_sub_comm (hU_mem t₀ (left_mem_Icc.2 ht.le)).2
        ((sf N).mem_X t₀ (left_mem_Icc.2 ht.le)).2
    have h2' : parabolicInitialSpaceNorm ((sf N).u t₀ - u₀) =
        parabolicInitialSpaceNorm (g N - u₀) :=
      parabolicInitialSpaceNorm_congr_ae ((sf N).u_init_ae.sub EventuallyEq.rfl)
    linarith
  have hU_weak : IsWeakParabolicDivSolutionOnIoo t₀ t₁ (fun t v ↦ A (y t) v) U :=
    isWeakParabolicDivSolutionOnIoo_of_tendsto (M_A := (d : ℝ) * Lam)
      (mul_nonneg (Nat.cast_nonneg d) hB.Lam_pos.le)
      (fun _ t htmem v ξ ↦ norm_toEuclideanLin_le_of_entry_le hB.Lam_pos.le
        (fun i j ↦ hB.abs_entry_le (hyK t (Ioo_subset_Icc_self htmem)) v i j) ξ)
      (fun t htmem v ξ ↦ norm_toEuclideanLin_le_of_entry_le hB.Lam_pos.le
        (fun i j ↦ hB.abs_entry_le (hyK t (Ioo_subset_Icc_self htmem)) v i j) ξ)
      (fun _ t htmem i j ↦ (hB.contDiff_space (hyK t (Ioo_subset_Icc_self htmem)) i j).continuous)
      (fun t htmem i j ↦ (hB.contDiff_space (hyK t (Ioo_subset_Icc_self htmem)) i j).continuous)
      (fun _ ht₀' _ hε ↦ diffusion_param_equicont hB hU_open hLy0 hyK hyLip ht₀' hε)
      (fun ε hε ↦ ⟨0, fun _ _ _ _ _ _ _ ↦ by simpa using hε.le⟩)
      (fun n t htmem ↦ (sf n).mem_X t (Ioo_subset_Icc_self htmem))
      (fun t htmem ↦ hU_mem t (Ioo_subset_Icc_self htmem))
      (fun t₀' ht₀' ↦ (hU_cont t₀' (Ioo_subset_Icc_self ht₀')).mono_left
        (nhdsWithin_mono t₀' Ioo_subset_Icc_self))
      (fun ε hε ↦ let ⟨N, hN⟩ := hU_conv ε hε; ⟨N, fun n hn t htmem ↦
        hN n hn t (Ioo_subset_Icc_self htmem)⟩)
      (fun n ↦ (sf n).weak_sol)
  classical
  let uF : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ if t = t₀ then u₀ else U t
  have huF_ae : ∀ t, uF t =ᵐ[volume] U t := fun t ↦ by
    by_cases h : t = t₀ <;> simp only [uF, h, ↓reduceIte]
    exacts [hU_init_ae.symm, EventuallyEq.rfl]
  have huF_mem : ∀ t ∈ Icc t₀ t₁, MemParabolicInitialSpace (uF t) := fun t htmem ↦ by
    by_cases h : t = t₀ <;> simp only [uF, h, ↓reduceIte]
    exacts [hu₀, hU_mem t htmem]
  have huF_nn : ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ uF t v := fun t htmem ↦ by
    by_cases h : t = t₀ <;> simp only [uF, h, ↓reduceIte]
    exacts [hu₀_nn, hU_nn t htmem]
  have huF_cont : ∀ t₀' ∈ Icc t₀ t₁,
      Tendsto (fun t ↦ parabolicInitialSpaceNorm (uF t - uF t₀')) (𝓝[Icc t₀ t₁] t₀') (𝓝 0) :=
    fun t₀' ht₀' ↦ (hU_cont t₀' ht₀').congr fun t ↦
      parabolicInitialSpaceNorm_congr_ae ((huF_ae t).symm.sub (huF_ae t₀').symm)
  have huF_weak : IsWeakParabolicDivSolutionOnIoo t₀ t₁ (fun t v ↦ A (y t) v) uF := by
    rw [isWeakParabolicDivSolutionOnIoo_iff]
    refine ⟨fun t htmem ↦ (huF_mem t (Ioo_subset_Icc_self htmem)).2, fun ψ hcd hcs hts ↦ ?_⟩
    obtain ⟨h1, h2, hid⟩ := (isWeakParabolicDivSolutionOnIoo_iff.mp hU_weak).2 ψ hcd hcs hts
    have hfun_eq : ∀ t ∈ Ioo t₀ t₁, uF t = U t :=
      fun t htmem ↦ by simp only [uF, ne_of_gt htmem.1, ↓reduceIte]
    refine ⟨h1.congr_fun (fun t htmem ↦ by rw [hfun_eq t htmem]) measurableSet_Ioo,
      h2.congr_fun (fun t htmem ↦ by rw [hfun_eq t htmem]) measurableSet_Ioo, ?_⟩
    have hI1 : ∫ t in Ioo t₀ t₁, ∫ v, uF t v * deriv (fun s ↦ ψ (s, v)) t =
        ∫ t in Ioo t₀ t₁, ∫ v, U t v * deriv (fun s ↦ ψ (s, v)) t :=
      setIntegral_congr_fun measurableSet_Ioo fun t htmem ↦ by rw [hfun_eq t htmem]
    have hI2 : ∫ t in Ioo t₀ t₁, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (uF t) v)) =
        ∫ t in Ioo t₀ t₁, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (U t) v)) :=
      setIntegral_congr_fun measurableSet_Ioo fun t htmem ↦ by rw [hfun_eq t htmem]
    rw [hI1, hI2]; exact hid
  let flow : LinearParabolicFlow A y t₀ t₁ u₀ :=
    ⟨uF, by simp [uF], huF_mem, huF_nn, huF_cont, huF_weak⟩
  have hflow_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
      parabolicInitialSpaceNorm ((sf n).u t - flow.u t) ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hU_conv ε hε
    exact ⟨N, fun n hn t htmem ↦ by
      rw [parabolicInitialSpaceNorm_congr_ae (EventuallyEq.rfl.sub (huF_ae t))]
      exact hN n hn t htmem⟩
  have hflow_bd : ∀ t ∈ Icc t₀ t₁, weightedSpaceLNorm 1 (flow.u t) ≤
      weightedFlowBoundConst d Lam C_A (t₁ - t₀) * weightedSpaceLNorm 1 u₀ := fun t htmem ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set W := weightedFlowBoundConst d Lam C_A (t₁ - t₀)
    have hW_pos : 0 < W := weightedFlowBoundConst_pos ..
    obtain ⟨N₁, hN₁⟩ := hflow_conv (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hg_tend (ε / (2 * W)) (by positivity)
    set N := max N₁ N₂
    have h1 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm
      ((sf N).u t - flow.u t)).trans (hN₁ N (le_max_left _ _) t htmem)
    have h2 : weightedSpaceLNorm 1 (g N - u₀) < ε / (2 * W) := by
      have h := hN₂ N (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at h
      exact (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm (g N - u₀)).trans_lt h
    have h3 := smoothFlowData_weightedSpaceLNorm_le hB hU_open hLy0 hyK hyLip (sf N) htmem
    have htri_u : weightedSpaceLNorm 1 (flow.u t) ≤
        weightedSpaceLNorm 1 ((sf N).u t) + weightedSpaceLNorm 1 ((sf N).u t - flow.u t) := by
      conv_lhs => rw [show flow.u t = (sf N).u t - ((sf N).u t - flow.u t) by ext x; simp]
      exact weightedSpaceLNorm_one_sub_le ((sf N).mem_X t htmem).1
        (((sf N).mem_X t htmem).1.sub (flow.mem_X t htmem).1)
    have htri_g : weightedSpaceLNorm 1 (g N) ≤
        weightedSpaceLNorm 1 u₀ + weightedSpaceLNorm 1 (g N - u₀) := by
      conv_lhs => rw [show g N = u₀ + (g N - u₀) by ext x; simp]
      exact weightedSpaceLNorm_one_add_le hu₀.1 ((hg_mem N).1.sub hu₀.1)
    have hWmul : W * weightedSpaceLNorm 1 (g N - u₀) < ε / 2 := by
      have := mul_lt_mul_of_pos_left h2 hW_pos
      linarith [show W * (ε / (2 * W)) = ε / 2 by have := hW_pos.ne'; field_simp]
    nlinarith
  exact ⟨sf, flow, hflow_conv, hflow_bd⟩

/-- Existence of a linear divergence-form parabolic flow on `[t₀, t₁]` for any admissible initial
datum `u₀ ∈ X_d` (`0 ≤ᵐ u₀`) and any Lipschitz curve `y : [t₀, t₁] → K`, together with the
`L_y`-independent `weightedSpaceLNorm 1` growth bound. -/
theorem exists_linearParabolicFlow {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemParabolicInitialSpace u₀)
    (hu₀_nn : ∀ᵐ v ∂volume, 0 ≤ u₀ v) :
    ∃ flow : LinearParabolicFlow A y t₀ t₁ u₀,
      ∀ t ∈ Icc t₀ t₁, weightedSpaceLNorm 1 (flow.u t) ≤
        weightedFlowBoundConst d Lam C_A (t₁ - t₀) * weightedSpaceLNorm 1 u₀ := by
  obtain ⟨g, hg_cd, hg_cpt, hg_nn, hg_mem, hg_tend⟩ :=
    exists_smooth_nonneg_approx_parabolicInitialSpace hu₀ hu₀_nn
  obtain ⟨_, flow, _, hbd⟩ := exists_general_flow_from_approx hB hU_open ht hLy0 hyK hyLip
    hu₀ hu₀_nn hg_cd hg_cpt hg_nn hg_mem hg_tend
  exact ⟨flow, hbd⟩

/-- `L_y`-independent and `H¹`-independent two-curve stability estimate in `weightedSpaceLNorm 1`
for any pair of `LinearParabolicFlow`s sharing the same initial datum `u₀`. -/
theorem linearParabolicFlow_weightedSpaceLNorm_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)} {L_y₁ L_y₂ : ℝ} (hLy₁ : 0 ≤ L_y₁) (hLy₂ : 0 ≤ L_y₂)
    (hy₁K : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ K) (hy₂K : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ K)
    (hy₁Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₁ t - y₁ s‖ ≤ L_y₁ * |t - s|)
    (hy₂Lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y₂ t - y₂ s‖ ≤ L_y₂ * |t - s|)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemParabolicInitialSpace u₀)
    (hu₀_nn : ∀ᵐ v ∂volume, 0 ≤ u₀ v)
    (flow₁ : LinearParabolicFlow A y₁ t₀ t₁ u₀) (flow₂ : LinearParabolicFlow A y₂ t₀ t₁ u₀)
    {δ : ℝ} (hδ : 0 ≤ δ) (hy_diff : ∀ s ∈ Icc t₀ t₁, ‖y₁ s - y₂ s‖ ≤ δ)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    weightedSpaceLNorm 1 (flow₁.u t - flow₂.u t) ≤
      weightedFlowStabConst d lam Lam C_A (t₁ - t₀) * δ * weightedSpaceLNorm 1 u₀ := by
  obtain ⟨g, hg_cd, hg_cpt, hg_nn, hg_mem, hg_tend⟩ :=
    exists_smooth_nonneg_approx_parabolicInitialSpace hu₀ hu₀_nn
  obtain ⟨sf₁, fl₁, hconv₁, _⟩ := exists_general_flow_from_approx hB hU_open ht hLy₁ hy₁K hy₁Lip
    hu₀ hu₀_nn hg_cd hg_cpt hg_nn hg_mem hg_tend
  obtain ⟨sf₂, fl₂, hconv₂, _⟩ := exists_general_flow_from_approx hB hU_open ht hLy₂ hy₂K hy₂Lip
    hu₀ hu₀_nn hg_cd hg_cpt hg_nn hg_mem hg_tend
  have hfl_bound : ∀ s ∈ Icc t₀ t₁, weightedSpaceLNorm 1 (fl₁.u s - fl₂.u s) ≤
      weightedFlowStabConst d lam Lam C_A (t₁ - t₀) * δ * weightedSpaceLNorm 1 u₀ := fun s hs ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set S := weightedFlowStabConst d lam Lam C_A (t₁ - t₀) * δ
    have hS_nn : 0 ≤ S := mul_nonneg (weightedFlowStabConst_nonneg d hB.lam_pos hB.Lam_pos.le
      hB.C_A_nonneg (sub_pos.mpr ht).le) hδ
    obtain ⟨N₁, hN₁⟩ := hconv₁ (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hconv₂ (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hg_tend (ε / (3 * (S + 1))) (by positivity)
    set N := max (max N₁ N₂) N₃
    have h1 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm ((sf₁ N).u s - fl₁.u s)).trans
      (hN₁ N ((le_max_left _ _).trans (le_max_left _ _)) s hs)
    have h2 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm ((sf₂ N).u s - fl₂.u s)).trans
      (hN₂ N ((le_max_right _ _).trans (le_max_left _ _)) s hs)
    have h3 : weightedSpaceLNorm 1 (g N - u₀) < ε / (3 * (S + 1)) := by
      have h := hN₃ N (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at h
      exact (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm (g N - u₀)).trans_lt h
    have hmid := smoothFlowData_two_curves_weighted_sub_le hB hU_open hLy₁ hLy₂
      hy₁K hy₂K hy₁Lip hy₂Lip (sf₁ N) (sf₂ N) hδ hy_diff hs
    have htri := weightedSpaceLNorm_one_three_sub_le (fl₁.mem_X s hs).1 (fl₂.mem_X s hs).1
      ((sf₁ N).mem_X s hs).1 ((sf₂ N).mem_X s hs).1
    have htri_g : weightedSpaceLNorm 1 (g N) ≤
        weightedSpaceLNorm 1 u₀ + weightedSpaceLNorm 1 (g N - u₀) := by
      conv_lhs => rw [show g N = u₀ + (g N - u₀) by ext x; simp]
      exact weightedSpaceLNorm_one_add_le hu₀.1 ((hg_mem N).1.sub hu₀.1)
    have hSmul : S * weightedSpaceLNorm 1 (g N - u₀) ≤ ε / 3 := by
      have hle := mul_le_mul (by linarith : S ≤ S + 1) h3.le (weightedSpaceLNorm_nonneg _ _)
        (by linarith)
      have heq : (S + 1) * (ε / (3 * (S + 1))) = ε / 3 := by
        have hne : S + 1 ≠ 0 := by linarith
        field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_left htri_g hS_nn]
  have hident : ∀ (y : ℝ → EuclideanSpace ℝ (Fin m)) (L_y : ℝ), 0 ≤ L_y →
      (∀ s ∈ Icc t₀ t₁, y s ∈ K) →
      (∀ s ∈ Icc t₀ t₁, ∀ r ∈ Icc t₀ t₁, ‖y s - y r‖ ≤ L_y * |s - r|) →
      ∀ (f₁ f₂ : LinearParabolicFlow A y t₀ t₁ u₀),
        ∀ s ∈ Ioo t₀ t₁, f₁.u s =ᵐ[volume] f₂.u s := fun y L_y hLy hyK hyLip f₁ f₂ s hs ↦ by
    have hy_cont : ContinuousOn y (Ico t₀ t₁) := fun r hr ↦ by
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds r (div_pos hε (by linarith : 0 < L_y + 1))),
        self_mem_nhdsWithin] with q hq hqmem
      rw [dist_eq_norm]
      have hd : |q - r| < ε / (L_y + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using hq
      calc ‖y q - y r‖ ≤ L_y * |q - r| :=
            hyLip q (Ico_subset_Icc_self hqmem) r (Ico_subset_Icc_self hr)
        _ ≤ (L_y + 1) * |q - r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L_y + 1) * (ε / (L_y + 1)) := mul_lt_mul_of_pos_left hd (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hcont_int : ∀ (f : LinearParabolicFlow A y t₀ t₁ u₀), ∀ t₀' ∈ Ioo t₀ t₁,
        Tendsto (fun r ↦ parabolicInitialSpaceENorm (f.u r - f.u t₀')) (𝓝 t₀') (𝓝 0) :=
      fun f t₀' ht₀' ↦ by
      have hmem_ev : ∀ᶠ r in 𝓝 t₀', MemParabolicInitialSpace (f.u r - f.u t₀') := by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀'] with r hr
        exact (f.mem_X r (Ioo_subset_Icc_self hr)).sub (f.mem_X t₀' (Ioo_subset_Icc_self ht₀'))
      have hnorm :
          Tendsto (fun r ↦ parabolicInitialSpaceNorm (f.u r - f.u t₀')) (𝓝 t₀') (𝓝 0) := by
        have h := f.cont_X t₀' (Ioo_subset_Icc_self ht₀')
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht₀'.1 ht₀'.2)] at h
      exact (tendsto_parabolicInitialSpaceNorm_nhds_zero_iff hmem_ev).mp hnorm
    have hinit_l2 : ∀ (f : LinearParabolicFlow A y t₀ t₁ u₀),
        Tendsto (fun r ↦ eLpNorm (f.u r - u₀) 2 volume) (𝓝[>] t₀) (𝓝 0) := fun f ↦ by
      have h := f.cont_X t₀ (left_mem_Icc.2 ht.le); rw [f.u_init] at h
      have hmono : 𝓝[>] t₀ ≤ 𝓝[Icc t₀ t₁] t₀ := by
        rw [← nhdsWithin_inter_of_mem (Ioo_mem_nhdsGT ht)]
        exact nhdsWithin_mono t₀ fun r hr ↦ Ioo_subset_Icc_self hr.1
      have hmem_ev : ∀ᶠ r in 𝓝[>] t₀, MemParabolicInitialSpace (f.u r - u₀) := by
        filter_upwards [Ioo_mem_nhdsGT ht] with r hr
        exact (f.mem_X r (Ioo_subset_Icc_self hr)).sub hu₀
      have hen : Tendsto (fun r ↦ parabolicInitialSpaceENorm (f.u r - u₀)) (𝓝[>] t₀) (𝓝 0) :=
        (tendsto_parabolicInitialSpaceNorm_nhds_zero_iff hmem_ev).mp (h.mono_left hmono)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hen (fun _ ↦ zero_le)
        fun r ↦ ?_
      classical
      by_cases hH : MemWholeSpaceSobolevH1 (f.u r - u₀)
      · rw [parabolicInitialSpaceENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hH h,
          weightedSpaceLENorm_apply]; exact le_trans le_add_self le_self_add
      · rw [parabolicInitialSpaceENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hH]; exact le_top
    exact weak_parabolic_unique_on_Ioo hU_open hB.isElliptic hy_cont
      (fun r hr ↦ hB.subset (hyK r (Ico_subset_Icc_self hr))) hu₀.1.2
      (fun r hr ↦ f₁.mem_X r (Ioo_subset_Icc_self hr))
      (fun r hr ↦ f₂.mem_X r (Ioo_subset_Icc_self hr))
      (hcont_int f₁) (hcont_int f₂) (hinit_l2 f₁) (hinit_l2 f₂) f₁.weak_sol f₂.weak_sol s hs
  have hoo_bound : ∀ s ∈ Ioo t₀ t₁, weightedSpaceLNorm 1 (flow₁.u s - flow₂.u s) ≤
      weightedFlowStabConst d lam Lam C_A (t₁ - t₀) * δ * weightedSpaceLNorm 1 u₀ := fun s hs ↦ by
    rw [weightedSpaceLNorm_congr_ae
      ((hident y₁ L_y₁ hLy₁ hy₁K hy₁Lip flow₁ fl₁ s hs).sub
        (hident y₂ L_y₂ hLy₂ hy₂K hy₂Lip flow₂ fl₂ s hs))]
    exact hfl_bound s (Ioo_subset_Icc_self hs)
  rcases eq_or_lt_of_le htmem.1 with ht0_eq | ht_gt
  · rw [← ht0_eq, flow₁.u_init, flow₂.u_init, sub_self, weightedSpaceLNorm_zero]
    exact mul_nonneg (mul_nonneg (weightedFlowStabConst_nonneg d hB.lam_pos hB.Lam_pos.le
      hB.C_A_nonneg (sub_pos.mpr ht).le) hδ) (weightedSpaceLNorm_nonneg _ _)
  rcases eq_or_lt_of_le htmem.2 with ht1_eq | ht_lt
  · rw [ht1_eq]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := Metric.tendsto_nhds.mp (flow₁.cont_X t₁ (right_mem_Icc.2 ht.le)) (ε / 2)
      (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp (flow₂.cont_X t₁ (right_mem_Icc.2 ht.le)) (ε / 2)
      (half_pos hε)
    have hIoo : Ioo t₀ t₁ ∈ 𝓝[<] t₁ := Ioo_mem_nhdsLT ht
    have hmono : 𝓝[<] t₁ ≤ 𝓝[Icc t₀ t₁] t₁ := by
      rw [← nhdsWithin_inter_of_mem hIoo]
      exact nhdsWithin_mono t₁ fun r hr ↦ Ioo_subset_Icc_self hr.1
    have hev : ∀ᶠ s in 𝓝[<] t₁, s ∈ Ioo t₀ t₁ ∧
        parabolicInitialSpaceNorm (flow₁.u s - flow₁.u t₁) < ε / 2 ∧
        parabolicInitialSpaceNorm (flow₂.u s - flow₂.u t₁) < ε / 2 := by
      filter_upwards [hIoo, hmono h1, hmono h2] with s hs hs1 hs2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at hs1 hs2
      exact ⟨hs, hs1, hs2⟩
    obtain ⟨s, hs, hs1, hs2⟩ := hev.exists
    have htri := weightedSpaceLNorm_one_three_sub_le (flow₁.mem_X t₁ (right_mem_Icc.2 ht.le)).1
      (flow₂.mem_X t₁ (right_mem_Icc.2 ht.le)).1 (flow₁.mem_X s (Ioo_subset_Icc_self hs)).1
      (flow₂.mem_X s (Ioo_subset_Icc_self hs)).1
    have hw1 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm
      (flow₁.u s - flow₁.u t₁)).trans_lt hs1
    have hw2 := (weightedSpaceLNorm_one_le_parabolicInitialSpaceNorm
      (flow₂.u s - flow₂.u t₁)).trans_lt hs2
    linarith [hoo_bound s hs]
  · exact hoo_bound t ⟨ht_gt, ht_lt⟩

end TauCeti.PDE
