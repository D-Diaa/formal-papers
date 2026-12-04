module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# 1D Iterated Gradients, Sobolev Derivative Ladder, and `C^{n-1}` Representatives

Develops the foundational one-dimensional structure of `TauCeti.Wkp` and `TauCeti.Wkp0` on a
bounded open interval `(a, b) ⊂ ℝ`:

1. **1D `IteratedGradient` identification**: `TauCeti.IteratedGradient.evalIteratedGradientOneₗᵢ`
   identifying `IteratedGradient ℝ k ≃ₗᵢ[ℝ] ℝ` and `iteratedGradientChain f k x` with
   `iteratedDeriv (k + 1) f x`.
2. **Derivative ladder & zero-boundary stability**: `TauCeti.Wkp.intervalDerivL`,
   `TauCeti.Wkp0.intervalDerivL`, `TauCeti.Wkp.intervalLowerOrderL`,
   `TauCeti.Wkp0.intervalLowerOrderL`, `TauCeti.Wkp.intervalIteratedDerivL`,
   `TauCeti.Wkp0.intervalIteratedDerivL`, `TauCeti.Wkp.intervalTopDerivL`, and
   `TauCeti.Wkp0.intervalTopDerivL`.
3. **`C^{n-1}([a, b])` derivative representatives & boundary vanishing**:
   `TauCeti.Wkp.intervalDerivRepL`, FTC, `C^{n-1}(a, b)` regularity, and vanishing of all
   derivatives of order `< n` at `a` and `b` on `W^{n,p}_0(a, b)`.

## Main declarations

* `TauCeti.IteratedGradient.evalIteratedGradientOneₗᵢ`,
  `TauCeti.IteratedGradient.evalIteratedGradientOneₗᵢ_zero`,
  `TauCeti.IteratedGradient.evalIteratedGradientOneₗᵢ_succ`,
  `TauCeti.IteratedGradient.evalIteratedGradientOneₗᵢ_symm_zero`,
  `TauCeti.IteratedGradient.evalIteratedGradientOneₗᵢ_symm_succ_apply`,
  `TauCeti.IteratedGradient.evalIteratedGradientOneₗᵢ_iteratedGradientChain`
* `TauCeti.Wkp.intervalDerivL`, `TauCeti.Wkp0.intervalDerivL`,
  `TauCeti.Wkp.intervalLowerOrderL`, `TauCeti.Wkp0.intervalLowerOrderL`,
  `TauCeti.Wkp.intervalIteratedDerivL`, `TauCeti.Wkp0.intervalIteratedDerivL`,
  `TauCeti.Wkp.intervalTopDerivL`, `TauCeti.Wkp0.intervalTopDerivL`,
  `TauCeti.Wkp.norm_intervalTopDerivL_eq`, `TauCeti.Wkp.intervalTopDerivL_ae_eq_of_contDiffOn`
* `TauCeti.Wkp.intervalDerivRepL`, `TauCeti.Wkp.value_ae_eq_intervalDerivRepL`,
  `TauCeti.Wkp.hasDerivAt_intervalDerivRepL`, `TauCeti.Wkp.integral_intervalDerivRepL_eq_sub`,
  `TauCeti.Wkp.contDiffOn_intervalDerivRepL_zero`, `TauCeti.Wkp0.intervalDerivRepL_left_eq_zero`,
  `TauCeti.Wkp0.intervalDerivRepL_right_eq_zero`
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval Topology

/-! ### Section 1: 1D `IteratedGradient` identification -/

namespace TauCeti.IteratedGradient

section IteratedGradientOne

private def evalOneStepₗᵢ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ →L[ℝ] F) ≃ₗᵢ[ℝ] F where
  toFun A := A 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ContinuousLinearMap.toSpanSingleton ℝ y
  left_inv A := ContinuousLinearMap.ext fun t ↦ by
    change ContinuousLinearMap.toSpanSingleton ℝ (A 1) t = A t
    rw [ContinuousLinearMap.toSpanSingleton_apply, ← map_smul, smul_eq_mul, mul_one]
  right_inv y := by simp
  norm_map' A := by
    change ‖A 1‖ = ‖A‖
    refine le_antisymm (by simpa only [norm_one, mul_one] using A.le_opNorm (1 : ℝ)) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t ↦ ?_
    have ht : A t = t • A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A t (1 : ℝ)
    rw [ht, norm_smul, mul_comm]

/-- Canonical linear isometric identification `IteratedGradient ℝ k ≃ₗᵢ[ℝ] ℝ` obtained by
evaluating each nested continuous linear map at `1 : ℝ`. -/
def evalIteratedGradientOneₗᵢ : (k : ℕ) → IteratedGradient ℝ k ≃ₗᵢ[ℝ] ℝ
  | 0 => LinearIsometryEquiv.refl ℝ ℝ
  | k + 1 => evalOneStepₗᵢ.trans (evalIteratedGradientOneₗᵢ k)

/-- At `k = 0`, `evalIteratedGradientOneₗᵢ 0` is the identity on `ℝ`. -/
theorem evalIteratedGradientOneₗᵢ_zero (x : IteratedGradient ℝ 0) :
    evalIteratedGradientOneₗᵢ 0 x = x := by rfl

/-- At `k + 1`, `evalIteratedGradientOneₗᵢ (k + 1)` evaluates at `1 : ℝ` and recurses. -/
theorem evalIteratedGradientOneₗᵢ_succ (k : ℕ) (A : IteratedGradient ℝ (k + 1)) :
    evalIteratedGradientOneₗᵢ (k + 1) A = evalIteratedGradientOneₗᵢ k (A 1) := by rfl

/-- At `k = 0`, `(evalIteratedGradientOneₗᵢ 0).symm` is the identity on `ℝ`. -/
theorem evalIteratedGradientOneₗᵢ_symm_zero (x : ℝ) :
    (evalIteratedGradientOneₗᵢ 0).symm x = x := by rfl

/-- At `k + 1`, `(evalIteratedGradientOneₗᵢ (k + 1)).symm x` maps `t` to
`t • (evalIteratedGradientOneₗᵢ k).symm x`. -/
theorem evalIteratedGradientOneₗᵢ_symm_succ_apply (k : ℕ) (x t : ℝ) :
    (evalIteratedGradientOneₗᵢ (k + 1)).symm x t = t • (evalIteratedGradientOneₗᵢ k).symm x := by
  rfl

private lemma linearIsometryEquiv_deriv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] ℝ) (h : ℝ → F) (x : ℝ) :
    e (deriv h x) = deriv (fun y ↦ e (h y)) x := by
  let L : F →L[ℝ] ℝ := (e : F →L[ℝ] ℝ)
  let Lsymm : ℝ →L[ℝ] F := (e.symm : ℝ →L[ℝ] F)
  by_cases hd : DifferentiableAt ℝ h x
  · exact (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv.symm
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ e (h y)) x := fun hcomp ↦
      hd (by simpa [Lsymm, Function.comp_def] using Lsymm.differentiableAt.comp x hcomp)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]

/-- On `ℝ`, evaluating `iteratedGradientChain f k x` under `evalIteratedGradientOneₗᵢ k` yields
`iteratedDeriv (k + 1) f x` (unconditionally, and in particular for `ContDiffAt ℝ (k + 1) f x`). -/
theorem evalIteratedGradientOneₗᵢ_iteratedGradientChain (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    evalIteratedGradientOneₗᵢ k (iteratedGradientChain f k x) = iteratedDeriv (k + 1) f x := by
  induction k generalizing x with
  | zero =>
    rw [evalIteratedGradientOneₗᵢ_zero, iteratedGradientChain_zero, iteratedDeriv_one,
      _root_.gradient]
    have hdual : (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ f x) = fderiv ℝ f x 1 := by
      simpa using (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ)) (y := fderiv ℝ f x))
    rw [hdual, fderiv_apply_one_eq_deriv]
  | succ k ih =>
    rw [iteratedGradientChain_succ, evalIteratedGradientOneₗᵢ_succ, fderiv_apply_one_eq_deriv,
      linearIsometryEquiv_deriv_comp, iteratedDeriv_succ]
    simp only [ih]

end IteratedGradientOne

end TauCeti.IteratedGradient

open TauCeti.IteratedGradient

/-! ### Section 2: 1D Sobolev derivative ladder and zero-boundary stability -/

section DerivativeLadder

namespace TauCeti.Wkp

private def stepIso (k : ℕ) : IteratedGradient ℝ (k + 1) ≃ₗᵢ[ℝ] IteratedGradient ℝ k :=
  (evalIteratedGradientOneₗᵢ (k + 1)).trans (evalIteratedGradientOneₗᵢ k).symm

private lemma eval_stepIso (k : ℕ) (A : IteratedGradient ℝ (k + 1)) :
    evalIteratedGradientOneₗᵢ k (stepIso k A) = evalIteratedGradientOneₗᵢ (k + 1) A := by
  simp [stepIso]

private lemma stepIso_zero (A : IteratedGradient ℝ 1) : stepIso 0 A = A 1 := by rfl

private lemma stepIso_succ (k : ℕ) (A : IteratedGradient ℝ (k + 2)) :
    stepIso (k + 1) A =
      (stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).comp A := by
  ext
  rw [ContinuousLinearMap.comp_apply]
  change ((evalIteratedGradientOneₗᵢ (k + 1)).symm (evalIteratedGradientOneₗᵢ (k + 2) A)) 1 =
    stepIso k (A 1)
  rw [evalIteratedGradientOneₗᵢ_succ, evalIteratedGradientOneₗᵢ_symm_succ_apply, one_smul]
  rfl

private lemma norm_compLpL_of_linearIsometryEquiv {E F G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : F ≃ₗᵢ[ℝ] G) (f : Lp F p μ) :
    ‖(e : F →L[ℝ] G).compLpL p μ f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(e : F →L[ℝ] G).coeFn_compLpL f] with x hx
  have hnorm : ‖((e : F →L[ℝ] G) (f x))‖ = ‖f x‖ := e.norm_map (f x)
  exact (congrArg norm hx).trans hnorm

private lemma hasWeakLineDerivOn_one_of_iteratedGradient_zero {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.value 1 u)
      (Wkp.iteratedGradient 0 u) 1 := by
  refine ((Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv
    (Eventually.of_forall fun x ↦ ?_)
  simp [innerSL_apply_apply]

private structure IntervalDerivSuccPackage (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) where
  op : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2) →L[ℝ]
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)
  hasWeak : ∀ u, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
    (Wkp.value (k + 2) u) (Wkp.value (k + 1) (op u)) 1
  iteratedGrad : ∀ u, Wkp.iteratedGradient k (op u) =
    (stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).compLpL p
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
      (Wkp.iteratedGradient (k + 1) u)
  opNorm_le : ∀ u, ‖op u‖ ≤ 2 * ‖u‖

private def intervalDerivSuccPackageAux (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (k : ℕ) → IntervalDerivSuccPackage a b p k
  | 0 =>
    { op := Wkp.derivW1pL a b p
      hasWeak := fun u ↦ by
        let u2 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 := u
        let w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := Wkp.derivW1pL a b p u2
        change HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.value 2 u2)
          (Wkp.value 1 w) 1
        rw [Wkp.value_one w, Wkp.value_derivW1pL u2, ← Wkp.value_lowerOrder_one u2]
        refine ((W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u2)).hasWeakLineDerivOn
          (1 : ℝ)).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
        simp [innerSL_apply_apply]
      iteratedGrad := fun u ↦ by
        let u2 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 := u
        let w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := Wkp.derivW1pL a b p u2
        change Wkp.iteratedGradient 0 w =
          (stepIso 0 : IteratedGradient ℝ 1 →L[ℝ] IteratedGradient ℝ 0).compLpL p
            (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
            (Wkp.iteratedGradient 1 u2)
        rw [Wkp.iteratedGradient_zero w]
        apply Lp.ext
        filter_upwards [Wkp.gradient_derivW1pL_ae u2,
          (stepIso 0 : IteratedGradient ℝ 1 →L[ℝ] IteratedGradient ℝ 0).coeFn_compLpL
            (Wkp.iteratedGradient 1 u2)] with x hx1 hx2
        exact hx1.trans (hx2.symm ▸ rfl)
      opNorm_le := fun u ↦ (ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg u)) }
  | k + 1 =>
    let prev := intervalDerivSuccPackageAux a b p k
    let isoL : Lp (IteratedGradient ℝ (k + 2)) p
          (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) →L[ℝ]
        Lp (IteratedGradient ℝ (k + 1)) p
          (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      (stepIso (k + 1) : IteratedGradient ℝ (k + 2) →L[ℝ] IteratedGradient ℝ (k + 1)).compLpL p
        (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
    let hweakFn (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 3)) :
        HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (Wkp.iteratedGradient k (prev.op (Wkp.lowerOrder (k + 2) u)))
          (isoL (Wkp.iteratedGradient (k + 2) u)) := by
      rw [prev.iteratedGrad]
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
        (stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k)).congr_ae
        ((stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).coeFn_compLpL
          _).symm).congr_ae_deriv ?_
      filter_upwards [(stepIso (k + 1) :
          IteratedGradient ℝ (k + 2) →L[ℝ] IteratedGradient ℝ (k + 1)).coeFn_compLpL
          (Wkp.iteratedGradient (k + 2) u)] with x hx
      exact (stepIso_succ k (Wkp.iteratedGradient (k + 2) u x)).symm.trans hx.symm
    let mkFun (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 3)) :
        Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2) :=
      Wkp.mk k (prev.op (Wkp.lowerOrder (k + 2) u)) (isoL (Wkp.iteratedGradient (k + 2) u))
        (hweakFn u)
    have hweakMk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 3)) :
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (Wkp.value (k + 3) u) (Wkp.value (k + 2) (mkFun u)) 1 := by
      rw [show mkFun u = Wkp.mk k (prev.op (Wkp.lowerOrder (k + 2) u))
        (isoL (Wkp.iteratedGradient (k + 2) u)) (hweakFn u) from rfl,
        Wkp.value_mk, Wkp.value_succ (k + 2) u]
      exact prev.hasWeak (Wkp.lowerOrder (k + 2) u)
    have hnormMk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 3)) : ‖mkFun u‖ ≤ 2 * ‖u‖ := by
      have hsq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k (mkFun u)
      rw [show Wkp.lowerOrder (k + 1) (mkFun u) = prev.op (Wkp.lowerOrder (k + 2) u) from
        Wkp.lowerOrder_mk _ _ _ _,
        show Wkp.iteratedGradient (k + 1) (mkFun u) = isoL (Wkp.iteratedGradient (k + 2) u) from
        Wkp.iteratedGradient_mk _ _ _ _] at hsq
      have hprev : ‖prev.op (Wkp.lowerOrder (k + 2) u)‖ ^ 2 ≤
          4 * ‖Wkp.lowerOrder (k + 2) u‖ ^ 2 := by
        have h1 := prev.opNorm_le (Wkp.lowerOrder (k + 2) u)
        nlinarith [norm_nonneg (prev.op (Wkp.lowerOrder (k + 2) u)),
          norm_nonneg (Wkp.lowerOrder (k + 2) u)]
      have hiso : ‖isoL (Wkp.iteratedGradient (k + 2) u)‖ ^ 2 ≤
          4 * ‖Wkp.iteratedGradient (k + 2) u‖ ^ 2 := by
        dsimp only [isoL]
        rw [norm_compLpL_of_linearIsometryEquiv (stepIso (k + 1))]
        nlinarith [norm_nonneg (Wkp.iteratedGradient (k + 2) u)]
      have husq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ (k + 1) u
      nlinarith [norm_nonneg (mkFun u), norm_nonneg u]
    { op := LinearMap.mkContinuous
        { toFun := mkFun
          map_add' := fun u v ↦ by
            apply Wkp.ext (k + 2); apply Lp.ext; refine (hweakMk (u + v)).ae_eq ?_
            rw [Wkp.value_add, Wkp.value_add]
            exact (((hweakMk u).add (hweakMk v)).congr_ae
              (Lp.coeFn_add _ _).symm).congr_ae_deriv (Lp.coeFn_add _ _).symm
          map_smul' := fun c u ↦ by
            apply Wkp.ext (k + 2); apply Lp.ext; refine (hweakMk (c • u)).ae_eq ?_
            rw [RingHom.id_apply, Wkp.value_smul, Wkp.value_smul]
            exact (((hweakMk u).const_smul c).congr_ae
              (Lp.coeFn_smul _ _).symm).congr_ae_deriv (Lp.coeFn_smul _ _).symm }
        2 hnormMk
      hasWeak := hweakMk
      iteratedGrad := fun u ↦ Wkp.iteratedGradient_mk k _ _ (hweakFn u)
      opNorm_le := hnormMk }

/-- The continuous weak derivative operator `W^{k+1,p}(a, b) →L[ℝ] W^{k,p}(a, b)` in direction
`1` on `(a, b)`. -/
def intervalDerivL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (k : ℕ) → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1) →L[ℝ]
      Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k
  | 0 => Wkp.iteratedGradientL 0
  | k + 1 => (intervalDerivSuccPackageAux a b p k).op

/-- At `k = 0`, the value of `Wkp.intervalDerivL a b p 0 u` is `W1p.gradient u`. -/
theorem value_intervalDerivL_zero {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1) :
    Wkp.value 0 (Wkp.intervalDerivL a b p 0 u) = W1p.gradient u := by
  change Wkp.value 0 (Wkp.iteratedGradientL 0 u) = W1p.gradient u
  rw [Wkp.value_zero, Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_zero]

/-- The weak derivative in `W^{k,p}(a, b)` returned by `Wkp.intervalDerivL` is a weak line
derivative of `Wkp.value (k + 1) u` in direction `1`. -/
theorem hasWeakLineDerivOn_value_intervalDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (k : ℕ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)),
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.value (k + 1) u)
        (Wkp.value k (Wkp.intervalDerivL a b p k u)) 1
  | 0, u => by
    change HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.value 1 u)
      (Wkp.value 0 (Wkp.iteratedGradientL 0 u)) 1
    rw [Wkp.value_zero, Wkp.iteratedGradientL_apply]
    exact hasWeakLineDerivOn_one_of_iteratedGradient_zero u
  | k + 1, u => (intervalDerivSuccPackageAux a b p k).hasWeak u

/-- Uniqueness characterization of `Wkp.intervalDerivL`. -/
theorem eq_intervalDerivL_iff {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)}
    {d : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k} :
    d = Wkp.intervalDerivL a b p k u ↔
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.value (k + 1) u) (Wkp.value k d) 1 :=
  ⟨fun h ↦ h ▸ Wkp.hasWeakLineDerivOn_value_intervalDerivL k u,
   fun h ↦ Wkp.ext k (Lp.ext (h.ae_eq (Wkp.hasWeakLineDerivOn_value_intervalDerivL k u)))⟩

/-- `Wkp.intervalDerivL` commutes with `Wkp.lowerOrder`. -/
theorem lowerOrder_intervalDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2)) :
    Wkp.lowerOrder k (Wkp.intervalDerivL a b p (k + 1) u) =
      Wkp.intervalDerivL a b p k (Wkp.lowerOrder (k + 1) u) := by
  refine Wkp.eq_intervalDerivL_iff.2 ?_
  rw [← Wkp.value_succ, ← Wkp.value_succ]
  exact Wkp.hasWeakLineDerivOn_value_intervalDerivL (k + 1) u

private lemma iteratedGradient_intervalDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2)) :
    Wkp.iteratedGradient k (Wkp.intervalDerivL a b p (k + 1) u) =
      (stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).compLpL p
        (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
        (Wkp.iteratedGradient (k + 1) u) :=
  (intervalDerivSuccPackageAux a b p k).iteratedGrad u

/-- On test functions, `Wkp.intervalDerivL` acts as `TestFunction.lineDerivCLM ℝ 1`. -/
theorem intervalDerivL_ofTestFunctionₗ {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    Wkp.intervalDerivL a b p k (Wkp.ofTestFunctionₗ (k + 1) φ) =
      Wkp.ofTestFunctionₗ k (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) := by
  symm; refine Wkp.eq_intervalDerivL_iff.2 ?_
  rw [Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
  have hdiff : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (φ : ℝ → ℝ)
      (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x (1 : ℝ)) 1 :=
    ((hasWeakFDerivOn_of_differentiableOn
      ((φ.contDiff.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ φ.contDiff.differentiable (by simp) x)).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun x ↦
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv.symm)
  refine (hdiff.congr_ae
    (EventuallyEq.symm (testFunctionLp_apply_ae (mu := volume) p φ))).congr_ae_deriv ?_
  filter_upwards [testFunctionLp_apply_ae (mu := volume) p (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ)]
    with x hx
  simpa only [TestFunction.coe_lineDerivCLM] using hx.symm

/-- `Wkp.intervalDerivL` preserves the zero-boundary Sobolev subspace `W^{k,p}_0(a, b)`. -/
theorem intervalDerivL_mem_wkp0Submodule {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)}
    (hu : u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    Wkp.intervalDerivL a b p k u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k := by
  refine wkp0Submodule_subset_of_isClosed (k + 1)
    ((wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k).isClosed.preimage
      (Wkp.intervalDerivL a b p k).continuous) (fun φ ↦ ?_) hu
  rw [Set.mem_preimage, Wkp.intervalDerivL_ofTestFunctionₗ]
  exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k _

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- The continuous weak derivative operator `W^{k+1,p}_0(a, b) →L[ℝ] W^{k,p}_0(a, b)` in
direction `1`. -/
def intervalDerivL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1) →L[ℝ]
      Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p k :=
  ((Wkp.intervalDerivL a b p k).comp
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)).toSubmodule.subtypeL).codRestrict
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k).toSubmodule
    (fun u ↦ Wkp.intervalDerivL_mem_wkp0Submodule k u.2)

/-- Coercion of `Wkp0.intervalDerivL` to the ambient `Wkp` space. -/
theorem coe_intervalDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    (Wkp0.intervalDerivL a b p k u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) =
      Wkp.intervalDerivL a b p k (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) := by rfl

/-- On test functions, `Wkp0.intervalDerivL` acts as `TestFunction.lineDerivCLM ℝ 1`. -/
theorem intervalDerivL_ofTestFunctionₗ {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    Wkp0.intervalDerivL a b p k (Wkp0.ofTestFunctionₗ (k + 1) φ) =
      Wkp0.ofTestFunctionₗ k (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) := by
  apply Subtype.ext
  rw [Wkp0.coe_intervalDerivL, Wkp0.coe_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ,
    Wkp.intervalDerivL_ofTestFunctionₗ]

end TauCeti.Wkp0

namespace TauCeti.Wkp

/-- Continuous lower-order forgetting map `W^{n,p}(a, b) →L[ℝ] W^{j,p}(a, b)` for `j ≤ n`. -/
def intervalLowerOrderL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∀ {j n : ℕ}, j ≤ n → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ]
      Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p j
  | 0, 0, _ => ContinuousLinearMap.id ℝ _
  | _ + 1, 0, hjn => absurd hjn (Nat.not_succ_le_zero _)
  | j, n + 1, hjn =>
      if hj : j = n + 1 then hj ▸ ContinuousLinearMap.id ℝ _
      else (Wkp.intervalLowerOrderL a b p (Nat.lt_succ_iff.mp (lt_of_le_of_ne hjn hj))).comp
        (Wkp.lowerOrderL n)

/-- `Wkp.intervalLowerOrderL` at `j = n` is the identity. -/
theorem intervalLowerOrderL_self {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (hnn : n ≤ n)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalLowerOrderL a b p hnn u = u := by
  cases n with | zero => rfl | succ n => simp [Wkp.intervalLowerOrderL]

/-- `Wkp.intervalLowerOrderL` at `j < n + 1` factors through `Wkp.lowerOrder n`. -/
theorem intervalLowerOrderL_succ {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j n : ℕ}
    (hjn : j ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n + 1)) :
    Wkp.intervalLowerOrderL a b p (hjn.trans (Nat.le_succ n)) u =
      Wkp.intervalLowerOrderL a b p hjn (Wkp.lowerOrder n u) := by
  simp only [Wkp.intervalLowerOrderL, Nat.ne_of_lt (Nat.lt_succ_of_le hjn), ↓reduceDIte,
    ContinuousLinearMap.comp_apply]
  rw [Wkp.lowerOrderL_apply]

/-- Forgetting higher derivatives preserves the `L^p` value. -/
@[simp]
theorem value_intervalLowerOrderL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j n : ℕ}
    (hjn : j ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.value j (Wkp.intervalLowerOrderL a b p hjn u) = Wkp.value n u := by
  induction n with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjn; rw [Wkp.intervalLowerOrderL_self]
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · rw [Wkp.intervalLowerOrderL_self]
    · have hjn' : j ≤ n := Nat.lt_succ_iff.mp hlt
      rw [Wkp.intervalLowerOrderL_succ hjn' u, ih hjn', ← Wkp.value_succ]

/-- `Wkp.intervalLowerOrderL` is non-expansive. -/
theorem norm_intervalLowerOrderL_le {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j n : ℕ}
    (hjn : j ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    ‖Wkp.intervalLowerOrderL a b p hjn u‖ ≤ ‖u‖ := by
  induction n with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjn; rw [Wkp.intervalLowerOrderL_self]
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · rw [Wkp.intervalLowerOrderL_self]
    · have hjn' : j ≤ n := Nat.lt_succ_iff.mp hlt
      rw [Wkp.intervalLowerOrderL_succ hjn' u]
      exact (ih hjn' _).trans (Wkp.norm_lowerOrder_le n u)

/-- `Wkp.intervalLowerOrderL` preserves the zero-boundary Sobolev subspace. -/
theorem intervalLowerOrderL_mem_wkp0Submodule {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j n : ℕ}
    (hjn : j ≤ n) {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n}
    (hu : u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalLowerOrderL a b p hjn u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjn
    rw [Wkp.intervalLowerOrderL_self]; exact hu
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · rw [Wkp.intervalLowerOrderL_self]; exact hu
    · rw [Wkp.intervalLowerOrderL_succ (Nat.lt_succ_iff.mp hlt) u]
      exact ih _ (Wkp.lowerOrder_mem_wkp0Submodule n hu)

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- Continuous lower-order forgetting map `W^{n,p}_0(a, b) →L[ℝ] W^{j,p}_0(a, b)` for `j ≤ n`. -/
def intervalLowerOrderL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {j n : ℕ} (hjn : j ≤ n) :
    Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p j :=
  ((Wkp.intervalLowerOrderL a b p hjn).comp
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n).toSubmodule.subtypeL).codRestrict
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p j).toSubmodule
    (fun u ↦ Wkp.intervalLowerOrderL_mem_wkp0Submodule hjn u.2)

/-- Coercion of `Wkp0.intervalLowerOrderL` to the ambient `Wkp` space. -/
theorem coe_intervalLowerOrderL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j n : ℕ} (hjn : j ≤ n)
    (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    (Wkp0.intervalLowerOrderL a b p hjn u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p j) =
      Wkp.intervalLowerOrderL a b p hjn (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) := by rfl

end TauCeti.Wkp0

namespace TauCeti.Wkp

private lemma intervalLowerOrderL_intervalDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {j n : ℕ} (hjn : j ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n + 1)),
      Wkp.intervalLowerOrderL a b p hjn (Wkp.intervalDerivL a b p n u) =
        Wkp.intervalDerivL a b p j (Wkp.intervalLowerOrderL a b p (Nat.succ_le_succ hjn) u)
  | j, n, hjn, u => by
    induction n with
    | zero =>
      obtain rfl : j = 0 := Nat.le_zero.mp hjn
      rw [Wkp.intervalLowerOrderL_self, Wkp.intervalLowerOrderL_self]
    | succ n ih =>
      rcases eq_or_lt_of_le hjn with rfl | hlt
      · rw [Wkp.intervalLowerOrderL_self, Wkp.intervalLowerOrderL_self]
      · have hjn' : j ≤ n := Nat.lt_succ_iff.mp hlt
        rw [Wkp.intervalLowerOrderL_succ hjn', Wkp.lowerOrder_intervalDerivL, ih hjn',
          ← Wkp.intervalLowerOrderL_succ (Nat.succ_le_succ hjn')]

private def wkpCastCLM (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {m n : ℕ} (h : m = n) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p m →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n := by
  subst h; exact ContinuousLinearMap.id ℝ _

private lemma value_wkpCastCLM {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m n : ℕ} (h : m = n)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p m) :
    Wkp.value n (wkpCastCLM a b p h u) = Wkp.value m u := by
  subst h; rfl

private lemma wkpCastCLM_mem_wkp0Submodule {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m n : ℕ}
    (h : m = n) {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p m}
    (hu : u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p m) :
    wkpCastCLM a b p h u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n := by
  subst h; exact hu

/-- Continuous iterated weak derivative operator `W^{n,p}(a, b) →L[ℝ] W^{n-j,p}(a, b)` for
`j ≤ n`. -/
def intervalIteratedDerivL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∀ {j n : ℕ}, j ≤ n → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ]
      Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n - j)
  | 0, _, _ => ContinuousLinearMap.id ℝ _
  | _ + 1, 0, hjn => absurd hjn (Nat.not_succ_le_zero _)
  | j + 1, n + 1, hjn =>
      (wkpCastCLM a b p (Nat.succ_sub_succ n j).symm).comp
        ((Wkp.intervalIteratedDerivL a b p (Nat.succ_le_succ_iff.mp hjn)).comp
          (Wkp.intervalDerivL a b p n))

/-- Zero-order iterated weak derivative is the identity. -/
theorem intervalIteratedDerivL_zero {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (h0 : 0 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalIteratedDerivL a b p h0 u = u := by rfl

/-- Iterated weak derivative of order `j + 1` factors through `Wkp.intervalDerivL` on the
right at the level of `L^p` values. -/
theorem value_intervalIteratedDerivL_succ_right {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j n : ℕ}
    (hjn : j ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n + 1)) :
    Wkp.value (n + 1 - (j + 1)) (Wkp.intervalIteratedDerivL a b p (Nat.succ_le_succ hjn) u) =
      Wkp.value (n - j) (Wkp.intervalIteratedDerivL a b p hjn (Wkp.intervalDerivL a b p n u)) :=
  value_wkpCastCLM _ _

/-- Continuous top-order weak derivative `W^{n,p}(a, b) →L[ℝ] L^p(a, b)`. At `n = 0` it is
`Wkp.valueL 0`; at `n = k + 1` it evaluates `Wkp.iteratedGradient k` under
`evalIteratedGradientOneₗᵢ k`. -/
def intervalTopDerivL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (n : ℕ) → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] Lp ℝ p (volume.restrict (Ioo a b))
  | 0 => Wkp.valueL 0
  | k + 1 =>
      ((evalIteratedGradientOneₗᵢ k : IteratedGradient ℝ k →L[ℝ] ℝ).compLpL p
        (volume.restrict (Ioo a b))).comp (Wkp.iteratedGradientL k)

/-- At `n = 0`, `Wkp.intervalTopDerivL` is `Wkp.value 0`. -/
theorem intervalTopDerivL_zero {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 0) :
    Wkp.intervalTopDerivL a b p 0 u = Wkp.value 0 u := by
  change Wkp.valueL 0 u = Wkp.value 0 u; exact Wkp.valueL_apply 0 u

/-- At `n = k + 1`, `Wkp.intervalTopDerivL` is `compLpL` of `evalIteratedGradientOneₗᵢ k` on
`Wkp.iteratedGradient k u`. -/
theorem intervalTopDerivL_succ_def {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    Wkp.intervalTopDerivL a b p (k + 1) u =
      (evalIteratedGradientOneₗᵢ k : IteratedGradient ℝ k →L[ℝ] ℝ).compLpL p
        (volume.restrict (Ioo a b)) (Wkp.iteratedGradient k u) := by
  change ((evalIteratedGradientOneₗᵢ k : IteratedGradient ℝ k →L[ℝ] ℝ).compLpL p
    (volume.restrict (Ioo a b))).comp (Wkp.iteratedGradientL k) u = _
  rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]

/-- `Wkp.intervalTopDerivL` factors through `Wkp.intervalDerivL`. -/
theorem intervalTopDerivL_succ {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    Wkp.intervalTopDerivL a b p (k + 1) u =
      Wkp.intervalTopDerivL a b p k (Wkp.intervalDerivL a b p k u) := by
  cases k with
  | zero =>
    rw [Wkp.intervalTopDerivL_zero, Wkp.value_intervalDerivL_zero, Wkp.intervalTopDerivL_succ_def]
    let u₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := u
    have hg0 : Wkp.iteratedGradient 0 u = W1p.gradient u₁ := Wkp.iteratedGradient_zero u₁
    rw [hg0]
    apply Lp.ext
    filter_upwards [(evalIteratedGradientOneₗᵢ 0 : IteratedGradient ℝ 0 →L[ℝ] ℝ).coeFn_compLpL
      (μ := volume.restrict (Ioo a b)) (W1p.gradient u₁)] with x hx
    exact hx.trans (evalIteratedGradientOneₗᵢ_zero (W1p.gradient u₁ x))
  | succ k =>
    rw [Wkp.intervalTopDerivL_succ_def, Wkp.intervalTopDerivL_succ_def,
      iteratedGradient_intervalDerivL]
    apply Lp.ext
    filter_upwards [(evalIteratedGradientOneₗᵢ (k + 1) :
        IteratedGradient ℝ (k + 1) →L[ℝ] ℝ).coeFn_compLpL
      (μ := volume.restrict (Ioo a b)) (Wkp.iteratedGradient (k + 1) u),
      (evalIteratedGradientOneₗᵢ k : IteratedGradient ℝ k →L[ℝ] ℝ).coeFn_compLpL
        (p := p) (μ := volume.restrict (Ioo a b))
        ((stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).compLpL p
          (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
          (Wkp.iteratedGradient (k + 1) u)),
      (stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).coeFn_compLpL
        (p := p) (Wkp.iteratedGradient (k + 1) u)] with x h1 h2 h3
    change ((evalIteratedGradientOneₗᵢ (k + 1) :
          IteratedGradient ℝ (k + 1) →L[ℝ] ℝ).compLpL p (volume.restrict (Ioo a b))
        (Wkp.iteratedGradient (k + 1) u)) x =
      ((evalIteratedGradientOneₗᵢ k : IteratedGradient ℝ k →L[ℝ] ℝ).compLpL p
        (volume.restrict (Ioo a b))
        ((stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).compLpL p
          (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
          (Wkp.iteratedGradient (k + 1) u))) x
    rw [h1, h2]
    change evalIteratedGradientOneₗᵢ (k + 1) (Wkp.iteratedGradient (k + 1) u x) =
      evalIteratedGradientOneₗᵢ k
        (((stepIso k : IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k).compLpL p
          (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))
          (Wkp.iteratedGradient (k + 1) u)) x)
    rw [h3]
    exact (eval_stepIso k (Wkp.iteratedGradient (k + 1) u x)).symm

/-- Relating `Wkp.value (n - j) (Wkp.intervalIteratedDerivL a b p hjn u)` to
`Wkp.intervalTopDerivL`. -/
theorem value_intervalIteratedDerivL_eq_intervalTopDerivL {a b : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] :
    ∀ {j n : ℕ} (hjn : j ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n),
      Wkp.value (n - j) (Wkp.intervalIteratedDerivL a b p hjn u) =
        Wkp.intervalTopDerivL a b p j (Wkp.intervalLowerOrderL a b p hjn u)
  | 0, _, _, u => by
    rw [Wkp.intervalIteratedDerivL_zero, Wkp.intervalTopDerivL_zero, Wkp.value_intervalLowerOrderL]
    rfl
  | j + 1, 0, hjn, _ => absurd hjn (Nat.not_succ_le_zero _)
  | j + 1, n + 1, hjn, u => by
    have hjn' : j ≤ n := Nat.succ_le_succ_iff.mp hjn
    rw [Wkp.value_intervalIteratedDerivL_succ_right hjn' u,
      Wkp.value_intervalIteratedDerivL_eq_intervalTopDerivL hjn',
      intervalLowerOrderL_intervalDerivL hjn' u, ← Wkp.intervalTopDerivL_succ]

/-- Consecutive iterated weak derivatives form a weak line-derivative pair in direction `1`. -/
theorem hasWeakLineDerivOn_intervalIteratedDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {j n : ℕ} (hjn : j + 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n),
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (Wkp.value (n - j) (Wkp.intervalIteratedDerivL a b p (Nat.le_of_succ_le hjn) u))
        (Wkp.value (n - (j + 1)) (Wkp.intervalIteratedDerivL a b p hjn u)) 1
  | 0, 0, hjn, _ => absurd hjn (Nat.not_succ_le_zero _)
  | 0, n + 1, hjn, u => by
    rw [Wkp.value_intervalIteratedDerivL_succ_right (Nat.zero_le n) u]
    have hL : Wkp.value (n + 1 - 0) (Wkp.intervalIteratedDerivL a b p (Nat.le_of_succ_le hjn) u) =
        Wkp.value (n + 1) u := rfl
    have hR : Wkp.value (n - 0) (Wkp.intervalIteratedDerivL a b p (Nat.zero_le n)
        (Wkp.intervalDerivL a b p n u)) = Wkp.value n (Wkp.intervalDerivL a b p n u) := rfl
    rw [hL, hR]
    exact Wkp.hasWeakLineDerivOn_value_intervalDerivL n u
  | j + 1, 0, hjn, _ => absurd hjn (Nat.not_succ_le_zero _)
  | j + 1, n + 1, hjn, u => by
    have hjn' : j + 1 ≤ n := Nat.succ_le_succ_iff.mp hjn
    rw [Wkp.value_intervalIteratedDerivL_succ_right hjn' u,
      Wkp.value_intervalIteratedDerivL_succ_right (Nat.le_of_succ_le hjn') u]
    exact Wkp.hasWeakLineDerivOn_intervalIteratedDerivL hjn' (Wkp.intervalDerivL a b p n u)

/-- Weak derivative relation between consecutive `intervalTopDerivL` projections. -/
theorem hasWeakLineDerivOn_intervalTopDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k n : ℕ}
    (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Wkp.intervalTopDerivL a b p k (Wkp.intervalLowerOrderL a b p hk.le u))
      (Wkp.intervalTopDerivL a b p (k + 1) (Wkp.intervalLowerOrderL a b p hk u)) 1 := by
  have h := Wkp.hasWeakLineDerivOn_intervalIteratedDerivL (Nat.succ_le_of_lt hk) u
  rwa [Wkp.value_intervalIteratedDerivL_eq_intervalTopDerivL hk.le u,
    Wkp.value_intervalIteratedDerivL_eq_intervalTopDerivL hk u] at h

/-- `Wkp.intervalIteratedDerivL` preserves the zero-boundary Sobolev subspace. -/
theorem intervalIteratedDerivL_mem_wkp0Submodule {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {j n : ℕ} (hjn : j ≤ n) {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n},
      u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n →
        Wkp.intervalIteratedDerivL a b p hjn u ∈
          wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p (n - j)
  | 0, _, _, _, hu => hu
  | _ + 1, 0, hjn, _, _ => absurd hjn (Nat.not_succ_le_zero _)
  | _ + 1, n + 1, hjn, _, hu =>
    wkpCastCLM_mem_wkp0Submodule _
      (Wkp.intervalIteratedDerivL_mem_wkp0Submodule (Nat.succ_le_succ_iff.mp hjn)
        (Wkp.intervalDerivL_mem_wkp0Submodule n hu))

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- Continuous iterated weak derivative operator `W^{n,p}_0(a, b) →L[ℝ] W^{n-j,p}_0(a, b)` for
`j ≤ n`. -/
def intervalIteratedDerivL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {j n : ℕ} (hjn : j ≤ n) :
    Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ]
      Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p (n - j) :=
  ((Wkp.intervalIteratedDerivL a b p hjn).comp
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n).toSubmodule.subtypeL).codRestrict
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p (n - j)).toSubmodule
    (fun u ↦ Wkp.intervalIteratedDerivL_mem_wkp0Submodule hjn u.2)

/-- Coercion of `Wkp0.intervalIteratedDerivL` to the ambient `Wkp` space. -/
theorem coe_intervalIteratedDerivL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j n : ℕ}
    (hjn : j ≤ n) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    (Wkp0.intervalIteratedDerivL a b p hjn u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n - j)) =
      Wkp.intervalIteratedDerivL a b p hjn (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) := by rfl

end TauCeti.Wkp0

namespace TauCeti.Wkp

/-- Exact norm identity for the top derivative at successor order `k + 1`. -/
theorem norm_intervalTopDerivL_succ {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    ‖Wkp.intervalTopDerivL a b p (k + 1) u‖ = ‖Wkp.iteratedGradient k u‖ := by
  rw [Wkp.intervalTopDerivL_succ_def]
  exact norm_compLpL_of_linearIsometryEquiv (evalIteratedGradientOneₗᵢ k) _

/-- Exact norm identity for the top derivative for `1 ≤ n`. -/
theorem norm_intervalTopDerivL_eq {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (hn : 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    ‖Wkp.intervalTopDerivL a b p n u‖ =
      ‖Wkp.iteratedGradient (n - 1) ((Nat.sub_add_cancel hn).symm ▸ u)‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact Wkp.norm_intervalTopDerivL_succ k u

/-- The `L^p` norm of `Wkp.intervalTopDerivL a b p n u` is bounded by `‖u‖`. -/
theorem norm_intervalTopDerivL_le {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    ‖Wkp.intervalTopDerivL a b p n u‖ ≤ ‖u‖ := by
  cases n with
  | zero => rw [Wkp.intervalTopDerivL_zero]; exact Wkp.norm_value_le 0 u
  | succ k => rw [Wkp.norm_intervalTopDerivL_succ]; exact Wkp.norm_iteratedGradient_le k u

/-- For a `C^n` representative `f` on `(a, b)`, `Wkp.intervalTopDerivL a b p n u` equals
`iteratedDeriv n f` almost everywhere on `(a, b)`. -/
theorem intervalTopDerivL_ae_eq_of_contDiffOn {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f (Ioo a b))
    (hu : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f) :
    (Wkp.intervalTopDerivL a b p n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      iteratedDeriv n f := by
  cases n with
  | zero => rw [Wkp.intervalTopDerivL_zero]; simpa only [iteratedDeriv_zero] using hu
  | succ k =>
    rw [Wkp.intervalTopDerivL_succ_def]
    filter_upwards [(evalIteratedGradientOneₗᵢ k : IteratedGradient ℝ k →L[ℝ] ℝ).coeFn_compLpL
        (μ := volume.restrict (Ioo a b)) (Wkp.iteratedGradient k u),
      Wkp.iteratedGradient_ae_eq_of_contDiffOn k u hf hu] with x h1 h2
    refine (h1.trans ?_).trans (evalIteratedGradientOneₗᵢ_iteratedGradientChain k f x)
    exact congrArg (evalIteratedGradientOneₗᵢ k) h2

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- Continuous top-order weak derivative `W^{n,p}_0(a, b) →L[ℝ] L^p(a, b)`. -/
def intervalTopDerivL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] Lp ℝ p (volume.restrict (Ioo a b)) :=
  (Wkp.intervalTopDerivL a b p n).comp
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n).toSubmodule.subtypeL

/-- Evaluation of `Wkp0.intervalTopDerivL` agrees with `Wkp.intervalTopDerivL`. -/
@[simp]
theorem intervalTopDerivL_apply {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp0.intervalTopDerivL a b p n u =
      Wkp.intervalTopDerivL a b p n (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) := by rfl

end TauCeti.Wkp0

end DerivativeLadder

/-! ### Section 3: `C^{n-1}([a, b])` derivative representatives and boundary vanishing -/

section DerivativeRepresentatives

namespace TauCeti.Wkp

/-- Continuous linear reduction taking the `k`-th weak derivative of `u ∈ W^{n,p}(a, b)`
(`k < n`) into `W^{1,p}(a, b)`. -/
def intervalDerivOneL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (k : ℕ) (hk : k < n) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  (Wkp.intervalLowerOrderL a b p (by omega : 1 ≤ n - k)).comp
    (Wkp.intervalIteratedDerivL a b p hk.le)

/-- The `L^p` value of `Wkp.intervalDerivOneL a b p k hk u` is `Wkp.intervalTopDerivL` at
order `k`. -/
theorem value_intervalDerivOneL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (k : ℕ)
    (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    W1p.value (Wkp.intervalDerivOneL a b p k hk u) =
      Wkp.intervalTopDerivL a b p k (Wkp.intervalLowerOrderL a b p hk.le u) := by
  let v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1 := Wkp.intervalDerivOneL a b p k hk u
  rw [(Wkp.value_one v).symm]
  change Wkp.value 1 (Wkp.intervalLowerOrderL a b p (by omega : 1 ≤ n - k)
    (Wkp.intervalIteratedDerivL a b p hk.le u)) = _
  rw [Wkp.value_intervalLowerOrderL, Wkp.value_intervalIteratedDerivL_eq_intervalTopDerivL]

/-- The weak gradient of `Wkp.intervalDerivOneL a b p k hk u` is `Wkp.intervalTopDerivL` at
order `k + 1`. -/
theorem gradient_intervalDerivOneL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (k : ℕ)
    (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    W1p.gradient (Wkp.intervalDerivOneL a b p k hk u) =
      Wkp.intervalTopDerivL a b p (k + 1) (Wkp.intervalLowerOrderL a b p hk u) := by
  have hw := (W1p.hasWeakFDerivOn (Wkp.intervalDerivOneL a b p k hk u)).hasWeakLineDerivOn (1 : ℝ)
  have hw1 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Wkp.intervalTopDerivL a b p k (Wkp.intervalLowerOrderL a b p hk.le u))
      (W1p.gradient (Wkp.intervalDerivOneL a b p k hk u)) 1 := by
    rw [← Wkp.value_intervalDerivOneL k hk u]
    exact hw.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
  exact Lp.ext (hw1.ae_eq (Wkp.hasWeakLineDerivOn_intervalTopDerivL hk u))

/-- `Wkp.intervalDerivOneL` sends `W^{n,p}_0(a, b)` into `W^{1,p}_0(a, b)`. -/
theorem intervalDerivOneL_mem_w1p0Submodule {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (k : ℕ) (hk : k < n) {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n}
    (hu : u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivOneL a b p k hk u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p := by
  rw [← wkp0Submodule_one]
  exact Wkp.intervalLowerOrderL_mem_wkp0Submodule _
    (Wkp.intervalIteratedDerivL_mem_wkp0Submodule _ hu)

/-- Continuous representative in `C([a, b], ℝ)` of the `k`-th weak derivative (`k < n`) of
`u ∈ W^{n,p}(a, b)`. -/
def intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (k : ℕ)
    (hk : k < n) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL hab).comp (Wkp.intervalDerivOneL a b p k hk)

/-- Definitional expansion of `Wkp.intervalDerivRepL`. -/
theorem intervalDerivRepL_def {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivRepL hab k hk u =
      W1p.intervalRepresentativeL hab (Wkp.intervalDerivOneL a b p k hk u) := by rfl

/-- Almost everywhere on `(a, b)`, the `k`-th weak derivative (`k < n`) equals
`Wkp.intervalDerivRepL hab k hk u`. -/
theorem value_ae_eq_intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    (Wkp.intervalTopDerivL a b p k (Wkp.intervalLowerOrderL a b p hk.le u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ Wkp.intervalDerivRepL hab k hk u (projIcc a b hab.le t) := by
  rw [Wkp.intervalDerivRepL_def, ← Wkp.value_intervalDerivOneL k hk u]
  exact W1p.value_ae_eq_intervalRepresentativeL hab _

/-- At order `k = 0`, `Wkp.value n u` equals `Wkp.intervalDerivRepL hab 0 hn u` a.e. on
`(a, b)`. -/
theorem value_ae_eq_intervalDerivRepL_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 0 < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le t) := by
  have h := Wkp.value_ae_eq_intervalDerivRepL hab 0 hn u
  rwa [Wkp.intervalTopDerivL_zero, Wkp.value_intervalLowerOrderL] at h

/-- Uniqueness characterization of `Wkp.intervalDerivRepL` via almost-everywhere equality on
`(a, b)`. -/
theorem intervalDerivRepL_eq_iff {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) (w : C(Icc a b, ℝ)) :
    Wkp.intervalDerivRepL hab k hk u = w ↔
      (Wkp.intervalTopDerivL a b p k (Wkp.intervalLowerOrderL a b p hk.le u) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t) := by
  rw [Wkp.intervalDerivRepL_def, W1p.intervalRepresentativeL_eq_iff hab,
    Wkp.value_intervalDerivOneL]

/-- Fundamental theorem of calculus on `[a, b]` for `Wkp.intervalDerivRepL hab k hk u` (`k < n`).
-/
theorem integral_intervalDerivRepL_eq_sub {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) (s t : Icc a b) :
    ∫ r in s.val..t.val,
        (Wkp.intervalTopDerivL a b p (k + 1) (Wkp.intervalLowerOrderL a b p hk u) : ℝ → ℝ) r =
      Wkp.intervalDerivRepL hab k hk u t - Wkp.intervalDerivRepL hab k hk u s := by
  rw [Wkp.intervalDerivRepL_def, ← Wkp.gradient_intervalDerivOneL k hk u]
  exact W1p.integral_gradient_eq_intervalRepresentativeL_sub hab _ s t

/-- Top-order fundamental theorem of calculus on `[a, b]` (`k = n - 1`, `1 ≤ n`) against
`Wkp.intervalTopDerivL`. -/
theorem integral_intervalTopDerivL_eq_sub {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) (s t : Icc a b) :
    ∫ r in s.val..t.val, (Wkp.intervalTopDerivL a b p n u : ℝ → ℝ) r =
      Wkp.intervalDerivRepL hab (n - 1) (Nat.sub_lt hn zero_lt_one) u t -
        Wkp.intervalDerivRepL hab (n - 1) (Nat.sub_lt hn zero_lt_one) u s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have h := Wkp.integral_intervalDerivRepL_eq_sub hab m (Nat.lt_succ_self m) u s t
  rwa [Wkp.intervalLowerOrderL_self] at h

/-- Classical differentiability on `(a, b)` of `Wkp.intervalDerivRepL hab k _ u` for `k + 1 < n`. -/
theorem hasDerivAt_intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n k : ℕ} (hk' : k + 1 < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    HasDerivAt
      (fun t ↦ Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u (projIcc a b hab.le t))
      (Wkp.intervalDerivRepL hab (k + 1) hk' u ⟨x, Ioo_subset_Icc_self hx⟩) x := by
  set F : ℝ → ℝ :=
    fun t ↦ Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u (projIcc a b hab.le t)
  set G : ℝ → ℝ := fun t ↦ Wkp.intervalDerivRepL hab (k + 1) hk' u (projIcc a b hab.le t)
  have hGcont : Continuous G :=
    (Wkp.intervalDerivRepL hab (k + 1) hk' u).continuous.comp continuous_projIcc
  have hprim : HasDerivAt (fun t ↦ F a + ∫ s in a..t, G s) (G x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable a x)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 x)) hGcont.continuousAt).const_add (F a)
  have hEq : F =ᶠ[𝓝 x] fun t ↦ F a + ∫ s in a..t, G s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have hftc := Wkp.integral_intervalDerivRepL_eq_sub hab k (Nat.lt_of_succ_lt hk') u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self ht⟩
    have hint : ∫ s in a..t, (Wkp.intervalTopDerivL a b p (k + 1)
          (Wkp.intervalLowerOrderL a b p (Nat.lt_of_succ_lt hk') u) : ℝ → ℝ) s =
        ∫ s in a..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
        (Wkp.value_ae_eq_intervalDerivRepL hab (k + 1) hk' u)] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI
      exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    have hFa : F a = Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u
        ⟨a, left_mem_Icc.2 hab.le⟩ := by simp [F]
    have hFt : F t = Wkp.intervalDerivRepL hab k (Nat.lt_of_succ_lt hk') u
        ⟨t, Ioo_subset_Icc_self ht⟩ := by simp [F, projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
    linarith [hftc, hint, hFa, hFt]
  have hGx : G x = Wkp.intervalDerivRepL hab (k + 1) hk' u ⟨x, Ioo_subset_Icc_self hx⟩ := by
    simp [G, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]
  rw [← hGx]
  exact hprim.congr_of_eventuallyEq hEq

/-- The order-`k` representative of `u ∈ W^{n,p}(a, b)` is `C^m(a, b)` whenever `k + m < n`. -/
theorem contDiffOn_intervalDerivRepL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} :
    ∀ (m k : ℕ) (hkm : k + m < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n),
      ContDiffOn ℝ m
        (fun t ↦ Wkp.intervalDerivRepL (n := n) hab k (by omega) u (projIcc a b hab.le t))
        (Ioo a b)
  | 0, k, hkm, u => by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact ((Wkp.intervalDerivRepL (n := n) hab k (by omega) u).continuous.comp
      continuous_projIcc).continuousOn
  | m + 1, k, hkm, u => by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦
      (Wkp.hasDerivAt_intervalDerivRepL hab (by omega : k + 1 < n) u hx).differentiableAt
        |>.differentiableWithinAt, by simp, ?_⟩
    exact (Wkp.contDiffOn_intervalDerivRepL hab m (k + 1) (by omega) u).congr fun x hx ↦ by
      have hd := (Wkp.hasDerivAt_intervalDerivRepL hab (by omega : k + 1 < n) u hx).deriv
      simpa only [projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)] using hd

/-- The canonical continuous representative of `u ∈ W^{n,p}(a, b)` (`1 ≤ n`) is `C^{n-1}` on
`(a, b)`. -/
theorem contDiffOn_intervalDerivRepL_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    ContDiffOn ℝ (n - 1 : ℕ)
      (fun t ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le t)) (Ioo a b) :=
  Wkp.contDiffOn_intervalDerivRepL hab (n - 1) 0 (by omega) u

/-- On `(a, b)`, the `j`-th classical derivative (`j < n`) of the canonical representative equals
`Wkp.intervalDerivRepL hab j hj u`. -/
theorem iteratedDeriv_intervalDerivRepL_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (hn : 0 < n) :
    ∀ (j : ℕ) (hj : j < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) {x : ℝ}
      (hx : x ∈ Ioo a b),
      iteratedDeriv j (fun t ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le t)) x =
        Wkp.intervalDerivRepL hab j hj u ⟨x, Ioo_subset_Icc_self hx⟩
  | 0, _, _, _, hx => by
    simp only [iteratedDeriv_zero, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]
  | j + 1, hj, u, x, hx => by
    have hnhds : (fun t ↦ iteratedDeriv j
        (fun s ↦ Wkp.intervalDerivRepL hab 0 hn u (projIcc a b hab.le s)) t) =ᶠ[𝓝 x]
        fun t ↦ Wkp.intervalDerivRepL hab j (Nat.lt_of_succ_lt hj) u (projIcc a b hab.le t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [Wkp.iteratedDeriv_intervalDerivRepL_zero hab hn j (Nat.lt_of_succ_lt hj) u ht,
        projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
    rw [iteratedDeriv_succ, hnhds.deriv_eq]
    exact (Wkp.hasDerivAt_intervalDerivRepL hab hj u hx).deriv

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- Every derivative representative of order `k < n` of `u ∈ W^{n,p}_0(a, b)` vanishes at `a`. -/
theorem intervalDerivRepL_left_eq_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivRepL hab k hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
        ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
    (Wkp.intervalDerivOneL_mem_w1p0Submodule k hk u.2)
  rw [W1p.intervalTraceL_apply] at htr
  rw [Wkp.intervalDerivRepL_def]
  exact congrArg Prod.fst htr

/-- Every derivative representative of order `k < n` of `u ∈ W^{n,p}_0(a, b)` vanishes at `b`. -/
theorem intervalDerivRepL_right_eq_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (k : ℕ) (hk : k < n) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp.intervalDerivRepL hab k hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
        ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
    (Wkp.intervalDerivOneL_mem_w1p0Submodule k hk u.2)
  rw [W1p.intervalTraceL_apply] at htr
  rw [Wkp.intervalDerivRepL_def]
  exact congrArg Prod.snd htr

end TauCeti.Wkp0

end DerivativeRepresentatives

end
