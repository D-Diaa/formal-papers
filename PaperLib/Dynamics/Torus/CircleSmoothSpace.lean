module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smooth Calculus and $C^k$ Normed Spaces on the Unit Circle and Unit Torus

This module develops reusable smooth calculus on the unit circle `UnitAddCircle = ℝ / ℤ`
and the `N`-dimensional unit torus `UnitAddTorus (Fin N) = (ℝ / ℤ)^N`, extending the
canonical manifold structures in `TauCeti.Geometry.Manifold.Instances.AddCircle` and
`TauCeti.Geometry.Manifold.Instances.AddCircle.Torus`.

## Main definitions and results

* `UnitAddCircle.circleDeriv`, `UnitAddCircle.circleMapDeriv`,
  `UnitAddCircle.iteratedCircleDeriv`: first and iterated manifold derivatives on
  `UnitAddCircle`, together with periodic-lift bridge lemmas (`circleDeriv_coe`,
  `iteratedCircleDeriv_coe`, `circleMapDeriv_of_lift`), regularity preservation
  (`contMDiff_circleDeriv`, `contMDiff_iteratedCircleDeriv`), linearity, and the measure
  identification `UnitAddCircle.volume_eq_haarAddCircle`.
* `UnitAddCircle.prodPartial₁`, `UnitAddCircle.prodPartial₂`,
  `UnitAddCircle.prodMixedPartial`, `UnitAddCircle.prodCkNorm`: partial and mixed
  derivatives (`prodPartial₁_def`, `prodPartial₁_apply`, `prodPartial₁_coe`,
  `prodPartial₂_def`, `prodPartial₂_apply`, `prodPartial₂_coe`) and $C^k$ seminorms on
  the two-torus `UnitAddCircle × UnitAddCircle`.
* `UnitAddCircle.CircleCk`: the real normed space $C^k(\mathbb{T}, \mathbb{R})$ equipped
  with `UnitAddCircle.ckNorm`, continuous forgetful embeddings `CircleCk.embed`, the
  convex set of smooth probability densities `CircleCk.probDensities`, the zero-mean
  submodule `CircleCk.zeroMeanSubmodule`, associated probability measures
  `CircleCk.toMeasure`, weak convergence under norm convergence
  (`CircleCk.tendsto_integral_mul_of_tendsto_norm`), and non-degenerate witnesses
  (`CircleCk.one`, `CircleCk.cosTwoPi`).
* `UnitAddTorus.torusModel`, `UnitAddTorus.torusCoordDeriv`, `UnitAddTorus.jacobianEntry`,
  `UnitAddTorus.IsDiagonalJacobian`: coordinate partial derivatives and Jacobian entries
  on `UnitAddTorus (Fin N)`, preservation of diagonal Jacobians under composition and
  iteration (`IsDiagonalJacobian.iterate`), and lifting to Euclidean Fréchet derivatives
  (`torusCoordDeriv_comp_coe`, `continuous_torusCoordDeriv`).

All results are proved under standard Lean axioms.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter

public section

noncomputable section

namespace UnitAddCircle

/-! ### First and iterated derivatives on `UnitAddCircle` -/

/-- The manifold derivative of a real-valued function on `UnitAddCircle`, evaluated on the
canonical unit tangent vector `(1 : ℝ)`. -/
def circleDeriv (g : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  mfderiv 𝓘(ℝ) 𝓘(ℝ) g x (1 : ℝ)

/-- Definitional unfolding lemma for `UnitAddCircle.circleDeriv`. -/
theorem circleDeriv_def :
    circleDeriv = fun g x ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) g x (1 : ℝ) := by rfl

/-- Pointwise formula for `UnitAddCircle.circleDeriv`. -/
theorem circleDeriv_apply (g : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    circleDeriv g x = mfderiv 𝓘(ℝ) 𝓘(ℝ) g x (1 : ℝ) := by rfl

/-- The manifold derivative of a circle self-map `f : UnitAddCircle → UnitAddCircle`,
evaluated on the canonical unit tangent vector `(1 : ℝ)`. -/
def circleMapDeriv (f : UnitAddCircle → UnitAddCircle) (x : UnitAddCircle) : ℝ :=
  mfderiv 𝓘(ℝ) 𝓘(ℝ) f x (1 : ℝ)

/-- Definitional unfolding lemma for `UnitAddCircle.circleMapDeriv`. -/
theorem circleMapDeriv_def :
    circleMapDeriv = fun f x ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) f x (1 : ℝ) := by rfl

/-- Pointwise formula for `UnitAddCircle.circleMapDeriv`. -/
theorem circleMapDeriv_apply (f : UnitAddCircle → UnitAddCircle) (x : UnitAddCircle) :
    circleMapDeriv f x = mfderiv 𝓘(ℝ) 𝓘(ℝ) f x (1 : ℝ) := by rfl

/-- The `k`-th iterated derivative of a real-valued function on `UnitAddCircle`. -/
def iteratedCircleDeriv (k : ℕ) (g : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  circleDeriv^[k] g

/-- Definitional unfolding lemma for `UnitAddCircle.iteratedCircleDeriv`. -/
theorem iteratedCircleDeriv_def (k : ℕ) (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv k g = circleDeriv^[k] g := by rfl

/-- The `0`-th iterated circle derivative is the function itself. -/
@[simp]
theorem iteratedCircleDeriv_zero (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv 0 g = g := by rfl

/-- The `(k + 1)`-th iterated circle derivative is `circleDeriv` applied to the `k`-th. -/
theorem iteratedCircleDeriv_succ (k : ℕ) (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv (k + 1) g = circleDeriv (iteratedCircleDeriv k g) := by
  exact Function.iterate_succ_apply' circleDeriv k g

/-- The `(k + 1)`-th iterated circle derivative is the `k`-th derivative of `circleDeriv g`. -/
theorem iteratedCircleDeriv_succ' (k : ℕ) (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv (k + 1) g = iteratedCircleDeriv k (circleDeriv g) := by
  exact Function.iterate_succ_apply circleDeriv k g

/-- The first iterated circle derivative coincides with `circleDeriv`. -/
@[simp]
theorem iteratedCircleDeriv_one (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv 1 g = circleDeriv g := by rfl

/-- A function on `UnitAddCircle` is `C^n` as a manifold map if and only if its periodic
lift to `ℝ` is `C^n`. -/
theorem contMDiff_iff_contDiff_comp_coe {n : ℕ∞ω} {g : UnitAddCircle → ℝ} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) n g ↔ ContDiff ℝ n (fun s : ℝ ↦ g (s : UnitAddCircle)) := by
  have hiff := (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) n).contMDiff_comp_iff
    (g := g) (I' := 𝓘(ℝ)) QuotientAddGroup.mk_surjective le_rfl
  rw [← hiff, contMDiff_iff_contDiff]
  rfl

private theorem mfderiv_apply_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x v = fderiv ℝ f x v :=
  DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x))
    ((NormedSpace.fromTangentSpace x).symm v)

/-- At the quotient image `(t : UnitAddCircle)`, `circleDeriv g` agrees with the ordinary
real derivative of the periodic lift `s ↦ g (s : UnitAddCircle)`. -/
theorem circleDeriv_coe (g : UnitAddCircle → ℝ) (t : ℝ) :
    circleDeriv g (t : UnitAddCircle) = deriv (fun s : ℝ ↦ g (s : UnitAddCircle)) t := by
  have h := DFunLike.congr_fun
    (AddCircle.mfderiv_comp_coe (p := (1 : ℝ)) (I' := 𝓘(ℝ)) (g := g) (t := t)) (1 : ℝ)
  have h1 : circleDeriv g (t : UnitAddCircle) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ g (s : UnitAddCircle)) t (1 : ℝ) := h.symm
  rw [h1, mfderiv_apply_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- At `(t : UnitAddCircle)`, the `k`-th iterated circle derivative agrees with the `k`-th
iterated real derivative of the periodic lift `s ↦ g (s : UnitAddCircle)`. -/
theorem iteratedCircleDeriv_coe (k : ℕ) (g : UnitAddCircle → ℝ) (t : ℝ) :
    iteratedCircleDeriv k g (t : UnitAddCircle) =
      iteratedDeriv k (fun s : ℝ ↦ g (s : UnitAddCircle)) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedCircleDeriv_succ, circleDeriv_coe, iteratedDeriv_succ]
    have hfun : (fun s : ℝ ↦ iteratedCircleDeriv k g (s : UnitAddCircle)) =
        iteratedDeriv k (fun s : ℝ ↦ g (s : UnitAddCircle)) := by
      ext s
      exact ih s
    rw [hfun]

/-- If `f : UnitAddCircle → UnitAddCircle` lifts to `fLift : ℝ → ℝ` with derivative `d` at `t`,
then `circleMapDeriv f (t : UnitAddCircle) = d`. -/
theorem circleMapDeriv_of_lift {f : UnitAddCircle → UnitAddCircle} {fLift : ℝ → ℝ}
    {d t : ℝ} (hlift : f ∘ ((↑) : ℝ → UnitAddCircle) = ((↑) : ℝ → UnitAddCircle) ∘ fLift)
    (hd : HasDerivAt fLift d t) :
    circleMapDeriv f (t : UnitAddCircle) = d := by
  have hmf := AddCircle.hasMFDerivAt_of_comp_coe_eq (p := (1 : ℝ)) (q := (1 : ℝ))
    hlift hd.hasFDerivAt
  have h : circleMapDeriv f (t : UnitAddCircle) =
      (ContinuousLinearMap.toSpanSingleton ℝ d) (1 : ℝ) :=
    DFunLike.congr_fun hmf.mfderiv (1 : ℝ)
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using h

/-- Taking `circleDeriv` lowers manifold smoothness by one order. -/
theorem contMDiff_circleDeriv {k : ℕ} {g : UnitAddCircle → ℝ}
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ((k + 1 : ℕ) : ℕ∞ω) g) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) (circleDeriv g) := by
  rw [contMDiff_iff_contDiff_comp_coe] at hg ⊢
  have hfun : (fun s : ℝ ↦ circleDeriv g (s : UnitAddCircle)) =
      deriv (fun s : ℝ ↦ g (s : UnitAddCircle)) := by
    ext s
    exact circleDeriv_coe g s
  rw [hfun]
  have hg' : ContDiff ℝ ((k : ℕ∞ω) + 1) (fun s : ℝ ↦ g (s : UnitAddCircle)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hg
  exact hg'.deriv'

/-- The `j`-th iterated circle derivative of a `C^k` function is `C^{k - j}` whenever
`j ≤ k`. -/
theorem contMDiff_iteratedCircleDeriv {k j : ℕ} {g : UnitAddCircle → ℝ}
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g) (hj : j ≤ k) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ((k - j : ℕ) : ℕ∞ω) (iteratedCircleDeriv j g) := by
  induction j with
  | zero =>
    simpa using hg
  | succ j ih =>
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    have hprev := ih hjk
    rw [hsub] at hprev
    rw [iteratedCircleDeriv_succ]
    exact contMDiff_circleDeriv hprev

/-- For `j ≤ k`, the `j`-th iterated circle derivative of a `C^k` function is continuous. -/
theorem continuous_iteratedCircleDeriv {k j : ℕ} {g : UnitAddCircle → ℝ}
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g) (hj : j ≤ k) :
    Continuous (iteratedCircleDeriv j g) :=
  (contMDiff_iteratedCircleDeriv hg hj).continuous

/-- For `j ≤ k`, the absolute value of `iteratedCircleDeriv j g` is bounded above on the
compact circle `UnitAddCircle`. -/
theorem bddAbove_range_abs_iteratedCircleDeriv {k j : ℕ} {g : UnitAddCircle → ℝ}
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g) (hj : j ≤ k) :
    BddAbove (Set.range fun x : UnitAddCircle ↦ |iteratedCircleDeriv j g x|) :=
  (isCompact_range (continuous_iteratedCircleDeriv hg hj).abs).bddAbove

/-! ### Linearity of `circleDeriv` and `iteratedCircleDeriv` -/

/-- The circle derivative of a constant function vanishes. -/
@[simp]
theorem circleDeriv_const (c : ℝ) (x : UnitAddCircle) :
    circleDeriv (fun _ ↦ c) x = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleDeriv_coe, deriv_const]

/-- The circle derivative of the zero function vanishes. -/
@[simp]
theorem circleDeriv_zero (x : UnitAddCircle) :
    circleDeriv 0 x = 0 :=
  circleDeriv_const 0 x

/-- `circleDeriv` commutes with negation pointwise. -/
@[simp]
theorem circleDeriv_neg (g : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    circleDeriv (-g) x = -circleDeriv g x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleDeriv_coe, circleDeriv_coe]
  exact deriv.neg

/-- `circleDeriv` is additive at points where both summands are differentiable. -/
theorem circleDeriv_add {g₁ g₂ : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hg₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g₁ x) (hg₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g₂ x) :
    circleDeriv (g₁ + g₂) x = circleDeriv g₁ x + circleDeriv g₂ x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd₁ : DifferentiableAt ℝ (fun s : ℝ ↦ g₁ (s : UnitAddCircle)) t := by
    have h := hg₁.comp t (AddCircle.hasMFDerivAt_coe (1 : ℝ) t).mdifferentiableAt
    exact mdifferentiableAt_iff_differentiableAt.mp h
  have hd₂ : DifferentiableAt ℝ (fun s : ℝ ↦ g₂ (s : UnitAddCircle)) t := by
    have h := hg₂.comp t (AddCircle.hasMFDerivAt_coe (1 : ℝ) t).mdifferentiableAt
    exact mdifferentiableAt_iff_differentiableAt.mp h
  rw [circleDeriv_coe, circleDeriv_coe, circleDeriv_coe]
  exact deriv_add hd₁ hd₂

/-- `circleDeriv` is homogeneous under real scalar multiplication at differentiable points. -/
theorem circleDeriv_smul (c : ℝ) {g : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hg : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g x) :
    circleDeriv (c • g) x = c * circleDeriv g x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : DifferentiableAt ℝ (fun s : ℝ ↦ g (s : UnitAddCircle)) t := by
    have h := hg.comp t (AddCircle.hasMFDerivAt_coe (1 : ℝ) t).mdifferentiableAt
    exact mdifferentiableAt_iff_differentiableAt.mp h
  rw [circleDeriv_coe, circleDeriv_coe]
  exact deriv_const_mul c hd

/-- `circleDeriv` commutes with subtraction at differentiable points. -/
theorem circleDeriv_sub {g₁ g₂ : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hg₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g₁ x) (hg₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g₂ x) :
    circleDeriv (g₁ - g₂) x = circleDeriv g₁ x - circleDeriv g₂ x := by
  rw [sub_eq_add_neg, circleDeriv_add hg₁ hg₂.neg, circleDeriv_neg, sub_eq_add_neg]

/-- Every iterated circle derivative of the zero function is zero. -/
@[simp]
theorem iteratedCircleDeriv_zero_fun (j : ℕ) :
    iteratedCircleDeriv j (0 : UnitAddCircle → ℝ) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedCircleDeriv_succ, ih]
    ext x
    exact circleDeriv_zero x

/-- `iteratedCircleDeriv` commutes with negation. -/
@[simp]
theorem iteratedCircleDeriv_neg (j : ℕ) (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv j (-g) = -iteratedCircleDeriv j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedCircleDeriv_succ, iteratedCircleDeriv_succ, ih]
    ext x
    exact circleDeriv_neg _ x

/-- `iteratedCircleDeriv` is additive on `C^k` functions for all orders `j ≤ k`. -/
theorem iteratedCircleDeriv_add {k j : ℕ} {g₁ g₂ : UnitAddCircle → ℝ}
    (hg₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g₁) (hg₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g₂)
    (hj : j ≤ k) :
    iteratedCircleDeriv j (g₁ + g₂) =
      iteratedCircleDeriv j g₁ + iteratedCircleDeriv j g₂ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    have h1 : (1 : ℕ∞ω) ≤ ((k - j : ℕ) : ℕ∞ω) := by
      have : 1 ≤ k - j := by omega
      exact_mod_cast this
    have hd₁ : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (iteratedCircleDeriv j g₁) :=
      (contMDiff_iteratedCircleDeriv hg₁ hjk).mdifferentiable (by
        intro h0
        have := h0 ▸ h1
        simp at this)
    have hd₂ : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (iteratedCircleDeriv j g₂) :=
      (contMDiff_iteratedCircleDeriv hg₂ hjk).mdifferentiable (by
        intro h0
        have := h0 ▸ h1
        simp at this)
    rw [iteratedCircleDeriv_succ, iteratedCircleDeriv_succ, iteratedCircleDeriv_succ, ih hjk]
    ext x
    exact circleDeriv_add (hd₁ x) (hd₂ x)

/-- `iteratedCircleDeriv` commutes with real scalar multiplication on `C^k` functions for
all orders `j ≤ k`. -/
theorem iteratedCircleDeriv_smul (c : ℝ) {k j : ℕ} {g : UnitAddCircle → ℝ}
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g) (hj : j ≤ k) :
    iteratedCircleDeriv j (c • g) = c • iteratedCircleDeriv j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    have h1 : (1 : ℕ∞ω) ≤ ((k - j : ℕ) : ℕ∞ω) := by
      have : 1 ≤ k - j := by omega
      exact_mod_cast this
    have hd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (iteratedCircleDeriv j g) :=
      (contMDiff_iteratedCircleDeriv hg hjk).mdifferentiable (by
        intro h0
        have := h0 ▸ h1
        simp at this)
    rw [iteratedCircleDeriv_succ, iteratedCircleDeriv_succ, ih hjk]
    ext x
    exact circleDeriv_smul c (hd x)

/-- `iteratedCircleDeriv` commutes with subtraction on `C^k` functions for `j ≤ k`. -/
theorem iteratedCircleDeriv_sub {k j : ℕ} {g₁ g₂ : UnitAddCircle → ℝ}
    (hg₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g₁) (hg₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g₂)
    (hj : j ≤ k) :
    iteratedCircleDeriv j (g₁ - g₂) =
      iteratedCircleDeriv j g₁ - iteratedCircleDeriv j g₂ := by
  have hg₂' : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) (-g₂) := hg₂.neg
  rw [sub_eq_add_neg, iteratedCircleDeriv_add hg₁ hg₂' hj, iteratedCircleDeriv_neg,
    sub_eq_add_neg]

/-! ### Volume equals normalized Haar measure on `UnitAddCircle` -/

/-- On `UnitAddCircle = AddCircle (1 : ℝ)`, the canonical volume measure equals the
normalized Haar probability measure `AddCircle.haarAddCircle`. -/
theorem volume_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

/-! ### Product circle partial derivatives and $C^k$ norm -/

/-- First coordinate partial derivative on the product two-torus `UnitAddCircle × UnitAddCircle`. -/
def prodPartial₁ (h : UnitAddCircle × UnitAddCircle → ℝ)
    (p : UnitAddCircle × UnitAddCircle) : ℝ :=
  mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h p ((1 : ℝ), (0 : ℝ))

/-- Definitional unfolding lemma for `UnitAddCircle.prodPartial₁`. -/
theorem prodPartial₁_def :
    prodPartial₁ = fun h p ↦ mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h p ((1 : ℝ), (0 : ℝ)) := by rfl

/-- Pointwise formula for `UnitAddCircle.prodPartial₁`. -/
theorem prodPartial₁_apply (h : UnitAddCircle × UnitAddCircle → ℝ)
    (p : UnitAddCircle × UnitAddCircle) :
    prodPartial₁ h p = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h p ((1 : ℝ), (0 : ℝ)) := by rfl

/-- Second coordinate partial derivative on `UnitAddCircle × UnitAddCircle`. -/
def prodPartial₂ (h : UnitAddCircle × UnitAddCircle → ℝ)
    (p : UnitAddCircle × UnitAddCircle) : ℝ :=
  mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h p ((0 : ℝ), (1 : ℝ))

/-- Definitional unfolding lemma for `UnitAddCircle.prodPartial₂`. -/
theorem prodPartial₂_def :
    prodPartial₂ = fun h p ↦ mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h p ((0 : ℝ), (1 : ℝ)) := by rfl

/-- Pointwise formula for `UnitAddCircle.prodPartial₂`. -/
theorem prodPartial₂_apply (h : UnitAddCircle × UnitAddCircle → ℝ)
    (p : UnitAddCircle × UnitAddCircle) :
    prodPartial₂ h p = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h p ((0 : ℝ), (1 : ℝ)) := by rfl

/-- Mixed partial derivative `∂₁^a ∂₂^b h` on `UnitAddCircle × UnitAddCircle`. -/
def prodMixedPartial (a b : ℕ) (h : UnitAddCircle × UnitAddCircle → ℝ) :
    UnitAddCircle × UnitAddCircle → ℝ :=
  prodPartial₁^[a] (prodPartial₂^[b] h)

/-- Definitional unfolding lemma for `UnitAddCircle.prodMixedPartial`. -/
theorem prodMixedPartial_def (a b : ℕ) (h : UnitAddCircle × UnitAddCircle → ℝ) :
    prodMixedPartial a b h = prodPartial₁^[a] (prodPartial₂^[b] h) := by rfl

/-- The `(0, 0)`-th mixed partial derivative is the function itself. -/
@[simp]
theorem prodMixedPartial_zero_zero (h : UnitAddCircle × UnitAddCircle → ℝ) :
    prodMixedPartial 0 0 h = h := by rfl

/-- The `(1, 0)`-th mixed partial derivative is `prodPartial₁`. -/
@[simp]
theorem prodMixedPartial_one_zero (h : UnitAddCircle × UnitAddCircle → ℝ) :
    prodMixedPartial 1 0 h = prodPartial₁ h := by rfl

/-- The `(0, 1)`-th mixed partial derivative is `prodPartial₂`. -/
@[simp]
theorem prodMixedPartial_zero_one (h : UnitAddCircle × UnitAddCircle → ℝ) :
    prodMixedPartial 0 1 h = prodPartial₂ h := by rfl

private theorem prod_mfderiv_comp_coe_apply (h : UnitAddCircle × UnitAddCircle → ℝ)
    (z v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ)
        (h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) z v =
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h (z.1, z.2) v := by
  let π := Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
  change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (h ∘ π) z v = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h (π z) v
  by_cases hh : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) h (π z)
  · rw [mfderiv_comp z hh (AddCircle.hasMFDerivAt_prodMap_coe (1 : ℝ) (1 : ℝ) z).mdifferentiableAt,
      AddCircle.mfderiv_prodMap_coe]
    rfl
  · have hhc : ¬MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (h ∘ π) z :=
      ((AddCircle.isLocalDiffeomorph_prodMap_coe (1 : ℝ) (1 : ℝ) 1 z).mdifferentiableAt_comp_iff
        one_ne_zero).not.mpr hh
    rw [mfderiv_zero_of_not_mdifferentiableAt hh, mfderiv_zero_of_not_mdifferentiableAt hhc]
    rfl

private theorem contMDiff_prod_iff_contDiff_comp_coe {n : ℕ∞ω}
    {h : UnitAddCircle × UnitAddCircle → ℝ} :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) n h ↔
      ContDiff ℝ n (h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) := by
  have hiff := (AddCircle.isLocalDiffeomorph_prodMap_coe (1 : ℝ) (1 : ℝ) n).contMDiff_comp_iff
    (g := h) (I' := 𝓘(ℝ)) (AddCircle.prodMap_coe_surjective (1 : ℝ) (1 : ℝ)) le_rfl
  rw [← hiff, contMDiff_iff_contDiff]

/-- `prodPartial₁` at `(z.1, z.2)` equals the directional Fréchet derivative of the periodic
lift along `(1, 0)`. -/
theorem prodPartial₁_coe (h : UnitAddCircle × UnitAddCircle → ℝ) (z : ℝ × ℝ) :
    prodPartial₁ h (z.1, z.2) =
      fderiv ℝ (h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) z (1, 0) := by
  rw [prodPartial₁_apply, ← prod_mfderiv_comp_coe_apply h z (1, 0), mfderiv_apply_eq_fderiv]

/-- `prodPartial₂` at `(z.1, z.2)` equals the directional Fréchet derivative of the periodic
lift along `(0, 1)`. -/
theorem prodPartial₂_coe (h : UnitAddCircle × UnitAddCircle → ℝ) (z : ℝ × ℝ) :
    prodPartial₂ h (z.1, z.2) =
      fderiv ℝ (h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) z (0, 1) := by
  rw [prodPartial₂_apply, ← prod_mfderiv_comp_coe_apply h z (0, 1), mfderiv_apply_eq_fderiv]

/-- `prodPartial₁` lowers smoothness on `UnitAddCircle × UnitAddCircle` by one order. -/
theorem contMDiff_prodPartial₁ {k : ℕ} {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ((k + 1 : ℕ) : ℕ∞ω) h) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) (prodPartial₁ h) := by
  rw [contMDiff_prod_iff_contDiff_comp_coe] at hh ⊢
  have hfun : prodPartial₁ h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) =
      fun z : ℝ × ℝ ↦
        fderiv ℝ (h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) z (1, 0) := by
    ext z
    exact prodPartial₁_coe h z
  rw [hfun]
  exact (hh.fderiv_right (by simp)).clm_apply contDiff_const

/-- `prodPartial₂` lowers smoothness on `UnitAddCircle × UnitAddCircle` by one order. -/
theorem contMDiff_prodPartial₂ {k : ℕ} {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ((k + 1 : ℕ) : ℕ∞ω) h) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) (prodPartial₂ h) := by
  rw [contMDiff_prod_iff_contDiff_comp_coe] at hh ⊢
  have hfun : prodPartial₂ h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) =
      fun z : ℝ × ℝ ↦
        fderiv ℝ (h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) z (0, 1) := by
    ext z
    exact prodPartial₂_coe h z
  rw [hfun]
  exact (hh.fderiv_right (by simp)).clm_apply contDiff_const

private theorem contMDiff_iter_prodPartial₁ {k a : ℕ} {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) h) (ha : a ≤ k) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ((k - a : ℕ) : ℕ∞ω) (prodPartial₁^[a] h) := by
  induction a with
  | zero => simpa using hh
  | succ a ih =>
    have hak : a ≤ k := Nat.le_of_succ_le ha
    have hsub : k - a = (k - (a + 1)) + 1 := by omega
    have hprev := ih hak
    rw [hsub] at hprev
    rw [Function.iterate_succ_apply']
    exact contMDiff_prodPartial₁ hprev

private theorem contMDiff_iter_prodPartial₂ {k b : ℕ} {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) h) (hb : b ≤ k) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ((k - b : ℕ) : ℕ∞ω) (prodPartial₂^[b] h) := by
  induction b with
  | zero => simpa using hh
  | succ b ih =>
    have hbk : b ≤ k := Nat.le_of_succ_le hb
    have hsub : k - b = (k - (b + 1)) + 1 := by omega
    have hprev := ih hbk
    rw [hsub] at hprev
    rw [Function.iterate_succ_apply']
    exact contMDiff_prodPartial₂ hprev

/-- For `a + b ≤ k`, the mixed partial derivative `prodMixedPartial a b h` of a `C^k`
function on `UnitAddCircle × UnitAddCircle` is `C^{k - b - a}`. -/
theorem contMDiff_prodMixedPartial {k a b : ℕ} {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) h) (hab : a + b ≤ k) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ((k - b - a : ℕ) : ℕ∞ω) (prodMixedPartial a b h) := by
  rw [prodMixedPartial_def]
  exact contMDiff_iter_prodPartial₁ (contMDiff_iter_prodPartial₂ hh (by omega)) (by omega)

/-- The `C^k` norm on `UnitAddCircle × UnitAddCircle`, summing the suprema of all mixed
partial derivatives of total order at most `k`. -/
def prodCkNorm (k : ℕ) (h : UnitAddCircle × UnitAddCircle → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
    ⨆ p : UnitAddCircle × UnitAddCircle, |prodMixedPartial a b h p|

/-- Definitional unfolding lemma for `UnitAddCircle.prodCkNorm`. -/
theorem prodCkNorm_def (k : ℕ) (h : UnitAddCircle × UnitAddCircle → ℝ) :
    prodCkNorm k h =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ⨆ p : UnitAddCircle × UnitAddCircle, |prodMixedPartial a b h p| := by rfl

/-- `prodCkNorm` is always nonnegative. -/
theorem prodCkNorm_nonneg (k : ℕ) (h : UnitAddCircle × UnitAddCircle → ℝ) :
    0 ≤ prodCkNorm k h := by
  rw [prodCkNorm_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- `prodCkNorm` is monotone in the differentiability order `k`. -/
theorem prodCkNorm_mono {k l : ℕ} (hkl : k ≤ l) (h : UnitAddCircle × UnitAddCircle → ℝ) :
    prodCkNorm k h ≤ prodCkNorm l h := by
  rw [prodCkNorm_def, prodCkNorm_def]
  refine le_trans (Finset.sum_le_sum fun a _ ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkl 1))
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le_sub_right (Nat.add_le_add_right hkl 1) a))
    fun _ _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Every mixed partial derivative of total order `a + b ≤ k` of a `C^k` function is
pointwise bounded by `prodCkNorm k h`. -/
theorem abs_prodMixedPartial_le_prodCkNorm {k a b : ℕ} {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) h) (hab : a + b ≤ k)
    (p : UnitAddCircle × UnitAddCircle) :
    |prodMixedPartial a b h p| ≤ prodCkNorm k h := by
  have hbdd : BddAbove (Set.range fun q : UnitAddCircle × UnitAddCircle ↦
      |prodMixedPartial a b h q|) :=
    (isCompact_range (contMDiff_prodMixedPartial hh hab).continuous.abs).bddAbove
  have hle_sup : |prodMixedPartial a b h p| ≤
      ⨆ q : UnitAddCircle × UnitAddCircle, |prodMixedPartial a b h q| :=
    le_ciSup hbdd p
  have ha : a ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hb : b ∈ Finset.range (k + 1 - a) := Finset.mem_range.mpr (by omega)
  rw [prodCkNorm_def]
  have hinner :
      (⨆ q : UnitAddCircle × UnitAddCircle, |prodMixedPartial a b h q|) ≤
        ∑ j ∈ Finset.range (k + 1 - a),
          ⨆ q : UnitAddCircle × UnitAddCircle, |prodMixedPartial a j h q| :=
    Finset.single_le_sum (f := fun j ↦
      ⨆ q : UnitAddCircle × UnitAddCircle, |prodMixedPartial a j h q|)
      (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) hb
  have houter :
      (∑ j ∈ Finset.range (k + 1 - a),
          ⨆ q : UnitAddCircle × UnitAddCircle, |prodMixedPartial a j h q|) ≤
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
          ⨆ q : UnitAddCircle × UnitAddCircle, |prodMixedPartial i j h q| :=
    Finset.single_le_sum (f := fun i ↦
      ∑ j ∈ Finset.range (k + 1 - i),
        ⨆ q : UnitAddCircle × UnitAddCircle, |prodMixedPartial i j h q|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) ha
  exact (hle_sup.trans hinner).trans houter

/-- For `k ≥ 1`, the first partial derivative `prodPartial₁ h p` of a `C^k` function is
bounded in absolute value by `prodCkNorm k h`. -/
theorem abs_prodPartial₁_le_prodCkNorm {k : ℕ} (hk : 1 ≤ k)
    {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) h) (p : UnitAddCircle × UnitAddCircle) :
    |prodPartial₁ h p| ≤ prodCkNorm k h := by
  simpa using abs_prodMixedPartial_le_prodCkNorm (a := 1) (b := 0) hh (by omega) p

/-- For `k ≥ 1`, the second partial derivative `prodPartial₂ h p` of a `C^k` function is
bounded in absolute value by `prodCkNorm k h`. -/
theorem abs_prodPartial₂_le_prodCkNorm {k : ℕ} (hk : 1 ≤ k)
    {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (k : ℕ∞ω) h) (p : UnitAddCircle × UnitAddCircle) :
    |prodPartial₂ h p| ≤ prodCkNorm k h := by
  simpa using abs_prodMixedPartial_le_prodCkNorm (a := 0) (b := 1) hh (by omega) p

/-! ### The $C^k$ norm and normed space `CircleCk k` -/

/-- The `C^k` norm of a real-valued function on `UnitAddCircle`, defined as the sum of the
supremum norms of its iterated circle derivatives of orders `0, …, k`. -/
def ckNorm (k : ℕ) (g : UnitAddCircle → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ⨆ x : UnitAddCircle, |iteratedCircleDeriv j g x|

/-- Definitional unfolding lemma for `UnitAddCircle.ckNorm`. -/
theorem ckNorm_def (k : ℕ) (g : UnitAddCircle → ℝ) :
    ckNorm k g =
      ∑ j ∈ Finset.range (k + 1), ⨆ x : UnitAddCircle, |iteratedCircleDeriv j g x| := by rfl

/-- `ckNorm` is always nonnegative. -/
theorem ckNorm_nonneg (k : ℕ) (g : UnitAddCircle → ℝ) : 0 ≤ ckNorm k g := by
  rw [ckNorm_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- `ckNorm` is monotone in the differentiability order `k`. -/
theorem ckNorm_mono {k l : ℕ} (hkl : k ≤ l) (g : UnitAddCircle → ℝ) :
    ckNorm k g ≤ ckNorm l g := by
  rw [ckNorm_def, ckNorm_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkl 1))
    fun _ _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The space of `C^k` real-valued functions on the unit circle `UnitAddCircle`. -/
structure CircleCk (k : ℕ) where
  /-- The underlying real-valued function on `UnitAddCircle`. -/
  toFun : UnitAddCircle → ℝ
  /-- Manifold `C^k` regularity of `toFun`. -/
  contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) toFun

namespace CircleCk

instance instFunLike (k : ℕ) : FunLike (CircleCk k) UnitAddCircle ℝ where
  coe := CircleCk.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `CircleCk k`. -/
@[ext]
theorem ext {k : ℕ} {g₁ g₂ : CircleCk k} (h : ∀ x, g₁ x = g₂ x) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

/-- Coercion of `CircleCk.mk` applies the underlying function. -/
@[simp]
theorem coe_mk {k : ℕ} (f : UnitAddCircle → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) f) :
    ((⟨f, hf⟩ : CircleCk k) : UnitAddCircle → ℝ) = f := by rfl

/-- The coerced function `⇑g` is `C^k`. -/
theorem contMDiff_coe {k : ℕ} (g : CircleCk k) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g :=
  g.contMDiff

/-- Every element of `CircleCk k` is continuous. -/
theorem continuous {k : ℕ} (g : CircleCk k) : Continuous g :=
  g.contMDiff_coe.continuous

/-- Every element of `CircleCk k` is integrable with respect to `AddCircle.haarAddCircle`. -/
theorem integrable {k : ℕ} (g : CircleCk k) : Integrable g AddCircle.haarAddCircle :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance instZero (k : ℕ) : Zero (CircleCk k) :=
  ⟨⟨0, contMDiff_const⟩⟩

instance instAdd (k : ℕ) : Add (CircleCk k) :=
  ⟨fun g₁ g₂ ↦ ⟨g₁ + g₂, g₁.contMDiff_coe.add g₂.contMDiff_coe⟩⟩

instance instNeg (k : ℕ) : Neg (CircleCk k) :=
  ⟨fun g ↦ ⟨-g, g.contMDiff_coe.neg⟩⟩

instance instSub (k : ℕ) : Sub (CircleCk k) :=
  ⟨fun g₁ g₂ ↦ ⟨g₁ - g₂, g₁.contMDiff_coe.sub g₂.contMDiff_coe⟩⟩

private theorem contMDiff_smul_aux {k : ℕ} (c : ℝ) {g : UnitAddCircle → ℝ}
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) g) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) (c • g) := by
  rw [contMDiff_iff_contDiff_comp_coe] at hg ⊢
  exact contDiff_const.mul hg

instance instSMul (k : ℕ) : SMul ℝ (CircleCk k) :=
  ⟨fun c g ↦ ⟨c • (g : UnitAddCircle → ℝ), by exact contMDiff_smul_aux c g.contMDiff_coe⟩⟩

/-- Pointwise evaluation of `0 : CircleCk k`. -/
@[simp]
theorem coe_zero {k : ℕ} : ((0 : CircleCk k) : UnitAddCircle → ℝ) = 0 := by rfl

/-- Pointwise evaluation of `g₁ + g₂` in `CircleCk k`. -/
@[simp]
theorem coe_add {k : ℕ} (g₁ g₂ : CircleCk k) :
    ((g₁ + g₂ : CircleCk k) : UnitAddCircle → ℝ) = g₁ + g₂ := by rfl

/-- Pointwise evaluation of `-g` in `CircleCk k`. -/
@[simp]
theorem coe_neg {k : ℕ} (g : CircleCk k) :
    ((-g : CircleCk k) : UnitAddCircle → ℝ) = -g := by rfl

/-- Pointwise evaluation of `g₁ - g₂` in `CircleCk k`. -/
@[simp]
theorem coe_sub {k : ℕ} (g₁ g₂ : CircleCk k) :
    ((g₁ - g₂ : CircleCk k) : UnitAddCircle → ℝ) = g₁ - g₂ := by rfl

/-- Pointwise evaluation of `c • g` in `CircleCk k`. -/
@[simp]
theorem coe_smul {k : ℕ} (c : ℝ) (g : CircleCk k) :
    ((c • g : CircleCk k) : UnitAddCircle → ℝ) = c • (g : UnitAddCircle → ℝ) := by rfl

instance instAddCommGroup (k : ℕ) : AddCommGroup (CircleCk k) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]
  sub_eq_add_neg a b := by ext x; simp [sub_eq_add_neg]

instance instModule (k : ℕ) : Module ℝ (CircleCk k) where
  one_smul a := by ext x; simp
  mul_smul r s a := by ext x; simp [mul_assoc]
  smul_zero r := by ext x; simp
  smul_add r a b := by ext x; simp [mul_add]
  add_smul r s a := by ext x; simp [add_mul]
  zero_smul a := by ext x; simp

instance instNorm (k : ℕ) : Norm (CircleCk k) :=
  ⟨fun g ↦ ckNorm k g⟩

/-- Definitional formula for the norm on `CircleCk k`. -/
theorem norm_def {k : ℕ} (g : CircleCk k) : ‖g‖ = ckNorm k g := by rfl

private theorem norm_eq_zero_of_eq_zero {k : ℕ} : ‖(0 : CircleCk k)‖ = 0 := by
  rw [norm_def, ckNorm_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [coe_zero]

private theorem eq_zero_of_norm_eq_zero {k : ℕ} {g : CircleCk k} (h : ‖g‖ = 0) : g = 0 := by
  rw [norm_def, ckNorm_def] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.iSup_nonneg fun _ ↦
    abs_nonneg _)).mp h 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  have hbdd : BddAbove (Set.range fun x : UnitAddCircle ↦ |g x|) := by
    simpa using bddAbove_range_abs_iteratedCircleDeriv g.contMDiff_coe (Nat.zero_le k)
  ext x
  have hle : |g x| ≤ 0 := by
    calc |g x| ≤ ⨆ y : UnitAddCircle, |g y| := le_ciSup hbdd x
      _ = 0 := by simpa using hterm
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

private theorem norm_add_le_aux {k : ℕ} (g₁ g₂ : CircleCk k) :
    ‖g₁ + g₂‖ ≤ ‖g₁‖ + ‖g₂‖ := by
  rw [norm_def, norm_def, norm_def, ckNorm_def, ckNorm_def, ckNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbdd₁ := bddAbove_range_abs_iteratedCircleDeriv g₁.contMDiff_coe hjk
  have hbdd₂ := bddAbove_range_abs_iteratedCircleDeriv g₂.contMDiff_coe hjk
  refine ciSup_le fun x ↦ ?_
  rw [coe_add, iteratedCircleDeriv_add g₁.contMDiff_coe g₂.contMDiff_coe hjk]
  exact (abs_add_le _ _).trans (add_le_add (le_ciSup hbdd₁ x) (le_ciSup hbdd₂ x))

private theorem norm_smul_eq_aux {k : ℕ} (c : ℝ) (g : CircleCk k) :
    ‖c • g‖ = ‖c‖ * ‖g‖ := by
  rw [norm_def, norm_def, ckNorm_def, ckNorm_def, Real.norm_eq_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coe_smul, iteratedCircleDeriv_smul c g.contMDiff_coe hjk]
  simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm

private theorem normedSpaceCore (k : ℕ) : NormedSpace.Core ℝ (CircleCk k) where
  norm_nonneg g := ckNorm_nonneg k g
  norm_eq_zero_iff := fun _ ↦ ⟨eq_zero_of_norm_eq_zero, fun h ↦ h ▸ norm_eq_zero_of_eq_zero⟩
  norm_smul c g := norm_smul_eq_aux c g
  norm_triangle g₁ g₂ := norm_add_le_aux g₁ g₂

instance instNormedAddCommGroup (k : ℕ) : NormedAddCommGroup (CircleCk k) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ) (by exact normedSpaceCore k)

instance instNormedSpace (k : ℕ) : NormedSpace ℝ (CircleCk k) :=
  NormedSpace.ofCore (by exact normedSpaceCore k)

/-- Every pointwise value `|g x|` is bounded by the `C^k` norm `‖g‖`. -/
theorem abs_apply_le_norm {k : ℕ} (g : CircleCk k) (x : UnitAddCircle) :
    |g x| ≤ ‖g‖ := by
  have hbdd : BddAbove (Set.range fun y : UnitAddCircle ↦ |iteratedCircleDeriv 0 g y|) :=
    bddAbove_range_abs_iteratedCircleDeriv g.contMDiff_coe (Nat.zero_le k)
  rw [norm_def, ckNorm_def]
  have hle : |g x| ≤ ⨆ y : UnitAddCircle, |iteratedCircleDeriv 0 g y| := le_ciSup hbdd x
  exact hle.trans
    (Finset.single_le_sum (f := fun j ↦ ⨆ y : UnitAddCircle, |iteratedCircleDeriv j g y|)
      (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

/-- Every iterated derivative `|iteratedCircleDeriv j g x|` for `j ≤ k` is bounded by `‖g‖`. -/
theorem abs_iteratedCircleDeriv_le_norm {k j : ℕ} (hj : j ≤ k) (g : CircleCk k)
    (x : UnitAddCircle) :
    |iteratedCircleDeriv j g x| ≤ ‖g‖ := by
  have hbdd := bddAbove_range_abs_iteratedCircleDeriv g.contMDiff_coe hj
  rw [norm_def, ckNorm_def]
  exact (le_ciSup hbdd x).trans
    (Finset.single_le_sum (f := fun i ↦ ⨆ y : UnitAddCircle, |iteratedCircleDeriv i g y|)
      (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- The continuous linear forgetful embedding `C^l(𝕋, ℝ) →L[ℝ] C^k(𝕋, ℝ)` for `k ≤ l`. -/
def embed {k l : ℕ} (hkl : k ≤ l) : CircleCk l →L[ℝ] CircleCk k :=
  LinearMap.mkContinuous
    ({ toFun := fun g : CircleCk l ↦
          (⟨g, g.contMDiff_coe.of_le (by exact_mod_cast hkl)⟩ : CircleCk k)
       map_add' := fun _ _ ↦ by ext x; rfl
       map_smul' := fun _ _ ↦ by ext x; rfl } : CircleCk l →ₗ[ℝ] CircleCk k)
    1
    (fun g ↦ by
      rw [one_mul, norm_def, norm_def]
      exact ckNorm_mono hkl g)

/-- The forgetful embedding `CircleCk.embed` preserves pointwise values. -/
@[simp]
theorem embed_apply {k l : ℕ} (hkl : k ≤ l) (g : CircleCk l) (x : UnitAddCircle) :
    embed hkl g x = g x := by rfl

/-- The forgetful embedding `CircleCk.embed` is norm-nonincreasing. -/
theorem norm_embed_le {k l : ℕ} (hkl : k ≤ l) (g : CircleCk l) :
    ‖embed hkl g‖ ≤ ‖g‖ := by
  have heq : ((embed hkl g : CircleCk k) : UnitAddCircle → ℝ) = g := funext (embed_apply hkl g)
  rw [norm_def, norm_def, heq]
  exact ckNorm_mono hkl g

/-- The set of `C^k` probability densities on `UnitAddCircle` with respect to normalized
Haar measure `AddCircle.haarAddCircle`. -/
def probDensities (k : ℕ) : Set (CircleCk k) :=
  {g | (∀ x, 0 ≤ g x) ∧ ∫ x, g x ∂AddCircle.haarAddCircle = 1}

/-- Membership characterization for `CircleCk.probDensities`. -/
@[simp]
theorem mem_probDensities_iff {k : ℕ} {g : CircleCk k} :
    g ∈ probDensities k ↔ (∀ x, 0 ≤ g x) ∧ ∫ x, g x ∂AddCircle.haarAddCircle = 1 := by rfl

/-- The real submodule of `C^k` functions on `UnitAddCircle` with zero Haar integral. -/
def zeroMeanSubmodule (k : ℕ) : Submodule ℝ (CircleCk k) where
  carrier := {g | ∫ x, g x ∂AddCircle.haarAddCircle = 0}
  add_mem' {a b} ha hb := by
    change ∫ x, (a + b : CircleCk k) x ∂AddCircle.haarAddCircle = 0
    simp_rw [coe_add, Pi.add_apply]
    rw [integral_add a.integrable b.integrable, ha, hb, add_zero]
  zero_mem' := by
    change ∫ x, (0 : CircleCk k) x ∂AddCircle.haarAddCircle = 0
    simp
  smul_mem' c {a} ha := by
    change ∫ x, (c • a : CircleCk k) x ∂AddCircle.haarAddCircle = 0
    simp_rw [coe_smul, Pi.smul_apply]
    rw [integral_smul, ha, smul_zero]

/-- Membership characterization for `CircleCk.zeroMeanSubmodule`. -/
@[simp]
theorem mem_zeroMeanSubmodule_iff {k : ℕ} {g : CircleCk k} :
    g ∈ zeroMeanSubmodule k ↔ ∫ x, g x ∂AddCircle.haarAddCircle = 0 := by rfl

/-- The measure on `UnitAddCircle` with density `ENNReal.ofReal (g x)` with respect to
`AddCircle.haarAddCircle`. -/
def toMeasure {k : ℕ} (g : CircleCk k) : Measure UnitAddCircle :=
  AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (g x)

/-- Definitional unfolding lemma for `CircleCk.toMeasure`. -/
theorem toMeasure_def {k : ℕ} (g : CircleCk k) :
    g.toMeasure = AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (g x) := by rfl

/-- If `g ∈ probDensities k`, then `g.toMeasure` is a probability measure. -/
theorem isProbabilityMeasure_toMeasure {k : ℕ} {g : CircleCk k} (hg : g ∈ probDensities k) :
    IsProbabilityMeasure g.toMeasure := by
  refine ⟨?_⟩
  rw [toMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal g.integrable (Eventually.of_forall hg.1), hg.2,
    ENNReal.ofReal_one]

/-- The $L^1$ norm of `g : CircleCk k` is bounded by its `C^k` norm. -/
theorem integral_abs_le_norm {k : ℕ} (g : CircleCk k) :
    ∫ x, |g x| ∂AddCircle.haarAddCircle ≤ ‖g‖ := by
  have hle : ∫ x, |g x| ∂AddCircle.haarAddCircle ≤
      ∫ _x : UnitAddCircle, ‖g‖ ∂AddCircle.haarAddCircle :=
    integral_mono g.integrable.abs (integrable_const _) (abs_apply_le_norm g)
  simpa using hle

/-- Norm convergence in `CircleCk k` implies convergence of integrals against every
continuous test function `φ : UnitAddCircle → ℝ`. -/
theorem tendsto_integral_mul_of_tendsto_norm {k : ℕ} {ι : Type*} {l : Filter ι}
    {g : ι → CircleCk k} {g₀ : CircleCk k} (hg : Tendsto g l (𝓝 g₀))
    {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n ↦ ∫ x, φ x * g n x ∂AddCircle.haarAddCircle) l
      (𝓝 (∫ x, φ x * g₀ x ∂AddCircle.haarAddCircle)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0 (Set.mem_univ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsub0 : Tendsto (fun n ↦ g n - g₀) l (𝓝 0) := by
    simpa [sub_self] using hg.sub_const g₀
  have hnorm : Tendsto (fun n ↦ ‖g n - g₀‖) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsub0
  have hbound : Tendsto (fun n ↦ C * ‖g n - g₀‖) l (𝓝 0) := by
    simpa using hnorm.const_mul C
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  have hint_n : Integrable (fun x ↦ φ x * g n x) AddCircle.haarAddCircle :=
    (hφ.mul (g n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_0 : Integrable (fun x ↦ φ x * g₀ x) AddCircle.haarAddCircle :=
    (hφ.mul g₀.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub : (∫ x, φ x * g n x ∂AddCircle.haarAddCircle) -
      (∫ x, φ x * g₀ x ∂AddCircle.haarAddCircle) =
      ∫ x, φ x * (g n - g₀) x ∂AddCircle.haarAddCircle := by
    rw [← integral_sub hint_n hint_0]
    congr 1
    ext x
    simp [mul_sub]
  rw [hsub]
  calc |∫ x, φ x * (g n - g₀) x ∂AddCircle.haarAddCircle|
      ≤ ∫ x, |φ x * (g n - g₀) x| ∂AddCircle.haarAddCircle :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, C * |(g n - g₀) x| ∂AddCircle.haarAddCircle := by
        refine integral_mono
          ((hφ.mul (g n - g₀).continuous).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((g n - g₀).integrable.abs.const_mul C) fun x ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ _))
          (abs_nonneg _)
    _ = C * ∫ x, |(g n - g₀) x| ∂AddCircle.haarAddCircle := integral_const_mul C _
    _ ≤ C * ‖g n - g₀‖ := mul_le_mul_of_nonneg_left (integral_abs_le_norm (g n - g₀)) hC0
    _ < ε := hn

/-! ### Non-degenerate witnesses in `CircleCk k` -/

/-- The constant function `1` as an element of `CircleCk k`. -/
def one (k : ℕ) : CircleCk k :=
  ⟨fun _ ↦ 1, contMDiff_const⟩

/-- Pointwise evaluation of `CircleCk.one`. -/
@[simp]
theorem one_apply (k : ℕ) (x : UnitAddCircle) : one k x = 1 := by rfl

/-- The constant density `1` belongs to `probDensities k`. -/
theorem one_mem_probDensities (k : ℕ) : one k ∈ probDensities k := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  simp

private theorem fourier_one_re_coe (s : ℝ) :
    (fourier (1 : ℤ) (s : UnitAddCircle)).re = Real.cos (2 * Real.pi * s) := by
  rw [fourier_coe_apply]
  have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑s / ↑(1 : ℝ) =
      ↑(2 * Real.pi * s) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private theorem cosTwoPi_contMDiff (k : ℕ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) (k : ℕ∞ω) (fun x : UnitAddCircle ↦ (fourier (1 : ℤ) x).re) := by
  rw [contMDiff_iff_contDiff_comp_coe]
  have hfun : (fun s : ℝ ↦ (fourier (1 : ℤ) (s : UnitAddCircle)).re) =
      fun s : ℝ ↦ Real.cos (2 * Real.pi * s) := funext fourier_one_re_coe
  rw [hfun]
  exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top

/-- The smooth function `x ↦ cos(2π x)` on `UnitAddCircle`, realized as the real part of the
first Fourier character `fourier 1`. -/
def cosTwoPi (k : ℕ) : CircleCk k :=
  ⟨fun x : UnitAddCircle ↦ (fourier (1 : ℤ) x).re, cosTwoPi_contMDiff k⟩

/-- At the quotient image `(t : UnitAddCircle)`, `cosTwoPi k` evaluates to `cos(2π t)`. -/
theorem cosTwoPi_coe (k : ℕ) (t : ℝ) :
    cosTwoPi k (t : UnitAddCircle) = Real.cos (2 * Real.pi * t) :=
  fourier_one_re_coe t

/-- The cosine mode `cosTwoPi k` has zero Haar integral and therefore lies in
`zeroMeanSubmodule k`. -/
theorem cosTwoPi_mem_zeroMeanSubmodule (k : ℕ) : cosTwoPi k ∈ zeroMeanSubmodule k := by
  rw [mem_zeroMeanSubmodule_iff, ← volume_eq_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0]
  simp only [zero_add, cosTwoPi_coe]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * t)) t := by
    intro t _
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hmul
    have hdiv := hsin.div_const (2 * Real.pi)
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simpa [mul_div_cancel_right₀ _ hpi] using hdiv
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp [Real.sin_two_pi]

/-- The cosine mode `cosTwoPi k` is nonzero. -/
theorem cosTwoPi_ne_zero (k : ℕ) : cosTwoPi k ≠ 0 := by
  intro h
  have h0 : cosTwoPi k (0 : ℝ) = (0 : CircleCk k) (0 : ℝ) := by rw [h]
  rw [cosTwoPi_coe] at h0
  simp at h0

end CircleCk

end UnitAddCircle

/-! ### Partial derivatives and diagonal Jacobians on `UnitAddTorus (Fin N)` -/

namespace UnitAddTorus

/-- The product model with corners on `UnitAddTorus (Fin N)`. -/
abbrev torusModel (N : ℕ) :=
  ModelWithCorners.pi fun _ : Fin N ↦ 𝓘(ℝ)

/-- The `k`-th coordinate partial derivative of a real-valued function on
`UnitAddTorus (Fin N)`. -/
def torusCoordDeriv {N : ℕ} (k : Fin N) (ψ : UnitAddTorus (Fin N) → ℝ)
    (x : UnitAddTorus (Fin N)) : ℝ :=
  mfderiv (torusModel N) 𝓘(ℝ) ψ x (Pi.single k 1)

/-- Definitional unfolding lemma for `UnitAddTorus.torusCoordDeriv`. -/
theorem torusCoordDeriv_def {N : ℕ} (k : Fin N) :
    torusCoordDeriv (N := N) k =
      fun ψ x ↦ mfderiv (torusModel N) 𝓘(ℝ) ψ x (Pi.single k 1) := by rfl

/-- Pointwise formula for `UnitAddTorus.torusCoordDeriv`. -/
theorem torusCoordDeriv_apply {N : ℕ} (k : Fin N) (ψ : UnitAddTorus (Fin N) → ℝ)
    (x : UnitAddTorus (Fin N)) :
    torusCoordDeriv k ψ x = mfderiv (torusModel N) 𝓘(ℝ) ψ x (Pi.single k 1) := by rfl

/-- The `(k, j)`-entry of the Jacobian matrix of a torus self-map `F` at `x`. -/
def jacobianEntry {N : ℕ} (F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N))
    (x : UnitAddTorus (Fin N)) (k j : Fin N) : ℝ :=
  mfderiv (torusModel N) (torusModel N) F x (Pi.single j 1) k

/-- Definitional unfolding lemma for `UnitAddTorus.jacobianEntry`. -/
theorem jacobianEntry_def {N : ℕ} :
    jacobianEntry (N := N) =
      fun F x k j ↦ mfderiv (torusModel N) (torusModel N) F x (Pi.single j 1) k := by rfl

/-- Pointwise formula for `UnitAddTorus.jacobianEntry`. -/
theorem jacobianEntry_apply {N : ℕ} (F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N))
    (x : UnitAddTorus (Fin N)) (k j : Fin N) :
    jacobianEntry F x k j = mfderiv (torusModel N) (torusModel N) F x (Pi.single j 1) k := by rfl

private theorem fin_vec_eq_sum_single {N : ℕ} (v : Fin N → ℝ) :
    v = ∑ k : Fin N, v k • Pi.single k (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Expanding the manifold derivative of `ψ : UnitAddTorus (Fin N) → ℝ` in the coordinate
partial derivatives. -/
theorem mfderiv_apply_eq_sum_torusCoordDeriv {N : ℕ} (ψ : UnitAddTorus (Fin N) → ℝ)
    (x : UnitAddTorus (Fin N)) (v : Fin N → ℝ) :
    mfderiv (torusModel N) 𝓘(ℝ) ψ x v = ∑ k : Fin N, torusCoordDeriv k ψ x * v k := by
  let L : (Fin N → ℝ) →L[ℝ] ℝ := mfderiv (torusModel N) 𝓘(ℝ) ψ x
  change L v = ∑ k : Fin N, torusCoordDeriv k ψ x * v k
  conv_lhs => rw [fin_vec_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Expanding the `k`-th component of the manifold derivative of a torus self-map `F` in
terms of its Jacobian entries. -/
theorem mfderiv_apply_eq_sum_jacobianEntry {N : ℕ}
    (F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N))
    (x : UnitAddTorus (Fin N)) (v : Fin N → ℝ) (k : Fin N) :
    mfderiv (torusModel N) (torusModel N) F x v k =
      ∑ j : Fin N, jacobianEntry F x k j * v j := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := mfderiv (torusModel N) (torusModel N) F x
  change L v k = ∑ j : Fin N, jacobianEntry F x k j * v j
  conv_lhs => rw [fin_vec_eq_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Predicate asserting that the Jacobian matrix of a torus self-map `F` is diagonal at
every point of `UnitAddTorus (Fin N)`. -/
def IsDiagonalJacobian {N : ℕ} (F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)) : Prop :=
  ∀ x (k j : Fin N), k ≠ j → jacobianEntry F x k j = 0

/-- Definitional unfolding lemma for `UnitAddTorus.IsDiagonalJacobian`. -/
theorem isDiagonalJacobian_def {N : ℕ} (F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)) :
    IsDiagonalJacobian F ↔ ∀ x (k j : Fin N), k ≠ j → jacobianEntry F x k j = 0 := by rfl

/-- The identity map on `UnitAddTorus (Fin N)` has diagonal Jacobian. -/
theorem IsDiagonalJacobian.id (N : ℕ) :
    IsDiagonalJacobian (id : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)) := by
  intro x k j hkj
  rw [jacobianEntry_apply, mfderiv_id]
  exact Pi.single_eq_of_ne hkj _

/-- For a map with diagonal Jacobian, the `k`-th component of its differential acts by
multiplication by the diagonal entry `jacobianEntry F x k k`. -/
theorem IsDiagonalJacobian.mfderiv_apply {N : ℕ}
    {F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)} (hF : IsDiagonalJacobian F)
    (x : UnitAddTorus (Fin N)) (v : Fin N → ℝ) (k : Fin N) :
    mfderiv (torusModel N) (torusModel N) F x v k = jacobianEntry F x k k * v k := by
  rw [mfderiv_apply_eq_sum_jacobianEntry]
  refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
  rw [hF x k j hjk.symm, zero_mul]

/-- The composition of two differentiable torus maps with diagonal Jacobians has diagonal
Jacobian. -/
theorem IsDiagonalJacobian.comp {N : ℕ}
    {F₁ F₂ : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)}
    (hF₁ : MDifferentiable (torusModel N) (torusModel N) F₁)
    (hF₂ : MDifferentiable (torusModel N) (torusModel N) F₂)
    (hd₁ : IsDiagonalJacobian F₁) (hd₂ : IsDiagonalJacobian F₂) :
    IsDiagonalJacobian (F₁ ∘ F₂) := by
  intro x k j hkj
  rw [jacobianEntry_apply, mfderiv_comp x (hF₁ (F₂ x)) (hF₂ x)]
  have hstep := hd₁.mfderiv_apply (F₂ x)
    (mfderiv (torusModel N) (torusModel N) F₂ x (Pi.single j 1)) k
  have hcomp :
      ((mfderiv (torusModel N) (torusModel N) F₁ (F₂ x)).comp
          (mfderiv (torusModel N) (torusModel N) F₂ x)) (Pi.single j 1) k =
        jacobianEntry F₁ (F₂ x) k k * jacobianEntry F₂ x k j := hstep
  rw [hcomp, hd₂ x k j hkj, mul_zero]

/-- On the diagonal, the Jacobian entries of a composition of diagonal-Jacobian maps
multiply pointwise. -/
theorem IsDiagonalJacobian.jacobianEntry_comp_diag {N : ℕ}
    {F₁ F₂ : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)}
    (hF₁ : MDifferentiable (torusModel N) (torusModel N) F₁)
    (hF₂ : MDifferentiable (torusModel N) (torusModel N) F₂)
    (hd₁ : IsDiagonalJacobian F₁) (x : UnitAddTorus (Fin N)) (k : Fin N) :
    jacobianEntry (F₁ ∘ F₂) x k k =
      jacobianEntry F₁ (F₂ x) k k * jacobianEntry F₂ x k k := by
  rw [jacobianEntry_apply, mfderiv_comp x (hF₁ (F₂ x)) (hF₂ x)]
  exact hd₁.mfderiv_apply (F₂ x)
    (mfderiv (torusModel N) (torusModel N) F₂ x (Pi.single k 1)) k

private theorem mdifferentiable_iterate {N : ℕ}
    {F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)}
    (hF : MDifferentiable (torusModel N) (torusModel N) F) (t : ℕ) :
    MDifferentiable (torusModel N) (torusModel N) (F^[t]) := by
  induction t with
  | zero => exact mdifferentiable_id
  | succ t ih =>
    rw [Function.iterate_succ']
    exact hF.comp ih

/-- Every iterate `F^[t]` of a differentiable diagonal-Jacobian torus map has diagonal
Jacobian. -/
theorem IsDiagonalJacobian.iterate {N : ℕ}
    {F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)}
    (hF : MDifferentiable (torusModel N) (torusModel N) F)
    (hd : IsDiagonalJacobian F) (t : ℕ) :
    IsDiagonalJacobian (F^[t]) := by
  induction t with
  | zero => exact IsDiagonalJacobian.id N
  | succ t ih =>
    rw [Function.iterate_succ']
    exact hd.comp hF (mdifferentiable_iterate hF t) ih

/-- For a differentiable diagonal-Jacobian map `F`, the differential of `F^[t]` acts
diagonally in coordinates. -/
theorem IsDiagonalJacobian.mfderiv_iterate_apply {N : ℕ}
    {F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)}
    (hF : MDifferentiable (torusModel N) (torusModel N) F)
    (hd : IsDiagonalJacobian F) (t : ℕ) (x : UnitAddTorus (Fin N)) (v : Fin N → ℝ) (k : Fin N) :
    mfderiv (torusModel N) (torusModel N) (F^[t]) x v k =
      jacobianEntry (F^[t]) x k k * v k :=
  (hd.iterate hF t).mfderiv_apply x v k

/-- Chain rule for `ψ ∘ F^[t]` when `F` has diagonal Jacobian. -/
theorem IsDiagonalJacobian.mfderiv_comp_iterate_apply {N : ℕ}
    {F : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)} {ψ : UnitAddTorus (Fin N) → ℝ}
    (hF : MDifferentiable (torusModel N) (torusModel N) F)
    (hd : IsDiagonalJacobian F) (t : ℕ) (x : UnitAddTorus (Fin N))
    (hψ : MDifferentiableAt (torusModel N) 𝓘(ℝ) ψ (F^[t] x)) (v : Fin N → ℝ) :
    mfderiv (torusModel N) 𝓘(ℝ) (ψ ∘ F^[t]) x v =
      ∑ k : Fin N, torusCoordDeriv k ψ (F^[t] x) * jacobianEntry (F^[t]) x k k * v k := by
  rw [mfderiv_comp x hψ ((mdifferentiable_iterate hF t) x)]
  have hsum := mfderiv_apply_eq_sum_torusCoordDeriv ψ (F^[t] x)
    (mfderiv (torusModel N) (torusModel N) (F^[t]) x v)
  refine hsum.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hd.mfderiv_iterate_apply hF t x v k, mul_assoc]

/-! ### Lifting `UnitAddTorus (Fin N)` partial derivatives to `Fin N → ℝ` -/

private theorem contMDiff_coePi (N : ℕ) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin N → ℝ) (torusModel N) n
      (fun y : Fin N → ℝ ↦ (fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin N))) :=
  contMDiff_pi_iff.2 fun i ↦
    (AddCircle.contMDiff_coe (1 : ℝ) n).comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).contMDiff

private theorem isLocalDiffeomorph_coePi (N : ℕ) {n : ℕ∞ω} (hn : 1 ≤ n) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin N → ℝ) (torusModel N) n
      (fun y : Fin N → ℝ ↦ (fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin N))) :=
  TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_coePi N n) hn fun y ↦
    ⟨ContinuousLinearEquiv.refl ℝ (Fin N → ℝ),
      (AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) y).mfderiv.symm⟩

private theorem surjective_coePi (N : ℕ) :
    Function.Surjective
      (fun y : Fin N → ℝ ↦ (fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin N))) := by
  intro x
  choose y hy using fun i ↦ QuotientAddGroup.mk_surjective (x i)
  exact ⟨y, funext hy⟩

/-- The `k`-th partial derivative of `ψ : UnitAddTorus (Fin N) → ℝ` at the quotient image
of `y : Fin N → ℝ` equals the Fréchet derivative of the periodic lift along `Pi.single k 1`. -/
theorem torusCoordDeriv_comp_coe {N : ℕ} (k : Fin N) (ψ : UnitAddTorus (Fin N) → ℝ)
    (y : Fin N → ℝ) :
    torusCoordDeriv k ψ (fun i ↦ (y i : UnitAddCircle)) =
      fderiv ℝ (fun z : Fin N → ℝ ↦ ψ (fun i ↦ (z i : UnitAddCircle))) y (Pi.single k 1) := by
  let π : (Fin N → ℝ) → UnitAddTorus (Fin N) := fun z i ↦ (z i : UnitAddCircle)
  have hmf : mfderiv 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ) (ψ ∘ π) y (Pi.single k 1) =
      mfderiv (torusModel N) 𝓘(ℝ) ψ (π y) (Pi.single k 1) := by
    by_cases hψ : MDifferentiableAt (torusModel N) 𝓘(ℝ) ψ (π y)
    · rw [mfderiv_comp y hψ (AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) y).mdifferentiableAt,
        (AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) y).mfderiv]
      rfl
    · have hψc : ¬MDifferentiableAt 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ) (ψ ∘ π) y :=
        ((isLocalDiffeomorph_coePi N (n := 1) le_rfl y).mdifferentiableAt_comp_iff
          one_ne_zero).not.mpr hψ
      rw [mfderiv_zero_of_not_mdifferentiableAt hψ, mfderiv_zero_of_not_mdifferentiableAt hψc]
      rfl
  rw [torusCoordDeriv_apply]
  change mfderiv (torusModel N) 𝓘(ℝ) ψ (π y) (Pi.single k 1) =
    fderiv ℝ (ψ ∘ π) y (Pi.single k 1)
  rw [← hmf, UnitAddCircle.mfderiv_apply_eq_fderiv]

/-- Taking a coordinate partial derivative on `UnitAddTorus (Fin N)` lowers smoothness by
one order. -/
theorem contMDiff_torusCoordDeriv {N m : ℕ} (k : Fin N) {ψ : UnitAddTorus (Fin N) → ℝ}
    (hψ : ContMDiff (torusModel N) 𝓘(ℝ) ((m + 1 : ℕ) : ℕ∞ω) ψ) :
    ContMDiff (torusModel N) 𝓘(ℝ) (m : ℕ∞ω) (torusCoordDeriv k ψ) := by
  let π : (Fin N → ℝ) → UnitAddTorus (Fin N) := fun z i ↦ (z i : UnitAddCircle)
  have h1 : (1 : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos m
  have hld := isLocalDiffeomorph_coePi N h1
  have hlift : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (ψ ∘ π) := by
    rw [← contMDiff_iff_contDiff]
    exact (hld.contMDiff_comp_iff (surjective_coePi N) le_rfl).mpr hψ
  have hfun : torusCoordDeriv k ψ ∘ π =
      fun y : Fin N → ℝ ↦ fderiv ℝ (ψ ∘ π) y (Pi.single k 1) := by
    ext y
    exact torusCoordDeriv_comp_coe k ψ y
  have hcd : ContDiff ℝ (m : ℕ∞ω) (torusCoordDeriv k ψ ∘ π) := by
    rw [hfun]
    exact (hlift.fderiv_right (by simp)).clm_apply contDiff_const
  rw [← contMDiff_iff_contDiff] at hcd
  have hle : (m : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ m
  exact (hld.contMDiff_comp_iff (surjective_coePi N) hle).mp hcd

/-- If `ψ : UnitAddTorus (Fin N) → ℝ` is `C^1`, then every coordinate partial derivative
`torusCoordDeriv k ψ` is continuous. -/
theorem continuous_torusCoordDeriv {N : ℕ} (k : Fin N) {ψ : UnitAddTorus (Fin N) → ℝ}
    (hψ : ContMDiff (torusModel N) 𝓘(ℝ) 1 ψ) :
    Continuous (torusCoordDeriv k ψ) :=
  (contMDiff_torusCoordDeriv (m := 0) k (by simpa using hψ)).continuous

end UnitAddTorus

end

end
