module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Parabolic Tubular Reactor Operators, Barrier Profiles, and Sobolev Interval API

This module provides paper-independent textbook foundations for one-dimensional semilinear
parabolic boundary-control models on bounded intervals, built on `Mathlib` and `TauCeti` under
standard Lean axioms:

* Mild solutions to abstract semilinear Cauchy problems on a real normed space
  (`ParabolicReactor.IsSemilinearMildSolution`).
* Sobolev `H²(a, b)` and `L²(a, b)` operators on bounded open intervals, including weak first
  and second derivatives, continuous representatives on `[a, b]`, pointwise trace evaluations,
  and regular Sturm--Liouville operators with separated Robin boundary conditions
  (`ParabolicReactor.IsSturmLiouvilleOperator`).
* Axial dispersion tubular reactor parameters (`ParabolicReactor.ReactorParams`), the quadratic
  upper-barrier profile `φ` (`ParabolicReactor.ReactorParams.phi`), the critical boundary
  feedback gain `α*` (`ParabolicReactor.ReactorParams.alphaStar`), the Robin--Neumann
  convection-diffusion operator `𝒜` (`ParabolicReactor.ReactorParams.reactorOp`), the
  exponentially weighted Hilbert inner product and norm on `L²(0, l)`
  (`ParabolicReactor.ReactorParams.weightedInner`, `ParabolicReactor.ReactorParams.weightedNorm`),
  the invariant corridor `X₀^M` (`ParabolicReactor.ReactorParams.invariantSet`), the truncated
  power-law deviation nonlinearity (`ParabolicReactor.ReactorParams.reactionNonlinearity`), and
  its Lipschitz constant (`ParabolicReactor.ReactorParams.lipschitzConst`).

## Main declarations

* `ParabolicReactor.IsSemilinearMildSolution`
* `ParabolicReactor.H2Interval`, `ParabolicReactor.L2Interval`
* `ParabolicReactor.h2Value`, `ParabolicReactor.h2FirstDerivLp`, `ParabolicReactor.h2SecondDerivLp`
* `ParabolicReactor.h2Eval`, `ParabolicReactor.h2DerivEval`
* `ParabolicReactor.IsSturmLiouvilleOperator`
* `ParabolicReactor.ReactorParams`
* `ParabolicReactor.ReactorParams.phi`, `ParabolicReactor.ReactorParams.alphaStar`
* `ParabolicReactor.ReactorParams.reactorDomain`, `ParabolicReactor.ReactorParams.reactorOp`
* `ParabolicReactor.ReactorParams.weightedInner`, `ParabolicReactor.ReactorParams.weightedNorm`
* `ParabolicReactor.ReactorParams.invariantSet`
* `ParabolicReactor.ReactorParams.reactionNonlinearity`
* `ParabolicReactor.ReactorParams.lipschitzConst`
-/

public section

noncomputable section

namespace ParabolicReactor

open MeasureTheory Set Filter TopologicalSpace intervalIntegral

/-! ### Semilinear Mild Solutions -/

section SemilinearMild

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A function `ξ : ℝ → X` is a mild solution on `[0, ∞)` in `X₀ ⊆ X` to the semilinear Cauchy
problem `ξ̇(t) = A ξ(t) + r(ξ(t))`, `ξ(0) = ξ₀`, where `A` generates the `C₀`-semigroup `S`, if
`ξ` is continuous on `[0, ∞)`, remains in `X₀` for all `t ≥ 0`, and satisfies the Bochner
variation-of-constants integral equation `ξ(t) = S(t) ξ₀ + ∫₀ᵗ S(t - s) r(ξ(s)) ds`. -/
@[expose] def IsSemilinearMildSolution (A : X →ₗ.[ℝ] X)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (r : X → X) (X₀ : Set X) (ξ₀ : X) (ξ : ℝ → X) : Prop :=
  S.generator = A ∧
    ContinuousOn ξ (Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → ξ t ∈ X₀) ∧
    ∀ t : ℝ, 0 ≤ t →
      ξ t = S.realOperator t ξ₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (r (ξ s))

/-- Unfolding characterization of `IsSemilinearMildSolution`. -/
theorem isSemilinearMildSolution_iff {A : X →ₗ.[ℝ] X}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {r : X → X}
    {X₀ : Set X} {ξ₀ : X} {ξ : ℝ → X} :
    IsSemilinearMildSolution A S r X₀ ξ₀ ξ ↔
      S.generator = A ∧
      ContinuousOn ξ (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → ξ t ∈ X₀) ∧
      ∀ t : ℝ, 0 ≤ t →
        ξ t = S.realOperator t ξ₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (r (ξ s)) :=
  Iff.rfl

end SemilinearMild

/-! ### Sobolev `H²(a, b)` API and Sturm--Liouville Operators -/

section SobolevInterval

/-- The Hilbert--Sobolev space `H²(a, b) = W^{2,2}(a, b)` on `(a, b)`. -/
abbrev H2Interval (a b : ℝ) : Type :=
  TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2

/-- The Lebesgue space `L²(a, b)` on `(a, b)`. -/
abbrev L2Interval (a b : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (Ioo a b))

/-- The open interval `(a, b)` as an element of `TopologicalSpace.Opens ℝ`. -/
@[expose] def openIoo (a b : ℝ) : Opens ℝ :=
  ⟨Ioo a b, isOpen_Ioo⟩

/-- The `L²(a, b)` value projection of an element of `H²(a, b)`. -/
@[expose] def h2Value {a b : ℝ} (u : H2Interval a b) : L2Interval a b :=
  TauCeti.Wkp.value 2 u

/-- Unfolding lemma for `h2Value`. -/
theorem h2Value_def {a b : ℝ} (u : H2Interval a b) :
    h2Value u = TauCeti.Wkp.value 2 u :=
  rfl

/-- `h2Value` as a continuous linear map `H²(a, b) →L[ℝ] L²(a, b)`. -/
@[expose] def h2ValueL (a b : ℝ) : H2Interval a b →L[ℝ] L2Interval a b :=
  TauCeti.Wkp.valueL 2

/-- Application formula for `h2ValueL`. -/
theorem h2ValueL_apply {a b : ℝ} (u : H2Interval a b) :
    h2ValueL a b u = h2Value u :=
  TauCeti.Wkp.valueL_apply 2 u

/-- Injectivity of the canonical embedding `h2Value : H²(a, b) → L²(a, b)`. -/
theorem h2Value_injective {a b : ℝ} :
    Function.Injective (h2Value (a := a) (b := b)) := by
  intro u v huv
  have hlow : TauCeti.Wkp.lowerOrder 1 u = TauCeti.Wkp.lowerOrder 1 v := by
    apply TauCeti.W1p.ext_value
    rwa [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrder_one]
  apply TauCeti.WeakDerivStep.ext
  rwa [← TauCeti.Wkp.lowerOrder_succ, ← TauCeti.Wkp.lowerOrder_succ]

/-- The weak first derivative of `u ∈ H²(a, b)` as an element of `L²(a, b)`. -/
@[expose] def h2FirstDerivLp {a b : ℝ} (u : H2Interval a b) : L2Interval a b :=
  TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)

/-- Unfolding lemma for `h2FirstDerivLp`. -/
theorem h2FirstDerivLp_def {a b : ℝ} (u : H2Interval a b) :
    h2FirstDerivLp u = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) :=
  rfl

/-- The weak first derivative as a continuous linear map `H²(a, b) →L[ℝ] L²(a, b)`. -/
@[expose] def h2FirstDerivLpL (a b : ℝ) : H2Interval a b →L[ℝ] L2Interval a b :=
  TauCeti.W1p.gradientL.comp (TauCeti.Wkp.lowerOrderL 1)

/-- Application formula for `h2FirstDerivLpL`. -/
theorem h2FirstDerivLpL_apply {a b : ℝ} (u : H2Interval a b) :
    h2FirstDerivLpL a b u = h2FirstDerivLp u := by
  change TauCeti.W1p.gradientL (TauCeti.Wkp.lowerOrderL 1 u) = h2FirstDerivLp u
  rw [TauCeti.Wkp.lowerOrderL_apply]
  exact TauCeti.W1p.gradientL_apply (TauCeti.Wkp.lowerOrder 1 u)

/-- The weak second derivative of `u ∈ H²(a, b)` as an element of `L²(a, b)`. -/
@[expose] def h2SecondDerivLp {a b : ℝ} (u : H2Interval a b) : L2Interval a b :=
  (ContinuousLinearMap.apply ℝ ℝ 1).compLp (TauCeti.Wkp.iteratedGradient 1 u)

/-- Unfolding lemma for `h2SecondDerivLp`. -/
theorem h2SecondDerivLp_def {a b : ℝ} (u : H2Interval a b) :
    h2SecondDerivLp u =
      (ContinuousLinearMap.apply ℝ ℝ 1).compLp (TauCeti.Wkp.iteratedGradient 1 u) :=
  rfl

/-- The weak second derivative as a continuous linear map `H²(a, b) →L[ℝ] L²(a, b)`. -/
@[expose] def h2SecondDerivLpL (a b : ℝ) : H2Interval a b →L[ℝ] L2Interval a b :=
  ((ContinuousLinearMap.apply ℝ ℝ 1).compLpL 2 (volume.restrict (Ioo a b))).comp
    (TauCeti.Wkp.iteratedGradientL 1)

/-- Application formula for `h2SecondDerivLpL`. -/
theorem h2SecondDerivLpL_apply {a b : ℝ} (u : H2Interval a b) :
    h2SecondDerivLpL a b u = h2SecondDerivLp u := by
  change ((ContinuousLinearMap.apply ℝ ℝ 1).compLpL 2 (volume.restrict (Ioo a b)))
      (TauCeti.Wkp.iteratedGradientL 1 u) = h2SecondDerivLp u
  rw [TauCeti.Wkp.iteratedGradientL_apply]
  rfl

/-- The weak first derivative of `u ∈ H²(a, b)` has weak line derivative `h2SecondDerivLp u` on
`(a, b)`. -/
theorem hasWeakLineDerivOn_h2FirstDerivLp {a b : ℝ} (u : H2Interval a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (h2FirstDerivLp u) (h2SecondDerivLp u) 1 := by
  have h := TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u
  refine h.congr_ae_deriv ?_
  have hae := ((ContinuousLinearMap.apply ℝ ℝ 1).coeFn_compLp
    (TauCeti.Wkp.iteratedGradient 1 u))
  filter_upwards [hae] with x hx
  exact hx.symm

/-- Existence and uniqueness of the `H¹(a, b)` element representing the first weak derivative of
`u ∈ H²(a, b)`. -/
private theorem existsUnique_h2FirstDerivW1p {a b : ℝ} (u : H2Interval a b) :
    ∃! w : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w = h2FirstDerivLp u ∧
      TauCeti.W1p.gradient w = h2SecondDerivLp u := by
  obtain ⟨d, hd⟩ := TauCeti.Wkp.exists_value_one_ae_eq_of_forall_hasWeakLineDerivOn
    (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (Lp.memLp (h2FirstDerivLp u))
    (fun c x => c * h2SecondDerivLp u x)
    (fun c => (Lp.memLp (h2SecondDerivLp u)).const_mul c)
    (fun c => by
      have h1 := (hasWeakLineDerivOn_h2FirstDerivLp u).smul_direction c
      rw [smul_eq_mul, mul_one] at h1
      exact h1)
  have hd_val : TauCeti.W1p.value d = h2FirstDerivLp u := by
    apply Lp.ext
    simpa [TauCeti.Wkp.value_one] using hd
  have hd_grad : TauCeti.W1p.gradient d = h2SecondDerivLp u := by
    apply Lp.ext
    have h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (TauCeti.W1p.value d) (TauCeti.W1p.gradient d) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (1 : ℝ)
    rw [hd_val] at h1
    exact h1.ae_eq (hasWeakLineDerivOn_h2FirstDerivLp u)
  refine ⟨d, ⟨hd_val, hd_grad⟩, ?_⟩
  rintro w' ⟨hw'_val, _⟩
  apply TauCeti.W1p.ext_value
  rw [hw'_val, hd_val]

/-- The first weak derivative of `u ∈ H²(a, b)` as an element of `H¹(a, b)`. -/
def h2FirstDerivW1p {a b : ℝ} (u : H2Interval a b) :
    TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  Classical.choose (existsUnique_h2FirstDerivW1p u)

/-- The `L²(a, b)` value of `h2FirstDerivW1p u` equals `h2FirstDerivLp u`. -/
theorem h2FirstDerivW1p_value {a b : ℝ} (u : H2Interval a b) :
    TauCeti.W1p.value (h2FirstDerivW1p u) = h2FirstDerivLp u :=
  (Classical.choose_spec (existsUnique_h2FirstDerivW1p u)).1.1

/-- The weak gradient of `h2FirstDerivW1p u` equals `h2SecondDerivLp u`. -/
theorem h2FirstDerivW1p_gradient {a b : ℝ} (u : H2Interval a b) :
    TauCeti.W1p.gradient (h2FirstDerivW1p u) = h2SecondDerivLp u :=
  (Classical.choose_spec (existsUnique_h2FirstDerivW1p u)).1.2

/-- The first weak derivative map `H²(a, b) →L[ℝ] H¹(a, b)`. -/
def h2FirstDerivW1pL (a b : ℝ) :
    H2Interval a b →L[ℝ] TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
  refine LinearMap.mkContinuous
    { toFun := h2FirstDerivW1p
      map_add' := fun u v => by
        apply TauCeti.W1p.ext_value
        rw [← TauCeti.W1p.valueL_apply (h2FirstDerivW1p u + h2FirstDerivW1p v),
          map_add TauCeti.W1p.valueL (h2FirstDerivW1p u) (h2FirstDerivW1p v),
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
          h2FirstDerivW1p_value, h2FirstDerivW1p_value, h2FirstDerivW1p_value,
          ← h2FirstDerivLpL_apply, map_add (h2FirstDerivLpL a b),
          h2FirstDerivLpL_apply, h2FirstDerivLpL_apply]
      map_smul' := fun c u => by
        apply TauCeti.W1p.ext_value
        rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply (c • h2FirstDerivW1p u),
          map_smul TauCeti.W1p.valueL c (h2FirstDerivW1p u),
          TauCeti.W1p.valueL_apply, h2FirstDerivW1p_value, h2FirstDerivW1p_value,
          ← h2FirstDerivLpL_apply, map_smul (h2FirstDerivLpL a b), h2FirstDerivLpL_apply] }
    (‖h2FirstDerivLpL a b‖ + ‖h2SecondDerivLpL a b‖) fun u => ?_
  have h1 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (h2FirstDerivW1p u)
  rw [h2FirstDerivW1p_value, h2FirstDerivW1p_gradient] at h1
  have h2 : ‖h2FirstDerivLp u‖ ≤ ‖h2FirstDerivLpL a b‖ * ‖u‖ := by
    rw [← h2FirstDerivLpL_apply]
    exact (h2FirstDerivLpL a b).le_opNorm u
  have h3 : ‖h2SecondDerivLp u‖ ≤ ‖h2SecondDerivLpL a b‖ * ‖u‖ := by
    rw [← h2SecondDerivLpL_apply]
    exact (h2SecondDerivLpL a b).le_opNorm u
  calc ‖h2FirstDerivW1p u‖
      ≤ ‖h2FirstDerivLp u‖ + ‖h2SecondDerivLp u‖ := h1
    _ ≤ ‖h2FirstDerivLpL a b‖ * ‖u‖ + ‖h2SecondDerivLpL a b‖ * ‖u‖ := add_le_add h2 h3
    _ = (‖h2FirstDerivLpL a b‖ + ‖h2SecondDerivLpL a b‖) * ‖u‖ := by ring

/-- Application formula for `h2FirstDerivW1pL`. -/
theorem h2FirstDerivW1pL_apply {a b : ℝ} (u : H2Interval a b) :
    h2FirstDerivW1pL a b u = h2FirstDerivW1p u :=
  LinearMap.mkContinuous_apply _ _ _ u

/-- The continuous representative on `[a, b]` of `u ∈ H²(a, b)` as a bounded linear map
`H²(a, b) →L[ℝ] C([a, b], ℝ)`. -/
@[expose] def h2ContinuousRepL {a b : ℝ} (hab : a < b) :
    H2Interval a b →L[ℝ] C(Icc a b, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL hab).comp (TauCeti.Wkp.lowerOrderL 1)

/-- The continuous representative on `[a, b]` of the first derivative `u'` for `u ∈ H²(a, b)` as
a bounded linear map `H²(a, b) →L[ℝ] C([a, b], ℝ)`. -/
@[expose] def h2DerivContinuousRepL {a b : ℝ} (hab : a < b) :
    H2Interval a b →L[ℝ] C(Icc a b, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL hab).comp (h2FirstDerivW1pL a b)

/-- Pointwise evaluation of the continuous representative of `u ∈ H²(a, b)` at `x ∈ [a, b]`. -/
@[expose] def h2Eval {a b : ℝ} (hab : a < b) (u : H2Interval a b) (x : Icc a b) : ℝ :=
  h2ContinuousRepL hab u x

/-- Pointwise evaluation of the continuous representative of `u'` for `u ∈ H²(a, b)` at
`x ∈ [a, b]`. -/
@[expose] def h2DerivEval {a b : ℝ} (hab : a < b) (u : H2Interval a b) (x : Icc a b) : ℝ :=
  h2DerivContinuousRepL hab u x

/-- Unfolding lemma for `h2Eval`. -/
theorem h2Eval_def {a b : ℝ} (hab : a < b) (u : H2Interval a b) (x : Icc a b) :
    h2Eval hab u x = h2ContinuousRepL hab u x :=
  rfl

/-- Unfolding lemma for `h2DerivEval`. -/
theorem h2DerivEval_def {a b : ℝ} (hab : a < b) (u : H2Interval a b) (x : Icc a b) :
    h2DerivEval hab u x = h2DerivContinuousRepL hab u x :=
  rfl

/-- Characterization of `h2Eval` via `TauCeti.W1p.intervalRepresentativeL`. -/
theorem h2Eval_eq_intervalRepresentative {a b : ℝ} (hab : a < b) (u : H2Interval a b)
    (x : Icc a b) :
    h2Eval hab u x = TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 u) x := by
  change TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrderL 1 u) x = _
  rw [TauCeti.Wkp.lowerOrderL_apply]

/-- Characterization of `h2DerivEval` via `TauCeti.W1p.intervalRepresentativeL`. -/
theorem h2DerivEval_eq_intervalRepresentative {a b : ℝ} (hab : a < b) (u : H2Interval a b)
    (x : Icc a b) :
    h2DerivEval hab u x = TauCeti.W1p.intervalRepresentativeL hab (h2FirstDerivW1p u) x := by
  change TauCeti.W1p.intervalRepresentativeL hab (h2FirstDerivW1pL a b u) x = _
  rw [h2FirstDerivW1pL_apply]

/-- Additivity of pointwise evaluation `h2Eval`. -/
theorem h2Eval_add {a b : ℝ} (hab : a < b) (u v : H2Interval a b) (x : Icc a b) :
    h2Eval hab (u + v) x = h2Eval hab u x + h2Eval hab v x := by
  simp [h2Eval]

/-- Scalar homogeneity of pointwise evaluation `h2Eval`. -/
theorem h2Eval_smul {a b : ℝ} (hab : a < b) (c : ℝ) (u : H2Interval a b) (x : Icc a b) :
    h2Eval hab (c • u) x = c * h2Eval hab u x := by
  simp [h2Eval]

/-- Additivity of pointwise derivative evaluation `h2DerivEval`. -/
theorem h2DerivEval_add {a b : ℝ} (hab : a < b) (u v : H2Interval a b) (x : Icc a b) :
    h2DerivEval hab (u + v) x = h2DerivEval hab u x + h2DerivEval hab v x := by
  simp [h2DerivEval]

/-- Scalar homogeneity of pointwise derivative evaluation `h2DerivEval`. -/
theorem h2DerivEval_smul {a b : ℝ} (hab : a < b) (c : ℝ) (u : H2Interval a b) (x : Icc a b) :
    h2DerivEval hab (c • u) x = c * h2DerivEval hab u x := by
  simp [h2DerivEval]

/-- A linear operator `-A` on `L²(a, b)` (`a < b`) is a regular Sturm--Liouville operator if:
(i) `D(A)` consists of all `ξ ∈ H²(a, b)` satisfying separated Robin boundary conditions
`α_a ξ(a) + β_a ξ'(a) = 0` and `α_b ξ(b) + β_b ξ'(b) = 0` with `(α_a, β_a) ≠ 0` and
`(α_b, β_b) ≠ 0`;
(ii) for every `ξ ∈ D(A)`, `-A ξ = (1 / ρ(x)) * (d/dx (-p(x) dξ/dx) + q(x) ξ(x))` a.e. on
`(a, b)`, where `q, ρ` are continuous on `[a, b]`, `p` is `C¹` on `[a, b]`, and `ρ > 0`, `p > 0`
on `[a, b]`. -/
@[expose] def IsSturmLiouvilleOperator {a b : ℝ} (hab : a < b)
    (A : L2Interval a b →ₗ.[ℝ] L2Interval a b) : Prop :=
  ∃ (α_a β_a α_b β_b : ℝ) (p q ρ : ℝ → ℝ),
    (α_a ≠ 0 ∨ β_a ≠ 0) ∧
    (α_b ≠ 0 ∨ β_b ≠ 0) ∧
    ContinuousOn q (Icc a b) ∧
    ContinuousOn ρ (Icc a b) ∧
    ContDiffOn ℝ 1 p (Icc a b) ∧
    (∀ x ∈ Icc a b, 0 < ρ x) ∧
    (∀ x ∈ Icc a b, 0 < p x) ∧
    (∀ f : L2Interval a b,
      f ∈ A.domain ↔ ∃ u : H2Interval a b,
        h2Value u = f ∧
        α_a * h2Eval hab u ⟨a, left_mem_Icc.2 hab.le⟩ +
          β_a * h2DerivEval hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        α_b * h2Eval hab u ⟨b, right_mem_Icc.2 hab.le⟩ +
          β_b * h2DerivEval hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) ∧
    (∀ (f : L2Interval a b) (hf : f ∈ A.domain) (u : H2Interval a b),
      h2Value u = f →
      (fun x => -(A ⟨f, hf⟩ x)) =ᵐ[volume.restrict (Ioo a b)]
        fun x => (1 / ρ x) * (-(deriv p x * h2FirstDerivLp u x + p x * h2SecondDerivLp u x) +
          q x * f x))

end SobolevInterval

/-! ### Axial Dispersion Tubular Reactor Parameters and Operators -/

section ReactorParamsSection

/-- Parameters of a boundary-controlled axial dispersion tubular reactor with power-law reaction
kinetics: reactor length `l > 0`, reaction order `n > 1`, axial dispersion `D > 0`, flow velocity
`v > 0`, reaction rate `k > 0`, and boundary feedback gain `α < 1`. -/
structure ReactorParams where
  /-- Length of the tubular reactor `l > 0`. -/
  l : ℝ
  /-- Reaction order `n > 1`. -/
  n : ℝ
  /-- Axial dispersion coefficient `D > 0`. -/
  D : ℝ
  /-- Flow velocity `v > 0`. -/
  v : ℝ
  /-- Reaction rate constant `k > 0`. -/
  k : ℝ
  /-- Boundary feedback control gain `α < 1`. -/
  α : ℝ
  /-- Positivity of the reactor length `l`. -/
  hl : 0 < l
  /-- Superlinear reaction order condition `1 < n`. -/
  hn : 1 < n
  /-- Positivity of the axial dispersion coefficient `D`. -/
  hD : 0 < D
  /-- Positivity of the flow velocity `v`. -/
  hv : 0 < v
  /-- Positivity of the reaction rate constant `k`. -/
  hk : 0 < k
  /-- Sub-unit boundary feedback gain condition `α < 1`. -/
  hα : α < 1

namespace ReactorParams

/-- The auxiliary quadratic upper-barrier profile
`φ(x) = -(x - l)² + l² + 2 D l / (v (1 - α))`. -/
@[expose] def phi (p : ReactorParams) (x : ℝ) : ℝ :=
  -(x - p.l) ^ 2 + p.l ^ 2 + 2 * p.D * p.l / (p.v * (1 - p.α))

/-- Unfolding lemma for `phi`. -/
theorem phi_def (p : ReactorParams) (x : ℝ) :
    p.phi x = -(x - p.l) ^ 2 + p.l ^ 2 + 2 * p.D * p.l / (p.v * (1 - p.α)) :=
  rfl

/-- The critical feedback gain threshold `α* = 1/2 + D / (v l + 2 D)`. -/
@[expose] def alphaStar (p : ReactorParams) : ℝ :=
  1 / 2 + p.D / (p.v * p.l + 2 * p.D)

/-- Unfolding lemma for `alphaStar`. -/
theorem alphaStar_def (p : ReactorParams) :
    p.alphaStar = 1 / 2 + p.D / (p.v * p.l + 2 * p.D) :=
  rfl

/-- Parameter `γ(α) = (v / D) * (1/2 - α)` in the transformed Sturm--Liouville boundary
condition at the inlet. -/
@[expose] def gamma (p : ReactorParams) : ℝ :=
  (p.v / p.D) * (1 / 2 - p.α)

/-- Unfolding lemma for `gamma`. -/
theorem gamma_def (p : ReactorParams) :
    p.gamma = (p.v / p.D) * (1 / 2 - p.α) :=
  rfl

/-- Parameter `δ = v / (2 D) > 0` in the transformed Sturm--Liouville boundary condition at the
outlet. -/
@[expose] def delta (p : ReactorParams) : ℝ :=
  p.v / (2 * p.D)

/-- Unfolding lemma for `delta`. -/
theorem delta_def (p : ReactorParams) :
    p.delta = p.v / (2 * p.D) :=
  rfl

/-- Positivity of `δ = v / (2 D)`. -/
theorem delta_pos (p : ReactorParams) : 0 < p.delta := by
  unfold delta
  have := p.hv
  have := p.hD
  positivity

/-- The Sturm--Liouville weight function `ρ(x) = exp(-(v / D) x)` on `[0, l]`. -/
@[expose] def weightFn (p : ReactorParams) (x : ℝ) : ℝ :=
  Real.exp (-(p.v / p.D) * x)

/-- Unfolding lemma for `weightFn`. -/
theorem weightFn_def (p : ReactorParams) (x : ℝ) :
    p.weightFn x = Real.exp (-(p.v / p.D) * x) :=
  rfl

/-- Strict positivity of the weight function `ρ(x) = exp(-(v / D) x)`. -/
theorem weightFn_pos (p : ReactorParams) (x : ℝ) : 0 < p.weightFn x :=
  Real.exp_pos _

/-- Lower bound `1/2 < α*`. -/
theorem one_half_lt_alphaStar (p : ReactorParams) : 1 / 2 < p.alphaStar := by
  unfold alphaStar
  have := p.hD
  have := p.hv
  have := p.hl
  have : 0 < p.D / (p.v * p.l + 2 * p.D) := by positivity
  linarith

/-- Upper bound `α* < 1`. -/
theorem alphaStar_lt_one (p : ReactorParams) : p.alphaStar < 1 := by
  unfold alphaStar
  have hD := p.hD
  have hv := p.hv
  have hl := p.hl
  have hden : 0 < p.v * p.l + 2 * p.D := by positivity
  have hfrac : p.D / (p.v * p.l + 2 * p.D) < 1 / 2 := by
    rw [div_lt_div_iff₀ hden (by positivity)]
    nlinarith
  linarith

/-- Value of `φ` at the inlet `x = 0`. -/
@[simp]
theorem phi_zero (p : ReactorParams) :
    p.phi 0 = 2 * p.D * p.l / (p.v * (1 - p.α)) := by
  unfold phi
  ring

/-- Value of `φ` at the outlet `x = l`. -/
@[simp]
theorem phi_l (p : ReactorParams) :
    p.phi p.l = p.l ^ 2 + 2 * p.D * p.l / (p.v * (1 - p.α)) := by
  unfold phi
  ring

/-- `φ(x) > 0` for all `x ∈ [0, l]` whenever `α < 1`. -/
theorem phi_pos (p : ReactorParams) {x : ℝ} (hx : x ∈ Icc 0 p.l) :
    0 < p.phi x := by
  unfold phi
  have hl := p.hl
  have hD := p.hD
  have hv := p.hv
  have h1α : 0 < 1 - p.α := sub_pos.2 p.hα
  have hterm1 : 0 ≤ p.l ^ 2 - (x - p.l) ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hterm2 : 0 < 2 * p.D * p.l / (p.v * (1 - p.α)) := by positivity
  linarith

/-- Global upper bound `φ(x) ≤ φ(l)` for all `x ∈ ℝ`. -/
theorem phi_le_phi_l (p : ReactorParams) (x : ℝ) :
    p.phi x ≤ p.phi p.l := by
  unfold phi
  nlinarith [sq_nonneg (x - p.l)]

/-- `φ` is strictly increasing on `[0, l]`. -/
theorem phi_strictMonoOn (p : ReactorParams) :
    StrictMonoOn p.phi (Icc 0 p.l) := by
  intro x hx y hy hxy
  unfold phi
  nlinarith [hx.2, hy.2]

/-- First derivative of `φ` is `2 * (l - x)`. -/
theorem hasDerivAt_phi (p : ReactorParams) (x : ℝ) :
    HasDerivAt p.phi (2 * (p.l - x)) x := by
  have ha : HasDerivAt (fun t : ℝ => t - p.l) 1 x := (hasDerivAt_id x).sub_const p.l
  have hb : HasDerivAt (fun t : ℝ => -(t - p.l) ^ 2 + p.l ^ 2 +
      2 * p.D * p.l / (p.v * (1 - p.α))) (-(2 * (x - p.l) ^ (2 - 1) * 1)) x :=
    ((ha.pow 2).neg.add_const (p.l ^ 2)).add_const (2 * p.D * p.l / (p.v * (1 - p.α)))
  have hfn : (fun t : ℝ => -(t - p.l) ^ 2 + p.l ^ 2 +
      2 * p.D * p.l / (p.v * (1 - p.α))) = p.phi := rfl
  rw [hfn] at hb
  convert hb using 1
  ring

/-- Second derivative of `φ` is `-2`. -/
theorem hasDerivAt_phi_deriv (p : ReactorParams) (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * (p.l - t)) (-2) x := by
  have ha : HasDerivAt (fun t : ℝ => p.l - t) (-1) x := (hasDerivAt_id x).const_sub p.l
  have hb := ha.const_mul (2 : ℝ)
  have hfn : (fun t : ℝ => (2 : ℝ) * (p.l - t)) = (fun t : ℝ => 2 * (p.l - t)) := rfl
  rw [hfn] at hb
  convert hb using 1
  ring

/-- `φ` satisfies the Robin boundary condition at `x = 0`: `(D / v) φ'(0) - (1 - α) φ(0) = 0`. -/
theorem phi_bc_zero (p : ReactorParams) :
    (p.D / p.v) * (2 * (p.l - 0)) - (1 - p.α) * p.phi 0 = 0 := by
  rw [phi_zero]
  have hv : p.v ≠ 0 := p.hv.ne'
  have h1α : 1 - p.α ≠ 0 := (sub_pos.2 p.hα).ne'
  field_simp
  ring

/-- `φ` satisfies the Neumann boundary condition at `x = l`: `φ'(l) = 0`. -/
theorem phi_bc_l (p : ReactorParams) :
    2 * (p.l - p.l) = 0 := by
  ring

/-- Super-solution differential inequality for `M * φ` (`M > 0`) on `[0, l]`:
`-D (M φ)''(x) + v (M φ)'(x) + k (M φ(x))ⁿ ≥ 0`. -/
theorem mul_phi_supersol_ineq (p : ReactorParams) {M : ℝ} (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Icc 0 p.l) :
    0 ≤ -p.D * (M * (-2)) + p.v * (M * (2 * (p.l - x))) +
      p.k * (M * p.phi x) ^ p.n := by
  have hD := p.hD
  have hv := p.hv
  have hk := p.hk
  have hφ : 0 < p.phi x := p.phi_pos hx
  have h1 : 0 < -p.D * (M * (-2)) := by nlinarith
  have h2 : 0 ≤ p.v * (M * (2 * (p.l - x))) :=
    mul_nonneg hv.le (mul_nonneg hM.le (by linarith [hx.2]))
  have h3 : 0 ≤ p.k * (M * p.phi x) ^ p.n := by positivity
  linarith

/-- The domain `D(𝒜) ⊂ L²(0, l)` of the reactor linear operator, consisting of `H²(0, l)`
functions satisfying `(1 - α) ξ(0) = (D / v) ξ'(0)` and `ξ'(l) = 0`. -/
@[expose] def reactorDomain (p : ReactorParams) : Submodule ℝ (L2Interval 0 p.l) where
  carrier := { f : L2Interval 0 p.l | ∃ u : H2Interval 0 p.l,
    h2Value u = f ∧
    (1 - p.α) * h2Eval p.hl u ⟨0, left_mem_Icc.2 p.hl.le⟩ =
      (p.D / p.v) * h2DerivEval p.hl u ⟨0, left_mem_Icc.2 p.hl.le⟩ ∧
    h2DerivEval p.hl u ⟨p.l, right_mem_Icc.2 p.hl.le⟩ = 0 }
  zero_mem' := by
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [← h2ValueL_apply, map_zero]
    · simp only [h2Eval, h2DerivEval, map_zero, ContinuousMap.zero_apply, mul_zero]
    · simp only [h2DerivEval, map_zero, ContinuousMap.zero_apply]
  add_mem' := by
    rintro f g ⟨u, hu, hu0, hul⟩ ⟨w, hw, hw0, hwl⟩
    refine ⟨u + w, ?_, ?_, ?_⟩
    · rw [← h2ValueL_apply, map_add, h2ValueL_apply, h2ValueL_apply, hu, hw]
    · rw [h2Eval_add, h2DerivEval_add]
      linarith
    · rw [h2DerivEval_add]
      linarith
  smul_mem' := by
    rintro c f ⟨u, hu, hu0, hul⟩
    refine ⟨c • u, ?_, ?_, ?_⟩
    · rw [← h2ValueL_apply, map_smul, h2ValueL_apply, hu]
    · rw [h2Eval_smul, h2DerivEval_smul]
      linear_combination c * hu0
    · rw [h2DerivEval_smul, hul, mul_zero]

/-- Membership characterization for `reactorDomain`. -/
theorem mem_reactorDomain_iff (p : ReactorParams) (f : L2Interval 0 p.l) :
    f ∈ p.reactorDomain ↔ ∃ u : H2Interval 0 p.l,
      h2Value u = f ∧
      (1 - p.α) * h2Eval p.hl u ⟨0, left_mem_Icc.2 p.hl.le⟩ =
        (p.D / p.v) * h2DerivEval p.hl u ⟨0, left_mem_Icc.2 p.hl.le⟩ ∧
      h2DerivEval p.hl u ⟨p.l, right_mem_Icc.2 p.hl.le⟩ = 0 :=
  Iff.rfl

/-- Select the canonical `H²(0, l)` representative of a member of `reactorDomain`. -/
def reactorDomainRep (p : ReactorParams) (f : p.reactorDomain) : H2Interval 0 p.l :=
  Classical.choose f.2

/-- The `L²(0, l)` value of `reactorDomainRep f` equals `f.1`. -/
theorem h2Value_reactorDomainRep (p : ReactorParams) (f : p.reactorDomain) :
    h2Value (p.reactorDomainRep f) = f.1 :=
  (Classical.choose_spec f.2).1

/-- The canonical `H²(0, l)` representative satisfies the Robin boundary condition at `x = 0`. -/
theorem reactorDomainRep_bc_zero (p : ReactorParams) (f : p.reactorDomain) :
    (1 - p.α) * h2Eval p.hl (p.reactorDomainRep f) ⟨0, left_mem_Icc.2 p.hl.le⟩ =
      (p.D / p.v) * h2DerivEval p.hl (p.reactorDomainRep f) ⟨0, left_mem_Icc.2 p.hl.le⟩ :=
  (Classical.choose_spec f.2).2.1

/-- The canonical `H²(0, l)` representative satisfies the Neumann boundary condition at `x = l`. -/
theorem reactorDomainRep_bc_l (p : ReactorParams) (f : p.reactorDomain) :
    h2DerivEval p.hl (p.reactorDomainRep f) ⟨p.l, right_mem_Icc.2 p.hl.le⟩ = 0 :=
  (Classical.choose_spec f.2).2.2

/-- Any `H²(0, l)` element with `L²(0, l)` value `f.1` coincides with `reactorDomainRep f`. -/
theorem reactorDomainRep_eq_of_h2Value (p : ReactorParams) (f : p.reactorDomain)
    {u : H2Interval 0 p.l} (hu : h2Value u = f.1) :
    p.reactorDomainRep f = u :=
  h2Value_injective ((p.h2Value_reactorDomainRep f).trans hu.symm)

/-- The linear convection-diffusion operator `𝒜 : D(𝒜) → L²(0, l)`,
`𝒜 ξ = D ξ'' - v ξ'`. -/
@[expose] def reactorOp (p : ReactorParams) : L2Interval 0 p.l →ₗ.[ℝ] L2Interval 0 p.l where
  domain := p.reactorDomain
  toFun :=
    { toFun := fun f =>
        p.D • h2SecondDerivLp (p.reactorDomainRep f) - p.v • h2FirstDerivLp (p.reactorDomainRep f)
      map_add' := fun f g => by
        have hrep : p.reactorDomainRep (f + g) =
            p.reactorDomainRep f + p.reactorDomainRep g := by
          apply p.reactorDomainRep_eq_of_h2Value
          rw [← h2ValueL_apply, map_add, h2ValueL_apply, h2ValueL_apply,
            p.h2Value_reactorDomainRep, p.h2Value_reactorDomainRep, Submodule.coe_add]
        rw [hrep]
        simp only [← h2SecondDerivLpL_apply, ← h2FirstDerivLpL_apply, map_add, smul_add]
        abel
      map_smul' := fun c f => by
        have hrep : p.reactorDomainRep (c • f) = c • p.reactorDomainRep f := by
          apply p.reactorDomainRep_eq_of_h2Value
          rw [← h2ValueL_apply, map_smul, h2ValueL_apply,
            p.h2Value_reactorDomainRep, Submodule.coe_smul]
        rw [hrep]
        simp only [← h2SecondDerivLpL_apply, ← h2FirstDerivLpL_apply, map_smul,
          RingHom.id_apply, smul_sub, smul_comm c] }

/-- Action of `reactorOp` in terms of any `H²(0, l)` representative `u`. -/
theorem reactorOp_apply_of_h2Value (p : ReactorParams) (f : p.reactorDomain)
    {u : H2Interval 0 p.l} (hu : h2Value u = f.1) :
    p.reactorOp f = p.D • h2SecondDerivLp u - p.v • h2FirstDerivLp u := by
  change p.D • h2SecondDerivLp (p.reactorDomainRep f) -
      p.v • h2FirstDerivLp (p.reactorDomainRep f) = _
  rw [p.reactorDomainRep_eq_of_h2Value f hu]

/-- The Sturm--Liouville weighted inner product
`⟪f, g⟫_ρ = ∫₀ˡ f(x) g(x) exp(-(v / D) x) dx` on `L²(0, l)`. -/
@[expose] def weightedInner (p : ReactorParams) (f g : L2Interval 0 p.l) : ℝ :=
  ∫ x in (0 : ℝ)..p.l, f x * g x * p.weightFn x

/-- Unfolding lemma for `weightedInner`. -/
theorem weightedInner_def (p : ReactorParams) (f g : L2Interval 0 p.l) :
    p.weightedInner f g = ∫ x in (0 : ℝ)..p.l, f x * g x * p.weightFn x :=
  rfl

/-- The Sturm--Liouville weighted norm `‖f‖_ρ = √⟪f, f⟫_ρ` on `L²(0, l)`. -/
@[expose] def weightedNorm (p : ReactorParams) (f : L2Interval 0 p.l) : ℝ :=
  Real.sqrt (p.weightedInner f f)

/-- Unfolding lemma for `weightedNorm`. -/
theorem weightedNorm_def (p : ReactorParams) (f : L2Interval 0 p.l) :
    p.weightedNorm f = Real.sqrt (p.weightedInner f f) :=
  rfl

/-- The invariant corridor `X₀^M = { ξ ∈ L²(0, l) | 0 ≤ ξ(x) + C̄(x) ≤ M φ(x) a.e. }`
around a reference steady-state profile `C_bar : L²(0, l)`. -/
@[expose] def invariantSet (p : ReactorParams) (C_bar : L2Interval 0 p.l) (M : ℝ) :
    Set (L2Interval 0 p.l) :=
  { ξ : L2Interval 0 p.l | ∀ᵐ x ∂volume.restrict (Ioo 0 p.l),
      0 ≤ ξ x + C_bar x ∧ ξ x + C_bar x ≤ M * p.phi x }

/-- Membership characterization for `invariantSet`. -/
theorem mem_invariantSet_iff (p : ReactorParams) (C_bar : L2Interval 0 p.l)
    (M : ℝ) (ξ : L2Interval 0 p.l) :
    ξ ∈ p.invariantSet C_bar M ↔
      ∀ᵐ x ∂volume.restrict (Ioo 0 p.l),
        0 ≤ ξ x + C_bar x ∧ ξ x + C_bar x ≤ M * p.phi x :=
  Iff.rfl

/-- `0 ∈ X₀^M` whenever `0 ≤ C̄(x) ≤ M φ(x)` a.e. in `(0, l)`. -/
theorem zero_mem_invariantSet (p : ReactorParams) {C_bar : L2Interval 0 p.l} {M : ℝ}
    (hC : ∀ᵐ x ∂volume.restrict (Ioo 0 p.l), 0 ≤ C_bar x ∧ C_bar x ≤ M * p.phi x) :
    (0 : L2Interval 0 p.l) ∈ p.invariantSet C_bar M := by
  rw [mem_invariantSet_iff]
  have hz : ((0 : L2Interval 0 p.l) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 p.l)] 0 :=
    Lp.coeFn_zero _ _ _
  filter_upwards [hz, hC] with x hx hCx
  rw [hx, Pi.zero_apply, zero_add]
  exact hCx

private theorem reactionNonlinearity_memLp (p : ReactorParams) (C_bar : L2Interval 0 p.l) (M : ℝ)
    (ξ : L2Interval 0 p.l) :
    MeasureTheory.MemLp
      (fun x => p.k * (max 0 (min (C_bar x) (M * p.phi p.l))) ^ p.n -
        p.k * (max 0 (min (ξ x + C_bar x) (M * p.phi p.l))) ^ p.n)
      2 (volume.restrict (Ioo 0 p.l)) := by
  have hbound : ∀ x : ℝ,
      ‖p.k * (max 0 (min (C_bar x) (M * p.phi p.l))) ^ p.n -
        p.k * (max 0 (min (ξ x + C_bar x) (M * p.phi p.l))) ^ p.n‖ ≤
      2 * p.k * (max 0 (M * p.phi p.l)) ^ p.n := by
    intro x
    rw [Real.norm_eq_abs]
    have hk : 0 < p.k := p.hk
    have hn : 0 ≤ p.n := by linarith [p.hn]
    have h1a : 0 ≤ max 0 (min (C_bar x) (M * p.phi p.l)) := le_max_left _ _
    have h1b : max 0 (min (C_bar x) (M * p.phi p.l)) ≤ max 0 (M * p.phi p.l) :=
      max_le_max_left 0 (min_le_right _ _)
    have h2a : 0 ≤ max 0 (min (ξ x + C_bar x) (M * p.phi p.l)) := le_max_left _ _
    have h2b : max 0 (min (ξ x + C_bar x) (M * p.phi p.l)) ≤ max 0 (M * p.phi p.l) :=
      max_le_max_left 0 (min_le_right _ _)
    have hp1 : 0 ≤ p.k * (max 0 (min (C_bar x) (M * p.phi p.l))) ^ p.n := by positivity
    have hp2 : 0 ≤ p.k * (max 0 (min (ξ x + C_bar x) (M * p.phi p.l))) ^ p.n := by positivity
    have hp1_le : p.k * (max 0 (min (C_bar x) (M * p.phi p.l))) ^ p.n ≤
        p.k * (max 0 (M * p.phi p.l)) ^ p.n :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1a h1b hn) hk.le
    have hp2_le : p.k * (max 0 (min (ξ x + C_bar x) (M * p.phi p.l))) ^ p.n ≤
        p.k * (max 0 (M * p.phi p.l)) ^ p.n :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2a h2b hn) hk.le
    rw [abs_le]
    constructor <;> linarith
  have hm1 : AEStronglyMeasurable (fun x : ℝ =>
      p.k * (max 0 (min (C_bar x) (M * p.phi p.l))) ^ p.n -
      p.k * (max 0 (min (ξ x + C_bar x) (M * p.phi p.l))) ^ p.n)
      (volume.restrict (Ioo 0 p.l)) := by
    have hCb : AEStronglyMeasurable (C_bar : ℝ → ℝ) (volume.restrict (Ioo 0 p.l)) :=
      Lp.aestronglyMeasurable C_bar
    have hξ : AEStronglyMeasurable (ξ : ℝ → ℝ) (volume.restrict (Ioo 0 p.l)) :=
      Lp.aestronglyMeasurable ξ
    fun_prop
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 p.l)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 p.l
  exact MeasureTheory.MemLp.of_bound hm1
    (2 * p.k * (max 0 (M * p.phi p.l)) ^ p.n) (Eventually.of_forall hbound)

/-- The truncated power-law reaction operator in deviation coordinates:
`r(ξ)(x) = k (max(0, min(C̄(x), M φ(l))))ⁿ - k (max(0, min(ξ(x) + C̄(x), M φ(l))))ⁿ` in `L²(0, l)`
(agreeing a.e. with `k C̄(x)ⁿ - k (ξ(x) + C̄(x))ⁿ` for all `ξ ∈ X₀^M`). -/
def reactionNonlinearity (p : ReactorParams) (C_bar : L2Interval 0 p.l) (M : ℝ)
    (ξ : L2Interval 0 p.l) : L2Interval 0 p.l :=
  MeasureTheory.MemLp.toLp _ (reactionNonlinearity_memLp p C_bar M ξ)

/-- On `X₀^M`, `reactionNonlinearity` agrees a.e. with `k C̄(x)ⁿ - k (ξ(x) + C̄(x))ⁿ`. -/
theorem reactionNonlinearity_ae_eq (p : ReactorParams) {C_bar : L2Interval 0 p.l} {M : ℝ}
    (hC : ∀ᵐ x ∂volume.restrict (Ioo 0 p.l), 0 ≤ C_bar x ∧ C_bar x ≤ M * p.phi x)
    {ξ : L2Interval 0 p.l} (hξ : ξ ∈ p.invariantSet C_bar M) :
    (p.reactionNonlinearity C_bar M ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 p.l)]
      fun x => p.k * (C_bar x) ^ p.n - p.k * (ξ x + C_bar x) ^ p.n := by
  rw [reactionNonlinearity]
  have hae := MeasureTheory.MemLp.coeFn_toLp (reactionNonlinearity_memLp p C_bar M ξ)
  filter_upwards [hae, hC, hξ, ae_restrict_mem measurableSet_Ioo] with x hx hCx hξx hxI
  rw [hx]
  have hφ_le : p.phi x ≤ p.phi p.l := p.phi_le_phi_l x
  by_cases hM : 0 ≤ M
  · have hC_top : C_bar x ≤ M * p.phi p.l :=
      hCx.2.trans (mul_le_mul_of_nonneg_left hφ_le hM)
    have hξ_top : ξ x + C_bar x ≤ M * p.phi p.l :=
      hξx.2.trans (mul_le_mul_of_nonneg_left hφ_le hM)
    rw [min_eq_left hC_top, max_eq_right hCx.1, min_eq_left hξ_top, max_eq_right hξx.1]
  · push Not at hM
    have hφ_pos := p.phi_pos (Ioo_subset_Icc_self hxI)
    have : M * p.phi x < 0 := mul_neg_of_neg_of_pos hM hφ_pos
    linarith [hCx.1, hCx.2]

/-- The reaction nonlinearity vanishes at zero: `r(0) = 0`. -/
@[simp]
theorem reactionNonlinearity_zero (p : ReactorParams) (C_bar : L2Interval 0 p.l) (M : ℝ) :
    p.reactionNonlinearity C_bar M 0 = 0 := by
  rw [reactionNonlinearity]
  apply Lp.ext
  have hae := MeasureTheory.MemLp.coeFn_toLp (reactionNonlinearity_memLp p C_bar M 0)
  have hz : ((0 : L2Interval 0 p.l) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 p.l)] 0 :=
    Lp.coeFn_zero _ _ _
  filter_upwards [hae, hz] with x hx hzx
  rw [hx, hzx, Pi.zero_apply, zero_add, sub_self]

/-- The Lipschitz constant `L(M) = k n (M (l² v (1 - α) + 2 D l) / (v (1 - α)))^(n - 1)` for
the reaction nonlinearity on `X₀^M`. -/
@[expose] def lipschitzConst (p : ReactorParams) (M : ℝ) : ℝ :=
  p.k * p.n *
    (M * ((p.l ^ 2 * p.v * (1 - p.α) + 2 * p.D * p.l) / (p.v * (1 - p.α)))) ^ (p.n - 1)

/-- Unfolding lemma for `lipschitzConst`. -/
theorem lipschitzConst_def (p : ReactorParams) (M : ℝ) :
    p.lipschitzConst M =
      p.k * p.n *
        (M * ((p.l ^ 2 * p.v * (1 - p.α) + 2 * p.D * p.l) / (p.v * (1 - p.α)))) ^ (p.n - 1) :=
  rfl

/-- Fraction form of the outlet barrier value:
`φ(l) = (l² v (1 - α) + 2 D l) / (v (1 - α))`. -/
theorem phi_l_eq_fraction (p : ReactorParams) :
    p.phi p.l = (p.l ^ 2 * p.v * (1 - p.α) + 2 * p.D * p.l) / (p.v * (1 - p.α)) := by
  rw [phi_l]
  have hv : p.v ≠ 0 := p.hv.ne'
  have h1α : 1 - p.α ≠ 0 := (sub_pos.2 p.hα).ne'
  field_simp

/-- Expressing `lipschitzConst` in terms of `φ(l)`: `L(M) = k n (M φ(l))^(n - 1)`. -/
theorem lipschitzConst_eq_phi_l (p : ReactorParams) (M : ℝ) :
    p.lipschitzConst M = p.k * p.n * (M * p.phi p.l) ^ (p.n - 1) := by
  rw [lipschitzConst_def, phi_l_eq_fraction]

end ReactorParams

end ReactorParamsSection

end ParabolicReactor

end
