module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Gâteaux Differentiability, Mean-Value Bounds, and Fréchet Upgrade Criteria

This module develops Gâteaux derivatives (`HasGateauxDerivWithinAt`, `HasGateauxDerivAt`,
`GateauxDifferentiableWithinAt`, `GateauxDifferentiableAt`, `gateauxDerivWithin`, `gateauxDeriv`)
for maps `f : E → F` from a seminormed space `E` into a normed space `F` over a nontrivially normed
field `𝕜`, requiring `HasLineDerivAt 𝕜 f (f' v) x v` (or `HasLineDerivWithinAt 𝕜 f (f' v) s x v`)
along every direction `v : E` for a continuous linear map `f' : E →L[𝕜] F`.

We prove Fréchet-to-Gâteaux compatibility, algebraic and continuous-linear functoriality, Fermat's
extremum rule, directional and operator-norm Gâteaux mean-value inequalities on convex sets,
zero-derivative constancy, first-order characterizations of `ConvexOn` via supporting hyperplanes
and gradient monotonicity, the $C^1$ Gâteaux-to-strict-Fréchet upgrade, Severi's finite-dimensional
Lipschitz Gâteaux-to-Fréchet upgrade, and separating planar counterexamples on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `HasGateauxDerivWithinAt`, `HasGateauxDerivAt`, `GateauxDifferentiableWithinAt`,
  `GateauxDifferentiableAt`, `gateauxDerivWithin`, `gateauxDeriv`: Gâteaux differentiability
  predicates and totalized continuous linear derivative operators.
* `HasFDerivWithinAt.hasGateauxDerivWithinAt`, `HasFDerivAt.hasGateauxDerivAt`,
  `DifferentiableAt.gateauxDeriv_eq_fderiv`: bridges from Fréchet to Gâteaux differentiability.
* `ContinuousLinearMap.comp_hasGateauxDerivAt`, `HasGateauxDerivAt.comp_continuousLinearMap`:
  post-composition and pre-composition with continuous linear maps.
* `IsLocalMin.hasGateauxDerivAt_eq_zero`, `IsLocalMax.hasGateauxDerivAt_eq_zero`,
  `IsLocalExtr.hasGateauxDerivAt_eq_zero`, `IsLocalExtr.gateauxDeriv_eq_zero`: Fermat's stationary
  point theorem for Gâteaux derivatives.
* `Convex.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_apply_le`,
  `Convex.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_sub_le`,
  `Convex.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le`,
  `Convex.is_const_of_hasGateauxDerivWithinAt_eq_zero`: Gâteaux mean-value inequalities and
  constancy on convex sets.
* `Convex.convexOn_iff_forall_hasGateauxDerivWithinAt_le`,
  `Convex.convexOn_iff_forall_hasGateauxDerivWithinAt_monotone`: first-order Gâteaux
  characterizations of convex functions.
* `hasStrictFDerivAt_of_hasGateauxDerivAt_of_continuousAt`,
  `hasFDerivAt_of_hasGateauxDerivAt_of_continuousAt`: $C^1$ Gâteaux-to-strict-Fréchet upgrade.
* `LipschitzOnWith.hasFDerivAt_of_hasGateauxDerivAt`: Severi's finite-dimensional Lipschitz
  Gâteaux-to-Fréchet upgrade.
* `planarHomogeneousCusp`, `planarParabolicRidge`,
  `exists_gateauxDifferentiableAt_and_ne_zero`,
  `exists_continuousAt_gateauxDifferentiableAt_and_not_differentiableAt`: separating planar
  counterexamples and `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter Asymptotics Set Metric ContinuousLinearMap
open scoped Topology NNReal

/-! ### Definitions and basic definitional boundary API -/

section Definitions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `f : E → F` has Gâteaux derivative `f' : E →L[𝕜] F` within `s` at `x` if `f` admits the
directional derivative `f' v` within `s` at `x` along every direction `v : E`. -/
def HasGateauxDerivWithinAt (f : E → F) (f' : E →L[𝕜] F) (s : Set E) (x : E) : Prop :=
  ∀ v : E, HasLineDerivWithinAt 𝕜 f (f' v) s x v

/-- `f : E → F` has Gâteaux derivative `f' : E →L[𝕜] F` at `x` if `f` admits the directional
derivative `f' v` at `x` along every direction `v : E`. -/
def HasGateauxDerivAt (f : E → F) (f' : E →L[𝕜] F) (x : E) : Prop :=
  ∀ v : E, HasLineDerivAt 𝕜 f (f' v) x v

variable (𝕜) in
/-- `f : E → F` is Gâteaux differentiable within `s` at `x` over `𝕜` if it admits some continuous
linear Gâteaux derivative `f' : E →L[𝕜] F` within `s` at `x`. -/
def GateauxDifferentiableWithinAt (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ f' : E →L[𝕜] F, HasGateauxDerivWithinAt f f' s x

variable (𝕜) in
/-- `f : E → F` is Gâteaux differentiable at `x` over `𝕜` if it admits some continuous linear
Gâteaux derivative `f' : E →L[𝕜] F` at `x`. -/
def GateauxDifferentiableAt (f : E → F) (x : E) : Prop :=
  ∃ f' : E →L[𝕜] F, HasGateauxDerivAt f f' x

variable (𝕜) in
/-- Selected Gâteaux derivative of `f` within `s` at `x` over `𝕜`, returning `0` when `f` is not
Gâteaux differentiable within `s` at `x`. -/
noncomputable def gateauxDerivWithin (f : E → F) (s : Set E) (x : E) : E →L[𝕜] F := by
  classical exact if h : GateauxDifferentiableWithinAt 𝕜 f s x then h.choose else 0

variable (𝕜) in
/-- Selected Gâteaux derivative of `f` at `x` over `𝕜`, returning `0` when `f` is not Gâteaux
differentiable at `x`. -/
noncomputable def gateauxDeriv (f : E → F) (x : E) : E →L[𝕜] F := by
  classical exact if h : GateauxDifferentiableAt 𝕜 f x then h.choose else 0

variable {f : E → F} {f' f₀' f₁' : E →L[𝕜] F} {s : Set E} {x : E}

/-- Characterization of `HasGateauxDerivWithinAt` via `HasLineDerivWithinAt` along all directions.
-/
@[simp, grind =]
theorem hasGateauxDerivWithinAt_iff :
    HasGateauxDerivWithinAt f f' s x ↔ ∀ v : E, HasLineDerivWithinAt 𝕜 f (f' v) s x v := Iff.rfl

/-- Characterization of `HasGateauxDerivAt` via `HasLineDerivAt` along all directions. -/
@[simp, grind =]
theorem hasGateauxDerivAt_iff :
    HasGateauxDerivAt f f' x ↔ ∀ v : E, HasLineDerivAt 𝕜 f (f' v) x v := Iff.rfl

/-- Characterization of `GateauxDifferentiableWithinAt` as existence of a continuous linear
Gâteaux derivative within `s` at `x`. -/
@[simp, grind =]
theorem gateauxDifferentiableWithinAt_iff :
    GateauxDifferentiableWithinAt 𝕜 f s x ↔ ∃ f' : E →L[𝕜] F, HasGateauxDerivWithinAt f f' s x :=
  Iff.rfl

/-- Characterization of `GateauxDifferentiableAt` as existence of a continuous linear Gâteaux
derivative at `x`. -/
@[simp, grind =]
theorem gateauxDifferentiableAt_iff :
    GateauxDifferentiableAt 𝕜 f x ↔ ∃ f' : E →L[𝕜] F, HasGateauxDerivAt f f' x := Iff.rfl

/-- Definitional unfolding of `gateauxDerivWithin`. -/
theorem gateauxDerivWithin_def (f : E → F) (s : Set E) (x : E) :
    gateauxDerivWithin 𝕜 f s x =
      by classical exact if h : GateauxDifferentiableWithinAt 𝕜 f s x then h.choose else 0 := rfl

/-- Definitional unfolding of `gateauxDeriv`. -/
theorem gateauxDeriv_def (f : E → F) (x : E) :
    gateauxDeriv 𝕜 f x =
      by classical exact if h : GateauxDifferentiableAt 𝕜 f x then h.choose else 0 := rfl

/-- `HasGateauxDerivWithinAt` within `Set.univ` is equivalent to `HasGateauxDerivAt`. -/
@[simp high]
theorem hasGateauxDerivWithinAt_univ :
    HasGateauxDerivWithinAt f f' univ x ↔ HasGateauxDerivAt f f' x := by
  simp [hasGateauxDerivWithinAt_iff, hasGateauxDerivAt_iff]

/-- `GateauxDifferentiableWithinAt` within `Set.univ` is equivalent to `GateauxDifferentiableAt`. -/
@[simp high]
theorem gateauxDifferentiableWithinAt_univ :
    GateauxDifferentiableWithinAt 𝕜 f univ x ↔ GateauxDifferentiableAt 𝕜 f x := by
  simp [gateauxDifferentiableWithinAt_iff, gateauxDifferentiableAt_iff]

/-- Every Gâteaux derivative within `s` witnesses `GateauxDifferentiableWithinAt`. -/
theorem HasGateauxDerivWithinAt.gateauxDifferentiableWithinAt
    (hf : HasGateauxDerivWithinAt f f' s x) : GateauxDifferentiableWithinAt 𝕜 f s x := ⟨f', hf⟩

/-- Every Gâteaux derivative at `x` witnesses `GateauxDifferentiableAt`. -/
theorem HasGateauxDerivAt.gateauxDifferentiableAt (hf : HasGateauxDerivAt f f' x) :
    GateauxDifferentiableAt 𝕜 f x := ⟨f', hf⟩

/-- A Gâteaux derivative at `x` restricts to any subset `s`. -/
theorem HasGateauxDerivAt.hasGateauxDerivWithinAt (hf : HasGateauxDerivAt f f' x) (s : Set E) :
    HasGateauxDerivWithinAt f f' s x := fun v ↦ (hf v).hasLineDerivWithinAt s

/-- Uniqueness of the Gâteaux derivative at `x`: two continuous linear maps that both serve as
Gâteaux derivatives of `f` at `x` are equal. -/
theorem HasGateauxDerivAt.unique (h₀ : HasGateauxDerivAt f f₀' x)
    (h₁ : HasGateauxDerivAt f f₁' x) : f₀' = f₁' := by
  ext v; exact (h₀ v).unique (h₁ v)

/-- If `f` is Gâteaux differentiable within `s` at `x`, then `gateauxDerivWithin 𝕜 f s x` is a
valid Gâteaux derivative within `s` at `x`. -/
theorem GateauxDifferentiableWithinAt.hasGateauxDerivWithinAt
    (h : GateauxDifferentiableWithinAt 𝕜 f s x) :
    HasGateauxDerivWithinAt f (gateauxDerivWithin 𝕜 f s x) s x := by
  classical rw [gateauxDerivWithin_def, dite_eq_left]; exact h.choose_spec

/-- If `f` is Gâteaux differentiable at `x`, then `gateauxDeriv 𝕜 f x` is its Gâteaux derivative at
`x`. -/
theorem GateauxDifferentiableAt.hasGateauxDerivAt (h : GateauxDifferentiableAt 𝕜 f x) :
    HasGateauxDerivAt f (gateauxDeriv 𝕜 f x) x := by
  classical rw [gateauxDeriv_def, dite_eq_left]; exact h.choose_spec

/-- If `HasGateauxDerivAt f f' x`, then `gateauxDeriv 𝕜 f x = f'`. -/
protected theorem HasGateauxDerivAt.gateauxDeriv (h : HasGateauxDerivAt f f' x) :
    gateauxDeriv 𝕜 f x = f' :=
  h.gateauxDifferentiableAt.hasGateauxDerivAt.unique h

/-- Outside the Gâteaux-differentiable locus within `s`, `gateauxDerivWithin` defaults to `0`. -/
theorem gateauxDerivWithin_zero_of_not_gateauxDifferentiableWithinAt
    (h : ¬ GateauxDifferentiableWithinAt 𝕜 f s x) : gateauxDerivWithin 𝕜 f s x = 0 := by
  classical rw [gateauxDerivWithin_def, dite_eq_right]; exact h

/-- Outside the Gâteaux-differentiable locus, `gateauxDeriv` defaults to `0`. -/
theorem gateauxDeriv_zero_of_not_gateauxDifferentiableAt (h : ¬ GateauxDifferentiableAt 𝕜 f x) :
    gateauxDeriv 𝕜 f x = 0 := by
  classical rw [gateauxDeriv_def, dite_eq_right]; exact h

/-- Evaluating `gateauxDeriv 𝕜 f x` at `v` recovers `lineDeriv 𝕜 f x v` whenever `f` is Gâteaux
differentiable at `x`. -/
theorem gateauxDeriv_apply (h : GateauxDifferentiableAt 𝕜 f x) (v : E) :
    gateauxDeriv 𝕜 f x v = lineDeriv 𝕜 f x v :=
  ((h.hasGateauxDerivAt v).lineDeriv).symm

/-- `gateauxDerivWithin` over `Set.univ` coincides with `gateauxDeriv`. -/
@[simp]
theorem gateauxDerivWithin_univ : gateauxDerivWithin 𝕜 f univ x = gateauxDeriv 𝕜 f x := by
  by_cases h : GateauxDifferentiableAt 𝕜 f x
  · have hu : GateauxDifferentiableWithinAt 𝕜 f univ x :=
      gateauxDifferentiableWithinAt_univ.mpr h
    exact (hasGateauxDerivWithinAt_univ.mp hu.hasGateauxDerivWithinAt).unique h.hasGateauxDerivAt
  · have hu : ¬ GateauxDifferentiableWithinAt 𝕜 f univ x := by
      simpa only [gateauxDifferentiableWithinAt_univ] using h
    rw [gateauxDerivWithin_zero_of_not_gateauxDifferentiableWithinAt hu,
      gateauxDeriv_zero_of_not_gateauxDifferentiableAt h]

end Definitions

/-! ### Bridges from Fréchet derivatives and algebraic / functorial calculus -/

section SeminormedCalculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
variable {f f₁ g : E → F} {f' g' : E →L[𝕜] F} {s t : Set E} {x : E}

/-- Every Fréchet derivative within `s` at `x` is also a Gâteaux derivative within `s` at `x`
(valid on arbitrary seminormed domains `E`). -/
theorem HasFDerivWithinAt.hasGateauxDerivWithinAt (hf : HasFDerivWithinAt f f' s x) :
    HasGateauxDerivWithinAt f f' s x := by
  intro v
  rw [HasLineDerivWithinAt, hasDerivWithinAt_iff_isLittleO]
  let γ : 𝕜 → E := fun τ ↦ x + τ • v
  have hγ₀ : γ 0 = x := by simp [γ]
  have hγ : Tendsto γ (𝓝[γ ⁻¹' s] 0) (𝓝[s] x) := by
    rw [← hγ₀]
    exact (Continuous.continuousWithinAt (by fun_prop : Continuous γ)).tendsto_nhdsWithin
      (mapsTo_preimage γ s)
  have h2 : (fun τ : 𝕜 ↦ γ τ - x) =O[𝓝[γ ⁻¹' s] 0] (fun τ : 𝕜 ↦ τ - 0) :=
    isBigO_iff.mpr ⟨‖v‖, Eventually.of_forall fun τ ↦ by simp [γ, norm_smul, mul_comm]⟩
  refine ((hf.isLittleO.comp_tendsto hγ).trans_isBigO h2).congr'
    (Eventually.of_forall fun τ ↦ by simp [γ, map_smul])
    (Eventually.of_forall fun τ ↦ by simp)

/-- Every Fréchet derivative at `x` is also a Gâteaux derivative at `x`. -/
theorem HasFDerivAt.hasGateauxDerivAt (hf : HasFDerivAt f f' x) : HasGateauxDerivAt f f' x :=
  hasGateauxDerivWithinAt_univ.mp hf.hasFDerivWithinAt.hasGateauxDerivWithinAt

/-- Fréchet differentiability within `s` at `x` implies Gâteaux differentiability within `s` at
`x`. -/
theorem DifferentiableWithinAt.gateauxDifferentiableWithinAt
    (hf : DifferentiableWithinAt 𝕜 f s x) : GateauxDifferentiableWithinAt 𝕜 f s x :=
  hf.hasFDerivWithinAt.hasGateauxDerivWithinAt.gateauxDifferentiableWithinAt

/-- Fréchet differentiability at `x` implies Gâteaux differentiability at `x`. -/
theorem DifferentiableAt.gateauxDifferentiableAt (hf : DifferentiableAt 𝕜 f x) :
    GateauxDifferentiableAt 𝕜 f x :=
  hf.hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt

/-- At any Fréchet-differentiable point `x`, the Gâteaux derivative coincides with the Fréchet
derivative. -/
theorem DifferentiableAt.gateauxDeriv_eq_fderiv (hf : DifferentiableAt 𝕜 f x) :
    gateauxDeriv 𝕜 f x = fderiv 𝕜 f x :=
  hf.hasFDerivAt.hasGateauxDerivAt.gateauxDeriv

/-- A constant map has zero Gâteaux derivative at every point `x`. -/
theorem hasGateauxDerivAt_const (c : F) (x : E) :
    HasGateauxDerivAt (fun _ : E ↦ c) (0 : E →L[𝕜] F) x :=
  (hasFDerivAt_const c x).hasGateauxDerivAt

/-- The Gâteaux derivative of a constant map is `0`. -/
@[simp]
theorem gateauxDeriv_const (c : F) (x : E) : gateauxDeriv 𝕜 (fun _ : E ↦ c) x = 0 :=
  (hasGateauxDerivAt_const c x).gateauxDeriv

/-- A bundled continuous linear map is its own Gâteaux derivative at every point `x`. -/
protected theorem ContinuousLinearMap.hasGateauxDerivAt (L : E →L[𝕜] F) :
    HasGateauxDerivAt L L x :=
  L.hasFDerivAt.hasGateauxDerivAt

/-- The Gâteaux derivative of a continuous linear map `L : E →L[𝕜] F` at `x` is `L`. -/
@[simp]
protected theorem ContinuousLinearMap.gateauxDeriv (L : E →L[𝕜] F) : gateauxDeriv 𝕜 L x = L :=
  L.hasGateauxDerivAt.gateauxDeriv

/-- Monotonicity of `HasGateauxDerivWithinAt` in the domain set. -/
theorem HasGateauxDerivWithinAt.mono (hf : HasGateauxDerivWithinAt f f' s x) (hst : t ⊆ s) :
    HasGateauxDerivWithinAt f f' t x := fun v ↦ (hf v).mono hst

/-- Restricting to a neighborhood of `x` upgrades `HasGateauxDerivWithinAt` to
`HasGateauxDerivAt`. -/
theorem HasGateauxDerivWithinAt.hasGateauxDerivAt (hf : HasGateauxDerivWithinAt f f' s x)
    (hs : s ∈ 𝓝 x) : HasGateauxDerivAt f f' x := fun v ↦
  (hf v).hasLineDerivAt' <|
    (Continuous.tendsto' (by fun_prop : Continuous fun τ : 𝕜 ↦ x + τ • v) 0 x
      (by simp)).eventually hs

/-- Local congruence of `HasGateauxDerivAt` under eventual equality in `𝓝 x`. -/
theorem HasGateauxDerivAt.congr_of_eventuallyEq (hf : HasGateauxDerivAt f f' x)
    (h₁ : f₁ =ᶠ[𝓝 x] f) : HasGateauxDerivAt f₁ f' x := fun v ↦
  HasDerivAt.congr_of_eventuallyEq (hf v) <|
    (Continuous.tendsto' (by fun_prop : Continuous fun τ : 𝕜 ↦ x + τ • v) 0 x
      (by simp)).eventually h₁

/-- Sum rule for `HasGateauxDerivWithinAt`. -/
theorem HasGateauxDerivWithinAt.add (hf : HasGateauxDerivWithinAt f f' s x)
    (hg : HasGateauxDerivWithinAt g g' s x) :
    HasGateauxDerivWithinAt (fun y ↦ f y + g y) (f' + g') s x := fun v ↦ (hf v).add (hg v)

/-- Sum rule for `HasGateauxDerivAt`. -/
theorem HasGateauxDerivAt.add (hf : HasGateauxDerivAt f f' x) (hg : HasGateauxDerivAt g g' x) :
    HasGateauxDerivAt (fun y ↦ f y + g y) (f' + g') x := fun v ↦ (hf v).add (hg v)

/-- Sum rule for `GateauxDifferentiableAt`. -/
theorem GateauxDifferentiableAt.add (hf : GateauxDifferentiableAt 𝕜 f x)
    (hg : GateauxDifferentiableAt 𝕜 g x) : GateauxDifferentiableAt 𝕜 (fun y ↦ f y + g y) x :=
  (hf.hasGateauxDerivAt.add hg.hasGateauxDerivAt).gateauxDifferentiableAt

/-- Sum rule for `gateauxDeriv`. -/
theorem gateauxDeriv_add (hf : GateauxDifferentiableAt 𝕜 f x)
    (hg : GateauxDifferentiableAt 𝕜 g x) :
    gateauxDeriv 𝕜 (fun y ↦ f y + g y) x = gateauxDeriv 𝕜 f x + gateauxDeriv 𝕜 g x :=
  (hf.hasGateauxDerivAt.add hg.hasGateauxDerivAt).gateauxDeriv

/-- Negation rule for `HasGateauxDerivWithinAt`. -/
theorem HasGateauxDerivWithinAt.neg (hf : HasGateauxDerivWithinAt f f' s x) :
    HasGateauxDerivWithinAt (fun y ↦ -f y) (-f') s x := fun v ↦ (hf v).neg

/-- Negation rule for `HasGateauxDerivAt`. -/
theorem HasGateauxDerivAt.neg (hf : HasGateauxDerivAt f f' x) :
    HasGateauxDerivAt (fun y ↦ -f y) (-f') x := fun v ↦ (hf v).neg

/-- Negation rule for `GateauxDifferentiableAt`. -/
theorem GateauxDifferentiableAt.neg (hf : GateauxDifferentiableAt 𝕜 f x) :
    GateauxDifferentiableAt 𝕜 (fun y ↦ -f y) x :=
  hf.hasGateauxDerivAt.neg.gateauxDifferentiableAt

/-- Negation commutes unconditionally with `gateauxDeriv`. -/
@[simp]
theorem gateauxDeriv_neg (f : E → F) (x : E) :
    gateauxDeriv 𝕜 (fun y ↦ -f y) x = -gateauxDeriv 𝕜 f x := by
  by_cases hf : GateauxDifferentiableAt 𝕜 f x
  · exact hf.hasGateauxDerivAt.neg.gateauxDeriv
  · have hnf : ¬ GateauxDifferentiableAt 𝕜 (fun y ↦ -f y) x := fun hneg ↦
      hf (by simpa using hneg.neg)
    rw [gateauxDeriv_zero_of_not_gateauxDifferentiableAt hnf,
      gateauxDeriv_zero_of_not_gateauxDifferentiableAt hf, neg_zero]

/-- Subtraction rule for `HasGateauxDerivWithinAt`. -/
theorem HasGateauxDerivWithinAt.sub (hf : HasGateauxDerivWithinAt f f' s x)
    (hg : HasGateauxDerivWithinAt g g' s x) :
    HasGateauxDerivWithinAt (fun y ↦ f y - g y) (f' - g') s x := fun v ↦ (hf v).sub (hg v)

/-- Subtraction rule for `HasGateauxDerivAt`. -/
theorem HasGateauxDerivAt.sub (hf : HasGateauxDerivAt f f' x) (hg : HasGateauxDerivAt g g' x) :
    HasGateauxDerivAt (fun y ↦ f y - g y) (f' - g') x := fun v ↦ (hf v).sub (hg v)

/-- Subtraction rule for `GateauxDifferentiableAt`. -/
theorem GateauxDifferentiableAt.sub (hf : GateauxDifferentiableAt 𝕜 f x)
    (hg : GateauxDifferentiableAt 𝕜 g x) : GateauxDifferentiableAt 𝕜 (fun y ↦ f y - g y) x :=
  (hf.hasGateauxDerivAt.sub hg.hasGateauxDerivAt).gateauxDifferentiableAt

/-- Subtraction rule for `gateauxDeriv`. -/
theorem gateauxDeriv_sub (hf : GateauxDifferentiableAt 𝕜 f x)
    (hg : GateauxDifferentiableAt 𝕜 g x) :
    gateauxDeriv 𝕜 (fun y ↦ f y - g y) x = gateauxDeriv 𝕜 f x - gateauxDeriv 𝕜 g x :=
  (hf.hasGateauxDerivAt.sub hg.hasGateauxDerivAt).gateauxDeriv

section ConstSMul

variable {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass 𝕜 R F]
  [ContinuousConstSMul R F]

/-- Scalar multiplication rule for `HasGateauxDerivWithinAt`. -/
theorem HasGateauxDerivWithinAt.const_smul (hf : HasGateauxDerivWithinAt f f' s x) (c : R) :
    HasGateauxDerivWithinAt (fun y ↦ c • f y) (c • f') s x := fun v ↦ (hf v).const_smul c

/-- Scalar multiplication rule for `HasGateauxDerivAt`. -/
theorem HasGateauxDerivAt.const_smul (hf : HasGateauxDerivAt f f' x) (c : R) :
    HasGateauxDerivAt (fun y ↦ c • f y) (c • f') x := fun v ↦ (hf v).const_smul c

/-- Scalar multiplication rule for `GateauxDifferentiableAt`. -/
theorem GateauxDifferentiableAt.const_smul (hf : GateauxDifferentiableAt 𝕜 f x) (c : R) :
    GateauxDifferentiableAt 𝕜 (fun y ↦ c • f y) x :=
  (hf.hasGateauxDerivAt.const_smul c).gateauxDifferentiableAt

/-- Scalar multiplication rule for `gateauxDeriv`. -/
theorem gateauxDeriv_const_smul (hf : GateauxDifferentiableAt 𝕜 f x) (c : R) :
    gateauxDeriv 𝕜 (fun y ↦ c • f y) x = c • gateauxDeriv 𝕜 f x :=
  (hf.hasGateauxDerivAt.const_smul c).gateauxDeriv

end ConstSMul

/-- Post-composing a Gâteaux-differentiable map within `s` with a continuous linear map
`L : F →L[𝕜] G` differentiates by `L.comp f'`. -/
theorem ContinuousLinearMap.comp_hasGateauxDerivWithinAt (L : F →L[𝕜] G)
    (hf : HasGateauxDerivWithinAt f f' s x) :
    HasGateauxDerivWithinAt (fun y ↦ L (f y)) (L.comp f') s x := by
  intro v
  rw [HasLineDerivWithinAt]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
    L.hasFDerivAt.comp_hasDerivWithinAt 0 (hf v)

/-- Post-composing a Gâteaux-differentiable map with a continuous linear map `L : F →L[𝕜] G`
differentiates by `L.comp f'`. -/
theorem ContinuousLinearMap.comp_hasGateauxDerivAt (L : F →L[𝕜] G)
    (hf : HasGateauxDerivAt f f' x) :
    HasGateauxDerivAt (fun y ↦ L (f y)) (L.comp f') x := by
  intro v
  rw [HasLineDerivAt]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
    L.hasFDerivAt.comp_hasDerivAt 0 (hf v)

/-- Pre-composing a map `f : E → F` with a continuous linear map `A : E₀ →L[𝕜] E` at `x₀`
preserves `HasGateauxDerivWithinAt` along `A ⁻¹' s` with Gâteaux derivative `f'.comp A`
(whereas general nonlinear compositions fail the Gâteaux chain rule). -/
theorem HasGateauxDerivWithinAt.comp_continuousLinearMap
    {E₀ : Type*} [SeminormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    {x₀ : E₀} (A : E₀ →L[𝕜] E) (hf : HasGateauxDerivWithinAt f f' s (A x₀)) :
    HasGateauxDerivWithinAt (fun y ↦ f (A y)) (f'.comp A) (A ⁻¹' s) x₀ := by
  intro v
  have hline : HasDerivWithinAt (fun τ : 𝕜 ↦ f (A x₀ + τ • A v)) (f' (A v))
      ((fun τ : 𝕜 ↦ A x₀ + τ • A v) ⁻¹' s) 0 := hf (A v)
  have hpre : (fun τ : 𝕜 ↦ x₀ + τ • v) ⁻¹' (A ⁻¹' s) =
      (fun τ : 𝕜 ↦ A x₀ + τ • A v) ⁻¹' s := by ext τ; simp [map_add, map_smul]
  rw [HasLineDerivWithinAt, hpre, ContinuousLinearMap.comp_apply]
  exact hline.congr (fun τ _ ↦ by simp [map_add, map_smul]) (by simp)

/-- Pre-composing `f : E → F` with a continuous linear map `A : E₀ →L[𝕜] E` at `x₀` yields Gâteaux
derivative `f'.comp A`. -/
theorem HasGateauxDerivAt.comp_continuousLinearMap
    {E₀ : Type*} [SeminormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    {x₀ : E₀} (A : E₀ →L[𝕜] E) (hf : HasGateauxDerivAt f f' (A x₀)) :
    HasGateauxDerivAt (fun y ↦ f (A y)) (f'.comp A) x₀ := by
  rw [← hasGateauxDerivWithinAt_univ] at hf ⊢
  simpa using hf.comp_continuousLinearMap A

end SeminormedCalculus

section NormedCalculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The identity map on a normed space has Gâteaux derivative `ContinuousLinearMap.id 𝕜 E`. -/
theorem hasGateauxDerivAt_id (x : E) :
    HasGateauxDerivAt (id : E → E) (ContinuousLinearMap.id 𝕜 E) x :=
  (hasFDerivAt_id x).hasGateauxDerivAt

/-- The Gâteaux derivative of the identity map on a normed space is `ContinuousLinearMap.id 𝕜 E`. -/
@[simp]
theorem gateauxDeriv_id (x : E) : gateauxDeriv 𝕜 (id : E → E) x = ContinuousLinearMap.id 𝕜 E :=
  (hasGateauxDerivAt_id x).gateauxDeriv

/-- Converse to the mean-value bound: if `f` is `K`-Lipschitz on a neighborhood `s ∈ 𝓝 x` in a
normed space and `HasGateauxDerivAt f f' x`, then `‖f'‖ ≤ K`. -/
theorem HasGateauxDerivAt.opNorm_le_of_lipschitzOn
    {f : E → F} {f' : E →L[𝕜] F} {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    {K : ℝ≥0} (hlip : LipschitzOnWith K f s) (hf : HasGateauxDerivAt f f' x) :
    ‖f'‖ ≤ K :=
  f'.opNorm_le_bound K.coe_nonneg fun v ↦ (hf v).le_of_lipschitzOn hs hlip

end NormedCalculus

/-! ### Fermat's extremum rule over `ℝ` -/

section Fermat

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}

/-- **Fermat's extremum theorem for Gâteaux derivatives (local minimum)**: if a real-valued
functional `f : E → ℝ` has a local minimum at `x` and admits Gâteaux derivative `f'` at `x`, then
`f' = 0`. -/
theorem IsLocalMin.hasGateauxDerivAt_eq_zero (h : IsLocalMin f x)
    (hf : HasGateauxDerivAt f f' x) : f' = 0 := by
  ext v
  have hmin : IsLocalMin (fun t : ℝ ↦ f (x + t • v)) 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := Continuous.continuousAt (by fun_prop)
    have h0 : x + (0 : ℝ) • v = x := by simp
    rw [IsLocalMin, IsMinFilter]
    rw [IsLocalMin, IsMinFilter, ← h0] at h
    exact hcont.eventually h
  exact hmin.hasDerivAt_eq_zero (hf v)

/-- **Fermat's extremum theorem for Gâteaux derivatives (local maximum)**: if `f : E → ℝ` has a
local maximum at `x` and admits Gâteaux derivative `f'` at `x`, then `f' = 0`. -/
theorem IsLocalMax.hasGateauxDerivAt_eq_zero (h : IsLocalMax f x)
    (hf : HasGateauxDerivAt f f' x) : f' = 0 :=
  neg_eq_zero.mp <| h.neg.hasGateauxDerivAt_eq_zero hf.neg

/-- **Fermat's extremum theorem for Gâteaux derivatives**: at any local extremum of `f : E → ℝ`,
every Gâteaux derivative of `f` vanishes. -/
theorem IsLocalExtr.hasGateauxDerivAt_eq_zero (h : IsLocalExtr f x)
    (hf : HasGateauxDerivAt f f' x) : f' = 0 :=
  h.elim (fun hmin ↦ hmin.hasGateauxDerivAt_eq_zero hf)
    (fun hmax ↦ hmax.hasGateauxDerivAt_eq_zero hf)

/-- Unconditional `gateauxDeriv` form of Fermat's theorem: if `f : E → ℝ` has a local extremum at
`x`, then `gateauxDeriv ℝ f x = 0`. -/
theorem IsLocalExtr.gateauxDeriv_eq_zero (h : IsLocalExtr f x) :
    gateauxDeriv ℝ f x = 0 := by
  by_cases hf : GateauxDifferentiableAt ℝ f x
  · exact h.hasGateauxDerivAt_eq_zero hf.hasGateauxDerivAt
  · exact gateauxDeriv_zero_of_not_gateauxDifferentiableAt hf

end Fermat

/-! ### Convex Gâteaux mean-value inequalities and convexity characterizations -/

section ConvexMeanValue

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Internal helper translating directional derivatives along `y - x` on `[x -[ℝ] y] ⊆ s` into
one-dimensional `HasDerivWithinAt` on `Icc (0 : ℝ) 1`. -/
private lemma hasDerivWithinAt_line_of_hasLineDerivWithinAt
    {s : Set E} {f : E → F} {g' : E → F} {x y : E}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ segment ℝ x y, HasLineDerivWithinAt ℝ f (g' z) s z (y - x)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ : ℝ ↦ f (x + τ • (y - x)))
        (g' (x + t • (y - x))) (Icc (0 : ℝ) 1) t := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ht ↦ by
    rw [segment_eq_image']; exact mem_image_of_mem _ ht
  have hsub : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  intro t ht
  have hline : HasDerivWithinAt (fun u : ℝ ↦ f (x + t • (y - x) + u • (y - x)))
      (g' (x + t • (y - x)))
      ((fun u : ℝ ↦ x + t • (y - x) + u • (y - x)) ⁻¹' s) 0 := hf _ (hseg t ht)
  have hshift : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hmaps : MapsTo (fun τ : ℝ ↦ τ - t) (Icc (0 : ℝ) 1)
      ((fun u : ℝ ↦ x + t • (y - x) + u • (y - x)) ⁻¹' s) := by
    intro τ hτ
    change x + t • (y - x) + (τ - t) • (y - x) ∈ s
    have heq : x + t • (y - x) + (τ - t) • (y - x) = x + τ • (y - x) := by rw [sub_smul]; abel
    rw [heq]; exact hsub (hseg τ hτ)
  have hcomp :=
    HasDerivWithinAt.scomp_of_eq t hline hshift.hasDerivWithinAt hmaps (sub_self t).symm
  simpa only [one_smul] using hcomp.congr
    (fun τ _ ↦ by dsimp; congr 1; rw [sub_smul]; abel) (by dsimp; congr 1; simp)

/-- **Directional Gâteaux mean-value inequality on a convex set**: if `s` is convex, `x, y ∈ s`,
`f` has Gâteaux derivative `f' z` within `s` at every point `z ∈ segment ℝ x y`, and
`‖(f' z - M) (y - x)‖ ≤ C` on `segment ℝ x y` for a fixed continuous linear map `M : E →L[ℝ] F`,
then `‖f y - f x - M (y - x)‖ ≤ C`. -/
theorem Convex.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_apply_le
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {f' : E → E →L[ℝ] F} {M : E →L[ℝ] F}
    {x y : E} {C : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ segment ℝ x y, HasGateauxDerivWithinAt f (f' z) s z)
    (hbound : ∀ z ∈ segment ℝ x y, ‖(f' z - M) (y - x)‖ ≤ C) :
    ‖f y - f x - M (y - x)‖ ≤ C := by
  let g : ℝ → F := fun t ↦ f (x + t • (y - x)) - t • M (y - x)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ht ↦ by
    rw [segment_eq_image']; exact mem_image_of_mem _ ht
  have hd_f := hasDerivWithinAt_line_of_hasLineDerivWithinAt hs hx hy fun z hz ↦ hf z hz (y - x)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((f' (x + t • (y - x)) - M) (y - x)) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun τ : ℝ ↦ τ • M (y - x)) (M (y - x)) (Icc (0 : ℝ) 1) t := by
      simpa using (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).smul_const (M (y - x))
    exact ((hd_f t ht).sub hlin).congr_deriv (by simp)
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖(f' (x + t • (y - x)) - M) (y - x)‖ ≤ C :=
    fun t ht ↦ hbound _ (hseg t (Ico_subset_Icc_self ht))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  have hg10 : g 1 - g 0 = f y - f x - M (y - x) := by
    simp only [g, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]; abel
  rwa [hg10] at hm

/-- **Operator-norm Gâteaux mean-value inequality relative to `M`**: if `s` is convex, `x, y ∈ s`,
`f` has Gâteaux derivative `f' z` within `s` at every `z ∈ segment ℝ x y`, and `‖f' z - M‖ ≤ C` on
`segment ℝ x y`, then `‖f y - f x - M (y - x)‖ ≤ C * ‖y - x‖`. -/
theorem Convex.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_sub_le
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {f' : E → E →L[ℝ] F} {M : E →L[ℝ] F}
    {x y : E} {C : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ segment ℝ x y, HasGateauxDerivWithinAt f (f' z) s z)
    (hbound : ∀ z ∈ segment ℝ x y, ‖f' z - M‖ ≤ C) :
    ‖f y - f x - M (y - x)‖ ≤ C * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_apply_le hx hy hf fun z hz ↦
    ((f' z - M).le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg (y - x)))

/-- **Operator-norm Gâteaux mean-value inequality (`M = 0` specialization)**: if `s` is convex,
`x, y ∈ s`, `f` has Gâteaux derivative `f' z` within `s` on `segment ℝ x y`, and `‖f' z‖ ≤ C` on
`segment ℝ x y`, then `‖f y - f x‖ ≤ C * ‖y - x‖`. -/
theorem Convex.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {f' : E → E →L[ℝ] F}
    {x y : E} {C : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ segment ℝ x y, HasGateauxDerivWithinAt f (f' z) s z)
    (hbound : ∀ z ∈ segment ℝ x y, ‖f' z‖ ≤ C) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  simpa using hs.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_sub_le (M := 0) hx hy hf
    (by simpa using hbound)

/-- **Zero-Gâteaux-derivative constancy on convex sets**: if `s` is convex and `f : E → F` has zero
Gâteaux derivative within `s` at every point of `s`, then `f` is constant on `s`. -/
theorem Convex.is_const_of_hasGateauxDerivWithinAt_eq_zero
    {s : Set E} (hs : Convex ℝ s) {f : E → F}
    (hf : ∀ z ∈ s, HasGateauxDerivWithinAt f (0 : E →L[ℝ] F) s z)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hle := hs.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le (C := 0) hx hy
    (fun z hz ↦ hf z (hs.segment_subset hx hy hz)) (fun _ _ ↦ by simp)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- **First-order supporting-hyperplane characterization of convexity for Gâteaux-differentiable
functions**: for a convex set `s ⊆ E` and `f : E → ℝ` admitting Gâteaux derivative `f' z` within
`s` at every `z ∈ s`, `f` is convex on `s` if and only if `f x + f' x (y - x) ≤ f y` for all
`x, y ∈ s`. -/
theorem Convex.convexOn_iff_forall_hasGateauxDerivWithinAt_le
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ z ∈ s, HasGateauxDerivWithinAt f (f' z) s z) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + f' x (y - x) ≤ f y := by
  constructor
  · intro hconv x hx y hy
    have hd := hasDerivWithinAt_line_of_hasLineDerivWithinAt hs hx hy
      (fun z hz ↦ hf z (hs.segment_subset hx hy hz) (y - x))
    have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ f (x + t • (y - x))) := by
      refine ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv ↦ ?_⟩
      have hax : x + a • (y - x) ∈ s :=
        hs.segment_subset hx hy (by rw [segment_eq_image']; exact mem_image_of_mem _ ha)
      have hbx : x + b • (y - x) ∈ s :=
        hs.segment_subset hx hy (by rw [segment_eq_image']; exact mem_image_of_mem _ hb)
      have hcomb : x + (u • a + v • b) • (y - x) =
          u • (x + a • (y - x)) + v • (x + b • (y - x)) := by
        calc x + (u • a + v • b) • (y - x)
          _ = (u + v) • x + (u * a + v * b) • (y - x) := by rw [huv, one_smul]; rfl
          _ = u • (x + a • (y - x)) + v • (x + b • (y - x)) := by module
      dsimp only; rw [hcomb]
      exact hconv.2 hax hbx hu hv huv
    have hslope := hg_conv.le_slope_of_hasDerivWithinAt
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
      (hd 0 (left_mem_Icc.mpr zero_le_one))
    rw [slope_def_field] at hslope
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
    linarith
  · intro htan
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    let z : E := a • x + b • y
    have hz : z ∈ s := hs hx hy ha hb hab
    have hzx : f z + f' z (x - z) ≤ f x := htan z hz x hx
    have hzy : f z + f' z (y - z) ≤ f y := htan z hz y hy
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z)
        _ = (a • x + b • y) - (a + b) • z := by module
        _ = z - (a + b) • z := rfl
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by simp
    have hlin : a * f' z (x - z) + b * f' z (y - z) = 0 := by
      calc a * f' z (x - z) + b * f' z (y - z)
        _ = f' z (a • (x - z) + b • (y - z)) := by simp [map_add, map_smul]
        _ = 0 := by rw [hcomb, map_zero]
    have h3 : (a + b) * f z + (a * f' z (x - z) + b * f' z (y - z)) ≤ a * f x + b * f y := by
      linarith [mul_le_mul_of_nonneg_left hzx ha, mul_le_mul_of_nonneg_left hzy hb]
    rw [hab, one_mul, hlin, add_zero] at h3
    simpa only [smul_eq_mul] using h3

/-- **First-order gradient-monotonicity characterization of convexity for Gâteaux-differentiable
functions**: for a convex set `s ⊆ E` and `f : E → ℝ` admitting Gâteaux derivative `f' z` within
`s` at every `z ∈ s`, `f` is convex on `s` if and only if `0 ≤ (f' y - f' x) (y - x)` for all
`x, y ∈ s`. -/
theorem Convex.convexOn_iff_forall_hasGateauxDerivWithinAt_monotone
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ z ∈ s, HasGateauxDerivWithinAt f (f' z) s z) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ (f' y - f' x) (y - x) := by
  rw [hs.convexOn_iff_forall_hasGateauxDerivWithinAt_le hf]
  constructor
  · intro htan x hx y hy
    have hmap : f' y (x - y) = -f' y (y - x) := by rw [← neg_sub y x, map_neg]
    simp only [sub_apply]
    linarith [htan x hx y hy, htan y hy x hx]
  · intro hmono x hx y hy
    have hd := hasDerivWithinAt_line_of_hasLineDerivWithinAt hs hx hy
      (fun z hz ↦ hf z (hs.segment_subset hx hy hz) (y - x))
    let G : ℝ → ℝ := fun t ↦ f x + t * f' x (y - x) - f (x + t • (y - x))
    have hGd : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt G (f' x (y - x) - f' (x + t • (y - x)) (y - x)) (Icc (0 : ℝ) 1) t :=
      fun t ht ↦
        (((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).mul_const (f' x (y - x))
          |>.congr_deriv (one_mul _)).const_add (f x)).sub (hd t ht)
    have hG_le : ∀ t ∈ Ico (0 : ℝ) 1, f' x (y - x) - f' (x + t • (y - x)) (y - x) ≤ 0 := by
      intro t ht
      have hzt_mem : x + t • (y - x) ∈ s :=
        hs.segment_subset hx hy
          (by rw [segment_eq_image']; exact mem_image_of_mem _ (Ico_subset_Icc_self ht))
      have hm := hmono x hx (x + t • (y - x)) hzt_mem
      rw [add_sub_cancel_left, sub_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · have hm' : 0 ≤ t * (f' (x + t • (y - x)) (y - x) - f' x (y - x)) := by linarith
        linarith [nonneg_of_mul_nonneg_right hm' ht_pos]
    have hG_right : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt G (f' x (y - x) - f' (x + t • (y - x)) (y - x)) (Ici t) t :=
      fun t ht ↦
        (hGd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    have hG1 := image_le_of_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hGd t ht).continuousWithinAt) hG_right
      (B := fun _ ↦ 0) (B' := fun _ ↦ 0) (by simp [G]) continuousOn_const
      (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (0 : ℝ)) hG_le (right_mem_Icc.mpr zero_le_one)
    simp only [G, one_mul, one_smul, add_sub_cancel] at hG1
    linarith

end ConvexMeanValue

/-! ### Upgrading Gâteaux derivatives to Fréchet derivatives -/

section FrechetUpgrade

/-- **Continuous Gâteaux-to-Fréchet Strict Upgrade**: over `ℝ`, if `f : E → F` admits Gâteaux
derivative `f' y` for all `y` in a neighborhood of `x` and `f' : E → E →L[ℝ] F` is continuous at
`x`, then `f` is strictly Fréchet differentiable at `x` with derivative `f' x`. -/
theorem hasStrictFDerivAt_of_hasGateauxDerivAt_of_continuousAt
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F} {x : E}
    (hder : ∀ᶠ y in 𝓝 x, HasGateauxDerivAt f (f' y) y)
    (hcont : ContinuousAt f' x) :
    HasStrictFDerivAt f (f' x) x := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  rcases Metric.mem_nhds_iff.mp (inter_mem hder (hcont (ball_mem_nhds (f' x) hc))) with
    ⟨ε, hε_pos, hε⟩
  refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε_pos, ?_⟩
  rintro ⟨a, b⟩ hab
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at hab
  have hseg_sub : segment ℝ b a ⊆ ball x ε := (convex_ball x ε).segment_subset hab.2 hab.1
  exact (convex_ball x ε).norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_sub_le hab.2 hab.1
    (fun z hz ↦ (hε (hseg_sub hz)).1.hasGateauxDerivWithinAt (ball x ε))
    (fun z hz ↦ dist_eq_norm (f' z) (f' x) ▸ (hε (hseg_sub hz)).2.le)

/-- **Continuous Gâteaux-to-Fréchet Upgrade (`HasFDerivAt` form)**: over `ℝ`, if `f` has Gâteaux
derivative `f' y` on a neighborhood of `x` and `f'` is continuous at `x`, then
`HasFDerivAt f (f' x) x`. -/
theorem hasFDerivAt_of_hasGateauxDerivAt_of_continuousAt
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F} {x : E}
    (hder : ∀ᶠ y in 𝓝 x, HasGateauxDerivAt f (f' y) y)
    (hcont : ContinuousAt f' x) :
    HasFDerivAt f (f' x) x :=
  (hasStrictFDerivAt_of_hasGateauxDerivAt_of_continuousAt hder hcont).hasFDerivAt

/-- `DifferentiableAt` corollary of `hasStrictFDerivAt_of_hasGateauxDerivAt_of_continuousAt`: if
`f` is Gâteaux differentiable on a neighborhood of `x` and `gateauxDeriv ℝ f` is continuous at `x`,
then `f` is Fréchet differentiable at `x`. -/
theorem differentiableAt_of_gateauxDifferentiableAt_of_continuousAt
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E}
    (hder : ∀ᶠ y in 𝓝 x, GateauxDifferentiableAt ℝ f y)
    (hcont : ContinuousAt (gateauxDeriv ℝ f) x) :
    DifferentiableAt ℝ f x :=
  (hasFDerivAt_of_hasGateauxDerivAt_of_continuousAt
    (hder.mono fun _ hy ↦ hy.hasGateauxDerivAt) hcont).differentiableAt

/-- **Severi's Finite-Dimensional Lipschitz Gâteaux-to-Fréchet Theorem**: if `E` is a
finite-dimensional real normed space, `f : E → F` is `K`-Lipschitz on a neighborhood `s ∈ 𝓝 x`,
and `f` admits Gâteaux derivative `L : E →L[ℝ] F` at `x`, then `f` is Fréchet differentiable at `x`
with Fréchet derivative `L`. -/
theorem LipschitzOnWith.hasFDerivAt_of_hasGateauxDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {s : Set E} {x : E} {K : ℝ≥0}
    (hlip : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) (hf : HasGateauxDerivAt f L x) :
    HasFDerivAt f L x := by
  by_cases hE : Subsingleton E
  · have hL : L = 0 := by ext v; rw [Subsingleton.elim v 0, map_zero]; rfl
    exact hL ▸ hasFDerivAt_of_subsingleton f x
  · rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro ε hε
    let C : ℝ := (K : ℝ) + ‖L‖ + 1
    have hC_pos : 0 < C := by positivity
    let r : ℝ := ε / (2 * C)
    have hr_pos : 0 < r := div_pos hε (mul_pos two_pos hC_pos)
    have hcov : sphere (0 : E) 1 ⊆ ⋃ w : sphere (0 : E) 1, ball (w : E) r :=
      fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self hr_pos⟩
    obtain ⟨t, hcov_fin⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
      (fun w : sphere (0 : E) 1 ↦ ball (w : E) r) (fun _ ↦ isOpen_ball) hcov
    obtain ⟨δ₀, hδ₀_pos, hball_s⟩ := Metric.mem_nhds_iff.mp hs
    have hall : ∀ᶠ τ : ℝ in 𝓝 0, ∀ w ∈ t,
        ‖f (x + τ • (w : E)) - f x - τ • L (w : E)‖ ≤ (ε / 2) * |τ| :=
      (Finset.eventually_all (I := t)).mpr fun w _ ↦ by
        simpa only [Real.norm_eq_abs] using
          (hasLineDerivAt_iff_isLittleO_nhds_zero.mp (hf w)).bound (half_pos hε)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hall
    refine Metric.eventually_nhds_iff_ball.mpr ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · set h : E := y - x
      have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hh_lt_δ : ‖h‖ < min δ₀ δ₁ := by simpa [dist_eq_norm, h] using mem_ball.mp hy
      let u : E := ‖h‖⁻¹ • h
      have hu_sph : u ∈ sphere (0 : E) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hh_pos.ne']
      obtain ⟨w, hwt, huw⟩ := mem_iUnion₂.mp (hcov_fin hu_sph)
      have hw_norm : ‖(w : E)‖ = 1 := by simp
      have huw_le : ‖u - (w : E)‖ ≤ r := by simpa [dist_eq_norm] using (mem_ball.mp huw).le
      have hy_eq : y = x + ‖h‖ • u := by simp [u, h, smul_smul, mul_inv_cancel₀ hh_pos.ne']
      have hy_mem_s : y ∈ s := hball_s (mem_ball.mpr (by
        simpa [dist_eq_norm, h] using hh_lt_δ.trans_le (min_le_left _ _)))
      have hxw_mem_s : x + ‖h‖ • (w : E) ∈ s := by
        apply hball_s
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh_pos.le,
          hw_norm, mul_one]
        exact hh_lt_δ.trans_le (min_le_left _ _)
      have h_lip_step : ‖f y - f (x + ‖h‖ • (w : E))‖ ≤ (K : ℝ) * (r * ‖h‖) := by
        have h1 := hlip.norm_sub_le hy_mem_s hxw_mem_s
        have hdiff : y - (x + ‖h‖ • (w : E)) = ‖h‖ • (u - (w : E)) := by rw [hy_eq, smul_sub]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg hh_pos.le] at h1
        calc ‖f y - f (x + ‖h‖ • (w : E))‖
          _ ≤ (K : ℝ) * (‖h‖ * ‖u - (w : E)‖) := h1
          _ ≤ (K : ℝ) * (‖h‖ * r) := by gcongr
          _ = (K : ℝ) * (r * ‖h‖) := by ring
      have h_L_step : ‖L (‖h‖ • (w : E)) - L h‖ ≤ ‖L‖ * (r * ‖h‖) := by
        have hdiff : ‖h‖ • (w : E) - h = -(‖h‖ • (u - (w : E))) := by
          simp [u, smul_sub, smul_smul, mul_inv_cancel₀ hh_pos.ne']
        calc ‖L (‖h‖ • (w : E)) - L h‖
          _ = ‖L (‖h‖ • (w : E) - h)‖ := by rw [← map_sub]
          _ ≤ ‖L‖ * ‖‖h‖ • (w : E) - h‖ := L.le_opNorm _
          _ = ‖L‖ * (‖h‖ * ‖u - (w : E)‖) := by
            rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hh_pos.le]
          _ ≤ ‖L‖ * (‖h‖ * r) := by gcongr
          _ = ‖L‖ * (r * ‖h‖) := by ring
      have h_dir_step : ‖f (x + ‖h‖ • (w : E)) - f x - ‖h‖ • L (w : E)‖ ≤ (ε / 2) * ‖h‖ := by
        have hmem_ball : ‖h‖ ∈ ball (0 : ℝ) δ₁ := by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hh_pos.le]
          exact hh_lt_δ.trans_le (min_le_right _ _)
        simpa [abs_of_nonneg hh_pos.le] using hδ₁ hmem_ball w hwt
      have h_decomp : f y - f x - L h =
          (f y - f (x + ‖h‖ • (w : E))) + (f (x + ‖h‖ • (w : E)) - f x - ‖h‖ • L (w : E)) +
            (L (‖h‖ • (w : E)) - L h) := by rw [map_smul]; abel
      have h_tri : ‖f y - f x - L h‖ ≤
          ‖f y - f (x + ‖h‖ • (w : E))‖ + ‖f (x + ‖h‖ • (w : E)) - f x - ‖h‖ • L (w : E)‖ +
            ‖L (‖h‖ • (w : E)) - L h‖ := by
        rw [h_decomp]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hCr : ((K : ℝ) + ‖L‖) * r ≤ ε / 2 := by
        have hle : (K : ℝ) + ‖L‖ ≤ C := by dsimp [C]; linarith
        calc ((K : ℝ) + ‖L‖) * r ≤ C * r := mul_le_mul_of_nonneg_right hle hr_pos.le
          _ = C * (ε / (2 * C)) := rfl
          _ = ε / 2 := by field_simp
      calc ‖f y - f x - L h‖
        _ ≤ (K : ℝ) * (r * ‖h‖) + (ε / 2) * ‖h‖ + ‖L‖ * (r * ‖h‖) := by
          linarith [h_tri, h_lip_step, h_dir_step, h_L_step]
        _ = (((K : ℝ) + ‖L‖) * r + ε / 2) * ‖h‖ := by ring
        _ ≤ (ε / 2 + ε / 2) * ‖h‖ := by gcongr
        _ = ε * ‖y - x‖ := by ring

end FrechetUpgrade

/-! ### Separating planar counterexamples and `[Nontrivial]` witnesses -/

section Counterexamples

/-- Planar homogeneous degree-$1$ cusp $f(z_0, z_1) = z_0^3 / (z_0^2 + z_1^2)$ on
`EuclideanSpace ℝ (Fin 2)` (taking the value `0` at `0`). It is globally continuous and admits
directional derivatives in every direction at `0`, yet fails Gâteaux differentiability at `0`
because its directional derivative map $v \mapsto f(v)$ is nonlinear. -/
noncomputable def planarHomogeneousCusp (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0) ^ 3 / ((z 0) ^ 2 + (z 1) ^ 2)

/-- Pointwise formula for `planarHomogeneousCusp`. -/
@[simp, grind =]
theorem planarHomogeneousCusp_apply (z : EuclideanSpace ℝ (Fin 2)) :
    planarHomogeneousCusp z = (z 0) ^ 3 / ((z 0) ^ 2 + (z 1) ^ 2) := rfl

/-- `planarHomogeneousCusp` vanishes at the origin `0`. -/
@[simp high]
theorem planarHomogeneousCusp_zero : planarHomogeneousCusp 0 = 0 := by simp

/-- `planarHomogeneousCusp` is homogeneous of degree `1` under all real scalars `t : ℝ`. -/
theorem planarHomogeneousCusp_smul (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planarHomogeneousCusp (t • z) = t * planarHomogeneousCusp z := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simp only [planarHomogeneousCusp_apply, PiLp.smul_apply, smul_eq_mul]
    have hnum : (t * z 0) ^ 3 = t ^ 3 * (z 0) ^ 3 := by ring
    have hden : (t * z 0) ^ 2 + (t * z 1) ^ 2 = t ^ 2 * ((z 0) ^ 2 + (z 1) ^ 2) := by ring
    rw [hnum, hden]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    calc t ^ 3 * z 0 ^ 3 / (t ^ 2 * (z 0 ^ 2 + z 1 ^ 2))
      _ = (t ^ 2 * (t * z 0 ^ 3)) / (t ^ 2 * (z 0 ^ 2 + z 1 ^ 2)) := by ring_nf
      _ = (t * z 0 ^ 3) / (z 0 ^ 2 + z 1 ^ 2) := mul_div_mul_left _ _ ht2
      _ = t * (z 0 ^ 3 / (z 0 ^ 2 + z 1 ^ 2)) := mul_div_assoc _ _ _

private lemma abs_planarHomogeneousCusp_le_norm (z : EuclideanSpace ℝ (Fin 2)) :
    |planarHomogeneousCusp z| ≤ ‖z‖ := by
  rw [planarHomogeneousCusp_apply]
  rcases eq_or_lt_of_le (by positivity : 0 ≤ z 0 ^ 2 + z 1 ^ 2) with h0 | hpos
  · have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    simp [hz0]
  · rw [abs_div, abs_of_pos hpos, abs_pow,
      show |z 0| ^ 3 = |z 0| * z 0 ^ 2 by rw [← sq_abs]; ring]
    have hfrac : |z 0| * z 0 ^ 2 / (z 0 ^ 2 + z 1 ^ 2) ≤ |z 0| := by
      rw [div_le_iff₀ hpos]; nlinarith [abs_nonneg (z 0), sq_nonneg (z 1)]
    exact hfrac.trans (by simpa using PiLp.norm_apply_le z 0)

/-- `planarHomogeneousCusp` is continuous on the entire plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_planarHomogeneousCusp : Continuous planarHomogeneousCusp := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun w hw ↦ ?_⟩
    rw [planarHomogeneousCusp_zero, Real.dist_eq, sub_zero]
    exact (abs_planarHomogeneousCusp_le_norm w).trans_lt (by simpa [dist_zero_right] using hw)
  · have hden_pos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
      have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm
    have hcont_coord : ∀ i : Fin 2, Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) :=
      fun i ↦ PiLp.continuous_apply 2 _ i
    exact (((hcont_coord 0).pow 3).continuousAt).div
      ((((hcont_coord 0).pow 2).add ((hcont_coord 1).pow 2)).continuousAt) hden_pos.ne'

/-- At the origin, `planarHomogeneousCusp` has directional derivative `planarHomogeneousCusp v`
along every vector `v : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasLineDerivAt_planarHomogeneousCusp_zero (v : EuclideanSpace ℝ (Fin 2)) :
    HasLineDerivAt ℝ planarHomogeneousCusp (planarHomogeneousCusp v) 0 v := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t * planarHomogeneousCusp v) (planarHomogeneousCusp v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (planarHomogeneousCusp v)
  have heq : (fun t : ℝ ↦ planarHomogeneousCusp (0 + t • v)) =
      fun t : ℝ ↦ t * planarHomogeneousCusp v := by
    ext t; rw [zero_add, planarHomogeneousCusp_smul]
  rw [HasLineDerivAt, heq]; exact hlin

/-- Despite being globally continuous and possessing directional derivatives in all directions at
`0`, `planarHomogeneousCusp` is not Gâteaux differentiable at `0`. -/
theorem not_gateauxDifferentiableAt_planarHomogeneousCusp_zero :
    ¬ GateauxDifferentiableAt ℝ planarHomogeneousCusp 0 := by
  rintro ⟨L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀ : L e₀ = 1 := by
    rw [(hL e₀).unique (hasLineDerivAt_planarHomogeneousCusp_zero e₀)]
    simp [planarHomogeneousCusp_apply, e₀]
  have he₁ : L e₁ = 0 := by
    rw [(hL e₁).unique (hasLineDerivAt_planarHomogeneousCusp_zero e₁)]
    simp [planarHomogeneousCusp_apply, e₁]
  have he₀₁ : L (e₀ + e₁) = 1 / 2 := by
    rw [(hL (e₀ + e₁)).unique (hasLineDerivAt_planarHomogeneousCusp_zero (e₀ + e₁))]
    simp [planarHomogeneousCusp_apply, e₀, e₁]; norm_num
  linarith [map_add L e₀ e₁]

/-- No continuous linear map `L` is a Gâteaux derivative of `planarHomogeneousCusp` at `0`
(negative witness for `HasGateauxDerivAt` on `EuclideanSpace ℝ (Fin 2)`). -/
theorem not_hasGateauxDerivAt_planarHomogeneousCusp_zero (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ¬ HasGateauxDerivAt planarHomogeneousCusp L 0 :=
  fun hL ↦ not_gateauxDifferentiableAt_planarHomogeneousCusp_zero ⟨L, hL⟩

/-- No continuous linear map `L` is a Gâteaux derivative of `planarHomogeneousCusp` within
`Metric.ball 0 1` at `0` (negative witness for `HasGateauxDerivWithinAt`). -/
theorem not_hasGateauxDerivWithinAt_planarHomogeneousCusp_zero
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ¬ HasGateauxDerivWithinAt planarHomogeneousCusp L (Metric.ball 0 1) 0 :=
  fun hL ↦ not_hasGateauxDerivAt_planarHomogeneousCusp_zero L
    (hL.hasGateauxDerivAt (Metric.ball_mem_nhds 0 zero_lt_one))

/-- `planarHomogeneousCusp` is not Gâteaux differentiable within `Metric.ball 0 1` at `0`
(negative witness for `GateauxDifferentiableWithinAt`). -/
theorem not_gateauxDifferentiableWithinAt_planarHomogeneousCusp_zero :
    ¬ GateauxDifferentiableWithinAt ℝ planarHomogeneousCusp (Metric.ball 0 1) 0 :=
  fun ⟨L, hL⟩ ↦ not_hasGateauxDerivWithinAt_planarHomogeneousCusp_zero L hL

/-- Planar parabolic ridge $g(z_0, z_1) = z_0^3 z_1 / (z_0^4 + z_1^2)$ on
`EuclideanSpace ℝ (Fin 2)` (taking the value `0` at `0`). It is continuous at `0` and Gâteaux
differentiable at `0` with Gâteaux derivative `0`, yet fails to be Fréchet differentiable at `0`
along the parabola $z_1 = z_0^2$. -/
noncomputable def planarParabolicRidge (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0) ^ 3 * (z 1) / ((z 0) ^ 4 + (z 1) ^ 2)

/-- Pointwise formula for `planarParabolicRidge`. -/
@[simp, grind =]
theorem planarParabolicRidge_apply (z : EuclideanSpace ℝ (Fin 2)) :
    planarParabolicRidge z = (z 0) ^ 3 * (z 1) / ((z 0) ^ 4 + (z 1) ^ 2) := rfl

/-- `planarParabolicRidge` vanishes at the origin `0`. -/
@[simp high]
theorem planarParabolicRidge_zero : planarParabolicRidge 0 = 0 := by simp

/-- AM--GM bound $|g(z_0, z_1)| \le |z_0| / 2$ for `planarParabolicRidge`. -/
theorem abs_planarParabolicRidge_le (z : EuclideanSpace ℝ (Fin 2)) :
    |planarParabolicRidge z| ≤ |z 0| / 2 := by
  rw [planarParabolicRidge_apply]
  rcases eq_or_lt_of_le (by positivity : 0 ≤ z 0 ^ 4 + z 1 ^ 2) with h0 | hpos
  · have h4 : z 0 ^ 4 = 0 := le_antisymm (by linarith [sq_nonneg (z 1)]) (by positivity)
    simp [(pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h4]
  · rw [abs_div, abs_of_pos hpos, abs_mul, abs_pow, div_le_div_iff₀ hpos two_pos]
    have h2ab : 2 * (z 0 ^ 2 * |z 1|) ≤ z 0 ^ 4 + z 1 ^ 2 := by
      have h1 : |z 1| ^ 2 = z 1 ^ 2 := sq_abs _
      nlinarith [sq_nonneg (z 0 ^ 2 - |z 1|)]
    have h3 : |z 0| ^ 3 * |z 1| * 2 = |z 0| * (2 * (z 0 ^ 2 * |z 1|)) := by
      calc |z 0| ^ 3 * |z 1| * 2 = |z 0| * (|z 0| ^ 2 * |z 1| * 2) := by ring
        _ = |z 0| * (2 * (z 0 ^ 2 * |z 1|)) := by rw [sq_abs]; ring
    rw [h3]; exact mul_le_mul_of_nonneg_left h2ab (abs_nonneg _)

/-- `planarParabolicRidge` is continuous at the origin `0`. -/
theorem continuousAt_planarParabolicRidge_zero : ContinuousAt planarParabolicRidge 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  rw [planarParabolicRidge_zero, Real.dist_eq, sub_zero]
  have h2 : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 0
  have h3 : ‖z‖ < ε := by simpa [dist_zero_right] using hz
  linarith [abs_planarParabolicRidge_le z, abs_nonneg (z 0)]

/-- `planarParabolicRidge` is continuous on the entire plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_planarParabolicRidge : Continuous planarParabolicRidge := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact continuousAt_planarParabolicRidge_zero
  · have hden_pos : 0 < z 0 ^ 4 + z 1 ^ 2 := by
      have hcoord : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra! h
        apply hz
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      rcases hcoord with h0 | h1 <;> positivity
    have hcont_coord : ∀ i : Fin 2, Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) :=
      fun i ↦ PiLp.continuous_apply 2 _ i
    exact ((((hcont_coord 0).pow 3).mul (hcont_coord 1)).continuousAt).div
      ((((hcont_coord 0).pow 4).add ((hcont_coord 1).pow 2)).continuousAt) hden_pos.ne'

/-- `planarParabolicRidge` has Gâteaux derivative `0` at the origin `0`. -/
theorem hasGateauxDerivAt_planarParabolicRidge_zero :
    HasGateauxDerivAt planarParabolicRidge (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  intro v
  rw [zero_apply, hasLineDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, planarParabolicRidge_zero, sub_zero, smul_eq_mul]
  rcases eq_or_ne (v 1) 0 with hv1 | hv1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _ using by simp [planarParabolicRidge_apply, hv1]
  · have hcont : ContinuousAt (fun t : ℝ ↦ t * (v 0) ^ 3 * (v 1) /
        (t ^ 2 * (v 0) ^ 4 + (v 1) ^ 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [pow_ne_zero 2 hv1])
    have hlim : Tendsto (fun t : ℝ ↦ t * (v 0) ^ 3 * (v 1) /
        (t ^ 2 * (v 0) ^ 4 + (v 1) ^ 2)) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [planarParabolicRidge_apply, PiLp.smul_apply, smul_eq_mul]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [ht, ht2]

/-- `planarParabolicRidge` is Gâteaux differentiable at the origin `0`. -/
theorem gateauxDifferentiableAt_planarParabolicRidge_zero :
    GateauxDifferentiableAt ℝ planarParabolicRidge 0 :=
  hasGateauxDerivAt_planarParabolicRidge_zero.gateauxDifferentiableAt

/-- Despite being continuous and Gâteaux differentiable at `0`, `planarParabolicRidge` is not
Fréchet differentiable at `0`. -/
theorem not_differentiableAt_planarParabolicRidge_zero :
    ¬ DifferentiableAt ℝ planarParabolicRidge 0 := by
  intro hdiff
  have hfderiv : fderiv ℝ planarParabolicRidge 0 = 0 := by
    rw [← hdiff.gateauxDeriv_eq_fderiv, hasGateauxDerivAt_planarParabolicRidge_zero.gateauxDeriv]
  have hf := hdiff.hasFDerivAt
  rw [hfderiv, hasFDerivAt_iff_isLittleO, isLittleO_iff] at hf
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hf (c := (1 / 4 : ℝ)) (by norm_num))
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_δ2 : t ≤ δ / 2 := min_le_left _ _
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t ^ 2]
  have hz_norm_sq : ‖z‖ ^ 2 = t ^ 2 + t ^ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [z]; ring
  have ht4_le : t ^ 4 ≤ (1 / 4) * t ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 / 4 := (sq_le_sq' (by linarith) ht_le_half).trans_eq (by norm_num)
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ (1 / 4) * t ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
  have hz_mem : z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    have hsq : ‖z‖ ^ 2 < δ ^ 2 := by
      have h1 : t ^ 2 ≤ (δ / 2) ^ 2 := sq_le_sq' (by linarith) ht_le_δ2
      linarith [sq_pos_of_pos hδ_pos]
    have hlt : ‖z‖ < δ := by nlinarith [norm_nonneg z, hδ_pos]
    simpa [dist_zero_right] using hlt
  have hz_val : planarParabolicRidge z = t / 2 := by
    simp only [planarParabolicRidge_apply, z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
    calc t ^ 3 * (t ^ 2) / (t ^ 4 + (t ^ 2) ^ 2)
      _ = (t * t ^ 4) / (2 * t ^ 4) := by ring_nf
      _ = t / 2 := by field_simp [ht4_pos.ne']
  have hz_ineq := hδ z hz_mem
  rw [planarParabolicRidge_zero, sub_zero, zero_apply, sub_zero, sub_zero,
    Real.norm_eq_abs, hz_val, abs_of_pos (half_pos ht_pos)] at hz_ineq
  have hnorm_le : ‖z‖ ≤ (3 / 2) * t := by
    have hsq : ‖z‖ ^ 2 ≤ ((3 / 2) * t) ^ 2 := by rw [hz_norm_sq]; nlinarith [ht4_le, sq_nonneg t]
    nlinarith [norm_nonneg z, ht_pos]
  linarith

/-- Positive witness for `HasGateauxDerivWithinAt` on `Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin 2)`: the coordinate projection has itself as Gâteaux derivative at `0`. -/
theorem hasGateauxDerivWithinAt_proj_ball_zero :
    HasGateauxDerivWithinAt (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (Metric.ball 0 1) 0 :=
  (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasGateauxDerivAt.hasGateauxDerivWithinAt (Metric.ball 0 1)

/-- Positive witness for `GateauxDifferentiableWithinAt` on `Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem gateauxDifferentiableWithinAt_proj_ball_zero :
    GateauxDifferentiableWithinAt ℝ
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (Metric.ball 0 1) 0 :=
  hasGateauxDerivWithinAt_proj_ball_zero.gateauxDifferentiableWithinAt

/-- Non-vacuous positive witness on `EuclideanSpace ℝ (Fin 2)`: there exists a map that is Gâteaux
differentiable at `0` with nonzero Gâteaux derivative. -/
theorem exists_gateauxDifferentiableAt_and_ne_zero :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      GateauxDifferentiableAt ℝ f 0 ∧ gateauxDeriv ℝ f 0 ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨L, L.hasGateauxDerivAt.gateauxDifferentiableAt, ?_⟩
  rw [L.gateauxDeriv]
  intro hL
  have h1 : L (WithLp.toLp 2 ![1, 0]) = 0 := by rw [hL]; rfl
  simp [L] at h1

/-- Non-vacuous separation witness on `EuclideanSpace ℝ (Fin 2)`: there exists a real-valued map
continuous at `0` and Gâteaux differentiable at `0` that is not Fréchet differentiable at `0`. -/
theorem exists_continuousAt_gateauxDifferentiableAt_and_not_differentiableAt :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContinuousAt f 0 ∧ GateauxDifferentiableAt ℝ f 0 ∧ ¬ DifferentiableAt ℝ f 0 :=
  ⟨planarParabolicRidge, continuousAt_planarParabolicRidge_zero,
    gateauxDifferentiableAt_planarParabolicRidge_zero,
    not_differentiableAt_planarParabolicRidge_zero⟩

end Counterexamples
