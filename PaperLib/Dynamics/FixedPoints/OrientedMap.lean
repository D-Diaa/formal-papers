module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Oriented Maps, Fréchet Jacobians, and Character-Twisted Fiber Degrees

This module formalizes oriented maps $\psi : X \to Y$ (`Dynamics.OrientedMap`) equipped with a
Jacobian determinant function $J_\psi : X \to \mathbb{R}$ and a character orientation function
$\Phi : X \to \mathbb{R}$, their local ambient, character, and dual `SignType` signs built on
`SignType.sign`, multiplicative composition, regular and orientation-regular values, finite fiber
degrees (`Dynamics.OrientedMap.ambientFiberDegree`, `Dynamics.OrientedMap.charFiberDegree`) with
saturated-bound rigidity and modulo-$2$ parity, finite-dimensional Fréchet Jacobian determinant
compatibility (`Dynamics.OrientedMap.ofNormed`, `Dynamics.OrientedMap.IsFrechetOriented`) with
chain-rule closure, and the concrete quadratic fold map (`Dynamics.OrientedMap.foldMap`).

## Main declarations

- `Dynamics.OrientedMap`: oriented map bundling `toFun : X → Y`, `jacobian : X → ℝ`, and
  `orientFun : X → ℝ`.
- `Dynamics.OrientedMap.ramificationLocus`, `Dynamics.OrientedMap.orientZeroLocus`,
  `Dynamics.OrientedMap.IsUnramifiedAt`, `Dynamics.OrientedMap.IsOrientRegularAt`: ramification and
  orientation zero loci and pointwise regularity predicates.
- `Dynamics.OrientedMap.ambientSign`, `Dynamics.OrientedMap.charSign`,
  `Dynamics.OrientedMap.dualSign`, `Dynamics.OrientedMap.withOrientFun`,
  `Dynamics.OrientedMap.normalizeAt`, `Dynamics.OrientedMap.comp`: local signs, dual-orientation
  replacement, reference-point normalization, and multiplicative composition.
- `Dynamics.OrientedMap.fiber`, `Dynamics.OrientedMap.IsRegularValue`,
  `Dynamics.OrientedMap.IsOrientRegularValue`, `Dynamics.OrientedMap.ambientFiberDegree`,
  `Dynamics.OrientedMap.charFiberDegree`, `Dynamics.OrientedMap.localDegreeOfFiniteFiber`,
  `Dynamics.OrientedMap.abs_charFiberDegree_le_card`,
  `Dynamics.OrientedMap.isOrientRegularValue_of_abs_eq_card`,
  `Dynamics.OrientedMap.charSign_eq_of_abs_eq_card`,
  `Dynamics.OrientedMap.charFiberDegree_modEq_card`: fibers, regular values, finite fiber degrees,
  multiplicity tightness, and parity modulo $2$.
- `Dynamics.OrientedMap.ofNormed`, `Dynamics.OrientedMap.IsFrechetOriented`,
  `Dynamics.OrientedMap.instIsFrechetOrientedComp`, `Dynamics.OrientedMap.foldMap`: canonical
  Fréchet-oriented maps on finite-dimensional real normed spaces, chain-rule closure, and quadratic
  fold non-vacuity witnesses.
-/

@[expose] public section

namespace Dynamics

section SignTypeProperties

/-- Any nonzero element of `SignType` squares to $1$. -/
theorem _root_.SignType.mul_self_of_ne_zero {s : SignType} (hs : s ≠ 0) :
    s * s = 1 := by
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · rfl
  · exact False.elim (hs rfl)
  · rfl

/-- The integer cast of any `SignType` has absolute value at most $1$. -/
theorem _root_.SignType.abs_coe_int_le_one (s : SignType) :
    |(s : ℤ)| ≤ 1 := by
  rcases SignType.trichotomy s with rfl | rfl | rfl <;> decide

/-- The integer cast of `s : SignType` has absolute value $1$ if and only if $s \ne 0$. -/
theorem _root_.SignType.abs_coe_int_eq_one_iff (s : SignType) :
    |(s : ℤ)| = 1 ↔ s ≠ 0 := by
  rcases SignType.trichotomy s with rfl | rfl | rfl <;> decide

/-- The integer cast of any nonzero `SignType` is congruent to $1$ modulo $2$. -/
theorem _root_.SignType.coe_int_modEq_one_of_ne_zero {s : SignType} (hs : s ≠ 0) :
    (s : ℤ) ≡ 1 [ZMOD 2] := by
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · decide
  · exact False.elim (hs rfl)
  · decide

end SignTypeProperties

section OrientedMapsAndFiberDegree

/-- An oriented map $M = (\psi, J_\psi, \Phi)$ from $X$ to $Y$ consists of an underlying map
`toFun : X → Y`, its Jacobian determinant function `jacobian : X → ℝ` relative to fixed ambient
orientations, and a real-valued character orientation function `orientFun : X → ℝ`. -/
@[ext]
structure OrientedMap (X Y : Type*) where
  /-- The underlying map $\psi : X \to Y$. -/
  toFun : X → Y
  /-- The Jacobian determinant $J_\psi : X \to \mathbb{R}$ relative to ambient orientations. -/
  jacobian : X → ℝ
  /-- The real-valued character orientation function $\Phi : X \to \mathbb{R}$. -/
  orientFun : X → ℝ

namespace OrientedMap

variable {X Y Z : Type*}

/-- Underlying map projection of `OrientedMap.mk`. -/
@[simp]
theorem mk_toFun (f : X → Y) (J Φ : X → ℝ) (x : X) :
    (OrientedMap.mk f J Φ).toFun x = f x :=
  rfl

/-- Jacobian projection of `OrientedMap.mk`. -/
@[simp]
theorem mk_jacobian (f : X → Y) (J Φ : X → ℝ) (x : X) :
    (OrientedMap.mk f J Φ).jacobian x = J x :=
  rfl

/-- Orientation-function projection of `OrientedMap.mk`. -/
@[simp]
theorem mk_orientFun (f : X → Y) (J Φ : X → ℝ) (x : X) :
    (OrientedMap.mk f J Φ).orientFun x = Φ x :=
  rfl

/-- The ramification locus $R = \{x \in X \mid J_\psi(x) = 0\}$ of an oriented map $M$. -/
def ramificationLocus (M : OrientedMap X Y) : Set X :=
  {x : X | M.jacobian x = 0}

/-- Definitional equality for `OrientedMap.ramificationLocus`. -/
theorem ramificationLocus_def (M : OrientedMap X Y) :
    M.ramificationLocus = {x : X | M.jacobian x = 0} :=
  rfl

/-- Membership characterization for `OrientedMap.ramificationLocus`. -/
@[simp, grind =]
theorem mem_ramificationLocus_iff (M : OrientedMap X Y) (x : X) :
    x ∈ M.ramificationLocus ↔ M.jacobian x = 0 :=
  Iff.rfl

/-- The zero locus $Z = \{x \in X \mid \Phi(x) = 0\}$ of the character orientation function of
$M$. -/
def orientZeroLocus (M : OrientedMap X Y) : Set X :=
  {x : X | M.orientFun x = 0}

/-- Definitional equality for `OrientedMap.orientZeroLocus`. -/
theorem orientZeroLocus_def (M : OrientedMap X Y) :
    M.orientZeroLocus = {x : X | M.orientFun x = 0} :=
  rfl

/-- Membership characterization for `OrientedMap.orientZeroLocus`. -/
@[simp, grind =]
theorem mem_orientZeroLocus_iff (M : OrientedMap X Y) (x : X) :
    x ∈ M.orientZeroLocus ↔ M.orientFun x = 0 :=
  Iff.rfl

/-- A point $x \in X$ is unramified for $M$ if $J_\psi(x) \ne 0$. -/
def IsUnramifiedAt (M : OrientedMap X Y) (x : X) : Prop :=
  M.jacobian x ≠ 0

/-- Definitional equality for `OrientedMap.IsUnramifiedAt`. -/
theorem isUnramifiedAt_def (M : OrientedMap X Y) (x : X) :
    M.IsUnramifiedAt x = (M.jacobian x ≠ 0) :=
  rfl

/-- Characterization of `OrientedMap.IsUnramifiedAt` as nonvanishing of the Jacobian. -/
@[simp, grind =]
theorem isUnramifiedAt_iff (M : OrientedMap X Y) (x : X) :
    M.IsUnramifiedAt x ↔ M.jacobian x ≠ 0 :=
  Iff.rfl

/-- A point $x \in X$ is unramified for $M$ if and only if it lies outside `M.ramificationLocus`. -/
theorem isUnramifiedAt_iff_not_mem_ramificationLocus (M : OrientedMap X Y) (x : X) :
    M.IsUnramifiedAt x ↔ x ∉ M.ramificationLocus :=
  Iff.rfl

/-- A point $x \in X$ is orientation-regular for $M$ if $\Phi(x) \ne 0$. -/
def IsOrientRegularAt (M : OrientedMap X Y) (x : X) : Prop :=
  M.orientFun x ≠ 0

/-- Definitional equality for `OrientedMap.IsOrientRegularAt`. -/
theorem isOrientRegularAt_def (M : OrientedMap X Y) (x : X) :
    M.IsOrientRegularAt x = (M.orientFun x ≠ 0) :=
  rfl

/-- Characterization of `OrientedMap.IsOrientRegularAt` as nonvanishing of `M.orientFun`. -/
@[simp, grind =]
theorem isOrientRegularAt_iff (M : OrientedMap X Y) (x : X) :
    M.IsOrientRegularAt x ↔ M.orientFun x ≠ 0 :=
  Iff.rfl

/-- A point $x \in X$ is orientation-regular for $M$ if and only if it lies outside
`M.orientZeroLocus`. -/
theorem isOrientRegularAt_iff_not_mem_orientZeroLocus (M : OrientedMap X Y) (x : X) :
    M.IsOrientRegularAt x ↔ x ∉ M.orientZeroLocus :=
  Iff.rfl

/-- The ambient sign $\mathrm{sgn}^\circ(x) = \mathrm{sign}(J_\psi(x)) \in \mathrm{SignType}$ of a
point $x \in X$ relative to the ambient orientations. -/
noncomputable def ambientSign (M : OrientedMap X Y) (x : X) : SignType :=
  SignType.sign (M.jacobian x)

/-- Definitional equality for `OrientedMap.ambientSign`. -/
theorem ambientSign_def (M : OrientedMap X Y) :
    M.ambientSign = fun x ↦ SignType.sign (M.jacobian x) :=
  rfl

/-- Pointwise evaluation formula for `OrientedMap.ambientSign`. -/
@[simp, grind =]
theorem ambientSign_apply (M : OrientedMap X Y) (x : X) :
    M.ambientSign x = SignType.sign (M.jacobian x) :=
  rfl

/-- The local character sign
$\mathrm{sgn}(x) = \mathrm{sign}(\Phi(x)) \cdot \mathrm{sign}(J_\psi(x)) \in \mathrm{SignType}$ of
$x \in X$ relative to the character orientation induced by $\Phi$. -/
noncomputable def charSign (M : OrientedMap X Y) (x : X) : SignType :=
  SignType.sign (M.orientFun x) * SignType.sign (M.jacobian x)

/-- Definitional equality for `OrientedMap.charSign`. -/
theorem charSign_def (M : OrientedMap X Y) :
    M.charSign = fun x ↦ SignType.sign (M.orientFun x) * SignType.sign (M.jacobian x) :=
  rfl

/-- Pointwise evaluation formula for `OrientedMap.charSign`. -/
@[simp, grind =]
theorem charSign_apply (M : OrientedMap X Y) (x : X) :
    M.charSign x = SignType.sign (M.orientFun x) * SignType.sign (M.jacobian x) :=
  rfl

/-- At any point $x \in X$, the character sign equals
`SignType.sign (M.orientFun x * M.jacobian x)`. -/
theorem charSign_eq_sign_mul (M : OrientedMap X Y) (x : X) :
    M.charSign x = SignType.sign (M.orientFun x * M.jacobian x) :=
  (sign_mul (M.orientFun x) (M.jacobian x)).symm

/-- The local dual character sign
$\mathrm{sgn}^*(x) = \mathrm{sign}(\Phi^*(x)) \cdot \mathrm{sign}(J_\psi(x))$ relative to a dual
orientation function $\Phi^* : X \to \mathbb{R}$. -/
noncomputable def dualSign (M : OrientedMap X Y) (Φstar : X → ℝ) (x : X) : SignType :=
  SignType.sign (Φstar x) * SignType.sign (M.jacobian x)

/-- Definitional equality for `OrientedMap.dualSign`. -/
theorem dualSign_def (M : OrientedMap X Y) (Φstar : X → ℝ) :
    M.dualSign Φstar = fun x ↦ SignType.sign (Φstar x) * SignType.sign (M.jacobian x) :=
  rfl

/-- Pointwise evaluation formula for `OrientedMap.dualSign`. -/
@[simp, grind =]
theorem dualSign_apply (M : OrientedMap X Y) (Φstar : X → ℝ) (x : X) :
    M.dualSign Φstar x = SignType.sign (Φstar x) * SignType.sign (M.jacobian x) :=
  rfl

/-- Outside the ramification locus, the product of the character sign `M.charSign x` and the dual
character sign `M.dualSign Φstar x` cancels the Jacobian sign and equals
`SignType.sign (M.orientFun x * Φstar x)`. -/
theorem charSign_mul_dualSign_of_isUnramifiedAt
    (M : OrientedMap X Y) (Φstar : X → ℝ) {x : X} (hx : M.IsUnramifiedAt x) :
    M.charSign x * M.dualSign Φstar x = SignType.sign (M.orientFun x * Φstar x) := by
  have hJ : SignType.sign (M.jacobian x) * SignType.sign (M.jacobian x) = 1 :=
    SignType.mul_self_of_ne_zero (sign_ne_zero.mpr hx)
  calc M.charSign x * M.dualSign Φstar x
    _ = (SignType.sign (M.orientFun x) * SignType.sign (Φstar x)) *
          (SignType.sign (M.jacobian x) * SignType.sign (M.jacobian x)) := by
        simp only [charSign_apply, dualSign_apply]
        ac_rfl
    _ = SignType.sign (M.orientFun x * Φstar x) := by
        rw [hJ, mul_one, ← sign_mul]

/-- Replacing the orientation function of $M$ by $\Phi^*$ yields the dual oriented map whose
`charSign` is `M.dualSign Φstar`. -/
@[simps]
def withOrientFun (M : OrientedMap X Y) (Φstar : X → ℝ) : OrientedMap X Y where
  toFun := M.toFun
  jacobian := M.jacobian
  orientFun := Φstar

/-- Definitional equality for `OrientedMap.withOrientFun`. -/
theorem withOrientFun_def (M : OrientedMap X Y) (Φstar : X → ℝ) :
    M.withOrientFun Φstar = ⟨M.toFun, M.jacobian, Φstar⟩ :=
  rfl

/-- The character sign of `M.withOrientFun Φstar` equals the dual character sign
`M.dualSign Φstar`. -/
theorem charSign_withOrientFun (M : OrientedMap X Y) (Φstar : X → ℝ) (x : X) :
    (M.withOrientFun Φstar).charSign x = M.dualSign Φstar x :=
  rfl

/-- Normalizing the ambient orientation of $X$ at a reference point $x_0 \in X$ multiplies the
Jacobian determinant by `(SignType.sign (M.jacobian x₀) : ℝ)` so that $\psi$ is locally
orientation-preserving at $x_0$ whenever $x_0$ is unramified. -/
@[simps]
noncomputable def normalizeAt (M : OrientedMap X Y) (x₀ : X) : OrientedMap X Y where
  toFun := M.toFun
  jacobian x := (SignType.sign (M.jacobian x₀) : ℝ) * M.jacobian x
  orientFun := M.orientFun

/-- Definitional equality for `OrientedMap.normalizeAt`. -/
theorem normalizeAt_def (M : OrientedMap X Y) (x₀ : X) :
    M.normalizeAt x₀ =
      ⟨M.toFun, fun x ↦ (SignType.sign (M.jacobian x₀) : ℝ) * M.jacobian x, M.orientFun⟩ :=
  rfl

/-- At any unramified reference point $x_0$, the normalized oriented map `M.normalizeAt x₀` has
ambient sign $1$ at $x_0$. -/
theorem ambientSign_normalizeAt_self
    (M : OrientedMap X Y) {x₀ : X} (hx₀ : M.IsUnramifiedAt x₀) :
    (M.normalizeAt x₀).ambientSign x₀ = 1 := by
  simp only [normalizeAt_jacobian, ambientSign_apply, sign_mul]
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · rw [sign_neg hneg]
    simp
  · rw [sign_pos hpos]
    simp

/-- At any unramified point $x \in X$, the ambient sign `M.ambientSign x` is $1$ or $-1$. -/
theorem ambientSign_eq_one_or_neg_one_of_isUnramifiedAt
    (M : OrientedMap X Y) {x : X} (hx : M.IsUnramifiedAt x) :
    M.ambientSign x = 1 ∨ M.ambientSign x = -1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · exact Or.inr (sign_neg hneg)
  · exact Or.inl (sign_pos hpos)

/-- At any point $x \in X$ that is both unramified and orientation-regular, the local character
sign `M.charSign x` is $1$ or $-1$. -/
theorem charSign_eq_one_or_neg_one
    (M : OrientedMap X Y) {x : X}
    (hJ : M.IsUnramifiedAt x) (hΦ : M.IsOrientRegularAt x) :
    M.charSign x = 1 ∨ M.charSign x = -1 := by
  rw [M.charSign_eq_sign_mul]
  rcases lt_or_gt_of_ne (mul_ne_zero hΦ hJ) with hneg | hpos
  · exact Or.inr (sign_neg hneg)
  · exact Or.inl (sign_pos hpos)

/-- Composition of oriented maps $M_2 : Y \to Z$ and $M_1 : X \to Y$, composing the underlying maps
and multiplying the Jacobian and orientation functions along `M₁.toFun`. -/
@[simps]
def comp (M₂ : OrientedMap Y Z) (M₁ : OrientedMap X Y) : OrientedMap X Z where
  toFun := M₂.toFun ∘ M₁.toFun
  jacobian x := M₂.jacobian (M₁.toFun x) * M₁.jacobian x
  orientFun x := M₂.orientFun (M₁.toFun x) * M₁.orientFun x

/-- Definitional equality for `OrientedMap.comp`. -/
theorem comp_def (M₂ : OrientedMap Y Z) (M₁ : OrientedMap X Y) :
    M₂.comp M₁ =
      ⟨M₂.toFun ∘ M₁.toFun,
        fun x ↦ M₂.jacobian (M₁.toFun x) * M₁.jacobian x,
        fun x ↦ M₂.orientFun (M₁.toFun x) * M₁.orientFun x⟩ :=
  rfl

/-- Multiplicativity of `OrientedMap.ambientSign` under `OrientedMap.comp`. -/
theorem ambientSign_comp (M₂ : OrientedMap Y Z) (M₁ : OrientedMap X Y) (x : X) :
    (M₂.comp M₁).ambientSign x = M₂.ambientSign (M₁.toFun x) * M₁.ambientSign x := by
  simp [ambientSign_apply, sign_mul]

/-- Multiplicativity of `OrientedMap.charSign` under `OrientedMap.comp`. -/
theorem charSign_comp (M₂ : OrientedMap Y Z) (M₁ : OrientedMap X Y) (x : X) :
    (M₂.comp M₁).charSign x = M₂.charSign (M₁.toFun x) * M₁.charSign x := by
  simp only [charSign_apply, comp_jacobian, comp_orientFun, sign_mul]
  ac_rfl

/-- A composite oriented map `M₂.comp M₁` is unramified at $x$ if and only if $M_1$ is unramified
at $x$ and $M_2$ is unramified at `M₁.toFun x`. -/
theorem isUnramifiedAt_comp_iff (M₂ : OrientedMap Y Z) (M₁ : OrientedMap X Y) (x : X) :
    (M₂.comp M₁).IsUnramifiedAt x ↔ M₂.IsUnramifiedAt (M₁.toFun x) ∧ M₁.IsUnramifiedAt x :=
  mul_ne_zero_iff

/-- A composite oriented map `M₂.comp M₁` is orientation-regular at $x$ if and only if $M_1$ is
orientation-regular at $x$ and $M_2$ is orientation-regular at `M₁.toFun x`. -/
theorem isOrientRegularAt_comp_iff (M₂ : OrientedMap Y Z) (M₁ : OrientedMap X Y) (x : X) :
    (M₂.comp M₁).IsOrientRegularAt x ↔
      M₂.IsOrientRegularAt (M₁.toFun x) ∧ M₁.IsOrientRegularAt x :=
  mul_ne_zero_iff

/-- The preimage fiber $\psi^{-1}(\{y\}) = \{x \in X \mid \psi(x) = y\}$ of a target value
$y \in Y$ under the underlying map `M.toFun`. -/
def fiber (M : OrientedMap X Y) (y : Y) : Set X :=
  M.toFun ⁻¹' {y}

/-- Definitional equality for `OrientedMap.fiber`. -/
theorem fiber_def (M : OrientedMap X Y) (y : Y) :
    M.fiber y = M.toFun ⁻¹' {y} :=
  rfl

/-- Membership characterization for `OrientedMap.fiber`. -/
@[simp, grind =]
theorem mem_fiber_iff (M : OrientedMap X Y) (y : Y) (x : X) :
    x ∈ M.fiber y ↔ M.toFun x = y :=
  Iff.rfl

/-- A target point $y \in Y$ is a regular value of $M$ if every point in its fiber `M.fiber y` is
unramified ($J_\psi(x) \ne 0$). -/
def IsRegularValue (M : OrientedMap X Y) (y : Y) : Prop :=
  ∀ x ∈ M.fiber y, M.IsUnramifiedAt x

/-- Definitional equality for `OrientedMap.IsRegularValue`. -/
theorem isRegularValue_def (M : OrientedMap X Y) (y : Y) :
    M.IsRegularValue y = ∀ x ∈ M.fiber y, M.IsUnramifiedAt x :=
  rfl

/-- Characterization of `OrientedMap.IsRegularValue` via unramified fiber points. -/
@[simp, grind =]
theorem isRegularValue_iff (M : OrientedMap X Y) (y : Y) :
    M.IsRegularValue y ↔ ∀ x ∈ M.fiber y, M.IsUnramifiedAt x :=
  Iff.rfl

/-- A target point $y \in Y$ is an orientation-regular value of $M$ if every point in its fiber
`M.fiber y` is both unramified and orientation-regular. -/
def IsOrientRegularValue (M : OrientedMap X Y) (y : Y) : Prop :=
  ∀ x ∈ M.fiber y, M.IsUnramifiedAt x ∧ M.IsOrientRegularAt x

/-- Definitional equality for `OrientedMap.IsOrientRegularValue`. -/
theorem isOrientRegularValue_def (M : OrientedMap X Y) (y : Y) :
    M.IsOrientRegularValue y = ∀ x ∈ M.fiber y, M.IsUnramifiedAt x ∧ M.IsOrientRegularAt x :=
  rfl

/-- Characterization of `OrientedMap.IsOrientRegularValue` via unramified, orientation-regular
fiber points. -/
@[simp, grind =]
theorem isOrientRegularValue_iff (M : OrientedMap X Y) (y : Y) :
    M.IsOrientRegularValue y ↔ ∀ x ∈ M.fiber y, M.IsUnramifiedAt x ∧ M.IsOrientRegularAt x :=
  Iff.rfl

/-- Every orientation-regular value of $M$ is a regular value of $M$. -/
theorem isRegularValue_of_isOrientRegularValue
    {M : OrientedMap X Y} {y : Y} (hy : M.IsOrientRegularValue y) :
    M.IsRegularValue y :=
  fun x hx ↦ (hy x hx).1

/-- The untwisted ambient mapping degree $\sum_{x \in F} \mathrm{sgn}^\circ(x) \in \mathbb{Z}$
summed over a finite subset $F \subseteq X$. -/
noncomputable def ambientFiberDegree (M : OrientedMap X Y) (F : Finset X) : ℤ :=
  ∑ x ∈ F, (M.ambientSign x : ℤ)

/-- Evaluation formula for `OrientedMap.ambientFiberDegree`. -/
@[simp, grind =]
theorem ambientFiberDegree_apply (M : OrientedMap X Y) (F : Finset X) :
    M.ambientFiberDegree F = ∑ x ∈ F, (M.ambientSign x : ℤ) :=
  rfl

/-- The character-twisted mapping degree $\sum_{x \in F} \mathrm{sgn}(x) \in \mathbb{Z}$ summed
over a finite subset $F \subseteq X$. -/
noncomputable def charFiberDegree (M : OrientedMap X Y) (F : Finset X) : ℤ :=
  ∑ x ∈ F, (M.charSign x : ℤ)

/-- Evaluation formula for `OrientedMap.charFiberDegree`. -/
@[simp, grind =]
theorem charFiberDegree_apply (M : OrientedMap X Y) (F : Finset X) :
    M.charFiberDegree F = ∑ x ∈ F, (M.charSign x : ℤ) :=
  rfl

/-- The character-twisted local mapping degree
$\deg_\Phi(M, y) = \sum_{x \in \psi^{-1}(\{y\})} \mathrm{sgn}(x)$ over a finite preimage fiber
`M.fiber y`. -/
noncomputable def localDegreeOfFiniteFiber
    (M : OrientedMap X Y) (y : Y) (hf : (M.fiber y).Finite) : ℤ :=
  M.charFiberDegree hf.toFinset

/-- Evaluation formula for `OrientedMap.localDegreeOfFiniteFiber`. -/
@[simp, grind =]
theorem localDegreeOfFiniteFiber_apply
    (M : OrientedMap X Y) (y : Y) (hf : (M.fiber y).Finite) :
    M.localDegreeOfFiniteFiber y hf = M.charFiberDegree hf.toFinset :=
  rfl

/-- Triangle inequality / multiplicity bound for the ambient fiber degree: the absolute value of
`M.ambientFiberDegree F` never exceeds `#F`. -/
theorem abs_ambientFiberDegree_le_card (M : OrientedMap X Y) (F : Finset X) :
    |M.ambientFiberDegree F| ≤ F.card := by
  calc |M.ambientFiberDegree F|
    _ ≤ ∑ x ∈ F, |(M.ambientSign x : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ F, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ SignType.abs_coe_int_le_one _
    _ = F.card := by simp

/-- Triangle inequality / multiplicity bound: the absolute value of `M.charFiberDegree F` never
exceeds `#F`. -/
theorem abs_charFiberDegree_le_card (M : OrientedMap X Y) (F : Finset X) :
    |M.charFiberDegree F| ≤ F.card := by
  calc |M.charFiberDegree F|
    _ ≤ ∑ x ∈ F, |(M.charSign x : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ F, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ SignType.abs_coe_int_le_one _
    _ = F.card := by simp

/-- Tightness of the fiberwise degree bound: if `F` equals the fiber `M.fiber y` and
`|M.charFiberDegree F| = F.card`, then $y$ is an orientation-regular value (every
$x \in \psi^{-1}(\{y\})$ is both unramified and orientation-regular). -/
theorem isOrientRegularValue_of_abs_eq_card
    {M : OrientedMap X Y} {y : Y} {F : Finset X} (hF : (F : Set X) = M.fiber y)
    (heq : |M.charFiberDegree F| = F.card) :
    M.IsOrientRegularValue y := by
  intro x hx
  have hxF : x ∈ F := Finset.mem_coe.mp (hF.symm ▸ hx)
  have hle1 : |M.charFiberDegree F| ≤ ∑ z ∈ F, |(M.charSign z : ℤ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hle2 : ∑ z ∈ F, |(M.charSign z : ℤ)| ≤ ∑ z ∈ F, (1 : ℤ) :=
    Finset.sum_le_sum fun z _ ↦ SignType.abs_coe_int_le_one _
  have hsum : ∑ z ∈ F, |(M.charSign z : ℤ)| = ∑ z ∈ F, (1 : ℤ) := by
    have hcard : (∑ z ∈ F, (1 : ℤ)) = F.card := by simp
    omega
  have hall := (Finset.sum_eq_sum_iff_of_le fun z _ ↦ SignType.abs_coe_int_le_one _).mp hsum x hxF
  have hnz : M.charSign x ≠ 0 := (SignType.abs_coe_int_eq_one_iff _).mp hall
  rw [M.charSign_eq_sign_mul, sign_ne_zero] at hnz
  exact ⟨right_ne_zero_of_mul hnz, left_ne_zero_of_mul hnz⟩

/-- Tightness sign coherence: if `|M.charFiberDegree F| = F.card`, then every pair of points
$x_1, x_2 \in F$ carries the exact same local character sign. -/
theorem charSign_eq_of_abs_eq_card
    {M : OrientedMap X Y} {F : Finset X} (heq : |M.charFiberDegree F| = F.card)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F) :
    M.charSign x₁ = M.charSign x₂ := by
  classical
  by_contra hne
  have hpair : ({x₁, x₂} : Finset X) ⊆ F :=
    Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hx₂)
  have hx12 : x₁ ≠ x₂ := fun h ↦ hne (h ▸ rfl)
  have hle1 : |M.charFiberDegree F| ≤
      |∑ z ∈ {x₁, x₂}, (M.charSign z : ℤ)| + ∑ z ∈ F \ {x₁, x₂}, |(M.charSign z : ℤ)| := by
    rw [charFiberDegree_apply, ← Finset.sum_sdiff hpair, add_comm]
    exact (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
  have hpair_lt : |∑ z ∈ ({x₁, x₂} : Finset X), (M.charSign z : ℤ)| ≤ 1 := by
    rw [Finset.sum_pair hx12]
    rcases SignType.trichotomy (M.charSign x₁) with h1 | h1 | h1 <;>
      rcases SignType.trichotomy (M.charSign x₂) with h2 | h2 | h2
    all_goals try exact False.elim (hne (h1.trans h2.symm))
    all_goals rw [h1, h2]; decide
  have hrest : ∑ z ∈ F \ {x₁, x₂}, |(M.charSign z : ℤ)| ≤ (F \ {x₁, x₂}).card := by
    calc ∑ z ∈ F \ {x₁, x₂}, |(M.charSign z : ℤ)|
      _ ≤ ∑ z ∈ F \ {x₁, x₂}, (1 : ℤ) :=
          Finset.sum_le_sum fun z _ ↦ SignType.abs_coe_int_le_one _
      _ = (F \ {x₁, x₂}).card := by simp
  have hcard_split : (F \ {x₁, x₂}).card + 2 = F.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hpair
    rwa [Finset.card_pair hx12] at hc
  omega

/-- Parity congruence: over any orientation-regular value $y$ with finite fiber `↑F = M.fiber y`,
the character-twisted degree `M.charFiberDegree F` is congruent modulo $2$ to `#F`. -/
theorem charFiberDegree_modEq_card
    {M : OrientedMap X Y} {y : Y} {F : Finset X}
    (hF : (F : Set X) = M.fiber y) (hy : M.IsOrientRegularValue y) :
    M.charFiberDegree F ≡ F.card [ZMOD 2] := by
  classical
  have hterm : ∀ x ∈ F, (M.charSign x : ℤ) ≡ 1 [ZMOD 2] := by
    intro x hxF
    have hreg := hy x (hF ▸ Finset.mem_coe.mpr hxF)
    have hnz : M.charSign x ≠ 0 := by
      rw [M.charSign_eq_sign_mul, sign_ne_zero]
      exact mul_ne_zero hreg.2 hreg.1
    exact SignType.coe_int_modEq_one_of_ne_zero hnz
  have hmod : ∀ s : Finset X, (∀ x ∈ s, (M.charSign x : ℤ) ≡ 1 [ZMOD 2]) →
      ∑ x ∈ s, (M.charSign x : ℤ) ≡ s.card [ZMOD 2] := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; rfl
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
        add_comm (s.card : ℤ) 1]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
  exact hmod F hterm

end OrientedMap

end OrientedMapsAndFiberDegree

section NormedJacobianCompatibility

namespace OrientedMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixin predicate expressing that an oriented map $M : E \to E$ on a finite-dimensional real
normed space $E$ has a Fréchet-differentiable underlying map `M.toFun` whose Jacobian function
`M.jacobian` equals the determinant `LinearMap.det (fderiv ℝ M.toFun x : E →ₗ[ℝ] E)` at every
$x \in E$. -/
class IsFrechetOriented [FiniteDimensional ℝ E] (M : OrientedMap E E) : Prop where
  /-- Fréchet differentiability of the underlying map `M.toFun` on $E$. -/
  differentiable : Differentiable ℝ M.toFun
  /-- Agreement of `M.jacobian x` with the determinant of `fderiv ℝ M.toFun x` for all $x \in E$. -/
  jacobian_eq_det_fderiv :
    ∀ x : E, M.jacobian x = LinearMap.det (fderiv ℝ M.toFun x : E →ₗ[ℝ] E)

variable [FiniteDimensional ℝ E]

/-- Construct the canonical oriented map on a finite-dimensional real normed space $E$ from a map
$f : E \to E$ and an orientation function $\Phi : E \to \mathbb{R}$ by setting `jacobian x` to the
Fréchet Jacobian determinant in `Module.finBasis ℝ E` (equal to
`LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E)` by `ofNormed_jacobian`). -/
@[simps toFun orientFun]
noncomputable def ofNormed (f : E → E) (Φ : E → ℝ) : OrientedMap E E where
  toFun := f
  jacobian x :=
    (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
      (fderiv ℝ f x : E →ₗ[ℝ] E)).det
  orientFun := Φ

/-- Definitional equality for `OrientedMap.ofNormed`. -/
theorem ofNormed_def (f : E → E) (Φ : E → ℝ) :
    ofNormed f Φ = ⟨f, fun x ↦
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
        (fderiv ℝ f x : E →ₗ[ℝ] E)).det, Φ⟩ :=
  rfl

/-- On a finite-dimensional real normed space $E$, the Jacobian of `OrientedMap.ofNormed f Φ`
equals `LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E)`. -/
@[simp, grind =]
theorem ofNormed_jacobian (f : E → E) (Φ : E → ℝ) (x : E) :
    (ofNormed f Φ).jacobian x = LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) :=
  LinearMap.det_toMatrix (Module.finBasis ℝ E) (fderiv ℝ f x : E →ₗ[ℝ] E)

/-- On a finite-dimensional real normed space $E$, the Jacobian of `OrientedMap.ofNormed f Φ`
agrees with the matrix determinant in `Module.finBasis ℝ E`. -/
theorem ofNormed_jacobian_eq_det_toMatrix (f : E → E) (Φ : E → ℝ) (x : E) :
    (ofNormed f Φ).jacobian x =
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
        (fderiv ℝ f x : E →ₗ[ℝ] E)).det :=
  rfl

/-- Unfolded characterization of `OrientedMap.IsFrechetOriented`. -/
@[simp, grind =]
theorem isFrechetOriented_iff (M : OrientedMap E E) :
    IsFrechetOriented M ↔
      Differentiable ℝ M.toFun ∧
        ∀ x : E, M.jacobian x = LinearMap.det (fderiv ℝ M.toFun x : E →ₗ[ℝ] E) :=
  ⟨fun h ↦ ⟨h.differentiable, h.jacobian_eq_det_fderiv⟩, fun ⟨hd, hj⟩ ↦ ⟨hd, hj⟩⟩

/-- On a finite-dimensional real normed space $E$, the Jacobian of a Fréchet-oriented map equals
the matrix determinant of `fderiv ℝ M.toFun x` in `Module.finBasis ℝ E`. -/
theorem IsFrechetOriented.jacobian_eq_det_toMatrix
    {M : OrientedMap E E} (hM : IsFrechetOriented M) (x : E) :
    M.jacobian x =
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
        (fderiv ℝ M.toFun x : E →ₗ[ℝ] E)).det :=
  (hM.jacobian_eq_det_fderiv x).trans
    (LinearMap.det_toMatrix (Module.finBasis ℝ E) (fderiv ℝ M.toFun x : E →ₗ[ℝ] E)).symm

/-- For any differentiable map $f : E \to E$ on a finite-dimensional real normed space $E$,
`OrientedMap.ofNormed f Φ` satisfies `OrientedMap.IsFrechetOriented`. -/
theorem isFrechetOriented_ofNormed {f : E → E} (hf : Differentiable ℝ f) (Φ : E → ℝ) :
    IsFrechetOriented (ofNormed f Φ) :=
  ⟨hf, ofNormed_jacobian f Φ⟩

/-- Fréchet chain-rule closure: the composition `M₂.comp M₁` of two Fréchet-oriented maps on a
finite-dimensional real normed space $E$ is Fréchet-oriented. -/
instance instIsFrechetOrientedComp {M₁ M₂ : OrientedMap E E}
    [hM₂ : IsFrechetOriented M₂] [hM₁ : IsFrechetOriented M₁] :
    IsFrechetOriented (M₂.comp M₁) where
  differentiable := hM₂.differentiable.comp hM₁.differentiable
  jacobian_eq_det_fderiv x := by
    dsimp only [comp]
    rw [hM₂.jacobian_eq_det_fderiv, hM₁.jacobian_eq_det_fderiv,
      fderiv_comp x (hM₂.differentiable (M₁.toFun x)) (hM₁.differentiable x)]
    exact (LinearMap.det_comp
      (fderiv ℝ M₂.toFun (M₁.toFun x) : E →ₗ[ℝ] E)
      (fderiv ℝ M₁.toFun x : E →ₗ[ℝ] E)).symm

/-- Term-mode Fréchet chain-rule closure for `OrientedMap.IsFrechetOriented`. -/
theorem IsFrechetOriented.comp {M₁ M₂ : OrientedMap E E}
    (hM₂ : IsFrechetOriented M₂) (hM₁ : IsFrechetOriented M₁) :
    IsFrechetOriented (M₂.comp M₁) :=
  instIsFrechetOrientedComp (hM₂ := hM₂) (hM₁ := hM₁)

end OrientedMap

end NormedJacobianCompatibility

section QuadraticFoldWitnesses

namespace OrientedMap

/-- Concrete non-degenerate oriented map on $\mathbb{R}$ associated with the quadratic fold map
$\psi(x) = x^2$, its Fréchet Jacobian $J_\psi(x) = 2x$, and the shifted linear orientation function
$\Phi(x) = x - 1$. -/
@[simps]
def foldMap : OrientedMap ℝ ℝ where
  toFun x := x ^ 2
  jacobian x := 2 * x
  orientFun x := x - 1

/-- Definitional equality for `OrientedMap.foldMap`. -/
theorem foldMap_def :
    foldMap = ⟨fun x ↦ x ^ 2, fun x ↦ 2 * x, fun x ↦ x - 1⟩ :=
  rfl

/-- `OrientedMap.foldMap` satisfies `OrientedMap.IsFrechetOriented`: its underlying map
$\psi(x) = x^2$ is differentiable on $\mathbb{R}$ and $2x$ is the determinant of its Fréchet
derivative at every $x \in \mathbb{R}$. -/
scoped instance instIsFrechetOrientedFoldMap : IsFrechetOriented foldMap where
  differentiable := differentiable_pow 2
  jacobian_eq_det_fderiv x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    dsimp only [foldMap]
    rw [LinearMap.det_ring, hd.hasFDerivAt.fderiv]
    simp

/-- `OrientedMap.foldMap` is Fréchet-oriented on $\mathbb{R}$. -/
theorem isFrechetOriented_foldMap : IsFrechetOriented foldMap :=
  instIsFrechetOrientedFoldMap

/-- Concrete oriented map on $\mathbb{R}$ whose constant Jacobian $1$ disagrees with the Fréchet
derivative of $\psi(x) = x^2$ at $x = 0$. -/
@[simps]
def mismatchedFoldMap : OrientedMap ℝ ℝ where
  toFun x := x ^ 2
  jacobian _ := 1
  orientFun x := x - 1

/-- Definitional equality for `OrientedMap.mismatchedFoldMap`. -/
theorem mismatchedFoldMap_def :
    mismatchedFoldMap = ⟨fun x ↦ x ^ 2, fun _ ↦ 1, fun x ↦ x - 1⟩ :=
  rfl

/-- `OrientedMap.mismatchedFoldMap` fails `OrientedMap.IsFrechetOriented` at $x = 0$, where the
Fréchet derivative of $x \mapsto x^2$ vanishes while the declared Jacobian is $1$. -/
theorem not_isFrechetOriented_mismatchedFoldMap :
    ¬ IsFrechetOriented mismatchedFoldMap := by
  intro h
  have h0 := h.jacobian_eq_det_fderiv 0
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  rw [LinearMap.det_ring] at h0
  dsimp only [mismatchedFoldMap] at h0
  rw [hd.hasFDerivAt.fderiv] at h0
  norm_num at h0

/-- Non-vacuity witness for `OrientedMap.IsFrechetOriented` on $\mathbb{R}$ with a non-constant
underlying map. -/
theorem exists_isFrechetOriented :
    ∃ M : OrientedMap ℝ ℝ, M.toFun 0 ≠ M.toFun 1 ∧ IsFrechetOriented M :=
  ⟨foldMap, by simp, isFrechetOriented_foldMap⟩

/-- Non-tautology witness for `OrientedMap.IsFrechetOriented` on $\mathbb{R}$. -/
theorem exists_not_isFrechetOriented :
    ∃ M : OrientedMap ℝ ℝ, ¬ IsFrechetOriented M :=
  ⟨mismatchedFoldMap, not_isFrechetOriented_mismatchedFoldMap⟩

/-- The preimage fiber of $y = 4$ under the fold map $\psi(x) = x^2$ is $\{-2, 2\}$. -/
theorem foldMap_fiber_four :
    foldMap.fiber 4 = (({-2, 2} : Finset ℝ) : Set ℝ) := by
  ext x
  simp only [mem_fiber_iff, foldMap_toFun, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hsq : (x - 2) * (x + 2) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Target value $4 \in \mathbb{R}$ is an orientation-regular value of `OrientedMap.foldMap`. -/
theorem isOrientRegularValue_foldMap_four :
    foldMap.IsOrientRegularValue 4 := by
  intro x hx
  rw [foldMap_fiber_four] at hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num [IsUnramifiedAt, IsOrientRegularAt]

/-- Target value $4 \in \mathbb{R}$ is a regular value of `OrientedMap.foldMap`. -/
theorem isRegularValue_foldMap_four :
    foldMap.IsRegularValue 4 :=
  foldMap.isRegularValue_of_isOrientRegularValue isOrientRegularValue_foldMap_four

/-- The preimage fiber of $y = 0$ under the fold map $\psi(x) = x^2$ is $\{0\}$. -/
theorem foldMap_fiber_zero :
    foldMap.fiber 0 = ({0} : Set ℝ) := by
  ext x
  simp

/-- Target value $0 \in \mathbb{R}$ is a critical (non-regular) value of `OrientedMap.foldMap`,
since $0 \in \psi^{-1}(\{0\})$ has vanishing Jacobian. -/
theorem not_isRegularValue_foldMap_zero :
    ¬ foldMap.IsRegularValue 0 := by
  intro h
  have h0 : (0 : ℝ) ∈ foldMap.fiber 0 := by simp
  exact h 0 h0 (by simp)

/-- The preimage fiber of $y = 1$ under the fold map $\psi(x) = x^2$ is $\{-1, 1\}$. -/
theorem foldMap_fiber_one :
    foldMap.fiber 1 = (({-1, 1} : Finset ℝ) : Set ℝ) := by
  ext x
  simp only [mem_fiber_iff, foldMap_toFun, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hsq : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Target value $1 \in \mathbb{R}$ is a regular value of `OrientedMap.foldMap`, since its fiber
$\{-1, 1\}$ has non-vanishing Jacobians $J(\pm 1) = \pm 2 \ne 0$. -/
theorem isRegularValue_foldMap_one :
    foldMap.IsRegularValue 1 := by
  intro x hx
  rw [foldMap_fiber_one] at hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num [IsUnramifiedAt]

/-- Target value $1 \in \mathbb{R}$ fails `OrientedMap.IsOrientRegularValue` for
`OrientedMap.foldMap` because $1 \in \psi^{-1}(\{1\})$ lies in the orientation zero locus
$\Phi(1) = 0$. -/
theorem not_isOrientRegularValue_foldMap_one :
    ¬ foldMap.IsOrientRegularValue 1 := by
  intro h
  have h1 : (1 : ℝ) ∈ foldMap.fiber 1 := by simp
  exact (h 1 h1).2 (by simp)

/-- Over the regular value $y = 4$ with fiber $\{-2, 2\}$, the untwisted ambient signs of the
quadratic fold map cancel to ambient degree $0$. -/
theorem foldMap_ambientFiberDegree_four :
    foldMap.ambientFiberDegree ({-2, 2} : Finset ℝ) = 0 := by
  rw [ambientFiberDegree_apply, Finset.sum_pair (by norm_num)]
  have h1 : foldMap.ambientSign (-2) = -1 := sign_neg (by norm_num)
  have h2 : foldMap.ambientSign 2 = 1 := sign_pos (by norm_num)
  rw [h1, h2]
  decide

/-- Over the regular value $y = 4$ with fiber $\{-2, 2\}$, the character orientation
$\Phi(x) = x - 1$ reverses orientation on the negative branch $x = -2$, twisting the fiber degree
of the quadratic fold map from $0$ to $+2$. -/
theorem foldMap_charFiberDegree_four :
    foldMap.charFiberDegree ({-2, 2} : Finset ℝ) = 2 := by
  rw [charFiberDegree_apply, Finset.sum_pair (by norm_num)]
  have h1 : foldMap.charSign (-2) = 1 := by
    rw [foldMap.charSign_eq_sign_mul]
    exact sign_pos (by norm_num)
  have h2 : foldMap.charSign 2 = 1 := by
    rw [foldMap.charSign_eq_sign_mul]
    exact sign_pos (by norm_num)
  rw [h1, h2]
  decide

/-- Positive non-vacuity witness for `OrientedMap.IsRegularValue` on $\mathbb{R}$ with a nonempty
fiber. -/
theorem exists_isRegularValue :
    ∃ (M : OrientedMap ℝ ℝ) (y : ℝ), (M.fiber y).Nonempty ∧ M.IsRegularValue y :=
  ⟨foldMap, 4, ⟨2, by norm_num⟩, isRegularValue_foldMap_four⟩

/-- Negative non-tautology witness for `OrientedMap.IsRegularValue` on $\mathbb{R}$. -/
theorem exists_not_isRegularValue :
    ∃ (M : OrientedMap ℝ ℝ) (y : ℝ), ¬ M.IsRegularValue y :=
  ⟨foldMap, 0, not_isRegularValue_foldMap_zero⟩

/-- Positive non-vacuity witness for `OrientedMap.IsOrientRegularValue` on $\mathbb{R}$ with a
nonempty fiber. -/
theorem exists_isOrientRegularValue :
    ∃ (M : OrientedMap ℝ ℝ) (y : ℝ), (M.fiber y).Nonempty ∧ M.IsOrientRegularValue y :=
  ⟨foldMap, 4, ⟨2, by norm_num⟩, isOrientRegularValue_foldMap_four⟩

/-- Negative non-tautology witness for `OrientedMap.IsOrientRegularValue` on $\mathbb{R}$. -/
theorem exists_not_isOrientRegularValue :
    ∃ (M : OrientedMap ℝ ℝ) (y : ℝ), ¬ M.IsOrientRegularValue y :=
  ⟨foldMap, 1, not_isOrientRegularValue_foldMap_one⟩

/-- Concrete witness that `OrientedMap.foldMap` is unramified at $1 \in \mathbb{R}$. -/
theorem isUnramifiedAt_foldMap_one :
    foldMap.IsUnramifiedAt 1 := by
  simp

/-- Concrete witness that `OrientedMap.foldMap` is ramified at $0 \in \mathbb{R}$. -/
theorem not_isUnramifiedAt_foldMap_zero :
    ¬ foldMap.IsUnramifiedAt 0 := by
  simp

/-- Positive non-vacuity witness for `OrientedMap.IsUnramifiedAt` on $\mathbb{R}$. -/
theorem exists_isUnramifiedAt :
    ∃ (M : OrientedMap ℝ ℝ) (x : ℝ), M.IsUnramifiedAt x :=
  ⟨foldMap, 1, isUnramifiedAt_foldMap_one⟩

/-- Negative non-tautology witness for `OrientedMap.IsUnramifiedAt` on $\mathbb{R}$. -/
theorem exists_not_isUnramifiedAt :
    ∃ (M : OrientedMap ℝ ℝ) (x : ℝ), ¬ M.IsUnramifiedAt x :=
  ⟨foldMap, 0, not_isUnramifiedAt_foldMap_zero⟩

/-- Concrete witness that `OrientedMap.foldMap` is orientation-regular at $0 \in \mathbb{R}$. -/
theorem isOrientRegularAt_foldMap_zero :
    foldMap.IsOrientRegularAt 0 := by
  simp

/-- Concrete witness that `OrientedMap.foldMap` is not orientation-regular at $1 \in \mathbb{R}$. -/
theorem not_isOrientRegularAt_foldMap_one :
    ¬ foldMap.IsOrientRegularAt 1 := by
  simp

/-- Positive non-vacuity witness for `OrientedMap.IsOrientRegularAt` on $\mathbb{R}$. -/
theorem exists_isOrientRegularAt :
    ∃ (M : OrientedMap ℝ ℝ) (x : ℝ), M.IsOrientRegularAt x :=
  ⟨foldMap, 0, isOrientRegularAt_foldMap_zero⟩

/-- Negative non-tautology witness for `OrientedMap.IsOrientRegularAt` on $\mathbb{R}$. -/
theorem exists_not_isOrientRegularAt :
    ∃ (M : OrientedMap ℝ ℝ) (x : ℝ), ¬ M.IsOrientRegularAt x :=
  ⟨foldMap, 1, not_isOrientRegularAt_foldMap_one⟩

end OrientedMap

end QuadraticFoldWitnesses

end Dynamics
