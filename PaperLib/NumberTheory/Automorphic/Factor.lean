module

public import Mathlib.NumberTheory.ModularForms.SlashInvariantForms

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Factors of Automorphy, Cohomologous Frames, and Classical-to-Group Lifting

Algebraic cohomology of factors of automorphy `j : G → X → M` for a left monoid or group action,
weight-`k` right slash operators on `X → V` and their characterization by the crossed `1`-cocycle
law, stabilizer characters at a basepoint `x₀ : X`, the Borel–Baily `R`-linear isomorphism lifting
classical `(Γ, ψ, k)`-automorphic functions on a pretransitive `G`-space `X` to biequivariant
functions on `G`, and specialization to `SL(2, ℝ)` acting transitively on `ℍ` with stabilizer
`SO(2, ℝ)` at `UpperHalfPlane.I`.

## Main declarations

- `MulAction.IsAutomorphyFactor`, `MulAction.rawSlash`,
  `MulAction.rawSlash_one_and_mul_iff_isAutomorphyFactor`,
  `MulAction.rawSlash_self_one_and_mul_iff_isAutomorphyFactor`
- `AutomorphyFactor`, `AutomorphyFactor.ofIsAutomorphyFactor`,
  `AutomorphyFactor.automorphyCoboundary`, `AutomorphyFactor.automorphyCoboundaryHom`,
  `AutomorphyFactor.IsCohomologous`, `AutomorphyFactor.instSetoid`,
  `AutomorphyFactor.intUnitsSignAutomorphyFactor`
- `AutomorphyFactor.slashLinearMap`, `AutomorphyFactor.toSlashAction`,
  `AutomorphyFactor.frameTwistEquiv`, `AutomorphyFactor.stabilizerChar`,
  `AutomorphyFactor.classicalAutomorphicSubmodule`,
  `AutomorphyFactor.groupAutomorphicSubmodule`,
  `AutomorphyFactor.borelBailyLiftLinearMap`, `AutomorphyFactor.borelBailyLiftEquiv`
- `UpperHalfPlane.automorphyFactor`, `UpperHalfPlane.slashInvariantFormLinearEquivClassical`,
  `UpperHalfPlane.slashInvariantFormBorelBailyEquiv`
-/

public section

/-! ### Unbundled factors of automorphy -/

namespace MulAction

section Monoid
variable {G X M : Type*} [Monoid G] [MulAction G X] [Monoid M]

/-- Crossed `1`-cocycle condition `j 1 x = 1` and `j (g * h) x = j g (h • x) * j h x`. -/
def IsAutomorphyFactor (j : G → X → M) : Prop :=
  (∀ x : X, j 1 x = 1) ∧ ∀ (g h : G) (x : X), j (g * h) x = j g (h • x) * j h x

/-- Definitional equality unfolding `MulAction.IsAutomorphyFactor`. -/
theorem isAutomorphyFactor_def (j : G → X → M) : IsAutomorphyFactor j =
      ((∀ x : X, j 1 x = 1) ∧ ∀ (g h : G) (x : X), j (g * h) x = j g (h • x) * j h x) := by rfl

/-- Characterization of `MulAction.IsAutomorphyFactor` by unit normalization and cocycle laws. -/
@[simp, grind =] theorem isAutomorphyFactor_iff {j : G → X → M} : IsAutomorphyFactor j ↔
      (∀ x : X, j 1 x = 1) ∧ ∀ (g h : G) (x : X), j (g * h) x = j g (h • x) * j h x := Iff.rfl

/-- Unit normalization `j 1 x = 1` for an unbundled factor of automorphy `j`. -/
theorem IsAutomorphyFactor.apply_one {j : G → X → M} (hj : IsAutomorphyFactor j) (x : X) :
    j 1 x = 1 := hj.1 x

/-- Crossed `1`-cocycle identity `j (g * h) x = j g (h • x) * j h x` for an unbundled factor. -/
theorem IsAutomorphyFactor.apply_mul {j : G → X → M} (hj : IsAutomorphyFactor j) (g h : G)
    (x : X) : j (g * h) x = j g (h • x) * j h x := hj.2 g h x

/-- Congruence transfer of `MulAction.IsAutomorphyFactor` along pointwise equal maps. -/
theorem IsAutomorphyFactor.congr {j₁ j₂ : G → X → M} (hj : IsAutomorphyFactor j₁)
    (h : ∀ (g : G) (x : X), j₁ g x = j₂ g x) : IsAutomorphyFactor j₂ :=
  ⟨fun x ↦ h 1 x ▸ hj.1 x, fun g h' x ↦ by rw [← h, ← h, ← h, hj.2]⟩

/-- Pointwise equal maps satisfy `MulAction.IsAutomorphyFactor` simultaneously. -/
theorem isAutomorphyFactor_congr {j₁ j₂ : G → X → M} (h : ∀ (g : G) (x : X), j₁ g x = j₂ g x) :
    IsAutomorphyFactor j₁ ↔ IsAutomorphyFactor j₂ :=
  ⟨fun hj ↦ hj.congr h, fun hj ↦ hj.congr fun g x ↦ (h g x).symm⟩

/-- The constant-`1` function `1 : G → X → M` is a factor of automorphy. -/
theorem isAutomorphyFactor_one : IsAutomorphyFactor (1 : G → X → M) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ (mul_one 1).symm⟩

/-- Postcomposing a factor of automorphy with `φ : M →* N` yields a factor of automorphy. -/
theorem IsAutomorphyFactor.compMonoidHom {N : Type*} [Monoid N] {j : G → X → M}
    (hj : IsAutomorphyFactor j) (φ : M →* N) : IsAutomorphyFactor (fun g x ↦ φ (j g x)) :=
  ⟨fun x ↦ by dsimp only; rw [hj.1 x, map_one], fun g h x ↦ by dsimp only; rw [hj.2 g h x, map_mul]⟩

/-- Pulling back a factor of automorphy along `ρ : H →* G` and a `ρ`-equivariant map `f : Y → X`. -/
theorem IsAutomorphyFactor.pullback {H Y : Type*} [Monoid H] [MulAction H Y] {j : G → X → M}
    (hj : IsAutomorphyFactor j) (ρ : H →* G) (f : Y → X)
    (hf : ∀ (a : H) (y : Y), f (a • y) = ρ a • f y) :
    IsAutomorphyFactor (fun a y ↦ j (ρ a) (f y)) :=
  ⟨fun y ↦ by dsimp only; rw [map_one, hj.1], fun a b y ↦ by dsimp only; rw [map_mul, hj.2, hf]⟩

/-- Pulling back a factor of automorphy along a `G`-equivariant map `f : Y → X`. -/
theorem IsAutomorphyFactor.compEquivariant {Y : Type*} [MulAction G Y] {j : G → X → M}
    (hj : IsAutomorphyFactor j) (f : Y → X) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y) :
    IsAutomorphyFactor (fun g y ↦ j g (f y)) := hj.pullback (MonoidHom.id G) f hf
end Monoid

section CommMonoid
variable {G X M : Type*} [Monoid G] [MulAction G X] [CommMonoid M] {j j₁ j₂ : G → X → M}

/-- Pointwise multiplication of factors of automorphy valued in a commutative monoid. -/
theorem IsAutomorphyFactor.mul (hj₁ : IsAutomorphyFactor j₁) (hj₂ : IsAutomorphyFactor j₂) :
    IsAutomorphyFactor (j₁ * j₂) :=
  ⟨fun x ↦ by simp [hj₁.1 x, hj₂.1 x],
    fun g h x ↦ by simp only [Pi.mul_apply, hj₁.2 g h x, hj₂.2 g h x]; exact mul_mul_mul_comm ..⟩

/-- Natural-number powers of a factor of automorphy valued in a commutative monoid. -/
theorem IsAutomorphyFactor.pow (hj : IsAutomorphyFactor j) (n : ℕ) : IsAutomorphyFactor (j ^ n) :=
  hj.compMonoidHom (powMonoidHom n)
end CommMonoid

section CommGroup
variable {G X M : Type*} [Monoid G] [MulAction G X] [CommGroup M] {j j₁ j₂ : G → X → M}

/-- Pointwise inversion of a factor of automorphy valued in a commutative group. -/
theorem IsAutomorphyFactor.inv (hj : IsAutomorphyFactor j) : IsAutomorphyFactor j⁻¹ :=
  hj.compMonoidHom invMonoidHom

/-- Pointwise division of factors of automorphy valued in a commutative group. -/
theorem IsAutomorphyFactor.div (hj₁ : IsAutomorphyFactor j₁) (hj₂ : IsAutomorphyFactor j₂) :
    IsAutomorphyFactor (j₁ / j₂) := by simpa [div_eq_mul_inv] using hj₁.mul hj₂.inv

/-- Integer powers `j ^ k` (`k : ℤ`) of a factor of automorphy valued in a commutative group. -/
theorem IsAutomorphyFactor.zpow (hj : IsAutomorphyFactor j) (k : ℤ) : IsAutomorphyFactor (j ^ k) :=
  hj.compMonoidHom (zpowGroupHom k)
end CommGroup

section GroupActionMonoid
variable {G X M : Type*} [Group G] [MulAction G X] [Monoid M] {j : G → X → M}

/-- Left group-inversion identity `j g⁻¹ (g • x) * j g x = 1` in any multiplicative monoid. -/
theorem IsAutomorphyFactor.apply_inv_smul_mul (hj : IsAutomorphyFactor j) (g : G) (x : X) :
    j g⁻¹ (g • x) * j g x = 1 := by rw [← hj.2 g⁻¹ g x, inv_mul_cancel, hj.1 x]

/-- Right group-inversion identity `j g (g⁻¹ • x) * j g⁻¹ x = 1` in any multiplicative monoid. -/
theorem IsAutomorphyFactor.apply_mul_inv_smul (hj : IsAutomorphyFactor j) (g : G) (x : X) :
    j g (g⁻¹ • x) * j g⁻¹ x = 1 := by simpa using hj.apply_inv_smul_mul g⁻¹ x

/-- Every value `j g x` of a monoid-valued factor of automorphy on a group action is `IsUnit`. -/
theorem IsAutomorphyFactor.isUnit_apply (hj : IsAutomorphyFactor j) (g : G) (x : X) :
    IsUnit (j g x) :=
  ⟨⟨j g x, j g⁻¹ (g • x), by simpa using hj.apply_mul_inv_smul g (g • x),
    hj.apply_inv_smul_mul g x⟩, rfl⟩
end GroupActionMonoid

section GroupActionGroup
variable {G X M : Type*} [Group G] [MulAction G X] [Group M] {j : G → X → M}

/-- Explicit inversion formula `j g⁻¹ x = (j g (g⁻¹ • x))⁻¹` when `M` is a group. -/
theorem IsAutomorphyFactor.apply_inv (hj : IsAutomorphyFactor j) (g : G) (x : X) :
    j g⁻¹ x = (j g (g⁻¹ • x))⁻¹ := (inv_eq_of_mul_eq_one_right (hj.apply_mul_inv_smul g x)).symm

/-- Explicit shifted inversion formula `j g⁻¹ (g • x) = (j g x)⁻¹` when `M` is a group. -/
theorem IsAutomorphyFactor.apply_inv_smul (hj : IsAutomorphyFactor j) (g : G) (x : X) :
    j g⁻¹ (g • x) = (j g x)⁻¹ := (inv_eq_of_mul_eq_one_left (hj.apply_inv_smul_mul g x)).symm
end GroupActionGroup

end MulAction

/-! ### Bundled factors of automorphy, coboundaries, and first cohomology -/
/-- A bundled factor of automorphy `j : G → X → M` for a left action of `G` on `X`. -/
structure AutomorphyFactor (G X M : Type*) [Monoid G] [MulAction G X] [Monoid M] where
  /-- The underlying two-variable function `G → X → M`. -/
  toFun : G → X → M
  /-- Unit normalization `j 1 x = 1` at the identity element of `G`. -/
  map_one' : ∀ x : X, toFun 1 x = 1
  /-- Crossed `1`-cocycle law `j (g * h) x = j g (h • x) * j h x`. -/
  map_mul' : ∀ (g h : G) (x : X), toFun (g * h) x = toFun g (h • x) * toFun h x

namespace AutomorphyFactor

section Monoid
variable {G X M : Type*} [Monoid G] [MulAction G X] [Monoid M]

/-- Function-like coercion evaluating a bundled `AutomorphyFactor G X M` as `G → X → M`. -/
instance instFunLike : FunLike (AutomorphyFactor G X M) G (X → M) where
  coe := toFun
  coe_injective j₁ j₂ h := by cases j₁; cases j₂; congr

/-- Extensionality for bundled factors of automorphy. -/
@[ext] theorem ext {j₁ j₂ : AutomorphyFactor G X M} (h : ∀ (g : G) (x : X), j₁ g x = j₂ g x) :
    j₁ = j₂ := DFunLike.ext j₁ j₂ fun g ↦ funext (h g)

/-- Evaluation of `AutomorphyFactor.mk` at `(g, x)`. -/
@[simp, grind =] theorem mk_apply (f : G → X → M) (h1 : ∀ x, f 1 x = 1)
    (hm : ∀ g h x, f (g * h) x = f g (h • x) * f h x) (g : G) (x : X) :
    (mk f h1 hm) g x = f g x := by rfl

/-- The underlying function of a bundled `AutomorphyFactor` satisfies `IsAutomorphyFactor`. -/
theorem isAutomorphyFactor (j : AutomorphyFactor G X M) : MulAction.IsAutomorphyFactor j :=
  ⟨j.map_one', j.map_mul'⟩

/-- Bundle a map `j : G → X → M` satisfying `MulAction.IsAutomorphyFactor`. -/
def ofIsAutomorphyFactor {j : G → X → M} (hj : MulAction.IsAutomorphyFactor j) :
    AutomorphyFactor G X M := ⟨j, hj.1, hj.2⟩

/-- Evaluation of `ofIsAutomorphyFactor hj` at `(g, x)`. -/
@[simp, grind =] theorem ofIsAutomorphyFactor_apply {j : G → X → M}
    (hj : MulAction.IsAutomorphyFactor j) (g : G) (x : X) :
    ofIsAutomorphyFactor hj g x = j g x := by rfl

/-- Unit normalization `j 1 x = 1` for a bundled factor of automorphy. -/
@[simp, grind =] theorem apply_one (j : AutomorphyFactor G X M) (x : X) : j 1 x = 1 := j.map_one' x

/-- Crossed `1`-cocycle identity `j (g * h) x = j g (h • x) * j h x` for a bundled factor. -/
@[simp, grind =] theorem apply_mul (j : AutomorphyFactor G X M) (g h : G) (x : X) :
    j (g * h) x = j g (h • x) * j h x := j.map_mul' g h x

/-- The trivial factor of automorphy `(g, x) ↦ 1`. -/
instance instOne : One (AutomorphyFactor G X M) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ _ _ ↦ (mul_one 1).symm⟩⟩

/-- `AutomorphyFactor G X M` is inhabited by `1`. -/
instance instInhabited : Inhabited (AutomorphyFactor G X M) := ⟨1⟩

/-- Evaluation of the trivial factor of automorphy `1` at `(g, x)`. -/
@[simp, grind =] theorem one_apply (g : G) (x : X) : (1 : AutomorphyFactor G X M) g x = 1 := by rfl

/-- Postcompose a bundled factor of automorphy with `φ : M →* N`. -/
def compMonoidHom {N : Type*} [Monoid N] (j : AutomorphyFactor G X M) (φ : M →* N) :
    AutomorphyFactor G X N := ofIsAutomorphyFactor (j.isAutomorphyFactor.compMonoidHom φ)

/-- Evaluation of `j.compMonoidHom φ` at `(g, x)`. -/
@[simp, grind =] theorem compMonoidHom_apply {N : Type*} [Monoid N] (j : AutomorphyFactor G X M)
    (φ : M →* N) (g : G) (x : X) : j.compMonoidHom φ g x = φ (j g x) := by rfl

/-- Pull back a bundled factor of automorphy along `ρ : H →* G` and `f : Y → X`. -/
def pullback {H Y : Type*} [Monoid H] [MulAction H Y] (j : AutomorphyFactor G X M) (ρ : H →* G)
    (f : Y → X) (hf : ∀ (a : H) (y : Y), f (a • y) = ρ a • f y) : AutomorphyFactor H Y M :=
  ofIsAutomorphyFactor (j.isAutomorphyFactor.pullback ρ f hf)

/-- Evaluation of `j.pullback ρ f hf` at `(a, y)`. -/
@[simp, grind =] theorem pullback_apply {H Y : Type*} [Monoid H] [MulAction H Y]
    (j : AutomorphyFactor G X M) (ρ : H →* G) (f : Y → X)
    (hf : ∀ (a : H) (y : Y), f (a • y) = ρ a • f y) (a : H) (y : Y) :
    j.pullback ρ f hf a y = j (ρ a) (f y) := by rfl
end Monoid

section GroupAction
variable {G X : Type*} [Group G] [MulAction G X]

/-- Left group-inversion identity `j g⁻¹ (g • x) * j g x = 1` for a bundled factor of automorphy. -/
theorem apply_inv_smul_mul {M : Type*} [Monoid M] (j : AutomorphyFactor G X M) (g : G) (x : X) :
    j g⁻¹ (g • x) * j g x = 1 := j.isAutomorphyFactor.apply_inv_smul_mul g x

/-- Right group-inversion identity `j g (g⁻¹ • x) * j g⁻¹ x = 1` for a bundled factor. -/
theorem apply_mul_inv_smul {M : Type*} [Monoid M] (j : AutomorphyFactor G X M) (g : G) (x : X) :
    j g (g⁻¹ • x) * j g⁻¹ x = 1 := j.isAutomorphyFactor.apply_mul_inv_smul g x

/-- Explicit inversion formula `j g⁻¹ x = (j g (g⁻¹ • x))⁻¹` for a group-valued bundled factor. -/
theorem apply_inv {M : Type*} [Group M] (j : AutomorphyFactor G X M) (g : G) (x : X) :
    j g⁻¹ x = (j g (g⁻¹ • x))⁻¹ := j.isAutomorphyFactor.apply_inv g x
end GroupAction

section CommMonoid
variable {G X M : Type*} [Monoid G] [MulAction G X] [CommMonoid M]

/-- Pointwise multiplication on `AutomorphyFactor G X M` when `M` is a commutative monoid. -/
instance instMul : Mul (AutomorphyFactor G X M) :=
  ⟨fun j₁ j₂ ↦ ofIsAutomorphyFactor (j₁.isAutomorphyFactor.mul j₂.isAutomorphyFactor)⟩

/-- Pointwise natural-number powers on `AutomorphyFactor G X M`. -/
instance instPowNat : Pow (AutomorphyFactor G X M) ℕ :=
  ⟨fun j n ↦ ofIsAutomorphyFactor (j.isAutomorphyFactor.pow n)⟩

/-- Evaluation of the pointwise product `j₁ * j₂` at `(g, x)`. -/
@[simp, grind =] theorem mul_apply (j₁ j₂ : AutomorphyFactor G X M) (g : G) (x : X) :
    (j₁ * j₂) g x = j₁ g x * j₂ g x := by rfl

/-- Evaluation of the natural-number power `j ^ n` at `(g, x)`. -/
@[simp, grind =] theorem pow_apply (j : AutomorphyFactor G X M) (n : ℕ) (g : G) (x : X) :
    (j ^ n) g x = j g x ^ n := by rfl

/-- `AutomorphyFactor G X M` forms a commutative monoid under pointwise multiplication. -/
instance instCommMonoid : CommMonoid (AutomorphyFactor G X M) where
  mul_assoc a b c := by ext g x; exact mul_assoc (a g x) (b g x) (c g x)
  one_mul a := by ext g x; exact one_mul (a g x)
  mul_one a := by ext g x; exact mul_one (a g x)
  mul_comm a b := by ext g x; exact mul_comm (a g x) (b g x)
  npow n a := a ^ n
  npow_zero a := by ext g x; exact pow_zero (a g x)
  npow_succ n a := by ext g x; exact pow_succ (a g x) n
end CommMonoid

section CommGroup
variable {G X M : Type*} [Monoid G] [MulAction G X] [CommGroup M]

/-- Pointwise inversion on `AutomorphyFactor G X M` when `M` is a commutative group. -/
instance instInv : Inv (AutomorphyFactor G X M) :=
  ⟨fun j ↦ ofIsAutomorphyFactor j.isAutomorphyFactor.inv⟩

/-- Pointwise division on `AutomorphyFactor G X M` when `M` is a commutative group. -/
instance instDiv : Div (AutomorphyFactor G X M) :=
  ⟨fun j₁ j₂ ↦ ofIsAutomorphyFactor (j₁.isAutomorphyFactor.div j₂.isAutomorphyFactor)⟩

/-- Pointwise integer powers on `AutomorphyFactor G X M` when `M` is a commutative group. -/
instance instPowInt : Pow (AutomorphyFactor G X M) ℤ :=
  ⟨fun j k ↦ ofIsAutomorphyFactor (j.isAutomorphyFactor.zpow k)⟩

/-- Evaluation of the pointwise inverse `j⁻¹` at `(g, x)`. -/
@[simp, grind =] theorem inv_apply (j : AutomorphyFactor G X M) (g : G) (x : X) :
    j⁻¹ g x = (j g x)⁻¹ := by rfl

/-- Evaluation of the pointwise quotient `j₁ / j₂` at `(g, x)`. -/
@[simp, grind =] theorem div_apply (j₁ j₂ : AutomorphyFactor G X M) (g : G) (x : X) :
    (j₁ / j₂) g x = j₁ g x / j₂ g x := by rfl

/-- Evaluation of the integer power `j ^ k` at `(g, x)`. -/
@[simp, grind =] theorem zpow_apply (j : AutomorphyFactor G X M) (k : ℤ) (g : G) (x : X) :
    (j ^ k) g x = j g x ^ k := by rfl

/-- `AutomorphyFactor G X M` forms an abelian group under pointwise operations. -/
instance instCommGroup : CommGroup (AutomorphyFactor G X M) where
  div_eq_mul_inv a b := by ext g x; exact div_eq_mul_inv (a g x) (b g x)
  zpow k a := a ^ k
  zpow_zero' a := by ext g x; exact zpow_zero (a g x)
  zpow_succ' n a := by ext g x; simp only [zpow_apply, mul_apply, Nat.cast_succ, zpow_add_one]
  zpow_neg' n a := by ext g x; simp only [zpow_apply, inv_apply, zpow_negSucc, zpow_natCast]
  inv_mul_cancel a := by ext g x; exact inv_mul_cancel (a g x)

/-- Automorphic coboundary `δ η : (g, x) ↦ η (g • x) * (η x)⁻¹` of a frame `η : X → M`. -/
def automorphyCoboundary (η : X → M) : AutomorphyFactor G X M where
  toFun g x := η (g • x) * (η x)⁻¹
  map_one' x := by rw [one_smul, mul_inv_cancel]
  map_mul' g h x := by
    rw [mul_smul]
    calc η (g • (h • x)) * (η x)⁻¹
        = η (g • (h • x)) * ((η (h • x))⁻¹ * η (h • x)) * (η x)⁻¹ := by
          rw [inv_mul_cancel, mul_one]
      _ = (η (g • (h • x)) * (η (h • x))⁻¹) * (η (h • x) * (η x)⁻¹) := by ac_rfl

/-- Evaluation of the automorphic coboundary `automorphyCoboundary η` at `(g, x)`. -/
@[simp, grind =] theorem automorphyCoboundary_apply (η : X → M) (g : G) (x : X) :
    (automorphyCoboundary η : AutomorphyFactor G X M) g x = η (g • x) * (η x)⁻¹ := by rfl

/-- The coboundary of the constant-`1` frame is the trivial factor of automorphy `1`. -/
@[simp] theorem automorphyCoboundary_one :
    (automorphyCoboundary (1 : X → M) : AutomorphyFactor G X M) = 1 := by ext g x; simp

/-- Multiplicativity of `automorphyCoboundary` on pointwise products of frames. -/
theorem automorphyCoboundary_mul (η₁ η₂ : X → M) :
    (automorphyCoboundary (η₁ * η₂) : AutomorphyFactor G X M) =
      automorphyCoboundary η₁ * automorphyCoboundary η₂ := by
  ext g x; simp only [automorphyCoboundary_apply, Pi.mul_apply, mul_apply, mul_inv]; ac_rfl

/-- Inversion compatibility of `automorphyCoboundary` on pointwise inverse frames. -/
theorem automorphyCoboundary_inv (η : X → M) :
    (automorphyCoboundary η⁻¹ : AutomorphyFactor G X M) = (automorphyCoboundary η)⁻¹ := by
  ext g x; simp only [automorphyCoboundary_apply, Pi.inv_apply, inv_apply, mul_inv_rev, inv_inv]
  exact mul_comm _ _
end CommGroup

/-- The coboundary operator `δ : (X → M) →* AutomorphyFactor G X M` as a group homomorphism. -/
def automorphyCoboundaryHom (G X M : Type*) [Monoid G] [MulAction G X] [CommGroup M] :
    (X → M) →* AutomorphyFactor G X M where
  toFun := automorphyCoboundary
  map_one' := automorphyCoboundary_one
  map_mul' := automorphyCoboundary_mul

section Cohomology
variable {G X M : Type*} [Monoid G] [MulAction G X] [CommGroup M]

/-- Evaluation of `automorphyCoboundaryHom G X M` on a frame `η : X → M`. -/
@[simp] theorem automorphyCoboundaryHom_apply (η : X → M) :
    automorphyCoboundaryHom G X M η = automorphyCoboundary η := by rfl

/-- Exactness: `ker (automorphyCoboundaryHom G X M)` consists of `G`-invariant frames. -/
theorem mem_ker_automorphyCoboundaryHom_iff {η : X → M} :
    η ∈ (automorphyCoboundaryHom G X M).ker ↔ ∀ (g : G) (x : X), η (g • x) = η x := by
  rw [MonoidHom.mem_ker, AutomorphyFactor.ext_iff]; simp [mul_inv_eq_one]

/-- Two factors of automorphy are cohomologous if their ratio is an automorphic coboundary. -/
def IsCohomologous (j₁ j₂ : AutomorphyFactor G X M) : Prop :=
  ∃ η : X → M, ∀ (g : G) (x : X), j₁ g x = automorphyCoboundary η g x * j₂ g x

/-- Definitional equality unfolding `AutomorphyFactor.IsCohomologous`. -/
theorem isCohomologous_def (j₁ j₂ : AutomorphyFactor G X M) : IsCohomologous j₁ j₂ =
      ∃ η : X → M, ∀ (g : G) (x : X), j₁ g x = automorphyCoboundary η g x * j₂ g x := by rfl

/-- Characterization of `AutomorphyFactor.IsCohomologous` via a coboundary frame `η : X → M`. -/
@[simp, grind =] theorem isCohomologous_iff {j₁ j₂ : AutomorphyFactor G X M} :
    IsCohomologous j₁ j₂ ↔
      ∃ η : X → M, ∀ (g : G) (x : X), j₁ g x = automorphyCoboundary η g x * j₂ g x := Iff.rfl

/-- Group-quotient characterization: `IsCohomologous j₁ j₂ ↔ j₁ * j₂⁻¹ ∈ range δ`. -/
theorem isCohomologous_iff_mul_inv_mem_range {j₁ j₂ : AutomorphyFactor G X M} :
    IsCohomologous j₁ j₂ ↔ j₁ * j₂⁻¹ ∈ (automorphyCoboundaryHom G X M).range := by
  rw [isCohomologous_iff, MonoidHom.mem_range]
  refine ⟨fun ⟨η, hη⟩ ↦ ⟨η, ext fun g x ↦ ?_⟩, fun ⟨η, hη⟩ ↦ ⟨η, fun g x ↦ ?_⟩⟩
  · rw [automorphyCoboundaryHom_apply, mul_apply, inv_apply, hη g x, mul_inv_cancel_right]
  · have hgx := congr_fun (congr_fun (congrArg DFunLike.coe hη) g) x
    simpa [mul_inv_eq_iff_eq_mul] using hgx.symm

/-- A factor of automorphy is cohomologous to `1` iff it lies in the coboundary range. -/
theorem isCohomologous_one_right_iff {j : AutomorphyFactor G X M} :
    IsCohomologous j 1 ↔ j ∈ (automorphyCoboundaryHom G X M).range := by
  rw [isCohomologous_iff_mul_inv_mem_range, inv_one, mul_one]

/-- Reflexivity of `AutomorphyFactor.IsCohomologous`. -/
theorem IsCohomologous.refl (j : AutomorphyFactor G X M) : IsCohomologous j j :=
  ⟨1, fun _ _ ↦ by simp⟩

/-- Symmetry of `AutomorphyFactor.IsCohomologous`. -/
theorem IsCohomologous.symm {j₁ j₂ : AutomorphyFactor G X M} (h : IsCohomologous j₁ j₂) :
    IsCohomologous j₂ j₁ := by
  rw [isCohomologous_iff_mul_inv_mem_range] at h ⊢
  have hinv := (automorphyCoboundaryHom G X M).range.inv_mem h; rwa [mul_inv_rev, inv_inv] at hinv

/-- Transitivity of `AutomorphyFactor.IsCohomologous`. -/
theorem IsCohomologous.trans {j₁ j₂ j₃ : AutomorphyFactor G X M} (h₁₂ : IsCohomologous j₁ j₂)
    (h₂₃ : IsCohomologous j₂ j₃) : IsCohomologous j₁ j₃ := by
  rw [isCohomologous_iff_mul_inv_mem_range] at h₁₂ h₂₃ ⊢
  have hmul := (automorphyCoboundaryHom G X M).range.mul_mem h₁₂ h₂₃
  rwa [mul_assoc, inv_mul_cancel_left] at hmul

/-- Cohomology of factors of automorphy is an equivalence relation on `AutomorphyFactor G X M`. -/
theorem equivalence_isCohomologous : Equivalence (@IsCohomologous G X M _ _ _) :=
  ⟨IsCohomologous.refl, IsCohomologous.symm, IsCohomologous.trans⟩
end Cohomology

/-- The canonical `Setoid` on `AutomorphyFactor G X M` given by `IsCohomologous`. -/
instance instSetoid (G X M : Type*) [Monoid G] [MulAction G X] [CommGroup M] :
    Setoid (AutomorphyFactor G X M) := ⟨IsCohomologous, equivalence_isCohomologous⟩

/-! ### Domain-authentic non-vacuity and non-cohomologous witnesses -/

section Witnesses

/-- Nontrivial positive witness on `Multiplicative ℤ` acting on itself with `ℚˣ` values. -/
theorem exists_isAutomorphyFactor_multiplicativeInt :
    ∃ j : Multiplicative ℤ → Multiplicative ℤ → ℚˣ,
      MulAction.IsAutomorphyFactor j ∧ j (Multiplicative.ofAdd 1) 1 ≠ 1 := by
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine ⟨fun g _ ↦ u2 ^ Multiplicative.toAdd g, ⟨fun _ ↦ zpow_zero u2, fun g h _ ↦ ?_⟩, ?_⟩
  · dsimp only; rw [toAdd_mul, zpow_add]
  · intro h; have hval : ((u2 ^ (1 : ℤ) : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) := congrArg Units.val h
    norm_num [u2] at hval

/-- Unit-normalized map `(∀ x, j 1 x = 1)` on `Multiplicative ℤ` failing `IsAutomorphyFactor`. -/
theorem exists_not_isAutomorphyFactor_multiplicativeInt :
    ∃ j : Multiplicative ℤ → Multiplicative ℤ → ℚˣ,
      (∀ x, j 1 x = 1) ∧ ¬ MulAction.IsAutomorphyFactor j := by
  classical
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine ⟨fun g _ ↦ if g = 1 then 1 else u2, fun _ ↦ by simp, fun hj ↦ ?_⟩
  have hmul := hj.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) 1
  have h1 : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := fun h ↦ by
    simpa using congrArg Multiplicative.toAdd h
  have h2 : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (1 : ℤ) ≠ 1 := fun h ↦ by
    have ha := congrArg Multiplicative.toAdd h; norm_num at ha
  dsimp only at hmul
  rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim] at hmul
  have hval : (u2 : ℚ) = (u2 * u2 : ℚˣ) := congrArg Units.val hmul; norm_num [u2] at hval

/-- The sign factor of automorphy `(u, x) ↦ (u : ℚˣ)` for the canonical action of `ℤˣ` on `ℤ`. -/
def intUnitsSignAutomorphyFactor : AutomorphyFactor ℤˣ ℤ ℚˣ where
  toFun u _ := Units.map (Int.castRingHom ℚ).toMonoidHom u
  map_one' _ := map_one _
  map_mul' u v _ := map_mul _ u v

/-- Coercion of `intUnitsSignAutomorphyFactor u x` to `ℚ` equals `(u : ℤ)`. -/
@[simp] theorem val_intUnitsSignAutomorphyFactor_apply (u : ℤˣ) (x : ℤ) :
    (intUnitsSignAutomorphyFactor u x : ℚ) = (u : ℤ) := by rfl

/-- `intUnitsSignAutomorphyFactor` is not cohomologous to `1` on `(ℤˣ, ℤ)`. -/
theorem not_isCohomologous_intUnitsSignAutomorphyFactor_one :
    ¬ IsCohomologous intUnitsSignAutomorphyFactor 1 := by
  rintro ⟨η, hη⟩; have h0 := hη (-1 : ℤˣ) 0
  have hsmul : (-1 : ℤˣ) • (0 : ℤ) = 0 := by simp
  rw [automorphyCoboundary_apply, hsmul, mul_inv_cancel, one_apply, mul_one] at h0
  have hval : (intUnitsSignAutomorphyFactor (-1 : ℤˣ) 0 : ℚ) = ((1 : ℚˣ) : ℚ) :=
    congrArg Units.val h0
  norm_num at hval

/-- Nontrivial cohomology witness on `(ℤˣ, ℤ, ℚˣ)`: two non-cohomologous factors of automorphy. -/
theorem exists_not_isCohomologous_intUnits :
    ∃ j₁ j₂ : AutomorphyFactor ℤˣ ℤ ℚˣ, ¬ IsCohomologous j₁ j₂ :=
  ⟨intUnitsSignAutomorphyFactor, 1, not_isCohomologous_intUnitsSignAutomorphyFactor_one⟩
end Witnesses

/-! ### Weight-`k` slash operators, graded multiplicativity, and cohomologous intertwining -/

section SlashOperators
variable {G X R V : Type*} [Monoid G] [MulAction G X] [CommSemiring R]
  [AddCommMonoid V] [Module R V]

section FixedFactor
variable (j : AutomorphyFactor G X Rˣ)

/-- The `R`-linear weight-`k` slash operator `f ↦ (x ↦ j(g, x)^{-k} • f(g • x))` on `X → V`. -/
def slashLinearMap (k : ℤ) (g : G) : (X → V) →ₗ[R] (X → V) where
  toFun f x := (j g x ^ (-k) : Rˣ) • f (g • x)
  map_add' f₁ f₂ := by ext x; exact smul_add (j g x ^ (-k) : Rˣ) (f₁ (g • x)) (f₂ (g • x))
  map_smul' r f := by
    ext x; simp only [Pi.smul_apply, RingHom.id_apply, Units.smul_def, smul_smul, mul_comm]

/-- Pointwise evaluation formula for `AutomorphyFactor.slashLinearMap`. -/
@[simp, grind =] theorem slashLinearMap_apply (k : ℤ) (g : G) (f : X → V) (x : X) :
    j.slashLinearMap k g f x = (j g x ^ (-k) : Rˣ) • f (g • x) := by rfl

/-- Right identity law `f ∣_{j, k} 1 = f` for `AutomorphyFactor.slashLinearMap`. -/
theorem slash_one (k : ℤ) (f : X → V) : j.slashLinearMap k 1 f = f := by ext x; simp

/-- At `g = 1`, `AutomorphyFactor.slashLinearMap` is the identity linear map. -/
@[simp] theorem slashLinearMap_one (k : ℤ) : j.slashLinearMap (V := V) k 1 = LinearMap.id :=
  LinearMap.ext (j.slash_one k)

/-- Right action composition law `f ∣_{j, k} (g * h) = (f ∣_{j, k} g) ∣_{j, k} h`. -/
theorem slash_mul (k : ℤ) (g h : G) (f : X → V) :
    j.slashLinearMap k (g * h) f = j.slashLinearMap k h (j.slashLinearMap k g f) := by
  ext x; simp only [slashLinearMap_apply, apply_mul, mul_zpow, mul_smul]; exact smul_comm _ _ _

/-- Linear-map composition law `slashLinearMap k (g * h) = (slashLinearMap k h).comp (...)`. -/
theorem slashLinearMap_mul (k : ℤ) (g h : G) :
    j.slashLinearMap (V := V) k (g * h) = (j.slashLinearMap k h).comp (j.slashLinearMap k g) :=
  LinearMap.ext (j.slash_mul k g h)

/-- Additivity `(f₁ + f₂) ∣_{j, k} g = f₁ ∣_{j, k} g + f₂ ∣_{j, k} g`. -/
theorem slash_add (k : ℤ) (g : G) (f₁ f₂ : X → V) :
    j.slashLinearMap k g (f₁ + f₂) = j.slashLinearMap k g f₁ + j.slashLinearMap k g f₂ :=
  map_add (j.slashLinearMap k g) f₁ f₂

/-- `R`-scalar linearity `(r • f) ∣_{j, k} g = r • (f ∣_{j, k} g)`. -/
theorem slash_smul (k : ℤ) (g : G) (r : R) (f : X → V) :
    j.slashLinearMap k g (r • f) = r • j.slashLinearMap k g f := map_smul (j.slashLinearMap k g) r f

/-- At weight `0`, `AutomorphyFactor.slashLinearMap` acts by precomposition `f (g • x)`. -/
theorem slashLinearMap_zero_weight (g : G) (f : X → V) (x : X) :
    j.slashLinearMap 0 g f x = f (g • x) := by simp

/-- Bundled `SlashAction ℤ G (X → V)` induced by `j : AutomorphyFactor G X Rˣ`. -/
@[instance_reducible]
def toSlashAction : SlashAction ℤ G (X → V) where
  map k g f := j.slashLinearMap k g f
  zero_slash k g := map_zero (j.slashLinearMap k g)
  slash_one := j.slash_one
  slash_mul := j.slash_mul
  add_slash := j.slash_add
end FixedFactor

/-- Multiplication by `x ↦ η(x)^k` as an explicit `R`-linear automorphism of `X → V`. -/
def frameTwistEquiv (η : X → Rˣ) (k : ℤ) : (X → V) ≃ₗ[R] (X → V) where
  toFun f x := (η x ^ k : Rˣ) • f x
  map_add' f₁ f₂ := by ext x; exact smul_add _ _ _
  map_smul' r f := by
    ext x; simp only [Pi.smul_apply, RingHom.id_apply, Units.smul_def, smul_smul, mul_comm]
  invFun f x := (η x ^ (-k) : Rˣ) • f x
  left_inv f := by
    ext x; dsimp only; rw [← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  right_inv f := by
    ext x; dsimp only; rw [← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

/-- Pointwise evaluation formula for `AutomorphyFactor.frameTwistEquiv`. -/
@[simp, grind =] theorem frameTwistEquiv_apply (η : X → Rˣ) (k : ℤ) (f : X → V) (x : X) :
    frameTwistEquiv (V := V) η k f x = (η x ^ k : Rˣ) • f x := by rfl

/-- Pointwise evaluation formula for `(AutomorphyFactor.frameTwistEquiv η k).symm`. -/
@[simp, grind =] theorem frameTwistEquiv_symm_apply (η : X → Rˣ) (k : ℤ) (f : X → V) (x : X) :
    (frameTwistEquiv (V := V) η k).symm f x = (η x ^ (-k) : Rˣ) • f x := by rfl

/-- Explicit `R`-linear intertwining of weight-`k` slash operators across `j₁ = δ η * j₂`. -/
theorem slashLinearMap_frameTwistEquiv_of_eq_coboundary_mul {j₁ j₂ : AutomorphyFactor G X Rˣ}
    {η : X → Rˣ} (hη : ∀ (g : G) (x : X), j₁ g x = automorphyCoboundary η g x * j₂ g x)
    (k : ℤ) (g : G) (f : X → V) :
    j₁.slashLinearMap k g (frameTwistEquiv η k f) =
      frameTwistEquiv η k (j₂.slashLinearMap k g f) := by
  ext x
  simp only [slashLinearMap_apply, frameTwistEquiv_apply, hη g x, automorphyCoboundary_apply,
    mul_zpow, inv_zpow, ← mul_smul]
  congr 1; have hcancel : η (g • x) ^ (-k) * η (g • x) ^ k = 1 := by
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  rw [show (η x ^ (-k))⁻¹ = η x ^ k by rw [← zpow_neg, neg_neg]]
  calc
    (η (g • x) ^ (-k) * η x ^ k * j₂ g x ^ (-k)) * η (g • x) ^ k
        = (η (g • x) ^ (-k) * η (g • x) ^ k) * (η x ^ k * j₂ g x ^ (-k)) := by ac_rfl
    _ = η x ^ k * j₂ g x ^ (-k) := by rw [hcancel, one_mul]

/-- Cohomologous factors of automorphy induce intertwined weight-`k` `R`-linear slash actions. -/
theorem IsCohomologous.exists_linearEquiv_intertwining_slashLinearMap
    {j₁ j₂ : AutomorphyFactor G X Rˣ} (h : IsCohomologous j₁ j₂) (k : ℤ) :
    ∃ T : (X → V) ≃ₗ[R] (X → V), ∀ (g : G) (f : X → V),
      j₁.slashLinearMap k g (T f) = T (j₂.slashLinearMap k g f) := by
  obtain ⟨η, hη⟩ := h
  exact ⟨frameTwistEquiv η k, slashLinearMap_frameTwistEquiv_of_eq_coboundary_mul hη k⟩
end SlashOperators

section GradedAlgebra
variable {G X R A : Type*} [Monoid G] [MulAction G X] [CommSemiring R] [CommSemiring A]
  [Algebra R A]
/-- Graded multiplicativity `(f₁ * f₂) ∣_{j, k₁ + k₂} g = (f₁ ∣_{j, k₁} g) * (f₂ ∣_{j, k₂} g)`. -/
theorem slashLinearMap_mul_graded (j : AutomorphyFactor G X Rˣ) (k₁ k₂ : ℤ) (g : G)
    (f₁ f₂ : X → A) :
    j.slashLinearMap (k₁ + k₂) g (f₁ * f₂) =
      j.slashLinearMap k₁ g f₁ * j.slashLinearMap k₂ g f₂ := by
  ext x; simp only [slashLinearMap_apply, Pi.mul_apply, neg_add, zpow_add, Units.smul_def,
    Units.val_mul, Algebra.smul_def, map_mul]; ring

/-- The weight-`0` slash operator preserves the constant-`1` function in an `R`-algebra. -/
@[simp] theorem slashLinearMap_one_algebra (j : AutomorphyFactor G X Rˣ) (g : G) :
    j.slashLinearMap 0 g (1 : X → A) = 1 := by ext x; simp
end GradedAlgebra

end AutomorphyFactor

/-! ### Exact cocycle converse for raw slash operators -/

namespace MulAction

section RawSlash
variable {G X R V : Type*} [Monoid G] [MulAction G X] [CommSemiring R]
  [AddCommMonoid V] [Module R V]
/-- Unbundled weight-`1` slash operator `rawSlash μ g f x = (μ g x)⁻¹ • f (g • x)`. -/
def rawSlash (μ : G → X → Rˣ) (g : G) (f : X → V) (x : X) : V := ((μ g x)⁻¹ : Rˣ) • f (g • x)

/-- Pointwise evaluation formula for `MulAction.rawSlash`. -/
@[simp, grind =] theorem rawSlash_apply (μ : G → X → Rˣ) (g : G) (f : X → V) (x : X) :
    rawSlash μ g f x = ((μ g x)⁻¹ : Rˣ) • f (g • x) := by rfl

/-- **Cocycle characterization of right slash actions** given an `R`-faithful vector in `V`. -/
theorem rawSlash_one_and_mul_iff_isAutomorphyFactor (μ : G → X → Rˣ)
    (hv : ∃ v₀ : V, Function.Injective (fun r : R ↦ r • v₀)) :
    ((∀ f : X → V, rawSlash μ 1 f = f) ∧
        ∀ (g h : G) (f : X → V), rawSlash μ (g * h) f = rawSlash μ h (rawSlash μ g f)) ↔
      IsAutomorphyFactor μ := by
  constructor
  · rintro ⟨h1, hmul⟩; obtain ⟨v₀, hv₀⟩ := hv
    refine ⟨fun x ↦ ?_, fun g h x ↦ ?_⟩
    · have hx : (((μ 1 x)⁻¹ : Rˣ) : R) • v₀ = (1 : R) • v₀ := by
        simpa [rawSlash_apply, Units.smul_def] using congr_fun (h1 fun _ ↦ v₀) x
      exact inv_eq_one.mp (Units.ext (hv₀ hx))
    · have hx := congr_fun (hmul g h fun _ ↦ v₀) x
      simp only [rawSlash_apply] at hx
      rw [← mul_smul, mul_comm, ← mul_inv] at hx; simp only [Units.smul_def] at hx
      exact inv_inj.mp (Units.ext (hv₀ hx))
  · intro hμ
    let j : AutomorphyFactor G X Rˣ := AutomorphyFactor.ofIsAutomorphyFactor hμ
    have h_eq : ∀ (g : G) (f : X → V), rawSlash μ g f = j.slashLinearMap 1 g f := fun g f ↦ by
      ext x; simp [j]
    exact ⟨fun f ↦ by rw [h_eq, j.slash_one], fun g h f ↦ by rw [h_eq, h_eq, h_eq, j.slash_mul]⟩

/-- Specialization of `rawSlash_one_and_mul_iff_isAutomorphyFactor` to scalar functions `X → R`. -/
theorem rawSlash_self_one_and_mul_iff_isAutomorphyFactor (μ : G → X → Rˣ) :
    ((∀ f : X → R, rawSlash μ 1 f = f) ∧
        ∀ (g h : G) (f : X → R), rawSlash μ (g * h) f = rawSlash μ h (rawSlash μ g f)) ↔
      IsAutomorphyFactor μ :=
  rawSlash_one_and_mul_iff_isAutomorphyFactor μ ⟨1, fun _ _ h ↦ by simpa using h⟩
end RawSlash

end MulAction

/-! ### Stabilizer characters and Borel–Baily classical-to-group lifting -/

namespace AutomorphyFactor

section StabilizerChar
variable {G X : Type*} [Group G] [MulAction G X]

/-- Restriction of `j : AutomorphyFactor G X M` to `MulAction.stabilizer G x₀` as a `MonoidHom`. -/
def stabilizerChar {M : Type*} [Monoid M] (j : AutomorphyFactor G X M) (x₀ : X) :
    MulAction.stabilizer G x₀ →* M where
  toFun u := j u.1 x₀
  map_one' := j.apply_one x₀
  map_mul' u₁ u₂ := by rw [Subgroup.coe_mul, j.apply_mul, MulAction.mem_stabilizer_iff.mp u₂.2]

/-- Evaluation of `j.stabilizerChar x₀` at `u : MulAction.stabilizer G x₀`. -/
@[simp, grind =] theorem stabilizerChar_apply {M : Type*} [Monoid M] (j : AutomorphyFactor G X M)
    (x₀ : X) (u : MulAction.stabilizer G x₀) : j.stabilizerChar x₀ u = j u.1 x₀ := by rfl

/-- The trivial factor of automorphy `1` has trivial stabilizer character at every `x₀ : X`. -/
@[simp] theorem stabilizerChar_one {M : Type*} [Monoid M] (x₀ : X) :
    (1 : AutomorphyFactor G X M).stabilizerChar x₀ = 1 := by ext u; rfl

/-- Multiplicativity of `stabilizerChar` in the factor of automorphy. -/
theorem stabilizerChar_mul {M : Type*} [CommMonoid M] (j₁ j₂ : AutomorphyFactor G X M) (x₀ : X) :
    (j₁ * j₂).stabilizerChar x₀ = j₁.stabilizerChar x₀ * j₂.stabilizerChar x₀ := by ext u; rfl

/-- Inversion compatibility of `stabilizerChar` in the factor of automorphy. -/
theorem stabilizerChar_inv {M : Type*} [CommGroup M] (j : AutomorphyFactor G X M) (x₀ : X) :
    j⁻¹.stabilizerChar x₀ = (j.stabilizerChar x₀)⁻¹ := by ext u; rfl

/-- Integer-power compatibility of `stabilizerChar` in the factor of automorphy. -/
theorem stabilizerChar_zpow {M : Type*} [CommGroup M] (j : AutomorphyFactor G X M) (k : ℤ)
    (x₀ : X) : (j ^ k).stabilizerChar x₀ = j.stabilizerChar x₀ ^ k := by ext u; rfl

/-- Every automorphic coboundary restricts to `1` on `MulAction.stabilizer G x₀`. -/
@[simp] theorem stabilizerChar_automorphyCoboundary {M : Type*} [CommGroup M] (η : X → M)
    (x₀ : X) : (automorphyCoboundary η : AutomorphyFactor G X M).stabilizerChar x₀ = 1 := by
  ext u; simp [MulAction.mem_stabilizer_iff.mp u.2]

/-- Cohomology invariance of stabilizer characters at every basepoint `x₀ : X`. -/
theorem IsCohomologous.stabilizerChar_eq {M : Type*} [CommGroup M]
    {j₁ j₂ : AutomorphyFactor G X M} (h : IsCohomologous j₁ j₂) (x₀ : X) :
    j₁.stabilizerChar x₀ = j₂.stabilizerChar x₀ := by
  obtain ⟨η, hη⟩ := h; ext u; rw [stabilizerChar_apply, hη u.1 x₀, automorphyCoboundary_apply,
    MulAction.mem_stabilizer_iff.mp u.2, mul_inv_cancel, one_mul, stabilizerChar_apply]
end StabilizerChar

section BorelBaily
variable {G X R : Type*} [Group G] [MulAction G X] [CommSemiring R]

/-- Classical `(Γ, ψ, k)`-automorphic `R`-submodule of `X → V`. -/
def classicalAutomorphicSubmodule (j : AutomorphyFactor G X Rˣ) (Γ : Subgroup G) (ψ : Γ →* Rˣ)
    (k : ℤ) (V : Type*) [AddCommMonoid V] [Module R V] : Submodule R (X → V) where
  carrier := {f : X → V | ∀ γ : Γ, j.slashLinearMap k γ.1 f = (ψ γ : Rˣ) • f}
  zero_mem' _ := by simp
  add_mem' {f₁ f₂} hf₁ hf₂ γ := by rw [map_add, hf₁ γ, hf₂ γ, smul_add]
  smul_mem' r {f} hf γ := by rw [map_smul, hf γ, Units.smul_def, smul_comm, ← Units.smul_def]

/-- Group-level `(Γ, ψ; Stab_G(x₀), χ_{j, x₀}^{-k})`-biequivariant `R`-submodule of `G → V`. -/
def groupAutomorphicSubmodule (j : AutomorphyFactor G X Rˣ) (x₀ : X) (Γ : Subgroup G)
    (ψ : Γ →* Rˣ) (k : ℤ) (V : Type*) [AddCommMonoid V] [Module R V] : Submodule R (G → V) where
  carrier := {Φ : G → V |
    (∀ (γ : Γ) (g : G), Φ (γ.1 * g) = (ψ γ : Rˣ) • Φ g) ∧
      ∀ (u : MulAction.stabilizer G x₀) (g : G),
        Φ (g * u.1) = (j.stabilizerChar x₀ u ^ (-k) : Rˣ) • Φ g}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {Φ₁ Φ₂} h₁ h₂ :=
    ⟨fun γ g ↦ by dsimp only [Pi.add_apply]; rw [h₁.1 γ g, h₂.1 γ g, smul_add],
      fun u g ↦ by dsimp only [Pi.add_apply]; rw [h₁.2 u g, h₂.2 u g, smul_add]⟩
  smul_mem' r {Φ} h :=
    ⟨fun γ g ↦ by
        dsimp only [Pi.smul_apply]; rw [h.1 γ g, Units.smul_def, smul_comm, ← Units.smul_def],
      fun u g ↦ by
        dsimp only [Pi.smul_apply]; rw [h.2 u g, Units.smul_def, smul_comm, ← Units.smul_def]⟩

/-- Borel–Baily `R`-linear lifting map `f ↦ (g ↦ (f ∣_{j, k} g)(x₀))`. -/
def borelBailyLiftLinearMap (j : AutomorphyFactor G X Rˣ) (x₀ : X) (Γ : Subgroup G)
    (ψ : Γ →* Rˣ) (k : ℤ) (V : Type*) [AddCommMonoid V] [Module R V] :
    j.classicalAutomorphicSubmodule Γ ψ k V →ₗ[R] j.groupAutomorphicSubmodule x₀ Γ ψ k V where
  toFun f :=
    ⟨fun g ↦ j.slashLinearMap k g f.1 x₀,
      ⟨fun γ g ↦ by
        dsimp only
        rw [j.slash_mul k γ.1 g f.1, f.2 γ, Units.smul_def, j.slash_smul, Pi.smul_apply,
          ← Units.smul_def],
      fun u g ↦ by
        dsimp only
        rw [j.slash_mul k g u.1 f.1, slashLinearMap_apply, MulAction.mem_stabilizer_iff.mp u.2,
          stabilizerChar_apply]⟩⟩
  map_add' f₁ f₂ := by ext g; exact congr_fun (map_add (j.slashLinearMap k g) f₁.1 f₂.1) x₀
  map_smul' r f := by ext g; exact congr_fun (map_smul (j.slashLinearMap k g) r f.1) x₀

section SubmoduleAPI
variable {V : Type*} [AddCommMonoid V] [Module R V]

/-- Membership characterization for `AutomorphyFactor.classicalAutomorphicSubmodule`. -/
@[simp, grind =] theorem mem_classicalAutomorphicSubmodule_iff {j : AutomorphyFactor G X Rˣ}
    {Γ : Subgroup G} {ψ : Γ →* Rˣ} {k : ℤ} {f : X → V} :
    f ∈ j.classicalAutomorphicSubmodule Γ ψ k V ↔
      ∀ γ : Γ, j.slashLinearMap k γ.1 f = (ψ γ : Rˣ) • f := Iff.rfl

/-- Pointwise membership criterion for `AutomorphyFactor.classicalAutomorphicSubmodule`. -/
theorem mem_classicalAutomorphicSubmodule_iff_apply {j : AutomorphyFactor G X Rˣ} {Γ : Subgroup G}
    {ψ : Γ →* Rˣ} {k : ℤ} {f : X → V} :
    f ∈ j.classicalAutomorphicSubmodule Γ ψ k V ↔
      ∀ (γ : Γ) (x : X), (j γ.1 x ^ (-k) : Rˣ) • f (γ.1 • x) = (ψ γ : Rˣ) • f x := by
  simp [funext_iff]

/-- Criterion `f (γ • x) = (ψ γ * j γ x ^ k) • f x` for `classicalAutomorphicSubmodule`. -/
theorem mem_classicalAutomorphicSubmodule_iff_smul_eq {j : AutomorphyFactor G X Rˣ}
    {Γ : Subgroup G} {ψ : Γ →* Rˣ} {k : ℤ} {f : X → V} :
    f ∈ j.classicalAutomorphicSubmodule Γ ψ k V ↔
      ∀ (γ : Γ) (x : X), f (γ.1 • x) = (ψ γ * j γ.1 x ^ k : Rˣ) • f x := by
  rw [mem_classicalAutomorphicSubmodule_iff_apply]
  refine forall₂_congr fun γ x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg ((j γ.1 x ^ k : Rˣ) • ·) h
    simpa only [← mul_smul, ← zpow_add, add_neg_cancel, neg_add_cancel, zpow_zero, one_smul,
      mul_comm (j γ.1 x ^ k)] using h'
  · rw [h, ← mul_smul, mul_left_comm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- Membership characterization for `AutomorphyFactor.groupAutomorphicSubmodule`. -/
@[simp, grind =] theorem mem_groupAutomorphicSubmodule_iff {j : AutomorphyFactor G X Rˣ} {x₀ : X}
    {Γ : Subgroup G} {ψ : Γ →* Rˣ} {k : ℤ} {Φ : G → V} :
    Φ ∈ j.groupAutomorphicSubmodule x₀ Γ ψ k V ↔
      (∀ (γ : Γ) (g : G), Φ (γ.1 * g) = (ψ γ : Rˣ) • Φ g) ∧
        ∀ (u : MulAction.stabilizer G x₀) (g : G),
          Φ (g * u.1) = (j.stabilizerChar x₀ u ^ (-k) : Rˣ) • Φ g := Iff.rfl

/-- Pointwise evaluation formula for `AutomorphyFactor.borelBailyLiftLinearMap`. -/
@[simp, grind =] theorem borelBailyLiftLinearMap_apply (j : AutomorphyFactor G X Rˣ) (x₀ : X)
    (Γ : Subgroup G) (ψ : Γ →* Rˣ) (k : ℤ) (f : j.classicalAutomorphicSubmodule Γ ψ k V) (g : G) :
    (j.borelBailyLiftLinearMap x₀ Γ ψ k V f).1 g = (j g x₀ ^ (-k) : Rˣ) • f.1 (g • x₀) := by rfl

/-- Orbit invariance of `g ↦ j(g, x₀)^k • Φ(g)` for `Φ ∈ groupAutomorphicSubmodule`. -/
theorem zpow_smul_eq_of_mem_groupAutomorphicSubmodule {j : AutomorphyFactor G X Rˣ} {x₀ : X}
    {Γ : Subgroup G} {ψ : Γ →* Rˣ} {k : ℤ} {Φ : G → V}
    (hΦ : Φ ∈ j.groupAutomorphicSubmodule x₀ Γ ψ k V) {g₁ g₂ : G} (hg : g₁ • x₀ = g₂ • x₀) :
    (j g₁ x₀ ^ k : Rˣ) • Φ g₁ = (j g₂ x₀ ^ k : Rˣ) • Φ g₂ := by
  let u : MulAction.stabilizer G x₀ := ⟨g₁⁻¹ * g₂, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hg, inv_smul_smul]⟩
  rw [show g₂ = g₁ * u.1 by simp [u], hΦ.2 u g₁, j.apply_mul g₁ u.1 x₀,
    MulAction.mem_stabilizer_iff.mp u.2, mul_zpow, stabilizerChar_apply, ← mul_smul, mul_assoc,
    ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
end SubmoduleAPI

section TransitiveBorelBaily
variable [MulAction.IsPretransitive G X]

/-- **Borel–Baily Classical-to-Group Automorphic Lifting Equivalence** on pretransitive `X`. -/
noncomputable def borelBailyLiftEquiv (j : AutomorphyFactor G X Rˣ) (x₀ : X) (Γ : Subgroup G)
    (ψ : Γ →* Rˣ) (k : ℤ) (V : Type*) [AddCommMonoid V] [Module R V] :
    j.classicalAutomorphicSubmodule Γ ψ k V ≃ₗ[R] j.groupAutomorphicSubmodule x₀ Γ ψ k V := by
  let descFun : j.groupAutomorphicSubmodule x₀ Γ ψ k V → X → V := fun Φ x ↦
    let g := Classical.choose (MulAction.exists_smul_eq G x₀ x)
    (j g x₀ ^ k : Rˣ) • Φ.1 g
  have hdesc : ∀ (Φ : j.groupAutomorphicSubmodule x₀ Γ ψ k V) (g : G),
      descFun Φ (g • x₀) = (j g x₀ ^ k : Rˣ) • Φ.1 g := fun Φ g ↦
    zpow_smul_eq_of_mem_groupAutomorphicSubmodule Φ.2
      (Classical.choose_spec (MulAction.exists_smul_eq G x₀ (g • x₀)))
  refine LinearEquiv.ofLinearMap (j.borelBailyLiftLinearMap x₀ Γ ψ k V)
    { toFun := fun Φ ↦ ⟨descFun Φ, fun γ ↦ by
        ext x; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
        rw [slashLinearMap_apply, Pi.smul_apply, mul_smul (γ.1 : G) g x₀ |>.symm,
          hdesc Φ (γ.1 * g), hdesc Φ g, Φ.2.1 γ g, j.apply_mul γ.1 g x₀, mul_zpow]
        simp only [← mul_smul]; congr 1
        rw [show ((j γ.1 (g • x₀) ^ k * j g x₀ ^ k) * ψ γ) =
          j γ.1 (g • x₀) ^ k * (ψ γ * j g x₀ ^ k) by ac_rfl, ← mul_assoc, ← zpow_add,
          neg_add_cancel, zpow_zero, one_mul]⟩
      map_add' := fun Φ₁ Φ₂ ↦ by
        ext x; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
        change descFun (Φ₁ + Φ₂) (g • x₀) = descFun Φ₁ (g • x₀) + descFun Φ₂ (g • x₀)
        rw [hdesc, hdesc, hdesc]; exact smul_add _ _ _
      map_smul' := fun r Φ ↦ by
        ext x; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
        change descFun (r • Φ) (g • x₀) = r • descFun Φ (g • x₀); rw [hdesc, hdesc]
        change (j g x₀ ^ k : Rˣ) • (r • Φ.1 g) = r • ((j g x₀ ^ k : Rˣ) • Φ.1 g)
        rw [Units.smul_def, smul_comm, ← Units.smul_def] }
    (LinearMap.ext fun Φ ↦ Subtype.ext <| funext fun g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, borelBailyLiftLinearMap_apply,
        LinearMap.coe_mk, AddHom.coe_mk, hdesc Φ g, ← mul_smul, ← zpow_add, neg_add_cancel,
        zpow_zero, one_smul])
    (LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦ by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        hdesc _ g, borelBailyLiftLinearMap_apply, ← mul_smul, ← zpow_add, add_neg_cancel,
        zpow_zero, one_smul])

/-- Pointwise evaluation formula for `AutomorphyFactor.borelBailyLiftEquiv`. -/
@[simp, grind =] theorem borelBailyLiftEquiv_apply {V : Type*} [AddCommMonoid V] [Module R V]
    (j : AutomorphyFactor G X Rˣ) (x₀ : X) (Γ : Subgroup G) (ψ : Γ →* Rˣ) (k : ℤ)
    (f : j.classicalAutomorphicSubmodule Γ ψ k V) (g : G) :
    (j.borelBailyLiftEquiv x₀ Γ ψ k V f).1 g = (j g x₀ ^ (-k) : Rˣ) • f.1 (g • x₀) := by rfl

/-- The underlying linear map of `borelBailyLiftEquiv` is `borelBailyLiftLinearMap`. -/
@[simp] theorem borelBailyLiftEquiv_toLinearMap {V : Type*} [AddCommMonoid V] [Module R V]
    (j : AutomorphyFactor G X Rˣ) (x₀ : X) (Γ : Subgroup G) (ψ : Γ →* Rˣ) (k : ℤ) :
    (j.borelBailyLiftEquiv x₀ Γ ψ k V).toLinearMap = j.borelBailyLiftLinearMap x₀ Γ ψ k V := by rfl

/-- Inverse formula `((borelBailyLiftEquiv ...).symm Φ) (g • x₀) = j(g, x₀)^k • Φ(g)`. -/
@[simp, grind =] theorem borelBailyLiftEquiv_symm_apply_smul {V : Type*} [AddCommMonoid V]
    [Module R V] (j : AutomorphyFactor G X Rˣ) (x₀ : X) (Γ : Subgroup G) (ψ : Γ →* Rˣ) (k : ℤ)
    (Φ : j.groupAutomorphicSubmodule x₀ Γ ψ k V) (g : G) :
    ((j.borelBailyLiftEquiv x₀ Γ ψ k V).symm Φ).1 (g • x₀) = (j g x₀ ^ k : Rˣ) • Φ.1 g := by
  have h := congrArg (fun Ψ : j.groupAutomorphicSubmodule x₀ Γ ψ k V ↦ Ψ.1 g)
    ((j.borelBailyLiftEquiv x₀ Γ ψ k V).apply_symm_apply Φ)
  simpa only [borelBailyLiftEquiv_apply, ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero,
    one_smul] using congrArg ((j g x₀ ^ k : Rˣ) • ·) h

/-- Existence and uniqueness of the classical automorphic descent `f_Φ` on pretransitive `X`. -/
theorem existsUnique_classicalAutomorphic_of_groupAutomorphic {V : Type*} [AddCommMonoid V]
    [Module R V] (j : AutomorphyFactor G X Rˣ) (x₀ : X) (Γ : Subgroup G) (ψ : Γ →* Rˣ) (k : ℤ)
    (Φ : j.groupAutomorphicSubmodule x₀ Γ ψ k V) :
    ∃! f : j.classicalAutomorphicSubmodule Γ ψ k V,
      ∀ g : G, f.1 (g • x₀) = (j g x₀ ^ k : Rˣ) • Φ.1 g := by
  refine ⟨(j.borelBailyLiftEquiv x₀ Γ ψ k V).symm Φ,
    borelBailyLiftEquiv_symm_apply_smul j x₀ Γ ψ k Φ, fun f hf ↦ ?_⟩
  ext x; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  rw [hf g, borelBailyLiftEquiv_symm_apply_smul]
end TransitiveBorelBaily

end BorelBaily

end AutomorphyFactor

/-! ### Upper-half-plane automorphy factor and $\mathrm{SL}_2(\mathbb{R})$ lifting -/

noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace UpperHalfPlane

/-- Classical factor of automorphy `j_{\mathrm{cl}}(g, τ) = c τ + d ∈ ℂˣ` for `SL(2, ℝ)` on `ℍ`. -/
def automorphyFactor : AutomorphyFactor SL(2, ℝ) ℍ ℂˣ where
  toFun g τ := Units.mk0 (denom (mapGL ℝ g) τ) (denom_ne_zero (mapGL ℝ g) τ)
  map_one' τ := by ext; simp
  map_mul' g h τ := Units.ext (Matrix.SpecialLinearGroup.denom_mapGL_mul g h τ)

/-- Definitional formula for `UpperHalfPlane.automorphyFactor` as a nonzero unit in `ℂˣ`. -/
theorem automorphyFactor_def (g : SL(2, ℝ)) (τ : ℍ) :
    automorphyFactor g τ = Units.mk0 (denom (mapGL ℝ g) τ) (denom_ne_zero (mapGL ℝ g) τ) := by rfl

/-- Coercion of `UpperHalfPlane.automorphyFactor g τ` to `ℂ` equals `denom (mapGL ℝ g) τ`. -/
@[simp, grind =] theorem val_automorphyFactor_apply (g : SL(2, ℝ)) (τ : ℍ) :
    (automorphyFactor g τ : ℂ) = denom (mapGL ℝ g) τ := by rfl

/-- Explicit matrix-entry formula `(automorphyFactor g τ : ℂ) = g 1 0 * τ + g 1 1`. -/
theorem val_automorphyFactor_eq_add (g : SL(2, ℝ)) (τ : ℍ) :
    (automorphyFactor g τ : ℂ) = (g 1 0 : ℂ) * τ + g 1 1 := by simp [denom, mapGL_coe_matrix]

/-- At `-1 : SL(2, ℝ)`, `UpperHalfPlane.automorphyFactor` evaluates to `-1 : ℂˣ`. -/
@[simp] theorem automorphyFactor_neg_one (τ : ℍ) : automorphyFactor (-1 : SL(2, ℝ)) τ = -1 := by
  ext; simp [denom]

/-- Negating `g : SL(2, ℝ)` negates `UpperHalfPlane.automorphyFactor g τ`. -/
theorem automorphyFactor_neg (g : SL(2, ℝ)) (τ : ℍ) :
    automorphyFactor (-g) τ = -automorphyFactor g τ := by ext; simp [denom, mapGL_coe_matrix]; ring

/-- On Mathlib's Iwasawa section `τ.toSL2R`, `automorphyFactor τ.toSL2R I = (√τ.im)⁻¹`. -/
theorem val_automorphyFactor_toSL2R_I (τ : ℍ) :
    (automorphyFactor τ.toSL2R UpperHalfPlane.I : ℂ) = ((√τ.im)⁻¹ : ℝ) := by
  simp [denom, mapGL_coe_matrix]

/-- Imaginary-part transformation identity `(g • τ).im * |c τ + d|² = τ.im`. -/
theorem im_smul_mul_normSq_automorphyFactor (g : SL(2, ℝ)) (τ : ℍ) :
    (g • τ).im * Complex.normSq (automorphyFactor g τ : ℂ) = τ.im := by
  rw [← mapGL_smul, val_automorphyFactor_apply, im_smul_eq_div_normSq]
  simp [div_mul_cancel₀ _ (normSq_denom_ne_zero (mapGL ℝ g) τ.im_ne_zero)]

/-- Coordinate characterization `g ∈ Stab_{SL(2, ℝ)}(I) ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0`. -/
theorem mem_stabilizer_I_iff (g : SL(2, ℝ)) :
    g ∈ MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  rw [MulAction.mem_stabilizer_iff, ← mapGL_smul, gl_smul_I_eq_I_iff_of_pos (by simp)]
  simp [mapGL_coe_matrix]

/-- Every matrix in `MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I` satisfies `gᵀ * g = 1`. -/
theorem transpose_mul_self_of_mem_stabilizer_I {g : SL(2, ℝ)}
    (hg : g ∈ MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).transpose * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  obtain ⟨h00, h01⟩ := (mem_stabilizer_I_iff g).mp hg
  have hdet := g.det_coe; rw [Matrix.det_fin_two] at hdet
  change g.1 0 0 = g.1 1 1 at h00; change g.1 0 1 = -g.1 1 0 at h01; rw [← h00, h01] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← h00, h01] <;>
    linarith

/-- Exact identification `Stab_{SL(2, ℝ)}(I) = SO(2, ℝ)`: `g • I = I ↔ gᵀ * g = 1`. -/
theorem mem_stabilizer_I_iff_transpose_mul_self (g : SL(2, ℝ)) :
    g ∈ MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ).transpose * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  refine ⟨transpose_mul_self_of_mem_stabilizer_I, fun horth ↦ ?_⟩
  rw [mem_stabilizer_I_iff]
  have hdet := g.det_coe; rw [Matrix.det_fin_two] at hdet
  have h00 : g.1 0 0 * g.1 0 0 + g.1 1 0 * g.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun horth 0) 0
  have h11 : g.1 0 1 * g.1 0 1 + g.1 1 1 * g.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun horth 1) 1
  change g.1 0 0 = g.1 1 1 ∧ g.1 0 1 = -g.1 1 0
  constructor <;> nlinarith [sq_nonneg (g.1 0 0 - g.1 1 1), sq_nonneg (g.1 0 1 + g.1 1 0)]

/-- Stabilizer character formula `χ_{j_{\mathrm{cl}}, I}(u) = u_{0, 0} + i u_{1, 0}`. -/
theorem val_stabilizerChar_I (u : MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I) :
    (automorphyFactor.stabilizerChar UpperHalfPlane.I u : ℂ) =
      (u.1 0 0 : ℂ) + (u.1 1 0 : ℂ) * Complex.I := by
  obtain ⟨h00, _⟩ := (mem_stabilizer_I_iff u.1).mp u.2
  rw [AutomorphyFactor.stabilizerChar_apply, val_automorphyFactor_eq_add, h00]; simp [add_comm]

/-- Unit-circle norm `‖(automorphyFactor.stabilizerChar I u : ℂ)‖ = 1` on `Stab_{SL(2, ℝ)}(I)`. -/
theorem norm_stabilizerChar_I (u : MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I) :
    ‖(automorphyFactor.stabilizerChar UpperHalfPlane.I u : ℂ)‖ = 1 := by
  obtain ⟨h00, h01⟩ := (mem_stabilizer_I_iff u.1).mp u.2
  have hdet := u.1.det_coe; rw [Matrix.det_fin_two] at hdet
  change u.1.1 0 0 = u.1.1 1 1 at h00; change u.1.1 0 1 = -u.1.1 1 0 at h01
  rw [← h00, h01] at hdet
  have hsq : (u.1 0 0) ^ 2 + (u.1 1 0) ^ 2 = 1 := by linear_combination hdet
  rw [val_stabilizerChar_I, Complex.norm_eq_sqrt_sq_add_sq]; simpa using congrArg Real.sqrt hsq

/-- `UpperHalfPlane.automorphyFactor` is not cohomologous to `1` in `H¹(SL(2, ℝ), (ℂˣ)^ℍ)`. -/
theorem not_isCohomologous_automorphyFactor_one :
    ¬ AutomorphyFactor.IsCohomologous automorphyFactor 1 := by
  intro h; have hchar := h.stabilizerChar_eq UpperHalfPlane.I
  let negOne : MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I :=
    ⟨-1, (mem_stabilizer_I_iff (-1)).mpr (by simp)⟩
  have hval := congrArg (fun χ ↦ (χ negOne : ℂ)) hchar
  simp only [AutomorphyFactor.stabilizerChar_apply, automorphyFactor_neg_one, Units.val_neg,
    Units.val_one, AutomorphyFactor.stabilizerChar_one, MonoidHom.one_apply, negOne] at hval
  norm_num at hval

/-- Compatibility bridge between `automorphyFactor.slashLinearMap` and `ModularForm` `∣[k]`. -/
theorem automorphyFactor_slashLinearMap_eq_slash (k : ℤ) (g : SL(2, ℝ)) (f : ℍ → ℂ) :
    automorphyFactor.slashLinearMap k g f = f ∣[k] mapGL ℝ g := by
  ext τ; simp [ModularForm.slash_apply, Units.smul_def, σ_eq_refl_of_det_pos, mapGL_smul, mul_comm]

/-- Membership in `classicalAutomorphicSubmodule Γ 1 k ℂ` iff `∀ γ ∈ Γ, f ∣[k] mapGL ℝ γ = f`. -/
theorem mem_classicalAutomorphicSubmodule_iff_slash {Γ : Subgroup SL(2, ℝ)} {k : ℤ} {f : ℍ → ℂ} :
    f ∈ automorphyFactor.classicalAutomorphicSubmodule Γ 1 k ℂ ↔
      ∀ γ ∈ Γ, f ∣[k] mapGL ℝ γ = f := by
  rw [AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff]
  exact ⟨fun hf γ hγ ↦ by simpa [automorphyFactor_slashLinearMap_eq_slash] using hf ⟨γ, hγ⟩,
    fun hf ⟨γ, hγ⟩ ↦ by simpa [automorphyFactor_slashLinearMap_eq_slash] using hf γ hγ⟩

/-- `ℂ`-linear isomorphism between `SlashInvariantForm (Γ.map (mapGL ℝ)) k` and
`automorphyFactor.classicalAutomorphicSubmodule Γ 1 k ℂ`. -/
def slashInvariantFormLinearEquivClassical (Γ : Subgroup SL(2, ℝ)) (k : ℤ) :
    SlashInvariantForm (Γ.map (mapGL ℝ)) k ≃ₗ[ℂ]
      automorphyFactor.classicalAutomorphicSubmodule Γ 1 k ℂ where
  toFun f := ⟨⇑f, mem_classicalAutomorphicSubmodule_iff_slash.mpr fun γ hγ ↦
    f.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem (mapGL ℝ) hγ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    { toFun := f.1
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩; exact (mem_classicalAutomorphicSubmodule_iff_slash.mp f.2) γ hγ }
  left_inv f := SlashInvariantForm.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- Pointwise evaluation of `UpperHalfPlane.slashInvariantFormLinearEquivClassical`. -/
@[simp] theorem slashInvariantFormLinearEquivClassical_apply (Γ : Subgroup SL(2, ℝ)) (k : ℤ)
    (f : SlashInvariantForm (Γ.map (mapGL ℝ)) k) (τ : ℍ) :
    (slashInvariantFormLinearEquivClassical Γ k f).1 τ = f τ := by rfl

/-- Pointwise evaluation of `(UpperHalfPlane.slashInvariantFormLinearEquivClassical Γ k).symm`. -/
@[simp] theorem slashInvariantFormLinearEquivClassical_symm_apply (Γ : Subgroup SL(2, ℝ)) (k : ℤ)
    (f : automorphyFactor.classicalAutomorphicSubmodule Γ 1 k ℂ) (τ : ℍ) :
    (slashInvariantFormLinearEquivClassical Γ k).symm f τ = f.1 τ := by rfl

/-- Specialization of `borelBailyLiftEquiv` to `SL(2, ℝ)` on `ℍ` at `UpperHalfPlane.I` for
`SlashInvariantForm (Γ.map (mapGL ℝ)) k`. -/
def slashInvariantFormBorelBailyEquiv (Γ : Subgroup SL(2, ℝ)) (k : ℤ) :
    SlashInvariantForm (Γ.map (mapGL ℝ)) k ≃ₗ[ℂ]
      automorphyFactor.groupAutomorphicSubmodule UpperHalfPlane.I Γ 1 k ℂ :=
  (slashInvariantFormLinearEquivClassical Γ k).trans
    (automorphyFactor.borelBailyLiftEquiv UpperHalfPlane.I Γ 1 k ℂ)

/-- Pointwise evaluation formula for `UpperHalfPlane.slashInvariantFormBorelBailyEquiv`. -/
@[simp] theorem slashInvariantFormBorelBailyEquiv_apply (Γ : Subgroup SL(2, ℝ)) (k : ℤ)
    (f : SlashInvariantForm (Γ.map (mapGL ℝ)) k) (g : SL(2, ℝ)) :
    (slashInvariantFormBorelBailyEquiv Γ k f).1 g =
      ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ (-k) * f (g • UpperHalfPlane.I) := by
  simp [slashInvariantFormBorelBailyEquiv, Units.smul_def, denom, mapGL_coe_matrix]

/-- Pointwise inverse formula for `(UpperHalfPlane.slashInvariantFormBorelBailyEquiv Γ k).symm`. -/
@[simp] theorem slashInvariantFormBorelBailyEquiv_symm_apply_smul (Γ : Subgroup SL(2, ℝ)) (k : ℤ)
    (Φ : automorphyFactor.groupAutomorphicSubmodule UpperHalfPlane.I Γ 1 k ℂ) (g : SL(2, ℝ)) :
    (slashInvariantFormBorelBailyEquiv Γ k).symm Φ (g • UpperHalfPlane.I) =
      ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ k * Φ.1 g := by
  simp [slashInvariantFormBorelBailyEquiv, Units.smul_def, denom, mapGL_coe_matrix]

/-- Odd-weight vanishing on `ℍ` when `-1 ∈ Γ` and `Odd k`. -/
theorem classicalAutomorphicSubmodule_eq_bot_of_neg_one_mem {Γ : Subgroup SL(2, ℝ)}
    (hneg : -1 ∈ Γ) {k : ℤ} (hk : Odd k) :
    automorphyFactor.classicalAutomorphicSubmodule Γ 1 k ℂ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; ext τ
  have hτ := (AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff_smul_eq.mp hf) ⟨-1, hneg⟩ τ
  rw [show (⟨-1, hneg⟩ : Γ).1 • τ = τ by rw [← mapGL_smul]; simp, MonoidHom.one_apply, one_mul,
    show automorphyFactor (⟨-1, hneg⟩ : Γ).1 τ = -1 from automorphyFactor_neg_one τ,
    Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, hk.neg_one_zpow,
    smul_eq_mul, neg_one_mul] at hτ
  have h2 : (2 : ℂ) * f τ = 0 := by linear_combination hτ
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Odd-weight vanishing on `SL(2, ℝ)` when `-1 ∈ Γ` and `Odd k`. -/
theorem groupAutomorphicSubmodule_eq_bot_of_neg_one_mem {Γ : Subgroup SL(2, ℝ)} (hneg : -1 ∈ Γ)
    {k : ℤ} (hk : Odd k) :
    automorphyFactor.groupAutomorphicSubmodule UpperHalfPlane.I Γ 1 k ℂ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro Φ hΦ
  let e := automorphyFactor.borelBailyLiftEquiv UpperHalfPlane.I Γ 1 k ℂ
  have hf0 : (e.symm ⟨Φ, hΦ⟩).1 = 0 :=
    (Submodule.eq_bot_iff _).mp (classicalAutomorphicSubmodule_eq_bot_of_neg_one_mem hneg hk) _
      (e.symm ⟨Φ, hΦ⟩).2
  simpa using congrArg (fun x ↦ (e x).1) (Subtype.ext hf0 : e.symm ⟨Φ, hΦ⟩ = 0)

/-- Odd-weight vanishing for `SlashInvariantForm (Γ.map (mapGL ℝ)) k` when `-1 ∈ Γ` and `Odd k`. -/
theorem slashInvariantForm_eq_zero_of_neg_one_mem {Γ : Subgroup SL(2, ℝ)} (hneg : -1 ∈ Γ)
    {k : ℤ} (hk : Odd k) (f : SlashInvariantForm (Γ.map (mapGL ℝ)) k) : f = 0 := by
  apply (slashInvariantFormLinearEquivClassical Γ k).injective; rw [map_zero]
  exact Subtype.ext <|
    (Submodule.eq_bot_iff _).mp (classicalAutomorphicSubmodule_eq_bot_of_neg_one_mem hneg hk) _
      (slashInvariantFormLinearEquivClassical Γ k f).2

end UpperHalfPlane

end
