module

public import PaperLib.Algebra.NonAssociative.EmergentAlgebra.Absolute
public import PaperLib.Algebra.TQuasigroup.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Pre-Emergent and Emergent Algebras

This file defines **pre-emergent algebras** (`PaperLib.EmergentAlgebra.IsPreEmergentAlgebra`) and
**emergent algebras** (`PaperLib.EmergentAlgebra.IsEmergentAlgebra`) over a commutative scalar group
`Γ`
(equipped with an absolute filter `abs : Filter Γ` in the topological setting), together with
their derived approximate operations (`approxDiff`, `approxSum`, `approxInv`, `relDil`),
linearity/co-linearity/shuffle laws and deviation terms (`linDev`, `colinDev`, `curvatureTerm`),
relative-dilation conjugation (`relDilOps`), reusable locally-uniform composition lemmas, the
limiting difference/sum API (`limDiff`, `limSum`), and the necessity of local (rather than global)
uniform convergence (`subsingleton_of_tendstoUniformly_dil`).

## Main declarations

- `PaperLib.EmergentAlgebra.DilationOps`, `PaperLib.EmergentAlgebra.IsPreEmergentAlgebra`,
  `PaperLib.EmergentAlgebra.IsPreEmergentAlgebra.of_act`, `PaperLib.EmergentAlgebra.dilEquiv`,
  `PaperLib.EmergentAlgebra.mulAt`, `PaperLib.EmergentAlgebra.isLeftQuasigroup_mulAt`,
  `PaperLib.EmergentAlgebra.isIdempotent_mulAt`: dilation operations, pre-emergent axioms,
  inverse-pair
  bijections, and the idempotent left quasigroup bridge.
- `PaperLib.EmergentAlgebra.approxDiff`, `PaperLib.EmergentAlgebra.approxSum`,
  `PaperLib.EmergentAlgebra.approxInv`,
  `PaperLib.EmergentAlgebra.relDil`, `PaperLib.EmergentAlgebra.linDev`,
  `PaperLib.EmergentAlgebra.colinDev`,
  `PaperLib.EmergentAlgebra.curvatureTerm`: derived operations and linearity/curvature deviation
  terms.
- `PaperLib.EmergentAlgebra.IsLinear`, `PaperLib.EmergentAlgebra.IsCoLinear`,
  `PaperLib.EmergentAlgebra.IsShuffle`,
  `PaperLib.EmergentAlgebra.isLinear_iff_linDev_eq`,
  `PaperLib.EmergentAlgebra.isCoLinear_iff_colinDev_eq`,
  `PaperLib.EmergentAlgebra.IsShuffle.isLinear`, `PaperLib.EmergentAlgebra.IsShuffle.isCoLinear`:
  distributivity
  and mediality predicates and their deviation characterizations.
- `PaperLib.EmergentAlgebra.approxDiff_approxSum_self`,
  `PaperLib.EmergentAlgebra.approxSum_approxDiff_self`,
  `PaperLib.EmergentAlgebra.approxDiff_self_right`, `PaperLib.EmergentAlgebra.approxDiff_self_left`,
  `PaperLib.EmergentAlgebra.approxSum_self_left`,
  `PaperLib.EmergentAlgebra.approxSum_approxSum_assoc`,
  `PaperLib.EmergentAlgebra.dil_approxSum_mul`, `PaperLib.EmergentAlgebra.relDilOps`,
  `PaperLib.EmergentAlgebra.isPreEmergentAlgebra_relDil`,
  `PaperLib.EmergentAlgebra.isLinear_relDil`,
  `PaperLib.EmergentAlgebra.isCoLinear_relDil`, `PaperLib.EmergentAlgebra.isShuffle_relDil`,
  `PaperLib.EmergentAlgebra.curvatureTerm_eq_linDev_relDil`,
  `PaperLib.EmergentAlgebra.relDil_eq_approxSum_of_isCoLinear`,
  `PaperLib.EmergentAlgebra.approxDiff_dil_of_isLinear`,
  `PaperLib.EmergentAlgebra.approxSum_dil_of_isLinear`:
  fundamental algebraic identities and conjugation by relative dilations.
- `PaperLib.EmergentAlgebra.tendstoLocallyUniformly_tendsto_prod_nhds`,
  `PaperLib.EmergentAlgebra.continuous_comp_tendstoLocallyUniformly`,
  `PaperLib.EmergentAlgebra.tendstoLocallyUniformly_comp_tendstoLocallyUniformly`: reusable
  locally-uniform
  limit and composition lemmas.
- `PaperLib.EmergentAlgebra.IsEmergentAlgebra`, `PaperLib.EmergentAlgebra.continuous_invDil`,
  `PaperLib.EmergentAlgebra.limDiff`, `PaperLib.EmergentAlgebra.limSum`,
  `PaperLib.EmergentAlgebra.tendstoLocallyUniformly_approxDiff`,
  `PaperLib.EmergentAlgebra.tendstoLocallyUniformly_approxSum`,
  `PaperLib.EmergentAlgebra.continuous_limDiff`,
  `PaperLib.EmergentAlgebra.continuous_limSum`,
  `PaperLib.EmergentAlgebra.limDiff_eq_of_tendstoLocallyUniformly`,
  `PaperLib.EmergentAlgebra.limSum_eq_of_tendstoLocallyUniformly`,
  `PaperLib.EmergentAlgebra.tendsto_dil_prod_nhds`,
  `PaperLib.EmergentAlgebra.subsingleton_of_tendstoUniformly_dil`:
  emergent algebras, continuous limiting operations, uniqueness, and subsingleton collapse under
  global uniform convergence.
- `PaperLib.EmergentAlgebra.exists_nontrivial_isEmergentAlgebra_real`: nontrivial Hausdorff emergent
  algebra witness on `ℝ` over `PaperLib.EmergentAlgebra.posRealAbs`.
-/

public section

open Filter
open scoped Topology Uniformity

namespace PaperLib.EmergentAlgebra

open scoped IsAbsoluteFilter

/-! ### Dilation Operations and Pre-Emergent Algebras -/

/-- A pair of `Γ`-indexed ternary dilation operations `dil` (`x ∘ₐ y`) and inverse dilation
`invDil` (`x •ₐ y`) on a carrier `X`. -/
class DilationOps (Γ X : Type*) where
  /-- Forward dilation `dil a x y`, written `x ∘ₐ y`. -/
  dil : Γ → X → X → X
  /-- Inverse dilation `invDil a x y`, written `x •ₐ y`. -/
  invDil : Γ → X → X → X

/-- A **pre-emergent algebra** over a commutative scalar group `Γ` is a carrier `X` equipped
with `DilationOps Γ X` satisfying idempotence, left-quasigroup cancellation, and the scalar group
action laws. -/
class IsPreEmergentAlgebra (Γ X : Type*) [CommGroup Γ] [DilationOps Γ X] : Prop where
  /-- Idempotence of dilation: `x ∘ₐ x = x`. -/
  dil_self : ∀ (a : Γ) (x : X), DilationOps.dil a x x = x
  /-- Right cancellation between `dil` and `invDil`: `x ∘ₐ (x •ₐ y) = y`. -/
  dil_invDil : ∀ (a : Γ) (x y : X), DilationOps.dil a x (DilationOps.invDil a x y) = y
  /-- Left cancellation between `invDil` and `dil`: `x •ₐ (x ∘ₐ y) = y`. -/
  invDil_dil : ∀ (a : Γ) (x y : X), DilationOps.invDil a x (DilationOps.dil a x y) = y
  /-- Multiplicative scalar action law: `x ∘ₐ (x ∘_b y) = x ∘_{a * b} y`. -/
  dil_dil : ∀ (a b : Γ) (x y : X),
    DilationOps.dil a x (DilationOps.dil b x y) = DilationOps.dil (a * b) x y
  /-- Identity scalar acts trivially: `x ∘₁ y = y`. -/
  dil_one : ∀ (x y : X), DilationOps.dil (1 : Γ) x y = y
  /-- Scalar inversion matches inverse dilation: `x ∘_{a⁻¹} y = x •ₐ y`. -/
  dil_inv : ∀ (a : Γ) (x y : X), DilationOps.dil a⁻¹ x y = DilationOps.invDil a x y

/-- Construct an `PaperLib.EmergentAlgebra.IsPreEmergentAlgebra` instance from idempotence
(`dil_self`)
and the scalar group action laws (`dil_dil`, `dil_one`, `dil_inv`), automatically deriving the
cancellation identities `dil_invDil` and `invDil_dil`. -/
theorem IsPreEmergentAlgebra.of_act {Γ X : Type*} [CommGroup Γ] [DilationOps Γ X]
    (dil_self : ∀ (a : Γ) (x : X), DilationOps.dil a x x = x)
    (dil_dil : ∀ (a b : Γ) (x y : X),
      DilationOps.dil a x (DilationOps.dil b x y) = DilationOps.dil (a * b) x y)
    (dil_one : ∀ (x y : X), DilationOps.dil (1 : Γ) x y = y)
    (dil_inv : ∀ (a : Γ) (x y : X), DilationOps.dil a⁻¹ x y = DilationOps.invDil a x y) :
    IsPreEmergentAlgebra Γ X where
  dil_self := dil_self
  dil_invDil a x y := by rw [← dil_inv, dil_dil, mul_inv_cancel, dil_one]
  invDil_dil a x y := by rw [← dil_inv, dil_dil, inv_mul_cancel, dil_one]
  dil_dil := dil_dil
  dil_one := dil_one
  dil_inv := dil_inv

section PreEmergentBasic

variable {Γ X : Type*} [CommGroup Γ] [DilationOps Γ X] [IsPreEmergentAlgebra Γ X]

/-- Idempotence of forward dilation: `DilationOps.dil a x x = x`. -/
@[simp]
theorem dil_self (a : Γ) (x : X) : DilationOps.dil a x x = x :=
  IsPreEmergentAlgebra.dil_self a x

/-- Forward dilation cancels inverse dilation on the left. -/
@[simp]
theorem dil_invDil (a : Γ) (x y : X) :
    DilationOps.dil a x (DilationOps.invDil a x y) = y :=
  IsPreEmergentAlgebra.dil_invDil a x y

/-- Inverse dilation cancels forward dilation on the left. -/
@[simp]
theorem invDil_dil (a : Γ) (x y : X) :
    DilationOps.invDil a x (DilationOps.dil a x y) = y :=
  IsPreEmergentAlgebra.invDil_dil a x y

/-- Action composition law for forward dilation. -/
theorem dil_dil (a b : Γ) (x y : X) :
    DilationOps.dil a x (DilationOps.dil b x y) = DilationOps.dil (a * b) x y :=
  IsPreEmergentAlgebra.dil_dil a b x y

/-- Unit scalar acts as the identity in the second argument. -/
@[simp]
theorem dil_one (x y : X) : DilationOps.dil (1 : Γ) x y = y :=
  IsPreEmergentAlgebra.dil_one x y

/-- Forward dilation at `a⁻¹` agrees with inverse dilation at `a`. -/
@[simp]
theorem dil_inv (a : Γ) (x y : X) : DilationOps.dil a⁻¹ x y = DilationOps.invDil a x y :=
  IsPreEmergentAlgebra.dil_inv a x y

/-- Idempotence of inverse dilation: `DilationOps.invDil a x x = x`. -/
@[simp]
theorem invDil_self (a : Γ) (x : X) : DilationOps.invDil a x x = x := by
  rw [← dil_inv, dil_self]

/-- Inverse dilation at `a⁻¹` agrees with forward dilation at `a`. -/
@[simp]
theorem invDil_inv (a : Γ) (x y : X) : DilationOps.invDil a⁻¹ x y = DilationOps.dil a x y := by
  rw [← dil_inv, inv_inv]

/-- Inverse dilation at the identity scalar `1` is the identity in the second argument. -/
@[simp]
theorem invDil_one (x y : X) : DilationOps.invDil (1 : Γ) x y = y := by
  rw [← dil_inv, inv_one, dil_one]

/-- Action composition law for inverse dilation. -/
theorem invDil_invDil (a b : Γ) (x y : X) :
    DilationOps.invDil a x (DilationOps.invDil b x y) = DilationOps.invDil (a * b) x y := by
  rw [← dil_inv, ← dil_inv, dil_dil, ← mul_inv_rev, mul_comm b a, dil_inv]

/-- Composing `dil a` with `invDil b` at the same base point yields `dil (a * b⁻¹)`. -/
theorem dil_invDil_eq (a b : Γ) (x y : X) :
    DilationOps.dil a x (DilationOps.invDil b x y) = DilationOps.dil (a * b⁻¹) x y := by
  rw [← dil_inv, dil_dil]

/-- Composing `invDil a` with `dil b` at the same base point yields `dil (a⁻¹ * b)`. -/
theorem invDil_dil_eq (a b : Γ) (x y : X) :
    DilationOps.invDil a x (DilationOps.dil b x y) = DilationOps.dil (a⁻¹ * b) x y := by
  rw [← dil_inv, dil_dil]

/-- Forward dilation at a fixed scalar `a` and base point `x` is injective. -/
theorem dil_left_injective (a : Γ) (x : X) : Function.Injective (DilationOps.dil a x) := by
  intro y z h
  have h' := congrArg (DilationOps.invDil a x) h
  simpa only [invDil_dil] using h'

/-- Inverse dilation at a fixed scalar `a` and base point `x` is injective. -/
theorem invDil_left_injective (a : Γ) (x : X) : Function.Injective (DilationOps.invDil a x) := by
  intro y z h
  have h' := congrArg (DilationOps.dil a x) h
  simpa only [dil_invDil] using h'

/-- Cancellation equivalence for forward dilation at fixed `(a, x)`. -/
theorem dil_left_eq_iff (a : Γ) (x y z : X) :
    DilationOps.dil a x y = DilationOps.dil a x z ↔ y = z :=
  (dil_left_injective a x).eq_iff

/-- Cancellation equivalence for inverse dilation at fixed `(a, x)`. -/
theorem invDil_left_eq_iff (a : Γ) (x y z : X) :
    DilationOps.invDil a x y = DilationOps.invDil a x z ↔ y = z :=
  (invDil_left_injective a x).eq_iff

/-- Solving `dil a x y = z` in terms of `invDil`. -/
theorem dil_eq_iff_eq_invDil (a : Γ) (x y z : X) :
    DilationOps.dil a x y = z ↔ y = DilationOps.invDil a x z :=
  ⟨fun h ↦ by rw [← h, invDil_dil], fun h ↦ by rw [h, dil_invDil]⟩

/-- Solving `invDil a x y = z` in terms of `dil`. -/
theorem invDil_eq_iff_eq_dil (a : Γ) (x y z : X) :
    DilationOps.invDil a x y = z ↔ y = DilationOps.dil a x z :=
  ⟨fun h ↦ by rw [← h, dil_invDil], fun h ↦ by rw [h, invDil_dil]⟩

/-- Forward dilation at `(a, x)` packaged as a bijection `X ≃ X`, with inverse `invDil a x`. -/
def dilEquiv (a : Γ) (x : X) : X ≃ X where
  toFun := DilationOps.dil a x
  invFun := DilationOps.invDil a x
  left_inv := invDil_dil a x
  right_inv := dil_invDil a x

/-- Evaluation of `PaperLib.EmergentAlgebra.dilEquiv` returns forward dilation. -/
@[simp, grind =]
theorem dilEquiv_apply (a : Γ) (x y : X) : dilEquiv a x y = DilationOps.dil a x y := by
  rfl

/-- Evaluation of the inverse of `PaperLib.EmergentAlgebra.dilEquiv` returns inverse dilation. -/
@[simp, grind =]
theorem dilEquiv_symm_apply (a : Γ) (x y : X) :
    (dilEquiv a x).symm y = DilationOps.invDil a x y := by
  rfl

end PreEmergentBasic

section QuasigroupBridge

/-- The magma operation `x * y = DilationOps.dil a x y` associated with a fixed scalar `a : Γ`. -/
@[expose, instance_reducible]
def mulAt (Γ : Type*) {X : Type*} [DilationOps Γ X] (a : Γ) : Mul X :=
  ⟨DilationOps.dil a⟩

/-- Definitional evaluation of multiplication in `PaperLib.EmergentAlgebra.mulAt`. -/
theorem mulAt_mul (Γ : Type*) {X : Type*} [DilationOps Γ X] (a : Γ) (x y : X) :
    @Mul.mul X (mulAt Γ a) x y = DilationOps.dil a x y := by
  rfl

variable {Γ X : Type*} [CommGroup Γ] [DilationOps Γ X] [IsPreEmergentAlgebra Γ X]

/-- In a pre-emergent algebra, each `DilationOps.dil a` makes `X` a left quasigroup. -/
theorem isLeftQuasigroup_mulAt (a : Γ) : @Quasigroup.IsLeftQuasigroup X (mulAt Γ a) := by
  let _ : Mul X := mulAt Γ a
  intro x b
  refine ⟨DilationOps.invDil a x b, dil_invDil a x b, fun z hz ↦ ?_⟩
  exact (dil_eq_iff_eq_invDil a x z b).mp hz

/-- In a pre-emergent algebra, each `DilationOps.dil a` makes `X` an idempotent magma. -/
theorem isIdempotent_mulAt (a : Γ) : @Quasigroup.IsIdempotent X (mulAt Γ a) := by
  let _ : Mul X := mulAt Γ a
  intro x
  exact dil_self a x

end QuasigroupBridge

/-! ### Derived Operations and Deviation Terms -/

section DerivedOps

variable {Γ X : Type*} [DilationOps Γ X]

/-- Approximate difference `Δˣₐ(y, z) := (x ∘ₐ y) •ₐ (x ∘ₐ z)`. -/
@[expose]
def approxDiff (a : Γ) (x y z : X) : X :=
  DilationOps.invDil a (DilationOps.dil a x y) (DilationOps.dil a x z)

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.approxDiff`. -/
theorem approxDiff_def (a : Γ) (x y z : X) :
    approxDiff a x y z = DilationOps.invDil a (DilationOps.dil a x y) (DilationOps.dil a x z) := by
  rfl

/-- Approximate sum `Σˣₐ(y, z) := x •ₐ ((x ∘ₐ y) ∘ₐ z)`. -/
@[expose]
def approxSum (a : Γ) (x y z : X) : X :=
  DilationOps.invDil a x (DilationOps.dil a (DilationOps.dil a x y) z)

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.approxSum`. -/
theorem approxSum_def (a : Γ) (x y z : X) :
    approxSum a x y z = DilationOps.invDil a x (DilationOps.dil a (DilationOps.dil a x y) z) := by
  rfl

/-- Approximate inverse `invˣₐ(y) := (x ∘ₐ y) •ₐ x`. -/
def approxInv (a : Γ) (x y : X) : X :=
  DilationOps.invDil a (DilationOps.dil a x y) x

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.approxInv`. -/
theorem approxInv_def (a : Γ) (x y : X) :
    approxInv a x y = DilationOps.invDil a (DilationOps.dil a x y) x := by
  rfl

/-- In a pre-emergent algebra, `approxInv a x y = approxDiff a x y x`. -/
theorem approxInv_eq_approxDiff [CommGroup Γ] [IsPreEmergentAlgebra Γ X] (a : Γ) (x y : X) :
    approxInv a x y = approxDiff a x y x := by
  rw [approxInv_def, approxDiff_def, dil_self]

/-- Relative dilation `∘ˣ_{a, c}(y, z) := x •_c ((x ∘_c y) ∘_a (x ∘_c z))`. -/
def relDil (a c : Γ) (x y z : X) : X :=
  DilationOps.invDil c x (DilationOps.dil a (DilationOps.dil c x y) (DilationOps.dil c x z))

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.relDil`. -/
theorem relDil_def (a c : Γ) (x y z : X) :
    relDil a c x y z =
      DilationOps.invDil c x (DilationOps.dil a (DilationOps.dil c x y) (DilationOps.dil c x z)) :=
  by rfl

/-- Linearity deviation `LIN_{a, b}(x, y, z) := y •_b (x •_a ((x ∘_a y) ∘_b (x ∘_a z)))`. -/
def linDev (a b : Γ) (x y z : X) : X :=
  DilationOps.invDil b y
    (DilationOps.invDil a x (DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a x z)))

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.linDev`. -/
theorem linDev_def (a b : Γ) (x y z : X) :
    linDev a b x y z =
      DilationOps.invDil b y
        (DilationOps.invDil a x
          (DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a x z))) := by
  rfl

/-- Co-linearity deviation
`COLIN_{a, b}(x, y, z) := (x ∘_a y) •_b ((x ∘_b z) ∘_a (y ∘_b z))`. -/
def colinDev (a b : Γ) (x y z : X) : X :=
  DilationOps.invDil b (DilationOps.dil a x y)
    (DilationOps.dil a (DilationOps.dil b x z) (DilationOps.dil b y z))

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.colinDev`. -/
theorem colinDev_def (a b : Γ) (x y z : X) :
    colinDev a b x y z =
      DilationOps.invDil b (DilationOps.dil a x y)
        (DilationOps.dil a (DilationOps.dil b x z) (DilationOps.dil b y z)) := by
  rfl

/-- Infinitesimal linearity curvature term obtained by conjugating `linDev b c` at `(x ∘_a u,
x ∘_a v, x ∘_a w)` by `x ∘_a ·`. -/
def curvatureTerm (a b c : Γ) (x u v w : X) : X :=
  DilationOps.invDil a x
    (linDev b c (DilationOps.dil a x u) (DilationOps.dil a x v) (DilationOps.dil a x w))

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.curvatureTerm`. -/
theorem curvatureTerm_def (a b c : Γ) (x u v w : X) :
    curvatureTerm a b c x u v w =
      DilationOps.invDil a x
        (linDev b c (DilationOps.dil a x u) (DilationOps.dil a x v) (DilationOps.dil a x w)) := by
  rfl

end DerivedOps

/-! ### Linearity, Co-Linearity, and Shuffle -/

section Laws

/-- A dilation system satisfies **linearity** (`\mathrm{lin}`) if every `dil a` left-distributes
over every `dil b`: `x ∘_a (y ∘_b z) = (x ∘_a y) ∘_b (x ∘_a z)`. -/
@[expose]
def IsLinear (Γ X : Type*) [DilationOps Γ X] : Prop :=
  ∀ (a b : Γ) (x y z : X),
    DilationOps.dil a x (DilationOps.dil b y z) =
      DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a x z)

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.IsLinear`. -/
theorem isLinear_def (Γ X : Type*) [DilationOps Γ X] :
    IsLinear Γ X =
      (∀ (a b : Γ) (x y z : X),
        DilationOps.dil a x (DilationOps.dil b y z) =
          DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a x z)) := by
  rfl

/-- Equational characterization of `PaperLib.EmergentAlgebra.IsLinear`. -/
@[grind =]
theorem isLinear_iff {Γ X : Type*} [DilationOps Γ X] :
    IsLinear Γ X ↔
      ∀ (a b : Γ) (x y z : X),
        DilationOps.dil a x (DilationOps.dil b y z) =
          DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a x z) :=
  Iff.rfl

/-- A dilation system satisfies **co-linearity** (`\mathrm{colin}`) if every `dil b`
right-distributes over every `dil a`: `(x ∘_a y) ∘_b z = (x ∘_b z) ∘_a (y ∘_b z)`. -/
@[expose]
def IsCoLinear (Γ X : Type*) [DilationOps Γ X] : Prop :=
  ∀ (a b : Γ) (x y z : X),
    DilationOps.dil b (DilationOps.dil a x y) z =
      DilationOps.dil a (DilationOps.dil b x z) (DilationOps.dil b y z)

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.IsCoLinear`. -/
theorem isCoLinear_def (Γ X : Type*) [DilationOps Γ X] :
    IsCoLinear Γ X =
      (∀ (a b : Γ) (x y z : X),
        DilationOps.dil b (DilationOps.dil a x y) z =
          DilationOps.dil a (DilationOps.dil b x z) (DilationOps.dil b y z)) := by
  rfl

/-- Equational characterization of `PaperLib.EmergentAlgebra.IsCoLinear`. -/
@[grind =]
theorem isCoLinear_iff {Γ X : Type*} [DilationOps Γ X] :
    IsCoLinear Γ X ↔
      ∀ (a b : Γ) (x y z : X),
        DilationOps.dil b (DilationOps.dil a x y) z =
          DilationOps.dil a (DilationOps.dil b x z) (DilationOps.dil b y z) :=
  Iff.rfl

/-- A dilation system satisfies **shuffle** (mediality) if
`(x ∘_a y) ∘_b (u ∘_a v) = (x ∘_b u) ∘_a (y ∘_b v)`. -/
@[expose]
def IsShuffle (Γ X : Type*) [DilationOps Γ X] : Prop :=
  ∀ (a b : Γ) (x y u v : X),
    DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a u v) =
      DilationOps.dil a (DilationOps.dil b x u) (DilationOps.dil b y v)

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.IsShuffle`. -/
theorem isShuffle_def (Γ X : Type*) [DilationOps Γ X] :
    IsShuffle Γ X =
      (∀ (a b : Γ) (x y u v : X),
        DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a u v) =
          DilationOps.dil a (DilationOps.dil b x u) (DilationOps.dil b y v)) := by
  rfl

/-- Equational characterization of `PaperLib.EmergentAlgebra.IsShuffle`. -/
@[grind =]
theorem isShuffle_iff {Γ X : Type*} [DilationOps Γ X] :
    IsShuffle Γ X ↔
      ∀ (a b : Γ) (x y u v : X),
        DilationOps.dil b (DilationOps.dil a x y) (DilationOps.dil a u v) =
          DilationOps.dil a (DilationOps.dil b x u) (DilationOps.dil b y v) :=
  Iff.rfl

section LawEquiv

variable {Γ X : Type*} [CommGroup Γ] [DilationOps Γ X] [IsPreEmergentAlgebra Γ X]

/-- In a pre-emergent algebra, `IsLinear Γ X` holds if and only if `linDev a b x y z = z`
everywhere. -/
theorem isLinear_iff_linDev_eq :
    IsLinear Γ X ↔ ∀ (a b : Γ) (x y z : X), linDev a b x y z = z := by
  rw [isLinear_iff]
  refine forall₅_congr fun a b x y z ↦ ?_
  rw [linDev_def, invDil_eq_iff_eq_dil, invDil_eq_iff_eq_dil, eq_comm]

/-- In a pre-emergent algebra, `IsCoLinear Γ X` holds if and only if `colinDev a b x y z = z`
everywhere. -/
theorem isCoLinear_iff_colinDev_eq :
    IsCoLinear Γ X ↔ ∀ (a b : Γ) (x y z : X), colinDev a b x y z = z := by
  rw [isCoLinear_iff]
  refine forall₅_congr fun a b x y z ↦ ?_
  rw [colinDev_def, invDil_eq_iff_eq_dil, eq_comm]

/-- In a pre-emergent algebra, mediality (`IsShuffle`) implies left-distributivity (`IsLinear`). -/
theorem IsShuffle.isLinear (h : IsShuffle Γ X) : IsLinear Γ X := by
  rw [isLinear_iff]
  rw [isShuffle_iff] at h
  intro a b x y z
  have hxy := h b a x x y z
  simpa only [dil_self] using hxy

/-- In a pre-emergent algebra, mediality (`IsShuffle`) implies right-distributivity
(`IsCoLinear`). -/
theorem IsShuffle.isCoLinear (h : IsShuffle Γ X) : IsCoLinear Γ X := by
  rw [isCoLinear_iff]
  rw [isShuffle_iff] at h
  intro a b x y z
  have hzz := h a b x y z z
  simpa only [dil_self] using hzz

end LawEquiv

end Laws

/-! ### Fundamental Algebraic Identities and Relative Dilation Conjugation -/

section RelDilOps

variable {Γ X : Type*} [Inv Γ] [DilationOps Γ X]

/-- Relative dilation operations `relDilOps c e`, obtained by conjugating `DilationOps` by the
bijection `y ↦ e ∘_c y`. Defined explicitly (not as a global `instance`) to avoid overlapping
`DilationOps Γ X` synthesis. -/
@[expose, instance_reducible]
def relDilOps (c : Γ) (e : X) : DilationOps Γ X where
  dil a y z := relDil a c e y z
  invDil a y z := relDil a⁻¹ c e y z

/-- Forward dilation in `PaperLib.EmergentAlgebra.relDilOps c e` evaluates to
`PaperLib.EmergentAlgebra.relDil`. -/
@[simp]
theorem relDilOps_dil (c : Γ) (e : X) (a : Γ) (y z : X) :
    @DilationOps.dil Γ X (relDilOps c e) a y z = relDil a c e y z := by
  rfl

/-- Inverse dilation in `PaperLib.EmergentAlgebra.relDilOps c e` evaluates to `relDil a⁻¹ c e`. -/
@[simp]
theorem relDilOps_invDil (c : Γ) (e : X) (a : Γ) (y z : X) :
    @DilationOps.invDil Γ X (relDilOps c e) a y z = relDil a⁻¹ c e y z := by
  rfl

end RelDilOps

section Identities

variable {Γ X : Type*} [CommGroup Γ] [DilationOps Γ X] [IsPreEmergentAlgebra Γ X]

/-- `approxDiff` cancels `approxSum` in the right slot: `Δˣₐ(y, Σˣₐ(y, z)) = z`. -/
theorem approxDiff_approxSum_self (a : Γ) (x y z : X) :
    approxDiff a x y (approxSum a x y z) = z := by
  simp only [approxDiff_def, approxSum_def, dil_invDil, invDil_dil]

/-- `approxSum` cancels `approxDiff` in the right slot: `Σˣₐ(y, Δˣₐ(y, z)) = z`. -/
theorem approxSum_approxDiff_self (a : Γ) (x y z : X) :
    approxSum a x y (approxDiff a x y z) = z := by
  simp only [approxSum_def, approxDiff_def, dil_invDil, invDil_dil]

/-- Diagonal evaluation of `approxDiff` in its right two arguments: `Δˣₐ(y, y) = x ∘ₐ y`. -/
theorem approxDiff_self_right (a : Γ) (x y : X) :
    approxDiff a x y y = DilationOps.dil a x y := by
  simp only [approxDiff_def, invDil_self]

/-- Left-diagonal evaluation of `approxDiff`: `Δˣₐ(x, y) = y`. -/
theorem approxDiff_self_left (a : Γ) (x y : X) : approxDiff a x x y = y := by
  simp only [approxDiff_def, dil_self, invDil_dil]

/-- Left-diagonal evaluation of `approxSum`: `Σˣₐ(x, z) = z`. -/
theorem approxSum_self_left (a : Γ) (x z : X) : approxSum a x x z = z := by
  simp only [approxSum_def, dil_self, invDil_dil]

/-- Associativity-type identity for `approxSum` with moving base point. -/
theorem approxSum_approxSum_assoc (a : Γ) (x y z w : X) :
    approxSum a x (approxSum a x y z) w =
      approxSum a x y (approxSum a (DilationOps.dil a x y) z w) := by
  simp only [approxSum_def, dil_invDil]

/-- Scaling law for `approxSum` at composite scalar `a * c`. -/
theorem dil_approxSum_mul (a c : Γ) (e u v : X) :
    DilationOps.dil a e (approxSum (a * c) e u v) =
      approxSum c e (DilationOps.dil a e u)
        (DilationOps.dil a (DilationOps.dil (a * c) e u) v) := by
  simp only [approxSum_def, dil_invDil_eq]
  have h1 : a * (a * c)⁻¹ = c⁻¹ := by
    rw [mul_inv_rev, mul_comm c⁻¹ a⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have h2 : DilationOps.dil (a * c) e u = DilationOps.dil c e (DilationOps.dil a e u) := by
    rw [mul_comm a c, ← dil_dil]
  have h3 :
      DilationOps.dil (a * c) (DilationOps.dil (a * c) e u) v =
        DilationOps.dil c (DilationOps.dil (a * c) e u)
          (DilationOps.dil a (DilationOps.dil (a * c) e u) v) := by
    rw [mul_comm a c, ← dil_dil]
  rw [h1, dil_inv, h3, h2]

/-- Conjugating a pre-emergent algebra by `e ∘_c ·` yields a pre-emergent algebra for
`relDilOps c e`. -/
theorem isPreEmergentAlgebra_relDil (c : Γ) (e : X) :
    @IsPreEmergentAlgebra Γ X _ (relDilOps c e) :=
  @IsPreEmergentAlgebra.of_act Γ X _ (relDilOps c e)
    (fun a x ↦ by simp only [relDilOps_dil, relDil_def, dil_self, invDil_dil])
    (fun a b x y ↦ by simp only [relDilOps_dil, relDil_def, dil_invDil, dil_dil])
    (fun x y ↦ by simp only [relDilOps_dil, relDil_def, dil_one, invDil_dil])
    (fun _ _ _ ↦ rfl)

/-- Conjugation by `e ∘_c ·` preserves `IsLinear`. -/
theorem isLinear_relDil (h : IsLinear Γ X) (c : Γ) (e : X) :
    @IsLinear Γ X (relDilOps c e) := by
  intro a b x y z
  simp only [relDilOps_dil, relDil_def, dil_invDil]
  rw [isLinear_iff] at h
  rw [h a b]

/-- Conjugation by `e ∘_c ·` preserves `IsCoLinear`. -/
theorem isCoLinear_relDil (h : IsCoLinear Γ X) (c : Γ) (e : X) :
    @IsCoLinear Γ X (relDilOps c e) := by
  intro a b x y z
  simp only [relDilOps_dil, relDil_def, dil_invDil]
  rw [isCoLinear_iff] at h
  rw [h a b]

/-- Conjugation by `e ∘_c ·` preserves `IsShuffle`. -/
theorem isShuffle_relDil (h : IsShuffle Γ X) (c : Γ) (e : X) :
    @IsShuffle Γ X (relDilOps c e) := by
  intro a b x y u v
  simp only [relDilOps_dil, relDil_def, dil_invDil]
  rw [isShuffle_iff] at h
  rw [h a b]

/-- `curvatureTerm a b c x u v w` equals the linearity deviation `linDev b c u v w` computed
in the conjugated dilation algebra `relDilOps a x`. -/
theorem curvatureTerm_eq_linDev_relDil (a b c : Γ) (x u v w : X) :
    curvatureTerm a b c x u v w = @linDev Γ X (relDilOps a x) b c u v w := by
  simp only [curvatureTerm_def, linDev_def, relDilOps_dil, relDilOps_invDil, relDil_def,
    dil_invDil, dil_inv]

/-- Under co-linearity (`IsCoLinear`), relative dilations express as approximate sums:
`relDil b a e y z = approxSum a e (e ∘_b z) (y ∘_b (e ∘_a z))`. -/
theorem relDil_eq_approxSum_of_isCoLinear (h : IsCoLinear Γ X) (a b : Γ) (e y z : X) :
    relDil b a e y z =
      approxSum a e (DilationOps.dil b e z) (DilationOps.dil b y (DilationOps.dil a e z)) := by
  rw [isCoLinear_iff] at h
  rw [relDil_def, approxSum_def, h a b e y (DilationOps.dil a e z)]
  have hcomm : DilationOps.dil b e (DilationOps.dil a e z) =
      DilationOps.dil a e (DilationOps.dil b e z) := by
    rw [dil_dil, mul_comm b a, ← dil_dil]
  rw [hcomm]

/-- Under linearity (`IsLinear`), `approxDiff a e u` intertwines `DilationOps.dil b`:
`Δ^e_a(u, u ∘_b v) = (e ∘_a u) ∘_b Δ^e_a(u, v)`. -/
theorem approxDiff_dil_of_isLinear (h : IsLinear Γ X) (a b : Γ) (e u v : X) :
    approxDiff a e u (DilationOps.dil b u v) =
      DilationOps.dil b (DilationOps.dil a e u) (approxDiff a e u v) := by
  rw [isLinear_iff] at h
  rw [approxDiff_def, approxDiff_def, h a b e u v, invDil_dil_eq, dil_invDil_eq,
    mul_comm a⁻¹ b]

/-- Under linearity (`IsLinear`), `approxSum a e u (e ∘_a v) = u ∘_a v`. -/
theorem approxSum_dil_of_isLinear (h : IsLinear Γ X) (a : Γ) (e u v : X) :
    approxSum a e u (DilationOps.dil a e v) = DilationOps.dil a u v := by
  rw [isLinear_iff] at h
  rw [approxSum_def, ← h a a e u v, invDil_dil]

end Identities

/-! ### Locally Uniform Convergence and Composition Helpers -/

section LocallyUniform

/-- If `F` converges locally uniformly to `f` along `p` and `f` is continuous at `x`, then
`(i, y) ↦ F i y` converges to `f x` along `p ×ˢ 𝓝 x`. -/
theorem tendstoLocallyUniformly_tendsto_prod_nhds
    {ι α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι}
    (hF : TendstoLocallyUniformly F f p) {x : α} (hf : ContinuousAt f x) :
    Filter.Tendsto (fun q : ι × α ↦ F q.1 q.2) (p ×ˢ 𝓝 x) (𝓝 (f x)) := by
  rw [Uniform.tendsto_nhds_right]
  intro u hu
  obtain ⟨v, hv, hvv⟩ := comp_mem_uniformity_sets hu
  have hsnd : Filter.Tendsto (Prod.snd : ι × α → α) (p ×ˢ 𝓝 x) (𝓝 x) := Filter.tendsto_snd
  have h1 : ∀ᶠ q : ι × α in p ×ˢ 𝓝 x, (f x, f q.2) ∈ v :=
    hsnd.eventually (Uniform.tendsto_nhds_right.mp hf.tendsto hv)
  have h2 : ∀ᶠ q : ι × α in p ×ˢ 𝓝 x, (f q.2, F q.1 q.2) ∈ v :=
    (tendstoLocallyUniformly_iff_forall_tendsto.mp hF x) hv
  exact (h1.and h2).mono fun _ hq ↦ hvv (SetRel.prodMk_mem_comp hq.1 hq.2)

/-- Moving composition of locally uniformly convergent families with continuous limits: if
`Fᵢ → f` locally uniformly with `f` continuous, and `Gᵢ → g` locally uniformly with `g`
continuous, then `x ↦ Fᵢ (Gᵢ x)` converges locally uniformly to `x ↦ f (g x)`. -/
theorem tendstoLocallyUniformly_comp_tendstoLocallyUniformly
    {ι α β γ : Type*} [TopologicalSpace α] [UniformSpace β] [UniformSpace γ]
    {F : ι → β → γ} {f : β → γ} {G : ι → α → β} {g : α → β} {p : Filter ι}
    (hF : TendstoLocallyUniformly F f p) (hf : Continuous f)
    (hG : TendstoLocallyUniformly G g p) (hg : Continuous g) :
    TendstoLocallyUniformly (fun i x ↦ F i (G i x)) (fun x ↦ f (g x)) p := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x u hu
  obtain ⟨v, hv, hvv⟩ := comp_mem_uniformity_sets hu
  obtain ⟨w, hw, hwsymm, hww⟩ := comp_symm_of_uniformity hv
  have hsnd : Filter.Tendsto (Prod.snd : ι × α → α) (p ×ˢ 𝓝 x) (𝓝 x) := Filter.tendsto_snd
  have hG_tendsto : Filter.Tendsto (fun q : ι × α ↦ G q.1 q.2) (p ×ˢ 𝓝 x) (𝓝 (g x)) :=
    tendstoLocallyUniformly_tendsto_prod_nhds hG hg.continuousAt
  have hf_cont : Filter.Tendsto f (𝓝 (g x)) (𝓝 (f (g x))) := hf.continuousAt.tendsto
  have h1a : ∀ᶠ q : ι × α in p ×ˢ 𝓝 x, (f (g x), f (g q.2)) ∈ w :=
    hsnd.eventually (Uniform.tendsto_nhds_right.mp (hf_cont.comp hg.continuousAt.tendsto) hw)
  have h1b : ∀ᶠ q : ι × α in p ×ˢ 𝓝 x, (f (g x), f (G q.1 q.2)) ∈ w :=
    hG_tendsto.eventually (Uniform.tendsto_nhds_right.mp hf_cont hw)
  have h2 : ∀ᶠ q : ι × α in p ×ˢ 𝓝 x, (f (G q.1 q.2), F q.1 (G q.1 q.2)) ∈ v := by
    have hpair :
        Filter.Tendsto (fun q : ι × α ↦ (q.1, G q.1 q.2)) (p ×ˢ 𝓝 x) (p ×ˢ 𝓝 (g x)) :=
      Filter.tendsto_fst.prodMk hG_tendsto
    exact hpair.eventually ((tendstoLocallyUniformly_iff_forall_tendsto.mp hF (g x)) hv)
  rw [Filter.mem_map]
  change ∀ᶠ q : ι × α in p ×ˢ 𝓝 x, (f (g q.2), F q.1 (G q.1 q.2)) ∈ u
  filter_upwards [h1a, h1b, h2] with q hq1a hq1b hq2
  exact hvv (SetRel.prodMk_mem_comp (hww (SetRel.prodMk_mem_comp (hwsymm hq1a) hq1b)) hq2)

/-- Post-composition of a locally uniformly convergent family `Fᵢ → f` (with `f` continuous)
by a continuous map `g` converges locally uniformly to `x ↦ g (f x)`. -/
theorem continuous_comp_tendstoLocallyUniformly
    {ι α β γ : Type*} [TopologicalSpace α] [UniformSpace β] [UniformSpace γ]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {g : β → γ}
    (hg : Continuous g) (hF : TendstoLocallyUniformly F f p) (hf : Continuous f) :
    TendstoLocallyUniformly (fun i x ↦ g (F i x)) (fun x ↦ g (f x)) p := by
  have htu : TendstoUniformly (fun (_ : ι) ↦ g) g p :=
    fun _ hu ↦ Filter.Eventually.of_forall fun _ _ ↦ refl_mem_uniformity hu
  exact tendstoLocallyUniformly_comp_tendstoLocallyUniformly htu.tendstoLocallyUniformly hg hF hf

end LocallyUniform

/-! ### Emergent Algebras and Limiting Operations -/

/-- An **emergent algebra** over a commutative scalar group `Γ` with filter `abs : Filter Γ`
on a uniform space `X` is a pre-emergent algebra whose dilations are jointly continuous in
`(x, y)`, converge locally uniformly to `Prod.fst` along `abs`, and whose `approxDiff` and
`approxSum` admit locally uniform limits along `abs`. -/
class IsEmergentAlgebra (Γ : Type*) [CommGroup Γ] (abs : Filter Γ)
    (X : Type*) [UniformSpace X] [DilationOps Γ X] : Prop extends IsPreEmergentAlgebra Γ X where
  /-- Joint continuity of `(x, y) ↦ x ∘ₐ y` for each scalar `a : Γ`. -/
  continuous_dil : ∀ a : Γ, Continuous (fun p : X × X ↦ DilationOps.dil a p.1 p.2)
  /-- Locally uniform convergence `(x, y) ↦ x ∘ₐ y → x` as `a → abs`. -/
  tendstoLocallyUniformly_dil :
    TendstoLocallyUniformly (fun a (p : X × X) ↦ DilationOps.dil a p.1 p.2) Prod.fst abs
  /-- Existence of a locally uniform limit for `approxDiff` as `a → abs`. -/
  exists_tendstoLocallyUniformly_approxDiff :
    ∃ Δ : X × X × X → X,
      TendstoLocallyUniformly (fun a (p : X × X × X) ↦ approxDiff a p.1 p.2.1 p.2.2) Δ abs
  /-- Existence of a locally uniform limit for `approxSum` as `a → abs`. -/
  exists_tendstoLocallyUniformly_approxSum :
    ∃ S : X × X × X → X,
      TendstoLocallyUniformly (fun a (p : X × X × X) ↦ approxSum a p.1 p.2.1 p.2.2) S abs

section EmergentAPI

/-- Joint continuity of `(x, y) ↦ x •ₐ y` for each scalar `a : Γ` in an emergent algebra. -/
theorem continuous_invDil {Γ : Type*} [CommGroup Γ] (abs : Filter Γ)
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X] (a : Γ) :
    Continuous (fun p : X × X ↦ DilationOps.invDil a p.1 p.2) := by
  have h : (fun p : X × X ↦ DilationOps.invDil a p.1 p.2) =
      fun p : X × X ↦ DilationOps.dil a⁻¹ p.1 p.2 := by
    funext p
    exact (dil_inv a p.1 p.2).symm
  rw [h]
  exact IsEmergentAlgebra.continuous_dil (abs := abs) a⁻¹

/-- The limiting difference operation `Δˣ(y, z) = lim_{a → abs} Δˣₐ(y, z)` of an emergent
algebra. -/
noncomputable def limDiff {Γ : Type*} [CommGroup Γ] (abs : Filter Γ)
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (x y z : X) : X :=
  (IsEmergentAlgebra.exists_tendstoLocallyUniformly_approxDiff
    (Γ := Γ) (abs := abs) (X := X)).choose (x, y, z)

/-- The limiting sum operation `Σˣ(y, z) = lim_{a → abs} Σˣₐ(y, z)` of an emergent algebra. -/
noncomputable def limSum {Γ : Type*} [CommGroup Γ] (abs : Filter Γ)
    {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (x y z : X) : X :=
  (IsEmergentAlgebra.exists_tendstoLocallyUniformly_approxSum
    (Γ := Γ) (abs := abs) (X := X)).choose (x, y, z)

section LimitTheorems

variable {Γ : Type*} [CommGroup Γ] {abs : Filter Γ}
variable {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]

/-- `approxDiff` converges locally uniformly along `abs` to `PaperLib.EmergentAlgebra.limDiff
abs`. -/
theorem tendstoLocallyUniformly_approxDiff :
    TendstoLocallyUniformly (fun a (p : X × X × X) ↦ approxDiff a p.1 p.2.1 p.2.2)
      (fun p : X × X × X ↦ limDiff abs p.1 p.2.1 p.2.2) abs := by
  simpa [limDiff] using
    (IsEmergentAlgebra.exists_tendstoLocallyUniformly_approxDiff
      (Γ := Γ) (abs := abs) (X := X)).choose_spec

/-- `approxSum` converges locally uniformly along `abs` to `PaperLib.EmergentAlgebra.limSum abs`. -/
theorem tendstoLocallyUniformly_approxSum :
    TendstoLocallyUniformly (fun a (p : X × X × X) ↦ approxSum a p.1 p.2.1 p.2.2)
      (fun p : X × X × X ↦ limSum abs p.1 p.2.1 p.2.2) abs := by
  simpa [limSum] using
    (IsEmergentAlgebra.exists_tendstoLocallyUniformly_approxSum
      (Γ := Γ) (abs := abs) (X := X)).choose_spec

/-- Joint continuity of `PaperLib.EmergentAlgebra.limDiff abs` on `X × X × X`. -/
theorem continuous_limDiff [abs.NeBot] :
    Continuous (fun p : X × X × X ↦ limDiff abs p.1 p.2.1 p.2.2) := by
  refine tendstoLocallyUniformly_approxDiff.continuous
    (Filter.Eventually.of_forall fun a ↦ ?_).frequently
  have hdil : Continuous (fun p : X × X ↦ DilationOps.dil a p.1 p.2) :=
    IsEmergentAlgebra.continuous_dil (abs := abs) a
  have hinv : Continuous (fun p : X × X ↦ DilationOps.invDil a p.1 p.2) :=
    continuous_invDil abs a
  have h1 : Continuous (fun p : X × X × X ↦ DilationOps.dil a p.1 p.2.1) :=
    hdil.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun p : X × X × X ↦ DilationOps.dil a p.1 p.2.2) :=
    hdil.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact hinv.comp (h1.prodMk h2)

/-- Joint continuity of `PaperLib.EmergentAlgebra.limSum abs` on `X × X × X`. -/
theorem continuous_limSum [abs.NeBot] :
    Continuous (fun p : X × X × X ↦ limSum abs p.1 p.2.1 p.2.2) := by
  refine tendstoLocallyUniformly_approxSum.continuous
    (Filter.Eventually.of_forall fun a ↦ ?_).frequently
  have hdil : Continuous (fun p : X × X ↦ DilationOps.dil a p.1 p.2) :=
    IsEmergentAlgebra.continuous_dil (abs := abs) a
  have hinv : Continuous (fun p : X × X ↦ DilationOps.invDil a p.1 p.2) :=
    continuous_invDil abs a
  have h1 : Continuous (fun p : X × X × X ↦ DilationOps.dil a p.1 p.2.1) :=
    hdil.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 :
      Continuous (fun p : X × X × X ↦ DilationOps.dil a (DilationOps.dil a p.1 p.2.1) p.2.2) :=
    hdil.comp (h1.prodMk (continuous_snd.comp continuous_snd))
  exact hinv.comp (continuous_fst.prodMk h2)

/-- Uniqueness of `PaperLib.EmergentAlgebra.limDiff abs` in a Hausdorff emergent algebra. -/
theorem limDiff_eq_of_tendstoLocallyUniformly [abs.NeBot] [T2Space X]
    {Δ : X × X × X → X}
    (hΔ : TendstoLocallyUniformly
      (fun a (p : X × X × X) ↦ approxDiff a p.1 p.2.1 p.2.2) Δ abs)
    (x y z : X) : limDiff abs x y z = Δ (x, y, z) :=
  (tendstoLocallyUniformly_approxDiff.tendstoLocallyUniformlyOn.unique
    hΔ.tendstoLocallyUniformlyOn) (Set.mem_univ (x, y, z))

/-- Uniqueness of `PaperLib.EmergentAlgebra.limSum abs` in a Hausdorff emergent algebra. -/
theorem limSum_eq_of_tendstoLocallyUniformly [abs.NeBot] [T2Space X]
    {S : X × X × X → X}
    (hS : TendstoLocallyUniformly
      (fun a (p : X × X × X) ↦ approxSum a p.1 p.2.1 p.2.2) S abs)
    (x y z : X) : limSum abs x y z = S (x, y, z) :=
  (tendstoLocallyUniformly_approxSum.tendstoLocallyUniformlyOn.unique
    hS.tendstoLocallyUniformlyOn) (Set.mem_univ (x, y, z))

/-- Moving-point convergence of forward dilation: `(a, (u, v)) ↦ u ∘ₐ v` converges to `x`
along `abs ×ˢ 𝓝 (x, y)`. -/
theorem tendsto_dil_prod_nhds (x y : X) :
    Filter.Tendsto (fun q : Γ × (X × X) ↦ DilationOps.dil q.1 q.2.1 q.2.2)
      (abs ×ˢ 𝓝 (x, y)) (𝓝 x) :=
  tendstoLocallyUniformly_tendsto_prod_nhds
    (IsEmergentAlgebra.tendstoLocallyUniformly_dil (abs := abs))
    continuous_fst.continuousAt

end LimitTheorems

/-- Necessity of local uniform convergence: if `(x, y) ↦ x ∘ₐ y` converges globally uniformly
to `Prod.fst` along a nontrivial filter `abs` on a `T0Space` uniform space `X` satisfying
`IsPreEmergentAlgebra Γ X`, then `X` is a subsingleton (because `y ↦ x ∘ₐ y` is surjective). -/
theorem subsingleton_of_tendstoUniformly_dil
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [UniformSpace X] [T0Space X] [DilationOps Γ X] [IsPreEmergentAlgebra Γ X]
    (h : TendstoUniformly (fun a (p : X × X) ↦ DilationOps.dil a p.1 p.2) Prod.fst abs) :
    Subsingleton X := by
  refine ⟨fun x y ↦ eq_of_uniformity fun {u} hu ↦ ?_⟩
  obtain ⟨a, ha⟩ := (h u hu).exists
  simpa only [dil_invDil] using ha (x, DilationOps.invDil a x y)

end EmergentAPI

/-! ### Benchmark Nontrivial Emergent Algebra Witness -/

section RealWitness

@[instance_reducible]
private noncomputable def realPosDilationOps : DilationOps {a : ℝ // 0 < a} ℝ where
  dil a x y := x + (a : ℝ) * (y - x)
  invDil a x y := x + (a : ℝ)⁻¹ * (y - x)

private theorem isPreEmergentAlgebra_realPos :
    @IsPreEmergentAlgebra {a : ℝ // 0 < a} ℝ _ realPosDilationOps :=
  @IsPreEmergentAlgebra.of_act {a : ℝ // 0 < a} ℝ _ realPosDilationOps
    (fun a x ↦ by
      change x + (a : ℝ) * (x - x) = x
      ring)
    (fun a b x y ↦ by
      change x + (a : ℝ) * ((x + (b : ℝ) * (y - x)) - x) =
        x + ((a * b : {r : ℝ // 0 < r}) : ℝ) * (y - x)
      have hmul : ((a * b : {r : ℝ // 0 < r}) : ℝ) = (a : ℝ) * (b : ℝ) := rfl
      rw [hmul]
      ring)
    (fun x y ↦ by
      change x + ((1 : {r : ℝ // 0 < r}) : ℝ) * (y - x) = y
      have hone : ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 := rfl
      rw [hone]
      ring)
    (fun a x y ↦ rfl)

private theorem isShuffle_realPos : @IsShuffle {a : ℝ // 0 < a} ℝ realPosDilationOps := by
  intro a b x y u v
  change (x + (a : ℝ) * (y - x)) +
      (b : ℝ) * ((u + (a : ℝ) * (v - u)) - (x + (a : ℝ) * (y - x))) =
    (x + (b : ℝ) * (u - x)) +
      (a : ℝ) * ((y + (b : ℝ) * (v - y)) - (x + (b : ℝ) * (u - x)))
  ring

private theorem tendstoLocallyUniformly_realPos_mul_err {α : Type*} [TopologicalSpace α]
    (h : α → ℝ) (hh : Continuous h) :
    TendstoLocallyUniformly (fun (a : {r : ℝ // 0 < r}) (x : α) ↦ (a : ℝ) * h x)
      (fun _ ↦ (0 : ℝ)) posRealAbs := by
  intro u hu x₀
  obtain ⟨ε, hε, hball⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  have ht : {x : α | |h x| < |h x₀| + 1} ∈ 𝓝 x₀ :=
    hh.abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one |h x₀|))
  refine ⟨{x : α | |h x| < |h x₀| + 1}, ht, ?_⟩
  let M : ℝ := |h x₀| + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  refine (eventually_lt_posRealAbs (div_pos hε hM)).mono fun a ha y hy ↦ hball ?_
  change dist (0 : ℝ) ((a : ℝ) * h y) < ε
  rw [Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_of_pos a.2]
  calc
    (a : ℝ) * |h y| < (ε / M) * M :=
      mul_lt_mul' ha.le hy (abs_nonneg (h y)) (div_pos hε hM)
    _ = ε := div_mul_cancel₀ ε hM.ne'

private theorem isEmergentAlgebra_realPos :
    @IsEmergentAlgebra {a : ℝ // 0 < a} _ posRealAbs ℝ _ realPosDilationOps := by
  let _ : DilationOps {a : ℝ // 0 < a} ℝ := realPosDilationOps
  refine
    { toIsPreEmergentAlgebra := isPreEmergentAlgebra_realPos
      continuous_dil := fun a ↦ by
        change Continuous (fun p : ℝ × ℝ ↦ p.1 + (a : ℝ) * (p.2 - p.1))
        fun_prop
      tendstoLocallyUniformly_dil := by
        have h := tendstoLocallyUniformly_realPos_mul_err
          (fun p : ℝ × ℝ ↦ p.2 - p.1) (by fun_prop)
        rw [tendstoLocallyUniformly_iff_forall_tendsto] at h ⊢
        intro p u hu
        obtain ⟨v, hv, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
        have hev : ∀ᶠ q : {r : ℝ // 0 < r} × (ℝ × ℝ) in posRealAbs ×ˢ 𝓝 p,
            dist (0 : ℝ) ((q.1 : ℝ) * (q.2.2 - q.2.1)) < v :=
          (h p).eventually (Metric.uniformity_basis_dist.mem_of_mem hv)
        rw [Filter.mem_map]
        refine hev.mono fun q hq ↦ hsub ?_
        change dist q.2.1 (q.2.1 + (q.1 : ℝ) * (q.2.2 - q.2.1)) < v
        simpa [Real.dist_eq] using hq
      exists_tendstoLocallyUniformly_approxDiff := by
        refine ⟨fun p : ℝ × ℝ × ℝ ↦ p.1 + p.2.2 - p.2.1, ?_⟩
        have h := tendstoLocallyUniformly_realPos_mul_err
          (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.1) (by fun_prop)
        rw [tendstoLocallyUniformly_iff_forall_tendsto] at h ⊢
        intro p u hu
        obtain ⟨v, hv, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
        have hev : ∀ᶠ q : {r : ℝ // 0 < r} × (ℝ × ℝ × ℝ) in posRealAbs ×ˢ 𝓝 p,
            dist (0 : ℝ) ((q.1 : ℝ) * (q.2.2.1 - q.2.1)) < v :=
          (h p).eventually (Metric.uniformity_basis_dist.mem_of_mem hv)
        rw [Filter.mem_map]
        refine hev.mono fun q hq ↦ hsub ?_
        have ha : (q.1 : ℝ) ≠ 0 := q.1.2.ne'
        have heq :
            approxDiff q.1 q.2.1 q.2.2.1 q.2.2.2 =
              (q.2.1 + q.2.2.2 - q.2.2.1) + (q.1 : ℝ) * (q.2.2.1 - q.2.1) := by
          change (q.2.1 + (q.1 : ℝ) * (q.2.2.1 - q.2.1)) +
              (q.1 : ℝ)⁻¹ * ((q.2.1 + (q.1 : ℝ) * (q.2.2.2 - q.2.1)) -
                (q.2.1 + (q.1 : ℝ) * (q.2.2.1 - q.2.1))) =
            (q.2.1 + q.2.2.2 - q.2.2.1) + (q.1 : ℝ) * (q.2.2.1 - q.2.1)
          field_simp [ha]
          ring
        change dist (q.2.1 + q.2.2.2 - q.2.2.1) (approxDiff q.1 q.2.1 q.2.2.1 q.2.2.2) < v
        rw [heq]
        simpa [Real.dist_eq] using hq
      exists_tendstoLocallyUniformly_approxSum := by
        refine ⟨fun p : ℝ × ℝ × ℝ ↦ p.2.1 + p.2.2 - p.1, ?_⟩
        have h := tendstoLocallyUniformly_realPos_mul_err
          (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.1) (by fun_prop)
        rw [tendstoLocallyUniformly_iff_forall_tendsto] at h ⊢
        intro p u hu
        obtain ⟨v, hv, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
        have hev : ∀ᶠ q : {r : ℝ // 0 < r} × (ℝ × ℝ × ℝ) in posRealAbs ×ˢ 𝓝 p,
            dist (0 : ℝ) ((q.1 : ℝ) * (q.2.2.1 - q.2.1)) < v :=
          (h p).eventually (Metric.uniformity_basis_dist.mem_of_mem hv)
        rw [Filter.mem_map]
        refine hev.mono fun q hq ↦ hsub ?_
        have ha : (q.1 : ℝ) ≠ 0 := q.1.2.ne'
        have heq :
            approxSum q.1 q.2.1 q.2.2.1 q.2.2.2 =
              (q.2.2.1 + q.2.2.2 - q.2.1) - (q.1 : ℝ) * (q.2.2.1 - q.2.1) := by
          change q.2.1 + (q.1 : ℝ)⁻¹ *
              (((q.2.1 + (q.1 : ℝ) * (q.2.2.1 - q.2.1)) +
                (q.1 : ℝ) * (q.2.2.2 - (q.2.1 + (q.1 : ℝ) * (q.2.2.1 - q.2.1)))) - q.2.1) =
            (q.2.2.1 + q.2.2.2 - q.2.1) - (q.1 : ℝ) * (q.2.2.1 - q.2.1)
          field_simp [ha]
          ring
        change dist (q.2.2.1 + q.2.2.2 - q.2.1) (approxSum q.1 q.2.1 q.2.2.1 q.2.2.2) < v
        rw [heq]
        simpa [Real.dist_eq, abs_neg] using hq }

/-- Nontrivial Hausdorff emergent algebra witness on `ℝ` over `({a : ℝ // 0 < a}, posRealAbs)`
with affine dilations `x + a * (y - x)`, satisfying `IsShuffle`, `IsLinear`, and `IsCoLinear`,
and illustrating that global uniform convergence fails. -/
theorem exists_nontrivial_isEmergentAlgebra_real :
    ∃ (Γ : Type) (_ : CommGroup Γ) (abs : Filter Γ) (_ : IsAbsoluteFilter abs)
      (X : Type) (_ : UniformSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (ops : DilationOps Γ X),
      @IsEmergentAlgebra Γ _ abs X _ ops ∧ @IsShuffle Γ X ops ∧
        @IsLinear Γ X ops ∧ @IsCoLinear Γ X ops ∧
        ¬ @TendstoUniformly (X × X) X Γ _
          (fun a p ↦ @DilationOps.dil Γ X ops a p.1 p.2) Prod.fst abs := by
  let _ : DilationOps {a : ℝ // 0 < a} ℝ := realPosDilationOps
  let _ : IsPreEmergentAlgebra {a : ℝ // 0 < a} ℝ := isPreEmergentAlgebra_realPos
  refine ⟨{a : ℝ // 0 < a}, inferInstance, posRealAbs, isAbsoluteFilter_posRealAbs,
    ℝ, inferInstance, inferInstance, inferInstance, realPosDilationOps,
    isEmergentAlgebra_realPos, isShuffle_realPos, isShuffle_realPos.isLinear,
    isShuffle_realPos.isCoLinear, ?_⟩
  intro hunif
  have hsub : Subsingleton ℝ :=
    subsingleton_of_tendstoUniformly_dil (Γ := {a : ℝ // 0 < a}) (abs := posRealAbs) hunif
  exact false_of_nontrivial_of_subsingleton ℝ

end RealWitness

end PaperLib.EmergentAlgebra
