module

public import PaperLib.Algebra.Quandle.Biquandle.Basic
public import PaperLib.Algebra.Quandle.YangBaxter

import Mathlib.Tactic.Abel

/-!
# Biquandle $2$-Cocycles, $1$-Coboundaries, and Quandle Cohomology Bridge

This module develops biquandle $2$-cocycles with coefficients in an additive commutative monoid,
$1$-coboundaries and the additive subgroups $B^2_{\mathrm{BQ}}(X, A) \le Z^2_{\mathrm{BQ}}(X, A)$
with coefficients in an additive abelian group, the exact equivalence with quandle $2$-cocycles
(`Shelf.IsQuandleTwoCocycle`) for `PaperLib.Biquandle.OfQuandle Q`, and nontrivial positive and
negative witnesses.

## Main declarations

- `PaperLib.Biquandle.IsTwoCocycleOn`, `PaperLib.Biquandle.isTwoCocycleOn_iff`,
  `PaperLib.Biquandle.IsTwoCocycle`, `PaperLib.Biquandle.isTwoCocycle_iff`,
  `PaperLib.Biquandle.isTwoCocycle_zero`, `PaperLib.Biquandle.IsTwoCocycle.add`,
  `PaperLib.Biquandle.IsTwoCocycle.comp_hom`, `PaperLib.Biquandle.IsTwoCocycle.neg`,
  `PaperLib.Biquandle.IsTwoCocycle.sub`: biquandle $2$-cocycles on raw operations and on a
  `[PaperLib.Biquandle X]` carrier.
- `PaperLib.Biquandle.coboundary₁`, `PaperLib.Biquandle.coboundary₁_def`,
  `PaperLib.Biquandle.coboundary₁_apply`, `PaperLib.Biquandle.coboundary₁AddHom`,
  `PaperLib.Biquandle.IsTwoCoboundary`, `PaperLib.Biquandle.isTwoCocycle_coboundary₁`,
  `PaperLib.Biquandle.twoCocycleSubgroup`, `PaperLib.Biquandle.twoCoboundarySubgroup`,
  `PaperLib.Biquandle.twoCoboundarySubgroup_le_twoCocycleSubgroup`: $1$-coboundaries and additive
  subgroups of $2$-cocycles and $2$-coboundaries.
- `PaperLib.Biquandle.isTwoCocycle_ofQuandle_iff`: equivalence between biquandle $2$-cocycles on
  `PaperLib.Biquandle.OfQuandle Q` and left-action quandle $2$-cocycles `Shelf.IsQuandleTwoCocycle`.
- `PaperLib.Biquandle.exists_nontrivial_isTwoCocycle`,
  `PaperLib.Biquandle.exists_nontrivial_not_isTwoCocycle`: positive and negative witnesses on
  `[Nontrivial]` carriers.
-/

public section

open scoped Quandles

namespace PaperLib.Biquandle

/-! ### Biquandle $2$-Cocycles on Raw Operations and Bundled Biquandles -/

section AddCommMonoid

variable {X A : Type*} [AddCommMonoid A]

/-- A function $\phi : X \to X \to A$ is a **biquandle $2$-cocycle** with respect to raw binary
operations `(overAct, underAct)` if $\phi(x, x) = 0$ and
$\phi(x, y) + \phi(y, z) + \phi(x^y, z_y) = \phi(x, z) + \phi(y_x, z_x) + \phi(x^z, y^z)$
for all $x, y, z \in X$. -/
@[expose]
def IsTwoCocycleOn (overAct underAct : X → X → X) (φ : X → X → A) : Prop :=
  (∀ x : X, φ x x = 0) ∧
    ∀ x y z : X,
      φ x y + φ y z + φ (overAct x y) (underAct z y) =
        φ x z + φ (underAct y x) (underAct z x) + φ (overAct x z) (overAct y z)

/-- Definitional unfolding of `PaperLib.Biquandle.IsTwoCocycleOn`. -/
theorem isTwoCocycleOn_def (overAct underAct : X → X → X) (φ : X → X → A) :
    IsTwoCocycleOn overAct underAct φ =
      ((∀ x : X, φ x x = 0) ∧
        ∀ x y z : X,
          φ x y + φ y z + φ (overAct x y) (underAct z y) =
            φ x z + φ (underAct y x) (underAct z x) + φ (overAct x z) (overAct y z)) := rfl

/-- Characterization of `PaperLib.Biquandle.IsTwoCocycleOn`. -/
theorem isTwoCocycleOn_iff (overAct underAct : X → X → X) (φ : X → X → A) :
    IsTwoCocycleOn overAct underAct φ ↔
      (∀ x : X, φ x x = 0) ∧
        ∀ x y z : X,
          φ x y + φ y z + φ (overAct x y) (underAct z y) =
            φ x z + φ (underAct y x) (underAct z x) + φ (overAct x z) (overAct y z) := Iff.rfl

variable [Biquandle X]

/-- A function $\phi : X \to X \to A$ on a biquandle `X` with coefficients in an additive
commutative monoid `A` is a **biquandle $2$-cocycle** if $\phi(x, x) = 0$ and
$\phi(x, y) + \phi(y, z) + \phi(x^y, z_y) = \phi(x, z) + \phi(y_x, z_x) + \phi(x^z, y^z)$
for all $x, y, z \in X$. -/
@[expose] def IsTwoCocycle (φ : X → X → A) : Prop :=
  IsTwoCocycleOn (overAct (X := X)) underAct φ

/-- Definitional unfolding of `PaperLib.Biquandle.IsTwoCocycle`. -/
theorem isTwoCocycle_def (φ : X → X → A) :
    IsTwoCocycle φ =
      ((∀ x : X, φ x x = 0) ∧
        ∀ x y z : X,
          φ x y + φ y z + φ (overAct x y) (underAct z y) =
            φ x z + φ (underAct y x) (underAct z x) + φ (overAct x z) (overAct y z)) := rfl

/-- Characterization of `PaperLib.Biquandle.IsTwoCocycle`. -/
theorem isTwoCocycle_iff (φ : X → X → A) :
    IsTwoCocycle φ ↔
      (∀ x : X, φ x x = 0) ∧
        ∀ x y z : X,
          φ x y + φ y z + φ (overAct x y) (underAct z y) =
            φ x z + φ (underAct y x) (underAct z x) + φ (overAct x z) (overAct y z) := Iff.rfl

/-- Diagonal vanishing $\phi(x, x) = 0$ of a biquandle $2$-cocycle. -/
theorem IsTwoCocycle.diag_zero {φ : X → X → A} (h : IsTwoCocycle φ) (x : X) : φ x x = 0 := h.1 x

/-- Six-term cocycle equation of a biquandle $2$-cocycle. -/
theorem IsTwoCocycle.cocycle_eq {φ : X → X → A} (h : IsTwoCocycle φ) (x y z : X) :
    φ x y + φ y z + φ (overAct x y) (underAct z y) =
      φ x z + φ (underAct y x) (underAct z x) + φ (overAct x z) (overAct y z) := h.2 x y z

/-- The zero $2$-cochain is a biquandle $2$-cocycle. -/
theorem isTwoCocycle_zero : IsTwoCocycle (0 : X → X → A) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- The pointwise sum of two biquandle $2$-cocycles is a biquandle $2$-cocycle. -/
theorem IsTwoCocycle.add {φ₁ φ₂ : X → X → A} (h₁ : IsTwoCocycle φ₁) (h₂ : IsTwoCocycle φ₂) :
    IsTwoCocycle (φ₁ + φ₂) := by
  refine ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x], fun x y z ↦ ?_⟩
  simp only [Pi.add_apply]
  have e₁ := h₁.2 x y z
  have e₂ := h₂.2 x y z
  calc
    (φ₁ x y + φ₂ x y) + (φ₁ y z + φ₂ y z) + (φ₁ (overAct x y) (underAct z y) +
        φ₂ (overAct x y) (underAct z y))
      = (φ₁ x y + φ₁ y z + φ₁ (overAct x y) (underAct z y)) +
        (φ₂ x y + φ₂ y z + φ₂ (overAct x y) (underAct z y)) := by ac_rfl
    _ = (φ₁ x z + φ₁ (underAct y x) (underAct z x) + φ₁ (overAct x z) (overAct y z)) +
        (φ₂ x z + φ₂ (underAct y x) (underAct z x) + φ₂ (overAct x z) (overAct y z)) := by
          rw [e₁, e₂]
    _ = (φ₁ x z + φ₂ x z) + (φ₁ (underAct y x) (underAct z x) + φ₂ (underAct y x) (underAct z x)) +
        (φ₁ (overAct x z) (overAct y z) + φ₂ (overAct x z) (overAct y z)) := by ac_rfl

/-- Pulling back a biquandle $2$-cocycle along a `BiquandleHom` yields a biquandle $2$-cocycle. -/
theorem IsTwoCocycle.comp_hom {Y : Type*} [Biquandle Y] {φ : Y → Y → A}
    (h : IsTwoCocycle φ) (f : BiquandleHom X Y) :
    IsTwoCocycle (fun x y ↦ φ (f x) (f y)) := by
  refine ⟨fun x ↦ h.1 (f x), fun x y z ↦ ?_⟩
  simpa only [f.map_overAct, f.map_underAct] using h.2 (f x) (f y) (f z)

end AddCommMonoid

/-! ### $1$-Coboundaries and Additive Subgroups -/

section AddCommGroup

variable {X A : Type*} [Biquandle X] [AddCommGroup A]

/-- The pointwise negation of a biquandle $2$-cocycle is a biquandle $2$-cocycle. -/
theorem IsTwoCocycle.neg {φ : X → X → A} (h : IsTwoCocycle φ) : IsTwoCocycle (-φ) := by
  refine ⟨fun x ↦ by simp [h.1 x], fun x y z ↦ ?_⟩
  simp only [Pi.neg_apply]
  have e := h.2 x y z
  calc
    -φ x y + -φ y z + -φ (overAct x y) (underAct z y)
      = -(φ x y + φ y z + φ (overAct x y) (underAct z y)) := by abel
    _ = -(φ x z + φ (underAct y x) (underAct z x) + φ (overAct x z) (overAct y z)) := by rw [e]
    _ = -φ x z + -φ (underAct y x) (underAct z x) + -φ (overAct x z) (overAct y z) := by abel

/-- The pointwise difference of two biquandle $2$-cocycles is a biquandle $2$-cocycle. -/
theorem IsTwoCocycle.sub {φ₁ φ₂ : X → X → A} (h₁ : IsTwoCocycle φ₁) (h₂ : IsTwoCocycle φ₂) :
    IsTwoCocycle (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- The $1$-coboundary $\delta^1 f : X \to X \to A$ of a $1$-cochain $f : X \to A$, defined by
$(\delta^1 f)(x, y) = f(x^y) + f(y) - f(x) - f(y_x)$. -/
@[expose] def coboundary₁ (f : X → A) (x y : X) : A :=
  f (overAct x y) + f y - f x - f (underAct y x)

/-- Definitional unfolding of `PaperLib.Biquandle.coboundary₁`. -/
theorem coboundary₁_def (f : X → A) (x y : X) :
    coboundary₁ f x y = f (overAct x y) + f y - f x - f (underAct y x) := rfl

/-- Evaluation of `PaperLib.Biquandle.coboundary₁ f` at `x y`. -/
@[simp, grind =] theorem coboundary₁_apply (f : X → A) (x y : X) :
    coboundary₁ f x y = f (overAct x y) + f y - f x - f (underAct y x) := rfl

variable (X A) in
/-- The coboundary operator $\delta^1 : (X \to A) \to+ (X \to X \to A)$ as an additive group
homomorphism. -/
@[expose] def coboundary₁AddHom : (X → A) →+ (X → X → A) where
  toFun := coboundary₁
  map_zero' := by ext x y; simp
  map_add' f g := by ext x y; simp; abel

@[simp, grind =] theorem coboundary₁AddHom_apply (f : X → A) :
    coboundary₁AddHom X A f = coboundary₁ f := rfl

/-- Predicate asserting that $\phi : X \to X \to A$ is a biquandle $2$-coboundary
($\phi = \delta^1 f$ for some $f : X \to A$). -/
@[expose] def IsTwoCoboundary (φ : X → X → A) : Prop := ∃ f : X → A, coboundary₁ f = φ

/-- Characterization of `PaperLib.Biquandle.IsTwoCoboundary`. -/
theorem isTwoCoboundary_iff (φ : X → X → A) :
    IsTwoCoboundary φ ↔ ∃ f : X → A, coboundary₁ f = φ := Iff.rfl

/-- Every $1$-coboundary $\delta^1 f$ on a biquandle `X` is a biquandle $2$-cocycle. -/
theorem isTwoCocycle_coboundary₁ (f : X → A) : IsTwoCocycle (coboundary₁ f) := by
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [coboundary₁_apply, diag_eq x]; abel
  · simp only [coboundary₁_apply]
    have h1 : overAct (overAct x y) (underAct z y) = overAct (overAct x z) (overAct y z) :=
      (exchange_over_over x z y).symm
    have h2 : overAct (underAct y x) (underAct z x) = underAct (overAct y z) (overAct x z) :=
      (exchange_over_under y z x).symm
    have h3 : underAct (underAct z y) (overAct x y) = underAct (underAct z x) (underAct y x) :=
      (exchange_under_under z x y).symm
    rw [h1, h2, h3]
    abel

variable (X A) in
/-- Additive subgroup $Z^2_{\mathrm{BQ}}(X, A) \le (X \to X \to A)$ of biquandle $2$-cocycles. -/
@[expose] def twoCocycleSubgroup : AddSubgroup (X → X → A) where
  carrier := {φ | IsTwoCocycle φ}
  zero_mem' := isTwoCocycle_zero
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' h := h.neg

/-- Membership in `PaperLib.Biquandle.twoCocycleSubgroup X A` is
`PaperLib.Biquandle.IsTwoCocycle`. -/
@[simp, grind =] theorem mem_twoCocycleSubgroup_iff {φ : X → X → A} :
    φ ∈ twoCocycleSubgroup X A ↔ IsTwoCocycle φ := Iff.rfl

variable (X A) in
/-- Additive subgroup $B^2_{\mathrm{BQ}}(X, A) \le (X \to X \to A)$ of biquandle
$2$-coboundaries. -/
@[expose]
def twoCoboundarySubgroup : AddSubgroup (X → X → A) := (coboundary₁AddHom X A).range

/-- Definitional unfolding of `PaperLib.Biquandle.twoCoboundarySubgroup`. -/
theorem twoCoboundarySubgroup_def :
    twoCoboundarySubgroup X A = (coboundary₁AddHom X A).range := rfl

/-- Membership in `PaperLib.Biquandle.twoCoboundarySubgroup X A` is
`PaperLib.Biquandle.IsTwoCoboundary`. -/
@[simp, grind =] theorem mem_twoCoboundarySubgroup_iff {φ : X → X → A} :
    φ ∈ twoCoboundarySubgroup X A ↔ IsTwoCoboundary φ := Iff.rfl

/-- Every biquandle $2$-coboundary is a biquandle $2$-cocycle:
$B^2_{\mathrm{BQ}}(X, A) \le Z^2_{\mathrm{BQ}}(X, A)$. -/
theorem twoCoboundarySubgroup_le_twoCocycleSubgroup :
    twoCoboundarySubgroup X A ≤ twoCocycleSubgroup X A := by
  rintro φ ⟨f, rfl⟩
  exact isTwoCocycle_coboundary₁ f

end AddCommGroup

/-! ### Comparison with Quandle $2$-Cocycles (`Shelf.IsQuandleTwoCocycle`) -/

/-- For any left-action quandle `Q` and additive abelian group `A`, a function
$\phi : \mathrm{OfQuandle}\;Q \to \mathrm{OfQuandle}\;Q \to A$ is a biquandle $2$-cocycle if and
only if $(u, v) \mapsto \phi(\mathrm{ofVal}\;v, \mathrm{ofVal}\;u)$ is a quandle $2$-cocycle
(`Shelf.IsQuandleTwoCocycle`). -/
theorem isTwoCocycle_ofQuandle_iff {Q A : Type*} [Quandle Q] [AddCommGroup A]
    (φ : OfQuandle Q → OfQuandle Q → A) :
    IsTwoCocycle φ ↔
      Shelf.IsQuandleTwoCocycle
        (fun p : Q × Q ↦ φ (OfQuandle.ofVal p.2) (OfQuandle.ofVal p.1)) := by
  rw [isTwoCocycle_iff, Shelf.isQuandleTwoCocycle_iff, Shelf.isRackTwoCocycle_iff]
  constructor
  · rintro ⟨hdiag, hcoc⟩
    refine ⟨fun x y z ↦ ?_, fun x ↦ hdiag (OfQuandle.ofVal x)⟩
    have h := hcoc (OfQuandle.ofVal z) (OfQuandle.ofVal y) (OfQuandle.ofVal x)
    simp only [OfQuandle.overAct_eq, OfQuandle.underAct_eq] at h
    have h' : (φ (OfQuandle.ofVal (y ◃ z)) (OfQuandle.ofVal x) +
        φ (OfQuandle.ofVal z) (OfQuandle.ofVal y)) +
        φ (OfQuandle.ofVal y) (OfQuandle.ofVal x) =
      (φ (OfQuandle.ofVal (x ◃ z)) (OfQuandle.ofVal (x ◃ y)) +
        φ (OfQuandle.ofVal z) (OfQuandle.ofVal x)) +
        φ (OfQuandle.ofVal y) (OfQuandle.ofVal x) := by
      calc _ = φ (OfQuandle.ofVal z) (OfQuandle.ofVal y) +
            φ (OfQuandle.ofVal y) (OfQuandle.ofVal x) +
            φ (OfQuandle.ofVal (y ◃ z)) (OfQuandle.ofVal x) := by abel
        _ = φ (OfQuandle.ofVal z) (OfQuandle.ofVal x) +
            φ (OfQuandle.ofVal y) (OfQuandle.ofVal x) +
            φ (OfQuandle.ofVal (x ◃ z)) (OfQuandle.ofVal (x ◃ y)) := h
        _ = _ := by abel
    exact add_right_cancel h'
  · rintro ⟨hrack, hdiag⟩
    refine ⟨fun x ↦ hdiag x.val, fun x y z ↦ ?_⟩
    have h := hrack z.val y.val x.val
    simp only [OfQuandle.overAct_eq, OfQuandle.underAct_eq]
    calc φ x y + φ y z + φ (OfQuandle.ofVal (y.val ◃ x.val)) z
        = (φ (OfQuandle.ofVal (y.val ◃ x.val)) z + φ x y) + φ y z := by abel
      _ = (φ (OfQuandle.ofVal (z.val ◃ x.val)) (OfQuandle.ofVal (z.val ◃ y.val)) + φ x z) +
          φ y z := by rw [h]
      _ = φ x z + φ y z +
          φ (OfQuandle.ofVal (z.val ◃ x.val)) (OfQuandle.ofVal (z.val ◃ y.val)) := by abel

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

/-- Positive witness of a nonzero biquandle $2$-cocycle on a nontrivial biquandle (`Trivial (Fin 2)`
with coefficients in `ZMod 2`). -/
theorem exists_nontrivial_isTwoCocycle :
    ∃ (X : Type) (instX : Biquandle X) (_ : Nontrivial X)
      (A : Type) (instA : AddCommGroup A) (_ : Nontrivial A) (φ : X → X → A),
      @IsTwoCocycle X A instA.toAddCommMonoid instX φ ∧ φ ≠ 0 := by
  refine ⟨Trivial (Fin 2), inferInstance, inferInstance, ZMod 2, inferInstance, inferInstance,
    fun x y ↦ if x.val = y.val then 0 else 1, ?_, fun h ↦ ?_⟩
  · refine ⟨fun x ↦ by simp, fun x y z ↦ ?_⟩
    obtain ⟨a⟩ := x; obtain ⟨b⟩ := y; obtain ⟨c⟩ := z
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · have h01 := congrFun (congrFun h (Trivial.ofVal 0)) (Trivial.ofVal 1)
    exact absurd h01 (by decide)

/-- Negative witness of a $2$-cochain on a nontrivial biquandle (`Trivial (Fin 2)` with
coefficients in `ZMod 2`) that fails the biquandle $2$-cocycle condition. -/
theorem exists_nontrivial_not_isTwoCocycle :
    ∃ (X : Type) (instX : Biquandle X) (_ : Nontrivial X)
      (A : Type) (instA : AddCommGroup A) (_ : Nontrivial A) (φ : X → X → A),
      ¬ @IsTwoCocycle X A instA.toAddCommMonoid instX φ := by
  refine ⟨Trivial (Fin 2), inferInstance, inferInstance, ZMod 2, inferInstance, inferInstance,
    fun _ _ ↦ 1, fun h ↦ ?_⟩
  exact absurd (h.1 (Trivial.ofVal 0)) (by decide)

end PaperLib.Biquandle
