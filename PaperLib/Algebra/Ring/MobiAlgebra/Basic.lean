/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mobility Algebras and Affine Mobi Spaces

Foundational algebraic and geometric structures for mobility algebras `(A, p, 0, 1/2, 1)` and
`A`-mobi spaces `(X, q)`, proved unconditionally under standard Lean axioms:

1. **Mobility algebras (`PaperLib.MobiAlgebra`)**: a carrier `A` equipped with a ternary
   interpolation operation `p(a, b, c)` and distinguished constants `0`, `1/2`, `1` satisfying
   endpoint evaluation, idempotence, midpoint reversal `p(1, 1/2, 0) = 1/2`, left midpoint
   cancellation, middle-argument reparametrization, and the medial law at `1/2`, together with the
   derived operations `compl`, `mobiMul`, `midpoint`, and `mobiCirc`, and the invertibility-of-`2`
   and full-medial predicates (`PaperLib.MobiAlgebra.HasTwo`, `PaperLib.MobiAlgebra.IsFullMedial`,
   `PaperLib.MobiAlgebra.RingHasHalf`).
2. **Mobi algebra morphisms and equivalences (`PaperLib.MobiAlgHom`, `PaperLib.MobiAlgEquiv`)**:
   bundled structure-preserving maps and bijections with `FunLike`/`EquivLike` coercions,
   identity/reflexivity, composition/transitivity, symmetry, and preservation of derived operations.
3. **`A`-mobi spaces and affine `A`-mobi spaces (`PaperLib.MobiSpace`,
   `PaperLib.IsAffineMobiSpace`)**: left interpolation modules `(X, q)` over a mobility algebra `A`,
   the affine medial condition at `1/2`, and fixed-base, variable-base, and pointed morphisms
   (`PaperLib.MobiSpaceHom`, `PaperLib.GenMobiSpaceHom`, `PaperLib.PointedAffineMobiSpaceHom`).
4. **Canonical real-line instances**: `PaperLib.MobiAlgebra.instMobiAlgebraReal`,
   `PaperLib.MobiAlgebra.instMobiSpaceReal`, and
   `PaperLib.MobiAlgebra.instIsAffineMobiSpaceReal` on `ℝ` via `p(a, b, c) = a - b * a + b * c`.

## Main definitions

- `PaperLib.MobiAlgebra`: mobility algebra typeclass `(A, p, 0, 1/2, 1)`.
- `PaperLib.MobiAlgebra.compl`, `PaperLib.MobiAlgebra.mobiMul`, `PaperLib.MobiAlgebra.midpoint`,
  `PaperLib.MobiAlgebra.mobiCirc`: derived complement, multiplication, midpoint, and dual product
  operations.
- `PaperLib.MobiAlgebra.HasTwo`, `PaperLib.MobiAlgebra.IsFullMedial`,
  `PaperLib.MobiAlgebra.RingHasHalf`: invertibility-of-`2` and full-medial predicates.
- `PaperLib.MobiAlgHom`, `PaperLib.MobiAlgEquiv`: bundled mobility algebra homomorphisms and
  equivalences.
- `PaperLib.MobiSpace`, `PaperLib.IsAffineMobiSpace`: `A`-mobi spaces and the affine medial
  condition.
- `PaperLib.MobiSpaceHom`, `PaperLib.GenMobiSpaceHom`, `PaperLib.PointedAffineMobiSpaceHom`:
  fixed-base, variable-base, and pointed morphisms of mobi spaces.
- `PaperLib.MobiAlgebra.instMobiAlgebraReal`, `PaperLib.MobiAlgebra.instMobiSpaceReal`,
  `PaperLib.MobiAlgebra.instIsAffineMobiSpaceReal`: canonical real-line mobility algebra and affine
  mobi space instances.

## Main results

- `PaperLib.MobiAlgebra.ext`, `PaperLib.MobiAlgebra.compl_zero`, `PaperLib.MobiAlgebra.compl_one`,
  `PaperLib.MobiAlgebra.compl_half`, `PaperLib.MobiAlgebra.midpoint_idem`,
  `PaperLib.MobiAlgebra.one_mobiMul`, `PaperLib.MobiAlgebra.mobiMul_one`,
  `PaperLib.MobiAlgebra.zero_mobiMul`, `PaperLib.MobiAlgebra.mobiMul_zero`,
  `PaperLib.MobiAlgebra.hasTwo_iff`, `PaperLib.MobiAlgebra.isFullMedial_iff`,
  `PaperLib.MobiAlgebra.ringHasHalf_iff`: extensionality, evaluation identities, and predicate
  characterizations.
- `PaperLib.MobiAlgHom.map_compl`, `PaperLib.MobiAlgHom.map_mobiMul`,
  `PaperLib.MobiAlgHom.map_midpoint`, `PaperLib.MobiAlgHom.map_mobiCirc`,
  `PaperLib.MobiAlgEquiv.symm`: preservation of derived operations and inverse equivalences.
- `PaperLib.MobiSpace.ext`, `PaperLib.MobiSpace.isAffineMobiSpace_iff`,
  `PaperLib.MobiSpaceHom.comp_assoc`, `PaperLib.GenMobiSpaceHom.ofMobiSpaceHom`,
  `PaperLib.PointedAffineMobiSpaceHom.comp`: mobi space extensionality, affine characterization, and
  morphism category laws.
- `PaperLib.MobiAlgebra.real_mobiAlgebra_zero`, `PaperLib.MobiAlgebra.real_mobiAlgebra_half`,
  `PaperLib.MobiAlgebra.real_mobiAlgebra_one`, `PaperLib.MobiAlgebra.real_mobiAlgebra_mobi`,
  `PaperLib.MobiAlgebra.real_mobiSpace_interp`: evaluation formulas on `ℝ`.

## References

- P. M. Cohn, *Universal Algebra*, Springer Netherlands, 1981,
  doi:10.1007/978-94-009-8399-1.
- [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989], Elements of Mathematics,
  Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
- [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, 2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

mobility algebra, mobi space, affine mobi space, ternary interpolation, medial law
-/

public section

namespace PaperLib

universe u v w z

/-- A mobility algebra (mobi algebra) is a carrier `A` equipped with `mobi`, `zero`, `half`, and
`one` abstracting affine interpolation `p(a, b, c) = a - b * a + b * c` on `[0, 1]`. -/
class MobiAlgebra (A : Type u) where
  /-- The ternary interpolation operation `p(a, b, c)`. -/ mobi : A → A → A → A
  /-- The left endpoint constant `0`. -/ zero : A
  /-- The midpoint constant `1/2`. -/ half : A
  /-- The right endpoint constant `1`. -/ one : A
  /-- Midpoint reversal `p(1, 1/2, 0) = 1/2`. -/ mobi_one_half_zero : mobi one half zero = half
  /-- Standard parametrization `p(0, a, 1) = a`. -/ mobi_zero_one : ∀ a : A, mobi zero a one = a
  /-- Idempotence `p(a, b, a) = a`. -/ mobi_idem : ∀ a b : A, mobi a b a = a
  /-- Left endpoint evaluation `p(a, 0, b) = a`. -/ mobi_zero_mid : ∀ a b : A, mobi a zero b = a
  /-- Right endpoint evaluation `p(b, 1, a) = a`. -/ mobi_one_mid : ∀ b a : A, mobi b one a = a
  /-- Left midpoint cancellation `p(a, 1/2, b) = p(a, 1/2, c) → b = c`. -/
  mobi_half_inj : ∀ {a b c : A}, mobi a half b = mobi a half c → b = c
  /-- Middle-argument reparametrization `p(a, p(b₁, b₂, b₃), c) = p(p(a, b₁, c), b₂, p(a, b₃, c))`.
  -/
  mobi_mobi_mid : ∀ a b₁ b₂ b₃ c : A,
    mobi a (mobi b₁ b₂ b₃) c = mobi (mobi a b₁ c) b₂ (mobi a b₃ c)
  /-- Medial law at `half`:
  `p(p(a₁, b, c₁), 1/2, p(a₂, b, c₂)) = p(p(a₁, 1/2, a₂), b, p(c₁, 1/2, c₂))`. -/
  mobi_medial_half : ∀ a₁ a₂ b c₁ c₂ : A,
    mobi (mobi a₁ b c₁) half (mobi a₂ b c₂) = mobi (mobi a₁ half a₂) b (mobi c₁ half c₂)

attribute [simp, grind =]
  MobiAlgebra.mobi_one_half_zero MobiAlgebra.mobi_zero_one MobiAlgebra.mobi_idem
  MobiAlgebra.mobi_zero_mid MobiAlgebra.mobi_one_mid

namespace MobiAlgebra

/-- Extensionality for `MobiAlgebra` structures on `A`. -/
@[ext] theorem ext {A : Type u} {m₁ m₂ : MobiAlgebra A}
    (hmobi : ∀ a b c : A, @mobi A m₁ a b c = @mobi A m₂ a b c)
    (hzero : @zero A m₁ = @zero A m₂) (hhalf : @half A m₁ = @half A m₂)
    (hone : @one A m₁ = @one A m₂) : m₁ = m₂ := by
  cases m₁; cases m₂; congr; funext a b c; exact hmobi a b c

section DerivedOps
variable {A : Type u} [MobiAlgebra A]

/-- Complement operation `ā = p(1, a, 0)`. -/
@[expose] def compl (a : A) : A := mobi one a zero

/-- Definitional unfolding of `PaperLib.MobiAlgebra.compl`. -/
theorem compl_def (a : A) : compl a = mobi one a zero := rfl

/-- Multiplicative operation `a · b = p(0, a, b)`. -/
@[expose] def mobiMul (a b : A) : A := mobi zero a b

/-- Definitional unfolding of `PaperLib.MobiAlgebra.mobiMul`. -/
theorem mobiMul_def (a b : A) : mobiMul a b = mobi zero a b := rfl

/-- Midpoint operation `a ⊕ b = p(a, 1/2, b)`. -/
@[expose] def midpoint (a b : A) : A := mobi a half b

/-- Definitional unfolding of `PaperLib.MobiAlgebra.midpoint`. -/
theorem midpoint_def (a b : A) : midpoint a b = mobi a half b := rfl

/-- Dual binary operation `a ∘ b = p(a, b, 1)`. -/
@[expose] def mobiCirc (a b : A) : A := mobi a b one

/-- Definitional unfolding of `PaperLib.MobiAlgebra.mobiCirc`. -/
theorem mobiCirc_def (a b : A) : mobiCirc a b = mobi a b one := rfl

/-- The complement of `0` is `1`. -/
@[simp, grind =] theorem compl_zero : compl (zero : A) = one := mobi_zero_mid one zero

/-- The complement of `1` is `0`. -/
@[simp, grind =] theorem compl_one : compl (one : A) = zero := mobi_one_mid one zero

/-- The midpoint `half` is fixed by complementation. -/
@[simp, grind =] theorem compl_half : compl (half : A) = half := mobi_one_half_zero

/-- The midpoint operation is idempotent. -/
@[simp, grind =] theorem midpoint_idem (a : A) : midpoint a a = a := mobi_idem a half

/-- `1` is a left identity for `mobiMul`. -/
@[simp, grind =] theorem one_mobiMul (a : A) : mobiMul one a = a := mobi_one_mid zero a

/-- `1` is a right identity for `mobiMul`. -/
@[simp, grind =] theorem mobiMul_one (a : A) : mobiMul a one = a := mobi_zero_one a

/-- `0` is a left absorbing element for `mobiMul`. -/
@[simp, grind =] theorem zero_mobiMul (a : A) : mobiMul zero a = zero := mobi_zero_mid zero a

/-- `0` is a right absorbing element for `mobiMul`. -/
@[simp, grind =] theorem mobiMul_zero (a : A) : mobiMul a zero = zero := mobi_idem zero a
end DerivedOps

/-- A mobi algebra `A` has an element `2` if `mobi zero half two = one` admits a solution in `A`.
-/
@[expose] def HasTwo (A : Type u) [MobiAlgebra A] : Prop := ∃ two : A, mobi zero half two = one

/-- Characterization of `PaperLib.MobiAlgebra.HasTwo`. -/
theorem hasTwo_iff {A : Type u} [MobiAlgebra A] :
    HasTwo A ↔ ∃ two : A, mobi zero half two = one := Iff.rfl

/-- Full mediality property on a mobi algebra for all middle parameters `a, b : A`. -/
@[expose] def IsFullMedial (A : Type u) [MobiAlgebra A] : Prop :=
  ∀ x₁ x₂ y₁ y₂ a b : A,
    mobi (mobi x₁ a y₁) b (mobi x₂ a y₂) = mobi (mobi x₁ b x₂) a (mobi y₁ b y₂)

/-- Characterization of `PaperLib.MobiAlgebra.IsFullMedial`. -/
theorem isFullMedial_iff {A : Type u} [MobiAlgebra A] :
    IsFullMedial A ↔ ∀ x₁ x₂ y₁ y₂ a b : A,
      mobi (mobi x₁ a y₁) b (mobi x₂ a y₂) = mobi (mobi x₁ b x₂) a (mobi y₁ b y₂) := Iff.rfl

/-- A unitary ring `R` has an element `1/2` if `u + u = 1` admits a solution in `R`. -/
@[expose] def RingHasHalf (R : Type u) [Ring R] : Prop := ∃ u : R, u + u = 1

/-- Characterization of `PaperLib.MobiAlgebra.RingHasHalf`. -/
theorem ringHasHalf_iff {R : Type u} [Ring R] :
    RingHasHalf R ↔ ∃ u : R, u + u = 1 := Iff.rfl

end MobiAlgebra

/-- A morphism of mobi algebras preserves `zero`, `half`, `one`, and `mobi`. -/
@[ext] structure MobiAlgHom (A : Type u) (B : Type v) [MobiAlgebra A] [MobiAlgebra B] where
  /-- Underlying function. -/ toFun : A → B
  /-- Preservation of `zero`. -/ map_zero' : toFun MobiAlgebra.zero = MobiAlgebra.zero
  /-- Preservation of `half`. -/ map_half' : toFun MobiAlgebra.half = MobiAlgebra.half
  /-- Preservation of `one`. -/ map_one' : toFun MobiAlgebra.one = MobiAlgebra.one
  /-- Preservation of `mobi`. -/ map_mobi' : ∀ a b c : A,
    toFun (MobiAlgebra.mobi a b c) = MobiAlgebra.mobi (toFun a) (toFun b) (toFun c)

namespace MobiAlgHom
section Basic
variable {A : Type u} {B : Type v} {C : Type w}
  [MobiAlgebra A] [MobiAlgebra B] [MobiAlgebra C]

/-- `FunLike` instance coercing a `MobiAlgHom A B` to `A → B`. -/
instance instFunLike : FunLike (MobiAlgHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : MobiAlgHom A B) : f.toFun = f := rfl

@[simp] theorem coe_mk (f : A → B) (h0 hh h1 hm) : ⇑(mk f h0 hh h1 hm) = f := rfl

@[ext] theorem ext_apply {f g : MobiAlgHom A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_zero (f : MobiAlgHom A B) : f MobiAlgebra.zero = MobiAlgebra.zero :=
  f.map_zero'

@[simp, grind =] theorem map_half (f : MobiAlgHom A B) : f MobiAlgebra.half = MobiAlgebra.half :=
  f.map_half'

@[simp, grind =] theorem map_one (f : MobiAlgHom A B) : f MobiAlgebra.one = MobiAlgebra.one :=
  f.map_one'

@[simp, grind =] theorem map_mobi (f : MobiAlgHom A B) (a b c : A) :
    f (MobiAlgebra.mobi a b c) = MobiAlgebra.mobi (f a) (f b) (f c) := f.map_mobi' a b c

/-- A mobi algebra homomorphism preserves complementation. -/
@[simp, grind =] theorem map_compl (f : MobiAlgHom A B) (a : A) :
    f (MobiAlgebra.compl a) = MobiAlgebra.compl (f a) := by
  rw [MobiAlgebra.compl_def, map_mobi, map_one, map_zero, ← MobiAlgebra.compl_def]

/-- A mobi algebra homomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mobiMul (f : MobiAlgHom A B) (a b : A) :
    f (MobiAlgebra.mobiMul a b) = MobiAlgebra.mobiMul (f a) (f b) := by
  rw [MobiAlgebra.mobiMul_def, map_mobi, map_zero, ← MobiAlgebra.mobiMul_def]

/-- A mobi algebra homomorphism preserves midpoints. -/
@[simp, grind =] theorem map_midpoint (f : MobiAlgHom A B) (a b : A) :
    f (MobiAlgebra.midpoint a b) = MobiAlgebra.midpoint (f a) (f b) := by
  rw [MobiAlgebra.midpoint_def, map_mobi, map_half, ← MobiAlgebra.midpoint_def]

/-- A mobi algebra homomorphism preserves the dual product. -/
@[simp, grind =] theorem map_mobiCirc (f : MobiAlgHom A B) (a b : A) :
    f (MobiAlgebra.mobiCirc a b) = MobiAlgebra.mobiCirc (f a) (f b) := by
  rw [MobiAlgebra.mobiCirc_def, map_mobi, map_one, ← MobiAlgebra.mobiCirc_def]

variable (A) in
/-- Identity morphism on `A`. -/
@[expose] def id : MobiAlgHom A A := ⟨fun a ↦ a, rfl, rfl, rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (a : A) : MobiAlgHom.id A a = a := rfl

/-- Composition of mobi algebra morphisms. -/
@[expose] def comp (g : MobiAlgHom B C) (f : MobiAlgHom A B) : MobiAlgHom A C :=
  ⟨fun a ↦ g (f a), by simp, by simp, by simp, fun a b c ↦ by simp⟩

@[simp, grind =]
theorem comp_apply (g : MobiAlgHom B C) (f : MobiAlgHom A B) (a : A) : g.comp f a = g (f a) := rfl

@[simp] theorem comp_id (f : MobiAlgHom A B) : f.comp (MobiAlgHom.id A) = f := rfl

@[simp] theorem id_comp (f : MobiAlgHom A B) : (MobiAlgHom.id B).comp f = f := rfl

/-- Composition of mobi algebra morphisms is associative. -/
theorem comp_assoc {D : Type*} [MobiAlgebra D]
    (h : MobiAlgHom C D) (g : MobiAlgHom B C) (f : MobiAlgHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end Basic
end MobiAlgHom

/-- An equivalence of mobi algebras is a bijection preserving `zero`, `half`, `one`, and `mobi`. -/
@[ext] structure MobiAlgEquiv (A : Type u) (B : Type v)
    [MobiAlgebra A] [MobiAlgebra B] extends A ≃ B where
  /-- Preservation of `zero`. -/ map_zero' : toFun MobiAlgebra.zero = MobiAlgebra.zero
  /-- Preservation of `half`. -/ map_half' : toFun MobiAlgebra.half = MobiAlgebra.half
  /-- Preservation of `one`. -/ map_one' : toFun MobiAlgebra.one = MobiAlgebra.one
  /-- Preservation of `mobi`. -/ map_mobi' : ∀ a b c : A,
    toFun (MobiAlgebra.mobi a b c) = MobiAlgebra.mobi (toFun a) (toFun b) (toFun c)

namespace MobiAlgEquiv
section Basic
variable {A : Type u} {B : Type v} {C : Type w}
  [MobiAlgebra A] [MobiAlgebra B] [MobiAlgebra C]

/-- `EquivLike` instance on `MobiAlgEquiv A B`. -/
instance instEquivLike : EquivLike (MobiAlgEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

@[simp] theorem coe_toEquiv (e : MobiAlgEquiv A B) : ⇑e.toEquiv = e := rfl

@[ext] theorem ext_apply {e₁ e₂ : MobiAlgEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `MobiAlgHom` of a `MobiAlgEquiv`. -/
@[expose] def toMobiAlgHom (e : MobiAlgEquiv A B) : MobiAlgHom A B :=
  ⟨e, e.map_zero', e.map_half', e.map_one', e.map_mobi'⟩

@[simp] theorem coe_toMobiAlgHom (e : MobiAlgEquiv A B) : ⇑e.toMobiAlgHom = e := rfl

@[simp, grind =] theorem map_zero (e : MobiAlgEquiv A B) : e MobiAlgebra.zero = MobiAlgebra.zero :=
  e.map_zero'

@[simp, grind =] theorem map_half (e : MobiAlgEquiv A B) : e MobiAlgebra.half = MobiAlgebra.half :=
  e.map_half'

@[simp, grind =] theorem map_one (e : MobiAlgEquiv A B) : e MobiAlgebra.one = MobiAlgebra.one :=
  e.map_one'

@[simp, grind =] theorem map_mobi (e : MobiAlgEquiv A B) (a b c : A) :
    e (MobiAlgebra.mobi a b c) = MobiAlgebra.mobi (e a) (e b) (e c) := e.map_mobi' a b c

variable (A) in
/-- Identity equivalence on `A`. -/
@[expose] def refl : MobiAlgEquiv A A := ⟨Equiv.refl A, rfl, rfl, rfl, fun _ _ _ ↦ rfl⟩

@[simp] theorem refl_apply (a : A) : MobiAlgEquiv.refl A a = a := rfl

/-- Inverse of a mobi algebra equivalence. -/
@[expose] def symm (e : MobiAlgEquiv A B) : MobiAlgEquiv B A where
  toEquiv := e.toEquiv.symm
  map_zero' := e.toEquiv.injective ((e.right_inv _).trans e.map_zero'.symm)
  map_half' := e.toEquiv.injective ((e.right_inv _).trans e.map_half'.symm)
  map_one' := e.toEquiv.injective ((e.right_inv _).trans e.map_one'.symm)
  map_mobi' a b c := e.toEquiv.injective <| (e.right_inv _).trans <| by
    have hcongr : MobiAlgebra.mobi a b c =
        MobiAlgebra.mobi (e.toFun (e.invFun a)) (e.toFun (e.invFun b)) (e.toFun (e.invFun c)) :=
      congr (congr (congrArg MobiAlgebra.mobi (e.right_inv a).symm) (e.right_inv b).symm)
        (e.right_inv c).symm
    exact hcongr.trans (e.map_mobi' _ _ _).symm

@[simp] theorem symm_apply_apply (e : MobiAlgEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a

@[simp] theorem apply_symm_apply (e : MobiAlgEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

/-- Composition of mobi algebra equivalences. -/
@[expose] def trans (e₁ : MobiAlgEquiv A B) (e₂ : MobiAlgEquiv B C) : MobiAlgEquiv A C :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, by simp, by simp, by simp, fun _ _ _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁ : MobiAlgEquiv A B) (e₂ : MobiAlgEquiv B C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl
end Basic
end MobiAlgEquiv

/-- An `A`-mobi space over a mobi algebra `A` is a carrier `X` equipped with a ternary
operation `interp : X → A → X → X` satisfying endpoint evaluation, idempotence, left midpoint
cancellation, and middle-argument reparametrization. -/
class MobiSpace (A : Type u) (X : Type v) [MobiAlgebra A] where
  /-- The ternary operation `q(x, a, y)`. -/ interp : X → A → X → X
  /-- Left endpoint evaluation `q(x, 0, y) = x`. -/
  interp_zero : ∀ x y : X, interp x MobiAlgebra.zero y = x
  /-- Right endpoint evaluation `q(y, 1, x) = x`. -/
  interp_one : ∀ y x : X, interp y MobiAlgebra.one x = x
  /-- Idempotence `q(x, a, x) = x`. -/
  interp_idem : ∀ (x : X) (a : A), interp x a x = x
  /-- Midpoint cancellation `q(x, 1/2, y) = q(x, 1/2, y') → y = y'`. -/
  interp_half_inj : ∀ {x y y' : X},
    interp x MobiAlgebra.half y = interp x MobiAlgebra.half y' → y = y'
  /-- Middle-argument compatibility `q(q(x, a, y), b, q(x, c, y)) = q(x, p(a, b, c), y)`. -/
  interp_interp_mid : ∀ (x y : X) (a b c : A),
    interp (interp x a y) b (interp x c y) = interp x (MobiAlgebra.mobi a b c) y

attribute [simp, grind =] MobiSpace.interp_zero MobiSpace.interp_one MobiSpace.interp_idem

namespace MobiSpace

/-- Extensionality for `MobiSpace A X` structures. -/
@[ext] theorem ext {A : Type u} {X : Type v} [MobiAlgebra A] {s₁ s₂ : MobiSpace A X}
    (h : ∀ (x : X) (a : A) (y : X), @interp A X _ s₁ x a y = @interp A X _ s₂ x a y) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext x a y; exact h x a y

end MobiSpace

/-- An `A`-mobi space `(X, q)` is affine if it satisfies the medial law at `1/2`:
`q(q(x₁, a, y₁), 1/2, q(x₂, a, y₂)) = q(q(x₁, 1/2, x₂), a, q(y₁, 1/2, y₂))`. -/
class IsAffineMobiSpace (A : Type u) (X : Type v) [MobiAlgebra A] [MobiSpace A X] : Prop where
  /-- Affine mediality condition at `1/2`. -/
  interp_medial_half : ∀ (x₁ x₂ y₁ y₂ : X) (a : A),
    MobiSpace.interp (MobiSpace.interp x₁ a y₁) (MobiAlgebra.half : A)
        (MobiSpace.interp x₂ a y₂) =
      MobiSpace.interp (MobiSpace.interp x₁ (MobiAlgebra.half : A) x₂) a
        (MobiSpace.interp y₁ (MobiAlgebra.half : A) y₂)

namespace MobiSpace

/-- Characterization of `PaperLib.IsAffineMobiSpace`. -/
theorem isAffineMobiSpace_iff {A : Type u} {X : Type v} [MobiAlgebra A] [MobiSpace A X] :
    IsAffineMobiSpace A X ↔ ∀ (x₁ x₂ y₁ y₂ : X) (a : A),
      interp (interp x₁ a y₁) (MobiAlgebra.half : A) (interp x₂ a y₂) =
        interp (interp x₁ (MobiAlgebra.half : A) x₂) a
          (interp y₁ (MobiAlgebra.half : A) y₂) :=
  ⟨fun h ↦ h.interp_medial_half, fun h ↦ ⟨h⟩⟩

end MobiSpace

/-- A morphism of `A`-mobi spaces over a fixed mobi algebra `A`. -/
@[ext] structure MobiSpaceHom (A : Type u) (X : Type v) (Y : Type w)
    [MobiAlgebra A] [MobiSpace A X] [MobiSpace A Y] where
  /-- Underlying map. -/ toFun : X → Y
  /-- Preservation of `interp`. -/ map_interp' : ∀ (x : X) (a : A) (y : X),
    toFun (MobiSpace.interp x a y) = MobiSpace.interp (toFun x) a (toFun y)

namespace MobiSpaceHom
section Basic
variable {A : Type u} {X : Type v} {Y : Type w} {Z : Type z}
  [MobiAlgebra A] [MobiSpace A X] [MobiSpace A Y] [MobiSpace A Z]

/-- `FunLike` instance coercing a `MobiSpaceHom A X Y` to `X → Y`. -/
instance instFunLike : FunLike (MobiSpaceHom A X Y) X Y where
  coe g := g.toFun
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr

@[simp] theorem toFun_eq_coe (g : MobiSpaceHom A X Y) : g.toFun = g := rfl

@[simp] theorem coe_mk (g : X → Y) (hm) : ⇑(mk (A := A) g hm) = g := rfl

@[ext] theorem ext_apply {g₁ g₂ : MobiSpaceHom A X Y} (h : ∀ x : X, g₁ x = g₂ x) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

@[simp, grind =] theorem map_interp (g : MobiSpaceHom A X Y) (x : X) (a : A) (y : X) :
    g (MobiSpace.interp x a y) = MobiSpace.interp (A := A) (g x) a (g y) := g.map_interp' x a y

variable (A X) in
/-- Identity morphism on an `A`-mobi space `X`. -/
@[expose] def id : MobiSpaceHom A X X := ⟨fun x ↦ x, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (x : X) : MobiSpaceHom.id A X x = x := rfl

/-- Composition of fixed-base mobi space morphisms. -/
@[expose] def comp (g₂ : MobiSpaceHom A Y Z) (g₁ : MobiSpaceHom A X Y) : MobiSpaceHom A X Z :=
  ⟨fun x ↦ g₂ (g₁ x), fun x a y ↦ by rw [g₁.map_interp, g₂.map_interp]⟩

@[simp, grind =]
theorem comp_apply (g₂ : MobiSpaceHom A Y Z) (g₁ : MobiSpaceHom A X Y) (x : X) :
    g₂.comp g₁ x = g₂ (g₁ x) := rfl

@[simp] theorem comp_id (g : MobiSpaceHom A X Y) : g.comp (MobiSpaceHom.id A X) = g := rfl

@[simp] theorem id_comp (g : MobiSpaceHom A X Y) : (MobiSpaceHom.id A Y).comp g = g := rfl

/-- Composition of fixed-base mobi space morphisms is associative. -/
theorem comp_assoc {W : Type*} [MobiSpace A W]
    (h : MobiSpaceHom A Z W) (g : MobiSpaceHom A Y Z) (f : MobiSpaceHom A X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end Basic
end MobiSpaceHom

/-- A variable-base morphism `(f, g)` between an `A`-mobi space `X` and a `B`-mobi space `Y`. -/
@[ext] structure GenMobiSpaceHom (A : Type u) (B : Type v) (X : Type w) (Y : Type z)
    [MobiAlgebra A] [MobiAlgebra B] [MobiSpace A X] [MobiSpace B Y] where
  /-- Scalar mobi algebra morphism. -/ algHom : MobiAlgHom A B
  /-- Underlying point map. -/ toFun : X → Y
  /-- Equivariant preservation of `interp`. -/ map_interp' : ∀ (x : X) (a : A) (y : X),
    toFun (MobiSpace.interp x a y) = MobiSpace.interp (toFun x) (algHom a) (toFun y)

namespace GenMobiSpaceHom
section Basic
variable {A : Type u} {B : Type v} {C : Type*} {X : Type w} {Y : Type z} {Z : Type*}
  [MobiAlgebra A] [MobiAlgebra B] [MobiAlgebra C]
  [MobiSpace A X] [MobiSpace B Y] [MobiSpace C Z]

/-- Point-map coercion for variable-base mobi space morphisms `(algHom, toFun)`. -/
instance instCoeFun : CoeFun (GenMobiSpaceHom A B X Y) (fun _ ↦ X → Y) where
  coe g := g.toFun

@[simp] theorem coe_mk (f : MobiAlgHom A B) (g : X → Y) (hm) : ⇑(mk f g hm) = g := rfl

@[ext] theorem ext_apply {g₁ g₂ : GenMobiSpaceHom A B X Y}
    (halg : ∀ a : A, g₁.algHom a = g₂.algHom a) (hfun : ∀ x : X, g₁ x = g₂ x) : g₁ = g₂ :=
  GenMobiSpaceHom.ext (MobiAlgHom.ext_apply halg) (funext hfun)

@[simp, grind =] theorem map_interp (g : GenMobiSpaceHom A B X Y) (x : X) (a : A) (y : X) :
    g (MobiSpace.interp x a y) = MobiSpace.interp (g x) (g.algHom a) (g y) :=
  g.map_interp' x a y

variable (A X) in
/-- Identity variable-base morphism on an `A`-mobi space `X`. -/
@[expose] def id : GenMobiSpaceHom A A X X :=
  ⟨MobiAlgHom.id A, fun x ↦ x, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem id_algHom : (GenMobiSpaceHom.id A X).algHom = MobiAlgHom.id A := rfl

@[simp, grind =] theorem id_apply (x : X) : GenMobiSpaceHom.id A X x = x := rfl

/-- Composition of variable-base mobi space morphisms. -/
@[expose] def comp (g₂ : GenMobiSpaceHom B C Y Z) (g₁ : GenMobiSpaceHom A B X Y) :
    GenMobiSpaceHom A C X Z where
  algHom := g₂.algHom.comp g₁.algHom
  toFun x := g₂ (g₁ x)
  map_interp' x a y := by
    rw [g₁.map_interp, g₂.map_interp]
    rfl

@[simp, grind =] theorem comp_algHom (g₂ : GenMobiSpaceHom B C Y Z)
    (g₁ : GenMobiSpaceHom A B X Y) :
    (g₂.comp g₁).algHom = g₂.algHom.comp g₁.algHom := rfl

@[simp, grind =] theorem comp_apply (g₂ : GenMobiSpaceHom B C Y Z)
    (g₁ : GenMobiSpaceHom A B X Y) (x : X) :
    g₂.comp g₁ x = g₂ (g₁ x) := rfl

@[simp] theorem comp_id (g : GenMobiSpaceHom A B X Y) :
    g.comp (GenMobiSpaceHom.id A X) = g := rfl

@[simp] theorem id_comp (g : GenMobiSpaceHom A B X Y) :
    (GenMobiSpaceHom.id B Y).comp g = g := rfl

@[simp] theorem comp_assoc {D : Type*} {W : Type*} [MobiAlgebra D] [MobiSpace D W]
    (g₃ : GenMobiSpaceHom C D Z W) (g₂ : GenMobiSpaceHom B C Y Z)
    (g₁ : GenMobiSpaceHom A B X Y) :
    (g₃.comp g₂).comp g₁ = g₃.comp (g₂.comp g₁) := rfl

/-- View a fixed-base `MobiSpaceHom A X Y` as a variable-base morphism over `MobiAlgHom.id A`. -/
@[expose] def ofMobiSpaceHom [MobiSpace A Y] (g : MobiSpaceHom A X Y) :
    GenMobiSpaceHom A A X Y :=
  ⟨MobiAlgHom.id A, g, g.map_interp⟩

@[simp] theorem coe_ofMobiSpaceHom [MobiSpace A Y] (g : MobiSpaceHom A X Y) :
    ⇑(ofMobiSpaceHom g) = g := rfl

@[simp] theorem ofMobiSpaceHom_algHom [MobiSpace A Y] (g : MobiSpaceHom A X Y) :
    (ofMobiSpaceHom g).algHom = MobiAlgHom.id A := rfl
end Basic
end GenMobiSpaceHom

/-- A morphism `(f, g)` of pointed affine mobi spaces preserving the chosen origins `eX ↦ eY`. -/
@[ext] structure PointedAffineMobiSpaceHom (A : Type u) (B : Type v) (X : Type w) (Y : Type z)
    [MobiAlgebra A] [MobiAlgebra B] [MobiSpace A X] [MobiSpace B Y]
    (eX : X) (eY : Y) extends GenMobiSpaceHom A B X Y where
  /-- Preservation of the chosen origin. -/ map_origin' : toFun eX = eY

namespace PointedAffineMobiSpaceHom
section Basic
variable {A : Type u} {B : Type v} {C : Type*} {X : Type w} {Y : Type z} {Z : Type*}
  [MobiAlgebra A] [MobiAlgebra B] [MobiAlgebra C]
  [MobiSpace A X] [MobiSpace B Y] [MobiSpace C Z]
  {eX : X} {eY : Y} {eZ : Z}

/-- Point-map coercion for pointed affine mobi space morphisms `(algHom, toFun)`. -/
instance instCoeFun :
    CoeFun (PointedAffineMobiSpaceHom A B X Y eX eY) (fun _ ↦ X → Y) where
  coe g := g.toFun

@[simp] theorem coe_mk (g : GenMobiSpaceHom A B X Y) (ho : g eX = eY) : ⇑(mk g ho) = g := rfl

@[ext] theorem ext_apply {g₁ g₂ : PointedAffineMobiSpaceHom A B X Y eX eY}
    (halg : ∀ a : A, g₁.algHom a = g₂.algHom a) (hfun : ∀ x : X, g₁ x = g₂ x) : g₁ = g₂ :=
  PointedAffineMobiSpaceHom.ext (MobiAlgHom.ext_apply halg) (funext hfun)

/-- Equivariant preservation of interpolation by a pointed affine mobi space morphism. -/
theorem map_interp (g : PointedAffineMobiSpaceHom A B X Y eX eY)
    (x : X) (a : A) (y : X) :
    g (MobiSpace.interp x a y) = MobiSpace.interp (g x) (g.algHom a) (g y) :=
  g.map_interp' x a y

@[simp, grind =] theorem map_origin (g : PointedAffineMobiSpaceHom A B X Y eX eY) :
    g eX = eY :=
  g.map_origin'

variable (A X) in
/-- Identity morphism on a pointed mobi space `(X, eX)`. -/
@[expose] def id (eX : X) : PointedAffineMobiSpaceHom A A X X eX eX :=
  ⟨GenMobiSpaceHom.id A X, rfl⟩

/-- The underlying variable-base morphism of the identity pointed morphism is the identity. -/
theorem id_toGenMobiSpaceHom (eX : X) :
    (PointedAffineMobiSpaceHom.id A X eX).toGenMobiSpaceHom = GenMobiSpaceHom.id A X := rfl

@[simp, grind =] theorem id_algHom (eX : X) :
    (PointedAffineMobiSpaceHom.id A X eX).algHom = MobiAlgHom.id A := rfl

@[simp, grind =] theorem id_apply (eX : X) (x : X) :
    PointedAffineMobiSpaceHom.id A X eX x = x := rfl

/-- Composition of pointed affine mobi space morphisms. -/
@[expose] def comp (g₂ : PointedAffineMobiSpaceHom B C Y Z eY eZ)
    (g₁ : PointedAffineMobiSpaceHom A B X Y eX eY) :
    PointedAffineMobiSpaceHom A C X Z eX eZ where
  toGenMobiSpaceHom := g₂.toGenMobiSpaceHom.comp g₁.toGenMobiSpaceHom
  map_origin' := by
    change g₂ (g₁ eX) = eZ
    rw [g₁.map_origin, g₂.map_origin]

/-- The underlying variable-base morphism of a composition is the composition of the underlying
morphisms. -/
theorem comp_toGenMobiSpaceHom (g₂ : PointedAffineMobiSpaceHom B C Y Z eY eZ)
    (g₁ : PointedAffineMobiSpaceHom A B X Y eX eY) :
    (g₂.comp g₁).toGenMobiSpaceHom = g₂.toGenMobiSpaceHom.comp g₁.toGenMobiSpaceHom := rfl

@[simp, grind =] theorem comp_algHom (g₂ : PointedAffineMobiSpaceHom B C Y Z eY eZ)
    (g₁ : PointedAffineMobiSpaceHom A B X Y eX eY) :
    (g₂.comp g₁).algHom = g₂.algHom.comp g₁.algHom := rfl

@[simp, grind =] theorem comp_apply (g₂ : PointedAffineMobiSpaceHom B C Y Z eY eZ)
    (g₁ : PointedAffineMobiSpaceHom A B X Y eX eY) (x : X) :
    g₂.comp g₁ x = g₂ (g₁ x) := rfl

@[simp] theorem comp_id (g : PointedAffineMobiSpaceHom A B X Y eX eY) :
    g.comp (PointedAffineMobiSpaceHom.id A X eX) = g := rfl

@[simp] theorem id_comp (g : PointedAffineMobiSpaceHom A B X Y eX eY) :
    (PointedAffineMobiSpaceHom.id B Y eY).comp g = g := rfl

@[simp] theorem comp_assoc {D : Type*} {W : Type*} [MobiAlgebra D] [MobiSpace D W] {eW : W}
    (g₃ : PointedAffineMobiSpaceHom C D Z W eZ eW)
    (g₂ : PointedAffineMobiSpaceHom B C Y Z eY eZ)
    (g₁ : PointedAffineMobiSpaceHom A B X Y eX eY) :
    (g₃.comp g₂).comp g₁ = g₃.comp (g₂.comp g₁) := rfl
end Basic
end PointedAffineMobiSpaceHom

namespace MobiAlgebra

/-- Canonical mobi algebra structure on `ℝ` with `mobi a b c = a - b * a + b * c`. -/
noncomputable scoped instance instMobiAlgebraReal : MobiAlgebra ℝ where
  mobi a b c := a - b * a + b * c
  zero := 0
  half := 1 / 2
  one := 1
  mobi_one_half_zero := by norm_num
  mobi_zero_one _ := by ring
  mobi_idem _ _ := by ring
  mobi_zero_mid _ _ := by ring
  mobi_one_mid _ _ := by ring
  mobi_half_inj h := by linarith
  mobi_mobi_mid _ _ _ _ _ := by ring
  mobi_medial_half _ _ _ _ _ := by ring

/-- Evaluation of `MobiAlgebra.zero` on `ℝ`. -/
@[simp] theorem real_mobiAlgebra_zero : (MobiAlgebra.zero : ℝ) = 0 := rfl

/-- Evaluation of `MobiAlgebra.half` on `ℝ`. -/
@[simp] theorem real_mobiAlgebra_half : (MobiAlgebra.half : ℝ) = 1 / 2 := rfl

/-- Evaluation of `MobiAlgebra.one` on `ℝ`. -/
@[simp] theorem real_mobiAlgebra_one : (MobiAlgebra.one : ℝ) = 1 := rfl

/-- Evaluation of `MobiAlgebra.mobi` on `ℝ`. -/
@[simp] theorem real_mobiAlgebra_mobi (a b c : ℝ) :
    MobiAlgebra.mobi a b c = a - b * a + b * c := rfl

/-- Canonical real-line `ℝ`-mobi space structure on `ℝ`. -/
noncomputable scoped instance instMobiSpaceReal : MobiSpace ℝ ℝ where
  interp x a y := x - a * x + a * y
  interp_zero _ _ := by simp only [real_mobiAlgebra_zero]; ring
  interp_one _ _ := by simp only [real_mobiAlgebra_one]; ring
  interp_idem _ _ := by ring
  interp_half_inj h := by simp only [real_mobiAlgebra_half] at h; linarith
  interp_interp_mid _ _ _ _ _ := by simp only [real_mobiAlgebra_mobi]; ring

/-- Evaluation of `MobiSpace.interp` on `ℝ`. -/
@[simp] theorem real_mobiSpace_interp (x a y : ℝ) :
    MobiSpace.interp x a y = x - a * x + a * y := rfl

/-- `ℝ` is an affine `ℝ`-mobi space. -/
scoped instance instIsAffineMobiSpaceReal : IsAffineMobiSpace ℝ ℝ where
  interp_medial_half _ _ _ _ _ := by simp only [real_mobiSpace_interp, real_mobiAlgebra_half]; ring

end MobiAlgebra

end PaperLib

end
