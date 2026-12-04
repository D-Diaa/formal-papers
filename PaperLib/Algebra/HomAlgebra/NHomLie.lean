module

public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.Lie.NambuPoisson.Lie3
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.Tactic.Abel

/-!
# Hom-Lie Algebras and $n$-Hom-Lie Algebras

Foundational theory of (not necessarily multiplicative) binary Hom-Lie algebras, $n$-ary
Hom-algebras, skew-symmetric (alternating) $n$-ary Hom-algebras, and $n$-Hom-Lie algebras over a
commutative ring `R`, including weak and strong morphisms, equivalences, multiplicativity and
regularity, Yau twisting, and canonical bridges to binary Hom-Lie algebras and Filippov $3$-Lie
algebras.

## Main declarations

- `HomAlgebra.NonMultHomLieAlgebra`, `HomAlgebra.NonMultHomLieWeakHom`,
  `HomAlgebra.NonMultHomLieHom`, `HomAlgebra.NonMultHomLieEquiv`: (not necessarily multiplicative)
  binary Hom-Lie algebras, equivalence between cyclic and derivation forms of the Hom-Jacobi
  identity, morphisms, and multiplicativity/regularity.
- `HomAlgebra.NAryHomAlgebra`, `HomAlgebra.SkewNAryHomAlgebra`, `HomAlgebra.NHomLieAlgebra`:
  $n$-ary Hom-algebras, alternating $n$-ary Hom-algebras on `AlternatingMap`, and $n$-Hom-Lie
  algebras satisfying the Hom-Nambu-Filippov identity, together with bridges `ofNonMultHomLie`
  (arity $2$) and `ofLie3` (arity $3$, from `PaperLib.IsLie3Algebra`).
- `HomAlgebra.SkewNAryHomAlgebra.WeakHom`, `HomAlgebra.SkewNAryHomAlgebra.Hom`,
  `HomAlgebra.SkewNAryHomAlgebra.Equiv`, `HomAlgebra.SkewNAryHomAlgebra.IsMultiplicative`,
  `HomAlgebra.SkewNAryHomAlgebra.IsRegular`, `HomAlgebra.NHomLieAlgebra.yauTwist`: morphisms,
  equivalences, multiplicativity preservation under surjective morphisms, and Yau twisting.
-/

public section

universe u v w

namespace HomAlgebra

/-! ### 1. Binary Hom-Lie Algebras -/

section NonMultHomLieAlgebra

/-- A (not necessarily multiplicative) *Hom-Lie algebra* over a commutative ring `R` is an
`R`-module `M` equipped with an alternating `R`-bilinear bracket `bracket : M →ₗ[R] M →ₗ[R] M` and
an `R`-linear twisting map `twist : M →ₗ[R] M` satisfying the cyclic Hom-Jacobi identity. -/
@[ext]
structure NonMultHomLieAlgebra (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M]
    [Module R M] extends HomModule R M where
  /-- The `R`-bilinear bracket `M × M → M`. -/
  bracket : M →ₗ[R] M →ₗ[R] M
  /-- Alternating condition `[x, x] = 0`. -/
  bracket_self' : ∀ x : M, bracket x x = 0
  /-- Cyclic Hom-Jacobi identity `[α(x), [y, z]] + [α(y), [z, x]] + [α(z), [x, y]] = 0`. -/
  homJacobi' : ∀ x y z : M,
    bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
      bracket (twist z) (bracket x y) = 0

namespace NonMultHomLieAlgebra

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Vanishing of `[x, x]` in a Hom-Lie algebra. -/
@[simp, grind =]
theorem bracket_self (L : NonMultHomLieAlgebra R M) (x : M) : L.bracket x x = 0 :=
  L.bracket_self' x

/-- Antisymmetry `[y, x] = -[x, y]` in a Hom-Lie algebra. -/
theorem bracket_skew (L : NonMultHomLieAlgebra R M) (x y : M) : L.bracket y x = -L.bracket x y := by
  have h := L.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The cyclic Hom-Jacobi identity in a Hom-Lie algebra. -/
theorem homJacobi (L : NonMultHomLieAlgebra R M) (x y z : M) :
    L.bracket (L.twist x) (L.bracket y z) + L.bracket (L.twist y) (L.bracket z x) +
      L.bracket (L.twist z) (L.bracket x y) = 0 :=
  L.homJacobi' x y z

/-- The Hom-derivation form of the Hom-Jacobi identity:
`[α(x), [y, z]] = [[x, y], α(z)] + [α(y), [x, z]]`. -/
theorem homJacobi_derivation (L : NonMultHomLieAlgebra R M) (x y z : M) :
    L.bracket (L.twist x) (L.bracket y z) =
      L.bracket (L.bracket x y) (L.twist z) + L.bracket (L.twist y) (L.bracket x z) := by
  have h := L.homJacobi x y z
  have h1 : L.bracket (L.twist z) (L.bracket x y) = -L.bracket (L.bracket x y) (L.twist z) :=
    L.bracket_skew _ _
  have h2 : L.bracket (L.twist y) (L.bracket z x) = -L.bracket (L.twist y) (L.bracket x z) := by
    rw [L.bracket_skew x z, map_neg]
  rw [h1, h2] at h
  exact eq_of_sub_eq_zero (by
    calc L.bracket (L.twist x) (L.bracket y z) -
          (L.bracket (L.bracket x y) (L.twist z) + L.bracket (L.twist y) (L.bracket x z))
        = L.bracket (L.twist x) (L.bracket y z) + -L.bracket (L.twist y) (L.bracket x z) +
          -L.bracket (L.bracket x y) (L.twist z) := by abel
      _ = 0 := h)

/-- Equivalence between the cyclic and Hom-derivation forms of the Hom-Jacobi identity for any
alternating bilinear bracket. -/
theorem homJacobi_iff_derivation (b : M →ₗ[R] M →ₗ[R] M) (hb : ∀ x, b x x = 0)
    (α : M →ₗ[R] M) :
    (∀ x y z, b (α x) (b y z) + b (α y) (b z x) + b (α z) (b x y) = 0) ↔
      (∀ x y z, b (α x) (b y z) = b (b x y) (α z) + b (α y) (b x z)) := by
  have hskew : ∀ u v, b v u = -b u v := fun u v ↦ by
    have h := hb (u + v)
    simp only [map_add, LinearMap.add_apply, hb, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  constructor
  · intro h x y z
    exact ({ twist := α, bracket := b, bracket_self' := hb, homJacobi' := h } :
      NonMultHomLieAlgebra R M).homJacobi_derivation x y z
  · intro h x y z
    have h1 := h x y z
    have h2 : b (α z) (b x y) = -b (b x y) (α z) := hskew _ _
    have h3 : b (α y) (b z x) = -b (α y) (b x z) := by rw [hskew x z, map_neg]
    rw [h1, h2, h3]
    abel

/-- A binary Hom-Lie algebra is *multiplicative* if its twisting map preserves the bracket. -/
def IsMultiplicative (L : NonMultHomLieAlgebra R M) : Prop :=
  ∀ x y : M, L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y)

/-- Propositional unfolding of `NonMultHomLieAlgebra.IsMultiplicative`. -/
theorem isMultiplicative_def (L : NonMultHomLieAlgebra R M) :
    L.IsMultiplicative = ∀ x y : M, L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y) :=
  by rfl

/-- Characterization of multiplicativity for binary Hom-Lie algebras. -/
@[simp, grind =]
theorem isMultiplicative_iff (L : NonMultHomLieAlgebra R M) :
    L.IsMultiplicative ↔ ∀ x y : M, L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y) :=
  by rfl

/-- A binary Hom-Lie algebra is *regular* if its twisting map is an algebra automorphism. -/
def IsRegular (L : NonMultHomLieAlgebra R M) : Prop :=
  L.IsMultiplicative ∧ Function.Bijective L.twist

/-- Propositional unfolding of `NonMultHomLieAlgebra.IsRegular`. -/
theorem isRegular_def (L : NonMultHomLieAlgebra R M) :
    L.IsRegular = (L.IsMultiplicative ∧ Function.Bijective L.twist) := by rfl

/-- Characterization of regularity for binary Hom-Lie algebras. -/
@[simp, grind =]
theorem isRegular_iff (L : NonMultHomLieAlgebra R M) :
    L.IsRegular ↔ L.IsMultiplicative ∧ Function.Bijective L.twist := by rfl

variable (R M) in
/-- The abelian (zero-bracket) Hom-Lie algebra with twisting map `α`. -/
def abelian (α : M →ₗ[R] M) : NonMultHomLieAlgebra R M where
  twist := α
  bracket := 0
  bracket_self' _ := rfl
  homJacobi' _ _ _ := by simp

/-- Evaluation of the bracket on `NonMultHomLieAlgebra.abelian`. -/
@[simp, grind =]
theorem abelian_bracket (α : M →ₗ[R] M) (x y : M) :
    (abelian R M α).bracket x y = 0 := by rfl

/-- Evaluation of the twisting map on `NonMultHomLieAlgebra.abelian`. -/
@[simp, grind =]
theorem abelian_twist (α : M →ₗ[R] M) (x : M) :
    (abelian R M α).twist x = α x := by rfl

end NonMultHomLieAlgebra

/-- A weak morphism of binary Hom-Lie algebras preserves the bracket without necessarily
intertwining the twisting maps. -/
@[ext]
structure NonMultHomLieWeakHom {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (L₁ : NonMultHomLieAlgebra R M) (L₂ : NonMultHomLieAlgebra R N) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : M →ₗ[R] N
  /-- Preservation of the binary bracket. -/
  map_bracket' : ∀ x y : M,
    toLinearMap (L₁.bracket x y) = L₂.bracket (toLinearMap x) (toLinearMap y)

namespace NonMultHomLieWeakHom

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {L₁ : NonMultHomLieAlgebra R M} {L₂ : NonMultHomLieAlgebra R N}
  {L₃ : NonMultHomLieAlgebra R P}

/-- Coercion of a weak Hom-Lie morphism to a function `M → N`. -/
instance instFunLike : FunLike (NonMultHomLieWeakHom L₁ L₂) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

/-- Coercion agrees with `toLinearMap`. -/
@[simp, grind =]
theorem coe_toLinearMap (f : NonMultHomLieWeakHom L₁ L₂) (x : M) : f.toLinearMap x = f x := by rfl

/-- A weak Hom-Lie morphism preserves zero. -/
@[simp]
theorem map_zero (f : NonMultHomLieWeakHom L₁ L₂) : f 0 = 0 := f.toLinearMap.map_zero

/-- A weak Hom-Lie morphism preserves addition. -/
@[simp]
theorem map_add (f : NonMultHomLieWeakHom L₁ L₂) (x y : M) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

/-- A weak Hom-Lie morphism preserves subtraction. -/
@[simp]
theorem map_sub (f : NonMultHomLieWeakHom L₁ L₂) (x y : M) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

/-- A weak Hom-Lie morphism preserves scalar multiplication. -/
@[simp]
theorem map_smul (f : NonMultHomLieWeakHom L₁ L₂) (r : R) (x : M) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- Preservation of the binary bracket under a weak Hom-Lie morphism. -/
@[simp, grind =]
theorem map_bracket (f : NonMultHomLieWeakHom L₁ L₂) (x y : M) :
    f (L₁.bracket x y) = L₂.bracket (f x) (f y) := f.map_bracket' x y

/-- Identity weak Hom-Lie morphism. -/
def id (L : NonMultHomLieAlgebra R M) : NonMultHomLieWeakHom L L where
  toLinearMap := LinearMap.id
  map_bracket' _ _ := rfl

/-- Composition of weak Hom-Lie morphisms. -/
def comp (g : NonMultHomLieWeakHom L₂ L₃) (f : NonMultHomLieWeakHom L₁ L₂) :
    NonMultHomLieWeakHom L₁ L₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket' x y := by simp [LinearMap.comp_apply]

/-- Evaluation of `NonMultHomLieWeakHom.id`. -/
@[simp, grind =]
theorem id_apply (L : NonMultHomLieAlgebra R M) (x : M) : NonMultHomLieWeakHom.id L x = x := by rfl

/-- Evaluation of `NonMultHomLieWeakHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : NonMultHomLieWeakHom L₂ L₃) (f : NonMultHomLieWeakHom L₁ L₂) (x : M) :
    (g.comp f) x = g (f x) := by rfl

end NonMultHomLieWeakHom

/-- A morphism of binary Hom-Lie algebras preserves the bracket and intertwines the twisting
maps. -/
@[ext]
structure NonMultHomLieHom {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (L₁ : NonMultHomLieAlgebra R M) (L₂ : NonMultHomLieAlgebra R N)
    extends NonMultHomLieWeakHom L₁ L₂ where
  /-- Intertwining with the twisting maps: `f (α₁ x) = α₂ (f x)`. -/
  map_twist' : ∀ x : M, toLinearMap (L₁.twist x) = L₂.twist (toLinearMap x)

namespace NonMultHomLieHom

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {L₁ : NonMultHomLieAlgebra R M} {L₂ : NonMultHomLieAlgebra R N}
  {L₃ : NonMultHomLieAlgebra R P}

/-- Coercion of a Hom-Lie morphism to a function `M → N`. -/
instance instFunLike : FunLike (NonMultHomLieHom L₁ L₂) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

/-- Coercion agrees with `toNonMultHomLieWeakHom`. -/
@[simp, grind =]
theorem coe_toNonMultHomLieWeakHom (f : NonMultHomLieHom L₁ L₂) (x : M) :
    f.toNonMultHomLieWeakHom x = f x := by rfl

/-- Coercion agrees with `toLinearMap`. -/
@[grind =]
theorem coe_toLinearMap (f : NonMultHomLieHom L₁ L₂) (x : M) : f.toLinearMap x = f x := by rfl

/-- A Hom-Lie morphism preserves zero. -/
@[simp]
theorem map_zero (f : NonMultHomLieHom L₁ L₂) : f 0 = 0 := f.toLinearMap.map_zero

/-- A Hom-Lie morphism preserves addition. -/
@[simp]
theorem map_add (f : NonMultHomLieHom L₁ L₂) (x y : M) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

/-- A Hom-Lie morphism preserves subtraction. -/
@[simp]
theorem map_sub (f : NonMultHomLieHom L₁ L₂) (x y : M) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

/-- A Hom-Lie morphism preserves scalar multiplication. -/
@[simp]
theorem map_smul (f : NonMultHomLieHom L₁ L₂) (r : R) (x : M) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- Preservation of the binary bracket under a Hom-Lie morphism. -/
@[simp, grind =]
theorem map_bracket (f : NonMultHomLieHom L₁ L₂) (x y : M) :
    f (L₁.bracket x y) = L₂.bracket (f x) (f y) := f.map_bracket' x y

/-- Intertwining with the twisting maps under a Hom-Lie morphism. -/
@[simp, grind =]
theorem map_twist (f : NonMultHomLieHom L₁ L₂) (x : M) :
    f (L₁.twist x) = L₂.twist (f x) := f.map_twist' x

/-- Identity Hom-Lie morphism. -/
def id (L : NonMultHomLieAlgebra R M) : NonMultHomLieHom L L where
  toLinearMap := LinearMap.id
  map_bracket' _ _ := rfl
  map_twist' _ := rfl

/-- Composition of Hom-Lie morphisms. -/
def comp (g : NonMultHomLieHom L₂ L₃) (f : NonMultHomLieHom L₁ L₂) :
    NonMultHomLieHom L₁ L₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket' x y := by simp [LinearMap.comp_apply]
  map_twist' x := by simp [LinearMap.comp_apply]

/-- Evaluation of `NonMultHomLieHom.id`. -/
@[simp, grind =]
theorem id_apply (L : NonMultHomLieAlgebra R M) (x : M) : NonMultHomLieHom.id L x = x := by rfl

/-- Evaluation of `NonMultHomLieHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : NonMultHomLieHom L₂ L₃) (f : NonMultHomLieHom L₁ L₂) (x : M) :
    (g.comp f) x = g (f x) := by rfl

end NonMultHomLieHom

/-- An isomorphism (equivalence) of binary Hom-Lie algebras. -/
@[ext]
structure NonMultHomLieEquiv {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (L₁ : NonMultHomLieAlgebra R M) (L₂ : NonMultHomLieAlgebra R N) where
  /-- The underlying `R`-linear equivalence. -/
  toLinearEquiv : M ≃ₗ[R] N
  /-- Preservation of the binary bracket. -/
  map_bracket' : ∀ x y : M,
    toLinearEquiv (L₁.bracket x y) = L₂.bracket (toLinearEquiv x) (toLinearEquiv y)
  /-- Intertwining with the twisting maps. -/
  map_twist' : ∀ x : M, toLinearEquiv (L₁.twist x) = L₂.twist (toLinearEquiv x)

namespace NonMultHomLieEquiv

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {L₁ : NonMultHomLieAlgebra R M} {L₂ : NonMultHomLieAlgebra R N}
  {L₃ : NonMultHomLieAlgebra R P}

/-- Coercion of a Hom-Lie equivalence to a function `M → N`. -/
instance instFunLike : FunLike (NonMultHomLieEquiv L₁ L₂) M N where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂
    congr
    exact DFunLike.coe_injective h

/-- Coercion agrees with `toLinearEquiv`. -/
@[simp, grind =]
theorem coe_toLinearEquiv (e : NonMultHomLieEquiv L₁ L₂) (x : M) : e.toLinearEquiv x = e x := by rfl

/-- A Hom-Lie equivalence preserves zero. -/
@[simp]
theorem map_zero (e : NonMultHomLieEquiv L₁ L₂) : e 0 = 0 := e.toLinearEquiv.map_zero

/-- A Hom-Lie equivalence preserves addition. -/
@[simp]
theorem map_add (e : NonMultHomLieEquiv L₁ L₂) (x y : M) : e (x + y) = e x + e y :=
  e.toLinearEquiv.map_add x y

/-- A Hom-Lie equivalence preserves subtraction. -/
@[simp]
theorem map_sub (e : NonMultHomLieEquiv L₁ L₂) (x y : M) : e (x - y) = e x - e y :=
  e.toLinearEquiv.map_sub x y

/-- A Hom-Lie equivalence preserves scalar multiplication. -/
@[simp]
theorem map_smul (e : NonMultHomLieEquiv L₁ L₂) (r : R) (x : M) : e (r • x) = r • e x :=
  e.toLinearEquiv.map_smul r x

/-- Preservation of the binary bracket under a Hom-Lie equivalence. -/
@[simp, grind =]
theorem map_bracket (e : NonMultHomLieEquiv L₁ L₂) (x y : M) :
    e (L₁.bracket x y) = L₂.bracket (e x) (e y) := e.map_bracket' x y

/-- Intertwining with the twisting maps under a Hom-Lie equivalence. -/
@[simp, grind =]
theorem map_twist (e : NonMultHomLieEquiv L₁ L₂) (x : M) :
    e (L₁.twist x) = L₂.twist (e x) := e.map_twist' x

/-- Underlying morphism of a Hom-Lie equivalence. -/
def toHom (e : NonMultHomLieEquiv L₁ L₂) : NonMultHomLieHom L₁ L₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_bracket' := e.map_bracket'
  map_twist' := e.map_twist'

/-- Coercion agrees with `toHom`. -/
@[simp, grind =]
theorem coe_toHom (e : NonMultHomLieEquiv L₁ L₂) (x : M) : e.toHom x = e x := by rfl

/-- Reflexivity of binary Hom-Lie equivalence. -/
def refl (L : NonMultHomLieAlgebra R M) : NonMultHomLieEquiv L L where
  toLinearEquiv := LinearEquiv.refl R M
  map_bracket' _ _ := rfl
  map_twist' _ := rfl

/-- Inverse of a binary Hom-Lie equivalence. -/
def symm (e : NonMultHomLieEquiv L₁ L₂) : NonMultHomLieEquiv L₂ L₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective (by
    rw [LinearEquiv.apply_symm_apply, e.map_bracket', LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply])
  map_twist' x := e.toLinearEquiv.injective (by
    rw [LinearEquiv.apply_symm_apply, e.map_twist', LinearEquiv.apply_symm_apply])

/-- Composition (transitivity) of binary Hom-Lie equivalences. -/
def trans (e₁ : NonMultHomLieEquiv L₁ L₂) (e₂ : NonMultHomLieEquiv L₂ L₃) :
    NonMultHomLieEquiv L₁ L₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' x y := by simp [LinearEquiv.trans_apply]
  map_twist' x := by simp [LinearEquiv.trans_apply]

/-- Evaluation of `NonMultHomLieEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (L : NonMultHomLieAlgebra R M) (x : M) :
    NonMultHomLieEquiv.refl L x = x := by rfl

/-- Evaluation of `NonMultHomLieEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply (e₁ : NonMultHomLieEquiv L₁ L₂) (e₂ : NonMultHomLieEquiv L₂ L₃) (x : M) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Evaluation of `e (e.symm y)`. -/
@[simp, grind =]
theorem apply_symm_apply (e : NonMultHomLieEquiv L₁ L₂) (y : N) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Evaluation of `e.symm (e x)`. -/
@[simp, grind =]
theorem symm_apply_apply (e : NonMultHomLieEquiv L₁ L₂) (x : M) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

end NonMultHomLieEquiv

end NonMultHomLieAlgebra

/-! ### 2. $n$-ary Hom-Algebras and Skew-Symmetric $n$-ary Hom-Algebras -/

section NAryHomAlgebra

/-- An *$n$-ary Hom-algebra* over a commutative ring `R` is an `R`-module `M` equipped with an
$n$-linear operation `bracket : M^n → M` and `n - 1` linear twisting maps `twists`. -/
@[ext]
structure NAryHomAlgebra (R : Type u) (M : Type v) (n : ℕ) [CommRing R] [AddCommGroup M]
    [Module R M] where
  /-- The $n$-linear bracket `M^n → M`. -/
  bracket : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ M) M
  /-- The family of `n - 1` linear twisting maps `α_i : M →ₗ[R] M`. -/
  twists : Fin (n - 1) → Module.End R M

namespace NAryHomAlgebra

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- An $n$-ary Hom-algebra is *skew-symmetric* if permuting its arguments multiplies the bracket
by the sign of the permutation. -/
def IsSkewSymmetric {n : ℕ} (A : NAryHomAlgebra R M n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → M),
    A.bracket (x ∘ σ) = Equiv.Perm.sign σ • A.bracket x

/-- Propositional unfolding of `NAryHomAlgebra.IsSkewSymmetric`. -/
theorem isSkewSymmetric_def {n : ℕ} (A : NAryHomAlgebra R M n) :
    A.IsSkewSymmetric =
      ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → M),
        A.bracket (x ∘ σ) = Equiv.Perm.sign σ • A.bracket x := by rfl

/-- Characterization of skew-symmetry of an $n$-ary Hom-algebra. -/
@[simp, grind =]
theorem isSkewSymmetric_iff {n : ℕ} (A : NAryHomAlgebra R M n) :
    A.IsSkewSymmetric ↔
      ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → M),
        A.bracket (x ∘ σ) = Equiv.Perm.sign σ • A.bracket x := by rfl

/-- An alternating $n$-linear map is skew-symmetric. -/
theorem isSkewSymmetric_of_alternating {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] M)
    (α : Fin (n - 1) → Module.End R M) :
    ({ bracket := f.toMultilinearMap, twists := α } : NAryHomAlgebra R M n).IsSkewSymmetric :=
  fun σ x ↦ f.map_perm x σ

/-- When multiplication by `2` is injective on `M`, a skew-symmetric $n$-ary Hom-algebra has an
alternating bracket. -/
theorem map_eq_zero_of_eq_of_isSkewSymmetric {n : ℕ} (A : NAryHomAlgebra R M n)
    (hskew : A.IsSkewSymmetric) (h2 : ∀ m : M, (2 : ℤ) • m = 0 → m = 0)
    (x : Fin n → M) {i j : Fin n} (hxy : x i = x j) (hij : i ≠ j) :
    A.bracket x = 0 := by
  have hswap : x ∘ Equiv.swap i j = x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hxy]
    · by_cases hkj : k = j
      · subst hkj; simp [hxy]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := hskew (Equiv.swap i j) x
  rw [hswap, Equiv.Perm.sign_swap hij, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
    one_smul] at h
  apply h2
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.mp h

/-- Construct an `AlternatingMap` from a skew-symmetric $n$-ary Hom-algebra when `2` is not a
zero-divisor on `M`. -/
def toAlternatingMap {n : ℕ} (A : NAryHomAlgebra R M n)
    (hskew : A.IsSkewSymmetric) (h2 : ∀ m : M, (2 : ℤ) • m = 0 → m = 0) :
    M [⋀^Fin n]→ₗ[R] M :=
  AlternatingMap.mk A.bracket fun x _ _ hxy hij ↦
    A.map_eq_zero_of_eq_of_isSkewSymmetric hskew h2 x hxy hij

/-- Evaluation of `toAlternatingMap`. -/
@[simp, grind =]
theorem toAlternatingMap_apply {n : ℕ} (A : NAryHomAlgebra R M n)
    (hskew : A.IsSkewSymmetric) (h2 : ∀ m : M, (2 : ℤ) • m = 0 → m = 0) (x : Fin n → M) :
    A.toAlternatingMap hskew h2 x = A.bracket x := by rfl

end NAryHomAlgebra

/-- A *skew-symmetric (alternating) $n$-ary Hom-algebra* over a commutative ring `R`, modeled on
the canonical Mathlib alternating $n$-linear map `M [⋀^Fin n]→ₗ[R] M` together with `n - 1` linear
twisting endomorphisms `twists : Fin (n - 1) → Module.End R M`. -/
@[ext]
structure SkewNAryHomAlgebra (R : Type u) (M : Type v) (n : ℕ) [CommRing R] [AddCommGroup M]
    [Module R M] where
  /-- The alternating $n$-linear bracket `M^n → M`. -/
  bracket : M [⋀^Fin n]→ₗ[R] M
  /-- The family of `n - 1` linear twisting maps `α_i : M →ₗ[R] M`. -/
  twists : Fin (n - 1) → Module.End R M

namespace SkewNAryHomAlgebra

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]

/-- Forget alternatingness to view a `SkewNAryHomAlgebra` as a general `NAryHomAlgebra`. -/
def toNAryHomAlgebra {n : ℕ} (A : SkewNAryHomAlgebra R M n) : NAryHomAlgebra R M n where
  bracket := A.bracket.toMultilinearMap
  twists := A.twists

/-- Evaluation of the bracket of `toNAryHomAlgebra`. -/
@[simp, grind =]
theorem toNAryHomAlgebra_bracket {n : ℕ} (A : SkewNAryHomAlgebra R M n) (x : Fin n → M) :
    A.toNAryHomAlgebra.bracket x = A.bracket x := by rfl

/-- Twisting maps of `toNAryHomAlgebra`. -/
@[simp, grind =]
theorem toNAryHomAlgebra_twists {n : ℕ} (A : SkewNAryHomAlgebra R M n) :
    A.toNAryHomAlgebra.twists = A.twists := by rfl

/-- Construct a skew-symmetric $n$-ary Hom-algebra where all twisting maps equal a single linear
map `α`. -/
def constTwist {n : ℕ} (b : M [⋀^Fin n]→ₗ[R] M) (α : Module.End R M) :
    SkewNAryHomAlgebra R M n where
  bracket := b
  twists := fun _ ↦ α

/-- Bracket of `constTwist`. -/
@[simp, grind =]
theorem constTwist_bracket {n : ℕ} (b : M [⋀^Fin n]→ₗ[R] M) (α : Module.End R M) :
    (constTwist b α).bracket = b := by rfl

/-- Twisting maps of `constTwist`. -/
@[simp, grind =]
theorem constTwist_twists {n : ℕ} (b : M [⋀^Fin n]→ₗ[R] M) (α : Module.End R M)
    (i : Fin (n - 1)) : (constTwist b α).twists i = α := by rfl

/-- The underlying `HomModule` of a skew-symmetric `(m + 2)`-ary Hom-algebra via its first twist. -/
def toHomModule {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 2)) : HomModule R M where
  twist := A.twists ⟨0, by omega⟩

/-- Evaluation of the twist on `toHomModule`. -/
@[simp, grind =]
theorem toHomModule_twist {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 2)) :
    A.toHomModule.twist = A.twists ⟨0, by omega⟩ := by rfl

/-- A skew-symmetric $n$-ary Hom-algebra is *abelian* if its bracket vanishes identically. -/
def IsAbelian {n : ℕ} (A : SkewNAryHomAlgebra R M n) : Prop :=
  A.bracket = 0

/-- Propositional unfolding of `SkewNAryHomAlgebra.IsAbelian`. -/
theorem isAbelian_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) :
    A.IsAbelian = (A.bracket = 0) := by rfl

/-- Characterization of abelianness. -/
@[simp, grind =]
theorem isAbelian_iff {n : ℕ} (A : SkewNAryHomAlgebra R M n) :
    A.IsAbelian ↔ ∀ x : Fin n → M, A.bracket x = 0 := by
  rw [isAbelian_def]
  constructor
  · intro h x; rw [h]; rfl
  · intro h; ext x; exact h x

/-- A skew-symmetric $n$-ary Hom-algebra is *multiplicative* if all its twisting maps coincide
and preserve the $n$-ary bracket. -/
def IsMultiplicative {n : ℕ} (A : SkewNAryHomAlgebra R M n) : Prop :=
  (∀ i j : Fin (n - 1), A.twists i = A.twists j) ∧
    ∀ (i : Fin (n - 1)) (x : Fin n → M),
      A.twists i (A.bracket x) = A.bracket (fun k ↦ A.twists i (x k))

/-- Propositional unfolding of `SkewNAryHomAlgebra.IsMultiplicative`. -/
theorem isMultiplicative_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) :
    A.IsMultiplicative =
      ((∀ i j : Fin (n - 1), A.twists i = A.twists j) ∧
        ∀ (i : Fin (n - 1)) (x : Fin n → M),
          A.twists i (A.bracket x) = A.bracket (fun k ↦ A.twists i (x k))) := by rfl

/-- Characterization of multiplicativity for `constTwist b α` when `n ≥ 2`. -/
@[simp, grind =]
theorem isMultiplicative_constTwist_iff {m : ℕ} (b : M [⋀^Fin (m + 2)]→ₗ[R] M)
    (α : Module.End R M) :
    (constTwist b α).IsMultiplicative ↔
      ∀ x : Fin (m + 2) → M, α (b x) = b (fun k ↦ α (x k)) := by
  rw [isMultiplicative_def]
  constructor
  · intro h x; exact h.2 ⟨0, by omega⟩ x
  · intro h; exact ⟨fun _ _ ↦ rfl, fun _ x ↦ h x⟩

/-- A skew-symmetric $n$-ary Hom-algebra is *regular* if it is multiplicative and its twisting map
is bijective. -/
def IsRegular {n : ℕ} (A : SkewNAryHomAlgebra R M n) : Prop :=
  A.IsMultiplicative ∧ ∀ i : Fin (n - 1), Function.Bijective (A.twists i)

/-- Propositional unfolding of `SkewNAryHomAlgebra.IsRegular`. -/
theorem isRegular_def {n : ℕ} (A : SkewNAryHomAlgebra R M n) :
    A.IsRegular =
      (A.IsMultiplicative ∧ ∀ i : Fin (n - 1), Function.Bijective (A.twists i)) := by rfl

/-- Characterization of regularity for `constTwist b α` when `n ≥ 2`. -/
@[simp, grind =]
theorem isRegular_constTwist_iff {m : ℕ} (b : M [⋀^Fin (m + 2)]→ₗ[R] M)
    (α : Module.End R M) :
    (constTwist b α).IsRegular ↔
      (∀ x : Fin (m + 2) → M, α (b x) = b (fun k ↦ α (x k))) ∧ Function.Bijective α := by
  rw [isRegular_def, isMultiplicative_constTwist_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ⟨0, by omega⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ ↦ h2⟩

/-! ### 3. Morphisms, Weak Morphisms, and Equivalences -/

/-- A *weak morphism* of skew-symmetric $n$-ary Hom-algebras is an `R`-linear map preserving the
$n$-ary bracket without necessarily intertwining the twisting maps. -/
@[ext]
structure WeakHom {n : ℕ} (A : SkewNAryHomAlgebra R M n) (B : SkewNAryHomAlgebra R N n) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : M →ₗ[R] N
  /-- Preservation of the $n$-ary bracket. -/
  map_bracket' : ∀ x : Fin n → M, toLinearMap (A.bracket x) = B.bracket (fun k ↦ toLinearMap (x k))

namespace WeakHom

variable {n : ℕ} {A : SkewNAryHomAlgebra R M n} {B : SkewNAryHomAlgebra R N n}
  {C : SkewNAryHomAlgebra R P n}

/-- Coercion of a weak morphism to a function `M → N`. -/
instance instFunLike : FunLike (WeakHom A B) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

/-- Coercion agrees with `toLinearMap`. -/
@[simp, grind =]
theorem coe_toLinearMap (f : WeakHom A B) (x : M) : f.toLinearMap x = f x := by rfl

/-- A weak morphism preserves zero. -/
@[simp]
theorem map_zero (f : WeakHom A B) : f 0 = 0 := f.toLinearMap.map_zero

/-- A weak morphism preserves addition. -/
@[simp]
theorem map_add (f : WeakHom A B) (x y : M) : f (x + y) = f x + f y := f.toLinearMap.map_add x y

/-- A weak morphism preserves subtraction. -/
@[simp]
theorem map_sub (f : WeakHom A B) (x y : M) : f (x - y) = f x - f y := f.toLinearMap.map_sub x y

/-- A weak morphism preserves scalar multiplication. -/
@[simp]
theorem map_smul (f : WeakHom A B) (r : R) (x : M) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- Preservation of the $n$-ary bracket under a weak morphism. -/
@[simp, grind =]
theorem map_bracket (f : WeakHom A B) (x : Fin n → M) :
    f (A.bracket x) = B.bracket (fun k ↦ f (x k)) := f.map_bracket' x

/-- Identity weak morphism. -/
def id (A : SkewNAryHomAlgebra R M n) : WeakHom A A where
  toLinearMap := LinearMap.id
  map_bracket' _ := rfl

/-- Composition of weak morphisms. -/
def comp (g : WeakHom B C) (f : WeakHom A B) : WeakHom A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket' x := by simp [LinearMap.comp_apply]

/-- Evaluation of `WeakHom.id`. -/
@[simp, grind =]
theorem id_apply (A : SkewNAryHomAlgebra R M n) (x : M) : WeakHom.id A x = x := by rfl

/-- Evaluation of `WeakHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : WeakHom B C) (f : WeakHom A B) (x : M) :
    (g.comp f) x = g (f x) := by rfl

end WeakHom

/-- A *morphism* of skew-symmetric $n$-ary Hom-algebras preserves the $n$-ary bracket and
intertwines all `n - 1` twisting maps. -/
@[ext]
structure Hom {n : ℕ} (A : SkewNAryHomAlgebra R M n) (B : SkewNAryHomAlgebra R N n)
    extends WeakHom A B where
  /-- Intertwining with every twisting map: `f (α_i x) = β_i (f x)`. -/
  map_twist' : ∀ (i : Fin (n - 1)) (x : M), toLinearMap (A.twists i x) = B.twists i (toLinearMap x)

namespace Hom

variable {n : ℕ} {A : SkewNAryHomAlgebra R M n} {B : SkewNAryHomAlgebra R N n}
  {C : SkewNAryHomAlgebra R P n}

/-- Coercion of a morphism to a function `M → N`. -/
instance instFunLike : FunLike (Hom A B) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

/-- Coercion agrees with `toWeakHom`. -/
@[simp, grind =]
theorem coe_toWeakHom (f : Hom A B) (x : M) : f.toWeakHom x = f x := by rfl

/-- Coercion agrees with `toLinearMap`. -/
theorem coe_toLinearMap (f : Hom A B) (x : M) : f.toLinearMap x = f x := by rfl

/-- A morphism preserves zero. -/
@[simp]
theorem map_zero (f : Hom A B) : f 0 = 0 := f.toLinearMap.map_zero

/-- Preservation of the $n$-ary bracket. -/
@[simp, grind =]
theorem map_bracket (f : Hom A B) (x : Fin n → M) :
    f (A.bracket x) = B.bracket (fun k ↦ f (x k)) := f.map_bracket' x

/-- Intertwining with the twisting maps. -/
@[simp, grind =]
theorem map_twist (f : Hom A B) (i : Fin (n - 1)) (x : M) :
    f (A.twists i x) = B.twists i (f x) := f.map_twist' i x

/-- Identity morphism. -/
def id (A : SkewNAryHomAlgebra R M n) : Hom A A where
  toLinearMap := LinearMap.id
  map_bracket' _ := rfl
  map_twist' _ _ := rfl

/-- Composition of morphisms. -/
def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket' x := by simp [LinearMap.comp_apply]
  map_twist' i x := by simp [LinearMap.comp_apply]

/-- Evaluation of `Hom.id`. -/
@[simp, grind =]
theorem id_apply (A : SkewNAryHomAlgebra R M n) (x : M) : Hom.id A x = x := by rfl

/-- Evaluation of `Hom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : Hom B C) (f : Hom A B) (x : M) : (g.comp f) x = g (f x) := by rfl

/-- A surjective morphism of skew-symmetric $n$-ary Hom-algebras transfers multiplicativity from
its domain to its codomain. -/
theorem isMultiplicative_of_surjective (f : Hom A B) (hsurj : Function.Surjective f)
    (hA : A.IsMultiplicative) : B.IsMultiplicative := by
  rw [isMultiplicative_def] at hA ⊢
  refine ⟨fun i j ↦ LinearMap.ext fun y ↦ ?_, fun i y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [← f.map_twist i x, hA.1 i j, f.map_twist j x]
  · choose x hx using fun k ↦ hsurj (y k)
    have hy : y = fun k ↦ f (x k) := funext fun k ↦ (hx k).symm
    rw [hy, ← f.map_bracket x, ← f.map_twist i, hA.2 i x, f.map_bracket]
    congr 1
    funext k
    exact f.map_twist i (x k)

end Hom

/-- An *isomorphism (equivalence)* of skew-symmetric $n$-ary Hom-algebras is an `R`-linear
equivalence preserving the $n$-ary bracket and intertwining all twisting maps. -/
@[ext]
structure Equiv {n : ℕ} (A : SkewNAryHomAlgebra R M n) (B : SkewNAryHomAlgebra R N n) where
  /-- The underlying `R`-linear equivalence. -/
  toLinearEquiv : M ≃ₗ[R] N
  /-- Preservation of the $n$-ary bracket. -/
  map_bracket' : ∀ x : Fin n → M,
    toLinearEquiv (A.bracket x) = B.bracket (fun k ↦ toLinearEquiv (x k))
  /-- Intertwining with all twisting maps. -/
  map_twist' : ∀ (i : Fin (n - 1)) (x : M),
    toLinearEquiv (A.twists i x) = B.twists i (toLinearEquiv x)

namespace Equiv

variable {n : ℕ} {A : SkewNAryHomAlgebra R M n} {B : SkewNAryHomAlgebra R N n}
  {C : SkewNAryHomAlgebra R P n}

/-- Coercion of an equivalence to a function `M → N`. -/
instance instFunLike : FunLike (Equiv A B) M N where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂
    congr
    exact DFunLike.coe_injective h

/-- Coercion agrees with `toLinearEquiv`. -/
@[simp, grind =]
theorem coe_toLinearEquiv (e : Equiv A B) (x : M) : e.toLinearEquiv x = e x := by rfl

/-- An equivalence preserves zero. -/
@[simp]
theorem map_zero (e : Equiv A B) : e 0 = 0 := e.toLinearEquiv.map_zero

/-- Preservation of the bracket under an equivalence. -/
@[simp, grind =]
theorem map_bracket (e : Equiv A B) (x : Fin n → M) :
    e (A.bracket x) = B.bracket (fun k ↦ e (x k)) := e.map_bracket' x

/-- Intertwining of the twisting maps under an equivalence. -/
@[simp, grind =]
theorem map_twist (e : Equiv A B) (i : Fin (n - 1)) (x : M) :
    e (A.twists i x) = B.twists i (e x) := e.map_twist' i x

/-- Underlying morphism of an equivalence. -/
def toHom (e : Equiv A B) : Hom A B where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_bracket' := e.map_bracket'
  map_twist' := e.map_twist'

/-- Coercion agrees with `toHom`. -/
@[simp, grind =]
theorem coe_toHom (e : Equiv A B) (x : M) : e.toHom x = e x := by rfl

/-- Underlying linear map of `e.toHom`. -/
@[simp]
theorem toHom_toLinearMap (e : Equiv A B) : e.toHom.toLinearMap = e.toLinearEquiv.toLinearMap :=
  by rfl

/-- Reflexivity of Hom-algebra equivalence. -/
def refl (A : SkewNAryHomAlgebra R M n) : Equiv A A where
  toLinearEquiv := LinearEquiv.refl R M
  map_bracket' _ := rfl
  map_twist' _ _ := rfl

/-- Inverse of a Hom-algebra equivalence. -/
def symm (e : Equiv A B) : Equiv B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' y := e.toLinearEquiv.injective (by
    rw [LinearEquiv.apply_symm_apply, e.map_bracket']
    congr 1
    funext k
    exact (e.toLinearEquiv.apply_symm_apply (y k)).symm)
  map_twist' i y := e.toLinearEquiv.injective (by
    rw [LinearEquiv.apply_symm_apply, e.map_twist', LinearEquiv.apply_symm_apply])

/-- Composition (transitivity) of Hom-algebra equivalences. -/
def trans (e₁ : Equiv A B) (e₂ : Equiv B C) : Equiv A C where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' x := by simp [LinearEquiv.trans_apply]
  map_twist' i x := by simp [LinearEquiv.trans_apply]

/-- Evaluation of `e.symm (e x)`. -/
@[simp, grind =]
theorem symm_apply_apply (e : Equiv A B) (x : M) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Evaluation of `e (e.symm y)`. -/
@[simp, grind =]
theorem apply_symm_apply (e : Equiv A B) (y : N) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Evaluation of `Equiv.refl`. -/
@[simp, grind =]
theorem refl_apply (A : SkewNAryHomAlgebra R M n) (x : M) : Equiv.refl A x = x := by rfl

/-- Evaluation of `Equiv.trans`. -/
@[simp, grind =]
theorem trans_apply (e₁ : Equiv A B) (e₂ : Equiv B C) (x : M) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Isomorphic skew-symmetric $n$-ary Hom-algebras have equivalent multiplicativity. -/
theorem isMultiplicative_iff (e : Equiv A B) : A.IsMultiplicative ↔ B.IsMultiplicative :=
  ⟨e.toHom.isMultiplicative_of_surjective e.toLinearEquiv.surjective,
    e.symm.toHom.isMultiplicative_of_surjective e.symm.toLinearEquiv.surjective⟩

/-- Isomorphic skew-symmetric $n$-ary Hom-algebras have equivalent abelianness. -/
theorem isAbelian_iff (e : Equiv A B) : A.IsAbelian ↔ B.IsAbelian := by
  simp only [SkewNAryHomAlgebra.isAbelian_iff]
  constructor
  · intro h y
    have h0 := h (fun k ↦ e.symm (y k))
    have h1 := congrArg e h0
    simp only [map_bracket, apply_symm_apply, map_zero] at h1
    exact h1
  · intro h x
    exact e.toLinearEquiv.injective (by
      rw [LinearEquiv.map_zero, coe_toLinearEquiv, map_bracket]
      exact h _)

end Equiv

/-! ### 4. Hom-Nambu-Filippov Identity and Yau Twisting -/

/-- The Hom-Nambu-Filippov defect map `H(x_1, ..., x_m; y_1, ..., y_{m+1})` of a skew-symmetric
`(m + 1)`-ary Hom-algebra. -/
def homNambuFilippovMap {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1))
    (x : Fin m → M) (y : Fin (m + 1) → M) : M :=
  A.bracket (Fin.snoc (fun i : Fin m ↦ A.twists i (x i)) (A.bracket y)) -
    ∑ k : Fin (m + 1),
      A.bracket (k.insertNth (A.bracket (Fin.snoc x (y k)))
        (fun j : Fin m ↦ A.twists j (y (k.succAbove j))))

/-- Definitional unfolding of `homNambuFilippovMap`. -/
theorem homNambuFilippovMap_def {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1))
    (x : Fin m → M) (y : Fin (m + 1) → M) :
    A.homNambuFilippovMap x y =
      A.bracket (Fin.snoc (fun i : Fin m ↦ A.twists i (x i)) (A.bracket y)) -
        ∑ k : Fin (m + 1),
          A.bracket (k.insertNth (A.bracket (Fin.snoc x (y k)))
            (fun j : Fin m ↦ A.twists j (y (k.succAbove j)))) := by rfl

/-- Predicate stating that a skew-symmetric $n$-ary Hom-algebra satisfies the Hom-Nambu-Filippov
identity (vacuously true for `n = 0`). -/
def IsHomNambuFilippov : {n : ℕ} → SkewNAryHomAlgebra R M n → Prop
  | 0, _ => True
  | _ + 1, A => ∀ x y, A.homNambuFilippovMap x y = 0

/-- Characterization of `IsHomNambuFilippov` in arity `m + 1`. -/
@[simp, grind =]
theorem isHomNambuFilippov_succ_iff {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1)) :
    A.IsHomNambuFilippov ↔ ∀ x y, A.homNambuFilippovMap x y = 0 := by rfl

/-- Equation form of the Hom-Nambu-Filippov identity in arity `m + 1`. -/
theorem isHomNambuFilippov_iff_eq {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1)) :
    A.IsHomNambuFilippov ↔
      ∀ (x : Fin m → M) (y : Fin (m + 1) → M),
        A.bracket (Fin.snoc (fun i : Fin m ↦ A.twists i (x i)) (A.bracket y)) =
          ∑ k : Fin (m + 1),
            A.bracket (k.insertNth (A.bracket (Fin.snoc x (y k)))
              (fun j : Fin m ↦ A.twists j (y (k.succAbove j)))) := by
  simp only [isHomNambuFilippov_succ_iff, homNambuFilippovMap_def, sub_eq_zero]

/-- Yau twisting of a skew-symmetric $n$-ary Hom-algebra along a linear map `β`: replaces the
bracket by `β ∘ bracket` and each twisting map `α_i` by `β ∘ α_i`. -/
def yauTwist {n : ℕ} (A : SkewNAryHomAlgebra R M n) (β : Module.End R M) :
    SkewNAryHomAlgebra R M n where
  bracket := β.compAlternatingMap A.bracket
  twists := fun i ↦ β.comp (A.twists i)

/-- Evaluation of the bracket of `yauTwist`. -/
@[simp, grind =]
theorem yauTwist_bracket {n : ℕ} (A : SkewNAryHomAlgebra R M n) (β : Module.End R M)
    (x : Fin n → M) : (A.yauTwist β).bracket x = β (A.bracket x) := by rfl

/-- Evaluation of the twisting maps of `yauTwist`. -/
@[simp, grind =]
theorem yauTwist_twists {n : ℕ} (A : SkewNAryHomAlgebra R M n) (β : Module.End R M)
    (i : Fin (n - 1)) (x : M) : (A.yauTwist β).twists i x = β (A.twists i x) := by rfl

/-- When `β` is a weak endomorphism of `A`, the Hom-Nambu-Filippov defect of `A.yauTwist β` equals
`β (β (A.homNambuFilippovMap x y))`. -/
theorem yauTwist_homNambuFilippovMap {m : ℕ} (A : SkewNAryHomAlgebra R M (m + 1))
    (β : WeakHom A A) (x : Fin m → M) (y : Fin (m + 1) → M) :
    (A.yauTwist β.toLinearMap).homNambuFilippovMap x y =
      β (β (A.homNambuFilippovMap x y)) := by
  simp only [homNambuFilippovMap_def, yauTwist_bracket, yauTwist_twists, WeakHom.coe_toLinearMap,
    WeakHom.map_sub]
  have hsum : ∀ (f : Fin (m + 1) → M), β (∑ k, f k) = ∑ k, β (f k) := fun f ↦
    map_sum β.toLinearMap f Finset.univ
  rw [hsum, hsum]
  congr 1
  · have h1 :
      Fin.snoc (α := fun _ ↦ M) (fun i : Fin m ↦ β (A.twists i (x i))) (β (A.bracket y)) =
        fun k ↦ β (Fin.snoc (α := fun _ ↦ M) (fun i : Fin m ↦ A.twists i (x i)) (A.bracket y) k) :=
      by
        funext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
    rw [h1, ← β.map_bracket]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 :
      k.insertNth (α := fun _ ↦ M) (β (A.bracket (Fin.snoc x (y k))))
          (fun j : Fin m ↦ β (A.twists j (y (k.succAbove j)))) =
        fun r ↦ β (k.insertNth (α := fun _ ↦ M) (A.bracket (Fin.snoc x (y k)))
          (fun j : Fin m ↦ A.twists j (y (k.succAbove j))) r) := by
      funext r
      refine Fin.succAboveCases k ?_ (fun j ↦ ?_) r <;> simp
    rw [h2, ← β.map_bracket]

/-- Yau twisting preserves the Hom-Nambu-Filippov identity for any weak endomorphism `β`. -/
theorem isHomNambuFilippov_yauTwist {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (hA : A.IsHomNambuFilippov) (β : WeakHom A A) :
    (A.yauTwist β.toLinearMap).IsHomNambuFilippov := by
  cases n with
  | zero => trivial
  | succ m =>
    intro x y
    rw [A.yauTwist_homNambuFilippovMap β x y, hA x y, WeakHom.map_zero, WeakHom.map_zero]

/-- If `A` is multiplicative and `β` is a weak endomorphism commuting with every twisting map of
`A`, then `A.yauTwist β` is multiplicative. -/
theorem isMultiplicative_yauTwist {n : ℕ} (A : SkewNAryHomAlgebra R M n)
    (hA : A.IsMultiplicative) (β : WeakHom A A)
    (hcomm : ∀ (i : Fin (n - 1)) (x : M), β (A.twists i x) = A.twists i (β x)) :
    (A.yauTwist β.toLinearMap).IsMultiplicative := by
  rw [isMultiplicative_def] at hA ⊢
  refine ⟨fun i j ↦ LinearMap.ext fun x ↦ ?_, fun i x ↦ ?_⟩
  · simp only [yauTwist_twists, hA.1 i j]
  · simp only [yauTwist_twists, yauTwist_bracket, WeakHom.coe_toLinearMap]
    rw [← hcomm i (A.bracket x), hA.2 i x, β.map_bracket]

end SkewNAryHomAlgebra

/-! ### 5. $n$-Hom-Lie Algebras and Canonical Bridges -/

/-- An *$n$-Hom-Lie algebra* over a commutative ring `R` is a skew-symmetric $n$-ary Hom-algebra
satisfying the Hom-Nambu-Filippov identity. -/
@[ext]
structure NHomLieAlgebra (R : Type u) (M : Type v) (n : ℕ) [CommRing R] [AddCommGroup M]
    [Module R M] extends SkewNAryHomAlgebra R M n where
  /-- The Hom-Nambu-Filippov identity. -/
  isHomNambuFilippov' : toSkewNAryHomAlgebra.IsHomNambuFilippov

namespace NHomLieAlgebra

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- The Hom-Nambu-Filippov identity holds for every `NHomLieAlgebra`. -/
theorem isHomNambuFilippov {n : ℕ} (A : NHomLieAlgebra R M n) :
    A.toSkewNAryHomAlgebra.IsHomNambuFilippov :=
  A.isHomNambuFilippov'

/-- An $n$-Lie algebra is an $n$-Hom-Lie algebra whose twisting maps are all `LinearMap.id`. -/
def ofNLie {n : ℕ} (b : M [⋀^Fin n]→ₗ[R] M)
    (h : (SkewNAryHomAlgebra.constTwist b LinearMap.id).IsHomNambuFilippov) :
    NHomLieAlgebra R M n where
  toSkewNAryHomAlgebra := SkewNAryHomAlgebra.constTwist b LinearMap.id
  isHomNambuFilippov' := h

/-- Underlying skew-symmetric algebra of `ofNLie`. -/
@[simp, grind =]
theorem ofNLie_toSkew {n : ℕ} (b : M [⋀^Fin n]→ₗ[R] M)
    (h : (SkewNAryHomAlgebra.constTwist b LinearMap.id).IsHomNambuFilippov) :
    (ofNLie b h).toSkewNAryHomAlgebra = SkewNAryHomAlgebra.constTwist b LinearMap.id := by rfl

/-- The abelian (zero-bracket) $n$-Hom-Lie algebra with arbitrary twisting maps `α`. -/
def zero (n : ℕ) (α : Fin (n - 1) → Module.End R M) : NHomLieAlgebra R M n where
  bracket := 0
  twists := α
  isHomNambuFilippov' := by
    cases n with
    | zero => trivial
    | succ m =>
      intro x y
      simp [SkewNAryHomAlgebra.homNambuFilippovMap_def]

/-- Bracket of `NHomLieAlgebra.zero`. -/
@[simp, grind =]
theorem zero_bracket (n : ℕ) (α : Fin (n - 1) → Module.End R M) :
    (zero n α).bracket = 0 := by rfl

/-- Twisting maps of `NHomLieAlgebra.zero`. -/
@[simp, grind =]
theorem zero_twists (n : ℕ) (α : Fin (n - 1) → Module.End R M) :
    (zero n α).twists = α := by rfl

/-- Yau twisting of an $n$-Hom-Lie algebra along a weak endomorphism `β` yields an $n$-Hom-Lie
algebra. -/
def yauTwist {n : ℕ} (A : NHomLieAlgebra R M n)
    (β : SkewNAryHomAlgebra.WeakHom A.toSkewNAryHomAlgebra A.toSkewNAryHomAlgebra) :
    NHomLieAlgebra R M n where
  toSkewNAryHomAlgebra := A.toSkewNAryHomAlgebra.yauTwist β.toLinearMap
  isHomNambuFilippov' :=
    A.toSkewNAryHomAlgebra.isHomNambuFilippov_yauTwist A.isHomNambuFilippov β

/-- Underlying skew-symmetric algebra of `NHomLieAlgebra.yauTwist`. -/
@[simp, grind =]
theorem yauTwist_toSkew {n : ℕ} (A : NHomLieAlgebra R M n)
    (β : SkewNAryHomAlgebra.WeakHom A.toSkewNAryHomAlgebra A.toSkewNAryHomAlgebra) :
    (A.yauTwist β).toSkewNAryHomAlgebra =
      A.toSkewNAryHomAlgebra.yauTwist β.toLinearMap := by rfl

/-- Twisting an $n$-Lie algebra along a weak endomorphism `β` yields a multiplicative $n$-Hom-Lie
algebra with twisting map `β`. -/
theorem ofNLie_yauTwist_isMultiplicative {n : ℕ} (b : M [⋀^Fin n]→ₗ[R] M)
    (h : (SkewNAryHomAlgebra.constTwist b LinearMap.id).IsHomNambuFilippov)
    (β : SkewNAryHomAlgebra.WeakHom (ofNLie b h).toSkewNAryHomAlgebra
      (ofNLie b h).toSkewNAryHomAlgebra) :
    ((ofNLie b h).yauTwist β).toSkewNAryHomAlgebra.IsMultiplicative :=
  (ofNLie b h).toSkewNAryHomAlgebra.isMultiplicative_yauTwist
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ β (fun _ _ ↦ rfl)

open PaperLib in
/-- Every Filippov $3$-Lie algebra (`PaperLib.IsLie3Algebra R M`) gives a $3$-Hom-Lie algebra with
identity twisting maps. -/
def ofLie3 [TernaryBracket M] [IsLie3Algebra R M] : NHomLieAlgebra R M 3 :=
  ofNLie (Lie3Algebra.alternatingMap R M) fun x y ↦ by
    rw [SkewNAryHomAlgebra.homNambuFilippovMap_def, sub_eq_zero]
    simp only [SkewNAryHomAlgebra.constTwist_bracket, SkewNAryHomAlgebra.constTwist_twists,
      LinearMap.id_apply]
    change (Lie3Algebra.alternatingMap R M) _ = ∑ k : Fin 3, _
    rw [Fin.sum_univ_three]
    have h3 : ∀ v : Fin 3 → M,
        Lie3Algebra.alternatingMap R M v = TernaryBracket.lie3 (v 0) (v 1) (v 2) :=
      fun v ↦ Lie3Algebra.alternatingMap_apply v
    rw [h3, h3, h3, h3, h3, h3, h3, h3]
    change TernaryBracket.lie3 (x 0) (x 1) (TernaryBracket.lie3 (y 0) (y 1) (y 2)) =
      TernaryBracket.lie3 (TernaryBracket.lie3 (x 0) (x 1) (y 0)) (y 1) (y 2) +
        TernaryBracket.lie3 (y 0) (TernaryBracket.lie3 (x 0) (x 1) (y 1)) (y 2) +
        TernaryBracket.lie3 (y 0) (y 1) (TernaryBracket.lie3 (x 0) (x 1) (y 2))
    have hcyc : ∀ a b c : M, TernaryBracket.lie3 a b c = TernaryBracket.lie3 c a b :=
      fun a b c ↦ lie3_cyclic c a b
    rw [hcyc (x 0) (x 1), hcyc (x 0) (x 1), hcyc (x 0) (x 1), hcyc (x 0) (x 1)]
    exact filippov_lie3 (y 0) (y 1) (y 2) (x 0) (x 1)

/-- Every binary `NonMultHomLieAlgebra` gives a `2`-Hom-Lie algebra. -/
def ofNonMultHomLie (L : NonMultHomLieAlgebra R M) : NHomLieAlgebra R M 2 where
  bracket :=
    AlternatingMap.mk
      { toFun := fun v ↦ L.bracket (v 0) (v 1)
        map_update_add' := fun v i a b ↦ by fin_cases i <;> simp
        map_update_smul' := fun v i c a ↦ by fin_cases i <;> simp }
      (fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change L.bracket (v 0) (v 1) = 0
          have hv' : v 0 = v 1 := hv
          rw [hv', L.bracket_self]
        · change L.bracket (v 0) (v 1) = 0
          have hv' : v 1 = v 0 := hv
          rw [hv', L.bracket_self]
        · exact absurd rfl hij)
  twists := fun _ ↦ L.twist
  isHomNambuFilippov' := fun x y ↦ by
    rw [SkewNAryHomAlgebra.homNambuFilippovMap_def, sub_eq_zero]
    change _ = ∑ k : Fin 2, _
    rw [Fin.sum_univ_two]
    exact L.homJacobi_derivation (x 0) (y 0) (y 1)

/-- Morphism of $n$-Hom-Lie algebras. -/
abbrev Hom {n : ℕ} (A : NHomLieAlgebra R M n) (B : NHomLieAlgebra R N n) :=
  SkewNAryHomAlgebra.Hom A.toSkewNAryHomAlgebra B.toSkewNAryHomAlgebra

/-- Equivalence (isomorphism) of $n$-Hom-Lie algebras. -/
abbrev Equiv {n : ℕ} (A : NHomLieAlgebra R M n) (B : NHomLieAlgebra R N n) :=
  SkewNAryHomAlgebra.Equiv A.toSkewNAryHomAlgebra B.toSkewNAryHomAlgebra

end NHomLieAlgebra

end NAryHomAlgebra

end HomAlgebra
