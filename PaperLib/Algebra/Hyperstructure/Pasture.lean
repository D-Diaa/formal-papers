/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Pastures, Morphisms of Pastures, and the Category of Pastures

Under standard Lean axioms, this module develops Baker and Lorscheid's theory of pastures
(multiplicative commutative groups with zero equipped with a zero-fixing involution and a
symmetric, multiplicatively invariant ternary nullset):

1. **Pastures (`PaperLib.Hyperstructure.Pasture`)**: typeclass packaging `CommGroupWithZero P`
   and `InvolutiveNeg P` (exposed via scoped priority-100 instances in `PaperLib.Hyperstructure`)
   with `neg_zero : -(0 : P) = 0`, a ternary nullset `nullset : Set (P × P × P)`, permutation
   invariance (`nullset_swap_fst_snd`, `nullset_swap_snd_thd`), multiplicative scaling invariance
   (`nullset_mul`), and the zero-summand characterization (`nullset_zero_iff`). Derived sign laws
   (`neg_one_mul`, `mul_neg_one`, `neg_mul`, `mul_neg`, `neg_mul_neg`, `neg_inv`, `neg_eq_zero`,
   `neg_ne_zero`, `neg_one_ne_zero`) and full `S₃`-permutation closure of `nullset`.
2. **Morphisms of pastures (`PaperLib.Hyperstructure.PastureHom`)**: bundled multiplicative maps
   preserving `0`, `1`, negation, and `nullset`, equipped with `FunLike`,
   `MonoidWithZeroHomClass`, identity, composition, and `@[ext]`.
3. **The category of pastures (`PaperLib.Hyperstructure.PastureCat`)**: bundled category
   `PastureCat.{u}` with `Category`, `ConcreteCategory`, `CoeSort`, `PastureCat.of`,
   `PastureCat.ofHom`, and `PastureCat.ext`.
4. **Canonical examples**:
   - Every `Field` induces a pasture via `PaperLib.Hyperstructure.Pasture.ofField`.
   - Every `KrasnerHyperfield` induces a pasture via
     `PaperLib.Hyperstructure.Pasture.ofKrasnerHyperfield`.
   - The regular partial field `𝔽₁^± = {0, 1, -1}` (`PaperLib.Hyperstructure.Pasture.F1Pm`)
     with `1 ≠ -1` and minimal nullset, and the Krasner two-element pasture `𝕂 = {0, 1}`
     (`PaperLib.Hyperstructure.Pasture.KrasnerTwo`) with `-1 = 1` and full nonzero nullset.

## Main definitions

- `PaperLib.Hyperstructure.Pasture`: typeclass for Baker--Lorscheid pastures.
- `PaperLib.Hyperstructure.PastureHom`: bundled morphisms of pastures (`P₁ →ₚ P₂`).
- `PaperLib.Hyperstructure.PastureHom.ofNullset`: constructor for pasture morphisms from
  multiplicativity and nullset preservation (deriving negation preservation automatically).
- `PaperLib.Hyperstructure.PastureCat`: the bundled concrete category of pastures.
- `PaperLib.Hyperstructure.Pasture.ofField`,
  `PaperLib.Hyperstructure.Pasture.ofKrasnerHyperfield`: canonical pastures associated to fields
  and Krasner hyperfields.
- `PaperLib.Hyperstructure.Pasture.F1Pm`, `PaperLib.Hyperstructure.Pasture.KrasnerTwo`:
  canonical finite pastures, with canonical morphisms `F1Pm.toPasture` and
  `KrasnerTwo.fromPasture`.

## Main results

- `PaperLib.Hyperstructure.Pasture.nullset_perm_all`,
  `PaperLib.Hyperstructure.Pasture.neg_one_mul`, `PaperLib.Hyperstructure.Pasture.neg_mul`,
  `PaperLib.Hyperstructure.Pasture.mul_neg`, `PaperLib.Hyperstructure.Pasture.neg_inv`,
  `PaperLib.Hyperstructure.Pasture.neg_eq_zero`: `S₃`-symmetry of the nullset and multiplicative
  sign laws.
- `PaperLib.Hyperstructure.Pasture.F1Pm.hom_unique`,
  `PaperLib.Hyperstructure.Pasture.KrasnerTwo.hom_unique`: universal initial and terminal
  properties of `𝔽₁^±` and `𝕂`.

## Notation and scoped instances

- `P₁ →ₚ P₂` (`scoped` in `PaperLib.Hyperstructure`): bundled pasture morphisms
  `PaperLib.Hyperstructure.PastureHom P₁ P₂`.
- `PaperLib.Hyperstructure.instCommGroupWithZeroOfPasture`,
  `PaperLib.Hyperstructure.instInvolutiveNegOfPasture` (`scoped`, `priority := 100`):
  underlying `CommGroupWithZero P` and `InvolutiveNeg P` instances for `[Pasture P]`.

## References

- M. Baker and O. Lorscheid, *The moduli space of matroids*, Adv. Math. **390** (2021),
  107883, doi:10.1016/j.aim.2021.107883.
- M. Baker and N. Bowler, *Matroids over partial hyperstructures*, Adv. Math. **343** (2018),
  821--863, doi:10.1016/j.aim.2018.12.004.
- M. Baker and O. Lorscheid, *Foundations of Matroids, Part 1: Matroids without Large Uniform
  Minors*, Mem. Amer. Math. Soc. **305** (2025), no. 1536, doi:10.1090/memo/1536.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  doi:10.1007/978-1-4757-3714-1.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  doi:10.1007/978-1-4612-9839-7.

## Tags

pasture, hyperstructure, hyperfield, partial field, category
-/

public section

universe u v

namespace PaperLib

namespace Hyperstructure

open CategoryTheory

/-! ### Section 1: Pastures and Basic Calculus -/

/-- A Baker--Lorscheid pasture: a commutative group with zero `P` equipped with a zero-fixing
involution `x ↦ -x` and a ternary nullset `nullset ⊆ P × P × P` invariant under permutations
and scalar multiplication, such that `(a, b, 0) ∈ nullset ↔ a = -b`. -/
class Pasture (P : Type u) where
  /-- Underlying `CommGroupWithZero` structure. -/
  toCommGroupWithZero : CommGroupWithZero P := by infer_instance
  /-- Underlying `InvolutiveNeg` structure. -/
  toInvolutiveNeg : InvolutiveNeg P := by infer_instance
  /-- The involution fixes zero: `-0 = 0`. -/
  neg_zero : @Neg.neg P toInvolutiveNeg.toNeg (@Zero.zero P toCommGroupWithZero.toZero) =
    @Zero.zero P toCommGroupWithZero.toZero
  /-- The ternary nullset `N_P ⊆ P³`; `(a, b, c) ∈ nullset` represents `a + b + c = 0`. -/
  nullset : Set (P × P × P)
  /-- Invariance of `nullset` under swapping the first two coordinates. -/
  nullset_swap_fst_snd : ∀ {a b c : P}, (a, b, c) ∈ nullset → (b, a, c) ∈ nullset
  /-- Invariance of `nullset` under swapping the last two coordinates. -/
  nullset_swap_snd_thd : ∀ {a b c : P}, (a, b, c) ∈ nullset → (a, c, b) ∈ nullset
  /-- Invariance of `nullset` under scalar multiplication. -/
  nullset_mul : ∀ (d : P) {a b c : P}, (a, b, c) ∈ nullset →
    (@HMul.hMul P P P (@instHMul P toCommGroupWithZero.toMul) d a,
      @HMul.hMul P P P (@instHMul P toCommGroupWithZero.toMul) d b,
      @HMul.hMul P P P (@instHMul P toCommGroupWithZero.toMul) d c) ∈ nullset
  /-- Zero-summand axiom: `a + b + 0 = 0 ↔ a = -b`. -/
  nullset_zero_iff : ∀ a b : P,
    (a, b, @Zero.zero P toCommGroupWithZero.toZero) ∈ nullset ↔
      a = @Neg.neg P toInvolutiveNeg.toNeg b

/-- Underlying `CommGroupWithZero` structure of a pasture (scoped to `PaperLib.Hyperstructure`). -/
scoped instance (priority := 100) instCommGroupWithZeroOfPasture
    {P : Type u} [h : Pasture P] : CommGroupWithZero P :=
  h.toCommGroupWithZero

/-- Underlying `InvolutiveNeg` structure of a pasture (scoped to `PaperLib.Hyperstructure`). -/
scoped instance (priority := 100) instInvolutiveNegOfPasture
    {P : Type u} [h : Pasture P] : InvolutiveNeg P :=
  h.toInvolutiveNeg

namespace Pasture

variable {P : Type u} [Pasture P]

/-- The involution of a pasture fixes zero. -/
@[simp] lemma neg_zero' : -(0 : P) = 0 := Pasture.neg_zero

/-- Swapping the first and third coordinates preserves `nullset`. -/
lemma nullset_swap_fst_thd {a b c : P} (h : (a, b, c) ∈ Pasture.nullset) :
    (c, b, a) ∈ Pasture.nullset :=
  nullset_swap_fst_snd (nullset_swap_snd_thd (nullset_swap_fst_snd h))

/-- Cyclically permuting `(a, b, c) ↦ (b, c, a)` preserves `nullset`. -/
lemma nullset_cycle_left {a b c : P} (h : (a, b, c) ∈ Pasture.nullset) :
    (b, c, a) ∈ Pasture.nullset :=
  nullset_swap_snd_thd (nullset_swap_fst_snd h)

/-- Cyclically permuting `(a, b, c) ↦ (c, a, b)` preserves `nullset`. -/
lemma nullset_cycle_right {a b c : P} (h : (a, b, c) ∈ Pasture.nullset) :
    (c, a, b) ∈ Pasture.nullset :=
  nullset_swap_fst_snd (nullset_swap_snd_thd h)

/-- Full `S₃`-permutation closure of `nullset`. -/
lemma nullset_perm_all {a b c : P} (h : (a, b, c) ∈ Pasture.nullset) :
    (b, a, c) ∈ Pasture.nullset ∧ (a, c, b) ∈ Pasture.nullset ∧
    (c, b, a) ∈ Pasture.nullset ∧ (b, c, a) ∈ Pasture.nullset ∧
    (c, a, b) ∈ Pasture.nullset :=
  ⟨nullset_swap_fst_snd h, nullset_swap_snd_thd h, nullset_swap_fst_thd h,
    nullset_cycle_left h, nullset_cycle_right h⟩

/-- `(0, 0, 0)` always lies in the nullset of a pasture. -/
@[simp] lemma zero_zero_zero_mem_nullset : ((0 : P), 0, 0) ∈ Pasture.nullset :=
  (nullset_zero_iff 0 0).mpr neg_zero'.symm

/-- `a + (-a) + 0 = 0` holds in every pasture. -/
lemma self_neg_zero_mem_nullset (a : P) : (a, -a, 0) ∈ Pasture.nullset :=
  (nullset_zero_iff a (-a)).mpr (neg_neg a).symm

/-- `(-a) + a + 0 = 0` holds in every pasture. -/
lemma neg_self_zero_mem_nullset (a : P) : (-a, a, 0) ∈ Pasture.nullset :=
  (nullset_zero_iff (-a) a).mpr rfl

/-- Zero-summand characterization in the second coordinate: `(a, 0, b) ∈ nullset ↔ a = -b`. -/
lemma nullset_zero_snd_iff (a b : P) : (a, 0, b) ∈ Pasture.nullset ↔ a = -b :=
  ⟨fun h ↦ (nullset_zero_iff a b).mp (nullset_swap_snd_thd h),
    fun h ↦ nullset_swap_snd_thd ((nullset_zero_iff a b).mpr h)⟩

/-- Zero-summand characterization in the first coordinate: `(0, a, b) ∈ nullset ↔ a = -b`. -/
lemma nullset_zero_fst_iff (a b : P) : (0, a, b) ∈ Pasture.nullset ↔ a = -b :=
  ⟨fun h ↦ (nullset_zero_iff a b).mp (nullset_cycle_left h),
    fun h ↦ nullset_cycle_right ((nullset_zero_iff a b).mpr h)⟩

/-- Left multiplication by `-1` equals negation in any pasture. -/
lemma neg_one_mul (a : P) : (-1 : P) * a = -a := by
  have h1 : ((-1 : P), 1, 0) ∈ Pasture.nullset := neg_self_zero_mem_nullset 1
  have h2 : (a * (-1 : P), a * 1, a * 0) ∈ Pasture.nullset := nullset_mul a h1
  rw [mul_one, mul_zero, mul_comm] at h2
  exact (nullset_zero_iff ((-1 : P) * a) a).mp h2

/-- Right multiplication by `-1` equals negation in any pasture. -/
lemma mul_neg_one (a : P) : a * (-1 : P) = -a := by
  rw [mul_comm, neg_one_mul]

/-- Negation pulls out of the left factor of a product. -/
@[simp] lemma neg_mul (a b : P) : (-a) * b = -(a * b) := by
  rw [← neg_one_mul a, mul_assoc, neg_one_mul]

/-- Negation pulls out of the right factor of a product. -/
@[simp] lemma mul_neg (a b : P) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

/-- Product of two negated elements equals the original product. -/
lemma neg_mul_neg (a b : P) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

/-- `(-1) * (-1) = 1` in every pasture. -/
lemma neg_one_mul_neg_one : (-1 : P) * (-1 : P) = 1 := by
  rw [neg_mul_neg, one_mul]

/-- `-a = 0 ↔ a = 0` in every pasture. -/
@[simp] lemma neg_eq_zero {a : P} : -a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by have := congrArg (- ·) h; rwa [neg_neg, neg_zero'] at this,
    fun h ↦ by rw [h, neg_zero']⟩

/-- `-a ≠ 0 ↔ a ≠ 0` in every pasture. -/
lemma neg_ne_zero {a : P} : -a ≠ 0 ↔ a ≠ 0 :=
  not_congr neg_eq_zero

/-- `-1 ≠ 0` in every pasture. -/
lemma neg_one_ne_zero : (-1 : P) ≠ 0 :=
  neg_ne_zero.mpr one_ne_zero

/-- `(-1)⁻¹ = -1` in every pasture. -/
lemma neg_one_inv : (-1 : P)⁻¹ = -1 :=
  inv_eq_of_mul_eq_one_right neg_one_mul_neg_one

/-- Inversion commutes with negation in every pasture. -/
@[simp] lemma neg_inv (a : P) : (-a)⁻¹ = -(a⁻¹) := by
  by_cases ha : a = 0
  · simp [ha, neg_zero']
  · rw [← neg_one_mul a, mul_inv, neg_one_inv, neg_one_mul]

/-- Right scalar multiplication also preserves the nullset. -/
lemma nullset_mul_right {a b c : P} (d : P) (h : (a, b, c) ∈ Pasture.nullset) :
    (a * d, b * d, c * d) ∈ Pasture.nullset := by
  simpa only [mul_comm] using nullset_mul d h

/-- Negating all three coordinates preserves the nullset. -/
lemma nullset_neg {a b c : P} (h : (a, b, c) ∈ Pasture.nullset) :
    (-a, -b, -c) ∈ Pasture.nullset := by
  simpa only [neg_one_mul] using nullset_mul (-1 : P) h

/-- A pasture satisfies `(-1 : P) ^ 2 = 1`. -/
lemma neg_one_sq : (-1 : P) ^ 2 = 1 := by
  rw [sq, neg_one_mul_neg_one]

/-- Every pasture has `HasDistribNeg`. -/
@[expose, instance_reducible] def toHasDistribNeg : HasDistribNeg P where
  neg_mul := neg_mul
  mul_neg := mul_neg

end Pasture

/-! ### Section 2: Morphisms of Pastures -/

/-- A morphism of pastures `f : P₁ →ₚ P₂` is a multiplicative map preserving `0`, `1`,
negation, and the ternary nullset. -/
structure PastureHom (P₁ : Type u) (P₂ : Type v) [Pasture P₁] [Pasture P₂] extends
    MonoidWithZeroHom P₁ P₂ where
  /-- Preservation of the involution `f (-a) = - f a`. -/
  map_neg' : ∀ a : P₁, toFun (-a) = -(toFun a)
  /-- Preservation of the ternary nullset. -/
  map_nullset' : ∀ {a b c : P₁},
    (a, b, c) ∈ Pasture.nullset → (toFun a, toFun b, toFun c) ∈ Pasture.nullset

/-- Scoped notation `P₁ →ₚ P₂` for morphisms of pastures. -/
scoped infixr:25 " →ₚ " => PastureHom

namespace PastureHom

variable {P₁ P₂ P₃ P₄ : Type*} [Pasture P₁] [Pasture P₂] [Pasture P₃] [Pasture P₄]

instance instFunLike : FunLike (P₁ →ₚ P₂) P₁ P₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f' _ _ =>
    cases g with | mk g' _ _ =>
    have : f' = g' := DFunLike.coe_injective h
    subst this; rfl

instance instMonoidWithZeroHomClass : MonoidWithZeroHomClass (P₁ →ₚ P₂) P₁ P₂ where
  map_zero f := f.map_zero'
  map_one f := f.map_one'
  map_mul f := f.map_mul'

/-- Two morphisms of pastures are equal if they agree pointwise. -/
@[ext] lemma ext {f g : P₁ →ₚ P₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a constructed `PastureHom`. -/
@[simp] lemma coe_mk (f : P₁ →*₀ P₂) (hn hnull) :
    ((⟨f, hn, hnull⟩ : P₁ →ₚ P₂) : P₁ → P₂) = f := rfl

/-- Evaluation of the underlying `MonoidWithZeroHom`. -/
@[simp] lemma toMonoidWithZeroHom_apply (f : P₁ →ₚ P₂) (x : P₁) :
    f.toMonoidWithZeroHom x = f x := rfl

/-- A morphism of pastures preserves zero. -/
@[simp] lemma map_zero (f : P₁ →ₚ P₂) : f 0 = 0 := f.map_zero'

/-- A morphism of pastures preserves one. -/
@[simp] lemma map_one (f : P₁ →ₚ P₂) : f 1 = 1 := f.map_one'

/-- A morphism of pastures preserves multiplication. -/
@[simp] lemma map_mul (f : P₁ →ₚ P₂) (a b : P₁) : f (a * b) = f a * f b := f.map_mul' a b

/-- A morphism of pastures preserves the involution. -/
@[simp] lemma map_neg (f : P₁ →ₚ P₂) (a : P₁) : f (-a) = -f a := f.map_neg' a

/-- A morphism of pastures preserves the nullset. -/
lemma map_nullset (f : P₁ →ₚ P₂) {a b c : P₁} (h : (a, b, c) ∈ Pasture.nullset) :
    (f a, f b, f c) ∈ Pasture.nullset := f.map_nullset' h

/-- A morphism of pastures preserves inverses (`0⁻¹ = 0` included). -/
lemma map_inv (f : P₁ →ₚ P₂) (a : P₁) : f a⁻¹ = (f a)⁻¹ :=
  map_inv₀ f a

/-- A morphism of pastures reflects zero: `f a = 0 ↔ a = 0`. -/
lemma map_eq_zero_iff (f : P₁ →ₚ P₂) {a : P₁} : f a = 0 ↔ a = 0 :=
  map_eq_zero f

/-- A morphism of pastures preserves nonzeroness: `f a ≠ 0 ↔ a ≠ 0`. -/
lemma map_ne_zero_iff (f : P₁ →ₚ P₂) {a : P₁} : f a ≠ 0 ↔ a ≠ 0 :=
  map_ne_zero f

/-- A morphism of pastures preserves `-1`. -/
lemma map_neg_one (f : P₁ →ₚ P₂) : f (-1) = -1 := by
  rw [map_neg, map_one]

/-- The identity morphism on a pasture. -/
@[expose] def id (P : Type u) [Pasture P] : P →ₚ P where
  toMonoidWithZeroHom := MonoidWithZeroHom.id P
  map_neg' _ := rfl
  map_nullset' h := h

/-- Applying the identity morphism of pastures. -/
@[simp] lemma id_apply (P : Type u) [Pasture P] (x : P) : id P x = x := rfl

/-- Composition of morphisms of pastures. -/
@[expose] def comp (g : P₂ →ₚ P₃) (f : P₁ →ₚ P₂) : P₁ →ₚ P₃ where
  toMonoidWithZeroHom := g.toMonoidWithZeroHom.comp f.toMonoidWithZeroHom
  map_neg' a := by
    change g (f (-a)) = -(g (f a))
    rw [f.map_neg, g.map_neg]
  map_nullset' h := g.map_nullset (f.map_nullset h)

/-- Applying a composition of pasture morphisms. -/
@[simp] lemma comp_apply (g : P₂ →ₚ P₃) (f : P₁ →ₚ P₂) (x : P₁) : g.comp f x = g (f x) := rfl

/-- Associativity of composition of pasture morphisms. -/
lemma comp_assoc (h : P₃ →ₚ P₄) (g : P₂ →ₚ P₃) (f : P₁ →ₚ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

/-- Left identity law for composition of pasture morphisms. -/
@[simp] lemma id_comp (f : P₁ →ₚ P₂) : (id P₂).comp f = f := by
  ext x; rfl

/-- Right identity law for composition of pasture morphisms. -/
@[simp] lemma comp_id (f : P₁ →ₚ P₂) : f.comp (id P₁) = f := by
  ext x; rfl

/-- Note: preservation of `-a` is automatic from preservation of `0`, `1`, `*`, and `nullset`,
so constructing a `PastureHom` only requires checking `MonoidWithZeroHom` and `nullset`. -/
@[expose] def ofNullset (f : P₁ →*₀ P₂)
    (hnull : ∀ {a b c : P₁}, (a, b, c) ∈ Pasture.nullset → (f a, f b, f c) ∈ Pasture.nullset) :
    P₁ →ₚ P₂ where
  toMonoidWithZeroHom := f
  map_neg' a := by
    have h : (f (-a), f a, 0) ∈ Pasture.nullset := by
      have h0 := hnull (Pasture.neg_self_zero_mem_nullset a)
      rwa [f.map_zero] at h0
    exact (Pasture.nullset_zero_iff (f (-a)) (f a)).mp h
  map_nullset' := hnull

/-- Evaluation of `PastureHom.ofNullset`. -/
@[simp] lemma ofNullset_apply (f : P₁ →*₀ P₂)
    (hnull : ∀ {a b c : P₁}, (a, b, c) ∈ Pasture.nullset → (f a, f b, f c) ∈ Pasture.nullset)
    (x : P₁) : ofNullset f hnull x = f x := rfl

end PastureHom

/-! ### Section 3: The Category of Pastures -/

/-- The bundled category of pastures and morphisms of pastures. -/
structure PastureCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The pasture structure on the carrier. -/
  [str : Pasture carrier]

attribute [instance] PastureCat.str

namespace PastureCat

instance instCoeSort : CoeSort PastureCat.{u} (Type u) :=
  ⟨PastureCat.carrier⟩

/-- Bundle a type carrying a `Pasture` instance as an object of `PastureCat`. -/
abbrev of (P : Type u) [Pasture P] : PastureCat.{u} := ⟨P⟩

/-- Bundled morphisms in `PastureCat`. -/
@[ext]
structure Hom (P Q : PastureCat.{u}) where
  /-- The underlying `PastureHom`. -/
  hom' : P →ₚ Q

instance instCategory : Category.{u, u + 1} PastureCat.{u} where
  Hom P Q := Hom P Q
  id P := ⟨PastureHom.id P⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance instConcreteCategory : ConcreteCategory.{u} PastureCat.{u} (· →ₚ ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `PastureHom` from a morphism in `PastureCat`. -/
abbrev Hom.hom {P Q : PastureCat.{u}} (f : Hom P Q) : P →ₚ Q :=
  ConcreteCategory.hom (C := PastureCat) f

/-- Lift a `PastureHom` to a morphism in `PastureCat`. -/
abbrev ofHom {P Q : Type u} [Pasture P] [Pasture Q] (f : P →ₚ Q) : of P ⟶ of Q :=
  ConcreteCategory.ofHom (C := PastureCat) f

/-- Pointwise extensionality for morphisms in `PastureCat`. -/
@[ext] lemma ext {P Q : PastureCat.{u}} {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Identity morphism acts as the identity function. -/
@[simp] lemma id_apply (P : PastureCat.{u}) (x : P) : (𝟙 P : P ⟶ P) x = x :=
  PastureHom.id_apply P x

/-- Composition of morphisms acts as function composition. -/
@[simp] lemma comp_apply {P Q R : PastureCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (x : P) :
    (f ≫ g) x = g (f x) :=
  PastureHom.comp_apply g.hom f.hom x

/-- Evaluation of `ofHom` as a function. -/
@[simp] lemma ofHom_apply {P Q : Type u} [Pasture P] [Pasture Q] (f : P →ₚ Q) (x : P) :
    (ofHom f : of P ⟶ of Q) x = f x := rfl

/-- Underlying `PastureHom` of `ofHom f` is `f`. -/
@[simp] lemma hom_ofHom {P Q : Type u} [Pasture P] [Pasture Q] (f : P →ₚ Q) :
    (ofHom f).hom = f := rfl

/-- Underlying `PastureHom` of `𝟙 P` is `PastureHom.id P`. -/
@[simp] lemma hom_id (P : PastureCat.{u}) : (𝟙 P : P ⟶ P).hom = PastureHom.id P := rfl

/-- Underlying `PastureHom` of `f ≫ g` is `g.hom.comp f.hom`. -/
@[simp] lemma hom_comp {P Q R : PastureCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Underlying carrier of `of P` is `P`. -/
lemma coe_of (P : Type u) [Pasture P] : (of P : Type u) = P := rfl

end PastureCat

/-! ### Section 4: Canonical Examples and Witnesses -/

namespace Pasture

/-- Every field `K` carries a canonical pasture structure whose nullset is
`{(a, b, c) | a + b + c = 0}`. -/
@[expose, instance_reducible] def ofField (K : Type u) [Field K] : Pasture K where
  neg_zero := _root_.neg_zero
  nullset := {t | t.1 + t.2.1 + t.2.2 = 0}
  nullset_swap_fst_snd {a b c} h := by
    change b + a + c = 0; rw [add_comm b a]; exact h
  nullset_swap_snd_thd {a b c} h := by
    change a + c + b = 0; rw [add_assoc, add_comm c b, ← add_assoc]; exact h
  nullset_mul d {a b c} h := by
    change d * a + d * b + d * c = 0
    calc d * a + d * b + d * c = d * (a + b + c) := by rw [mul_add, mul_add]
      _ = d * 0 := by rw [show a + b + c = 0 from h]
      _ = 0 := mul_zero d
  nullset_zero_iff a b := by
    change a + b + 0 = 0 ↔ a = -b
    rw [add_zero, add_eq_zero_iff_eq_neg]

/-- Membership in the nullset of `Pasture.ofField K`. -/
@[simp] lemma mem_nullset_ofField {K : Type u} [Field K] (a b c : K) :
    let := ofField K
    (a, b, c) ∈ Pasture.nullset ↔ a + b + c = 0 := Iff.rfl

/-- Every Krasner hyperfield `K` carries a canonical pasture structure whose nullset is
`{(a, b, c) | -c ∈ hadd a b}`. -/
@[expose, instance_reducible] def ofKrasnerHyperfield (K : Type u) [KrasnerHyperfield K] :
    Pasture K where
  neg_zero := Polygroup.neg_zero
  nullset := {t | -t.2.2 ∈ HyperAdd.hadd t.1 t.2.1}
  nullset_swap_fst_snd {a b c} h := by
    change -c ∈ HyperAdd.hadd b a
    rwa [AddCanonicalHypergroup.hadd_comm]
  nullset_swap_snd_thd {a b c} h := by
    change -b ∈ HyperAdd.hadd a c
    have h1 : -c ∈ HyperAdd.hadd a b := h
    have h2 : a ∈ HyperAdd.hadd (-c) (-b) := (Polygroup.mem_hadd_rev h1).1
    have h3 : -b ∈ HyperAdd.hadd (-(-c)) a := (Polygroup.mem_hadd_rev h2).2
    rw [neg_neg, AddCanonicalHypergroup.hadd_comm] at h3
    exact h3
  nullset_mul d {a b c} h := by
    change -(d * c) ∈ HyperAdd.hadd (d * a) (d * b)
    rw [← NonUnitalKrasnerHyperring.mul_neg, ← NonUnitalKrasnerHyperring.mul_hadd]
    exact ⟨-c, h, rfl⟩
  nullset_zero_iff a b := by
    change -(0 : K) ∈ HyperAdd.hadd a b ↔ a = -b
    rw [Polygroup.neg_zero, Polygroup.zero_mem_hadd_iff_left]

/-- Membership in the nullset of `Pasture.ofKrasnerHyperfield K`. -/
@[simp] lemma mem_nullset_ofKrasnerHyperfield {K : Type u} [KrasnerHyperfield K] (a b c : K) :
    let := ofKrasnerHyperfield K
    (a, b, c) ∈ Pasture.nullset ↔ -c ∈ HyperAdd.hadd a b := Iff.rfl

/-- The regular partial field `𝔽₁^± = {0, 1, -1}` (initial object of `PastureCat`), modeled on
three elements `zero`, `one`, `negOne` with `1 ≠ -1` and minimal nullset. -/
inductive F1Pm : Type
  /-- The absorbing element `0`. -/
  | zero
  /-- The multiplicative identity `1`. -/
  | one
  /-- The distinguished involution `-1 ≠ 1`. -/
  | negOne
  deriving DecidableEq

namespace F1Pm

/-- Multiplication on `𝔽₁^± = {0, 1, -1}`. -/
@[expose] def mul : F1Pm → F1Pm → F1Pm
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | negOne, negOne => one

/-- Involution on `𝔽₁^± = {0, 1, -1}`. -/
@[expose] def neg : F1Pm → F1Pm
  | zero => zero
  | one => negOne
  | negOne => one

/-- Multiplicative commutative group-with-zero structure on `𝔽₁^±`. -/
instance instCommGroupWithZero : CommGroupWithZero F1Pm where
  zero := zero
  one := one
  mul := mul
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by cases a <;> first | exact absurd rfl ha | rfl

/-- Involutive negation structure on `𝔽₁^±`. -/
instance instInvolutiveNeg : InvolutiveNeg F1Pm where
  neg := neg
  neg_neg a := by cases a <;> rfl

instance instPasture : Pasture F1Pm where
  neg_zero := rfl
  nullset := {t | (t.1 = zero ∧ t.2.1 = neg t.2.2) ∨
    (t.2.1 = zero ∧ t.1 = neg t.2.2) ∨ (t.2.2 = zero ∧ t.1 = neg t.2.1)}
  nullset_swap_fst_snd {a b c} h := by
    cases a <;> cases b <;> cases c <;> simp_all [neg]
  nullset_swap_snd_thd {a b c} h := by
    cases a <;> cases b <;> cases c <;> simp_all [neg]
  nullset_mul d {a b c} h := by
    change (a = zero ∧ b = neg c) ∨ (b = zero ∧ a = neg c) ∨ (c = zero ∧ a = neg b) at h
    change (_ = zero ∧ _) ∨ (_ = zero ∧ _) ∨ (_ = zero ∧ _)
    cases d <;> cases a <;> cases b <;> cases c <;> revert h <;> decide
  nullset_zero_iff a b := by
    cases a <;> cases b <;> decide

/-- In `𝔽₁^±`, `-1 ≠ 1`. -/
lemma neg_one_ne_one : (-1 : F1Pm) ≠ 1 := by decide

/-- The unique pasture morphism from `𝔽₁^±` into any pasture `P`. -/
@[expose] def toPasture (P : Type u) [Pasture P] : F1Pm →ₚ P where
  toFun
    | zero => 0
    | one => 1
    | negOne => -1
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b
    · exact (zero_mul (0 : P)).symm
    · exact (zero_mul (1 : P)).symm
    · exact (zero_mul (-1 : P)).symm
    · exact (one_mul (0 : P)).symm
    · exact (one_mul (1 : P)).symm
    · exact (one_mul (-1 : P)).symm
    · exact (mul_zero (-1 : P)).symm
    · exact (mul_one (-1 : P)).symm
    · exact (Pasture.neg_one_mul_neg_one (P := P)).symm
  map_neg' a := by
    cases a <;> simp only [Neg.neg, neg, Pasture.neg_zero', neg_neg]
  map_nullset' {a b c} h := by
    change (a = zero ∧ b = neg c) ∨ (b = zero ∧ a = neg c) ∨ (c = zero ∧ a = neg b) at h
    cases a <;> cases b <;> cases c <;> simp only [neg, reduceCtorEq, and_false, false_and,
      or_false, false_or, and_self] at h
    · exact Pasture.zero_zero_zero_mem_nullset
    · exact Pasture.nullset_cycle_right (Pasture.self_neg_zero_mem_nullset (1 : P))
    · exact Pasture.nullset_cycle_right (Pasture.neg_self_zero_mem_nullset (1 : P))
    · exact Pasture.nullset_swap_snd_thd (Pasture.self_neg_zero_mem_nullset (1 : P))
    · exact Pasture.self_neg_zero_mem_nullset (1 : P)
    · exact Pasture.nullset_swap_snd_thd (Pasture.neg_self_zero_mem_nullset (1 : P))
    · exact Pasture.neg_self_zero_mem_nullset (1 : P)

/-- Evaluation of `F1Pm.toPasture` at `F1Pm.zero`. -/
@[simp] lemma toPasture_zero {P : Type u} [Pasture P] : toPasture P zero = 0 := rfl

/-- Evaluation of `F1Pm.toPasture` at `F1Pm.one`. -/
@[simp] lemma toPasture_one {P : Type u} [Pasture P] : toPasture P one = 1 := rfl

/-- Evaluation of `F1Pm.toPasture` at `F1Pm.negOne`. -/
@[simp] lemma toPasture_negOne {P : Type u} [Pasture P] : toPasture P negOne = -1 := rfl

/-- Uniqueness of morphisms out of `𝔽₁^±`. -/
lemma hom_unique {P : Type u} [Pasture P] (f : F1Pm →ₚ P) : f = toPasture P := by
  ext x
  cases x
  · exact f.map_zero
  · exact f.map_one
  · exact f.map_neg_one

end F1Pm

/-- The Krasner two-element pasture `𝕂 = {0, 1}` (terminal object of `PastureCat`), with
`1 = -1` and full nonzero nullset. -/
inductive KrasnerTwo : Type
  /-- The absorbing element `0`. -/
  | zero
  /-- The unique nonzero element `1 = -1`. -/
  | one
  deriving DecidableEq

namespace KrasnerTwo

/-- Multiplication on `𝕂 = {0, 1}`. -/
@[expose] def mul : KrasnerTwo → KrasnerTwo → KrasnerTwo
  | zero, _ => zero
  | _, zero => zero
  | one, one => one

/-- Multiplicative commutative group-with-zero structure on `𝕂`. -/
instance instCommGroupWithZero : CommGroupWithZero KrasnerTwo where
  zero := zero
  one := one
  mul := mul
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by cases a <;> first | exact absurd rfl ha | rfl

/-- Trivial involutive negation `-x = x` on `𝕂`. -/
instance instInvolutiveNeg : InvolutiveNeg KrasnerTwo where
  neg x := x
  neg_neg _ := rfl

instance instPasture : Pasture KrasnerTwo where
  neg_zero := rfl
  nullset := {t | ¬ ((t.1 = one ∧ t.2.1 = zero ∧ t.2.2 = zero) ∨
    (t.1 = zero ∧ t.2.1 = one ∧ t.2.2 = zero) ∨
    (t.1 = zero ∧ t.2.1 = zero ∧ t.2.2 = one))}
  nullset_swap_fst_snd {a b c} h := by
    cases a <;> cases b <;> cases c <;> simp_all
  nullset_swap_snd_thd {a b c} h := by
    cases a <;> cases b <;> cases c <;> simp_all
  nullset_mul d {a b c} h := by
    change ¬ ((a = one ∧ b = zero ∧ c = zero) ∨ (a = zero ∧ b = one ∧ c = zero) ∨
      (a = zero ∧ b = zero ∧ c = one)) at h
    change ¬ _
    cases d <;> cases a <;> cases b <;> cases c <;> revert h <;> decide
  nullset_zero_iff a b := by
    cases a <;> cases b <;> decide

/-- In `𝕂`, `-1 = 1`. -/
lemma neg_one_eq_one : (-1 : KrasnerTwo) = 1 := rfl

/-- The unique pasture morphism from any pasture `P` into `𝕂`. -/
noncomputable def fromPasture (P : Type u) [Pasture P] : P →ₚ KrasnerTwo := by
  classical
  refine
    { toFun := fun x ↦ if x = 0 then zero else one
      map_zero' := ite_eq_left rfl
      map_one' := ite_eq_right one_ne_zero
      map_mul' := fun a b ↦ by
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · simp only [ha, hb, mul_zero, ↓reduceIte]; rfl
        · simp only [ha, zero_mul, ↓reduceIte]; rfl
        · simp only [ha, hb, mul_zero, ↓reduceIte]; rfl
        · simp only [ha, hb, mul_ne_zero ha hb, ↓reduceIte]; rfl
      map_neg' := fun a ↦ by
        by_cases ha : a = 0
        · simp only [ha, Pasture.neg_zero', ↓reduceIte]; rfl
        · simp only [ha, Pasture.neg_ne_zero.mpr ha, ↓reduceIte]; rfl
      map_nullset' := fun {a b c} h ↦ by
        change ¬ _
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
        · simp [ha, hb, hc]
        · rw [ha, hb] at h
          exact absurd (Pasture.neg_eq_zero.mp ((Pasture.nullset_zero_fst_iff 0 c).mp h).symm) hc
        · rw [ha, hc] at h
          exact absurd (Pasture.neg_eq_zero.mp ((Pasture.nullset_zero_iff 0 b).mp h).symm) hb
        · simp [ha, hb, hc]
        · rw [hb, hc] at h
          have ha0 := (Pasture.nullset_zero_iff a 0).mp h
          rw [Pasture.neg_zero'] at ha0
          exact absurd ha0 ha
        · simp [ha, hb, hc]
        · simp [ha, hb, hc]
        · simp [ha, hb, hc] }

/-- On nonzero elements, `KrasnerTwo.fromPasture` evaluates to `1`. -/
@[simp] lemma fromPasture_of_ne_zero {P : Type u} [Pasture P] {x : P} (hx : x ≠ 0) :
    fromPasture P x = 1 := by
  classical
  change (if x = 0 then zero else one) = one
  exact ite_eq_right hx

/-- Uniqueness of morphisms into `𝕂`. -/
lemma hom_unique {P : Type u} [Pasture P] (f : P →ₚ KrasnerTwo) : f = fromPasture P := by
  ext x
  by_cases hx : x = 0
  · subst hx; rw [f.map_zero, (fromPasture P).map_zero]
  · rw [fromPasture_of_ne_zero hx]
    cases hfx : f x
    · exact absurd (f.map_eq_zero_iff.mp hfx) hx
    · rfl

end KrasnerTwo

end Pasture

end Hyperstructure

end PaperLib
