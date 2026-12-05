module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.OfMap

import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic

/-!
# Hom-Semigroups, Hom-Monoids, and Hom-Groups

This module develops the foundational algebraic theory of **Hom-semigroups**, **Hom-monoids**, and
**Hom-groups** with bijective multiplicative twisting maps $\alpha : G \to G$, together with Yau's
twisting and untwisting correspondence between ordinary groups equipped with a group automorphism
and Hom-groups, all under standard Lean axioms:

- **Raw predicates and typeclasses** (`PaperLib.IsHomSemigroup`, `PaperLib.IsHomMonoid`,
  `PaperLib.IsHomGroup`, `PaperLib.HomSemigroup`, `PaperLib.HomMonoid`, `PaperLib.HomGroup`):
  binary operations twisted by a multiplicative bijection $\alpha$ (`PaperLib.homTwist : G ≃* G`)
  satisfying Hom-associativity $\alpha(g)(hk) = (gh)\alpha(k)$, two-sided Hom-unitarity
  $g \cdot 1 = 1 \cdot g = \alpha(g)$, and two-sided Hom-invertibility $g g^{-1} = g^{-1} g = 1$.
- **Elementary identities and cancellation** (`PaperLib.HomMonoid.eq_one_of_isHomUnit`,
  `PaperLib.HomMonoid.homTwist_one`, `PaperLib.HomGroup.mul_left_cancel`,
  `PaperLib.HomGroup.mul_right_cancel`, `PaperLib.HomGroup.instIsCancelMul`,
  `PaperLib.hom_inv_inv`, `PaperLib.hom_mul_inv_rev`, `PaperLib.homTwist_inv`,
  `PaperLib.HomSemigroup.homTwist_symm_mul_assoc`, `PaperLib.HomGroup.mul_comm_iff`): uniqueness
  of Hom-units and Hom-inverses, preservation of the unit and inverses under $\alpha$ and
  $\alpha^{-1}$ (together with a sharpness witness showing surjectivity of $\alpha$ is essential
  for $\alpha(1) = 1$), left and right cancellation, anti-multiplicativity of inversion,
  inverse-twist associativity, and the twisted commutativity criterion
  $xy = yx \iff \alpha^{-1}(xy)x^{-1} = \alpha(y)$.
- **Yau twisting and untwisting equivalence** (`PaperLib.YauTwist`, `PaperLib.Untwist`,
  `PaperLib.Untwist.aut`, `PaperLib.Untwist.yauTwistMulEquiv`): twisting any semigroup, monoid, or
  group $(G, \cdot)$ along an automorphism $\alpha : G \simeq_* G$ via $x *_\alpha y = \alpha(xy)$
  produces a Hom-semigroup, Hom-monoid, or Hom-group; conversely, untwisting any Hom-semigroup,
  Hom-monoid, or Hom-group via $x \star y = \alpha^{-1}(xy)$ recovers an ordinary semigroup, monoid,
  or group equipped with a canonical automorphism `PaperLib.Untwist.aut G`.
- **Intrinsic Hom-group criteria and canonical constructions**
  (`PaperLib.HomSemigroup.IsHomGroupOn`,
  `PaperLib.HomSemigroup.isHomGroupOn_iff_exists_leftUnit_leftInv`,
  `PaperLib.HomGroup.ofLeftUnitLeftInv`, `PaperLib.HomSemigroup.isHomGroupOn_iff_isCancelMul`,
  `PaperLib.HomGroup.ofFiniteCancel`): one-sided unit/inverse and finite cancellation criteria on
  a `PaperLib.HomSemigroup`, `PUnit` and binary `Prod` instances, and a concrete nontrivial
  non-associative `PaperLib.HomGroup` witness on twisted integers.

## Main definitions

- `PaperLib.IsHomSemigroup`, `PaperLib.IsHomMonoid`, `PaperLib.IsHomGroup`.
- `PaperLib.HomSemigroup`, `PaperLib.homTwist`, `PaperLib.HomSemigroup.ofIsHomSemigroup`.
- `PaperLib.HomMonoid`, `PaperLib.HomMonoid.ofIsHomMonoid`.
- `PaperLib.HomGroup`, `PaperLib.HomGroup.ofIsHomGroup`, `PaperLib.HomGroup.instIsCancelMul`.
- `PaperLib.YauTwist`, `PaperLib.YauTwist.equiv`, `PaperLib.YauTwist.instHomSemigroup`,
  `PaperLib.YauTwist.instHomMonoid`, `PaperLib.YauTwist.instHomGroup`.
- `PaperLib.Untwist`, `PaperLib.Untwist.equiv`, `PaperLib.Untwist.instSemigroup`,
  `PaperLib.Untwist.instMonoid`, `PaperLib.Untwist.instGroup`, `PaperLib.Untwist.aut`,
  `PaperLib.Untwist.yauTwistMulEquiv`.
- `PaperLib.HomSemigroup.IsHomGroupOn`, `PaperLib.HomGroup.ofIsHomGroupOn`,
  `PaperLib.HomGroup.ofLeftUnitLeftInv`, `PaperLib.HomGroup.ofFiniteCancel`.
- `PaperLib.PUnit.instHomSemigroup`, `PaperLib.PUnit.instHomMonoid`,
  `PaperLib.PUnit.instHomGroup`, `PaperLib.Prod.instHomSemigroup`,
  `PaperLib.Prod.instHomMonoid`, `PaperLib.Prod.instHomGroup`.

## Main results

- `PaperLib.IsHomMonoid.unique_unit`, `PaperLib.IsHomMonoid.eq_of_isHomUnit`,
  `PaperLib.HomSemigroup.isHomSemigroup`, `PaperLib.HomSemigroup.homTwist_symm_mul`,
  `PaperLib.HomSemigroup.homTwist_symm_mul_assoc`.
- `PaperLib.HomMonoid.isHomMonoid`, `PaperLib.HomMonoid.eq_one_of_one_mul`,
  `PaperLib.HomMonoid.eq_one_of_mul_one`, `PaperLib.HomMonoid.eq_one_of_isHomUnit`,
  `PaperLib.homTwist_one`, `PaperLib.homTwist_symm_one`,
  `PaperLib.exists_injective_homMonoid_apply_one_ne_one`.
- `PaperLib.HomGroup.isHomGroup`, `PaperLib.HomGroup.mul_left_cancel`,
  `PaperLib.HomGroup.mul_right_cancel`, `PaperLib.HomGroup.eq_inv_of_mul_eq_one`,
  `PaperLib.HomGroup.eq_inv_of_inv_mul_eq_one`, `PaperLib.hom_inv_inv`,
  `PaperLib.hom_mul_inv_rev`, `PaperLib.homTwist_inv`, `PaperLib.homTwist_symm_inv`,
  `PaperLib.HomGroup.eq_one_of_mul_self_eq_homTwist`, `PaperLib.HomGroup.mul_comm_iff`.
- `PaperLib.Untwist.mul_eq_homTwist_untwistMul`, `PaperLib.Untwist.yauTwistMulEquiv_aut`.
- `PaperLib.HomSemigroup.rightUnit_and_rightInv_of_left`,
  `PaperLib.HomSemigroup.isHomGroupOn_iff_exists_leftUnit_leftInv`,
  `PaperLib.HomSemigroup.exists_leftUnit_leftInv_of_finite_cancel`,
  `PaperLib.HomSemigroup.isHomGroupOn_iff_isCancelMul`.
- `PaperLib.YauTwist.exists_mul_assoc_ne_intNeg`,
  `PaperLib.HomGroup.exists_nontrivial_not_mul_assoc`.

## References

- A. Makhlouf and S. D. Silvestrov (2008), *Hom-algebra structures*, J. Gen. Lie Theory Appl.
  **2** (2), 51–64, doi:10.4303/jglta/s070206.
- D. Yau (2010), *Hom-bialgebras and comodule Hom-algebras*, Int. Electron. J. Algebra **8**,
  45–64.
- C. Laurent-Gengoux, A. Makhlouf, and J. Teles (2018), *Universal algebra of a Hom-Lie algebra
  and group-like elements*, J. Pure Appl. Algebra **222** (5), 1139–1163.
- M. Hassanzadeh (2019), *Lagrange's theorem for Hom-groups*, Rocky Mountain J. Math. **49** (3),
  773–787, doi:10.1216/rmj-2019-49-3-773.
- L. Chen, T. Feng, Y. Ma, and R. Saha (2023), *On Hom-groups and Hom-group actions*,
  doi:10.1007/s10114-023-2133-7.
-/

public section

namespace PaperLib

universe u v

/-! ### 1. Raw Predicates (`IsHomSemigroup`, `IsHomMonoid`, `IsHomGroup`) -/

/-- Raw predicate asserting that a binary operation `mul : G → G → G` and a map `α : G → G` form a
*Hom-semigroup*: `α` is bijective, `mul` satisfies Hom-associativity
`mul (α g) (mul h k) = mul (mul g h) (α k)`, and `α` is multiplicative
`α (mul g h) = mul (α g) (α h)`. -/
@[expose]
def IsHomSemigroup {G : Type*} (mul : G → G → G) (α : G → G) : Prop :=
  Function.Bijective α ∧
    (∀ g h k : G, mul (α g) (mul h k) = mul (mul g h) (α k)) ∧
    ∀ g h : G, α (mul g h) = mul (α g) (α h)

/-- Definitional unfolding of `IsHomSemigroup`. -/
theorem isHomSemigroup_def {G : Type*} (mul : G → G → G) (α : G → G) :
    IsHomSemigroup mul α =
      (Function.Bijective α ∧
        (∀ g h k : G, mul (α g) (mul h k) = mul (mul g h) (α k)) ∧
        ∀ g h : G, α (mul g h) = mul (α g) (α h)) :=
  rfl

/-- Logical characterization of `IsHomSemigroup`. -/
@[grind =]
theorem isHomSemigroup_iff {G : Type*} {mul : G → G → G} {α : G → G} :
    IsHomSemigroup mul α ↔
      Function.Bijective α ∧
        (∀ g h k : G, mul (α g) (mul h k) = mul (mul g h) (α k)) ∧
        ∀ g h : G, α (mul g h) = mul (α g) (α h) :=
  Iff.rfl

/-- Raw predicate asserting that `(mul, one, α)` forms a *Hom-monoid* on `G`: `(mul, α)` is a
Hom-semigroup and `one` satisfies the two-sided Hom-unitarity law
`mul g one = α g ∧ mul one g = α g`. -/
@[expose]
def IsHomMonoid {G : Type*} (mul : G → G → G) (one : G) (α : G → G) : Prop :=
  IsHomSemigroup mul α ∧ ∀ g : G, mul g one = α g ∧ mul one g = α g

/-- Definitional unfolding of `IsHomMonoid`. -/
theorem isHomMonoid_def {G : Type*} (mul : G → G → G) (one : G) (α : G → G) :
    IsHomMonoid mul one α =
      (IsHomSemigroup mul α ∧ ∀ g : G, mul g one = α g ∧ mul one g = α g) :=
  rfl

/-- Logical characterization of `IsHomMonoid`. -/
@[grind =]
theorem isHomMonoid_iff {G : Type*} {mul : G → G → G} {one : G} {α : G → G} :
    IsHomMonoid mul one α ↔
      IsHomSemigroup mul α ∧ ∀ g : G, mul g one = α g ∧ mul one g = α g :=
  Iff.rfl

/-- Uniqueness of the Hom-unit in any raw Hom-monoid `(mul, one, α)`. -/
theorem IsHomMonoid.unique_unit {G : Type*} {mul : G → G → G} {one₁ one₂ : G} {α : G → G}
    (h₁ : IsHomMonoid mul one₁ α) (h₂ : IsHomMonoid mul one₂ α) : one₁ = one₂ :=
  h₁.1.1.1 <| (h₂.2 one₁).1.symm.trans (h₁.2 one₂).2

/-- Any element satisfying two-sided Hom-unitarity in an `IsHomMonoid` equals `one`. -/
theorem IsHomMonoid.eq_of_isHomUnit {G : Type*} {mul : G → G → G} {one e : G} {α : G → G}
    (h : IsHomMonoid mul one α) (he : ∀ g : G, mul g e = α g ∧ mul e g = α g) : e = one :=
  (IsHomMonoid.unique_unit h ⟨h.1, he⟩).symm

/-- Raw predicate asserting that `(mul, one, α)` forms a *Hom-group* on `G`: `(mul, one, α)` is a
Hom-monoid and every element `g : G` admits a two-sided Hom-inverse `inv : G` satisfying
`mul g inv = one ∧ mul inv g = one`. -/
@[expose]
def IsHomGroup {G : Type*} (mul : G → G → G) (one : G) (α : G → G) : Prop :=
  IsHomMonoid mul one α ∧ ∀ g : G, ∃ inv : G, mul g inv = one ∧ mul inv g = one

/-- Definitional unfolding of `IsHomGroup`. -/
theorem isHomGroup_def {G : Type*} (mul : G → G → G) (one : G) (α : G → G) :
    IsHomGroup mul one α =
      (IsHomMonoid mul one α ∧ ∀ g : G, ∃ inv : G, mul g inv = one ∧ mul inv g = one) :=
  rfl

/-- Logical characterization of `IsHomGroup`. -/
@[grind =]
theorem isHomGroup_iff {G : Type*} {mul : G → G → G} {one : G} {α : G → G} :
    IsHomGroup mul one α ↔
      IsHomMonoid mul one α ∧ ∀ g : G, ∃ inv : G, mul g inv = one ∧ mul inv g = one :=
  Iff.rfl

/-! ### 2. Typeclasses (`HomSemigroup`, `HomMonoid`, `HomGroup`) -/

/-- A *Hom-semigroup* is a type `G` with multiplication `toMul` and a multiplicative equivalence
`homTwist : G ≃* G` (the twisting map $\alpha$) satisfying Hom-associativity
`homTwist g * (h * k) = (g * h) * homTwist k` for all `g, h, k : G`. -/
class HomSemigroup (G : Type*) where
  /-- The underlying multiplication operation on `G`. -/
  toMul : Mul G
  /-- The bijective multiplicative twisting map `homTwist : G ≃* G` of a Hom-semigroup. -/
  homTwist : @MulEquiv G G toMul toMul
  /-- The Hom-associativity law `homTwist g * (h * k) = (g * h) * homTwist k`. -/
  hom_mul_assoc' : ∀ g h k : G,
    @HMul.hMul G G G (@instHMul G toMul) (homTwist g)
      (@HMul.hMul G G G (@instHMul G toMul) h k) =
    @HMul.hMul G G G (@instHMul G toMul)
      (@HMul.hMul G G G (@instHMul G toMul) g h) (homTwist k)

/-- A *Hom-monoid* is a `HomSemigroup` equipped with a distinguished Hom-unit `1 : G` satisfying
`g * 1 = homTwist g` and `1 * g = homTwist g` for all `g : G`. -/
class HomMonoid (G : Type*) extends HomSemigroup G where
  /-- The underlying Hom-unit element on `G`. -/
  toOne : One G
  /-- Right Hom-unitarity `g * 1 = homTwist g`. -/
  hom_mul_one' : ∀ g : G,
    @HMul.hMul G G G (@instHMul G toMul) g (@One.one G toOne) = homTwist g
  /-- Left Hom-unitarity `1 * g = homTwist g`. -/
  hom_one_mul' : ∀ g : G,
    @HMul.hMul G G G (@instHMul G toMul) (@One.one G toOne) g = homTwist g

/-- A *Hom-group* is a `HomMonoid` equipped with an inversion operation `⁻¹` satisfying
`g * g⁻¹ = 1` and `g⁻¹ * g = 1` for all `g : G`. -/
class HomGroup (G : Type*) extends HomMonoid G where
  /-- The underlying Hom-inverse operation on `G`. -/
  toInv : Inv G
  /-- Right Hom-inverse law `g * g⁻¹ = 1`. -/
  hom_mul_inv' : ∀ g : G,
    @HMul.hMul G G G (@instHMul G toMul) g (@Inv.inv G toInv g) = @One.one G toOne
  /-- Left Hom-inverse law `g⁻¹ * g = 1`. -/
  hom_inv_mul' : ∀ g : G,
    @HMul.hMul G G G (@instHMul G toMul) (@Inv.inv G toInv g) g = @One.one G toOne

/-- Scoped multiplication instance induced by a `HomSemigroup` structure. -/
@[expose, instance_reducible]
def HomSemigroup.instMul {G : Type*} [h : HomSemigroup G] : Mul G := h.toMul

/-- Scoped unit instance induced by a `HomMonoid` structure. -/
@[expose, instance_reducible]
def HomMonoid.instOne {G : Type*} [h : HomMonoid G] : One G := h.toOne

/-- Scoped inversion instance induced by a `HomGroup` structure. -/
@[expose, instance_reducible]
def HomGroup.instInv {G : Type*} [h : HomGroup G] : Inv G := h.toInv

scoped[PaperLib.HomGroup] attribute [instance 100]
  HomSemigroup.instMul HomMonoid.instOne HomGroup.instInv

open scoped PaperLib.HomGroup

/-- The Hom-associativity law `homTwist g * (h * k) = (g * h) * homTwist k`. -/
theorem HomSemigroup.hom_mul_assoc {G : Type*} [inst : HomSemigroup G] (g h k : G) :
    homTwist g * (h * k) = (g * h) * homTwist k :=
  inst.hom_mul_assoc' g h k

export HomSemigroup (homTwist hom_mul_assoc)

/-- Right Hom-unitarity `g * 1 = homTwist g`. -/
@[simp, grind =]
theorem HomMonoid.hom_mul_one {G : Type*} [inst : HomMonoid G] (g : G) :
    g * 1 = homTwist g :=
  inst.hom_mul_one' g

/-- Left Hom-unitarity `1 * g = homTwist g`. -/
@[simp, grind =]
theorem HomMonoid.hom_one_mul {G : Type*} [inst : HomMonoid G] (g : G) :
    1 * g = homTwist g :=
  inst.hom_one_mul' g

export HomMonoid (hom_mul_one hom_one_mul)

/-- Right Hom-inverse law `g * g⁻¹ = 1`. -/
@[simp, grind =]
theorem HomGroup.hom_mul_inv {G : Type*} [inst : HomGroup G] (g : G) :
    g * g⁻¹ = 1 :=
  inst.hom_mul_inv' g

/-- Left Hom-inverse law `g⁻¹ * g = 1`. -/
@[simp, grind =]
theorem HomGroup.hom_inv_mul {G : Type*} [inst : HomGroup G] (g : G) :
    g⁻¹ * g = 1 :=
  inst.hom_inv_mul' g

export HomGroup (hom_mul_inv hom_inv_mul)

namespace HomSemigroup

/-- Every `HomSemigroup G` satisfies the raw `IsHomSemigroup` predicate. -/
theorem isHomSemigroup (G : Type*) [HomSemigroup G] :
    IsHomSemigroup ((· * ·) : G → G → G) (homTwist (G := G)) :=
  ⟨homTwist.bijective, hom_mul_assoc, homTwist.map_mul⟩

section Basic

variable {G : Type*} [HomSemigroup G]

/-- The inverse twisting bijection `homTwist.symm` preserves multiplication. -/
theorem homTwist_symm_mul (g h : G) :
    homTwist.symm (g * h) = homTwist.symm g * homTwist.symm h :=
  map_mul homTwist.symm g h

/-- Inverse-twist associativity `(α⁻¹(g) h) k = g (h α⁻¹(k))` in any `HomSemigroup`. -/
theorem homTwist_symm_mul_assoc (g h k : G) :
    (homTwist.symm g * h) * k = g * (h * homTwist.symm k) := by
  have h1 := congrArg (homTwist (G := G)).symm (hom_mul_assoc g (homTwist h) k)
  simpa only [map_mul, MulEquiv.symm_apply_apply] using h1.symm

end Basic

/-- Construct a `HomSemigroup G` structure from a proof of `IsHomSemigroup mul α`. -/
@[expose, instance_reducible]
noncomputable def ofIsHomSemigroup {G : Type*} {mul : G → G → G} {α : G → G}
    (h : IsHomSemigroup mul α) : HomSemigroup G :=
  @HomSemigroup.mk G ⟨mul⟩
    (@MulEquiv.mk G G ⟨mul⟩ ⟨mul⟩ (Equiv.ofBijective α h.1) h.2.2)
    h.2.1

end HomSemigroup

namespace HomMonoid

/-- Every `HomMonoid G` satisfies the raw `IsHomMonoid` predicate. -/
theorem isHomMonoid (G : Type*) [HomMonoid G] :
    IsHomMonoid ((· * ·) : G → G → G) (1 : G) (homTwist (G := G)) :=
  ⟨HomSemigroup.isHomSemigroup G, fun g ↦ ⟨hom_mul_one g, hom_one_mul g⟩⟩

section Basic

variable {G : Type*} [HomMonoid G]

/-- Any element `e` satisfying `1 * e = homTwist 1` in a `HomMonoid` equals `1`. -/
theorem eq_one_of_one_mul {e : G} (he : 1 * e = homTwist 1) : e = 1 :=
  homTwist.injective <| (hom_one_mul e).symm.trans he

/-- Any element `e` satisfying `e * 1 = homTwist 1` in a `HomMonoid` equals `1`. -/
theorem eq_one_of_mul_one {e : G} (he : e * 1 = homTwist 1) : e = 1 :=
  homTwist.injective <| (hom_mul_one e).symm.trans he

/-- Uniqueness of the Hom-unit in a `HomMonoid`. -/
theorem eq_one_of_isHomUnit {e : G}
    (he : ∀ g : G, g * e = homTwist g ∧ e * g = homTwist g) : e = 1 :=
  eq_one_of_one_mul (he 1).1

/-- In every `HomMonoid` (with bijective `homTwist`), the twisting map fixes `1`. -/
@[simp, grind =]
theorem homTwist_one : (homTwist : G ≃* G) 1 = 1 := by
  let u : G := homTwist.symm 1
  have hu : homTwist u = 1 := homTwist.apply_symm_apply 1
  have h1u : (1 : G) * u = 1 := (hom_one_mul u).trans hu
  apply homTwist.injective
  calc
    homTwist (homTwist (1 : G)) = homTwist 1 * 1 := (hom_mul_one _).symm
    _ = homTwist 1 * homTwist u := by rw [hu]
    _ = homTwist (1 * u) := (map_mul homTwist 1 u).symm
    _ = homTwist 1 := by rw [h1u]

/-- In every `HomMonoid`, the inverse twisting map `homTwist.symm` fixes `1`. -/
@[simp, grind =]
theorem homTwist_symm_one : (homTwist : G ≃* G).symm 1 = 1 := by
  have h := congrArg (homTwist (G := G)).symm (homTwist_one (G := G))
  rw [MulEquiv.symm_apply_apply] at h
  exact h.symm

end Basic

/-- Construct a `HomMonoid G` structure from a proof of `IsHomMonoid mul one α`. -/
@[expose, instance_reducible]
noncomputable def ofIsHomMonoid {G : Type*} {mul : G → G → G} {one : G} {α : G → G}
    (h : IsHomMonoid mul one α) : HomMonoid G :=
  @HomMonoid.mk G (HomSemigroup.ofIsHomSemigroup h.1) ⟨one⟩
    (fun g ↦ (h.2 g).1) (fun g ↦ (h.2 g).2)

end HomMonoid

export HomMonoid (homTwist_one homTwist_symm_one)

/-- Sharpness of surjectivity in `homTwist_one`: on `ℕ` with `mul x y = max x y + 1`, `one = 0`,
and `α x = x + 1`, `α` is injective, Hom-associative, and multiplicative, and `0` is a two-sided
Hom-unit, yet `α 0 ≠ 0` because `α` is not surjective. -/
theorem exists_injective_homMonoid_apply_one_ne_one :
    ∃ (M : Type) (mul : M → M → M) (one : M) (α : M → M),
      Function.Injective α ∧
        (∀ g h k : M, mul (α g) (mul h k) = mul (mul g h) (α k)) ∧
        (∀ g h : M, α (mul g h) = mul (α g) (α h)) ∧
        (∀ g : M, mul g one = α g ∧ mul one g = α g) ∧
        α one ≠ one := by
  refine ⟨ℕ, fun x y ↦ max x y + 1, 0, fun x ↦ x + 1, ?_, ?_, ?_, ?_, by decide⟩
  · intro x y h
    dsimp only at h
    omega
  · intro g h k
    dsimp only
    omega
  · intro g h
    dsimp only
    omega
  · intro g
    dsimp only
    omega

/-! ### 3. Elementary Laws in `HomGroup` -/

namespace HomGroup

export HomMonoid (homTwist_one homTwist_symm_one)

/-- Every `HomGroup G` satisfies the raw `IsHomGroup` predicate. -/
theorem isHomGroup (G : Type*) [HomGroup G] :
    IsHomGroup ((· * ·) : G → G → G) (1 : G) (homTwist (G := G)) :=
  ⟨HomMonoid.isHomMonoid G, fun g ↦ ⟨g⁻¹, hom_mul_inv g, hom_inv_mul g⟩⟩

section Basic

variable {G : Type*} [HomGroup G]

/-- Left cancellation law `g * h = g * k → h = k` in a `HomGroup`. -/
theorem mul_left_cancel {g h k : G} (hghk : g * h = g * k) : h = k := by
  have h1 : homTwist g⁻¹ * (g * h) = homTwist g⁻¹ * (g * k) :=
    congrArg (homTwist g⁻¹ * ·) hghk
  rw [hom_mul_assoc, hom_mul_assoc, hom_inv_mul, hom_one_mul, hom_one_mul] at h1
  exact homTwist.injective (homTwist.injective h1)

/-- Right cancellation law `h * g = k * g → h = k` in a `HomGroup`. -/
theorem mul_right_cancel {g h k : G} (hhgk : h * g = k * g) : h = k := by
  have h1 : (h * g) * homTwist g⁻¹ = (k * g) * homTwist g⁻¹ :=
    congrArg (· * homTwist g⁻¹) hhgk
  rw [← hom_mul_assoc, ← hom_mul_assoc, hom_mul_inv, hom_mul_one, hom_mul_one] at h1
  exact homTwist.injective (homTwist.injective h1)

/-- Every `HomGroup` satisfies two-sided multiplicative cancellation `IsCancelMul`. -/
@[expose]
scoped instance (priority := 100) instIsCancelMul : IsCancelMul G where
  mul_left_cancel _ _ _ := mul_left_cancel
  mul_right_cancel _ _ _ := mul_right_cancel

/-- Right uniqueness of inverses: `g * h = 1 → h = g⁻¹`. -/
theorem eq_inv_of_mul_eq_one {g h : G} (hgh : g * h = 1) : h = g⁻¹ :=
  mul_left_cancel <| hgh.trans (hom_mul_inv g).symm

/-- Left uniqueness of inverses: `h * g = 1 → h = g⁻¹`. -/
theorem eq_inv_of_inv_mul_eq_one {g h : G} (hhg : h * g = 1) : h = g⁻¹ :=
  mul_right_cancel <| hhg.trans (hom_inv_mul g).symm

/-- Inversion in a `HomGroup` is involutive: `(g⁻¹)⁻¹ = g`. -/
@[simp, grind =]
theorem hom_inv_inv (g : G) : (g⁻¹)⁻¹ = g :=
  (eq_inv_of_mul_eq_one (hom_inv_mul g)).symm

/-- The twisting bijection `homTwist` commutes with inversion. -/
@[simp, grind =]
theorem homTwist_inv (g : G) : (homTwist g)⁻¹ = homTwist g⁻¹ := by
  symm
  apply eq_inv_of_mul_eq_one
  rw [← map_mul, hom_mul_inv, homTwist_one]

/-- The inverse twisting bijection `homTwist.symm` commutes with inversion. -/
@[simp, grind =]
theorem homTwist_symm_inv (g : G) : (homTwist.symm g)⁻¹ = homTwist.symm g⁻¹ := by
  symm
  apply eq_inv_of_mul_eq_one
  rw [← map_mul, hom_mul_inv, homTwist_symm_one]

/-- Inversion reverses products in a `HomGroup`: `(g * h)⁻¹ = h⁻¹ * g⁻¹`. -/
@[simp, grind =]
theorem hom_mul_inv_rev (g h : G) : (g * h)⁻¹ = h⁻¹ * g⁻¹ := by
  symm
  apply eq_inv_of_mul_eq_one
  calc
    (g * h) * (h⁻¹ * g⁻¹) =
        (g * h) * homTwist (homTwist.symm h⁻¹ * homTwist.symm g⁻¹) := by
      rw [← HomSemigroup.homTwist_symm_mul, MulEquiv.apply_symm_apply]
    _ = homTwist g * (h * (homTwist.symm h⁻¹ * homTwist.symm g⁻¹)) :=
      (hom_mul_assoc g h _).symm
    _ = homTwist g * ((homTwist.symm h * homTwist.symm h⁻¹) * g⁻¹) := by
      rw [← HomSemigroup.homTwist_symm_mul_assoc]
    _ = homTwist g * (homTwist.symm (h * h⁻¹) * g⁻¹) := by
      rw [← HomSemigroup.homTwist_symm_mul]
    _ = homTwist g * homTwist g⁻¹ := by
      rw [hom_mul_inv, homTwist_symm_one, hom_one_mul]
    _ = homTwist (g * g⁻¹) := (map_mul homTwist g g⁻¹).symm
    _ = 1 := by rw [hom_mul_inv, homTwist_one]

/-- Any Hom-idempotent element `g * g = homTwist g` in a `HomGroup` equals `1`. -/
theorem eq_one_of_mul_self_eq_homTwist {g : G} (h : g * g = homTwist g) : g = 1 :=
  mul_left_cancel <| h.trans (hom_mul_one g).symm

/-- Twisted commutativity criterion: `x * y = y * x ↔ homTwist.symm (x * y) * x⁻¹ = homTwist y`. -/
theorem mul_comm_iff (x y : G) :
    x * y = y * x ↔ homTwist.symm (x * y) * x⁻¹ = homTwist y := by
  constructor
  · intro hxy
    calc
      homTwist.symm (x * y) * x⁻¹ = homTwist.symm (y * x) * x⁻¹ := by rw [hxy]
      _ = (homTwist.symm y * homTwist.symm x) * x⁻¹ := by
        rw [HomSemigroup.homTwist_symm_mul]
      _ = y * (homTwist.symm x * homTwist.symm x⁻¹) :=
        HomSemigroup.homTwist_symm_mul_assoc y (homTwist.symm x) x⁻¹
      _ = y * homTwist.symm (x * x⁻¹) := by rw [← HomSemigroup.homTwist_symm_mul]
      _ = homTwist y := by rw [hom_mul_inv, homTwist_symm_one, hom_mul_one]
  · intro h
    have h1 := congrArg (· * homTwist x) h
    have hlhs : (homTwist.symm (x * y) * x⁻¹) * homTwist x = homTwist (x * y) := by
      rw [← hom_mul_assoc, MulEquiv.apply_symm_apply, hom_inv_mul, hom_mul_one]
    have hrhs : homTwist y * homTwist x = homTwist (y * x) := (map_mul homTwist y x).symm
    exact homTwist.injective <| hlhs.symm.trans (h1.trans hrhs)

end Basic

/-- Construct a `HomGroup G` structure from a proof of `IsHomGroup mul one α`. -/
@[expose, instance_reducible]
noncomputable def ofIsHomGroup {G : Type*} {mul : G → G → G} {one : G} {α : G → G}
    (h : IsHomGroup mul one α) : HomGroup G :=
  @HomGroup.mk G (HomMonoid.ofIsHomMonoid h.1) ⟨fun g ↦ Classical.choose (h.2 g)⟩
    (fun g ↦ (Classical.choose_spec (h.2 g)).1)
    (fun g ↦ (Classical.choose_spec (h.2 g)).2)

end HomGroup

export HomGroup (hom_inv_inv homTwist_inv homTwist_symm_inv hom_mul_inv_rev)

/-! ### 4. Yau Twist (`YauTwist`) and Untwist (`Untwist`) Equivalence -/

/-- Yau's twisting wrapper equipping a multiplicative carrier `G` and automorphism `α : G ≃* G`
with the twisted multiplication `x * y = α(xy)`. -/
@[ext]
structure YauTwist {G : Type*} [Mul G] (α : G ≃* G) where
  /-- Wrap an element of `G` into `YauTwist α`. -/
  ofTwist ::
  /-- Underlying element of `G` from `YauTwist α`. -/
  toTwist : G

namespace YauTwist

section Carrier

variable {G : Type*} [Mul G] {α : G ≃* G}

/-- Canonical carrier equivalence `G ≃ YauTwist α`. -/
@[expose]
def equiv : G ≃ YauTwist α where
  toFun := ofTwist
  invFun := toTwist
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma toTwist_ofTwist (g : G) : (ofTwist (α := α) g).toTwist = g := rfl

@[simp] lemma ofTwist_toTwist (x : YauTwist α) : ofTwist (α := α) x.toTwist = x := rfl

@[simp, grind =] lemma equiv_apply (g : G) : equiv (α := α) g = ofTwist g := rfl

@[simp, grind =]
lemma equiv_symm_apply (x : YauTwist α) : (equiv (α := α)).symm x = x.toTwist := rfl

/-- `Finite` instance on `YauTwist α` inherited from `G`. -/
@[expose]
instance instFinite [Finite G] : Finite (YauTwist α) := Finite.of_equiv G (equiv (α := α))

/-- `Fintype` instance on `YauTwist α` inherited from `G`. -/
instance instFintype [Fintype G] : Fintype (YauTwist α) := Fintype.ofEquiv G (equiv (α := α))

/-- `Inhabited` instance on `YauTwist α` inherited from `G`. -/
instance instInhabited [Inhabited G] : Inhabited (YauTwist α) := ⟨ofTwist default⟩

/-- `Nonempty` instance on `YauTwist α` inherited from `G`. -/
@[expose]
instance instNonempty [Nonempty G] : Nonempty (YauTwist α) := Nonempty.map ofTwist ‹Nonempty G›

/-- `Nontrivial` instance on `YauTwist α` inherited from `G`. -/
@[expose]
instance instNontrivial [Nontrivial G] : Nontrivial (YauTwist α) :=
  (equiv (α := α)).symm.nontrivial

/-- `Subsingleton` instance on `YauTwist α` inherited from `G`. -/
@[expose]
instance instSubsingleton [Subsingleton G] : Subsingleton (YauTwist α) :=
  (equiv (α := α)).symm.injective.subsingleton

/-- `DecidableEq` instance on `YauTwist α` inherited from `G`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (YauTwist α) :=
  fun x y ↦ decidable_of_iff (x.toTwist = y.toTwist) YauTwist.ext_iff.symm

/-- Yau-twisted multiplication `x * y = ofTwist (α (x.toTwist * y.toTwist))`. -/
instance instMul : Mul (YauTwist α) where
  mul x y := ofTwist (α (x.toTwist * y.toTwist))

@[simp, grind =]
lemma toTwist_mul (x y : YauTwist α) : (x * y).toTwist = α (x.toTwist * y.toTwist) := rfl

@[simp, grind =]
lemma ofTwist_mul (g h : G) :
    ofTwist (α := α) g * ofTwist (α := α) h = ofTwist (α g * α h) :=
  YauTwist.ext (map_mul α g h)

/-- `One` structure on `YauTwist α` wrapping `1 : G`. -/
instance instOne [One G] : One (YauTwist α) where one := ofTwist 1

@[simp, grind =] lemma toTwist_one [One G] : (1 : YauTwist α).toTwist = 1 := rfl

@[simp, grind =] lemma ofTwist_one [One G] : ofTwist (α := α) 1 = 1 := rfl

/-- `Inv` structure on `YauTwist α` wrapping inversion on `G`. -/
instance instInv [Inv G] : Inv (YauTwist α) where inv x := ofTwist x.toTwist⁻¹

@[simp, grind =] lemma toTwist_inv [Inv G] (x : YauTwist α) : (x⁻¹).toTwist = x.toTwist⁻¹ := rfl

@[simp, grind =] lemma ofTwist_inv [Inv G] (g : G) : (ofTwist (α := α) g)⁻¹ = ofTwist g⁻¹ := rfl

end Carrier

section Algebra

/-- Yau's twisting construction turns any `Semigroup G` with `α : G ≃* G` into a `HomSemigroup`. -/
instance instHomSemigroup {G : Type*} [Semigroup G] (α : G ≃* G) :
    HomSemigroup (YauTwist α) where
  toMul := YauTwist.instMul
  homTwist :=
    { toFun := fun x ↦ ofTwist (α x.toTwist)
      invFun := fun x ↦ ofTwist (α.symm x.toTwist)
      left_inv := fun x ↦ YauTwist.ext (α.symm_apply_apply x.toTwist)
      right_inv := fun x ↦ YauTwist.ext (α.apply_symm_apply x.toTwist)
      map_mul' := fun x y ↦ YauTwist.ext <| by simp only [toTwist_mul, map_mul] }
  hom_mul_assoc' x y z := YauTwist.ext <| by
    change α (α x.toTwist * α (y.toTwist * z.toTwist)) =
      α (α (x.toTwist * y.toTwist) * α z.toTwist)
    simp only [map_mul, mul_assoc]

@[simp, grind =]
lemma toTwist_homTwist {G : Type*} [Semigroup G] {α : G ≃* G} (x : YauTwist α) :
    (homTwist x).toTwist = α x.toTwist := rfl

@[simp, grind =]
lemma toTwist_homTwist_symm {G : Type*} [Semigroup G] {α : G ≃* G} (x : YauTwist α) :
    (homTwist.symm x).toTwist = α.symm x.toTwist := rfl

@[simp, grind =]
lemma homTwist_ofTwist {G : Type*} [Semigroup G] {α : G ≃* G} (g : G) :
    homTwist (ofTwist (α := α) g) = ofTwist (α g) := rfl

@[simp, grind =]
lemma homTwist_symm_ofTwist {G : Type*} [Semigroup G] {α : G ≃* G} (g : G) :
    homTwist.symm (ofTwist (α := α) g) = ofTwist (α.symm g) := rfl

/-- Yau's twisting construction turns any `Monoid G` with `α : G ≃* G` into a `HomMonoid`. -/
instance instHomMonoid {G : Type*} [Monoid G] (α : G ≃* G) :
    HomMonoid (YauTwist α) where
  toOne := YauTwist.instOne
  hom_mul_one' x := YauTwist.ext (congrArg α (mul_one x.toTwist))
  hom_one_mul' x := YauTwist.ext (congrArg α (one_mul x.toTwist))

/-- Yau's twisting construction turns any `Group G` with `α : G ≃* G` into a `HomGroup`. -/
instance instHomGroup {G : Type*} [Group G] (α : G ≃* G) :
    HomGroup (YauTwist α) where
  toInv := YauTwist.instInv
  hom_mul_inv' x := YauTwist.ext ((congrArg α (mul_inv_cancel x.toTwist)).trans (map_one α))
  hom_inv_mul' x := YauTwist.ext ((congrArg α (inv_mul_cancel x.toTwist)).trans (map_one α))

end Algebra

end YauTwist

/-- Untwisting wrapper equipping a Hom-algebraic structure `(G, *, homTwist)` with the associative
multiplication `x * y = homTwist.symm (xy)`. -/
@[ext]
structure Untwist (G : Type*) where
  /-- Wrap an element of `G` into `Untwist G`. -/
  ofUntwist ::
  /-- Underlying element of `G` from `Untwist G`. -/
  toUntwist : G

namespace Untwist

section Carrier

variable {G : Type*}

/-- Canonical carrier equivalence `G ≃ Untwist G`. -/
@[expose]
def equiv : G ≃ Untwist G where
  toFun := ofUntwist
  invFun := toUntwist
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma toUntwist_ofUntwist (g : G) : (ofUntwist g).toUntwist = g := rfl

@[simp] lemma ofUntwist_toUntwist (x : Untwist G) : ofUntwist x.toUntwist = x := rfl

@[simp, grind =] lemma equiv_apply (g : G) : equiv g = ofUntwist g := rfl

@[simp, grind =] lemma equiv_symm_apply (x : Untwist G) : equiv.symm x = x.toUntwist := rfl

/-- `Finite` instance on `Untwist G` inherited from `G`. -/
@[expose]
instance instFinite [Finite G] : Finite (Untwist G) := Finite.of_equiv G equiv

/-- `Fintype` instance on `Untwist G` inherited from `G`. -/
instance instFintype [Fintype G] : Fintype (Untwist G) := Fintype.ofEquiv G equiv

/-- `Inhabited` instance on `Untwist G` inherited from `G`. -/
instance instInhabited [Inhabited G] : Inhabited (Untwist G) := ⟨ofUntwist default⟩

/-- `Nonempty` instance on `Untwist G` inherited from `G`. -/
@[expose]
instance instNonempty [Nonempty G] : Nonempty (Untwist G) := Nonempty.map ofUntwist ‹Nonempty G›

/-- `Nontrivial` instance on `Untwist G` inherited from `G`. -/
@[expose]
instance instNontrivial [Nontrivial G] : Nontrivial (Untwist G) := equiv.symm.nontrivial

/-- `Subsingleton` instance on `Untwist G` inherited from `G`. -/
@[expose]
instance instSubsingleton [Subsingleton G] : Subsingleton (Untwist G) :=
  equiv.symm.injective.subsingleton

/-- `DecidableEq` instance on `Untwist G` inherited from `G`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (Untwist G) :=
  fun x y ↦ decidable_of_iff (x.toUntwist = y.toUntwist) Untwist.ext_iff.symm

end Carrier

section Semigroup

variable {G : Type*} [HomSemigroup G]

/-- Untwisted associative multiplication `x * y = ofUntwist (homTwist.symm (xy))` on `Untwist G`. -/
instance instSemigroup : Semigroup (Untwist G) where
  mul x y := ofUntwist (homTwist.symm (x.toUntwist * y.toUntwist))
  mul_assoc x y z := Untwist.ext <| by
    change homTwist.symm (homTwist.symm (x.toUntwist * y.toUntwist) * z.toUntwist) =
      homTwist.symm (x.toUntwist * homTwist.symm (y.toUntwist * z.toUntwist))
    congr 1
    rw [HomSemigroup.homTwist_symm_mul, HomSemigroup.homTwist_symm_mul,
      HomSemigroup.homTwist_symm_mul_assoc]

@[simp, grind =]
lemma toUntwist_mul (x y : Untwist G) :
    (x * y).toUntwist = homTwist.symm x.toUntwist * homTwist.symm y.toUntwist :=
  map_mul homTwist.symm x.toUntwist y.toUntwist

/-- Explicit untwisted product formula on `Untwist G`. -/
theorem ofUntwist_homTwist_symm_mul (g h : G) :
    ofUntwist (homTwist.symm (g * h)) = ofUntwist g * ofUntwist h :=
  rfl

@[simp, grind =]
lemma ofUntwist_mul_homTwist_symm (g h : G) :
    ofUntwist (homTwist.symm g * homTwist.symm h) = ofUntwist g * ofUntwist h := by
  rw [← HomSemigroup.homTwist_symm_mul, ofUntwist_homTwist_symm_mul]

/-- Recovering the Hom-semigroup product on `G` from the untwisted `Semigroup` product on
`Untwist G`. -/
theorem mul_eq_homTwist_untwistMul (g h : G) :
    g * h = homTwist (toUntwist (ofUntwist g * ofUntwist h)) := by
  change g * h = homTwist (homTwist.symm (g * h))
  exact (homTwist.apply_symm_apply (g * h)).symm

/-- Multiplicative cancellation transfers from `G` to `Untwist G`. -/
@[expose]
instance instIsCancelMul [IsCancelMul G] : IsCancelMul (Untwist G) where
  mul_left_cancel _ _ _ h := Untwist.ext <|
    mul_left_cancel (homTwist.symm.injective (congrArg toUntwist h))
  mul_right_cancel _ _ _ h := Untwist.ext <|
    mul_right_cancel (homTwist.symm.injective (congrArg toUntwist h))

end Semigroup

/-- Canonical multiplicative automorphism of `Untwist G` induced by `homTwist`. -/
@[expose]
def aut (G : Type*) [HomSemigroup G] : Untwist G ≃* Untwist G where
  toFun x := ofUntwist (homTwist x.toUntwist)
  invFun x := ofUntwist (homTwist.symm x.toUntwist)
  left_inv x := Untwist.ext (homTwist.symm_apply_apply x.toUntwist)
  right_inv x := Untwist.ext (homTwist.apply_symm_apply x.toUntwist)
  map_mul' x y := Untwist.ext <| by
    simp only [toUntwist_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]

section AutSimp

variable {G : Type*} [HomSemigroup G]

@[simp, grind =]
lemma toUntwist_aut (x : Untwist G) : (aut G x).toUntwist = homTwist x.toUntwist := rfl

@[simp, grind =]
lemma toUntwist_aut_symm (x : Untwist G) :
    ((aut G).symm x).toUntwist = homTwist.symm x.toUntwist := rfl

@[simp, grind =]
lemma aut_ofUntwist (g : G) : aut G (ofUntwist g) = ofUntwist (homTwist g) := rfl

@[simp, grind =]
lemma aut_symm_ofUntwist (g : G) :
    (aut G).symm (ofUntwist g) = ofUntwist (homTwist.symm g) := rfl

end AutSimp

section MonoidAndGroup

/-- Untwisting a `HomMonoid G` yields an ordinary `Monoid (Untwist G)` with unit `ofUntwist 1`. -/
instance instMonoid {G : Type*} [HomMonoid G] : Monoid (Untwist G) where
  one := ofUntwist 1
  one_mul x := Untwist.ext <| by
    change homTwist.symm (1 * x.toUntwist) = x.toUntwist
    rw [hom_one_mul, MulEquiv.symm_apply_apply]
  mul_one x := Untwist.ext <| by
    change homTwist.symm (x.toUntwist * 1) = x.toUntwist
    rw [hom_mul_one, MulEquiv.symm_apply_apply]

@[simp, grind =]
lemma toUntwist_one {G : Type*} [HomMonoid G] : (1 : Untwist G).toUntwist = 1 := rfl

@[simp, grind =]
lemma ofUntwist_one {G : Type*} [HomMonoid G] : ofUntwist (1 : G) = 1 := rfl

/-- Untwisting a `HomGroup G` yields an ordinary `Group (Untwist G)` with `1 = ofUntwist 1` and
`x⁻¹ = ofUntwist x.toUntwist⁻¹`. -/
instance instGroup {G : Type*} [HomGroup G] : Group (Untwist G) where
  inv x := ofUntwist x.toUntwist⁻¹
  inv_mul_cancel x := Untwist.ext <| by
    change homTwist.symm (x.toUntwist⁻¹ * x.toUntwist) = 1
    rw [hom_inv_mul, homTwist_symm_one]

@[simp, grind =]
lemma toUntwist_inv {G : Type*} [HomGroup G] (x : Untwist G) :
    (x⁻¹).toUntwist = x.toUntwist⁻¹ := rfl

@[simp, grind =]
lemma ofUntwist_inv {G : Type*} [HomGroup G] (g : G) :
    (ofUntwist g)⁻¹ = ofUntwist g⁻¹ := rfl

/-- Round-trip multiplicative isomorphism `H ≃* Untwist (YauTwist α)` recovering a semigroup `H`
from its Yau twist. -/
@[expose]
def yauTwistMulEquiv {H : Type*} [Semigroup H] (α : H ≃* H) :
    H ≃* Untwist (YauTwist α) where
  toFun h := ofUntwist (YauTwist.ofTwist (α := α) h)
  invFun x := x.toUntwist.toTwist
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' h₁ h₂ := Untwist.ext <| YauTwist.ext <| by
    simp only [toUntwist_mul, YauTwist.homTwist_symm_ofTwist, YauTwist.toTwist_mul,
      ← map_mul, MulEquiv.apply_symm_apply]

@[simp, grind =]
lemma yauTwistMulEquiv_apply {H : Type*} [Semigroup H] (α : H ≃* H) (h : H) :
    yauTwistMulEquiv α h = ofUntwist (YauTwist.ofTwist (α := α) h) := rfl

@[simp, grind =]
lemma yauTwistMulEquiv_symm_apply {H : Type*} [Semigroup H] (α : H ≃* H)
    (x : Untwist (YauTwist α)) :
    (yauTwistMulEquiv α).symm x = x.toUntwist.toTwist := rfl

/-- `yauTwistMulEquiv α` intertwines `α` on `H` with `Untwist.aut (YauTwist α)`. -/
theorem yauTwistMulEquiv_aut {H : Type*} [Semigroup H] (α : H ≃* H) (h : H) :
    aut (YauTwist α) (yauTwistMulEquiv α h) = yauTwistMulEquiv α (α h) :=
  rfl

end MonoidAndGroup

end Untwist

/-! ### 5. Hom-Group Criteria on `HomSemigroup`, Canonical Instances, and Benchmarks -/

/-- Predicate on a `HomSemigroup G` asserting that `(G, *, homTwist)` admits a Hom-unit `one` and
two-sided Hom-inverses making it a Hom-group. -/
@[expose]
def HomSemigroup.IsHomGroupOn (G : Type*) [HomSemigroup G] : Prop :=
  ∃ one : G, (∀ g : G, g * one = homTwist g ∧ one * g = homTwist g) ∧
    ∀ g : G, ∃ inv : G, g * inv = one ∧ inv * g = one

/-- Definitional unfolding of `HomSemigroup.IsHomGroupOn`. -/
theorem HomSemigroup.isHomGroupOn_def (G : Type*) [HomSemigroup G] :
    HomSemigroup.IsHomGroupOn G =
      (∃ one : G, (∀ g : G, g * one = homTwist g ∧ one * g = homTwist g) ∧
        ∀ g : G, ∃ inv : G, g * inv = one ∧ inv * g = one) :=
  rfl

/-- Logical characterization of `HomSemigroup.IsHomGroupOn`. -/
@[grind =]
theorem HomSemigroup.isHomGroupOn_iff {G : Type*} [HomSemigroup G] :
    HomSemigroup.IsHomGroupOn G ↔
      ∃ one : G, (∀ g : G, g * one = homTwist g ∧ one * g = homTwist g) ∧
        ∀ g : G, ∃ inv : G, g * inv = one ∧ inv * g = one :=
  Iff.rfl

/-- Every `HomGroup G` satisfies `HomSemigroup.IsHomGroupOn G`. -/
theorem HomGroup.isHomGroupOn (G : Type*) [HomGroup G] : HomSemigroup.IsHomGroupOn G :=
  ⟨1, fun g ↦ ⟨hom_mul_one g, hom_one_mul g⟩, fun g ↦ ⟨g⁻¹, hom_mul_inv g, hom_inv_mul g⟩⟩

/-- Promote a `HomSemigroup G` satisfying `HomSemigroup.IsHomGroupOn G` to `HomGroup G`. -/
@[expose, instance_reducible]
noncomputable def HomGroup.ofIsHomGroupOn {G : Type*} [HomSemigroup G]
    (h : HomSemigroup.IsHomGroupOn G) : HomGroup G where
  toOne := ⟨Classical.choose h⟩
  toInv := ⟨fun g ↦ Classical.choose ((Classical.choose_spec h).2 g)⟩
  hom_mul_one' g := ((Classical.choose_spec h).1 g).1
  hom_one_mul' g := ((Classical.choose_spec h).1 g).2
  hom_mul_inv' g := (Classical.choose_spec ((Classical.choose_spec h).2 g)).1
  hom_inv_mul' g := (Classical.choose_spec ((Classical.choose_spec h).2 g)).2

/-- In any `HomSemigroup G`, a left Hom-unit fixed by `homTwist` together with a left Hom-inverse
map automatically satisfies right Hom-unitarity and right Hom-invertibility. -/
theorem HomSemigroup.rightUnit_and_rightInv_of_left {G : Type*} [HomSemigroup G] {one : G}
    (hone : ∀ g : G, one * g = homTwist g) (htwist : homTwist one = one)
    (invFn : G → G) (hinv : ∀ g : G, invFn g * g = one) :
    (∀ g : G, g * one = homTwist g) ∧ ∀ g : G, g * invFn g = one := by
  let uOne : One (Untwist G) := ⟨Untwist.ofUntwist one⟩
  let uInv : Inv (Untwist G) := ⟨fun x ↦ Untwist.ofUntwist (invFn x.toUntwist)⟩
  have hsymm_one : (homTwist : G ≃* G).symm one = one := by
    have h := congrArg (homTwist (G := G)).symm htwist
    rw [MulEquiv.symm_apply_apply] at h
    exact h.symm
  let grp : Group (Untwist G) :=
    @Group.ofLeftAxioms (Untwist G) inferInstance uInv uOne mul_assoc
      (fun x ↦ Untwist.ext <| by
        change homTwist.symm (one * x.toUntwist) = x.toUntwist
        rw [hone, MulEquiv.symm_apply_apply])
      (fun x ↦ Untwist.ext <| by
        change homTwist.symm (invFn x.toUntwist * x.toUntwist) = one
        rw [hinv x.toUntwist, hsymm_one])
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · have hmul : (Untwist.ofUntwist g * Untwist.ofUntwist one).toUntwist = g :=
      congrArg Untwist.toUntwist (@Monoid.mul_one (Untwist G) grp.toMonoid (Untwist.ofUntwist g))
    have hmul' : homTwist.symm (g * one) = g := hmul
    simpa only [MulEquiv.apply_symm_apply] using congrArg (homTwist (G := G)) hmul'
  · have hmul : (Untwist.ofUntwist g * Untwist.ofUntwist (invFn g)).toUntwist = one :=
      congrArg Untwist.toUntwist (@mul_inv_cancel (Untwist G) grp (Untwist.ofUntwist g))
    have hmul' : homTwist.symm (g * invFn g) = one := hmul
    have h2 := congrArg (homTwist (G := G)) hmul'
    rwa [MulEquiv.apply_symm_apply, htwist] at h2

/-- Promote a `HomSemigroup G` equipped with a left Hom-unit fixed by `homTwist` and left
Hom-inverses to a `HomGroup G` by untwisting to `Group.ofLeftAxioms` on `Untwist G`. -/
@[expose, instance_reducible]
noncomputable def HomGroup.ofLeftUnitLeftInv {G : Type*} [HomSemigroup G] {one : G}
    (hone : ∀ g : G, one * g = homTwist g) (htwist : homTwist one = one)
    (hinv : ∀ g : G, ∃ inv : G, inv * g = one) : HomGroup G where
  toOne := ⟨one⟩
  toInv := ⟨fun g ↦ Classical.choose (hinv g)⟩
  hom_mul_one' g :=
    (HomSemigroup.rightUnit_and_rightInv_of_left hone htwist (fun x ↦ Classical.choose (hinv x))
      (fun x ↦ Classical.choose_spec (hinv x))).1 g
  hom_one_mul' := hone
  hom_mul_inv' g :=
    (HomSemigroup.rightUnit_and_rightInv_of_left hone htwist (fun x ↦ Classical.choose (hinv x))
      (fun x ↦ Classical.choose_spec (hinv x))).2 g
  hom_inv_mul' g := Classical.choose_spec (hinv g)

/-- A `HomSemigroup G` is a Hom-group if and only if it admits a left Hom-unit fixed by `homTwist`
together with left Hom-inverses. -/
theorem HomSemigroup.isHomGroupOn_iff_exists_leftUnit_leftInv {G : Type*} [HomSemigroup G] :
    HomSemigroup.IsHomGroupOn G ↔
      ∃ one : G, (∀ g : G, one * g = homTwist g) ∧ homTwist one = one ∧
        ∀ g : G, ∃ inv : G, inv * g = one := by
  constructor
  · intro h
    let hg : HomGroup G := HomGroup.ofIsHomGroupOn h
    exact ⟨hg.toOne.one, @hom_one_mul G hg.toHomMonoid, @homTwist_one G hg.toHomMonoid,
      fun g ↦ ⟨hg.toInv.inv g, @hom_inv_mul G hg g⟩⟩
  · rintro ⟨one, hone, htwist, hinv⟩
    let hg : HomGroup G := HomGroup.ofLeftUnitLeftInv hone htwist hinv
    exact ⟨hg.toOne.one,
      fun g ↦ ⟨@hom_mul_one G hg.toHomMonoid g, @hom_one_mul G hg.toHomMonoid g⟩,
      fun g ↦ ⟨hg.toInv.inv g, @hom_mul_inv G hg g, @hom_inv_mul G hg g⟩⟩

/-- Every nonempty finite cancellative `HomSemigroup` admits a left Hom-unit fixed by `homTwist`
and left Hom-inverses. -/
theorem HomSemigroup.exists_leftUnit_leftInv_of_finite_cancel (G : Type*) [HomSemigroup G]
    [Finite G] [Nonempty G] [IsCancelMul G] :
    ∃ one : G, (∀ g : G, one * g = homTwist g) ∧ homTwist one = one ∧
      ∀ g : G, ∃ inv : G, inv * g = one := by
  let a : Untwist G := Classical.arbitrary (Untwist G)
  have hsurj_right : ∀ y : Untwist G, Function.Surjective (· * y) := fun y ↦
    Finite.surjective_of_injective fun _ _ h ↦ mul_right_cancel h
  have hsurj_left : Function.Surjective (a * ·) :=
    Finite.surjective_of_injective fun _ _ h ↦ mul_left_cancel h
  obtain ⟨e, hea⟩ := hsurj_right a a
  change e * a = a at hea
  have he_left : ∀ x : Untwist G, e * x = x := fun x ↦ by
    obtain ⟨c, hc⟩ := hsurj_left x
    change a * c = x at hc
    rw [← hc, ← mul_assoc, hea]
  have haut_e : Untwist.aut G e = e := by
    apply mul_right_cancel (b := Untwist.aut G e)
    rw [← map_mul, he_left e, he_left (Untwist.aut G e)]
  have htwist_e : homTwist e.toUntwist = e.toUntwist :=
    congrArg Untwist.toUntwist haut_e
  refine ⟨e.toUntwist, fun g ↦ ?_, htwist_e, fun g ↦ ?_⟩
  · have hx : homTwist.symm (e.toUntwist * g) = g :=
      congrArg Untwist.toUntwist (he_left (Untwist.ofUntwist g))
    simpa only [MulEquiv.apply_symm_apply] using congrArg (homTwist (G := G)) hx
  · obtain ⟨y, hy⟩ := hsurj_right (Untwist.ofUntwist g) e
    have hy' : homTwist.symm (y.toUntwist * g) = e.toUntwist :=
      congrArg Untwist.toUntwist hy
    refine ⟨y.toUntwist, ?_⟩
    have h2 := congrArg (homTwist (G := G)) hy'
    rwa [MulEquiv.apply_symm_apply, htwist_e] at h2

/-- Any nonempty finite cancellative `HomSemigroup G` carries a canonical `HomGroup G` structure. -/
@[expose, instance_reducible]
noncomputable def HomGroup.ofFiniteCancel (G : Type*) [HomSemigroup G] [Finite G] [Nonempty G]
    [IsCancelMul G] : HomGroup G :=
  HomGroup.ofLeftUnitLeftInv
    (one := Classical.choose (HomSemigroup.exists_leftUnit_leftInv_of_finite_cancel G))
    (Classical.choose_spec (HomSemigroup.exists_leftUnit_leftInv_of_finite_cancel G)).1
    (Classical.choose_spec (HomSemigroup.exists_leftUnit_leftInv_of_finite_cancel G)).2.1
    (Classical.choose_spec (HomSemigroup.exists_leftUnit_leftInv_of_finite_cancel G)).2.2

/-- A nonempty finite `HomSemigroup G` admits a Hom-group structure if and only if multiplication
on `G` is left and right cancellative. -/
theorem HomSemigroup.isHomGroupOn_iff_isCancelMul {G : Type*} [HomSemigroup G] [Finite G]
    [Nonempty G] :
    HomSemigroup.IsHomGroupOn G ↔ IsCancelMul G := by
  constructor
  · intro h
    let hg : HomGroup G := HomGroup.ofIsHomGroupOn h
    exact @HomGroup.instIsCancelMul G hg
  · intro _
    exact HomSemigroup.isHomGroupOn_iff_exists_leftUnit_leftInv.mpr
      (HomSemigroup.exists_leftUnit_leftInv_of_finite_cancel G)

/-! ### 6. Trivial Unit, Binary Products, and Non-Associative Benchmark -/

/-- The trivial group `PUnit` carries a unique `HomSemigroup` structure. -/
instance PUnit.instHomSemigroup : HomSemigroup PUnit.{u + 1} where
  toMul := inferInstance
  homTwist := MulEquiv.refl PUnit
  hom_mul_assoc' _ _ _ := rfl

/-- The trivial group `PUnit` carries a unique `HomMonoid` structure. -/
instance PUnit.instHomMonoid : HomMonoid PUnit.{u + 1} where
  toOne := inferInstance
  hom_mul_one' _ := rfl
  hom_one_mul' _ := rfl

/-- The trivial group `PUnit` carries a unique `HomGroup` structure. -/
instance PUnit.instHomGroup : HomGroup PUnit.{u + 1} where
  toInv := inferInstance
  hom_mul_inv' _ := rfl
  hom_inv_mul' _ := rfl

namespace Prod

section HomSemigroup

variable {G : Type u} {H : Type v} [HomSemigroup G] [HomSemigroup H]

/-- Coordinatewise `HomSemigroup` structure on `G × H`. -/
instance instHomSemigroup : HomSemigroup (G × H) where
  toMul := inferInstance
  homTwist :=
    { toFun := fun p ↦ (homTwist p.1, homTwist p.2)
      invFun := fun p ↦ (homTwist.symm p.1, homTwist.symm p.2)
      left_inv := fun p ↦ Prod.ext (homTwist.symm_apply_apply p.1) (homTwist.symm_apply_apply p.2)
      right_inv := fun p ↦ Prod.ext (homTwist.apply_symm_apply p.1) (homTwist.apply_symm_apply p.2)
      map_mul' := fun p q ↦ Prod.ext (map_mul homTwist p.1 q.1) (map_mul homTwist p.2 q.2) }
  hom_mul_assoc' x y z := Prod.ext (hom_mul_assoc x.1 y.1 z.1) (hom_mul_assoc x.2 y.2 z.2)

@[simp, grind =] lemma fst_homTwist (p : G × H) : (homTwist p).1 = homTwist p.1 := rfl

@[simp, grind =] lemma snd_homTwist (p : G × H) : (homTwist p).2 = homTwist p.2 := rfl

@[simp, grind =]
lemma mk_homTwist (g : G) (h : H) : homTwist (g, h) = (homTwist g, homTwist h) := rfl

@[simp, grind =]
lemma fst_homTwist_symm (p : G × H) : (homTwist.symm p).1 = homTwist.symm p.1 := rfl

@[simp, grind =]
lemma snd_homTwist_symm (p : G × H) : (homTwist.symm p).2 = homTwist.symm p.2 := rfl

@[simp, grind =]
lemma mk_homTwist_symm (g : G) (h : H) :
    homTwist.symm (g, h) = (homTwist.symm g, homTwist.symm h) := rfl

end HomSemigroup

/-- Coordinatewise `HomMonoid` structure on `G × H`. -/
instance instHomMonoid {G : Type u} {H : Type v} [HomMonoid G] [HomMonoid H] :
    HomMonoid (G × H) where
  toOne := inferInstance
  hom_mul_one' p := Prod.ext (hom_mul_one p.1) (hom_mul_one p.2)
  hom_one_mul' p := Prod.ext (hom_one_mul p.1) (hom_one_mul p.2)

/-- Coordinatewise `HomGroup` structure on `G × H`. -/
instance instHomGroup {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] :
    HomGroup (G × H) where
  toInv := inferInstance
  hom_mul_inv' p := Prod.ext (hom_mul_inv p.1) (hom_mul_inv p.2)
  hom_inv_mul' p := Prod.ext (hom_inv_mul p.1) (hom_inv_mul p.2)

end Prod

/-- Yau-twisting `Multiplicative ℤ` by inversion (`a * b = -(a + b)` additively) produces a
nontrivial `HomGroup` whose multiplication is genuinely non-associative. -/
theorem YauTwist.exists_mul_assoc_ne_intNeg :
    ∃ x y z : YauTwist (MulEquiv.inv (Multiplicative ℤ)), x * (y * z) ≠ (x * y) * z := by
  refine ⟨.ofTwist (Multiplicative.ofAdd 1), .ofTwist (Multiplicative.ofAdd 0),
    .ofTwist (Multiplicative.ofAdd 0), ?_⟩
  intro h
  have h' : Multiplicative.toAdd (YauTwist.toTwist
      (YauTwist.ofTwist (α := MulEquiv.inv (Multiplicative ℤ)) (Multiplicative.ofAdd 1) *
        (YauTwist.ofTwist (Multiplicative.ofAdd 0) *
          YauTwist.ofTwist (Multiplicative.ofAdd 0)))) =
      Multiplicative.toAdd (YauTwist.toTwist
        ((YauTwist.ofTwist (α := MulEquiv.inv (Multiplicative ℤ)) (Multiplicative.ofAdd 1) *
          YauTwist.ofTwist (Multiplicative.ofAdd 0)) *
          YauTwist.ofTwist (Multiplicative.ofAdd 0))) :=
    congrArg (fun w ↦ Multiplicative.toAdd w.toTwist) h
  simp only [YauTwist.toTwist_mul, MulEquiv.inv_apply, toAdd_inv, toAdd_mul, toAdd_ofAdd] at h'
  omega

/-- Benchmark witness confirming that `HomGroup` strictly generalizes ordinary associative groups:
there exists a nontrivial `HomGroup` whose binary operation is not associative. -/
theorem HomGroup.exists_nontrivial_not_mul_assoc :
    ∃ (G : Type) (_ : HomGroup G) (_ : Nontrivial G), ∃ x y z : G, x * (y * z) ≠ (x * y) * z :=
  ⟨YauTwist (MulEquiv.inv (Multiplicative ℤ)), inferInstance, inferInstance,
    YauTwist.exists_mul_assoc_ne_intNeg⟩

end PaperLib
