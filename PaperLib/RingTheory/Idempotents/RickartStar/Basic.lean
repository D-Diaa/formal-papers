module

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.Data.ZMod.Defs
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse

import PaperLib.RingTheory.CoreInverse.StarPenrose

/-!
# Bundled Star Projections and Rickart $*$-Rings

This module introduces bundled $*$-projections (`PaperLib.StarRing.StarProjection`) with their
canonical partial order ($p \le q \iff p q = p$), bounded order, orthocomplementation
($p^{\mathrm{c}} = 1 - p$), orthogonal sums, and relative differences; defines Rickart $*$-rings
(`PaperLib.StarRing.IsRickartStarRing`) and left/right projections (`PaperLib.StarRing.leftProj`,
`PaperLib.StarRing.rightProj`); develops the Berberian projection calculus, properness of the
involution, and permanence properties; and proves annihilation, semi-invariance, and commutativity
preservation under `IsLUB` and `IsGLB` in `PaperLib.StarRing.StarProjection A`. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.StarRing.StarProjection`, `PaperLib.StarRing.StarProjection.instPartialOrder`,
  `PaperLib.StarRing.StarProjection.instBoundedOrder`,
  `PaperLib.StarRing.StarProjection.instCompl`, `PaperLib.StarRing.StarProjection.complOrderIso`,
  `PaperLib.StarRing.StarProjection.orthAdd`, `PaperLib.StarRing.StarProjection.sdiffOfLE`,
  `PaperLib.StarRingEquiv.starProjectionOrderIso`: bundled $*$-projections, bounded
  orthocomplemented poset structure, orthogonal sums, relative differences, and $*$-ring
  equivalence order isomorphisms.
- `PaperLib.StarRing.IsRickartStarRing`, `PaperLib.StarRing.leftProj`,
  `PaperLib.StarRing.rightProj`: Rickart $*$-ring class and chosen left/right projections
  $\mathrm{LP}(a)$ and $\mathrm{RP}(a)$.

## Main results

- `PaperLib.StarRing.isRickartStarRing_iff_rightAnnihilator`,
  `PaperLib.StarRing.existsUnique_leftProj`, `PaperLib.StarRing.existsUnique_rightProj`:
  left–right symmetry of the Rickart $*$-ring axiom and uniqueness of $\mathrm{LP}(a)$ and
  $\mathrm{RP}(a)$.
- `PaperLib.StarRing.mul_rightProj`, `PaperLib.StarRing.leftProj_mul`,
  `PaperLib.StarRing.rightProj_star`, `PaperLib.StarRing.leftProj_star`,
  `PaperLib.StarRing.mul_coe_eq_self_iff_rightProj_le`,
  `PaperLib.StarRing.coe_mul_eq_self_iff_leftProj_le`,
  `PaperLib.StarRing.mul_coe_eq_zero_iff_le_compl_rightProj`,
  `PaperLib.StarRing.coe_mul_eq_zero_iff_le_compl_leftProj`,
  `PaperLib.StarRing.rightProj_mul_of_le`, `PaperLib.StarRing.leftProj_mul_of_le`,
  `PaperLib.StarRing.star_mul_self_eq_iff_eq_leftProj_mul`,
  `PaperLib.StarRing.mul_star_self_eq_iff_eq_mul_rightProj`: core Berberian projection calculus.
- `PaperLib.StarRing.IsRickartStarRing.toIsProperStar`,
  `PaperLib.StarRingEquiv.isRickartStarRing_iff`, `PaperLib.Prod.instIsRickartStarRing`,
  `PaperLib.Pi.instIsRickartStarRing`, `PaperLib.StarRing.IsRickartStarRing.of_noZeroDivisors`,
  `PaperLib.Int.instIsRickartStarRing`, `PaperLib.ZMod.not_isRickartStarRing_four`: properness,
  permanence, and the $\mathbb{Z}/4\mathbb{Z}$ separation witness.
- `PaperLib.StarRing.StarProjection.mul_coe_eq_zero_of_isLUB`,
  `PaperLib.StarRing.StarProjection.coe_mul_eq_zero_of_isLUB`,
  `PaperLib.StarRing.StarProjection.mul_self_eq_mul_right_of_isLUB`,
  `PaperLib.StarRing.StarProjection.mul_self_eq_mul_left_of_isLUB`,
  `PaperLib.StarRing.StarProjection.commute_of_isLUB`,
  `PaperLib.StarRing.StarProjection.isLUB_image_compl_of_isGLB`,
  `PaperLib.StarRing.StarProjection.mul_self_eq_mul_right_of_isGLB`,
  `PaperLib.StarRing.StarProjection.mul_self_eq_mul_left_of_isGLB`,
  `PaperLib.StarRing.StarProjection.commute_of_isGLB`: annihilation, semi-invariance, and
  commutativity under `IsLUB` and `IsGLB`.

## Implementation notes

- All public declarations live inside `namespace PaperLib` with plain `public section`, exposing
  the computational API definitions (`complOrderIso`, `orthAdd`, `sdiffOfLE`,
  `PaperLib.StarRingEquiv.starProjectionOrderIso`) alongside the exposed-by-default structure
  `PaperLib.StarRing.StarProjection` and its typeclass instances (`instCoeOut`, `instZero`,
  `instInhabited`, `instOne`, `instPartialOrder`, `instBoundedOrder`, `instCompl`), while keeping
  `PaperLib.StarRing.IsRickartStarRing` and the noncomputable projections `leftProj`, `rightProj`
  encapsulated behind `_iff` and `_def` API lemmas.
- `PaperLib.StarRing.IsRickartStarRing.toIsProperStar` is declared as a `scoped` instance
  (priority `100`, scoped to `PaperLib.StarRing.IsRickartStarRing`) alongside the `scoped`
  $*$-ring instances on `ZMod n` (scoped to `PaperLib.StarRing`) so that it does not pollute
  global typeclass search on Mathlib's `IsProperStar`.

## References

- I. Kaplansky, *Rings of Operators*, University of Chicago lecture notes (1956); W. A. Benjamin,
  1968.
- S. K. Berberian, *Baer $*$-Rings*, Grundlehren der mathematischen Wissenschaften 195, Springer,
  1972, doi:10.1007/978-3-642-15071-5.
-/

public section

namespace PaperLib

/-! ### Part 1: Bundled Star Projections -/

namespace StarRing

/-- Bundled $*$-projection (self-adjoint idempotent) in a multiplicative type with involution. -/
@[ext]
structure StarProjection (A : Type*) [Mul A] [Star A] where
  /-- The underlying element of $A$. -/
  val : A
  /-- Proof that `val` is a $*$-projection ($p^2 = p$ and $p^* = p$). -/
  isStarProjection : IsStarProjection val

attribute [coe] StarProjection.val

namespace StarProjection

section MulStar

variable {A : Type*} [Mul A] [Star A]

/-- Coercion from `StarProjection A` to the ambient carrier `A`. -/
instance instCoeOut : CoeOut (StarProjection A) A := ⟨StarProjection.val⟩

/-- Coercion from `StarProjection A` to `A` is injective. -/
theorem coe_injective : Function.Injective ((↑) : StarProjection A → A) := fun _ _ h ↦
  StarProjection.ext h

@[simp, grind =] theorem coe_inj {p q : StarProjection A} : (p : A) = q ↔ p = q :=
  coe_injective.eq_iff

@[simp] theorem coe_mk (x : A) (hx : IsStarProjection x) :
    ((⟨x, hx⟩ : StarProjection A) : A) = x := rfl

/-- Every bundled $*$-projection is an idempotent element of $A$. -/
theorem isIdempotentElem (p : StarProjection A) : IsIdempotentElem (p : A) :=
  p.isStarProjection.isIdempotentElem

/-- Every bundled $*$-projection is a self-adjoint element of $A$. -/
theorem isSelfAdjoint (p : StarProjection A) : IsSelfAdjoint (p : A) :=
  p.isStarProjection.isSelfAdjoint

/-- Idempotence of a bundled $*$-projection: $p \cdot p = p$. -/
@[simp, grind =] theorem mul_self (p : StarProjection A) : (p : A) * p = p := p.isIdempotentElem.eq

/-- Self-adjointness of a bundled $*$-projection: $p^* = p$. -/
@[simp, grind =] theorem star_coe (p : StarProjection A) : star (p : A) = p :=
  p.isSelfAdjoint.star_eq

end MulStar

section MonoidZeroOne

/-- Positive powers of a bundled $*$-projection in a monoid equal the projection itself. -/
theorem pow_succ_eq {A : Type*} [Monoid A] [Star A] (p : StarProjection A) (n : ℕ) :
    (p : A) ^ (n + 1) = p := p.isStarProjection.pow_succ_eq n

/-- The zero $*$-projection $0 \in A$. -/
instance instZero {A : Type*} [NonUnitalNonAssocSemiring A] [StarAddMonoid A] :
    Zero (StarProjection A) := ⟨⟨0, .zero A⟩⟩

@[simp, grind =] theorem coe_zero {A : Type*} [NonUnitalNonAssocSemiring A] [StarAddMonoid A] :
    ((0 : StarProjection A) : A) = 0 := rfl

/-- `StarProjection A` is inhabited by $0$. -/
instance instInhabited {A : Type*} [NonUnitalNonAssocSemiring A] [StarAddMonoid A] :
    Inhabited (StarProjection A) := ⟨0⟩

/-- The identity $*$-projection $1 \in A$. -/
instance instOne {A : Type*} [MulOneClass A] [StarMul A] : One (StarProjection A) :=
  ⟨⟨1, .one A⟩⟩

@[simp, grind =] theorem coe_one {A : Type*} [MulOneClass A] [StarMul A] :
    ((1 : StarProjection A) : A) = 1 := rfl

end MonoidZeroOne

section SemigroupOrder

variable {A : Type*} [Semigroup A] [StarMul A]

/-- Canonical partial order on `StarProjection A` defined by $p \le q \iff p q = p$. -/
instance instPartialOrder : PartialOrder (StarProjection A) where
  le p q := (p : A) * (q : A) = p
  le_refl p := p.mul_self
  le_trans p q r hpq hqr := by
    calc (p : A) * r = ((p : A) * q) * r := by rw [hpq]
      _ = (p : A) * ((q : A) * r) := mul_assoc _ _ _
      _ = (p : A) * q := by rw [hqr]
      _ = p := hpq
  le_antisymm p q hpq hqp := by
    apply StarProjection.ext
    have hpq' : (p : A) * q = q := by
      simpa only [star_mul, p.star_coe, q.star_coe] using congrArg star hqp
    exact hpq.symm.trans hpq'

/-- Definitional equality for the partial order on `StarProjection A`. -/
theorem le_def {p q : StarProjection A} : (p ≤ q) = ((p : A) * (q : A) = p) := rfl

/-- Characterization of $p \le q$ by left absorption $p q = p$. -/
@[grind =] theorem le_iff_mul_eq_left {p q : StarProjection A} :
    p ≤ q ↔ (p : A) * (q : A) = p := Iff.rfl

/-- Characterization of $p \le q$ by right absorption $q p = p$. -/
theorem le_iff_mul_eq_right {p q : StarProjection A} : p ≤ q ↔ (q : A) * (p : A) = p := by
  rw [le_def, ← star_inj, star_mul, p.star_coe, q.star_coe]

/-- Comparable $*$-projections commute: if $p \le q$, then $p q = q p$. -/
theorem commute_of_le {p q : StarProjection A} (h : p ≤ q) : Commute (p : A) (q : A) := by
  change (p : A) * q = q * p; rw [le_def.mp h, le_iff_mul_eq_right.mp h]

end SemigroupOrder

section RingOrthocomplement

variable {A : Type*} [Ring A] [_root_.StarRing A]

/-- Bounded order structure on `StarProjection A` with $\bot = 0$ and $\top = 1$. -/
instance instBoundedOrder : BoundedOrder (StarProjection A) where
  bot := 0; bot_le p := zero_mul (p : A); top := 1; le_top p := mul_one (p : A)

@[simp, grind =] theorem coe_bot : ((⊥ : StarProjection A) : A) = 0 := rfl

@[simp, grind =] theorem coe_top : ((⊤ : StarProjection A) : A) = 1 := rfl

/-- The bottom $*$-projection equals $0$. -/
theorem bot_eq_zero : (⊥ : StarProjection A) = 0 := rfl

/-- The top $*$-projection equals $1$. -/
theorem top_eq_one : (⊤ : StarProjection A) = 1 := rfl

/-- Orthocomplementation $p^{\mathrm{c}} = 1 - p$ on `StarProjection A`. -/
instance instCompl : Compl (StarProjection A) where
  compl p := ⟨1 - (p : A), p.isStarProjection.one_sub⟩

@[simp, grind =] theorem coe_compl (p : StarProjection A) :
    ((pᶜ : StarProjection A) : A) = 1 - (p : A) := rfl

@[simp] theorem compl_compl (p : StarProjection A) : pᶜᶜ = p := by ext; simp

@[simp] theorem compl_bot : (⊥ : StarProjection A)ᶜ = ⊤ := by ext; simp

@[simp] theorem compl_top : (⊤ : StarProjection A)ᶜ = ⊥ := by ext; simp

/-- Orthocomplementation on `StarProjection A` is injective. -/
theorem compl_injective : Function.Injective (Compl.compl : StarProjection A → StarProjection A) :=
  Function.Involutive.injective compl_compl

/-- If $p \le q$ in `StarProjection A`, then $(1 - q)(1 - p) = 1 - q$. -/
theorem one_sub_mul_one_sub_of_le {p q : StarProjection A} (h : p ≤ q) :
    (1 - (q : A)) * (1 - (p : A)) = 1 - (q : A) := by
  rw [mul_sub, mul_one, sub_mul, one_mul, le_iff_mul_eq_right.mp h, sub_self, sub_zero]

/-- Orthocomplementation reverses order: $p^{\mathrm{c}} \le q^{\mathrm{c}} \iff q \le p$. -/
@[simp, grind =] theorem compl_le_compl_iff {p q : StarProjection A} : pᶜ ≤ qᶜ ↔ q ≤ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ one_sub_mul_one_sub_of_le h⟩
  have h' : qᶜᶜ ≤ pᶜᶜ := one_sub_mul_one_sub_of_le h; rwa [compl_compl, compl_compl] at h'

/-- Order isomorphism `(StarProjection A)ᵒᵈ ≃o StarProjection A` given by $p \mapsto 1 - p$. -/
@[expose] def complOrderIso : (StarProjection A)ᵒᵈ ≃o StarProjection A where
  toFun p := (OrderDual.ofDual p)ᶜ
  invFun p := OrderDual.toDual pᶜ
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' {p q} := by
    change (OrderDual.ofDual p)ᶜ ≤ (OrderDual.ofDual q)ᶜ ↔ p ≤ q; rw [compl_le_compl_iff]; rfl

@[simp] theorem complOrderIso_apply (p : (StarProjection A)ᵒᵈ) :
    complOrderIso p = (OrderDual.ofDual p)ᶜ := rfl

@[simp] theorem complOrderIso_symm_apply (p : StarProjection A) :
    complOrderIso.symm p = OrderDual.toDual pᶜ := rfl

/-- Orthogonality characterization: $p \le q^{\mathrm{c}} \iff p q = 0$. -/
theorem le_compl_iff_mul_eq_zero {p q : StarProjection A} : p ≤ qᶜ ↔ (p : A) * (q : A) = 0 := by
  rw [le_def, coe_compl, mul_sub, mul_one, sub_eq_self]

/-- Symmetry of orthogonality: $p \le q^{\mathrm{c}} \iff q \le p^{\mathrm{c}}$. -/
theorem le_compl_comm {p q : StarProjection A} : p ≤ qᶜ ↔ q ≤ pᶜ := by
  rw [← @compl_le_compl_iff A _ _ qᶜ p, compl_compl]

/-- A $*$-projection is right-orthogonal to its orthocomplement: $p p^{\mathrm{c}} = 0$. -/
theorem mul_compl_self (p : StarProjection A) : (p : A) * ↑pᶜ = 0 :=
  p.isStarProjection.mul_one_sub_self

/-- An orthocomplement is left-orthogonal to its $*$-projection: $p^{\mathrm{c}} p = 0$. -/
theorem compl_mul_self (p : StarProjection A) : (↑pᶜ : A) * (p : A) = 0 :=
  p.isStarProjection.one_sub_mul_self

/-- Orthogonal sum $p + q$ of two $*$-projections satisfying $p q = 0$. -/
@[expose] def orthAdd (p q : StarProjection A) (h : (p : A) * (q : A) = 0) : StarProjection A :=
  ⟨(p : A) + (q : A), p.isStarProjection.add q.isStarProjection h⟩

/-- Definitional unfolding of `PaperLib.StarRing.StarProjection.orthAdd`. -/
theorem orthAdd_def (p q : StarProjection A) (h : (p : A) * (q : A) = 0) :
    orthAdd p q h = ⟨(p : A) + (q : A), p.isStarProjection.add q.isStarProjection h⟩ := rfl

@[simp, grind =] theorem coe_orthAdd (p q : StarProjection A) (h : (p : A) * (q : A) = 0) :
    ((orthAdd p q h : StarProjection A) : A) = (p : A) + (q : A) := rfl

/-- Left summand bound $p \le p \oplus q$ for orthogonal $*$-projections. -/
theorem le_orthAdd_left (p q : StarProjection A) (h : (p : A) * (q : A) = 0) :
    p ≤ orthAdd p q h := by rw [le_def, coe_orthAdd, mul_add, p.mul_self, h, add_zero]

/-- Right summand bound $q \le p \oplus q$ for orthogonal $*$-projections. -/
theorem le_orthAdd_right (p q : StarProjection A) (h : (p : A) * (q : A) = 0) :
    q ≤ orthAdd p q h := by
  have hqp : (q : A) * (p : A) = 0 := by
    simpa only [star_mul, p.star_coe, q.star_coe, star_zero] using congrArg star h
  rw [le_def, coe_orthAdd, mul_add, hqp, q.mul_self, zero_add]

/-- Least-upper-bound universal property of `PaperLib.StarRing.StarProjection.orthAdd`. -/
theorem orthAdd_le {p q r : StarProjection A} (h : (p : A) * (q : A) = 0)
    (hp : p ≤ r) (hq : q ≤ r) : orthAdd p q h ≤ r := by
  rw [le_def, coe_orthAdd, add_mul, le_def.mp hp, le_def.mp hq]

/-- If $p \le q$ in `StarProjection A`, then $q - p$ is a $*$-projection in $A$. -/
theorem isStarProjection_sub_of_le {p q : StarProjection A} (h : p ≤ q) :
    IsStarProjection ((q : A) - (p : A)) :=
  p.isStarProjection.sub_of_mul_eq_left q.isStarProjection (le_def.mp h)

/-- Relative difference $q - p$ as a bundled $*$-projection when $p \le q$. -/
@[expose] def sdiffOfLE {p q : StarProjection A} (h : p ≤ q) : StarProjection A :=
  ⟨(q : A) - (p : A), isStarProjection_sub_of_le h⟩

/-- Definitional unfolding of `PaperLib.StarRing.StarProjection.sdiffOfLE`. -/
theorem sdiffOfLE_def {p q : StarProjection A} (h : p ≤ q) :
    sdiffOfLE h = ⟨(q : A) - (p : A), isStarProjection_sub_of_le h⟩ := rfl

@[simp, grind =] theorem coe_sdiffOfLE {p q : StarProjection A} (h : p ≤ q) :
    ((sdiffOfLE h : StarProjection A) : A) = (q : A) - (p : A) := rfl

/-- The relative difference $q - p$ satisfies $q - p \le q$. -/
theorem sdiffOfLE_le {p q : StarProjection A} (h : p ≤ q) : sdiffOfLE h ≤ q := by
  rw [le_def, coe_sdiffOfLE, sub_mul, q.mul_self, le_def.mp h]

/-- Right orthogonality $p (q - p) = 0$ for $p \le q$. -/
theorem mul_sdiffOfLE_eq_zero {p q : StarProjection A} (h : p ≤ q) :
    (p : A) * (sdiffOfLE h : A) = 0 := by
  rw [coe_sdiffOfLE, mul_sub, le_def.mp h, p.mul_self, sub_self]

/-- Left orthogonality $(q - p) p = 0$ for $p \le q$. -/
theorem sdiffOfLE_mul_eq_zero {p q : StarProjection A} (h : p ≤ q) :
    (sdiffOfLE h : A) * (p : A) = 0 := by
  rw [coe_sdiffOfLE, sub_mul, le_iff_mul_eq_right.mp h, p.mul_self, sub_self]

/-- Characterization of $p \le q$: $q - p$ is a $*$-projection and $p (q - p) = 0$. -/
theorem le_iff_isStarProjection_sub_and_mul_eq_zero {p q : StarProjection A} :
    p ≤ q ↔ IsStarProjection ((q : A) - (p : A)) ∧ (p : A) * ((q : A) - (p : A)) = 0 := by
  refine ⟨fun h ↦ ⟨isStarProjection_sub_of_le h, ?_⟩, fun ⟨_, hmul⟩ ↦ ?_⟩
  · rw [mul_sub, le_def.mp h, p.mul_self, sub_self]
  · rw [mul_sub, p.mul_self, sub_eq_zero] at hmul; exact le_def.mpr hmul

end RingOrthocomplement

end StarProjection

end StarRing

/-- A $*$-ring equivalence $e : A \simeq_{\star} B$ induces an order isomorphism between bundled
$*$-projection posets `PaperLib.StarRing.StarProjection A ≃o PaperLib.StarRing.StarProjection B`. -/
@[expose] def StarRingEquiv.starProjectionOrderIso {A B : Type*} [Ring A] [_root_.StarRing A]
    [Ring B] [_root_.StarRing B] (e : A ≃⋆+* B) :
    StarRing.StarProjection A ≃o StarRing.StarProjection B where
  toFun p := ⟨e p, p.isStarProjection.map e⟩
  invFun q := ⟨e.symm q, q.isStarProjection.map e.symm⟩
  left_inv p := by ext; simp
  right_inv q := by ext; simp
  map_rel_iff' {p q} := by
    change e p * e q = e p ↔ (p : A) * q = p
    rw [← map_mul, (EquivLike.injective e).eq_iff]

@[simp, grind =] theorem StarRingEquiv.coe_starProjectionOrderIso_apply {A B : Type*} [Ring A]
    [_root_.StarRing A] [Ring B] [_root_.StarRing B] (e : A ≃⋆+* B)
    (p : StarRing.StarProjection A) :
    ((StarRingEquiv.starProjectionOrderIso e p : StarRing.StarProjection B) : B) = e p := rfl

@[simp] theorem StarRingEquiv.starProjectionOrderIso_symm {A B : Type*} [Ring A]
    [_root_.StarRing A] [Ring B] [_root_.StarRing B] (e : A ≃⋆+* B) :
    (StarRingEquiv.starProjectionOrderIso e).symm =
      StarRingEquiv.starProjectionOrderIso e.symm := rfl

/-- Coercion of the inverse order isomorphism
`(PaperLib.StarRingEquiv.starProjectionOrderIso e).symm` applies `e.symm`. -/
theorem StarRingEquiv.coe_starProjectionOrderIso_symm_apply {A B : Type*} [Ring A]
    [_root_.StarRing A] [Ring B] [_root_.StarRing B] (e : A ≃⋆+* B)
    (q : StarRing.StarProjection B) :
    (((StarRingEquiv.starProjectionOrderIso e).symm q : StarRing.StarProjection A) : A) =
      e.symm q := rfl

/-! ### Part 2: Rickart $*$-Rings and Left/Right Projections -/

namespace StarRing

/-- A unital $*$-ring $A$ is a *Rickart $*$-ring* if for every $a \in A$, the left annihilator
$\mathrm{lann}_A(a)$ is generated as a left ideal by $1 - p$ for some $*$-projection $p \in A$. -/
class IsRickartStarRing (A : Type*) [Ring A] [_root_.StarRing A] : Prop where
  /-- Every principal left annihilator $\mathrm{lann}_A(a)$ has the form $A(1 - p)$ for a
  $*$-projection $p \in A$. -/
  exists_isStarProjection_leftAnnihilator :
    ∀ a : A, ∃ p : A, IsStarProjection p ∧
      Ring.elemLeftAnnihilator a = Submodule.span A ({1 - p} : Set A)

/-- Unfolding equivalence for `PaperLib.StarRing.IsRickartStarRing`. -/
@[grind =] theorem isRickartStarRing_iff {A : Type*} [Ring A] [_root_.StarRing A] :
    IsRickartStarRing A ↔ ∀ a : A, ∃ p : A, IsStarProjection p ∧
      Ring.elemLeftAnnihilator a = Submodule.span A ({1 - p} : Set A) :=
  ⟨fun h ↦ h.exists_isStarProjection_leftAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `PaperLib.StarRing.IsRickartStarRing`. -/
theorem isRickartStarRing_def (A : Type*) [Ring A] [_root_.StarRing A] :
    IsRickartStarRing A = (∀ a : A, ∃ p : A, IsStarProjection p ∧
      Ring.elemLeftAnnihilator a = Submodule.span A ({1 - p} : Set A)) :=
  propext isRickartStarRing_iff

section UniquenessAndDuality

variable {A : Type*} [Ring A] [_root_.StarRing A]

/-- Uniqueness of the $*$-projection $p$ whose complementary left ideal $A(1 - p)$ matches a given
left ideal. -/
theorem eq_of_isStarProjection_of_span_one_sub_left_eq {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : Submodule.span A ({1 - p} : Set A) = Submodule.span A ({1 - q} : Set A)) : p = q := by
  have h1 := _root_.StarRing.eq_of_isStarProjection_of_span_left_eq hp.one_sub hq.one_sub h
  calc p = 1 - (1 - p) := (sub_sub_cancel 1 p).symm
    _ = 1 - (1 - q) := by rw [h1]
    _ = q := sub_sub_cancel 1 q

/-- Uniqueness of the $*$-projection $q$ whose complementary right ideal $(1 - q)A$ matches a given
right ideal. -/
theorem eq_of_isStarProjection_of_span_one_sub_right_eq {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : Submodule.span Aᵐᵒᵖ ({1 - p} : Set A) = Submodule.span Aᵐᵒᵖ ({1 - q} : Set A)) :
    p = q := by
  have h1 := _root_.StarRing.eq_of_isStarProjection_of_span_right_eq hp.one_sub hq.one_sub h
  calc p = 1 - (1 - p) := (sub_sub_cancel 1 p).symm
    _ = 1 - (1 - q) := by rw [h1]
    _ = q := sub_sub_cancel 1 q

private lemma elemRightAnnihilator_eq_span_iff_star {a e : A} :
    Ring.elemRightAnnihilator a = Submodule.span Aᵐᵒᵖ ({e} : Set A) ↔
      Ring.elemLeftAnnihilator (star a) = Submodule.span A ({star e} : Set A) := by
  simp only [SetLike.ext_iff, Ring.mem_rightAnnihilator_iff, Ring.mem_leftAnnihilator_iff,
    mem_span_singleton_right_iff, mem_span_singleton_left_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · rw [← star_star y, ← star_mul, star_eq_zero, h (star y)]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨star r, by simpa only [star_mul, star_star] using congrArg star hr⟩,
      fun ⟨s, hs⟩ ↦ ⟨star s, by simpa only [star_mul, star_star] using congrArg star hs⟩⟩
  · have hx := h (star x); rw [← star_mul, star_eq_zero] at hx
    exact hx.trans
      ⟨fun ⟨s, hs⟩ ↦ ⟨star s, by simpa only [star_mul, star_star] using congrArg star hs⟩,
        fun ⟨r, hr⟩ ↦ ⟨star r, by simpa only [star_mul, star_star] using congrArg star hr⟩⟩

/-- Left–right symmetry of the Rickart $*$-ring axiom: $A$ is a Rickart $*$-ring if and only if
every right annihilator $\mathrm{rann}_A(a)$ has the form $(1 - q)A$ for a $*$-projection
$q \in A$. -/
theorem isRickartStarRing_iff_rightAnnihilator :
    IsRickartStarRing A ↔
      ∀ a : A, ∃ q : A, IsStarProjection q ∧
        Ring.elemRightAnnihilator a = Submodule.span Aᵐᵒᵖ ({1 - q} : Set A) := by
  rw [isRickartStarRing_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨q, hq, hspan⟩ := h (star a)
    refine ⟨q, hq, elemRightAnnihilator_eq_span_iff_star.mpr ?_⟩
    rwa [star_sub, star_one, hq.isSelfAdjoint.star_eq]
  · obtain ⟨p, hp, hspan⟩ := h (star a)
    refine ⟨p, hp, ?_⟩
    have h1 := elemRightAnnihilator_eq_span_iff_star.mp hspan
    rwa [star_star, star_sub, star_one, hp.isSelfAdjoint.star_eq] at h1

end UniquenessAndDuality

section RickartCalculus

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsRickartStarRing A]

/-- For every $a \in A$ in a Rickart $*$-ring, there exists a unique bundled $*$-projection $p$
such that $\mathrm{lann}_A(a) = A(1 - p)$. -/
theorem existsUnique_leftProj (a : A) :
    ∃! p : StarProjection A,
      Ring.elemLeftAnnihilator a = Submodule.span A ({1 - (p : A)} : Set A) := by
  obtain ⟨p₀, hp₀, hspan₀⟩ := IsRickartStarRing.exists_isStarProjection_leftAnnihilator a
  refine ⟨⟨p₀, hp₀⟩, hspan₀, fun q hq ↦ StarProjection.ext ?_⟩
  exact eq_of_isStarProjection_of_span_one_sub_left_eq q.isStarProjection hp₀ (hq.symm.trans hspan₀)

/-- For every $a \in A$ in a Rickart $*$-ring, there exists a unique bundled $*$-projection $q$
such that $\mathrm{rann}_A(a) = (1 - q)A$. -/
theorem existsUnique_rightProj (a : A) :
    ∃! q : StarProjection A,
      Ring.elemRightAnnihilator a = Submodule.span Aᵐᵒᵖ ({1 - (q : A)} : Set A) := by
  obtain ⟨q₀, hq₀, hspan₀⟩ :=
    isRickartStarRing_iff_rightAnnihilator.mp (inferInstance : IsRickartStarRing A) a
  refine ⟨⟨q₀, hq₀⟩, hspan₀, fun q hq ↦ StarProjection.ext ?_⟩
  exact eq_of_isStarProjection_of_span_one_sub_right_eq q.isStarProjection hq₀
    (hq.symm.trans hspan₀)

/-- The left projection $\mathrm{LP}(a)$ of $a \in A$, characterized by
$\mathrm{lann}_A(a) = A(1 - \mathrm{LP}(a))$. -/
noncomputable def leftProj (a : A) : StarProjection A := (existsUnique_leftProj a).choose

/-- Definitional unfolding of `PaperLib.StarRing.leftProj`. -/
theorem leftProj_def (a : A) : leftProj a = (existsUnique_leftProj a).choose := by rfl

/-- The right projection $\mathrm{RP}(a)$ of $a \in A$, characterized by
$\mathrm{rann}_A(a) = (1 - \mathrm{RP}(a))A$. -/
noncomputable def rightProj (a : A) : StarProjection A := (existsUnique_rightProj a).choose

/-- Definitional unfolding of `PaperLib.StarRing.rightProj`. -/
theorem rightProj_def (a : A) : rightProj a = (existsUnique_rightProj a).choose := by rfl

/-- Defining left-annihilator equation $\mathrm{lann}_A(a) = A(1 - \mathrm{LP}(a))$. -/
theorem elemLeftAnnihilator_eq_span_one_sub_leftProj (a : A) :
    Ring.elemLeftAnnihilator a = Submodule.span A ({1 - (leftProj a : A)} : Set A) :=
  (existsUnique_leftProj a).choose_spec.1

/-- Defining right-annihilator equation $\mathrm{rann}_A(a) = (1 - \mathrm{RP}(a))A$. -/
theorem elemRightAnnihilator_eq_span_one_sub_rightProj (a : A) :
    Ring.elemRightAnnihilator a = Submodule.span Aᵐᵒᵖ ({1 - (rightProj a : A)} : Set A) :=
  (existsUnique_rightProj a).choose_spec.1

/-- Uniqueness of `PaperLib.StarRing.leftProj`: $p = \mathrm{LP}(a) \iff \mathrm{lann}_A(a) =
A(1 - p)$. -/
theorem eq_leftProj_iff {a : A} {p : StarProjection A} :
    p = leftProj a ↔ Ring.elemLeftAnnihilator a = Submodule.span A ({1 - (p : A)} : Set A) :=
  ⟨fun h ↦ h ▸ elemLeftAnnihilator_eq_span_one_sub_leftProj a,
    fun h ↦ (existsUnique_leftProj a).choose_spec.2 p h⟩

/-- Uniqueness of `PaperLib.StarRing.rightProj`: $q = \mathrm{RP}(a) \iff \mathrm{rann}_A(a) =
(1 - q)A$. -/
theorem eq_rightProj_iff {a : A} {q : StarProjection A} :
    q = rightProj a ↔ Ring.elemRightAnnihilator a = Submodule.span Aᵐᵒᵖ ({1 - (q : A)} : Set A) :=
  ⟨fun h ↦ h ▸ elemRightAnnihilator_eq_span_one_sub_rightProj a,
    fun h ↦ (existsUnique_rightProj a).choose_spec.2 q h⟩

/-- An element $a$ and its left projection $\mathrm{LP}(a)$ have identical left annihilators. -/
theorem elemLeftAnnihilator_eq_leftProj (a : A) :
    Ring.elemLeftAnnihilator a = Ring.elemLeftAnnihilator (leftProj a : A) :=
  (elemLeftAnnihilator_eq_span_one_sub_leftProj a).trans
    (leftProj a).isIdempotentElem.leftAnnihilator_eq_span_one_sub.symm

/-- An element $a$ and its right projection $\mathrm{RP}(a)$ have identical right annihilators. -/
theorem elemRightAnnihilator_eq_rightProj (a : A) :
    Ring.elemRightAnnihilator a = Ring.elemRightAnnihilator (rightProj a : A) :=
  (elemRightAnnihilator_eq_span_one_sub_rightProj a).trans
    (rightProj a).isIdempotentElem.rightAnnihilator_eq_span_one_sub.symm

/-- Left annihilation transfer: $x a = 0 \iff x \cdot \mathrm{LP}(a) = 0$. -/
theorem mul_eq_zero_iff_leftProj_mul_eq_zero {x a : A} :
    x * a = 0 ↔ x * (leftProj a : A) = 0 := by
  rw [← Ring.mem_leftAnnihilator_iff, elemLeftAnnihilator_eq_leftProj, Ring.mem_leftAnnihilator_iff]

/-- Right annihilation transfer: $a x = 0 \iff \mathrm{RP}(a) \cdot x = 0$. -/
theorem mul_eq_zero_iff_rightProj_mul_eq_zero {a x : A} :
    a * x = 0 ↔ (rightProj a : A) * x = 0 := by
  rw [← Ring.mem_rightAnnihilator_iff, elemRightAnnihilator_eq_rightProj,
    Ring.mem_rightAnnihilator_iff]

/-- Right absorption identity $a \cdot \mathrm{RP}(a) = a$. -/
@[simp, grind =] theorem mul_rightProj (a : A) : a * (rightProj a : A) = a := by
  have h0 : a * (1 - (rightProj a : A)) = 0 :=
    mul_eq_zero_iff_rightProj_mul_eq_zero.mpr (rightProj a).isStarProjection.mul_one_sub_self
  rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm

/-- Left absorption identity $\mathrm{LP}(a) \cdot a = a$. -/
@[simp, grind =] theorem leftProj_mul (a : A) : (leftProj a : A) * a = a := by
  have h0 : (1 - (leftProj a : A)) * a = 0 :=
    mul_eq_zero_iff_leftProj_mul_eq_zero.mpr (leftProj a).isStarProjection.one_sub_mul_self
  rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm

/-- Involution exchanges right and left projections: $\mathrm{RP}(a^*) = \mathrm{LP}(a)$. -/
@[simp, grind =] theorem rightProj_star (a : A) : rightProj (star a) = leftProj a := by
  symm; rw [eq_rightProj_iff, elemRightAnnihilator_eq_span_iff_star, star_star, star_sub, star_one,
    (leftProj a).star_coe]; exact elemLeftAnnihilator_eq_span_one_sub_leftProj a

/-- Involution exchanges left and right projections: $\mathrm{LP}(a^*) = \mathrm{RP}(a)$. -/
@[simp, grind =] theorem leftProj_star (a : A) : leftProj (star a) = rightProj a := by
  rw [← rightProj_star (star a), star_star]

/-- Least right-absorbing projection property: $a p = a \iff \mathrm{RP}(a) \le p$. -/
theorem mul_coe_eq_self_iff_rightProj_le {a : A} {p : StarProjection A} :
    a * (p : A) = a ↔ rightProj a ≤ p := by
  calc a * (p : A) = a ↔ a - a * (p : A) = 0 := by rw [sub_eq_zero, eq_comm]
    _ ↔ a * (1 - (p : A)) = 0 := by rw [mul_sub, mul_one]
    _ ↔ (rightProj a : A) * (1 - (p : A)) = 0 := mul_eq_zero_iff_rightProj_mul_eq_zero
    _ ↔ (rightProj a : A) * (p : A) = rightProj a := by rw [mul_sub, mul_one, sub_eq_zero, eq_comm]
    _ ↔ rightProj a ≤ p := StarProjection.le_iff_mul_eq_left.symm

/-- Least left-absorbing projection property: $p a = a \iff \mathrm{LP}(a) \le p$. -/
theorem coe_mul_eq_self_iff_leftProj_le {a : A} {p : StarProjection A} :
    (p : A) * a = a ↔ leftProj a ≤ p := by
  calc (p : A) * a = a ↔ a - (p : A) * a = 0 := by rw [sub_eq_zero, eq_comm]
    _ ↔ (1 - (p : A)) * a = 0 := by rw [sub_mul, one_mul]
    _ ↔ (1 - (p : A)) * (leftProj a : A) = 0 := mul_eq_zero_iff_leftProj_mul_eq_zero
    _ ↔ (p : A) * (leftProj a : A) = leftProj a := by rw [sub_mul, one_mul, sub_eq_zero, eq_comm]
    _ ↔ leftProj a ≤ p := StarProjection.le_iff_mul_eq_right.symm

/-- Right-projection dominance: $a \mathrm{RP}(b) = a \iff \mathrm{RP}(a) \le \mathrm{RP}(b)$. -/
theorem mul_rightProj_eq_self_iff_le {a b : A} :
    a * (rightProj b : A) = a ↔ rightProj a ≤ rightProj b := mul_coe_eq_self_iff_rightProj_le

/-- Left-projection dominance: $\mathrm{LP}(b) a = a \iff \mathrm{LP}(a) \le \mathrm{LP}(b)$. -/
theorem leftProj_mul_eq_self_iff_le {a b : A} :
    (leftProj b : A) * a = a ↔ leftProj a ≤ leftProj b := coe_mul_eq_self_iff_leftProj_le

/-- Right annihilation by a $*$-projection: $a p = 0 \iff p \le \mathrm{RP}(a)^{\mathrm{c}}$. -/
theorem mul_coe_eq_zero_iff_le_compl_rightProj {a : A} {p : StarProjection A} :
    a * (p : A) = 0 ↔ p ≤ (rightProj a)ᶜ := by
  rw [mul_eq_zero_iff_rightProj_mul_eq_zero, ← StarProjection.le_compl_iff_mul_eq_zero,
    StarProjection.le_compl_comm]

/-- Left annihilation by a $*$-projection: $p a = 0 \iff p \le \mathrm{LP}(a)^{\mathrm{c}}$. -/
theorem coe_mul_eq_zero_iff_le_compl_leftProj {a : A} {p : StarProjection A} :
    (p : A) * a = 0 ↔ p ≤ (leftProj a)ᶜ := by
  rw [mul_eq_zero_iff_leftProj_mul_eq_zero, StarProjection.le_compl_iff_mul_eq_zero]

/-- If $a = b \cdot \mathrm{RP}(a)$, then $\mathrm{LP}(b)$ absorbs $a$ on the left. -/
theorem leftProj_mul_eq_of_eq_mul_rightProj {a b : A} (h : a = b * (rightProj a : A)) :
    a = (leftProj b : A) * a := by
  calc a = b * (rightProj a : A) := h
    _ = ((leftProj b : A) * b) * (rightProj a : A) := by rw [leftProj_mul]
    _ = (leftProj b : A) * (b * (rightProj a : A)) := mul_assoc _ _ _
    _ = (leftProj b : A) * a := by rw [← h]

/-- If $a = \mathrm{LP}(a) \cdot b$, then $\mathrm{RP}(b)$ absorbs $a$ on the right. -/
theorem mul_rightProj_eq_of_eq_leftProj_mul {a b : A} (h : a = (leftProj a : A) * b) :
    a = a * (rightProj b : A) := by
  calc a = (leftProj a : A) * b := h
    _ = (leftProj a : A) * (b * (rightProj b : A)) := by rw [mul_rightProj]
    _ = ((leftProj a : A) * b) * (rightProj b : A) := (mul_assoc _ _ _).symm
    _ = a * (rightProj b : A) := by rw [← h]

/-- If $a = b \cdot \mathrm{RP}(a)$, then $\mathrm{LP}(a) \le \mathrm{LP}(b)$. -/
theorem leftProj_le_of_eq_mul_rightProj {a b : A} (h : a = b * (rightProj a : A)) :
    leftProj a ≤ leftProj b :=
  coe_mul_eq_self_iff_leftProj_le.mp (leftProj_mul_eq_of_eq_mul_rightProj h).symm

/-- If $a = \mathrm{LP}(a) \cdot b$, then $\mathrm{RP}(a) \le \mathrm{RP}(b)$. -/
theorem rightProj_le_of_eq_leftProj_mul {a b : A} (h : a = (leftProj a : A) * b) :
    rightProj a ≤ rightProj b :=
  mul_coe_eq_self_iff_rightProj_le.mp (mul_rightProj_eq_of_eq_leftProj_mul h).symm

/-- Restriction of the right projection: if $p \le \mathrm{RP}(a)$, then $\mathrm{RP}(a p) = p$. -/
theorem rightProj_mul_of_le {a : A} {p : StarProjection A} (hp : p ≤ rightProj a) :
    rightProj (a * (p : A)) = p := by
  refine le_antisymm ?_ ?_
  · rw [← mul_coe_eq_self_iff_rightProj_le, mul_assoc, p.mul_self]
  · have h0 : (a * (p : A)) * (1 - (rightProj (a * (p : A)) : A)) = 0 := by
      rw [mul_sub, mul_one, mul_rightProj, sub_self]
    rw [mul_assoc, mul_eq_zero_iff_rightProj_mul_eq_zero, ← mul_assoc,
      StarProjection.le_iff_mul_eq_right.mp hp, mul_sub, mul_one, sub_eq_zero] at h0
    exact StarProjection.le_def.mpr h0.symm

/-- Restriction of the left projection: if $p \le \mathrm{LP}(a)$, then $\mathrm{LP}(p a) = p$. -/
theorem leftProj_mul_of_le {a : A} {p : StarProjection A} (hp : p ≤ leftProj a) :
    leftProj ((p : A) * a) = p := by
  rw [← rightProj_star, star_mul, p.star_coe]; exact rightProj_mul_of_le (by rwa [rightProj_star])

/-- Every $*$-projection is its own right projection: $\mathrm{RP}(p) = p$. -/
@[simp, grind =] theorem rightProj_coe (p : StarProjection A) : rightProj (p : A) = p :=
  (eq_rightProj_iff.mpr p.isIdempotentElem.rightAnnihilator_eq_span_one_sub).symm

/-- Every $*$-projection is its own left projection: $\mathrm{LP}(p) = p$. -/
@[simp, grind =] theorem leftProj_coe (p : StarProjection A) : leftProj (p : A) = p :=
  (eq_leftProj_iff.mpr p.isIdempotentElem.leftAnnihilator_eq_span_one_sub).symm

/-- The right projection of $0$ is $\bot$. -/
@[simp, grind =] theorem rightProj_zero : rightProj (0 : A) = ⊥ := by
  simpa only [StarProjection.coe_bot] using rightProj_coe (⊥ : StarProjection A)

/-- The left projection of $0$ is $\bot$. -/
@[simp, grind =] theorem leftProj_zero : leftProj (0 : A) = ⊥ := by
  simpa only [StarProjection.coe_bot] using leftProj_coe (⊥ : StarProjection A)

/-- The right projection of $1$ is $\top$. -/
@[simp, grind =] theorem rightProj_one : rightProj (1 : A) = ⊤ := by
  simpa only [StarProjection.coe_top] using rightProj_coe (⊤ : StarProjection A)

/-- The left projection of $1$ is $\top$. -/
@[simp, grind =] theorem leftProj_one : leftProj (1 : A) = ⊤ := by
  simpa only [StarProjection.coe_top] using leftProj_coe (⊤ : StarProjection A)

/-- The right projection vanishes if and only if the element vanishes. -/
@[simp, grind =] theorem rightProj_eq_bot_iff {a : A} : rightProj a = ⊥ ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rightProj_zero⟩
  have h1 := mul_rightProj a; rw [h, StarProjection.coe_bot, mul_zero] at h1; exact h1.symm

/-- The left projection vanishes if and only if the element vanishes. -/
@[simp, grind =] theorem leftProj_eq_bot_iff {a : A} : leftProj a = ⊥ ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ leftProj_zero⟩
  have h1 := leftProj_mul a; rw [h, StarProjection.coe_bot, zero_mul] at h1; exact h1.symm

/-- Negation preserves the right projection: $\mathrm{RP}(-a) = \mathrm{RP}(a)$. -/
@[simp, grind =] theorem rightProj_neg (a : A) : rightProj (-a) = rightProj a := by
  symm; rw [eq_rightProj_iff, Ring.rightAnnihilator_neg]
  exact elemRightAnnihilator_eq_span_one_sub_rightProj a

/-- Negation preserves the left projection: $\mathrm{LP}(-a) = \mathrm{LP}(a)$. -/
@[simp, grind =] theorem leftProj_neg (a : A) : leftProj (-a) = leftProj a := by
  symm; rw [eq_leftProj_iff, Ring.leftAnnihilator_neg]
  exact elemLeftAnnihilator_eq_span_one_sub_leftProj a

/-- Any left-invertible element $a$ ($u a = 1$) has right projection $\mathrm{RP}(a) = \top$. -/
theorem rightProj_eq_top_of_left_inv {u a : A} (h : u * a = 1) : rightProj a = ⊤ := by
  apply StarProjection.ext
  have h0 : a * (1 - (rightProj a : A)) = 0 := by rw [mul_sub, mul_one, mul_rightProj, sub_self]
  have h1 : 1 - (rightProj a : A) = 0 := by
    calc 1 - (rightProj a : A) = (u * a) * (1 - (rightProj a : A)) := by rw [h, one_mul]
      _ = u * (a * (1 - (rightProj a : A))) := mul_assoc _ _ _
      _ = 0 := by rw [h0, mul_zero]
  exact (sub_eq_zero.mp h1).symm

/-- Any right-invertible element $a$ ($a v = 1$) has left projection $\mathrm{LP}(a) = \top$. -/
theorem leftProj_eq_top_of_right_inv {a v : A} (h : a * v = 1) : leftProj a = ⊤ := by
  have hst : star v * star a = 1 := by simpa only [star_mul, star_one] using congrArg star h
  rw [← rightProj_star]; exact rightProj_eq_top_of_left_inv hst

/-- Left projection cancellation from $a^2 = a b$: $\mathrm{RP}(a) a = \mathrm{RP}(a) b$. -/
theorem rightProj_mul_eq_of_sq_eq_mul {a b : A} (h : a ^ 2 = a * b) :
    (rightProj a : A) * a = (rightProj a : A) * b := by
  have hab : a * (a - b) = 0 := by rw [mul_sub, ← sq, h, sub_self]
  have hrp : (rightProj a : A) * (a - b) = 0 := mul_eq_zero_iff_rightProj_mul_eq_zero.mp hab
  rwa [mul_sub, sub_eq_zero] at hrp

/-- Right projection cancellation from $a^2 = b a$: $a \cdot \mathrm{LP}(a) =
b \cdot \mathrm{LP}(a)$. -/
theorem mul_leftProj_eq_of_sq_eq_mul {a b : A} (h : a ^ 2 = b * a) :
    a * (leftProj a : A) = b * (leftProj a : A) := by
  have hab : (a - b) * a = 0 := by rw [sub_mul, ← sq, h, sub_self]
  have hlp : (a - b) * (leftProj a : A) = 0 := mul_eq_zero_iff_leftProj_mul_eq_zero.mp hab
  rwa [sub_mul, sub_eq_zero] at hlp

/-- Self-adjoint Gram cancellation on the left: $a^* a = a^* b \iff a = \mathrm{LP}(a) b$. -/
theorem star_mul_self_eq_iff_eq_leftProj_mul {a b : A} :
    star a * a = star a * b ↔ a = (leftProj a : A) * b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : star a * (a - b) = 0 := by rw [mul_sub, h, sub_self]
    rw [mul_eq_zero_iff_rightProj_mul_eq_zero, rightProj_star, mul_sub, leftProj_mul,
      sub_eq_zero] at h0
    exact h0
  · calc star a * a = star a * ((leftProj a : A) * b) := congrArg (star a * ·) h
      _ = (star a * (rightProj (star a) : A)) * b := by rw [rightProj_star, mul_assoc]
      _ = star a * b := by rw [mul_rightProj]

/-- Self-adjoint Gram cancellation on the right: $a a^* = b a^* \iff a = b \cdot \mathrm{RP}(a)$. -/
theorem mul_star_self_eq_iff_eq_mul_rightProj {a b : A} :
    a * star a = b * star a ↔ a = b * (rightProj a : A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (a - b) * star a = 0 := by rw [sub_mul, h, sub_self]
    rw [mul_eq_zero_iff_leftProj_mul_eq_zero, leftProj_star, sub_mul, mul_rightProj,
      sub_eq_zero] at h0
    exact h0
  · calc a * star a = (b * (rightProj a : A)) * star a := congrArg (· * star a) h
      _ = b * ((leftProj (star a) : A) * star a) := by rw [leftProj_star, mul_assoc]
      _ = b * star a := by rw [leftProj_mul]

end RickartCalculus

/-- Every Rickart $*$-ring has a proper involution (`star x * x = 0 → x = 0`). -/
scoped instance (priority := 100) IsRickartStarRing.toIsProperStar {A : Type*} [Ring A]
    [_root_.StarRing A] [IsRickartStarRing A] : IsProperStar A where
  eq_zero_of_star_mul_self_eq_zero {x} hx := by
    have h1 : star x * (leftProj x : A) = 0 :=
      mul_eq_zero_iff_leftProj_mul_eq_zero.mp hx
    have h2 : (leftProj x : A) * x = 0 := by
      simpa only [star_mul, (leftProj x).star_coe, star_star, star_zero] using
        congrArg star h1
    rwa [leftProj_mul] at h2

/-- Every $*$-ring without zero divisors is a Rickart $*$-ring (with projections $0$ and $1$). -/
theorem IsRickartStarRing.of_noZeroDivisors {A : Type*} [Ring A] [_root_.StarRing A]
    [NoZeroDivisors A] : IsRickartStarRing A where
  exists_isStarProjection_leftAnnihilator a := by
    classical
    by_cases ha : a = 0
    · refine ⟨0, .zero A, ?_⟩; subst ha; ext x
      simp only [Ring.mem_leftAnnihilator_iff, mul_zero, sub_zero, mem_span_singleton_left_iff,
        mul_one, exists_eq]
    · refine ⟨1, .one A, ?_⟩; ext x
      simp only [Ring.mem_leftAnnihilator_iff, mul_eq_zero, ha, or_false, sub_self,
        mem_span_singleton_left_iff, mul_zero, exists_const, eq_comm]

/-- Scoped trivial $*$-ring structure on $\mathbb{Z}/n\mathbb{Z}$. -/
scoped instance instStarRingZMod (n : ℕ) : _root_.StarRing (ZMod n) := starRingOfComm

/-- The scoped $*$-involution on $\mathbb{Z}/n\mathbb{Z}$ is trivial. -/
scoped instance instTrivialStarZMod (n : ℕ) : TrivialStar (ZMod n) := ⟨fun _ ↦ rfl⟩

end StarRing

section PermanenceAndWitnesses

private lemma StarRingEquiv.isRickartStarRing {A B : Type*} [Ring A] [_root_.StarRing A] [Ring B]
    [_root_.StarRing B] [StarRing.IsRickartStarRing A] (e : A ≃⋆+* B) :
    StarRing.IsRickartStarRing B where
  exists_isStarProjection_leftAnnihilator b := by
    let p := StarRing.leftProj (e.symm b)
    refine ⟨e p, p.isStarProjection.map e, ?_⟩
    ext y
    rw [Ring.mem_leftAnnihilator_iff, mem_span_singleton_left_iff]
    have hy : y * b = 0 ↔ e.symm y ∈ Ring.elemLeftAnnihilator (e.symm b) := by
      rw [Ring.mem_leftAnnihilator_iff, ← map_mul, map_eq_zero_iff e.symm e.symm.injective]
    rw [hy, StarRing.elemLeftAnnihilator_eq_span_one_sub_leftProj, mem_span_singleton_left_iff]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨e r, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨e.symm s, ?_⟩⟩
    · calc e r * (1 - e p) = e (r * (1 - (p : A))) := by rw [map_mul, map_sub, map_one]
        _ = y := by rw [hr, e.apply_symm_apply]
    · calc e.symm s * (1 - (p : A)) = e.symm (s * (1 - e p)) := by
            rw [map_mul, map_sub, map_one, e.symm_apply_apply]
        _ = e.symm y := by rw [hs]

/-- Invariance of `PaperLib.StarRing.IsRickartStarRing` under $*$-ring equivalence. -/
theorem StarRingEquiv.isRickartStarRing_iff {A B : Type*} [Ring A] [_root_.StarRing A] [Ring B]
    [_root_.StarRing B] (e : A ≃⋆+* B) :
    StarRing.IsRickartStarRing A ↔ StarRing.IsRickartStarRing B :=
  ⟨fun _ ↦ StarRingEquiv.isRickartStarRing e, fun _ ↦ StarRingEquiv.isRickartStarRing e.symm⟩

/-- Any $*$-ring equivalence preserves left projections: $e(\mathrm{LP}(a)) = \mathrm{LP}(e(a))$. -/
@[simp] theorem StarRingEquiv.map_leftProj {A B : Type*} [Ring A] [_root_.StarRing A]
    [StarRing.IsRickartStarRing A] [Ring B] [_root_.StarRing B] [StarRing.IsRickartStarRing B]
    (e : A ≃⋆+* B) (a : A) :
    e (StarRing.leftProj a : A) = (StarRing.leftProj (e a) : B) := by
  suffices h :
      StarRingEquiv.starProjectionOrderIso e (StarRing.leftProj a) = StarRing.leftProj (e a) from
    congrArg StarRing.StarProjection.val h
  rw [StarRing.eq_leftProj_iff]; ext y
  rw [Ring.mem_leftAnnihilator_iff, mem_span_singleton_left_iff,
    StarRingEquiv.coe_starProjectionOrderIso_apply]
  have hy : y * e a = 0 ↔ e.symm y ∈ Ring.elemLeftAnnihilator a := by
    rw [Ring.mem_leftAnnihilator_iff, ← e.apply_symm_apply y, ← map_mul,
      map_eq_zero_iff e e.injective, e.symm_apply_apply]
  rw [hy, StarRing.elemLeftAnnihilator_eq_span_one_sub_leftProj, mem_span_singleton_left_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨e r, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨e.symm s, ?_⟩⟩
  · calc e r * (1 - e (StarRing.leftProj a : A)) =
          e (r * (1 - (StarRing.leftProj a : A))) := by rw [map_mul, map_sub, map_one]
      _ = y := by rw [hr, e.apply_symm_apply]
  · calc e.symm s * (1 - (StarRing.leftProj a : A)) =
          e.symm (s * (1 - e (StarRing.leftProj a : A))) := by
            rw [map_mul, map_sub, map_one, e.symm_apply_apply]
      _ = e.symm y := by rw [hs]

/-- Any $*$-ring equivalence preserves right projections: $e(\mathrm{RP}(a)) =
\mathrm{RP}(e(a))$. -/
@[simp] theorem StarRingEquiv.map_rightProj {A B : Type*} [Ring A] [_root_.StarRing A]
    [StarRing.IsRickartStarRing A] [Ring B] [_root_.StarRing B] [StarRing.IsRickartStarRing B]
    (e : A ≃⋆+* B) (a : A) :
    e (StarRing.rightProj a : A) = (StarRing.rightProj (e a) : B) := by
  rw [← StarRing.leftProj_star a, StarRingEquiv.map_leftProj e, map_star, StarRing.leftProj_star]

/-- Binary product of Rickart $*$-rings is a Rickart $*$-ring. -/
instance Prod.instIsRickartStarRing {A B : Type*} [Ring A] [_root_.StarRing A]
    [StarRing.IsRickartStarRing A] [Ring B] [_root_.StarRing B] [StarRing.IsRickartStarRing B] :
    StarRing.IsRickartStarRing (A × B) where
  exists_isStarProjection_leftAnnihilator x := by
    refine ⟨((StarRing.leftProj x.1 : A), (StarRing.leftProj x.2 : B)), ?_, ?_⟩
    · rw [isStarProjection_iff']
      exact ⟨Prod.ext (StarRing.leftProj x.1).mul_self (StarRing.leftProj x.2).mul_self,
        Prod.ext (StarRing.leftProj x.1).star_coe (StarRing.leftProj x.2).star_coe⟩
    · ext y; rw [Ring.mem_leftAnnihilator_iff, mem_span_singleton_left_iff, Prod.ext_iff]
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero,
        ← Ring.mem_leftAnnihilator_iff, StarRing.elemLeftAnnihilator_eq_span_one_sub_leftProj,
        mem_span_singleton_left_iff]
      exact ⟨fun ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ ↦ ⟨(r₁, r₂), Prod.ext hr₁ hr₂⟩,
        fun ⟨r, hr⟩ ↦ ⟨⟨r.1, congrArg Prod.fst hr⟩, ⟨r.2, congrArg Prod.snd hr⟩⟩⟩

/-- Arbitrary indexed product of Rickart $*$-rings is a Rickart $*$-ring. -/
instance Pi.instIsRickartStarRing {ι : Type*} {P : ι → Type*} [∀ i, Ring (P i)]
    [∀ i, _root_.StarRing (P i)] [∀ i, StarRing.IsRickartStarRing (P i)] :
    StarRing.IsRickartStarRing (∀ i, P i) where
  exists_isStarProjection_leftAnnihilator x := by
    refine ⟨fun i ↦ (StarRing.leftProj (x i) : P i), ?_, ?_⟩
    · rw [isStarProjection_iff']
      exact ⟨funext fun i ↦ (StarRing.leftProj (x i)).mul_self,
        funext fun i ↦ (StarRing.leftProj (x i)).star_coe⟩
    · ext y; rw [Ring.mem_leftAnnihilator_iff, mem_span_singleton_left_iff, funext_iff]
      simp only [Pi.mul_apply, Pi.zero_apply, ← Ring.mem_leftAnnihilator_iff,
        StarRing.elemLeftAnnihilator_eq_span_one_sub_leftProj, mem_span_singleton_left_iff]
      exact ⟨fun h ↦ by choose r hr using h; exact ⟨r, funext hr⟩,
        fun ⟨r, hr⟩ i ↦ ⟨r i, congrFun hr i⟩⟩

/-- The ring of integers $\mathbb{Z}$ is a Rickart $*$-ring. -/
instance Int.instIsRickartStarRing : StarRing.IsRickartStarRing ℤ := .of_noZeroDivisors

open scoped _root_.PaperLib.StarRing _root_.PaperLib.StarRing.IsRickartStarRing in
/-- Separation witness: $\mathbb{Z}/4\mathbb{Z}$ with the trivial involution is not a Rickart
$*$-ring (since $2^* \cdot 2 = 0$ with $2 \neq 0$). -/
theorem ZMod.not_isRickartStarRing_four : ¬ StarRing.IsRickartStarRing (ZMod 4) := by
  intro h; have h2 : star (2 : ZMod 4) * 2 = 0 := by decide
  exact absurd (star_mul_self_eq_zero.mp h2) (by decide)

end PermanenceAndWitnesses

/-! ### Part 3: Semi-Invariance Under `IsLUB` and `IsGLB` in `PaperLib.StarRing.StarProjection A` -/

namespace StarRing.StarProjection

section SemiInvarianceRing

variable {A : Type*} [Ring A] [_root_.StarRing A]

/-- Equivalence between left semi-invariance under $1 - p$ and right semi-invariance under $p$:
$(1 - p) x (1 - p) = (1 - p) x \iff p x p = x p$. -/
theorem one_sub_mul_self_one_sub_iff_left {p : StarProjection A} {x : A} :
    (1 - (p : A)) * x * (1 - p) = (1 - p) * x ↔ (p : A) * x * p = x * p := by
  calc (1 - (p : A)) * x * (1 - p) = (1 - p) * x
      ↔ (1 - (p : A)) * x - (1 - p) * x * p = (1 - p) * x := by rw [mul_sub, mul_one]
    _ ↔ (1 - (p : A)) * x * p = 0 := sub_eq_self
    _ ↔ x * (p : A) - (p : A) * x * p = 0 := by rw [sub_mul, one_mul, sub_mul]
    _ ↔ (p : A) * x * p = x * p := by rw [sub_eq_zero, eq_comm]

/-- Equivalence between right semi-invariance under $1 - p$ and left semi-invariance under $p$:
$(1 - p) x (1 - p) = x (1 - p) \iff p x p = p x$. -/
theorem one_sub_mul_self_one_sub_iff_right {p : StarProjection A} {x : A} :
    (1 - (p : A)) * x * (1 - p) = x * (1 - p) ↔ (p : A) * x * p = p * x := by
  calc (1 - (p : A)) * x * (1 - p) = x * (1 - p)
      ↔ x * (1 - (p : A)) - (p : A) * (x * (1 - p)) = x * (1 - p) := by
          rw [mul_assoc, sub_mul, one_mul]
    _ ↔ (p : A) * (x * (1 - p)) = 0 := sub_eq_self
    _ ↔ (p : A) * x - (p : A) * x * p = 0 := by rw [← mul_assoc, mul_sub, mul_one]
    _ ↔ (p : A) * x * p = p * x := by rw [sub_eq_zero, eq_comm]

/-- De Morgan duality between `IsGLB` and `IsLUB` in `PaperLib.StarRing.StarProjection A`: if $m$
is a greatest lower bound of $P$, then $m^{\mathrm{c}}$ is a least upper bound of
$\{p^{\mathrm{c}} \mid p \in P\}$. -/
theorem isLUB_image_compl_of_isGLB {P : Set (StarProjection A)} {m : StarProjection A}
    (hm : IsGLB P m) : IsLUB (Compl.compl '' P) mᶜ := by
  refine ⟨fun _ ⟨p, hp, hq⟩ ↦ hq ▸ compl_le_compl_iff.mpr (hm.1 hp), fun u hu ↦ ?_⟩
  rw [← compl_compl u, compl_le_compl_iff]; refine hm.2 fun p hp ↦ ?_
  rw [← compl_compl p, compl_le_compl_iff]; exact hu ⟨p, hp, rfl⟩

end SemiInvarianceRing

section SemiInvarianceRickart

variable {A : Type*} [Ring A] [_root_.StarRing A] [IsRickartStarRing A]

/-- Right annihilation is preserved under `IsLUB` in `PaperLib.StarRing.StarProjection A`: if
$y p = 0$ for all $p \in P$ and $s$ is a least upper bound of $P$, then $y s = 0$. -/
theorem mul_coe_eq_zero_of_isLUB {P : Set (StarProjection A)} {s : StarProjection A}
    (hs : IsLUB P s) {y : A} (hy : ∀ p ∈ P, y * (p : A) = 0) : y * (s : A) = 0 :=
  StarRing.mul_coe_eq_zero_iff_le_compl_rightProj.mpr <|
    hs.2 fun p hp ↦ StarRing.mul_coe_eq_zero_iff_le_compl_rightProj.mp (hy p hp)

/-- Left annihilation is preserved under `IsLUB` in `PaperLib.StarRing.StarProjection A`: if
$p y = 0$ for all $p \in P$ and $s$ is a least upper bound of $P$, then $s y = 0$. -/
theorem coe_mul_eq_zero_of_isLUB {P : Set (StarProjection A)} {s : StarProjection A}
    (hs : IsLUB P s) {y : A} (hy : ∀ p ∈ P, (p : A) * y = 0) : (s : A) * y = 0 :=
  StarRing.coe_mul_eq_zero_iff_le_compl_leftProj.mpr <|
    hs.2 fun p hp ↦ StarRing.coe_mul_eq_zero_iff_le_compl_leftProj.mp (hy p hp)

/-- Right semi-invariance $p x p = x p$ is preserved under `IsLUB` in
`PaperLib.StarRing.StarProjection A`. -/
theorem mul_self_eq_mul_right_of_isLUB {P : Set (StarProjection A)} {s : StarProjection A}
    (hs : IsLUB P s) {x : A} (hx : ∀ p ∈ P, (p : A) * x * p = x * p) :
    (s : A) * x * s = x * s := by
  have h0 : ((1 - (s : A)) * x) * (s : A) = 0 := by
    refine mul_coe_eq_zero_of_isLUB hs fun p hp ↦ ?_
    have hsp : (1 - (s : A)) * (p : A) = 0 := by
      rw [sub_mul, one_mul, le_iff_mul_eq_right.mp (hs.1 hp), sub_self]
    calc ((1 - (s : A)) * x) * (p : A) = (1 - (s : A)) * (x * (p : A)) := mul_assoc _ _ _
      _ = (1 - (s : A)) * ((p : A) * x * p) := by rw [← hx p hp]
      _ = ((1 - (s : A)) * (p : A)) * (x * (p : A)) := by simp only [mul_assoc]
      _ = 0 := by rw [hsp, zero_mul]
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h0; exact h0.symm

/-- Left semi-invariance $p x p = p x$ is preserved under `IsLUB` in
`PaperLib.StarRing.StarProjection A`. -/
theorem mul_self_eq_mul_left_of_isLUB {P : Set (StarProjection A)} {s : StarProjection A}
    (hs : IsLUB P s) {x : A} (hx : ∀ p ∈ P, (p : A) * x * p = p * x) :
    (s : A) * x * s = s * x := by
  have h0 : (s : A) * (x * (1 - (s : A))) = 0 := by
    refine coe_mul_eq_zero_of_isLUB hs fun p hp ↦ ?_
    have hps : (p : A) * (1 - (s : A)) = 0 := by
      rw [mul_sub, mul_one, le_def.mp (hs.1 hp), sub_self]
    calc (p : A) * (x * (1 - (s : A))) = ((p : A) * x) * (1 - (s : A)) := (mul_assoc _ _ _).symm
      _ = ((p : A) * x * p) * (1 - (s : A)) := congrArg (· * (1 - (s : A))) (hx p hp).symm
      _ = ((p : A) * x) * ((p : A) * (1 - (s : A))) := mul_assoc ((p : A) * x) (p : A) _
      _ = 0 := by rw [hps, mul_zero]
  rw [← mul_assoc, mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm

/-- Commutativity with an element $x \in A$ is preserved under `IsLUB` in
`PaperLib.StarRing.StarProjection A`. -/
theorem commute_of_isLUB {P : Set (StarProjection A)} {s : StarProjection A}
    (hs : IsLUB P s) {x : A} (hx : ∀ p ∈ P, Commute (p : A) x) : Commute (s : A) x := by
  have hL : (s : A) * x * s = s * x :=
    mul_self_eq_mul_left_of_isLUB hs fun p hp ↦ by
      rw [mul_assoc, ← (hx p hp).eq, ← mul_assoc, p.mul_self]
  have hR : (s : A) * x * s = x * s :=
    mul_self_eq_mul_right_of_isLUB hs fun p hp ↦ by rw [(hx p hp).eq, mul_assoc, p.mul_self]
  exact hL.symm.trans hR

/-- Right semi-invariance $p x p = x p$ is preserved under `IsGLB` in
`PaperLib.StarRing.StarProjection A`. -/
theorem mul_self_eq_mul_right_of_isGLB {P : Set (StarProjection A)} {m : StarProjection A}
    (hm : IsGLB P m) {x : A} (hx : ∀ p ∈ P, (p : A) * x * p = x * p) :
    (m : A) * x * m = x * m := by
  rw [← one_sub_mul_self_one_sub_iff_left, ← coe_compl]
  refine mul_self_eq_mul_left_of_isLUB (isLUB_image_compl_of_isGLB hm) ?_
  rintro _ ⟨p, hp, rfl⟩; rw [coe_compl, one_sub_mul_self_one_sub_iff_left]; exact hx p hp

/-- Left semi-invariance $p x p = p x$ is preserved under `IsGLB` in
`PaperLib.StarRing.StarProjection A`. -/
theorem mul_self_eq_mul_left_of_isGLB {P : Set (StarProjection A)} {m : StarProjection A}
    (hm : IsGLB P m) {x : A} (hx : ∀ p ∈ P, (p : A) * x * p = p * x) :
    (m : A) * x * m = m * x := by
  rw [← one_sub_mul_self_one_sub_iff_right, ← coe_compl]
  refine mul_self_eq_mul_right_of_isLUB (isLUB_image_compl_of_isGLB hm) ?_
  rintro _ ⟨p, hp, rfl⟩; rw [coe_compl, one_sub_mul_self_one_sub_iff_right]; exact hx p hp

/-- Commutativity with an element $x \in A$ is preserved under `IsGLB` in
`PaperLib.StarRing.StarProjection A`. -/
theorem commute_of_isGLB {P : Set (StarProjection A)} {m : StarProjection A}
    (hm : IsGLB P m) {x : A} (hx : ∀ p ∈ P, Commute (p : A) x) : Commute (m : A) x := by
  have hL : (m : A) * x * m = m * x :=
    mul_self_eq_mul_left_of_isGLB hm fun p hp ↦ by
      rw [mul_assoc, ← (hx p hp).eq, ← mul_assoc, p.mul_self]
  have hR : (m : A) * x * m = x * m :=
    mul_self_eq_mul_right_of_isGLB hm fun p hp ↦ by rw [(hx p hp).eq, mul_assoc, p.mul_self]
  exact hL.symm.trans hR

end SemiInvarianceRickart

end StarRing.StarProjection

end PaperLib
