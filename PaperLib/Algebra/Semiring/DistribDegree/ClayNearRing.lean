module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Clay Coupling Near-Rings on Rings and Cyclic Groups

Given a type `R` and a self-map `f : R → R`, the Clay coupling construction endows the underlying
carrier of `R` with the twisted binary multiplication `a *_f b := a * f b` while preserving the
additive structure of `R`. When `R` is a ring (or more generally an additive group with a
right-distributive multiplication), `ClayNearRing f` automatically satisfies right distributivity,
forming a right near-ring whenever `f` satisfies Clay's coupling functional equation
`f (b * f c) = f b * f c`.

## Main declarations

* `DistribDegree.ClayNearRing`: canonical type synonym for `R` carrying the Clay coupling
  multiplication `a * f b` alongside the transferred additive structure of `R`.
* `DistribDegree.ClayNearRing.equiv`, `DistribDegree.ClayNearRing.addEquiv`: canonical type and
  additive equivalences `ClayNearRing f ≃ R` and `ClayNearRing f ≃+ R`.
* `DistribDegree.ClayNearRing.finite_iff`, `DistribDegree.ClayNearRing.card_eq`,
  `DistribDegree.ClayNearRing.natCard_eq`: finiteness and cardinality equivalences between
  `ClayNearRing f` and `R`.
* `DistribDegree.ClayNearRing.isAddCyclic_iff`,
  `DistribDegree.ClayNearRing.mem_zmultiples_toClay_iff`,
  `DistribDegree.ClayNearRing.forall_mem_zmultiples_toClay_iff`,
  `DistribDegree.ClayNearRing.zmultiples_toClay_eq_top_iff`: additive cyclicity and generator
  equivalences across `toClay`.
* `DistribDegree.IsClayMap`: predicate class stating `∀ b c : R, f (b * f c) = f b * f c`.
* `DistribDegree.ClayNearRing.mul_assoc_iff_isClayMap`: over a monoid `R`, Clay multiplication on
  `ClayNearRing f` is associative if and only if `IsClayMap f` holds.
* `DistribDegree.ClayNearRing.leftDistribClass_iff_map_add`: over
  `[Add R] [MulOneClass R] [LeftDistribClass R]`, `ClayNearRing f` is left-distributive if and
  only if `f` is additive.
* `DistribDegree.ClayNearRing.nonUnitalRingOfMapAdd`: upgrades `ClayNearRing f` to a
  `NonUnitalRing` when `R` is a `NonUnitalRing`, `IsClayMap f` holds, and `f` is additive.
* `DistribDegree.ClayNearRing.not_isClayMap_zmodFour_add_one`,
  `DistribDegree.ClayNearRing.not_leftDistribClass_zmodFourClayMap`,
  `DistribDegree.ClayNearRing.exists_nontrivial_isClayMap_not_leftDistribClass`,
  `DistribDegree.ClayNearRing.exists_nontrivial_not_isClayMap`: concrete and existential `ZMod 4`
  separation witnesses.
-/

@[expose] public section

namespace DistribDegree

/-- Type synonym for `R` equipped with the Clay coupling multiplication `a * f b`, retaining
the underlying additive structure of `R`. -/
structure ClayNearRing {R : Type*} (f : R → R) where
  /-- Wraps an element of `R` into `ClayNearRing f`. -/
  toClay ::
  /-- Unwraps an element of `ClayNearRing f` back to `R`. -/
  ofClay : R

/-- Clay's coupling condition on a self-map `f : R → R` over a multiplicative carrier `R`,
requiring `f (b * f c) = f b * f c` for all `b, c : R`. -/
class IsClayMap {R : Type*} [Mul R] (f : R → R) : Prop where
  /-- A Clay map satisfies the coupling equation `f (b * f c) = f b * f c`. -/
  mul_apply_eq : ∀ b c : R, f (b * f c) = f b * f c

/-- Unfolding characterization of `IsClayMap f`. -/
lemma isClayMap_iff {R : Type*} [Mul R] {f : R → R} :
    IsClayMap f ↔ ∀ b c : R, f (b * f c) = f b * f c :=
  ⟨fun h ↦ h.mul_apply_eq, fun h ↦ ⟨h⟩⟩

/-- Applying a Clay map `f` to `b * f c` factors as `f b * f c`. -/
lemma IsClayMap.mul_apply {R : Type*} [Mul R] (f : R → R) [IsClayMap f] (b c : R) :
    f (b * f c) = f b * f c :=
  IsClayMap.mul_apply_eq b c

/-- The identity map on any multiplicative type satisfies Clay's coupling equation. -/
instance instIsClayMapId {R : Type*} [Mul R] : IsClayMap (id : R → R) where
  mul_apply_eq _ _ := rfl

/-- The constant-one map on any `MulOneClass` satisfies Clay's coupling equation. -/
instance instIsClayMapConstOne {R : Type*} [MulOneClass R] :
    IsClayMap (fun _ : R ↦ (1 : R)) where
  mul_apply_eq _ _ := (mul_one (1 : R)).symm

namespace ClayNearRing

section Equiv

variable {R : Type*}

/-- Unwrapping `toClay x` recovers `x`. -/
lemma ofClay_toClay {f : R → R} (x : R) : (toClay x : ClayNearRing f).ofClay = x := rfl

/-- Wrapping `x.ofClay` recovers `x`. -/
@[simp, grind =]
lemma toClay_ofClay {f : R → R} (x : ClayNearRing f) : toClay x.ofClay = x := rfl

/-- The unwrapping projection `ofClay` is injective. -/
lemma ofClay_injective {f : R → R} : Function.Injective (ofClay : ClayNearRing f → R) :=
  Function.LeftInverse.injective toClay_ofClay

/-- The wrapping constructor `toClay` is injective. -/
lemma toClay_injective {f : R → R} : Function.Injective (toClay : R → ClayNearRing f) :=
  Function.LeftInverse.injective ofClay_toClay

/-- The unwrapping projection `ofClay` is surjective. -/
lemma ofClay_surjective {f : R → R} : Function.Surjective (ofClay : ClayNearRing f → R) :=
  Function.RightInverse.surjective ofClay_toClay

/-- The wrapping constructor `toClay` is surjective. -/
lemma toClay_surjective {f : R → R} : Function.Surjective (toClay : R → ClayNearRing f) :=
  Function.RightInverse.surjective toClay_ofClay

/-- The unwrapping projection `ofClay` is bijective. -/
lemma ofClay_bijective {f : R → R} : Function.Bijective (ofClay : ClayNearRing f → R) :=
  ⟨ofClay_injective, ofClay_surjective⟩

/-- The wrapping constructor `toClay` is bijective. -/
lemma toClay_bijective {f : R → R} : Function.Bijective (toClay : R → ClayNearRing f) :=
  ⟨toClay_injective, toClay_surjective⟩

/-- Extensionality for `ClayNearRing f` via the underlying carrier `R`. -/
@[ext]
protected theorem ext {f : R → R} {x y : ClayNearRing f} (h : x.ofClay = y.ofClay) : x = y :=
  ofClay_injective h

/-- Canonical equivalence between `ClayNearRing f` and the underlying type `R`. -/
def equiv (f : R → R) : ClayNearRing f ≃ R where
  toFun := ofClay
  invFun := toClay
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `ClayNearRing.equiv f` unwraps via `ofClay`. -/
@[simp]
lemma equiv_apply {f : R → R} (x : ClayNearRing f) : equiv f x = x.ofClay := rfl

/-- Applying `(ClayNearRing.equiv f).symm` wraps via `toClay`. -/
@[simp]
lemma equiv_symm_apply {f : R → R} (x : R) : (equiv f).symm x = toClay x := rfl

/-- `ClayNearRing f` inherits nonemptiness from `R`. -/
instance instNonempty [Nonempty R] {f : R → R} : Nonempty (ClayNearRing f) :=
  Nonempty.map toClay inferInstance

/-- `ClayNearRing f` inherits nontriviality from `R`. -/
instance instNontrivial [Nontrivial R] {f : R → R} : Nontrivial (ClayNearRing f) :=
  (equiv f).nontrivial

/-- `ClayNearRing f` inherits `Subsingleton` from `R`. -/
instance instSubsingleton [Subsingleton R] {f : R → R} : Subsingleton (ClayNearRing f) :=
  (equiv f).subsingleton

/-- `ClayNearRing f` inherits `Unique` from `R`. -/
instance instUnique [Unique R] {f : R → R} : Unique (ClayNearRing f) :=
  (equiv f).unique

/-- `ClayNearRing f` inherits decidable equality from `R`. -/
instance instDecidableEq [DecidableEq R] {f : R → R} : DecidableEq (ClayNearRing f) :=
  (equiv f).decidableEq

/-- `ClayNearRing f` inherits finiteness from `R`. -/
instance instFinite [Finite R] {f : R → R} : Finite (ClayNearRing f) :=
  Finite.of_equiv R (equiv f).symm

/-- `ClayNearRing f` is finite if and only if `R` is finite. -/
lemma finite_iff {f : R → R} : Finite (ClayNearRing f) ↔ Finite R :=
  (equiv f).finite_iff

/-- `ClayNearRing f` inherits `Fintype` structure from `R`. -/
instance instFintype [Fintype R] {f : R → R} : Fintype (ClayNearRing f) :=
  Fintype.ofEquiv R (equiv f).symm

/-- `ClayNearRing f` and `R` have equal `Fintype.card`. -/
@[simp]
lemma card_eq [Fintype R] (f : R → R) : Fintype.card (ClayNearRing f) = Fintype.card R :=
  Fintype.card_congr (equiv f)

/-- `ClayNearRing f` and `R` have equal `Nat.card`. -/
@[simp]
lemma natCard_eq (f : R → R) : Nat.card (ClayNearRing f) = Nat.card R :=
  Nat.card_congr (equiv f)

end Equiv

section Additive

variable {R : Type*}

/-- `ClayNearRing f` inherits `Zero` from `R`. -/
instance instZero [Zero R] {f : R → R} : Zero (ClayNearRing f) :=
  (equiv f).zero

/-- `ClayNearRing f` inherits `Add` from `R`. -/
instance instAdd [Add R] {f : R → R} : Add (ClayNearRing f) :=
  (equiv f).add

/-- `ClayNearRing f` inherits `Neg` from `R`. -/
instance instNeg [Neg R] {f : R → R} : Neg (ClayNearRing f) :=
  (equiv f).Neg

/-- `ClayNearRing f` inherits `Sub` from `R`. -/
instance instSub [Sub R] {f : R → R} : Sub (ClayNearRing f) :=
  (equiv f).sub

/-- `ClayNearRing f` inherits `AddMonoid` from `R`. -/
instance instAddMonoid [AddMonoid R] {f : R → R} : AddMonoid (ClayNearRing f) :=
  (equiv f).addMonoid

/-- `ClayNearRing f` inherits `AddCommMonoid` from `R`. -/
instance instAddCommMonoid [AddCommMonoid R] {f : R → R} : AddCommMonoid (ClayNearRing f) :=
  (equiv f).addCommMonoid

/-- `ClayNearRing f` inherits `AddGroup` from `R`. -/
instance instAddGroup [AddGroup R] {f : R → R} : AddGroup (ClayNearRing f) :=
  (equiv f).addGroup

/-- `ClayNearRing f` inherits `AddCommGroup` from `R`. -/
instance instAddCommGroup [AddCommGroup R] {f : R → R} : AddCommGroup (ClayNearRing f) :=
  (equiv f).addCommGroup

/-- Unwrapping `0` in `ClayNearRing f` yields `0` in `R`. -/
@[simp, grind =]
lemma ofClay_zero [Zero R] {f : R → R} : (0 : ClayNearRing f).ofClay = 0 := rfl

/-- Wrapping `0` from `R` yields `0` in `ClayNearRing f`. -/
@[simp, grind =]
lemma toClay_zero [Zero R] {f : R → R} : toClay (f := f) 0 = 0 := rfl

/-- `ofClay` preserves addition. -/
@[simp, grind =]
lemma ofClay_add [Add R] {f : R → R} (x y : ClayNearRing f) :
    (x + y).ofClay = x.ofClay + y.ofClay := rfl

/-- `toClay` preserves addition. -/
@[simp, grind =]
lemma toClay_add [Add R] {f : R → R} (x y : R) :
    toClay (f := f) (x + y) = toClay x + toClay y := rfl

/-- `ofClay` preserves negation. -/
@[simp, grind =]
lemma ofClay_neg [Neg R] {f : R → R} (x : ClayNearRing f) : (-x).ofClay = -x.ofClay := rfl

/-- `toClay` preserves negation. -/
@[simp, grind =]
lemma toClay_neg [Neg R] {f : R → R} (x : R) : toClay (f := f) (-x) = -toClay x := rfl

/-- `ofClay` preserves subtraction. -/
@[simp, grind =]
lemma ofClay_sub [Sub R] {f : R → R} (x y : ClayNearRing f) :
    (x - y).ofClay = x.ofClay - y.ofClay := rfl

/-- `toClay` preserves subtraction. -/
@[simp, grind =]
lemma toClay_sub [Sub R] {f : R → R} (x y : R) :
    toClay (f := f) (x - y) = toClay x - toClay y := rfl

/-- `ofClay` commutes with natural-number scalar multiplication. -/
@[simp, grind =]
lemma ofClay_nsmul [AddMonoid R] {f : R → R} (n : ℕ) (x : ClayNearRing f) :
    (n • x).ofClay = n • x.ofClay := rfl

/-- `toClay` commutes with natural-number scalar multiplication. -/
@[simp, grind =]
lemma toClay_nsmul [AddMonoid R] {f : R → R} (n : ℕ) (x : R) :
    toClay (f := f) (n • x) = n • toClay x := rfl

/-- `ofClay` commutes with integer scalar multiplication. -/
@[simp, grind =]
lemma ofClay_zsmul [AddGroup R] {f : R → R} (k : ℤ) (x : ClayNearRing f) :
    (k • x).ofClay = k • x.ofClay := rfl

/-- `toClay` commutes with integer scalar multiplication. -/
@[simp, grind =]
lemma toClay_zsmul [AddGroup R] {f : R → R} (k : ℤ) (x : R) :
    toClay (f := f) (k • x) = k • toClay x := rfl

/-- Canonical additive equivalence between `ClayNearRing f` and `R`. -/
def addEquiv [Add R] (f : R → R) : ClayNearRing f ≃+ R :=
  (equiv f).addEquiv

/-- Applying `ClayNearRing.addEquiv f` unwraps via `ofClay`. -/
@[simp]
lemma addEquiv_apply [Add R] {f : R → R} (x : ClayNearRing f) :
    addEquiv f x = x.ofClay := rfl

/-- Applying `(ClayNearRing.addEquiv f).symm` wraps via `toClay`. -/
@[simp]
lemma addEquiv_symm_apply [Add R] {f : R → R} (x : R) :
    (addEquiv f).symm x = toClay x := rfl

/-- `ClayNearRing f` inherits additive cyclicity from `R`. -/
instance instIsAddCyclic [AddGroup R] [IsAddCyclic R] {f : R → R} :
    IsAddCyclic (ClayNearRing f) :=
  (addEquiv f).isAddCyclic.mpr inferInstance

/-- `ClayNearRing f` is additively cyclic if and only if `R` is additively cyclic. -/
lemma isAddCyclic_iff [AddGroup R] {f : R → R} :
    IsAddCyclic (ClayNearRing f) ↔ IsAddCyclic R :=
  (addEquiv f).isAddCyclic

/-- Membership in the additive cyclic subgroup generated by `toClay g` transfers to `R`. -/
lemma mem_zmultiples_toClay_iff [AddGroup R] {f : R → R} {g x : R} :
    toClay (f := f) x ∈ AddSubgroup.zmultiples (toClay g) ↔ x ∈ AddSubgroup.zmultiples g := by
  simp only [AddSubgroup.mem_zmultiples_iff, ← toClay_zsmul, toClay_injective.eq_iff]

/-- Every element of `ClayNearRing f` is an integer multiple of `toClay g` if and only if every
element of `R` is an integer multiple of `g`. -/
lemma forall_mem_zmultiples_toClay_iff [AddGroup R] {f : R → R} {g : R} :
    (∀ y : ClayNearRing f, y ∈ AddSubgroup.zmultiples (toClay g)) ↔
      ∀ x : R, x ∈ AddSubgroup.zmultiples g := by
  rw [toClay_surjective.forall]
  exact forall_congr' fun _ ↦ mem_zmultiples_toClay_iff

/-- `toClay g` generates `ClayNearRing f` additively if and only if `g` generates `R`
additively. -/
lemma zmultiples_toClay_eq_top_iff [AddGroup R] {f : R → R} {g : R} :
    AddSubgroup.zmultiples (toClay (f := f) g) = ⊤ ↔ AddSubgroup.zmultiples g = ⊤ := by
  simp only [AddSubgroup.eq_top_iff', forall_mem_zmultiples_toClay_iff]

end Additive

section Multiplication

variable {R : Type*}

/-- Clay coupling multiplication on `ClayNearRing f`, defined by `a * b = toClay (a * f b)`. -/
instance instMul [Mul R] {f : R → R} : Mul (ClayNearRing f) where
  mul a b := toClay (a.ofClay * f b.ofClay)

/-- Unwrapping Clay multiplication evaluates `a.ofClay * f b.ofClay` in `R`. -/
@[simp, grind =]
lemma ofClay_mul [Mul R] {f : R → R} (a b : ClayNearRing f) :
    (a * b).ofClay = a.ofClay * f b.ofClay := rfl

/-- Clay multiplication of wrapped elements wraps `a * f b`. -/
@[simp, grind =]
lemma toClay_mul [Mul R] {f : R → R} (a b : R) :
    toClay (f := f) a * toClay b = toClay (a * f b) := rfl

/-- Right distributivity of `R` transfers unconditionally to `ClayNearRing f` for any `f`. -/
instance instRightDistribClass [Add R] [Mul R] [RightDistribClass R] {f : R → R} :
    RightDistribClass (ClayNearRing f) where
  right_distrib a b c := ClayNearRing.ext <| by
    simp only [ofClay_mul, ofClay_add, right_distrib]

/-- Zero is a left absorbing element in `ClayNearRing f` whenever `R` is a `MulZeroClass`. -/
@[simp]
lemma zero_mul_clay [MulZeroClass R] {f : R → R} (b : ClayNearRing f) :
    (0 : ClayNearRing f) * b = 0 :=
  ClayNearRing.ext <| by simp only [ofClay_mul, ofClay_zero, zero_mul]

/-- Zero is a right absorbing element in `ClayNearRing f` whenever `R` is a `MulZeroClass` and
`f 0 = 0`. -/
lemma mul_zero_clay_of_map_zero [MulZeroClass R] {f : R → R} (hf0 : f 0 = 0)
    (a : ClayNearRing f) : a * (0 : ClayNearRing f) = 0 :=
  ClayNearRing.ext <| by simp only [ofClay_mul, ofClay_zero, hf0, mul_zero]

/-- Constructs a `MulZeroClass` structure on `ClayNearRing f` when `f 0 = 0` (zero-symmetry). -/
@[instance_reducible]
def mulZeroClassOfMapZero [MulZeroClass R] {f : R → R} (hf0 : f 0 = 0) :
    MulZeroClass (ClayNearRing f) where
  zero_mul := zero_mul_clay
  mul_zero := mul_zero_clay_of_map_zero hf0

/-- When `R` is a semigroup and `f` satisfies Clay's coupling condition `IsClayMap f`,
`ClayNearRing f` is a semigroup under Clay multiplication. -/
instance instSemigroup [Semigroup R] {f : R → R} [IsClayMap f] :
    Semigroup (ClayNearRing f) where
  mul_assoc a b c := ClayNearRing.ext <| by
    simp only [ofClay_mul, IsClayMap.mul_apply, mul_assoc]

/-- Over a monoid `R`, Clay multiplication on `ClayNearRing f` is associative if and only if
`f` satisfies Clay's coupling equation `IsClayMap f`. -/
theorem mul_assoc_iff_isClayMap [Monoid R] {f : R → R} :
    (∀ a b c : ClayNearRing f, a * b * c = a * (b * c)) ↔ IsClayMap f := by
  refine ⟨fun h ↦ ⟨fun b c ↦ ?_⟩, fun _ ↦ let _ := instSemigroup (f := f); mul_assoc⟩
  have h1 := congrArg ofClay (h (toClay 1) (toClay b) (toClay c))
  simpa only [ofClay_mul, one_mul] using h1.symm

/-- When `R` is left-distributive and `f` preserves addition, `ClayNearRing f` is
left-distributive. -/
lemma leftDistribClass_of_map_add [Add R] [Mul R] [LeftDistribClass R] {f : R → R}
    (hf : ∀ b c : R, f (b + c) = f b + f c) : LeftDistribClass (ClayNearRing f) where
  left_distrib a b c := ClayNearRing.ext <| by
    simp only [ofClay_mul, ofClay_add, hf, left_distrib]

/-- Over a carrier with addition, a multiplicative identity, and left distributivity,
`ClayNearRing f` is left-distributive if and only if `f` preserves addition. -/
theorem leftDistribClass_iff_map_add [Add R] [MulOneClass R] [LeftDistribClass R] {f : R → R} :
    LeftDistribClass (ClayNearRing f) ↔ ∀ b c : R, f (b + c) = f b + f c := by
  refine ⟨fun h b c ↦ ?_, leftDistribClass_of_map_add⟩
  have h1 := congrArg ofClay
    (@left_distrib (ClayNearRing f) _ _ h (toClay 1) (toClay b) (toClay c))
  simpa only [ofClay_mul, ofClay_add, one_mul] using h1

/-- Upgrades `ClayNearRing f` to a `NonUnitalRing` when `R` is a `NonUnitalRing`, `IsClayMap f`
holds, and `f` preserves addition. -/
@[instance_reducible]
def nonUnitalRingOfMapAdd [NonUnitalRing R] {f : R → R} [IsClayMap f]
    (hf : ∀ b c : R, f (b + c) = f b + f c) : NonUnitalRing (ClayNearRing f) :=
  have hf0 : f 0 = 0 := by
    have h := congrArg (· - f 0) (hf 0 0)
    simpa only [zero_add, sub_self, add_sub_cancel_right] using h.symm
  { instAddCommGroup, instSemigroup, mulZeroClassOfMapZero hf0,
    leftDistribClass_of_map_add hf, instRightDistribClass with }

end Multiplication

section Witnesses

/-- Explicit non-additive Clay coupling map on `ZMod 4` sending `1` to `2` and all other
elements to `0`. -/
def zmodFourClayMap (x : ZMod 4) : ZMod 4 :=
  if x = 1 then 2 else 0

/-- Definitional unfolding of `zmodFourClayMap`. -/
lemma zmodFourClayMap_def (x : ZMod 4) :
    zmodFourClayMap x = if x = 1 then 2 else 0 := rfl

/-- `zmodFourClayMap` preserves `0` on `ZMod 4`. -/
@[simp, grind =]
lemma zmodFourClayMap_zero : zmodFourClayMap 0 = 0 := rfl

/-- `zmodFourClayMap` maps `1` to `2` on `ZMod 4`. -/
@[simp, grind =]
lemma zmodFourClayMap_one : zmodFourClayMap 1 = 2 := rfl

/-- `zmodFourClayMap` satisfies Clay's coupling condition on `ZMod 4`. -/
scoped instance instIsClayMapZmodFourClayMap : IsClayMap zmodFourClayMap where
  mul_apply_eq := by decide

/-- `ClayNearRing zmodFourClayMap` is not left-distributive, separating genuine Clay near-rings
from rings on a nontrivial finite cyclic carrier. -/
theorem not_leftDistribClass_zmodFourClayMap :
    ¬ LeftDistribClass (ClayNearRing zmodFourClayMap) := by
  rw [leftDistribClass_iff_map_add]
  intro h
  have h12 := h 1 2
  revert h12
  decide

/-- On `ZMod 4`, the translation map `x ↦ x + 1` fails Clay's coupling condition. -/
theorem not_isClayMap_zmodFour_add_one : ¬ IsClayMap (fun x : ZMod 4 ↦ x + 1) := by
  intro h
  have h11 := h.mul_apply_eq 1 1
  revert h11
  decide

/-- There exists a nontrivial finite commutative ring `R` and a zero-preserving Clay map
`f : R → R` such that `ClayNearRing f` is a genuine right near-ring failing left distributivity. -/
theorem exists_nontrivial_isClayMap_not_leftDistribClass :
    ∃ (R : Type) (instRing : CommRing R) (f : R → R),
      Finite R ∧ Nontrivial R ∧ f 0 = 0 ∧
        @IsClayMap R instRing.toMul f ∧
        ¬ @LeftDistribClass (ClayNearRing f) instMul instAdd :=
  ⟨ZMod 4, inferInstance, zmodFourClayMap, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    zmodFourClayMap_zero, inferInstance, not_leftDistribClass_zmodFourClayMap⟩

/-- There exists a nontrivial finite commutative ring `R` and a self-map `f : R → R` failing
Clay's coupling equation `IsClayMap f`. -/
theorem exists_nontrivial_not_isClayMap :
    ∃ (R : Type) (instRing : CommRing R) (f : R → R),
      Finite R ∧ Nontrivial R ∧ ¬ @IsClayMap R instRing.toMul f :=
  ⟨ZMod 4, inferInstance, fun x ↦ x + 1, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    not_isClayMap_zmodFour_add_one⟩

end Witnesses

end ClayNearRing

end DistribDegree
