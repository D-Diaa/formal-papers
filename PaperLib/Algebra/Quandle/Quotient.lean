module

public import PaperLib.Algebra.Quandle.Subrack

/-!
# Congruences, Quotients, Retraction, and Simple Racks

Building on `PaperLib.Algebra.Quandle.Subrack`, this module develops shelf and rack congruences,
quotient shelves, racks, and quandles, universal factorization, the first isomorphism theorem onto
image subshelves and subracks, automatic upgrade of shelf congruences on finite racks to rack
congruences (together with an infinite counterexample on `Rack.IntShift`), the retraction congruence
and retract quotient `Rack.Ret`, and the congruence characterization and classification dichotomy of
simple racks and simple quandles.

## Main declarations
- `Shelf.IsCongruence`, `Rack.IsCongruence`, `ShelfHom.instIsCongruenceKer`,
  `ShelfHom.instRackIsCongruenceKer`, `Rack.IsCongruence.of_finite`,
  `Rack.IntShift.nonnegCollapseSetoid`: shelf and rack congruences, kernel congruences, finite
  upgrade from shelf congruences to rack congruences, and the infinite shift-rack separation model.
- `Shelf.instShelfQuotient`, `Shelf.quotientMk`, `Shelf.quotientLift`, `Rack.instRackQuotient`,
  `Quandle.instQuandleQuotient`, `ShelfHom.quotientKerEquivRange`,
  `ShelfHom.quotientKerEquivRackRange`: quotient structures, universal property, and first
  isomorphism theorems for shelves and racks.
- `Rack.retractSetoid`, `Rack.instIsCongruenceRetractSetoid`, `Rack.Ret`, `Rack.retMk`,
  `Rack.retHom`, `Rack.isFaithful_iff_retractSetoid_eq_bot`,
  `Rack.isFaithful_iff_bijective_retHom`: retraction congruence, retract quotient rack/quandle, and
  faithfulness characterizations.
- `Rack.IsSimple`, `Rack.isSimple_iff_congruence`, `Rack.isSimple_congr`,
  `Rack.IsSimple.isFaithful_or_retractSetoid_eq_top`,
  `Rack.IsSimple.isFaithful_or_isTrivial_and_natCard_eq_two`, `Rack.isSimple_of_natCard_eq_two`,
  `Rack.isSimple_trivial_iff_natCard_eq_two`, `Rack.ZModTwoFlip`,
  `Quandle.isSimple_dihedral_three`, `Quandle.natCard_ret_dihedral_four`,
  `Quandle.not_isSimple_dihedral_four`: simple racks and quandles, congruence characterization,
  faithfulness dichotomy, cardinality-`2` models, and `R₄` non-simplicity.
-/

@[expose] public section

open scoped Quandles

/-! ### Shelf and Rack Congruences -/

namespace Shelf

/-- A congruence on a shelf `S` is an equivalence relation `c : Setoid S` compatible with the
forward shelf action `◃` in both arguments. -/
class IsCongruence {S : Type*} [Shelf S] (c : Setoid S) : Prop where
  /-- Compatibility of `c` with the shelf action `◃`. -/
  act_rel : ∀ ⦃x x' y y' : S⦄, c x x' → c y y' → c (x ◃ y) (x' ◃ y')

section CongruenceAPI
variable {S : Type*} [Shelf S]

/-- Characterization of `Shelf.IsCongruence c` as compatibility with `◃`. -/
@[simp, grind =] theorem isCongruence_iff {c : Setoid S} :
    IsCongruence c ↔ ∀ ⦃x x' y y' : S⦄, c x x' → c y y' → c (x ◃ y) (x' ◃ y') :=
  ⟨fun h ↦ h.act_rel, fun h ↦ ⟨h⟩⟩

/-- The equality relation `⊥` is a shelf congruence on any shelf `S`. -/
instance instIsCongruenceBot : IsCongruence (⊥ : Setoid S) where
  act_rel _ _ _ _ (hx : _ = _) (hy : _ = _) := hx ▸ hy ▸ rfl

/-- The indiscrete relation `⊤` is a shelf congruence on any shelf `S`. -/
instance instIsCongruenceTop : IsCongruence (⊤ : Setoid S) where
  act_rel _ _ _ _ _ _ := trivial
end CongruenceAPI
end Shelf

namespace ShelfHom
/-- The kernel equivalence relation `Setoid.ker f` of any shelf homomorphism `f : S →◃ T` is a
shelf congruence on `S`. -/
instance instIsCongruenceKer {S T : Type*} [Shelf S] [Shelf T] (f : S →◃ T) :
    Shelf.IsCongruence (Setoid.ker f) where
  act_rel x x' y y' (hx : f x = f x') (hy : f y = f y') := by
    change f (x ◃ y) = f (x' ◃ y'); rw [f.map_act, f.map_act, hx, hy]
end ShelfHom

namespace Rack

/-- A congruence on a rack `R` is an equivalence relation `c : Setoid R` compatible with both the
forward rack action `◃` and the inverse rack action `◃⁻¹` in both arguments. -/
class IsCongruence {R : Type*} [Rack R] (c : Setoid R) : Prop extends Shelf.IsCongruence c where
  /-- Compatibility of `c` with the inverse rack action `◃⁻¹`. -/
  invAct_rel : ∀ ⦃x x' y y' : R⦄, c x x' → c y y' → c (x ◃⁻¹ y) (x' ◃⁻¹ y')

/-- Underlying shelf congruence of a rack congruence. -/
add_decl_doc Rack.IsCongruence.toIsCongruence

section CongruenceAPI
variable {R : Type*} [Rack R]

/-- Characterization of `Rack.IsCongruence c` as compatibility with `◃` and `◃⁻¹`. -/
@[simp, grind =] theorem isCongruence_iff {c : Setoid R} :
    IsCongruence c ↔
      (∀ ⦃x x' y y' : R⦄, c x x' → c y y' → c (x ◃ y) (x' ◃ y')) ∧
        ∀ ⦃x x' y y' : R⦄, c x x' → c y y' → c (x ◃⁻¹ y) (x' ◃⁻¹ y') :=
  ⟨fun h ↦ ⟨h.act_rel, h.invAct_rel⟩, fun h ↦ { act_rel := h.1, invAct_rel := h.2 }⟩

/-- The equality relation `⊥` is a rack congruence on any rack `R`. -/
instance instIsCongruenceBot : IsCongruence (⊥ : Setoid R) where
  invAct_rel _ _ _ _ (hx : _ = _) (hy : _ = _) := hx ▸ hy ▸ rfl

/-- The indiscrete relation `⊤` is a rack congruence on any rack `R`. -/
instance instIsCongruenceTop : IsCongruence (⊤ : Setoid R) where
  invAct_rel _ _ _ _ _ _ := trivial
end CongruenceAPI
end Rack

namespace ShelfHom
/-- The kernel equivalence relation `Setoid.ker f` of any shelf homomorphism `f : R →◃ T` between
racks is a rack congruence on `R`. -/
instance instRackIsCongruenceKer {R T : Type*} [Rack R] [Rack T] (f : R →◃ T) :
    Rack.IsCongruence (Setoid.ker f) where
  invAct_rel x x' y y' (hx : f x = f x') (hy : f y = f y') := by
    change f (x ◃⁻¹ y) = f (x' ◃⁻¹ y'); rw [f.map_invAct, f.map_invAct, hx, hy]
end ShelfHom

/-! ### Quotients, Universal Property, First Isomorphism Theorem, and Finite Upgrade -/

namespace Shelf
section Quotient
variable {S T : Type*} [Shelf S] [Shelf T]

/-- Canonical quotient shelf structure on `Quotient c` for a shelf congruence `c : Setoid S`. -/
instance instShelfQuotient (c : Setoid S) [IsCongruence c] : Shelf (Quotient c) where
  act := Quotient.map₂ (· ◃ ·) fun _ _ hx _ _ hy ↦ IsCongruence.act_rel hx hy
  self_distrib {q₁ q₂ q₃} :=
    Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ congrArg (Quotient.mk c) Shelf.self_distrib

/-- Action of `◃` on quotient classes in `Quotient c`. -/
@[simp, grind =] theorem quotientMk_act (c : Setoid S) [IsCongruence c] (x y : S) :
    Quotient.mk c x ◃ Quotient.mk c y = Quotient.mk c (x ◃ y) := rfl

/-- Uniqueness of the quotient shelf structure on `Quotient c` satisfying
`Quotient.mk c x ◃ Quotient.mk c y = Quotient.mk c (x ◃ y)`. -/
theorem instShelfQuotient_unique (c : Setoid S) [IsCongruence c] (inst : Shelf (Quotient c))
    (h : ∀ x y : S,
      @Shelf.act (Quotient c) inst (Quotient.mk c x) (Quotient.mk c y) = Quotient.mk c (x ◃ y)) :
    inst = instShelfQuotient c := by
  cases inst; congr; ext q₁ q₂; exact Quotient.inductionOn₂ q₁ q₂ h

/-- Canonical surjective projection shelf homomorphism `S →◃ Quotient c`. -/
def quotientMk (c : Setoid S) [IsCongruence c] : S →◃ Quotient c := ⟨Quotient.mk c, rfl⟩

/-- Definitional unfolding of `Shelf.quotientMk`. -/
theorem quotientMk_def (c : Setoid S) [IsCongruence c] : ⇑(quotientMk c) = Quotient.mk c := rfl

/-- Evaluation of `Shelf.quotientMk c` at `x : S`. -/
@[simp, grind =] theorem quotientMk_apply (c : Setoid S) [IsCongruence c] (x : S) :
    quotientMk c x = Quotient.mk c x := rfl

/-- The canonical quotient projection `Shelf.quotientMk c` is surjective. -/
theorem surjective_quotientMk (c : Setoid S) [IsCongruence c] :
    Function.Surjective (quotientMk c) := Quotient.mk_surjective

/-- The kernel equivalence relation of `Shelf.quotientMk c` equals `c`. -/
@[simp, grind =] theorem ker_quotientMk (c : Setoid S) [IsCongruence c] :
    Setoid.ker (quotientMk c) = c := Setoid.ext fun _ _ ↦ Quotient.eq

/-- Universal shelf homomorphism `Quotient c →◃ T` descending a shelf homomorphism `f : S →◃ T`
constant on `c`-equivalence classes. -/
def quotientLift (c : Setoid S) [IsCongruence c] (f : S →◃ T)
    (hf : ∀ x x', c x x' → f x = f x') : Quotient c →◃ T where
  toFun := Quotient.lift f hf
  map_act' {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ f.map_act

/-- Definitional unfolding of `Shelf.quotientLift`. -/
theorem quotientLift_def (c : Setoid S) [IsCongruence c] (f : S →◃ T)
    (hf : ∀ x x', c x x' → f x = f x') : ⇑(quotientLift c f hf) = Quotient.lift f hf := rfl

/-- Evaluation of `Shelf.quotientLift c f hf` on a quotient class `Quotient.mk c x`. -/
@[simp, grind =] theorem quotientLift_mk (c : Setoid S) [IsCongruence c] (f : S →◃ T)
    (hf : ∀ x x', c x x' → f x = f x') (x : S) :
    quotientLift c f hf (Quotient.mk c x) = f x := rfl

/-- Composing `Shelf.quotientLift c f hf` with `Shelf.quotientMk c` recovers `f`. -/
@[simp, grind =] theorem quotientLift_comp_quotientMk (c : Setoid S) [IsCongruence c] (f : S →◃ T)
    (hf : ∀ x x', c x x' → f x = f x') : (quotientLift c f hf).comp (quotientMk c) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Uniqueness of the shelf homomorphism `Quotient c →◃ T` factoring `f` through
`Shelf.quotientMk c`. -/
theorem quotientLift_unique (c : Setoid S) [IsCongruence c] (f : S →◃ T)
    (hf : ∀ x x', c x x' → f x = f x') (g : Quotient c →◃ T)
    (hg : g.comp (quotientMk c) = f) : g = quotientLift c f hf :=
  DFunLike.ext _ _ fun q ↦ Quotient.inductionOn q fun x ↦ DFunLike.congr_fun hg x

/-- Universal property of quotient shelves: every `c`-invariant shelf homomorphism `f : S →◃ T`
factors through `Shelf.quotientMk c` via a unique shelf homomorphism `Quotient c →◃ T`. -/
theorem existsUnique_quotientLift (c : Setoid S) [IsCongruence c] (f : S →◃ T)
    (hf : ∀ x x', c x x' → f x = f x') : ∃! g : Quotient c →◃ T, g.comp (quotientMk c) = f :=
  ⟨quotientLift c f hf, quotientLift_comp_quotientMk c f hf,
    fun g hg ↦ quotientLift_unique c f hf g hg⟩

end Quotient
end Shelf

namespace Rack
section Quotient
variable {R : Type*} [Rack R]

/-- Canonical quotient rack structure on `Quotient c` for a rack congruence `c : Setoid R`. -/
instance instRackQuotient (c : Setoid R) [IsCongruence c] : Rack (Quotient c) where
  invAct := Quotient.map₂ (· ◃⁻¹ ·) fun _ _ hx _ _ hy ↦ IsCongruence.invAct_rel hx hy
  left_inv q₁ q₂ :=
    Quotient.inductionOn₂ q₁ q₂ fun x y ↦ congrArg (Quotient.mk c) (Rack.left_inv x y)
  right_inv q₁ q₂ :=
    Quotient.inductionOn₂ q₁ q₂ fun x y ↦ congrArg (Quotient.mk c) (Rack.right_inv x y)

/-- Inverse action `◃⁻¹` on quotient classes in `Quotient c`. -/
@[simp, grind =] theorem quotientMk_invAct (c : Setoid R) [IsCongruence c] (x y : R) :
    Quotient.mk c x ◃⁻¹ Quotient.mk c y = Quotient.mk c (x ◃⁻¹ y) := rfl

/-- Uniqueness of the quotient rack structure on `Quotient c` satisfying
`Quotient.mk c x ◃ Quotient.mk c y = Quotient.mk c (x ◃ y)` and
`Quotient.mk c x ◃⁻¹ Quotient.mk c y = Quotient.mk c (x ◃⁻¹ y)`. -/
theorem instRackQuotient_unique (c : Setoid R) [IsCongruence c] (inst : Rack (Quotient c))
    (hact : ∀ x y : R,
      @Shelf.act (Quotient c) inst.toShelf (Quotient.mk c x) (Quotient.mk c y) =
        Quotient.mk c (x ◃ y))
    (hinv : ∀ x y : R,
      @Rack.invAct (Quotient c) inst (Quotient.mk c x) (Quotient.mk c y) =
        Quotient.mk c (x ◃⁻¹ y)) :
    inst = instRackQuotient c := by
  have hshelf : inst.toShelf = Shelf.instShelfQuotient c :=
    Shelf.instShelfQuotient_unique c inst.toShelf hact
  cases inst; congr; ext q₁ q₂; exact Quotient.inductionOn₂ q₁ q₂ hinv

/-- On any finite rack `R`, every shelf congruence `c : Setoid R` automatically preserves `◃⁻¹` and
upgrades to a rack congruence. -/
theorem IsCongruence.of_finite [Finite R] (c : Setoid R) [Shelf.IsCongruence c] :
    IsCongruence c where
  invAct_rel x x' y y' hx hy := by
    have hfin : Finite (Quotient c) := Quotient.finite c
    let L : Quotient c → Quotient c := fun q ↦ Quotient.mk c x ◃ q
    have hsurj : Function.Surjective L := fun q ↦
      Quotient.inductionOn q fun z ↦
        ⟨Quotient.mk c (x ◃⁻¹ z), by dsimp only [L]; rw [Shelf.quotientMk_act, Rack.act_invAct_eq]⟩
    have hinj : Function.Injective L := (Finite.surjective_iff_bijective.mp hsurj).1
    refine Quotient.exact (hinj ?_)
    calc
      L (Quotient.mk c (x ◃⁻¹ y))
        = Quotient.mk c y := by dsimp only [L]; rw [Shelf.quotientMk_act, Rack.act_invAct_eq]
      _ = Quotient.mk c y' := Quotient.sound hy
      _ = Quotient.mk c x' ◃ Quotient.mk c (x' ◃⁻¹ y') := by
          rw [Shelf.quotientMk_act, Rack.act_invAct_eq]
      _ = L (Quotient.mk c (x' ◃⁻¹ y')) := by dsimp only [L]; rw [Quotient.sound hx]

end Quotient
end Rack

namespace Quandle
/-- Canonical quotient quandle structure on `Quotient c` for a rack congruence `c` on a quandle
`Q`. -/
instance instQuandleQuotient {Q : Type*} [Quandle Q] (c : Setoid Q) [Rack.IsCongruence c] :
    Quandle (Quotient c) where
  fix {q} := Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk c) Quandle.fix
end Quandle

namespace ShelfHom
section ShelfFirstIso
variable {S T : Type*} [Shelf S] [Shelf T]

/-- Corestriction of a shelf homomorphism `f : S →◃ T` to its image subshelf `f.srange`. -/
def rangeRestrict (f : S →◃ T) : S →◃ f.srange :=
  ⟨fun x ↦ ⟨f x, f.mem_srange.mpr ⟨x, rfl⟩⟩, Subtype.ext f.map_act⟩

/-- Definitional unfolding of `ShelfHom.rangeRestrict`. -/
theorem rangeRestrict_def (f : S →◃ T) (x : S) :
    rangeRestrict f x = ⟨f x, f.mem_srange.mpr ⟨x, rfl⟩⟩ := rfl

/-- Underlying value in `T` of `ShelfHom.rangeRestrict f x`. -/
@[simp, grind =] theorem coe_rangeRestrict_apply (f : S →◃ T) (x : S) :
    (rangeRestrict f x : T) = f x := rfl

/-- Corestriction `f.rangeRestrict : S →◃ f.srange` is surjective. -/
theorem surjective_rangeRestrict (f : S →◃ T) : Function.Surjective f.rangeRestrict := by
  rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := f.mem_srange.mp hy; exact ⟨x, rfl⟩

/-- First isomorphism theorem for shelves: for any `f : S →◃ T`, `Quotient (Setoid.ker f)` is
canonically shelf-isomorphic to the image subshelf `f.srange`. -/
noncomputable def quotientKerEquivRange (f : S →◃ T) : Quotient (Setoid.ker f) ≃◃ f.srange :=
  ShelfEquiv.ofBijective
    (Shelf.quotientLift (Setoid.ker f) f.rangeRestrict fun _ _ h ↦ Subtype.ext h)
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
        Quotient.sound (congrArg Subtype.val h),
      fun y ↦ let ⟨x, hx⟩ := f.surjective_rangeRestrict y; ⟨Quotient.mk _ x, hx⟩⟩

/-- Evaluation of `ShelfHom.quotientKerEquivRange` as a subtype element of `f.srange`. -/
theorem quotientKerEquivRange_mk (f : S →◃ T) (x : S) :
    quotientKerEquivRange f (Quotient.mk (Setoid.ker f) x) = f.rangeRestrict x := rfl

/-- Underlying value in `T` of `ShelfHom.quotientKerEquivRange f` on a quotient class. -/
@[simp, grind =] theorem coe_quotientKerEquivRange_mk (f : S →◃ T) (x : S) :
    (quotientKerEquivRange f (Quotient.mk (Setoid.ker f) x) : T) = f x := rfl

/-- Inverse of `ShelfHom.quotientKerEquivRange f` applied to `f.rangeRestrict x`. -/
@[simp, grind =] theorem quotientKerEquivRange_symm_rangeRestrict (f : S →◃ T) (x : S) :
    (quotientKerEquivRange f).symm (f.rangeRestrict x) = Quotient.mk (Setoid.ker f) x :=
  (quotientKerEquivRange f).symm_apply_eq.mpr rfl
end ShelfFirstIso

section RackFirstIso
variable {R T : Type*} [Rack R] [Rack T]

/-- Corestriction of a shelf homomorphism `f : R →◃ T` between racks to its image subrack
`f.rackRange`. -/
def rackRangeRestrict (f : R →◃ T) : R →◃ f.rackRange :=
  ⟨fun x ↦ ⟨f x, f.mem_rackRange.mpr ⟨x, rfl⟩⟩, Subtype.ext f.map_act⟩

/-- Definitional unfolding of `ShelfHom.rackRangeRestrict`. -/
theorem rackRangeRestrict_def (f : R →◃ T) (x : R) :
    rackRangeRestrict f x = ⟨f x, f.mem_rackRange.mpr ⟨x, rfl⟩⟩ := rfl

/-- Underlying value in `T` of `ShelfHom.rackRangeRestrict f x`. -/
@[simp, grind =] theorem coe_rackRangeRestrict_apply (f : R →◃ T) (x : R) :
    (rackRangeRestrict f x : T) = f x := rfl

/-- Corestriction `f.rackRangeRestrict : R →◃ f.rackRange` is surjective. -/
theorem surjective_rackRangeRestrict (f : R →◃ T) : Function.Surjective f.rackRangeRestrict := by
  rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := f.mem_rackRange.mp hy; exact ⟨x, rfl⟩

/-- First isomorphism theorem for racks (and quandles): for any `f : R →◃ T`,
`Quotient (Setoid.ker f)` is canonically isomorphic to the image subrack `f.rackRange`. -/
noncomputable def quotientKerEquivRackRange (f : R →◃ T) :
    Quotient (Setoid.ker f) ≃◃ f.rackRange :=
  ShelfEquiv.ofBijective
    (Shelf.quotientLift (Setoid.ker f) f.rackRangeRestrict fun _ _ h ↦ Subtype.ext h)
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
        Quotient.sound (congrArg Subtype.val h),
      fun y ↦ let ⟨x, hx⟩ := f.surjective_rackRangeRestrict y; ⟨Quotient.mk _ x, hx⟩⟩

/-- Evaluation of `ShelfHom.quotientKerEquivRackRange` as a subtype element of `f.rackRange`. -/
theorem quotientKerEquivRackRange_mk (f : R →◃ T) (x : R) :
    quotientKerEquivRackRange f (Quotient.mk (Setoid.ker f) x) = f.rackRangeRestrict x := rfl

/-- Underlying value in `T` of `ShelfHom.quotientKerEquivRackRange f` on a quotient class. -/
@[simp, grind =] theorem coe_quotientKerEquivRackRange_mk (f : R →◃ T) (x : R) :
    (quotientKerEquivRackRange f (Quotient.mk (Setoid.ker f) x) : T) = f x := rfl

/-- Inverse of `ShelfHom.quotientKerEquivRackRange f` applied to `f.rackRangeRestrict x`. -/
@[simp, grind =] theorem quotientKerEquivRackRange_symm_rackRangeRestrict (f : R →◃ T) (x : R) :
    (quotientKerEquivRackRange f).symm (f.rackRangeRestrict x) = Quotient.mk (Setoid.ker f) x :=
  (quotientKerEquivRackRange f).symm_apply_eq.mpr rfl
end RackFirstIso
end ShelfHom

namespace Rack.IntShift

/-- `Rack.IntShift` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial IntShift :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ Int.zero_ne_one (congrArg IntShift.val h)⟩⟩

/-- Equivalence relation on `Rack.IntShift` collapsing `{n | 0 ≤ n.val}` into one class and leaving
each negative integer as a singleton class, witnessing that a shelf congruence on an infinite rack
need not be a rack congruence (sharpness of `Rack.IsCongruence.of_finite`). -/
def nonnegCollapseSetoid : Setoid IntShift where
  r x y := x = y ∨ (0 ≤ x.val ∧ 0 ≤ y.val)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy', hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩ }

/-- Definitional unfolding of `Rack.IntShift.nonnegCollapseSetoid`. -/
theorem nonnegCollapseSetoid_def :
    nonnegCollapseSetoid.r = fun x y ↦ x = y ∨ (0 ≤ x.val ∧ 0 ≤ y.val) := rfl

/-- Explicit relation characterization for `Rack.IntShift.nonnegCollapseSetoid`. -/
@[simp, grind =] theorem nonnegCollapseSetoid_rel (x y : IntShift) :
    nonnegCollapseSetoid x y ↔ x = y ∨ (0 ≤ x.val ∧ 0 ≤ y.val) := Iff.rfl

/-- `Rack.IntShift.nonnegCollapseSetoid` is a shelf congruence on `Rack.IntShift`. -/
instance instShelfIsCongruenceNonnegCollapseSetoid :
    Shelf.IsCongruence nonnegCollapseSetoid where
  act_rel := by
    rintro x x' y y' _ (rfl | ⟨hy, hy'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by rw [val_act]; omega, by rw [val_act]; omega⟩

/-- `Rack.IntShift.nonnegCollapseSetoid` is not a rack congruence on `Rack.IntShift`: `0` and `1`
are equivalent, whereas `0 ◃⁻¹ 0 = -1` and `0 ◃⁻¹ 1 = 0` are not. -/
theorem not_rackIsCongruence_nonnegCollapseSetoid :
    ¬ Rack.IsCongruence nonnegCollapseSetoid := by
  intro hc
  have hrel : nonnegCollapseSetoid ((⟨0⟩ : IntShift) ◃⁻¹ ⟨0⟩) ((⟨0⟩ : IntShift) ◃⁻¹ ⟨1⟩) :=
    hc.invAct_rel (Or.inl rfl) (Or.inr ⟨by decide, by decide⟩)
  rw [nonnegCollapseSetoid_rel] at hrel
  rcases hrel with heq | ⟨hneg, _⟩
  · have hval := congrArg IntShift.val heq; simp only [val_invAct] at hval; omega
  · simp only [val_invAct] at hneg; omega

end Rack.IntShift

/-! ### Retraction Congruence, Retract Quotient, and Simple Racks -/

namespace Rack
section Retraction
variable {R : Type*} [Rack R]

variable (R) in
/-- The retraction equivalence relation `~_ret` on a rack `R`, identifying elements that induce the
same left translation (`∀ z : R, x ◃ z = y ◃ z`). -/
def retractSetoid : Setoid R where
  r x y := ∀ z : R, x ◃ z = y ◃ z
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h z ↦ (h z).symm
      trans := fun h₁ h₂ z ↦ (h₁ z).trans (h₂ z) }

variable (R) in
/-- Definitional unfolding of `Rack.retractSetoid`. -/
theorem retractSetoid_def : (retractSetoid R).r = fun x y : R ↦ ∀ z : R, x ◃ z = y ◃ z := rfl

/-- Explicit relation characterization for `Rack.retractSetoid R`. -/
@[simp, grind =] theorem retractSetoid_rel (x y : R) :
    retractSetoid R x y ↔ ∀ z : R, x ◃ z = y ◃ z := Iff.rfl

variable (R) in
/-- `Rack.retractSetoid R` coincides with the kernel congruence of the adjoint homomorphism
`Rack.toConj R : R →◃ Quandle.Conj (R ≃ R)`. -/
theorem retractSetoid_eq_ker_toConj : retractSetoid R = Setoid.ker (Rack.toConj R) := by
  ext x y; simp only [retractSetoid_rel, Setoid.ker_def]
  exact ⟨fun h ↦ Equiv.ext h, fun h z ↦ Equiv.congr_fun h z⟩

variable (R) in
/-- `Rack.retractSetoid R` coincides with the kernel congruence of `Rack.innerAutHom R`. -/
theorem retractSetoid_eq_ker_innerAutHom : retractSetoid R = Setoid.ker (Rack.innerAutHom R) := by
  ext x y
  simp only [retractSetoid_rel, Setoid.ker_def, innerAutHom_apply, ShelfEquiv.ext_iff,
    innerAut_apply]

/-- `Rack.retractSetoid R` is unconditionally a rack congruence on every rack `R` (without
finiteness assumptions). -/
instance instIsCongruenceRetractSetoid : IsCongruence (retractSetoid R) := by
  rw [retractSetoid_eq_ker_toConj R]; infer_instance

variable (R) in
/-- The retract quotient carrier `Ret R = R / ~_ret` of a rack `R`. -/
def Ret : Type _ := Quotient (retractSetoid R)

variable (R) in
/-- Definitional unfolding of `Rack.Ret`. -/
theorem ret_def : Ret R = Quotient (retractSetoid R) := rfl

/-- Canonical quotient rack structure on `Rack.Ret R`. -/
instance instRackRet : Rack (Ret R) := instRackQuotient (retractSetoid R)

/-- `Rack.Ret R` is finite whenever `R` is finite. -/
instance instFiniteRet [Finite R] : Finite (Ret R) := Quotient.finite (retractSetoid R)

/-- `Rack.Ret R` is nonempty whenever `R` is nonempty. -/
instance instNonemptyRet [h : Nonempty R] : Nonempty (Ret R) :=
  h.map (Quotient.mk (retractSetoid R))

/-- Canonical projection `R → Rack.Ret R` sending `x` to its retraction class. -/
def retMk (x : R) : Ret R := Quotient.mk (retractSetoid R) x

/-- Definitional unfolding of `Rack.retMk`. -/
theorem retMk_def (x : R) : retMk x = Quotient.mk (retractSetoid R) x := rfl

/-- Equality criterion for classes `Rack.retMk x = Rack.retMk y` in `Rack.Ret R`. -/
@[simp, grind =] theorem retMk_eq_iff {x y : R} :
    retMk x = retMk y ↔ ∀ z : R, x ◃ z = y ◃ z := Quotient.eq

/-- Forward rack action on `Rack.retMk` representatives in `Rack.Ret R`. -/
@[simp, grind =] theorem retMk_act (x y : R) : retMk x ◃ retMk y = retMk (x ◃ y) := rfl

/-- Inverse rack action on `Rack.retMk` representatives in `Rack.Ret R`. -/
@[simp, grind =] theorem retMk_invAct (x y : R) : retMk x ◃⁻¹ retMk y = retMk (x ◃⁻¹ y) := rfl

variable (R) in
/-- Surjectivity of `Rack.retMk : R → Rack.Ret R`. -/
theorem surjective_retMk : Function.Surjective (retMk : R → Ret R) := Quotient.mk_surjective

variable (R) in
/-- Canonical surjective retraction shelf homomorphism `R →◃ Rack.Ret R`. -/
def retHom : R →◃ Ret R := Shelf.quotientMk (retractSetoid R)

variable (R) in
/-- Definitional unfolding of `Rack.retHom`. -/
theorem retHom_def : retHom R = Shelf.quotientMk (retractSetoid R) := rfl

/-- Evaluation of `Rack.retHom R` at `x : R`. -/
@[simp, grind =] theorem retHom_apply (x : R) : retHom R x = retMk x := rfl

variable (R) in
/-- Surjectivity of the retraction homomorphism `Rack.retHom R`. -/
theorem surjective_retHom : Function.Surjective (retHom R) := Quotient.mk_surjective

variable (R) in
/-- The kernel equivalence relation of `Rack.retHom R` equals `Rack.retractSetoid R`. -/
@[simp, grind =] theorem ker_retHom : Setoid.ker (retHom R) = retractSetoid R :=
  Shelf.ker_quotientMk (retractSetoid R)

/-- A rack `R` is faithful iff its retraction equivalence relation `Rack.retractSetoid R` is the
equality relation `⊥`. -/
theorem isFaithful_iff_retractSetoid_eq_bot : IsFaithful R ↔ retractSetoid R = ⊥ := by
  rw [isFaithful_iff, Setoid.ext_iff]
  exact ⟨fun h x y ↦ ⟨fun hxy ↦ h x y hxy, fun hxy ↦ hxy ▸ fun _ ↦ rfl⟩,
    fun h x y hxy ↦ (h x y).mp hxy⟩

/-- A rack `R` is faithful iff the retraction homomorphism `Rack.retHom R : R →◃ Rack.Ret R` is
bijective. -/
theorem isFaithful_iff_bijective_retHom : IsFaithful R ↔ Function.Bijective (retHom R) := by
  rw [isFaithful_iff]
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ h x y (retMk_eq_iff.mp hxy), surjective_retHom R⟩,
    fun h x y hxy ↦ h.1 (retMk_eq_iff.mpr hxy)⟩

end Retraction

/-- Canonical quotient quandle structure on `Rack.Ret Q` when `Q` is a quandle. -/
instance instQuandleRet {Q : Type*} [Quandle Q] : Quandle (Ret Q) :=
  Quandle.instQuandleQuotient (retractSetoid Q)

section Simple
universe u v
variable {R : Type u} [Rack R]

variable (R) in
/-- A rack `R` is simple if `R` has at least two distinct elements (`Nontrivial R`) and every
surjective shelf homomorphism `f : R →◃ T` onto a rack `T` is either onto a subsingleton or
bijective. -/
def IsSimple : Prop :=
  Nontrivial R ∧
    ∀ ⦃T : Type u⦄ [Rack T] (f : R →◃ T),
      Function.Surjective f → Subsingleton T ∨ Function.Bijective f

/-- Characterization of `Rack.IsSimple R` via surjective rack homomorphisms. -/
@[simp, grind =] theorem isSimple_iff :
    IsSimple R ↔ Nontrivial R ∧
      ∀ ⦃T : Type u⦄ [Rack T] (f : R →◃ T),
        Function.Surjective f → Subsingleton T ∨ Function.Bijective f := Iff.rfl

/-- Every simple rack is nontrivial. -/
theorem IsSimple.nontrivial (h : IsSimple R) : Nontrivial R := h.1

/-- On a simple rack `R`, every rack congruence is either `⊥` or `⊤`. -/
theorem IsSimple.eq_bot_or_eq_top_of_isCongruence (h : IsSimple R) (c : Setoid R)
    [IsCongruence c] : c = ⊥ ∨ c = ⊤ := by
  rcases h.2 (Shelf.quotientMk c) (Shelf.surjective_quotientMk c) with hsub | hbij
  · exact Or.inr (Setoid.ext fun x y ↦
      ⟨fun _ ↦ trivial,
        fun _ ↦ Quotient.exact (Subsingleton.elim (Quotient.mk c x) (Quotient.mk c y))⟩)
  · exact Or.inl (Setoid.ext fun x y ↦
      ⟨fun hxy ↦ hbij.1 (Quotient.sound hxy), fun hxy ↦ hxy ▸ c.refl x⟩)

/-- If `R` is nontrivial and every rack congruence on `R` is `⊥` or `⊤`, then `R` is simple. -/
theorem IsSimple.of_congruence (hnt : Nontrivial R)
    (hcongr : ∀ c : Setoid R, IsCongruence c → c = ⊥ ∨ c = ⊤) : IsSimple R := by
  refine ⟨hnt, fun {T} _ f hf ↦ ?_⟩
  rcases hcongr (Setoid.ker f) inferInstance with hbot | htop
  · refine Or.inr ⟨fun x₁ x₂ hx ↦ ?_, hf⟩
    have hker : Setoid.ker f x₁ x₂ := hx; rwa [hbot] at hker
  · refine Or.inl ⟨fun y₁ y₂ ↦ ?_⟩
    obtain ⟨x₁, rfl⟩ := hf y₁; obtain ⟨x₂, rfl⟩ := hf y₂
    have hker : Setoid.ker f x₁ x₂ := by rw [htop]; trivial
    exact hker

/-- Congruence characterization of simple racks: `Rack.IsSimple R` holds iff `R` is nontrivial and
its only rack congruences are `⊥` and `⊤`. -/
theorem isSimple_iff_congruence :
    IsSimple R ↔ Nontrivial R ∧ ∀ c : Setoid R, IsCongruence c → c = ⊥ ∨ c = ⊤ :=
  ⟨fun h ↦ ⟨h.1, fun c hc ↦ @IsSimple.eq_bot_or_eq_top_of_isCongruence _ _ h c hc⟩,
    fun ⟨hnt, hc⟩ ↦ IsSimple.of_congruence hnt hc⟩

/-- Universe-polymorphic elimination for simple racks: every surjective shelf homomorphism
`f : R →◃ T` onto a rack `T : Type v` is either onto a subsingleton or bijective. -/
theorem IsSimple.subsingleton_or_bijective {T : Type v} [Rack T] (h : IsSimple R)
    (f : R →◃ T) (hf : Function.Surjective f) : Subsingleton T ∨ Function.Bijective f := by
  rcases h.eq_bot_or_eq_top_of_isCongruence (Setoid.ker f) with hbot | htop
  · refine Or.inr ⟨fun x₁ x₂ hx ↦ ?_, hf⟩
    have hker : Setoid.ker f x₁ x₂ := hx; rwa [hbot] at hker
  · refine Or.inl ⟨fun y₁ y₂ ↦ ?_⟩
    obtain ⟨x₁, rfl⟩ := hf y₁; obtain ⟨x₂, rfl⟩ := hf y₂
    have hker : Setoid.ker f x₁ x₂ := by rw [htop]; trivial
    exact hker

/-- Simplicity transfers across any rack equivalence `R ≃◃ R₂`. -/
theorem IsSimple.of_equiv {R₂ : Type v} [Rack R₂] (h : IsSimple R) (e : R ≃◃ R₂) :
    IsSimple R₂ := by
  have hnt : Nontrivial R₂ :=
    let ⟨x₁, x₂, hne⟩ := h.1; ⟨⟨e x₁, e x₂, fun heq ↦ hne (e.injective heq)⟩⟩
  refine IsSimple.of_congruence hnt fun c hc ↦ ?_
  let _ : IsCongruence c := hc
  let g : R →◃ Quotient c := (Shelf.quotientMk c).comp e.toShelfHom
  rcases h.eq_bot_or_eq_top_of_isCongruence (Setoid.ker g) with hbot | htop
  · refine Or.inl (Setoid.ext fun y₁ y₂ ↦ ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ c.refl y₁⟩)
    have hker : Setoid.ker g (e.symm y₁) (e.symm y₂) := by
      simp only [Setoid.ker_def, g, ShelfHom.comp_apply, ShelfEquiv.coe_toShelfHom,
        ShelfEquiv.apply_symm_apply, Shelf.quotientMk_apply]
      exact Quotient.sound hy
    rw [hbot, Setoid.bot_def] at hker; rw [Setoid.bot_def]
    simpa only [ShelfEquiv.apply_symm_apply] using congrArg e hker
  · refine Or.inr (Setoid.ext fun y₁ y₂ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
    have hker : Setoid.ker g (e.symm y₁) (e.symm y₂) := by rw [htop]; trivial
    simp only [Setoid.ker_def, g, ShelfHom.comp_apply, ShelfEquiv.coe_toShelfHom,
      ShelfEquiv.apply_symm_apply, Shelf.quotientMk_apply] at hker
    exact Quotient.exact hker

/-- Simplicity of racks is invariant under rack equivalence. -/
theorem isSimple_congr {R₂ : Type v} [Rack R₂] (e : R ≃◃ R₂) : IsSimple R ↔ IsSimple R₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Every simple rack `R` is either faithful or has indiscrete retraction congruence
`retractSetoid R = ⊤`. -/
theorem IsSimple.isFaithful_or_retractSetoid_eq_top (h : IsSimple R) :
    IsFaithful R ∨ retractSetoid R = ⊤ :=
  (h.eq_bot_or_eq_top_of_isCongruence (retractSetoid R)).imp
    isFaithful_iff_retractSetoid_eq_bot.mpr id

/-- Every simple rack `R` is either faithful or has all left translations equal
(`∀ x y z : R, x ◃ z = y ◃ z`). -/
theorem IsSimple.isFaithful_or_act_eq (h : IsSimple R) :
    IsFaithful R ∨ ∀ x y z : R, x ◃ z = y ◃ z :=
  h.isFaithful_or_retractSetoid_eq_top.imp id fun htop x y ↦ by
    have hxy : retractSetoid R x y := by rw [htop]; trivial
    exact hxy

/-- Every rack of cardinality `2` is simple. -/
theorem isSimple_of_natCard_eq_two (hcard : Nat.card R = 2) : IsSimple R := by
  classical
  have hfin : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine IsSimple.of_congruence hnt fun c _ ↦ ?_
  by_cases hbot : c = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    obtain ⟨x, y, hcxy, hyx⟩ : ∃ x y : R, c x y ∧ y ≠ x := by
      by_contra! hall
      exact hbot (Setoid.ext fun a b ↦
        ⟨fun hab ↦ (hall a b hab).symm, fun hab ↦ hab ▸ c.refl a⟩)
    obtain ⟨y', _, hy'uniq⟩ := (Nat.card_eq_two_iff' x).mp hcard
    have hcx : ∀ z : R, c x z := fun z ↦
      if hzx : z = x then hzx ▸ c.refl x
      else (hy'uniq z hzx).trans (hy'uniq y hyx).symm ▸ hcxy
    exact Setoid.ext fun a b ↦ ⟨fun _ ↦ trivial, fun _ ↦ c.trans (c.symm (hcx a)) (hcx b)⟩

end Simple
end Rack

namespace Shelf
/-- On a trivial rack `R` (`∀ x y, x ◃ y = y`), every equivalence relation `c : Setoid R` is a
rack congruence. -/
theorem IsTrivial.rackIsCongruence {R : Type*} [Rack R] (hR : IsTrivial R) (c : Setoid R) :
    Rack.IsCongruence c where
  act_rel x x' y y' _ hy := by rw [isTrivial_iff.mp hR x y, isTrivial_iff.mp hR x' y']; exact hy
  invAct_rel x x' y y' _ hy := by
    have hinv := Rack.isTrivial_iff_invAct.mp hR; rw [hinv x y, hinv x' y']; exact hy
end Shelf

namespace Rack

/-- A trivial rack `R` (`Shelf.IsTrivial R`) is simple iff `Nat.card R = 2` (for arbitrary,
possibly infinite, carrier `R`). -/
theorem isSimple_iff_natCard_eq_two_of_isTrivial {R : Type*} [Rack R] (hR : Shelf.IsTrivial R) :
    IsSimple R ↔ Nat.card R = 2 := by
  refine ⟨fun hs ↦ ?_, isSimple_of_natCard_eq_two⟩
  classical
  obtain ⟨a, b, hab⟩ := hs.nontrivial
  refine Nat.card_eq_two_iff.mpr ⟨a, b, hab, Set.eq_univ_of_forall fun z ↦ ?_⟩
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  obtain ⟨hza, hzb⟩ := hnot
  let c : Setoid R := Setoid.ker fun u : R ↦ decide (u = a ∨ u = b)
  let hc : IsCongruence c := hR.rackIsCongruence c
  rcases hs.eq_bot_or_eq_top_of_isCongruence c with hbot | htop
  · have hab_rel : c a b := by simp [c]
    rw [hbot, Setoid.bot_def] at hab_rel; exact hab hab_rel
  · have haz_rel : c a z := by rw [htop]; trivial
    have hdec : decide (a = a ∨ a = b) = decide (z = a ∨ z = b) := haz_rel
    simp only [true_or, decide_true, hza, hzb, or_self, decide_false] at hdec
    exact Bool.noConfusion hdec

/-- A trivial quandle `Shelf.Trivial X` is simple iff `Nat.card X = 2` (without finiteness
hypotheses on `X`). -/
theorem isSimple_trivial_iff_natCard_eq_two {X : Type*} :
    IsSimple (Shelf.Trivial X) ↔ Nat.card X = 2 := by
  rw [isSimple_iff_natCard_eq_two_of_isTrivial (Shelf.Trivial.isTrivial X),
    Nat.card_congr (Shelf.Trivial.equiv X)]

/-- Dichotomy for simple quandles: every simple quandle `Q` is either faithful or trivial of
cardinality `2`. -/
theorem IsSimple.isFaithful_or_isTrivial_and_natCard_eq_two {Q : Type*} [Quandle Q]
    (h : IsSimple Q) : IsFaithful Q ∨ (Shelf.IsTrivial Q ∧ Nat.card Q = 2) := by
  rcases h.isFaithful_or_act_eq with hfaith | hact
  · exact Or.inl hfaith
  · have htriv : Shelf.IsTrivial Q :=
      Shelf.isTrivial_iff.mpr fun x y ↦ (hact x y y).trans Quandle.fix
    exact Or.inr ⟨htriv, (isSimple_iff_natCard_eq_two_of_isTrivial htriv).mp h⟩

/-- Every non-trivial simple quandle `Q` (`¬ Shelf.IsTrivial Q`) is faithful. -/
theorem IsSimple.isFaithful_of_not_isTrivial {Q : Type*} [Quandle Q]
    (h : IsSimple Q) (hnt : ¬ Shelf.IsTrivial Q) : IsFaithful Q :=
  h.isFaithful_or_isTrivial_and_natCard_eq_two.resolve_right fun ⟨htriv, _⟩ ↦ hnt htriv

/-! ### Explicit Two-Element Cyclic Flip Rack and Dihedral Models -/

/-- Two-element cyclic flip rack over `ZMod 2` with `x ◃ y = y + 1` and `x ◃⁻¹ y = y - 1`,
exhibiting a non-quandle simple rack with `retractSetoid = ⊤` and `¬ Shelf.IsTrivial`. -/
@[ext] structure ZModTwoFlip where
  /-- Wraps an element of `ZMod 2` into `Rack.ZModTwoFlip`. -/
  ofVal ::
  /-- Underlying `ZMod 2` coordinate of `Rack.ZModTwoFlip`. -/
  val : ZMod 2

namespace ZModTwoFlip
/-- Canonical bijection between `Rack.ZModTwoFlip` and `ZMod 2`. -/
def equiv : ZModTwoFlip ≃ ZMod 2 := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Rack.ZModTwoFlip.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : ZModTwoFlip) : equiv x = x.val := rfl

/-- Evaluation of `Rack.ZModTwoFlip.equiv.symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : ZMod 2) : equiv.symm x = ofVal x := rfl

/-- Cyclic flip rack structure on `Rack.ZModTwoFlip` (`x ◃ y = y + 1`, `x ◃⁻¹ y = y - 1`). -/
instance instRack : Rack ZModTwoFlip where
  act _ y := ⟨y.val + 1⟩; self_distrib := rfl; invAct _ y := ⟨y.val - 1⟩
  left_inv _ y := ZModTwoFlip.ext (add_sub_cancel_right y.val 1)
  right_inv _ y := ZModTwoFlip.ext (sub_add_cancel y.val 1)

/-- Underlying `ZMod 2` value of `x ◃ y` in `Rack.ZModTwoFlip`. -/
@[simp, grind =] theorem val_act (x y : ZModTwoFlip) : (x ◃ y).val = y.val + 1 := rfl

/-- Underlying `ZMod 2` value of `x ◃⁻¹ y` in `Rack.ZModTwoFlip`. -/
@[simp, grind =] theorem val_invAct (x y : ZModTwoFlip) : (x ◃⁻¹ y).val = y.val - 1 := rfl

/-- `Rack.ZModTwoFlip` carries a `Fintype` structure inherited from `ZMod 2`. -/
instance instFintype : Fintype ZModTwoFlip := Fintype.ofEquiv (ZMod 2) equiv.symm

/-- `Rack.ZModTwoFlip` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial ZModTwoFlip := equiv.symm.injective.nontrivial

/-- `Rack.ZModTwoFlip` has decidable equality inherited from `ZMod 2`. -/
instance instDecidableEq : DecidableEq ZModTwoFlip := equiv.decidableEq

/-- `Rack.ZModTwoFlip` has finite cardinality `2`. -/
@[simp] theorem card_eq_two : Fintype.card ZModTwoFlip = 2 := by decide

/-- `Rack.ZModTwoFlip` has `Nat.card` equal to `2`. -/
theorem natCard_eq_two : Nat.card ZModTwoFlip = 2 :=
  (Nat.card_congr equiv).trans (Nat.card_zmod 2)
end ZModTwoFlip

/-- The `2`-element cyclic flip rack `Rack.ZModTwoFlip` is simple. -/
theorem isSimple_zModTwoFlip : IsSimple ZModTwoFlip :=
  isSimple_of_natCard_eq_two ZModTwoFlip.natCard_eq_two

/-- The retraction congruence of `Rack.ZModTwoFlip` is `⊤` (all left translations equal the flip
permutation `y ↦ y + 1`). -/
@[simp] theorem retractSetoid_zModTwoFlip : retractSetoid ZModTwoFlip = ⊤ :=
  Setoid.ext fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ rfl⟩

/-- `Rack.ZModTwoFlip` is not faithful. -/
theorem not_isFaithful_zModTwoFlip : ¬ IsFaithful ZModTwoFlip := by
  rw [isFaithful_iff_retractSetoid_eq_bot, retractSetoid_zModTwoFlip]; intro h
  have h01 : (⊥ : Setoid ZModTwoFlip) ⟨0⟩ ⟨1⟩ := h ▸ trivial
  exact absurd (congrArg ZModTwoFlip.val h01) (by decide)

/-- `Rack.ZModTwoFlip` is not a trivial shelf (`0 ◃ 0 = 1 ≠ 0`). -/
theorem not_isTrivial_zModTwoFlip : ¬ Shelf.IsTrivial ZModTwoFlip := by
  rw [Shelf.isTrivial_iff]; intro h
  exact absurd (congrArg ZModTwoFlip.val (h ⟨0⟩ ⟨0⟩)) (by decide)

/-- `Rack.ZModTwoFlip` is not idempotent (`∃ x, x ◃ x ≠ x`). -/
theorem exists_act_self_ne_zModTwoFlip : ∃ x : ZModTwoFlip, x ◃ x ≠ x :=
  ⟨⟨0⟩, fun h ↦ absurd (congrArg ZModTwoFlip.val h) (by decide)⟩

end Rack

namespace Quandle

private lemma dihedral_three_cover {a b : ZMod 3} (hab : a ≠ b) (w : ZMod 3) :
    w = a ∨ w = b ∨ w = 2 * a - b := by
  revert a b w; decide

/-- The `3`-element dihedral quandle `Quandle.Dihedral 3` is simple (and faithful). -/
theorem isSimple_dihedral_three : Rack.IsSimple (Dihedral 3) := by
  refine Rack.IsSimple.of_congruence inferInstance fun c hc ↦ ?_
  let _ : Rack.IsCongruence c := hc
  by_cases hbot : c = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    obtain ⟨x, y, hcxy, hxy⟩ : ∃ x y : Dihedral 3, c x y ∧ x ≠ y := by
      by_contra! hall
      exact hbot (Setoid.ext fun u v ↦ ⟨hall u v, fun huv ↦ huv ▸ c.refl u⟩)
    have hcx_act : c x (x ◃ y) := by
      simpa only [Quandle.fix] using Shelf.IsCongruence.act_rel (c.refl x) hcxy
    have hcx : ∀ z : Dihedral 3, c x z := fun z ↦ by
      rcases dihedral_three_cover (fun h ↦ hxy (Dihedral.ext h)) (Dihedral.toZMod z) with
        hza | hzb | hzact
      · exact Dihedral.ext hza ▸ c.refl x
      · exact Dihedral.ext hzb ▸ hcxy
      · exact Dihedral.ext (hzact.trans (Dihedral.toZMod_act x y).symm) ▸ hcx_act
    exact Setoid.ext fun u v ↦ ⟨fun _ ↦ trivial, fun _ ↦ c.trans (c.symm (hcx u)) (hcx v)⟩

/-- On `Quandle.Dihedral 4`, `Rack.retractSetoid` is not `⊥` (`0` and `2` induce the same
reflection). -/
theorem retractSetoid_dihedral_four_ne_bot : Rack.retractSetoid (Dihedral 4) ≠ ⊥ :=
  fun h ↦ not_isFaithful_dihedral_four (Rack.isFaithful_iff_retractSetoid_eq_bot.mpr h)

/-- On `Quandle.Dihedral 4`, `Rack.retractSetoid` is not `⊤` (`0` and `1` induce distinct
reflections). -/
theorem retractSetoid_dihedral_four_ne_top : Rack.retractSetoid (Dihedral 4) ≠ ⊤ := by
  intro h
  have h01 : Rack.retractSetoid (Dihedral 4) (Dihedral.ofZMod 0) (Dihedral.ofZMod 1) := by
    rw [h]; trivial
  have hval := congrArg Dihedral.toZMod (h01 (Dihedral.ofZMod 0))
  simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] at hval
  exact absurd hval (by decide)

private lemma dihedral_four_retract_iff_parity (a b : ZMod 4) :
    (∀ c : ZMod 4, 2 * a - c = 2 * b - c) ↔ (a.val : ZMod 2) = (b.val : ZMod 2) := by
  revert a b; decide

private lemma dihedralFourParityHom_congr {x y : Dihedral 4}
    (hxy : Rack.retractSetoid (Dihedral 4) x y) :
    dihedralFourParityHom x = dihedralFourParityHom y :=
  Shelf.Trivial.ext <| (dihedral_four_retract_iff_parity _ _).mp fun c ↦ by
    simpa only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] using
      congrArg Dihedral.toZMod (hxy (Dihedral.ofZMod c))

private lemma bijective_retDihedralFourLift :
    Function.Bijective
      (Shelf.quotientLift (Rack.retractSetoid (Dihedral 4)) dihedralFourParityHom
        fun _ _ hxy ↦ dihedralFourParityHom_congr hxy) := by
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y h ↦ Quotient.sound fun z ↦
      Dihedral.ext <| by
        rw [Dihedral.toZMod_act, Dihedral.toZMod_act]
        exact (dihedral_four_retract_iff_parity _ _).mpr (congrArg Shelf.Trivial.val h) _,
    fun u ↦ let ⟨x, hx⟩ := surjective_dihedralFourParityHom u; ⟨Rack.retMk x, hx⟩⟩

/-- Explicit quandle isomorphism `Rack.Ret (Quandle.Dihedral 4) ≃◃ Shelf.Trivial (ZMod 2)` sending
the retraction class of `x` to its parity modulo `2`. -/
noncomputable def retDihedralFourEquiv :
    Rack.Ret (Dihedral 4) ≃◃ Shelf.Trivial (ZMod 2) :=
  ShelfEquiv.ofBijective
    (Shelf.quotientLift (Rack.retractSetoid (Dihedral 4)) dihedralFourParityHom
      (by exact fun _ _ hxy ↦ dihedralFourParityHom_congr hxy))
    (by exact bijective_retDihedralFourLift)

/-- Underlying `ZMod 2` value of `Quandle.retDihedralFourEquiv (Rack.retMk x)`. -/
@[simp, grind =] theorem val_retDihedralFourEquiv_retMk (x : Dihedral 4) :
    (retDihedralFourEquiv (Rack.retMk x)).val = ((Dihedral.toZMod x).val : ZMod 2) := rfl

/-- The retraction quotient `Rack.Ret (Quandle.Dihedral 4)` has cardinality `2`. -/
theorem natCard_ret_dihedral_four : Nat.card (Rack.Ret (Quandle.Dihedral 4)) = 2 :=
  (Nat.card_congr (retDihedralFourEquiv.toEquiv.trans (Shelf.Trivial.equiv (ZMod 2)))).trans
    (Nat.card_zmod 2)

/-- `Quandle.Dihedral 4` (`R₄`) is not simple (`⊥ ≠ retractSetoid (Dihedral 4) ≠ ⊤`). -/
theorem not_isSimple_dihedral_four : ¬ Rack.IsSimple (Dihedral 4) := fun hs ↦
  (hs.eq_bot_or_eq_top_of_isCongruence (Rack.retractSetoid (Dihedral 4))).elim
    retractSetoid_dihedral_four_ne_bot retractSetoid_dihedral_four_ne_top

end Quandle

/-! ### Nontrivial Separation Witnesses -/

namespace Shelf

/-- Nontrivial positive and negative witnesses for `Shelf.IsCongruence`. -/
theorem exists_nontrivial_isCongruence_and_not :
    (∃ (S : Type) (_ : Shelf S) (_ : Nontrivial S) (c : Setoid S),
      c ≠ ⊥ ∧ c ≠ ⊤ ∧ IsCongruence c) ∧
    (∃ (S : Type) (_ : Shelf S) (_ : Nontrivial S) (c : Setoid S), ¬ IsCongruence c) := by
  have h4 : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⟨Quandle.Dihedral 4, inferInstance, inferInstance,
      Rack.retractSetoid (Quandle.Dihedral 4), Quandle.retractSetoid_dihedral_four_ne_bot,
      Quandle.retractSetoid_dihedral_four_ne_top, inferInstance⟩,
    ⟨Quandle.Dihedral 3, inferInstance, inferInstance,
      Setoid.ker (fun x : Quandle.Dihedral 3 ↦ decide (Quandle.Dihedral.toZMod x = 0)),
      fun hc ↦ ?_⟩⟩
  have h11 : Setoid.ker (fun x : Quandle.Dihedral 3 ↦ decide (Quandle.Dihedral.toZMod x = 0))
      (Quandle.Dihedral.ofZMod 1) (Quandle.Dihedral.ofZMod 1) := rfl
  have h12 : Setoid.ker (fun x : Quandle.Dihedral 3 ↦ decide (Quandle.Dihedral.toZMod x = 0))
      (Quandle.Dihedral.ofZMod 1) (Quandle.Dihedral.ofZMod 2) := by
    change decide (Quandle.Dihedral.toZMod (Quandle.Dihedral.ofZMod (1 : ZMod 3)) = 0) =
      decide (Quandle.Dihedral.toZMod (Quandle.Dihedral.ofZMod (2 : ZMod 3)) = 0)
    simp only [Quandle.Dihedral.toZMod_ofZMod]; decide
  have hbad := hc.act_rel h11 h12
  change decide (Quandle.Dihedral.toZMod
      (Quandle.Dihedral.ofZMod (1 : ZMod 3) ◃ Quandle.Dihedral.ofZMod 1) = 0) =
    decide (Quandle.Dihedral.toZMod
      (Quandle.Dihedral.ofZMod (1 : ZMod 3) ◃ Quandle.Dihedral.ofZMod 2) = 0) at hbad
  simp only [Quandle.Dihedral.toZMod_act, Quandle.Dihedral.toZMod_ofZMod] at hbad
  exact absurd hbad (by decide)

end Shelf

namespace Rack

/-- Witness on a nontrivial (infinite) rack of a shelf congruence that is not a rack congruence. -/
theorem exists_nontrivial_shelfIsCongruence_not_rackIsCongruence :
    ∃ (R : Type) (_ : Rack R) (_ : Nontrivial R) (c : Setoid R),
      Shelf.IsCongruence c ∧ ¬ IsCongruence c :=
  ⟨IntShift, inferInstance, inferInstance, IntShift.nonnegCollapseSetoid,
    inferInstance, IntShift.not_rackIsCongruence_nonnegCollapseSetoid⟩

/-- Nontrivial positive and negative witnesses for `Rack.IsCongruence`. -/
theorem exists_nontrivial_isCongruence_and_not :
    (∃ (R : Type) (_ : Rack R) (_ : Nontrivial R) (c : Setoid R),
      c ≠ ⊥ ∧ c ≠ ⊤ ∧ IsCongruence c) ∧
    (∃ (R : Type) (_ : Rack R) (_ : Nontrivial R) (c : Setoid R), ¬ IsCongruence c) := by
  have h4 : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨⟨Quandle.Dihedral 4, inferInstance, inferInstance,
      retractSetoid (Quandle.Dihedral 4), Quandle.retractSetoid_dihedral_four_ne_bot,
      Quandle.retractSetoid_dihedral_four_ne_top, inferInstance⟩,
    ⟨IntShift, inferInstance, inferInstance, IntShift.nonnegCollapseSetoid,
      IntShift.not_rackIsCongruence_nonnegCollapseSetoid⟩⟩

/-- Nontrivial positive and negative witnesses for `Rack.IsSimple` on racks and quandles. -/
theorem exists_nontrivial_isSimple_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), IsSimple Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), ¬ IsSimple Q) := by
  have h4 : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨⟨Quandle.Dihedral 3, inferInstance, inferInstance, Quandle.isSimple_dihedral_three⟩,
    ⟨Quandle.Dihedral 4, inferInstance, inferInstance, Quandle.not_isSimple_dihedral_four⟩⟩

end Rack

end
