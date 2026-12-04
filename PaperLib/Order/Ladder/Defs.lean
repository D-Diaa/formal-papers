module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Basic.Finite.Sigma
import Mathlib.Order.Hom.Set
import Mathlib.Order.ULift

/-!
# Ladders, Small-Fiber Classes, Ladder Extrema, and Filteredness

This module develops discrete ladders (`Order.Ladder`) as universe-relative classes of index sets
containing a singleton and closed under quotients (surjections) and dependent sums. Every ladder
induces corresponding notions of small joins and meets (`Order.HasLadderSup`, `Order.HasLadderInf`),
ladder-filtered preorders and subsets (`Order.IsLadderFiltered`, `Order.IsLadderFilteredOn`),
ladder-filtered suprema and infima (`Order.HasLadderFilteredSup`, `Order.HasLadderFilteredInf`),
and preservation predicates (`Order.PreservesLadderSup`, `Order.PreservesLadderInf`,
`Order.PreservesLadderFilteredSup`, `Order.PreservesLadderFilteredInf`).

## Main declarations

- `Order.Ladder`: class of `Type u` index sets containing `PUnit.{u + 1}` and closed under
  surjective images and dependent sums, with `PartialOrder`, `BoundedOrder`, and helpers
  `Order.Ladder.mem_unique`, `Order.Ladder.mem_of_equiv`, `Order.Ladder.mem_of_nonempty_subtype`,
  and `Order.Ladder.mem_of_mono_mem`.
- Canonical ladders: `Order.Ladder.singleton` (`0`), `Order.Ladder.subsingleton` (`0⁺`),
  `Order.Ladder.all` (`∞`), `Order.Ladder.nonempty` (`∞*`), `Order.Ladder.ofRegularCardinal` (`κ`),
  `Order.Ladder.ofRegularCardinalNonempty` (`κ*`), `Order.Ladder.finite` (`ω`), and
  `Order.Ladder.finiteNonempty` (`ω*`).
- `Order.Ladder.HasSmallFibers`, `Order.Ladder.SmallFiberClass`,
  `Order.Ladder.equivSmallFiberClass`: equivalence between ladders and small-fiber classes of maps.
- `Order.HasLadderSup`, `Order.HasLadderInf`, `Order.ladderSup`, `Order.ladderInf`,
  `Order.IsLadderFiltered`, `Order.IsLadderFilteredOn`, `Order.HasLadderFilteredSup`,
  `Order.HasLadderFilteredInf`, `Order.ladderFilteredSup`, `Order.ladderFilteredInf`,
  `Order.PreservesLadderSup`, `Order.PreservesLadderInf`, `Order.PreservesLadderFilteredSup`, and
  `Order.PreservesLadderFilteredInf`.
-/

@[expose] public section

namespace Order

universe u

/-! ### Ladders and Canonical Examples -/

/-- A *ladder* in universe `u` is a collection of small index types `Mem : Type u → Prop`
containing `PUnit.{u + 1}` and closed under surjective images and dependent sums. -/
structure Ladder : Type (u + 1) where
  /-- Membership predicate on index types in `Type u`. -/
  Mem : Type u → Prop
  /-- Every ladder contains the canonical singleton `PUnit.{u + 1}`. -/
  mem_punit : Mem PUnit.{u + 1}
  /-- Ladders are closed under surjective images (quotients). -/
  mem_of_surjective : ∀ {I J : Type u} {f : I → J}, Function.Surjective f → Mem I → Mem J
  /-- Ladders are closed under dependent sums. -/
  mem_sigma : ∀ {I : Type u} {J : I → Type u}, Mem I → (∀ i, Mem (J i)) → Mem (Σ i, J i)

namespace Ladder

open scoped Cardinal

@[ext]
theorem ext {α β : Ladder.{u}} (h : ∀ I : Type u, α.Mem I ↔ β.Mem I) : α = β := by
  cases α; cases β; simp only [mk.injEq]; funext I; exact propext (h I)

instance : PartialOrder Ladder.{u} where
  le α β := ∀ I : Type u, α.Mem I → β.Mem I
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ I hI := h₂₃ I (h₁₂ I hI)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun I ↦ ⟨h₁₂ I, h₂₁ I⟩

/-- Inclusion ordering on `Order.Ladder`. -/
@[simp, grind =]
theorem le_iff {α β : Ladder.{u}} : α ≤ β ↔ ∀ I : Type u, α.Mem I → β.Mem I := Iff.rfl

/-- Every ladder contains every nonempty subsingleton type. -/
theorem mem_unique (α : Ladder.{u}) {I : Type u} [Nonempty I] [Subsingleton I] : α.Mem I := by
  let ⟨i₀⟩ := ‹Nonempty I›
  exact α.mem_of_surjective (f := fun _ : PUnit.{u + 1} ↦ i₀)
    (fun i ↦ ⟨PUnit.unit, Subsingleton.elim i₀ i⟩) α.mem_punit

/-- Ladders are closed under equivalences. -/
theorem mem_of_equiv (α : Ladder.{u}) {I J : Type u} (e : I ≃ J) (hI : α.Mem I) : α.Mem J :=
  α.mem_of_surjective e.surjective hI

/-- Membership in a ladder is invariant under equivalence. -/
theorem mem_iff_of_equiv (α : Ladder.{u}) {I J : Type u} (e : I ≃ J) : α.Mem I ↔ α.Mem J :=
  ⟨α.mem_of_equiv e, α.mem_of_equiv e.symm⟩

/-- Every nonempty subtype of a type in `α` also belongs to `α` (via retraction). -/
theorem mem_of_nonempty_subtype (α : Ladder.{u}) {I : Type u} {p : I → Prop}
    (hne : Nonempty {i : I // p i}) (hI : α.Mem I) : α.Mem {i : I // p i} := by
  classical
  let ⟨x₀⟩ := hne
  refine α.mem_of_surjective (f := fun i ↦ if hi : p i then ⟨i, hi⟩ else x₀) (fun x ↦ ?_) hI
  exact ⟨x.1, dite_eq_left x.2⟩

/-- Monotonicity of ladder membership with respect to `α ≤ β`. -/
theorem mem_of_mono_mem {α β : Ladder.{u}} (h : α ≤ β) {I : Type u} (hI : α.Mem I) : β.Mem I :=
  h I hI

/-- The minimal ladder `0`, consisting of nonempty subsingletons (singletons). -/
def singleton : Ladder.{u} where
  Mem I := Nonempty I ∧ Subsingleton I
  mem_punit := ⟨⟨PUnit.unit⟩, inferInstance⟩
  mem_of_surjective {_ _ f} hf hI := by
    obtain ⟨⟨i₀⟩, _⟩ := hI
    refine ⟨⟨f i₀⟩, ⟨fun y₁ y₂ ↦ ?_⟩⟩
    obtain ⟨x₁, rfl⟩ := hf y₁
    obtain ⟨x₂, rfl⟩ := hf y₂
    rw [Subsingleton.elim x₁ x₂]
  mem_sigma {_ J} hI hJ := by
    obtain ⟨⟨i₀⟩, _⟩ := hI
    have : ∀ i, Nonempty (J i) := fun i ↦ (hJ i).1
    have : ∀ i, Subsingleton (J i) := fun i ↦ (hJ i).2
    refine ⟨⟨⟨i₀, Classical.arbitrary _⟩⟩, ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩⟩
    obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
    rw [Subsingleton.elim j₁ j₂]

/-- Membership characterization for `Order.Ladder.singleton`. -/
@[simp, grind =]
theorem mem_singleton_iff {I : Type u} : singleton.Mem I ↔ Nonempty I ∧ Subsingleton I := Iff.rfl

/-- The ladder `0⁺`, consisting of all subsingletons (singletons and empty types). -/
def subsingleton : Ladder.{u} where
  Mem I := Subsingleton I
  mem_punit := inferInstance
  mem_of_surjective hf _ := ⟨fun y₁ y₂ ↦ by
    obtain ⟨x₁, rfl⟩ := hf y₁
    obtain ⟨x₂, rfl⟩ := hf y₂
    rw [Subsingleton.elim x₁ x₂]⟩
  mem_sigma _ hJ := ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
    rw [Subsingleton.elim j₁ j₂]⟩

/-- Membership characterization for `Order.Ladder.subsingleton`. -/
@[simp, grind =]
theorem mem_subsingleton_iff {I : Type u} : subsingleton.Mem I ↔ Subsingleton I := Iff.rfl

/-- The maximal ladder `∞`, containing all types in `Type u`. -/
def all : Ladder.{u} where
  Mem _ := True
  mem_punit := trivial
  mem_of_surjective _ _ := trivial
  mem_sigma _ _ := trivial

/-- Membership characterization for `Order.Ladder.all`. -/
@[simp, grind =]
theorem mem_all_iff {I : Type u} : all.Mem I ↔ True := Iff.rfl

/-- The ladder `∞*`, containing all nonempty types in `Type u`. -/
def nonempty : Ladder.{u} where
  Mem I := Nonempty I
  mem_punit := ⟨PUnit.unit⟩
  mem_of_surjective {_ _ f} _ hI := let ⟨i⟩ := hI; ⟨f i⟩
  mem_sigma hI hJ := let ⟨i⟩ := hI; let ⟨j⟩ := hJ i; ⟨⟨i, j⟩⟩

/-- Membership characterization for `Order.Ladder.nonempty`. -/
@[simp, grind =]
theorem mem_nonempty_iff {I : Type u} : nonempty.Mem I ↔ Nonempty I := Iff.rfl

instance : BoundedOrder Ladder.{u} where
  bot := singleton
  top := all
  bot_le α _ hI := let ⟨_, _⟩ := hI; α.mem_unique
  le_top _ _ _ := trivial

/-- The ladder `κ` of types of cardinality strictly less than a regular cardinal `κ`. -/
def ofRegularCardinal (κ : Cardinal.{u}) (hκ : κ.IsRegular) : Ladder.{u} where
  Mem I := #I < κ
  mem_punit := by rw [Cardinal.mk_punit]; simpa only [Nat.cast_one] using hκ.nat_lt 1
  mem_of_surjective hf hI := lt_of_le_of_lt (Cardinal.mk_le_of_surjective hf) hI
  mem_sigma hI hJ := by rw [Cardinal.mk_sigma]; exact Cardinal.sum_lt_of_isRegular hκ hI hJ

/-- Membership characterization for `Order.Ladder.ofRegularCardinal`. -/
@[simp, grind =]
theorem mem_ofRegularCardinal_iff {κ : Cardinal.{u}} {hκ : κ.IsRegular} {I : Type u} :
    (ofRegularCardinal κ hκ).Mem I ↔ #I < κ := Iff.rfl

/-- The ladder `κ*` of nonempty types of cardinality strictly less than a regular cardinal `κ`. -/
def ofRegularCardinalNonempty (κ : Cardinal.{u}) (hκ : κ.IsRegular) : Ladder.{u} where
  Mem I := Nonempty I ∧ #I < κ
  mem_punit := ⟨⟨PUnit.unit⟩, by
    rw [Cardinal.mk_punit]; simpa only [Nat.cast_one] using hκ.nat_lt 1⟩
  mem_of_surjective {_ _ f} hf hI :=
    ⟨let ⟨i⟩ := hI.1; ⟨f i⟩, lt_of_le_of_lt (Cardinal.mk_le_of_surjective hf) hI.2⟩
  mem_sigma hI hJ :=
    ⟨let ⟨i⟩ := hI.1; let ⟨j⟩ := (hJ i).1; ⟨⟨i, j⟩⟩,
      by rw [Cardinal.mk_sigma]; exact Cardinal.sum_lt_of_isRegular hκ hI.2 fun i ↦ (hJ i).2⟩

/-- Membership characterization for `Order.Ladder.ofRegularCardinalNonempty`. -/
@[simp, grind =]
theorem mem_ofRegularCardinalNonempty_iff {κ : Cardinal.{u}} {hκ : κ.IsRegular} {I : Type u} :
    (ofRegularCardinalNonempty κ hκ).Mem I ↔ Nonempty I ∧ #I < κ := Iff.rfl

/-- The ladder `ω` of finite types. -/
def finite : Ladder.{u} where
  Mem I := Finite I
  mem_punit := inferInstance
  mem_of_surjective {_ _ f} hf hI := have := hI; Finite.of_surjective f hf
  mem_sigma hI hJ := by have := hI; have := hJ; infer_instance

/-- Membership characterization for `Order.Ladder.finite`. -/
@[simp, grind =]
theorem mem_finite_iff {I : Type u} : finite.Mem I ↔ Finite I := Iff.rfl

/-- The ladder `ω*` of nonempty finite types. -/
def finiteNonempty : Ladder.{u} where
  Mem I := Nonempty I ∧ Finite I
  mem_punit := ⟨⟨PUnit.unit⟩, inferInstance⟩
  mem_of_surjective {_ _ f} hf hI :=
    ⟨let ⟨i⟩ := hI.1; ⟨f i⟩, have := hI.2; Finite.of_surjective f hf⟩
  mem_sigma {_ J} hI hJ :=
    ⟨let ⟨i⟩ := hI.1; let ⟨j⟩ := (hJ i).1; ⟨⟨i, j⟩⟩,
      by have := hI.2; have : ∀ i, Finite (J i) := fun i ↦ (hJ i).2; infer_instance⟩

/-- Membership characterization for `Order.Ladder.finiteNonempty`. -/
@[simp, grind =]
theorem mem_finiteNonempty_iff {I : Type u} :
    finiteNonempty.Mem I ↔ Nonempty I ∧ Finite I := Iff.rfl

/-- Every nonempty finite type is finite (`ω* ≤ ω`). -/
theorem finiteNonempty_le_finite : finiteNonempty.{u} ≤ finite.{u} := fun _ h ↦ h.2

/-- Every singleton is nonempty and finite (`0 ≤ ω*`). -/
theorem singleton_le_finiteNonempty : singleton.{u} ≤ finiteNonempty.{u} :=
  fun _ h ↦ ⟨h.1, @Finite.of_subsingleton _ h.2⟩

/-- `0 ≤ 0⁺`. -/
theorem singleton_le_subsingleton : singleton.{u} ≤ subsingleton.{u} := fun _ h ↦ h.2

/-- `0⁺ ≤ ω`. -/
theorem subsingleton_le_finite : subsingleton.{u} ≤ finite.{u} :=
  fun _ h ↦ @Finite.of_subsingleton _ h

/-- `ω` coincides with `ofRegularCardinal ℵ₀`. -/
theorem finite_eq_ofRegularCardinal_aleph0 :
    finite.{u} = ofRegularCardinal Cardinal.aleph0 Cardinal.isRegular_aleph0 := by
  ext I; simp [Cardinal.mk_lt_aleph0_iff]

/-- `ω*` coincides with `ofRegularCardinalNonempty ℵ₀`. -/
theorem finiteNonempty_eq_ofRegularCardinalNonempty_aleph0 :
    finiteNonempty.{u} = ofRegularCardinalNonempty Cardinal.aleph0 Cardinal.isRegular_aleph0 := by
  ext I; simp [Cardinal.mk_lt_aleph0_iff]

/-! ### Small-Fiber Characterization -/

/-- A function `f : X → Y` has `α`-small fibers if every fiber `{x : X // f x = y}` belongs to
`α`. -/
def HasSmallFibers (α : Ladder.{u}) {X Y : Type u} (f : X → Y) : Prop :=
  ∀ y : Y, α.Mem {x : X // f x = y}

/-- Unfolding equation for `Order.Ladder.HasSmallFibers`. -/
theorem hasSmallFibers_def (α : Ladder.{u}) {X Y : Type u} (f : X → Y) :
    α.HasSmallFibers f = (∀ y : Y, α.Mem {x : X // f x = y}) := rfl

/-- Membership characterization for `Order.Ladder.HasSmallFibers`. -/
@[simp, grind =]
theorem hasSmallFibers_iff {α : Ladder.{u}} {X Y : Type u} {f : X → Y} :
    α.HasSmallFibers f ↔ ∀ y : Y, α.Mem {x : X // f x = y} := Iff.rfl

/-- A *small-fiber class* of maps between `Type u` sets is a class containing identities and
closed under composition, pullbacks, indexed sums (`Sigma.map id`), descent along surjections,
and left cancellation after surjections. -/
@[ext]
structure SmallFiberClass : Type (u + 1) where
  /-- Predicate selecting maps in the class. -/
  MemMap : ∀ {X Y : Type u}, (X → Y) → Prop
  /-- Every identity map belongs to the class. -/
  memMap_id : ∀ (X : Type u), MemMap (id : X → X)
  /-- Closure under composition. -/
  memMap_comp :
    ∀ {X Y Z : Type u} {f : X → Y} {g : Y → Z}, MemMap f → MemMap g → MemMap (g ∘ f)
  /-- Closure under pullback along arbitrary maps. -/
  memMap_pullback :
    ∀ {X Y Z : Type u} {f : X → Z} {g : Y → Z},
      MemMap f → MemMap (fun p : {p : X × Y // f p.1 = g p.2} ↦ p.1.2)
  /-- Descent along surjections: if the pullback along a surjection is in the class, so is `f`. -/
  memMap_of_pullback_surjective :
    ∀ {X Y Z : Type u} {f : X → Z} {g : Y → Z},
      Function.Surjective g →
      MemMap (fun p : {p : X × Y // f p.1 = g p.2} ↦ p.1.2) →
      MemMap f
  /-- Left cancellation after surjections. -/
  memMap_of_comp_surjective :
    ∀ {A B C : Type u} {f : A → B} {g : B → C},
      Function.Surjective f → MemMap (g ∘ f) → MemMap g
  /-- Closure under indexed sums (coproducts) of maps. -/
  memMap_sigma :
    ∀ {I : Type u} {X Y : I → Type u} {f : ∀ i, X i → Y i},
      (∀ i, MemMap (f i)) → MemMap (Sigma.map id f)

namespace SmallFiberClass

/-- Every bijection belongs to any small-fiber class. -/
theorem memMap_of_equiv (ℱ : SmallFiberClass.{u}) {X Y : Type u} (e : X ≃ Y) :
    ℱ.MemMap e := by
  have hcomp : (e : X → Y) ∘ (e.symm : Y → X) = id := funext e.apply_symm_apply
  refine ℱ.memMap_of_comp_surjective e.symm.surjective ?_
  rw [hcomp]
  exact ℱ.memMap_id Y

end SmallFiberClass

/-- Ladders in `Type u` are in bijection with small-fiber classes of maps in `Type u`. -/
noncomputable def equivSmallFiberClass : Ladder.{u} ≃ SmallFiberClass.{u} where
  toFun α :=
    { MemMap := fun f ↦ α.HasSmallFibers f
      memMap_id := fun _ x ↦ by
        have : Nonempty {y // id y = x} := ⟨⟨x, rfl⟩⟩
        have : Subsingleton {y // id y = x} := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
        exact α.mem_unique
      memMap_comp := fun {X Y Z f g} hf hg z ↦ by
        let e : (Σ y : {y : Y // g y = z}, {x : X // f x = y.1}) ≃ {x : X // (g ∘ f) x = z} :=
          { toFun := fun p ↦ ⟨p.2.1, by simp [p.2.2, p.1.2]⟩
            invFun := fun x ↦ ⟨⟨f x.1, x.2⟩, ⟨x.1, rfl⟩⟩
            left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        exact α.mem_of_equiv e (α.mem_sigma (hg z) fun y ↦ hf y.1)
      memMap_pullback := fun {X Y Z f g} hf y ↦ by
        let e : {x : X // f x = g y} ≃ {p : {p : X × Y // f p.1 = g p.2} // p.1.2 = y} :=
          { toFun := fun x ↦ ⟨⟨(x.1, y), x.2⟩, rfl⟩
            invFun := fun p ↦ ⟨p.1.1.1, by rw [p.1.2, p.2]⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨⟨_, _⟩, _⟩, rfl⟩ ↦ rfl }
        exact α.mem_of_equiv e (hf (g y))
      memMap_of_pullback_surjective := fun {X Y Z f g} hg hp z ↦ by
        obtain ⟨y, rfl⟩ := hg z
        let e : {p : {p : X × Y // f p.1 = g p.2} // p.1.2 = y} ≃ {x : X // f x = g y} :=
          { toFun := fun p ↦ ⟨p.1.1.1, by rw [p.1.2, p.2]⟩
            invFun := fun x ↦ ⟨⟨(x.1, y), x.2⟩, rfl⟩
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, rfl⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        exact α.mem_of_equiv e (hp y)
      memMap_of_comp_surjective := fun {A B C f g} hf hgf c ↦ by
        refine α.mem_of_surjective (f := fun a : {a : A // (g ∘ f) a = c} ↦ ⟨f a.1, a.2⟩)
          (fun b ↦ ?_) (hgf c)
        obtain ⟨a, ha⟩ := hf b.1
        exact ⟨⟨a, by simp [ha, b.2]⟩, Subtype.ext ha⟩
      memMap_sigma := fun {I X Y f} hf ⟨i, y⟩ ↦ by
        refine α.mem_of_surjective
          (f := fun x : {x : X i // f i x = y} ↦
            ⟨⟨i, x.1⟩, by dsimp [Sigma.map]; rw [x.2]⟩)
          (fun p ↦ ?_) (hf i y)
        rcases p with ⟨⟨j, x⟩, hp⟩
        dsimp [Sigma.map] at hp
        rw [Sigma.mk.injEq] at hp
        obtain ⟨rfl, hfx⟩ := hp
        exact ⟨⟨x, eq_of_heq hfx⟩, rfl⟩ }
  invFun ℱ :=
    { Mem := fun I ↦ ℱ.MemMap (fun _ : I ↦ PUnit.unit)
      mem_punit := by
        have hid : (fun _ : PUnit.{u + 1} ↦ PUnit.unit) = id := rfl
        rw [hid]
        exact ℱ.memMap_id PUnit.{u + 1}
      mem_of_surjective := fun {I J f} hf hI ↦ by
        have hcomp : (fun _ : I ↦ PUnit.unit) = (fun _ : J ↦ PUnit.unit) ∘ f := rfl
        rw [hcomp] at hI
        exact ℱ.memMap_of_comp_surjective hf hI
      mem_sigma := fun {I J} hI hJ ↦ by
        have hs := ℱ.memMap_sigma (X := J) (Y := fun _ ↦ PUnit.{u + 1})
          (f := fun _ _ ↦ (PUnit.unit : PUnit.{u + 1})) hJ
        let e : (Σ _ : I, PUnit.{u + 1}) ≃ I :=
          { toFun := Sigma.fst, invFun := fun i ↦ ⟨i, PUnit.unit⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
        have he : ℱ.MemMap (e : (Σ _ : I, PUnit.{u + 1}) → I) := ℱ.memMap_of_equiv e
        have hfst : ℱ.MemMap (Sigma.fst : (Σ i, J i) → I) := by
          have hcomp : (Sigma.fst : (Σ i, J i) → I) =
              (e : (Σ _ : I, PUnit.{u + 1}) → I) ∘
                Sigma.map (β₂ := fun _ ↦ PUnit.{u + 1}) id (fun _ _ ↦ PUnit.unit) := rfl
          rw [hcomp]
          exact ℱ.memMap_comp hs he
        have htop : (fun _ : Σ i, J i ↦ PUnit.unit) =
            (fun _ : I ↦ PUnit.unit) ∘ (Sigma.fst : (Σ i, J i) → I) := rfl
        rw [htop]
        exact ℱ.memMap_comp hfst hI }
  left_inv α := by
    ext I
    change (∀ y : PUnit.{u + 1}, α.Mem {i : I // PUnit.unit = y}) ↔ α.Mem I
    let e : {i : I // PUnit.unit = PUnit.unit} ≃ I :=
      { toFun := Subtype.val, invFun := fun i ↦ ⟨i, rfl⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact ⟨fun h ↦ α.mem_of_equiv e (h PUnit.unit), fun hI _ ↦ α.mem_of_equiv e.symm hI⟩
  right_inv ℱ := by
    ext X Y f
    change (∀ y : Y, ℱ.MemMap (fun _ : {x : X // f x = y} ↦ PUnit.unit)) ↔ ℱ.MemMap f
    constructor
    · intro hfib
      have hs := ℱ.memMap_sigma (X := fun y ↦ {x : X // f x = y}) (Y := fun _ ↦ PUnit.{u + 1})
        (f := fun _ _ ↦ (PUnit.unit : PUnit.{u + 1})) hfib
      let g : (Σ _ : Y, PUnit.{u + 1}) → Y := Sigma.fst
      have hg : Function.Surjective g := fun y ↦ ⟨⟨y, PUnit.unit⟩, rfl⟩
      let e : {p : X × (Σ _ : Y, PUnit.{u + 1}) // f p.1 = g p.2} ≃
          Σ y : Y, {x : X // f x = y} :=
        { toFun := fun p ↦ ⟨p.1.2.1, ⟨p.1.1, p.2⟩⟩
          invFun := fun p ↦ ⟨(p.2.1, ⟨p.1, PUnit.unit⟩), p.2.2⟩
          left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      have he : ℱ.MemMap (e : {p : X × (Σ _ : Y, PUnit.{u + 1}) // f p.1 = g p.2} →
          Σ y : Y, {x : X // f x = y}) := ℱ.memMap_of_equiv e
      have hpb : ℱ.MemMap
          (fun p : {p : X × (Σ _ : Y, PUnit.{u + 1}) // f p.1 = g p.2} ↦ p.1.2) := by
        have hcomp :
            (fun p : {p : X × (Σ _ : Y, PUnit.{u + 1}) // f p.1 = g p.2} ↦ p.1.2) =
              Sigma.map (β₂ := fun _ ↦ PUnit.{u + 1}) id (fun _ _ ↦ PUnit.unit) ∘ e := rfl
        rw [hcomp]
        exact ℱ.memMap_comp he hs
      exact ℱ.memMap_of_pullback_surjective hg hpb
    · intro hf y
      have hpb := ℱ.memMap_pullback (g := fun _ : PUnit.{u + 1} ↦ y) hf
      let e : {x : X // f x = y} ≃
          {p : X × PUnit.{u + 1} // f p.1 = (fun _ : PUnit.{u + 1} ↦ y) p.2} :=
        { toFun := fun x ↦ ⟨(x.1, PUnit.unit), x.2⟩, invFun := fun p ↦ ⟨p.1.1, p.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      have he : ℱ.MemMap (e : {x : X // f x = y} →
          {p : X × PUnit.{u + 1} // f p.1 = (fun _ : PUnit.{u + 1} ↦ y) p.2}) :=
        ℱ.memMap_of_equiv e
      have hcomp : (fun _ : {x : X // f x = y} ↦ PUnit.unit) =
          (fun p : {p : X × PUnit.{u + 1} // f p.1 = (fun _ : PUnit.{u + 1} ↦ y) p.2} ↦ p.1.2) ∘
            e := rfl
      rw [hcomp]
      exact ℱ.memMap_comp he hpb

end Ladder

/-! ### Ladder Extrema and Filteredness -/

section Extrema

private theorem isLUB_range_toDual_iff {I P : Type u} [Preorder P] {f : I → P} {u : Pᵒᵈ} :
    IsLUB (Set.range (OrderDual.toDual ∘ f)) u ↔ IsGLB (Set.range f) (OrderDual.ofDual u) :=
  ⟨fun h ↦ ⟨by rintro _ ⟨i, rfl⟩; exact h.1 ⟨i, rfl⟩,
     fun _ hb ↦ h.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩)⟩,
   fun h ↦ ⟨by rintro _ ⟨i, rfl⟩; exact h.1 ⟨i, rfl⟩,
     fun _ hb ↦ h.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩)⟩⟩

private theorem isGLB_range_ofDual_iff {I P : Type u} [Preorder P] {f : I → Pᵒᵈ} {l : P} :
    IsGLB (Set.range (OrderDual.ofDual ∘ f)) l ↔ IsLUB (Set.range f) (OrderDual.toDual l) :=
  ⟨fun h ↦ ⟨by rintro _ ⟨i, rfl⟩; exact h.1 ⟨i, rfl⟩,
     fun _ hb ↦ h.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩)⟩,
   fun h ↦ ⟨by rintro _ ⟨i, rfl⟩; exact h.1 ⟨i, rfl⟩,
     fun _ hb ↦ h.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩)⟩⟩

/-- A preorder `P` has *`α`-joins* (`HasLadderSup α P`) if every `α`-small family `f : I → P`
admits a least upper bound in `P`. -/
def HasLadderSup (α : Ladder.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ {I : Type u}, α.Mem I → ∀ f : I → P, ∃ u : P, IsLUB (Set.range f) u

/-- Unfolding equation for `Order.HasLadderSup`. -/
theorem hasLadderSup_def (α : Ladder.{u}) (P : Type u) [Preorder P] :
    HasLadderSup α P = (∀ {I : Type u}, α.Mem I → ∀ f : I → P, ∃ u : P, IsLUB (Set.range f) u) :=
  rfl

/-- Characterization of `Order.HasLadderSup`. -/
@[simp, grind =]
theorem hasLadderSup_iff {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderSup α P ↔ ∀ {I : Type u}, α.Mem I → ∀ f : I → P, ∃ u : P, IsLUB (Set.range f) u :=
  Iff.rfl

/-- A preorder `P` has *`α`-meets* (`HasLadderInf α P`) if every `α`-small family `f : I → P`
admits a greatest lower bound in `P`. -/
def HasLadderInf (α : Ladder.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ {I : Type u}, α.Mem I → ∀ f : I → P, ∃ l : P, IsGLB (Set.range f) l

/-- Unfolding equation for `Order.HasLadderInf`. -/
theorem hasLadderInf_def (α : Ladder.{u}) (P : Type u) [Preorder P] :
    HasLadderInf α P = (∀ {I : Type u}, α.Mem I → ∀ f : I → P, ∃ l : P, IsGLB (Set.range f) l) :=
  rfl

/-- Characterization of `Order.HasLadderInf`. -/
@[simp, grind =]
theorem hasLadderInf_iff {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderInf α P ↔ ∀ {I : Type u}, α.Mem I → ∀ f : I → P, ∃ l : P, IsGLB (Set.range f) l :=
  Iff.rfl

/-- Downward monotonicity of `HasLadderSup` in the ladder parameter. -/
theorem HasLadderSup.of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] (hαβ : α ≤ β)
    (h : HasLadderSup β P) : HasLadderSup α P := fun hI f ↦ h (hαβ _ hI) f

/-- Downward monotonicity of `HasLadderInf` in the ladder parameter. -/
theorem HasLadderInf.of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] (hαβ : α ≤ β)
    (h : HasLadderInf β P) : HasLadderInf α P := fun hI f ↦ h (hαβ _ hI) f

/-- `Pᵒᵈ` has `α`-joins if and only if `P` has `α`-meets. -/
theorem hasLadderSup_dual_iff {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderSup α Pᵒᵈ ↔ HasLadderInf α P :=
  ⟨fun h _ hI f ↦ let ⟨u, hu⟩ := h hI (OrderDual.toDual ∘ f)
     ⟨OrderDual.ofDual u, isLUB_range_toDual_iff.mp hu⟩,
   fun h _ hI f ↦ let ⟨l, hl⟩ := h hI (OrderDual.ofDual ∘ f)
     ⟨OrderDual.toDual l, isGLB_range_ofDual_iff.mp hl⟩⟩

/-- `Pᵒᵈ` has `α`-meets if and only if `P` has `α`-joins. -/
theorem hasLadderInf_dual_iff {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderInf α Pᵒᵈ ↔ HasLadderSup α P :=
  ⟨fun h _ hI f ↦ let ⟨l, hl⟩ := h hI (OrderDual.toDual ∘ f)
     ⟨OrderDual.ofDual l,
       ⟨by rintro _ ⟨i, rfl⟩; exact hl.1 ⟨i, rfl⟩,
        fun _ hb ↦ hl.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩)⟩⟩,
   fun h _ hI f ↦ let ⟨u, hu⟩ := h hI (OrderDual.ofDual ∘ f)
     ⟨OrderDual.toDual u,
       ⟨by rintro _ ⟨i, rfl⟩; exact hu.1 ⟨i, rfl⟩,
        fun _ hb ↦ hu.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩)⟩⟩⟩

/-- Every preorder has `0`-joins (singleton joins). -/
theorem hasLadderSup_singleton (P : Type u) [Preorder P] : HasLadderSup Ladder.singleton P := by
  intro I hI f
  obtain ⟨⟨i₀⟩, _⟩ := hI
  refine ⟨f i₀, ⟨?_, fun b hb ↦ hb ⟨i₀, rfl⟩⟩⟩
  rintro _ ⟨i, rfl⟩
  rw [Subsingleton.elim i i₀]

/-- Every preorder has `0`-meets (singleton meets). -/
theorem hasLadderInf_singleton (P : Type u) [Preorder P] : HasLadderInf Ladder.singleton P :=
  hasLadderSup_dual_iff.mp (hasLadderSup_singleton Pᵒᵈ)

/-- Every complete lattice has `α`-joins for every ladder `α`. -/
theorem hasLadderSup_of_completeLattice (α : Ladder.{u}) (L : Type u) [CompleteLattice L] :
    HasLadderSup α L := fun _ f ↦ ⟨sSup (Set.range f), isLUB_sSup _⟩

/-- Every complete lattice has `α`-meets for every ladder `α`. -/
theorem hasLadderInf_of_completeLattice (α : Ladder.{u}) (L : Type u) [CompleteLattice L] :
    HasLadderInf α L := fun _ f ↦ ⟨sInf (Set.range f), isGLB_sInf _⟩

section PartialOrderExtrema

variable {P : Type u} [PartialOrder P]

/-- Chosen `α`-join of an `α`-small family in a poset satisfying `HasLadderSup α P`. -/
noncomputable def ladderSup (α : Ladder.{u}) (h : HasLadderSup α P) {I : Type u}
    (hI : α.Mem I) (f : I → P) : P := (h hI f).choose

/-- `ladderSup` is a least upper bound of `Set.range f`. -/
theorem isLUB_ladderSup {α : Ladder.{u}} (h : HasLadderSup α P) {I : Type u} (hI : α.Mem I)
    (f : I → P) : IsLUB (Set.range f) (ladderSup α h hI f) := (h hI f).choose_spec

/-- Every term `f i` lies below `ladderSup α h hI f`. -/
theorem le_ladderSup {α : Ladder.{u}} (h : HasLadderSup α P) {I : Type u} (hI : α.Mem I)
    (f : I → P) (i : I) : f i ≤ ladderSup α h hI f := (isLUB_ladderSup h hI f).1 ⟨i, rfl⟩

/-- `ladderSup α h hI f ≤ b` if and only if every `f i ≤ b`. -/
@[simp]
theorem ladderSup_le_iff {α : Ladder.{u}} (h : HasLadderSup α P) {I : Type u} (hI : α.Mem I)
    {f : I → P} {b : P} : ladderSup α h hI f ≤ b ↔ ∀ i : I, f i ≤ b :=
  ⟨fun hb i ↦ (le_ladderSup h hI f i).trans hb,
    fun hb ↦ (isLUB_ladderSup h hI f).2 (by rintro _ ⟨i, rfl⟩; exact hb i)⟩

/-- Uniqueness of `ladderSup` from any `IsLUB` witness. -/
theorem ladderSup_eq_of_isLUB {α : Ladder.{u}} (h : HasLadderSup α P) {I : Type u} (hI : α.Mem I)
    {f : I → P} {u : P} (hu : IsLUB (Set.range f) u) : ladderSup α h hI f = u :=
  (isLUB_ladderSup h hI f).unique hu

/-- Chosen `α`-meet of an `α`-small family in a poset satisfying `HasLadderInf α P`. -/
noncomputable def ladderInf (α : Ladder.{u}) (h : HasLadderInf α P) {I : Type u}
    (hI : α.Mem I) (f : I → P) : P := (h hI f).choose

/-- `ladderInf` is a greatest lower bound of `Set.range f`. -/
theorem isGLB_ladderInf {α : Ladder.{u}} (h : HasLadderInf α P) {I : Type u} (hI : α.Mem I)
    (f : I → P) : IsGLB (Set.range f) (ladderInf α h hI f) := (h hI f).choose_spec

/-- `ladderInf α h hI f` lies below every term `f i`. -/
theorem ladderInf_le {α : Ladder.{u}} (h : HasLadderInf α P) {I : Type u} (hI : α.Mem I)
    (f : I → P) (i : I) : ladderInf α h hI f ≤ f i := (isGLB_ladderInf h hI f).1 ⟨i, rfl⟩

/-- `b ≤ ladderInf α h hI f` if and only if `b ≤ f i` for every `i`. -/
@[simp]
theorem le_ladderInf_iff {α : Ladder.{u}} (h : HasLadderInf α P) {I : Type u} (hI : α.Mem I)
    {f : I → P} {b : P} : b ≤ ladderInf α h hI f ↔ ∀ i : I, b ≤ f i :=
  ⟨fun hb i ↦ hb.trans (ladderInf_le h hI f i),
    fun hb ↦ (isGLB_ladderInf h hI f).2 (by rintro _ ⟨i, rfl⟩; exact hb i)⟩

/-- Uniqueness of `ladderInf` from any `IsGLB` witness. -/
theorem ladderInf_eq_of_isGLB {α : Ladder.{u}} (h : HasLadderInf α P) {I : Type u} (hI : α.Mem I)
    {f : I → P} {l : P} (hl : IsGLB (Set.range f) l) : ladderInf α h hI f = l :=
  (isGLB_ladderInf h hI f).unique hl

/-- Dual correspondence between `ladderSup` on `Pᵒᵈ` and `ladderInf` on `P`. -/
theorem ladderSup_toDual {α : Ladder.{u}} (h : HasLadderInf α P) {I : Type u} (hI : α.Mem I)
    (f : I → P) :
    OrderDual.ofDual (ladderSup α (hasLadderSup_dual_iff.mpr h) hI (OrderDual.toDual ∘ f)) =
      ladderInf α h hI f :=
  congrArg OrderDual.ofDual (ladderSup_eq_of_isLUB (hasLadderSup_dual_iff.mpr h) hI
    (isLUB_range_toDual_iff.mpr (isGLB_ladderInf h hI f)))

/-- Dual correspondence between `ladderInf` on `Pᵒᵈ` and `ladderSup` on `P`. -/
theorem ladderInf_toDual {α : Ladder.{u}} (h : HasLadderSup α P) {I : Type u} (hI : α.Mem I)
    (f : I → P) :
    OrderDual.ofDual (ladderInf α (hasLadderInf_dual_iff.mpr h) hI (OrderDual.toDual ∘ f)) =
      ladderSup α h hI f := by
  have hu := isLUB_ladderSup h hI f
  have hglb : IsGLB (Set.range (OrderDual.toDual ∘ f))
      (OrderDual.toDual (ladderSup α h hI f)) :=
    ⟨by rintro _ ⟨i, rfl⟩; exact hu.1 ⟨i, rfl⟩,
      fun _ hb ↦ hu.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩)⟩
  exact congrArg OrderDual.ofDual (ladderInf_eq_of_isGLB (hasLadderInf_dual_iff.mpr h) hI hglb)

end PartialOrderExtrema

end Extrema

/-! ### Ladder-Filtered Preorders and Filtered Extrema -/

section Filtered

/-- A preorder `I` is *`α`-filtered* if every `α`-small family `g : J → I` has an upper bound in
`I`. -/
class IsLadderFiltered (α : Ladder.{u}) (I : Type u) [Preorder I] : Prop where
  /-- Every `α`-small family in `I` is bounded above. -/
  bddAbove : ∀ {J : Type u}, α.Mem J → ∀ g : J → I, ∃ u : I, ∀ j : J, g j ≤ u

/-- Unfolding characterization of `Order.IsLadderFiltered`. -/
@[simp, grind =]
theorem isLadderFiltered_iff {α : Ladder.{u}} {I : Type u} [Preorder I] :
    IsLadderFiltered α I ↔ ∀ {J : Type u}, α.Mem J → ∀ g : J → I, ∃ u : I, ∀ j : J, g j ≤ u :=
  ⟨fun h ↦ h.bddAbove, fun h ↦ ⟨h⟩⟩

/-- A subset `S` of a preorder `P` is *`α`-filtered* if every `α`-small family in `S` admits an
upper bound in `S`. -/
def IsLadderFilteredOn (α : Ladder.{u}) {P : Type u} [Preorder P] (S : Set P) : Prop :=
  ∀ {J : Type u}, α.Mem J → ∀ g : J → P, (∀ j : J, g j ∈ S) → ∃ u ∈ S, ∀ j : J, g j ≤ u

/-- Unfolding equation for `Order.IsLadderFilteredOn`. -/
theorem isLadderFilteredOn_def (α : Ladder.{u}) {P : Type u} [Preorder P] (S : Set P) :
    IsLadderFilteredOn α S =
      (∀ {J : Type u}, α.Mem J → ∀ g : J → P, (∀ j : J, g j ∈ S) → ∃ u ∈ S, ∀ j : J, g j ≤ u) :=
  rfl

/-- Characterization of `Order.IsLadderFilteredOn`. -/
@[simp, grind =]
theorem isLadderFilteredOn_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {S : Set P} :
    IsLadderFilteredOn α S ↔
      ∀ {J : Type u}, α.Mem J → ∀ g : J → P, (∀ j : J, g j ∈ S) → ∃ u ∈ S, ∀ j : J, g j ≤ u :=
  Iff.rfl

/-- `↥S` is `α`-filtered as a subtype if and only if `S` is `α`-filtered as a subset. -/
theorem isLadderFiltered_coe_iff {α : Ladder.{u}} {P : Type u} [Preorder P] {S : Set P} :
    IsLadderFiltered α ↥S ↔ IsLadderFilteredOn α S := by
  constructor
  · intro h J hJ g hg
    obtain ⟨⟨u, huS⟩, hu⟩ := h.bddAbove hJ fun j ↦ ⟨g j, hg j⟩
    exact ⟨u, huS, fun j ↦ hu j⟩
  · intro h
    refine ⟨fun {J} hJ g ↦ ?_⟩
    obtain ⟨u, huS, hu⟩ := h hJ (fun j ↦ (g j).1) (fun j ↦ (g j).2)
    exact ⟨⟨u, huS⟩, fun j ↦ hu j⟩

/-- Construct `IsLadderFiltered α ↥S` from `IsLadderFilteredOn α S`. -/
theorem IsLadderFilteredOn.isLadderFiltered {α : Ladder.{u}} {P : Type u} [Preorder P] {S : Set P}
    (hS : IsLadderFilteredOn α S) : IsLadderFiltered α ↥S :=
  isLadderFiltered_coe_iff.mpr hS

/-- Downward monotonicity of `IsLadderFiltered` in the ladder parameter. -/
theorem IsLadderFiltered.of_le {α β : Ladder.{u}} {I : Type u} [Preorder I] (hαβ : α ≤ β)
    (h : IsLadderFiltered β I) : IsLadderFiltered α I := ⟨fun hJ g ↦ h.bddAbove (hαβ _ hJ) g⟩

/-- Downward monotonicity of `IsLadderFilteredOn` in the ladder parameter. -/
theorem IsLadderFilteredOn.of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] {S : Set P}
    (hαβ : α ≤ β) (h : IsLadderFilteredOn β S) : IsLadderFilteredOn α S :=
  fun hJ g hg ↦ h (hαβ _ hJ) g hg

/-- A preorder `P` has *`α`-filtered suprema* (`HasLadderFilteredSup α P`) if every monotone
diagram `f : I →o P` from an `α`-filtered preorder `I` admits a least upper bound in `P`. -/
def HasLadderFilteredSup (α : Ladder.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I → ∀ f : I →o P, ∃ u : P, IsLUB (Set.range f) u

/-- Unfolding equation for `Order.HasLadderFilteredSup`. -/
theorem hasLadderFilteredSup_def (α : Ladder.{u}) (P : Type u) [Preorder P] :
    HasLadderFilteredSup α P =
      (∀ ⦃I : Type u⦄ [Preorder I],
        IsLadderFiltered α I → ∀ f : I →o P, ∃ u : P, IsLUB (Set.range f) u) := rfl

/-- Characterization of `Order.HasLadderFilteredSup`. -/
@[simp, grind =]
theorem hasLadderFilteredSup_iff {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderFilteredSup α P ↔
      ∀ ⦃I : Type u⦄ [Preorder I],
        IsLadderFiltered α I → ∀ f : I →o P, ∃ u : P, IsLUB (Set.range f) u := Iff.rfl

/-- `HasLadderFilteredSup α P` is equivalent to every `α`-filtered subset of `P` admitting a least
upper bound. -/
theorem hasLadderFilteredSup_iff_set {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderFilteredSup α P ↔ ∀ S : Set P, IsLadderFilteredOn α S → ∃ u : P, IsLUB S u := by
  constructor
  · intro h S hS
    obtain ⟨u, hu⟩ := h hS.isLadderFiltered (OrderEmbedding.subtype (· ∈ S)).toOrderHom
    refine ⟨u, ?_⟩
    simpa [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hu
  · intro h I _ hI f
    refine h (Set.range f) fun {J} hJ g hg ↦ ?_
    choose idx hidx using hg
    obtain ⟨k, hk⟩ := hI.bddAbove hJ idx
    exact ⟨f k, ⟨k, rfl⟩, fun j ↦ (hidx j).symm.le.trans (f.monotone (hk j))⟩

/-- A preorder `P` has *`α`-filtered infima* if `Pᵒᵈ` has `α`-filtered suprema. -/
def HasLadderFilteredInf (α : Ladder.{u}) (P : Type u) [Preorder P] : Prop :=
  HasLadderFilteredSup α Pᵒᵈ

/-- Unfolding equation for `Order.HasLadderFilteredInf`. -/
theorem hasLadderFilteredInf_def (α : Ladder.{u}) (P : Type u) [Preorder P] :
    HasLadderFilteredInf α P = HasLadderFilteredSup α Pᵒᵈ := rfl

/-- Explicit characterization of `Order.HasLadderFilteredInf`. -/
@[simp, grind =]
theorem hasLadderFilteredInf_iff {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderFilteredInf α P ↔
      ∀ ⦃I : Type u⦄ [Preorder I],
        IsLadderFiltered α Iᵒᵈ → ∀ f : I →o P, ∃ l : P, IsGLB (Set.range f) l := by
  constructor
  · intro h I _ hI f
    obtain ⟨u, hu⟩ := h hI f.dual
    refine ⟨OrderDual.ofDual u, ⟨by rintro _ ⟨i, rfl⟩; exact hu.1 ⟨OrderDual.toDual i, rfl⟩,
      fun _ hb ↦ hu.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨OrderDual.ofDual i, rfl⟩)⟩⟩
  · intro h I _ hI f
    have hI' : IsLadderFiltered α (Iᵒᵈ)ᵒᵈ :=
      ⟨fun hJ g ↦ let ⟨v, hv⟩ := hI.bddAbove hJ (OrderDual.ofDual ∘ OrderDual.ofDual ∘ g)
        ⟨OrderDual.toDual (OrderDual.toDual v), hv⟩⟩
    let f' : Iᵒᵈ →o P :=
      ⟨OrderDual.ofDual ∘ f ∘ OrderDual.ofDual, fun _ _ hxy ↦ f.monotone hxy⟩
    obtain ⟨l, hl⟩ := h hI' f'
    refine ⟨OrderDual.toDual l, ⟨by rintro _ ⟨i, rfl⟩; exact hl.1 ⟨OrderDual.toDual i, rfl⟩,
      fun _ hb ↦ hl.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨OrderDual.ofDual i, rfl⟩)⟩⟩

/-- Set characterization of `Order.HasLadderFilteredInf`. -/
theorem hasLadderFilteredInf_iff_set {α : Ladder.{u}} {P : Type u} [Preorder P] :
    HasLadderFilteredInf α P ↔
      ∀ S : Set P, IsLadderFilteredOn α (OrderDual.ofDual ⁻¹' S) → ∃ l : P, IsGLB S l := by
  rw [hasLadderFilteredInf_def, hasLadderFilteredSup_iff_set]
  constructor
  · intro h S hS
    obtain ⟨u, hu⟩ := h (OrderDual.ofDual ⁻¹' S) hS
    exact ⟨OrderDual.ofDual u, hu⟩
  · intro h S hS
    have hS' : IsLadderFilteredOn α (OrderDual.ofDual ⁻¹' (OrderDual.toDual ⁻¹' S)) := by
      intro J hJ g hg
      obtain ⟨u, hu, hgu⟩ := hS hJ (OrderDual.ofDual ∘ OrderDual.ofDual ∘ g) hg
      exact ⟨OrderDual.toDual (OrderDual.toDual u), hu, hgu⟩
    obtain ⟨l, hl⟩ := h (OrderDual.toDual ⁻¹' S) hS'
    exact ⟨OrderDual.toDual l, hl.dual⟩

/-- Upward monotonicity of `HasLadderFilteredSup` in the ladder parameter: if `α ≤ β`, then
`HasLadderFilteredSup α P` implies `HasLadderFilteredSup β P`. -/
theorem HasLadderFilteredSup.of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] (hαβ : α ≤ β)
    (h : HasLadderFilteredSup α P) : HasLadderFilteredSup β P :=
  fun _ _ hI f ↦ h (hI.of_le hαβ) f

/-- Upward monotonicity of `HasLadderFilteredInf` in the ladder parameter. -/
theorem HasLadderFilteredInf.of_le {α β : Ladder.{u}} {P : Type u} [Preorder P] (hαβ : α ≤ β)
    (h : HasLadderFilteredInf α P) : HasLadderFilteredInf β P :=
  HasLadderFilteredSup.of_le hαβ h

section PartialOrderFiltered

variable {P : Type u} [PartialOrder P]

/-- Chosen `α`-filtered supremum of a monotone diagram from an `α`-filtered preorder. -/
noncomputable def ladderFilteredSup (α : Ladder.{u}) (h : HasLadderFilteredSup α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α I) (f : I →o P) : P :=
  (h hI f).choose

/-- `ladderFilteredSup` is a least upper bound of `Set.range f`. -/
theorem isLUB_ladderFilteredSup {α : Ladder.{u}} (h : HasLadderFilteredSup α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α I) (f : I →o P) :
    IsLUB (Set.range f) (ladderFilteredSup α h hI f) := (h hI f).choose_spec

/-- Every term `f i` lies below `ladderFilteredSup α h hI f`. -/
theorem le_ladderFilteredSup {α : Ladder.{u}} (h : HasLadderFilteredSup α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α I) (f : I →o P) (i : I) :
    f i ≤ ladderFilteredSup α h hI f := (isLUB_ladderFilteredSup h hI f).1 ⟨i, rfl⟩

/-- `ladderFilteredSup α h hI f ≤ b` if and only if `∀ i, f i ≤ b`. -/
@[simp]
theorem ladderFilteredSup_le_iff {α : Ladder.{u}} (h : HasLadderFilteredSup α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α I) {f : I →o P} {b : P} :
    ladderFilteredSup α h hI f ≤ b ↔ ∀ i : I, f i ≤ b :=
  ⟨fun hb i ↦ (le_ladderFilteredSup h hI f i).trans hb,
    fun hb ↦ (isLUB_ladderFilteredSup h hI f).2 (by rintro _ ⟨i, rfl⟩; exact hb i)⟩

/-- Uniqueness of `ladderFilteredSup` from any `IsLUB` witness. -/
theorem ladderFilteredSup_eq_of_isLUB {α : Ladder.{u}} (h : HasLadderFilteredSup α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α I) {f : I →o P} {u : P}
    (hu : IsLUB (Set.range f) u) : ladderFilteredSup α h hI f = u :=
  (isLUB_ladderFilteredSup h hI f).unique hu

/-- Chosen `α`-filtered infimum of a monotone diagram from an `α`-cofiltered preorder. -/
noncomputable def ladderFilteredInf (α : Ladder.{u}) (h : HasLadderFilteredInf α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α Iᵒᵈ) (f : I →o P) : P :=
  (hasLadderFilteredInf_iff.mp h hI f).choose

/-- `ladderFilteredInf` is a greatest lower bound of `Set.range f`. -/
theorem isGLB_ladderFilteredInf {α : Ladder.{u}} (h : HasLadderFilteredInf α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α Iᵒᵈ) (f : I →o P) :
    IsGLB (Set.range f) (ladderFilteredInf α h hI f) :=
  (hasLadderFilteredInf_iff.mp h hI f).choose_spec

/-- `ladderFilteredInf` lies below every term `f i`. -/
theorem ladderFilteredInf_le {α : Ladder.{u}} (h : HasLadderFilteredInf α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α Iᵒᵈ) (f : I →o P) (i : I) :
    ladderFilteredInf α h hI f ≤ f i := (isGLB_ladderFilteredInf h hI f).1 ⟨i, rfl⟩

/-- `b ≤ ladderFilteredInf α h hI f` if and only if `∀ i, b ≤ f i`. -/
@[simp]
theorem le_ladderFilteredInf_iff {α : Ladder.{u}} (h : HasLadderFilteredInf α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α Iᵒᵈ) {f : I →o P} {b : P} :
    b ≤ ladderFilteredInf α h hI f ↔ ∀ i : I, b ≤ f i :=
  ⟨fun hb i ↦ hb.trans (ladderFilteredInf_le h hI f i),
    fun hb ↦ (isGLB_ladderFilteredInf h hI f).2 (by rintro _ ⟨i, rfl⟩; exact hb i)⟩

/-- Uniqueness of `ladderFilteredInf` from any `IsGLB` witness. -/
theorem ladderFilteredInf_eq_of_isGLB {α : Ladder.{u}} (h : HasLadderFilteredInf α P)
    {I : Type u} [Preorder I] (hI : IsLadderFiltered α Iᵒᵈ) {f : I →o P} {l : P}
    (hl : IsGLB (Set.range f) l) : ladderFilteredInf α h hI f = l :=
  (isGLB_ladderFilteredInf h hI f).unique hl

end PartialOrderFiltered

end Filtered

/-! ### Preservation Predicates -/

section Preservation

/-- A map `f : P → Q` *preserves `α`-joins* if it sends every existing `α`-join in `P` to a least
upper bound in `Q`. -/
def PreservesLadderSup (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) : Prop :=
  ∀ ⦃I : Type u⦄, α.Mem I → ∀ (g : I → P) (u : P),
    IsLUB (Set.range g) u → IsLUB (f '' Set.range g) (f u)

/-- Unfolding equation for `Order.PreservesLadderSup`. -/
theorem preservesLadderSup_def (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) :
    PreservesLadderSup α f =
      (∀ ⦃I : Type u⦄, α.Mem I → ∀ (g : I → P) (u : P),
        IsLUB (Set.range g) u → IsLUB (f '' Set.range g) (f u)) := rfl

/-- Characterization of `Order.PreservesLadderSup`. -/
@[simp, grind =]
theorem preservesLadderSup_iff {α : Ladder.{u}} {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} :
    PreservesLadderSup α f ↔
      ∀ ⦃I : Type u⦄, α.Mem I → ∀ (g : I → P) (u : P),
        IsLUB (Set.range g) u → IsLUB (f '' Set.range g) (f u) := Iff.rfl

/-- A map `f : P → Q` *preserves `α`-meets* if it sends every existing `α`-meet in `P` to a
greatest lower bound in `Q`. -/
def PreservesLadderInf (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) : Prop :=
  ∀ ⦃I : Type u⦄, α.Mem I → ∀ (g : I → P) (l : P),
    IsGLB (Set.range g) l → IsGLB (f '' Set.range g) (f l)

/-- Unfolding equation for `Order.PreservesLadderInf`. -/
theorem preservesLadderInf_def (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) :
    PreservesLadderInf α f =
      (∀ ⦃I : Type u⦄, α.Mem I → ∀ (g : I → P) (l : P),
        IsGLB (Set.range g) l → IsGLB (f '' Set.range g) (f l)) := rfl

/-- Characterization of `Order.PreservesLadderInf`. -/
@[simp, grind =]
theorem preservesLadderInf_iff {α : Ladder.{u}} {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} :
    PreservesLadderInf α f ↔
      ∀ ⦃I : Type u⦄, α.Mem I → ∀ (g : I → P) (l : P),
        IsGLB (Set.range g) l → IsGLB (f '' Set.range g) (f l) := Iff.rfl

/-- A map `f : P → Q` *preserves `α`-filtered suprema* if it sends every existing `α`-filtered
supremum in `P` to a least upper bound in `Q`. -/
def PreservesLadderFilteredSup (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) : Prop :=
  ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I → ∀ (g : I →o P) (u : P),
    IsLUB (Set.range g) u → IsLUB (f '' Set.range g) (f u)

/-- Unfolding equation for `Order.PreservesLadderFilteredSup`. -/
theorem preservesLadderFilteredSup_def (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) :
    PreservesLadderFilteredSup α f =
      (∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I → ∀ (g : I →o P) (u : P),
        IsLUB (Set.range g) u → IsLUB (f '' Set.range g) (f u)) := rfl

/-- Characterization of `Order.PreservesLadderFilteredSup`. -/
@[simp, grind =]
theorem preservesLadderFilteredSup_iff {α : Ladder.{u}} {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} :
    PreservesLadderFilteredSup α f ↔
      ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α I → ∀ (g : I →o P) (u : P),
        IsLUB (Set.range g) u → IsLUB (f '' Set.range g) (f u) := Iff.rfl

/-- Any map preserving `α`-filtered suprema is monotone. -/
theorem PreservesLadderFilteredSup.monotone {α : Ladder.{u}} {P Q : Type u} [Preorder P]
    [Preorder Q] {f : P → Q} (hf : PreservesLadderFilteredSup α f) : Monotone f := by
  intro a b hab
  let I := ULift.{u} Bool
  have hI : IsLadderFiltered α I := ⟨fun _ _ ↦ ⟨⟨true⟩, fun _ ↦ Bool.le_true _⟩⟩
  let g : I →o P :=
    { toFun := fun x ↦ if x.down then b else a
      monotone' := fun ⟨x⟩ ⟨y⟩ hxy ↦ by
        cases x <;> cases y <;> simp only [↓reduceIte]
        · exact le_rfl
        · exact hab
        · exfalso
          exact absurd (ULift.down_le.mpr hxy) (by decide)
        · exact le_rfl }
  have hlub : IsLUB (Set.range g) b := by
    refine ⟨?_, fun c hc ↦ hc ⟨⟨true⟩, rfl⟩⟩
    rintro _ ⟨⟨x⟩, rfl⟩
    cases x
    · exact hab
    · exact le_rfl
  exact (hf hI g b hlub).1 ⟨a, ⟨⟨false⟩, rfl⟩, rfl⟩

/-- A map `f : P → Q` *preserves `α`-filtered infima* if its dual preserves `α`-filtered
suprema. -/
def PreservesLadderFilteredInf (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) : Prop :=
  PreservesLadderFilteredSup α (OrderDual.toDual ∘ f ∘ OrderDual.ofDual)

/-- Unfolding equation for `Order.PreservesLadderFilteredInf`. -/
theorem preservesLadderFilteredInf_def (α : Ladder.{u}) {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P → Q) :
    PreservesLadderFilteredInf α f =
      PreservesLadderFilteredSup α (OrderDual.toDual ∘ f ∘ OrderDual.ofDual) := rfl

/-- Explicit characterization of `Order.PreservesLadderFilteredInf`. -/
@[simp, grind =]
theorem preservesLadderFilteredInf_iff {α : Ladder.{u}} {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} :
    PreservesLadderFilteredInf α f ↔
      ∀ ⦃I : Type u⦄ [Preorder I], IsLadderFiltered α Iᵒᵈ → ∀ (g : I →o P) (l : P),
        IsGLB (Set.range g) l → IsGLB (f '' Set.range g) (f l) := by
  constructor
  · intro hf I _ hI g l hl
    have hl' : IsLUB (Set.range g.dual) (OrderDual.toDual l) :=
      ⟨by rintro _ ⟨i, rfl⟩; exact hl.1 ⟨OrderDual.ofDual i, rfl⟩,
        fun _ hb ↦ hl.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨OrderDual.toDual i, rfl⟩)⟩
    have hlub := hf hI g.dual (OrderDual.toDual l) hl'
    refine ⟨?_, fun _ hb ↦ hlub.2 ?_⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hlub.1 ⟨OrderDual.toDual (g i), ⟨OrderDual.toDual i, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hb ⟨g (OrderDual.ofDual i), ⟨OrderDual.ofDual i, rfl⟩, rfl⟩
  · intro hf I _ hI g u hu
    have hI' : IsLadderFiltered α (Iᵒᵈ)ᵒᵈ :=
      ⟨fun hJ k ↦ let ⟨v, hv⟩ := hI.bddAbove hJ (OrderDual.ofDual ∘ OrderDual.ofDual ∘ k)
        ⟨OrderDual.toDual (OrderDual.toDual v), hv⟩⟩
    let g' : Iᵒᵈ →o P := ⟨OrderDual.ofDual ∘ g ∘ OrderDual.ofDual, fun _ _ hxy ↦ g.monotone hxy⟩
    have hglb' : IsGLB (Set.range g') (OrderDual.ofDual u) :=
      ⟨by rintro _ ⟨i, rfl⟩; exact hu.1 ⟨OrderDual.ofDual i, rfl⟩,
        fun _ hb ↦ hu.2 (by rintro _ ⟨i, rfl⟩; exact hb ⟨OrderDual.toDual i, rfl⟩)⟩
    have hglb := hf hI' g' (OrderDual.ofDual u) hglb'
    refine ⟨?_, fun _ hb ↦ hglb.2 ?_⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hglb.1 ⟨OrderDual.ofDual (g i), ⟨OrderDual.toDual i, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hb ⟨g (OrderDual.ofDual i), ⟨OrderDual.ofDual i, rfl⟩, rfl⟩

end Preservation

end Order
