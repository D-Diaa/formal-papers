module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Northcott

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Order.Northcott.Prod

/-!
# Closure Properties and Canonical Instances for Northcott Functions

A function `f : α → β` into a type equipped with `≤` satisfies Mathlib's `Northcott` property when
every sublevel set `{a : α | f a ≤ b}` is finite. Extending `Mathlib.Order.Northcott` and
`TauCeti.Order.Northcott.Prod`, this module establishes structural closure rules, comparison
principles, fiber and order-interval finiteness bridges, lattice and additive operations (both in
canonically ordered monoids and in ordered additive groups), finite-product sums, canonical
arithmetic instances, and non-vacuity witnesses on infinite carriers.

## Main declarations

- `PaperLib.Northcott.of_finite`: any function on a finite domain is Northcott.
- `PaperLib.Northcott.finite_preimage_of_bddAbove`, `PaperLib.Northcott.finite_setOf_mem_Icc`,
  `PaperLib.Northcott.finite_setOf_lt`, `PaperLib.Northcott.finite_preimage_Iio`,
  `PaperLib.Northcott.finite_preimage_Icc`, `PaperLib.Northcott.finite_preimage_Ioc`,
  `PaperLib.Northcott.finite_preimage_Ico`, `PaperLib.Northcott.finite_preimage_Ioo`: finiteness
  of preimages of bounded-above sets and all standard order intervals under a Northcott function.
- `PaperLib.Northcott.comp_injective`: precomposing a Northcott function with an injective map
  preserves the Northcott property.
- `PaperLib.Northcott.instSubtype`: restricting a Northcott function to a subtype preserves the
  Northcott property.
- `PaperLib.Northcott.comp_equiv_iff`: precomposing with an equivalence `γ ≃ α` preserves and
  reflects the Northcott property.
- `PaperLib.Northcott.comp_orderIso_iff`: postcomposing with an order isomorphism `β ≃o δ`
  preserves and reflects the Northcott property.
- `PaperLib.Northcott.instSumElim`, `PaperLib.Northcott.sumElim_iff`: `Sum.elim f g` is
  Northcott if and only if both `f` and `g` are Northcott.
- `PaperLib.Northcott.finite_fiber`: every fiber `f ⁻¹' {b}` of a Northcott function into a
  preorder is finite.
- `PaperLib.Northcott.tendstoCofinite`: every Northcott function into a preorder belongs to
  `Filter.TendstoCofinite`.
- `PaperLib.Northcott.of_le_cofinite`, `PaperLib.Northcott.of_le`: upward comparison (cofinitely
  or pointwise) in a preorder preserves the Northcott property.
- `PaperLib.Northcott.const_iff`, `PaperLib.Northcott.not_const_of_infinite`: characterization of
  Northcott constant functions by domain finiteness, and failure on infinite domains.
- `PaperLib.Northcott.instIdOfLocallyFiniteOrderBot`: the identity on a preorder with
  `LocallyFiniteOrderBot` is Northcott.
- `PaperLib.Northcott.sup_left`, `PaperLib.Northcott.sup_right`: pointwise supremum in a
  join-semilattice is Northcott whenever either summand is Northcott.
- `PaperLib.Northcott.inf`, `PaperLib.Northcott.not_inf_nat_prod`: pointwise infimum of Northcott
  functions into a linear order is Northcott, and sharpness witness on `ℕ → ℕ × ℕ` showing
  `[LinearOrder β]` cannot be weakened to `[Lattice β]`.
- `PaperLib.Northcott.add_left_of_canonicallyOrdered`,
  `PaperLib.Northcott.add_right_of_canonicallyOrdered`,
  `PaperLib.Northcott.pi_sum_of_canonicallyOrdered`: pointwise sums and coordinatewise
  finite-product sums in canonically ordered additive structures.
- `PaperLib.Northcott.add_of_bddBelow_right`, `PaperLib.Northcott.add_of_bddBelow_left`,
  `PaperLib.Northcott.add_const_iff`, `PaperLib.Northcott.const_add_iff`,
  `PaperLib.Northcott.add`: additive closure under bounded-below perturbations, constant
  translations, and sums of Northcott functions.
- `PaperLib.Northcott.pi_sum`: coordinatewise finite sums `v ↦ ∑ i, f i (v i)` on `∀ i, α i`
  into a linearly ordered additive commutative group are Northcott when each `f i` is Northcott.
- `PaperLib.Northcott.natCast_real`, `PaperLib.Northcott.intNatAbs`, `PaperLib.Northcott.intAbs`:
  canonical Northcott instances for `(Nat.cast : ℕ → ℝ)`, `Int.natAbs`, and `z ↦ |z|` on `ℤ`.
- `PaperLib.Northcott.exists_northcott_int`, `PaperLib.Northcott.exists_not_northcott_int`:
  positive and negative witnesses for `Northcott` on `ℤ → ℤ`.
-/

public section

namespace PaperLib.Northcott

section LE

variable {α β γ δ : Type*}

/-- Every function out of a finite domain satisfies the Northcott property. -/
@[scoped instance]
theorem of_finite [Finite α] [LE β] (f : α → β) : Northcott f where
  finite_le _ := Set.toFinite _

/-- Preimages of bounded-above sets under a Northcott function are finite. -/
theorem finite_preimage_of_bddAbove [LE β] (f : α → β) [Northcott f] {s : Set β}
    (hs : BddAbove s) : (f ⁻¹' s).Finite := by
  obtain ⟨b, hb⟩ := hs
  exact (_root_.Northcott.finite_le (h := f) b).subset fun _ hx ↦ hb hx

/-- Every order-interval slice `{x | a ≤ f x ∧ f x ≤ b}` of a Northcott function `f` is finite. -/
theorem finite_setOf_mem_Icc [LE β] (f : α → β) [Northcott f] (a b : β) :
    {x : α | a ≤ f x ∧ f x ≤ b}.Finite :=
  (_root_.Northcott.finite_le (h := f) b).subset fun _ hx ↦ hx.2

/-- Precomposing a Northcott function with an injective map preserves the Northcott property. -/
theorem comp_injective [LE β] {f : α → β} [Northcott f] {e : γ → α}
    (he : Function.Injective e) : Northcott (f ∘ e) where
  finite_le b := (_root_.Northcott.finite_le (h := f) b).preimage he.injOn

/-- Restricting a Northcott function to any subtype of its domain preserves the Northcott
property. -/
scoped instance instSubtype [LE β] (f : α → β) [Northcott f] (p : α → Prop) :
    Northcott (fun x : Subtype p ↦ f x.1) :=
  comp_injective Subtype.val_injective

/-- Precomposing with an equivalence preserves and reflects the Northcott property. -/
theorem comp_equiv_iff [LE β] (f : α → β) (e : γ ≃ α) :
    Northcott (f ∘ e) ↔ Northcott f where
  mp _ := by
    have heq : f = (f ∘ e) ∘ e.symm := by
      ext a
      simp
    rw [heq]
    exact comp_injective e.symm.injective
  mpr _ := comp_injective e.injective

/-- Postcomposing with an order isomorphism preserves and reflects the Northcott property. -/
theorem comp_orderIso_iff [LE β] [LE δ] (f : α → β) (e : β ≃o δ) :
    Northcott (e ∘ f) ↔ Northcott f where
  mp _ :=
    ⟨fun b ↦ (_root_.Northcott.finite_le (h := e ∘ f) (e b)).subset fun a (ha : f a ≤ b) ↦
      e.map_rel_iff.mpr ha⟩
  mpr _ :=
    ⟨fun d ↦ (_root_.Northcott.finite_le (h := f) (e.symm d)).subset fun a (ha : e (f a) ≤ d) ↦ by
      have hd : e (f a) ≤ e (e.symm d) := by simpa using ha
      exact e.map_rel_iff.mp hd⟩

/-- Eliminating out of a disjoint union `α ⊕ γ` by two Northcott functions produces a Northcott
function. -/
scoped instance instSumElim [LE β] (f : α → β) (g : γ → β) [Northcott f] [Northcott g] :
    Northcott (Sum.elim f g) where
  finite_le b := by
    refine (((_root_.Northcott.finite_le (h := f) b).image Sum.inl).union
      ((_root_.Northcott.finite_le (h := g) b).image Sum.inr)).subset ?_
    rintro (a | c) h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨c, h, rfl⟩

/-- A disjoint-union elimination `Sum.elim f g` is Northcott if and only if both `f` and `g` are
Northcott. -/
theorem sumElim_iff [LE β] {f : α → β} {g : γ → β} :
    Northcott (Sum.elim f g) ↔ Northcott f ∧ Northcott g where
  mp _ :=
    ⟨comp_injective (f := Sum.elim f g) Sum.inl_injective,
      comp_injective (f := Sum.elim f g) Sum.inr_injective⟩
  mpr := fun ⟨_, _⟩ ↦ instSumElim f g

end LE

section Preorder

variable {α β : Type*}

/-- Every strict sublevel set `{x | f x < b}` of a Northcott function into a preorder is finite. -/
theorem finite_setOf_lt [Preorder β] (f : α → β) [Northcott f] (b : β) :
    {x : α | f x < b}.Finite :=
  (_root_.Northcott.finite_le (h := f) b).subset fun _ hx ↦ hx.le

/-- Preimages of open initial rays `Set.Iio b` under a Northcott function into a preorder are
finite. -/
theorem finite_preimage_Iio [Preorder β] (f : α → β) [Northcott f] (b : β) :
    (f ⁻¹' Set.Iio b).Finite :=
  finite_setOf_lt f b

/-- Preimages of closed intervals `Set.Icc a b` under a Northcott function into a preorder are
finite. -/
theorem finite_preimage_Icc [Preorder β] (f : α → β) [Northcott f] (a b : β) :
    (f ⁻¹' Set.Icc a b).Finite :=
  finite_setOf_mem_Icc f a b

/-- Preimages of half-open intervals `Set.Ioc a b` under a Northcott function into a preorder are
finite. -/
theorem finite_preimage_Ioc [Preorder β] (f : α → β) [Northcott f] (a b : β) :
    (f ⁻¹' Set.Ioc a b).Finite :=
  (_root_.Northcott.finite_le (h := f) b).subset fun _ hx ↦ hx.2

/-- Preimages of half-open intervals `Set.Ico a b` under a Northcott function into a preorder are
finite. -/
theorem finite_preimage_Ico [Preorder β] (f : α → β) [Northcott f] (a b : β) :
    (f ⁻¹' Set.Ico a b).Finite :=
  (finite_setOf_lt f b).subset fun _ hx ↦ hx.2

/-- Preimages of open intervals `Set.Ioo a b` under a Northcott function into a preorder are
finite. -/
theorem finite_preimage_Ioo [Preorder β] (f : α → β) [Northcott f] (a b : β) :
    (f ⁻¹' Set.Ioo a b).Finite :=
  (finite_setOf_lt f b).subset fun _ hx ↦ hx.2

/-- Every fiber `f ⁻¹' {b}` of a Northcott function into a preorder is finite. -/
theorem finite_fiber [Preorder β] (f : α → β) [Northcott f] (b : β) :
    (f ⁻¹' {b}).Finite :=
  (_root_.Northcott.finite_le (h := f) b).subset fun _ hx ↦ le_of_eq hx

/-- Every Northcott function into a preorder has finite fibers and therefore tends to the cofinite
filter along the cofinite filter. -/
@[scoped instance]
theorem tendstoCofinite [Preorder β] (f : α → β) [Northcott f] :
    Filter.TendstoCofinite f :=
  (Filter.tendstoCofinite_iff_finite_preimage_singleton f).mpr (finite_fiber f)

/-- If `f` is Northcott into a preorder and `f a ≤ g a` holds outside a finite set, then `g` is
also Northcott. -/
theorem of_le_cofinite [Preorder β] {f g : α → β} [Northcott f]
    (hfg : f ≤ᶠ[Filter.cofinite] g) : Northcott g where
  finite_le b := by
    have hex : {a : α | ¬ f a ≤ g a}.Finite := Filter.mem_cofinite.mp hfg
    refine ((_root_.Northcott.finite_le (h := f) b).union hex).subset fun a (ha : g a ≤ b) ↦ ?_
    by_cases h : f a ≤ g a
    · exact Or.inl (h.trans ha)
    · exact Or.inr h

/-- If `f` is Northcott into a preorder and `f ≤ g` pointwise, then `g` is also Northcott. -/
theorem of_le [Preorder β] {f g : α → β} [Northcott f] (hfg : f ≤ g) : Northcott g :=
  of_le_cofinite (Filter.Eventually.of_forall hfg)

/-- A constant function into a preorder is Northcott if and only if its domain is finite. -/
theorem const_iff [Preorder β] {b : β} :
    Northcott (Function.const α b) ↔ Finite α where
  mp _ :=
    Set.finite_univ_iff.mp
      ((_root_.Northcott.finite_le (h := Function.const α b) b).subset fun _ _ ↦ le_rfl)
  mpr _ := of_finite (Function.const α b)

/-- A constant function from an infinite domain into a preorder is never Northcott. -/
theorem not_const_of_infinite [Infinite α] [Preorder β] (b : β) :
    ¬ Northcott (Function.const α b) := fun _ ↦
  Set.infinite_univ
    ((_root_.Northcott.finite_le (h := Function.const α b) b).subset fun _ _ ↦ le_rfl)

/-- On any preorder whose principal initial segments `Set.Iic b` are finite, the identity map is
Northcott. -/
scoped instance instIdOfLocallyFiniteOrderBot [Preorder α] [LocallyFiniteOrderBot α] :
    Northcott (id : α → α) where
  finite_le := Set.finite_Iic

end Preorder

section SemilatticeSup

variable {α β : Type*} [SemilatticeSup β]

/-- In a join-semilattice, the pointwise supremum `a ↦ f a ⊔ g a` is Northcott whenever `f` is
Northcott. -/
theorem sup_left (f g : α → β) [Northcott f] :
    Northcott (fun a ↦ f a ⊔ g a) :=
  of_le fun _ ↦ le_sup_left

/-- In a join-semilattice, the pointwise supremum `a ↦ f a ⊔ g a` is Northcott whenever `g` is
Northcott. -/
theorem sup_right (f g : α → β) [Northcott g] :
    Northcott (fun a ↦ f a ⊔ g a) :=
  of_le fun _ ↦ le_sup_right

end SemilatticeSup

section LinearOrder

variable {α β : Type*}

/-- Into a linear order, the pointwise infimum `a ↦ f a ⊓ g a` of two Northcott functions is
Northcott. -/
theorem inf [LinearOrder β] (f g : α → β) [Northcott f] [Northcott g] :
    Northcott (fun a ↦ f a ⊓ g a) where
  finite_le b :=
    ((_root_.Northcott.finite_le (h := f) b).union
      (_root_.Northcott.finite_le (h := g) b)).subset fun _ ha ↦ inf_le_iff.mp ha

/-- Sharpness of `[LinearOrder β]` in `PaperLib.Northcott.inf`: into the componentwise lattice
`ℕ × ℕ`, the coordinate inclusions `n ↦ (n, 0)` and `n ↦ (0, n)` are both Northcott, yet their
pointwise infimum is identically `(0, 0)` and therefore not Northcott. -/
theorem not_inf_nat_prod :
    Northcott (fun n : ℕ ↦ (n, (0 : ℕ))) ∧
      Northcott (fun n : ℕ ↦ ((0 : ℕ), n)) ∧
      ¬ Northcott (fun n : ℕ ↦ (n, (0 : ℕ)) ⊓ ((0 : ℕ), n)) := by
  refine ⟨⟨fun b ↦ (Set.finite_Iic b.1).subset fun _ hn ↦ hn.1⟩,
    ⟨fun b ↦ (Set.finite_Iic b.2).subset fun _ hn ↦ hn.2⟩, ?_⟩
  have heq : (fun n : ℕ ↦ (n, (0 : ℕ)) ⊓ ((0 : ℕ), n)) = Function.const ℕ (0, 0) := by
    ext n <;> simp
  rw [heq]
  exact not_const_of_infinite (0, 0)

end LinearOrder

section CanonicallyOrderedAdd

/-- In a canonically ordered additive preorder, `a ↦ f a + g a` is Northcott whenever `f` is
Northcott. -/
theorem add_left_of_canonicallyOrdered {α β : Type*} [Add β] [Preorder β]
    [CanonicallyOrderedAdd β] (f g : α → β) [Northcott f] :
    Northcott (fun a ↦ f a + g a) :=
  of_le fun _ ↦ le_self_add

/-- In a canonically ordered additive preorder, `a ↦ f a + g a` is Northcott whenever `g` is
Northcott. -/
theorem add_right_of_canonicallyOrdered {α β : Type*} [Add β] [Preorder β]
    [CanonicallyOrderedAdd β] (f g : α → β) [Northcott g] :
    Northcott (fun a ↦ f a + g a) :=
  of_le fun _ ↦ le_add_self

/-- Coordinatewise finite sum `v ↦ ∑ i, f i (v i)` on a finite product `∀ i, α i` into a canonically
ordered commutative additive monoid is Northcott whenever each coordinate function `f i` is
Northcott. -/
theorem pi_sum_of_canonicallyOrdered {ι : Type*} [Fintype ι] {α : ι → Type*} {β : Type*}
    [AddCommMonoid β] [Preorder β] [CanonicallyOrderedAdd β]
    (f : ∀ i, α i → β) [∀ i, Northcott (f i)] :
    Northcott (fun v : ∀ i, α i ↦ ∑ i, f i (v i)) where
  finite_le b :=
    (Set.Finite.pi' fun j ↦ _root_.Northcott.finite_le (h := f j) b).subset fun _ hv j ↦
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans hv

end CanonicallyOrderedAdd

section OrderedAddCommGroup

variable {α β : Type*} [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]

/-- Adding a function `g` whose range is bounded below to a Northcott function `f` into an ordered
additive commutative group preserves the Northcott property. -/
theorem add_of_bddBelow_right {f g : α → β} [Northcott f] (hg : BddBelow (Set.range g)) :
    Northcott (fun a ↦ f a + g a) where
  finite_le b := by
    obtain ⟨c, hc⟩ := hg
    refine (_root_.Northcott.finite_le (h := f) (b - c)).subset fun a (ha : f a + g a ≤ b) ↦ ?_
    exact le_sub_iff_add_le.mpr ((add_le_add_right (hc ⟨a, rfl⟩) (f a)).trans ha)

/-- Adding a Northcott function `g` to a function `f` whose range is bounded below into an ordered
additive commutative group preserves the Northcott property. -/
theorem add_of_bddBelow_left {f g : α → β} [Northcott g] (hf : BddBelow (Set.range f)) :
    Northcott (fun a ↦ f a + g a) := by
  simpa only [add_comm] using add_of_bddBelow_right (f := g) (g := f) hf

/-- Adding a constant on the right into an ordered additive commutative group preserves and reflects
the Northcott property. -/
theorem add_const_iff {f : α → β} {c : β} :
    Northcott (fun a ↦ f a + c) ↔ Northcott f where
  mp _ := by
    have hb : BddBelow (Set.range fun _ : α ↦ -c) := ⟨-c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    simpa using add_of_bddBelow_right (f := fun a ↦ f a + c) hb
  mpr _ :=
    add_of_bddBelow_right ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Adding a constant on the left into an ordered additive commutative group preserves and reflects
the Northcott property. -/
theorem const_add_iff {f : α → β} {c : β} :
    Northcott (fun a ↦ c + f a) ↔ Northcott f := by
  simp_rw [add_comm c]
  exact add_const_iff

end OrderedAddCommGroup

section LinearOrderedAddCommGroup

/-- Pointwise sum of two Northcott functions into a linearly ordered additive commutative group is
Northcott. -/
theorem add {α β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (f g : α → β) [Northcott f] [Northcott g] :
    Northcott (fun a ↦ f a + g a) := by
  have := _root_.Northcott.prod_add f g
  exact comp_injective (f := fun p : α × α ↦ f p.1 + g p.2) fun _ _ h ↦ (Prod.mk.inj h).1

/-- Coordinatewise finite sum `v ↦ ∑ i, f i (v i)` on a finite product `∀ i, α i` into a linearly
ordered additive commutative group is Northcott whenever each coordinate function `f i` is
Northcott. -/
theorem pi_sum {ι : Type*} [Fintype ι] {α : ι → Type*} {β : Type*}
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (f : ∀ i, α i → β) [∀ i, Northcott (f i)] :
    Northcott (fun v : ∀ i, α i ↦ ∑ i, f i (v i)) where
  finite_le b := by
    rcases isEmpty_or_nonempty (∀ i, α i) with hα | ⟨⟨v₀⟩⟩
    · exact Set.toFinite _
    have hmin : ∀ i, ∃ m : α i, ∀ a : α i, f i m ≤ f i a := fun i ↦ by
      obtain ⟨m, -, hm⟩ := _root_.Northcott.exists_min_image (f i) Set.univ ⟨v₀ i, trivial⟩
      exact ⟨m, fun a ↦ hm a trivial⟩
    choose m hm using hmin
    refine (Set.Finite.pi' fun j ↦
      _root_.Northcott.finite_le (h := f j) (b - (∑ i, f i (m i)) + f j (m j))).subset ?_
    intro v (hv : ∑ i, f i (v i) ≤ b) j
    have hle : f j (v j) - f j (m j) ≤ ∑ i, (f i (v i) - f i (m i)) :=
      Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hm i (v i))) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib] at hle
    exact sub_le_iff_le_add.mp (hle.trans (sub_le_sub_right hv _))

end LinearOrderedAddCommGroup

section CanonicalInstances

/-- The canonical cast `(Nat.cast : ℕ → ℝ)` satisfies the Northcott property. -/
@[scoped instance]
theorem natCast_real : Northcott (Nat.cast : ℕ → ℝ) where
  finite_le b := by
    obtain ⟨k, hk⟩ := exists_nat_ge b
    exact (Set.finite_Iic k).subset fun _ (hn : (_ : ℝ) ≤ b) ↦
      Nat.cast_le.mp (hn.trans hk)

/-- Integer natural absolute value `Int.natAbs : ℤ → ℕ` satisfies the Northcott property. -/
@[scoped instance]
theorem intNatAbs : Northcott Int.natAbs where
  finite_le b :=
    (Set.finite_Icc (-(b : ℤ)) (b : ℤ)).subset fun z (hz : z.natAbs ≤ b) ↦
      abs_le.mp (Int.natCast_natAbs z ▸ Int.ofNat_le.mpr hz)

/-- Integer absolute value `z ↦ |z|` on `ℤ` satisfies the Northcott property. -/
@[scoped instance]
theorem intAbs : Northcott (fun z : ℤ ↦ |z|) where
  finite_le b := (Set.finite_Icc (-b) b).subset fun _ hz ↦ abs_le.mp hz

/-- Positive non-vacuity witness: there exists a Northcott function `ℤ → ℤ`. -/
theorem exists_northcott_int : ∃ f : ℤ → ℤ, Northcott f :=
  ⟨fun z ↦ |z|, intAbs⟩

/-- Negative non-tautology witness: there exists a function `ℤ → ℤ` that is not Northcott. -/
theorem exists_not_northcott_int : ∃ f : ℤ → ℤ, ¬ Northcott f :=
  ⟨Function.const ℤ 0, not_const_of_infinite 0⟩

end CanonicalInstances

end PaperLib.Northcott
