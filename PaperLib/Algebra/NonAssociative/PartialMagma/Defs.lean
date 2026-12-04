module

public import Mathlib.Algebra.Category.Semigrp.Basic
public import Mathlib.Data.PFun

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Partial Functions with Partial Equality, Partial Magmas, and Weak Morphisms

This module develops foundational infrastructure for partial functions equipped with
partial equality (`PaperLib.PFun.PartialEq`), bundled partial magmas (`PaperLib.PartialMagma`),
strong and weak homomorphisms (`PaperLib.PartialMagma.IsHom`, `PaperLib.PartialMagma.IsPartialHom`,
`PaperLib.PartialMagma.IsWeakHom`, `PaperLib.PartialMagma.IsWeakPartialHom`), partial magma
isomorphisms (`PaperLib.PartialMagma.Equiv`), the category `PaperLib.PartialMagma`, and the
faithful embedding `PaperLib.MagmaCat.toPartialMagma`.

Partial equality `PaperLib.PFun.PartialEq f g` asserts that `f` and `g` agree wherever both are
defined. It is reflexive and symmetric, but not transitive
(`PaperLib.PFun.not_transitive_partialEq`), which causes weak partial homomorphisms to fail closure
under composition (`PaperLib.PartialMagma.not_closed_comp_isWeakPartialHom`), whereas strong
partial homomorphisms form the category `PaperLib.PartialMagma` whose categorical isomorphisms
correspond bijectively to `PaperLib.PartialMagma.Equiv`
(`PaperLib.PartialMagma.isIso_iff_exists_equiv`).

## Main definitions

- `PaperLib.PFun.PartialEq`: overlap agreement for partial functions.
- `PaperLib.PartialMagma`, `PaperLib.PartialMagma.of`, `PaperLib.PartialMagma.IsTotal`,
  `PaperLib.PartialMagma.ofTotal`, `PaperLib.PartialMagma.toMul`: bundled partial magmas, totality,
  and correspondence with total `[Mul]` structures.
- `PaperLib.PartialMagma.IsWeakPartialHom`, `PaperLib.PartialMagma.IsWeakHom`,
  `PaperLib.PartialMagma.IsPartialHom`, `PaperLib.PartialMagma.IsHom`,
  `PaperLib.PartialMagma.Hom`, `PaperLib.PartialMagma.Equiv`,
  `PaperLib.PartialMagma.instCategory`: weak/strong morphisms, isomorphisms, and category
  structure.
- `PaperLib.MagmaCat.toPartialMagma`, `PaperLib.MagmaCat.ofTotalHomEquiv`,
  `PaperLib.MagmaCat.ofTotalMulEquivEquiv`, `PaperLib.MagmaCat.ofTotalIsoEquiv`: faithful
  embedding of `MagmaCat` into `PaperLib.PartialMagma`.

## Main results

- `PaperLib.PFun.eq_iff_partialEq_and_dom`, `PaperLib.PFun.partialEq_lift_iff`,
  `PaperLib.PFun.not_transitive_partialEq`: extensionality, lift compatibility, and
  non-transitivity of partial equality.
- `PaperLib.PartialMagma.equivIsoIso`, `PaperLib.PartialMagma.isIso_iff_exists_equiv`:
  characterization of categorical isomorphisms in `PaperLib.PartialMagma`.
- `PaperLib.MagmaCat.not_full_toPartialMagma`, `PaperLib.MagmaCat.isIso_iff_bijective`:
  non-fullness and isomorphism reflection of `PaperLib.MagmaCat.toPartialMagma`.
- `PaperLib.PartialMagma.not_closed_comp_isWeakPartialHom`: failure of composition closure for
  weak partial homomorphisms.

## References

- P. Burmeister, *A Model Theoretic Oriented Approach to Partial Algebras*, Akademie-Verlag,
  Berlin, 1986, DOI: 10.1515/9783112720875.
- G. Grätzer, *Universal Algebra*, Springer-Verlag, New York, 1979,
  DOI: 10.1007/978-0-387-77487-9.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI: 10.1093/oso/9780198511946.001.0001.
-/

public section

open CategoryTheory

universe u v

namespace PaperLib

/-! ### 1. Partial function helpers and partial equality `PFun.PartialEq` -/

namespace PFun

section Helpers

variable {α β γ δ : Type*}

/-- Membership characterization for partial function composition `f.comp g`. -/
theorem mem_comp {f : β →. γ} {g : α →. β} {x : α} {z : γ} :
    z ∈ f.comp g x ↔ ∃ y ∈ g x, z ∈ f y :=
  Part.mem_bind_iff

private theorem bind_some_pfun (f : α →. β) (a : α) : (Part.some a).bind f = f a :=
  Part.bind_some a f

/-- Postcomposing a partial function `f` with a lifted total function `g` equals `f.map g`. -/
theorem lift_comp (g : β → γ) (f : α →. β) : (g : β →. γ).comp f = f.map g := by
  ext x z
  rw [mem_comp]
  simp [eq_comm]

/-- Mapping a lifted total function `f` by `g` equals the lift of `g ∘ f`. -/
theorem map_lift (g : β → γ) (f : α → β) :
    (f : α →. β).map g = ((g ∘ f : α → γ) : α →. γ) := by
  ext x z
  simp [eq_comm]

/-- Cartesian product of two lifted total functions equals the lift of `Prod.map f g`. -/
theorem lift_prodMap (f : α → γ) (g : β → δ) :
    (f : α →. γ).prodMap (g : β →. δ) = ((Prod.map f g : α × β → γ × δ) : α × β →. γ × δ) := by
  ext ⟨x, y⟩ ⟨z, w⟩
  rw [_root_.PFun.mem_prodMap]
  simp [Prod.ext_iff]

end Helpers

section PartialEq

variable {α β γ : Type*}

/-- Two partial functions `f g : α →. β` are *partially equal* if they return equal outputs at
every input where both are defined. -/
def PartialEq (f g : α →. β) : Prop :=
  ∀ x, ∀ y₁ ∈ f x, ∀ y₂ ∈ g x, y₁ = y₂

/-- Definitional unfolding of `PaperLib.PFun.PartialEq`. -/
theorem partialEq_def (f g : α →. β) :
    PartialEq f g ↔ ∀ x, ∀ y₁ ∈ f x, ∀ y₂ ∈ g x, y₁ = y₂ :=
  Iff.rfl

/-- Pointwise membership characterization of `PaperLib.PFun.PartialEq`. -/
@[grind =]
theorem partialEq_iff (f g : α →. β) :
    PartialEq f g ↔ ∀ x, ∀ y₁ ∈ f x, ∀ y₂ ∈ g x, y₁ = y₂ :=
  Iff.rfl

/-- Partial equality is reflexive. -/
@[refl]
theorem PartialEq.refl (f : α →. β) : PartialEq f f :=
  fun _ _ hy₁ _ hy₂ ↦ Part.mem_unique hy₁ hy₂

/-- Partial equality is symmetric. -/
@[symm]
theorem PartialEq.symm {f g : α →. β} (h : PartialEq f g) : PartialEq g f :=
  fun x y₁ hy₁ y₂ hy₂ ↦ (h x y₂ hy₂ y₁ hy₁).symm

/-- Extract output equality from `PartialEq f g` and membership in both partial values. -/
theorem PartialEq.eq_of_mem {f g : α →. β} (h : PartialEq f g) {x : α} {y₁ y₂ : β}
    (hy₁ : y₁ ∈ f x) (hy₂ : y₂ ∈ g x) : y₁ = y₂ :=
  h x y₁ hy₁ y₂ hy₂

/-- Equal partial functions are partially equal. -/
theorem PartialEq.of_eq {f g : α →. β} (h : f = g) : PartialEq f g :=
  h ▸ PartialEq.refl f

/-- Postcomposition by a partial function preserves partial equality. -/
theorem PartialEq.comp_left {f g : α →. β} (h : PartialEq f g) (k : β →. γ) :
    PartialEq (k.comp f) (k.comp g) := by
  intro x z₁ hz₁ z₂ hz₂
  rw [mem_comp] at hz₁ hz₂
  obtain ⟨y₁, hy₁, hzk₁⟩ := hz₁
  obtain ⟨y₂, hy₂, hzk₂⟩ := hz₂
  have hy : y₁ = y₂ := h.eq_of_mem hy₁ hy₂
  subst hy
  exact Part.mem_unique hzk₁ hzk₂

/-- Precomposition by a partial function preserves partial equality. -/
theorem PartialEq.comp_right {f g : β →. γ} (h : PartialEq f g) (k : α →. β) :
    PartialEq (f.comp k) (g.comp k) := by
  intro x z₁ hz₁ z₂ hz₂
  rw [mem_comp] at hz₁ hz₂
  obtain ⟨y₁, hy₁, hzk₁⟩ := hz₁
  obtain ⟨y₂, hy₂, hzk₂⟩ := hz₂
  have hy : y₁ = y₂ := Part.mem_unique hy₁ hy₂
  subst hy
  exact h.eq_of_mem hzk₁ hzk₂

/-- Domain-evaluation characterization of `PaperLib.PFun.PartialEq` using `PFun.Dom` and
`PFun.fn`. -/
theorem partialEq_iff_dom (f g : α →. β) :
    PartialEq f g ↔ ∀ x (hf : x ∈ f.Dom) (hg : x ∈ g.Dom), f.fn x hf = g.fn x hg := by
  constructor
  · intro h x hf hg
    exact h x _ (Part.get_mem hf) _ (Part.get_mem hg)
  · intro h x y₁ hy₁ y₂ hy₂
    have hf : x ∈ f.Dom := (_root_.PFun.mem_dom f x).mpr ⟨y₁, hy₁⟩
    have hg : x ∈ g.Dom := (_root_.PFun.mem_dom g x).mpr ⟨y₂, hy₂⟩
    rw [← _root_.PFun.asSubtype_eq_of_mem hy₁ hf, ← _root_.PFun.asSubtype_eq_of_mem hy₂ hg]
    exact h x hf hg

/-- Two partial functions are equal if and only if they are partially equal and have the same
domain of definition at every input. -/
theorem eq_iff_partialEq_and_dom {f g : α →. β} :
    f = g ↔ PartialEq f g ∧ ∀ x, (f x).Dom ↔ (g x).Dom := by
  constructor
  · rintro rfl
    exact ⟨PartialEq.refl f, fun _ ↦ Iff.rfl⟩
  · rintro ⟨hp, hdom⟩
    exact _root_.PFun.ext' (fun x ↦ hdom x)
      (fun x hf hg ↦ hp.eq_of_mem (Part.get_mem hf) (Part.get_mem hg))

/-- Partial equality on lifted total functions reduces to ordinary function equality. -/
@[simp]
theorem partialEq_lift_iff (f g : α → β) : PartialEq (f : α →. β) (g : α →. β) ↔ f = g := by
  constructor
  · intro h
    funext x
    exact h x (f x) (Part.mem_some _) (g x) (Part.mem_some _)
  · rintro rfl
    exact PartialEq.refl _

/-- Partial equality is not transitive, even on `Bool`. -/
theorem not_transitive_partialEq :
    ¬ ∀ f g h : Bool →. Bool, PartialEq f g → PartialEq g h → PartialEq f h := by
  intro H
  have hfg : PartialEq ((fun _ : Bool ↦ false : Bool → Bool) : Bool →. Bool)
      (fun _ ↦ Part.none) := by
    intro _ _ _ _ hy₂
    exact (Part.notMem_none _ hy₂).elim
  have hgh : PartialEq (fun _ : Bool ↦ (Part.none : Part Bool))
      ((fun _ : Bool ↦ true : Bool → Bool) : Bool →. Bool) := by
    intro _ _ hy₁ _ _
    exact (Part.notMem_none _ hy₁).elim
  have hfh := H _ _ _ hfg hgh
  have hft : false = true :=
    hfh true false (Part.mem_some _) true (Part.mem_some _)
  cases hft

end PartialEq

end PFun

attribute [local simp] PFun.bind_some_pfun PFun.lift_comp PFun.map_lift PFun.lift_prodMap

/-! ### 2. Partial magmas, totality, and totalization -/

/-- A *partial magma* consists of a carrier type equipped with a partially defined binary
operation `carrier × carrier →. carrier`. -/
structure PartialMagma : Type (u + 1) where
  /-- The underlying carrier type of the partial magma. -/
  carrier : Type u
  /-- The partially defined binary operation. -/
  op : carrier × carrier →. carrier

namespace PartialMagma

instance instCoeSort : CoeSort PartialMagma.{u} (Type u) :=
  ⟨PartialMagma.carrier⟩

attribute [coe] PartialMagma.carrier

/-- Construct a bundled `PartialMagma` from a carrier type and a partial binary operation. -/
abbrev of (X : Type u) (op : X × X →. X) : PartialMagma.{u} :=
  ⟨X, op⟩

/-- Coercion of `PartialMagma.of X op` to `Type u` is `X`. -/
theorem coe_of (X : Type u) (op : X × X →. X) : (PartialMagma.of X op : Type u) = X :=
  rfl

/-- The operation of `PartialMagma.of X op` is `op`. -/
theorem op_of (X : Type u) (op : X × X →. X) : (PartialMagma.of X op).op = op :=
  rfl

section Totality

/-- A partial magma `M` is *total* if `M.op` is defined on all pairs `(x, y) : M × M`. -/
def IsTotal (M : PartialMagma.{u}) : Prop :=
  M.op.Dom = Set.univ

/-- Definitional unfolding of `PartialMagma.IsTotal`. -/
theorem isTotal_def (M : PartialMagma.{u}) : M.IsTotal ↔ M.op.Dom = Set.univ :=
  Iff.rfl

/-- A partial magma is total if and only if `(M.op (x, y)).Dom` holds for all `x, y : M`. -/
@[grind =]
theorem isTotal_iff (M : PartialMagma.{u}) :
    M.IsTotal ↔ ∀ x y : M, (M.op (x, y)).Dom := by
  constructor
  · intro h x y
    have hmem : (x, y) ∈ M.op.Dom := h.symm ▸ Set.mem_univ (x, y)
    exact hmem
  · intro h
    ext ⟨x, y⟩
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ h x y⟩

/-- Witness of definedness `(M.op (x, y)).Dom` from `M.IsTotal`. -/
theorem IsTotal.dom {M : PartialMagma.{u}} (hM : M.IsTotal) (x y : M) : (M.op (x, y)).Dom :=
  (isTotal_iff M).mp hM x y

/-- Witness of an output value in `M.op (x, y)` from `M.IsTotal`. -/
theorem IsTotal.exists_mem {M : PartialMagma.{u}} (hM : M.IsTotal) (x y : M) :
    ∃ z : M, z ∈ M.op (x, y) :=
  Part.dom_iff_mem.mp (hM.dom x y)

/-- View a type `X` equipped with a total multiplication `[Mul X]` as a partial magma. -/
abbrev ofTotal (X : Type u) [Mul X] : PartialMagma.{u} :=
  PartialMagma.of X (_root_.PFun.lift fun p ↦ p.1 * p.2)

/-- Definitional unfolding of `PartialMagma.ofTotal`. -/
theorem ofTotal_def (X : Type u) [Mul X] :
    ofTotal X = PartialMagma.of X (_root_.PFun.lift fun p ↦ p.1 * p.2) :=
  rfl

/-- Coercion of `PartialMagma.ofTotal X` to `Type u` is `X`. -/
theorem coe_ofTotal (X : Type u) [Mul X] : (ofTotal X : Type u) = X :=
  rfl

/-- Evaluation of the operation in `PartialMagma.ofTotal X`. -/
theorem op_ofTotal (X : Type u) [Mul X] (x y : X) :
    (ofTotal X).op (x, y) = Part.some (x * y) :=
  rfl

/-- Membership in `(PartialMagma.ofTotal X).op (x, y)`. -/
theorem mem_op_ofTotal (X : Type u) [Mul X] (x y z : X) :
    z ∈ (ofTotal X).op (x, y) ↔ x * y = z := by
  simp [eq_comm]

/-- Every partial magma arising from a `[Mul X]` instance is total. -/
theorem isTotal_ofTotal (X : Type u) [Mul X] : (ofTotal X).IsTotal := by
  rfl

/-- A total partial magma `M` induces a canonical `Mul M` structure. -/
@[expose, instance_reducible]
def toMul {M : PartialMagma.{u}} (hM : M.IsTotal) : Mul M where
  mul x y := (M.op (x, y)).get (hM.dom x y)

/-- Evaluation of the multiplication induced by `PartialMagma.toMul`. -/
@[simp, grind =]
theorem toMul_mul {M : PartialMagma.{u}} (hM : M.IsTotal) (x y : M) :
    (toMul hM).mul x y = (M.op (x, y)).get (hM.dom x y) :=
  rfl

/-- The product in `PartialMagma.toMul hM` belongs to `M.op (x, y)`. -/
theorem mem_op_toMul {M : PartialMagma.{u}} (hM : M.IsTotal) (x y : M) :
    (toMul hM).mul x y ∈ M.op (x, y) :=
  Part.get_mem _

/-- In a total partial magma, `M.op (x, y)` is `Part.some ((toMul hM).mul x y)`. -/
theorem op_eq_some_toMul {M : PartialMagma.{u}} (hM : M.IsTotal) (x y : M) :
    M.op (x, y) = Part.some ((toMul hM).mul x y) :=
  (Part.some_get (hM.dom x y)).symm

/-- Re-bundling a total partial magma with `toMul` recovers `M`. -/
theorem ofTotal_toMul {M : PartialMagma.{u}} (hM : M.IsTotal) :
    @PartialMagma.ofTotal M (toMul hM) = M := by
  cases M with
  | mk carrier op =>
    dsimp [ofTotal, PartialMagma.of]
    congr 1
    ext ⟨x, y⟩ z
    simp only [_root_.PFun.coe_val, Part.mem_some_iff]
    exact Part.eq_get_iff_mem (hM.dom x y)

/-- Extracting `Mul` from `ofTotal X` recovers the original `Mul X` instance. -/
theorem toMul_ofTotal (X : Type u) [inst : Mul X] :
    toMul (isTotal_ofTotal X) = inst := by
  cases inst
  rfl

end Totality

/-! ### 3. Weak and strong homomorphisms of partial magmas -/

section HomPredicates

/-- A partial function `α : M →. N` is a *weak partial homomorphism* if `α ∘ M.op` and
`N.op ∘ (α × α)` are partially equal, i.e., agree wherever both sides are defined. -/
def IsWeakPartialHom (M N : PartialMagma.{u}) (α : M →. N) : Prop :=
  PFun.PartialEq (α.comp M.op) (N.op.comp (α.prodMap α))

/-- Definitional unfolding of `PartialMagma.IsWeakPartialHom`. -/
theorem isWeakPartialHom_def (M N : PartialMagma.{u}) (α : M →. N) :
    M.IsWeakPartialHom N α ↔ PFun.PartialEq (α.comp M.op) (N.op.comp (α.prodMap α)) :=
  Iff.rfl

/-- Pointwise characterization of `PartialMagma.IsWeakPartialHom`. -/
@[grind =]
theorem isWeakPartialHom_iff (M N : PartialMagma.{u}) (α : M →. N) :
    M.IsWeakPartialHom N α ↔
      ∀ x y : M, ∀ w ∈ M.op (x, y), ∀ z₁ ∈ α w,
        ∀ x' ∈ α x, ∀ y' ∈ α y, ∀ z₂ ∈ N.op (x', y'), z₁ = z₂ := by
  rw [isWeakPartialHom_def, PFun.partialEq_iff]
  constructor
  · intro h x y w hw z₁ hz₁ x' hx' y' hy' z₂ hz₂
    exact h (x, y) z₁ (PFun.mem_comp.mpr ⟨w, hw, hz₁⟩)
      z₂ (PFun.mem_comp.mpr ⟨(x', y'), _root_.PFun.mem_prodMap.mpr ⟨hx', hy'⟩, hz₂⟩)
  · rintro h ⟨x, y⟩ z₁ hz₁ z₂ hz₂
    rw [PFun.mem_comp] at hz₁ hz₂
    obtain ⟨w, hw, hz₁⟩ := hz₁
    obtain ⟨⟨x', y'⟩, hxy', hz₂⟩ := hz₂
    rw [_root_.PFun.mem_prodMap] at hxy'
    exact h x y w hw z₁ hz₁ x' hxy'.1 y' hxy'.2 z₂ hz₂

/-- A total function `α : M → N` is a *weak homomorphism* if its lift `PFun.lift α` is a weak
partial homomorphism. -/
def IsWeakHom (M N : PartialMagma.{u}) (α : M → N) : Prop :=
  M.IsWeakPartialHom N (_root_.PFun.lift α)

/-- Definitional unfolding of `PartialMagma.IsWeakHom`. -/
theorem isWeakHom_def (M N : PartialMagma.{u}) (α : M → N) :
    M.IsWeakHom N α ↔ M.IsWeakPartialHom N (_root_.PFun.lift α) :=
  Iff.rfl

/-- Pointwise characterization of `PartialMagma.IsWeakHom`. -/
@[grind =]
theorem isWeakHom_iff (M N : PartialMagma.{u}) (α : M → N) :
    M.IsWeakHom N α ↔
      ∀ x y : M, ∀ w ∈ M.op (x, y), ∀ z ∈ N.op (α x, α y), α w = z := by
  rw [isWeakHom_def, isWeakPartialHom_iff]
  constructor
  · intro h x y w hw z hz
    exact h x y w hw (α w) (Part.mem_some _) (α x) (Part.mem_some _)
      (α y) (Part.mem_some _) z hz
  · intro h x y w hw z₁ hz₁ x' hx' y' hy' z₂ hz₂
    obtain rfl : z₁ = α w := by simpa using hz₁
    obtain rfl : x' = α x := by simpa using hx'
    obtain rfl : y' = α y := by simpa using hy'
    exact h x y w hw z₂ hz₂

/-- A partial function `α : M →. N` is a *(strong) partial homomorphism* if
`α ∘ M.op = N.op ∘ (α × α)` as partial functions. -/
def IsPartialHom (M N : PartialMagma.{u}) (α : M →. N) : Prop :=
  α.comp M.op = N.op.comp (α.prodMap α)

/-- Definitional unfolding of `PartialMagma.IsPartialHom`. -/
theorem isPartialHom_def (M N : PartialMagma.{u}) (α : M →. N) :
    M.IsPartialHom N α ↔ α.comp M.op = N.op.comp (α.prodMap α) :=
  Iff.rfl

/-- Pointwise membership characterization of `PartialMagma.IsPartialHom`. -/
@[grind =]
theorem isPartialHom_iff (M N : PartialMagma.{u}) (α : M →. N) :
    M.IsPartialHom N α ↔
      ∀ x y : M, ∀ z : N,
        (∃ w ∈ M.op (x, y), z ∈ α w) ↔ ∃ x' ∈ α x, ∃ y' ∈ α y, z ∈ N.op (x', y') := by
  rw [isPartialHom_def, _root_.PFun.ext_iff]
  constructor
  · intro h x y z
    have hxy := h (x, y) z
    rw [PFun.mem_comp, PFun.mem_comp] at hxy
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨⟨x', y'⟩, hxy', hz⟩ := hxy.mp ⟨w, hw, hzw⟩
      rw [_root_.PFun.mem_prodMap] at hxy'
      exact ⟨x', hxy'.1, y', hxy'.2, hz⟩
    · rintro ⟨x', hx', y', hy', hz⟩
      exact hxy.mpr ⟨(x', y'), _root_.PFun.mem_prodMap.mpr ⟨hx', hy'⟩, hz⟩
  · intro h ⟨x, y⟩ z
    rw [PFun.mem_comp, PFun.mem_comp]
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨x', hx', y', hy', hz⟩ := (h x y z).mp ⟨w, hw, hzw⟩
      exact ⟨(x', y'), _root_.PFun.mem_prodMap.mpr ⟨hx', hy'⟩, hz⟩
    · rintro ⟨⟨x', y'⟩, hxy', hz⟩
      rw [_root_.PFun.mem_prodMap] at hxy'
      exact (h x y z).mpr ⟨x', hxy'.1, y', hxy'.2, hz⟩

/-- Every partial homomorphism is a weak partial homomorphism. -/
theorem IsPartialHom.isWeakPartialHom {M N : PartialMagma.{u}} {α : M →. N}
    (h : M.IsPartialHom N α) : M.IsWeakPartialHom N α :=
  PFun.PartialEq.of_eq h

/-- A partial function is a partial homomorphism if and only if it is a weak partial homomorphism
whose domain of composition agrees with `N.op ∘ (α × α)`. -/
theorem isPartialHom_iff_isWeakPartialHom_and_dom (M N : PartialMagma.{u}) (α : M →. N) :
    M.IsPartialHom N α ↔
      M.IsWeakPartialHom N α ∧
        ∀ x y : M, ((α.comp M.op) (x, y)).Dom ↔ ((N.op.comp (α.prodMap α)) (x, y)).Dom := by
  rw [isPartialHom_def, isWeakPartialHom_def, PFun.eq_iff_partialEq_and_dom]
  exact ⟨fun ⟨hp, hd⟩ ↦ ⟨hp, fun x y ↦ hd (x, y)⟩,
    fun ⟨hp, hd⟩ ↦ ⟨hp, fun ⟨x, y⟩ ↦ hd x y⟩⟩

/-- The identity partial function is a partial homomorphism. -/
theorem IsPartialHom.id (M : PartialMagma.{u}) : M.IsPartialHom M (_root_.PFun.id M) := by
  rw [isPartialHom_def, _root_.PFun.id_comp, _root_.PFun.prodMap_id_id, _root_.PFun.comp_id]

/-- The identity partial function is a weak partial homomorphism. -/
theorem IsWeakPartialHom.id (M : PartialMagma.{u}) : M.IsWeakPartialHom M (_root_.PFun.id M) :=
  (IsPartialHom.id M).isWeakPartialHom

/-- Partial homomorphisms are closed under composition of partial functions. -/
theorem IsPartialHom.comp {M N P : PartialMagma.{u}} {α : M →. N} {β : N →. P}
    (hβ : N.IsPartialHom P β) (hα : M.IsPartialHom N α) : M.IsPartialHom P (β.comp α) := by
  rw [isPartialHom_def] at hβ hα ⊢
  calc
    (β.comp α).comp M.op = β.comp (α.comp M.op) := _root_.PFun.comp_assoc _ _ _
    _ = β.comp (N.op.comp (α.prodMap α)) := by rw [hα]
    _ = (β.comp N.op).comp (α.prodMap α) := (_root_.PFun.comp_assoc _ _ _).symm
    _ = (P.op.comp (β.prodMap β)).comp (α.prodMap α) := by rw [hβ]
    _ = P.op.comp ((β.prodMap β).comp (α.prodMap α)) := _root_.PFun.comp_assoc _ _ _
    _ = P.op.comp ((β.comp α).prodMap (β.comp α)) := by rw [_root_.PFun.prodMap_comp_comp]

/-- A total function `α : M → N` is a *(strong) homomorphism* if its lift `PFun.lift α` is a
partial homomorphism. -/
def IsHom (M N : PartialMagma.{u}) (α : M → N) : Prop :=
  M.IsPartialHom N (_root_.PFun.lift α)

/-- Definitional unfolding of `PartialMagma.IsHom`. -/
theorem isHom_def (M N : PartialMagma.{u}) (α : M → N) :
    M.IsHom N α ↔ M.IsPartialHom N (_root_.PFun.lift α) :=
  Iff.rfl

/-- Characterization of `PartialMagma.IsHom` via `Part.map`. -/
@[grind =]
theorem isHom_iff (M N : PartialMagma.{u}) (α : M → N) :
    M.IsHom N α ↔ ∀ x y : M, (M.op (x, y)).map α = N.op (α x, α y) := by
  rw [isHom_def, isPartialHom_def, PFun.lift_comp, PFun.lift_prodMap]
  constructor
  · intro h x y
    have hxy := congrFun h (x, y)
    simpa [_root_.PFun.map, _root_.PFun.comp_apply] using hxy
  · intro h
    ext ⟨x, y⟩ z
    have hz := congrArg (z ∈ ·) (h x y)
    simpa [_root_.PFun.map, _root_.PFun.comp_apply] using hz

/-- Every homomorphism is a weak homomorphism. -/
theorem IsHom.isWeakHom {M N : PartialMagma.{u}} {α : M → N} (h : M.IsHom N α) :
    M.IsWeakHom N α :=
  h.isWeakPartialHom

/-- The identity function is a homomorphism. -/
theorem IsHom.id (M : PartialMagma.{u}) : M.IsHom M id := by
  rw [isHom_def]
  exact IsPartialHom.id M

/-- The identity function is a weak homomorphism. -/
theorem IsWeakHom.id (M : PartialMagma.{u}) : M.IsWeakHom M id :=
  (IsHom.id M).isWeakHom

/-- Total homomorphisms are closed under function composition. -/
theorem IsHom.comp {M N P : PartialMagma.{u}} {α : M → N} {β : N → P}
    (hβ : N.IsHom P β) (hα : M.IsHom N α) : M.IsHom P (β ∘ α) := by
  rw [isHom_def, _root_.PFun.coe_comp]
  exact IsPartialHom.comp hβ hα

/-- On total magmas, `IsHom` coincides with preserving multiplication. -/
theorem isHom_ofTotal_iff {X Y : Type u} [Mul X] [Mul Y] (α : X → Y) :
    (ofTotal X).IsHom (ofTotal Y) α ↔ ∀ x y : X, α (x * y) = α x * α y := by
  simp [isHom_iff]

/-- On total magmas, `IsWeakHom` coincides with preserving multiplication. -/
theorem isWeakHom_ofTotal_iff {X Y : Type u} [Mul X] [Mul Y] (α : X → Y) :
    (ofTotal X).IsWeakHom (ofTotal Y) α ↔ ∀ x y : X, α (x * y) = α x * α y := by
  simp [isWeakHom_iff]

end HomPredicates

/-! ### 4. Bundled morphisms, isomorphisms, and the category `PartialMagma` -/

/-- A bundled morphism in the category `PartialMagma` is a partial function `M →. N` satisfying
`α ∘ M.op = N.op ∘ (α × α)`. -/
@[ext]
structure Hom (M N : PartialMagma.{u}) : Type u where
  /-- The underlying partial function `M →. N`. -/
  toFun : M →. N
  /-- Compatibility of `toFun` with the partial operations. -/
  isPartialHom' : M.IsPartialHom N toFun

namespace Hom

section

variable {M N P Q : PartialMagma.{u}}

/-- Extract `M.IsPartialHom N f.toFun` from `f : Hom M N`. -/
theorem isPartialHom (f : Hom M N) : M.IsPartialHom N f.toFun :=
  f.isPartialHom'

/-- Extract `M.IsWeakPartialHom N f.toFun` from `f : Hom M N`. -/
theorem isWeakPartialHom (f : Hom M N) : M.IsWeakPartialHom N f.toFun :=
  f.isPartialHom'.isWeakPartialHom

/-- The identity morphism of a partial magma. -/
@[expose]
def id (M : PartialMagma.{u}) : Hom M M where
  toFun := _root_.PFun.id M
  isPartialHom' := IsPartialHom.id M

@[simp]
theorem toFun_id (M : PartialMagma.{u}) : (Hom.id M).toFun = _root_.PFun.id M :=
  rfl

/-- Composition of morphisms of partial magmas. -/
@[expose]
def comp (g : Hom N P) (f : Hom M N) : Hom M P where
  toFun := g.toFun.comp f.toFun
  isPartialHom' := g.isPartialHom'.comp f.isPartialHom'

@[simp]
theorem toFun_comp (g : Hom N P) (f : Hom M N) :
    (Hom.comp g f).toFun = g.toFun.comp f.toFun :=
  rfl

@[simp]
theorem comp_id (f : Hom M N) : Hom.comp f (Hom.id M) = f := by
  ext : 1
  simp

@[simp]
theorem id_comp (f : Hom M N) : Hom.comp (Hom.id N) f = f := by
  ext : 1
  simp

theorem comp_assoc (h : Hom P Q) (g : Hom N P) (f : Hom M N) :
    Hom.comp (Hom.comp h g) f = Hom.comp h (Hom.comp g f) := by
  ext : 1
  simp [_root_.PFun.comp_assoc]

/-- Package a total homomorphism `α : M → N` as a morphism `Hom M N`. -/
@[expose]
def ofFun {M N : PartialMagma.{u}} (α : M → N) (hα : M.IsHom N α) : Hom M N where
  toFun := _root_.PFun.lift α
  isPartialHom' := (isHom_def M N α).mp hα

@[simp]
theorem toFun_ofFun {M N : PartialMagma.{u}} (α : M → N) (hα : M.IsHom N α) :
    (ofFun α hα).toFun = _root_.PFun.lift α :=
  rfl

/-- The nowhere-defined partial function `fun _ ↦ Part.none` is always a morphism `Hom M N`. -/
@[expose]
def empty (M N : PartialMagma.{u}) : Hom M N where
  toFun := (fun _ ↦ Part.none : M →. N)
  isPartialHom' := by
    let e : M →. N := fun _ ↦ Part.none
    change M.IsPartialHom N e
    rw [isPartialHom_iff]
    intro x y z
    simp [e]

@[simp]
theorem toFun_empty (M N : PartialMagma.{u}) (x : M) : (empty M N).toFun x = Part.none :=
  rfl

end

end Hom

/-- The category of partial magmas and partial magma homomorphisms. -/
instance instCategory : Category.{u, u + 1} PartialMagma.{u} where
  Hom M N := Hom M N
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp _ := Hom.comp_id _
  comp_id _ := Hom.id_comp _
  assoc _ _ _ := (Hom.comp_assoc _ _ _).symm

/-- Extensionality for morphisms in the category `PartialMagma`. -/
@[ext]
theorem hom_ext {M N : PartialMagma.{u}} {f g : M ⟶ N} (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

/-- Underlying partial function of the identity morphism in `PartialMagma`. -/
@[simp, grind =]
theorem id_toFun (M : PartialMagma.{u}) : (𝟙 M : M ⟶ M).toFun = _root_.PFun.id M :=
  rfl

/-- Underlying partial function of a composite morphism in `PartialMagma`. -/
@[simp, grind =]
theorem comp_toFun {M N P : PartialMagma.{u}} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toFun = g.toFun.comp f.toFun :=
  rfl

/-- An isomorphism of partial magmas `M ≃ N` is a bijection `e : M ≃ N` satisfying
`(M.op (x, y)).map e = N.op (e x, e y)` for all `x, y : M`. -/
structure Equiv (M N : PartialMagma.{u}) : Type u where
  /-- The underlying equivalence of carrier types. -/
  toEquiv : M ≃ N
  /-- Compatibility of `toEquiv` with the partial operations. -/
  map_op' : ∀ x y : M, (M.op (x, y)).map toEquiv = N.op (toEquiv x, toEquiv y)

namespace Equiv

section

variable {M N P : PartialMagma.{u}}

instance instEquivLike : EquivLike (Equiv M N) M N where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h₁

/-- Two partial magma equivalences are equal if they agree pointwise on `M`. -/
@[ext]
theorem ext {e₁ e₂ : Equiv M N} (h : ∀ x : M, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp]
theorem coe_toEquiv (e : Equiv M N) : (e.toEquiv : M → N) = e :=
  rfl

theorem toEquiv_injective : Function.Injective (toEquiv : Equiv M N → M ≃ N) := by
  intro e₁ e₂ h
  cases e₁
  cases e₂
  cases h
  rfl

/-- Preservation of the partial operation under `e : Equiv M N`. -/
@[simp, grind =]
theorem map_op (e : Equiv M N) (x y : M) : (M.op (x, y)).map e = N.op (e x, e y) :=
  e.map_op' x y

/-- Membership in `N.op (e x, e y)` matches membership in `M.op (x, y)` via `e`. -/
theorem mem_op_iff (e : Equiv M N) (x y z : M) :
    e z ∈ N.op (e x, e y) ↔ z ∈ M.op (x, y) := by
  rw [← e.map_op x y, Part.mem_map_iff]
  constructor
  · rintro ⟨w, hw, he⟩
    exact e.toEquiv.injective he ▸ hw
  · intro hz
    exact ⟨z, hz, rfl⟩

/-- Domain preservation under `e : Equiv M N`. -/
theorem dom_op_iff (e : Equiv M N) (x y : M) :
    (N.op (e x, e y)).Dom ↔ (M.op (x, y)).Dom := by
  rw [← e.map_op x y]
  rfl

/-- The underlying function of `e : Equiv M N` is a strong homomorphism. -/
theorem isHom (e : Equiv M N) : M.IsHom N e :=
  (isHom_iff M N e).mpr e.map_op

/-- View `e : Equiv M N` as a morphism in `PartialMagma`. -/
@[expose]
def toHom (e : Equiv M N) : M ⟶ N :=
  Hom.ofFun e e.isHom

@[simp, grind =]
theorem toHom_toFun (e : Equiv M N) : e.toHom.toFun = _root_.PFun.lift e :=
  rfl

/-- The identity partial magma isomorphism. -/
@[expose]
def refl (M : PartialMagma.{u}) : Equiv M M where
  toEquiv := _root_.Equiv.refl M
  map_op' x y := by simp [Part.map]

@[simp, grind =]
theorem refl_apply (M : PartialMagma.{u}) (x : M) : Equiv.refl M x = x :=
  rfl

@[simp]
theorem toEquiv_refl (M : PartialMagma.{u}) : (Equiv.refl M).toEquiv = _root_.Equiv.refl M :=
  rfl

@[simp]
theorem toHom_refl (M : PartialMagma.{u}) : (Equiv.refl M).toHom = 𝟙 M :=
  rfl

/-- The inverse of a partial magma isomorphism. -/
@[expose]
def symm (e : Equiv M N) : Equiv N M where
  toEquiv := e.toEquiv.symm
  map_op' x y := by
    have h := congrArg (Part.map e.toEquiv.symm)
      (e.map_op (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [Part.map_map] at h
    have hid : (⇑e.toEquiv.symm ∘ ⇑e) = id := funext e.toEquiv.left_inv
    rw [hid, Part.map_id' (f := id) (fun _ ↦ rfl), ← coe_toEquiv,
      e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
    exact h.symm

@[simp, grind =]
theorem symm_apply_apply (e : Equiv M N) (x : M) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : Equiv M N) (y : N) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp]
theorem symm_symm (e : Equiv M N) : e.symm.symm = e := by
  ext x
  rfl

@[simp]
theorem toEquiv_symm (e : Equiv M N) : e.symm.toEquiv = e.toEquiv.symm :=
  rfl

/-- Composition of partial magma isomorphisms. -/
@[expose]
def trans (e₁ : Equiv M N) (e₂ : Equiv N P) : Equiv M P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' x y := by
    change (M.op (x, y)).map (e₂ ∘ e₁) = P.op (e₂ (e₁ x), e₂ (e₁ y))
    rw [← Part.map_map, e₁.map_op, e₂.map_op]

@[simp, grind =]
theorem trans_apply (e₁ : Equiv M N) (e₂ : Equiv N P) (x : M) :
    (e₁.trans e₂) x = e₂ (e₁ x) :=
  rfl

@[simp]
theorem toEquiv_trans (e₁ : Equiv M N) (e₂ : Equiv N P) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv :=
  rfl

@[simp]
theorem toHom_trans (e₁ : Equiv M N) (e₂ : Equiv N P) :
    (e₁.trans e₂).toHom = e₁.toHom ≫ e₂.toHom := by
  apply hom_ext
  exact _root_.PFun.coe_comp e₂ e₁

/-- Convert a `PartialMagma.Equiv` into a categorical isomorphism `M ≅ N`. -/
@[expose]
def toIso (e : Equiv M N) : M ≅ N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := by
    apply hom_ext
    rw [comp_toFun, id_toFun, toHom_toFun, toHom_toFun, ← _root_.PFun.coe_comp,
      ← _root_.PFun.coe_id]
    congr 1
    exact funext e.symm_apply_apply
  inv_hom_id := by
    apply hom_ext
    rw [comp_toFun, id_toFun, toHom_toFun, toHom_toFun, ← _root_.PFun.coe_comp,
      ← _root_.PFun.coe_id]
    congr 1
    exact funext e.apply_symm_apply

@[simp]
theorem toIso_hom (e : Equiv M N) : e.toIso.hom = e.toHom :=
  rfl

@[simp]
theorem toIso_inv (e : Equiv M N) : e.toIso.inv = e.symm.toHom :=
  rfl

end

end Equiv

end PartialMagma

/-! ### 5. Embedding of `MagmaCat` into `PartialMagma` -/

namespace MagmaCat

/-- View each magma as a total partial magma, defining a functor
`MagmaCat ⥤ PartialMagma`. -/
@[expose]
def toPartialMagma : _root_.MagmaCat.{u} ⥤ PartialMagma.{u} where
  obj X := PartialMagma.ofTotal X
  map {X Y} f := PartialMagma.Hom.ofFun f (by
    rw [PartialMagma.isHom_ofTotal_iff]
    exact fun x y ↦ map_mul f.hom x y)
  map_id X := by
    apply PartialMagma.hom_ext
    rfl
  map_comp f g := by
    apply PartialMagma.hom_ext
    exact _root_.PFun.coe_comp _ _

theorem toPartialMagma_obj (X : _root_.MagmaCat.{u}) :
    toPartialMagma.obj X = PartialMagma.ofTotal X :=
  rfl

@[simp]
theorem toPartialMagma_map_toFun {X Y : _root_.MagmaCat.{u}} (f : X ⟶ Y) :
    ((toPartialMagma.map f).toFun : X →. Y) = _root_.PFun.lift f :=
  rfl

instance instFaithfulToPartialMagma : toPartialMagma.{u}.Faithful where
  map_injective {X Y} f g h := by
    have hfun : ((toPartialMagma.map f).toFun : X →. Y) =
        ((toPartialMagma.map g).toFun : X →. Y) :=
      congrArg (fun k : toPartialMagma.obj X ⟶ toPartialMagma.obj Y ↦ (k.toFun : X →. Y)) h
    rw [toPartialMagma_map_toFun, toPartialMagma_map_toFun] at hfun
    exact _root_.MagmaCat.ext (congrFun (_root_.PFun.lift_injective hfun))

/-- `PaperLib.MagmaCat.toPartialMagma` is not full: the nowhere-defined morphism
`PaperLib.PartialMagma.Hom.empty` between nonempty magmas has empty domain and therefore does not
lift from any total map. -/
theorem not_full_toPartialMagma : ¬ toPartialMagma.{u}.Full := by
  intro hfull
  let inst : Mul PUnit.{u + 1} := ⟨fun _ _ ↦ PUnit.unit⟩
  let X : _root_.MagmaCat.{u} := @_root_.MagmaCat.of PUnit.{u + 1} inst
  let f : toPartialMagma.obj X ⟶ toPartialMagma.obj X := PartialMagma.Hom.empty _ _
  obtain ⟨g, hg⟩ := hfull.map_surjective f
  have hfun : _root_.PFun.lift (g : PUnit.{u + 1} → PUnit.{u + 1}) =
      (fun _ ↦ Part.none : PUnit.{u + 1} →. PUnit.{u + 1}) :=
    congrArg (fun k : toPartialMagma.obj X ⟶ toPartialMagma.obj X ↦
      (k.toFun : PUnit.{u + 1} →. PUnit.{u + 1})) hg
  have hpt := congrFun hfun (PUnit.unit : PUnit.{u + 1})
  have hmem : g PUnit.unit ∈ (Part.none : Part PUnit.{u + 1}) := by
    rw [← hpt]
    exact Part.mem_some _
  exact Part.notMem_none _ hmem

/-- Total morphisms between `ofTotal X` and `ofTotal Y` in `PartialMagma` correspond bijectively
to `MulHom`s `X →ₙ* Y`. -/
def ofTotalHomEquiv (X Y : Type u) [Mul X] [Mul Y] :
    (X →ₙ* Y) ≃
      { f : PartialMagma.ofTotal X ⟶ PartialMagma.ofTotal Y // f.toFun.Dom = Set.univ } where
  toFun f :=
    ⟨PartialMagma.Hom.ofFun f ((PartialMagma.isHom_ofTotal_iff f).mpr (map_mul f)), rfl⟩
  invFun f :=
    let hdom : ∀ z : X, (f.1.toFun z).Dom := fun z ↦ by
      change z ∈ f.1.toFun.Dom
      rw [f.2]
      exact Set.mem_univ z
    { toFun := fun x ↦ (f.1.toFun x).get (hdom x)
      map_mul' := fun x y ↦ by
        have hlift : _root_.PFun.lift (fun z : X ↦ (f.1.toFun z).get (hdom z)) = f.1.toFun := by
          ext z w
          simp only [_root_.PFun.coe_val, Part.mem_some_iff]
          exact Part.eq_get_iff_mem (hdom z)
        have hhom : (PartialMagma.ofTotal X).IsHom (PartialMagma.ofTotal Y)
            (fun z : X ↦ (f.1.toFun z).get (hdom z)) := by
          rw [PartialMagma.isHom_def, hlift]
          exact f.1.isPartialHom
        rw [PartialMagma.isHom_ofTotal_iff] at hhom
        exact hhom x y }
  left_inv f := by
    ext x
    rfl
  right_inv f := by
    apply Subtype.ext
    apply PartialMagma.hom_ext
    ext z w
    simp only [PartialMagma.Hom.toFun_ofFun, _root_.PFun.coe_val, Part.mem_some_iff]
    exact Part.eq_get_iff_mem _

@[simp]
theorem ofTotalHomEquiv_apply (X Y : Type u) [Mul X] [Mul Y] (f : X →ₙ* Y) :
    (ofTotalHomEquiv X Y f).1 =
      PartialMagma.Hom.ofFun f ((PartialMagma.isHom_ofTotal_iff f).mpr (map_mul f)) := by
  rfl

@[simp]
theorem ofTotalHomEquiv_symm_apply (X Y : Type u) [Mul X] [Mul Y]
    (f : { f : PartialMagma.ofTotal X ⟶ PartialMagma.ofTotal Y // f.toFun.Dom = Set.univ })
    (x : X) :
    (ofTotalHomEquiv X Y).symm f x =
      (f.1.toFun x).get (by change x ∈ f.1.toFun.Dom; rw [f.2]; exact Set.mem_univ x) := by
  rfl

/-- `MulEquiv`s between total magmas correspond bijectively to `PartialMagma.Equiv`s between
their `ofTotal` images. -/
def ofTotalMulEquivEquiv (X Y : Type u) [Mul X] [Mul Y] :
    (X ≃* Y) ≃ PartialMagma.Equiv (PartialMagma.ofTotal X) (PartialMagma.ofTotal Y) where
  toFun e :=
    { toEquiv := e.toEquiv
      map_op' := fun x y ↦ by simp [map_mul] }
  invFun e :=
    { toEquiv := e.toEquiv
      map_mul' := fun x y ↦ by
        change e (x * y) = e x * e y
        simpa using e.map_op x y }
  left_inv e := by
    ext x
    rfl
  right_inv e := by
    ext x
    rfl

@[simp]
theorem ofTotalMulEquivEquiv_apply (X Y : Type u) [Mul X] [Mul Y] (e : X ≃* Y) (x : X) :
    ofTotalMulEquivEquiv X Y e x = e x := by
  rfl

@[simp]
theorem ofTotalMulEquivEquiv_symm_apply (X Y : Type u) [Mul X] [Mul Y]
    (e : PartialMagma.Equiv (PartialMagma.ofTotal X) (PartialMagma.ofTotal Y)) (x : X) :
    (ofTotalMulEquivEquiv X Y).symm e x = e x := by
  rfl

/-- An isomorphism in `MagmaCat` is equivalent to bijectivity of the underlying map. -/
theorem isIso_iff_bijective {X Y : _root_.MagmaCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f :=
  ConcreteCategory.isIso_iff_bijective f

end MagmaCat

/-! ### 6. Categorical isomorphisms in `PartialMagma` -/

namespace PartialMagma

section IsoAndInvertibility

/-- Convert a categorical isomorphism `M ≅ N` in `PartialMagma` into a `PartialMagma.Equiv`. -/
def isoToEquiv {M N : PartialMagma.{u}} (i : M ≅ N) : Equiv M N := by
  have hcomp₁ : i.inv.toFun.comp i.hom.toFun = _root_.PFun.id M :=
    congrArg (·.toFun) i.hom_inv_id
  have hcomp₂ : i.hom.toFun.comp i.inv.toFun = _root_.PFun.id N :=
    congrArg (·.toFun) i.inv_hom_id
  have hdom₁ : ∀ x : M, (i.hom.toFun x).Dom := fun x ↦ by
    have hx : x ∈ _root_.PFun.id M x := Part.mem_some x
    rw [← hcomp₁, PFun.mem_comp] at hx
    obtain ⟨y, hy, _⟩ := hx
    exact Part.dom_iff_mem.mpr ⟨y, hy⟩
  have hdom₂ : ∀ y : N, (i.inv.toFun y).Dom := fun y ↦ by
    have hy : y ∈ _root_.PFun.id N y := Part.mem_some y
    rw [← hcomp₂, PFun.mem_comp] at hy
    obtain ⟨x, hx, _⟩ := hy
    exact Part.dom_iff_mem.mpr ⟨x, hx⟩
  let e : M ≃ N :=
    { toFun := fun x ↦ (i.hom.toFun x).get (hdom₁ x)
      invFun := fun y ↦ (i.inv.toFun y).get (hdom₂ y)
      left_inv := fun x ↦ by
        have hx :
            (i.inv.toFun ((i.hom.toFun x).get (hdom₁ x))).get (hdom₂ _) ∈ _root_.PFun.id M x := by
          rw [← hcomp₁, PFun.mem_comp]
          exact ⟨(i.hom.toFun x).get (hdom₁ x), Part.get_mem _, Part.get_mem _⟩
        simpa using hx
      right_inv := fun y ↦ by
        have hy :
            (i.hom.toFun ((i.inv.toFun y).get (hdom₂ y))).get (hdom₁ _) ∈ _root_.PFun.id N y := by
          rw [← hcomp₂, PFun.mem_comp]
          exact ⟨(i.inv.toFun y).get (hdom₂ y), Part.get_mem _, Part.get_mem _⟩
        simpa using hy }
  have hlift : _root_.PFun.lift e = i.hom.toFun := by
    ext x y
    simp only [_root_.PFun.coe_val, Part.mem_some_iff]
    exact Part.eq_get_iff_mem (hdom₁ x)
  refine ⟨e, ?_⟩
  rw [← isHom_iff, isHom_def, hlift]
  exact i.hom.isPartialHom

/-- Equivalence between `PartialMagma.Equiv M N` and categorical isomorphisms `M ≅ N`. -/
def equivIsoIso (M N : PartialMagma.{u}) : Equiv M N ≃ (M ≅ N) where
  toFun e := e.toIso
  invFun i := isoToEquiv i
  left_inv e := by
    ext x
    exact Part.get_eq_of_mem (by simp : e x ∈ (e.toIso.hom.toFun x)) (by simp)
  right_inv i := by
    ext : 1
    apply hom_ext
    ext x y
    dsimp [Equiv.toIso, Equiv.toHom_toFun, isoToEquiv]
    simp only [Part.mem_some_iff]
    exact Part.eq_get_iff_mem _

@[simp]
theorem equivIsoIso_apply (M N : PartialMagma.{u}) (e : Equiv M N) :
    equivIsoIso M N e = e.toIso := by
  rfl

@[simp]
theorem equivIsoIso_symm_apply (M N : PartialMagma.{u}) (i : M ≅ N) :
    (equivIsoIso M N).symm i = isoToEquiv i := by
  rfl

/-- A morphism `f : M ⟶ N` in `PartialMagma` is an isomorphism if and only if its underlying
partial function is the lift of some `PartialMagma.Equiv M N`. -/
theorem isIso_iff_exists_equiv {M N : PartialMagma.{u}} (f : M ⟶ N) :
    IsIso f ↔ ∃ e : Equiv M N, f.toFun = _root_.PFun.lift e := by
  constructor
  · intro _
    refine ⟨isoToEquiv (asIso f), ?_⟩
    have hinv := congrArg (fun i : M ≅ N ↦ i.hom.toFun) ((equivIsoIso M N).right_inv (asIso f))
    dsimp [equivIsoIso] at hinv
    exact hinv.symm
  · rintro ⟨e, hlift⟩
    have hf : f = e.toHom := Hom.ext hlift
    rw [hf]
    exact e.toIso.isIso_hom

end IsoAndInvertibility

end PartialMagma

/-! ### 7. Equivalence of isomorphisms between `MagmaCat` and `PartialMagma` -/

namespace MagmaCat

/-- Isomorphisms `X ≅ Y` in `MagmaCat` correspond bijectively to isomorphisms between their
`toPartialMagma` images in `PartialMagma`. -/
def ofTotalIsoEquiv (X Y : _root_.MagmaCat.{u}) :
    (X ≅ Y) ≃ (toPartialMagma.obj X ≅ toPartialMagma.obj Y) :=
  let e₁ : (X ≅ Y) ≃ (X ≃* Y) :=
    (_root_.mulEquivIsoMagmaIso (X := X) (Y := Y)).toEquiv.symm
  let e₂ : (X ≃* Y) ≃ (PartialMagma.ofTotal X ≅ PartialMagma.ofTotal Y) :=
    (ofTotalMulEquivEquiv X Y).trans
      (PartialMagma.equivIsoIso (PartialMagma.ofTotal X) (PartialMagma.ofTotal Y))
  e₁.trans e₂

@[simp]
theorem ofTotalIsoEquiv_apply (X Y : _root_.MagmaCat.{u}) (e : X ≅ Y) :
    ofTotalIsoEquiv X Y e = (ofTotalMulEquivEquiv X Y e.magmaCatIsoToMulEquiv).toIso := by
  rfl

@[simp]
theorem ofTotalIsoEquiv_symm_apply (X Y : _root_.MagmaCat.{u})
    (i : toPartialMagma.obj X ≅ toPartialMagma.obj Y) :
    (ofTotalIsoEquiv X Y).symm i =
      ((ofTotalMulEquivEquiv X Y).symm (PartialMagma.isoToEquiv i)).toMagmaCatIso := by
  rfl

/-- `PaperLib.MagmaCat.toPartialMagma` reflects isomorphisms. -/
instance instReflectsIsomorphismsToPartialMagma : toPartialMagma.{u}.ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    rw [PartialMagma.isIso_iff_exists_equiv] at hf
    obtain ⟨e, he⟩ := hf
    have he' : ((toPartialMagma.map f).toFun : X →. Y) = _root_.PFun.lift (e : X → Y) := he
    rw [toPartialMagma_map_toFun] at he'
    have hfun : (f : X → Y) = (e : X → Y) := _root_.PFun.lift_injective he'
    rw [isIso_iff_bijective, hfun]
    exact e.toEquiv.bijective

end MagmaCat

/-! ### 8. Separation and sharpness counterexamples -/

namespace PartialMagma

/-- Weak partial homomorphisms are not closed under `PFun.comp`, even for total identity maps on
nontrivial (`Bool`) partial magmas. -/
theorem not_closed_comp_isWeakPartialHom :
    ∃ (M N P : PartialMagma.{0}) (α : M →. N) (β : N →. P),
      M.IsWeakPartialHom N α ∧ N.IsWeakPartialHom P β ∧ ¬ M.IsWeakPartialHom P (β.comp α) := by
  let M : PartialMagma.{0} := PartialMagma.of Bool (fun _ ↦ Part.some false)
  let N : PartialMagma.{0} := PartialMagma.of Bool (fun _ ↦ Part.none)
  let P : PartialMagma.{0} := PartialMagma.of Bool (fun _ ↦ Part.some true)
  let α : M →. N := _root_.PFun.id Bool
  let β : N →. P := _root_.PFun.id Bool
  refine ⟨M, N, P, α, β, ?_, ?_, ?_⟩
  · rw [isWeakPartialHom_iff]
    intro _ _ _ _ _ _ _ _ _ _ _ hz₂
    exact (Part.notMem_none _ hz₂).elim
  · rw [isWeakPartialHom_iff]
    intro _ _ _ hw
    exact (Part.notMem_none _ hw).elim
  · rw [isWeakPartialHom_iff]
    intro h
    have hcomp : false ∈ (β.comp α) false :=
      PFun.mem_comp.mpr ⟨false, Part.mem_some false, Part.mem_some false⟩
    have hft : false = true :=
      h false false false (Part.mem_some false) false hcomp
        false hcomp false hcomp true (Part.mem_some true)
    cases hft

end PartialMagma

end PaperLib
