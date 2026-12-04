module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.Set.Finite.Basic

/-!
# Incidence Geometries, Hypertopes, and Coset Geometries

Foundational theory of Tits--Buekenhout incidence geometries, flags, chambers, residues, residual
connectedness, thinness, flag-transitivity, regular hypertopes, and coset geometries attached to
groups with families of parabolic subgroups.

## Main declarations

* `IncidenceGeometry`, `IncidenceGeometry.IsFlag`, `IncidenceGeometry.IsChamber`,
  `IncidenceGeometry.IsChamberComplete`, `IncidenceGeometry.isChamberComplete_iff_exists_chamber`:
  incidence geometries over arbitrary type sets, flags, full-type chambers, and chamber
  completeness.
* `IncidenceGeometry.residue`, `IncidenceGeometry.incidenceGraph`,
  `IncidenceGeometry.IsResiduallyConnected`,
  `IncidenceGeometry.IsResiduallyConnected.isChamberComplete`,
  `IncidenceGeometry.IsPanel`, `IncidenceGeometry.IsThin`: flag residues, incidence graphs,
  residual connectedness, cotype-$1$ panels, and thinness.
* `IncidenceGeometry.Aut`, `IncidenceGeometry.Equiv`, `IncidenceGeometry.Equiv.autMulEquiv`,
  `IncidenceGeometry.IsFlagTransitive`, `IncidenceGeometry.IsRegularHypertope`: type-preserving
  automorphism groups, carrier-and-type equivalences with full property transfers,
  flag-transitivity, and regular hypertopes.
* `CosetGeometry`, `CosetGeometry.Element`, `CosetGeometry.toIncidenceGeometry`,
  `CosetGeometry.subParabolic`, `CosetGeometry.leftActionHom`, `CosetGeometry.baseFlag`,
  `CosetGeometry.baseChamber`: coset geometries $\Gamma(B; (B_i)_{i \in I})$, parabolic
  intersections $B_J = \bigcap_{i \in J} B_i$, left-action homomorphisms, and standard base flags
  and chambers.
* `CosetGeometry.IsFlagTransitive`, `CosetGeometry.isFlagTransitive_mp`,
  `CosetGeometry.isFlagTransitive_of_mul_inter`, `CosetGeometry.isFlagTransitive_iff_mul_inter`:
  coset flag-transitivity and the Tits--Buekenhout--Dehon--Leemans parabolic intersection
  criterion.
* `CosetGeometry.IsFaithful`, `CosetGeometry.IsRegularHypertope`, `CosetGeometry.quotient`,
  `CosetGeometry.Iso`: faithful actions, coset regular hypertopes, kernel quotients, and coset
  geometry isomorphisms.

## Source correspondence

* Incidence geometries, residues, thinness, and regular hypertopes (`def:cg-incidence-system`,
  `def:cg-residues-connectivity`, `prop:cg-residual-connectivity`, `def:cg-automorphisms`):
  `IncidenceGeometry`, `IncidenceGeometry.IsFlag`, `IncidenceGeometry.IsChamber`,
  `IncidenceGeometry.IsChamberComplete`, `IncidenceGeometry.isChamberComplete_iff_exists_chamber`,
  `IncidenceGeometry.residue`, `IncidenceGeometry.incidenceGraph`,
  `IncidenceGeometry.IsResiduallyConnected`,
  `IncidenceGeometry.IsResiduallyConnected.isChamberComplete`,
  `IncidenceGeometry.IsPanel`, `IncidenceGeometry.IsThin`, `IncidenceGeometry.Aut`,
  `IncidenceGeometry.Equiv`, `IncidenceGeometry.IsFlagTransitive`,
  `IncidenceGeometry.IsRegularHypertope`.
* Coset geometries and Tits's flag-transitivity theorem (`def:cg-coset-system`, `thm:coset-ft`):
  `CosetGeometry`, `CosetGeometry.toIncidenceGeometry`, `CosetGeometry.subParabolic`,
  `CosetGeometry.leftActionHom`, `CosetGeometry.baseFlag`, `CosetGeometry.baseChamber`,
  `CosetGeometry.IsFlagTransitive`, `CosetGeometry.isFlagTransitive_mp`,
  `CosetGeometry.isFlagTransitive_of_mul_inter`, `CosetGeometry.isFlagTransitive_iff_mul_inter`,
  `CosetGeometry.IsFaithful`, `CosetGeometry.IsRegularHypertope`, `CosetGeometry.quotient`,
  `CosetGeometry.Iso`.
-/

public section

open scoped Pointwise

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace PaperLib.DiagramGeometry

/- `incSet` uses `Set (Element × Element)` rather than `Element → Element → Prop` because
`linter.structurePropField` forbids `... → Prop`-valued structure fields; `IncidenceGeometry.inc`
exposes the canonical binary incidence predicate. -/
/-- A Tits--Buekenhout **incidence geometry** (pregeometry) consists of a carrier `Element`,
a type set `TypeIdx`, a type assignment `type : Element → TypeIdx`, and a reflexive, symmetric
incidence relation `inc` such that distinct incident elements have distinct types. -/
structure IncidenceGeometry where
  /-- The carrier type of elements of the incidence geometry. -/
  Element : Type*
  /-- The index type of element types. -/
  TypeIdx : Type*
  /-- The underlying set of incident element pairs. -/
  incSet : Set (Element × Element)
  /-- The type map assigning a type index to each element. -/
  type : Element → TypeIdx
  /-- Incidence is reflexive. -/
  inc_refl' : ∀ x, (x, x) ∈ incSet
  /-- Incidence is symmetric. -/
  inc_symm' : ∀ {x y}, (x, y) ∈ incSet → (y, x) ∈ incSet
  /-- Distinct incident elements have distinct types. -/
  type_ne_of_inc' : ∀ {x y}, x ≠ y → (x, y) ∈ incSet → type x ≠ type y

namespace IncidenceGeometry

section Basic

variable (Γ : IncidenceGeometry)

/-- The incidence relation between elements of `Γ`. -/
@[expose] def inc (x y : Γ.Element) : Prop := (x, y) ∈ Γ.incSet

/-- Incidence is reflexive. -/
theorem inc_refl (x : Γ.Element) : Γ.inc x x := Γ.inc_refl' x

/-- Incidence is symmetric. -/
theorem inc_symm {x y : Γ.Element} (h : Γ.inc x y) : Γ.inc y x := Γ.inc_symm' h

/-- Distinct incident elements have distinct types. -/
theorem type_ne_of_inc {x y : Γ.Element} (hne : x ≠ y) (h : Γ.inc x y) :
    Γ.type x ≠ Γ.type y :=
  Γ.type_ne_of_inc' hne h

/-- Reflexivity of incidence in `simp`-normal form. -/
@[simp] theorem inc_self (x : Γ.Element) : Γ.inc x x := Γ.inc_refl x

/-- Symmetry equivalence for incidence. -/
theorem inc_comm {x y : Γ.Element} : Γ.inc x y ↔ Γ.inc y x := ⟨Γ.inc_symm, Γ.inc_symm⟩

/-- Incident elements of the same type are equal. -/
theorem eq_of_type_eq_of_inc {x y : Γ.Element} (ht : Γ.type x = Γ.type y) (hinc : Γ.inc x y) :
    x = y :=
  by_contra fun hne ↦ Γ.type_ne_of_inc hne hinc ht

/-- The type map is injective on any set of pairwise incident elements. -/
theorem injOn_type_of_pairwise_inc {F : Set Γ.Element} (hF : F.Pairwise Γ.inc) :
    F.InjOn Γ.type :=
  fun _ hx _ hy ht ↦ by_contra fun hne ↦ Γ.type_ne_of_inc hne (hF hx hy hne) ht

/-- A **flag** in an incidence geometry `Γ` is a set of pairwise incident elements. -/
@[expose] def IsFlag (F : Set Γ.Element) : Prop := F.Pairwise Γ.inc

/-- Unfolding characterization of `Γ.IsFlag`. -/
theorem isFlag_iff (F : Set Γ.Element) :
    Γ.IsFlag F ↔ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Γ.inc x y := Iff.rfl

/-- The empty set is a flag. -/
@[simp] theorem isFlag_empty : Γ.IsFlag ∅ := Set.pairwise_empty _

/-- Every singleton set is a flag. -/
@[simp] theorem isFlag_singleton (x : Γ.Element) : Γ.IsFlag {x} := Set.pairwise_singleton _ _

variable {Γ}

/-- Every subset of a flag is a flag. -/
theorem IsFlag.subset {F₁ F₂ : Set Γ.Element} (h : Γ.IsFlag F₂) (hsub : F₁ ⊆ F₂) :
    Γ.IsFlag F₁ := h.mono hsub

/-- The type map is injective on any flag. -/
theorem IsFlag.injOn_type {F : Set Γ.Element} (h : Γ.IsFlag F) : F.InjOn Γ.type :=
  Γ.injOn_type_of_pairwise_inc h

/-- Characterization of when inserting an element into a set yields a flag. -/
theorem isFlag_insert {x : Γ.Element} {F : Set Γ.Element} :
    Γ.IsFlag (insert x F) ↔ Γ.IsFlag F ∧ ∀ y ∈ F, Γ.inc x y := by
  refine ⟨fun h ↦ ⟨h.mono (Set.subset_insert x F), fun y hy ↦ ?_⟩,
    fun ⟨hF, hx⟩ y hy z hz hyz ↦ ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · exact Γ.inc_refl x
    · exact h (Set.mem_insert x F) (Set.mem_insert_of_mem x hy) hne
  · rcases Set.mem_insert_iff.mp hy with rfl | hyF <;>
      rcases Set.mem_insert_iff.mp hz with rfl | hzF
    · exact absurd rfl hyz
    · exact hx z hzF
    · exact Γ.inc_symm (hx y hyF)
    · exact hF hyF hzF hyz

private lemma eq_of_mem_flag_of_type_eq {F : Set Γ.Element} (hF : Γ.IsFlag F)
    {x y : Γ.Element} (hx : x ∈ F) (hy : y ∈ F) (ht : Γ.type x = Γ.type y) : x = y := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · exact absurd ht (Γ.type_ne_of_inc hne (hF hx hy hne))

variable (Γ)

/-- A **chamber** of an incidence geometry `Γ` is a flag whose type image is all of `Γ.TypeIdx`. -/
@[expose] def IsChamber (C : Set Γ.Element) : Prop := Γ.IsFlag C ∧ Γ.type '' C = Set.univ

/-- Unfolding characterization of `Γ.IsChamber`. -/
@[simp] theorem isChamber_iff (C : Set Γ.Element) :
    Γ.IsChamber C ↔ Γ.IsFlag C ∧ Γ.type '' C = Set.univ := Iff.rfl

variable {Γ}

/-- Every chamber is a flag. -/
theorem IsChamber.isFlag {C : Set Γ.Element} (h : Γ.IsChamber C) : Γ.IsFlag C := h.1

/-- A chamber meets every type in `Γ.TypeIdx`. -/
theorem IsChamber.exists_mem_type {C : Set Γ.Element} (h : Γ.IsChamber C) (i : Γ.TypeIdx) :
    ∃ x ∈ C, Γ.type x = i := by
  simpa [Set.ext_iff] using Set.ext_iff.mp h.2 i

/-- Every chamber is a maximal flag with respect to set inclusion. -/
theorem IsChamber.maximal {C : Set Γ.Element} (hC : Γ.IsChamber C) {F : Set Γ.Element}
    (hF : Γ.IsFlag F) (hCF : C ⊆ F) : F = C := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) hCF
  obtain ⟨y, hyC, hyx⟩ := hC.exists_mem_type (Γ.type x)
  exact eq_of_mem_flag_of_type_eq hF hx (hCF hyC) hyx.symm ▸ hyC

variable (Γ)

/-- An incidence geometry `Γ` is **chamber-complete** (a full geometry over `Γ.TypeIdx`) if every
maximal flag is a chamber. -/
@[expose] def IsChamberComplete : Prop :=
  ∀ F : Set Γ.Element, Γ.IsFlag F →
    (∀ F' : Set Γ.Element, Γ.IsFlag F' → F ⊆ F' → F' = F) → Γ.type '' F = Set.univ

/-- Unfolding characterization of `Γ.IsChamberComplete`. -/
theorem isChamberComplete_iff :
    Γ.IsChamberComplete ↔ ∀ F : Set Γ.Element, Γ.IsFlag F →
      (∀ F' : Set Γ.Element, Γ.IsFlag F' → F ⊆ F' → F' = F) → Γ.type '' F = Set.univ :=
  Iff.rfl

/-- When `Γ.TypeIdx` is finite, `Γ` is chamber-complete if and only if every flag is contained in
a chamber. -/
theorem isChamberComplete_iff_exists_chamber [Finite Γ.TypeIdx] :
    Γ.IsChamberComplete ↔ ∀ F : Set Γ.Element, Γ.IsFlag F →
      ∃ C : Set Γ.Element, Γ.IsChamber C ∧ F ⊆ C := by
  refine ⟨fun hG F hF ↦ ?_, fun h F hF hmax ↦ ?_⟩
  · let S := {F' : Set Γ.Element // Γ.IsFlag F' ∧ F ⊆ F'}
    let T : Set (Set Γ.TypeIdx) := Set.range fun F' : S ↦ Γ.type '' F'.1
    have hT : T.Finite := Set.finite_univ.subset (Set.subset_univ _)
    obtain ⟨_, ⟨⟨C, hC_flag, hFC⟩, rfl⟩, hmaxT⟩ :=
      hT.exists_maximal ⟨Γ.type '' F, ⟨⟨F, hF, Set.Subset.rfl⟩, rfl⟩⟩
    refine ⟨C, ⟨hC_flag, hG C hC_flag fun F' hF' hCF' ↦ ?_⟩, hFC⟩
    have hty_eq : Γ.type '' C = Γ.type '' F' :=
      Set.Subset.antisymm (Set.image_mono hCF')
        (hmaxT ⟨⟨F', hF', hFC.trans hCF'⟩, rfl⟩ (Set.image_mono hCF'))
    refine Set.Subset.antisymm (fun x hx ↦ ?_) hCF'
    obtain ⟨y, hyC, hyx⟩ := (hty_eq ▸ Set.mem_image_of_mem Γ.type hx : Γ.type x ∈ Γ.type '' C)
    exact eq_of_mem_flag_of_type_eq hF' hx (hCF' hyC) hyx.symm ▸ hyC
  · obtain ⟨C, hC, hFC⟩ := h F hF
    rw [← hmax C hC.isFlag hFC]
    exact hC.2

/-- The **residue** `Γ_F` of a subset `F` in `Γ`, consisting of all elements outside `F` incident
to every element of `F`, with type set `Γ.TypeIdx \ Γ.type '' F`. -/
@[expose, reducible] def residue (F : Set Γ.Element) : IncidenceGeometry where
  Element := {x : Γ.Element // x ∉ F ∧ ∀ y ∈ F, Γ.inc x y}
  TypeIdx := {i : Γ.TypeIdx // i ∉ Γ.type '' F}
  incSet := {p | Γ.inc p.fst.val p.snd.val}
  type x := ⟨Γ.type x.1, fun ⟨y, hyF, hyx⟩ ↦
    x.2.1 (Γ.eq_of_type_eq_of_inc hyx.symm (x.2.2 y hyF) ▸ hyF)⟩
  inc_refl' x := Γ.inc_refl x.1
  inc_symm' h := Γ.inc_symm h
  type_ne_of_inc' hne hinc hty :=
    False.elim (Γ.type_ne_of_inc (Subtype.coe_ne_coe.mpr hne) hinc (Subtype.ext_iff.mp hty))

/-- Underlying type index of an element in `Γ.residue F`. -/
@[simp] theorem residue_type_coe (F : Set Γ.Element) (x : (Γ.residue F).Element) :
    ((Γ.residue F).type x : Γ.TypeIdx) = Γ.type x.1 := rfl

/-- Incidence in `Γ.residue F` agrees with incidence in `Γ`. -/
@[simp] theorem residue_inc_iff (F : Set Γ.Element) (x y : (Γ.residue F).Element) :
    (Γ.residue F).inc x y ↔ Γ.inc x.1 y.1 := Iff.rfl

/-- The **incidence graph** of `Γ`, whose vertices are `Γ.Element` and whose edges join distinct
incident elements. -/
@[expose] def incidenceGraph : SimpleGraph Γ.Element where
  Adj x y := x ≠ y ∧ Γ.inc x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Γ.inc_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `Γ.incidenceGraph`. -/
@[simp] theorem incidenceGraph_adj (x y : Γ.Element) :
    Γ.incidenceGraph.Adj x y ↔ x ≠ y ∧ Γ.inc x y := Iff.rfl

/-- An incidence geometry `Γ` is **residually connected** if for every flag `F`, any nonempty
residue type set is inhabited by a residue element and every residue with at least two types has a
preconnected (hence connected) incidence graph. -/
@[expose] def IsResiduallyConnected : Prop :=
  ∀ F : Set Γ.Element, Γ.IsFlag F →
    (Nonempty (Γ.residue F).TypeIdx → Nonempty (Γ.residue F).Element) ∧
    (Nontrivial (Γ.residue F).TypeIdx → (Γ.residue F).incidenceGraph.Preconnected)

/-- Unfolding characterization of `Γ.IsResiduallyConnected`. -/
theorem isResiduallyConnected_iff :
    Γ.IsResiduallyConnected ↔
      ∀ F : Set Γ.Element, Γ.IsFlag F →
        (Nonempty (Γ.residue F).TypeIdx → Nonempty (Γ.residue F).Element) ∧
        (Nontrivial (Γ.residue F).TypeIdx → (Γ.residue F).incidenceGraph.Preconnected) :=
  Iff.rfl

variable {Γ}

/-- Every residually connected incidence geometry is chamber-complete. -/
theorem IsResiduallyConnected.isChamberComplete (hrc : Γ.IsResiduallyConnected) :
    Γ.IsChamberComplete := by
  intro F hF hmax
  by_contra hne
  have hex : ∃ i : Γ.TypeIdx, i ∉ Γ.type '' F := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨x⟩ := (hrc F hF).1 ⟨⟨i, hi⟩⟩
  have heq := hmax (insert x.1 F) (isFlag_insert.mpr ⟨hF, x.2.2⟩) (Set.subset_insert x.1 F)
  exact x.2.1 ((Set.ext_iff.mp heq x.1).mp (Set.mem_insert x.1 F))

variable (Γ)

/-- A **panel** in `Γ` is a flag of cotype `1`, i.e., missing a unique type `i : Γ.TypeIdx`. -/
@[expose] def IsPanel (P : Set Γ.Element) : Prop :=
  Γ.IsFlag P ∧ ∃ i : Γ.TypeIdx, Γ.type '' P = {i}ᶜ

/-- Unfolding characterization of `Γ.IsPanel`. -/
theorem isPanel_iff (P : Set Γ.Element) :
    Γ.IsPanel P ↔ Γ.IsFlag P ∧ ∃ i : Γ.TypeIdx, Γ.type '' P = {i}ᶜ := Iff.rfl

/-- An incidence geometry `Γ` is **thin** if every panel is contained in exactly `2` chambers. -/
@[expose] def IsThin : Prop :=
  ∀ P : Set Γ.Element, Γ.IsPanel P → {C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C}.encard = 2

/-- Unfolding characterization of `Γ.IsThin`. -/
theorem isThin_iff :
    Γ.IsThin ↔ ∀ P : Set Γ.Element, Γ.IsPanel P →
      {C : Set Γ.Element | Γ.IsChamber C ∧ P ⊆ C}.encard = 2 :=
  Iff.rfl

end Basic

section AutAndEquiv

/-- Type-preserving incidence automorphisms of an incidence geometry `Γ`. -/
@[ext] structure Aut (Γ : IncidenceGeometry) where
  /-- The underlying bijection on `Γ.Element`. -/
  toEquiv : Γ.Element ≃ Γ.Element
  /-- Preservation of element types. -/
  type_apply : ∀ x, Γ.type (toEquiv x) = Γ.type x
  /-- Preservation and reflection of incidence. -/
  inc_iff : ∀ {x y}, Γ.inc (toEquiv x) (toEquiv y) ↔ Γ.inc x y

namespace Aut

variable {Γ : IncidenceGeometry}

instance instEquivLike : EquivLike Γ.Aut Γ.Element Γ.Element where
  coe φ := φ.toEquiv
  inv φ := φ.toEquiv.symm
  left_inv φ := φ.toEquiv.left_inv
  right_inv φ := φ.toEquiv.right_inv
  coe_injective' _ _ h _ := Aut.ext (Equiv.coe_fn_injective h)

/-- Type preservation under `Aut` application. -/
@[simp] theorem type_coe (φ : Γ.Aut) (x : Γ.Element) : Γ.type (φ x) = Γ.type x :=
  φ.type_apply x

/-- Incidence preservation under `Aut` application. -/
@[simp] theorem inc_coe_iff (φ : Γ.Aut) (x y : Γ.Element) : Γ.inc (φ x) (φ y) ↔ Γ.inc x y :=
  φ.inc_iff

/-- Group structure on `Γ.Aut` with multiplication `(φ * ψ) x = φ (ψ x)`. -/
instance instGroup : Group Γ.Aut where
  one := ⟨Equiv.refl _, fun _ ↦ rfl, Iff.rfl⟩
  mul φ ψ := ⟨ψ.toEquiv.trans φ.toEquiv,
    fun x ↦ (φ.type_apply (ψ.toEquiv x)).trans (ψ.type_apply x),
    fun {x y} ↦ φ.inc_iff.trans ψ.inc_iff⟩
  inv φ := ⟨φ.toEquiv.symm,
    fun x ↦ by simpa using (φ.type_apply (φ.toEquiv.symm x)).symm,
    fun {x y} ↦ by simpa using (φ.inc_iff (x := φ.toEquiv.symm x) (y := φ.toEquiv.symm y)).symm⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel φ := Aut.ext (Equiv.ext φ.toEquiv.symm_apply_apply)

/-- Underlying bijection of the identity automorphism. -/
@[simp] theorem toEquiv_one : (1 : Γ.Aut).toEquiv = Equiv.refl _ := rfl

/-- Underlying bijection of a product of automorphisms. -/
@[simp] theorem toEquiv_mul (φ ψ : Γ.Aut) : (φ * ψ).toEquiv = ψ.toEquiv.trans φ.toEquiv := rfl

/-- Underlying bijection of the inverse automorphism. -/
@[simp] theorem toEquiv_inv (φ : Γ.Aut) : (φ⁻¹).toEquiv = φ.toEquiv.symm := rfl

/-- Identity automorphism acts as the identity map. -/
@[simp] theorem one_apply (x : Γ.Element) : (1 : Γ.Aut) x = x := rfl

/-- Multiplication in `Γ.Aut` acts by composition `(φ * ψ) x = φ (ψ x)`. -/
@[simp] theorem mul_apply (φ ψ : Γ.Aut) (x : Γ.Element) : (φ * ψ) x = φ (ψ x) := rfl

/-- Inversion in `Γ.Aut` acts by the inverse bijection. -/
@[simp] theorem inv_apply (φ : Γ.Aut) (x : Γ.Element) : (φ⁻¹) x = φ.toEquiv.symm x := rfl

/-- Left inverse cancellation for `Γ.Aut` application. -/
theorem inv_apply_self (φ : Γ.Aut) (x : Γ.Element) : φ⁻¹ (φ x) = x :=
  φ.toEquiv.symm_apply_apply x

/-- Right inverse cancellation for `Γ.Aut` application. -/
theorem apply_inv_self (φ : Γ.Aut) (x : Γ.Element) : φ (φ⁻¹ x) = x :=
  φ.toEquiv.apply_symm_apply x

/-- Natural left group action of `Γ.Aut` on `Γ.Element`. -/
instance instMulAction : MulAction Γ.Aut Γ.Element where
  smul φ x := φ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Scalar multiplication by `Γ.Aut` is function application. -/
theorem smul_def (φ : Γ.Aut) (x : Γ.Element) : φ • x = φ x := rfl

/-- Automorphisms preserve the type image of any subset of elements. -/
@[simp] theorem type_image (φ : Γ.Aut) (F : Set Γ.Element) :
    Γ.type '' (φ '' F) = Γ.type '' F := by
  ext i; simp [Set.mem_image]

/-- Automorphisms preserve flags. -/
@[simp] theorem isFlag_image (φ : Γ.Aut) {F : Set Γ.Element} :
    Γ.IsFlag (φ '' F) ↔ Γ.IsFlag F := by
  refine ⟨fun h _ hx _ hy hne ↦ φ.inc_iff.mp (h ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
      (φ.toEquiv.injective.ne hne)),
    fun h _ hx _ hy hne ↦ ?_⟩
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact φ.inc_iff.mpr (h hx' hy' (fun hxy ↦ hne (congrArg φ hxy)))

/-- Automorphisms preserve chambers. -/
theorem isChamber_image (φ : Γ.Aut) {C : Set Γ.Element} :
    Γ.IsChamber (φ '' C) ↔ Γ.IsChamber C := by
  simp [IsChamber]

end Aut

/-- Isomorphisms (equivalences) between two incidence geometries `Γ₁` and `Γ₂`. -/
@[ext] structure Equiv (Γ₁ : IncidenceGeometry.{u₁, v₁}) (Γ₂ : IncidenceGeometry.{u₂, v₂}) where
  /-- The underlying bijection on elements. -/
  toEquiv : Γ₁.Element ≃ Γ₂.Element
  /-- The underlying bijection on type indices. -/
  typeEquiv : Γ₁.TypeIdx ≃ Γ₂.TypeIdx
  /-- Equivariance of the type assignment. -/
  type_apply : ∀ x, Γ₂.type (toEquiv x) = typeEquiv (Γ₁.type x)
  /-- Preservation and reflection of incidence. -/
  inc_iff : ∀ {x y}, Γ₂.inc (toEquiv x) (toEquiv y) ↔ Γ₁.inc x y

namespace Equiv

instance instCoeFun {Γ₁ : IncidenceGeometry.{u₁, v₁}} {Γ₂ : IncidenceGeometry.{u₂, v₂}} :
    CoeFun (Γ₁.Equiv Γ₂) (fun _ ↦ Γ₁.Element → Γ₂.Element) :=
  ⟨fun e ↦ e.toEquiv⟩

/-- Identity equivalence of an incidence geometry. -/
@[expose] def refl (Γ : IncidenceGeometry) : Γ.Equiv Γ where
  toEquiv := _root_.Equiv.refl _
  typeEquiv := _root_.Equiv.refl _
  type_apply _ := rfl
  inc_iff := Iff.rfl

/-- Inverse of an incidence geometry equivalence. -/
@[expose] def symm {Γ₁ : IncidenceGeometry.{u₁, v₁}} {Γ₂ : IncidenceGeometry.{u₂, v₂}}
    (e : Γ₁.Equiv Γ₂) : Γ₂.Equiv Γ₁ where
  toEquiv := e.toEquiv.symm
  typeEquiv := e.typeEquiv.symm
  type_apply y := by
    have h := congrArg e.typeEquiv.symm (e.type_apply (e.toEquiv.symm y))
    simpa using h.symm
  inc_iff {x y} := by
    simpa using (e.inc_iff (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)).symm

/-- Composition of two incidence geometry equivalences. -/
@[expose] def trans {Γ₁ : IncidenceGeometry.{u₁, v₁}} {Γ₂ : IncidenceGeometry.{u₂, v₂}}
    {Γ₃ : IncidenceGeometry.{u₃, v₃}} (e₁ : Γ₁.Equiv Γ₂) (e₂ : Γ₂.Equiv Γ₃) : Γ₁.Equiv Γ₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  typeEquiv := e₁.typeEquiv.trans e₂.typeEquiv
  type_apply x := by simp [e₁.type_apply, e₂.type_apply]
  inc_iff := by simp [e₁.inc_iff, e₂.inc_iff]

section Transfer

variable {Γ₁ : IncidenceGeometry.{u₁, v₁}} {Γ₂ : IncidenceGeometry.{u₂, v₂}}

@[simp] theorem symm_apply (e : Γ₁.Equiv Γ₂) (y : Γ₂.Element) :
    e.symm y = e.toEquiv.symm y := rfl

theorem apply_symm_apply (e : Γ₁.Equiv Γ₂) (y : Γ₂.Element) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

theorem symm_apply_apply (e : Γ₁.Equiv Γ₂) (x : Γ₁.Element) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp] theorem type_coe (e : Γ₁.Equiv Γ₂) (x : Γ₁.Element) :
    Γ₂.type (e x) = e.typeEquiv (Γ₁.type x) := e.type_apply x

@[simp] theorem inc_coe_iff (e : Γ₁.Equiv Γ₂) (x y : Γ₁.Element) :
    Γ₂.inc (e x) (e y) ↔ Γ₁.inc x y := e.inc_iff

@[simp] theorem type_image (e : Γ₁.Equiv Γ₂) (F : Set Γ₁.Element) :
    Γ₂.type '' (e '' F) = e.typeEquiv '' (Γ₁.type '' F) := by
  ext j
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxj⟩ ↦ ⟨Γ₁.type x, ⟨x, hx, rfl⟩, hxj ▸ (e.type_apply x).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hij⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, hij ▸ e.type_apply x⟩⟩

private lemma image_symm_image (e : Γ₁.Equiv Γ₂) (S : Set Γ₂.Element) :
    e '' (e.symm '' S) = S := by
  ext y
  refine ⟨fun ⟨_, ⟨y', hy', hyx⟩, hxy⟩ ↦ ?_,
    fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  rw [← hxy, ← hyx, e.apply_symm_apply]
  exact hy'

private lemma equiv_image_eq_univ_iff {α : Type u₁} {β : Type u₂} (f : α ≃ β) (s : Set α) :
    f '' s = Set.univ ↔ s = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun a ↦ ?_,
    fun h ↦ by rw [h, Set.image_univ, f.range_eq_univ]⟩
  have hmem : f a ∈ f '' s := h ▸ Set.mem_univ (f a)
  obtain ⟨a', ha', haa'⟩ := hmem
  exact f.injective haa' ▸ ha'

/-- Equivalences preserve flags. -/
@[simp] theorem isFlag_image (e : Γ₁.Equiv Γ₂) {F : Set Γ₁.Element} :
    Γ₂.IsFlag (e '' F) ↔ Γ₁.IsFlag F := by
  refine ⟨fun h _ hx _ hy hne ↦ e.inc_iff.mp (h ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
      (e.toEquiv.injective.ne hne)),
    fun h _ hx _ hy hne ↦ ?_⟩
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact e.inc_iff.mpr (h hx' hy' (fun hxy ↦ hne (congrArg e hxy)))

/-- Equivalences preserve chambers. -/
theorem isChamber_image (e : Γ₁.Equiv Γ₂) {C : Set Γ₁.Element} :
    Γ₂.IsChamber (e '' C) ↔ Γ₁.IsChamber C := by
  simp [IsChamber, equiv_image_eq_univ_iff]

/-- Equivalences preserve panels. -/
theorem isPanel_image (e : Γ₁.Equiv Γ₂) {P : Set Γ₁.Element} :
    Γ₂.IsPanel (e '' P) ↔ Γ₁.IsPanel P := by
  refine and_congr e.isFlag_image ⟨fun ⟨j, hj⟩ ↦ ⟨e.typeEquiv.symm j, ?_⟩,
    fun ⟨i, hi⟩ ↦ ⟨e.typeEquiv i, ?_⟩⟩
  · ext i
    simpa [e.typeEquiv.eq_symm_apply] using Set.ext_iff.mp hj (e.typeEquiv i)
  · ext j
    obtain ⟨i', rfl⟩ := e.typeEquiv.surjective j
    simpa using Set.ext_iff.mp hi i'

private theorem isChamberComplete_of_equiv {Γₐ : IncidenceGeometry.{u₁, v₁}}
    {Γ_b : IncidenceGeometry.{u₂, v₂}} (f : Γₐ.Equiv Γ_b) (h₁ : Γₐ.IsChamberComplete) :
    Γ_b.IsChamberComplete := by
  intro F₂ hF₂ hmax₂
  have hmax₁ : ∀ F₁', Γₐ.IsFlag F₁' → f.symm '' F₂ ⊆ F₁' → F₁' = f.symm '' F₂ := by
    intro F₁' hF₁' hsub
    have himg : F₂ ⊆ f '' F₁' := fun y hy ↦ ⟨f.symm y, hsub ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩
    have heq := hmax₂ (f '' F₁') (f.isFlag_image.mpr hF₁') himg
    ext x
    exact ⟨fun hx ↦ ⟨f x, (Set.ext_iff.mp heq (f x)).mp ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩,
      fun hx ↦ hsub hx⟩
  have huniv := h₁ (f.symm '' F₂) (f.symm.isFlag_image.mpr hF₂) hmax₁
  rw [← f.image_symm_image F₂, f.type_image, huniv, equiv_image_eq_univ_iff]

/-- Equivalences preserve chamber completeness. -/
theorem isChamberComplete_iff (e : Γ₁.Equiv Γ₂) :
    Γ₁.IsChamberComplete ↔ Γ₂.IsChamberComplete :=
  ⟨isChamberComplete_of_equiv e, isChamberComplete_of_equiv e.symm⟩

private theorem isThin_of_equiv {Γₐ : IncidenceGeometry.{u₁, v₁}} {Γ_b : IncidenceGeometry.{u₂, v₂}}
    (f : Γₐ.Equiv Γ_b) (hthin : Γₐ.IsThin) : Γ_b.IsThin := by
  intro P₂ hP₂
  have hsub_iff : ∀ C₁ : Set Γₐ.Element, P₂ ⊆ f '' C₁ ↔ f.symm '' P₂ ⊆ C₁ := fun C₁ ↦
    ⟨fun h x hx ↦ let ⟨y, hyP, hyx⟩ := hx; let ⟨x', hx'C, hx'y⟩ := h hyP
      (hyx ▸ hx'y ▸ f.symm_apply_apply x') ▸ hx'C,
     fun h y hy ↦ ⟨f.symm y, h ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩⟩
  have heq : {C₁ | Γₐ.IsChamber C₁ ∧ f.symm '' P₂ ⊆ C₁} ≃
      {C₂ | Γ_b.IsChamber C₂ ∧ P₂ ⊆ C₂} :=
    { toFun := fun C₁ ↦ ⟨f '' C₁.1, f.isChamber_image.mpr C₁.2.1, (hsub_iff C₁.1).mpr C₁.2.2⟩
      invFun := fun C₂ ↦ ⟨f.symm '' C₂.1, f.symm.isChamber_image.mpr C₂.2.1,
        Set.image_mono C₂.2.2⟩
      left_inv := fun C₁ ↦ Subtype.ext (f.symm.image_symm_image C₁.1)
      right_inv := fun C₂ ↦ Subtype.ext (f.image_symm_image C₂.1) }
  rw [← Set.encard_congr heq]
  exact hthin (f.symm '' P₂) (f.symm.isPanel_image.mpr hP₂)

/-- Equivalences preserve thinness. -/
theorem isThin_iff (e : Γ₁.Equiv Γ₂) : Γ₁.IsThin ↔ Γ₂.IsThin :=
  ⟨isThin_of_equiv e, isThin_of_equiv e.symm⟩

/-- Induced equivalence between residues `Γ₁.residue F` and `Γ₂.residue (e '' F)`. -/
@[expose] def residueEquiv (e : Γ₁.Equiv Γ₂) (F : Set Γ₁.Element) :
    (Γ₁.residue F).Equiv (Γ₂.residue (e '' F)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1,
        fun ⟨y, hyF, hyx⟩ ↦ x.2.1 (e.toEquiv.injective hyx ▸ hyF),
        fun z ⟨y, hyF, hyz⟩ ↦ hyz ▸ e.inc_iff.mpr (x.2.2 y hyF)⟩
      invFun := fun z ↦ ⟨e.symm z.1,
        fun hxF ↦ z.2.1 ⟨e.symm z.1, hxF, e.toEquiv.apply_symm_apply z.1⟩,
        fun y hyF ↦ e.inc_iff.mp (by
          simpa [e.toEquiv.apply_symm_apply] using z.2.2 (e y) ⟨y, hyF, rfl⟩)⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun z ↦ Subtype.ext (e.toEquiv.apply_symm_apply z.1) }
  typeEquiv :=
    { toFun := fun i ↦ ⟨e.typeEquiv i.1, fun h ↦ by
        rw [e.type_image] at h
        obtain ⟨j, hjF, hji⟩ := h
        exact i.2 (e.typeEquiv.injective hji ▸ hjF)⟩
      invFun := fun j ↦ ⟨e.typeEquiv.symm j.1, fun hiF ↦
        j.2 ((Set.ext_iff.mp (e.type_image F) j.1).mpr
          ⟨e.typeEquiv.symm j.1, hiF, e.typeEquiv.apply_symm_apply j.1⟩)⟩
      left_inv := fun i ↦ Subtype.ext (e.typeEquiv.symm_apply_apply i.1)
      right_inv := fun j ↦ Subtype.ext (e.typeEquiv.apply_symm_apply j.1) }
  type_apply x := Subtype.ext (e.type_apply x.1)
  inc_iff := e.inc_iff

/-- Induced graph isomorphism between incidence graphs `Γ₁.incidenceGraph` and
`Γ₂.incidenceGraph`. -/
@[expose] def incidenceGraphIso (e : Γ₁.Equiv Γ₂) : Γ₁.incidenceGraph ≃g Γ₂.incidenceGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [incidenceGraph_adj, e.toEquiv.injective.ne_iff, e.inc_iff]

private theorem preconnected_of_graphIso {V₁ : Type u₁} {V₂ : Type u₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (g : G₁ ≃g G₂) (h₁ : G₁.Preconnected) :
    G₂.Preconnected := fun u v ↦ by
  obtain ⟨w⟩ := h₁ (g.symm u) (g.symm v)
  exact ⟨by simpa using w.map g.toHom⟩

private theorem isResiduallyConnected_of_equiv {Γₐ : IncidenceGeometry.{u₁, v₁}}
    {Γ_b : IncidenceGeometry.{u₂, v₂}} (f : Γₐ.Equiv Γ_b) (hrc : Γₐ.IsResiduallyConnected) :
    Γ_b.IsResiduallyConnected := by
  intro F₂ hF₂
  let rEquiv := (f.symm.residueEquiv F₂).symm
  have h1 := hrc (f.symm '' F₂) (f.symm.isFlag_image.mpr hF₂)
  exact ⟨fun ⟨j⟩ ↦ ⟨rEquiv (Classical.choice (h1.1 ⟨rEquiv.typeEquiv.symm j⟩))⟩,
    fun _ ↦ preconnected_of_graphIso rEquiv.incidenceGraphIso
      (h1.2 rEquiv.typeEquiv.symm.injective.nontrivial)⟩

/-- Equivalences preserve residual connectedness. -/
theorem isResiduallyConnected_iff (e : Γ₁.Equiv Γ₂) :
    Γ₁.IsResiduallyConnected ↔ Γ₂.IsResiduallyConnected :=
  ⟨isResiduallyConnected_of_equiv e, isResiduallyConnected_of_equiv e.symm⟩

/-- Conjugation by an equivalence `e : Γ₁.Equiv Γ₂` induces a group isomorphism
`Γ₁.Aut ≃* Γ₂.Aut`. -/
@[expose] def autMulEquiv (e : Γ₁.Equiv Γ₂) : Γ₁.Aut ≃* Γ₂.Aut where
  toFun φ :=
    { toEquiv := (e.toEquiv.symm.trans φ.toEquiv).trans e.toEquiv
      type_apply := fun y ↦ by
        simp only [_root_.Equiv.trans_apply, e.type_apply, φ.type_apply]
        rw [← e.type_apply, e.toEquiv.apply_symm_apply]
      inc_iff := fun {x y} ↦ by
        simp only [_root_.Equiv.trans_apply, e.inc_iff, φ.inc_iff]
        rw [← e.inc_iff, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] }
  invFun ψ :=
    { toEquiv := (e.toEquiv.trans ψ.toEquiv).trans e.toEquiv.symm
      type_apply := fun x ↦ e.typeEquiv.injective (by
        simp only [_root_.Equiv.trans_apply]
        rw [← e.type_apply, e.toEquiv.apply_symm_apply, ψ.type_apply, e.type_apply])
      inc_iff := fun {x y} ↦ by
        simp only [_root_.Equiv.trans_apply]
        rw [← e.inc_iff, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply, ψ.inc_iff,
          e.inc_iff] }
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_mul' φ₁ φ₂ := by ext y; simp

/-- Evaluation of `e.autMulEquiv φ` on `y : Γ₂.Element`. -/
@[simp] theorem autMulEquiv_apply (e : Γ₁.Equiv Γ₂) (φ : Γ₁.Aut) (y : Γ₂.Element) :
    (e.autMulEquiv φ) y = e (φ (e.symm y)) := by
  change ((e.toEquiv.symm.trans φ.toEquiv).trans e.toEquiv) y = e (φ (e.symm y))
  rw [_root_.Equiv.trans_apply, _root_.Equiv.trans_apply]
  rfl

end Transfer

end Equiv

end AutAndEquiv

section Hypertope

variable (Γ : IncidenceGeometry)

/-- An incidence geometry `Γ` is **flag-transitive** if `Γ.Aut` acts transitively on flags of
each given type image. -/
@[expose] def IsFlagTransitive : Prop :=
  ∀ F₁ F₂ : Set Γ.Element, Γ.IsFlag F₁ → Γ.IsFlag F₂ →
    Γ.type '' F₁ = Γ.type '' F₂ → ∃ φ : Γ.Aut, φ '' F₁ = F₂

/-- Unfolding characterization of `Γ.IsFlagTransitive`. -/
theorem isFlagTransitive_iff :
    Γ.IsFlagTransitive ↔
      ∀ F₁ F₂ : Set Γ.Element, Γ.IsFlag F₁ → Γ.IsFlag F₂ →
        Γ.type '' F₁ = Γ.type '' F₂ → ∃ φ : Γ.Aut, φ '' F₁ = F₂ :=
  Iff.rfl

/-- A **regular hypertope** is a thin, residually connected, flag-transitive incidence geometry. -/
@[expose] def IsRegularHypertope : Prop :=
  Γ.IsChamberComplete ∧ Γ.IsThin ∧ Γ.IsResiduallyConnected ∧ Γ.IsFlagTransitive

/-- Unfolding characterization of `Γ.IsRegularHypertope`. -/
theorem isRegularHypertope_iff :
    Γ.IsRegularHypertope ↔
      Γ.IsChamberComplete ∧ Γ.IsThin ∧ Γ.IsResiduallyConnected ∧ Γ.IsFlagTransitive :=
  Iff.rfl

variable {Γ}

private theorem isFlagTransitive_of_equiv {Γₐ : IncidenceGeometry.{u₁, v₁}}
    {Γ_b : IncidenceGeometry.{u₂, v₂}} (f : Γₐ.Equiv Γ_b) (hft : Γₐ.IsFlagTransitive) :
    Γ_b.IsFlagTransitive := by
  intro F₂ F₂' hF₂ hF₂' hty
  obtain ⟨φ, hφ⟩ := hft (f.symm '' F₂) (f.symm '' F₂') (f.symm.isFlag_image.mpr hF₂)
    (f.symm.isFlag_image.mpr hF₂') (by simp [hty])
  refine ⟨f.autMulEquiv φ, ?_⟩
  have himg : f '' (φ '' (f.symm '' F₂)) = (f.autMulEquiv φ) '' F₂ := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨y', hy', rfl⟩, rfl⟩, rfl⟩
      exact ⟨y', hy', f.autMulEquiv_apply φ y'⟩
    · rintro ⟨y', hy', rfl⟩
      exact ⟨φ (f.symm y'), ⟨f.symm y', ⟨y', hy', rfl⟩, rfl⟩, (f.autMulEquiv_apply φ y').symm⟩
  rw [← himg, hφ, f.image_symm_image]

/-- Equivalences preserve flag-transitivity. -/
theorem Equiv.isFlagTransitive_iff {Γ₁ : IncidenceGeometry.{u₁, v₁}}
    {Γ₂ : IncidenceGeometry.{u₂, v₂}} (e : Γ₁.Equiv Γ₂) :
    Γ₁.IsFlagTransitive ↔ Γ₂.IsFlagTransitive :=
  ⟨isFlagTransitive_of_equiv e, isFlagTransitive_of_equiv e.symm⟩

/-- Equivalences preserve the regular hypertope property. -/
theorem Equiv.isRegularHypertope_iff {Γ₁ : IncidenceGeometry.{u₁, v₁}}
    {Γ₂ : IncidenceGeometry.{u₂, v₂}} (e : Γ₁.Equiv Γ₂) :
    Γ₁.IsRegularHypertope ↔ Γ₂.IsRegularHypertope :=
  and_congr e.isChamberComplete_iff
    (and_congr e.isThin_iff (and_congr e.isResiduallyConnected_iff e.isFlagTransitive_iff))

end Hypertope

end IncidenceGeometry

/-- A **coset geometry** over a group `B` and type index `I`, specified by a family
`parabolic : I → Subgroup B` of parabolic subgroups. -/
@[ext] structure CosetGeometry (B : Type*) [Group B] (I : Type*) where
  /-- The parabolic subgroup `B_i ≤ B` associated with type `i : I`. -/
  parabolic : I → Subgroup B

namespace CosetGeometry

section Core

variable {B : Type*} [Group B] {I : Type*} (β : CosetGeometry B I)

/-- The element type `⨆ i : I, B ⧸ β.parabolic i` of a coset geometry. -/
abbrev Element : Type _ := Σ i : I, B ⧸ β.parabolic i

/-- Stabilizer criterion for the identity coset `((1 : B) : B ⧸ H)`. -/
theorem mk_eq_one_iff {H : Subgroup B} {b : B} :
    (b : B ⧸ H) = ((1 : B) : B ⧸ H) ↔ b ∈ H := by
  rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]

private lemma smul_mk_one {H : Subgroup B} (b : B) :
    b • ((1 : B) : B ⧸ H) = (b : B ⧸ H) :=
  congrArg QuotientGroup.mk (mul_one b)

/-- The incidence geometry associated with `β : CosetGeometry B I`, where two cosets
`g B_i` and `h B_j` are incident iff `g B_i ∩ h B_j` is nonempty. -/
@[expose, reducible] def toIncidenceGeometry : IncidenceGeometry where
  Element := β.Element
  TypeIdx := I
  incSet := {p | ∃ b : B,
    (b : B ⧸ β.parabolic p.fst.fst) = p.fst.snd ∧
      (b : B ⧸ β.parabolic p.snd.fst) = p.snd.snd}
  type x := x.1
  inc_refl' x := by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective x.2
    exact ⟨b, hb, hb⟩
  inc_symm' := fun ⟨b, hx, hy⟩ ↦ ⟨b, hy, hx⟩
  type_ne_of_inc' := fun {x y} hne ⟨b, hx, hy⟩ hty ↦ by
    rcases x with ⟨i, c₁⟩
    rcases y with ⟨j, c₂⟩
    dsimp at hty
    subst hty
    exact hne (Sigma.ext rfl (heq_of_eq (hx.symm.trans hy)))

/-- Type projection in `β.toIncidenceGeometry` is `Sigma.fst`. -/
@[simp] theorem toIncidenceGeometry_type (x : β.Element) :
    β.toIncidenceGeometry.type x = x.1 := rfl

/-- Incidence characterization in `β.toIncidenceGeometry`. -/
theorem toIncidenceGeometry_inc_iff (x y : β.Element) :
    β.toIncidenceGeometry.inc x y ↔
      ∃ b : B, (b : B ⧸ β.parabolic x.1) = x.2 ∧ (b : B ⧸ β.parabolic y.1) = y.2 :=
  Iff.rfl

/-- Incidence in `β.toIncidenceGeometry` on coset representatives via subgroup products. -/
theorem toIncidenceGeometry_inc_mk_iff (i j : I) (g h : B) :
    β.toIncidenceGeometry.inc ⟨i, (g : B ⧸ β.parabolic i)⟩ ⟨j, (h : B ⧸ β.parabolic j)⟩ ↔
      g⁻¹ * h ∈ (β.parabolic i : Set B) * β.parabolic j := by
  constructor
  · rintro ⟨b, hbi, hbj⟩
    rw [QuotientGroup.eq] at hbi hbj
    exact ⟨g⁻¹ * b, by simpa using (β.parabolic i).inv_mem hbi, b⁻¹ * h, hbj, by
      simp [mul_assoc]⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨g * u, ?_, ?_⟩
    · rw [QuotientGroup.eq]
      simpa using (β.parabolic i).inv_mem hu
    · rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, ← huv, inv_mul_cancel_left]
      exact hv

/-- The intersection `B_J = ⨅ i ∈ J, B_i` of the parabolic subgroups indexed by `J : Set I`. -/
@[expose] def subParabolic (J : Set I) : Subgroup B := ⨅ i ∈ J, β.parabolic i

/-- Unfolding characterization of `β.subParabolic J`. -/
theorem subParabolic_def (J : Set I) : β.subParabolic J = ⨅ i ∈ J, β.parabolic i := rfl

/-- Membership characterization in `β.subParabolic J`. -/
theorem mem_subParabolic_iff {J : Set I} {b : B} :
    b ∈ β.subParabolic J ↔ ∀ i ∈ J, b ∈ β.parabolic i := by
  simp [subParabolic]

/-- The empty intersection of parabolics is the whole group `⊤`. -/
@[simp] theorem subParabolic_empty : β.subParabolic ∅ = ⊤ := by
  ext b; simp [mem_subParabolic_iff]

/-- The singleton intersection of parabolics is `β.parabolic i`. -/
@[simp] theorem subParabolic_singleton (i : I) : β.subParabolic {i} = β.parabolic i := by
  ext b; simp [mem_subParabolic_iff]

/-- Parabolic intersection of `insert i J`. -/
@[simp] theorem subParabolic_insert (i : I) (J : Set I) :
    β.subParabolic (insert i J) = β.parabolic i ⊓ β.subParabolic J := by
  ext b; simp [mem_subParabolic_iff]

/-- Parabolic intersection distributes over binary unions as subgroup infimum. -/
@[simp] theorem subParabolic_union (H J : Set I) :
    β.subParabolic (H ∪ J) = β.subParabolic H ⊓ β.subParabolic J := by
  ext b; simp [mem_subParabolic_iff, or_imp, forall_and]

/-- Parabolic intersection distributes over arbitrary indexed unions as subgroup infimum. -/
theorem subParabolic_iUnion {ι : Type*} (s : ι → Set I) :
    β.subParabolic (⋃ k, s k) = ⨅ k, β.subParabolic (s k) := by
  ext b
  simp only [mem_subParabolic_iff, Set.mem_iUnion, exists_imp, Subgroup.mem_iInf]
  exact ⟨fun h k i hi ↦ h i k hi, fun h i k hi ↦ h k i hi⟩

/-- Parabolic intersection is antitone with respect to type set inclusion. -/
theorem subParabolic_mono {H J : Set I} (h : H ⊆ J) :
    β.subParabolic J ≤ β.subParabolic H := by
  intro b hb
  simp only [mem_subParabolic_iff] at hb ⊢
  exact fun i hi ↦ hb i (h hi)

/-- Group homomorphism from `B` into `β.toIncidenceGeometry.Aut` via left coset multiplication. -/
@[expose] def leftActionHom : B →* β.toIncidenceGeometry.Aut where
  toFun b :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1, b • x.2⟩
          invFun := fun x ↦ ⟨x.1, b⁻¹ • x.2⟩
          left_inv := fun ⟨_, _⟩ ↦ by simp
          right_inv := fun ⟨_, _⟩ ↦ by simp }
      type_apply _ := rfl
      inc_iff {x y} := by
        refine ⟨?_, ?_⟩
        · rintro ⟨z, hx, hy⟩
          exact ⟨b⁻¹ * z, (congrArg (b⁻¹ • ·) hx).trans (inv_smul_smul b x.2),
            (congrArg (b⁻¹ • ·) hy).trans (inv_smul_smul b y.2)⟩
        · rintro ⟨z, hx, hy⟩
          exact ⟨b * z, congrArg (b • ·) hx, congrArg (b • ·) hy⟩ }
  map_one' := IncidenceGeometry.Aut.ext (Equiv.ext fun ⟨i, c⟩ ↦ by simp)
  map_mul' b₁ b₂ := IncidenceGeometry.Aut.ext (Equiv.ext fun ⟨i, c⟩ ↦ by simp [mul_smul])

/-- Evaluation of `β.leftActionHom b` on an element `x : β.Element`. -/
@[simp] theorem leftActionHom_apply (b : B) (x : β.Element) :
    β.leftActionHom b x = ⟨x.1, b • x.2⟩ := rfl

@[simp] private theorem leftActionHom_symm_apply (b : B) (x : β.Element) :
    (β.leftActionHom b).toEquiv.symm x = ⟨x.1, b⁻¹ • x.2⟩ := rfl

/-- The standard **base flag** of type `J : Set I` in `β`, consisting of identity cosets
`((1 : B) : B ⧸ β.parabolic i)` for `i ∈ J`. -/
@[expose] def baseFlag (J : Set I) : Set β.Element :=
  {x : β.Element | x.1 ∈ J ∧ x.2 = ((1 : B) : B ⧸ β.parabolic x.1)}

/-- Membership characterization in `β.baseFlag J`. -/
@[simp] theorem mem_baseFlag_iff {J : Set I} {x : β.Element} :
    x ∈ β.baseFlag J ↔ x.1 ∈ J ∧ x.2 = ((1 : B) : B ⧸ β.parabolic x.1) := Iff.rfl

/-- Every base flag is a flag in `β.toIncidenceGeometry`. -/
@[simp] theorem isFlag_baseFlag (J : Set I) :
    β.toIncidenceGeometry.IsFlag (β.baseFlag J) :=
  fun _ hx _ hy _ ↦ ⟨(1 : B), hx.2.symm, hy.2.symm⟩

/-- The type image of `β.baseFlag J` is `J`. -/
@[simp] theorem type_image_baseFlag (J : Set I) :
    β.toIncidenceGeometry.type '' β.baseFlag J = J := by
  ext i
  exact ⟨fun ⟨_, hx, hxi⟩ ↦ hxi ▸ hx.1,
    fun hi ↦ ⟨⟨i, ((1 : B) : B ⧸ β.parabolic i)⟩, ⟨hi, rfl⟩, rfl⟩⟩

/-- The standard **base chamber** of `β`, consisting of all identity cosets `1 B_i` (`i : I`). -/
@[expose] def baseChamber : Set β.Element :=
  {x : β.Element | x.2 = ((1 : B) : B ⧸ β.parabolic x.1)}

/-- Membership characterization in `β.baseChamber`. -/
@[simp] theorem mem_baseChamber_iff {x : β.Element} :
    x ∈ β.baseChamber ↔ x.2 = ((1 : B) : B ⧸ β.parabolic x.1) := Iff.rfl

/-- `β.baseChamber` coincides with `β.baseFlag Set.univ`. -/
theorem baseChamber_eq_baseFlag_univ : β.baseChamber = β.baseFlag Set.univ := by
  ext x; simp

/-- `β.baseChamber` is a chamber of `β.toIncidenceGeometry`. -/
theorem isChamber_baseChamber :
    β.toIncidenceGeometry.IsChamber β.baseChamber := by
  rw [β.baseChamber_eq_baseFlag_univ]
  exact ⟨β.isFlag_baseFlag Set.univ, β.type_image_baseFlag Set.univ⟩

end Core

section FlagTransitivity

variable {B : Type*} [Group B] {I : Type*} (β : CosetGeometry B I)

/-- A coset geometry `β` is **flag-transitive** if every flag `F` is contained in a left
`B`-translate of `β.baseChamber`. -/
@[expose] def IsFlagTransitive : Prop :=
  ∀ F : Set β.Element, β.toIncidenceGeometry.IsFlag F →
    ∃ b : B, ∀ x ∈ F, x = ⟨x.1, (b : B ⧸ β.parabolic x.1)⟩

/-- Characterization of `β.IsFlagTransitive` in terms of `B`-transitivity on flags of each
fixed type `J : Set I`. -/
theorem isFlagTransitive_iff_forall_type_flag :
    β.IsFlagTransitive ↔
      ∀ (J : Set I) (F : Set β.Element), β.toIncidenceGeometry.IsFlag F →
        β.toIncidenceGeometry.type '' F = J → ∃ b : B, β.leftActionHom b '' β.baseFlag J = F := by
  refine ⟨fun h J F hF hty ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨b, hb⟩ := h F hF
    refine ⟨b, ?_⟩
    ext x
    constructor
    · rintro ⟨y, ⟨hyJ, hy1⟩, rfl⟩
      obtain ⟨z, hzF, hzy⟩ := (hty ▸ hyJ : y.1 ∈ β.toIncidenceGeometry.type '' F)
      have hzx := eq_of_heq (Sigma.ext_iff.mp (hb z hzF)).2
      have h1 : β.leftActionHom b y = z := by
        rcases y with ⟨iy, cy⟩
        rcases z with ⟨iz, cz⟩
        dsimp at hzy hzx hy1 ⊢
        subst hzy
        rw [leftActionHom_apply, hy1, smul_mk_one, hzx]
      exact h1 ▸ hzF
    · intro hxF
      have hbx := eq_of_heq (Sigma.ext_iff.mp (hb x hxF)).2
      refine ⟨⟨x.1, ((1 : B) : B ⧸ β.parabolic x.1)⟩, ⟨hty ▸ ⟨x, hxF, rfl⟩, rfl⟩, ?_⟩
      rcases x with ⟨ix, cx⟩
      dsimp at hbx ⊢
      rw [leftActionHom_apply, smul_mk_one, hbx]
  · obtain ⟨b, hb⟩ := h (β.toIncidenceGeometry.type '' F) F hF rfl
    refine ⟨b, fun x hxF ↦ ?_⟩
    obtain ⟨⟨iy, cy⟩, ⟨_, hy1⟩, rfl⟩ := hb ▸ hxF
    dsimp at hy1 ⊢
    rw [leftActionHom_apply, hy1, smul_mk_one]

variable {β}

/-- Coset flag-transitivity implies incidence-geometry flag-transitivity. -/
theorem IsFlagTransitive.toIncidenceGeometry (h : β.IsFlagTransitive) :
    β.toIncidenceGeometry.IsFlagTransitive := by
  intro F₁ F₂ hF₁ hF₂ hty
  rw [β.isFlagTransitive_iff_forall_type_flag] at h
  obtain ⟨b₁, hb₁⟩ := h (β.toIncidenceGeometry.type '' F₁) F₁ hF₁ rfl
  obtain ⟨b₂, hb₂⟩ := h (β.toIncidenceGeometry.type '' F₁) F₂ hF₂ hty.symm
  refine ⟨β.leftActionHom (b₂ * b₁⁻¹), ?_⟩
  rw [← hb₁, ← hb₂, map_mul]
  ext ⟨i, c⟩
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨j, d⟩, hj, rfl⟩, hEq⟩
    rw [IncidenceGeometry.Aut.mul_apply, leftActionHom_apply, leftActionHom_apply,
      leftActionHom_apply] at hEq
    dsimp at hEq
    rw [inv_smul_smul] at hEq
    exact ⟨⟨j, d⟩, hj, hEq⟩
  · rintro ⟨⟨j, d⟩, hj, hEq⟩
    refine ⟨β.leftActionHom b₁ ⟨j, d⟩, ⟨⟨j, d⟩, hj, rfl⟩, ?_⟩
    rw [IncidenceGeometry.Aut.mul_apply, leftActionHom_apply, leftActionHom_apply,
      leftActionHom_apply]
    dsimp
    rw [inv_smul_smul]
    exact hEq

/-- Every flag-transitive coset geometry is chamber-complete. -/
theorem IsFlagTransitive.isChamberComplete (h : β.IsFlagTransitive) :
    β.toIncidenceGeometry.IsChamberComplete := by
  intro F hF hmax
  obtain ⟨b, hb⟩ := h F hF
  let C : Set β.Element := β.leftActionHom b '' β.baseChamber
  have hC_flag : β.toIncidenceGeometry.IsFlag C :=
    (β.leftActionHom b).isFlag_image.mpr β.isChamber_baseChamber.isFlag
  have hFC : F ⊆ C := by
    rintro ⟨i, c⟩ hxF
    have hbc : c = (b : B ⧸ β.parabolic i) :=
      eq_of_heq (Sigma.ext_iff.mp (hb ⟨i, c⟩ hxF)).2
    refine ⟨⟨i, ((1 : B) : B ⧸ β.parabolic i)⟩, rfl, ?_⟩
    rw [leftActionHom_apply, smul_mk_one, hbc]
  rw [← hmax C hC_flag hFC]
  have himg : β.toIncidenceGeometry.type '' C = β.toIncidenceGeometry.type '' β.baseChamber := by
    ext i
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨β.leftActionHom b x, ⟨x, hx, rfl⟩, rfl⟩
  exact himg.trans β.isChamber_baseChamber.2

private lemma inc_baseFlag {H K : Set I} {x y : β.Element}
    (hx : x ∈ β.baseFlag H) (hy : y ∈ β.baseFlag K) :
    β.toIncidenceGeometry.inc x y :=
  ⟨(1 : B), hx.2.symm, hy.2.symm⟩

private lemma inc_baseFlag_leftAction (H J : Set I) {g h₁ j₁ : B}
    (hh₁ : h₁ ∈ β.subParabolic H) (hj₁ : j₁ ∈ β.subParabolic J) (hgh : g = h₁ * j₁)
    {x y : β.Element} (hx : x ∈ β.baseFlag H) (hy : y ∈ β.leftActionHom g '' β.baseFlag J) :
    β.toIncidenceGeometry.inc x y := by
  obtain ⟨z, ⟨hzJ, hz1⟩, rfl⟩ := hy
  refine ⟨h₁, ?_, ?_⟩
  · rw [hx.2, mk_eq_one_iff]
    exact (β.mem_subParabolic_iff.mp hh₁) x.1 hx.1
  · rw [leftActionHom_apply, hz1, smul_mk_one, hgh, QuotientGroup.eq]
    simpa using (β.parabolic z.1).inv_mem ((β.mem_subParabolic_iff.mp hj₁) z.1 hzJ)

private lemma mem_subParabolic_of_flag_eq (J : Set I) {F : Set β.Element} {b : B}
    (hb : ∀ x ∈ F, x = ⟨x.1, (b : B ⧸ β.parabolic x.1)⟩)
    (hsub : ∀ i ∈ J, (⟨i, ((1 : B) : B ⧸ β.parabolic i)⟩ : β.Element) ∈ F) :
    b ∈ β.subParabolic J := by
  rw [mem_subParabolic_iff]
  intro i hi
  rw [← mk_eq_one_iff]
  exact (eq_of_heq (Sigma.ext_iff.mp (hb ⟨i, ((1 : B) : B ⧸ β.parabolic i)⟩ (hsub i hi))).2).symm

/-- Necessary condition for coset flag-transitivity (`thm:coset-ft`, forward direction for
arbitrary `I`): `(B_H * B_J) ∩ (B_K * B_J) = (B_H ⊓ B_K) * B_J` for all `H J K : Set I`. -/
theorem isFlagTransitive_mp (h : β.IsFlagTransitive) (H J K : Set I) :
    ((β.subParabolic H : Set B) * β.subParabolic J) ∩
      ((β.subParabolic K : Set B) * β.subParabolic J) =
      ((β.subParabolic H ⊓ β.subParabolic K : Subgroup B) : Set B) * β.subParabolic J := by
  refine Set.Subset.antisymm
    (fun g ⟨⟨h₁, hh₁, j₁, hj₁, hgh⟩, ⟨k₁, hk₁, j₂, hj₂, hgk⟩⟩ ↦ ?_) ?_
  · let F : Set β.Element :=
      β.baseFlag H ∪ (β.leftActionHom g '' β.baseFlag J) ∪ β.baseFlag K
    have hF : β.toIncidenceGeometry.IsFlag F := by
      intro x hx y hy _
      rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
      · exact β.inc_baseFlag hx hy
      · exact β.inc_baseFlag_leftAction H J hh₁ hj₁ hgh.symm hx hy
      · exact β.inc_baseFlag hx hy
      · exact β.toIncidenceGeometry.inc_symm
          (β.inc_baseFlag_leftAction H J hh₁ hj₁ hgh.symm hy hx)
      · obtain ⟨⟨i, c₁⟩, ⟨_, hx1⟩, rfl⟩ := hx
        obtain ⟨⟨j, c₂⟩, ⟨_, hy1⟩, rfl⟩ := hy
        dsimp at hx1 hy1
        rw [toIncidenceGeometry_inc_iff]
        exact ⟨g, by rw [leftActionHom_apply, hx1, smul_mk_one],
          by rw [leftActionHom_apply, hy1, smul_mk_one]⟩
      · exact β.toIncidenceGeometry.inc_symm
          (β.inc_baseFlag_leftAction K J hk₁ hj₂ hgk.symm hy hx)
      · exact β.inc_baseFlag hx hy
      · exact β.inc_baseFlag_leftAction K J hk₁ hj₂ hgk.symm hx hy
      · exact β.inc_baseFlag hx hy
    obtain ⟨b, hb⟩ := h F hF
    have hbH := mem_subParabolic_of_flag_eq H hb fun i hi ↦ Or.inl (Or.inl ⟨hi, rfl⟩)
    have hbK := mem_subParabolic_of_flag_eq K hb fun i hi ↦ Or.inr ⟨hi, rfl⟩
    have hbgJ : b⁻¹ * g ∈ β.subParabolic J := by
      rw [mem_subParabolic_iff]
      intro i hi
      have hmem : (⟨i, (g : B ⧸ β.parabolic i)⟩ : β.Element) ∈ F :=
        Or.inl (Or.inr ⟨⟨i, ((1 : B) : B ⧸ β.parabolic i)⟩, ⟨hi, rfl⟩,
          by rw [leftActionHom_apply, smul_mk_one]⟩)
      have hbi := hb _ hmem
      rw [← QuotientGroup.eq]
      exact (eq_of_heq (Sigma.ext_iff.mp hbi).2).symm
    exact ⟨b, ⟨hbH, hbK⟩, b⁻¹ * g, hbgJ, mul_inv_cancel_left b g⟩
  · rintro g ⟨b, ⟨hbH, hbK⟩, j, hj, rfl⟩
    exact ⟨⟨b, hbH, j, hj, rfl⟩, ⟨b, hbK, j, hj, rfl⟩⟩

private lemma mul_singleton_mem_subParabolic_mul
    (h : ∀ H J K : Set I, ((β.subParabolic H : Set B) * β.subParabolic J) ∩
      ((β.subParabolic K : Set B) * β.subParabolic J) =
      ((β.subParabolic H ⊓ β.subParabolic K : Subgroup B) : Set B) * β.subParabolic J)
    (a : B) (i : I) (K : Finset I)
    (ha : ∀ m ∈ K, a ∈ (β.parabolic m : Set B) * β.parabolic i) :
    a ∈ (β.subParabolic (K : Set I) : Set B) * β.parabolic i := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨a, by simp, 1, (β.parabolic i).one_mem, mul_one a⟩
  | @insert m K _ ih =>
    have ham : a ∈ (β.subParabolic {m} : Set B) * β.subParabolic {i} := by
      simpa using ha m (Finset.mem_insert_self m K)
    have haK : a ∈ (β.subParabolic (K : Set I) : Set B) * β.subParabolic {i} := by
      simpa using ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)
    have hinter : a ∈ ((β.subParabolic {m} : Set B) * β.subParabolic {i}) ∩
        ((β.subParabolic (K : Set I) : Set B) * β.subParabolic {i}) := ⟨ham, haK⟩
    rw [h {m} {i} (K : Set I)] at hinter
    simpa [Finset.coe_insert] using hinter

private lemma exists_mk_eq_of_finset_flag
    (h : ∀ H J K : Set I, ((β.subParabolic H : Set B) * β.subParabolic J) ∩
      ((β.subParabolic K : Set B) * β.subParabolic J) =
      ((β.subParabolic H ⊓ β.subParabolic K : Subgroup B) : Set B) * β.subParabolic J)
    (s : Finset β.Element) (hs : (s : Set β.Element).Pairwise β.toIncidenceGeometry.inc) :
    ∃ b : B, ∀ y ∈ s, y.2 = (b : B ⧸ β.parabolic y.1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨bs, hbs⟩ := ih (hs.mono (Finset.subset_insert x s))
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.2
    let K : Finset I := s.image Sigma.fst
    have ha : ∀ m ∈ K, bs⁻¹ * g ∈ (β.parabolic m : Set B) * β.parabolic x.1 := by
      intro m hm
      obtain ⟨y, hys, rfl⟩ := Finset.mem_image.mp hm
      have hinc : β.toIncidenceGeometry.inc y x :=
        hs (Finset.mem_insert_of_mem hys) (Finset.mem_insert_self x s) (fun hyx ↦ hx (hyx ▸ hys))
      have hy_eq : y = ⟨y.1, (bs : B ⧸ β.parabolic y.1)⟩ :=
        Sigma.ext rfl (heq_of_eq (hbs y hys))
      have hx_eq : x = ⟨x.1, (g : B ⧸ β.parabolic x.1)⟩ :=
        Sigma.ext rfl (heq_of_eq hg.symm)
      rw [hy_eq, hx_eq, β.toIncidenceGeometry_inc_mk_iff] at hinc
      exact hinc
    obtain ⟨u, hu, v, hv, huv⟩ := β.mul_singleton_mem_subParabolic_mul h (bs⁻¹ * g) x.1 K ha
    refine ⟨bs * u, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · have huv' : bs * u * v = g := by
        calc bs * u * v = bs * (u * v) := mul_assoc bs u v
          _ = bs * (bs⁻¹ * g) := by rw [← huv]
          _ = g := mul_inv_cancel_left bs g
      have hinv : (bs * u * v)⁻¹ * (bs * u) = v⁻¹ := by simp [mul_assoc]
      rw [← hg, ← huv', QuotientGroup.eq, hinv]
      exact (β.parabolic z.1).inv_mem hv
    · have hu_z : u ∈ β.parabolic z.1 := by
        rw [SetLike.mem_coe, mem_subParabolic_iff] at hu
        exact hu z.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hzs))
      rw [hbs z hzs, QuotientGroup.eq]
      simpa using hu_z

/-- Sufficient condition for coset flag-transitivity (`thm:coset-ft`, converse direction when `I`
is finite): if `(B_H * B_J) ∩ (B_K * B_J) = (B_H ⊓ B_K) * B_J` for all `H J K : Set I`, then
`β` is flag-transitive. -/
theorem isFlagTransitive_of_mul_inter [Finite I]
    (h : ∀ H J K : Set I, ((β.subParabolic H : Set B) * β.subParabolic J) ∩
      ((β.subParabolic K : Set B) * β.subParabolic J) =
      ((β.subParabolic H ⊓ β.subParabolic K : Subgroup B) : Set B) * β.subParabolic J) :
    β.IsFlagTransitive := by
  intro F hF
  have hF_fin : F.Finite :=
    Set.Finite.of_injOn (Set.mapsTo_univ _ _) hF.injOn_type Set.finite_univ
  obtain ⟨b, hb⟩ := β.exists_mk_eq_of_finset_flag h hF_fin.toFinset (hF_fin.coe_toFinset.symm ▸ hF)
  exact ⟨b, fun x hx ↦ Sigma.ext rfl (heq_of_eq (hb x (hF_fin.mem_toFinset.mpr hx)))⟩

/-- The Tits--Buekenhout--Dehon--Leemans characterization of flag-transitivity (`thm:coset-ft`)
for coset geometries over finite type sets `I`. -/
theorem isFlagTransitive_iff_mul_inter [Finite I] :
    β.IsFlagTransitive ↔
      ∀ H J K : Set I, ((β.subParabolic H : Set B) * β.subParabolic J) ∩
        ((β.subParabolic K : Set B) * β.subParabolic J) =
        ((β.subParabolic H ⊓ β.subParabolic K : Subgroup B) : Set B) * β.subParabolic J :=
  ⟨β.isFlagTransitive_mp, β.isFlagTransitive_of_mul_inter⟩

end FlagTransitivity

section FaithfulQuotientIso

variable {B : Type*} [Group B] {I : Type*} (β : CosetGeometry B I)

/-- A coset geometry `β` is **faithful** if `B` acts faithfully on `β.toIncidenceGeometry`. -/
@[expose] def IsFaithful : Prop := Function.Injective β.leftActionHom

/-- Unfolding characterization of `β.IsFaithful`. -/
theorem isFaithful_iff : β.IsFaithful ↔ Function.Injective β.leftActionHom := Iff.rfl

/-- Faithfulness is equivalent to triviality of `β.leftActionHom.ker`. -/
theorem isFaithful_iff_ker_eq_bot :
    β.IsFaithful ↔ β.leftActionHom.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff β.leftActionHom).symm

/-- Kernel elements of `β.leftActionHom` are those elements lying in the normal core of every
parabolic subgroup `β.parabolic i`. -/
theorem mem_ker_leftActionHom_iff (b : B) :
    b ∈ β.leftActionHom.ker ↔ ∀ (i : I) (g : B), g⁻¹ * b * g ∈ β.parabolic i := by
  rw [MonoidHom.mem_ker, IncidenceGeometry.Aut.ext_iff, Equiv.ext_iff]
  constructor
  · intro hb i g
    have hbg := eq_of_heq (Sigma.ext_iff.mp (hb ⟨i, (g : B ⧸ β.parabolic i)⟩)).2
    change ((b * g : B) : B ⧸ β.parabolic i) = (g : B ⧸ β.parabolic i) at hbg
    rw [QuotientGroup.eq] at hbg
    simpa [mul_assoc] using (β.parabolic i).inv_mem hbg
  · intro hb ⟨i, c⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have hbg : g⁻¹ * b * g ∈ β.parabolic i := hb i g
    have heq : ((b * g : B) : B ⧸ β.parabolic i) = (g : B ⧸ β.parabolic i) :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using (β.parabolic i).inv_mem hbg)
    exact Sigma.ext rfl (heq_of_eq heq)

/-- The action kernel `β.leftActionHom.ker` is contained in every parabolic subgroup. -/
theorem ker_leftActionHom_le_parabolic (i : I) :
    β.leftActionHom.ker ≤ β.parabolic i := fun b hb ↦ by
  simpa using (β.mem_ker_leftActionHom_iff b).mp hb i 1

/-- A coset geometry `β` is a **regular hypertope** if it is flag-transitive, thin, and
residually connected. -/
@[expose] def IsRegularHypertope : Prop :=
  β.IsFlagTransitive ∧ β.toIncidenceGeometry.IsThin ∧ β.toIncidenceGeometry.IsResiduallyConnected

/-- Unfolding characterization of `β.IsRegularHypertope`. -/
theorem isRegularHypertope_iff :
    β.IsRegularHypertope ↔
      β.IsFlagTransitive ∧ β.toIncidenceGeometry.IsThin ∧
        β.toIncidenceGeometry.IsResiduallyConnected :=
  Iff.rfl

variable {β}

/-- A coset regular hypertope gives a regular hypertope incidence geometry. -/
theorem IsRegularHypertope.toIncidenceGeometry (h : β.IsRegularHypertope) :
    β.toIncidenceGeometry.IsRegularHypertope :=
  ⟨h.1.isChamberComplete, h.2.1, h.2.2, h.1.toIncidenceGeometry⟩

variable (β)

/-- The **quotient coset geometry** of `β` modulo the kernel of `β.leftActionHom`. -/
@[expose] def quotient : CosetGeometry (B ⧸ β.leftActionHom.ker) I where
  parabolic i := (β.parabolic i).map (QuotientGroup.mk' β.leftActionHom.ker)

/-- Parabolic subgroups of `β.quotient`. -/
@[simp] theorem quotient_parabolic (i : I) :
    β.quotient.parabolic i = (β.parabolic i).map (QuotientGroup.mk' β.leftActionHom.ker) := rfl

private lemma mk_mem_quotient_parabolic_iff (i : I) (b : B) :
    QuotientGroup.mk' β.leftActionHom.ker b ∈ β.quotient.parabolic i ↔ b ∈ β.parabolic i := by
  refine ⟨fun h ↦ ?_, fun hb ↦ Subgroup.mem_map_of_mem _ hb⟩
  obtain ⟨p, hp, hpb⟩ := Subgroup.mem_map.mp h
  have hker : p⁻¹ * b ∈ β.leftActionHom.ker := QuotientGroup.eq.mp hpb
  rw [← mul_inv_cancel_left p b]
  exact (β.parabolic i).mul_mem hp (β.ker_leftActionHom_le_parabolic i hker)

/-- Canonical coset bijection for `β.quotient` on type `i : I`. -/
@[expose] def quotientCosetEquiv (i : I) :
    (B ⧸ β.parabolic i) ≃ ((B ⧸ β.leftActionHom.ker) ⧸ β.quotient.parabolic i) where
  toFun := Quotient.lift (fun b : B ↦ (QuotientGroup.mk' β.leftActionHom.ker b :
      (B ⧸ β.leftActionHom.ker) ⧸ β.quotient.parabolic i)) fun a b hab ↦
    QuotientGroup.eq.mpr (by
      rw [← map_inv, ← map_mul, β.mk_mem_quotient_parabolic_iff]
      exact QuotientGroup.eq.mp (Quotient.sound hab))
  invFun := Quotient.lift
    (Quotient.lift (fun b : B ↦ (b : B ⧸ β.parabolic i)) fun _ _ hab ↦
      QuotientGroup.eq.mpr
        (β.ker_leftActionHom_le_parabolic i (QuotientGroup.eq.mp (Quotient.sound hab))))
    fun q₁ q₂ hq ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact QuotientGroup.eq.mpr ((β.mk_mem_quotient_parabolic_iff i (a⁻¹ * b)).mp (by
        simpa [QuotientGroup.mk'_apply] using QuotientGroup.eq.mp (Quotient.sound hq)))
  left_inv x := Quotient.inductionOn' x fun _ ↦ rfl
  right_inv c := Quotient.inductionOn' c fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl

theorem quotientCosetEquiv_mk (i : I) (b : B) :
    β.quotientCosetEquiv i (b : B ⧸ β.parabolic i) =
      ((QuotientGroup.mk' β.leftActionHom.ker b : B ⧸ β.leftActionHom.ker) :
        (B ⧸ β.leftActionHom.ker) ⧸ β.quotient.parabolic i) := rfl

/-- Canonical incidence geometry equivalence between `β.toIncidenceGeometry` and
`β.quotient.toIncidenceGeometry`. -/
@[expose] def quotientEquiv : β.toIncidenceGeometry.Equiv β.quotient.toIncidenceGeometry where
  toEquiv := Equiv.sigmaCongrRight β.quotientCosetEquiv
  typeEquiv := Equiv.refl I
  type_apply _ := rfl
  inc_iff {x y} := by
    obtain ⟨i, c₁⟩ := x
    obtain ⟨j, c₂⟩ := y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c₁
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c₂
    dsimp
    refine ⟨fun ⟨q, hqx, hqy⟩ ↦ ?_, fun ⟨b, hbx, hby⟩ ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨b, (β.quotientCosetEquiv i).injective hqx, (β.quotientCosetEquiv j).injective hqy⟩
    · exact ⟨QuotientGroup.mk' β.leftActionHom.ker b,
        congrArg (β.quotientCosetEquiv i) hbx, congrArg (β.quotientCosetEquiv j) hby⟩

/-- Evaluation of `β.quotientEquiv` on coset representatives. -/
@[simp] theorem quotientEquiv_apply (i : I) (b : B) :
    β.quotientEquiv ⟨i, (b : B ⧸ β.parabolic i)⟩ =
      ⟨i, ((QuotientGroup.mk' β.leftActionHom.ker b : B ⧸ β.leftActionHom.ker) :
        (B ⧸ β.leftActionHom.ker) ⧸ β.quotient.parabolic i)⟩ := rfl

/-- The quotient coset geometry `β.quotient` is always faithful. -/
theorem isFaithful_quotient : β.quotient.IsFaithful := by
  rw [isFaithful_iff_ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, mem_ker_leftActionHom_iff]
  rw [mem_ker_leftActionHom_iff] at hq
  intro i g
  exact (β.mk_mem_quotient_parabolic_iff i (g⁻¹ * b * g)).mp (by
    simpa [QuotientGroup.mk'_apply] using hq i (QuotientGroup.mk g))

/-- The quotient coset geometry `β.quotient` is flag-transitive if and only if `β` is. -/
theorem isFlagTransitive_quotient_iff : β.quotient.IsFlagTransitive ↔ β.IsFlagTransitive := by
  refine ⟨fun h F hF ↦ ?_, fun h F' hF' ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h (β.quotientEquiv '' F) (β.quotientEquiv.isFlag_image.mpr hF)
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨b, fun x hxF ↦ ?_⟩
    obtain ⟨i, c⟩ := x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have hqx := eq_of_heq (Sigma.ext_iff.mp (hq (β.quotientEquiv ⟨i, g⟩) ⟨⟨i, g⟩, hxF, rfl⟩)).2
    exact Sigma.ext rfl (heq_of_eq ((β.quotientCosetEquiv i).injective hqx))
  · obtain ⟨b, hb⟩ := h (β.quotientEquiv.symm '' F') (β.quotientEquiv.symm.isFlag_image.mpr hF')
    refine ⟨QuotientGroup.mk' β.leftActionHom.ker b, fun y hyF' ↦ ?_⟩
    obtain ⟨i, c⟩ := y
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hbx := eq_of_heq (Sigma.ext_iff.mp
      (hb (β.quotientEquiv.symm ⟨i, QuotientGroup.mk' β.leftActionHom.ker g⟩)
        ⟨⟨i, QuotientGroup.mk' β.leftActionHom.ker g⟩, hyF', rfl⟩)).2
    exact Sigma.ext rfl (heq_of_eq (congrArg (β.quotientCosetEquiv i) hbx))

/-- The quotient coset geometry `β.quotient` is a regular hypertope if and only if
`β` is. -/
theorem isRegularHypertope_quotient_iff :
    β.quotient.IsRegularHypertope ↔ β.IsRegularHypertope :=
  and_congr β.isFlagTransitive_quotient_iff
    (and_congr β.quotientEquiv.isThin_iff.symm β.quotientEquiv.isResiduallyConnected_iff.symm)

/-- Isomorphisms between two coset geometries `β₁` and `β₂`. -/
@[ext] structure Iso {B₁ : Type*} [Group B₁] {I₁ : Type*} (β₁ : CosetGeometry B₁ I₁)
    {B₂ : Type*} [Group B₂] {I₂ : Type*} (β₂ : CosetGeometry B₂ I₂) where
  /-- The underlying group isomorphism `B₁ ≃* B₂`. -/
  groupEquiv : B₁ ≃* B₂
  /-- The underlying bijection of type sets `I₁ ≃ I₂`. -/
  typeEquiv : I₁ ≃ I₂
  /-- Compatibility of parabolic subgroups under `groupEquiv` and `typeEquiv`. -/
  parabolic_map : ∀ i : I₁, (β₁.parabolic i).map groupEquiv.toMonoidHom =
    β₂.parabolic (typeEquiv i)

namespace Iso

section IsoAPI

variable {B₁ : Type*} [Group B₁] {I₁ : Type*} {β₁ : CosetGeometry B₁ I₁}
  {B₂ : Type*} [Group B₂] {I₂ : Type*} {β₂ : CosetGeometry B₂ I₂}
  {B₃ : Type*} [Group B₃] {I₃ : Type*} {β₃ : CosetGeometry B₃ I₃}

/-- Identity isomorphism of a coset geometry. -/
@[expose] def refl (β : CosetGeometry B₁ I₁) : β.Iso β where
  groupEquiv := MulEquiv.refl B₁
  typeEquiv := Equiv.refl I₁
  parabolic_map _ := Subgroup.map_id _

/-- Inverse of a coset geometry isomorphism. -/
@[expose] def symm (e : β₁.Iso β₂) : β₂.Iso β₁ where
  groupEquiv := e.groupEquiv.symm
  typeEquiv := e.typeEquiv.symm
  parabolic_map j := by
    have h := congrArg (Subgroup.map e.groupEquiv.symm.toMonoidHom)
      (e.parabolic_map (e.typeEquiv.symm j))
    simpa [Subgroup.map_map] using h.symm

/-- Composition of two coset geometry isomorphisms. -/
@[expose] def trans (e₁ : β₁.Iso β₂) (e₂ : β₂.Iso β₃) : β₁.Iso β₃ where
  groupEquiv := e₁.groupEquiv.trans e₂.groupEquiv
  typeEquiv := e₁.typeEquiv.trans e₂.typeEquiv
  parabolic_map i := by
    simpa [Subgroup.map_map] using
      (congrArg (Subgroup.map e₂.groupEquiv.toMonoidHom) (e₁.parabolic_map i)).trans
        (e₂.parabolic_map (e₁.typeEquiv i))

/-- Membership equivalence in parabolic subgroups under a coset geometry isomorphism. -/
@[simp] theorem mem_parabolic_iff (e : β₁.Iso β₂) (i : I₁) (b : B₁) :
    e.groupEquiv b ∈ β₂.parabolic (e.typeEquiv i) ↔ b ∈ β₁.parabolic i := by
  rw [← e.parabolic_map i]
  exact ⟨fun h ↦ let ⟨a, ha, hab⟩ := Subgroup.mem_map.mp h; e.groupEquiv.injective hab ▸ ha,
    fun hb ↦ Subgroup.mem_map_of_mem _ hb⟩

/-- Canonical coset bijection induced by `e : β₁.Iso β₂` on type `i : I₁`. -/
@[expose] def cosetEquiv (e : β₁.Iso β₂) (i : I₁) :
    (B₁ ⧸ β₁.parabolic i) ≃ (B₂ ⧸ β₂.parabolic (e.typeEquiv i)) where
  toFun := Quotient.lift (fun b : B₁ ↦ (e.groupEquiv b : B₂ ⧸ β₂.parabolic (e.typeEquiv i)))
    fun a b hab ↦ QuotientGroup.eq.mpr (by
      rw [← map_inv, ← map_mul, e.mem_parabolic_iff]
      exact QuotientGroup.eq.mp (Quotient.sound hab))
  invFun := Quotient.lift (fun c : B₂ ↦ (e.groupEquiv.symm c : B₁ ⧸ β₁.parabolic i))
    fun a b hab ↦ QuotientGroup.eq.mpr (by
      rw [← e.mem_parabolic_iff]
      simpa using QuotientGroup.eq.mp (Quotient.sound hab))
  left_inv x := Quotient.inductionOn' x fun _ ↦ by simp
  right_inv y := Quotient.inductionOn' y fun _ ↦ by simp

@[simp] theorem cosetEquiv_mk (e : β₁.Iso β₂) (i : I₁) (b : B₁) :
    e.cosetEquiv i (b : B₁ ⧸ β₁.parabolic i) =
      (e.groupEquiv b : B₂ ⧸ β₂.parabolic (e.typeEquiv i)) := rfl

/-- Incidence geometry equivalence induced by a coset geometry isomorphism. -/
@[expose] def toIncidenceGeometryEquiv (e : β₁.Iso β₂) :
    β₁.toIncidenceGeometry.Equiv β₂.toIncidenceGeometry where
  toEquiv :=
    { toFun := fun x ↦ ⟨e.typeEquiv x.1, e.cosetEquiv x.1 x.2⟩
      invFun := fun y ↦ ⟨e.symm.typeEquiv y.1, e.symm.cosetEquiv y.1 y.2⟩
      left_inv := fun ⟨i, x⟩ ↦ by
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
        have h1 : e.symm.typeEquiv (e.typeEquiv i) = i := e.typeEquiv.symm_apply_apply i
        refine Sigma.ext h1 ?_
        dsimp
        rw [show e.symm.groupEquiv (e.groupEquiv b) = b from e.groupEquiv.symm_apply_apply b]
        generalize e.symm.typeEquiv (e.typeEquiv i) = i' at *
        subst h1
        rfl
      right_inv := fun ⟨j, y⟩ ↦ by
        obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective y
        have h1 : e.typeEquiv (e.symm.typeEquiv j) = j := e.typeEquiv.apply_symm_apply j
        refine Sigma.ext h1 ?_
        dsimp
        rw [show e.groupEquiv (e.symm.groupEquiv c) = c from e.groupEquiv.apply_symm_apply c]
        generalize e.typeEquiv (e.symm.typeEquiv j) = j' at *
        subst h1
        rfl }
  typeEquiv := e.typeEquiv
  type_apply _ := rfl
  inc_iff {x y} := by
    obtain ⟨i, c₁⟩ := x
    obtain ⟨j, c₂⟩ := y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c₁
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c₂
    dsimp
    refine ⟨fun ⟨w, hwx, hwy⟩ ↦ ⟨e.groupEquiv.symm w,
        (e.cosetEquiv i).injective (by simpa using hwx),
        (e.cosetEquiv j).injective (by simpa using hwy)⟩,
      fun ⟨b, hbx, hby⟩ ↦ ⟨e.groupEquiv b,
        congrArg (e.cosetEquiv i) hbx, congrArg (e.cosetEquiv j) hby⟩⟩

end IsoAPI

end Iso

end FaithfulQuotientIso

end CosetGeometry

end PaperLib.DiagramGeometry
