module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Height

import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Logic.Relation
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Directed
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.FinCases

/-!
# Poset Reflection, Bound Preservation, and SCC DAG Condensation of Preorders and Digraphs

This module develops the universal poset-reflection adjunction of `Antisymmetrization α (· ≤ ·)`,
exact reflection and preservation of order-theoretic limits and Galois adjunctions, and the bridge
to strongly connected component (SCC) condensation of directed graphs, strict chain height,
topological leveling, and quotient factorization under standard Lean axioms.

1. **Universal left-adjoint poset reflection**:
   - `Order.AntisymCompareBetween.toAntisymmetrizationHom`, `antisymReflectLift`,
     `partialOrderAntisymIso`, `antisymReflectIdem`, and `antisymReflect_universalOrderIso`.
2. **Bounds, suprema, infima, directed joins, Galois connections, and lattices**:
   - `Order.AntisymCompareBetween.antisymReflect_preserves_sup_inf_bounds` and its preimage form,
     `DirectedOn (· ≤ ·)`, Galois connections/insertions, and `@[instance_reducible]` lattices.
3. **SCC DAG condensation, strict chain height, topological leveling, and factorization**:
   - `Order.AntisymCompareBetween.reachPreorder`, `antisymReachOrderIsoSCC`,
     `sccCondensation_longestChain_height`, `exists_longestWalk_condensation_of_finite`,
     `topologicalLevel`, strict linear extensions, and SCC quotient factorization.
4. **Concrete non-vacuity and sharpness witnesses**:
   - `fin3TwoCyclePreorder`, `fin3TwoCycle_antisym_witness`, and `fin3Cycle_condensation_witness`.

## Formalization notes

None.
-/

public section

open Function Relation

namespace Order.AntisymCompareBetween

/-! ### 1. Universal Left-Adjoint Poset Reflection -/

section UniversalReflection

/-- Canonical monotone quotient map from `α` onto `Antisymmetrization α (· ≤ ·)`. -/
def toAntisymmetrizationHom (α : Type*) [Preorder α] : α →o Antisymmetrization α (· ≤ ·) where
  toFun := toAntisymmetrization (α := α) (· ≤ ·)
  monotone' := toAntisymmetrization_mono

/-- Definitional unfolding of `toAntisymmetrizationHom`. -/
lemma toAntisymmetrizationHom_def (α : Type*) [Preorder α] : toAntisymmetrizationHom α =
    ⟨toAntisymmetrization (α := α) (· ≤ ·), toAntisymmetrization_mono⟩ := by rfl

/-- Function coercion of `toAntisymmetrizationHom`. -/
theorem coe_toAntisymmetrizationHom (α : Type*) [Preorder α] :
    ⇑(toAntisymmetrizationHom α) = toAntisymmetrization (α := α) (· ≤ ·) := by rfl

/-- Pointwise evaluation of `toAntisymmetrizationHom`. -/
@[simp] theorem toAntisymmetrizationHom_apply {α : Type*} [Preorder α] (a : α) :
    toAntisymmetrizationHom α a = toAntisymmetrization (α := α) (· ≤ ·) a := by rfl

/-- `toAntisymmetrizationHom α` is surjective. -/
theorem toAntisymmetrizationHom_surjective (α : Type*) [Preorder α] :
    Surjective (toAntisymmetrizationHom α) := Quotient.mk_surjective

/-- `toAntisymmetrizationHom α` preserves and reflects `≤`. -/
theorem toAntisymmetrizationHom_le_iff {α : Type*} [Preorder α] {a b : α} :
    toAntisymmetrizationHom α a ≤ toAntisymmetrizationHom α b ↔ a ≤ b := by rfl

/-- `toAntisymmetrizationHom α` preserves and reflects `<`. -/
theorem toAntisymmetrizationHom_lt_iff {α : Type*} [Preorder α] {a b : α} :
    toAntisymmetrizationHom α a < toAntisymmetrizationHom α b ↔ a < b := by rfl

/-- Equality in `Antisymmetrization α (· ≤ ·)` corresponds to mutual comparability in `α`. -/
theorem toAntisymmetrizationHom_eq_iff {α : Type*} [Preorder α] {a b : α} :
    toAntisymmetrizationHom α a = toAntisymmetrizationHom α b ↔ a ≤ b ∧ b ≤ a :=
  toAntisymmetrization_eq (· ≤ ·) a b

/-- `OrderEmbedding.ofAntisymmetrization α` is a right inverse to `toAntisymmetrizationHom α`. -/
@[simp] theorem toAntisymmetrizationHom_comp_ofAntisymmetrization (α : Type*) [Preorder α] :
    (toAntisymmetrizationHom α).comp (OrderEmbedding.ofAntisymmetrization α).toOrderHom =
      OrderHom.id := by ext q; exact toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q

/-- Unique monotone lift of `f : α →o β` into a partial order `β`. -/
def antisymReflectLift {α β : Type*} [Preorder α] [PartialOrder β] (f : α →o β) :
    Antisymmetrization α (· ≤ ·) →o β where
  toFun := Quotient.lift f fun _ _ h ↦ le_antisymm (f.mono h.1) (f.mono h.2)
  monotone' := fun x y hxy ↦ Quotient.inductionOn₂' x y (fun _ _ h ↦ f.mono h) hxy

/-- Definitional unfolding of `antisymReflectLift`. -/
lemma antisymReflectLift_def {α β : Type*} [Preorder α] [PartialOrder β] (f : α →o β) :
    antisymReflectLift f = ⟨Quotient.lift f fun _ _ h ↦ le_antisymm (f.mono h.1) (f.mono h.2),
      fun x y hxy ↦ Quotient.inductionOn₂' x y (fun _ _ h ↦ f.mono h) hxy⟩ := by rfl

/-- Pointwise evaluation of `antisymReflectLift` on equivalence classes. -/
@[simp] theorem antisymReflectLift_apply_mk {α β : Type*} [Preorder α] [PartialOrder β]
    (f : α →o β) (a : α) :
    antisymReflectLift f (toAntisymmetrization (α := α) (· ≤ ·) a) = f a := by rfl

/-- Composing `antisymReflectLift f` with `toAntisymmetrizationHom α` recovers `f`. -/
@[simp] theorem antisymReflectLift_comp_toAntisymmetrizationHom {α β : Type*}
    [Preorder α] [PartialOrder β] (f : α →o β) :
    (antisymReflectLift f).comp (toAntisymmetrizationHom α) = f := OrderHom.ext _ _ rfl

/-- Uniqueness of monotone factorization through `toAntisymmetrizationHom α`. -/
theorem antisymReflectLift_unique {α β : Type*} [Preorder α] [PartialOrder β]
    {f : α →o β} {g : Antisymmetrization α (· ≤ ·) →o β}
    (hg : g.comp (toAntisymmetrizationHom α) = f) : g = antisymReflectLift f := by
  ext q; exact Quotient.inductionOn' q fun a ↦ DFunLike.congr_fun hg a

/-- Equivalence characterizing `g = antisymReflectLift f`. -/
theorem antisymReflectLift_eq_iff {α β : Type*} [Preorder α] [PartialOrder β]
    {f : α →o β} {g : Antisymmetrization α (· ≤ ·) →o β} :
    g = antisymReflectLift f ↔ g.comp (toAntisymmetrizationHom α) = f :=
  ⟨fun h ↦ h ▸ antisymReflectLift_comp_toAntisymmetrizationHom f, antisymReflectLift_unique⟩

/-- `antisymReflectLift` is monotone in `f`. -/
theorem antisymReflectLift_mono {α β : Type*} [Preorder α] [PartialOrder β] :
    Monotone (antisymReflectLift (α := α) (β := β)) :=
  fun _ _ hfg q ↦ Quotient.inductionOn' q fun a ↦ hfg a

/-- `antisymReflectLift` preserves and reflects the pointwise order on `OrderHom`. -/
@[simp] theorem antisymReflectLift_le_iff {α β : Type*} [Preorder α] [PartialOrder β]
    {f g : α →o β} : antisymReflectLift f ≤ antisymReflectLift g ↔ f ≤ g :=
  ⟨fun h a ↦ h (toAntisymmetrization (α := α) (· ≤ ·) a), fun h ↦ antisymReflectLift_mono h⟩

/-- Lifting `toAntisymmetrizationHom α` yields the identity on `Antisymmetrization α (· ≤ ·)`. -/
@[simp] theorem antisymReflectLift_toAntisymmetrizationHom (α : Type*) [Preorder α] :
    antisymReflectLift (toAntisymmetrizationHom α) = OrderHom.id :=
  (antisymReflectLift_unique (OrderHom.id_comp _)).symm

/-- Functoriality of `antisymReflectLift` with respect to post-composition. -/
theorem antisymReflectLift_comp {α β γ : Type*} [Preorder α] [PartialOrder β] [PartialOrder γ]
    (g : β →o γ) (f : α →o β) : antisymReflectLift (g.comp f) = g.comp (antisymReflectLift f) :=
  (antisymReflectLift_unique (by
    rw [OrderHom.comp_assoc, antisymReflectLift_comp_toAntisymmetrizationHom])).symm

/-- `OrderHom.antisymmetrization` preserves the identity homomorphism. -/
@[simp] theorem orderHom_antisymmetrization_id (α : Type*) [Preorder α] :
    (OrderHom.id : α →o α).antisymmetrization = OrderHom.id := by
  ext q; exact Quotient.inductionOn' q fun a ↦ OrderHom.antisymmetrization_apply_mk OrderHom.id a

/-- `OrderHom.antisymmetrization` preserves composition of order homomorphisms. -/
theorem orderHom_antisymmetrization_comp {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    (g : β →o γ) (f : α →o β) :
    (g.comp f).antisymmetrization = g.antisymmetrization.comp f.antisymmetrization := by
  ext q; exact Quotient.inductionOn' q fun _ ↦ rfl

/-- Naturality square of the poset-reflection unit `toAntisymmetrizationHom`. -/
theorem orderHom_antisymmetrization_comp_toAntisymmetrizationHom {α β : Type*}
    [Preorder α] [Preorder β] (f : α →o β) :
    f.antisymmetrization.comp (toAntisymmetrizationHom α) =
      (toAntisymmetrizationHom β).comp f := OrderHom.ext _ _ rfl

/-- Compatibility of `antisymReflectLift` with `OrderHom.antisymmetrization`. -/
theorem antisymReflectLift_comp_antisymmetrization {α β γ : Type*}
    [Preorder α] [Preorder β] [PartialOrder γ] (g : β →o γ) (f : α →o β) :
    antisymReflectLift (g.comp f) = (antisymReflectLift g).comp f.antisymmetrization := by
  refine (antisymReflectLift_unique ?_).symm
  rw [OrderHom.comp_assoc, orderHom_antisymmetrization_comp_toAntisymmetrizationHom,
    ← OrderHom.comp_assoc, antisymReflectLift_comp_toAntisymmetrizationHom]

/-- When `α` is a `PartialOrder`, `Antisymmetrization α (· ≤ ·)` is order-isomorphic to `α`. -/
def partialOrderAntisymIso (α : Type*) [PartialOrder α] :
    Antisymmetrization α (· ≤ ·) ≃o α where
  toFun := antisymReflectLift OrderHom.id
  invFun := toAntisymmetrization (α := α) (· ≤ ·)
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv _ := rfl
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ Iff.rfl

/-- Evaluation of `partialOrderAntisymIso` on equivalence classes. -/
@[simp] theorem partialOrderAntisymIso_apply_mk {α : Type*} [PartialOrder α] (a : α) :
    partialOrderAntisymIso α (toAntisymmetrization (α := α) (· ≤ ·) a) = a := by rfl

/-- Evaluation of `(partialOrderAntisymIso α).symm`. -/
@[simp] theorem partialOrderAntisymIso_symm_apply {α : Type*} [PartialOrder α] (a : α) :
    (partialOrderAntisymIso α).symm a = toAntisymmetrization (α := α) (· ≤ ·) a := by rfl

/-- The underlying `OrderHom` of `partialOrderAntisymIso α`. -/
theorem partialOrderAntisymIso_toOrderHom (α : Type*) [PartialOrder α] :
    (partialOrderAntisymIso α).toOrderEmbedding.toOrderHom =
      antisymReflectLift OrderHom.id := by rfl

/-- Idempotence of poset reflection for any preorder `α`. -/
def antisymReflectIdem (α : Type*) [Preorder α] :
    Antisymmetrization (Antisymmetrization α (· ≤ ·)) (· ≤ ·) ≃o Antisymmetrization α (· ≤ ·) :=
  partialOrderAntisymIso (Antisymmetrization α (· ≤ ·))

/-- Evaluation of `antisymReflectIdem` on equivalence classes. -/
@[simp] theorem antisymReflectIdem_apply_mk {α : Type*} [Preorder α]
    (q : Antisymmetrization α (· ≤ ·)) : antisymReflectIdem α
      (toAntisymmetrization (α := Antisymmetrization α (· ≤ ·)) (· ≤ ·) q) = q := by rfl

/-- Evaluation of `(antisymReflectIdem α).symm`. -/
@[simp] theorem antisymReflectIdem_symm_apply {α : Type*} [Preorder α]
    (q : Antisymmetrization α (· ≤ ·)) : (antisymReflectIdem α).symm q =
      toAntisymmetrization (α := Antisymmetrization α (· ≤ ·)) (· ≤ ·) q := by rfl

/-- **Universal property of poset reflection**: pre-composition with `toAntisymmetrizationHom α`
induces `(Antisymmetrization α (· ≤ ·) →o β) ≃o (α →o β)`. -/
@[nolint defsWithUnderscore]
def antisymReflect_universalOrderIso (α β : Type*) [Preorder α] [PartialOrder β] :
    (Antisymmetrization α (· ≤ ·) →o β) ≃o (α →o β) where
  toFun g := g.comp (toAntisymmetrizationHom α)
  invFun := antisymReflectLift
  left_inv _ := (antisymReflectLift_unique rfl).symm
  right_inv := antisymReflectLift_comp_toAntisymmetrizationHom
  map_rel_iff' {_ _} :=
    ⟨fun h q ↦ Quotient.inductionOn' q fun a ↦ h a,
      fun h a ↦ h (toAntisymmetrization (α := α) (· ≤ ·) a)⟩

/-- Definitional unfolding of `antisymReflect_universalOrderIso`. -/
lemma antisymReflect_universalOrderIso_def (α β : Type*) [Preorder α] [PartialOrder β] :
    antisymReflect_universalOrderIso α β =
      RelIso.mk
        (⟨fun g ↦ g.comp (toAntisymmetrizationHom α), antisymReflectLift,
          fun _ ↦ (antisymReflectLift_unique rfl).symm,
          fun f ↦ antisymReflectLift_comp_toAntisymmetrizationHom f⟩ :
          (Antisymmetrization α (· ≤ ·) →o β) ≃ (α →o β))
        (fun {g₁ g₂} ↦
          ⟨fun h q ↦ Quotient.inductionOn' q fun a ↦ by
            have ha := h a
            change g₁ (toAntisymmetrizationHom α a) ≤ g₂ (toAntisymmetrizationHom α a) at ha
            rwa [toAntisymmetrizationHom_apply] at ha,
            fun h a ↦ h (toAntisymmetrizationHom α a)⟩) := by rfl

/-- Forward evaluation of `antisymReflect_universalOrderIso`. -/
@[simp] theorem antisymReflect_universalOrderIso_apply {α β : Type*} [Preorder α] [PartialOrder β]
    (g : Antisymmetrization α (· ≤ ·) →o β) :
    antisymReflect_universalOrderIso α β g = g.comp (toAntisymmetrizationHom α) := by rfl

/-- Inverse evaluation of `antisymReflect_universalOrderIso`. -/
@[simp] theorem antisymReflect_universalOrderIso_symm_apply {α β : Type*}
    [Preorder α] [PartialOrder β] (f : α →o β) :
    (antisymReflect_universalOrderIso α β).symm f = antisymReflectLift f := by rfl

/-- Naturality of `antisymReflect_universalOrderIso` in the codomain partial order `β`. -/
theorem antisymReflect_universalOrderIso_natural_right {α β γ : Type*}
    [Preorder α] [PartialOrder β] [PartialOrder γ]
    (h : β →o γ) (g : Antisymmetrization α (· ≤ ·) →o β) :
    antisymReflect_universalOrderIso α γ (h.comp g) =
      h.comp (antisymReflect_universalOrderIso α β g) := by rfl

/-- Naturality of `(antisymReflect_universalOrderIso _ _).symm` in the codomain `β`. -/
theorem antisymReflect_universalOrderIso_symm_natural_right {α β γ : Type*}
    [Preorder α] [PartialOrder β] [PartialOrder γ] (h : β →o γ) (f : α →o β) :
    (antisymReflect_universalOrderIso α γ).symm (h.comp f) =
      h.comp ((antisymReflect_universalOrderIso α β).symm f) := antisymReflectLift_comp h f

/-- Naturality of `antisymReflect_universalOrderIso` in the domain preorder `α`. -/
theorem antisymReflect_universalOrderIso_natural_left {α α' β : Type*}
    [Preorder α] [Preorder α'] [PartialOrder β]
    (k : α' →o α) (g : Antisymmetrization α (· ≤ ·) →o β) :
    antisymReflect_universalOrderIso α' β (g.comp k.antisymmetrization) =
      (antisymReflect_universalOrderIso α β g).comp k := OrderHom.ext _ _ rfl

/-- Naturality of `(antisymReflect_universalOrderIso _ _).symm` in the domain preorder `α`. -/
theorem antisymReflect_universalOrderIso_symm_natural_left {α α' β : Type*}
    [Preorder α] [Preorder α'] [PartialOrder β] (k : α' →o α) (f : α →o β) :
    (antisymReflect_universalOrderIso α' β).symm (f.comp k) =
      ((antisymReflect_universalOrderIso α β).symm f).comp k.antisymmetrization :=
  antisymReflectLift_comp_antisymmetrization f k

/-- Compatibility of `OrderIso.dualAntisymmetrization` with `toAntisymmetrizationHom`. -/
theorem dualAntisymmetrization_apply_toDual {α : Type*} [Preorder α] (a : α) :
    OrderIso.dualAntisymmetrization α (OrderDual.toDual (toAntisymmetrizationHom α a)) =
      toAntisymmetrizationHom αᵒᵈ (OrderDual.toDual a) := by rfl

end UniversalReflection

/-! ### 2. Bounds, Suprema, Infima, Directed Joins, Galois Connections, and Lattices -/

section BoundsAndLimits

variable {α : Type*} [Preorder α]

/-- Membership in `upperBounds` of an image under `toAntisymmetrization`. -/
theorem mem_upperBounds_image_toAntisymmetrization_iff {s : Set α} {a : α} :
    toAntisymmetrization (α := α) (· ≤ ·) a ∈
        upperBounds (toAntisymmetrization (α := α) (· ≤ ·) '' s) ↔ a ∈ upperBounds s :=
  ⟨fun h x hx ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp (h ⟨x, hx, rfl⟩),
    by rintro h _ ⟨x, hx, rfl⟩; exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr (h hx)⟩

/-- Membership in `lowerBounds` of an image under `toAntisymmetrization`. -/
theorem mem_lowerBounds_image_toAntisymmetrization_iff {s : Set α} {a : α} :
    toAntisymmetrization (α := α) (· ≤ ·) a ∈
        lowerBounds (toAntisymmetrization (α := α) (· ≤ ·) '' s) ↔ a ∈ lowerBounds s :=
  ⟨fun h x hx ↦ toAntisymmetrization_le_toAntisymmetrization_iff.mp (h ⟨x, hx, rfl⟩),
    by rintro h _ ⟨x, hx, rfl⟩; exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr (h hx)⟩

/-- Exact formula for `upperBounds` of the image of `s` under `toAntisymmetrization`. -/
theorem upperBounds_image_toAntisymmetrization (s : Set α) :
    upperBounds (toAntisymmetrization (α := α) (· ≤ ·) '' s) =
      toAntisymmetrization (α := α) (· ≤ ·) '' upperBounds s := by
  ext q; induction q using Antisymmetrization.induction_on with | h a =>
  exact ⟨fun h ↦ ⟨a, mem_upperBounds_image_toAntisymmetrization_iff.mp h, rfl⟩,
    by rintro ⟨b, hb, hba⟩; rw [← hba]; exact mem_upperBounds_image_toAntisymmetrization_iff.mpr hb⟩

/-- Exact formula for `lowerBounds` of the image of `s` under `toAntisymmetrization`. -/
theorem lowerBounds_image_toAntisymmetrization (s : Set α) :
    lowerBounds (toAntisymmetrization (α := α) (· ≤ ·) '' s) =
      toAntisymmetrization (α := α) (· ≤ ·) '' lowerBounds s := by
  ext q; induction q using Antisymmetrization.induction_on with | h a =>
  exact ⟨fun h ↦ ⟨a, mem_lowerBounds_image_toAntisymmetrization_iff.mp h, rfl⟩,
    by rintro ⟨b, hb, hba⟩; rw [← hba]; exact mem_lowerBounds_image_toAntisymmetrization_iff.mpr hb⟩

/-- Membership in `upperBounds` of a preimage under `toAntisymmetrization`. -/
theorem mem_upperBounds_preimage_toAntisymmetrization_iff
    {t : Set (Antisymmetrization α (· ≤ ·))} {a : α} :
    a ∈ upperBounds (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) ↔
      toAntisymmetrization (α := α) (· ≤ ·) a ∈ upperBounds t := by
  rw [← mem_upperBounds_image_toAntisymmetrization_iff,
    Set.image_preimage_eq (f := toAntisymmetrization (α := α) (· ≤ ·)) t Quotient.mk_surjective]

/-- Membership in `lowerBounds` of a preimage under `toAntisymmetrization`. -/
theorem mem_lowerBounds_preimage_toAntisymmetrization_iff
    {t : Set (Antisymmetrization α (· ≤ ·))} {a : α} :
    a ∈ lowerBounds (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) ↔
      toAntisymmetrization (α := α) (· ≤ ·) a ∈ lowerBounds t := by
  rw [← mem_lowerBounds_image_toAntisymmetrization_iff,
    Set.image_preimage_eq (f := toAntisymmetrization (α := α) (· ≤ ·)) t Quotient.mk_surjective]

/-- Exact characterization of `IsLeast` on `toAntisymmetrization (· ≤ ·) '' s`. -/
theorem isLeast_image_toAntisymmetrization_iff {s : Set α} {q : Antisymmetrization α (· ≤ ·)} :
    IsLeast (toAntisymmetrization (α := α) (· ≤ ·) '' s) q ↔
      ∃ a : α, IsLeast s a ∧ toAntisymmetrization (α := α) (· ≤ ·) a = q :=
  ⟨by rintro ⟨⟨a, ha, rfl⟩, hlb⟩
      exact ⟨a, ⟨ha, mem_lowerBounds_image_toAntisymmetrization_iff.mp hlb⟩, rfl⟩,
    by rintro ⟨a, ha, rfl⟩
       exact ⟨⟨a, ha.1, rfl⟩, mem_lowerBounds_image_toAntisymmetrization_iff.mpr ha.2⟩⟩

/-- Exact characterization of `IsGreatest` on `toAntisymmetrization (· ≤ ·) '' s`. -/
theorem isGreatest_image_toAntisymmetrization_iff {s : Set α} {q : Antisymmetrization α (· ≤ ·)} :
    IsGreatest (toAntisymmetrization (α := α) (· ≤ ·) '' s) q ↔
      ∃ a : α, IsGreatest s a ∧ toAntisymmetrization (α := α) (· ≤ ·) a = q :=
  ⟨by rintro ⟨⟨a, ha, rfl⟩, hub⟩
      exact ⟨a, ⟨ha, mem_upperBounds_image_toAntisymmetrization_iff.mp hub⟩, rfl⟩,
    by rintro ⟨a, ha, rfl⟩
       exact ⟨⟨a, ha.1, rfl⟩, mem_upperBounds_image_toAntisymmetrization_iff.mpr ha.2⟩⟩

/-- Exact preservation and reflection of `IsLUB` across `toAntisymmetrization` on images. -/
theorem isLUB_image_toAntisymmetrization_iff {s : Set α} {a : α} :
    IsLUB (toAntisymmetrization (α := α) (· ≤ ·) '' s)
        (toAntisymmetrization (α := α) (· ≤ ·) a) ↔ IsLUB s a := by
  simp only [IsLUB, IsLeast, mem_upperBounds_image_toAntisymmetrization_iff]
  rw [upperBounds_image_toAntisymmetrization, mem_lowerBounds_image_toAntisymmetrization_iff]

/-- Exact preservation and reflection of `IsGLB` across `toAntisymmetrization` on images. -/
theorem isGLB_image_toAntisymmetrization_iff {s : Set α} {a : α} :
    IsGLB (toAntisymmetrization (α := α) (· ≤ ·) '' s)
        (toAntisymmetrization (α := α) (· ≤ ·) a) ↔ IsGLB s a := by
  simp only [IsGLB, IsGreatest, mem_lowerBounds_image_toAntisymmetrization_iff]
  rw [lowerBounds_image_toAntisymmetrization, mem_upperBounds_image_toAntisymmetrization_iff]

/-- Exact preservation and reflection of `IsLUB` for preimages under `toAntisymmetrization`. -/
theorem isLUB_preimage_toAntisymmetrization_iff
    {t : Set (Antisymmetrization α (· ≤ ·))} {a : α} :
    IsLUB (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) a ↔
      IsLUB t (toAntisymmetrization (α := α) (· ≤ ·) a) := by
  rw [← isLUB_image_toAntisymmetrization_iff,
    Set.image_preimage_eq (f := toAntisymmetrization (α := α) (· ≤ ·)) t Quotient.mk_surjective]

/-- Exact preservation and reflection of `IsGLB` for preimages under `toAntisymmetrization`. -/
theorem isGLB_preimage_toAntisymmetrization_iff
    {t : Set (Antisymmetrization α (· ≤ ·))} {a : α} :
    IsGLB (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) a ↔
      IsGLB t (toAntisymmetrization (α := α) (· ≤ ·) a) := by
  rw [← isGLB_image_toAntisymmetrization_iff,
    Set.image_preimage_eq (f := toAntisymmetrization (α := α) (· ≤ ·)) t Quotient.mk_surjective]

/-- **Exact reflection and preservation of bounds, suprema, and infima** on images. -/
theorem antisymReflect_preserves_sup_inf_bounds (s : Set α) (a : α) :
    (toAntisymmetrization (α := α) (· ≤ ·) a ∈ upperBounds
        (toAntisymmetrization (α := α) (· ≤ ·) '' s) ↔ a ∈ upperBounds s) ∧
      (toAntisymmetrization (α := α) (· ≤ ·) a ∈ lowerBounds
        (toAntisymmetrization (α := α) (· ≤ ·) '' s) ↔ a ∈ lowerBounds s) ∧
      (IsLUB (toAntisymmetrization (α := α) (· ≤ ·) '' s)
        (toAntisymmetrization (α := α) (· ≤ ·) a) ↔ IsLUB s a) ∧
      (IsGLB (toAntisymmetrization (α := α) (· ≤ ·) '' s)
        (toAntisymmetrization (α := α) (· ≤ ·) a) ↔ IsGLB s a) :=
  ⟨mem_upperBounds_image_toAntisymmetrization_iff, mem_lowerBounds_image_toAntisymmetrization_iff,
    isLUB_image_toAntisymmetrization_iff, isGLB_image_toAntisymmetrization_iff⟩

/-- Preimage form of `antisymReflect_preserves_sup_inf_bounds`. -/
theorem antisymReflect_preserves_sup_inf_bounds_preimage
    (t : Set (Antisymmetrization α (· ≤ ·))) (a : α) :
    (a ∈ upperBounds (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) ↔
        toAntisymmetrization (α := α) (· ≤ ·) a ∈ upperBounds t) ∧
      (a ∈ lowerBounds (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) ↔
        toAntisymmetrization (α := α) (· ≤ ·) a ∈ lowerBounds t) ∧
      (IsLUB (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) a ↔
        IsLUB t (toAntisymmetrization (α := α) (· ≤ ·) a)) ∧
      (IsGLB (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) a ↔
        IsGLB t (toAntisymmetrization (α := α) (· ≤ ·) a)) :=
  ⟨mem_upperBounds_preimage_toAntisymmetrization_iff,
    mem_lowerBounds_preimage_toAntisymmetrization_iff,
    isLUB_preimage_toAntisymmetrization_iff, isGLB_preimage_toAntisymmetrization_iff⟩

end BoundsAndLimits

section DirectedAndGalois

/-- `toAntisymmetrization` is left adjoint to `ofAntisymmetrization`. -/
theorem toAntisymmetrization_galoisConnection (α : Type*) [Preorder α] :
    GaloisConnection (toAntisymmetrization (α := α) (· ≤ ·)) (ofAntisymmetrization (· ≤ ·)) :=
  fun _ _ ↦ by
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff (α := α),
      toAntisymmetrization_ofAntisymmetrization]

/-- `toAntisymmetrization` and `ofAntisymmetrization` form a `GaloisInsertion`. -/
noncomputable def toAntisymmetrizationGaloisInsertion (α : Type*) [Preorder α] :
    GaloisInsertion (toAntisymmetrization (α := α) (· ≤ ·)) (ofAntisymmetrization (· ≤ ·)) :=
  (toAntisymmetrization_galoisConnection α).toGaloisInsertion fun q ↦ by
    rw [toAntisymmetrization_ofAntisymmetrization]

/-- `ofAntisymmetrization` is also left adjoint to `toAntisymmetrization`. -/
theorem ofAntisymmetrization_galoisConnection (α : Type*) [Preorder α] :
    GaloisConnection (ofAntisymmetrization (α := α) (· ≤ ·)) (toAntisymmetrization (· ≤ ·)) :=
  fun _ _ ↦ by
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff (α := α),
      toAntisymmetrization_ofAntisymmetrization]

/-- `ofAntisymmetrization` and `toAntisymmetrization` form a `GaloisCoinsertion`. -/
noncomputable def ofAntisymmetrizationGaloisCoinsertion (α : Type*) [Preorder α] :
    GaloisCoinsertion (ofAntisymmetrization (α := α) (· ≤ ·))
      (toAntisymmetrization (α := α) (· ≤ ·)) where
  choice a _ := toAntisymmetrization (α := α) (· ≤ ·) a
  gc := ofAntisymmetrization_galoisConnection α
  u_l_le q := by rw [toAntisymmetrization_ofAntisymmetrization]
  choice_eq _ _ := rfl

variable {α β : Type*} [Preorder α] [Preorder β]

/-- `DirectedOn (· ≤ ·)` is preserved and reflected across `toAntisymmetrization` on images. -/
theorem directedOn_image_toAntisymmetrization_iff {s : Set α} :
    DirectedOn (· ≤ ·) (toAntisymmetrization (α := α) (· ≤ ·) '' s) ↔ DirectedOn (· ≤ ·) s :=
  ⟨fun hd x hx y hy ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hxz, hyz⟩ := hd _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨z, hz, hxz, hyz⟩,
    by rintro hd _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
       obtain ⟨z, hz, hxz, hyz⟩ := hd x hx y hy
       exact ⟨toAntisymmetrization (α := α) (· ≤ ·) z, ⟨z, hz, rfl⟩, hxz, hyz⟩⟩

/-- `DirectedOn (· ≤ ·)` is preserved and reflected on preimages. -/
theorem directedOn_preimage_toAntisymmetrization_iff {t : Set (Antisymmetrization α (· ≤ ·))} :
    DirectedOn (· ≤ ·) (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t) ↔ DirectedOn (· ≤ ·) t := by
  rw [← directedOn_image_toAntisymmetrization_iff,
    Set.image_preimage_eq (f := toAntisymmetrization (α := α) (· ≤ ·)) t Quotient.mk_surjective]

/-- `(l, u)` forms a Galois connection iff `(l.antisymmetrization, u.antisymmetrization)` does. -/
theorem galoisConnection_antisymmetrization_iff (l : α →o β) (u : β →o α) :
    GaloisConnection l.antisymmetrization u.antisymmetrization ↔ GaloisConnection l u :=
  ⟨fun h a b ↦ h (toAntisymmetrization (α := α) (· ≤ ·) a)
      (toAntisymmetrization (α := β) (· ≤ ·) b),
    fun h x y ↦ Quotient.inductionOn₂' x y fun a b ↦ h a b⟩

/-- Every Galois connection between preorders descends to their antisymmetrizations. -/
theorem galoisConnection_antisymmetrization {l : α → β} {u : β → α} (gc : GaloisConnection l u) :
    GaloisConnection (OrderHom.mk l gc.monotone_l).antisymmetrization
      (OrderHom.mk u gc.monotone_u).antisymmetrization :=
  (galoisConnection_antisymmetrization_iff ⟨l, gc.monotone_l⟩ ⟨u, gc.monotone_u⟩).mpr gc

/-- Every Galois insertion between preorders descends to their antisymmetrizations. -/
def galoisInsertionAntisymmetrization {l : α → β} {u : β → α} (gi : GaloisInsertion l u) :
    GaloisInsertion (OrderHom.mk l gi.gc.monotone_l).antisymmetrization
      (OrderHom.mk u gi.gc.monotone_u).antisymmetrization :=
  (galoisConnection_antisymmetrization gi.gc).toGaloisInsertion fun q ↦
    Quotient.inductionOn' q fun b ↦ gi.le_l_u b

/-- Equivalence of `GaloisInsertion` under `OrderHom.antisymmetrization`. -/
theorem galoisInsertion_antisymmetrization_iff (l : α →o β) (u : β →o α) :
    Nonempty (GaloisInsertion l.antisymmetrization u.antisymmetrization) ↔
      Nonempty (GaloisInsertion l u) :=
  ⟨fun ⟨gi⟩ ↦ ⟨((galoisConnection_antisymmetrization_iff l u).mp gi.gc).toGaloisInsertion
      fun b ↦ gi.le_l_u (toAntisymmetrization (α := β) (· ≤ ·) b)⟩,
    fun ⟨gi⟩ ↦ ⟨galoisInsertionAntisymmetrization gi⟩⟩

/-- `(l, u)` is a Galois connection iff `(antisymReflectLift l, toAntisymmetrizationHom α ∘ u)`
is, for `γ` a partial order. -/
theorem galoisConnection_antisymReflectLift_iff {γ : Type*} [PartialOrder γ]
    (l : α →o γ) (u : γ →o α) :
    GaloisConnection (antisymReflectLift l) ((toAntisymmetrizationHom α).comp u) ↔
      GaloisConnection l u :=
  ⟨fun h a c ↦ h (toAntisymmetrization (α := α) (· ≤ ·) a) c,
    fun h q c ↦ Quotient.inductionOn' q (fun a ↦ h a c)⟩

end DirectedAndGalois

section InducedLattices

variable {α : Type*} [Preorder α]

/-- Explicit `Lattice` on `Antisymmetrization α (· ≤ ·)` from pre-lattice `sup` and `inf`. -/
@[instance_reducible] def antisymmetrizationLatticeOfOp (sup inf : α → α → α)
    (isLUB_pair : ∀ a b : α, IsLUB {a, b} (sup a b))
    (isGLB_pair : ∀ a b : α, IsGLB {a, b} (inf a b)) : Lattice (Antisymmetrization α (· ≤ ·)) :=
  let qSup : Antisymmetrization α (· ≤ ·) → Antisymmetrization α (· ≤ ·) →
      Antisymmetrization α (· ≤ ·) :=
    Quotient.lift₂ (fun a b ↦ toAntisymmetrization (α := α) (· ≤ ·) (sup a b))
      fun a₁ b₁ a₂ b₂ ha hb ↦ by
        have hsub : upperBounds ({a₁, b₁} : Set α) = upperBounds ({a₂, b₂} : Set α) := by
          ext c; simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
            forall_eq_or_imp, forall_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ha.2.trans h1, hb.2.trans h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨ha.1.trans h1, hb.1.trans h2⟩⟩
        have h2' := (isLUB_congr hsub).mpr (isLUB_pair a₂ b₂)
        exact (toAntisymmetrization_eq (· ≤ ·) _ _).mpr
          ⟨(isLUB_pair a₁ b₁).2 h2'.1, h2'.2 (isLUB_pair a₁ b₁).1⟩
  let qInf : Antisymmetrization α (· ≤ ·) → Antisymmetrization α (· ≤ ·) →
      Antisymmetrization α (· ≤ ·) :=
    Quotient.lift₂ (fun a b ↦ toAntisymmetrization (α := α) (· ≤ ·) (inf a b))
      fun a₁ b₁ a₂ b₂ ha hb ↦ by
        have hsub : lowerBounds ({a₁, b₁} : Set α) = lowerBounds ({a₂, b₂} : Set α) := by
          ext c; simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
            forall_eq_or_imp, forall_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans ha.1, h2.trans hb.1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1.trans ha.2, h2.trans hb.2⟩⟩
        have h2' := (isGLB_congr hsub).mpr (isGLB_pair a₂ b₂)
        exact (toAntisymmetrization_eq (· ≤ ·) _ _).mpr
          ⟨h2'.2 (isGLB_pair a₁ b₁).1, (isGLB_pair a₁ b₁).2 h2'.1⟩
  Lattice.ofIsLUBofIsGLB qSup qInf
    (fun x y ↦ by
      induction x using Antisymmetrization.induction_on with | h a =>
      induction y using Antisymmetrization.induction_on with | h b =>
      rw [← Set.image_pair]; exact isLUB_image_toAntisymmetrization_iff.mpr (isLUB_pair a b))
    (fun x y ↦ by
      induction x using Antisymmetrization.induction_on with | h a =>
      induction y using Antisymmetrization.induction_on with | h b =>
      rw [← Set.image_pair]; exact isGLB_image_toAntisymmetrization_iff.mpr (isGLB_pair a b))

/-- `antisymmetrizationLatticeOfOp` inherits Mathlib's `PartialOrder`. -/
theorem antisymmetrizationLatticeOfOp_toPartialOrder (sup inf : α → α → α)
    (isLUB_pair : ∀ a b : α, IsLUB {a, b} (sup a b))
    (isGLB_pair : ∀ a b : α, IsGLB {a, b} (inf a b)) :
    (antisymmetrizationLatticeOfOp sup inf isLUB_pair isGLB_pair).toPartialOrder =
      (inferInstance : PartialOrder (Antisymmetrization α (· ≤ ·))) := by rfl

/-- Join evaluation in `antisymmetrizationLatticeOfOp`. -/
@[simp] theorem antisymmetrizationLatticeOfOp_sup (sup inf : α → α → α)
    (isLUB_pair : ∀ a b : α, IsLUB {a, b} (sup a b))
    (isGLB_pair : ∀ a b : α, IsGLB {a, b} (inf a b)) (a b : α) :
    @Max.max _ (antisymmetrizationLatticeOfOp sup inf isLUB_pair isGLB_pair).toMax
        (toAntisymmetrization (α := α) (· ≤ ·) a) (toAntisymmetrization (α := α) (· ≤ ·) b) =
      toAntisymmetrization (α := α) (· ≤ ·) (sup a b) := by rfl

/-- Meet evaluation in `antisymmetrizationLatticeOfOp`. -/
@[simp] theorem antisymmetrizationLatticeOfOp_inf (sup inf : α → α → α)
    (isLUB_pair : ∀ a b : α, IsLUB {a, b} (sup a b))
    (isGLB_pair : ∀ a b : α, IsGLB {a, b} (inf a b)) (a b : α) :
    @Min.min _ (antisymmetrizationLatticeOfOp sup inf isLUB_pair isGLB_pair).toMin
        (toAntisymmetrization (α := α) (· ≤ ·) a) (toAntisymmetrization (α := α) (· ≤ ·) b) =
      toAntisymmetrization (α := α) (· ≤ ·) (inf a b) := by rfl

/-- Explicit `Lattice` on `Antisymmetrization α (· ≤ ·)` from binary sup/inf existence. -/
@[instance_reducible] noncomputable def antisymmetrizationLatticeOfExistsLUBGLB
    (hsup : ∀ a b : α, ∃ s : α, IsLUB {a, b} s) (hinf : ∀ a b : α, ∃ i : α, IsGLB {a, b} i) :
    Lattice (Antisymmetrization α (· ≤ ·)) :=
  antisymmetrizationLatticeOfOp (fun a b ↦ Classical.choose (hsup a b))
    (fun a b ↦ Classical.choose (hinf a b)) (fun a b ↦ Classical.choose_spec (hsup a b))
    (fun a b ↦ Classical.choose_spec (hinf a b))

/-- `antisymmetrizationLatticeOfExistsLUBGLB` inherits Mathlib's `PartialOrder`. -/
theorem antisymmetrizationLatticeOfExistsLUBGLB_toPartialOrder
    (hsup : ∀ a b : α, ∃ s : α, IsLUB {a, b} s) (hinf : ∀ a b : α, ∃ i : α, IsGLB {a, b} i) :
    (antisymmetrizationLatticeOfExistsLUBGLB hsup hinf).toPartialOrder =
      (inferInstance : PartialOrder (Antisymmetrization α (· ≤ ·))) := by rfl

/-- Binary join characterization in `antisymmetrizationLatticeOfExistsLUBGLB`. -/
theorem antisymmetrizationLatticeOfExistsLUBGLB_sup_eq
    (hsup : ∀ a b : α, ∃ s : α, IsLUB {a, b} s) (hinf : ∀ a b : α, ∃ i : α, IsGLB {a, b} i)
    {a b s : α} (hs : IsLUB {a, b} s) :
    @Max.max _ (antisymmetrizationLatticeOfExistsLUBGLB hsup hinf).toMax
        (toAntisymmetrization (α := α) (· ≤ ·) a) (toAntisymmetrization (α := α) (· ≤ ·) b) =
      toAntisymmetrization (α := α) (· ≤ ·) s :=
  have hs₀ := Classical.choose_spec (hsup a b)
  (toAntisymmetrization_eq (· ≤ ·) _ s).mpr ⟨hs₀.2 hs.1, hs.2 hs₀.1⟩

/-- Binary meet characterization in `antisymmetrizationLatticeOfExistsLUBGLB`. -/
theorem antisymmetrizationLatticeOfExistsLUBGLB_inf_eq
    (hsup : ∀ a b : α, ∃ s : α, IsLUB {a, b} s) (hinf : ∀ a b : α, ∃ i : α, IsGLB {a, b} i)
    {a b i : α} (hi : IsGLB {a, b} i) :
    @Min.min _ (antisymmetrizationLatticeOfExistsLUBGLB hsup hinf).toMin
        (toAntisymmetrization (α := α) (· ≤ ·) a) (toAntisymmetrization (α := α) (· ≤ ·) b) =
      toAntisymmetrization (α := α) (· ≤ ·) i :=
  have hi₀ := Classical.choose_spec (hinf a b)
  (toAntisymmetrization_eq (· ≤ ·) _ i).mpr ⟨hi.2 hi₀.1, hi₀.2 hi.1⟩

/-- Explicit `CompleteLattice` on `Antisymmetrization α (· ≤ ·)` from `IsLUB` existence. -/
@[instance_reducible] noncomputable def antisymmetrizationCompleteLatticeOfExistsLUB
    (hlub : ∀ s : Set α, ∃ a : α, IsLUB s a) : CompleteLattice (Antisymmetrization α (· ≤ ·)) :=
  @completeLatticeOfSup (Antisymmetrization α (· ≤ ·)) _
    ⟨fun t ↦ toAntisymmetrization (α := α) (· ≤ ·)
      (Classical.choose (hlub (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t)))⟩
    fun t ↦ isLUB_preimage_toAntisymmetrization_iff.mp
      (Classical.choose_spec (hlub (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t)))

/-- `antisymmetrizationCompleteLatticeOfExistsLUB` inherits Mathlib's `PartialOrder`. -/
theorem antisymmetrizationCompleteLatticeOfExistsLUB_toPartialOrder
    (hlub : ∀ s : Set α, ∃ a : α, IsLUB s a) :
    (antisymmetrizationCompleteLatticeOfExistsLUB hlub).toPartialOrder =
      (inferInstance : PartialOrder (Antisymmetrization α (· ≤ ·))) := by rfl

/-- Suprema in `antisymmetrizationCompleteLatticeOfExistsLUB` match `IsLUB` in `α`. -/
theorem antisymmetrizationCompleteLatticeOfExistsLUB_sSup_eq
    (hlub : ∀ s : Set α, ∃ a : α, IsLUB s a) {s : Set α} {a : α} (ha : IsLUB s a) :
    @SupSet.sSup _ (antisymmetrizationCompleteLatticeOfExistsLUB hlub).toSupSet
        (toAntisymmetrization (α := α) (· ≤ ·) '' s) =
      toAntisymmetrization (α := α) (· ≤ ·) a :=
  (@isLUB_sSup _ (antisymmetrizationCompleteLatticeOfExistsLUB hlub).toCompleteSemilatticeSup
    (toAntisymmetrization (α := α) (· ≤ ·) '' s)).unique
      (isLUB_image_toAntisymmetrization_iff.mpr ha)

/-- Infima in `antisymmetrizationCompleteLatticeOfExistsLUB` match `IsGLB` in `α`. -/
theorem antisymmetrizationCompleteLatticeOfExistsLUB_sInf_eq
    (hlub : ∀ s : Set α, ∃ a : α, IsLUB s a) {s : Set α} {a : α} (ha : IsGLB s a) :
    @InfSet.sInf _ (antisymmetrizationCompleteLatticeOfExistsLUB hlub).toInfSet
        (toAntisymmetrization (α := α) (· ≤ ·) '' s) =
      toAntisymmetrization (α := α) (· ≤ ·) a :=
  (@isGLB_sInf _ (antisymmetrizationCompleteLatticeOfExistsLUB hlub).toCompleteSemilatticeInf
    (toAntisymmetrization (α := α) (· ≤ ·) '' s)).unique
      (isGLB_image_toAntisymmetrization_iff.mpr ha)

/-- Explicit `CompleteLattice` on `Antisymmetrization α (· ≤ ·)` from `IsGLB` existence. -/
@[instance_reducible] noncomputable def antisymmetrizationCompleteLatticeOfExistsGLB
    (hglb : ∀ s : Set α, ∃ a : α, IsGLB s a) : CompleteLattice (Antisymmetrization α (· ≤ ·)) :=
  @completeLatticeOfInf (Antisymmetrization α (· ≤ ·)) _
    ⟨fun t ↦ toAntisymmetrization (α := α) (· ≤ ·)
      (Classical.choose (hglb (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t)))⟩
    fun t ↦ isGLB_preimage_toAntisymmetrization_iff.mp
      (Classical.choose_spec (hglb (toAntisymmetrization (α := α) (· ≤ ·) ⁻¹' t)))

/-- `antisymmetrizationCompleteLatticeOfExistsGLB` inherits Mathlib's `PartialOrder`. -/
theorem antisymmetrizationCompleteLatticeOfExistsGLB_toPartialOrder
    (hglb : ∀ s : Set α, ∃ a : α, IsGLB s a) :
    (antisymmetrizationCompleteLatticeOfExistsGLB hglb).toPartialOrder =
      (inferInstance : PartialOrder (Antisymmetrization α (· ≤ ·))) := by rfl

/-- Infima in `antisymmetrizationCompleteLatticeOfExistsGLB` match `IsGLB` in `α`. -/
theorem antisymmetrizationCompleteLatticeOfExistsGLB_sInf_eq
    (hglb : ∀ s : Set α, ∃ a : α, IsGLB s a) {s : Set α} {a : α} (ha : IsGLB s a) :
    @InfSet.sInf _ (antisymmetrizationCompleteLatticeOfExistsGLB hglb).toInfSet
        (toAntisymmetrization (α := α) (· ≤ ·) '' s) =
      toAntisymmetrization (α := α) (· ≤ ·) a :=
  (@isGLB_sInf _ (antisymmetrizationCompleteLatticeOfExistsGLB hglb).toCompleteSemilatticeInf
    (toAntisymmetrization (α := α) (· ≤ ·) '' s)).unique
      (isGLB_image_toAntisymmetrization_iff.mpr ha)

/-- Suprema in `antisymmetrizationCompleteLatticeOfExistsGLB` match `IsLUB` in `α`. -/
theorem antisymmetrizationCompleteLatticeOfExistsGLB_sSup_eq
    (hglb : ∀ s : Set α, ∃ a : α, IsGLB s a) {s : Set α} {a : α} (ha : IsLUB s a) :
    @SupSet.sSup _ (antisymmetrizationCompleteLatticeOfExistsGLB hglb).toSupSet
        (toAntisymmetrization (α := α) (· ≤ ·) '' s) =
      toAntisymmetrization (α := α) (· ≤ ·) a :=
  (@isLUB_sSup _ (antisymmetrizationCompleteLatticeOfExistsGLB hglb).toCompleteSemilatticeSup
    (toAntisymmetrization (α := α) (· ≤ ·) '' s)).unique
      (isLUB_image_toAntisymmetrization_iff.mpr ha)

end InducedLattices

/-! ### 3. SCC DAG Condensation, Chain Height, Topological Leveling, and Factorization -/

section CondensationBridge

/-- Explicit reachability preorder on `V` for a digraph `D`, defined by `ReflTransGen D.Adj`. -/
@[expose, instance_reducible]
def reachPreorder {V : Type*} (D : Digraph V) : Preorder V where
  le := ReflTransGen D.Adj
  le_refl _ := .refl
  le_trans _ _ _ := .trans

/-- Characterization of `≤` in `reachPreorder D`. -/
theorem reachPreorder_le_iff {V : Type*} (D : Digraph V) {u v : V} :
    @LE.le V (reachPreorder D).toLE u v ↔ ReflTransGen D.Adj u v := Iff.rfl

/-- Characterization of `<` in `reachPreorder D`. -/
theorem reachPreorder_lt_iff {V : Type*} (D : Digraph V) {u v : V} :
    @LT.lt V (reachPreorder D).toLT u v ↔ ReflTransGen D.Adj u v ∧ ¬ ReflTransGen D.Adj v u :=
  (reachPreorder D).lt_iff_le_not_ge u v

/-- When `D` is acyclic, `ReflTransGen D.Adj` is antisymmetric. -/
theorem reachPreorder_isAntisymm_of_isAcyclic {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    ∀ u v : V, ReflTransGen D.Adj u v → ReflTransGen D.Adj v u → u = v :=
  fun _ _ huv hvu ↦ hD.eq_of_reflTransGen huv hvu

/-- Antisymmetry of `ReflTransGen D.Adj` is equivalent to acyclicity of `D.loopless`. -/
theorem isAntisymm_reflTransGen_iff_loopless_isAcyclic {V : Type*} (D : Digraph V) :
    (∀ u v : V, ReflTransGen D.Adj u v → ReflTransGen D.Adj v u →
      u = v) ↔ D.loopless.IsAcyclic := by
  have hrt : ∀ u v : V, ReflTransGen D.loopless.Adj u v ↔ ReflTransGen D.Adj u v := fun u v ↦
    ⟨fun h ↦ ReflTransGen.mono (fun _ _ h' ↦ h'.1) u v h, fun huv ↦ by
      induction huv with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        exact (eq_or_ne x y).elim (fun h ↦ h ▸ ih) fun h ↦ ih.tail ⟨hxy, h⟩⟩
  refine ⟨fun h v hvv ↦ ?_, fun h u v huv hvu ↦
    h.eq_of_reflTransGen ((hrt u v).mpr huv) ((hrt v u).mpr hvu)⟩
  obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hvv
  exact huv.2 (h v u ((hrt v u).mp hvu) (.single huv.1)).symm

/-- Canonical order isomorphism identifying `Antisymmetrization V (ReflTransGen D.Adj)` with
`@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩`. -/
def antisymReachOrderIsoSCC {V : Type*} (D : Digraph V) :
    @OrderIso (Antisymmetrization V (ReflTransGen D.Adj))
      (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)
      (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLE inferInstance where
  toFun := @Quotient.lift V (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)
    (AntisymmRel.setoid V (ReflTransGen D.Adj)) (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩)
    fun _ _ h ↦ Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr h
  invFun := @Quotient.lift V (Antisymmetrization V (ReflTransGen D.Adj))
    (@Quiver.stronglyConnectedSetoid V ⟨D.AdjHom⟩) (toAntisymmetrization (ReflTransGen D.Adj))
    fun _ _ h ↦ (toAntisymmetrization_eq (ReflTransGen D.Adj) _ _).mpr
      ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv C := by
    obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C; rfl
  map_rel_iff' {q₁ q₂} :=
    Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ Digraph.stronglyConnectedComponent_mk_le_mk_iff

/-- Forward evaluation of `antisymReachOrderIsoSCC` on equivalence classes. -/
@[simp] theorem antisymReachOrderIsoSCC_apply_mk {V : Type*} (D : Digraph V) (v : V) :
    antisymReachOrderIsoSCC D (toAntisymmetrization (ReflTransGen D.Adj) v) =
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v := by rfl

/-- Inverse evaluation of `antisymReachOrderIsoSCC` on SCCs. -/
@[simp] theorem antisymReachOrderIsoSCC_symm_apply_mk {V : Type*} (D : Digraph V) (v : V) :
    (@OrderIso.symm _ _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLE
        inferInstance (antisymReachOrderIsoSCC D))
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) =
      toAntisymmetrization (ReflTransGen D.Adj) v := by rfl

/-- Quotient reachability factorization through `D.condensation`. -/
theorem reflTransGen_iff_reflTransGen_condensation {V : Type*} (D : Digraph V) (u v : V) :
    ReflTransGen D.Adj u v ↔
      ReflTransGen D.condensation.Adj (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u)
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) := by
  rw [Digraph.reflTransGen_condensation_iff_le, Digraph.stronglyConnectedComponent_mk_le_mk_iff]

/-- Quotient strict reachability factorization through `D.condensation`. -/
theorem strictReach_iff_transGen_condensation {V : Type*} (D : Digraph V) (u v : V) :
    (ReflTransGen D.Adj u v ∧ ¬ ReflTransGen D.Adj v u) ↔
      TransGen D.condensation.Adj (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u)
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) := by
  rw [Digraph.transGen_condensation_iff_lt, lt_iff_le_not_ge,
    Digraph.stronglyConnectedComponent_mk_le_mk_iff,
      Digraph.stronglyConnectedComponent_mk_le_mk_iff]

/-- Characterization of `ReflTransGen D.condensation.Adj` via `antisymReachOrderIsoSCC`. -/
theorem reflTransGen_condensation_apply_antisymReachOrderIsoSCC_iff {V : Type*} (D : Digraph V)
    (x y : Antisymmetrization V (ReflTransGen D.Adj)) :
    ReflTransGen D.condensation.Adj (antisymReachOrderIsoSCC D x) (antisymReachOrderIsoSCC D y) ↔
      @LE.le _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLE x y := by
  rw [Digraph.reflTransGen_condensation_iff_le]
  exact @OrderIso.le_iff_le _ _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLE _
    (antisymReachOrderIsoSCC D) x y

/-- Characterization of `TransGen D.condensation.Adj` via `antisymReachOrderIsoSCC`. -/
theorem transGen_condensation_apply_antisymReachOrderIsoSCC_iff {V : Type*} (D : Digraph V)
    (x y : Antisymmetrization V (ReflTransGen D.Adj)) :
    TransGen D.condensation.Adj (antisymReachOrderIsoSCC D x) (antisymReachOrderIsoSCC D y) ↔
      @LT.lt _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLT x y := by
  rw [Digraph.transGen_condensation_iff_lt]
  exact @OrderIso.lt_iff_lt _ _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toPreorder
    _ (antisymReachOrderIsoSCC D) x y

end CondensationBridge

section ChainHeight

/-- Equality of strict chain height `(· < ·)` between `s` and its antisymmetrization image. -/
theorem chainHeight_image_toAntisymmetrization_lt {α : Type*} [Preorder α] (s : Set α) :
    (toAntisymmetrization (α := α) (· ≤ ·) '' s).chainHeight (· < ·) = s.chainHeight (· < ·) := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨u, hu_sub, hu_card, hu_chain⟩ := Set.exists_isChain_of_le_chainHeight n hn
    let f : u → α := fun q ↦ Classical.choose (hu_sub q.2)
    have hf_mk (q : u) : toAntisymmetrization (α := α) (· ≤ ·) (f q) = q.1 :=
      (Classical.choose_spec (hu_sub q.2)).2
    have hf_inj : Injective f := fun q₁ q₂ h ↦ Subtype.ext (by rw [← hf_mk q₁, ← hf_mk q₂, h])
    have hf_chain : IsChain (· < ·) (Set.range f) := by
      rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
      rcases hu_chain q₁.2 q₂.2 (fun h ↦ hne (congrArg f (Subtype.ext h))) with hlt | hlt
      · exact Or.inl (toAntisymmetrization_lt_toAntisymmetrization_iff.mp
          (by rw [hf_mk q₁, hf_mk q₂]; exact hlt))
      · exact Or.inr (toAntisymmetrization_lt_toAntisymmetrization_iff.mp
          (by rw [hf_mk q₂, hf_mk q₁]; exact hlt))
    have hcard : (Set.range f).encard = n := by
      rw [← Set.image_univ, hf_inj.encard_image, ← Subtype.val_injective.encard_image,
        Subtype.coe_image_univ, hu_card]
    rw [← hcard]
    exact Set.encard_le_chainHeight_of_isChain s _
      (Set.range_subset_iff.mpr fun q ↦ (Classical.choose_spec (hu_sub q.2)).1) hf_chain
  · obtain ⟨t, ht_sub, ht_card, ht_chain⟩ := Set.exists_isChain_of_le_chainHeight n hn
    have hinj : Set.InjOn (toAntisymmetrization (α := α) (· ≤ ·)) t := fun x hx y hy heq ↦ by
      by_contra hne
      rcases ht_chain hx hy hne with hlt | hlt <;>
        exact lt_irrefl _ (heq ▸ (toAntisymmetrization_lt_toAntisymmetrization_iff.mpr hlt))
    have himg_chain : IsChain (· < ·) (toAntisymmetrization (α := α) (· ≤ ·) '' t) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne; exact ht_chain hx hy fun h ↦ hne (congrArg _ h)
    rw [← ht_card, ← hinj.encard_image]
    exact Set.encard_le_chainHeight_of_isChain _ _ (Set.image_mono ht_sub) himg_chain

/-- Equality of global strict chain height between `α` and `Antisymmetrization α (· ≤ ·)`. -/
theorem chainHeight_univ_antisymmetrization_lt (α : Type*) [Preorder α] :
    (Set.univ : Set (Antisymmetrization α (· ≤ ·))).chainHeight (· < ·) =
      (Set.univ : Set α).chainHeight (· < ·) := by
  have himg : toAntisymmetrization (α := α) (· ≤ ·) '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ]; exact Quotient.mk_surjective
  rw [← himg, chainHeight_image_toAntisymmetrization_lt]

private lemma exists_arrowWalk_of_transGen {W : Type*} {E : Digraph W} {u v : W}
    (h : TransGen E.Adj u v) : ∃ p : TauCeti.ArrowWalk E.AdjHom u v, 0 < p.length := by
  obtain ⟨_, hum, hmv⟩ := TransGen.tail'_iff.mp h
  obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hum
  exact ⟨q.cons ⟨hmv⟩, Nat.succ_pos _⟩

private lemma exists_chain_arrowWalk_of_strictMap {W : Type*} {E : Digraph W} {k : ℕ}
    (c : Fin (k + 1) → W) (hc : ∀ i : Fin k, TransGen E.Adj (c i.castSucc) (c i.succ)) :
    ∀ j : ℕ, (hj : j ≤ k) →
      ∃ p : TauCeti.ArrowWalk E.AdjHom (c ⟨0, Nat.zero_lt_succ k⟩) (c ⟨j, Nat.lt_succ_of_le hj⟩),
        j ≤ p.length
  | 0, _ => ⟨TauCeti.ArrowWalk.nil _, le_rfl⟩
  | j + 1, hj => by
    obtain ⟨p, hp⟩ := exists_chain_arrowWalk_of_strictMap c hc j (Nat.le_of_succ_le hj)
    obtain ⟨q, hq⟩ := exists_arrowWalk_of_transGen (hc ⟨j, hj⟩)
    refine ⟨p.comp q, ?_⟩
    dsimp only [TauCeti.ArrowWalk.comp, TauCeti.ArrowWalk.length] at hp hq ⊢
    rw [@Quiver.Path.length_comp W ⟨E.AdjHom⟩ _ _ p _ q]; omega

private lemma isAcyclic_chainHeight_transGen_eq_iSup_arrowWalk_length {W : Type*}
    {E : Digraph W} (hE : E.IsAcyclic) :
    (Set.univ : Set W).chainHeight (TransGen E.Adj) =
      ⨆ w : Σ u v : W, TauCeti.ArrowWalk E.AdjHom u v, ((w.2.2.length + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_) (iSup_le fun ⟨_, _, p⟩ ↦ ?_)
  · cases n with
    | zero => exact bot_le
    | succ k =>
      obtain ⟨t, -, ht_card, ht_chain⟩ := Set.exists_isChain_of_le_chainHeight (k + 1) hn
      let tf : Finset W := (Set.encard_ne_top_iff.mp (ht_card ▸ ENat.natCast_ne_top _)).toFinset
      have htf_card : tf.card = k + 1 := Nat.cast_injective
        (by rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, ht_card])
      classical
      let P : Preorder W :=
        { le := ReflTransGen E.Adj, lt := TransGen E.Adj,
          le_refl := fun _ ↦ .refl, le_trans := fun _ _ _ ↦ .trans,
          lt_iff_le_not_ge := fun u v ↦
            ⟨fun huv ↦ ⟨huv.to_reflTransGen, fun hvu ↦ hE u <|
              (reflTransGen_iff_eq_or_transGen.mp hvu).elim (fun h ↦ h ▸ huv) huv.trans⟩,
            fun ⟨huv, hvu⟩ ↦
              (reflTransGen_iff_eq_or_transGen.mp huv).elim (fun h ↦ (hvu (h ▸ .refl)).elim) id⟩ }
      let L : LinearOrder (↥(tf : Set W)) := @IsChain.linearOrder W P (Classical.decRel P.le) _
        (by rw [Set.Finite.coe_toFinset]; exact ht_chain)
      let iso := @Fintype.orderIsoFinOfCardEq (↥(tf : Set W)) L _ (k + 1)
        (by change Fintype.card (↥tf) = k + 1; rwa [Fintype.card_coe])
      obtain ⟨p, hp⟩ := exists_chain_arrowWalk_of_strictMap (fun i : Fin (k + 1) ↦ (iso i).1)
        (fun i ↦ (@OrderIso.lt_iff_lt _ _ _ L.toPreorder iso _ _).mpr
          (Fin.castSucc_lt_succ (i := i))) k le_rfl
      exact (show ((k + 1 : ℕ) : ℕ∞) ≤ ((p.length + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.succ_le_succ hp).trans
        (le_iSup (fun w : Σ u v : W, TauCeti.ArrowWalk E.AdjHom u v ↦
          ((w.2.2.length + 1 : ℕ) : ℕ∞)) ⟨_, _, p⟩)
  · have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hE.isPath_arrowWalk p)
    have hchain_set : IsChain (TransGen E.Adj) {x : W | x ∈ p.vertices} :=
      @List.IsChain.isChain_setOfPred_mem W (TransGen E.Adj) ⟨fun _ _ _ ↦ .trans⟩ _
        ((Digraph.isChain_vertices p).imp fun _ _ h ↦ .single h)
    have hencard : ({x : W | x ∈ p.vertices} : Set W).encard = ((p.length + 1 : ℕ) : ℕ∞) := by
      classical
      have hfin : ({x : W | x ∈ p.vertices} : Set W) = (p.vertices.toFinset : Set W) := by
        ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
      rw [hfin, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnodup,
        TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
        List.length_map, TauCeti.ArrowWalk.length_arrows]
    rw [← hencard]
    exact Set.encard_le_chainHeight_of_isChain Set.univ _ (Set.subset_univ _) hchain_set

/-- **SCC condensation and longest chain height**: strict chain height of `reachPreorder D`,
its antisymmetrization, `D.condensation` under `TransGen D.condensation.Adj`, and the supremum of
walk vertex-lengths in `D.condensation` are all equal. -/
theorem sccCondensation_longestChain_height {V : Type*} (D : Digraph V) :
    (Set.univ : Set V).chainHeight (@LT.lt V (reachPreorder D).toLT) =
        (Set.univ : Set (Antisymmetrization V (ReflTransGen D.Adj))).chainHeight
          (@LT.lt _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLT) ∧
      (Set.univ : Set (Antisymmetrization V (ReflTransGen D.Adj))).chainHeight
          (@LT.lt _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLT) =
        (Set.univ : Set (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)).chainHeight
          (TransGen D.condensation.Adj) ∧
      (Set.univ : Set (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)).chainHeight
          (TransGen D.condensation.Adj) =
        ⨆ w : Σ C₁ C₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩,
            TauCeti.ArrowWalk D.condensation.AdjHom C₁ C₂, ((w.2.2.length + 1 : ℕ) : ℕ∞) := by
  have h₁ := (@chainHeight_univ_antisymmetrization_lt V (reachPreorder D)).symm
  have h₂ : (Set.univ : Set (Antisymmetrization V (ReflTransGen D.Adj))).chainHeight
      (@LT.lt _ (@instPartialOrderAntisymmetrization V (reachPreorder D)).toLT) =
      (Set.univ : Set (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)).chainHeight (· < ·) := by
    let e := @OrderIso.toRelIsoLT _ _
      (@instPartialOrderAntisymmetrization V (reachPreorder D)).toPreorder _
      (antisymReachOrderIsoSCC D)
    have himg : e '' Set.univ = Set.univ :=
      Set.image_univ.trans (Set.range_eq_univ.mpr e.surjective)
    rw [← himg]; exact (Set.chainHeight_eq_of_relIso Set.univ e).symm
  have h₃ : (Set.univ : Set (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)).chainHeight (· < ·) =
      (Set.univ : Set (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)).chainHeight
        (TransGen D.condensation.Adj) := by
    congr 1; funext C₁ C₂; exact propext Digraph.transGen_condensation_iff_lt.symm
  exact ⟨h₁, h₂.trans h₃, isAcyclic_chainHeight_transGen_eq_iSup_arrowWalk_length
    (Digraph.isAcyclic_condensation D)⟩

/-- On a finite nonempty vertex type `V`, `D.condensation` contains a directed walk realizing
the strict reachability chain height of `D`. -/
theorem exists_longestWalk_condensation_of_finite {V : Type*} [Finite V] [Nonempty V]
    (D : Digraph V) :
    ∃ (C₁ C₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)
      (p : TauCeti.ArrowWalk D.condensation.AdjHom C₁ C₂),
      ((p.length + 1 : ℕ) : ℕ∞) =
        (Set.univ : Set V).chainHeight (@LT.lt V (reachPreorder D).toLT) := by
  obtain ⟨h₁, h₂, h₃⟩ := sccCondensation_longestChain_height D
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite (Set.univ : Set _)
    (TransGen D.condensation.Adj) Set.finite_univ)
  have hpos : 1 ≤ (n : ℕ∞) := hn.symm ▸ (Set.one_le_chainHeight_iff _ _).mpr Set.univ_nonempty
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hpos : n ≠ 0)
  have hlt_iSup : ((k : ℕ) : ℕ∞) <
      ⨆ w : Σ C₁ C₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩,
          TauCeti.ArrowWalk D.condensation.AdjHom C₁ C₂, ((w.2.2.length + 1 : ℕ) : ℕ∞) := by
    rw [← h₃, ← hn]; exact_mod_cast Nat.lt_succ_self k
  obtain ⟨⟨C₁, C₂, p⟩, hp⟩ := lt_iSup_iff.mp hlt_iSup
  have hp_le : ((p.length + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
    rw [hn, h₃]; exact le_iSup (fun w : Σ C₁ C₂, TauCeti.ArrowWalk D.condensation.AdjHom C₁ C₂ ↦
      ((w.2.2.length + 1 : ℕ) : ℕ∞)) ⟨C₁, C₂, p⟩
  have h1 : k < p.length + 1 := by exact_mod_cast hp
  have h2 : p.length + 1 ≤ k + 1 := by exact_mod_cast hp_le
  exact ⟨C₁, C₂, p, by rw [h₁.trans h₂, ← hn, show p.length + 1 = k + 1 by omega]⟩

/-- Viewing a preorder `(α, ≤)` as `⟨(· ≤ ·)⟩`, its condensation chain height equals that of
`Antisymmetrization α (· ≤ ·)`. -/
theorem preorderDigraph_condensation_chainHeight {α : Type*} [Preorder α] :
    (Set.univ : Set (Antisymmetrization α (· ≤ ·))).chainHeight (· < ·) =
      Set.chainHeight (Set.univ :
        Set (@Quiver.StronglyConnectedComponent α ⟨(⟨(· ≤ ·)⟩ : Digraph α).AdjHom⟩))
        (TransGen (⟨(· ≤ ·)⟩ : Digraph α).condensation.Adj) := by
  let D : Digraph α := ⟨(· ≤ ·)⟩
  have hrt : ∀ a b : α, ReflTransGen D.Adj a b ↔ a ≤ b := fun a b ↦
    ⟨fun h ↦ by induction h with | refl => exact le_rfl | tail _ hy ih => exact ih.trans hy,
      fun h ↦ .single h⟩
  have hlt : @LT.lt α (reachPreorder D).toLT = (· < ·) := by
    funext x y; apply propext; simp only [reachPreorder_lt_iff, hrt, lt_iff_le_not_ge]
  have h := sccCondensation_longestChain_height D
  rw [hlt] at h; rw [chainHeight_univ_antisymmetrization_lt α]; exact h.1.trans h.2.1

end ChainHeight

section TopologicalLeveling

private lemma finite_antisymmetrization {α : Type*} [Preorder α] [Finite α] :
    Finite (Antisymmetrization α (· ≤ ·)) :=
  Finite.of_surjective (toAntisymmetrization (α := α) (· ≤ ·)) Quotient.mk_surjective

/-- Topological level of `x : Antisymmetrization α (· ≤ ·)` for finite `α` (`Set.Iic x`
height). -/
noncomputable def topologicalLevel {α : Type*} [Preorder α] [Finite α]
    (x : Antisymmetrization α (· ≤ ·)) : ℕ :=
  WithTop.untop ((Set.Iic x).chainHeight (· < ·)) (Set.chainHeight_ne_top_of_finite _ _
    ((@Set.finite_univ _ (finite_antisymmetrization (α := α))).subset (Set.subset_univ _)))

/-- Casting `topologicalLevel x` to `ℕ∞` recovers `(Set.Iic x).chainHeight (· < ·)`. -/
theorem coe_topologicalLevel_eq_chainHeight_Iic {α : Type*} [Preorder α] [Finite α]
    (x : Antisymmetrization α (· ≤ ·)) :
    (topologicalLevel x : ℕ∞) = (Set.Iic x).chainHeight (· < ·) :=
  WithTop.coe_untop _ _

/-- Definitional characterization of `topologicalLevel` via `ENat.toNat`. -/
lemma topologicalLevel_def {α : Type*} [Preorder α] [Finite α]
    (x : Antisymmetrization α (· ≤ ·)) :
    topologicalLevel x = ((Set.Iic x).chainHeight (· < ·)).toNat := by
  rw [← ENat.toNat_natCast (topologicalLevel x), coe_topologicalLevel_eq_chainHeight_Iic]

/-- Every element of a finite antisymmetrization has `topologicalLevel` at least `1`. -/
theorem one_le_topologicalLevel {α : Type*} [Preorder α] [Finite α]
    (x : Antisymmetrization α (· ≤ ·)) : 1 ≤ topologicalLevel x := by
  have h1 : (1 : ℕ∞) ≤ (Set.Iic x).chainHeight (· < ·) :=
    (Set.one_le_chainHeight_iff _ _).mpr ⟨x, Set.self_mem_Iic⟩
  rw [← coe_topologicalLevel_eq_chainHeight_Iic] at h1; exact_mod_cast h1

/-- Every `topologicalLevel x` is bounded above by the global strict chain height of `α`. -/
theorem topologicalLevel_le_chainHeight {α : Type*} [Preorder α] [Finite α]
    (x : Antisymmetrization α (· ≤ ·)) :
    (topologicalLevel x : ℕ∞) ≤ (Set.univ : Set α).chainHeight (· < ·) := by
  rw [coe_topologicalLevel_eq_chainHeight_Iic, ← chainHeight_univ_antisymmetrization_lt α]
  exact Set.chainHeight_mono _ _ _ (Set.subset_univ _)

/-- Natural-number upper bound for `topologicalLevel x`. -/
theorem topologicalLevel_le_toNat_chainHeight {α : Type*} [Preorder α] [Finite α]
    (x : Antisymmetrization α (· ≤ ·)) :
    topologicalLevel x ≤ ((Set.univ : Set α).chainHeight (· < ·)).toNat := by
  have h := topologicalLevel_le_chainHeight x
  rw [← ENat.natCast_toNat_eq_self.mpr (Set.chainHeight_ne_top_of_finite _ _ Set.finite_univ)] at h
  exact_mod_cast h

/-- `topologicalLevel` is strictly monotone on `Antisymmetrization α (· ≤ ·)`. -/
theorem topologicalLevel_strictMono {α : Type*} [Preorder α] [Finite α] :
    StrictMono (topologicalLevel (α := α)) := by
  intro x y hxy
  obtain ⟨t, ht_sub, ht_card, ht_chain⟩ := Set.exists_eq_chainHeight_of_finite (Set.Iic x) (· < ·)
    ((@Set.finite_univ _ (finite_antisymmetrization (α := α))).subset (Set.subset_univ _))
  have hy_not_t : y ∉ t := fun hy ↦ lt_irrefl x (lt_of_lt_of_le hxy (ht_sub hy))
  have ht'_sub : insert y t ⊆ Set.Iic y := fun z hz ↦
    (Set.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ Set.self_mem_Iic)
      fun h ↦ le_trans (ht_sub h) hxy.le
  have hle : (Set.Iic x).chainHeight (· < ·) + 1 ≤ (Set.Iic y).chainHeight (· < ·) := by
    rw [← ht_card, ← Set.encard_insert_of_notMem hy_not_t]
    exact Set.encard_le_chainHeight_of_isChain _ _ ht'_sub
      (ht_chain.insert fun z hz _ ↦ Or.inr (lt_of_le_of_lt (ht_sub hz) hxy))
  rw [← coe_topologicalLevel_eq_chainHeight_Iic x,
    ← coe_topologicalLevel_eq_chainHeight_Iic y] at hle
  exact_mod_cast hle

/-- `topologicalLevel` is monotone on `Antisymmetrization α (· ≤ ·)`. -/
theorem topologicalLevel_mono {α : Type*} [Preorder α] [Finite α] :
    Monotone (topologicalLevel (α := α)) := topologicalLevel_strictMono.monotone

private lemma exists_pred_topologicalLevel {α : Type*} [Preorder α] [Finite α]
    {x : Antisymmetrization α (· ≤ ·)} (hx : 2 ≤ topologicalLevel x) :
    ∃ y < x, topologicalLevel y = topologicalLevel x - 1 := by
  have huniv : (Set.univ : Set (Antisymmetrization α (· ≤ ·))).Finite :=
    @Set.finite_univ _ (finite_antisymmetrization (α := α))
  obtain ⟨t, ht_sub, ht_card, ht_chain⟩ :=
    Set.exists_eq_chainHeight_of_finite (Set.Iic x) (· < ·) (huniv.subset (Set.subset_univ _))
  have hx_mem : x ∈ t := by
    by_contra hnx
    have hle := Set.encard_le_chainHeight_of_isChain _ _
      (Set.insert_subset_iff.mpr ⟨Set.self_mem_Iic, ht_sub⟩)
      (ht_chain.insert fun z hz hne ↦ Or.inr (lt_of_le_of_ne (ht_sub hz) hne.symm))
    rw [Set.encard_insert_of_notMem hnx, ht_card, ← coe_topologicalLevel_eq_chainHeight_Iic] at hle
    have : topologicalLevel x + 1 ≤ topologicalLevel x := by exact_mod_cast hle
    omega
  have ht_diff_card : (t \ {x}).encard = ((topologicalLevel x - 1 : ℕ) : ℕ∞) := by
    have hadd : (t \ {x}).encard + 1 = (topologicalLevel x : ℕ∞) := by
      rw [← Set.encard_insert_of_notMem (fun (h : x ∈ t \ {x}) ↦ h.2 rfl),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx_mem, ht_card,
        coe_topologicalLevel_eq_chainHeight_Iic]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (Set.encard_ne_top_iff.mpr (huniv.subset (Set.subset_univ _)))
    rw [← hn] at hadd ⊢
    have hnat : n + 1 = topologicalLevel x := by exact_mod_cast hadd
    exact congrArg Nat.cast (by omega : n = topologicalLevel x - 1)
  have hne_diff : (t \ {x}).Nonempty := by
    by_contra hne_empty
    rw [Set.not_nonempty_iff_eq_empty.mp hne_empty, Set.encard_empty] at ht_diff_card
    have : 0 = topologicalLevel x - 1 := by exact_mod_cast ht_diff_card
    omega
  obtain ⟨y, hy_mem, hy_max⟩ := (huniv.subset (Set.subset_univ (t \ {x}))).exists_maximal hne_diff
  have hy_lt : y < x := lt_of_le_of_ne (ht_sub hy_mem.1) hy_mem.2
  have hsub_y : t \ {x} ⊆ Set.Iic y := fun z hz ↦ by
    by_cases hzy : z = y
    · exact hzy ▸ Set.self_mem_Iic
    · exact (ht_chain hz.1 hy_mem.1 hzy).elim (fun h ↦ h.le)
        fun h ↦ absurd (hy_max hz h.le) (not_le_of_gt h)
  have h_lb : topologicalLevel x - 1 ≤ topologicalLevel y := by
    have hle := Set.encard_le_chainHeight_of_isChain _ _ hsub_y (ht_chain.mono Set.sdiff_subset)
    rw [ht_diff_card, ← coe_topologicalLevel_eq_chainHeight_Iic] at hle; exact_mod_cast hle
  have h_ub : topologicalLevel y < topologicalLevel x := topologicalLevel_strictMono hy_lt
  exact ⟨y, hy_lt, by omega⟩

/-- Every intermediate level `1 ≤ k ≤ topologicalLevel x` is attained by some `z ≤ x`. -/
theorem exists_le_topologicalLevel_eq {α : Type*} [Preorder α] [Finite α]
    (x : Antisymmetrization α (· ≤ ·)) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ topologicalLevel x) :
    ∃ z ≤ x, topologicalLevel z = k := by
  have haux : ∀ n : ℕ, ∀ y : Antisymmetrization α (· ≤ ·),
      topologicalLevel y = n → 1 ≤ k → k ≤ n → ∃ z ≤ y, topologicalLevel z = k := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro y hy hk1 hkn
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact ⟨y, le_rfl, hy⟩
    · obtain ⟨y', hy'_lt, _⟩ := exists_pred_topologicalLevel (by omega : 2 ≤ topologicalLevel y)
      obtain ⟨z, hzy', hzk⟩ := ih (topologicalLevel y') (by omega) y' rfl hk1 (by omega)
      exact ⟨z, hzy'.trans hy'_lt.le, hzk⟩
  exact haux (topologicalLevel x) x rfl hk₁ hk₂

@[instance_reducible]
private noncomputable def linearOrderOfIsLinearOrder {γ : Type*} (s : γ → γ → Prop)
    (hs : IsLinearOrder γ s) : LinearOrder γ where
  le := s; lt a b := s a b ∧ ¬ s b a
  le_refl := hs.1.1.1.1; le_trans := hs.1.1.2.1; le_antisymm := hs.1.2.1; le_total := hs.2.1
  lt_iff_le_not_ge _ _ := Iff.rfl; toDecidableLE := Classical.decRel s

/-- Every preorder `α` admits a strict topological linear order on its antisymmetrization. -/
theorem exists_strict_topological_linearOrder (α : Type*) [Preorder α] :
    ∃ l : LinearOrder (Antisymmetrization α (· ≤ ·)),
      ∀ ⦃x y : Antisymmetrization α (· ≤ ·)⦄, x < y → @LT.lt _ l.toLT x y := by
  have hr : IsPartialOrder (Antisymmetrization α (· ≤ ·)) (· ≤ ·) :=
    { refl := le_refl, trans := fun _ _ _ ↦ le_trans, antisymm := fun _ _ ↦ le_antisymm }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder (Antisymmetrization α (· ≤ ·)) (· ≤ ·) hr
  let l : LinearOrder (Antisymmetrization α (· ≤ ·)) := linearOrderOfIsLinearOrder s hs
  exact ⟨l, fun x y hxy ↦ @lt_of_le_of_ne _ l.toPartialOrder x y (hrs x y hxy.le) hxy.ne⟩

/-- Every finite preorder `α` admits a strict topological bijection
`Antisymmetrization α ≃ Fin n`. -/
theorem exists_strict_topological_equiv_fin (α : Type*) [Preorder α] [Finite α] :
    ∃ (n : ℕ) (σ : Antisymmetrization α (· ≤ ·) ≃ Fin n),
      ∀ ⦃x y : Antisymmetrization α (· ≤ ·)⦄, x < y → σ x < σ y := by
  let F : Fintype (Antisymmetrization α (· ≤ ·)) :=
    @Fintype.ofFinite _ (finite_antisymmetrization (α := α))
  obtain ⟨l, hl⟩ := exists_strict_topological_linearOrder α
  let e := @Fintype.orderIsoFinOfCardEq (Antisymmetrization α (· ≤ ·)) l F (@Fintype.card _ F) rfl
  refine ⟨@Fintype.card _ F, e.toEquiv.symm, fun x y hxy ↦ lt_of_not_ge fun hle ↦ ?_⟩
  have hle' : @LE.le _ l.toLE (e (e.toEquiv.symm y)) (e (e.toEquiv.symm x)) :=
    (@OrderIso.monotone _ _ _ l.toPreorder e) hle
  change @LE.le _ l.toLE (e.toEquiv (e.toEquiv.symm y)) (e.toEquiv (e.toEquiv.symm x)) at hle'
  rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at hle'
  exact @not_le_of_gt _ l.toPreorder x y (hl hxy) hle'

end TopologicalLeveling

section QuotientFactorization

/-- Unique factorization of an `AntisymmRel`-invariant map `f : α → γ`. -/
def antisymFactorFun {α γ : Type*} [Preorder α] (f : α → γ)
    (hf : ∀ a b : α, a ≤ b → b ≤ a → f a = f b) : Antisymmetrization α (· ≤ ·) → γ :=
  Quotient.lift f fun a b h ↦ hf a b h.1 h.2

/-- Evaluation of `antisymFactorFun` on equivalence classes. -/
@[simp] theorem antisymFactorFun_apply_mk {α γ : Type*} [Preorder α] (f : α → γ)
    (hf : ∀ a b : α, a ≤ b → b ≤ a → f a = f b) (a : α) :
    antisymFactorFun f hf (toAntisymmetrization (α := α) (· ≤ ·) a) = f a := by rfl

/-- Existence and uniqueness of factorization of `AntisymmRel`-invariant maps. -/
theorem existsUnique_factor_through_antisymmetrization {α γ : Type*} [Preorder α] (f : α → γ)
    (hf : ∀ a b : α, a ≤ b → b ≤ a → f a = f b) : ∃! g : Antisymmetrization α (· ≤ ·) → γ,
      ∀ a : α, g (toAntisymmetrization (α := α) (· ≤ ·) a) = f a :=
  ⟨antisymFactorFun f hf, fun _ ↦ rfl,
    fun _ hg ↦ funext fun q ↦ Quotient.inductionOn' q fun a ↦ hg a⟩

/-- A map on `V` is constant on SCCs of `D` iff invariant along arcs in directed cycles. -/
theorem reachInvariant_iff_mutualReachInvariant {V γ : Type*} (D : Digraph V) (f : V → γ) :
    (∀ u v : V, D.Adj u v → ReflTransGen D.Adj v u → f u = f v) ↔
      (∀ u v : V, ReflTransGen D.Adj u v → ReflTransGen D.Adj v u → f u = f v) :=
  ⟨fun h u v huv hvu ↦ by
      induction huv with
      | refl => rfl
      | @tail x y hux hxy ih =>
        exact (ih ((ReflTransGen.single hxy).trans hvu)).trans (h x y hxy (hvu.trans hux)),
    fun h u v huv hvu ↦ h u v (.single huv) hvu⟩

/-- Existence and uniqueness of factorization of cycle-invariant maps through SCCs. -/
theorem existsUnique_factor_through_scc {V γ : Type*} (D : Digraph V) (f : V → γ)
    (hf : ∀ u v : V, D.Adj u v → ReflTransGen D.Adj v u → f u = f v) :
    ∃! g : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ → γ,
      ∀ v : V, g (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) = f v := by
  have hmut := (reachInvariant_iff_mutualReachInvariant D f).mp hf
  refine ⟨@Quotient.lift V γ (@Quiver.stronglyConnectedSetoid V ⟨D.AdjHom⟩) f fun u v h ↦
      hmut u v (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1)
        (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2),
    fun _ ↦ rfl, fun _ hg ↦ funext fun C ↦ by
      obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C
      exact hg v⟩

/-- Every arc-monotone map `f : V → β` into a partial order factors uniquely through SCCs. -/
theorem existsUnique_orderHom_factor_through_scc {V β : Type*} [PartialOrder β]
    (D : Digraph V) (f : V → β) (hf : ∀ ⦃u v : V⦄, D.Adj u v → f u ≤ f v) :
    ∃! g : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ →o β,
      ∀ v : V, g (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) = f v := by
  have hreach : ∀ ⦃u v : V⦄, ReflTransGen D.Adj u v → f u ≤ f v := fun u v huv ↦ by
    induction huv with | refl => exact le_rfl | tail _ hxy ih => exact ih.trans (hf hxy)
  let g : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩ →o β :=
    { toFun := @Quotient.lift V β (@Quiver.stronglyConnectedSetoid V ⟨D.AdjHom⟩) f fun u v h ↦
        le_antisymm (hreach (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1))
          (hreach (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2))
      monotone' := fun C₁ C₂ hle ↦ by
        obtain ⟨u, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C₁
        obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C₂
        exact hreach (Digraph.stronglyConnectedComponent_mk_le_mk_iff.mp hle) }
  refine ⟨g, fun _ ↦ rfl, fun g' hg' ↦ ?_⟩
  ext C; obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C
  exact hg' v

/-- **Incidence factorization**: every `φ : D.Hom E` into an acyclic `E` factors through
`D.condensation`. -/
theorem existsUnique_hom_condensation_of_isAcyclic {V W : Type*} {D : Digraph V} {E : Digraph W}
    (hE : E.IsAcyclic) (φ : D.Hom E) :
    ∃! ψ : D.condensation.Hom E,
      ∀ v : V, ψ (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) = φ v := by
  have hreach : ∀ ⦃u v : V⦄, ReflTransGen D.Adj u v → ReflTransGen E.Adj (φ u) (φ v) := fun u v h ↦
    by induction h with | refl => exact .refl | tail _ hxy ih => exact ih.tail (φ.map_rel hxy)
  let ψ : D.condensation.Hom E :=
    { toFun := @Quotient.lift V W (@Quiver.stronglyConnectedSetoid V ⟨D.AdjHom⟩) φ fun u v h ↦
        hE.eq_of_reflTransGen (hreach (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1))
          (hreach (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2))
      map_rel' := @fun C₁ C₂ hadj ↦ by
        obtain ⟨-, u, v, rfl, rfl, huv⟩ := (Digraph.condensation_adj D C₁ C₂).mp hadj
        exact φ.map_rel huv }
  refine ⟨ψ, fun _ ↦ rfl, fun ψ' hψ' ↦ ?_⟩
  ext C; obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C
  exact hψ' v

end QuotientFactorization

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit 3-element preorder on `Fin 3` with the 2-cycle `0 ≤ 1 ≤ 0 < 2`. -/
@[expose, instance_reducible]
def fin3TwoCyclePreorder : Preorder (Fin 3) where
  le a b := (a.1 ≤ 1 ∧ b.1 ≤ 1) ∨ b.1 = 2
  lt a b := a.1 ≤ 1 ∧ b.1 = 2
  le_refl a := by omega
  le_trans a b c hab hbc := by omega
  lt_iff_le_not_ge a b := by omega

/-- Order characterization for `fin3TwoCyclePreorder`. -/
theorem fin3TwoCyclePreorder_le_iff (a b : Fin 3) :
    @LE.le _ fin3TwoCyclePreorder.toLE a b ↔ (a.1 ≤ 1 ∧ b.1 ≤ 1) ∨ b.1 = 2 := Iff.rfl

/-- Strict order characterization for `fin3TwoCyclePreorder`. -/
theorem fin3TwoCyclePreorder_lt_iff (a b : Fin 3) :
    @LT.lt _ fin3TwoCyclePreorder.toLT a b ↔ a.1 ≤ 1 ∧ b.1 = 2 := Iff.rfl

/-- **Non-vacuity and sharpness witness for `fin3TwoCyclePreorder`**: exhibits `0 ≤ 1 ≤ 0 < 2`,
quotient isomorphism to `Fin 2`, strict chain height `2` vs weak height `3`/`2`, and levels. -/
theorem fin3TwoCycle_antisym_witness :
    let P : Preorder (Fin 3) := fin3TwoCyclePreorder
    let hP : IsPreorder (Fin 3) P.le := { refl := P.le_refl, trans := P.le_trans }
    (@LE.le _ P.toLE 0 1 ∧ @LE.le _ P.toLE 1 0 ∧ (0 : Fin 3) ≠ 1 ∧
      @LT.lt _ P.toLT 0 2 ∧ @LT.lt _ P.toLT 1 2) ∧
    Nonempty (@OrderIso (@Antisymmetrization (Fin 3) P.le hP) (Fin 2)
      (@instPartialOrderAntisymmetrization (Fin 3) P).toLE inferInstance) ∧
    (Set.univ : Set (Fin 3)).chainHeight P.lt = 2 ∧
    (Set.univ : Set (@Antisymmetrization (Fin 3) P.le hP)).chainHeight
      (@LT.lt _ (@instPartialOrderAntisymmetrization (Fin 3) P).toLT) = 2 ∧
    ((Set.univ : Set (Fin 3)).chainHeight P.le = 3 ∧
      (Set.univ : Set (@Antisymmetrization (Fin 3) P.le hP)).chainHeight
        (@LE.le _ (@instPartialOrderAntisymmetrization (Fin 3) P).toLE) = 2) ∧
    (@topologicalLevel (Fin 3) P _ (@toAntisymmetrization (Fin 3) P.le hP 0) = 1 ∧
      @topologicalLevel (Fin 3) P _ (@toAntisymmetrization (Fin 3) P.le hP 1) = 1 ∧
      @topologicalLevel (Fin 3) P _ (@toAntisymmetrization (Fin 3) P.le hP 2) = 2) := by
  let P : Preorder (Fin 3) := fin3TwoCyclePreorder
  let hP : IsPreorder (Fin 3) P.le := { refl := P.le_refl, trans := P.le_trans }
  let toQ : Fin 3 → @Antisymmetrization (Fin 3) P.le hP := @toAntisymmetrization (Fin 3) P.le hP
  have hcyc : @LE.le _ P.toLE 0 1 ∧ @LE.le _ P.toLE 1 0 ∧ (0 : Fin 3) ≠ 1 ∧
      @LT.lt _ P.toLT 0 2 ∧ @LT.lt _ P.toLT 1 2 :=
    ⟨Or.inl ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩, by decide,
      ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩⟩
  let iso : @OrderIso (@Antisymmetrization (Fin 3) P.le hP) (Fin 2)
      (@instPartialOrderAntisymmetrization (Fin 3) P).toLE inferInstance :=
    { toFun := @Quotient.lift (Fin 3) (Fin 2) (@AntisymmRel.setoid (Fin 3) P.le hP)
        (fun a : Fin 3 ↦ if a.1 ≤ 1 then 0 else 1) fun a b ⟨hab, hba⟩ ↦ by
          change @LE.le _ fin3TwoCyclePreorder.toLE a b at hab
          change @LE.le _ fin3TwoCyclePreorder.toLE b a at hba
          rw [fin3TwoCyclePreorder_le_iff] at hab hba
          clear hcyc
          have h1 : a.1 ≤ 1 ↔ b.1 ≤ 1 :=
            ⟨fun ha ↦ by rcases hba with ⟨hb, _⟩ | ha2 <;> omega,
             fun hb ↦ by rcases hab with ⟨ha, _⟩ | hb2 <;> omega⟩
          simp [h1]
      invFun := fun i ↦ if i = 0 then toQ 0 else toQ 2
      left_inv q := Quotient.inductionOn' q fun a ↦ by
        fin_cases a <;>
          first | rfl | exact (@toAntisymmetrization_eq (Fin 3) P.le hP 0 1).mpr ⟨hcyc.1, hcyc.2.1⟩
      right_inv i := by fin_cases i <;> rfl
      map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂' q₁ q₂ fun a b ↦ by
        change ((if a.1 ≤ 1 then (0 : Fin 2) else 1) ≤ if b.1 ≤ 1 then 0 else 1) ↔
          @LE.le _ fin3TwoCyclePreorder.toLE a b
        rw [fin3TwoCyclePreorder_le_iff]; fin_cases a <;> fin_cases b <;> decide }
  have hfin2 (r : Fin 2 → Fin 2 → Prop) (h : IsChain r Set.univ) :
      (Set.univ : Set (Fin 2)).chainHeight r = 2 := by
    rw [← Set.encard_eq_chainHeight_of_isChain Set.univ h, ← Finset.coe_univ,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_univ, Fintype.card_fin]; rfl
  have hanti_lt : (Set.univ : Set (@Antisymmetrization (Fin 3) P.le hP)).chainHeight
      (@LT.lt _ (@instPartialOrderAntisymmetrization (Fin 3) P).toLT) = 2 := by
    let eLT := @OrderIso.toRelIsoLT _ _ (@instPartialOrderAntisymmetrization (Fin 3) P).toPreorder _
      iso
    have himg : eLT '' Set.univ = Set.univ := by
      rw [Set.image_univ, Set.range_eq_univ]; exact eLT.surjective
    rw [← hfin2 (· < ·) (fun _ _ _ _ h ↦ lt_or_gt_of_ne h), ← himg]
    exact (Set.chainHeight_eq_of_relIso Set.univ eLT).symm
  have hanti_le : (Set.univ : Set (@Antisymmetrization (Fin 3) P.le hP)).chainHeight
      (@LE.le _ (@instPartialOrderAntisymmetrization (Fin 3) P).toLE) = 2 := by
    let eLE := @OrderIso.toOrderEmbedding _ _
      (@instPartialOrderAntisymmetrization (Fin 3) P).toLE _ iso
    have himg : eLE '' Set.univ = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ ⟨iso.symm y, Set.mem_univ _, iso.apply_symm_apply y⟩
    rw [← hfin2 (· ≤ ·) (fun x _ y _ _ ↦ le_total x y), ← himg]
    exact (Set.chainHeight_eq_of_relEmbedding Set.univ eLE).symm
  have hpre_le : (Set.univ : Set (Fin 3)).chainHeight P.le = 3 := by
    have hch : IsChain P.le (Set.univ : Set (Fin 3)) := fun x _ y _ _ ↦ by
      change @LE.le _ fin3TwoCyclePreorder.toLE x y ∨ @LE.le _ fin3TwoCyclePreorder.toLE y x
      simp only [fin3TwoCyclePreorder_le_iff]; fin_cases x <;> fin_cases y <;> decide
    rw [← Set.encard_eq_chainHeight_of_isChain Set.univ hch, ← Finset.coe_univ,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_univ, Fintype.card_fin]; rfl
  have h01 : toQ 0 = toQ 1 := (@toAntisymmetrization_eq (Fin 3) P.le hP 0 1).mpr ⟨hcyc.1, hcyc.2.1⟩
  have hlvl0 : @topologicalLevel (Fin 3) P _ (toQ 0) = 1 := by
    have hIic : @Set.Iic _ (@instPartialOrderAntisymmetrization (Fin 3) P).toPreorder (toQ 0) =
        {toQ 0} := by
      ext q; induction q using (@Antisymmetrization.induction_on (Fin 3) P.le hP) with | h a =>
      change (@LE.le _ (@instPartialOrderAntisymmetrization (Fin 3) P).toLE (toQ a) (toQ 0)) ↔
        toQ a = toQ 0
      rw [@toAntisymmetrization_le_toAntisymmetrization_iff (Fin 3) a 0 P,
        @toAntisymmetrization_eq (Fin 3) P.le hP a 0]
      change @LE.le _ fin3TwoCyclePreorder.toLE a 0 ↔
        @LE.le _ fin3TwoCyclePreorder.toLE a 0 ∧ @LE.le _ fin3TwoCyclePreorder.toLE 0 a
      simp only [fin3TwoCyclePreorder_le_iff]; fin_cases a <;> decide
    exact_mod_cast (by
      rw [@coe_topologicalLevel_eq_chainHeight_Iic (Fin 3) P _ (toQ 0), hIic,
        ← Set.encard_eq_chainHeight_of_isChain _ IsChain.singleton, Set.encard_singleton] :
      (@topologicalLevel (Fin 3) P _ (toQ 0) : ℕ∞) = 1)
  have hlvl1 : @topologicalLevel (Fin 3) P _ (toQ 1) = 1 := by rw [← h01]; exact hlvl0
  have hlvl2 : @topologicalLevel (Fin 3) P _ (toQ 2) = 2 := by
    have htop : @Set.Iic _ (@instPartialOrderAntisymmetrization (Fin 3) P).toPreorder (toQ 2) =
        Set.univ := Set.eq_univ_of_forall fun q ↦ Quotient.inductionOn' q fun a ↦
      @toAntisymmetrization_le_toAntisymmetrization_iff (Fin 3) a 2 P |>.mpr (Or.inr rfl)
    exact_mod_cast (by rw [@coe_topologicalLevel_eq_chainHeight_Iic (Fin 3) P _ (toQ 2), htop,
      hanti_lt] : (@topologicalLevel (Fin 3) P _ (toQ 2) : ℕ∞) = 2)
  exact ⟨hcyc, ⟨iso⟩, (chainHeight_univ_antisymmetrization_lt (Fin 3)).symm.trans hanti_lt,
    hanti_lt, ⟨hpre_le, hanti_le⟩, hlvl0, hlvl1, hlvl2⟩

/-- Explicit directed 3-cycle digraph `0 → 1 → 2 → 0` on `Fin 3`. -/
def fin3CycleDigraph : Digraph (Fin 3) where Adj u v := v = u + 1

/-- Adjacency characterization for `fin3CycleDigraph`. -/
@[simp] theorem fin3CycleDigraph_adj (u v : Fin 3) : fin3CycleDigraph.Adj u v ↔ v = u + 1 := by rfl

/-- **Singleton condensation witness**: `fin3CycleDigraph` is not acyclic, has a subsingleton
SCC quotient, empty condensation digraph, and strict chain height `1`. -/
theorem fin3Cycle_condensation_witness :
    ¬ fin3CycleDigraph.IsAcyclic ∧
    Subsingleton (@Quiver.StronglyConnectedComponent (Fin 3) ⟨fin3CycleDigraph.AdjHom⟩) ∧
    fin3CycleDigraph.condensation = ⊥ ∧
    (Set.univ : Set (Fin 3)).chainHeight (@LT.lt (Fin 3) (reachPreorder fin3CycleDigraph).toLT) =
      1 ∧
    Set.chainHeight (Set.univ :
        Set (@Quiver.StronglyConnectedComponent (Fin 3) ⟨fin3CycleDigraph.AdjHom⟩))
      (TransGen fin3CycleDigraph.condensation.Adj) = 1 ∧
    (Set.univ : Set (Antisymmetrization (Fin 3) (ReflTransGen fin3CycleDigraph.Adj))).chainHeight
      (@LT.lt _ (@instPartialOrderAntisymmetrization (Fin 3)
        (reachPreorder fin3CycleDigraph)).toLT) = 1 := by
  have ⟨h01, h12, h20⟩ : fin3CycleDigraph.Adj 0 1 ∧ fin3CycleDigraph.Adj 1 2 ∧
      fin3CycleDigraph.Adj 2 0 := by simp
  have hreach : ∀ u v : Fin 3, ReflTransGen fin3CycleDigraph.Adj u v := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> first
      | exact .refl | exact .single h01 | exact .single h12 | exact .single h20
      | exact (ReflTransGen.single h01).tail h12 | exact (ReflTransGen.single h12).tail h20
      | exact (ReflTransGen.single h20).tail h01
  have hsub : Subsingleton (@Quiver.StronglyConnectedComponent (Fin 3) ⟨fin3CycleDigraph.AdjHom⟩) :=
    ⟨fun C₁ C₂ ↦ by
      obtain ⟨u, rfl⟩ :=
        @Quiver.StronglyConnectedComponent.mk_surjective _ ⟨fin3CycleDigraph.AdjHom⟩ C₁
      obtain ⟨v, rfl⟩ :=
        @Quiver.StronglyConnectedComponent.mk_surjective _ ⟨fin3CycleDigraph.AdjHom⟩ C₂
      exact Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr ⟨hreach u v, hreach v u⟩⟩
  have hcond_bot : fin3CycleDigraph.condensation = ⊥ := by
    ext C₁ C₂; simp only [Digraph.condensation_adj, Digraph.bot_adj, iff_false, not_and]
    intro hne; exact absurd (Subsingleton.elim C₁ C₂) hne
  have hcond_height : Set.chainHeight (Set.univ :
        Set (@Quiver.StronglyConnectedComponent (Fin 3) ⟨fin3CycleDigraph.AdjHom⟩))
      (TransGen fin3CycleDigraph.condensation.Adj) = 1 := by
    let Q := @Quiver.StronglyConnectedComponent (Fin 3) ⟨fin3CycleDigraph.AdjHom⟩
    have hu : (Set.univ : Set Q) =
        {@Quiver.StronglyConnectedComponent.mk (Fin 3) ⟨fin3CycleDigraph.AdjHom⟩ 0} := by
      ext x; simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]; exact Subsingleton.elim _ _
    rw [← Set.encard_eq_chainHeight_of_isChain Set.univ
        (fun x _ y _ h ↦ absurd (Subsingleton.elim x y) h), hu, Set.encard_singleton]
  obtain ⟨h₁, h₂, _⟩ := sccCondensation_longestChain_height fin3CycleDigraph
  exact ⟨fun h ↦ h 0 (((TransGen.single h01).tail h12).tail h20), hsub, hcond_bot,
    h₁.trans (h₂.trans hcond_height), hcond_height, h₂.trans hcond_height⟩

end Witnesses

end Order.AntisymCompareBetween
