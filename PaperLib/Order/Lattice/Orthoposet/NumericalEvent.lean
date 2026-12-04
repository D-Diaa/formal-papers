module

public import PaperLib.Order.Lattice.Orthoposet.ConcreteLogic
public import Mathlib.Topology.UnitInterval
import PaperLib.Order.Lattice.Orthoposet.Hierarchy
import Mathlib.Tactic.Linarith

/-!
# Bounded Involution Posets, States, Generalized Event Sets, and Numerical Events

In the Mączyński–Gudder–Dorfer–Dvurečenskij–Länger representation of quantum logics by numerical
events, an abstract propositional structure is first relaxed from an orthoposet to a *bounded
involution poset*: a bounded partially ordered set equipped with an order-reversing involutive
complementation `ᶜ` that need not satisfy `IsLUB {x, xᶜ} ⊤`. Equipping a sample space `S` with a
family `P` of `[0, 1]`-valued functions containing `0` and closed under `p ↦ 1 - p` produces a
*generalized event set* (`PaperLib.GenEventSet S`), which carries a canonical
`PaperLib.BoundedInvolutionPoset` structure and a full set of evaluation states
(`PaperLib.GenEventSet.evalState`).

When a generalized event set `P` is closed under orthogonal sums (`PaperLib.GenEventSet.IsGenField`)
and pairwise-orthogonal triple sums (`PaperLib.GenEventSet.IsProbAlgebra`), the three-term summation
axiom forces every orthogonal sum `p + q` (`p ≤ qᶜ`) to be the least upper bound of `{p, q}` in `P`,
upgrading `P` to an `Orthoposet` and an `OrthomodularPoset` under standard Lean axioms. Every
concrete logic `(S, L)` embeds isomorphically into `PaperLib.GenEventSet S` as a probability algebra
(`PaperLib.ConcreteLogic.toGenEventSet`), with the four-point even-cardinality logic witnessing a
non-Boolean probability algebra not closed under pointwise maxima.

## Main definitions

- `PaperLib.BoundedInvolutionPoset`, `PaperLib.Orthoposet.toBoundedInvolutionPoset`,
  `PaperLib.BoundedInvolutionPoset.complOrderIso`, `PaperLib.BoundedInvolutionPoset.toOrthoposet`,
  `PaperLib.BoundedInvolutionPoset.IsLatticeOrdered`: bounded posets with order-reversing
  involutive complementation and their orthoposet and lattice-order bridges.
- `PaperLib.BoundedInvolutionPosetIso`: bundled order isomorphisms commuting with complementation,
  with `EquivLike`, `refl`, `symm`, `trans`, `ofOrderIsoCompl`, and `toOrthoposetIso`.
- `PaperLib.BoundedInvolutionPoset.State`, `PaperLib.BoundedInvolutionPoset.StateSet.IsFull`:
  `[0, 1]`-valued monotone complement-respecting states and full (order-determining) sets of states.
- `PaperLib.GenEventSet`, `PaperLib.GenEventSet.instBoundedInvolutionPoset`,
  `PaperLib.GenEventSet.IsGenField`, `PaperLib.GenEventSet.IsProbAlgebra`,
  `PaperLib.GenEventSet.IsProbAlgebra.toOrthoposet`,
  `PaperLib.GenEventSet.IsProbAlgebra.toOrthomodularPoset`, `PaperLib.GenEventSet.evalState`:
  generalized event sets, generalized fields, probability algebras, induced orthomodular poset
  structures, and point-evaluation states.
- `PaperLib.ConcreteLogic.toGenEventSet`, `PaperLib.ConcreteLogic.toGenEvent`,
  `PaperLib.ConcreteLogic.toGenEventSetIso`: indicator-event embedding of concrete logics as
  generalized event sets and the induced bounded involution poset isomorphism.

## Main results

- `PaperLib.BoundedInvolutionPoset.isGLB_image_compl_iff_isLUB`,
  `PaperLib.BoundedInvolutionPoset.isLUB_image_compl_iff_isGLB`,
  `PaperLib.BoundedInvolutionPoset.exists_isGLB_of_forall_exists_isLUB`,
  `PaperLib.BoundedInvolutionPoset.isLatticeOrdered_iff_exists_isLUB`: De Morgan duality laws and
  reduction of lattice-ordering to existence of binary joins.
- `PaperLib.BoundedInvolutionPoset.StateSet.IsFull.le_iff`,
  `PaperLib.BoundedInvolutionPoset.StateSet.IsFull.ext`: order characterization and separation by a
  full set of states.
- `PaperLib.GenEventSet.IsGenField.sdiff_mem_of_le`,
  `PaperLib.GenEventSet.IsProbAlgebra.isLUB_add_of_le_compl`,
  `PaperLib.GenEventSet.IsProbAlgebra.coe_orthJoin_apply`,
  `PaperLib.GenEventSet.IsProbAlgebra.coe_orthDiff_apply`,
  `PaperLib.GenEventSet.isFull_range_evalState`: closure of generalized fields under relative
  differences, identification of orthogonal joins and differences in probability algebras, and
  fullness of point-evaluation states.
- `PaperLib.ConcreteLogic.isProbAlgebra_toGenEventSet`,
  `PaperLib.ConcreteLogic.exists_toGenEventSet_isProbAlgebra_not_isBoolean`: every concrete logic
  embeds as a probability algebra, with the four-point even-cardinality witness being non-Boolean
  and not closed under pointwise maxima.

## References

- A. Dvurečenskij and S. Pulmannová, *New Trends in Quantum Structures*, Kluwer Academic Publishers,
  2000, ISBN 978-0-7923-6471-9, `doi:10.1007/978-94-017-2422-7`.
- P. Pták and S. Pulmannová, *Orthomodular Structures as Quantum Logics*, Kluwer Academic
  Publishers, 1991.
- D. Dorninger and H. Länger, "On orthoposets of numerical events in quantum logic", 2026,
  `doi:10.48550/arxiv.2601.00772`.
-/

public section

namespace PaperLib

/-- A *bounded involution poset* is a bounded partial order equipped with an order-reversing
involutive complementation `ᶜ`. -/
class BoundedInvolutionPoset (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P] : Prop where
  /-- Complementation is an involution. -/
  compl_compl (x : P) : xᶜᶜ = x
  /-- Complementation reverses the partial order. -/
  compl_anti {x y : P} : x ≤ y → yᶜ ≤ xᶜ

/-- Every orthoposet is canonically a bounded involution poset, reusing its underlying order,
bounds, and complementation without typeclass diamonds. -/
instance (priority := 100) Orthoposet.toBoundedInvolutionPoset {P : Type*} [Orthoposet P] :
    BoundedInvolutionPoset P where
  compl_compl := Orthoposet.compl_compl
  compl_anti := Orthoposet.compl_anti

namespace BoundedInvolutionPoset

attribute [simp] BoundedInvolutionPoset.compl_compl

section Calculus

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [BoundedInvolutionPoset P]
  {x y z : P} {s : Set P}

/-- Complementation on a bounded involution poset is involutive. -/
theorem compl_involutive : Function.Involutive (Compl.compl : P → P) :=
  BoundedInvolutionPoset.compl_compl

/-- Complementation on a bounded involution poset is injective. -/
theorem compl_injective : Function.Injective (Compl.compl : P → P) :=
  compl_involutive.injective

/-- Complementation on a bounded involution poset is surjective. -/
theorem compl_surjective : Function.Surjective (Compl.compl : P → P) :=
  compl_involutive.surjective

/-- Complementation on a bounded involution poset is bijective. -/
theorem compl_bijective : Function.Bijective (Compl.compl : P → P) :=
  compl_involutive.bijective

/-- Complementation on a bounded involution poset is antitone. -/
theorem compl_antitone : Antitone (Compl.compl : P → P) :=
  fun _ _ h ↦ BoundedInvolutionPoset.compl_anti h

@[simp, grind =] theorem compl_inj : xᶜ = yᶜ ↔ x = y :=
  compl_injective.eq_iff

/-- Involution symmetry for equality against a complement: `xᶜ = y ↔ x = yᶜ`. -/
theorem compl_eq_iff_eq_compl : xᶜ = y ↔ x = yᶜ :=
  ⟨fun h ↦ by rw [← h, BoundedInvolutionPoset.compl_compl],
   fun h ↦ by rw [h, BoundedInvolutionPoset.compl_compl]⟩

@[simp, grind =] theorem compl_bot : (⊥ : P)ᶜ = ⊤ :=
  top_le_iff.mp <| by simpa using BoundedInvolutionPoset.compl_anti (bot_le : ⊥ ≤ (⊤ : P)ᶜ)

@[simp, grind =] theorem compl_top : (⊤ : P)ᶜ = ⊥ := by
  rw [← compl_bot, BoundedInvolutionPoset.compl_compl]

@[simp, grind =] theorem compl_eq_top : xᶜ = ⊤ ↔ x = ⊥ := by
  rw [← compl_inj, compl_top, BoundedInvolutionPoset.compl_compl]

@[simp, grind =] theorem compl_eq_bot : xᶜ = ⊥ ↔ x = ⊤ := by
  rw [← compl_inj, compl_bot, BoundedInvolutionPoset.compl_compl]

@[simp, grind =] theorem compl_le_compl_iff : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by simpa using BoundedInvolutionPoset.compl_anti h, BoundedInvolutionPoset.compl_anti⟩

/-- Ordering with a complement on the right is symmetric: `x ≤ yᶜ ↔ y ≤ xᶜ`. -/
theorem le_compl_iff_le_compl : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, BoundedInvolutionPoset.compl_compl]

/-- Ordering with a complement on the left is symmetric: `xᶜ ≤ y ↔ yᶜ ≤ x`. -/
theorem compl_le_iff_compl_le : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← compl_le_compl_iff, BoundedInvolutionPoset.compl_compl]

/-- Complementation as an order isomorphism `P ≃o Pᵒᵈ` between a bounded involution poset and
its order dual. -/
def complOrderIso : P ≃o Pᵒᵈ where
  toFun x := OrderDual.toDual xᶜ
  invFun x := (OrderDual.ofDual x)ᶜ
  left_inv := BoundedInvolutionPoset.compl_compl
  right_inv x := OrderDual.toDual.injective
    (BoundedInvolutionPoset.compl_compl (OrderDual.ofDual x))
  map_rel_iff' := fun {a b} ↦ BoundedInvolutionPoset.compl_le_compl_iff (x := b) (y := a)

@[simp, grind =] theorem complOrderIso_apply (x : P) :
    complOrderIso x = OrderDual.toDual xᶜ := by rfl

@[simp, grind =] theorem complOrderIso_symm_apply (x : Pᵒᵈ) :
    complOrderIso.symm x = (OrderDual.ofDual x)ᶜ := by rfl

/-- De Morgan duality between `IsGLB` of a complemented set and `IsLUB` of the original set. -/
theorem isGLB_image_compl_iff_isLUB : IsGLB (Compl.compl '' s) x ↔ IsLUB s xᶜ := by
  constructor
  · rintro ⟨hlb, hglb⟩
    refine ⟨fun a ha ↦ le_compl_iff_le_compl.mp (hlb ⟨a, ha, rfl⟩), fun b hub ↦ ?_⟩
    rw [compl_le_iff_compl_le]
    refine hglb ?_
    rintro _ ⟨a, ha, rfl⟩
    exact BoundedInvolutionPoset.compl_anti (hub ha)
  · rintro ⟨hub, hlub⟩
    refine ⟨?_, fun b hlb ↦
      compl_le_compl_iff.mp (hlub fun a ha ↦ le_compl_iff_le_compl.mp (hlb ⟨a, ha, rfl⟩))⟩
    rintro _ ⟨a, ha, rfl⟩
    exact le_compl_iff_le_compl.mpr (hub ha)

/-- De Morgan duality between `IsLUB` of a complemented set and `IsGLB` of the original set. -/
theorem isLUB_image_compl_iff_isGLB : IsLUB (Compl.compl '' s) x ↔ IsGLB s xᶜ := by
  have himg : Compl.compl '' (Compl.compl '' s) = s := by rw [Set.image_image]; simp
  rw [← himg, isGLB_image_compl_iff_isLUB, himg, BoundedInvolutionPoset.compl_compl]

/-- Binary De Morgan duality between `IsGLB {xᶜ, yᶜ} z` and `IsLUB {x, y} zᶜ`. -/
theorem isGLB_pair_compl_iff_isLUB : IsGLB {xᶜ, yᶜ} z ↔ IsLUB {x, y} zᶜ := by
  rw [← Set.image_pair Compl.compl x y, isGLB_image_compl_iff_isLUB]

/-- Binary De Morgan duality between `IsLUB {xᶜ, yᶜ} z` and `IsGLB {x, y} zᶜ`. -/
theorem isLUB_pair_compl_iff_isGLB : IsLUB {xᶜ, yᶜ} z ↔ IsGLB {x, y} zᶜ := by
  rw [← Set.image_pair Compl.compl x y, isLUB_image_compl_iff_isGLB]

end Calculus

section Bridges

/-- Upgrade a bounded involution poset `P` satisfying `∀ x : P, IsLUB {x, xᶜ} ⊤` to an
`Orthoposet`, preserving the existing `PartialOrder`, `BoundedOrder`, and `Compl`. -/
@[expose, instance_reducible]
def toOrthoposet {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [BoundedInvolutionPoset P]
    (hlub : ∀ x : P, IsLUB {x, xᶜ} ⊤) : Orthoposet P where
  toPartialOrder := ‹PartialOrder P›
  toBoundedOrder := ‹BoundedOrder P›
  toCompl := ‹Compl P›
  compl_compl := BoundedInvolutionPoset.compl_compl
  compl_anti := BoundedInvolutionPoset.compl_anti
  isLUB_compl := hlub
  isGLB_compl x := by
    have h : IsGLB {xᶜᶜ, xᶜ} ⊥ := isGLB_pair_compl_iff_isLUB.mpr
      (by simpa only [compl_bot, Set.pair_comm] using hlub x)
    simpa only [BoundedInvolutionPoset.compl_compl] using h

/-- A partial order `P` is *lattice-ordered* if every pair of elements in `P` admits both a
least upper bound and a greatest lower bound. -/
def IsLatticeOrdered (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y : P, (∃ z : P, IsLUB {x, y} z) ∧ (∃ w : P, IsGLB {x, y} w)

/-- Definitional equality unfolding `BoundedInvolutionPoset.IsLatticeOrdered`. -/
lemma isLatticeOrdered_def (P : Type*) [PartialOrder P] :
    IsLatticeOrdered P = ∀ x y : P, (∃ z : P, IsLUB {x, y} z) ∧ (∃ w : P, IsGLB {x, y} w) :=
  by rfl

@[grind =] theorem isLatticeOrdered_iff (P : Type*) [PartialOrder P] :
    IsLatticeOrdered P ↔ ∀ x y : P, (∃ z : P, IsLUB {x, y} z) ∧ (∃ w : P, IsGLB {x, y} w) :=
  Iff.rfl

/-- In a bounded involution poset, if every pair admits a least upper bound, then every pair also
admits a greatest lower bound by De Morgan duality. -/
theorem exists_isGLB_of_forall_exists_isLUB {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [BoundedInvolutionPoset P] (hsup : ∀ x y : P, ∃ z : P, IsLUB {x, y} z) (x y : P) :
    ∃ w : P, IsGLB {x, y} w := by
  obtain ⟨z, hz⟩ := hsup xᶜ yᶜ
  refine ⟨zᶜ, ?_⟩
  have h : IsGLB {xᶜᶜ, yᶜᶜ} zᶜ :=
    isGLB_pair_compl_iff_isLUB.mpr (by simpa only [BoundedInvolutionPoset.compl_compl] using hz)
  simpa only [BoundedInvolutionPoset.compl_compl] using h

/-- A bounded involution poset is lattice-ordered iff every pair admits a least upper bound. -/
theorem isLatticeOrdered_iff_exists_isLUB {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [BoundedInvolutionPoset P] :
    IsLatticeOrdered P ↔ ∀ x y : P, ∃ z : P, IsLUB {x, y} z :=
  ⟨fun h x y ↦ (h x y).1, fun hsup x y ↦ ⟨hsup x y, exists_isGLB_of_forall_exists_isLUB hsup x y⟩⟩

end Bridges

end BoundedInvolutionPoset

/-- A bundled isomorphism of bounded involution posets: an order isomorphism `α ≃o β` commuting
with complementation `ᶜ`. -/
structure BoundedInvolutionPosetIso (α β : Type*) [PartialOrder α] [BoundedOrder α] [Compl α]
    [BoundedInvolutionPoset α] [PartialOrder β] [BoundedOrder β] [Compl β]
    [BoundedInvolutionPoset β] where
  /-- Underlying order isomorphism between bounded involution posets. -/
  toOrderIso : α ≃o β
  /-- An isomorphism commutes with complementation `ᶜ`. -/
  map_compl' : ∀ x : α, toOrderIso xᶜ = (toOrderIso x)ᶜ

namespace BoundedInvolutionPosetIso

section Basic

variable {α β γ : Type*} [PartialOrder α] [BoundedOrder α] [Compl α] [BoundedInvolutionPoset α]
  [PartialOrder β] [BoundedOrder β] [Compl β] [BoundedInvolutionPoset β]
  [PartialOrder γ] [BoundedOrder γ] [Compl γ] [BoundedInvolutionPoset γ]

/-- `EquivLike` instance equipping `BoundedInvolutionPosetIso α β` with coercion to bijections. -/
instance instEquivLike : EquivLike (BoundedInvolutionPosetIso α β) α β where
  coe e := e.toOrderIso
  inv e := e.toOrderIso.symm
  left_inv e := e.toOrderIso.left_inv
  right_inv e := e.toOrderIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h₁

/-- Extensionality for bounded involution poset isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : BoundedInvolutionPosetIso α β} (h : ∀ x : α, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toOrderIso_apply (e : BoundedInvolutionPosetIso α β) (x : α) :
    e.toOrderIso x = e x := by rfl

/-- Underlying equivalence `α ≃ β` of a bounded involution poset isomorphism. -/
def toEquiv (e : BoundedInvolutionPosetIso α β) : α ≃ β :=
  e.toOrderIso.toEquiv

@[simp, grind =] theorem toEquiv_apply (e : BoundedInvolutionPosetIso α β) (x : α) :
    e.toEquiv x = e x := by rfl

@[simp, grind =] theorem map_compl (e : BoundedInvolutionPosetIso α β) (x : α) :
    e xᶜ = (e x)ᶜ :=
  e.map_compl' x

@[simp, grind =] theorem map_top (e : BoundedInvolutionPosetIso α β) : e ⊤ = ⊤ :=
  OrderIso.map_top e.toOrderIso

@[simp, grind =] theorem map_bot (e : BoundedInvolutionPosetIso α β) : e ⊥ = ⊥ :=
  OrderIso.map_bot e.toOrderIso

@[simp, grind =] theorem map_le_map_iff (e : BoundedInvolutionPosetIso α β) {x y : α} :
    e x ≤ e y ↔ x ≤ y :=
  e.toOrderIso.map_rel_iff

variable (α) in
/-- Identity isomorphism on a bounded involution poset `α`. -/
protected def refl : BoundedInvolutionPosetIso α α where
  toOrderIso := OrderIso.refl α
  map_compl' _ := rfl

@[simp, grind =] theorem refl_apply (x : α) :
    BoundedInvolutionPosetIso.refl α x = x := by rfl

/-- Inverse of a bounded involution poset isomorphism. -/
def symm (e : BoundedInvolutionPosetIso α β) : BoundedInvolutionPosetIso β α where
  toOrderIso := e.toOrderIso.symm
  map_compl' y := e.toOrderIso.injective (by
    rw [e.toOrderIso.apply_symm_apply, e.map_compl', e.toOrderIso.apply_symm_apply])

@[simp, grind =] theorem toOrderIso_symm (e : BoundedInvolutionPosetIso α β) :
    e.symm.toOrderIso = e.toOrderIso.symm := by rfl

@[simp, grind =] theorem symm_apply_apply (e : BoundedInvolutionPosetIso α β) (x : α) :
    e.symm (e x) = x :=
  e.toOrderIso.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : BoundedInvolutionPosetIso α β) (y : β) :
    e (e.symm y) = y :=
  e.toOrderIso.right_inv y

@[simp, grind =] theorem symm_symm (e : BoundedInvolutionPosetIso α β) : e.symm.symm = e := by rfl

/-- Transitive composition of bounded involution poset isomorphisms. -/
def trans (e₁ : BoundedInvolutionPosetIso α β) (e₂ : BoundedInvolutionPosetIso β γ) :
    BoundedInvolutionPosetIso α γ where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_compl' x := by simp [e₁.map_compl', e₂.map_compl']

@[simp, grind =] theorem trans_apply (e₁ : BoundedInvolutionPosetIso α β)
    (e₂ : BoundedInvolutionPosetIso β γ) (x : α) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Construct a `BoundedInvolutionPosetIso` from an order isomorphism commuting with `ᶜ`. -/
def ofOrderIsoCompl (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ) :
    BoundedInvolutionPosetIso α β :=
  ⟨e, hc⟩

@[simp, grind =] theorem ofOrderIsoCompl_apply (e : α ≃o β) (hc : ∀ x : α, e xᶜ = (e x)ᶜ)
    (x : α) : ofOrderIsoCompl e hc x = e x := by rfl

@[simp, grind =] theorem ofOrderIsoCompl_symm_apply (e : α ≃o β)
    (hc : ∀ x : α, e xᶜ = (e x)ᶜ) (y : β) :
    (ofOrderIsoCompl e hc).symm y = e.symm y := by rfl

@[simp, grind =] theorem toOrderIso_ofOrderIsoCompl (e : α ≃o β)
    (hc : ∀ x : α, e xᶜ = (e x)ᶜ) :
    (ofOrderIsoCompl e hc).toOrderIso = e := by rfl

@[simp, grind =] theorem ofOrderIsoCompl_toOrderIso (e : BoundedInvolutionPosetIso α β) :
    ofOrderIsoCompl e.toOrderIso e.map_compl = e := by rfl

end Basic

section Orthoposet

variable {α β : Type*} [Orthoposet α] [Orthoposet β]

/-- Every bounded involution poset isomorphism between orthoposets induces an
`OrthoposetIso`. -/
def toOrthoposetIso (e : BoundedInvolutionPosetIso α β) : OrthoposetIso α β :=
  OrthoposetIso.ofOrderIsoCompl e.toOrderIso e.map_compl

@[simp, grind =] theorem toOrthoposetIso_apply (e : BoundedInvolutionPosetIso α β) (x : α) :
    e.toOrthoposetIso x = e x := by
  exact OrthoposetIso.ofOrderIsoCompl_apply e.toOrderIso e.map_compl x

end Orthoposet

end BoundedInvolutionPosetIso

namespace BoundedInvolutionPoset

/-- A `[0, 1]`-valued *state* on a bounded involution poset `P`: an order-preserving map
`m : P → unitInterval` satisfying `m ⊤ = 1` and `m xᶜ = unitInterval.symm (m x)`. -/
structure State (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P]
    [BoundedInvolutionPoset P] where
  /-- Underlying `[0, 1]`-valued evaluation function of a state. -/
  toFun : P → unitInterval
  /-- Every state sends `⊤` to `1`. -/
  map_top' : toFun ⊤ = 1
  /-- Every state is monotone (`x ≤ y → m x ≤ m y`). -/
  mono' : Monotone toFun
  /-- Every state respects complementation: `m xᶜ = unitInterval.symm (m x)`. -/
  map_compl' : ∀ x : P, toFun xᶜ = unitInterval.symm (toFun x)

namespace State

section Basic

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [BoundedInvolutionPoset P]

/-- `FunLike` coercion from states on `P` to functions `P → unitInterval`. -/
instance instFunLike : FunLike (State P) P unitInterval where
  coe := toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

/-- Extensionality for states on a bounded involution poset. -/
@[ext] theorem ext {m₁ m₂ : State P} (h : ∀ x : P, m₁ x = m₂ x) : m₁ = m₂ :=
  DFunLike.ext m₁ m₂ h

@[simp, grind =] theorem map_top (m : State P) : m ⊤ = 1 := m.map_top'

/-- Every state on a bounded involution poset is monotone. -/
theorem mono (m : State P) : Monotone m := m.mono'

@[simp, grind =] theorem map_compl (m : State P) (x : P) :
    m xᶜ = unitInterval.symm (m x) :=
  m.map_compl' x

@[simp, grind =] theorem map_bot (m : State P) : m ⊥ = 0 := by
  rw [← compl_top, m.map_compl, m.map_top, unitInterval.symm_one]

/-- Real-valued complement law `(m xᶜ : ℝ) = 1 - m x` for a state. -/
@[norm_cast, grind =] theorem coe_map_compl (m : State P) (x : P) :
    ((m xᶜ : unitInterval) : ℝ) = 1 - m x := by
  simp

/-- Partition of unity `(m x : ℝ) + m xᶜ = 1` for a state. -/
theorem coe_add_compl (m : State P) (x : P) : (m x : ℝ) + m xᶜ = 1 := by
  simp

/-- Pullback of a state along a bounded involution poset isomorphism. -/
def comap {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Compl Q] [BoundedInvolutionPoset Q]
    (e : BoundedInvolutionPosetIso P Q) (m : State Q) : State P where
  toFun x := m (e x)
  map_top' := by rw [e.map_top, m.map_top]
  mono' _ _ h := m.mono (e.map_le_map_iff.mpr h)
  map_compl' x := by rw [e.map_compl, m.map_compl]

@[simp, grind =] theorem comap_apply {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Compl Q]
    [BoundedInvolutionPoset Q] (e : BoundedInvolutionPosetIso P Q) (m : State Q) (x : P) :
    m.comap e x = m (e x) := by rfl

end Basic

end State

namespace StateSet

section Basic

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [BoundedInvolutionPoset P]

/-- A set `M` of states on a bounded involution poset `P` is *full* (order-determining) if
`m p ≤ m q` for all `m ∈ M` implies `p ≤ q`. -/
def IsFull (M : Set (State P)) : Prop :=
  ∀ p q : P, (∀ m ∈ M, m p ≤ m q) → p ≤ q

/-- Definitional equality unfolding `BoundedInvolutionPoset.StateSet.IsFull`. -/
lemma isFull_def (M : Set (State P)) :
    IsFull M = (∀ p q : P, (∀ m ∈ M, m p ≤ m q) → p ≤ q) := by rfl

@[grind =] theorem isFull_iff {M : Set (State P)} :
    IsFull M ↔ ∀ p q : P, (∀ m ∈ M, m p ≤ m q) → p ≤ q :=
  Iff.rfl

/-- Order characterization in a bounded involution poset with a full set of states. -/
theorem IsFull.le_iff {M : Set (State P)} (hM : IsFull M) {p q : P} :
    p ≤ q ↔ ∀ m ∈ M, m p ≤ m q :=
  ⟨fun h m _ ↦ m.mono h, hM p q⟩

/-- A full set of states separates distinct elements of `P`. -/
theorem IsFull.ext {M : Set (State P)} (hM : IsFull M) {p q : P} (h : ∀ m ∈ M, m p = m q) :
    p = q :=
  le_antisymm (hM p q fun m hm ↦ (h m hm).le) (hM q p fun m hm ↦ (h m hm).ge)

/-- Any superset of a full set of states is full. -/
theorem IsFull.mono {M₁ M₂ : Set (State P)} (hsub : M₁ ⊆ M₂) (hM₁ : IsFull M₁) : IsFull M₂ :=
  fun p q h ↦ hM₁ p q fun m hm ↦ h m (hsub hm)

end Basic

end StateSet

end BoundedInvolutionPoset

/-- A *generalized event set* (or *set of numerical events*) on `S`: a family of functions
`S → unitInterval` containing `0` and closed under pointwise involution `p ↦ 1 - p`. -/
structure GenEventSet (S : Type*) where
  /-- Underlying family of numerical events `S → unitInterval`. -/
  carrier : Set (S → unitInterval)
  /-- The identically zero event belongs to the generalized event set. -/
  zero_mem' : (0 : S → unitInterval) ∈ carrier
  /-- Closure under pointwise involution `s ↦ unitInterval.symm (p s)`. -/
  compl_mem' :
    ∀ {p : S → unitInterval}, p ∈ carrier → (fun s ↦ unitInterval.symm (p s)) ∈ carrier

namespace GenEventSet

section ClosureAndOrder

variable {S : Type*} {P : GenEventSet S}

/-- `SetLike` instance viewing `P : GenEventSet S` as a subset of `S → unitInterval`. -/
instance instSetLike : SetLike (GenEventSet S) (S → unitInterval) where
  coe P := P.carrier
  coe_injective P₁ P₂ h := by cases P₁; cases P₂; congr

/-- Inclusion partial order on `GenEventSet S`. -/
instance instPartialOrder : PartialOrder (GenEventSet S) := .ofSetLike (GenEventSet S)

@[simp] theorem mem_carrier {p : S → unitInterval} : p ∈ P.carrier ↔ p ∈ P := Iff.rfl

/-- Two generalized event sets on `S` are equal iff they contain the same functions. -/
@[ext] theorem ext {P₁ P₂ : GenEventSet S}
    (h : ∀ p : S → unitInterval, p ∈ P₁ ↔ p ∈ P₂) : P₁ = P₂ :=
  SetLike.ext h

/-- The identically zero function belongs to every generalized event set. -/
@[simp] theorem zero_mem (P : GenEventSet S) : (0 : S → unitInterval) ∈ P := P.zero_mem'

/-- Every generalized event set is closed under pointwise involution `s ↦ 1 - p s`. -/
theorem compl_mem {p : S → unitInterval} (hp : p ∈ P) :
    (fun s ↦ unitInterval.symm (p s)) ∈ P :=
  P.compl_mem' hp

/-- Pointwise involution preserves and reflects membership in a generalized event set. -/
theorem compl_mem_iff {p : S → unitInterval} :
    (fun s ↦ unitInterval.symm (p s)) ∈ P ↔ p ∈ P :=
  ⟨fun h ↦ (show p = fun s ↦ unitInterval.symm (unitInterval.symm (p s)) from
      funext fun s ↦ (unitInterval.symm_symm (p s)).symm) ▸ P.compl_mem h,
   P.compl_mem⟩

/-- The identically one function belongs to every generalized event set. -/
@[simp] theorem one_mem (P : GenEventSet S) : (1 : S → unitInterval) ∈ P := by
  have h : (fun s : S ↦ unitInterval.symm ((0 : S → unitInterval) s)) = 1 :=
    funext fun _ ↦ unitInterval.symm_zero
  exact h ▸ P.compl_mem P.zero_mem

/-- Greatest generalized event set `⊤` on `S`, consisting of all functions `S → unitInterval`. -/
instance instTop : Top (GenEventSet S) where
  top := ⟨Set.univ, Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩

@[simp] theorem mem_top (p : S → unitInterval) : p ∈ (⊤ : GenEventSet S) := Set.mem_univ p

/-- Least generalized event set `⊥` on `S`, consisting of `{0, 1}`. -/
instance instBot : Bot (GenEventSet S) where
  bot :=
    { carrier := {0, 1}
      zero_mem' := Or.inl rfl
      compl_mem' := by
        rintro p (rfl | rfl)
        · right; funext _; exact unitInterval.symm_zero
        · left; funext _; exact unitInterval.symm_one }

@[simp, grind =] theorem mem_bot {p : S → unitInterval} :
    p ∈ (⊥ : GenEventSet S) ↔ p = 0 ∨ p = 1 :=
  Iff.rfl

/-- Binary intersection of generalized event sets on `S`. -/
instance instMin : Min (GenEventSet S) where
  min P₁ P₂ :=
    { carrier := (P₁ : Set (S → unitInterval)) ∩ P₂
      zero_mem' := ⟨P₁.zero_mem, P₂.zero_mem⟩
      compl_mem' := fun h ↦ ⟨P₁.compl_mem h.1, P₂.compl_mem h.2⟩ }

@[simp, grind =] theorem mem_inf {P₁ P₂ : GenEventSet S} {p : S → unitInterval} :
    p ∈ P₁ ⊓ P₂ ↔ p ∈ P₁ ∧ p ∈ P₂ :=
  Iff.rfl

/-- Arbitrary intersection of a family of generalized event sets on `S`. -/
instance instInfSet : InfSet (GenEventSet S) where
  sInf ℱ :=
    { carrier := ⋂ P ∈ ℱ, (P : Set (S → unitInterval))
      zero_mem' := Set.mem_iInter₂.mpr fun P _ ↦ P.zero_mem
      compl_mem' := fun hp ↦
        Set.mem_iInter₂.mpr fun P hP ↦ P.compl_mem (Set.mem_iInter₂.mp hp P hP) }

@[simp, grind =] theorem mem_sInf {ℱ : Set (GenEventSet S)} {p : S → unitInterval} :
    p ∈ sInf ℱ ↔ ∀ P ∈ ℱ, p ∈ P := by
  rw [← SetLike.mem_coe]
  exact Set.mem_iInter₂

end ClosureAndOrder

section PosetStructure

variable {S : Type*} {P : GenEventSet S}

/-- Pointwise partial order on elements of a generalized event set `P`. -/
instance instPartialOrderCoe (P : GenEventSet S) : PartialOrder P :=
  PartialOrder.lift Subtype.val Subtype.coe_injective

/-- Function coercion viewing each element `p : P` as a function `S → unitInterval`. -/
instance instCoeFun (P : GenEventSet S) : CoeFun P (fun _ ↦ S → unitInterval) := ⟨Subtype.val⟩

/-- Least element `⊥ = 0` of a generalized event set `P`. -/
instance instBotCoe (P : GenEventSet S) : Bot P := ⟨⟨0, P.zero_mem⟩⟩

/-- Greatest element `⊤ = 1` of a generalized event set `P`. -/
instance instTopCoe (P : GenEventSet S) : Top P := ⟨⟨1, P.one_mem⟩⟩

/-- Pointwise complementation `pᶜ s = unitInterval.symm (p s)` on `P`. -/
instance instComplCoe (P : GenEventSet S) : Compl P where
  compl p := ⟨fun s ↦ unitInterval.symm (p s), P.compl_mem p.2⟩

/-- Bounded-order structure `(0, 1)` on a generalized event set `P`. -/
instance instBoundedOrderCoe (P : GenEventSet S) : BoundedOrder P where
  top := ⊤
  le_top _ _ := unitInterval.le_one'
  bot := ⊥
  bot_le _ _ := unitInterval.nonneg'

/-- Every generalized event set `(S, P)` forms a `BoundedInvolutionPoset` under pointwise order
and `p ↦ 1 - p`. -/
instance instBoundedInvolutionPoset (P : GenEventSet S) : BoundedInvolutionPoset P where
  compl_compl p := Subtype.ext <| funext fun s ↦ unitInterval.symm_symm (p s)
  compl_anti {_ _} h s := unitInterval.symm_le_symm.mpr (h s)

@[simp, norm_cast] theorem coe_bot (P : GenEventSet S) :
    ((⊥ : P) : S → unitInterval) = 0 := by rfl

@[simp, norm_cast] theorem coe_top (P : GenEventSet S) :
    ((⊤ : P) : S → unitInterval) = 1 := by rfl

/-- Function-level pointwise complementation formula on `P`. -/
@[grind =] theorem coe_compl (p : P) :
    ((pᶜ : P) : S → unitInterval) = fun s ↦ unitInterval.symm (p s) := by rfl

/-- Coercion to `S → unitInterval` reflects and preserves order. -/
@[norm_cast, grind =] theorem coe_le_coe {p q : P} :
    (p : S → unitInterval) ≤ q ↔ p ≤ q := Iff.rfl

/-- Comparison of subtype constructors in `P` reduces to pointwise order on `S → unitInterval`. -/
@[grind =] theorem mk_le_mk {p q : S → unitInterval} {hp : p ∈ P} {hq : q ∈ P} :
    (⟨p, hp⟩ : P) ≤ ⟨q, hq⟩ ↔ p ≤ q := Iff.rfl

/-- Pointwise characterization of the partial order on `P`. -/
theorem le_iff_forall {p q : P} : p ≤ q ↔ ∀ s : S, p s ≤ q s := Iff.rfl

/-- Pointwise evaluation of the least element `⊥` at `s : S`. -/
theorem bot_apply (P : GenEventSet S) (s : S) : (⊥ : P) s = 0 := by rfl

/-- Pointwise evaluation of the greatest element `⊤` at `s : S`. -/
theorem top_apply (P : GenEventSet S) (s : S) : (⊤ : P) s = 1 := by rfl

@[simp, grind =] theorem compl_apply (p : P) (s : S) :
    (pᶜ : P) s = unitInterval.symm (p s) := by rfl

/-- Real-valued pointwise complement evaluation `((pᶜ s : unitInterval) : ℝ) = 1 - p s`. -/
theorem coe_compl_apply (p : P) (s : S) : ((pᶜ s : unitInterval) : ℝ) = 1 - p s := by rfl

end PosetStructure

section FieldsAndProbAlgebras

variable {S : Type*}

/-- A generalized event set `P : GenEventSet S` is a *generalized field* if it is closed under
pointwise sums of orthogonal pairs: whenever `p ≤ qᶜ`, the pointwise sum `p + q` lies in `P`. -/
def IsGenField (P : GenEventSet S) : Prop :=
  ∀ {p q : P}, p ≤ qᶜ → ∃ r : P, ∀ s : S, (r s : ℝ) = p s + q s

/-- Definitional equality unfolding `GenEventSet.IsGenField`. -/
lemma isGenField_def (P : GenEventSet S) :
    P.IsGenField = (∀ {p q : P}, p ≤ qᶜ → ∃ r : P, ∀ s : S, (r s : ℝ) = p s + q s) := by rfl

@[grind =] theorem isGenField_iff (P : GenEventSet S) :
    P.IsGenField ↔ ∀ {p q : P}, p ≤ qᶜ → ∃ r : P, ∀ s : S, (r s : ℝ) = p s + q s := Iff.rfl

/-- A generalized event set `P : GenEventSet S` is a *probability algebra* (in the sense of
Mączyński) if it is a generalized field and every pairwise-orthogonal triple `p ≤ qᶜ`, `q ≤ rᶜ`,
`r ≤ pᶜ` has its pointwise sum `p + q + r` in `P`. -/
def IsProbAlgebra (P : GenEventSet S) : Prop :=
  P.IsGenField ∧
    ∀ {p q r : P}, p ≤ qᶜ → q ≤ rᶜ → r ≤ pᶜ → ∃ w : P, ∀ s : S, (w s : ℝ) = p s + q s + r s

/-- Definitional equality unfolding `GenEventSet.IsProbAlgebra`. -/
lemma isProbAlgebra_def (P : GenEventSet S) :
    P.IsProbAlgebra = (P.IsGenField ∧
      ∀ {p q r : P}, p ≤ qᶜ → q ≤ rᶜ → r ≤ pᶜ → ∃ w : P, ∀ s : S, (w s : ℝ) = p s + q s + r s) :=
  by rfl

@[grind =] theorem isProbAlgebra_iff (P : GenEventSet S) :
    P.IsProbAlgebra ↔ P.IsGenField ∧
      ∀ {p q r : P}, p ≤ qᶜ → q ≤ rᶜ → r ≤ pᶜ → ∃ w : P, ∀ s : S, (w s : ℝ) = p s + q s + r s :=
  Iff.rfl

/-- Every probability algebra is a generalized field. -/
theorem IsProbAlgebra.isGenField {P : GenEventSet S} (hP : P.IsProbAlgebra) : P.IsGenField :=
  hP.1

/-- Every generalized field is closed under relative differences `q - p` of nested pairs
`p ≤ q`. -/
theorem IsGenField.sdiff_mem_of_le {P : GenEventSet S} (hP : P.IsGenField) {p q : P}
    (hpq : p ≤ q) : ∃ d : P, ∀ s : S, (d s : ℝ) = q s - p s := by
  have hle : p ≤ (qᶜ)ᶜ := by simpa only [BoundedInvolutionPoset.compl_compl] using hpq
  obtain ⟨r, hr⟩ := hP hle
  refine ⟨rᶜ, fun s ↦ ?_⟩
  rw [coe_compl_apply, hr s, coe_compl_apply]
  ring

/-- In any probability algebra `P`, the pointwise sum `r = p + q` of an orthogonal pair `p ≤ qᶜ`
is the least upper bound of `{p, q}` in `(P, ≤)`. -/
theorem IsProbAlgebra.isLUB_add_of_le_compl {P : GenEventSet S} (hP : P.IsProbAlgebra)
    {p q r : P} (hpq : p ≤ qᶜ) (hr : ∀ s : S, (r s : ℝ) = p s + q s) : IsLUB {p, q} r := by
  refine ⟨?_, ?_⟩
  · rintro x (rfl | hx)
    · intro s
      exact Subtype.coe_le_coe.mp (by rw [hr s]; linarith [unitInterval.nonneg (q s)])
    · rw [Set.mem_singleton_iff.mp hx]
      intro s
      exact Subtype.coe_le_coe.mp (by rw [hr s]; linarith [unitInterval.nonneg (p s)])
  · intro u hu
    have hpu : p ≤ u := hu (Set.mem_insert p {q})
    have hqu : q ≤ u := hu (Set.mem_insert_of_mem p rfl)
    have hqucc : q ≤ (uᶜ)ᶜ := by simpa only [BoundedInvolutionPoset.compl_compl] using hqu
    have hucp : uᶜ ≤ pᶜ := BoundedInvolutionPoset.compl_anti hpu
    obtain ⟨w, hw⟩ := hP.2 hpq hqucc hucp
    intro s
    refine Subtype.coe_le_coe.mp ?_
    have hw1 : (w s : ℝ) ≤ 1 := unitInterval.le_one (w s)
    have hws := hw s
    rw [coe_compl_apply] at hws
    linarith [hr s]

/-- Every probability algebra `(S, P)` forms an `Orthoposet`, extending its underlying
`BoundedInvolutionPoset` structure without typeclass diamonds. -/
@[expose, instance_reducible]
def IsProbAlgebra.toOrthoposet {P : GenEventSet S} (hP : P.IsProbAlgebra) : Orthoposet P :=
  BoundedInvolutionPoset.toOrthoposet fun x ↦
    hP.isLUB_add_of_le_compl (BoundedInvolutionPoset.compl_compl x).ge fun _ ↦ by simp

/-- Every probability algebra `(S, P)` forms an `OrthomodularPoset`, with orthogonal joins
given by pointwise addition and relative differences by pointwise subtraction. -/
@[expose, instance_reducible]
def IsProbAlgebra.toOrthomodularPoset {P : GenEventSet S} (hP : P.IsProbAlgebra) :
    OrthomodularPoset P :=
  @OrthomodularPoset.ofOrthogonalExists P hP.toOrthoposet
    (fun {p q} hpq ↦ by
      have hpq' : p ≤ qᶜ := hpq
      obtain ⟨r, hr⟩ := hP.isGenField hpq'
      exact ⟨r, hP.isLUB_add_of_le_compl hpq' hr⟩)
    (fun {p q} hpq ↦ by
      obtain ⟨d, hd⟩ := IsGenField.sdiff_mem_of_le hP.isGenField hpq
      have hpd : p ≤ dᶜ := fun s ↦ Subtype.coe_le_coe.mp
        (by rw [coe_compl_apply, hd s]; linarith [unitInterval.le_one (q s)])
      have hq_lub : IsLUB {p, d} q := hP.isLUB_add_of_le_compl hpd fun s ↦ by linarith [hd s]
      exact ⟨d, hpd, hq_lub⟩)

/-- Pointwise evaluation of `OrthomodularPoset.orthJoin` in a probability algebra equals
pointwise addition `p s + q s`. -/
theorem IsProbAlgebra.coe_orthJoin_apply {P : GenEventSet S} (hP : P.IsProbAlgebra)
    {p q : P} (h : @Orthoposet.Orthogonal P hP.toOrthoposet p q) (s : S) :
    ((@OrthomodularPoset.orthJoin P hP.toOrthomodularPoset p q h s : unitInterval) : ℝ) =
      p s + q s := by
  have hle : p ≤ qᶜ := h
  obtain ⟨r, hr⟩ := hP.isGenField hle
  have heq : @OrthomodularPoset.orthJoin P hP.toOrthomodularPoset p q h = r :=
    (@OrthomodularPoset.eq_orthJoin_of_isLUB P hP.toOrthomodularPoset p q r h
      (hP.isLUB_add_of_le_compl hle hr)).symm
  rw [heq, hr s]

/-- Pointwise evaluation of `OrthomodularPoset.orthDiff` in a probability algebra equals
pointwise subtraction `q s - p s`. -/
theorem IsProbAlgebra.coe_orthDiff_apply {P : GenEventSet S} (hP : P.IsProbAlgebra)
    {p q : P} (h : p ≤ q) (s : S) :
    ((@OrthomodularPoset.orthDiff P hP.toOrthomodularPoset p q h s : unitInterval) : ℝ) =
      q s - p s := by
  obtain ⟨d, hd⟩ := IsGenField.sdiff_mem_of_le hP.isGenField h
  have hpd : @Orthoposet.Orthogonal P hP.toOrthoposet p d := fun s ↦
    Subtype.coe_le_coe.mp (by rw [coe_compl_apply, hd s]; linarith [unitInterval.le_one (q s)])
  have hq_lub : IsLUB {p, d} q := hP.isLUB_add_of_le_compl hpd fun s' ↦ by linarith [hd s']
  have heq : d = @OrthomodularPoset.orthDiff P hP.toOrthomodularPoset p q h :=
    @OrthomodularPoset.eq_orthDiff_of_orthogonal_isLUB P hP.toOrthomodularPoset p q d h hpd hq_lub
  rw [← heq, hd s]

end FieldsAndProbAlgebras

section EvaluationStates

variable {S : Type*}

/-- Point-evaluation state `p ↦ p s` on a generalized event set `P : GenEventSet S` at a
sample point `s : S`. -/
def evalState (P : GenEventSet S) (s : S) : BoundedInvolutionPoset.State P where
  toFun p := p s
  map_top' := P.top_apply s
  mono' _ _ h := h s
  map_compl' p := P.compl_apply p s

@[simp, grind =] theorem evalState_apply (P : GenEventSet S) (s : S) (p : P) :
    P.evalState s p = p s := by rfl

/-- The range of all point-evaluation states `{P.evalState s | s ∈ S}` is full (order-determining)
on every generalized event set `P`. -/
theorem isFull_range_evalState (P : GenEventSet S) :
    BoundedInvolutionPoset.StateSet.IsFull (Set.range P.evalState) :=
  fun _ _ h s ↦ h (P.evalState s) ⟨s, rfl⟩

end EvaluationStates

end GenEventSet

namespace ConcreteLogic

section GenEventEmbedding

variable {S : Type*}

private lemma symm_indicator_one_eq_compl (A : Set S) :
    (fun s ↦ unitInterval.symm (Set.indicator A (fun _ ↦ (1 : unitInterval)) s)) =
      Set.indicator Aᶜ (fun _ ↦ (1 : unitInterval)) := by
  funext s
  by_cases hs : s ∈ A <;> simp [hs]

private lemma indicator_one_le_indicator_one_iff {A B : Set S} :
    Set.indicator A (fun _ ↦ (1 : unitInterval)) ≤
      Set.indicator B (fun _ ↦ (1 : unitInterval)) ↔ A ⊆ B := by
  refine ⟨fun h s hs ↦ ?_, fun h s ↦ ?_⟩
  · by_contra hsB
    have hle := h s
    simp only [Set.indicator_of_mem hs, Set.indicator_of_notMem hsB] at hle
    have hle' : (1 : ℝ) ≤ 0 := hle
    linarith
  · by_cases hsA : s ∈ A
    · simp [hsA, h hsA]
    · simp [hsA]

private lemma indicator_one_eq_indicator_one_iff {A B : Set S} :
    Set.indicator A (fun _ ↦ (1 : unitInterval)) =
      Set.indicator B (fun _ ↦ (1 : unitInterval)) ↔ A = B :=
  ⟨fun h ↦ Set.Subset.antisymm (indicator_one_le_indicator_one_iff.mp h.le)
      (indicator_one_le_indicator_one_iff.mp h.ge),
    fun h ↦ by subst h; rfl⟩

/-- Embed a concrete logic `(S, L)` as a generalized event set `L.toGenEventSet : GenEventSet S`
consisting of the `{0, 1}`-valued indicator functions of sets in `L`. -/
noncomputable def toGenEventSet (L : ConcreteLogic S) : GenEventSet S where
  carrier := {p : S → unitInterval | ∃ A ∈ L, p = Set.indicator A (fun _ ↦ 1)}
  zero_mem' := ⟨∅, L.empty_mem, (Set.indicator_empty (fun _ ↦ (1 : unitInterval))).symm⟩
  compl_mem' := by
    rintro p ⟨A, hA, rfl⟩
    exact ⟨Aᶜ, L.compl_mem hA, symm_indicator_one_eq_compl A⟩

/-- Definitional carrier formula for `ConcreteLogic.toGenEventSet`. -/
lemma toGenEventSet_def (L : ConcreteLogic S) :
    L.toGenEventSet.carrier =
      {p : S → unitInterval | ∃ A ∈ L, p = Set.indicator A (fun _ ↦ 1)} := by rfl

@[grind =] theorem mem_toGenEventSet_iff (L : ConcreteLogic S)
    {p : S → unitInterval} :
    p ∈ L.toGenEventSet ↔ ∃ A ∈ L, p = Set.indicator A (fun _ ↦ 1) := Iff.rfl

/-- Canonical element `L.toGenEvent A` in `L.toGenEventSet` associated with `A : L`. -/
noncomputable def toGenEvent (L : ConcreteLogic S) (A : L) : L.toGenEventSet :=
  ⟨Set.indicator (A : Set S) (fun _ ↦ 1), ⟨A, A.2, rfl⟩⟩

@[simp, grind =] theorem toGenEvent_apply (L : ConcreteLogic S) (A : L) (s : S) :
    L.toGenEvent A s = Set.indicator (A : Set S) (fun _ ↦ 1) s := by rfl

/-- Canonical isomorphism of bounded involution posets between a concrete logic `L` and its
indicator generalized event set `L.toGenEventSet`. -/
noncomputable def toGenEventSetIso (L : ConcreteLogic S) :
    BoundedInvolutionPosetIso L L.toGenEventSet := by
  classical
  let toFun : L → L.toGenEventSet := L.toGenEvent
  let invFun : L.toGenEventSet → L := fun p ↦
    ⟨p.2.choose, p.2.choose_spec.1⟩
  have left_inv : Function.LeftInverse invFun toFun := fun A ↦ by
    apply Subtype.ext
    exact (indicator_one_eq_indicator_one_iff.mp (L.toGenEvent A).2.choose_spec.2).symm
  have right_inv : Function.RightInverse invFun toFun := fun p ↦ by
    apply Subtype.ext
    exact p.2.choose_spec.2.symm
  exact BoundedInvolutionPosetIso.ofOrderIsoCompl
    { toEquiv := ⟨toFun, invFun, left_inv, right_inv⟩
      map_rel_iff' := fun {A B} ↦ by
        change L.toGenEvent A ≤ L.toGenEvent B ↔ A ≤ B
        change Set.indicator (A : Set S) (fun _ ↦ (1 : unitInterval)) ≤
          Set.indicator (B : Set S) (fun _ ↦ 1) ↔ A ≤ B
        exact indicator_one_le_indicator_one_iff.trans coe_le_coe }
    fun A ↦ by
      apply Subtype.ext
      exact (symm_indicator_one_eq_compl (A : Set S)).symm

@[simp, grind =] theorem toGenEventSetIso_apply (L : ConcreteLogic S) (A : L) :
    L.toGenEventSetIso A = L.toGenEvent A := by rfl

private lemma subset_compl_of_le_compl {L : ConcreteLogic S}
    {p q : L.toGenEventSet} {A B : Set S}
    (hp : (p : S → unitInterval) = Set.indicator A (fun _ ↦ 1))
    (hq : (q : S → unitInterval) = Set.indicator B (fun _ ↦ 1))
    (hpq : p ≤ qᶜ) : A ⊆ Bᶜ := by
  refine indicator_one_le_indicator_one_iff.mp fun s ↦ ?_
  have hle : (p : S → unitInterval) s ≤ unitInterval.symm ((q : S → unitInterval) s) := by
    simpa only [GenEventSet.compl_apply] using hpq s
  rw [hp, hq] at hle
  simpa only [← symm_indicator_one_eq_compl B] using hle

/-- The indicator generalized event set `L.toGenEventSet` of every concrete logic `(S, L)` is a
probability algebra (`GenEventSet.IsProbAlgebra`), hence an orthomodular poset. -/
theorem isProbAlgebra_toGenEventSet (L : ConcreteLogic S) : L.toGenEventSet.IsProbAlgebra := by
  refine ⟨?_, ?_⟩
  · intro p q hpq
    obtain ⟨A, hA, hp⟩ := p.2
    obtain ⟨B, hB, hq⟩ := q.2
    have hdisj : Disjoint A B :=
      Set.subset_compl_iff_disjoint_right.mp (subset_compl_of_le_compl hp hq hpq)
    refine ⟨⟨Set.indicator (A ∪ B) (fun _ ↦ 1),
      ⟨A ∪ B, L.union_mem_of_disjoint hA hB hdisj, rfl⟩⟩, fun s ↦ ?_⟩
    change ((Set.indicator (A ∪ B) (fun _ ↦ (1 : unitInterval)) s : unitInterval) : ℝ) =
      ((p : S → unitInterval) s : ℝ) + ((q : S → unitInterval) s : ℝ)
    rw [hp, hq]
    by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B
    · exact absurd hsB (Set.disjoint_left.mp hdisj hsA)
    all_goals simp [hsA, hsB]
  · intro p q r hpq hqr hrp
    obtain ⟨A, hA, hp⟩ := p.2
    obtain ⟨B, hB, hq⟩ := q.2
    obtain ⟨C, hC, hr⟩ := r.2
    have hdisjAB : Disjoint A B :=
      Set.subset_compl_iff_disjoint_right.mp (subset_compl_of_le_compl hp hq hpq)
    have hdisjBC : Disjoint B C :=
      Set.subset_compl_iff_disjoint_right.mp (subset_compl_of_le_compl hq hr hqr)
    have hdisjCA : Disjoint C A :=
      Set.subset_compl_iff_disjoint_right.mp (subset_compl_of_le_compl hr hp hrp)
    have hAB : A ∪ B ∈ L := L.union_mem_of_disjoint hA hB hdisjAB
    have hdisjABC : Disjoint (A ∪ B) C :=
      Set.disjoint_union_left.mpr ⟨hdisjCA.symm, hdisjBC⟩
    refine ⟨⟨Set.indicator (A ∪ B ∪ C) (fun _ ↦ 1),
      ⟨A ∪ B ∪ C, L.union_mem_of_disjoint hAB hC hdisjABC, rfl⟩⟩, fun s ↦ ?_⟩
    change ((Set.indicator (A ∪ B ∪ C) (fun _ ↦ (1 : unitInterval)) s : unitInterval) : ℝ) =
      ((p : S → unitInterval) s : ℝ) + ((q : S → unitInterval) s : ℝ) +
        ((r : S → unitInterval) s : ℝ)
    rw [hp, hq, hr]
    by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> by_cases hsC : s ∈ C
    · exact absurd hsB (Set.disjoint_left.mp hdisjAB hsA)
    · exact absurd hsB (Set.disjoint_left.mp hdisjAB hsA)
    · exact absurd hsA (Set.disjoint_left.mp hdisjCA hsC)
    · simp [hsA, hsB, hsC]
    · exact absurd hsC (Set.disjoint_left.mp hdisjBC hsB)
    all_goals simp [hsA, hsB, hsC]

/-- Witness from the four-point even-cardinality concrete logic `evenCard 2` on `Fin 4`: there
exists a non-Boolean concrete logic `L` whose indicator generalized event set `L.toGenEventSet` is
a probability algebra (`GenEventSet.IsProbAlgebra`) that is not closed under pointwise maxima. -/
theorem exists_toGenEventSet_isProbAlgebra_not_isBoolean :
    ∃ L : ConcreteLogic (Fin 4),
      L.toGenEventSet.IsProbAlgebra ∧
        ¬ L.IsBooleanSetAlgebra ∧
        ∃ p q : L.toGenEventSet, (fun s ↦ max (p s) (q s)) ∉ L.toGenEventSet := by
  refine ⟨evenCard 2, isProbAlgebra_toGenEventSet (evenCard 2),
    not_isBooleanSetAlgebra_evenCard_two, ?_⟩
  have h01 : ({0, 1} : Set (Fin 4)) ∈ evenCard 2 := union_pair_notMem_evenCard_two.1
  have h02 : ({0, 2} : Set (Fin 4)) ∈ evenCard 2 := union_pair_notMem_evenCard_two.2.1
  have h012 : (({0, 1} : Set (Fin 4)) ∪ {0, 2}) ∉ evenCard 2 :=
    union_pair_notMem_evenCard_two.2.2
  let p : (evenCard 2).toGenEventSet := (evenCard 2).toGenEvent ⟨{0, 1}, h01⟩
  let q : (evenCard 2).toGenEventSet := (evenCard 2).toGenEvent ⟨{0, 2}, h02⟩
  refine ⟨p, q, ?_⟩
  rw [mem_toGenEventSet_iff]
  rintro ⟨C, hC, hmax⟩
  have hCeq : C = ({0, 1} : Set (Fin 4)) ∪ {0, 2} := by
    apply indicator_one_eq_indicator_one_iff.mp
    funext s
    have hs := congrFun hmax s
    rw [← hs]
    by_cases hs' : s ∈ ({0, 1} : Set (Fin 4)) ∪ {0, 2}
    · rw [Set.indicator_of_mem hs']
      rcases hs' with h1 | h2
      · simp [p, q, h1, max_eq_left unitInterval.le_one']
      · simp [p, q, h2, max_eq_right unitInterval.le_one']
    · rw [Set.indicator_of_notMem hs', Set.mem_union, not_or] at *
      simp [p, q, hs'.1, hs'.2]
  exact h012 (hCeq ▸ hC)

end GenEventEmbedding

end ConcreteLogic

end PaperLib
