module

public import Mathlib.Data.Set.Card

/-!
# Tolerance Relations on Partially Ordered Sets

This module develops the foundational theory of tolerance relations on partially ordered sets
(`PaperLib.Order.Tolerance`), their order-theoretic structure, duality, lattice construction,
maximal tolerance blocks (`PaperLib.Order.Tolerance.IsBlock`), order-convexity of blocks, and the
structure of 2-uniform tolerance relations (`PaperLib.Order.Tolerance.IsTwoUniform`).

A tolerance relation on a poset `P` is a reflexive, symmetric binary relation compatible with
existing binary joins and meets (`lub_compat`, `glb_compat`) and satisfying local chain and pair
bounding conditions whenever the relation is not total (`chain_bound`, `pair_bound`).

## Main declarations

- `PaperLib.Order.Tolerance`: bundled tolerance relations on a poset `P`, with `CoeFun`,
  `PartialOrder`, and `BoundedOrder` instances (`⊥` is equality `Eq`, `⊤` is the total relation).
- `PaperLib.Order.Tolerance.dual`, `PaperLib.Order.Tolerance.dual_apply`,
  `PaperLib.Order.Tolerance.dual_dual`, `PaperLib.Order.Tolerance.dual_ne_top_iff`: order-dual
  tolerance relation on `Pᵒᵈ`.
- `PaperLib.Order.Tolerance.ofLattice`, `PaperLib.Order.Tolerance.ofLattice_apply`: construction
  of a poset tolerance from a compatible reflexive symmetric relation on a lattice.
- `PaperLib.Order.Tolerance.IsBlock`, `PaperLib.Order.Tolerance.exists_isBlock_superset`,
  `PaperLib.Order.Tolerance.exists_isBlock_mem`,
  `PaperLib.Order.Tolerance.rel_iff_exists_isBlock`,
  `PaperLib.Order.Tolerance.IsBlock.ordConnected`: maximal tolerance blocks, Zorn existence, block
  covering of related pairs, and order-convexity of every block.
- `PaperLib.Order.Tolerance.IsTwoUniform`,
  `PaperLib.Order.Tolerance.isTwoUniform_iff_exists_pair`,
  `PaperLib.Order.Tolerance.IsTwoUniform.dual`,
  `PaperLib.Order.Tolerance.IsTwoUniform.ne_top_of_card_ne_two`,
  `PaperLib.Order.Tolerance.IsTwoUniform.ne_top_of_three_distinct`,
  `PaperLib.Order.Tolerance.IsTwoUniform.exists_partner`: 2-uniform tolerance relations whose
  blocks all have cardinality `2`.
- `PaperLib.Order.Tolerance.IsLowerNeighbor`, `PaperLib.Order.Tolerance.IsUpperNeighbor`,
  `PaperLib.Order.Tolerance.IsTwoUniform.lowerNeighbor_unique`,
  `PaperLib.Order.Tolerance.IsTwoUniform.upperNeighbor_unique`,
  `PaperLib.Order.Tolerance.IsTwoUniform.eq_or_covBy_of_ne_top`,
  `PaperLib.Order.Tolerance.IsTwoUniform.eq_or_covBy_of_card_ne_two`,
  `PaperLib.Order.Tolerance.IsTwoUniform.exists_lower_or_upper_neighbor`: neighbor uniqueness and
  the covering dichotomy (`a = b ∨ a ⋖ b ∨ b ⋖ a`) for non-total 2-uniform tolerances.
- `PaperLib.Order.TwoAntichain`, `PaperLib.Order.top_isTwoUniform_twoAntichain`,
  `PaperLib.Order.not_eq_or_covBy_twoAntichain`, `PaperLib.Order.fin3AdjTolerance`,
  `PaperLib.Order.fin3AdjTolerance_isTwoUniform`: sharpness and non-vacuity witnesses.
-/

public section

namespace PaperLib.Order

/-- A tolerance relation on a partially ordered set `P`: a reflexive, symmetric relation
compatible with binary least upper bounds and greatest lower bounds, together with local chain
and pair bounding axioms when the relation is not total. -/
inductive Tolerance (P : Type*) [PartialOrder P] : Type _
  /-- Build a poset tolerance relation from its underlying binary relation and tolerance axioms. -/
  | mk (rel : P → P → Prop)
      (refl : ∀ x : P, rel x x)
      (symm : ∀ {x y : P}, rel x y → rel y x)
      (lub_compat : ∀ {x y z u w₁ w₂ : P},
        rel x y → rel z u → IsLUB {x, z} w₁ → IsLUB {y, u} w₂ → rel w₁ w₂)
      (glb_compat : ∀ {x y z u w₁ w₂ : P},
        rel x y → rel z u → IsGLB {x, z} w₁ → IsGLB {y, u} w₂ → rel w₁ w₂)
      (chain_bound : (∃ a b : P, ¬ rel a b) → ∀ {x y z : P}, rel x y → rel y z →
        ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧ rel u y ∧ rel y v)
      (pair_bound : (∃ a b : P, ¬ rel a b) → ∀ {x y : P}, rel x y →
        ∃ z u : P, rel z u ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
          ∀ v : P, rel v x → rel v y → rel v z ∧ rel v u) : Tolerance P

namespace Tolerance

section Basic

variable {P : Type*} [PartialOrder P]

/-- Underlying binary relation on `P`. -/
@[expose] def rel : Tolerance P → P → P → Prop
  | .mk r _ _ _ _ _ _ => r

/-- Projection simplification for `Tolerance.rel` on `Tolerance.mk`. -/
@[simp]
theorem rel_mk (r : P → P → Prop) (hrefl hsymm hlub hglb hchain hpair) :
    (Tolerance.mk r hrefl hsymm hlub hglb hchain hpair).rel = r :=
  rfl

/-- Extensionality for poset tolerances: two tolerances are equal iff their relations coincide. -/
@[ext]
theorem ext {T₁ T₂ : Tolerance P} (h : ∀ x y : P, T₁.rel x y ↔ T₂.rel x y) : T₁ = T₂ := by
  cases T₁ with | mk r₁ _ _ _ _ _ _ =>
  cases T₂ with | mk r₂ _ _ _ _ _ _ =>
  have hr : r₁ = r₂ := funext fun x ↦ funext fun y ↦ propext (h x y)
  subst hr
  rfl

/-- Reflexivity of `T.rel`. -/
theorem refl (T : Tolerance P) : ∀ x : P, T.rel x x := by
  cases T; assumption

/-- Symmetry of `T.rel`. -/
theorem symm (T : Tolerance P) : ∀ {x y : P}, T.rel x y → T.rel y x := by
  cases T; assumption

/-- Compatibility of `T.rel` with binary least upper bounds. -/
theorem lub_compat (T : Tolerance P) : ∀ {x y z u w₁ w₂ : P},
    T.rel x y → T.rel z u → IsLUB {x, z} w₁ → IsLUB {y, u} w₂ → T.rel w₁ w₂ := by
  cases T; assumption

/-- Compatibility of `T.rel` with binary greatest lower bounds. -/
theorem glb_compat (T : Tolerance P) : ∀ {x y z u w₁ w₂ : P},
    T.rel x y → T.rel z u → IsGLB {x, z} w₁ → IsGLB {y, u} w₂ → T.rel w₁ w₂ := by
  cases T; assumption

/-- Local bounding condition for three-element chains when `T.rel` is not total. -/
theorem chain_bound (T : Tolerance P) : (∃ a b : P, ¬ T.rel a b) →
    ∀ {x y z : P}, T.rel x y → T.rel y z →
      ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧ T.rel u y ∧ T.rel y v := by
  cases T; assumption

/-- Local bounding condition for related pairs when `T.rel` is not total. -/
theorem pair_bound (T : Tolerance P) : (∃ a b : P, ¬ T.rel a b) → ∀ {x y : P}, T.rel x y →
    ∃ z u : P, T.rel z u ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
      ∀ v : P, T.rel v x → T.rel v y → T.rel v z ∧ T.rel v u := by
  cases T; assumption

/-- Coercion of a `Tolerance P` to its underlying binary relation `P → P → Prop`. -/
instance : CoeFun (Tolerance P) (fun _ ↦ P → P → Prop) :=
  ⟨Tolerance.rel⟩

/-- Evaluation of a coerced `Tolerance` constructed via `Tolerance.mk`. -/
@[simp]
theorem coe_mk (rel : P → P → Prop) (hrefl hsymm hlub hglb hchain hpair) :
    ((⟨rel, hrefl, hsymm, hlub, hglb, hchain, hpair⟩ : Tolerance P) : P → P → Prop) = rel :=
  rfl

/-- Two tolerance relations on `P` are equal iff they relate the same pairs. -/
theorem ext_rel {T₁ T₂ : Tolerance P} (h : ∀ x y : P, T₁ x y ↔ T₂ x y) : T₁ = T₂ := by
  ext x y
  exact h x y

/-- Every element is related to itself by a tolerance relation. -/
@[simp]
theorem rel_self (T : Tolerance P) (x : P) : T x x :=
  T.refl x

/-- Pointwise inclusion partial order on `Tolerance P`. -/
instance : PartialOrder (Tolerance P) where
  le T₁ T₂ := ∀ x y : P, T₁ x y → T₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ x y h := h₂₃ x y (h₁₂ x y h)
  le_antisymm _ _ h₁₂ h₂₁ := ext_rel fun x y ↦ ⟨h₁₂ x y, h₂₁ x y⟩

/-- Definitional characterization of `≤` on `Tolerance P`. -/
theorem le_def {T₁ T₂ : Tolerance P} : T₁ ≤ T₂ ↔ ∀ x y : P, T₁ x y → T₂ x y :=
  Iff.rfl

/-- Bounded order on `Tolerance P`, with equality as `⊥` and the total relation as `⊤`. -/
instance : BoundedOrder (Tolerance P) where
  top := Tolerance.mk (fun _ _ ↦ True) (fun _ ↦ trivial) (fun _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun ⟨_, _, hab⟩ _ _ _ _ _ ↦ False.elim (hab trivial))
    (fun ⟨_, _, hab⟩ _ _ _ ↦ False.elim (hab trivial))
  le_top _ _ _ _ := trivial
  bot := Tolerance.mk Eq (fun _ ↦ rfl) (fun h ↦ h.symm)
    (by
      rintro x y z u w₁ w₂ rfl rfl hw₁ hw₂
      exact hw₁.unique hw₂)
    (by
      rintro x y z u w₁ w₂ rfl rfl hw₁ hw₂
      exact hw₁.unique hw₂)
    (by
      rintro _ x y z rfl rfl
      exact ⟨x, x, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, rfl, rfl⟩)
    (by
      rintro _ x y rfl
      exact ⟨x, x, rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun v hv _ ↦ ⟨hv, hv⟩⟩)
  bot_le T x y h := h ▸ T.refl x

/-- The bottom tolerance relation on `P` is equality. -/
@[simp, grind =]
theorem bot_apply (x y : P) : (⊥ : Tolerance P) x y ↔ x = y :=
  Iff.rfl

/-- The top tolerance relation on `P` relates all pairs. -/
@[simp, grind =]
theorem top_apply (x y : P) : (⊤ : Tolerance P) x y ↔ True :=
  Iff.rfl

/-- A tolerance relation differs from `⊤` iff some pair of elements is unrelated. -/
theorem ne_top_iff_exists_not_rel {T : Tolerance P} :
    T ≠ ⊤ ↔ ∃ a b : P, ¬ T a b := by
  constructor
  · intro hne
    by_contra! h
    exact hne (ext_rel fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x y⟩)
  · rintro ⟨a, b, hab⟩ rfl
    exact hab trivial

private lemma isLUB_pair_dual_iff {x z w : Pᵒᵈ} :
    IsLUB ({x, z} : Set Pᵒᵈ) w ↔
      IsGLB ({OrderDual.ofDual x, OrderDual.ofDual z} : Set P) (OrderDual.ofDual w) := by
  simp only [IsLUB, IsGLB, IsLeast, IsGreatest, upperBounds, lowerBounds,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rfl

private lemma isGLB_pair_dual_iff {x z w : Pᵒᵈ} :
    IsGLB ({x, z} : Set Pᵒᵈ) w ↔
      IsLUB ({OrderDual.ofDual x, OrderDual.ofDual z} : Set P) (OrderDual.ofDual w) := by
  simp only [IsLUB, IsGLB, IsLeast, IsGreatest, upperBounds, lowerBounds,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rfl

/-- The order-dual tolerance relation on `Pᵒᵈ` induced by a tolerance relation on `P`. -/
def dual (T : Tolerance P) : Tolerance Pᵒᵈ :=
  Tolerance.mk (fun x y ↦ T (OrderDual.ofDual x) (OrderDual.ofDual y))
    (fun x ↦ T.refl (OrderDual.ofDual x)) (fun h ↦ T.symm h)
    (fun hxy hzu hw₁ hw₂ ↦ by
      exact T.glb_compat hxy hzu (isLUB_pair_dual_iff.mp hw₁) (isLUB_pair_dual_iff.mp hw₂))
    (fun hxy hzu hw₁ hw₂ ↦ by
      exact T.lub_compat hxy hzu (isGLB_pair_dual_iff.mp hw₁) (isGLB_pair_dual_iff.mp hw₂))
    (by
      rintro ⟨a, b, hab⟩ x y z hxy hyz
      obtain ⟨u, v, hux, huy, huz, hxv, hyv, hzv, hrel_uy, hrel_yv⟩ :=
        T.chain_bound ⟨OrderDual.ofDual a, OrderDual.ofDual b, hab⟩ hxy hyz
      exact ⟨OrderDual.toDual v, OrderDual.toDual u, hxv, hyv, hzv, hux, huy, huz,
        T.symm hrel_yv, T.symm hrel_uy⟩)
    (by
      rintro ⟨a, b, hab⟩ x y hxy
      obtain ⟨z, u, hzu, hzx, hzy, hxu, hyu, hv⟩ :=
        T.pair_bound ⟨OrderDual.ofDual a, OrderDual.ofDual b, hab⟩ hxy
      refine ⟨OrderDual.toDual u, OrderDual.toDual z, T.symm hzu, hxu, hyu, hzx, hzy,
        fun v hvx hvy ↦ ?_⟩
      exact ⟨(hv (OrderDual.ofDual v) hvx hvy).2, (hv (OrderDual.ofDual v) hvx hvy).1⟩)

/-- Evaluation of `T.dual` on `Pᵒᵈ`. -/
@[simp, grind =]
theorem dual_apply (T : Tolerance P) (x y : Pᵒᵈ) :
    T.dual x y ↔ T (OrderDual.ofDual x) (OrderDual.ofDual y) :=
  Iff.rfl

/-- Taking the order-dual of a tolerance relation twice returns the original tolerance. -/
@[simp]
theorem dual_dual (T : Tolerance P) : T.dual.dual = T := by
  rfl

/-- `T.dual` is non-total iff `T` is non-total. -/
theorem dual_ne_top_iff {T : Tolerance P} : T.dual ≠ ⊤ ↔ T ≠ ⊤ := by
  simp only [ne_top_iff_exists_not_rel, dual_apply, OrderDual.exists, OrderDual.ofDual_toDual]

/-- Construction of a poset tolerance relation on a lattice `L` from a reflexive, symmetric
binary relation compatible with binary joins and meets. -/
def ofLattice {L : Type*} [Lattice L] (r : L → L → Prop)
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (hsup : ∀ {x y z u}, r x y → r z u → r (x ⊔ z) (y ⊔ u))
    (hinf : ∀ {x y z u}, r x y → r z u → r (x ⊓ z) (y ⊓ u)) : Tolerance L :=
  Tolerance.mk r hrefl hsymm
    (fun hxy hzu hw₁ hw₂ ↦ by
      rw [hw₁.unique isLUB_pair, hw₂.unique isLUB_pair]
      exact hsup hxy hzu)
    (fun hxy hzu hw₁ hw₂ ↦ by
      rw [hw₁.unique isGLB_pair, hw₂.unique isGLB_pair]
      exact hinf hxy hzu)
    (fun _ x y z hxy hyz ↦ by
      refine ⟨x ⊓ y ⊓ z, x ⊔ y ⊔ z, inf_le_left.trans inf_le_left,
        inf_le_left.trans inf_le_right, inf_le_right, le_sup_left.trans le_sup_left,
        le_sup_right.trans le_sup_left, le_sup_right, ?_, ?_⟩
      · simpa only [inf_idem] using hinf (hinf hxy (hrefl y)) (hsymm hyz)
      · exact hsymm (by simpa only [sup_idem] using hsup (hsup hxy (hrefl y)) (hsymm hyz)))
    (fun _ x y hxy ↦ by
      have h₁ : r (x ⊓ y) x := by simpa only [inf_idem] using hinf (hrefl x) (hsymm hxy)
      have h₂ : r (x ⊓ y) y := by simpa only [inf_idem] using hinf hxy (hrefl y)
      have hzu : r (x ⊓ y) (x ⊔ y) := by simpa only [sup_idem] using hsup h₁ h₂
      refine ⟨x ⊓ y, x ⊔ y, hzu, inf_le_left, inf_le_right, le_sup_left, le_sup_right,
        fun v hvx hvy ↦ ⟨?_, ?_⟩⟩
      · simpa only [inf_idem] using hinf hvx hvy
      · simpa only [sup_idem] using hsup hvx hvy)

/-- Evaluation of `Tolerance.ofLattice`. -/
@[simp, grind =]
theorem ofLattice_apply {L : Type*} [Lattice L] (r : L → L → Prop)
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (hsup : ∀ {x y z u}, r x y → r z u → r (x ⊔ z) (y ⊔ u))
    (hinf : ∀ {x y z u}, r x y → r z u → r (x ⊓ z) (y ⊓ u))
    (x y : L) :
    ofLattice r hrefl hsymm hsup hinf x y ↔ r x y :=
  Iff.rfl

end Basic

/-! ### Tolerance Blocks and Order-Convexity -/

section Blocks

variable {P : Type*} [PartialOrder P]

/-- A block of a tolerance relation `T` on `P` is a maximal subset `B ⊆ P` whose elements are
pairwise `T`-related. -/
def IsBlock (T : Tolerance P) (B : Set P) : Prop :=
  Maximal (fun S : Set P ↦ ∀ x ∈ S, ∀ y ∈ S, T x y) B

/-- Definitional expansion of `Tolerance.IsBlock`. -/
theorem isBlock_def (T : Tolerance P) (B : Set P) :
    T.IsBlock B ↔ Maximal (fun S : Set P ↦ ∀ x ∈ S, ∀ y ∈ S, T x y) B :=
  Iff.rfl

/-- Explicit characterization of `T.IsBlock B` in terms of pairwise relation and subset
maximality. -/
theorem isBlock_iff (T : Tolerance P) (B : Set P) :
    T.IsBlock B ↔
      (∀ x ∈ B, ∀ y ∈ B, T x y) ∧
        ∀ S : Set P, (∀ x ∈ S, ∀ y ∈ S, T x y) → B ⊆ S → S = B := by
  rw [isBlock_def, maximal_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun S hS hBS ↦ (h2 hS hBS).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun S hS hBS ↦ (h2 S hS hBS).symm⟩⟩

/-- Any two elements of a tolerance block are related by `T`. -/
theorem IsBlock.rel {T : Tolerance P} {B : Set P} (hB : T.IsBlock B)
    {x y : P} (hx : x ∈ B) (hy : y ∈ B) : T x y :=
  hB.prop x hx y hy

/-- A tolerance block coincides with any pairwise `T`-related superset. -/
theorem IsBlock.eq_of_subset {T : Tolerance P} {B S : Set P} (hB : T.IsBlock B)
    (hS : ∀ x ∈ S, ∀ y ∈ S, T x y) (hBS : B ⊆ S) : B = S :=
  Maximal.eq_of_subset hB hS hBS

/-- Preimage under `OrderDual.ofDual` of a block of `T` is a block of `T.dual`. -/
theorem IsBlock.dual {T : Tolerance P} {B : Set P} (hB : T.IsBlock B) :
    T.dual.IsBlock (OrderDual.ofDual ⁻¹' B) := by
  refine ⟨fun _ hx _ hy ↦ hB.rel hx hy, fun S hS hBS x hx ↦ ?_⟩
  have hS' : ∀ a ∈ OrderDual.toDual ⁻¹' S, ∀ b ∈ OrderDual.toDual ⁻¹' S, T a b :=
    fun a ha b hb ↦ hS (OrderDual.toDual a) ha (OrderDual.toDual b) hb
  have hBS' : B ⊆ OrderDual.toDual ⁻¹' S := fun _ ha ↦ hBS ha
  have heq : B = OrderDual.toDual ⁻¹' S := hB.eq_of_subset hS' hBS'
  exact (Set.ext_iff.mp heq (OrderDual.ofDual x)).mpr hx

/-- Every pairwise `T`-related subset of `P` is contained in a tolerance block of `T`. -/
theorem exists_isBlock_superset (T : Tolerance P) {A : Set P}
    (hA : ∀ x ∈ A, ∀ y ∈ A, T x y) :
    ∃ B : Set P, T.IsBlock B ∧ A ⊆ B := by
  obtain ⟨B, hAB, hB⟩ :=
    zorn_subset_nonempty {S : Set P | ∀ x ∈ S, ∀ y ∈ S, T x y} (fun c hcS hc_chain _ ↦ by
      refine ⟨⋃₀ c, fun x ⟨S₁, hS₁, hx⟩ y ⟨S₂, hS₂, hy⟩ ↦ ?_,
        fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
      rcases hc_chain.total hS₁ hS₂ with hsub | hsub
      · exact hcS hS₂ x (hsub hx) y hy
      · exact hcS hS₁ x hx y (hsub hy)) A hA
  exact ⟨B, hB, hAB⟩

/-- Every element of `P` belongs to at least one tolerance block of `T`. -/
theorem exists_isBlock_mem (T : Tolerance P) (a : P) :
    ∃ B : Set P, T.IsBlock B ∧ a ∈ B := by
  obtain ⟨B, hB, haB⟩ := T.exists_isBlock_superset (A := {a}) (by
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    exact T.refl a)
  exact ⟨B, hB, haB (Set.mem_singleton a)⟩

/-- Two elements of `P` are related by `T` iff they belong to a common tolerance block. -/
theorem rel_iff_exists_isBlock (T : Tolerance P) {a b : P} :
    T a b ↔ ∃ B : Set P, T.IsBlock B ∧ a ∈ B ∧ b ∈ B := by
  constructor
  · intro hab
    obtain ⟨B, hB, hsub⟩ := T.exists_isBlock_superset (A := {a, b}) (by
      intro x hx y hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact T.refl _
      · exact hab
      · exact T.symm hab
      · exact T.refl _)
    exact ⟨B, hB, hsub (Set.mem_insert a _), hsub (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩
  · rintro ⟨B, hB, ha, hb⟩
    exact hB.rel ha hb

private lemma isGLB_pair_of_le {a b : P} (hab : a ≤ b) : IsGLB {a, b} a := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ hc (Set.mem_insert a _)⟩
  rcases hx with rfl | rfl
  · exact le_rfl
  · exact hab

private lemma isGLB_pair_of_ge {a b : P} (hba : b ≤ a) : IsGLB {a, b} b := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ hc (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩
  rcases hx with rfl | rfl
  · exact hba
  · exact le_rfl

private lemma isLUB_pair_of_ge {a b : P} (hba : b ≤ a) : IsLUB {a, b} a := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ hc (Set.mem_insert a _)⟩
  rcases hx with rfl | rfl
  · exact le_rfl
  · exact hba

private lemma isLUB_pair_of_le {a b : P} (hab : a ≤ b) : IsLUB {a, b} b := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ hc (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩
  rcases hx with rfl | rfl
  · exact hab
  · exact le_rfl

/-- Every block of a tolerance relation on a poset `P` is order-convex (`Set.OrdConnected`). -/
theorem IsBlock.ordConnected (T : Tolerance P) {B : Set P} (hB : T.IsBlock B) :
    B.OrdConnected := by
  rw [Set.ordConnected_iff]
  intro x hx y hy _ z ⟨hxz, hzy⟩
  have hwz : ∀ w ∈ B, T w z := by
    intro w hw
    by_cases hT : T = ⊤
    · rw [hT]
      trivial
    · obtain ⟨a, b, hab⟩ := (ne_top_iff_exists_not_rel (T := T)).mp hT
      obtain ⟨c, d, _, hcw, hcx, _, _, hv⟩ := T.pair_bound ⟨a, b, hab⟩ (hB.rel hw hx)
      have hwc : T w c := (hv w (T.refl w) (hB.rel hw hx)).1
      have hcy : T c y := T.symm (hv y (hB.rel hy hw) (hB.rel hy hx)).1
      have hcz_le : c ≤ z := hcx.trans hxz
      have hcz : T c z :=
        T.glb_compat hcy (T.refl z) (isGLB_pair_of_le hcz_le) (isGLB_pair_of_ge hzy)
      exact T.lub_compat hwc hcz (isLUB_pair_of_ge hcw) (isLUB_pair_of_le hcz_le)
  have hrel_insert : ∀ w ∈ insert z B, ∀ u ∈ insert z B, T w u := by
    intro w hw u hu
    rcases hw with hw_eq | hw <;> rcases hu with hu_eq | hu
    · rw [hw_eq, hu_eq]
      exact T.refl z
    · rw [hw_eq]
      exact T.symm (hwz u hu)
    · rw [hu_eq]
      exact hwz w hw
    · exact hB.rel hw hu
  have heq : B = insert z B := hB.eq_of_subset hrel_insert (Set.subset_insert z B)
  exact heq ▸ Set.mem_insert z B

end Blocks

/-! ### 2-Uniform Tolerances and Covering Dichotomy -/

section TwoUniform

variable {P : Type*} [PartialOrder P]

/-- A tolerance relation `T` is 2-uniform when every block of `T` has cardinality `2`. -/
def IsTwoUniform (T : Tolerance P) : Prop :=
  ∀ B : Set P, T.IsBlock B → B.ncard = 2

/-- Definitional expansion of `Tolerance.IsTwoUniform`. -/
theorem isTwoUniform_def (T : Tolerance P) :
    T.IsTwoUniform ↔ ∀ B : Set P, T.IsBlock B → B.ncard = 2 :=
  Iff.rfl

/-- `T` is 2-uniform iff every block of `T` is an unordered pair `{x, y}` with `x ≠ y`. -/
theorem isTwoUniform_iff_exists_pair {T : Tolerance P} :
    T.IsTwoUniform ↔ ∀ B : Set P, T.IsBlock B → ∃ x y : P, x ≠ y ∧ B = {x, y} := by
  simp only [isTwoUniform_def, Set.ncard_eq_two]

/-- The order-dual of a 2-uniform tolerance relation is 2-uniform. -/
theorem IsTwoUniform.dual {T : Tolerance P} (hT : T.IsTwoUniform) : T.dual.IsTwoUniform := by
  intro B hB
  have hB' : T.IsBlock (OrderDual.ofDual ⁻¹' B) := hB.dual
  have hcard := hT (OrderDual.ofDual ⁻¹' B) hB'
  have himg : (OrderDual.ofDual ⁻¹' B : Set P) = OrderDual.toDual '' B := by
    ext x
    exact ⟨fun hx ↦ ⟨OrderDual.ofDual x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [← Set.ncard_image_of_injective B OrderDual.toDual.injective, ← himg]
  exact hcard

private theorem top_isBlock_univ : (⊤ : Tolerance P).IsBlock Set.univ :=
  ⟨fun _ _ _ _ ↦ trivial, fun S _ _ ↦ Set.subset_univ S⟩

/-- A 2-uniform tolerance on a poset whose cardinality is not `2` cannot be the total
tolerance `⊤`. -/
theorem IsTwoUniform.ne_top_of_card_ne_two {T : Tolerance P} (hT : T.IsTwoUniform)
    (hcard : Nat.card P ≠ 2) : T ≠ ⊤ := by
  rintro rfl
  have h2 := hT Set.univ top_isBlock_univ
  rw [Set.ncard_univ] at h2
  exact hcard h2

/-- A 2-uniform tolerance on a poset containing three pairwise distinct elements cannot be `⊤`. -/
theorem IsTwoUniform.ne_top_of_three_distinct {T : Tolerance P} (hT : T.IsTwoUniform)
    {x y z : P} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : T ≠ ⊤ := by
  rintro rfl
  obtain ⟨a, b, _, huniv⟩ := (isTwoUniform_iff_exists_pair.mp hT) Set.univ top_isBlock_univ
  have hx : x ∈ ({a, b} : Set P) := huniv ▸ Set.mem_univ x
  have hy : y ∈ ({a, b} : Set P) := huniv ▸ Set.mem_univ y
  have hz : z ∈ ({a, b} : Set P) := huniv ▸ Set.mem_univ z
  rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact hxy hy.symm
  · exact hxy hy.symm
  · exact hxz hz.symm
  · exact hyz (hy.trans hz.symm)
  · exact hyz (hy.trans hz.symm)
  · exact hxz hz.symm
  · exact hxy hy.symm
  · exact hxy hy.symm

/-- Every element in a poset with a 2-uniform tolerance has a distinct `T`-related partner. -/
theorem IsTwoUniform.exists_partner {T : Tolerance P} (hT : T.IsTwoUniform) (a : P) :
    ∃ b : P, b ≠ a ∧ T a b := by
  obtain ⟨B, hB, haB⟩ := T.exists_isBlock_mem a
  obtain ⟨x, y, hxy, rfl⟩ := isTwoUniform_iff_exists_pair.mp hT B hB
  rcases haB with hax | hay
  · subst hax
    exact ⟨y, hxy.symm,
      hB.rel (Set.mem_insert a _) (Set.mem_insert_of_mem a (Set.mem_singleton y))⟩
  · subst hay
    exact ⟨x, hxy,
      hB.rel (Set.mem_insert_of_mem x (Set.mem_singleton a)) (Set.mem_insert x _)⟩

/-- `a` is a `T`-lower neighbor of `b` when `a ⋖ b` and `T a b`. -/
def IsLowerNeighbor (T : Tolerance P) (a b : P) : Prop :=
  a ⋖ b ∧ T a b

/-- `b` is a `T`-upper neighbor of `a` when `a ⋖ b` and `T a b`. -/
def IsUpperNeighbor (T : Tolerance P) (b a : P) : Prop :=
  a ⋖ b ∧ T a b

/-- Characterization of `Tolerance.IsLowerNeighbor`. -/
@[simp]
theorem isLowerNeighbor_iff (T : Tolerance P) (a b : P) :
    T.IsLowerNeighbor a b ↔ a ⋖ b ∧ T a b :=
  Iff.rfl

/-- Characterization of `Tolerance.IsUpperNeighbor`. -/
@[simp]
theorem isUpperNeighbor_iff (T : Tolerance P) (b a : P) :
    T.IsUpperNeighbor b a ↔ a ⋖ b ∧ T a b :=
  Iff.rfl

/-- `b` is a `T`-upper neighbor of `a` iff `a` is a `T`-lower neighbor of `b`. -/
theorem isUpperNeighbor_iff_isLowerNeighbor (T : Tolerance P) (b a : P) :
    T.IsUpperNeighbor b a ↔ T.IsLowerNeighbor a b :=
  Iff.rfl

/-- Lower neighbors of `T.dual` correspond to upper neighbors of `T`. -/
@[simp high]
theorem dual_isLowerNeighbor_iff (T : Tolerance P) (a b : Pᵒᵈ) :
    T.dual.IsLowerNeighbor a b ↔
      T.IsUpperNeighbor (OrderDual.ofDual a) (OrderDual.ofDual b) := by
  simp only [isLowerNeighbor_iff, isUpperNeighbor_iff, dual_apply]
  rw [← ofDual_covBy_ofDual_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ T.symm h, fun h ↦ T.symm h⟩

/-- Upper neighbors of `T.dual` correspond to lower neighbors of `T`. -/
@[simp high]
theorem dual_isUpperNeighbor_iff (T : Tolerance P) (b a : Pᵒᵈ) :
    T.dual.IsUpperNeighbor b a ↔
      T.IsLowerNeighbor (OrderDual.ofDual b) (OrderDual.ofDual a) := by
  simp only [isUpperNeighbor_iff, isLowerNeighbor_iff, dual_apply]
  rw [← ofDual_covBy_ofDual_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ T.symm h, fun h ↦ T.symm h⟩

/-- In a 2-uniform tolerance, every element has at most one `T`-lower neighbor. -/
theorem IsTwoUniform.lowerNeighbor_unique {T : Tolerance P} (hT : T.IsTwoUniform)
    {a c d : P} (hc : T.IsLowerNeighbor c a) (hd : T.IsLowerNeighbor d a) : c = d := by
  by_contra hcd
  have hne : T ≠ ⊤ := hT.ne_top_of_three_distinct hcd hd.1.ne hc.1.ne
  obtain ⟨x, y, hxy⟩ := (ne_top_iff_exists_not_rel (T := T)).mp hne
  obtain ⟨u, _, huc, _, hud, _, _, _, hua, _⟩ :=
    T.chain_bound ⟨x, y, hxy⟩ hc.2 (T.symm hd.2)
  obtain ⟨B, hB, huB, haB⟩ := T.rel_iff_exists_isBlock.mp hua
  have hcB : c ∈ B := hB.ordConnected.out huB haB ⟨huc, hc.1.le⟩
  have hdB : d ∈ B := hB.ordConnected.out huB haB ⟨hud, hd.1.le⟩
  obtain ⟨p, q, _, rfl⟩ := isTwoUniform_iff_exists_pair.mp hT B hB
  rcases haB with hap | haq <;> rcases hcB with hcp | hcq <;> rcases hdB with hdp | hdq
  · exact hc.1.ne (hcp.trans hap.symm)
  · exact hc.1.ne (hcp.trans hap.symm)
  · exact hd.1.ne (hdp.trans hap.symm)
  · exact hcd (hcq.trans hdq.symm)
  · exact hcd (hcp.trans hdp.symm)
  · exact hd.1.ne (hdq.trans haq.symm)
  · exact hc.1.ne (hcq.trans haq.symm)
  · exact hc.1.ne (hcq.trans haq.symm)

/-- In a 2-uniform tolerance, every element has at most one `T`-upper neighbor. -/
theorem IsTwoUniform.upperNeighbor_unique {T : Tolerance P} (hT : T.IsTwoUniform)
    {a c d : P} (hc : T.IsUpperNeighbor c a) (hd : T.IsUpperNeighbor d a) : c = d := by
  have hc' : T.dual.IsLowerNeighbor (OrderDual.toDual c) (OrderDual.toDual a) :=
    (dual_isLowerNeighbor_iff T (OrderDual.toDual c) (OrderDual.toDual a)).mpr hc
  have hd' : T.dual.IsLowerNeighbor (OrderDual.toDual d) (OrderDual.toDual a) :=
    (dual_isLowerNeighbor_iff T (OrderDual.toDual d) (OrderDual.toDual a)).mpr hd
  exact OrderDual.toDual.injective (hT.dual.lowerNeighbor_unique hc' hd')

/-- Covering dichotomy for non-total 2-uniform tolerances: any two related elements are either
equal or one covers the other. -/
theorem IsTwoUniform.eq_or_covBy_of_ne_top {T : Tolerance P} (hT : T.IsTwoUniform)
    (hne : T ≠ ⊤) {a b : P} (hab : T a b) : a = b ∨ a ⋖ b ∨ b ⋖ a := by
  by_cases hab_eq : a = b
  · exact Or.inl hab_eq
  obtain ⟨B, hB, haB, hbB⟩ := T.rel_iff_exists_isBlock.mp hab
  obtain ⟨x, y, _, rfl⟩ := isTwoUniform_iff_exists_pair.mp hT B hB
  have hB_eq : ({x, y} : Set P) = {a, b} := by
    rcases haB with hax | hay <;> rcases hbB with hbx | hby
    · exact False.elim (hab_eq (hax.trans hbx.symm))
    · rw [← hax, ← hby]
    · rw [← hay, ← hbx, Set.pair_comm]
    · exact False.elim (hab_eq (hay.trans hby.symm))
  rw [hB_eq] at hB
  have hab_comp : a ≤ b ∨ b ≤ a := by
    obtain ⟨p, q, hpq⟩ := (ne_top_iff_exists_not_rel (T := T)).mp hne
    obtain ⟨z, u, _, hza, hzb, _, _, hv⟩ := T.pair_bound ⟨p, q, hpq⟩ hab
    have haz : T a z := (hv a (T.refl a) hab).1
    have hbz : T b z := (hv b (T.symm hab) (T.refl b)).1
    have hrel3 : ∀ w₁ ∈ ({a, b, z} : Set P), ∀ w₂ ∈ ({a, b, z} : Set P), T w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h2 | h2 | h2
      all_goals rw [h2]
      · exact T.refl _
      · exact hab
      · exact haz
      · exact T.symm hab
      · exact T.refl _
      · exact hbz
      · exact T.symm haz
      · exact T.symm hbz
      · exact T.refl _
    have hsub : ({a, b} : Set P) ⊆ {a, b, z} := by
      intro w hw
      rcases hw with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem a (Set.mem_insert _ _)
    have heq3 : ({a, b} : Set P) = {a, b, z} := hB.eq_of_subset hrel3 hsub
    have hz_mem : z ∈ ({a, b} : Set P) :=
      heq3 ▸ Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton z))
    rcases hz_mem with rfl | rfl
    · exact Or.inl hzb
    · exact Or.inr hza
  rcases hab_comp with hle | hle
  · refine Or.inr (Or.inl ⟨lt_of_le_of_ne hle hab_eq, fun c hac hcb ↦ ?_⟩)
    have hcB := hB.ordConnected.out (Set.mem_insert a _)
      (Set.mem_insert_of_mem a (Set.mem_singleton b)) ⟨hac.le, hcb.le⟩
    rcases hcB with rfl | rfl
    · exact hac.ne' rfl
    · exact hcb.ne rfl
  · refine Or.inr (Or.inr ⟨lt_of_le_of_ne hle (Ne.symm hab_eq), fun c hbc hca ↦ ?_⟩)
    have hcB := hB.ordConnected.out (Set.mem_insert_of_mem a (Set.mem_singleton b))
      (Set.mem_insert a _) ⟨hbc.le, hca.le⟩
    rcases hcB with rfl | rfl
    · exact hca.ne rfl
    · exact hbc.ne' rfl

/-- Covering dichotomy for 2-uniform tolerances on any poset whose cardinality is not `2`. -/
theorem IsTwoUniform.eq_or_covBy_of_card_ne_two {T : Tolerance P} (hT : T.IsTwoUniform)
    (hcard : Nat.card P ≠ 2) {a b : P} (hab : T a b) : a = b ∨ a ⋖ b ∨ b ⋖ a :=
  hT.eq_or_covBy_of_ne_top (hT.ne_top_of_card_ne_two hcard) hab

/-- In a non-total 2-uniform tolerance, every element has a `T`-lower neighbor or a `T`-upper
neighbor. -/
theorem IsTwoUniform.exists_lower_or_upper_neighbor {T : Tolerance P} (hT : T.IsTwoUniform)
    (hne : T ≠ ⊤) (a : P) :
    (∃ c : P, T.IsLowerNeighbor c a) ∨ (∃ d : P, T.IsUpperNeighbor d a) := by
  obtain ⟨b, hba, hab⟩ := hT.exists_partner a
  rcases hT.eq_or_covBy_of_ne_top hne hab with rfl | hcov | hcov
  · exact False.elim (hba rfl)
  · exact Or.inr ⟨b, hcov, hab⟩
  · exact Or.inl ⟨b, hcov, T.symm hab⟩

end TwoUniform

end Tolerance

/-! ### Concrete Witnesses -/

section Witnesses

/-- The two-element antichain on `Fin 2` (`x ≤ y ↔ x = y`), witnessing sharpness of `T ≠ ⊤`
in `Tolerance.IsTwoUniform.eq_or_covBy_of_ne_top`. -/
structure TwoAntichain where
  /-- Underlying index in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

/-- Discrete partial order (`x ≤ y ↔ x = y`) on `PaperLib.Order.TwoAntichain`. -/
instance : PartialOrder TwoAntichain where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩
  le_antisymm _ _ h _ := h

/-- The total tolerance `⊤` on `PaperLib.Order.TwoAntichain` is 2-uniform. -/
theorem top_isTwoUniform_twoAntichain : (⊤ : Tolerance TwoAntichain).IsTwoUniform := by
  intro B hB
  have huniv : B = Set.univ :=
    hB.eq_of_subset (fun _ _ _ _ ↦ trivial) (Set.subset_univ B)
  have hpair : (Set.univ : Set TwoAntichain) = {⟨0⟩, ⟨1⟩} := by
    ext ⟨x⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, TwoAntichain.mk.injEq,
      true_iff]
    omega
  rw [huniv, hpair, Set.ncard_pair (by decide)]

/-- The two distinct elements of `PaperLib.Order.TwoAntichain` are neither equal nor in a covering
relation, showing that `T ≠ ⊤` cannot be dropped from `IsTwoUniform.eq_or_covBy_of_ne_top`. -/
theorem not_eq_or_covBy_twoAntichain :
    ¬ ((⟨0⟩ : TwoAntichain) = ⟨1⟩ ∨ (⟨0⟩ : TwoAntichain) ⋖ ⟨1⟩ ∨ (⟨1⟩ : TwoAntichain) ⋖ ⟨0⟩) := by
  rintro (h | h | h)
  · exact absurd h (by decide)
  · exact h.lt
  · exact h.lt

/-- A nontrivial 2-uniform tolerance `{0, 1}² ∪ {1, 2}²` on the three-element chain `Fin 3`. -/
def fin3AdjTolerance : Tolerance (Fin 3) :=
  Tolerance.ofLattice (fun x y : Fin 3 ↦ (x ≤ 1 ∧ y ≤ 1) ∨ (1 ≤ x ∧ 1 ≤ y))
    (fun x ↦ by
      rcases le_total x 1 with hx | hx
      · exact Or.inl ⟨hx, hx⟩
      · exact Or.inr ⟨hx, hx⟩)
    (fun h ↦ by
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨hy, hx⟩
      · exact Or.inr ⟨hy, hx⟩)
    (fun h₁ h₂ ↦ by
      rcases h₁ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h₂ with ⟨hz, hu⟩ | ⟨hz, hu⟩
      · exact Or.inl ⟨sup_le hx hz, sup_le hy hu⟩
      · exact Or.inr ⟨hz.trans le_sup_right, hu.trans le_sup_right⟩
      · exact Or.inr ⟨hx.trans le_sup_left, hy.trans le_sup_left⟩
      · exact Or.inr ⟨hx.trans le_sup_left, hy.trans le_sup_left⟩)
    (fun h₁ h₂ ↦ by
      rcases h₁ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h₂ with ⟨hz, hu⟩ | ⟨hz, hu⟩
      · exact Or.inl ⟨inf_le_left.trans hx, inf_le_left.trans hy⟩
      · exact Or.inl ⟨inf_le_left.trans hx, inf_le_left.trans hy⟩
      · exact Or.inl ⟨inf_le_right.trans hz, inf_le_right.trans hu⟩
      · exact Or.inr ⟨le_inf hx hz, le_inf hy hu⟩)

/-- Evaluation of `PaperLib.Order.fin3AdjTolerance`. -/
@[simp, grind =]
theorem fin3AdjTolerance_apply (x y : Fin 3) :
    fin3AdjTolerance x y ↔ (x ≤ 1 ∧ y ≤ 1) ∨ (1 ≤ x ∧ 1 ≤ y) :=
  Iff.rfl

/-- `PaperLib.Order.fin3AdjTolerance` is strictly above `⊥` (it relates `0` and `1`). -/
theorem fin3AdjTolerance_ne_bot : fin3AdjTolerance ≠ ⊥ := by
  intro h
  have h01 : fin3AdjTolerance 0 1 := by simp
  rw [h, Tolerance.bot_apply] at h01
  exact absurd h01 (by decide)

/-- `PaperLib.Order.fin3AdjTolerance` is strictly below `⊤` (it does not relate `0` and `2`). -/
theorem fin3AdjTolerance_ne_top : fin3AdjTolerance ≠ ⊤ := by
  rw [Tolerance.ne_top_iff_exists_not_rel]
  exact ⟨0, 2, by simp⟩

/-- `PaperLib.Order.fin3AdjTolerance` is 2-uniform, with blocks `{0, 1}` and `{1, 2}`. -/
theorem fin3AdjTolerance_isTwoUniform : fin3AdjTolerance.IsTwoUniform := by
  intro B hB
  by_cases h0 : (0 : Fin 3) ∈ B
  · have hsub : B ⊆ ({0, 1} : Set (Fin 3)) := by
      intro x hx
      have h0x := hB.rel h0 hx
      simp only [fin3AdjTolerance_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at h0x ⊢
      omega
    have hrel01 : ∀ x ∈ ({0, 1} : Set (Fin 3)), ∀ y ∈ ({0, 1} : Set (Fin 3)),
        fin3AdjTolerance x y := by
      intro x hx y hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    have heq : B = {0, 1} := hB.eq_of_subset hrel01 hsub
    rw [heq, Set.ncard_pair (by decide)]
  · have hsub : B ⊆ ({1, 2} : Set (Fin 3)) := by
      intro x hx
      have hne0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hrel12 : ∀ x ∈ ({1, 2} : Set (Fin 3)), ∀ y ∈ ({1, 2} : Set (Fin 3)),
        fin3AdjTolerance x y := by
      intro x hx y hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    have heq : B = {1, 2} := hB.eq_of_subset hrel12 hsub
    rw [heq, Set.ncard_pair (by decide)]

end Witnesses

end PaperLib.Order
