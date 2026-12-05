module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Defs

import Mathlib.Tactic.Linarith

/-!
# Donner Sup-Completion: Sup-Closure, Order, Monoid, and Scaling API

The Donner sup-closure `VectorLattice.supClosure` and sup-completion
`VectorLattice.SupCompletion E` of a lattice / vector lattice `E`:

1. **Sup-closure (`VectorLattice.supClosure`)**: closure, downward closure, idempotence, join
   closure, addition, and positive scaling.
2. **Sup-completion (`VectorLattice.SupCompletion`)**: nonempty sup-closed sets under inclusion,
   conditionally complete lattice with `⊤`, ordered monoid, `SupCompletion.of : E ↪o ...`,
   units characterize `Set.range SupCompletion.of`, and `ℝ≥0`-module scaling.

## Main declarations

- `VectorLattice.supClosure`, `VectorLattice.mem_supClosure_iff_isLUB`,
  `VectorLattice.supClosure_idem`, `VectorLattice.supClosure_image2_add_left`,
  `VectorLattice.supClosure_image_smul_of_pos`
- `VectorLattice.SupCompletion`, `VectorLattice.SupCompletion.of`,
  `VectorLattice.SupCompletion.instConditionallyCompleteLattice`,
  `VectorLattice.SupCompletion.instIsOrderedAddMonoid`,
  `VectorLattice.SupCompletion.isUnit_iff_mem_range_of`,
  `VectorLattice.SupCompletion.instModuleNNReal`
-/

public section

open scoped NNReal

namespace VectorLattice

universe u

/-! ### Section 1: Sup-Closure in Vector Lattices -/

section SupClosure
section LatticeOnly
variable {E : Type*} [Lattice E]

/-- Sup-closure of `S : Set E`: elements `y` below every upper bound of `{y ⊓ s | s ∈ S}`. -/
def supClosure (S : Set E) : Set E := {y : E | ∀ u : E, (∀ s ∈ S, y ⊓ s ≤ u) → y ≤ u}

/-- Definitional unfolding of `VectorLattice.supClosure`. -/
theorem supClosure_def (S : Set E) :
    supClosure S = {y : E | ∀ u : E, (∀ s ∈ S, y ⊓ s ≤ u) → y ≤ u} := (rfl)

/-- Membership characterization of `VectorLattice.supClosure`. -/
@[simp, grind =] theorem mem_supClosure_iff {S : Set E} {y : E} :
    y ∈ supClosure S ↔ ∀ u : E, (∀ s ∈ S, y ⊓ s ≤ u) → y ≤ u := (Iff.rfl)

/-- `y ∈ supClosure S` iff `y` is the least upper bound of `{y ⊓ s | s ∈ S}`. -/
theorem mem_supClosure_iff_isLUB {S : Set E} {y : E} :
    y ∈ supClosure S ↔ IsLUB ((y ⊓ ·) '' S) y :=
  ⟨fun hy ↦ ⟨by rintro _ ⟨s, _, rfl⟩; exact inf_le_left,
      fun u hu ↦ hy u fun s hs ↦ hu ⟨s, hs, rfl⟩⟩,
    fun h u hu ↦ h.2 (by rintro _ ⟨s, hs, rfl⟩; exact hu s hs)⟩

/-- Every set is contained in its sup-closure. -/
theorem subset_supClosure (S : Set E) : S ⊆ supClosure S := fun y hy _ hu ↦ inf_idem y ▸ hu y hy

/-- `supClosure` is monotone under set inclusion. -/
theorem supClosure_mono {S T : Set E} (hST : S ⊆ T) : supClosure S ⊆ supClosure T :=
  fun _ hy u hu ↦ hy u fun s hs ↦ hu s (hST hs)

/-- `supClosure S` is closed under binary suprema. -/
theorem supClosure_sup_mem {S : Set E} {a b : E} (ha : a ∈ supClosure S)
    (hb : b ∈ supClosure S) : a ⊔ b ∈ supClosure S := fun u hu ↦
  sup_le (ha u fun s hs ↦ (inf_le_inf_right s le_sup_left).trans (hu s hs))
    (hb u fun s hs ↦ (inf_le_inf_right s le_sup_right).trans (hu s hs))

/-- `supClosure S` is closed under arbitrary existing least upper bounds. -/
theorem supClosure_lub_mem {S A : Set E} {x : E} (hA : A ⊆ supClosure S)
    (hx : IsLUB A x) : x ∈ supClosure S := fun u hu ↦
  hx.2 fun _ ha ↦ hA ha u fun s hs ↦ (inf_le_inf_right s (hx.1 ha)).trans (hu s hs)

/-- Downward rays `Set.Iic x` are sup-closed. -/
@[simp] theorem supClosure_Iic (x : E) : supClosure (Set.Iic x) = Set.Iic x :=
  Set.Subset.antisymm (fun _ hy ↦ hy x fun _ hs ↦ inf_le_right.trans hs) (subset_supClosure _)

/-- The whole space `Set.univ` is sup-closed. -/
@[simp] theorem supClosure_univ : supClosure (Set.univ : Set E) = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) (subset_supClosure _)

end LatticeOnly

section LatticeGroup
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Sup-closures are downward closed in any lattice-ordered abelian group. -/
theorem mem_supClosure_of_le {S : Set E} {y z : E} (hyz : y ≤ z) (hz : z ∈ supClosure S) :
    y ∈ supClosure S := fun u hu ↦ by
  have hzu : z ≤ u + (z - y) := hz (u + (z - y)) fun s hs ↦ by
    have h1 : z ⊓ s ≤ z ⊓ (s + (z - y)) :=
      inf_le_inf_left z (le_add_of_nonneg_right (sub_nonneg.mpr hyz))
    have hm := ((OrderIso.addRight (z - y)).map_inf y s).symm
    simp only [OrderIso.addRight_apply, add_sub_cancel] at hm
    exact h1.trans (hm.le.trans (add_le_add (hu s hs) le_rfl))
  exact (add_le_add_iff_right (z - y)).mp (by rwa [add_sub_cancel])

/-- `supClosure` is idempotent in any lattice-ordered abelian group. -/
@[simp] theorem supClosure_idem (S : Set E) : supClosure (supClosure S) = supClosure S :=
  Set.Subset.antisymm (fun _ hy u hu ↦ hy u fun _ ht ↦
    mem_supClosure_of_le inf_le_right ht u fun s hs ↦
      (inf_le_inf_right s inf_le_left).trans (hu s hs)) (subset_supClosure _)

/-- `supClosure` commutes with left image addition on subsets. -/
theorem supClosure_image2_add_left (A B : Set E) :
    supClosure (Set.image2 (· + ·) (supClosure A) B) = supClosure (Set.image2 (· + ·) A B) := by
  refine Set.Subset.antisymm ?_ (supClosure_mono (Set.image2_subset_right (subset_supClosure A)))
  rw [← supClosure_idem (Set.image2 (· + ·) A B)]
  refine supClosure_mono ?_; rintro _ ⟨a, ha, b, hb, rfl⟩ u hu
  have hle : a ≤ u + -b := ha (u + -b) fun a' ha' ↦ by
    have h1 : (a ⊓ a') + b = (a + b) ⊓ (a' + b) := (OrderIso.addRight b).map_inf a a'
    simpa [add_neg_cancel_right] using
      add_le_add (h1.le.trans (hu (a' + b) ⟨a', ha', b, hb, rfl⟩)) (le_refl (-b))
  simpa [neg_add_cancel_right] using add_le_add hle (le_refl b)

/-- `supClosure` commutes with right image addition on subsets. -/
theorem supClosure_image2_add_right (A B : Set E) :
    supClosure (Set.image2 (· + ·) A (supClosure B)) = supClosure (Set.image2 (· + ·) A B) := by
  have h1 : Set.image2 (· + ·) A (supClosure B) = Set.image2 (· + ·) (supClosure B) A :=
    Set.image2_comm add_comm
  have h2 : Set.image2 (· + ·) A B = Set.image2 (· + ·) B A := Set.image2_comm add_comm
  rw [h1, h2, supClosure_image2_add_left]

end LatticeGroup

section RealScaling
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] [PosSMulMono ℝ E]

/-- Positive real scaling commutes with `supClosure`. -/
theorem supClosure_image_smul_of_pos {r : ℝ} (hr : 0 < r) (S : Set E) :
    supClosure ((r • ·) '' S) = (r • ·) '' supClosure S := by
  let e : E ≃o E := OrderIso.smulRight hr; ext z
  refine ⟨fun hz ↦ ⟨e.symm z, fun u hu ↦ ?_, e.apply_symm_apply z⟩, ?_⟩
  · rw [← e.le_iff_le, e.apply_symm_apply]; refine hz (e u) ?_
    rintro _ ⟨s, hs, rfl⟩; change z ⊓ e s ≤ e u
    rw [← e.apply_symm_apply z, ← e.map_inf, e.le_iff_le]; exact hu s hs
  · rintro ⟨y, hy, hyz⟩ u hu
    have hyz' : e y = z := by simpa [e] using hyz
    have hle : y ≤ e.symm u := hy (e.symm u) fun s hs ↦ by
      rw [← e.le_iff_le, e.apply_symm_apply, e.map_inf, hyz']; exact hu (e s) ⟨s, hs, rfl⟩
    exact hyz' ▸ (e.le_iff_le.mpr hle).trans_eq (e.apply_symm_apply u)

end RealScaling
end SupClosure

/-! ### Section 2: Donner Sup-Completion `SupCompletion E` -/

section SupCompletionDef

/-- Donner sup-completion of a lattice `E`: nonempty sup-closed subsets ordered by inclusion. -/
@[ext] structure SupCompletion (E : Type u) [Lattice E] where
  /-- Underlying nonempty sup-closed subset of `E`. -/
  carrier : Set E
  /-- Nonemptiness of `carrier`. -/
  nonempty : carrier.Nonempty
  /-- Sup-closure invariance of `carrier`. -/
  closed : supClosure carrier = carrier

section BasicOrder
variable {E : Type u} [Lattice E]

/-- Partial order on `SupCompletion E` given by carrier inclusion. -/
instance instPartialOrderSupCompletion : PartialOrder (SupCompletion E) where
  le x y := x.carrier ⊆ y.carrier; le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ hxy hyx := SupCompletion.ext (Set.Subset.antisymm hxy hyx)

/-- Greatest element `⊤` of `SupCompletion E` with carrier `Set.univ`. -/
instance instTopSupCompletion [Nonempty E] : Top (SupCompletion E) where
  top := ⟨Set.univ, Set.univ_nonempty, supClosure_univ⟩

/-- `OrderTop` instance for `SupCompletion E`. -/
instance instOrderTopSupCompletion [Nonempty E] : OrderTop (SupCompletion E) where
  le_top x := Set.subset_univ x.carrier

namespace SupCompletion
/-- Definitional unfolding of `≤` on `SupCompletion E`. -/
theorem le_def {x y : SupCompletion E} : (x ≤ y) = (x.carrier ⊆ y.carrier) := (rfl)

/-- Order on `SupCompletion E` is inclusion of carriers. -/
theorem le_iff_carrier_subset {x y : SupCompletion E} : x ≤ y ↔ x.carrier ⊆ y.carrier := (Iff.rfl)

/-- Carriers of `SupCompletion E` elements are closed under binary suprema. -/
theorem sup_mem_carrier {x : SupCompletion E} {a b : E} (ha : a ∈ x.carrier)
    (hb : b ∈ x.carrier) : a ⊔ b ∈ x.carrier :=
  x.closed ▸ supClosure_sup_mem (x.closed.symm ▸ ha) (x.closed.symm ▸ hb)

/-- Carriers of `SupCompletion E` elements are closed under existing least upper bounds. -/
theorem lub_mem_carrier {x : SupCompletion E} {A : Set E} {g : E} (hA : A ⊆ x.carrier)
    (hg : IsLUB A g) : g ∈ x.carrier :=
  x.closed ▸ supClosure_lub_mem (hA.trans x.closed.symm.subset) hg

/-- Canonical order embedding `E ↪o SupCompletion E` sending `g` to `Set.Iic g`. -/
def of : E ↪o SupCompletion E where
  toFun g := ⟨Set.Iic g, ⟨g, le_rfl⟩, supClosure_Iic g⟩
  inj' g₁ g₂ h := le_antisymm
    ((congrArg SupCompletion.carrier h).subset (le_rfl : g₁ ∈ Set.Iic g₁))
    ((congrArg SupCompletion.carrier h).symm.subset (le_rfl : g₂ ∈ Set.Iic g₂))
  map_rel_iff' := Set.Iic_subset_Iic

/-- Definitional unfolding of `SupCompletion.of`. -/
theorem of_def (g : E) : of g = ⟨Set.Iic g, ⟨g, le_rfl⟩, supClosure_Iic g⟩ := (rfl)

/-- The carrier of `of g` is `Set.Iic g`. -/
@[simp] theorem carrier_of (g : E) : (of g).carrier = Set.Iic g := (rfl)

/-- `of` preserves and reflects all existing greatest lower bounds. -/
theorem of_glb_iff {S : Set E} {a : E} : IsGLB (of '' S) (of a) ↔ IsGLB S a :=
  ⟨fun h ↦ ⟨fun s hs ↦ of.le_iff_le.mp (h.1 ⟨s, hs, rfl⟩),
      fun b hb ↦ of.le_iff_le.mp (h.2 (by rintro _ ⟨s, hs, rfl⟩; exact of.le_iff_le.mpr (hb hs)))⟩,
    fun h ↦ ⟨by rintro _ ⟨s, hs, rfl⟩; exact of.le_iff_le.mpr (h.1 hs),
      fun y hy z hz ↦ h.2 fun s hs ↦ hy ⟨s, hs, rfl⟩ hz⟩⟩

/-- The carrier of `⊤ : SupCompletion E` is `Set.univ`. -/
@[simp] theorem carrier_top [Nonempty E] : (⊤ : SupCompletion E).carrier = Set.univ := (rfl)
end SupCompletion

end BasicOrder

namespace SupCompletion
section LatticeAndMonoid
variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Carriers of `SupCompletion E` elements are downward closed. -/
theorem mem_of_le_mem {x : SupCompletion E} {y z : E} (hyz : y ≤ z) (hz : z ∈ x.carrier) :
    y ∈ x.carrier := x.closed ▸ mem_supClosure_of_le hyz (x.closed.symm ▸ hz)

/-- Lattice structure on `SupCompletion E` (`⊓` is intersection, `⊔` is closure of union). -/
instance instLattice : Lattice (SupCompletion E) where
  __ := instPartialOrderSupCompletion
  sup x y := ⟨supClosure (x.carrier ∪ y.carrier),
    let ⟨a, ha⟩ := x.nonempty; ⟨a, subset_supClosure _ (Or.inl ha)⟩, supClosure_idem _⟩
  le_sup_left _ _ := Set.subset_union_left.trans (subset_supClosure _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_supClosure _)
  sup_le _ _ z hxz hyz := (supClosure_mono (Set.union_subset hxz hyz)).trans_eq z.closed
  inf x y := ⟨x.carrier ∩ y.carrier,
    let ⟨a, ha⟩ := x.nonempty; let ⟨b, hb⟩ := y.nonempty
    ⟨a ⊓ b, mem_of_le_mem inf_le_left ha, mem_of_le_mem inf_le_right hb⟩,
    Set.Subset.antisymm (Set.subset_inter ((supClosure_mono Set.inter_subset_left).trans_eq
      x.closed) ((supClosure_mono Set.inter_subset_right).trans_eq y.closed))
      (subset_supClosure _)⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

/-- The carrier of `x ⊓ y` is the intersection of the carriers. -/
@[simp] theorem carrier_inf (x y : SupCompletion E) :
    (x ⊓ y).carrier = x.carrier ∩ y.carrier := (rfl)

/-- The carrier of `x ⊔ y` is `supClosure (x.carrier ∪ y.carrier)`. -/
theorem carrier_sup (x y : SupCompletion E) :
    (x ⊔ y).carrier = supClosure (x.carrier ∪ y.carrier) := (rfl)

/-- Zero element `of 0` in `SupCompletion E`. -/
instance instZero : Zero (SupCompletion E) where zero := ⟨Set.Iic 0, ⟨0, le_rfl⟩, supClosure_Iic 0⟩

omit [IsOrderedAddMonoid E] in
/-- The carrier of `0 : SupCompletion E` is `Set.Iic 0`. -/
@[simp] theorem carrier_zero : (0 : SupCompletion E).carrier = Set.Iic 0 := (rfl)

/-- Nonnegativity in `SupCompletion E` is equivalent to `0 ∈ x.carrier`. -/
theorem nonneg_iff_zero_mem {x : SupCompletion E} : 0 ≤ x ↔ (0 : E) ∈ x.carrier :=
  ⟨fun h ↦ h (le_rfl : (0 : E) ∈ Set.Iic 0), fun h _ hg ↦ mem_of_le_mem hg h⟩

/-- Addition on `SupCompletion E` via sup-closure of pointwise sums. -/
instance instAdd : Add (SupCompletion E) where
  add x y := ⟨supClosure (Set.image2 (· + ·) x.carrier y.carrier),
    (x.nonempty.image2 y.nonempty).mono (subset_supClosure _), supClosure_idem _⟩

/-- The carrier of `x + y` is `supClosure (Set.image2 (· + ·) x.carrier y.carrier)`. -/
theorem carrier_add (x y : SupCompletion E) :
    (x + y).carrier = supClosure (Set.image2 (· + ·) x.carrier y.carrier) := (rfl)

/-- Commutative monoid structure on `SupCompletion E`. -/
instance instAddCommMonoid : AddCommMonoid (SupCompletion E) where
  add_assoc x y z := by
    ext w; simp only [carrier_add]
    rw [supClosure_image2_add_left, supClosure_image2_add_right, Set.image2_assoc add_assoc]
  zero_add x := by
    ext w; simp only [carrier_add, carrier_zero]
    refine ⟨fun hw ↦ x.closed ▸ supClosure_mono (by
      rintro _ ⟨t, ht, a, ha, rfl⟩
      exact mem_of_le_mem (by simpa using add_le_add (ht : t ≤ 0) (le_refl a)) ha) hw,
      fun hw ↦ subset_supClosure _ ⟨0, le_rfl, w, hw, zero_add w⟩⟩
  add_zero x := by
    ext w; simp only [carrier_add, carrier_zero]
    refine ⟨fun hw ↦ x.closed ▸ supClosure_mono (by
      rintro _ ⟨a, ha, t, ht, rfl⟩
      exact mem_of_le_mem (by simpa using add_le_add (le_refl a) (ht : t ≤ 0)) ha) hw,
      fun hw ↦ subset_supClosure _ ⟨w, hw, 0, le_rfl, add_zero w⟩⟩
  add_comm x y := by ext w; simp only [carrier_add]; rw [Set.image2_comm add_comm]
  nsmul := nsmulRec; nsmul_zero _ := rfl; nsmul_succ _ _ := rfl

/-- Ordered additive monoid structure on `SupCompletion E`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (SupCompletion E) where
  add_le_add_left _ _ h _ := supClosure_mono (Set.image2_subset_right h)
  add_le_add_right _ _ h _ := supClosure_mono (Set.image2_subset_left h)

/-- `of g ≤ f` if and only if `g ∈ f.carrier`. -/
@[simp] theorem of_le_iff_mem {g : E} {f : SupCompletion E} : of g ≤ f ↔ g ∈ f.carrier :=
  ⟨fun h ↦ h (le_rfl : g ∈ Set.Iic g), fun h _ ht ↦ mem_of_le_mem ht h⟩

omit [IsOrderedAddMonoid E] in
/-- `of` preserves zero. -/
@[simp] theorem of_zero : of (0 : E) = 0 := by ext; simp

/-- `of` preserves addition. -/
@[simp] theorem of_add (g₁ g₂ : E) : of (g₁ + g₂) = of g₁ + of g₂ := by
  ext w; simp only [carrier_of, carrier_add]
  exact ⟨fun hw ↦ mem_supClosure_of_le hw (subset_supClosure _ ⟨g₁, le_rfl, g₂, le_rfl, rfl⟩),
    fun hw ↦ supClosure_Iic (g₁ + g₂) ▸ supClosure_mono
      (by rintro _ ⟨_, ha, _, hb, rfl⟩; exact add_le_add ha hb) hw⟩

/-- `of` preserves binary suprema. -/
@[simp] theorem of_sup (g₁ g₂ : E) : of (g₁ ⊔ g₂) = of g₁ ⊔ of g₂ := by
  ext w; simp only [carrier_of, carrier_sup]
  exact ⟨fun hw ↦ mem_supClosure_of_le hw (supClosure_sup_mem
    (subset_supClosure _ (Or.inl le_rfl)) (subset_supClosure _ (Or.inr le_rfl))),
    fun hw ↦ supClosure_Iic (g₁ ⊔ g₂) ▸ supClosure_mono (Set.union_subset
      (Set.Iic_subset_Iic.mpr le_sup_left) (Set.Iic_subset_Iic.mpr le_sup_right)) hw⟩

/-- `of` preserves binary infima. -/
@[simp] theorem of_inf (g₁ g₂ : E) : of (g₁ ⊓ g₂) = of g₁ ⊓ of g₂ := by
  ext w; simp [Set.mem_Iic, le_inf_iff]

/-- `of` preserves and reflects all existing least upper bounds. -/
theorem of_lub_iff {S : Set E} {a : E} : IsLUB (of '' S) (of a) ↔ IsLUB S a :=
  ⟨fun h ↦ ⟨fun s hs ↦ of.le_iff_le.mp (h.1 ⟨s, hs, rfl⟩), fun b hb ↦ of.le_iff_le.mp
      (h.2 (by rintro _ ⟨s, hs, rfl⟩; exact of.le_iff_le.mpr (hb hs)))⟩,
    fun h ↦ ⟨by rintro _ ⟨s, hs, rfl⟩; exact of.le_iff_le.mpr (h.1 hs),
      fun _ hy ↦ of_le_iff_mem.mpr (lub_mem_carrier (fun s hs ↦ of_le_iff_mem.mp
        (hy ⟨s, hs, rfl⟩)) h)⟩⟩

/-- Every `f : SupCompletion E` is the least upper bound of `{of g | g ∈ f.carrier}`. -/
theorem isLUB_of_carrier (f : SupCompletion E) : IsLUB (of '' f.carrier) f :=
  ⟨by rintro _ ⟨g, hg, rfl⟩; exact of_le_iff_mem.mpr hg,
    fun _ hy _ hg ↦ of_le_iff_mem.mp (hy ⟨_, hg, rfl⟩)⟩

/-- Order cancellation for `of g` under addition in `SupCompletion E`. -/
@[simp] theorem add_of_le_add_of_iff {x y : SupCompletion E} {g : E} :
    x + of g ≤ y + of g ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  have h1 := add_le_add h (le_refl (of (-g)))
  rwa [add_assoc, add_assoc, ← of_add, add_neg_cancel, of_zero, add_zero, add_zero] at h1

/-- Cancellation of `of g` under equality in `SupCompletion E`. -/
@[simp] theorem add_of_eq_add_of_iff {x y : SupCompletion E} {g : E} :
    x + of g = y + of g ↔ x = y :=
  ⟨fun h ↦ le_antisymm (add_of_le_add_of_iff.mp h.le) (add_of_le_add_of_iff.mp h.ge),
    fun h ↦ congrArg (· + of g) h⟩

/-- Supremum operation on `SupCompletion E` (returning `0` on `∅`). -/
noncomputable instance instSupSet : SupSet (SupCompletion E) where
  sSup S := by
    classical
    exact if h : S.Nonempty then
      ⟨supClosure (⋃ x ∈ S, x.carrier),
        let ⟨x₀, hx₀⟩ := h; let ⟨a, ha⟩ := x₀.nonempty
        ⟨a, subset_supClosure _ (Set.mem_biUnion hx₀ ha)⟩, supClosure_idem _⟩
    else (0 : SupCompletion E)

/-- Infimum operation on `SupCompletion E` (returning `⊤` if empty or unbounded below). -/
noncomputable instance instInfSet : InfSet (SupCompletion E) where
  sInf S := by
    classical
    exact if h : S.Nonempty ∧ BddBelow S then
      ⟨⋂ x ∈ S, x.carrier,
        let ⟨b, hb⟩ := h.2; let ⟨a, ha⟩ := b.nonempty
        ⟨a, Set.mem_biInter fun x hx ↦ hb hx ha⟩,
        Set.Subset.antisymm (Set.subset_iInter₂ fun x hx ↦
          (supClosure_mono (Set.biInter_subset_of_mem hx)).trans_eq x.closed) (subset_supClosure _)⟩
    else (⊤ : SupCompletion E)

/-- For nonempty `S : Set (SupCompletion E)`, `(sSup S).carrier` is `supClosure (⋃ x ∈ S, _)`. -/
theorem carrier_sSup_of_nonempty {S : Set (SupCompletion E)} (hS : S.Nonempty) :
    (sSup S).carrier = supClosure (⋃ x ∈ S, x.carrier) := by
  classical change (if h : S.Nonempty then _ else (0 : SupCompletion E)).carrier = _; simp [hS]

/-- Every nonempty subset of `SupCompletion E` admits `sSup S` as its least upper bound. -/
theorem isLUB_sSup_of_nonempty {S : Set (SupCompletion E)} (hS : S.Nonempty) :
    IsLUB S (sSup S) := by
  refine ⟨fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · rw [le_iff_carrier_subset, carrier_sSup_of_nonempty hS]
    exact (Set.subset_biUnion_of_mem hx).trans (subset_supClosure _)
  · rw [le_iff_carrier_subset, carrier_sSup_of_nonempty hS]
    have hsub : (⋃ x ∈ S, x.carrier) ⊆ w.carrier := Set.iUnion₂_subset fun x hx ↦ hw hx
    exact (supClosure_mono hsub).trans_eq w.closed

omit [IsOrderedAddMonoid E] in
/-- Every nonempty bounded-below subset of `SupCompletion E` admits `sInf S` as its GLB. -/
theorem isGLB_sInf_of_nonempty_bddBelow {S : Set (SupCompletion E)} (hS : S.Nonempty)
    (hb : BddBelow S) : IsGLB S (sInf S) := by
  have hc : (sInf S).carrier = ⋂ x ∈ S, x.carrier := by
    classical
    change (if h : S.Nonempty ∧ BddBelow S then _ else (⊤ : SupCompletion E)).carrier = _
    simp [hS, hb]
  exact ⟨fun x hx ↦ le_iff_carrier_subset.mpr (hc ▸ Set.biInter_subset_of_mem hx),
    fun w hw ↦ le_iff_carrier_subset.mpr (hc ▸ Set.subset_iInter₂ fun x hx ↦ hw hx)⟩

/-- `SupCompletion E` is a conditionally complete lattice. -/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (SupCompletion E) where
  __ := instLattice; __ := instSupSet; __ := instInfSet
  isLUB_csSup _ hs _ := isLUB_sSup_of_nonempty hs
  isGLB_csInf _ hs hb := isGLB_sInf_of_nonempty_bddBelow hs hb

/-- Addition distributes over nonempty suprema on the right in `SupCompletion E`. -/
theorem sSup_add_of_nonempty {S : Set (SupCompletion E)} (hS : S.Nonempty)
    (y : SupCompletion E) : sSup S + y = sSup ((· + y) '' S) := by
  refine le_antisymm ?_ ((isLUB_sSup_of_nonempty (hS.image _)).2 (by
    rintro _ ⟨x, hx, rfl⟩; exact add_le_add ((isLUB_sSup_of_nonempty hS).1 hx) le_rfl))
  rw [le_iff_carrier_subset, carrier_add, carrier_sSup_of_nonempty hS,
    supClosure_image2_add_left, carrier_sSup_of_nonempty (hS.image _)]
  refine supClosure_mono ?_; rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.mp ha
  exact Set.mem_biUnion ⟨x, hx, rfl⟩ (subset_supClosure _ ⟨a, hax, b, hb, rfl⟩)

/-- Addition distributes over nonempty suprema on the left in `SupCompletion E`. -/
theorem add_sSup_of_nonempty {S : Set (SupCompletion E)} (hS : S.Nonempty)
    (y : SupCompletion E) : y + sSup S = sSup ((y + ·) '' S) := by
  simpa [add_comm] using sSup_add_of_nonempty hS y

end LatticeAndMonoid

section DedekindCompleteUnits
variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]

/-- In `SupCompletion E` of a Dedekind complete group, `x` is a unit iff `x ∈ Set.range of`. -/
theorem isUnit_iff_mem_range_of {x : SupCompletion E} :
    (∃ y : SupCompletion E, x + y = 0) ↔ ∃ g : E, x = of g := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨of (-g), by rw [hg, ← of_add, add_neg_cancel, of_zero]⟩⟩
  obtain ⟨b, hb⟩ := y.nonempty
  have hbdd : BddAbove x.carrier := ⟨-b, fun a ha ↦ by
    have hab : a + b ∈ (x + y).carrier := subset_supClosure _ ⟨a, ha, b, hb, rfl⟩
    rw [hy, carrier_zero] at hab
    exact (add_le_add_iff_right b).mp (by rw [neg_add_cancel]; exact hab)⟩
  have hlub : IsLUB x.carrier (sSup x.carrier) := isLUB_csSup x.nonempty hbdd
  exact ⟨sSup x.carrier, by ext w; exact ⟨fun hw ↦ hlub.1 hw,
    fun hw ↦ mem_of_le_mem hw (lub_mem_carrier Set.Subset.rfl hlub)⟩⟩

end DedekindCompleteUnits

section NNRealModule
variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Nonnegative real scalar multiplication on `SupCompletion E`. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 (SupCompletion E) where
  smul c x := by
    classical
    exact if hc : 0 < c then
      ⟨((c : ℝ) • ·) '' x.carrier, x.nonempty.image _,
        (supClosure_image_smul_of_pos (NNReal.coe_pos.mpr hc) x.carrier).trans (by rw [x.closed])⟩
    else (0 : SupCompletion E)

omit [IsOrderedAddMonoid E] in
/-- For `0 < c`, the carrier of `c • x` is `((c : ℝ) • ·) '' x.carrier`. -/
theorem carrier_smul_of_pos {c : ℝ≥0} (hc : 0 < c) (x : SupCompletion E) :
    (c • x).carrier = ((c : ℝ) • ·) '' x.carrier := by
  classical change (if h : 0 < c then _ else (0 : SupCompletion E)).carrier = _; simp [hc]

/-- `ℝ≥0`-module structure on `SupCompletion E`. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 (SupCompletion E) where
  smul := (· • ·)
  zero_smul x := by classical change (if h : (0 : ℝ≥0) < 0 then _ else 0) = 0; simp
  smul_zero c := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
    · classical change (if h : (0 : ℝ≥0) < 0 then _ else 0) = 0; simp
    · ext w; rw [carrier_smul_of_pos hc, carrier_zero]
      exact ⟨fun ⟨_, ha, haeq⟩ ↦ haeq ▸ smul_nonpos_of_nonneg_of_nonpos c.coe_nonneg ha,
        fun hw ↦ ⟨(c : ℝ)⁻¹ • w, smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr c.coe_nonneg) hw,
          smul_inv_smul₀ (NNReal.coe_pos.mpr hc).ne' w⟩⟩
  one_smul x := by ext w; rw [carrier_smul_of_pos zero_lt_one]; simp
  mul_smul c₁ c₂ x := by
    have hz : ∀ y : SupCompletion E, (0 : ℝ≥0) • y = 0 := fun _ ↦ by
      classical change (if h : (0 : ℝ≥0) < 0 then _ else 0) = 0; simp
    have hsz : ∀ d : ℝ≥0, d • (0 : SupCompletion E) = 0 := fun d ↦ by
      rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ d from bot_le) with rfl | hd
      · exact hz 0
      · ext w; rw [carrier_smul_of_pos hd, carrier_zero]
        exact ⟨fun ⟨_, ha, haeq⟩ ↦ haeq ▸ smul_nonpos_of_nonneg_of_nonpos d.coe_nonneg ha,
          fun hw ↦ ⟨(d : ℝ)⁻¹ • w, smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr d.coe_nonneg)
            hw, smul_inv_smul₀ (NNReal.coe_pos.mpr hd).ne' w⟩⟩
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c₁ from bot_le) with rfl | hc₁
    · simp only [zero_mul, hz]
    · rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c₂ from bot_le) with rfl | hc₂
      · simp only [mul_zero, hz, hsz]
      · ext w; rw [carrier_smul_of_pos (mul_pos hc₁ hc₂), carrier_smul_of_pos hc₁,
          carrier_smul_of_pos hc₂]
        exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨(c₂ : ℝ) • a, ⟨a, ha, rfl⟩, h ▸ (mul_smul _ _ a).symm⟩,
          fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h ▸ mul_smul _ _ a⟩⟩
  smul_add c x y := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
    · have hz : ∀ z : SupCompletion E, (0 : ℝ≥0) • z = 0 := fun _ ↦ by
        classical change (if h : (0 : ℝ≥0) < 0 then _ else 0) = 0; simp
      simp only [hz, add_zero]
    · apply SupCompletion.ext
      rw [carrier_smul_of_pos hc, carrier_add, carrier_add, carrier_smul_of_pos hc,
        carrier_smul_of_pos hc, ← supClosure_image_smul_of_pos (NNReal.coe_pos.mpr hc)]
      congr 1; ext z
      exact ⟨fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ ↦
        ⟨(c : ℝ) • a, ⟨a, ha, rfl⟩, (c : ℝ) • b, ⟨b, hb, rfl⟩, h ▸ (smul_add _ _ _).symm⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦
          ⟨a + b, ⟨a, ha, b, hb, rfl⟩, h ▸ smul_add _ _ _⟩⟩
  add_smul c₁ c₂ x := by
    have hz : ∀ y : SupCompletion E, (0 : ℝ≥0) • y = 0 := fun _ ↦ by
      classical change (if h : (0 : ℝ≥0) < 0 then _ else 0) = 0; simp
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c₁ from bot_le) with rfl | hc₁
    · simp only [zero_add, hz]
    · rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c₂ from bot_le) with rfl | hc₂
      · simp only [add_zero, hz]
      · ext w; rw [carrier_smul_of_pos (add_pos hc₁ hc₂), carrier_add,
          carrier_smul_of_pos hc₁, carrier_smul_of_pos hc₂]
        refine ⟨fun ⟨a, ha, haeq⟩ ↦ subset_supClosure _ ⟨(c₁ : ℝ) • a, ⟨a, ha, rfl⟩,
          (c₂ : ℝ) • a, ⟨a, ha, rfl⟩, haeq ▸ (add_smul (c₁ : ℝ) (c₂ : ℝ) a).symm⟩, fun hw ↦ ?_⟩
        have hsub : Set.image2 (· + ·) (((c₁ : ℝ) • ·) '' x.carrier)
            (((c₂ : ℝ) • ·) '' x.carrier) ⊆ (((c₁ + c₂ : ℝ≥0) : ℝ) • ·) '' x.carrier := by
          rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          have hle : (c₁ : ℝ) • a + (c₂ : ℝ) • b ≤ ((c₁ + c₂ : ℝ≥0) : ℝ) • (a ⊔ b) := by
            push_cast; rw [add_smul]
            exact add_le_add (smul_le_smul_of_nonneg_left le_sup_left c₁.coe_nonneg)
              (smul_le_smul_of_nonneg_left le_sup_right c₂.coe_nonneg)
          have himg : ((c₁ + c₂ : ℝ≥0) : ℝ) • (a ⊔ b) ∈ ((c₁ + c₂) • x).carrier := by
            rw [carrier_smul_of_pos (add_pos hc₁ hc₂)]; exact ⟨a ⊔ b, sup_mem_carrier ha hb, rfl⟩
          have hmem := mem_of_le_mem hle himg
          rwa [carrier_smul_of_pos (add_pos hc₁ hc₂)] at hmem
        have hcl : supClosure ((((c₁ + c₂ : ℝ≥0) : ℝ) • ·) '' x.carrier) =
            (((c₁ + c₂ : ℝ≥0) : ℝ) • ·) '' x.carrier :=
          (supClosure_image_smul_of_pos (NNReal.coe_pos.mpr (add_pos hc₁ hc₂)) _).trans
            (by rw [x.closed])
        exact hcl ▸ supClosure_mono hsub hw

/-- Monotonicity of `ℝ≥0` scalar multiplication in the `SupCompletion E` argument. -/
instance instPosSMulMonoNNReal : PosSMulMono ℝ≥0 (SupCompletion E) where
  smul_le_smul_of_nonneg_left c _ x y hxy := by
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
    · simp [zero_smul]
    · rw [le_iff_carrier_subset, carrier_smul_of_pos hc, carrier_smul_of_pos hc]
      exact Set.image_mono hxy

/-- `of` intertwines `ℝ≥0` scaling with `ℝ` scaling. -/
@[simp] theorem of_smul (c : ℝ≥0) (g : E) : c • of g = of ((c : ℝ) • g) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
  · simp [zero_smul]
  · ext w; rw [carrier_smul_of_pos hc, carrier_of, carrier_of]
    refine ⟨fun ⟨a, ha, haeq⟩ ↦ haeq ▸ smul_le_smul_of_nonneg_left ha c.coe_nonneg, fun hw ↦ ?_⟩
    refine ⟨(c : ℝ)⁻¹ • w, ?_, smul_inv_smul₀ (NNReal.coe_pos.mpr hc).ne' w⟩
    have h := smul_le_smul_of_nonneg_left hw (inv_nonneg.mpr c.coe_nonneg)
    rwa [inv_smul_smul₀ (NNReal.coe_pos.mpr hc).ne'] at h

/-- On nonnegative elements of `SupCompletion E`, scaling is monotone in the `ℝ≥0` scalar. -/
theorem smul_mono_nonneg {c₁ c₂ : ℝ≥0} {x : SupCompletion E} (hc : c₁ ≤ c₂) (hx : 0 ≤ x) :
    c₁ • x ≤ c₂ • x := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c₁ from bot_le) with rfl | hc₁
  · rw [zero_smul]; exact smul_nonneg bot_le hx
  · have hc₂ : 0 < c₂ := hc₁.trans_le hc
    rw [le_iff_carrier_subset, carrier_smul_of_pos hc₁, carrier_smul_of_pos hc₂]
    rintro _ ⟨a, ha, rfl⟩
    have hle : ((c₁ : ℝ) / (c₂ : ℝ)) • a ≤ a⁺ :=
      (smul_le_smul_of_nonneg_left (le_posPart a) (div_nonneg c₁.coe_nonneg c₂.coe_nonneg)).trans
        ((smul_le_smul_of_nonneg_right ((div_le_one (NNReal.coe_pos.mpr hc₂)).mpr hc)
          (posPart_nonneg a)).trans_eq (one_smul ℝ _))
    refine ⟨((c₁ : ℝ) / (c₂ : ℝ)) • a,
      mem_of_le_mem hle (sup_mem_carrier ha (nonneg_iff_zero_mem.mp hx)), ?_⟩
    dsimp only; rw [← mul_smul, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hc₂).ne']

private noncomputable def smulOrderIso {c : ℝ≥0} (hc : 0 < c) :
    SupCompletion E ≃o SupCompletion E where
  toFun x := c • x; invFun x := c⁻¹ • x
  left_inv x := by dsimp only; rw [← mul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  right_inv x := by dsimp only; rw [← mul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  map_rel_iff' := ⟨fun h ↦ by
    simpa [← mul_smul, inv_mul_cancel₀ hc.ne'] using
      smul_le_smul_of_nonneg_left h (show (0 : ℝ≥0) ≤ c⁻¹ from bot_le),
    fun h ↦ smul_le_smul_of_nonneg_left h (show (0 : ℝ≥0) ≤ c from bot_le)⟩

/-- Positive `ℝ≥0` scaling reflects order on `SupCompletion E`. -/
theorem smul_le_smul_iff_of_pos {c : ℝ≥0} (hc : 0 < c) {x y : SupCompletion E} :
    c • x ≤ c • y ↔ x ≤ y := by
  change (smulOrderIso hc) x ≤ (smulOrderIso hc) y ↔ x ≤ y; exact (smulOrderIso hc).le_iff_le

/-- Scaling by `c : ℝ≥0` distributes over binary suprema in `SupCompletion E`. -/
theorem smul_sup (c : ℝ≥0) (x y : SupCompletion E) : c • (x ⊔ y) = c • x ⊔ c • y := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
  · simp [zero_smul]
  · exact (smulOrderIso hc).map_sup x y

/-- Scaling by `c : ℝ≥0` distributes over binary infima in `SupCompletion E`. -/
theorem smul_inf (c : ℝ≥0) (x y : SupCompletion E) : c • (x ⊓ y) = c • x ⊓ c • y := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
  · simp [zero_smul]
  · exact (smulOrderIso hc).map_inf x y

end NNRealModule
end SupCompletion
end SupCompletionDef

end VectorLattice
