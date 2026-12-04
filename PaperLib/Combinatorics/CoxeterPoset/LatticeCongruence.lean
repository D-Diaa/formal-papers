module

public import PaperLib.Order.Lattice.CongruenceQuotient

import Mathlib.Data.Set.Card

/-!
# Lattice Congruences, Reading Projections, and Contracted Covers

For an arbitrary lattice `α`, equivalence relations compatible with binary meets and joins
(`LatticeCon α`) form a complete lattice ordered by refinement, have order-convex equivalence
classes, and induce a quotient lattice structure on `c.Quotient` satisfying the universal
property of lattice homomorphisms (`PaperLib.Order.Lattice.ZeroOneCongruence`,
`PaperLib.Order.Lattice.CongruenceQuotient`).

When `α` is finite, every congruence class `[x]_c` has a minimum element `c.downProj x` and a
maximum element `c.upProj x`, so `[x]_c` equals the closed interval
`Set.Icc (c.downProj x) (c.upProj x)`. Reading's downward projection `c.downProj` is idempotent,
monotone, and preserves binary joins (`c.downProj (x ⊔ y) = c.downProj x ⊔ c.downProj y`), while
`c.upProj` dually preserves binary meets. Equipping `Set.range c.downProj` with the induced partial
order, join `(a : α) ⊔ b`, and meet `c.downProj ((a : α) ⊓ b)` yields a lattice canonically
order-isomorphic to the quotient lattice `c.Quotient`. Moreover, every congruence on a
finite lattice is uniquely determined by the set of cover relations `x ⋖ y` that it contracts, and
`Set.range c.downProj` consists precisely of those elements having no contracted lower cover.

## Main declarations

- `LatticeCon.r_bot_iff`, `LatticeCon.r_top`, `LatticeCon.r_inf_iff`, `LatticeCon.r_sInf_iff`,
  `LatticeCon.r_iInf_iff`: relational characterizations on the complete lattice of lattice
  congruences (`PaperLib.Order.Lattice.ZeroOneCongruence`).
- `LatticeCon.r_of_le_of_le`, `LatticeCon.r_of_mem_Icc`: interval convexity of congruence classes.
- `LatticeCon.mkHom_surjective`, `LatticeCon.lift_comp_mkHom`, `LatticeCon.lift_unique`:
  surjectivity and universal uniqueness for `c.Quotient`
  (`PaperLib.Order.Lattice.CongruenceQuotient`).
- `LatticeCon.downProj`, `LatticeCon.upProj`: Reading's downward and upward projections on a finite
  lattice.
- `LatticeCon.r_iff_mem_Icc`: interval characterization of congruence classes in a finite lattice.
- `LatticeCon.downProj_sup`, `LatticeCon.upProj_inf`: join-preservation of `downProj` and
  meet-preservation of `upProj`.
- `LatticeCon.instLatticeRangeDownProj`, `LatticeCon.quotientOrderIso`: lattice structure on
  `Set.range c.downProj` and explicit order isomorphism with `c.Quotient`.
- `LatticeCon.ContractedCovBy`: cover relations `x ⋖ y` contracted by a lattice congruence.
- `LatticeCon.le_iff_contractedCovBy`, `LatticeCon.ext_contractedCovBy`,
  `LatticeCon.mem_range_downProj_iff_forall_covBy`: recovery of congruences and downward-projected
  elements from contracted covers on a finite lattice.
- `LatticeCon.ker_fst_bool_nonvacuous`: domain-authentic witness on `Bool × Bool`.
-/

public section

namespace LatticeCon

section General

variable {α : Type*} [Lattice α]

/-- Two lattice congruences have equal underlying setoids if and only if they are equal. -/
@[simp, grind =]
theorem toSetoid_inj {c₁ c₂ : LatticeCon α} : c₁.toSetoid = c₂.toSetoid ↔ c₁ = c₂ :=
  ⟨fun h ↦ toSetoid_injective h, congr_arg toSetoid⟩

/-- Two elements are related by the bottom lattice congruence `⊥` if and only if they are
equal. -/
theorem r_bot_iff {x y : α} : (⊥ : LatticeCon α).r x y ↔ x = y :=
  Iff.rfl

/-- Every pair of elements is related by the top lattice congruence `⊤`. -/
@[simp]
theorem r_top (x y : α) : (⊤ : LatticeCon α).r x y :=
  trivial

/-- Two elements are related by `c₁ ⊓ c₂` if and only if they are related by both `c₁` and
`c₂`. -/
@[simp]
theorem r_inf_iff {c₁ c₂ : LatticeCon α} {x y : α} :
    (c₁ ⊓ c₂).r x y ↔ c₁.r x y ∧ c₂.r x y :=
  Iff.rfl

/-- Two elements are related by `sInf S` if and only if they are related by every congruence in
`S`. -/
@[simp]
theorem r_sInf_iff {S : Set (LatticeCon α)} {x y : α} :
    (sInf S).r x y ↔ ∀ c ∈ S, c.r x y :=
  Iff.rfl

/-- Two elements are related by `⨅ i, f i` if and only if they are related by `f i` for every
`i`. -/
@[simp]
theorem r_iInf_iff {ι : Sort*} {f : ι → LatticeCon α} {x y : α} :
    (⨅ i, f i).r x y ↔ ∀ i, (f i).r x y := by
  rw [iInf, r_sInf_iff, Set.forall_mem_range]

/-- Interval convexity of lattice congruence classes: if `a ≤ z ≤ b` and `c.r a b`, then
`c.r a z`. -/
theorem r_of_le_of_le (c : LatticeCon α) {a z b : α} (haz : a ≤ z) (hzb : z ≤ b)
    (hab : c.r a b) : c.r a z := by
  have h := c.inf hab (c.refl z)
  rwa [inf_eq_left.mpr haz, inf_eq_right.mpr hzb] at h

/-- Membership form of interval convexity: any element of `Set.Icc a b` is congruent to `a`
whenever `a` and `b` are congruent. -/
theorem r_of_mem_Icc (c : LatticeCon α) {a z b : α} (hz : z ∈ Set.Icc a b) (hab : c.r a b) :
    c.r a z :=
  c.r_of_le_of_le hz.1 hz.2 hab

/-- The canonical quotient homomorphism `c.mkHom` is surjective. -/
theorem mkHom_surjective (c : LatticeCon α) : Function.Surjective c.mkHom :=
  c.mkQuotient_surjective

/-- Composing the lifted homomorphism `c.lift f hf` with `c.mkHom` recovers `f`. -/
@[simp, grind =]
theorem lift_comp_mkHom (c : LatticeCon α) {β : Type*} [Lattice β] (f : LatticeHom α β)
    (hf : c ≤ LatticeCon.ker f) : (c.lift f hf).comp c.mkHom = f :=
  LatticeHom.ext fun x ↦ by simp

/-- Uniqueness in the universal property of `c.Quotient`: a lattice homomorphism
factoring `f` through `c.mkHom` equals `c.lift f hf`. -/
theorem lift_unique (c : LatticeCon α) {β : Type*} [Lattice β] (f : LatticeHom α β)
    (hf : c ≤ LatticeCon.ker f) {g : LatticeHom c.Quotient β}
    (hg : g.comp c.mkHom = f) : g = c.lift f hf :=
  LatticeHom.ext (Quotient.ind fun x ↦ by simpa using DFunLike.congr_fun hg x)

/-- A cover relation `x ⋖ y` in a lattice is contracted by `c` when `c.r x y` holds. -/
def ContractedCovBy (c : LatticeCon α) (x y : α) : Prop :=
  x ⋖ y ∧ c.r x y

/-- Defining characterization of a cover contracted by a lattice congruence. -/
theorem contractedCovBy_def (c : LatticeCon α) (x y : α) :
    c.ContractedCovBy x y ↔ x ⋖ y ∧ c.r x y :=
  Iff.rfl

/-- Characterization of `c.ContractedCovBy x y` as `x ⋖ y ∧ c.r x y`. -/
@[simp, grind =]
theorem contractedCovBy_iff {c : LatticeCon α} {x y : α} :
    c.ContractedCovBy x y ↔ x ⋖ y ∧ c.r x y :=
  Iff.rfl

end General

section Finite

variable {α : Type*} [Lattice α] [Finite α]

/-- Reading's downward projection `π_↓^c(x)` on a finite lattice: the minimum element of the
congruence class `{y : α | c.r y x}`. -/
noncomputable def downProj (c : LatticeCon α) (x : α) : α :=
  (Set.toFinite {y : α | c.r y x}).toFinset.inf'
    ⟨x, (Set.Finite.mem_toFinset _).mpr (c.refl x)⟩ id

/-- Reading's upward projection `π^↑_c(x)` on a finite lattice: the maximum element of the
congruence class `{y : α | c.r y x}`. -/
noncomputable def upProj (c : LatticeCon α) (x : α) : α :=
  (Set.toFinite {y : α | c.r y x}).toFinset.sup'
    ⟨x, (Set.Finite.mem_toFinset _).mpr (c.refl x)⟩ id

/-- Defining formula for Reading's downward projection as the finset infimum of `[x]_c`. -/
theorem downProj_def (c : LatticeCon α) (x : α) :
    c.downProj x = (Set.toFinite {y : α | c.r y x}).toFinset.inf'
      ⟨x, (Set.Finite.mem_toFinset _).mpr (c.refl x)⟩ id :=
  (rfl)

/-- Defining formula for Reading's upward projection as the finset supremum of `[x]_c`. -/
theorem upProj_def (c : LatticeCon α) (x : α) :
    c.upProj x = (Set.toFinite {y : α | c.r y x}).toFinset.sup'
      ⟨x, (Set.Finite.mem_toFinset _).mpr (c.refl x)⟩ id :=
  (rfl)

/-- The downward projection `c.downProj x` lies in the congruence class of `x`. -/
theorem r_downProj (c : LatticeCon α) (x : α) : c.r (c.downProj x) x :=
  Finset.inf'_induction (p := fun y ↦ c.r y x) _ id
    (fun _ h₁ _ h₂ ↦ by simpa using c.inf h₁ h₂) fun _ hb ↦
    (Set.Finite.mem_toFinset _).mp hb

/-- The upward projection `c.upProj x` lies in the congruence class of `x`. -/
theorem r_upProj (c : LatticeCon α) (x : α) : c.r (c.upProj x) x :=
  Finset.sup'_induction (p := fun y ↦ c.r y x) _ id
    (fun _ h₁ _ h₂ ↦ by simpa using c.sup h₁ h₂) fun _ hb ↦
    (Set.Finite.mem_toFinset _).mp hb

/-- `c.downProj x` is a lower bound for every element congruent to `x`. -/
theorem downProj_le_of_r {c : LatticeCon α} {y x : α} (h : c.r y x) : c.downProj x ≤ y :=
  Finset.inf'_le id ((Set.Finite.mem_toFinset _).mpr h)

/-- `c.upProj x` is an upper bound for every element congruent to `x`. -/
theorem le_upProj_of_r {c : LatticeCon α} {y x : α} (h : c.r y x) : y ≤ c.upProj x :=
  Finset.le_sup' id ((Set.Finite.mem_toFinset _).mpr h)

/-- `c.downProj` is deflationary: `c.downProj x ≤ x`. -/
theorem downProj_le (c : LatticeCon α) (x : α) : c.downProj x ≤ x :=
  c.downProj_le_of_r (c.refl x)

/-- `c.upProj` is inflationary: `x ≤ c.upProj x`. -/
theorem le_upProj (c : LatticeCon α) (x : α) : x ≤ c.upProj x :=
  c.le_upProj_of_r (c.refl x)

/-- Every congruence class of a finite lattice is the closed interval between its downward and
upward projections. -/
theorem r_iff_mem_Icc (c : LatticeCon α) {y x : α} :
    c.r y x ↔ y ∈ Set.Icc (c.downProj x) (c.upProj x) := by
  refine ⟨fun h ↦ ⟨c.downProj_le_of_r h, c.le_upProj_of_r h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hab : c.r (c.downProj x) (c.upProj x) :=
    c.trans (c.r_downProj x) (c.symm (c.r_upProj x))
  exact c.trans (c.symm (c.r_of_le_of_le h₁ h₂ hab)) (c.r_downProj x)

/-- Two elements have the same downward projection if and only if they are `c`-congruent. -/
theorem downProj_eq_iff (c : LatticeCon α) {x y : α} :
    c.downProj x = c.downProj y ↔ c.r x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ ?_⟩
  · have hx : c.r (c.downProj y) x := h ▸ c.r_downProj x
    exact c.trans (c.symm hx) (c.r_downProj y)
  · exact c.downProj_le_of_r (c.trans (c.r_downProj y) (c.symm h))
  · exact c.downProj_le_of_r (c.trans (c.r_downProj x) h)

/-- Two elements have the same upward projection if and only if they are `c`-congruent. -/
theorem upProj_eq_iff (c : LatticeCon α) {x y : α} :
    c.upProj x = c.upProj y ↔ c.r x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ ?_⟩
  · have hx : c.r (c.upProj y) x := h ▸ c.r_upProj x
    exact c.trans (c.symm hx) (c.r_upProj y)
  · exact c.le_upProj_of_r (c.trans (c.r_upProj x) h)
  · exact c.le_upProj_of_r (c.trans (c.r_upProj y) (c.symm h))

/-- Reading's downward projection `c.downProj` is idempotent. -/
@[simp, grind =]
theorem downProj_idem (c : LatticeCon α) (x : α) : c.downProj (c.downProj x) = c.downProj x :=
  c.downProj_eq_iff.mpr (c.r_downProj x)

/-- Reading's upward projection `c.upProj` is idempotent. -/
@[simp, grind =]
theorem upProj_idem (c : LatticeCon α) (x : α) : c.upProj (c.upProj x) = c.upProj x :=
  c.upProj_eq_iff.mpr (c.r_upProj x)

/-- An element belongs to `Set.range c.downProj` if and only if it is fixed by `c.downProj`. -/
theorem mem_range_downProj_iff {c : LatticeCon α} {x : α} :
    x ∈ Set.range c.downProj ↔ c.downProj x = x :=
  ⟨by rintro ⟨z, rfl⟩; exact c.downProj_idem z, fun h ↦ ⟨x, h⟩⟩

/-- An element belongs to `Set.range c.upProj` if and only if it is fixed by `c.upProj`. -/
theorem mem_range_upProj_iff {c : LatticeCon α} {x : α} :
    x ∈ Set.range c.upProj ↔ c.upProj x = x :=
  ⟨by rintro ⟨z, rfl⟩; exact c.upProj_idem z, fun h ↦ ⟨x, h⟩⟩

/-- Reading's downward projection `c.downProj` is monotone. -/
theorem downProj_mono (c : LatticeCon α) : Monotone c.downProj := by
  intro x y hxy
  have h : c.r (x ⊓ c.downProj y) x := by
    simpa [inf_eq_left.mpr hxy] using c.inf (c.refl x) (c.r_downProj y)
  exact (c.downProj_le_of_r h).trans inf_le_right

/-- Reading's upward projection `c.upProj` is monotone. -/
theorem upProj_mono (c : LatticeCon α) : Monotone c.upProj := by
  intro x y hxy
  have h : c.r (c.upProj x ⊔ y) y := by
    simpa [sup_eq_right.mpr hxy] using c.sup (c.r_upProj x) (c.refl y)
  exact le_sup_left.trans (c.le_upProj_of_r h)

/-- Fixed points of `c.downProj` are closed under binary joins: if `c.downProj a = a` and
`c.downProj b = b`, then `c.downProj (a ⊔ b) = a ⊔ b`. -/
theorem downProj_sup_of_eq (c : LatticeCon α) {a b : α} (ha : c.downProj a = a)
    (hb : c.downProj b = b) : c.downProj (a ⊔ b) = a ⊔ b := by
  refine le_antisymm (c.downProj_le (a ⊔ b)) (sup_le ?_ ?_)
  · have hra : c.r (a ⊓ c.downProj (a ⊔ b)) a := by
      simpa [inf_sup_self] using c.inf (c.refl a) (c.r_downProj (a ⊔ b))
    exact ha.symm.le.trans ((c.downProj_le_of_r hra).trans inf_le_right)
  · have hrb : c.r (b ⊓ c.downProj (a ⊔ b)) b := by
      simpa [sup_comm a b, inf_sup_self] using c.inf (c.refl b) (c.r_downProj (a ⊔ b))
    exact hb.symm.le.trans ((c.downProj_le_of_r hrb).trans inf_le_right)

/-- The image `Set.range c.downProj` is closed under binary joins in `α`. -/
theorem sup_mem_range_downProj (c : LatticeCon α) {a b : α} (ha : a ∈ Set.range c.downProj)
    (hb : b ∈ Set.range c.downProj) : a ⊔ b ∈ Set.range c.downProj :=
  mem_range_downProj_iff.mpr
    (c.downProj_sup_of_eq (mem_range_downProj_iff.mp ha) (mem_range_downProj_iff.mp hb))

/-- Reading's downward projection `c.downProj` preserves binary joins. -/
@[simp, grind =]
theorem downProj_sup (c : LatticeCon α) (x y : α) :
    c.downProj (x ⊔ y) = c.downProj x ⊔ c.downProj y := by
  have hxy : c.r (x ⊔ y) (c.downProj x ⊔ c.downProj y) :=
    c.symm (c.sup (c.r_downProj x) (c.r_downProj y))
  rw [c.downProj_eq_iff.mpr hxy]
  exact c.downProj_sup_of_eq (c.downProj_idem x) (c.downProj_idem y)

/-- Fixed points of `c.upProj` are closed under binary meets: if `c.upProj a = a` and
`c.upProj b = b`, then `c.upProj (a ⊓ b) = a ⊓ b`. -/
theorem upProj_inf_of_eq (c : LatticeCon α) {a b : α} (ha : c.upProj a = a)
    (hb : c.upProj b = b) : c.upProj (a ⊓ b) = a ⊓ b := by
  refine le_antisymm (le_inf ?_ ?_) (c.le_upProj (a ⊓ b))
  · have hra : c.r (a ⊔ c.upProj (a ⊓ b)) a := by
      simpa [sup_inf_self] using c.sup (c.refl a) (c.r_upProj (a ⊓ b))
    exact le_sup_right.trans ((c.le_upProj_of_r hra).trans ha.le)
  · have hrb : c.r (b ⊔ c.upProj (a ⊓ b)) b := by
      simpa [inf_comm a b, sup_inf_self] using c.sup (c.refl b) (c.r_upProj (a ⊓ b))
    exact le_sup_right.trans ((c.le_upProj_of_r hrb).trans hb.le)

/-- The image `Set.range c.upProj` is closed under binary meets in `α`. -/
theorem inf_mem_range_upProj (c : LatticeCon α) {a b : α} (ha : a ∈ Set.range c.upProj)
    (hb : b ∈ Set.range c.upProj) : a ⊓ b ∈ Set.range c.upProj :=
  mem_range_upProj_iff.mpr
    (c.upProj_inf_of_eq (mem_range_upProj_iff.mp ha) (mem_range_upProj_iff.mp hb))

/-- Reading's upward projection `c.upProj` preserves binary meets. -/
@[simp, grind =]
theorem upProj_inf (c : LatticeCon α) (x y : α) :
    c.upProj (x ⊓ y) = c.upProj x ⊓ c.upProj y := by
  have hxy : c.r (x ⊓ y) (c.upProj x ⊓ c.upProj y) :=
    c.symm (c.inf (c.r_upProj x) (c.r_upProj y))
  rw [c.upProj_eq_iff.mpr hxy]
  exact c.upProj_inf_of_eq (c.upProj_idem x) (c.upProj_idem y)

/-- Join operation on `Set.range c.downProj`, inherited directly from `α`. -/
noncomputable instance instMaxRangeDownProj (c : LatticeCon α) : Max (Set.range c.downProj) where
  max a b := ⟨(a : α) ⊔ b, c.sup_mem_range_downProj a.2 b.2⟩

/-- Meet operation on `Set.range c.downProj`, given by projecting the meet in `α` via
`c.downProj`. -/
noncomputable instance instMinRangeDownProj (c : LatticeCon α) : Min (Set.range c.downProj) where
  min a b := ⟨c.downProj ((a : α) ⊓ b), ⟨(a : α) ⊓ b, rfl⟩⟩

/-- Coercion of a binary join in `Set.range c.downProj` equals the join in `α`. -/
@[simp, norm_cast, grind =]
theorem coe_sup (c : LatticeCon α) (a b : Set.range c.downProj) :
    ((a ⊔ b : Set.range c.downProj) : α) = (a : α) ⊔ b :=
  (rfl)

/-- Coercion of a binary meet in `Set.range c.downProj` equals `c.downProj` of the meet in `α`. -/
@[simp, norm_cast, grind =]
theorem coe_inf (c : LatticeCon α) (a b : Set.range c.downProj) :
    ((a ⊓ b : Set.range c.downProj) : α) = c.downProj ((a : α) ⊓ b) :=
  (rfl)

/-- Lattice structure on `Set.range c.downProj` whose partial order is the induced subposet order
from `α`. -/
noncomputable instance instLatticeRangeDownProj (c : LatticeCon α) :
    Lattice (Set.range c.downProj) where
  sup := Max.max
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ ha hb := sup_le ha hb
  inf := Min.min
  inf_le_left a b := (c.downProj_le ((a : α) ⊓ b)).trans inf_le_left
  inf_le_right a b := (c.downProj_le ((a : α) ⊓ b)).trans inf_le_right
  le_inf d _ _ ha hb :=
    (mem_range_downProj_iff.mp d.2).symm.le.trans (c.downProj_mono (le_inf ha hb))

/-- Canonical order isomorphism between the quotient lattice `c.Quotient` and the
induced subposet `Set.range c.downProj` on a finite lattice. -/
noncomputable def quotientOrderIso (c : LatticeCon α) :
    c.Quotient ≃o Set.range c.downProj where
  toFun := _root_.Quotient.lift (fun x ↦ ⟨c.downProj x, ⟨x, rfl⟩⟩) fun _ _ h ↦
    Subtype.ext (c.downProj_eq_iff.mpr h)
  invFun a := c.mkQuotient (a : α)
  left_inv := Quotient.ind fun x ↦ mkQuotient_eq_iff.mpr (c.r_downProj x)
  right_inv := by
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (c.downProj_idem x)
  map_rel_iff' := @fun q₁ q₂ ↦ Quotient.ind (fun x ↦ Quotient.ind (fun y ↦ by
    change c.downProj x ≤ c.downProj y ↔ c.mkQuotient x ≤ c.mkQuotient y
    rw [← sup_eq_right, ← c.downProj_sup, c.downProj_eq_iff,
      mkQuotient_le_iff, ← rel_eq_coe]) q₂) q₁

/-- Evaluation of `c.quotientOrderIso` on a quotient class `c.mkQuotient x`. -/
@[simp, grind =]
theorem quotientOrderIso_apply (c : LatticeCon α) (x : α) :
    c.quotientOrderIso (c.mkQuotient x) = ⟨c.downProj x, ⟨x, rfl⟩⟩ :=
  (rfl)

/-- Evaluation of the inverse `c.quotientOrderIso.symm` on an element of `Set.range c.downProj`. -/
@[simp, grind =]
theorem quotientOrderIso_symm_apply (c : LatticeCon α) (a : Set.range c.downProj) :
    c.quotientOrderIso.symm a = c.mkQuotient (a : α) :=
  (rfl)

/-- The order isomorphism `c.quotientOrderIso` preserves binary joins. -/
theorem quotientOrderIso_map_sup (c : LatticeCon α) (q₁ q₂ : c.Quotient) :
    c.quotientOrderIso (q₁ ⊔ q₂) = c.quotientOrderIso q₁ ⊔ c.quotientOrderIso q₂ :=
  map_sup c.quotientOrderIso q₁ q₂

/-- The order isomorphism `c.quotientOrderIso` preserves binary meets. -/
theorem quotientOrderIso_map_inf (c : LatticeCon α) (q₁ q₂ : c.Quotient) :
    c.quotientOrderIso (q₁ ⊓ q₂) = c.quotientOrderIso q₁ ⊓ c.quotientOrderIso q₂ :=
  map_inf c.quotientOrderIso q₁ q₂

private lemma r_of_le_of_forall_contractedCovBy {c₁ c₂ : LatticeCon α}
    (h : ∀ ⦃x y : α⦄, c₁.ContractedCovBy x y → c₂.ContractedCovBy x y) :
    ∀ n {a b : α}, (Set.Icc a b).ncard = n → a ≤ b → c₁.r a b → c₂.r a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn hab hr
    rcases hab.eq_or_lt with rfl | halt
    · exact c₂.refl a
    · by_cases hcov : a ⋖ b
      · exact (h ⟨hcov, hr⟩).2
      · obtain ⟨z, haz, hzb⟩ := exists_lt_lt_of_not_covBy halt hcov
        have hr₁ : c₁.r a z := c₁.r_of_le_of_le haz.le hzb.le hr
        have hr₂ : c₁.r z b := c₁.trans (c₁.symm hr₁) hr
        have hlt₁ : (Set.Icc a z).ncard < n := hn ▸ Set.ncard_lt_ncard
          ⟨Set.Icc_subset_Icc_right hzb.le, fun hsub ↦ hzb.not_ge (hsub ⟨halt.le, le_rfl⟩).2⟩
        have hlt₂ : (Set.Icc z b).ncard < n := hn ▸ Set.ncard_lt_ncard
          ⟨Set.Icc_subset_Icc_left haz.le, fun hsub ↦ haz.not_ge (hsub ⟨le_rfl, halt.le⟩).1⟩
        exact c₂.trans (ih _ hlt₁ rfl haz.le hr₁) (ih _ hlt₂ rfl hzb.le hr₂)

private lemma exists_le_covBy_of_lt :
    ∀ n {a x : α}, (Set.Icc a x).ncard = n → a < x → ∃ y, a ≤ y ∧ y ⋖ x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a x hn hlt
    by_cases hcov : a ⋖ x
    · exact ⟨a, le_rfl, hcov⟩
    · obtain ⟨z, haz, hzx⟩ := exists_lt_lt_of_not_covBy hlt hcov
      have hlt' : (Set.Icc z x).ncard < n := hn ▸ Set.ncard_lt_ncard
        ⟨Set.Icc_subset_Icc_left haz.le, fun hsub ↦ haz.not_ge (hsub ⟨le_rfl, hlt.le⟩).1⟩
      obtain ⟨y, hzy, hyx⟩ := ih _ hlt' rfl hzx
      exact ⟨y, haz.le.trans hzy, hyx⟩

/-- Refinement of lattice congruences on a finite lattice is characterized by inclusion of their
sets of contracted cover relations. -/
theorem le_iff_contractedCovBy {c₁ c₂ : LatticeCon α} :
    c₁ ≤ c₂ ↔ ∀ ⦃x y : α⦄, c₁.ContractedCovBy x y → c₂.ContractedCovBy x y := by
  refine ⟨fun h x y hc ↦ ⟨hc.1, h hc.2⟩, fun h x y hxy ↦ ?_⟩
  rw [← rel_eq_coe, ← r_inf_sup_iff] at hxy ⊢
  exact r_of_le_of_forall_contractedCovBy h _ rfl inf_le_sup hxy

/-- Two lattice congruences on a finite lattice are equal if they contract the same cover
relations. -/
theorem ext_contractedCovBy {c₁ c₂ : LatticeCon α}
    (h : ∀ x y, c₁.ContractedCovBy x y ↔ c₂.ContractedCovBy x y) : c₁ = c₂ :=
  le_antisymm (le_iff_contractedCovBy.mpr fun x y hc ↦ (h x y).mp hc)
    (le_iff_contractedCovBy.mpr fun x y hc ↦ (h x y).mpr hc)

/-- On a finite lattice, an element belongs to `Set.range c.downProj` if and only if none of the
elements it covers is contracted by `c`. -/
theorem mem_range_downProj_iff_forall_covBy (c : LatticeCon α) (x : α) :
    x ∈ Set.range c.downProj ↔ ∀ y, y ⋖ x → ¬ c.ContractedCovBy y x := by
  rw [mem_range_downProj_iff]
  refine ⟨fun hx y hcov hcon ↦ hcov.lt.not_ge (hx ▸ c.downProj_le_of_r hcon.2), fun h ↦ ?_⟩
  refine (c.downProj_le x).eq_of_not_lt fun hlt ↦ ?_
  obtain ⟨y, hdy, hyx⟩ := exists_le_covBy_of_lt _ rfl hlt
  have hry : c.r (c.downProj x) y := c.r_of_le_of_le hdy hyx.le (c.r_downProj x)
  exact h y hyx ⟨hyx, c.trans (c.symm hry) (c.r_downProj x)⟩

end Finite

section Witness

/-- Non-vacuity witness on the four-element Boolean diamond `Bool × Bool`: the kernel congruence
of `LatticeHom.fst` lies strictly between `⊥` and `⊤`, contracts the vertical cover
`(false, false) ⋖ (false, true)`, and leaves the horizontal cover
`(false, false) ⋖ (true, false)` uncontracted. -/
theorem ker_fst_bool_nonvacuous :
    let c := LatticeCon.ker (LatticeHom.fst (α := Bool) (β := Bool))
    ⊥ < c ∧ c < ⊤ ∧
      c.ContractedCovBy (false, false) (false, true) ∧
      (false, false) ⋖ (true, false) ∧
      ¬ c.ContractedCovBy (false, false) (true, false) := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_, ?_, ?_, ?_⟩
  · have hft : (LatticeCon.ker (LatticeHom.fst (α := Bool) (β := Bool))).r
        (false, false) (false, true) := rfl
    rw [← h, r_bot_iff] at hft
    exact Bool.false_ne_true (congr_arg Prod.snd hft)
  · have htf : (⊤ : LatticeCon (Bool × Bool)).r (false, false) (true, false) := trivial
    rw [← h] at htf
    exact Bool.false_ne_true htf
  · exact ⟨Prod.mk_covBy_mk_iff_right.mpr (Bool.covBy_iff.mpr Bool.false_lt_true), rfl⟩
  · exact Prod.mk_covBy_mk_iff_left.mpr (Bool.covBy_iff.mpr Bool.false_lt_true)
  · intro hc
    exact Bool.false_ne_true hc.2

end Witness

end LatticeCon
