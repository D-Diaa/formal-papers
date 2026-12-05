module

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.Composition

/-!
# Disjoint Union of Shelves, Racks, and Quandles

This module constructs the disjoint union `Shelf.DisjointUnion Q` of an indexed family of shelves,
racks, or quandles `Q : ι → Type v`, where elements in the same component act via that component's
operation and elements in distinct components act trivially (`p ◃ q = q`).

## Main declarations
- `Shelf.DisjointUnion`: wrapper around `Σ i, Q i` with `ofVal`, `val`, `equiv`, and standard
  typeclass instances (`Nonempty`, `Inhabited`, `IsEmpty`, `Subsingleton`, `Nontrivial`, `Finite`,
  `Fintype`, `DecidableEq`).
- `Shelf.DisjointUnion.instShelf`, `Shelf.DisjointUnion.instRack`,
  `Shelf.DisjointUnion.instQuandle`: shelf, rack, and quandle structures on `Shelf.DisjointUnion Q`
  with `@[simp]` evaluation lemmas `act_ofVal_same`, `act_ofVal_ne`, `invAct_ofVal_same`, and
  `invAct_ofVal_ne`.
- `Shelf.DisjointUnion.inl`, `Shelf.DisjointUnion.inl_injective`,
  `Shelf.DisjointUnion.hom_ext`, `Shelf.DisjointUnion.desc`, `Shelf.DisjointUnion.map`: canonical
  component embeddings, extensionality, universal descent under cross-component triviality, and
  functoriality.
- `Shelf.DisjointUnion.isTrivial_iff`, `Shelf.DisjointUnion.not_isLatin_of_two_nonempty`,
  `Shelf.DisjointUnion.not_isConnected_of_two_nonempty`: triviality characterization and sharpness
  results showing that any disjoint union with at least two nonempty components fails to be Latin
  or connected.
-/

public section

open scoped Quandles

namespace Shelf

universe u v

/-- Disjoint union of an indexed family of shelves, racks, or quandles `Q : ι → Type v`, equipped
with the componentwise operation inside each summand and the trivial action `p ◃ q = q` across
distinct summands. -/
@[ext]
structure DisjointUnion {ι : Type u} (Q : ι → Type v) where
  /-- Wraps a dependent pair `⟨i, x⟩ : Σ i, Q i` into `Shelf.DisjointUnion Q`. -/
  ofVal ::
  /-- Extracts the component index and element `⟨i, x⟩ : Σ i, Q i`. -/
  val : Σ i, Q i

namespace DisjointUnion

section Core
variable {ι : Type u} {Q : ι → Type v}

/-- Extracting `.val` after `Shelf.DisjointUnion.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : Σ i, Q i) : (ofVal x : DisjointUnion Q).val = x := rfl

/-- Wrapping `p.val` via `Shelf.DisjointUnion.ofVal` recovers `p`. -/
@[simp] theorem ofVal_val (p : DisjointUnion Q) : ofVal p.val = p := rfl

variable (Q) in
/-- Canonical bijection between `Shelf.DisjointUnion Q` and the dependent sum `Σ i, Q i`. -/
@[expose] def equiv : DisjointUnion Q ≃ Σ i, Q i := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Shelf.DisjointUnion.equiv Q`. -/
@[simp, grind =] theorem equiv_apply (p : DisjointUnion Q) : equiv Q p = p.val := rfl

/-- Evaluation of `(Shelf.DisjointUnion.equiv Q).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : Σ i, Q i) : (equiv Q).symm x = ofVal x := rfl

/-- `Shelf.DisjointUnion Q` is nonempty whenever `Σ i, Q i` is nonempty. -/
instance instNonempty [h : Nonempty (Σ i, Q i)] : Nonempty (DisjointUnion Q) := h.map ofVal

/-- `Shelf.DisjointUnion Q` is inhabited whenever `Σ i, Q i` is inhabited. -/
instance instInhabited [Inhabited (Σ i, Q i)] : Inhabited (DisjointUnion Q) := ⟨ofVal default⟩

/-- `Shelf.DisjointUnion Q` is empty whenever `Σ i, Q i` is empty. -/
instance instIsEmpty [IsEmpty (Σ i, Q i)] : IsEmpty (DisjointUnion Q) := (equiv Q).isEmpty

/-- `Shelf.DisjointUnion Q` is a subsingleton whenever `Σ i, Q i` is a subsingleton. -/
instance instSubsingleton [Subsingleton (Σ i, Q i)] : Subsingleton (DisjointUnion Q) :=
  (equiv Q).injective.subsingleton

/-- `Shelf.DisjointUnion Q` is nontrivial whenever `Σ i, Q i` is nontrivial. -/
instance instNontrivial [Nontrivial (Σ i, Q i)] : Nontrivial (DisjointUnion Q) :=
  (equiv Q).symm.injective.nontrivial

/-- `Shelf.DisjointUnion Q` is finite whenever `Σ i, Q i` is finite. -/
instance instFinite [Finite (Σ i, Q i)] : Finite (DisjointUnion Q) :=
  Finite.of_equiv (Σ i, Q i) (equiv Q).symm

/-- `Shelf.DisjointUnion Q` carries a canonical `Fintype` structure whenever `Σ i, Q i` does. -/
instance instFintype [Fintype (Σ i, Q i)] : Fintype (DisjointUnion Q) :=
  Fintype.ofEquiv (Σ i, Q i) (equiv Q).symm

/-- `Shelf.DisjointUnion Q` inherits decidable equality from `Σ i, Q i`. -/
instance instDecidableEq [DecidableEq (Σ i, Q i)] : DecidableEq (DisjointUnion Q) :=
  (equiv Q).decidableEq
end Core

section Algebraic
variable {ι : Type u} {Q : ι → Type v}

/-- Shelf structure on `Shelf.DisjointUnion Q`: `p ◃ q` acts within a common component and fixes
`q` whenever `p` and `q` lie in distinct components. -/
noncomputable instance instShelf [∀ i, Shelf (Q i)] : Shelf (DisjointUnion Q) where
  act p q := ofVal (@dite (Σ m, Q m) (p.val.1 = q.val.1) (Classical.propDecidable _)
    (fun h ↦ ⟨q.val.1, (h ▸ p.val.2) ◃ q.val.2⟩) (fun _ ↦ q.val))
  self_distrib {p q r} := by
    let actD (a b : DisjointUnion Q) : DisjointUnion Q :=
      ofVal (@dite (Σ m, Q m) (a.val.1 = b.val.1) (Classical.propDecidable _)
        (fun h ↦ ⟨b.val.1, (h ▸ a.val.2) ◃ b.val.2⟩) (fun _ ↦ b.val))
    have hsame : ∀ (i : ι) (x y : Q i),
        actD (ofVal ⟨i, x⟩) (ofVal ⟨i, y⟩) = ofVal ⟨i, x ◃ y⟩ :=
      fun _ _ _ ↦ congrArg ofVal (dite_eq_left rfl)
    have hne : ∀ {i j : ι} (hij : i ≠ j) (x : Q i) (y : Q j),
        actD (ofVal ⟨i, x⟩) (ofVal ⟨j, y⟩) = ofVal ⟨j, y⟩ :=
      fun hij _ _ ↦ congrArg ofVal (dite_eq_right hij)
    change actD p (actD q r) = actD (actD p q) (actD p r)
    rcases p with ⟨⟨i, x⟩⟩; rcases q with ⟨⟨j, y⟩⟩; rcases r with ⟨⟨k, z⟩⟩
    by_cases hij : i = j <;> by_cases hik : i = k
    · subst hij; subst hik; simp only [hsame]; rw [Shelf.self_distrib]
    · subst hij; simp only [hsame, hne hik]
    · subst hik; have hji : j ≠ i := fun h ↦ hij h.symm; simp only [hsame, hne hij, hne hji]
    · by_cases hjk : j = k
      · subst hjk; simp only [hsame, hne hij]
      · simp only [hne hij, hne hik, hne hjk]

/-- Forward shelf action on `Shelf.DisjointUnion Q` within the same component `i`. -/
@[simp] theorem act_ofVal_same [∀ i, Shelf (Q i)] (i : ι) (x y : Q i) :
    (ofVal ⟨i, x⟩ : DisjointUnion Q) ◃ ofVal ⟨i, y⟩ = ofVal ⟨i, x ◃ y⟩ :=
  congrArg ofVal (dite_eq_left rfl)

/-- Forward shelf action on `Shelf.DisjointUnion Q` across distinct components `i ≠ j`. -/
@[simp] theorem act_ofVal_ne [∀ i, Shelf (Q i)] {i j : ι} (hij : i ≠ j) (x : Q i) (y : Q j) :
    (ofVal ⟨i, x⟩ : DisjointUnion Q) ◃ ofVal ⟨j, y⟩ = ofVal ⟨j, y⟩ :=
  congrArg ofVal (dite_eq_right hij)

/-- Rack structure on `Shelf.DisjointUnion Q`, with inverse left action `p ◃⁻¹ q` acting within a
common component and fixing `q` across distinct components. -/
noncomputable instance instRack [∀ i, Rack (Q i)] : Rack (DisjointUnion Q) where
  invAct p q := ofVal (@dite (Σ m, Q m) (p.val.1 = q.val.1) (Classical.propDecidable _)
    (fun h ↦ ⟨q.val.1, (h ▸ p.val.2) ◃⁻¹ q.val.2⟩) (fun _ ↦ q.val))
  left_inv p q := by
    rcases p with ⟨⟨i, x⟩⟩; rcases q with ⟨⟨j, y⟩⟩
    by_cases hij : i = j
    · subst hij; rw [act_ofVal_same]
      exact (congrArg ofVal (dite_eq_left rfl)).trans (congrArg (fun z ↦ ofVal ⟨i, z⟩)
        (Rack.left_inv x y))
    · rw [act_ofVal_ne hij]; exact congrArg ofVal (dite_eq_right hij)
  right_inv p q := by
    rcases p with ⟨⟨i, x⟩⟩; rcases q with ⟨⟨j, y⟩⟩
    by_cases hij : i = j
    · subst hij
      change ofVal ⟨i, x⟩ ◃ ofVal (@dite (Σ m, Q m) (i = i) (Classical.propDecidable _)
        (fun h ↦ ⟨i, (h ▸ x) ◃⁻¹ y⟩) (fun _ ↦ ⟨i, y⟩)) = ofVal ⟨i, y⟩
      rw [dite_eq_left rfl, act_ofVal_same, Rack.right_inv]
    · change ofVal ⟨i, x⟩ ◃ ofVal (@dite (Σ m, Q m) (i = j) (Classical.propDecidable _)
        (fun h ↦ ⟨j, (h ▸ x) ◃⁻¹ y⟩) (fun _ ↦ ⟨j, y⟩)) = ofVal ⟨j, y⟩
      rw [dite_eq_right hij, act_ofVal_ne hij]

/-- Inverse rack action on `Shelf.DisjointUnion Q` within the same component `i`. -/
@[simp] theorem invAct_ofVal_same [∀ i, Rack (Q i)] (i : ι) (x y : Q i) :
    (ofVal ⟨i, x⟩ : DisjointUnion Q) ◃⁻¹ ofVal ⟨i, y⟩ = ofVal ⟨i, x ◃⁻¹ y⟩ :=
  congrArg ofVal (dite_eq_left rfl)

/-- Inverse rack action on `Shelf.DisjointUnion Q` across distinct components `i ≠ j`. -/
@[simp] theorem invAct_ofVal_ne [∀ i, Rack (Q i)] {i j : ι} (hij : i ≠ j) (x : Q i) (y : Q j) :
    (ofVal ⟨i, x⟩ : DisjointUnion Q) ◃⁻¹ ofVal ⟨j, y⟩ = ofVal ⟨j, y⟩ :=
  congrArg ofVal (dite_eq_right hij)

/-- Quandle structure on `Shelf.DisjointUnion Q` induced by quandle structures on each `Q i`. -/
noncomputable instance instQuandle [∀ i, Quandle (Q i)] : Quandle (DisjointUnion Q) where
  fix {p} := by rcases p with ⟨⟨i, x⟩⟩; rw [act_ofVal_same, Quandle.fix]
end Algebraic

section Morphisms
variable {ι : Type u} {Q : ι → Type v}

/-- Canonical component embedding `Q i →◃ Shelf.DisjointUnion Q` for `i : ι`. -/
@[expose] noncomputable def inl [∀ i, Shelf (Q i)] (i : ι) : Q i →◃ DisjointUnion Q where
  toFun x := ofVal ⟨i, x⟩
  map_act' {x y} := (act_ofVal_same i x y).symm

/-- Evaluation of the canonical component embedding `Shelf.DisjointUnion.inl i`. -/
@[simp, grind =] theorem inl_apply [∀ i, Shelf (Q i)] (i : ι) (x : Q i) :
    inl (Q := Q) i x = ofVal ⟨i, x⟩ := rfl

/-- Each canonical component embedding `Shelf.DisjointUnion.inl i` is injective. -/
theorem inl_injective [∀ i, Shelf (Q i)] (i : ι) : Function.Injective (inl (Q := Q) i) := by
  intro x y h; exact eq_of_heq (Sigma.ext_iff.mp (ofVal.inj h)).2

/-- Extensionality for shelf homomorphisms out of `Shelf.DisjointUnion Q` on component
embeddings `Shelf.DisjointUnion.inl i`. -/
theorem hom_ext [∀ i, Shelf (Q i)] {S : Type*} [Shelf S] {f g : DisjointUnion Q →◃ S}
    (h : ∀ i, f.comp (inl i) = g.comp (inl i)) : f = g := by
  ext ⟨⟨i, x⟩⟩; exact DFunLike.congr_fun (h i) x

/-- Universal descent out of `Shelf.DisjointUnion Q` for a family of shelf homomorphisms
`f i : Q i →◃ S` whose images act trivially across distinct indices (`f i x ◃ f j y = f j y`). -/
@[expose] def desc [∀ i, Shelf (Q i)] {S : Type*} [Shelf S] (f : ∀ i, Q i →◃ S)
    (hcross : ∀ {i j : ι}, i ≠ j → ∀ (x : Q i) (y : Q j), f i x ◃ f j y = f j y) :
    DisjointUnion Q →◃ S where
  toFun p := f p.val.1 p.val.2
  map_act' {p q} := by
    rcases p with ⟨⟨i, x⟩⟩; rcases q with ⟨⟨j, y⟩⟩
    by_cases hij : i = j
    · subst hij; rw [act_ofVal_same]; exact (f i).map_act
    · rw [act_ofVal_ne hij]; exact (hcross hij x y).symm

/-- Evaluation of `Shelf.DisjointUnion.desc f hcross`. -/
@[simp, grind =] theorem desc_apply [∀ i, Shelf (Q i)] {S : Type*} [Shelf S]
    (f : ∀ i, Q i →◃ S)
    (hcross : ∀ {i j : ι}, i ≠ j → ∀ (x : Q i) (y : Q j), f i x ◃ f j y = f j y)
    (i : ι) (x : Q i) : desc f hcross (ofVal ⟨i, x⟩) = f i x := rfl

/-- Composition of `Shelf.DisjointUnion.desc f hcross` with `Shelf.DisjointUnion.inl i` recovers
`f i`. -/
@[simp] theorem desc_comp_inl [∀ i, Shelf (Q i)] {S : Type*} [Shelf S]
    (f : ∀ i, Q i →◃ S)
    (hcross : ∀ {i j : ι}, i ≠ j → ∀ (x : Q i) (y : Q j), f i x ◃ f j y = f j y)
    (i : ι) : (desc f hcross).comp (inl i) = f i := by ext x; rfl

/-- Functorial action of `Shelf.DisjointUnion` on an indexed family of shelf homomorphisms. -/
@[expose] noncomputable def map {R : ι → Type*} [∀ i, Shelf (Q i)] [∀ i, Shelf (R i)]
    (f : ∀ i, Q i →◃ R i) : DisjointUnion Q →◃ DisjointUnion R where
  toFun p := ofVal ⟨p.val.1, f p.val.1 p.val.2⟩
  map_act' {p q} := by
    rcases p with ⟨⟨i, x⟩⟩; rcases q with ⟨⟨j, y⟩⟩
    by_cases hij : i = j
    · subst hij; rw [act_ofVal_same, act_ofVal_same]
      exact congrArg (fun z ↦ ofVal ⟨i, z⟩) (f i).map_act
    · rw [act_ofVal_ne hij, act_ofVal_ne hij]

/-- Evaluation of `Shelf.DisjointUnion.map f`. -/
@[simp, grind =] theorem map_apply {R : ι → Type*} [∀ i, Shelf (Q i)] [∀ i, Shelf (R i)]
    (f : ∀ i, Q i →◃ R i) (i : ι) (x : Q i) :
    map f (ofVal ⟨i, x⟩) = ofVal ⟨i, f i x⟩ := rfl
end Morphisms

section Properties
variable {ι : Type u} {Q : ι → Type v}

/-- A disjoint union `Shelf.DisjointUnion Q` is trivial if and only if every component `Q i` is
trivial. -/
theorem isTrivial_iff [∀ i, Shelf (Q i)] :
    Shelf.IsTrivial (DisjointUnion Q) ↔ ∀ i, Shelf.IsTrivial (Q i) := by
  simp only [Shelf.isTrivial_iff]
  refine ⟨fun h i x y ↦ ?_, fun h p q ↦ ?_⟩
  · have hxy := h (ofVal ⟨i, x⟩) (ofVal ⟨i, y⟩)
    rw [act_ofVal_same] at hxy
    exact eq_of_heq (Sigma.ext_iff.mp (ofVal.inj hxy)).2
  · rcases p with ⟨⟨i, x⟩⟩; rcases q with ⟨⟨j, y⟩⟩
    by_cases hij : i = j
    · subst hij; simp [h i x y]
    · simp [hij]

/-- Any disjoint union `Shelf.DisjointUnion Q` with at least two nonempty components `Q i` and
`Q j` (`i ≠ j`) fails to be Latin, even when every component is Latin. -/
theorem not_isLatin_of_two_nonempty [∀ i, Shelf (Q i)] {i j : ι} (hij : i ≠ j)
    [Nonempty (Q i)] [Nonempty (Q j)] : ¬ Shelf.IsLatin (DisjointUnion Q) := by
  intro h; obtain ⟨a⟩ := ‹Nonempty (Q i)›; obtain ⟨y⟩ := ‹Nonempty (Q j)›
  obtain ⟨p, hp⟩ := (Shelf.isLatin_iff.mp h (inl j y)).2 (inl i a)
  rcases p with ⟨⟨k, z⟩⟩
  by_cases hkj : k = j
  · subst hkj; simp only [inl_apply, act_ofVal_same] at hp
    exact hij (Sigma.ext_iff.mp (ofVal.inj hp)).1.symm
  · simp only [inl_apply, act_ofVal_ne hkj] at hp
    exact hij (Sigma.ext_iff.mp (ofVal.inj hp)).1.symm

private theorem val_fst_innerAutSubgroup_smul [∀ i, Rack (Q i)]
    (g : Rack.innerAutSubgroup (DisjointUnion Q)) (q : DisjointUnion Q) :
    (g • q).val.1 = q.val.1 := by
  rcases g with ⟨g, hg⟩; change (g q).val.1 = q.val.1
  induction hg using Subgroup.closure_induction generalizing q with
  | mem u hu =>
    obtain ⟨⟨⟨i, x⟩⟩, rfl⟩ := hu; rcases q with ⟨⟨j, y⟩⟩
    by_cases hij : i = j
    · subst hij; simp [Rack.innerAut_apply]
    · simp [Rack.innerAut_apply, hij]
  | one => rfl
  | mul u v _ _ ihu ihv => simp only [ShelfEquiv.mul_apply]; rw [ihu (v q), ihv q]
  | inv u _ ihu => rw [← ihu (u⁻¹ q), ShelfEquiv.apply_inv_self]

/-- Any disjoint union `Shelf.DisjointUnion Q` with at least two nonempty components `Q i` and
`Q j` (`i ≠ j`) fails to be connected, even when every component is connected. -/
theorem not_isConnected_of_two_nonempty [∀ i, Rack (Q i)] {i j : ι} (hij : i ≠ j)
    [Nonempty (Q i)] [Nonempty (Q j)] : ¬ Rack.IsConnected (DisjointUnion Q) := by
  intro h; obtain ⟨a⟩ := ‹Nonempty (Q i)›; obtain ⟨y⟩ := ‹Nonempty (Q j)›
  obtain ⟨g, hg⟩ := (Rack.isConnected_iff.mp h).2 (inl i a) (inl j y)
  have h1 := val_fst_innerAutSubgroup_smul g (inl i a)
  rw [hg] at h1; exact hij h1.symm

end Properties

end DisjointUnion

end Shelf

end
