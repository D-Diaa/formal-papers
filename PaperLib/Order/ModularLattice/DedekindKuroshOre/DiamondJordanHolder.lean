module

public import PaperLib.Order.Lattice.ModularIntervalLength
public import PaperLib.Order.ModularLattice.DedekindJordanHolder.DedekindKuroshOre

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Cover
import Mathlib.Order.Height
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.JordanHolder
import Mathlib.Order.ModularLattice
import Mathlib.Order.RelSeries
import Mathlib.Order.Sublattice

/-!
# Modularity Closure, Interval Projectivity, Jordan–Hölder Covering Chains,
# and Birkhoff Distributive Uniqueness

This module complements `PaperLib.Order.ModularLattice.DedekindJordanHolder.DedekindKuroshOre`
under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers (`IsModularLattice`,
`Sublattice`, `PentagonN5`, `Set.Icc`, `OrderIso`, `RelSeries`, `CovBy`, `PaperLib.Order.rank`,
`Order.intervalLength`, `FiniteDimensionalOrder`, `JordanHolderLattice`, `SupIrred`,
`OrderTheory.ClosureModular.diamondIsoIntervals`,
`OrderTheory.ClosureModular.zassenhausButterflyIntervals`,
`OrderTheory.ClosureModular.IsIrredundantSupIrredDecomp`):

1. **Dedekind's Forbidden-Pentagon Theorem and Modularity Closure**: characterizations via
   `PentagonN5` sublattices, injective lattice homomorphisms, and strict modular-failure
   witnesses, together with closure under order duality, binary/`Pi` products, sublattices,
   closed intervals, and surjective `LatticeHom` images.
2. **Diamond Covering and Interval Perspectivity / Projectivity**: covering preservation for
   `diamondIsoIntervals`, up- and down-perspectivity and projectivity equivalence preserving
   `OrderIso` and `Order.intervalLength`, and two-step projectivity of the Zassenhaus butterfly
   intervals.
3. **Birkhoff Covering Laws, `modularJordanHolderLattice`, and Projectivity Equivalence**:
   upper/lower covering laws, `modularJordanHolderLattice`, Jordan–Hölder projectivity of covering
   chains, and `modularLattice_jordanHolder_rankFunction`.
4. **Irredundant Decomposition API and Birkhoff's Uniqueness Theorem**: proper-subset
   characterization and empty/singleton API for `IsIrredundantSupIrredDecomp`, the Kurosh–Ore
   cardinality bound against arbitrary join-irreducible decompositions, and Birkhoff's uniqueness
   theorem for distributive lattices.
-/

public section

namespace Order.BourbakiModularScott

open OrderTheory.ClosureModular Set

/-! ### Section 1: Dedekind's Forbidden-Pentagon Theorem and Modularity Closure -/

/-- **Dedekind's Forbidden-Pentagon Theorem**: a lattice `L` is modular if and only if it has no
sublattice order-isomorphic to `PentagonN5`. -/
theorem modularLattice_iff_noPentagonN5 (L : Type*) [Lattice L] :
    IsModularLattice L ↔ ¬ ∃ S : Sublattice L, Nonempty (S ≃o PentagonN5) :=
  dedekind_modular_iff_noPentagonN5 L

/-- A lattice `L` is modular if and only if it admits no injective lattice homomorphism from
`PentagonN5`. -/
theorem modularLattice_iff_no_injective_latticeHom_pentagonN5 (L : Type*) [Lattice L] :
    IsModularLattice L ↔ ¬ ∃ f : LatticeHom PentagonN5 L, Function.Injective f := by
  rw [IsModularLattice.iff_isEmpty_latticeHom_pentagonN5 L]
  exact ⟨fun h ⟨f, hf⟩ ↦ h.false ⟨f, hf⟩, fun h ↦ ⟨fun ⟨f, hf⟩ ↦ h ⟨f, hf⟩⟩⟩

/-- A lattice `L` is modular if and only if it contains no strict modular-failure witness
`x < z` with `x ⊔ (y ⊓ z) < (x ⊔ y) ⊓ z`. -/
theorem modularLattice_iff_no_modularFailureWitness (L : Type*) [Lattice L] :
    IsModularLattice L ↔ ¬ ∃ x y z : L, x < z ∧ x ⊔ (y ⊓ z) < (x ⊔ y) ⊓ z := by
  constructor
  · rintro hMod ⟨x, y, z, hxz, hlt⟩
    exact not_lt_of_ge (sup_inf_le_assoc_of_le y hxz.le) hlt
  · intro hno
    refine ⟨fun {x} y {z} hxz ↦ ?_⟩
    by_cases heq : x = z
    · subst heq; simp
    · have hge : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
        sup_le (le_inf le_sup_left hxz) (inf_le_inf_right z le_sup_right)
      by_contra hnot
      exact hno ⟨x, y, z, lt_of_le_of_ne hxz heq, lt_of_le_of_ne hge (fun h ↦ hnot h.ge)⟩

/-- Modularity is self-dual: a lattice `L` is modular if and only if its order dual `Lᵒᵈ` is
modular. -/
theorem isModularLattice_iff_dual (L : Type*) [Lattice L] :
    IsModularLattice L ↔ IsModularLattice Lᵒᵈ := by
  refine ⟨fun _ ↦ inferInstance, fun hdual ↦ ⟨fun {x} y {z} hxz ↦ ?_⟩⟩
  have h2 : z ⊓ (y ⊔ x) ≤ (z ⊓ y) ⊔ x :=
    @sup_inf_le_assoc_of_le Lᵒᵈ _ hdual (OrderDual.toDual z) (OrderDual.toDual x)
      (OrderDual.toDual y) hxz
  simpa [sup_comm, inf_comm] using h2

/-- Binary products of modular lattices are modular. -/
theorem isModularLattice_prod {L M : Type*} [Lattice L] [Lattice M]
    [IsModularLattice L] [IsModularLattice M] :
    IsModularLattice (L × M) :=
  ⟨fun {_} y {_} hxz ↦
    ⟨sup_inf_le_assoc_of_le y.1 hxz.1, sup_inf_le_assoc_of_le y.2 hxz.2⟩⟩

/-- A binary product of nonempty lattices is modular if and only if both factors are modular. -/
theorem isModularLattice_prod_iff (L M : Type*) [Lattice L] [Lattice M]
    [Nonempty L] [Nonempty M] :
    IsModularLattice (L × M) ↔ IsModularLattice L ∧ IsModularLattice M := by
  constructor
  · intro hProd
    obtain ⟨m₀⟩ := ‹Nonempty M›
    obtain ⟨l₀⟩ := ‹Nonempty L›
    refine ⟨⟨fun {x} y {z} hxz ↦ ?_⟩, ⟨fun {x} y {z} hxz ↦ ?_⟩⟩
    · exact (@sup_inf_le_assoc_of_le (L × M) _ hProd (x, m₀) (z, m₀) (y, m₀) ⟨hxz, le_rfl⟩).1
    · exact (@sup_inf_le_assoc_of_le (L × M) _ hProd (l₀, x) (l₀, z) (l₀, y) ⟨le_rfl, hxz⟩).2
  · rintro ⟨_, _⟩
    exact isModularLattice_prod

/-- Arbitrary dependent products of modular lattices are modular. -/
theorem isModularLattice_pi {ι : Type*} {L : ι → Type*}
    [∀ i, Lattice (L i)] [∀ i, IsModularLattice (L i)] :
    IsModularLattice (∀ i, L i) :=
  ⟨fun {_} y {_} hxz i ↦ sup_inf_le_assoc_of_le (y i) (hxz i)⟩

/-- An arbitrary product of nonempty lattices is modular if and only if every coordinate lattice
is modular. -/
theorem isModularLattice_pi_iff {ι : Type*} (L : ι → Type*)
    [∀ i, Lattice (L i)] [∀ i, Nonempty (L i)] :
    IsModularLattice (∀ i, L i) ↔ ∀ i, IsModularLattice (L i) := by
  classical
  constructor
  · intro hPi i
    let base : ∀ j, L j := fun j ↦ Classical.arbitrary (L j)
    refine ⟨fun {x} y {z} hxz ↦ ?_⟩
    let ux : ∀ j, L j := Function.update base i x
    let uy : ∀ j, L j := Function.update base i y
    let uz : ∀ j, L j := Function.update base i z
    have hle : ux ≤ uz := by
      intro j
      by_cases hj : j = i
      · subst hj
        simpa [ux, uz] using hxz
      · simp [ux, uz, hj]
    have h := @sup_inf_le_assoc_of_le (∀ j, L j) _ hPi ux uz uy hle i
    simpa [ux, uy, uz] using h
  · intro h
    exact isModularLattice_pi

/-- Every sublattice of a modular lattice is modular. -/
theorem isModularLattice_sublattice {L : Type*} [Lattice L] [IsModularLattice L]
    (S : Sublattice L) : IsModularLattice S :=
  ⟨fun {_} y {_} hxz ↦ sup_inf_le_assoc_of_le (y : L) hxz⟩

/-- Every closed interval `Set.Icc a b` of a modular lattice is modular. -/
theorem isModularLattice_icc {L : Type*} [Lattice L] [IsModularLattice L] (a b : L) :
    IsModularLattice (Set.Icc a b) :=
  inferInstance

/-- Modularity passes to homomorphic images under surjective lattice homomorphisms. -/
theorem IsModularLattice.of_surjective_latticeHom {L M : Type*} [Lattice L] [Lattice M]
    [IsModularLattice L] (f : LatticeHom L M) (hf : Function.Surjective f) :
    IsModularLattice M := by
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  obtain ⟨c, rfl⟩ := hf z
  have hfac : f (a ⊓ c) = f a := by
    rw [map_inf, inf_eq_left.mpr hxz]
  have hmod : ((a ⊓ c) ⊔ b) ⊓ c ≤ (a ⊓ c) ⊔ (b ⊓ c) :=
    sup_inf_le_assoc_of_le b inf_le_right
  have hmap : f (((a ⊓ c) ⊔ b) ⊓ c) ≤ f ((a ⊓ c) ⊔ (b ⊓ c)) := OrderHomClass.mono f hmod
  simpa [map_inf, map_sup, hfac] using hmap

/-! ### Section 2: Diamond Covering and Interval Perspectivity / Projectivity -/

private lemma icc_covBy_iff_coe {L : Type*} [PartialOrder L] {u v : L}
    {x y : Set.Icc u v} : x ⋖ y ↔ (x : L) ⋖ (y : L) := by
  constructor
  · intro h
    refine ⟨h.1, fun c hxc hcy ↦ ?_⟩
    have hc : c ∈ Set.Icc u v := Set.mem_Icc.mpr ⟨le_trans x.2.1 hxc.le, le_trans hcy.le y.2.2⟩
    exact h.2 (show x < ⟨c, hc⟩ from hxc) (show ⟨c, hc⟩ < y from hcy)
  · intro h
    exact ⟨h.1, fun c hxc hcy ↦ h.2 hxc hcy⟩

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {x y : α} : e x ⋖ e y ↔ x ⋖ y := by
  constructor
  · intro h
    refine ⟨e.lt_iff_lt.mp h.1, fun c hxc hcy ↦ h.2 (e.lt_iff_lt.mpr hxc) (e.lt_iff_lt.mpr hcy)⟩
  · intro h
    refine ⟨e.lt_iff_lt.mpr h.1, fun c hxc hcy ↦ ?_⟩
    have h1 : x < e.symm c := by simpa using (e.symm.lt_iff_lt.mpr hxc)
    have h2 : e.symm c < y := by simpa using (e.symm.lt_iff_lt.mpr hcy)
    exact h.2 h1 h2

/-- The forward diamond isomorphism `diamondIsoIntervals a b` preserves and reflects covering
relations inside `[a ⊓ b, a]`. -/
theorem diamondIsoIntervals_covBy_iff {L : Type*} [Lattice L] [IsModularLattice L]
    (a b : L) {x y : Set.Icc (a ⊓ b) a} :
    (x : L) ⋖ (y : L) ↔ (x : L) ⊔ b ⋖ (y : L) ⊔ b := by
  have h1 : x ⋖ y ↔ diamondIsoIntervals a b x ⋖ diamondIsoIntervals a b y :=
    (orderIso_covBy_iff (diamondIsoIntervals a b)).symm
  rw [icc_covBy_iff_coe, icc_covBy_iff_coe] at h1
  simpa only [diamondIsoIntervals_apply] using h1

/-- The inverse diamond isomorphism `(diamondIsoIntervals a b).symm` preserves and reflects
covering relations inside `[b, a ⊔ b]`. -/
theorem diamondIsoIntervals_symm_covBy_iff {L : Type*} [Lattice L] [IsModularLattice L]
    (a b : L) {u v : Set.Icc b (a ⊔ b)} :
    (u : L) ⋖ (v : L) ↔ a ⊓ (u : L) ⋖ a ⊓ (v : L) := by
  have h1 : u ⋖ v ↔
      (diamondIsoIntervals a b).symm u ⋖ (diamondIsoIntervals a b).symm v :=
    (orderIso_covBy_iff (diamondIsoIntervals a b).symm).symm
  rw [icc_covBy_iff_coe, icc_covBy_iff_coe] at h1
  simpa only [diamondIsoIntervals_symm_apply] using h1

/-- Up-perspectivity of closed intervals: `[p.1, p.2]` transposes upward to `[q.1, q.2]` when
`p.2 ⊓ q.1 = p.1` and `p.2 ⊔ q.1 = q.2`. -/
def IsUpPerspective {L : Type*} [Lattice L] (p q : L × L) : Prop :=
  p.2 ⊓ q.1 = p.1 ∧ p.2 ⊔ q.1 = q.2

/-- Characterization of `IsUpPerspective`. -/
theorem isUpPerspective_iff {L : Type*} [Lattice L] (p q : L × L) :
    IsUpPerspective p q ↔ p.2 ⊓ q.1 = p.1 ∧ p.2 ⊔ q.1 = q.2 :=
  Iff.rfl

/-- Down-perspectivity of closed intervals: `[p.1, p.2]` transposes downward to `[q.1, q.2]` when
`[q.1, q.2]` is up-perspective to `[p.1, p.2]`. -/
def IsDownPerspective {L : Type*} [Lattice L] (p q : L × L) : Prop :=
  IsUpPerspective q p

/-- Characterization of `IsDownPerspective`. -/
theorem isDownPerspective_iff {L : Type*} [Lattice L] (p q : L × L) :
    IsDownPerspective p q ↔ q.2 ⊓ p.1 = q.1 ∧ q.2 ⊔ p.1 = p.2 :=
  Iff.rfl

/-- Two intervals are perspective if one is up-perspective or down-perspective to the other. -/
def IsPerspective {L : Type*} [Lattice L] (p q : L × L) : Prop :=
  IsUpPerspective p q ∨ IsDownPerspective p q

/-- Characterization of `IsPerspective`. -/
theorem isPerspective_iff {L : Type*} [Lattice L] (p q : L × L) :
    IsPerspective p q ↔ IsUpPerspective p q ∨ IsDownPerspective p q :=
  Iff.rfl

/-- Perspectivity is symmetric. -/
theorem IsPerspective.symm {L : Type*} [Lattice L] {p q : L × L} (h : IsPerspective p q) :
    IsPerspective q p :=
  h.elim Or.inr Or.inl

/-- Every diamond transposition pair `(a ⊓ b, a)` and `(b, a ⊔ b)` is up-perspective. -/
theorem isUpPerspective_diamond {L : Type*} [Lattice L] (a b : L) :
    IsUpPerspective (a ⊓ b, a) (b, a ⊔ b) :=
  ⟨rfl, rfl⟩

/-- Every diamond transposition pair `(a ⊓ b, a)` and `(b, a ⊔ b)` is perspective. -/
theorem isPerspective_diamond {L : Type*} [Lattice L] (a b : L) :
    IsPerspective (a ⊓ b, a) (b, a ⊔ b) :=
  Or.inl (isUpPerspective_diamond a b)

/-- Projectivity of closed intervals is the equivalence relation generated by perspectivity. -/
def IsProjective {L : Type*} [Lattice L] (p q : L × L) : Prop :=
  Relation.EqvGen IsPerspective p q

/-- Characterization of `IsProjective`. -/
theorem isProjective_iff {L : Type*} [Lattice L] (p q : L × L) :
    IsProjective p q ↔ Relation.EqvGen IsPerspective p q :=
  Iff.rfl

/-- Reflexivity of interval projectivity. -/
theorem IsProjective.refl {L : Type*} [Lattice L] (p : L × L) : IsProjective p p :=
  Relation.EqvGen.refl p

/-- Symmetry of interval projectivity. -/
theorem IsProjective.symm {L : Type*} [Lattice L] {p q : L × L} (h : IsProjective p q) :
    IsProjective q p :=
  Relation.EqvGen.symm p q h

/-- Transitivity of interval projectivity. -/
theorem IsProjective.trans {L : Type*} [Lattice L] {p q r : L × L}
    (hpq : IsProjective p q) (hqr : IsProjective q r) : IsProjective p r :=
  Relation.EqvGen.trans p q r hpq hqr

/-- Projectivity is an equivalence relation on `L × L`. -/
theorem IsProjective.equivalence (L : Type*) [Lattice L] :
    Equivalence (IsProjective (L := L)) :=
  ⟨IsProjective.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Perspective intervals are projective. -/
theorem IsPerspective.isProjective {L : Type*} [Lattice L] {p q : L × L}
    (h : IsPerspective p q) : IsProjective p q :=
  Relation.EqvGen.rel p q h

/-- Up-perspective intervals in a modular lattice are order-isomorphic via
`diamondIsoIntervals`. -/
theorem IsUpPerspective.nonempty_orderIso {L : Type*} [Lattice L] [IsModularLattice L]
    {p q : L × L} (h : IsUpPerspective p q) :
    Nonempty (Set.Icc p.1 p.2 ≃o Set.Icc q.1 q.2) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rcases h with ⟨h1, h2⟩
  dsimp at h1 h2
  subst h1
  subst h2
  exact ⟨diamondIsoIntervals b c⟩

/-- Projective intervals in a modular lattice are order-isomorphic. -/
theorem IsProjective.nonempty_orderIso {L : Type*} [Lattice L] [IsModularLattice L]
    {p q : L × L} (h : IsProjective p q) :
    Nonempty (Set.Icc p.1 p.2 ≃o Set.Icc q.1 q.2) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with hup | hdown
    · exact hup.nonempty_orderIso
    · obtain ⟨e⟩ := hdown.nonempty_orderIso
      exact ⟨e.symm⟩
  | refl x =>
    exact ⟨OrderIso.refl _⟩
  | symm x y _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e.symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

/-- Projective intervals in a modular lattice have equal `Order.intervalLength`. -/
theorem IsProjective.intervalLength_eq {L : Type*} [Lattice L] [IsModularLattice L]
    {p q : L × L} (h : IsProjective p q) :
    Order.intervalLength p.1 p.2 = Order.intervalLength q.1 q.2 := by
  obtain ⟨e⟩ := h.nonempty_orderIso
  rw [Order.intervalLength_def, Order.intervalLength_def, Order.krullDim_eq_of_orderIso e]

private lemma butterfly_left_inf {L : Type*} [Lattice L] [IsModularLattice L]
    {a₁ a₂ b₁ b₂ : L} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₂ ⊓ b₂) ⊓ (a₁ ⊔ (a₂ ⊓ b₁)) = (a₁ ⊓ b₂) ⊔ (a₂ ⊓ b₁) := by
  have hle : a₂ ⊓ b₁ ≤ a₂ ⊓ b₂ := inf_le_inf_left a₂ hb
  have hmod : ((a₂ ⊓ b₁) ⊔ a₁) ⊓ (a₂ ⊓ b₂) = (a₂ ⊓ b₁) ⊔ (a₁ ⊓ (a₂ ⊓ b₂)) :=
    sup_inf_assoc_of_le a₁ hle
  have h1 : a₁ ⊓ (a₂ ⊓ b₂) = a₁ ⊓ b₂ := by
    rw [← inf_assoc, inf_eq_left.mpr ha]
  calc
    (a₂ ⊓ b₂) ⊓ (a₁ ⊔ (a₂ ⊓ b₁))
        = ((a₂ ⊓ b₁) ⊔ a₁) ⊓ (a₂ ⊓ b₂) := by rw [inf_comm, sup_comm]
    _ = (a₂ ⊓ b₁) ⊔ (a₁ ⊓ (a₂ ⊓ b₂)) := hmod
    _ = (a₁ ⊓ b₂) ⊔ (a₂ ⊓ b₁) := by rw [h1, sup_comm]

private lemma butterfly_left_sup {L : Type*} [Lattice L]
    {a₁ a₂ b₁ b₂ : L} (hb : b₁ ≤ b₂) :
    (a₂ ⊓ b₂) ⊔ (a₁ ⊔ (a₂ ⊓ b₁)) = a₁ ⊔ (a₂ ⊓ b₂) := by
  have hle : a₂ ⊓ b₁ ≤ a₂ ⊓ b₂ := inf_le_inf_left a₂ hb
  calc
    (a₂ ⊓ b₂) ⊔ (a₁ ⊔ (a₂ ⊓ b₁))
        = a₁ ⊔ ((a₂ ⊓ b₂) ⊔ (a₂ ⊓ b₁)) := by rw [sup_left_comm]
    _ = a₁ ⊔ (a₂ ⊓ b₂) := by rw [sup_eq_left.mpr hle]

private lemma butterfly_right_inf {L : Type*} [Lattice L] [IsModularLattice L]
    {a₁ a₂ b₁ b₂ : L} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₂ ⊓ b₂) ⊓ (b₁ ⊔ (a₁ ⊓ b₂)) = (a₁ ⊓ b₂) ⊔ (a₂ ⊓ b₁) := by
  have h := butterfly_left_inf hb ha
  simpa [inf_comm, sup_comm] using h

private lemma butterfly_right_sup {L : Type*} [Lattice L]
    {a₁ a₂ b₁ b₂ : L} (ha : a₁ ≤ a₂) :
    (a₂ ⊓ b₂) ⊔ (b₁ ⊔ (a₁ ⊓ b₂)) = b₁ ⊔ (a₂ ⊓ b₂) := by
  have h := butterfly_left_sup (a₁ := b₁) (a₂ := b₂) (b₁ := a₁) (b₂ := a₂) ha
  simpa [inf_comm] using h

/-- The two butterfly intervals of `zassenhausButterflyIntervals ha hb` are projective in two
perspectivity steps through `[(a₁ ⊓ b₂) ⊔ (a₂ ⊓ b₁), a₂ ⊓ b₂]`. -/
theorem zassenhaus_butterfly_isProjective {L : Type*} [Lattice L] [IsModularLattice L]
    {a₁ a₂ b₁ b₂ : L} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    IsProjective (a₁ ⊔ (a₂ ⊓ b₁), a₁ ⊔ (a₂ ⊓ b₂)) (b₁ ⊔ (a₁ ⊓ b₂), b₁ ⊔ (a₂ ⊓ b₂)) := by
  have hL : IsUpPerspective ((a₁ ⊓ b₂) ⊔ (a₂ ⊓ b₁), a₂ ⊓ b₂)
      (a₁ ⊔ (a₂ ⊓ b₁), a₁ ⊔ (a₂ ⊓ b₂)) :=
    ⟨butterfly_left_inf ha hb, butterfly_left_sup hb⟩
  have hR : IsUpPerspective ((a₁ ⊓ b₂) ⊔ (a₂ ⊓ b₁), a₂ ⊓ b₂)
      (b₁ ⊔ (a₁ ⊓ b₂), b₁ ⊔ (a₂ ⊓ b₂)) :=
    ⟨butterfly_right_inf ha hb, butterfly_right_sup ha⟩
  exact (IsPerspective.isProjective (Or.inr hL)).trans (IsPerspective.isProjective (Or.inl hR))

/-! ### Section 3: Birkhoff Covering Laws, `modularJordanHolderLattice`, and Projectivity -/

/-- **Birkhoff's Upper Covering Law** in a modular lattice: `a ⊓ b ⋖ a` implies `b ⋖ a ⊔ b`. -/
theorem covBy_sup_of_inf_covBy {L : Type*} [Lattice L] [IsModularLattice L] {a b : L}
    (h : a ⊓ b ⋖ a) : b ⋖ a ⊔ b := by
  have h1 : (⟨a ⊓ b, le_rfl, inf_le_left⟩ : Set.Icc (a ⊓ b) a).1 ⋖
      (⟨a, inf_le_left, le_rfl⟩ : Set.Icc (a ⊓ b) a).1 := h
  have h2 := (diamondIsoIntervals_covBy_iff a b).mp h1
  simpa using h2

/-- **Birkhoff's Lower Covering Law** in a modular lattice: `b ⋖ a ⊔ b` implies `a ⊓ b ⋖ a`. -/
theorem inf_covBy_of_covBy_sup {L : Type*} [Lattice L] [IsModularLattice L] {a b : L}
    (h : b ⋖ a ⊔ b) : a ⊓ b ⋖ a := by
  have h1 : (⟨b, le_rfl, le_sup_right⟩ : Set.Icc b (a ⊔ b)).1 ⋖
      (⟨a ⊔ b, le_sup_right, le_rfl⟩ : Set.Icc b (a ⊔ b)).1 := h
  have h2 := (diamondIsoIntervals_symm_covBy_iff a b).mp h1
  simpa using h2

/-- In a modular lattice, upper and lower covering across a diamond are equivalent. -/
theorem covBy_sup_iff_inf_covBy {L : Type*} [Lattice L] [IsModularLattice L] (a b : L) :
    b ⋖ a ⊔ b ↔ a ⊓ b ⋖ a :=
  ⟨inf_covBy_of_covBy_sup, covBy_sup_of_inf_covBy⟩

/-- Explicit `JordanHolderLattice` structure on any modular lattice, taking maximality to be the
covering relation `CovBy` (`⋖`). Defined as a `def` rather than a global `instance`. -/
@[instance_reducible]
def modularJordanHolderLattice (L : Type*) [Lattice L] [IsModularLattice L] :
    JordanHolderLattice L where
  IsMaximal := (· ⋖ ·)
  lt_of_isMaximal := CovBy.lt
  sup_eq_of_isMaximal hxz hyz := hxz.wcovBy.sup_eq hyz.wcovBy
  isMaximal_inf_left_of_isMaximal_sup {_ _} _ hy := inf_covBy_of_covBy_sup hy

/-- The maximality relation of `modularJordanHolderLattice` is the covering relation `⋖`. -/
@[simp]
theorem modularJordanHolderLattice_isMaximal {L : Type*} [Lattice L] [IsModularLattice L]
    (x y : L) :
    (modularJordanHolderLattice L).IsMaximal x y ↔ x ⋖ y :=
  Iff.rfl

/-- Jordan–Hölder interval isomorphism for `modularJordanHolderLattice` implies interval
projectivity. -/
theorem modularJordanHolderLattice_iso_imp_isProjective {L : Type*} [Lattice L]
    [IsModularLattice L] {p q : L × L}
    (h : @JordanHolderLattice.Iso L _ (modularJordanHolderLattice L) p q) :
    IsProjective p q := by
  let _ := modularJordanHolderLattice L
  refine JordanHolderLattice.Iso.rel IsProjective
    (fun {x} ↦ IsProjective.refl x)
    (fun {_ _} hxy ↦ hxy.symm)
    (fun {_ _ _} hxy hyz ↦ hxy.trans hyz)
    (fun {x y} _ ↦ ?_) h
  have hup : IsUpPerspective (x ⊓ y, y) (x, x ⊔ y) := by
    rw [isUpPerspective_iff, inf_comm, sup_comm]
    exact ⟨rfl, rfl⟩
  exact IsPerspective.isProjective (Or.inr hup)

/-- Jordan–Hölder interval isomorphism for `modularJordanHolderLattice` implies order-isomorphism
of the corresponding closed intervals `Set.Icc p.1 p.2 ≃o Set.Icc q.1 q.2`. -/
theorem modularJordanHolderLattice_iso_imp_nonempty_orderIso {L : Type*} [Lattice L]
    [IsModularLattice L] {p q : L × L}
    (h : @JordanHolderLattice.Iso L _ (modularJordanHolderLattice L) p q) :
    Nonempty (Set.Icc p.1 p.2 ≃o Set.Icc q.1 q.2) :=
  (modularJordanHolderLattice_iso_imp_isProjective h).nonempty_orderIso

/-- **Jordan–Hölder Theorem for Covering Chains in Modular Lattices**: any two finite `CovBy`-chains
between the same endpoints have equal length and pairwise projective (hence order-isomorphic)
covering factors up to permutation. -/
theorem modular_covBy_series_jordanHolder {L : Type*} [Lattice L] [IsModularLattice L]
    (s₁ s₂ : RelSeries {(u, v) : L × L | u ⋖ v})
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    s₁.length = s₂.length ∧
      ∃ σ : Fin s₁.length ≃ Fin s₂.length,
        ∀ i : Fin s₁.length,
          IsProjective (s₁ (Fin.castSucc i), s₁ (Fin.succ i))
            (s₂ (Fin.castSucc (σ i)), s₂ (Fin.succ (σ i))) ∧
          Nonempty (Set.Icc (s₁ (Fin.castSucc i)) (s₁ (Fin.succ i)) ≃o
            Set.Icc (s₂ (Fin.castSucc (σ i))) (s₂ (Fin.succ (σ i)))) := by
  let _ := modularJordanHolderLattice L
  have heq : CompositionSeries.Equivalent (s₁ : CompositionSeries L) (s₂ : CompositionSeries L) :=
    CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  obtain ⟨σ, hσ⟩ := heq
  refine ⟨Fintype.card_fin s₁.length ▸ Fintype.card_fin s₂.length ▸ Fintype.card_congr σ, σ,
    fun i ↦ ?_⟩
  have hproj := modularJordanHolderLattice_iso_imp_isProjective (hσ i)
  exact ⟨hproj, hproj.nonempty_orderIso⟩

/-- **Jordan–Hölder–Dedekind Theorem and Modular Rank Valuation**: combines
`modular_covBy_series_jordanHolder` (projective covering factors) with
`jordanHolder_rankFunction_modular` (existence of covering chains, strict monotonicity of
`PaperLib.Order.rank`, covering detection, and Dedekind's modular valuation identity). -/
theorem modularLattice_jordanHolder_rankFunction
    (L : Type*) [Lattice L] [OrderBot L] [IsModularLattice L] [FiniteDimensionalOrder L] :
    (∀ {x y : L}, x ≤ y →
      ∃ s : RelSeries {(u, v) : L × L | u ⋖ v}, s.head = x ∧ s.last = y) ∧
    (∀ s₁ s₂ : RelSeries {(u, v) : L × L | u ⋖ v},
      s₁.head = s₂.head → s₁.last = s₂.last →
        s₁.length = s₂.length ∧
        ∃ σ : Fin s₁.length ≃ Fin s₂.length,
          ∀ i : Fin s₁.length,
            IsProjective (s₁ (Fin.castSucc i), s₁ (Fin.succ i))
              (s₂ (Fin.castSucc (σ i)), s₂ (Fin.succ (σ i))) ∧
            Nonempty (Set.Icc (s₁ (Fin.castSucc i)) (s₁ (Fin.succ i)) ≃o
              Set.Icc (s₂ (Fin.castSucc (σ i))) (s₂ (Fin.succ (σ i))))) ∧
    PaperLib.Order.rank (⊥ : L) = 0 ∧
    StrictMono (PaperLib.Order.rank : L → ℕ) ∧
    (∀ a b : L, a ⋖ b ↔ a ≤ b ∧ PaperLib.Order.rank b = PaperLib.Order.rank a + 1) ∧
    (∀ a b : L, PaperLib.Order.rank (a ⊔ b) + PaperLib.Order.rank (a ⊓ b) =
      PaperLib.Order.rank a + PaperLib.Order.rank b) := by
  obtain ⟨hbot, hcov, hval, _⟩ := jordanHolder_rankFunction_modular L
  exact ⟨fun hxy ↦ PaperLib.IsUpperModularLattice.exists_covBy_series hxy,
    fun s₁ s₂ hhead hlast ↦ modular_covBy_series_jordanHolder s₁ s₂ hhead hlast,
    hbot, PaperLib.Order.rank_strictMono, hcov, hval⟩

/-! ### Section 4: Irredundant Decomposition API and Birkhoff's Uniqueness Theorem -/

/-- Proper-subset minimality characterization of `IsIrredundantSupIrredDecomp`, showing equivalence
between single-element erasure minimality and minimality over all proper subsets `T ⊂ S`. -/
theorem isIrredundantSupIrredDecomp_iff_erase {L : Type*} [SemilatticeSup L] [OrderBot L]
    (a : L) (S : Finset L) :
    IsIrredundantSupIrredDecomp a S ↔
      S.sup id = a ∧ (∀ x ∈ S, SupIrred x) ∧ (∀ T ⊂ S, T.sup id ≠ a) := by
  classical
  rw [isIrredundantSupIrredDecomp_iff]
  constructor
  · rintro ⟨hsup, hirr, herase⟩
    refine ⟨hsup, hirr, fun T hTS hTsup ↦ ?_⟩
    obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset hTS
    have hsub : T ⊆ S.erase x := fun y hy ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hxT (h ▸ hy), hTS.1 hy⟩
    have h1 : a ≤ (S.erase x).sup id := hTsup ▸ Finset.sup_mono hsub
    have h2 : (S.erase x).sup id ≤ a := hsup ▸ Finset.sup_mono (Finset.erase_subset x S)
    exact herase x hxS (le_antisymm h2 h1)
  · rintro ⟨hsup, hirr, hmin⟩
    exact ⟨hsup, hirr, fun x hx ↦ hmin (S.erase x) (Finset.erase_ssubset hx)⟩

/-- The empty finset is an irredundant join-irreducible decomposition of `a` iff `a = ⊥`. -/
theorem isIrredundantSupIrredDecomp_empty_iff {L : Type*} [SemilatticeSup L] [OrderBot L]
    (a : L) :
    IsIrredundantSupIrredDecomp a ∅ ↔ a = ⊥ := by
  rw [isIrredundantSupIrredDecomp_iff_erase]
  constructor
  · rintro ⟨hsup, _, _⟩
    simpa using hsup.symm
  · rintro rfl
    exact ⟨by simp, by simp, fun T hT ↦ (Finset.not_ssubset_empty T hT).elim⟩

/-- A singleton `{x}` is an irredundant join-irreducible decomposition of `a` iff `x = a` and
`SupIrred x`. -/
theorem isIrredundantSupIrredDecomp_singleton_iff {L : Type*} [SemilatticeSup L] [OrderBot L]
    (a x : L) :
    IsIrredundantSupIrredDecomp a {x} ↔ x = a ∧ SupIrred x := by
  classical
  rw [isIrredundantSupIrredDecomp_iff]
  constructor
  · rintro ⟨hsup, hirr, _⟩
    exact ⟨by simpa using hsup, hirr x (Finset.mem_singleton_self x)⟩
  · rintro ⟨rfl, hx⟩
    refine ⟨by simp, by simpa using hx, fun y hy ↦ ?_⟩
    rcases Finset.mem_singleton.mp hy with rfl
    simpa using hx.ne_bot.symm

/-- Every join-irreducible element admits `{a}` as an irredundant join-irreducible decomposition. -/
theorem isIrredundantSupIrredDecomp_of_supIrred {L : Type*} [SemilatticeSup L] [OrderBot L]
    {a : L} (ha : SupIrred a) : IsIrredundantSupIrredDecomp a {a} :=
  (isIrredundantSupIrredDecomp_singleton_iff a a).mpr ⟨rfl, ha⟩

private lemma exists_irredundant_subset_of_sup {L : Type*} [SemilatticeSup L] [OrderBot L]
    {a : L} {S : Finset L} (hsup : S.sup id = a) (hirr : ∀ x ∈ S, SupIrred x) :
    ∃ R ⊆ S, IsIrredundantSupIrredDecomp a R := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : ∀ x ∈ S, (S.erase x).sup id ≠ a
    · exact ⟨S, Finset.Subset.rfl, (isIrredundantSupIrredDecomp_iff a S).mpr ⟨hsup, hirr, hmin⟩⟩
    · push Not at hmin
      obtain ⟨x, hxS, hxer⟩ := hmin
      have hcard : (S.erase x).card < n := hn ▸ Finset.card_erase_lt_of_mem hxS
      obtain ⟨R, hRsub, hR⟩ := ih _ hcard hxer
        (fun z hz ↦ hirr z (Finset.erase_subset x S hz)) rfl
      exact ⟨R, hRsub.trans (Finset.erase_subset x S), hR⟩

/-- In a modular lattice, every irredundant join-irreducible decomposition of `a` has cardinality
at most that of any finite join-irreducible decomposition of `a`. -/
theorem kuroshOre_card_le_of_sup {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {a : L} {S T : Finset L}
    (hT : IsIrredundantSupIrredDecomp a T)
    (hS_sup : S.sup id = a) (hS_irr : ∀ x ∈ S, SupIrred x) :
    T.card ≤ S.card := by
  obtain ⟨R, hRS, hR⟩ := exists_irredundant_subset_of_sup hS_sup hS_irr
  rw [kuroshOre_card_eq hT hR]
  exact Finset.card_le_card hRS

/-- **Birkhoff's Uniqueness Theorem for Distributive Lattices**: in a distributive lattice with
`⊥`, irredundant join-irreducible decompositions are unique. -/
theorem distribLattice_irredundantJoinDecomp_unique {L : Type*} [DistribLattice L] [OrderBot L]
    {a : L} {S T : Finset L}
    (hS : IsIrredundantSupIrredDecomp a S) (hT : IsIrredundantSupIrredDecomp a T) :
    S = T := by
  classical
  have hsub : ∀ {U V : Finset L},
      IsIrredundantSupIrredDecomp a U → IsIrredundantSupIrredDecomp a V → U ⊆ V := by
    intro U V hU hV x hxU
    rw [isIrredundantSupIrredDecomp_iff] at hU hV
    have hx_prime : SupPrime x := supPrime_iff_supIrred.mpr (hU.2.1 x hxU)
    have hx_le_V : x ≤ V.sup id := hV.1.symm ▸ hU.1 ▸ Finset.le_sup (f := id) hxU
    obtain ⟨y, hyV, hxy⟩ := hx_prime.le_finset_sup.mp hx_le_V
    have hy_prime : SupPrime y := supPrime_iff_supIrred.mpr (hV.2.1 y hyV)
    have hy_le_U : y ≤ U.sup id := hU.1.symm ▸ hV.1 ▸ Finset.le_sup (f := id) hyV
    obtain ⟨x', hx'U, hyx'⟩ := hy_prime.le_finset_sup.mp hy_le_U
    have hxx' : x = x' := by
      by_contra hne
      have hx'_mem : x' ∈ U.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hx'U⟩
      have hx_le_erase : x ≤ (U.erase x).sup id :=
        le_trans (le_trans hxy hyx') (Finset.le_sup (f := id) hx'_mem)
      have herase_sup : (U.erase x).sup id = a := by
        have h1 : (insert x (U.erase x)).sup id = a := by
          rw [Finset.insert_erase hxU, hU.1]
        rw [Finset.sup_insert] at h1
        simpa [sup_eq_right.mpr hx_le_erase] using h1
      exact hU.2.2 x hxU herase_sup
    have heq : x = y := le_antisymm hxy (hxx' ▸ hyx')
    exact heq ▸ hyV
  exact Finset.Subset.antisymm (hsub hS hT) (hsub hT hS)

end Order.BourbakiModularScott
