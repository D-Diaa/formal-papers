module

public import PaperLib.Order.Lattice.RelativeComplement.Basic
public import Mathlib.Order.Sublattice
public import Mathlib.Order.Hom.Lattice

/-!
# Forcing Relative Complements via Distributive and Modular Triples

This module develops uniqueness and constructive existence criteria for relative complements in
lattices and arbitrary partially ordered sets in terms of distributive and modular triples:

1. **Uniqueness via distributive triples**:
   - In a bounded lattice, any two complements `y` and `z` of `x` such that `(x, y, z)` and
     `(x, z, y)` are distributive triples coincide
     (`PaperLib.Order.eq_of_isCompl_of_isLatticeDistribTriple`).
   - In an arbitrary partially ordered set, any two unbounded poset complements `y` and `z` of `x`
     such that `(x, y, z)` and `(x, z, y)` are poset distributive triples coincide
     (`PaperLib.Order.eq_of_isPosetCompl_of_isDistribTriple`).
   - Both uniqueness theorems specialize to relative complements in any interval `[a, b]` of a
     lattice (`PaperLib.Order.eq_of_mem_relComplSet_of_isLatticeDistribTriple`) or partial order
     (`PaperLib.Order.eq_of_mem_relComplSet_of_isDistribTriple`).
2. **Relative-complement forcing in lattices**:
   - Given `a ≤ x ≤ b` and `y` in a lattice `L`, studies the candidate relative complements
     `e = (a ⊔ y) ⊓ b` and `f = a ⊔ (y ⊓ b)`, establishing exact criteria for
     `e ∈ relComplSet a b x` and `f ∈ relComplSet a b x`, the modular-triple equivalence when
     `IsCompl x y`, collapse `e = f` when `(a, y, b)` is modular, stability of modular triples
     under truncation, homomorphisms, sublattices, and products, and interval relative
     complementation in modular lattices.
3. **Relative-complement forcing in arbitrary posets**:
   - Given `a ≤ x ≤ b` and `y` in a partial order `P`, studies the cone extrema
     `IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e` and
     `IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f`, establishing the general poset
     criteria, the poset-complement equivalence with `(a, y, x)` and `(x, y, b)` modular,
     collapse `e = f` when `(a, y, b)` is modular, and relative complementation of modular posets
     with complements and cone extrema.
4. **Sharpness and counterexample witnesses**:
   - Concrete witnesses on `Bool × Bool`, `PentagonN5`, and the $8$-element graded poset
     `PaperLib.Order.GradedEightPoset` demonstrating necessity of the distributivity, modularity,
     and cone-extremum hypotheses.

## Main definitions

- `PaperLib.Order.GradedEightPoset`: $8$-element graded counterexample poset showing necessity of
  the cone-extremum hypotheses for relative-complement forcing.

## Main results

- `PaperLib.Order.eq_of_isCompl_of_isLatticeDistribTriple`,
  `PaperLib.Order.eq_of_isPosetCompl_of_isDistribTriple`,
  `PaperLib.Order.eq_of_mem_relComplSet_of_isLatticeDistribTriple`,
  `PaperLib.Order.eq_of_mem_relComplSet_of_isDistribTriple`
- `PaperLib.Order.sup_inf_mem_relComplSet_iff`, `PaperLib.Order.inf_sup_mem_relComplSet_iff`,
  `PaperLib.Order.sup_inf_and_inf_sup_mem_relComplSet_iff`,
  `PaperLib.Order.sup_inf_and_inf_sup_mem_relComplSet_iff_of_isCompl`,
  `PaperLib.Order.sup_inf_mem_relComplSet_iff_of_isCompl_of_isLatticeModularTriple`,
  `PaperLib.Order.IsLatticeModularTriple.inf_right`,
  `PaperLib.Order.IsLatticeModularTriple.sup_left`,
  `PaperLib.Order.isLatticeModularTriple_of_mem_relComplSet`,
  `PaperLib.Order.ModularLattice.sup_inf_mem_relComplSet_of_mem_relComplSet`
- `PaperLib.Order.isGreatest_mem_relComplSet_iff`, `PaperLib.Order.isLeast_mem_relComplSet_iff`,
  `PaperLib.Order.isGreatest_and_isLeast_mem_relComplSet_iff`,
  `PaperLib.Order.isGreatest_and_isLeast_mem_relComplSet_iff_of_isPosetCompl`,
  `PaperLib.Order.isLeast_of_isGreatest_of_isModularTriple`,
  `PaperLib.Order.isGreatest_of_isLeast_of_isModularTriple`,
  `PaperLib.Order.IsModularPoset.mem_relComplSet_of_isGreatest`,
  `PaperLib.Order.IsModularPoset.mem_relComplSet_of_isLeast`,
  `PaperLib.Order.IsModularPoset.isRelativelyComplemented_of_isGreatest`,
  `PaperLib.Order.IsModularPoset.isRelativelyComplemented_of_isLeast`
- `PaperLib.Order.gradedEightPoset_extremum_necessity`

## References

- G. Birkhoff, *Lattice Theory*, American Mathematical Society, 1940.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  DOI `10.1007/978-3-0348-0018-1`.
- I. Chajda and H. Länger, *Conditions forcing the existence of relative complements in lattices
  and posets*, Math. Slovaca (2023), DOI `10.1515/ms-2023-0003`.
-/

public section

namespace PaperLib.Order

/-! ### 1. Uniqueness of Complements via Distributive Triples -/

section Uniqueness

private lemma le_of_isCompl_of_isLatticeDistribTriple {L : Type*} [Lattice L] [BoundedOrder L]
    {x u v : L} (hu : IsCompl x u) (hv : IsCompl x v) (htri : IsLatticeDistribTriple x u v) :
    v ≤ u := by
  rw [isLatticeDistribTriple_iff] at htri
  calc
    v = ⊤ ⊓ v := (top_inf_eq v).symm
    _ = (x ⊔ u) ⊓ v := by rw [hu.codisjoint.eq_top]
    _ = (x ⊓ v) ⊔ (u ⊓ v) := htri
    _ = ⊥ ⊔ (u ⊓ v) := by rw [hv.disjoint.eq_bot]
    _ = u ⊓ v := bot_sup_eq _
    _ ≤ u := inf_le_left

/-- In a bounded lattice `L`, if `y` and `z` are complements of `x` such that both `(x, y, z)` and
`(x, z, y)` are lattice distributive triples, then `y = z`. -/
theorem eq_of_isCompl_of_isLatticeDistribTriple {L : Type*} [Lattice L] [BoundedOrder L]
    {x y z : L} (hy : IsCompl x y) (hz : IsCompl x z)
    (hxyz : IsLatticeDistribTriple x y z) (hxzy : IsLatticeDistribTriple x z y) :
    y = z :=
  le_antisymm
    (le_of_isCompl_of_isLatticeDistribTriple hz hy hxzy)
    (le_of_isCompl_of_isLatticeDistribTriple hy hz hxyz)

private lemma le_of_isPosetCompl_of_isDistribTriple {P : Type*} [PartialOrder P]
    {x u v : P} (hu : IsPosetCompl x u) (hv : IsPosetCompl x v)
    (htri : IsDistribTriple x u v) :
    v ≤ u := by
  rw [isPosetCompl_iff] at hu hv
  rw [isDistribTriple_iff] at htri
  have hlhs : lowerBounds (upperBounds {x, u} ∪ {v}) = lowerBounds {v} := by
    ext w
    simp only [mem_lowerBounds, Set.mem_union, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun hw ↦ hw v (Or.inr rfl), fun hwv t ht ↦ ?_⟩
    rcases ht with ht | rfl
    · have hvt : v ≤ t := (hu.1 ▸ Set.mem_univ v) ht
      exact hwv.trans hvt
    · exact hwv
  have hsub : lowerBounds {x, v} ⊆ lowerBounds {u, v} := by
    intro w hw
    rintro t (ht | ht) <;> rw [ht]
    · exact (hv.2 ▸ Set.mem_univ u) hw
    · exact hw (Set.mem_insert_of_mem x rfl)
  have hrhs : lowerBounds (upperBounds (lowerBounds {x, v} ∪ lowerBounds {u, v})) =
      lowerBounds {u, v} := by
    rw [Set.union_eq_right.mpr hsub, lowerBounds_upperBounds_lowerBounds]
  have heq : lowerBounds {v} = lowerBounds {u, v} := hlhs.symm.trans (htri.trans hrhs)
  have hvmem : v ∈ lowerBounds {u, v} := heq ▸ (by simp)
  exact hvmem (Set.mem_insert u {v})

/-- In any partial order `P`, if `y` and `z` are unbounded poset complements of `x` such that
both `(x, y, z)` and `(x, z, y)` are poset distributive triples, then `y = z`. -/
theorem eq_of_isPosetCompl_of_isDistribTriple {P : Type*} [PartialOrder P]
    {x y z : P} (hy : IsPosetCompl x y) (hz : IsPosetCompl x z)
    (hxyz : IsDistribTriple x y z) (hxzy : IsDistribTriple x z y) :
    y = z :=
  le_antisymm
    (le_of_isPosetCompl_of_isDistribTriple hz hy hxzy)
    (le_of_isPosetCompl_of_isDistribTriple hy hz hxyz)

private lemma le_of_mem_relComplSet_of_isLatticeDistribTriple {L : Type*} [Lattice L]
    {a b x u v : L} (hu : u ∈ relComplSet a b x) (hv : v ∈ relComplSet a b x)
    (htri : IsLatticeDistribTriple x u v) :
    v ≤ u := by
  rw [mem_relComplSet_iff_sup_inf] at hu hv
  rw [isLatticeDistribTriple_iff] at htri
  have hvb : v ≤ b := hv.1 ▸ le_sup_right
  have hau : a ≤ u := hu.2 ▸ inf_le_right
  calc
    v = b ⊓ v := (inf_eq_right.mpr hvb).symm
    _ = (x ⊔ u) ⊓ v := by rw [hu.1]
    _ = (x ⊓ v) ⊔ (u ⊓ v) := htri
    _ = a ⊔ (u ⊓ v) := by rw [hv.2]
    _ ≤ u := sup_le hau inf_le_left

/-- In any lattice `L`, if `y, z ∈ relComplSet a b x` satisfy `IsLatticeDistribTriple x y z` and
`IsLatticeDistribTriple x z y`, then `y = z`. -/
theorem eq_of_mem_relComplSet_of_isLatticeDistribTriple {L : Type*} [Lattice L]
    {a b x y z : L} (hy : y ∈ relComplSet a b x) (hz : z ∈ relComplSet a b x)
    (hxyz : IsLatticeDistribTriple x y z) (hxzy : IsLatticeDistribTriple x z y) :
    y = z :=
  le_antisymm
    (le_of_mem_relComplSet_of_isLatticeDistribTriple hz hy hxzy)
    (le_of_mem_relComplSet_of_isLatticeDistribTriple hy hz hxyz)

private lemma le_of_mem_relComplSet_of_isDistribTriple {P : Type*} [PartialOrder P]
    {a b x u v : P} (hu : u ∈ relComplSet a b x) (hv : v ∈ relComplSet a b x)
    (htri : IsDistribTriple x u v) :
    v ≤ u := by
  rw [mem_relComplSet_iff] at hu hv
  rw [isDistribTriple_iff] at htri
  have hu' := mem_relComplSet_iff_isLUB_isGLB.mp hu
  have hv' := mem_relComplSet_iff_isLUB_isGLB.mp hv
  have hvb : v ≤ b := hv'.1.1 (Set.mem_insert_of_mem x rfl)
  have hau : a ≤ u := hu'.2.1 (Set.mem_insert_of_mem x rfl)
  have hav : a ≤ v := hv'.2.1 (Set.mem_insert_of_mem x rfl)
  have hlhs : lowerBounds (upperBounds {x, u} ∪ {v}) = lowerBounds {v} := by
    rw [hu.1]
    ext w
    simp only [mem_lowerBounds, Set.mem_union, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun hw ↦ hw v (Or.inr rfl), fun hwv t ht ↦ ?_⟩
    rcases ht with ht | rfl
    · exact hwv.trans (hvb.trans (ht rfl))
    · exact hwv
  have hsub : lowerBounds {x, v} ⊆ lowerBounds {u, v} := by
    rw [hv.2]
    intro w hwa
    rintro _ (rfl | rfl)
    · exact (hwa rfl).trans hau
    · exact (hwa rfl).trans hav
  have hrhs : lowerBounds (upperBounds (lowerBounds {x, v} ∪ lowerBounds {u, v})) =
      lowerBounds {u, v} := by
    rw [Set.union_eq_right.mpr hsub, lowerBounds_upperBounds_lowerBounds]
  have heq : lowerBounds {v} = lowerBounds {u, v} := hlhs.symm.trans (htri.trans hrhs)
  have hvmem : v ∈ lowerBounds {u, v} := heq ▸ (by simp)
  exact hvmem (Set.mem_insert u {v})

/-- In any partial order `P`, if `y, z ∈ relComplSet a b x` satisfy `IsDistribTriple x y z` and
`IsDistribTriple x z y`, then `y = z`. -/
theorem eq_of_mem_relComplSet_of_isDistribTriple {P : Type*} [PartialOrder P]
    {a b x y z : P} (hy : y ∈ relComplSet a b x) (hz : z ∈ relComplSet a b x)
    (hxyz : IsDistribTriple x y z) (hxzy : IsDistribTriple x z y) :
    y = z :=
  le_antisymm
    (le_of_mem_relComplSet_of_isDistribTriple hz hy hxzy)
    (le_of_mem_relComplSet_of_isDistribTriple hy hz hxyz)

end Uniqueness

/-! ### 2. Relative-Complement Forcing in Lattices -/

section LatticeForcing

section BasicCriteria

variable {L : Type*} [Lattice L]

/-- Basic interval bounds and meet/join identities for `(a ⊔ y) ⊓ b` and `a ⊔ (y ⊓ b)` whenever
`a ≤ x ≤ b`. -/
theorem relCompl_candidates_bounds {a b x y : L} (hax : a ≤ x) (hxb : x ≤ b) :
    a ≤ a ⊔ (y ⊓ b) ∧ a ⊔ (y ⊓ b) ≤ (a ⊔ y) ⊓ b ∧ (a ⊔ y) ⊓ b ≤ b ∧
      x ⊓ ((a ⊔ y) ⊓ b) = (a ⊔ y) ⊓ x ∧ x ⊔ (a ⊔ (y ⊓ b)) = x ⊔ (y ⊓ b) := by
  refine ⟨le_sup_left, sup_le (le_inf le_sup_left (hax.trans hxb))
    (inf_le_inf_right b le_sup_right), inf_le_right, ?_, ?_⟩
  · calc
      x ⊓ ((a ⊔ y) ⊓ b) = (a ⊔ y) ⊓ (x ⊓ b) := by
        rw [← inf_assoc, inf_comm x (a ⊔ y), inf_assoc]
      _ = (a ⊔ y) ⊓ x := by rw [inf_eq_left.mpr hxb]
  · calc
      x ⊔ (a ⊔ (y ⊓ b)) = (x ⊔ a) ⊔ (y ⊓ b) := (sup_assoc x a (y ⊓ b)).symm
      _ = x ⊔ (y ⊓ b) := by rw [sup_eq_left.mpr hax]

/-- Criterion for `(a ⊔ y) ⊓ b` to lie in `relComplSet a b x` when `a ≤ x ≤ b`. -/
theorem sup_inf_mem_relComplSet_iff {a b x y : L} (hax : a ≤ x) (hxb : x ≤ b) :
    (a ⊔ y) ⊓ b ∈ relComplSet a b x ↔ (a ⊔ y) ⊓ x = a ∧ x ⊔ ((a ⊔ y) ⊓ b) = b := by
  have h := (relCompl_candidates_bounds (y := y) hax hxb).2.2.2.1
  rw [mem_relComplSet_iff_sup_inf, h, and_comm]

/-- Criterion for `a ⊔ (y ⊓ b)` to lie in `relComplSet a b x` when `a ≤ x ≤ b`. -/
theorem inf_sup_mem_relComplSet_iff {a b x y : L} (hax : a ≤ x) (hxb : x ≤ b) :
    a ⊔ (y ⊓ b) ∈ relComplSet a b x ↔ x ⊓ (a ⊔ (y ⊓ b)) = a ∧ x ⊔ (y ⊓ b) = b := by
  have h := (relCompl_candidates_bounds (y := y) hax hxb).2.2.2.2
  rw [mem_relComplSet_iff_sup_inf, h, and_comm]

/-- Simultaneous membership criterion for both `(a ⊔ y) ⊓ b` and `a ⊔ (y ⊓ b)` in
`relComplSet a b x`. -/
theorem sup_inf_and_inf_sup_mem_relComplSet_iff {a b x y : L} (hax : a ≤ x) (hxb : x ≤ b) :
    ((a ⊔ y) ⊓ b ∈ relComplSet a b x ∧ a ⊔ (y ⊓ b) ∈ relComplSet a b x) ↔
      (a ⊔ y) ⊓ x = a ∧ x ⊔ (y ⊓ b) = b := by
  have hbounds := relCompl_candidates_bounds (y := y) hax hxb
  have hle : a ⊔ (y ⊓ b) ≤ (a ⊔ y) ⊓ b := hbounds.2.1
  have hinf : x ⊓ ((a ⊔ y) ⊓ b) = (a ⊔ y) ⊓ x := hbounds.2.2.2.1
  have hsup : x ⊔ (a ⊔ (y ⊓ b)) = x ⊔ (y ⊓ b) := hbounds.2.2.2.2
  constructor
  · rintro ⟨he, hf⟩
    exact ⟨(sup_inf_mem_relComplSet_iff hax hxb).mp he |>.1,
      (inf_sup_mem_relComplSet_iff hax hxb).mp hf |>.2⟩
  · rintro ⟨h1, h2⟩
    have hex : x ⊓ ((a ⊔ y) ⊓ b) = a := hinf.trans h1
    have hfx : x ⊔ (a ⊔ (y ⊓ b)) = b := hsup.trans h2
    have hes : x ⊔ ((a ⊔ y) ⊓ b) = b := by
      have hle_sup : x ⊔ (a ⊔ (y ⊓ b)) ≤ x ⊔ ((a ⊔ y) ⊓ b) := sup_le_sup_left hle x
      rw [hfx] at hle_sup
      exact le_antisymm (sup_le hxb inf_le_right) hle_sup
    have hfi : x ⊓ (a ⊔ (y ⊓ b)) = a := by
      have hle_inf : x ⊓ (a ⊔ (y ⊓ b)) ≤ x ⊓ ((a ⊔ y) ⊓ b) := inf_le_inf_left x hle
      rw [hex] at hle_inf
      exact le_antisymm hle_inf (le_inf hax le_sup_left)
    exact ⟨(sup_inf_mem_relComplSet_iff hax hxb).mpr ⟨h1, hes⟩,
      (inf_sup_mem_relComplSet_iff hax hxb).mpr ⟨hfi, h2⟩⟩

/-- Modular-triple sufficient condition forcing both `(a ⊔ y) ⊓ b` and `a ⊔ (y ⊓ b)` into
`relComplSet a b x`. -/
theorem sup_inf_and_inf_sup_mem_relComplSet_of_isLatticeModularTriple {a b x y : L}
    (hax : a ≤ x) (hxb : x ≤ b) (hinf : x ⊓ y ≤ a) (hsup : b ≤ x ⊔ y)
    (hmod1 : IsLatticeModularTriple a y x) (hmod2 : IsLatticeModularTriple x y b) :
    (a ⊔ y) ⊓ b ∈ relComplSet a b x ∧ a ⊔ (y ⊓ b) ∈ relComplSet a b x := by
  rw [sup_inf_and_inf_sup_mem_relComplSet_iff hax hxb]
  refine ⟨?_, ?_⟩
  · rw [hmod1.2, inf_comm y x, sup_eq_left.mpr hinf]
  · rw [← hmod2.2, inf_eq_right.mpr hsup]

/-- In a bounded lattice `L`, when `IsCompl x y`, both `(a ⊔ y) ⊓ b` and `a ⊔ (y ⊓ b)` belong
to `relComplSet a b x` iff `(a, y, x)` and `(x, y, b)` are lattice modular triples. -/
theorem sup_inf_and_inf_sup_mem_relComplSet_iff_of_isCompl [BoundedOrder L] {a b x y : L}
    (hax : a ≤ x) (hxb : x ≤ b) (hcompl : IsCompl x y) :
    ((a ⊔ y) ⊓ b ∈ relComplSet a b x ∧ a ⊔ (y ⊓ b) ∈ relComplSet a b x) ↔
      IsLatticeModularTriple a y x ∧ IsLatticeModularTriple x y b := by
  rw [sup_inf_and_inf_sup_mem_relComplSet_iff hax hxb,
    isLatticeModularTriple_iff, isLatticeModularTriple_iff]
  have hyx : y ⊓ x = ⊥ := hcompl.symm.disjoint.eq_bot
  have hxy : x ⊔ y = ⊤ := hcompl.codisjoint.eq_top
  refine and_congr ?_ ?_
  · rw [hyx, sup_bot_eq]
    exact ⟨fun h ↦ ⟨hax, h⟩, fun h ↦ h.2⟩
  · rw [hxy, top_inf_eq, eq_comm]
    exact ⟨fun h ↦ ⟨hxb, h⟩, fun h ↦ h.2⟩

/-- When `(a, y, b)` is a lattice modular triple, `(a ⊔ y) ⊓ b` and `a ⊔ (y ⊓ b)` coincide. -/
theorem sup_inf_eq_inf_sup_of_isLatticeModularTriple {a b y : L}
    (hmod : IsLatticeModularTriple a y b) :
    (a ⊔ y) ⊓ b = a ⊔ (y ⊓ b) :=
  hmod.2

/-- In a bounded lattice `L`, when `IsCompl x y` and `IsLatticeModularTriple a y b`,
`(a ⊔ y) ⊓ b ∈ relComplSet a b x` iff `IsLatticeModularTriple a (y ⊓ b) x` and
`IsLatticeModularTriple x (a ⊔ y) b`. -/
theorem sup_inf_mem_relComplSet_iff_of_isCompl_of_isLatticeModularTriple [BoundedOrder L]
    {a b x y : L} (hax : a ≤ x) (hxb : x ≤ b) (hcompl : IsCompl x y)
    (hmod : IsLatticeModularTriple a y b) :
    (a ⊔ y) ⊓ b ∈ relComplSet a b x ↔
      IsLatticeModularTriple a (y ⊓ b) x ∧ IsLatticeModularTriple x (a ⊔ y) b := by
  have heq : (a ⊔ y) ⊓ b = a ⊔ (y ⊓ b) := hmod.2
  have h1 : (a ⊔ (y ⊓ b)) ⊓ x = (a ⊔ y) ⊓ x := by
    rw [← heq, inf_assoc, inf_comm b x, inf_eq_left.mpr hxb]
  have h2 : (y ⊓ b) ⊓ x = ⊥ := by
    rw [inf_assoc, inf_comm b x, inf_eq_left.mpr hxb, hcompl.symm.disjoint.eq_bot]
  have h3 : x ⊔ ((a ⊔ y) ⊓ b) = x ⊔ (y ⊓ b) := by
    rw [heq, ← sup_assoc, sup_eq_left.mpr hax]
  have h4 : x ⊔ (a ⊔ y) = ⊤ := by
    rw [← sup_assoc, sup_eq_left.mpr hax, hcompl.codisjoint.eq_top]
  have hself : ((a ⊔ y) ⊓ b ∈ relComplSet a b x) ↔
      ((a ⊔ y) ⊓ b ∈ relComplSet a b x ∧ a ⊔ (y ⊓ b) ∈ relComplSet a b x) := by
    rw [← heq, and_self]
  rw [hself, sup_inf_and_inf_sup_mem_relComplSet_iff hax hxb,
    isLatticeModularTriple_iff, isLatticeModularTriple_iff, ← h1, h2, sup_bot_eq, ← h3, h4,
    top_inf_eq]
  refine and_congr ?_ ?_
  · exact ⟨fun h ↦ ⟨hax, h⟩, fun h ↦ h.2⟩
  · rw [eq_comm]
    exact ⟨fun h ↦ ⟨hxb, h⟩, fun h ↦ h.2⟩

end BasicCriteria

section StabilityAndCorollaries

/-- If `a ≤ x ≤ b` and `(a, y, x)` is a lattice modular triple, then `(a, y ⊓ b, x)` is also a
lattice modular triple. -/
theorem IsLatticeModularTriple.inf_right {L : Type*} [Lattice L] {a b x y : L}
    (hax : a ≤ x) (hxb : x ≤ b) (h : IsLatticeModularTriple a y x) :
    IsLatticeModularTriple a (y ⊓ b) x := by
  rw [isLatticeModularTriple_iff]
  refine ⟨hax, le_antisymm ?_ ?_⟩
  · calc
      (a ⊔ (y ⊓ b)) ⊓ x ≤ (a ⊔ y) ⊓ x := inf_le_inf_right x (sup_le_sup_left inf_le_left a)
      _ = a ⊔ (y ⊓ x) := h.2
      _ = a ⊔ ((y ⊓ b) ⊓ x) := by rw [inf_assoc, inf_comm b x, inf_eq_left.mpr hxb]
  · exact sup_le (le_inf le_sup_left hax) (inf_le_inf_right x le_sup_right)

/-- If `a ≤ x ≤ b` and `(x, y, b)` is a lattice modular triple, then `(x, a ⊔ y, b)` is also a
lattice modular triple. -/
theorem IsLatticeModularTriple.sup_left {L : Type*} [Lattice L] {a b x y : L}
    (hax : a ≤ x) (hxb : x ≤ b) (h : IsLatticeModularTriple x y b) :
    IsLatticeModularTriple x (a ⊔ y) b := by
  rw [isLatticeModularTriple_iff]
  refine ⟨hxb, le_antisymm ?_ ?_⟩
  · rw [← sup_assoc, sup_eq_left.mpr hax, h.2]
    exact sup_le le_sup_left ((inf_le_inf_right b le_sup_right).trans le_sup_right)
  · exact sup_le (le_inf le_sup_left hxb) (inf_le_inf_right b le_sup_right)

/-- Under `a ≤ x ≤ b` and `IsLatticeModularTriple a y b`, `IsLatticeModularTriple a (y ⊓ b) x` is
equivalent to `IsLatticeModularTriple a y x`. -/
theorem isLatticeModularTriple_inf_right_iff {L : Type*} [Lattice L] {a b x y : L}
    (hax : a ≤ x) (hxb : x ≤ b) (hmod : IsLatticeModularTriple a y b) :
    IsLatticeModularTriple a (y ⊓ b) x ↔ IsLatticeModularTriple a y x := by
  refine ⟨fun h ↦ ⟨hax, ?_⟩, fun h ↦ h.inf_right hax hxb⟩
  have h1 : (a ⊔ (y ⊓ b)) ⊓ x = (a ⊔ y) ⊓ x := by
    rw [← hmod.2, inf_assoc, inf_comm b x, inf_eq_left.mpr hxb]
  have h2 : (y ⊓ b) ⊓ x = y ⊓ x := by
    rw [inf_assoc, inf_comm b x, inf_eq_left.mpr hxb]
  rw [← h1, h.2, h2]

/-- Under `a ≤ x ≤ b` and `IsLatticeModularTriple a y b`, `IsLatticeModularTriple x (a ⊔ y) b` is
equivalent to `IsLatticeModularTriple x y b`. -/
theorem isLatticeModularTriple_sup_left_iff {L : Type*} [Lattice L] {a b x y : L}
    (hax : a ≤ x) (hxb : x ≤ b) (hmod : IsLatticeModularTriple a y b) :
    IsLatticeModularTriple x (a ⊔ y) b ↔ IsLatticeModularTriple x y b := by
  refine ⟨fun h ↦ ⟨hxb, ?_⟩, fun h ↦ h.sup_left hax hxb⟩
  have h1 : (x ⊔ (a ⊔ y)) ⊓ b = (x ⊔ y) ⊓ b := by
    rw [← sup_assoc, sup_eq_left.mpr hax]
  have h2 : x ⊔ ((a ⊔ y) ⊓ b) = x ⊔ (y ⊓ b) := by
    rw [hmod.2, ← sup_assoc, sup_eq_left.mpr hax]
  rw [← h1, h.2, h2]

/-- Any relative complement `z ∈ relComplSet a b x` in a lattice `L` induces four lattice modular
triples `(a, z, x)`, `(x, z, b)`, `(a, x, b)`, and `(a, z, b)`. -/
theorem isLatticeModularTriple_of_mem_relComplSet {L : Type*} [Lattice L] {a b x z : L}
    (hz : z ∈ relComplSet a b x) :
    IsLatticeModularTriple a z x ∧ IsLatticeModularTriple x z b ∧
      IsLatticeModularTriple a x b ∧ IsLatticeModularTriple a z b := by
  rw [mem_relComplSet_iff_sup_inf] at hz
  have hax : a ≤ x := hz.2 ▸ inf_le_left
  have haz : a ≤ z := hz.2 ▸ inf_le_right
  have hxb : x ≤ b := hz.1 ▸ le_sup_left
  have hzb : z ≤ b := hz.1 ▸ le_sup_right
  refine ⟨⟨hax, ?_⟩, ⟨hxb, ?_⟩, ⟨hax.trans hxb, ?_⟩, ⟨haz.trans hzb, ?_⟩⟩
  · rw [sup_eq_right.mpr haz, inf_comm z x, hz.2, sup_idem]
  · rw [hz.1, inf_idem, inf_eq_left.mpr hzb, hz.1]
  · rw [sup_eq_right.mpr hax, inf_eq_left.mpr hxb, sup_eq_right.mpr hax]
  · rw [sup_eq_right.mpr haz, inf_eq_left.mpr hzb, sup_eq_right.mpr haz]

/-- Lattice homomorphisms preserve `PaperLib.Order.IsLatticeModularTriple`. -/
theorem LatticeHom.isLatticeModularTriple {L M : Type*} [Lattice L] [Lattice M]
    (φ : LatticeHom L M) {a b c : L} (h : IsLatticeModularTriple a b c) :
    IsLatticeModularTriple (φ a) (φ b) (φ c) := by
  rw [isLatticeModularTriple_iff] at h ⊢
  refine ⟨OrderHomClass.monotone φ h.1, ?_⟩
  rw [← map_sup, ← map_inf, h.2, map_sup, map_inf]

/-- Lattice homomorphisms preserve `PaperLib.Order.IsLatticeDistribTriple`. -/
theorem LatticeHom.isLatticeDistribTriple {L M : Type*} [Lattice L] [Lattice M]
    (φ : LatticeHom L M) {a b c : L} (h : IsLatticeDistribTriple a b c) :
    IsLatticeDistribTriple (φ a) (φ b) (φ c) := by
  rw [isLatticeDistribTriple_iff] at h ⊢
  rw [← map_sup, ← map_inf, h, map_sup, map_inf, map_inf]

/-- Injective lattice homomorphisms preserve and reflect `PaperLib.Order.IsLatticeModularTriple`. -/
theorem LatticeHom.isLatticeModularTriple_iff_of_injective {L M : Type*}
    [Lattice L] [Lattice M] (φ : LatticeHom L M) (hφ : Function.Injective φ) {a b c : L} :
    IsLatticeModularTriple (φ a) (φ b) (φ c) ↔ IsLatticeModularTriple a b c := by
  refine ⟨fun h ↦ ?_, LatticeHom.isLatticeModularTriple φ⟩
  rw [isLatticeModularTriple_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · have hsup : φ (a ⊔ c) = φ c := by rw [map_sup, sup_eq_right.mpr h.1]
    exact le_sup_left.trans_eq (hφ hsup)
  · apply hφ
    rw [map_inf, map_sup, h.2, map_sup, map_inf]

/-- Injective lattice homomorphisms preserve and reflect `PaperLib.Order.IsLatticeDistribTriple`. -/
theorem LatticeHom.isLatticeDistribTriple_iff_of_injective {L M : Type*}
    [Lattice L] [Lattice M] (φ : LatticeHom L M) (hφ : Function.Injective φ) {a b c : L} :
    IsLatticeDistribTriple (φ a) (φ b) (φ c) ↔ IsLatticeDistribTriple a b c := by
  refine ⟨fun h ↦ ?_, LatticeHom.isLatticeDistribTriple φ⟩
  rw [isLatticeDistribTriple_iff] at h ⊢
  apply hφ
  rw [map_inf, map_sup, h, map_sup, map_inf, map_inf]

/-- Sublattices preserve and reflect `PaperLib.Order.IsLatticeModularTriple`. -/
theorem Sublattice.isLatticeModularTriple_iff {L : Type*} [Lattice L]
    (S : Sublattice L) {a b c : S} :
    IsLatticeModularTriple a b c ↔ IsLatticeModularTriple (a : L) (b : L) (c : L) :=
  (LatticeHom.isLatticeModularTriple_iff_of_injective S.subtype S.subtype_injective).symm

/-- Sublattices preserve and reflect `PaperLib.Order.IsLatticeDistribTriple`. -/
theorem Sublattice.isLatticeDistribTriple_iff {L : Type*} [Lattice L]
    (S : Sublattice L) {a b c : S} :
    IsLatticeDistribTriple a b c ↔ IsLatticeDistribTriple (a : L) (b : L) (c : L) :=
  (LatticeHom.isLatticeDistribTriple_iff_of_injective S.subtype S.subtype_injective).symm

/-- Direct products of lattices preserve and reflect `PaperLib.Order.IsLatticeModularTriple`
componentwise. -/
theorem Prod.isLatticeModularTriple_iff {L M : Type*} [Lattice L] [Lattice M]
    {a b c : L × M} :
    IsLatticeModularTriple a b c ↔
      IsLatticeModularTriple a.1 b.1 c.1 ∧ IsLatticeModularTriple a.2 b.2 c.2 := by
  simp only [PaperLib.Order.isLatticeModularTriple_iff, Prod.le_def, Prod.ext_iff, Prod.fst_sup,
    Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
  tauto

/-- Direct products of lattices preserve and reflect `PaperLib.Order.IsLatticeDistribTriple`
componentwise. -/
theorem Prod.isLatticeDistribTriple_iff {L M : Type*} [Lattice L] [Lattice M]
    {a b c : L × M} :
    IsLatticeDistribTriple a b c ↔
      IsLatticeDistribTriple a.1 b.1 c.1 ∧ IsLatticeDistribTriple a.2 b.2 c.2 := by
  simp only [PaperLib.Order.isLatticeDistribTriple_iff, Prod.ext_iff, Prod.fst_sup, Prod.snd_sup,
    Prod.fst_inf, Prod.snd_inf]

/-- In a modular lattice `L`, if `[a, b] ⊆ [u, v]` and `y` is a complement of `x` in `[u, v]`,
then `(a ⊔ y) ⊓ b` is a relative complement of `x` in `[a, b]`. -/
theorem ModularLattice.sup_inf_mem_relComplSet_of_mem_relComplSet {L : Type*} [Lattice L]
    [IsModularLattice L] {u a x b v : L}
    (hua : u ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hbv : b ≤ v)
    {y : L} (hy : y ∈ relComplSet u v x) :
    (a ⊔ y) ⊓ b ∈ relComplSet a b x := by
  let _ : Fact (u ≤ v) := ⟨hua.trans (hax.trans (hxb.trans hbv))⟩
  have hax' : (⟨a, hua, hax.trans (hxb.trans hbv)⟩ : Set.Icc u v) ≤
      ⟨x, hua.trans hax, hxb.trans hbv⟩ := hax
  have hxb' : (⟨x, hua.trans hax, hxb.trans hbv⟩ : Set.Icc u v) ≤
      ⟨b, hua.trans (hax.trans hxb), hbv⟩ := hxb
  have hyIcc : y ∈ Set.Icc u v := mem_relComplSet_Icc hy
  have hcompl : IsCompl (⟨x, hua.trans hax, hxb.trans hbv⟩ : Set.Icc u v) ⟨y, hyIcc⟩ :=
    (mem_relComplSet_Icc_iff_isCompl
      ⟨x, hua.trans hax, hxb.trans hbv⟩ ⟨y, hyIcc⟩).mp hy
  have hmod1 : IsLatticeModularTriple
      (⟨a, hua, hax.trans (hxb.trans hbv)⟩ : Set.Icc u v) ⟨y, hyIcc⟩
      ⟨x, hua.trans hax, hxb.trans hbv⟩ :=
    ⟨hax', Subtype.ext (sup_inf_assoc_of_le y hax)⟩
  have hmod2 : IsLatticeModularTriple
      (⟨x, hua.trans hax, hxb.trans hbv⟩ : Set.Icc u v) ⟨y, hyIcc⟩
      ⟨b, hua.trans (hax.trans hxb), hbv⟩ :=
    ⟨hxb', Subtype.ext (sup_inf_assoc_of_le y hxb)⟩
  have hres := (sup_inf_and_inf_sup_mem_relComplSet_iff_of_isCompl hax' hxb' hcompl).mpr
    ⟨hmod1, hmod2⟩
  rw [mem_relComplSet_iff_sup_inf]
  have hsup : x ⊔ ((a ⊔ y) ⊓ b) = b :=
    congrArg Subtype.val ((mem_relComplSet_iff_sup_inf).mp hres.1).1
  have hinf : x ⊓ ((a ⊔ y) ⊓ b) = a :=
    congrArg Subtype.val ((mem_relComplSet_iff_sup_inf).mp hres.1).2
  exact ⟨hsup, hinf⟩

end StabilityAndCorollaries

end LatticeForcing

/-! ### 3. Relative-Complement Forcing in Arbitrary Posets -/

section PosetForcing

section ConeExtrema

variable {P : Type*} [PartialOrder P]

/-- Characterization of `IsGreatest (lowerBounds T) m` as equality of lower-bound cones
`lowerBounds {m} = lowerBounds T`. -/
theorem isGreatest_lowerBounds_iff (T : Set P) (m : P) :
    IsGreatest (lowerBounds T) m ↔ lowerBounds {m} = lowerBounds T := by
  refine ⟨fun hm ↦ ?_, fun h ↦ ⟨(h ▸ fun _ hx ↦ hx ▸ le_rfl : m ∈ lowerBounds T), ?_⟩⟩
  · ext z
    exact ⟨fun hzm t ht ↦ (hzm rfl).trans (hm.1 ht), fun hzt _ hx ↦ hx ▸ hm.2 hzt⟩
  · intro z hz
    exact (h ▸ hz) rfl

/-- Characterization of `IsLeast (upperBounds T) m` as equality of upper-bound cones
`upperBounds {m} = upperBounds T`. -/
theorem isLeast_upperBounds_iff (T : Set P) (m : P) :
    IsLeast (upperBounds T) m ↔ upperBounds {m} = upperBounds T := by
  refine ⟨fun hm ↦ ?_, fun h ↦ ⟨(h ▸ fun _ hx ↦ hx ▸ le_rfl : m ∈ upperBounds T), ?_⟩⟩
  · ext z
    exact ⟨fun hmz t ht ↦ (hm.1 ht).trans (hmz rfl), fun htz _ hx ↦ hx ▸ hm.2 htz⟩
  · intro z hz
    exact (h ▸ hz) rfl

/-- Interval bounds and lower-cone reduction for `e = max lowerBounds (upperBounds {a, y} ∪ {b})`
when `a ≤ x ≤ b`. -/
theorem isGreatest_relCompl_bounds {a b x y e : P} (hax : a ≤ x) (hxb : x ≤ b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    a ≤ e ∧ e ≤ b ∧ lowerBounds {x, e} = lowerBounds (upperBounds {a, y} ∪ {x}) := by
  have hae : a ≤ e := by
    refine he.2 ?_
    rintro u (hu | rfl)
    · exact hu (Set.mem_insert a {y})
    · exact hax.trans hxb
  have heb : e ≤ b := he.1 (Set.mem_union_right _ rfl)
  have he_eq : lowerBounds {e} = lowerBounds (upperBounds {a, y} ∪ {b}) :=
    (isGreatest_lowerBounds_iff _ e).mp he
  refine ⟨hae, heb, ?_⟩
  ext z
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Set.mem_union]
  refine ⟨fun ⟨hzx, hze⟩ u hu ↦ ?_, fun hzu ↦ ⟨hzu x (Or.inr rfl), ?_⟩⟩
  · rcases hu with hu | rfl
    · exact (he_eq ▸ fun _ hx ↦ hx ▸ hze : z ∈ lowerBounds (upperBounds {a, y} ∪ {b}))
        (Or.inl hu)
    · exact hzx
  · refine (he_eq ▸ ?_ : z ∈ lowerBounds {e}) rfl
    rintro u (hu | rfl)
    · exact hzu u (Or.inl hu)
    · exact (hzu x (Or.inr rfl)).trans hxb

/-- Interval bounds and upper-cone reduction for `f = min upperBounds ({a} ∪ lowerBounds {y, b})`
when `a ≤ x ≤ b`. -/
theorem isLeast_relCompl_bounds {a b x y f : P} (hax : a ≤ x) (hxb : x ≤ b)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    a ≤ f ∧ f ≤ b ∧ upperBounds {x, f} = upperBounds ({x} ∪ lowerBounds {y, b}) := by
  have haf : a ≤ f := hf.1 (Set.mem_union_left _ rfl)
  have hfb : f ≤ b := by
    refine hf.2 ?_
    rintro l (rfl | hl)
    · exact hax.trans hxb
    · exact hl (Set.mem_insert_of_mem y rfl)
  have hf_eq : upperBounds {f} = upperBounds ({a} ∪ lowerBounds {y, b}) :=
    (isLeast_upperBounds_iff _ f).mp hf
  refine ⟨haf, hfb, ?_⟩
  ext z
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Set.mem_union]
  refine ⟨fun ⟨hxz, hfz⟩ ↦ ⟨hxz, fun l hl ↦ ?_⟩, fun ⟨hxz, hlz⟩ ↦ ⟨hxz, ?_⟩⟩
  · exact (hf_eq ▸ fun _ hx ↦ hx ▸ hfz : z ∈ upperBounds ({a} ∪ lowerBounds {y, b}))
      (Or.inr hl)
  · refine (hf_eq ▸ ?_ : z ∈ upperBounds {f}) rfl
    rintro l (rfl | hl)
    · exact hax.trans hxz
    · exact hlz l hl

/-- Poset criterion for `e = max lowerBounds (upperBounds {a, y} ∪ {b})` to belong to
`relComplSet a b x` when `a ≤ x ≤ b`. -/
theorem isGreatest_mem_relComplSet_iff {a b x y e : P} (hax : a ≤ x) (hxb : x ≤ b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x ↔
      lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a} ∧
        upperBounds {x, e} = upperBounds {b} := by
  have hlow := (isGreatest_relCompl_bounds hax hxb he).2.2
  rw [mem_relComplSet_iff, hlow, and_comm]

/-- Poset criterion for `f = min upperBounds ({a} ∪ lowerBounds {y, b})` to belong to
`relComplSet a b x` when `a ≤ x ≤ b`. -/
theorem isLeast_mem_relComplSet_iff {a b x y f : P} (hax : a ≤ x) (hxb : x ≤ b)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    f ∈ relComplSet a b x ↔
      lowerBounds {x, f} = lowerBounds {a} ∧
        upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b} := by
  have hup := (isLeast_relCompl_bounds hax hxb hf).2.2
  rw [mem_relComplSet_iff, hup, and_comm]

/-- Ordering `f ≤ e` between `f = min upperBounds ({a} ∪ lowerBounds {y, b})` and
`e = max lowerBounds (upperBounds {a, y} ∪ {b})` whenever `a ≤ b`. -/
theorem le_of_isLeast_of_isGreatest {a b y e f : P} (hab : a ≤ b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    f ≤ e := by
  refine hf.2 ?_
  rintro w (rfl | hw)
  · refine he.2 ?_
    rintro u (hu | rfl)
    · exact hu (Set.mem_insert _ _)
    · exact hab
  · refine he.2 ?_
    rintro u (hu | rfl)
    · exact (hw (Set.mem_insert y {b})).trans (hu (Set.mem_insert_of_mem _ rfl))
    · exact hw (Set.mem_insert_of_mem y rfl)

/-- Simultaneous poset criterion when both `e = max lowerBounds (upperBounds {a, y} ∪ {b})` and
`f = min upperBounds ({a} ∪ lowerBounds {y, b})` exist under `a ≤ x ≤ b`. -/
theorem isGreatest_and_isLeast_mem_relComplSet_iff {a b x y e f : P}
    (hax : a ≤ x) (hxb : x ≤ b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    (e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x) ↔
      lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a} ∧
        upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b} := by
  have hb_e := isGreatest_relCompl_bounds hax hxb he
  have hb_f := isLeast_relCompl_bounds hax hxb hf
  have hfe : f ≤ e := le_of_isLeast_of_isGreatest (hax.trans hxb) he hf
  constructor
  · rintro ⟨he_mem, hf_mem⟩
    exact ⟨(isGreatest_mem_relComplSet_iff hax hxb he).mp he_mem |>.1,
      (isLeast_mem_relComplSet_iff hax hxb hf).mp hf_mem |>.2⟩
  · rintro ⟨hl, hu⟩
    have huxe : upperBounds {x, e} = upperBounds {b} := by
      ext z
      simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      refine ⟨fun ⟨hxz, hez⟩ ↦ ?_, fun hbz ↦ ⟨hxb.trans hbz, hb_e.2.1.trans hbz⟩⟩
      have hfz : f ≤ z := hfe.trans hez
      have hxf : z ∈ upperBounds {x, f} := by
        rintro w (rfl | rfl) <;> assumption
      rw [hb_f.2.2, hu] at hxf
      exact hxf rfl
    have hlxf : lowerBounds {x, f} = lowerBounds {a} := by
      ext z
      simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      refine ⟨fun ⟨hzx, hzf⟩ ↦ ?_, fun hza ↦ ⟨hza.trans hax, hza.trans hb_f.1⟩⟩
      have hze : z ≤ e := hzf.trans hfe
      have hxe : z ∈ lowerBounds {x, e} := by
        rintro w (rfl | rfl) <;> assumption
      rw [hb_e.2.2, hl] at hxe
      exact hxe rfl
    exact ⟨(isGreatest_mem_relComplSet_iff hax hxb he).mpr ⟨hl, huxe⟩,
      (isLeast_mem_relComplSet_iff hax hxb hf).mpr ⟨hlxf, hu⟩⟩

/-- Equivalence between the cone equations of poset forcing and `IsModularTriple a y x ∧
IsModularTriple x y b` whenever `IsPosetCompl x y` and `a ≤ x ≤ b`. -/
theorem isModularTriple_pair_iff_of_isPosetCompl {a b x y : P}
    (hax : a ≤ x) (hxb : x ≤ b) (hcompl : IsPosetCompl x y) :
    (IsModularTriple a y x ∧ IsModularTriple x y b) ↔
      lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a} ∧
        upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b} := by
  rw [isPosetCompl_iff] at hcompl
  rw [isModularTriple_iff, isModularTriple_iff_upperBounds]
  have h1 : upperBounds ({a} ∪ lowerBounds {y, x}) = upperBounds {a} := by
    ext z
    simp only [mem_upperBounds, Set.mem_union, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun hz ↦ hz a (Or.inl rfl), fun haz w hw ↦ ?_⟩
    rcases hw with rfl | hw
    · exact haz
    · rw [Set.pair_comm] at hw
      exact (hcompl.2 ▸ Set.mem_univ z) hw
  have h2 : lowerBounds (upperBounds {x, y} ∪ {b}) = lowerBounds {b} := by
    ext z
    simp only [mem_lowerBounds, Set.mem_union, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun hz ↦ hz b (Or.inr rfl), fun hzb w hw ↦ ?_⟩
    rcases hw with hw | rfl
    · exact (hcompl.1 ▸ Set.mem_univ z) hw
    · exact hzb
  have hlow_a : lowerBounds (upperBounds {a}) = lowerBounds {a} := by
    rw [upperBounds_singleton, lowerBounds_Ici, lowerBounds_singleton]
  have hup_b : upperBounds (lowerBounds {b}) = upperBounds {b} := by
    rw [lowerBounds_singleton, upperBounds_Iic, upperBounds_singleton]
  rw [h1, hlow_a, h2, hup_b]
  refine and_congr ?_ ?_
  · exact ⟨fun h ↦ h.2, fun h ↦ ⟨hax, h⟩⟩
  · rw [eq_comm]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxb, h⟩⟩

/-- When `IsPosetCompl x y` and both cone extrema `e` and `f` exist under `a ≤ x ≤ b`,
`e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x` iff `IsModularTriple a y x ∧
IsModularTriple x y b`. -/
theorem isGreatest_and_isLeast_mem_relComplSet_iff_of_isPosetCompl {a b x y e f : P}
    (hax : a ≤ x) (hxb : x ≤ b) (hcompl : IsPosetCompl x y)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    (e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x) ↔
      IsModularTriple a y x ∧ IsModularTriple x y b :=
  (isGreatest_and_isLeast_mem_relComplSet_iff hax hxb he hf).trans
    (isModularTriple_pair_iff_of_isPosetCompl hax hxb hcompl).symm

/-- When `(a, y, b)` is a poset modular triple, any greatest element of
`lowerBounds (upperBounds {a, y} ∪ {b})` is automatically the least element of
`upperBounds ({a} ∪ lowerBounds {y, b})`. -/
theorem isLeast_of_isGreatest_of_isModularTriple {a b y e : P}
    (hmod : IsModularTriple a y b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) e := by
  rw [isLeast_upperBounds_iff]
  have he_eq : lowerBounds {e} = lowerBounds (upperBounds {a, y} ∪ {b}) :=
    (isGreatest_lowerBounds_iff _ e).mp he
  have hup_e : upperBounds {e} = upperBounds (lowerBounds {e}) := by
    rw [lowerBounds_singleton, upperBounds_Iic, upperBounds_singleton]
  calc
    upperBounds {e} = upperBounds (lowerBounds {e}) := hup_e
    _ = upperBounds (lowerBounds (upperBounds {a, y} ∪ {b})) := by rw [he_eq]
    _ = upperBounds ({a} ∪ lowerBounds {y, b}) := hmod.upperBounds_eq.symm

/-- Dual to `Order.isLeast_of_isGreatest_of_isModularTriple`: when `(a, y, b)` is a poset modular
triple, any least element of `upperBounds ({a} ∪ lowerBounds {y, b})` is automatically the
greatest element of `lowerBounds (upperBounds {a, y} ∪ {b})`. -/
theorem isGreatest_of_isLeast_of_isModularTriple {a b y f : P}
    (hmod : IsModularTriple a y b)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) f := by
  rw [isGreatest_lowerBounds_iff]
  have hf_eq : upperBounds {f} = upperBounds ({a} ∪ lowerBounds {y, b}) :=
    (isLeast_upperBounds_iff _ f).mp hf
  have hlow_f : lowerBounds {f} = lowerBounds (upperBounds {f}) := by
    rw [upperBounds_singleton, lowerBounds_Ici, lowerBounds_singleton]
  calc
    lowerBounds {f} = lowerBounds (upperBounds {f}) := hlow_f
    _ = lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b})) := by rw [hf_eq]
    _ = lowerBounds (upperBounds {a, y} ∪ {b}) := hmod.2.symm

/-- Poset criterion for `e = max lowerBounds (upperBounds {a, y} ∪ {b})` when `(a, y, b)` is
modular and `a ≤ x ≤ b`. -/
theorem isGreatest_mem_relComplSet_iff_of_isModularTriple {a b x y e : P}
    (hax : a ≤ x) (hxb : x ≤ b) (hmod : IsModularTriple a y b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x ↔
      lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a} ∧
        upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b} := by
  have hf := isLeast_of_isGreatest_of_isModularTriple hmod he
  have hiff := isGreatest_and_isLeast_mem_relComplSet_iff hax hxb he hf
  rwa [and_self] at hiff

/-- Poset criterion for `f = min upperBounds ({a} ∪ lowerBounds {y, b})` when `(a, y, b)` is
modular and `a ≤ x ≤ b`. -/
theorem isLeast_mem_relComplSet_iff_of_isModularTriple {a b x y f : P}
    (hax : a ≤ x) (hxb : x ≤ b) (hmod : IsModularTriple a y b)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    f ∈ relComplSet a b x ↔
      lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a} ∧
        upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b} := by
  have he := isGreatest_of_isLeast_of_isModularTriple hmod hf
  have hiff := isGreatest_and_isLeast_mem_relComplSet_iff hax hxb he hf
  rwa [and_self] at hiff

/-- Poset criterion for `e` when `IsPosetCompl x y` and `IsModularTriple a y b` hold. -/
theorem isGreatest_mem_relComplSet_iff_of_isPosetCompl_of_isModularTriple {a b x y e : P}
    (hax : a ≤ x) (hxb : x ≤ b) (hcompl : IsPosetCompl x y) (hmod : IsModularTriple a y b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x ↔ IsModularTriple a y x ∧ IsModularTriple x y b :=
  (isGreatest_mem_relComplSet_iff_of_isModularTriple hax hxb hmod he).trans
    (isModularTriple_pair_iff_of_isPosetCompl hax hxb hcompl).symm

/-- Poset criterion for `f` when `IsPosetCompl x y` and `IsModularTriple a y b` hold. -/
theorem isLeast_mem_relComplSet_iff_of_isPosetCompl_of_isModularTriple {a b x y f : P}
    (hax : a ≤ x) (hxb : x ≤ b) (hcompl : IsPosetCompl x y) (hmod : IsModularTriple a y b)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    f ∈ relComplSet a b x ↔ IsModularTriple a y x ∧ IsModularTriple x y b :=
  (isLeast_mem_relComplSet_iff_of_isModularTriple hax hxb hmod hf).trans
    (isModularTriple_pair_iff_of_isPosetCompl hax hxb hcompl).symm

end ConeExtrema

section ModularPosetCorollaries

/-- In a modular poset `P`, if `a ≤ x ≤ b`, `IsPosetCompl x y`, and `e` is the greatest lower
bound of `upperBounds {a, y} ∪ {b}`, then `e ∈ relComplSet a b x`. -/
theorem IsModularPoset.mem_relComplSet_of_isGreatest {P : Type*} [PartialOrder P]
    [IsModularPoset P] {a b x y e : P} (hax : a ≤ x) (hxb : x ≤ b)
    (hcompl : IsPosetCompl x y)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x := by
  have hmod := (@isModularPoset_iff_forall_isModularTriple P _).mp inferInstance
  exact (isGreatest_mem_relComplSet_iff_of_isPosetCompl_of_isModularTriple hax hxb hcompl
    (hmod a y b (hax.trans hxb)) he).mpr ⟨hmod a y x hax, hmod x y b hxb⟩

/-- In a modular poset `P`, if `a ≤ x ≤ b`, `IsPosetCompl x y`, and `f` is the least upper bound
of `{a} ∪ lowerBounds {y, b}`, then `f ∈ relComplSet a b x`. -/
theorem IsModularPoset.mem_relComplSet_of_isLeast {P : Type*} [PartialOrder P]
    [IsModularPoset P] {a b x y f : P} (hax : a ≤ x) (hxb : x ≤ b)
    (hcompl : IsPosetCompl x y)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    f ∈ relComplSet a b x := by
  have hmod := (@isModularPoset_iff_forall_isModularTriple P _).mp inferInstance
  exact (isLeast_mem_relComplSet_iff_of_isPosetCompl_of_isModularTriple hax hxb hcompl
    (hmod a y b (hax.trans hxb)) hf).mpr ⟨hmod a y x hax, hmod x y b hxb⟩

/-- A modular poset in which every element has an unbounded poset complement and every
`lowerBounds (upperBounds {a, y} ∪ {b})` (`a ≤ b`) admits a greatest element is relatively
complemented. -/
theorem IsModularPoset.isRelativelyComplemented_of_isGreatest {P : Type*} [PartialOrder P]
    [IsModularPoset P]
    (hcompl : ∀ x : P, ∃ y : P, IsPosetCompl x y)
    (hmax : ∀ a b y : P, a ≤ b →
      ∃ e : P, IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    IsRelativelyComplemented P := by
  rw [isRelativelyComplemented_iff]
  intro a b hab x hx
  obtain ⟨y, hy⟩ := hcompl x
  obtain ⟨e, he⟩ := hmax a b y hab
  exact ⟨e, IsModularPoset.mem_relComplSet_of_isGreatest hx.1 hx.2 hy he⟩

/-- Dual to `Order.IsModularPoset.isRelativelyComplemented_of_isGreatest`: a modular poset in
which every element has an unbounded poset complement and every
`upperBounds ({a} ∪ lowerBounds {y, b})` (`a ≤ b`) admits a least element is relatively
complemented. -/
theorem IsModularPoset.isRelativelyComplemented_of_isLeast {P : Type*} [PartialOrder P]
    [IsModularPoset P]
    (hcompl : ∀ x : P, ∃ y : P, IsPosetCompl x y)
    (hmin : ∀ a b y : P, a ≤ b →
      ∃ f : P, IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    IsRelativelyComplemented P := by
  rw [isRelativelyComplemented_iff]
  intro a b hab x hx
  obtain ⟨y, hy⟩ := hcompl x
  obtain ⟨f, hf⟩ := hmin a b y hab
  exact ⟨f, IsModularPoset.mem_relComplSet_of_isLeast hx.1 hx.2 hy hf⟩

end ModularPosetCorollaries

end PosetForcing

/-! ### 4. Sharpness Witnesses and the Graded Eight-Element Poset -/

section ForcingWitnesses

/-- In `Bool × Bool`, every element `x ∈ [a, b]` (`a ≤ b`) has the unique relative complement
`(a ⊔ xᶜ) ⊓ b`. -/
theorem bool_prod_relComplSet_eq_singleton {a b x : Bool × Bool}
    (hax : a ≤ x) (hxb : x ≤ b) :
    relComplSet a b x = {(a ⊔ xᶜ) ⊓ b} := by
  ext y
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hmem : (a ⊔ xᶜ) ⊓ b ∈ relComplSet a b x := by
      have h1 : x ⊔ ((a ⊔ xᶜ) ⊓ b) = b := by
        rw [sup_inf_left, sup_eq_right.mpr hxb, sup_left_comm x a xᶜ, sup_compl_eq_top,
          sup_top_eq, top_inf_eq]
      have h2 : x ⊓ ((a ⊔ xᶜ) ⊓ b) = a := by
        rw [← inf_assoc, inf_sup_left, inf_compl_eq_bot, sup_bot_eq,
          inf_eq_right.mpr hax, inf_eq_left.mpr (hax.trans hxb)]
      exact mem_relComplSet_iff_sup_inf.mpr ⟨h1, h2⟩
    exact eq_of_mem_relComplSet_of_isLatticeDistribTriple hy hmem
      (isDistribLattice_iff_forall_isLatticeDistribTriple.mp inferInstance x y ((a ⊔ xᶜ) ⊓ b))
      (isDistribLattice_iff_forall_isLatticeDistribTriple.mp inferInstance x ((a ⊔ xᶜ) ⊓ b) y)
  · rintro rfl
    have h1 : x ⊔ ((a ⊔ xᶜ) ⊓ b) = b := by
      rw [sup_inf_left, sup_eq_right.mpr hxb, sup_left_comm x a xᶜ, sup_compl_eq_top,
        sup_top_eq, top_inf_eq]
    have h2 : x ⊓ ((a ⊔ xᶜ) ⊓ b) = a := by
      rw [← inf_assoc, inf_sup_left, inf_compl_eq_bot, sup_bot_eq,
        inf_eq_right.mpr hax, inf_eq_left.mpr (hax.trans hxb)]
    exact mem_relComplSet_iff_sup_inf.mpr ⟨h1, h2⟩

/-- Explicit benchmark witness in `Bool × Bool`: `relComplSet (false, false) (true, true)
(true, false) = {(false, true)}`. -/
private theorem bool_prod_relComplSet_atom_witness :
    relComplSet (false, false) (true, true) (true, false) = {(false, true)} := by
  rw [bool_prod_relComplSet_eq_singleton (by decide) (by decide),
    Set.singleton_eq_singleton_iff]
  decide

/-- Sharpness witness on `PentagonN5`: `a` and `b` are distinct complements of `c` with
`(c, b, a)` distributive while `(c, a, b)` fails distributivity, `(a ⊔ c) ⊓ b ≠ a ⊔ (c ⊓ b)`,
and `relComplSet ⊥ b a = ∅` and `relComplSet a ⊤ b = ∅`. -/
theorem pentagonN5_forcing_sharpness :
    IsCompl PentagonN5.a .c ∧ IsCompl PentagonN5.b .c ∧ PentagonN5.a ≠ .b ∧
      IsLatticeDistribTriple PentagonN5.c .b .a ∧ ¬ IsLatticeDistribTriple PentagonN5.c .a .b ∧
      (PentagonN5.a ⊔ .c) ⊓ .b ≠ .a ⊔ (.c ⊓ .b) ∧
      relComplSet ⊥ PentagonN5.b .a = ∅ ∧ relComplSet PentagonN5.a ⊤ .b = ∅ := by
  refine ⟨?_, ?_, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    decide
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    decide
  · rw [isLatticeDistribTriple_iff]
    decide
  · rw [isLatticeDistribTriple_iff]
    decide
  · ext y
    simp only [mem_relComplSet_iff_sup_inf, Set.mem_empty_iff_false, iff_false]
    cases y <;> decide
  · ext y
    simp only [mem_relComplSet_iff_sup_inf, Set.mem_empty_iff_false, iff_false]
    cases y <;> decide

/-- An $8$-element graded partial order `GradedEightPoset` (`{bot, a, l, x, y, b, u, top}`) with
`a < x < b`, `IsPosetCompl x y`, and modular triples `(a, y, b)`, `(a, y, x)`, `(x, y, b)`, in
which neither `lowerBounds (upperBounds {a, y} ∪ {b})` has a greatest element nor
`upperBounds ({a} ∪ lowerBounds {y, b})` has a least element, and `relComplSet a b x = ∅`. -/
inductive GradedEightPoset : Type
  /-- Least element `⊥`. -/
  | bot
  /-- Lower endpoint `a` of the interval `[a, b]`. -/
  | a
  /-- Auxiliary lower element `l` below `y` and `b`. -/
  | l
  /-- Interior element `x ∈ [a, b]` with `a < x < b`. -/
  | x
  /-- Unbounded poset complement `y` of `x`. -/
  | y
  /-- Upper endpoint `b` of the interval `[a, b]`. -/
  | b
  /-- Auxiliary upper element `u` above `a` and `y`. -/
  | u
  /-- Greatest element `⊤`. -/
  | top
  deriving DecidableEq

namespace GradedEightPoset

/-- Computable partial-order relation on `GradedEightPoset`. -/
def le : GradedEightPoset → GradedEightPoset → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .a, .x => true
  | .a, .u => true
  | .a, .b => true
  | .l, .l => true
  | .l, .y => true
  | .l, .b => true
  | .l, .u => true
  | .x, .x => true
  | .x, .b => true
  | .y, .y => true
  | .y, .u => true
  | .b, .b => true
  | .u, .u => true
  | _, _ => false

/-- Partial order structure on `GradedEightPoset`. -/
instance instPartialOrder : PartialOrder GradedEightPoset where
  le p q := le p q = true
  le_refl p := by cases p <;> rfl
  le_trans p q r := by cases p <;> cases q <;> cases r <;> decide
  le_antisymm p q := by cases p <;> cases q <;> decide

/-- Computable decidability of `≤` on `GradedEightPoset`. -/
instance instDecidableLE : DecidableRel (· ≤ · : GradedEightPoset → GradedEightPoset → Prop) :=
  fun p q ↦ inferInstanceAs (Decidable (le p q = true))

/-- Bounded order structure on `GradedEightPoset` with `⊥ = bot` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder GradedEightPoset where
  top := .top
  le_top p := by cases p <;> rfl
  bot := .bot
  bot_le p := by cases p <;> rfl

/-- Explicit $8$-element `Fintype` structure on `GradedEightPoset`. -/
instance instFintype : Fintype GradedEightPoset where
  elems := {.bot, .a, .l, .x, .y, .b, .u, .top}
  complete p := by cases p <;> decide

/-- `GradedEightPoset` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial GradedEightPoset := ⟨⟨.bot, .top, by decide⟩⟩

/-- Strict chain `a < x < b` in `GradedEightPoset`. -/
theorem chain_a_x_b : GradedEightPoset.a < .x ∧ GradedEightPoset.x < .b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge]
  decide

/-- In `GradedEightPoset`, `x` and `y` are poset complements (`Order.IsPosetCompl`). -/
theorem isPosetCompl_x_y : IsPosetCompl GradedEightPoset.x .y := by
  rw [isPosetCompl_iff, Set.eq_univ_iff_forall, Set.eq_univ_iff_forall]
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  decide

/-- In `GradedEightPoset`, `(a, y, b)` is a poset modular triple. -/
theorem isModularTriple_a_y_b : IsModularTriple GradedEightPoset.a .y .b := by
  rw [isModularTriple_iff]
  refine ⟨by decide, ?_⟩
  ext z
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  revert z
  decide

/-- In `GradedEightPoset`, `(a, y, x)` is a poset modular triple. -/
theorem isModularTriple_a_y_x : IsModularTriple GradedEightPoset.a .y .x := by
  rw [isModularTriple_iff]
  refine ⟨by decide, ?_⟩
  ext z
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  revert z
  decide

/-- In `GradedEightPoset`, `(x, y, b)` is a poset modular triple. -/
theorem isModularTriple_x_y_b : IsModularTriple GradedEightPoset.x .y .b := by
  rw [isModularTriple_iff]
  refine ⟨by decide, ?_⟩
  ext z
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  revert z
  decide

/-- In `GradedEightPoset`, `lowerBounds (upperBounds {a, y} ∪ {b})` has no greatest element. -/
theorem not_exists_isGreatest :
    ¬ ∃ e : GradedEightPoset,
      IsGreatest (lowerBounds (upperBounds {GradedEightPoset.a, .y} ∪ {.b})) e := by
  simp only [isGreatest_lowerBounds_iff, Set.ext_iff, mem_lowerBounds, mem_upperBounds,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  decide

/-- In `GradedEightPoset`, `upperBounds ({a} ∪ lowerBounds {y, b})` has no least element. -/
theorem not_exists_isLeast :
    ¬ ∃ f : GradedEightPoset,
      IsLeast (upperBounds ({GradedEightPoset.a} ∪ lowerBounds {.y, .b})) f := by
  simp only [isLeast_upperBounds_iff, Set.ext_iff, mem_upperBounds, mem_lowerBounds,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  decide

/-- In `GradedEightPoset`, `relComplSet a b x = ∅`. -/
theorem relComplSet_a_b_x_eq_empty :
    relComplSet GradedEightPoset.a .b .x = ∅ := by
  ext z
  simp only [mem_relComplSet_iff, Set.mem_empty_iff_false, iff_false, Set.ext_iff,
    mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  revert z
  decide

end GradedEightPoset

/-- Combined sharpness witness on `Order.GradedEightPoset`: a nontrivial bounded poset with
`a < x < b`, `IsPosetCompl x y`, and modular triples `(a, y, b)`, `(a, y, x)`, `(x, y, b)`,
where neither cone extremum exists and `relComplSet a b x = ∅`. -/
theorem gradedEightPoset_extremum_necessity :
    Nontrivial GradedEightPoset ∧
      GradedEightPoset.a < .x ∧ GradedEightPoset.x < .b ∧
      IsPosetCompl GradedEightPoset.x .y ∧
      IsModularTriple GradedEightPoset.a .y .b ∧
      IsModularTriple GradedEightPoset.a .y .x ∧
      IsModularTriple GradedEightPoset.x .y .b ∧
      (¬ ∃ e : GradedEightPoset,
        IsGreatest (lowerBounds (upperBounds {GradedEightPoset.a, .y} ∪ {.b})) e) ∧
      (¬ ∃ f : GradedEightPoset,
        IsLeast (upperBounds ({GradedEightPoset.a} ∪ lowerBounds {.y, .b})) f) ∧
      relComplSet GradedEightPoset.a .b .x = ∅ :=
  ⟨inferInstance, GradedEightPoset.chain_a_x_b.1, GradedEightPoset.chain_a_x_b.2,
    GradedEightPoset.isPosetCompl_x_y, GradedEightPoset.isModularTriple_a_y_b,
    GradedEightPoset.isModularTriple_a_y_x, GradedEightPoset.isModularTriple_x_y_b,
    GradedEightPoset.not_exists_isGreatest, GradedEightPoset.not_exists_isLeast,
    GradedEightPoset.relComplSet_a_b_x_eq_empty⟩

end ForcingWitnesses

end PaperLib.Order
