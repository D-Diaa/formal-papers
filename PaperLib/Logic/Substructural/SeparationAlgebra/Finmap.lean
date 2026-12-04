module

public import PaperLib.Logic.Substructural.SeparationAlgebra
public import Mathlib.Data.Finmap

import Mathlib.Data.Fintype.EquivFin

/-!
# Cancellative Separation Algebras of Finite Partial Maps

Develops pointwise well-formedness invariants (`PaperLib.Finmap.PointwiseWF`) on Mathlib's
`Finmap (fun _ : ι ↦ β)` of finite-domain partial maps over the canonical cancellative
partial commutative monoid structure from `PaperLib.Logic.Substructural.SeparationAlgebra`
(empty map `∅`, domain disjointness `Finmap.Disjoint`, and left-biased union `∪`), proves
closure (`isSepClosed_pointwiseWF`) and separation-compatibility (`isSepCompatible_pointwiseWF`)
for pointwise invariants, establishes fresh-key existence for infinite key types, and shows
sharpness of the disjointness hypothesis for union compatibility.

## Main definitions

- `PaperLib.Finmap.PointwiseWF`: pointwise invariant `∀ k v, m.lookup k = some v → P k v`.

## Main results

- `PaperLib.Finmap.sepZero_eq`, `PaperLib.Finmap.sepDisj_iff`, `PaperLib.Finmap.sepMul_eq`:
  simplification equations for `PartialCommMonoid` operations on `Finmap`.
- `PaperLib.Finmap.pointwiseWF_def`, `PaperLib.Finmap.pointwiseWF_iff`,
  `PaperLib.Finmap.pointwiseWF_empty`, `PaperLib.Finmap.pointwiseWF_insert`,
  `PaperLib.Finmap.pointwiseWF_erase`: basic preservation laws for `PointwiseWF`.
- `PaperLib.Finmap.isSepClosed_pointwiseWF`, `PaperLib.Finmap.isSepCompatible_pointwiseWF`,
  `PaperLib.Finmap.pointwiseWF_union_iff`: closure and compatibility of `PointwiseWF` under
  disjoint union.
- `PaperLib.Finmap.exists_fresh_key`: existence of an unmapped key for any `Finmap` over an
  infinite key type.
- `PaperLib.Finmap.not_isSepCompatible_without_disjoint`: sharpness counterexample showing that
  dropping disjointness breaks compatibility of `PointwiseWF` with left-biased union.

## References

- P. W. O'Hearn and D. J. Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. **5** (1999),
  no. 2, 215–244, doi:10.2307/421090.
- P. Jipsen and T. Litak, *An Algebraic Glimpse at Bunched Implications and Separation Logic*,
  in *Hiroakira Ono on Substructural Logics*, Springer, 2021, doi:10.1007/978-3-030-76920-8_5.

## Tags

separation algebra, finite partial maps, well-formedness, disjoint union
-/

public section

namespace PaperLib.Finmap

open PaperLib.SeparationLogic

section SeparationInstance

variable {ι : Type*} {β : Type*} [DecidableEq ι]

/-- Simplification of `PartialCommMonoid.emp` on `Finmap`. -/
@[simp]
theorem sepZero_eq : (PartialCommMonoid.emp : Finmap (fun _ : ι ↦ β)) = ∅ :=
  rfl

/-- Simplification of `PartialCommMonoid.disjoint` on `Finmap`. -/
@[simp, grind =]
theorem sepDisj_iff (m₁ m₂ : Finmap (fun _ : ι ↦ β)) :
    PartialCommMonoid.disjoint m₁ m₂ ↔ m₁.Disjoint m₂ :=
  Iff.rfl

/-- Simplification of `PartialCommMonoid.union` on `Finmap`. -/
@[simp, grind =]
theorem sepMul_eq (m₁ m₂ : Finmap (fun _ : ι ↦ β)) :
    PartialCommMonoid.union m₁ m₂ = m₁ ∪ m₂ :=
  rfl

end SeparationInstance

section PointwiseWellFormedness

variable {ι : Type*} {β : Type*} [DecidableEq ι]

/-- Pointwise well-formedness predicate on a finite partial map: every mapped `(k, v)`
satisfies `P k v`. -/
@[expose]
def PointwiseWF (P : ι → β → Prop) (m : Finmap (fun _ : ι ↦ β)) : Prop :=
  ∀ k v, m.lookup k = some v → P k v

/-- Definitional unfolding of `PaperLib.Finmap.PointwiseWF`. -/
theorem pointwiseWF_def (P : ι → β → Prop) (m : Finmap (fun _ : ι ↦ β)) :
    PointwiseWF P m = ∀ k v, m.lookup k = some v → P k v :=
  rfl

/-- Characterization of `PaperLib.Finmap.PointwiseWF`. -/
theorem pointwiseWF_iff (P : ι → β → Prop) (m : Finmap (fun _ : ι ↦ β)) :
    PointwiseWF P m ↔ ∀ k v, m.lookup k = some v → P k v :=
  Iff.rfl

/-- The empty map satisfies `PointwiseWF P` for any `P`. -/
@[simp]
theorem pointwiseWF_empty (P : ι → β → Prop) :
    PointwiseWF P (∅ : Finmap (fun _ : ι ↦ β)) := by
  intro k v hk
  simp at hk

/-- Inserting `(k, v)` preserves `PointwiseWF P` whenever `P k v` holds. -/
theorem pointwiseWF_insert {P : ι → β → Prop} {m : Finmap (fun _ : ι ↦ β)} {k : ι} {v : β}
    (hm : PointwiseWF P m) (hkv : P k v) : PointwiseWF P (m.insert k v) := by
  intro k' v' hk'
  by_cases h : k' = k
  · subst h
    simp only [Finmap.lookup_insert, Option.some.injEq] at hk'
    subst hk'
    exact hkv
  · rw [Finmap.lookup_insert_of_ne m h] at hk'
    exact hm k' v' hk'

/-- Erasing a key preserves `PointwiseWF P`. -/
theorem pointwiseWF_erase {P : ι → β → Prop} {m : Finmap (fun _ : ι ↦ β)} (k : ι)
    (hm : PointwiseWF P m) : PointwiseWF P (m.erase k) := by
  intro k' v' hk'
  by_cases h : k' = k
  · subst h
    simp at hk'
  · rw [Finmap.lookup_erase_ne h] at hk'
    exact hm k' v' hk'

/-- `PointwiseWF P` is closed under empty map and separation composition. -/
theorem isSepClosed_pointwiseWF (P : ι → β → Prop) :
    IsSepClosed (PointwiseWF (β := β) P) := by
  rw [isSepClosed_iff]
  refine ⟨pointwiseWF_empty P, ?_⟩
  intro m₁ m₂ _ hm₁ hm₂ k v hkv
  rw [sepMul_eq] at hkv
  by_cases hk : k ∈ m₁
  · rw [Finmap.lookup_union_left hk] at hkv
    exact hm₁ k v hkv
  · rw [Finmap.lookup_union_right hk] at hkv
    exact hm₂ k v hkv

/-- `PointwiseWF P` is compatible with disjoint finite-map union. -/
theorem isSepCompatible_pointwiseWF (P : ι → β → Prop) :
    IsSepCompatible (PointwiseWF (β := β) P) := by
  rw [isSepCompatible_iff]
  intro m₁ m₂ hdisj hm
  rw [sepDisj_iff] at hdisj
  rw [sepMul_eq] at hm
  constructor
  · intro k v hk
    have hm1 : k ∈ m₁ := Finmap.mem_of_lookup_eq_some hk
    apply hm k v
    simpa [Finmap.lookup_union_left hm1] using hk
  · intro k v hk
    have hm2 : k ∈ m₂ := Finmap.mem_of_lookup_eq_some hk
    have hnot1 : k ∉ m₁ := fun h1 ↦ hdisj k h1 hm2
    apply hm k v
    simpa [Finmap.lookup_union_right hnot1] using hk

/-- For disjoint finite maps, `PointwiseWF P (m₁ ∪ m₂)` holds if and only if both `m₁` and `m₂`
satisfy `PointwiseWF P`. -/
theorem pointwiseWF_union_iff {P : ι → β → Prop} {m₁ m₂ : Finmap (fun _ : ι ↦ β)}
    (hdisj : m₁.Disjoint m₂) :
    PointwiseWF P (m₁ ∪ m₂) ↔ PointwiseWF P m₁ ∧ PointwiseWF P m₂ :=
  union_mem_iff_of_compatible
    (isSepClosed_pointwiseWF P) (isSepCompatible_pointwiseWF P) ((sepDisj_iff m₁ m₂).2 hdisj)

/-- Every finite partial map over an infinite key type admits a fresh key outside its domain. -/
theorem exists_fresh_key [Infinite ι] (m : Finmap (fun _ : ι ↦ β)) :
    ∃ k : ι, m.lookup k = none := by
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset m.keys
  refine ⟨k, Finmap.lookup_eq_none.mpr ?_⟩
  exact fun hmem ↦ hk (Finmap.mem_keys.mpr hmem)

end PointwiseWellFormedness

section Witnesses

/-- Sharpness counterexample: dropping the disjointness hypothesis breaks compatibility of
`PointwiseWF` with left-biased union `∪`, because an overlapping key in `m₁` shadows an invalid
entry in `m₂`. -/
theorem not_isSepCompatible_without_disjoint {ι β : Type*} [DecidableEq ι] [Nonempty ι]
    [Nontrivial β] :
    ∃ (P : ι → β → Prop) (m₁ m₂ : Finmap (fun _ : ι ↦ β)),
      PointwiseWF P (m₁ ∪ m₂) ∧ ¬ PointwiseWF P m₂ := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  obtain ⟨v₁, v₂, hne⟩ := ‹Nontrivial β›.exists_pair_ne
  let P : ι → β → Prop := fun _ v ↦ v = v₁
  let m₁ : Finmap (fun _ : ι ↦ β) := Finmap.singleton k v₁
  let m₂ : Finmap (fun _ : ι ↦ β) := Finmap.singleton k v₂
  refine ⟨P, m₁, m₂, ?_, ?_⟩
  · rw [pointwiseWF_iff]
    intro k' v hk
    have hkmem : k' ∈ m₁ ∪ m₂ := Finmap.mem_of_lookup_eq_some hk
    rw [Finmap.mem_union] at hkmem
    have hkeq : k' = k := by
      rcases hkmem with h | h <;> exact (Finmap.mem_singleton _ _ _).1 h
    rw [hkeq] at hk
    have hkm1 : k ∈ m₁ := (Finmap.mem_singleton _ _ _).2 rfl
    rw [Finmap.lookup_union_left hkm1] at hk
    have hlookup : m₁.lookup k = some v₁ := Finmap.lookup_singleton_eq
    rw [hlookup, Option.some.injEq] at hk
    exact hk.symm
  · intro h2
    have hlookup : m₂.lookup k = some v₂ := Finmap.lookup_singleton_eq
    exact hne (h2 k v₂ hlookup).symm

end Witnesses

end PaperLib.Finmap
