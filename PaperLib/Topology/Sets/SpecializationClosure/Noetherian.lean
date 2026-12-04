module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober

import Mathlib.Topology.Order.UpperLowerSetTopology
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Specialization-Maximal Points and Directed Covers in Noetherian Spaces

Specialization-maximal points, stepwise extensions of specialization-stable subsets, irredundant
finite generic-point decompositions of closed sets, and single-member reductions of upward-directed
specialization-stable covers in Noetherian and quasi-sober Noetherian spaces.

## Main definitions

None (all results operate directly on `NoetherianSpace`, `QuasiSober`, `T0Space`, and
`StableUnderSpecialization`).

## Main results

* `PaperLib.TopologicalSpace.exists_inseparable_of_specializes_of_nonempty`: every nonempty subset
  of a Noetherian space contains an element maximal under specialization up to topological
  inseparability.
* `PaperLib.TopologicalSpace.exists_specializationMaximal_of_nonempty`: singleton-closure form of
  specialization-maximal point existence in a Noetherian $T_0$ space.
* `PaperLib.TopologicalSpace.exists_specializationMaximal_specializes_of_nonempty`:
  specialization-order form of specialization-maximal point existence in a Noetherian $T_0$ space.
* `PaperLib.TopologicalSpace.StableUnderSpecialization.union_inseparable_of_maximal`: adjoining the
  inseparability class of a complement-maximal point preserves stability under specialization.
* `PaperLib.TopologicalSpace.StableUnderSpecialization.union_singleton_of_maximal`: adjoining a
  complement-maximal point preserves stability under specialization.
* `PaperLib.TopologicalSpace.StableUnderSpecialization.exists_notMem_union_singleton_of_ne_univ`:
  every proper specialization-stable subset of a Noetherian $T_0$ space admits a strict one-point
  specialization-stable extension.
* `PaperLib.TopologicalSpace.exists_subset_of_subset_biUnion_closure_of_directed`: a subset
  contained in the closures of finitely many points covered by a nonempty upward-directed family of
  specialization-stable sets lies inside a single member of the family.
* `PaperLib.TopologicalSpace.exists_finset_antichain_closure_singleton_eq_of_isClosed`: every
  closed subset of a quasi-sober Noetherian space is the union of the closures of a finite
  specialization antichain of points in it.
* `PaperLib.TopologicalSpace.exists_finset_closure_singleton_eq_of_isClosed`: every closed subset of
  a quasi-sober Noetherian space is the union of the closures of finitely many of its points.
* `PaperLib.TopologicalSpace.exists_subset_of_isClosed_subset_iUnion_stableUnderSpecialization`:
  in a quasi-sober Noetherian space, any nonempty upward-directed indexed family of
  specialization-stable sets covering a closed set contains it in a single member.
* `exists_mem_subset_of_isClosed_subset_biUnion_stableUnderSpecialization`
  (in `PaperLib.TopologicalSpace`): set-indexed `DirectedOn` form of single-member containment
  for specialization-stable covers of closed sets in quasi-sober Noetherian spaces.
* `PaperLib.TopologicalSpace.exists_nontrivial_quasiSober_noetherianSpace_nonT1`: existence of a
  nontrivial quasi-sober Noetherian $T_0$ space that is not $T_1$.

## References

* N. Bourbaki, *Commutative Algebra. Chapters 1–7*, Springer-Verlag, Berlin, 1989,
  ISBN 3-540-19371-5.
* R. Hartshorne, *Algebraic Geometry*, Springer-Verlag, New York–Heidelberg, 1977,
  doi:10.1007/978-1-4757-3849-0.
* M. Dickmann, N. Schwartz, and M. Tressl, *Spectral Spaces*, Cambridge University Press, 2019,
  doi:10.1017/9781316543870.
-/

public section

open Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

section StepwiseExtension

variable {X : Type*} [TopologicalSpace X]

/-- In a Noetherian topological space, every nonempty subset `S` contains a point `z` that is
maximal with respect to specialization up to topological inseparability: any `y ∈ S` with `z ⤳ y`
is topologically inseparable from `z`. -/
theorem exists_inseparable_of_specializes_of_nonempty [NoetherianSpace X] {S : Set X}
    (hS : S.Nonempty) : ∃ z ∈ S, ∀ y ∈ S, z ⤳ y → Inseparable y z := by
  let cl : X → Closeds X := fun x ↦ ⟨closure ({x} : Set X), isClosed_closure⟩
  obtain ⟨_, ⟨z, hzS, rfl⟩, hmin⟩ := wellFounded_lt.has_min (cl '' S) (hS.image cl)
  refine ⟨z, hzS, fun y hyS hzy ↦ inseparable_iff_closure_eq.mpr ?_⟩
  have hle : cl y ≤ cl z := hzy.closure_subset
  have hnotlt : ¬ cl y < cl z := hmin (cl y) ⟨y, hyS, rfl⟩
  exact congrArg SetLike.coe (hle.eq_of_not_lt hnotlt)

/-- In a Noetherian $T_0$ space, every nonempty subset `S` contains a point `z` whose singleton
closure meets `S` only in `z`. -/
theorem exists_specializationMaximal_of_nonempty [NoetherianSpace X] [T0Space X] {S : Set X}
    (hS : S.Nonempty) : ∃ z ∈ S, ∀ y ∈ S, y ∈ closure ({z} : Set X) → y = z := by
  obtain ⟨z, hzS, hmax⟩ := exists_inseparable_of_specializes_of_nonempty hS
  exact ⟨z, hzS, fun y hyS hyz ↦ (hmax y hyS (specializes_iff_mem_closure.mpr hyz)).eq⟩

/-- In a Noetherian $T_0$ space, every nonempty subset `S` contains a specialization-maximal point
`z`: no point of `S` strictly specializes `z`. -/
theorem exists_specializationMaximal_specializes_of_nonempty [NoetherianSpace X] [T0Space X]
    {S : Set X} (hS : S.Nonempty) : ∃ z ∈ S, ∀ y ∈ S, z ⤳ y → y = z := by
  obtain ⟨z, hzS, hmax⟩ := exists_inseparable_of_specializes_of_nonempty hS
  exact ⟨z, hzS, fun y hyS hzy ↦ (hmax y hyS hzy).eq⟩

/-- Adjoining the topological inseparability class of a point `z` that is specialization-maximal
up to inseparability in `Yᶜ` preserves stability under specialization. -/
theorem StableUnderSpecialization.union_inseparable_of_maximal {Y : Set X}
    (hY : StableUnderSpecialization Y) {z : X}
    (hmax : ∀ y ∈ Yᶜ, z ⤳ y → Inseparable y z) :
    StableUnderSpecialization (Y ∪ {w : X | Inseparable w z}) := by
  intro x y hxy hx
  rcases hx with hxY | hxz
  · exact Or.inl (hY hxy hxY)
  · by_cases hyY : y ∈ Y
    · exact Or.inl hyY
    · exact Or.inr (hmax y hyY (hxz.specializes'.trans hxy))

/-- Adjoining a singleton `{z}` whose specializations outside `Y` collapse to `z` preserves
stability under specialization. -/
theorem StableUnderSpecialization.union_singleton_of_maximal {Y : Set X}
    (hY : StableUnderSpecialization Y) {z : X}
    (hmax : ∀ y ∈ Yᶜ, y ∈ closure ({z} : Set X) → y = z) :
    StableUnderSpecialization (Y ∪ {z}) := by
  intro x y hxy hx
  rcases hx with hxY | rfl
  · exact Or.inl (hY hxy hxY)
  · by_cases hyY : y ∈ Y
    · exact Or.inl hyY
    · exact Or.inr (hmax y hyY hxy.mem_closure)

/-- Every proper specialization-stable subset `Y ≠ Set.univ` of a Noetherian $T_0$ space admits a
point `z ∉ Y` such that `Y ∪ {z}` remains stable under specialization. -/
theorem StableUnderSpecialization.exists_notMem_union_singleton_of_ne_univ
    [NoetherianSpace X] [T0Space X] {Y : Set X} (hY : StableUnderSpecialization Y)
    (hne : Y ≠ Set.univ) : ∃ z ∉ Y, StableUnderSpecialization (Y ∪ {z}) := by
  obtain ⟨z, hz, hmax⟩ := exists_specializationMaximal_of_nonempty (nonempty_compl.mpr hne)
  exact ⟨z, hz, StableUnderSpecialization.union_singleton_of_maximal hY hmax⟩

end StepwiseExtension

section DirectedCovers

variable {X : Type*} [TopologicalSpace X]

/-- If a nonempty upward-directed family `V` of specialization-stable subsets covers a finite set
`F` of points, then any subset `Z` contained in `⋃ x ∈ F, closure {x}` lies inside a single member
`V j`. -/
theorem exists_subset_of_subset_biUnion_closure_of_directed {ι : Type*} [Nonempty ι]
    {V : ι → Set X} (hdir : Directed (· ⊆ ·) V)
    (hspec : ∀ i, StableUnderSpecialization (V i)) {F : Finset X}
    (hF : (F : Set X) ⊆ ⋃ i, V i) {Z : Set X}
    (hZ : Z ⊆ ⋃ x ∈ F, closure ({x} : Set X)) : ∃ j : ι, Z ⊆ V j := by
  obtain ⟨j, hj⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hF
  refine ⟨j, fun z hz ↦ ?_⟩
  obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hZ hz)
  exact hspec j (specializes_iff_mem_closure.mpr hzx) (hj (Finset.mem_coe.mpr hxF))

/-- In a quasi-sober Noetherian space, every closed subset `Z` is the union of the singleton
closures of a finite specialization antichain `F ⊆ Z`. -/
theorem exists_finset_antichain_closure_singleton_eq_of_isClosed [NoetherianSpace X]
    [QuasiSober X] {Z : Set X} (hZ : IsClosed Z) :
    ∃ F : Finset X, (F : Set X) ⊆ Z ∧ IsAntichain (· ⤳ ·) (F : Set X) ∧
      Z = ⋃ x ∈ F, closure ({x} : Set X) := by
  obtain ⟨S, hSf, hSc, hSi, hSant, hZeq⟩ :=
    TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace hZ
  let g : S → X := fun t ↦ (hSi t.1 t.2).genericPoint
  have hg_cl (t : S) : closure ({g t} : Set X) = t.1 :=
    (hSi t.1 t.2).closure_genericPoint (hSc t.1 t.2)
  have hg_mem (t : S) : g t ∈ t.1 :=
    ((hSi t.1 t.2).isGenericPoint_genericPoint (hSc t.1 t.2)).mem
  have : Finite S := hSf.to_subtype
  have hF_fin : (range g).Finite := finite_range g
  refine ⟨hF_fin.toFinset, ?_, ?_, ?_⟩
  · rw [hF_fin.coe_toFinset, hZeq]
    rintro _ ⟨t, rfl⟩
    exact subset_sUnion_of_mem t.2 (hg_mem t)
  · rw [hF_fin.coe_toFinset]
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne hsp
    have ht_ne : t₂.1 ≠ t₁.1 := fun heq ↦ hne (congrArg g (Subtype.ext heq.symm))
    have ht_sub : t₂.1 ⊆ t₁.1 := by
      rw [← hg_cl t₂, ← hg_cl t₁]
      exact hsp.closure_subset
    exact hSant t₂.2 t₁.2 ht_ne ht_sub
  · ext y
    simp only [hZeq, mem_sUnion, mem_iUnion, hF_fin.mem_toFinset, mem_range]
    constructor
    · rintro ⟨t, htS, hyt⟩
      exact ⟨g ⟨t, htS⟩, ⟨⟨t, htS⟩, rfl⟩, (hg_cl ⟨t, htS⟩).symm ▸ hyt⟩
    · rintro ⟨_, ⟨t, rfl⟩, hyt⟩
      exact ⟨t.1, t.2, hg_cl t ▸ hyt⟩

/-- In a quasi-sober Noetherian space, every closed subset `Z` is the union of the closures of
finitely many points of `Z`. -/
theorem exists_finset_closure_singleton_eq_of_isClosed [NoetherianSpace X] [QuasiSober X]
    {Z : Set X} (hZ : IsClosed Z) :
    ∃ F : Finset X, (F : Set X) ⊆ Z ∧ Z = ⋃ x ∈ F, closure ({x} : Set X) := by
  obtain ⟨F, hFZ, _, hZeq⟩ := exists_finset_antichain_closure_singleton_eq_of_isClosed hZ
  exact ⟨F, hFZ, hZeq⟩

/-- In a quasi-sober Noetherian space, if a nonempty upward-directed indexed family of
specialization-stable subsets covers a closed subset `Z`, then a single member contains `Z`. -/
theorem exists_subset_of_isClosed_subset_iUnion_stableUnderSpecialization [NoetherianSpace X]
    [QuasiSober X] {ι : Type*} [Nonempty ι] {V : ι → Set X} (hdir : Directed (· ⊆ ·) V)
    (hspec : ∀ i, StableUnderSpecialization (V i)) {Z : Set X} (hZ : IsClosed Z)
    (hcov : Z ⊆ ⋃ i, V i) : ∃ j : ι, Z ⊆ V j := by
  obtain ⟨F, hFZ, hZeq⟩ := exists_finset_closure_singleton_eq_of_isClosed hZ
  exact exists_subset_of_subset_biUnion_closure_of_directed hdir hspec (hFZ.trans hcov) hZeq.subset

/-- In a quasi-sober Noetherian space, if a family `V` of specialization-stable subsets is
upward-directed on a nonempty index set `c` and covers a closed subset `Z`, then `Z ⊆ V j` for
some `j ∈ c`. -/
theorem exists_mem_subset_of_isClosed_subset_biUnion_stableUnderSpecialization
    [NoetherianSpace X] [QuasiSober X] {ι : Type*} {V : ι → Set X} {c : Set ι}
    (hc : c.Nonempty) (hdir : DirectedOn (fun i j ↦ V i ⊆ V j) c)
    (hspec : ∀ i ∈ c, StableUnderSpecialization (V i)) {Z : Set X} (hZ : IsClosed Z)
    (hcov : Z ⊆ ⋃ i ∈ c, V i) : ∃ j ∈ c, Z ⊆ V j := by
  rw [biUnion_eq_iUnion] at hcov
  have : Nonempty c := hc.to_subtype
  obtain ⟨⟨j, hjc⟩, hj⟩ :=
    exists_subset_of_isClosed_subset_iUnion_stableUnderSpecialization
      (directed_comp.2 hdir.directed_val) (fun i ↦ hspec i.1 i.2) hZ hcov
  exact ⟨j, hjc, hj⟩

end DirectedCovers

/-- Concrete non-vacuity witness: the Alexandrov upper-set space on `Fin 2` is a nontrivial
quasi-sober Noetherian $T_0$ space that is not $T_1$. -/
theorem exists_nontrivial_quasiSober_noetherianSpace_nonT1 :
    ∃ (X : Type) (_ : _root_.TopologicalSpace X) (_ : Nontrivial X),
      QuasiSober X ∧ NoetherianSpace X ∧ T0Space X ∧ ¬ T1Space X := by
  let W := WithUpperSet (Fin 2)
  let p0 : W := WithUpperSet.toUpperSet 0
  let p1 : W := WithUpperSet.toUpperSet 1
  have heq0_or_eq1 (y : W) : y = p0 ∨ y = p1 := by
    rcases h : WithUpperSet.ofUpperSet y with ⟨_ | _ | n, hn⟩
    · exact Or.inl (WithUpperSet.ofUpperSet_inj.mp (h.trans (Fin.ext rfl)))
    · exact Or.inr (WithUpperSet.ofUpperSet_inj.mp (h.trans (Fin.ext rfl)))
    · omega
  have hnt : Nontrivial W := WithUpperSet.ofUpperSet.nontrivial
  have hfin : Finite W := Finite.of_equiv (Fin 2) WithUpperSet.toUpperSet
  have ht0 : T0Space W := ⟨fun x y h ↦ WithUpperSet.ofUpperSet_inj.mp <|
    le_antisymm (WithUpperSet.ofUpperSet_le_ofUpperSet.mpr h.specializes')
      (WithUpperSet.ofUpperSet_le_ofUpperSet.mpr h.specializes)⟩
  have hqs : QuasiSober W := by
    refine ⟨fun {S} hSirr hScl ↦ ?_⟩
    by_cases hp1 : p1 ∈ S
    · refine ⟨p1, subset_antisymm (closure_minimal (singleton_subset_iff.mpr hp1) hScl) ?_⟩
      intro y _
      rw [← specializes_iff_mem_closure]
      change WithUpperSet.toUpperSet 1 ⤳ WithUpperSet.toUpperSet (WithUpperSet.ofUpperSet y)
      exact WithUpperSet.toUpperSet_specializes_toUpperSet.mpr (Fin.le_last _)
    · obtain ⟨w, hwS⟩ := hSirr.nonempty
      have hw0 : w = p0 := (heq0_or_eq1 w).resolve_right fun h ↦ hp1 (h ▸ hwS)
      have hSeq : S = {p0} := subset_antisymm
        (fun y hyS ↦ mem_singleton_iff.mpr ((heq0_or_eq1 y).resolve_right fun h ↦ hp1 (h ▸ hyS)))
        (singleton_subset_iff.mpr (hw0 ▸ hwS))
      exact ⟨p0, hSeq ▸ hScl.closure_eq⟩
  have hnot_t1 : ¬ T1Space W := by
    intro ht1
    have hsp : p1 ⤳ p0 := WithUpperSet.toUpperSet_specializes_toUpperSet.mpr (Fin.zero_le 1)
    have hmem : p0 ∈ ({p1} : Set W) := hsp.mem_closed isClosed_singleton rfl
    have heq : (0 : Fin 2) = 1 := WithUpperSet.toUpperSet_inj.mp (mem_singleton_iff.mp hmem)
    exact Fin.zero_ne_one heq
  exact ⟨W, inferInstance, hnt, hqs, Finite.to_noetherianSpace, ht0, hnot_t1⟩

end PaperLib.TopologicalSpace
