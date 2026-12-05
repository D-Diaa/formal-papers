module

public import PaperLib.Topology.BooleanSpace.TrimPartition

import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Finite Trim Refinements, Clean Interiors, and Regular Extensions

Structural refinement and extension theorems for semi-trim and trim `PosetPartition`s of Boolean
spaces, following Pierce (1972), Hansoul (1985), and Apps (2023): finite minimal-type generators,
finite pairwise-disjoint trim refinements of compact-open sets, finite foundations of compact
closures, closedness and finiteness of minimal parts, clean interiors, non-separatedness of
non-trim indices, and the preservation and existence of regular extensions.

## Main declarations

Inside `TopologicalSpace.PosetPartition`:
- `IsSemiTrim.finite_minElems_and_upperClosure`, `IsSemiTrim.finite_minElems_type`,
  `IsSemiTrim.type_eq_upperClosure_minElems`, `IsSemiTrim.exists_finset_trim_partition`: finite
  minimal types and pairwise-disjoint trim refinements of compact-open subsets.
- `IsSemiTrim.hasFiniteFoundation_of_isCompact_closure_partUnion`,
  `IsSemiTrim.mem_finiteFoundationSet_of_isCompact_closure_part`,
  `IsTrim.isClosed_part_of_mem_minElems`, `IsTrim.finite_part_iff`: finite foundations of compact
  closures and finiteness characterization of parts.
- `cleanInterior`, `cleanInterior_part`, `cleanInterior_isTrimSet_iff`, `cleanInterior_isTrim`:
  the clean interior of a semi-trim `P`-partition as a trim `↥X.trimIndex`-partition with
  identical trim sets.
- `IsSemiTrim.not_isSeparated_of_notMem_trimIndex`: indices outside `X.trimIndex` are not separated
  in `P`.
- `IsRegularExtension`, `IsRegularExtension.isTrimSet_iff`, `IsRegularExtension.trimIndex_eq`,
  `IsRegularExtension.image_irreflexiveSet_eq`, `IsRegularExtension.isSemiTrim`: regular extensions
  preserve trim sets, trim indices, irreflexive elements, and semi-trimness.
- `IsTrim.exists_complete_isSemiTrim_regular_extension`: existence of complete semi-trim regular
  extensions on second-countable Boolean spaces.
-/

public section

universe u v w

namespace TopologicalSpace.PosetPartition

open PaperLib (IsBooleanSpace)
open scoped PaperLib

section FiniteRefinementAndFoundation

variable {W : Type u} {P : Type v} [TopologicalSpace W] [Order.PosetOrder P]

private lemma mem_derivedSet_iff_forall_open {S : Set W} {x : W} :
    x ∈ derivedSet S ↔ ∀ U : Set W, IsOpen U → x ∈ U → ∃ y ∈ U ∩ S, y ≠ x := by
  rw [mem_derivedSet, accPt_iff_nhds]
  exact ⟨fun h U hU hx ↦ h U (hU.mem_nhds hx), fun h U hU ↦
    let ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    let ⟨y, ⟨hyV, hyS⟩, hne⟩ := h V hVo hxV
    ⟨y, ⟨hVU hyV, hyS⟩, hne⟩⟩

private lemma IsTrimSet.type_eq {X : PosetPartition W P} {p : P} {A : CompactOpens W}
    (hA : X.IsTrimSet p A) : X.type (A : Set W) = Order.PosetOrder.upperClosure {p} :=
  (isTrimSet_iff.mp hA).1

private lemma IsTrimSet.subsingleton_inter {X : PosetPartition W P} {p : P} {A : CompactOpens W}
    (hA : X.IsTrimSet p A) (hp : p ∈ Order.PosetOrder.irreflexiveSet P) :
    Set.Subsingleton ((A : Set W) ∩ X.part p) :=
  (isTrimSet_iff.mp hA).2 hp

private lemma IsTrimSet.mem_type_self {X : PosetPartition W P} {p : P} {A : CompactOpens W}
    (hA : X.IsTrimSet p A) : p ∈ X.type (A : Set W) :=
  mem_type.mpr hA.nonempty_inter_part

private lemma IsSemiTrim.hasTrimBasis {X : PosetPartition W P} (hX : X.IsSemiTrim) :
    X.HasTrimBasis := (isSemiTrim_iff.mp hX).1

private lemma IsSemiTrim.isFull {X : PosetPartition W P} (hX : X.IsSemiTrim) :
    X.IsFull := (isSemiTrim_iff.mp hX).2.1

private lemma IsSemiTrim.cleanDense {X : PosetPartition W P} (hX : X.IsSemiTrim) :
    X.CleanDense := (isSemiTrim_iff.mp hX).2.2

private lemma IsTrim.hasTrimBasis {X : PosetPartition W P} (hX : X.IsTrim) :
    X.HasTrimBasis := (isTrim_iff.mp hX).1

private lemma IsTrim.isFull {X : PosetPartition W P} (hX : X.IsTrim) :
    X.IsFull := (isTrim_iff.mp hX).2.1

private lemma exists_finset_trim_cover {X : PosetPartition W P}
    (hX : X.HasTrimBasis) (A : CompactOpens W) :
    ∃ (n : ℕ) (C : Fin n → CompactOpens W) (p : Fin n → P),
      (∀ i, X.IsTrimSet (p i) (C i)) ∧
      (∀ i, C i ≤ A) ∧
      (A : Set W) = ⋃ i, (C i : Set W) := by
  classical
  have hcov : ∀ x : (A : Set W),
      ∃ (p : P) (C : CompactOpens W), x.1 ∈ C ∧ C ≤ A ∧ X.IsTrimSet p C :=
    fun x ↦ hasTrimBasis_iff.mp hX x.1 (A : Set W) A.isOpen x.2
  choose q B hxB hBA hB using hcov
  obtain ⟨t, ht⟩ := A.isCompact.elim_finite_subcover (fun x : (A : Set W) ↦ (B x : Set W))
    (fun x ↦ (B x).isOpen) fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hxB ⟨w, hw⟩⟩
  let e := t.equivFin
  refine ⟨t.card, fun i ↦ B (e.symm i).1, fun i ↦ q (e.symm i).1,
    fun i ↦ hB (e.symm i).1, fun i ↦ hBA (e.symm i).1, ?_⟩
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.iUnion_subset fun i ↦ hBA (e.symm i).1)
  obtain ⟨x, hxt, hwx⟩ := Set.mem_iUnion₂.mp (ht hw)
  exact Set.mem_iUnion.mpr ⟨e ⟨x, hxt⟩, by simpa using hwx⟩

/-- For a semi-trim `P`-partition `X` of a topological space `W` and any `A : CompactOpens W`,
`minElems (X.type A)` is finite, contained in `X.trimIndex`, and generates `X.type A` as its
upper closure. -/
theorem IsSemiTrim.finite_minElems_and_upperClosure {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (A : CompactOpens W) :
    let F := Order.PosetOrder.minElems (X.type (A : Set W))
    F.Finite ∧ F ⊆ X.trimIndex ∧
      X.type (A : Set W) = Order.PosetOrder.upperClosure F := by
  classical
  obtain ⟨n, C, p, hC, hCA, hcov⟩ := exists_finset_trim_cover hX.hasTrimBasis A
  have htypeA : X.type (A : Set W) = Order.PosetOrder.upperClosure (Set.range p) := by
    rw [hcov, X.type_iUnion]
    ext r; simp only [Set.mem_iUnion, Order.PosetOrder.mem_upperClosure, Set.mem_range]
    refine ⟨fun ⟨i, hri⟩ ↦ ?_, fun ⟨_, ⟨i, rfl⟩, hle⟩ ↦ ?_⟩
    · rw [(hC i).type_eq] at hri; obtain ⟨_, rfl, hle⟩ := hri; exact ⟨p i, ⟨i, rfl⟩, hle⟩
    · exact ⟨i, by rw [(hC i).type_eq]; exact ⟨p i, rfl, hle⟩⟩
  have hFsub : Order.PosetOrder.minElems (X.type (A : Set W)) ⊆ Set.range p := by
    intro q ⟨hqA, hmin⟩
    rw [htypeA] at hqA
    obtain ⟨r, ⟨i, rfl⟩, hrq⟩ := hqA
    exact ⟨i, hmin (p i) (X.type_mono (hCA i) (hC i).mem_type_self) hrq⟩
  refine ⟨(Set.finite_range p).subset hFsub, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hFsub hq; exact (hC i).mem_trimIndex
  · refine Set.Subset.antisymm ?_ (fun r ⟨q, hqF, hqr⟩ ↦
      Order.PosetOrder.isUpperSet_iff.mp (X.isUpperSet_type A.isOpen) hqr hqF.1)
    intro r hrA
    rw [htypeA] at hrA
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ Order.PosetOrder.le (p i) r
    have hSne : S.Nonempty := by
      obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hrA
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩⟩
    have hmin_exists : ∀ (T : Finset (Fin n)), T.Nonempty →
        ∃ j ∈ T, ∀ k ∈ T, Order.PosetOrder.le (p k) (p j) → p k = p j := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨j, hjs, hjmin⟩ := ih hs
          by_cases haj : Order.PosetOrder.le (p a) (p j)
          · refine ⟨a, Finset.mem_insert_self a s, fun k hk hka ↦ ?_⟩
            rcases Finset.mem_insert.mp hk with rfl | hks
            · rfl
            · have hkj := Order.PosetOrder.le_trans hka haj
              exact Order.PosetOrder.le_antisymm hka ((hjmin k hks hkj) ▸ haj)
          · refine ⟨j, Finset.mem_insert_of_mem hjs, fun k hk hkj ↦ ?_⟩
            rcases Finset.mem_insert.mp hk with rfl | hks
            · exact (haj hkj).elim
            · exact hjmin k hks hkj
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          exact ⟨a, Finset.mem_singleton_self a, fun k hk _ ↦
            congrArg p (Finset.mem_singleton.mp hk)⟩
    obtain ⟨j, hjS, hjmin⟩ := hmin_exists S hSne
    have hpjr : Order.PosetOrder.le (p j) r := (Finset.mem_filter.mp hjS).2
    refine ⟨p j, ⟨X.type_mono (hCA j) (hC j).mem_type_self, fun u huA hupj ↦ ?_⟩, hpjr⟩
    rw [htypeA] at huA
    obtain ⟨_, ⟨k, rfl⟩, hku⟩ := huA
    have hkS : k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, Order.PosetOrder.le_trans (Order.PosetOrder.le_trans hku hupj) hpjr⟩
    have hpkpj : p k = p j := hjmin k hkS (Order.PosetOrder.le_trans hku hupj)
    exact Order.PosetOrder.le_antisymm hupj (hpkpj ▸ hku)

/-- Finiteness of minimal types: `minElems (X.type A)` is finite for any semi-trim
`P`-partition. -/
theorem IsSemiTrim.finite_minElems_type {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (A : CompactOpens W) :
    (Order.PosetOrder.minElems (X.type (A : Set W))).Finite :=
  (hX.finite_minElems_and_upperClosure A).1

/-- Upper-closure generation of types: `X.type A = upperClosure (minElems (X.type A))`. -/
theorem IsSemiTrim.type_eq_upperClosure_minElems {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (A : CompactOpens W) :
    X.type (A : Set W) =
      Order.PosetOrder.upperClosure (Order.PosetOrder.minElems (X.type (A : Set W))) :=
  (hX.finite_minElems_and_upperClosure A).2.2

private lemma compactOpens_disjoint_coe [T2Space W] {A B : CompactOpens W}
    (h : Disjoint A B) : Disjoint (A : Set W) (B : Set W) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  have hbot : A ⊓ B = ⊥ := disjoint_iff.mp h
  simpa using congrArg (fun K : CompactOpens W ↦ (K : Set W)) hbot

private lemma disjointify_fin {m : ℕ} [T2Space W] (E : Fin m → CompactOpens W) :
    let G : Fin m → CompactOpens W := fun k ↦
      E k \ ((Finset.univ.filter fun l : Fin m ↦ l < k).sup E)
    (∀ k, G k ≤ E k) ∧ Pairwise (fun k l ↦ Disjoint (G k) (G l)) ∧
      ((Finset.univ.sup G : CompactOpens W) : Set W) = ⋃ k, (E k : Set W) := by
  classical
  dsimp only
  set G : Fin m → CompactOpens W := fun k ↦
    E k \ ((Finset.univ.filter fun l : Fin m ↦ l < k).sup E)
  refine ⟨fun _ ↦ sdiff_le, fun k l hne ↦ ?_, ?_⟩
  · change Disjoint (G k) (G l)
    rw [disjoint_iff]; ext w
    simp only [CompactOpens.coe_inf, CompactOpens.coe_bot, Set.mem_inter_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨hwk, hwl⟩
    have hmem : ∀ a b : Fin m, a < b → w ∈ (E a : Set W) →
        w ∈ (((Finset.univ.filter fun r : Fin m ↦ r < b).sup E : CompactOpens W) : Set W) := by
      intro a b hab hwa; rw [CompactOpens.coe_finsetSup]
      exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, hwa⟩
    rcases lt_or_gt_of_ne hne with hkl | hlk
    · exact hwl.2 (hmem k l hkl hwk.1)
    · exact hwk.2 (hmem l k hlk hwl.1)
  · rw [CompactOpens.coe_finsetSup]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun k _ ↦
      Set.Subset.trans (sdiff_le : G k ≤ E k)
        (Set.subset_iUnion (fun i ↦ (E i : Set W)) k)) fun w hw ↦ ?_
    obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hw
    have hex : ∃ r : ℕ, ∃ hr : r < m, w ∈ (E ⟨r, hr⟩ : Set W) := ⟨k.1, k.2, hwk⟩
    let j := Nat.find hex
    obtain ⟨hj_lt, hwj⟩ := Nat.find_spec hex
    refine Set.mem_iUnion₂.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, hwj, ?_⟩
    rw [CompactOpens.coe_finsetSup]; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists]
    exact fun l hlj hwl ↦ Nat.find_min hex hlj ⟨l.2, hwl⟩

/-- Finite pairwise-disjoint trim refinement of any `A : CompactOpens W` in a semi-trim
`P`-partition of a Boolean space `W`, with one `p`-trim piece for each minimal reflexive `p` and
bijectively one `p`-trim piece per point of `A ∩ X.part p` for each minimal irreflexive `p`. -/
theorem IsSemiTrim.exists_finset_trim_partition [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (A : CompactOpens W) :
    let F := Order.PosetOrder.minElems (X.type (A : Set W))
    ∃ s : Finset (CompactOpens W),
      (s : Set (CompactOpens W)).Pairwise Disjoint ∧
      s.sup id = A ∧
      (∀ C ∈ s, ∃ p ∈ F, X.IsTrimSet p C) ∧
      (∀ p ∈ F, p ∈ Order.PosetOrder.reflexiveSet P →
        ∃! C : CompactOpens W, C ∈ s ∧ X.IsTrimSet p C) ∧
      (∀ p ∈ F, p ∈ Order.PosetOrder.irreflexiveSet P →
        ((A : Set W) ∩ X.part p).Finite ∧
        ∀ w ∈ (A : Set W) ∩ X.part p,
          ∃! C : CompactOpens W, C ∈ s ∧ X.IsTrimSet p C ∧ w ∈ C) := by
  classical
  set F := Order.PosetOrder.minElems (X.type (A : Set W))
  obtain ⟨hFfin, hFidx, hAeq⟩ := hX.finite_minElems_and_upperClosure A
  obtain ⟨n, C₀, p₀, hC₀, hC₀A, hcov₀⟩ := exists_finset_trim_cover hX.hasTrimBasis A
  have hIrrFin : ∀ p ∈ F, p ∈ Order.PosetOrder.irreflexiveSet P →
      ((A : Set W) ∩ X.part p).Finite := by
    intro p hpF hpirr
    have hsub : (A : Set W) ∩ X.part p ⊆
        ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ p₀ i = p), ((C₀ i : Set W) ∩ X.part p) := by
      intro w ⟨hwA, hwp⟩
      rw [hcov₀] at hwA; obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hwA
      have hp_in : p ∈ X.type (C₀ i : Set W) := mem_type.mpr ⟨w, hwi, hwp⟩
      rw [(hC₀ i).type_eq] at hp_in; obtain ⟨_, heq', hle⟩ := hp_in
      have heq : p₀ i = p := hpF.2 (p₀ i) (X.type_mono (hC₀A i) (hC₀ i).mem_type_self)
        (Set.mem_singleton_iff.mp heq' ▸ hle)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩, hwi, hwp⟩
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun i hi ↦ ?_).subset hsub
    have heq : p₀ i = p := (Finset.mem_filter.mp hi).2
    rw [← heq]; exact ((hC₀ i).subsingleton_inter (heq.symm ▸ hpirr)).finite
  have hReflPt : ∀ p : ↥(F ∩ Order.PosetOrder.reflexiveSet P),
      ∃ w ∈ (A : Set W) ∩ X.part p.1, X.IsClean w := fun p ↦ by
    obtain ⟨z, hzA, hzp⟩ := mem_type.mp p.2.1.1
    obtain ⟨w, hwA, hwp, hwc⟩ :=
      mem_closure_iff.mp (cleanDense_iff.mp hX.cleanDense p.1 (hFidx p.2.1) hzp)
        (A : Set W) A.isOpen hzA
    exact ⟨w, ⟨hwA, hwp⟩, hwc⟩
  choose wRefl hwRefl_mem hwRefl_clean using hReflPt
  let S_all : Set W := Set.range wRefl ∪
    ⋃ p ∈ F ∩ Order.PosetOrder.irreflexiveSet P, (A : Set W) ∩ X.part p
  have hS_fin : S_all.Finite := by
    have : Finite ↥(F ∩ Order.PosetOrder.reflexiveSet P) := (hFfin.inter_of_left _).to_subtype
    exact (Set.finite_range wRefl).union
      ((hFfin.inter_of_left _).biUnion fun p hp ↦ hIrrFin p hp.1 hp.2)
  have hS_sub : S_all ⊆ (A : Set W) := by
    rintro w (⟨p, rfl⟩ | hw)
    · exact (hwRefl_mem p).1
    · obtain ⟨_, _, hwA, _⟩ := Set.mem_iUnion₂.mp hw; exact hwA
  have hS_clean : ∀ w ∈ S_all, ∃ p ∈ F, w ∈ X.part p ∧ X.IsClean w := by
    rintro w (⟨p, rfl⟩ | hw)
    · exact ⟨p.1, p.2.1, (hwRefl_mem p).2, hwRefl_clean p⟩
    · obtain ⟨p, ⟨hpF, hpirr⟩, _, hwp⟩ := Set.mem_iUnion₂.mp hw
      exact ⟨p, hpF, hwp, hX.isClean_of_mem_irreflexiveSet hpirr (hFidx hpF) hwp⟩
  have hsep : ∀ w : ↥S_all, ∃ (p : P) (K : CompactOpens W),
      p ∈ F ∧ w.1 ∈ X.part p ∧ w.1 ∈ K ∧ K ≤ A ∧ X.IsTrimSet p K ∧
      ∀ v : ↥S_all, v ≠ w → v.1 ∉ (K : Set W) := fun w ↦ by
    obtain ⟨p, hpF, hwp, hwc⟩ := hS_clean w.1 w.2
    obtain ⟨B₀, hwB₀, hB₀⟩ := mem_trimTypeSet.mp ((isClean_iff_of_mem_part hwp).mp hwc)
    have hUo : IsOpen ((A : Set W) \ (S_all \ {w.1})) := A.isOpen.sdiff hS_fin.sdiff.isClosed
    have hwU : w.1 ∈ (A : Set W) \ (S_all \ {w.1}) :=
      ⟨hS_sub w.2, fun h ↦ h.2 (Set.mem_singleton w.1)⟩
    obtain ⟨V, hwV, hVU⟩ := IsBooleanSpace.exists_compactOpens_subset hUo hwU
    exact ⟨p, B₀ ⊓ V, hpF, hwp, ⟨hwB₀, hwV⟩, inf_le_right.trans (fun _ hz ↦ (hVU hz).1),
      hB₀.of_le_of_mem_part hwp ⟨hwB₀, hwV⟩ inf_le_left,
      fun v hne hv ↦ (hVU hv.2).2 ⟨v.2, fun heq ↦ hne (Subtype.ext heq)⟩⟩
  choose lbl K₀ hlblF hw_part hwK₀ hK₀A hK₀trim hK₀sep using hsep
  let _ : Fintype ↥S_all := hS_fin.fintype
  let eS := Fintype.equivFin ↥S_all
  let K₁ : Fin (Fintype.card ↥S_all) → CompactOpens W := fun i ↦
    K₀ (eS.symm i) \ ((Finset.univ.filter fun j ↦ j < i).sup fun j ↦ K₀ (eS.symm j))
  obtain ⟨_, hK₁_disj, _⟩ := disjointify_fin (fun i ↦ K₀ (eS.symm i))
  have hK₁_mem : ∀ i, (eS.symm i).1 ∈ (K₁ i : Set W) := fun i ↦ by
    refine ⟨hwK₀ (eS.symm i), ?_⟩
    rw [CompactOpens.coe_finsetSup]; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists]
    exact fun j hji hmem ↦
      hK₀sep (eS.symm j) (eS.symm i) (fun h ↦ (ne_of_lt hji) (eS.symm.injective h).symm) hmem
  have hK₁_trim : ∀ i, X.IsTrimSet (lbl (eS.symm i)) (K₁ i) := fun i ↦
    (hK₀trim (eS.symm i)).of_le_of_mem_part (hw_part (eS.symm i)) (hK₁_mem i) sdiff_le
  have hK₁_le : ∀ i, K₁ i ≤ A := fun i ↦ sdiff_le.trans (hK₀A (eS.symm i))
  let R : CompactOpens W := A \ Finset.univ.sup K₁
  have hR_disj : ∀ i, Disjoint (K₁ i) R := fun i ↦
    disjoint_sdiff_self_right.mono_left (Finset.le_sup (Finset.mem_univ i))
  have hR_lt : ∀ q ∈ X.type (R : Set W),
      ∃ i : Fin (Fintype.card ↥S_all), lbl (eS.symm i) < q := by
    intro q hqR
    obtain ⟨p, hpF, hpq⟩ := hAeq ▸ X.type_mono sdiff_le hqR
    by_cases hpirr : p ∈ Order.PosetOrder.irreflexiveSet P
    · have hne : p ≠ q := by
        rintro rfl
        obtain ⟨w, ⟨hwA, hwNot⟩, hwp⟩ := mem_type.mp hqR
        have hwS : w ∈ S_all := Or.inr (Set.mem_iUnion₂.mpr ⟨p, ⟨hpF, hpirr⟩, hwA, hwp⟩)
        have hmem : w ∈ ((Finset.univ.sup K₁ : CompactOpens W) : Set W) := by
          rw [CompactOpens.coe_finsetSup]
          exact Set.mem_iUnion₂.mpr ⟨eS ⟨w, hwS⟩, Finset.mem_univ _,
            by simpa using hK₁_mem (eS ⟨w, hwS⟩)⟩
        exact hwNot hmem
      obtain ⟨w₀, hw₀A, hw₀p⟩ := mem_type.mp hpF.1
      have hw₀S : w₀ ∈ S_all := Or.inr (Set.mem_iUnion₂.mpr ⟨p, ⟨hpF, hpirr⟩, hw₀A, hw₀p⟩)
      refine ⟨eS ⟨w₀, hw₀S⟩, ?_⟩
      have hlbl_eq : lbl (eS.symm (eS ⟨w₀, hw₀S⟩)) = p :=
        X.eq_of_mem_part (by simpa using hw_part (eS.symm (eS ⟨w₀, hw₀S⟩))) hw₀p
      rw [hlbl_eq]; exact hpq.elim id (fun h ↦ (hne h).elim)
    · have hprefl : p ∈ Order.PosetOrder.reflexiveSet P := not_not.mp hpirr
      let w₀ : W := wRefl ⟨p, hpF, hprefl⟩
      have hw₀S : w₀ ∈ S_all := Or.inl ⟨⟨p, hpF, hprefl⟩, rfl⟩
      refine ⟨eS ⟨w₀, hw₀S⟩, ?_⟩
      have hlbl_eq : lbl (eS.symm (eS ⟨w₀, hw₀S⟩)) = p :=
        X.eq_of_mem_part (by simpa using hw_part (eS.symm (eS ⟨w₀, hw₀S⟩)))
          (hwRefl_mem ⟨p, hpF, hprefl⟩).2
      rw [hlbl_eq]; exact Order.PosetOrder.lt_of_lt_of_le hprefl hpq
  obtain ⟨m, E, qE, hEtrim, hER, hRcov⟩ := exists_finset_trim_cover hX.hasTrimBasis R
  have hE_idx : ∀ k : Fin m, ∃ i : Fin (Fintype.card ↥S_all),
      X.type (E k : Set W) ⊆ {r : P | lbl (eS.symm i) < r} := fun k ↦ by
    obtain ⟨i, hilt⟩ := hR_lt (qE k) (X.type_mono (hER k) (hEtrim k).mem_type_self)
    refine ⟨i, fun r hr ↦ ?_⟩
    rw [(hEtrim k).type_eq] at hr; obtain ⟨_, rfl, hqr⟩ := hr
    exact Order.PosetOrder.lt_of_lt_of_le hilt hqr
  choose idx hidx using hE_idx
  let G : Fin m → CompactOpens W := fun k ↦
    E k \ ((Finset.univ.filter fun l : Fin m ↦ l < k).sup E)
  obtain ⟨hG_le_E, hG_disj, hG_cov⟩ := disjointify_fin E
  have hG_le_R : ∀ k, G k ≤ R := fun k ↦ (hG_le_E k).trans (hER k)
  have hG_sup : ((Finset.univ.sup G : CompactOpens W) : Set W) = (R : Set W) :=
    hG_cov.trans hRcov.symm
  let addG : Fin (Fintype.card ↥S_all) → CompactOpens W := fun i ↦
    (Finset.univ.filter fun k : Fin m ↦ idx k = i).sup G
  let M : Fin (Fintype.card ↥S_all) → CompactOpens W := fun i ↦ K₁ i ⊔ addG i
  have hM_trim : ∀ i, X.IsTrimSet (lbl (eS.symm i)) (M i) := fun i ↦
    (hK₁_trim i).sup fun r hr ↦ by
      obtain ⟨w, hwAdd, hwr⟩ := mem_type.mp hr
      rw [CompactOpens.coe_finsetSup] at hwAdd
      obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.mp hwAdd
      exact (Finset.mem_filter.mp hk).2 ▸
        hidx k (X.type_mono (hG_le_E k) (mem_type.mpr ⟨w, hwk, hwr⟩))
  have hM_disj : Pairwise fun i j ↦ Disjoint (M i) (M j) := fun i j hne ↦ by
    have hdisj_add : Disjoint (addG i) (addG j) := by
      rw [disjoint_iff]; ext w
      simp only [CompactOpens.coe_inf, CompactOpens.coe_bot, Set.mem_inter_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hwi, hwj⟩
      rw [CompactOpens.coe_finsetSup] at hwi hwj
      obtain ⟨k₁, hk₁, hwk₁⟩ := Set.mem_iUnion₂.mp hwi
      obtain ⟨k₂, hk₂, hwk₂⟩ := Set.mem_iUnion₂.mp hwj
      have hkne : k₁ ≠ k₂ := fun h ↦
        hne ((Finset.mem_filter.mp hk₁).2.symm.trans (h ▸ (Finset.mem_filter.mp hk₂).2))
      exact Set.disjoint_left.mp (compactOpens_disjoint_coe (hG_disj hkne)) hwk₁ hwk₂
    exact (hK₁_disj hne).sup_left
        ((hR_disj j).symm.mono_left (Finset.sup_le fun k _ ↦ hG_le_R k)) |>.sup_right
      (((hR_disj i).mono_right (Finset.sup_le fun k _ ↦ hG_le_R k)).sup_left hdisj_add)
  have hM_sup : (Finset.univ.image M).sup id = A := by
    rw [Finset.sup_image]; ext w
    change w ∈ (((Finset.univ.sup M : CompactOpens W)) : Set W) ↔ w ∈ (A : Set W)
    rw [CompactOpens.coe_finsetSup]
    refine ⟨fun hw ↦ ?_, fun hwA ↦ ?_⟩
    · obtain ⟨i, _, hwi⟩ := Set.mem_iUnion₂.mp hw
      rcases (hwi : w ∈ (K₁ i : Set W) ∪ (addG i : Set W)) with hwK | hwAdd
      · exact hK₁_le i hwK
      · change w ∈ (((Finset.univ.filter fun k : Fin m ↦ idx k = i).sup G :
          CompactOpens W) : Set W) at hwAdd
        rw [CompactOpens.coe_finsetSup] at hwAdd
        obtain ⟨k, _, hwk⟩ := Set.mem_iUnion₂.mp hwAdd
        exact (hG_le_R k hwk).1
    · by_cases hwK : w ∈ ((Finset.univ.sup K₁ : CompactOpens W) : Set W)
      · rw [CompactOpens.coe_finsetSup] at hwK
        obtain ⟨i, _, hwi⟩ := Set.mem_iUnion₂.mp hwK
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, Or.inl hwi⟩
      · have hwR : w ∈ (R : Set W) := ⟨hwA, hwK⟩
        rw [← hG_sup, CompactOpens.coe_finsetSup] at hwR
        obtain ⟨k, _, hwk⟩ := Set.mem_iUnion₂.mp hwR
        refine Set.mem_iUnion₂.mpr ⟨idx k, Finset.mem_univ _, Or.inr ?_⟩
        change w ∈ (((Finset.univ.filter fun l : Fin m ↦ idx l = idx k).sup G :
          CompactOpens W) : Set W)
        rw [CompactOpens.coe_finsetSup]
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩, hwk⟩
  refine ⟨Finset.univ.image M, ?_, hM_sup, ?_, ?_, ?_⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hC₂
    exact hM_disj fun h ↦ hne (congrArg M h)
  · intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨lbl (eS.symm i), hlblF (eS.symm i), hM_trim i⟩
  · intro p hpF hprefl
    let w₀ : W := wRefl ⟨p, hpF, hprefl⟩
    have hw₀S : w₀ ∈ S_all := Or.inl ⟨⟨p, hpF, hprefl⟩, rfl⟩
    let i₀ := eS ⟨w₀, hw₀S⟩
    have hlbl₀ : lbl (eS.symm i₀) = p :=
      X.eq_of_mem_part (by simpa [i₀] using hw_part (eS.symm i₀)) (hwRefl_mem ⟨p, hpF, hprefl⟩).2
    refine ⟨M i₀, ⟨Finset.mem_image_of_mem M (Finset.mem_univ i₀), hlbl₀ ▸ hM_trim i₀⟩, ?_⟩
    rintro C ⟨hCs, hCp⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCs
    have hwi_part : (eS.symm i).1 ∈ X.part p := (hM_trim i).unique hCp ▸ hw_part (eS.symm i)
    rcases (eS.symm i).2 with ⟨q, hqeq⟩ | hIrrMem
    · have hqsub : q = ⟨p, hpF, hprefl⟩ :=
        Subtype.ext (X.eq_of_mem_part (hqeq ▸ (hwRefl_mem q).2) hwi_part)
      have heqS : eS.symm i = ⟨w₀, hw₀S⟩ := Subtype.ext (hqeq.symm.trans (by simp [w₀, hqsub]))
      exact congrArg M (eS.symm.injective (heqS.trans (eS.symm_apply_apply _).symm))
    · obtain ⟨q, ⟨_, hqirr⟩, _, hwq⟩ := Set.mem_iUnion₂.mp hIrrMem
      exact (hqirr (X.eq_of_mem_part hwq hwi_part ▸ hprefl)).elim
  · intro p hpF hpirr
    refine ⟨hIrrFin p hpF hpirr, fun w ⟨hwA, hwp⟩ ↦ ?_⟩
    have hwS : w ∈ S_all := Or.inr (Set.mem_iUnion₂.mpr ⟨p, ⟨hpF, hpirr⟩, hwA, hwp⟩)
    let i₀ := eS ⟨w, hwS⟩
    have hlbl₀ : lbl (eS.symm i₀) = p :=
      X.eq_of_mem_part (by simpa [i₀] using hw_part (eS.symm i₀)) hwp
    have hwK₀_mem : w ∈ (K₁ i₀ : Set W) := by simpa [i₀] using hK₁_mem i₀
    have hwM₀ : w ∈ (M i₀ : Set W) := Or.inl hwK₀_mem
    refine ⟨M i₀, ⟨Finset.mem_image_of_mem M (Finset.mem_univ i₀), hlbl₀ ▸ hM_trim i₀, hwM₀⟩, ?_⟩
    rintro C ⟨hCs, _, hwC⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCs
    by_contra hne
    exact Set.disjoint_left.mp (compactOpens_disjoint_coe
      (hM_disj fun h ↦ hne (congrArg M h))) hwC hwM₀

/-- Finite-foundation criterion for compact closures: if `X` is a semi-trim `P`-partition of a
Boolean space `W` and `closure (X.partUnion N)` is compact for `N : Set P`, then `N` has a finite
foundation in `P`. -/
theorem IsSemiTrim.hasFiniteFoundation_of_isCompact_closure_partUnion [IsBooleanSpace W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) {N : Set P}
    (hK : IsCompact (closure (X.partUnion N))) : Order.PosetOrder.HasFiniteFoundation N := by
  have hcov : ∀ w ∈ closure (X.partUnion N),
      ∃ A : CompactOpens W, w ∈ A := fun w _ ↦ by
    obtain ⟨A, hwA, _⟩ := IsBooleanSpace.exists_compactOpens_subset isOpen_univ (Set.mem_univ w)
    exact ⟨A, hwA⟩
  choose U hwU using hcov
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : closure (X.partUnion N) ↦ (U x.1 x.2 : Set W))
    (fun x ↦ (U x.1 x.2).isOpen)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwU w hw⟩)
  let A : CompactOpens W := t.sup fun x ↦ U x.1 x.2
  have hsubA : closure (X.partUnion N) ⊆ (A : Set W) := by
    intro w hw; rw [CompactOpens.coe_finsetSup]; exact ht hw
  set F := Order.PosetOrder.minElems (X.type (A : Set W))
  obtain ⟨hFfin, _, hAeq⟩ := hX.finite_minElems_and_upperClosure A
  refine ⟨F ∩ Order.PosetOrder.lowerClosure N, hFfin.inter_of_left _, Set.inter_subset_right, ?_⟩
  intro q ⟨p, hpN, hqp⟩
  have hsub_part : X.part p ⊆ X.partUnion N := fun _ hw ↦ mem_partUnion.mpr ⟨p, hpN, hw⟩
  have hqA : q ∈ X.type (A : Set W) := by
    obtain ⟨w, hwq⟩ := X.nonempty' q
    have hwcl : w ∈ closure (X.partUnion N) :=
      closure_mono hsub_part ((X.part_subset_closure_part_iff.mpr hqp) hwq)
    exact mem_type.mpr ⟨w, hsubA hwcl, hwq⟩
  rw [hAeq] at hqA
  obtain ⟨r, hrF, hrq⟩ := hqA
  exact ⟨r, ⟨hrF, p, hpN, Order.PosetOrder.le_trans hrq hqp⟩, hrq⟩

/-- Single-part finite-foundation criterion: if `closure (X.part p)` is compact in a semi-trim
`P`-partition of a Boolean space `W`, then `p ∈ Order.PosetOrder.finiteFoundationSet P`. -/
theorem IsSemiTrim.mem_finiteFoundationSet_of_isCompact_closure_part [IsBooleanSpace W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) {p : P} (hK : IsCompact (closure (X.part p))) :
    p ∈ Order.PosetOrder.finiteFoundationSet P := by
  rw [Order.PosetOrder.mem_finiteFoundationSet]
  exact hX.hasFiniteFoundation_of_isCompact_closure_partUnion (by simpa using hK)

/-- In a trim `P`-partition, the part `X.part p` of any minimal element `p ∈ minElems Set.univ` is
closed in `W`. -/
theorem IsTrim.isClosed_part_of_mem_minElems {X : PosetPartition W P} (hX : X.IsTrim) {p : P}
    (hp : p ∈ Order.PosetOrder.minElems (Set.univ : Set P)) : IsClosed (X.part p) := by
  rw [← closure_subset_iff_isClosed]
  intro w hw
  refine isFull_iff.mp hX.isFull p (hX.trimIndex_eq_univ ▸ trivial) w fun U hU hwU ↦ ?_
  obtain ⟨q, A, hwA, hAU, hA⟩ := hasTrimBasis_iff.mp hX.hasTrimBasis w U hU hwU
  obtain ⟨z, hzA, hzp⟩ := mem_closure_iff.mp hw (A : Set W) A.isOpen hwA
  have hpA : p ∈ X.type (A : Set W) := mem_type.mpr ⟨z, hzA, hzp⟩
  rw [hA.type_eq] at hpA
  obtain ⟨_, heq, hqp⟩ := hpA
  have hqeq : q = p := hp.2 q trivial (Set.mem_singleton_iff.mp heq ▸ hqp)
  exact ⟨A, hwA, hAU, hqeq ▸ hA⟩

/-- Finiteness characterization of parts in a trim `P`-partition of a Boolean space `W`:
`(X.part p).Finite` iff `IsCompact (closure (X.part p))`, `p ∈ minElems Set.univ`, and
`p ∈ irreflexiveSet P`. -/
theorem IsTrim.finite_part_iff [IsBooleanSpace W] {X : PosetPartition W P} (hX : X.IsTrim)
    {p : P} :
    (X.part p).Finite ↔
      IsCompact (closure (X.part p)) ∧
        p ∈ Order.PosetOrder.minElems (Set.univ : Set P) ∧
        p ∈ Order.PosetOrder.irreflexiveSet P := by
  refine ⟨fun hfin ↦ ?_, fun ⟨hK, hpmin, hpirr⟩ ↦ ?_⟩
  · have hcl : closure (X.part p) = X.part p := hfin.isClosed.closure_eq
    refine ⟨by rw [hcl]; exact hfin.isCompact, ⟨trivial, fun q _ hqp ↦ ?_⟩, fun hpp ↦ ?_⟩
    · rcases hqp with hlt | rfl
      · obtain ⟨w, hwq⟩ := X.nonempty' q
        have hwd : w ∈ derivedSet (X.part p) := (X.part_subset_derivedSet_part_iff.mpr hlt) hwq
        exact (Set.Infinite.of_accPt (mem_derivedSet.mp hwd) hfin).elim
      · rfl
    · obtain ⟨w, hwp⟩ := X.nonempty' p
      exact Set.Infinite.of_accPt (mem_derivedSet.mp
        ((X.part_subset_derivedSet_part_iff.mpr hpp) hwp)) hfin
  · have hcov : ∀ w ∈ closure (X.part p), ∃ A : CompactOpens W, w ∈ A := fun w _ ↦
      let ⟨A, hwA, _⟩ := IsBooleanSpace.exists_compactOpens_subset isOpen_univ (Set.mem_univ w)
      ⟨A, hwA⟩
    choose U hwU using hcov
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : closure (X.part p) ↦ (U x.1 x.2 : Set W))
      (fun x ↦ (U x.1 x.2).isOpen) (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwU w hw⟩)
    let A : CompactOpens W := t.sup fun x ↦ U x.1 x.2
    have hsub : X.part p ⊆ (A : Set W) := fun w hw ↦ by
      rw [CompactOpens.coe_finsetSup]; exact ht (subset_closure hw)
    have hpF : p ∈ Order.PosetOrder.minElems (X.type (A : Set W)) := by
      obtain ⟨w, hwp⟩ := X.nonempty' p
      exact ⟨mem_type.mpr ⟨w, hsub hwp, hwp⟩, fun q _ hqp ↦ hpmin.2 q trivial hqp⟩
    obtain ⟨_, _, _, _, _, hIrr⟩ := hX.isSemiTrim.exists_finset_trim_partition A
    exact (hIrr p hpF hpirr).1.subset fun w hwp ↦ ⟨hsub hwp, hwp⟩

end FiniteRefinementAndFoundation

section CleanInteriorAndRegularExtensions

variable {W : Type u} {P : Type v} [TopologicalSpace W] [Order.PosetOrder P]

/-- Clean interior of a semi-trim `P`-partition `X` of a `T1` space `W`: the
`↥X.trimIndex`-indexed partition whose `p`-th part consists of the clean points of `X.part p`. -/
def cleanInterior [T1Space W] {X : PosetPartition W P} (hX : X.IsSemiTrim) :
    PosetPartition W ↥X.trimIndex where
  part p := {w ∈ X.part p.1 | X.IsClean w}
  nonempty' p := by
    obtain ⟨w, hwp⟩ := X.nonempty' p.1
    obtain ⟨z, _, hz⟩ :=
      mem_closure_iff.mp (cleanDense_iff.mp hX.cleanDense p.1 p.2 hwp) Set.univ isOpen_univ trivial
    exact ⟨z, hz⟩
  pairwiseDisjoint' _ _ hne :=
    (X.pairwiseDisjoint' fun h ↦ hne (Subtype.ext h)).mono (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1)
  derivedSet_inter_support' p := by
    have hdens : derivedSet {w ∈ X.part p.1 | X.IsClean w} = derivedSet (X.part p.1) := by
      refine Set.Subset.antisymm (derivedSet_mono _ _ fun _ h ↦ h.1) ?_
      intro x hx
      rw [mem_derivedSet_iff_forall_open] at hx ⊢
      intro U hU hxU
      obtain ⟨y, ⟨hyU, hyp⟩, hyx⟩ := hx U hU hxU
      obtain ⟨z, ⟨hzU, hzx⟩, hzp, hzc⟩ := mem_closure_iff.mp
        (cleanDense_iff.mp hX.cleanDense p.1 p.2 hyp) (U \ {x}) (hU.sdiff isClosed_singleton)
        ⟨hyU, hyx⟩
      exact ⟨z, ⟨hzU, hzp, hzc⟩, hzx⟩
    rw [hdens]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hwd, q, hwq, hwc⟩ ↦ ?_, fun ⟨q, hqp, hwq, hwc⟩ ↦ ?_⟩
    · have hmem : w ∈ derivedSet (X.part p.1) ∩ ⋃ r : P, X.part r :=
        ⟨hwd, Set.mem_iUnion.mpr ⟨q.1, hwq⟩⟩
      rw [X.derivedSet_inter_support' p.1] at hmem
      obtain ⟨r, hrp, hwr⟩ := Set.mem_iUnion₂.mp hmem
      have hrq : r = q.1 := X.eq_of_mem_part hwr hwq
      have hqp : q < p := by change q.1 < p.1; rw [← hrq]; exact hrp
      exact ⟨q, hqp, hwq, hwc⟩
    · have hmem : w ∈ ⋃ r ∈ {r : P | r < p.1}, X.part r := Set.mem_biUnion hqp hwq
      rw [← X.derivedSet_inter_support' p.1] at hmem
      exact ⟨hmem.1, q, hwq, hwc⟩

/-- Part projection of `X.cleanInterior hX`. -/
@[simp, grind =] theorem cleanInterior_part [T1Space W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (p : ↥X.trimIndex) :
    (X.cleanInterior hX).part p = {w ∈ X.part p.1 | X.IsClean w} := by rfl

/-- Trim-set preservation by the clean interior: `X.cleanInterior hX` has the exact same trim sets
as `X`. -/
theorem cleanInterior_isTrimSet_iff [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (p : ↥X.trimIndex) (A : CompactOpens W) :
    (X.cleanInterior hX).IsTrimSet p A ↔ X.IsTrimSet p.1 A := by
  have htype : ∀ q : ↥X.trimIndex,
      q ∈ (X.cleanInterior hX).type (A : Set W) ↔ q.1 ∈ X.type (A : Set W) := by
    intro q
    simp only [mem_type, cleanInterior_part]
    refine ⟨fun ⟨w, hwA, hwq, _⟩ ↦ ⟨w, hwA, hwq⟩, fun ⟨w, hwA, hwq⟩ ↦ ?_⟩
    obtain ⟨z, hzA, hzq, hzc⟩ :=
      mem_closure_iff.mp (cleanDense_iff.mp hX.cleanDense q.1 q.2 hwq) (A : Set W) A.isOpen hwA
    exact ⟨z, hzA, hzq, hzc⟩
  have hsub : p ∈ Order.PosetOrder.irreflexiveSet ↥X.trimIndex →
      (Set.Subsingleton ((A : Set W) ∩ (X.cleanInterior hX).part p) ↔
        Set.Subsingleton ((A : Set W) ∩ X.part p.1)) := by
    intro hpirr
    rw [cleanInterior_part]
    refine ⟨fun h x ⟨hxA, hxp⟩ y ⟨hyA, hyp⟩ ↦ ?_, fun h ↦ h.anti fun _ hw ↦ ⟨hw.1, hw.2.1⟩⟩
    exact h ⟨hxA, hxp, hX.isClean_of_mem_irreflexiveSet hpirr p.2 hxp⟩
      ⟨hyA, hyp, hX.isClean_of_mem_irreflexiveSet hpirr p.2 hyp⟩
  rw [isTrimSet_iff, isTrimSet_iff]
  refine ⟨fun ⟨ht, hs⟩ ↦ ⟨?_, fun hpirr ↦ (hsub hpirr).mp (hs hpirr)⟩,
    fun ⟨ht, hs⟩ ↦ ⟨?_, fun hpirr ↦ (hsub hpirr).mpr (hs hpirr)⟩⟩
  · obtain ⟨_, hFidx, hAeq⟩ := hX.finite_minElems_and_upperClosure A
    have hupper : Order.PosetOrder.upperClosure ({p.1} : Set P) ⊆ X.type (A : Set W) := by
      have hpA : p.1 ∈ X.type (A : Set W) :=
        (htype p).mp (ht ▸ ⟨p, rfl, Order.PosetOrder.le_refl p⟩)
      rintro r ⟨_, rfl, hpr⟩
      exact Order.PosetOrder.isUpperSet_iff.mp (X.isUpperSet_type A.isOpen) hpr hpA
    refine Set.Subset.antisymm ?_ hupper
    intro r hrA
    rw [hAeq] at hrA
    obtain ⟨m, hmF, hmr⟩ := hrA
    have hm_clean : (⟨m, hFidx hmF⟩ : ↥X.trimIndex) ∈ (X.cleanInterior hX).type (A : Set W) :=
      (htype ⟨m, hFidx hmF⟩).mpr hmF.1
    rw [ht] at hm_clean
    obtain ⟨_, heq, hpm⟩ := hm_clean
    have hpm' : Order.PosetOrder.le p.1 m :=
      Order.PosetOrder.subtype_le_iff.mp (Set.mem_singleton_iff.mp heq ▸ hpm)
    exact ⟨p.1, rfl, Order.PosetOrder.le_trans hpm' hmr⟩
  · ext q
    rw [htype q, ht, Order.PosetOrder.mem_upperClosure, Order.PosetOrder.mem_upperClosure]
    simp only [Set.mem_singleton_iff, exists_eq_left, Order.PosetOrder.subtype_le_iff]

/-- Trimness of the clean interior: `X.cleanInterior hX` is a trim `↥X.trimIndex`-partition of
`W`. -/
theorem cleanInterior_isTrim [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) : (X.cleanInterior hX).IsTrim := by
  rw [isTrim_iff, hasTrimBasis_iff, isFull_iff, allClean_iff]
  refine ⟨fun w U hU hwU ↦ ?_, fun p _ w hbas ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨p, A, hwA, hAU, hA⟩ := hasTrimBasis_iff.mp hX.hasTrimBasis w U hU hwU
    exact ⟨⟨p, hA.mem_trimIndex⟩, A, hwA, hAU,
      (cleanInterior_isTrimSet_iff hX ⟨p, hA.mem_trimIndex⟩ A).mpr hA⟩
  · have hwp : w ∈ X.part p.1 := isFull_iff.mp hX.isFull p.1 p.2 w fun U hU hwU ↦ by
      obtain ⟨A, hwA, hAU, hA⟩ := hbas U hU hwU
      exact ⟨A, hwA, hAU, (cleanInterior_isTrimSet_iff hX p A).mp hA⟩
    obtain ⟨A, hwA, _, hA⟩ := hbas Set.univ isOpen_univ (Set.mem_univ w)
    rw [cleanInterior_part]
    exact ⟨hwp, (isClean_iff_of_mem_part hwp).mpr
      (mem_trimTypeSet.mpr ⟨A, hwA, (cleanInterior_isTrimSet_iff hX p A).mp hA⟩)⟩
  · obtain ⟨p, hwp⟩ := mem_support.mp hw
    have hw_clean := hwp
    rw [cleanInterior_part] at hw_clean
    obtain ⟨A, hwA, hA⟩ := mem_trimTypeSet.mp ((isClean_iff_of_mem_part hw_clean.1).mp hw_clean.2)
    exact isClean_iff.mpr
      ⟨p, hwp, mem_trimTypeSet.mpr ⟨A, hwA, (cleanInterior_isTrimSet_iff hX p A).mpr hA⟩⟩

/-- Non-separatedness of non-trim indices: in a semi-trim `P`-partition `X` of a Boolean space
`W`, any index `p ∉ X.trimIndex` fails `Order.PosetOrder.IsSeparated p`. -/
theorem IsSemiTrim.not_isSeparated_of_notMem_trimIndex [IsBooleanSpace W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) {p : P} (hp : p ∉ X.trimIndex) :
    ¬ Order.PosetOrder.IsSeparated p := by
  intro hsep
  obtain ⟨w, hwp⟩ := X.nonempty' p
  let J : Order.PosetOrder.Ideal P :=
    { carrier := Order.PosetOrder.lowerClosure (X.trimTypeSet w)
      nonempty' := by
        obtain ⟨q, hq⟩ := (X.semiTrimIdeal hX w).nonempty
        exact ⟨q.1, q.1, (mem_semiTrimIdeal hX w).mp hq, Order.PosetOrder.le_refl q.1⟩
      lower' := fun x _ hxy ⟨z, hz, hyz⟩ ↦ ⟨z, hz, Order.PosetOrder.le_trans hxy hyz⟩
      directed' := fun _ ⟨x', hx', hxx'⟩ _ ⟨y', hy', hyy'⟩ ↦ by
        obtain ⟨z, hz, hxz, hyz⟩ := (X.semiTrimIdeal hX w).directed
          ((mem_semiTrimIdeal hX w (p := ⟨x', X.trimTypeSet_subset_trimIndex w hx'⟩)).mpr hx')
          ((mem_semiTrimIdeal hX w (p := ⟨y', X.trimTypeSet_subset_trimIndex w hy'⟩)).mpr hy')
        exact ⟨z.1, ⟨z.1, (mem_semiTrimIdeal hX w).mp hz, Order.PosetOrder.le_refl z.1⟩,
          Order.PosetOrder.le_trans hxx' (Order.PosetOrder.subtype_le_iff.mp hxz),
          Order.PosetOrder.le_trans hyy' (Order.PosetOrder.subtype_le_iff.mp hyz)⟩ }
  have hlub : Order.PosetOrder.IsLUB J.carrier p := by
    have hL := hX.isLUB_trimTypeSet hwp
    refine ⟨fun _ ⟨z, hz, hxz⟩ ↦ Order.PosetOrder.le_trans hxz (hL.1 z hz),
      fun u hu ↦ hL.2 u fun z hz ↦ hu z ⟨z, hz, Order.PosetOrder.le_refl z⟩⟩
  obtain ⟨q, hqw, hpq⟩ := hsep J hlub
  have hqp : Order.PosetOrder.le q p := (hX.isLUB_trimTypeSet hwp).1 q hqw
  exact hp ((Order.PosetOrder.le_antisymm hpq hqp) ▸ X.trimTypeSet_subset_trimIndex w hqw)

/-- Regular extension relation: a `Q`-partition `X` regularly extends a `P`-partition `Y` along a
PO system embedding `e : Embedding P Q` if each `Y.part p ⊆ X.part (e p)` and for every
`A : CompactOpens W` and `q ∈ X.type A`, there exists `p ∈ Y.type A` with `le (e p) q`. -/
def IsRegularExtension {Q : Type w} [Order.PosetOrder Q]
    (e : Order.PosetOrder.Embedding P Q) (Y : PosetPartition W P) (X : PosetPartition W Q) : Prop :=
  (∀ p : P, Y.part p ⊆ X.part (e p)) ∧
    ∀ (A : CompactOpens W), ∀ q ∈ X.type (A : Set W),
      ∃ p ∈ Y.type (A : Set W), Order.PosetOrder.le (e p) q

/-- Definitional unfolding of `PosetPartition.IsRegularExtension`. -/
theorem isRegularExtension_def {Q : Type w} [Order.PosetOrder Q]
    (e : Order.PosetOrder.Embedding P Q) (Y : PosetPartition W P) (X : PosetPartition W Q) :
    IsRegularExtension e Y X = ((∀ p : P, Y.part p ⊆ X.part (e p)) ∧
      ∀ (A : CompactOpens W), ∀ q ∈ X.type (A : Set W),
        ∃ p ∈ Y.type (A : Set W), Order.PosetOrder.le (e p) q) := by rfl

/-- Characterization of `PosetPartition.IsRegularExtension`. -/
@[simp, grind =] theorem isRegularExtension_iff {Q : Type w} [Order.PosetOrder Q]
    {e : Order.PosetOrder.Embedding P Q} {Y : PosetPartition W P} {X : PosetPartition W Q} :
    IsRegularExtension e Y X ↔ (∀ p : P, Y.part p ⊆ X.part (e p)) ∧
      ∀ (A : CompactOpens W), ∀ q ∈ X.type (A : Set W),
        ∃ p ∈ Y.type (A : Set W), Order.PosetOrder.le (e p) q := by rfl

/-- Trim-set preservation by regular extensions: for a regular extension `X` of a semi-trim `Y`
along `e : Embedding P Q`, a compact open `A` is `p`-trim for `Y` iff it is `(e p)`-trim for `X`
(for `p ∈ Y.trimIndex`). -/
theorem IsRegularExtension.isTrimSet_iff [IsBooleanSpace W] {Q : Type w} [Order.PosetOrder Q]
    {e : Order.PosetOrder.Embedding P Q} {Y : PosetPartition W P} {X : PosetPartition W Q}
    (hY : Y.IsSemiTrim) (hreg : IsRegularExtension e Y X) {p : P} (hp : p ∈ Y.trimIndex)
    (A : CompactOpens W) :
    Y.IsTrimSet p A ↔ X.IsTrimSet (e p) A := by
  obtain ⟨hreg_sub, hreg_type⟩ := isRegularExtension_iff.mp hreg
  have htype_iff : Y.type (A : Set W) = Order.PosetOrder.upperClosure {p} ↔
      X.type (A : Set W) = Order.PosetOrder.upperClosure {e p} := by
    refine ⟨fun h ↦ Set.Subset.antisymm ?_ ?_, fun h ↦ Set.Subset.antisymm ?_ ?_⟩
    · intro q hqX
      obtain ⟨r, hrY, hrq⟩ := hreg_type A q hqX
      rw [h] at hrY; obtain ⟨_, heq, hpr⟩ := hrY
      exact ⟨e p, rfl,
        Order.PosetOrder.le_trans (e.map_le_iff.mpr (Set.mem_singleton_iff.mp heq ▸ hpr)) hrq⟩
    · rintro q ⟨_, rfl, hpq⟩
      obtain ⟨w, hwA, hwp⟩ := mem_type.mp
        (h ▸ ⟨p, rfl, Order.PosetOrder.le_refl p⟩ : p ∈ Y.type (A : Set W))
      exact Order.PosetOrder.isUpperSet_iff.mp (X.isUpperSet_type A.isOpen) hpq
        (mem_type.mpr ⟨w, hwA, hreg_sub p hwp⟩)
    · intro r hrY
      have herX : e r ∈ X.type (A : Set W) :=
        mem_type.mpr ((mem_type.mp hrY).mono (Set.inter_subset_inter_right _ (hreg_sub r)))
      rw [h] at herX; obtain ⟨_, heq, hpr⟩ := herX
      exact ⟨p, rfl, e.map_le_iff.mp (Set.mem_singleton_iff.mp heq ▸ hpr)⟩
    · rintro r ⟨_, heq, hpr⟩
      have hepX : e p ∈ X.type (A : Set W) := h ▸ ⟨e p, rfl, Order.PosetOrder.le_refl (e p)⟩
      obtain ⟨s, hsY, hsp⟩ := hreg_type A (e p) hepX
      have hesX : e s ∈ X.type (A : Set W) :=
        mem_type.mpr ((mem_type.mp hsY).mono (Set.inter_subset_inter_right _ (hreg_sub s)))
      rw [h] at hesX; obtain ⟨_, heq', hps⟩ := hesX
      have hps' : Order.PosetOrder.le p s := e.map_le_iff.mp (Set.mem_singleton_iff.mp heq' ▸ hps)
      have hseq : s = p := Order.PosetOrder.le_antisymm (e.map_le_iff.mp hsp) hps'
      exact Order.PosetOrder.isUpperSet_iff.mp (Y.isUpperSet_type A.isOpen)
        (Set.mem_singleton_iff.mp heq ▸ hpr) (hseq ▸ hsY)
  have hirr : e p ∈ Order.PosetOrder.irreflexiveSet Q ↔ p ∈ Order.PosetOrder.irreflexiveSet P :=
    not_congr e.map_lt_iff
  have hpart_eq : p ∈ Order.PosetOrder.irreflexiveSet P → X.part (e p) = Y.part p := by
    intro hpirr
    refine Set.Subset.antisymm ?_ (hreg_sub p)
    intro w hwe
    refine isFull_iff.mp hY.isFull p hp w fun U hU hwU ↦ ?_
    have hnotder : w ∉ derivedSet (X.part (e p)) :=
      X.notMem_derivedSet_self_of_mem_irreflexiveSet (hirr.mpr hpirr) hwe
    rw [mem_derivedSet_iff_forall_open] at hnotder; push Not at hnotder
    obtain ⟨V, hVo, hwV, hVonly⟩ := hnotder
    obtain ⟨r, C, hwC, hCU, hC⟩ :=
      hasTrimBasis_iff.mp hY.hasTrimBasis w (U ∩ V) (hU.inter hVo) ⟨hwU, hwV⟩
    obtain ⟨s, hsC, hsp⟩ := hreg_type C (e p) (mem_type.mpr ⟨w, hwC, hwe⟩)
    rw [hC.type_eq] at hsC; obtain ⟨_, heq, hrs⟩ := hsC
    have hrp : Order.PosetOrder.le r p :=
      Order.PosetOrder.le_trans (Set.mem_singleton_iff.mp heq ▸ hrs) (e.map_le_iff.mp hsp)
    rcases hrp with hlt | rfl
    · have hlt' : e r < e p := e.map_lt_iff.mpr hlt
      obtain ⟨z, hzC, hzr⟩ := hC.nonempty_inter_part
      have hzd : z ∈ derivedSet (X.part (e p)) :=
        (X.part_subset_derivedSet_part_iff.mpr hlt') (hreg_sub r hzr)
      have hne_zw : z ≠ w := fun hzw ↦
        hpirr (e.map_lt_iff.mp (X.eq_of_mem_part (hzw ▸ hreg_sub r hzr) hwe ▸ hlt'))
      obtain ⟨y, ⟨⟨hyC, hyw⟩, hyp⟩, _⟩ := mem_derivedSet_iff_forall_open.mp hzd
        ((C : Set W) \ {w}) (C.isOpen.sdiff isClosed_singleton) ⟨hzC, hne_zw⟩
      exact (hyw (hVonly y ⟨(hCU hyC).2, hyp⟩)).elim
    · exact ⟨C, hwC, hCU.trans Set.inter_subset_left, hC⟩
  rw [Y.isTrimSet_def, X.isTrimSet_def]
  refine and_congr htype_iff ⟨fun h hqirr ↦ ?_, fun h hpirr ↦ ?_⟩
  · rw [hpart_eq (hirr.mp hqirr)]; exact h (hirr.mp hqirr)
  · exact (h (hirr.mpr hpirr)).anti (Set.inter_subset_inter_right _ (hreg_sub p))

/-- Trim-index preservation by regular extensions: for a regular extension `X` of a semi-trim
`Y` along `e`, `X.trimIndex = e '' Y.trimIndex`. -/
theorem IsRegularExtension.trimIndex_eq [IsBooleanSpace W] {Q : Type w} [Order.PosetOrder Q]
    {e : Order.PosetOrder.Embedding P Q} {Y : PosetPartition W P} {X : PosetPartition W Q}
    (hY : Y.IsSemiTrim) (hreg : IsRegularExtension e Y X) :
    X.trimIndex = e '' Y.trimIndex := by
  obtain ⟨hreg_sub, hreg_type⟩ := isRegularExtension_iff.mp hreg
  refine Set.Subset.antisymm ?_ ?_
  · intro q hq
    obtain ⟨A, hA⟩ := mem_trimIndex.mp hq
    obtain ⟨w, hwA, hwq⟩ := hA.nonempty_inter_part
    obtain ⟨p, B, hwB, hBA, hB⟩ := hasTrimBasis_iff.mp hY.hasTrimBasis w (A : Set W) A.isOpen hwA
    obtain ⟨r, hrB, hrq⟩ := hreg_type B q (mem_type.mpr ⟨w, hwB, hwq⟩)
    rw [hB.type_eq] at hrB; obtain ⟨_, heq, hpr⟩ := hrB
    have hpq : Order.PosetOrder.le (e p) q :=
      Order.PosetOrder.le_trans (e.map_le_iff.mpr (Set.mem_singleton_iff.mp heq ▸ hpr)) hrq
    have hepA : e p ∈ X.type (A : Set W) := X.type_mono hBA
      (mem_type.mpr (hB.nonempty_inter_part.mono (Set.inter_subset_inter_right _ (hreg_sub p))))
    rw [hA.type_eq] at hepA; obtain ⟨_, heq', hqp⟩ := hepA
    exact ⟨p, hB.mem_trimIndex,
      Order.PosetOrder.le_antisymm hpq (Set.mem_singleton_iff.mp heq' ▸ hqp)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨A, hA⟩ := mem_trimIndex.mp hp
    exact ((hreg.isTrimSet_iff hY hp A).mp hA).mem_trimIndex

/-- Irreflexive-set preservation by regular extensions: for a regular extension `X` of a
semi-trim `Y` along `e`,
`Order.PosetOrder.irreflexiveSet Q = e '' Order.PosetOrder.irreflexiveSet P`. -/
theorem IsRegularExtension.image_irreflexiveSet_eq [IsBooleanSpace W] {Q : Type w}
    [Order.PosetOrder Q] {e : Order.PosetOrder.Embedding P Q} {Y : PosetPartition W P}
    {X : PosetPartition W Q} (hY : Y.IsSemiTrim) (hreg : IsRegularExtension e Y X) :
    Order.PosetOrder.irreflexiveSet Q = e '' Order.PosetOrder.irreflexiveSet P := by
  obtain ⟨hreg_sub, hreg_type⟩ := isRegularExtension_iff.mp hreg
  refine Set.Subset.antisymm ?_ ?_
  · intro q hqirr
    obtain ⟨w, hwq⟩ := X.nonempty' q
    have hnotder : w ∉ derivedSet (X.part q) :=
      X.notMem_derivedSet_self_of_mem_irreflexiveSet hqirr hwq
    rw [mem_derivedSet_iff_forall_open] at hnotder; push Not at hnotder
    obtain ⟨V, hVo, hwV, hVonly⟩ := hnotder
    obtain ⟨p, B, hwB, hBV, hB⟩ := hasTrimBasis_iff.mp hY.hasTrimBasis w V hVo hwV
    obtain ⟨r, hrB, hrq⟩ := hreg_type B q (mem_type.mpr ⟨w, hwB, hwq⟩)
    rw [hB.type_eq] at hrB; obtain ⟨_, heq, hpr⟩ := hrB
    have hpq : Order.PosetOrder.le (e p) q :=
      Order.PosetOrder.le_trans (e.map_le_iff.mpr (Set.mem_singleton_iff.mp heq ▸ hpr)) hrq
    rcases hpq with hlt | heq'
    · obtain ⟨z, hzB, hzp⟩ := hB.nonempty_inter_part
      have hzd : z ∈ derivedSet (X.part q) :=
        (X.part_subset_derivedSet_part_iff.mpr hlt) (hreg_sub p hzp)
      have hne_zw : z ≠ w := fun h ↦ hqirr (X.eq_of_mem_part (h ▸ hreg_sub p hzp) hwq ▸ hlt)
      obtain ⟨y, ⟨⟨hyB, hyw⟩, hyq⟩, _⟩ := mem_derivedSet_iff_forall_open.mp hzd
        ((B : Set W) \ {w}) (B.isOpen.sdiff isClosed_singleton) ⟨hzB, hne_zw⟩
      exact (hyw (hVonly y ⟨hBV hyB, hyq⟩)).elim
    · exact ⟨p, fun hpp ↦ hqirr (heq' ▸ e.map_lt_iff.mpr hpp), heq'⟩
  · rintro _ ⟨p, hpirr, rfl⟩; exact fun h ↦ hpirr (e.map_lt_iff.mp h)

/-- Semi-trimness of regular extensions: every regular extension `X` of a semi-trim `P`-partition
`Y` on a Boolean space `W` is semi-trim. -/
theorem IsRegularExtension.isSemiTrim [IsBooleanSpace W] {Q : Type w} [Order.PosetOrder Q]
    {e : Order.PosetOrder.Embedding P Q} {Y : PosetPartition W P} {X : PosetPartition W Q}
    (hY : Y.IsSemiTrim) (hreg : IsRegularExtension e Y X) : X.IsSemiTrim := by
  obtain ⟨hreg_sub, hreg_type⟩ := isRegularExtension_iff.mp hreg
  rw [isSemiTrim_iff, hasTrimBasis_iff, isFull_iff, cleanDense_iff]
  refine ⟨fun w U hU hwU ↦ ?_, fun q hq w hbas ↦ ?_, fun q hq w hwq ↦ ?_⟩
  · obtain ⟨p, A, hwA, hAU, hA⟩ := hasTrimBasis_iff.mp hY.hasTrimBasis w U hU hwU
    exact ⟨e p, A, hwA, hAU, (hreg.isTrimSet_iff hY hA.mem_trimIndex A).mp hA⟩
  · rw [hreg.trimIndex_eq hY] at hq; obtain ⟨p, hp, rfl⟩ := hq
    refine hreg_sub p (isFull_iff.mp hY.isFull p hp w fun U hU hwU ↦ ?_)
    obtain ⟨A, hwA, hAU, hA⟩ := hbas U hU hwU
    exact ⟨A, hwA, hAU, (hreg.isTrimSet_iff hY hp A).mpr hA⟩
  · rw [hreg.trimIndex_eq hY] at hq; obtain ⟨p, hp, rfl⟩ := hq
    refine mem_closure_iff.mpr fun U hU hwU ↦ ?_
    obtain ⟨B, hwB, hBU⟩ := IsBooleanSpace.exists_compactOpens_subset hU hwU
    obtain ⟨r, hrB, hrp⟩ := hreg_type B (e p) (mem_type.mpr ⟨w, hwB, hwq⟩)
    obtain ⟨u, huB, hup⟩ := mem_type.mp (Order.PosetOrder.isUpperSet_iff.mp
      (Y.isUpperSet_type B.isOpen) (e.map_le_iff.mp hrp) hrB)
    obtain ⟨v, hvB, hvp, hvc⟩ := mem_closure_iff.mp
      (cleanDense_iff.mp hY.cleanDense p hp hup) (B : Set W) B.isOpen huB
    obtain ⟨A, hvA, hA⟩ := mem_trimTypeSet.mp ((isClean_iff_of_mem_part hvp).mp hvc)
    exact ⟨v, hBU hvB, hreg_sub p hvp,
      (isClean_iff_of_mem_part (hreg_sub p hvp)).mpr
        (mem_trimTypeSet.mpr ⟨A, hvA, (hreg.isTrimSet_iff hY hp A).mp hA⟩)⟩

/-- Existence of a complete semi-trim regular extension: given a trim `P`-partition `Y` of a
second-countable Boolean space `W` and an embedding `e : Embedding P Q` satisfying the five
extension conditions (every `q ∈ Q` lies above some `e p`, every strict `e p < q` is the LUB of an
ideal of `P` containing `p`, `Set.range e` is `ω`-complete in `Q`, irreflexive elements of `P` are
weakly separated in `Q`, and `irreflexiveSet Q = e '' irreflexiveSet P`), there exists a complete
semi-trim `Q`-partition `Z` regularly extending `Y` along `e`, whose parts are characterized by
least upper bounds of `e '' (Y.trimIdeal hY w).carrier`. -/
theorem IsTrim.exists_complete_isSemiTrim_regular_extension [IsBooleanSpace W]
    [SecondCountableTopology W] {Q : Type w} [Order.PosetOrder Q]
    {Y : PosetPartition W P} (hY : Y.IsTrim) (e : Order.PosetOrder.Embedding P Q)
    (hbelow : ∀ q : Q, ∃ p : P, Order.PosetOrder.le (e p) q)
    (hlub_gt : ∀ (p : P) (q : Q), Order.PosetOrder.sstrict (e p) q →
      ∃ J : Order.PosetOrder.Ideal P, p ∈ J ∧ Order.PosetOrder.IsLUB (e '' J.carrier) q)
    (homega : Order.PosetOrder.IsOmegaComplete (Set.range e))
    (hirr_sep : ∀ p ∈ Order.PosetOrder.irreflexiveSet P, ∀ J : Order.PosetOrder.Ideal P,
      Order.PosetOrder.IsLUB (e '' J.carrier) (e p) → p ∈ J)
    (hirr_eq : Order.PosetOrder.irreflexiveSet Q = e '' Order.PosetOrder.irreflexiveSet P) :
    ∃ Z : PosetPartition W Q,
      Z.IsComplete ∧ Z.IsSemiTrim ∧ IsRegularExtension e Y Z ∧
      ∀ (w : W) (q : Q), w ∈ Z.part q ↔ Order.PosetOrder.IsLUB (e '' (Y.trimIdeal hY w).carrier) q
    := by
  classical
  have hPcnt : Countable P := hY.countable
  have hpr_lub : ∀ p : P,
      Order.PosetOrder.IsLUB (e '' (Order.PosetOrder.Ideal.principal p).carrier) (e p) :=
    fun p ↦ Order.PosetOrder.isLUB_of_mem_of_forall_le ⟨p, Order.PosetOrder.le_refl p, rfl⟩
      (by rintro _ ⟨r, hr, rfl⟩; exact e.map_le_iff.mpr hr)
  have hideal_lub : ∀ J : Order.PosetOrder.Ideal P,
      ∃ q : Q, Order.PosetOrder.IsLUB (e '' J.carrier) q := fun J ↦ by
    have hJne : Nonempty ↥J.carrier := let ⟨x, hx⟩ := J.nonempty; ⟨⟨x, hx⟩⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat ↥J.carrier
    have hstep : ∀ (cur : ↥J.carrier) (n : ℕ),
        ∃ nxt : ↥J.carrier, Order.PosetOrder.le cur.1 nxt.1 ∧ Order.PosetOrder.le (g n).1 nxt.1 :=
      fun cur n ↦ let ⟨z, hzJ, h1, h2⟩ := J.directed cur.2 (g n).2; ⟨⟨z, hzJ⟩, h1, h2⟩
    choose nxt hcur hgn using hstep
    let seq : ℕ → ↥J.carrier := Nat.rec (g 0) fun n cur ↦ nxt cur n
    obtain ⟨q, hq⟩ := homega (fun n ↦ ⟨e (seq n).1, ⟨(seq n).1, rfl⟩⟩) fun n ↦
      Order.PosetOrder.subtype_le_iff.mpr (e.map_le_iff.mpr (hcur (seq n) n))
    refine ⟨q, ⟨?_, fun u hu ↦ hq.2 u fun x ⟨n, hn⟩ ↦ hu x (hn ▸ ⟨(seq n).1, (seq n).2, rfl⟩)⟩⟩
    rintro _ ⟨p, hpJ, rfl⟩
    obtain ⟨n, hn⟩ := hg ⟨p, hpJ⟩
    have hgn_eq : (g n).1 = p := congrArg Subtype.val hn
    have hle : Order.PosetOrder.le p (seq (n + 1)).1 := by rw [← hgn_eq]; exact hgn (seq n) n
    exact Order.PosetOrder.le_trans (e.map_le_iff.mpr hle) (hq.1 (e (seq (n + 1)).1) ⟨n + 1, rfl⟩)
  have hexists_ideal_of_lt : ∀ (p : P) (q : Q), e p < q →
      ∃ J : Order.PosetOrder.Ideal P, p ∈ J ∧ Order.PosetOrder.IsLUB (e '' J.carrier) q := by
    intro p q hlt
    by_cases heq : e p = q
    · exact ⟨Order.PosetOrder.Ideal.principal p, Order.PosetOrder.le_refl p, heq ▸ hpr_lub p⟩
    · exact hlub_gt p q ⟨Order.PosetOrder.le_of_lt hlt, heq⟩
  have hpart_nonempty : ∀ q : Q,
      ({w : W | Order.PosetOrder.IsLUB (e '' (Y.trimIdeal hY w).carrier) q}).Nonempty := fun q ↦ by
    obtain ⟨p, hpq⟩ := hbelow q
    by_cases heq : e p = q
    · obtain ⟨w, hwp⟩ := Y.nonempty' p
      refine ⟨w, ?_⟩
      change Order.PosetOrder.IsLUB _ _
      rw [hY.trimIdeal_eq_principal_iff.mpr hwp, ← heq]; exact hpr_lub p
    · obtain ⟨J, hpJ, hJq⟩ := hlub_gt p q ⟨hpq, heq⟩
      obtain ⟨B, hB⟩ := mem_trimIndex.mp (hY.trimIndex_eq_univ ▸ trivial : p ∈ Y.trimIndex)
      obtain ⟨w, _, hwJ⟩ := hY.exists_mem_trimIdeal_eq J hB hpJ
      refine ⟨w, ?_⟩
      change Order.PosetOrder.IsLUB _ _; rw [hwJ]; exact hJq
  let Z : PosetPartition W Q :=
    { part := fun q ↦ {w : W | Order.PosetOrder.IsLUB (e '' (Y.trimIdeal hY w).carrier) q}
      nonempty' := hpart_nonempty
      pairwiseDisjoint' := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
        hne (hw₁.unique hw₂)
      derivedSet_inter_support' := fun q₂ ↦ by
        have hsup : (⋃ q : Q, {w : W |
            Order.PosetOrder.IsLUB (e '' (Y.trimIdeal hY w).carrier) q}) = Set.univ := by
          ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact hideal_lub (Y.trimIdeal hY w)
        rw [hsup, Set.inter_univ]; ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun hwd ↦ ?_, fun ⟨q₁, hlt, hwq₁⟩ ↦ ?_⟩
        · obtain ⟨q₁, hwq₁⟩ := hideal_lub (Y.trimIdeal hY w)
          refine ⟨q₁, ?_, hwq₁⟩
          have hle : Order.PosetOrder.le q₁ q₂ := hwq₁.2 q₂ ?_
          · rcases hle with hlt | rfl
            · exact hlt
            · by_contra hnotlt
              have hq₁irr : q₁ ∈ Order.PosetOrder.irreflexiveSet Q := hnotlt
              rw [hirr_eq] at hq₁irr
              obtain ⟨p₀, hp₀irr, hp₀eq⟩ := hq₁irr
              have hp₀_part : ∀ z : W,
                  Order.PosetOrder.IsLUB (e '' (Y.trimIdeal hY z).carrier) q₁ →
                  z ∈ Y.part p₀ := fun z hzq₁ ↦ by
                have hp₀Iz := hirr_sep p₀ hp₀irr (Y.trimIdeal hY z) (hp₀eq.symm ▸ hzq₁)
                rw [← hY.trimIdeal_eq_principal_iff]; ext r
                rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe,
                  Order.PosetOrder.Ideal.mem_principal]
                exact ⟨fun hr ↦ e.map_le_iff.mp (hp₀eq ▸ hzq₁.1 (e r) ⟨r, hr, rfl⟩),
                  fun hrp₀ ↦ (Y.trimIdeal hY z).lower hrp₀ hp₀Iz⟩
              have hp₀Iw : p₀ ∈ Y.trimIdeal hY w :=
                hirr_sep p₀ hp₀irr (Y.trimIdeal hY w) (hp₀eq.symm ▸ hwq₁)
              obtain ⟨A, hwA, hA⟩ := mem_trimTypeSet.mp ((mem_trimIdeal hY w).mp hp₀Iw)
              obtain ⟨x, ⟨hxA, hxq₁⟩, hne_xw⟩ :=
                mem_derivedSet_iff_forall_open.mp hwd A A.isOpen hwA
              exact hne_xw (hA.subsingleton_inter hp₀irr
                ⟨hxA, hp₀_part x hxq₁⟩ ⟨hwA, hp₀_part w hwq₁⟩)
          · rintro _ ⟨p, hpIw, rfl⟩
            obtain ⟨A, hwA, hA⟩ := mem_trimTypeSet.mp ((mem_trimIdeal hY w).mp hpIw)
            obtain ⟨x, ⟨hxA, hxq₂⟩, _⟩ := mem_derivedSet_iff_forall_open.mp hwd A A.isOpen hwA
            exact hxq₂.1 (e p) ⟨p, (mem_trimIdeal hY x).mpr (mem_trimTypeSet.mpr ⟨A, hxA, hA⟩), rfl⟩
        · rw [mem_derivedSet_iff_forall_open]; intro U hU hwU
          obtain ⟨p, A, hwA, hAU, hA⟩ := hasTrimBasis_iff.mp hY.hasTrimBasis w U hU hwU
          have hpIw : p ∈ Y.trimIdeal hY w :=
            (mem_trimIdeal hY w).mpr (mem_trimTypeSet.mpr ⟨A, hwA, hA⟩)
          have hep_lt : e p < q₂ :=
            Order.PosetOrder.lt_of_le_of_lt (hwq₁.1 (e p) ⟨p, hpIw, rfl⟩) hlt
          by_cases hsame : e p = q₂
          · have hpp : p < p := e.map_lt_iff.mp (hsame.symm ▸ hep_lt)
            obtain ⟨B, hBA, hBp, hAsdiff⟩ := hY.exists_trimSet_le_and_sdiff hA hpp
            have hwp_choose : ∃ C : CompactOpens W, C ≤ A ∧ w ∉ (C : Set W) ∧ Y.IsTrimSet p C :=
              if hwB : w ∈ (B : Set W) then ⟨A \ B, sdiff_le, fun h ↦ h.2 hwB, hAsdiff⟩
              else ⟨B, hBA, hwB, hBp⟩
            obtain ⟨C, hCA, hwC, hC⟩ := hwp_choose
            obtain ⟨x, hxC, hxp⟩ := hC.nonempty_inter_part
            refine ⟨x, ⟨hAU (hCA hxC), ?_⟩, fun heq ↦ hwC (heq ▸ hxC)⟩
            change Order.PosetOrder.IsLUB _ _
            rw [hY.trimIdeal_eq_principal_iff.mpr hxp, ← hsame]; exact hpr_lub p
          · obtain ⟨J, hpJ, hJq₂⟩ := hexists_ideal_of_lt p q₂ hep_lt
            by_cases hwJ : Y.trimIdeal hY w = J
            · have hnotmax : ∃ p' ∈ J, Order.PosetOrder.sstrict p p' := by
                by_contra hnone; push Not at hnone
                have hJpr : J = Order.PosetOrder.Ideal.principal p := by
                  ext r; rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe,
                    Order.PosetOrder.Ideal.mem_principal]
                  refine ⟨fun hr ↦ ?_, fun hrp ↦ J.lower hrp hpJ⟩
                  obtain ⟨s, hsJ, hps, hrs⟩ := J.directed hpJ hr
                  exact (by_contra fun hne ↦ hnone s hsJ ⟨hps, hne⟩ : p = s) ▸ hrs
                exact hsame ((hJpr ▸ hpr_lub p).unique hJq₂)
              obtain ⟨p', hp'J, hpp', hne_pp'⟩ := hnotmax
              obtain ⟨B, hBA, hBp', hAsdiff⟩ :=
                hY.exists_trimSet_le_and_sdiff hA (hpp'.elim id fun h ↦ (hne_pp' h).elim)
              by_cases hwB : w ∈ (B : Set W)
              · obtain ⟨x, hxA, hxJ⟩ := hY.exists_mem_trimIdeal_eq J hAsdiff hpJ
                refine ⟨x, ⟨hAU ((sdiff_le : A \ B ≤ A) hxA), ?_⟩, fun heq ↦ hxA.2 (heq ▸ hwB)⟩
                change Order.PosetOrder.IsLUB _ _; rw [hxJ]; exact hJq₂
              · obtain ⟨x, hxB, hxJ⟩ := hY.exists_mem_trimIdeal_eq J hBp' hp'J
                refine ⟨x, ⟨hAU (hBA hxB), ?_⟩, fun heq ↦ hwB (heq ▸ hxB)⟩
                change Order.PosetOrder.IsLUB _ _; rw [hxJ]; exact hJq₂
            · obtain ⟨x, hxA, hxJ⟩ := hY.exists_mem_trimIdeal_eq J hA hpJ
              refine ⟨x, ⟨hAU hxA, ?_⟩, fun heq ↦ hwJ (heq ▸ hxJ)⟩
              change Order.PosetOrder.IsLUB _ _; rw [hxJ]; exact hJq₂ }
  have hZcomp : Z.IsComplete := by
    rw [isComplete_iff]; ext w; simp only [mem_support, Set.mem_univ, iff_true]
    exact hideal_lub (Y.trimIdeal hY w)
  have hZreg : IsRegularExtension e Y Z := by
    rw [isRegularExtension_iff]
    refine ⟨fun p w hwp ↦ ?_, fun A q hqA ↦ ?_⟩
    · change Order.PosetOrder.IsLUB _ _; rw [hY.trimIdeal_eq_principal_iff.mpr hwp]; exact hpr_lub p
    · obtain ⟨w, hwA, hwq⟩ := mem_type.mp hqA
      obtain ⟨p, B, hwB, hBA, hB⟩ := hasTrimBasis_iff.mp hY.hasTrimBasis w (A : Set W) A.isOpen hwA
      exact ⟨p, Y.type_mono hBA hB.mem_type_self,
        hwq.1 (e p) ⟨p, (mem_trimIdeal hY w).mpr (mem_trimTypeSet.mpr ⟨B, hwB, hB⟩), rfl⟩⟩
  exact ⟨Z, hZcomp, hZreg.isSemiTrim hY.isSemiTrim, hZreg, fun _ _ ↦ Iff.rfl⟩

end CleanInteriorAndRegularExtensions

section Witnesses

@[instance_reducible]
private def boolDiscretePosetOrder : Order.PosetOrder Bool where
  lt _ _ := False
  lt_trans h _ := h.elim
  lt_antisymm h _ := h.elim

/-- Positive witness: every trim `P`-partition on a Boolean space regularly extends itself along
the identity embedding, and its clean interior has the same trim sets. -/
theorem exists_nontrivial_regular_extension :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : IsBooleanSpace W)
      (_ : SecondCountableTopology W) (P : Type) (instP : Order.PosetOrder P)
      (X : @PosetPartition W P _ instP),
      (∃ p q : P, @LT.lt P instP.toLT p q) ∧
        @IsTrim W P _ instP X ∧
        @IsRegularExtension W P _ instP P instP
          { toFun := id, inj' := Function.injective_id, map_lt_iff' := Iff.rfl } X X := by
  obtain ⟨W, instT, instC, instB, instS, P, instP, X, hlt, _, hTrim⟩ :=
    exists_nontrivial_complete_isTrim
  refine ⟨W, instT, instC, instB, instS, P, instP, X, hlt, hTrim, ?_⟩
  let _ : Order.PosetOrder P := instP
  exact isRegularExtension_iff.mpr
    ⟨fun _ ↦ Set.Subset.rfl, fun _ q hq ↦ ⟨q, hq, Order.PosetOrder.le_refl q⟩⟩

/-- Negative witness: there exist a compact Boolean space `W` and two `P`-partitions `Y, X` of `W`
for which `IsRegularExtension` fails. -/
theorem exists_not_isRegularExtension :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : IsBooleanSpace W)
      (P : Type) (instP : Order.PosetOrder P) (Y X : @PosetPartition W P _ instP),
      ¬ @IsRegularExtension W P _ instP P instP
        { toFun := id, inj' := Function.injective_id, map_lt_iff' := Iff.rfl } Y X := by
  let _ : Order.PosetOrder Bool := boolDiscretePosetOrder
  let _ : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  have hBool : IsBooleanSpace Bool := _root_.IsBooleanSpace.of_locallyCompact_zeroDimensional Bool
  have hder_empty : ∀ s : Set Bool, derivedSet s = ∅ := fun s ↦ by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]
    intro hzd
    obtain ⟨y, ⟨hy1, _⟩, hne⟩ :=
      mem_derivedSet_iff_forall_open.mp hzd {z} (isOpen_discrete _) rfl
    exact hne hy1
  let Y : PosetPartition Bool Bool :=
    { part := fun b ↦ {b}
      nonempty' := fun b ↦ ⟨b, rfl⟩
      pairwiseDisjoint' := fun a b hne ↦ Set.disjoint_singleton.mpr hne
      derivedSet_inter_support' := fun b ↦ by
        rw [hder_empty, Set.empty_inter]
        ext x; simp only [Set.mem_empty_iff_false, Set.mem_iUnion, Set.mem_ofPred_eq, false_iff,
          not_exists]
        intro _ hlt _; exact hlt }
  let X : PosetPartition Bool Bool :=
    { part := fun b ↦ {!b}
      nonempty' := fun b ↦ ⟨!b, rfl⟩
      pairwiseDisjoint' := fun a b hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Bool.not_inj h)
      derivedSet_inter_support' := fun b ↦ by
        rw [hder_empty, Set.empty_inter]
        ext x; simp only [Set.mem_empty_iff_false, Set.mem_iUnion, Set.mem_ofPred_eq, false_iff,
          not_exists]
        intro _ hlt _; exact hlt }
  refine ⟨Bool, ⊥, inferInstance, hBool, Bool, boolDiscretePosetOrder, Y, X, fun hreg ↦ ?_⟩
  have hmem : true ∈ X.part true := (isRegularExtension_iff.mp hreg).1 true rfl
  exact Bool.noConfusion hmem

end Witnesses

end TopologicalSpace.PosetPartition
