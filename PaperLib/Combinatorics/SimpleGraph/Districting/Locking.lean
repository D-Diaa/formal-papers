module

public import PaperLib.Combinatorics.SimpleGraph.Districting.Basic

/-!
# Locked Districtings, Fixed-Part Restriction, Measure Descent, and Size-2 Pairing Bridge

This module develops locked districtings (`SimpleGraph.IsLockedDistricting`) and their obstruction
to metagraph connectivity (`SimpleGraph.IsLockedDistricting.not_connected`), fixed-part restriction
and extension (`SimpleGraph.restrictDistricting`, `SimpleGraph.extendDistricting`,
`SimpleGraph.reachable_insert_fixed_parts`), well-founded measure descent
(`SimpleGraph.exists_reachable_of_measure`), and the size-`2` pairing characterization of ReCom
moves (`SimpleGraph.isDistricting_two_iff`, `SimpleGraph.reComMetagraph_two_adj_iff`).

## Main declarations

- `SimpleGraph.IsLockedDistricting`, `SimpleGraph.isLockedDistricting_def`,
  `SimpleGraph.isLockedDistricting_iff`, `SimpleGraph.isLockedDistricting_iff_forall_not_adj`,
  `SimpleGraph.isLockedDistricting_iff_isIsolated`,
  `SimpleGraph.IsLockedDistricting.not_connected`
- `SimpleGraph.restrictDistricting`, `SimpleGraph.restrictDistricting_parts`,
  `SimpleGraph.extendDistricting`, `SimpleGraph.extendDistricting_parts`,
  `SimpleGraph.extendDistricting_restrictDistricting`,
  `SimpleGraph.restrictDistricting_extendDistricting`, `SimpleGraph.extendDistrictingHom`,
  `SimpleGraph.reachable_insert_fixed_parts`, `SimpleGraph.exists_reachable_of_measure`
- `SimpleGraph.isDistricting_two_iff`, `SimpleGraph.reComMetagraph_two_adj_iff`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Locked Districtings, Fixed-Part Restriction, and Measure Descent -/

section LockedAndRestriction

variable {V : Type*}

private def swapTwoParts [DecidableEq V] {R : Finset V} (P : Finpartition R)
    {D₁ D₂ D₁' D₂' : Finset V} (hD₁ : D₁ ∈ P.parts) (hD₂ : D₂ ∈ P.parts) (hne : D₁ ≠ D₂)
    (h₁' : D₁'.Nonempty) (h₂' : D₂'.Nonempty) (hdisj' : Disjoint D₁' D₂')
    (hunion' : D₁' ∪ D₂' = D₁ ∪ D₂) : Finpartition R where
  parts := insert D₁' (insert D₂' ((P.parts.erase D₁).erase D₂))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    have hrest : ∀ C ∈ (P.parts.erase D₁).erase D₂, Disjoint C D₁' ∧ Disjoint C D₂' := fun C hC ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hC
      have hCsub : Disjoint C (D₁ ∪ D₂) := Finset.disjoint_union_right.mpr
        ⟨P.disjoint hC.2.2 hD₁ hC.2.1, P.disjoint hC.2.2 hD₂ hC.1⟩
      rwa [← hunion', Finset.disjoint_union_right] at hCsub
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_insert] at hA hB
    rcases hA with rfl | rfl | hA <;> rcases hB with rfl | rfl | hB
    · exact (hAB rfl).elim
    · exact hdisj'
    · exact (hrest B hB).1.symm
    · exact hdisj'.symm
    · exact (hAB rfl).elim
    · exact (hrest B hB).2.symm
    · exact (hrest A hA).1
    · exact (hrest A hA).2
    · exact P.disjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB)) hAB
  sup_parts := by
    have heq₁ : insert D₂ ((P.parts.erase D₁).erase D₂) = P.parts.erase D₁ :=
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hD₂⟩)
    have heq₂ : insert D₁ (P.parts.erase D₁) = P.parts := Finset.insert_erase hD₁
    calc (insert D₁' (insert D₂' ((P.parts.erase D₁).erase D₂))).sup id
        = (D₁' ∪ D₂') ⊔ ((P.parts.erase D₁).erase D₂).sup id := by
          simp only [Finset.sup_insert, id_eq, ← sup_assoc]
      _ = (D₁ ∪ D₂) ⊔ ((P.parts.erase D₁).erase D₂).sup id := by rw [hunion']
      _ = (insert D₁ (insert D₂ ((P.parts.erase D₁).erase D₂))).sup id := by
          simp only [Finset.sup_insert, id_eq, ← sup_assoc]
      _ = R := by rw [heq₁, heq₂, P.sup_parts]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨h₁'.ne_empty.symm, h₂'.ne_empty.symm, fun h ↦ P.empty_notMem_parts h.2.2⟩

/-- A districting `P` is *locked* if every pair of adjacent districts `D₁, D₂ ∈ P.1.parts` admits
only `{D₁, D₂}` as a balanced connected bipartition of `D₁ ∪ D₂`. -/
def IsLockedDistricting [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (s : ℕ)
    (P : {P : Finpartition R // G.IsDistricting R s P}) : Prop :=
  ∀ D₁ ∈ P.1.parts, ∀ D₂ ∈ P.1.parts, D₁ ≠ D₂ →
    (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) →
    ∀ D₁' D₂' : Finset V, Disjoint D₁' D₂' → D₁' ∪ D₂' = D₁ ∪ D₂ →
      (G.induce (D₁' : Set V)).Connected → (G.induce (D₂' : Set V)).Connected →
      D₁'.card = s → D₂'.card = s →
      (D₁' = D₁ ∧ D₂' = D₂) ∨ (D₁' = D₂ ∧ D₂' = D₁)

/-- Definitional expansion of `SimpleGraph.IsLockedDistricting`. -/
theorem isLockedDistricting_def [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (s : ℕ)
    (P : {P : Finpartition R // G.IsDistricting R s P}) :
    G.IsLockedDistricting R s P =
      (∀ D₁ ∈ P.1.parts, ∀ D₂ ∈ P.1.parts, D₁ ≠ D₂ →
        (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) →
        ∀ D₁' D₂' : Finset V, Disjoint D₁' D₂' → D₁' ∪ D₂' = D₁ ∪ D₂ →
          (G.induce (D₁' : Set V)).Connected → (G.induce (D₂' : Set V)).Connected →
          D₁'.card = s → D₂'.card = s →
          (D₁' = D₁ ∧ D₂' = D₂) ∨ (D₁' = D₂ ∧ D₂' = D₁)) := rfl

@[simp, grind =]
theorem isLockedDistricting_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P : {P : Finpartition R // G.IsDistricting R s P}} :
    G.IsLockedDistricting R s P ↔
      (∀ D₁ ∈ P.1.parts, ∀ D₂ ∈ P.1.parts, D₁ ≠ D₂ →
        (∃ u ∈ D₁, ∃ v ∈ D₂, G.Adj u v) →
        ∀ D₁' D₂' : Finset V, Disjoint D₁' D₂' → D₁' ∪ D₂' = D₁ ∪ D₂ →
          (G.induce (D₁' : Set V)).Connected → (G.induce (D₂' : Set V)).Connected →
          D₁'.card = s → D₂'.card = s →
          (D₁' = D₁ ∧ D₂' = D₂) ∨ (D₁' = D₂ ∧ D₂' = D₁)) :=
  Iff.rfl

/-- A districting is locked iff it has no neighbor in `SimpleGraph.reComMetagraph`. -/
theorem isLockedDistricting_iff_forall_not_adj [DecidableEq V] {G : SimpleGraph V}
    {R : Finset V} {s : ℕ} {P : {P : Finpartition R // G.IsDistricting R s P}} :
    G.IsLockedDistricting R s P ↔ ∀ Q, ¬ (G.reComMetagraph R s).Adj P Q := by
  constructor
  · intro hlock Q hadj
    obtain ⟨hne, D₁, hD₁, D₂, hD₂, hDne, hcross, D₁', D₂', hdisj', hunion',
      hconn₁', hconn₂', hc₁', hc₂', hparts'⟩ := reComMetagraph_adj_iff.mp hadj
    rcases hlock D₁ hD₁ D₂ hD₂ hDne hcross D₁' D₂' hdisj' hunion' hconn₁' hconn₂' hc₁' hc₂' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply hne; apply Subtype.ext; apply Finpartition.ext; rw [hparts',
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hDne.symm, hD₂⟩), Finset.insert_erase hD₁]
    · apply hne; apply Subtype.ext; apply Finpartition.ext; rw [hparts', Finset.insert_comm,
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hDne.symm, hD₂⟩), Finset.insert_erase hD₁]
  · intro hno D₁ hD₁ D₂ hD₂ hDne hcross D₁' D₂' hdisj' hunion' hconn₁' hconn₂' hc₁' hc₂'
    by_contra hdiff
    obtain ⟨⟨x₁, hx₁⟩⟩ := hconn₁'.nonempty
    obtain ⟨⟨x₂, hx₂⟩⟩ := hconn₂'.nonempty
    let Q₀ : Finpartition R :=
      swapTwoParts P.1 hD₁ hD₂ hDne ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hdisj' hunion'
    have hQ₀ : G.IsDistricting R s Q₀ := fun D hD ↦ by
      simp only [Q₀, swapTwoParts, Finset.mem_insert] at hD
      rcases hD with rfl | rfl | hD
      · exact ⟨hconn₁', hc₁'⟩
      · exact ⟨hconn₂', hc₂'⟩
      · exact P.2 D (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD))
    let Q : {P : Finpartition R // G.IsDistricting R s P} := ⟨Q₀, hQ₀⟩
    have hPQ : P ≠ Q := fun heq ↦ by
      have hD₁'_mem : D₁' ∈ P.1.parts := by
        have h : D₁' ∈ Q₀.parts := by simp [Q₀, swapTwoParts]
        rwa [← congrArg (fun X ↦ X.1.parts) heq] at h
      have hdisj₁₂ : Disjoint D₁ D₂ := P.1.disjoint hD₁ hD₂ hDne
      rcases Finset.mem_union.mp (hunion' ▸ Finset.mem_union_left D₂' hx₁) with hx₁_1 | hx₁_2
      · have h1 : D₁' = D₁ := P.1.eq_of_mem_parts hD₁'_mem hD₁ hx₁ hx₁_1
        have h2 : D₂' = D₂ := by
          rw [← Finset.union_sdiff_cancel_left hdisj', hunion', h1,
            Finset.union_sdiff_cancel_left hdisj₁₂]
        exact hdiff (.inl ⟨h1, h2⟩)
      · have h1 : D₁' = D₂ := P.1.eq_of_mem_parts hD₁'_mem hD₂ hx₁ hx₁_2
        have h2 : D₂' = D₁ := by
          rw [← Finset.union_sdiff_cancel_left hdisj', hunion', h1,
            Finset.union_sdiff_cancel_right hdisj₁₂]
        exact hdiff (.inr ⟨h1, h2⟩)
    exact hno Q (reComMetagraph_adj_iff.mpr ⟨hPQ, D₁, hD₁, D₂, hD₂, hDne, hcross, D₁', D₂',
      hdisj', hunion', hconn₁', hconn₂', hc₁', hc₂', rfl⟩)

/-- A districting is locked iff it is an isolated vertex in `SimpleGraph.reComMetagraph`. -/
theorem isLockedDistricting_iff_isIsolated [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {s : ℕ} {P : {P : Finpartition R // G.IsDistricting R s P}} :
    G.IsLockedDistricting R s P ↔ (G.reComMetagraph R s).IsIsolated P :=
  isLockedDistricting_iff_forall_not_adj

/-- A locked districting prevents `G.reComMetagraph R s` from being connected whenever another
distinct districting exists. -/
theorem IsLockedDistricting.not_connected [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {s : ℕ} {P : {P : Finpartition R // G.IsDistricting R s P}}
    (hlock : G.IsLockedDistricting R s P) (hne : ∃ Q, Q ≠ P) :
    ¬ (G.reComMetagraph R s).Connected := by
  intro hconn
  obtain ⟨Q, hQP⟩ := hne
  obtain ⟨R', hadj⟩ := (hconn.preconnected P Q).nonempty_neighborSet_left hQP.symm
  exact isLockedDistricting_iff_forall_not_adj.mp hlock R' hadj

/-- Restrict a districting `P` on `R` to `R \ F.biUnion id` by deleting a fixed subset of parts
`F ⊆ P.1.parts`. -/
def restrictDistricting [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    (P : {P : Finpartition R // G.IsDistricting R s P}) (F : Finset (Finset V))
    (hFP : F ⊆ P.1.parts) :
    {Q : Finpartition (R \ F.biUnion id) // G.IsDistricting (R \ F.biUnion id) s Q} :=
  ⟨P.1.ofSubset (Finset.sdiff_subset (s := P.1.parts) (t := F)) (by
    ext x
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_sdiff, id_eq, not_exists,
      not_and]
    refine ⟨fun ⟨B, ⟨hB, hBF⟩, hxB⟩ ↦ ⟨P.1.le hB hxB, fun C hCF hxC ↦
      Finset.disjoint_left.mp (P.1.disjoint (hFP hCF) hB (fun h ↦ hBF (h ▸ hCF))) hxC hxB⟩,
      fun ⟨hxR, hxF⟩ ↦ let ⟨B, hB, hxB⟩ := P.1.exists_mem hxR
        ⟨B, ⟨hB, fun hBF ↦ hxF B hBF hxB⟩, hxB⟩⟩),
   fun D hD ↦ P.2 D (Finset.mem_sdiff.mp hD).1⟩

@[simp, grind =]
theorem restrictDistricting_parts [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    (P : {P : Finpartition R // G.IsDistricting R s P}) (F : Finset (Finset V))
    (hFP : F ⊆ P.1.parts) :
    (restrictDistricting P F hFP).1.parts = P.1.parts \ F := rfl

/-- Extend a districting on `R \ F.biUnion id` back to `R` by inserting a pairwise disjoint
collection `F` of connected size-`s` districts contained in `R`. -/
def extendDistricting [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    (F : Finset (Finset V)) (hdisj : F.SupIndep id) (hbot : ∅ ∉ F)
    (hsub : F.biUnion id ⊆ R)
    (hF : ∀ D ∈ F, (G.induce (D : Set V)).Connected ∧ D.card = s)
    (Q : {Q : Finpartition (R \ F.biUnion id) // G.IsDistricting (R \ F.biUnion id) s Q}) :
    {P : Finpartition R // G.IsDistricting R s P} :=
  ⟨{ parts := Q.1.parts ∪ F
     supIndep := by
       rw [Finset.supIndep_iff_pairwiseDisjoint]
       have hQR : ∀ A ∈ Q.1.parts, ∀ B ∈ F, Disjoint A B := fun A hA B hB ↦
         Finset.sdiff_disjoint.mono (Q.1.le hA) (Finset.subset_biUnion_of_mem id hB)
       intro A hA B hB hne
       rw [Finset.mem_coe, Finset.mem_union] at hA hB
       rcases hA with hA | hA <;> rcases hB with hB | hB
       · exact Q.1.disjoint hA hB hne
       · exact hQR A hA B hB
       · exact (hQR B hB A hA).symm
       · exact hdisj.pairwiseDisjoint hA hB hne
     sup_parts := by
       rw [Finset.sup_union, Q.1.sup_parts]
       change (R \ F.biUnion id) ∪ F.sup id = R
       rw [Finset.sup_eq_biUnion]
       exact Finset.sdiff_union_of_subset hsub
     bot_notMem := by
       simp only [Finset.bot_eq_empty, Finset.mem_union, not_or]
       exact ⟨Q.1.empty_notMem_parts, hbot⟩ },
   fun D hD ↦ (Finset.mem_union.mp hD).elim (Q.2 D) (hF D)⟩

@[simp, grind =]
theorem extendDistricting_parts [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    (F : Finset (Finset V)) (hdisj : F.SupIndep id) (hbot : ∅ ∉ F)
    (hsub : F.biUnion id ⊆ R)
    (hF : ∀ D ∈ F, (G.induce (D : Set V)).Connected ∧ D.card = s)
    (Q : {Q : Finpartition (R \ F.biUnion id) // G.IsDistricting (R \ F.biUnion id) s Q}) :
    (extendDistricting F hdisj hbot hsub hF Q).1.parts = Q.1.parts ∪ F := rfl

@[simp]
theorem extendDistricting_restrictDistricting [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {s : ℕ} (P : {P : Finpartition R // G.IsDistricting R s P}) (F : Finset (Finset V))
    (hFP : F ⊆ P.1.parts) :
    extendDistricting F (P.1.supIndep.subset hFP) (fun h ↦ P.1.empty_notMem_parts (hFP h))
      (Finset.biUnion_subset.mpr fun _ hD ↦ P.1.le (hFP hD)) (fun D hD ↦ P.2 D (hFP hD))
      (restrictDistricting P F hFP) = P := by
  apply Subtype.ext; apply Finpartition.ext
  rw [extendDistricting_parts, restrictDistricting_parts, Finset.sdiff_union_of_subset hFP]

@[simp]
theorem restrictDistricting_extendDistricting [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {s : ℕ} (F : Finset (Finset V)) (hdisj : F.SupIndep id) (hbot : ∅ ∉ F)
    (hsub : F.biUnion id ⊆ R) (hF : ∀ D ∈ F, (G.induce (D : Set V)).Connected ∧ D.card = s)
    (Q : {Q : Finpartition (R \ F.biUnion id) // G.IsDistricting (R \ F.biUnion id) s Q}) :
    restrictDistricting (extendDistricting F hdisj hbot hsub hF Q) F
      (by rw [extendDistricting_parts]; exact Finset.subset_union_right) = Q := by
  apply Subtype.ext; apply Finpartition.ext
  rw [restrictDistricting_parts, extendDistricting_parts]
  ext D
  simp only [Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun ⟨hD, hDF⟩ ↦ hD.resolve_right hDF, fun hD ↦ ⟨.inl hD, fun hDF ↦ ?_⟩⟩
  obtain ⟨x, hxD⟩ := Q.1.nonempty_of_mem_parts hD
  exact (Finset.mem_sdiff.mp (Q.1.le hD hxD)).2 (Finset.mem_biUnion.mpr ⟨D, hDF, hxD⟩)

/-- Extending districtings by fixed disjoint parts `F` defines a graph homomorphism from
`G.reComMetagraph (R \ F.biUnion id) s` to `G.reComMetagraph R s`. -/
def extendDistrictingHom [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    (F : Finset (Finset V)) (hdisj : F.SupIndep id) (hbot : ∅ ∉ F)
    (hsub : F.biUnion id ⊆ R)
    (hF : ∀ D ∈ F, (G.induce (D : Set V)).Connected ∧ D.card = s) :
    G.reComMetagraph (R \ F.biUnion id) s →g G.reComMetagraph R s where
  toFun := extendDistricting F hdisj hbot hsub hF
  map_rel' {Q₁ Q₂} hQ := by
    obtain ⟨hne, D₁, hD₁, D₂, hD₂, hDne, hcross, D₁', D₂', hdisj', hunion',
      hconn₁', hconn₂', hc₁', hc₂', hparts'⟩ := reComMetagraph_adj_iff.mp hQ
    have hdisj_parts : ∀ Q : {Q : Finpartition (R \ F.biUnion id) //
        G.IsDistricting (R \ F.biUnion id) s Q}, Disjoint Q.1.parts F := fun Q ↦
      Finset.disjoint_left.mpr fun D hDQ hDF ↦ let ⟨x, hx⟩ := Q.1.nonempty_of_mem_parts hDQ
        (Finset.mem_sdiff.mp (Q.1.le hDQ hx)).2 (Finset.mem_biUnion.mpr ⟨D, hDF, hx⟩)
    have hnot₁ : D₁ ∉ F := Finset.disjoint_left.mp (hdisj_parts Q₁) hD₁
    have hnot₂ : D₂ ∉ F := Finset.disjoint_left.mp (hdisj_parts Q₁) hD₂
    have hne_ext : extendDistricting F hdisj hbot hsub hF Q₁ ≠
        extendDistricting F hdisj hbot hsub hF Q₂ := fun heq ↦ hne (by
      have hp : Q₁.1.parts ∪ F = Q₂.1.parts ∪ F :=
        congrArg (fun X ↦ X.1.parts) heq
      apply Subtype.ext; apply Finpartition.ext; ext X
      have hX : X ∈ Q₁.1.parts ∪ F ↔ X ∈ Q₂.1.parts ∪ F := by rw [hp]
      by_cases hXF : X ∈ F
      · exact iff_of_false (Finset.disjoint_right.mp (hdisj_parts Q₁) hXF)
          (Finset.disjoint_right.mp (hdisj_parts Q₂) hXF)
      · simpa [Finset.mem_union, hXF] using hX)
    refine reComMetagraph_adj_iff.mpr ⟨hne_ext,
      D₁, by rw [extendDistricting_parts]; exact Finset.mem_union_left F hD₁,
      D₂, by rw [extendDistricting_parts]; exact Finset.mem_union_left F hD₂,
      hDne, hcross, D₁', D₂', hdisj', hunion', hconn₁', hconn₂', hc₁', hc₂', ?_⟩
    rw [extendDistricting_parts, extendDistricting_parts, hparts']
    ext X
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | rfl | ⟨h2, h1, hX⟩) | hF')
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨h2, h1, .inl hX⟩)
      · exact .inr (.inr ⟨fun h ↦ hnot₂ (h ▸ hF'), fun h ↦ hnot₁ (h ▸ hF'), .inr hF'⟩)
    · rintro (rfl | rfl | ⟨h2, h1, hX | hF'⟩)
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr ⟨h2, h1, hX⟩))
      · exact .inr hF'

/-- Reachability between restricted districtings lifts back to `G.reComMetagraph R s`. -/
theorem reachable_insert_fixed_parts [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    {P₁ P₂ : {P : Finpartition R // G.IsDistricting R s P}} (F : Finset (Finset V))
    (h₁ : F ⊆ P₁.1.parts) (h₂ : F ⊆ P₂.1.parts)
    (hreach : (G.reComMetagraph (R \ F.biUnion id) s).Reachable
      (restrictDistricting P₁ F h₁) (restrictDistricting P₂ F h₂)) :
    (G.reComMetagraph R s).Reachable P₁ P₂ := by
  let f := extendDistrictingHom F (P₁.1.supIndep.subset h₁)
    (fun h ↦ P₁.1.empty_notMem_parts (h₁ h))
    (Finset.biUnion_subset.mpr fun _ hD ↦ P₁.1.le (h₁ hD)) (fun D hD ↦ P₁.2 D (h₁ hD))
  have hmap := hreach.map f
  have h2 : f (restrictDistricting P₂ F h₂) = P₂ := by
    apply Subtype.ext; apply Finpartition.ext
    change (restrictDistricting P₂ F h₂).1.parts ∪ F = P₂.1.parts
    rw [restrictDistricting_parts, Finset.sdiff_union_of_subset h₂]
  rwa [show f (restrictDistricting P₁ F h₁) = P₁ from
    extendDistricting_restrictDistricting P₁ F h₁, h2] at hmap

/-- Well-founded descent on a natural-valued measure in `SimpleGraph.reComMetagraph`: if every
districting failing `Pred` can step to a districting that either satisfies `Pred` or strictly
decreases `measure`, then every districting reaches one satisfying `Pred`. -/
theorem exists_reachable_of_measure [DecidableEq V] {G : SimpleGraph V} {R : Finset V} {s : ℕ}
    (Pred : {P : Finpartition R // G.IsDistricting R s P} → Prop)
    (measure : {P : Finpartition R // G.IsDistricting R s P} → ℕ)
    (hstep : ∀ P, ¬ Pred P →
      ∃ Q, (G.reComMetagraph R s).Adj P Q ∧ (Pred Q ∨ measure Q < measure P))
    (P : {P : Finpartition R // G.IsDistricting R s P}) :
    ∃ Q, (G.reComMetagraph R s).Reachable P Q ∧ Pred Q := by
  have key : ∀ n P, measure P = n → ∃ Q, (G.reComMetagraph R s).Reachable P Q ∧ Pred Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hn
      by_cases hP : Pred P
      · exact ⟨P, .rfl, hP⟩
      · obtain ⟨Q, hadj, hQ | hlt⟩ := hstep P hP
        · exact ⟨Q, hadj.reachable, hQ⟩
        · obtain ⟨Q', hreach, hQ'⟩ := ih (measure Q) (hn ▸ hlt) Q rfl
          exact ⟨Q', hadj.reachable.trans hreach, hQ'⟩
  exact key (measure P) P rfl

end LockedAndRestriction

/-! ### Size-2 Pairing Bridge -/

section SizeTwo

variable {V : Type*}

private lemma connected_card_two_iff [DecidableEq V] {G : SimpleGraph V} {D : Finset V} :
    (G.induce (D : Set V)).Connected ∧ D.card = 2 ↔
      ∃ u v : V, G.Adj u v ∧ D = {u, v} := by
  constructor
  · rintro ⟨hconn, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨p⟩ := hconn ⟨u, by simp⟩ ⟨v, by simp⟩
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ =>
      have hw : w.1 = u ∨ w.1 = v := by
        simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using w.2
      have hwu : w.1 ≠ u := fun h ↦ hadj.ne (Subtype.ext h).symm
      exact ⟨u, v, (hw.resolve_left hwu) ▸ hadj, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨?_, Finset.card_pair huv.ne⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact induce_pair_connected_of_adj huv

/-- A partition `P : Finpartition R` is a `2`-districting iff every part is an edge `{u, v}` of
`G`. -/
theorem isDistricting_two_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {P : Finpartition R} :
    G.IsDistricting R 2 P ↔ ∀ D ∈ P.parts, ∃ u v : V, G.Adj u v ∧ D = {u, v} := by
  simp only [isDistricting_iff, connected_card_two_iff]

private lemma card_inter_two_parts_ne_zero [DecidableEq V] {D₁ D₂ D₁' D₂' : Finset V}
    (hc₁ : D₁.card = 2) (hc₂ : D₂.card = 2) (hc₁' : D₁'.card = 2)
    (hdisj₁₂ : Disjoint D₁ D₂) (hdisj' : Disjoint D₁' D₂') (hunion : D₁' ∪ D₂' = D₁ ∪ D₂)
    (hdiff : ¬ ((D₁' = D₁ ∧ D₂' = D₂) ∨ (D₁' = D₂ ∧ D₂' = D₁))) :
    (D₁' ∩ D₁).card = 1 := by
  have hle : (D₁' ∩ D₁).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hc₁
  have hne₂ : (D₁' ∩ D₁).card ≠ 2 := fun h ↦ by
    have heq₁ : D₁' = D₁ := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [h, hc₁'])).symm.trans (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [h, hc₁]))
    have heq₂ : D₂' = D₂ := by
      rw [← Finset.union_sdiff_cancel_left hdisj', hunion, heq₁,
        Finset.union_sdiff_cancel_left hdisj₁₂]
    exact hdiff (.inl ⟨heq₁, heq₂⟩)
  have hne₀ : (D₁' ∩ D₁).card ≠ 0 := fun h ↦ by
    have hdisj'₁ : Disjoint D₁' D₁ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
    have hsub : D₁' ⊆ D₂ := fun x hx ↦
      (Finset.mem_union.mp (hunion ▸ Finset.mem_union_left D₂' hx)).resolve_left
        (Finset.disjoint_left.mp hdisj'₁ hx)
    have heq₁ : D₁' = D₂ := Finset.eq_of_subset_of_card_le hsub (by rw [hc₁', hc₂])
    have heq₂ : D₂' = D₁ := by
      rw [← Finset.union_sdiff_cancel_left hdisj', hunion, heq₁,
        Finset.union_sdiff_cancel_right hdisj₁₂]
    exact hdiff (.inr ⟨heq₁, heq₂⟩)
  omega

private lemma adj_of_pair_eq_pair [DecidableEq V] {G : SimpleGraph V} {b d q₁ q₂ : V}
    (hne : b ≠ d) (hq : G.Adj q₁ q₂) (heq : ({b, d} : Finset V) = {q₁, q₂}) : G.Adj b d := by
  have hb : b = q₁ ∨ b = q₂ := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (heq ▸ (Finset.mem_insert_self b {d}) : b ∈ ({q₁, q₂} : Finset V))
  have hd : d = q₁ ∨ d = q₂ := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d) : d ∈ ({q₁, q₂} : Finset V))
  rcases hb with rfl | rfl <;> rcases hd with hd | hd
  · exact (hne hd.symm).elim
  · exact hd ▸ hq
  · exact hd ▸ hq.symm
  · exact (hne hd.symm).elim

/-- Adjacency in `G.reComMetagraph R 2` is equivalent to swapping two edges `{a, b} ≠ {c, d}`
for two cross-edges `{a, c}` and `{b, d}`. -/
theorem reComMetagraph_two_adj_iff [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {P₁ P₂ : {P : Finpartition R // G.IsDistricting R 2 P}} :
    (G.reComMetagraph R 2).Adj P₁ P₂ ↔
      P₁ ≠ P₂ ∧ ∃ a b c d : V, ({a, b} : Finset V) ∈ P₁.1.parts ∧
        ({c, d} : Finset V) ∈ P₁.1.parts ∧ ({a, b} : Finset V) ≠ {c, d} ∧
        G.Adj a c ∧ G.Adj b d ∧
        P₂.1.parts = insert ({a, c} : Finset V)
          (insert ({b, d} : Finset V) ((P₁.1.parts.erase {a, b}).erase {c, d})) := by
  constructor
  · intro hadj
    obtain ⟨hne, D₁, hD₁, D₂, hD₂, hDne, -, D₁', D₂', hdisj', hunion',
      hconn₁', hconn₂', hc₁', hc₂', hparts'⟩ := reComMetagraph_adj_iff.mp hadj
    have hdisj₁₂ : Disjoint D₁ D₂ := P₁.1.disjoint hD₁ hD₂ hDne
    have hdiff : ¬ ((D₁' = D₁ ∧ D₂' = D₂) ∨ (D₁' = D₂ ∧ D₂' = D₁)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · apply hne; apply Subtype.ext; apply Finpartition.ext; rw [hparts',
          Finset.insert_erase (Finset.mem_erase.mpr ⟨hDne.symm, hD₂⟩), Finset.insert_erase hD₁]
      · apply hne; apply Subtype.ext; apply Finpartition.ext; rw [hparts', Finset.insert_comm,
          Finset.insert_erase (Finset.mem_erase.mpr ⟨hDne.symm, hD₂⟩), Finset.insert_erase hD₁]
    obtain ⟨a, ha_inter⟩ := Finset.card_eq_one.mp (card_inter_two_parts_ne_zero
      (P₁.2.card_part hD₁) (P₁.2.card_part hD₂) hc₁' hdisj₁₂ hdisj' hunion' hdiff)
    obtain ⟨p₁, p₂, hp₁₂, hD₁'_eq⟩ := connected_card_two_iff.mp ⟨hconn₁', hc₁'⟩
    obtain ⟨q₁, q₂, hq₁₂, hD₂'_eq⟩ := connected_card_two_iff.mp ⟨hconn₂', hc₂'⟩
    have ha₁ : a ∈ D₁' := (Finset.mem_inter.mp (ha_inter ▸ Finset.mem_singleton_self a)).1
    have haD₁ : a ∈ D₁ := (Finset.mem_inter.mp (ha_inter ▸ Finset.mem_singleton_self a)).2
    have hD₁'_pair : ∃ c : V, G.Adj a c ∧ D₁' = {a, c} ∧ c ∈ D₂ := by
      rw [hD₁'_eq, Finset.mem_insert, Finset.mem_singleton] at ha₁
      rcases ha₁ with rfl | rfl
      · refine ⟨p₂, hp₁₂, hD₁'_eq, (Finset.mem_union.mp (hunion' ▸ Finset.mem_union_left D₂'
          (hD₁'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)))).resolve_left
          fun hp₂D₁ ↦ hp₁₂.ne (Finset.mem_singleton.mp (ha_inter ▸ Finset.mem_inter.mpr
            ⟨hD₁'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂), hp₂D₁⟩)).symm⟩
      · refine ⟨p₁, hp₁₂.symm, by rw [hD₁'_eq, Finset.pair_comm],
          (Finset.mem_union.mp (hunion' ▸ Finset.mem_union_left D₂'
            (hD₁'_eq ▸ Finset.mem_insert_self p₁ {a}))).resolve_left fun hp₁D₁ ↦
            hp₁₂.ne (Finset.mem_singleton.mp (ha_inter ▸ Finset.mem_inter.mpr
              ⟨hD₁'_eq ▸ Finset.mem_insert_self p₁ {a}, hp₁D₁⟩))⟩
    obtain ⟨c, hac, hD₁'_ac, hcD₂⟩ := hD₁'_pair
    have extract_pair : ∀ {X : Finset V} {x : V}, X.card = 2 → x ∈ X →
        ∃ y : V, y ∈ X ∧ x ≠ y ∧ X = {x, y} := fun {X x} hcX hxX ↦ by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcX
      rcases Finset.mem_insert.mp hxX with rfl | hx
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv, rfl⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨u, Finset.mem_insert_self u {v}, huv.symm, Finset.pair_comm u v⟩
    obtain ⟨b, hbD₁, hab_ne, hD₁_ab⟩ := extract_pair (P₁.2.card_part hD₁) haD₁
    obtain ⟨d, hdD₂, hcd_ne, hD₂_cd⟩ := extract_pair (P₁.2.card_part hD₂) hcD₂
    have hdisj_all : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d :=
      ⟨hac.ne, fun h ↦ Finset.disjoint_left.mp hdisj₁₂ haD₁ (h ▸ hdD₂),
        fun h ↦ Finset.disjoint_left.mp hdisj₁₂ hbD₁ (h ▸ hcD₂),
        fun h ↦ Finset.disjoint_left.mp hdisj₁₂ hbD₁ (h ▸ hdD₂)⟩
    have hD₂'_bd : D₂' = {b, d} := by
      rw [← Finset.union_sdiff_cancel_left hdisj', hunion', hD₁_ab, hD₂_cd, hD₁'_ac]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hmem, hx⟩
        rcases hmem with (rfl | rfl) | (rfl | rfl)
        · exact (hx (.inl rfl)).elim
        · exact .inl rfl
        · exact (hx (.inr rfl)).elim
        · exact .inr rfl
      · rintro (rfl | rfl)
        · exact ⟨.inl (.inr rfl), fun h ↦ h.elim hab_ne.symm hdisj_all.2.2.1⟩
        · exact ⟨.inr (.inr rfl), fun h ↦ h.elim hdisj_all.2.1.symm hcd_ne.symm⟩
    have hbd : G.Adj b d := adj_of_pair_eq_pair hdisj_all.2.2.2 hq₁₂ (hD₂'_bd.symm.trans hD₂'_eq)
    refine ⟨hne, a, b, c, d, hD₁_ab ▸ hD₁, hD₂_cd ▸ hD₂, hD₁_ab ▸ hD₂_cd ▸ hDne, hac, hbd, ?_⟩
    rw [← hD₁_ab, ← hD₂_cd, ← hD₁'_ac, ← hD₂'_bd]
    exact hparts'
  · rintro ⟨hne, a, b, c, d, hab, hcd, hne_parts, hac, hbd, hparts'⟩
    have hdisj₁₂ : Disjoint ({a, b} : Finset V) {c, d} := P₁.1.disjoint hab hcd hne_parts
    have hab_ne : a ≠ b := Finset.card_pair_eq_two_iff.mp (P₁.2.card_part hab)
    have hcd_ne : c ≠ d := Finset.card_pair_eq_two_iff.mp (P₁.2.card_part hcd)
    have ha_ne_d : a ≠ d := fun h ↦ Finset.disjoint_left.mp hdisj₁₂
      (Finset.mem_insert_self a {b})
      (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    have hb_ne_c : b ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj₁₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (by rw [h]; exact Finset.mem_insert_self c {d})
    have hdisj_ac_bd : Disjoint ({a, c} : Finset V) {b, d} := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx | hx
      · exact hab_ne hx
      · exact ha_ne_d hx
      · exact hb_ne_c hx.symm
      · exact hcd_ne hx
    refine reComMetagraph_adj_iff.mpr ⟨hne, {a, b}, hab, {c, d}, hcd, hne_parts,
      ⟨a, Finset.mem_insert_self a {b}, c, Finset.mem_insert_self c {d}, hac⟩,
      {a, c}, {b, d}, hdisj_ac_bd, by ext x; simp; tauto,
      by rw [Finset.coe_insert, Finset.coe_singleton]; exact induce_pair_connected_of_adj hac,
      by rw [Finset.coe_insert, Finset.coe_singleton]; exact induce_pair_connected_of_adj hbd,
      Finset.card_pair hac.ne, Finset.card_pair hbd.ne, hparts'⟩

end SizeTwo

end SimpleGraph
