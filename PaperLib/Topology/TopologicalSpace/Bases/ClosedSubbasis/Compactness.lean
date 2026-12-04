module

public import PaperLib.Topology.TopologicalSpace.Bases.ClosedSubbasis.Basic

/-!
# Closed-Subbasis Compactness, Sobriety, and Disconnectedness

This module establishes compactness, sobriety, and disconnectedness criteria for closed-subbasis
topologies (`PaperLib.TopologicalSpace.closedSubbasisTopology 𝒮`), building on
`PaperLib.Topology.TopologicalSpace.Bases.ClosedSubbasis.Basic`:

1. Alexander's closed-subbasis compactness theorem in subset, space, and finite-intersection
   forms (`PaperLib.TopologicalSpace.isCompact_of_closedSubbasis`,
   `PaperLib.TopologicalSpace.compactSpace_of_closedSubbasis`,
   `PaperLib.TopologicalSpace.compactSpace_iff_closedSubbasis`,
   `PaperLib.TopologicalSpace.compactSpace_iff_closedSubbasis_fip`);
2. Closed-subbasis quasi-sobriety criteria
   (`PaperLib.TopologicalSpace.quasiSober_of_closedSubbasis`,
   `PaperLib.TopologicalSpace.quasiSober_iff_of_closedSubbasis`,
   `PaperLib.TopologicalSpace.quasiSober_iff_of_closedSubbasis_sInter`);
3. Strong disconnectedness (`PaperLib.TopologicalSpace.StronglyDisconnectedBy`) and its
   equivalence with failure of preconnectedness and connectedness for compact closed bases closed
   under binary intersections (see
`PaperLib.TopologicalSpace.not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis`
   and
`PaperLib.TopologicalSpace.not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasisOfSubbasis`
   below); and
4. Compactness, sobriety, connectedness, and disconnectedness sharpness witnesses on discrete and
   indiscrete `Fin 2`, `CofiniteTopology ℕ`, Sierpiński `Fin 2`, and discrete `Fin 3`.

## Main declarations

- `PaperLib.TopologicalSpace.isCompact_of_closedSubbasis`,
  `PaperLib.TopologicalSpace.compactSpace_of_closedSubbasis`,
  `PaperLib.TopologicalSpace.compactSpace_iff_closedSubbasis`,
  `PaperLib.TopologicalSpace.compactSpace_iff_closedSubbasis_fip`: Alexander's closed-subbasis
  compactness theorems.
- `PaperLib.TopologicalSpace.quasiSober_of_closedSubbasis`,
  `PaperLib.TopologicalSpace.quasiSober_iff_of_closedSubbasis`,
  `PaperLib.TopologicalSpace.quasiSober_iff_of_closedSubbasis_sInter`: closed-subbasis
  quasi-sobriety criteria.
- `PaperLib.TopologicalSpace.StronglyDisconnectedBy`,
  `PaperLib.TopologicalSpace.stronglyDisconnectedBy_def`,
  `PaperLib.TopologicalSpace.stronglyDisconnectedBy_iff`,
  `PaperLib.TopologicalSpace.not_stronglyDisconnectedBy_empty`,
  `PaperLib.TopologicalSpace.stronglyDisconnectedBy_mono`,
  `PaperLib.TopologicalSpace.not_preconnectedSpace_of_stronglyDisconnectedBy`,
  `PaperLib.TopologicalSpace.not_preconnectedSpace_of_stronglyDisconnectedBy_of_closedSubbasis`,
  `PaperLib.TopologicalSpace.not_connectedSpace_of_stronglyDisconnectedBy`: strong disconnectedness
  and basic properties.
- Compact closed-basis partition equivalences:
`PaperLib.TopologicalSpace.not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis`
  and
  `PaperLib.TopologicalSpace.not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis`
  for general compact closed bases, together with
  `PaperLib.TopologicalSpace.not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasisOfSubbasis`
  and
  `PaperLib.TopologicalSpace.not_connectedSpace_iff_stronglyDisconnectedBy_closedBasisOfSubbasis`
  for `closedBasisOfSubbasis`.
- `PaperLib.TopologicalSpace.stronglyDisconnectedBy_discreteFin2ClosedSubbasis`,
  `PaperLib.TopologicalSpace.not_connectedSpace_fin2_discrete`,
  `PaperLib.TopologicalSpace.compactSpace_withTopology_top_fin2`,
  `PaperLib.TopologicalSpace.connectedSpace_withTopology_top_fin2`,
  `PaperLib.TopologicalSpace.quasiSober_withTopology_top_fin2`,
  `PaperLib.TopologicalSpace.compactSpace_cofiniteTopology_of_closedSubbasis`,
  `PaperLib.TopologicalSpace.irreducibleSpace_cofiniteTopology_nat`,
  `PaperLib.TopologicalSpace.connectedSpace_cofiniteTopology_nat`,
  `PaperLib.TopologicalSpace.not_quasiSober_cofiniteTopology_nat`,
  `PaperLib.TopologicalSpace.quasiSober_sierpinskiFin2`,
  `PaperLib.TopologicalSpace.compactSpace_sierpinskiFin2`,
  `PaperLib.TopologicalSpace.connectedSpace_sierpinskiFin2`,
  `PaperLib.TopologicalSpace.exists_compact_not_preconnected_not_stronglyDisconnectedBy`:
  compactness, sobriety, connectedness, and disconnectedness sharpness witnesses.
-/

public section

open Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### Alexander's Closed-Subbasis Compactness and Quasi-Sobriety -/

section CompactnessAndSobriety

/-- **Alexander's Closed-Subbasis Theorem (Subset Form)**: in a space with closed subbasis `𝒮`,
a subset `K` is quasi-compact if every subfamily `ℱ ⊆ 𝒮` disjoint from `K` in intersection has a
finite subfamily `𝒢 ⊆ ℱ` already disjoint from `K` in intersection. -/
theorem isCompact_of_closedSubbasis {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮) {K : Set X}
    (hfin : ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → Disjoint K (⋂₀ ℱ) →
      ∃ 𝒢 ⊆ ℱ, 𝒢.Finite ∧ Disjoint K (⋂₀ 𝒢)) :
    IsCompact K := by
  refine isCompact_generateFrom (closedSubbasisTopology_def 𝒮 ▸ ht) fun P hP hcov ↦ ?_
  let ℱ : Set (Set X) := {S ∈ 𝒮 | Sᶜ ∈ P}
  have hℱsub : ℱ ⊆ 𝒮 := fun _ h ↦ h.1
  have hcompl_eq : compl '' ℱ = P := by
    ext U
    refine ⟨?_, fun hU ↦ ?_⟩
    · rintro ⟨S, ⟨_, hSP⟩, rfl⟩
      exact hSP
    · obtain ⟨S, hS, rfl⟩ := hP hU
      exact ⟨S, ⟨hS, hU⟩, rfl⟩
  have hdisj : Disjoint K (⋂₀ ℱ) := by
    rw [Set.disjoint_left]
    intro x hxK hxℱ
    obtain ⟨U, hUP, hxU⟩ := mem_sUnion.mp (hcov hxK)
    rw [← hcompl_eq] at hUP
    obtain ⟨S, hSℱ, rfl⟩ := hUP
    exact hxU (hxℱ S hSℱ)
  obtain ⟨𝒢, h𝒢sub, h𝒢fin, h𝒢disj⟩ := hfin ℱ hℱsub hdisj
  refine ⟨compl '' 𝒢, (image_mono h𝒢sub).trans hcompl_eq.subset, h𝒢fin.image _, fun x hxK ↦ ?_⟩
  have hxnot : x ∉ ⋂₀ 𝒢 := Set.disjoint_left.mp h𝒢disj hxK
  simp only [mem_sInter, not_forall] at hxnot
  obtain ⟨S, hS𝒢, hxS⟩ := hxnot
  exact mem_sUnion_of_mem hxS (mem_image_of_mem compl hS𝒢)

/-- **Alexander's Closed-Subbasis Theorem**: a space with closed subbasis `𝒮` is quasi-compact if
every subfamily `ℱ ⊆ 𝒮` with empty intersection admits a finite subfamily with empty
intersection. -/
theorem compactSpace_of_closedSubbasis {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮)
    (hfin : ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → ⋂₀ ℱ = ∅ → ∃ 𝒢 ⊆ ℱ, 𝒢.Finite ∧ ⋂₀ 𝒢 = ∅) :
    CompactSpace X := by
  refine ⟨isCompact_of_closedSubbasis ht fun ℱ hℱ hdisj ↦ ?_⟩
  obtain ⟨𝒢, h𝒢sub, h𝒢fin, h𝒢emp⟩ := hfin ℱ hℱ (univ_disjoint.mp hdisj)
  exact ⟨𝒢, h𝒢sub, h𝒢fin, univ_disjoint.mpr h𝒢emp⟩

/-- Full iff characterization of `CompactSpace` via closed subbases (finite empty
subintersections). -/
theorem compactSpace_iff_closedSubbasis {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮) :
    CompactSpace X ↔
      ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → ⋂₀ ℱ = ∅ → ∃ 𝒢 ⊆ ℱ, 𝒢.Finite ∧ ⋂₀ 𝒢 = ∅ := by
  refine ⟨fun hcomp ↦ ?_, compactSpace_of_closedSubbasis ht⟩
  intro ℱ hℱ hℱemp
  have hclosed : ∀ S : ℱ, IsClosed S.1 := fun S ↦ isClosed_of_mem_closedSubbasis ht (hℱ S.2)
  have hiInter : ⋂ S : ℱ, S.1 = ∅ := by
    rwa [← sInter_eq_iInter]
  by_contra! hne
  have hfin_ne : ∀ s : Finset ℱ, (⋂ S ∈ s, S.1).Nonempty := by
    intro s
    classical
    let 𝒢 : Set (Set X) := Subtype.val '' (s : Set ℱ)
    have h𝒢sub : 𝒢 ⊆ ℱ := fun _ ⟨S, _, hS⟩ ↦ hS ▸ S.2
    have h𝒢fin : 𝒢.Finite := s.finite_toSet.image _
    have hEq : ⋂ S ∈ s, S.1 = ⋂₀ 𝒢 := by
      simp [𝒢, sInter_image]
    rw [hEq]
    exact hne 𝒢 h𝒢sub h𝒢fin
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfin_ne
  rw [hiInter] at hx
  exact hx

/-- Finite-intersection-property form of Alexander's closed-subbasis theorem. -/
theorem compactSpace_iff_closedSubbasis_fip {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮) :
    CompactSpace X ↔
      ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 →
        (∀ 𝒢 ⊆ ℱ, 𝒢.Finite → (⋂₀ 𝒢).Nonempty) → (⋂₀ ℱ).Nonempty := by
  rw [compactSpace_iff_closedSubbasis ht]
  simp only [nonempty_iff_ne_empty]
  constructor
  · intro h ℱ hℱ hfin
    by_contra hEmp
    obtain ⟨𝒢, h𝒢sub, h𝒢fin, h𝒢emp⟩ := h ℱ hℱ hEmp
    exact hfin 𝒢 h𝒢sub h𝒢fin h𝒢emp
  · intro h ℱ hℱ hEmp
    by_contra! hNo
    exact (h ℱ hℱ fun 𝒢 h𝒢sub h𝒢fin ↦ (hNo 𝒢 h𝒢sub h𝒢fin).ne_empty) hEmp

/-- Closed-subbasis quasi-sobriety criterion: `X` is `QuasiSober` provided every irreducible
intersection of members of `𝒮` admits a generic point. -/
theorem quasiSober_of_closedSubbasis {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮)
    (h : ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → IsIrreducible (⋂₀ ℱ) →
      ∃ x : X, IsGenericPoint x (⋂₀ ℱ)) :
    QuasiSober X where
  sober hC_irr hC_closed := by
    rw [hC_irr.eq_sInter_of_closedSubbasis (closedSubbasisTopology_def 𝒮 ▸ ht) hC_closed]
    exact h {S ∈ 𝒮 | _ ⊆ S} (fun _ hS ↦ hS.1)
      ((hC_irr.eq_sInter_of_closedSubbasis (closedSubbasisTopology_def 𝒮 ▸ ht) hC_closed) ▸
        hC_irr)

/-- Equivalence characterizing `QuasiSober` via irreducible intersections of subfamilies of a
closed subbasis `𝒮`. -/
theorem quasiSober_iff_of_closedSubbasis {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮) :
    QuasiSober X ↔
      ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → IsIrreducible (⋂₀ ℱ) →
        ∃ x : X, IsGenericPoint x (⋂₀ ℱ) :=
  ⟨fun hqs _ hℱ hirr ↦ hqs.sober hirr (isClosed_sInter_of_closedSubbasis ht hℱ),
    quasiSober_of_closedSubbasis ht⟩

/-- When `𝒮` is closed under nonempty irreducible intersections, `X` is `QuasiSober` if and only
if every nonempty irreducible member of `𝒮` admits a generic point. -/
theorem quasiSober_iff_of_closedSubbasis_sInter {X : Type*} [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮)
    (hsInter : ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → (⋂₀ ℱ).Nonempty →
      IsIrreducible (⋂₀ ℱ) → ⋂₀ ℱ ∈ 𝒮) :
    QuasiSober X ↔ ∀ S ∈ 𝒮, S.Nonempty → IsIrreducible S → ∃ x : X, IsGenericPoint x S := by
  refine ⟨fun hqs S hS _ hSirr ↦ hqs.sober hSirr (isClosed_of_mem_closedSubbasis ht hS), ?_⟩
  intro hS_gen
  refine quasiSober_of_closedSubbasis ht fun ℱ hℱ hirr ↦ ?_
  exact hS_gen (⋂₀ ℱ) (hsInter ℱ hℱ hirr.nonempty hirr) hirr.nonempty hirr

end CompactnessAndSobriety

/-! ### Strong Disconnectedness and Compact Closed-Basis Partitions -/

section Disconnectedness

/-- A set family `𝒮` strongly disconnects `X` if `𝒮` contains two nonempty disjoint sets `A` and
`B` covering `Set.univ`. -/
def StronglyDisconnectedBy {X : Type*} (𝒮 : Set (Set X)) : Prop :=
  ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B

/-- Unfolding equation for `PaperLib.TopologicalSpace.StronglyDisconnectedBy`. -/
theorem stronglyDisconnectedBy_def {X : Type*} (𝒮 : Set (Set X)) :
    StronglyDisconnectedBy 𝒮 =
      ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B := by
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.StronglyDisconnectedBy`. -/
@[grind =]
theorem stronglyDisconnectedBy_iff {X : Type*} {𝒮 : Set (Set X)} :
    StronglyDisconnectedBy 𝒮 ↔
      ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B :=
  Iff.rfl

/-- The empty family cannot strongly disconnect any type. -/
theorem not_stronglyDisconnectedBy_empty (X : Type*) :
    ¬ StronglyDisconnectedBy (∅ : Set (Set X)) := by
  rintro ⟨_, hA, -⟩
  exact hA

/-- Strong disconnectedness is monotone with respect to inclusion of set families. -/
theorem stronglyDisconnectedBy_mono {X : Type*} {𝒮₁ 𝒮₂ : Set (Set X)} (h : 𝒮₁ ⊆ 𝒮₂)
    (hs : StronglyDisconnectedBy 𝒮₁) : StronglyDisconnectedBy 𝒮₂ := by
  obtain ⟨A, hA, B, hB, hAne, hBne, hcov, hdisj⟩ := hs
  exact ⟨A, h hA, B, h hB, hAne, hBne, hcov, hdisj⟩

/-- If a family `𝒮` of closed subsets strongly disconnects `X`, then `X` is not preconnected. -/
theorem not_preconnectedSpace_of_stronglyDisconnectedBy {X : Type*} [TopologicalSpace X]
    {𝒮 : Set (Set X)} (hclosed : ∀ S ∈ 𝒮, IsClosed S) (hs : StronglyDisconnectedBy 𝒮) :
    ¬ PreconnectedSpace X := by
  intro hpre
  obtain ⟨A, hA, B, hB, hAne, hBne, hcov, hdisj⟩ := hs
  have hAcl : IsClosed A := hclosed A hA
  have hBcl : IsClosed B := hclosed B hB
  have hAopen : IsOpen A := by
    have hEq : A = Bᶜ := Subset.antisymm hdisj.subset_compl_right fun x hx ↦
      (eq_univ_iff_forall.mp hcov x).resolve_right hx
    rw [hEq]
    exact hBcl.isOpen_compl
  have hAclopen : IsClopen A := ⟨hAcl, hAopen⟩
  rcases isClopen_iff.mp hAclopen with rfl | rfl
  · exact hAne.ne_empty rfl
  · obtain ⟨y, hy⟩ := hBne
    exact Set.disjoint_left.mp hdisj (mem_univ y) hy

/-- Closed-subbasis specialization of `not_preconnectedSpace_of_stronglyDisconnectedBy`. -/
theorem not_preconnectedSpace_of_stronglyDisconnectedBy_of_closedSubbasis {X : Type*}
    [TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮)
    (hs : StronglyDisconnectedBy 𝒮) : ¬ PreconnectedSpace X :=
  not_preconnectedSpace_of_stronglyDisconnectedBy
    (fun _ hS ↦ isClosed_of_mem_closedSubbasis ht hS) hs

/-- If a family `𝒮` of closed subsets strongly disconnects `X`, then `X` is not connected. -/
theorem not_connectedSpace_of_stronglyDisconnectedBy {X : Type*} [TopologicalSpace X]
    {𝒮 : Set (Set X)} (hclosed : ∀ S ∈ 𝒮, IsClosed S) (hs : StronglyDisconnectedBy 𝒮) :
    ¬ ConnectedSpace X :=
  fun hc ↦ not_preconnectedSpace_of_stronglyDisconnectedBy hclosed hs hc.toPreconnectedSpace

private lemma sInter_mem_of_finite_nonempty_inter {X : Type*} {ℬ : Set (Set X)}
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) {𝒢 : Set (Set X)}
    (h𝒢sub : 𝒢 ⊆ ℬ) (h𝒢fin : 𝒢.Finite) (h𝒢ne : 𝒢.Nonempty) : ⋂₀ 𝒢 ∈ ℬ := by
  lift 𝒢 to Finset (Set X) using h𝒢fin
  rw [Finset.coe_nonempty] at h𝒢ne
  induction h𝒢ne using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.coe_singleton, sInter_singleton]
    exact h𝒢sub (Finset.mem_singleton_self a)
  | cons a s ha hsne ih =>
    rw [Finset.coe_cons, sInter_insert]
    exact hinter a (h𝒢sub (Finset.mem_cons_self a s)) (⋂₀ (s : Set (Set X)))
      (ih (fun _ hb ↦ h𝒢sub (Finset.mem_cons_of_mem hb)))

/-- **Compact Closed-Basis Disconnectedness Equivalence**: in a compact space `X`, if `ℬ` is a
closed basis (`hclosed`, `hbasis`) closed under binary intersections (`hinter`), then `X` fails to
be preconnected if and only if `ℬ` strongly disconnects `X`. -/
theorem not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {ℬ : Set (Set X)}
    (hclosed : ∀ B ∈ ℬ, IsClosed B)
    (hbasis : ∀ C : Set X, IsClosed C → C = ⋂₀ {B ∈ ℬ | C ⊆ B})
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) :
    ¬ PreconnectedSpace X ↔ StronglyDisconnectedBy ℬ := by
  refine ⟨fun hnp ↦ ?_, not_preconnectedSpace_of_stronglyDisconnectedBy hclosed⟩
  rw [preconnectedSpace_iff_clopen] at hnp
  push Not at hnp
  obtain ⟨U₁, hU₁clopen, hU₁ne, hU₁nu⟩ := hnp
  let U₂ : Set X := U₁ᶜ
  have hU₁cl : IsClosed U₁ := hU₁clopen.isClosed
  have hU₂cl : IsClosed U₂ := hU₁clopen.isOpen.isClosed_compl
  have hU₂ne : U₂.Nonempty := nonempty_iff_ne_empty.mpr (compl_empty_iff.not.mpr hU₁nu)
  let ℱ₁ : Set (Set X) := {B ∈ ℬ | U₁ ⊆ B}
  let ℱ₂ : Set (Set X) := {B ∈ ℬ | U₂ ⊆ B}
  have hU₁eq : U₁ = ⋂₀ ℱ₁ := hbasis U₁ hU₁cl
  have hU₂eq : U₂ = ⋂₀ ℱ₂ := hbasis U₂ hU₂cl
  have hℱ₁ne : ℱ₁.Nonempty := by
    by_contra! hEmp
    rw [hEmp, sInter_empty] at hU₁eq
    exact hU₁nu hU₁eq
  have hℱ₂ne : ℱ₂.Nonempty := by
    by_contra! hEmp
    rw [hEmp, sInter_empty] at hU₂eq
    exact hU₁ne.ne_empty (compl_univ_iff.mp hU₂eq)
  have hInter_emp : ⋂₀ (ℱ₁ ∪ ℱ₂) = ∅ := by
    rw [sInter_union, ← hU₁eq, ← hU₂eq, inter_compl_self]
  have hclosed_union : ∀ B : ↥(ℱ₁ ∪ ℱ₂), IsClosed B.1 := fun B ↦
    B.2.elim (fun hB ↦ hclosed B.1 hB.1) (fun hB ↦ hclosed B.1 hB.1)
  have hiInter_emp : ⋂ B : ↥(ℱ₁ ∪ ℱ₂), B.1 = ∅ := by rwa [← sInter_eq_iInter]
  obtain ⟨s, hs_emp⟩ : ∃ s : Finset ↥(ℱ₁ ∪ ℱ₂), ⋂ B ∈ s, B.1 = ∅ := by
    by_contra! hne
    obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed_union hne
    exact notMem_empty x (hiInter_emp ▸ hx)
  classical
  let 𝒢 : Set (Set X) := Subtype.val '' (s : Set ↥(ℱ₁ ∪ ℱ₂))
  have h𝒢sub : 𝒢 ⊆ ℱ₁ ∪ ℱ₂ := fun _ ⟨B, _, hB⟩ ↦ hB ▸ B.2
  have h𝒢fin : 𝒢.Finite := s.finite_toSet.image _
  have h𝒢emp : ⋂₀ 𝒢 = ∅ := by simpa [𝒢, sInter_image] using hs_emp
  obtain ⟨B₁₀, hB₁₀⟩ := hℱ₁ne
  obtain ⟨B₂₀, hB₂₀⟩ := hℱ₂ne
  let 𝒢₁ : Set (Set X) := insert B₁₀ (𝒢 ∩ ℱ₁)
  let 𝒢₂ : Set (Set X) := insert B₂₀ (𝒢 ∩ ℱ₂)
  have h𝒢₁sub_ℱ₁ : 𝒢₁ ⊆ ℱ₁ := insert_subset hB₁₀ inter_subset_right
  have h𝒢₂sub_ℱ₂ : 𝒢₂ ⊆ ℱ₂ := insert_subset hB₂₀ inter_subset_right
  have h𝒢₁sub_ℬ : 𝒢₁ ⊆ ℬ := h𝒢₁sub_ℱ₁.trans fun _ h ↦ h.1
  have h𝒢₂sub_ℬ : 𝒢₂ ⊆ ℬ := h𝒢₂sub_ℱ₂.trans fun _ h ↦ h.1
  have h𝒢₁fin : 𝒢₁.Finite := (h𝒢fin.inter_of_left ℱ₁).insert B₁₀
  have h𝒢₂fin : 𝒢₂.Finite := (h𝒢fin.inter_of_left ℱ₂).insert B₂₀
  let A : Set X := ⋂₀ 𝒢₁
  let B : Set X := ⋂₀ 𝒢₂
  have hAℬ : A ∈ ℬ :=
    sInter_mem_of_finite_nonempty_inter hinter h𝒢₁sub_ℬ h𝒢₁fin (insert_nonempty _ _)
  have hBℬ : B ∈ ℬ :=
    sInter_mem_of_finite_nonempty_inter hinter h𝒢₂sub_ℬ h𝒢₂fin (insert_nonempty _ _)
  have hU₁A : U₁ ⊆ A := subset_sInter fun C hC ↦ (h𝒢₁sub_ℱ₁ hC).2
  have hU₂B : U₂ ⊆ B := subset_sInter fun C hC ↦ (h𝒢₂sub_ℱ₂ hC).2
  have hAne : A.Nonempty := hU₁ne.mono hU₁A
  have hBne : B.Nonempty := hU₂ne.mono hU₂B
  have hcov : A ∪ B = Set.univ :=
    eq_univ_of_univ_subset
      ((union_compl_self U₁).symm.trans_subset (union_subset_union hU₁A hU₂B))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_iff_inter_eq_empty]
    refine Subset.antisymm ?_ (empty_subset _)
    calc
      A ∩ B ⊆ ⋂₀ (𝒢 ∩ ℱ₁) ∩ ⋂₀ (𝒢 ∩ ℱ₂) :=
        inter_subset_inter (sInter_subset_sInter (subset_insert _ _))
          (sInter_subset_sInter (subset_insert _ _))
      _ = ⋂₀ ((𝒢 ∩ ℱ₁) ∪ (𝒢 ∩ ℱ₂)) := (sInter_union _ _).symm
      _ = ⋂₀ 𝒢 := by rw [← inter_union_distrib_left, inter_eq_left.mpr h𝒢sub]
      _ = ∅ := h𝒢emp
  exact ⟨A, hAℬ, B, hBℬ, hAne, hBne, hcov, hdisj⟩

/-- Nonempty `ConnectedSpace` version of
`not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis`. -/
theorem not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis {X : Type*}
    [TopologicalSpace X] [Nonempty X] [CompactSpace X] {ℬ : Set (Set X)}
    (hclosed : ∀ B ∈ ℬ, IsClosed B)
    (hbasis : ∀ C : Set X, IsClosed C → C = ⋂₀ {B ∈ ℬ | C ⊆ B})
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) :
    ¬ ConnectedSpace X ↔ StronglyDisconnectedBy ℬ := by
  rw [connectedSpace_iff, not_and_or,
    not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis hclosed hbasis hinter]
  simp

/-- Closed-subbasis corollary of
`not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis` applied to
`closedBasisOfSubbasis 𝒮`. -/
theorem not_preconnectedSpace_iff_stronglyDisconnectedBy_closedBasisOfSubbasis {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮)
    (hinter : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∩ S₂ ∈ closedBasisOfSubbasis 𝒮) :
    ¬ PreconnectedSpace X ↔ StronglyDisconnectedBy (closedBasisOfSubbasis 𝒮) :=
  not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis
    (fun _ hW ↦ isClosed_of_mem_closedBasisOfSubbasis ht hW)
    (fun _ hC ↦ isClosed_eq_sInter_closedBasisOfSubbasis ht hC)
    fun _ h₁ _ h₂ ↦ inter_mem_closedBasisOfSubbasis hinter h₁ h₂

/-- Nonempty `ConnectedSpace` specialization for `closedBasisOfSubbasis 𝒮`. -/
theorem not_connectedSpace_iff_stronglyDisconnectedBy_closedBasisOfSubbasis {X : Type*}
    [TopologicalSpace X] [Nonempty X] [CompactSpace X] {𝒮 : Set (Set X)}
    (ht : ‹TopologicalSpace X› = closedSubbasisTopology 𝒮)
    (hinter : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ∩ S₂ ∈ closedBasisOfSubbasis 𝒮) :
    ¬ ConnectedSpace X ↔ StronglyDisconnectedBy (closedBasisOfSubbasis 𝒮) :=
  not_connectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis
    (fun _ hW ↦ isClosed_of_mem_closedBasisOfSubbasis ht hW)
    (fun _ hC ↦ isClosed_eq_sInter_closedBasisOfSubbasis ht hC)
    fun _ h₁ _ h₂ ↦ inter_mem_closedBasisOfSubbasis hinter h₁ h₂

end Disconnectedness

/-! ### Compactness, Sobriety, Connectedness, and Sharpness Witnesses -/

section Witnesses

/-- `discreteFin2ClosedSubbasis` strongly disconnects `Fin 2`. -/
theorem stronglyDisconnectedBy_discreteFin2ClosedSubbasis :
    StronglyDisconnectedBy discreteFin2ClosedSubbasis := by
  refine ⟨{0}, mem_discreteFin2ClosedSubbasis_iff.mpr (Or.inl rfl),
    {1}, mem_discreteFin2ClosedSubbasis_iff.mpr (Or.inr rfl),
    singleton_nonempty 0, singleton_nonempty 1, ?_, ?_⟩
  · ext x
    fin_cases x <;> simp
  · rw [Set.disjoint_singleton]
    decide

/-- Discrete `Fin 2` (`WithTopology (Fin 2) ⊥`) is not connected, witnessed via
`StronglyDisconnectedBy`. -/
theorem not_connectedSpace_fin2_discrete : ¬ ConnectedSpace (WithTopology (Fin 2) ⊥) := by
  let S₀ : Set (WithTopology (Fin 2) ⊥) := {WithTopology.toTopology _ 0}
  let S₁ : Set (WithTopology (Fin 2) ⊥) := {WithTopology.toTopology _ 1}
  refine not_connectedSpace_of_stronglyDisconnectedBy (𝒮 := {S₀, S₁}) ?_ ?_
  · rintro S (rfl | rfl) <;> exact isClosed_discrete _
  · refine ⟨S₀, Or.inl rfl, S₁, Or.inr rfl, singleton_nonempty _, singleton_nonempty _, ?_, ?_⟩
    · ext x
      obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective ⊥ x
      fin_cases i <;> simp [S₀, S₁]
    · rw [Set.disjoint_singleton]
      exact (WithTopology.toTopology_injective _).ne (by decide)

/-- Indiscrete `Fin 2` (`WithTopology (Fin 2) ⊤`) is compact. -/
theorem compactSpace_withTopology_top_fin2 : CompactSpace (WithTopology (Fin 2) ⊤) := by
  have ht : (inferInstance : TopologicalSpace (WithTopology (Fin 2) ⊤)) =
      closedSubbasisTopology (∅ : Set (Set (WithTopology (Fin 2) ⊤))) := by
    rw [IndiscreteTopology.eq_top (WithTopology (Fin 2) ⊤), closedSubbasisTopology_empty]
  refine compactSpace_of_closedSubbasis ht fun ℱ hℱ hEmp ↦ ?_
  rw [subset_empty_iff.mp hℱ, sInter_empty] at hEmp
  exact False.elim ((univ_nonempty : (Set.univ : Set (WithTopology (Fin 2) ⊤)).Nonempty).ne_empty
    hEmp)

/-- Indiscrete `Fin 2` (`WithTopology (Fin 2) ⊤`) is connected. -/
theorem connectedSpace_withTopology_top_fin2 : ConnectedSpace (WithTopology (Fin 2) ⊤) :=
  connectedSpace_iff_clopen.mpr
    ⟨⟨WithTopology.toTopology ⊤ 0⟩, fun s hs ↦ (IndiscreteTopology.isOpen_iff s).mp hs.isOpen⟩

/-- Indiscrete `Fin 2` (`WithTopology (Fin 2) ⊤`) is quasi-sober via
`quasiSober_of_closedSubbasis`. -/
theorem quasiSober_withTopology_top_fin2 : QuasiSober (WithTopology (Fin 2) ⊤) := by
  have ht : (inferInstance : TopologicalSpace (WithTopology (Fin 2) ⊤)) =
      closedSubbasisTopology (∅ : Set (Set (WithTopology (Fin 2) ⊤))) := by
    rw [IndiscreteTopology.eq_top (WithTopology (Fin 2) ⊤), closedSubbasisTopology_empty]
  refine quasiSober_of_closedSubbasis ht fun ℱ hℱ _ ↦ ?_
  rw [subset_empty_iff.mp hℱ, sInter_empty]
  refine ⟨WithTopology.toTopology ⊤ 0, ?_⟩
  rw [isGenericPoint_def, closure_singleton_eq_sInter_of_closedSubbasis ht]
  simp

/-- `CofiniteTopology X` is `CompactSpace` via Alexander's closed-subbasis theorem
`compactSpace_of_closedSubbasis`. -/
theorem compactSpace_cofiniteTopology_of_closedSubbasis (X : Type*) :
    CompactSpace (CofiniteTopology X) := by
  refine compactSpace_of_closedSubbasis (cofiniteTopology_eq_closedSubbasisTopology X) ?_
  intro ℱ hℱ hEmp
  by_cases hℱne : ℱ.Nonempty
  · obtain ⟨S₁, hS₁⟩ := hℱne
    obtain ⟨x, rfl⟩ := mem_cofiniteSingletons_iff.mp (hℱ hS₁)
    have hx_not : x ∉ ⋂₀ ℱ := hEmp ▸ notMem_empty x
    simp only [mem_sInter, not_forall] at hx_not
    obtain ⟨S₂, hS₂, hxS₂⟩ := hx_not
    obtain ⟨y, rfl⟩ := mem_cofiniteSingletons_iff.mp (hℱ hS₂)
    refine ⟨{{x}, {y}}, ?_, (finite_singleton {y}).insert {x}, ?_⟩
    · exact insert_subset hS₁ (singleton_subset_iff.mpr hS₂)
    · ext z
      simp only [mem_sInter, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
        notMem_empty, iff_false, not_and]
      rintro rfl hz
      exact hxS₂ hz
  · have hℱemp : ℱ = ∅ := not_nonempty_iff_eq_empty.mp hℱne
    rw [hℱemp, sInter_empty] at hEmp
    exact ⟨∅, empty_subset ℱ, finite_empty, by simp [hEmp]⟩

/-- `CofiniteTopology ℕ` is an irreducible space. -/
theorem irreducibleSpace_cofiniteTopology_nat : IrreducibleSpace (CofiniteTopology ℕ) :=
  inferInstance

/-- `CofiniteTopology ℕ` is a connected space. -/
theorem connectedSpace_cofiniteTopology_nat : ConnectedSpace (CofiniteTopology ℕ) :=
  inferInstance

/-- `CofiniteTopology ℕ` is not quasi-sober, witnessing that a compact connected $T_1$ space need
not be sober (and that intersection closure in `quasiSober_iff_of_closedSubbasis_sInter` cannot be
omitted). -/
theorem not_quasiSober_cofiniteTopology_nat : ¬ QuasiSober (CofiniteTopology ℕ) := fun hqs ↦ by
  obtain ⟨x, hx⟩ := hqs.sober (IrreducibleSpace.isIrreducible_univ _) isClosed_univ
  rw [isGenericPoint_def, closure_singleton_eq_sInter_of_closedSubbasis
    (cofiniteTopology_eq_closedSubbasisTopology ℕ)] at hx
  obtain ⟨y, hy⟩ := exists_ne x
  have hy_mem : y ∈ ⋂₀ {S ∈ cofiniteSingletons ℕ | x ∈ S} := hx.symm ▸ trivial
  exact hy (hy_mem {x} ⟨mem_cofiniteSingletons_iff.mpr ⟨x, rfl⟩, rfl⟩)

/-- Sierpiński `Fin 2` is `QuasiSober`, proved via `quasiSober_of_closedSubbasis`. -/
theorem quasiSober_sierpinskiFin2 : QuasiSober (WithTopology (Fin 2) sierpinskiFin2Topology) := by
  refine quasiSober_of_closedSubbasis topology_withTopology_sierpinskiFin2 fun ℱ hℱ _ ↦ ?_
  rw [subset_singleton_iff_eq] at hℱ
  rcases hℱ with rfl | rfl
  · refine ⟨WithTopology.toTopology _ 0, ?_⟩
    rw [isGenericPoint_def, closure_singleton_eq_sInter_of_closedSubbasis
      topology_withTopology_sierpinskiFin2]
    ext x
    simp only [sInter_empty, mem_univ, mem_sInter, mem_ofPred_eq, mem_singleton_iff,
      and_imp, forall_eq, iff_true]
    intro h0
    simp at h0
  · refine ⟨WithTopology.toTopology _ 1, ?_⟩
    rw [isGenericPoint_def, closure_singleton_eq_sInter_of_closedSubbasis
      topology_withTopology_sierpinskiFin2]
    ext x
    simp

/-- Sierpiński `Fin 2` is compact. -/
theorem compactSpace_sierpinskiFin2 : CompactSpace (WithTopology (Fin 2) sierpinskiFin2Topology) :=
  inferInstance

/-- Sierpiński `Fin 2` is connected. -/
theorem connectedSpace_sierpinskiFin2 :
    ConnectedSpace (WithTopology (Fin 2) sierpinskiFin2Topology) := by
  have hcl0 : closure ({WithTopology.toTopology sierpinskiFin2Topology 0} :
      Set (WithTopology (Fin 2) sierpinskiFin2Topology)) = Set.univ := by
    rw [closure_singleton_eq_sInter_of_closedSubbasis topology_withTopology_sierpinskiFin2]
    ext x
    simp only [mem_sInter, mem_ofPred_eq, mem_singleton_iff, and_imp, forall_eq, mem_univ,
      iff_true]
    intro h0mem
    simp at h0mem
  have hPre : PreconnectedSpace (WithTopology (Fin 2) sierpinskiFin2Topology) := by
    rw [preconnectedSpace_iff_univ, ← hcl0]
    exact isIrreducible_singleton.isConnected.isPreconnected.closure
  exact ⟨⟨WithTopology.toTopology _ 0⟩⟩

/-- Sharpness witness for `not_preconnectedSpace_iff_stronglyDisconnectedBy_of_compact_closedBasis`:
on discrete `Fin 3`, the closed subbasis `𝒮 = { {0, 1}, {0, 2}, {1, 2} }` generates the discrete
topology, which is compact and disconnected, yet `closedBasisOfSubbasis 𝒮` is not closed under
binary intersections and does not strongly disconnect `Fin 3`. -/
theorem exists_compact_not_preconnected_not_stronglyDisconnectedBy :
    ∃ (X : Type) (t : TopologicalSpace X) (𝒮 : Set (Set X)),
      t = closedSubbasisTopology 𝒮 ∧
      @CompactSpace X t ∧
      ¬ @PreconnectedSpace X t ∧
      ¬ StronglyDisconnectedBy (closedBasisOfSubbasis 𝒮) := by
  let S₀₁ : Set (Fin 3) := {0, 1}
  let S₀₂ : Set (Fin 3) := {0, 2}
  let S₁₂ : Set (Fin 3) := {1, 2}
  let 𝒮 : Set (Set (Fin 3)) := {S₀₁, S₀₂, S₁₂}
  have ht : (⊥ : TopologicalSpace (Fin 3)) = closedSubbasisTopology 𝒮 := by
    refine (eq_bot_iff.mpr (TopologicalSpace.le_def.mpr fun U _ ↦ ?_)).symm
    rw [← Set.biUnion_of_singleton U]
    refine @isOpen_biUnion _ _ (closedSubbasisTopology 𝒮) _ _ fun x _ ↦ ?_
    fin_cases x
    · have h0 : ({0} : Set (Fin 3)) = S₁₂ᶜ := by ext z; fin_cases z <;> simp [S₁₂]
      change IsOpen[closedSubbasisTopology 𝒮] ({0} : Set (Fin 3))
      rw [h0]
      exact @isOpen_compl_of_mem_closedSubbasis _ (closedSubbasisTopology 𝒮) _ rfl _
        (Or.inr (Or.inr rfl))
    · have h1 : ({1} : Set (Fin 3)) = S₀₂ᶜ := by ext z; fin_cases z <;> simp [S₀₂]
      change IsOpen[closedSubbasisTopology 𝒮] ({1} : Set (Fin 3))
      rw [h1]
      exact @isOpen_compl_of_mem_closedSubbasis _ (closedSubbasisTopology 𝒮) _ rfl _
        (Or.inr (Or.inl rfl))
    · have h2 : ({2} : Set (Fin 3)) = S₀₁ᶜ := by ext z; fin_cases z <;> simp [S₀₁]
      change IsOpen[closedSubbasisTopology 𝒮] ({2} : Set (Fin 3))
      rw [h2]
      exact @isOpen_compl_of_mem_closedSubbasis _ (closedSubbasisTopology 𝒮) _ rfl _ (Or.inl rfl)
  refine ⟨Fin 3, ⊥, 𝒮, ht, ?_, ?_, ?_⟩
  · let _ : TopologicalSpace (Fin 3) := ⊥
    exact Finite.compactSpace
  · intro hpre
    let _ : TopologicalSpace (Fin 3) := ⊥
    have hcl : IsClopen ({(0 : Fin 3)} : Set (Fin 3)) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    rcases (preconnectedSpace_iff_clopen.mp hpre) {0} hcl with h | h
    · exact (singleton_nonempty (0 : Fin 3)).ne_empty h
    · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h.symm ▸ mem_univ 1
      simp at h1
  · rintro ⟨A, hA, B, hB, hAne, hBne, -, hdisj⟩
    have htwo : ∀ W ∈ closedBasisOfSubbasis 𝒮, W.Nonempty →
        (0 ∈ W ∧ 1 ∈ W) ∨ (0 ∈ W ∧ 2 ∈ W) ∨ (1 ∈ W ∧ 2 ∈ W) := by
      intro W hW ⟨x, hxW⟩
      obtain ⟨ℱ, hℱsub, -, rfl⟩ := mem_closedBasisOfSubbasis_iff.mp hW
      rcases hxW with ⟨S, hSℱ, hxS⟩
      rcases hℱsub hSℱ with rfl | rfl | rfl
      · exact Or.inl ⟨subset_sUnion_of_mem hSℱ (by simp [S₀₁]),
          subset_sUnion_of_mem hSℱ (by simp [S₀₁])⟩
      · exact Or.inr (Or.inl ⟨subset_sUnion_of_mem hSℱ (by simp [S₀₂]),
          subset_sUnion_of_mem hSℱ (by simp [S₀₂])⟩)
      · exact Or.inr (Or.inr ⟨subset_sUnion_of_mem hSℱ (by simp [S₁₂]),
          subset_sUnion_of_mem hSℱ (by simp [S₁₂])⟩)
    have hdisj' := Set.disjoint_left.mp hdisj
    rcases htwo A hA hAne with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases htwo B hB hBne with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      first
      | exact hdisj' (a := 0) (by assumption) (by assumption)
      | exact hdisj' (a := 1) (by assumption) (by assumption)
      | exact hdisj' (a := 2) (by assumption) (by assumption)

end Witnesses

end PaperLib.TopologicalSpace

end
