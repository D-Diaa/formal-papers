module

public import PaperLib.Topology.SurfaceMappingClass.PantsSubsurface

import PaperLib.Topology.SurfaceMappingClass.PantsSurgery

/-!
# Hatcher–Thurston Pants Graph Connectivity for Closed Hyperbolic Surfaces

Uses the subsurface expansion theorems (`PantsSubsurface`) and geodesic intersection surgery
(`PantsSurgery`) to prove full Hatcher–Thurston connectivity of
`pantsGraph (HyperbolicSurface g hg)` for every closed hyperbolic surface of genus `g ≥ 2`:

1. **Codimension-1 pants connectivity (`connected_pantsGraph_of_card_sdiff_eq_one`)**: if
   `insert α F` is a pants decomposition and `insert β F` is a disjoint curve system (`α, β ∉ F`),
   strong induction on `|geodesicSet α ∩ geodesicSet β|` proves `insert β F` is also a pants
   decomposition reachable from `insert α F` in `pantsGraph (HyperbolicSurface g hg)`.
2. **Relative curve-graph connectivity (`relCurve_reachable`)**: when `F` has codimension at least
   `2` inside some pants decomposition, any two curves outside and disjoint from `F` are connected
   by a finite sequence of disjoint curves outside and disjoint from `F`.
3. **Hyperbolic pants graph connectivity (`connected_pantsGraph_hyperbolicSurface`)**: induction on
   `1 + 2 * (4 * g) ^ 2 - F.card` shows any two pants decompositions containing `F` are reachable,
   and specializes to `F = ∅`.

## Main declarations

- `TopologicalSpace.connected_pantsGraph_of_card_sdiff_eq_one`
- `TopologicalSpace.connected_pantsGraph_hyperbolicSurface`
-/

@[expose] public section

noncomputable section

open Set

namespace TopologicalSpace

section HyperbolicPantsConnectivity

private lemma not_mem_of_disjoint_geodesicSet_inter_pos {g : ℕ} (hg : 2 ≤ g)
    {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    {α γ : EssentialCurveClass (HyperbolicSurface g hg)}
    (hF : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg α))
    (hpos : 1 ≤ (geodesicSet hg γ ∩ geodesicSet hg α).ncard) :
    γ ∉ F := by
  intro hγF
  have hdisj := hF γ hγF
  rw [Set.disjoint_iff_inter_eq_empty] at hdisj
  rw [hdisj, Set.ncard_empty] at hpos
  omega

private lemma isDisjointCurveSystem_insert_iff {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hF : IsDisjointCurveSystem F) {α : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : α ∉ F) :
    IsDisjointCurveSystem (insert α F) ↔
      ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E) := by
  rw [isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet]
  have hFpair := (isDisjointCurveSystem_iff_pairwise_disjoint_geodesicSet hg F).mp hF
  constructor
  · intro hall E hEF
    exact hall α (Finset.mem_insert_self α F) E (Finset.mem_insert_of_mem hEF)
      (fun h ↦ hαF (h ▸ hEF))
  · intro hα u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | huF
    · rcases Finset.mem_insert.mp hv with rfl | hvF
      · exact absurd rfl huv
      · exact hα v hvF
    · rcases Finset.mem_insert.mp hv with rfl | hvF
      · exact (hα u huF).symm
      · exact hFpair u huF v hvF huv

/-- **Codimension-1 pants connectivity**: if `insert α F` is a pants decomposition on
`HyperbolicSurface g hg` (`α ∉ F`) and `β ∉ F` completes `F` to a disjoint curve system
`insert β F`, then `insert β F` is also a pants decomposition and is reachable from `insert α F`
in `pantsGraph (HyperbolicSurface g hg)`. -/
theorem connected_pantsGraph_of_card_sdiff_eq_one {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : α ∉ F) (hβF : β ∉ F)
    (hPα : IsPantsDecomposition (insert α F))
    (hDβ : IsDisjointCurveSystem (insert β F)) :
    ∃ hPβ : IsPantsDecomposition (insert β F),
      (pantsGraph (HyperbolicSurface g hg)).Reachable ⟨insert α F, hPα⟩ ⟨insert β F, hPβ⟩ := by
  suffices h : ∀ n : ℕ, ∀ (α β : EssentialCurveClass (HyperbolicSurface g hg)),
      α ∉ F → β ∉ F →
      ∀ hPα : IsPantsDecomposition (insert α F), IsDisjointCurveSystem (insert β F) →
      (geodesicSet hg α ∩ geodesicSet hg β).ncard ≤ n →
      ∃ hPβ : IsPantsDecomposition (insert β F),
        (pantsGraph (HyperbolicSurface g hg)).Reachable ⟨insert α F, hPα⟩ ⟨insert β F, hPβ⟩ from
    h (geodesicSet hg α ∩ geodesicSet hg β).ncard α β hαF hβF hPα hDβ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β hαF hβF hPα hDβ hle
    by_cases hEq : α = β
    · subst hEq
      exact ⟨hPα, SimpleGraph.Reachable.refl _⟩
    have hF_disj : IsDisjointCurveSystem F := hPα.1.subset (Finset.subset_insert α F)
    have hFA : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg α) := fun E hEF ↦
      ((isDisjointCurveSystem_insert_iff hg hF_disj hαF).mp hPα.1 E hEF).symm
    have hFB : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg β) := fun E hEF ↦
      ((isDisjointCurveSystem_insert_iff hg hF_disj hβF).mp hDβ E hEF).symm
    set k := (geodesicSet hg α ∩ geodesicSet hg β).ncard
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      have hAB_disj : Disjoint (geodesicSet hg β) (geodesicSet hg α) :=
        ((ncard_inter_geodesicSet_eq_zero_iff_disjoint hg hEq).mp hk0).symm
      have hβ_not : β ∉ insert α F := fun h ↦ by
        rcases Finset.mem_insert.mp h with rfl | hmem
        · exact hEq rfl
        · exact hβF hmem
      obtain ⟨γ, hγmem, hnd⟩ := (isPantsDecomposition_iff_forall_not_disjoint hg hPα.1).mp hPα
        β hβ_not
      rcases Finset.mem_insert.mp hγmem with rfl | hγF
      · exact hnd hAB_disj
      · exact hnd (hFB γ hγF).symm
    by_cases hk1 : k = 1
    · -- Elementary S-move case: `|A ∩ B| = 1`.
      have hcardBA : (geodesicSet hg β ∩ geodesicSet hg α).ncard = 1 := by
        rwa [Set.inter_comm]
      obtain ⟨θ, hθB, hθA, hθF, hsub_BA⟩ :=
        exists_subsurface_inter_eq_one hg (Ne.symm hEq) hcardBA hFB hFA
      have hθ_memF : θ ∈ F := by
        by_contra hθ_notF
        have hθ_neα : θ ≠ α := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg α).1.nonempty
          exact Set.disjoint_left.mp hθA (h ▸ hx) hx
        have hθ_not : θ ∉ insert α F := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hm
          · exact hθ_neα rfl
          · exact hθ_notF hm
        obtain ⟨E, hEmem, hnd⟩ := (isPantsDecomposition_iff_forall_not_disjoint hg hPα.1).mp hPα
          θ hθ_not
        rcases Finset.mem_insert.mp hEmem with rfl | hEF
        · exact hnd hθA
        · exact hnd ((hθF E hEF).resolve_left fun h ↦ hθ_notF (h ▸ hEF))
      have hPβ : IsPantsDecomposition (insert β F) := by
        rw [isPantsDecomposition_iff_forall_not_disjoint hg hDβ]
        intro δ hδ_not
        by_contra hall
        push Not at hall
        have hδB : Disjoint (geodesicSet hg δ) (geodesicSet hg β) :=
          hall β (Finset.mem_insert_self β F)
        have hδF : ∀ E ∈ F, Disjoint (geodesicSet hg δ) (geodesicSet hg E) :=
          fun E hEF ↦ hall E (Finset.mem_insert_of_mem hEF)
        have hδA : Disjoint (geodesicSet hg δ) (geodesicSet hg α) :=
          hsub_BA δ hδB (hδF θ hθ_memF)
        have hδ_notF : δ ∉ F := fun h ↦ hδ_not (Finset.mem_insert_of_mem h)
        by_cases hδα : δ = α
        · subst hδα
          exact hk_ne0 ((ncard_inter_geodesicSet_eq_zero_iff_disjoint hg hEq).mpr hδB)
        · have hδ_notP : δ ∉ insert α F := fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | hm
            · exact hδα rfl
            · exact hδ_notF hm
          obtain ⟨E, hEmem, hnd⟩ := (isPantsDecomposition_iff_forall_not_disjoint hg hPα.1).mp hPα
            δ hδ_notP
          rcases Finset.mem_insert.mp hEmem with rfl | hEF
          · exact hnd hδA
          · exact hnd (hδF E hEF)
      refine ⟨hPβ, SimpleGraph.Adj.reachable (pantsGraph_adj.mpr (Or.inl ?_))⟩
      rw [isPantsSMove_iff]
      refine ⟨α, Finset.mem_insert_self α F, β, Finset.mem_insert_self β F, hEq, fun γ ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hγF, hne_α⟩
          · exact absurd rfl hne_α
          · exact ⟨Or.inr hγF, fun h ↦ hβF (h ▸ hγF)⟩
        · rintro ⟨rfl | hγF, hne_β⟩
          · exact absurd rfl hne_β
          · exact ⟨Or.inr hγF, fun h ↦ hαF (h ▸ hγF)⟩
      · rw [geomIntersectionNum_eq_encard_geodesicSet hg hEq,
          (finite_inter_geodesicSet hg hEq).encard_eq_coe_toFinset_card,
          ← Set.ncard_eq_toFinset_card _ (finite_inter_geodesicSet hg hEq)]
        exact_mod_cast hk1
    let rA := geodesicRep hg α
    let rB := geodesicRep hg β
    have hneAB : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠
        closedGeodesicSet hg rB.γ rB.mem rB.ne_one := fun h ↦
      hEq ((geodesicSet_eq_iff hg).mp h)
    have hk_ge2 : 2 ≤ k := by omega
    by_cases hcond : 3 ≤ k ∨
        (2 ≤ k ∧ ∃ x y, x ∈ geodesicSet hg α ∩ geodesicSet hg β ∧
          y ∈ geodesicSet hg α ∩ geodesicSet hg β ∧ x ≠ y ∧
          surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB x =
            surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB y)
    · -- Surgery reduction case: `|A ∩ B| ≥ 3` or two equal-sign crossings.
      obtain ⟨γC, hγC, hneC, hprimC, hsimpC, _, _, hCA_ge1, hCA_lt, hCB_lt, hC_disj⟩ :=
        exists_surgery_curve_of_inter_ge_three_or_same_sign hg
          rA.mem rA.ne_one rA.prim rA.axis_disj rB.mem rB.ne_one rB.prim rB.axis_disj hneAB hcond
      let hC_ess := isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg
        hγC hneC hprimC hsimpC
      let γ : EssentialCurveClass (HyperbolicSurface g hg) :=
        EssentialCurveClass.mk (closedGeodesicSet hg γC hγC hneC) hC_ess
      have hC_eq : closedGeodesicSet hg γC hγC hneC = geodesicSet hg γ :=
        closedGeodesicSet_eq_geodesicSet_of_mk_eq hg hγC hneC hprimC hsimpC rfl
      simp only [hC_eq] at hCA_ge1 hCA_lt hCB_lt
      have hγF : γ ∉ F := not_mem_of_disjoint_geodesicSet_inter_pos hg hFA hCA_ge1
      have hDγ : IsDisjointCurveSystem (insert γ F) := by
        rw [isDisjointCurveSystem_insert_iff hg hF_disj hγF]
        intro E hEF
        have h1 := hC_disj (geodesicRep hg E).γ (geodesicRep hg E).mem (geodesicRep hg E).ne_one
          (hFA E hEF) (hFB E hEF)
        rwa [hC_eq, ← geodesicSet_def] at h1
      have hAC_lt : (geodesicSet hg α ∩ geodesicSet hg γ).ncard < n := by
        rw [Set.inter_comm]; exact hCA_lt.trans_le hle
      have hCB_lt_n : (geodesicSet hg γ ∩ geodesicSet hg β).ncard < n := hCB_lt.trans_le hle
      obtain ⟨hPγ, hreach1⟩ := ih _ hAC_lt α γ hαF hγF hPα hDγ le_rfl
      obtain ⟨hPβ, hreach2⟩ := ih _ hCB_lt_n γ β hγF hβF hPγ hDβ le_rfl
      exact ⟨hPβ, hreach1.trans hreach2⟩
    · -- Elementary A-move case: `|A ∩ B| = 2` with opposite crossing signs.
      have hk2 : k = 2 := by
        by_contra hne2
        exact hcond (Or.inl (by omega))
      have hoppAB : ∀ x ∈ geodesicSet hg α ∩ geodesicSet hg β,
          ∀ y ∈ geodesicSet hg α ∩ geodesicSet hg β, x ≠ y →
          surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB x ≠
            surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB y :=
        fun x hx y hy hxy heq ↦ hcond (Or.inr ⟨hk_ge2, x, y, hx, hy, hxy, heq⟩)
      have hoppBA : ∀ x ∈ geodesicSet hg β ∩ geodesicSet hg α,
          ∀ y ∈ geodesicSet hg β ∩ geodesicSet hg α, x ≠ y →
          surfaceCrossingSign hg rB.mem rB.ne_one rA.mem rA.ne_one hneAB.symm x ≠
            surfaceCrossingSign hg rB.mem rB.ne_one rA.mem rA.ne_one hneAB.symm y := by
        intro x hx y hy hxy heq
        have hx' : x ∈ geodesicSet hg α ∩ geodesicSet hg β := Set.inter_comm _ _ ▸ hx
        have hy' : y ∈ geodesicSet hg α ∩ geodesicSet hg β := Set.inter_comm _ _ ▸ hy
        rw [surfaceCrossingSign_swap hg hEq hx', surfaceCrossingSign_swap hg hEq hy'] at heq
        exact hoppAB x hx' y hy' hxy (by simpa only [Bool.not_not] using congrArg (!·) heq)
      have hcardBA : (geodesicSet hg β ∩ geodesicSet hg α).ncard = 2 := by
        rwa [Set.inter_comm]
      obtain ⟨θ₁, hθ₁A, _, hθ₁F, _, hno1A⟩ :=
        exists_subsurface_inter_eq_two_opposite hg hEq hk2 hoppAB hFA hFB
      obtain ⟨θ₂, hθ₂B, hθ₂A, hθ₂F, hsub_BA, hno1B⟩ :=
        exists_subsurface_inter_eq_two_opposite hg (Ne.symm hEq) hcardBA hoppBA hFB hFA
      have hθ₁_memF : ∀ r : Fin 4, θ₁ r ∈ F := fun r ↦ by
        by_contra hnotF
        have hne_α : θ₁ r ≠ α := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg α).1.nonempty
          exact Set.disjoint_left.mp (hθ₁A r) (h ▸ hx) hx
        have hnotP : θ₁ r ∉ insert α F := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hm
          · exact hne_α rfl
          · exact hnotF hm
        obtain ⟨E, hEmem, hnd⟩ := (isPantsDecomposition_iff_forall_not_disjoint hg hPα.1).mp hPα
          (θ₁ r) hnotP
        rcases Finset.mem_insert.mp hEmem with rfl | hEF
        · exact hnd (hθ₁A r)
        · exact hnd ((hθ₁F r E hEF).resolve_left fun h ↦ hnotF (h ▸ hEF))
      have hθ₂_memF : ∀ r : Fin 4, θ₂ r ∈ F := fun r ↦ by
        by_contra hnotF
        have hne_α : θ₂ r ≠ α := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg α).1.nonempty
          exact Set.disjoint_left.mp (hθ₂A r) (h ▸ hx) hx
        have hnotP : θ₂ r ∉ insert α F := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hm
          · exact hne_α rfl
          · exact hnotF hm
        obtain ⟨E, hEmem, hnd⟩ := (isPantsDecomposition_iff_forall_not_disjoint hg hPα.1).mp hPα
          (θ₂ r) hnotP
        rcases Finset.mem_insert.mp hEmem with rfl | hEF
        · exact hnd (hθ₂A r)
        · exact hnd ((hθ₂F r E hEF).resolve_left fun h ↦ hnotF (h ▸ hEF))
      have hPβ : IsPantsDecomposition (insert β F) := by
        rw [isPantsDecomposition_iff_forall_not_disjoint hg hDβ]
        intro δ hδ_not
        by_contra hall
        push Not at hall
        have hδB : Disjoint (geodesicSet hg δ) (geodesicSet hg β) :=
          hall β (Finset.mem_insert_self β F)
        have hδF : ∀ E ∈ F, Disjoint (geodesicSet hg δ) (geodesicSet hg E) :=
          fun E hEF ↦ hall E (Finset.mem_insert_of_mem hEF)
        have hδA : Disjoint (geodesicSet hg δ) (geodesicSet hg α) :=
          hsub_BA δ hδB fun r ↦ hδF (θ₂ r) (hθ₂_memF r)
        have hδ_notF : δ ∉ F := fun h ↦ hδ_not (Finset.mem_insert_of_mem h)
        by_cases hδα : δ = α
        · subst hδα
          exact hk_ne0 ((ncard_inter_geodesicSet_eq_zero_iff_disjoint hg hEq).mpr hδB)
        · have hδ_notP : δ ∉ insert α F := fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | hm
            · exact hδα rfl
            · exact hδ_notF hm
          obtain ⟨E, hEmem, hnd⟩ := (isPantsDecomposition_iff_forall_not_disjoint hg hPα.1).mp hPα
            δ hδ_notP
          rcases Finset.mem_insert.mp hEmem with rfl | hEF
          · exact hnd hδA
          · exact hnd (hδF E hEF)
      refine ⟨hPβ, SimpleGraph.Adj.reachable (pantsGraph_adj.mpr (Or.inr ?_))⟩
      rw [isPantsAMove_iff]
      refine ⟨α, Finset.mem_insert_self α F, β, Finset.mem_insert_self β F, hEq, ?_, ?_, ?_, ?_⟩
      · ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxα, rfl | hxF⟩
          · exact absurd rfl hxα
          · exact ⟨fun h ↦ hβF (h ▸ hxF), Or.inr hxF⟩
        · rintro ⟨hxβ, rfl | hxF⟩
          · exact absurd rfl hxβ
          · exact ⟨fun h ↦ hαF (h ▸ hxF), Or.inr hxF⟩
      · rw [geomIntersectionNum_eq_encard_geodesicSet hg hEq,
          (finite_inter_geodesicSet hg hEq).encard_eq_coe_toFinset_card,
          ← Set.ncard_eq_toFinset_card _ (finite_inter_geodesicSet hg hEq)]
        exact_mod_cast hk2
      · intro δ hδ_sys hgi1
        have hδ_sys' : IsDisjointCurveSystem (insert δ F) := by
          convert hδ_sys using 1
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | hxF)
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h ↦ hαF (h ▸ hxF), Or.inr hxF⟩
          · rintro (rfl | ⟨hxα, rfl | hxF⟩)
            · exact Or.inl rfl
            · exact absurd rfl hxα
            · exact Or.inr hxF
        have hδα : δ ≠ α := fun h ↦ by
          rw [h, geomIntersectionNum_self_eq_zero_hyperbolic hg α] at hgi1
          exact zero_ne_one hgi1
        have hδ_notF : δ ∉ F := fun hδF ↦ by
          have hne_δα : δ ≠ α := fun h ↦ hαF (h ▸ hδF)
          have h0 : geomIntersectionNum α δ = 0 :=
            hPα.1.geomIntersectionNum_eq_zero (Finset.mem_insert_self α F)
              (Finset.mem_insert_of_mem hδF) hne_δα.symm
          rw [h0] at hgi1; exact zero_ne_one hgi1
        have hδ_disjF : ∀ E ∈ F, Disjoint (geodesicSet hg δ) (geodesicSet hg E) :=
          (isDisjointCurveSystem_insert_iff hg hF_disj hδ_notF).mp hδ_sys'
        have hnc1 : (geodesicSet hg δ ∩ geodesicSet hg α).ncard = 1 := by
          rw [geomIntersectionNum_eq_encard_geodesicSet hg hδα.symm,
            (finite_inter_geodesicSet hg hδα.symm).encard_eq_coe_toFinset_card,
            ← Set.ncard_eq_toFinset_card _ (finite_inter_geodesicSet hg hδα.symm),
            Set.inter_comm] at hgi1
          exact_mod_cast hgi1
        exact hno1A δ (fun r ↦ hδ_disjF (θ₁ r) (hθ₁_memF r)) hnc1
      · intro δ hδ_sys hgi1
        have hδ_sys' : IsDisjointCurveSystem (insert δ F) := by
          convert hδ_sys using 1
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | hxF)
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h ↦ hβF (h ▸ hxF), Or.inr hxF⟩
          · rintro (rfl | ⟨hxβ, rfl | hxF⟩)
            · exact Or.inl rfl
            · exact absurd rfl hxβ
            · exact Or.inr hxF
        have hδβ : δ ≠ β := fun h ↦ by
          rw [h, geomIntersectionNum_self_eq_zero_hyperbolic hg β] at hgi1
          exact zero_ne_one hgi1
        have hδ_notF : δ ∉ F := fun hδF ↦ by
          have hne_δβ : δ ≠ β := fun h ↦ hβF (h ▸ hδF)
          have h0 : geomIntersectionNum β δ = 0 :=
            hDβ.geomIntersectionNum_eq_zero (Finset.mem_insert_self β F)
              (Finset.mem_insert_of_mem hδF) hne_δβ.symm
          rw [h0] at hgi1; exact zero_ne_one hgi1
        have hδ_disjF : ∀ E ∈ F, Disjoint (geodesicSet hg δ) (geodesicSet hg E) :=
          (isDisjointCurveSystem_insert_iff hg hF_disj hδ_notF).mp hδ_sys'
        have hnc1 : (geodesicSet hg δ ∩ geodesicSet hg β).ncard = 1 := by
          rw [geomIntersectionNum_eq_encard_geodesicSet hg hδβ.symm,
            (finite_inter_geodesicSet hg hδβ.symm).encard_eq_coe_toFinset_card,
            ← Set.ncard_eq_toFinset_card _ (finite_inter_geodesicSet hg hδβ.symm),
            Set.inter_comm] at hgi1
          exact_mod_cast hgi1
        exact hno1B δ (fun r ↦ hδ_disjF (θ₂ r) (hθ₂_memF r)) hnc1

private lemma not_isPantsDecomposition_insert_of_exists_sdiff_ge_two {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hcodim : ∃ P : PantsDecomposition (HyperbolicSurface g hg), F ⊆ P.1 ∧ 2 ≤ (P.1 \ F).card)
    {γ : EssentialCurveClass (HyperbolicSurface g hg)} (hγF : γ ∉ F) :
    ¬ IsPantsDecomposition (insert γ F) := by
  intro hPγ
  obtain ⟨P, hFP, hcard2⟩ := hcodim
  obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (by omega : 0 < (P.1 \ F).card)
  rw [Finset.mem_sdiff] at hα₀
  have hDα₀ : IsDisjointCurveSystem (insert α₀ F) :=
    P.2.1.subset (Finset.insert_subset_iff.mpr ⟨hα₀.1, hFP⟩)
  obtain ⟨hPα₀, _⟩ := connected_pantsGraph_of_card_sdiff_eq_one hg hγF hα₀.2 hPγ hDα₀
  have hPeq : P.1 = insert α₀ F :=
    hPα₀.2 P.1 P.2.1 (Finset.insert_subset_iff.mpr ⟨hα₀.1, hFP⟩)
  have hsub : P.1 \ F ⊆ {α₀} := by
    intro x hx
    rw [Finset.mem_sdiff, hPeq, Finset.mem_insert] at hx
    rcases hx.1 with rfl | hxF
    · exact Finset.mem_singleton_self _
    · exact absurd hxF hx.2
  have hle1 : (P.1 \ F).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Adjacency in the relative curve graph outside a fixed disjoint curve system `F`: two distinct
curves outside `F` whose canonical geodesics are disjoint from each other and from every curve in
`F`. -/
private def relCurveAdj {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (α β : EssentialCurveClass (HyperbolicSurface g hg)) : Prop :=
  α ∉ F ∧ β ∉ F ∧ α ≠ β ∧
    Disjoint (geodesicSet hg α) (geodesicSet hg β) ∧
    (∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E)) ∧
    (∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E))

private lemma relCurve_reachable {g : ℕ} (hg : 2 ≤ g)
    [DecidableEq (EssentialCurveClass (HyperbolicSurface g hg))]
    {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
    (hF : IsDisjointCurveSystem F)
    (hcodim : ∃ P : PantsDecomposition (HyperbolicSurface g hg), F ⊆ P.1 ∧ 2 ≤ (P.1 \ F).card)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : α ∉ F) (hβF : β ∉ F)
    (hα_disj : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hβ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E)) :
    Relation.ReflTransGen (relCurveAdj hg F) α β := by
  suffices h : ∀ n : ℕ, ∀ (α β : EssentialCurveClass (HyperbolicSurface g hg)),
      α ∉ F → β ∉ F →
      (∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E)) →
      (∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E)) →
      (geodesicSet hg α ∩ geodesicSet hg β).ncard ≤ n →
      Relation.ReflTransGen (relCurveAdj hg F) α β from
    h (geodesicSet hg α ∩ geodesicSet hg β).ncard α β hαF hβF hα_disj hβ_disj le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β hαF hβF hα_disj hβ_disj hle
    by_cases hEq : α = β
    · subst hEq; exact Relation.ReflTransGen.refl
    have hFA : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg α) :=
      fun E hEF ↦ (hα_disj E hEF).symm
    have hFB : ∀ E ∈ F, Disjoint (geodesicSet hg E) (geodesicSet hg β) :=
      fun E hEF ↦ (hβ_disj E hEF).symm
    set k := (geodesicSet hg α ∩ geodesicSet hg β).ncard
    by_cases hk0 : k = 0
    · have hAB : Disjoint (geodesicSet hg α) (geodesicSet hg β) :=
        (ncard_inter_geodesicSet_eq_zero_iff_disjoint hg hEq).mp hk0
      exact Relation.ReflTransGen.single ⟨hαF, hβF, hEq, hAB, hα_disj, hβ_disj⟩
    by_cases hk1 : k = 1
    · obtain ⟨θ, hθA, hθB, hθF, hsub⟩ :=
        exists_subsurface_inter_eq_one hg hEq hk1 hFA hFB
      by_cases hθ_memF : θ ∈ F
      · have hDα : IsDisjointCurveSystem (insert α F) :=
          (isDisjointCurveSystem_insert_iff hg hF hαF).mpr hα_disj
        have hnotP := not_isPantsDecomposition_insert_of_exists_sdiff_ge_two hg hcodim hαF
        rw [isPantsDecomposition_iff_forall_not_disjoint hg hDα] at hnotP
        push Not at hnotP
        obtain ⟨δ, hδ_not, hδ_all⟩ := hnotP
        have hδA : Disjoint (geodesicSet hg δ) (geodesicSet hg α) :=
          hδ_all α (Finset.mem_insert_self α F)
        have hδ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg δ) (geodesicSet hg E) :=
          fun E hEF ↦ hδ_all E (Finset.mem_insert_of_mem hEF)
        have hδB : Disjoint (geodesicSet hg δ) (geodesicSet hg β) :=
          hsub δ hδA (hδ_disj θ hθ_memF)
        have hδF : δ ∉ F := fun h ↦ hδ_not (Finset.mem_insert_of_mem h)
        have hδα : α ≠ δ := fun h ↦ hδ_not (h ▸ Finset.mem_insert_self α F)
        have hδβ : δ ≠ β := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg β).1.nonempty
          exact Set.disjoint_left.mp hδB (h ▸ hx) hx
        exact (Relation.ReflTransGen.single ⟨hαF, hδF, hδα, hδA.symm, hα_disj, hδ_disj⟩).trans
          (Relation.ReflTransGen.single ⟨hδF, hβF, hδβ, hδB, hδ_disj, hβ_disj⟩)
      · have hθ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg θ) (geodesicSet hg E) :=
          fun E hEF ↦ (hθF E hEF).resolve_left fun h ↦ hθ_memF (h ▸ hEF)
        have hαθ : α ≠ θ := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg α).1.nonempty
          exact Set.disjoint_left.mp hθA (h ▸ hx) hx
        have hθβ : θ ≠ β := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg β).1.nonempty
          exact Set.disjoint_left.mp hθB (h ▸ hx) hx
        exact (Relation.ReflTransGen.single ⟨hαF, hθ_memF, hαθ, hθA.symm, hα_disj, hθ_disj⟩).trans
          (Relation.ReflTransGen.single ⟨hθ_memF, hβF, hθβ, hθB, hθ_disj, hβ_disj⟩)
    let rA := geodesicRep hg α
    let rB := geodesicRep hg β
    have hneAB : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ≠
        closedGeodesicSet hg rB.γ rB.mem rB.ne_one := fun h ↦
      hEq ((geodesicSet_eq_iff hg).mp h)
    have hk_ge2 : 2 ≤ k := by omega
    by_cases hcond : 3 ≤ k ∨
        (2 ≤ k ∧ ∃ x y, x ∈ geodesicSet hg α ∩ geodesicSet hg β ∧
          y ∈ geodesicSet hg α ∩ geodesicSet hg β ∧ x ≠ y ∧
          surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB x =
            surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB y)
    · obtain ⟨γC, hγC, hneC, hprimC, hsimpC, _, _, hCA_ge1, hCA_lt, hCB_lt, hC_disj⟩ :=
        exists_surgery_curve_of_inter_ge_three_or_same_sign hg
          rA.mem rA.ne_one rA.prim rA.axis_disj rB.mem rB.ne_one rB.prim rB.axis_disj hneAB hcond
      let hC_ess := isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg
        hγC hneC hprimC hsimpC
      let γ : EssentialCurveClass (HyperbolicSurface g hg) :=
        EssentialCurveClass.mk (closedGeodesicSet hg γC hγC hneC) hC_ess
      have hC_eq : closedGeodesicSet hg γC hγC hneC = geodesicSet hg γ :=
        closedGeodesicSet_eq_geodesicSet_of_mk_eq hg hγC hneC hprimC hsimpC rfl
      simp only [hC_eq] at hCA_ge1 hCA_lt hCB_lt
      have hγF : γ ∉ F := not_mem_of_disjoint_geodesicSet_inter_pos hg hFA hCA_ge1
      have hγ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E) := fun E hEF ↦ by
        have h1 := hC_disj (geodesicRep hg E).γ (geodesicRep hg E).mem (geodesicRep hg E).ne_one
          (hFA E hEF) (hFB E hEF)
        rwa [hC_eq, ← geodesicSet_def] at h1
      have hAC_lt : (geodesicSet hg α ∩ geodesicSet hg γ).ncard < n := by
        rw [Set.inter_comm]; exact hCA_lt.trans_le hle
      have hCB_lt_n : (geodesicSet hg γ ∩ geodesicSet hg β).ncard < n := hCB_lt.trans_le hle
      exact (ih _ hAC_lt α γ hαF hγF hα_disj hγ_disj le_rfl).trans
        (ih _ hCB_lt_n γ β hγF hβF hγ_disj hβ_disj le_rfl)
    · have hk2 : k = 2 := by
        by_contra hne2
        exact hcond (Or.inl (by omega))
      have hoppAB : ∀ x ∈ geodesicSet hg α ∩ geodesicSet hg β,
          ∀ y ∈ geodesicSet hg α ∩ geodesicSet hg β, x ≠ y →
          surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB x ≠
            surfaceCrossingSign hg rA.mem rA.ne_one rB.mem rB.ne_one hneAB y :=
        fun x hx y hy hxy heq ↦ hcond (Or.inr ⟨hk_ge2, x, y, hx, hy, hxy, heq⟩)
      obtain ⟨θ, hθA, hθB, hθF, hsub, _⟩ :=
        exists_subsurface_inter_eq_two_opposite hg hEq hk2 hoppAB hFA hFB
      by_cases hallF : ∀ r : Fin 4, θ r ∈ F
      · have hDα : IsDisjointCurveSystem (insert α F) :=
          (isDisjointCurveSystem_insert_iff hg hF hαF).mpr hα_disj
        have hnotP := not_isPantsDecomposition_insert_of_exists_sdiff_ge_two hg hcodim hαF
        rw [isPantsDecomposition_iff_forall_not_disjoint hg hDα] at hnotP
        push Not at hnotP
        obtain ⟨δ, hδ_not, hδ_all⟩ := hnotP
        have hδA : Disjoint (geodesicSet hg δ) (geodesicSet hg α) :=
          hδ_all α (Finset.mem_insert_self α F)
        have hδ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg δ) (geodesicSet hg E) :=
          fun E hEF ↦ hδ_all E (Finset.mem_insert_of_mem hEF)
        have hδB : Disjoint (geodesicSet hg δ) (geodesicSet hg β) :=
          hsub δ hδA fun r ↦ hδ_disj (θ r) (hallF r)
        have hδF : δ ∉ F := fun h ↦ hδ_not (Finset.mem_insert_of_mem h)
        have hδα : α ≠ δ := fun h ↦ hδ_not (h ▸ Finset.mem_insert_self α F)
        have hδβ : δ ≠ β := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg β).1.nonempty
          exact Set.disjoint_left.mp hδB (h ▸ hx) hx
        exact (Relation.ReflTransGen.single ⟨hαF, hδF, hδα, hδA.symm, hα_disj, hδ_disj⟩).trans
          (Relation.ReflTransGen.single ⟨hδF, hβF, hδβ, hδB, hδ_disj, hβ_disj⟩)
      · push Not at hallF
        obtain ⟨r, hr_notF⟩ := hallF
        have hθ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg (θ r)) (geodesicSet hg E) :=
          fun E hEF ↦ (hθF r E hEF).resolve_left fun h ↦ hr_notF (h ▸ hEF)
        have hαθ : α ≠ θ r := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg α).1.nonempty
          exact Set.disjoint_left.mp (hθA r) (h ▸ hx) hx
        have hθβ : θ r ≠ β := fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg β).1.nonempty
          exact Set.disjoint_left.mp (hθB r) (h ▸ hx) hx
        exact (Relation.ReflTransGen.single
          ⟨hαF, hr_notF, hαθ, (hθA r).symm, hα_disj, hθ_disj⟩).trans
          (Relation.ReflTransGen.single ⟨hr_notF, hβF, hθβ, hθB r, hθ_disj, hβ_disj⟩)

private lemma connected_pantsGraph_rel {g : ℕ} (hg : 2 ≤ g) :
    ∀ k : ℕ, ∀ F : Finset (EssentialCurveClass (HyperbolicSurface g hg)),
      1 + 2 * (4 * g) ^ 2 - F.card ≤ k →
      ∀ P Q : PantsDecomposition (HyperbolicSurface g hg), F ⊆ P.1 → F ⊆ Q.1 →
        (pantsGraph (HyperbolicSurface g hg)).Reachable P Q := by
  classical
  let N : ℕ := 1 + 2 * (4 * g) ^ 2
  intro k
  induction k with
  | zero =>
    intro F hle P Q hFP hFQ
    have hPN : P.1.card ≤ N := card_le_of_isDisjointCurveSystem_hyperbolic hg P.2.1
    have hQN : Q.1.card ≤ N := card_le_of_isDisjointCurveSystem_hyperbolic hg Q.2.1
    have hFP_eq : P.1 = F := (Finset.eq_of_subset_of_card_le hFP (by omega)).symm
    have hFQ_eq : Q.1 = F := (Finset.eq_of_subset_of_card_le hFQ (by omega)).symm
    have hPQ : P = Q := Subtype.ext (hFP_eq.trans hFQ_eq.symm)
    rw [hPQ]
  | succ k ih =>
    intro F hle P Q hFP hFQ
    by_cases h0 : (P.1 \ F).card = 0
    · have hsub : P.1 ⊆ Q.1 := fun x hxP ↦ hFQ <| by
        by_contra hxF
        have hpos : 0 < (P.1 \ F).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxP, hxF⟩⟩
        omega
      have hPQ : P = Q := Subtype.ext (P.2.2 Q.1 Q.2.1 hsub).symm
      rw [hPQ]
    by_cases h1 : (P.1 \ F).card = 1
    · obtain ⟨α, hαeq⟩ := Finset.card_eq_one.mp h1
      have hαmem : α ∈ P.1 \ F := hαeq ▸ Finset.mem_singleton_self α
      rw [Finset.mem_sdiff] at hαmem
      have hPeq : P.1 = insert α F := by
        ext x; simp only [Finset.mem_insert]
        constructor
        · intro hxP
          by_cases hxF : x ∈ F
          · exact Or.inr hxF
          · have hxs : x ∈ ({α} : Finset _) := hαeq ▸ Finset.mem_sdiff.mpr ⟨hxP, hxF⟩
            exact Or.inl (Finset.mem_singleton.mp hxs)
        · rintro (rfl | hxF)
          · exact hαmem.1
          · exact hFP hxF
      by_cases hQ0 : (Q.1 \ F).card = 0
      · have hsub : Q.1 ⊆ P.1 := fun x hxQ ↦ hFP <| by
          by_contra hxF
          have hpos : 0 < (Q.1 \ F).card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxQ, hxF⟩⟩
          omega
        have hPQ : P = Q := Subtype.ext (Q.2.2 P.1 P.2.1 hsub)
        rw [hPQ]
      · obtain ⟨β, hβmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hQ0)
        rw [Finset.mem_sdiff] at hβmem
        have hDβ : IsDisjointCurveSystem (insert β F) :=
          Q.2.1.subset (Finset.insert_subset_iff.mpr ⟨hβmem.1, hFQ⟩)
        have hPα : IsPantsDecomposition (insert α F) := hPeq ▸ P.2
        obtain ⟨hPβ, hreach⟩ :=
          connected_pantsGraph_of_card_sdiff_eq_one hg hαmem.2 hβmem.2 hPα hDβ
        have hP_eq' : P = ⟨insert α F, hPα⟩ := Subtype.ext hPeq
        have hQ_eq' : Q = ⟨insert β F, hPβ⟩ :=
          Subtype.ext (hPβ.2 Q.1 Q.2.1 (Finset.insert_subset_iff.mpr ⟨hβmem.1, hFQ⟩))
        rw [hP_eq', hQ_eq']
        exact hreach
    · have hge2 : 2 ≤ (P.1 \ F).card := by omega
      have hQpos : 0 < (Q.1 \ F).card := by
        by_contra hQ0
        have hQsub : Q.1 ⊆ P.1 := fun x hxQ ↦ hFP <| by
          by_contra hxF
          exact hQ0 (Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxQ, hxF⟩⟩)
        have hPQ : P.1 = Q.1 := Q.2.2 P.1 P.2.1 hQsub
        have hcard0 : (P.1 \ F).card = 0 := by
          rw [hPQ]; exact Nat.eq_zero_of_not_pos hQ0
        omega
      obtain ⟨α, hαmem⟩ := Finset.card_pos.mp (by omega : 0 < (P.1 \ F).card)
      obtain ⟨β, hβmem⟩ := Finset.card_pos.mp hQpos
      rw [Finset.mem_sdiff] at hαmem hβmem
      have hF_disj : IsDisjointCurveSystem F := P.2.1.subset hFP
      have hα_disj : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E) :=
        (isDisjointCurveSystem_insert_iff hg hF_disj hαmem.2).mp
          (P.2.1.subset (Finset.insert_subset_iff.mpr ⟨hαmem.1, hFP⟩))
      have hβ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E) :=
        (isDisjointCurveSystem_insert_iff hg hF_disj hβmem.2).mp
          (Q.2.1.subset (Finset.insert_subset_iff.mpr ⟨hβmem.1, hFQ⟩))
      have hpath : Relation.ReflTransGen (relCurveAdj hg F) α β :=
        relCurve_reachable hg hF_disj ⟨P, hFP, hge2⟩ hαmem.2 hβmem.2 hα_disj hβ_disj
      have hstep : ∀ {γ₁ γ₂ : EssentialCurveClass (HyperbolicSurface g hg)},
          Relation.ReflTransGen (relCurveAdj hg F) γ₁ γ₂ →
          γ₁ ∉ F →
          ∀ P₁ : PantsDecomposition (HyperbolicSurface g hg), insert γ₁ F ⊆ P₁.1 →
          insert γ₂ F ⊆ Q.1 →
            (pantsGraph (HyperbolicSurface g hg)).Reachable P₁ Q := by
        intro γ₁ γ₂ hp
        induction hp using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro hγ₂F P₁ hP₁ hQ₁
          have hcard_ins : (insert γ₂ F).card = F.card + 1 := Finset.card_insert_of_notMem hγ₂F
          exact ih (insert γ₂ F) (by omega) P₁ Q hP₁ hQ₁
        | @head u v hadj _ ihp =>
          intro huF P₁ hP₁ hQ₂
          obtain ⟨_, hvF, huv_ne, huv_disj, hu_disj, hv_disj⟩ := hadj
          have hDv : IsDisjointCurveSystem (insert v F) :=
            (isDisjointCurveSystem_insert_iff hg hF_disj hvF).mpr hv_disj
          have hu_not_vF : u ∉ insert v F := fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | hm
            · exact huv_ne rfl
            · exact huF hm
          have hDuv : IsDisjointCurveSystem (insert u (insert v F)) := by
            rw [isDisjointCurveSystem_insert_iff hg hDv hu_not_vF]
            intro E hE
            rcases Finset.mem_insert.mp hE with rfl | hEF
            · exact huv_disj
            · exact hu_disj E hEF
          obtain ⟨R, hRsub⟩ := exists_pantsDecomposition_superset hg hDuv
          have huF_R : insert u F ⊆ R.1 :=
            (Finset.insert_subset_insert u (Finset.subset_insert v F)).trans hRsub
          have hvF_R : insert v F ⊆ R.1 := (Finset.subset_insert u (insert v F)).trans hRsub
          have hcard_u : (insert u F).card = F.card + 1 := Finset.card_insert_of_notMem huF
          have hPR : (pantsGraph (HyperbolicSurface g hg)).Reachable P₁ R :=
            ih (insert u F) (by omega) P₁ R hP₁ huF_R
          exact hPR.trans (ihp hvF R hvF_R hQ₂)
      exact hstep hpath hαmem.2 P (Finset.insert_subset_iff.mpr ⟨hαmem.1, hFP⟩)
        (Finset.insert_subset_iff.mpr ⟨hβmem.1, hFQ⟩)

/-- **Hatcher–Thurston Pants Complex Connectivity for Closed Hyperbolic Surfaces**:
for every closed hyperbolic surface `HyperbolicSurface g hg` of genus `g ≥ 2`, the pants graph
`pantsGraph (HyperbolicSurface g hg)` is connected. -/
theorem connected_pantsGraph_hyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    (pantsGraph (HyperbolicSurface g hg)).Connected := by
  refine @SimpleGraph.Connected.mk _ _ (fun P Q ↦ ?_) (nonempty_pantsDecomposition_hyperbolic hg)
  exact connected_pantsGraph_rel hg (1 + 2 * (4 * g) ^ 2) ∅ (by simp) P Q
    (Finset.empty_subset _) (Finset.empty_subset _)

end HyperbolicPantsConnectivity

end TopologicalSpace
