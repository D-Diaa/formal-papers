/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessFace

/-!
# Dual Uncrossing, Bounded Cycle-Space Generation, and Dunwoody–Hamann Planar Accessibility

This module completes the proof of the Dunwoody–Hamann vertex-accessibility theorem for locally
finite, quasi-transitive, Wagner-planar graphs:

1. **Dual Dunwoody uncrossing (`exists_cycleSpaceGeneratedLe_of_threeConnected_isWagnerPlanar`)**:
   On the canonical dual graph `dualGraph M` of an infinite, locally finite, 3-vertex-connected,
   quasi-transitive Wagner-planar graph `G`, assuming for contradiction that no uniform cycle-length
   bound `L` generates the $\mathbb{F}_2$ cycle space of `G`, two-stage uncrossing constructs
   `orientPresAut M`-invariant nested families of dual bonds with arbitrarily many unoriented
   orbits, contradicting `NestedCuts.card_unorientedCut_orbits_le` at
   `masterCutOrbitBound (dualGraph M) (orientPresAut M) (incidentFacesFinset M) + 1`.
2. **3-connected accessibility (`isVertexAccessible_of_threeConnected_isWagnerPlanar`)**:
   Combines bounded cycle-space generation with `isVertexAccessible_of_cycleSpace_generated_le`
   (and handles the finite case via `isEmpty_graphEnd_of_finite`).
3. **Full reduction (`dunwoody_isVertexAccessible_of_isWagnerPlanar_proof`)**:
   Chains the connected-component, block, and Tutte 2-separation torso reductions to establish
   `G.IsVertexAccessible` for every locally finite, quasi-transitive, Wagner-planar simple graph.
-/

public section

universe u

namespace SimpleGraph

section DualUncrossing

variable {V : Type u} {G : SimpleGraph V}

private lemma zmod2_eq_of_eq_one_iff {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact h.mpr rfl
  · exact (h.mp rfl).symm
  · rfl

private lemma inCycleSpanLe_primalBoundaryVec_smul_iff (M : RotationMap G)
    (g : orientPresAut M) (m : ℕ) (A : Set M.Face) :
    InCycleSpanLe G m (primalBoundaryVec M ((g • ·) '' A)) ↔
      InCycleSpanLe G m (primalBoundaryVec M A) := by
  constructor
  · intro h
    have h1 := h.smul g⁻¹
    have hEq : (fun e : Sym2 V ↦ primalBoundaryVec M ((g • ·) '' A)
        (Sym2.map (g⁻¹⁻¹ • ·) e)) = primalBoundaryVec M A := by
      ext e
      rw [primalBoundaryVec_smul, Sym2.map_map]
      have hc : ((g⁻¹ • ·) ∘ (g⁻¹⁻¹ • ·) : V → V) = id := funext fun v ↦ by simp
      rw [hc, Sym2.map_id]; rfl
    rwa [hEq] at h1
  · intro h
    have h1 := h.smul g
    have hEq : (fun e : Sym2 V ↦ primalBoundaryVec M A (Sym2.map (g⁻¹ • ·) e)) =
        primalBoundaryVec M ((g • ·) '' A) := by
      ext e; exact (primalBoundaryVec_smul M g A e).symm
    rwa [hEq] at h1

private lemma exists_dualCut_of_not_cycleSpaceGeneratedLe (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (hdual_sep : ∀ {u : V} (c : G.Walk u u), ∃ U : Set M.Face, ∀ d : G.Dart,
      walkEdgeParity c d.edge = 1 ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U))
    {K₀ : ℕ} (hnot : ¬ G.CycleSpaceGeneratedLe K₀) :
    ∃ U : Set M.Face, ((dualGraph M).paEdgeBdy U).Finite ∧
      ¬ InCycleSpanLe G K₀ (primalBoundaryVec M U) := by
  have hex : ∃ (u : V) (c : G.Walk u u), ¬ InCycleSpanLe G K₀ (walkEdgeParity c) := by
    by_contra hall
    push Not at hall
    exact hnot fun u c ↦ hall u c
  obtain ⟨u, c, hc_not⟩ := hex
  obtain ⟨U, hU⟩ := hdual_sep c
  have hvec : primalBoundaryVec M U = walkEdgeParity c := by
    ext e
    by_cases he : e ∈ G.edgeSet
    · let d : G.Dart := chooseDart ⟨e, he⟩
      have hd : d.edge = e := chooseDart_edge ⟨e, he⟩
      rw [← hd]
      apply zmod2_eq_of_eq_one_iff
      rw [hU d, primalBoundaryVec_dart M U d]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      by_cases h1 : M.faceOf d ∈ U <;> by_cases h2 : M.faceOf d.symm ∈ U <;>
        simp [h1, h2, h11]
    · rw [primalBoundaryVec_eq_zero_of_notMem_edgeSet M U he,
        walkEdgeParity_eq_zero_of_notMem_edges c fun hm ↦ he (c.edges_subset_edgeSet hm)]
  have hpfin : (primalBoundary M U).Finite := by
    refine c.edges.finite_toSet.subset fun e he ↦ ?_
    obtain ⟨d, rfl, h1, h2⟩ := he
    have hpar1 : walkEdgeParity c d.edge = 1 := by
      rw [← hvec, primalBoundaryVec_dart M U d]
      simp [h1, h2]
    by_contra hnot_mem
    have h0 : walkEdgeParity c d.edge = 0 := walkEdgeParity_eq_zero_of_notMem_edges c hnot_mem
    rw [h0] at hpar1
    exact zero_ne_one hpar1
  exact ⟨U, (primalBoundary_finite_iff M hno_loop hno_multi U).mp hpfin, hvec.symm ▸ hc_not⟩

/-- A dual cut `A` has minimum dual boundary size among all finite-boundary dual cuts whose primal
boundary vector does not lie in `InCycleSpanLe G m`. -/
private def IsMinDualNotSpan (M : RotationMap G) (m : ℕ) (A : Set M.Face) : Prop :=
  ((dualGraph M).paEdgeBdy A).Finite ∧
  ¬ InCycleSpanLe G m (primalBoundaryVec M A) ∧
  ∀ B : Set M.Face, ((dualGraph M).paEdgeBdy B).Finite →
    ¬ InCycleSpanLe G m (primalBoundaryVec M B) →
    ((dualGraph M).paEdgeBdy A).ncard ≤ ((dualGraph M).paEdgeBdy B).ncard

private lemma IsMinDualNotSpan.compl {M : RotationMap G} {m : ℕ} {A : Set M.Face}
    (h : IsMinDualNotSpan M m A) : IsMinDualNotSpan M m Aᶜ :=
  ⟨by rw [paEdgeBdy_compl]; exact h.1,
   by rw [primalBoundaryVec_compl]; exact h.2.1,
   fun B hBf hBn ↦ by rw [paEdgeBdy_compl]; exact h.2.2 B hBf hBn⟩

private lemma IsMinDualNotSpan.smul {M : RotationMap G} {m : ℕ} (g : orientPresAut M)
    {A : Set M.Face} (h : IsMinDualNotSpan M m A) :
    IsMinDualNotSpan M m ((g • ·) '' A) := by
  refine ⟨paEdgeBdy_finite_smul g h.1,
    fun hs ↦ h.2.1 ((inCycleSpanLe_primalBoundaryVec_smul_iff M g m A).mp hs), fun B hBf hBn ↦ ?_⟩
  rw [paEdgeBdy_ncard_smul]
  have hpull_fin : ((dualGraph M).paEdgeBdy ((g⁻¹ • ·) '' B)).Finite :=
    paEdgeBdy_finite_smul g⁻¹ hBf
  have hpull_not : ¬ InCycleSpanLe G m (primalBoundaryVec M ((g⁻¹ • ·) '' B)) :=
    fun hs ↦ hBn ((inCycleSpanLe_primalBoundaryVec_smul_iff M g⁻¹ m B).mp hs)
  have hle := h.2.2 ((g⁻¹ • ·) '' B) hpull_fin hpull_not
  rwa [paEdgeBdy_ncard_smul] at hle

/-- A good intermediate nested dual-bond family of `r` unoriented `orientPresAut M`-orbits with
boundary sizes bounded by `K₀`, where every cut realizes `IsMinDualNotSpan M m` for some `m ≤ K₀`.
-/
private def IsGoodDualStage (M : RotationMap G) (S : NestedCuts M.Face) (r K₀ : ℕ) : Prop :=
  (∀ E ∈ S.cuts, (dualGraph M).IsBond E) ∧
  (∀ E ∈ S.cuts, ((dualGraph M).paEdgeBdy E).ncard ≤ K₀) ∧
  (∀ E ∈ S.cuts, ∃ m ≤ K₀, IsMinDualNotSpan M m E) ∧
  ∃ hinv : (∀ (g : orientPresAut M) {A : Set M.Face}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts),
    @Finite (@MulAction.orbitRel.Quotient (orientPresAut M) S.UnorientedCut _
      (S.unorientedAction hinv)) ∧
    @Nat.card (@MulAction.orbitRel.Quotient (orientPresAut M) S.UnorientedCut _
      (S.unorientedAction hinv)) = r

/-- **Two-stage dual Dunwoody uncrossing**: given a good dual stage `(S, r, K₀)` and a cycle-space
obstruction beyond length `K₀`, there exists a good dual stage `(S', r + 1, K')`. -/
private theorem exists_next_goodDualStage (M : RotationMap G) [G.LocallyFinite]
    (hconn_d : (dualGraph M).Connected)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (hdual_sep : ∀ {u : V} (c : G.Walk u u), ∃ U : Set M.Face, ∀ d : G.Dart,
      walkEdgeParity c d.edge = 1 ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U))
    {S : NestedCuts M.Face} {r K₀ : ℕ} (hS : IsGoodDualStage M S r K₀)
    (hnotGen : ¬ G.CycleSpaceGeneratedLe K₀) :
    ∃ (S' : NestedCuts M.Face) (K' : ℕ), IsGoodDualStage M S' (r + 1) K' := by
  classical
  obtain ⟨hbond, hK₀, hminDual, hinv, hfin_orb, hcard_orb⟩ := hS
  let SepSet : Set (Set M.Face) :=
    {A : Set M.Face | ((dualGraph M).paEdgeBdy A).Finite ∧
      ¬ InCycleSpanLe G K₀ (primalBoundaryVec M A)}
  have hSep_ne : SepSet.Nonempty :=
    exists_dualCut_of_not_cycleSpaceGeneratedLe M hno_loop hno_multi hdual_sep hnotGen
  let sizes : Set ℕ := {n : ℕ | ∃ A ∈ SepSet, ((dualGraph M).paEdgeBdy A).ncard = n}
  have hsizes_ne : sizes.Nonempty := by
    obtain ⟨A, hA⟩ := hSep_ne; exact ⟨((dualGraph M).paEdgeBdy A).ncard, A, hA, rfl⟩
  let k : ℕ := Nat.find hsizes_ne
  have hk_spec : k ∈ sizes := Nat.find_spec hsizes_ne
  have hk_min : ∀ A ∈ SepSet, k ≤ ((dualGraph M).paEdgeBdy A).ncard := fun A hA ↦
    Nat.find_min' hsizes_ne ⟨A, hA, rfl⟩
  let Ms : Set (Set M.Face) := {A ∈ SepSet | ((dualGraph M).paEdgeBdy A).ncard = k}
  have hMs_ne : Ms.Nonempty := by obtain ⟨A, hA, hc⟩ := hk_spec; exact ⟨A, hA, hc⟩
  have hMs_compl : ∀ {A : Set M.Face}, A ∈ Ms → Aᶜ ∈ Ms := by
    rintro A ⟨⟨hfin, hnot⟩, hcard⟩
    exact ⟨⟨by rw [paEdgeBdy_compl]; exact hfin,
      by rw [primalBoundaryVec_compl]; exact hnot⟩,
      by simpa [paEdgeBdy_compl] using hcard⟩
  have hMs_smul : ∀ (g : orientPresAut M) {A : Set M.Face}, A ∈ Ms → (g • ·) '' A ∈ Ms := by
    rintro g A ⟨⟨hfin, hnot⟩, hcard⟩
    exact ⟨⟨paEdgeBdy_finite_smul g hfin,
      fun hs ↦ hnot ((inCycleSpanLe_primalBoundaryVec_smul_iff M g K₀ A).mp hs)⟩,
      by rw [paEdgeBdy_ncard_smul, hcard]⟩
  have hMs_min : ∀ {A : Set M.Face}, A ∈ Ms → IsMinDualNotSpan M K₀ A := by
    rintro A ⟨⟨hfin, hnot⟩, hcard⟩
    exact ⟨hfin, hnot, fun B hBf hBn ↦ hcard ▸ hk_min B ⟨hBf, hBn⟩⟩
  have hMs_bond : ∀ {A : Set M.Face}, A ∈ Ms → (dualGraph M).IsBond A := fun hA ↦
    dual_isBond_of_min_not_inCycleSpanLe M hconn_d (hMs_min hA).1 (hMs_min hA).2.1 (hMs_min hA).2.2
  have hν_fin : ∀ A ∈ Ms, {E ∈ S.cuts | PaCutCross A E}.Finite := fun A hA ↦
    (finite_bonds_crossing hconn_d (hMs_bond hA) K₀).subset
      (fun E ⟨hES, hcr⟩ ↦ ⟨hbond E hES, hK₀ E hES, hcr⟩)
  let ν (A : Set M.Face) : ℕ := {E ∈ S.cuts | PaCutCross A E}.ncard
  let νSet : Set ℕ := {n : ℕ | ∃ A ∈ Ms, ν A = n}
  have hνSet_ne : νSet.Nonempty := by obtain ⟨A, hA⟩ := hMs_ne; exact ⟨ν A, A, hA, rfl⟩
  let ν₀ : ℕ := Nat.find hνSet_ne
  obtain ⟨A₀, hA₀M, hA₀ν⟩ := Nat.find_spec hνSet_ne
  have hν₀_zero : ν₀ = 0 := by
    by_contra hpos
    have hνA₀_pos : 0 < ν A₀ := by have hEq : ν A₀ = ν₀ := hA₀ν; omega
    obtain ⟨E₀, hE₀S, hcr₀⟩ := (Set.ncard_pos (hν_fin A₀ hA₀M)).mp hνA₀_pos
    obtain ⟨mE, hmE_le, hE₀_min⟩ := hminDual E₀ hE₀S
    have hchooseE : ∃ E ∈ S.cuts, PaCutCross A₀ E ∧ IsMinDualNotSpan M mE E ∧
        ¬ InCycleSpanLe G K₀ (primalBoundaryVec M (A₀ ∩ E)) := by
      by_cases h1 : InCycleSpanLe G K₀ (primalBoundaryVec M (A₀ ∩ E₀))
      · refine ⟨E₀ᶜ, S.compl_mem E₀ hE₀S, (cutCrosses_compl_right A₀ E₀).mpr hcr₀,
          hE₀_min.compl, fun h2 ↦ hA₀M.1.2 ?_⟩
        rw [← primalBoundaryVec_inter_add_sdiff M A₀ E₀, Set.sdiff_eq]
        exact h1.add h2
      · exact ⟨E₀, hE₀S, hcr₀, hE₀_min, h1⟩
    obtain ⟨E, hES, hcrE, hE_min, hAE_not⟩ := hchooseE
    have hdrop : ∀ {X : Set M.Face} (hXM : X ∈ Ms), PaCutCross X E →
        ¬ InCycleSpanLe G K₀ (primalBoundaryVec M (X ∩ E)) →
        ¬ InCycleSpanLe G mE (primalBoundaryVec M (X ∪ E)) →
        X ∩ E ∈ Ms ∧ ν (X ∩ E) < ν X := by
      intro X hXM hcrXE hXE_not hXUE_not
      obtain ⟨hXE_fin, hXUE_fin, hsubm⟩ := paEdgeBdy_submodular hXM.1.1 hE_min.1
      have hXE_sep : X ∩ E ∈ SepSet := ⟨hXE_fin, hXE_not⟩
      have hXE_ge : k ≤ ((dualGraph M).paEdgeBdy (X ∩ E)).ncard := hk_min _ hXE_sep
      have hXUE_ge : ((dualGraph M).paEdgeBdy E).ncard ≤
          ((dualGraph M).paEdgeBdy (X ∪ E)).ncard := hE_min.2.2 (X ∪ E) hXUE_fin hXUE_not
      have hXE_M : X ∩ E ∈ Ms := ⟨hXE_sep, by have := hXM.2; omega⟩
      have hss : {F ∈ S.cuts | PaCutCross (X ∩ E) F} ⊂ {F ∈ S.cuts | PaCutCross X F} := by
        refine ⟨fun F ⟨hFS, hcrF⟩ ↦ ⟨hFS,
          cutCrosses_of_cutCrosses_inter_of_nested hcrXE (S.nested F hFS E hES) hcrF⟩, ?_⟩
        intro hle
        obtain ⟨x, hxXE, hxEc⟩ := (hle ⟨hES, hcrXE⟩).2.2.1
        exact hxEc hxXE.2
      exact ⟨hXE_M, Set.ncard_lt_ncard hss (hν_fin X hXM)⟩
    by_cases hU : InCycleSpanLe G mE (primalBoundaryVec M (A₀ ∪ E))
    · have hU_K₀ : InCycleSpanLe G K₀ (primalBoundaryVec M (A₀ ∪ E)) := hU.mono hmE_le
      have h1_not : ¬ InCycleSpanLe G K₀ (primalBoundaryVec M (A₀ᶜ ∩ E)) := by
        intro h1
        apply hA₀M.1.2
        have hEq : E \ A₀ = A₀ᶜ ∩ E := by ext x; simp [and_comm]
        rw [← primalBoundaryVec_union_add_sdiff M A₀ E, hEq]
        exact hU_K₀.add h1
      have h2_not : ¬ InCycleSpanLe G mE (primalBoundaryVec M (A₀ᶜ ∪ E)) := by
        intro h2
        apply hE_min.2.1
        have hEq1 : A₀ᶜ ∪ E = (A₀ \ E)ᶜ := by rw [Set.sdiff_eq, Set.compl_inter, compl_compl]
        rw [hEq1, primalBoundaryVec_compl] at h2
        rw [← primalBoundaryVec_union_add_sdiff M E A₀, Set.union_comm E A₀]
        exact hU.add h2
      have hν_eq : ν A₀ᶜ = ν A₀ := congrArg Set.ncard
        (by ext F; exact and_congr_right fun _ ↦ paCutCross_compl_l A₀ F)
      obtain ⟨hAcE_M, hlt⟩ := hdrop (hMs_compl hA₀M) ((paCutCross_compl_l A₀ E).mpr hcrE)
        h1_not h2_not
      have hmin_ν : ν₀ ≤ ν (A₀ᶜ ∩ E) := Nat.find_min' hνSet_ne ⟨A₀ᶜ ∩ E, hAcE_M, rfl⟩
      have hEq : ν A₀ = ν₀ := hA₀ν
      omega
    · obtain ⟨hAE_M, hlt⟩ := hdrop hA₀M hcrE hAE_not hU
      have hmin_ν : ν₀ ≤ ν (A₀ ∩ E) := Nat.find_min' hνSet_ne ⟨A₀ ∩ E, hAE_M, rfl⟩
      have hEq : ν A₀ = ν₀ := hA₀ν
      omega
  let N : Set (Set M.Face) := {A ∈ Ms | ∀ E ∈ S.cuts, ¬ PaCutCross A E}
  have hN_ne : N.Nonempty := by
    refine ⟨A₀, hA₀M, fun E hES hcr ↦ ?_⟩
    have hpos : 0 < ν A₀ := (Set.ncard_pos (hν_fin A₀ hA₀M)).mpr ⟨E, hES, hcr⟩
    have hEq : ν A₀ = ν₀ := hA₀ν
    omega
  have hN_compl : ∀ {A : Set M.Face}, A ∈ N → Aᶜ ∈ N := fun {A} ⟨hAM, hnest⟩ ↦
    ⟨hMs_compl hAM, fun E hES hcr ↦ hnest E hES ((paCutCross_compl_l A E).mp hcr)⟩
  have hN_smul : ∀ (g : orientPresAut M) {A : Set M.Face}, A ∈ N → (g • ·) '' A ∈ N := by
    rintro g A ⟨hAM, hnest⟩
    refine ⟨hMs_smul g hAM, fun E hES hcr ↦ ?_⟩
    let E' := (g⁻¹ • ·) '' E
    have hE'S : E' ∈ S.cuts := hinv g⁻¹ hES
    have hcr' : PaCutCross A E' := by
      have hsm := (cutCrosses_image_iff g⁻¹ ((g • ·) '' A) E).mpr hcr
      have hEqA : (g⁻¹ • ·) '' ((g • ·) '' A) = A := by ext x; simp [Set.mem_image]
      rwa [hEqA] at hsm
    exact hnest E' hE'S hcr'
  have hμ_fin : ∀ A ∈ N, {B ∈ N | PaCutCross A B}.Finite := fun A hA ↦
    (finite_bonds_crossing hconn_d (hMs_bond hA.1) k).subset
      (fun B ⟨hBN, hcr⟩ ↦ ⟨hMs_bond hBN.1, hBN.1.2.le, hcr⟩)
  let μ (A : Set M.Face) : ℕ := {B ∈ N | PaCutCross A B}.ncard
  let μSet : Set ℕ := {n : ℕ | ∃ A ∈ N, μ A = n}
  have hμSet_ne : μSet.Nonempty := by obtain ⟨A, hA⟩ := hN_ne; exact ⟨μ A, A, hA, rfl⟩
  let m : ℕ := Nat.find hμSet_ne
  obtain ⟨A, hAN, hAμ⟩ := Nat.find_spec hμSet_ne
  have hm_min : ∀ B ∈ N, m ≤ μ B := fun B hB ↦ Nat.find_min' hμSet_ne ⟨B, hB, rfl⟩
  let Nstar : Set (Set M.Face) := {B ∈ N | μ B = m}
  have hA_star : A ∈ Nstar := ⟨hAN, hAμ⟩
  have hμ_compl : ∀ B : Set M.Face, μ Bᶜ = μ B := fun B ↦
    congrArg Set.ncard (by ext C; exact and_congr_right fun _ ↦ paCutCross_compl_l B C)
  have hμ_smul : ∀ (g : orientPresAut M) (B : Set M.Face), μ ((g • ·) '' B) = μ B := fun g B ↦ by
    have hEq : {C ∈ N | PaCutCross ((g • ·) '' B) C} =
        ((g • ·) '' ·) '' {C ∈ N | PaCutCross B C} := by
      ext C
      constructor
      · rintro ⟨hCN, hcr⟩
        refine ⟨(g⁻¹ • ·) '' C, ⟨hN_smul g⁻¹ hCN, ?_⟩, by ext x; simp [Set.mem_image]⟩
        have hsm := (cutCrosses_image_iff g⁻¹ ((g • ·) '' B) C).mpr hcr
        have hEqB : (g⁻¹ • ·) '' ((g • ·) '' B) = B := by ext x; simp [Set.mem_image]
        rwa [hEqB] at hsm
      · rintro ⟨C', ⟨hC'N, hcr⟩, rfl⟩
        exact ⟨hN_smul g hC'N, (cutCrosses_image_iff g B C').mpr hcr⟩
    rw [show μ ((g • ·) '' B) = {C ∈ N | PaCutCross ((g • ·) '' B) C}.ncard from rfl, hEq]
    have hinj : Function.Injective (fun C : Set M.Face ↦ (g • ·) '' C) := fun C₁ C₂ h ↦ by
      ext x
      have := Set.ext_iff.mp h (g • x)
      simp only [Set.mem_image, (MulAction.injective g).eq_iff, exists_eq_right] at this
      exact this
    exact Set.ncard_image_of_injective _ hinj
  have hNstar_nested : ∀ B₁ ∈ Nstar, ∀ B₂ ∈ Nstar, ¬ PaCutCross B₁ B₂ := by
    intro B₁ hB₁ B₂ hB₂ hcr
    have hcontra_opp : ∀ {X Y : Set M.Face} (hXN : X ∈ N) (hYN : Y ∈ N),
        μ X = m → μ Y = m → PaCutCross X Y →
        X ∩ Y ∈ SepSet → Xᶜ ∩ Yᶜ ∈ SepSet → False := by
      intro X Y hXN hYN hXμ hYμ hcrXY h1sep h2sep
      obtain ⟨hXY_fin, hXUY_fin, hsubm⟩ := paEdgeBdy_submodular hXN.1.1.1 hYN.1.1.1
      have h1ge : k ≤ ((dualGraph M).paEdgeBdy (X ∩ Y)).ncard := hk_min _ h1sep
      have h2ge : k ≤ ((dualGraph M).paEdgeBdy (Xᶜ ∩ Yᶜ)).ncard := hk_min _ h2sep
      have hEq_compl : Xᶜ ∩ Yᶜ = (X ∪ Y)ᶜ := (Set.compl_union X Y).symm
      have h2ge' : k ≤ ((dualGraph M).paEdgeBdy (X ∪ Y)).ncard := by
        rwa [hEq_compl, paEdgeBdy_compl] at h2ge
      have hXcard := hXN.1.2
      have hYcard := hYN.1.2
      have h1M : X ∩ Y ∈ Ms := ⟨h1sep, by omega⟩
      have h2M : Xᶜ ∩ Yᶜ ∈ Ms := ⟨h2sep, by rw [hEq_compl, paEdgeBdy_compl]; omega⟩
      have h1N : X ∩ Y ∈ N := ⟨h1M, fun E hES ↦
        (not_cutCrosses_inter_of_not_cross hcrXY (hXN.2 E hES) (hYN.2 E hES)).1⟩
      have h2N : Xᶜ ∩ Yᶜ ∈ N := ⟨h2M, fun E hES ↦
        (not_cutCrosses_inter_of_not_cross hcrXY (hXN.2 E hES) (hYN.2 E hES)).2⟩
      have hlt := ncard_cross_opposite_corners_lt (ℱ := N) (fun _ h ↦ hN_compl h)
        hXN hYN hcrXY (hμ_fin X hXN) (hμ_fin Y hYN) (hμ_fin (X ∩ Y) h1N) (hμ_fin (Xᶜ ∩ Yᶜ) h2N)
      have hle1 : m ≤ μ (X ∩ Y) := hm_min _ h1N
      have hle2 : m ≤ μ (Xᶜ ∩ Yᶜ) := hm_min _ h2N
      change μ (X ∩ Y) + μ (Xᶜ ∩ Yᶜ) + 4 ≤ μ X + μ Y at hlt
      omega
    have hchooseY : ∃ Y ∈ Nstar, PaCutCross B₁ Y ∧
        ¬ InCycleSpanLe G K₀ (primalBoundaryVec M (B₁ ∩ Y)) := by
      by_cases h1 : InCycleSpanLe G K₀ (primalBoundaryVec M (B₁ ∩ B₂))
      · refine ⟨B₂ᶜ, ⟨hN_compl hB₂.1, by rw [hμ_compl, hB₂.2]⟩,
          (cutCrosses_compl_right B₁ B₂).mpr hcr, fun h2 ↦ hB₁.1.1.1.2 ?_⟩
        rw [← primalBoundaryVec_inter_add_sdiff M B₁ B₂, Set.sdiff_eq]
        exact h1.add h2
      · exact ⟨B₂, hB₂, hcr, h1⟩
    obtain ⟨Y, hYstar, hcrY, h1not⟩ := hchooseY
    by_cases hU : InCycleSpanLe G K₀ (primalBoundaryVec M (B₁ ∪ Y))
    · have h1f : ((dualGraph M).paEdgeBdy (B₁ ∩ Yᶜ)).Finite :=
        (paEdgeBdy_submodular hB₁.1.1.1.1 (hMs_compl hYstar.1.1).1.1).1
      have h2f : ((dualGraph M).paEdgeBdy (B₁ᶜ ∩ Yᶜᶜ)).Finite := by
        rw [compl_compl]
        exact (paEdgeBdy_submodular (hMs_compl hB₁.1.1).1.1 hYstar.1.1.1.1).1
      have h1sep : B₁ ∩ Yᶜ ∈ SepSet := ⟨h1f, fun hs ↦ by
        apply hYstar.1.1.1.2
        rw [← primalBoundaryVec_union_add_sdiff M Y B₁, Set.union_comm Y B₁, Set.sdiff_eq]
        exact hU.add hs⟩
      have h2sep : B₁ᶜ ∩ Yᶜᶜ ∈ SepSet := ⟨h2f, fun hs ↦ by
        rw [compl_compl] at hs
        apply hB₁.1.1.1.2
        have hEq : Y \ B₁ = B₁ᶜ ∩ Y := by ext x; simp [and_comm]
        rw [← primalBoundaryVec_union_add_sdiff M B₁ Y, hEq]
        exact hU.add hs⟩
      exact hcontra_opp hB₁.1 (hN_compl hYstar.1) hB₁.2 (by rw [hμ_compl, hYstar.2])
        ((cutCrosses_compl_right B₁ Y).mpr hcrY) h1sep h2sep
    · obtain ⟨h1f, h2f, _⟩ := paEdgeBdy_submodular hB₁.1.1.1.1 hYstar.1.1.1.1
      have hEq : B₁ᶜ ∩ Yᶜ = (B₁ ∪ Y)ᶜ := (Set.compl_union B₁ Y).symm
      have h2sep : B₁ᶜ ∩ Yᶜ ∈ SepSet :=
        ⟨by rw [hEq, paEdgeBdy_compl]; exact h2f,
         by rw [hEq, primalBoundaryVec_compl]; exact hU⟩
      exact hcontra_opp hB₁.1 hYstar.1 hB₁.2 hYstar.2 hcrY ⟨h1f, h1not⟩ h2sep
  let orbA : Set (Set M.Face) :=
    {C : Set M.Face | ∃ g : orientPresAut M, C = (g • ·) '' A ∨ C = (g • ·) '' Aᶜ}
  have horbA_sub : orbA ⊆ Nstar := by
    rintro C ⟨g, rfl | rfl⟩
    · exact ⟨hN_smul g hA_star.1, by rw [hμ_smul, hA_star.2]⟩
    · exact ⟨hN_smul g (hN_compl hA_star.1), by rw [hμ_smul, hμ_compl, hA_star.2]⟩
  have hA_notS : A ∉ S.cuts := fun hAS ↦ by
    have hle := hK₀ A hAS
    have hlt : K₀ < k := by
      by_contra h
      exact hAN.1.1.2 (mem_inCycleSpanLe_of_ncard_le M hno_loop hno_multi hAN.1.1.1
        (hAN.1.2.le.trans (not_lt.mp h)))
    have := hAN.1.2
    omega
  have horbA_disj : Disjoint orbA S.cuts := by
    rw [Set.disjoint_left]
    rintro C ⟨g, rfl | rfl⟩ hCS
    · have h1 : (g⁻¹ • ·) '' ((g • ·) '' A) ∈ S.cuts := hinv g⁻¹ hCS
      have hEq : (g⁻¹ • ·) '' ((g • ·) '' A) = A := by ext x; simp [Set.mem_image]
      exact hA_notS (hEq ▸ h1)
    · have h1 : (g⁻¹ • ·) '' ((g • ·) '' Aᶜ) ∈ S.cuts := hinv g⁻¹ hCS
      have hEq : (g⁻¹ • ·) '' ((g • ·) '' Aᶜ) = Aᶜ := by ext x; simp [Set.mem_image]
      exact hA_notS (compl_compl A ▸ S.compl_mem Aᶜ (hEq ▸ h1))
  have hS'_bond : ∀ C ∈ S.cuts ∪ orbA, (dualGraph M).IsBond C := by
    rintro C (hC | hC)
    · exact hbond C hC
    · exact hMs_bond (horbA_sub hC).1.1
  have hS'_card : ∀ C ∈ S.cuts ∪ orbA, ((dualGraph M).paEdgeBdy C).ncard ≤ max K₀ k := by
    rintro C (hC | hC)
    · exact (hK₀ C hC).trans (le_max_left _ _)
    · exact (horbA_sub hC).1.1.2.le.trans (le_max_right _ _)
  let S' : NestedCuts M.Face :=
    { cuts := S.cuts ∪ orbA
      proper := fun C hC ↦ ⟨(hS'_bond C hC).1, (hS'_bond C hC).2.1⟩
      compl_mem := by
        rintro C (hC | ⟨g, rfl | rfl⟩)
        · exact Or.inl (S.compl_mem C hC)
        · exact Or.inr ⟨g, Or.inr (image_smul_compl g A)⟩
        · exact Or.inr ⟨g, Or.inl (by rw [image_smul_compl, compl_compl])⟩
      nested := by
        rintro C₁ (h1 | h1) C₂ (h2 | h2)
        · exact S.nested C₁ h1 C₂ h2
        · exact fun hcr ↦ (horbA_sub h2).1.2 C₁ h1 hcr.symm
        · exact (horbA_sub h1).1.2 C₂ h2
        · exact hNstar_nested C₁ (horbA_sub h1) C₂ (horbA_sub h2)
      sep_finite := fun x y ↦
        (finite_bonds_separating_vertices hconn_d x y (max K₀ k)).subset
          (fun C ⟨hC, hx, hy⟩ ↦ ⟨hS'_bond C hC, hx, hy, hS'_card C hC⟩) }
  have hinv' : ∀ (g : orientPresAut M) {C : Set M.Face}, C ∈ S'.cuts → (g • ·) '' C ∈ S'.cuts := by
    rintro g C (hC | ⟨h, rfl | rfl⟩)
    · exact Or.inl (hinv g hC)
    · refine Or.inr ⟨g * h, Or.inl ?_⟩; ext x; simp [mul_smul, Set.mem_image]
    · refine Or.inr ⟨g * h, Or.inr ?_⟩; ext x; simp [mul_smul, Set.mem_image]
  let _ : MulAction (orientPresAut M) S.UnorientedCut := S.unorientedAction hinv
  let _ : MulAction (orientPresAut M) S'.UnorientedCut := S'.unorientedAction hinv'
  let emb : S.UnorientedCut → S'.UnorientedCut :=
    Quotient.map (fun C : S.cuts ↦ (⟨C.1, Or.inl C.2⟩ : S'.cuts)) (fun _ _ h ↦ h)
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn with | _ C₁ =>
    induction q₂ using Quotient.inductionOn with | _ C₂ =>
    change Quotient.mk S'.unorientedSetoid ⟨C₁.1, Or.inl C₁.2⟩ =
      Quotient.mk S'.unorientedSetoid ⟨C₂.1, Or.inl C₂.2⟩ at hEq
    exact Quotient.sound (s := S.unorientedSetoid)
      (Quotient.exact (s := S'.unorientedSetoid) hEq)
  have hemb_smul : ∀ (g : orientPresAut M) (q : S.UnorientedCut), emb (g • q) = g • emb q := by
    intro g q; induction q using Quotient.inductionOn with | _ C => rfl
  let rS : Setoid S.UnorientedCut := MulAction.orbitRel (orientPresAut M) S.UnorientedCut
  let rS' : Setoid S'.UnorientedCut := MulAction.orbitRel (orientPresAut M) S'.UnorientedCut
  let uA : S'.UnorientedCut :=
    Quotient.mk S'.unorientedSetoid ⟨A, Or.inr ⟨1, Or.inl (by ext x; simp)⟩⟩
  let qA : Quotient rS' := Quotient.mk rS' uA
  let toOrb : Option (Quotient rS) → Quotient rS'
    | none => qA
    | some q => Quotient.map (sa := rS) (sb := rS') emb (fun a b hab ↦ by
        obtain ⟨g, hg⟩ := hab
        exact ⟨g, by dsimp only at hg; change g • emb b = emb a; rw [← hemb_smul, hg]⟩) q
  have hdisj_orbit : ∀ {C : Set M.Face} (_ : C ∈ S.cuts) (g : orientPresAut M),
      (g • ·) '' C ≠ A ∧ (g • ·) '' C ≠ Aᶜ := by
    intro C hCS g
    have hpull : ∀ {B : Set M.Face}, (g • ·) '' C = B → C = (g⁻¹ • ·) '' B := fun h ↦ by
      ext x
      simp only [Set.mem_image]
      constructor
      · intro hx; exact ⟨g • x, h ▸ ⟨x, hx, rfl⟩, inv_smul_smul g x⟩
      · rintro ⟨y, hyB, rfl⟩
        rw [← h] at hyB; obtain ⟨z, hz, hEq⟩ := hyB
        rw [← hEq, inv_smul_smul]; exact hz
    exact ⟨fun h ↦ Set.disjoint_left.mp horbA_disj ⟨g⁻¹, Or.inl (hpull h)⟩ hCS,
      fun h ↦ Set.disjoint_left.mp horbA_disj ⟨g⁻¹, Or.inr (hpull h)⟩ hCS⟩
  have htoOrb_bij : Function.Bijective toOrb := by
    constructor
    · rintro (_ | q₁) (_ | q₂) hEq
      · rfl
      · exfalso
        induction q₂ using Quotient.inductionOn with | _ u₂ =>
        induction u₂ using Quotient.inductionOn with | _ C₂ =>
        have hEq' : Quotient.mk rS' uA =
            Quotient.mk rS' (Quotient.mk S'.unorientedSetoid ⟨C₂.1, Or.inl C₂.2⟩) := hEq
        obtain ⟨g, hg⟩ := Quotient.exact (s := rS') hEq'
        have hg' : Quotient.mk S'.unorientedSetoid ⟨(g • ·) '' C₂.1, _⟩ = uA := hg
        rcases Quotient.exact (s := S'.unorientedSetoid) hg' with h | h
        · exact (hdisj_orbit C₂.2 g).1 h
        · exact (hdisj_orbit C₂.2 g).2 h
      · exfalso
        induction q₁ using Quotient.inductionOn with | _ u₁ =>
        induction u₁ using Quotient.inductionOn with | _ C₁ =>
        have hEq' : Quotient.mk rS' uA =
            Quotient.mk rS' (Quotient.mk S'.unorientedSetoid ⟨C₁.1, Or.inl C₁.2⟩) := hEq.symm
        obtain ⟨g, hg⟩ := Quotient.exact (s := rS') hEq'
        have hg' : Quotient.mk S'.unorientedSetoid ⟨(g • ·) '' C₁.1, _⟩ = uA := hg
        rcases Quotient.exact (s := S'.unorientedSetoid) hg' with h | h
        · exact (hdisj_orbit C₁.2 g).1 h
        · exact (hdisj_orbit C₁.2 g).2 h
      · congr 1
        induction q₁ using Quotient.inductionOn with | _ u₁ =>
        induction q₂ using Quotient.inductionOn with | _ u₂ =>
        have hEq' : Quotient.mk rS' (emb u₁) = Quotient.mk rS' (emb u₂) := hEq
        obtain ⟨g, hg⟩ := Quotient.exact (s := rS') hEq'
        change g • emb u₂ = emb u₁ at hg
        exact Quotient.sound (s := rS) ⟨g, hemb_inj (by rw [hemb_smul]; exact hg)⟩
    · intro q'
      induction q' using Quotient.inductionOn with | _ u' =>
      induction u' using Quotient.inductionOn with | _ C' =>
      rcases C'.2 with hCS | ⟨g, hEq | hEq⟩
      · exact ⟨some (Quotient.mk rS (Quotient.mk S.unorientedSetoid ⟨C'.1, hCS⟩)), rfl⟩
      · refine ⟨none, Quotient.sound (s := rS') ⟨g⁻¹, ?_⟩⟩
        change Quotient.mk S'.unorientedSetoid ⟨(g⁻¹ • ·) '' C'.1, _⟩ = uA
        apply Quotient.sound (s := S'.unorientedSetoid); left
        change (g⁻¹ • ·) '' C'.1 = A
        rw [hEq]; ext x; simp [Set.mem_image]
      · refine ⟨none, Quotient.sound (s := rS') ⟨g⁻¹, ?_⟩⟩
        change Quotient.mk S'.unorientedSetoid ⟨(g⁻¹ • ·) '' C'.1, _⟩ = uA
        apply Quotient.sound (s := S'.unorientedSetoid); right
        change (g⁻¹ • ·) '' C'.1 = Aᶜ
        rw [hEq]; ext x; simp [Set.mem_image]
  let eOrb := Equiv.ofBijective toOrb htoOrb_bij
  have hfin' : @Finite (@MulAction.orbitRel.Quotient (orientPresAut M) S'.UnorientedCut _
      (S'.unorientedAction hinv')) := Finite.of_equiv _ eOrb
  let _ : Fintype (@MulAction.orbitRel.Quotient (orientPresAut M) S.UnorientedCut _
      (S.unorientedAction hinv)) := Fintype.ofFinite _
  have hcard' : @Nat.card (@MulAction.orbitRel.Quotient (orientPresAut M) S'.UnorientedCut _
      (S'.unorientedAction hinv')) = r + 1 := by
    rw [← Nat.card_congr eOrb, Nat.card_eq_fintype_card, Fintype.card_option]
    have hprev : Fintype.card (Quotient rS) = r := by
      rw [← Nat.card_eq_fintype_card]; exact hcard_orb
    omega
  refine ⟨S', max K₀ k, hS'_bond, hS'_card, ?_, hinv', hfin', hcard'⟩
  rintro C (hC | hC)
  · obtain ⟨mC, hmC_le, hC_min⟩ := hminDual C hC
    exact ⟨mC, hmC_le.trans (le_max_left _ _), hC_min⟩
  · exact ⟨K₀, le_max_left _ _, hMs_min (horbA_sub hC).1.1⟩

/-- **Bounded cycle-space generation for canonical planar maps**: if `M` is a canonical rotation
map of a connected locally finite graph `G` whose orientation-preserving automorphism group acts
quasi-transitively on `V`, and `M` has no dual loops, no parallel dual edges, and satisfies
$\mathbb{F}_2$ dual cycle separation, then the cycle space of `G` is generated by closed walks of
bounded length. -/
theorem exists_cycleSpaceGeneratedLe_of_canonicalMap (M : RotationMap G) [G.LocallyFinite]
    (hconn : G.Connected) [Nonempty G.Dart]
    (hqt_act : G.IsQuasiTransitiveAction (orientPresAut M))
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (hdual_sep : ∀ {u : V} (c : G.Walk u u), ∃ U : Set M.Face, ∀ d : G.Dart,
      walkEdgeParity c d.edge = 1 ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U)) :
    ∃ L : ℕ, G.CycleSpaceGeneratedLe L := by
  classical
  have hconn_d : (dualGraph M).Connected := dualGraph_connected M hconn
  let _ : Nonempty M.Face := hconn_d.nonempty
  let _ : Finite (MulAction.orbitRel.Quotient (orientPresAut M) V) := hqt_act.1
  let _ : Finite (MulAction.orbitRel.Quotient (orientPresAut M) M.Face) := finite_faceOrbits M
  let _ : Finite (EdgeOrbits (dualGraph M) (orientPresAut M)) :=
    finite_dualEdgeOrbits M hno_loop hno_multi
  by_contra hnotGen
  push Not at hnotGen
  let Bmax : ℕ := masterCutOrbitBound (dualGraph M) (orientPresAut M) (incidentFacesFinset M)
  have hstage : ∀ r : ℕ, ∃ (S : NestedCuts M.Face) (K₀ : ℕ), IsGoodDualStage M S r K₀ := by
    intro r
    induction r with
    | zero =>
      let S₀ : NestedCuts M.Face :=
        { cuts := ∅
          proper := fun _ h ↦ h.elim
          compl_mem := fun _ h ↦ h.elim
          nested := fun _ h ↦ h.elim
          sep_finite := fun _ _ ↦ Set.finite_empty.subset (fun _ h ↦ h.1) }
      have hinv₀ : ∀ (g : orientPresAut M) {A : Set M.Face},
          A ∈ S₀.cuts → (g • ·) '' A ∈ S₀.cuts := fun _ _ h ↦ h.elim
      have hemp_unor : IsEmpty S₀.UnorientedCut :=
        ⟨fun q ↦ Quotient.inductionOn q fun A ↦ A.2.elim⟩
      have hemp_orb : IsEmpty (@MulAction.orbitRel.Quotient (orientPresAut M) S₀.UnorientedCut _
          (S₀.unorientedAction hinv₀)) :=
        ⟨fun q ↦ Quotient.inductionOn q fun u ↦ hemp_unor.false u⟩
      let _ : Fintype (@MulAction.orbitRel.Quotient (orientPresAut M) S₀.UnorientedCut _
          (S₀.unorientedAction hinv₀)) := Fintype.ofIsEmpty
      exact ⟨S₀, 0, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
        hinv₀, inferInstance, Nat.card_eq_fintype_card.trans Fintype.card_eq_zero⟩
    | succ r ih =>
      obtain ⟨S, K₀, hS⟩ := ih
      exact exists_next_goodDualStage M hconn_d hno_loop hno_multi hdual_sep hS (hnotGen K₀)
  obtain ⟨S, K₀, hbond, _, _, hinv, hfin_orb, hcard_orb⟩ := hstage (Bmax + 1)
  have hle := NestedCuts.card_unorientedCut_orbits_le (H := dualGraph M) (U := M.Face) (X := V)
    (Γ := orientPresAut M) hconn_d (incidentFacesFinset M) (mem_incidentFacesFinset_smul_iff M)
    S hinv hfin_orb (dual_emptyVertex_witness M hconn_d hno_loop hno_multi hdual_sep S hbond)
  change @Nat.card (@MulAction.orbitRel.Quotient (orientPresAut M) S.UnorientedCut _
    (S.unorientedAction hinv)) ≤ Bmax at hle
  omega

end DualUncrossing

section MainAccessibility

variable {V : Type u}

/-- Every 3-vertex-connected, locally finite, quasi-transitive, Wagner-planar graph is
vertex-accessible. -/
theorem isVertexAccessible_of_threeConnected_isWagnerPlanar {G : SimpleGraph V}
    [G.LocallyFinite] (h3 : G.IsVertexConnected 3) (hqt : G.IsQuasiTransitive)
    (hplan : G.IsWagnerPlanar) : G.IsVertexAccessible := by
  by_cases hinf : Infinite V
  · have hconn : G.Connected := by
      have hpre : (G.induce (∅ : Set V)ᶜ).Preconnected :=
        ((isVertexConnected_iff (G := G) (k := 3)).mp h3).2 (by simp)
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨p⟩ := hpre ⟨u, Set.notMem_empty u⟩ ⟨v, Set.notMem_empty v⟩
      exact (p.map (Embedding.induce (∅ : Set V)ᶜ).toHom).reachable
    let _ : Nonempty G.Dart := by
      obtain ⟨v⟩ := hconn.nonempty
      obtain ⟨w₁, _, _, _, _, _, hvw₁, _, _⟩ :=
        exists_three_neighbors_of_isVertexConnected_three h3 v
      exact ⟨⟨(v, w₁), hvw₁⟩⟩
    obtain ⟨M, hcanon, hno_loop, hno_multi, hdual_sep⟩ := exists_canonical_rotationMap h3 hplan
    have hqt_act : G.IsQuasiTransitiveAction (orientPresAut M) :=
      orientPresAut_isQuasiTransitiveAction M hqt hcanon
    obtain ⟨L, hgen⟩ := exists_cycleSpaceGeneratedLe_of_canonicalMap M hconn hqt_act
      hno_loop hno_multi hdual_sep
    exact isVertexAccessible_of_cycleSpace_generated_le hconn (orientPresAut M) hqt_act hgen
  · have _ : Finite V := not_infinite_iff_finite.mp hinf
    have _ : IsEmpty G.GraphEnd := isEmpty_graphEnd_of_finite G
    exact ⟨0, fun ω₁ _ _ ↦ (IsEmpty.false ω₁).elim⟩

/-- **Complete proof of the Dunwoody–Hamann planar accessibility theorem**: every locally finite,
quasi-transitive, Wagner-planar simple graph is vertex-accessible. -/
theorem dunwoody_isVertexAccessible_of_isWagnerPlanar_proof (G : SimpleGraph V)
    [G.LocallyFinite] (hqt : G.IsQuasiTransitive) (hplan : G.IsWagnerPlanar) :
    G.IsVertexAccessible := by
  refine isVertexAccessible_of_forall_connectedComponent hqt fun c ↦ ?_
  let _ : (G.induce c.supp).LocallyFinite := paLocFinInduce c.supp
  have hconn_c : (G.induce c.supp).Connected := connected_induce_paComp c
  have hqt_c : (G.induce c.supp).IsQuasiTransitive := hqt.connectedComponent_isQuasiTransitive c
  have hplan_c : (G.induce c.supp).IsWagnerPlanar := hplan.induce c.supp
  refine isVertexAccessible_of_forall_isBlock_twoConnected hconn_c hqt_c fun B hB h2 ↦ ?_
  let _ : ((G.induce c.supp).induce B).LocallyFinite := paLocFinInduce B
  have hqt_B : ((G.induce c.supp).induce B).IsQuasiTransitive := hB.isQuasiTransitive hqt_c
  have hplan_B : ((G.induce c.supp).induce B).IsWagnerPlanar := hplan_c.induce B
  refine isVertexAccessible_of_forall_torso_threeConnected h2 hqt_B fun T hT h3 ↦ ?_
  let _ : (((G.induce c.supp).induce B).torsoGraph T).LocallyFinite :=
    locallyFiniteTorsoGraph h2 T
  exact isVertexAccessible_of_threeConnected_isWagnerPlanar h3
    (hT.isQuasiTransitive_torsoGraph h2 hqt_B) (hplan_B.torsoGraph h2 hT)

end MainAccessibility

end SimpleGraph
