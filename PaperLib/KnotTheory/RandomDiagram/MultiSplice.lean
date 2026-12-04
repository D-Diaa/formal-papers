module

public import PaperLib.KnotTheory.RandomDiagram.PatternOccurrence

import PaperLib.KnotTheory.RandomDiagram.Splicing

/-!
# Kesten–Madras Multi-Edge Tangle Splicing and Cut-Submodularity Rigidity

This module develops the simultaneous multi-edge tangle-splicing and occurrence-counting machinery
underlying Chapman's pattern theorem on `TauCeti.PDCode`:
* the set `posGoodDarts D rD` of positive-orientation half-edges avoiding the root crossing on both
  endpoints, pairwise edge-disjointness under `D.edgePair`, and the lower bound
  `n ≤ (posGoodDarts D rD).card` for `n ≥ 4`;
* cut-boundary submodularity for crossing subsets, carrier disjointness/equality
  (`carrier_eq_or_disjoint_of_isTwoLegPrime`), and tangle-asymmetric carrier uniqueness
  (`eq_of_carrier_eq_of_isTangleAsymmetric`);
* simultaneous `m`-edge splicing `multiSplice D P rP s hs_disj : PDCode (n + k * m)` preserving
  connectivity, planarity, `1`-component count, and reducedness (`multiSplice_ensemble`);
* canonical spliced occurrences `multiSpliceOccurrence`, the occurrence-count upper bound
  `occurrenceCount ≤ m + P.occurrenceCount rP D rD` (`occurrenceCount_multiSplice_le`), and host
  summand + dart-subset recovery under rooted diagram isomorphism (`multiSplice_recovery_iso`).

## Main declarations

* `TauCeti.PDCode.posGoodDarts`, `TauCeti.PDCode.mem_posGoodDarts`,
  `TauCeti.PDCode.edgePair_ne_of_mem_posGoodDarts`, `TauCeti.PDCode.card_posGoodDarts_ge`.
* `TauCeti.PDCode.carrier_eq_or_disjoint_of_isTwoLegPrime`,
  `TauCeti.PDCode.eq_of_carrier_eq_of_isTangleAsymmetric`.
* `TauCeti.PDCode.multiHalfEquiv`, `TauCeti.PDCode.multiSplice`,
  `TauCeti.PDCode.multiSplice_halfEdge`, `TauCeti.PDCode.multiSplice_ensemble`.
* `TauCeti.PDCode.multiSpliceOccurrence`,
  `TauCeti.PDCode.multiSpliceOccurrence_crossingMap_apply`,
  `TauCeti.PDCode.occurrenceCount_multiSplice_le`, `TauCeti.PDCode.multiSplice_recovery_iso`.
-/

public section

open scoped Finset

namespace TauCeti.PDCode

open Equiv Equiv.Perm

section GoodDartsAndCutSubmodularity

/-- Positive-orientation half-edges of `(D, rD)` whose own crossing and paired crossing under
`D.edgePair` both avoid the root crossing `D.crossingIndex rD`. -/
noncomputable def posGoodDarts {n : ℕ} (D : PDCode n) (rD : Fin (4 * n)) :
    Finset (Fin (4 * n)) :=
  Finset.univ.filter fun h ↦
    D.rootedOrientation rD h = true ∧
      D.crossingIndex h ≠ D.crossingIndex rD ∧
      D.crossingIndex (D.edgePair.val h) ≠ D.crossingIndex rD

/-- Membership characterization for `posGoodDarts D rD`. -/
theorem mem_posGoodDarts {n : ℕ} {D : PDCode n} {rD h : Fin (4 * n)} :
    h ∈ posGoodDarts D rD ↔
      D.rootedOrientation rD h = true ∧
        D.crossingIndex h ≠ D.crossingIndex rD ∧
        D.crossingIndex (D.edgePair.val h) ≠ D.crossingIndex rD :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ h))

/-- Distinct elements of `posGoodDarts D rD` lie on distinct undirected edges of `D`: no element
pairs via `D.edgePair` with any element of `posGoodDarts D rD`. -/
theorem edgePair_ne_of_mem_posGoodDarts {n : ℕ} {D : PDCode n}
    (hcc : D.crossingComponentCount = 1) {rD h₁ h₂ : Fin (4 * n)}
    (hh₁ : h₁ ∈ posGoodDarts D rD) (hh₂ : h₂ ∈ posGoodDarts D rD) :
    D.edgePair.val h₁ ≠ h₂ := by
  intro heq
  have ho1 := (mem_posGoodDarts.mp hh₁).1
  have ho2 := (mem_posGoodDarts.mp hh₂).1
  have hop := D.rootedOrientation_edgePair hcc rD h₁
  rw [heq, ho1, ho2] at hop
  exact Bool.noConfusion hop

/-- Every `1`-crossing-component diagram on `n ≥ 4` crossings has at least `n` positive-orientation
non-root-incident half-edges `(posGoodDarts D rD).card ≥ n`. -/
theorem card_posGoodDarts_ge {n : ℕ} (hn : 4 ≤ n) {D : PDCode n}
    (hcc : D.crossingComponentCount = 1) (rD : Fin (4 * n)) :
    n ≤ (posGoodDarts D rD).card := by
  classical
  let v₀ := D.crossingIndex rD
  let B₁ : Finset (Fin (4 * n)) := D.halfEdgesOf {v₀}
  let B₂ : Finset (Fin (4 * n)) := B₁.image D.edgePair.val
  have hB₁ : B₁.card = 4 := by simp [B₁]
  have hB₂ : B₂.card ≤ 4 := le_trans Finset.card_image_le (le_of_eq hB₁)
  have hB_union : (B₁ ∪ B₂).card ≤ 8 := le_trans (Finset.card_union_le B₁ B₂) (by omega)
  let G : Finset (Fin (4 * n)) := Finset.univ \ (B₁ ∪ B₂)
  have hG_card : 4 * n - 8 ≤ G.card := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B₁ ∪ B₂))
    change G.card + (B₁ ∪ B₂).card = (Finset.univ : Finset (Fin (4 * n))).card at hsdiff
    rw [Finset.card_univ, Fintype.card_fin] at hsdiff
    omega
  have hmem_G (h : Fin (4 * n)) :
      h ∈ G ↔ D.crossingIndex h ≠ v₀ ∧ D.crossingIndex (D.edgePair.val h) ≠ v₀ := by
    simp only [G, B₁, B₂, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      D.mem_halfEdgesOf, Finset.mem_singleton, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hp ↦ h2 (D.edgePair.val h) hp (D.edgePair.apply_apply h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx hex ↦ h2 (by rwa [← hex, D.edgePair.apply_apply])⟩⟩
  let G_pos := G.filter fun h ↦ D.rootedOrientation rD h = true
  let G_neg := G.filter fun h ↦ ¬ D.rootedOrientation rD h = true
  have hG_eq : G_pos = posGoodDarts D rD := by
    ext h
    simp only [G_pos, Finset.mem_filter, hmem_G, mem_posGoodDarts, v₀]
    tauto
  have hpart : G_pos.card + G_neg.card = G.card :=
    G.card_filter_add_card_filter_not (fun h ↦ D.rootedOrientation rD h = true)
  have himg : G_neg = G_pos.image D.edgePair.val := by
    ext h
    simp only [G_pos, G_neg, Finset.mem_filter, Finset.mem_image, hmem_G]
    constructor
    · rintro ⟨⟨h1, h2⟩, hno⟩
      refine ⟨D.edgePair.val h, ⟨⟨h2, by rwa [D.edgePair.apply_apply]⟩, ?_⟩,
        D.edgePair.apply_apply h⟩
      rw [D.rootedOrientation_edgePair hcc rD h]
      cases ho : D.rootedOrientation rD h
      · rfl
      · exact absurd ho hno
    · rintro ⟨w, ⟨⟨hw1, hw2⟩, hwo⟩, rfl⟩
      refine ⟨⟨hw2, by rwa [D.edgePair.apply_apply]⟩, ?_⟩
      rw [D.rootedOrientation_edgePair hcc rD w, hwo]
      decide
  have hneg_card : G_neg.card = G_pos.card := by
    rw [himg, Finset.card_image_of_injective _ D.edgePair.val.injective]
  rw [← hG_eq]
  omega

private theorem card_cutBoundary_inter_add_union_le {N : ℕ} (X : PDCode N)
    (A B : Finset (Fin N)) :
    (X.cutBoundary (A ∩ B)).card + (X.cutBoundary (A ∪ B)).card ≤
      (X.cutBoundary A).card + (X.cutBoundary B).card := by
  classical
  have hcard (S : Finset (Fin N)) :
      (X.cutBoundary S).card = ∑ x : Fin (4 * N), if x ∈ X.cutBoundary S then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_univ_mem]
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simp only [X.mem_cutBoundary, Finset.mem_inter, Finset.mem_union]
  by_cases h1 : X.crossingIndex x ∈ A <;>
    by_cases h2 : X.crossingIndex x ∈ B <;>
    by_cases h3 : X.crossingIndex (X.edgePair.val x) ∈ A <;>
    by_cases h4 : X.crossingIndex (X.edgePair.val x) ∈ B <;>
    simp [h1, h2, h3, h4]

private theorem cutBoundary_carrier_subset {k N : ℕ} {P : PDCode k} {rP : Fin (4 * k)}
    {X : PDCode N} {rX : Fin (4 * N)} (ι : PatternOccurrence P rP X rX) :
    X.cutBoundary ι.carrier ⊆ {ι.halfEdgeMap rP, ι.halfEdgeMap (P.edgePair.val rP)} := by
  classical
  intro x hx
  obtain ⟨hx_in, hx_out⟩ := X.mem_cutBoundary.mp hx
  obtain ⟨p, rfl⟩ := ι.mem_range_halfEdgeMap_iff.mpr hx_in
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_contra hnot
  push Not at hnot
  have hint := ι.halfEdgeMap_internal_edge (fun h ↦ hnot.1 (congrArg ι.halfEdgeMap h))
    (fun h ↦ hnot.2 (congrArg ι.halfEdgeMap h))
  rw [hint, PatternOccurrence.crossingIndex_halfEdgeMap] at hx_out
  exact hx_out (ι.mem_carrier_iff.mpr ⟨_, rfl⟩)

private theorem card_cutBoundary_carrier_le_two {k N : ℕ} {P : PDCode k} {rP : Fin (4 * k)}
    {X : PDCode N} {rX : Fin (4 * N)} (ι : PatternOccurrence P rP X rX) :
    (X.cutBoundary ι.carrier).card ≤ 2 := by
  classical
  exact le_trans (Finset.card_le_card (cutBoundary_carrier_subset ι)) Finset.card_le_two

/-- **Cut-submodularity carrier dichotomy (`\label{prop:rd-multisplice-disjointness}`(1))**: in any
connected host diagram `(X, rX)`, any two occurrences `ι₁, ι₂` of a two-leg prime pattern `(P, rP)`
either have identical crossing carriers `ι₁.carrier = ι₂.carrier` or have disjoint crossing
carriers `Disjoint ι₁.carrier ι₂.carrier`. -/
theorem carrier_eq_or_disjoint_of_isTwoLegPrime {k N : ℕ} {P : PDCode k}
    {rP : Fin (4 * k)} (hprime : P.IsTwoLegPrime rP) {X : PDCode N} {rX : Fin (4 * N)}
    (hX_conn : X.toPermutationTriple.IsConnected)
    (ι₁ ι₂ : PatternOccurrence P rP X rX) :
    ι₁.carrier = ι₂.carrier ∨ Disjoint ι₁.carrier ι₂.carrier := by
  classical
  by_cases hdisj : Disjoint ι₁.carrier ι₂.carrier
  · exact .inr hdisj
  left
  by_contra hne
  have hinter_ne : (ι₁.carrier ∩ ι₂.carrier).Nonempty :=
    Finset.not_disjoint_iff_nonempty_inter.mp hdisj
  have hinter_ne_two : ι₁.carrier ∩ ι₂.carrier ≠ ι₂.carrier := fun heq ↦ by
    have hsub : ι₂.carrier ⊆ ι₁.carrier := by
      rw [← heq]; exact Finset.inter_subset_left
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [ι₁.card_carrier, ι₂.card_carrier])).symm
  let U : Finset (Fin k) := Finset.univ.filter fun i ↦ ι₂.crossingMap i ∈ ι₁.carrier
  have hU_ne : U.Nonempty := by
    obtain ⟨v, hv⟩ := hinter_ne
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, rfl⟩ := ι₂.mem_carrier_iff.mp hv2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩⟩
  have hU_not_univ : U ≠ Finset.univ := fun hu ↦ hinter_ne_two <| by
    ext v
    simp only [Finset.mem_inter, and_iff_right_iff_imp]
    intro hv2
    obtain ⟨i, rfl⟩ := ι₂.mem_carrier_iff.mp hv2
    have hi : i ∈ U := hu ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have h3 := (isTwoLegPrime_iff.mp hprime) U hU_ne hU_not_univ
  have himg_sub : (P.internalCutBoundary rP U).image ι₂.halfEdgeMap ⊆
      X.cutBoundary (ι₁.carrier ∩ ι₂.carrier) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp_cut, hp1, hp2⟩ := P.mem_internalCutBoundary.mp hp
    obtain ⟨hp_in, hp_out⟩ := P.mem_cutBoundary.mp hp_cut
    rw [X.mem_cutBoundary, Finset.mem_inter, Finset.mem_inter,
      PatternOccurrence.crossingIndex_halfEdgeMap]
    refine ⟨⟨(Finset.mem_filter.mp hp_in).2, ι₂.mem_carrier_iff.mpr ⟨_, rfl⟩⟩, ?_⟩
    rw [ι₂.halfEdgeMap_internal_edge hp1 hp2, PatternOccurrence.crossingIndex_halfEdgeMap]
    rintro ⟨hw1, _⟩
    exact hp_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩)
  have hcard_ge3 : 3 ≤ (X.cutBoundary (ι₁.carrier ∩ ι₂.carrier)).card := by
    calc 3 ≤ (P.internalCutBoundary rP U).card := h3
      _ = ((P.internalCutBoundary rP U).image ι₂.halfEdgeMap).card :=
            (Finset.card_image_of_injective _ ι₂.halfEdgeMap_injective).symm
      _ ≤ (X.cutBoundary (ι₁.carrier ∩ ι₂.carrier)).card := Finset.card_le_card himg_sub
  have heven := X.even_card_cutBoundary (ι₁.carrier ∩ ι₂.carrier)
  have hcard_ge4 : 4 ≤ (X.cutBoundary (ι₁.carrier ∩ ι₂.carrier)).card := by
    obtain ⟨t, ht⟩ := heven; omega
  have hunion_ne : (ι₁.carrier ∪ ι₂.carrier).Nonempty :=
    hinter_ne.mono Finset.inter_subset_union
  have hunion_not_univ : ι₁.carrier ∪ ι₂.carrier ≠ Finset.univ := fun hu ↦ by
    have hmem : X.crossingIndex rX ∈ ι₁.carrier ∪ ι₂.carrier := hu ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact ι₁.crossingIndex_root_not_mem_carrier h1
    · exact ι₂.crossingIndex_root_not_mem_carrier h2
  have hcard_ge2 : 2 ≤ (X.cutBoundary (ι₁.carrier ∪ ι₂.carrier)).card :=
    X.two_le_card_cutBoundary hX_conn hunion_ne hunion_not_univ
  have hsubmod := card_cutBoundary_inter_add_union_le X ι₁.carrier ι₂.carrier
  have hc1 := card_cutBoundary_carrier_le_two ι₁
  have hc2 := card_cutBoundary_carrier_le_two ι₂
  omega

/-- **Asymmetric carrier uniqueness (`\label{prop:rd-multisplice-disjointness}`(2))**: if `(P, rP)`
is connected and tangle-asymmetric (`P.IsTangleAsymmetric rP`), then any two occurrences `ι₁, ι₂`
in a connected host diagram `(X, rX)` with equal crossing carriers `ι₁.carrier = ι₂.carrier` are
equal (`ι₁ = ι₂`). -/
theorem eq_of_carrier_eq_of_isTangleAsymmetric {k N : ℕ} {P : PDCode k}
    {rP : Fin (4 * k)} (hP_conn : P.toPermutationTriple.IsConnected)
    (hasym : P.IsTangleAsymmetric rP) {X : PDCode N} {rX : Fin (4 * N)}
    (hX_conn : X.toPermutationTriple.IsConnected)
    {ι₁ ι₂ : PatternOccurrence P rP X rX} (hcar : ι₁.carrier = ι₂.carrier) :
    ι₁ = ι₂ := by
  classical
  have hk : 1 ≤ k := by have := hP_conn.ne_zero; omega
  have hrange : ∀ p : Fin (4 * k), ∃ q : Fin (4 * k), ι₂.halfEdgeMap q = ι₁.halfEdgeMap p := by
    intro p
    have hmem : ι₁.halfEdgeMap p ∈ Set.range ι₂.halfEdgeMap := by
      rw [ι₂.mem_range_halfEdgeMap_iff, ← hcar, ← ι₁.mem_range_halfEdgeMap_iff]
      exact ⟨p, rfl⟩
    exact hmem
  let f : Fin (4 * k) → Fin (4 * k) := fun p ↦ (hrange p).choose
  have hf_spec (p : Fin (4 * k)) : ι₂.halfEdgeMap (f p) = ι₁.halfEdgeMap p :=
    (hrange p).choose_spec
  have hf_inj : Function.Injective f := fun p₁ p₂ h ↦
    ι₁.halfEdgeMap_injective ((hf_spec p₁).symm.trans
      ((congrArg ι₂.halfEdgeMap h).trans (hf_spec p₂)))
  let ψ : Perm (Fin (4 * k)) := Equiv.ofBijective f ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
  have hψ_spec (p : Fin (4 * k)) : ι₂.halfEdgeMap (ψ p) = ι₁.halfEdgeMap p := hf_spec p
  have hcr_range : ∀ i : Fin k, ∃ j : Fin k, ι₂.crossingMap j = ι₁.crossingMap i := by
    intro i
    have hmem : ι₁.crossingMap i ∈ ι₂.carrier := by
      rw [← hcar]; exact ι₁.mem_carrier_iff.mpr ⟨i, rfl⟩
    exact ι₂.mem_carrier_iff.mp hmem
  let σ₀ : Fin k → Fin k := fun i ↦ (hcr_range i).choose
  have hσ₀_spec (i : Fin k) : ι₂.crossingMap (σ₀ i) = ι₁.crossingMap i := (hcr_range i).choose_spec
  have hσ₀_inj : Function.Injective σ₀ := fun i₁ i₂ h ↦
    ι₁.crossingMap.injective ((hσ₀_spec i₁).symm.trans
      ((congrArg ι₂.crossingMap h).trans (hσ₀_spec i₂)))
  let σ : Perm (Fin k) := Equiv.ofBijective σ₀ ⟨hσ₀_inj, Finite.surjective_of_injective hσ₀_inj⟩
  have hσ_spec (i : Fin k) : ι₂.crossingMap (σ i) = ι₁.crossingMap i := hσ₀_spec i
  let θ : Fin k → Fin 4 := fun i ↦ ι₁.slotShift i - ι₂.slotShift (σ i)
  have hψ_act (i : Fin k) (q : Fin 4) :
      ψ (P.crossing i q) = P.crossing (σ i) ((if true then q else -q) + θ i) := by
    apply ι₂.halfEdgeMap_injective
    rw [hψ_spec, ι₁.halfEdgeMap_crossing, ι₂.halfEdgeMap_crossing, hσ_spec]
    congr 1
    simp only [θ, ↓reduceIte, add_assoc, sub_add_cancel]
  have hψ_bdry (p : Fin (4 * k)) (hp : p = rP ∨ p = P.edgePair.val rP) :
      ψ p = rP ∨ ψ p = P.edgePair.val rP := by
    have hcut : ι₁.halfEdgeMap p ∈ X.cutBoundary ι₂.carrier := by
      rw [← hcar, X.mem_cutBoundary, PatternOccurrence.crossingIndex_halfEdgeMap]
      refine ⟨ι₁.mem_carrier_iff.mpr ⟨_, rfl⟩, ?_⟩
      rcases hp with rfl | rfl
      · exact ι₁.crossingIndex_edgePair_halfEdgeMap_root_not_mem_carrier hX_conn
      · exact ι₁.crossingIndex_edgePair_halfEdgeMap_edgePair_root_not_mem_carrier hX_conn
    have hmem := cutBoundary_carrier_subset ι₂ hcut
    rw [← hψ_spec, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.imp (fun h ↦ ι₂.halfEdgeMap_injective h) (fun h ↦ ι₂.halfEdgeMap_injective h)
  have hψ_int (p : Fin (4 * k)) (hp1 : p ≠ rP) (hp2 : p ≠ P.edgePair.val rP) :
      ψ (P.edgePair.val p) = P.edgePair.val (ψ p) := by
    have hψ_root_set : ({rP, P.edgePair.val rP} : Finset (Fin (4 * k))).image ψ =
        {rP, P.edgePair.val rP} := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        exact hψ_bdry w hw
      · rw [Finset.card_image_of_injective _ ψ.injective]
    have hψp_not : ψ p ∉ ({rP, P.edgePair.val rP} : Finset (Fin (4 * k))) := by
      rw [← hψ_root_set, Finset.mem_image]
      rintro ⟨w, hw, heq⟩
      have hpw : w = p := ψ.injective heq
      subst hpw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.elim hp1 hp2
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hψp_not
    apply ι₂.halfEdgeMap_injective
    rw [hψ_spec, ← ι₁.halfEdgeMap_internal_edge hp1 hp2, ← hψ_spec,
      ι₂.halfEdgeMap_internal_edge hψp_not.1 hψp_not.2]
  have hψ_over (p : Fin (4 * k)) :
      P.halfEdgeIsOver (ψ p) = if true then P.halfEdgeIsOver p else !P.halfEdgeIsOver p := by
    simp only [↓reduceIte, ← ι₂.halfEdgeMap_over (ψ p), hψ_spec, ι₁.halfEdgeMap_over]
  have hψ_one : ψ = 1 :=
    (isTangleAsymmetric_def P rP ▸ hasym) ψ σ true θ hψ_act hψ_bdry hψ_int hψ_over
  have hh0 : ι₁.halfEdgeMap ⟨0, by omega⟩ = ι₂.halfEdgeMap ⟨0, by omega⟩ := by
    have hs := hψ_spec ⟨0, by omega⟩
    rw [hψ_one, Perm.one_apply] at hs
    exact hs.symm
  exact PatternOccurrence.eq_of_halfEdgeMap_eq hP_conn hh0

end GoodDartsAndCutSubmodularity

section SimultaneousMultiSplice

private def multiCrossEquiv (n m k : ℕ) : Fin n ⊕ (Fin m × Fin k) ≃ Fin (n + k * m) :=
  (Equiv.sumCongr (Equiv.refl (Fin n))
    ((Equiv.prodComm (Fin m) (Fin k)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Canonical half-edge bijection identifying `Fin (4 * n) ⊕ (Fin m × Fin (4 * k))` with the
half-edges `Fin (4 * (n + k * m))` of an `m`-fold tangle splice of `P` into `D`. -/
def multiHalfEquiv {n k : ℕ} (D : PDCode n) (m : ℕ) (P : PDCode k) :
    Fin (4 * n) ⊕ (Fin m × Fin (4 * k)) ≃ Fin (4 * (n + k * m)) :=
  (Equiv.sumCongr ((crossingSlotEquiv n).trans D.halfEdge).symm
      (Equiv.prodCongrRight fun _ ↦ ((crossingSlotEquiv k).trans P.halfEdge).symm)).trans
    (((Equiv.prodAssoc (Fin m) (Fin k) (Fin 4)).symm |>
        Equiv.sumCongr (Equiv.refl (Fin n × Fin 4))).trans
      (((Equiv.sumProdDistrib (Fin n) (Fin m × Fin k) (Fin 4)).symm.trans
          (Equiv.prodCongr (multiCrossEquiv n m k) (Equiv.refl (Fin 4)))).trans
        (crossingSlotEquiv (n + k * m))))

private theorem multiHalfEquiv_inl_crossing {n k : ℕ} (D : PDCode n) (m : ℕ) (P : PDCode k)
    (u : Fin n) (q : Fin 4) :
    multiHalfEquiv D m P (.inl (D.crossing u q)) =
      crossingSlotEquiv (n + k * m) (Fin.castAdd (k * m) u, q) := by
  simp [multiHalfEquiv, multiCrossEquiv, crossing_apply]

private theorem multiHalfEquiv_inr_crossing {n k : ℕ} (D : PDCode n) (m : ℕ) (P : PDCode k)
    (j : Fin m) (i : Fin k) (q : Fin 4) :
    multiHalfEquiv D m P (.inr (j, P.crossing i q)) =
      crossingSlotEquiv (n + k * m) (Fin.natAdd n (finProdFinEquiv (i, j)), q) := by
  simp [multiHalfEquiv, multiCrossEquiv, crossing_apply]

private noncomputable def multiRawAlpha {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n)) :
    Fin (4 * n) ⊕ (Fin m × Fin (4 * k)) → Fin (4 * n) ⊕ (Fin m × Fin (4 * k)) := by
  classical
  exact fun w ↦ match w with
  | .inl z =>
    if h1 : ∃ j : Fin m, s j = z then
      .inr (h1.choose, rP)
    else if h2 : ∃ j : Fin m, D.edgePair.val (s j) = z then
      .inr (h2.choose, P.edgePair.val rP)
    else
      .inl (D.edgePair.val z)
  | .inr (j, p) =>
    if p = rP then
      .inl (s j)
    else if p = P.edgePair.val rP then
      .inl (D.edgePair.val (s j))
    else
      .inr (j, P.edgePair.val p)

private theorem multiRawAlpha_inl_s {n m k : ℕ} (D : PDCode n) (P : PDCode k) (rP : Fin (4 * k))
    (s : Fin m ↪ Fin (4 * n)) (j : Fin m) :
    multiRawAlpha D P rP s (.inl (s j)) = .inr (j, rP) := by
  classical
  have h1 : ∃ i : Fin m, s i = s j := ⟨j, rfl⟩
  simp only [multiRawAlpha, h1, ↓reduceDIte]
  rw [s.injective h1.choose_spec]

private theorem multiRawAlpha_inl_edgePair_s {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) (j : Fin m) :
    multiRawAlpha D P rP s (.inl (D.edgePair.val (s j))) = .inr (j, P.edgePair.val rP) := by
  classical
  have h1 : ¬ ∃ i : Fin m, s i = D.edgePair.val (s j) := by
    rintro ⟨i, hi⟩; exact hs_disj j i hi.symm
  have h2 : ∃ i : Fin m, D.edgePair.val (s i) = D.edgePair.val (s j) := ⟨j, rfl⟩
  simp only [multiRawAlpha, h1, h2, ↓reduceDIte]
  rw [s.injective (D.edgePair.val.injective h2.choose_spec)]

private theorem multiRawAlpha_inl_other {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n)) {z : Fin (4 * n)}
    (h1 : ∀ j : Fin m, s j ≠ z) (h2 : ∀ j : Fin m, D.edgePair.val (s j) ≠ z) :
    multiRawAlpha D P rP s (.inl z) = .inl (D.edgePair.val z) := by
  classical
  have hn1 : ¬ ∃ j : Fin m, s j = z := fun ⟨j, hj⟩ ↦ h1 j hj
  have hn2 : ¬ ∃ j : Fin m, D.edgePair.val (s j) = z := fun ⟨j, hj⟩ ↦ h2 j hj
  simp [multiRawAlpha, hn1, hn2]

private theorem multiRawAlpha_inr_rP {n m k : ℕ} (D : PDCode n) (P : PDCode k) (rP : Fin (4 * k))
    (s : Fin m ↪ Fin (4 * n)) (j : Fin m) :
    multiRawAlpha D P rP s (.inr (j, rP)) = .inl (s j) := by
  simp [multiRawAlpha]

private theorem multiRawAlpha_inr_edgePair_rP {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n)) (j : Fin m) :
    multiRawAlpha D P rP s (.inr (j, P.edgePair.val rP)) = .inl (D.edgePair.val (s j)) := by
  have hne : P.edgePair.val rP ≠ rP := P.edgePair.apply_ne rP
  simp [multiRawAlpha, hne]

private theorem multiRawAlpha_inr_internal {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n)) (j : Fin m) {p : Fin (4 * k)}
    (hp1 : p ≠ rP) (hp2 : p ≠ P.edgePair.val rP) :
    multiRawAlpha D P rP s (.inr (j, p)) = .inr (j, P.edgePair.val p) := by
  simp [multiRawAlpha, hp1, hp2]

private theorem multiRawAlpha_involutive {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) :
    Function.Involutive (multiRawAlpha D P rP s) := by
  classical
  rintro (z | ⟨j, p⟩)
  · by_cases h1 : ∃ j : Fin m, s j = z
    · obtain ⟨j, rfl⟩ := h1
      rw [multiRawAlpha_inl_s, multiRawAlpha_inr_rP]
    by_cases h2 : ∃ j : Fin m, D.edgePair.val (s j) = z
    · obtain ⟨j, rfl⟩ := h2
      rw [multiRawAlpha_inl_edgePair_s D P rP s hs_disj, multiRawAlpha_inr_edgePair_rP]
    push Not at h1 h2
    have h1' : ∀ j : Fin m, s j ≠ D.edgePair.val z := fun j hj ↦
      h2 j (by rw [hj, D.edgePair.apply_apply])
    have h2' : ∀ j : Fin m, D.edgePair.val (s j) ≠ D.edgePair.val z := fun j hj ↦
      h1 j (D.edgePair.val.injective hj)
    rw [multiRawAlpha_inl_other D P rP s h1 h2, multiRawAlpha_inl_other D P rP s h1' h2',
      D.edgePair.apply_apply]
  · by_cases hp1 : p = rP
    · rw [hp1, multiRawAlpha_inr_rP, multiRawAlpha_inl_s]
    by_cases hp2 : p = P.edgePair.val rP
    · rw [hp2, multiRawAlpha_inr_edgePair_rP, multiRawAlpha_inl_edgePair_s D P rP s hs_disj]
    have hp1' : P.edgePair.val p ≠ rP := fun h ↦ hp2 (by rw [← h, P.edgePair.apply_apply])
    have hp2' : P.edgePair.val p ≠ P.edgePair.val rP := fun h ↦ hp1 (P.edgePair.val.injective h)
    rw [multiRawAlpha_inr_internal D P rP s j hp1 hp2,
      multiRawAlpha_inr_internal D P rP s j hp1' hp2', P.edgePair.apply_apply]

private theorem multiRawAlpha_ne {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j)
    (w : Fin (4 * n) ⊕ (Fin m × Fin (4 * k))) :
    multiRawAlpha D P rP s w ≠ w := by
  classical
  rcases w with z | ⟨j, p⟩
  · by_cases h1 : ∃ j : Fin m, s j = z
    · obtain ⟨j, rfl⟩ := h1; rw [multiRawAlpha_inl_s]; exact Sum.inr_ne_inl
    by_cases h2 : ∃ j : Fin m, D.edgePair.val (s j) = z
    · obtain ⟨j, rfl⟩ := h2
      rw [multiRawAlpha_inl_edgePair_s D P rP s hs_disj]; exact Sum.inr_ne_inl
    push Not at h1 h2
    rw [multiRawAlpha_inl_other D P rP s h1 h2]
    exact fun h ↦ D.edgePair.apply_ne z (Sum.inl.inj h)
  · by_cases hp1 : p = rP
    · rw [hp1, multiRawAlpha_inr_rP]; exact Sum.inl_ne_inr
    by_cases hp2 : p = P.edgePair.val rP
    · rw [hp2, multiRawAlpha_inr_edgePair_rP]; exact Sum.inl_ne_inr
    rw [multiRawAlpha_inr_internal D P rP s j hp1 hp2]
    exact fun h ↦ P.edgePair.apply_ne p (congrArg Prod.snd (Sum.inr.inj h))

/-- Simultaneous `m`-fold edge splice of `(P, rP)^\circ` into `m` pairwise disjoint edges
`{s j, D.edgePair.val (s j)}` (`j : Fin m`) of `D`, normalized to standard `halfEdge = 1`. -/
noncomputable def multiSplice {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) : PDCode (n + k * m) :=
  let α : Perm (Fin (4 * n) ⊕ (Fin m × Fin (4 * k))) :=
    Equiv.ofBijective (multiRawAlpha D P rP s)
      (multiRawAlpha_involutive D P rP s hs_disj).bijective
  let Φ := multiHalfEquiv D m P
  { halfEdge := 1
    edgePair := ⟨Φ.permCongr α, isPerfectMatching_iff.mpr
      ⟨fun x ↦ by simp [α, Equiv.permCongr_apply, multiRawAlpha_involutive D P rP s hs_disj _],
        fun x heq ↦ multiRawAlpha_ne D P rP s hs_disj (Φ.symm x)
          (Φ.injective (by simpa [α, Equiv.permCongr_apply] using heq))⟩⟩
    crossinglessComponentCount := 0
    overPair := fun v ↦ match (multiCrossEquiv n m k).symm v with
      | .inl u => D.overPair u
      | .inr (_, i) => P.overPair i }

/-- `multiSplice` has standard half-edge labelling `halfEdge = 1`. -/
@[simp]
theorem multiSplice_halfEdge {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) :
    (multiSplice D P rP s hs_disj).halfEdge = 1 := by
  unfold multiSplice; rfl

private theorem multiSplice_crossinglessComponentCount {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) :
    (multiSplice D P rP s hs_disj).crossinglessComponentCount = 0 := rfl

private theorem multiSplice_overPair_inl {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) (u : Fin n) :
    (multiSplice D P rP s hs_disj).overPair (Fin.castAdd (k * m) u) = D.overPair u := by
  change (match (multiCrossEquiv n m k).symm (multiCrossEquiv n m k (.inl u)) with
    | .inl u' => D.overPair u' | .inr (_, i) => P.overPair i) = D.overPair u
  rw [Equiv.symm_apply_apply]

private theorem multiSplice_overPair_inr {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) (j : Fin m) (i : Fin k) :
    (multiSplice D P rP s hs_disj).overPair (Fin.natAdd n (finProdFinEquiv (i, j))) =
      P.overPair i := by
  change (match (multiCrossEquiv n m k).symm (multiCrossEquiv n m k (.inr (j, i))) with
    | .inl u' => D.overPair u' | .inr (_, i') => P.overPair i') = P.overPair i
  rw [Equiv.symm_apply_apply]

private theorem multiSplice_edgePair_apply {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j)
    (w : Fin (4 * n) ⊕ (Fin m × Fin (4 * k))) :
    (multiSplice D P rP s hs_disj).edgePair.val (multiHalfEquiv D m P w) =
      multiHalfEquiv D m P (multiRawAlpha D P rP s w) := by
  change (multiHalfEquiv D m P).permCongr _ (multiHalfEquiv D m P w) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem multiSplice_crossingRotation_conj {n m k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) :
    (multiHalfEquiv D m P).permCongr
        (Perm.sumCongr D.crossingRotation
          (Equiv.prodCongrRight fun _ ↦ P.crossingRotation)) =
      (multiSplice D P rP s hs_disj).crossingRotation := by
  refine Perm.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := (multiHalfEquiv D m P).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases w with z | ⟨j, p⟩
  · conv_lhs => rw [← D.crossing_crossingIndex_slotIndex z]
    conv_rhs => rw [← D.crossing_crossingIndex_slotIndex z]
    rw [Perm.sumCongr_apply, Sum.map_inl, D.crossingRotation_apply_crossing,
      multiHalfEquiv_inl_crossing, multiHalfEquiv_inl_crossing]
    have hcr := (multiSplice D P rP s hs_disj).crossingRotation_apply_crossing
      (Fin.castAdd (k * m) (D.crossingIndex z)) (D.slotIndex z)
    rw [crossing_apply, crossing_apply, multiSplice_halfEdge, Perm.one_apply, Perm.one_apply]
      at hcr
    exact hcr.symm
  · conv_lhs => rw [← P.crossing_crossingIndex_slotIndex p]
    conv_rhs => rw [← P.crossing_crossingIndex_slotIndex p]
    rw [Perm.sumCongr_apply, Sum.map_inr, Equiv.prodCongrRight_apply,
      P.crossingRotation_apply_crossing, multiHalfEquiv_inr_crossing, multiHalfEquiv_inr_crossing]
    have hcr := (multiSplice D P rP s hs_disj).crossingRotation_apply_crossing
      (Fin.natAdd n (finProdFinEquiv (P.crossingIndex p, j))) (P.slotIndex p)
    rw [crossing_apply, crossing_apply, multiSplice_halfEdge, Perm.one_apply, Perm.one_apply]
      at hcr
    exact hcr.symm

private theorem isSplicedEquiv_isConnected {k q N : ℕ} {P : PDCode k} {rP : Fin (4 * k)}
    {R : PDCode q} {rR : Fin (4 * q)} {X : PDCode N}
    {Φ : Fin (4 * k) ⊕ Fin (4 * q) ≃ Fin (4 * N)}
    (hspl : IsSplicedEquiv P rP R rR X Φ)
    (hP : P.toPermutationTriple.IsConnected) (hR : R.toPermutationTriple.IsConnected) :
    X.toPermutationTriple.IsConnected := by
  have hk : 0 < k := by have := hP.ne_zero; omega
  have hN : N = k + q := hspl.crossings_eq
  have hne : 4 * N ≠ 0 := by omega
  let H := Subgroup.closure ({X.crossingRotation, X.edgePair.val} : Set (Perm (Fin (4 * N))))
  have hrot_mem : X.crossingRotation ∈ H := Subgroup.subset_closure (by simp)
  have hedge_mem : X.edgePair.val ∈ H := Subgroup.subset_closure (by simp)
  have hP_orb : ∀ x y : Fin (4 * k), Φ (.inl y) ∈ MulAction.orbit H (Φ (.inl x)) := by
    intro x y
    obtain ⟨⟨g, hg⟩, hgx⟩ := (P.isPretransitive_deleteEdge hP rP).exists_smul_eq x y
    revert x y hgx
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ x y : Fin (4 * k),
        g x = y → Φ (.inl y) ∈ MulAction.orbit H (Φ (.inl x))) ?_ ?_ ?_ ?_ hg
    · intro σ hσ x y hgx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · refine ⟨⟨X.crossingRotation, hrot_mem⟩, ?_⟩
        change X.crossingRotation (Φ (.inl x)) = Φ (.inl y)
        rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl, hgx]
      · change (P.edgePair.val * Equiv.swap rP (P.edgePair.val rP)) x = y at hgx
        by_cases h1 : x = rP
        · have hy : y = x := by rw [h1] at hgx ⊢; simpa [Perm.mul_apply] using hgx.symm
          rw [hy]; exact MulAction.mem_orbit_self _
        by_cases h2 : x = P.edgePair.val rP
        · have hy : y = x := by rw [h2] at hgx ⊢; simpa [Perm.mul_apply] using hgx.symm
          rw [hy]; exact MulAction.mem_orbit_self _
        have hy : P.edgePair.val x = y := by
          simpa [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] using hgx
        have h1' : y ≠ rP := fun heq ↦ h2 (by rw [← P.edgePair.apply_apply x, hy, heq])
        have h2' : y ≠ P.edgePair.val rP := fun heq ↦ h1 (P.edgePair.val.injective (hy.trans heq))
        refine ⟨⟨X.edgePair.val, hedge_mem⟩, ?_⟩
        change X.edgePair.val (Φ (.inl x)) = Φ (.inl y)
        rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        simp [Perm.mul_apply, hy, Equiv.swap_apply_of_ne_of_ne, h1', h2']
    · intro x y hgx
      have : x = y := by simpa using hgx
      rw [this]; exact MulAction.mem_orbit_self _
    · intro σ₁ σ₂ _ _ ih₁ ih₂ x y hgx
      exact MulAction.mem_orbit_trans (ih₁ (σ₂ x) y (by simpa [Perm.mul_apply] using hgx))
        (ih₂ x (σ₂ x) rfl)
    · intro σ _ ih x y hgx
      exact MulAction.mem_orbit_symm.mp (ih y x (by simpa using congrArg σ hgx.symm))
  have hR_orb : ∀ x y : Fin (4 * q), Φ (.inr y) ∈ MulAction.orbit H (Φ (.inr x)) := by
    intro x y
    obtain ⟨⟨g, hg⟩, hgx⟩ := (R.isPretransitive_deleteEdge hR rR).exists_smul_eq x y
    revert x y hgx
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ x y : Fin (4 * q),
        g x = y → Φ (.inr y) ∈ MulAction.orbit H (Φ (.inr x))) ?_ ?_ ?_ ?_ hg
    · intro σ hσ x y hgx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · refine ⟨⟨X.crossingRotation, hrot_mem⟩, ?_⟩
        change X.crossingRotation (Φ (.inr x)) = Φ (.inr y)
        rw [← hspl.rot_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inr, hgx]
      · change (R.edgePair.val * Equiv.swap rR (R.edgePair.val rR)) x = y at hgx
        by_cases h1 : x = rR
        · have hy : y = x := by rw [h1] at hgx ⊢; simpa [Perm.mul_apply] using hgx.symm
          rw [hy]; exact MulAction.mem_orbit_self _
        by_cases h2 : x = R.edgePair.val rR
        · have hy : y = x := by rw [h2] at hgx ⊢; simpa [Perm.mul_apply] using hgx.symm
          rw [hy]; exact MulAction.mem_orbit_self _
        have hy : R.edgePair.val x = y := by
          simpa [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2] using hgx
        have h1' : y ≠ rR := fun heq ↦ h2 (by rw [← R.edgePair.apply_apply x, hy, heq])
        have h2' : y ≠ R.edgePair.val rR := fun heq ↦ h1 (R.edgePair.val.injective (hy.trans heq))
        refine ⟨⟨X.edgePair.val, hedge_mem⟩, ?_⟩
        change X.edgePair.val (Φ (.inr x)) = Φ (.inr y)
        rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        simp [Perm.mul_apply, hy, Equiv.swap_apply_of_ne_of_ne, h1', h2']
    · intro x y hgx
      have : x = y := by simpa using hgx
      rw [this]; exact MulAction.mem_orbit_self _
    · intro σ₁ σ₂ _ _ ih₁ ih₂ x y hgx
      exact MulAction.mem_orbit_trans (ih₁ (σ₂ x) y (by simpa [Perm.mul_apply] using hgx))
        (ih₂ x (σ₂ x) rfl)
    · intro σ _ ih x y hgx
      exact MulAction.mem_orbit_symm.mp (ih y x (by simpa using congrArg σ hgx.symm))
  have hbridge : Φ (.inr rR) ∈ MulAction.orbit H (Φ (.inl rP)) := by
    refine ⟨⟨X.edgePair.val, hedge_mem⟩, ?_⟩
    change X.edgePair.val (Φ (.inl rP)) = Φ (.inr rR)
    rw [← hspl.edge_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hrP : rP ≠ P.edgePair.val rP := (P.edgePair.apply_ne rP).symm
    simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hrP.symm]
  have hpre : MulAction.IsPretransitive H (Fin (4 * N)) := ⟨fun a b ↦ by
    obtain ⟨wa, rfl⟩ := Φ.surjective a
    obtain ⟨wb, rfl⟩ := Φ.surjective b
    rw [← MulAction.mem_orbit_iff]
    rcases wa with xa | xa <;> rcases wb with xb | xb
    · exact hP_orb xa xb
    · exact MulAction.mem_orbit_trans (hR_orb rR xb)
        (MulAction.mem_orbit_trans hbridge (hP_orb xa rP))
    · exact MulAction.mem_orbit_trans (hP_orb rP xb)
        (MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp hbridge) (hR_orb xa rR))
    · exact hR_orb xa xb⟩
  rw [PermutationTriple.isConnected_iff, ← PermutationTriple.closure_pair_eq_monodromyGroup,
    toPermutationTriple_σ0, toPermutationTriple_σ1]
  exact ⟨hne, hpre⟩

private def multiStepSumEquiv (n t k : ℕ) :
    Fin (4 * k) ⊕ (Fin (4 * n) ⊕ (Fin t × Fin (4 * k))) ≃
      Fin (4 * n) ⊕ (Fin (t + 1) × Fin (4 * k)) where
  toFun
    | .inl p => .inr (Fin.last t, p)
    | .inr (.inl z) => .inl z
    | .inr (.inr (j, p)) => .inr (j.castSucc, p)
  invFun
    | .inl z => .inr (.inl z)
    | .inr (j, p) =>
      if h : j = Fin.last t then .inl p
      else .inr (.inr (j.castPred h, p))
  left_inv
    | .inl p => by simp
    | .inr (.inl z) => rfl
    | .inr (.inr (j, p)) => by simp [Fin.castSucc_ne_last]
  right_inv
    | .inl z => rfl
    | .inr (j, p) => by
      by_cases h : j = Fin.last t
      · subst h; simp
      · simp [h]

private theorem isSplicedEquiv_multiSplice_succ {n t k : ℕ} (D : PDCode n) (P : PDCode k)
    (rP : Fin (4 * k)) (s : Fin (t + 1) ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin (t + 1), D.edgePair.val (s i) ≠ s j) :
    let s₀ : Fin t ↪ Fin (4 * n) := ⟨fun j ↦ s j.castSucc,
      fun _ _ h ↦ Fin.castSucc_injective t (s.injective h)⟩
    let hs₀ : ∀ i j : Fin t, D.edgePair.val (s₀ i) ≠ s₀ j :=
      fun i j ↦ hs_disj i.castSucc j.castSucc
    let R := multiSplice D P rP s₀ hs₀
    let rR := multiHalfEquiv D t P (.inl (s (Fin.last t)))
    let Ψ := (Equiv.sumCongr (Equiv.refl (Fin (4 * k))) (multiHalfEquiv D t P).symm).trans
      ((multiStepSumEquiv n t k).trans (multiHalfEquiv D (t + 1) P))
    IsSplicedEquiv P rP R rR (multiSplice D P rP s hs_disj) Ψ := by
  classical
  intro s₀ hs₀ R rR Ψ
  refine ⟨by ring, ?_, ?_⟩
  · rw [← multiSplice_crossingRotation_conj D P rP s hs_disj]
    refine Perm.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := Ψ.surjective x
    rw [Equiv.permCongr_apply, Ψ.symm_apply_apply]
    rcases w with p | y
    · have hΨ : ∀ v, Ψ (.inl v) = multiHalfEquiv D (t + 1) P (.inr (Fin.last t, v)) :=
        fun v ↦ by simp [Ψ, multiStepSumEquiv]
      rw [Perm.sumCongr_apply, Sum.map_inl, hΨ, hΨ,
        Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Perm.sumCongr_apply, Sum.map_inr, Equiv.prodCongrRight_apply]
    · obtain ⟨u, rfl⟩ := (multiHalfEquiv D t P).surjective y
      have hΨ : ∀ v, Ψ (.inr (multiHalfEquiv D t P v)) =
          multiHalfEquiv D (t + 1) P (multiStepSumEquiv n t k (.inr v)) :=
        fun v ↦ by simp [Ψ]
      have hR_rot := congrArg (fun g : Perm _ ↦ g (multiHalfEquiv D t P u))
        (multiSplice_crossingRotation_conj D P rP s₀ hs₀).symm
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hR_rot
      rw [Perm.sumCongr_apply, Sum.map_inr, hR_rot, hΨ, hΨ,
        Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rcases u with z | ⟨j, p⟩ <;> rfl
  · refine Perm.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := Ψ.surjective x
    rw [Equiv.permCongr_apply, Ψ.symm_apply_apply]
    have hΨ_inl : ∀ p, Ψ (.inl p) = multiHalfEquiv D (t + 1) P (.inr (Fin.last t, p)) :=
      fun p ↦ by simp [Ψ, multiStepSumEquiv]
    have hΨ_inr : ∀ v, Ψ (.inr (multiHalfEquiv D t P v)) =
        multiHalfEquiv D (t + 1) P (multiStepSumEquiv n t k (.inr v)) :=
      fun v ↦ by simp [Ψ]
    have hrP : rP ≠ P.edgePair.val rP := (P.edgePair.apply_ne rP).symm
    have hlast_not_s₀ : ∀ j : Fin t, s₀ j ≠ s (Fin.last t) := fun j h ↦
      Fin.castSucc_ne_last j (s.injective h)
    have hlast_not_ep : ∀ j : Fin t, D.edgePair.val (s₀ j) ≠ s (Fin.last t) :=
      fun j ↦ hs_disj j.castSucc (Fin.last t)
    have hR_rR : R.edgePair.val rR =
        multiHalfEquiv D t P (.inl (D.edgePair.val (s (Fin.last t)))) := by
      rw [multiSplice_edgePair_apply D P rP s₀ hs₀,
        multiRawAlpha_inl_other D P rP s₀ hlast_not_s₀ hlast_not_ep]
    have hrR_ne : rR ≠ R.edgePair.val rR := (R.edgePair.apply_ne rR).symm
    rcases w with p | y
    · rw [hΨ_inl, multiSplice_edgePair_apply D P rP s hs_disj]
      by_cases hp1 : p = rP
      · rw [hp1, multiRawAlpha_inr_rP, Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply,
          Sum.map_inl, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hrP.symm) Sum.inl_ne_inr,
          Equiv.swap_apply_left, hΨ_inr (.inl (s (Fin.last t)))]
        rfl
      by_cases hp2 : p = P.edgePair.val rP
      · rw [hp2, multiRawAlpha_inr_edgePair_rP, Perm.mul_apply, Perm.mul_apply,
          Perm.sumCongr_apply, Sum.map_inl, P.edgePair.apply_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hrR_ne.symm),
          hR_rR, hΨ_inr]
        rfl
      have hp1' : P.edgePair.val p ≠ rP := fun h ↦ hp2 (by rw [← h, P.edgePair.apply_apply])
      have hp2' : P.edgePair.val p ≠ P.edgePair.val rP := fun h ↦ hp1 (P.edgePair.val.injective h)
      rw [multiRawAlpha_inr_internal D P rP s (Fin.last t) hp1 hp2, Perm.mul_apply,
        Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl,
        Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hp1') Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hp2') Sum.inl_ne_inr, hΨ_inl]
    · obtain ⟨u, rfl⟩ := (multiHalfEquiv D t P).surjective y
      rw [hΨ_inr u, multiSplice_edgePair_apply D P rP s hs_disj]
      rcases u with z | ⟨j, p⟩
      · have hstep_inl : multiStepSumEquiv n t k (.inr (.inl z)) = .inl z := rfl
        rw [hstep_inl]
        by_cases hz_last : z = s (Fin.last t)
        · have hinl_rR : multiHalfEquiv D t P (.inl z) = rR :=
            congrArg (fun v ↦ multiHalfEquiv D t P (.inl v)) hz_last
          rw [hinl_rR, hz_last, multiRawAlpha_inl_s, Perm.mul_apply, Perm.mul_apply,
            Perm.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hrP) Sum.inl_ne_inr, hΨ_inl]
        by_cases hz_ep : z = D.edgePair.val (s (Fin.last t))
        · have hinl_erR : multiHalfEquiv D t P (.inl z) = R.edgePair.val rR := by
            rw [hz_ep, hR_rR]
          rw [hinl_erR, hz_ep, multiRawAlpha_inl_edgePair_s D P rP s hs_disj, Perm.mul_apply,
            Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr, R.edgePair.apply_apply,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hrR_ne),
            Equiv.swap_apply_right, hΨ_inl]
        have hR_apply : R.edgePair.val (multiHalfEquiv D t P (.inl z)) =
            multiHalfEquiv D t P (multiRawAlpha D P rP s₀ (.inl z)) :=
          multiSplice_edgePair_apply D P rP s₀ hs₀ (.inl z)
        have hne_rR : R.edgePair.val (multiHalfEquiv D t P (.inl z)) ≠ rR := fun h ↦ by
          have := R.edgePair.val.injective (h.trans (R.edgePair.apply_apply rR).symm)
          rw [hR_rR] at this
          exact hz_ep (Sum.inl.inj ((multiHalfEquiv D t P).injective this))
        have hne_erR : R.edgePair.val (multiHalfEquiv D t P (.inl z)) ≠ R.edgePair.val rR :=
          fun h ↦ hz_last (Sum.inl.inj ((multiHalfEquiv D t P).injective
            (R.edgePair.val.injective h)))
        rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr,
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hne_erR),
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hne_rR),
          hR_apply, hΨ_inr]
        congr 1
        by_cases h1 : ∃ j : Fin t, s₀ j = z
        · obtain ⟨j, rfl⟩ := h1
          have hs_eq : s₀ j = s j.castSucc := rfl
          rw [multiRawAlpha_inl_s, hs_eq, multiRawAlpha_inl_s]
          rfl
        by_cases h2 : ∃ j : Fin t, D.edgePair.val (s₀ j) = z
        · obtain ⟨j, rfl⟩ := h2
          have hs_eq : s₀ j = s j.castSucc := rfl
          rw [multiRawAlpha_inl_edgePair_s D P rP s₀ hs₀, hs_eq,
            multiRawAlpha_inl_edgePair_s D P rP s hs_disj]
          rfl
        push Not at h1 h2
        have h1_all : ∀ j : Fin (t + 1), s j ≠ z := fun j ↦ by
          by_cases hj : j = Fin.last t
          · rw [hj]; exact Ne.symm hz_last
          · rw [← Fin.castSucc_castPred j hj]; exact h1 (j.castPred hj)
        have h2_all : ∀ j : Fin (t + 1), D.edgePair.val (s j) ≠ z := fun j ↦ by
          by_cases hj : j = Fin.last t
          · rw [hj]; exact Ne.symm hz_ep
          · rw [← Fin.castSucc_castPred j hj]; exact h2 (j.castPred hj)
        rw [multiRawAlpha_inl_other D P rP s₀ h1 h2,
          multiRawAlpha_inl_other D P rP s h1_all h2_all]
        rfl
      · have hstep_inr : multiStepSumEquiv n t k (.inr (.inr (j, p))) = .inr (j.castSucc, p) := rfl
        rw [hstep_inr]
        have hR_apply : R.edgePair.val (multiHalfEquiv D t P (.inr (j, p))) =
            multiHalfEquiv D t P (multiRawAlpha D P rP s₀ (.inr (j, p))) :=
          multiSplice_edgePair_apply D P rP s₀ hs₀ (.inr (j, p))
        have hne_rR : R.edgePair.val (multiHalfEquiv D t P (.inr (j, p))) ≠ rR := fun h ↦ by
          have := R.edgePair.val.injective (h.trans (R.edgePair.apply_apply rR).symm)
          rw [hR_rR] at this
          exact Sum.inr_ne_inl ((multiHalfEquiv D t P).injective this)
        have hne_erR : R.edgePair.val (multiHalfEquiv D t P (.inr (j, p))) ≠ R.edgePair.val rR :=
          fun h ↦ Sum.inr_ne_inl ((multiHalfEquiv D t P).injective (R.edgePair.val.injective h))
        rw [Perm.mul_apply, Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr,
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hne_erR),
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hne_rR),
          hR_apply, hΨ_inr]
        congr 1
        by_cases hp1 : p = rP
        · rw [hp1, multiRawAlpha_inr_rP, multiRawAlpha_inr_rP]; rfl
        by_cases hp2 : p = P.edgePair.val rP
        · rw [hp2, multiRawAlpha_inr_edgePair_rP, multiRawAlpha_inr_edgePair_rP]; rfl
        rw [multiRawAlpha_inr_internal D P rP s₀ j hp1 hp2,
          multiRawAlpha_inr_internal D P rP s j.castSucc hp1 hp2]
        rfl

private theorem isDiagramIso_multiSplice_zero {n k : ℕ} (D : PDCode n)
    (hcl : D.crossinglessComponentCount = 0) (P : PDCode k) (rP : Fin (4 * k))
    (s : Fin 0 ↪ Fin (4 * n)) (hs_disj : ∀ i j : Fin 0, D.edgePair.val (s i) ≠ s j) :
    D.IsDiagramIso (multiSplice D P rP s hs_disj)
      ((Equiv.sumEmpty (Fin (4 * n)) (Fin 0 × Fin (4 * k))).symm.trans (multiHalfEquiv D 0 P)) := by
  let ψ : Perm (Fin (4 * n)) :=
    (Equiv.sumEmpty (Fin (4 * n)) (Fin 0 × Fin (4 * k))).symm.trans (multiHalfEquiv D 0 P)
  have hψ_apply (z : Fin (4 * n)) : ψ z = multiHalfEquiv D 0 P (.inl z) := rfl
  rw [isDiagramIso_iff]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, hcl⟩
  · rw [hψ_apply, hψ_apply, ← multiSplice_crossingRotation_conj D P rP s hs_disj,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl]
  · rw [hψ_apply, hψ_apply, multiSplice_edgePair_apply,
      multiRawAlpha_inl_other D P rP s (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)]
  · conv_lhs => rw [← D.crossing_crossingIndex_slotIndex z]
    conv_rhs => rw [← D.crossing_crossingIndex_slotIndex z]
    have hcr : ψ (D.crossing (D.crossingIndex z) (D.slotIndex z)) =
        (multiSplice D P rP s hs_disj).crossing
          (Fin.castAdd (k * 0) (D.crossingIndex z)) (D.slotIndex z) := by
      rw [hψ_apply, multiHalfEquiv_inl_crossing, crossing_apply, multiSplice_halfEdge,
        Perm.one_apply]
    rw [hcr, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
      multiSplice_overPair_inl]

/-- **Ensemble preservation under simultaneous `m`-fold splicing
(`\label{prop:rd-multisplice-ensemble}`)**: splicing `m` copies of a Chapman-admissible pattern
`(P, rP)` into pairwise disjoint edges of a planar `1`-component diagram `D` (`n ≥ 1`, and reduced
if `mode = .red`) yields a connected, planar, `1`-component diagram (reduced if `mode = .red`). -/
theorem multiSplice_ensemble {mode : DiagramMode} {n k : ℕ} (hn : 1 ≤ n)
    {D : PDCode n} (hD_plan : D.IsPlanar) (hD_comp : D.componentCount = 1)
    (hD_red : mode = .red → D.IsReduced) {P : PDCode k} {rP : Fin (4 * k)}
    (hP : P.IsChapmanAdmissible mode rP) :
    ∀ (m : ℕ) (s : Fin m ↪ Fin (4 * n))
      (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j),
      (multiSplice D P rP s hs_disj).toPermutationTriple.IsConnected ∧
        (multiSplice D P rP s hs_disj).IsPlanar ∧
        (multiSplice D P rP s hs_disj).crossingComponentCount = 1 ∧
        (multiSplice D P rP s hs_disj).componentCount = 1 ∧
        (mode = .red → (multiSplice D P rP s hs_disj).IsReduced) := by
  have hP_conn := hP.isConnected
  obtain ⟨hk, hP_plan, hP_comp, _, _, hP_red⟩ := isChapmanAdmissible_iff.mp hP
  have hP_cc : P.crossingComponentCount = 1 :=
    ((P.componentCount_eq_one_iff_of_pos hk).mp hP_comp).1
  have ⟨hD_cc, hD_cl⟩ := (D.componentCount_eq_one_iff_of_pos hn).mp hD_comp
  intro m
  induction m with
  | zero =>
    intro s hs_disj
    have hiso := isDiagramIso_multiSplice_zero D hD_cl P rP s hs_disj
    have hcomp : (multiSplice D P rP s hs_disj).componentCount = 1 :=
      hiso.componentCount_eq.symm.trans hD_comp
    have hcc : (multiSplice D P rP s hs_disj).crossingComponentCount = 1 :=
      (((multiSplice D P rP s hs_disj).componentCount_eq_one_iff_of_pos hn).mp hcomp).1
    exact ⟨isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc,
      hiso.isPlanar_iff.mp hD_plan, hcc, hcomp, fun hm ↦ hiso.isReduced_iff.mp (hD_red hm)⟩
  | succ t ih =>
    intro s hs_disj
    let s₀ : Fin t ↪ Fin (4 * n) := ⟨fun j ↦ s j.castSucc,
      fun _ _ h ↦ Fin.castSucc_injective t (s.injective h)⟩
    let hs₀ : ∀ i j : Fin t, D.edgePair.val (s₀ i) ≠ s₀ j :=
      fun i j ↦ hs_disj i.castSucc j.castSucc
    obtain ⟨hR_conn, hR_plan, hR_cc, _, hR_red⟩ := ih s₀ hs₀
    have hspl := isSplicedEquiv_multiSplice_succ D P rP s hs_disj
    have hconn := isSplicedEquiv_isConnected hspl hP_conn hR_conn
    have hplan := (hspl.isPlanar_iff hP_conn hR_conn hconn).mpr ⟨hP_plan, hR_plan⟩
    have hcc : (multiSplice D P rP s hs_disj).crossingComponentCount = 1 := by
      rw [hspl.crossingComponentCount_eq, hP_cc, hR_cc]
    have hcomp : (multiSplice D P rP s hs_disj).componentCount = 1 := by
      rw [(multiSplice D P rP s hs_disj).componentCount_eq, hcc,
        multiSplice_crossinglessComponentCount]
    have hred : mode = .red → (multiSplice D P rP s hs_disj).IsReduced := fun hm ↦
      (hspl.isReduced_iff hP_conn hR_conn hP_plan hR_plan).mpr ⟨hP_red hm, hR_red hm⟩
    exact ⟨hconn, hplan, hcc, hcomp, hred⟩

private def multiSpliceCrossingEmb (n m k : ℕ) (j : Fin m) : Fin k ↪ Fin (n + k * m) where
  toFun i := Fin.natAdd n (finProdFinEquiv (i, j))
  inj' _ _ h :=
    congrArg Prod.fst (finProdFinEquiv.injective (Fin.natAdd_injective (k * m) n h))

private theorem multiSpliceCrossingEmb_apply (n m k : ℕ) (j : Fin m) (i : Fin k) :
    multiSpliceCrossingEmb n m k j i = Fin.natAdd n (finProdFinEquiv (i, j)) := rfl

/-- Canonical `j`-th spliced occurrence (`j : Fin m`) of `(P, rP)^\circ` inside
`(multiSplice D P rP s hs_disj, multiHalfEquiv D m P (.inl rD))`. -/
noncomputable def multiSpliceOccurrence {n m k : ℕ} (D : PDCode n) (rD : Fin (4 * n))
    (P : PDCode k) (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) (j : Fin m) :
    PatternOccurrence P rP (multiSplice D P rP s hs_disj) (multiHalfEquiv D m P (.inl rD)) where
  crossingMap := multiSpliceCrossingEmb n m k j
  slotShift := fun _ ↦ 0
  over_pres i q := by
    rw [multiSpliceCrossingEmb_apply, add_zero, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing,
      isOver_def, isOver_def, multiSplice_overPair_inr]
  internal_edge p hp1 hp2 := by
    have hcr (z : Fin (4 * k)) :
        (multiSplice D P rP s hs_disj).crossing
            (multiSpliceCrossingEmb n m k j (P.crossingIndex z)) (P.slotIndex z + 0) =
          multiHalfEquiv D m P (.inr (j, z)) := by
      conv_rhs => rw [← P.crossing_crossingIndex_slotIndex z]
      rw [multiSpliceCrossingEmb_apply, multiHalfEquiv_inr_crossing, crossing_apply,
        multiSplice_halfEdge, Perm.one_apply, add_zero]
    rw [hcr, hcr, multiSplice_edgePair_apply D P rP s hs_disj,
      multiRawAlpha_inr_internal D P rP s j hp1 hp2]
  root_not_mem i heq := by
    have hcr : (multiSplice D P rP s hs_disj).crossingIndex (multiHalfEquiv D m P (.inl rD)) =
        Fin.castAdd (k * m) (D.crossingIndex rD) := by
      conv_lhs => rw [← D.crossing_crossingIndex_slotIndex rD]
      rw [multiHalfEquiv_inl_crossing, crossingIndex_def, multiSplice_halfEdge]
      change ((crossingSlotEquiv (n + k * m)).symm
        (crossingSlotEquiv (n + k * m) (Fin.castAdd (k * m) (D.crossingIndex rD), _))).1 = _
      rw [Equiv.symm_apply_apply]
    rw [hcr, multiSpliceCrossingEmb_apply] at heq
    have hv := congrArg Fin.val heq
    rw [Fin.val_natAdd, Fin.val_castAdd] at hv
    have := (D.crossingIndex rD).isLt
    omega

/-- Evaluation of `(multiSpliceOccurrence D rD P rP s hs_disj j).crossingMap`. -/
@[simp]
theorem multiSpliceOccurrence_crossingMap_apply {n m k : ℕ} (D : PDCode n) (rD : Fin (4 * n))
    (P : PDCode k) (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) (j : Fin m) (i : Fin k) :
    (multiSpliceOccurrence D rD P rP s hs_disj j).crossingMap i =
      Fin.natAdd n (finProdFinEquiv (i, j)) := by
  unfold multiSpliceOccurrence; rfl

private theorem multiSpliceOccurrence_halfEdgeMap {n m k : ℕ} (D : PDCode n) (rD : Fin (4 * n))
    (P : PDCode k) (rP : Fin (4 * k)) (s : Fin m ↪ Fin (4 * n))
    (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) (j : Fin m) (p : Fin (4 * k)) :
    (multiSpliceOccurrence D rD P rP s hs_disj j).halfEdgeMap p =
      multiHalfEquiv D m P (.inr (j, p)) := by
  conv_rhs => rw [← P.crossing_crossingIndex_slotIndex p]
  rw [PatternOccurrence.halfEdgeMap_def, multiSpliceOccurrence_crossingMap_apply,
    multiHalfEquiv_inr_crossing, crossing_apply, multiSplice_halfEdge, Perm.one_apply]
  congr 2
  exact add_zero (P.slotIndex p)

/-- **Multi-splice occurrence-count upper bound (`\label{thm:rd-multisplice-recovery}`(1))**: for
any Chapman-admissible `(P, rP)`, simultaneous `m`-edge splicing into `(D, rD)` creates at most `m`
new occurrences of `(P, rP)^\circ`. -/
theorem occurrenceCount_multiSplice_le {mode : DiagramMode} {n m k : ℕ} (hn : 1 ≤ n)
    {D : PDCode n} (hD_plan : D.IsPlanar) (hD_comp : D.componentCount = 1)
    (hD_red : mode = .red → D.IsReduced) (rD : Fin (4 * n))
    {P : PDCode k} {rP : Fin (4 * k)} (hP : P.IsChapmanAdmissible mode rP)
    (s : Fin m ↪ Fin (4 * n)) (hs_disj : ∀ i j : Fin m, D.edgePair.val (s i) ≠ s j) :
    P.occurrenceCount rP (multiSplice D P rP s hs_disj) (multiHalfEquiv D m P (.inl rD)) ≤
      m + P.occurrenceCount rP D rD := by
  classical
  have hP_conn := hP.isConnected
  obtain ⟨_, _, _, hP_prime, hP_asym, _⟩ := isChapmanAdmissible_iff.mp hP
  have hD'_conn := (multiSplice_ensemble hn hD_plan hD_comp hD_red hP m s hs_disj).1
  set D' := multiSplice D P rP s hs_disj
  set rD' := multiHalfEquiv D m P (.inl rD)
  have hex_or_disj : ∀ ι' : PatternOccurrence P rP D' rD',
      (∃ j : Fin m, ι' = multiSpliceOccurrence D rD P rP s hs_disj j) ∨
        (∀ j : Fin m, Disjoint ι'.carrier (multiSpliceOccurrence D rD P rP s hs_disj j).carrier) :=
    fun ι' ↦ by
      by_cases hex : ∃ j : Fin m, ¬ Disjoint ι'.carrier
          (multiSpliceOccurrence D rD P rP s hs_disj j).carrier
      · obtain ⟨j, hj⟩ := hex
        have hcar := (carrier_eq_or_disjoint_of_isTwoLegPrime hP_prime hD'_conn ι'
          (multiSpliceOccurrence D rD P rP s hs_disj j)).resolve_right hj
        exact .inl ⟨j, eq_of_carrier_eq_of_isTangleAsymmetric hP_conn hP_asym hD'_conn hcar⟩
      · push Not at hex
        exact .inr hex
  have hdescend : ∀ (ι' : PatternOccurrence P rP D' rD'),
      (∀ j : Fin m, Disjoint ι'.carrier (multiSpliceOccurrence D rD P rP s hs_disj j).carrier) →
      ∀ i : Fin k, (ι'.crossingMap i).val < n := by
    intro ι' hdisj i
    by_contra hge
    push Not at hge
    let idx : Fin (k * m) := ⟨(ι'.crossingMap i).val - n, by have := (ι'.crossingMap i).isLt; omega⟩
    let pair := finProdFinEquiv.symm idx
    have hp_eq : finProdFinEquiv pair = idx := finProdFinEquiv.apply_symm_apply idx
    have heq : ι'.crossingMap i = Fin.natAdd n (finProdFinEquiv pair) := by
      apply Fin.ext
      rw [Fin.val_natAdd, hp_eq]
      dsimp only [idx]
      omega
    have hmem1 : ι'.crossingMap i ∈ ι'.carrier := ι'.mem_carrier_iff.mpr ⟨i, rfl⟩
    have hmem2 : ι'.crossingMap i ∈
        (multiSpliceOccurrence D rD P rP s hs_disj pair.2).carrier :=
      (multiSpliceOccurrence D rD P rP s hs_disj pair.2).mem_carrier_iff.mpr
        ⟨pair.1, heq.symm⟩
    exact Finset.disjoint_left.mp (hdisj pair.2) hmem1 hmem2
  let descend (ι' : PatternOccurrence P rP D' rD')
      (hdisj : ∀ j : Fin m,
        Disjoint ι'.carrier (multiSpliceOccurrence D rD P rP s hs_disj j).carrier) :
      PatternOccurrence P rP D rD :=
    let descEmb : Fin k ↪ Fin n :=
      ⟨fun i ↦ ⟨(ι'.crossingMap i).val, hdescend ι' hdisj i⟩,
        fun _ _ h ↦ ι'.crossingMap.injective (Fin.ext (Fin.mk.inj h))⟩
    have hdescEmb (i : Fin k) : descEmb i = ⟨(ι'.crossingMap i).val, hdescend ι' hdisj i⟩ := rfl
    { crossingMap := descEmb
      slotShift := ι'.slotShift
      over_pres := fun i q ↦ by
        have ho := ι'.over_pres i q
        have hcast : Fin.castAdd (k * m) ⟨(ι'.crossingMap i).val, hdescend ι' hdisj i⟩ =
            ι'.crossingMap i := Fin.ext rfl
        rw [← hcast, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
          multiSplice_overPair_inl] at ho
        rw [hdescEmb, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def]
        exact ho
      internal_edge := fun p hp1 hp2 ↦ by
        have hint := ι'.internal_edge p hp1 hp2
        let u₁ : Fin n := descEmb (P.crossingIndex p)
        let q₁ : Fin 4 := P.slotIndex p + ι'.slotShift (P.crossingIndex p)
        let u₂ : Fin n := descEmb (P.crossingIndex (P.edgePair.val p))
        let q₂ : Fin 4 := P.slotIndex (P.edgePair.val p) +
          ι'.slotShift (P.crossingIndex (P.edgePair.val p))
        have hc1 : D'.crossing (ι'.crossingMap (P.crossingIndex p)) q₁ =
            multiHalfEquiv D m P (.inl (D.crossing u₁ q₁)) := by
          rw [multiHalfEquiv_inl_crossing, crossing_apply, multiSplice_halfEdge, Perm.one_apply]
          congr 2
        have hc2' : D'.crossing (ι'.crossingMap (P.crossingIndex (P.edgePair.val p))) q₂ =
            multiHalfEquiv D m P (.inl (D.crossing u₂ q₂)) := by
          rw [multiHalfEquiv_inl_crossing, crossing_apply, multiSplice_halfEdge, Perm.one_apply]
          congr 2
        rw [hc1, hc2', multiSplice_edgePair_apply D P rP s hs_disj] at hint
        have hraw := (multiHalfEquiv D m P).injective hint
        by_cases h1 : ∃ j : Fin m, s j = D.crossing u₁ q₁
        · obtain ⟨j, hj⟩ := h1
          rw [← hj, multiRawAlpha_inl_s] at hraw
          exact absurd hraw Sum.inr_ne_inl
        by_cases h2 : ∃ j : Fin m, D.edgePair.val (s j) = D.crossing u₁ q₁
        · obtain ⟨j, hj⟩ := h2
          rw [← hj, multiRawAlpha_inl_edgePair_s D P rP s hs_disj] at hraw
          exact absurd hraw Sum.inr_ne_inl
        push Not at h1 h2
        rw [multiRawAlpha_inl_other D P rP s h1 h2] at hraw
        exact Sum.inl.inj hraw
      root_not_mem := fun i heq ↦ by
        have hcr : D'.crossingIndex rD' = Fin.castAdd (k * m) (D.crossingIndex rD) := by
          dsimp only [rD']
          conv_lhs => rw [← D.crossing_crossingIndex_slotIndex rD]
          rw [multiHalfEquiv_inl_crossing, crossingIndex_def, multiSplice_halfEdge]
          change ((crossingSlotEquiv (n + k * m)).symm
            (crossingSlotEquiv (n + k * m) (Fin.castAdd (k * m) (D.crossingIndex rD), _))).1 = _
          rw [Equiv.symm_apply_apply]
        apply ι'.root_not_mem i
        rw [hcr]
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq) }
  let classify : PatternOccurrence P rP D' rD' → Fin m ⊕ PatternOccurrence P rP D rD :=
    fun ι' ↦
      if hex : ∃ j : Fin m, ι' = multiSpliceOccurrence D rD P rP s hs_disj j then
        .inl hex.choose
      else
        .inr (descend ι' ((hex_or_disj ι').resolve_left hex))
  have hinj : Function.Injective classify := by
    intro ι₁ ι₂ heq
    dsimp only [classify] at heq
    by_cases h1 : ∃ j : Fin m, ι₁ = multiSpliceOccurrence D rD P rP s hs_disj j <;>
      by_cases h2 : ∃ j : Fin m, ι₂ = multiSpliceOccurrence D rD P rP s hs_disj j <;>
      simp only [h1, h2, ↓reduceDIte] at heq
    · have hj : h1.choose = h2.choose := Sum.inl.inj heq
      rw [h1.choose_spec, h2.choose_spec, hj]
    · exact absurd heq Sum.inl_ne_inr
    · exact absurd heq Sum.inr_ne_inl
    · have hd := Sum.inr.inj heq
      ext i
      · exact congrArg (fun o ↦ (o.crossingMap i).val) hd
      · exact congrArg (fun o ↦ (o.slotShift i).val) hd
  rw [occurrenceCount_def, occurrenceCount_def]
  simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective classify hinj

/-- **Host summand and dart-subset recovery (`\label{thm:rd-multisplice-recovery}`(2))**: any rooted
diagram isomorphism `φ` between `multiSplice D₁ P rP s₁ hs₁` and `multiSplice D₂ P rP s₂ hs₂` that
carries the `m` canonical occurrences `{multiSpliceOccurrence ... j₁}` into
`{multiSpliceOccurrence ... j₂}` restricts on `.inl` to a rooted diagram isomorphism
`φ₀ : (D₁, r₁) ≅ (D₂, r₂)` carrying `{s₁ j₁}` into `{s₂ j₂}`. -/
theorem multiSplice_recovery_iso {n m k : ℕ}
    {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    (hcl : D₁.crossinglessComponentCount = D₂.crossinglessComponentCount)
    {P : PDCode k} {rP : Fin (4 * k)}
    {s₁ s₂ : Fin m ↪ Fin (4 * n)}
    {hs₁ : ∀ i j : Fin m, D₁.edgePair.val (s₁ i) ≠ s₁ j}
    {hs₂ : ∀ i j : Fin m, D₂.edgePair.val (s₂ i) ≠ s₂ j}
    {φ : Perm (Fin (4 * (n + k * m)))}
    (hφ : IsRootedDiagramIso (multiSplice D₁ P rP s₁ hs₁) (multiHalfEquiv D₁ m P (.inl r₁))
      (multiSplice D₂ P rP s₂ hs₂) (multiHalfEquiv D₂ m P (.inl r₂)) φ)
    (hmap : ∀ j₁ : Fin m, ∃ j₂ : Fin m,
      hφ.mapPatternOccurrence (multiSpliceOccurrence D₁ r₁ P rP s₁ hs₁ j₁) =
        multiSpliceOccurrence D₂ r₂ P rP s₂ hs₂ j₂) :
    ∃ φ₀ : Perm (Fin (4 * n)),
      IsRootedDiagramIso D₁ r₁ D₂ r₂ φ₀ ∧
        ∀ j₁ : Fin m, ∃ j₂ : Fin m, φ₀ (s₁ j₁) = s₂ j₂ := by
  classical
  set D'₁ := multiSplice D₁ P rP s₁ hs₁
  set D'₂ := multiSplice D₂ P rP s₂ hs₂
  set Φ₁ := multiHalfEquiv D₁ m P
  set Φ₂ := multiHalfEquiv D₂ m P
  obtain ⟨hiso, hroot⟩ := isRootedDiagramIso_iff.mp hφ
  obtain ⟨hrot, hedge, hover, _⟩ := isDiagramIso_iff.mp hiso
  have hinr_img : ∀ p : Fin m × Fin (4 * k), ∃ q : Fin m × Fin (4 * k),
      φ (Φ₁ (.inr p)) = Φ₂ (.inr q) := by
    rintro ⟨j₁, p⟩
    obtain ⟨j₂, hj₂⟩ := hmap j₁
    refine ⟨(j₂, p), ?_⟩
    have hh := congrArg (fun o ↦ o.halfEdgeMap p) hj₂
    rw [hφ.halfEdgeMap_mapPatternOccurrence, multiSpliceOccurrence_halfEdgeMap,
      multiSpliceOccurrence_halfEdgeMap] at hh
    exact hh
  let fInr : Fin m × Fin (4 * k) → Fin m × Fin (4 * k) := fun p ↦ (hinr_img p).choose
  have hfInr_spec (p : Fin m × Fin (4 * k)) : φ (Φ₁ (.inr p)) = Φ₂ (.inr (fInr p)) :=
    (hinr_img p).choose_spec
  have hfInr_inj : Function.Injective fInr := fun p₁ p₂ h ↦ by
    have := (hfInr_spec p₁).trans ((congrArg (fun q ↦ Φ₂ (.inr q)) h).trans (hfInr_spec p₂).symm)
    exact Sum.inr.inj (Φ₁.injective (φ.injective this))
  let ψInr : Perm (Fin m × Fin (4 * k)) :=
    Equiv.ofBijective fInr ⟨hfInr_inj, Finite.surjective_of_injective hfInr_inj⟩
  have hinl_img : ∀ z : Fin (4 * n), ∃ z' : Fin (4 * n), φ (Φ₁ (.inl z)) = Φ₂ (.inl z') := by
    intro z
    rcases hsum : Φ₂.symm (φ (Φ₁ (.inl z))) with z' | q
    · exact ⟨z', by rw [← hsum, Φ₂.apply_symm_apply]⟩
    · exfalso
      have hq : φ (Φ₁ (.inl z)) = Φ₂ (.inr q) := by rw [← hsum, Φ₂.apply_symm_apply]
      have hpre := hfInr_spec (ψInr.symm q)
      change φ (Φ₁ (.inr (ψInr.symm q))) = Φ₂ (.inr (ψInr (ψInr.symm q))) at hpre
      rw [ψInr.apply_symm_apply, ← hq] at hpre
      exact Sum.inl_ne_inr (Φ₁.injective (φ.injective hpre.symm))
  let f₀ : Fin (4 * n) → Fin (4 * n) := fun z ↦ (hinl_img z).choose
  have hf₀_spec (z : Fin (4 * n)) : φ (Φ₁ (.inl z)) = Φ₂ (.inl (f₀ z)) := (hinl_img z).choose_spec
  have hf₀_inj : Function.Injective f₀ := fun z₁ z₂ h ↦ by
    have := (hf₀_spec z₁).trans ((congrArg (fun w ↦ Φ₂ (.inl w)) h).trans (hf₀_spec z₂).symm)
    exact Sum.inl.inj (Φ₁.injective (φ.injective this))
  let φ₀ : Perm (Fin (4 * n)) :=
    Equiv.ofBijective f₀ ⟨hf₀_inj, Finite.surjective_of_injective hf₀_inj⟩
  have hφ₀_spec (z : Fin (4 * n)) : φ (Φ₁ (.inl z)) = Φ₂ (.inl (φ₀ z)) := hf₀_spec z
  have hs_pair : ∀ j₁ : Fin m, ∃ j₂ : Fin m,
      φ₀ (s₁ j₁) = s₂ j₂ ∧ φ₀ (D₁.edgePair.val (s₁ j₁)) = D₂.edgePair.val (s₂ j₂) := by
    intro j₁
    obtain ⟨j₂, hj₂⟩ := hmap j₁
    refine ⟨j₂, ?_, ?_⟩
    · have hh := congrArg (fun o ↦ D'₂.edgePair.val (o.halfEdgeMap rP)) hj₂
      rw [hφ.halfEdgeMap_mapPatternOccurrence, multiSpliceOccurrence_halfEdgeMap,
        multiSpliceOccurrence_halfEdgeMap, ← hedge,
        multiSplice_edgePair_apply, multiSplice_edgePair_apply,
        multiRawAlpha_inr_rP, multiRawAlpha_inr_rP, hφ₀_spec] at hh
      exact Sum.inl.inj (Φ₂.injective hh)
    · have hh := congrArg (fun o ↦ D'₂.edgePair.val (o.halfEdgeMap (P.edgePair.val rP))) hj₂
      rw [hφ.halfEdgeMap_mapPatternOccurrence, multiSpliceOccurrence_halfEdgeMap,
        multiSpliceOccurrence_halfEdgeMap, ← hedge,
        multiSplice_edgePair_apply, multiSplice_edgePair_apply,
        multiRawAlpha_inr_edgePair_rP, multiRawAlpha_inr_edgePair_rP, hφ₀_spec] at hh
      exact Sum.inl.inj (Φ₂.injective hh)
  refine ⟨φ₀, isRootedDiagramIso_iff.mpr ⟨isDiagramIso_iff.mpr ⟨?_, ?_, ?_, hcl⟩, ?_⟩,
    fun j₁ ↦ ⟨(hs_pair j₁).choose, (hs_pair j₁).choose_spec.1⟩⟩
  · intro z
    apply Sum.inl.inj; apply Φ₂.injective
    have hr1 := multiSplice_crossingRotation_conj D₁ P rP s₁ hs₁
    have hr2 := multiSplice_crossingRotation_conj D₂ P rP s₂ hs₂
    have ha1 : D'₁.crossingRotation (Φ₁ (.inl z)) = Φ₁ (.inl (D₁.crossingRotation z)) := by
      rw [← hr1, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl]
    have ha2 : D'₂.crossingRotation (Φ₂ (.inl (φ₀ z))) =
        Φ₂ (.inl (D₂.crossingRotation (φ₀ z))) := by
      rw [← hr2, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl]
    rw [← hφ₀_spec, ← ha1, hrot, hφ₀_spec, ha2]
  · intro z
    by_cases h1 : ∃ j₁ : Fin m, s₁ j₁ = z
    · obtain ⟨j₁, rfl⟩ := h1
      obtain ⟨j₂, hj1, hj2⟩ := hs_pair j₁
      rw [hj2, hj1]
    by_cases h2 : ∃ j₁ : Fin m, D₁.edgePair.val (s₁ j₁) = z
    · obtain ⟨j₁, rfl⟩ := h2
      obtain ⟨j₂, hj1, hj2⟩ := hs_pair j₁
      rw [D₁.edgePair.apply_apply, hj1, hj2, D₂.edgePair.apply_apply]
    push Not at h1 h2
    have hstep := hedge (Φ₁ (.inl z))
    rw [multiSplice_edgePair_apply, multiRawAlpha_inl_other D₁ P rP s₁ h1 h2,
      hφ₀_spec, hφ₀_spec, multiSplice_edgePair_apply] at hstep
    have hraw := Φ₂.injective hstep.symm
    by_cases h1' : ∃ j₂ : Fin m, s₂ j₂ = φ₀ z
    · obtain ⟨j₂, hj₂⟩ := h1'
      rw [← hj₂, multiRawAlpha_inl_s] at hraw
      exact absurd hraw Sum.inr_ne_inl
    by_cases h2' : ∃ j₂ : Fin m, D₂.edgePair.val (s₂ j₂) = φ₀ z
    · obtain ⟨j₂, hj₂⟩ := h2'
      rw [← hj₂, multiRawAlpha_inl_edgePair_s D₂ P rP s₂ hs₂] at hraw
      exact absurd hraw Sum.inr_ne_inl
    push Not at h1' h2'
    rw [multiRawAlpha_inl_other D₂ P rP s₂ h1' h2'] at hraw
    exact (Sum.inl.inj hraw).symm
  · intro z
    have ho1 : D'₁.halfEdgeIsOver (Φ₁ (.inl z)) = D₁.halfEdgeIsOver z := by
      conv_lhs => rw [← D₁.crossing_crossingIndex_slotIndex z]
      conv_rhs => rw [← D₁.crossing_crossingIndex_slotIndex z]
      have hcr : Φ₁ (.inl (D₁.crossing (D₁.crossingIndex z) (D₁.slotIndex z))) =
          D'₁.crossing (Fin.castAdd (k * m) (D₁.crossingIndex z)) (D₁.slotIndex z) := by
        rw [multiHalfEquiv_inl_crossing, crossing_apply, multiSplice_halfEdge, Perm.one_apply]
      rw [hcr, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
        multiSplice_overPair_inl]
    have ho2 : D'₂.halfEdgeIsOver (Φ₂ (.inl (φ₀ z))) = D₂.halfEdgeIsOver (φ₀ z) := by
      conv_lhs => rw [← D₂.crossing_crossingIndex_slotIndex (φ₀ z)]
      conv_rhs => rw [← D₂.crossing_crossingIndex_slotIndex (φ₀ z)]
      have hcr : Φ₂ (.inl (D₂.crossing (D₂.crossingIndex (φ₀ z)) (D₂.slotIndex (φ₀ z)))) =
          D'₂.crossing (Fin.castAdd (k * m) (D₂.crossingIndex (φ₀ z))) (D₂.slotIndex (φ₀ z)) := by
        rw [multiHalfEquiv_inl_crossing, crossing_apply, multiSplice_halfEdge, Perm.one_apply]
      rw [hcr, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
        multiSplice_overPair_inl]
    rw [← ho2, ← hφ₀_spec, hover, ho1]
  · exact Sum.inl.inj (Φ₂.injective ((hφ₀_spec r₁).symm.trans hroot))

end SimultaneousMultiSplice

end TauCeti.PDCode
