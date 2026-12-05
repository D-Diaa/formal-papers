/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.CornerGeometry

/-!
# Inductive Corner Gluing for Dual Equivalence Graphs

Inductive classification step for connected dual equivalence graphs of degree `n ≥ 6`
(Steps (3) and (4) of Assaf's corner-gluing argument), building on the Young diagram corner
geometry and Steps (1)–(2) local embeddings from
`PaperLib.Combinatorics.DualEquivalence.CornerGeometry`.

Given a connected dual equivalence graph `G` of degree `n ≥ 6` together with the classification of
connected dual equivalence graphs of degree `n - 1`, we:

- establish compatibility across every top-color `(n - 2)`-edge via Axiom 5, rigidity of
  `stdDualEquivGraph`, Axiom 4(a), and Axiom 4(b), assembling a surjective signature- and
  involution-preserving map `Φ : V → StandardYoungTableau (ofPartition λ)`;
- prove component injectivity (`b(C) = b(C') → C = C'`) via Axiom 6 at top color `n - 2`,
  concluding that `Φ` is a `SignedColoredGraphIso G (stdDualEquivGraph λ)`.

## Main declarations

- **Inductive corner gluing**: `DualEquivalence.deg_inductive_corner_gluing`.
-/

public section

namespace DualEquivalence

open Finset SimpleGraph TauCeti

private theorem units_eq_neg_of_eq_neg {a b : ℤˣ} (h : a = -b) : b = -a := by
  rw [h, neg_neg]

private theorem units_eq_neg_of_ne {a b : ℤˣ} (h : a ≠ b) : a = -b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp_all

/-! ### Step (3): Compatibility across top-color `(n - 2)`-edges -/

section StepThree

/-- Decomposition of a standard Young tableau `T` of size `n ≥ 6` into its top three corners
`c3` (`n - 1`), `c2` (`n - 2`), `c1` (`n - 3`), and base tableau `t0` of size `n - 3`. -/
private structure Top3 {n : ℕ} (hn : 6 ≤ n) {μ : YoungDiagram} (hcard : μ.card = n)
    (T : StandardYoungTableau μ) where
  c3 : ℕ × ℕ
  hc3 : YoungDiagram.IsCorner μ c3
  c2 : ℕ × ℕ
  hc2 : YoungDiagram.IsCorner (YoungDiagram.erase μ c3) c2
  c1 : ℕ × ℕ
  hc1 : YoungDiagram.IsCorner (YoungDiagram.erase (YoungDiagram.erase μ c3) c2) c1
  t0 : StandardYoungTableau
    (YoungDiagram.erase (YoungDiagram.erase (YoungDiagram.erase μ c3) c2) c1)
  ext_t0 : StandardYoungTableau.extend hc3
    (StandardYoungTableau.extend hc2 (StandardYoungTableau.extend hc1 t0)) = T

namespace Top3

private noncomputable def ofSYT {n : ℕ} (hn : 6 ≤ n) {μ : YoungDiagram} (hcard : μ.card = n)
    (T : StandardYoungTableau μ) : Top3 hn hcard T := by
  set c3 := T.maxCell (by omega)
  have hc3 : YoungDiagram.IsCorner μ c3 := T.isCorner_maxCell (by omega)
  let T2 := StandardYoungTableau.restrict hc3 T (T.apply_maxCell (by omega))
  have h2 : (YoungDiagram.erase μ c3).card = n - 1 := by have := hc3.card_erase; omega
  set c2 := T2.maxCell (by omega)
  have hc2 : YoungDiagram.IsCorner (YoungDiagram.erase μ c3) c2 := T2.isCorner_maxCell (by omega)
  let T1 := StandardYoungTableau.restrict hc2 T2 (T2.apply_maxCell (by omega))
  have h1 : (YoungDiagram.erase (YoungDiagram.erase μ c3) c2).card = n - 2 := by
    have := hc2.card_erase; omega
  set c1 := T1.maxCell (by omega)
  have hc1 : YoungDiagram.IsCorner (YoungDiagram.erase (YoungDiagram.erase μ c3) c2) c1 :=
    T1.isCorner_maxCell (by omega)
  let T0 := StandardYoungTableau.restrict hc1 T1 (T1.apply_maxCell (by omega))
  exact ⟨c3, hc3, c2, hc2, c1, hc1, T0,
    by simp only [T0, T1, T2, StandardYoungTableau.extend_restrict]⟩

variable {n : ℕ} {hn : 6 ≤ n} {μ : YoungDiagram} {hcard : μ.card = n}
variable {T : StandardYoungTableau μ}

private abbrev d2 (P : Top3 hn hcard T) : YoungDiagram := YoungDiagram.erase μ P.c3

private abbrev d1 (P : Top3 hn hcard T) : YoungDiagram := YoungDiagram.erase P.d2 P.c2

private abbrev d0 (P : Top3 hn hcard T) : YoungDiagram := YoungDiagram.erase P.d1 P.c1

private theorem d2_card (P : Top3 hn hcard T) : P.d2.card = n - 1 := by
  have := P.hc3.card_erase; dsimp only [d2]; omega

private theorem d1_card (P : Top3 hn hcard T) : P.d1.card = n - 2 := by
  have h1 := P.hc2.card_erase; have h2 := P.d2_card; dsimp only [d1, d2] at h1 h2 ⊢; omega

private theorem d0_card (P : Top3 hn hcard T) : P.d0.card = n - 3 := by
  have h0 := P.hc1.card_erase; have h1 := P.d1_card; dsimp only [d0, d1, d2] at h0 h1 ⊢; omega

private noncomputable def ext (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0) :
    StandardYoungTableau μ :=
  StandardYoungTableau.extend P.hc3
    (StandardYoungTableau.extend P.hc2 (StandardYoungTableau.extend P.hc1 U))

private theorem ext_t0_eq (P : Top3 hn hcard T) : P.ext P.t0 = T := P.ext_t0

private theorem maxCell_ext (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0) :
    (P.ext U).maxCell (by omega) = P.c3 := maxCell_extend P.hc3 _

private theorem c3_eq_maxCell (P : Top3 hn hcard T) : P.c3 = T.maxCell (by omega) := by
  have := congrArg (fun S : StandardYoungTableau μ ↦ S.maxCell (by omega)) P.ext_t0_eq
  rwa [P.maxCell_ext] at this

private theorem cellOf_ext_n1 (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0) :
    cellOf (P.ext U) (n - 1) (by omega) = P.c3 :=
  (cellOf_congr _ (show n - 1 = μ.card - 1 by omega) (by omega)).trans (cellOf_extend_top P.hc3 _)

private theorem cellOf_ext_n2 (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0) :
    cellOf (P.ext U) (n - 2) (by omega) = P.c2 := by
  have h2 : (YoungDiagram.erase μ P.c3).card = n - 1 := P.d2_card
  exact (cellOf_extend_of_lt P.hc3 _ (k := n - 2) (by omega)).trans
    ((cellOf_congr _ (show n - 2 = (YoungDiagram.erase μ P.c3).card - 1 by omega)
      (by omega)).trans (cellOf_extend_top P.hc2 _))

private theorem cellOf_ext_n3 (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0) :
    cellOf (P.ext U) (n - 3) (by omega) = P.c1 := by
  have h2 : (YoungDiagram.erase μ P.c3).card = n - 1 := P.d2_card
  have h1 : (YoungDiagram.erase (YoungDiagram.erase μ P.c3) P.c2).card = n - 2 := P.d1_card
  exact (cellOf_extend_of_lt P.hc3 _ (k := n - 3) (by omega)).trans
    ((cellOf_extend_of_lt P.hc2 _ (k := n - 3) (by omega)).trans
      ((cellOf_congr _
        (show n - 3 = (YoungDiagram.erase (YoungDiagram.erase μ P.c3) P.c2).card - 1 by omega)
        (by omega)).trans (cellOf_extend_top P.hc1 _)))

private theorem cellOf_ext_lt (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0)
    {k : ℕ} (hk : k < P.d0.card) :
    cellOf (P.ext U) k (by have := P.d0_card; omega) = cellOf U k hk := by
  have h0 : P.d0.card = n - 3 := P.d0_card
  have h1 : (YoungDiagram.erase (YoungDiagram.erase μ P.c3) P.c2).card = n - 2 := P.d1_card
  have h2 : (YoungDiagram.erase μ P.c3).card = n - 1 := P.d2_card
  exact (cellOf_extend_of_lt P.hc3 _ (k := k) (by omega)).trans
    ((cellOf_extend_of_lt P.hc2 _ (k := k) (by omega)).trans
      (cellOf_extend_of_lt P.hc1 _ (k := k) hk))

private theorem cellOf_c3 (P : Top3 hn hcard T) : cellOf T (n - 1) (by omega) = P.c3 := by
  have := congrArg (fun S ↦ cellOf S (n - 1) (by omega)) P.ext_t0_eq.symm
  rwa [P.cellOf_ext_n1] at this

private theorem cellOf_c2 (P : Top3 hn hcard T) : cellOf T (n - 2) (by omega) = P.c2 := by
  have := congrArg (fun S ↦ cellOf S (n - 2) (by omega)) P.ext_t0_eq.symm
  rwa [P.cellOf_ext_n2] at this

private theorem cellOf_c1 (P : Top3 hn hcard T) : cellOf T (n - 3) (by omega) = P.c1 := by
  have := congrArg (fun S ↦ cellOf S (n - 3) (by omega)) P.ext_t0_eq.symm
  rwa [P.cellOf_ext_n3] at this

private theorem cellOf_t0 (P : Top3 hn hcard T) {k : ℕ} (hk : k < P.d0.card) :
    cellOf T k (by have := P.d0_card; omega) = cellOf P.t0 k hk := by
  have := congrArg (fun S ↦ cellOf S k (by have := P.d0_card; omega)) P.ext_t0_eq.symm
  rwa [P.cellOf_ext_lt P.t0 hk] at this

private theorem mem_sytDes_ext_lt (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0)
    {k : ℕ} (hk : k + 1 < P.d0.card) : k ∈ sytDes (P.ext U) ↔ k ∈ sytDes U := by
  have h0 : P.d0.card = n - 3 := P.d0_card
  have h1 : (YoungDiagram.erase (YoungDiagram.erase μ P.c3) P.c2).card = n - 2 := P.d1_card
  have h2 : (YoungDiagram.erase μ P.c3).card = n - 1 := P.d2_card; dsimp only [ext]
  rw [mem_sytDes_extend_of_lt P.hc3 _ (by omega), mem_sytDes_extend_of_lt P.hc2 _ (by omega),
    mem_sytDes_extend_of_lt P.hc1 _ hk]

private theorem sytDualEquiv_ext (P : Top3 hn hcard T) (U : StandardYoungTableau P.d0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < P.d0.card) :
    sytDualEquiv k hk1 (by have := P.d0_card; omega) (P.ext U) =
      P.ext (sytDualEquiv k hk1 hk2 U) := by
  have h0 : P.d0.card = n - 3 := P.d0_card
  have h1 : (YoungDiagram.erase (YoungDiagram.erase μ P.c3) P.c2).card = n - 2 := P.d1_card
  have h2 : (YoungDiagram.erase μ P.c3).card = n - 1 := P.d2_card; dsimp only [ext]
  rw [sytDualEquiv_extend' P.hc3 _ hk1 (by omega), sytDualEquiv_extend' P.hc2 _ hk1 (by omega),
    sytDualEquiv_extend' P.hc1 _ hk1 hk2]

private theorem ext_injective (P : Top3 hn hcard T) : Function.Injective P.ext := fun U₁ U₂ h ↦
  syt_eq_of_cellOf_eq fun k hk ↦ by
    have := P.d0_card; rw [← P.cellOf_ext_lt U₁ hk, ← P.cellOf_ext_lt U₂ hk, h]

private theorem mem_iff (P : Top3 hn hcard T) (d : ℕ × ℕ) :
    d ∈ μ ↔ d ∈ P.d1 ∨ d = P.c2 ∨ d = P.c3 := by
  by_cases h3 : d = P.c3
  · subst h3; simp [P.hc3.mem]
  · by_cases h2 : d = P.c2
    · subst h2; simp [YoungDiagram.mem_of_mem_erase P.hc2.mem]
    · simp only [Top3.d1, Top3.d2, P.hc2.mem_erase_iff, P.hc3.mem_erase_iff, h2, h3, or_false]
      exact ⟨fun h ↦ ⟨⟨h, h3⟩, h2⟩, fun h ↦ h.1.1⟩

end Top3

/-- Inside a `LocalEmbed` component `C`, the `{1, …, n - 5}`-component `D` of `v` is isomorphic to
`stdDualEquivGraph (P.d0.toPartition P.d0_card)` via `U ↦ E.ofSYT (P.ext U)`. -/
private noncomputable def localEmbed_prefix_iso {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (v : C.supp) :
    let P := Top3.ofSYT hn E.card_eq (E.toSYT v)
    let D := (G.restrictDegree (n - 3) (by omega)).allEdges.connectedComponentMk v.1
    { φ : SignedColoredGraphIso (stdDualEquivGraph (P.d0.toPartition P.d0_card))
        ((G.restrictDegree (n - 3) (by omega)).restrictSubgraph (· ∈ D.supp)) //
      ∀ U : StandardYoungTableau P.d0,
        (φ (sytEquivOfEq (YoungDiagram.ofPartition_toPartition P.d0_card).symm U)).1 =
          (E.ofSYT (P.ext U) ((P.maxCell_ext U).trans
            (P.c3_eq_maxCell.trans (E.maxCell_toSYT v)))).1 } := by
  classical
  set P := Top3.ofSYT hn E.card_eq (E.toSYT v)
  set D := (G.restrictDegree (n - 3) (by omega)).allEdges.connectedComponentMk v.1
  let f : StandardYoungTableau P.d0 → C.supp := fun U ↦
    E.ofSYT (P.ext U) ((P.maxCell_ext U).trans (P.c3_eq_maxCell.trans (E.maxCell_toSYT v)))
  have hf_t0 : (f P.t0).1 = v.1 :=
    congrArg Subtype.val (E.toSYT_injective ((E.toSYT_ofSYT _ _).trans P.ext_t0_eq))
  have hf_step : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < P.d0.card) (U : StandardYoungTableau P.d0),
      (f (sytDualEquiv k hk1 hk2 U)).1 =
        hG.degInvolution k hk1 (by have := P.d0_card; omega) (f U).1 := fun k hk1 hk2 U ↦ by
    have h0 := P.d0_card
    obtain ⟨hv', hstep⟩ := E.map_degInvolution k hk1 (by omega) (f U)
    exact congrArg Subtype.val (E.toSYT_injective (show E.toSYT (f _) = E.toSYT ⟨_, hv'⟩ by
      rw [hstep]; simp only [f, E.toSYT_ofSYT]; exact (P.sytDualEquiv_ext U hk1 hk2).symm))
  have hf_memD : ∀ U : StandardYoungTableau P.d0, (f U).1 ∈ D.supp := fun U ↦ by
    obtain ⟨ls, hls, rfl⟩ := sytDualEquiv_connected P.d0 P.t0 U
    have h0 := P.d0_card
    have hreach : ∀ (ls : List ℕ), (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < P.d0.card) →
        ∀ U₀, (G.restrictDegree (n - 3) (by omega)).allEdges.Reachable
          (f U₀).1 (f (sytDualWord ls U₀)).1 := by
      intro ls; induction ls with
      | nil => intro _ U₀; rw [sytDualWord_nil]
      | cons k ls ih =>
        intro hls U₀; have hk := hls k List.mem_cons_self
        rw [sytDualWord_cons, dite_eq_left hk]
        refine SimpleGraph.Reachable.trans ?_
          (ih (fun j hj ↦ hls j (List.mem_cons_of_mem _ hj)) _)
        by_cases heq : (f (sytDualEquiv k hk.1 hk.2 U₀)).1 = (f U₀).1
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ((SignedColoredGraph.allEdges_adj _).mpr
            ⟨k, hk.1, by omega, (SignedColoredGraph.restrictDegree_edge ..).symm ▸
              (hG.edge_iff_ne_and_degInvolution_eq hk.1 (by omega) _ _).mpr
                ⟨Ne.symm heq, (hf_step k hk.1 hk.2 U₀).symm⟩⟩)
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, ← hf_t0]
    exact (hreach ls hls P.t0).symm
  have hD_sub : ∀ x : D.supp, ∃ U : StandardYoungTableau P.d0, (f U).1 = x.1 := fun x ↦ by
    obtain ⟨w⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff D x.1).mp x.2)
    have hwalk : ∀ {a b : V} (w : (G.restrictDegree (n - 3) (by omega)).allEdges.Walk a b),
        (∃ U, (f U).1 = b) → ∃ U', (f U').1 = a := by
      intro a b w; induction w with
      | nil => exact id
      | @cons p q r hpq _ ih =>
        rintro hb; obtain ⟨Uq, hUq⟩ := ih hb
        obtain ⟨k, hk1, hk2, hadj⟩ := (SignedColoredGraph.allEdges_adj _).mp hpq
        rw [SignedColoredGraph.restrictDegree_edge] at hadj; have := P.d0_card
        exact ⟨sytDualEquiv k hk1 (by omega) Uq, (hf_step k hk1 (by omega) Uq).trans
          (hUq ▸ hG.degInvolution_eq_of_edge hk1 (by omega) hadj.symm)⟩
    exact hwalk w ⟨P.t0, hf_t0⟩
  let hpart := YoungDiagram.ofPartition_toPartition P.d0_card
  let g : StandardYoungTableau (YoungDiagram.ofPartition (P.d0.toPartition P.d0_card)) → D.supp :=
    fun U ↦ ⟨(f (sytEquivOfEq hpart U)).1, hf_memD _⟩
  have hg_bij : Function.Bijective g :=
    ⟨fun U₁ U₂ h ↦ (sytEquivOfEq hpart).injective (P.ext_injective (by
      have h1 : f (sytEquivOfEq hpart U₁) = f (sytEquivOfEq hpart U₂) :=
        Subtype.ext (congrArg (fun x : D.supp ↦ x.1) h)
      simpa [f, E.toSYT_ofSYT] using congrArg E.toSYT h1)),
     fun x ↦ let ⟨U, hU⟩ := hD_sub x; ⟨(sytEquivOfEq hpart).symm U, Subtype.ext (by simp [g, hU])⟩⟩
  refine ⟨⟨Equiv.ofBijective g hg_bij, ?_, ?_⟩, fun U ↦ by
    change (f (sytEquivOfEq hpart (sytEquivOfEq hpart.symm U))).1 = (f U).1
    rw [sytEquivOfEq_trans, sytEquivOfEq_rfl]⟩
  · intro U j; have := P.d0_card
    simp only [Equiv.ofBijective_apply, SignedColoredGraph.restrictSubgraph_sig,
      SignedColoredGraph.restrictDegree_sig]
    have hG_iff : G.sig (g U).1 ⟨j.1, by omega⟩ = 1 ↔ j.1 ∈ sytDes U := by
      have := E.sig_iff (f (sytEquivOfEq hpart U)) ⟨j.1, by omega⟩
      simp only [f, E.toSYT_ofSYT] at this
      rw [show (g U).1 = (f (sytEquivOfEq hpart U)).1 from rfl, this,
        P.mem_sytDes_ext_lt _ (by omega), sytEquivOfEq_sytDes]
    have hstd_iff := stdDualEquivGraph_sig_eq_one_iff (P.d0.toPartition P.d0_card) U j
    rcases Int.units_eq_one_or (G.sig (g U).1 ⟨j.1, by omega⟩) with h1 | h1
    · rw [h1, hstd_iff.mpr (hG_iff.mp h1)]
    · rcases Int.units_eq_one_or ((stdDualEquivGraph _).sig U j) with h2 | h2
      · exact absurd (hG_iff.mpr (hstd_iff.mp h2)) (by rw [h1]; decide)
      · rw [h1, h2]
  · intro i hi1 hi2 U₁ U₂; have := P.d0_card
    have hcard_p : (YoungDiagram.ofPartition (P.d0.toPartition P.d0_card)).card = n - 3 :=
      YoungDiagram.card_ofPartition _
    simp only [Equiv.ofBijective_apply, SignedColoredGraph.restrictSubgraph_edge_adj,
      SignedColoredGraph.restrictDegree_edge, stdDualEquivGraph_edge_adj]
    rw [hG.edge_iff_ne_and_degInvolution_eq hi1 (by omega),
      ← hf_step i hi1 (by omega) (sytEquivOfEq hpart U₁)]
    have hstep_eq := sytEquivOfEq_sytDualEquiv hpart i hi1 (by omega) U₁
    exact ⟨fun ⟨hne, heq⟩ ↦ ⟨fun h ↦ hne (congrArg (fun X ↦ (g X).1) h),
        hg_bij.1 (Subtype.ext (by dsimp [g]; rwa [← hstep_eq]))⟩,
      fun ⟨hne, h⟩ ↦ ⟨fun h' ↦ hne (hg_bij.1 (Subtype.ext h')),
        by subst h; dsimp [g]; rw [hstep_eq]⟩⟩

/-- Axiom 5 + Axiom 2: across an `(n - 2)`-edge `{v, w}`, `degInvolution (n - 2)` restricts to a
`SignedColoredGraphIso` between the `{1, …, n - 5}`-components of `v` and `w`. -/
private noncomputable def step3_comm_iso {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G) (hn : 6 ≤ n)
    {v w : V} (hvw : (G.edge (n - 2) (by omega) (by omega)).Adj v w) :
    let D := (G.restrictDegree (n - 3) (by omega)).allEdges.connectedComponentMk v
    let D' := (G.restrictDegree (n - 3) (by omega)).allEdges.connectedComponentMk w
    { φ : SignedColoredGraphIso
        ((G.restrictDegree (n - 3) (by omega)).restrictSubgraph (· ∈ D.supp))
        ((G.restrictDegree (n - 3) (by omega)).restrictSubgraph (· ∈ D'.supp)) //
      ∀ x : D.supp, (G.edge (n - 2) (by omega) (by omega)).Adj x.1 (φ x).1 } := by
  set D := (G.restrictDegree (n - 3) (by omega)).allEdges.connectedComponentMk v
  set D' := (G.restrictDegree (n - 3) (by omega)).allEdges.connectedComponentMk w
  let τ := hG.degInvolution (n - 2) (by omega) (by omega)
  have hwalk : ∀ {a b : V} (p : (G.restrictDegree (n - 3) (by omega)).allEdges.Walk a b),
      (G.edge (n - 2) (by omega) (by omega)).Adj a (τ a) →
      (G.edge (n - 2) (by omega) (by omega)).Adj b (τ b) ∧
      (G.restrictDegree (n - 3) (by omega)).allEdges.Reachable (τ a) (τ b) := by
    intro a b p; induction p with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons x y z hxy _ ih =>
      intro hx
      obtain ⟨k, hk1, hk2, hk⟩ := (SignedColoredGraph.allEdges_adj _).mp hxy
      rw [SignedColoredGraph.restrictDegree_edge] at hk
      obtain ⟨u, hku, hnu⟩ := hG.ax5 (n - 2) k (by omega) (by omega) hk1 (by omega)
        (Or.inr (by omega)) hx.symm hk
      have hu : u = τ y := (hG.degInvolution_eq_of_edge (by omega) (by omega) hnu.symm).symm
      rw [hu] at hku hnu; obtain ⟨hz, hreach⟩ := ih hnu.symm
      exact ⟨hz, SimpleGraph.Adj.reachable ((SignedColoredGraph.allEdges_adj _).mpr
        ⟨k, hk1, hk2, (SignedColoredGraph.restrictDegree_edge ..).symm ▸ hku⟩) |>.trans hreach⟩
  have hτv : τ v = w := hG.degInvolution_eq_of_edge (by omega) (by omega) hvw
  have hτw : τ w = v := hG.degInvolution_eq_of_edge (by omega) (by omega) hvw.symm
  have hfw : ∀ x : D.supp,
      (G.edge (n - 2) (by omega) (by omega)).Adj x.1 (τ x.1) ∧ τ x.1 ∈ D'.supp := fun x ↦ by
    obtain ⟨p⟩ := (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff D x.1).mp x.2)).symm
    obtain ⟨hx, hr⟩ := hwalk p (hτv.symm ▸ hvw); rw [hτv] at hr
    exact ⟨hx, (ConnectedComponent.mem_supp_iff D' _).mpr (ConnectedComponent.eq.mpr hr.symm)⟩
  have hbw : ∀ y : D'.supp, τ y.1 ∈ D.supp := fun y ↦ by
    obtain ⟨p⟩ := (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff D' y.1).mp y.2)).symm
    obtain ⟨_, hr⟩ := hwalk p (hτw.symm ▸ hvw.symm); rw [hτw] at hr
    exact (ConnectedComponent.mem_supp_iff D _).mpr (ConnectedComponent.eq.mpr hr.symm)
  let e : D.supp ≃ D'.supp :=
    { toFun := fun x ↦ ⟨τ x.1, (hfw x).2⟩, invFun := fun y ↦ ⟨τ y.1, hbw y⟩,
      left_inv := fun x ↦
        Subtype.ext (hG.degInvolution_involutive (n - 2) (by omega) (by omega) x.1)
      right_inv := fun y ↦
        Subtype.ext (hG.degInvolution_involutive (n - 2) (by omega) (by omega) y.1) }
  refine ⟨⟨e, fun x j ↦ ?_, fun k hk1 hk2 x y ↦ ?_⟩, fun x ↦ (hfw x).1⟩
  · simp only [SignedColoredGraph.restrictSubgraph_sig, SignedColoredGraph.restrictDegree_sig]
    exact ((hG.ax2 (n - 2) (by omega) (by omega) (hfw x).1).2.2 ⟨j.1, by omega⟩
      (Or.inl (by dsimp; omega))).symm
  · simp only [SignedColoredGraph.restrictSubgraph_edge_adj, SignedColoredGraph.restrictDegree_edge]
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · obtain ⟨z, hkz, hnz⟩ := hG.ax5 (n - 2) k (by omega) (by omega) hk1 (by omega)
        (Or.inr (by omega)) (hfw x).1 hxy
      have hz : z = y.1 := (hG.degInvolution_eq_of_edge (by omega) (by omega) hnz.symm).symm.trans
        (hG.degInvolution_involutive (n - 2) (by omega) (by omega) y.1)
      exact hz ▸ hkz
    · obtain ⟨z, hkz, hnz⟩ := hG.ax5 (n - 2) k (by omega) (by omega) hk1 (by omega)
        (Or.inr (by omega)) (hfw x).1.symm hxy
      have hz : z = (e y).1 := (hG.degInvolution_eq_of_edge (by omega) (by omega) hnz.symm).symm
      rw [← hz]; exact hkz

/-- **Step (3), common prefix**: across any `(n - 2)`-edge `{v, w}`, `ν_T = ν_S`, `T|_ν = S|_ν`,
and all paired extensions are joined by `(n - 2)`-edges. -/
private theorem step3_common_prefix {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C C' : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (E' : LocalEmbed G hG hn C')
    (v : C.supp) (w : C'.supp) (hvw : (G.edge (n - 2) (by omega) (by omega)).Adj v.1 w.1) :
    let P := Top3.ofSYT hn E.card_eq (E.toSYT v)
    let Q := Top3.ofSYT hn E'.card_eq (E'.toSYT w)
    ∃ hν : P.d0 = Q.d0, sytEquivOfEq hν P.t0 = Q.t0 ∧
      ∀ U : StandardYoungTableau P.d0,
        ∃ (hP : (P.ext U).maxCell (by have := E.card_eq; omega) = E.corner)
          (hQ : (Q.ext (sytEquivOfEq hν U)).maxCell (by have := E'.card_eq; omega) = E'.corner),
          (G.edge (n - 2) (by omega) (by omega)).Adj (E.ofSYT (P.ext U) hP).1
            (E'.ofSYT (Q.ext (sytEquivOfEq hν U)) hQ).1 := by
  set P := Top3.ofSYT hn E.card_eq (E.toSYT v)
  set Q := Top3.ofSYT hn E'.card_eq (E'.toSYT w)
  obtain ⟨φ₁, hφ₁⟩ := localEmbed_prefix_iso E v
  obtain ⟨φ₂, hφ₂⟩ := step3_comm_iso hG hn hvw
  obtain ⟨φ₃, hφ₃⟩ := localEmbed_prefix_iso E' w
  let ψ := (φ₁.trans φ₂).trans φ₃.symm
  have hpart_eq := stdDualEquivGraph_iso_eq_shape ψ
  have hν : P.d0 = Q.d0 := by
    rw [← YoungDiagram.ofPartition_toPartition P.d0_card,
      ← YoungDiagram.ofPartition_toPartition Q.d0_card, hpart_eq]
  have hψ_id : ∀ {α β : Nat.Partition (n - 3)}
      (f : SignedColoredGraphIso (stdDualEquivGraph α) (stdDualEquivGraph β))
      (h : α = β) (X : StandardYoungTableau (YoungDiagram.ofPartition α)),
      f X = sytEquivOfEq (congrArg YoungDiagram.ofPartition h) X := by
    rintro α _ f rfl X
    rw [stdDualEquivGraph_aut_eq_refl α f, SignedColoredGraphIso.refl_apply, sytEquivOfEq_rfl]
  have hpair : ∀ U : StandardYoungTableau P.d0,
      ∃ (hP : (P.ext U).maxCell (by have := E.card_eq; omega) = E.corner)
        (hQ : (Q.ext (sytEquivOfEq hν U)).maxCell (by have := E'.card_eq; omega) = E'.corner),
        (G.edge (n - 2) (by omega) (by omega)).Adj (E.ofSYT (P.ext U) hP).1
          (E'.ofSYT (Q.ext (sytEquivOfEq hν U)) hQ).1 := fun U ↦ by
    set X := sytEquivOfEq (YoungDiagram.ofPartition_toPartition P.d0_card).symm U
    have hX : ψ X = sytEquivOfEq (YoungDiagram.ofPartition_toPartition Q.d0_card).symm
        (sytEquivOfEq hν U) := by
      rw [hψ_id ψ hpart_eq X, sytEquivOfEq_trans, sytEquivOfEq_trans]
    have hadj := hφ₂ (φ₁ X)
    have hψ_app : φ₃ (ψ X) = φ₂ (φ₁ X) := by
      simp only [ψ, SignedColoredGraphIso.trans_apply, SignedColoredGraphIso.apply_symm_apply]
    rw [← hψ_app, hX] at hadj
    exact ⟨_, _, by rw [← hφ₁ U, ← hφ₃ (sytEquivOfEq hν U)]; exact hadj⟩
  refine ⟨hν, ?_, hpair⟩
  obtain ⟨hP, hQ, hadj⟩ := hpair P.t0
  have hv_eq : (E.ofSYT (P.ext P.t0) hP).1 = v.1 :=
    congrArg Subtype.val (E.toSYT_injective ((E.toSYT_ofSYT _ _).trans P.ext_t0_eq))
  rw [hv_eq] at hadj
  have hw_eq : (E'.ofSYT (Q.ext (sytEquivOfEq hν P.t0)) hQ).1 = w.1 := by
    rw [← hG.degInvolution_eq_of_edge (by omega) (by omega) hadj,
      hG.degInvolution_eq_of_edge (by omega) (by omega) hvw]
  exact Q.ext_injective (by
    rw [Q.ext_t0_eq, ← E'.toSYT_ofSYT _ hQ]; exact congrArg E'.toSYT (Subtype.ext hw_eq))

/-- **Step (3), dichotomy**: across an `(n - 2)`-edge `{v, w}` between distinct components `C ≠ C'`
of `G.restrictDegree (n - 1)`, we have `a₁ = b₁`. -/
private theorem step3_a1_eq_b1_of_ne_comp {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C C' : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (E' : LocalEmbed G hG hn C')
    (hne : C ≠ C') (v : C.supp) (w : C'.supp)
    (hvw : (G.edge (n - 2) (by omega) (by omega)).Adj v.1 w.1) :
    (Top3.ofSYT hn E.card_eq (E.toSYT v)).c1 = (Top3.ofSYT hn E'.card_eq (E'.toSYT w)).c1 := by
  have haux : ∀ {C₁ C₂ : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
      (E₁ : LocalEmbed G hG hn C₁) (E₂ : LocalEmbed G hG hn C₂) (_ : C₁ ≠ C₂)
      (v₁ : C₁.supp) (v₂ : C₂.supp)
      (_ : (G.edge (n - 2) (by omega) (by omega)).Adj v₁.1 v₂.1),
      ¬ (Top3.ofSYT hn E₁.card_eq (E₁.toSYT v₁)).c1.1 <
        (Top3.ofSYT hn E₂.card_eq (E₂.toSYT v₂)).c1.1 := by
    intro C₁ C₂ E₁ E₂ hne' v₁ v₂ hadj hlt
    set P := Top3.ofSYT hn E₁.card_eq (E₁.toSYT v₁)
    set Q := Top3.ofSYT hn E₂.card_eq (E₂.toSYT v₂)
    obtain ⟨hν, _, hpair⟩ := step3_common_prefix E₁ E₂ v₁ v₂ hadj
    change P.d0 = Q.d0 at hν
    have hb₁ : YoungDiagram.IsAddable P.d0 Q.c1 := by rw [hν]; exact Q.hc1.isAddable_erase
    obtain ⟨c, hc, hle, hclt⟩ := exists_corner_between_addables hb₁ hlt
    let U := StandardYoungTableau.extend hc
      (StandardYoungTableau.rowSuperstandard (YoungDiagram.erase P.d0 c))
    obtain ⟨hP, hQ, hUV⟩ := hpair U
    have h0 := P.d0_card; have h0' := Q.d0_card
    have hc_U : cellOf U (n - 4) (by omega) = c :=
      (cellOf_congr U (show n - 4 = P.d0.card - 1 by omega) (by omega)).trans
        (cellOf_extend_top hc _)
    have hsig_v : G.sig (E₁.ofSYT (P.ext U) hP).1 ⟨n - 4, by omega⟩ = -1 := by
      rw [E₁.sig_cellOf_neg_iff _ (by omega), E₁.toSYT_ofSYT, P.cellOf_ext_lt U (by omega), hc_U,
        cellOf_congr _ (show n - 4 + 1 = n - 3 by omega) (by have := E₁.card_eq; omega),
        P.cellOf_ext_n3]; omega
    have hsig_w : G.sig (E₂.ofSYT (Q.ext (sytEquivOfEq hν U)) hQ).1 ⟨n - 4, by omega⟩ = 1 := by
      rw [E₂.sig_cellOf_iff _ (by omega), E₂.toSYT_ofSYT, Q.cellOf_ext_lt _ (by omega),
        cellOf_sytEquivOfEq hν U (n - 4) (by omega), hc_U,
        cellOf_congr _ (show n - 4 + 1 = n - 3 by omega) (by have := E₂.card_eq; omega),
        Q.cellOf_ext_n3]; exact hclt
    have hdbl := double_edge_of_flip_pred hG (i := n - 2) (by omega) (by omega) hUV (by
      have hfin : (⟨n - 2 - 2, by omega⟩ : Fin (n - 1)) = ⟨n - 4, by omega⟩ :=
        Fin.ext (show n - 2 - 2 = n - 4 by omega)
      rw [hfin, hsig_v, hsig_w])
    have hreach : (G.restrictDegree (n - 1) (by omega)).allEdges.Adj
        (E₁.ofSYT (P.ext U) hP).1 (E₂.ofSYT (Q.ext (sytEquivOfEq hν U)) hQ).1 :=
      (SignedColoredGraph.allEdges_adj _).mpr ⟨n - 3, by omega, by omega,
        (SignedColoredGraph.restrictDegree_edge ..).symm ▸
          (show (G.edge (n - 2 - 1) _ _).Adj _ _ from hdbl)⟩
    exact hne' (((ConnectedComponent.mem_supp_iff C₁ _).mp (E₁.ofSYT (P.ext U) hP).2).symm.trans
      ((ConnectedComponent.eq.mpr hreach.reachable).trans
        ((ConnectedComponent.mem_supp_iff C₂ _).mp (E₂.ofSYT (Q.ext (sytEquivOfEq hν U)) hQ).2)))
  set P := Top3.ofSYT hn E.card_eq (E.toSYT v)
  set Q := Top3.ofSYT hn E'.card_eq (E'.toSYT w)
  obtain ⟨hν, _, _⟩ := step3_common_prefix E E' v w hvw; change P.d0 = Q.d0 at hν
  have ha₁ : YoungDiagram.IsAddable P.d0 P.c1 := P.hc1.isAddable_erase
  have hb₁ : YoungDiagram.IsAddable P.d0 Q.c1 := by rw [hν]; exact Q.hc1.isAddable_erase
  rcases lt_trichotomy P.c1.1 Q.c1.1 with hlt | heq | hgt
  · exact absurd hlt (haux E E' hne v w hvw)
  · exact ha₁.eq_of_fst_eq hb₁ heq
  · exact absurd hgt (haux E' E hne.symm w v hvw.symm)

/-- **Step (3), same-component case**: if an `(n - 2)`-edge `{v, w}` stays inside the same
component `C`, then `E.toSYT w = sytDualEquiv (n - 2) _ _ (E.toSYT v)`. -/
private theorem step3_same_comp {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (v w : C.supp)
    (hvw : (G.edge (n - 2) (by omega) (by omega)).Adj v.1 w.1) :
    E.toSYT w = sytDualEquiv (n - 2) (by omega) (by have := E.card_eq; omega) (E.toSYT v) := by
  set P := Top3.ofSYT hn E.card_eq (E.toSYT v)
  set Q := Top3.ofSYT hn E.card_eq (E.toSYT w)
  obtain ⟨hν, ht0, _⟩ := step3_common_prefix E E v w hvw; change P.d0 = Q.d0 at hν
  have hcard := E.card_eq; have h0 := P.d0_card
  have hc3 : P.c3 = Q.c3 := P.c3_eq_maxCell.trans ((E.maxCell_toSYT v).trans
    ((E.maxCell_toSYT w).symm.trans Q.c3_eq_maxCell.symm))
  have hc1_ne_c2 : P.c1 ≠ P.c2 := (P.hc2.mem_erase_iff.mp P.hc1.mem).2
  have hmem_pair : ∀ c ∈ P.d2, c ∉ P.d0 → c = Q.c1 ∨ c = Q.c2 := fun c hmem hnot ↦ by
    have hmem' : c ∈ Q.d2 := by rwa [show Q.d2 = P.d2 by simp [Top3.d2, hc3]]
    by_cases h2 : c = Q.c2
    · exact Or.inr h2
    · left; by_contra h1
      exact hnot (hν.symm ▸ Q.hc1.mem_erase_iff.mpr ⟨Q.hc2.mem_erase_iff.mpr ⟨hmem', h2⟩, h1⟩)
  have hc1_in := hmem_pair P.c1 (YoungDiagram.mem_of_mem_erase P.hc1.mem)
    fun h ↦ (P.hc1.mem_erase_iff.mp h).2 rfl
  have hc2_in := hmem_pair P.c2 P.hc2.mem
    fun h ↦ (P.hc2.mem_erase_iff.mp (YoungDiagram.mem_of_mem_erase h)).2 rfl
  have hswap : P.c1 = Q.c2 ∧ P.c2 = Q.c1 := by
    have hne1 : P.c1 ≠ Q.c1 := fun h11 ↦ by
      have h22 : P.c2 = Q.c2 := hc2_in.resolve_left fun h21 ↦ hc1_ne_c2.symm (h21.trans h11.symm)
      refine (G.edge (n - 2) (by omega) (by omega)).ne_of_adj hvw
        (congrArg Subtype.val (E.toSYT_injective (syt_eq_of_cellOf_eq fun k hk ↦ ?_)))
      by_cases h3 : k = n - 1
      · subst h3; rw [P.cellOf_c3, Q.cellOf_c3, hc3]
      · by_cases h2 : k = n - 2
        · subst h2; rw [P.cellOf_c2, Q.cellOf_c2, h22]
        · by_cases h1 : k = n - 3
          · subst h1; rw [P.cellOf_c1, Q.cellOf_c1, h11]
          · rw [P.cellOf_t0 (by omega), Q.cellOf_t0 (by rw [← hν]; omega), ← ht0,
              cellOf_sytEquivOfEq]
    have h12 : P.c1 = Q.c2 := hc1_in.resolve_left hne1
    exact ⟨h12, hc2_in.resolve_right fun h22 ↦ hc1_ne_c2 (h12.trans h22.symm)⟩
  have hc1_cor2 : YoungDiagram.IsCorner P.d2 P.c1 := by
    rw [show P.d2 = Q.d2 by simp [Top3.d2, hc3], hswap.1]; exact Q.hc2
  have hrow_ne : P.c1.1 ≠ P.c2.1 := fun h ↦ hc1_ne_c2 (hc1_cor2.eq_of_fst_eq P.hc2 h)
  have hlt_c3 : ∀ c ∈ P.d2, P.c3.1 ≤ c.1 → sytReadingPos E.shape c < sytReadingPos E.shape P.c3 :=
    fun c hc hle ↦ (sytReadingPos_lt_iff (YoungDiagram.mem_of_mem_erase hc) P.hc3.mem).mpr <|
      (lt_or_eq_of_le hle).imp_right fun heq ↦ ⟨heq.symm, by
        by_contra hge; exact (P.hc3.mem_erase_iff.mp hc).2
          (P.hc3.eq_of_le (YoungDiagram.mem_of_mem_erase hc) ⟨heq.le, Nat.le_of_not_lt hge⟩)⟩
  have hax1 : G.sig v.1 ⟨n - 3, by omega⟩ = -G.sig v.1 ⟨n - 2, by omega⟩ := by
    simpa [show n - 2 - 1 = n - 3 by omega] using
      (hG.ax1 (n - 2) (by omega) (by omega) v.1).1.mpr ⟨w.1, hvw⟩
  have hax2 := (hG.ax2 (n - 2) (by omega) (by omega) hvw).2.1
  have hsig_v1 : G.sig v.1 ⟨n - 3, by omega⟩ = 1 ↔ P.c1.1 < P.c2.1 := by
    rw [E.sig_cellOf_iff v (by omega), P.cellOf_c1,
      cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), P.cellOf_c2]
  have hsig_v2 : G.sig v.1 ⟨n - 2, by omega⟩ = 1 ↔ P.c2.1 < P.c3.1 := by
    rw [E.sig_cellOf_iff v (by omega), P.cellOf_c2,
      cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), P.cellOf_c3]
  have hsig_w2 : G.sig w.1 ⟨n - 2, by omega⟩ = 1 ↔ P.c1.1 < P.c3.1 := by
    rw [E.sig_cellOf_iff w (by omega), Q.cellOf_c2,
      cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), Q.cellOf_c3, ← hswap.1, ← hc3]
  have hbet : sytBetween (sytReadingPos E.shape (cellOf (E.toSYT v) (n - 2 - 1) (by omega)))
      (sytReadingPos E.shape (cellOf (E.toSYT v) (n - 2 + 1) (by omega)))
      (sytReadingPos E.shape (cellOf (E.toSYT v) (n - 2) (by omega))) := by
    rw [cellOf_congr _ (show n - 2 - 1 = n - 3 by omega) (by omega), P.cellOf_c1,
      cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), P.cellOf_c3, P.cellOf_c2]
    rcases lt_or_gt_of_ne hrow_ne with h12 | h21
    · have hsv2 : G.sig v.1 ⟨n - 2, by omega⟩ = -1 := by
        have := units_eq_neg_of_eq_neg hax1; rwa [hsig_v1.mpr h12] at this
      have hsw2 : G.sig w.1 ⟨n - 2, by omega⟩ = 1 := by
        have := units_eq_neg_of_eq_neg hax2; rw [hsv2] at this; exact this
      have h32 : ¬ P.c2.1 < P.c3.1 := fun h ↦ by
        rw [hsig_v2.mpr h] at hsv2; exact absurd hsv2 (by decide)
      exact Or.inr ⟨hlt_c3 P.c2 P.hc2.mem (by omega),
        (sytReadingPos_lt_iff P.hc3.mem (YoungDiagram.mem_of_mem_erase hc1_cor2.mem)).mpr
          (Or.inl (hsig_w2.mp hsw2))⟩
    · have hsv1 : G.sig v.1 ⟨n - 3, by omega⟩ = -1 := by
        rw [E.sig_cellOf_neg_iff v (by omega), P.cellOf_c1,
          cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), P.cellOf_c2]; omega
      have hsv2 : G.sig v.1 ⟨n - 2, by omega⟩ = 1 := by
        have := units_eq_neg_of_eq_neg hax1; rw [hsv1] at this; exact this
      have hsw2 : G.sig w.1 ⟨n - 2, by omega⟩ = -1 := by
        have := units_eq_neg_of_eq_neg hax2; rwa [hsv2] at this
      have h31 : ¬ P.c1.1 < P.c3.1 := fun h ↦ by
        rw [hsig_w2.mpr h] at hsw2; exact absurd hsw2 (by decide)
      exact Or.inl ⟨hlt_c3 P.c1 hc1_cor2.mem (by omega),
        (sytReadingPos_lt_iff P.hc3.mem (YoungDiagram.mem_of_mem_erase P.hc2.mem)).mpr
          (Or.inl (hsig_v2.mp hsv2))⟩
  refine syt_eq_of_cellOf_eq fun k hk ↦ ?_
  rw [cellOf_sytDualEquiv_lower (by omega) (by omega) (E.toSYT v) hbet hk]
  split_ifs with h1 h2
  · subst h1
    rw [cellOf_congr (E.toSYT w) (show n - 2 - 1 = n - 3 by omega) (by omega), Q.cellOf_c1,
      P.cellOf_c2, hswap.2]
  · subst h2; rw [Q.cellOf_c2, cellOf_congr _ (show n - 2 - 1 = n - 3 by omega) (by omega),
      P.cellOf_c1, hswap.1]
  · by_cases h3 : k = n - 1
    · subst h3; rw [Q.cellOf_c3, P.cellOf_c3, hc3]
    · rw [Q.cellOf_t0 (by rw [← hν]; omega), P.cellOf_t0 (by omega), ← ht0, cellOf_sytEquivOfEq]

/-- **Step (3), reading-order separation**: across an `(n - 2)`-edge `{v, w}` between distinct
components `C ≠ C'`, `a₁` separates `a₂` and `a₃` by row index, and `a₃` is addable to `P.d1`. -/
private theorem step3_row_order {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C C' : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (E' : LocalEmbed G hG hn C')
    (hne : C ≠ C') (v : C.supp) (w : C'.supp)
    (hvw : (G.edge (n - 2) (by omega) (by omega)).Adj v.1 w.1) :
    let P := Top3.ofSYT hn E.card_eq (E.toSYT v)
    ((G.sig v.1 ⟨n - 3, by omega⟩ = 1 → P.c3.1 ≤ P.c1.1 ∧ P.c1.1 < P.c2.1) ∧
     (G.sig v.1 ⟨n - 3, by omega⟩ = -1 → P.c2.1 ≤ P.c1.1 ∧ P.c1.1 < P.c3.1)) ∧
    YoungDiagram.IsAddable P.d1 P.c3 := by
  set P := Top3.ofSYT hn E.card_eq (E.toSYT v)
  have hcard := E.card_eq; have h0 := P.d0_card
  have hax1 : G.sig v.1 ⟨n - 3, by omega⟩ = -G.sig v.1 ⟨n - 2, by omega⟩ := by
    simpa [show n - 2 - 1 = n - 3 by omega] using
      (hG.ax1 (n - 2) (by omega) (by omega) v.1).1.mpr ⟨w.1, hvw⟩
  have hsig1 : G.sig v.1 ⟨n - 3, by omega⟩ = 1 ↔ P.c1.1 < P.c2.1 := by
    rw [E.sig_cellOf_iff v (by omega), P.cellOf_c1,
      cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), P.cellOf_c2]
  have hsig2 : G.sig v.1 ⟨n - 2, by omega⟩ = 1 ↔ P.c2.1 < P.c3.1 := by
    rw [E.sig_cellOf_iff v (by omega), P.cellOf_c2,
      cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), P.cellOf_c3]
  have hrow : (G.sig v.1 ⟨n - 3, by omega⟩ = 1 → P.c3.1 ≤ P.c1.1 ∧ P.c1.1 < P.c2.1) ∧
      (G.sig v.1 ⟨n - 3, by omega⟩ = -1 → P.c2.1 ≤ P.c1.1 ∧ P.c1.1 < P.c3.1) := by
    by_cases hcor1 : YoungDiagram.IsCorner P.d2 P.c1
    · have hc12_ne : P.c1 ≠ P.c2 := (P.hc2.mem_erase_iff.mp P.hc1.mem).2
      have hrow_ne : P.c1.1 ≠ P.c2.1 := fun h ↦ hc12_ne (hcor1.eq_of_fst_eq P.hc2 h)
      have her_comm : YoungDiagram.erase (YoungDiagram.erase P.d2 P.c1) P.c2 = P.d0 := by
        have hc2_er : YoungDiagram.IsCorner (YoungDiagram.erase P.d2 P.c1) P.c2 :=
          (YoungDiagram.isCorner_def _ _).mpr ⟨hcor1.mem_erase_iff.mpr ⟨P.hc2.mem, hc12_ne.symm⟩,
            fun h ↦ P.hc2.right_notMem (YoungDiagram.mem_of_mem_erase h),
            fun h ↦ P.hc2.below_notMem (YoungDiagram.mem_of_mem_erase h)⟩
        ext x; simp only [Top3.d0, Top3.d1, YoungDiagram.mem_cells,
          hc2_er.mem_erase_iff, hcor1.mem_erase_iff, P.hc2.mem_erase_iff,
          P.hc1.mem_erase_iff]; tauto
      have hsub : P.d2 ≤ E.shape := fun _ hx ↦ YoungDiagram.mem_of_mem_erase hx
      have hstar : ∃ c : ℕ × ℕ, YoungDiagram.IsCorner P.d0 c ∧
          sytBetween (sytReadingPos E.shape P.c1) (sytReadingPos E.shape c)
            (sytReadingPos E.shape P.c2) := by
        rcases lt_or_gt_of_ne hrow_ne with h12 | h21
        · obtain ⟨_, c, hc, _, _, _, hp1, hp2⟩ :=
            exists_corner_strictly_between_corners hcor1 P.hc2 h12
          rw [her_comm] at hc
          have hcm : c ∈ P.d2 :=
            YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hc.mem)
          exact ⟨c, hc, Or.inr ⟨sytReadingPos_lt_of_le hsub P.hc2.mem hcm hp1,
            sytReadingPos_lt_of_le hsub hcm hcor1.mem hp2⟩⟩
        · obtain ⟨_, c, hc, _, _, _, hp1, hp2⟩ :=
            exists_corner_strictly_between_corners P.hc2 hcor1 h21
          have hcm : c ∈ P.d2 :=
            YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hc.mem)
          exact ⟨c, hc, Or.inl ⟨sytReadingPos_lt_of_le hsub hcor1.mem hcm hp1,
            sytReadingPos_lt_of_le hsub hcm P.hc2.mem hp2⟩⟩
      obtain ⟨c, hc, hbet_c⟩ := hstar
      obtain ⟨_, _, hpair⟩ := step3_common_prefix E E' v w hvw
      let U := StandardYoungTableau.extend hc
        (StandardYoungTableau.rowSuperstandard (YoungDiagram.erase P.d0 c))
      obtain ⟨hP, hQ, hUV⟩ := hpair U
      set vU := E.ofSYT (P.ext U) hP; set wU := E'.ofSYT _ hQ
      obtain ⟨huC, huSYT⟩ := E.map_degInvolution (n - 3) (by omega) (by omega) vU
      set u : C.supp := ⟨hG.degInvolution (n - 3) (by omega) (by omega) vU.1, huC⟩
      have hbet_vU : sytBetween (sytReadingPos E.shape (cellOf (E.toSYT vU) (n - 3) (by omega)))
          (sytReadingPos E.shape (cellOf (E.toSYT vU) (n - 3 - 1) (by omega)))
          (sytReadingPos E.shape (cellOf (E.toSYT vU) (n - 3 + 1) (by omega))) := by
        simp only [vU, E.toSYT_ofSYT]
        rw [P.cellOf_ext_n3, cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega),
          P.cellOf_ext_n2, cellOf_congr _ (show n - 3 - 1 = n - 4 by omega) (by omega),
          P.cellOf_ext_lt U (by omega), cellOf_congr U (show n - 4 = P.d0.card - 1 by omega)
            (by omega), cellOf_extend_top hc]
        exact hbet_c
      have hu2 : cellOf (E.toSYT u) (n - 2) (by omega) = P.c1 := by
        rw [huSYT, cellOf_congr _ (show n - 2 = n - 3 + 1 by omega) (by omega),
          cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbet_vU]
        simp only [show ¬ n - 3 + 1 = n - 3 by omega, ↓reduceIte, vU, E.toSYT_ofSYT,
          P.cellOf_ext_n3]
      have hu3 : cellOf (E.toSYT u) (n - 1) (by omega) = P.c3 := by
        rw [huSYT, cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbet_vU]
        simp only [show ¬ n - 1 = n - 3 by omega, show ¬ n - 1 = n - 3 + 1 by omega, ↓reduceIte,
          vU, E.toSYT_ofSYT, P.cellOf_ext_n1]
      have huv_adj : (G.edge (n - 3) (by omega) (by omega)).Adj vU.1 u.1 :=
        (hG.edge_iff_ne_and_degInvolution_eq (by omega) (by omega) vU.1 u.1).mpr ⟨fun heq ↦ by
          have hEq := congrArg (fun x : C.supp ↦ cellOf (E.toSYT x) (n - 2) (by omega))
            (Subtype.ext heq : vU = u)
          simp only [vU, E.toSYT_ofSYT, P.cellOf_ext_n2] at hEq
          exact hc12_ne (hu2.symm.trans hEq.symm), rfl⟩
      have hsig_eq : G.sig vU.1 ⟨n - 2, by omega⟩ = G.sig u.1 ⟨n - 2, by omega⟩ := by
        by_contra hne_sig
        have hdbl := double_edge_of_flip_succ hG (i := n - 2) (by omega) (by omega)
          (show (G.edge (n - 2 - 1) _ _).Adj vU.1 u.1 from huv_adj) (units_eq_neg_of_ne hne_sig)
        have huw : u.1 = wU.1 := by
          rw [← hG.degInvolution_eq_of_edge (by omega) (by omega) hdbl,
            hG.degInvolution_eq_of_edge (by omega) (by omega) hUV]
        exact hne (((ConnectedComponent.mem_supp_iff C u.1).mp u.2).symm.trans
          (huw ▸ (ConnectedComponent.mem_supp_iff C' wU.1).mp wU.2))
      have hiff : P.c2.1 < P.c3.1 ↔ P.c1.1 < P.c3.1 := by
        have h1 : G.sig vU.1 ⟨n - 2, by omega⟩ = 1 ↔ P.c2.1 < P.c3.1 := by
          rw [E.sig_cellOf_iff vU (by omega)]; simp only [vU, E.toSYT_ofSYT]
          rw [P.cellOf_ext_n2, cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega),
            P.cellOf_ext_n1]
        have h2 : G.sig u.1 ⟨n - 2, by omega⟩ = 1 ↔ P.c1.1 < P.c3.1 := by
          rw [E.sig_cellOf_iff u (by omega), hu2,
            cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), hu3]
        rw [← h1, hsig_eq, h2]
      refine ⟨fun h1 ↦ ⟨?_, hsig1.mp h1⟩, fun hm1 ↦ ⟨?_, ?_⟩⟩
      · have h2 : G.sig v.1 ⟨n - 2, by omega⟩ = -1 := by
          have := units_eq_neg_of_eq_neg hax1; rwa [h1] at this
        have hnot : ¬ P.c2.1 < P.c3.1 := fun h ↦ by
          rw [hsig2.mpr h] at h2; exact absurd h2 (by decide)
        have := mt hiff.mpr hnot; omega
      · have hnot : ¬ P.c1.1 < P.c2.1 := fun h ↦ by
          rw [hsig1.mpr h] at hm1; exact absurd hm1 (by decide)
        omega
      · have h2 : G.sig v.1 ⟨n - 2, by omega⟩ = 1 := by
          have := units_eq_neg_of_eq_neg hax1; rw [hm1] at this; exact this
        exact hiff.mp (hsig2.mp h2)
    · have hne_cor : (P.c1.1, P.c1.2 + 1) ∈ P.d2 ∨ (P.c1.1 + 1, P.c1.2) ∈ P.d2 := by
        rw [YoungDiagram.isCorner_def] at hcor1; push Not at hcor1
        by_contra h; push Not at h; exact h.2 (hcor1 (YoungDiagram.mem_of_mem_erase P.hc1.mem) h.1)
      have hadj_c2 : P.c2 = (P.c1.1, P.c1.2 + 1) ∨ P.c2 = (P.c1.1 + 1, P.c1.2) := by
        rcases hne_cor with hr | hd
        · left; by_contra hne2
          exact P.hc1.right_notMem (P.hc2.mem_erase_iff.mpr ⟨hr, fun h ↦ hne2 h.symm⟩)
        · right; by_contra hne2
          exact P.hc1.below_notMem (P.hc2.mem_erase_iff.mpr ⟨hd, fun h ↦ hne2 h.symm⟩)
      rcases hadj_c2 with hright | hdown
      · refine ⟨fun h1 ↦ by have := hsig1.mp h1; rw [hright] at this; dsimp at this; omega,
          fun hm1 ↦ ?_⟩
        have h2 : G.sig v.1 ⟨n - 2, by omega⟩ = 1 := by
          have := units_eq_neg_of_eq_neg hax1; rw [hm1] at this; exact this
        have h23 := hsig2.mp h2; rw [hright] at h23 ⊢; dsimp at h23 ⊢; omega
      · refine ⟨fun h1 ↦ ?_, fun hm1 ↦ by
          have hlt : P.c1.1 < P.c2.1 := by rw [hdown]; dsimp; omega
          rw [hsig1.mpr hlt] at hm1; exact absurd hm1 (by decide)⟩
        have h2 : G.sig v.1 ⟨n - 2, by omega⟩ = -1 := by
          have := units_eq_neg_of_eq_neg hax1; rwa [h1] at this
        have hnot23 : ¬ P.c2.1 < P.c3.1 := fun h ↦ by
          rw [hsig2.mpr h] at h2; exact absurd h2 (by decide)
        refine ⟨?_, by rw [hdown]; dsimp; omega⟩
        by_contra hgt
        have h3eq : P.c3.1 = P.c1.1 + 1 := by rw [hdown] at hnot23; dsimp at hnot23; omega
        have h23col : P.c2.2 < P.c3.2 := by
          by_contra hge
          exact (P.hc3.mem_erase_iff.mp P.hc2.mem).2 (P.hc3.eq_of_le
            (YoungDiagram.mem_of_mem_erase P.hc2.mem) ⟨by rw [hdown, h3eq], Nat.le_of_not_lt hge⟩)
        have hcol_eq : P.c2.2 = P.c1.2 := by rw [hdown]
        have hr_mem : (P.c1.1, P.c1.2 + 1) ∈ E.shape :=
          E.shape.up_left_mem (by omega : P.c1.1 ≤ P.c3.1)
            (by omega : P.c1.2 + 1 ≤ P.c3.2) P.hc3.mem
        exact P.hc1.right_notMem (P.hc2.mem_erase_iff.mpr ⟨P.hc3.mem_erase_iff.mpr ⟨hr_mem,
          fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega⟩,
          fun h ↦ by rw [hdown] at h; have := congrArg Prod.fst h; dsimp at this; omega⟩)
  refine ⟨hrow, (YoungDiagram.isAddable_def P.d1 P.c3).mpr
    ⟨fun h ↦ P.hc3.isAddable_erase.notMem (YoungDiagram.mem_of_mem_erase h), fun d hd ↦ ?_⟩⟩
  refine P.hc2.mem_erase_iff.mpr ⟨P.hc3.isAddable_erase.mem_of_lt hd, fun heq ↦ ?_⟩
  subst heq
  rcases Int.units_eq_one_or (G.sig v.1 ⟨n - 3, by omega⟩) with h1 | hm1
  · have := hrow.1 h1; have := hd.le.1; omega
  · have hr := hrow.2 hm1; have hle2 : P.c2.2 ≤ P.c3.2 := hd.le.2
    have hdown_eq : (P.c2.1 + 1, P.c2.2) = P.c3 := by
      by_contra hne_d
      exact P.hc2.below_notMem (P.hc3.isAddable_erase.mem_of_lt
        (lt_of_le_of_ne ⟨by omega, hle2⟩ hne_d))
    have h3row : P.c3.1 = P.c2.1 + 1 := (congrArg Prod.fst hdown_eq).symm
    have h12row : P.c1.1 = P.c2.1 := by omega
    have h12col : P.c1.2 < P.c2.2 := by
      by_contra hge
      exact (P.hc2.mem_erase_iff.mp P.hc1.mem).2
        (P.hc2.eq_of_le (YoungDiagram.mem_of_mem_erase P.hc1.mem)
          ⟨h12row.symm.le, Nat.le_of_not_lt hge⟩)
    have h3col : P.c3.2 = P.c2.2 := (congrArg Prod.snd hdown_eq).symm
    have hmem_d0 : (P.c3.1, P.c1.2) ∈ P.d0 :=
      P.hc1.mem_erase_iff.mpr ⟨P.hc2.mem_erase_iff.mpr
        ⟨P.hc3.isAddable_erase.mem_of_lt (lt_of_le_of_ne ⟨le_rfl, by omega⟩
            fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega),
          fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega⟩,
        fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega⟩
    have hc1_d0 : P.c1 ∈ P.d0 := P.d0.up_left_mem (by omega : P.c1.1 ≤ P.c3.1) le_rfl hmem_d0
    exact (P.hc1.mem_erase_iff.mp hc1_d0).2 rfl

/-- Helper for `step3_b2_b3_eq`: apply `degInvolution (n - 4)` to `E.ofSYT (P.ext U) hP` when
`cellOf U (n - 4) = c` and `cellOf U (n - 5) = c'` sit around `P.c1` in reading order. -/
private theorem step3_top4_swap {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (v : C.supp)
    (P : Top3 hn E.card_eq (E.toSYT v))
    (U : StandardYoungTableau P.d0)
    (hP : (P.ext U).maxCell (by have := E.card_eq; omega) = E.corner)
    {c c' : ℕ × ℕ} (hcne : c ≠ P.c1)
    (hUc : cellOf U (n - 4) (by have := P.d0_card; omega) = c)
    (hUc' : cellOf U (n - 5) (by have := P.d0_card; omega) = c')
    (hbet : sytBetween (sytReadingPos E.shape c) (sytReadingPos E.shape c')
      (sytReadingPos E.shape P.c1)) :
    ∃ x₄ : C.supp,
      (G.edge (n - 4) (by omega) (by omega)).Adj (E.ofSYT (P.ext U) hP).1 x₄.1 ∧
      cellOf (E.toSYT x₄) (n - 4) (by have := E.card_eq; omega) = P.c1 ∧
      cellOf (E.toSYT x₄) (n - 3) (by have := E.card_eq; omega) = c ∧
      cellOf (E.toSYT x₄) (n - 2) (by have := E.card_eq; omega) = P.c2 ∧
      cellOf (E.toSYT x₄) (n - 1) (by have := E.card_eq; omega) = P.c3 := by
  have hcard := E.card_eq; have h0 := P.d0_card
  set vU := E.ofSYT (P.ext U) hP
  have hbetP : sytBetween (sytReadingPos E.shape (cellOf (E.toSYT vU) (n - 4) (by omega)))
      (sytReadingPos E.shape (cellOf (E.toSYT vU) (n - 4 - 1) (by omega)))
      (sytReadingPos E.shape (cellOf (E.toSYT vU) (n - 4 + 1) (by omega))) := by
    simp only [vU, E.toSYT_ofSYT]
    rw [P.cellOf_ext_lt U (by omega), hUc,
      cellOf_congr _ (show n - 4 - 1 = n - 5 by omega) (by omega), P.cellOf_ext_lt U (by omega),
      hUc', cellOf_congr _ (show n - 4 + 1 = n - 3 by omega) (by omega), P.cellOf_ext_n3]
    exact hbet
  obtain ⟨hxC, hxSYT⟩ := E.map_degInvolution (n - 4) (by omega) (by omega) vU
  set x₄ : C.supp := ⟨hG.degInvolution (n - 4) (by omega) (by omega) vU.1, hxC⟩
  have hx4 : cellOf (E.toSYT x₄) (n - 4) (by omega) = P.c1 := by
    rw [hxSYT, cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbetP, ite_eq_left rfl]
    simp only [vU, E.toSYT_ofSYT]
    rw [cellOf_congr _ (show n - 4 + 1 = n - 3 by omega) (by omega), P.cellOf_ext_n3]
  have hx3 : cellOf (E.toSYT x₄) (n - 3) (by omega) = c := by
    rw [hxSYT, cellOf_congr _ (show n - 3 = n - 4 + 1 by omega) (by omega),
      cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbetP,
      ite_eq_right (by omega), ite_eq_left rfl]
    simp only [vU, E.toSYT_ofSYT]; rw [P.cellOf_ext_lt U (by omega), hUc]
  have hx2 : cellOf (E.toSYT x₄) (n - 2) (by omega) = P.c2 := by
    rw [hxSYT, cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbetP,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [vU, E.toSYT_ofSYT, P.cellOf_ext_n2]
  have hx1 : cellOf (E.toSYT x₄) (n - 1) (by omega) = P.c3 := by
    rw [hxSYT, cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbetP,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [vU, E.toSYT_ofSYT, P.cellOf_ext_n1]
  have hvx : (G.edge (n - 4) (by omega) (by omega)).Adj vU.1 x₄.1 :=
    (hG.edge_iff_ne_and_degInvolution_eq (by omega) (by omega) vU.1 x₄.1).mpr ⟨fun heq ↦ by
      have h := congrArg (fun z : C.supp ↦ cellOf (E.toSYT z) (n - 3) (by omega))
        (Subtype.ext heq : vU = x₄)
      simp only [vU, E.toSYT_ofSYT, P.cellOf_ext_n3] at h; exact hcne (hx3.symm.trans h.symm), rfl⟩
  exact ⟨x₄, hvx, hx4, hx3, hx2, hx1⟩

/-- **Step (3), corner swap (`b₂ = a₃` and `b₃ = a₂`)**: across an `(n - 2)`-edge `{v, w}` between
distinct components `C ≠ C'` with `G.sig v (n - 3) = 1`, we have `Q.c2 = P.c3` and `Q.c3 = P.c2`. -/
private theorem step3_b2_b3_eq {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C C' : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (E' : LocalEmbed G hG hn C')
    (hne : C ≠ C') (v : C.supp) (w : C'.supp)
    (hvw : (G.edge (n - 2) (by omega) (by omega)).Adj v.1 w.1)
    (hsv : G.sig v.1 ⟨n - 3, by omega⟩ = 1) :
    let P := Top3.ofSYT hn E.card_eq (E.toSYT v)
    let Q := Top3.ofSYT hn E'.card_eq (E'.toSYT w)
    Q.c2 = P.c3 ∧ Q.c3 = P.c2 := by
  set P := Top3.ofSYT hn E.card_eq (E.toSYT v)
  set Q := Top3.ofSYT hn E'.card_eq (E'.toSYT w)
  have hcardP := E.card_eq; have hcardQ := E'.card_eq
  have h0P := P.d0_card; have h0Q := Q.d0_card
  obtain ⟨hν, _, hpair⟩ := step3_common_prefix E E' v w hvw; change P.d0 = Q.d0 at hν
  have ha1b1 : P.c1 = Q.c1 := step3_a1_eq_b1_of_ne_comp E E' hne v w hvw
  have hκ : P.d1 = Q.d1 := by
    dsimp only [Top3.d1]; rw [← P.hc1.addCell_erase, ← Q.hc1.addCell_erase]
    change YoungDiagram.addCell P.d0 P.c1 = YoungDiagram.addCell Q.d0 Q.c1; rw [hν, ha1b1]
  have hsw : G.sig w.1 ⟨n - 3, by omega⟩ = -1 := by
    have h2 : G.sig v.1 ⟨n - 3, by omega⟩ = -G.sig w.1 ⟨n - 3, by omega⟩ := by
      simpa [show n - 2 - 1 = n - 3 by omega] using (hG.ax2 (n - 2) (by omega) (by omega) hvw).1
    have := units_eq_neg_of_eq_neg h2; rwa [hsv] at this
  obtain ⟨hrowP, ha3_add⟩ := step3_row_order E E' hne v w hvw
  obtain ⟨hrowQ, hb3_add_Q⟩ := step3_row_order E' E hne.symm w v hvw.symm
  change YoungDiagram.IsAddable P.d1 P.c3 at ha3_add
  change YoungDiagram.IsAddable Q.d1 Q.c3 at hb3_add_Q
  obtain ⟨h31P, h12P⟩ := hrowP.1 hsv; obtain ⟨h21Q, h13Q⟩ := hrowQ.2 hsw
  change P.c3.1 ≤ P.c1.1 at h31P; change P.c1.1 < P.c2.1 at h12P
  change Q.c2.1 ≤ Q.c1.1 at h21Q; change Q.c1.1 < Q.c3.1 at h13Q
  rw [← ha1b1] at h21Q h13Q
  have ha2_add : YoungDiagram.IsAddable P.d1 P.c2 := P.hc2.isAddable_erase
  have hb2_add : YoungDiagram.IsAddable P.d1 Q.c2 := hκ ▸ Q.hc2.isAddable_erase
  have hb3_add : YoungDiagram.IsAddable P.d1 Q.c3 := hκ ▸ hb3_add_Q
  let I := G.intervalEdges (n - 4) (n - 2) (by omega) (by omega)
  have hmemK : ∀ {K : I.ConnectedComponent} {a b : V} (ha : a ∈ K.supp) {k : ℕ}
      (hk1 : n - 4 ≤ k) (hk2 : k ≤ n - 2) (hab : (G.edge k (by omega) (by omega)).Adj a b),
      b ∈ K.supp := fun {K _ _} ha {k} hk1 hk2 hab ↦ (ConnectedComponent.mem_supp_iff K _).mpr
    ((ConnectedComponent.eq.mpr ((G.intervalEdges_adj (by omega) (by omega)).mpr
      ⟨k, hk1, hk2, hab⟩).reachable.symm).trans ((ConnectedComponent.mem_supp_iff K _).mp ha))
  have hbuild : ∀ (c : ℕ × ℕ) (hc : YoungDiagram.IsCorner P.d1 c) (hcne : c ≠ P.c1),
      ∃ (vU x₄ : C.supp) (wU y₄ : C'.supp) (K : I.ConnectedComponent)
        (_ : vU.1 ∈ K.supp) (_ : wU.1 ∈ K.supp) (_ : x₄.1 ∈ K.supp) (_ : y₄.1 ∈ K.supp),
        (G.edge (n - 2) (by omega) (by omega)).Adj vU.1 wU.1 ∧
        ¬ (G.edge (n - 3) (by omega) (by omega)).Adj vU.1 wU.1 ∧
        (G.edge (n - 4) (by omega) (by omega)).Adj vU.1 x₄.1 ∧
        (G.edge (n - 4) (by omega) (by omega)).Adj wU.1 y₄.1 ∧
        cellOf (E.toSYT x₄) (n - 4) (by omega) = P.c1 ∧
        cellOf (E.toSYT x₄) (n - 3) (by omega) = c ∧
        cellOf (E.toSYT x₄) (n - 2) (by omega) = P.c2 ∧
        cellOf (E.toSYT x₄) (n - 1) (by omega) = P.c3 ∧
        cellOf (E'.toSYT y₄) (n - 4) (by omega) = P.c1 ∧
        cellOf (E'.toSYT y₄) (n - 3) (by omega) = c ∧
        cellOf (E'.toSYT y₄) (n - 2) (by omega) = Q.c2 ∧
        cellOf (E'.toSYT y₄) (n - 1) (by omega) = Q.c3 := by
    intro c hc hcne
    have hrow_ne : c.1 ≠ P.c1.1 := fun h ↦ hcne (hc.eq_of_fst_eq P.hc1 h)
    have hc_ν : YoungDiagram.IsCorner P.d0 c :=
      (YoungDiagram.isCorner_def _ _).mpr ⟨P.hc1.mem_erase_iff.mpr ⟨hc.mem, hcne⟩,
        fun h ↦ hc.right_notMem (YoungDiagram.mem_of_mem_erase h),
        fun h ↦ hc.below_notMem (YoungDiagram.mem_of_mem_erase h)⟩
    have her_comm : YoungDiagram.erase (YoungDiagram.erase P.d1 c) P.c1 =
        YoungDiagram.erase P.d0 c := by
      have hp_er : YoungDiagram.IsCorner (YoungDiagram.erase P.d1 c) P.c1 :=
        (YoungDiagram.isCorner_def _ _).mpr ⟨hc.mem_erase_iff.mpr ⟨P.hc1.mem, hcne.symm⟩,
          fun h ↦ P.hc1.right_notMem (YoungDiagram.mem_of_mem_erase h),
          fun h ↦ P.hc1.below_notMem (YoungDiagram.mem_of_mem_erase h)⟩
      ext x; simp only [Top3.d0, YoungDiagram.mem_cells, hp_er.mem_erase_iff, hc.mem_erase_iff,
        hc_ν.mem_erase_iff, P.hc1.mem_erase_iff]; tauto
    have hc'_ex : ∃ c' : ℕ × ℕ, YoungDiagram.IsCorner (YoungDiagram.erase P.d0 c) c' ∧
        sytBetween (sytReadingPos P.d1 c) (sytReadingPos P.d1 c') (sytReadingPos P.d1 P.c1) := by
        rcases lt_or_gt_of_ne hrow_ne with hlt | hgt
        · obtain ⟨_, c', hc', _, _, _, hp1, hp2⟩ :=
            exists_corner_strictly_between_corners hc P.hc1 hlt
          rw [her_comm] at hc'; exact ⟨c', hc', Or.inr ⟨hp1, hp2⟩⟩
        · obtain ⟨_, c', hc', _, _, _, hp1, hp2⟩ :=
            exists_corner_strictly_between_corners P.hc1 hc hgt
          exact ⟨c', hc', Or.inl ⟨hp1, hp2⟩⟩
    obtain ⟨c', hc', hbet_c'⟩ := hc'_ex; have hc_card := hc_ν.card_erase
    let U := StandardYoungTableau.extend hc_ν (StandardYoungTableau.extend hc'
      (StandardYoungTableau.rowSuperstandard (YoungDiagram.erase (YoungDiagram.erase P.d0 c) c')))
    obtain ⟨hP, hQ, hUV⟩ := hpair U
    have hUc : cellOf U (n - 4) (by omega) = c :=
      (cellOf_congr U (show n - 4 = P.d0.card - 1 by omega) (by omega)).trans
        (cellOf_extend_top hc_ν _)
    have hUc' : cellOf U (n - 5) (by omega) = c' :=
      (cellOf_extend_of_lt hc_ν _ (k := n - 5) (by omega)).trans
        ((cellOf_congr _ (show n - 5 = (YoungDiagram.erase P.d0 c).card - 1 by omega)
          (by omega)).trans (cellOf_extend_top hc' _))
    have hc'_mem : c' ∈ P.d1 :=
      YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hc'.mem)
    have hbet_gen : ∀ {D : YoungDiagram} (_ : P.d1 ≤ D),
        sytBetween (sytReadingPos D c) (sytReadingPos D c') (sytReadingPos D P.c1) := fun {D} hsub ↦
      hbet_c'.imp (fun ⟨h1, h2⟩ ↦ ⟨sytReadingPos_lt_of_le hsub hc.mem hc'_mem h1,
          sytReadingPos_lt_of_le hsub hc'_mem P.hc1.mem h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨sytReadingPos_lt_of_le hsub P.hc1.mem hc'_mem h1,
          sytReadingPos_lt_of_le hsub hc'_mem hc.mem h2⟩)
    obtain ⟨x₄, hvx, hx4, hx3, hx2, hx1⟩ := step3_top4_swap E v P U hP hcne hUc hUc'
      (hbet_gen fun _ hx ↦ YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hx))
    obtain ⟨y₄, hwy, hy4, hy3, hy2, hy1⟩ := step3_top4_swap E' w Q (sytEquivOfEq hν U) hQ
      (ha1b1 ▸ hcne)
      ((cellOf_sytEquivOfEq hν U (n - 4) (by omega)).trans hUc)
      ((cellOf_sytEquivOfEq hν U (n - 5) (by omega)).trans hUc')
      (ha1b1 ▸ hbet_gen fun _ hx ↦
        YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase (hκ ▸ hx)))
    have hnot_dbl : ¬ (G.edge (n - 3) (by omega) (by omega)).Adj
        (E.ofSYT (P.ext U) hP).1 (E'.ofSYT (Q.ext (sytEquivOfEq hν U)) hQ).1 := fun h3 ↦ by
      have hreach : (G.restrictDegree (n - 1) (by omega)).allEdges.Adj _ _ :=
        (SignedColoredGraph.allEdges_adj _).mpr ⟨n - 3, by omega, by omega,
          (SignedColoredGraph.restrictDegree_edge ..).symm ▸ h3⟩
      exact hne (((ConnectedComponent.mem_supp_iff C _).mp (E.ofSYT (P.ext U) hP).2).symm.trans
        ((ConnectedComponent.eq.mpr hreach.reachable).trans
          ((ConnectedComponent.mem_supp_iff C' _).mp (E'.ofSYT _ hQ).2)))
    let K := I.connectedComponentMk (E.ofSYT (P.ext U) hP).1
    have hvK : (E.ofSYT (P.ext U) hP).1 ∈ K.supp := (ConnectedComponent.mem_supp_iff K _).mpr rfl
    have hwK := hmemK hvK (by omega) le_rfl hUV
    exact ⟨_, x₄, _, y₄, K, hvK, hwK, hmemK hvK le_rfl (by omega) hvx,
      hmemK hwK le_rfl (by omega) hwy, hUV, hnot_dbl, hvx, hwy,
      hx4, hx3, hx2, hx1, hy4.trans ha1b1.symm, hy3, hy2, hy1⟩
  refine ⟨?_, ?_⟩
  · by_contra hne23
    have hsep : ∃ c : ℕ × ℕ, YoungDiagram.IsCorner P.d1 c ∧ c.1 < P.c1.1 ∧
        ((P.c3.1 ≤ c.1 ∧ c.1 < Q.c2.1) ∨ (Q.c2.1 ≤ c.1 ∧ c.1 < P.c3.1)) := by
      rcases lt_trichotomy P.c3.1 Q.c2.1 with hlt | heq | hgt
      · obtain ⟨c, hc, h1, h2⟩ := exists_corner_between_addables hb2_add hlt
        exact ⟨c, hc, by omega, Or.inl ⟨h1, h2⟩⟩
      · exact absurd (hb2_add.eq_of_fst_eq ha3_add heq.symm) hne23
      · obtain ⟨c, hc, h1, h2⟩ := exists_corner_between_addables ha3_add hgt
        exact ⟨c, hc, by omega, Or.inr ⟨h1, h2⟩⟩
    obtain ⟨c, hc, hc_lt, hbranch⟩ := hsep
    obtain ⟨vU, x₄, wU, y₄, K, hvK, hwK, hxK, hyK, hUV, hnot_dbl, hvx, hwy,
      hx4, hx3, hx2, hx1, _, hy3, hy2, hy1⟩ :=
      hbuild c hc (fun h ↦ by have := congrArg Prod.fst h; omega)
    have hbet_x4 : sytBetween (sytReadingPos E.shape (cellOf (E.toSYT x₄) (n - 3) (by omega)))
        (sytReadingPos E.shape (cellOf (E.toSYT x₄) (n - 3 - 1) (by omega)))
        (sytReadingPos E.shape (cellOf (E.toSYT x₄) (n - 3 + 1) (by omega))) := by
      rw [hx3, cellOf_congr _ (show n - 3 - 1 = n - 4 by omega) (by omega), hx4,
        cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), hx2]
      exact Or.inr ⟨(sytReadingPos_lt_iff (YoungDiagram.mem_of_mem_erase P.hc2.mem)
        (YoungDiagram.mem_of_mem_erase
          (YoungDiagram.mem_of_mem_erase P.hc1.mem))).mpr (Or.inl h12P),
        (sytReadingPos_lt_iff
          (YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase P.hc1.mem))
          (YoungDiagram.mem_of_mem_erase
            (YoungDiagram.mem_of_mem_erase hc.mem))).mpr (Or.inl hc_lt)⟩
    obtain ⟨hx5C, hx5SYT⟩ := E.map_degInvolution (n - 3) (by omega) (by omega) x₄
    set x₅ : C.supp := ⟨hG.degInvolution (n - 3) (by omega) (by omega) x₄.1, hx5C⟩
    have hx5_2 : cellOf (E.toSYT x₅) (n - 2) (by omega) = c := by
      rw [hx5SYT, cellOf_congr _ (show n - 2 = n - 3 + 1 by omega) (by omega),
        cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbet_x4,
        ite_eq_right (by omega), ite_eq_left rfl, hx3]
    have hx5_1 : cellOf (E.toSYT x₅) (n - 1) (by omega) = P.c3 := by
      rw [hx5SYT, cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbet_x4,
        ite_eq_right (by omega), ite_eq_right (by omega), hx1]
    have hxx5 : (G.edge (n - 3) (by omega) (by omega)).Adj x₄.1 x₅.1 :=
      (hG.edge_iff_ne_and_degInvolution_eq (by omega) (by omega) x₄.1 x₅.1).mpr ⟨fun heq ↦ by
        have h := congrArg (fun z : C.supp ↦ cellOf (E.toSYT z) (n - 2) (by omega))
          (Subtype.ext heq : x₄ = x₅)
        rw [hx2, hx5_2] at h; have := congrArg Prod.fst h; omega, rfl⟩
    have hflip := threeColor_flip_iff hG hn hvK hwK hxK hyK (hmemK hxK (by omega) (by omega) hxx5)
      hUV hnot_dbl hvx hwy hxx5 (s := -1)
      (by rw [neg_neg, E.sig_cellOf_iff x₄ (by omega), hx3,
          cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), hx2]; omega)
      (by rw [E.sig_cellOf_neg_iff x₄ (by omega), hx2,
          cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), hx1]; omega)
      (by rw [neg_neg, E'.sig_cellOf_iff y₄ (by omega), hy2,
          cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), hy1]; omega)
    rw [neg_neg, E'.sig_cellOf_iff y₄ (by omega), hy3,
      cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), hy2,
      E.sig_cellOf_iff x₅ (by omega), hx5_2,
      cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), hx5_1] at hflip
    omega
  · by_contra hne32
    have hsep : ∃ c : ℕ × ℕ, YoungDiagram.IsCorner P.d1 c ∧ P.c1.1 < c.1 ∧
        ((P.c2.1 ≤ c.1 ∧ c.1 < Q.c3.1) ∨ (Q.c3.1 ≤ c.1 ∧ c.1 < P.c2.1)) := by
      rcases lt_trichotomy P.c2.1 Q.c3.1 with hlt | heq | hgt
      · obtain ⟨c, hc, h1, h2⟩ := exists_corner_between_addables hb3_add hlt
        exact ⟨c, hc, by omega, Or.inl ⟨h1, h2⟩⟩
      · exact absurd (hb3_add.eq_of_fst_eq ha2_add heq.symm) hne32
      · obtain ⟨c, hc, h1, h2⟩ := exists_corner_between_addables ha2_add hgt
        exact ⟨c, hc, by omega, Or.inr ⟨h1, h2⟩⟩
    obtain ⟨c, hc, hc_gt, hbranch⟩ := hsep
    obtain ⟨vU, x₄, wU, y₄, K, hvK, hwK, hxK, hyK, hUV, hnot_dbl, hvx, hwy,
      _, hx3, hx2, hx1, hy4, hy3, hy2, hy1⟩ :=
      hbuild c hc (fun h ↦ by have := congrArg Prod.fst h; omega)
    have hbet_y4 : sytBetween (sytReadingPos E'.shape (cellOf (E'.toSYT y₄) (n - 3) (by omega)))
        (sytReadingPos E'.shape (cellOf (E'.toSYT y₄) (n - 3 - 1) (by omega)))
        (sytReadingPos E'.shape (cellOf (E'.toSYT y₄) (n - 3 + 1) (by omega))) := by
      rw [hy3, cellOf_congr _ (show n - 3 - 1 = n - 4 by omega) (by omega), hy4,
        cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), hy2]
      have hp1_d1 : P.c1 ∈ Q.d1 := hκ ▸ (P.hc1.mem : P.c1 ∈ P.d1)
      have hc_d1 : c ∈ Q.d1 := hκ ▸ hc.mem
      have h1_lt_b2 : sytReadingPos E'.shape P.c1 < sytReadingPos E'.shape Q.c2 :=
        (sytReadingPos_lt_iff (YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hp1_d1))
          (YoungDiagram.mem_of_mem_erase Q.hc2.mem)).mpr <|
          (lt_or_eq_of_le h21Q).imp_right fun heq ↦ ⟨heq.symm, by
            have hmem : P.c1.2 < P.d1.rowLen P.c1.1 := YoungDiagram.mem_iff_lt_rowLen.mp P.hc1.mem
            have hcol : Q.c2.2 = P.d1.rowLen Q.c2.1 := hb2_add.snd_eq_rowLen
            rw [heq] at hcol; omega⟩
      exact Or.inl ⟨(sytReadingPos_lt_iff
        (YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hc_d1))
        (YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase hp1_d1))).mpr
        (Or.inl hc_gt), h1_lt_b2⟩
    obtain ⟨hy5C, hy5SYT⟩ := E'.map_degInvolution (n - 3) (by omega) (by omega) y₄
    set y₅ : C'.supp := ⟨hG.degInvolution (n - 3) (by omega) (by omega) y₄.1, hy5C⟩
    have hy5_2 : cellOf (E'.toSYT y₅) (n - 2) (by omega) = c := by
      rw [hy5SYT, cellOf_congr _ (show n - 2 = n - 3 + 1 by omega) (by omega),
        cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbet_y4,
        ite_eq_right (by omega), ite_eq_left rfl, hy3]
    have hy5_1 : cellOf (E'.toSYT y₅) (n - 1) (by omega) = Q.c3 := by
      rw [hy5SYT, cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbet_y4,
        ite_eq_right (by omega), ite_eq_right (by omega), hy1]
    have hyy5 : (G.edge (n - 3) (by omega) (by omega)).Adj y₄.1 y₅.1 :=
      (hG.edge_iff_ne_and_degInvolution_eq (by omega) (by omega) y₄.1 y₅.1).mpr ⟨fun heq ↦ by
        have h := congrArg (fun z : C'.supp ↦ cellOf (E'.toSYT z) (n - 2) (by omega))
          (Subtype.ext heq : y₄ = y₅)
        rw [hy2, hy5_2] at h; have := congrArg Prod.fst h; omega, rfl⟩
    have hflip := threeColor_flip_iff hG hn hwK hvK hyK hxK (hmemK hyK (by omega) (by omega) hyy5)
      hUV.symm (fun h ↦ hnot_dbl h.symm) hwy hvx hyy5 (s := 1)
      (by rw [E'.sig_cellOf_neg_iff y₄ (by omega), hy3,
          cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), hy2]; omega)
      (by rw [E'.sig_cellOf_iff y₄ (by omega), hy2,
          cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), hy1]; omega)
      (by rw [E.sig_cellOf_neg_iff x₄ (by omega), hx2,
          cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), hx1]; omega)
    rw [E.sig_cellOf_neg_iff x₄ (by omega), hx3,
      cellOf_congr _ (show n - 3 + 1 = n - 2 by omega) (by omega), hx2,
      E'.sig_cellOf_neg_iff y₅ (by omega), hy5_2,
      cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega), hy5_1] at hflip
    omega

/-- **Step (3), full edge compatibility**: across any `(n - 2)`-edge `{v, w}` with `v ∈ C`,
`w ∈ C'`, `C ≠ C'`, the local shapes coincide (`hshape : E.shape = E'.shape`), `E'.toSYT w` equals
`sytDualEquiv (n - 2) (sytEquivOfEq hshape (E.toSYT v))`, and `E.corner ≠ E'.corner`. -/
private theorem step3_edge_compat {n : ℕ} {V : Type*} [Fintype V]
    {G : SignedColoredGraph n V} {hG : IsDualEquivalenceGraph G} {hn : 6 ≤ n}
    {C C' : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
    (E : LocalEmbed G hG hn C) (E' : LocalEmbed G hG hn C') (hne : C ≠ C')
    (v : C.supp) (w : C'.supp) (hvw : (G.edge (n - 2) (by omega) (by omega)).Adj v.1 w.1) :
    ∃ hshape : E.shape = E'.shape,
      E'.toSYT w = sytDualEquiv (n - 2) (by omega) (by have := E'.card_eq; omega)
        (sytEquivOfEq hshape (E.toSYT v)) ∧
      E.corner ≠ E'.corner := by
  have hdiff_pos : ∀ {C₁ C₂ : (G.restrictDegree (n - 1) (by omega)).allEdges.ConnectedComponent}
      (E₁ : LocalEmbed G hG hn C₁) (E₂ : LocalEmbed G hG hn C₂) (_ : C₁ ≠ C₂)
      (v₁ : C₁.supp) (v₂ : C₂.supp)
      (_ : (G.edge (n - 2) (by omega) (by omega)).Adj v₁.1 v₂.1),
      G.sig v₁.1 ⟨n - 3, by omega⟩ = 1 →
      ∃ hshape : E₁.shape = E₂.shape,
        E₂.toSYT v₂ = sytDualEquiv (n - 2) (by omega) (by have := E₂.card_eq; omega)
          (sytEquivOfEq hshape (E₁.toSYT v₁)) ∧ E₁.corner ≠ E₂.corner := by
    intro C₁ C₂ E₁ E₂ hne v₁ v₂ hadj hsv1
    set P := Top3.ofSYT hn E₁.card_eq (E₁.toSYT v₁)
    set Q := Top3.ofSYT hn E₂.card_eq (E₂.toSYT v₂)
    have hcard1 := E₁.card_eq; have hcard2 := E₂.card_eq; have h0P := P.d0_card
    obtain ⟨hν, ht0, _⟩ := step3_common_prefix E₁ E₂ v₁ v₂ hadj; change P.d0 = Q.d0 at hν
    have ha1b1 : P.c1 = Q.c1 := step3_a1_eq_b1_of_ne_comp E₁ E₂ hne v₁ v₂ hadj
    have hκ : P.d1 = Q.d1 := by
      dsimp only [Top3.d1]; rw [← P.hc1.addCell_erase, ← Q.hc1.addCell_erase]
      change YoungDiagram.addCell P.d0 P.c1 = YoungDiagram.addCell Q.d0 Q.c1; rw [hν, ha1b1]
    obtain ⟨hrowP, ha3_add⟩ := step3_row_order E₁ E₂ hne v₁ v₂ hadj
    change YoungDiagram.IsAddable P.d1 P.c3 at ha3_add
    obtain ⟨h31P, h12P⟩ := hrowP.1 hsv1
    change P.c3.1 ≤ P.c1.1 at h31P; change P.c1.1 < P.c2.1 at h12P
    obtain ⟨hb2, hb3⟩ := step3_b2_b3_eq E₁ E₂ hne v₁ v₂ hadj hsv1
    change Q.c2 = P.c3 at hb2; change Q.c3 = P.c2 at hb3
    have hshape : E₁.shape = E₂.shape := by
      ext d; simp only [YoungDiagram.mem_cells]
      rw [P.mem_iff d, Q.mem_iff d, hκ, hb2, hb3]; tauto
    have hbet : sytBetween (sytReadingPos E₂.shape (cellOf (sytEquivOfEq hshape (E₁.toSYT v₁))
          (n - 2) (by omega)))
        (sytReadingPos E₂.shape (cellOf (sytEquivOfEq hshape (E₁.toSYT v₁)) (n - 2 - 1) (by omega)))
        (sytReadingPos E₂.shape (cellOf (sytEquivOfEq hshape (E₁.toSYT v₁))
          (n - 2 + 1) (by omega))) := by
      rw [cellOf_sytEquivOfEq hshape _ (n - 2) (by omega), P.cellOf_c2,
        cellOf_congr _ (show n - 2 - 1 = n - 3 by omega) (by omega),
        cellOf_sytEquivOfEq hshape _ (n - 3) (by omega), P.cellOf_c1,
        cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega),
        cellOf_sytEquivOfEq hshape _ (n - 1) (by omega), P.cellOf_c3]
      have h1_lt_3 : sytReadingPos E₂.shape P.c1 < sytReadingPos E₂.shape P.c3 :=
        (sytReadingPos_lt_iff (hshape ▸ YoungDiagram.mem_of_mem_erase
          (YoungDiagram.mem_of_mem_erase P.hc1.mem)) (hshape ▸ P.hc3.mem)).mpr <|
          (lt_or_eq_of_le h31P).imp_right fun heq ↦ ⟨heq.symm, by
            have hmem : P.c1.2 < P.d1.rowLen P.c1.1 := YoungDiagram.mem_iff_lt_rowLen.mp P.hc1.mem
            have hcol : P.c3.2 = P.d1.rowLen P.c3.1 := ha3_add.snd_eq_rowLen
            rw [heq] at hcol; omega⟩
      exact Or.inl ⟨(sytReadingPos_lt_iff (hshape ▸ YoungDiagram.mem_of_mem_erase P.hc2.mem)
        (hshape ▸ YoungDiagram.mem_of_mem_erase (YoungDiagram.mem_of_mem_erase P.hc1.mem))).mpr
        (Or.inl h12P), h1_lt_3⟩
    refine ⟨hshape, syt_eq_of_cellOf_eq fun k hk ↦ ?_, ?_⟩
    · rw [cellOf_sytDualEquiv_upper (by omega) (by omega) _ hbet hk]
      split_ifs with h1 h2
      · subst h1; rw [Q.cellOf_c2, cellOf_congr _ (show n - 2 + 1 = n - 1 by omega) (by omega),
          cellOf_sytEquivOfEq hshape _ (n - 1) (by omega), P.cellOf_c3, hb2]
      · subst h2; rw [cellOf_congr (E₂.toSYT v₂) (show n - 2 + 1 = n - 1 by omega) (by omega),
          Q.cellOf_c3, cellOf_sytEquivOfEq hshape _ (n - 2) (by omega), P.cellOf_c2, hb3]
      · by_cases h3 : k = n - 3
        · subst h3; rw [Q.cellOf_c1, cellOf_sytEquivOfEq hshape _ (n - 3) (by omega),
            P.cellOf_c1, ha1b1]
        · rw [Q.cellOf_t0 (by rw [← hν]; omega), cellOf_sytEquivOfEq hshape _ k (by omega),
            P.cellOf_t0 (by omega), ← ht0, cellOf_sytEquivOfEq]
    · rw [← E₁.maxCell_toSYT v₁, ← P.c3_eq_maxCell, ← E₂.maxCell_toSYT v₂, ← Q.c3_eq_maxCell, hb3]
      intro h; have := congrArg Prod.fst h; omega
  rcases Int.units_eq_one_or (G.sig v.1 ⟨n - 3, by omega⟩) with hsv | hsv
  · exact hdiff_pos E E' hne v w hvw hsv
  · have hsw : G.sig w.1 ⟨n - 3, by omega⟩ = 1 := by
      have h2 : G.sig v.1 ⟨n - 3, by omega⟩ = -G.sig w.1 ⟨n - 3, by omega⟩ := by
        simpa [show n - 2 - 1 = n - 3 by omega] using (hG.ax2 (n - 2) (by omega) (by omega) hvw).1
      have := units_eq_neg_of_eq_neg h2; rw [hsv] at this; exact this
    obtain ⟨hshape', heq', hcor'⟩ := hdiff_pos E' E (Ne.symm hne) w v hvw.symm hsw
    refine ⟨hshape'.symm, ?_, hcor'.symm⟩
    have h1 := congrArg (sytEquivOfEq hshape'.symm) heq'
    rw [← sytEquivOfEq_sytDualEquiv, sytEquivOfEq_trans, sytEquivOfEq_rfl] at h1
    have h2 := congrArg (sytDualEquiv (n - 2) (by omega) (by have := E'.card_eq; omega)) h1
    rw [sytDualEquiv_involutive] at h2; exact h2.symm

end StepThree

/-! ### Step (4) and Main Theorem: Inductive Corner Gluing -/

section MainTheorem

/-- **Inductive Corner Gluing** (`lem:de-deg-inductive-corner`): if `G` is a connected dual
equivalence graph of degree `n ≥ 6` and every connected dual equivalence graph of degree `n - 1`
in the same universe is isomorphic to `stdDualEquivGraph μ` for some `μ : Nat.Partition (n - 1)`,
then `G` is isomorphic to `stdDualEquivGraph lam` for some `lam : Nat.Partition n`. -/
theorem deg_inductive_corner_gluing.{u} {n : ℕ} {V : Type u} [Fintype V]
    {G : SignedColoredGraph n V} (hn : 6 ≤ n) (hG : IsDualEquivalenceGraph G)
    (hconn : G.allEdges.Connected)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SignedColoredGraph (n - 1) W),
      IsDualEquivalenceGraph H → H.allEdges.Connected →
      ∃ μ : Nat.Partition (n - 1), Nonempty (SignedColoredGraphIso H (stdDualEquivGraph μ))) :
    ∃ lam : Nat.Partition n, Nonempty (SignedColoredGraphIso G (stdDualEquivGraph lam)) := by
  classical
  let G_lo := G.restrictDegree (n - 1) (by omega)
  have hcomp_ex : ∀ C : G_lo.allEdges.ConnectedComponent, Nonempty (LocalEmbed G hG hn C) := by
    intro C
    obtain ⟨μ, ⟨ψ⟩⟩ := hIH (G_lo.restrictSubgraph (· ∈ C.supp))
      ((hG.restrictDegree (n - 1) (by omega)).restrictComponent C)
      (restrictComponent_connected G_lo C)
    exact ⟨localEmbedOfComponent hG hn C μ ψ⟩
  let E : ∀ C : G_lo.allEdges.ConnectedComponent, LocalEmbed G hG hn C :=
    fun C ↦ Classical.choice (hcomp_ex C)
  let compOf : V → G_lo.allEdges.ConnectedComponent := G_lo.allEdges.connectedComponentMk
  have hmem_self : ∀ v : V, v ∈ (compOf v).supp :=
    fun v ↦ (ConnectedComponent.mem_supp_iff (compOf v) v).mpr rfl
  obtain ⟨v₀⟩ := hconn.nonempty
  let lam : Nat.Partition n := (E (compOf v₀)).shape.toPartition (E (compOf v₀)).card_eq
  let D_lam : YoungDiagram := YoungDiagram.ofPartition lam
  have hD_eq : D_lam = (E (compOf v₀)).shape := YoungDiagram.ofPartition_toPartition _
  have hD_card : D_lam.card = n := YoungDiagram.card_ofPartition lam
  have hedge_compat : ∀ {u v : V}, (G.edge (n - 2) (by omega) (by omega)).Adj u v →
      ∃ hshape : (E (compOf u)).shape = (E (compOf v)).shape,
        (E (compOf v)).toSYT ⟨v, hmem_self v⟩ =
          sytDualEquiv (n - 2) (by omega) (by have := (E (compOf v)).card_eq; omega)
            (sytEquivOfEq hshape ((E (compOf u)).toSYT ⟨u, hmem_self u⟩)) ∧
        (compOf u ≠ compOf v → (E (compOf u)).corner ≠ (E (compOf v)).corner) := by
    intro u v huv
    by_cases hC : compOf u = compOf v
    · refine ⟨by rw [hC], ?_, fun hne ↦ absurd hC hne⟩
      have hsame_c : ∀ {C₁ C₂ : G_lo.allEdges.ConnectedComponent} (h : C₁ = C₂)
          {a b : V} (ha : a ∈ C₁.supp) (hb : b ∈ C₂.supp)
          (_ : (G.edge (n - 2) (by omega) (by omega)).Adj a b),
          (E C₂).toSYT ⟨b, hb⟩ =
            sytDualEquiv (n - 2) (by omega) (by have := (E C₂).card_eq; omega)
              (sytEquivOfEq (by rw [h]) ((E C₁).toSYT ⟨a, ha⟩)) := by
        rintro C₁ _ rfl a b ha hb hab
        rw [sytEquivOfEq_rfl]
        exact step3_same_comp (E C₁) ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact hsame_c hC (hmem_self u) (hmem_self v) huv
    · obtain ⟨hs, heq, hcor⟩ := step3_edge_compat (E (compOf u)) (E (compOf v)) hC
        ⟨u, hmem_self u⟩ ⟨v, hmem_self v⟩ huv
      exact ⟨hs, heq, fun _ ↦ hcor⟩
  have hshape : ∀ v : V, (E (compOf v)).shape = D_lam := fun v ↦ by
    obtain ⟨w⟩ := hconn.preconnected v v₀
    have hwalk : ∀ {a b : V}, G.allEdges.Walk a b →
        (E (compOf a)).shape = (E (compOf b)).shape := by
      intro a b p; induction p with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        obtain ⟨k, hk1, hk2, hk⟩ := (SignedColoredGraph.allEdges_adj G).mp hxy
        by_cases htop : k = n - 2
        · subst htop; obtain ⟨hs, _, _⟩ := hedge_compat hk; exact hs.trans ih
        · have hC : compOf x = compOf y := ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable ((SignedColoredGraph.allEdges_adj G_lo).mpr
              ⟨k, hk1, by omega, (SignedColoredGraph.restrictDegree_edge ..).symm ▸ hk⟩))
          rw [hC]; exact ih
    exact (hwalk w).trans hD_eq.symm
  let Φ : V → StandardYoungTableau D_lam :=
    fun v ↦ sytEquivOfEq (hshape v) ((E (compOf v)).toSYT ⟨v, hmem_self v⟩)
  have hcongr : ∀ {C₁ C₂ : G_lo.allEdges.ConnectedComponent} (h : C₁ = C₂)
      {x : V} (hx1 : x ∈ C₁.supp) (hx2 : x ∈ C₂.supp) (hs1 : (E C₁).shape = D_lam)
      (hs2 : (E C₂).shape = D_lam),
      sytEquivOfEq hs1 ((E C₁).toSYT ⟨x, hx1⟩) = sytEquivOfEq hs2 ((E C₂).toSYT ⟨x, hx2⟩) := by
    rintro C₁ _ rfl _ _ _ _ _; rfl
  have hΦ_sig : ∀ v j, G.sig v j = (stdDualEquivGraph lam).sig (Φ v) j := fun v j ↦ by
    have hG_iff : G.sig v j = 1 ↔ j.1 ∈ sytDes (Φ v) := by
      rw [(E (compOf v)).sig_iff ⟨v, hmem_self v⟩ j]; dsimp only [Φ]; rw [sytEquivOfEq_sytDes]
    have hstd_iff := stdDualEquivGraph_sig_eq_one_iff lam (Φ v) j
    rcases Int.units_eq_one_or (G.sig v j) with h1 | h1
    · rw [h1, hstd_iff.mpr (hG_iff.mp h1)]
    · rcases Int.units_eq_one_or ((stdDualEquivGraph lam).sig (Φ v) j) with h2 | h2
      · exact absurd (hG_iff.mpr (hstd_iff.mp h2)) (by rw [h1]; decide)
      · rw [h1, h2]
  have hΦ_inv : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (v : V),
      Φ (hG.degInvolution k hk1 hk2 v) = sytDualEquiv k hk1 (by omega) (Φ v) := by
    intro k hk1 hk2 v
    by_cases htop : k = n - 2
    · subst htop
      by_cases hfix : hG.degInvolution (n - 2) hk1 hk2 v = v
      · rw [hfix]
        have hsig_eq := (hG.degInvolution_eq_self_iff (n - 2) hk1 hk2 v).mp hfix
        rw [hΦ_sig, hΦ_sig] at hsig_eq
        have hstd := (isDualEquivalenceGraph_stdDualEquivGraph lam).degInvolution_eq_self_iff
          (n - 2) hk1 hk2 (Φ v)
        rw [degInvolution_stdDualEquivGraph] at hstd; exact (hstd.mpr hsig_eq).symm
      · have hadj : (G.edge (n - 2) hk1 hk2).Adj v (hG.degInvolution (n - 2) hk1 hk2 v) :=
          (hG.edge_iff_ne_and_degInvolution_eq hk1 hk2 v _).mpr ⟨Ne.symm hfix, rfl⟩
        obtain ⟨_, heq, _⟩ := hedge_compat hadj
        dsimp only [Φ]; rw [heq, ← sytEquivOfEq_sytDualEquiv, sytEquivOfEq_trans]
    · obtain ⟨hv', hstep⟩ := (E (compOf v)).map_degInvolution k hk1 (by omega) ⟨v, hmem_self v⟩
      have hC : compOf (hG.degInvolution k hk1 hk2 v) = compOf v :=
        (ConnectedComponent.mem_supp_iff (compOf v) _).mp hv'
      dsimp only [Φ]
      rw [hcongr hC (hmem_self _) hv' (hshape _) (hshape v), hstep, ← sytEquivOfEq_sytDualEquiv]
  have hΦ_surj : Function.Surjective Φ := fun T ↦ by
    obtain ⟨ls, hls, rfl⟩ := sytDualEquiv_connected D_lam (Φ v₀) T
    have hword : ∀ (ls : List ℕ), (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < D_lam.card) →
        ∀ u : V, ∃ w : V, Φ w = sytDualWord ls (Φ u) := by
      intro ls; induction ls with
      | nil => intro _ u; exact ⟨u, (sytDualWord_nil _).symm⟩
      | cons k ls ih =>
        intro hls u; have hk := hls k List.mem_cons_self
        rw [sytDualWord_cons, dite_eq_left hk]
        obtain ⟨w, hw⟩ := ih (fun j hj ↦ hls j (List.mem_cons_of_mem _ hj))
          (hG.degInvolution k hk.1 (by omega) u)
        exact ⟨w, hw.trans (by rw [hΦ_inv k hk.1 (by omega) u])⟩
    exact hword ls hls v₀
  have hΦ_inj : Function.Injective Φ := fun u v huv ↦ by
    have hmc : (E (compOf u)).corner = (E (compOf v)).corner := by
      have hpu : 0 < (E (compOf u)).shape.card := by have := (E (compOf u)).card_eq; omega
      have hpv : 0 < (E (compOf v)).shape.card := by have := (E (compOf v)).card_eq; omega
      have h1 := congrArg (fun T : StandardYoungTableau D_lam ↦ T.maxCell (by omega)) huv
      dsimp only [Φ] at h1
      rw [sytEquivOfEq_maxCell (hshape u) hpu, sytEquivOfEq_maxCell (hshape v) hpv,
        (E (compOf u)).maxCell_toSYT, (E (compOf v)).maxCell_toSYT] at h1
      exact h1
    have hC : compOf u = compOf v := by
      by_contra hne
      have hreach_pre : ∀ {a b : V}, G.allEdges.Reachable a b →
          (G.prefixEdges (n - 2) (by omega)).Reachable a b := by
        rintro a b ⟨w⟩
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          obtain ⟨k, hk1, hk2, hadj⟩ := (SignedColoredGraph.allEdges_adj G).mp hxy
          exact (SimpleGraph.Adj.reachable ((G.prefixEdges_adj (i := n - 2) (by omega)).mpr
            ⟨k, hk1, by omega, hadj⟩)).trans ih
      have hcomp_low : ∀ {a b : V},
          (lowerEdges G (n - 2) (by omega)).Reachable a b → compOf a = compOf b := by
        rintro a b ⟨w⟩
        induction w with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          obtain ⟨k, hk1, hk2, hadj⟩ := (lowerEdges_adj G (i := n - 2) (by omega)).mp hxy
          have hadj_lo : G_lo.allEdges.Adj x y := (SignedColoredGraph.allEdges_adj G_lo).mpr
            ⟨k, hk1, by omega, (SignedColoredGraph.restrictDegree_edge ..).symm ▸ hadj⟩
          exact (ConnectedComponent.eq.mpr hadj_lo.reachable).trans ih
      rcases (reachableAtMostOneTopEdge_iff G (n - 2) (by omega) (by omega) u v).mp
          (hG.ax6 (n - 2) (by omega) (by omega) (hreach_pre (hconn.preconnected u v))) with
        hlow | ⟨x, y, hux, hxy, hyv⟩
      · exact hne (hcomp_low hlow)
      · have hCx : compOf x = compOf u := hcomp_low hux.symm
        have hCy : compOf y = compOf v := hcomp_low hyv
        obtain ⟨_, _, hcor_ne⟩ := hedge_compat hxy
        exact hcor_ne (by rw [hCx, hCy]; exact hne) (by rw [hCx, hCy]; exact hmc)
    dsimp only [Φ] at huv
    rw [hcongr hC.symm (hmem_self v) (hC ▸ hmem_self v) (hshape v) (hshape u)] at huv
    exact congrArg Subtype.val ((E (compOf u)).toSYT_injective
      ((sytEquivOfEq (hshape u)).injective huv))
  refine ⟨lam, ⟨⟨Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, fun v j ↦ (hΦ_sig v j).symm,
    fun i hi1 hi2 u v ↦ ?_⟩⟩⟩
  change ((stdDualEquivGraph lam).edge i hi1 hi2).Adj (Φ u) (Φ v) ↔
    (G.edge i hi1 hi2).Adj u v
  rw [stdDualEquivGraph_edge_adj, hG.edge_iff_ne_and_degInvolution_eq hi1 hi2, ← hΦ_inv i hi1 hi2 u]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg Φ h), hΦ_inj h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (hΦ_inj h), congrArg Φ h2⟩⟩

end MainTheorem

end DualEquivalence
