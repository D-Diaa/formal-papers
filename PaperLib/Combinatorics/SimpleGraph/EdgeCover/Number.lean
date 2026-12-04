module

public import PaperLib.Combinatorics.SimpleGraph.EdgeCover.Basic
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.ENatToNat

/-!
# Edge Cover Number and Gallai's Second Identity

This module defines the edge cover number `PaperLib.SimpleGraph.edgeCoverNum`
($\mathrm{ec}(G) \in \mathbb{N} \cup \{\infty\}$) of a simple graph on an arbitrary vertex type,
establishes its basic API (monotonicity, isomorphism invariance, finiteness iff isolate-free, and
attainment), proves **Gallai's second identity** $\nu(G) + \mathrm{ec}(G) = |V(G)|$ for finite
isolate-free graphs, deduces the general lower bound $\alpha(G) \le \mathrm{ec}(G)$ and the
bipartite equality $\mathrm{ec}(G) = \alpha(G)$ via König's theorem, characterizes the
regular-matching boundary $2\mathrm{ec}(G) = |V(G)|$ in terms of perfect matchings, and provides
concrete small-graph witnesses.

## Main definitions

- `PaperLib.SimpleGraph.edgeCoverNum`: edge cover number $\mathrm{ec}(G) \in \mathbb{N}_\infty$.

## Main results

- `PaperLib.SimpleGraph.edgeCoverNum_def`, `PaperLib.SimpleGraph.edgeCoverNum_le_iff`,
  `PaperLib.SimpleGraph.IsEdgeCover.edgeCoverNum_le`, `PaperLib.SimpleGraph.edgeCoverNum_exists`,
  `PaperLib.SimpleGraph.edgeCoverNum_of_isEmpty`,
  `PaperLib.SimpleGraph.edgeCoverNum_eq_top_of_not_isIsolateFree`,
  `PaperLib.SimpleGraph.edgeCoverNum_eq_top_iff`, `PaperLib.SimpleGraph.edgeCoverNum_ne_top_iff`,
  `PaperLib.SimpleGraph.IsIsolateFree.edgeCoverNum_ne_top`,
  `PaperLib.SimpleGraph.Iso.edgeCoverNum_eq`, `PaperLib.SimpleGraph.edgeCoverNum_mono`,
  `PaperLib.SimpleGraph.IsIsolateFree.exists_finset_isEdgeCover_card_eq`:
  basic API for $\mathrm{ec}(G)$.
- `PaperLib.SimpleGraph.IsIsolateFree.matchingNumber_add_edgeCoverNum_enat`,
  `PaperLib.SimpleGraph.IsIsolateFree.matchingNumber_add_edgeCoverNum`:
  Gallai's second identity $\nu(G) + \mathrm{ec}(G) = |V(G)|$ in `ℕ∞` and `ℕ`.
- `PaperLib.SimpleGraph.IsIsolateFree.indepNum_le_edgeCoverNum`,
  `PaperLib.SimpleGraph.IsIsolateFree.edgeCoverNum_eq_indepNum_of_isBipartite`:
  general bound $\alpha(G) \le \mathrm{ec}(G)$ and bipartite equality $\mathrm{ec}(G) = \alpha(G)$.
- `PaperLib.SimpleGraph.two_mul_matchingNumber_eq_card_iff_exists_isPerfectMatching`,
  `PaperLib.SimpleGraph.IsIsolateFree.card_le_two_mul_edgeCoverNum`,
  `PaperLib.SimpleGraph.IsIsolateFree.two_mul_edgeCoverNum_eq_card_iff_exists_isPerfectMatching`:
  perfect-matching characterization of $2\nu(G) = |V|$ and $2\mathrm{ec}(G) = |V|$.
- `PaperLib.SimpleGraph.edgeCoverNum_completeGraph_fin3`,
  `PaperLib.SimpleGraph.edgeCoverNum_pathGraph_four`,
  `PaperLib.SimpleGraph.edgeCoverNum_bot_fin2`: concrete attainment and separation witnesses.

## References

* L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  `doi:10.1090/chel/367`.
* A. S. Asratian, T. M. J. Denley, and R. Häggkvist, *Bipartite Graphs and their Applications*,
  Cambridge University Press, 1998, `doi:10.1017/cbo9780511984068`.
* A. L. Dulmage and N. S. Mendelsohn, *Coverings of bipartite graphs*, Canadian Journal of
  Mathematics, 1958, `doi:10.4153/cjm-1958-052-0`.
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*,
  Mathematische Annalen, 1916, `doi:10.1007/bf01456961`.
* A. Gyárfás and J. Lehel, *Hypergraph families with bounded edge cover or transversal number*,
  Combinatorica, 1983, `doi:10.1007/bf02579191`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Edge Cover Number and Basic Properties -/

section EdgeCoverNum

variable {V W : Type*}

/-- The **edge cover number** `edgeCoverNum G` (`ℕ∞`) of a simple graph `G`: the minimum
`Set.encard` of an edge cover `F : Set (Sym2 V)` of `G`, evaluating to `⊤` when no edge cover
exists (for instance when `G` has an isolated vertex). -/
noncomputable def edgeCoverNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (F : Set (Sym2 V)) (_ : IsEdgeCover G F), F.encard

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeCoverNum`. -/
lemma edgeCoverNum_def (G : SimpleGraph V) :
    edgeCoverNum G = ⨅ (F : Set (Sym2 V)) (_ : IsEdgeCover G F), F.encard := by
  unfold edgeCoverNum; rfl

/-- `edgeCoverNum G ≤ n` iff every lower bound `m` on all edge-cover cardinalities satisfies
`m ≤ n`. -/
theorem edgeCoverNum_le_iff {G : SimpleGraph V} {n : ℕ∞} :
    edgeCoverNum G ≤ n ↔ ∀ (m : ℕ∞), (∀ F, IsEdgeCover G F → m ≤ F.encard) → m ≤ n := by
  simp [edgeCoverNum_def, iInf_le_iff]

/-- Any edge cover `F` of `G` witnesses `edgeCoverNum G ≤ F.encard`. -/
theorem IsEdgeCover.edgeCoverNum_le {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsEdgeCover G F) : edgeCoverNum G ≤ F.encard :=
  edgeCoverNum_le_iff.mpr fun _ hm ↦ hm F hF

/-- Whenever `G` admits at least one edge cover, some edge cover attains `edgeCoverNum G`. -/
theorem edgeCoverNum_exists {G : SimpleGraph V} (hex : ∃ F : Set (Sym2 V), IsEdgeCover G F) :
    ∃ F : Set (Sym2 V), F.encard = edgeCoverNum G ∧ IsEdgeCover G F := by
  have : Nonempty {F : Set (Sym2 V) // IsEdgeCover G F} := nonempty_subtype.mpr hex
  obtain ⟨F, hF⟩ := @ENat.exists_eq_iInf _ this (·.val.encard)
  exact ⟨F.val, hF.trans (iInf_subtype.trans (edgeCoverNum_def G).symm), F.property⟩

/-- An empty graph has edge cover number `0`. -/
@[simp]
theorem edgeCoverNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : edgeCoverNum G = 0 :=
  nonpos_iff_eq_zero.mp <|
    Set.encard_empty ▸ IsEdgeCover.edgeCoverNum_le ((isEdgeCover_empty_iff G).mpr inferInstance)

/-- A graph with an isolated vertex has no edge cover and therefore `edgeCoverNum G = ⊤`. -/
theorem edgeCoverNum_eq_top_of_not_isIsolateFree {G : SimpleGraph V} (hiso : ¬ G.IsIsolateFree) :
    edgeCoverNum G = ⊤ := by
  have hno : ∀ F : Set (Sym2 V), ¬ IsEdgeCover G F := fun F hF ↦ hiso fun v ↦ by
    obtain ⟨e, heF, hv⟩ := hF.2 v
    have hedge : e ∈ G.edgeSet := hF.1 heF
    induction e with | h a b =>
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, hedge⟩
    · exact ⟨a, hedge.symm⟩
  rw [edgeCoverNum_def]
  refine top_unique (le_iInf fun F ↦ le_iInf fun hF ↦ (hno F hF).elim)

/-- On a finite vertex set, `edgeCoverNum G = ⊤` if and only if `G` has an isolated vertex. -/
theorem edgeCoverNum_eq_top_iff [Finite V] (G : SimpleGraph V) :
    edgeCoverNum G = ⊤ ↔ ¬ G.IsIsolateFree := by
  refine ⟨fun htop hiso ↦ ?_, edgeCoverNum_eq_top_of_not_isIsolateFree⟩
  have hcov : IsEdgeCover G G.edgeSet :=
    (isEdgeCover_edgeSet_iff G).mpr fun v ↦ (G.isIsolateFree_iff.mp hiso) v
  have hle : edgeCoverNum G ≤ G.edgeSet.encard := hcov.edgeCoverNum_le
  have hfin : G.edgeSet.encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (Set.toFinite _)
  rw [htop] at hle
  exact hfin (top_unique hle)

/-- On a finite vertex set, `edgeCoverNum G ≠ ⊤` if and only if `G` is isolate-free. -/
theorem edgeCoverNum_ne_top_iff [Finite V] (G : SimpleGraph V) :
    edgeCoverNum G ≠ ⊤ ↔ G.IsIsolateFree := by
  rw [ne_eq, edgeCoverNum_eq_top_iff, not_not]

/-- A finite isolate-free graph has finite edge cover number (`edgeCoverNum G ≠ ⊤`). -/
theorem IsIsolateFree.edgeCoverNum_ne_top [Finite V] {G : SimpleGraph V} (hG : G.IsIsolateFree) :
    edgeCoverNum G ≠ ⊤ :=
  (edgeCoverNum_ne_top_iff G).mpr hG

/-- On a finite isolate-free graph, there is a finite edge cover realizing `edgeCoverNum G`. -/
theorem IsIsolateFree.exists_finset_isEdgeCover_card_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) :
    ∃ F : Finset (Sym2 V), IsEdgeCover G (F : Set (Sym2 V)) ∧
      (F.card : ℕ∞) = edgeCoverNum G := by
  classical
  have hcov : IsEdgeCover G G.edgeSet :=
    (isEdgeCover_edgeSet_iff G).mpr fun v ↦ (G.isIsolateFree_iff.mp hG) v
  obtain ⟨F, hFenc, hFcov⟩ := edgeCoverNum_exists ⟨G.edgeSet, hcov⟩
  have hFfin : F.Finite := Set.toFinite F
  refine ⟨hFfin.toFinset, by simpa using hFcov, ?_⟩
  rw [← Set.encard_coe_eq_coe_finsetCard, hFfin.coe_toFinset]
  exact hFenc

private lemma edgeCoverNum_le_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (φ : G₁ ≃g G₂) : edgeCoverNum G₂ ≤ edgeCoverNum G₁ := by
  rw [edgeCoverNum_def G₂, edgeCoverNum_def G₁]
  refine le_iInf fun F ↦ le_iInf fun hF ↦ ?_
  have hcov : IsEdgeCover G₂ (Sym2.map φ '' F) := (Iso.isEdgeCover_image_iff φ F).mpr hF
  exact hcov.edgeCoverNum_le.trans (Set.encard_image_le (Sym2.map φ) F)

/-- Isomorphic simple graphs have equal edge cover numbers. -/
theorem Iso.edgeCoverNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    edgeCoverNum G = edgeCoverNum H :=
  le_antisymm (edgeCoverNum_le_of_iso e.symm) (edgeCoverNum_le_of_iso e)

/-- Edge cover number is antitone with respect to spanning subgraph inclusion. -/
@[gcongr]
theorem edgeCoverNum_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    edgeCoverNum H ≤ edgeCoverNum G := by
  rw [edgeCoverNum_def H, edgeCoverNum_def G]
  exact le_iInf fun _ ↦ le_iInf fun hF ↦ (hF.of_le hGH).edgeCoverNum_le

end EdgeCoverNum

/-! ### 2. Gallai's Second Identity: `ν(G) + ec(G) = |V(G)|` -/

section GallaiSecondIdentity

variable {V : Type*}

private lemma edgeCoverNum_add_matchingNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) :
    G.matchingNumber + (edgeCoverNum G).toNat ≤ Fintype.card V := by
  classical
  rcases cliqueUnion_two_isContained_iff.mp (cliqueUnion_two_isContained_matchingNumber G) with
    ⟨f, g, hf, hg, hfg, hadj⟩
  let U : Finset V := Finset.univ.image f ∪ Finset.univ.image g
  have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hv2
    exact hfg i j hji.symm
  have hU_card : U.card = 2 * G.matchingNumber := by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    omega
  let E_M : Finset (Sym2 V) := Finset.univ.image fun i : Fin G.matchingNumber ↦ s(f i, g i)
  have hEM_card : E_M.card ≤ G.matchingNumber :=
    Finset.card_image_le.trans_eq (by simp)
  have hnbr : ∀ v : V, ∃ w : V, G.Adj v w := (G.isIsolateFree_iff).mp hG
  let w : V → V := fun v ↦ (hnbr v).choose
  have hw_adj : ∀ v : V, G.Adj v (w v) := fun v ↦ (hnbr v).choose_spec
  let E_U : Finset (Sym2 V) := (Finset.univ \ U).image fun v ↦ s(v, w v)
  have hEU_card : E_U.card ≤ Fintype.card V - 2 * G.matchingNumber := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hU_card]
  let F : Finset (Sym2 V) := E_M ∪ E_U
  have hF_cov : IsEdgeCover G (F : Set (Sym2 V)) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_union] at he
      rcases he with he | he
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        exact hadj i
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he
        exact hw_adj u
    · by_cases hv : v ∈ U
      · dsimp only [U] at hv
        rw [Finset.mem_union] at hv
        rcases hv with hv | hv
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨s(f i, g i), Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))), Sym2.mem_mk_left _ _⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨s(f i, g i), Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))), Sym2.mem_mk_right _ _⟩
      · have hv_diff : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        exact ⟨s(v, w v), Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hv_diff)), Sym2.mem_mk_left _ _⟩
  have hF_le : F.card ≤ Fintype.card V - G.matchingNumber := by
    have h2 : 2 * G.matchingNumber ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using G.matchingNumber_le_card_div_two
    have hu : F.card ≤ E_M.card + E_U.card := Finset.card_union_le _ _
    omega
  have hec_le : (edgeCoverNum G).toNat ≤ F.card := by
    have hle := hF_cov.edgeCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact ENat.toNat_le_of_le_natCast hle
  have h2 : 2 * G.matchingNumber ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using G.matchingNumber_le_card_div_two
  omega

private lemma le_matchingNumber_of_disjoint_edgeFinset [Finite V] {G : SimpleGraph V}
    (M : Finset (Sym2 V)) (hM_sub : (M : Set (Sym2 V)) ⊆ G.edgeSet)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ G.matchingNumber := by
  classical
  let φ : Fin M.card ≃ M := (Finset.equivFin M).symm
  let f : Fin M.card → V := fun i ↦ (φ i).1.out.1
  let g : Fin M.card → V := fun i ↦ (φ i).1.out.2
  have hadj : ∀ i : Fin M.card, G.Adj (f i) (g i) := fun i ↦ by
    change s(f i, g i) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out (φ i).1]
    exact hM_sub (φ i).2
  have hf_mem : ∀ i : Fin M.card, f i ∈ (φ i).1 := fun i ↦ Sym2.out_fst_mem _
  have hg_mem : ∀ i : Fin M.card, g i ∈ (φ i).1 := fun i ↦ Sym2.out_snd_mem _
  refine le_matchingNumber_iff.mpr (cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, hadj⟩)
  · intro i j hij
    exact φ.injective (Subtype.ext (hM_disj _ (φ i).2 _ (φ j).2 (f i) (hf_mem i) (hij ▸ hf_mem j)))
  · intro i j hij
    exact φ.injective (Subtype.ext (hM_disj _ (φ i).2 _ (φ j).2 (g i) (hg_mem i) (hij ▸ hg_mem j)))
  · intro i j hij
    have heq := hM_disj _ (φ i).2 _ (φ j).2 (f i) (hf_mem i) (hij ▸ hg_mem j)
    have hij' : i = j := φ.injective (Subtype.ext heq)
    subst hij'
    exact G.ne_of_adj (hadj i) hij

private lemma sym2_eq_of_mem_ne {V : Type*} {e : Sym2 V} {a b l : V} (ha : a ∈ e) (hb : b ∈ e)
    (hl : l ∈ e) (hal : a ≠ l) (hbl : b ≠ l) : a = b := by
  induction e using Sym2.ind with | _ x y =>
  simp only [Sym2.mem_iff] at ha hb hl
  rcases hl with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | rfl | exact absurd rfl hal | exact absurd rfl hbl

private lemma card_le_matchingNumber_add_edgeCoverNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) :
    Fintype.card V ≤ G.matchingNumber + (edgeCoverNum G).toNat := by
  classical
  obtain ⟨F, hFcov, hFcard⟩ := IsIsolateFree.exists_finset_isEdgeCover_card_eq hG
  have hF_min : ∀ e ∈ F, ∃ v ∈ e, ∀ e' ∈ F, v ∈ e' → e' = e := by
    intro e heF
    by_contra hno
    push Not at hno
    have hcov' : IsEdgeCover G ((F.erase e : Finset (Sym2 V)) : Set (Sym2 V)) := by
      refine ⟨Set.Subset.trans (by simp) hFcov.1, fun v ↦ ?_⟩
      obtain ⟨e', he'F, hve'⟩ := hFcov.2 v
      by_cases hee' : e' = e
      · subst hee'
        obtain ⟨e'', he''F, hve'', hne⟩ := hno v hve'
        exact ⟨e'', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, he''F⟩), hve''⟩
      · exact ⟨e', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hee', he'F⟩), hve'⟩
    have hle := hcov'.edgeCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard, ← hFcard, Nat.cast_le,
      Finset.card_erase_of_mem heF] at hle
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨e, heF⟩
    omega
  let fdeg : V → ℕ := fun v ↦ (F.filter fun e ↦ v ∈ e).card
  have hfdeg_pos : ∀ v : V, 1 ≤ fdeg v := fun v ↦ by
    obtain ⟨e, heF, hve⟩ := hFcov.2 v
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hve⟩⟩
  let L : Finset V := Finset.univ.filter fun v ↦ fdeg v = 1
  let C : Finset V := Finset.univ.filter fun v ↦ 2 ≤ fdeg v
  have hLC_disj : Disjoint L C := by
    rw [Finset.disjoint_left]
    intro v hvL hvC
    have h1 := (Finset.mem_filter.mp hvL).2
    have h2 := (Finset.mem_filter.mp hvC).2
    omega
  have hLC_univ : L ∪ C = Finset.univ := by
    ext v
    simp only [L, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hp : 1 ≤ fdeg v := hfdeg_pos v
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl heq.symm
  have hcard_V : Fintype.card V = L.card + C.card := by
    rw [← Finset.card_univ, ← hLC_univ, Finset.card_union_of_disjoint hLC_disj]
  have hfdeg_L : ∀ {v : V} {e₁ e₂ : Sym2 V}, v ∈ L → e₁ ∈ F → v ∈ e₁ → e₂ ∈ F → v ∈ e₂ →
      e₁ = e₂ := by
    intro v e₁ e₂ hvL he1 hv1 he2 hv2
    have hcard1 : (F.filter fun e ↦ v ∈ e).card = 1 := (Finset.mem_filter.mp hvL).2
    exact Finset.card_le_one.mp hcard1.le e₁ (Finset.mem_filter.mpr ⟨he1, hv1⟩)
      e₂ (Finset.mem_filter.mpr ⟨he2, hv2⟩)
  have hL_of_uniq : ∀ {v : V} {e : Sym2 V}, e ∈ F → v ∈ e → (∀ e' ∈ F, v ∈ e' → e' = e) →
      v ∈ L := fun {v e} he hv hun ↦ by
    dsimp only [L]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    have hfilt : (F.filter fun e' ↦ v ∈ e') = {e} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨he', hv'⟩ ↦ hun e' he' hv', fun h ↦ h ▸ ⟨he, hv⟩⟩
    change (F.filter fun e' ↦ v ∈ e').card = 1
    rw [hfilt, Finset.card_singleton]
  have he_ne_diag : ∀ {e : Sym2 V}, e ∈ F → ¬ e.IsDiag := fun {e} heF ↦
    G.not_isDiag_of_mem_edgeFinset (mem_edgeFinset.mpr (hFcov.1 heF))
  have hF_has_L : ∀ {e : Sym2 V}, e ∈ F → ∃ v ∈ e, v ∈ L := fun {e} heF ↦ by
    obtain ⟨v, hve, hv_uniq⟩ := hF_min e heF
    exact ⟨v, hve, hL_of_uniq heF hve hv_uniq⟩
  let F₁ : Finset (Sym2 V) := F.filter fun e ↦ ∀ v ∈ e, v ∈ L
  let F₂ : Finset (Sym2 V) := F.filter fun e ↦ ∃ v ∈ e, v ∈ C
  have hF₁₂_disj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp he1
    obtain ⟨_, v, hve, hvC⟩ := Finset.mem_filter.mp he2
    exact Finset.disjoint_left.mp hLC_disj (h1 v hve) hvC
  have hF₁₂_union : F₁ ∪ F₂ = F := by
    ext e
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim (fun x ↦ x.1) (fun x ↦ x.1), fun heF ↦ ?_⟩
    by_cases hL : ∀ v ∈ e, v ∈ L
    · exact Or.inl ⟨heF, hL⟩
    · push Not at hL
      obtain ⟨v, hve, hvL⟩ := hL
      have hvC : v ∈ C := by
        have hmem : v ∈ L ∪ C := hLC_univ ▸ Finset.mem_univ v
        exact (Finset.mem_union.mp hmem).resolve_left hvL
      exact Or.inr ⟨heF, v, hve, hvC⟩
  have hcard_F : F.card = F₁.card + F₂.card := by
    rw [← hF₁₂_union, Finset.card_union_of_disjoint hF₁₂_disj]
  let L₁ : Finset V := L.filter fun v ↦ ∃ e ∈ F₁, v ∈ e
  let L₂ : Finset V := L.filter fun v ↦ ∃ e ∈ F₂, v ∈ e
  have hL₁₂_disj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨hvL, e₁, he1, hv_e1⟩ := Finset.mem_filter.mp hv1
    obtain ⟨_, e₂, he2, hv_e2⟩ := Finset.mem_filter.mp hv2
    have heq := hfdeg_L hvL (Finset.mem_filter.mp he1).1 hv_e1
      (Finset.mem_filter.mp he2).1 hv_e2
    subst heq
    exact Finset.disjoint_left.mp hF₁₂_disj he1 he2
  have hL₁₂_union : L₁ ∪ L₂ = L := by
    ext v
    simp only [L₁, L₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim (fun x ↦ x.1) (fun x ↦ x.1), fun hvL ↦ ?_⟩
    obtain ⟨e, heF, hve⟩ := hFcov.2 v
    rcases Finset.mem_union.mp (hF₁₂_union ▸ heF) with he1 | he2
    · exact Or.inl ⟨hvL, e, he1, hve⟩
    · exact Or.inr ⟨hvL, e, he2, hve⟩
  have hcard_L : L.card = L₁.card + L₂.card := by
    rw [← hL₁₂_union, Finset.card_union_of_disjoint hL₁₂_disj]
  have hF₁_verts : L₁.card = 2 * F₁.card := by
    have hbi : L₁ = F₁.biUnion fun e ↦ e.toFinset := by
      ext v
      simp only [L₁, Finset.mem_filter, Finset.mem_biUnion, Sym2.mem_toFinset]
      refine ⟨fun ⟨_, e, he1, hve⟩ ↦ ⟨e, he1, hve⟩, fun ⟨e, he1, hve⟩ ↦ ?_⟩
      exact ⟨(Finset.mem_filter.mp he1).2 v hve, e, he1, hve⟩
    rw [hbi, Finset.card_biUnion]
    · calc
        ∑ e ∈ F₁, e.toFinset.card = ∑ _e ∈ F₁, 2 := by
          refine Finset.sum_congr rfl fun e he1 ↦ ?_
          exact G.card_toFinset_mem_edgeFinset
            ⟨e, mem_edgeFinset.mpr (hFcov.1 (Finset.mem_filter.mp he1).1)⟩
        _ = 2 * F₁.card := by simp [mul_comm]
    · intro e₁ he1 e₂ he2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      rw [Sym2.mem_toFinset] at hv1 hv2
      have hvL : v ∈ L := (Finset.mem_filter.mp he1).2 v hv1
      exact hne (hfdeg_L hvL (Finset.mem_filter.mp he1).1 hv1
        (Finset.mem_filter.mp he2).1 hv2)
  have hF₂_uniq_L : ∀ e ∈ F₂, ∃! v, v ∈ e ∧ v ∈ L := fun e he2 ↦ by
    have heF : e ∈ F := (Finset.mem_filter.mp he2).1
    obtain ⟨v, hve, hvL⟩ := hF_has_L heF
    obtain ⟨c, hce, hcC⟩ := (Finset.mem_filter.mp he2).2
    refine ⟨v, ⟨hve, hvL⟩, fun v' ⟨hv'e, hv'L⟩ ↦ ?_⟩
    induction e using Sym2.ind with | _ x y =>
    have hne : x ≠ y := fun hxy ↦ he_ne_diag heF (hxy ▸ rfl)
    simp only [Sym2.mem_iff] at hve hce hv'e
    have hvc : v ≠ c := fun h ↦ Finset.disjoint_left.mp hLC_disj hvL (h ▸ hcC)
    have hv'c : v' ≠ c := fun h ↦ Finset.disjoint_left.mp hLC_disj hv'L (h ▸ hcC)
    rcases hve with rfl | rfl <;> rcases hce with rfl | rfl <;>
      rcases hv'e with rfl | rfl <;> simp_all
  have hF₂_L₂ : L₂.card = F₂.card := by
    have hex : ∀ v ∈ L₂, ∃ e ∈ F₂, v ∈ e := fun v hv ↦ (Finset.mem_filter.mp hv).2
    let toEdge : ∀ v ∈ L₂, Sym2 V := fun v hv ↦ (hex v hv).choose
    refine Finset.card_bij (fun v hv ↦ toEdge v hv) ?_ ?_ ?_
    · intro v hv
      exact (hex v hv).choose_spec.1
    · intro v₁ hv1 v₂ hv2 heq
      have h1 := (hex v₁ hv1).choose_spec
      have h2 := (hex v₂ hv2).choose_spec
      have hv1L : v₁ ∈ L := (Finset.mem_filter.mp hv1).1
      have hv2L : v₂ ∈ L := (Finset.mem_filter.mp hv2).1
      have h12 : toEdge v₁ hv1 = toEdge v₂ hv2 := heq
      have hv2_e1 : v₂ ∈ toEdge v₁ hv1 := h12 ▸ h2.2
      have hu := hF₂_uniq_L _ h1.1
      have hv1' : v₁ = hu.choose := hu.unique ⟨h1.2, hv1L⟩ hu.choose_spec.1
      have hv2' : v₂ = hu.choose := hu.unique ⟨hv2_e1, hv2L⟩ hu.choose_spec.1
      exact hv1'.trans hv2'.symm
    · intro e he2
      obtain ⟨v, ⟨hve, hvL⟩, -⟩ := hF₂_uniq_L e he2
      have hvL2 : v ∈ L₂ := Finset.mem_filter.mpr ⟨hvL, e, he2, hve⟩
      refine ⟨v, hvL2, ?_⟩
      have hspec := (hex v hvL2).choose_spec
      exact hfdeg_L hvL (Finset.mem_filter.mp hspec.1).1 hspec.2
        (Finset.mem_filter.mp he2).1 hve
  have hC_edge : ∀ c ∈ C, ∃ e ∈ F₂, c ∈ e := fun c hc ↦ by
    have hpos : 0 < fdeg c := lt_of_lt_of_le (by decide) (Finset.mem_filter.mp hc).2
    obtain ⟨e, hemem⟩ := Finset.card_pos.mp hpos
    obtain ⟨heF, hce⟩ := Finset.mem_filter.mp hemem
    exact ⟨e, Finset.mem_filter.mpr ⟨heF, c, hce, hc⟩, hce⟩
  let ec : C → Sym2 V := fun c ↦ (hC_edge c.1 c.2).choose
  let M₂ : Finset (Sym2 V) := Finset.univ.image ec
  have hM₂_sub : M₂ ⊆ F₂ := by
    intro e he
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp he
    exact (hC_edge c.1 c.2).choose_spec.1
  have hec_inj : Function.Injective ec := fun c₁ c₂ heq ↦ by
    have h1 := (hC_edge c₁.1 c₁.2).choose_spec
    have h2 := (hC_edge c₂.1 c₂.2).choose_spec
    have hc12 : c₂.1 ∈ ec c₁ := heq ▸ h2.2
    have hF_e1 : ec c₁ ∈ F := (Finset.mem_filter.mp h1.1).1
    obtain ⟨l, hl_mem, hl_L⟩ := hF_has_L hF_e1
    have hnc1 : c₁.1 ≠ l := fun h ↦ Finset.disjoint_left.mp hLC_disj hl_L (h ▸ c₁.2)
    have hnc2 : c₂.1 ≠ l := fun h ↦ Finset.disjoint_left.mp hLC_disj hl_L (h ▸ c₂.2)
    exact Subtype.ext (sym2_eq_of_mem_ne h1.2 hc12 hl_mem hnc1 hnc2)
  have hM₂_card : M₂.card = C.card := by
    rw [Finset.card_image_of_injective _ hec_inj, Finset.card_univ, Fintype.card_coe]
  let M : Finset (Sym2 V) := F₁ ∪ M₂
  have hM_disj_sets : Disjoint F₁ M₂ := Finset.disjoint_of_subset_right hM₂_sub hF₁₂_disj
  have hM_card : M.card = F₁.card + C.card := by
    dsimp only [M]
    rw [Finset.card_union_of_disjoint hM_disj_sets, hM₂_card]
  have hM_sub_G : (M : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    have heF : e ∈ F := by
      rcases Finset.mem_union.mp he with he1 | he2
      · exact (Finset.mem_filter.mp he1).1
      · exact (Finset.mem_filter.mp (hM₂_sub he2)).1
    exact hFcov.1 heF
  have hM_matching : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
    intro e₁ he1 e₂ he2 v hv1 hv2
    rcases Finset.mem_union.mp he1 with h1 | h1 <;> rcases Finset.mem_union.mp he2 with h2 | h2
    · exact hfdeg_L ((Finset.mem_filter.mp h1).2 v hv1)
        (Finset.mem_filter.mp h1).1 hv1 (Finset.mem_filter.mp h2).1 hv2
    · have hvL : v ∈ L := (Finset.mem_filter.mp h1).2 v hv1
      have he2F : e₂ ∈ F := (Finset.mem_filter.mp (hM₂_sub h2)).1
      exact hfdeg_L hvL (Finset.mem_filter.mp h1).1 hv1 he2F hv2
    · have hvL : v ∈ L := (Finset.mem_filter.mp h2).2 v hv2
      have he1F : e₁ ∈ F := (Finset.mem_filter.mp (hM₂_sub h1)).1
      exact hfdeg_L hvL he1F hv1 (Finset.mem_filter.mp h2).1 hv2
    · obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp h2
      by_cases hvL : v ∈ L
      · exact hfdeg_L hvL (Finset.mem_filter.mp (hC_edge c₁.1 c₁.2).choose_spec.1).1 hv1
          (Finset.mem_filter.mp (hC_edge c₂.1 c₂.2).choose_spec.1).1 hv2
      · have hvC : v ∈ C := (Finset.mem_union.mp (hLC_univ ▸ Finset.mem_univ v)).resolve_left hvL
        have he1_spec := (hC_edge c₁.1 c₁.2).choose_spec
        have he2_spec := (hC_edge c₂.1 c₂.2).choose_spec
        have he1F : ec c₁ ∈ F := (Finset.mem_filter.mp he1_spec.1).1
        have he2F : ec c₂ ∈ F := (Finset.mem_filter.mp he2_spec.1).1
        obtain ⟨l₁, hl1_mem, hl1_L⟩ := hF_has_L he1F
        obtain ⟨l₂, hl2_mem, hl2_L⟩ := hF_has_L he2F
        have hnl1 : v ≠ l₁ := fun h ↦ Finset.disjoint_left.mp hLC_disj hl1_L (h ▸ hvC)
        have hnc1 : c₁.1 ≠ l₁ := fun h ↦ Finset.disjoint_left.mp hLC_disj hl1_L (h ▸ c₁.2)
        have hnl2 : v ≠ l₂ := fun h ↦ Finset.disjoint_left.mp hLC_disj hl2_L (h ▸ hvC)
        have hnc2 : c₂.1 ≠ l₂ := fun h ↦ Finset.disjoint_left.mp hLC_disj hl2_L (h ▸ c₂.2)
        have hvc1 : v = c₁.1 := sym2_eq_of_mem_ne hv1 he1_spec.2 hl1_mem hnl1 hnc1
        have hvc2 : v = c₂.1 := sym2_eq_of_mem_ne hv2 he2_spec.2 hl2_mem hnl2 hnc2
        have hc_eq : c₁ = c₂ := Subtype.ext (hvc1.symm.trans hvc2)
        rw [hc_eq]
  have hM_le : M.card ≤ G.matchingNumber :=
    le_matchingNumber_of_disjoint_edgeFinset M hM_sub_G hM_matching
  have hF_toNat : F.card = (edgeCoverNum G).toNat := by
    rw [← ENat.natCast_inj]
    simpa [ENat.natCast_toNat (IsIsolateFree.edgeCoverNum_ne_top hG)] using hFcard
  omega

/-- **Gallai's second identity (1959)** in `ℕ`: for every finite isolate-free simple graph `G`,
$\nu(G) + \mathrm{ec}(G) = |V(G)|$. -/
theorem IsIsolateFree.matchingNumber_add_edgeCoverNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) : G.matchingNumber + (edgeCoverNum G).toNat = Fintype.card V :=
  le_antisymm (edgeCoverNum_add_matchingNumber_le_card hG)
    (card_le_matchingNumber_add_edgeCoverNum hG)

/-- **Gallai's second identity (1959)** in `ℕ∞`: for every finite isolate-free simple graph `G`,
$\nu(G) + \mathrm{ec}(G) = |V(G)|$. -/
theorem IsIsolateFree.matchingNumber_add_edgeCoverNum_enat [Finite V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) : (G.matchingNumber : ℕ∞) + edgeCoverNum G = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hnat := IsIsolateFree.matchingNumber_add_edgeCoverNum hG
  have hne : edgeCoverNum G ≠ ⊤ := IsIsolateFree.edgeCoverNum_ne_top hG
  rw [Nat.card_eq_fintype_card, ← ENat.natCast_toNat hne, ← Nat.cast_add, hnat]

end GallaiSecondIdentity

/-! ### 3. Consequences for Independence Number and Perfect Matchings -/

section Consequences

variable {V : Type*}

/-- For every finite isolate-free simple graph `G`, weak duality $\nu(G) \le \tau(G)$ together with
Gallai's two identities yields $\alpha(G) \le \mathrm{ec}(G)$ in `ℕ∞`. -/
theorem IsIsolateFree.indepNum_le_edgeCoverNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) : (G.indepNum : ℕ∞) ≤ edgeCoverNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hg1 := G.indepNum_add_vertexCoverNum
  have hg2 := IsIsolateFree.matchingNumber_add_edgeCoverNum hG
  have hweak := G.matchingNumber_le_vertexCoverNum
  rw [← ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite, Nat.cast_le] at hweak
  rw [← ENat.natCast_toNat (IsIsolateFree.edgeCoverNum_ne_top hG), Nat.cast_le]
  omega

/-- For every finite isolate-free bipartite simple graph `G`, König's theorem and Gallai's two
identities yield $\mathrm{ec}(G) = \alpha(G)$ in `ℕ∞`. -/
theorem IsIsolateFree.edgeCoverNum_eq_indepNum_of_isBipartite [Finite V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) (hbip : G.IsBipartite) :
    edgeCoverNum G = (G.indepNum : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hg1 := G.indepNum_add_vertexCoverNum
  have hg2 := IsIsolateFree.matchingNumber_add_edgeCoverNum hG
  have hkonig := hbip.matchingNumber_eq_vertexCoverNum
  rw [← ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite, Nat.cast_inj] at hkonig
  rw [← ENat.natCast_toNat (IsIsolateFree.edgeCoverNum_ne_top hG), Nat.cast_inj]
  omega

/-- A finite simple graph `G` has $2\nu(G) = |V(G)|$ if and only if `G` admits a perfect
matching. -/
theorem two_mul_matchingNumber_eq_card_iff_exists_isPerfectMatching [Finite V]
    (G : SimpleGraph V) :
    2 * G.matchingNumber = Nat.card V ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro heq
    rcases cliqueUnion_two_isContained_iff.mp (cliqueUnion_two_isContained_matchingNumber G) with
      ⟨f, g, hf, hg, hfg, hadj⟩
    let U : Finset V := Finset.univ.image f ∪ Finset.univ.image g
    have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hv2
      exact hfg i j hji.symm
    have hU_card : U.card = Fintype.card V := by
      dsimp only [U]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf,
        Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
      omega
    have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hU_card
    let M : G.Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦ ∃ i : Fin G.matchingNumber, (u = f i ∧ v = g i) ∨ (u = g i ∧ v = f i)
        adj_sub := by
          rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hadj i
          · exact (hadj i).symm
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩ }
    refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
    have hvU : v ∈ U := hU_univ ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hvU with hv1 | hv2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv1
      refine ⟨g i, show M.Adj (f i) (g i) from ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      intro w hw
      change ∃ j : Fin G.matchingNumber, (f i = f j ∧ w = g j) ∨ (f i = g j ∧ w = f j) at hw
      rcases hw with ⟨j, ⟨hfi, rfl⟩ | ⟨hfg', -⟩⟩
      · rw [hf hfi]
      · exact absurd hfg' (hfg i j)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv2
      refine ⟨f i, show M.Adj (g i) (f i) from ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      intro w hw
      change ∃ j : Fin G.matchingNumber, (g i = f j ∧ w = g j) ∨ (g i = g j ∧ w = f j) at hw
      rcases hw with ⟨j, ⟨hgf, -⟩ | ⟨hgi, rfl⟩⟩
      · exact absurd hgf.symm (hfg j i)
      · rw [hg hgi]
  · rintro ⟨M, hM⟩
    have hle := G.matchingNumber_le_card_div_two
    rw [Nat.card_eq_fintype_card] at hle
    have hM_edge : M.coe.edgeSet.ncard ≤ G.matchingNumber :=
      hM.1.ncard_coe_edgeSet_le_matchingNumber
    have hsum : ∑ v : M.verts, M.coe.degree v = 2 * M.coe.edgeFinset.card := by
      simpa using M.coe.sum_degrees_eq_twice_card_edges
    have hdeg1 : ∀ v : M.verts, M.coe.degree v = 1 := fun v ↦ by
      rw [← M.coe.card_neighborFinset_eq_degree, Finset.card_eq_one]
      obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v.1
      have hw_mem : w ∈ M.verts := hM.2 w
      refine ⟨⟨w, hw_mem⟩, Finset.ext fun u ↦ ?_⟩
      simp only [mem_neighborFinset, Subgraph.coe_adj, Finset.mem_singleton]
      exact ⟨fun hvu ↦ Subtype.ext (huniq u.1 hvu), fun hu ↦ hu ▸ hw⟩
    have hverts : Fintype.card M.verts = Fintype.card V := by
      have htop : M.verts = Set.univ := Set.eq_univ_iff_forall.mpr hM.2
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, htop, Nat.card_coe_set_eq,
        Set.ncard_univ]
    have hcard_eq : M.coe.edgeSet.ncard = M.coe.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    simp only [hdeg1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hverts] at hsum
    omega

/-- Every finite isolate-free simple graph satisfies $|V(G)| \le 2\mathrm{ec}(G)$ in `ℕ∞`. -/
theorem IsIsolateFree.card_le_two_mul_edgeCoverNum [Finite V] {G : SimpleGraph V}
    (hG : G.IsIsolateFree) : (Nat.card V : ℕ∞) ≤ 2 * edgeCoverNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have h2m := G.matchingNumber_le_card_div_two
  have hg2 := IsIsolateFree.matchingNumber_add_edgeCoverNum hG
  rw [Nat.card_eq_fintype_card] at h2m ⊢
  rw [← ENat.natCast_toNat (IsIsolateFree.edgeCoverNum_ne_top hG), ← Nat.cast_ofNat,
    ← Nat.cast_mul, Nat.cast_le]
  omega

/-- For a finite isolate-free simple graph `G`, $2\mathrm{ec}(G) = |V(G)|$ holds in `ℕ∞` if and
only if `G` admits a perfect matching. -/
theorem IsIsolateFree.two_mul_edgeCoverNum_eq_card_iff_exists_isPerfectMatching [Finite V]
    {G : SimpleGraph V} (hG : G.IsIsolateFree) :
    2 * edgeCoverNum G = (Nat.card V : ℕ∞) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← two_mul_matchingNumber_eq_card_iff_exists_isPerfectMatching]
  have hg2 := IsIsolateFree.matchingNumber_add_edgeCoverNum hG
  rw [Nat.card_eq_fintype_card, ← ENat.natCast_toNat (IsIsolateFree.edgeCoverNum_ne_top hG),
    ← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_inj]
  omega

end Consequences

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- On the non-bipartite triangle `K₃`, `ec(K₃) = 2 > 1 = α(K₃)`. -/
theorem edgeCoverNum_completeGraph_fin3 :
    edgeCoverNum (⊤ : SimpleGraph (Fin 3)) = 2 := by
  have hiso : (⊤ : SimpleGraph (Fin 3)).IsIsolateFree := isIsolateFree_top
  have hg2 := IsIsolateFree.matchingNumber_add_edgeCoverNum hiso
  rw [matchingNumber_completeGraph_fin3, Fintype.card_fin] at hg2
  rw [← ENat.natCast_toNat (IsIsolateFree.edgeCoverNum_ne_top hiso)]
  norm_cast
  omega

/-- On the bipartite path `P₄`, `ec(P₄) = 2 = ν(P₄)`. -/
theorem edgeCoverNum_pathGraph_four : edgeCoverNum (pathGraph 4) = 2 := by
  have hiso : (pathGraph 4).IsIsolateFree := by
    rw [isIsolateFree_iff]
    intro v
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hg2 := IsIsolateFree.matchingNumber_add_edgeCoverNum hiso
  rw [matchingNumber_pathGraph_four, Fintype.card_fin] at hg2
  rw [← ENat.natCast_toNat (IsIsolateFree.edgeCoverNum_ne_top hiso)]
  norm_cast
  omega

/-- On the edgeless two-vertex graph `⊥ : SimpleGraph (Fin 2)`, no edge cover exists so
`edgeCoverNum = ⊤`. -/
theorem edgeCoverNum_bot_fin2 : edgeCoverNum (⊥ : SimpleGraph (Fin 2)) = ⊤ :=
  edgeCoverNum_eq_top_of_not_isIsolateFree not_isIsolateFree_bot

end Witnesses

end PaperLib.SimpleGraph
