module

public import PaperLib.Combinatorics.SimpleGraph.PosSemidefZeroForcing.Reversal

/-!
# Induced Path Coverings and the Zero Forcing Upper Bound

Defines induced path subsets (`PaperLib.SimpleGraph.IsInducedPathSet`), induced path coverings
(`PaperLib.SimpleGraph.IsInducedPathCover`), and the path cover number
(`PaperLib.SimpleGraph.pathCoverNumber`), and proves under standard Lean axioms that every forcing
chain induces a path in `G` and consequently `P(G) ≤ Z(G)` for every finite simple graph `G`.

## Main declarations

- `PaperLib.SimpleGraph.IsInducedPathSet`, `PaperLib.SimpleGraph.IsInducedPathCover`,
  `PaperLib.SimpleGraph.pathCoverNumber`
- `PaperLib.SimpleGraph.isInducedPathSet_singleton`,
  `PaperLib.SimpleGraph.isInducedPathCover_singletons`,
  `PaperLib.SimpleGraph.le_pathCoverNumber_iff`,
  `PaperLib.SimpleGraph.one_le_pathCoverNumber`
- `PaperLib.SimpleGraph.Iso.pathCoverNumber_eq`
- `PaperLib.SimpleGraph.IsForcingChain.isInducedPathSet`
- `PaperLib.SimpleGraph.pathCoverNumber_le_zeroForcingNumber`
- `PaperLib.SimpleGraph.pathCoverNumber_and_reversal_pathGraph_three`

## References

- F. Barioli, S. Fallat, and L. Hogben, *Computation of minimal rank and path cover number for
  certain graphs*, Linear Algebra and its Applications 392 (2004), 289--303.
  DOI: `10.1016/j.laa.2004.06.019`.
- S. M. Fallat and L. Hogben, *The minimum rank of symmetric matrices described by a graph:
  A survey*, Linear Algebra and its Applications 426 (2007), 558--582.
  DOI: `10.1016/j.laa.2007.05.036`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007.
  DOI: `10.1007/978-1-84628-970-5`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section InducedPathCover

variable {V W : Type*}

/-- A nonempty subset `P ⊆ V` is an **induced path subset** of `G` if `G.induce P` is isomorphic to
`pathGraph P.ncard`. -/
@[expose]
def IsInducedPathSet (G : SimpleGraph V) (P : Set V) : Prop :=
  P.Nonempty ∧ Nonempty (G.induce P ≃g pathGraph P.ncard)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsInducedPathSet`. -/
lemma isInducedPathSet_def (G : SimpleGraph V) (P : Set V) :
    IsInducedPathSet G P = (P.Nonempty ∧ Nonempty (G.induce P ≃g pathGraph P.ncard)) := rfl

/-- Every singleton vertex `{v}` forms an induced path subset. -/
@[simp]
theorem isInducedPathSet_singleton (G : SimpleGraph V) (v : V) : IsInducedPathSet G {v} := by
  refine ⟨Set.singleton_nonempty v, ⟨?_⟩⟩
  rw [Set.ncard_singleton]
  exact
    { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      invFun := fun _ ↦ ⟨v, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.symm
      right_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by omega)
      map_rel_iff' := fun {a b} ↦ by
        have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
        subst hab
        simp }

/-- An **induced path covering** of `G` is a finite partition of `V` into pairwise disjoint induced
path subsets. -/
@[expose]
def IsInducedPathCover (G : SimpleGraph V) (𝒞 : Set (Set V)) : Prop :=
  𝒞.Finite ∧ (∀ P ∈ 𝒞, IsInducedPathSet G P) ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = Set.univ

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsInducedPathCover`. -/
lemma isInducedPathCover_def (G : SimpleGraph V) (𝒞 : Set (Set V)) :
    IsInducedPathCover G 𝒞 =
      (𝒞.Finite ∧ (∀ P ∈ 𝒞, IsInducedPathSet G P) ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = Set.univ) :=
  rfl

/-- Every finite graph admits an induced path covering by singletons. -/
theorem isInducedPathCover_singletons [Finite V] (G : SimpleGraph V) :
    IsInducedPathCover G (Set.range fun v : V ↦ ({v} : Set V)) := by
  refine ⟨Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩; exact isInducedPathSet_singleton G v
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    exact Set.disjoint_singleton.mpr fun huv ↦ hne (congrArg _ huv)
  · ext v; simp

/-- The **path cover number** `P(G)` of a graph `G`: the minimum number of pairwise disjoint
induced paths covering `V`. -/
noncomputable def pathCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ 𝒞 : Set (Set V), IsInducedPathCover G 𝒞 ∧ 𝒞.ncard = m}

/-- Definitional unfolding of `PaperLib.SimpleGraph.pathCoverNumber`. -/
lemma pathCoverNumber_def (G : SimpleGraph V) :
    pathCoverNumber G = sInf {m : ℕ | ∃ 𝒞 : Set (Set V), IsInducedPathCover G 𝒞 ∧ 𝒞.ncard = m} :=
  by rfl

/-- Every induced path covering upper-bounds `pathCoverNumber G`. -/
theorem pathCoverNumber_le_of_isInducedPathCover {G : SimpleGraph V} {𝒞 : Set (Set V)}
    (h𝒞 : IsInducedPathCover G 𝒞) : pathCoverNumber G ≤ 𝒞.ncard :=
  Nat.sInf_le ⟨𝒞, h𝒞, rfl⟩

/-- Every finite graph attains its `pathCoverNumber` on some induced path covering. -/
theorem exists_isInducedPathCover_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ 𝒞 : Set (Set V), IsInducedPathCover G 𝒞 ∧ 𝒞.ncard = pathCoverNumber G :=
  Nat.sInf_mem (s := {m : ℕ | ∃ 𝒞, IsInducedPathCover G 𝒞 ∧ 𝒞.ncard = m})
    ⟨_, _, isInducedPathCover_singletons G, rfl⟩

/-- Lower-bound characterization of `PaperLib.SimpleGraph.pathCoverNumber` on finite graphs. -/
theorem le_pathCoverNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ pathCoverNumber G ↔ ∀ 𝒞 : Set (Set V), IsInducedPathCover G 𝒞 → k ≤ 𝒞.ncard := by
  refine ⟨fun hk _ h𝒞 ↦ hk.trans (pathCoverNumber_le_of_isInducedPathCover h𝒞), fun h ↦ ?_⟩
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isInducedPathCover_ncard_eq G
  exact hcard ▸ h 𝒞 h𝒞

/-- On any finite nonempty graph, `1 ≤ pathCoverNumber G`. -/
theorem one_le_pathCoverNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ pathCoverNumber G := by
  rw [le_pathCoverNumber_iff]
  intro 𝒞 h𝒞
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv₀ : v₀ ∈ ⋃₀ 𝒞 := h𝒞.2.2.2 ▸ trivial
  obtain ⟨P, hP, _⟩ := Set.mem_sUnion.mp hv₀
  exact Nat.succ_le_of_lt (Set.ncard_pos h𝒞.1 |>.mpr ⟨P, hP⟩)

private lemma isInducedPathCover_image_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {𝒞 : Set (Set V)} (h𝒞 : IsInducedPathCover G 𝒞) :
    IsInducedPathCover H ((Set.image f) '' 𝒞) ∧ ((Set.image f) '' 𝒞).ncard = 𝒞.ncard := by
  have hinj_set : Function.Injective (Set.image f : Set V → Set W) :=
    Set.image_injective.mpr f.injective
  refine ⟨⟨h𝒞.1.image _, ?_, ?_, ?_⟩, Set.ncard_image_of_injective 𝒞 hinj_set⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hneP, ⟨isoP⟩⟩ := h𝒞.2.1 P hP
    refine ⟨hneP.image f, ⟨?_⟩⟩
    rw [Set.ncard_image_of_injective P f.injective]
    have heq_ind : H.induce (f '' P) ≃g G.induce P :=
      { toFun := fun x ↦ ⟨f.symm x.1, by
          obtain ⟨y, hyP, hyx⟩ := x.2
          simpa [← hyx] using hyP⟩
        invFun := fun y ↦ ⟨f y.1, y.1, y.2, rfl⟩
        left_inv := fun x ↦ Subtype.ext (f.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (f.symm_apply_apply y.1)
        map_rel_iff' := fun {a b} ↦ by
          simp only [induce_adj, Equiv.coe_fn_mk]
          exact f.symm.map_adj_iff }
    exact heq_ind.trans isoP
  · rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ hne
    exact Set.disjoint_image_of_injective f.injective
      (h𝒞.2.2.1 hP₁ hP₂ fun h ↦ hne (congrArg _ h))
  · ext w
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hw : f.symm w ∈ ⋃₀ 𝒞 := h𝒞.2.2.2 ▸ trivial
    obtain ⟨P, hP, hmem⟩ := Set.mem_sUnion.mp hw
    exact Set.mem_sUnion.mpr ⟨f '' P, ⟨P, hP, rfl⟩, f.symm w, hmem, f.apply_symm_apply w⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.pathCoverNumber`. -/
theorem Iso.pathCoverNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : pathCoverNumber G = pathCoverNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isInducedPathCover_ncard_eq H
    obtain ⟨h1, h2⟩ := isInducedPathCover_image_iso e.symm h𝒞
    exact (pathCoverNumber_le_of_isInducedPathCover h1).trans_eq (h2.trans hcard)
  · obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isInducedPathCover_ncard_eq G
    obtain ⟨h1, h2⟩ := isInducedPathCover_image_iso e h𝒞
    exact (pathCoverNumber_le_of_isInducedPathCover h1).trans_eq (h2.trans hcard)

private lemma stepIndex_strictMono_of_isForcingChain {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) {c : List V} (hc : IsForcingChain L c) :
    ∃ idx : Fin (c.length - 1) → Fin L.length,
      (∀ i : Fin (c.length - 1),
        L[(idx i).1] = (c[i.1]'(by omega), c[i.1 + 1]'(by omega))) ∧
      StrictMono (fun i ↦ (idx i).1) := by
  have hex : ∀ i : Fin (c.length - 1), ∃ t : Fin L.length,
      L[t.1] = (c[i.1]'(by omega), c[i.1 + 1]'(by omega)) := by
    intro i
    have hrel : (c[i.1]'(by omega), c[i.1 + 1]'(by omega)) ∈ L :=
      List.isChain_iff_getElem.mp hc.2 i.1 (by omega)
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hrel
    exact ⟨⟨t, ht⟩, hget⟩
  choose idx hidx using hex
  have hstep_lt : ∀ (i : ℕ) (hi : i + 1 < c.length - 1),
      (idx ⟨i, by omega⟩).1 < (idx ⟨i + 1, hi⟩).1 := by
    intro i hi
    have h1 := hL (idx ⟨i, by omega⟩)
    have h2 := hL (idx ⟨i + 1, hi⟩)
    simp only [Fin.getElem_fin] at h1 h2
    have hp1 := hidx ⟨i, by omega⟩
    have hp2 := hidx ⟨i + 1, hi⟩
    by_contra hle
    push Not at hle
    have hmid_in : c[i + 1] ∈ forcingPrefix B L (idx ⟨i, by omega⟩).1 := by
      have hfst_in : (L[(idx ⟨i + 1, hi⟩).1]).1 ∈ forcingPrefix B L (idx ⟨i + 1, hi⟩).1 := h2.1
      rw [hp2] at hfst_in
      exact forcingPrefix_mono B L hle hfst_in
    have hmid_out : c[i + 1] ∉ forcingPrefix B L (idx ⟨i, by omega⟩).1 := by
      have hsnd_out := h1.2.1
      rwa [hp1] at hsnd_out
    exact hmid_out hmid_in
  refine ⟨idx, hidx, fun a b hab ↦ ?_⟩
  have hgen : ∀ d : ℕ, ∀ (x y : Fin (c.length - 1)),
      y.1 - x.1 = d → x.1 < y.1 → (idx x).1 < (idx y).1 := by
    intro d
    induction d with
    | zero => intro x y hd hlt; omega
    | succ d ih =>
        intro x y hd hlt
        by_cases h1 : x.1 + 1 = y.1
        · have hy_eq : y = ⟨x.1 + 1, h1 ▸ y.2⟩ := Fin.ext h1.symm
          rw [hy_eq]
          exact hstep_lt x.1 (h1 ▸ y.2)
        · have hx1_lt : x.1 + 1 < c.length - 1 := by omega
          exact lt_trans (hstep_lt x.1 hx1_lt)
            (ih ⟨x.1 + 1, hx1_lt⟩ y (by simp; omega) (by simp; omega))
  exact hgen (b.1 - a.1) a b rfl hab

/-- Every forcing chain of a valid sequential forcing list induces a chordless path in `G`. -/
theorem IsForcingChain.isInducedPathSet {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) {c : List V} (hc : IsForcingChain L c) :
    IsInducedPathSet G {x | x ∈ c} := by
  classical
  have hc_pos : 0 < c.length := List.length_pos_iff.mpr hc.1
  obtain ⟨idx, hidx, hmono⟩ := stepIndex_strictMono_of_isForcingChain hL hc
  have hnod : c.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only at hab
    by_contra hne
    have hab_ne : a ≠ b := Fin.val_ne_of_ne hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) hab_ne.symm (by omega)
    · have hb1 : b - 1 < c.length - 1 := by omega
      have ha_lt : a < c.length - 1 := by omega
      have hstep_b := hL (idx ⟨b - 1, hb1⟩)
      simp only [Fin.getElem_fin] at hstep_b
      have hpb := hidx ⟨b - 1, hb1⟩
      have hcb_eq : c[b - 1 + 1]'(by omega) = c[b] := by congr 1; omega
      have hcb_out : c[b] ∉ forcingPrefix B L (idx ⟨b - 1, hb1⟩).1 := by
        have hout := hstep_b.2.1; rwa [hpb, hcb_eq] at hout
      have hle_idx : (idx ⟨a, ha_lt⟩).1 ≤ (idx ⟨b - 1, hb1⟩).1 := by
        rcases eq_or_lt_of_le (show a ≤ b - 1 by omega) with heq | hst
        · have hfeq : (⟨a, ha_lt⟩ : Fin (c.length - 1)) = ⟨b - 1, hb1⟩ := Fin.ext heq
          rw [hfeq]
        · exact (hmono hst).le
      have hca_in : c[a] ∈ forcingPrefix B L (idx ⟨b - 1, hb1⟩).1 := by
        have hstep_a := hL (idx ⟨a, ha_lt⟩)
        simp only [Fin.getElem_fin] at hstep_a
        have hin := hstep_a.1
        rw [hidx ⟨a, ha_lt⟩] at hin
        exact forcingPrefix_mono B L hle_idx hin
      exact hcb_out (hab ▸ hca_in)
  have hadj_iff : ∀ (a b : Fin c.length),
      G.Adj c[a.1] c[b.1] ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
    intro a b
    constructor
    · intro hadj
      have hne : a.1 ≠ b.1 := fun h ↦ by simp [h] at hadj
      wlog hlt : a.1 < b.1 generalizing a b
      · rcases (this b a hadj.symm hne.symm (by omega)) with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
      · refine Or.inl ?_
        by_contra hgap
        have ha_lt : a.1 < c.length - 1 := by omega
        have hb1 : b.1 - 1 < c.length - 1 := by omega
        have hlt_idx : (idx ⟨a.1, ha_lt⟩).1 < (idx ⟨b.1 - 1, hb1⟩).1 :=
          hmono (show (⟨a.1, ha_lt⟩ : Fin (c.length - 1)) < ⟨b.1 - 1, hb1⟩ by
            rw [Fin.lt_def]; simp only; omega)
        have hstep_a := hL (idx ⟨a.1, ha_lt⟩)
        have hstep_b := hL (idx ⟨b.1 - 1, hb1⟩)
        simp only [Fin.getElem_fin] at hstep_a hstep_b
        have hpa := hidx ⟨a.1, ha_lt⟩
        have hpb := hidx ⟨b.1 - 1, hb1⟩
        have hcb_eq : c[b.1 - 1 + 1]'(by omega) = c[b.1] := by congr 1; omega
        have hcb_out_a : c[b.1] ∉ forcingPrefix B L (idx ⟨a.1, ha_lt⟩).1 := fun hm ↦ by
          have hout := hstep_b.2.1; rw [hpb, hcb_eq] at hout
          exact hout (forcingPrefix_mono B L hlt_idx.le hm)
        have huniq := hstep_a.2.2.2 c[b.1] (by simpa [hpa] using hadj) hcb_out_a
        have hca1 : (L[(idx ⟨a.1, ha_lt⟩).1]).2 = c[a.1 + 1]'(by omega) := by simp [hpa]
        rw [hca1] at huniq
        have hinj := List.nodup_iff_injective_getElem.mp hnod
        have hbeqa1 : b.1 = a.1 + 1 := Fin.val_eq_of_eq <| hinj
          (a₁ := b) (a₂ := ⟨a.1 + 1, by omega⟩) huniq
        omega
    · rintro (hab | hba)
      · have hmem : (c[a.1], c[b.1]) ∈ L := by
          have hr := List.isChain_iff_getElem.mp hc.2 a.1 (by omega)
          simpa [hab] using hr
        exact IsForcingSeq.adj_of_mem hL hmem
      · have hmem : (c[b.1], c[a.1]) ∈ L := by
          have hr := List.isChain_iff_getElem.mp hc.2 b.1 (by omega)
          simpa [hba] using hr
        exact (IsForcingSeq.adj_of_mem hL hmem).symm
  set P : Set V := {x | x ∈ c}
  have hP_card : P.ncard = c.length := by
    rw [show P = (c.toFinset : Set V) by ext; simp [P], Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hnod]
  refine ⟨⟨c[0], List.getElem_mem hc_pos⟩, ⟨?_⟩⟩
  rw [hP_card]
  exact (
    { toFun := fun i : Fin c.length ↦ ⟨c[i.1], List.getElem_mem i.2⟩
      invFun := fun x : P ↦ ⟨c.idxOf x.1, List.idxOf_lt_length_of_mem x.2⟩
      left_inv := fun i ↦ Fin.ext (List.Nodup.idxOf_getElem hnod i.1 i.2)
      right_inv := fun x ↦ Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem x.2))
      map_rel_iff' := fun {i j} ↦ by
        simp only [induce_adj, Equiv.coe_fn_mk, pathGraph_adj]
        exact hadj_iff i j } : pathGraph c.length ≃g G.induce P).symm

/-- **Zero forcing upper bound on path cover number**: for every finite graph `G`,
`pathCoverNumber G ≤ G.zeroForcingNumber`. -/
theorem pathCoverNumber_le_zeroForcingNumber [Finite V] (G : SimpleGraph V) :
    pathCoverNumber G ≤ G.zeroForcingNumber := by
  classical
  obtain ⟨Z, hZ, hZ_card⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨L, hchr, _⟩ := exists_isChronologicalForcingList hZ
  obtain ⟨hdisj, hunion, _⟩ := IsForcingSeq.forcingChainFrom_partition hchr.1
  let f : V → Set V := fun z ↦ {x | x ∈ forcingChainFrom L z}
  set 𝒞 : Set (Set V) := f '' Z
  have hcover : IsInducedPathCover G 𝒞 := by
    refine ⟨(Set.toFinite Z).image f, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hmax := IsForcingSeq.isMaximalForcingChain_forcingChainFrom hchr.1 hz
      exact hmax.choose_spec.1.isInducedPathSet hchr.1
    · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne
      exact hdisj z₁ hz₁ z₂ hz₂ fun h ↦ hne (congrArg f h)
    · ext x
      have hx := Set.ext_iff.mp (hunion.trans hchr.2) x
      simpa [𝒞, f, Set.mem_sUnion] using hx
  calc pathCoverNumber G
    _ ≤ 𝒞.ncard := pathCoverNumber_le_of_isInducedPathCover hcover
    _ ≤ Z.ncard := Set.ncard_image_le (Set.toFinite Z)
    _ = G.zeroForcingNumber := hZ_card

/-- Nontrivial witness on `pathGraph 3`: `pathCoverNumber = 1` with two distinct minimum zero
forcing sets `{0}` and `{2}` connected by zero-forcing reversal. -/
theorem pathCoverNumber_and_reversal_pathGraph_three :
    pathCoverNumber (pathGraph 3) = 1 ∧
      IsChronologicalForcingList (pathGraph 3) {0} [(0, 1), (1, 2)] ∧
      zeroForcingReversal ({0} : Set (Fin 3)) [(0, 1), (1, 2)] = {2} := by
  have hle : pathCoverNumber (pathGraph 3) ≤ 1 :=
    (pathCoverNumber_le_zeroForcingNumber (pathGraph 3)).trans_eq
      (zeroForcingNumber_pathGraph (by omega))
  have hge : 1 ≤ pathCoverNumber (pathGraph 3) := one_le_pathCoverNumber (pathGraph 3)
  have hchr : IsChronologicalForcingList (pathGraph 3) {0} [(0, 1), (1, 2)] := by
    refine ⟨?_, ?_⟩
    · rw [IsForcingSeq.cons_iff, IsForcingSeq.cons_iff]
      refine ⟨?_, ?_, isForcingSeq_nil _ _⟩
      · refine ⟨rfl, by decide, by simp [pathGraph_adj], fun w hadj hw ↦ ?_⟩
        fin_cases w <;> simp_all [pathGraph_adj]
      · refine ⟨Or.inl rfl, by decide, by simp [pathGraph_adj], fun w hadj hw ↦ ?_⟩
        fin_cases w <;> simp_all [pathGraph_adj]
    · ext x; fin_cases x <;> simp
  refine ⟨le_antisymm hle hge, hchr, ?_⟩
  rw [hchr.zeroForcingReversal_eq_compl_fst]
  ext x; fin_cases x <;> simp

end InducedPathCover

end PaperLib.SimpleGraph
