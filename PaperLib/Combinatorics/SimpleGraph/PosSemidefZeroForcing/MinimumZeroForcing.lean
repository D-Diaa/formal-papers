module

public import PaperLib.Combinatorics.FailedZeroForcing.Basic

import PaperLib.Combinatorics.SimpleGraph.PosSemidefZeroForcing.Reversal

/-!
# Minimum Zero Forcing Sets of Nontrivial Connected Graphs

Proves that every connected finite simple graph of order greater than one satisfies
`Z(G) < |V(G)|`, admits at least two distinct minimum zero forcing sets, has a white neighbor
outside `Z` for every vertex of every minimum zero forcing set `Z`, and has empty intersection
across all minimum zero forcing sets, proved under standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.Connected.zeroForcingNumber_lt_natCard`
- `PaperLib.SimpleGraph.Connected.exists_ne_isMinimumZeroForcingSet`
- `PaperLib.SimpleGraph.Connected.exists_adj_notMem_of_isMinimumZeroForcingSet`
- `PaperLib.SimpleGraph.Connected.iInter_isMinimumZeroForcingSet_eq_empty`
- `PaperLib.SimpleGraph.iInter_isMinimumZeroForcingSet_top_two`

## References

- S. M. Fallat, L. Hogben, *The minimum rank of symmetric matrices described by a graph: A survey*,
  Linear Algebra and its Applications 426 (2007), 558--582.
- J. Ekstrand, C. Erickson, H. T. Hall, D. Hay, L. Hogben, R. Johnson, N. Kingsley, S. Osborne,
  T. Peters, J. Roat, A. Ross, D. D. Row, N. Warnberg, M. Young, *Positive semidefinite zero
  forcing*, Linear Algebra and its Applications 439 (2013), 1862--1874.
- J. A. Bondy, U. S. R. Murty, *Graph Theory*, Springer, 2007.
- R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ConnectedMinimumZFS

variable {V : Type*}

/-- Every connected finite graph of order greater than one has `Z(G) < |V(G)|`. -/
theorem Connected.zeroForcingNumber_lt_natCard [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.zeroForcingNumber < Nat.card V := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ =>
      have hzf : G.IsZeroForcingSet (Set.univ \ {w}) := by
        have hstep : w ∈ G.zeroForcingStep (Set.univ \ {w}) := by
          refine Or.inr ⟨u, ⟨trivial, fun h ↦ G.ne_of_adj hadj (Set.mem_singleton_iff.mp h)⟩,
            fun h ↦ h.2 rfl, hadj, fun x _ hx_not ↦ ?_⟩
          by_contra hxw
          exact hx_not ⟨trivial, hxw⟩
        have huniv : G.zeroForcingStep (Set.univ \ {w}) = Set.univ := by
          classical
          ext x
          exact ⟨fun _ ↦ trivial, fun _ ↦ if hxw : x = w then hxw ▸ hstep else
            G.subset_zeroForcingStep _ ⟨trivial, hxw⟩⟩
        rw [isZeroForcingSet_iff]
        exact Set.eq_univ_of_subset
          (G.zeroForcingStep_subset_zeroForcingClosure (Set.univ \ {w})) huniv
      have hle := G.zeroForcingNumber_le_of_isZeroForcingSet hzf
      have hcard : (Set.univ \ {w} : Set V).ncard + 1 = Nat.card V := by
        have hd : Disjoint (Set.univ \ {w} : Set V) {w} := disjoint_sdiff_self_left
        have hu := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
        rw [Set.sdiff_union_self, Set.univ_union, Set.ncard_univ, Set.ncard_singleton] at hu
        exact hu.symm
      omega

/-- **Non-uniqueness of minimum zero forcing sets**: no connected finite graph of order greater
than one has a unique minimum zero forcing set. -/
theorem Connected.exists_ne_isMinimumZeroForcingSet [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {Z : Set V} (hZ : G.IsMinimumZeroForcingSet Z) :
    ∃ W : Set V, G.IsMinimumZeroForcingSet W ∧ W ≠ Z := by
  have hZ_eq := (isMinimumZeroForcingSet_iff_ncard_eq.mp hZ).2
  obtain ⟨L, hchr, hlen⟩ := exists_isChronologicalForcingList hZ.1
  have hlt := Connected.zeroForcingNumber_lt_natCard hconn
  have hL_pos : 0 < L.length := by omega
  refine ⟨zeroForcingReversal Z L, hchr.isMinimumZeroForcingSet_zeroForcingReversal hZ, ?_⟩
  intro heq
  have h0 := hchr.1 ⟨0, hL_pos⟩
  simp only [Fin.getElem_fin] at h0
  have hu_Z : L[0].1 ∈ Z := by simpa using h0.1
  have hu_W : L[0].1 ∈ zeroForcingReversal Z L := heq.symm ▸ hu_Z
  rw [hchr.zeroForcingReversal_eq_compl_fst] at hu_W
  exact hu_W.2 (List.mem_map.mpr ⟨L[0], List.getElem_mem hL_pos, rfl⟩)

/-- **White-neighbor lemma**: in a connected finite graph of order greater than one, every vertex of
every minimum zero forcing set `Z` has at least one neighbor outside `Z`. -/
theorem Connected.exists_adj_notMem_of_isMinimumZeroForcingSet [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) {Z : Set V} (hZ : G.IsMinimumZeroForcingSet Z)
    {z : V} (hz : z ∈ Z) : ∃ w ∉ Z, G.Adj z w := by
  by_contra hall
  push Not at hall
  obtain ⟨y, hyz⟩ := exists_ne z
  obtain ⟨p⟩ := hconn z y
  have hex_nbr : ∃ v : V, G.Adj z v := by
    cases p with
    | nil => exact False.elim (hyz.symm rfl)
    | @cons _ v _ hadj _ => exact ⟨v, hadj⟩
  obtain ⟨v, hzv⟩ := hex_nbr
  have hvZ : v ∈ Z := by_contra fun hv ↦ hall v hv hzv
  obtain ⟨L, hchr, _⟩ := exists_isChronologicalForcingList hZ.1
  have hz_not_fst : z ∉ L.map Prod.fst := by
    intro hm
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_map] at hk
    simp only [List.getElem_map] at hget
    have hstep := hchr.1 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hstep
    have hwk_not_Z : L[k].2 ∉ Z := fun hwZ ↦
      hstep.2.1 (forcingPrefix_mono Z L (Nat.zero_le k) (by simpa using hwZ))
    exact hall L[k].2 hwk_not_Z (hget ▸ hstep.2.2.1)
  set W : Set V := zeroForcingReversal Z L
  have hW_min : G.IsMinimumZeroForcingSet W := hchr.isMinimumZeroForcingSet_zeroForcingReversal hZ
  have hzW : z ∈ W := by
    change z ∈ zeroForcingReversal Z L
    rw [hchr.zeroForcingReversal_eq_compl_fst]
    exact ⟨trivial, hz_not_fst⟩
  set L' : List (V × V) := L.reverse.map Prod.swap
  have hchr' : IsChronologicalForcingList G W L' := hchr.isChronologicalForcingList_reverse_swap
  have hno_z_fst : ∀ p ∈ L', p.1 ≠ z ∧ ¬ G.Adj p.1 z := by
    intro p hp
    obtain ⟨q, hq_rev, rfl⟩ := List.mem_map.mp hp
    have hqL : q ∈ L := List.mem_reverse.mp hq_rev
    have hq_snd : q.2 ∈ L.map Prod.snd := List.mem_map.mpr ⟨q, hqL, rfl⟩
    have hq_not_Z : q.2 ∉ Z := Set.disjoint_right.mp hchr.1.disjoint_targets hq_snd
    exact ⟨fun heq ↦ hq_not_Z ((show q.2 = z from heq) ▸ hz),
      fun hadj ↦ hall q.2 hq_not_Z hadj.symm⟩
  have hno_z_snd : z ∉ L'.map Prod.snd := by simpa [L'] using hz_not_fst
  have hseq_minus : G.IsForcingSeq (W \ {z}) L' := by
    intro i
    have hi := hchr'.1 i
    have hpre : forcingPrefix (W \ {z}) L' i.1 = forcingPrefix W L' i.1 \ {z} := by
      ext x
      simp only [forcingPrefix_def, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hxW, hxz⟩ | htake)
        · exact ⟨Or.inl hxW, hxz⟩
        · refine ⟨Or.inr htake, fun hxz ↦ hno_z_snd ?_⟩
          subst hxz
          obtain ⟨q, hq_take, hq_eq⟩ := List.mem_map.mp htake
          exact List.mem_map.mpr ⟨q, List.mem_of_mem_take hq_take, hq_eq⟩
      · rintro ⟨(hxW | htake), hxz⟩
        · exact Or.inl ⟨hxW, hxz⟩
        · exact Or.inr htake
    have hprop := hno_z_fst L'[i.1] (List.getElem_mem i.2)
    rw [hpre]
    refine ⟨⟨hi.1, hprop.1⟩, fun h ↦ hi.2.1 h.1, hi.2.2.1, fun w hadj hw_not ↦ ?_⟩
    have hw_ne_z : w ≠ z := fun h ↦ hprop.2 (h ▸ hadj)
    exact hi.2.2.2 w hadj fun hw_in ↦ hw_not ⟨hw_in, hw_ne_z⟩
  have huniv_minus : (W \ {z}) ∪ {x | x ∈ L'.map Prod.snd} = Set.univ \ {z} := by
    ext x
    have hx_all := Set.ext_iff.mp hchr'.2 x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_univ, true_and,
      iff_true, Set.mem_ofPred_eq] at hx_all ⊢
    constructor
    · rintro (⟨_, hxz⟩ | hxsnd)
      · exact hxz
      · exact fun hxz ↦ hno_z_snd (hxz ▸ hxsnd)
    · intro hxz
      rcases hx_all with hxW | hxsnd
      · exact Or.inl ⟨hxW, hxz⟩
      · exact Or.inr hxsnd
  have hv_ne_z : v ≠ z := (G.ne_of_adj hzv).symm
  have hfinal_zf : G.IsZeroForcingSet (W \ {z}) := by
    have hsub_cl := hseq_minus.subset_zeroForcingClosure
    rw [huniv_minus] at hsub_cl
    have hv_cl : v ∈ G.zeroForcingClosure (W \ {z}) := hsub_cl ⟨trivial, hv_ne_z⟩
    have hz_cl : z ∈ G.zeroForcingClosure (W \ {z}) := by
      by_contra hz_not
      have hstep_z : z ∈ G.zeroForcingStep (G.zeroForcingClosure (W \ {z})) := by
        refine Or.inr ⟨v, hv_cl, hz_not, hzv.symm, fun x _ hx_not ↦ ?_⟩
        by_contra hxz
        exact hx_not (hsub_cl ⟨trivial, hxz⟩)
      rw [G.zeroForcingStep_zeroForcingClosure] at hstep_z
      exact hz_not hstep_z
    rw [isZeroForcingSet_iff]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hxz : x = z
    · exact hxz ▸ hz_cl
    · exact hsub_cl ⟨trivial, hxz⟩
  have hcard_lt : (W \ {z}).ncard < W.ncard :=
    Set.ncard_sdiff_singleton_lt_of_mem hzW (Set.toFinite W)
  exact not_lt_of_ge (hW_min.2 (W \ {z}) hfinal_zf) hcard_lt

private lemma isZeroForcingSet_swap_at_first_adj {G : SimpleGraph V} {W : Set V}
    {L' : List (V × V)} (hchr' : IsChronologicalForcingList G W L') {v : V} (hvW : v ∈ W)
    (hv_not_fst' : v ∉ L'.map Prod.fst) {k₀ : ℕ} (hk₀ : k₀ < L'.length)
    (hadj_k₀ : G.Adj (L'[k₀]).1 v)
    (hmin_k₀ : ∀ (m : ℕ) (hm : m < k₀), ¬ G.Adj (L'[m]'(lt_trans hm hk₀)).1 v)
    (hw_ne_v : (L'[k₀]).2 ≠ v) :
    G.IsZeroForcingSet ((W \ {v}) ∪ {(L'[k₀]).2}) := by
  set u : V := (L'[k₀]).1
  set w : V := (L'[k₀]).2
  have hstep_k₀ := hchr'.1 ⟨k₀, hk₀⟩
  simp only [Fin.getElem_fin] at hstep_k₀
  set Z' : Set V := (W \ {v}) ∪ {w}
  set L'' : List (V × V) := L'.set k₀ (u, v)
  have hlen'' : L''.length = L'.length := List.length_set
  have hv_not_snd' : v ∉ L'.map Prod.snd :=
    Set.disjoint_left.mp hchr'.1.disjoint_targets hvW
  have hseq'' : G.IsForcingSeq Z' L'' := by
    intro ⟨i, hi⟩
    have hi' : i < L'.length := hlen'' ▸ hi
    rcases lt_trichotomy i k₀ with hlt | rfl | hgt
    · have htake_eq : L''.take i = L'.take i := by
        rw [List.ext_getElem_iff]
        refine ⟨by simp [hlen'', hi'.le], fun m hm1 _ ↦ ?_⟩
        have hm_lt_i : m < i := by
          simp only [List.length_take, hlen'', inf_of_le_left hi'.le] at hm1; exact hm1
        simp only [List.getElem_take, L'']
        exact List.getElem_set_ne (Nat.ne_of_gt (lt_trans hm_lt_i hlt)) _
      have hpre_eq : forcingPrefix Z' L'' i = ((forcingPrefix W L' i) \ {v}) ∪ {w} := by
        ext x
        simp only [forcingPrefix_def, htake_eq, Z', Set.mem_union, Set.mem_sdiff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ((⟨hxW, hxv⟩ | rfl) | htake)
          · exact Or.inl ⟨Or.inl hxW, hxv⟩
          · exact Or.inr rfl
          · refine Or.inl ⟨Or.inr htake, fun hxv ↦ hv_not_snd' ?_⟩
            subst hxv
            obtain ⟨q, hq_t, hq_e⟩ := List.mem_map.mp htake
            exact List.mem_map.mpr ⟨q, List.mem_of_mem_take hq_t, hq_e⟩
        · rintro (⟨(hxW | htake), hxv⟩ | rfl)
          exacts [Or.inl (Or.inl ⟨hxW, hxv⟩), Or.inr htake, Or.inl (Or.inr rfl)]
      have hpair_i : L''[i] = L'[i] := List.getElem_set_ne (Nat.ne_of_gt hlt) hi
      have hi_step := hchr'.1 ⟨i, hi'⟩
      simp only [Fin.getElem_fin] at hi_step ⊢
      have hai_ne_v : (L'[i]).1 ≠ v := fun heq ↦
        hv_not_fst' (List.mem_map.mpr ⟨L'[i], List.getElem_mem hi', heq⟩)
      have hbi_ne_w : (L'[i]).2 ≠ w := by
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hchr'.1.nodup_map_snd
        have hik : i = k₀ := Fin.val_eq_of_eq <| hinj
          (a₁ := ⟨i, by simp [hi']⟩) (a₂ := ⟨k₀, by simp [hk₀]⟩) (by simp [w, heq])
        omega
      have hbi_ne_v : (L'[i]).2 ≠ v := fun heq ↦
        hv_not_snd' (List.mem_map.mpr ⟨L'[i], List.getElem_mem hi', heq⟩)
      rw [hpair_i, hpre_eq]
      refine ⟨Or.inl ⟨hi_step.1, hai_ne_v⟩, ?_, hi_step.2.2.1, fun x hadj_x hx_not ↦ ?_⟩
      · rintro (⟨h_in, _⟩ | h_eq_w); exacts [hi_step.2.1 h_in, hbi_ne_w h_eq_w]
      · have hx_ne_v : x ≠ v := fun h ↦ hmin_k₀ i hlt (h ▸ hadj_x)
        exact hi_step.2.2.2 x hadj_x fun hx_in ↦ hx_not (Or.inl ⟨hx_in, hx_ne_v⟩)
    · have htake_eq : L''.take i = L'.take i := by
        rw [List.ext_getElem_iff]
        refine ⟨by simp [hlen'', hk₀.le], fun m hm1 _ ↦ ?_⟩
        have hm_lt : m < i := by
          simp only [List.length_take, hlen'', inf_of_le_left hk₀.le] at hm1; exact hm1
        simp only [List.getElem_take, L'']
        exact List.getElem_set_ne (Nat.ne_of_gt hm_lt) _
      have hpre_eq : forcingPrefix Z' L'' i = ((forcingPrefix W L' i) \ {v}) ∪ {w} := by
        ext x
        simp only [forcingPrefix_def, htake_eq, Z', Set.mem_union, Set.mem_sdiff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ((⟨hxW, hxv⟩ | rfl) | htake)
          · exact Or.inl ⟨Or.inl hxW, hxv⟩
          · exact Or.inr rfl
          · refine Or.inl ⟨Or.inr htake, fun hxv ↦ hv_not_snd' ?_⟩
            subst hxv
            obtain ⟨q, hq_t, hq_e⟩ := List.mem_map.mp htake
            exact List.mem_map.mpr ⟨q, List.mem_of_mem_take hq_t, hq_e⟩
        · rintro (⟨(hxW | htake), hxv⟩ | rfl)
          exacts [Or.inl (Or.inl ⟨hxW, hxv⟩), Or.inr htake, Or.inl (Or.inr rfl)]
      have hpair_k : L''[i] = (u, v) := by simp [L'']
      have hu_ne_v : u ≠ v := G.ne_of_adj hadj_k₀
      simp only [Fin.getElem_fin]
      rw [hpair_k, hpre_eq]
      refine ⟨Or.inl ⟨hstep_k₀.1, hu_ne_v⟩, ?_, hadj_k₀, fun x hadj_ux hx_not ↦ ?_⟩
      · rintro (⟨_, hvv⟩ | hvw)
        · exact hvv rfl
        · exact hw_ne_v hvw.symm
      · by_contra hxv
        have hxw : x ≠ w := fun h ↦ hx_not (Or.inr h)
        exact hxw (hstep_k₀.2.2.2 x hadj_ux fun hx_in ↦ hx_not (Or.inl ⟨hx_in, hxv⟩))
    · have hpre_same : forcingPrefix Z' L'' i = forcingPrefix W L' i := by
        ext x
        simp only [forcingPrefix_def, Z', Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, List.mem_map, List.mem_take_iff_getElem]
        constructor
        · rintro ((⟨hxW, _⟩ | rfl) | ⟨q, ⟨m, hm, hqm⟩, rfl⟩)
          · exact Or.inl hxW
          · refine Or.inr ⟨L'[k₀], ⟨k₀, lt_min hgt hk₀, rfl⟩, rfl⟩
          · have hm_lt_i : m < i := lt_min_iff.mp hm |>.1
            have hm_lt_len : m < L'.length := hlen'' ▸ (lt_min_iff.mp hm |>.2)
            by_cases hmk : m = k₀
            · subst hmk
              have hq_uv : q = (u, v) := by simpa [L''] using hqm.symm
              rw [hq_uv]; exact Or.inl hvW
            · have hq_eq : q = L'[m] := by
                simpa [L'', List.getElem_set_ne (Ne.symm hmk)] using hqm.symm
              rw [hq_eq]
              exact Or.inr ⟨L'[m], ⟨m, lt_min hm_lt_i hm_lt_len, rfl⟩, rfl⟩
        · rintro (hxW | ⟨q, ⟨m, hm, hqm⟩, rfl⟩)
          · by_cases hxv : x = v
            · subst hxv
              exact Or.inr ⟨(u, x), ⟨k₀, lt_min hgt (hlen'' ▸ hk₀), by simp [L'']⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨hxW, hxv⟩)
          · have hm_lt_i : m < i := lt_min_iff.mp hm |>.1
            have hm_lt_len : m < L'.length := lt_min_iff.mp hm |>.2
            by_cases hmk : m = k₀
            · subst hmk
              have hq_eq : q = L'[m] := hqm.symm
              rw [hq_eq]; exact Or.inl (Or.inr rfl)
            · refine Or.inr ⟨q, ⟨m, lt_min hm_lt_i (hlen'' ▸ hm_lt_len), ?_⟩, rfl⟩
              simpa [L'', List.getElem_set_ne (Ne.symm hmk)] using hqm
      have hpair_i : L''[i] = L'[i] := List.getElem_set_ne (Nat.ne_of_lt hgt) hi
      have hi_step := hchr'.1 ⟨i, hi'⟩
      simp only [Fin.getElem_fin] at hi_step ⊢
      rw [hpair_i, hpre_same]
      exact hi_step
  have huniv'' : Z' ∪ {x | x ∈ L''.map Prod.snd} = Set.univ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases Set.ext_iff.mp hchr'.2 x |>.mpr trivial with hxW | hxsnd
    · by_cases hxv : x = v
      · subst hxv
        exact Or.inr (List.mem_map.mpr ⟨(u, x),
          List.mem_iff_getElem.mpr ⟨k₀, hlen'' ▸ hk₀, by simp [L'']⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨hxW, hxv⟩)
    · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hxsnd
      simp only [List.length_map] at hm
      simp only [List.getElem_map] at hget
      by_cases hmk : m = k₀
      · subst hmk; subst hget; exact Or.inl (Or.inr rfl)
      · exact Or.inr (List.mem_map.mpr ⟨L'[m], List.mem_iff_getElem.mpr
          ⟨m, hlen'' ▸ hm, by simp [L'', List.getElem_set_ne (Ne.symm hmk)]⟩, hget⟩)
  have hZ'_zf : G.IsZeroForcingSet Z' := isZeroForcingSet_of_isForcingSeq hseq'' huniv''
  exact hZ'_zf

/-- **Empty intersection of minimum zero forcing sets**: in any connected finite graph of order
greater than one, no vertex belongs to every minimum zero forcing set. -/
theorem Connected.iInter_isMinimumZeroForcingSet_eq_empty [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    (⋂ (Z : Set V) (_ : G.IsMinimumZeroForcingSet Z), Z) = ∅ := by
  classical
  ext v
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hall
  obtain ⟨Z₀, hZ₀⟩ := G.exists_isMinimumZeroForcingSet
  have hvZ₀ : v ∈ Z₀ := hall Z₀ hZ₀
  obtain ⟨L₀, hchr₀, _⟩ := exists_isChronologicalForcingList hZ₀.1
  set W : Set V := zeroForcingReversal Z₀ L₀
  have hW_min : G.IsMinimumZeroForcingSet W :=
    hchr₀.isMinimumZeroForcingSet_zeroForcingReversal hZ₀
  have hvW : v ∈ W := hall W hW_min
  set L' : List (V × V) := L₀.reverse.map Prod.swap
  have hchr' : IsChronologicalForcingList G W L' := hchr₀.isChronologicalForcingList_reverse_swap
  have hv_not_fst' : v ∉ L'.map Prod.fst := by
    have hdisj := hchr₀.1.disjoint_targets
    intro hm
    have hv_snd₀ : v ∈ L₀.map Prod.snd := by simpa [L'] using hm
    exact Set.disjoint_left.mp hdisj hvZ₀ hv_snd₀
  obtain ⟨u₀, hu₀_not_Z₀, hv_adj_u₀⟩ :=
    Connected.exists_adj_notMem_of_isMinimumZeroForcingSet hconn hZ₀ hvZ₀
  have hex_adj : ∃ k : Fin L'.length, G.Adj (L'[k.1]).1 v := by
    have hu₀_all : u₀ ∈ Z₀ ∪ {x | x ∈ L₀.map Prod.snd} := hchr₀.2 ▸ trivial
    have hu₀_snd₀ : u₀ ∈ L₀.map Prod.snd := hu₀_all.resolve_left hu₀_not_Z₀
    have hu₀_fst' : u₀ ∈ L'.map Prod.fst := by simpa [L'] using hu₀_snd₀
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hu₀_fst'
    simp only [List.length_map] at hk
    simp only [List.getElem_map] at hget
    exact ⟨⟨k, hk⟩, hget ▸ hv_adj_u₀.symm⟩
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < L'.length, G.Adj (L'[k]).1 v
  obtain ⟨i₀, hi₀⟩ := hex_adj
  have hexP : ∃ k, P k := ⟨i₀.1, i₀.2, hi₀⟩
  set k₀ : ℕ := Nat.find hexP
  obtain ⟨hk₀, hadj_k₀⟩ := Nat.find_spec hexP
  have hmin_k₀ : ∀ (m : ℕ) (hm : m < k₀), ¬ G.Adj (L'[m]'(lt_trans hm hk₀)).1 v := by
    intro m hm hadj_m
    exact Nat.find_min hexP hm ⟨lt_trans hm hk₀, hadj_m⟩
  set u : V := (L'[k₀]).1
  set w : V := (L'[k₀]).2
  have hstep_k₀ := hchr'.1 ⟨k₀, hk₀⟩
  have hw_not_W : w ∉ W := fun hwW ↦
    hstep_k₀.2.1 (forcingPrefix_mono W L' (Nat.zero_le k₀) (by simpa using hwW))
  have hw_ne_v : w ≠ v := fun h ↦ hw_not_W (h ▸ hvW)
  set Z' : Set V := (W \ {v}) ∪ {w}
  have hZ'_zf : G.IsZeroForcingSet Z' :=
    isZeroForcingSet_swap_at_first_adj hchr' hvW hv_not_fst' hk₀ hadj_k₀ hmin_k₀ hw_ne_v
  have hZ'_card : Z'.ncard = W.ncard := by
    have hdisj_Z' : Disjoint (W \ {v}) {w} :=
      Set.disjoint_singleton_right.mpr fun hm ↦ hw_not_W hm.1
    rw [Set.ncard_union_eq hdisj_Z' (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
    have hsub1 : (W \ {v}).ncard + 1 = W.ncard := by
      have hd : Disjoint (W \ {v}) {v} := disjoint_sdiff_self_left
      have hu := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
      rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hvW), Set.ncard_singleton] at hu
      exact hu.symm
    exact hsub1
  have hZ'_min : G.IsMinimumZeroForcingSet Z' := by
    rw [isMinimumZeroForcingSet_iff_ncard_eq] at hW_min ⊢
    exact ⟨hZ'_zf, hZ'_card.trans hW_min.2⟩
  have hvZ' : v ∈ Z' := hall Z' hZ'_min
  rcases hvZ' with ⟨_, hvv⟩ | hvw
  · exact hvv rfl
  · exact hw_ne_v hvw.symm

end ConnectedMinimumZFS

/-- Concrete nontrivial witness on `K₂ = (⊤ : SimpleGraph (Fin 2))`: `(⊤ : SimpleGraph (Fin 2))` is
connected with empty intersection across its minimum zero forcing sets. -/
theorem iInter_isMinimumZeroForcingSet_top_two :
    (⋂ (Z : Set (Fin 2)) (_ : (⊤ : SimpleGraph (Fin 2)).IsMinimumZeroForcingSet Z), Z) = ∅ := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ Reachable.refl u else Adj.reachable h⟩
  exact Connected.iInter_isMinimumZeroForcingSet_eq_empty hconn

end PaperLib.SimpleGraph
