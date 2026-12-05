module

public import PaperLib.Probability.AncestralGraph.Basic
public import PaperLib.Probability.AncestralGraph.Defs

import PaperLib.Probability.AncestralGraph.OrderedStability

/-!
# Minimal Collider Paths, Discriminating Paths, and Necessary Equivalence Invariants

Combinatorial invariants of Markov equivalence (`MarkovEquiv`) for maximal directed ancestral
graphs:
- necessity of shared undirected skeletons (`IsAncestral.skeleton_eq_of_markovEquiv`),
  unshielded colliders (`IsAncestral.isUnshieldedCollider_iff_of_markovEquiv`), and collider status
  along common discriminating paths
  (`IsAncestral.discriminatingPath_isCollider_iff_of_markovEquiv`);
- equivalence between Zhao–Zheng–Liu minimal-collider-path agreement (`HasMinimalColliderSupport`)
  and Spirtes–Richardson unshielded-collider plus discriminating-path agreement
  (`IsAncestral.minimalColliderSupport_iff_discriminatingPath`);
- concrete 4-vertex maximal ancestral graph witness (`discriminatingColliderMAG`,
  `discriminatingNonColliderMAG`, `discriminatingPath_fourVertex_witness`) sharing skeletons and
  unshielded colliders while separated by a common discriminating path.

Proofs rely only on standard Lean axioms.

## Main declarations

- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.skeleton_eq_of_markovEquiv`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isUnshieldedCollider_iff_of_markovEquiv`,
  `DirectedMixedGraph.IsAncestral.discriminatingPath_isCollider_iff_of_markovEquiv`
- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.minimalColliderSupport_iff_discriminatingPath`
- `ProbabilityTheory.DirectedMixedGraph.discriminatingColliderMAG`,
  `ProbabilityTheory.DirectedMixedGraph.discriminatingNonColliderMAG`,
  `ProbabilityTheory.DirectedMixedGraph.discriminatingPath_fourVertex_witness`
-/

public section

open Function Relation

namespace ProbabilityTheory

namespace DirectedMixedGraph

/-! ### 1. Walk Transport and Necessity of Graphical Invariants under Markov Equivalence -/

section Necessity

variable {V : Type*}

@[reducible]
private def skelHom {G H : DirectedMixedGraph V} (hsk : G.skeleton = H.skeleton) :
    G.skeleton →g H.skeleton where
  toFun := id
  map_rel' hadj := hsk ▸ hadj

private lemma map_skelHom_support {G H : DirectedMixedGraph V} (hsk : G.skeleton = H.skeleton)
    {u v : V} (w : G.skeleton.Walk u v) : (w.map (skelHom hsk)).support = w.support := by
  simp [skelHom]

private lemma map_skelHom_getVert {G H : DirectedMixedGraph V} (hsk : G.skeleton = H.skeleton)
    {u v : V} (w : G.skeleton.Walk u v) (s : ℕ) :
    (w.map (skelHom hsk)).getVert s = w.getVert s := by
  rw [SimpleGraph.Walk.getVert_map]; rfl

private lemma map_skelHom_isPath {G H : DirectedMixedGraph V} (hsk : G.skeleton = H.skeleton)
    {u v : V} {w : G.skeleton.Walk u v} : (w.map (skelHom hsk)).IsPath ↔ w.IsPath := by
  simp only [SimpleGraph.Walk.isPath_def, map_skelHom_support]

private lemma map_skelHom_interiorVerts {G H : DirectedMixedGraph V}
    (hsk : G.skeleton = H.skeleton) {u v : V} (w : G.skeleton.Walk u v) :
    interiorVerts (w.map (skelHom hsk)) = interiorVerts w := by
  ext x; simp only [mem_interiorVerts_iff, SimpleGraph.Walk.length_map, map_skelHom_getVert]

private lemma walk_length_eq_of_support_eq {S₁ S₂ : SimpleGraph V} {u v : V}
    {p₁ : S₁.Walk u v} {p₂ : S₂.Walk u v} (hsup : p₁.support = p₂.support) :
    p₁.length = p₂.length := by
  have h0 := congrArg List.length hsup; have h1 := p₁.length_support; have h2 := p₂.length_support
  omega

private lemma walk_getVert_eq_of_support_eq {S₁ S₂ : SimpleGraph V} {u v : V}
    {p₁ : S₁.Walk u v} {p₂ : S₂.Walk u v} (hsup : p₁.support = p₂.support) (s : ℕ) :
    p₁.getVert s = p₂.getVert s := by
  have hlen := walk_length_eq_of_support_eq hsup
  by_cases hs : s ≤ p₁.length
  · have hs1 : s < p₁.support.length := by have := p₁.length_support; omega
    have hs2 : s < p₂.support.length := hsup ▸ hs1
    rw [← p₁.support_getElem_eq_getVert hs1, ← p₂.support_getElem_eq_getVert hs2]
    have hopt := congrArg (fun L : List V ↦ L[s]?) hsup
    rwa [List.getElem?_eq_getElem hs1, List.getElem?_eq_getElem hs2, Option.some.injEq] at hopt
  · rw [SimpleGraph.Walk.getVert_of_length_le _ (by omega),
      SimpleGraph.Walk.getVert_of_length_le _ (by omega)]

private lemma path_getVert_ne {S : SimpleGraph V} {u v : V} {p : S.Walk u v} (hp : p.IsPath)
    {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length) (hne : a ≠ b) :
    p.getVert a ≠ p.getVert b := fun heq ↦
  hne (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; exact ha)
    (by rw [Set.mem_ofPred_eq]; exact hb) heq)

/-- Markov-equivalent maximal directed ancestral graphs share the same undirected skeleton. -/
theorem IsAncestral.skeleton_eq_of_markovEquiv {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hMG : G.IsMaximal) (hH : H.IsAncestral) (hMH : H.IsMaximal)
    (hme : G.MarkovEquiv H) : G.skeleton = H.skeleton := by
  have heq : G.MSeparated = H.MSeparated :=
    funext fun A ↦ funext fun B ↦ funext fun C ↦ propext (markovEquiv_iff.mp hme A B C)
  rw [← hG.indepSkeleton_mSeparated_of_isMaximal hMG,
    ← hH.indepSkeleton_mSeparated_of_isMaximal hMH, heq]

private lemma isUnshieldedCollider_imp_of_markovEquiv {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hMG : G.IsMaximal) (hH : H.IsAncestral) (hMH : H.IsMaximal)
    (hme : G.MarkovEquiv H) {i k j : V} (huc : G.IsUnshieldedCollider i k j) :
    H.IsUnshieldedCollider i k j := by
  have hsk := hG.skeleton_eq_of_markovEquiv hMG hH hMH hme
  obtain ⟨⟨hij, hadj_ik, hadj_kj, hnadj⟩, ⟨hh_ik, hh_jk, -⟩⟩ := isUnshieldedCollider_iff.mp huc
  have hadj_ikH : H.skeleton.Adj i k := hsk ▸ hadj_ik
  have hadj_kjH : H.skeleton.Adj k j := hsk ▸ hadj_kj
  let C := G.ancestorsPair i j
  have hsepH : H.MSeparated {i} {j} C :=
    (markovEquiv_iff.mp hme {i} {j} C).mp
      (hG.isMaximal_iff_mSeparated_ancestorsPair.mp hMG hij hnadj)
  have hkC : k ∉ C := by
    rw [mem_ancestorsPair_iff]; push Not
    exact fun hanc _ ↦ (hanc.elim (hG.not_mem_ancestors_of_hasHead hh_ik)
      (hG.not_mem_ancestors_of_hasHead hh_jk)).elim
  let w : H.skeleton.Walk i j := .cons hadj_ikH (.cons hadj_kjH .nil)
  have hw_path : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]; simp [w, hadj_ikH.ne, hadj_kjH.ne, hij]
  have hhH : H.HasHead i k ∧ H.HasHead j k := by
    by_contra hnot
    refine mSeparated_iff.mp hsepH rfl rfl w hw_path
      (isConnectingWalk_iff.mpr ⟨by simp [C], by simp [C], fun s hs ↦ ?_⟩)
    change s + 1 < 2 at hs; obtain rfl : s = 0 := by omega
    exact ⟨fun hc ↦ (hnot (by simpa [w] using hc)).elim, fun _ ↦ by simpa [w] using hkC⟩
  exact isUnshieldedCollider_iff.mpr ⟨isVConfig_iff.mpr ⟨hij, hadj_ikH, hadj_kjH, hsk ▸ hnadj⟩,
    isCollider_iff.mpr ⟨hhH.1, hhH.2, hij⟩⟩

/-- Markov-equivalent maximal directed ancestral graphs have the same unshielded colliders. -/
theorem IsAncestral.isUnshieldedCollider_iff_of_markovEquiv {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hMG : G.IsMaximal) (hH : H.IsAncestral) (hMH : H.IsMaximal)
    (hme : G.MarkovEquiv H) (i k j : V) :
    G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j :=
  ⟨isUnshieldedCollider_imp_of_markovEquiv hG hMG hH hMH hme,
    isUnshieldedCollider_imp_of_markovEquiv hH hMH hG hMG hme.symm⟩

private lemma discriminatingPath_isCollider_imp_of_markovEquiv {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hMG : G.IsMaximal) (hme : G.MarkovEquiv H)
    {i j : V} {p : G.skeleton.Walk i j} {pH : H.skeleton.Walk i j}
    (hsup : p.support = pH.support) {k : V}
    (hpG : G.IsDiscriminatingPath p k) (hpH : H.IsDiscriminatingPath pH k)
    (hcol : G.IsCollider (p.getVert (p.length - 2)) k j) :
    H.IsCollider (pH.getVert (pH.length - 2)) k j := by
  obtain ⟨hp_path, hp_len, hnadj, hk_eq, hdiscG⟩ := isDiscriminatingPath_iff.mp hpG
  obtain ⟨hpH_path, hpH_len, -, hkH_eq, hdiscH⟩ := isDiscriminatingPath_iff.mp hpH
  obtain ⟨hh1G, hh2G, hvr_ne_j⟩ := isCollider_iff.mp hcol
  have hlen_eq : p.length = pH.length := walk_length_eq_of_support_eq hsup
  have hvr_eq : p.getVert (p.length - 2) = pH.getVert (pH.length - 2) :=
    hlen_eq ▸ walk_getVert_eq_of_support_eq hsup (p.length - 2)
  have hij : i ≠ j := by
    have := path_getVert_ne hp_path (Nat.zero_le _) le_rfl (by omega : 0 ≠ p.length)
    simpa using this
  let C := G.ancestorsPair i j
  have hsepH : H.MSeparated {i} {j} C :=
    (markovEquiv_iff.mp hme {i} {j} C).mp
      (hG.isMaximal_iff_mSeparated_ancestorsPair.mp hMG hij hnadj)
  have hk_not_anc_j : k ∉ G.ancestors j := hG.not_mem_ancestors_of_hasHead hh2G
  have hk_not_anc_i : k ∉ G.ancestors i := fun hk_anc_i ↦ by
    refine hG.isMaximal_iff_no_inducingPath.mp hMG hij hnadj ⟨p, ?_⟩
    rw [isInducingPath_iff]; refine ⟨hp_path, by omega, fun s hs ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs) with hs_lt | hs_eq
    · obtain ⟨hc_s, harr_s⟩ := hdiscG (s + 1) (Nat.succ_pos s) (by omega)
      have hc' := isCollider_iff.mp hc_s
      exact ⟨by simpa using hc'.1, hc'.2.1, .inr (mem_ancestors_iff.mpr (.single harr_s))⟩
    · have hs1 : s + 1 = p.length - 1 := by omega
      have hs0 : s = p.length - 2 := by omega
      have hs2 : s + 2 = p.length := by omega
      rw [hs1, hk_eq, hs2, SimpleGraph.Walk.getVert_length, hs0]
      exact ⟨hh1G, hh2G, .inl hk_anc_i⟩
  have hkC : k ∉ C := by
    rw [mem_ancestorsPair_iff]; push Not
    exact fun hanc _ ↦ (hanc.elim hk_not_anc_i hk_not_anc_j).elim
  by_contra hnot_colH
  have hnot_headsH : ¬ (H.HasHead (pH.getVert (pH.length - 2)) k ∧ H.HasHead j k) :=
    fun hh ↦ hnot_colH (isCollider_iff.mpr ⟨hh.1, hh.2, hvr_eq ▸ hvr_ne_j⟩)
  refine mSeparated_iff.mp hsepH rfl rfl pH hpH_path
    (isConnectingWalk_iff.mpr ⟨by simp [C], by simp [C], fun s hs ↦ ?_⟩)
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs) with hs_lt | hs_eq
  · have hsG : s + 2 < p.length := by omega
    have harr : G.arrow (p.getVert (s + 1)) j := (hdiscG (s + 1) (Nat.succ_pos s) hsG).2
    have hne_i : p.getVert (s + 1) ≠ i := fun h ↦
      path_getVert_ne hp_path (by omega) (Nat.zero_le _) (Nat.succ_ne_zero s)
        (h.trans p.getVert_zero.symm)
    have hne_j : p.getVert (s + 1) ≠ j := G.ne_of_arrow harr
    have hmemC : pH.getVert (s + 1) ∈ C := by
      rw [← walk_getVert_eq_of_support_eq hsup (s + 1), mem_ancestorsPair_iff]
      exact ⟨.inr (mem_ancestors_iff.mpr (.single harr)), hne_i, hne_j⟩
    have hcolH := isCollider_iff.mp (hdiscH (s + 1) (Nat.succ_pos s) (by omega)).1
    have hhH : H.HasHead (pH.getVert s) (pH.getVert (s + 1)) ∧
        H.HasHead (pH.getVert (s + 2)) (pH.getVert (s + 1)) := ⟨by simpa using hcolH.1, hcolH.2.1⟩
    exact ⟨fun _ ↦ H.subset_ancestralHull C hmemC, fun hnc ↦ (hnc hhH).elim⟩
  · have hs0 : s = pH.length - 2 := by omega
    have hs1 : s + 1 = pH.length - 1 := by omega
    have hs2 : s + 2 = pH.length := by omega
    rw [hs1, hkH_eq, hs2, SimpleGraph.Walk.getVert_length, hs0]
    exact ⟨fun hh ↦ (hnot_headsH hh).elim, fun _ ↦ hkC⟩

/-- Along any common discriminating path for `k` in Markov-equivalent maximal directed ancestral
graphs `G` and `H`, `k` is a collider in `G` if and only if `k` is a collider in `H`. -/
theorem IsAncestral.discriminatingPath_isCollider_iff_of_markovEquiv
    {G H : DirectedMixedGraph V} (hG : G.IsAncestral) (hMG : G.IsMaximal)
    (hH : H.IsAncestral) (hMH : H.IsMaximal) (hme : G.MarkovEquiv H)
    {i j : V} {p : G.skeleton.Walk i j} {pH : H.skeleton.Walk i j}
    (hsup : p.support = pH.support) {k : V}
    (hpG : G.IsDiscriminatingPath p k) (hpH : H.IsDiscriminatingPath pH k) :
    G.IsCollider (p.getVert (p.length - 2)) k j ↔
      H.IsCollider (pH.getVert (pH.length - 2)) k j :=
  ⟨discriminatingPath_isCollider_imp_of_markovEquiv hG hMG hme hsup hpG hpH,
    discriminatingPath_isCollider_imp_of_markovEquiv hH hMH hme.symm hsup.symm hpH hpG⟩

end Necessity

/-! ### 2. Equivalence of Minimal Collider Paths and Discriminating Paths -/

section MinimalVsDiscriminating

variable {V : Type*}

private lemma finite_interiorVerts {G : DirectedMixedGraph V} {i j : V}
    (p : G.skeleton.Walk i j) : (interiorVerts p).Finite := by
  refine ((Set.finite_univ : (Set.univ : Set (Fin p.length)).Finite).image
    fun r : Fin p.length ↦ p.getVert (r.1 + 1)).subset ?_
  intro v hv
  obtain ⟨k, hk, rfl⟩ := mem_interiorVerts_iff.mp hv
  exact ⟨⟨k, by omega⟩, trivial, rfl⟩

private lemma ncard_interiorVerts_of_isPath {G : DirectedMixedGraph V} {i j : V}
    {p : G.skeleton.Walk i j} (hp : p.IsPath) (hlen : 1 ≤ p.length) :
    (interiorVerts p).ncard = p.length - 1 := by
  let f : Fin (p.length - 1) → V := fun r ↦ p.getVert (r.1 + 1)
  have hf_inj : Injective f := fun a b hab ↦ Fin.ext <| by
    by_contra hne
    exact path_getVert_ne hp (by omega) (by omega) (by omega) hab
  have heq : interiorVerts p = Set.range f := by
    ext v; simp only [mem_interiorVerts_iff, Set.mem_range, f]
    exact ⟨fun ⟨k, hk, hkv⟩ ↦ ⟨⟨k, by omega⟩, hkv⟩, fun ⟨⟨k, hk⟩, hkv⟩ ↦ ⟨k, by omega, hkv⟩⟩
  rw [heq, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

private lemma exists_minimalColliderPath_subset {G : DirectedMixedGraph V} {i j : V}
    (hnadj : ¬ G.skeleton.Adj i j) {p : G.skeleton.Walk i j} (hp : G.IsColliderPath p) :
    ∃ q : G.skeleton.Walk i j, G.IsMinimalColliderPath q ∧ interiorVerts q ⊆ interiorVerts p := by
  classical
  have hex : ∃ n : ℕ, ∃ q : G.skeleton.Walk i j,
      G.IsColliderPath q ∧ interiorVerts q ⊆ interiorVerts p ∧ (interiorVerts q).ncard = n :=
    ⟨(interiorVerts p).ncard, p, hp, Set.Subset.rfl, rfl⟩
  obtain ⟨q, hq_col, hq_sub, hq_card⟩ := Nat.find_spec hex
  refine ⟨q, isMinimalColliderPath_iff.mpr ⟨hnadj, hq_col, ?_⟩, hq_sub⟩
  rintro ⟨q', hq'_col, hssub⟩
  exact Nat.find_min hex (hq_card ▸ Set.ncard_lt_ncard hssub (finite_interiorVerts q))
    ⟨q', hq'_col, hssub.1.trans hq_sub, rfl⟩

private lemma exists_lt_getVert_eq_of_not_isPath {S : SimpleGraph V} {a b : V} {w : S.Walk a b}
    (hnot : ¬ w.IsPath) : ∃ x y : ℕ, x < y ∧ y ≤ w.length ∧ w.getVert x = w.getVert y := by
  by_contra hno; push Not at hno; rw [SimpleGraph.Walk.isPath_def] at hnot
  refine hnot (List.nodup_iff_injective_get.mpr fun ⟨x, hx⟩ ⟨y, hy⟩ heq ↦ ?_)
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hx' : x ≤ w.length := by have := w.length_support; omega
  have hy' : y ≤ w.length := by have := w.length_support; omega
  rcases lt_trichotomy x y with hlt | rfl | hgt
  exacts [(hno x y hlt hy' heq).elim, rfl, (hno y x hgt hx' heq.symm).elim]

private lemma exists_isColliderPath_subset_of_isColliderWalk {G : DirectedMixedGraph V} {u v : V}
    (hne : u ≠ v) {w : G.skeleton.Walk u v} (hw : G.IsColliderWalk w) :
    ∃ p : G.skeleton.Walk u v, G.IsColliderPath p ∧ interiorVerts p ⊆ interiorVerts w := by
  suffices ∀ n : ℕ, ∀ (w : G.skeleton.Walk u v), w.length = n → G.IsColliderWalk w →
      ∃ p : G.skeleton.Walk u v, G.IsColliderPath p ∧ interiorVerts p ⊆ interiorVerts w from
    this w.length w rfl hw
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    by_cases hpath : w.IsPath
    · exact ⟨w, isColliderPath_iff.mpr ⟨hpath, hw⟩, Set.Subset.rfl⟩
    obtain ⟨a, b, hab, hble, heq⟩ := exists_lt_getVert_eq_of_not_isPath hpath
    let qR : G.skeleton.Walk (w.getVert a) v := (w.drop b).copy heq.symm rfl
    let w' : G.skeleton.Walk u v := (w.take a).append qR
    have htake_len : (w.take a).length = a := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega : a ≤ w.length)]
    have hw'_len_eq : w'.length = a + (w.length - b) := by
      simp [w', qR, htake_len]
    have hw'_len : w'.length < n := by omega
    have hw'_pos : 1 ≤ w'.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (w'.eq_of_length_eq_zero h0)
    have hgetL : ∀ m ≤ a, w'.getVert m = w.getVert m := fun m hm ↦ by
      simp only [w', SimpleGraph.Walk.getVert_append', htake_len, hm, ↓reduceIte,
        SimpleGraph.Walk.take_getVert, Nat.min_eq_right hm]
    have hgetR : ∀ m, a ≤ m → w'.getVert m = w.getVert (b + (m - a)) := fun m hm ↦ by
      simp only [w', SimpleGraph.Walk.getVert_append, htake_len, not_lt_of_ge hm, ↓reduceIte, qR,
        SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
    have hw'_col : G.IsColliderWalk w' := by
      refine isColliderWalk_iff.mpr ⟨hw'_pos, fun k hk ↦ ?_⟩
      have hcol := (isColliderWalk_iff.mp hw).2
      rcases lt_trichotomy (k + 1) a with hlt | heq_k | hgt
      · rw [hgetL k (by omega), hgetL (k + 1) (by omega), hgetL (k + 2) (by omega)]
        exact hcol k (by omega)
      · rw [show k = a - 1 by omega, hgetL (a - 1) (by omega),
          show a - 1 + 1 = a by omega, hgetL a le_rfl,
          show a - 1 + 2 = a + 1 by omega, hgetR (a + 1) (by omega), Nat.add_sub_cancel_left]
        have hl := (hcol (a - 1) (by omega)).1
        have hr := (hcol (b - 1) (by omega)).2
        rw [show a - 1 + 1 = a by omega] at hl
        rw [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega, ← heq] at hr
        exact ⟨hl, hr⟩
      · rw [hgetR k (by omega), hgetR (k + 1) (by omega), hgetR (k + 2) (by omega),
          show b + (k + 1 - a) = b + (k - a) + 1 by omega,
          show b + (k + 2 - a) = b + (k - a) + 2 by omega]
        exact hcol (b + (k - a)) (by omega)
    have hsub : interiorVerts w' ⊆ interiorVerts w := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_interiorVerts_iff.mp hx
      rcases lt_or_ge (k + 1) a with hlt | hge
      · rw [hgetL (k + 1) (by omega)]
        exact mem_interiorVerts_iff.mpr ⟨k, by omega, rfl⟩
      · rw [hgetR (k + 1) hge]
        exact mem_interiorVerts_iff.mpr ⟨b + (k + 1 - a) - 1, by omega,
          by congr 1; omega⟩
    obtain ⟨p, hp, hp_sub⟩ := ih w'.length hw'_len w' rfl hw'_col
    exact ⟨p, hp, hp_sub.trans hsub⟩

private lemma walk_endpoints_of_support_eq {S₁ S₂ : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {p₁ : S₁.Walk u₁ v₁} {p₂ : S₂.Walk u₂ v₂} (hsup : p₁.support = p₂.support) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hlen : p₁.length = p₂.length := by
    have := congrArg List.length hsup; have := p₁.length_support; have := p₂.length_support; omega
  have h0_1 : 0 < p₁.support.length := by have := p₁.length_support; omega
  have h0_2 : 0 < p₂.support.length := hsup ▸ h0_1
  have hu : u₁ = u₂ := by
    have hopt := congrArg (fun L : List V ↦ L[0]?) hsup
    rwa [List.getElem?_eq_getElem h0_1, List.getElem?_eq_getElem h0_2, Option.some.injEq,
      p₁.support_getElem_eq_getVert h0_1, p₂.support_getElem_eq_getVert h0_2,
      SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero] at hopt
  have hm_1 : p₁.length < p₁.support.length := by have := p₁.length_support; omega
  have hm_2 : p₁.length < p₂.support.length := hsup ▸ hm_1
  have hv : v₁ = v₂ := by
    have hopt := congrArg (fun L : List V ↦ L[p₁.length]?) hsup
    rwa [List.getElem?_eq_getElem hm_1, List.getElem?_eq_getElem hm_2, Option.some.injEq,
      p₁.support_getElem_eq_getVert hm_1, p₂.support_getElem_eq_getVert hm_2,
      SimpleGraph.Walk.getVert_length, hlen, SimpleGraph.Walk.getVert_length] at hopt
  exact ⟨hu, hv⟩

private lemma hasMinimalColliderSupport_three_iff {G : DirectedMixedGraph V} {i k j : V} :
    G.HasMinimalColliderSupport [i, k, j] ↔ G.IsUnshieldedCollider i k j := by
  refine ⟨fun ⟨i', j', p, hsup, hmin⟩ ↦ ?_, fun huc ↦ ?_⟩
  · have hu : p.support[0]? = ([i, k, j] : List V)[0]? := congrArg (fun L : List V ↦ L[0]?) hsup
    have h0 : 0 < p.support.length := by have := p.length_support; omega
    rw [List.getElem?_eq_getElem h0, p.support_getElem_eq_getVert h0,
      SimpleGraph.Walk.getVert_zero] at hu
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
    have hlen : p.length = 2 := by
      have h1 : p.support.length = 3 := by rw [hsup]; simp
      have h2 := p.length_support; omega
    have hv : p.support[2]? = ([i, k, j] : List V)[2]? := congrArg (fun L : List V ↦ L[2]?) hsup
    have h2 : 2 < p.support.length := by rw [hsup]; simp
    rw [List.getElem?_eq_getElem h2, p.support_getElem_eq_getVert h2] at hv
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
    have hv' : j' = j := by
      calc j' = p.getVert p.length := p.getVert_length.symm
        _ = p.getVert 2 := by rw [hlen]
        _ = j := hv
    rcases hu with rfl; rcases hv' with rfl
    obtain ⟨hnadj, hp_col, -⟩ := isMinimalColliderPath_iff.mp hmin
    obtain ⟨hp_path, hp_cw⟩ := isColliderPath_iff.mp hp_col
    have hk_eq : p.getVert 1 = k := by
      have hs1 : 1 < p.support.length := by rw [hsup]; simp
      have hopt := congrArg (fun L : List V ↦ L[1]?) hsup
      rw [List.getElem?_eq_getElem hs1, p.support_getElem_eq_getVert hs1] at hopt
      simpa using hopt
    have hij : i' ≠ j' := by
      have hnd : ([i', k, j'] : List V).Nodup := hsup ▸ hp_path.support_nodup
      simp only [List.nodup_cons, List.mem_cons] at hnd
      exact fun heq ↦ hnd.1 (.inr (.inl heq))
    have hadj_ik : G.skeleton.Adj i' k := by
      simpa [hk_eq] using p.adj_getVert_succ (i := 0) (by omega)
    have hadj_kj : G.skeleton.Adj k j' := by
      have h := p.adj_getVert_succ (i := 1) (by omega)
      rwa [hk_eq, show 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h
    have hc0 := (isColliderWalk_iff.mp hp_cw).2 0 (by omega)
    rw [SimpleGraph.Walk.getVert_zero, Nat.zero_add, Nat.zero_add, hk_eq,
      show (2 : ℕ) = p.length by omega, SimpleGraph.Walk.getVert_length] at hc0
    exact isUnshieldedCollider_iff.mpr ⟨isVConfig_iff.mpr ⟨hij, hadj_ik, hadj_kj, hnadj⟩,
      isCollider_iff.mpr ⟨hc0.1, hc0.2, hij⟩⟩
  · obtain ⟨⟨hij, hadj_ik, hadj_kj, hnadj⟩, ⟨hh_ik, hh_jk, -⟩⟩ := isUnshieldedCollider_iff.mp huc
    let p : G.skeleton.Walk i j := .cons hadj_ik (.cons hadj_kj .nil)
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [p, hadj_ik.ne, hadj_kj.ne, hij]
    have hp_col : G.IsColliderPath p := by
      refine isColliderPath_iff.mpr ⟨hp_path, isColliderWalk_iff.mpr ⟨by simp [p], fun s hs ↦ ?_⟩⟩
      change s + 1 < 2 at hs; obtain rfl : s = 0 := by omega
      exact ⟨by simpa [p] using hh_ik, by simpa [p] using hh_jk⟩
    refine hasMinimalColliderSupport_iff.mpr ⟨i, j, p, by simp [p],
      isMinimalColliderPath_iff.mpr ⟨hnadj, hp_col, ?_⟩⟩
    rintro ⟨q, hq_col, hssub⟩
    obtain ⟨hq_path, hq_cw⟩ := isColliderPath_iff.mp hq_col
    have hp_card : (interiorVerts p).ncard = 1 := by
      rw [ncard_interiorVerts_of_isPath hp_path (by simp [p])]; simp [p]
    have hlt := Set.ncard_lt_ncard hssub (finite_interiorVerts p)
    rw [hp_card, ncard_interiorVerts_of_isPath hq_path (isColliderWalk_iff.mp hq_cw).1] at hlt
    have hq1 : q.length = 1 := by have := (isColliderWalk_iff.mp hq_cw).1; omega
    have hadj_ij := q.adj_getVert_succ (i := 0) (by omega)
    rw [SimpleGraph.Walk.getVert_zero, Nat.zero_add, ← hq1, SimpleGraph.Walk.getVert_length]
      at hadj_ij
    exact hnadj hadj_ij

private lemma minimalColliderPath_map_of_support {G H : DirectedMixedGraph V}
    (hsk : G.skeleton = H.skeleton) {n : ℕ}
    (hmcs : ∀ L : List V, L.length ≤ n →
      (G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L))
    {i j : V} {p : G.skeleton.Walk i j} (hp : G.IsMinimalColliderPath p)
    (hlen : p.support.length ≤ n) :
    H.IsMinimalColliderPath (p.map (skelHom hsk)) := by
  have hH : H.HasMinimalColliderSupport p.support :=
    (hmcs p.support hlen).mp (hasMinimalColliderSupport_iff.mpr ⟨i, j, p, rfl, hp⟩)
  obtain ⟨i', j', q, hq_sup, hq_min⟩ := hasMinimalColliderSupport_iff.mp hH
  obtain ⟨rfl, rfl⟩ := walk_endpoints_of_support_eq hq_sup
  have heq : p.map (skelHom hsk) = q :=
    SimpleGraph.Walk.ext_support ((map_skelHom_support hsk p).trans hq_sup.symm)
  exact heq ▸ hq_min

private lemma discriminatingPath_imp_of_minimalColliderSupport {G H : DirectedMixedGraph V}
    (hH : H.IsAncestral) (hsk : G.skeleton = H.skeleton)
    (hmcs : ∀ L : List V, G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L)
    {i j : V} {p : G.skeleton.Walk i j} {pH : H.skeleton.Walk i j}
    (hsup : p.support = pH.support) {k : V}
    (hpG : G.IsDiscriminatingPath p k) (hpH : H.IsDiscriminatingPath pH k)
    (hcol : G.IsCollider (p.getVert (p.length - 2)) k j) :
    H.IsCollider (pH.getVert (pH.length - 2)) k j := by
  obtain ⟨hp_path, hp_len, hnadj, hk_eq, hdiscG⟩ := isDiscriminatingPath_iff.mp hpG
  obtain ⟨hpH_path, hpH_len, -, hkH_eq, hdiscH⟩ := isDiscriminatingPath_iff.mp hpH
  obtain ⟨hh1G, hh2G, hvr_ne_j⟩ := isCollider_iff.mp hcol
  have hlen_eq : p.length = pH.length := walk_length_eq_of_support_eq hsup
  have hvr_eq : p.getVert (p.length - 2) = pH.getVert (pH.length - 2) :=
    hlen_eq ▸ walk_getVert_eq_of_support_eq hsup (p.length - 2)
  have hp_col : G.IsColliderPath p := by
    refine isColliderPath_iff.mpr ⟨hp_path, isColliderWalk_iff.mpr ⟨by omega, fun s hs ↦ ?_⟩⟩
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs) with hs_lt | hs_eq
    · have hc := isCollider_iff.mp (hdiscG (s + 1) (Nat.succ_pos s) (by omega)).1
      exact ⟨by simpa using hc.1, hc.2.1⟩
    · have hs1 : s + 1 = p.length - 1 := by omega
      have hs0 : s = p.length - 2 := by omega
      have hs2 : s + 2 = p.length := by omega
      rw [hs1, hk_eq, hs2, SimpleGraph.Walk.getVert_length, hs0]
      exact ⟨hh1G, hh2G⟩
  obtain ⟨q, hq_min, hq_sub⟩ := exists_minimalColliderPath_subset hnadj hp_col
  have hqH_min : H.IsMinimalColliderPath (q.map (skelHom hsk)) :=
    minimalColliderPath_map_of_support hsk (fun L _ ↦ hmcs L) hq_min le_rfl
  obtain ⟨-, hq_col⟩ := isColliderPath_iff.mp (isMinimalColliderPath_iff.mp hq_min).2.1
  have hq_ge2 : 2 ≤ q.length := by
    have hq_pos := (isColliderWalk_iff.mp hq_col).1
    by_contra hlt
    have hq1 : q.length = 1 := by omega
    have hadj := q.adj_getVert_succ (i := 0) (by omega)
    rw [SimpleGraph.Walk.getVert_zero, Nat.zero_add, ← hq1, SimpleGraph.Walk.getVert_length] at hadj
    exact hnadj hadj
  let u := q.getVert (q.length - 1)
  have hu_int : u ∈ interiorVerts p := hq_sub <| mem_interiorVerts_iff.mpr
    ⟨q.length - 2, by omega, by dsimp [u]; congr 1; omega⟩
  have hh_ju_G : G.HasHead j u := by
    have hc := ((isColliderWalk_iff.mp hq_col).2 (q.length - 2) (by omega)).2
    rwa [show q.length - 2 + 2 = q.length by omega, SimpleGraph.Walk.getVert_length,
      show q.length - 2 + 1 = q.length - 1 by omega] at hc
  obtain ⟨r, hr_lt, hpr_eq⟩ := mem_interiorVerts_iff.mp hu_int
  have hu_eq_k : u = k := by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hr_lt) with hr2 | hr_eq
    · exfalso
      have harr := (hdiscG (r + 1) (Nat.succ_pos r) (by omega)).2
      rw [hpr_eq] at harr
      exact not_hasHead_of_arrow harr hh_ju_G
    · rw [← hpr_eq, hr_eq, hk_eq]
  have hh_jk_H : H.HasHead j k := by
    obtain ⟨-, hqH_cw⟩ := isColliderPath_iff.mp (isMinimalColliderPath_iff.mp hqH_min).2.1
    have hc := ((isColliderWalk_iff.mp hqH_cw).2 (q.length - 2)
      (by rw [SimpleGraph.Walk.length_map]; omega)).2
    rw [map_skelHom_getVert, map_skelHom_getVert,
      show q.length - 2 + 2 = q.length by omega, SimpleGraph.Walk.getVert_length,
      show q.length - 2 + 1 = q.length - 1 by omega] at hc
    exact hu_eq_k ▸ hc
  have harr_vr_j : H.arrow (pH.getVert (pH.length - 2)) j :=
    (hdiscH (pH.length - 2) (by omega) (by omega)).2
  have hadj_vr_k : H.skeleton.Adj (pH.getVert (pH.length - 2)) k := by
    have h := pH.adj_getVert_succ (i := pH.length - 2) (by omega)
    rwa [show pH.length - 2 + 1 = pH.length - 1 by omega, hkH_eq] at h
  have hh_vr_k : H.HasHead (pH.getVert (pH.length - 2)) k := by
    by_contra hnh
    have harr_k_vr := arrow_of_skeleton_adj_of_not_hasHead hadj_vr_k hnh
    exact hH.not_mem_ancestors_of_hasHead hh_jk_H
      (mem_ancestors_iff.mpr ((TransGen.single harr_k_vr).tail harr_vr_j))
  exact isCollider_iff.mpr ⟨hh_vr_k, hh_jk_H, hvr_eq ▸ hvr_ne_j⟩

private def subwalk {S : SimpleGraph V} {u v : V} (p : S.Walk u v) {a b : ℕ}
    (hab : a ≤ b) : S.Walk (p.getVert a) (p.getVert b) :=
  ((p.take b).drop a).copy (by rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hab]) rfl

private lemma subwalk_length {S : SimpleGraph V} {u v : V} (p : S.Walk u v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) : (subwalk p hab).length = b - a := by
  simp [subwalk, SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length,
    Nat.min_eq_left hb]

private lemma subwalk_getVert {S : SimpleGraph V} {u v : V} (p : S.Walk u v) {a b : ℕ}
    (hab : a ≤ b) {r : ℕ} (hr : r ≤ b - a) :
    (subwalk p hab).getVert r = p.getVert (a + r) := by
  simp [subwalk, SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.take_getVert,
    Nat.min_eq_right (by omega : a + r ≤ b)]

private lemma subwalk_isPath {S : SimpleGraph V} {u v : V} {p : S.Walk u v} (hp : p.IsPath)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) : (subwalk p hab).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
  intro ⟨x, hx⟩ ⟨y, hy⟩ heq
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hlen := subwalk_length p hab hb; have hslen := (subwalk p hab).length_support
  rw [subwalk_getVert p hab (by omega), subwalk_getVert p hab (by omega)] at heq
  exact Fin.ext <| by_contra fun hne : x ≠ y ↦
    path_getVert_ne hp (by omega) (by omega) (by omega) heq

private lemma not_chord_of_isMinimalColliderPath {G : DirectedMixedGraph V} {i j : V}
    {p : G.skeleton.Walk i j} (hp : G.IsMinimalColliderPath p) {a b : ℕ}
    (hab : a + 2 ≤ b) (hb : b ≤ p.length) (hadj : G.skeleton.Adj (p.getVert a) (p.getVert b))
    (hL : 0 < a → G.HasHead (p.getVert b) (p.getVert a))
    (hR : b < p.length → G.HasHead (p.getVert a) (p.getVert b)) : False := by
  obtain ⟨hnadj, hp_col, hno_sub⟩ := isMinimalColliderPath_iff.mp hp
  obtain ⟨hp_path, hp_cw⟩ := isColliderPath_iff.mp hp_col
  have hcol := (isColliderWalk_iff.mp hp_cw).2
  have hij : i ≠ j := fun h ↦ by
    subst h
    exact path_getVert_ne hp_path (Nat.zero_le _) le_rfl (by omega)
      (p.getVert_zero.trans p.getVert_length.symm)
  let wL := subwalk p (Nat.zero_le a); let wR := subwalk p hb
  let w : G.skeleton.Walk i j := (wL.append (.cons hadj wR)).copy p.getVert_zero p.getVert_length
  have hwL_len : wL.length = a := by simp [wL, subwalk_length _ _ (by omega : a ≤ p.length)]
  have hwR_len : wR.length = p.length - b := by simp [wR, subwalk_length _ _ le_rfl]
  have hw_len : w.length = a + (1 + (p.length - b)) := by
    simp only [w, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_cons, hwL_len, hwR_len]; omega
  have hw_getL : ∀ r ≤ a, w.getVert r = p.getVert r := fun r hr ↦ by
    simp only [w, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_append', hwL_len, hr,
      ↓reduceIte, wL, subwalk_getVert _ _ (by omega : r ≤ a - 0), Nat.zero_add]
  have hw_getR : ∀ r, a + 1 ≤ r → r ≤ w.length → w.getVert r = p.getVert (b + (r - (a + 1))) :=
    fun r hr1 hr2 ↦ by
      have hnot : ¬ r < a := by omega
      simp only [w, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_append, hwL_len, hnot,
        ↓reduceIte]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r - a ≠ 0) with ⟨t, ht⟩
      rw [ht, SimpleGraph.Walk.getVert_cons_succ]
      change (subwalk p hb).getVert t = p.getVert (b + (r - (a + 1)))
      rw [subwalk_getVert _ _ (by omega : t ≤ p.length - b)]; congr 1; omega
  have hw_cw : G.IsColliderWalk w := by
    refine isColliderWalk_iff.mpr ⟨by omega, fun r hr ↦ ?_⟩
    rcases lt_trichotomy (r + 1) a with hlt | heq1 | hgt1
    · rw [hw_getL r (by omega), hw_getL (r + 1) (by omega), hw_getL (r + 2) (by omega)]
      exact hcol r (by omega)
    · rw [show r = a - 1 by omega, hw_getL (a - 1) (by omega), show a - 1 + 1 = a by omega,
        hw_getL a le_rfl, show a - 1 + 2 = a + 1 by omega,
        hw_getR (a + 1) le_rfl (by omega), Nat.sub_self, Nat.add_zero]
      have hl := (hcol (a - 1) (by omega)).1; rw [show a - 1 + 1 = a by omega] at hl
      exact ⟨hl, hL (by omega)⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with heq2 | hgt2
      · rw [show r = a by omega, hw_getL a le_rfl, hw_getR (a + 1) le_rfl (by omega),
          hw_getR (a + 2) (by omega) (by omega), Nat.sub_self, Nat.add_zero,
          show a + 2 - (a + 1) = 1 by omega]
        exact ⟨hR (by omega), (hcol (b - 1) (by omega)).2 |> fun h ↦ by
          rwa [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega] at h⟩
      · rw [hw_getR r (by omega) (by omega), hw_getR (r + 1) (by omega) (by omega),
          hw_getR (r + 2) (by omega) (by omega),
          show b + (r + 1 - (a + 1)) = b + (r - (a + 1)) + 1 by omega,
          show b + (r + 2 - (a + 1)) = b + (r - (a + 1)) + 2 by omega]
        exact hcol (b + (r - (a + 1))) (by omega)
  have hw_sub : interiorVerts w ⊆ interiorVerts p \ {p.getVert (a + 1)} := by
    intro v hv; obtain ⟨r, hr, rfl⟩ := mem_interiorVerts_iff.mp hv
    rcases le_or_gt (r + 1) a with hle | hgt
    · rw [hw_getL (r + 1) hle]
      exact ⟨mem_interiorVerts_iff.mpr ⟨r, by omega, rfl⟩,
        fun heq ↦ path_getVert_ne hp_path (by omega) (by omega) (by omega) heq⟩
    · rw [hw_getR (r + 1) hgt (by omega)]
      exact ⟨mem_interiorVerts_iff.mpr ⟨b + (r + 1 - (a + 1)) - 1, by omega, by congr 1; omega⟩,
        fun heq ↦ path_getVert_ne hp_path (by omega) (by omega) (by omega) heq⟩
  obtain ⟨q, hq_col, hq_sub⟩ := exists_isColliderPath_subset_of_isColliderWalk hij hw_cw
  refine hno_sub ⟨q, hq_col, ⟨fun v hv ↦ (hw_sub (hq_sub hv)).1, fun hall ↦ ?_⟩⟩
  exact (hw_sub (hq_sub (hall (mem_interiorVerts_iff.mpr ⟨a, by omega, rfl⟩)))).2 rfl

private lemma interiorVerts_reverse {G : DirectedMixedGraph V} {i j : V}
    (p : G.skeleton.Walk i j) : interiorVerts p.reverse = interiorVerts p := by
  ext v; simp only [mem_interiorVerts_iff, SimpleGraph.Walk.length_reverse]
  refine ⟨fun ⟨k, hk, hkv⟩ ↦ ⟨p.length - (k + 2), by omega, ?_⟩,
    fun ⟨k, hk, hkv⟩ ↦ ⟨p.length - (k + 2), by omega, ?_⟩⟩
  · rw [SimpleGraph.Walk.getVert_reverse] at hkv
    rwa [show p.length - (k + 2) + 1 = p.length - (k + 1) by omega]
  · rw [SimpleGraph.Walk.getVert_reverse,
      show p.length - (p.length - (k + 2) + 1) = k + 1 by omega]
    exact hkv

private lemma isMinimalColliderPath_reverse {G : DirectedMixedGraph V} {i j : V}
    {p : G.skeleton.Walk i j} (hp : G.IsMinimalColliderPath p) :
    G.IsMinimalColliderPath p.reverse := by
  obtain ⟨hnadj, hp_col, hno⟩ := isMinimalColliderPath_iff.mp hp
  refine isMinimalColliderPath_iff.mpr ⟨fun h ↦ hnadj h.symm, hp_col.reverse, ?_⟩
  rintro ⟨q, hq_col, hssub⟩
  rw [interiorVerts_reverse] at hssub
  exact hno ⟨q.reverse, hq_col.reverse, by rwa [interiorVerts_reverse]⟩

private lemma subwalk_support_eq_of_support_eq {S₁ S₂ : SimpleGraph V} {u v : V}
    {p₁ : S₁.Walk u v} {p₂ : S₂.Walk u v} (hsup : p₁.support = p₂.support)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p₁.length) :
    (subwalk p₁ hab).support = (subwalk p₂ hab).support := by
  have hlen_eq := walk_length_eq_of_support_eq hsup
  have h1_len := subwalk_length p₁ hab hb
  have h2_len := subwalk_length p₂ hab (hlen_eq ▸ hb)
  have hs1 := (subwalk p₁ hab).length_support
  have hs2 := (subwalk p₂ hab).length_support
  refine List.ext_getElem (by omega) fun r hr1 hr2 ↦ ?_
  rw [(subwalk p₁ hab).support_getElem_eq_getVert hr1,
    (subwalk p₂ hab).support_getElem_eq_getVert hr2,
    subwalk_getVert p₁ hab (by omega), subwalk_getVert p₂ hab (by omega)]
  exact walk_getVert_eq_of_support_eq hsup (a + r)

private def IsBad (G H : DirectedMixedGraph V) {i j : V} (p : G.skeleton.Walk i j) (s : ℕ) :
    Prop :=
  1 ≤ s ∧ s < p.length ∧ ¬ H.IsCollider (p.getVert (s - 1)) (p.getVert s) (p.getVert (s + 1))

private lemma isCollider_comm {H : DirectedMixedGraph V} {u v w : V} :
    H.IsCollider u v w ↔ H.IsCollider w v u := by
  simp only [isCollider_iff]
  exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨h2, h1, hne.symm⟩, fun ⟨h1, h2, hne⟩ ↦ ⟨h2, h1, hne.symm⟩⟩

private lemma isBad_reverse_iff {G H : DirectedMixedGraph V} {i j : V}
    {p : G.skeleton.Walk i j} {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < p.length) :
    IsBad G H p.reverse (p.length - s) ↔ IsBad G H p s := by
  simp only [IsBad, SimpleGraph.Walk.length_reverse]
  have h0 : p.reverse.getVert (p.length - s - 1) = p.getVert (s + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : p.reverse.getVert (p.length - s) = p.getVert s := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h2 : p.reverse.getVert (p.length - s + 1) = p.getVert (s - 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  rw [h0, h1, h2, isCollider_comm]
  exact ⟨fun ⟨_, _, hn⟩ ↦ ⟨hs1, hs2, hn⟩, fun ⟨_, _, hn⟩ ↦ ⟨by omega, by omega, hn⟩⟩

private lemma arrow_or_arrow_of_isBad {G H : DirectedMixedGraph V}
    (huc : ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j)
    {i j : V} {p : G.skeleton.Walk i j} (hp : G.IsMinimalColliderPath p)
    {s : ℕ} (hs : IsBad G H p s) :
    G.arrow (p.getVert (s - 1)) (p.getVert (s + 1)) ∨
      G.arrow (p.getVert (s + 1)) (p.getVert (s - 1)) := by
  obtain ⟨hs1, hs2, hnH⟩ := hs
  obtain ⟨-, hp_col, -⟩ := isMinimalColliderPath_iff.mp hp
  obtain ⟨hp_path, hp_cw⟩ := isColliderPath_iff.mp hp_col
  have hcG := (isColliderWalk_iff.mp hp_cw).2 (s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hcG
  have hne : p.getVert (s - 1) ≠ p.getVert (s + 1) :=
    path_getVert_ne hp_path (by omega) (by omega) (by omega)
  have hadj : G.skeleton.Adj (p.getVert (s - 1)) (p.getVert (s + 1)) := by
    by_contra hnadj
    have hadj1 : G.skeleton.Adj (p.getVert (s - 1)) (p.getVert s) := by
      have h := p.adj_getVert_succ (i := s - 1) (by omega)
      rwa [show s - 1 + 1 = s by omega] at h
    have hadj2 : G.skeleton.Adj (p.getVert s) (p.getVert (s + 1)) :=
      p.adj_getVert_succ (i := s) hs2
    have hucG : G.IsUnshieldedCollider (p.getVert (s - 1)) (p.getVert s) (p.getVert (s + 1)) :=
      isUnshieldedCollider_iff.mpr ⟨isVConfig_iff.mpr ⟨hne, hadj1, hadj2, hnadj⟩,
        isCollider_iff.mpr ⟨hcG.1, hcG.2, hne⟩⟩
    exact hnH (isUnshieldedCollider_iff.mp ((huc _ _ _).mp hucG)).2
  rcases (G.skeleton_adj _ _).mp hadj with harr1 | harr2 | harc
  · exact .inl harr1
  · exact .inr harr2
  · exact (not_chord_of_isMinimalColliderPath hp (a := s - 1) (b := s + 1) (by omega) (by omega)
      hadj (fun _ ↦ .inr harc.symm) (fun _ ↦ .inr harc)).elim

private lemma leftward_of_isBad_right {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hH : H.IsAncestral) (hsk : G.skeleton = H.skeleton)
    (huc : ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j)
    (hdisc : ∀ ⦃i j : V⦄ (p : G.skeleton.Walk i j) (pH : H.skeleton.Walk i j),
      p.support = pH.support → ∀ k : V,
        G.IsDiscriminatingPath p k → H.IsDiscriminatingPath pH k →
          (G.IsCollider (p.getVert (p.length - 2)) k j ↔
            H.IsCollider (pH.getVert (pH.length - 2)) k j))
    {i j : V} {p : G.skeleton.Walk i j}
    (ih : ∀ L : List V, L.length < p.support.length →
      (G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L))
    (hp : G.IsMinimalColliderPath p) {a b : ℕ} (hab : a < b) (hb_bad : IsBad G H p b)
    (hb_arr : G.arrow (p.getVert (b - 1)) (p.getVert (b + 1)))
    (hgood : ∀ r : ℕ, a < r → r < b → ¬ IsBad G H p r) :
    ∀ d : ℕ, 1 ≤ d → d ≤ b - a →
      (0 < b - d → G.arrow (p.getVert (b - d)) (p.getVert (b + 1))) ∧
        (b - d = 0 → False) := by
  obtain ⟨hb1, hb2, hb_ncolH⟩ := hb_bad
  obtain ⟨hnadj, hp_col, -⟩ := isMinimalColliderPath_iff.mp hp
  obtain ⟨hp_path, hp_cw⟩ := isColliderPath_iff.mp hp_col
  have hcolG := (isColliderWalk_iff.mp hp_cw).2
  let pH := p.map (skelHom hsk)
  have hcolH_good : ∀ r : ℕ, a < r → r < b →
      H.IsCollider (p.getVert (r - 1)) (p.getVert r) (p.getVert (r + 1)) := fun r hra hrb ↦ by
    by_contra hnot
    exact hgood r hra hrb ⟨by omega, by omega, hnot⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih_d =>
    intro hd1 hda
    rcases eq_or_lt_of_le hd1 with rfl | hd2
    · refine ⟨fun _ ↦ hb_arr, fun h0 ↦ ?_⟩
      have hb_eq1 : b = 1 := by omega
      subst hb_eq1
      exact not_chord_of_isMinimalColliderPath hp (a := 0) (b := 2) (by omega) (by omega)
        ((G.skeleton_adj _ _).mpr (.inl hb_arr)) (fun h ↦ (Nat.not_lt_zero 0 h).elim)
        (fun _ ↦ .inl hb_arr)
    · let t := b - d
      have ht_le : t ≤ b - 2 := by omega
      have hG_arr : ∀ r : ℕ, t + 1 ≤ r → r < b → G.arrow (p.getVert r) (p.getVert (b + 1)) :=
        fun r htr hrb ↦ by
          have := (ih_d (b - r) (by omega) (by omega) (by omega)).1 (by omega)
          rwa [show b - (b - r) = r by omega] at this
      have hadj_tb : G.skeleton.Adj (p.getVert t) (p.getVert (b + 1)) := by
        by_contra hnadj_tb
        have hnadj_tbH : ¬ H.skeleton.Adj (p.getVert t) (p.getVert (b + 1)) := hsk ▸ hnadj_tb
        have hH_arr : ∀ u : ℕ, t + 1 + u < b →
            H.arrow (p.getVert (t + 1 + u)) (p.getVert (b + 1)) := by
          intro u; induction u with
          | zero =>
            intro hlt
            rw [Nat.add_zero] at hlt ⊢
            have hcH := isCollider_iff.mp (hcolH_good (t + 1) (by omega) hlt)
            have hh_t : H.HasHead (p.getVert t) (p.getVert (t + 1)) := by simpa using hcH.1
            have hadj_t1_b1 : H.skeleton.Adj (p.getVert (t + 1)) (p.getVert (b + 1)) :=
              hsk ▸ (G.skeleton_adj _ _).mpr (.inl (hG_arr (t + 1) le_rfl hlt))
            by_contra hnh_arr
            have hh_b1 : H.HasHead (p.getVert (b + 1)) (p.getVert (t + 1)) := by
              by_contra hnh
              exact hnh_arr (arrow_of_skeleton_adj_of_not_hasHead hadj_t1_b1.symm hnh)
            have hne_tb1 : p.getVert t ≠ p.getVert (b + 1) :=
              path_getVert_ne hp_path (by omega) (by omega) (by omega)
            have hadj_t_t1 : H.skeleton.Adj (p.getVert t) (p.getVert (t + 1)) :=
              hsk ▸ p.adj_getVert_succ (i := t) (by omega)
            have hucH : H.IsUnshieldedCollider (p.getVert t) (p.getVert (t + 1))
                (p.getVert (b + 1)) :=
              isUnshieldedCollider_iff.mpr
                ⟨isVConfig_iff.mpr ⟨hne_tb1, hadj_t_t1, hadj_t1_b1, hnadj_tbH⟩,
                  isCollider_iff.mpr ⟨hh_t, hh_b1, hne_tb1⟩⟩
            have hucG := (huc _ _ _).mpr hucH
            exact not_hasHead_of_arrow (hG_arr (t + 1) le_rfl hlt)
              (isCollider_iff.mp (isUnshieldedCollider_iff.mp hucG).2).2.1
          | succ u ih_u =>
            intro hlt
            let r := t + 1 + (u + 1)
            have hr_prev : H.arrow (p.getVert (r - 1)) (p.getVert (b + 1)) := by
              simpa [r, show t + 1 + (u + 1) - 1 = t + 1 + u by omega] using ih_u (by omega)
            have hc_prev := isCollider_iff.mp (hcolH_good (r - 1) (by omega) (by omega))
            have hh_r_prev : H.HasHead (p.getVert r) (p.getVert (r - 1)) := by
              simpa [show r - 1 + 1 = r by omega] using hc_prev.2.1
            have hadj_rb1 : H.skeleton.Adj (p.getVert r) (p.getVert (b + 1)) :=
              hsk ▸ (G.skeleton_adj _ _).mpr (.inl (hG_arr r (by omega) hlt))
            rcases (H.skeleton_adj _ _).mp hadj_rb1 with harr | harr_rev | harc
            · exact harr
            · exact (hH.not_mem_ancestors_of_hasHead hh_r_prev
                (mem_ancestors_iff.mpr ((TransGen.single hr_prev).tail harr_rev))).elim
            · exfalso
              let swH := subwalk pH (a := t) (b := r) (by omega)
              have hswH_end : pH.getVert r = p.getVert r := map_skelHom_getVert hsk p r
              have hswH_start : pH.getVert t = p.getVert t := map_skelHom_getVert hsk p t
              let qH : H.skeleton.Walk (p.getVert t) (p.getVert (b + 1)) :=
                (swH.copy hswH_start hswH_end).append
                  (.cons ((H.skeleton_adj _ _).mpr (.inr (.inr harc))) .nil)
              have hswH_len : swH.length = r - t :=
                subwalk_length pH (by omega) (by rw [SimpleGraph.Walk.length_map]; omega)
              have hqH_len : qH.length = (r - t) + 1 := by simp [qH, hswH_len]
              have hqH_get : ∀ s ≤ r - t, qH.getVert s = p.getVert (t + s) := fun s hs ↦ by
                simp only [qH, SimpleGraph.Walk.getVert_append', SimpleGraph.Walk.length_copy,
                  hswH_len, hs, ↓reduceIte, SimpleGraph.Walk.getVert_copy, swH,
                  subwalk_getVert _ _ hs]
                exact map_skelHom_getVert hsk p (t + s)
              have hqH_end : qH.getVert ((r - t) + 1) = p.getVert (b + 1) := by
                rw [← hqH_len, SimpleGraph.Walk.getVert_length]
              have hqH_path : qH.IsPath := by
                rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
                intro ⟨x, hx⟩ ⟨y, hy⟩ heq
                simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
                have hx' : x ≤ (r - t) + 1 := by have := qH.length_support; omega
                have hy' : y ≤ (r - t) + 1 := by have := qH.length_support; omega
                let idx : ℕ → ℕ := fun m ↦ if m ≤ r - t then t + m else b + 1
                have hget_idx : ∀ m ≤ (r - t) + 1, qH.getVert m = p.getVert (idx m) :=
                  fun m hm ↦ by
                    dsimp [idx]; split_ifs with hle
                    · exact hqH_get m hle
                    · rw [show m = (r - t) + 1 by omega, hqH_end]
                rw [hget_idx x hx', hget_idx y hy'] at heq
                refine Fin.ext <| by_contra fun hne : x ≠ y ↦ ?_
                have hidx_ne : idx x ≠ idx y := by
                  dsimp [idx]; split_ifs <;> omega
                have hx_le : idx x ≤ p.length := by dsimp [idx]; split_ifs <;> omega
                have hy_le : idx y ≤ p.length := by dsimp [idx]; split_ifs <;> omega
                exact path_getVert_ne hp_path hx_le hy_le hidx_ne heq
              have hqH_col : H.IsColliderPath qH := by
                refine isColliderPath_iff.mpr ⟨hqH_path,
                  isColliderWalk_iff.mpr ⟨by omega, fun s hs ↦ ?_⟩⟩
                rw [hqH_len] at hs
                rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hs) with hs_lt | hs_eq
                · rw [hqH_get s (by omega), hqH_get (s + 1) (by omega),
                    hqH_get (s + 2) (by omega)]
                  have hc := isCollider_iff.mp (hcolH_good (t + (s + 1)) (by omega) (by omega))
                  exact ⟨by simpa [show t + (s + 1) - 1 = t + s by omega] using hc.1,
                    by simpa [Nat.add_assoc] using hc.2.1⟩
                · have hs_r : s = r - t - 1 := by omega
                  rw [hs_r, hqH_get (r - t - 1) (by omega),
                    show r - t - 1 + 1 = r - t by omega, hqH_get (r - t) le_rfl,
                    show r - t - 1 + 2 = (r - t) + 1 by omega, hqH_end,
                    show t + (r - t) = r by omega, show t + (r - t - 1) = r - 1 by omega]
                  have hc := isCollider_iff.mp (hcolH_good r (by omega) hlt)
                  exact ⟨hc.1, .inr harc.symm⟩
              obtain ⟨mH, hmH_min, hmH_sub⟩ := exists_minimalColliderPath_subset hnadj_tbH hqH_col
              obtain ⟨hmH_path, hmH_cw⟩ :=
                isColliderPath_iff.mp (isMinimalColliderPath_iff.mp hmH_min).2.1
              have hmH_pos : 1 ≤ mH.length := (isColliderWalk_iff.mp hmH_cw).1
              have hmH_le : mH.length ≤ (r - t) + 1 := by
                have hle_card := Set.ncard_le_ncard hmH_sub (finite_interiorVerts qH)
                rw [ncard_interiorVerts_of_isPath hmH_path hmH_pos,
                  ncard_interiorVerts_of_isPath hqH_path (by omega), hqH_len] at hle_card
                omega
              have hmH_sup_lt : mH.support.length < p.support.length := by
                have := mH.length_support; have := p.length_support; omega
              have hmG_min : G.IsMinimalColliderPath (mH.map (skelHom hsk.symm)) :=
                minimalColliderPath_map_of_support hsk.symm
                  (fun L hL ↦ (ih L (lt_of_le_of_lt hL hmH_sup_lt)).symm) hmH_min le_rfl
              obtain ⟨-, hmG_cw⟩ :=
                isColliderPath_iff.mp (isMinimalColliderPath_iff.mp hmG_min).2.1
              have hmH_ge2 : 2 ≤ mH.length := by
                by_contra hlt2
                have hm1 : mH.length = 1 := by omega
                have hadj1 := mH.adj_getVert_succ (i := 0) (by omega)
                rw [SimpleGraph.Walk.getVert_zero, Nat.zero_add] at hadj1
                have hlen1 : mH.getVert 1 = p.getVert (b + 1) := by
                  simpa [hm1] using mH.getVert_length
                rw [hlen1] at hadj1
                exact hnadj_tbH hadj1
              let v := mH.getVert (mH.length - 1)
              have hv_int : v ∈ interiorVerts qH := hmH_sub <| mem_interiorVerts_iff.mpr
                ⟨mH.length - 2, by omega, by dsimp [v]; congr 1; omega⟩
              obtain ⟨s, hs_lt, hsv⟩ := mem_interiorVerts_iff.mp hv_int
              rw [hqH_len] at hs_lt
              have hv_eq : v = p.getVert (t + (s + 1)) := by
                rw [← hsv, hqH_get (s + 1) (by omega)]
              have hh_b1_v : G.HasHead (p.getVert (b + 1)) v := by
                have hc := ((isColliderWalk_iff.mp hmG_cw).2 (mH.length - 2)
                  (by rw [SimpleGraph.Walk.length_map]; omega)).2
                rwa [map_skelHom_getVert, map_skelHom_getVert,
                  show mH.length - 2 + 2 = mH.length by omega, SimpleGraph.Walk.getVert_length,
                  show mH.length - 2 + 1 = mH.length - 1 by omega] at hc
              rw [hv_eq] at hh_b1_v
              exact not_hasHead_of_arrow (hG_arr (t + (s + 1)) (by omega) (by omega)) hh_b1_v
        let dpG := subwalk p (a := t) (b := b + 1) (by omega)
        let dpH := (subwalk pH (a := t) (b := b + 1) (by omega)).copy
          (map_skelHom_getVert hsk p t) (map_skelHom_getVert hsk p (b + 1))
        have hdp_sup : dpG.support = dpH.support := by
          simp only [dpG, dpH, SimpleGraph.Walk.support_copy]
          exact subwalk_support_eq_of_support_eq (map_skelHom_support hsk p).symm
            (by omega) (by omega)
        have hdpG_len : dpG.length = b + 1 - t := subwalk_length p (by omega) (by omega)
        have hdpH_len : dpH.length = b + 1 - t := by
          rw [← walk_length_eq_of_support_eq hdp_sup, hdpG_len]
        have hdpG : G.IsDiscriminatingPath dpG (p.getVert b) := by
          refine isDiscriminatingPath_iff.mpr ⟨subwalk_isPath hp_path (by omega) (by omega),
            by omega, hnadj_tb, ?_, fun s hs0 hs1 ↦ ?_⟩
          · rw [hdpG_len, subwalk_getVert p (by omega) (by omega)]; congr 1; omega
          · rw [hdpG_len] at hs1
            rw [subwalk_getVert p (by omega) (by omega),
              subwalk_getVert p (by omega) (by omega),
              subwalk_getVert p (by omega) (by omega)]
            have hc := hcolG (t + s - 1) (by omega)
            rw [show t + s - 1 + 1 = t + s by omega,
              show t + s - 1 + 2 = t + (s + 1) by omega] at hc
            have hne := path_getVert_ne hp_path (a := t + (s - 1)) (b := t + (s + 1))
              (by omega) (by omega) (by omega)
            exact ⟨isCollider_iff.mpr ⟨by simpa [show t + (s - 1) = t + s - 1 by omega] using hc.1,
              hc.2, hne⟩, hG_arr (t + s) (by omega) (by omega)⟩
        have hdpH : H.IsDiscriminatingPath dpH (p.getVert b) := by
          have hpH_path : pH.IsPath := (map_skelHom_isPath hsk).mpr hp_path
          refine isDiscriminatingPath_iff.mpr ⟨by
              simpa [dpH] using subwalk_isPath hpH_path (a := t) (b := b + 1) (by omega)
                (by rw [SimpleGraph.Walk.length_map]; omega),
            by omega, hnadj_tbH, ?_, fun s hs0 hs1 ↦ ?_⟩
          · rw [← walk_getVert_eq_of_support_eq hdp_sup, hdpH_len,
              subwalk_getVert p (by omega) (by omega)]; congr 1; omega
          · rw [hdpH_len] at hs1
            rw [← walk_getVert_eq_of_support_eq hdp_sup,
              ← walk_getVert_eq_of_support_eq hdp_sup,
              ← walk_getVert_eq_of_support_eq hdp_sup,
              subwalk_getVert p (by omega) (by omega),
              subwalk_getVert p (by omega) (by omega),
              subwalk_getVert p (by omega) (by omega)]
            have hc := hcolH_good (t + s) (by omega) (by omega)
            have harrH := hH_arr (s - 1) (by omega)
            exact ⟨by simpa [show t + (s - 1) = t + s - 1 by omega,
                show t + (s + 1) = t + s + 1 by omega] using hc,
              by simpa [show t + 1 + (s - 1) = t + s by omega] using harrH⟩
        have hiff := hdisc dpG dpH hdp_sup (p.getVert b) hdpG hdpH
        rw [← walk_getVert_eq_of_support_eq hdp_sup, hdpH_len, hdpG_len,
          subwalk_getVert p (by omega) (by omega),
          show t + (b + 1 - t - 2) = b - 1 by omega] at hiff
        have hcol_b_G : G.IsCollider (p.getVert (b - 1)) (p.getVert b) (p.getVert (b + 1)) := by
          have hc := hcolG (b - 1) (by omega)
          rw [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega] at hc
          exact isCollider_iff.mpr ⟨hc.1, hc.2,
            path_getVert_ne hp_path (by omega) (by omega) (by omega)⟩
        exact hb_ncolH (hiff.mp hcol_b_G)
      have hh_tb1 : G.HasHead (p.getVert t) (p.getVert (b + 1)) := by
        by_contra hnh
        have harr_rev := arrow_of_skeleton_adj_of_not_hasHead hadj_tb hnh
        have harr_t1 := hG_arr (t + 1) le_rfl (by omega)
        have hh_t_t1 := (hcolG t (by omega)).1
        exact hG.not_mem_ancestors_of_hasHead hh_t_t1
          (mem_ancestors_iff.mpr ((TransGen.single harr_t1).tail harr_rev))
      refine ⟨fun ht_pos ↦ ?_, fun ht0 ↦ ?_⟩
      · rcases hh_tb1 with harr | harc
        · exact harr
        · exact (not_chord_of_isMinimalColliderPath hp (a := t) (b := b + 1) (by omega) (by omega)
            hadj_tb (fun _ ↦ .inr harc.symm) (fun _ ↦ .inr harc)).elim
      · exact not_chord_of_isMinimalColliderPath hp (a := t) (b := b + 1) (by omega) (by omega)
          hadj_tb (fun h ↦ (Nat.not_lt_zero 0 (ht0 ▸ h)).elim) (fun _ ↦ hh_tb1)

private lemma not_minimalColliderPath_diff {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hMG : G.IsMaximal) (hH : H.IsAncestral)
    (hsk : G.skeleton = H.skeleton)
    (huc : ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j)
    (hdisc : ∀ ⦃i j : V⦄ (p : G.skeleton.Walk i j) (pH : H.skeleton.Walk i j),
      p.support = pH.support → ∀ k : V,
        G.IsDiscriminatingPath p k → H.IsDiscriminatingPath pH k →
          (G.IsCollider (p.getVert (p.length - 2)) k j ↔
            H.IsCollider (pH.getVert (pH.length - 2)) k j))
    {i j : V} {p : G.skeleton.Walk i j}
    (ih : ∀ L : List V, L.length < p.support.length →
      (G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L))
    (hp : G.IsMinimalColliderPath p) (hnH : ¬ H.HasMinimalColliderSupport p.support) :
    False := by
  classical
  obtain ⟨hnadj, hp_col, hno_sub⟩ := isMinimalColliderPath_iff.mp hp
  obtain ⟨hp_path, hp_cw⟩ := isColliderPath_iff.mp hp_col
  have hcolG := (isColliderWalk_iff.mp hp_cw).2
  let pH := p.map (skelHom hsk)
  have hnot_colH : ¬ H.IsColliderPath pH := fun hpH_col ↦ by
    have hn_minH : ¬ H.IsMinimalColliderPath pH := fun hm ↦
      hnH (hasMinimalColliderSupport_iff.mpr ⟨i, j, pH, map_skelHom_support hsk p, hm⟩)
    rw [isMinimalColliderPath_iff] at hn_minH; push Not at hn_minH
    have hnadjH : ¬ H.skeleton.Adj i j := by rwa [← hsk]
    obtain ⟨q₀, hq₀_col, hq₀_ssub⟩ := hn_minH hnadjH hpH_col
    rw [map_skelHom_interiorVerts] at hq₀_ssub
    obtain ⟨qH, hqH_min, hqH_sub⟩ := exists_minimalColliderPath_subset hnadjH hq₀_col
    have hssub : interiorVerts qH ⊂ interiorVerts p := lt_of_le_of_lt hqH_sub hq₀_ssub
    obtain ⟨hqH_path, hqH_cw⟩ :=
      isColliderPath_iff.mp (isMinimalColliderPath_iff.mp hqH_min).2.1
    have hlt := Set.ncard_lt_ncard hssub (finite_interiorVerts p)
    rw [ncard_interiorVerts_of_isPath hqH_path (isColliderWalk_iff.mp hqH_cw).1,
      ncard_interiorVerts_of_isPath hp_path (isColliderWalk_iff.mp hp_cw).1] at hlt
    have hsup_lt : qH.support.length < p.support.length := by
      have := qH.length_support; have := p.length_support; omega
    have hqG_min : G.IsMinimalColliderPath (qH.map (skelHom hsk.symm)) :=
      minimalColliderPath_map_of_support hsk.symm
        (fun L hL ↦ (ih L (lt_of_le_of_lt hL hsup_lt)).symm) hqH_min le_rfl
    have hqG_int : interiorVerts (qH.map (skelHom hsk.symm)) = interiorVerts qH :=
      map_skelHom_interiorVerts hsk.symm qH
    exact hno_sub ⟨qH.map (skelHom hsk.symm),
      (isMinimalColliderPath_iff.mp hqG_min).2.1, hqG_int ▸ hssub⟩
  have hp_ge2 : 2 ≤ p.length := by
    have hp_pos := (isColliderWalk_iff.mp hp_cw).1
    by_contra hlt2; have h1 : p.length = 1 := by omega
    have hadj := p.adj_getVert_succ (i := 0) (by omega)
    rw [SimpleGraph.Walk.getVert_zero, Nat.zero_add, ← h1, SimpleGraph.Walk.getVert_length] at hadj
    exact hnadj hadj
  have hp_ge3 : 3 ≤ p.length := by
    by_contra hlt3; have hlen2 : p.length = 2 := by omega
    have hsup3 : p.support = [i, p.getVert 1, j] := by
      have hs_len : p.support.length = 3 := by have := p.length_support; omega
      refine List.ext_getElem (by simp [hs_len]) fun r hr1 hr2 ↦ ?_
      rw [p.support_getElem_eq_getVert hr1]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · simp
      · simp
      · calc p.getVert 2 = p.getVert p.length := by rw [hlen2]
          _ = j := p.getVert_length
          _ = [i, p.getVert 1, j][2] := rfl
    have hG3 : G.HasMinimalColliderSupport [i, p.getVert 1, j] :=
      hasMinimalColliderSupport_iff.mpr ⟨i, j, p, hsup3, hp⟩
    have hH3 : H.HasMinimalColliderSupport [i, p.getVert 1, j] :=
      hasMinimalColliderSupport_three_iff.mpr
        ((huc _ _ _).mp (hasMinimalColliderSupport_three_iff.mp hG3))
    exact hnH (hsup3 ▸ hH3)
  have hex_bad : ∃ s : ℕ, IsBad G H p s := by
    by_contra hno; push Not at hno; apply hnot_colH
    refine isColliderPath_iff.mpr ⟨(map_skelHom_isPath hsk).mpr hp_path,
      isColliderWalk_iff.mpr ⟨by rw [SimpleGraph.Walk.length_map]; omega, fun s hs ↦ ?_⟩⟩
    rw [SimpleGraph.Walk.length_map] at hs
    rw [map_skelHom_getVert, map_skelHom_getVert, map_skelHom_getVert]
    have hc : H.IsCollider (p.getVert s) (p.getVert (s + 1)) (p.getVert (s + 2)) := by
      by_contra hnc
      exact hno (s + 1) ⟨Nat.succ_pos s, hs,
        by simpa [Nat.add_sub_cancel, show s + 1 + 1 = s + 2 by omega] using hnc⟩
    exact ⟨(isCollider_iff.mp hc).1, (isCollider_iff.mp hc).2.1⟩
  let s₀ := Nat.find hex_bad
  have hs₀_bad : IsBad G H p s₀ := Nat.find_spec hex_bad
  have hs₀_1 : 1 ≤ s₀ := hs₀_bad.1
  have hs₀_2 : s₀ < p.length := hs₀_bad.2.1
  have hs₀_min : ∀ r < s₀, ¬ IsBad G H p r := fun r hr ↦ Nat.find_min hex_bad hr
  rcases arrow_or_arrow_of_isBad huc hp hs₀_bad with hs₀_right | hs₀_left
  · exact (leftward_of_isBad_right hG hH hsk huc hdisc ih hp hs₀_1 hs₀_bad hs₀_right
      (fun r _ hr ↦ hs₀_min r hr) s₀ hs₀_1 (by omega)).2 (Nat.sub_self s₀)
  · have ih_rev : ∀ L : List V, L.length < p.reverse.support.length →
        (G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L) := by
      simpa [SimpleGraph.Walk.support_reverse] using ih
    by_cases hex_right : ∃ s : ℕ, IsBad G H p s ∧
        G.arrow (p.getVert (s - 1)) (p.getVert (s + 1))
    · let b := Nat.find hex_right
      obtain ⟨hb_bad, hb_right⟩ := Nat.find_spec hex_right
      have hb1 : 1 ≤ b := hb_bad.1
      have hb2 : b < p.length := hb_bad.2.1
      have hs₀_lt_b : s₀ < b := by
        by_contra hge
        have heq : b = s₀ := le_antisymm (not_lt.mp hge) (Nat.find_min' hex_bad hb_bad)
        exact G.antisymm_arrow _ _ (heq ▸ hb_right) hs₀_left
      have hex_before_b : ∃ k : ℕ, k < b ∧ IsBad G H p (b - 1 - k) :=
        ⟨b - 1 - s₀, by omega, by rwa [show b - 1 - (b - 1 - s₀) = s₀ by omega]⟩
      let k₀ := Nat.find hex_before_b
      obtain ⟨hk₀_lt, ha_bad⟩ := Nat.find_spec hex_before_b
      let a := b - 1 - k₀
      have ha1 : 1 ≤ a := ha_bad.1
      have ha2 : a < p.length := ha_bad.2.1
      have hab : a < b := by omega
      have hgood_ab : ∀ r : ℕ, a < r → r < b → ¬ IsBad G H p r := fun r hra hrb hbad ↦
        Nat.find_min hex_before_b (by omega : b - 1 - r < k₀)
          ⟨by omega, by rwa [show b - 1 - (b - 1 - r) = r by omega]⟩
      have ha_left : G.arrow (p.getVert (a + 1)) (p.getVert (a - 1)) := by
        rcases arrow_or_arrow_of_isBad huc hp ha_bad with hright | hleft
        · exact (Nat.find_min hex_right hab ⟨ha_bad, hright⟩).elim
        · exact hleft
      have hG_to_b1 : ∀ r : ℕ, a ≤ r → r < b → G.arrow (p.getVert r) (p.getVert (b + 1)) :=
        fun r har hrb ↦ by
          have h := (leftward_of_isBad_right hG hH hsk huc hdisc ih hp hab hb_bad hb_right
            hgood_ab (b - r) (by omega) (by omega)).1 (by omega)
          rwa [show b - (b - r) = r by omega] at h
      have hbad_rev_a : IsBad G H p.reverse (p.length - a) :=
        (isBad_reverse_iff ha1 ha2).mpr ha_bad
      have harr_rev_a : G.arrow (p.reverse.getVert (p.length - a - 1))
          (p.reverse.getVert (p.length - a + 1)) := by
        rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
          show p.length - (p.length - a - 1) = a + 1 by omega,
          show p.length - (p.length - a + 1) = a - 1 by omega]
        exact ha_left
      have hgood_rev : ∀ r : ℕ, p.length - b < r → r < p.length - a →
          ¬ IsBad G H p.reverse r := fun r hrb hra hbad_r ↦ by
        rw [show r = p.length - (p.length - r) by omega,
          isBad_reverse_iff (by omega) (by omega)] at hbad_r
        exact hgood_ab (p.length - r) (by omega) (by omega) hbad_r
      have hG_to_a1 : ∀ r : ℕ, a < r → r ≤ b → G.arrow (p.getVert r) (p.getVert (a - 1)) :=
        fun r har hrb ↦ by
          have h := (leftward_of_isBad_right hG hH hsk huc hdisc ih_rev
            (isMinimalColliderPath_reverse hp) (a := p.length - b) (b := p.length - a)
            (by omega) hbad_rev_a harr_rev_a hgood_rev (r - a) (by omega) (by omega)).1
            (by omega)
          rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
            show p.length - (p.length - a - (r - a)) = r by omega,
            show p.length - (p.length - a + 1) = a - 1 by omega] at h
          exact h
      let indW := subwalk p (a := a - 1) (b := b + 1) (by omega)
      have hindW_len : indW.length = (b + 1) - (a - 1) := subwalk_length p (by omega) (by omega)
      have hind : G.IsInducingPath indW := by
        refine isInducingPath_iff.mpr ⟨subwalk_isPath hp_path (by omega) (by omega),
          by omega, fun s hs ↦ ?_⟩
        rw [hindW_len] at hs
        rw [subwalk_getVert p (by omega) (by omega), subwalk_getVert p (by omega) (by omega),
          subwalk_getVert p (by omega) (by omega),
          show a - 1 + (s + 1) = a + s by omega, show a - 1 + (s + 2) = a + s + 1 by omega]
        have hc := hcolG (a - 1 + s) (by omega)
        rw [show a - 1 + s + 1 = a + s by omega, show a - 1 + s + 2 = a + s + 1 by omega] at hc
        refine ⟨hc.1, hc.2, ?_⟩
        rcases lt_or_eq_of_le (show a + s ≤ b by omega) with hlt_b | heq_b
        · exact .inr (mem_ancestors_iff.mpr (.single (hG_to_b1 (a + s) (by omega) hlt_b)))
        · exact .inl (mem_ancestors_iff.mpr
            (.single (hG_to_a1 (a + s) (by omega) (le_of_eq heq_b))))
      have hne_end : p.getVert (a - 1) ≠ p.getVert (b + 1) :=
        path_getVert_ne hp_path (by omega) (by omega) (by omega)
      have hadj_end : G.skeleton.Adj (p.getVert (a - 1)) (p.getVert (b + 1)) := by
        by_contra hnadj_end
        exact hG.isMaximal_iff_no_inducingPath.mp hMG hne_end hnadj_end ⟨indW, hind⟩
      rcases (G.skeleton_adj _ _).mp hadj_end with harr_lr | harr_rl | harc
      · have hh_b1_b := (hcolG (b - 1) (by omega)).2
        rw [show b - 1 + 2 = b + 1 by omega, show b - 1 + 1 = b by omega] at hh_b1_b
        exact hG.not_mem_ancestors_of_hasHead hh_b1_b
          (mem_ancestors_iff.mpr ((TransGen.single (hG_to_a1 b hab le_rfl)).tail harr_lr))
      · have hh_a1_a := (hcolG (a - 1) (by omega)).1
        rw [show a - 1 + 1 = a by omega] at hh_a1_a
        exact hG.not_mem_ancestors_of_hasHead hh_a1_a
          (mem_ancestors_iff.mpr ((TransGen.single (hG_to_b1 a le_rfl hab)).tail harr_rl))
      · exact not_chord_of_isMinimalColliderPath hp (a := a - 1) (b := b + 1) (by omega)
          (by omega) hadj_end (fun _ ↦ .inr harc.symm) (fun _ ↦ .inr harc)
    · push Not at hex_right
      have hex_bad_rev : ∃ r : ℕ, IsBad G H p.reverse r :=
        ⟨p.length - s₀, (isBad_reverse_iff hs₀_1 hs₀_2).mpr hs₀_bad⟩
      let r₀ := Nat.find hex_bad_rev
      have hr₀_bad : IsBad G H p.reverse r₀ := Nat.find_spec hex_bad_rev
      have hr₀_pos : 1 ≤ r₀ := hr₀_bad.1
      have hr₀_len : r₀ < p.length := by simpa using hr₀_bad.2.1
      have hs_orig_bad : IsBad G H p (p.length - r₀) := by
        have h := hr₀_bad
        rwa [show r₀ = p.length - (p.length - r₀) by omega,
          isBad_reverse_iff (by omega) (by omega)] at h
      have hs_orig_left : G.arrow (p.getVert (p.length - r₀ + 1))
          (p.getVert (p.length - r₀ - 1)) := by
        rcases arrow_or_arrow_of_isBad huc hp hs_orig_bad with hr | hl
        · exact (hex_right (p.length - r₀) hs_orig_bad hr).elim
        · exact hl
      have hr₀_right : G.arrow (p.reverse.getVert (r₀ - 1)) (p.reverse.getVert (r₀ + 1)) := by
        rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
          show p.length - (r₀ - 1) = p.length - r₀ + 1 by omega,
          show p.length - (r₀ + 1) = p.length - r₀ - 1 by omega]
        exact hs_orig_left
      exact (leftward_of_isBad_right hG hH hsk huc hdisc ih_rev
        (isMinimalColliderPath_reverse hp) hr₀_pos hr₀_bad hr₀_right
        (fun r _ hr ↦ Nat.find_min hex_bad_rev hr) r₀ hr₀_pos (by omega)).2 (Nat.sub_self r₀)

/-- On maximal directed ancestral graphs `G` and `H` sharing the same undirected skeleton,
agreement on minimal collider paths (`HasMinimalColliderSupport`) is equivalent to agreement on
unshielded colliders and collider status along all common discriminating paths. -/
theorem IsAncestral.minimalColliderSupport_iff_discriminatingPath
    {G H : DirectedMixedGraph V} (hG : G.IsAncestral) (hMG : G.IsMaximal)
    (hH : H.IsAncestral) (hMH : H.IsMaximal) (hsk : G.skeleton = H.skeleton) :
    (∀ L : List V, G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L) ↔
      (∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j) ∧
        ∀ ⦃i j : V⦄ (p : G.skeleton.Walk i j) (pH : H.skeleton.Walk i j),
          p.support = pH.support → ∀ k : V,
            G.IsDiscriminatingPath p k → H.IsDiscriminatingPath pH k →
              (G.IsCollider (p.getVert (p.length - 2)) k j ↔
                H.IsCollider (pH.getVert (pH.length - 2)) k j) := by
  refine ⟨fun hmcs ↦ ⟨fun i k j ↦ ?_, fun i j p pH hsup k hpG hpH ↦ ?_⟩,
    fun ⟨huc, hdisc⟩ ↦ ?_⟩
  · rw [← hasMinimalColliderSupport_three_iff, ← hasMinimalColliderSupport_three_iff]
    exact hmcs [i, k, j]
  · exact ⟨discriminatingPath_imp_of_minimalColliderSupport hH hsk hmcs hsup hpG hpH,
      discriminatingPath_imp_of_minimalColliderSupport hG hsk.symm (fun L ↦ (hmcs L).symm)
        hsup.symm hpH hpG⟩
  · suffices ∀ n : ℕ, ∀ L : List V, L.length = n →
        (G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L) from
      fun L ↦ this L.length L rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hlen
      have ih' : ∀ L' : List V, L'.length < L.length →
          (G.HasMinimalColliderSupport L' ↔ H.HasMinimalColliderSupport L') :=
        fun L' hlt ↦ ih L'.length (hlen ▸ hlt) L' rfl
      refine ⟨fun hGL ↦ by_contra fun hnHL ↦ ?_, fun hHL ↦ by_contra fun hnGL ↦ ?_⟩
      · obtain ⟨i, j, p, rfl, hp⟩ := hasMinimalColliderSupport_iff.mp hGL
        exact not_minimalColliderPath_diff hG hMG hH hsk huc hdisc ih' hp hnHL
      · obtain ⟨i, j, p, rfl, hp⟩ := hasMinimalColliderSupport_iff.mp hHL
        exact not_minimalColliderPath_diff hH hMH hG hsk.symm (fun a b c ↦ (huc a b c).symm)
          (fun _ _ p₁ p₂ hs k h1 h2 ↦ (hdisc p₂ p₁ hs.symm k h2 h1).symm)
          (fun L' hlt ↦ (ih' L' hlt).symm) hp hnGL

end MinimalVsDiscriminating

/-! ### 3. Four-Vertex Discriminating-Path Separation Witness -/

section DiscriminatingWitness

/-- The 4-vertex maximal directed ancestral graph on `Fin 4` with directed arrows `0 → 1`,
`1 → 3` and bidirected arcs `1 ↔ 2`, `2 ↔ 3`, on which vertex `2` is a collider along the
discriminating path `⟨0, 1, 2, 3⟩`. -/
def discriminatingColliderMAG : DirectedMixedGraph (Fin 4) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3)⟩
  arc :=
    { Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> simp⟩
      loopless := ⟨by intro v; fin_cases v <;> simp⟩ }
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc := by intro u v; fin_cases u <;> fin_cases v <;> simp

lemma discriminatingColliderMAG_def :
    discriminatingColliderMAG.arrow = (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3)) ∧
      discriminatingColliderMAG.arc.Adj = (fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := ⟨rfl, rfl⟩

@[simp, grind =] theorem discriminatingColliderMAG_arrow (u v : Fin 4) :
    discriminatingColliderMAG.arrow u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := .rfl

@[simp, grind =] theorem discriminatingColliderMAG_arc_adj (u v : Fin 4) :
    discriminatingColliderMAG.arc.Adj u v ↔
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := .rfl

/-- The 4-vertex maximal directed ancestral graph on `Fin 4` with directed arrows `0 → 1`,
`1 → 3`, `2 → 3` and bidirected arc `1 ↔ 2`, sharing the skeleton and unshielded colliders of
`discriminatingColliderMAG` while having vertex `2` as a non-collider along `⟨0, 1, 2, 3⟩`. -/
def discriminatingNonColliderMAG : DirectedMixedGraph (Fin 4) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩
  arc :=
    { Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨by intro u v; fin_cases u <;> fin_cases v <;> simp⟩
      loopless := ⟨by intro v; fin_cases v <;> simp⟩ }
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc := by intro u v; fin_cases u <;> fin_cases v <;> simp

lemma discriminatingNonColliderMAG_def :
    discriminatingNonColliderMAG.arrow =
        (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)) ∧
      discriminatingNonColliderMAG.arc.Adj = (fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) :=
  ⟨rfl, rfl⟩

@[simp, grind =] theorem discriminatingNonColliderMAG_arrow (u v : Fin 4) :
    discriminatingNonColliderMAG.arrow u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := .rfl

@[simp, grind =] theorem discriminatingNonColliderMAG_arc_adj (u v : Fin 4) :
    discriminatingNonColliderMAG.arc.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl

private lemma transGen_discriminatingColliderMAG {a b : Fin 4}
    (h : TransGen discriminatingColliderMAG.arrow a b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) := by
  induction h with
  | single hs => rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | @tail c d _ hcd ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

private lemma transGen_discriminatingNonColliderMAG {a b : Fin 4}
    (h : TransGen discriminatingNonColliderMAG.arrow a b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
  induction h with
  | single hs => rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | @tail c d _ hcd ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

private lemma isAncestral_discriminatingColliderMAG :
    discriminatingColliderMAG.IsAncestral := by
  refine ⟨fun v hv ↦ ?_, fun u v harc hanc ↦ ?_⟩
  · rcases transGen_discriminatingColliderMAG hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
  · rcases transGen_discriminatingColliderMAG (mem_ancestors_iff.mp hanc) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at harc

private lemma isAncestral_discriminatingNonColliderMAG :
    discriminatingNonColliderMAG.IsAncestral := by
  refine ⟨fun v hv ↦ ?_, fun u v harc hanc ↦ ?_⟩
  · rcases transGen_discriminatingNonColliderMAG hv with
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
  · rcases transGen_discriminatingNonColliderMAG (mem_ancestors_iff.mp hanc) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at harc

private lemma skeleton_discriminatingMAG_eq :
    discriminatingColliderMAG.skeleton = discriminatingNonColliderMAG.skeleton := by
  ext u v; fin_cases u <;> fin_cases v <;> simp

private lemma mSeparated_helper_02 {G : DirectedMixedGraph (Fin 4)}
    (h0_adj : ∀ u : Fin 4, G.skeleton.Adj 0 u ↔ u = 1)
    (h1_adj : ∀ u : Fin 4, G.skeleton.Adj 1 u ↔ u = 0 ∨ u = 2 ∨ u = 3)
    (h3_adj : ∀ u : Fin 4, G.skeleton.Adj 3 u ↔ u = 1 ∨ u = 2)
    (hh01 : G.HasHead 0 1) (hh21 : G.HasHead 2 1)
    (hh13 : G.HasHead 1 3) (hh23 : G.HasHead 2 3)
    (hanc : G.ancestorsPair 0 2 = ∅) :
    G.MSeparated {0} {2} (G.ancestorsPair 0 2) := by
  rw [mSeparated_iff, hanc]
  rintro a ha b hb p hp_path ⟨-, -, hconn⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  have hlen : 1 ≤ p.length := Nat.pos_of_ne_zero fun h0 ↦ by
    have := p.eq_of_length_eq_zero h0; contradiction
  have hp1_eq : p.getVert 1 = 1 :=
    (h0_adj _).mp (by simpa using p.adj_getVert_succ (i := 0) (by omega))
  have hlen2 : 2 ≤ p.length := by
    by_contra hlt2; have h1 : p.length = 1 := by omega
    have h1_eq : p.getVert 1 = 2 := by simpa [h1] using p.getVert_length
    exact absurd (hp1_eq.symm.trans h1_eq) (by decide)
  have hp2_ne0 : p.getVert 2 ≠ 0 := fun h0 ↦
    path_getVert_ne hp_path (by omega) (Nat.zero_le _) (by omega) (h0.trans p.getVert_zero.symm)
  rcases (h1_adj _).mp (by simpa [hp1_eq] using p.adj_getVert_succ (i := 1) (by omega)) with
    h20 | h22 | h23
  · exact hp2_ne0 h20
  · have hcol1 := (hconn 0 (by omega)).1
    rw [SimpleGraph.Walk.getVert_zero, show (0 : ℕ) + 1 = 1 by omega,
      show (0 : ℕ) + 2 = 2 by omega, hp1_eq, h22] at hcol1
    exact absurd (hcol1 ⟨hh01, hh21⟩) (by simp)
  · have hlen3 : 3 ≤ p.length := by
      by_contra hlt3; have h2 : p.length = 2 := by omega
      have h2_eq : p.getVert 2 = 2 := by simpa [h2] using p.getVert_length
      exact absurd (h23.symm.trans h2_eq) (by decide)
    have hp3_ne1 : p.getVert 3 ≠ 1 := fun h1 ↦
      path_getVert_ne hp_path (by omega) (by omega) (by omega) (h1.trans hp1_eq.symm)
    have hp3_eq : p.getVert 3 = 2 := ((h3_adj _).mp
      (by simpa [h23] using p.adj_getVert_succ (i := 2) (by omega))).resolve_left hp3_ne1
    have hcol2 := (hconn 1 (by omega)).1
    rw [show (1 : ℕ) + 1 = 2 by omega, show (1 : ℕ) + 2 = 3 by omega,
      hp1_eq, h23, hp3_eq] at hcol2
    exact absurd (hcol2 ⟨hh13, hh23⟩) (by simp)

private lemma mSeparated_helper_03 {G : DirectedMixedGraph (Fin 4)}
    (h0_adj : ∀ u : Fin 4, G.skeleton.Adj 0 u ↔ u = 1)
    (h1_adj : ∀ u : Fin 4, G.skeleton.Adj 1 u ↔ u = 0 ∨ u = 2 ∨ u = 3)
    (h2_adj : ∀ u : Fin 4, G.skeleton.Adj 2 u ↔ u = 1 ∨ u = 3)
    (hnh31 : ¬ G.HasHead 3 1) (hmem1 : (1 : Fin 4) ∈ G.ancestorsPair 0 3)
    (hmid : ∀ {p : G.skeleton.Walk 0 3}, p.IsPath → 3 ≤ p.length →
      p.getVert 1 = 1 → p.getVert 2 = 2 → p.getVert 3 = 3 →
      ¬ G.IsConnectingWalk (G.ancestorsPair 0 3) p) :
    G.MSeparated {0} {3} (G.ancestorsPair 0 3) := by
  rw [mSeparated_iff]; rintro a ha b hb p hp_path hconn
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  have hlen : 1 ≤ p.length := Nat.pos_of_ne_zero fun h0 ↦ by
    have := p.eq_of_length_eq_zero h0; contradiction
  have hp1_eq : p.getVert 1 = 1 :=
    (h0_adj _).mp (by simpa using p.adj_getVert_succ (i := 0) (by omega))
  have hlen_ge3 : 3 ≤ p.length := by
    by_contra hlt3
    have hlen2 : p.length = 2 := by
      rcases eq_or_lt_of_le hlen with h1 | h2
      · have hadj := p.adj_getVert_succ (i := 0) (by omega)
        rw [SimpleGraph.Walk.getVert_zero, show (0 : ℕ) + 1 = p.length by omega,
          SimpleGraph.Walk.getVert_length] at hadj
        exact absurd ((h0_adj 3).mp hadj) (by decide)
      · omega
    have hnon := (hconn.2.2 0 (by omega)).2
    rw [SimpleGraph.Walk.getVert_zero, show (0 : ℕ) + 1 = 1 by omega,
      show (0 : ℕ) + 2 = 2 by omega, show (2 : ℕ) = p.length by omega,
      SimpleGraph.Walk.getVert_length, hp1_eq] at hnon
    exact hnon (fun h ↦ hnh31 h.2) hmem1
  have hp2_ne0 : p.getVert 2 ≠ 0 := fun h0 ↦
    path_getVert_ne hp_path (by omega) (Nat.zero_le _) (by omega) (h0.trans p.getVert_zero.symm)
  have hp2_ne3 : p.getVert 2 ≠ 3 := fun h3 ↦ by
    have hnon := (hconn.2.2 0 (by omega)).2
    rw [SimpleGraph.Walk.getVert_zero, show (0 : ℕ) + 1 = 1 by omega,
      show (0 : ℕ) + 2 = 2 by omega, hp1_eq, h3] at hnon
    exact hnon (fun h ↦ hnh31 h.2) hmem1
  have hp2_eq : p.getVert 2 = 2 := by
    have hadj : G.skeleton.Adj 1 (p.getVert 2) := by
      simpa [hp1_eq] using p.adj_getVert_succ (i := 1) (by omega)
    rcases (h1_adj _).mp hadj with h0 | h2 | h3
    exacts [(hp2_ne0 h0).elim, h2, (hp2_ne3 h3).elim]
  have hp3_ne1 : p.getVert 3 ≠ 1 := fun h1 ↦
    path_getVert_ne hp_path (by omega) (by omega) (by omega) (h1.trans hp1_eq.symm)
  have hp3_eq : p.getVert 3 = 3 := by
    have hadj : G.skeleton.Adj 2 (p.getVert 3) := by
      simpa [hp2_eq] using p.adj_getVert_succ (i := 2) (by omega)
    rcases (h2_adj _).mp hadj with h1 | h3
    exacts [(hp3_ne1 h1).elim, h3]
  exact hmid hp_path hlen_ge3 hp1_eq hp2_eq hp3_eq hconn

private lemma isMaximal_discriminatingColliderMAG : discriminatingColliderMAG.IsMaximal := by
  rw [isAncestral_discriminatingColliderMAG.isMaximal_iff_mSeparated_ancestorsPair]
  intro i j hij hnadj
  have hpair : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> simp at hij hnadj ⊢
  have hanc02 : discriminatingColliderMAG.ancestorsPair 0 2 = ∅ := by
    ext x; simp only [mem_ancestorsPair_iff, mem_ancestors_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (h0 | h2) _ _
    · rcases transGen_discriminatingColliderMAG h0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
    · rcases transGen_discriminatingColliderMAG h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  have hmsep_02 := mSeparated_helper_02 (fun u ↦ by fin_cases u <;> simp)
    (fun u ↦ by fin_cases u <;> simp) (fun u ↦ by fin_cases u <;> simp)
    (by simp) (by simp) (by simp) (by simp) hanc02
  have hmem1 : (1 : Fin 4) ∈ discriminatingColliderMAG.ancestorsPair 0 3 := by
    rw [mem_ancestorsPair_iff]
    exact ⟨.inr (mem_ancestors_iff.mpr (.single (by simp))), by decide, by decide⟩
  have hanc2 : (2 : Fin 4) ∉ discriminatingColliderMAG.ancestralHull
      (discriminatingColliderMAG.ancestorsPair 0 3) := by
    rintro (h2 | ⟨v, -, htr2⟩)
    · rw [mem_ancestorsPair_iff] at h2
      rcases h2.1 with h0 | h3
      · rcases transGen_discriminatingColliderMAG (mem_ancestors_iff.mp h0) with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      · rcases transGen_discriminatingColliderMAG (mem_ancestors_iff.mp h3) with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · rcases transGen_discriminatingColliderMAG htr2 with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  have hmsep_03 := mSeparated_helper_03 (fun u ↦ by fin_cases u <;> simp)
    (fun u ↦ by fin_cases u <;> simp) (fun u ↦ by fin_cases u <;> simp) (by simp) hmem1
    fun _ _ h1 h2 hp3 hconn ↦ by
      have hcol2 := (hconn.2.2 1 (by omega)).1
      rw [show (1 : ℕ) + 1 = 2 by omega, show (1 : ℕ) + 2 = 3 by omega, h1, h2, hp3] at hcol2
      exact hanc2 (hcol2 ⟨by simp, by simp⟩)
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hmsep_02, by rw [ancestorsPair_comm]; exact hmsep_02.symm,
    hmsep_03, by rw [ancestorsPair_comm]; exact hmsep_03.symm]

private lemma isMaximal_discriminatingNonColliderMAG :
    discriminatingNonColliderMAG.IsMaximal := by
  rw [isAncestral_discriminatingNonColliderMAG.isMaximal_iff_mSeparated_ancestorsPair]
  intro i j hij hnadj
  have hpair : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> simp at hij hnadj ⊢
  have hanc02 : discriminatingNonColliderMAG.ancestorsPair 0 2 = ∅ := by
    ext x; simp only [mem_ancestorsPair_iff, mem_ancestors_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (h0 | h2) _ _
    · rcases transGen_discriminatingNonColliderMAG h0 with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
    · rcases transGen_discriminatingNonColliderMAG h2 with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  have hmsep_02 := mSeparated_helper_02 (fun u ↦ by fin_cases u <;> simp)
    (fun u ↦ by fin_cases u <;> simp) (fun u ↦ by fin_cases u <;> simp)
    (by simp) (by simp) (by simp) (by simp) hanc02
  have hmem1 : (1 : Fin 4) ∈ discriminatingNonColliderMAG.ancestorsPair 0 3 := by
    rw [mem_ancestorsPair_iff]
    exact ⟨.inr (mem_ancestors_iff.mpr (.single (by simp))), by decide, by decide⟩
  have hmem2 : (2 : Fin 4) ∈ discriminatingNonColliderMAG.ancestorsPair 0 3 := by
    rw [mem_ancestorsPair_iff]
    exact ⟨.inr (mem_ancestors_iff.mpr (.single (by simp))), by decide, by decide⟩
  have hmsep_03 := mSeparated_helper_03 (fun u ↦ by fin_cases u <;> simp)
    (fun u ↦ by fin_cases u <;> simp) (fun u ↦ by fin_cases u <;> simp) (by simp) hmem1
    fun _ _ h1 h2 hp3 hconn ↦ by
      have hnon2 := (hconn.2.2 1 (by omega)).2
      rw [show (1 : ℕ) + 1 = 2 by omega, show (1 : ℕ) + 2 = 3 by omega, h1, h2, hp3] at hnon2
      exact hnon2 (fun h ↦ by simp at h) hmem2
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hmsep_02, by rw [ancestorsPair_comm]; exact hmsep_02.symm,
    hmsep_03, by rw [ancestorsPair_comm]; exact hmsep_03.symm]

/-- **Four-vertex discriminating-path separation witness**: `discriminatingColliderMAG` and
`discriminatingNonColliderMAG` are maximal directed ancestral graphs on `Fin 4` with identical
skeletons and identical unshielded colliders, yet `⟨0, 1, 2, 3⟩` is a common discriminating path
for `2` on which `2` is a collider in `discriminatingColliderMAG` and a non-collider in
`discriminatingNonColliderMAG`, so the two graphs are not Markov equivalent. -/
theorem discriminatingPath_fourVertex_witness :
    let G₁ := discriminatingColliderMAG
    let G₂ := discriminatingNonColliderMAG
    G₁.IsAncestral ∧ G₁.IsMaximal ∧ G₂.IsAncestral ∧ G₂.IsMaximal ∧
      G₁.skeleton = G₂.skeleton ∧
      (∀ i k j : Fin 4, G₁.IsUnshieldedCollider i k j ↔ G₂.IsUnshieldedCollider i k j) ∧
      ∃ (p₁ : G₁.skeleton.Walk 0 3) (p₂ : G₂.skeleton.Walk 0 3),
        p₁.support = [0, 1, 2, 3] ∧ p₂.support = [0, 1, 2, 3] ∧
          G₁.IsDiscriminatingPath p₁ 2 ∧ G₂.IsDiscriminatingPath p₂ 2 ∧
          G₁.IsCollider (p₁.getVert 1) 2 3 ∧ ¬ G₂.IsCollider (p₂.getVert 1) 2 3 ∧
          ¬ G₁.MarkovEquiv G₂ := by
  intro G₁ G₂
  have hG₁ := isAncestral_discriminatingColliderMAG
  have hMG₁ := isMaximal_discriminatingColliderMAG
  have hG₂ := isAncestral_discriminatingNonColliderMAG
  have hMG₂ := isMaximal_discriminatingNonColliderMAG
  have hsk := skeleton_discriminatingMAG_eq
  have huc : ∀ i k j : Fin 4, G₁.IsUnshieldedCollider i k j ↔ G₂.IsUnshieldedCollider i k j := by
    intro i k j; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [G₁, G₂]
  let p₁ : G₁.skeleton.Walk 0 3 := .cons (by simp [G₁] : G₁.skeleton.Adj 0 1)
    (.cons (by simp [G₁] : G₁.skeleton.Adj 1 2) (.cons (by simp [G₁] : G₁.skeleton.Adj 2 3) .nil))
  let p₂ : G₂.skeleton.Walk 0 3 := .cons (by simp [G₂] : G₂.skeleton.Adj 0 1)
    (.cons (by simp [G₂] : G₂.skeleton.Adj 1 2) (.cons (by simp [G₂] : G₂.skeleton.Adj 2 3) .nil))
  have hp₁_disc : G₁.IsDiscriminatingPath p₁ 2 := by
    refine isDiscriminatingPath_iff.mpr ⟨by rw [SimpleGraph.Walk.isPath_def]; simp [p₁],
      by simp [p₁], by simp [G₁], by simp [p₁], fun s hs0 hs1 ↦ ?_⟩
    change 0 < s at hs0; change s + 1 < 3 at hs1; obtain rfl : s = 1 := by omega
    exact ⟨by simp [G₁, p₁], by simp [G₁, p₁]⟩
  have hp₂_disc : G₂.IsDiscriminatingPath p₂ 2 := by
    refine isDiscriminatingPath_iff.mpr ⟨by rw [SimpleGraph.Walk.isPath_def]; simp [p₂],
      by simp [p₂], by simp [G₂], by simp [p₂], fun s hs0 hs1 ↦ ?_⟩
    change 0 < s at hs0; change s + 1 < 3 at hs1; obtain rfl : s = 1 := by omega
    exact ⟨by simp [G₂, p₂], by simp [G₂, p₂]⟩
  have hcol₁ : G₁.IsCollider (p₁.getVert 1) 2 3 := by simp [G₁, p₁]
  have hncol₂ : ¬ G₂.IsCollider (p₂.getVert 1) 2 3 := by simp [G₂, p₂]
  have hnot_me : ¬ G₁.MarkovEquiv G₂ := fun hme ↦ by
    have hiff := hG₁.discriminatingPath_isCollider_iff_of_markovEquiv hMG₁ hG₂ hMG₂ hme
      (show p₁.support = p₂.support by simp [p₁, p₂]) (k := 2) hp₁_disc hp₂_disc
    exact hncol₂ (hiff.mp hcol₁)
  exact ⟨hG₁, hMG₁, hG₂, hMG₂, hsk, huc, p₁, p₂, by simp [p₁], by simp [p₂],
    hp₁_disc, hp₂_disc, hcol₁, hncol₂, hnot_me⟩
end DiscriminatingWitness
end DirectedMixedGraph
end ProbabilityTheory
