module

public import PaperLib.Probability.AncestralGraph.Basic
public import PaperLib.Probability.AncestralGraph.Defs
public import PaperLib.Probability.AncestralGraph.MinimalCollider

import PaperLib.Probability.AncestralGraph.OrderedStability
import PaperLib.Probability.GraphicalModel.MarkovRandomField

/-!
# Markov Equivalence of Maximal Ancestral Graphs and Directed Acyclic Graphs

Sufficiency of the Zhao–Zheng–Liu minimal-collider-path criterion
(`IsAncestral.markovEquiv_iff_minimalColliderSupport`) and Spirtes–Richardson discriminating-path
criterion (`IsAncestral.markovEquiv_iff_discriminatingPath`) for Markov equivalence (`MarkovEquiv`)
of finite maximal directed ancestral graphs, together with the DAG collider-walk bound
(`IsDAG.length_le_two_of_isColliderWalk`), Verma–Pearl DAG Markov equivalence criterion
(`IsDAG.markovEquiv_iff_skeleton_and_unshieldedCollider`), and the three-vertex DAG witnesses
(`vermaPearlChainDAG`, `vermaPearlForkDAG`, `vermaPearlColliderDAG`,
`vermaPearl_threeVertex_witness`).

Proofs rely only on standard Lean axioms.

## Main declarations

- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.markovEquiv_iff_minimalColliderSupport`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.markovEquiv_iff_discriminatingPath`
- `ProbabilityTheory.DirectedMixedGraph.IsDAG.length_le_two_of_isColliderWalk`,
  `ProbabilityTheory.DirectedMixedGraph.IsDAG.markovEquiv_iff_skeleton_and_unshieldedCollider`
- `ProbabilityTheory.DirectedMixedGraph.vermaPearlChainDAG`,
  `ProbabilityTheory.DirectedMixedGraph.vermaPearlForkDAG`,
  `ProbabilityTheory.DirectedMixedGraph.vermaPearlColliderDAG`,
  `ProbabilityTheory.DirectedMixedGraph.vermaPearl_threeVertex_witness`
-/

public section

open Function Relation
open scoped BigOperators

namespace ProbabilityTheory

namespace DirectedMixedGraph

/-! ### 1. Collider-Walk Splicing, Ancestral Pushing, and Zhao–Zheng–Liu Sufficiency -/

section Sufficiency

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

private lemma map_skelHom_interiorVerts {G H : DirectedMixedGraph V}
    (hsk : G.skeleton = H.skeleton) {u v : V} (w : G.skeleton.Walk u v) :
    interiorVerts (w.map (skelHom hsk)) = interiorVerts w := by
  ext x; simp only [mem_interiorVerts_iff, SimpleGraph.Walk.length_map, map_skelHom_getVert]

private lemma path_getVert_ne {S : SimpleGraph V} {u v : V} {p : S.Walk u v} (hp : p.IsPath)
    {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length) (hne : a ≠ b) :
    p.getVert a ≠ p.getVert b := fun heq ↦
  hne (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; exact ha)
    (by rw [Set.mem_ofPred_eq]; exact hb) heq)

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
        exact mem_interiorVerts_iff.mpr ⟨b + (k + 1 - a) - 1, by omega, by congr 1; omega⟩
    obtain ⟨p, hp, hp_sub⟩ := ih w'.length hw'_len w' rfl hw'_col
    exact ⟨p, hp, hp_sub.trans hsub⟩

private lemma exists_minimalColliderPath_in_set [Finite V] {G : DirectedMixedGraph V}
    {W : Set V} {a b : V} (hnadj : ¬ G.skeleton.Adj a b) {p : G.skeleton.Walk a b}
    (hp : G.IsColliderPath p) (hpW : interiorVerts p ⊆ W) :
    ∃ q : G.skeleton.Walk a b, G.IsMinimalColliderPath q ∧ interiorVerts q ⊆ W := by
  classical
  have hfin : ∀ q : G.skeleton.Walk a b, (interiorVerts q).Finite := fun q ↦ Set.toFinite _
  have hex : ∃ n : ℕ, ∃ q : G.skeleton.Walk a b,
      G.IsColliderPath q ∧ interiorVerts q ⊆ W ∧ (interiorVerts q).ncard = n :=
    ⟨(interiorVerts p).ncard, p, hp, hpW, rfl⟩
  obtain ⟨q, hq_col, hqW, hq_card⟩ := Nat.find_spec hex
  refine ⟨q, isMinimalColliderPath_iff.mpr ⟨hnadj, hq_col, ?_⟩, hqW⟩
  rintro ⟨q', hq'_col, hssub⟩
  exact Nat.find_min hex (hq_card ▸ Set.ncard_lt_ncard hssub (hfin q))
    ⟨q', hq'_col, hssub.1.trans hqW, rfl⟩

private lemma minimalColliderPath_map_of_support {G H : DirectedMixedGraph V}
    (hsk : G.skeleton = H.skeleton)
    (hmcs : ∀ L : List V, G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L)
    {i j : V} {p : G.skeleton.Walk i j} (hp : G.IsMinimalColliderPath p) :
    H.IsMinimalColliderPath (p.map (skelHom hsk)) := by
  have hH := (hmcs p.support).mp (hasMinimalColliderSupport_iff.mpr ⟨i, j, p, rfl, hp⟩)
  obtain ⟨i', j', q, hq_sup, hq_min⟩ := hasMinimalColliderSupport_iff.mp hH
  have h0 : 0 < q.support.length := by rw [hq_sup]; simp
  have hi_eq : i' = i := by
    have hopt := congrArg (fun L : List V ↦ L[0]?) hq_sup
    rw [List.getElem?_eq_getElem h0, q.support_getElem_eq_getVert h0,
      SimpleGraph.Walk.getVert_zero] at hopt
    have h0p : 0 < p.support.length := by simp
    rw [List.getElem?_eq_getElem h0p, p.support_getElem_eq_getVert h0p,
      SimpleGraph.Walk.getVert_zero, Option.some.injEq] at hopt
    exact hopt
  have hlen : q.length = p.length := by
    have := congrArg List.length hq_sup; have := q.length_support; have := p.length_support
    omega
  have hl : q.length < q.support.length := by have := q.length_support; omega
  have hj_eq : j' = j := by
    have hopt := congrArg (fun L : List V ↦ L[q.length]?) hq_sup
    rw [List.getElem?_eq_getElem hl, q.support_getElem_eq_getVert hl,
      SimpleGraph.Walk.getVert_length] at hopt
    have hlp : p.length < p.support.length := by have := p.length_support; omega
    rw [hlen, List.getElem?_eq_getElem hlp, p.support_getElem_eq_getVert hlp,
      SimpleGraph.Walk.getVert_length, Option.some.injEq] at hopt
    exact hopt
  subst hi_eq hj_eq
  have heq : p.map (skelHom hsk) = q :=
    SimpleGraph.Walk.ext_support ((map_skelHom_support hsk p).trans hq_sup.symm)
  exact heq ▸ hq_min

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
  have hlen := subwalk_length p hab hb
  have hslen := (subwalk p hab).length_support
  rw [subwalk_getVert p hab (by omega), subwalk_getVert p hab (by omega)] at heq
  exact Fin.ext <| by_contra fun hne : x ≠ y ↦
    path_getVert_ne hp (by omega) (by omega) (by omega) heq

private lemma subwalk_support_eq_map_skelHom {G H : DirectedMixedGraph V}
    (hsk : G.skeleton = H.skeleton) {u v : V} (p : G.skeleton.Walk u v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) :
    (subwalk p hab).support =
      ((subwalk (p.map (skelHom hsk)) hab).copy
        (map_skelHom_getVert hsk p a) (map_skelHom_getVert hsk p b)).support := by
  rw [SimpleGraph.Walk.support_copy]
  have h1 := subwalk_length p hab hb
  have h2 := subwalk_length (p.map (skelHom hsk)) hab
    (by rw [SimpleGraph.Walk.length_map]; exact hb)
  have hs1 := (subwalk p hab).length_support
  have hs2 := (subwalk (p.map (skelHom hsk)) hab).length_support
  refine List.ext_getElem (by omega) fun r hr1 hr2 ↦ ?_
  rw [(subwalk p hab).support_getElem_eq_getVert hr1,
    (subwalk (p.map (skelHom hsk)) hab).support_getElem_eq_getVert hr2,
    subwalk_getVert p hab (by omega), subwalk_getVert (p.map (skelHom hsk)) hab (by omega),
    map_skelHom_getVert]

private inductive RelIterate (r : V → V → Prop) : ℕ → V → V → Prop
  | refl (x : V) : RelIterate r 0 x x
  | step {n : ℕ} {x y z : V} : r x y → RelIterate r n y z → RelIterate r (n + 1) x z

private lemma relIterate_trans {r : V → V → Prop} {m n : ℕ} {x y z : V}
    (h1 : RelIterate r m x y) (h2 : RelIterate r n y z) : RelIterate r (m + n) x z := by
  induction h1 with
  | refl _ => simpa using h2
  | step hxy _ ih => rw [Nat.add_right_comm]; exact .step hxy (ih h2)

private noncomputable def distToSet (G : DirectedMixedGraph V) (U : Set V) (x : V) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ U, RelIterate G.arrow d x u}

private lemma exists_iterate_mem_of_mem_ancestralHull {G : DirectedMixedGraph V} {U : Set V}
    {x : V} (hx : x ∈ G.ancestralHull U) : ∃ d : ℕ, ∃ u ∈ U, RelIterate G.arrow d x u := by
  rcases mem_ancestralHull_iff.mp hx with hxU | ⟨u, huU, htr⟩
  · exact ⟨0, x, hxU, .refl x⟩
  · suffices ∀ a : V, TransGen G.arrow a u → ∃ d : ℕ, ∃ v ∈ U, RelIterate G.arrow d a v from
      this x htr
    intro a ha
    induction ha using TransGen.head_induction_on with
    | single harr => exact ⟨1, _, huU, .step harr (.refl _)⟩
    | head harr _ ih =>
      obtain ⟨d, v, hvU, hdv⟩ := ih
      exact ⟨d + 1, v, hvU, .step harr hdv⟩

private lemma mem_ancestralHull_of_iterate {G : DirectedMixedGraph V} {U : Set V} {x : V}
    {d : ℕ} {u : V} (hu : u ∈ U) (hiter : RelIterate G.arrow d x u) :
    x ∈ G.ancestralHull U := by
  induction hiter with
  | refl _ => exact G.subset_ancestralHull U hu
  | step hxy _ ih => exact G.mem_ancestralHull_of_arrow hxy (ih hu)

private lemma distToSet_eq_zero_iff {G : DirectedMixedGraph V} {U : Set V} {x : V}
    (hx : x ∈ G.ancestralHull U) : G.distToSet U x = 0 ↔ x ∈ U := by
  have hne : ({d : ℕ | ∃ u ∈ U, RelIterate G.arrow d x u}).Nonempty :=
    exists_iterate_mem_of_mem_ancestralHull hx
  refine ⟨fun h0 ↦ ?_, fun hxU ↦
    Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {d | ∃ u ∈ U, RelIterate G.arrow d x u})
      ⟨x, hxU, .refl x⟩)⟩
  have hmem : ∃ u ∈ U, RelIterate G.arrow (G.distToSet U x) x u := Nat.sInf_mem hne
  obtain ⟨u, huU, hiter⟩ := h0 ▸ hmem
  cases hiter
  exact huU

private lemma iterate_seq_of_fn {G : DirectedMixedGraph V} {z : ℕ → V} {m : ℕ}
    (hzarr : ∀ t, t < m → G.arrow (z t) (z (t + 1))) :
    ∀ s ≤ m, RelIterate G.arrow s (z 0) (z s) := by
  intro s hs; induction s with
  | zero => exact .refl (z 0)
  | succ s ih =>
    exact relIterate_trans (ih (by omega)) (.step (hzarr s (by omega)) (.refl _))

private lemma exists_step_distToSet {G H : DirectedMixedGraph V} (hG : G.IsAncestral)
    (hsk : G.skeleton = H.skeleton)
    (huc : ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j)
    {U : Set V} (hU : H.IsAncestralSet U) {x : V} (hxW : x ∈ G.ancestralHull U)
    (hxU : x ∉ U) :
    ∃ w ∈ G.ancestralHull U, G.arrow x w ∧ G.distToSet U w < G.distToSet U x ∧
      H.HasHead w x := by
  classical
  have hne_set : ({d : ℕ | ∃ u ∈ U, RelIterate G.arrow d x u}).Nonempty :=
    exists_iterate_mem_of_mem_ancestralHull hxW
  let d := G.distToSet U x
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ hxU ((distToSet_eq_zero_iff hxW).mp h0)
  obtain ⟨u_end, hu_end, hiter_end⟩ := Nat.sInf_mem hne_set
  change RelIterate G.arrow d x u_end at hiter_end
  have hex_seq : ∃ z : ℕ → V, z 0 = x ∧ z d ∈ U ∧
      (∀ t < d, G.arrow (z t) (z (t + 1))) ∧
      (∀ t ≤ d, RelIterate G.arrow (d - t) (z t) u_end) := by
    suffices ∀ m ≤ d, ∀ y : V, RelIterate G.arrow m y u_end →
        ∃ f : ℕ → V, f 0 = y ∧ f m = u_end ∧ (∀ t < m, G.arrow (f t) (f (t + 1))) ∧
          (∀ t ≤ m, RelIterate G.arrow (m - t) (f t) u_end) by
      obtain ⟨z, hz0, hzd, hzarr, hziter⟩ := this d le_rfl x hiter_end
      exact ⟨z, hz0, hzd ▸ hu_end, hzarr, hziter⟩
    intro m; induction m with
    | zero =>
      intro _ y hy
      have hy_eq : y = u_end := by cases hy; rfl
      exact ⟨fun _ ↦ y, rfl, hy_eq, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, fun t ht ↦ by
        obtain rfl : t = 0 := by omega
        exact hy_eq ▸ .refl y⟩
    | succ m ih =>
      intro hm y hy
      cases hy with
      | step hyy' hy'u =>
        obtain ⟨f, hf0, hfm, hfarr, hfiter⟩ := ih (by omega) _ hy'u
        refine ⟨fun t ↦ if t = 0 then y else f (t - 1), rfl, by simp [hfm], fun t ht ↦ ?_,
          fun t ht ↦ ?_⟩
        · rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
          · simp [hf0, hyy']
          · have ht1 : t + 1 - 1 = t := by omega
            have ht2 : t - 1 + 1 = t := by omega
            simp only [Nat.ne_of_gt ht_pos, ↓reduceIte, Nat.succ_ne_zero, ht1]
            simpa [ht2] using hfarr (t - 1) (by omega)
        · rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
          · exact .step hyy' hy'u
          · simp only [Nat.ne_of_gt ht_pos, ↓reduceIte, show m + 1 - t = m - (t - 1) by omega]
            exact hfiter (t - 1) (by omega)
  obtain ⟨z, hz0, hzd, hzarr, hziter⟩ := hex_seq
  have hz_not_U : ∀ t < d, z t ∉ U := fun t ht hzU ↦ by
    have hiter_t := hz0 ▸ iterate_seq_of_fn hzarr t (by omega)
    have hle : d ≤ t := Nat.sInf_le ⟨z t, hzU, hiter_t⟩
    omega
  have hnot_adj : ∀ t, t + 1 < d → ¬ G.skeleton.Adj (z t) (z (t + 2)) := fun t ht hadj ↦ by
    rcases (G.skeleton_adj _ _).mp hadj with harr | harr_rev | harc
    · have hiter1 := hz0 ▸ iterate_seq_of_fn hzarr t (by omega)
      have hiter2 := hziter (t + 2) (by omega)
      have htot := relIterate_trans hiter1 (.step harr hiter2)
      rw [show t + (d - (t + 2) + 1) = d - 1 by omega] at htot
      have hle : d ≤ d - 1 := Nat.sInf_le ⟨u_end, hu_end, htot⟩
      omega
    · have htr : TransGen G.arrow (z t) (z (t + 2)) :=
        .tail (.single (hzarr t (by omega))) (hzarr (t + 1) (by omega))
      exact hG.isAcyclic (z t) (htr.tail harr_rev)
    · have htr : TransGen G.arrow (z t) (z (t + 2)) :=
        .tail (.single (hzarr t (by omega))) (hzarr (t + 1) (by omega))
      exact hG.2 harc (mem_ancestors_iff.mpr htr)
  have hrevH : ∀ k < d, H.HasHead (z (d - k)) (z (d - k - 1)) := by
    intro k; induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have hadjH : H.skeleton.Adj (z d) (z (d - 1)) :=
        hsk ▸ (G.skeleton_adj _ _).mpr (.inr (.inl (by
          simpa [show d - 1 + 1 = d by omega] using hzarr (d - 1) (by omega))))
      by_contra hnh
      exact hz_not_U (d - 1) (by omega)
        (isAncestralSet_iff.mp hU (arrow_of_skeleton_adj_of_not_hasHead hadjH hnh) hzd)
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      let t := d - (k + 1) - 1
      have ht_eq : d - k - 1 = t + 1 := by omega
      have ht2_eq : d - k = t + 2 := by omega
      rw [ht_eq, ht2_eq] at ih'
      rw [show d - (k + 1) = t + 1 by omega]
      change H.HasHead (z (t + 1)) (z t)
      have hadj1H : H.skeleton.Adj (z t) (z (t + 1)) :=
        hsk ▸ (G.skeleton_adj _ _).mpr (.inl (hzarr t (by omega)))
      have hadj2H : H.skeleton.Adj (z (t + 1)) (z (t + 2)) :=
        hsk ▸ (G.skeleton_adj _ _).mpr (.inl (hzarr (t + 1) (by omega)))
      have hnadjH : ¬ H.skeleton.Adj (z t) (z (t + 2)) := hsk ▸ hnot_adj t (by omega)
      have hneH : z t ≠ z (t + 2) := fun heq ↦
        hG.isAcyclic (z t)
          (.tail (.single (hzarr t (by omega))) (heq ▸ hzarr (t + 1) (by omega)))
      by_contra hnh
      have hhh_H : H.HasHead (z t) (z (t + 1)) :=
        .inl (arrow_of_skeleton_adj_of_not_hasHead hadj1H.symm hnh)
      have hucH : H.IsUnshieldedCollider (z t) (z (t + 1)) (z (t + 2)) :=
        isUnshieldedCollider_iff.mpr
          ⟨isVConfig_iff.mpr ⟨hneH, hadj1H, hadj2H, hnadjH⟩,
            isCollider_iff.mpr ⟨hhh_H, ih', hneH⟩⟩
      have hucG := (huc _ _ _).mpr hucH
      exact not_hasHead_of_arrow (hzarr (t + 1) (by omega))
        (isCollider_iff.mp (isUnshieldedCollider_iff.mp hucG).2).2.1
  have hhead_10 := hrevH (d - 1) (by omega)
  rw [show d - (d - 1) = 1 by omega, show 1 - 1 = 0 by omega, hz0] at hhead_10
  have hwW : z 1 ∈ G.ancestralHull U :=
    mem_ancestralHull_of_iterate hu_end (hziter 1 hd_pos)
  have hdist_w : G.distToSet U (z 1) < G.distToSet U x := by
    have hle : G.distToSet U (z 1) ≤ d - 1 :=
      Nat.sInf_le ⟨u_end, hu_end, hziter 1 hd_pos⟩
    omega
  exact ⟨z 1, hwW, hz0 ▸ hzarr 0 hd_pos, hdist_w, hhead_10⟩

private lemma find_shortcut_left {G H : DirectedMixedGraph V} (hG : G.IsAncestral)
    (hsk : G.skeleton = H.skeleton)
    (huc : ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j)
    (hdisc : ∀ ⦃i j : V⦄ (p : G.skeleton.Walk i j) (pH : H.skeleton.Walk i j),
      p.support = pH.support → ∀ k : V,
        G.IsDiscriminatingPath p k → H.IsDiscriminatingPath pH k →
          (G.IsCollider (p.getVert (p.length - 2)) k j ↔
            H.IsCollider (pH.getVert (pH.length - 2)) k j))
    {a b : V} {q : G.skeleton.Walk a b} (hq_path : q.IsPath) (hq_G : G.IsColliderWalk q)
    (hq_H : H.IsColliderWalk (q.map (skelHom hsk))) {r_min : ℕ} (hr1 : 1 ≤ r_min)
    (hr2 : r_min < q.length) {w : V} (hw_arr : G.arrow (q.getVert r_min) w)
    (hw_headH : H.HasHead w (q.getVert r_min))
    (hr_min : ∀ r : ℕ, 1 ≤ r → r < r_min →
      ¬ (G.arrow (q.getVert r) w ∧ H.HasHead w (q.getVert r))) :
    ∃ l : ℕ, l < r_min ∧ q.getVert l ≠ w ∧ G.skeleton.Adj (q.getVert l) w ∧
      G.HasHead (q.getVert l) w ∧ (0 < l → G.HasHead w (q.getVert l)) := by
  let qH := q.map (skelHom hsk)
  have hqH_len : qH.length = q.length := SimpleGraph.Walk.length_map _ _
  have hcolG := (isColliderWalk_iff.mp hq_G).2
  have hcolH := (isColliderWalk_iff.mp hq_H).2
  have hstep : ∀ (s : ℕ), s ≤ r_min - 1 →
      (∀ r : ℕ, s < r → r ≤ r_min - 1 → G.arrow (q.getVert r) w ∧ H.arrow (q.getVert r) w) →
      q.getVert s ≠ w ∧ G.skeleton.Adj (q.getVert s) w ∧ G.HasHead (q.getVert s) w ∧
        ((s = 0 ∨ G.HasHead w (q.getVert s)) ∨
          (0 < s ∧ G.arrow (q.getVert s) w ∧ H.arrow (q.getVert s) w)) := by
    intro s hs hchain
    have hh_prevG : G.HasHead (q.getVert s) (q.getVert (s + 1)) := (hcolG s (by omega)).1
    have harr_nextG : G.arrow (q.getVert (s + 1)) w := by
      rcases lt_or_eq_of_le (show s + 1 ≤ r_min by omega) with hlt | heq
      · exact (hchain (s + 1) (by omega) (by omega)).1
      · exact heq ▸ hw_arr
    have hne : q.getVert s ≠ w := fun heq ↦ not_hasHead_of_arrow (heq ▸ harr_nextG) hh_prevG
    have hadj : G.skeleton.Adj (q.getVert s) w := by
      by_contra hnadj
      have hnadjH : ¬ H.skeleton.Adj (q.getVert s) w := hsk ▸ hnadj
      rcases eq_or_lt_of_le hs with rfl | hs_lt
      · have hs1 : r_min - 1 + 1 = r_min := by omega
        have hadj1H : H.skeleton.Adj (q.getVert (r_min - 1)) (q.getVert r_min) := by
          have h := qH.adj_getVert_succ (i := r_min - 1) (by omega)
          rwa [map_skelHom_getVert, map_skelHom_getVert, hs1] at h
        have hadj2H : H.skeleton.Adj (q.getVert r_min) w :=
          hsk ▸ (G.skeleton_adj _ _).mpr (.inl hw_arr)
        have hh1H : H.HasHead (q.getVert (r_min - 1)) (q.getVert r_min) := by
          have hc := (hcolH (r_min - 1) (by rw [hqH_len]; omega)).1
          rwa [map_skelHom_getVert, map_skelHom_getVert, hs1] at hc
        have hucH : H.IsUnshieldedCollider (q.getVert (r_min - 1)) (q.getVert r_min) w :=
          isUnshieldedCollider_iff.mpr
            ⟨isVConfig_iff.mpr ⟨hne, hadj1H, hadj2H, hnadjH⟩,
              isCollider_iff.mpr ⟨hh1H, hw_headH, hne⟩⟩
        have hucG := (huc _ _ _).mpr hucH
        exact not_hasHead_of_arrow hw_arr
          (isCollider_iff.mp (isUnshieldedCollider_iff.mp hucG).2).2.1
      · have hne_mid : ∀ {u : ℕ}, s ≤ u → u ≤ r_min → q.getVert u ≠ w := fun {u} hu1 hu2 heq ↦ by
          rcases lt_or_eq_of_le hu2 with hu_lt | hu_eq
          · have hh := (hcolG u (by omega)).1
            rcases lt_or_eq_of_le (show u + 1 ≤ r_min by omega) with hlt' | heq'
            · exact not_hasHead_of_arrow (heq ▸ (hchain (u + 1) (by omega) (by omega)).1) hh
            · exact not_hasHead_of_arrow (heq ▸ heq' ▸ hw_arr) hh
          · rw [hu_eq] at heq; rw [heq] at hw_arr; exact G.loopless_arrow w hw_arr
        have hadj_rw : G.skeleton.Adj (q.getVert r_min) w := (G.skeleton_adj _ _).mpr (.inl hw_arr)
        let swG := subwalk q (a := s) (b := r_min) (by omega)
        let dpG : G.skeleton.Walk (q.getVert s) w := swG.append (.cons hadj_rw .nil)
        have hswG_len : swG.length = r_min - s := subwalk_length q (by omega) (by omega)
        have hdpG_len : dpG.length = r_min - s + 1 := by simp [dpG, hswG_len]
        have hdpG_get : ∀ m ≤ r_min - s, dpG.getVert m = q.getVert (s + m) := fun m hm ↦ by
          simp only [dpG, SimpleGraph.Walk.getVert_append', hswG_len, hm, ↓reduceIte,
            swG, subwalk_getVert _ _ hm]
        have hdpG_end : dpG.getVert (r_min - s + 1) = w := by
          rw [← hdpG_len, SimpleGraph.Walk.getVert_length]
        have hdpG_path : dpG.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
          intro ⟨x, hx⟩ ⟨y, hy⟩ heq
          simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
          have hx' : x ≤ r_min - s + 1 := by have := dpG.length_support; omega
          have hy' : y ≤ r_min - s + 1 := by have := dpG.length_support; omega
          rcases lt_or_eq_of_le hx' with hx_lt | hx_eq <;>
            rcases lt_or_eq_of_le hy' with hy_lt | hy_eq
          · rw [hdpG_get x (by omega), hdpG_get y (by omega)] at heq
            exact Fin.ext <| by_contra fun hne' : x ≠ y ↦
              path_getVert_ne hq_path (by omega) (by omega) (by omega) heq
          · subst hy_eq; rw [hdpG_get x (by omega), hdpG_end] at heq
            exact (hne_mid (by omega) (by omega) heq).elim
          · subst hx_eq; rw [hdpG_get y (by omega), hdpG_end] at heq
            exact (hne_mid (by omega) (by omega) heq.symm).elim
          · exact Fin.ext (hx_eq.trans hy_eq.symm)
        have hdpG : G.IsDiscriminatingPath dpG (q.getVert r_min) := by
          refine isDiscriminatingPath_iff.mpr ⟨hdpG_path, by omega, hnadj, ?_, fun u hu0 hu1 ↦ ?_⟩
          · rw [hdpG_len, show r_min - s + 1 - 1 = r_min - s by omega,
              hdpG_get (r_min - s) le_rfl]; congr 1; omega
          · rw [hdpG_len] at hu1
            rw [hdpG_get (u - 1) (by omega), hdpG_get u (by omega), hdpG_get (u + 1) (by omega)]
            have hc := hcolG (s + u - 1) (by omega)
            rw [show s + u - 1 + 1 = s + u by omega,
              show s + u - 1 + 2 = s + (u + 1) by omega] at hc
            have hne_u := path_getVert_ne hq_path (a := s + (u - 1)) (b := s + (u + 1))
              (by omega) (by omega) (by omega)
            refine ⟨isCollider_iff.mpr ⟨by simpa [show s + (u - 1) = s + u - 1 by omega] using hc.1,
                hc.2, hne_u⟩, ?_⟩
            exact (hchain (s + u) (by omega) (by omega)).1
        let dpH : H.skeleton.Walk (q.getVert s) w :=
          ((subwalk qH (a := s) (b := r_min) (by omega)).copy
            (map_skelHom_getVert hsk q s) (map_skelHom_getVert hsk q r_min)).append
              (.cons (hsk ▸ hadj_rw) .nil)
        have hdp_sup : dpG.support = dpH.support := by
          simp only [dpG, dpH, SimpleGraph.Walk.support_append,
            SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
          congr 1
          exact subwalk_support_eq_map_skelHom hsk q (by omega) (by omega)
        have hdpH_len : dpH.length = r_min - s + 1 := by
          have := congrArg List.length hdp_sup
          have := dpG.length_support; have := dpH.length_support; omega
        have hdpH_get : ∀ m ≤ r_min - s, dpH.getVert m = q.getVert (s + m) := fun m hm ↦ by
          have hs1 : m < dpG.support.length := by have := dpG.length_support; omega
          have hs2 : m < dpH.support.length := hdp_sup ▸ hs1
          rw [← dpH.support_getElem_eq_getVert hs2]
          have hopt := congrArg (fun L : List V ↦ L[m]?) hdp_sup
          rw [List.getElem?_eq_getElem hs1, List.getElem?_eq_getElem hs2, Option.some.injEq,
            dpG.support_getElem_eq_getVert hs1, hdpG_get m hm] at hopt
          exact hopt.symm
        have hdpH : H.IsDiscriminatingPath dpH (q.getVert r_min) := by
          refine isDiscriminatingPath_iff.mpr ⟨?_, by omega, hnadjH, ?_, fun u hu0 hu1 ↦ ?_⟩
          · rw [SimpleGraph.Walk.isPath_def, ← hdp_sup]
            exact hdpG_path.support_nodup
          · rw [hdpH_len, show r_min - s + 1 - 1 = r_min - s by omega,
              hdpH_get (r_min - s) le_rfl]; congr 1; omega
          · rw [hdpH_len] at hu1
            rw [hdpH_get (u - 1) (by omega), hdpH_get u (by omega), hdpH_get (u + 1) (by omega)]
            have hc := hcolH (s + u - 1) (by rw [hqH_len]; omega)
            rw [map_skelHom_getVert, map_skelHom_getVert, map_skelHom_getVert,
              show s + u - 1 + 1 = s + u by omega,
              show s + u - 1 + 2 = s + (u + 1) by omega] at hc
            have hne_u := path_getVert_ne hq_path (a := s + (u - 1)) (b := s + (u + 1))
              (by omega) (by omega) (by omega)
            exact ⟨isCollider_iff.mpr ⟨by simpa [show s + (u - 1) = s + u - 1 by omega] using hc.1,
                hc.2, hne_u⟩, (hchain (s + u) (by omega) (by omega)).2⟩
        have hcolH_k : H.IsCollider (dpH.getVert (dpH.length - 2)) (q.getVert r_min) w := by
          rw [hdpH_len, show r_min - s + 1 - 2 = r_min - s - 1 by omega,
            hdpH_get (r_min - s - 1) (by omega), show s + (r_min - s - 1) = r_min - 1 by omega]
          have hc := (hcolH (r_min - 1) (by rw [hqH_len]; omega)).1
          rw [map_skelHom_getVert, map_skelHom_getVert,
            show r_min - 1 + 1 = r_min by omega] at hc
          exact isCollider_iff.mpr ⟨hc, hw_headH, hne_mid (by omega) (by omega)⟩
        have hcolG_k := (hdisc dpG dpH hdp_sup (q.getVert r_min) hdpG hdpH).mpr hcolH_k
        exact not_hasHead_of_arrow hw_arr (isCollider_iff.mp hcolG_k).2.1
    have hh_wG : G.HasHead (q.getVert s) w := by
      by_contra hnh
      have harr := arrow_of_skeleton_adj_of_not_hasHead hadj hnh
      exact hG.not_mem_ancestors_of_hasHead hh_prevG
        (mem_ancestors_iff.mpr (.tail (.single harr_nextG) harr))
    refine ⟨hne, hadj, hh_wG, ?_⟩
    by_cases hcond : s = 0 ∨ G.HasHead w (q.getVert s)
    · exact .inl hcond
    · push Not at hcond
      have harrG : G.arrow (q.getVert s) w :=
        hh_wG.resolve_right fun harc ↦ hcond.2 (.inr harc.symm)
      have hnhH : ¬ H.HasHead w (q.getVert s) := fun hhH ↦
        hr_min s (Nat.pos_of_ne_zero hcond.1) (by omega) ⟨harrG, hhH⟩
      have hadjH_sym : H.skeleton.Adj w (q.getVert s) := by
        rw [← hsk]; exact hadj.symm
      have harrH : H.arrow (q.getVert s) w := arrow_of_skeleton_adj_of_not_hasHead hadjH_sym hnhH
      exact .inr ⟨Nat.pos_of_ne_zero hcond.1, harrG, harrH⟩
  suffices ∀ s : ℕ, s ≤ r_min - 1 →
      (∀ r : ℕ, s < r → r ≤ r_min - 1 → G.arrow (q.getVert r) w ∧ H.arrow (q.getVert r) w) →
      ∃ l : ℕ, l ≤ s ∧ q.getVert l ≠ w ∧ G.skeleton.Adj (q.getVert l) w ∧
        G.HasHead (q.getVert l) w ∧ (0 < l → G.HasHead w (q.getVert l)) by
    obtain ⟨l, hl, hne, hadj, hh1, hh2⟩ := this (r_min - 1) le_rfl fun _ h1 h2 ↦ by omega
    exact ⟨l, by omega, hne, hadj, hh1, hh2⟩
  intro s; induction s with
  | zero =>
    intro hs hchain
    obtain ⟨hne, hadj, hh1, hstop⟩ := hstep 0 hs hchain
    refine ⟨0, le_rfl, hne, hadj, hh1, fun h0 ↦ (Nat.not_lt_zero 0 h0).elim⟩
  | succ s ih =>
    intro hs hchain
    obtain ⟨hne, hadj, hh1, hres⟩ := hstep (s + 1) hs hchain
    rcases hres with hstop | ⟨_, harrG, harrH⟩
    · exact ⟨s + 1, le_rfl, hne, hadj, hh1, fun _ ↦ hstop.resolve_left (Nat.succ_ne_zero s)⟩
    · have hchain' : ∀ r : ℕ, s < r → r ≤ r_min - 1 →
          G.arrow (q.getVert r) w ∧ H.arrow (q.getVert r) w := fun r hsr hr ↦ by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsr) with rfl | hgt
        · exact ⟨harrG, harrH⟩
        · exact hchain r (by omega) hr
      obtain ⟨l, hl, hne', hadj', hh1', hh2'⟩ := ih (by omega) hchain'
      exact ⟨l, by omega, hne', hadj', hh1', hh2'⟩

private lemma find_shortcut_right {G H : DirectedMixedGraph V} (hG : G.IsAncestral)
    (hsk : G.skeleton = H.skeleton)
    (huc : ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j)
    (hdisc : ∀ ⦃i j : V⦄ (p : G.skeleton.Walk i j) (pH : H.skeleton.Walk i j),
      p.support = pH.support → ∀ k : V,
        G.IsDiscriminatingPath p k → H.IsDiscriminatingPath pH k →
          (G.IsCollider (p.getVert (p.length - 2)) k j ↔
            H.IsCollider (pH.getVert (pH.length - 2)) k j))
    {a b : V} {q : G.skeleton.Walk a b} (hq_path : q.IsPath) (hq_G : G.IsColliderWalk q)
    (hq_H : H.IsColliderWalk (q.map (skelHom hsk))) {r₀ : ℕ} (hr0_pos : 1 ≤ r₀)
    (hr0_lt : r₀ < q.length) {w : V} (hw_arr : G.arrow (q.getVert r₀) w)
    (hw_headH : H.HasHead w (q.getVert r₀)) :
    ∃ t : ℕ, r₀ < t ∧ t ≤ q.length ∧ q.getVert t ≠ w ∧ G.skeleton.Adj (q.getVert t) w ∧
      G.HasHead (q.getVert t) w ∧ (t < q.length → G.HasHead w (q.getVert t)) := by
  classical
  let s₀ := q.length - r₀
  have hs0_pos : 1 ≤ s₀ := by omega
  have hs0_lt : s₀ < q.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
  have hex : ∃ s : ℕ, 1 ≤ s ∧ s < q.reverse.length ∧
      G.arrow (q.reverse.getVert s) w ∧ H.HasHead w (q.reverse.getVert s) := by
    refine ⟨s₀, hs0_pos, hs0_lt, ?_, ?_⟩
    · simpa [s₀, SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - r₀) = r₀ by omega]
        using hw_arr
    · simpa [s₀, SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - r₀) = r₀ by omega]
        using hw_headH
  let s_min := Nat.find hex
  obtain ⟨hs1, hs2, hs_arr, hs_headH⟩ := Nat.find_spec hex
  have hs_le : s_min ≤ s₀ := Nat.find_min' hex ⟨hs0_pos, hs0_lt,
    by simpa [s₀, SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - r₀) = r₀ by omega]
      using hw_arr,
    by simpa [s₀, SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - r₀) = r₀ by omega]
      using hw_headH⟩
  have hrev_sup : (q.reverse.map (skelHom hsk)).support =
      ((q.map (skelHom hsk)).reverse).support := by
    simp [SimpleGraph.Walk.support_reverse]
  have hrev_eq : q.reverse.map (skelHom hsk) = (q.map (skelHom hsk)).reverse :=
    SimpleGraph.Walk.ext_support hrev_sup
  obtain ⟨l, hl, hne, hadj, hh1, hh2⟩ := find_shortcut_left hG hsk huc hdisc hq_path.reverse
    hq_G.reverse (hrev_eq ▸ hq_H.reverse) hs1 hs2 hs_arr hs_headH fun r hr1 hr2 ⟨ha, hh⟩ ↦
      Nat.find_min hex hr2 ⟨hr1, by omega, ha, hh⟩
  refine ⟨q.length - l, by omega, Nat.sub_le _ _, ?_, ?_, ?_, fun hlt ↦ ?_⟩
  · simpa [SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - l) = l by omega] using hne
  · simpa [SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - l) = l by omega] using hadj
  · simpa [SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - l) = l by omega] using hh1
  · have hl_pos : 0 < l := by omega
    simpa [SimpleGraph.Walk.getVert_reverse, show q.length - (q.length - l) = l by omega] using
      hh2 hl_pos

private lemma splice_colliderPath_exists [Finite V] {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hsk : G.skeleton = H.skeleton)
    (hmcs : ∀ L : List V, G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L)
    (huc : ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j)
    (hdisc : ∀ ⦃i j : V⦄ (p : G.skeleton.Walk i j) (pH : H.skeleton.Walk i j),
      p.support = pH.support → ∀ k : V,
        G.IsDiscriminatingPath p k → H.IsDiscriminatingPath pH k →
          (G.IsCollider (p.getVert (p.length - 2)) k j ↔
            H.IsCollider (pH.getVert (pH.length - 2)) k j))
    {U : Set V} (hU : H.IsAncestralSet U) {a b : V} (hne : a ≠ b)
    (hcol : ∃ p : G.skeleton.Walk a b, G.IsColliderPath p ∧ interiorVerts p ⊆ G.ancestralHull U) :
    ∃ pH : H.skeleton.Walk a b, H.IsColliderPath pH ∧ interiorVerts pH ⊆ U := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let W := G.ancestralHull U
  by_cases hadj : G.skeleton.Adj a b
  · have hadjH : H.skeleton.Adj a b := hsk ▸ hadj
    refine ⟨hadjH.toWalk, isColliderPath_toWalk hadjH, fun x hx ↦ ?_⟩
    obtain ⟨k, hk, -⟩ := mem_interiorVerts_iff.mp hx
    simp at hk
  · obtain ⟨p₀, hp₀, hp₀W⟩ := hcol
    obtain ⟨q₀, hq₀_min, hq₀W⟩ := exists_minimalColliderPath_in_set hadj hp₀ hp₀W
    have hex : ∃ n : ℕ, ∃ q : G.skeleton.Walk a b,
        G.IsMinimalColliderPath q ∧ interiorVerts q ⊆ W ∧
          (∑ v ∈ (interiorVerts q).toFinset, G.distToSet U v) = n :=
      ⟨∑ v ∈ (interiorVerts q₀).toFinset, G.distToSet U v, q₀, hq₀_min, hq₀W, rfl⟩
    obtain ⟨q, hq_min, hqW, hq_phi⟩ := Nat.find_spec hex
    let qH := q.map (skelHom hsk)
    have hqH_min : H.IsMinimalColliderPath qH := minimalColliderPath_map_of_support hsk hmcs hq_min
    have hqH_col : H.IsColliderPath qH := (isMinimalColliderPath_iff.mp hqH_min).2.1
    by_cases hzero : ∀ v ∈ interiorVerts q, v ∈ U
    · have hsub_qH : interiorVerts qH ⊆ U := by
        rw [map_skelHom_interiorVerts hsk q]; exact hzero
      exact ⟨qH, hqH_col, hsub_qH⟩
    · push Not at hzero
      obtain ⟨v₀, hv₀_int, hv₀_notU⟩ := hzero
      obtain ⟨r₀, hr₀_lt, rfl⟩ := mem_interiorVerts_iff.mp hv₀_int
      have hr₀_pos : 1 ≤ r₀ + 1 := Nat.succ_pos r₀
      have hr₀_len : r₀ + 1 < q.length := hr₀_lt
      have hv₀_W : q.getVert (r₀ + 1) ∈ W := hqW hv₀_int
      obtain ⟨w, hwW, hw_arr, hw_dist, hw_headH⟩ :=
        exists_step_distToSet hG hsk huc hU hv₀_W hv₀_notU
      obtain ⟨-, hq_col, -⟩ := isMinimalColliderPath_iff.mp hq_min
      obtain ⟨hq_path, hq_cw⟩ := isColliderPath_iff.mp hq_col
      obtain ⟨-, hqH_cw⟩ := isColliderPath_iff.mp hqH_col
      have hex_rmin : ∃ r : ℕ, 1 ≤ r ∧ r < q.length ∧
          G.arrow (q.getVert r) w ∧ H.HasHead w (q.getVert r) :=
        ⟨r₀ + 1, hr₀_pos, hr₀_len, hw_arr, hw_headH⟩
      let r_min := Nat.find hex_rmin
      obtain ⟨hr1, hr2, hr_arr, hr_headH⟩ := Nat.find_spec hex_rmin
      have hr_min_le : r_min ≤ r₀ + 1 := Nat.find_min' hex_rmin ⟨hr₀_pos, hr₀_len, hw_arr, hw_headH⟩
      obtain ⟨l, hl_lt, hl_ne, hl_adj, hl_hh1, hl_hh2⟩ := find_shortcut_left hG hsk huc hdisc
        hq_path hq_cw hqH_cw hr1 hr2 hr_arr hr_headH fun r h1 h2 ⟨ha, hh⟩ ↦
          Nat.find_min hex_rmin h2 ⟨h1, by omega, ha, hh⟩
      obtain ⟨t, ht_gt, ht_le, ht_ne, ht_adj, ht_hh1, ht_hh2⟩ := find_shortcut_right hG hsk huc
        hdisc hq_path hq_cw hqH_cw hr₀_pos hr₀_len hw_arr hw_headH
      let wL := subwalk q (Nat.zero_le l)
      let wR := subwalk q ht_le
      let wMid : G.skeleton.Walk (q.getVert l) (q.getVert t) :=
        .cons hl_adj (.cons ht_adj.symm .nil)
      let sWalk : G.skeleton.Walk a b :=
        ((wL.append wMid).append wR).copy q.getVert_zero q.getVert_length
      have hwL_len : wL.length = l := by simp [wL, subwalk_length _ _ (by omega : l ≤ q.length)]
      have hwR_len : wR.length = q.length - t := by simp [wR, subwalk_length _ _ le_rfl]
      have hwMid_len : wMid.length = 2 := rfl
      have hs_len : sWalk.length = l + 2 + (q.length - t) := by
        simp [sWalk, wMid, hwL_len, hwR_len]
      have hs_getL : ∀ m ≤ l, sWalk.getVert m = q.getVert m := fun m hm ↦ by
        simp only [sWalk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_append',
          SimpleGraph.Walk.length_append, hwL_len, hwMid_len,
          show m ≤ l + 2 by omega, ↓reduceIte, hm,
          wL, subwalk_getVert _ _ (by omega : m ≤ l - 0), Nat.zero_add]
      have hs_getMid : sWalk.getVert (l + 1) = w := by
        have hnot1 : ¬ l + 1 ≤ l := by omega
        simp only [sWalk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_append',
          SimpleGraph.Walk.length_append, hwL_len, hwMid_len,
          show l + 1 ≤ l + 2 by omega, ↓reduceIte, hnot1,
          show l + 1 - l = 1 by omega, wMid,
          SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      have hs_getR : ∀ m, l + 2 ≤ m → m ≤ sWalk.length →
          sWalk.getVert m = q.getVert (t + (m - (l + 2))) := fun m hm1 hm2 ↦ by
        have hnot : ¬ m < l + 2 := by omega
        simp only [sWalk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_append,
          SimpleGraph.Walk.length_append, hwL_len, hwMid_len, hnot, ↓reduceIte, wR]
        rw [subwalk_getVert _ _ (by omega : m - (l + 2) ≤ q.length - t)]
      have hcol_q := (isColliderWalk_iff.mp hq_cw).2
      have hs_cw : G.IsColliderWalk sWalk := by
        refine isColliderWalk_iff.mpr ⟨by omega, fun k hk ↦ ?_⟩
        rcases lt_trichotomy (k + 1) l with hk_lt | hk_l | hk_gt
        · rw [hs_getL k (by omega), hs_getL (k + 1) (by omega), hs_getL (k + 2) (by omega)]
          exact hcol_q k (by omega)
        · rw [hk_l, show k = l - 1 by omega, hs_getL (l - 1) (by omega), hs_getL l le_rfl,
            show l - 1 + 2 = l + 1 by omega, hs_getMid]
          have h1 := (hcol_q (l - 1) (by omega)).1
          rw [show l - 1 + 1 = l by omega] at h1
          exact ⟨h1, hl_hh2 (by omega)⟩
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_gt) with hk_mid | hk_gt2
          · rw [← hk_mid, show k = l by omega, hs_getL l le_rfl, hs_getMid,
              hs_getR (l + 2) le_rfl (by omega), Nat.sub_self, Nat.add_zero]
            exact ⟨hl_hh1, ht_hh1⟩
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_gt2) with hk_t | hk_gt3
            · rw [← hk_t, show k = l + 1 by omega, hs_getMid, hs_getR (l + 2) le_rfl (by omega),
                Nat.sub_self, Nat.add_zero, hs_getR (l + 3) (by omega) (by omega),
                show l + 3 - (l + 2) = 1 by omega]
              have h2 := (hcol_q (t - 1) (by omega)).2
              rw [show t - 1 + 2 = t + 1 by omega, show t - 1 + 1 = t by omega] at h2
              exact ⟨ht_hh2 (by omega), h2⟩
            · rw [hs_getR k (by omega) (by omega), hs_getR (k + 1) (by omega) (by omega),
                hs_getR (k + 2) (by omega) (by omega),
                show t + (k + 1 - (l + 2)) = t + (k - (l + 2)) + 1 by omega,
                show t + (k + 2 - (l + 2)) = t + (k - (l + 2)) + 2 by omega]
              exact hcol_q (t + (k - (l + 2))) (by omega)
      have hs_int : interiorVerts sWalk ⊆ insert w (interiorVerts q \ {q.getVert (r₀ + 1)}) := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := mem_interiorVerts_iff.mp hx
        rcases lt_trichotomy (k + 1) (l + 1) with hk_lt | hk_mid | hk_gt
        · rw [hs_getL (k + 1) (by omega)]
          exact .inr ⟨mem_interiorVerts_iff.mpr ⟨k, by omega, rfl⟩,
            fun heq ↦ path_getVert_ne hq_path (by omega) (by omega) (by omega) heq⟩
        · rw [hk_mid, hs_getMid]; exact .inl rfl
        · rw [hs_getR (k + 1) (by omega) (by omega)]
          exact .inr ⟨mem_interiorVerts_iff.mpr ⟨t + (k + 1 - (l + 2)) - 1, by omega,
              by congr 1; omega⟩,
            fun heq ↦ path_getVert_ne hq_path (by omega) (by omega) (by omega) heq⟩
      obtain ⟨p_new, hp_new_col, hp_new_sub⟩ :=
        exists_isColliderPath_subset_of_isColliderWalk hne hs_cw
      have hp_new_in : interiorVerts p_new ⊆ insert w (interiorVerts q \ {q.getVert (r₀ + 1)}) :=
        hp_new_sub.trans hs_int
      obtain ⟨q_new, hq_new_min, hq_new_in⟩ := exists_minimalColliderPath_in_set hadj hp_new_col
        (W := insert w (interiorVerts q \ {q.getVert (r₀ + 1)})) hp_new_in
      have hq_new_W : interiorVerts q_new ⊆ W := fun x hx ↦ by
        rcases hq_new_in hx with rfl | ⟨hxq, -⟩
        exacts [hwW, hqW hxq]
      have hsub_fin : (interiorVerts q_new).toFinset ⊆
          insert w ((interiorVerts q).toFinset.erase (q.getVert (r₀ + 1))) := by
        intro x hx
        rw [Set.mem_toFinset] at hx
        rcases hq_new_in hx with rfl | ⟨hxq, hxne⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hxne, Set.mem_toFinset.mpr hxq⟩)
      have hv0_mem : q.getVert (r₀ + 1) ∈ (interiorVerts q).toFinset :=
        Set.mem_toFinset.mpr hv₀_int
      have hsum_le1 : ∑ v ∈ (interiorVerts q_new).toFinset, G.distToSet U v ≤
          ∑ v ∈ insert w ((interiorVerts q).toFinset.erase (q.getVert (r₀ + 1))),
            G.distToSet U v :=
        Finset.sum_le_sum_of_subset hsub_fin
      have hsum_le2 : ∑ v ∈ insert w ((interiorVerts q).toFinset.erase (q.getVert (r₀ + 1))),
            G.distToSet U v ≤
          G.distToSet U w +
            ∑ v ∈ (interiorVerts q).toFinset.erase (q.getVert (r₀ + 1)), G.distToSet U v := by
        by_cases hwm : w ∈ (interiorVerts q).toFinset.erase (q.getVert (r₀ + 1))
        · rw [Finset.insert_eq_of_mem hwm]; exact Nat.le_add_left _ _
        · rw [Finset.sum_insert hwm]
      have hsum_eq : ∑ v ∈ (interiorVerts q).toFinset, G.distToSet U v =
          G.distToSet U (q.getVert (r₀ + 1)) +
            ∑ v ∈ (interiorVerts q).toFinset.erase (q.getVert (r₀ + 1)), G.distToSet U v :=
        (Finset.add_sum_erase (interiorVerts q).toFinset _ hv0_mem).symm
      have hphi_lt : ∑ v ∈ (interiorVerts q_new).toFinset, G.distToSet U v <
          ∑ v ∈ (interiorVerts q).toFinset, G.distToSet U v := by omega
      exact (Nat.find_min hex (hq_phi ▸ hphi_lt) ⟨q_new, hq_new_min, hq_new_W, rfl⟩).elim

private def induceWalkOfMem {G : DirectedMixedGraph V} {U : Set V} :
    ∀ {a b : V} (w : G.skeleton.Walk a b),
      (∀ v ∈ w.support, v ∈ U) → ∀ ha : a ∈ U, ∀ hb : b ∈ U,
        (G.induce U).skeleton.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | a, _, .cons hadj rest, hmem, ha, hb =>
    have hcU : _ ∈ U := hmem _ (List.mem_cons_of_mem a rest.start_mem_support)
    .cons ((G.induce_skeleton_adj U ⟨a, ha⟩ ⟨_, hcU⟩).mpr hadj)
      (induceWalkOfMem rest (fun v hv ↦ hmem v (List.mem_cons_of_mem a hv)) hcU hb)

private lemma induceWalkOfMem_length {G : DirectedMixedGraph V} {U : Set V} {a b : V}
    (w : G.skeleton.Walk a b) (hw : ∀ v ∈ w.support, v ∈ U) (ha : a ∈ U) (hb : b ∈ U) :
    (induceWalkOfMem w hw ha hb).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [induceWalkOfMem, ih]

private lemma induceWalkOfMem_getVert {G : DirectedMixedGraph V} {U : Set V} {a b : V}
    (w : G.skeleton.Walk a b) (hw : ∀ v ∈ w.support, v ∈ U) (ha : a ∈ U) (hb : b ∈ U) (s : ℕ) :
    ((induceWalkOfMem w hw ha hb).getVert s).1 = w.getVert s := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons _ _ ih => cases s with
    | zero => rfl
    | succ s => simp [induceWalkOfMem, ih]

private lemma induceWalkOfMem_support {G : DirectedMixedGraph V} {U : Set V} {a b : V}
    (w : G.skeleton.Walk a b) (hw : ∀ v ∈ w.support, v ∈ U) (ha : a ∈ U) (hb : b ∈ U) :
    (induceWalkOfMem w hw ha hb).support.map Subtype.val = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [induceWalkOfMem, ih]

private lemma induceWalkOfMem_isColliderPath {G : DirectedMixedGraph V} {U : Set V} {a b : V}
    {w : G.skeleton.Walk a b} (hw_col : G.IsColliderPath w) (hwU : ∀ v ∈ w.support, v ∈ U)
    (ha : a ∈ U) (hb : b ∈ U) :
    (G.induce U).IsColliderPath (induceWalkOfMem w hwU ha hb) := by
  obtain ⟨hw_path, hw_cw⟩ := isColliderPath_iff.mp hw_col
  obtain ⟨hw_pos, hw_h⟩ := isColliderWalk_iff.mp hw_cw
  refine isColliderPath_iff.mpr ⟨?_, isColliderWalk_iff.mpr
    ⟨by rwa [induceWalkOfMem_length], fun k hk ↦ ?_⟩⟩
  · rw [SimpleGraph.Walk.isPath_def]
    refine List.Nodup.of_map Subtype.val ?_
    rw [induceWalkOfMem_support]; exact hw_path.support_nodup
  · rw [induceWalkOfMem_length] at hk
    simpa [induce_hasHead, induceWalkOfMem_getVert] using hw_h k hk

private lemma mem_U_of_mem_interiorVerts_support {G : DirectedMixedGraph V} {U : Set V}
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) {w : G.skeleton.Walk a b}
    (hw : interiorVerts w ⊆ U) : ∀ v ∈ w.support, v ∈ U := by
  intro v hv
  obtain ⟨s, hs_lt, hvs⟩ := List.mem_iff_getElem.mp hv
  rw [w.support_getElem_eq_getVert hs_lt] at hvs
  have hs_le : s ≤ w.length := by have := w.length_support; omega
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · simpa [← hvs] using ha
  · rcases lt_or_eq_of_le hs_le with hs_lt_len | rfl
    · exact hw (mem_interiorVerts_iff.mpr
        ⟨s - 1, by omega, by simpa [show s - 1 + 1 = s by omega] using hvs⟩)
    · simpa [← hvs] using hb

private lemma exists_ancestralHull_sink [Finite V] {H : DirectedMixedGraph V} (hH : H.IsAcyclic)
    {S : Set V} (hne : S.Nonempty) : ∃ u ∈ S, ∀ v ∈ S, ¬ H.arrow u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨lo, hlo⟩ := hH.exists_isTopologicalOrder
  let _ : LinearOrder V := lo
  let Sfin : Finset V := S.toFinset
  have hSfin : Sfin.Nonempty := Set.toFinset_nonempty.mpr hne
  obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image Sfin id hSfin
  refine ⟨u, Set.mem_toFinset.mp hu_mem, fun v hv harr ↦ ?_⟩
  exact not_lt_of_ge (hu_min v (Set.mem_toFinset.mpr hv)) ((isTopologicalOrder_iff.mp hlo) harr)

private lemma mSeparated_of_minimalColliderSupport [Finite V] {G H : DirectedMixedGraph V}
    (hG : G.IsAncestral) (hMG : G.IsMaximal) (hH : H.IsAncestral) (hMH : H.IsMaximal)
    (hsk : G.skeleton = H.skeleton)
    (hmcs : ∀ L : List V, G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L)
    {A B C : Set V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsepH : H.MSeparated A B C) : G.MSeparated A B C := by
  classical
  have hiff := hG.minimalColliderSupport_iff_discriminatingPath hMG hH hMH hsk
  obtain ⟨huc, hdisc⟩ := hiff.mp hmcs
  let U : Set V := H.ancestralHull (A ∪ B ∪ C)
  let W : Set V := G.ancestralHull U
  have hU_anc : H.IsAncestralSet U := H.isAncestralSet_ancestralHull _
  have hpairwise : ∀ ⦃u v : U⦄, u ≠ v → ¬ (H.induce U).augmentedGraph.Adj u v →
      sdiffIndep G.MSeparated {u.1} {v.1} (U \ {u.1, v.1}) := by
    intro u v huv hnadj
    have huv1 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    refine (sdiffIndep_of_disjoint G.MSeparated (Set.disjoint_singleton.mpr huv1)
      (Set.disjoint_singleton_left.mpr (by simp))
      (Set.disjoint_singleton_left.mpr (by simp))).mpr ?_
    have hW_eq : G.ancestralHull ({u.1} ∪ {v.1} ∪ (U \ {u.1, v.1})) = W := by
      have hunion : {u.1} ∪ {v.1} ∪ (U \ {u.1, v.1}) = U := by
        ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_insert_iff, not_or]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (· ▸ u.2) (· ▸ v.2)) (·.1),
          fun hx ↦ by_cases (fun hxu ↦ .inl (.inl hxu)) fun hxu ↦
            by_cases (fun hxv ↦ .inl (.inr hxv)) fun hxv ↦ .inr ⟨hx, hxu, hxv⟩⟩
      rw [hunion]
    rw [hG.mSeparated_iff_separates_augmented_induce, hW_eq]
    by_contra hnot_sep
    rw [SimpleGraph.setSeparates_iff] at hnot_sep; push Not at hnot_sep
    obtain ⟨a₀, ha₀, b₀, hb₀, γ₀, hγ₀⟩ := hnot_sep
    have ha₀_eq : a₀.1 = u.1 := ha₀
    have hb₀_eq : b₀.1 = v.1 := hb₀
    have hhex : ∃ n : ℕ, ∃ γ : (G.induce W).augmentedGraph.Walk a₀ b₀,
        (∀ z ∈ γ.support, z.1 ∉ U \ {u.1, v.1}) ∧ γ.length = n := ⟨γ₀.length, γ₀, hγ₀, rfl⟩
    let n_min := Nat.find hhex
    obtain ⟨γ, hγ_avoid, hγ_len⟩ := Nat.find_spec hhex
    have hγ_path : γ.IsPath := by
      by_contra hnot
      obtain ⟨x, y, hxy, hy_le, heq⟩ := exists_lt_getVert_eq_of_not_isPath hnot
      let γ' := (γ.take x).append ((γ.drop y).copy heq.symm rfl)
      have hlen' : γ'.length < n_min := by
        simp [γ', SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
          Nat.min_eq_left (by omega : x ≤ γ.length)]; omega
      refine Nat.find_min hhex hlen' ⟨γ', fun z hz ↦ ?_, rfl⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hz1 | hz2
      · rw [SimpleGraph.Walk.support_take] at hz1
        exact hγ_avoid z (List.mem_of_mem_take hz1)
      · rw [SimpleGraph.Walk.support_copy] at hz2
        obtain ⟨k, hkz, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz2
        rw [← hkz, SimpleGraph.Walk.drop_getVert]
        exact hγ_avoid _ (SimpleGraph.Walk.getVert_mem_support _ _)
    have hγ_pos : 1 ≤ γ.length := Nat.pos_of_ne_zero fun h0 ↦
      huv1 (ha₀_eq ▸ hb₀_eq ▸ congrArg Subtype.val (γ.eq_of_length_eq_zero h0))
    have hinter_notU : ∀ m : ℕ, 1 ≤ m → m < γ.length → (γ.getVert m).1 ∉ U := fun m hm1 hm2 hmU ↦ by
      have hne_u : (γ.getVert m).1 ≠ u.1 := fun h ↦
        path_getVert_ne hγ_path (by omega) (Nat.zero_le _) (by omega)
          (Subtype.ext (h.trans ha₀_eq.symm) |>.trans γ.getVert_zero.symm)
      have hne_v : (γ.getVert m).1 ≠ v.1 := fun h ↦
        path_getVert_ne hγ_path (by omega) le_rfl (by omega)
          (Subtype.ext (h.trans hb₀_eq.symm) |>.trans γ.getVert_length.symm)
      exact hγ_avoid (γ.getVert m) (γ.getVert_mem_support _)
        ⟨hmU, fun h ↦ h.elim hne_u hne_v⟩
    have hadj_lift : ∀ m : ℕ, m < γ.length →
        ∃ q : H.skeleton.Walk (γ.getVert m).1 (γ.getVert (m + 1)).1,
          H.IsColliderPath q ∧ interiorVerts q ⊆ U := fun m hm ↦ by
      obtain ⟨hne_m, p_m, hp_m_col⟩ := γ.adj_getVert_succ hm
      let p_m' : G.skeleton.Walk (γ.getVert m).1 (γ.getVert (m + 1)).1 :=
        (p_m.map (G.induceSkeletonHom W)).copy
          (G.induceSkeletonHom_apply W _) (G.induceSkeletonHom_apply W _)
      have hp_m' : G.IsColliderPath p_m' := by
        obtain ⟨hp_path, hp_cw⟩ := isColliderPath_iff.mp hp_m_col
        obtain ⟨hp_pos, hp_h⟩ := isColliderWalk_iff.mp hp_cw
        refine isColliderPath_iff.mpr ⟨?_, isColliderWalk_iff.mpr ⟨?_, fun k hk ↦ ?_⟩⟩
        · simp only [p_m', SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy,
            SimpleGraph.Walk.support_map]
          exact hp_path.support_nodup.map Subtype.val_injective
        · simp only [p_m', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
          exact hp_pos
        · simp only [p_m', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map] at hk
          dsimp only [p_m']
          rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_copy,
            SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map,
            SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_map]
          simpa [G.induceSkeletonHom_apply, induce_hasHead] using hp_h k hk
      refine splice_colliderPath_exists hG hsk hmcs huc hdisc hU_anc
        (fun h ↦ hne_m (Subtype.ext h)) ⟨p_m', hp_m', fun z hz ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_interiorVerts_iff.mp hz
      dsimp only [p_m']
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map, G.induceSkeletonHom_apply]
      exact (p_m.getVert (k + 1)).2
    rcases eq_or_lt_of_le hγ_pos with hγ1 | hγ2
    · obtain ⟨q, hq_col, hqU⟩ := hadj_lift 0 (by omega)
      have h0 : (γ.getVert 0).1 = u.1 := by simpa using ha₀_eq
      have h1 : (γ.getVert (0 + 1)).1 = v.1 := by
        have hlen := congrArg (fun x : W ↦ x.1) γ.getVert_length
        have hγ1' : γ.length = 0 + 1 := hγ1.symm
        rw [hγ1'] at hlen
        exact hlen.trans hb₀_eq
      let q' : H.skeleton.Walk u.1 v.1 := q.copy h0 h1
      have hq'U : interiorVerts q' ⊆ U := by
        intro z hz; apply hqU
        obtain ⟨k, hk, hkz⟩ := mem_interiorVerts_iff.mp hz
        exact mem_interiorVerts_iff.mpr
          ⟨k, by simpa [q'] using hk, by simpa [q'] using hkz⟩
      have hq'_col : H.IsColliderPath q' := by
        obtain ⟨hq_p, hq_cw⟩ := isColliderPath_iff.mp hq_col
        obtain ⟨hq_pos, hq_h⟩ := isColliderWalk_iff.mp hq_cw
        refine isColliderPath_iff.mpr ⟨by simpa [q'] using hq_p,
          isColliderWalk_iff.mpr ⟨by simpa [q'] using hq_pos, fun k hk ↦ ?_⟩⟩
        simpa [q'] using hq_h k (by simpa [q'] using hk)
      have hmem := mem_U_of_mem_interiorVerts_support u.2 v.2 hq'U
      exact hnadj ((augmentedGraph_adj _ u v).mpr ⟨huv, induceWalkOfMem q' hmem u.2 v.2,
        induceWalkOfMem_isColliderPath hq'_col hmem u.2 v.2⟩)
    · let S_mid : Set V := {x | ∃ m : ℕ, 1 ≤ m ∧ m < γ.length ∧ (γ.getVert m).1 = x}
      have hS_ne : S_mid.Nonempty := ⟨(γ.getVert 1).1, 1, le_rfl, hγ2, rfl⟩
      obtain ⟨z_sink, ⟨j, hj1, hj2, hzj⟩, hj_sink⟩ :=
        exists_ancestralHull_sink hH.isAcyclic hS_ne
      obtain ⟨q₁, hq₁_col, hq₁U⟩ := hadj_lift (j - 1) (by omega)
      obtain ⟨q₂, hq₂_col, hq₂U⟩ := hadj_lift j hj2
      let q₁_copy : H.skeleton.Walk (γ.getVert (j - 1)).1 (γ.getVert j).1 :=
        q₁.copy rfl (congrArg (fun x : W ↦ x.1) (congrArg γ.getVert (by omega)))
      have hq₁_col' : H.IsColliderPath q₁_copy := by
        obtain ⟨hp1, hcw1⟩ := isColliderPath_iff.mp hq₁_col
        obtain ⟨hpos1, hh1⟩ := isColliderWalk_iff.mp hcw1
        refine isColliderPath_iff.mpr ⟨by simpa [q₁_copy] using hp1,
          isColliderWalk_iff.mpr ⟨by simpa [q₁_copy] using hpos1, fun k hk ↦ ?_⟩⟩
        have hk' : k + 1 < q₁.length := by simpa [q₁_copy] using hk
        simpa [q₁_copy] using hh1 k hk'
      have hq₁U' : interiorVerts q₁_copy ⊆ U := by
        intro x hx; apply hq₁U
        obtain ⟨k, hk, hkx⟩ := mem_interiorVerts_iff.mp hx
        exact mem_interiorVerts_iff.mpr
          ⟨k, by simpa [q₁_copy] using hk, by simpa [q₁_copy] using hkx⟩
      let w₁₂ : H.skeleton.Walk (γ.getVert (j - 1)).1 (γ.getVert (j + 1)).1 :=
        q₁_copy.append q₂
      have hw₁_pos : 1 ≤ q₁_copy.length :=
        (isColliderWalk_iff.mp (isColliderPath_iff.mp hq₁_col').2).1
      have hw₂_pos : 1 ≤ q₂.length := (isColliderWalk_iff.mp (isColliderPath_iff.mp hq₂_col).2).1
      have hnot_out : ∀ y : V, y ∈ U ∪ {(γ.getVert (j - 1)).1, (γ.getVert (j + 1)).1} →
          ¬ H.arrow (γ.getVert j).1 y := by
        intro y hy harr
        rcases hy with hyU | (hy_prev | hy_next)
        · exact hinter_notU j hj1 hj2 (isAncestralSet_iff.mp hU_anc harr hyU)
        · rcases eq_or_lt_of_le (Nat.zero_le (j - 1)) with hj_0 | hj_pos
          · have h0U : (γ.getVert 0).1 ∈ U := by rw [γ.getVert_zero, ha₀_eq]; exact u.2
            have hj0U : (γ.getVert (j - 1)).1 ∈ U := by rwa [← hj_0]
            exact hinter_notU j hj1 hj2 (isAncestralSet_iff.mp hU_anc harr (hy_prev ▸ hj0U))
          · exact hj_sink _ ⟨j - 1, hj_pos, by omega, rfl⟩ (hzj ▸ (hy_prev ▸ harr))
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj2) with hj_lt | hj_end
          · exact hj_sink _ ⟨j + 1, by omega, hj_lt, rfl⟩ (hzj ▸ (hy_next ▸ harr))
          · have heU : (γ.getVert γ.length).1 ∈ U := by rw [γ.getVert_length, hb₀_eq]; exact v.2
            have hjeU : (γ.getVert (j + 1)).1 ∈ U := by
              change j + 1 = γ.length at hj_end; rwa [hj_end]
            exact hinter_notU j hj1 hj2 (isAncestralSet_iff.mp hU_anc harr (hy_next ▸ hjeU))
      have hw₁₂_cw : H.IsColliderWalk w₁₂ := by
        refine isColliderWalk_iff.mpr ⟨by simp [w₁₂]; omega, fun k hk ↦ ?_⟩
        rw [SimpleGraph.Walk.length_append] at hk
        have hcol1 := (isColliderWalk_iff.mp (isColliderPath_iff.mp hq₁_col').2).2
        have hcol2 := (isColliderWalk_iff.mp (isColliderPath_iff.mp hq₂_col).2).2
        have hgetL : ∀ m ≤ q₁_copy.length, w₁₂.getVert m = q₁_copy.getVert m := fun m hm ↦ by
          simp only [w₁₂, SimpleGraph.Walk.getVert_append', hm, ↓reduceIte]
        have hgetR : ∀ m, q₁_copy.length ≤ m →
            w₁₂.getVert m = q₂.getVert (m - q₁_copy.length) := fun m hm ↦ by
          simp only [w₁₂, SimpleGraph.Walk.getVert_append, not_lt_of_ge hm, ↓reduceIte]
        rcases lt_trichotomy (k + 1) q₁_copy.length with hlt | heq | hgt
        · rw [hgetL k (by omega), hgetL (k + 1) (by omega), hgetL (k + 2) (by omega)]
          exact hcol1 k hlt
        · have hk2 : w₁₂.getVert (k + 2) = q₂.getVert 1 := by
            rw [show k + 2 = q₁_copy.length + 1 by omega, hgetR (q₁_copy.length + 1) (by omega),
              Nat.add_sub_cancel_left]
          rw [show k = q₁_copy.length - 1 by omega, hgetL (q₁_copy.length - 1) (by omega),
            show q₁_copy.length - 1 + 1 = q₁_copy.length by omega,
            hgetL q₁_copy.length le_rfl, SimpleGraph.Walk.getVert_length,
            show q₁_copy.length - 1 + 2 = k + 2 by omega, hk2]
          have hadjL : H.skeleton.Adj (q₁_copy.getVert (q₁_copy.length - 1)) (γ.getVert j).1 := by
            have h := q₁_copy.adj_getVert_succ (i := q₁_copy.length - 1) (by omega)
            rwa [show q₁_copy.length - 1 + 1 = q₁_copy.length by omega,
              SimpleGraph.Walk.getVert_length] at h
          have hadjR : H.skeleton.Adj (γ.getVert j).1 (q₂.getVert 1) := by
            simpa using q₂.adj_getVert_succ (i := 0) (by omega)
          have hmemL : q₁_copy.getVert (q₁_copy.length - 1) ∈
              U ∪ {(γ.getVert (j - 1)).1, (γ.getVert (j + 1)).1} := by
            rcases eq_or_lt_of_le hw₁_pos with h1 | h2
            · refine .inr (.inl ?_); rw [← h1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
            · exact .inl (hq₁U' (mem_interiorVerts_iff.mpr
                ⟨q₁_copy.length - 2, by omega, by congr 1; omega⟩))
          have hmemR : q₂.getVert 1 ∈
              U ∪ {(γ.getVert (j - 1)).1, (γ.getVert (j + 1)).1} := by
            rcases eq_or_lt_of_le hw₂_pos with h1 | h2
            · refine .inr (.inr ?_)
              have hlen_q2 : q₂.length = 1 := h1.symm
              simp [← hlen_q2]
            · exact .inl (hq₂U (mem_interiorVerts_iff.mpr ⟨0, h2, rfl⟩))
          refine ⟨?_, ?_⟩
          · by_contra hnh
            exact hnot_out _ hmemL (arrow_of_skeleton_adj_of_not_hasHead hadjL hnh)
          · by_contra hnh
            exact hnot_out _ hmemR (arrow_of_skeleton_adj_of_not_hasHead hadjR.symm hnh)
        · rw [hgetR k (by omega), hgetR (k + 1) (by omega), hgetR (k + 2) (by omega),
            show k + 1 - q₁_copy.length = k - q₁_copy.length + 1 by omega,
            show k + 2 - q₁_copy.length = k - q₁_copy.length + 2 by omega]
          exact hcol2 (k - q₁_copy.length) (by omega)
      have hne_ends : (γ.getVert (j - 1)).1 ≠ (γ.getVert (j + 1)).1 := fun h ↦
        path_getVert_ne hγ_path (by omega) (by omega) (by omega) (Subtype.ext h)
      obtain ⟨pH_new, hpH_new_col, hpH_new_sub⟩ :=
        exists_isColliderPath_subset_of_isColliderWalk hne_ends hw₁₂_cw
      have hw₁₂_int : interiorVerts w₁₂ ⊆ W := by
        intro x hx; obtain ⟨k, hk, rfl⟩ := mem_interiorVerts_iff.mp hx
        rw [SimpleGraph.Walk.length_append] at hk
        rcases lt_trichotomy (k + 1) q₁_copy.length with hlt | heq | hgt
        · rw [SimpleGraph.Walk.getVert_append', ite_eq_left (by omega)]
          exact G.subset_ancestralHull U (hq₁U' (mem_interiorVerts_iff.mpr ⟨k, hlt, rfl⟩))
        · rw [SimpleGraph.Walk.getVert_append', ite_eq_left (by omega), heq,
            SimpleGraph.Walk.getVert_length]
          exact (γ.getVert j).2
        · have hnot : ¬ k + 1 < q₁_copy.length := by omega
          rw [SimpleGraph.Walk.getVert_append, ite_eq_right hnot]
          exact G.subset_ancestralHull U (hq₂U (mem_interiorVerts_iff.mpr
            ⟨k - q₁_copy.length, by omega, by congr 1; omega⟩))
      have hpH_new_W : interiorVerts pH_new ⊆ W := hpH_new_sub.trans hw₁₂_int
      have hadj_G_aug : (G.induce W).augmentedGraph.Adj
          (γ.getVert (j - 1)) (γ.getVert (j + 1)) := by
        by_cases hadj_H : H.skeleton.Adj (γ.getVert (j - 1)).1 (γ.getVert (j + 1)).1
        · exact (G.induce W).skeleton_le_augmentedGraph
            ((G.induce_skeleton_adj W _ _).mpr (hsk ▸ hadj_H))
        · obtain ⟨qH_min, hqH_min, hqH_sub⟩ :=
            exists_minimalColliderPath_in_set hadj_H hpH_new_col hpH_new_W
          let qG_min := qH_min.map (skelHom hsk.symm)
          have hqG_min : G.IsMinimalColliderPath qG_min :=
            minimalColliderPath_map_of_support hsk.symm (fun L ↦ (hmcs L).symm) hqH_min
          have hqG_col : G.IsColliderPath qG_min := (isMinimalColliderPath_iff.mp hqG_min).2.1
          have hqG_int : interiorVerts qG_min ⊆ W := by
            rw [map_skelHom_interiorVerts hsk.symm qH_min]; exact hqH_sub
          have hqG_W : ∀ z ∈ qG_min.support, z ∈ W :=
            mem_U_of_mem_interiorVerts_support (γ.getVert (j - 1)).2 (γ.getVert (j + 1)).2 hqG_int
          exact ⟨fun h ↦ hne_ends (congrArg Subtype.val h),
            induceWalkOfMem qG_min hqG_W (γ.getVert (j - 1)).2 (γ.getVert (j + 1)).2,
            induceWalkOfMem_isColliderPath hqG_col hqG_W
              (γ.getVert (j - 1)).2 (γ.getVert (j + 1)).2⟩
      let γ_short : (G.induce W).augmentedGraph.Walk a₀ b₀ :=
        ((γ.take (j - 1)).append (.cons hadj_G_aug (γ.drop (j + 1)))).copy
          rfl rfl
      have hlen_short : γ_short.length < n_min := by
        simp only [γ_short, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_cons, SimpleGraph.Walk.take_length,
          SimpleGraph.Walk.drop_length, Nat.min_eq_left (by omega : j - 1 ≤ γ.length)]
        omega
      refine Nat.find_min hhex hlen_short ⟨γ_short, fun z hz ↦ ?_, rfl⟩
      rw [SimpleGraph.Walk.support_copy] at hz
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hz1 | hz2
      · rw [SimpleGraph.Walk.support_take] at hz1
        exact hγ_avoid z (List.mem_of_mem_take hz1)
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
        rcases hz2 with rfl | hz2
        · exact hγ_avoid _ (γ.getVert_mem_support _)
        · obtain ⟨k, hkz, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz2
          rw [← hkz, SimpleGraph.Walk.drop_getVert]
          exact hγ_avoid _ (SimpleGraph.Walk.getVert_mem_support _ _)
  let J_U : Set U → Set U → Set U → Prop :=
    fun X Y Z ↦ sdiffIndep G.MSeparated (Subtype.val '' X) (Subtype.val '' Y) (Subtype.val '' Z)
  have hG_gr : IsGraphoid (sdiffIndep G.MSeparated) :=
    isGraphoid_sdiffIndep_iff.mpr
      hG.isCompositionalGraphoid_mSeparated.isDisjointCompositionalGraphoid.1
  have hJU_gr : IsGraphoid J_U := by
    have hs := hG_gr.isSemiGraphoid
    rw [isGraphoid_iff, isSemiGraphoid_iff]
    refine ⟨⟨fun X Z ↦ ?_,
      fun _ _ _ h ↦ hs.symm h,
      fun X Y D Z h ↦ by simp only [J_U, Set.image_union] at h ⊢; exact hs.decomp h,
      fun X Y D Z h ↦ by simp only [J_U, Set.image_union] at h ⊢; exact hs.weak_union h,
      fun X Y D Z h1 h2 ↦ by
        simp only [J_U, Set.image_union] at h1 h2 ⊢; exact hs.contraction h1 h2⟩,
      fun X Y D Z hYD h1 h2 ↦ ?_⟩
    · simp [J_U]
    · simp only [J_U, Set.image_union] at h1 h2 ⊢
      exact hG_gr.intersection (Set.disjoint_image_of_injective Subtype.val_injective hYD) h1 h2
  have hPM : IsPairwiseMarkov (H.induce U).augmentedGraph J_U := by
    rw [isPairwiseMarkov_iff]; intro x y hne hnadj
    have himg : Subtype.val '' (Set.univ \ ({x, y} : Set U)) = U \ {x.1, y.1} := by
      ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, Subtype.exists]
      exact ⟨fun ⟨w, hwU, hnot, hzw⟩ ↦ ⟨hzw ▸ hwU, fun h ↦ hnot (h.elim
          (fun hzx ↦ .inl (Subtype.ext (hzw.trans hzx)))
          (fun hzy ↦ .inr (Subtype.ext (hzw.trans hzy))))⟩,
        fun ⟨hzU, hnot⟩ ↦ ⟨z, hzU, fun h ↦ hnot (h.elim
          (fun hzx ↦ .inl (congrArg Subtype.val hzx))
          (fun hzy ↦ .inr (congrArg Subtype.val hzy))), rfl⟩⟩
    change sdiffIndep G.MSeparated (Subtype.val '' ({x} : Set U)) (Subtype.val '' ({y} : Set U))
      (Subtype.val '' (Set.univ \ ({x, y} : Set U)))
    rw [Set.image_singleton, Set.image_singleton, himg]
    exact hpairwise hne hnadj
  have hGM := hPM.isGlobalMarkov_of_isGraphoid hJU_gr
  have hJU := isGlobalMarkov_iff.mp hGM (hAB.preimage Subtype.val) (hAC.preimage Subtype.val)
    (hBC.preimage Subtype.val) ((hH.mSeparated_iff_separates_augmented_induce A B C).mp hsepH)
  have himg_sub : ∀ {S : Set V}, S ⊆ U → Subtype.val '' (Subtype.val ⁻¹' S : Set U) = S :=
    fun hS ↦ (Subtype.image_preimage_coe U _).trans (Set.inter_eq_self_of_subset_right hS)
  change sdiffIndep G.MSeparated (Subtype.val '' (Subtype.val ⁻¹' A : Set U))
    (Subtype.val '' (Subtype.val ⁻¹' B : Set U))
    (Subtype.val '' (Subtype.val ⁻¹' C : Set U)) at hJU
  rw [himg_sub ((Set.subset_union_left.trans Set.subset_union_left).trans
      (H.subset_ancestralHull _)),
    himg_sub ((Set.subset_union_right.trans Set.subset_union_left).trans
      (H.subset_ancestralHull _)),
    himg_sub (Set.subset_union_right.trans (H.subset_ancestralHull _))] at hJU
  exact (sdiffIndep_of_disjoint G.MSeparated hAB hAC hBC).mp hJU

/-- **Zhao–Zheng–Liu minimal-collider-path characterization**: two maximal directed ancestral
graphs `G` and `H` on a finite vertex set `V` are Markov equivalent if and only if they have the
same undirected skeleton (`G.skeleton = H.skeleton`) and the same minimal collider paths
(`∀ L, G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L`). -/
theorem IsAncestral.markovEquiv_iff_minimalColliderSupport [Finite V]
    {G H : DirectedMixedGraph V} (hG : G.IsAncestral) (hMG : G.IsMaximal)
    (hH : H.IsAncestral) (hMH : H.IsMaximal) :
    G.MarkovEquiv H ↔
      G.skeleton = H.skeleton ∧
        ∀ L : List V, G.HasMinimalColliderSupport L ↔ H.HasMinimalColliderSupport L := by
  refine ⟨fun hme ↦ ?_, fun ⟨hsk, hmcs⟩ ↦ ?_⟩
  · have hsk := hG.skeleton_eq_of_markovEquiv hMG hH hMH hme
    refine ⟨hsk, (hG.minimalColliderSupport_iff_discriminatingPath hMG hH hMH hsk).mpr
      ⟨hG.isUnshieldedCollider_iff_of_markovEquiv hMG hH hMH hme,
        fun _ _ p pH hsup k hpG hpH ↦
          hG.discriminatingPath_isCollider_iff_of_markovEquiv hMG hH hMH hme hsup hpG hpH⟩⟩
  · rw [markovEquiv_iff_disjoint]
    exact fun A B C hAB hAC hBC ↦
      ⟨fun hGsep ↦ mSeparated_of_minimalColliderSupport hH hMH hG hMG hsk.symm
          (fun L ↦ (hmcs L).symm) hAB hAC hBC hGsep,
       fun hHsep ↦ mSeparated_of_minimalColliderSupport hG hMG hH hMH hsk hmcs hAB hAC hBC hHsep⟩

/-- **Spirtes–Richardson discriminating-path characterization**: two maximal directed ancestral
graphs `G` and `H` on a finite vertex set `V` are Markov equivalent if and only if they share the
same undirected skeleton, the same unshielded colliders, and the same collider status at `k` along
every common discriminating path for `k`. -/
theorem IsAncestral.markovEquiv_iff_discriminatingPath [Finite V]
    {G H : DirectedMixedGraph V} (hG : G.IsAncestral) (hMG : G.IsMaximal)
    (hH : H.IsAncestral) (hMH : H.IsMaximal) :
    G.MarkovEquiv H ↔
      G.skeleton = H.skeleton ∧
        (∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j) ∧
        ∀ ⦃i j : V⦄ (p : G.skeleton.Walk i j) (pH : H.skeleton.Walk i j),
          p.support = pH.support → ∀ k : V,
            G.IsDiscriminatingPath p k → H.IsDiscriminatingPath pH k →
              (G.IsCollider (p.getVert (p.length - 2)) k j ↔
                H.IsCollider (pH.getVert (pH.length - 2)) k j) := by
  rw [hG.markovEquiv_iff_minimalColliderSupport hMG hH hMH]
  refine ⟨fun ⟨hsk, hmcs⟩ ↦
      ⟨hsk, (hG.minimalColliderSupport_iff_discriminatingPath hMG hH hMH hsk).mp hmcs⟩,
    fun ⟨hsk, huc, hdisc⟩ ↦
      ⟨hsk, (hG.minimalColliderSupport_iff_discriminatingPath hMG hH hMH hsk).mpr ⟨huc, hdisc⟩⟩⟩

end Sufficiency

/-! ### 2. Verma–Pearl DAG Characterization and Three-Vertex Witnesses -/

section VermaPearl

variable {V : Type*}

/-- Every collider walk in a directed acyclic graph (`G.IsDAG`) has length at most `2`. -/
theorem IsDAG.length_le_two_of_isColliderWalk {G : DirectedMixedGraph V} (hG : G.IsDAG)
    {u v : V} {w : G.skeleton.Walk u v} (hw : G.IsColliderWalk w) : w.length ≤ 2 := by
  by_contra hlt
  have harc := hw.arc_of_interior (k := 1) le_rfl (by omega)
  rw [hG.2] at harc
  exact harc

/-- **Verma–Pearl DAG Markov equivalence criterion**: two directed acyclic graphs `G` and `H` on a
finite vertex set `V` are Markov equivalent if and only if they have the same undirected skeleton
(`G.skeleton = H.skeleton`) and the same unshielded colliders
(`∀ i k j, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j`). -/
theorem IsDAG.markovEquiv_iff_skeleton_and_unshieldedCollider [Finite V]
    {G H : DirectedMixedGraph V} (hG : G.IsDAG) (hH : H.IsDAG) :
    G.MarkovEquiv H ↔
      G.skeleton = H.skeleton ∧
        ∀ i k j : V, G.IsUnshieldedCollider i k j ↔ H.IsUnshieldedCollider i k j := by
  rw [hG.isAncestral.markovEquiv_iff_discriminatingPath hG.isMaximal hH.isAncestral hH.isMaximal]
  refine ⟨fun ⟨hsk, huc, _⟩ ↦ ⟨hsk, huc⟩, fun ⟨hsk, huc⟩ ↦ ⟨hsk, huc, ?_⟩⟩
  intro i j p pH _ k hpG hpH
  have hnot_col : ∀ {D : DirectedMixedGraph V} (hD : D.IsDAG) {a b : V} (q : D.skeleton.Walk a b)
      (hq : D.IsDiscriminatingPath q k), ¬ D.IsCollider (q.getVert (q.length - 2)) k b := by
    intro D hD a b q hq hc
    obtain ⟨_, hq_len, _, hqk, hq_disc⟩ := isDiscriminatingPath_iff.mp hq
    have hc_prev := (isCollider_iff.mp (hq_disc (q.length - 2) (by omega) (by omega)).1).2.1
    rw [show q.length - 2 + 1 = q.length - 1 by omega, hqk] at hc_prev
    have harr : D.arrow k (q.getVert (q.length - 2)) :=
      hc_prev.resolve_right (by rw [hD.2]; exact id)
    exact not_hasHead_of_arrow harr (isCollider_iff.mp hc).1
  exact iff_of_false (hnot_col hG p hpG) (hnot_col hH pH hpH)

/-- The three-vertex chain DAG `0 → 1 → 2` on `Fin 3`. -/
def vermaPearlChainDAG : DirectedMixedGraph (Fin 3) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  arc := ⊥
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc _ _ _ h := h

/-- Definitional component equations for `vermaPearlChainDAG`. -/
lemma vermaPearlChainDAG_def :
    vermaPearlChainDAG.arrow = (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) ∧
      vermaPearlChainDAG.arc = ⊥ := ⟨rfl, rfl⟩

/-- Directed-arrow characterization for `vermaPearlChainDAG`. -/
@[simp, grind =] theorem vermaPearlChainDAG_arrow (u v : Fin 3) :
    vermaPearlChainDAG.arrow u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := .rfl

/-- Bidirected-arc characterization for `vermaPearlChainDAG`. -/
@[simp, grind =] theorem vermaPearlChainDAG_arc : vermaPearlChainDAG.arc = ⊥ := by
  exact vermaPearlChainDAG_def.2

/-- The three-vertex fork DAG `0 ← 1 → 2` on `Fin 3`. -/
def vermaPearlForkDAG : DirectedMixedGraph (Fin 3) where
  toDigraph := ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩
  arc := ⊥
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc _ _ _ h := h

/-- Definitional component equations for `vermaPearlForkDAG`. -/
lemma vermaPearlForkDAG_def :
    vermaPearlForkDAG.arrow = (fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)) ∧
      vermaPearlForkDAG.arc = ⊥ := ⟨rfl, rfl⟩

/-- Directed-arrow characterization for `vermaPearlForkDAG`. -/
@[simp, grind =] theorem vermaPearlForkDAG_arrow (u v : Fin 3) :
    vermaPearlForkDAG.arrow u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := .rfl

/-- Bidirected-arc characterization for `vermaPearlForkDAG`. -/
@[simp, grind =] theorem vermaPearlForkDAG_arc : vermaPearlForkDAG.arc = ⊥ := by
  exact vermaPearlForkDAG_def.2

/-- The three-vertex collider DAG `0 → 1 ← 2` on `Fin 3`. -/
def vermaPearlColliderDAG : DirectedMixedGraph (Fin 3) where
  toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩
  arc := ⊥
  loopless_arrow := by intro v; fin_cases v <;> simp
  antisymm_arrow := by intro u v; fin_cases u <;> fin_cases v <;> simp
  disjoint_arrow_arc _ _ _ h := h

/-- Definitional component equations for `vermaPearlColliderDAG`. -/
lemma vermaPearlColliderDAG_def :
    vermaPearlColliderDAG.arrow = (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)) ∧
      vermaPearlColliderDAG.arc = ⊥ := ⟨rfl, rfl⟩

/-- Directed-arrow characterization for `vermaPearlColliderDAG`. -/
@[simp, grind =] theorem vermaPearlColliderDAG_arrow (u v : Fin 3) :
    vermaPearlColliderDAG.arrow u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := .rfl

/-- Bidirected-arc characterization for `vermaPearlColliderDAG`. -/
@[simp, grind =] theorem vermaPearlColliderDAG_arc : vermaPearlColliderDAG.arc = ⊥ := by
  exact vermaPearlColliderDAG_def.2

/-- **Three-vertex Verma–Pearl DAG witness**: `vermaPearlChainDAG` (`0 → 1 → 2`),
`vermaPearlForkDAG` (`0 ← 1 → 2`), and `vermaPearlColliderDAG` (`0 → 1 ← 2`) are DAGs on `Fin 3`
with identical undirected skeletons; `vermaPearlChainDAG` and `vermaPearlForkDAG` are Markov
equivalent, whereas neither is Markov equivalent to `vermaPearlColliderDAG`. -/
theorem vermaPearl_threeVertex_witness :
    vermaPearlChainDAG.IsDAG ∧ vermaPearlForkDAG.IsDAG ∧ vermaPearlColliderDAG.IsDAG ∧
      vermaPearlChainDAG.skeleton = vermaPearlForkDAG.skeleton ∧
      vermaPearlChainDAG.skeleton = vermaPearlColliderDAG.skeleton ∧
      vermaPearlChainDAG.MarkovEquiv vermaPearlForkDAG ∧
      ¬ vermaPearlChainDAG.MarkovEquiv vermaPearlColliderDAG ∧
      ¬ vermaPearlForkDAG.MarkovEquiv vermaPearlColliderDAG := by
  have hchain : vermaPearlChainDAG.IsDAG := by
    refine ⟨fun v hv ↦ ?_, rfl⟩
    have hlt : ∀ a b : Fin 3, TransGen vermaPearlChainDAG.arrow a b → a < b := by
      intro a b hab; induction hab with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v (hlt v v hv)
  have hfork : vermaPearlForkDAG.IsDAG := by
    refine ⟨fun v hv ↦ ?_, rfl⟩
    have htr : ∀ a b : Fin 3, TransGen vermaPearlForkDAG.arrow a b → a = 1 ∧ (b = 0 ∨ b = 2) := by
      intro a b hab; induction hab with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      | @tail c d _ hcd ih =>
        rcases ih with ⟨rfl, rfl | rfl⟩ <;> rcases hcd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    rcases htr v v hv with ⟨rfl, h | h⟩ <;> simp at h
  have hcol : vermaPearlColliderDAG.IsDAG := by
    refine ⟨fun v hv ↦ ?_, rfl⟩
    have htr : ∀ a b : Fin 3, TransGen vermaPearlColliderDAG.arrow a b →
        (a = 0 ∨ a = 2) ∧ b = 1 := by
      intro a b hab; induction hab with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      | @tail c d _ hcd ih =>
        rcases ih with ⟨rfl | rfl, rfl⟩ <;> rcases hcd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    rcases htr v v hv with ⟨h | h, rfl⟩ <;> simp at h
  have hsk1 : vermaPearlChainDAG.skeleton = vermaPearlForkDAG.skeleton := by
    ext u v; fin_cases u <;> fin_cases v <;> simp
  have hsk2 : vermaPearlChainDAG.skeleton = vermaPearlColliderDAG.skeleton := by
    ext u v; fin_cases u <;> fin_cases v <;> simp
  have huc1 : ∀ i k j : Fin 3,
      vermaPearlChainDAG.IsUnshieldedCollider i k j ↔
        vermaPearlForkDAG.IsUnshieldedCollider i k j := by
    intro i k j; fin_cases i <;> fin_cases k <;> fin_cases j <;> simp
  have hme12 : vermaPearlChainDAG.MarkovEquiv vermaPearlForkDAG :=
    (hchain.markovEquiv_iff_skeleton_and_unshieldedCollider hfork).mpr ⟨hsk1, huc1⟩
  have hcol_uc : vermaPearlColliderDAG.IsUnshieldedCollider 0 1 2 := by simp
  have hnot_chain_uc : ¬ vermaPearlChainDAG.IsUnshieldedCollider 0 1 2 := by simp
  have hnot_fork_uc : ¬ vermaPearlForkDAG.IsUnshieldedCollider 0 1 2 := by simp
  have hnot13 : ¬ vermaPearlChainDAG.MarkovEquiv vermaPearlColliderDAG := fun hme ↦
    hnot_chain_uc (((hchain.markovEquiv_iff_skeleton_and_unshieldedCollider hcol).mp hme).2 0 1 2
      |>.mpr hcol_uc)
  have hnot23 : ¬ vermaPearlForkDAG.MarkovEquiv vermaPearlColliderDAG := fun hme ↦
    hnot_fork_uc (((hfork.markovEquiv_iff_skeleton_and_unshieldedCollider hcol).mp hme).2 0 1 2
      |>.mpr hcol_uc)
  exact ⟨hchain, hfork, hcol, hsk1, hsk2, hme12, hnot13, hnot23⟩

end VermaPearl

end DirectedMixedGraph

end ProbabilityTheory




