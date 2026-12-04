module

public import PaperLib.Probability.AncestralGraph.Marginalization

/-!
# Marginalization Separation, Faithfulness, and the Latent Common-Cause Fork

Richardson–Spirtes marginalization separation theorem for directed ancestral graphs over arbitrary
vertex types `V : Type*`, establishing equivalence between $m$-separation in `G.marginalize M` and
$m$-separation in `G` among subsets of `↥Mᶜ`, closure of global ancestral Markovianity,
faithfulness, and graphical independence models under marginalization, and the three-vertex latent
common-cause fork witness showing that DAGs are not closed under marginalization while maximal
ancestral graphs are.

## Main declarations

- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.mem_ancestralHull_marginalize_iff`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.mSeparated_marginalize_iff`
- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isAncestralMarkov_marginalize`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isFaithful_marginalize`,
  `ProbabilityTheory.IsGraphicalIndepModel.marginalizeIndep`
- `ProbabilityTheory.latentForkDAG`, `ProbabilityTheory.isDAG_latentForkDAG`,
  `ProbabilityTheory.latentForkDAG_marginalize_arc`,
  `ProbabilityTheory.not_isDAG_marginalize_latentForkDAG`
-/

public section

open Function Relation

namespace ProbabilityTheory

namespace DirectedMixedGraph

/-! ### 1. Ancestral Moralization Bridge and Marginalization Separation -/

section MarginalizeSeparation

variable {V : Type*}

/-- **Ancestral-hull preservation under marginalization**: for any ancestral graph `G`, latent set
`M`, subset `S : Set (↥Mᶜ)`, and observed vertex `u : ↥Mᶜ`,
`u ∈ (G.marginalize M).ancestralHull S` iff `u.1 ∈ G.ancestralHull (Subtype.val '' S)`. -/
theorem IsAncestral.mem_ancestralHull_marginalize_iff {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) (M : Set V) (S : Set (↥Mᶜ)) (u : ↥Mᶜ) :
    u ∈ (G.marginalize M).ancestralHull S ↔ u.1 ∈ G.ancestralHull (Subtype.val '' S) := by
  simp only [mem_ancestralHull_iff, ← mem_ancestors_iff]
  refine ⟨fun h ↦ h.elim (fun hu ↦ .inl ⟨u, hu, rfl⟩) fun ⟨v, hv, huv⟩ ↦
      .inr ⟨v.1, ⟨v, hv, rfl⟩, (hG.ancestors_marginalize_iff M u v).mp huv⟩,
    fun h ↦ h.elim (fun ⟨v, hv, heq⟩ ↦ .inl (Subtype.val_injective heq ▸ hv))
      fun ⟨_, ⟨v, hv, rfl⟩, huv⟩ ↦ .inr ⟨v, hv, (hG.ancestors_marginalize_iff M u v).mpr huv⟩⟩

private lemma getVert_append_left {H : SimpleGraph V} {a x b : V} (p : H.Walk a x)
    (q : H.Walk x b) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  simp only [SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]

private lemma getVert_append_right {H : SimpleGraph V} {a x b : V} (p : H.Walk a x)
    (q : H.Walk x b) {i : ℕ} (hi : p.length ≤ i) :
    (p.append q).getVert i = q.getVert (i - p.length) := by
  have hnot : ¬ i < p.length := not_lt_of_ge hi
  simp only [SimpleGraph.Walk.getVert_append, hnot, ↓reduceIte]

private lemma exists_lt_getVert_eq_of_not_isPath {W : Type*} {H : SimpleGraph W} {a b : W}
    {p : H.Walk a b} (hnot : ¬ p.IsPath) :
    ∃ i j : ℕ, i < j ∧ j ≤ p.length ∧ p.getVert i = p.getVert j := by
  by_contra hno; push Not at hno; rw [SimpleGraph.Walk.isPath_def] at hnot
  refine hnot (List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_)
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hi' : i ≤ p.length := by have := p.length_support; omega
  have hj' : j ≤ p.length := by have := p.length_support; omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [(hno i j hlt hj' heq).elim, rfl, (hno j i hgt hi' heq.symm).elim]

private lemma path_getVert_ne {W : Type*} {H : SimpleGraph W} {a b : W} {p : H.Walk a b}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hne : i ≠ j) :
    p.getVert i ≠ p.getVert j := fun heq ↦
  hne (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; exact hi)
    (by rw [Set.mem_ofPred_eq]; exact hj) heq)

private lemma mem_of_mem_ancestors_of_isAncestralSet {G : DirectedMixedGraph V} {U : Set V}
    (hU : G.IsAncestralSet U) {x y : V} (hxy : x ∈ G.ancestors y) (hy : y ∈ U) : x ∈ U := by
  rw [mem_ancestors_iff] at hxy
  induction hxy with
  | single harr => exact isAncestralSet_iff.mp hU harr hy
  | tail _ harr ih => exact ih (isAncestralSet_iff.mp hU harr hy)

private lemma mem_ancestralSet_right_of_isInducingPathRel {G : DirectedMixedGraph V} {U M : Set V}
    (hU : G.IsAncestralSet U) {u v : V} (hu : u ∈ U) (hv : v ∈ U) {p : G.skeleton.Walk u v}
    (hp : G.IsInducingPathRel M p) :
    ∀ d : ℕ, ∀ k : ℕ, p.length - k = d → k < p.length →
      ¬ G.HasHead (p.getVert (k + 1)) (p.getVert k) → p.getVert k ∈ U
  | 0, _, hd, hk, _ => by omega
  | d + 1, k, hd, hk, hnh => by
    have hU_anc : G.ancestors u ∪ G.ancestors v ⊆ U := by
      rintro z (hzu | hzv)
      · exact mem_of_mem_ancestors_of_isAncestralSet hU hzu hu
      · exact mem_of_mem_ancestors_of_isAncestralSet hU hzv hv
    have hfwd := arrow_of_skeleton_adj_of_not_hasHead (p.adj_getVert_succ hk).symm hnh
    rcases eq_or_lt_of_le (by omega : k + 1 ≤ p.length) with heq | hlt
    · have hv' : p.getVert (k + 1) ∈ U := by rw [heq, p.getVert_length]; exact hv
      exact isAncestralSet_iff.mp hU hfwd hv'
    · by_cases hbwd : G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))
      · exact isAncestralSet_iff.mp hU hfwd
          (hU_anc (((isInducingPathRel_iff.mp hp).2.2 k hlt).2 ⟨hasHead_iff.mpr (.inl hfwd), hbwd⟩))
      · exact isAncestralSet_iff.mp hU hfwd
          (mem_ancestralSet_right_of_isInducingPathRel hU hu hv hp d (k + 1) (by omega) hlt hbwd)

private lemma mem_ancestralSet_of_isInducingPathRel {G : DirectedMixedGraph V} {U M : Set V}
    (hU : G.IsAncestralSet U) {u v : V} (hu : u ∈ U) (hv : v ∈ U) {p : G.skeleton.Walk u v}
    (hp : G.IsInducingPathRel M p) (k : ℕ) (hk : k ≤ p.length) : p.getVert k ∈ U := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simpa using hu
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · simpa using hv
  by_cases hr : ¬ G.HasHead (p.getVert (k + 1)) (p.getVert k)
  · exact mem_ancestralSet_right_of_isInducingPathRel hU hu hv hp (p.length - k) k rfl hk_lt hr
  push Not at hr
  by_cases hl : ¬ G.HasHead (p.getVert (k - 1)) (p.getVert k)
  · have hrev_nh :
        ¬ G.HasHead (p.reverse.getVert (p.length - k + 1)) (p.reverse.getVert (p.length - k)) := by
      rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
        Nat.sub_sub_self hk, show p.length - (p.length - k + 1) = k - 1 by omega]
      exact hl
    have hmem := mem_ancestralSet_right_of_isInducingPathRel hU hv hu hp.reverse k (p.length - k)
      (by rw [SimpleGraph.Walk.length_reverse]; omega)
      (by rw [SimpleGraph.Walk.length_reverse]; omega) hrev_nh
    rwa [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self hk] at hmem
  push Not at hl
  have hcol := ((isInducingPathRel_iff.mp hp).2.2 (k - 1) (by omega)).2
  rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hcol
  rcases hcol ⟨hl, hr⟩ with hzu | hzv
  · exact mem_of_mem_ancestors_of_isAncestralSet hU hzu hu
  · exact mem_of_mem_ancestors_of_isAncestralSet hU hzv hv

private lemma liftWalk_induce {G : DirectedMixedGraph V} {U : Set V} :
    ∀ {u v : V} (w : G.skeleton.Walk u v) (hu : u ∈ U) (hv : v ∈ U),
      (∀ k ≤ w.length, w.getVert k ∈ U) →
    ∃ w' : (G.induce U).skeleton.Walk ⟨u, hu⟩ ⟨v, hv⟩,
      w'.length = w.length ∧ ∀ k ≤ w.length, (w'.getVert k).1 = w.getVert k
  | _, _, .nil, hu, _, _ =>
    ⟨.nil, rfl, fun k hk ↦ by
      obtain rfl : k = 0 := by simpa using hk
      rfl⟩
  | u, v, .cons (v := y) hadj rest, hu, hv, hU => by
    have hy : y ∈ U := by simpa using hU 1 (by simp)
    obtain ⟨r', hr'_len, hr'_vert⟩ := liftWalk_induce rest hy hv fun k hk ↦ by
      simpa using hU (k + 1) (by simp; omega)
    have hadj' : (G.induce U).skeleton.Adj ⟨u, hu⟩ ⟨y, hy⟩ :=
      (G.induce_skeleton_adj U ⟨u, hu⟩ ⟨y, hy⟩).mpr hadj
    refine ⟨.cons hadj' r', by simp [hr'_len], fun k hk ↦ ?_⟩
    cases k with
    | zero => rfl
    | succ k' =>
      change k' + 1 ≤ rest.length + 1 at hk
      simpa using hr'_vert k' (by omega)

private lemma exists_path_noncollider_mem {G : DirectedMixedGraph V} {U M : Set V}
    {u v : U} (hne : u ≠ v) {w : (G.induce U).skeleton.Walk u v}
    (hw : ∀ k : ℕ, k + 1 < w.length →
      ¬ ((G.induce U).HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          (G.induce U).HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
        (w.getVert (k + 1)).1 ∈ M) :
    ∃ p : (G.induce U).skeleton.Walk u v, p.IsPath ∧ 1 ≤ p.length ∧
      ∀ k : ℕ, k + 1 < p.length →
        ¬ ((G.induce U).HasHead (p.getVert k) (p.getVert (k + 1)) ∧
            (G.induce U).HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
          (p.getVert (k + 1)).1 ∈ M := by
  suffices ∀ n : ℕ, ∀ (w : (G.induce U).skeleton.Walk u v), w.length = n →
      (∀ k : ℕ, k + 1 < w.length →
        ¬ ((G.induce U).HasHead (w.getVert k) (w.getVert (k + 1)) ∧
            (G.induce U).HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
          (w.getVert (k + 1)).1 ∈ M) →
      ∃ p : (G.induce U).skeleton.Walk u v, p.IsPath ∧ 1 ≤ p.length ∧
        ∀ k : ℕ, k + 1 < p.length →
          ¬ ((G.induce U).HasHead (p.getVert k) (p.getVert (k + 1)) ∧
              (G.induce U).HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
            (p.getVert (k + 1)).1 ∈ M from this w.length w rfl hw
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw_nc
    have hw_pos : 1 ≤ w.length := by
      by_contra h0
      have h0' : w.length = 0 := by omega
      have huv : u = v := by
        have := w.getVert_length; rw [h0', w.getVert_zero] at this; exact this
      exact hne huv
    by_cases hpath : w.IsPath
    · exact ⟨w, hpath, hw_pos, hw_nc⟩
    obtain ⟨i, j, hij, hjle, hxeq⟩ := exists_lt_getVert_eq_of_not_isPath hpath
    let q_r : (G.induce U).skeleton.Walk (w.getVert i) v := (w.drop j).copy hxeq.symm rfl
    let w' : (G.induce U).skeleton.Walk u v := (w.take i).append q_r
    have hw'_len : w'.length = i + (w.length - j) := by
      simp only [w', q_r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
        Nat.min_eq_left (by omega : i ≤ w.length)]
    refine ih w'.length (by omega) w' rfl fun k hk hnc ↦ ?_
    have htake_len : (w.take i).length = i := by
      simp [Nat.min_eq_left (by omega : i ≤ w.length)]
    rcases lt_trichotomy (k + 1) i with hlt | heq | hgt
    · have h0 : w'.getVert k = w.getVert k := by
        dsimp only [w']
        rw [getVert_append_left (w.take i) q_r (by omega), SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right (by omega : k ≤ i)]
      have h1 : w'.getVert (k + 1) = w.getVert (k + 1) := by
        dsimp only [w']
        rw [getVert_append_left (w.take i) q_r (by omega), SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right (by omega : k + 1 ≤ i)]
      have h2 : w'.getVert (k + 2) = w.getVert (k + 2) := by
        dsimp only [w']
        rw [getVert_append_left (w.take i) q_r (by omega), SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right (by omega : k + 2 ≤ i)]
      rw [h0, h1, h2] at hnc
      rw [h1]
      exact hw_nc k (by omega) hnc
    · have h0 : w'.getVert k = w.getVert (i - 1) := by
        dsimp only [w']
        rw [show k = i - 1 by omega, getVert_append_left (w.take i) q_r (by omega),
          SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i - 1 ≤ i)]
      have h1 : w'.getVert (k + 1) = w.getVert i := by
        dsimp only [w']
        rw [heq, getVert_append_left (w.take i) q_r (by omega), SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right le_rfl]
      have h2 : w'.getVert (k + 2) = w.getVert (j + 1) := by
        dsimp only [w', q_r]
        rw [getVert_append_right (w.take i) _ (by omega), htake_len,
          show k + 2 - i = 1 by omega, SimpleGraph.Walk.getVert_copy,
          SimpleGraph.Walk.drop_getVert]
      rw [h0, h1, h2] at hnc
      rw [h1]
      by_cases hl : (G.induce U).HasHead (w.getVert (i - 1)) (w.getVert i)
      · have hnon := hw_nc (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at hnon
        exact hxeq.symm ▸ hnon fun hc ↦ hnc ⟨hl, hxeq ▸ hc.2⟩
      · have hnon := hw_nc (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hnon
        exact hnon fun hc ↦ hl hc.1
    · let r := k - i
      have h0 : w'.getVert k = w.getVert (j + r) := by
        dsimp only [w', q_r]
        rw [getVert_append_right (w.take i) _ (by omega), htake_len,
          SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
      have h1 : w'.getVert (k + 1) = w.getVert (j + r + 1) := by
        dsimp only [w', q_r]
        rw [getVert_append_right (w.take i) _ (by omega), htake_len,
          show k + 1 - i = r + 1 by omega, SimpleGraph.Walk.getVert_copy,
          SimpleGraph.Walk.drop_getVert, Nat.add_assoc]
      have h2 : w'.getVert (k + 2) = w.getVert (j + r + 2) := by
        dsimp only [w', q_r]
        rw [getVert_append_right (w.take i) _ (by omega), htake_len,
          show k + 2 - i = r + 2 by omega, SimpleGraph.Walk.getVert_copy,
          SimpleGraph.Walk.drop_getVert, Nat.add_assoc]
      rw [h0, h1, h2] at hnc
      rw [h1]
      exact hw_nc (j + r) (by omega) hnc

private lemma augmentedAdj_of_subpath {G : DirectedMixedGraph V} {U : Set V} {a b : U}
    (p : (G.induce U).skeleton.Walk a b) (hp : p.IsPath) {i j : ℕ} (hij : i < j)
    (hj : j ≤ p.length)
    (hcol : ∀ k, i < k → k < j →
      (G.induce U).HasHead (p.getVert (k - 1)) (p.getVert k) ∧
        (G.induce U).HasHead (p.getVert (k + 1)) (p.getVert k)) :
    (G.induce U).augmentedGraph.Adj (p.getVert i) (p.getVert j) := by
  rw [augmentedGraph_adj]
  refine ⟨path_getVert_ne hp (by omega) hj hij.ne, ?_⟩
  have hti : (p.take j).getVert i = p.getVert i := by
    rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)]
  let q : (G.induce U).skeleton.Walk (p.getVert i) (p.getVert j) :=
    ((p.take j).drop i).copy hti rfl
  have hq_len : q.length = j - i := by
    simp [q, SimpleGraph.Walk.take_length, Nat.min_eq_left hj]
  have hq_vert : ∀ m ≤ j - i, q.getVert m = p.getVert (i + m) := fun m hm ↦ by
    simp [q, SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (by omega : i + m ≤ j)]
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
    have hm₁' : m₁ ≤ j - i := by have := q.length_support; omega
    have hm₂' : m₂ ≤ j - i := by have := q.length_support; omega
    rw [hq_vert m₁ hm₁', hq_vert m₂ hm₂'] at heq
    have hinj := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    exact Fin.ext (by omega : m₁ = m₂)
  refine ⟨q, isColliderPath_iff.mpr ⟨hq_path, isColliderWalk_iff.mpr ⟨by omega, fun k hk ↦ ?_⟩⟩⟩
  rw [hq_len] at hk
  rw [hq_vert k (by omega), hq_vert (k + 1) (by omega), hq_vert (k + 2) (by omega)]
  simpa [Nat.add_assoc] using hcol (i + k + 1) (by omega) (by omega)

private lemma exists_augmentedWalk_interior_mem_of_marginalize_adj {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {S : Set (↥Mᶜ)} :
    let H := G.marginalize M
    let U_H := H.ancestralHull S
    let U_G := G.ancestralHull (Subtype.val '' S)
    ∀ {u v : U_H}, (H.induce U_H).augmentedGraph.Adj u v →
      ∃ w : (G.induce U_G).augmentedGraph.Walk
          ⟨u.1.1, (hG.mem_ancestralHull_marginalize_iff M S u.1).mp u.2⟩
          ⟨v.1.1, (hG.mem_ancestralHull_marginalize_iff M S v.1).mp v.2⟩,
        ∀ z ∈ w.support,
          z.1 = u.1.1 ∨ z.1 = v.1.1 ∨ z.1 ∈ M := by
  intro H U_H U_G u v hadj
  have hUG_anc : G.IsAncestralSet U_G := G.isAncestralSet_ancestralHull _
  obtain ⟨hne, c, hc_path⟩ := (augmentedGraph_adj _ u v).mp hadj
  obtain ⟨_, hc_col⟩ := isColliderPath_iff.mp hc_path
  obtain ⟨hc_len, hc_heads⟩ := isColliderWalk_iff.mp hc_col
  have hex_G : ∀ d : ℕ, ∀ i : ℕ, c.length - i = d → (hi : i < c.length) →
      ∃ W : G.skeleton.Walk (c.getVert i).1.1 v.1.1,
        1 ≤ W.length ∧
        (H.HasHead (c.getVert (i + 1)).1 (c.getVert i).1 →
          G.HasHead (W.getVert 1) (c.getVert i).1.1) ∧
        (∀ m ≤ W.length, W.getVert m ∈ U_G) ∧
        (∀ m : ℕ, m + 1 < W.length →
          ¬ (G.HasHead (W.getVert m) (W.getVert (m + 1)) ∧
              G.HasHead (W.getVert (m + 2)) (W.getVert (m + 1))) →
            W.getVert (m + 1) ∈ M) := by
    intro d; induction d with
    | zero => intro i hd hi; omega
    | succ d ih =>
      intro i hd hi
      have hadj_i : H.skeleton.Adj (c.getVert i).1 (c.getVert (i + 1)).1 :=
        (H.induce_skeleton_adj U_H _ _).mp (c.adj_getVert_succ hi)
      obtain ⟨_, p, hp⟩ := (hG.marginalize_skeleton_adj M _ _).mp hadj_i
      have hi_UG : (c.getVert i).1.1 ∈ U_G :=
        (hG.mem_ancestralHull_marginalize_iff M S _).mp (c.getVert i).2
      have hi1_UG : (c.getVert (i + 1)).1.1 ∈ U_G :=
        (hG.mem_ancestralHull_marginalize_iff M S _).mp (c.getVert (i + 1)).2
      have hp_UG : ∀ m ≤ p.length, p.getVert m ∈ U_G :=
        mem_ancestralSet_of_isInducingPathRel hUG_anc hi_UG hi1_UG hp
      have hp_len : 1 ≤ p.length := (isInducingPathRel_iff.mp hp).2.1
      have hp_nc : ∀ m : ℕ, m + 1 < p.length →
          ¬ (G.HasHead (p.getVert m) (p.getVert (m + 1)) ∧
              G.HasHead (p.getVert (m + 2)) (p.getVert (m + 1))) →
            p.getVert (m + 1) ∈ M := fun m hm hnc ↦ by
        by_contra hnotM
        have hc_m := isCollider_iff.mp (((isInducingPathRel_iff.mp hp).2.2 m hm).1 hnotM)
        exact hnc ⟨hc_m.1, hc_m.2.1⟩
      have hstart : H.HasHead (c.getVert (i + 1)).1 (c.getVert i).1 →
          G.HasHead (p.getVert 1) (c.getVert i).1.1 := fun hh ↦
        hG.hasHead_start_of_isInducingPathRel hp ((marginalize_hasHead_iff G M _ _).mp hh).2.2
      rcases eq_or_lt_of_le (by omega : i + 1 ≤ c.length) with heq | hlt
      · have hvend : c.getVert (i + 1) = v := by rw [heq, c.getVert_length]
        let p' : G.skeleton.Walk (c.getVert i).1.1 v.1.1 :=
          p.copy rfl (congrArg (fun x : U_H ↦ x.1.1) hvend)
        refine ⟨p', by simpa [p'] using hp_len, fun hh ↦ by simpa [p'] using hstart hh,
          fun m hm ↦ by simpa [p'] using hp_UG m (by simpa [p'] using hm),
          fun m hm hnc ↦ ?_⟩
        simp only [p', SimpleGraph.Walk.getVert_copy] at hnc ⊢
        exact hp_nc m (by simpa [p'] using hm) hnc
      · obtain ⟨hh_l, hh_r⟩ := hc_heads i hlt
        rw [induce_hasHead] at hh_l hh_r
        obtain ⟨Q, hQ_len, hQ_start, hQ_UG, hQ_nc⟩ := ih (i + 1) (by omega) hlt
        have hend_p : G.HasHead (p.getVert (p.length - 1)) (c.getVert (i + 1)).1.1 :=
          hG.hasHead_end_of_isInducingPathRel hp ((marginalize_hasHead_iff G M _ _).mp hh_l).2.2
        have hstart_Q : G.HasHead (Q.getVert 1) (c.getVert (i + 1)).1.1 := hQ_start hh_r
        refine ⟨p.append Q, by rw [SimpleGraph.Walk.length_append]; omega,
          fun hh ↦ by rw [getVert_append_left p Q hp_len]; exact hstart hh,
          fun m hm ↦ ?_, fun m hm hnc ↦ ?_⟩
        · rw [SimpleGraph.Walk.length_append] at hm
          by_cases hm_le : m ≤ p.length
          · rw [getVert_append_left p Q hm_le]; exact hp_UG m hm_le
          · rw [getVert_append_right p Q (by omega)]; exact hQ_UG (m - p.length) (by omega)
        · rw [SimpleGraph.Walk.length_append] at hm
          rcases lt_trichotomy (m + 1) p.length with hlt' | heq' | hgt'
          · rw [getVert_append_left p Q (i := m) (by omega),
              getVert_append_left p Q (i := m + 1) (by omega),
              getVert_append_left p Q (i := m + 2) (by omega)] at hnc
            rw [getVert_append_left p Q (by omega)]
            exact hp_nc m hlt' hnc
          · have h0 : (p.append Q).getVert m = p.getVert (p.length - 1) := by
              rw [show m = p.length - 1 by omega, getVert_append_left p Q (by omega)]
            have h1 : (p.append Q).getVert (m + 1) = (c.getVert (i + 1)).1.1 := by
              rw [heq', getVert_append_left p Q le_rfl, p.getVert_length]
            have h2 : (p.append Q).getVert (m + 2) = Q.getVert 1 := by
              rw [show m + 2 = p.length + 1 by omega, getVert_append_right p Q (by omega),
                Nat.add_sub_cancel_left]
            rw [h0, h1, h2] at hnc
            exact (hnc ⟨hend_p, hstart_Q⟩).elim
          · let r := m - p.length
            have h0 : (p.append Q).getVert m = Q.getVert r :=
              getVert_append_right p Q (by omega)
            have h1 : (p.append Q).getVert (m + 1) = Q.getVert (r + 1) := by
              rw [getVert_append_right p Q (by omega)]; congr 1; omega
            have h2 : (p.append Q).getVert (m + 2) = Q.getVert (r + 2) := by
              rw [getVert_append_right p Q (by omega)]; congr 1; omega
            rw [h0, h1, h2] at hnc
            rw [h1]
            exact hQ_nc r (by omega) hnc
  obtain ⟨W₀, hW₀_len, -, hW₀_UG, hW₀_nc⟩ := hex_G c.length 0 (Nat.sub_zero _) hc_len
  let W : G.skeleton.Walk u.1.1 v.1.1 :=
    W₀.copy (congrArg (fun x : U_H ↦ x.1.1) c.getVert_zero) rfl
  let u' : U_G := ⟨u.1.1, (hG.mem_ancestralHull_marginalize_iff M S u.1).mp u.2⟩
  let v' : U_G := ⟨v.1.1, (hG.mem_ancestralHull_marginalize_iff M S v.1).mp v.2⟩
  have hne' : u' ≠ v' := fun heq ↦
    hne (Subtype.ext (Subtype.ext (congrArg (fun z : U_G ↦ z.1) heq)))
  obtain ⟨W_U, hWU_len, hWU_vert⟩ := liftWalk_induce W u'.2 v'.2 fun m hm ↦ by
    simpa [W] using hW₀_UG m (by simpa [W] using hm)
  obtain ⟨P, hP_path, hP_pos, hP_nc⟩ := exists_path_noncollider_mem hne' (w := W_U)
    fun m hm hnc ↦ by
      rw [hWU_len] at hm
      simp only [induce_hasHead, hWU_vert m (by omega), hWU_vert (m + 1) (by omega),
        hWU_vert (m + 2) (by omega)] at hnc
      rw [hWU_vert (m + 1) (by omega)]
      simp only [W, SimpleGraph.Walk.getVert_copy] at hnc ⊢
      exact hW₀_nc m (by simpa [W] using hm) hnc
  have hsplit : ∀ d : ℕ, ∀ i : ℕ, (hi : i ≤ P.length) → P.length - i = d →
      ((P.getVert i).1 = u.1.1 ∨ (P.getVert i).1 = v.1.1 ∨ (P.getVert i).1 ∈ M) →
      ∃ w : (G.induce U_G).augmentedGraph.Walk (P.getVert i) (P.getVert P.length),
        ∀ z ∈ w.support, z.1 = u.1.1 ∨ z.1 = v.1.1 ∨ z.1 ∈ M := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi hd hi_mem
      rcases eq_or_lt_of_le hi with rfl | hilt
      · exact ⟨.nil, by simp [P.getVert_length, v']⟩
      classical
      have hex_j : ∃ j : ℕ, i < j ∧ j ≤ P.length ∧ (j = P.length ∨ (P.getVert j).1 ∈ M) :=
        ⟨P.length, hilt, le_rfl, .inl rfl⟩
      let j := Nat.find hex_j
      have hj_spec : i < j ∧ j ≤ P.length ∧ (j = P.length ∨ (P.getVert j).1 ∈ M) :=
        Nat.find_spec hex_j
      obtain ⟨hij, hjle, hj_end⟩ := hj_spec
      have hcol_ij : ∀ k, i < k → k < j →
          (G.induce U_G).HasHead (P.getVert (k - 1)) (P.getVert k) ∧
            (G.induce U_G).HasHead (P.getVert (k + 1)) (P.getVert k) := fun k hik hkj ↦ by
        have hk_notM : (P.getVert k).1 ∉ M := fun hkM ↦
          Nat.find_min hex_j hkj ⟨hik, by omega, .inr hkM⟩
        by_contra hnc
        have hmem := hP_nc (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hmem
        exact hk_notM (hmem hnc)
      have hj_mem : (P.getVert j).1 = u.1.1 ∨ (P.getVert j).1 = v.1.1 ∨ (P.getVert j).1 ∈ M :=
        hj_end.elim (fun hjeq ↦ .inr (.inl (by rw [hjeq, P.getVert_length])))
          (fun hjM ↦ .inr (.inr hjM))
      obtain ⟨w_rest, hw_rest⟩ := ih (P.length - j) (by omega) j hjle rfl hj_mem
      refine ⟨.cons (augmentedAdj_of_subpath P hP_path hij hjle hcol_ij) w_rest, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ h ▸ hi_mem) (hw_rest z)
  obtain ⟨w₀, hw₀⟩ := hsplit P.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    (.inl (by simp [P.getVert_zero, u']))
  exact ⟨w₀.copy P.getVert_zero P.getVert_length, fun z hz ↦ hw₀ z (by simpa using hz)⟩

private def PreStep (G : DirectedMixedGraph V) (M : Set V) {u v : V}
    (γ : G.skeleton.Walk u v) : Prop :=
  1 ≤ γ.length ∧ ∀ k : ℕ, k + 1 < γ.length →
    γ.getVert (k + 1) ∈ M ∧
      ¬ (G.HasHead (γ.getVert k) (γ.getVert (k + 1)) ∧
          G.HasHead (γ.getVert (k + 2)) (γ.getVert (k + 1)))

private lemma PreStep.reverse {G : DirectedMixedGraph V} {M : Set V} {u v : V}
    {γ : G.skeleton.Walk u v} (hγ : PreStep G M γ) : PreStep G M γ.reverse := by
  refine ⟨by simpa using hγ.1, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_reverse] at hk
  have h0 : γ.reverse.getVert k = γ.getVert (γ.length - (k + 2) + 2) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : γ.reverse.getVert (k + 1) = γ.getVert (γ.length - (k + 2) + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  rw [h0, h1, SimpleGraph.Walk.getVert_reverse γ (k + 2)]
  obtain ⟨hm, hnc⟩ := hγ.2 (γ.length - (k + 2)) (by omega)
  exact ⟨hm, fun ⟨h1', h2'⟩ ↦ hnc ⟨h2', h1'⟩⟩

private lemma prepend_reverse_forward {G : DirectedMixedGraph V} {M : Set V} {u₀ x₀ y₀ : V}
    {δ : G.skeleton.Walk u₀ x₀}
    (hδ_arr : ∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1)))
    (hδ_M : ∀ k < δ.length, δ.getVert k ∈ M)
    {s : G.skeleton.Walk u₀ y₀} (hs : PreStep G M s) :
    PreStep G M (δ.reverse.append s) ∧
      (G.HasHead (s.getVert 1) u₀ → G.HasHead ((δ.reverse.append s).getVert 1) x₀) ∧
      (δ.reverse.append s).getVert ((δ.reverse.append s).length - 1) =
        s.getVert (s.length - 1) := by
  have hs_pos := hs.1
  refine ⟨⟨by rw [SimpleGraph.Walk.length_append]; omega, fun k hk ↦ ?_⟩,
    fun hh_s ↦ ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hk
    rcases lt_trichotomy (k + 1) δ.length with hlt | heq | hgt
    · have h0 : (δ.reverse.append s).getVert k = δ.getVert (δ.length - k) := by
        rw [getVert_append_left _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse]
      have h1 : (δ.reverse.append s).getVert (k + 1) = δ.getVert (δ.length - (k + 1)) := by
        rw [getVert_append_left _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse]
      rw [h0, h1]
      have harr := hδ_arr (δ.length - (k + 1)) (by omega)
      rw [show δ.length - (k + 1) + 1 = δ.length - k by omega] at harr
      exact ⟨hδ_M _ (by omega), fun hc ↦ not_hasHead_of_arrow harr hc.1⟩
    · have h0 : (δ.reverse.append s).getVert k = δ.getVert 1 := by
        rw [show k = δ.length - 1 by omega,
          getVert_append_left _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse, show δ.length - (δ.length - 1) = 1 by omega]
      have h1 : (δ.reverse.append s).getVert (k + 1) = δ.getVert 0 := by
        rw [heq, getVert_append_left _ _ (by rw [SimpleGraph.Walk.length_reverse]),
          SimpleGraph.Walk.getVert_reverse, Nat.sub_self]
      rw [h0, h1]
      have harr := hδ_arr 0 (by omega)
      exact ⟨hδ_M 0 (by omega), fun hc ↦ not_hasHead_of_arrow harr hc.1⟩
    · let r := k - δ.length
      have h0 : (δ.reverse.append s).getVert k = s.getVert r := by
        rw [getVert_append_right _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.length_reverse]
      have h1 : (δ.reverse.append s).getVert (k + 1) = s.getVert (r + 1) := by
        rw [getVert_append_right _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.length_reverse, show k + 1 - δ.length = r + 1 by omega]
      have h2 : (δ.reverse.append s).getVert (k + 2) = s.getVert (r + 2) := by
        rw [getVert_append_right _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.length_reverse, show k + 2 - δ.length = r + 2 by omega]
      rw [h0, h1, h2]
      exact hs.2 r (by omega)
  · rcases eq_or_lt_of_le (Nat.zero_le δ.length) with h0 | hpos
    · have hu_eq : u₀ = x₀ := by
        have := δ.getVert_length; rw [← h0, δ.getVert_zero] at this; exact this
      have hv1 : (δ.reverse.append s).getVert 1 = s.getVert 1 := by
        rw [getVert_append_right _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.length_reverse, ← h0, Nat.sub_zero]
      let z := s.getVert 1
      have hh' : G.HasHead z u₀ := hh_s
      rw [hu_eq] at hh'
      rwa [hv1]
    · have hv1 : (δ.reverse.append s).getVert 1 = δ.getVert (δ.length - 1) := by
        rw [getVert_append_left _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
          SimpleGraph.Walk.getVert_reverse]
      have harr := hδ_arr (δ.length - 1) (by omega)
      rw [show δ.length - 1 + 1 = δ.length by omega, δ.getVert_length] at harr
      rw [hv1]
      exact hasHead_iff.mpr (.inl harr)
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      getVert_append_right _ _ (by rw [SimpleGraph.Walk.length_reverse]; omega),
      SimpleGraph.Walk.length_reverse, show δ.length + s.length - 1 - δ.length = s.length - 1 by
        omega]

private def PreChain (G : DirectedMixedGraph V) (M : Set V) {U : Set (↥Mᶜ)} :
    Prop → U → List U → U → Prop
  | P, x, [], y =>
    ∃ γ : G.skeleton.Walk x.1.1 y.1.1, PreStep G M γ ∧
      (P → G.HasHead (γ.getVert 1) x.1.1)
  | P, x, z :: L, y =>
    ∃ γ : G.skeleton.Walk x.1.1 z.1.1, PreStep G M γ ∧
      (P → G.HasHead (γ.getVert 1) x.1.1) ∧
      G.HasHead (γ.getVert (γ.length - 1)) z.1.1 ∧
      PreChain G M True z L y

private lemma PreChain.imp {G : DirectedMixedGraph V} {M : Set V} {U : Set (↥Mᶜ)}
    {P Q : Prop} (hQP : Q → P) {x y : U} {L : List U}
    (hc : PreChain G M P x L y) : PreChain G M Q x L y := by
  cases L with
  | nil => obtain ⟨γ, hγ, hs⟩ := hc; exact ⟨γ, hγ, fun hQ ↦ hs (hQP hQ)⟩
  | cons z L' =>
    obtain ⟨γ, hγ, hs, he, hrest⟩ := hc
    exact ⟨γ, hγ, fun hQ ↦ hs (hQP hQ), he, hrest⟩

private lemma PreChain.dropBefore {G : DirectedMixedGraph V} {M : Set V} {U : Set (↥Mᶜ)} :
    ∀ {P : Prop} {x z y : U} {L₁ L₂ : List U},
      PreChain G M P x (L₁ ++ z :: L₂) y → PreChain G M True z L₂ y
  | _, _, _, _, [], _, ⟨_, _, _, _, hrest⟩ => hrest
  | _, _, _, _, _ :: _, _, ⟨_, _, _, _, hrest⟩ => hrest.dropBefore

private lemma PreChain.dropAfter {G : DirectedMixedGraph V} {M : Set V} {U : Set (↥Mᶜ)} :
    ∀ {P : Prop} {x z y : U} {L₁ L₂ : List U},
      PreChain G M P x (L₁ ++ z :: L₂) y → PreChain G M P x L₁ z
  | _, _, _, _, [], _, ⟨γ, hγ, hs, _, _⟩ => ⟨γ, hγ, hs⟩
  | _, _, _, _, _ :: _, _, ⟨γ, hγ, hs, he, hrest⟩ => ⟨γ, hγ, hs, he, hrest.dropAfter⟩

private lemma PreChain.glue {G : DirectedMixedGraph V} {M : Set V} {U : Set (↥Mᶜ)} :
    ∀ {P : Prop} {x z y : U} {L₁ L₂ L₃ : List U},
      PreChain G M P x (L₁ ++ z :: L₂ ++ z :: L₃) y →
        PreChain G M P x (L₁ ++ z :: L₃) y
  | _, _, _, _, [], _, _, h => by
    simp only [List.nil_append, List.cons_append] at h ⊢
    obtain ⟨γ, hγ, hs, he, hrest⟩ := h
    exact ⟨γ, hγ, hs, he, hrest.dropBefore⟩
  | _, _, _, _, w :: L₁', L₂, L₃, h => by
    simp only [List.cons_append] at h ⊢
    obtain ⟨γ, hγ, hs, he, hrest⟩ := h
    exact ⟨γ, hγ, hs, he, PreChain.glue (L₁ := L₁') (L₂ := L₂) (L₃ := L₃) hrest⟩

private lemma exists_split_of_not_nodup {α : Type*} :
    ∀ {L : List α}, ¬ L.Nodup → ∃ (L₁ L₂ L₃ : List α) (z : α), L = L₁ ++ z :: L₂ ++ z :: L₃
  | [], h => (h List.nodup_nil).elim
  | z :: L', h => by
    rw [List.nodup_cons] at h; push Not at h
    by_cases hz : z ∈ L'
    · obtain ⟨L₂, L₃, rfl⟩ := List.mem_iff_append.mp hz
      exact ⟨[], L₂, L₃, z, rfl⟩
    · obtain ⟨L₁, L₂, L₃, w, rfl⟩ := exists_split_of_not_nodup (h hz)
      exact ⟨z :: L₁, L₂, L₃, w, by simp [List.cons_append]⟩

private lemma PreChain.exists_nodup {G : DirectedMixedGraph V} {M : Set V} {U : Set (↥Mᶜ)}
    {u v : U} (hne : u ≠ v) {L : List U} (hc : PreChain G M False u L v) :
    ∃ L' : List U, (u :: L' ++ [v]).Nodup ∧ PreChain G M False u L' v := by
  suffices ∀ n : ℕ, ∀ L : List U, L.length = n → PreChain G M False u L v →
      ∃ L' : List U, (u :: L' ++ [v]).Nodup ∧ PreChain G M False u L' v from
    this L.length L rfl hc
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hcL
    by_cases huL : u ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp huL
      exact ih L₂.length (by simp [← hlen]; omega) L₂ rfl (hcL.dropBefore.imp False.elim)
    by_cases hvL : v ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hvL
      exact ih L₁.length (by simp [← hlen]) L₁ rfl hcL.dropAfter
    by_cases hnd : L.Nodup
    · refine ⟨L, ?_, hcL⟩
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hmem ↦ (List.mem_append.mp hmem).elim huL fun hv' ↦
          hne (List.mem_singleton.mp hv'), ?_⟩
      refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, ?_⟩
      rintro x hx _ hy rfl
      rw [List.mem_singleton.mp hy] at hx
      exact hvL hx
    obtain ⟨L₁, L₂, L₃, z, rfl⟩ := exists_split_of_not_nodup hnd
    exact ih (L₁ ++ z :: L₃).length (by simp [← hlen]) (L₁ ++ z :: L₃) rfl hcL.glue

private def InducingChain (G : DirectedMixedGraph V) (M : Set V) {U : Set (↥Mᶜ)} :
    Prop → U → List U → U → Prop
  | P, x, [], y =>
    ∃ p : G.skeleton.Walk x.1.1 y.1.1, G.IsInducingPathRel M p ∧
      (P → G.HasHead (p.getVert 1) x.1.1)
  | P, x, z :: L, y =>
    ∃ p : G.skeleton.Walk x.1.1 z.1.1, G.IsInducingPathRel M p ∧
      (P → G.HasHead (p.getVert 1) x.1.1) ∧
      G.HasHead (p.getVert (p.length - 1)) z.1.1 ∧
      InducingChain G M True z L y

private lemma PreChain.toInducingChain {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {M : Set V} {U : Set (↥Mᶜ)} :
    ∀ {P : Prop} {x y : U} {L : List U},
      (x :: L ++ [y]).Nodup → PreChain G M P x L y → InducingChain G M P x L y
  | _, x, y, [], hnd, ⟨γ, hγ, hs⟩ => by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_singleton] at hnd
    have hxy : x.1.1 ≠ y.1.1 := fun h ↦ hnd.1 (Subtype.ext (Subtype.ext h))
    obtain ⟨p, hp, hp_s, -⟩ := hG.exists_isInducingPathRel_of_interior_mem hxy x.1.2 y.1.2
      hγ.1 (fun k hk ↦ (hγ.2 k hk).1) (fun k hk ↦ (hγ.2 k hk).2)
    exact ⟨p, hp, fun hP ↦ hp_s (hs hP)⟩
  | _, x, y, z :: L', hnd, ⟨γ, hγ, hs, he, hrest⟩ => by
    simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd
    have hxz : x.1.1 ≠ z.1.1 := fun h ↦ hnd.1 (.inl (Subtype.ext (Subtype.ext h)))
    obtain ⟨p, hp, hp_s, hp_e⟩ := hG.exists_isInducingPathRel_of_interior_mem hxz x.1.2 z.1.2
      hγ.1 (fun k hk ↦ (hγ.2 k hk).1) (fun k hk ↦ (hγ.2 k hk).2)
    exact ⟨p, hp, fun hP ↦ hp_s (hs hP), hp_e he,
      hrest.toInducingChain hG (by simpa [List.cons_append] using hnd.2)⟩

private def nextVert {U : Type*} (L : List U) (y : U) : U :=
  match L with
  | [] => y
  | w :: _ => w

private lemma InducingChain.stepOrColliderWalk {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {M : Set V} {S : Set (↥Mᶜ)} :
    let H := G.marginalize M
    let U_H := H.ancestralHull S
    ∀ {P : Prop} {x y : U_H} {L : List U_H},
      (x :: L ++ [y]).Nodup → InducingChain G M P x L y →
      (∃ L' : List U_H, L'.Sublist L ∧ L'.length < L.length ∧ InducingChain G M P x L' y) ∨
        ∃ c : (H.induce U_H).skeleton.Walk x y,
          c.support = x :: L ++ [y] ∧ c.getVert 1 = nextVert L y ∧
          (H.induce U_H).IsColliderWalk c := by
  intro H U_H P x y L
  induction L generalizing P x with
  | nil =>
    intro hnd ⟨p, hp, _⟩
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_singleton] at hnd
    have hadj : (H.induce U_H).skeleton.Adj x y :=
      (H.induce_skeleton_adj U_H x y).mpr
        ((hG.marginalize_skeleton_adj M x.1 y.1).mpr
          ⟨fun h ↦ hnd.1 (Subtype.ext h), p, hp⟩)
    exact .inr ⟨hadj.toWalk, by simp, by simp [nextVert], (isColliderPath_toWalk hadj).2⟩
  | cons z L' ih =>
    intro hnd ⟨p₁, hp₁, hs₁, he₁, hrest⟩
    have hnd_cons : ¬ x ∈ z :: (L' ++ [y]) ∧ (z :: (L' ++ [y])).Nodup := by
      simpa [List.cons_append] using List.nodup_cons.mp hnd
    have hxz : x ≠ z := fun h ↦ hnd_cons.1 (h ▸ List.mem_cons_self)
    have hadj_xz : (H.induce U_H).skeleton.Adj x z :=
      (H.induce_skeleton_adj U_H x z).mpr
        ((hG.marginalize_skeleton_adj M x.1 z.1).mpr
          ⟨fun h ↦ hxz (Subtype.ext h), p₁, hp₁⟩)
    let w := nextVert L' y
    by_cases hcol_H : H.HasHead x.1 z.1 ∧ H.HasHead w.1 z.1
    · rcases ih (by simpa [List.cons_append] using hnd_cons.2) hrest with
        ⟨L'', hsub, hlt, hc''⟩ | ⟨c', hc'_sup, hc'_v1, hc'_col⟩
      · exact .inl ⟨z :: L'', hsub.cons_cons z, Nat.succ_lt_succ hlt, p₁, hp₁, hs₁, he₁, hc''⟩
      · refine .inr ⟨.cons hadj_xz c', by simp [hc'_sup, List.cons_append],
          by simp [nextVert], ?_⟩
        rw [isColliderWalk_iff] at hc'_col ⊢
        refine ⟨by simp, fun k hk ↦ ?_⟩
        cases k with
        | zero =>
          simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ,
            induce_hasHead]
          rwa [hc'_v1]
        | succ k' =>
          change k' + 1 + 1 < c'.length + 1 at hk
          simpa using hc'_col.2 k' (by omega)
    · refine .inl ⟨L', List.sublist_cons_self z L', Nat.lt_succ_self _, ?_⟩
      cases L' with
      | nil =>
        obtain ⟨p₂, hp₂, hs₂⟩ := hrest
        have hzy : z ≠ y := by
          have := List.nodup_cons.mp hnd_cons.2
          exact fun h ↦ this.1 (by simp [h])
        have hxy : x.1.1 ≠ y.1.1 := fun h ↦
          hnd_cons.1 (List.mem_cons_of_mem z (by simp [Subtype.ext (Subtype.ext h)]))
        have hz_anc : z.1.1 ∈ G.ancestors x.1.1 ∪ G.ancestors y.1.1 := by
          by_cases h1 : H.HasHead x.1 z.1
          · have hnot2 : ¬ H.HasHead y.1 z.1 := fun h2 ↦ hcol_H ⟨h1, h2⟩
            rw [marginalize_hasHead_iff] at hnot2; push Not at hnot2
            exact .inr (hnot2 (fun h ↦ hzy (Subtype.ext h.symm)) ⟨p₂.reverse, hp₂.reverse⟩)
          · rw [marginalize_hasHead_iff] at h1; push Not at h1
            exact .inl (h1 (fun h ↦ hxz (Subtype.ext h)) ⟨p₁, hp₁⟩)
        obtain ⟨r, hr, hr_s, -⟩ := hG.exists_isInducingPathRel_of_append hxy x.1.2 y.1.2
          hp₁ hp₂ hz_anc he₁ (hs₂ trivial)
        exact ⟨r, hr, fun hP ↦ hr_s (hs₁ hP)⟩
      | cons w₀ L'' =>
        obtain ⟨p₂, hp₂, hs₂, he₂, hrest₂⟩ := hrest
        have hzw₀ : z ≠ w₀ := by
          have := List.nodup_cons.mp hnd_cons.2
          exact fun h ↦ this.1 (by simp [h])
        have hxw₀ : x.1.1 ≠ w₀.1.1 := fun h ↦
          hnd_cons.1 (List.mem_cons_of_mem z (by simp [Subtype.ext (Subtype.ext h)]))
        have hz_anc : z.1.1 ∈ G.ancestors x.1.1 ∪ G.ancestors w₀.1.1 := by
          by_cases h1 : H.HasHead x.1 z.1
          · have hnot2 : ¬ H.HasHead w₀.1 z.1 := fun h2 ↦ hcol_H ⟨h1, h2⟩
            rw [marginalize_hasHead_iff] at hnot2; push Not at hnot2
            exact .inr (hnot2 (fun h ↦ hzw₀ (Subtype.ext h.symm)) ⟨p₂.reverse, hp₂.reverse⟩)
          · rw [marginalize_hasHead_iff] at h1; push Not at h1
            exact .inl (h1 (fun h ↦ hxz (Subtype.ext h)) ⟨p₁, hp₁⟩)
        obtain ⟨r, hr, hr_s, hr_e⟩ := hG.exists_isInducingPathRel_of_append hxw₀ x.1.2 w₀.1.2
          hp₁ hp₂ hz_anc he₁ (hs₂ trivial)
        exact ⟨r, hr, fun hP ↦ hr_s (hs₁ hP), hr_e he₂, hrest₂⟩

private lemma exists_first_nonM_of_mem_ancestralHull {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {S : Set (↥Mᶜ)} {z : V}
    (hz : z ∈ G.ancestralHull (Subtype.val '' S)) :
    ∃ (w : (G.marginalize M).ancestralHull S) (δ : G.skeleton.Walk z w.1.1),
      (∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1))) ∧
      (∀ k < δ.length, δ.getVert k ∈ M) := by
  have hUG_anc : G.IsAncestralSet (G.ancestralHull (Subtype.val '' S)) :=
    G.isAncestralSet_ancestralHull _
  rcases mem_ancestralHull_iff.mp hz with ⟨x, hxS, rfl⟩ | ⟨y, ⟨x, hxS, rfl⟩, hzx⟩
  · exact ⟨⟨x, (G.marginalize M).subset_ancestralHull S hxS⟩, .nil,
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  · have hex_dir : ∀ {a b : V}, TransGen G.arrow a b →
        ∃ δ : G.skeleton.Walk a b, ∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1)) := by
      intro a b hab
      induction hab using TransGen.head_induction_on with
      | @single u hu =>
        refine ⟨.cons ((G.skeleton_adj u b).mpr (.inl hu)) .nil, fun k hk ↦ ?_⟩
        change k < 1 at hk; obtain rfl : k = 0 := by omega
        simpa using hu
      | @head u v huv _ ih =>
        obtain ⟨δ', hδ'⟩ := ih
        refine ⟨.cons ((G.skeleton_adj u v).mpr (.inl huv)) δ', fun k hk ↦ ?_⟩
        cases k with
        | zero => simpa using huv
        | succ k' => change k' + 1 < δ'.length + 1 at hk; exact hδ' k' (by omega)
    obtain ⟨δ₀, hδ₀⟩ := hex_dir hzx
    have hδ₀_UG : ∀ d : ℕ, ∀ k : ℕ, δ₀.length - k = d → k ≤ δ₀.length →
        δ₀.getVert k ∈ G.ancestralHull (Subtype.val '' S) := by
      intro d; induction d with
      | zero =>
        intro k hd hk
        obtain rfl : k = δ₀.length := by omega
        rw [δ₀.getVert_length]
        exact G.subset_ancestralHull _ ⟨x, hxS, rfl⟩
      | succ d ih =>
        intro k hd hk
        have hlt : k < δ₀.length := by omega
        exact isAncestralSet_iff.mp hUG_anc (hδ₀ k hlt) (ih (k + 1) (by omega) (by omega))
    classical
    have hex_m : ∃ m : ℕ, m ≤ δ₀.length ∧ δ₀.getVert m ∉ M :=
      ⟨δ₀.length, le_rfl, δ₀.getVert_length.symm ▸ x.2⟩
    let m := Nat.find hex_m
    have hm_spec : m ≤ δ₀.length ∧ δ₀.getVert m ∉ M := Nat.find_spec hex_m
    obtain ⟨hm_le, hm_notM⟩ := hm_spec
    let w₀ : ↥Mᶜ := ⟨δ₀.getVert m, hm_notM⟩
    have hw₀_UH : w₀ ∈ (G.marginalize M).ancestralHull S :=
      (hG.mem_ancestralHull_marginalize_iff M S w₀).mpr (hδ₀_UG (δ₀.length - m) m rfl hm_le)
    let δ : G.skeleton.Walk z w₀.1 := δ₀.take m
    have hδ_len : δ.length = m := by simp [δ, SimpleGraph.Walk.take_length, Nat.min_eq_left hm_le]
    refine ⟨⟨w₀, hw₀_UH⟩, δ, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hδ_len] at hk
      simp only [δ, SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ m),
        Nat.min_eq_right (by omega : k + 1 ≤ m)]
      exact hδ₀ k (by omega)
    · rw [hδ_len] at hk
      simp only [δ, SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ m)]
      by_contra hk_notM
      exact Nat.find_min hex_m hk ⟨by omega, hk_notM⟩

private lemma marginalize_augmentedAdj_of_walk_interior_mem {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {S : Set (↥Mᶜ)} :
    let H := G.marginalize M
    let U_H := H.ancestralHull S
    let U_G := G.ancestralHull (Subtype.val '' S)
    ∀ {u v : U_H}, u ≠ v →
      ∀ (w₀ : (G.induce U_G).augmentedGraph.Walk
        ⟨u.1.1, (hG.mem_ancestralHull_marginalize_iff M S u.1).mp u.2⟩
        ⟨v.1.1, (hG.mem_ancestralHull_marginalize_iff M S v.1).mp v.2⟩),
      (∀ k : ℕ, k + 1 < w₀.length → (w₀.getVert (k + 1)).1 ∈ M) →
      (H.induce U_H).augmentedGraph.Adj u v := by
  intro H U_H U_G u v hne w₀ hw₀_M
  let u' : U_G := ⟨u.1.1, (hG.mem_ancestralHull_marginalize_iff M S u.1).mp u.2⟩
  let v' : U_G := ⟨v.1.1, (hG.mem_ancestralHull_marginalize_iff M S v.1).mp v.2⟩
  have hne' : u' ≠ v' := fun heq ↦
    hne (Subtype.ext (Subtype.ext (congrArg (fun z : U_G ↦ z.1) heq)))
  have hw₀_pos : 1 ≤ w₀.length := by
    by_contra h0
    have h0' : w₀.length = 0 := by omega
    have huv : u' = v' := by
      have := w₀.getVert_length; rw [h0', w₀.getVert_zero] at this; exact this
    exact hne' huv
  have hex_Q : ∀ {a b : U_G} (w : (G.induce U_G).augmentedGraph.Walk a b),
      1 ≤ w.length → (∀ k : ℕ, k + 1 < w.length → (w.getVert (k + 1)).1 ∈ M) →
      ∃ Q : G.skeleton.Walk a.1 b.1, 1 ≤ Q.length ∧
        (∀ m ≤ Q.length, Q.getVert m ∈ U_G) ∧
        (∀ m : ℕ, m + 1 < Q.length →
          ¬ (G.HasHead (Q.getVert m) (Q.getVert (m + 1)) ∧
              G.HasHead (Q.getVert (m + 2)) (Q.getVert (m + 1))) →
            Q.getVert (m + 1) ∈ M) := by
    intro a b w
    induction w with
    | nil => intro hpos; simp at hpos
    | @cons a b₁ c hadj rest ih =>
      intro _ hM
      obtain ⟨_, q, hq⟩ := (augmentedGraph_adj _ a b₁).mp hadj
      obtain ⟨_, hq_col⟩ := isColliderPath_iff.mp hq
      obtain ⟨hq_len, hq_heads⟩ := isColliderWalk_iff.mp hq_col
      let q' : G.skeleton.Walk a.1 b₁.1 := q.map (G.induceSkeletonHom U_G)
      have hq'_len : q'.length = q.length := SimpleGraph.Walk.length_map _ _
      have hq'_vert : ∀ m, q'.getVert m = (q.getVert m).1 := fun m ↦
        (SimpleGraph.Walk.getVert_map (G.induceSkeletonHom U_G) q m).trans
          (G.induceSkeletonHom_apply U_G (q.getVert m))
      cases rest with
      | nil =>
        refine ⟨q', by omega, fun m _ ↦ by rw [hq'_vert]; exact (q.getVert m).2,
          fun m hm hnc ↦ ?_⟩
        rw [hq'_len] at hm
        have hh := hq_heads m hm
        simp only [induce_hasHead] at hh
        rw [hq'_vert, hq'_vert, hq'_vert] at hnc
        exact (hnc hh).elim
      | cons hadj₂ rest₂ =>
        have hb₁_M : b₁.1 ∈ M := by simpa using hM 0 (by simp)
        obtain ⟨Q₂, hQ₂_len, hQ₂_UG, hQ₂_nc⟩ := ih (by simp) fun k hk ↦ by
          simpa using hM (k + 1) (by simp at hk ⊢; omega)
        refine ⟨q'.append Q₂, by rw [SimpleGraph.Walk.length_append]; omega,
          fun m hm ↦ ?_, fun m hm hnc ↦ ?_⟩
        · rw [SimpleGraph.Walk.length_append] at hm
          by_cases hm_le : m ≤ q'.length
          · rw [getVert_append_left q' Q₂ hm_le, hq'_vert]; exact (q.getVert m).2
          · rw [getVert_append_right q' Q₂ (by omega)]; exact hQ₂_UG (m - q'.length) (by omega)
        · rw [SimpleGraph.Walk.length_append] at hm
          rcases lt_trichotomy (m + 1) q'.length with hlt | heq | hgt
          · rw [getVert_append_left q' Q₂ (by omega), getVert_append_left q' Q₂ (by omega),
              getVert_append_left q' Q₂ (by omega), hq'_vert, hq'_vert, hq'_vert] at hnc
            have hh := hq_heads m (by omega)
            simp only [induce_hasHead] at hh
            exact (hnc hh).elim
          · rw [heq, getVert_append_left q' Q₂ le_rfl, q'.getVert_length]; exact hb₁_M
          · let r := m - q'.length
            have h0 : (q'.append Q₂).getVert m = Q₂.getVert r :=
              getVert_append_right q' Q₂ (by omega)
            have h1 : (q'.append Q₂).getVert (m + 1) = Q₂.getVert (r + 1) := by
              rw [getVert_append_right q' Q₂ (by omega)]; congr 1; omega
            have h2 : (q'.append Q₂).getVert (m + 2) = Q₂.getVert (r + 2) := by
              rw [getVert_append_right q' Q₂ (by omega)]; congr 1; omega
            rw [h0, h1, h2] at hnc
            rw [h1]
            exact hQ₂_nc r (by omega) hnc
  obtain ⟨Q, hQ_len, hQ_UG, hQ_nc⟩ := hex_Q w₀ hw₀_pos hw₀_M
  have hbuild_pre : ∀ d : ℕ, ∀ i : ℕ, Q.length - i = d → (hi : i < Q.length) →
      ∀ (P : Prop) (x : U_H) (δ_i : G.skeleton.Walk (Q.getVert i) x.1.1),
        (∀ k < δ_i.length, G.arrow (δ_i.getVert k) (δ_i.getVert (k + 1))) →
        (∀ k < δ_i.length, δ_i.getVert k ∈ M) →
        (P → G.HasHead (Q.getVert (i + 1)) (Q.getVert i)) →
        ∃ L : List U_H, PreChain G M P x L v := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hd hi P x δ_i hδi_arr hδi_M hP_head
      classical
      have hex_j : ∃ j : ℕ, i < j ∧ j ≤ Q.length ∧
          (j = Q.length ∨
            (G.HasHead (Q.getVert (j - 1)) (Q.getVert j) ∧
              G.HasHead (Q.getVert (j + 1)) (Q.getVert j))) :=
        ⟨Q.length, hi, le_rfl, .inl rfl⟩
      let j := Nat.find hex_j
      have hj_spec : i < j ∧ j ≤ Q.length ∧
          (j = Q.length ∨
            (G.HasHead (Q.getVert (j - 1)) (Q.getVert j) ∧
              G.HasHead (Q.getVert (j + 1)) (Q.getVert j))) :=
        Nat.find_spec hex_j
      obtain ⟨hij, hjle, hj_cond⟩ := hj_spec
      have hti : (Q.take j).getVert i = Q.getVert i := by
        rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)]
      let seg : G.skeleton.Walk (Q.getVert i) (Q.getVert j) :=
        ((Q.take j).drop i).copy hti rfl
      have hseg_len : seg.length = j - i := by
        simp [seg, SimpleGraph.Walk.take_length, Nat.min_eq_left hjle]
      have hseg_vert : ∀ r ≤ j - i, seg.getVert r = Q.getVert (i + r) := fun r hr ↦ by
        simp [seg, SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right (by omega : i + r ≤ j)]
      have hseg_pre : PreStep G M seg := by
        refine ⟨by omega, fun k hk ↦ ?_⟩
        rw [hseg_len] at hk
        rw [hseg_vert k (by omega), hseg_vert (k + 1) (by omega), hseg_vert (k + 2) (by omega)]
        have hnc : ¬ (G.HasHead (Q.getVert (i + k)) (Q.getVert (i + (k + 1))) ∧
            G.HasHead (Q.getVert (i + (k + 2))) (Q.getVert (i + (k + 1)))) := fun hc ↦
          Nat.find_min hex_j (by omega : i + (k + 1) < j)
            ⟨by omega, by omega, .inr (by simpa [Nat.add_assoc] using hc)⟩
        exact ⟨hQ_nc (i + k) (by omega) (by simpa [Nat.add_assoc] using hnc),
          by simpa [Nat.add_assoc] using hnc⟩
      obtain ⟨hleft_pre, hleft_s, hleft_end⟩ := prepend_reverse_forward hδi_arr hδi_M hseg_pre
      rcases eq_or_lt_of_le hjle with hj_eq | hj_lt
      · have hvend : Q.getVert j = v.1.1 := by rw [hj_eq, Q.getVert_length]
        let γ : G.skeleton.Walk x.1.1 v.1.1 := (δ_i.reverse.append seg).copy rfl hvend
        refine ⟨[], γ, ⟨by simpa [γ] using hleft_pre.1, fun k hk ↦ ?_⟩, fun hP ↦ ?_⟩
        · simp only [γ, SimpleGraph.Walk.getVert_copy]
          exact hleft_pre.2 k (by simpa [γ] using hk)
        · simp only [γ, SimpleGraph.Walk.getVert_copy]
          refine hleft_s ?_
          rw [hseg_vert 1 (by omega)]
          exact hP_head hP
      · have hj_col : G.HasHead (Q.getVert (j - 1)) (Q.getVert j) ∧
            G.HasHead (Q.getVert (j + 1)) (Q.getVert j) :=
          hj_cond.elim (fun heq ↦ (hj_lt.ne heq).elim) id
        obtain ⟨w_j, δ_j, hδj_arr, hδj_M⟩ :=
          exists_first_nonM_of_mem_ancestralHull hG (hQ_UG j hjle)
        let γ₁ := δ_i.reverse.append seg
        obtain ⟨hrev_pre, hrev_s, hrev_end⟩ :=
          prepend_reverse_forward hδj_arr hδj_M hleft_pre.reverse
        let γ : G.skeleton.Walk x.1.1 w_j.1.1 := (δ_j.reverse.append γ₁.reverse).reverse
        have hγ_pre : PreStep G M γ := hrev_pre.reverse
        have hγ_start : P → G.HasHead (γ.getVert 1) x.1.1 := fun hP ↦ by
          have hv1 : γ.getVert 1 = γ₁.getVert 1 := by
            rw [SimpleGraph.Walk.getVert_reverse, hrev_end, SimpleGraph.Walk.length_reverse,
              SimpleGraph.Walk.getVert_reverse,
              show γ₁.length - (γ₁.length - 1) = 1 by
                have h1 : 1 ≤ γ₁.length := hleft_pre.1; omega]
          rw [hv1]
          refine hleft_s ?_
          rw [hseg_vert 1 (by omega)]
          exact hP_head hP
        have hγ_end : G.HasHead (γ.getVert (γ.length - 1)) w_j.1.1 := by
          have hvend_γ : γ.getVert (γ.length - 1) = (δ_j.reverse.append γ₁.reverse).getVert 1 := by
            rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.getVert_reverse,
              show (δ_j.reverse.append γ₁.reverse).length -
                  ((δ_j.reverse.append γ₁.reverse).length - 1) = 1 by
                have h1 : 1 ≤ (δ_j.reverse.append γ₁.reverse).length := hrev_pre.1; omega]
          rw [hvend_γ]
          refine hrev_s ?_
          have hv1_rev : γ₁.reverse.getVert 1 = Q.getVert (j - 1) := by
            rw [SimpleGraph.Walk.getVert_reverse, hleft_end, hseg_len,
              hseg_vert (j - i - 1) (by omega), show i + (j - i - 1) = j - 1 by omega]
          rw [hv1_rev]
          exact hj_col.1
        obtain ⟨L_rest, hL_rest⟩ := ih (Q.length - j) (by omega) j rfl hj_lt True w_j δ_j
          hδj_arr hδj_M fun _ ↦ hj_col.2
        exact ⟨w_j :: L_rest, γ, hγ_pre, hγ_start, hγ_end, hL_rest⟩
  obtain ⟨L₀, hL₀⟩ := hbuild_pre Q.length 0 (Nat.sub_zero _) hQ_len False u
    (SimpleGraph.Walk.nil.copy Q.getVert_zero.symm rfl)
    (fun _ hk ↦ by simp at hk) (fun _ hk ↦ by simp at hk) False.elim
  obtain ⟨L₁, hnd₁, hpre₁⟩ := hL₀.exists_nodup hne
  have hind₁ : InducingChain G M False u L₁ v := hpre₁.toInducingChain hG hnd₁
  suffices ∀ n : ℕ, ∀ L : List U_H, L.length = n → (u :: L ++ [v]).Nodup →
      InducingChain G M False u L v → (H.induce U_H).augmentedGraph.Adj u v from
    this L₁.length L₁ rfl hnd₁ hind₁
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hndL hindL
    rcases hindL.stepOrColliderWalk hG hndL with ⟨L', hsub, hlt, hind'⟩ | ⟨c, hc_sup, -, hc_col⟩
    · have hnd' : (u :: L' ++ [v]).Nodup :=
        ((hsub.append_right [v]).cons_cons u).nodup hndL
      exact ih L'.length (hlen ▸ hlt) L' rfl hnd' hind'
    · rw [augmentedGraph_adj]
      have hc_path : c.IsPath := by rw [SimpleGraph.Walk.isPath_def, hc_sup]; exact hndL
      exact ⟨hne, c, isColliderPath_iff.mpr ⟨hc_path, hc_col⟩⟩

private lemma exists_path_avoiding {W : Type*} {K : SimpleGraph W} {C : Set W} {a b : W}
    (w : K.Walk a b) (hw : ∀ z ∈ w.support, z ∉ C) :
    ∃ p : K.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, z ∉ C := by
  suffices ∀ n : ℕ, ∀ w : K.Walk a b, w.length = n → (∀ z ∈ w.support, z ∉ C) →
      ∃ p : K.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, z ∉ C from this w.length w rfl hw
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hnoC
    by_cases hp : w.IsPath
    · exact ⟨w, hp, hnoC⟩
    obtain ⟨i, j, hij, hjle, hxeq⟩ := exists_lt_getVert_eq_of_not_isPath hp
    let w' : K.Walk a b := (w.take i).append ((w.drop j).copy hxeq.symm rfl)
    have hw'_len : w'.length = i + (w.length - j) := by
      simp [w', SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
        Nat.min_eq_left (by omega : i ≤ w.length)]
    refine ih w'.length (by omega) w' rfl fun z hz ↦ hnoC z ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_get.mp hz
    simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert]
    have hm_le : m ≤ w'.length := by have := w'.length_support; omega
    have htake_len : (w.take i).length = i := by
      simp [Nat.min_eq_left (by omega : i ≤ w.length)]
    by_cases hm_i : m ≤ i
    · have hv : w'.getVert m = w.getVert m := by
        dsimp only [w']
        rw [getVert_append_left (w.take i) _ (by omega), SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right hm_i]
      rw [hv]; exact SimpleGraph.Walk.getVert_mem_support _ _
    · have hv : w'.getVert m = w.getVert (j + (m - i)) := by
        dsimp only [w']
        rw [getVert_append_right (w.take i) _ (by omega), htake_len,
          SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
      rw [hv]; exact SimpleGraph.Walk.getVert_mem_support _ _

/-- **Richardson–Spirtes marginalization separation theorem**: on any ancestral graph `G`, subsets
`A`, `B`, `C` of `↥Mᶜ` are $m$-separated in `G.marginalize M` if and only if their images in `V`
are $m$-separated in `G`. -/
theorem IsAncestral.mSeparated_marginalize_iff {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    (M : Set V) (A B C : Set (↥Mᶜ)) :
    (G.marginalize M).MSeparated A B C ↔
      G.MSeparated (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C) := by
  let H := G.marginalize M
  have hH : H.IsAncestral := hG.isAncestral_marginalize M
  let S := A ∪ B ∪ C
  let A' := Subtype.val '' A
  let B' := Subtype.val '' B
  let C' := Subtype.val '' C
  have hS_eq : A' ∪ B' ∪ C' = Subtype.val '' S := by
    simp [S, A', B', C', Set.image_union]
  rw [hH.mSeparated_iff_separates_augmented_induce A B C,
    hG.mSeparated_iff_separates_augmented_induce A' B' C']
  let U_H := H.ancestralHull S
  let U_G := G.ancestralHull (Subtype.val '' S)
  change (H.induce U_H).augmentedGraph.SetSeparates (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
      (Subtype.val ⁻¹' C) ↔ _
  rw [hS_eq]
  change (H.induce U_H).augmentedGraph.SetSeparates (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
      (Subtype.val ⁻¹' C) ↔
    (G.induce U_G).augmentedGraph.SetSeparates (Subtype.val ⁻¹' A') (Subtype.val ⁻¹' B')
      (Subtype.val ⁻¹' C')
  simp only [SimpleGraph.setSeparates_iff]
  constructor
  · intro hsep_H x_G hxA y_G hyB w_G
    by_contra hnoC'; push Not at hnoC'
    obtain ⟨P_G, hPG_path, hPG_noC'⟩ := exists_path_avoiding w_G hnoC'
    obtain ⟨a₀, ha₀A, ha₀_eq⟩ := hxA
    obtain ⟨b₀, hb₀B, hb₀_eq⟩ := hyB
    let a_H : U_H := ⟨a₀, (hG.mem_ancestralHull_marginalize_iff M S a₀).mpr (ha₀_eq ▸ x_G.2)⟩
    let b_H : U_H := ⟨b₀, (hG.mem_ancestralHull_marginalize_iff M S b₀).mpr (hb₀_eq ▸ y_G.2)⟩
    have hrec : ∀ d : ℕ, ∀ i : ℕ, (hi : i ≤ P_G.length) → P_G.length - i = d →
        ∀ u_i : U_H, u_i.1.1 = (P_G.getVert i).1 →
        ∃ w_H : (H.induce U_H).augmentedGraph.Walk u_i b_H,
          ∀ z ∈ w_H.support, z.1 ∉ C := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hi hd u_i hu_i
        have hui_notC : u_i.1 ∉ C := fun huC ↦
          hPG_noC' (P_G.getVert i) (SimpleGraph.Walk.getVert_mem_support _ _)
            ⟨u_i.1, huC, hu_i⟩
        rcases eq_or_lt_of_le hi with rfl | hilt
        · have hub : u_i = b_H := Subtype.ext (Subtype.ext (by
            rw [hu_i, P_G.getVert_length]; exact hb₀_eq.symm))
          exact ⟨SimpleGraph.Walk.nil.copy rfl hub, by simp [hui_notC]⟩
        classical
        have hex_j : ∃ j : ℕ, i < j ∧ j ≤ P_G.length ∧ (P_G.getVert j).1 ∉ M :=
          ⟨P_G.length, hilt, le_rfl, P_G.getVert_length.symm ▸ hb₀_eq ▸ b₀.2⟩
        let j := Nat.find hex_j
        have hj_spec : i < j ∧ j ≤ P_G.length ∧ (P_G.getVert j).1 ∉ M := Nat.find_spec hex_j
        obtain ⟨hij, hjle, hj_notM⟩ := hj_spec
        let v_j : U_H := ⟨⟨(P_G.getVert j).1, hj_notM⟩,
          (hG.mem_ancestralHull_marginalize_iff M S _).mpr (P_G.getVert j).2⟩
        have huv_ne : u_i ≠ v_j := fun heq ↦
          path_getVert_ne hPG_path hi hjle hij.ne
            (Subtype.ext (by rw [← hu_i]; exact congrArg (fun x : U_H ↦ x.1.1) heq))
        have hti : (P_G.take j).getVert i = P_G.getVert i := by
          rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)]
        let seg_G : (G.induce U_G).augmentedGraph.Walk
            ⟨u_i.1.1, (hG.mem_ancestralHull_marginalize_iff M S u_i.1).mp u_i.2⟩
            ⟨v_j.1.1, (hG.mem_ancestralHull_marginalize_iff M S v_j.1).mp v_j.2⟩ :=
          ((P_G.take j).drop i).copy (by rw [hti]; exact Subtype.ext hu_i.symm) rfl
        have hseg_len : seg_G.length = j - i := by
          simp [seg_G, SimpleGraph.Walk.take_length, Nat.min_eq_left hjle]
        have hadj_H : (H.induce U_H).augmentedGraph.Adj u_i v_j :=
          marginalize_augmentedAdj_of_walk_interior_mem hG huv_ne seg_G fun k hk ↦ by
            rw [hseg_len] at hk
            have hv_k : seg_G.getVert (k + 1) = P_G.getVert (i + k + 1) := by
              simp [seg_G, SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.take_getVert,
                Nat.min_eq_right (by omega : i + (k + 1) ≤ j), Nat.add_assoc]
            rw [hv_k]
            by_contra hnotM
            exact Nat.find_min hex_j (by omega : i + k + 1 < j) ⟨by omega, by omega, hnotM⟩
        obtain ⟨w_rest, hw_rest⟩ := ih (P_G.length - j) (by omega) j hjle rfl v_j rfl
        refine ⟨.cons hadj_H w_rest, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ h ▸ hui_notC) (hw_rest z)
    obtain ⟨w_H, hw_H⟩ := hrec P_G.length 0 (Nat.zero_le _) (Nat.sub_zero _) a_H
      (by rw [P_G.getVert_zero]; exact ha₀_eq)
    obtain ⟨z, hz_sup, hz_C⟩ := hsep_H ha₀A hb₀B w_H
    exact hw_H z hz_sup hz_C
  · intro hsep_G a_H haA b_H hbB w_H
    by_contra hnoC; push Not at hnoC
    have hlift : ∀ {x y : U_H} (w : (H.induce U_H).augmentedGraph.Walk x y),
        (∀ z ∈ w.support, z.1 ∉ C) →
        ∃ w_G : (G.induce U_G).augmentedGraph.Walk
            ⟨x.1.1, (hG.mem_ancestralHull_marginalize_iff M S x.1).mp x.2⟩
            ⟨y.1.1, (hG.mem_ancestralHull_marginalize_iff M S y.1).mp y.2⟩,
          ∀ z ∈ w_G.support, z.1 ∉ C' := by
      intro x y w
      induction w with
      | nil =>
        rename_i u₀
        intro hnoC₀
        refine ⟨.nil, ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, forall_eq]
        rintro ⟨c, hcC, hceq⟩
        exact hnoC₀ u₀ (List.mem_singleton.mpr rfl) (Subtype.val_injective hceq.symm ▸ hcC)
      | @cons u₀ v₀ y₀ hadj rest ih =>
        intro hnoC₀
        have hu_noC : u₀.1 ∉ C := hnoC₀ u₀ (SimpleGraph.Walk.start_mem_support _)
        have hv_noC : v₀.1 ∉ C := hnoC₀ v₀ (List.mem_cons_of_mem u₀ rest.start_mem_support)
        obtain ⟨w_step, hw_step⟩ :=
          exists_augmentedWalk_interior_mem_of_marginalize_adj hG hadj
        obtain ⟨w_rest, hw_rest⟩ := ih fun z hz ↦ hnoC₀ z (List.mem_cons_of_mem u₀ hz)
        refine ⟨w_step.append w_rest, fun z hz ↦ ?_⟩
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append _ _ ▸ hz) with hz1 | hz2
        · rcases hw_step z hz1 with hzu | hzv | hzM
          · rintro ⟨c, hcC, hceq⟩
            exact hu_noC (Subtype.val_injective (hceq.trans hzu) ▸ hcC)
          · rintro ⟨c, hcC, hceq⟩
            exact hv_noC (Subtype.val_injective (hceq.trans hzv) ▸ hcC)
          · rintro ⟨c, -, hceq⟩
            exact c.2 (hceq ▸ hzM)
        · exact hw_rest z (List.mem_of_mem_tail hz2)
    obtain ⟨w_G, hw_G⟩ := hlift w_H hnoC
    obtain ⟨z, hz_sup, hz_C'⟩ := hsep_G ⟨a_H.1, haA, rfl⟩ ⟨b_H.1, hbB, rfl⟩ w_G
    exact hw_G z hz_sup hz_C'

/-! ### 2. Preservation of Global Markovianity, Faithfulness, and Graphical Models -/

/-- **Preservation of global ancestral Markovianity under marginalization**: if `J` is globally
Markovian to an ancestral graph `G`, then `marginalizeIndep J M` is globally Markovian to
`G.marginalize M`. -/
theorem IsAncestral.isAncestralMarkov_marginalize {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {J : Set V → Set V → Set V → Prop} (hM : G.IsAncestralMarkov J) (M : Set V) :
    (G.marginalize M).IsAncestralMarkov (marginalizeIndep J M) := by
  rw [isAncestralMarkov_iff]
  intro A B C hAB hAC hBC hsep
  have hinj := @Set.disjoint_image_of_injective (↥Mᶜ) V Subtype.val Subtype.val_injective
  rw [marginalizeIndep_iff]
  exact isAncestralMarkov_iff.mp hM (hinj hAB) (hinj hAC) (hinj hBC)
    ((hG.mSeparated_marginalize_iff M A B C).mp hsep)

/-- **Preservation of faithfulness under marginalization**: if `J` is faithful to an ancestral
graph `G`, then `marginalizeIndep J M` is faithful to `G.marginalize M`. -/
theorem IsAncestral.isFaithful_marginalize {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {J : Set V → Set V → Set V → Prop} (hF : G.IsFaithful J) (M : Set V) :
    (G.marginalize M).IsFaithful (marginalizeIndep J M) := by
  rw [isFaithful_iff]
  intro A B C hAB hAC hBC
  have hinj := @Set.disjoint_image_of_injective (↥Mᶜ) V Subtype.val Subtype.val_injective
  rw [marginalizeIndep_iff, isFaithful_iff.mp hF (hinj hAB) (hinj hAC) (hinj hBC),
    hG.mSeparated_marginalize_iff]

end MarginalizeSeparation

end DirectedMixedGraph

/-! ### 3. Closure of Graphical Independence Models and Latent Common-Cause Fork Witness -/

section GraphicalClosureAndForkWitness

/-- **Closure of graphical independence models under marginalization**: if `J` is faithful to some
maximal directed ancestral graph on `V`, then `marginalizeIndep J M` is faithful to a maximal
directed ancestral graph on `↥Mᶜ`. -/
theorem IsGraphicalIndepModel.marginalizeIndep {V : Type*} {J : Set V → Set V → Set V → Prop}
    (hJ : IsGraphicalIndepModel J) (M : Set V) :
    IsGraphicalIndepModel (ProbabilityTheory.marginalizeIndep J M) := by
  rw [isGraphicalIndepModel_iff] at hJ ⊢
  obtain ⟨G, hG_anc, -, hG_faith⟩ := hJ
  exact ⟨G.marginalize M, hG_anc.isAncestral_marginalize M, hG_anc.isMaximal_marginalize M,
    hG_anc.isFaithful_marginalize hG_faith M⟩

/-- The three-vertex *latent common-cause fork DAG* on `Fin 3` with directed arrows `2 → 0` and
`2 → 1` and no bidirected arcs, witnessing that DAGs are not closed under latent-variable
marginalization. -/
def latentForkDAG : DirectedMixedGraph (Fin 3) where
  toDigraph := ⟨fun u v ↦ u = 2 ∧ (v = 0 ∨ v = 1)⟩
  arc := ⊥
  loopless_arrow _ h := by rcases h with ⟨rfl, h⟩; simp at h
  antisymm_arrow _ _ h₁ h₂ := by rcases h₁ with ⟨rfl, rfl | rfl⟩ <;> simp at h₂
  disjoint_arrow_arc _ _ _ h := h

lemma latentForkDAG_def :
    latentForkDAG =
      { toDigraph := ⟨fun u v ↦ u = 2 ∧ (v = 0 ∨ v = 1)⟩
        arc := ⊥
        loopless_arrow := fun _ h ↦ by rcases h with ⟨rfl, h⟩; simp at h
        antisymm_arrow := fun _ _ h₁ h₂ ↦ by rcases h₁ with ⟨rfl, rfl | rfl⟩ <;> simp at h₂
        disjoint_arrow_arc := fun _ _ _ h ↦ h } := by
  rfl

@[simp, grind =] theorem latentForkDAG_arrow (u v : Fin 3) :
    latentForkDAG.arrow u v ↔ u = 2 ∧ (v = 0 ∨ v = 1) := .rfl

@[simp, grind =] theorem latentForkDAG_arc :
    latentForkDAG.arc = ⊥ := by
  rw [latentForkDAG_def]

/-- `latentForkDAG` is a directed acyclic graph (`IsDAG`). -/
theorem isDAG_latentForkDAG : latentForkDAG.IsDAG := by
  rw [DirectedMixedGraph.isDAG_iff, DirectedMixedGraph.isAcyclic_iff]
  refine ⟨fun v hv ↦ ?_, latentForkDAG_arc⟩
  have hgt : ∀ {a b : Fin 3}, TransGen latentForkDAG.arrow a b → b < a := by
    intro a b hab
    induction hab with
    | single h =>
      rw [latentForkDAG_arrow] at h
      rcases h with ⟨rfl, rfl | rfl⟩ <;> decide
    | tail _ h ih =>
      rw [latentForkDAG_arrow] at h
      rcases h with ⟨rfl, -⟩
      rw [Fin.lt_def] at ih
      have := a.isLt
      omega
  exact lt_irrefl v (hgt hv)

private lemma not_mem_ancestors_of_ne_two {u v : Fin 3} (hu : u ≠ 2) :
    u ∉ latentForkDAG.ancestors v := by
  rw [DirectedMixedGraph.mem_ancestors_iff]
  intro htr
  induction htr using TransGen.head_induction_on with
  | single harr => exact hu harr.1
  | head harr _ _ => exact hu harr.1

/-- Marginalizing the latent common cause `M = {2}` out of `latentForkDAG` produces a bidirected
arc `0 ↔ 1` between the two observed children. -/
theorem latentForkDAG_marginalize_arc :
    (latentForkDAG.marginalize ({2} : Set (Fin 3))).arc.Adj ⟨0, by simp⟩ ⟨1, by simp⟩ := by
  rw [DirectedMixedGraph.marginalize_arc_adj]
  refine ⟨by decide, ?_, not_mem_ancestors_of_ne_two (by decide),
    not_mem_ancestors_of_ne_two (by decide)⟩
  have hadj02 : latentForkDAG.skeleton.Adj 0 2 :=
    (latentForkDAG.skeleton_adj 0 2).mpr (.inr (.inl ⟨rfl, .inl rfl⟩))
  have hadj21 : latentForkDAG.skeleton.Adj 2 1 :=
    (latentForkDAG.skeleton_adj 2 1).mpr (.inl ⟨rfl, .inr rfl⟩)
  let p : latentForkDAG.skeleton.Walk 0 1 := .cons hadj02 (.cons hadj21 .nil)
  have hp_path : p.IsPath := by simp [p]
  refine ⟨p, DirectedMixedGraph.isInducingPathRel_iff.mpr ⟨hp_path, by simp [p], fun k hk ↦ ?_⟩⟩
  change k + 1 < 2 at hk; obtain rfl : k = 0 := by omega
  refine ⟨fun hnotM ↦ (hnotM (by simp [p])).elim, fun ⟨hh1, _⟩ ↦ ?_⟩
  have hnh : ¬ latentForkDAG.HasHead 0 2 :=
    DirectedMixedGraph.not_hasHead_of_arrow (u := 2) (v := 0) ⟨rfl, .inl rfl⟩
  dsimp only [p] at hh1
  rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ,
    SimpleGraph.Walk.getVert_zero] at hh1
  exact (hnh hh1).elim

/-- Marginalizing `M = {2}` out of `latentForkDAG` yields a maximal ancestral graph that is not a
DAG (`¬ IsDAG`). -/
theorem not_isDAG_marginalize_latentForkDAG :
    ¬ (latentForkDAG.marginalize ({2} : Set (Fin 3))).IsDAG := by
  rw [DirectedMixedGraph.isDAG_iff]
  rintro ⟨_, harc⟩
  have hadj := latentForkDAG_marginalize_arc
  rw [harc] at hadj
  exact hadj

end GraphicalClosureAndForkWitness

end ProbabilityTheory
