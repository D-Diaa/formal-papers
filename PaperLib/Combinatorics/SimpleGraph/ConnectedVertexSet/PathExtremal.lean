module

public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Path Extremality for Average Connected Vertex Set Size

Sharp lower bounds on the total and average sizes of connected vertex sets of finite connected
simple graphs, establishing that the path graph `pathGraph n` uniquely minimizes the average
connected vertex set size `A(G)` among all connected `n`-vertex simple graphs (Jamison's 1984
subtree theorem, the 2018 Kroeker–Mol–Oellermann conjecture, and the 2021 theorem of Vince and
Haslegrave), together with the strict global density bound `D(G) > 1 / 3` and its asymptotic
optimality along path graphs.

## Main declarations

- **Two non-cut-vertices lemma**:
  `PaperLib.SimpleGraph.exists_two_induce_compl_singleton_connected`.
- **Path extremality and equality characterization**:
  `PaperLib.SimpleGraph.card_add_two_mul_connectedSetCount_le`,
  `PaperLib.SimpleGraph.card_add_two_div_three_le_averageConnectedSetSize`,
  `PaperLib.SimpleGraph.averageConnectedSetSize_pathGraph_le`,
  `PaperLib.SimpleGraph.three_mul_connectedSetSizeSum_eq_iff_nonempty_iso_pathGraph`,
  `PaperLib.SimpleGraph.averageConnectedSetSize_eq_card_add_two_div_three_iff`,
  `PaperLib.SimpleGraph.card_add_two_div_three_mul_card_le_connectedSetDensity`,
  `PaperLib.SimpleGraph.one_third_lt_connectedSetDensity`.
- **Tree specializations (Jamison 1984)**:
  `PaperLib.SimpleGraph.IsTree.card_add_two_div_three_le_averageConnectedSetSize`,
  `PaperLib.SimpleGraph.IsTree.averageConnectedSetSize_eq_card_add_two_div_three_iff`,
  `PaperLib.SimpleGraph.IsTree.one_third_lt_connectedSetDensity`.
- **Asymptotic density threshold `1 / 3`**:
  `PaperLib.SimpleGraph.tendsto_connectedSetDensity_pathGraph`,
  `PaperLib.SimpleGraph.tendsto_connectedSetDensity_bot`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- R. E. Jamison, *On the average number of nodes in a subtree of a tree*, J. Combin. Theory Ser. B
  35 (1983), 207–223, DOI `10.1016/0095-8956(83)90049-7`.
- L. A. Székely and H. Wang, *On subtrees of trees*, Adv. in Appl. Math. 34 (2005), 138–155,
  DOI `10.1016/j.aam.2004.07.002`.
- J. Haslegrave, *Extremal results on average subtree density of series-reduced trees*, J. Combin.
  Theory Ser. B 107 (2014), 26–41, DOI `10.1016/j.jctb.2014.02.003`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Two Non-Cut-Vertices in Nontrivial Finite Connected Graphs -/

section TwoNonCut

private lemma induce_compl_singleton_connected_of_forall_dist_le {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u z : V} (hzu : z ≠ u) (hmax : ∀ w : V, G.dist u w ≤ G.dist u z) :
    (G.induce ({z}ᶜ : Set V)).Connected := by
  classical
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨u, hzu.symm⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  have hnot : z ∉ p.support := by
    intro hz
    have hlt : (p.takeUntil z hz).length < p.length :=
      p.length_takeUntil_lt_length hz (Ne.symm hw)
    have hle : G.dist u z ≤ (p.takeUntil z hz).length := dist_le _
    have hmax_w : G.dist u w ≤ G.dist u z := hmax w
    omega
  exact (p.induce ({z}ᶜ : Set V) fun y hy hzy ↦ hnot (hzy ▸ hy)).reachable

/-- Every finite connected simple graph on at least `2` vertices contains at least two distinct
vertices whose single-vertex deletions each leave a connected induced subgraph. -/
theorem exists_two_induce_compl_singleton_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    ∃ a b : V,
      a ≠ b ∧ (G.induce ({a}ᶜ : Set V)).Connected ∧ (G.induce ({b}ᶜ : Set V)).Connected := by
  obtain ⟨r, y, hry⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨b, -, hb_max⟩ := Finset.univ.exists_max_image (G.dist r) ⟨r, Finset.mem_univ r⟩
  have hbr : b ≠ r := by
    rintro rfl
    have hpos : 0 < G.dist b y := hG.pos_dist_of_ne hry
    have hle : G.dist b y ≤ G.dist b b := hb_max y (Finset.mem_univ y)
    simp only [dist_self] at hle
    omega
  have hb_conn : (G.induce ({b}ᶜ : Set V)).Connected :=
    induce_compl_singleton_connected_of_forall_dist_le hG hbr fun w ↦ hb_max w (Finset.mem_univ w)
  obtain ⟨a, -, ha_max⟩ := Finset.univ.exists_max_image (G.dist b) ⟨b, Finset.mem_univ b⟩
  have hab : a ≠ b := by
    rintro rfl
    have hpos : 0 < G.dist a r := hG.pos_dist_of_ne hbr
    have hle : G.dist a r ≤ G.dist a a := ha_max r (Finset.mem_univ r)
    simp only [dist_self] at hle
    omega
  have ha_conn : (G.induce ({a}ᶜ : Set V)).Connected :=
    induce_compl_singleton_connected_of_forall_dist_le hG hab fun w ↦ ha_max w (Finset.mem_univ w)
  exact ⟨a, b, hab, ha_conn, hb_conn⟩

end TwoNonCut

/-! ### 2. Shortest-Walk Injection and Fiber Bound on `Fin n` -/

section FinShortestWalk

private noncomputable def noncutFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter fun x ↦ W.erase x ∈ connectedSets G

private lemma mem_noncutFinset {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    {x : Fin n} :
    x ∈ noncutFinset G W ↔ x ∈ W ∧ W.erase x ∈ connectedSets G :=
  Finset.mem_filter

private lemma noncutFinset_subset {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    noncutFinset G W ⊆ W :=
  Finset.filter_subset _ W

private lemma card_noncutFinset_le {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    (noncutFinset G W).card ≤ W.card :=
  Finset.card_le_card (noncutFinset_subset G W)

private lemma two_le_card_noncutFinset {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    (hW : W ∈ connectedSets G) (hW2 : 2 ≤ W.card) :
    2 ≤ (noncutFinset G W).card := by
  have hcard : 2 ≤ Fintype.card (W : Set (Fin n)) := by simpa using hW2
  obtain ⟨a, b, hab, ha, hb⟩ :=
    exists_two_induce_compl_singleton_connected (mem_connectedSets.mp hW) hcard
  have himg : ∀ z : (W : Set (Fin n)),
      Subtype.val '' ({z}ᶜ : Set (W : Set (Fin n))) =
        ((W.erase z.1 : Finset (Fin n)) : Set (Fin n)) := fun z ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.exists,
      Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun ⟨u, huW, huz, huy⟩ ↦ ?_,
      fun ⟨hyz, hyW⟩ ↦ ⟨y, hyW, fun h ↦ hyz (congrArg (·.1) h), rfl⟩⟩
    subst huy
    exact ⟨fun h ↦ huz (Subtype.ext h), huW⟩
  have ha_mem : a.1 ∈ noncutFinset G W := by
    rw [mem_noncutFinset]
    refine ⟨a.2, mem_connectedSets.mpr ?_⟩
    rw [← himg a, ← induce_induce_connected_iff]
    exact ha
  have hb_mem : b.1 ∈ noncutFinset G W := by
    rw [mem_noncutFinset]
    refine ⟨b.2, mem_connectedSets.mpr ?_⟩
    rw [← himg b, ← induce_induce_connected_iff]
    exact hb
  exact Finset.one_lt_card.mpr ⟨a.1, ha_mem, b.1, hb_mem, fun h ↦ hab (Subtype.ext h)⟩

private noncomputable def allowedPairs {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) : Finset (Fin n × Bool) :=
  if W.card < 2 then ∅
  else W.image (fun x ↦ (x, false)) ∪ (W \ noncutFinset G W).image (fun x ↦ (x, true))

private lemma mem_allowedPairs_of_false {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    {x : Fin n} (hW2 : 2 ≤ W.card) (hx : x ∈ W) :
    (x, false) ∈ allowedPairs G W := by
  have hlt : ¬W.card < 2 := by omega
  simp only [allowedPairs, hlt, ↓reduceIte, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨x, hx, rfl⟩

private lemma mem_allowedPairs_of_not_noncut {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    {x : Fin n} (hW2 : 2 ≤ W.card) (hx : x ∈ W) (hnc : x ∉ noncutFinset G W) (b : Bool) :
    (x, b) ∈ allowedPairs G W := by
  cases b with
  | false => exact mem_allowedPairs_of_false hW2 hx
  | true =>
      have hlt : ¬W.card < 2 := by omega
      simp only [allowedPairs, hlt, ↓reduceIte, Finset.mem_union, Finset.mem_image,
        Finset.mem_sdiff]
      exact Or.inr ⟨x, ⟨hx, hnc⟩, rfl⟩

private lemma card_allowedPairs_eq_of_two_le {n : ℕ} (G : SimpleGraph (Fin n))
    {W : Finset (Fin n)} (hW2 : 2 ≤ W.card) :
    (allowedPairs G W).card = 2 * W.card - (noncutFinset G W).card := by
  have hlt : ¬W.card < 2 := by omega
  have hdisj : Disjoint (W.image fun x ↦ (x, false))
      ((W \ noncutFinset G W).image fun x ↦ (x, true)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hp2
    cases heq
  have hinj_f : Function.Injective (fun x : Fin n ↦ (x, false)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hinj_t : Function.Injective (fun x : Fin n ↦ (x, true)) := fun _ _ h ↦ (Prod.mk.inj h).1
  simp only [allowedPairs, hlt, ↓reduceIte]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_f,
    Finset.card_image_of_injective _ hinj_t]
  have hsdiff := Finset.card_sdiff_add_card_eq_card (noncutFinset_subset G W)
  omega

private lemma card_allowedPairs_le {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    (hW : W ∈ connectedSets G) :
    (allowedPairs G W).card ≤ 2 * (W.card - 1) := by
  by_cases hW2 : 2 ≤ W.card
  · rw [card_allowedPairs_eq_of_two_le G hW2]
    have hnc := two_le_card_noncutFinset hW hW2
    omega
  · have hlt : W.card < 2 := by omega
    simp [allowedPairs, hlt]

private noncomputable def recoverComp {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (s₀ : Fin n) (hs₀ : s₀ ∈ S) : Finset (Fin n) :=
  @Finset.filter _
    (fun y : Fin n ↦ ∃ hy : y ∈ S, (G.induce (S : Set (Fin n))).Reachable ⟨s₀, hs₀⟩ ⟨y, hy⟩)
    (Classical.decPred _) S

private lemma mem_recoverComp {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {s₀ y : Fin n} {hs₀ : s₀ ∈ S} :
    y ∈ recoverComp G S s₀ hs₀ ↔
      ∃ hy : y ∈ S, (G.induce (S : Set (Fin n))).Reachable ⟨s₀, hs₀⟩ ⟨y, hy⟩ := by
  rw [recoverComp, @Finset.mem_filter _ _ (Classical.decPred _) S y]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hy, h⟩ ↦ ⟨hy, hy, h⟩⟩

private noncomputable def recoverSet {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (x : Fin n) (b : Bool) : Finset (Fin n) :=
  if h : (W.erase x).Nonempty then
    let C₀ := recoverComp G (W.erase x) ((W.erase x).min' h) ((W.erase x).min'_mem h)
    if b then (W.erase x) \ C₀ else C₀
  else ∅

private lemma recoverSet_false {n : ℕ} (G : SimpleGraph (Fin n))
    {W : Finset (Fin n)} {x : Fin n} (h : (W.erase x).Nonempty) :
    recoverSet G W x false =
      recoverComp G (W.erase x) ((W.erase x).min' h) ((W.erase x).min'_mem h) := by
  simp [recoverSet, h]

private lemma recoverSet_true {n : ℕ} (G : SimpleGraph (Fin n))
    {W : Finset (Fin n)} {x : Fin n} (h : (W.erase x).Nonempty) :
    recoverSet G W x true =
      (W.erase x) \ recoverComp G (W.erase x) ((W.erase x).min' h) ((W.erase x).min'_mem h) := by
  simp [recoverSet, h]

private lemma reachable_induce_union_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {A B S : Finset (Fin n)} (hAB : S = A ∪ B)
    (hA : A ∈ connectedSets G) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    {s₀ : Fin n} (hs₀A : s₀ ∈ A) (hs₀S : s₀ ∈ S) {y : Fin n} (hyS : y ∈ S) :
    (G.induce (S : Set (Fin n))).Reachable ⟨s₀, hs₀S⟩ ⟨y, hyS⟩ ↔ y ∈ A := by
  refine ⟨fun ⟨w⟩ ↦ ?_, fun hyA ↦ ?_⟩
  · have hstay : ∀ (u z : (S : Set (Fin n))) (q : (G.induce (S : Set (Fin n))).Walk u z),
        u.1 ∈ A → z.1 ∈ A := by
      intro u z q
      induction q with
      | nil => exact id
      | @cons u m z hadj _ ih =>
          intro huA
          have hmS : m.1 ∈ A ∪ B := hAB ▸ m.2
          rcases Finset.mem_union.mp hmS with hmA | hmB
          · exact ih hmA
          · exact (hno u.1 huA m.1 hmB hadj).elim
    exact hstay ⟨s₀, hs₀S⟩ ⟨y, hyS⟩ w hs₀A
  · have hsub : (A : Set (Fin n)) ⊆ (S : Set (Fin n)) := by
      rw [hAB, Finset.coe_union]
      exact Set.subset_union_left
    exact ((mem_connectedSets.mp hA) ⟨s₀, hs₀A⟩ ⟨y, hyA⟩).map (G.induceHomOfLE hsub).toHom

private lemma walk_getVert_notMem_of_min {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} {u₀ v : Fin n} (hv : v ∉ U) {p : G.Walk u₀ v}
    (hu₀ : u₀ ∈ U) (hmin : ∀ u ∈ U, p.length ≤ G.dist u v) {k : ℕ} (hk : 1 ≤ k) :
    p.getVert k ∉ U := by
  intro hkU
  have hne : u₀ ≠ v := fun h ↦ hv (h ▸ hu₀)
  have hlen_pos : 1 ≤ p.length := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  have hdrop : G.dist (p.getVert k) v ≤ (p.drop k).length := dist_le (p.drop k)
  rw [Walk.drop_length] at hdrop
  have hmin_k := hmin (p.getVert k) hkU
  omega

private lemma walk_not_adj_mem_of_two_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} {u₀ v : Fin n} {p : G.Walk u₀ v}
    (hmin : ∀ u ∈ U, p.length ≤ G.dist u v) {u : Fin n} (hu : u ∈ U)
    {k : ℕ} (hk2 : 2 ≤ k) (hkl : k ≤ p.length) :
    ¬G.Adj u (p.getVert k) := by
  intro hadj
  have hcons : G.dist u v ≤ (Walk.cons hadj (p.drop k)).length := dist_le _
  rw [Walk.length_cons, Walk.drop_length] at hcons
  have hmin_u := hmin u hu
  omega

private lemma walk_not_adj_getVert_of_add_two_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {u₀ v : Fin n} {p : G.Walk u₀ v} (hp : p.length = G.dist u₀ v)
    {j k : ℕ} (hjk : j + 2 ≤ k) (hkl : k ≤ p.length) :
    ¬G.Adj (p.getVert j) (p.getVert k) := by
  intro hadj
  have hshort : G.dist u₀ v ≤ ((p.take j).append (Walk.cons hadj (p.drop k))).length := dist_le _
  rw [Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length] at hshort
  omega

private lemma mem_tail_support_toFinset_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {u₀ v : Fin n} {p : G.Walk u₀ v} (h1 : 1 ≤ p.length) {y : Fin n} :
    y ∈ p.tail.support.toFinset ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.length ∧ p.getVert k = y := by
  rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert]
  refine ⟨fun ⟨i, hi, hil⟩ ↦ ⟨i + 1, by omega, ?_, ?_⟩, fun ⟨k, hk1, hkl, hky⟩ ↦ ?_⟩
  · rw [Walk.length_tail] at hil; omega
  · rwa [Walk.getVert_tail] at hi
  · refine ⟨k - 1, ?_, ?_⟩
    · rw [Walk.getVert_tail, show k - 1 + 1 = k by omega]; exact hky
    · rw [Walk.length_tail]; omega

private structure ShortestWalkWitness {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (v : Fin n) where
  u₀ : Fin n
  hu₀ : u₀ ∈ U
  p : G.Walk u₀ v
  hp_len : p.length = G.dist u₀ v
  hmin : ∀ u ∈ U, p.length ≤ G.dist u v

private noncomputable def chooseShortestWalk {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {U : Finset (Fin n)} (hU : U ∈ connectedSets G) (v : Fin n) :
    ShortestWalkWitness G U v :=
  let hmin_ex := Finset.exists_min_image U (fun u ↦ G.dist u v) (nonempty_of_mem_connectedSets hU)
  let u₀ := Classical.choose hmin_ex
  let hu₀_spec := Classical.choose_spec hmin_ex
  let hp_ex := hG.exists_walk_length_eq_dist u₀ v
  { u₀ := u₀
    hu₀ := hu₀_spec.1
    p := Classical.choose hp_ex
    hp_len := Classical.choose_spec hp_ex
    hmin := fun u hu ↦ (Classical.choose_spec hp_ex).trans_le (hu₀_spec.2 u hu) }

private lemma shortestWalkWitness_properties {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (hU : U ∈ connectedSets G) {v : Fin n} (hv : v ∉ U)
    (w : ShortestWalkWitness G U v) :
    let Q := w.p.tail.support.toFinset
    let W := U ∪ Q
    let x₁ := w.p.snd
    let S := W.erase x₁
    1 ≤ w.p.length ∧
      w.p.IsPath ∧
      Disjoint U Q ∧
      Q.card = w.p.length ∧
      W ∈ connectedSets G ∧
      2 ≤ W.card ∧
      x₁ ∈ W ∧
      W \ U = Q ∧
      (∀ hSne : S.Nonempty,
        (decide (S.min' hSne ∉ U) = true → x₁ ∉ noncutFinset G W) ∧
        recoverSet G W x₁ (decide (S.min' hSne ∉ U)) = U) := by
  intro Q W x₁ S
  have hne : w.u₀ ≠ v := fun h ↦ hv (h ▸ w.hu₀)
  have hp_path : w.p.IsPath := w.p.isPath_of_length_eq_dist w.hp_len
  have hnp : ¬w.p.Nil := Walk.not_nil_of_ne hne
  have h1 : 1 ≤ w.p.length := Walk.not_nil_iff_lt_length.mp hnp
  have hdisj : Disjoint U Q := by
    rw [Finset.disjoint_right]
    intro y hyQ
    obtain ⟨k, hk1, -, rfl⟩ := (mem_tail_support_toFinset_iff h1).mp hyQ
    exact walk_getVert_notMem_of_min hv w.hu₀ w.hmin hk1
  have hQ_card : Q.card = w.p.length := by
    dsimp [Q]
    rw [List.toFinset_card_of_nodup hp_path.tail.support_nodup, Walk.length_support,
      Walk.length_tail]
    omega
  have hx₁Q : x₁ ∈ Q := (mem_tail_support_toFinset_iff h1).mpr ⟨1, le_rfl, h1, rfl⟩
  have hx₁W : x₁ ∈ W := Finset.mem_union_right U hx₁Q
  have hW_conn : W ∈ connectedSets G := by
    have hW_coe : (W : Set (Fin n)) = (U : Set (Fin n)) ∪ {y | y ∈ w.p.tail.support} := by
      ext y; simp [W, Q]
    rw [mem_connectedSets, hW_coe]
    exact connected_induce_union (mem_connectedSets.mp hU).preconnected
      w.p.tail.connected_induce_support.preconnected w.hu₀ w.p.tail.start_mem_support
      (w.p.adj_snd hnp)
  have hU_pos : 1 ≤ U.card := card_pos_of_mem_connectedSets hU
  have hW2 : 2 ≤ W.card := by
    have hcard_eq : W.card = U.card + Q.card := Finset.card_union_of_disjoint hdisj
    omega
  have hWU : W \ U = Q := Finset.union_sdiff_cancel_left hdisj
  refine ⟨h1, hp_path, hdisj, hQ_card, hW_conn, hW2, hx₁W, hWU, fun hSne ↦ ?_⟩
  let s₀ := S.min' hSne
  have hs₀S : s₀ ∈ S := S.min'_mem hSne
  rcases eq_or_lt_of_le h1 with hr1 | hr2
  · have hQ_eq : Q = {x₁} := by
      ext y
      rw [mem_tail_support_toFinset_iff h1, Finset.mem_singleton]
      refine ⟨fun ⟨k, hk1, hkl, hky⟩ ↦ ?_, fun hy ↦ ⟨1, le_rfl, h1, hy.symm⟩⟩
      have hk_eq : k = 1 := by omega
      rw [← hky, hk_eq]
    have hx₁_notU : x₁ ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj h hx₁Q
    have hS_eq : S = U := by
      dsimp [S, W]
      rw [hQ_eq, Finset.union_comm, ← Finset.insert_eq, Finset.erase_insert hx₁_notU]
    have hs₀U : s₀ ∈ U := hS_eq ▸ hs₀S
    have hb_false : decide (s₀ ∉ U) = false := decide_eq_false (not_not.mpr hs₀U)
    refine ⟨fun h ↦ (Bool.false_ne_true (hb_false.symm.trans h)).elim, ?_⟩
    rw [hb_false, recoverSet_false G hSne]
    ext y
    rw [mem_recoverComp]
    change (∃ hy : y ∈ S, _) ↔ y ∈ U
    refine ⟨fun ⟨hy, _⟩ ↦ hS_eq ▸ hy, fun hyU ↦ ⟨hS_eq.symm ▸ hyU, ?_⟩⟩
    have hS_conn : (G.induce (S : Set (Fin n))).Connected := by
      rw [hS_eq]
      exact mem_connectedSets.mp hU
    exact hS_conn.preconnected _ _
  · let R' : Finset (Fin n) := w.p.tail.tail.support.toFinset
    have htail_np : ¬w.p.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
    have hR'_eq : Q.erase x₁ = R' := by
      ext y
      simp only [Q, R', Finset.mem_erase, List.mem_toFinset]
      rw [← w.p.tail.cons_support_tail htail_np, List.mem_cons]
      have hx₁_not : x₁ ∉ w.p.tail.tail.support := by
        have hnd := hp_path.tail.support_nodup
        rw [← w.p.tail.cons_support_tail htail_np, List.nodup_cons] at hnd
        exact hnd.1
      exact ⟨fun ⟨hne_y, hy⟩ ↦ hy.resolve_left hne_y,
        fun hy ↦ ⟨fun h ↦ hx₁_not (h ▸ hy), Or.inr hy⟩⟩
    have hS_union : S = U ∪ R' := by
      ext y
      simp only [S, W, Finset.mem_erase, Finset.mem_union]
      rw [← hR'_eq, Finset.mem_erase]
      refine ⟨fun ⟨hyx, hyUQ⟩ ↦ hyUQ.elim Or.inl fun hyQ ↦ Or.inr ⟨hyx, hyQ⟩, fun h ↦ ?_⟩
      rcases h with hyU | ⟨hyx, hyQ⟩
      · exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hyU) hx₁Q, Or.inl hyU⟩
      · exact ⟨hyx, Or.inr hyQ⟩
    have hR'_sub_Q : R' ⊆ Q := by rw [← hR'_eq]; exact Finset.erase_subset _ _
    have hdisj_UR' : Disjoint U R' := Disjoint.mono_right hR'_sub_Q hdisj
    have hR'_conn : R' ∈ connectedSets G := by
      rw [mem_connectedSets]
      have hR'_coe : (R' : Set (Fin n)) = {y | y ∈ w.p.tail.tail.support} := by ext y; simp [R']
      rw [hR'_coe]
      exact w.p.tail.tail.connected_induce_support
    have hno_edge : ∀ u ∈ U, ∀ y ∈ R', ¬G.Adj u y := by
      intro u hu y hyR'
      rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hyR'
      obtain ⟨i, rfl, hil⟩ := hyR'
      rw [Walk.getVert_tail, Walk.getVert_tail]
      rw [Walk.length_tail, Walk.length_tail] at hil
      exact walk_not_adj_mem_of_two_le w.hmin hu (by omega) (by omega)
    have hx₁_not_nc : x₁ ∉ noncutFinset G W := by
      rw [mem_noncutFinset, not_and]
      intro _ hS_conn
      change S ∈ connectedSets G at hS_conn
      obtain ⟨u, huU⟩ := nonempty_of_mem_connectedSets hU
      have hvR' : v ∈ R' := List.mem_toFinset.mpr w.p.tail.tail.end_mem_support
      have huS : u ∈ S := hS_union ▸ Finset.mem_union_left R' huU
      have hvS : v ∈ S := hS_union ▸ Finset.mem_union_right U hvR'
      have hreach : (G.induce (S : Set (Fin n))).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ :=
        (mem_connectedSets.mp hS_conn).preconnected _ _
      have hvU := (reachable_induce_union_iff hS_union hU hno_edge huU huS hvS).mp hreach
      exact hv hvU
    refine ⟨fun _ ↦ hx₁_not_nc, ?_⟩
    by_cases hs₀U : s₀ ∈ U
    · have hb_false : decide (s₀ ∉ U) = false := decide_eq_false (not_not.mpr hs₀U)
      rw [hb_false, recoverSet_false G hSne]
      ext y
      rw [mem_recoverComp]
      exact ⟨fun ⟨hyS, hr⟩ ↦
          (reachable_induce_union_iff hS_union hU hno_edge hs₀U hs₀S hyS).mp hr,
        fun hyU ↦
          let hyS : y ∈ S := hS_union ▸ Finset.mem_union_left R' hyU
          ⟨hyS, (reachable_induce_union_iff hS_union hU hno_edge hs₀U hs₀S hyS).mpr hyU⟩⟩
    · have hb_true : decide (s₀ ∉ U) = true := decide_eq_true hs₀U
      have hs₀R' : s₀ ∈ R' := (Finset.mem_union.mp (hS_union ▸ hs₀S)).resolve_left hs₀U
      have hS_union' : S = R' ∪ U := by rw [hS_union, Finset.union_comm]
      have hno_edge' : ∀ y ∈ R', ∀ u ∈ U, ¬G.Adj y u :=
        fun y hy u hu hadj ↦ hno_edge u hu y hy hadj.symm
      have hC₀_eq : recoverComp G S s₀ hs₀S = R' := by
        ext y
        rw [mem_recoverComp]
        exact ⟨fun ⟨hyS, hr⟩ ↦
            (reachable_induce_union_iff hS_union' hR'_conn hno_edge' hs₀R' hs₀S hyS).mp hr,
          fun hyR' ↦
            let hyS : y ∈ S := hS_union' ▸ Finset.mem_union_left U hyR'
            ⟨hyS, (reachable_induce_union_iff hS_union' hR'_conn hno_edge'
              hs₀R' hs₀S hyS).mpr hyR'⟩⟩
      rw [hb_true, recoverSet_true G hSne]
      change S \ recoverComp G S s₀ hs₀S = U
      rw [hC₀_eq, hS_union', Finset.union_sdiff_cancel_left hdisj_UR'.symm]

private noncomputable def shortestWalkMap {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (pair : Σ _U : Finset (Fin n), Fin n) : Σ _W : Finset (Fin n), Fin n × Bool :=
  if hU : pair.1 ∈ connectedSets G then
    let w := chooseShortestWalk hG hU pair.2
    let W := pair.1 ∪ w.p.tail.support.toFinset
    let x₁ := w.p.snd
    let S := W.erase x₁
    if hSne : S.Nonempty then
      ⟨W, (x₁, decide (S.min' hSne ∉ pair.1))⟩
    else ⟨∅, (pair.2, false)⟩
  else ⟨∅, (pair.2, false)⟩

private lemma shortestWalkMap_mem_and_injOn {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    let dom := (connectedSets G).sigma (fun U ↦ Finset.univ \ U)
    let cod := (connectedSets G).sigma (allowedPairs G)
    (∀ pair ∈ dom, shortestWalkMap hG pair ∈ cod) ∧
      Set.InjOn (shortestWalkMap hG) (dom : Set (Σ _U : Finset (Fin n), Fin n)) := by
  intro dom cod
  have heval : ∀ {U : Finset (Fin n)} {v : Fin n} (hU : U ∈ connectedSets G) (hv : v ∉ U),
      let w := chooseShortestWalk hG hU v
      let Q := w.p.tail.support.toFinset
      let W := U ∪ Q
      let x₁ := w.p.snd
      let S := W.erase x₁
      ∃ hSne : S.Nonempty,
        shortestWalkMap hG ⟨U, v⟩ = ⟨W, (x₁, decide (S.min' hSne ∉ U))⟩ ∧
        ⟨W, (x₁, decide (S.min' hSne ∉ U))⟩ ∈ cod ∧
        recoverSet G W x₁ (decide (S.min' hSne ∉ U)) = U := by
    intro U v hU hv w Q W x₁ S
    obtain ⟨_, _, _, _, hW_conn, hW2, hx₁W, _, hrec_fn⟩ := shortestWalkWitness_properties hU hv w
    have hS_card : 1 ≤ S.card := by
      have hcard_er : S.card = W.card - 1 := Finset.card_erase_of_mem hx₁W
      have hW2' : 2 ≤ W.card := hW2
      omega
    have hSne : S.Nonempty := Finset.card_pos.mp hS_card
    obtain ⟨hnc_imp, hrec⟩ := hrec_fn hSne
    have hpsi : shortestWalkMap hG ⟨U, v⟩ = ⟨W, (x₁, decide (S.min' hSne ∉ U))⟩ := by
      simp [shortestWalkMap, hU, w, Q, W, x₁, S, hSne]
    have hmem_allow : (x₁, decide (S.min' hSne ∉ U)) ∈ allowedPairs G W := by
      cases hbit : decide (S.min' hSne ∉ U) with
      | false => exact mem_allowedPairs_of_false hW2 hx₁W
      | true => exact mem_allowedPairs_of_not_noncut hW2 hx₁W (hnc_imp hbit) true
    exact ⟨hSne, hpsi, Finset.mem_sigma.mpr ⟨hW_conn, hmem_allow⟩, hrec⟩
  refine ⟨fun ⟨U, v⟩ hp ↦ ?_, fun ⟨U, v⟩ hp ⟨U', v'⟩ hp' heq ↦ ?_⟩
  · have hp_mem : U ∈ connectedSets G ∧ v ∈ Finset.univ \ U := Finset.mem_sigma.mp hp
    obtain ⟨hU, hv⟩ := hp_mem
    have hv_not : v ∉ U := (Finset.mem_sdiff.mp hv).2
    obtain ⟨_, hpsi, hcod, _⟩ := heval hU hv_not
    rwa [hpsi]
  · have hp_mem : U ∈ connectedSets G ∧ v ∈ Finset.univ \ U := Finset.mem_sigma.mp hp
    have hp'_mem : U' ∈ connectedSets G ∧ v' ∈ Finset.univ \ U' := Finset.mem_sigma.mp hp'
    obtain ⟨hU, hv⟩ := hp_mem
    obtain ⟨hU', hv'⟩ := hp'_mem
    have hv_not : v ∉ U := (Finset.mem_sdiff.mp hv).2
    have hv'_not : v' ∉ U' := (Finset.mem_sdiff.mp hv').2
    obtain ⟨hSne, hpsi, -, hrec⟩ := heval hU hv_not
    obtain ⟨hSne', hpsi', -, hrec'⟩ := heval hU' hv'_not
    rw [hpsi, hpsi'] at heq
    have hW_eq :
        U ∪ (chooseShortestWalk hG hU v).p.tail.support.toFinset =
          U' ∪ (chooseShortestWalk hG hU' v').p.tail.support.toFinset :=
      congrArg Sigma.fst heq
    obtain ⟨hx₁_eq, hb_eq⟩ := Prod.mk.inj (congrArg Sigma.snd heq)
    have hU_eq : U = U' := by
      rw [← hrec, ← hrec']
      exact congrArg₂ (fun f b ↦ f b) (congrArg₂ (recoverSet G) hW_eq hx₁_eq) hb_eq
    subst hU_eq
    refine congrArg (Sigma.mk U) ?_
    let w := chooseShortestWalk hG hU v
    let w' := chooseShortestWalk hG hU' v'
    obtain ⟨h1, hp_path, -, hQ_card, -, -, -, hWU, -⟩ := shortestWalkWitness_properties hU hv_not w
    obtain ⟨h1', hp'_path, -, hQ'_card, -, -, -, hWU', -⟩ :=
      shortestWalkWitness_properties hU' hv'_not w'
    have hQ_eq : w.p.tail.support.toFinset = w'.p.tail.support.toFinset := by
      rw [← hWU, ← hWU', hW_eq]
    have hr_eq : w.p.length = w'.p.length := by
      rw [← hQ_card, hQ_eq, hQ'_card]
    rcases eq_or_lt_of_le h1 with hr1 | hr2
    · have hv_x₁ : v = w.p.snd := w.p.getVert_length.symm.trans (congrArg w.p.getVert hr1.symm)
      have hv'_x₁ : v' = w'.p.snd :=
        w'.p.getVert_length.symm.trans (congrArg w'.p.getVert (hr_eq.symm.trans hr1.symm))
      exact hv_x₁.trans (hx₁_eq.trans hv'_x₁.symm)
    · have hv'_Q : v' ∈ w.p.tail.support.toFinset := by
        rw [hQ_eq, mem_tail_support_toFinset_iff h1']
        exact ⟨w'.p.length, h1', le_rfl, w'.p.getVert_length⟩
      obtain ⟨k, hk1, hkl, hkv'⟩ := (mem_tail_support_toFinset_iff h1).mp hv'_Q
      have hk_ne_one : k ≠ 1 := by
        rintro rfl
        have hv'_eq_snd : w'.p.getVert w'.p.length = w'.p.getVert 1 :=
          w'.p.getVert_length.trans (hkv'.symm.trans hx₁_eq)
        have hlen1 : w'.p.length = 1 :=
          hp'_path.getVert_injOn (le_rfl : w'.p.length ≤ w'.p.length)
            (h1' : 1 ≤ w'.p.length) hv'_eq_snd
        omega
      have hk_eq_len : k = w.p.length := by
        by_contra hk_ne
        have hk2 : 2 ≤ k := by omega
        have hk_lt : k < w.p.length := by omega
        have ha_mem : w.p.getVert (k - 1) ∈ w'.p.tail.support.toFinset := by
          rw [← hQ_eq, mem_tail_support_toFinset_iff h1]
          exact ⟨k - 1, by omega, by omega, rfl⟩
        have hc_mem : w.p.getVert (k + 1) ∈ w'.p.tail.support.toFinset := by
          rw [← hQ_eq, mem_tail_support_toFinset_iff h1]
          exact ⟨k + 1, by omega, by omega, rfl⟩
        obtain ⟨ja, hja1, hjal, hja_eq⟩ := (mem_tail_support_toFinset_iff h1').mp ha_mem
        obtain ⟨jc, hjc1, hjcl, hjc_eq⟩ := (mem_tail_support_toFinset_iff h1').mp hc_mem
        have hadj_a : G.Adj (w'.p.getVert ja) (w'.p.getVert w'.p.length) := by
          rw [hja_eq, w'.p.getVert_length, ← hkv', ← show k - 1 + 1 = k by omega]
          exact w.p.adj_getVert_succ (by omega)
        have hadj_c : G.Adj (w'.p.getVert jc) (w'.p.getVert w'.p.length) := by
          rw [hjc_eq, w'.p.getVert_length, ← hkv']
          exact (w.p.adj_getVert_succ hk_lt).symm
        have hja_not_lt : ¬ja + 2 ≤ w'.p.length := fun hlt ↦
          walk_not_adj_getVert_of_add_two_le w'.hp_len hlt le_rfl hadj_a
        have hjc_not_lt : ¬jc + 2 ≤ w'.p.length := fun hlt ↦
          walk_not_adj_getVert_of_add_two_le w'.hp_len hlt le_rfl hadj_c
        have hja_ne : ja ≠ w'.p.length := fun h ↦ G.loopless.irrefl _ (h ▸ hadj_a)
        have hjc_ne : jc ≠ w'.p.length := fun h ↦ G.loopless.irrefl _ (h ▸ hadj_c)
        have hja_jc : ja = jc := by omega
        have hac_eq : w.p.getVert (k - 1) = w.p.getVert (k + 1) := by
          rw [← hja_eq, hja_jc, hjc_eq]
        have := hp_path.getVert_injOn
          (show k - 1 ≤ w.p.length by omega) (show k + 1 ≤ w.p.length by omega) hac_eq
        omega
      rw [← hkv', hk_eq_len, w.p.getVert_length]

private lemma sum_compl_card_le_sum_allowedPairs_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) :
    ∑ U ∈ connectedSets G, (n - U.card) ≤ ∑ W ∈ connectedSets G, (allowedPairs G W).card := by
  obtain ⟨hmaps, hinj⟩ := shortestWalkMap_mem_and_injOn hG
  have hle := Finset.card_le_card_of_injOn (shortestWalkMap hG) hmaps hinj
  rw [Finset.card_sigma, Finset.card_sigma] at hle
  refine le_trans ?_ hle
  refine le_of_eq (Finset.sum_congr rfl fun U _ ↦ ?_)
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

private lemma connectedSetSizeSum_balance_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    (n + 2) * connectedSetCount G + ∑ W ∈ connectedSets G, 2 * (W.card - 1) =
      3 * connectedSetSizeSum G + ∑ U ∈ connectedSets G, (n - U.card) := by
  have hpoint : ∀ U ∈ connectedSets G,
      (n + 2) + 2 * (U.card - 1) = 3 * U.card + (n - U.card) := fun U hU ↦ by
    have hpos : 1 ≤ U.card := card_pos_of_mem_connectedSets hU
    have hle : U.card ≤ n := by simpa using Finset.card_le_univ U
    omega
  calc
    (n + 2) * connectedSetCount G + ∑ W ∈ connectedSets G, 2 * (W.card - 1)
        = ∑ _U ∈ connectedSets G, (n + 2) + ∑ U ∈ connectedSets G, 2 * (U.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, connectedSetCount_def]
    _ = ∑ U ∈ connectedSets G, ((n + 2) + 2 * (U.card - 1)) := Finset.sum_add_distrib.symm
    _ = ∑ U ∈ connectedSets G, (3 * U.card + (n - U.card)) := Finset.sum_congr rfl hpoint
    _ = ∑ U ∈ connectedSets G, 3 * U.card + ∑ U ∈ connectedSets G, (n - U.card) :=
          Finset.sum_add_distrib
    _ = 3 * connectedSetSizeSum G + ∑ U ∈ connectedSets G, (n - U.card) := by
          rw [← Finset.mul_sum, ← connectedSetSizeSum_def]

private lemma card_add_two_mul_connectedSetCount_le_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) :
    (n + 2) * connectedSetCount G ≤ 3 * connectedSetSizeSum G := by
  have hbal := connectedSetSizeSum_balance_fin G
  have h1 := sum_compl_card_le_sum_allowedPairs_fin hG
  have h2 : ∑ W ∈ connectedSets G, (allowedPairs G W).card ≤
      ∑ W ∈ connectedSets G, 2 * (W.card - 1) :=
    Finset.sum_le_sum fun W hW ↦ card_allowedPairs_le hW
  omega

/-! ### 3. Equality Characterization on `Fin n` -/

private lemma connected_induce_insert_of_forall_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Fin n} {S : Finset (Fin n)} (hadj : ∀ y ∈ S, G.Adj w y) :
    insert w S ∈ connectedSets G := by
  rw [mem_connectedSets, connected_iff_exists_forall_reachable]
  refine ⟨⟨w, Finset.mem_insert_self w S⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hzS
  · exact Reachable.rfl
  · exact (induce_adj.mpr (hadj z hzS)).reachable

private lemma isAcyclic_of_forall_card_noncutFinset_eq_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (heq : ∀ W ∈ connectedSets G, 2 ≤ W.card → (noncutFinset G W).card = 2) :
    G.IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  let W : Finset (Fin n) := c.support.toFinset
  have htail_toFinset : W = c.support.tail.toFinset := by
    ext x
    simp only [W, List.mem_toFinset]
    rw [c.mem_support_iff]
    exact ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ c.end_mem_tail_support hc.not_nil) id, Or.inr⟩
  have hW_card : W.card = c.length := by
    rw [htail_toFinset, List.toFinset_card_of_nodup hc.support_nodup]
    have := c.length_support
    simp only [List.length_tail] at *
    omega
  have h3 : 3 ≤ W.card := hW_card ▸ hc.three_le_length
  have hW_conn : W ∈ connectedSets G := by
    rw [mem_connectedSets]
    have hcoe : (W : Set (Fin n)) = {x | x ∈ c.support} := by ext x; simp [W]
    rw [hcoe]
    exact c.connected_induce_support
  have hall_nc : ∀ x ∈ W, x ∈ noncutFinset G W := by
    intro x hxW
    have hx_supp : x ∈ c.support := List.mem_toFinset.mp hxW
    let c' : G.Walk x x := c.rotate x hx_supp
    have hc' : c'.IsCycle := hc.rotate hx_supp
    have htail_nnil : ¬c'.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length, Walk.length_tail]
      have := hc'.three_le_length
      omega
    let p := c'.tail.dropLast
    have hconcat : p.support ++ [x] = c'.tail.support := Walk.support_dropLast_concat htail_nnil
    have hnd : (p.support ++ [x]).Nodup := hconcat ▸ hc'.isPath_tail.support_nodup
    have hx_not_p : x ∉ p.support := fun hxp ↦
      List.disjoint_of_nodup_append hnd hxp (List.mem_singleton_self x)
    have hp_coe : ((W.erase x : Finset (Fin n)) : Set (Fin n)) = {y | y ∈ p.support} := by
      ext y
      simp only [W, Finset.mem_coe, Finset.mem_erase, List.mem_toFinset, Set.mem_ofPred_eq]
      rw [← c.mem_support_rotate_iff x hx_supp]
      change (y ≠ x ∧ y ∈ c'.support) ↔ y ∈ p.support
      rw [c'.mem_support_iff, ← c'.support_tail_of_not_nil hc'.not_nil, ← hconcat, List.mem_append,
        List.mem_singleton]
      exact ⟨fun ⟨hyx, h⟩ ↦ (h.resolve_left hyx).resolve_right hyx,
        fun hyp ↦ ⟨fun h ↦ hx_not_p (h ▸ hyp), Or.inr (Or.inl hyp)⟩⟩
    rw [mem_noncutFinset]
    refine ⟨hxW, mem_connectedSets.mpr ?_⟩
    rw [hp_coe]
    exact p.connected_induce_support
  have hnc_eq : noncutFinset G W = W :=
    Finset.Subset.antisymm (noncutFinset_subset G W) hall_nc
  have h2 := heq W hW_conn (by omega)
  rw [hnc_eq] at h2
  omega

private lemma degree_le_two_of_forall_card_noncutFinset_eq_two {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (heq : ∀ W ∈ connectedSets G, 2 ≤ W.card → (noncutFinset G W).card = 2) (w : Fin n) :
    G.degree w ≤ 2 := by
  by_contra! h3
  rw [← card_neighborFinset_eq_degree] at h3
  obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h3)
  have hw_notY : w ∉ Y := fun hwY ↦ G.notMem_neighborFinset_self w (hY_sub hwY)
  have hadj_Y : ∀ y ∈ Y, G.Adj w y := fun y hyY ↦ (G.mem_neighborFinset w y).mp (hY_sub hyY)
  let W : Finset (Fin n) := insert w Y
  have hW_card : W.card = 4 := by
    rw [Finset.card_insert_of_notMem hw_notY, hY_card]
  have hW_conn : W ∈ connectedSets G := connected_induce_insert_of_forall_adj hadj_Y
  have hY_sub_nc : Y ⊆ noncutFinset G W := by
    intro y hyY
    have hyw : y ≠ w := fun h ↦ hw_notY (h ▸ hyY)
    have herase : W.erase y = insert w (Y.erase y) := by
      ext z
      simp only [W, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hzy, hzw⟩ ↦ hzw.elim Or.inl fun hzY ↦ Or.inr ⟨hzy, hzY⟩,
        fun h ↦ h.elim (fun hzw ↦ ⟨hzw ▸ hyw.symm, Or.inl hzw⟩) fun ⟨hzy, hzY⟩ ↦ ⟨hzy, Or.inr hzY⟩⟩
    rw [mem_noncutFinset]
    refine ⟨Finset.mem_insert_of_mem hyY, ?_⟩
    rw [herase]
    exact connected_induce_insert_of_forall_adj fun z hz ↦ hadj_Y z (Finset.mem_of_mem_erase hz)
  have hle_nc : Y.card ≤ (noncutFinset G W).card := Finset.card_le_card hY_sub_nc
  have h2 := heq W hW_conn (by omega)
  omega

private lemma nonempty_iso_pathGraph_of_three_mul_eq_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected)
    (heq_sum : 3 * connectedSetSizeSum G = (n + 2) * connectedSetCount G) :
    Nonempty (G ≃g pathGraph n) := by
  classical
  have hbal := connectedSetSizeSum_balance_fin G
  have h1 := sum_compl_card_le_sum_allowedPairs_fin hG
  have h2 : ∑ W ∈ connectedSets G, (allowedPairs G W).card ≤
      ∑ W ∈ connectedSets G, 2 * (W.card - 1) :=
    Finset.sum_le_sum fun W hW ↦ card_allowedPairs_le hW
  have hsum_eq : ∑ W ∈ connectedSets G, (allowedPairs G W).card =
      ∑ W ∈ connectedSets G, 2 * (W.card - 1) := by omega
  have hall_allow : ∀ W ∈ connectedSets G, (allowedPairs G W).card = 2 * (W.card - 1) :=
    (Finset.sum_eq_sum_iff_of_le fun W hW ↦ card_allowedPairs_le hW).mp hsum_eq
  have hall_nc : ∀ W ∈ connectedSets G, 2 ≤ W.card → (noncutFinset G W).card = 2 := by
    intro W hW hW2
    have hcard_eq := hall_allow W hW
    rw [card_allowedPairs_eq_of_two_le G hW2] at hcard_eq
    have hnc_le := card_noncutFinset_le G W
    omega
  have hTree : G.IsTree := ⟨hG, isAcyclic_of_forall_card_noncutFinset_eq_two hall_nc⟩
  have hdeg : ∀ w : Fin n, G.degree w ≤ 2 :=
    degree_le_two_of_forall_card_noncutFinset_eq_two hall_nc
  have hiso := hTree.nonempty_iso_pathGraph_of_degree_le_two hdeg
  rwa [Fintype.card_fin] at hiso

end FinShortestWalk

/-! ### 4. Path Extremality Theorem and Tree Specializations -/

section PathExtremality

private def comapEquivIso {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) : G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-- For every finite connected simple graph `G`, `(|V| + 2) * N(G) ≤ 3 * S(G)`
(Jamison 1984 for trees; Kroeker–Mol–Oellermann 2018 conjecture; Vince 2021; Haslegrave 2021). -/
theorem card_add_two_mul_connectedSetCount_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (Fintype.card V + 2) * connectedSetCount G ≤ 3 * connectedSetSizeSum G := by
  let φ : G.comap (Fintype.equivFin V).symm ≃g G := comapEquivIso (Fintype.equivFin V).symm G
  rw [← Iso.connectedSetCount_eq φ, ← Iso.connectedSetSizeSum_eq φ]
  exact card_add_two_mul_connectedSetCount_le_fin (φ.connected_iff.mpr hG)

/-- Every finite connected simple graph `G` has average connected vertex set size at least
`(|V| + 2) / 3`. -/
theorem card_add_two_div_three_le_averageConnectedSetSize {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (Fintype.card V + 2 : ℝ) / 3 ≤ averageConnectedSetSize G := by
  have : Nonempty V := hG.nonempty
  rw [le_averageConnectedSetSize_iff]
  have h : ((Fintype.card V : ℝ) + 2) * (connectedSetCount G : ℝ) ≤
      3 * (connectedSetSizeSum G : ℝ) := by
    exact_mod_cast card_add_two_mul_connectedSetCount_le hG
  linarith

/-- Among all connected simple graphs on `|V|` vertices, `pathGraph |V|` minimizes the average
connected vertex set size `A(G)`. -/
theorem averageConnectedSetSize_pathGraph_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    averageConnectedSetSize (pathGraph (Fintype.card V)) ≤ averageConnectedSetSize G := by
  have : Nonempty V := hG.nonempty
  rw [averageConnectedSetSize_pathGraph Fintype.card_pos]
  exact card_add_two_div_three_le_averageConnectedSetSize hG

/-- For a finite connected simple graph `G`, `3 * S(G) = (|V| + 2) * N(G)` holds if and only if
`G` is isomorphic to `pathGraph |V|`. -/
theorem three_mul_connectedSetSizeSum_eq_iff_nonempty_iso_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    3 * connectedSetSizeSum G = (Fintype.card V + 2) * connectedSetCount G ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨ψ⟩ ↦ ?_⟩
  · let φ : G.comap (Fintype.equivFin V).symm ≃g G := comapEquivIso (Fintype.equivFin V).symm G
    have heq' : 3 * connectedSetSizeSum (G.comap (Fintype.equivFin V).symm) =
        (Fintype.card V + 2) * connectedSetCount (G.comap (Fintype.equivFin V).symm) := by
      rwa [Iso.connectedSetSizeSum_eq φ, Iso.connectedSetCount_eq φ]
    obtain ⟨θ⟩ := nonempty_iso_pathGraph_of_three_mul_eq_fin (φ.connected_iff.mpr hG) heq'
    exact ⟨φ.symm.trans θ⟩
  · have : Nonempty V := hG.nonempty
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, hn⟩⟩
    have hpath := averageConnectedSetSize_eq_iff.mp (averageConnectedSetSize_pathGraph hn)
    have hpath3 : (3 : ℝ) * (connectedSetSizeSum (pathGraph (Fintype.card V)) : ℝ) =
        ((Fintype.card V : ℝ) + 2) * (connectedSetCount (pathGraph (Fintype.card V)) : ℝ) := by
      linarith
    rw [Iso.connectedSetSizeSum_eq ψ, Iso.connectedSetCount_eq ψ]
    exact_mod_cast hpath3

/-- A finite connected simple graph `G` satisfies `A(G) = (|V| + 2) / 3` if and only if `G` is
isomorphic to `pathGraph |V|`. -/
theorem averageConnectedSetSize_eq_card_add_two_div_three_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    averageConnectedSetSize G = (Fintype.card V + 2 : ℝ) / 3 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hG.nonempty
  rw [averageConnectedSetSize_eq_iff,
    ← three_mul_connectedSetSizeSum_eq_iff_nonempty_iso_pathGraph hG]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h3 : (3 : ℝ) * (connectedSetSizeSum G : ℝ) =
        ((Fintype.card V : ℝ) + 2) * (connectedSetCount G : ℝ) := by linarith
    exact_mod_cast h3
  · have h3 : (3 : ℝ) * (connectedSetSizeSum G : ℝ) =
        ((Fintype.card V : ℝ) + 2) * (connectedSetCount G : ℝ) := by exact_mod_cast h
    linarith

/-- Every finite connected simple graph `G` has connected vertex set density at least
`(|V| + 2) / (3 * |V|)`. -/
theorem card_add_two_div_three_mul_card_le_connectedSetDensity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (Fintype.card V + 2 : ℝ) / (3 * Fintype.card V) ≤ connectedSetDensity G := by
  rw [connectedSetDensity_def, ← div_div]
  exact div_le_div_of_nonneg_right (card_add_two_div_three_le_averageConnectedSetSize hG)
    (Nat.cast_nonneg _)

/-- Every finite connected simple graph `G` has connected vertex set density strictly greater than
`1 / 3`. -/
theorem one_third_lt_connectedSetDensity {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (1 / 3 : ℝ) < connectedSetDensity G := by
  have : Nonempty V := hG.nonempty
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine lt_of_lt_of_le ?_ (card_add_two_div_three_mul_card_le_connectedSetDensity hG)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- Jamison's subtree average bound (1984): every finite tree `G` satisfies
`A(G) ≥ (|V| + 2) / 3`. -/
theorem IsTree.card_add_two_div_three_le_averageConnectedSetSize {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    (Fintype.card V + 2 : ℝ) / 3 ≤ averageConnectedSetSize G :=
  PaperLib.SimpleGraph.card_add_two_div_three_le_averageConnectedSetSize hG.connected

/-- Jamison's subtree equality characterization (1984): a finite tree `G` satisfies
`A(G) = (|V| + 2) / 3` if and only if `G` is isomorphic to `pathGraph |V|`. -/
theorem IsTree.averageConnectedSetSize_eq_card_add_two_div_three_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    averageConnectedSetSize G = (Fintype.card V + 2 : ℝ) / 3 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) :=
  PaperLib.SimpleGraph.averageConnectedSetSize_eq_card_add_two_div_three_iff hG.connected

/-- Jamison's subtree density bound (1984): every finite tree `G` satisfies `D(G) > 1 / 3`. -/
theorem IsTree.one_third_lt_connectedSetDensity {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    (1 / 3 : ℝ) < connectedSetDensity G :=
  PaperLib.SimpleGraph.one_third_lt_connectedSetDensity hG.connected

end PathExtremality

/-! ### 5. Asymptotic Density Threshold `1 / 3` and Disconnected Collapse -/

section Asymptotics

/-- Along the connected path graphs `pathGraph (n + 1)`, the connected vertex set density converges
to the infimal connected threshold `1 / 3` as `n → ∞`. -/
theorem tendsto_connectedSetDensity_pathGraph :
    Filter.Tendsto (fun n : ℕ ↦ connectedSetDensity (pathGraph (n + 1))) Filter.atTop
      (nhds (1 / 3 : ℝ)) := by
  have hfun : (fun n : ℕ ↦ connectedSetDensity (pathGraph (n + 1))) =
      fun n : ℕ ↦ (1 / 3 : ℝ) + (2 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) := by
    ext n
    rw [connectedSetDensity_pathGraph (Nat.succ_pos n)]
    push_cast
    field_simp
  rw [hfun]
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add hzero

/-- Without connectedness, the connected vertex set density of the edgeless graph on `Fin (n + 1)`
converges to `0` as `n → ∞`. -/
theorem tendsto_connectedSetDensity_bot :
    Filter.Tendsto (fun n : ℕ ↦ connectedSetDensity (⊥ : SimpleGraph (Fin (n + 1)))) Filter.atTop
      (nhds (0 : ℝ)) := by
  have hfun : (fun n : ℕ ↦ connectedSetDensity (⊥ : SimpleGraph (Fin (n + 1)))) =
      fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    ext n
    rw [connectedSetDensity_bot, Fintype.card_fin]
    push_cast
    rfl
  rw [hfun]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end Asymptotics

end PaperLib.SimpleGraph
