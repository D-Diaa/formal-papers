module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Cardinal-Regular Graphs, Homogeneous Bethe Trees, and Regular Spanning Trees

Infinite-graph infrastructure under standard Lean axioms developing vertex regularity measured by
arbitrary cardinals, metric-ball and order/size identities for connected regular graphs of infinite
degree, homogeneous Bethe trees over arbitrary alphabets, the Andersen--Thomassen regular spanning
tree theorem, and initial-ordinal topological enumerations of rooted trees.

## Main declarations

* `PaperLib.SimpleGraph.IsCardRegular`, `PaperLib.SimpleGraph.isCardRegular_def`,
  `PaperLib.SimpleGraph.Iso.isCardRegular_iff`,
  `PaperLib.SimpleGraph.isCardRegular_iff_isRegularOfDegree`,
  `PaperLib.SimpleGraph.isCardRegular_zero_iff_eq_bot`,
  `PaperLib.SimpleGraph.isCardRegular_iff_connectedComponent`,
  `PaperLib.SimpleGraph.Subgraph.isPerfectMatching_iff_isSpanning_and_isCardRegular_one`.
* `PaperLib.SimpleGraph.card_metricBall_le_of_isCardRegular`,
  `PaperLib.SimpleGraph.Connected.card_verts_eq_of_isCardRegular`,
  `PaperLib.SimpleGraph.Connected.card_edgeSet_eq_of_isCardRegular`.
* `PaperLib.SimpleGraph.BetheWord`, `PaperLib.SimpleGraph.betheTree`,
  `PaperLib.SimpleGraph.betheTree_adj`, `PaperLib.SimpleGraph.isTree_betheTree`,
  `PaperLib.SimpleGraph.isCardRegular_betheTree`, `PaperLib.SimpleGraph.card_betheWord_le`,
  `PaperLib.SimpleGraph.card_betheWord_eq_two_of_unique`,
  `PaperLib.SimpleGraph.card_betheWord_eq_max_of_nontrivial`,
  `PaperLib.SimpleGraph.exists_isTree_isCardRegular_of_le`.
* `PaperLib.SimpleGraph.Connected.exists_isTree_le_isCardRegular`,
  `PaperLib.SimpleGraph.Connected.exists_isTree_le_isCardRegular_iff`,
  `PaperLib.SimpleGraph.IsTree.exists_ord_enum_children_gt`, and concrete witnesses on
  `completeGraph ℕ`, `hasse ℤ`, and `cycleGraph 3`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Cardinal

universe u

/-! ### 1. Cardinal Regularity -/

section CardinalRegularity

/-- A simple graph `G` on `V` is **`κ`-regular** (`IsCardRegular G κ`) if the neighborhood of
every vertex `v : V` has cardinality `κ`. -/
@[expose]
def IsCardRegular {V : Type u} (G : SimpleGraph V) (κ : Cardinal.{u}) : Prop :=
  ∀ v : V, #(G.neighborSet v) = κ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCardRegular`. -/
lemma isCardRegular_def {V : Type u} (G : SimpleGraph V) (κ : Cardinal.{u}) :
    IsCardRegular G κ ↔ ∀ v : V, #(G.neighborSet v) = κ := Iff.rfl

/-- Graph isomorphisms preserve and reflect cardinal regularity. -/
theorem Iso.isCardRegular_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {κ : Cardinal.{u}} : IsCardRegular G κ ↔ IsCardRegular H κ := by
  have hnbhd : ∀ v : V, #(G.neighborSet v) = #(H.neighborSet (e v)) := fun v ↦
    Cardinal.mk_congr
      { toFun := fun u ↦ ⟨e u.1, e.map_adj_iff.mpr u.2⟩
        invFun := fun w ↦ ⟨e.symm w.1, by simpa using e.symm.map_adj_iff.mpr w.2⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  refine ⟨fun hG w ↦ ?_, fun hH v ↦ (hnbhd v).trans (hH (e v))⟩
  rw [← e.apply_symm_apply w, ← hnbhd (e.symm w)]
  exact hG (e.symm w)

/-- For locally finite graphs and finite degrees `d : ℕ`, cardinal regularity
`IsCardRegular G d` coincides with `G.IsRegularOfDegree d`. -/
theorem isCardRegular_iff_isRegularOfDegree {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) : IsCardRegular G d ↔ G.IsRegularOfDegree d := by
  refine forall_congr' fun v ↦ ?_
  rw [Cardinal.mk_fintype, G.card_neighborSet_eq_degree, Nat.cast_inj]

/-- A simple graph is `0`-regular if and only if it is the edgeless graph `⊥`. -/
theorem isCardRegular_zero_iff_eq_bot {V : Type u} {G : SimpleGraph V} :
    IsCardRegular G 0 ↔ G = ⊥ := by
  simp only [isCardRegular_def, Cardinal.mk_eq_zero_iff, isEmpty_subtype, mem_neighborSet,
    eq_bot_iff_forall_not_adj]

/-- A simple graph is `κ`-regular if and only if the subgraph induced on every connected component
is `κ`-regular. -/
theorem isCardRegular_iff_connectedComponent {V : Type u} {G : SimpleGraph V}
    {κ : Cardinal.{u}} :
    IsCardRegular G κ ↔ ∀ c : G.ConnectedComponent, IsCardRegular (G.induce c.supp) κ := by
  have hcomp : ∀ (c : G.ConnectedComponent) (x : c.supp),
      #((G.induce c.supp).neighborSet x) = #(G.neighborSet x.1) := fun c x ↦
    Cardinal.mk_congr
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun w ↦ ⟨⟨w.1, (c.mem_supp_congr_adj w.2).mp x.2⟩, w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine ⟨fun hG c x ↦ (hcomp c x).trans (hG x.1), fun hc v ↦ ?_⟩
  let c := G.connectedComponentMk v
  have hv : v ∈ c.supp := (c.mem_supp_iff v).mpr rfl
  exact (hcomp c ⟨v, hv⟩).symm.trans (hc c ⟨v, hv⟩)

/-- A subgraph `M` of `G` is a perfect matching if and only if `M` is spanning and `M.coe` is
`1`-regular. -/
theorem Subgraph.isPerfectMatching_iff_isSpanning_and_isCardRegular_one {V : Type u}
    {G : SimpleGraph V} {M : G.Subgraph} :
    M.IsPerfectMatching ↔ M.IsSpanning ∧ IsCardRegular M.coe 1 := by
  rw [_root_.SimpleGraph.Subgraph.IsPerfectMatching, and_comm]
  refine and_congr_right fun hspan ↦ ⟨fun hM x ↦ ?_, fun hreg v hv ↦ ?_⟩
  · rw [Cardinal.eq_one_iff_unique]
    obtain ⟨w, hw, huniq⟩ := hM x.2
    exact ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext ((huniq a.1.1 a.2).trans (huniq b.1.1 b.2).symm))⟩,
      ⟨⟨⟨w, M.edge_vert hw.symm⟩, hw⟩⟩⟩
  · obtain ⟨hsub, ⟨⟨w, hw⟩⟩⟩ := Cardinal.eq_one_iff_unique.mp (hreg ⟨v, hv⟩)
    refine ⟨w.1, hw, fun y hy ↦ ?_⟩
    have heq : (⟨⟨y, hspan y⟩, hy⟩ : M.coe.neighborSet ⟨v, hv⟩) = ⟨w, hw⟩ := Subsingleton.elim _ _
    exact congrArg (fun z : M.coe.neighborSet ⟨v, hv⟩ ↦ z.1.1) heq

end CardinalRegularity

/-! ### 2. Metric Balls and Order of Connected Infinite Regular Graphs -/

section MetricBallOrder

private lemma metricBall_succ_subset_union {V : Type u} (G : SimpleGraph V) (x : V) (d : ℕ) :
    G.metricBall x (d + 1) ⊆ G.metricBall x d ∪ ⋃ u ∈ G.metricBall x d, G.neighborSet u := by
  intro y hy
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hy
  cases p with
  | nil => exact Or.inl (G.self_mem_metricBall x d)
  | @cons _ u _ hxu q =>
    let p' := Walk.cons hxu q
    have hnp : ¬p'.Nil := by simp [p']
    have hlen : p'.dropLast.length ≤ d := by
      have hdl := Walk.length_dropLast p'
      have hp' : p'.length ≤ d + 1 := hp
      omega
    exact Or.inr (Set.mem_biUnion (mem_metricBall_iff_exists_walk.mpr ⟨p'.dropLast, hlen⟩)
      (p'.adj_penultimate hnp))

/-- In a `κ`-regular simple graph with `κ ≥ ℵ₀`, every closed combinatorial ball `G.metricBall x d`
has cardinality at most `κ`. -/
theorem card_metricBall_le_of_isCardRegular {V : Type u} {G : SimpleGraph V} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hG : IsCardRegular G κ) (x : V) (d : ℕ) : #(G.metricBall x d) ≤ κ := by
  induction d with
  | zero =>
    rw [metricBall_zero, Cardinal.mk_singleton]
    exact Cardinal.one_le_aleph0.trans hκ
  | succ d ih =>
    have hbi : #↥(⋃ u ∈ G.metricBall x d, G.neighborSet u) ≤ κ := by
      rw [Set.biUnion_eq_iUnion]
      calc #↥(⋃ u : G.metricBall x d, G.neighborSet u.1)
          ≤ Cardinal.sum (fun u : G.metricBall x d ↦ #(G.neighborSet u.1)) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : G.metricBall x d ↦ κ) :=
            Cardinal.sum_le_sum _ _ fun u ↦ (hG u.1).le
        _ = #(G.metricBall x d) * κ := Cardinal.sum_const' _ _
        _ ≤ κ * κ := mul_le_mul' ih le_rfl
        _ = κ := Cardinal.mul_eq_self hκ
    calc #(G.metricBall x (d + 1))
        ≤ #↥(G.metricBall x d ∪ ⋃ u ∈ G.metricBall x d, G.neighborSet u) :=
          Cardinal.mk_le_mk_of_subset (metricBall_succ_subset_union G x d)
      _ ≤ #(G.metricBall x d) + #↥(⋃ u ∈ G.metricBall x d, G.neighborSet u) :=
          Cardinal.mk_union_le _ _
      _ ≤ κ + κ := add_le_add ih hbi
      _ = κ := Cardinal.add_eq_self hκ

/-- Every connected `κ`-regular simple graph of infinite degree `κ ≥ ℵ₀` has vertex cardinality
`#V = κ`. -/
theorem Connected.card_verts_eq_of_isCardRegular {V : Type u} {G : SimpleGraph V}
    {κ : Cardinal.{u}} (hConn : G.Connected) (hκ : ℵ₀ ≤ κ) (hG : IsCardRegular G κ) :
    #V = κ := by
  obtain ⟨x₀⟩ := hConn.nonempty
  apply le_antisymm
  · have huniv : (Set.univ : Set V) = ⋃ d : ULift.{u} ℕ, G.metricBall x₀ d.down := by
      ext y
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨p⟩ := hConn x₀ y
      exact ⟨ULift.up p.length, mem_metricBall_iff_exists_walk.mpr ⟨p, le_rfl⟩⟩
    have hnat : #(ULift.{u} ℕ) = ℵ₀ := by simp
    calc #V = #↥(Set.univ : Set V) := Cardinal.mk_univ.symm
      _ = #↥(⋃ d : ULift.{u} ℕ, G.metricBall x₀ d.down) := by rw [huniv]
      _ ≤ Cardinal.sum (fun d : ULift.{u} ℕ ↦ #(G.metricBall x₀ d.down)) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ ↦ κ) :=
          Cardinal.sum_le_sum _ _ fun d ↦ card_metricBall_le_of_isCardRegular hκ hG x₀ d.down
      _ = #(ULift.{u} ℕ) * κ := Cardinal.sum_const' _ _
      _ ≤ κ * κ := hnat ▸ mul_le_mul' hκ le_rfl
      _ = κ := Cardinal.mul_eq_self hκ
  · exact (hG x₀).symm.trans_le (Cardinal.mk_set_le _)

/-- Every connected `κ`-regular simple graph of infinite degree `κ ≥ ℵ₀` has edge-set cardinality
`#G.edgeSet = κ`. -/
theorem Connected.card_edgeSet_eq_of_isCardRegular {V : Type u} {G : SimpleGraph V}
    {κ : Cardinal.{u}} (hConn : G.Connected) (hκ : ℵ₀ ≤ κ) (hG : IsCardRegular G κ) :
    #G.edgeSet = κ := by
  have hV : #V = κ := Connected.card_verts_eq_of_isCardRegular hConn hκ hG
  obtain ⟨x₀⟩ := hConn.nonempty
  apply le_antisymm
  · calc #G.edgeSet ≤ #(Sym2 V) := Cardinal.mk_set_le _
      _ ≤ #(V × V) := Cardinal.mk_le_of_surjective Quot.mk_surjective
      _ = #V * #V := by simp [Cardinal.mk_prod]
      _ = κ * κ := by rw [hV]
      _ = κ := Cardinal.mul_eq_self hκ
  · rw [← hG x₀]
    refine Cardinal.mk_le_of_injective (f := fun y : G.neighborSet x₀ ↦ ⟨s(x₀, y.1), y.2⟩) ?_
    intro y₁ y₂ h
    rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨-, heq⟩ | ⟨hx, -⟩
    · exact Subtype.ext heq
    · exact (y₂.2.ne hx).elim

end MetricBallOrder

/-! ### 3. Homogeneous Bethe Trees -/

section BetheTree

/-- A step-reduced finite word over an alphabet `A`: a finite list `words : List A` in which
consecutive entries are distinct (`words.IsChain (· ≠ ·)`). -/
@[ext]
structure BetheWord (A : Type u) : Type u where
  /-- The underlying list of letters in the step-reduced word. -/
  words : List A
  /-- Consecutive letters in `words` are distinct. -/
  isChain : words.IsChain (· ≠ ·)

/-- The homogeneous Bethe tree over an alphabet `A`: vertices are step-reduced words `BetheWord A`,
and two words are adjacent if and only if one is obtained by prepending a single letter of `A` to
the front of the other. -/
def betheTree (A : Type u) : SimpleGraph (BetheWord A) where
  Adj u v := (∃ a : A, u.words = a :: v.words) ∨ (∃ a : A, v.words = a :: u.words)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      · have hlen := congrArg List.length ha; simp at hlen⟩

/-- Adjacency in `betheTree A`: one word is obtained by prepending a letter to the other. -/
@[simp, grind =]
lemma betheTree_adj {A : Type u} {u v : BetheWord A} :
    (betheTree A).Adj u v ↔
      (∃ a : A, u.words = a :: v.words) ∨ (∃ a : A, v.words = a :: u.words) := Iff.rfl

private lemma exists_max_on_list {β : Type*} :
    ∀ (L : List β) (_ : L ≠ []) (f : β → ℕ), ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x
  | [], hne, _ => (hne rfl).elim
  | [a], _, _ => ⟨a, List.mem_singleton_self a, fun _ hy ↦ by rw [List.mem_singleton.mp hy]⟩
  | a :: b :: t, _, f => by
      obtain ⟨m, hm, hmax⟩ := exists_max_on_list (b :: t) (List.cons_ne_nil b t) f
      by_cases hle : f a ≤ f m
      · exact ⟨m, List.mem_cons_of_mem a hm, fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hle) (hmax y)⟩
      · exact ⟨a, List.mem_cons_self, fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ le_rfl) fun hyt ↦
            (hmax y hyt).trans (le_of_not_ge hle)⟩

private lemma betheTree_eq_tail_of_adj_of_length_le {A : Type u} {w u : BetheWord A}
    (hadj : (betheTree A).Adj w u) (hlen : u.words.length ≤ w.words.length) :
    u.words = w.words.tail := by
  rcases hadj with ⟨a, hw⟩ | ⟨a, hu⟩
  · rw [hw, List.tail_cons]
  · have := congrArg List.length hu; simp only [List.length_cons] at this; omega

/-- For every alphabet `A`, the homogeneous Bethe graph `betheTree A` is a tree. -/
theorem isTree_betheTree (A : Type u) : (betheTree A).IsTree := by
  classical
  let root : BetheWord A := ⟨[], List.isChain_nil⟩
  have : Nonempty (BetheWord A) := ⟨root⟩
  have hreach_root : ∀ (l : List A) (hl : l.IsChain (· ≠ ·)),
      (betheTree A).Reachable ⟨l, hl⟩ root := by
    intro l
    induction l with
    | nil => intro hl; exact (BetheWord.ext rfl : (⟨[], hl⟩ : BetheWord A) = root) ▸ .refl _
    | cons a t ih =>
      intro hl
      exact (Adj.reachable (Or.inl ⟨a, rfl⟩)).trans (ih (List.isChain_cons.mp hl).2)
  refine ⟨⟨fun u v ↦ (hreach_root u.words u.isChain).trans
    (hreach_root v.words v.isChain).symm⟩, fun v c hc ↦ ?_⟩
  obtain ⟨w, hw, hmax⟩ := exists_max_on_list c.support (List.ne_nil_of_mem c.start_mem_support)
    (fun x ↦ x.words.length)
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hsnd_mem : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1)
  have hpen_c' : c'.penultimate ∈ c'.support := by
    rw [← Walk.snd_reverse, ← List.mem_reverse, ← Walk.support_reverse]
    exact c'.reverse.getVert_mem_support 1
  have hpen_mem : c'.penultimate ∈ c.support := (c.mem_support_rotate_iff w hw).mp hpen_c'
  have hsnd_eq : c'.snd.words = w.words.tail :=
    betheTree_eq_tail_of_adj_of_length_le (c'.adj_snd hc'.not_nil) (hmax c'.snd hsnd_mem)
  have hpen_eq : c'.penultimate.words = w.words.tail :=
    betheTree_eq_tail_of_adj_of_length_le (c'.adj_penultimate hc'.not_nil).symm
      (hmax c'.penultimate hpen_mem)
  exact hc'.snd_ne_penultimate (BetheWord.ext (hsnd_eq.trans hpen_eq.symm))

/-- For every alphabet `A` (including `IsEmpty A`), `betheTree A` is `#A`-regular. -/
theorem isCardRegular_betheTree (A : Type u) : IsCardRegular (betheTree A) #A := by
  classical
  rintro ⟨l, hl⟩
  cases l with
  | nil =>
    let f : A → (betheTree A).neighborSet ⟨[], hl⟩ :=
      fun a ↦ ⟨⟨[a], List.isChain_singleton a⟩, Or.inr ⟨a, rfl⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a₁ a₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · simpa [f] using congrArg (fun x : (betheTree A).neighborSet ⟨[], hl⟩ ↦ x.1.words) h
      · rcases hv with ⟨a, ha⟩ | ⟨a, ha⟩
        · simp at ha
        · exact ⟨a, Subtype.ext (BetheWord.ext ha.symm)⟩
    exact Cardinal.mk_congr (Equiv.ofBijective f hbij).symm
  | cons a t =>
    have ht : t.IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
    let f : A → (betheTree A).neighborSet ⟨a :: t, hl⟩ := fun b ↦
      if hb : b = a then ⟨⟨t, ht⟩, Or.inl ⟨a, rfl⟩⟩
      else ⟨⟨b :: a :: t, List.isChain_cons_cons.mpr ⟨hb, hl⟩⟩, Or.inr ⟨b, rfl⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun b₁ b₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · have hw := congrArg (fun x : (betheTree A).neighborSet ⟨a :: t, hl⟩ ↦ x.1.words) h
        by_cases h₁ : b₁ = a <;> by_cases h₂ : b₂ = a
        · exact h₁.trans h₂.symm
        · simp only [f, h₁, h₂, ↓reduceDIte] at hw
          have hlen := congrArg List.length hw
          simp only [List.length_cons] at hlen; omega
        · simp only [f, h₁, h₂, ↓reduceDIte] at hw
          have hlen := congrArg List.length hw
          simp only [List.length_cons] at hlen; omega
        · simp only [f, h₁, h₂, ↓reduceDIte, List.cons.injEq] at hw
          exact hw.1
      · rcases hv with ⟨c, hc⟩ | ⟨b, hb⟩
        · simp only [List.cons.injEq] at hc
          exact ⟨a, Subtype.ext (BetheWord.ext (by simp [f, hc.2]))⟩
        · have hb_ne : b ≠ a := (List.isChain_cons_cons.mp (hb ▸ v.isChain)).1
          exact ⟨b, Subtype.ext (BetheWord.ext (by simp [f, hb_ne, hb]))⟩
    exact Cardinal.mk_congr (Equiv.ofBijective f hbij).symm

/-- For every nonempty alphabet `A`, the vertex type `BetheWord A` has cardinality at most
`max ℵ₀ #A`. -/
theorem card_betheWord_le (A : Type u) [Nonempty A] : #(BetheWord A) ≤ max ℵ₀ #A :=
  (Cardinal.mk_le_of_injective fun _ _ ↦ BetheWord.ext).trans_eq (Cardinal.mk_list_eq_max A)

/-- Over a singleton alphabet `A`, there are `2` step-reduced words (`[]` and `[default]`). -/
theorem card_betheWord_eq_two_of_unique (A : Type u) [Unique A] : #(BetheWord A) = 2 := by
  let a₀ : A := default
  let f : ULift.{u} Bool → BetheWord A := fun b ↦
    if b.down then ⟨[a₀], List.isChain_singleton a₀⟩ else ⟨[], List.isChain_nil⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨b₁⟩ ⟨b₂⟩ h ↦ ?_, fun ⟨l, hl⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂ <;> simp_all [f]
    · cases l with
      | nil => exact ⟨ULift.up false, BetheWord.ext rfl⟩
      | cons x xs =>
        cases xs with
        | nil => exact ⟨ULift.up true, BetheWord.ext (by simp [f, a₀, Unique.eq_default x])⟩
        | cons y _ => exact ((List.isChain_cons_cons.mp hl).1 (Subsingleton.elim x y)).elim
  calc #(BetheWord A) = #(ULift.{u} Bool) := Cardinal.mk_congr (Equiv.ofBijective f hbij).symm
    _ = 2 := by simp

private def altList {A : Type u} (a₀ a₁ : A) : ℕ → Bool → List A
  | 0, _ => []
  | n + 1, b => (if b then a₁ else a₀) :: altList a₀ a₁ n (!b)

private lemma length_altList {A : Type u} (a₀ a₁ : A) (n : ℕ) (b : Bool) :
    (altList a₀ a₁ n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [altList, ih]

private lemma isChain_altList {A : Type u} {a₀ a₁ : A} (hne : a₀ ≠ a₁) :
    ∀ (n : ℕ) (b : Bool), (altList a₀ a₁ n b).IsChain (· ≠ ·)
  | 0, _ => List.isChain_nil
  | 1, _ => List.isChain_singleton _
  | n + 2, b => by
    have ih := isChain_altList hne (n + 1) (!b)
    simp only [altList] at ih ⊢
    exact List.isChain_cons_cons.mpr ⟨by cases b; exacts [hne, hne.symm], ih⟩

/-- Over any alphabet `A` with at least two distinct letters, `#(BetheWord A) = max ℵ₀ #A`. -/
theorem card_betheWord_eq_max_of_nontrivial (A : Type u) [Nontrivial A] :
    #(BetheWord A) = max ℵ₀ #A := by
  apply le_antisymm (card_betheWord_le A)
  refine max_le ?_ ?_
  · obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
    have hnat : #(ULift.{u} ℕ) = ℵ₀ := by simp
    rw [← hnat]
    refine Cardinal.mk_le_of_injective
      (f := fun n : ULift.{u} ℕ ↦
        (⟨altList a₀ a₁ n.down false, isChain_altList hne n.down false⟩ : BetheWord A)) ?_
    intro ⟨m⟩ ⟨n⟩ h
    have hlen := congrArg (fun w : BetheWord A ↦ w.words.length) h
    simp only [length_altList] at hlen
    exact congrArg ULift.up hlen
  · refine Cardinal.mk_le_of_injective
      (f := fun a : A ↦ (⟨[a], List.isChain_singleton a⟩ : BetheWord A)) ?_
    intro a₁ a₂ h
    simpa using congrArg BetheWord.words h

/-- For every infinite cardinal `κ ≥ ℵ₀` and every nonzero cardinal `0 < μ ≤ κ`, there exists a
`μ`-regular tree of vertex cardinality at most `κ`. -/
theorem exists_isTree_isCardRegular_of_le {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hpos : 0 < μ)
    (hμ : μ ≤ κ) :
    ∃ (W : Type u) (T : SimpleGraph W), T.IsTree ∧ IsCardRegular T μ ∧ #W ≤ κ := by
  let A : Type u := μ.ord.ToType
  have hA : #A = μ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  have : Nonempty A := Cardinal.mk_ne_zero_iff.mp (by rw [hA]; exact hpos.ne')
  exact ⟨BetheWord A, betheTree A, isTree_betheTree A, hA ▸ isCardRegular_betheTree A,
    (card_betheWord_le A).trans (max_le hκ (hA.trans_le hμ))⟩

end BetheTree

/-! ### 4. Andersen--Thomassen Regular Spanning Tree Theorem -/

section AndersenThomassen

private structure IsSubtreeOn {V : Type u} (G H : SimpleGraph V) (S : Set V) : Prop where
  le : H ≤ G
  adj_mem : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ S ∧ v ∈ S
  isAcyclic : H.IsAcyclic
  connected : (H.induce S).Connected

private lemma attachLeaf_adj_iff {V : Type u} {G H : SimpleGraph V} {x y u v : V}
    (hxy : G.Adj x y) :
    (H ⊔ fromEdgeSet {s(x, y)}).Adj u v ↔ H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy.ne rfl

private lemma IsSubtreeOn.attachLeaf {V : Type u} {G H : SimpleGraph V} {S : Set V}
    (hS : IsSubtreeOn G H S) {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y) :
    IsSubtreeOn G (H ⊔ fromEdgeSet {s(x, y)}) (insert y S) := by
  classical
  let H' := H ⊔ fromEdgeSet {s(x, y)}
  let S' := insert y S
  have hle : H' ≤ G := by
    intro u v huv
    rcases (attachLeaf_adj_iff hxy).mp huv with hH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS.le hH
    · exact hxy
    · exact hxy.symm
  have hadj_mem : ∀ ⦃u v : V⦄, H'.Adj u v → u ∈ S' ∧ v ∈ S' := by
    intro u v huv
    rcases (attachLeaf_adj_iff hxy).mp huv with hH | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨Set.mem_insert_of_mem y (hS.adj_mem hH).1,
        Set.mem_insert_of_mem y (hS.adj_mem hH).2⟩
    · exact ⟨hu ▸ Set.mem_insert_of_mem y hx, hv ▸ Set.mem_insert y S⟩
    · exact ⟨hu ▸ Set.mem_insert y S, hv ▸ Set.mem_insert_of_mem y hx⟩
  have hy_uniq : ∀ z : V, H'.Adj y z → z = x := by
    intro z hyz
    rcases (attachLeaf_adj_iff hxy).mp hyz with hH | ⟨hyx, -⟩ | ⟨-, rfl⟩
    · exact (hy (hS.adj_mem hH).1).elim
    · exact (hy (hyx ▸ hx)).elim
    · rfl
  have hacyc : H'.IsAcyclic := by
    intro w c hc
    by_cases hysupp : y ∈ c.support
    · let c' := c.rotate y hysupp
      have hc' : c'.IsCycle := hc.rotate hysupp
      have h1 : c'.snd = x := hy_uniq c'.snd (c'.adj_snd hc'.not_nil)
      have h2 : c'.penultimate = x :=
        hy_uniq c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
      exact hc'.snd_ne_penultimate (h1.trans h2.symm)
    · have hp : ∀ e ∈ c.edges, e ∈ H.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : H'.Adj u v := c.edges_subset_edgeSet he
          have hu : u ≠ y := fun h ↦ hysupp (h ▸ c.fst_mem_support_of_mem_edges he)
          have hv : v ≠ y := fun h ↦ hysupp (h ▸ c.snd_mem_support_of_mem_edges he)
          rcases (attachLeaf_adj_iff hxy).mp huv with hH | ⟨-, rfl⟩ | ⟨rfl, -⟩
          · exact hH
          · exact (hv rfl).elim
          · exact (hu rfl).elim
      exact hS.isAcyclic (c.transfer H hp) (hc.transfer hp)
  have hconn : (H'.induce S').Connected := by
    let x' : S' := ⟨x, Set.mem_insert_of_mem y hx⟩
    have : Nonempty S' := ⟨x'⟩
    let inc : H.induce S →g H'.induce S' :=
      ⟨fun u ↦ ⟨u.1, Set.mem_insert_of_mem y u.2⟩, fun huv ↦ (le_sup_left : H ≤ H') huv⟩
    have hreach : ∀ u : S', (H'.induce S').Reachable u x' := by
      rintro ⟨u, hu_eq | hu⟩
      · subst hu_eq
        exact Adj.reachable ((attachLeaf_adj_iff hxy).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · obtain ⟨p⟩ := hS.connected ⟨u, hu⟩ ⟨x, hx⟩
        exact (p.map inc).reachable
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
  exact ⟨hle, hadj_mem, hacyc, hconn⟩

private lemma IsSubtreeOn.absorbWalk {V : Type u} {G H : SimpleGraph V}
    {S : Set V} (hS : IsSubtreeOn G H S) {z w : V} (p : G.Walk z w) (hw : w ∈ S) :
    ∃ (D : Finset V) (H' : SimpleGraph V),
      H ≤ H' ∧ z ∈ S ∪ (D : Set V) ∧ IsSubtreeOn G H' (S ∪ (D : Set V)) := by
  classical
  induction p with
  | nil => refine ⟨∅, H, le_rfl, ?_, ?_⟩ <;> simpa using ‹_›
  | @cons z u w hzu _ ih =>
    obtain ⟨D₀, H₀, hle₀, hu, hS₀⟩ := ih hw
    by_cases hz : z ∈ S ∪ (D₀ : Set V)
    · exact ⟨D₀, H₀, hle₀, hz, hS₀⟩
    · refine ⟨insert z D₀, H₀ ⊔ fromEdgeSet {s(u, z)}, hle₀.trans le_sup_left, by simp, ?_⟩
      have hset : S ∪ ((insert z D₀ : Finset V) : Set V) = insert z (S ∪ (D₀ : Set V)) := by
        ext a; simp only [Set.mem_union, Finset.coe_insert, Set.mem_insert_iff]; tauto
      rw [hset]
      exact hS₀.attachLeaf hu hz hzu.symm

private lemma IsSubtreeOn.absorbVertex {V : Type u} {G H : SimpleGraph V}
    {S : Set V} (hConn : G.Connected) (hS : IsSubtreeOn G H S) (z : V) :
    ∃ (D : Finset V) (H' : SimpleGraph V),
      H ≤ H' ∧ z ∈ S ∪ (D : Set V) ∧ IsSubtreeOn G H' (S ∪ (D : Set V)) := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hS.connected.nonempty
  obtain ⟨p⟩ := hConn z x₀
  exact hS.absorbWalk p hx₀

private noncomputable def stepChoiceAux {V : Type u} {G : SimpleGraph V} {κ : Cardinal.{u}}
    (hConn : G.Connected) (hκ : ℵ₀ ≤ κ) (hG : IsCardRegular G κ)
    {U_lt : Set V} {H_lt : SimpleGraph V} (z₁ z₂ : V)
    (hSub : IsSubtreeOn G H_lt U_lt) (hCard : #↥U_lt < κ) :
    { t : Finset V × V × SimpleGraph V //
      H_lt ≤ t.2.2 ∧ z₁ ∈ U_lt ∪ (t.1 : Set V) ∧ t.2.1 ∈ t.1 ∧ t.2.1 ∉ U_lt ∧
        t.2.2.Adj z₂ t.2.1 ∧ IsSubtreeOn G t.2.2 (U_lt ∪ (t.1 : Set V)) } := by
  classical
  let ex₁ := hSub.absorbVertex hConn z₁
  let D₁ := ex₁.choose
  have h₁ := ex₁.choose_spec.choose_spec
  let ex₂ := h₁.2.2.absorbVertex hConn z₂
  let D₂ := ex₂.choose
  let H₂ := ex₂.choose_spec.choose
  have h₂ := ex₂.choose_spec.choose_spec
  let S₂ : Set V := (U_lt ∪ (D₁ : Set V)) ∪ (D₂ : Set V)
  have hcard_S₂ : #↥S₂ < κ := by
    have hcard₁ : #↥(U_lt ∪ (D₁ : Set V)) < κ :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hκ hCard (D₁.finite_toSet.lt_aleph0.trans_le hκ))
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ hcard₁ (D₂.finite_toSet.lt_aleph0.trans_le hκ))
  have hdiff : (G.neighborSet z₂ \ S₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact not_le_of_gt hcard_S₂ (hG z₂ ▸ Cardinal.mk_le_mk_of_subset hemp)
  let y := Classical.choose hdiff
  have hy : y ∈ G.neighborSet z₂ \ S₂ := Classical.choose_spec hdiff
  have hset_eq : U_lt ∪ ((insert y (D₁ ∪ D₂) : Finset V) : Set V) = insert y S₂ := by
    ext a
    simp only [S₂, Set.mem_union, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff]
    tauto
  refine ⟨(insert y (D₁ ∪ D₂), y, H₂ ⊔ fromEdgeSet {s(z₂, y)}),
    h₁.1.trans (h₂.1.trans le_sup_left), ?_, Finset.mem_insert_self _ _, ?_,
    (attachLeaf_adj_iff hy.1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
  · rw [hset_eq]; exact Set.mem_insert_of_mem y (Set.mem_union_left _ h₁.2.1)
  · exact fun hyU ↦ hy.2 (Set.mem_union_left _ (Set.mem_union_left _ hyU))
  · rw [hset_eq]; exact h₂.2.2.attachLeaf h₂.2.1 hy.2 hy.1

private noncomputable def stepChoice {V : Type u} {G : SimpleGraph V} {κ : Cardinal.{u}}
    (hConn : G.Connected) (hκ : ℵ₀ ≤ κ) (hG : IsCardRegular G κ)
    (U_lt : Set V) (H_lt : SimpleGraph V) (z₁ z₂ : V) :
    Finset V × V × SimpleGraph V := by
  classical
  exact if h : IsSubtreeOn G H_lt U_lt ∧ #↥U_lt < κ then
    (stepChoiceAux hConn hκ hG z₁ z₂ h.1 h.2).1
  else (∅, z₁, ⊥)

private lemma stepChoice_spec {V : Type u} {G : SimpleGraph V} {κ : Cardinal.{u}}
    (hConn : G.Connected) (hκ : ℵ₀ ≤ κ) (hG : IsCardRegular G κ)
    {U_lt : Set V} {H_lt : SimpleGraph V} (z₁ z₂ : V)
    (hSub : IsSubtreeOn G H_lt U_lt) (hCard : #↥U_lt < κ) :
    let t := stepChoice hConn hκ hG U_lt H_lt z₁ z₂
    H_lt ≤ t.2.2 ∧ z₁ ∈ U_lt ∪ (t.1 : Set V) ∧ t.2.1 ∈ t.1 ∧ t.2.1 ∉ U_lt ∧
      t.2.2.Adj z₂ t.2.1 ∧ IsSubtreeOn G t.2.2 (U_lt ∪ (t.1 : Set V)) := by
  have h : IsSubtreeOn G H_lt U_lt ∧ #↥U_lt < κ := ⟨hSub, hCard⟩
  simp only [stepChoice, h]
  exact (stepChoiceAux hConn hκ hG z₁ z₂ h.1 h.2).2

private lemma card_ord_toType_Iio_lt {κ : Cardinal.{u}} (γ : κ.ord.ToType) :
    #(Set.Iio γ) < κ := by
  have hcard : (Ordinal.typein (α := κ.ord.ToType) (· < ·) γ).card < κ :=
    Cardinal.lt_ord.mp (Ordinal.typein_lt_self γ)
  rwa [← Ordinal.type_Iio_lt γ, Ordinal.card_type] at hcard

private lemma card_union_iio_finset_lt {V : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (v₀ : V)
    (γ : κ.ord.ToType) (D : Set.Iio γ → Finset V) :
    #↥({v₀} ∪ ⋃ δ : Set.Iio γ, (D δ : Set V)) < κ := by
  have hIio : #(Set.Iio γ) < κ := card_ord_toType_Iio_lt γ
  by_cases hfin : #(Set.Iio γ) < ℵ₀
  · have : Finite (Set.Iio γ) := Cardinal.lt_aleph0_iff_finite.mp hfin
    exact ((Set.finite_singleton v₀).union
      (Set.finite_iUnion fun δ ↦ (D δ).finite_toSet)).lt_aleph0.trans_le hκ
  · have hinf : ℵ₀ ≤ #(Set.Iio γ) := le_of_not_gt hfin
    have hbi : #↥(⋃ δ : Set.Iio γ, (D δ : Set V)) < κ := by
      refine lt_of_le_of_lt ?_ hIio
      calc #↥(⋃ δ : Set.Iio γ, (D δ : Set V))
          ≤ Cardinal.sum (fun δ : Set.Iio γ ↦ #↥(D δ : Set V)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : Set.Iio γ ↦ ℵ₀) :=
            Cardinal.sum_le_sum _ _ fun δ ↦ (D δ).finite_toSet.lt_aleph0.le
        _ = #(Set.Iio γ) * ℵ₀ := Cardinal.sum_const' _ _
        _ ≤ #(Set.Iio γ) * #(Set.Iio γ) := mul_le_mul' le_rfl hinf
        _ = #(Set.Iio γ) := Cardinal.mul_eq_self hinf
    refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ ?_ hbi)
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le hκ

private lemma isSubtreeOn_iSup_iio {V : Type u} {I : Type u} [LinearOrder I]
    {G : SimpleGraph V} (v₀ : V) (D : I → Finset V) (H : I → SimpleGraph V) (γ : I)
    (ih_le : ∀ δ < γ, (⨆ ε : Set.Iio δ, H ε.1) ≤ H δ)
    (ih_sub : ∀ δ < γ,
      IsSubtreeOn G (H δ) (({v₀} ∪ ⋃ ε : Set.Iio δ, (D ε.1 : Set V)) ∪ (D δ : Set V))) :
    IsSubtreeOn G (⨆ δ : Set.Iio γ, H δ.1) ({v₀} ∪ ⋃ δ : Set.Iio γ, (D δ.1 : Set V)) := by
  let U_lt : I → Set V := fun α ↦ {v₀} ∪ ⋃ ε : Set.Iio α, (D ε.1 : Set V)
  let H_lt : SimpleGraph V := ⨆ δ : Set.Iio γ, H δ.1
  have hsub_le : ∀ δ : Set.Iio γ, U_lt δ.1 ∪ (D δ.1 : Set V) ⊆ U_lt γ := by
    intro δ a ha
    rcases ha with (ha₀ | ha_lt) | ha_eq
    · exact Set.mem_union_left _ ha₀
    · obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp ha_lt
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨⟨ε.1, ε.2.trans δ.2⟩, hε⟩)
    · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨δ, ha_eq⟩)
  have hmono_lt : ∀ ⦃α β : I⦄, α ≤ β → β < γ → H α ≤ H β := fun α β hαβ hβγ ↦
    (eq_or_lt_of_le hαβ).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (le_iSup (fun ε : Set.Iio β ↦ H ε.1) ⟨α, hlt⟩).trans (ih_le β hβγ)
  have hdir : DirectedOn (· ≤ ·) (Set.range fun δ : Set.Iio γ ↦ H δ.1) := by
    rintro _ ⟨δ₁, rfl⟩ _ ⟨δ₂, rfl⟩
    let m : Set.Iio γ := ⟨max δ₁.1 δ₂.1, max_lt δ₁.2 δ₂.2⟩
    exact ⟨H m.1, ⟨m, rfl⟩, hmono_lt (le_max_left _ _) m.2, hmono_lt (le_max_right _ _) m.2⟩
  refine ⟨iSup_le fun δ ↦ (ih_sub δ.1 δ.2).le, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨δ, hδ⟩ := iSup_adj.mp huv
    exact ⟨hsub_le δ ((ih_sub δ.1 δ.2).adj_mem hδ).1, hsub_le δ ((ih_sub δ.1 δ.2).adj_mem hδ).2⟩
  · rw [← sSup_range]
    exact isAcyclic_sSup_of_isAcyclic_directedOn _
      (by rintro _ ⟨δ, rfl⟩; exact (ih_sub δ.1 δ.2).isAcyclic) hdir
  · let root : U_lt γ := ⟨v₀, Set.mem_union_left _ (Set.mem_singleton v₀)⟩
    have : Nonempty (U_lt γ) := ⟨root⟩
    have hreach : ∀ x : U_lt γ, (H_lt.induce (U_lt γ)).Reachable x root := by
      rintro ⟨x, hx₀ | hx⟩
      · have hxeq : (⟨x, Or.inl hx₀⟩ : U_lt γ) = root :=
          Subtype.ext (Set.mem_singleton_iff.mp hx₀)
        rw [hxeq]
      · obtain ⟨δ, hxδ⟩ := Set.mem_iUnion.mp hx
        let Sδ := U_lt δ.1 ∪ (D δ.1 : Set V)
        have hv₀_mem : v₀ ∈ Sδ :=
          Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton v₀))
        obtain ⟨p⟩ := (ih_sub δ.1 δ.2).connected ⟨x, Set.mem_union_right _ hxδ⟩ ⟨v₀, hv₀_mem⟩
        let inc : (H δ.1).induce Sδ →g H_lt.induce (U_lt γ) :=
          ⟨fun u ↦ ⟨u.1, hsub_le δ u.2⟩,
            fun huv ↦ le_iSup (fun ε : Set.Iio γ ↦ H ε.1) δ huv⟩
        exact (p.map inc).reachable
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

/-- **Andersen--Thomassen Regular Spanning Tree Theorem** (existence direction): every connected
`κ`-regular simple graph of infinite degree `κ ≥ ℵ₀` contains a `κ`-regular spanning tree. -/
theorem Connected.exists_isTree_le_isCardRegular {V : Type u} {G : SimpleGraph V}
    {κ : Cardinal.{u}} (hConn : G.Connected) (hκ : ℵ₀ ≤ κ) (hG : IsCardRegular G κ) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ IsCardRegular T κ := by
  classical
  let I : Type u := κ.ord.ToType
  have hI : #I = κ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hV : #V = κ := Connected.card_verts_eq_of_isCardRegular hConn hκ hG
  have hord_pos : 0 < κ.ord := Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le hκ)
  let w : I ≃ V := Classical.choice (Cardinal.eq.mp (hI.trans hV.symm))
  have hII : #(I × I) = #I := by simp [Cardinal.mk_prod, hI, Cardinal.mul_eq_self hκ]
  let π : I ≃ I × I := Classical.choice (Cardinal.eq.mp hII.symm)
  let v₀ : V := w (Ordinal.ToType.mk ⟨0, hord_pos⟩)
  let wfI : WellFounded (· < · : I → I → Prop) := IsWellOrder.wf
  let stage : I → Finset V × V × SimpleGraph V :=
    wfI.fix fun γ rec ↦
      stepChoice hConn hκ hG
        ({v₀} ∪ ⋃ δ : Set.Iio γ, ((rec δ.1 δ.2).1 : Set V))
        (⨆ δ : Set.Iio γ, (rec δ.1 δ.2).2.2) (w γ) (w (π γ).1)
  let D : I → Finset V := fun γ ↦ (stage γ).1
  let y : I → V := fun γ ↦ (stage γ).2.1
  let H : I → SimpleGraph V := fun γ ↦ (stage γ).2.2
  let U_lt : I → Set V := fun γ ↦ {v₀} ∪ ⋃ δ : Set.Iio γ, (D δ.1 : Set V)
  let H_lt : I → SimpleGraph V := fun γ ↦ ⨆ δ : Set.Iio γ, H δ.1
  have hinv : ∀ γ : I,
      H_lt γ ≤ H γ ∧ w γ ∈ U_lt γ ∪ (D γ : Set V) ∧ y γ ∈ D γ ∧ y γ ∉ U_lt γ ∧
        (H γ).Adj (w (π γ).1) (y γ) ∧ IsSubtreeOn G (H γ) (U_lt γ ∪ (D γ : Set V)) := by
    intro γ
    induction γ using wfI.induction with
    | h γ ih =>
      have hSub :=
        isSubtreeOn_iSup_iio v₀ D H γ (fun δ hδ ↦ (ih δ hδ).1) (fun δ hδ ↦ (ih δ hδ).2.2.2.2.2)
      have hCard : #↥(U_lt γ) < κ := card_union_iio_finset_lt hκ v₀ γ (fun δ ↦ D δ.1)
      have hspec := stepChoice_spec hConn hκ hG (w γ) (w (π γ).1) hSub hCard
      have hstage_eq : stage γ = stepChoice hConn hκ hG (U_lt γ) (H_lt γ) (w γ) (w (π γ).1) :=
        wfI.fix_eq _ γ
      dsimp only [D, y, H]
      rwa [hstage_eq]
  have hmono : Monotone H := fun α β hαβ ↦
    (eq_or_lt_of_le hαβ).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (le_iSup (fun δ : Set.Iio β ↦ H δ.1) ⟨α, hlt⟩).trans (hinv β).1
  let T : SimpleGraph V := ⨆ γ : I, H γ
  have hTG : T ≤ G := iSup_le fun γ ↦ (hinv γ).2.2.2.2.2.le
  have hT_acyc : T.IsAcyclic := by
    change (⨆ γ : I, H γ).IsAcyclic
    rw [← sSup_range]
    refine isAcyclic_sSup_of_isAcyclic_directedOn _ ?_ ?_
    · rintro _ ⟨γ, rfl⟩; exact (hinv γ).2.2.2.2.2.isAcyclic
    · rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩
      exact ⟨H (max γ₁ γ₂), ⟨max γ₁ γ₂, rfl⟩, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  have hT_conn : T.Connected := by
    have : Nonempty V := ⟨v₀⟩
    have hreach : ∀ u : V, T.Reachable u v₀ := by
      intro u
      let γ : I := w.symm u
      have hu_mem : u ∈ U_lt γ ∪ (D γ : Set V) := by simpa [γ] using (hinv γ).2.1
      have hv₀_mem : v₀ ∈ U_lt γ ∪ (D γ : Set V) :=
        Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton v₀))
      obtain ⟨p⟩ := (hinv γ).2.2.2.2.2.connected ⟨u, hu_mem⟩ ⟨v₀, hv₀_mem⟩
      let inc : (H γ).induce (U_lt γ ∪ (D γ : Set V)) →g T :=
        ⟨Subtype.val, fun huv ↦ le_iSup H γ huv⟩
      exact (p.map inc).reachable
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
  have hT_reg : IsCardRegular T κ := by
    intro v
    refine le_antisymm ((Cardinal.mk_set_le _).trans_eq hV) ?_
    let ξ : I := w.symm v
    rw [← hI]
    refine Cardinal.mk_le_of_injective
      (f := fun η : I ↦ (⟨y (π.symm (ξ, η)), ?_⟩ : T.neighborSet v)) ?_
    · let γ := π.symm (ξ, η)
      have hadj : (H γ).Adj v (y γ) := by
        have := (hinv γ).2.2.2.2.1
        rwa [show (π γ).1 = ξ by simp [γ], w.apply_symm_apply] at this
      exact le_iSup H γ hadj
    · intro η₁ η₂ heq
      have hy_eq : y (π.symm (ξ, η₁)) = y (π.symm (ξ, η₂)) := Subtype.mk.inj heq
      let γ₁ := π.symm (ξ, η₁)
      let γ₂ := π.symm (ξ, η₂)
      have hγ_eq : γ₁ = γ₂ := by
        rcases lt_trichotomy γ₁ γ₂ with hlt | hEq | hgt
        · exact ((hinv γ₂).2.2.2.1 (hy_eq ▸ Set.mem_union_right _
            (Set.mem_iUnion.mpr ⟨⟨γ₁, hlt⟩, (hinv γ₁).2.2.1⟩))).elim
        · exact hEq
        · exact ((hinv γ₁).2.2.2.1 (hy_eq.symm ▸ Set.mem_union_right _
            (Set.mem_iUnion.mpr ⟨⟨γ₂, hgt⟩, (hinv γ₂).2.2.1⟩))).elim
      simpa [γ₁, γ₂] using congrArg π hγ_eq
  exact ⟨T, hTG, ⟨hT_conn, hT_acyc⟩, hT_reg⟩

/-- **Andersen--Thomassen Regular Spanning Tree Theorem**: for every infinite cardinal `κ ≥ ℵ₀`, a
connected simple graph `G` contains a `κ`-regular spanning tree if and only if `G` is
`κ`-regular. -/
theorem Connected.exists_isTree_le_isCardRegular_iff {V : Type u} {G : SimpleGraph V}
    {κ : Cardinal.{u}} (hConn : G.Connected) (hκ : ℵ₀ ≤ κ) :
    (∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ IsCardRegular T κ) ↔ IsCardRegular G κ := by
  refine ⟨?_, Connected.exists_isTree_le_isCardRegular hConn hκ⟩
  rintro ⟨T, hTG, hTree, hReg⟩ v
  have hV : #V = κ := Connected.card_verts_eq_of_isCardRegular hTree.connected hκ hReg
  exact le_antisymm ((Cardinal.mk_set_le _).trans_eq hV)
    ((hReg v).symm.trans_le (Cardinal.mk_le_mk_of_subset (neighborSet_mono hTG v)))

end AndersenThomassen

/-! ### 5. Initial-Ordinal Topological Enumeration of Rooted Trees -/

section OrdEnum

/-- **Initial-Ordinal Topological Enumeration of Rooted Trees**: for every infinite cardinal
`κ ≥ ℵ₀`, every tree `F` on `V` with `#V = κ`, and every root vertex `v₀ : V`, there exists a
bijection `v : κ.ord.ToType ≃ V` sending the least element of `κ.ord.ToType` to `v₀` such that
every child has a strictly larger index than its parent (`hF.IsChild v₀ (v i) (v j) → i < j`). -/
theorem IsTree.exists_ord_enum_children_gt {V : Type u} {F : SimpleGraph V} (hF : F.IsTree)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hV : #V = κ) (v₀ : V) :
    ∃ v : κ.ord.ToType ≃ V,
      (∃ z : κ.ord.ToType, IsLeast Set.univ z ∧ v z = v₀) ∧
        ∀ ⦃i j : κ.ord.ToType⦄, hF.IsChild v₀ (v i) (v j) → i < j := by
  classical
  let I : Type u := κ.ord.ToType
  have hI : #I = κ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hord_pos : 0 < κ.ord := Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le hκ)
  let z₀ : I := Ordinal.ToType.mk ⟨0, hord_pos⟩
  have hz₀_le : ∀ a : I, z₀ ≤ a := fun a ↦ by
    rw [← Ordinal.ToType.mk.symm.le_iff_le]
    simp only [z₀, OrderIso.symm_apply_apply]
    exact Subtype.mk_le_mk.mpr zero_le
  let g₀ : V ≃ I := Classical.choice (Cardinal.eq.mp (hV.trans hI.symm))
  let g : V ≃ I := g₀.trans (Equiv.swap (g₀ v₀) z₀)
  have hgv₀ : g v₀ = z₀ := by simp [g]
  have hanc_nonempty : ∀ x : V, ((hF.ancestorFinset v₀ x).image g).Nonempty := fun x ↦
    Finset.Nonempty.image ⟨x, (hF.mem_ancestorFinset_iff).mpr (hF.isAncestor_refl v₀ x)⟩ g
  let μ : V → I := fun x ↦ ((hF.ancestorFinset v₀ x).image g).max' (hanc_nonempty x)
  have hg_le_μ : ∀ x : V, g x ≤ μ x := fun x ↦
    Finset.le_max' _ _
      (Finset.mem_image.mpr ⟨x, (hF.mem_ancestorFinset_iff).mpr (hF.isAncestor_refl v₀ x), rfl⟩)
  have hμ_v₀ : μ v₀ = z₀ := by simp [μ, hgv₀]
  have hμ_mono : ∀ ⦃x y : V⦄, hF.IsAncestor v₀ x y → μ x ≤ μ y := by
    intro x y hxy
    refine Finset.max'_le _ _ _ fun a ha ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.le_max' _ _ (Finset.mem_image.mpr
      ⟨u, (hF.mem_ancestorFinset_iff).mpr
        (hF.isAncestor_trans ((hF.mem_ancestorFinset_iff).mp hu) hxy), rfl⟩)
  let Φ : V ↪ I × (ℕ × I) :=
    ⟨fun x ↦ (μ x, (F.dist v₀ x, g x)), fun x y h ↦ g.injective (congrArg (fun p ↦ p.2.2) h)⟩
  let R : (I × (ℕ × I)) → (I × (ℕ × I)) → Prop :=
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
  let r : V → V → Prop := Φ ⁻¹'o R
  have hr_wo : IsWellOrder V r := (RelEmbedding.preimage Φ R).isWellOrder
  have hr_iff : ∀ x y : V,
      r x y ↔ μ x < μ y ∨
        (μ x = μ y ∧ (F.dist v₀ x < F.dist v₀ y ∨ (F.dist v₀ x = F.dist v₀ y ∧ g x < g y))) := by
    intro x y
    change R (μ x, (F.dist v₀ x, g x)) (μ y, (F.dist v₀ y, g y)) ↔ _
    simp [R, Prod.lex_def]
  have hnot_lt_v₀ : ∀ x : V, ¬r x v₀ := by
    intro x hx
    rw [hr_iff, hμ_v₀, dist_self, hgv₀] at hx
    rcases hx with hlt | ⟨-, hlt | ⟨-, hlt⟩⟩
    · exact not_lt_of_ge (hz₀_le (μ x)) hlt
    · exact Nat.not_lt_zero _ hlt
    · exact not_lt_of_ge (hz₀_le (g x)) hlt
  have hr_of_isChild : ∀ ⦃x y : V⦄, hF.IsChild v₀ x y → r x y := by
    intro x y hxy
    rw [hr_iff]
    refine (lt_or_eq_of_le (hμ_mono hxy.isAncestor)).imp id fun heq ↦ ⟨heq, Or.inl ?_⟩
    have hdist := (hF.isChild_iff_adj_and_dist_eq.mp hxy).2
    omega
  have htype : Ordinal.type r = κ.ord := by
    apply le_antisymm
    · refine le_of_forall_lt fun o ho ↦ ?_
      obtain ⟨x, rfl⟩ := Ordinal.typein_surj r ho
      rw [Cardinal.lt_ord, ← Ordinal.type_subrel, Ordinal.card_type]
      have hinj : #↥{z : V | r z x} ≤ #↥(insert (μ x) (Set.Iio (μ x))) := by
        refine Cardinal.mk_le_of_injective
          (f := fun z : {z : V | r z x} ↦
            (⟨g z.1, ?_⟩ : ↥(insert (μ x) (Set.Iio (μ x))))) ?_
        · have hμle : μ z.1 ≤ μ x := by
            rcases (hr_iff z.1 x).mp z.2 with hlt | ⟨heq, -⟩
            · exact hlt.le
            · exact heq.le
          exact (eq_or_lt_of_le ((hg_le_μ z.1).trans hμle)).elim
            (fun heq ↦ Set.mem_insert_iff.mpr (Or.inl heq))
            (fun hlt ↦ Set.mem_insert_iff.mpr (Or.inr hlt))
        · exact fun z₁ z₂ h ↦ Subtype.ext (g.injective (Subtype.mk.inj h))
      exact hinj.trans_lt (Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ
        (card_ord_toType_Iio_lt (μ x)) (Cardinal.one_lt_aleph0.trans_le hκ)))
    · have hcard_type : (Ordinal.type r).card = κ := (Ordinal.card_type r).trans hV
      simpa [hcard_type] using Cardinal.ord_card_le (Ordinal.type r)
  let iso : (· < · : I → I → Prop) ≃r r :=
    Classical.choice (Ordinal.type_eq.mp ((Ordinal.type_toType κ.ord).trans htype.symm))
  refine ⟨iso.toEquiv, ⟨iso.symm v₀, ⟨Set.mem_univ _, fun a _ ↦ ?_⟩, iso.apply_symm_apply v₀⟩,
    fun i j hchild ↦ iso.map_rel_iff.mp (hr_of_isChild hchild)⟩
  by_contra hlt
  have hr_a : r (iso a) (iso (iso.symm v₀)) := iso.map_rel_iff.mpr (not_le.mp hlt)
  rw [iso.apply_symm_apply] at hr_a
  exact hnot_lt_v₀ (iso a) hr_a

end OrdEnum

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive infinite-degree witness: the countable complete graph `completeGraph ℕ` is
`ℵ₀`-regular. -/
theorem isCardRegular_completeGraph_nat : IsCardRegular (completeGraph ℕ) ℵ₀ := by
  intro n
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_nat) ?_
  rw [← Cardinal.mk_nat]
  refine Cardinal.mk_le_of_injective
    (f := fun m : ℕ ↦ (⟨n + 1 + m, by simp; omega⟩ : (completeGraph ℕ).neighborSet n)) ?_
  intro m₁ m₂ h
  have heq : n + 1 + m₁ = n + 1 + m₂ := Subtype.mk.inj h
  omega

/-- Joint domain witness for `Connected.exists_isTree_le_isCardRegular`: `completeGraph ℕ` is
connected (and `ℵ₀`-regular by `isCardRegular_completeGraph_nat`). -/
theorem connected_completeGraph_nat : (completeGraph ℕ).Connected :=
  connected_top

/-- Positive infinite-tree witness: the bi-infinite integer line `hasse ℤ` is `2`-regular. -/
theorem isCardRegular_hasse_int : IsCardRegular (hasse ℤ) 2 := by
  intro a
  let f : Bool → (hasse ℤ).neighborSet a := fun b ↦
    if b then ⟨a + 1, hasse_int_adj_iff.mpr (Or.inl rfl)⟩
    else ⟨a - 1, hasse_int_adj_iff.mpr (Or.inr (by omega))⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun b₁ b₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hv := Subtype.mk.inj h
      cases b₁ <;> cases b₂
      · rfl
      · change a - 1 = a + 1 at hv; omega
      · change a + 1 = a - 1 at hv; omega
      · rfl
    · rcases hasse_int_adj_iff.mp hx with rfl | rfl
      · exact ⟨true, Subtype.ext rfl⟩
      · exact ⟨false, Subtype.ext (by simp [f])⟩
  calc #((hasse ℤ).neighborSet a) = #Bool := Cardinal.mk_congr (Equiv.ofBijective f hbij).symm
    _ = 2 := Cardinal.mk_bool

/-- Sharpness setup for `ℵ₀ ≤ κ` in `Connected.exists_isTree_le_isCardRegular`: the finite
3-cycle `cycleGraph 3` is connected and `2`-regular. -/
theorem connected_and_isCardRegular_cycleGraph_three :
    (cycleGraph 3).Connected ∧ IsCardRegular (cycleGraph 3) 2 := by
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  change IsCardRegular (cycleGraph 3) (2 : ℕ)
  rw [isCardRegular_iff_isRegularOfDegree (cycleGraph 3) 2]
  intro v
  fin_cases v <;> decide

/-- Sharpness counterexample for `ℵ₀ ≤ κ` in `Connected.exists_isTree_le_isCardRegular`: although
`cycleGraph 3` is connected and `2`-regular, it admits no `2`-regular spanning tree. -/
theorem not_exists_isTree_le_isCardRegular_cycleGraph_three :
    ¬∃ T : SimpleGraph (Fin 3), T ≤ cycleGraph 3 ∧ T.IsTree ∧ IsCardRegular T 2 := by
  rintro ⟨T, -, hTree, hReg⟩
  have hadj_all : ∀ u v : Fin 3, u ≠ v → T.Adj u v := by
    intro u v huv
    by_contra hnot
    have hsub : Subsingleton (T.neighborSet u) := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
      have ⟨hux, huy⟩ : u ≠ x ∧ u ≠ y := ⟨hx.ne, hy.ne⟩
      have ⟨hvx, hvy⟩ : x ≠ v ∧ y ≠ v := ⟨fun h ↦ hnot (h ▸ hx), fun h ↦ hnot (h ▸ hy)⟩
      fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all⟩
    have hle1 : #(T.neighborSet u) ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr hsub
    exact absurd (hReg u ▸ hle1) (by simp)
  let tail : T.Walk 1 0 := .cons (hadj_all 1 2 (by decide)) (.cons (hadj_all 2 0 (by decide)) .nil)
  have hsupp : tail.support = [1, 2, 0] := rfl
  have hedges : tail.edges = [s(1, 2), s(2, 0)] := rfl
  refine hTree.isAcyclic (.cons (hadj_all 0 1 (by decide)) tail)
    ((Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' ?_, ?_⟩)
  · rw [hsupp]; decide
  · rw [hedges]; decide

end Witnesses

end PaperLib.SimpleGraph
