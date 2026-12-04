module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.HamannTightSep

/-!
# Canonical Tree Decompositions from Nested Tight Separation Systems

Constructs a tree decomposition `(treeGraph 𝒩, treeBag 𝒩)` on `TreeNode 𝒩 : Type u` from any
nested symmetric system `𝒩` of finite-order tight separations of a locally finite connected graph:

1. **Nested tight separation systems & orientations**: `IsNestedTightFamily`, `TreeNode`,
   finiteness of orientation differences, and unique edge realization `edgeLeft` / `edgeRight`.
2. **Tree structure and decomposition**: `isTree_treeGraph`, `treeSide_treeGraph`,
   `isTreeDecomposition_treeGraph`, `edgeSep_treeGraph_eq_swap`, tight and distinct edge
   separations, finite bag fibers, restriction along `𝒩₁ ⊆ 𝒩₂`, and `Aut(G)`-canonicity.
3. **Bounded-width criterion and bag torsos**: uniform finite width under quasi-transitivity when
   all bags are finite, plus locally finite connected `bagTorso`, shortcut walks, pairwise disjoint
   attached sides, and lifting of torso edges into `G`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section NestedTightSystem

variable {V : Type u} {G : SimpleGraph V}

/-- A symmetric nested family of tight finite-order separations of order at most `k`. -/
structure IsNestedTightFamily (G : SimpleGraph V) (k : ℕ) (𝒩 : Set (Set V × Set V)) : Prop where
  tight : ∀ p ∈ 𝒩, G.IsTightSeparation p.1 p.2
  fin : ∀ p ∈ 𝒩, (p.1 ∩ p.2).Finite
  order_le : ∀ p ∈ 𝒩, (p.1 ∩ p.2).ncard ≤ k
  symm : ∀ p ∈ 𝒩, p.swap ∈ 𝒩
  nested : ∀ p ∈ 𝒩, ∀ q ∈ 𝒩, HNest p q

/-- A family of separations is `Aut(G)`-invariant if it is closed under `hMap`. -/
def IsAutInvariant (G : SimpleGraph V) (𝒩 : Set (Set V × Set V)) : Prop :=
  ∀ (g : G ≃g G) {p : Set V × Set V}, p ∈ 𝒩 → hMap g p ∈ 𝒩

lemma IsTightSeparation.nonempty_sdiff_left {p : Set V × Set V}
    (hp : G.IsTightSeparation p.1 p.2) : (p.1 \ p.2).Nonempty := by
  obtain ⟨_, C₁, _, hC₁, _, _, _⟩ := hp
  obtain ⟨⟨x, hx⟩, hrep⟩ := C₁.exists_rep
  exact ⟨x, hC₁ ⟨hx, hrep⟩⟩

lemma IsTightSeparation.nonempty_sdiff_right {p : Set V × Set V}
    (hp : G.IsTightSeparation p.1 p.2) : (p.2 \ p.1).Nonempty :=
  nonempty_sdiff_left (p := p.swap) hp.symm

lemma IsTightSeparation.hNot_le_swap {p : Set V × Set V}
    (hp : G.IsTightSeparation p.1 p.2) : ¬ HLe p p.swap := by
  intro h
  obtain ⟨x, hx1, hx2⟩ := hp.nonempty_sdiff_left
  exact hx2 (h.1 hx1)

lemma IsTightSeparation.hNe_swap {p : Set V × Set V}
    (hp : G.IsTightSeparation p.1 p.2) : p ≠ p.swap := fun heq ↦
  hp.hNot_le_swap (heq ▸ HLe.refl p)

lemma IsTightSeparation.not_sepLe_and_sepLe_swap {p q : Set V × Set V}
    (hp : G.IsTightSeparation p.1 p.2) (hq : G.IsSeparation q.1 q.2) :
    ¬ (HLe p q ∧ HLe p q.swap) := by
  rintro ⟨h1, h2⟩
  obtain ⟨x, hx1, hx2⟩ := hp.nonempty_sdiff_left
  rcases hq.hMem_lr x with hq1 | hq2
  · exact hx2 (h2.2 hq1)
  · exact hx2 (h1.2 hq2)

lemma IsNestedTightFamily.mono {k k' : ℕ} {𝒩 : Set (Set V × Set V)}
    (h : G.IsNestedTightFamily k 𝒩) (hle : k ≤ k') : G.IsNestedTightFamily k' 𝒩 :=
  ⟨h.tight, h.fin, fun p hp ↦ (h.order_le p hp).trans hle, h.symm, h.nested⟩

/-- Consistent orientations of `𝒩` whose "bad set" `{e ∈ O | v ∈ e.1 \ e.2}` is finite for
every vertex `v`. Under our convention, `e = (A, B) ∈ O` means the node lies on the `B`-side
(`e.2`). -/
def TreeNode (𝒩 : Set (Set V × Set V)) : Type u :=
  {O : Set (Set V × Set V) //
    O ⊆ 𝒩 ∧
    (∀ e ∈ 𝒩, e ∈ O ↔ e.swap ∉ O) ∧
    (∀ e₁ ∈ 𝒩, ∀ e₂ ∈ O, HLe e₁ e₂ → e₁ ∈ O) ∧
    ∀ v : V, {e ∈ O | v ∈ e.1 \ e.2}.Finite}

lemma TreeNode.ext {𝒩 : Set (Set V × Set V)} {O₁ O₂ : TreeNode 𝒩} (h : O₁.1 = O₂.1) :
    O₁ = O₂ := Subtype.ext h

lemma TreeNode.subset {𝒩 : Set (Set V × Set V)} (O : TreeNode 𝒩) : O.1 ⊆ 𝒩 := O.2.1

lemma TreeNode.mem_iff_swap_notMem {𝒩 : Set (Set V × Set V)} (O : TreeNode 𝒩) {e : Set V × Set V}
    (he : e ∈ 𝒩) : e ∈ O.1 ↔ e.swap ∉ O.1 := O.2.2.1 e he

lemma TreeNode.mem_of_sepLe {𝒩 : Set (Set V × Set V)} (O : TreeNode 𝒩) {e₁ e₂ : Set V × Set V}
    (he₁ : e₁ ∈ 𝒩) (he₂ : e₂ ∈ O.1) (hle : HLe e₁ e₂) : e₁ ∈ O.1 :=
  O.2.2.2.1 e₁ he₁ e₂ he₂ hle

lemma TreeNode.finite_bad {𝒩 : Set (Set V × Set V)} (O : TreeNode 𝒩) (v : V) :
    {e ∈ O.1 | v ∈ e.1 \ e.2}.Finite := O.2.2.2.2 v

lemma TreeNode.swap_mem_of_notMem {𝒩 : Set (Set V × Set V)} (O : TreeNode 𝒩) {e : Set V × Set V}
    (he : e ∈ 𝒩) (hnot : e ∉ O.1) : e.swap ∈ O.1 := by
  by_contra hs
  exact hnot ((O.mem_iff_swap_notMem he).mpr hs)

lemma TreeNode.swap_notMem_of_mem {𝒩 : Set (Set V × Set V)} (O : TreeNode 𝒩) {e : Set V × Set V}
    (he : e ∈ O.1) : e.swap ∉ O.1 :=
  (O.mem_iff_swap_notMem (O.subset he)).mp he

/-- Checking finiteness of the bad set at a single vertex `v₀` suffices for `TreeNode`. -/
lemma finite_bad_forall_of_exists [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) {O : Set (Set V × Set V)}
    (hO : O ⊆ 𝒩) {v₀ : V} (hfin₀ : {e ∈ O | v₀ ∈ e.1 \ e.2}.Finite) (w : V) :
    {e ∈ O | w ∈ e.1 \ e.2}.Finite := by
  have h1 : {e ∈ 𝒩 | v₀ ∈ e.1 ∩ e.2}.Finite :=
    (finite_tight_separations_mem (G := G) hconn k v₀).subset fun e he ↦
      ⟨h𝒩.tight e he.1, h𝒩.fin e he.1, h𝒩.order_le e he.1, he.2⟩
  have h2 : {e ∈ 𝒩 | w ∈ e.1 \ e.2 ∧ v₀ ∈ e.2 \ e.1}.Finite :=
    (finite_tight_separations_between (G := G) hconn k w v₀).subset fun e he ↦
      ⟨h𝒩.tight e he.1, h𝒩.fin e he.1, h𝒩.order_le e he.1, he.2.1.1, he.2.2.1⟩
  refine ((hfin₀.union h1).union h2).subset fun e ⟨heO, hw⟩ ↦ ?_
  have he𝒩 := hO heO
  rcases (h𝒩.tight e he𝒩).1.hMem_lr v₀ with hv1 | hv2
  · by_cases hv2 : v₀ ∈ e.2
    · exact .inl (.inr ⟨he𝒩, hv1, hv2⟩)
    · exact .inl (.inl ⟨heO, hv1, hv2⟩)
  · by_cases hv1 : v₀ ∈ e.1
    · exact .inl (.inr ⟨he𝒩, hv1, hv2⟩)
    · exact .inr ⟨he𝒩, hw, hv2, hv1⟩

/-- The symmetric difference (oriented difference) between any two tree nodes is finite. -/
theorem TreeNode.finite_sdiff [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    (O₁ O₂ : TreeNode 𝒩) : (O₁.1 \ O₂.1).Finite := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have h1 : {e ∈ O₁.1 | v₀ ∈ e.1 \ e.2}.Finite := O₁.finite_bad v₀
  have h2 : (Prod.swap '' {f ∈ O₂.1 | v₀ ∈ f.1 \ f.2}).Finite := (O₂.finite_bad v₀).image _
  have h3 : {e ∈ 𝒩 | v₀ ∈ e.1 ∩ e.2}.Finite :=
    (finite_tight_separations_mem (G := G) hconn k v₀).subset fun e he ↦
      ⟨h𝒩.tight e he.1, h𝒩.fin e he.1, h𝒩.order_le e he.1, he.2⟩
  refine ((h1.union h2).union h3).subset fun e ⟨he1, he2⟩ ↦ ?_
  have he𝒩 := O₁.subset he1
  rcases (h𝒩.tight e he𝒩).1.hMem_lr v₀ with hv1 | hv2
  · by_cases hv2 : v₀ ∈ e.2
    · exact .inr ⟨he𝒩, hv1, hv2⟩
    · exact .inl (.inl ⟨he1, hv1, hv2⟩)
  · by_cases hv1 : v₀ ∈ e.1
    · exact .inr ⟨he𝒩, hv1, hv2⟩
    · exact .inl (.inr ⟨e.swap, ⟨O₂.swap_mem_of_notMem he𝒩 he2, hv2, hv1⟩, Prod.swap_swap e⟩)

/-- Every finite nonempty set of separations has a `HLe`-maximal element. -/
lemma exists_maximal_sepLe {D : Set (Set V × Set V)} (hfin : D.Finite) (hne : D.Nonempty) :
    ∃ e ∈ D, ∀ f ∈ D, HLe e f → f = e := by
  revert hne
  refine Set.Finite.induction_on D hfin (fun hne ↦ (Set.not_nonempty_empty hne).elim) ?_
  intro a s _ _ ih _
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := ih hs
    by_cases hma : HLe m a
    · refine ⟨a, Set.mem_insert a s, fun f hf haf ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hf with rfl | hfs
      · rfl
      · have hfm := hmax f hfs (hma.trans haf)
        subst hfm
        exact HLe.antisymm hma haf
    · refine ⟨m, Set.mem_insert_of_mem a hm, fun f hf hmf ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hf with rfl | hfs
      · exact (hma hmf).elim
      · exact hmax f hfs hmf
  · rw [Set.not_nonempty_iff_eq_empty] at hs
    subst hs
    exact ⟨a, Set.mem_insert a ∅, fun f hf _ ↦ by simpa using hf⟩

/-- The bag of a tree node `O` is the intersection of all right sides `e.2` for `e ∈ O`. -/
def treeBag (𝒩 : Set (Set V × Set V)) (O : TreeNode 𝒩) : Set V :=
  ⋂ e ∈ O.1, e.2

lemma mem_treeBag_iff {𝒩 : Set (Set V × Set V)} {O : TreeNode 𝒩} {v : V} :
    v ∈ treeBag 𝒩 O ↔ ∀ e ∈ O.1, v ∈ e.2 := by
  simp only [treeBag, Set.mem_iInter]

/-- The tree graph on `TreeNode 𝒩`: two nodes are adjacent iff they differ by flipping a single
separation `e ∈ 𝒩`. -/
def treeGraph (𝒩 : Set (Set V × Set V)) : SimpleGraph (TreeNode 𝒩) where
  Adj O₁ O₂ := ∃ e ∈ 𝒩, O₁.1 \ O₂.1 = {e}
  symm := ⟨by
    rintro O₁ O₂ ⟨e, he, hdiff⟩
    refine ⟨e.swap, ?_, ?_⟩
    · have : e.swap ∈ O₂.1 := by
        have he1 : e ∈ O₁.1 \ O₂.1 := hdiff.symm ▸ Set.mem_singleton e
        exact O₂.swap_mem_of_notMem he he1.2
      exact O₂.subset this
    · ext f
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro ⟨hf2, hf1⟩
        have hf𝒩 := O₂.subset hf2
        have hfs : f.swap ∈ O₁.1 \ O₂.1 :=
          ⟨O₁.swap_mem_of_notMem hf𝒩 hf1, O₂.swap_notMem_of_mem hf2⟩
        rw [hdiff, Set.mem_singleton_iff] at hfs
        have := congrArg Prod.swap hfs
        simpa using this
      · rintro rfl
        have he1 : e ∈ O₁.1 \ O₂.1 := hdiff.symm ▸ Set.mem_singleton e
        exact ⟨O₂.swap_mem_of_notMem he he1.2, O₁.swap_notMem_of_mem he1.1⟩⟩
  loopless := ⟨by
    intro O ⟨e, _, hdiff⟩
    have h := Set.mem_singleton e
    rw [← hdiff, Set.sdiff_self] at h
    exact h⟩

lemma treeGraph_adj_sdiff_swap {𝒩 : Set (Set V × Set V)} {O₁ O₂ : TreeNode 𝒩}
    {e : Set V × Set V} (he : e ∈ 𝒩) (hdiff : O₁.1 \ O₂.1 = {e}) :
    O₂.1 \ O₁.1 = {e.swap} := by
  ext f
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro ⟨hf2, hf1⟩
    have hf𝒩 := O₂.subset hf2
    have hfs : f.swap ∈ O₁.1 \ O₂.1 :=
      ⟨O₁.swap_mem_of_notMem hf𝒩 hf1, O₂.swap_notMem_of_mem hf2⟩
    rw [hdiff, Set.mem_singleton_iff] at hfs
    have := congrArg Prod.swap hfs
    simpa using this
  · rintro rfl
    have he1 : e ∈ O₁.1 \ O₂.1 := hdiff.symm ▸ Set.mem_singleton e
    exact ⟨O₂.swap_mem_of_notMem he he1.2, O₁.swap_notMem_of_mem he1.1⟩

/-- Flipping a `HLe`-maximal element `e` of `O₁ \ O₂` produces a valid adjacent `TreeNode`
strictly closer to `O₂`. -/
lemma TreeNode.exists_flip_step {k : ℕ} {𝒩 : Set (Set V × Set V)}
    (h𝒩 : G.IsNestedTightFamily k 𝒩) {O₁ O₂ : TreeNode 𝒩} {e : Set V × Set V}
    (heD : e ∈ O₁.1 \ O₂.1) (hmax : ∀ f ∈ O₁.1 \ O₂.1, HLe e f → f = e) :
    ∃ O' : TreeNode 𝒩, (treeGraph 𝒩).Adj O₁ O' ∧ O₁.1 \ O'.1 = {e} ∧
      O'.1 = insert e.swap (O₁.1 \ {e}) ∧ O'.1 \ O₂.1 = (O₁.1 \ O₂.1) \ {e} ∧
      O'.1 ⊆ O₁.1 ∪ O₂.1 := by
  have he𝒩 : e ∈ 𝒩 := O₁.subset heD.1
  have hes𝒩 : e.swap ∈ 𝒩 := h𝒩.symm e he𝒩
  have hes2 : e.swap ∈ O₂.1 := O₂.swap_mem_of_notMem he𝒩 heD.2
  have hne : e ≠ e.swap := (h𝒩.tight e he𝒩).hNe_swap
  let S' : Set (Set V × Set V) := insert e.swap (O₁.1 \ {e})
  have hS'_sub : S' ⊆ 𝒩 := by
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨hf1, _⟩
    · exact hes𝒩
    · exact O₁.subset hf1
  have hS'_tot : ∀ f ∈ 𝒩, f ∈ S' ↔ f.swap ∉ S' := by
    intro f hf𝒩
    by_cases hfe : f = e
    · subst hfe
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (hne h).elim
        · exact (h rfl).elim
      · intro h; exact (h (Set.mem_insert _ _)).elim
    · by_cases hfes : f = e.swap
      · subst hfes
        constructor
        · intro _; rintro (h | ⟨_, h⟩)
          · exact hne (by simpa using h)
          · exact h (by simp)
        · intro _; exact Set.mem_insert _ _
      · have hfsne : f.swap ≠ e := fun h ↦ hfes (by rw [← h, Prod.swap_swap])
        have hfsnes : f.swap ≠ e.swap := fun h ↦ hfe (by
          have := congrArg Prod.swap h; simpa using this)
        have h1 : f ∈ S' ↔ f ∈ O₁.1 := by
          simp only [S', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            hfe, hfes, false_or, not_false_eq_true, and_true]
        have h2 : f.swap ∈ S' ↔ f.swap ∈ O₁.1 := by
          simp only [S', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            hfsne, hfsnes, false_or, not_false_eq_true, and_true]
        rw [h1, h2]
        exact O₁.mem_iff_swap_notMem hf𝒩
  have hS'_down : ∀ f₁ ∈ 𝒩, ∀ f₂ ∈ S', HLe f₁ f₂ → f₁ ∈ S' := by
    intro f₁ hf₁ f₂ hf₂ hle
    rcases Set.mem_insert_iff.mp hf₂ with rfl | ⟨hf₂1, hf₂ne⟩
    · have hf₁2 : f₁ ∈ O₂.1 := O₂.mem_of_sepLe hf₁ hes2 hle
      by_cases hf1es : f₁ = e.swap
      · exact Set.mem_insert_iff.mpr (.inl hf1es)
      · have hf1ne : f₁ ≠ e := fun h ↦ (h𝒩.tight e he𝒩).hNot_le_swap (h ▸ hle)
        refine Set.mem_insert_of_mem _ ⟨?_, hf1ne⟩
        by_contra hf1n1
        have hf1s1 : f₁.swap ∈ O₁.1 := O₁.swap_mem_of_notMem hf₁ hf1n1
        have hf1sD : f₁.swap ∈ O₁.1 \ O₂.1 := ⟨hf1s1, O₂.swap_notMem_of_mem hf₁2⟩
        have hswap_le : HLe e f₁.swap := by simpa using hle.swap
        have heq := hmax f₁.swap hf1sD hswap_le
        exact hf1es (by rw [← heq, Prod.swap_swap])
    · have hf₁1 : f₁ ∈ O₁.1 := O₁.mem_of_sepLe hf₁ hf₂1 hle
      by_cases hf1ne : f₁ = e
      · subst hf1ne
        have hf₂2 : f₂ ∈ O₂.1 := by
          by_contra hf₂n2
          exact hf₂ne (hmax f₂ ⟨hf₂1, hf₂n2⟩ hle)
        exact (heD.2 (O₂.mem_of_sepLe he𝒩 hf₂2 hle)).elim
      · exact Set.mem_insert_of_mem _ ⟨hf₁1, hf1ne⟩
  have hS'_fin : ∀ v : V, {f ∈ S' | v ∈ f.1 \ f.2}.Finite := fun v ↦
    ((O₁.finite_bad v).insert e.swap).subset fun f ⟨hfS', hv⟩ ↦ by
      rcases Set.mem_insert_iff.mp hfS' with rfl | ⟨hf1, _⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hf1, hv⟩
  let O' : TreeNode 𝒩 := ⟨S', hS'_sub, hS'_tot, hS'_down, hS'_fin⟩
  have hsdiff1 : O₁.1 \ O'.1 = {e} := by
    ext f
    simp only [O', S', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and,
      not_not]
    constructor
    · rintro ⟨hf1, _, h⟩; exact h hf1
    · rintro rfl; exact ⟨heD.1, hne, fun _ ↦ rfl⟩
  have hsdiff2 : O'.1 \ O₂.1 = (O₁.1 \ O₂.1) \ {e} := by
    ext f
    simp only [O', S', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨hf1, hne'⟩, hf2⟩
      · exact (hf2 hes2).elim
      · exact ⟨⟨hf1, hf2⟩, hne'⟩
    · rintro ⟨⟨hf1, hf2⟩, hne'⟩
      exact ⟨.inr ⟨hf1, hne'⟩, hf2⟩
  have hsubU : O'.1 ⊆ O₁.1 ∪ O₂.1 := fun f hf ↦ by
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨hf1, _⟩
    · exact .inr hes2
    · exact .inl hf1
  exact ⟨O', ⟨e, he𝒩, hsdiff1⟩, hsdiff1, rfl, hsdiff2, hsubU⟩

/-- Between any two tree nodes `O₁, O₂`, there is a walk in `treeGraph 𝒩` whose vertices all lie
in `{P | P.1 ⊆ O₁.1 ∪ O₂.1}` and whose edges only flip elements of `O₁.1 \ O₂.1`. -/
theorem TreeNode.exists_walk_between [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O₁ O₂ : TreeNode 𝒩) :
    ∃ p : (treeGraph 𝒩).Walk O₁ O₂,
      (∀ P ∈ p.support, P.1 ⊆ O₁.1 ∪ O₂.1) ∧
      (∀ P ∈ p.support, O₁.1 ∩ O₂.1 ⊆ P.1) := by
  have aux : ∀ n : ℕ, ∀ A : TreeNode 𝒩, (A.1 \ O₂.1).ncard = n →
      ∃ p : (treeGraph 𝒩).Walk A O₂,
        (∀ P ∈ p.support, P.1 ⊆ A.1 ∪ O₂.1) ∧
        (∀ P ∈ p.support, A.1 ∩ O₂.1 ⊆ P.1) := by
    intro n
    induction n with
    | zero =>
      intro A h0
      have hfin := A.finite_sdiff hconn h𝒩 O₂
      have hemp : A.1 \ O₂.1 = ∅ := (Set.ncard_eq_zero hfin).mp h0
      have hEq : A = O₂ := TreeNode.ext <| Set.Subset.antisymm
        (fun f hf1 ↦ by by_contra hf2; exact Set.notMem_empty f (hemp ▸ ⟨hf1, hf2⟩))
        fun f hf2 ↦ by
          by_contra hf1
          have hf𝒩 := O₂.subset hf2
          have hfs : f.swap ∈ A.1 \ O₂.1 :=
            ⟨A.swap_mem_of_notMem hf𝒩 hf1, O₂.swap_notMem_of_mem hf2⟩
          rw [hemp] at hfs; exact hfs
      subst hEq
      exact ⟨.nil, fun P hP ↦ by
          have : P = A := List.mem_singleton.mp hP
          subst this; exact Set.subset_union_left,
        fun P hP ↦ by
          have : P = A := List.mem_singleton.mp hP
          subst this; exact Set.inter_subset_left⟩
    | succ m ih =>
      intro A hcard
      have hfin := A.finite_sdiff hconn h𝒩 O₂
      have hne : (A.1 \ O₂.1).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Set.ncard_empty] at hcard; exact Nat.zero_ne_add_one m hcard
      obtain ⟨e, heD, hmax⟩ := exists_maximal_sepLe hfin hne
      obtain ⟨A', hadj, _, hA'eq, hdiff', hsubU⟩ := A.exists_flip_step h𝒩 heD hmax
      have hcard' : (A'.1 \ O₂.1).ncard = m := by
        rw [hdiff']
        have h1 := Set.ncard_sdiff_singleton_add_one heD hfin
        omega
      obtain ⟨q, hqU, hqI⟩ := ih A' hcard'
      refine ⟨.cons hadj q, fun P hP ↦ ?_, fun P hP ↦ ?_⟩
      · rcases List.mem_cons.mp hP with rfl | hPq
        · exact Set.subset_union_left
        · exact (hqU P hPq).trans (Set.union_subset hsubU Set.subset_union_right)
      · rcases List.mem_cons.mp hP with rfl | hPq
        · exact Set.inter_subset_left
        · refine (Set.subset_inter ?_ Set.inter_subset_right).trans (hqI P hPq)
          intro f ⟨hfA, hf2⟩
          rw [hA'eq]
          refine Set.mem_insert_of_mem _ ⟨hfA, fun hfe ↦ heD.2 (hfe ▸ hf2)⟩
  exact aux (O₁.1 \ O₂.1).ncard O₁ rfl

/-- Explicit left endpoint `edgeLeft` realizing a separation `e ∈ 𝒩` as a tree edge. -/
def TreeNode.edgeLeft [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {e : Set V × Set V} (he : e ∈ 𝒩) : TreeNode 𝒩 := by
  let S : Set (Set V × Set V) :=
    insert e {f ∈ 𝒩 | f ≠ e ∧ f ≠ e.swap ∧ (HLe f e ∨ HLe f e.swap)}
  have hne : e ≠ e.swap := (h𝒩.tight e he).hNe_swap
  have hsub : S ⊆ 𝒩 := fun f hf ↦ by
    rcases Set.mem_insert_iff.mp hf with rfl | h
    · exact he
    · exact h.1
  have htot : ∀ f ∈ 𝒩, f ∈ S ↔ f.swap ∉ S := by
    intro f hf𝒩
    by_cases hfe : f = e
    · subst hfe
      constructor
      · intro _; rintro (h | ⟨_, _, h, _⟩)
        · exact hne h.symm
        · exact h rfl
      · intro _; exact Set.mem_insert _ _
    · by_cases hfes : f = e.swap
      · subst hfes
        constructor
        · rintro (h | ⟨_, _, h, _⟩)
          · exact (hne h.symm).elim
          · exact (h rfl).elim
        · intro h; exact (h (by simp [S])).elim
      · have hfsne : f.swap ≠ e := fun h ↦ hfes (by rw [← h, Prod.swap_swap])
        have hfsnes : f.swap ≠ e.swap := fun h ↦ hfe (by
          have := congrArg Prod.swap h; simpa using this)
        have hmem_f : f ∈ S ↔ HLe f e ∨ HLe f e.swap := by
          constructor
          · rintro (rfl | ⟨_, _, _, h⟩)
            · exact (hfe rfl).elim
            · exact h
          · intro h; exact Set.mem_insert_of_mem _ ⟨hf𝒩, hfe, hfes, h⟩
        have hmem_fs : f.swap ∈ S ↔ HLe f.swap e ∨ HLe f.swap e.swap := by
          constructor
          · rintro (h | ⟨_, _, _, h⟩)
            · exact (hfsne h).elim
            · exact h
          · intro h; exact Set.mem_insert_of_mem _ ⟨h𝒩.symm f hf𝒩, hfsne, hfsnes, h⟩
        rw [hmem_f, hmem_fs]
        constructor
        · rintro (h1 | h1) (h2 | h2)
          · have h2' : HLe e.swap f := by simpa using h2.swap
            exact (h𝒩.tight e.swap (h𝒩.symm e he)).hNot_le_swap (by simpa using h2'.trans h1)
          · exact hfe (HLe.antisymm h1 (by simpa using h2.swap))
          · exact hfes (HLe.antisymm h1 (by simpa using h2.swap))
          · exact (h𝒩.tight e he).hNot_le_swap ((by simpa using h2.swap : HLe e f).trans h1)
        · intro hnot
          rcases h𝒩.nested f hf𝒩 e he with h | h | h | h
          · exact .inl h
          · exact .inr h
          · exact (hnot (.inl h)).elim
          · exact (hnot (.inr h)).elim
  have hdown : ∀ f₁ ∈ 𝒩, ∀ f₂ ∈ S, HLe f₁ f₂ → f₁ ∈ S := by
    intro f₁ hf₁ f₂ hf₂ hle
    by_cases hf1e : f₁ = e
    · exact Set.mem_insert_iff.mpr (.inl hf1e)
    · have hf1es : f₁ ≠ e.swap := by
        intro hf1eq
        rw [hf1eq] at hle
        rcases Set.mem_insert_iff.mp hf₂ with hf2eq | ⟨_, _, hf₂nes, hle2 | hle2⟩
        · rw [hf2eq] at hle
          exact (h𝒩.tight e.swap (h𝒩.symm e he)).hNot_le_swap (by simpa using hle)
        · exact (h𝒩.tight e.swap (h𝒩.symm e he)).hNot_le_swap (by simpa using hle.trans hle2)
        · exact hf₂nes (HLe.antisymm hle2 hle)
      refine Set.mem_insert_of_mem _ ⟨hf₁, hf1e, hf1es, ?_⟩
      rcases Set.mem_insert_iff.mp hf₂ with hf2eq | ⟨_, _, _, hle2 | hle2⟩
      · exact .inl (hf2eq ▸ hle)
      · exact .inl (hle.trans hle2)
      · exact .inr (hle.trans hle2)
  have hfin : ∀ v : V, {f ∈ S | v ∈ f.1 \ f.2}.Finite := by
    obtain ⟨s, hs1, hs2⟩ := (h𝒩.tight e he).inter_nonempty hconn
    refine finite_bad_forall_of_exists hconn h𝒩 hsub (v₀ := s) ?_
    have hemp : {f ∈ S | s ∈ f.1 \ f.2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun f ⟨hfS, hs⟩ ↦ by
        rcases Set.mem_insert_iff.mp hfS with rfl | ⟨_, _, _, hle | hle⟩
        · exact hs.2 hs2
        · exact hs.2 (hle.2 hs2)
        · exact hs.2 (hle.2 hs1)
    rw [hemp]; exact Set.finite_empty
  exact ⟨S, hsub, htot, hdown, hfin⟩

/-- Explicit right endpoint `edgeRight` realizing `e ∈ 𝒩`. -/
def TreeNode.edgeRight [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {e : Set V × Set V} (he : e ∈ 𝒩) : TreeNode 𝒩 :=
  TreeNode.edgeLeft hconn h𝒩 (h𝒩.symm e he)

lemma TreeNode.mem_edgeLeft_self [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {e : Set V × Set V} (he : e ∈ 𝒩) : e ∈ (TreeNode.edgeLeft hconn h𝒩 he).1 :=
  Set.mem_insert e _

lemma TreeNode.edgeLeft_sdiff_edgeRight [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {e : Set V × Set V} (he : e ∈ 𝒩) :
    (TreeNode.edgeLeft hconn h𝒩 he).1 \ (TreeNode.edgeRight hconn h𝒩 he).1 = {e} := by
  have hne : e ≠ e.swap := (h𝒩.tight e he).hNe_swap
  ext f
  simp only [TreeNode.edgeRight, TreeNode.edgeLeft, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.swap_swap]
  constructor
  · rintro ⟨rfl | ⟨hf𝒩, hfe, hfes, hle⟩, hnot⟩
    · rfl
    · exact (hnot (.inr ⟨hf𝒩, hfes, hfe, hle.symm⟩)).elim
  · rintro rfl
    exact ⟨.inl rfl, fun h ↦ h.elim hne (fun ⟨_, _, hne', _⟩ ↦ hne' rfl)⟩

lemma TreeNode.inter_subset_bag_edgeLeft [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {e : Set V × Set V} (he : e ∈ 𝒩) :
    e.1 ∩ e.2 ⊆ treeBag 𝒩 (TreeNode.edgeLeft hconn h𝒩 he) := by
  intro s ⟨hs1, hs2⟩
  rw [mem_treeBag_iff]
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl | ⟨_, _, _, hle | hle⟩
  · exact hs2
  · exact hle.2 hs2
  · exact hle.2 hs1

/-- **Uniqueness of edge realization**: every oriented edge `(O₁, O₂)` with `O₁ \ O₂ = {e}`
coincides with `(edgeLeft e, edgeRight e)`. -/
theorem TreeNode.eq_edgeLeft_edgeRight_of_sdiff [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {O₁ O₂ : TreeNode 𝒩} {e : Set V × Set V} (he : e ∈ 𝒩) (hdiff : O₁.1 \ O₂.1 = {e}) :
    O₁ = TreeNode.edgeLeft hconn h𝒩 he ∧ O₂ = TreeNode.edgeRight hconn h𝒩 he := by
  have he1 : e ∈ O₁.1 \ O₂.1 := hdiff.symm ▸ Set.mem_singleton e
  have hes2 : e.swap ∈ O₂.1 := O₂.swap_mem_of_notMem he he1.2
  have hdiff2 : O₂.1 \ O₁.1 = {e.swap} := treeGraph_adj_sdiff_swap he hdiff
  have hsub_left : (TreeNode.edgeLeft hconn h𝒩 he).1 ⊆ O₁.1 := by
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨hf𝒩, _, hfes, hle | hle⟩
    · exact he1.1
    · exact O₁.mem_of_sepLe hf𝒩 he1.1 hle
    · have hf2 : f ∈ O₂.1 := O₂.mem_of_sepLe hf𝒩 hes2 hle
      by_contra hf1
      have : f ∈ O₂.1 \ O₁.1 := ⟨hf2, hf1⟩
      rw [hdiff2, Set.mem_singleton_iff] at this
      exact hfes this
  have hEq1 : O₁ = TreeNode.edgeLeft hconn h𝒩 he := by
    refine TreeNode.ext (Set.Subset.antisymm (fun f hf1 ↦ ?_) hsub_left)
    have hf𝒩 := O₁.subset hf1
    by_contra hfL
    have hfsL : f.swap ∈ (TreeNode.edgeLeft hconn h𝒩 he).1 :=
      (TreeNode.edgeLeft hconn h𝒩 he).swap_mem_of_notMem hf𝒩 hfL
    exact O₁.swap_notMem_of_mem hf1 (hsub_left hfsL)
  have hEq2 : O₂ = TreeNode.edgeRight hconn h𝒩 he := by
    have hsub_right : (TreeNode.edgeRight hconn h𝒩 he).1 ⊆ O₂.1 := by
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | ⟨hf𝒩, _, hfe, hle | hle⟩
      · exact hes2
      · exact O₂.mem_of_sepLe hf𝒩 hes2 hle
      · have hle' : HLe f e := by simpa using hle
        have hf1 : f ∈ O₁.1 := O₁.mem_of_sepLe hf𝒩 he1.1 hle'
        by_contra hf2
        have : f ∈ O₁.1 \ O₂.1 := ⟨hf1, hf2⟩
        rw [hdiff, Set.mem_singleton_iff] at this
        exact hfe (by simpa using this)
    refine TreeNode.ext (Set.Subset.antisymm (fun f hf2 ↦ ?_) hsub_right)
    have hf𝒩 := O₂.subset hf2
    by_contra hfR
    have hfsR : f.swap ∈ (TreeNode.edgeRight hconn h𝒩 he).1 :=
      (TreeNode.edgeRight hconn h𝒩 he).swap_mem_of_notMem hf𝒩 hfR
    exact O₂.swap_notMem_of_mem hf2 (hsub_right hfsR)
  exact ⟨hEq1, hEq2⟩

/-- Walk invariance on `treeGraph 𝒩 - {s(O₁, O₂)}`: deleting the edge flipping `e` preserves
membership of `e`. -/
lemma mem_iff_of_reachable_deleteEdges [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {O₁ O₂ A B : TreeNode 𝒩} {e : Set V × Set V} (he : e ∈ 𝒩) (hdiff : O₁.1 \ O₂.1 = {e})
    (hreach : ((treeGraph 𝒩).deleteEdges {s(O₁, O₂)}).Reachable A B) :
    e ∈ A.1 ↔ e ∈ B.1 := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact Iff.rfl
  | @cons P Q R hadj _ ih =>
    have hPQ_del := SimpleGraph.deleteEdges_adj.mp hadj
    have hPQ : (treeGraph 𝒩).Adj P Q := hPQ_del.1
    have hne : s(P, Q) ≠ s(O₁, O₂) := Set.notMem_singleton_iff.mp hPQ_del.2
    obtain ⟨f, hf, hPQdiff⟩ := hPQ
    have hfe : f ≠ e := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := TreeNode.eq_edgeLeft_edgeRight_of_sdiff hconn h𝒩 he hdiff
      obtain ⟨rfl, rfl⟩ := TreeNode.eq_edgeLeft_edgeRight_of_sdiff hconn h𝒩 he hPQdiff
      exact hne rfl
    have hfes : f ≠ e.swap := by
      rintro rfl
      have hPQsw : Q.1 \ P.1 = {e} := by
        simpa using treeGraph_adj_sdiff_swap hf hPQdiff
      obtain ⟨rfl, rfl⟩ := TreeNode.eq_edgeLeft_edgeRight_of_sdiff hconn h𝒩 he hdiff
      obtain ⟨rfl, rfl⟩ := TreeNode.eq_edgeLeft_edgeRight_of_sdiff hconn h𝒩 he hPQsw
      exact hne Sym2.eq_swap
    have hstep : e ∈ P.1 ↔ e ∈ Q.1 := by
      constructor
      · intro heP
        by_contra heQ
        have : e ∈ P.1 \ Q.1 := ⟨heP, heQ⟩
        rw [hPQdiff, Set.mem_singleton_iff] at this
        exact hfe this.symm
      · intro heQ
        by_contra heP
        have hsw : e ∈ Q.1 \ P.1 := ⟨heQ, heP⟩
        rw [treeGraph_adj_sdiff_swap hf hPQdiff, Set.mem_singleton_iff] at hsw
        exact hfes (by have := congrArg Prod.swap hsw; simpa using this.symm)
    exact hstep.trans ih

/-- Every vertex `v : V` belongs to some bag of `treeGraph 𝒩`. -/
lemma exists_treeNode_mem_bag [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (v : V) :
    ∃ O : TreeNode 𝒩, v ∈ treeBag 𝒩 O := by
  by_cases hmem : ∃ e ∈ 𝒩, v ∈ e.1 ∩ e.2
  · obtain ⟨e, he, hv⟩ := hmem
    exact ⟨TreeNode.edgeLeft hconn h𝒩 he, TreeNode.inter_subset_bag_edgeLeft hconn h𝒩 he hv⟩
  · push Not at hmem
    let S : Set (Set V × Set V) := {e ∈ 𝒩 | v ∈ e.2 \ e.1}
    have hsub : S ⊆ 𝒩 := fun _ h ↦ h.1
    have htot : ∀ e ∈ 𝒩, e ∈ S ↔ e.swap ∉ S := by
      intro e he
      have hv_not : v ∉ e.1 ∩ e.2 := hmem e he
      simp only [S, Set.mem_ofPred_eq, he, h𝒩.symm e he, true_and, Prod.fst_swap, Prod.snd_swap]
      rcases (h𝒩.tight e he).1.hMem_lr v with h1 | h2
      · have h2 : v ∉ e.2 := fun h ↦ hv_not ⟨h1, h⟩
        simp [h1, h2]
      · have h1 : v ∉ e.1 := fun h ↦ hv_not ⟨h, h2⟩
        simp [h1, h2]
    have hdown : ∀ e₁ ∈ 𝒩, ∀ e₂ ∈ S, HLe e₁ e₂ → e₁ ∈ S := by
      intro e₁ he₁ e₂ ⟨_, hv2, _⟩ hle
      have hv12 : v ∈ e₁.2 := hle.2 hv2
      exact ⟨he₁, hv12, fun hv11 ↦ hmem e₁ he₁ ⟨hv11, hv12⟩⟩
    have hfin : ∀ w : V, {e ∈ S | w ∈ e.1 \ e.2}.Finite := by
      refine finite_bad_forall_of_exists hconn h𝒩 hsub (v₀ := v) ?_
      have hemp : {e ∈ S | v ∈ e.1 \ e.2} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun e ⟨⟨_, hv2, _⟩, _, hv2'⟩ ↦ hv2' hv2
      rw [hemp]; exact Set.finite_empty
    let O : TreeNode 𝒩 := ⟨S, hsub, htot, hdown, hfin⟩
    exact ⟨O, mem_treeBag_iff.mpr fun _ he ↦ he.2.1⟩

/-- `treeGraph 𝒩` is a tree. -/
theorem isTree_treeGraph [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) :
    (treeGraph 𝒩).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun O₁ O₂ ↦ ⟨(O₁.exists_walk_between hconn h𝒩 O₂).choose⟩, ?_⟩, ?_⟩
  · obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨O₀, _⟩ := exists_treeNode_mem_bag hconn h𝒩 v₀
    exact ⟨O₀⟩
  · intro O₀ c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ O₁ _ hadj q =>
      obtain ⟨e, he, hdiff⟩ := hadj
      have hnot : s(O₀, O₁) ∉ q.edges := (List.nodup_cons.mp hc.edges_nodup).1
      have hreach : ((treeGraph 𝒩).deleteEdges {s(O₀, O₁)}).Reachable O₁ O₀ :=
        reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hnot⟩
      have hiff := mem_iff_of_reachable_deleteEdges hconn h𝒩 he hdiff hreach
      have he0 : e ∈ O₀.1 \ O₁.1 := hdiff.symm ▸ Set.mem_singleton e
      exact he0.2 (hiff.mpr he0.1)

/-- Characterization of `treeSide` in `treeGraph 𝒩`: the `O₁`-side of an edge flipping `e`
consists precisely of the orientations containing `e`. -/
theorem treeSide_treeGraph [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {O₁ O₂ : TreeNode 𝒩} {e : Set V × Set V} (he : e ∈ 𝒩) (hdiff : O₁.1 \ O₂.1 = {e}) :
    treeSide (treeGraph 𝒩) O₁ O₂ = {P : TreeNode 𝒩 | e ∈ P.1} := by
  have he1 : e ∈ O₁.1 \ O₂.1 := hdiff.symm ▸ Set.mem_singleton e
  ext P
  simp only [mem_treeSide_iff, Set.mem_ofPred_eq]
  constructor
  · intro hreach
    exact (mem_iff_of_reachable_deleteEdges hconn h𝒩 he hdiff hreach).mp he1.1
  · intro heP
    obtain ⟨p, _, hpI⟩ := O₁.exists_walk_between hconn h𝒩 P
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p, fun hmem ↦ ?_⟩
    have hO₂supp : O₂ ∈ p.support := Walk.snd_mem_support_of_mem_edges p hmem
    exact he1.2 (hpI O₂ hO₂supp ⟨he1.1, heP⟩)

/-- `(treeGraph 𝒩, treeBag 𝒩)` is a tree decomposition of `G`. -/
theorem isTreeDecomposition_treeGraph [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) :
    G.IsTreeDecomposition (treeGraph 𝒩) (treeBag 𝒩) := by
  refine ⟨isTree_treeGraph hconn h𝒩, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_treeNode_mem_bag hconn h𝒩 v
  · intro u v hadj
    by_cases hboth : ∃ e ∈ 𝒩, u ∈ e.1 ∩ e.2 ∧ v ∈ e.1 ∩ e.2
    · obtain ⟨e, he, hu, hv⟩ := hboth
      exact ⟨TreeNode.edgeLeft hconn h𝒩 he,
        TreeNode.inter_subset_bag_edgeLeft hconn h𝒩 he hu,
        TreeNode.inter_subset_bag_edgeLeft hconn h𝒩 he hv⟩
    · push Not at hboth
      let S : Set (Set V × Set V) := {e ∈ 𝒩 | u ∈ e.2 ∧ v ∈ e.2}
      have hsub : S ⊆ 𝒩 := fun _ h ↦ h.1
      have htot : ∀ e ∈ 𝒩, e ∈ S ↔ e.swap ∉ S := by
        intro e he
        have hsep := (h𝒩.tight e he).1
        simp only [S, Set.mem_ofPred_eq, he, h𝒩.symm e he, true_and, Prod.snd_swap]
        constructor
        · rintro ⟨hu2, hv2⟩ ⟨hu1, hv1⟩
          exact hboth e he ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        · intro hnot
          by_contra hnot2
          have hu1_or_v1 : u ∉ e.2 ∨ v ∉ e.2 := not_and_or.mp hnot2
          rcases hu1_or_v1 with hu2' | hv2'
          · have hu1 : u ∈ e.1 := (hsep.hMem_lr u).resolve_right hu2'
            have hv1 : v ∈ e.1 := by
              by_contra hv1'
              have hv2 : v ∈ e.2 := (hsep.hMem_lr v).resolve_left hv1'
              exact hsep.2 ⟨hu1, hu2'⟩ ⟨hv2, hv1'⟩ hadj
            exact hnot ⟨hu1, hv1⟩
          · have hv1 : v ∈ e.1 := (hsep.hMem_lr v).resolve_right hv2'
            have hu1 : u ∈ e.1 := by
              by_contra hu1'
              have hu2 : u ∈ e.2 := (hsep.hMem_lr u).resolve_left hu1'
              exact hsep.2 ⟨hv1, hv2'⟩ ⟨hu2, hu1'⟩ hadj.symm
            exact hnot ⟨hu1, hv1⟩
      have hdown : ∀ e₁ ∈ 𝒩, ∀ e₂ ∈ S, HLe e₁ e₂ → e₁ ∈ S :=
        fun e₁ he₁ _ ⟨_, hu2, hv2⟩ hle ↦ ⟨he₁, hle.2 hu2, hle.2 hv2⟩
      have hfin : ∀ w : V, {e ∈ S | w ∈ e.1 \ e.2}.Finite := by
        refine finite_bad_forall_of_exists hconn h𝒩 hsub (v₀ := u) ?_
        have hemp : {e ∈ S | u ∈ e.1 \ e.2} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun e ⟨⟨_, hu2, _⟩, _, hu2'⟩ ↦ hu2' hu2
        rw [hemp]; exact Set.finite_empty
      let O : TreeNode 𝒩 := ⟨S, hsub, htot, hdown, hfin⟩
      exact ⟨O, mem_treeBag_iff.mpr fun _ he ↦ he.2.1, mem_treeBag_iff.mpr fun _ he ↦ he.2.2⟩
  · intro v ⟨O₁, hv1⟩ ⟨O₂, hv2⟩
    obtain ⟨p, hpU, _⟩ := O₁.exists_walk_between hconn h𝒩 O₂
    refine ⟨p.induce {P | v ∈ treeBag 𝒩 P} fun P hP ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, mem_treeBag_iff]
    intro e heP
    rcases hpU P hP heP with he1 | he2
    · exact mem_treeBag_iff.mp hv1 e he1
    · exact mem_treeBag_iff.mp hv2 e he2

/-- The edge separation of an oriented edge `(O₁, O₂)` with `O₁ \ O₂ = {e}` is
`e.swap = (e.2, e.1)`. -/
theorem edgeSep_treeGraph_eq_swap [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    {O₁ O₂ : TreeNode 𝒩} {e : Set V × Set V} (he : e ∈ 𝒩) (hdiff : O₁.1 \ O₂.1 = {e}) :
    edgeSep (treeGraph 𝒩) (treeBag 𝒩) O₁ O₂ = e.swap := by
  have hside1 : treeSide (treeGraph 𝒩) O₁ O₂ = {P | e ∈ P.1} :=
    treeSide_treeGraph hconn h𝒩 he hdiff
  have hdiff2 : O₂.1 \ O₁.1 = {e.swap} := treeGraph_adj_sdiff_swap he hdiff
  have hside2 : treeSide (treeGraph 𝒩) O₂ O₁ = {P | e.swap ∈ P.1} :=
    treeSide_treeGraph hconn h𝒩 (h𝒩.symm e he) hdiff2
  have hpart : ∀ {A B : TreeNode 𝒩} {f : Set V × Set V} (hf : f ∈ 𝒩),
      A.1 \ B.1 = {f} → (⋃ P ∈ {P : TreeNode 𝒩 | f ∈ P.1}, treeBag 𝒩 P) = f.2 := by
    intro A B f hf hAB
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨P, hfP, hvP⟩
      exact mem_treeBag_iff.mp hvP f hfP
    · intro hvf2
      by_cases hvf1 : v ∈ f.1
      · obtain ⟨rfl, _⟩ := TreeNode.eq_edgeLeft_edgeRight_of_sdiff hconn h𝒩 hf hAB
        exact ⟨TreeNode.edgeLeft hconn h𝒩 hf, TreeNode.mem_edgeLeft_self hconn h𝒩 hf,
          TreeNode.inter_subset_bag_edgeLeft hconn h𝒩 hf ⟨hvf1, hvf2⟩⟩
      · obtain ⟨P, hvP⟩ := exists_treeNode_mem_bag hconn h𝒩 v
        refine ⟨P, ?_, hvP⟩
        by_contra hfP
        have hfsP : f.swap ∈ P.1 := P.swap_mem_of_notMem hf hfP
        exact hvf1 (mem_treeBag_iff.mp hvP f.swap hfsP)
  refine Prod.ext ?_ ?_
  · simp only [edgeSep_fst, hside1, Prod.fst_swap]
    exact hpart he hdiff
  · simp only [edgeSep_snd, hside2, Prod.snd_swap]
    exact hpart (h𝒩.symm e he) hdiff2

theorem hasTightEdgeSeparations_treeGraph [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) :
    G.HasTightEdgeSeparations (treeGraph 𝒩) (treeBag 𝒩) := by
  rintro O₁ O₂ ⟨e, he, hdiff⟩
  rw [edgeSep_treeGraph_eq_swap hconn h𝒩 he hdiff]
  exact (h𝒩.tight e he).symm

theorem hasDistinctEdgeSeparations_treeGraph [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) :
    HasDistinctEdgeSeparations (treeGraph 𝒩) (treeBag 𝒩) := by
  rintro O₁ O₂ O₁' O₂' ⟨e, he, hdiff⟩ ⟨e', he', hdiff'⟩ heq
  rw [edgeSep_treeGraph_eq_swap hconn h𝒩 he hdiff,
    edgeSep_treeGraph_eq_swap hconn h𝒩 he' hdiff'] at heq
  have hee' : e = e' := by have := congrArg Prod.swap heq; simpa using this
  subst hee'
  obtain ⟨rfl, rfl⟩ := TreeNode.eq_edgeLeft_edgeRight_of_sdiff hconn h𝒩 he hdiff
  obtain ⟨rfl, rfl⟩ := TreeNode.eq_edgeLeft_edgeRight_of_sdiff hconn h𝒩 he hdiff'
  exact ⟨rfl, rfl⟩

/-- Every vertex belongs to only finitely many bags of `treeGraph 𝒩`. -/
theorem finite_bagFiber_treeGraph [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (v : V) :
    {O : TreeNode 𝒩 | v ∈ treeBag 𝒩 O}.Finite := by
  obtain ⟨O₀, hv₀⟩ := exists_treeNode_mem_bag hconn h𝒩 v
  let F : Set (Set V × Set V) := {e ∈ 𝒩 | v ∈ e.1 ∩ e.2}
  have hFfin : F.Finite := (finite_tight_separations_mem (G := G) hconn k v).subset fun e he ↦
    ⟨h𝒩.tight e he.1, h𝒩.fin e he.1, h𝒩.order_le e he.1, he.2⟩
  let φ : TreeNode 𝒩 → Set (Set V × Set V) := fun O ↦ O₀.1 \ O.1
  have hmaps : ∀ O ∈ {O : TreeNode 𝒩 | v ∈ treeBag 𝒩 O}, φ O ∈ F.powerset := by
    intro O hvO e ⟨he0, heO⟩
    have he𝒩 := O₀.subset he0
    have hv2 : v ∈ e.2 := mem_treeBag_iff.mp hv₀ e he0
    have hv1 : v ∈ e.1 := mem_treeBag_iff.mp hvO e.swap (O.swap_mem_of_notMem he𝒩 heO)
    exact ⟨he𝒩, hv1, hv2⟩
  have hinj : Set.InjOn φ {O : TreeNode 𝒩 | v ∈ treeBag 𝒩 O} := by
    intro O₁ _ O₂ _ heq
    refine TreeNode.ext (Set.ext fun e ↦ ?_)
    by_cases he𝒩 : e ∈ 𝒩
    · by_cases he0 : e ∈ O₀.1
      · constructor <;> intro h
        · by_contra h2
          have : e ∈ φ O₂ := ⟨he0, h2⟩
          rw [← heq] at this; exact this.2 h
        · by_contra h1
          have : e ∈ φ O₁ := ⟨he0, h1⟩
          rw [heq] at this; exact this.2 h
      · have hes0 : e.swap ∈ O₀.1 := O₀.swap_mem_of_notMem he𝒩 he0
        have he1iff : e ∈ O₁.1 ↔ e.swap ∉ O₁.1 := O₁.mem_iff_swap_notMem he𝒩
        have he2iff : e ∈ O₂.1 ↔ e.swap ∉ O₂.1 := O₂.mem_iff_swap_notMem he𝒩
        rw [he1iff, he2iff]
        constructor <;> intro h h'
        · have : e.swap ∈ φ O₁ := ⟨hes0, h⟩
          rw [heq] at this; exact this.2 h'
        · have : e.swap ∈ φ O₂ := ⟨hes0, h⟩
          rw [← heq] at this; exact this.2 h'
    · exact ⟨fun h ↦ (he𝒩 (O₁.subset h)).elim, fun h ↦ (he𝒩 (O₂.subset h)).elim⟩
  exact (hFfin.powerset.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj

@[simp] lemma sepMap_symm_self (g : G ≃g G) (p : Set V × Set V) :
    hMap g.symm (hMap g p) = p := by
  rw [← sepMap_mul]
  exact (congrArg (fun h ↦ hMap h p) (inv_mul_cancel g)).trans (sepMap_one p)

@[simp] lemma sepMap_self_symm (g : G ≃g G) (p : Set V × Set V) :
    hMap g (hMap g.symm p) = p := by
  rw [← sepMap_mul]
  exact (congrArg (fun h ↦ hMap h p) (mul_inv_cancel g)).trans (sepMap_one p)

/-- Automorphism action on `TreeNode 𝒩` for an `Aut(G)`-invariant family `𝒩`. -/
def TreeNode.smul {𝒩 : Set (Set V × Set V)} (hinv : G.IsAutInvariant 𝒩)
    (g : G ≃g G) (O : TreeNode 𝒩) : TreeNode 𝒩 := by
  refine ⟨hMap g '' O.1, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩; exact hinv g (O.subset he)
  · intro f hf𝒩
    have hfinv : hMap g.symm f ∈ 𝒩 := hinv g.symm hf𝒩
    have hmem : ∀ p : Set V × Set V, p ∈ hMap g '' O.1 ↔ hMap g.symm p ∈ O.1 := fun p ↦ by
      constructor
      · rintro ⟨e, he, rfl⟩; rwa [sepMap_symm_self]
      · intro hp; exact ⟨hMap g.symm p, hp, sepMap_self_symm g p⟩
    rw [hmem f, hmem f.swap, hMap_swap]
    exact O.mem_iff_swap_notMem hfinv
  · intro f₁ hf₁ f₂ ⟨e₂, he₂, hf₂eq⟩ hle
    have hle' : HLe (hMap g.symm f₁) e₂ := by
      have := (sepMap_sepLe_iff g.symm).mpr hle
      rwa [← hf₂eq, sepMap_symm_self] at this
    exact ⟨hMap g.symm f₁, O.mem_of_sepLe (hinv g.symm hf₁) he₂ hle', sepMap_self_symm g f₁⟩
  · intro v
    refine ((O.finite_bad (g.symm v)).image (hMap g)).subset ?_
    rintro _ ⟨⟨e, heO, rfl⟩, ⟨⟨x, hx1, hxv⟩, hv2⟩⟩
    refine ⟨e, ⟨heO, ?_, ?_⟩, rfl⟩
    · have : g.symm v = x := by rw [← hxv, g.symm_apply_apply]
      rwa [this]
    · intro h2; exact hv2 ⟨g.symm v, h2, g.apply_symm_apply v⟩

lemma TreeNode.smul_one {𝒩 : Set (Set V × Set V)} (hinv : G.IsAutInvariant 𝒩)
    (O : TreeNode 𝒩) : O.smul hinv 1 = O := by
  apply TreeNode.ext
  change hMap (1 : G ≃g G) '' O.1 = O.1
  simp [sepMap_one]

lemma TreeNode.smul_mul {𝒩 : Set (Set V × Set V)} (hinv : G.IsAutInvariant 𝒩)
    (g h : G ≃g G) (O : TreeNode 𝒩) : O.smul hinv (g * h) = (O.smul hinv h).smul hinv g := by
  apply TreeNode.ext
  change hMap (g * h) '' O.1 = hMap g '' (hMap h '' O.1)
  rw [Set.image_image]; congr 1; funext p; exact sepMap_mul g h p

lemma treeBag_smul {𝒩 : Set (Set V × Set V)} (hinv : G.IsAutInvariant 𝒩)
    (g : G ≃g G) (O : TreeNode 𝒩) :
    treeBag 𝒩 (O.smul hinv g) = (g • ·) '' treeBag 𝒩 O := by
  ext v
  simp only [mem_treeBag_iff, Set.mem_image]
  constructor
  · intro hv
    refine ⟨g.symm v, fun e heO ↦ ?_, g.apply_symm_apply v⟩
    have hv' : v ∈ (hMap g e).2 := hv (hMap g e) ⟨e, heO, rfl⟩
    obtain ⟨x, hx2, hxv⟩ := hv'
    have : g.symm v = x := by rw [← hxv, g.symm_apply_apply]
    rwa [this]
  · rintro ⟨x, hx, rfl⟩ _ ⟨e, heO, rfl⟩
    exact ⟨x, hx e heO, rfl⟩

lemma treeGraph_adj_smul {𝒩 : Set (Set V × Set V)} (hinv : G.IsAutInvariant 𝒩)
    (g : G ≃g G) (O₁ O₂ : TreeNode 𝒩) :
    (treeGraph 𝒩).Adj (O₁.smul hinv g) (O₂.smul hinv g) ↔ (treeGraph 𝒩).Adj O₁ O₂ := by
  have hinj : Function.Injective (hMap g) := fun p q h ↦ by
    have := congrArg (hMap g.symm) h
    simpa [sepMap_symm_self] using this
  have hsdiff : (O₁.smul hinv g).1 \ (O₂.smul hinv g).1 = hMap g '' (O₁.1 \ O₂.1) :=
    (Set.image_sdiff hinj _ _).symm
  constructor
  · rintro ⟨f, hf, hdiff⟩
    refine ⟨hMap g.symm f, hinv g.symm hf, ?_⟩
    rw [hsdiff] at hdiff
    have h1 := congrArg (hMap g.symm '' ·) hdiff
    rw [Set.image_image, Set.image_singleton] at h1
    simpa [sepMap_symm_self] using h1
  · rintro ⟨e, he, hdiff⟩
    refine ⟨hMap g e, hinv g he, ?_⟩
    rw [hsdiff, hdiff, Set.image_singleton]

/-- `Aut(G)`-canonicity of `(treeGraph 𝒩, treeBag 𝒩)` when `𝒩` is `Aut(G)`-invariant. -/
theorem isCanonicalTreeDecomposition_treeGraph [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (hinv : G.IsAutInvariant 𝒩) :
    G.IsCanonicalTreeDecomposition (treeGraph 𝒩) (treeBag 𝒩) := by
  let act : MulAction (G ≃g G) (TreeNode 𝒩) :=
    { smul := fun g O ↦ O.smul hinv g
      one_smul := TreeNode.smul_one hinv
      mul_smul := TreeNode.smul_mul hinv }
  refine ⟨isTreeDecomposition_treeGraph hconn h𝒩, act,
    ⟨fun g {O₁ O₂} ↦ treeGraph_adj_smul hinv g O₁ O₂⟩,
    fun g O ↦ treeBag_smul hinv g O⟩

/-- Restriction of a `TreeNode` along an inclusion `𝒩₁ ⊆ 𝒩₂` where `𝒩₁` is symmetric. -/
def TreeNode.restrict {𝒩₁ 𝒩₂ : Set (Set V × Set V)} (hsub : 𝒩₁ ⊆ 𝒩₂)
    (hsym1 : ∀ p ∈ 𝒩₁, p.swap ∈ 𝒩₁) (O : TreeNode 𝒩₂) : TreeNode 𝒩₁ :=
  ⟨O.1 ∩ 𝒩₁, Set.inter_subset_right,
    fun e he ↦ by
      have hiff := O.mem_iff_swap_notMem (hsub he)
      constructor
      · intro ⟨heO, _⟩ ⟨hesO, _⟩; exact hiff.mp heO hesO
      · intro hnot
        exact ⟨hiff.mpr fun hesO ↦ hnot ⟨hesO, hsym1 e he⟩, he⟩,
    fun e₁ he₁ e₂ ⟨he₂O, _⟩ hle ↦ ⟨O.mem_of_sepLe (hsub he₁) he₂O hle, he₁⟩,
    fun v ↦ (O.finite_bad v).subset fun e ⟨⟨heO, _⟩, hv⟩ ↦ ⟨heO, hv⟩⟩

lemma treeBag_subset_restrict {𝒩₁ 𝒩₂ : Set (Set V × Set V)} (hsub : 𝒩₁ ⊆ 𝒩₂)
    (hsym1 : ∀ p ∈ 𝒩₁, p.swap ∈ 𝒩₁) (O : TreeNode 𝒩₂) :
    treeBag 𝒩₂ O ⊆ treeBag 𝒩₁ (O.restrict hsub hsym1) := by
  intro v hv
  rw [mem_treeBag_iff] at hv ⊢
  intro e ⟨heO, _⟩; exact hv e heO

lemma TreeNode.restrict_smul {𝒩₁ 𝒩₂ : Set (Set V × Set V)} (hsub : 𝒩₁ ⊆ 𝒩₂)
    (hsym1 : ∀ p ∈ 𝒩₁, p.swap ∈ 𝒩₁) (hinv1 : G.IsAutInvariant 𝒩₁)
    (hinv2 : G.IsAutInvariant 𝒩₂) (g : G ≃g G) (O : TreeNode 𝒩₂) :
    (O.smul hinv2 g).restrict hsub hsym1 = (O.restrict hsub hsym1).smul hinv1 g := by
  apply TreeNode.ext
  change (hMap g '' O.1) ∩ 𝒩₁ = hMap g '' (O.1 ∩ 𝒩₁)
  ext p
  simp only [Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨e, heO, rfl⟩, hge⟩
    have he1 : e ∈ 𝒩₁ := by
      have h := hinv1 g.symm hge
      rwa [sepMap_symm_self] at h
    exact ⟨e, ⟨heO, he1⟩, rfl⟩
  · rintro ⟨e, ⟨heO, he1⟩, rfl⟩
    exact ⟨⟨e, heO, rfl⟩, hinv1 g he1⟩

/-- If `G` is connected, locally finite, and quasi-transitive, and `𝒩` is an `Aut(G)`-invariant
nested tight system all of whose bags are finite, then `G` has a canonical bounded-width tree
decomposition. -/
theorem hasCanonicalBoundedTreeDecomposition_of_forall_finite_bag [G.LocallyFinite]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) {k : ℕ} {𝒩 : Set (Set V × Set V)}
    (h𝒩 : G.IsNestedTightFamily k 𝒩) (hinv : G.IsAutInvariant 𝒩)
    (hfin_bag : ∀ O : TreeNode 𝒩, (treeBag 𝒩 O).Finite) :
    G.HasCanonicalBoundedTreeDecomposition := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let rep : MulAction.orbitRel.Quotient (G ≃g G) V → V := fun o ↦ o.exists_rep.choose
  have hrep (o : MulAction.orbitRel.Quotient (G ≃g G) V) :
      Quotient.mk (MulAction.orbitRel (G ≃g G) V) (rep o) = o := o.exists_rep.choose_spec
  let F₀ : Set V := Set.range rep
  have hF₀fin : F₀.Finite := Set.finite_range rep
  let ℬ : Set (TreeNode 𝒩) := ⋃ v ∈ F₀, {O : TreeNode 𝒩 | v ∈ treeBag 𝒩 O}
  have hℬfin : ℬ.Finite := hF₀fin.biUnion fun v _ ↦ finite_bagFiber_treeGraph hconn h𝒩 v
  let w : ℕ := hℬfin.toFinset.sup fun O ↦ (treeBag 𝒩 O).ncard
  refine ⟨TreeNode 𝒩, treeGraph 𝒩, treeBag 𝒩,
    isCanonicalTreeDecomposition_treeGraph hconn h𝒩 hinv,
    hasTightEdgeSeparations_treeGraph hconn h𝒩,
    hasDistinctEdgeSeparations_treeGraph hconn h𝒩,
    w, isTreeDecomposition_treeGraph hconn h𝒩, fun O ↦ ⟨hfin_bag O, ?_⟩⟩
  by_cases hne : (treeBag 𝒩 O).Nonempty
  · obtain ⟨v, hv⟩ := hne
    let o := Quotient.mk (MulAction.orbitRel (G ≃g G) V) v
    have hrel : (MulAction.orbitRel (G ≃g G) V) (rep o) v := Quotient.exact (hrep o)
    obtain ⟨g, hg⟩ := hrel
    have hv_smul : rep o ∈ treeBag 𝒩 (O.smul hinv g) := by
      rw [treeBag_smul]
      exact ⟨v, hv, hg⟩
    have hO'mem : O.smul hinv g ∈ ℬ := Set.mem_biUnion ⟨o, rfl⟩ hv_smul
    have hcard_eq : (treeBag 𝒩 O).ncard = (treeBag 𝒩 (O.smul hinv g)).ncard := by
      rw [treeBag_smul]
      exact (Set.ncard_image_of_injective _ g.injective).symm
    have hle_w : (treeBag 𝒩 (O.smul hinv g)).ncard ≤ w :=
      Finset.le_sup (f := fun P ↦ (treeBag 𝒩 P).ncard) (hℬfin.mem_toFinset.mpr hO'mem)
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty]
    omega

/-- The *torso* of a bag `O`: `G` induced on `treeBag 𝒩 O`, augmented with clique edges on each
incident adhesion `treeBag 𝒩 O ∩ treeBag 𝒩 P`. -/
def bagTorso (G : SimpleGraph V) (𝒩 : Set (Set V × Set V)) (O : TreeNode 𝒩) :
    SimpleGraph (treeBag 𝒩 O) where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨
    ∃ P : TreeNode 𝒩, (treeGraph 𝒩).Adj O P ∧ x.1 ∈ treeBag 𝒩 P ∧ y.1 ∈ treeBag 𝒩 P)
  symm := ⟨by
    rintro x y ⟨hne, hadj | ⟨P, hOP, hxP, hyP⟩⟩
    · exact ⟨hne.symm, .inl hadj.symm⟩
    · exact ⟨hne.symm, .inr ⟨P, hOP, hyP, hxP⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The torso of every bag is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteBagTorso [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩) :
    (G.bagTorso 𝒩 O).LocallyFinite := by
  classical
  intro x
  have hfin : {y : treeBag 𝒩 O | (G.bagTorso 𝒩 O).Adj x y}.Finite := by
    have h1 : {y : treeBag 𝒩 O | G.Adj x.1 y.1}.Finite :=
      (G.neighborFinset x.1).finite_toSet.preimage Subtype.val_injective.injOn |>.subset
        fun y hy ↦ by simpa [SimpleGraph.mem_neighborFinset] using hy
    let F : Set (Set V × Set V) := {e ∈ 𝒩 | x.1 ∈ e.1 ∩ e.2}
    have hFfin : F.Finite := (finite_tight_separations_mem (G := G) hconn k x.1).subset fun e he ↦
      ⟨h𝒩.tight e he.1, h𝒩.fin e he.1, h𝒩.order_le e he.1, he.2⟩
    have hUfin : (⋃ e ∈ F, e.1 ∩ e.2).Finite := hFfin.biUnion fun e he ↦ h𝒩.fin e he.1
    have h2 : {y : treeBag 𝒩 O | ∃ P : TreeNode 𝒩, (treeGraph 𝒩).Adj O P ∧
        x.1 ∈ treeBag 𝒩 P ∧ y.1 ∈ treeBag 𝒩 P}.Finite := by
      refine (hUfin.preimage Subtype.val_injective.injOn).subset ?_
      rintro y ⟨P, ⟨e, he, hdiff⟩, hxP, hyP⟩
      have hTD := isTreeDecomposition_treeGraph hconn h𝒩
      have hinter : treeBag 𝒩 O ∩ treeBag 𝒩 P = e.1 ∩ e.2 := by
        rw [← hTD.edgeSep_inter_eq ⟨e, he, hdiff⟩,
          edgeSep_treeGraph_eq_swap hconn h𝒩 he hdiff, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]
      have hx_e : x.1 ∈ e.1 ∩ e.2 := hinter ▸ ⟨x.2, hxP⟩
      have hy_e : y.1 ∈ e.1 ∩ e.2 := hinter ▸ ⟨y.2, hyP⟩
      exact Set.mem_biUnion ⟨he, hx_e⟩ hy_e
    exact (h1.union h2).subset fun y ⟨_, h⟩ ↦ h
  exact hfin.fintype

/-- **General Torso Shortcut Lemma**: any `G`-walk between vertices of `treeBag 𝒩 O` shortcuts to
a walk in `G.bagTorso 𝒩 O` whose support is a subset of the original walk's support. -/
theorem exists_walk_bagTorso_support_subset [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩)
    {x y : treeBag 𝒩 O} (w : G.Walk x.1 y.1) :
    ∃ w' : (G.bagTorso 𝒩 O).Walk x y, ∀ u ∈ w'.support, u.1 ∈ w.support := by
  classical
  have hTD := isTreeDecomposition_treeGraph hconn h𝒩
  suffices aux : ∀ n : ℕ, ∀ {a b : V} (ha : a ∈ treeBag 𝒩 O) (hb : b ∈ treeBag 𝒩 O)
      (p : G.Walk a b), p.length ≤ n →
      ∃ p' : (G.bagTorso 𝒩 O).Walk ⟨a, ha⟩ ⟨b, hb⟩, ∀ u ∈ p'.support, u.1 ∈ p.support from
    aux w.length x.2 y.2 w le_rfl
  intro n
  induction n with
  | zero =>
    intro a b ha hb p hlen
    cases p with
    | nil =>
      exact ⟨.nil, fun u hu ↦ by
        have : u = ⟨a, ha⟩ := List.mem_singleton.mp hu; subst this; exact Walk.start_mem_support _⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro a b ha hb p hlen
    cases p with
    | nil =>
      exact ⟨.nil, fun u hu ↦ by
        have : u = ⟨a, ha⟩ := List.mem_singleton.mp hu; subst this; exact Walk.start_mem_support _⟩
    | @cons _ z _ hadj tl =>
      have htl_len : tl.length ≤ m := by simp at hlen; omega
      by_cases hz : z ∈ treeBag 𝒩 O
      · have hne : (⟨a, ha⟩ : treeBag 𝒩 O) ≠ ⟨z, hz⟩ :=
          fun h ↦ hadj.ne (congrArg Subtype.val h)
        have hadj_t : (G.bagTorso 𝒩 O).Adj ⟨a, ha⟩ ⟨z, hz⟩ := ⟨hne, .inl hadj⟩
        obtain ⟨q', hq'⟩ := ih hz hb tl htl_len
        refine ⟨.cons hadj_t q', fun u hu ↦ ?_⟩
        rcases List.mem_cons.mp hu with rfl | huq
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem a (hq' u huq)
      · obtain ⟨Q, hzQ⟩ := exists_treeNode_mem_bag hconn h𝒩 z
        have hQO : O ≠ Q := fun h ↦ hz (h ▸ hzQ)
        obtain ⟨tp, htp, -⟩ := hTD.isTree.existsUnique_path O Q
        cases tp with
        | nil => exact (hQO rfl).elim
        | @cons _ P _ hOP tp_tl =>
          have hnot_edge : s(O, P) ∉ tp_tl.edges := (List.nodup_cons.mp htp.edges_nodup).1
          have hQside : Q ∈ treeSide (treeGraph 𝒩) P O :=
            reachable_deleteEdges_iff_exists_walk.mpr ⟨tp_tl, fun h ↦ hnot_edge (Sym2.eq_swap ▸ h)⟩
          have hsep := hTD.isSeparation_edgeSep hOP
          have hinter := hTD.edgeSep_inter_eq hOP
          have haA : a ∈ (edgeSep (treeGraph 𝒩) (treeBag 𝒩) O P).1 :=
            Set.mem_biUnion (self_mem_treeSide _ O P) ha
          have hbA : b ∈ (edgeSep (treeGraph 𝒩) (treeBag 𝒩) O P).1 :=
            Set.mem_biUnion (self_mem_treeSide _ O P) hb
          have hzB : z ∈ (edgeSep (treeGraph 𝒩) (treeBag 𝒩) O P).2 :=
            Set.mem_biUnion hQside hzQ
          have hzNotA : z ∉ (edgeSep (treeGraph 𝒩) (treeBag 𝒩) O P).1 := fun hzA ↦
            hz (hinter ▸ ⟨hzA, hzB⟩ : z ∈ treeBag 𝒩 O ∩ treeBag 𝒩 P).1
          have haB : a ∈ (edgeSep (treeGraph 𝒩) (treeBag 𝒩) O P).2 := by
            by_contra haB'
            exact hsep.2 ⟨haA, haB'⟩ ⟨hzB, hzNotA⟩ hadj
          have haOP : a ∈ treeBag 𝒩 O ∩ treeBag 𝒩 P := hinter ▸ ⟨haA, haB⟩
          obtain ⟨u, hu_supp, huBA⟩ := hsep.symm.exists_mem_inter_of_walk hzB hbA tl
          have huOP : u ∈ treeBag 𝒩 O ∩ treeBag 𝒩 P := hinter ▸ ⟨huBA.2, huBA.1⟩
          let tl₂ := tl.dropUntil u hu_supp
          have htl₂_len : tl₂.length ≤ m :=
            (Walk.length_dropUntil_le_length tl hu_supp).trans htl_len
          obtain ⟨q', hq'⟩ := ih huOP.1 hb tl₂ htl₂_len
          have hq'_sub : ∀ v ∈ q'.support, v.1 ∈ tl.support := fun v hv ↦
            Walk.support_dropUntil_subset_support tl hu_supp (hq' v hv)
          by_cases hau : a = u
          · subst hau
            exact ⟨q', fun v hv ↦ List.mem_cons_of_mem a (hq'_sub v hv)⟩
          · have hne_au : (⟨a, ha⟩ : treeBag 𝒩 O) ≠ ⟨u, huOP.1⟩ :=
              fun h ↦ hau (congrArg Subtype.val h)
            have hadj_t : (G.bagTorso 𝒩 O).Adj ⟨a, ha⟩ ⟨u, huOP.1⟩ :=
              ⟨hne_au, .inr ⟨P, hOP, haOP.2, huOP.2⟩⟩
            refine ⟨.cons hadj_t q', fun v hv ↦ ?_⟩
            rcases List.mem_cons.mp hv with rfl | hvq
            · exact Walk.start_mem_support _
            · exact List.mem_cons_of_mem a (hq'_sub v hvq)

theorem preconnected_bagTorso [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩) :
    (G.bagTorso 𝒩 O).Preconnected := by
  intro x y
  obtain ⟨w⟩ := hconn.preconnected x.1 y.1
  obtain ⟨w', _⟩ := exists_walk_bagTorso_support_subset hconn h𝒩 O w
  exact ⟨w'⟩

theorem connected_bagTorso [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩) (O : TreeNode 𝒩)
    (hne : (treeBag 𝒩 O).Nonempty) : (G.bagTorso 𝒩 O).Connected :=
  (connected_iff _).mpr ⟨preconnected_bagTorso hconn h𝒩 O, ⟨⟨hne.some, hne.some_mem⟩⟩⟩

/-- Attached sides `e.1 \ e.2` of distinct incident edges `O \ P₁ = {e₁}` and `O \ P₂ = {e₂}` are
pairwise disjoint, and each is disjoint from `treeBag 𝒩 O`. -/
lemma disjoint_attachedSides_of_ne {k : ℕ} {𝒩 : Set (Set V × Set V)}
    (h𝒩 : G.IsNestedTightFamily k 𝒩) {O P₁ P₂ : TreeNode 𝒩} {e₁ e₂ : Set V × Set V}
    (he₁ : e₁ ∈ 𝒩) (he₂ : e₂ ∈ 𝒩) (hd₁ : O.1 \ P₁.1 = {e₁}) (hd₂ : O.1 \ P₂.1 = {e₂})
    (hne : P₁ ≠ P₂) : Disjoint (e₁.1 \ e₁.2) (e₂.1 \ e₂.2) := by
  have he1O : e₁ ∈ O.1 \ P₁.1 := hd₁.symm ▸ Set.mem_singleton e₁
  have he2O : e₂ ∈ O.1 \ P₂.1 := hd₂.symm ▸ Set.mem_singleton e₂
  have hene : e₁ ≠ e₂ := by
    rintro rfl
    apply hne
    apply TreeNode.ext
    ext f
    by_cases hf𝒩 : f ∈ 𝒩
    · have hf1 : f ∈ P₁.1 ↔ (f ∈ O.1 ∧ f ≠ e₁) ∨ f = e₁.swap := by
        have hsw := treeGraph_adj_sdiff_swap he₁ hd₁
        constructor
        · intro hfP1
          by_cases hfO : f ∈ O.1
          · exact .inl ⟨hfO, fun h ↦ he1O.2 (h ▸ hfP1)⟩
          · have : f ∈ P₁.1 \ O.1 := ⟨hfP1, hfO⟩
            rw [hsw, Set.mem_singleton_iff] at this; exact .inr this
        · rintro (⟨hfO, hne1⟩ | rfl)
          · by_contra hfP1
            have : f ∈ O.1 \ P₁.1 := ⟨hfO, hfP1⟩
            rw [hd₁, Set.mem_singleton_iff] at this; exact hne1 this
          · exact P₁.swap_mem_of_notMem he₁ he1O.2
      have hf2 : f ∈ P₂.1 ↔ (f ∈ O.1 ∧ f ≠ e₁) ∨ f = e₁.swap := by
        have hsw := treeGraph_adj_sdiff_swap he₁ hd₂
        constructor
        · intro hfP2
          by_cases hfO : f ∈ O.1
          · exact .inl ⟨hfO, fun h ↦ he2O.2 (h ▸ hfP2)⟩
          · have : f ∈ P₂.1 \ O.1 := ⟨hfP2, hfO⟩
            rw [hsw, Set.mem_singleton_iff] at this; exact .inr this
        · rintro (⟨hfO, hne1⟩ | rfl)
          · by_contra hfP2
            have : f ∈ O.1 \ P₂.1 := ⟨hfO, hfP2⟩
            rw [hd₂, Set.mem_singleton_iff] at this; exact hne1 this
          · exact P₂.swap_mem_of_notMem he₁ he2O.2
      exact hf1.trans hf2.symm
    · exact ⟨fun h ↦ (hf𝒩 (P₁.subset h)).elim, fun h ↦ (hf𝒩 (P₂.subset h)).elim⟩
  have he2P1 : e₂ ∈ P₁.1 := by
    by_contra h
    have : e₂ ∈ O.1 \ P₁.1 := ⟨he2O.1, h⟩
    rw [hd₁, Set.mem_singleton_iff] at this; exact hene this.symm
  have he1P2 : e₁ ∈ P₂.1 := by
    by_contra h
    have : e₁ ∈ O.1 \ P₂.1 := ⟨he1O.1, h⟩
    rw [hd₂, Set.mem_singleton_iff] at this; exact hene this
  have hle : HLe e₁ e₂.swap := by
    rcases h𝒩.nested e₁ he₁ e₂ he₂ with h | h | h | h
    · exact (he1O.2 (P₁.mem_of_sepLe he₁ he2P1 h)).elim
    · exact h
    · exact (O.swap_notMem_of_mem he1O.1 (O.mem_of_sepLe (h𝒩.symm e₁ he₁) he2O.1 h)).elim
    · exact (he2O.2 (P₂.mem_of_sepLe he₂ he1P2 h.swap)).elim
  rw [Set.disjoint_left]
  intro v hv1 hv2
  exact hv1.2 (hle.2 hv2.1)

lemma disjoint_attachedSide_treeBag {𝒩 : Set (Set V × Set V)} {O P : TreeNode 𝒩}
    {e : Set V × Set V} (hd : O.1 \ P.1 = {e}) : Disjoint (e.1 \ e.2) (treeBag 𝒩 O) := by
  have heO : e ∈ O.1 := (hd.symm ▸ Set.mem_singleton e).1
  rw [Set.disjoint_left]
  intro v hv1 hvO
  exact hv1.2 (mem_treeBag_iff.mp hvO e heO)

/-- Lifting an adhesion edge `(x, y)` of `G.bagTorso 𝒩 O` along the tight component in `e.1 \ e.2`.
-/
theorem exists_walk_in_attachedSide {k : ℕ} {𝒩 : Set (Set V × Set V)}
    (h𝒩 : G.IsNestedTightFamily k 𝒩) {e : Set V × Set V} (he : e ∈ 𝒩)
    {u v : V} (hu : u ∈ e.1 ∩ e.2) (hv : v ∈ e.1 ∩ e.2) :
    ∃ w : G.Walk u v, ∀ z ∈ w.support, z = u ∨ z = v ∨ z ∈ e.1 \ e.2 := by
  classical
  obtain ⟨_, C₁, _, hC₁, _, hn₁, _⟩ := h𝒩.tight e he
  obtain ⟨u₁, hu₁, hadju⟩ := hn₁ u hu
  obtain ⟨v₁, hv₁, hadjv⟩ := hn₁ v hv
  have hreach : (G.induce (e.1 ∩ e.2)ᶜ).Reachable ⟨u₁, C₁.notMem_of_mem hu₁⟩
      ⟨v₁, C₁.notMem_of_mem hv₁⟩ := ConnectedComponent.exact (hu₁.2.trans hv₁.2.symm)
  obtain ⟨p⟩ := hreach
  let ι : G.induce (e.1 ∩ e.2)ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
  let w : G.Walk u v := Walk.cons hadju ((p.map ι).concat hadjv.symm)
  refine ⟨w, fun z hz ↦ ?_⟩
  rcases List.mem_cons.mp hz with rfl | htl
  · exact .inl rfl
  · rw [Walk.support_concat, List.mem_append] at htl
    rcases htl with hmid | hlast
    · rw [Walk.support_map, List.mem_map] at hmid
      obtain ⟨y, hyp, rfl⟩ := hmid
      have hyC : y.1 ∈ C₁ := by
        have hr : (G.induce (e.1 ∩ e.2)ᶜ).Reachable ⟨u₁, C₁.notMem_of_mem hu₁⟩ y :=
          ⟨p.takeUntil y hyp⟩
        exact ⟨y.2, (ConnectedComponent.sound hr).symm.trans hu₁.2⟩
      exact .inr (.inr (hC₁ hyC))
    · exact .inr (.inl (List.mem_singleton.mp hlast))

/-- For any nested tight system of a quasi-transitive graph, there is a uniform distance bound `L`
such that any two vertices in `e.1 ∩ e.2` (`e ∈ 𝒩`) are joined by a walk in `e.1` of length at
most `L` whose internal vertices lie in `e.1 \ e.2`. -/
theorem exists_uniform_attached_walk_length [G.LocallyFinite] (hconn : G.Connected)
    (hqt : G.IsQuasiTransitive) {k : ℕ} {𝒩 : Set (Set V × Set V)}
    (h𝒩 : G.IsNestedTightFamily k 𝒩) :
    ∃ L : ℕ, ∀ e ∈ 𝒩, ∀ u ∈ e.1 ∩ e.2, ∀ v ∈ e.1 ∩ e.2,
      ∃ w : G.Walk u v, w.length ≤ L ∧ ∀ z ∈ w.support, z = u ∨ z = v ∨ z ∈ e.1 \ e.2 := by
  classical
  obtain ⟨R, hRfin, hRcov⟩ := exists_finite_orbit_reps_tight_separations hconn hqt k
  let R' := {e ∈ R | G.IsTightSeparation e.1 e.2 ∧ (e.1 ∩ e.2).Finite}
  have hR'fin : R'.Finite := hRfin.subset fun _ h ↦ h.1
  have hpair_bound : ∀ e ∈ R', ∃ L_e : ℕ, ∀ u ∈ e.1 ∩ e.2, ∀ v ∈ e.1 ∩ e.2,
      ∃ w : G.Walk u v, w.length ≤ L_e ∧ ∀ z ∈ w.support, z = u ∨ z = v ∨ z ∈ e.1 \ e.2 := by
    intro e ⟨_, htight, hfin⟩
    have hwalk : ∀ u ∈ e.1 ∩ e.2, ∀ v ∈ e.1 ∩ e.2,
        ∃ w : G.Walk u v, ∀ z ∈ w.support, z = u ∨ z = v ∨ z ∈ e.1 \ e.2 := by
      intro u hu v hv
      obtain ⟨_, C₁, _, hC₁, _, hn₁, _⟩ := htight
      obtain ⟨u₁, hu₁, hadju⟩ := hn₁ u hu
      obtain ⟨v₁, hv₁, hadjv⟩ := hn₁ v hv
      obtain ⟨p⟩ := ConnectedComponent.exact (hu₁.2.trans hv₁.2.symm)
      let ι : G.induce (e.1 ∩ e.2)ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      refine ⟨Walk.cons hadju ((p.map ι).concat hadjv.symm), fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | htl
      · exact .inl rfl
      · rw [Walk.support_concat, List.mem_append] at htl
        rcases htl with hmid | hlast
        · rw [Walk.support_map, List.mem_map] at hmid
          obtain ⟨y, hyp, rfl⟩ := hmid
          have hyC : y.1 ∈ C₁ := by
            have hr : (G.induce (e.1 ∩ e.2)ᶜ).Reachable ⟨u₁, C₁.notMem_of_mem hu₁⟩ y :=
              ⟨p.takeUntil y hyp⟩
            exact ⟨y.2, (ConnectedComponent.sound hr).symm.trans hu₁.2⟩
          exact .inr (.inr (hC₁ hyC))
        · exact .inr (.inl (List.mem_singleton.mp hlast))
    let S := hfin.toFinset
    let len (p : V × V) : ℕ :=
      if h : p.1 ∈ e.1 ∩ e.2 ∧ p.2 ∈ e.1 ∩ e.2 then (hwalk p.1 h.1 p.2 h.2).choose.length else 0
    refine ⟨(S ×ˢ S).sup len, fun u hu v hv ↦ ?_⟩
    refine ⟨(hwalk u hu v hv).choose, ?_, (hwalk u hu v hv).choose_spec⟩
    have hmem : (u, v) ∈ S ×ˢ S :=
      Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hu, hfin.mem_toFinset.mpr hv⟩
    have hle : len (u, v) ≤ (S ×ˢ S).sup len := Finset.le_sup (f := len) hmem
    have hval : len (u, v) = (hwalk u hu v hv).choose.length := by
      dsimp [len]
      split_ifs with h
      · rfl
      · exact (h ⟨hu, hv⟩).elim
    omega
  let L_fn (e : Set V × Set V) : ℕ := if h : e ∈ R' then (hpair_bound e h).choose else 0
  refine ⟨hR'fin.toFinset.sup L_fn, fun e he𝒩 u hu v hv ↦ ?_⟩
  obtain ⟨g, r, hrR, hgr⟩ := hRcov e (h𝒩.tight e he𝒩) (h𝒩.fin e he𝒩) (h𝒩.order_le e he𝒩)
  have hreq : r = hMap g.symm e := by rw [← hgr, sepMap_symm_self]
  have hrR' : r ∈ R' := by
    refine ⟨hrR, hreq ▸ sepMap_isTightSeparation g.symm (h𝒩.tight e he𝒩), ?_⟩
    rw [hreq, hMap_inter]
    exact (h𝒩.fin e he𝒩).image g.symm
  have hu' : g.symm u ∈ r.1 ∩ r.2 := by
    rw [hreq, hMap_inter]; exact ⟨u, hu, rfl⟩
  have hv' : g.symm v ∈ r.1 ∩ r.2 := by
    rw [hreq, hMap_inter]; exact ⟨v, hv, rfl⟩
  obtain ⟨wr, hwr_len, hwr_supp⟩ := (hpair_bound r hrR').choose_spec (g.symm u) hu' (g.symm v) hv'
  let w : G.Walk u v := (wr.map g.toHom).copy (g.apply_symm_apply u) (g.apply_symm_apply v)
  have hw_len : w.length ≤ hR'fin.toFinset.sup L_fn := by
    have h1 : w.length = wr.length := by simp [w]
    have h2 : L_fn r ≤ hR'fin.toFinset.sup L_fn :=
      Finset.le_sup (f := L_fn) (hR'fin.mem_toFinset.mpr hrR')
    have h3 : L_fn r = (hpair_bound r hrR').choose := by
      dsimp [L_fn]; split_ifs; rfl
    omega
  refine ⟨w, hw_len, fun z hz ↦ ?_⟩
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases hwr_supp y hy with rfl | rfl | hyr
  · exact .inl (g.apply_symm_apply u)
  · exact .inr (.inl (g.apply_symm_apply v))
  · refine .inr (.inr ?_)
    rw [← hgr]
    exact ⟨⟨y, hyr.1, rfl⟩, fun ⟨x, hx2, hxeq⟩ ↦ hyr.2 (g.injective hxeq ▸ hx2)⟩

end NestedTightSystem

end SimpleGraph


