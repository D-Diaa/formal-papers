module

public import PaperLib.Combinatorics.SimpleGraph.QuorumColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.QuorumColoring.KIndependent

/-!
# Sub-Quorum Colorings, Variational Characterizations, and Separator Reductions

Reusable foundations under standard Lean axioms for sub-quorum colorings, the sub-quorum coloring
number $\psi_{sq}(G)$, variational characterizations over induced subgraphs, comparison bounds with
$\psi_q(G)$, $\beta_1(G)$, and $\beta_2(G)$, component additivity, connectedness of optimal color
classes, and decoloring / separator reduction lemmas on canonical Mathlib `SimpleGraph` carriers.

## Main definitions

- **Core predicate & bundled object**: `PaperLib.SimpleGraph.IsSubQuorumColoring`,
  `PaperLib.SimpleGraph.SubQuorumColoring`, `PaperLib.SimpleGraph.SubQuorumColoring.support`,
  `PaperLib.SimpleGraph.SubQuorumColoring.colorClass`,
  `PaperLib.SimpleGraph.SubQuorumColoring.classes`,
  `PaperLib.SimpleGraph.SubQuorumColoring.associatedSubgraph`,
  `PaperLib.SimpleGraph.SubQuorumColoring.toQuorumColoring`,
  `PaperLib.SimpleGraph.QuorumColoring.toSubQuorumColoring`,
  `PaperLib.SimpleGraph.SubQuorumColoring.reindex`, `PaperLib.SimpleGraph.SubQuorumColoring.map`,
  `PaperLib.SimpleGraph.SubQuorumColoring.liftInduce`,
  `PaperLib.SimpleGraph.SubQuorumColoring.restrictInduce`,
  `PaperLib.SimpleGraph.SubQuorumColoring.empty`, `PaperLib.SimpleGraph.SubQuorumColoring.sum`,
  `PaperLib.SimpleGraph.IsDegKIndepSet.singletonSubQuorumColoring`.
- **Sub-quorum coloring number & optimality**: `PaperLib.SimpleGraph.subQuorumColoringNum`,
  `PaperLib.SimpleGraph.IsMaxSubQuorumColoring`, `PaperLib.SimpleGraph.maxSubQuorumColoring`.
- **Additivity & separator reductions**: `PaperLib.SimpleGraph.induceSumIso`,
  `PaperLib.SimpleGraph.SubQuorumColoring.colorsUsedOn`,
  `PaperLib.SimpleGraph.SubQuorumColoring.decolorColors`,
  `PaperLib.SimpleGraph.SubQuorumColoring.restrictComplColorsUsedOn`,
  `PaperLib.SimpleGraph.isoSumInduceComplSingleton`.

## Main results

- **Core properties & bounds**: `PaperLib.SimpleGraph.isQuorum_of_encard_diff_le_one`,
  `PaperLib.SimpleGraph.SubQuorumColoring.finite_colorType`,
  `PaperLib.SimpleGraph.SubQuorumColoring.card_toQuorumColoring`,
  `PaperLib.SimpleGraph.exists_isMaxSubQuorumColoring`,
  `PaperLib.SimpleGraph.Iso.subQuorumColoringNum_eq`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_le_natCard`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_le_card`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_of_isEmpty`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_bot_eq_natCard`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_bot`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_compl_top`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_top`.
- **Variational characterizations & comparison bounds**:
  `PaperLib.SimpleGraph.isGreatest_range_quorumColoringNum_induce`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_eq_sSup_quorumColoringNum_induce`,
  `PaperLib.SimpleGraph.sup_univ_quorumColoringNum_induce`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_induce_le`,
  `PaperLib.SimpleGraph.isGreatest_range_subQuorumColoringNum_induce`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_eq_sSup_subQuorumColoringNum_induce`,
  `PaperLib.SimpleGraph.sup_univ_subQuorumColoringNum_induce`,
  `PaperLib.SimpleGraph.quorumColoringNum_le_subQuorumColoringNum`,
  `PaperLib.SimpleGraph.indepNum_le_subQuorumColoringNum`,
  `PaperLib.SimpleGraph.degKIndepNum_two_le_subQuorumColoringNum`,
  `PaperLib.SimpleGraph.max_quorumColoringNum_degKIndepNum_two_le_subQuorumColoringNum`.
- **Additivity & connectedness**: `PaperLib.SimpleGraph.subQuorumColoringNum_sum`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_eq_add_induce_compl`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_sigmaGraph`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_eq_sum_connectedComponent`,
  `PaperLib.SimpleGraph.IsMaxSubQuorumColoring.connected_induce_colorClass`,
  `PaperLib.SimpleGraph.IsMaxSubQuorumColoring.connected_induce_of_mem_classes`.
- **Decoloring & separator reductions**:
  `PaperLib.SimpleGraph.SubQuorumColoring.ncard_colorsUsedOn_add_ncard_colorClass_inter_le`,
  `PaperLib.SimpleGraph.SubQuorumColoring.ncard_colorsUsedOn_le_sub_of_quorum`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_induce_compl_singleton_eq_add`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_eq_add_of_ncard_colorsUsedOn_le`,
  `PaperLib.SimpleGraph.exists_isMaxSubQuorumColoring_apply_eq_none`.
- **Witnesses**: `PaperLib.SimpleGraph.isSubQuorumColoring_top_fin_three_pair`,
  `PaperLib.SimpleGraph.not_isSubQuorumColoring_top_fin_three_total`,
  `PaperLib.SimpleGraph.subQuorumColoringNum_top_fin_three`,
  `PaperLib.SimpleGraph.quorumColoringNum_lt_subQuorumColoringNum_top_fin_three`,
  `PaperLib.SimpleGraph.indepNum_lt_subQuorumColoringNum_top_fin_three`,
  `PaperLib.SimpleGraph.not_connected_induce_const_bot_fin_two`.

## References

- T. W. Haynes, S. T. Hedetniemi, and M. A. Henning, *Global Defensive Alliances in Graphs*,
  The Electronic Journal of Combinatorics (2003), doi:10.37236/1740.
- C. Bazgan, Z. Tuza, and D. Vanderpooten, *The satisfactory partition problem*, Discrete Applied
  Mathematics (2006), doi:10.1016/j.dam.2005.10.014.
- M. Chellali, O. Favaron, A. Hansberg, and L. Volkmann, *$k$-Domination and $k$-Independence in
  Graphs: A Survey*, Graphs and Combinatorics (2012), doi:10.1007/s00373-011-1040-3.
- Y. Orlovich, A. Dolgui, G. Finke, V. Gordon, and F. Werner, *The complexity of dissociation set
  problems in graphs*, Discrete Applied Mathematics (2011), doi:10.1016/j.dam.2011.04.023.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  doi:10.1201/9780429438868.
- L. W. Beineke and R. J. Wilson, *Topics in Chromatic Graph Theory*, Cambridge University Press,
  2015, doi:10.1017/cbo9781139519793.

## Tags

graph theory, sub-quorum coloring, defensive alliance, dissociation set, graph partition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Predicate and Bundled Type `SubQuorumColoring` -/

section SubQuorumDef

variable {V W α β : Type*}

/-- A partial coloring `f : V → Option α` is a **sub-quorum coloring** of `G` if every color
`c : α` appears at least once and every colored vertex `v` with `f v = some c` has at least half
of its colored closed neighborhood in color `c`:
$|N_G[v] \cap \mathrm{supp}(f)| \le 2 |N_G[v] \cap f^{-1}(c)|$ in `ℕ∞`. -/
@[expose] def IsSubQuorumColoring (G : SimpleGraph V) (f : V → Option α) : Prop :=
  (∀ c : α, ∃ v : V, f v = some c) ∧
    ∀ (v : V) (c : α), f v = some c →
      (G.closedNeighborSet v ∩ {u | (f u).isSome}).encard ≤
        2 * (G.closedNeighborSet v ∩ {u | f u = some c}).encard

lemma isSubQuorumColoring_def (G : SimpleGraph V) (f : V → Option α) :
    IsSubQuorumColoring G f =
      ((∀ c : α, ∃ v : V, f v = some c) ∧
        ∀ (v : V) (c : α), f v = some c →
          (G.closedNeighborSet v ∩ {u | (f u).isSome}).encard ≤
            2 * (G.closedNeighborSet v ∩ {u | f u = some c}).encard) := rfl

@[grind =]
lemma isSubQuorumColoring_iff (G : SimpleGraph V) (f : V → Option α) :
    IsSubQuorumColoring G f ↔
      (∀ c : α, ∃ v : V, f v = some c) ∧
        ∀ (v : V) (c : α), f v = some c →
          (G.closedNeighborSet v ∩ {u | (f u).isSome}).encard ≤
            2 * (G.closedNeighborSet v ∩ {u | f u = some c}).encard := Iff.rfl

/-- If `v ∈ S ⊆ T` and at most one vertex of `G.closedNeighborSet v ∩ T` lies outside `S`, then
$|N_G[v] \cap T| \le 2 |N_G[v] \cap S|$ in `ℕ∞`. -/
theorem isQuorum_of_encard_diff_le_one (G : SimpleGraph V) {S T : Set V} {v : V}
    (hv : v ∈ S) (hST : S ⊆ T) (hdiff : ((G.closedNeighborSet v ∩ T) \ S).encard ≤ 1) :
    (G.closedNeighborSet v ∩ T).encard ≤ 2 * (G.closedNeighborSet v ∩ S).encard := by
  classical
  have hunion : (G.closedNeighborSet v ∩ T) \ S ∪ (G.closedNeighborSet v ∩ S) =
      G.closedNeighborSet v ∩ T := by
    ext u; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun h ↦ h.elim (fun hu ↦ hu.1) fun ⟨hN, hS⟩ ↦ ⟨hN, hST hS⟩,
      fun ⟨hN, hT⟩ ↦ if hS : u ∈ S then Or.inr ⟨hN, hS⟩ else Or.inl ⟨⟨hN, hT⟩, hS⟩⟩
  have hdisj : Disjoint ((G.closedNeighborSet v ∩ T) \ S) (G.closedNeighborSet v ∩ S) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
  have hone : (1 : ℕ∞) ≤ (G.closedNeighborSet v ∩ S).encard :=
    Set.one_le_encard_iff_nonempty.mpr ⟨v, G.self_mem_closedNeighborSet v, hv⟩
  rw [← hunion, Set.encard_union_eq hdisj, two_mul]
  exact add_le_add (hdiff.trans hone) le_rfl

/-- A bundled **sub-quorum coloring** of a simple graph `G` with color type `α`: a surjective
partial function `toFun : V → Option α` satisfying the local quorum inequality at every colored
vertex. -/
@[ext]
structure SubQuorumColoring (G : SimpleGraph V) (α : Type*) where
  /-- The underlying partial coloring `V → Option α`. -/
  toFun : V → Option α
  /-- Every color `c : α` is attained by at least one vertex. -/
  surjective : ∀ c : α, ∃ v : V, toFun v = some c
  /-- At every colored vertex `v` of color `c`, at least half of the colored vertices in
  `G.closedNeighborSet v` have color `c`. -/
  quorum : ∀ (v : V) (c : α), toFun v = some c →
    (G.closedNeighborSet v ∩ {u | (toFun u).isSome}).encard ≤
      2 * (G.closedNeighborSet v ∩ {u | toFun u = some c}).encard

namespace SubQuorumColoring

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Coerce a bundled `SubQuorumColoring` to its underlying partial function `V → Option α`. -/
instance instCoeFun :
    CoeFun (SubQuorumColoring G α) (fun _ ↦ V → Option α) := ⟨SubQuorumColoring.toFun⟩

@[simp] lemma coe_mk (f : V → Option α) (hsurj : ∀ c : α, ∃ v : V, f v = some c)
    (hq : ∀ (v : V) (c : α), f v = some c →
      (G.closedNeighborSet v ∩ {u | (f u).isSome}).encard ≤
        2 * (G.closedNeighborSet v ∩ {u | f u = some c}).encard) :
    ⇑(⟨f, hsurj, hq⟩ : SubQuorumColoring G α) = f := rfl

lemma isSubQuorumColoring (f : SubQuorumColoring G α) : IsSubQuorumColoring G f :=
  ⟨f.surjective, f.quorum⟩

/-- The colored support `{v | (f v).isSome}` of a sub-quorum coloring `f`. -/
@[expose] def support (f : SubQuorumColoring G α) : Set V := {v | (f v).isSome}

lemma support_def (f : SubQuorumColoring G α) : f.support = {v | (f v).isSome} := rfl

@[simp, grind =] lemma mem_support_iff (f : SubQuorumColoring G α) {v : V} :
    v ∈ f.support ↔ (f v).isSome := Iff.rfl

lemma mem_support_iff_exists (f : SubQuorumColoring G α) {v : V} :
    v ∈ f.support ↔ ∃ c : α, f v = some c := Option.isSome_iff_exists

lemma mem_support_of_eq_some (f : SubQuorumColoring G α) {v : V} {c : α} (hv : f v = some c) :
    v ∈ f.support := f.mem_support_iff_exists.mpr ⟨c, hv⟩

/-- The color class `f⁻¹(c) = {v | f v = some c}` of color `c` in `f`. -/
@[expose] def colorClass (f : SubQuorumColoring G α) (c : α) : Set V := {v | f v = some c}

lemma colorClass_def (f : SubQuorumColoring G α) (c : α) :
    f.colorClass c = {v | f v = some c} := rfl

@[simp, grind =] lemma mem_colorClass_iff (f : SubQuorumColoring G α) {c : α} {v : V} :
    v ∈ f.colorClass c ↔ f v = some c := Iff.rfl

lemma colorClass_nonempty (f : SubQuorumColoring G α) (c : α) : (f.colorClass c).Nonempty :=
  f.surjective c

lemma colorClass_subset_support (f : SubQuorumColoring G α) (c : α) :
    f.colorClass c ⊆ f.support := fun _ hv ↦ f.mem_support_of_eq_some hv

lemma pairwiseDisjoint_colorClass (f : SubQuorumColoring G α) :
    Set.PairwiseDisjoint (Set.univ : Set α) f.colorClass := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne (Option.some.inj (hv₁.symm.trans hv₂))

lemma colorClass_injective (f : SubQuorumColoring G α) : Function.Injective f.colorClass := by
  intro c₁ c₂ hEq; obtain ⟨v, hv⟩ := f.colorClass_nonempty c₁
  exact Option.some.inj (hv.symm.trans (by simpa [hEq] using hv : f v = some c₂))

/-- The family $sq(f) = \{f^{-1}(c) \mid c : \alpha\}$ of color classes associated with `f`. -/
@[expose] def classes (f : SubQuorumColoring G α) : Set (Set V) := Set.range f.colorClass

lemma classes_def (f : SubQuorumColoring G α) : f.classes = Set.range f.colorClass := rfl

@[grind =] lemma mem_classes_iff (f : SubQuorumColoring G α) {S : Set V} :
    S ∈ f.classes ↔ ∃ c : α, f.colorClass c = S := Iff.rfl

lemma classes_finite_iff (f : SubQuorumColoring G α) : f.classes.Finite ↔ Finite α := by
  rw [classes_def, ← Set.image_univ, Set.finite_image_iff f.colorClass_injective.injOn,
    Set.finite_univ_iff]

lemma ncard_classes (f : SubQuorumColoring G α) : f.classes.ncard = Nat.card α := by
  rw [classes_def, ← Set.image_univ, Set.ncard_image_of_injective _ f.colorClass_injective,
    Set.ncard_univ]

/-- The subgraph $G_f = G[\mathrm{supp}(f)]$ induced by the colored vertices of `f`. -/
@[expose] def associatedSubgraph (f : SubQuorumColoring G α) : SimpleGraph f.support :=
  G.induce f.support

lemma associatedSubgraph_def (f : SubQuorumColoring G α) :
    f.associatedSubgraph = G.induce f.support := rfl

private lemma choose_surjective_injective (f : SubQuorumColoring G α) :
    Function.Injective (fun c : α ↦ (f.surjective c).choose) := fun c₁ c₂ hEq ↦ by
  have h1 := (f.surjective c₁).choose_spec; have h2 := (f.surjective c₂).choose_spec
  dsimp only at hEq; rw [hEq] at h1; exact Option.some.inj (h1.symm.trans h2)

/-- On a finite vertex type, the color type `α` of any sub-quorum coloring is finite. -/
theorem finite_colorType [Finite V] (f : SubQuorumColoring G α) : Finite α :=
  Finite.of_injective _ f.choose_surjective_injective

/-- On a finite vertex type, the number of colors is at most `Nat.card V`. -/
theorem natCard_le_natCard [Finite V] (f : SubQuorumColoring G α) : Nat.card α ≤ Nat.card V :=
  Nat.card_le_card_of_injective _ f.choose_surjective_injective

/-- Finite-type `ncard` form of the local quorum inequality at a colored vertex. -/
lemma ncard_closedNeighborSet_inter_support_le_two_mul [Finite V] (f : SubQuorumColoring G α)
    {v : V} {c : α} (hv : f v = some c) :
    (G.closedNeighborSet v ∩ f.support).ncard ≤
      2 * (G.closedNeighborSet v ∩ f.colorClass c).ncard := by
  have hq : (G.closedNeighborSet v ∩ f.support).encard ≤
      2 * (G.closedNeighborSet v ∩ f.colorClass c).encard := f.quorum v c hv
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq] at hq
  exact_mod_cast hq

private lemma image_val_closedNeighborSet_induce (G : SimpleGraph V) (S : Set V) (x : S) :
    Subtype.val '' (G.induce S).closedNeighborSet x = G.closedNeighborSet x.1 ∩ S := by
  ext u; refine ⟨?_, ?_⟩
  · rintro ⟨⟨w, hw⟩, rfl | hadj, rfl⟩
    · exact ⟨G.self_mem_closedNeighborSet _, hw⟩
    · exact ⟨Or.inr hadj, hw⟩
  · rintro ⟨hEq | hadj, hu⟩
    · subst hEq; exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨⟨u, hu⟩, Or.inr hadj, rfl⟩

/-- The quorum coloring of the associated induced subgraph $G_f = G[\mathrm{supp}(f)]$ formed by
the color classes of `f`. -/
def toQuorumColoring (f : SubQuorumColoring G α) : QuorumColoring f.associatedSubgraph where
  parts := Set.range (fun c : α ↦ (Subtype.val ⁻¹' f.colorClass c : Set f.support))
  nonempty_of_mem := by
    rintro _ ⟨c, rfl⟩; obtain ⟨v, hv⟩ := f.surjective c
    exact ⟨⟨v, f.mem_support_of_eq_some hv⟩, hv⟩
  pairwiseDisjoint := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
    exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (by rw [Option.some.inj (hx₁.symm.trans hx₂)])
  sUnion_eq := by
    ext ⟨v, hv⟩; simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_preimage,
      mem_colorClass_iff, Set.mem_univ, iff_true]; exact f.mem_support_iff_exists.mp hv
  isQuorumClass := by
    rintro _ ⟨c, rfl⟩; obtain ⟨v₀, hv₀⟩ := f.surjective c
    refine ⟨⟨⟨v₀, f.mem_support_of_eq_some hv₀⟩, hv₀⟩, fun x hx ↦ ⟨hx, ?_⟩⟩
    have himg : Subtype.val '' ((G.induce f.support).closedNeighborSet x ∩
        Subtype.val ⁻¹' f.colorClass c) = G.closedNeighborSet x.1 ∩ f.colorClass c := by
      rw [Set.image_inter Subtype.val_injective, image_val_closedNeighborSet_induce,
        Set.image_preimage_eq_inter_range, Subtype.range_coe]
      ext u; exact ⟨fun ⟨⟨hN, _⟩, hc, _⟩ ↦ ⟨hN, hc⟩,
        fun ⟨hN, hc⟩ ↦ ⟨⟨hN, f.colorClass_subset_support c hc⟩, hc,
          f.colorClass_subset_support c hc⟩⟩
    change ((G.induce f.support).closedNeighborSet x).encard ≤
      2 * ((G.induce f.support).closedNeighborSet x ∩ Subtype.val ⁻¹' f.colorClass c).encard
    rw [← Subtype.val_injective.encard_image, ← Subtype.val_injective.encard_image,
      image_val_closedNeighborSet_induce, himg]
    exact f.quorum x.1 c hx

@[simp] lemma parts_toQuorumColoring (f : SubQuorumColoring G α) :
    f.toQuorumColoring.parts =
      Set.range (fun c : α ↦ (Subtype.val ⁻¹' f.colorClass c : Set f.support)) := by rfl

/-- The cardinality of `f.toQuorumColoring` equals `Nat.card α`. -/
theorem card_toQuorumColoring (f : SubQuorumColoring G α) :
    f.toQuorumColoring.card = Nat.card α := by
  have hinj :
      Function.Injective (fun c : α ↦ (Subtype.val ⁻¹' f.colorClass c : Set f.support)) := by
    intro c₁ c₂ hEq; obtain ⟨v, hv⟩ := f.surjective c₁
    exact Option.some.inj (hv.symm.trans
      ((Set.ext_iff.mp hEq ⟨v, f.mem_support_of_eq_some hv⟩).mp hv))
  rw [QuorumColoring.card_def, parts_toQuorumColoring, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ]

/-- Reindex the color type of a sub-quorum coloring along an equivalence `e : α ≃ β`. -/
def reindex (e : α ≃ β) (f : SubQuorumColoring G α) : SubQuorumColoring G β where
  toFun v := (f v).map e
  surjective b := let ⟨v, hv⟩ := f.surjective (e.symm b); ⟨v, by simp [hv]⟩
  quorum v b hvb := by
    cases hfv : f v with
    | none => simp [hfv] at hvb
    | some c =>
      have hcb : e c = b := Option.some.inj (by simpa [hfv] using hvb); subst hcb
      have hsupp : {u | ((f u).map e).isSome} = {u | (f u).isSome} := by ext u; simp
      have hcls : {u | (f u).map e = some (e c)} = {u | f u = some c} := by
        ext u; cases f u <;> simp [e.injective.eq_iff]
      rw [hsupp, hcls]; exact f.quorum v c hfv

@[simp] lemma reindex_apply (e : α ≃ β) (f : SubQuorumColoring G α) (v : V) :
    f.reindex e v = (f v).map e := by rfl

@[simp] lemma support_reindex (e : α ≃ β) (f : SubQuorumColoring G α) :
    (f.reindex e).support = f.support := by ext v; simp [support]

@[simp] lemma colorClass_reindex (e : α ≃ β) (f : SubQuorumColoring G α) (b : β) :
    (f.reindex e).colorClass b = f.colorClass (e.symm b) := by
  ext v; simp only [mem_colorClass_iff, reindex_apply]; cases f v <;> simp [Equiv.eq_symm_apply]

/-- Transport a sub-quorum coloring along a graph isomorphism `e : G ≃g H`. -/
def map (e : G ≃g H) (f : SubQuorumColoring G α) : SubQuorumColoring H α where
  toFun w := f (e.symm w)
  surjective c := let ⟨v, hv⟩ := f.surjective c; ⟨e v, by simp [hv]⟩
  quorum w c hwc := by
    have hpre (P : Option α → Prop) : H.closedNeighborSet w ∩ {u | P (f (e.symm u))} =
        e '' (G.closedNeighborSet (e.symm w) ∩ {u | P (f u)}) := by
      rw [Set.image_inter e.injective, e.image_closedNeighborSet, e.apply_symm_apply]
      ext u; refine ⟨fun ⟨hN, hu⟩ ↦ ⟨hN, e.symm u, hu, e.apply_symm_apply u⟩, ?_⟩
      rintro ⟨hN, x, hx, rfl⟩; exact ⟨hN, by simpa using hx⟩
    rw [hpre (fun o ↦ o.isSome), hpre (fun o ↦ o = some c),
      e.injective.encard_image, e.injective.encard_image]
    exact f.quorum (e.symm w) c hwc

@[simp] lemma map_apply (e : G ≃g H) (f : SubQuorumColoring G α) (w : W) :
    f.map e w = f (e.symm w) := by rfl

@[simp] lemma support_map (e : G ≃g H) (f : SubQuorumColoring G α) :
    (f.map e).support = e '' f.support := by
  ext w; simp only [mem_support_iff, map_apply, Set.mem_image]
  exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩, fun ⟨v, hv, h⟩ ↦ h ▸ by simpa using hv⟩

/-- Extend a sub-quorum coloring of an induced subgraph `G.induce S` to all of `G` by assigning
`none` outside `S`. -/
noncomputable def liftInduce {S : Set V} (f : SubQuorumColoring (G.induce S) α) :
    SubQuorumColoring G α where
  toFun v := by classical exact if hv : v ∈ S then f ⟨v, hv⟩ else none
  surjective c := by classical obtain ⟨⟨v, hv⟩, hfv⟩ := f.surjective c; exact ⟨v, by simp [hv, hfv]⟩
  quorum v c hvc := by
    classical
    by_cases hv : v ∈ S
    · have hfv : f ⟨v, hv⟩ = some c := by simpa [hv] using hvc
      have himg (P : Option α → Prop) (hnone : ¬ P none) :
          G.closedNeighborSet v ∩ {u | P (if hu : u ∈ S then f ⟨u, hu⟩ else none)} =
          Subtype.val '' ((G.induce S).closedNeighborSet ⟨v, hv⟩ ∩ {u : S | P (f u)}) := by
        rw [Set.image_inter Subtype.val_injective, image_val_closedNeighborSet_induce]; ext u
        by_cases hu : u ∈ S
        · exact ⟨fun ⟨hN, hP⟩ ↦ ⟨⟨hN, hu⟩, ⟨⟨u, hu⟩, by simpa [hu] using hP, rfl⟩⟩,
            fun ⟨⟨hN, _⟩, ⟨w, hw, hEq⟩⟩ ↦ ⟨hN, by
              have : w = ⟨u, hu⟩ := Subtype.ext hEq; subst this; simpa [hu] using hw⟩⟩
        · exact ⟨fun ⟨_, hP⟩ ↦ absurd (by simpa [hu] using hP) hnone,
            fun ⟨⟨_, hS⟩, _⟩ ↦ (hu hS).elim⟩
      rw [himg (fun o ↦ o.isSome) (by simp), himg (fun o ↦ o = some c) (by simp),
        Subtype.val_injective.encard_image, Subtype.val_injective.encard_image]
      exact f.quorum ⟨v, hv⟩ c hfv
    · simp [hv] at hvc

@[simp] lemma liftInduce_apply_of_mem {S : Set V} (f : SubQuorumColoring (G.induce S) α)
    {v : V} (hv : v ∈ S) : f.liftInduce v = f ⟨v, hv⟩ := by classical simp [liftInduce, hv]

@[simp] lemma liftInduce_apply_of_notMem {S : Set V} (f : SubQuorumColoring (G.induce S) α)
    {v : V} (hv : v ∉ S) : f.liftInduce v = none := by classical simp [liftInduce, hv]

lemma support_liftInduce {S : Set V} (f : SubQuorumColoring (G.induce S) α) :
    f.liftInduce.support = Subtype.val '' f.support := by
  ext v; by_cases hv : v ∈ S <;> simp [hv]

/-- Restrict a sub-quorum coloring `f` of `G` whose colored support lies inside `S` to a
sub-quorum coloring of `G.induce S`. -/
def restrictInduce (f : SubQuorumColoring G α) {S : Set V} (hS : f.support ⊆ S) :
    SubQuorumColoring (G.induce S) α where
  toFun x := f x.1
  surjective c := let ⟨v, hv⟩ := f.surjective c; ⟨⟨v, hS (f.mem_support_of_eq_some hv)⟩, hv⟩
  quorum x c hxc := by
    have himg (P : Option α → Prop) (hsub : ∀ u, P (f u) → u ∈ S) :
        Subtype.val '' ((G.induce S).closedNeighborSet x ∩ {u : S | P (f u.1)}) =
        G.closedNeighborSet x.1 ∩ {u | P (f u)} := by
      rw [Set.image_inter Subtype.val_injective, image_val_closedNeighborSet_induce]; ext u
      exact ⟨fun ⟨⟨hN, _⟩, ⟨_, hw, hEq⟩⟩ ↦ ⟨hN, hEq ▸ hw⟩,
        fun ⟨hN, hP⟩ ↦ ⟨⟨hN, hsub u hP⟩, ⟨⟨u, hsub u hP⟩, hP, rfl⟩⟩⟩
    rw [← Subtype.val_injective.encard_image, ← Subtype.val_injective.encard_image,
      himg (fun o ↦ o.isSome) (fun _ h ↦ hS h),
      himg (fun o ↦ o = some c) (fun _ h ↦ hS (f.mem_support_of_eq_some h))]
    exact f.quorum x.1 c hxc

@[simp] lemma restrictInduce_apply (f : SubQuorumColoring G α) {S : Set V} (hS : f.support ⊆ S)
    (x : S) : f.restrictInduce hS x = f x.1 := by rfl

/-- The empty sub-quorum coloring (no colored vertices, color type `Fin 0`). -/
def empty (G : SimpleGraph V) : SubQuorumColoring G (Fin 0) where
  toFun _ := none; surjective c := Fin.elim0 c; quorum _ c := Fin.elim0 c

@[simp] lemma empty_apply (G : SimpleGraph V) (v : V) : empty G v = none := by rfl

@[simp] lemma support_empty (G : SimpleGraph V) : (empty G).support = ∅ := by
  ext v; simp [support]

/-- Disjoint sum of sub-quorum colorings on `G ⊕g H`. -/
def sum (f : SubQuorumColoring G α) (g : SubQuorumColoring H β) :
    SubQuorumColoring (G ⊕g H) (α ⊕ β) where
  toFun := Sum.elim (fun v ↦ (f v).map Sum.inl) (fun w ↦ (g w).map Sum.inr)
  surjective c := by
    rcases c with a | b
    · obtain ⟨v, hv⟩ := f.surjective a; exact ⟨.inl v, by simp [hv]⟩
    · obtain ⟨w, hw⟩ := g.surjective b; exact ⟨.inr w, by simp [hw]⟩
  quorum x c hxc := by
    let h := Sum.elim (fun v ↦ (f v).map Sum.inl) (fun w ↦ (g w).map Sum.inr)
    rcases x with v | w
    · cases hfv : f v with
      | none => simp [hfv] at hxc
      | some a =>
        have hc : Sum.inl a = c := Option.some.inj (by simpa [hfv] using hxc); subst hc
        have hs : (G ⊕g H).closedNeighborSet (.inl v) ∩ {u | (h u).isSome} =
            Sum.inl '' (G.closedNeighborSet v ∩ f.support) := by
          rw [closedNeighborSet_sum_inl]; ext (u | u) <;> simp [h, support]
        have hcls : (G ⊕g H).closedNeighborSet (.inl v) ∩ {u | h u = some (.inl a)} =
            Sum.inl '' (G.closedNeighborSet v ∩ f.colorClass a) := by
          rw [closedNeighborSet_sum_inl]; ext (u | u)
          · cases hfu : f u <;> simp [h, colorClass, hfu]
          · simp [h]
        change ((G ⊕g H).closedNeighborSet (.inl v) ∩ {u | (h u).isSome}).encard ≤
          2 * ((G ⊕g H).closedNeighborSet (.inl v) ∩ {u | h u = some (.inl a)}).encard
        rw [hs, hcls, Sum.inl_injective.encard_image, Sum.inl_injective.encard_image]
        exact f.quorum v a hfv
    · cases hgw : g w with
      | none => simp [hgw] at hxc
      | some b =>
        have hc : Sum.inr b = c := Option.some.inj (by simpa [hgw] using hxc); subst hc
        have hs : (G ⊕g H).closedNeighborSet (.inr w) ∩ {u | (h u).isSome} =
            Sum.inr '' (H.closedNeighborSet w ∩ g.support) := by
          rw [closedNeighborSet_sum_inr]; ext (u | u) <;> simp [h, support]
        have hcls : (G ⊕g H).closedNeighborSet (.inr w) ∩ {u | h u = some (.inr b)} =
            Sum.inr '' (H.closedNeighborSet w ∩ g.colorClass b) := by
          rw [closedNeighborSet_sum_inr]; ext (u | u)
          · simp [h]
          · cases hgu : g u <;> simp [h, colorClass, hgu]
        change ((G ⊕g H).closedNeighborSet (.inr w) ∩ {u | (h u).isSome}).encard ≤
          2 * ((G ⊕g H).closedNeighborSet (.inr w) ∩ {u | h u = some (.inr b)}).encard
        rw [hs, hcls, Sum.inr_injective.encard_image, Sum.inr_injective.encard_image]
        exact g.quorum w b hgw

@[simp] lemma sum_apply_inl (f : SubQuorumColoring G α) (g : SubQuorumColoring H β) (v : V) :
    f.sum g (.inl v) = (f v).map Sum.inl := by rfl

@[simp] lemma sum_apply_inr (f : SubQuorumColoring G α) (g : SubQuorumColoring H β) (w : W) :
    f.sum g (.inr w) = (g w).map Sum.inr := by rfl

end SubQuorumColoring

/-- View a total quorum coloring `π : QuorumColoring G` as a total sub-quorum coloring with color
type `π.parts`. -/
noncomputable def QuorumColoring.toSubQuorumColoring {G : SimpleGraph V} (π : QuorumColoring G) :
    SubQuorumColoring G π.parts where
  toFun v := some ⟨π.classOf v, π.classOf_mem v⟩
  surjective S := let ⟨v, hv⟩ := π.nonempty_of_mem S.1 S.2
    ⟨v, by congr 1; exact Subtype.ext (π.classOf_eq_of_mem S.2 hv)⟩
  quorum v S hS := by
    have hEq : π.classOf v = S.1 := congrArg Subtype.val (Option.some.inj hS)
    have hsupp : {u : V | (some (⟨π.classOf u, π.classOf_mem u⟩ : π.parts)).isSome} = Set.univ :=
      by ext u; simp
    have hcls : {u : V | (some ⟨π.classOf u, π.classOf_mem u⟩ : Option π.parts) = some S} =
        S.1 := by
      ext u; simp only [Set.mem_ofPred_eq, Option.some.injEq, Subtype.ext_iff]
      rw [← hEq, ← π.mem_classOf_iff]
    rw [hsupp, Set.inter_univ, hcls, ← hEq]; exact (π.isQuorumVertex_classOf v).encard_le

@[simp] lemma QuorumColoring.toSubQuorumColoring_apply {G : SimpleGraph V} (π : QuorumColoring G)
    (v : V) : π.toSubQuorumColoring v = some ⟨π.classOf v, π.classOf_mem v⟩ := by rfl

@[simp] lemma QuorumColoring.support_toSubQuorumColoring {G : SimpleGraph V}
    (π : QuorumColoring G) : π.toSubQuorumColoring.support = Set.univ := by
  ext v; simp [SubQuorumColoring.support]

/-- Every `2`-independent set `S` of `G` yields a sub-quorum coloring of `G` with color type `S`
by assigning each vertex of `S` its own distinct color and leaving `Sᶜ` uncolored. -/
noncomputable def IsDegKIndepSet.singletonSubQuorumColoring {G : SimpleGraph V} {S : Set V}
    (hS : IsDegKIndepSet G 2 S) : SubQuorumColoring G S where
  toFun v := by classical exact if hv : v ∈ S then some ⟨v, hv⟩ else none
  surjective c := by classical exact ⟨c.1, by simp [c.2]⟩
  quorum v c hvc := by
    classical
    by_cases hv : v ∈ S
    · have hcv : c = ⟨v, hv⟩ := (Option.some.inj (by simpa [hv] using hvc)).symm; subst hcv
      have hsupp : {u | (if hu : u ∈ S then some (⟨u, hu⟩ : S) else none).isSome} = S := by
        ext u; by_cases hu : u ∈ S <;> simp [hu]
      have hcls : {u | (if hu : u ∈ S then some (⟨u, hu⟩ : S) else none) = some ⟨v, hv⟩} =
          {v} := by
        ext u; by_cases hu : u ∈ S
        · simp [hu, Subtype.ext_iff]
        · have hne : u ≠ v := fun h ↦ hu (h ▸ hv); simp [hu, hne]
      rw [hsupp, hcls]
      refine isQuorum_of_encard_diff_le_one G (S := {v}) (T := S) rfl
        (Set.singleton_subset_iff.mpr hv) ?_
      have hdiff : (G.closedNeighborSet v ∩ S) \ {v} = G.neighborSet v ∩ S := by
        ext u; simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_closedNeighborSet,
          Set.mem_singleton_iff, mem_neighborSet]
        exact ⟨fun ⟨⟨hN, hu⟩, hne⟩ ↦ ⟨hN.resolve_left hne, hu⟩,
          fun ⟨hadj, hu⟩ ↦ ⟨⟨Or.inr hadj, hu⟩, hadj.ne'⟩⟩
      rw [hdiff]; exact (isDegKIndepSet_two_iff G S).mp hS v hv
    · simp [hv] at hvc

@[simp] lemma IsDegKIndepSet.singletonSubQuorumColoring_apply_of_mem {G : SimpleGraph V}
    {S : Set V} (hS : IsDegKIndepSet G 2 S) {v : V} (hv : v ∈ S) :
    hS.singletonSubQuorumColoring v = some ⟨v, hv⟩ := by
  classical simp [singletonSubQuorumColoring, hv]

@[simp] lemma IsDegKIndepSet.singletonSubQuorumColoring_apply_of_notMem {G : SimpleGraph V}
    {S : Set V} (hS : IsDegKIndepSet G 2 S) {v : V} (hv : v ∉ S) :
    hS.singletonSubQuorumColoring v = none := by
  classical simp [singletonSubQuorumColoring, hv]

@[simp] lemma IsDegKIndepSet.support_singletonSubQuorumColoring {G : SimpleGraph V} {S : Set V}
    (hS : IsDegKIndepSet G 2 S) : hS.singletonSubQuorumColoring.support = S := by
  ext v; by_cases hv : v ∈ S <;> simp [SubQuorumColoring.support, hv]

end SubQuorumDef

/-! ### 2. The Sub-Quorum Coloring Number and Optimality -/

section SubQuorumColoringNum

variable {V W α : Type*}

/-- The **sub-quorum coloring number** $\psi_{sq}(G)$ of a simple graph `G`: the supremum of
numbers `ℓ` for which `G` admits a sub-quorum coloring onto `Fin ℓ`. -/
@[expose] noncomputable def subQuorumColoringNum (G : SimpleGraph V) : ℕ :=
  sSup {ℓ | Nonempty (SubQuorumColoring G (Fin ℓ))}

lemma subQuorumColoringNum_def (G : SimpleGraph V) :
    subQuorumColoringNum G = sSup {ℓ | Nonempty (SubQuorumColoring G (Fin ℓ))} := rfl

/-- A sub-quorum coloring `f` of `G` is **maximum** (a **$\psi_{sq}$-coloring**) if it has
finitely many color classes and achieves `subQuorumColoringNum G`. Equivalently, `Finite α` and
`Nat.card α = subQuorumColoringNum G` (see `isMaxSubQuorumColoring_iff`). -/
@[expose] def IsMaxSubQuorumColoring (G : SimpleGraph V) (f : SubQuorumColoring G α) : Prop :=
  f.classes.Finite ∧ f.classes.ncard = subQuorumColoringNum G

lemma isMaxSubQuorumColoring_def (G : SimpleGraph V) (f : SubQuorumColoring G α) :
    IsMaxSubQuorumColoring G f = (f.classes.Finite ∧ f.classes.ncard = subQuorumColoringNum G) :=
  rfl

@[grind =]
lemma isMaxSubQuorumColoring_iff (G : SimpleGraph V) (f : SubQuorumColoring G α) :
    IsMaxSubQuorumColoring G f ↔ Finite α ∧ Nat.card α = subQuorumColoringNum G := by
  rw [isMaxSubQuorumColoring_def, f.classes_finite_iff, f.ncard_classes]

private lemma nonempty_setOf_subQuorumColoring (G : SimpleGraph V) :
    {ℓ | Nonempty (SubQuorumColoring G (Fin ℓ))}.Nonempty := ⟨0, ⟨SubQuorumColoring.empty G⟩⟩

private lemma bddAbove_setOf_subQuorumColoring [Finite V] (G : SimpleGraph V) :
    BddAbove {ℓ | Nonempty (SubQuorumColoring G (Fin ℓ))} :=
  ⟨Nat.card V, fun _ ⟨f⟩ ↦ by simpa using f.natCard_le_natCard⟩

/-- On a finite vertex type, the color-type cardinality of any sub-quorum coloring is at most
`subQuorumColoringNum G`. -/
theorem SubQuorumColoring.natCard_le_subQuorumColoringNum [Finite V] {G : SimpleGraph V}
    (f : SubQuorumColoring G α) : Nat.card α ≤ subQuorumColoringNum G := by
  have : Finite α := f.finite_colorType
  exact le_csSup (bddAbove_setOf_subQuorumColoring G) ⟨f.reindex (Finite.equivFin α)⟩

/-- `Fintype.card` form of `SubQuorumColoring.natCard_le_subQuorumColoringNum`. -/
theorem SubQuorumColoring.card_le_subQuorumColoringNum [Finite V] [Fintype α]
    {G : SimpleGraph V} (f : SubQuorumColoring G α) :
    Fintype.card α ≤ subQuorumColoringNum G := by
  simpa [Nat.card_eq_fintype_card] using f.natCard_le_subQuorumColoringNum

lemma subQuorumColoringNum_le_of_forall {G : SimpleGraph V} {n : ℕ}
    (h : ∀ ℓ, SubQuorumColoring G (Fin ℓ) → ℓ ≤ n) : subQuorumColoringNum G ≤ n :=
  csSup_le' fun ℓ ⟨f⟩ ↦ h ℓ f

/-- Every finite graph admits a maximum sub-quorum coloring onto `Fin (subQuorumColoringNum G)`. -/
theorem exists_isMaxSubQuorumColoring [Finite V] (G : SimpleGraph V) :
    ∃ f : SubQuorumColoring G (Fin (subQuorumColoringNum G)), IsMaxSubQuorumColoring G f := by
  obtain ⟨f⟩ := Nat.sSup_mem (nonempty_setOf_subQuorumColoring G)
    (bddAbove_setOf_subQuorumColoring G)
  exact ⟨f, (isMaxSubQuorumColoring_iff G f).mpr ⟨inferInstance, Nat.card_fin _⟩⟩

/-- A chosen maximum sub-quorum coloring of a finite graph `G`. -/
noncomputable def maxSubQuorumColoring [Finite V] (G : SimpleGraph V) :
    SubQuorumColoring G (Fin (subQuorumColoringNum G)) :=
  (exists_isMaxSubQuorumColoring G).choose

lemma isMaxSubQuorumColoring_maxSubQuorumColoring [Finite V] (G : SimpleGraph V) :
    IsMaxSubQuorumColoring G (maxSubQuorumColoring G) :=
  (exists_isMaxSubQuorumColoring G).choose_spec

/-- On any finite graph, $\psi_{sq}(G) \le |V|$ (via `Nat.card`). -/
theorem subQuorumColoringNum_le_natCard [Finite V] (G : SimpleGraph V) :
    subQuorumColoringNum G ≤ Nat.card V :=
  subQuorumColoringNum_le_of_forall fun _ f ↦ by simpa using f.natCard_le_natCard

/-- On any finite graph, $\psi_{sq}(G) \le |V|$ (via `Fintype.card`). -/
theorem subQuorumColoringNum_le_card [Fintype V] (G : SimpleGraph V) :
    subQuorumColoringNum G ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using subQuorumColoringNum_le_natCard G

/-- The sub-quorum coloring number of an empty graph is `0`. -/
@[simp] theorem subQuorumColoringNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    subQuorumColoringNum G = 0 :=
  Nat.eq_zero_of_le_zero <| subQuorumColoringNum_le_of_forall fun _ f ↦ by
    by_contra h; obtain ⟨v, _⟩ := f.surjective ⟨0, by omega⟩; exact isEmptyElim v

/-- Graph isomorphisms preserve the sub-quorum coloring number unconditionally. -/
theorem Iso.subQuorumColoringNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    subQuorumColoringNum G = subQuorumColoringNum H := by
  rw [subQuorumColoringNum_def, subQuorumColoringNum_def]; congr 1; ext ℓ
  exact ⟨fun ⟨f⟩ ↦ ⟨f.map e⟩, fun ⟨g⟩ ↦ ⟨g.map e.symm⟩⟩

end SubQuorumColoringNum

/-! ### 3. Variational Characterizations, Comparison Bounds, Additivity, and Connectedness -/

section CoreTheorems

variable {V W α : Type*}

/-- For every subset `S ⊆ V`, $\psi_q(G[S]) \le \psi_{sq}(G)$. -/
theorem quorumColoringNum_induce_le_subQuorumColoringNum [Finite V] (G : SimpleGraph V)
    (S : Set V) : quorumColoringNum (G.induce S) ≤ subQuorumColoringNum G := by
  have hle := (maxQuorumColoring (G.induce S)).toSubQuorumColoring.liftInduce
    |>.natCard_le_subQuorumColoringNum
  rwa [Nat.card_coe_set_eq, ← QuorumColoring.card_def, card_maxQuorumColoring (G.induce S)] at hle

/-- If `f` is a maximum sub-quorum coloring of a finite graph `G`, then `f.toQuorumColoring` is a
maximum quorum coloring of `f.associatedSubgraph = G.induce f.support`. -/
theorem isMaxQuorumColoring_toQuorumColoring [Finite V] {G : SimpleGraph V}
    {f : SubQuorumColoring G α} (hf : IsMaxSubQuorumColoring G f) :
    IsMaxQuorumColoring f.associatedSubgraph f.toQuorumColoring := by
  have hcard : Nat.card α = subQuorumColoringNum G := ((isMaxSubQuorumColoring_iff G f).mp hf).2
  refine ⟨f.toQuorumColoring.parts_finite, le_antisymm f.toQuorumColoring.card_le_quorumColoringNum
    ?_⟩
  calc quorumColoringNum f.associatedSubgraph
      ≤ subQuorumColoringNum G := quorumColoringNum_induce_le_subQuorumColoringNum G f.support
    _ = Nat.card α := hcard.symm
    _ = f.toQuorumColoring.card := f.card_toQuorumColoring.symm

/-- For any maximum sub-quorum coloring `f` of a finite graph `G`,
$\psi_q(G[\mathrm{supp}(f)]) = \psi_{sq}(G)$. -/
theorem quorumColoringNum_induce_support_of_isMaxSubQuorumColoring [Finite V] {G : SimpleGraph V}
    {f : SubQuorumColoring G α} (hf : IsMaxSubQuorumColoring G f) :
    quorumColoringNum (G.induce f.support) = subQuorumColoringNum G := by
  have hmax := isMaxQuorumColoring_toQuorumColoring hf
  rw [← ((isMaxSubQuorumColoring_iff G f).mp hf).2, ← f.card_toQuorumColoring]; exact hmax.2.symm

/-- `subQuorumColoringNum G` is the greatest element of
`{quorumColoringNum (G.induce S) | S ⊆ V}`. -/
theorem isGreatest_range_quorumColoringNum_induce [Finite V] (G : SimpleGraph V) :
    IsGreatest (Set.range fun S : Set V ↦ quorumColoringNum (G.induce S))
      (subQuorumColoringNum G) :=
  ⟨⟨(maxSubQuorumColoring G).support,
      quorumColoringNum_induce_support_of_isMaxSubQuorumColoring
        (isMaxSubQuorumColoring_maxSubQuorumColoring G)⟩,
    fun _ ⟨S, hS⟩ ↦ hS ▸ quorumColoringNum_induce_le_subQuorumColoringNum G S⟩

/-- Variational characterization: $\psi_{sq}(G) = \sup_{S \subseteq V(G)} \psi_q(G[S])$. -/
theorem subQuorumColoringNum_eq_sSup_quorumColoringNum_induce [Finite V] (G : SimpleGraph V) :
    subQuorumColoringNum G = sSup (Set.range fun S : Set V ↦ quorumColoringNum (G.induce S)) :=
  (isGreatest_range_quorumColoringNum_induce G).csSup_eq.symm

/-- Finite-maximum form: $\psi_{sq}(G) = \max_{S \subseteq V(G)} \psi_q(G[S])$. -/
theorem sup_univ_quorumColoringNum_induce [Fintype V] (G : SimpleGraph V) :
    Finset.univ.sup (fun S : Finset V ↦ quorumColoringNum (G.induce (S : Set V))) =
      subQuorumColoringNum G := by
  classical
  refine le_antisymm
    (Finset.sup_le fun S _ ↦ quorumColoringNum_induce_le_subQuorumColoringNum G _) ?_
  let S : Finset V := (Set.toFinite (maxSubQuorumColoring G).support).toFinset
  have heq : quorumColoringNum (G.induce (S : Set V)) = subQuorumColoringNum G :=
    (Set.Finite.coe_toFinset _).symm ▸ quorumColoringNum_induce_support_of_isMaxSubQuorumColoring
      (isMaxSubQuorumColoring_maxSubQuorumColoring G)
  exact heq ▸ Finset.le_sup (f := fun T : Finset V ↦ quorumColoringNum (G.induce (T : Set V)))
    (Finset.mem_univ S)

/-- Induced-subgraph monotonicity: $\psi_{sq}(G[S]) \le \psi_{sq}(G)$. -/
theorem subQuorumColoringNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    subQuorumColoringNum (G.induce S) ≤ subQuorumColoringNum G :=
  subQuorumColoringNum_le_of_forall fun _ f ↦ by
    simpa using f.liftInduce.natCard_le_subQuorumColoringNum

/-- Inducing on `Set.univ` preserves `subQuorumColoringNum` unconditionally. -/
theorem subQuorumColoringNum_induce_univ (G : SimpleGraph V) :
    subQuorumColoringNum (G.induce Set.univ) = subQuorumColoringNum G :=
  Iso.subQuorumColoringNum_eq (induceUnivIso G)

/-- `subQuorumColoringNum G` is the greatest element of
`{subQuorumColoringNum (G.induce S) | S ⊆ V}`. -/
theorem isGreatest_range_subQuorumColoringNum_induce [Finite V] (G : SimpleGraph V) :
    IsGreatest (Set.range fun S : Set V ↦ subQuorumColoringNum (G.induce S))
      (subQuorumColoringNum G) :=
  ⟨⟨Set.univ, subQuorumColoringNum_induce_univ G⟩,
    fun _ ⟨S, hS⟩ ↦ hS ▸ subQuorumColoringNum_induce_le G S⟩

/-- Self-variational characterization: $\psi_{sq}(G) = \sup_{S \subseteq V(G)} \psi_{sq}(G[S])$. -/
theorem subQuorumColoringNum_eq_sSup_subQuorumColoringNum_induce [Finite V] (G : SimpleGraph V) :
    subQuorumColoringNum G = sSup (Set.range fun S : Set V ↦ subQuorumColoringNum (G.induce S)) :=
  (isGreatest_range_subQuorumColoringNum_induce G).csSup_eq.symm

/-- Finite-maximum form: $\psi_{sq}(G) = \max_{S \subseteq V(G)} \psi_{sq}(G[S])$. -/
theorem sup_univ_subQuorumColoringNum_induce [Fintype V] (G : SimpleGraph V) :
    Finset.univ.sup (fun S : Finset V ↦ subQuorumColoringNum (G.induce (S : Set V))) =
      subQuorumColoringNum G := by
  refine le_antisymm (Finset.sup_le fun S _ ↦ subQuorumColoringNum_induce_le G _) ?_
  have heq : subQuorumColoringNum (G.induce ((Finset.univ : Finset V) : Set V)) =
      subQuorumColoringNum G := by rw [Finset.coe_univ, subQuorumColoringNum_induce_univ]
  exact heq ▸ Finset.le_sup (f := fun T : Finset V ↦ subQuorumColoringNum (G.induce (T : Set V)))
    (Finset.mem_univ Finset.univ)

/-- Comparison bound: $\psi_q(G) \le \psi_{sq}(G)$. -/
theorem quorumColoringNum_le_subQuorumColoringNum [Finite V] (G : SimpleGraph V) :
    quorumColoringNum G ≤ subQuorumColoringNum G := by
  have hle := quorumColoringNum_induce_le_subQuorumColoringNum G Set.univ
  rwa [Iso.quorumColoringNum_eq (induceUnivIso G)] at hle

/-- Comparison bound: $\beta_2(G) \le \psi_{sq}(G)$. -/
theorem degKIndepNum_two_le_subQuorumColoringNum [Finite V] (G : SimpleGraph V) :
    degKIndepNum G 2 ≤ subQuorumColoringNum G := by
  obtain ⟨s, hs, hcard⟩ := exists_isNDegKIndepSet_degKIndepNum G 2
  have hle := hs.singletonSubQuorumColoring.natCard_le_subQuorumColoringNum
  rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard] at hle

/-- Comparison bound: $\beta_1(G) \le \psi_{sq}(G)$. -/
theorem indepNum_le_subQuorumColoringNum [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ subQuorumColoringNum G :=
  (indepNum_le_degKIndepNum_two G).trans (degKIndepNum_two_le_subQuorumColoringNum G)

/-- Combined lower bound: $\max\{\psi_q(G), \beta_2(G)\} \le \psi_{sq}(G)$. -/
theorem max_quorumColoringNum_degKIndepNum_two_le_subQuorumColoringNum [Finite V]
    (G : SimpleGraph V) : max (quorumColoringNum G) (degKIndepNum G 2) ≤ subQuorumColoringNum G :=
  max_le (quorumColoringNum_le_subQuorumColoringNum G) (degKIndepNum_two_le_subQuorumColoringNum G)

/-- The edgeless graph attains $\psi_{sq}(\bot) = |V|$ (via `Nat.card`). -/
theorem subQuorumColoringNum_bot_eq_natCard [Finite V] :
    subQuorumColoringNum (⊥ : SimpleGraph V) = Nat.card V :=
  le_antisymm (subQuorumColoringNum_le_natCard (⊥ : SimpleGraph V)) <|
    quorumColoringNum_bot_eq_natCard.symm.le.trans
      (quorumColoringNum_le_subQuorumColoringNum (⊥ : SimpleGraph V))

/-- The edgeless graph attains $\psi_{sq}(\bot) = |V|$ (via `Fintype.card`). -/
@[simp] theorem subQuorumColoringNum_bot [Fintype V] :
    subQuorumColoringNum (⊥ : SimpleGraph V) = Fintype.card V := by
  rw [subQuorumColoringNum_bot_eq_natCard, Nat.card_eq_fintype_card]

/-- The complement of the complete graph attains $\psi_{sq}(\overline{K_n}) = n$. -/
theorem subQuorumColoringNum_compl_top [Fintype V] :
    subQuorumColoringNum (⊤ : SimpleGraph V)ᶜ = Fintype.card V := by
  rw [compl_top, subQuorumColoringNum_bot]

/-- Exact evaluation on complete graphs: $\psi_{sq}(K_n) = \min(2, n)$. -/
@[simp] theorem subQuorumColoringNum_top [Fintype V] :
    subQuorumColoringNum (⊤ : SimpleGraph V) = min 2 (Fintype.card V) := by
  refine le_antisymm ?_
    (by simpa [degKIndepNum_top] using degKIndepNum_two_le_subQuorumColoringNum (⊤ : SimpleGraph V))
  refine le_min ?_ (subQuorumColoringNum_le_card (⊤ : SimpleGraph V))
  obtain ⟨f, hmax⟩ := exists_isMaxSubQuorumColoring (⊤ : SimpleGraph V)
  rw [← quorumColoringNum_induce_support_of_isMaxSubQuorumColoring hmax]
  have hiso : (⊤ : SimpleGraph V).induce f.support ≃g (⊤ : SimpleGraph f.support) :=
    { toFun := id, invFun := id, left_inv _ := rfl, right_inv _ := rfl,
      map_rel_iff' := by intro x y; simp [Subtype.ext_iff] }
  rw [Iso.quorumColoringNum_eq hiso]; classical
  rcases Nat.even_or_odd (Fintype.card f.support) with heven | hodd
  · by_cases hpos : 0 < Fintype.card f.support
    · rw [quorumColoringNum_top_of_even heven hpos]
    · have : IsEmpty f.support := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hpos); simp
  · rw [quorumColoringNum_top_of_odd hodd]; decide

/-- An induced subgraph of a disjoint sum splits as the disjoint sum of induced subgraphs on the
left and right preimages. -/
def induceSumIso (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G ⊕g H).induce S ≃g (G.induce (Sum.inl ⁻¹' S)) ⊕g (H.induce (Sum.inr ⁻¹' S)) where
  toFun | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩ | ⟨.inr w, hw⟩ => .inr ⟨w, hw⟩
  invFun | .inl ⟨v, hv⟩ => ⟨.inl v, hv⟩ | .inr ⟨w, hw⟩ => ⟨.inr w, hw⟩
  left_inv x := by rcases x with ⟨v | w, hx⟩ <;> rfl
  right_inv x := by rcases x with ⟨v, hv⟩ | ⟨w, hw⟩ <;> rfl
  map_rel_iff' := by rintro ⟨u | u, hu⟩ ⟨v | v, hv⟩ <;> simp

section InduceSumIsoLemmas
variable (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W))
@[simp] lemma induceSumIso_inl {v : V} (hv : .inl v ∈ S) :
    induceSumIso G H S ⟨.inl v, hv⟩ = .inl ⟨v, hv⟩ := by rfl

@[simp] lemma induceSumIso_inr {w : W} (hw : .inr w ∈ S) :
    induceSumIso G H S ⟨.inr w, hw⟩ = .inr ⟨w, hw⟩ := by rfl

@[simp] lemma induceSumIso_symm_inl (u : (Sum.inl ⁻¹' S : Set V)) :
    (induceSumIso G H S).symm (.inl u) = ⟨.inl u.1, u.2⟩ := by rfl

@[simp] lemma induceSumIso_symm_inr (w : (Sum.inr ⁻¹' S : Set W)) :
    (induceSumIso G H S).symm (.inr w) = ⟨.inr w.1, w.2⟩ := by rfl
end InduceSumIsoLemmas

/-- Additivity of the sub-quorum coloring number over binary disjoint sums:
$\psi_{sq}(G \oplus H) = \psi_{sq}(G) + \psi_{sq}(H)$. -/
@[simp] theorem subQuorumColoringNum_sum [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    subQuorumColoringNum (G ⊕g H) = subQuorumColoringNum G + subQuorumColoringNum H := by
  refine le_antisymm ?_
    (by simpa [Nat.card_sum] using
      ((maxSubQuorumColoring G).sum (maxSubQuorumColoring H)).natCard_le_subQuorumColoringNum)
  obtain ⟨f, hmax⟩ := exists_isMaxSubQuorumColoring (G ⊕g H)
  rw [← quorumColoringNum_induce_support_of_isMaxSubQuorumColoring hmax,
    Iso.quorumColoringNum_eq (induceSumIso G H f.support), quorumColoringNum_sum]
  exact Nat.add_le_add (quorumColoringNum_induce_le_subQuorumColoringNum G _)
    (quorumColoringNum_induce_le_subQuorumColoringNum H _)

/-- Component-closed cut additivity: if no edge crosses between `A` and `Aᶜ`, then
$\psi_{sq}(G) = \psi_{sq}(G[A]) + \psi_{sq}(G[A^c])$. -/
theorem subQuorumColoringNum_eq_add_induce_compl [Finite V] (G : SimpleGraph V) (A : Set V)
    (hcut : ∀ u ∈ A, ∀ w ∈ Aᶜ, ¬ G.Adj u w) :
    subQuorumColoringNum G =
      subQuorumColoringNum (G.induce A) + subQuorumColoringNum (G.induce Aᶜ) := by
  rw [Iso.subQuorumColoringNum_eq (isoSumInduceCompl G A hcut), subQuorumColoringNum_sum]

/-- Additivity of the sub-quorum coloring number over finite indexed disjoint unions:
$\psi_{sq}(\bigsqcup_{i \in \iota} G_i) = \sum_{i \in \iota} \psi_{sq}(G_i)$. -/
theorem subQuorumColoringNum_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    subQuorumColoringNum (sigmaGraph G) = ∑ i : ι, subQuorumColoringNum (G i) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Finite (U i)] (H : ∀ i, SimpleGraph (U i)),
        subQuorumColoringNum (sigmaGraph H) = ∑ i : α, subQuorumColoringNum (H i))
    ?_ ?_ ?_ ι W G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := Iso.subQuorumColoringNum_eq
      (sigmaGraphCongrIso e fun i ↦ (_root_.SimpleGraph.Iso.refl : H (e i) ≃g H (e i)))
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro _ _ _; simp
  · intro α _ ih U _ H
    rw [Iso.subQuorumColoringNum_eq (sigmaGraphOptionIso H), subQuorumColoringNum_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

/-- Component additivity of the sub-quorum coloring number: for every finite graph `G`,
$\psi_{sq}(G) = \sum_{C \in \pi_0(G)} \psi_{sq}(G[C])$. -/
theorem subQuorumColoringNum_eq_sum_connectedComponent [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    subQuorumColoringNum G =
      ∑ c : G.ConnectedComponent, subQuorumColoringNum (G.induce c.supp) := by
  rw [Iso.subQuorumColoringNum_eq G.connectedComponentSigmaIso, subQuorumColoringNum_sigmaGraph]
  rfl

/-- Every color class of a maximum sub-quorum coloring of a finite graph `G` induces a connected
subgraph of `G`. -/
theorem IsMaxSubQuorumColoring.connected_induce_colorClass [Finite V] {G : SimpleGraph V}
    {f : SubQuorumColoring G α} (hf : IsMaxSubQuorumColoring G f) (c : α) :
    (G.induce (f.colorClass c)).Connected := by
  have hconn := (isMaxQuorumColoring_toQuorumColoring hf).connected_induce
    (⟨c, rfl⟩ : (Subtype.val ⁻¹' f.colorClass c : Set f.support) ∈ f.toQuorumColoring.parts)
  obtain ⟨v₀, hv₀⟩ := f.colorClass_nonempty c
  have : Nonempty (f.colorClass c) := ⟨⟨v₀, hv₀⟩⟩
  let e : f.associatedSubgraph.induce (Subtype.val ⁻¹' f.colorClass c) ≃g
      G.induce (f.colorClass c) :=
    { toFun x := ⟨x.1.1, x.2⟩, invFun y := ⟨⟨y.1, f.colorClass_subset_support c y.2⟩, y.2⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_rel_iff' := Iff.rfl }
  exact ⟨fun u v ↦ by simpa using (hconn.preconnected (e.symm u) (e.symm v)).map e.toHom⟩

/-- Every set in `f.classes` for a maximum sub-quorum coloring `f` induces a connected subgraph. -/
theorem IsMaxSubQuorumColoring.connected_induce_of_mem_classes [Finite V] {G : SimpleGraph V}
    {f : SubQuorumColoring G α} (hf : IsMaxSubQuorumColoring G f) {S : Set V}
    (hS : S ∈ f.classes) : (G.induce S).Connected := by
  obtain ⟨c, rfl⟩ := hS; exact hf.connected_induce_colorClass c

end CoreTheorems

/-! ### 4. Decoloring and Separator Reduction Toolkit -/

section DecoloringAndSeparator

variable {V α : Type*} {G : SimpleGraph V}

namespace SubQuorumColoring

/-- The set of colors assigned by `f` to at least one vertex of `U`. -/
@[expose] def colorsUsedOn (f : SubQuorumColoring G α) (U : Set V) : Set α :=
  {c | ∃ v ∈ U, f v = some c}

lemma colorsUsedOn_def (f : SubQuorumColoring G α) (U : Set V) :
    f.colorsUsedOn U = {c | ∃ v ∈ U, f v = some c} := rfl

@[grind =] lemma mem_colorsUsedOn_iff (f : SubQuorumColoring G α) {U : Set V} {c : α} :
    c ∈ f.colorsUsedOn U ↔ ∃ v ∈ U, f v = some c := Iff.rfl

@[simp] lemma colorsUsedOn_empty (f : SubQuorumColoring G α) : f.colorsUsedOn ∅ = ∅ := by
  ext; simp [mem_colorsUsedOn_iff]

@[simp] lemma colorsUsedOn_univ (f : SubQuorumColoring G α) :
    f.colorsUsedOn Set.univ = Set.univ := by
  ext c; simp only [mem_colorsUsedOn_iff, Set.mem_univ, true_and, iff_true]; exact f.surjective c

lemma colorsUsedOn_mono (f : SubQuorumColoring G α) {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    f.colorsUsedOn U₁ ⊆ f.colorsUsedOn U₂ := fun _ ⟨v, hv, hfv⟩ ↦ ⟨v, h hv, hfv⟩

lemma colorsUsedOn_union (f : SubQuorumColoring G α) (U₁ U₂ : Set V) :
    f.colorsUsedOn (U₁ ∪ U₂) = f.colorsUsedOn U₁ ∪ f.colorsUsedOn U₂ := by
  ext c; simp only [mem_colorsUsedOn_iff, Set.mem_union]
  exact ⟨fun ⟨v, hv, hfv⟩ ↦ hv.imp (fun h ↦ ⟨v, h, hfv⟩) fun h ↦ ⟨v, h, hfv⟩,
    fun h ↦ h.elim (fun ⟨v, hv, hfv⟩ ↦ ⟨v, Or.inl hv, hfv⟩)
      fun ⟨v, hv, hfv⟩ ↦ ⟨v, Or.inr hv, hfv⟩⟩

lemma colorsUsedOn_iUnion {ι : Type*} (f : SubQuorumColoring G α) (U : ι → Set V) :
    f.colorsUsedOn (⋃ i, U i) = ⋃ i, f.colorsUsedOn (U i) := by
  ext c; simp only [mem_colorsUsedOn_iff, Set.mem_iUnion]
  exact ⟨fun ⟨v, ⟨i, hv⟩, hfv⟩ ↦ ⟨i, v, hv, hfv⟩, fun ⟨i, v, hv, hfv⟩ ↦ ⟨v, ⟨i, hv⟩, hfv⟩⟩

lemma colorsUsedOn_biUnion {ι : Type*} (f : SubQuorumColoring G α) (s : Set ι) (U : ι → Set V) :
    f.colorsUsedOn (⋃ i ∈ s, U i) = ⋃ i ∈ s, f.colorsUsedOn (U i) := by
  ext c; simp only [mem_colorsUsedOn_iff, Set.mem_iUnion]
  exact ⟨fun ⟨v, ⟨i, hi, hv⟩, hfv⟩ ↦ ⟨i, hi, v, hv, hfv⟩,
    fun ⟨i, hi, v, hv, hfv⟩ ↦ ⟨v, ⟨i, hi, hv⟩, hfv⟩⟩

lemma colorsUsedOn_insert_of_eq_none (f : SubQuorumColoring G α) {U : Set V} {v : V}
    (hv : f v = none) : f.colorsUsedOn (insert v U) = f.colorsUsedOn U := by
  ext c; simp only [mem_colorsUsedOn_iff, Set.mem_insert_iff]
  refine ⟨?_, fun ⟨u, hu, hfu⟩ ↦ ⟨u, Or.inr hu, hfu⟩⟩
  rintro ⟨u, rfl | hu, hfu⟩
  · simp [hv] at hfu
  · exact ⟨u, hu, hfu⟩

lemma colorsUsedOn_insert_of_eq_some (f : SubQuorumColoring G α) {U : Set V} {v : V} {c : α}
    (hv : f v = some c) : f.colorsUsedOn (insert v U) = insert c (f.colorsUsedOn U) := by
  ext d; simp only [mem_colorsUsedOn_iff, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl | hu, hfu⟩
    · exact Or.inl (Option.some.inj (hfu.symm.trans hv))
    · exact Or.inr ⟨u, hu, hfu⟩
  · rintro (rfl | ⟨u, hu, hfu⟩)
    · exact ⟨v, Or.inl rfl, hv⟩
    · exact ⟨u, Or.inr hu, hfu⟩

private lemma image_some_colorsUsedOn (f : SubQuorumColoring G α) (U : Set V) :
    Option.some '' f.colorsUsedOn U = f '' (U ∩ f.support) := by
  ext x; simp only [Set.mem_image, mem_colorsUsedOn_iff, Set.mem_inter_iff, mem_support_iff]
  refine ⟨by rintro ⟨c, ⟨v, hv, hfv⟩, rfl⟩; exact ⟨v, ⟨hv, f.mem_support_of_eq_some hfv⟩, hfv⟩, ?_⟩
  rintro ⟨v, ⟨hv, hsupp⟩, rfl⟩; obtain ⟨c, hfc⟩ := f.mem_support_iff_exists.mp hsupp
  exact ⟨c, ⟨v, hv, hfc⟩, hfc.symm⟩

/-- The number of colors used on `U` is at most the number of colored vertices in `U`. -/
theorem ncard_colorsUsedOn_le_ncard_inter_support [Finite V] (f : SubQuorumColoring G α)
    (U : Set V) : (f.colorsUsedOn U).ncard ≤ (U ∩ f.support).ncard := by
  rw [← Set.ncard_image_of_injective (f.colorsUsedOn U) (Option.some_injective α),
    f.image_some_colorsUsedOn U]
  exact Set.ncard_image_le (Set.toFinite _)

/-- The number of colors used on `U` is at most `U.ncard`. -/
theorem ncard_colorsUsedOn_le_ncard [Finite V] (f : SubQuorumColoring G α) (U : Set V) :
    (f.colorsUsedOn U).ncard ≤ U.ncard :=
  (f.ncard_colorsUsedOn_le_ncard_inter_support U).trans
    (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite U))

/-- Subadditivity of `(f.colorsUsedOn ·).ncard` under binary unions. -/
theorem ncard_colorsUsedOn_union_le (f : SubQuorumColoring G α) (U₁ U₂ : Set V) :
    (f.colorsUsedOn (U₁ ∪ U₂)).ncard ≤ (f.colorsUsedOn U₁).ncard + (f.colorsUsedOn U₂).ncard := by
  rw [f.colorsUsedOn_union]; exact Set.ncard_union_le _ _

/-- Pigeonhole color-class bound on a subset `U`: if `v ∈ U` has color `c`, then
$|f(U)| + |f^{-1}(c) \cap U| \le |U \cap \mathrm{supp}(f)| + 1$. -/
theorem ncard_colorsUsedOn_add_ncard_colorClass_inter_le [Finite V] (f : SubQuorumColoring G α)
    {U : Set V} {v : V} {c : α} (hv : v ∈ U) (hfc : f v = some c) :
    (f.colorsUsedOn U).ncard + (f.colorClass c ∩ U).ncard ≤ (U ∩ f.support).ncard + 1 := by
  have : Finite α := f.finite_colorType
  have hcU : c ∈ f.colorsUsedOn U := ⟨v, hv, hfc⟩
  have hsub : Option.some '' (f.colorsUsedOn U \ {c}) ⊆
      f '' ((U ∩ f.support) \ (f.colorClass c ∩ U)) := by
    rintro _ ⟨d, ⟨⟨u, hu, hfu⟩, hne⟩, rfl⟩
    refine ⟨u, ⟨⟨hu, f.mem_support_of_eq_some hfu⟩, fun ⟨hcu, _⟩ ↦
      hne (Option.some.inj (hfu.symm.trans hcu))⟩, hfu⟩
  have hdiff_le : (f.colorsUsedOn U \ {c}).ncard ≤
      ((U ∩ f.support) \ (f.colorClass c ∩ U)).ncard := by
    rw [← Set.ncard_image_of_injective _ (Option.some_injective α)]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have hcard_c := Set.ncard_sdiff_singleton_add_one hcU (Set.toFinite _)
  have hpart := Set.ncard_sdiff_add_ncard_of_subset
    (fun _ ⟨hcu, hu⟩ ↦ ⟨hu, f.colorClass_subset_support c hcu⟩ :
      f.colorClass c ∩ U ⊆ U ∩ f.support) (Set.toFinite _)
  omega

/-- **Local majority color-count bound**: if `f v = some c` and `G.closedNeighborSet v ⊆ U`, then
$|f(U)| + \lceil |N_G[v] \cap \mathrm{supp}(f)| / 2 \rceil \le |U \cap \mathrm{supp}(f)| + 1$. -/
theorem ncard_colorsUsedOn_le_sub_of_quorum [Finite V] (f : SubQuorumColoring G α)
    {U : Set V} {v : V} {c : α} (hfc : f v = some c) (hsub : G.closedNeighborSet v ⊆ U) :
    (f.colorsUsedOn U).ncard + ((G.closedNeighborSet v ∩ f.support).ncard + 1) / 2 ≤
      (U ∩ f.support).ncard + 1 := by
  have h1 := f.ncard_colorsUsedOn_add_ncard_colorClass_inter_le
    (hsub (G.self_mem_closedNeighborSet v)) hfc
  have h2 := f.ncard_closedNeighborSet_inter_support_le_two_mul hfc
  have h3 : (G.closedNeighborSet v ∩ f.colorClass c).ncard ≤ (f.colorClass c ∩ U).ncard :=
    Set.ncard_le_ncard (fun _ ⟨hN, hc⟩ ↦ ⟨hc, hsub hN⟩) (Set.toFinite _)
  omega

/-- Decolor every vertex whose color lies in `C : Set α`, keeping all remaining color classes
intact. Deleting whole color classes preserves the local quorum inequality. -/
noncomputable def decolorColors (f : SubQuorumColoring G α) (C : Set α) :
    SubQuorumColoring G (Cᶜ : Set α) where
  toFun v := by
    classical exact match f v with
    | none => none
    | some c => if hc : c ∈ C then none else some ⟨c, hc⟩
  surjective c := by
    classical obtain ⟨v, hv⟩ := f.surjective c.1; have hc : c.1 ∉ C := c.2
    exact ⟨v, by simp [hv, hc]⟩
  quorum v c hvc := by
    classical
    cases hfv : f v with
    | none => simp [hfv] at hvc
    | some a =>
      by_cases ha : a ∈ C
      · simp [hfv, ha] at hvc
      · have hac : c = ⟨a, ha⟩ := (Option.some.inj (by simpa [hfv, ha] using hvc)).symm; subst hac
        have hsupp : {u | (match f u with
            | none => none
            | some d => if hd : d ∈ C then none else some (⟨d, hd⟩ : (Cᶜ : Set α))).isSome} ⊆
            f.support := fun u hu ↦ by
          cases hfu : f u with
          | none => simp [hfu] at hu
          | some d => exact f.mem_support_of_eq_some hfu
        have hcls : {u | (match f u with
            | none => none
            | some d => if hd : d ∈ C then none else some (⟨d, hd⟩ : (Cᶜ : Set α))) =
              some ⟨a, ha⟩} = f.colorClass a := by
          ext u; cases hfu : f u with
          | none => simp [colorClass, hfu]
          | some d =>
            by_cases hd : d ∈ C
            · have hne : d ≠ a := fun h ↦ ha (h ▸ hd); simp [colorClass, hfu, hd, hne]
            · simp [colorClass, hfu, hd, Subtype.ext_iff]
        rw [hcls]
        exact (Set.encard_le_encard (Set.inter_subset_inter_right _ hsupp)).trans (f.quorum v a hfv)

@[simp] lemma decolorColors_apply_of_eq_none (f : SubQuorumColoring G α) (C : Set α) {v : V}
    (hv : f v = none) : f.decolorColors C v = none := by classical simp [decolorColors, hv]

@[simp] lemma decolorColors_apply_of_mem (f : SubQuorumColoring G α) (C : Set α) {v : V} {c : α}
    (hv : f v = some c) (hc : c ∈ C) : f.decolorColors C v = none := by
  classical simp [decolorColors, hv, hc]

@[simp] lemma decolorColors_apply_of_notMem (f : SubQuorumColoring G α) (C : Set α) {v : V}
    {c : α} (hv : f v = some c) (hc : c ∉ C) : f.decolorColors C v = some ⟨c, hc⟩ := by
  classical simp [decolorColors, hv, hc]

lemma support_decolorColors_subset (f : SubQuorumColoring G α) (C : Set α) :
    (f.decolorColors C).support ⊆ {v | ∃ c ∉ C, f v = some c} := by
  intro v hv; obtain ⟨⟨c, hc⟩, hvc⟩ := (f.decolorColors C).mem_support_iff_exists.mp hv
  cases hfv : f v with
  | none => simp [hfv] at hvc
  | some d =>
    by_cases hd : d ∈ C
    · simp [hfv, hd] at hvc
    · exact ⟨d, hd, hfv⟩

/-- Decoloring all colors used on `U` leaves a valid sub-quorum coloring on `G.induce Uᶜ` using
color type `(f.colorsUsedOn U)ᶜ`. -/
noncomputable def restrictComplColorsUsedOn (f : SubQuorumColoring G α) (U : Set V) :
    SubQuorumColoring (G.induce Uᶜ) ((f.colorsUsedOn U)ᶜ : Set α) :=
  (f.decolorColors (f.colorsUsedOn U)).restrictInduce fun v hv hvU ↦ by
    obtain ⟨c, hc, hfv⟩ := f.support_decolorColors_subset (f.colorsUsedOn U) hv
    exact hc ⟨v, hvU, hfv⟩

/-- **Decoloring bound**: for any sub-quorum coloring `f` of a finite graph `G` and any vertex
subset `U`, `Nat.card α ≤ subQuorumColoringNum (G.induce Uᶜ) + (f.colorsUsedOn U).ncard`. -/
theorem natCard_le_subQuorumColoringNum_induce_compl_add_ncard_colorsUsedOn [Finite V]
    (f : SubQuorumColoring G α) (U : Set V) :
    Nat.card α ≤ subQuorumColoringNum (G.induce Uᶜ) + (f.colorsUsedOn U).ncard := by
  have : Finite α := f.finite_colorType
  have hpart := Set.ncard_add_ncard_compl (f.colorsUsedOn U)
  have hle := (f.restrictComplColorsUsedOn U).natCard_le_subQuorumColoringNum
  rw [Nat.card_coe_set_eq] at hle; omega

/-- `Fintype.card` form of `natCard_le_subQuorumColoringNum_induce_compl_add_ncard_colorsUsedOn`.
-/
theorem card_le_subQuorumColoringNum_induce_compl_add_ncard_colorsUsedOn [Finite V] [Fintype α]
    (f : SubQuorumColoring G α) (U : Set V) :
    Fintype.card α ≤ subQuorumColoringNum (G.induce Uᶜ) + (f.colorsUsedOn U).ncard := by
  simpa [Nat.card_eq_fintype_card] using
    f.natCard_le_subQuorumColoringNum_induce_compl_add_ncard_colorsUsedOn U

end SubQuorumColoring

/-- If `v ∈ U` separates `Uᶜ` from `U \ {v}` (no edge crosses between `Uᶜ` and `U \ {v}`), then
`G.induce ({v}ᶜ)` splits as `(G.induce Uᶜ) ⊕g (G.induce (U \ {v}))`. -/
noncomputable def isoSumInduceComplSingleton (G : SimpleGraph V) {U : Set V} {v : V}
    (hv : v ∈ U) (hsep : ∀ x ∈ Uᶜ, ∀ y ∈ U \ {v}, ¬ G.Adj x y) :
    G.induce ({v}ᶜ : Set V) ≃g (G.induce Uᶜ) ⊕g (G.induce (U \ {v})) where
  toFun x := by classical exact if hx : x.1 ∈ U then .inr ⟨x.1, hx, x.2⟩ else .inl ⟨x.1, hx⟩
  invFun := Sum.elim (fun x ↦ ⟨x.1, fun h ↦ x.2 (h ▸ hv)⟩) (fun y ↦ ⟨y.1, y.2.2⟩)
  left_inv x := by classical by_cases hx : x.1 ∈ U <;> simp [hx]
  right_inv x := by
    classical rcases x with ⟨u, hu⟩ | ⟨_, hyU, _⟩
    · have hnot : u ∉ U := hu; simp [hnot]
    · simp [hyU]
  map_rel_iff' := by
    classical intro a b; by_cases ha : a.1 ∈ U <;> by_cases hb : b.1 ∈ U
    · simp [ha, hb]
    · have hno : ¬ G.Adj a.1 b.1 := fun hadj ↦ hsep b.1 hb a.1 ⟨ha, a.2⟩ hadj.symm
      simp [ha, hb, hno]
    · have hno : ¬ G.Adj a.1 b.1 := hsep a.1 ha b.1 ⟨hb, b.2⟩; simp [ha, hb, hno]
    · simp [ha, hb]

section IsoSumInduceComplSingletonLemmas
variable (G : SimpleGraph V) {U : Set V} {v : V} (hv : v ∈ U)
  (hsep : ∀ x ∈ Uᶜ, ∀ y ∈ U \ {v}, ¬ G.Adj x y)
@[simp] lemma isoSumInduceComplSingleton_apply_of_notMem {x : ({v}ᶜ : Set V)} (hx : x.1 ∉ U) :
    isoSumInduceComplSingleton G hv hsep x = .inl ⟨x.1, hx⟩ := by
  classical simp [isoSumInduceComplSingleton, hx]

@[simp] lemma isoSumInduceComplSingleton_apply_of_mem {x : ({v}ᶜ : Set V)} (hx : x.1 ∈ U) :
    isoSumInduceComplSingleton G hv hsep x = .inr ⟨x.1, hx, x.2⟩ := by
  classical simp [isoSumInduceComplSingleton, hx]

@[simp] lemma isoSumInduceComplSingleton_symm_inl (x : (Uᶜ : Set V)) :
    ((isoSumInduceComplSingleton G hv hsep).symm (.inl x) : ({v}ᶜ : Set V)).1 = x.1 := by rfl

@[simp] lemma isoSumInduceComplSingleton_symm_inr (y : (U \ {v} : Set V)) :
    ((isoSumInduceComplSingleton G hv hsep).symm (.inr y) : ({v}ᶜ : Set V)).1 = y.1 := by rfl
end IsoSumInduceComplSingletonLemmas

/-- When `v ∈ U` separates `Uᶜ` from `U \ {v}`, deleting `v` splits the sub-quorum coloring
number additively: $\psi_{sq}(G - v) = \psi_{sq}(G[U^c]) + \psi_{sq}(G[U \setminus \{v\}])$. -/
theorem subQuorumColoringNum_induce_compl_singleton_eq_add [Finite V] (G : SimpleGraph V)
    {U : Set V} {v : V} (hv : v ∈ U) (hsep : ∀ x ∈ Uᶜ, ∀ y ∈ U \ {v}, ¬ G.Adj x y) :
    subQuorumColoringNum (G.induce ({v}ᶜ : Set V)) =
      subQuorumColoringNum (G.induce Uᶜ) + subQuorumColoringNum (G.induce (U \ {v})) := by
  rw [Iso.subQuorumColoringNum_eq (isoSumInduceComplSingleton G hv hsep), subQuorumColoringNum_sum]

/-- Lower bound from a separating vertex `v ∈ U`:
$\psi_{sq}(G[U^c]) + \psi_{sq}(G[U \setminus \{v\}]) \le \psi_{sq}(G)$. -/
theorem subQuorumColoringNum_induce_compl_add_sdiff_le [Finite V] (G : SimpleGraph V)
    {U : Set V} {v : V} (hv : v ∈ U) (hsep : ∀ x ∈ Uᶜ, ∀ y ∈ U \ {v}, ¬ G.Adj x y) :
    subQuorumColoringNum (G.induce Uᶜ) + subQuorumColoringNum (G.induce (U \ {v})) ≤
      subQuorumColoringNum G := by
  rw [← subQuorumColoringNum_induce_compl_singleton_eq_add G hv hsep]
  exact subQuorumColoringNum_induce_le G ({v}ᶜ : Set V)

/-- **Separator / cut-vertex recurrence**: if `v ∈ U` separates `Uᶜ` from `U \ {v}` and every
sub-quorum coloring uses at most $\psi_{sq}(G[U \setminus \{v\}])$ colors on `U`, then
$\psi_{sq}(G) = \psi_{sq}(G[U^c]) + \psi_{sq}(G[U \setminus \{v\}])$. -/
theorem subQuorumColoringNum_eq_add_of_ncard_colorsUsedOn_le [Finite V] (G : SimpleGraph V)
    {U : Set V} {v : V} (hv : v ∈ U) (hsep : ∀ x ∈ Uᶜ, ∀ y ∈ U \ {v}, ¬ G.Adj x y)
    (hbound : ∀ ℓ (f : SubQuorumColoring G (Fin ℓ)),
      (f.colorsUsedOn U).ncard ≤ subQuorumColoringNum (G.induce (U \ {v}))) :
    subQuorumColoringNum G =
      subQuorumColoringNum (G.induce Uᶜ) + subQuorumColoringNum (G.induce (U \ {v})) := by
  refine le_antisymm ?_ (subQuorumColoringNum_induce_compl_add_sdiff_le G hv hsep)
  refine subQuorumColoringNum_le_of_forall fun ℓ f ↦ ?_
  have h1 := f.natCard_le_subQuorumColoringNum_induce_compl_add_ncard_colorsUsedOn U
  have h2 := hbound ℓ f; simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1; omega

/-- Under the separator recurrence hypotheses, `G` admits a maximum sub-quorum coloring leaving the
separator vertex `v` uncolored (`f v = none`). -/
theorem exists_isMaxSubQuorumColoring_apply_eq_none [Finite V] (G : SimpleGraph V)
    {U : Set V} {v : V} (hv : v ∈ U) (hsep : ∀ x ∈ Uᶜ, ∀ y ∈ U \ {v}, ¬ G.Adj x y)
    (hbound : ∀ ℓ (f : SubQuorumColoring G (Fin ℓ)),
      (f.colorsUsedOn U).ncard ≤ subQuorumColoringNum (G.induce (U \ {v}))) :
    ∃ (ℓ : ℕ) (f : SubQuorumColoring G (Fin ℓ)), IsMaxSubQuorumColoring G f ∧ f v = none := by
  have heq : subQuorumColoringNum (G.induce ({v}ᶜ : Set V)) = subQuorumColoringNum G := by
    rw [subQuorumColoringNum_induce_compl_singleton_eq_add G hv hsep,
      subQuorumColoringNum_eq_add_of_ncard_colorsUsedOn_le G hv hsep hbound]
  let g := maxSubQuorumColoring (G.induce ({v}ᶜ : Set V))
  refine ⟨subQuorumColoringNum (G.induce ({v}ᶜ : Set V)), g.liftInduce,
    (isMaxSubQuorumColoring_iff G _).mpr ⟨inferInstance, by simpa using heq⟩,
    g.liftInduce_apply_of_notMem (by simp)⟩

end DecoloringAndSeparator

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `IsSubQuorumColoring` on the nontrivial complete graph `K_3`: coloring
vertices `0` and `1` with distinct colors and leaving `2` uncolored is a sub-quorum coloring. -/
theorem isSubQuorumColoring_top_fin_three_pair :
    IsSubQuorumColoring (⊤ : SimpleGraph (Fin 3))
      (fun v : Fin 3 ↦
        match v with | ⟨0, _⟩ => some (0 : Fin 2) | ⟨1, _⟩ => some 1 | ⟨2, _⟩ => none) := by
  let f : Fin 3 → Option (Fin 2) := fun v ↦
    match v with | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 1 | ⟨2, _⟩ => none
  have hsupp : {u : Fin 3 | (f u).isSome} = {0, 1} := by ext u; fin_cases u <;> simp [f]
  refine ⟨fun c ↦ ?_, fun v c hvc ↦ ?_⟩
  · fin_cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · have hcls : {u : Fin 3 | f u = some c} = {v} := by
      ext u; fin_cases v <;> fin_cases c <;> fin_cases u <;> simp_all [f]
    rw [closedNeighborSet_top, Set.univ_inter, Set.univ_inter, hsupp, hcls,
      Set.encard_pair (by decide : (0 : Fin 3) ≠ 1), Set.encard_singleton]; decide

/-- Negative witness for `IsSubQuorumColoring` on the nontrivial complete graph `K_3`: a total
3-coloring assigning distinct colors to all three vertices is not a sub-quorum coloring. -/
theorem not_isSubQuorumColoring_top_fin_three_total :
    ¬ IsSubQuorumColoring (⊤ : SimpleGraph (Fin 3)) (fun v : Fin 3 ↦ some v) := by
  intro h; have hq := h.2 0 0 rfl
  have hsupp : {u : Fin 3 | (some u : Option (Fin 3)).isSome} = Set.univ := by ext u; simp
  have hcls : {u : Fin 3 | (some u : Option (Fin 3)) = some 0} = {0} := by ext u; simp
  rw [closedNeighborSet_top, Set.univ_inter, Set.univ_inter, hsupp, hcls, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Set.encard_singleton] at hq
  exact absurd hq (by decide)

/-- Concrete evaluation on $K_3$: $\psi_{sq}(K_3) = 2$. -/
theorem subQuorumColoringNum_top_fin_three :
    subQuorumColoringNum (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [subQuorumColoringNum_top, Fintype.card_fin]; decide

/-- Strict separation on $K_3$: $\psi_q(K_3) = 1 < 2 = \psi_{sq}(K_3)$. -/
theorem quorumColoringNum_lt_subQuorumColoringNum_top_fin_three :
    quorumColoringNum (⊤ : SimpleGraph (Fin 3)) <
      subQuorumColoringNum (⊤ : SimpleGraph (Fin 3)) := by
  rw [quorumColoringNum_top_fin_three, subQuorumColoringNum_top_fin_three]; decide

/-- Strict separation on $K_3$: $\beta_1(K_3) = 1 < 2 = \psi_{sq}(K_3)$. -/
theorem indepNum_lt_subQuorumColoringNum_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).indepNum < subQuorumColoringNum (⊤ : SimpleGraph (Fin 3)) := by
  rw [indepNum_top_fin_three, subQuorumColoringNum_top_fin_three]; decide

/-- Sharpness witness for connectedness of optimal color classes: on the edgeless graph on `Fin 2`,
the constant `1`-color sub-quorum coloring is non-maximum (`1 < 2 = ψ_{sq}`) and its unique color
class induces a disconnected subgraph. -/
theorem not_connected_induce_const_bot_fin_two :
    let G : SimpleGraph (Fin 2) := ⊥
    let f : SubQuorumColoring G (Fin 1) := {
      toFun := fun _ ↦ some 0
      surjective := fun c ↦ ⟨0, by fin_cases c; rfl⟩
      quorum := fun v c _ ↦ by fin_cases c; simp [two_mul]
    }
    ¬ (G.induce (f.colorClass 0)).Connected ∧ ¬ IsMaxSubQuorumColoring G f := by
  intro G f
  have hnc : ¬ (G.induce (f.colorClass 0)).Connected := fun hc ↦ by
    obtain ⟨w⟩ := hc.preconnected ⟨0, rfl⟩ ⟨1, rfl⟩
    cases w with | cons hadj _ => exact hadj
  have hnotmax : ¬ IsMaxSubQuorumColoring G f := fun hmax ↦ by
    have hcard := ((isMaxSubQuorumColoring_iff G f).mp hmax).2
    have hnum : subQuorumColoringNum G = 2 := by rw [subQuorumColoringNum_bot, Fintype.card_fin]
    have h1 : Nat.card (Fin 1) = 1 := by simp
    omega
  exact ⟨hnc, hnotmax⟩

end Witnesses

end PaperLib.SimpleGraph
