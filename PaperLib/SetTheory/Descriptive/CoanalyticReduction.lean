module

public import PaperLib.MeasureTheory.Constructions.CoanalyticSet
public import PaperLib.SetTheory.Descriptive.PrunedTree
public import PaperLib.SetTheory.Descriptive.UniversalProjective

import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Coanalytic Tree Representations, Tree-Order Comparison, and Non-Separability

This module formalizes the Lusin--Sierpiński / Kechris tree-rank comparison framework for
coanalytic ($\boldsymbol{\Pi}^1_1$) sets and proves that the Borel separation principle fails
for $\boldsymbol{\Pi}^1_1$ sets on Baire space $\mathbb{N} \to \mathbb{N}$ and on every
uncountable Polish space:

1. **Closed-complement tree representations**: every closed subset
   $F \subseteq (\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N})$ has open
   complement expressible as a countable union $\bigcup_n D_n \times N_{w_n}$ of clopen cylinder
   rectangles, inducing a clopen family of descriptive trees
   `Descriptive.closedComplementTree D w γ` whose well-foundedness locus equals
   $(\mathrm{pr}_1(F))^c$. Consequently every $\boldsymbol{\Pi}^1_1$ subset of Baire space is
   the well-foundedness locus of a clopen tree family (`Descriptive.projectivePiTree`).
2. **Tree-order comparison and root prepending**: the child-preserving morphism preorder
   `Descriptive.TreeOrderLe` (`S ⪯ T`) preserves well-foundedness and is non-strictly monotone on
   ordinal tree ranks (`Descriptive.TreeOrderLe.rank_le`), while strict rank inequality yields a
   child-preserving morphism (`Descriptive.rank_lt_treeOrderLe`). Prepending a fresh root
   (`Descriptive.consRoot`) increments well-founded rank by one
   (`Descriptive.rank_consRoot_of_isWellFounded`), and comparison sets
   `{x | TreeOrderLe (S x) (T x)}` are analytic whenever node membership is closed.
3. **Failure of Borel separation for $\boldsymbol{\Pi}^1_1$ sets**: applying tree-rank reduction to
   the universal $\boldsymbol{\Pi}^1_1$ pair (`Descriptive.universalPiPairLeft`,
   `Descriptive.universalPiPairRight`) produces disjoint coanalytic sets
   `Descriptive.coanalyticReductionLeft` and `Descriptive.coanalyticReductionRight` in Baire space
   that are not Borel-separated (`Descriptive.not_areBorelSeparated_coanalyticReduction`), and
   pushing forward along a continuous injection via Lusin--Souslin transfers non-separability to
   every uncountable Polish space
   (`Descriptive.exists_disjoint_isCoanalyticSet_not_areBorelSeparated_of_polish`).

## Main declarations

- `Descriptive.closedComplementTree`,
  `Descriptive.exists_clopen_wordCylinder_iUnion_eq_compl_of_isClosed`,
  `Descriptive.isWellFounded_closedComplementTree_iff`,
  `Descriptive.isClopen_mem_closedComplementTree`, `Descriptive.projectivePiTree`: clopen tree
  representations of $\boldsymbol{\Pi}^1_1$ sets in Baire space.
- `Descriptive.TreeOrderLe`, `Descriptive.TreeOrderLe.isWellFounded`,
  `Descriptive.TreeOrderLe.rank_le`, `Descriptive.rank_lt_treeOrderLe`: tree-order comparison
  and ordinal rank equivalence.
- `Descriptive.consRoot`, `Descriptive.isWellFounded_consRoot_iff`,
  `Descriptive.rank_consRoot_of_isWellFounded`, `Descriptive.isClopen_mem_consRoot`: root
  prepending and successor rank formula.
- `Descriptive.isProjectiveSigma_one_treeOrderLe`,
  `Descriptive.analyticSet_treeOrderLe_of_isClosed`,
  `Descriptive.isCoanalyticSet_not_treeOrderLe_of_isClosed`: analyticity of tree-order comparison.
- `Descriptive.coanalyticReductionLeft`, `Descriptive.coanalyticReductionRight`,
  `Descriptive.isCoanalyticSet_coanalyticReductionLeft`,
  `Descriptive.isCoanalyticSet_coanalyticReductionRight`,
  `Descriptive.disjoint_coanalyticReduction`,
  `Descriptive.not_areBorelSeparated_coanalyticReduction`,
  `Descriptive.exists_disjoint_isCoanalyticSet_not_areBorelSeparated_baire`,
  `Descriptive.exists_disjoint_isCoanalyticSet_not_areBorelSeparated_of_polish`: disjoint
  non-Borel-separable coanalytic sets in Baire space and in every uncountable Polish space.
-/

@[expose] public section

open Function MeasureTheory PiNat Set TopologicalSpace

namespace Descriptive

section ClosedComplementTrees

/-- Express the open complement of any closed subset `F ⊆ (ℕ → ℕ) × (ℕ → ℕ)` as a countable union
of clopen cylinder rectangles `D n ×ˢ PiNat.wordCylinder (w n)`. -/
theorem exists_clopen_wordCylinder_iUnion_eq_compl_of_isClosed
    {F : Set ((ℕ → ℕ) × (ℕ → ℕ))} (hF : IsClosed F) :
    ∃ (D : ℕ → Set (ℕ → ℕ)) (w : ℕ → List ℕ),
      (∀ n : ℕ, IsClopen (D n)) ∧ Fᶜ = ⋃ n : ℕ, D n ×ˢ wordCylinder (w n) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (List ℕ × List ℕ)
  let D : ℕ → Set (ℕ → ℕ) := fun n ↦
    if wordCylinder (e n).1 ×ˢ wordCylinder (e n).2 ⊆ Fᶜ then wordCylinder (e n).1 else ∅
  let w : ℕ → List ℕ := fun n ↦ (e n).2
  refine ⟨D, w, fun n ↦ ?_, Subset.antisymm ?_ ?_⟩
  · dsimp only [D]
    split_ifs
    · exact isClopen_wordCylinder (e n).1
    · exact isClopen_empty
  · rintro ⟨γ, α⟩ hmem
    obtain ⟨U, V, hU, hV, hγU, hαV, hUV⟩ := isOpen_prod_iff.mp hF.isOpen_compl γ α hmem
    obtain ⟨m, hm⟩ := exists_wordCylinder_seqPrefix_subset hU hγU
    obtain ⟨k, hk⟩ := exists_wordCylinder_seqPrefix_subset hV hαV
    obtain ⟨n, hn⟩ := he (seqPrefix γ m, seqPrefix α k)
    have hrect : wordCylinder (e n).1 ×ˢ wordCylinder (e n).2 ⊆ Fᶜ := by
      rw [hn]
      exact (prod_mono hm hk).trans hUV
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · dsimp only [D]
      split_ifs
      rw [hn]
      exact self_mem_wordCylinder_seqPrefix γ m
    · dsimp only [w]
      rw [hn]
      exact self_mem_wordCylinder_seqPrefix α k
  · refine iUnion_subset fun n ↦ ?_
    dsimp only [D, w]
    split_ifs with h
    · exact h
    · simp

/-- The descriptive tree `closedComplementTree D w γ` associated with a countable family
`D n ×ˢ PiNat.wordCylinder (w n)`: a finite word `u : List ℕ` belongs to the tree iff for every
index `n < u.length` with `w n <+: u`, we have `γ ∉ D n`. -/
def closedComplementTree (D : ℕ → Set (ℕ → ℕ)) (w : ℕ → List ℕ) (γ : ℕ → ℕ) : tree ℕ where
  val := {u : List ℕ | ∀ n < u.length, w n <+: u → γ ∉ D n}
  property := by
    intro u a hu n hn hpref
    exact hu n (by simp; omega) (hpref.trans (List.prefix_append u [a]))

/-- Definitional unfolding of `Descriptive.closedComplementTree`. -/
lemma closedComplementTree_def (D : ℕ → Set (ℕ → ℕ)) (w : ℕ → List ℕ) (γ : ℕ → ℕ) :
    (closedComplementTree D w γ : Set (List ℕ)) =
      {u : List ℕ | ∀ n < u.length, w n <+: u → γ ∉ D n} := rfl

/-- Membership characterization for `Descriptive.closedComplementTree`. -/
@[simp, grind =]
lemma mem_closedComplementTree_iff {D : ℕ → Set (ℕ → ℕ)} {w : ℕ → List ℕ} {γ : ℕ → ℕ}
    {u : List ℕ} :
    u ∈ closedComplementTree D w γ ↔ ∀ n < u.length, w n <+: u → γ ∉ D n := Iff.rfl

/-- Characterization of infinite branches in `Descriptive.closedComplementTree D w γ`: a sequence
`α : ℕ → ℕ` lies in `Tree.body (closedComplementTree D w γ)` iff `(γ, α)` avoids every rectangle
`D n ×ˢ PiNat.wordCylinder (w n)`. -/
theorem mem_body_closedComplementTree_iff {D : ℕ → Set (ℕ → ℕ)} {w : ℕ → List ℕ} {γ α : ℕ → ℕ} :
    α ∈ Tree.body (closedComplementTree D w γ) ↔
      (γ, α) ∉ ⋃ n : ℕ, D n ×ˢ wordCylinder (w n) := by
  rw [Tree.mem_body_iff]
  refine ⟨fun h hmem ↦ ?_, fun h k n hn hpref hγD ↦ ?_⟩
  · obtain ⟨_, ⟨n, rfl⟩, hγD, hαw⟩ := hmem
    let k := max (n + 1) (w n).length
    have hmemk := h k
    rw [mem_closedComplementTree_iff, length_seqPrefix] at hmemk
    have hpref : w n <+: seqPrefix α k := by
      rw [← mem_wordCylinder_iff_seqPrefix_eq.mp hαw]
      exact seqPrefix_prefix_of_le α (le_max_right _ _)
    exact hmemk n (by omega) hpref hγD
  · apply h
    refine mem_iUnion.mpr ⟨n, hγD, ?_⟩
    exact hpref.wordCylinder_subset (self_mem_wordCylinder_seqPrefix α k)

/-- **Well-foundedness equivalence for `closedComplementTree`**: if
`Fᶜ = ⋃ n, D n ×ˢ PiNat.wordCylinder (w n)`, then `closedComplementTree D w γ` is well-founded
if and only if `γ ∉ Prod.fst '' F`. -/
theorem isWellFounded_closedComplementTree_iff {F : Set ((ℕ → ℕ) × (ℕ → ℕ))}
    {D : ℕ → Set (ℕ → ℕ)} {w : ℕ → List ℕ}
    (hF : Fᶜ = ⋃ n : ℕ, D n ×ˢ wordCylinder (w n)) (γ : ℕ → ℕ) :
    Tree.IsWellFounded (closedComplementTree D w γ) ↔ γ ∉ Prod.fst '' F := by
  rw [Tree.isWellFounded_iff_body_eq_empty, eq_empty_iff_forall_notMem]
  simp only [mem_body_closedComplementTree_iff, ← hF, mem_compl_iff, not_not, mem_image,
    Prod.exists, exists_and_right, exists_eq_right, not_exists]

/-- If every `D n` is clopen, then `{γ | u ∈ closedComplementTree D w γ}` is clopen for every
finite sequence `u : List ℕ`. -/
theorem isClopen_mem_closedComplementTree {D : ℕ → Set (ℕ → ℕ)} {w : ℕ → List ℕ}
    (hD : ∀ n : ℕ, IsClopen (D n)) (u : List ℕ) :
    IsClopen {γ : ℕ → ℕ | u ∈ closedComplementTree D w γ} := by
  classical
  have heq : {γ : ℕ → ℕ | u ∈ closedComplementTree D w γ} =
      ⋂ n : Fin u.length, if w n.1 <+: u then (D n.1)ᶜ else univ := by
    ext γ
    simp only [mem_ofPred_eq, mem_closedComplementTree_iff, mem_iInter]
    refine ⟨fun h n ↦ ?_, fun h n hn hp ↦ ?_⟩
    · split_ifs with hp
      · exact h n.1 n.2 hp
      · exact trivial
    · have hn' := h ⟨n, hn⟩
      simpa [hp] using hn'
  rw [heq]
  have hcl : ∀ n : Fin u.length, IsClopen (if w n.1 <+: u then (D n.1)ᶜ else univ) := by
    intro n
    split_ifs
    · exact (hD n.1).compl
    · exact isClopen_univ
  exact ⟨isClosed_iInter fun n ↦ (hcl n).isClosed,
    isOpen_iInter_of_finite fun n ↦ (hcl n).isOpen⟩

/-- Every $\boldsymbol{\Pi}^1_1$ subset `A` of Baire space `ℕ → ℕ` is the well-foundedness locus
of `closedComplementTree D w` for a sequence of clopen sets `D : ℕ → Set (ℕ → ℕ)` and words
`w : ℕ → List ℕ`. -/
theorem exists_closedComplementTree_of_isProjectivePi_one {A : Set (ℕ → ℕ)}
    (hA : IsProjectivePi 1 A) :
    ∃ (D : ℕ → Set (ℕ → ℕ)) (w : ℕ → List ℕ),
      (∀ n : ℕ, IsClopen (D n)) ∧
      (∀ γ : ℕ → ℕ, Tree.IsWellFounded (closedComplementTree D w γ) ↔ γ ∈ A) := by
  obtain ⟨F, hF, hAc⟩ := isProjectiveSigma_one_iff.mp hA.isProjectiveSigma_compl
  obtain ⟨D, w, hD, hFc⟩ := exists_clopen_wordCylinder_iUnion_eq_compl_of_isClosed hF
  refine ⟨D, w, hD, fun γ ↦ ?_⟩
  rw [isWellFounded_closedComplementTree_iff hFc, ← hAc, mem_compl_iff, not_not]

/-- Canonical clopen tree family `projectivePiTree hA : (ℕ → ℕ) → tree ℕ` associated with a
$\boldsymbol{\Pi}^1_1$ subset `A` of Baire space via
`exists_closedComplementTree_of_isProjectivePi_one`. -/
noncomputable def projectivePiTree {A : Set (ℕ → ℕ)} (hA : IsProjectivePi 1 A) (γ : ℕ → ℕ) :
    tree ℕ :=
  let D := (exists_closedComplementTree_of_isProjectivePi_one hA).choose
  let w := (exists_closedComplementTree_of_isProjectivePi_one hA).choose_spec.choose
  closedComplementTree D w γ

/-- Well-foundedness characterization for `Descriptive.projectivePiTree`: `projectivePiTree hA γ`
is well-founded if and only if `γ ∈ A`. -/
theorem isWellFounded_projectivePiTree_iff {A : Set (ℕ → ℕ)} (hA : IsProjectivePi 1 A)
    (γ : ℕ → ℕ) :
    Tree.IsWellFounded (projectivePiTree hA γ) ↔ γ ∈ A :=
  (exists_closedComplementTree_of_isProjectivePi_one hA).choose_spec.choose_spec.2 γ

/-- For every $\boldsymbol{\Pi}^1_1$ set `A ⊆ ℕ → ℕ` and every finite word `u : List ℕ`, the
node-membership set `{γ | u ∈ projectivePiTree hA γ}` is clopen in Baire space. -/
theorem isClopen_mem_projectivePiTree {A : Set (ℕ → ℕ)} (hA : IsProjectivePi 1 A) (u : List ℕ) :
    IsClopen {γ : ℕ → ℕ | u ∈ projectivePiTree hA γ} :=
  isClopen_mem_closedComplementTree
    (exists_closedComplementTree_of_isProjectivePi_one hA).choose_spec.choose_spec.1 u

end ClosedComplementTrees

section TreeOrderComparison

/-- The tree-order comparison preorder `Descriptive.TreeOrderLe S T` (`S ⪯ T`): there exists a map
`φ : S → T` preserving `Descriptive.Tree.ChildRel` (one-step extensions). -/
def TreeOrderLe {A : Type*} (S T : tree A) : Prop :=
  ∃ φ : S → T, ∀ u v : S, Tree.ChildRel S v u → Tree.ChildRel T (φ v) (φ u)

/-- Definitional unfolding of `Descriptive.TreeOrderLe`. -/
lemma treeOrderLe_def {A : Type*} (S T : tree A) :
    TreeOrderLe S T =
      (∃ φ : S → T, ∀ u v : S, Tree.ChildRel S v u → Tree.ChildRel T (φ v) (φ u)) := rfl

/-- Characterization of `Descriptive.TreeOrderLe`. -/
@[grind =]
lemma treeOrderLe_iff {A : Type*} {S T : tree A} :
    TreeOrderLe S T ↔
      ∃ φ : S → T, ∀ u v : S, Tree.ChildRel S v u → Tree.ChildRel T (φ v) (φ u) := Iff.rfl

/-- Reflexivity of `Descriptive.TreeOrderLe`. -/
@[simp, grind .]
lemma TreeOrderLe.refl {A : Type*} (T : tree A) : TreeOrderLe T T :=
  ⟨id, fun _ _ h ↦ h⟩

/-- Transitivity of `Descriptive.TreeOrderLe`. -/
lemma TreeOrderLe.trans {A : Type*} {R S T : tree A} (hRS : TreeOrderLe R S)
    (hST : TreeOrderLe S T) : TreeOrderLe R T := by
  rcases hRS with ⟨φ, hφ⟩
  rcases hST with ⟨ψ, hψ⟩
  exact ⟨ψ ∘ φ, fun u v h ↦ hψ _ _ (hφ _ _ h)⟩

/-- The empty tree `⊥` precedes every descriptive tree under `Descriptive.TreeOrderLe`. -/
@[simp, grind .]
lemma treeOrderLe_bot_left {A : Type*} (T : tree A) : TreeOrderLe (⊥ : tree A) T :=
  ⟨fun u ↦ False.elim u.2, fun u ↦ False.elim u.2⟩

/-- Subtree inclusion implies `Descriptive.TreeOrderLe`. -/
lemma TreeOrderLe.of_le {A : Type*} {S T : tree A} (hST : S ≤ T) : TreeOrderLe S T :=
  ⟨fun u ↦ ⟨u.1, hST u.2⟩, fun _ _ h ↦ Tree.childRel_iff.mpr (Tree.childRel_iff (T := S).mp h)⟩

/-- If `TreeOrderLe S T` and `T` is well-founded, then `S` is well-founded. -/
theorem TreeOrderLe.isWellFounded {A : Type*} {S T : tree A} (hST : TreeOrderLe S T)
    (hT : Tree.IsWellFounded T) : Tree.IsWellFounded S := by
  rcases hST with ⟨φ, hφ⟩
  rw [Tree.isWellFounded_iff] at hT ⊢
  exact Subrelation.wf (r := InvImage (Tree.ChildRel T) φ) (fun {v u} h ↦ hφ u v h)
    (InvImage.wf φ hT)

/-- A child-preserving map `TreeOrderLe S T` between well-founded trees satisfies
`Tree.rank S ≤ Tree.rank T`. -/
theorem TreeOrderLe.rank_le {A : Type*} {S T : tree A} (hST : TreeOrderLe S T)
    (hS : Tree.IsWellFounded S) (hT : Tree.IsWellFounded T) : Tree.rank S ≤ Tree.rank T := by
  rcases hST with ⟨φ, hφ⟩
  have hSwf : WellFounded (Tree.ChildRel S) := Tree.isWellFounded_iff.mp hS
  have hnode : ∀ u : S, (hS.apply u).rank ≤ (hT.apply (φ u)).rank := by
    intro u
    induction u using hSwf.induction with
    | h u ih =>
      rw [(hS.apply u).rank_eq, (hT.apply (φ u)).rank_eq]
      refine Ordinal.iSup_le fun v ↦ ?_
      exact (Order.succ_le_succ (ih v.1 v.2)).trans
        (Ordinal.le_iSup
          (fun w : {w : T // Tree.ChildRel T w (φ u)} ↦
            Order.succ ((hT.apply (φ u)).inv w.2).rank)
          ⟨φ v.1, hφ u v.1 v.2⟩)
  rw [hS.rank_eq_iSup, hT.rank_eq_iSup]
  exact Ordinal.iSup_le fun u ↦ (Order.succ_le_succ (hnode u)).trans
    (Ordinal.le_iSup (fun w : T ↦ Order.succ (hT.apply w).rank) (φ u))

private lemma exists_child_rank_lt {A : Type*} {S T : tree A}
    (hS : Tree.IsWellFounded S) (hT : Tree.IsWellFounded T) {u : List A} (hu : u ∈ S)
    (a : A) {t : T}
    (hrank : Tree.rank (Tree.subAt S u) < Tree.rank (Tree.subAt T t.1)) :
    ∃ b : A, t.1 ++ [b] ∈ T ∧
      Tree.rank (Tree.subAt S (u ++ [a])) < Tree.rank (Tree.subAt T (t.1 ++ [b])) := by
  have h1 : Tree.rank (Tree.subAt S (u ++ [a])) < Tree.rank (Tree.subAt S u) := by
    rw [hS.rank_subAt_eq_succ_iSup hu]
    exact (Ordinal.le_iSup (fun c : A ↦ Tree.rank (Tree.subAt S (u ++ [c]))) a).trans_lt
      (Order.lt_succ _)
  have h2 : Tree.rank (Tree.subAt S u) ≤ ⨆ b : A, Tree.rank (Tree.subAt T (t.1 ++ [b])) := by
    rw [hT.rank_subAt_eq_succ_iSup t.2, Order.lt_succ_iff] at hrank
    exact hrank
  have hlt_sup : Tree.rank (Tree.subAt S (u ++ [a])) <
      ⨆ b : A, Tree.rank (Tree.subAt T (t.1 ++ [b])) :=
    h1.trans_le h2
  have hex : ∃ b : A,
      Tree.rank (Tree.subAt S (u ++ [a])) < Tree.rank (Tree.subAt T (t.1 ++ [b])) := by
    by_contra! hle
    exact hlt_sup.not_ge (Ordinal.iSup_le hle)
  obtain ⟨b, hb⟩ := hex
  have hpos : 0 < Tree.rank (Tree.subAt T (t.1 ++ [b])) := zero_le.trans_lt hb
  have hmem : t.1 ++ [b] ∈ T := by
    by_contra hnot
    rw [Tree.rank_subAt_eq_zero_of_notMem hnot] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨b, hmem, hb⟩

private noncomputable def rankLtTreeOrderLeAux {A : Type*} {S T : tree A}
    (hS : Tree.IsWellFounded S) (hT : Tree.IsWellFounded T) (hlt : Tree.rank S < Tree.rank T) :
    ∀ n : ℕ, ∀ u : List A, u.length = n → u ∈ S →
      {t : T // Tree.rank (Tree.subAt S u) < Tree.rank (Tree.subAt T t.1)}
  | 0, u, hlen, _ =>
    have hu_nil : u = [] := List.length_eq_zero_iff.mp hlen
    have hT0 : ([] : List A) ∈ T := by
      by_contra hnot
      rw [Tree.rank_eq_zero_of_notMem hnot] at hlt
      exact zero_le.not_gt hlt
    ⟨⟨[], hT0⟩, by simpa [hu_nil] using hlt⟩
  | n + 1, u, hlen, huS => by
    classical
    have hne : u ≠ [] := by
      intro h
      simp [h] at hlen
    have hu_eq : u.dropLast ++ [u.getLast hne] = u := List.dropLast_append_getLast hne
    have hu0_len : u.dropLast.length = n := by simp [hlen]
    have hu0_S : u.dropLast ∈ S := Tree.mem_of_append (hu_eq.symm ▸ huS)
    let prev := rankLtTreeOrderLeAux hS hT hlt n u.dropLast hu0_len hu0_S
    have hstep := exists_child_rank_lt hS hT hu0_S (u.getLast hne) prev.2
    exact ⟨⟨prev.1.1 ++ [Classical.choose hstep], (Classical.choose_spec hstep).1⟩, by
      simpa [hu_eq] using (Classical.choose_spec hstep).2⟩

private lemma rankLtTreeOrderLeAux_succ {A : Type*} {S T : tree A}
    (hS : Tree.IsWellFounded S) (hT : Tree.IsWellFounded T) (hlt : Tree.rank S < Tree.rank T)
    {u : List A} {a : A} (hu : u ∈ S) (hua : u ++ [a] ∈ S) :
    ∃ b : A,
      (rankLtTreeOrderLeAux hS hT hlt (u ++ [a]).length (u ++ [a]) rfl hua).1.1 =
        (rankLtTreeOrderLeAux hS hT hlt u.length u rfl hu).1.1 ++ [b] := by
  have hcongr : ∀ {n : ℕ} {w₁ w₂ : List A} (hw : w₁ = w₂)
      (hl₁ : w₁.length = n) (hs₁ : w₁ ∈ S) (hl₂ : w₂.length = n) (hs₂ : w₂ ∈ S),
      (rankLtTreeOrderLeAux hS hT hlt n w₁ hl₁ hs₁).1.1 =
        (rankLtTreeOrderLeAux hS hT hlt n w₂ hl₂ hs₂).1.1 := by
    rintro n w₁ w₂ rfl _ _ _ _
    rfl
  have hcongr_len : ∀ {n m : ℕ} (hnm : n = m) {w : List A}
      (hl₁ : w.length = n) (hl₂ : w.length = m) (hw : w ∈ S),
      (rankLtTreeOrderLeAux hS hT hlt n w hl₁ hw).1.1 =
        (rankLtTreeOrderLeAux hS hT hlt m w hl₂ hw).1.1 := by
    rintro n m rfl w _ _ _
    rfl
  have hv_len : (u ++ [a]).length = u.length + 1 := by simp
  rw [hcongr_len hv_len rfl hv_len hua, rankLtTreeOrderLeAux]
  exact ⟨_, congrArg (· ++ [_]) (hcongr (by simp) _ _ rfl hu)⟩

/-- **Strict rank comparison yields tree-order comparison**: for well-founded descriptive trees
`S` and `T`, if `Tree.rank S < Tree.rank T`, then `TreeOrderLe S T`. -/
theorem rank_lt_treeOrderLe {A : Type*} {S T : tree A} (hS : Tree.IsWellFounded S)
    (hT : Tree.IsWellFounded T) (hlt : Tree.rank S < Tree.rank T) : TreeOrderLe S T := by
  refine ⟨fun u ↦ (rankLtTreeOrderLeAux hS hT hlt u.1.length u.1 rfl u.2).1, fun u v hvu ↦ ?_⟩
  obtain ⟨a, hva⟩ := Tree.childRel_iff.mp hvu
  have hua : u.1 ++ [a] ∈ S := hva ▸ v.2
  obtain ⟨b, hb⟩ := rankLtTreeOrderLeAux_succ hS hT hlt u.2 hua
  refine Tree.childRel_iff.mpr ⟨b, ?_⟩
  have hcongr : ∀ {w₁ w₂ : List A} (hw : w₁ = w₂) (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S),
      (rankLtTreeOrderLeAux hS hT hlt w₁.length w₁ rfl hw₁).1.1 =
        (rankLtTreeOrderLeAux hS hT hlt w₂.length w₂ rfl hw₂).1.1 := by
    rintro w₁ w₂ rfl _ _
    rfl
  exact (hcongr hva v.2 hua).trans hb

/-- Prepending a fresh root above a descriptive tree `T : Descriptive.tree ℕ`: `consRoot T`
contains `[]` together with `0 :: u` for every `u ∈ T`. -/
def consRoot (T : tree ℕ) : tree ℕ where
  val := {v : List ℕ | v = [] ∨ ∃ u ∈ T, v = 0 :: u}
  property := by
    intro v a hv
    rcases hv with hnil | ⟨u, huT, hu⟩
    · exact absurd hnil (by simp)
    · cases v with
      | nil => exact Or.inl rfl
      | cons b v' =>
        simp only [List.cons_append, List.cons.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩
        exact Or.inr ⟨v', Tree.mem_of_append huT, rfl⟩

/-- Definitional unfolding of `Descriptive.consRoot`. -/
lemma consRoot_def (T : tree ℕ) :
    (consRoot T : Set (List ℕ)) = {v : List ℕ | v = [] ∨ ∃ u ∈ T, v = 0 :: u} := rfl

/-- Membership characterization for `Descriptive.consRoot`. -/
@[simp, grind =]
lemma mem_consRoot_iff {T : tree ℕ} {v : List ℕ} :
    v ∈ consRoot T ↔ v = [] ∨ ∃ u ∈ T, v = 0 :: u := Iff.rfl

/-- The residual subtree of `consRoot T` at `[0]` is `T`. -/
lemma subAt_consRoot_zero (T : tree ℕ) : Tree.subAt (consRoot T) [0] = T := by
  ext u
  simp

/-- The residual subtree of `consRoot T` at `[a]` for `a ≠ 0` is `⊥`. -/
lemma subAt_consRoot_of_ne_zero (T : tree ℕ) {a : ℕ} (ha : a ≠ 0) :
    Tree.subAt (consRoot T) [a] = ⊥ := by
  ext u
  simp [ha]

/-- Any tree `T : Descriptive.tree ℕ` embeds into `consRoot T` via `u ↦ 0 :: u`. -/
lemma treeOrderLe_consRoot (T : tree ℕ) : TreeOrderLe T (consRoot T) := by
  refine ⟨fun u ↦ ⟨0 :: u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩, fun u v hvu ↦ ?_⟩
  obtain ⟨a, ha⟩ := Tree.childRel_iff.mp hvu
  exact Tree.childRel_iff.mpr ⟨a, by simp [ha]⟩

/-- `consRoot T` is well-founded if and only if `T` is well-founded. -/
@[simp, grind =]
theorem isWellFounded_consRoot_iff {T : tree ℕ} :
    Tree.IsWellFounded (consRoot T) ↔ Tree.IsWellFounded T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [subAt_consRoot_zero] using h.subAt [0]
  · rw [Tree.isWellFounded_iff_forall_exists_notMem]
    intro f
    by_cases hf0 : f 0 = 0
    · obtain ⟨n, hn⟩ := h.exists_notMem (fun k ↦ f (k + 1))
      refine ⟨n + 1, fun hmem ↦ hn ?_⟩
      have hlist : List.ofFn (fun i : Fin (n + 1) ↦ f i) =
          0 :: List.ofFn (fun i : Fin n ↦ f (i + 1)) := by
        simp only [List.ofFn_succ, Fin.val_zero, hf0, Fin.val_succ]
      rw [hlist, mem_consRoot_iff] at hmem
      rcases hmem with hnil | ⟨u, hu, heq⟩
      · exact False.elim (List.cons_ne_nil _ _ hnil)
      · simp only [List.cons.injEq, true_and] at heq
        exact heq ▸ hu
    · refine ⟨1, fun hmem ↦ hf0 ?_⟩
      simp only [List.ofFn_succ, Fin.val_zero, List.ofFn_zero,
        mem_consRoot_iff, List.cons.injEq, List.cons_ne_nil, false_or] at hmem
      rcases hmem with ⟨u, -, h0, -⟩
      exact h0

/-- For any well-founded tree `T : Descriptive.tree ℕ`,
`Tree.rank (consRoot T) = Order.succ (Tree.rank T)`. -/
theorem rank_consRoot_of_isWellFounded {T : tree ℕ} (hT : Tree.IsWellFounded T) :
    Tree.rank (consRoot T) = Order.succ (Tree.rank T) := by
  have hCT : Tree.IsWellFounded (consRoot T) := isWellFounded_consRoot_iff.mpr hT
  have hnil : [] ∈ consRoot T := by simp
  rw [hCT.rank_eq_succ_iSup hnil, Order.succ_eq_succ_iff]
  refine le_antisymm (Ordinal.iSup_le fun a ↦ ?_) ?_
  · by_cases ha : a = 0
    · subst ha
      rw [subAt_consRoot_zero]
    · rw [subAt_consRoot_of_ne_zero T ha, Tree.rank_bot]
      exact zero_le
  · simpa [subAt_consRoot_zero] using
      Ordinal.le_iSup (fun a : ℕ ↦ Tree.rank (Tree.subAt (consRoot T) [a])) 0

/-- If `{x | u ∈ T x}` is clopen for every `u : List ℕ`, then `{x | v ∈ consRoot (T x)}` is clopen
for every `v : List ℕ`. -/
theorem isClopen_mem_consRoot {X : Type*} [TopologicalSpace X] {T : X → tree ℕ}
    (hT : ∀ u : List ℕ, IsClopen {x : X | u ∈ T x}) (v : List ℕ) :
    IsClopen {x : X | v ∈ consRoot (T x)} := by
  cases v with
  | nil =>
    have heq : {x : X | [] ∈ consRoot (T x)} = univ := by ext x; simp
    rw [heq]
    exact isClopen_univ
  | cons a u =>
    by_cases ha : a = 0
    · subst ha
      have heq : {x : X | 0 :: u ∈ consRoot (T x)} = {x : X | u ∈ T x} := by ext x; simp
      rw [heq]
      exact hT u
    · have heq : {x : X | a :: u ∈ consRoot (T x)} = ∅ := by ext x; simp [ha]
      rw [heq]
      exact isClopen_empty

section AnalyticityOfComparison

private def encodeList (u : List ℕ) : ℕ :=
  Encodable.encode u

private def decodeList (k : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) k).getD []

private lemma decodeList_encodeList (u : List ℕ) : decodeList (encodeList u) = u := by
  simp [decodeList, encodeList]

private def treeMapOfSeq (α : ℕ → ℕ) (u : List ℕ) : List ℕ :=
  decodeList (α (encodeList u))

private def treeOrderLeGraph {X : Type*} (S T : X → tree ℕ) : Set (X × (ℕ → ℕ)) :=
  {p : X × (ℕ → ℕ) |
    (∀ u : List ℕ, u ∈ S p.1 → treeMapOfSeq p.2 u ∈ T p.1) ∧
    (∀ (u : List ℕ) (a : ℕ), u ++ [a] ∈ S p.1 →
      ∃ b : ℕ, treeMapOfSeq p.2 (u ++ [a]) = treeMapOfSeq p.2 u ++ [b])}

private lemma fst_image_treeOrderLeGraph {X : Type*} (S T : X → tree ℕ) :
    Prod.fst '' treeOrderLeGraph S T = {x : X | TreeOrderLe (S x) (T x)} := by
  classical
  ext x
  simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_ofPred_eq,
    treeOrderLe_iff]
  refine ⟨fun ⟨α, h1, h2⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · refine ⟨fun u ↦ ⟨treeMapOfSeq α u.1, h1 u.1 u.2⟩, fun u v hvu ↦ ?_⟩
    obtain ⟨a, ha⟩ := Tree.childRel_iff.mp hvu
    have hv' : u.1 ++ [a] ∈ S x := ha ▸ v.2
    obtain ⟨b, hb⟩ := h2 u.1 a hv'
    exact Tree.childRel_iff.mpr ⟨b, by simp only [ha, hb]⟩
  · let α : ℕ → ℕ := fun k ↦
      match Encodable.decode (α := List ℕ) k with
      | some u => if hu : u ∈ S x then encodeList (φ ⟨u, hu⟩).1 else 0
      | none => 0
    have hmap : ∀ (u : List ℕ) (hu : u ∈ S x), treeMapOfSeq α u = (φ ⟨u, hu⟩).1 := by
      intro u hu
      simp only [treeMapOfSeq, α, encodeList, Encodable.encodek, hu, ↓reduceDIte]
      exact decodeList_encodeList (φ ⟨u, hu⟩).1
    refine ⟨α, fun u hu ↦ ?_, fun u a hua ↦ ?_⟩
    · rw [hmap u hu]
      exact (φ ⟨u, hu⟩).2
    · have hu : u ∈ S x := Tree.mem_of_append hua
      have hrel : Tree.ChildRel (S x) ⟨u ++ [a], hua⟩ ⟨u, hu⟩ := Tree.childRel_iff.mpr ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := Tree.childRel_iff.mp (hφ ⟨u, hu⟩ ⟨u ++ [a], hua⟩ hrel)
      exact ⟨b, by rw [hmap (u ++ [a]) hua, hmap u hu, hb]⟩

private lemma treeOrderLeGraph_eq_iInter {X : Type*} (S T : X → tree ℕ) :
    treeOrderLeGraph S T =
      (⋂ (u : List ℕ) (w : List ℕ),
        (Prod.fst ⁻¹' {x : X | u ∈ S x}ᶜ) ∪
          (Prod.snd ⁻¹' {α : ℕ → ℕ | treeMapOfSeq α u ≠ w}) ∪
          (Prod.fst ⁻¹' {x : X | w ∈ T x})) ∩
      (⋂ (u : List ℕ) (a : ℕ),
        (Prod.fst ⁻¹' {x : X | u ++ [a] ∈ S x}ᶜ) ∪
          (Prod.snd ⁻¹' {α : ℕ → ℕ |
            ∃ b : ℕ, treeMapOfSeq α (u ++ [a]) = treeMapOfSeq α u ++ [b]})) := by
  ext ⟨x, α⟩
  simp only [treeOrderLeGraph, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_preimage,
    mem_compl_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h u w ↦ ?_, fun h u hu ↦ ?_⟩
    · by_cases hu : u ∈ S x
      · by_cases hw : treeMapOfSeq α u = w
        · exact Or.inr (hw ▸ h u hu)
        · exact Or.inl (Or.inr hw)
      · exact Or.inl (Or.inl hu)
    · have huw := h u (treeMapOfSeq α u)
      tauto
  · refine ⟨fun h u a ↦ ?_, fun h u a hua ↦ ?_⟩
    · by_cases hua : u ++ [a] ∈ S x
      · exact Or.inr (h u a hua)
      · exact Or.inl hua
    · have hua' := h u a
      tauto

private lemma isClopen_treeMapOfSeq_ne (u w : List ℕ) :
    IsClopen {α : ℕ → ℕ | treeMapOfSeq α u ≠ w} := by
  have heq : {α : ℕ → ℕ | treeMapOfSeq α u ≠ w} =
      (fun α : ℕ → ℕ ↦ α (encodeList u)) ⁻¹' {k : ℕ | decodeList k ≠ w} := rfl
  rw [heq]
  exact (isClopen_discrete _).preimage (continuous_apply (encodeList u))

private lemma isClopen_exists_append_treeMapOfSeq (u : List ℕ) (a : ℕ) :
    IsClopen {α : ℕ → ℕ | ∃ b : ℕ, treeMapOfSeq α (u ++ [a]) = treeMapOfSeq α u ++ [b]} := by
  have heq : {α : ℕ → ℕ | ∃ b : ℕ, treeMapOfSeq α (u ++ [a]) = treeMapOfSeq α u ++ [b]} =
      (fun α : ℕ → ℕ ↦ (α (encodeList u), α (encodeList (u ++ [a])))) ⁻¹'
        {q : ℕ × ℕ | ∃ b : ℕ, decodeList q.2 = decodeList q.1 ++ [b]} := rfl
  rw [heq]
  exact (isClopen_discrete _).preimage
    ((continuous_apply (encodeList u)).prodMk (continuous_apply (encodeList (u ++ [a]))))

/-- If `{x | u ∈ S x}` is open and `{x | u ∈ T x}` is closed for every `u : List ℕ`, then
`{x | TreeOrderLe (S x) (T x)}` belongs to $\boldsymbol{\Sigma}^1_1(X)$. -/
theorem isProjectiveSigma_one_treeOrderLe {X : Type*} [TopologicalSpace X] {S T : X → tree ℕ}
    (hS : ∀ u : List ℕ, IsOpen {x : X | u ∈ S x})
    (hT : ∀ u : List ℕ, IsClosed {x : X | u ∈ T x}) :
    IsProjectiveSigma 1 {x : X | TreeOrderLe (S x) (T x)} := by
  refine ⟨treeOrderLeGraph S T, ?_, (fst_image_treeOrderLeGraph S T).symm⟩
  rw [treeOrderLeGraph_eq_iInter]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun u ↦ isClosed_iInter fun w ↦ ?_
    exact (((hS u).isClosed_compl.preimage continuous_fst).union
      ((isClopen_treeMapOfSeq_ne u w).isClosed.preimage continuous_snd)).union
      ((hT w).preimage continuous_fst)
  · refine isClosed_iInter fun u ↦ isClosed_iInter fun a ↦ ?_
    exact ((hS (u ++ [a])).isClosed_compl.preimage continuous_fst).union
      ((isClopen_exists_append_treeMapOfSeq u a).isClosed.preimage continuous_snd)

/-- On a Polish space `X`, if `{x | u ∈ S x}` is open and `{x | u ∈ T x}` is closed for every
`u : List ℕ`, then `{x | TreeOrderLe (S x) (T x)}` is analytic. -/
theorem analyticSet_treeOrderLe_of_isOpen_isClosed {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {S T : X → tree ℕ}
    (hS : ∀ u : List ℕ, IsOpen {x : X | u ∈ S x})
    (hT : ∀ u : List ℕ, IsClosed {x : X | u ∈ T x}) :
    AnalyticSet {x : X | TreeOrderLe (S x) (T x)} :=
  (isProjectiveSigma_one_treeOrderLe hS hT).analyticSet

/-- On a Polish space `X`, if `{x | u ∈ S x}` and `{x | u ∈ T x}` are closed for every
`u : List ℕ`, then `{x | TreeOrderLe (S x) (T x)}` is analytic. -/
theorem analyticSet_treeOrderLe_of_isClosed {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {S T : X → tree ℕ}
    (hS : ∀ u : List ℕ, IsClosed {x : X | u ∈ S x})
    (hT : ∀ u : List ℕ, IsClosed {x : X | u ∈ T x}) :
    AnalyticSet {x : X | TreeOrderLe (S x) (T x)} := by
  let _ : MeasurableSpace (X × (ℕ → ℕ)) := borel (X × (ℕ → ℕ))
  have _ : BorelSpace (X × (ℕ → ℕ)) := ⟨rfl⟩
  have hmeas : MeasurableSet (treeOrderLeGraph S T) := by
    rw [treeOrderLeGraph_eq_iInter]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun w ↦ ?_
      have h1 : MeasurableSet (Prod.fst ⁻¹' {x : X | u ∈ S x}ᶜ : Set (X × (ℕ → ℕ))) :=
        ((hS u).isOpen_compl.preimage continuous_fst).measurableSet
      have h2 : MeasurableSet
          (Prod.snd ⁻¹' {α : ℕ → ℕ | treeMapOfSeq α u ≠ w} : Set (X × (ℕ → ℕ))) :=
        ((isClopen_treeMapOfSeq_ne u w).isClosed.preimage continuous_snd).measurableSet
      have h3 : MeasurableSet (Prod.fst ⁻¹' {x : X | w ∈ T x} : Set (X × (ℕ → ℕ))) :=
        ((hT w).preimage continuous_fst).measurableSet
      exact (h1.union h2).union h3
    · refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun a ↦ ?_
      have h1 : MeasurableSet
          (Prod.fst ⁻¹' {x : X | u ++ [a] ∈ S x}ᶜ : Set (X × (ℕ → ℕ))) :=
        ((hS (u ++ [a])).isOpen_compl.preimage continuous_fst).measurableSet
      have h2 : MeasurableSet (Prod.snd ⁻¹'
          {α : ℕ → ℕ | ∃ b : ℕ, treeMapOfSeq α (u ++ [a]) = treeMapOfSeq α u ++ [b]} :
          Set (X × (ℕ → ℕ))) :=
        ((isClopen_exists_append_treeMapOfSeq u a).isClosed.preimage
          continuous_snd).measurableSet
      exact h1.union h2
  rw [← fst_image_treeOrderLeGraph S T]
  exact hmeas.analyticSet.image_of_continuous continuous_fst

/-- On a Polish space `X`, if `{x | u ∈ S x}` and `{x | u ∈ T x}` are closed for every
`u : List ℕ`, then `{x | ¬ TreeOrderLe (S x) (T x)}` is coanalytic. -/
theorem isCoanalyticSet_not_treeOrderLe_of_isClosed {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {S T : X → tree ℕ}
    (hS : ∀ u : List ℕ, IsClosed {x : X | u ∈ S x})
    (hT : ∀ u : List ℕ, IsClosed {x : X | u ∈ T x}) :
    IsCoanalyticSet {x : X | ¬ TreeOrderLe (S x) (T x)} := by
  rw [isCoanalyticSet_iff, compl_ofPred]
  simpa only [not_not] using analyticSet_treeOrderLe_of_isClosed hS hT

/-- If `{x | u ∈ T x}` is closed for every `u : List ℕ`, then `{x | Tree.IsWellFounded (T x)}`
belongs to $\boldsymbol{\Pi}^1_1(X)$. -/
theorem isProjectivePi_one_isWellFounded_of_isClosed {X : Type*} [TopologicalSpace X]
    {T : X → tree ℕ} (hT : ∀ u : List ℕ, IsClosed {x : X | u ∈ T x}) :
    IsProjectivePi 1 {x : X | Tree.IsWellFounded (T x)} := by
  rw [isProjectivePi_iff, compl_ofPred]
  let G : Set (X × (ℕ → ℕ)) :=
    ⋂ u : List ℕ, (Prod.snd ⁻¹' (wordCylinder u)ᶜ) ∪ (Prod.fst ⁻¹' {x : X | u ∈ T x})
  have hG : IsClosed G := isClosed_iInter fun u ↦
    ((isOpen_wordCylinder u).isClosed_compl.preimage continuous_snd).union
      ((hT u).preimage continuous_fst)
  refine ⟨G, hG, ?_⟩
  ext x
  simp only [mem_ofPred_eq, Tree.not_isWellFounded_iff, mem_image, Prod.exists,
    exists_and_right, exists_eq_right, G, mem_iInter, mem_union, mem_preimage, mem_compl_iff]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun u ↦ ?_⟩, fun ⟨α, hα⟩ ↦ ⟨α, fun n ↦ ?_⟩⟩
  · by_cases hu : α ∈ wordCylinder u
    · refine Or.inr ?_
      have hlen := mem_wordCylinder_iff_seqPrefix_eq.mp hu
      rw [← hlen, seqPrefix_def]
      exact hα u.length
    · exact Or.inl hu
  · have hmem : α ∈ wordCylinder (seqPrefix α n) := self_mem_wordCylinder_seqPrefix α n
    have hres := (hα (seqPrefix α n)).resolve_left (not_not.mpr hmem)
    rwa [seqPrefix_def] at hres

/-- On a Polish space `X`, if `{x | u ∈ T x}` is closed for every `u : List ℕ`, then
`{x | Tree.IsWellFounded (T x)}` is coanalytic. -/
theorem isCoanalyticSet_isWellFounded_of_isClosed {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {T : X → tree ℕ} (hT : ∀ u : List ℕ, IsClosed {x : X | u ∈ T x}) :
    IsCoanalyticSet {x : X | Tree.IsWellFounded (T x)} := by
  rw [isCoanalyticSet_iff, ← isProjectiveSigma_one_iff_analyticSet]
  exact (isProjectivePi_one_isWellFounded_of_isClosed hT).isProjectiveSigma_compl

end AnalyticityOfComparison

end TreeOrderComparison

section NonBorelSeparability

/-- Left universal $\boldsymbol{\Pi}^1_1$ set on Baire space `ℕ → ℕ`, extracting the first
universal index via `baireProdHomeomorph.symm`. -/
def universalPiPairLeft : Set (ℕ → ℕ) :=
  {γ : ℕ → ℕ | ((baireProdHomeomorph.symm γ).1, γ) ∈ universalProjectivePi 1 (ℕ → ℕ)}

/-- Definitional unfolding of `Descriptive.universalPiPairLeft`. -/
lemma universalPiPairLeft_def :
    universalPiPairLeft =
      {γ : ℕ → ℕ | ((baireProdHomeomorph.symm γ).1, γ) ∈ universalProjectivePi 1 (ℕ → ℕ)} :=
  rfl

/-- Membership characterization for `Descriptive.universalPiPairLeft`. -/
@[grind =]
lemma mem_universalPiPairLeft {γ : ℕ → ℕ} :
    γ ∈ universalPiPairLeft ↔
      ((baireProdHomeomorph.symm γ).1, γ) ∈ universalProjectivePi 1 (ℕ → ℕ) := Iff.rfl

/-- Right universal $\boldsymbol{\Pi}^1_1$ set on Baire space `ℕ → ℕ`, extracting the second
universal index via `baireProdHomeomorph.symm`. -/
def universalPiPairRight : Set (ℕ → ℕ) :=
  {γ : ℕ → ℕ | ((baireProdHomeomorph.symm γ).2, γ) ∈ universalProjectivePi 1 (ℕ → ℕ)}

/-- Definitional unfolding of `Descriptive.universalPiPairRight`. -/
lemma universalPiPairRight_def :
    universalPiPairRight =
      {γ : ℕ → ℕ | ((baireProdHomeomorph.symm γ).2, γ) ∈ universalProjectivePi 1 (ℕ → ℕ)} :=
  rfl

/-- Membership characterization for `Descriptive.universalPiPairRight`. -/
@[grind =]
lemma mem_universalPiPairRight {γ : ℕ → ℕ} :
    γ ∈ universalPiPairRight ↔
      ((baireProdHomeomorph.symm γ).2, γ) ∈ universalProjectivePi 1 (ℕ → ℕ) := Iff.rfl

/-- `Descriptive.universalPiPairLeft` belongs to $\boldsymbol{\Pi}^1_1(\mathbb{N} \to \mathbb{N})$.
-/
theorem isProjectivePi_one_universalPiPairLeft : IsProjectivePi 1 universalPiPairLeft :=
  (isProjectivePi_universalProjectivePi (ℕ → ℕ) 1).preimage
    ((continuous_fst.comp baireProdHomeomorph.symm.continuous).prodMk continuous_id)

/-- `Descriptive.universalPiPairRight` belongs to
$\boldsymbol{\Pi}^1_1(\mathbb{N} \to \mathbb{N})$. -/
theorem isProjectivePi_one_universalPiPairRight : IsProjectivePi 1 universalPiPairRight :=
  (isProjectivePi_universalProjectivePi (ℕ → ℕ) 1).preimage
    ((continuous_snd.comp baireProdHomeomorph.symm.continuous).prodMk continuous_id)

/-- Simultaneous diagonal universality of `(universalPiPairLeft, universalPiPairRight)`: for any
two $\boldsymbol{\Pi}^1_1$ sets `A₀, A₁ ⊆ ℕ → ℕ`, there is a single point `γ : ℕ → ℕ` agreeing
with membership in `A₀` on `universalPiPairLeft` and with `A₁` on `universalPiPairRight`. -/
theorem exists_mem_universalPiPair_iff {A₀ A₁ : Set (ℕ → ℕ)}
    (h₀ : IsProjectivePi 1 A₀) (h₁ : IsProjectivePi 1 A₁) :
    ∃ γ : ℕ → ℕ, (γ ∈ universalPiPairLeft ↔ γ ∈ A₀) ∧ (γ ∈ universalPiPairRight ↔ γ ∈ A₁) := by
  obtain ⟨α₀, hα₀⟩ := exists_section_universalProjectivePi_eq h₀
  obtain ⟨α₁, hα₁⟩ := exists_section_universalProjectivePi_eq h₁
  refine ⟨baireProdHomeomorph (α₀, α₁), ?_, ?_⟩
  · simpa [mem_universalPiPairLeft] using Set.ext_iff.mp hα₀ (baireProdHomeomorph (α₀, α₁))
  · simpa [mem_universalPiPairRight] using Set.ext_iff.mp hα₁ (baireProdHomeomorph (α₀, α₁))

/-- Left Lusin--Sierpiński reduction set `reductionLeft T₀ T₁` of two tree families
`T₀, T₁ : X → tree ℕ`: `{x | Tree.IsWellFounded (T₀ x) ∧ ¬ TreeOrderLe (T₁ x) (T₀ x)}`. -/
def reductionLeft {X : Type*} (T₀ T₁ : X → tree ℕ) : Set X :=
  {x : X | Tree.IsWellFounded (T₀ x) ∧ ¬ TreeOrderLe (T₁ x) (T₀ x)}

/-- Definitional unfolding of `Descriptive.reductionLeft`. -/
lemma reductionLeft_def {X : Type*} (T₀ T₁ : X → tree ℕ) :
    reductionLeft T₀ T₁ =
      {x : X | Tree.IsWellFounded (T₀ x) ∧ ¬ TreeOrderLe (T₁ x) (T₀ x)} := rfl

/-- Membership characterization for `Descriptive.reductionLeft`. -/
@[simp, grind =]
lemma mem_reductionLeft {X : Type*} {T₀ T₁ : X → tree ℕ} {x : X} :
    x ∈ reductionLeft T₀ T₁ ↔
      Tree.IsWellFounded (T₀ x) ∧ ¬ TreeOrderLe (T₁ x) (T₀ x) := Iff.rfl

/-- Right Lusin--Sierpiński reduction set `reductionRight T₀ T₁` of two tree families
`T₀, T₁ : X → tree ℕ`:
`{x | Tree.IsWellFounded (T₁ x) ∧ ¬ TreeOrderLe (T₀ x) (consRoot (T₁ x))}`. -/
def reductionRight {X : Type*} (T₀ T₁ : X → tree ℕ) : Set X :=
  {x : X | Tree.IsWellFounded (T₁ x) ∧ ¬ TreeOrderLe (T₀ x) (consRoot (T₁ x))}

/-- Definitional unfolding of `Descriptive.reductionRight`. -/
lemma reductionRight_def {X : Type*} (T₀ T₁ : X → tree ℕ) :
    reductionRight T₀ T₁ =
      {x : X | Tree.IsWellFounded (T₁ x) ∧ ¬ TreeOrderLe (T₀ x) (consRoot (T₁ x))} := rfl

/-- Membership characterization for `Descriptive.reductionRight`. -/
@[simp, grind =]
lemma mem_reductionRight {X : Type*} {T₀ T₁ : X → tree ℕ} {x : X} :
    x ∈ reductionRight T₀ T₁ ↔
      Tree.IsWellFounded (T₁ x) ∧ ¬ TreeOrderLe (T₀ x) (consRoot (T₁ x)) := Iff.rfl

/-- For any two tree families `T₀, T₁ : X → tree ℕ`, the reduction sets `reductionLeft T₀ T₁`
and `reductionRight T₀ T₁` are disjoint. -/
theorem disjoint_reduction {X : Type*} (T₀ T₁ : X → tree ℕ) :
    Disjoint (reductionLeft T₀ T₁) (reductionRight T₀ T₁) := by
  rw [disjoint_left]
  rintro x ⟨h0, hn0⟩ ⟨h1, hn1⟩
  rcases lt_or_ge (Tree.rank (T₁ x)) (Tree.rank (T₀ x)) with hlt | hle
  · exact hn0 (rank_lt_treeOrderLe h1 h0 hlt)
  · have hlt_succ : Tree.rank (T₀ x) < Tree.rank (consRoot (T₁ x)) := by
      rw [rank_consRoot_of_isWellFounded h1, Order.lt_succ_iff]
      exact hle
    exact hn1 (rank_lt_treeOrderLe h0 (isWellFounded_consRoot_iff.mpr h1) hlt_succ)

/-- `reductionLeft T₀ T₁` is contained in `{x | Tree.IsWellFounded (T₀ x)}`. -/
lemma reductionLeft_subset {X : Type*} (T₀ T₁ : X → tree ℕ) :
    reductionLeft T₀ T₁ ⊆ {x : X | Tree.IsWellFounded (T₀ x)} :=
  fun _ hx ↦ hx.1

/-- `reductionRight T₀ T₁` is contained in `{x | Tree.IsWellFounded (T₁ x)}`. -/
lemma reductionRight_subset {X : Type*} (T₀ T₁ : X → tree ℕ) :
    reductionRight T₀ T₁ ⊆ {x : X | Tree.IsWellFounded (T₁ x)} :=
  fun _ hx ↦ hx.1

/-- The difference `{x | Tree.IsWellFounded (T₀ x)} \ {x | Tree.IsWellFounded (T₁ x)}` is
contained in `reductionLeft T₀ T₁`. -/
theorem sdiff_subset_reductionLeft {X : Type*} (T₀ T₁ : X → tree ℕ) :
    {x : X | Tree.IsWellFounded (T₀ x)} \ {x : X | Tree.IsWellFounded (T₁ x)} ⊆
      reductionLeft T₀ T₁ := by
  rintro x ⟨h0, hn1⟩
  exact ⟨h0, fun hle ↦ hn1 (hle.isWellFounded h0)⟩

/-- The difference `{x | Tree.IsWellFounded (T₁ x)} \ {x | Tree.IsWellFounded (T₀ x)}` is
contained in `reductionRight T₀ T₁`. -/
theorem sdiff_subset_reductionRight {X : Type*} (T₀ T₁ : X → tree ℕ) :
    {x : X | Tree.IsWellFounded (T₁ x)} \ {x : X | Tree.IsWellFounded (T₀ x)} ⊆
      reductionRight T₀ T₁ := by
  rintro x ⟨h1, hn0⟩
  refine ⟨h1, fun hle ↦ hn0 (hle.isWellFounded ?_)⟩
  exact isWellFounded_consRoot_iff.mpr h1

/-- Left canonical disjoint non-Borel-separable coanalytic set on Baire space `ℕ → ℕ`. -/
noncomputable def coanalyticReductionLeft : Set (ℕ → ℕ) :=
  reductionLeft (projectivePiTree isProjectivePi_one_universalPiPairLeft)
    (projectivePiTree isProjectivePi_one_universalPiPairRight)

/-- Definitional unfolding of `Descriptive.coanalyticReductionLeft`. -/
lemma coanalyticReductionLeft_def :
    coanalyticReductionLeft =
      reductionLeft (projectivePiTree isProjectivePi_one_universalPiPairLeft)
        (projectivePiTree isProjectivePi_one_universalPiPairRight) := rfl

/-- Right canonical disjoint non-Borel-separable coanalytic set on Baire space `ℕ → ℕ`. -/
noncomputable def coanalyticReductionRight : Set (ℕ → ℕ) :=
  reductionRight (projectivePiTree isProjectivePi_one_universalPiPairLeft)
    (projectivePiTree isProjectivePi_one_universalPiPairRight)

/-- Definitional unfolding of `Descriptive.coanalyticReductionRight`. -/
lemma coanalyticReductionRight_def :
    coanalyticReductionRight =
      reductionRight (projectivePiTree isProjectivePi_one_universalPiPairLeft)
        (projectivePiTree isProjectivePi_one_universalPiPairRight) := rfl

/-- `Descriptive.coanalyticReductionLeft` is a coanalytic subset of Baire space `ℕ → ℕ`. -/
theorem isCoanalyticSet_coanalyticReductionLeft : IsCoanalyticSet coanalyticReductionLeft := by
  let T₀ := projectivePiTree isProjectivePi_one_universalPiPairLeft
  let T₁ := projectivePiTree isProjectivePi_one_universalPiPairRight
  have h0 : IsCoanalyticSet {γ : ℕ → ℕ | Tree.IsWellFounded (T₀ γ)} :=
    isCoanalyticSet_isWellFounded_of_isClosed fun u ↦
      (isClopen_mem_projectivePiTree isProjectivePi_one_universalPiPairLeft u).isClosed
  have h1 : IsCoanalyticSet {γ : ℕ → ℕ | ¬ TreeOrderLe (T₁ γ) (T₀ γ)} :=
    isCoanalyticSet_not_treeOrderLe_of_isClosed
      (fun u ↦ (isClopen_mem_projectivePiTree isProjectivePi_one_universalPiPairRight u).isClosed)
      (fun u ↦ (isClopen_mem_projectivePiTree isProjectivePi_one_universalPiPairLeft u).isClosed)
  exact h0.inter h1

/-- `Descriptive.coanalyticReductionRight` is a coanalytic subset of Baire space `ℕ → ℕ`. -/
theorem isCoanalyticSet_coanalyticReductionRight : IsCoanalyticSet coanalyticReductionRight := by
  let T₀ := projectivePiTree isProjectivePi_one_universalPiPairLeft
  let T₁ := projectivePiTree isProjectivePi_one_universalPiPairRight
  have h1 : IsCoanalyticSet {γ : ℕ → ℕ | Tree.IsWellFounded (T₁ γ)} :=
    isCoanalyticSet_isWellFounded_of_isClosed fun u ↦
      (isClopen_mem_projectivePiTree isProjectivePi_one_universalPiPairRight u).isClosed
  have h0 : IsCoanalyticSet {γ : ℕ → ℕ | ¬ TreeOrderLe (T₀ γ) (consRoot (T₁ γ))} :=
    isCoanalyticSet_not_treeOrderLe_of_isClosed
      (fun u ↦ (isClopen_mem_projectivePiTree isProjectivePi_one_universalPiPairLeft u).isClosed)
      (fun u ↦ (isClopen_mem_consRoot
        (isClopen_mem_projectivePiTree isProjectivePi_one_universalPiPairRight) u).isClosed)
  exact h1.inter h0

/-- `Descriptive.coanalyticReductionLeft` and `Descriptive.coanalyticReductionRight` are disjoint.
-/
theorem disjoint_coanalyticReduction :
    Disjoint coanalyticReductionLeft coanalyticReductionRight :=
  disjoint_reduction _ _

/-- **Non-Borel-separability of `coanalyticReductionLeft` and `coanalyticReductionRight`**: no
Borel measurable subset of Baire space `ℕ → ℕ` separates `coanalyticReductionLeft` from
`coanalyticReductionRight`. -/
theorem not_areBorelSeparated_coanalyticReduction :
    ¬ AreBorelSeparated coanalyticReductionLeft coanalyticReductionRight := by
  intro hsep
  obtain ⟨B, hBmeas, hC₀B, hC₁B⟩ := areBorelSeparated_iff_subset_compl.mp hsep
  have hBc_pi : IsProjectivePi 1 Bᶜ := hBmeas.compl.isProjectiveDelta_one.isProjectivePi
  have hB_pi : IsProjectivePi 1 B := hBmeas.isProjectiveDelta_one.isProjectivePi
  obtain ⟨γ, hγ0, hγ1⟩ := exists_mem_universalPiPair_iff hBc_pi hB_pi
  let T₀ := projectivePiTree isProjectivePi_one_universalPiPairLeft
  let T₁ := projectivePiTree isProjectivePi_one_universalPiPairRight
  have hT₀ : Tree.IsWellFounded (T₀ γ) ↔ γ ∈ universalPiPairLeft :=
    isWellFounded_projectivePiTree_iff isProjectivePi_one_universalPiPairLeft γ
  have hT₁ : Tree.IsWellFounded (T₁ γ) ↔ γ ∈ universalPiPairRight :=
    isWellFounded_projectivePiTree_iff isProjectivePi_one_universalPiPairRight γ
  by_cases hγB : γ ∈ B
  · have hmem1 : γ ∈ universalPiPairRight := hγ1.mpr hγB
    have hnmem0 : γ ∉ universalPiPairLeft := fun h ↦ hγ0.mp h hγB
    have hC₁ : γ ∈ coanalyticReductionRight :=
      sdiff_subset_reductionRight T₀ T₁ ⟨hT₁.mpr hmem1, fun h ↦ hnmem0 (hT₀.mp h)⟩
    exact hC₁B hC₁ hγB
  · have hmem0 : γ ∈ universalPiPairLeft := hγ0.mpr hγB
    have hnmem1 : γ ∉ universalPiPairRight := fun h ↦ hγB (hγ1.mp h)
    have hC₀ : γ ∈ coanalyticReductionLeft :=
      sdiff_subset_reductionLeft T₀ T₁ ⟨hT₀.mpr hmem0, fun h ↦ hnmem1 (hT₁.mp h)⟩
    exact hγB (hC₀B hC₀)

/-- **Failure of Borel separation for $\boldsymbol{\Pi}^1_1$ in Baire space**: there exist two
disjoint coanalytic subsets `C₀, C₁ ⊆ (ℕ → ℕ)` that are not Borel-separated. -/
theorem exists_disjoint_isCoanalyticSet_not_areBorelSeparated_baire :
    ∃ C₀ C₁ : Set (ℕ → ℕ),
      IsCoanalyticSet C₀ ∧ IsCoanalyticSet C₁ ∧ Disjoint C₀ C₁ ∧ ¬ AreBorelSeparated C₀ C₁ :=
  ⟨coanalyticReductionLeft, coanalyticReductionRight,
    isCoanalyticSet_coanalyticReductionLeft, isCoanalyticSet_coanalyticReductionRight,
    disjoint_coanalyticReduction, not_areBorelSeparated_coanalyticReduction⟩

/-- Boldface projective $\boldsymbol{\Pi}^1_1$ formulation of failure of Borel separation in Baire
space `ℕ → ℕ`. -/
theorem exists_disjoint_isProjectivePi_one_not_areBorelSeparated_baire :
    ∃ C₀ C₁ : Set (ℕ → ℕ),
      IsProjectivePi 1 C₀ ∧ IsProjectivePi 1 C₁ ∧ Disjoint C₀ C₁ ∧ ¬ AreBorelSeparated C₀ C₁ := by
  refine ⟨coanalyticReductionLeft, coanalyticReductionRight, ?_, ?_,
    disjoint_coanalyticReduction, not_areBorelSeparated_coanalyticReduction⟩
  · rw [isProjectivePi_iff, isProjectiveSigma_one_iff_analyticSet]
    exact isCoanalyticSet_coanalyticReductionLeft.analyticSet_compl
  · rw [isProjectivePi_iff, isProjectiveSigma_one_iff_analyticSet]
    exact isCoanalyticSet_coanalyticReductionRight.analyticSet_compl

/-- **Failure of Borel separation for $\boldsymbol{\Pi}^1_1$ on arbitrary uncountable Polish
spaces**: for every uncountable Polish space `X` equipped with its Borel $\sigma$-algebra, there
exist disjoint coanalytic subsets `C₀, C₁ ⊆ X` that are not Borel-separated. -/
theorem exists_disjoint_isCoanalyticSet_not_areBorelSeparated_of_polish {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hunc : ¬ (univ : Set X).Countable) :
    ∃ C₀ C₁ : Set X,
      IsCoanalyticSet C₀ ∧ IsCoanalyticSet C₁ ∧ Disjoint C₀ C₁ ∧ ¬ AreBorelSeparated C₀ C₁ := by
  obtain ⟨h, hc, hinj⟩ := exists_nat_nat_continuous_injective_of_polish hunc
  have hemb : MeasurableEmbedding h := hc.measurableEmbedding hinj
  have hrange : MeasurableSet (range h) := hemb.measurableSet_range
  obtain ⟨C₀, C₁, hC₀, hC₁, hdisj, hnotsep⟩ :=
    exists_disjoint_isCoanalyticSet_not_areBorelSeparated_baire
  have hcompl_eq : ∀ C : Set (ℕ → ℕ), (h '' C)ᶜ = (range h)ᶜ ∪ (h '' Cᶜ) := by
    intro C
    ext x
    simp only [mem_compl_iff, mem_image, mem_union, mem_range]
    constructor
    · intro hx
      by_cases hxr : ∃ γ : ℕ → ℕ, h γ = x
      · obtain ⟨γ, rfl⟩ := hxr
        exact Or.inr ⟨γ, fun hγC ↦ hx ⟨γ, hγC, rfl⟩, rfl⟩
      · exact Or.inl hxr
    · rintro (hnotr | ⟨γ, hγC, rfl⟩)
      · rintro ⟨γ, -, rfl⟩
        exact hnotr ⟨γ, rfl⟩
      · rintro ⟨γ', hγ'C, hEq⟩
        exact hγC (hinj hEq ▸ hγ'C)
  have himg_co : ∀ {C : Set (ℕ → ℕ)}, IsCoanalyticSet C → IsCoanalyticSet (h '' C) := by
    intro C hC
    rw [isCoanalyticSet_iff, hcompl_eq C]
    exact hrange.compl.analyticSet.union (hC.analyticSet_compl.image_of_continuous hc)
  refine ⟨h '' C₀, h '' C₁, himg_co hC₀, himg_co hC₁,
    Disjoint.image hdisj hinj.injOn (subset_univ _) (subset_univ _), fun hsep ↦ hnotsep ?_⟩
  obtain ⟨B, hBmeas, h0B, h1B⟩ := areBorelSeparated_iff.mp hsep
  refine areBorelSeparated_iff.mpr ⟨h ⁻¹' B, hc.measurable hBmeas, ?_, ?_⟩
  · exact (subset_preimage_image h C₀).trans (preimage_mono h0B)
  · rw [eq_empty_iff_forall_notMem]
    intro γ ⟨hγ1, hγB⟩
    have hmem : h γ ∈ (h '' C₁) ∩ B := ⟨mem_image_of_mem h hγ1, hγB⟩
    rw [h1B] at hmem
    exact hmem

/-- Boldface projective $\boldsymbol{\Pi}^1_1$ formulation of failure of Borel separation on any
uncountable Polish space `X` equipped with its Borel $\sigma$-algebra. -/
theorem exists_disjoint_isProjectivePi_one_not_areBorelSeparated_of_polish {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hunc : ¬ (univ : Set X).Countable) :
    ∃ C₀ C₁ : Set X,
      IsProjectivePi 1 C₀ ∧ IsProjectivePi 1 C₁ ∧ Disjoint C₀ C₁ ∧ ¬ AreBorelSeparated C₀ C₁ := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hdisj, hnotsep⟩ :=
    exists_disjoint_isCoanalyticSet_not_areBorelSeparated_of_polish hunc
  refine ⟨C₀, C₁, ?_, ?_, hdisj, hnotsep⟩
  · rw [isProjectivePi_iff, isProjectiveSigma_one_iff_analyticSet]
    exact hC₀.analyticSet_compl
  · rw [isProjectivePi_iff, isProjectiveSigma_one_iff_analyticSet]
    exact hC₁.analyticSet_compl

end NonBorelSeparability

section ContrastAndWitnesses

/-- **Positive separation contrast (Lusin separation for $\boldsymbol{\Sigma}^1_1$)**: in any
Polish space `X` equipped with its Borel $\sigma$-algebra, any two disjoint
$\boldsymbol{\Sigma}^1_1$ (analytic) sets are Borel-separated, in direct contrast with
`exists_disjoint_isProjectivePi_one_not_areBorelSeparated_of_polish`. -/
theorem areBorelSeparated_of_isProjectiveSigma_one {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A₀ A₁ : Set X}
    (h₀ : IsProjectiveSigma 1 A₀) (h₁ : IsProjectiveSigma 1 A₁) (hdisj : Disjoint A₀ A₁) :
    AreBorelSeparated A₀ A₁ :=
  areBorelSeparated_of_analyticSet h₀.analyticSet h₁.analyticSet hdisj

/-- Concrete uncountable Polish-space witness on the real line `ℝ`: there exist disjoint
coanalytic subsets `C₀, C₁ ⊆ ℝ` that are not Borel-separated. -/
theorem exists_disjoint_isCoanalyticSet_not_areBorelSeparated_real :
    ∃ C₀ C₁ : Set ℝ,
      IsCoanalyticSet C₀ ∧ IsCoanalyticSet C₁ ∧ Disjoint C₀ C₁ ∧ ¬ AreBorelSeparated C₀ C₁ :=
  exists_disjoint_isCoanalyticSet_not_areBorelSeparated_of_polish Cardinal.not_countable_real

/-- Non-vacuity witness: `Descriptive.coanalyticReductionLeft` is nonempty. -/
theorem coanalyticReductionLeft_nonempty : coanalyticReductionLeft.Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  apply not_areBorelSeparated_coanalyticReduction
  rw [hempty]
  exact areBorelSeparated_empty_left coanalyticReductionRight

/-- Non-vacuity witness: `Descriptive.coanalyticReductionRight` is nonempty. -/
theorem coanalyticReductionRight_nonempty : coanalyticReductionRight.Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  apply not_areBorelSeparated_coanalyticReduction
  rw [hempty]
  exact areBorelSeparated_empty_right coanalyticReductionLeft

/-- Positive Borel-separation witness on Baire space `ℕ → ℕ`: the clopen (hence coanalytic)
cylinders `{γ | γ 0 = 0}` and `{γ | γ 0 = 1}` are disjoint coanalytic sets that are
Borel-separated. -/
theorem areBorelSeparated_baire_clopen_coanalytic_witness :
    IsCoanalyticSet {γ : ℕ → ℕ | γ 0 = 0} ∧
      IsCoanalyticSet {γ : ℕ → ℕ | γ 0 = 1} ∧
      Disjoint {γ : ℕ → ℕ | γ 0 = 0} {γ : ℕ → ℕ | γ 0 = 1} ∧
      AreBorelSeparated {γ : ℕ → ℕ | γ 0 = 0} {γ : ℕ → ℕ | γ 0 = 1} := by
  have h0 : MeasurableSet {γ : ℕ → ℕ | γ 0 = 0} :=
    (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
  have h1 : MeasurableSet {γ : ℕ → ℕ | γ 0 = 1} :=
    (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
  have hdisj : Disjoint {γ : ℕ → ℕ | γ 0 = 0} {γ : ℕ → ℕ | γ 0 = 1} := by
    rw [disjoint_left]
    intro γ hγ0 hγ1
    simp only [mem_ofPred_eq] at hγ0 hγ1
    omega
  exact ⟨isCoanalyticSet_of_measurableSet h0, isCoanalyticSet_of_measurableSet h1, hdisj,
    areBorelSeparated_of_analyticSet h0.analyticSet h1.analyticSet hdisj⟩

/-- Positive witness for `Descriptive.closedComplementTree`: for `D 0 = {γ | γ 0 = 0}` and
`w 0 = []`, any `γ` with `γ 0 = 0` yields a well-founded tree. -/
lemma isWellFounded_closedComplementTree_witness_pos (γ : ℕ → ℕ) (hγ : γ 0 = 0) :
    Tree.IsWellFounded
      (closedComplementTree (fun n ↦ if n = 0 then {δ : ℕ → ℕ | δ 0 = 0} else ∅)
        (fun _ ↦ []) γ) := by
  rw [Tree.isWellFounded_iff_forall_exists_notMem]
  intro f
  refine ⟨1, fun hmem ↦ ?_⟩
  have hmem' := hmem
  rw [mem_closedComplementTree_iff] at hmem'
  exact hmem' 0 (by simp) (List.nil_prefix) hγ

/-- Negative non-tautology witness for `Descriptive.closedComplementTree`: for the same family
`D 0 = {γ | γ 0 = 0}` and `w 0 = []`, any `γ` with `γ 0 = 1` yields an ill-founded tree. -/
lemma not_isWellFounded_closedComplementTree_witness_neg (γ : ℕ → ℕ) (hγ : γ 0 = 1) :
    ¬ Tree.IsWellFounded
      (closedComplementTree (fun n ↦ if n = 0 then {δ : ℕ → ℕ | δ 0 = 0} else ∅)
        (fun _ ↦ []) γ) := by
  rw [Tree.not_isWellFounded_iff]
  refine ⟨fun _ ↦ 0, fun n ↦ ?_⟩
  rw [mem_closedComplementTree_iff]
  intro k _ _
  split_ifs with hk
  · simp only [mem_ofPred_eq]
    omega
  · exact id

/-- Positive witness for `Descriptive.TreeOrderLe` and `Descriptive.consRoot`:
`rootOnlyTree ℕ` embeds into `consRoot (rootOnlyTree ℕ)`. -/
lemma treeOrderLe_consRoot_rootOnlyTree :
    TreeOrderLe (Tree.rootOnlyTree ℕ) (consRoot (Tree.rootOnlyTree ℕ)) :=
  treeOrderLe_consRoot (Tree.rootOnlyTree ℕ)

/-- Negative non-tautology witness for `Descriptive.TreeOrderLe` and `Descriptive.consRoot`:
`consRoot (rootOnlyTree ℕ)` has rank `2` whereas `rootOnlyTree ℕ` has rank `1`, so
`¬ TreeOrderLe (consRoot (rootOnlyTree ℕ)) (rootOnlyTree ℕ)`. -/
lemma not_treeOrderLe_consRoot_rootOnlyTree :
    ¬ TreeOrderLe (consRoot (Tree.rootOnlyTree ℕ)) (Tree.rootOnlyTree ℕ) := by
  have hwf_root : Tree.IsWellFounded (Tree.rootOnlyTree ℕ) := by
    rw [Tree.isWellFounded_iff_body_eq_empty, Tree.body_rootOnlyTree]
  have hrank_root : Tree.rank (Tree.rootOnlyTree ℕ) = 1 := by
    have hnil : [] ∈ Tree.rootOnlyTree ℕ := by simp
    rw [hwf_root.rank_eq_succ_iSup hnil]
    have hsub (a : ℕ) : Tree.subAt (Tree.rootOnlyTree ℕ) [a] = ⊥ := by
      ext u
      simp
    simp [hsub]
  have hrank_cons : Tree.rank (consRoot (Tree.rootOnlyTree ℕ)) = 2 := by
    rw [rank_consRoot_of_isWellFounded hwf_root, hrank_root]
    norm_num
  intro hle
  have hle_rank := hle.rank_le (isWellFounded_consRoot_iff.mpr hwf_root) hwf_root
  rw [hrank_cons, hrank_root] at hle_rank
  exact not_le_of_gt (by norm_num : (1 : Ordinal.{0}) < 2) hle_rank

/-- Negative non-tautology witness for `Descriptive.TreeOrderLe`: the full tree `⊤ : tree ℕ`
(which is ill-founded) is not `TreeOrderLe`-below the well-founded tree `Tree.rootOnlyTree ℕ`. -/
lemma not_treeOrderLe_top_rootOnlyTree :
    ¬ TreeOrderLe (⊤ : tree ℕ) (Tree.rootOnlyTree ℕ) := by
  have hwf_root : Tree.IsWellFounded (Tree.rootOnlyTree ℕ) := by
    rw [Tree.isWellFounded_iff_body_eq_empty, Tree.body_rootOnlyTree]
  have hnot_top : ¬ Tree.IsWellFounded (⊤ : tree ℕ) := by
    rw [Tree.not_isWellFounded_iff]
    exact ⟨fun _ ↦ 0, fun _ ↦ trivial⟩
  intro hle
  exact hnot_top (hle.isWellFounded hwf_root)

end ContrastAndWitnesses

end Descriptive
