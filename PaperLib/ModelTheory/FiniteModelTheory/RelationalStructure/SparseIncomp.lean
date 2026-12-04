/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure.Basic
public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure.IncidenceTree
import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset

/-!
# Sparse Incomparability and the Nešetřil–Tardif Finite Duality Converse

This module establishes the quantitative sparse lift (Erdős–Hajnal–Rödl–Nešetřil probabilistic
hypergraph lift), the sparse incomparability lemma for finite non-tree cores, and the converse
direction of the Nešetřil–Tardif homomorphism duality theorem over arbitrary purely relational
first-order languages `L : FirstOrder.Language.{u, v}` without nullary relation symbols:

1. **True-tuple carriers and cycle reflection along injective homomorphisms**: `TrueRelTuple L A`
   abbreviates the sigma type of true relation tuples of `A`. We show that
   `Finite (TrueRelTuple L A)` passes to every substructure (`Substructure.finite_relTuple`) and
   that any `L`-homomorphism `f : A →[L] B` with injective underlying map reflects incidence girth
   (`Hom.hasNoShortCycles_of_injective`, `Substructure.hasNoShortCycles`).
2. **Quantitative sparse lift (`exists_hom_hasNoShortCycles_and_not_nonemptyHom`)**: given finite
   relational structures `C` and `D` with `¬ NonemptyHom L C D` and any target girth `g : ℕ`, we
   construct a finite `L`-structure `G` (via product-Bernoulli alteration of uniform hypergraphs
   free of short Berge cycles and proper colorings, combined with minimal non-backtracking
   bipartite loop reduction) satisfying `NonemptyHom L G C`, `HasNoShortCycles L G g`, and
   `¬ NonemptyHom L G D`.
3. **Sparse incomparability (`sparse_incomparability`)**: when `C` is in addition a finite core
   that is not a tree structure, `G` also satisfies `¬ NonemptyHom L C G` (both when the incidence
   multigraph of `C` contains a cycle and when it is a disconnected forest).
4. **Nešetřil–Tardif finite duality converse (`exists_homEquiv_isTreeStructure_of_finite_dual`)**:
   if `(X, Y)` is a finite homomorphism duality pair with `¬ NonemptyHom L X Y`, then `X` is
   homomorphically equivalent to a finite tree structure `T` (and `IsTreeStructure L X` holds
   directly whenever `IsCore L X`).
5. **Non-vacuity and sharpness witnesses**: every positive-length directed cycle `directedCycle n`
   is a finite core (`isCore_directedCycle`), `sparse_incomparability` produces a finite digraph of
   girth `> 4` strictly between `C_3` and `E_1`, and oriented `K_{2, 2}` witnesses a non-tree
   left-hand member of a strict duality pair whose core retract is a tree structure.

## Main declarations

- `PaperLib.FirstOrder.Language.TrueRelTuple`,
  `PaperLib.FirstOrder.Language.Substructure.finite_relTuple`: sigma type of true relation tuples
  and finiteness inheritance for substructures.
- `PaperLib.FirstOrder.Language.Hom.hasNoShortCycles_of_injective`,
  `PaperLib.FirstOrder.Language.Substructure.hasNoShortCycles`: reflection of `HasNoShortCycles`
  along injective homomorphisms and substructures.
- `PaperLib.FirstOrder.Language.exists_hom_hasNoShortCycles_and_not_nonemptyHom`: quantitative
  high-girth homomorphism lift avoiding `D`.
- `PaperLib.FirstOrder.Language.sparse_incomparability`: sparse incomparability lemma for finite
  non-tree cores.
- `PaperLib.FirstOrder.Language.exists_homEquiv_isTreeStructure_of_finite_dual`,
  `PaperLib.FirstOrder.Language.exists_homEquiv_isTreeStructure_of_isDualityPair`,
  `PaperLib.FirstOrder.Language.isTreeStructure_of_isCore_of_finite_dual`,
  `PaperLib.FirstOrder.Language.isTreeStructure_of_isCore_of_isDualityPair`: Nešetřil–Tardif
  finite duality converse for finite duality pairs and general duality pairs.
- `PaperLib.FirstOrder.Language.isCore_directedCycle`,
  `PaperLib.FirstOrder.Language.exists_sparse_incomparable_between_directedCycle_and_edge`,
  `PaperLib.FirstOrder.Language.exists_not_isTreeStructure_with_isDualityPair_and_tree_homEquiv`:
  non-vacuity and sharpness witnesses in `FirstOrder.Language.graph`.
-/

public section

universe u v w w₁ w₂

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language Structure CategoryTheory
open scoped Graph

/-! ### 1. True-Tuple Carrier and Injective Cycle Reflection -/

section InjectiveCycleReflection

/-- The sigma type of all true relation tuples `⟨n, R, ⟨x, hx⟩⟩` in an `L`-structure `A`. -/
abbrev TrueRelTuple (L : Language.{u, v}) (A : Type w) [L.Structure A] :=
  Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x }

private abbrev RelEdge (L : Language.{u, v}) (A : Type w) [L.Structure A] :=
  Σ (n : ℕ) (R : L.Relations n), { x : Fin n → A // RelMap R x } × Fin n

private theorem relTuple_ext {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n₁ n₂ : ℕ} {R₁ : L.Relations n₁} {R₂ : L.Relations n₂}
    {x₁ : Fin n₁ → A} {x₂ : Fin n₂ → A} {hx₁ : RelMap R₁ x₁} {hx₂ : RelMap R₂ x₂}
    (h : (⟨n₁, R₁, ⟨x₁, hx₁⟩⟩ : TrueRelTuple L A) = ⟨n₂, R₂, ⟨x₂, hx₂⟩⟩) :
    ∃ hn : n₁ = n₂, hn ▸ R₁ = R₂ ∧ ∀ i : Fin n₁, x₁ i = x₂ (Fin.cast hn i) := by
  simp only [Sigma.mk.injEq] at h; rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq, Sigma.mk.injEq] at h; rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq, Subtype.mk.injEq] at h
  exact ⟨rfl, rfl, fun i ↦ congrFun h i⟩

private def homMapTuple {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B) (t : TrueRelTuple L A) : TrueRelTuple L B :=
  ⟨t.1, t.2.1, ⟨f ∘ t.2.2.1, f.map_rel t.2.1 t.2.2.1 t.2.2.2⟩⟩

private theorem homMapTuple_injective {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] {f : A →[L] B} (hf : Function.Injective f) :
    Function.Injective (homMapTuple f) := by
  rintro ⟨n₁, R₁, ⟨x₁, hx₁⟩⟩ ⟨n₂, R₂, ⟨x₂, hx₂⟩⟩ h
  dsimp only [homMapTuple] at h
  obtain ⟨rfl, rfl, hxx⟩ := relTuple_ext h
  have hx : x₁ = x₂ := funext fun i ↦ hf (hxx i)
  subst hx; rfl

/-- Every substructure of an `L`-structure with finitely many true relation tuples also has
finitely many true relation tuples. -/
theorem Substructure.finite_relTuple {L : Language.{u, v}} {A : Type w} [L.Structure A]
    [Finite (TrueRelTuple L A)] (S : L.Substructure A) : Finite (TrueRelTuple L S) :=
  Finite.of_injective (homMapTuple S.subtype.toHom) (homMapTuple_injective S.subtype.injective)

private def homMapIncidenceV {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B) :
    (A ⊕ TrueRelTuple L A) → (B ⊕ TrueRelTuple L B) :=
  Sum.map f (homMapTuple f)

private def homMapIncidenceE {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B) (e : RelEdge L A) : RelEdge L B :=
  ⟨e.1, e.2.1, ⟨f ∘ e.2.2.1.1, f.map_rel e.2.1 e.2.2.1.1 e.2.2.1.2⟩, e.2.2.2⟩

private theorem homMapIncidenceE_injective {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] {f : A →[L] B} (hf : Function.Injective f) :
    Function.Injective (homMapIncidenceE f) := by
  rintro ⟨n₁, R₁, ⟨x₁, hx₁⟩, i₁⟩ ⟨n₂, R₂, ⟨x₂, hx₂⟩, i₂⟩ h
  dsimp only [homMapIncidenceE] at h
  simp only [Sigma.mk.injEq] at h; rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq, Sigma.mk.injEq] at h; rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq, Prod.mk.injEq, Subtype.mk.injEq] at h
  rcases h with ⟨hxx, rfl⟩
  have hx : x₁ = x₂ := funext fun j ↦ hf (congrFun hxx j)
  subst hx; rfl

private def homLiftWalk {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B) :
    ∀ {u v : A ⊕ TrueRelTuple L A}, (incidenceGraph L A).Walk u v →
      (incidenceGraph L B).Walk (homMapIncidenceV f u) (homMapIncidenceV f v)
  | _, _, .nil => .nil
  | u, _, @Graph.Walk.cons _ _ _ _ y _ e h p =>
    have h' : (incidenceGraph L B).IsLink (homMapIncidenceE f e)
        (homMapIncidenceV f u) (homMapIncidenceV f y) := by
      rw [incidenceGraph_isLink_iff]
      exact congrArg (Sym2.map (homMapIncidenceV f)) h
    Graph.Walk.cons (homMapIncidenceE f e) h' (homLiftWalk f p)

private theorem homLiftWalk_length {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B)
    {u v : A ⊕ TrueRelTuple L A} (p : (incidenceGraph L A).Walk u v) :
    (homLiftWalk f p).length = p.length := by
  induction p <;> simp [homLiftWalk, *]

private theorem homLiftWalk_edges {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B)
    {u v : A ⊕ TrueRelTuple L A} (p : (incidenceGraph L A).Walk u v) :
    (homLiftWalk f p).edges = p.edges.map (homMapIncidenceE f) := by
  induction p <;> simp [homLiftWalk, *]

private theorem homLiftWalk_support {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (f : A →[L] B)
    {u v : A ⊕ TrueRelTuple L A} (p : (incidenceGraph L A).Walk u v) :
    (homLiftWalk f p).support = p.support.map (homMapIncidenceV f) := by
  induction p <;> simp [homLiftWalk, *]

/-- An `L`-homomorphism `f : A →[L] B` whose underlying map is injective reflects
`HasNoShortCycles`: if `B` has no short cycles up to girth `g`, then neither does `A`. -/
theorem Hom.hasNoShortCycles_of_injective {L : Language.{u, v}}
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (f : A →[L] B) (hf : Function.Injective f) {g : ℕ}
    (hB : HasNoShortCycles L B g) : HasNoShortCycles L A g := by
  rw [hasNoShortCycles_iff] at hB ⊢
  intro v p hp
  have hv_inj : Function.Injective (homMapIncidenceV f) :=
    Function.Injective.sumMap hf (homMapTuple_injective hf)
  let q := homLiftWalk f p
  have hq_ne : q ≠ .nil := fun hnil ↦
    hp.not_nil (Graph.Walk.length_eq_zero_iff.mp (by
      have hlen : q.length = p.length := homLiftWalk_length f p
      rw [← hlen, hnil, Graph.Walk.length_nil]))
  have hq_edges : q.edges.Nodup := by
    rw [homLiftWalk_edges]
    exact ((Graph.Walk.isTrail_def _).mp hp.isTrail).map (homMapIncidenceE_injective hf)
  have hq_tail : q.support.tail.Nodup := by
    have htail : q.support.tail = p.support.tail.map (homMapIncidenceV f) := by
      rw [homLiftWalk_support, List.map_tail]
    rw [htail]
    exact hp.support_tail_nodup.map hv_inj
  have hq_cyc : q.IsCycle := (Graph.Walk.isCycle_def _).mpr ⟨hq_ne, hq_edges, hq_tail⟩
  simpa [q, homLiftWalk_length] using hB (homMapIncidenceV f v) q hq_cyc

/-- Every substructure of an `L`-structure with no short cycles up to girth `g` also has no
short cycles up to girth `g`. -/
theorem Substructure.hasNoShortCycles {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (S : L.Substructure A) {g : ℕ} (hA : HasNoShortCycles L A g) :
    HasNoShortCycles L S g :=
  Hom.hasNoShortCycles_of_injective S.subtype.toHom S.subtype.injective hA

end InjectiveCycleReflection

/-! ### 2. Quantitative Erdős–Hajnal Hypergraph Alteration and Loop Reduction (Internal) -/

section PrivateHypergraphAlteration

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := calc
  n.choose k ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  _ ≤ n ^ k := Nat.descFactorial_le_pow n k

private def bergePairEdges (n r : ℕ) (x y : Fin n) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun e ↦ x ∈ e ∧ y ∈ e)

private lemma card_bergePairEdges_le {n r : ℕ} (hr : 2 ≤ r) {x y : Fin n} (hxy : x ≠ y) :
    (bergePairEdges n r x y).card ≤ n ^ (r - 2) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard (r - 2)
  have hinj : (bergePairEdges n r x y).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ e \ {x, y}) ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨her, hxe, hye⟩
      have hsub : ({x, y} : Finset (Fin n)) ⊆ e :=
        Finset.insert_subset_iff.mpr ⟨hxe, Finset.singleton_subset_iff.mpr hye⟩
      have hcard_er : e.card = r := (Finset.mem_powersetCard.mp her).2
      have hcard_xy : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
      have hadd : (e \ {x, y}).card + ({x, y} : Finset (Fin n)).card = e.card :=
        Finset.card_sdiff_add_card_eq_card hsub
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only; omega⟩
    · intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      rcases Finset.mem_filter.mp he₁ with ⟨_, hx₁, hy₁⟩
      rcases Finset.mem_filter.mp he₂ with ⟨_, hx₂, hy₂⟩
      have hsub₁ : ({x, y} : Finset (Fin n)) ⊆ e₁ :=
        Finset.insert_subset_iff.mpr ⟨hx₁, Finset.singleton_subset_iff.mpr hy₁⟩
      have hsub₂ : ({x, y} : Finset (Fin n)) ⊆ e₂ :=
        Finset.insert_subset_iff.mpr ⟨hx₂, Finset.singleton_subset_iff.mpr hy₂⟩
      rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, heq]
  exact hinj.trans ((by simp [P] : P.card = n.choose (r - 2)).trans_le (choose_le_pow n (r - 2)))

private noncomputable def bergeTemplates (n r m : ℕ) :
    Finset ((Fin m → Fin n) × (Fin m → Finset (Fin n))) := by
  classical
  exact if hm : 2 ≤ m then
    ((Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective).biUnion fun v ↦
      ((Fintype.piFinset fun s : Fin m ↦
        bergePairEdges n r (v s) (v ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)).filter
          Function.Injective).image (fun f ↦ (v, f))
  else ∅

private lemma mem_bergeTemplates_iff {n r m : ℕ} (hm : 2 ≤ m)
    (tf : (Fin m → Fin n) × (Fin m → Finset (Fin n))) :
    tf ∈ bergeTemplates n r m ↔
      Function.Injective tf.1 ∧ Function.Injective tf.2 ∧
      ∀ s : Fin m, tf.2 s ∈ (Finset.univ : Finset (Fin n)).powersetCard r ∧
        tf.1 s ∈ tf.2 s ∧ tf.1 ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ tf.2 s := by
  classical
  rcases tf with ⟨v, f⟩
  unfold bergeTemplates
  simp only [hm, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Fintype.mem_piFinset, Prod.mk.injEq, bergePairEdges]
  exact ⟨fun ⟨_, hv', _, ⟨hf_mem, hf_inj⟩, rfl, rfl⟩ ↦ ⟨hv', hf_inj, fun s ↦ hf_mem s⟩,
    fun ⟨hv, hf_inj, hf_mem⟩ ↦ ⟨v, hv, f, ⟨fun s ↦ hf_mem s, hf_inj⟩, rfl, rfl⟩⟩

private lemma card_bergeTemplates_le {n r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) :
    (bergeTemplates n r m).card ≤ n ^ ((r - 1) * m) := by
  classical
  let V := (Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective
  have hbi : (bergeTemplates n r m).card ≤ ∑ _v ∈ V, n ^ ((r - 2) * m) := by
    unfold bergeTemplates
    simp only [hm, ↓reduceDIte]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v hv ↦ ?_)
    have hv_inj : Function.Injective v := (Finset.mem_filter.mp hv).2
    have hstep_ne : ∀ s : Fin m, v s ≠ v ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      intro s heq
      have hval : s.1 = (s.1 + 1) % m := congrArg Fin.val (hv_inj heq)
      by_cases hsl : s.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hsl] at hval; omega
      · rw [show s.1 + 1 = m by omega, Nat.mod_self] at hval; omega
    calc
      (((Fintype.piFinset fun s : Fin m ↦
          bergePairEdges n r (v s) (v ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)).filter
            Function.Injective).image (fun f ↦ (v, f))).card
        ≤ (Fintype.piFinset fun s : Fin m ↦
            bergePairEdges n r (v s) (v ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)).card :=
          Finset.card_image_le.trans (Finset.card_filter_le _ _)
      _ = ∏ s : Fin m,
            (bergePairEdges n r (v s) (v ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)).card :=
          Fintype.card_piFinset _
      _ ≤ ∏ _s : Fin m, n ^ (r - 2) :=
          Finset.prod_le_prod fun s _ ↦ card_bergePairEdges_le hr (hstep_ne s)
      _ = n ^ ((r - 2) * m) := by simp [pow_mul]
  have hV : V.card ≤ n ^ m := (Finset.card_filter_le _ _).trans (by simp)
  calc
    (bergeTemplates n r m).card ≤ V.card * n ^ ((r - 2) * m) := by simpa using hbi
    _ ≤ n ^ m * n ^ ((r - 2) * m) := Nat.mul_le_mul_right _ hV
    _ = n ^ (m + (r - 2) * m) := (pow_add n m ((r - 2) * m)).symm
    _ = n ^ ((r - 1) * m) := by
      congr 1
      rw [show m + (r - 2) * m = (1 + (r - 2)) * m by ring, show 1 + (r - 2) = r - 1 by omega]

private noncomputable def shortBergeCount (n r g' : ℕ) (A : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ∑ m ∈ Finset.Icc 2 g', ((bergeTemplates n r m).filter (fun tf ↦ ∀ s, tf.2 s ∈ A)).card

private lemma sum_bernoulliWeight_shortBergeCount_le {n r g' : ℕ} {p : ℝ}
    (hr : 2 ≤ r) (hp₀ : 0 ≤ p) :
    ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).powerset,
      Finset.bernoulliWeight p ((Finset.univ : Finset (Fin n)).powersetCard r) A *
        (shortBergeCount n r g' A : ℝ) ≤
      ∑ m ∈ Finset.Icc 2 g', ((n : ℝ) ^ (r - 1) * p) ^ m := by
  classical
  set E := (Finset.univ : Finset (Fin n)).powersetCard r
  have hswap :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortBergeCount n r g' A : ℝ) =
        ∑ m ∈ Finset.Icc 2 g', ∑ A ∈ E.powerset,
          Finset.bernoulliWeight p E A *
            (((bergeTemplates n r m).filter (fun tf ↦ ∀ s, tf.2 s ∈ A)).card : ℝ) := by
    simp_rw [shortBergeCount, Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_eq :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A *
          (((bergeTemplates n r m).filter (fun tf ↦ ∀ s, tf.2 s ∈ A)).card : ℝ) =
        ((bergeTemplates n r m).card : ℝ) * p ^ m := by
    have hinner : ∀ A ∈ E.powerset,
        Finset.bernoulliWeight p E A *
            (((bergeTemplates n r m).filter (fun tf ↦ ∀ s, tf.2 s ∈ A)).card : ℝ) =
          ∑ tf ∈ bergeTemplates n r m,
            if Finset.univ.image tf.2 ⊆ A then Finset.bernoulliWeight p E A else 0 := by
      intro A _
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tf _ ↦ ?_
      have hiff : (∀ s, tf.2 s ∈ A) ↔ Finset.univ.image tf.2 ⊆ A := by simp [Finset.subset_iff]
      simp only [hiff]
      by_cases hsub : Finset.univ.image tf.2 ⊆ A <;> simp [hsub]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have htf : ∀ tf ∈ bergeTemplates n r m,
        (∑ A ∈ E.powerset,
          if Finset.univ.image tf.2 ⊆ A then Finset.bernoulliWeight p E A else 0) = p ^ m := by
      intro tf htf
      obtain ⟨_, hf_inj, hf_mem⟩ := (mem_bergeTemplates_iff hm2 tf).mp htf
      have hBE : Finset.univ.image tf.2 ⊆ E := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
        exact (hf_mem s).1
      have hcardB : (Finset.univ.image tf.2).card = m := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      rw [← Finset.sum_filter, Finset.sum_bernoulliWeight_filter_subset p hBE, hcardB]
    rw [Finset.sum_congr rfl htf, Finset.sum_const, nsmul_eq_mul]
  rw [hm_eq]
  have hcard_cast : ((bergeTemplates n r m).card : ℝ) ≤ (n : ℝ) ^ ((r - 1) * m) := by
    exact_mod_cast card_bergeTemplates_le hr hm2
  calc
    ((bergeTemplates n r m).card : ℝ) * p ^ m
      ≤ (n : ℝ) ^ ((r - 1) * m) * p ^ m := mul_le_mul_of_nonneg_right hcard_cast (pow_nonneg hp₀ m)
    _ = ((n : ℝ) ^ (r - 1) * p) ^ m := by rw [pow_mul, mul_pow]

private lemma pow_le_card_subsets_of_card_mul {n r M : ℕ} {S : Finset (Fin n)}
    (hS : S.card = r * M) :
    M ^ r ≤ ((Finset.univ : Finset (Fin n)).powersetCard r |>.filter (· ⊆ S)).card := by
  let emb := S.orderEmbOfFin hS
  let φ : (Fin r → Fin M) → Finset (Fin n) := fun w ↦
    Finset.univ.image (fun i : Fin r ↦ emb ⟨i.1 * M + (w i).1, by nlinarith [i.2, (w i).2]⟩)
  have hcard_dom : (Finset.univ : Finset (Fin r → Fin M)).card = M ^ r := by simp
  rw [← hcard_dom]
  refine Finset.card_le_card_of_injOn φ (fun w _ ↦ ?_) (fun w₁ _ w₂ _ heq ↦ ?_)
  · have hinj_w : Function.Injective
        (fun i : Fin r ↦ emb ⟨i.1 * M + (w i).1, by nlinarith [i.2, (w i).2]⟩) := by
      intro i₁ i₂ hi
      have hidx : i₁.1 * M + (w i₁).1 = i₂.1 * M + (w i₂).1 := congrArg Fin.val (emb.injective hi)
      ext; nlinarith [(w i₁).2, (w i₂).2]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj_w, Finset.card_fin]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S hS _
  · funext i
    have hmem : emb ⟨i.1 * M + (w₁ i).1, by nlinarith [i.2, (w₁ i).2]⟩ ∈ φ w₂ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hidx : j.1 * M + (w₂ j).1 = i.1 * M + (w₁ i).1 := congrArg Fin.val (emb.injective hj)
    have hji : j = i := by ext; nlinarith [(w₁ i).2, (w₂ j).2]
    subst hji; ext; omega

private def hyperIndepCount (n r a : ℕ) (A : Finset (Finset (Fin n))) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard a).filter fun S ↦
    Disjoint (((Finset.univ : Finset (Fin n)).powersetCard r).filter (· ⊆ S)) A).card

private lemma sum_bernoulliWeight_hyperIndepCount_le {n r M : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).powerset,
      Finset.bernoulliWeight p ((Finset.univ : Finset (Fin n)).powersetCard r) A *
        (hyperIndepCount n r (r * M) A : ℝ) ≤
      (n : ℝ) ^ (r * M) * Real.exp (- p * (M ^ r : ℝ)) := by
  classical
  set E := (Finset.univ : Finset (Fin n)).powersetCard r
  set a := r * M
  have hsub1 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hsub_le1 : 1 - p ≤ 1 := by linarith
  have hinner : ∀ A ∈ E.powerset,
      Finset.bernoulliWeight p E A * (hyperIndepCount n r a A : ℝ) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          if Disjoint (E.filter (· ⊆ S)) A then Finset.bernoulliWeight p E A else 0 := by
    intro A _
    rw [hyperIndepCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hS_le : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      (∑ A ∈ E.powerset,
        if Disjoint (E.filter (· ⊆ S)) A then Finset.bernoulliWeight p E A else 0) ≤
        Real.exp (- p * (M ^ r : ℝ)) := by
    intro S hS
    have hMr : M ^ r ≤ (E.filter (· ⊆ S)).card :=
      pow_le_card_subsets_of_card_mul (Finset.mem_powersetCard.mp hS).2
    rw [← Finset.sum_filter,
      Finset.sum_bernoulliWeight_filter_disjoint p (Finset.filter_subset _ E)]
    calc
      (1 - p) ^ (E.filter (· ⊆ S)).card ≤ (1 - p) ^ (M ^ r) :=
        pow_le_pow_of_le_one hsub1 hsub_le1 hMr
      _ ≤ (Real.exp (-p)) ^ (M ^ r) := pow_le_pow_left₀ hsub1 (Real.one_sub_le_exp_neg p) _
      _ = Real.exp (((M ^ r : ℕ) : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (- p * (M ^ r : ℝ)) := by push_cast; ring_nf
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        ∑ A ∈ E.powerset,
          (if Disjoint (E.filter (· ⊆ S)) A then Finset.bernoulliWeight p E A else 0)
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard a, Real.exp (- p * (M ^ r : ℝ)) :=
        Finset.sum_le_sum hS_le
    _ = (n.choose a : ℝ) * Real.exp (- p * (M ^ r : ℝ)) := by simp
    _ ≤ (n : ℝ) ^ a * Real.exp (- p * (M ^ r : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast choose_le_pow n a) (Real.exp_pos _).le

private theorem exists_uniform_hypergraph_no_short_berge_cycle_and_no_coloring
    {r K g' : ℕ} (hr : 2 ≤ r) (hK : 1 ≤ K) (hg' : 2 ≤ g') :
    ∃ (n' : ℕ) (H : Finset (Finset (Fin n'))),
      1 ≤ n' ∧
      (∀ e ∈ H, e.card = r) ∧
      (∀ (m : ℕ) (hm2 : 2 ≤ m), m ≤ g' →
        ∀ (v : Fin m → Fin n') (e : Fin m → H),
          Function.Injective v → Function.Injective e →
          (∀ s : Fin m,
            v s ∈ (e s).1 ∧ v ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ (e s).1) → False) ∧
      (∀ χ : Fin n' → Fin K, ∃ e ∈ H, ∃ c : Fin K, ∀ x ∈ e, χ x = c) := by
  classical
  let C₁ : ℕ := (4 * K * r) ^ (r - 1)
  let C₂ : ℕ := 20 * K * r * g' * C₁ ^ g'
  let t : ℕ := 2 * C₂ ^ r * (r * g' + 1).factorial + 1
  let u : ℕ := C₁ * t
  let M : ℕ := 5 * g' * u ^ g'
  let n : ℕ := 4 * K * r * M
  let a : ℕ := r * M
  let p : ℝ := (u : ℝ) / ((n : ℝ) ^ (r - 1))
  have h4Kr_pos : 1 ≤ 4 * K * r := by nlinarith
  have hC₁_pos : 1 ≤ C₁ := Nat.one_le_pow _ _ h4Kr_pos
  have ht_pos : 1 ≤ t := by dsimp [t]; omega
  have hu_pos : 1 ≤ u := Nat.mul_pos hC₁_pos ht_pos
  have hug_ge_u : u ≤ u ^ g' := (pow_one u).symm.le.trans (Nat.pow_le_pow_right hu_pos (by omega))
  have hM_ge_u : u ≤ M := by dsimp [M]; nlinarith
  have hM_ge2 : 2 ≤ M := by dsimp [M]; have : 1 ≤ u ^ g' := Nat.one_le_pow _ _ hu_pos; nlinarith
  have hn_ge_u : u ≤ n := by dsimp [n]; nlinarith
  have hn_pos : 1 ≤ n := le_trans hu_pos hn_ge_u
  have hu_le_npow : u ≤ n ^ (r - 1) :=
    hn_ge_u.trans ((pow_one n).symm.le.trans (Nat.pow_le_pow_right hn_pos (by omega)))
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnpow_pos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := pow_pos hn_cast_pos _
  have hp₀ : 0 ≤ p := div_nonneg (Nat.cast_nonneg u) hnpow_pos.le
  have hp₁ : p ≤ 1 := (div_le_one hnpow_pos).mpr (by exact_mod_cast hu_le_npow)
  set E := (Finset.univ : Finset (Fin n)).powersetCard r
  have hcyc_lt :
      (2 / (n : ℝ)) *
        (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortBergeCount n r g' A : ℝ)) <
        1 / 2 := by
    have hnp : (n : ℝ) ^ (r - 1) * p = (u : ℝ) := mul_div_cancel₀ (u : ℝ) hnpow_pos.ne'
    have h1 := sum_bernoulliWeight_shortBergeCount_le (n := n) (g' := g') hr hp₀
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
    have h2 : ∑ m ∈ Finset.Icc 2 g', ((n : ℝ) ^ (r - 1) * p) ^ m ≤ (g' : ℝ) * (u : ℝ) ^ g' := by
      rw [hnp]
      calc
        ∑ m ∈ Finset.Icc 2 g', (u : ℝ) ^ m ≤ ∑ _m ∈ Finset.Icc 2 g', (u : ℝ) ^ g' :=
          Finset.sum_le_sum fun m hm ↦ pow_le_pow_right₀ hu1 (Finset.mem_Icc.mp hm).2
        _ = (((Finset.Icc 2 g').card : ℕ) : ℝ) * (u : ℝ) ^ g' := by simp
        _ ≤ (g' : ℝ) * (u : ℝ) ^ g' := by gcongr; rw [Nat.card_Icc]; omega
    have h4g_lt_n : 4 * ((g' : ℝ) * (u : ℝ) ^ g') < (n : ℝ) := by
      have _hKr : 2 ≤ K * r := by nlinarith
      have hug_pos' : 1 ≤ g' * u ^ g' := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hu_pos)
      have hnat : 4 * (g' * u ^ g') < n := by
        calc
          4 * (g' * u ^ g') < 20 * (K * r) * (g' * u ^ g') := by nlinarith
          _ = n := by dsimp [n, M]; ring
      exact_mod_cast hnat
    calc
      (2 / (n : ℝ)) *
          (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortBergeCount n r g' A : ℝ))
        ≤ (2 / (n : ℝ)) * ((g' : ℝ) * (u : ℝ) ^ g') :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos zero_lt_two hn_cast_pos).le
      _ < 1 / 2 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hn_cast_pos]; linarith
  have hind_lt :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (hyperIndepCount n r a A : ℝ) < 1 / 2 := by
    have h1 := sum_bernoulliWeight_hyperIndepCount_le (n := n) (r := r) (M := M) hp₀ hp₁
    have hpMr : p * (M ^ r : ℝ) = (t : ℝ) * (M : ℝ) := by
      have hMr_eq : M ^ r = M ^ (r - 1) * M := by rw [← pow_succ, show r - 1 + 1 = r by omega]
      have hn_pow_eq : n ^ (r - 1) = C₁ * M ^ (r - 1) := by dsimp [n, C₁]; rw [mul_pow]
      have hident : u * M ^ r = t * M * n ^ (r - 1) := by rw [hMr_eq, hn_pow_eq]; dsimp [u]; ring
      dsimp [p]
      rw [div_mul_eq_mul_div, div_eq_iff hnpow_pos.ne']
      exact_mod_cast hident
    have hn_eq_C2 : n = C₂ * t ^ g' := by dsimp [n, M, u, C₂]; rw [mul_pow]; ring
    have h2nr_le_exp : 2 * (n : ℝ) ^ r ≤ Real.exp (t : ℝ) := by
      have hpow_exp := Real.pow_div_factorial_le_exp (t : ℝ) (Nat.cast_nonneg t) (r * g' + 1)
      have hfac_pos : (0 : ℝ) < ((r * g' + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have ht_cast : 2 * (C₂ : ℝ) ^ r * ((r * g' + 1).factorial : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (show 2 * C₂ ^ r * (r * g' + 1).factorial ≤ t by dsimp [t]; omega)
      have hnr_eq : (n : ℝ) ^ r = (C₂ : ℝ) ^ r * (t : ℝ) ^ (r * g') := by
        rw [hn_eq_C2]; push_cast; rw [mul_pow, ← pow_mul, mul_comm g' r]
      have hbound : 2 * (n : ℝ) ^ r ≤ (t : ℝ) ^ (r * g' + 1) / ((r * g' + 1).factorial : ℝ) := by
        rw [le_div_iff₀ hfac_pos, hnr_eq]
        calc
          2 * ((C₂ : ℝ) ^ r * (t : ℝ) ^ (r * g')) * ((r * g' + 1).factorial : ℝ)
            = (t : ℝ) ^ (r * g') * (2 * (C₂ : ℝ) ^ r * ((r * g' + 1).factorial : ℝ)) := by ring
          _ ≤ (t : ℝ) ^ (r * g') * (t : ℝ) := mul_le_mul_of_nonneg_left ht_cast (by positivity)
          _ = (t : ℝ) ^ (r * g' + 1) := (pow_succ (t : ℝ) (r * g')).symm
      exact hbound.trans hpow_exp
    have h_na_lt : (n : ℝ) ^ a * Real.exp (- ((t : ℝ) * (M : ℝ))) < 1 / 2 := by
      have hexp_pow : Real.exp (- ((t : ℝ) * (M : ℝ))) = (Real.exp (t : ℝ))⁻¹ ^ M := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      have hna_pow : (n : ℝ) ^ a = ((n : ℝ) ^ r) ^ M := by dsimp [a]; rw [pow_mul]
      rw [hna_pow, hexp_pow, ← mul_pow]
      have hbase : (n : ℝ) ^ r * (Real.exp (t : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
      calc
        ((n : ℝ) ^ r * (Real.exp (t : ℝ))⁻¹) ^ M ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_left₀ (by positivity) hbase M
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hM_ge2
        _ < 1 / 2 := by norm_num
    exact (by simpa [a, hpMr] using h1 :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (hyperIndepCount n r a A : ℝ) ≤
        (n : ℝ) ^ a * Real.exp (- ((t : ℝ) * (M : ℝ)))).trans_lt h_na_lt
  let φ : Finset (Finset (Fin n)) → ℝ := fun A ↦
    (2 / (n : ℝ)) * (shortBergeCount n r g' A : ℝ) + (hyperIndepCount n r a A : ℝ)
  have hsum_φ : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A < 1 := by
    have hsplit : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A =
        (2 / (n : ℝ)) *
          (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortBergeCount n r g' A : ℝ)) +
        ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (hyperIndepCount n r a A : ℝ) := by
      simp_rw [φ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨A, hAE, hφA⟩ := Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ E hsum_φ
  have hA_sub : A ⊆ E := Finset.mem_powerset.mp hAE
  have hcyc_nonneg : (0 : ℝ) ≤ (2 / (n : ℝ)) * (shortBergeCount n r g' A : ℝ) := by positivity
  have hind_zero : hyperIndepCount n r a A = 0 := by
    by_contra hne
    have h1_cast : (1 : ℝ) ≤ (hyperIndepCount n r a A : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    dsimp only [φ] at hφA; linarith
  have h2cyc_lt_n : 2 * shortBergeCount n r g' A < n := by
    have hind_cast : (hyperIndepCount n r a A : ℝ) = 0 := by simp [hind_zero]
    dsimp only [φ] at hφA
    rw [hind_cast, add_zero, div_mul_eq_mul_div, div_lt_one hn_cast_pos] at hφA
    exact_mod_cast hφA
  let U : Finset (Fin n) :=
    (Finset.Icc 2 g').biUnion fun m ↦
      if hm : 2 ≤ m then
        ((bergeTemplates n r m).filter (fun tf ↦ ∀ s, tf.2 s ∈ A)).image
          (fun tf ↦ tf.1 ⟨0, by omega⟩)
      else ∅
  have hU_card : U.card ≤ shortBergeCount n r g' A := by
    rw [shortBergeCount]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    simp only [hm2, ↓reduceDIte]; exact Finset.card_image_le
  let V' : Finset (Fin n) := Finset.univ \ U
  obtain ⟨n', hn'_card⟩ : ∃ n' : ℕ, V'.card = n' := ⟨V'.card, rfl⟩
  have hUV_sum : n' + U.card = n := by
    rw [← hn'_card]
    simpa [V'] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have ha_ge2 : 2 ≤ a := by dsimp [a]; nlinarith
  have hn_eq_4Ka : n = 4 * K * a := by dsimp [n, a]; ring
  have hKa_lt : K * (a - 1) < n' := by
    have h2n' : n < 2 * n' := by omega
    have hle1 : K * (a - 1) ≤ K * a := Nat.mul_le_mul_left K (Nat.sub_le a 1)
    have hpos_Ka : 1 ≤ K * a := Nat.mul_pos hK (by omega)
    have hKa : 2 * (K * (a - 1)) < n := by rw [hn_eq_4Ka]; linarith
    omega
  let embV : Fin n' ↪ Fin n := (V'.orderEmbOfFin hn'_card).toEmbedding
  have hembV_mem : ∀ x : Fin n', embV x ∈ V' := fun x ↦ Finset.orderEmbOfFin_mem V' hn'_card x
  let H : Finset (Finset (Fin n')) :=
    ((Finset.univ : Finset (Fin n')).powersetCard r).filter (fun e ↦ e.map embV ∈ A)
  refine ⟨n', H, by omega,
    fun e he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2, ?_, ?_⟩
  · intro m hm2 hmg v e hv_inj he_inj hinc
    let v' : Fin m → Fin n := embV ∘ v
    let f' : Fin m → Finset (Fin n) := fun s ↦ (e s).1.map embV
    have hf'_inj : Function.Injective f' := fun s₁ s₂ hs ↦
      he_inj (Subtype.ext (Finset.map_injective embV hs))
    have hf'_A : ∀ s : Fin m, f' s ∈ A := fun s ↦ (Finset.mem_filter.mp (e s).2).2
    have hmem_tmpl : (v', f') ∈ bergeTemplates n r m := by
      rw [mem_bergeTemplates_iff hm2]
      refine ⟨embV.injective.comp hv_inj, hf'_inj, fun s ↦ ⟨hA_sub (hf'_A s), ?_, ?_⟩⟩
      · exact Finset.mem_map_of_mem embV (hinc s).1
      · exact Finset.mem_map_of_mem embV (hinc s).2
    have hv0_U : v' ⟨0, by omega⟩ ∈ U := by
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_Icc.mpr ⟨hm2, hmg⟩, ?_⟩
      simp only [hm2, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨(v', f'), Finset.mem_filter.mpr ⟨hmem_tmpl, hf'_A⟩, rfl⟩
    exact (Finset.mem_sdiff.mp (hembV_mem (v ⟨0, by omega⟩))).2 hv0_U
  · intro χ
    have hex_col :
        ∃ c : Fin K, a ≤ ((Finset.univ : Finset (Fin n')).filter (fun x ↦ χ x = c)).card := by
      by_contra! hlt
      have hsum : n' =
          ∑ c : Fin K, ((Finset.univ : Finset (Fin n')).filter (fun x ↦ χ x = c)).card := by
        simpa using Finset.card_eq_sum_card_fiberwise
          (f := χ) (s := (Finset.univ : Finset (Fin n'))) (t := (Finset.univ : Finset (Fin K)))
          (fun _ _ ↦ Finset.mem_univ _)
      have hle : ∑ c : Fin K, ((Finset.univ : Finset (Fin n')).filter (fun x ↦ χ x = c)).card ≤
          ∑ _c : Fin K, (a - 1) :=
        Finset.sum_le_sum fun c _ ↦ Nat.le_sub_one_of_lt (hlt c)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    obtain ⟨c, hc⟩ := hex_col
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hc
    let S : Finset (Fin n) := S₀.map embV
    have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard a :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [S, hS₀_card]⟩
    have hnot_disj : ¬ Disjoint (E.filter (· ⊆ S)) A := fun hdisj ↦ by
      have hpos : 0 < hyperIndepCount n r a A :=
        Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_mem, hdisj⟩⟩
      omega
    obtain ⟨e', he'_ES, he'_A⟩ := Finset.not_disjoint_iff.mp hnot_disj
    have he'_sub : e' ⊆ S := (Finset.mem_filter.mp he'_ES).2
    have he'_card : e'.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he'_ES).1).2
    let e : Finset (Fin n') := S₀.filter (fun x ↦ embV x ∈ e')
    have he_map : e.map embV = e' := by
      ext y; simp only [e, Finset.mem_map, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hxe'⟩, heq⟩ ↦ heq ▸ hxe', fun hye' ↦ ?_⟩
      rcases Finset.mem_map.mp (he'_sub hye') with ⟨x, hxS₀, rfl⟩
      exact ⟨x, ⟨hxS₀, hye'⟩, rfl⟩
    have he_card : e.card = r := by rw [← Finset.card_map embV, he_map, he'_card]
    have he_H : e ∈ H := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he_card⟩, he_map ▸ he'_A⟩
    exact ⟨e, he_H, c, fun x hx ↦ (Finset.mem_filter.mp (hS₀_sub (Finset.mem_filter.mp hx).1)).2⟩

private def bipHyperAdj {n' : ℕ} {H : Finset (Finset (Fin n'))} :
    (Fin n' ⊕ H) → (Fin n' ⊕ H) → Prop
  | Sum.inl x, Sum.inr e => x ∈ e.1
  | Sum.inr e, Sum.inl x => x ∈ e.1
  | _, _ => False

private lemma bipHyperAdj_irrefl {n' : ℕ} {H : Finset (Finset (Fin n'))} (u : Fin n' ⊕ H) :
    ¬ bipHyperAdj u u := by cases u <;> simp [bipHyperAdj]

private def isNbtBipLoop {n' : ℕ} (H : Finset (Finset (Fin n'))) (M : ℕ)
    (w : Fin M → Fin n' ⊕ H) : Prop :=
  ∃ _ : 3 ≤ M,
    (∀ s : Fin M, bipHyperAdj (w s) (w ⟨(s.1 + 1) % M, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ s : Fin M, w s ≠ w ⟨(s.1 + 2) % M, Nat.mod_lt _ (by omega)⟩)

private lemma isNbtBipLoop_rotate {n' : ℕ} {H : Finset (Finset (Fin n'))} {M : ℕ}
    {w : Fin M → Fin n' ⊕ H} (hw : isNbtBipLoop H M w) (k : ℕ) :
    isNbtBipLoop H M
      (fun s ↦ w ⟨(k + s.1) % M, Nat.mod_lt _ (by obtain ⟨hM, _⟩ := hw; omega)⟩) := by
  obtain ⟨hM, hadj, hnbt⟩ := hw
  refine ⟨hM, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hmod : ((k + s.1) % M + 1) % M = (k + (s.1 + 1) % M) % M := by
      calc
        ((k + s.1) % M + 1) % M = (k + s.1 + 1) % M := by simp [Nat.add_mod]
        _ = (k + (s.1 + 1)) % M := by rw [Nat.add_assoc]
        _ = (k + (s.1 + 1) % M) % M := by simp [Nat.add_mod]
    simpa [hmod] using hadj ⟨(k + s.1) % M, Nat.mod_lt _ (by omega)⟩
  · have hmod : ((k + s.1) % M + 2) % M = (k + (s.1 + 2) % M) % M := by
      calc
        ((k + s.1) % M + 2) % M = (k + s.1 + 2) % M := by simp [Nat.add_mod]
        _ = (k + (s.1 + 2)) % M := by rw [Nat.add_assoc]
        _ = (k + (s.1 + 2) % M) % M := by simp [Nat.add_mod]
    simpa [hmod] using hnbt ⟨(k + s.1) % M, Nat.mod_lt _ (by omega)⟩

private lemma no_closed_nbt_chain_of_no_short_berge_cycle {n' g' : ℕ}
    {H : Finset (Finset (Fin n'))}
    (hNoBerge : ∀ (m : ℕ) (hm2 : 2 ≤ m), m ≤ g' →
      ∀ (v : Fin m → Fin n') (e : Fin m → H),
        Function.Injective v → Function.Injective e →
        (∀ s : Fin m,
          v s ∈ (e s).1 ∧ v ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ (e s).1) → False)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓg : ℓ ≤ g')
    (v : Fin ℓ → Fin n') (e : Fin ℓ → H)
    (hv_in : ∀ s : Fin ℓ, v s ∈ (e s).1)
    (hv_next : ∀ s : Fin ℓ, v ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ ∈ (e s).1)
    (hv_ne : ∀ s : Fin ℓ, v s ≠ v ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)
    (he_ne : ∀ s : Fin ℓ, e s ≠ e ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) : False := by
  classical
  have hw₀_ex : ∃ w : Fin (2 * ℓ) → Fin n' ⊕ H, isNbtBipLoop H (2 * ℓ) w := by
    let w₀ : Fin (2 * ℓ) → Fin n' ⊕ H := fun k ↦
      if k.1 % 2 = 0 then Sum.inl (v ⟨k.1 / 2, by omega⟩) else Sum.inr (e ⟨k.1 / 2, by omega⟩)
    refine ⟨w₀, ⟨by omega, fun k ↦ ?_, fun k ↦ ?_⟩⟩
    · by_cases hk : k.1 % 2 = 0
      · have hk1 : (k.1 + 1) % (2 * ℓ) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1_odd : (k.1 + 1) % 2 = 1 := by omega
        have hdiv : (k.1 + 1) / 2 = k.1 / 2 := by omega
        simp only [w₀, hk, hk1, hk1_odd, hdiv, ↓reduceIte, Nat.one_ne_zero, bipHyperAdj]
        exact hv_in ⟨k.1 / 2, by omega⟩
      · let s : Fin ℓ := ⟨k.1 / 2, by omega⟩
        have hk_eq : k.1 = 2 * s.1 + 1 := by dsimp [s]; omega
        have hm2ℓ : (k.1 + 1) % (2 * ℓ) = 2 * ((s.1 + 1) % ℓ) := by
          rw [hk_eq, show 2 * s.1 + 1 + 1 = 2 * (s.1 + 1) by omega]
          by_cases hs1 : s.1 + 1 < ℓ
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs1]
          · rw [show s.1 + 1 = ℓ by omega, Nat.mod_self, Nat.mod_self, Nat.mul_zero]
        have hk1_even : ((k.1 + 1) % (2 * ℓ)) % 2 = 0 := by rw [hm2ℓ]; omega
        have hdiv : ((k.1 + 1) % (2 * ℓ)) / 2 = (s.1 + 1) % ℓ := by rw [hm2ℓ]; omega
        simp only [w₀, hk, hk1_even, hdiv, ↓reduceIte, bipHyperAdj]
        exact hv_next s
    · let s : Fin ℓ := ⟨k.1 / 2, by omega⟩
      by_cases hk : k.1 % 2 = 0
      · have hk_eq : k.1 = 2 * s.1 := by dsimp [s]; omega
        have hm2ℓ : (k.1 + 2) % (2 * ℓ) = 2 * ((s.1 + 1) % ℓ) := by
          rw [hk_eq, show 2 * s.1 + 2 = 2 * (s.1 + 1) by omega]
          by_cases hs1 : s.1 + 1 < ℓ
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs1]
          · rw [show s.1 + 1 = ℓ by omega, Nat.mod_self, Nat.mod_self, Nat.mul_zero]
        have hk2_even : ((k.1 + 2) % (2 * ℓ)) % 2 = 0 := by rw [hm2ℓ]; omega
        have hdiv : ((k.1 + 2) % (2 * ℓ)) / 2 = (s.1 + 1) % ℓ := by rw [hm2ℓ]; omega
        simp only [w₀, hk, hk2_even, hdiv, ↓reduceIte, ne_eq, Sum.inl.injEq]
        exact hv_ne s
      · have hk_eq : k.1 = 2 * s.1 + 1 := by dsimp [s]; omega
        have hm2ℓ : (k.1 + 2) % (2 * ℓ) = 2 * ((s.1 + 1) % ℓ) + 1 := by
          rw [hk_eq, show 2 * s.1 + 1 + 2 = 2 * (s.1 + 1) + 1 by omega]
          by_cases hs1 : s.1 + 1 < ℓ
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs1]
          · rw [show s.1 + 1 = ℓ by omega, show 2 * ℓ + 1 = 1 + 2 * ℓ by omega,
              Nat.add_mod_right, Nat.mod_self, Nat.mod_eq_of_lt (by omega), Nat.mul_zero,
              Nat.zero_add]
        have hk2_ne0 : ¬ ((k.1 + 2) % (2 * ℓ)) % 2 = 0 := by rw [hm2ℓ]; omega
        have hdiv : ((k.1 + 2) % (2 * ℓ)) / 2 = (s.1 + 1) % ℓ := by rw [hm2ℓ]; omega
        simp only [w₀, hk, hk2_ne0, hdiv, ↓reduceIte, ne_eq, Sum.inr.injEq]
        exact he_ne s
  have hexM : ∃ M : ℕ, ∃ w : Fin M → Fin n' ⊕ H, isNbtBipLoop H M w := ⟨2 * ℓ, hw₀_ex⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = Nat.find hexM := ⟨_, rfl⟩
  have hM_le_2g : M ≤ 2 * g' := by
    rw [hM_def]; exact (Nat.find_min' hexM hw₀_ex).trans (by omega)
  obtain ⟨w_raw, hw_raw⟩ : ∃ w : Fin M → Fin n' ⊕ H, isNbtBipLoop H M w :=
    hM_def ▸ Nat.find_spec hexM
  have hM_min : ∀ {m : ℕ}, m < M → ¬ ∃ w : Fin m → Fin n' ⊕ H, isNbtBipLoop H m w := by
    intro m hm; rw [hM_def] at hm; exact Nat.find_min hexM hm
  have hM3 : 3 ≤ M := hw_raw.1
  have hw_inj_all : ∀ {w : Fin M → Fin n' ⊕ H}, isNbtBipLoop H M w → Function.Injective w := by
    intro w hw
    by_contra hnot_inj
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨i, j, hwij, hij⟩ := hnot_inj
    have hexd : ∃ d : ℕ, ∃ hdM : d < M, 1 ≤ d ∧
        ∃ w' : Fin M → Fin n' ⊕ H, isNbtBipLoop H M w' ∧ w' ⟨0, by omega⟩ = w' ⟨d, hdM⟩ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · refine ⟨j.1 - i.1, by omega, by omega,
          fun s ↦ w ⟨(i.1 + s.1) % M, Nat.mod_lt _ (by omega)⟩, isNbtBipLoop_rotate hw i.1, ?_⟩
        have h0 : (⟨(i.1 + 0) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = i :=
          Fin.ext (Nat.mod_eq_of_lt i.2)
        have hd : (⟨(i.1 + (j.1 - i.1)) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = j := by
          ext; dsimp; rw [show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
        exact (congrArg w h0).trans (hwij.trans (congrArg w hd.symm))
      · refine ⟨i.1 - j.1, by omega, by omega,
          fun s ↦ w ⟨(j.1 + s.1) % M, Nat.mod_lt _ (by omega)⟩, isNbtBipLoop_rotate hw j.1, ?_⟩
        have h0 : (⟨(j.1 + 0) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.2)
        have hd : (⟨(j.1 + (i.1 - j.1)) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = i := by
          ext; dsimp; rw [show j.1 + (i.1 - j.1) = i.1 by omega, Nat.mod_eq_of_lt i.2]
        exact (congrArg w h0).trans (hwij.symm.trans (congrArg w hd.symm))
    obtain ⟨d, hd_def⟩ : ∃ d, d = Nat.find hexd := ⟨_, rfl⟩
    obtain ⟨hdM, hd1, w', hw', hw'0d⟩ : ∃ hdM : d < M, 1 ≤ d ∧
        ∃ w' : Fin M → Fin n' ⊕ H, isNbtBipLoop H M w' ∧ w' ⟨0, by omega⟩ = w' ⟨d, hdM⟩ :=
      hd_def ▸ Nat.find_spec hexd
    have hd_min : ∀ {d' : ℕ}, d' < d → ¬ (∃ hdM' : d' < M, 1 ≤ d' ∧
        ∃ w'' : Fin M → Fin n' ⊕ H, isNbtBipLoop H M w'' ∧
          w'' ⟨0, by omega⟩ = w'' ⟨d', hdM'⟩) := by
      intro d' hd'; rw [hd_def] at hd'; exact Nat.find_min hexd hd'
    have hadj' := hw'.2.1
    have hnbt' := hw'.2.2
    have hd_ne1 : d ≠ 1 := fun hd_eq ↦ by
      have hidx : (⟨(0 + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < M))
      have h01 : bipHyperAdj (w' ⟨0, by omega⟩) (w' ⟨1, by omega⟩) := hidx ▸ hadj' ⟨0, by omega⟩
      have hd_fin : (⟨d, hdM⟩ : Fin M) = ⟨1, by omega⟩ := Fin.ext hd_eq
      rw [hd_fin] at hw'0d; rw [← hw'0d] at h01
      exact bipHyperAdj_irrefl _ h01
    have hd_ne2 : d ≠ 2 := fun hd_eq ↦ by
      have hidx : (⟨(0 + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 2 < M))
      have h02 : w' ⟨0, by omega⟩ ≠ w' ⟨2, by omega⟩ := hidx ▸ hnbt' ⟨0, by omega⟩
      have hd_fin : (⟨d, hdM⟩ : Fin M) = ⟨2, by omega⟩ := Fin.ext hd_eq
      rw [hd_fin] at hw'0d; exact h02 hw'0d
    have hd3 : 3 ≤ d := by omega
    have hw'_d1_ne_1 : w' ⟨d - 1, by omega⟩ ≠ w' ⟨1, by omega⟩ := fun heq1 ↦ by
      refine hd_min (show d - 2 < d by omega) ⟨by omega, by omega,
        fun s ↦ w' ⟨(1 + s.1) % M, Nat.mod_lt _ (by omega)⟩, isNbtBipLoop_rotate hw' 1, ?_⟩
      have h0 : (⟨(1 + 0) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < M))
      have hd2 : (⟨(1 + (d - 2)) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨d - 1, by omega⟩ := by
        ext; dsimp; rw [show 1 + (d - 2) = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      exact (congrArg w' h0).trans (heq1.symm.trans (congrArg w' hd2.symm))
    let w₁ : Fin d → Fin n' ⊕ H := fun s ↦ w' ⟨s.1, by omega⟩
    have hw₁ : isNbtBipLoop H d w₁ := by
      refine ⟨hd3, fun s ↦ ?_, fun s ↦ ?_⟩
      · have hlt1 : (s.1 + 1) % d < M := (Nat.mod_lt _ (by omega)).trans hdM
        by_cases hs : s.1 + 1 < d
        · have hidx : (⟨(s.1 + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨(s.1 + 1) % d, hlt1⟩ :=
            Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans (Nat.mod_eq_of_lt hs).symm)
          dsimp only [w₁]; rw [← hidx]; exact hadj' ⟨s.1, by omega⟩
        · have hsd : s.1 + 1 = d := by omega
          have hidxM : (⟨(s.1 + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨d, hdM⟩ := by
            ext; dsimp; rw [hsd, Nat.mod_eq_of_lt hdM]
          have hidxd : (⟨(s.1 + 1) % d, hlt1⟩ : Fin M) = ⟨0, by omega⟩ := by
            ext; dsimp; rw [hsd, Nat.mod_self]
          dsimp only [w₁]; rw [hidxd, hw'0d, ← hidxM]; exact hadj' ⟨s.1, by omega⟩
      · have hlt2 : (s.1 + 2) % d < M := (Nat.mod_lt _ (by omega)).trans hdM
        by_cases hs2 : s.1 + 2 < d
        · have hidx : (⟨(s.1 + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨(s.1 + 2) % d, hlt2⟩ :=
            Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans (Nat.mod_eq_of_lt hs2).symm)
          dsimp only [w₁]; rw [← hidx]; exact hnbt' ⟨s.1, by omega⟩
        · by_cases hs_eq : s.1 + 2 = d
          · have hidxM : (⟨(s.1 + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨d, hdM⟩ := by
              ext; dsimp; rw [hs_eq, Nat.mod_eq_of_lt hdM]
            have hidxd : (⟨(s.1 + 2) % d, hlt2⟩ : Fin M) = ⟨0, by omega⟩ := by
              ext; dsimp; rw [hs_eq, Nat.mod_self]
            dsimp only [w₁]; rw [hidxd, hw'0d, ← hidxM]; exact hnbt' ⟨s.1, by omega⟩
          · have hs_last : (⟨s.1, by omega⟩ : Fin M) = ⟨d - 1, by omega⟩ := by
              ext; dsimp; omega
            have hidxd : (⟨(s.1 + 2) % d, hlt2⟩ : Fin M) = ⟨1, by omega⟩ := by
              ext; dsimp
              rw [show s.1 + 2 = 1 + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp only [w₁]; rw [hs_last, hidxd]; exact hw'_d1_ne_1
    exact hM_min hdM ⟨w₁, hw₁⟩
  have hex_inl : ∃ (w : Fin M → Fin n' ⊕ H) (x₀ : Fin n'),
      isNbtBipLoop H M w ∧ w ⟨0, by omega⟩ = Sum.inl x₀ := by
    rcases h0 : w_raw ⟨0, by omega⟩ with x₀ | e₀
    · exact ⟨w_raw, x₀, hw_raw, h0⟩
    · have hidx1 : (⟨(0 + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < M))
      have hadj0 : bipHyperAdj (w_raw ⟨0, by omega⟩) (w_raw ⟨1, by omega⟩) :=
        hidx1 ▸ hw_raw.2.1 ⟨0, by omega⟩
      rw [h0] at hadj0
      rcases h1 : w_raw ⟨1, by omega⟩ with x₀ | e₁
      · refine ⟨fun s ↦ w_raw ⟨(1 + s.1) % M, Nat.mod_lt _ (by omega)⟩, x₀,
          isNbtBipLoop_rotate hw_raw 1, ?_⟩
        have hidx0 : (⟨(1 + 0) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < M))
        exact (congrArg w_raw hidx0).trans h1
      · rw [h1] at hadj0; exact False.elim hadj0
  obtain ⟨w, x₀, hw, hw0⟩ := hex_inl
  have hw_inj : Function.Injective w := hw_inj_all hw
  obtain ⟨_, hadj, _⟩ := hw
  have hparity : ∀ (k : ℕ) (hk : k < M),
      (k % 2 = 0 → ∃ x : Fin n', w ⟨k, hk⟩ = Sum.inl x) ∧
      (k % 2 = 1 → ∃ b : H, w ⟨k, hk⟩ = Sum.inr b) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun _ ↦ ⟨x₀, hw0⟩, fun h ↦ absurd h (by decide)⟩
    | succ k ih =>
      intro hk1
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hstep : bipHyperAdj (w ⟨k, by omega⟩) (w ⟨k + 1, hk1⟩) := by
        simpa [Nat.mod_eq_of_lt hk1] using hadj ⟨k, by omega⟩
      refine ⟨fun hkeven ↦ ?_, fun hkodd ↦ ?_⟩
      · obtain ⟨b, hb⟩ := ih1 (by omega); rw [hb] at hstep
        rcases hnext : w ⟨k + 1, hk1⟩ with x | _
        · exact ⟨x, rfl⟩
        · rw [hnext] at hstep; exact False.elim hstep
      · obtain ⟨x, hx⟩ := ih0 (by omega); rw [hx] at hstep
        rcases hnext : w ⟨k + 1, hk1⟩ with _ | b
        · rw [hnext] at hstep; exact False.elim hstep
        · exact ⟨b, rfl⟩
  have hlast_adj : bipHyperAdj (w ⟨M - 1, by omega⟩) (w ⟨0, by omega⟩) := by
    have hm : (M - 1 + 1) % M = 0 := by rw [show M - 1 + 1 = M by omega, Nat.mod_self]
    simpa [hm] using hadj ⟨M - 1, by omega⟩
  have hM_even : M % 2 = 0 := by
    by_contra hM_odd
    obtain ⟨x_last, hx_last⟩ := (hparity (M - 1) (by omega)).1 (by omega)
    rw [hx_last, hw0] at hlast_adj; exact hlast_adj
  let m : ℕ := M / 2
  have hM_eq : M = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmg : m ≤ g' := by omega
  let v' : Fin m → Fin n' := fun s ↦ ((hparity (2 * s.1) (by omega)).1 (by omega)).choose
  have hv'_eq : ∀ s : Fin m, w ⟨2 * s.1, by omega⟩ = Sum.inl (v' s) := fun s ↦
    ((hparity (2 * s.1) (by omega)).1 (by omega)).choose_spec
  let e' : Fin m → H := fun s ↦ ((hparity (2 * s.1 + 1) (by omega)).2 (by omega)).choose
  have he'_eq : ∀ s : Fin m, w ⟨2 * s.1 + 1, by omega⟩ = Sum.inr (e' s) := fun s ↦
    ((hparity (2 * s.1 + 1) (by omega)).2 (by omega)).choose_spec
  have hv'_inj : Function.Injective v' := fun s₁ s₂ hs ↦ by
    have hw_eq : w ⟨2 * s₁.1, by omega⟩ = w ⟨2 * s₂.1, by omega⟩ := by
      rw [hv'_eq s₁, hv'_eq s₂, hs]
    have hidx : 2 * s₁.1 = 2 * s₂.1 := congrArg Fin.val (hw_inj hw_eq)
    ext; omega
  have he'_inj : Function.Injective e' := fun s₁ s₂ hs ↦ by
    have hw_eq : w ⟨2 * s₁.1 + 1, by omega⟩ = w ⟨2 * s₂.1 + 1, by omega⟩ := by
      rw [he'_eq s₁, he'_eq s₂, hs]
    have hidx : 2 * s₁.1 + 1 = 2 * s₂.1 + 1 := congrArg Fin.val (hw_inj hw_eq)
    ext; omega
  refine hNoBerge m hm2 hmg v' e' hv'_inj he'_inj fun s ↦ ⟨?_, ?_⟩
  · have hstep : bipHyperAdj (w ⟨2 * s.1, by omega⟩) (w ⟨2 * s.1 + 1, by omega⟩) := by
      simpa [Nat.mod_eq_of_lt (by omega : 2 * s.1 + 1 < M)] using hadj ⟨2 * s.1, by omega⟩
    rw [hv'_eq s, he'_eq s] at hstep; exact hstep
  · have hmod : (2 * s.1 + 1 + 1) % M = 2 * ((s.1 + 1) % m) := by
      rw [show 2 * s.1 + 1 + 1 = 2 * (s.1 + 1) by omega, hM_eq]
      by_cases hs1 : s.1 + 1 < m
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs1]
      · rw [show s.1 + 1 = m by omega, Nat.mod_self, Nat.mod_self, Nat.mul_zero]
    have hstep : bipHyperAdj (w ⟨2 * s.1 + 1, by omega⟩)
        (w ⟨2 * ((s.1 + 1) % m), by have := Nat.mod_lt (s.1 + 1) (by omega : 0 < m); omega⟩) := by
      simpa [hmod] using hadj ⟨2 * s.1 + 1, by omega⟩
    rw [he'_eq s, hv'_eq ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩] at hstep; exact hstep

end PrivateHypergraphAlteration

/-! ### 3. Quantitative Sparse Lift and Sparse Incomparability -/

section SparseIncomparability

private lemma nonempty_of_not_nonemptyHom {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {C : Type w₁} [L.Structure C] {D : Type w₂} [L.Structure D]
    (hCD : ¬ NonemptyHom L C D) : Nonempty C := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  refine hCD ((nonemptyHom_iff L C D).mpr
    ⟨⟨isEmptyElim, fun {_} f ↦ isEmptyElim f, fun {n} R x _ ↦ ?_⟩⟩)
  cases n with
  | zero => exact (IsEmpty.false R).elim
  | succ _ => exact isEmptyElim (x 0)

@[ext]
private structure SparseLift {L : Language.{u, v}} (C : Type w₁) [L.Structure C]
    {r n' : ℕ} (_β : RelEdge L C ↪ Fin r) (_H : Finset (Finset (Fin n')))
    (_hH : ∀ e ∈ _H, e.card = r) : Type w₁ where
  fst : C
  snd : Fin n'

private instance instFiniteSparseLift {L : Language.{u, v}} (C : Type w₁) [L.Structure C]
    [Finite C] {r n' : ℕ} (β : RelEdge L C ↪ Fin r) (H : Finset (Finset (Fin n')))
    (hH : ∀ e ∈ H, e.card = r) : Finite (SparseLift C β H hH) :=
  Finite.of_equiv (C × Fin n')
    { toFun := fun ⟨c, i⟩ ↦ ⟨c, i⟩
      invFun := fun z ↦ (z.fst, z.snd)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private instance instStructureSparseLift {L : Language.{u, v}} [L.IsRelational]
    {C : Type w₁} [L.Structure C] {r n' : ℕ}
    (β : RelEdge L C ↪ Fin r) (H : Finset (Finset (Fin n')))
    (hH_card : ∀ e ∈ H, e.card = r) : L.Structure (SparseLift C β H hH_card) where
  funMap {_} f := isEmptyElim f
  RelMap {k} S z :=
    ∃ (e : H) (hz : RelMap S (SparseLift.fst ∘ z)),
      ∀ m : Fin k,
        (z m).snd = e.1.orderEmbOfFin (hH_card e.1 e.2) (β ⟨k, S, ⟨SparseLift.fst ∘ z, hz⟩, m⟩)

/-- **Quantitative Sparse Lift (Erdős–Hajnal–Rödl–Nešetřil Lemma)**: for any purely relational
language `L` with no nullary relation symbols, finite `L`-structures `C` and `D` such that `C` has
finitely many true relation tuples and `¬ NonemptyHom L C D`, and any target girth `g : ℕ`, there
exists a finite `L`-structure `G` with finitely many true relation tuples satisfying
`NonemptyHom L G C`, `HasNoShortCycles L G g`, and `¬ NonemptyHom L G D`. -/
theorem exists_hom_hasNoShortCycles_and_not_nonemptyHom
    {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {C : Type w₁} [L.Structure C] [Finite C] [Finite (TrueRelTuple L C)]
    {D : Type w₂} [L.Structure D] [Finite D]
    (hCD : ¬ NonemptyHom L C D) (g : ℕ) :
    ∃ G : Bundled.{w₁} L.Structure,
      Finite G ∧ Finite (TrueRelTuple L G) ∧ NonemptyHom L G C ∧
        HasNoShortCycles L G g ∧ ¬ NonemptyHom L G D := by
  classical
  have hneC : Nonempty C := nonempty_of_not_nonemptyHom hCD
  by_cases hEmptyD : IsEmpty D
  · let V₁ : Bundled.{w₁} L.Structure :=
      (_root_.Equiv.ulift.{w₁, 0} (α := vertexOne L)).symm.bundledInduced L
    let eV₁ : vertexOne L ≃[L] V₁ :=
      (_root_.Equiv.ulift.{w₁, 0} (α := vertexOne L)).symm.bundledInducedEquiv L
    have hFinV₁ : Finite V₁ := Finite.of_equiv (vertexOne L) eV₁.toEquiv
    have hFinRelV₁ : Finite (TrueRelTuple L V₁) := by
      have : IsEmpty (TrueRelTuple L V₁) :=
        ⟨fun ⟨_, R, ⟨x, hx⟩⟩ ↦ vertexOne_relMap R (eV₁.symm ∘ x) ((eV₁.symm.map_rel R x).mpr hx)⟩
      infer_instance
    have hV₁C : NonemptyHom L V₁ C :=
      (Equiv.nonemptyHom eV₁.symm).trans ((vertexOne_nonemptyHom_iff C).mpr hneC)
    have hV₁Girth : HasNoShortCycles L V₁ g :=
      (Equiv.hasNoShortCycles_iff eV₁ g).mp ((isTreeStructure_vertexOne L).hasNoShortCycles g)
    exact ⟨V₁, hFinV₁, hFinRelV₁, hV₁C, hV₁Girth,
      fun h ↦ let ⟨f⟩ := (nonemptyHom_iff L V₁ D).mp h; hEmptyD.false (f (eV₁ ()))⟩
  · rw [not_isEmpty_iff] at hEmptyD
    have hFinEdge : Finite (RelEdge L C) := by
      let eqv : RelEdge L C ≃ Σ t : TrueRelTuple L C, Fin t.1 :=
        { toFun := fun ⟨n, R, ⟨tx, i⟩⟩ ↦ ⟨⟨n, R, tx⟩, i⟩
          invFun := fun ⟨⟨n, R, tx⟩, i⟩ ↦ ⟨n, R, ⟨tx, i⟩⟩
          left_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
      exact Finite.of_equiv _ eqv.symm
    let r : ℕ := max 2 (Nat.card (RelEdge L C))
    let β : RelEdge L C ↪ Fin r :=
      (Finite.equivFin (RelEdge L C)).toEmbedding.trans (Fin.castLEEmb (le_max_right 2 _))
    have : Nonempty (C → D) := ⟨fun _ ↦ hEmptyD.some⟩
    let K : ℕ := Nat.card (C → D)
    let equivCD : (C → D) ≃ Fin K := Finite.equivFin (C → D)
    let g' : ℕ := max 2 g
    obtain ⟨n', H, _, hH_card, hH_noBerge, hH_noCol⟩ :=
      exists_uniform_hypergraph_no_short_berge_cycle_and_no_coloring
        (le_max_left 2 _) (Nat.card_pos (α := C → D)) (le_max_left 2 g)
    let G₀ := SparseLift C β H hH_card
    let encode : TrueRelTuple L G₀ → H × TrueRelTuple L C := fun t ↦
      (t.2.2.2.choose, ⟨t.1, t.2.1, ⟨SparseLift.fst ∘ t.2.2.1, t.2.2.2.choose_spec.1⟩⟩)
    have encode_inj : Function.Injective encode := by
      rintro ⟨k₁, S₁, ⟨z₁, hz₁⟩⟩ ⟨k₂, S₂, ⟨z₂, hz₂⟩⟩ heq
      dsimp only [encode] at heq
      rcases Prod.mk.inj heq with ⟨he_eq, ht_eq⟩
      obtain ⟨rfl, rfl, hfst⟩ := relTuple_ext ht_eq
      have hfst_eq : SparseLift.fst ∘ z₁ = SparseLift.fst ∘ z₂ := funext hfst
      have hz_eq : z₁ = z₂ := funext fun m ↦ SparseLift.ext (hfst m) (by
        rw [hz₁.choose_spec.2 m, hz₂.choose_spec.2 m]
        have hedge : (⟨k₁, S₁, ⟨SparseLift.fst ∘ z₁, hz₁.choose_spec.1⟩, m⟩ : RelEdge L C) =
            ⟨k₁, S₁, ⟨SparseLift.fst ∘ z₂, hz₂.choose_spec.1⟩, m⟩ := by simp [hfst_eq]
        rw [hedge, he_eq])
      subst hz_eq; rfl
    have hFinRelG : Finite (TrueRelTuple L G₀) := Finite.of_injective encode encode_inj
    let π : G₀ →[L] C :=
      ⟨SparseLift.fst, fun {_} f ↦ isEmptyElim f, fun {_} _ _ hz ↦ hz.choose_spec.1⟩
    have hGirth_g' : HasNoShortCycles L G₀ g' := by
      refine hasNoShortCycles_of_alternatingChain (fun {k} S {z} hz m₁ m₂ hm ↦ ?_)
        (fun ℓ hℓ2 hℓg a τ p q _ hτ_inj hpq hp hq ↦ ?_)
      · obtain ⟨e, hzC, hcoord⟩ := hz
        have hdown : (z m₁).snd = (z m₂).snd := congrArg SparseLift.snd hm
        rw [hcoord m₁, hcoord m₂] at hdown
        have hedge := β.injective ((e.1.orderEmbOfFin (hH_card e.1 e.2)).injective hdown)
        simpa using hedge
      · let e : Fin ℓ → H := fun s ↦ (τ s).2.2.2.choose
        let hzC : ∀ s : Fin ℓ, RelMap (τ s).2.1 (SparseLift.fst ∘ (τ s).2.2.1) :=
          fun s ↦ (τ s).2.2.2.choose_spec.1
        have hcoord : ∀ (s : Fin ℓ) (m : Fin (τ s).1),
            ((τ s).2.2.1 m).snd = (e s).1.orderEmbOfFin (hH_card (e s).1 (e s).2)
              (β ⟨(τ s).1, (τ s).2.1, ⟨SparseLift.fst ∘ (τ s).2.2.1, hzC s⟩, m⟩) :=
          fun s m ↦ (τ s).2.2.2.choose_spec.2 m
        let v : Fin ℓ → Fin n' := fun s ↦ (a s).snd
        have hv_p : ∀ s : Fin ℓ, v s = (e s).1.orderEmbOfFin (hH_card (e s).1 (e s).2)
            (β ⟨(τ s).1, (τ s).2.1, ⟨SparseLift.fst ∘ (τ s).2.2.1, hzC s⟩, p s⟩) :=
          fun s ↦ by simpa [v, hp s] using hcoord s (p s)
        have hv_q : ∀ s : Fin ℓ,
            v ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ =
              (e s).1.orderEmbOfFin (hH_card (e s).1 (e s).2)
                (β ⟨(τ s).1, (τ s).2.1, ⟨SparseLift.fst ∘ (τ s).2.2.1, hzC s⟩, q s⟩) :=
          fun s ↦ by simpa [v, hq s] using hcoord s (q s)
        have hv_in : ∀ s : Fin ℓ, v s ∈ (e s).1 := fun s ↦ by
          rw [hv_p s]; exact Finset.orderEmbOfFin_mem _ _ _
        have hv_next : ∀ s : Fin ℓ,
            v ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ ∈ (e s).1 := fun s ↦ by
          rw [hv_q s]; exact Finset.orderEmbOfFin_mem _ _ _
        have hv_ne : ∀ s : Fin ℓ,
            v s ≠ v ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := fun s heq_v ↦ by
          rw [hv_p s, hv_q s] at heq_v
          have hedge :=
            β.injective (((e s).1.orderEmbOfFin (hH_card (e s).1 (e s).2)).injective heq_v)
          exact hpq s (by simpa using hedge)
        have he_ne : ∀ s : Fin ℓ,
            e s ≠ e ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := fun s heq_e ↦ by
          let s' : Fin ℓ := ⟨(s.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
          let emb : H → Fin r → Fin n' := fun b ↦ b.1.orderEmbOfFin (hH_card b.1 b.2)
          have hs'_eq : e s = e s' := heq_e
          have hemb_eq :
              (e s).1.orderEmbOfFin (hH_card (e s).1 (e s).2)
                (β ⟨(τ s).1, (τ s).2.1, ⟨SparseLift.fst ∘ (τ s).2.2.1, hzC s⟩, q s⟩) =
              (e s).1.orderEmbOfFin (hH_card (e s).1 (e s).2)
                (β ⟨(τ s').1, (τ s').2.1, ⟨SparseLift.fst ∘ (τ s').2.2.1, hzC s'⟩, p s'⟩) :=
            (hv_q s).symm.trans ((hv_p s').trans (congrFun (congrArg emb hs'_eq.symm) _))
          have hedge_eq := β.injective
            (((e s).1.orderEmbOfFin (hH_card (e s).1 (e s).2)).injective hemb_eq)
          have hτ_eq : τ s = τ s' := encode_inj (Prod.ext hs'_eq
            (congrArg (fun ed : RelEdge L C ↦ (⟨ed.1, ed.2.1, ed.2.2.1⟩ : TrueRelTuple L C))
              hedge_eq))
          have hval : s.1 = (s.1 + 1) % ℓ := congrArg Fin.val (hτ_inj hτ_eq)
          by_cases hsl : s.1 + 1 < ℓ
          · rw [Nat.mod_eq_of_lt hsl] at hval; omega
          · rw [show s.1 + 1 = ℓ by omega, Nat.mod_self] at hval; omega
        exact no_closed_nbt_chain_of_no_short_berge_cycle
          hH_noBerge hℓ2 hℓg v e hv_in hv_next hv_ne he_ne
    have hNotGD : ¬ NonemptyHom L G₀ D := by
      intro hGD
      obtain ⟨f⟩ := (nonemptyHom_iff L G₀ D).mp hGD
      obtain ⟨e, heH, col, hmono⟩ := hH_noCol (fun x ↦ equivCD (fun c ↦ f ⟨c, x⟩))
      let φ : C → D := equivCD.symm col
      have hφ_eq : ∀ x ∈ e, ∀ c : C, f ⟨c, x⟩ = φ c := fun x hxe c ↦ by
        have hfun : (fun c' ↦ f ⟨c', x⟩) = φ := by
          simpa [φ] using congrArg equivCD.symm (hmono x hxe)
        exact congrFun hfun c
      refine hCD ((nonemptyHom_iff L C D).mpr
        ⟨⟨φ, fun {_} fn ↦ isEmptyElim fn, fun {k} R y hy ↦ ?_⟩⟩)
      let z : Fin k → G₀ := fun m ↦
        ⟨y m, e.orderEmbOfFin (hH_card e heH) (β ⟨k, R, ⟨y, hy⟩, m⟩)⟩
      have hzG : RelMap R z := ⟨⟨e, heH⟩, hy, fun _ ↦ rfl⟩
      have hfz : RelMap R (f ∘ z) := f.map_rel R z hzG
      have hcomp : f ∘ z = φ ∘ y := funext fun m ↦
        hφ_eq _ (Finset.orderEmbOfFin_mem e (hH_card e heH) _) (y m)
      rwa [hcomp] at hfz
    exact ⟨⟨G₀, inferInstance⟩, inferInstance, hFinRelG, (nonemptyHom_iff L G₀ C).mpr ⟨π⟩,
      hGirth_g'.anti (le_max_right 2 g), hNotGD⟩

/-- **Sparse Incomparability Lemma**: if `L` is purely relational with no nullary relation symbols,
`C` is a finite core with finitely many true relation tuples that is not a tree structure, `D` is a
finite `L`-structure with `¬ NonemptyHom L C D`, and `g : ℕ`, then there exists a finite
`L`-structure `G` with finitely many true relation tuples satisfying `NonemptyHom L G C`,
`HasNoShortCycles L G g`, `¬ NonemptyHom L C G`, and `¬ NonemptyHom L G D`. -/
theorem sparse_incomparability
    {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {C : Type w₁} [L.Structure C] [Finite C] [Finite (TrueRelTuple L C)]
    (hCore : IsCore L C) (hNotTree : ¬ IsTreeStructure L C)
    {D : Type w₂} [L.Structure D] [Finite D]
    (hCD : ¬ NonemptyHom L C D) (g : ℕ) :
    ∃ G : Bundled.{w₁} L.Structure,
      Finite G ∧ Finite (TrueRelTuple L G) ∧ NonemptyHom L G C ∧
        HasNoShortCycles L G g ∧ ¬ NonemptyHom L C G ∧ ¬ NonemptyHom L G D := by
  classical
  have hneC : Nonempty C := nonempty_of_not_nonemptyHom hCD
  by_cases hForest : (incidenceGraph L C).IsForest
  · have hC_girth : HasNoShortCycles L C g :=
      (hasNoShortCycles_iff L C g).mpr fun _ p hp ↦ (Graph.isForest_def.mp hForest p hp).elim
    have hNotConn : ¬ (incidenceGraph L C).Connected := fun hConn ↦
      hNotTree ((isTreeStructure_iff L C).mpr ⟨hneC, (Graph.isTree_def _).mpr ⟨hConn, hForest⟩⟩)
    obtain ⟨c₀⟩ := hneC
    have hex_unreach : ∃ c₁ : C, ¬ (incidenceGraph L C).Reachable (Sum.inl c₀) (Sum.inl c₁) := by
      by_contra! hall
      apply hNotConn
      rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨Sum.inl c₀, Set.mem_univ _⟩, fun u₁ u₂ _ _ ↦ ?_⟩
      have hreach_c₀ : ∀ w, (incidenceGraph L C).Reachable (Sum.inl c₀) w := fun w ↦ by
        rcases w with a | ⟨n, R, ⟨x, hx⟩⟩
        · exact hall a
        · cases n with
          | zero => exact (IsEmpty.false R).elim
          | succ _ => exact (hall (x 0)).trans (incidenceGraph_isLink_mk R x hx 0).reachable
      exact (hreach_c₀ u₁).symm.trans (hreach_c₀ u₂)
    obtain ⟨c₁, hc₁⟩ := hex_unreach
    let S₁ : L.Substructure C :=
      { carrier := { a : C | (incidenceGraph L C).Reachable (Sum.inl c₀) (Sum.inl a) }
        fun_mem := fun {_} f ↦ isEmptyElim f }
    let S₂ : L.Substructure C :=
      { carrier := { a : C | ¬ (incidenceGraph L C).Reachable (Sum.inl c₀) (Sum.inl a) }
        fun_mem := fun {_} f ↦ isEmptyElim f }
    have hS₁_ne_top : S₁ ≠ ⊤ := fun htop ↦ by
      have hc₁_mem : c₁ ∈ S₁ := by rw [htop]; trivial
      exact hc₁ hc₁_mem
    have hS₂_ne_top : S₂ ≠ ⊤ := fun htop ↦ by
      have hc₀_mem : c₀ ∈ S₂ := by rw [htop]; trivial
      exact hc₀_mem (Graph.Reachable.refl (Set.mem_univ _))
    have hNotBoth : ¬ (NonemptyHom L S₁ D ∧ NonemptyHom L S₂ D) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨f₁⟩ := (nonemptyHom_iff L S₁ D).mp h₁
      obtain ⟨f₂⟩ := (nonemptyHom_iff L S₂ D).mp h₂
      refine hCD ((nonemptyHom_iff L C D).mpr
        ⟨⟨fun a ↦ if ha : a ∈ S₁ then f₁ ⟨a, ha⟩ else f₂ ⟨a, ha⟩,
          fun {_} fn ↦ isEmptyElim fn, fun {n} R x hx ↦ ?_⟩⟩)
      cases n with
      | zero => exact (IsEmpty.false R).elim
      | succ k =>
        by_cases hx0 : x 0 ∈ S₁
        · have hall_S₁ : ∀ i : Fin (k + 1), x i ∈ S₁ := fun i ↦
            hx0.trans ((incidenceGraph_isLink_mk R x hx 0).reachable.trans
              (incidenceGraph_isLink_mk R x hx i).symm.reachable)
          let x₁ : Fin (k + 1) → S₁ := fun i ↦ ⟨x i, hall_S₁ i⟩
          have hx₁_rel : RelMap R x₁ := (S₁.subtype.map_rel R x₁).mp hx
          have hcomp :
              (fun a ↦ if ha : a ∈ S₁ then f₁ ⟨a, ha⟩ else f₂ ⟨a, ha⟩) ∘ x = f₁ ∘ x₁ :=
            funext fun i ↦ by simp only [Function.comp_apply, hall_S₁ i, ↓reduceDIte, x₁]
          rw [hcomp]; exact f₁.map_rel R x₁ hx₁_rel
        · have hall_not_S₁ : ∀ i : Fin (k + 1), x i ∉ S₁ := fun i hxi ↦
            hx0 (hxi.trans ((incidenceGraph_isLink_mk R x hx i).reachable.trans
              (incidenceGraph_isLink_mk R x hx 0).symm.reachable))
          let x₂ : Fin (k + 1) → S₂ := fun i ↦ ⟨x i, hall_not_S₁ i⟩
          have hx₂_rel : RelMap R x₂ := (S₂.subtype.map_rel R x₂).mp hx
          have hcomp :
              (fun a ↦ if ha : a ∈ S₁ then f₁ ⟨a, ha⟩ else f₂ ⟨a, ha⟩) ∘ x = f₂ ∘ x₂ :=
            funext fun i ↦ by simp only [Function.comp_apply, hall_not_S₁ i, ↓reduceDIte, x₂]
          rw [hcomp]; exact f₂.map_rel R x₂ hx₂_rel
    have hex_sub : ∃ S' : L.Substructure C, S' ≠ ⊤ ∧ ¬ NonemptyHom L S' D := by
      by_cases h1 : NonemptyHom L S₁ D
      · exact ⟨S₂, hS₂_ne_top, fun h2 ↦ hNotBoth ⟨h1, h2⟩⟩
      · exact ⟨S₁, hS₁_ne_top, h1⟩
    obtain ⟨S', hS'_ne, hS'D⟩ := hex_sub
    refine ⟨⟨S', inferInstance⟩, inferInstance, Substructure.finite_relTuple S',
      Substructure.nonemptyHom_subtype S',
      Hom.hasNoShortCycles_of_injective S'.subtype.toHom S'.subtype.injective hC_girth, ?_, hS'D⟩
    exact fun hCS' ↦ hS'_ne ((isCore_iff_forall_nonemptyHom C).mp hCore S' hCS')
  · rw [Graph.isForest_def] at hForest; push Not at hForest
    obtain ⟨v₀, c₀, hc₀⟩ := hForest
    let g₀ : ℕ := max g c₀.length
    have hNotC_g₀ : ¬ HasNoShortCycles L C g₀ := fun hC ↦ by
      have hlt := (hasNoShortCycles_iff L C g₀).mp hC v₀ c₀ hc₀
      have hle : c₀.length ≤ g₀ := le_max_right g c₀.length
      omega
    obtain ⟨G, hFinG, hFinRelG, hGC, hG_g₀, hGD⟩ :=
      exists_hom_hasNoShortCycles_and_not_nonemptyHom hCD g₀
    refine ⟨G, hFinG, hFinRelG, hGC, hG_g₀.anti (le_max_left g c₀.length), ?_, hGD⟩
    intro hCG
    obtain ⟨f⟩ := (nonemptyHom_iff L C G).mp hCG
    obtain ⟨π⟩ := (nonemptyHom_iff L G C).mp hGC
    have hf_inj : Function.Injective f :=
      Function.Injective.of_comp (hCore.bijective_of_hom_self (π.comp f)).injective
    exact hNotC_g₀ (Hom.hasNoShortCycles_of_injective f hf_inj hG_g₀)

end SparseIncomparability

/-! ### 4. Nešetřil–Tardif Finite Duality Converse -/

section FiniteDualityConverse

/-- **Nešetřil–Tardif Finite Duality Converse (Finite Cores)**: if `X` is a finite core with
finitely many true relation tuples over a purely relational language `L` without nullary relation
symbols, `Y` is a finite `L`-structure with `¬ NonemptyHom L X Y`, and `(X, Y)` forms a finite
duality pair across finite `L`-structures with finitely many true tuples, then `X` is a tree
structure. -/
theorem isTreeStructure_of_isCore_of_finite_dual
    {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {X : Type w₁} [L.Structure X] [Finite X] [Finite (TrueRelTuple L X)]
    {Y : Type w₂} [L.Structure Y] [Finite Y]
    (hCore : IsCore L X) (hXY : ¬ NonemptyHom L X Y)
    (hDual : ∀ (A : Bundled.{w₁} L.Structure), Finite A → Finite (TrueRelTuple L A) →
      (NonemptyHom L X A ↔ ¬ NonemptyHom L A Y)) :
    IsTreeStructure L X := by
  by_contra hNotTree
  obtain ⟨G, hFinG, hFinRelG, _, _, hXG, hGY⟩ := sparse_incomparability hCore hNotTree hXY 1
  exact hXG ((hDual G hFinG hFinRelG).mpr hGY)

/-- **Nešetřil–Tardif Finite Duality Converse**: if `X` is a finite `L`-structure with finitely many
true relation tuples over a purely relational language `L` without nullary relation symbols, `Y` is
a finite `L`-structure with `¬ NonemptyHom L X Y`, and `(X, Y)` forms a finite duality pair across
finite `L`-structures with finitely many true tuples, then `X` is homomorphically equivalent to a
finite tree structure `T`. -/
theorem exists_homEquiv_isTreeStructure_of_finite_dual
    {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {X : Type w₁} [L.Structure X] [Finite X] [Finite (TrueRelTuple L X)]
    {Y : Type w₂} [L.Structure Y] [Finite Y]
    (hXY : ¬ NonemptyHom L X Y)
    (hDual : ∀ (A : Bundled.{w₁} L.Structure), Finite A → Finite (TrueRelTuple L A) →
      (NonemptyHom L X A ↔ ¬ NonemptyHom L A Y)) :
    ∃ T : Bundled.{w₁} L.Structure,
      Finite T ∧ Finite (TrueRelTuple L T) ∧ IsTreeStructure L T ∧ HomEquiv L X T := by
  obtain ⟨S, _, hCoreS, hEquivXS, _⟩ := exists_isCore_substructure_of_finite (L := L) X
  have hFinRelS : Finite (TrueRelTuple L S) := Substructure.finite_relTuple S
  have hSY : ¬ NonemptyHom L S Y := fun h ↦ hXY ((hEquivXS.nonemptyHom_right_congr Y).mpr h)
  have hDualS : ∀ (A : Bundled.{w₁} L.Structure), Finite A → Finite (TrueRelTuple L A) →
      (NonemptyHom L S A ↔ ¬ NonemptyHom L A Y) := fun A hFA hFRA ↦
    (hEquivXS.nonemptyHom_right_congr A).symm.trans (hDual A hFA hFRA)
  have hTreeS : IsTreeStructure L S :=
    @isTreeStructure_of_isCore_of_finite_dual L _ _ S _ _ hFinRelS Y _ _ hCoreS hSY hDualS
  exact ⟨⟨S, inferInstance⟩, inferInstance, hFinRelS, hTreeS, hEquivXS⟩

/-- **Nešetřil–Tardif Duality Converse for `IsDualityPair`**: if `(X, Y)` is a duality pair
(`IsDualityPair.{w₁} L X Y`) with `X` and `Y` finite and `TrueRelTuple L X` finite, then `X` is
homomorphically equivalent to a finite tree structure `T`. -/
theorem exists_homEquiv_isTreeStructure_of_isDualityPair
    {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {X : Type w₁} [L.Structure X] [Finite X] [Finite (TrueRelTuple L X)]
    {Y : Type w₂} [L.Structure Y] [Finite Y]
    (hDual : IsDualityPair.{w₁} L X Y) :
    ∃ T : Bundled.{w₁} L.Structure,
      Finite T ∧ Finite (TrueRelTuple L T) ∧ IsTreeStructure L T ∧ HomEquiv L X T := by
  refine exists_homEquiv_isTreeStructure_of_finite_dual hDual.not_nonemptyHom fun A _ _ ↦ ?_
  have hiff := hDual.nonemptyHom_right_iff_not_nonemptyHom_left A
  exact ⟨fun hXA hAY ↦ hiff.mp hAY hXA, fun hnAY ↦ by by_contra hnXA; exact hnAY (hiff.mpr hnXA)⟩

/-- **Nešetřil–Tardif Core Duality Converse for `IsDualityPair`**: if `X` is a finite core with
finitely many true relation tuples, `Y` is finite, and `IsDualityPair.{w₁} L X Y` holds, then `X`
is a tree structure. -/
theorem isTreeStructure_of_isCore_of_isDualityPair
    {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {X : Type w₁} [L.Structure X] [Finite X] [Finite (TrueRelTuple L X)]
    {Y : Type w₂} [L.Structure Y] [Finite Y]
    (hCore : IsCore L X) (hDual : IsDualityPair.{w₁} L X Y) :
    IsTreeStructure L X := by
  refine isTreeStructure_of_isCore_of_finite_dual hCore hDual.not_nonemptyHom fun A _ _ ↦ ?_
  have hiff := hDual.nonemptyHom_right_iff_not_nonemptyHom_left A
  exact ⟨fun hXA hAY ↦ hiff.mp hAY hXA, fun hnAY ↦ by by_contra hnXA; exact hnAY (hiff.mpr hnXA)⟩

end FiniteDualityConverse

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma finite_relTuple_graph (A : Type w) [Language.graph.Structure A] [Finite A] :
    Finite (TrueRelTuple Language.graph A) := by
  refine Finite.of_injective (fun t : TrueRelTuple Language.graph A ↦
    (match t with | ⟨2, .adj, ⟨y, _⟩⟩ => (y 0, y 1) : A × A)) ?_
  rintro ⟨_ | _ | _ | _, S, ⟨y₁, _⟩⟩ ⟨_ | _ | _ | _, S', ⟨y₂, _⟩⟩ h <;> cases S <;> cases S'
  have hy : y₁ = y₂ := funext fun m ↦ by
    rcases m with ⟨_ | _ | _, hm⟩
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · omega
  subst hy; rfl

/-- Every positive-length directed cycle `directedCycle n` (`1 ≤ n`) is a finite core in
`FirstOrder.Language.graph`. -/
theorem isCore_directedCycle {n : ℕ} (hn : 1 ≤ n) :
    IsCore Language.graph (directedCycle n) := by
  rw [isCore_iff_forall_hom_self_surjective]
  intro f y
  let vtx : ℕ → directedCycle n := fun i ↦ (⟨i % n, Nat.mod_lt _ (by omega)⟩ : Fin n)
  let val : directedCycle n → ℕ := fun x ↦ (x : Fin n).1
  have hstep : ∀ k : ℕ, val (f (vtx k)) = (val (f (vtx 0)) + k) % n := by
    intro k; induction k with
    | zero =>
      have h0 : val (f (vtx 0)) < n := (f (vtx 0) : Fin n).2
      rw [Nat.add_zero, Nat.mod_eq_of_lt h0]
    | succ k ih =>
      have huw : @RelMap Language.graph (directedCycle n) _ 2 adj ![vtx k, vtx (k + 1)] := by
        rw [directedCycle_relMap_iff]; dsimp [vtx]; simp [Nat.add_mod]
      have hfuw : (val (f (vtx k)) + 1) % n = val (f (vtx (k + 1))) :=
        (directedCycle_relMap_iff n (f ∘ ![vtx k, vtx (k + 1)])).mp
          (f.map_rel adj ![vtx k, vtx (k + 1)] huw)
      calc
        val (f (vtx (k + 1))) = (val (f (vtx k)) + 1) % n := hfuw.symm
        _ = ((val (f (vtx 0)) + k) % n + 1) % n := by rw [ih]
        _ = (val (f (vtx 0)) + (k + 1)) % n := by
          rw [Nat.add_mod ((val (f (vtx 0)) + k) % n) 1 n, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_assoc]
  let a₀ : ℕ := val (f (vtx 0))
  have ha₀ : a₀ < n := (f (vtx 0) : Fin n).2
  let k : ℕ := ((y : Fin n).1 + n - a₀) % n
  refine ⟨vtx k, Fin.ext ?_⟩
  change val (f (vtx k)) = (y : Fin n).1
  rw [hstep k]
  calc
    (a₀ + k) % n = (a₀ % n + ((y : Fin n).1 + n - a₀) % n) % n := by simp [k, Nat.add_mod]
    _ = (a₀ + ((y : Fin n).1 + n - a₀)) % n := (Nat.add_mod a₀ _ n).symm
    _ = ((y : Fin n).1 + n) % n := by rw [show a₀ + ((y : Fin n).1 + n - a₀) = (y : Fin n).1 + n
        by omega]
    _ = (y : Fin n).1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (y : Fin n).2]

/-- **Non-vacuity witness for `sparse_incomparability`**: between the directed 3-cycle
`directedCycle 3` and the single directed edge `directedPath 1` (`0 → 1`), there exists a finite
digraph `G` of incidence girth strictly exceeding `2 * 4 = 8` admitting a homomorphism to `C_3`, no
homomorphism from `C_3`, and no homomorphism to `E_1`. -/
theorem exists_sparse_incomparable_between_directedCycle_and_edge :
    ∃ G : Bundled.{0} Language.graph.Structure,
      Finite G ∧ Finite (TrueRelTuple Language.graph G) ∧
      NonemptyHom Language.graph G (directedCycle 3) ∧
      HasNoShortCycles Language.graph G 4 ∧
      ¬ NonemptyHom Language.graph (directedCycle 3) G ∧
      ¬ NonemptyHom Language.graph G (directedPath 1) := by
  have : IsEmpty (Language.graph.Relations 0) := ⟨fun r ↦ nomatch r⟩
  have : Finite (directedCycle 3) := inferInstanceAs (Finite (Fin 3))
  have : Finite (TrueRelTuple Language.graph (directedCycle 3)) :=
    finite_relTuple_graph (directedCycle 3)
  have : Finite (directedPath 1) := inferInstanceAs (Finite (Fin 2))
  have hCD : ¬ NonemptyHom Language.graph (directedCycle 3) (directedPath 1) := by
    intro h
    obtain ⟨f⟩ := (nonemptyHom_iff Language.graph (directedCycle 3) (directedPath 1)).mp h
    let c0 : directedCycle 3 := (⟨0, by decide⟩ : Fin 3)
    let c1 : directedCycle 3 := (⟨1, by decide⟩ : Fin 3)
    let c2 : directedCycle 3 := (⟨2, by decide⟩ : Fin 3)
    have h01 : @RelMap Language.graph (directedCycle 3) _ 2 adj ![c0, c1] :=
      (directedCycle_relMap_iff 3 _).mpr rfl
    have h12 : @RelMap Language.graph (directedCycle 3) _ 2 adj ![c1, c2] :=
      (directedCycle_relMap_iff 3 _).mpr rfl
    have hf01 : (f c0 : Fin 2).1 + 1 = (f c1 : Fin 2).1 := f.map_rel adj ![c0, c1] h01
    have hf12 : (f c1 : Fin 2).1 + 1 = (f c2 : Fin 2).1 := f.map_rel adj ![c1, c2] h12
    omega
  exact sparse_incomparability (isCore_directedCycle (by decide))
    (not_isTreeStructure_directedCycle (by decide)) hCD 4

/-- **Sharpness and non-vacuity witness for `exists_homEquiv_isTreeStructure_of_isDualityPair`**:
the oriented complete bipartite digraph `K_{2, 2}` on `Fin 4` is not itself a tree structure, yet
forms a strict duality pair `(K_{2, 2}, vertexOne graph)` whose core retract is a finite tree
structure homomorphically equivalent to `K_{2, 2}`. -/
theorem exists_not_isTreeStructure_with_isDualityPair_and_tree_homEquiv :
    ∃ X : Bundled.{0} Language.graph.Structure,
      Finite X ∧ Finite (TrueRelTuple Language.graph X) ∧
      ¬ IsTreeStructure Language.graph X ∧
      ¬ NonemptyHom Language.graph X (vertexOne Language.graph) ∧
      IsDualityPair.{0} Language.graph X (vertexOne Language.graph) ∧
      ∃ T : Bundled.{0} Language.graph.Structure,
        Finite T ∧ Finite (TrueRelTuple Language.graph T) ∧
        IsTreeStructure Language.graph T ∧ HomEquiv Language.graph X T := by
  have : IsEmpty (Language.graph.Relations 0) := ⟨fun r ↦ nomatch r⟩
  let sK22 : Language.graph.Structure (Fin 4) :=
    { funMap := fun {_} f ↦ isEmptyElim f
      RelMap := fun {m} R x ↦ match m, R with | 2, .adj => (x 0).1 < 2 ∧ 2 ≤ (x 1).1 }
  let X : Bundled.{0} Language.graph.Structure := ⟨Fin 4, sK22⟩
  have hFinX : Finite X := inferInstanceAs (Finite (Fin 4))
  have hFinRelX : Finite (TrueRelTuple Language.graph X) := finite_relTuple_graph X
  have hEquivEdge : HomEquiv Language.graph (singletonRel adj) X := by
    refine (homEquiv_iff Language.graph (singletonRel adj) X).mpr ⟨?_, ?_⟩
    · refine (nonemptyHom_singletonRel_iff adj X).mpr
        ⟨![(⟨0, by decide⟩ : Fin 4), (⟨2, by decide⟩ : Fin 4)], ⟨by decide, by decide⟩⟩
    · refine (nonemptyHom_iff Language.graph X (singletonRel adj)).mpr
        ⟨⟨fun u : Fin 4 ↦ if u.1 < 2 then (0 : Fin 2) else (1 : Fin 2),
          fun {_} f ↦ isEmptyElim f, fun {m} R x hx ↦ ?_⟩⟩
      cases R
      obtain ⟨hx0, hx1⟩ : (x 0 : Fin 4).1 < 2 ∧ 2 ≤ (x 1 : Fin 4).1 := hx
      refine (singletonRel_relMap_same adj adj _).mpr ⟨rfl, funext fun i ↦ ?_⟩
      have hn1 : ¬ (x 1 : Fin 4).1 < 2 := by omega
      fin_cases i
      · change (if (x 0 : Fin 4).1 < 2 then (0 : Fin 2) else 1) = 0; simp [hx0]
      · change (if (x 1 : Fin 4).1 < 2 then (0 : Fin 2) else 1) = 1; simp [hn1]
  have hNotTreeX : ¬ IsTreeStructure Language.graph X := by
    intro hTree
    have h4 := (hasNoShortCycles_iff_of_one_le (by decide : 1 ≤ 4)).mp (hTree.hasNoShortCycles 4)
    let a4 : Fin 4 → X :=
      ![(⟨0, by decide⟩ : Fin 4), ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
    have ha4_inj : Function.Injective a4 := by
      intro i j hij
      have hv : (a4 i : Fin 4).1 = (a4 j : Fin 4).1 := congrArg Fin.val hij
      fin_cases i <;> fin_cases j <;> simp [a4] at hv ⊢
    let c4 : Fin 4 → Fin 2 → X :=
      ![![(⟨0, by decide⟩ : Fin 4), ⟨2, by decide⟩],
        ![(⟨1, by decide⟩ : Fin 4), ⟨2, by decide⟩],
        ![(⟨1, by decide⟩ : Fin 4), ⟨3, by decide⟩],
        ![(⟨0, by decide⟩ : Fin 4), ⟨3, by decide⟩] ]
    have hc4 : ∀ s : Fin 4, @RelMap Language.graph X _ 2 adj (c4 s) := by
      intro s; fin_cases s <;> exact ⟨by decide, by decide⟩
    let τ4 : Fin 4 → TrueRelTuple Language.graph X := fun s ↦ ⟨2, adj, ⟨c4 s, hc4 s⟩⟩
    have hτ4_inj : Function.Injective τ4 := by
      intro i j hij
      obtain ⟨_, -, hxx⟩ := relTuple_ext hij
      have h0 : (c4 i 0 : Fin 4).1 = (c4 j 0 : Fin 4).1 := congrArg Fin.val (hxx 0)
      have h1 : (c4 i 1 : Fin 4).1 = (c4 j 1 : Fin 4).1 := congrArg Fin.val (hxx 1)
      fin_cases i <;> fin_cases j <;> simp [c4] at h0 h1 ⊢
    let p4 : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    let q4 : Fin 4 → Fin 2 := ![1, 0, 1, 0]
    refine h4.2 4 (by decide) le_rfl a4 τ4 p4 q4 ha4_inj hτ4_inj ?_ ?_ ?_
    · intro s; fin_cases s <;> simp [p4, q4]
    · intro s; fin_cases s <;> rfl
    · intro s; fin_cases s <;> rfl
  have hNotXV : ¬ NonemptyHom Language.graph X (vertexOne Language.graph) :=
    fun hXV ↦ not_nonemptyHom_singletonRel_vertexOne
      (((homEquiv_iff Language.graph (singletonRel adj) X).mp hEquivEdge).1.trans hXV)
  have hDualXV : IsDualityPair.{0} Language.graph X (vertexOne Language.graph) :=
    (IsDualityPair.congr_left hEquivEdge).mp isDualityPair_singletonRel_vertexOne
  exact ⟨X, hFinX, hFinRelX, hNotTreeX, hNotXV, hDualXV,
    exists_homEquiv_isTreeStructure_of_isDualityPair hDualXV⟩

end Witnesses

end PaperLib.FirstOrder.Language
