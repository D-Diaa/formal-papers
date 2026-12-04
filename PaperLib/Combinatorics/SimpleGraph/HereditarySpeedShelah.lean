module

public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedRamsey
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Shelah Splitting Trees and Unipartite Cochromatic Decomposition Below the Bell Threshold

This module proves the finite Shelah splitting-tree chain extraction theorem, the unipartite
Shelah-rank cochromatic lemma, and the bipartite star-extraction contradiction under standard Lean
axioms, supporting the Balogh–Bollobás–Weinreich and Atminas–Collins–Foniok–Lozin classification
of hereditary graph families around the Bell-number speed threshold.

## Main definitions

* `PaperLib.SimpleGraph.HasSplitTree`, `PaperLib.SimpleGraph.shelahHeight`: binary splitting trees
  and the exact Shelah height bound.

## Main results

* `PaperLib.SimpleGraph.hasChainOfLength_of_hasSplitTree`: every splitting tree of height
  `shelahHeight (3 * k) (3 * k + 1)` yields an induced chain of length `k`.
* `PaperLib.SimpleGraph.exists_hom_cover_of_avoiding_bell_obstructions`: every finite graph
  satisfying `AvoidsBellObstructions G c t` can be partitioned into a bounded number of cliques
  and independent sets.
* `PaperLib.SimpleGraph.false_of_extracted_bip_stars`: bipartite greedy star extraction between
  disjoint homogeneous sets terminates in bounded steps under `AvoidsBellObstructions`.

## References

* J. Balogh, B. Bollobás, and D. Weinreich, "A Jump to the Bell Number for Hereditary Graph
  Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48,
  `doi:10.1016/j.jctb.2005.02.005`.
* A. Atminas, A. Collins, J. Foniok, and V. V. Lozin, "Deciding the Bell Number for Hereditary
  Graph Properties", *SIAM J. Discrete Math.* **30**:1 (2016), 322–338,
  `doi:10.1137/15M1009992`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators

/-! ### 4. Shelah Binary Splitting Trees and Chain Extraction -/

/-- Binary splitting tree of height `h` on `U` split by elements of `W` via relation `R`. -/
@[expose]
def HasSplitTree {α β : Type*} (R : α → β → Prop) :
    Finset α → Finset β → ℕ → Prop
  | U, _, 0 => U.Nonempty
  | U, W, h + 1 => by
      classical
      exact ∃ y ∈ W,
        HasSplitTree R (U.filter fun x ↦ R x y) W h ∧
        HasSplitTree R (U.filter fun x ↦ ¬R x y) W h

theorem HasSplitTree.nonempty {α β : Type*} {R : α → β → Prop} {U : Finset α} {W : Finset β} :
    ∀ {d : ℕ}, HasSplitTree R U W d → U.Nonempty
  | 0, h => h
  | _ + 1, ⟨_, _, hT, _⟩ => by
      classical
      exact hT.nonempty.mono (Finset.filter_subset _ _)

theorem HasSplitTree.mono {α β : Type*} {R : α → β → Prop} {d : ℕ} :
    ∀ {U₁ U₂ : Finset α} {W₁ W₂ : Finset β},
      U₁ ⊆ U₂ → W₁ ⊆ W₂ → HasSplitTree R U₁ W₁ d → HasSplitTree R U₂ W₂ d := by
  induction d with
  | zero => intro _ _ _ _ hU _ h; exact Finset.Nonempty.mono hU h
  | succ d ih =>
    intro U₁ U₂ W₁ W₂ hU hW ⟨y, hyW, hT, hF⟩
    classical
    exact ⟨y, hW hyW,
      ih (Finset.filter_subset_filter _ hU) hW hT,
      ih (Finset.filter_subset_filter _ hU) hW hF⟩

theorem HasSplitTree.anti_height {α β : Type*} {R : α → β → Prop} {U : Finset α}
    {W : Finset β} :
    ∀ {h₁ h₂ : ℕ}, h₁ ≤ h₂ → HasSplitTree R U W h₂ → HasSplitTree R U W h₁
  | 0, _, _, h => h.nonempty
  | _ + 1, 0, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle, ⟨y, hyW, hT, hF⟩ =>
      ⟨y, hyW, hT.anti_height (Nat.le_of_succ_le_succ hle),
        hF.anti_height (Nat.le_of_succ_le_succ hle)⟩

private lemma hasSplitTree_coloring_dichotomy {α β : Type*} {R : α → β → Prop}
    (c : β → Bool) :
    ∀ (s h₀ h₁ : ℕ), h₀ + h₁ = s → ∀ (U : Finset α) (W : Finset β),
      HasSplitTree R U W s →
      HasSplitTree R U (W.filter fun y ↦ c y = false) h₀ ∨
      HasSplitTree R U (W.filter fun y ↦ c y = true) h₁ := by
  classical
  intro s
  induction s with
  | zero =>
    intro h₀ h₁ hs U W htree
    have h0 : h₀ = 0 := by omega
    subst h0; exact Or.inl htree.nonempty
  | succ s ih =>
    intro h₀ h₁ hs U W htree
    cases h₀ with
    | zero => exact Or.inl htree.nonempty
    | succ h₀' =>
      cases h₁ with
      | zero => exact Or.inr htree.nonempty
      | succ h₁' =>
        obtain ⟨y, hyW, hT, hF⟩ := htree
        cases hcy : c y
        · rcases ih h₀' (h₁' + 1) (by omega) _ W hT with hT0 | hT1
          · rcases ih h₀' (h₁' + 1) (by omega) _ W hF with hF0 | hF1
            · exact Or.inl ⟨y, Finset.mem_filter.mpr ⟨hyW, hcy⟩, hT0, hF0⟩
            · exact Or.inr (hF1.mono (Finset.filter_subset _ _) Finset.Subset.rfl)
          · exact Or.inr (hT1.mono (Finset.filter_subset _ _) Finset.Subset.rfl)
        · rcases ih (h₀' + 1) h₁' (by omega) _ W hT with hT0 | hT1
          · exact Or.inl (hT0.mono (Finset.filter_subset _ _) Finset.Subset.rfl)
          · rcases ih (h₀' + 1) h₁' (by omega) _ W hF with hF0 | hF1
            · exact Or.inl (hF0.mono (Finset.filter_subset _ _) Finset.Subset.rfl)
            · exact Or.inr ⟨y, Finset.mem_filter.mpr ⟨hyW, hcy⟩, hT1, hF1⟩

/-- Recursive Shelah splitting-tree height threshold guaranteeing either an increasing order chain
of length `a` or a strictly decreasing order chain of length `b`. -/
@[expose]
def shelahHeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 => shelahHeight a (b + 1) + shelahHeight (a + 1) b + 2

private lemma exists_order_chain_of_hasSplitTree {α β : Type*} (R : α → β → Prop) :
    ∀ (s a b : ℕ), a + b = s → ∀ (U : Finset α) (W : Finset β),
      HasSplitTree R U W (shelahHeight a b) →
      (∃ (x : Fin a → α) (y : Fin a → β), (∀ i, x i ∈ U) ∧ (∀ i, y i ∈ W) ∧
        ∀ i j : Fin a, R (x i) (y j) ↔ i ≤ j) ∨
      (∃ (x : Fin b → α) (y : Fin b → β), (∀ i, x i ∈ U) ∧ (∀ i, y i ∈ W) ∧
        ∀ i j : Fin b, R (x i) (y j) ↔ j < i) := by
  classical
  intro s
  induction s with
  | zero =>
    intro a b hs _ _ _
    have ha : a = 0 := by omega
    subst ha
    exact Or.inl ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ s ih =>
    intro a b hs U W htree
    cases a with
    | zero =>
      exact Or.inl ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ a' =>
      cases b with
      | zero =>
        exact Or.inr ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      | succ b' =>
        simp only [shelahHeight] at htree
        obtain ⟨y₀, hy₀W, hT, hF⟩ := htree
        obtain ⟨u₀, hu₀F⟩ := hF.nonempty
        have hu₀U : u₀ ∈ U := (Finset.mem_filter.mp hu₀F).1
        have hu₀nR : ¬R u₀ y₀ := (Finset.mem_filter.mp hu₀F).2
        let col : β → Bool := fun y ↦ decide (R u₀ y)
        have hdich := hasSplitTree_coloring_dichotomy col
          (shelahHeight a' (b' + 1) + shelahHeight (a' + 1) b' + 1)
          (shelahHeight (a' + 1) b') (shelahHeight a' (b' + 1) + 1) (by omega) _ W hT
        rcases hdich with hfalse | htrue
        · rcases ih (a' + 1) b' (by omega) _ _ hfalse with ⟨x, y, hx, hy, hR⟩ | ⟨x, y, hx, hy, hR⟩
          · exact Or.inl ⟨x, y, fun i ↦ (Finset.mem_filter.mp (hx i)).1,
              fun i ↦ (Finset.mem_filter.mp (hy i)).1, hR⟩
          · refine Or.inr ⟨Fin.cons u₀ x, Fin.cons y₀ y, ?_, ?_, ?_⟩
            · intro i; exact Fin.cases hu₀U (fun j ↦ (Finset.mem_filter.mp (hx j)).1) i
            · intro i; exact Fin.cases hy₀W (fun j ↦ (Finset.mem_filter.mp (hy j)).1) i
            · intro i j
              refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j)
                (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
              · simp [hu₀nR]
              · have hnf : ¬R u₀ (y j') := by
                  have := (Finset.mem_filter.mp (hy j')).2
                  simpa [col] using this
                simp [hnf]
              · simp [(Finset.mem_filter.mp (hx i')).2]
              · simpa [Fin.succ_lt_succ_iff] using hR i' j'
        · obtain ⟨yS, hySW, _, hTF⟩ := htrue
          have hySW' : yS ∈ W := (Finset.mem_filter.mp hySW).1
          have hu₀yS : R u₀ yS := by
            have := (Finset.mem_filter.mp hySW).2
            simpa [col] using this
          rcases ih a' (b' + 1) (by omega) _ _ hTF with ⟨x, y, hx, hy, hR⟩ | ⟨x, y, hx, hy, hR⟩
          · refine Or.inl ⟨Fin.cons u₀ x, Fin.cons yS y, ?_, ?_, ?_⟩
            · intro i
              exact Fin.cases hu₀U
                (fun j ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hx j)).1).1) i
            · intro i; exact Fin.cases hySW' (fun j ↦ (Finset.mem_filter.mp (hy j)).1) i
            · intro i j
              refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j)
                (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
              · simp [hu₀yS]
              · have htr : R u₀ (y j') := by
                  have := (Finset.mem_filter.mp (hy j')).2
                  simpa [col] using this
                simp [htr]
              · simp [(Finset.mem_filter.mp (hx i')).2]
              · simpa [Fin.succ_le_succ_iff] using hR i' j'
          · exact Or.inr ⟨x, y,
              fun i ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hx i)).1).1,
              fun i ↦ (Finset.mem_filter.mp (hy i)).1, hR⟩

/-- Simple unipartite splitting tree on `U ⊆ V` removing each splitter from both child branches. -/
private def HasSimpleSplitTree {V : Type*} (G : SimpleGraph V) : Finset V → ℕ → Prop
  | U, 0 => U.Nonempty
  | U, h + 1 => by
      classical
      exact ∃ y ∈ U,
        HasSimpleSplitTree G (U.filter fun x ↦ G.Adj x y) h ∧
        HasSimpleSplitTree G ((U.erase y).filter fun x ↦ ¬G.Adj x y) h

private lemma HasSimpleSplitTree.mono {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    ∀ {U₁ U₂ : Finset V}, U₁ ⊆ U₂ → HasSimpleSplitTree G U₁ d → HasSimpleSplitTree G U₂ d := by
  induction d with
  | zero => intro _ _ hU h; exact Finset.Nonempty.mono hU h
  | succ d ih =>
    intro U₁ U₂ hU ⟨y, hy, hT, hF⟩
    classical
    exact ⟨y, hU hy, ih (Finset.filter_subset_filter _ hU) hT,
      ih (Finset.filter_subset_filter _ (Finset.erase_subset_erase y hU)) hF⟩

private lemma HasSimpleSplitTree.to_hasSplitTree {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    ∀ {U : Finset V}, HasSimpleSplitTree G U d → HasSplitTree G.Adj U U d := by
  induction d with
  | zero => intro _ h; exact h
  | succ d ih =>
    intro U ⟨y, hy, hT, hF⟩
    classical
    have hsubT : U.filter (fun x ↦ G.Adj x y) ⊆ U := Finset.filter_subset _ _
    have hsubF : (U.erase y).filter (fun x ↦ ¬G.Adj x y) ⊆ U.filter (fun x ↦ ¬G.Adj x y) :=
      Finset.filter_subset_filter _ (Finset.erase_subset y U)
    exact ⟨y, hy,
      HasSplitTree.mono Finset.Subset.rfl hsubT (ih hT),
      HasSplitTree.mono hsubF (hsubF.trans (Finset.filter_subset _ _)) (ih hF)⟩

private lemma hasChainOfLength_of_order_chain {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (x y : Fin (3 * k) → V) (hR : ∀ i j : Fin (3 * k), G.Adj (x i) (y j) ↔ i ≤ j) :
    HasChainOfLength G k := by
  have hx : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := (hR i i).mpr le_rfl
      have h2 := (hR j i).not.mpr (not_le_of_gt hlt)
      exact False.elim (h2 (hij ▸ h1))
    · rfl
    · have h1 := (hR j j).mpr le_rfl
      have h2 := (hR i j).not.mpr (not_le_of_gt hgt)
      exact False.elim (h2 (hij.symm ▸ h1))
  have hy : Function.Injective y := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := (hR j j).mpr le_rfl
      have h2 := (hR j i).not.mpr (not_le_of_gt hlt)
      exact False.elim (h2 (hij.symm ▸ h1))
    · rfl
    · have h1 := (hR i i).mpr le_rfl
      have h2 := (hR i j).not.mpr (not_le_of_gt hgt)
      exact False.elim (h2 (hij ▸ h1))
  have hxy : ∀ i : Fin (3 * k), x i ≠ y i := fun i h ↦
    G.loopless.irrefl (x i) (h ▸ (hR i i).mpr le_rfl)
  obtain ⟨I, _, hIcard, hIdisj⟩ := exists_disjoint_subsequence x y hx hy hxy Finset.univ
  have hIge : k ≤ I.card := by
    simp only [Finset.card_univ, Fintype.card_fin] at hIcard; omega
  let emb := I.orderEmbOfFin rfl
  let idx : Fin k ↪o Fin (3 * k) :=
    { toFun := fun i ↦ emb ⟨i.1, lt_of_lt_of_le i.2 hIge⟩
      inj' := fun i j h ↦ Fin.ext (by have := congrArg Fin.val (emb.injective h); simpa using this)
      map_rel_iff' := fun {i j} ↦ by
        change emb ⟨i.1, _⟩ ≤ emb ⟨j.1, _⟩ ↔ i ≤ j
        rw [emb.le_iff_le]; rfl }
  refine ⟨idx.toEmbedding.trans ⟨x, hx⟩, idx.toEmbedding.trans ⟨y, hy⟩, ?_, fun i j ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    exact hIdisj (idx i) (I.orderEmbOfFin_mem rfl _) (idx j) (I.orderEmbOfFin_mem rfl _) heq.symm
  · exact (hR (idx i) (idx j)).trans idx.le_iff_le

theorem hasChainOfLength_of_hasSplitTree {V : Type*} {G : SimpleGraph V} {U W : Finset V}
    {k : ℕ} (h : HasSplitTree G.Adj U W (shelahHeight (3 * k) (3 * k + 1))) :
    HasChainOfLength G k := by
  rcases exists_order_chain_of_hasSplitTree G.Adj (3 * k + (3 * k + 1)) (3 * k) (3 * k + 1) rfl
      U W h with ⟨x, y, _, _, hR⟩ | ⟨x, y, _, _, hR⟩
  · exact hasChainOfLength_of_order_chain x y hR
  · let rev (i : Fin (3 * k)) : Fin (3 * k) := ⟨3 * k - 1 - i.1, by have := i.2; omega⟩
    refine hasChainOfLength_of_order_chain
      (fun i ↦ x (rev i).succ) (fun j ↦ y (rev j).castSucc) fun i j ↦ ?_
    rw [hR]
    simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc, rev]
    have := i.2; have := j.2; omega

private lemma hasChainOfLength_of_hasSimpleSplitTree {V : Type*} {G : SimpleGraph V}
    {U : Finset V} {k : ℕ}
    (h : HasSimpleSplitTree G U (shelahHeight (3 * k) (3 * k + 1))) :
    HasChainOfLength G k :=
  hasChainOfLength_of_hasSplitTree h.to_hasSplitTree

/-! ### 5. Unipartite Cochromatic and Bipartite Bounded-Degree Decompositions -/

private lemma exists_greedy_coloring {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) :
    ∀ (S : Finset V), (∀ v ∈ S, (S.filter fun w ↦ G.Adj v w).card < D) →
      ∃ col : V → Fin (D + 1), ∀ u ∈ S, ∀ v ∈ S, col u = col v → ¬G.Adj u v := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert x S hxS ih =>
    intro hdeg
    have hdegS : ∀ v ∈ S, (S.filter fun w ↦ G.Adj v w).card < D := fun v hv ↦
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_insert x S))) (hdeg v (Finset.mem_insert_of_mem hv))
    obtain ⟨col, hcol⟩ := ih hdegS
    let nbrs := (insert x S).filter fun w ↦ G.Adj x w
    let used := nbrs.image col
    have hused_lt : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
      calc used.card ≤ nbrs.card := Finset.card_image_le
        _ < D := hdeg x (Finset.mem_insert_self x S)
        _ < D + 1 := Nat.lt_succ_self D
        _ = (Finset.univ : Finset (Fin (D + 1))).card := by simp
    have hne : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨c₀, hc₀⟩ := hne
    have hc₀_not : c₀ ∉ used := (Finset.mem_sdiff.mp hc₀).2
    refine ⟨Function.update col x c₀, fun u hu v hv heq hadj ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huS <;>
      rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact G.loopless.irrefl _ hadj
    · have hvx : v ≠ u := fun h ↦ hxS (h ▸ hvS)
      simp only [Function.update_self, Function.update_of_ne hvx] at heq
      exact hc₀_not (Finset.mem_image.mpr ⟨v,
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvS, hadj⟩, heq.symm⟩)
    · have hux : u ≠ v := fun h ↦ hxS (h ▸ huS)
      simp only [Function.update_self, Function.update_of_ne hux] at heq
      exact hc₀_not (Finset.mem_image.mpr ⟨u,
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huS, hadj.symm⟩, heq⟩)
    · have hux : u ≠ x := fun h ↦ hxS (h ▸ huS)
      have hvx : v ≠ x := fun h ↦ hxS (h ▸ hvS)
      simp only [Function.update_of_ne hux, Function.update_of_ne hvx] at heq
      exact hcol u huS v hvS heq hadj

/-- Iterated 2-color bipartite Ramsey: given `L` pairwise disjoint sets `W i` of huge uniform size
`bipTower L t`, shrink them simultaneously to subsets `W' i ⊆ W i` of size `t` such that every pair
`(W' i, W' j)` (`i < j`) is pure (complete or anti-complete) in `G`. -/
private def bipStep (m : ℕ) : ℕ := 2 ^ (2 * m) * m + 2 * m

private lemma bipStep_ge_two_mul (m : ℕ) : 2 * m ≤ bipStep m := by
  dsimp [bipStep]; omega

private lemma bipStep_ge_pow_mul (m : ℕ) : 2 ^ (2 * m) * m ≤ bipStep m := by
  dsimp [bipStep]; omega

private lemma bipStep_ge_self (m : ℕ) : m ≤ bipStep m := by
  dsimp [bipStep]; omega

private def iterBipStep : ℕ → ℕ → ℕ
  | 0, m => m
  | n + 1, m => iterBipStep n (bipStep m)

private lemma exists_pairwise_pure_subsets {V : Type*} (G : SimpleGraph V) :
    ∀ (pairs : List (ℕ × ℕ)) (L t : ℕ) (W : Fin L → Finset V),
      (∀ i, iterBipStep pairs.length t ≤ (W i).card) →
      ∃ W' : Fin L → Finset V,
        (∀ i, W' i ⊆ W i) ∧ (∀ i, t ≤ (W' i).card) ∧
        ∀ p ∈ pairs, ∀ (hi : p.1 < L) (hj : p.2 < L), p.1 ≠ p.2 →
          ∃ b : Bool, ∀ x ∈ W' ⟨p.1, hi⟩, ∀ y ∈ W' ⟨p.2, hj⟩, G.Adj x y ↔ b = true
  | [], L, t, W, hW => ⟨W, fun _ ↦ Finset.Subset.rfl, hW, fun _ h ↦ by cases h⟩
  | (p₁, p₂) :: rest, L, t, W, hW => by
    classical
    simp only [List.length_cons, iterBipStep] at hW
    obtain ⟨W₁, hW₁sub, hW₁card, hW₁pure⟩ := exists_pairwise_pure_subsets G rest L (bipStep t) W hW
    by_cases hvalid : ∃ (h1 : p₁ < L) (h2 : p₂ < L), p₁ ≠ p₂
    · obtain ⟨h1, h2, hne⟩ := hvalid
      let i₁ : Fin L := ⟨p₁, h1⟩
      let i₂ : Fin L := ⟨p₂, h2⟩
      have hi12 : i₁ ≠ i₂ := fun h ↦ hne (congrArg Fin.val h)
      obtain ⟨c, A', B', hA'sub, hB'sub, hA'card, hB'card, hmono⟩ :=
        exists_bipartite_ramsey (C := 2) (by decide) t t (W₁ i₁) (W₁ i₂)
          ((bipStep_ge_two_mul t).trans (hW₁card i₂))
          ((bipStep_ge_pow_mul t).trans (hW₁card i₁))
          (fun x y ↦ if G.Adj x y then 1 else 0)
      let W' : Fin L → Finset V := fun k ↦
        if k = i₁ then A' else if k = i₂ then B' else W₁ k
      refine ⟨W', fun k ↦ ?_, fun k ↦ ?_, fun q hq hq1 hq2 hqne ↦ ?_⟩
      · dsimp only [W']
        split_ifs with hk1 hk2
        · subst hk1; exact hA'sub.trans (hW₁sub _)
        · subst hk2; exact hB'sub.trans (hW₁sub _)
        · exact hW₁sub k
      · dsimp only [W']
        split_ifs with hk1 hk2
        · omega
        · omega
        · exact (bipStep_ge_self t).trans (hW₁card k)
      · rcases List.mem_cons.mp hq with rfl | hqrest
        · refine ⟨decide (c = 1), fun x hx y hy ↦ ?_⟩
          have hx' : x ∈ A' := by simpa [W', i₁] using hx
          have hy' : y ∈ B' := by simpa [W', i₁, i₂, hi12.symm] using hy
          have hm := hmono x hx' y hy'
          by_cases hadj : G.Adj x y <;> simp [hadj] at hm ⊢ <;> simp [← hm]
        · obtain ⟨b, hb⟩ := hW₁pure q hqrest hq1 hq2 hqne
          refine ⟨b, fun x hx y hy ↦ hb x ?_ y ?_⟩
          · dsimp only [W'] at hx; split_ifs at hx with h' h''
            · exact h' ▸ hA'sub hx
            · exact h'' ▸ hB'sub hx
            · exact hx
          · dsimp only [W'] at hy; split_ifs at hy with h' h''
            · exact h' ▸ hA'sub hy
            · exact h'' ▸ hB'sub hy
            · exact hy
    · refine ⟨W₁, hW₁sub, fun k ↦ (bipStep_ge_self t).trans (hW₁card k),
        fun q hq hq1 hq2 hqne ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqrest
      · exact False.elim (hvalid ⟨hq1, hq2, hqne⟩)
      · exact hW₁pure q hqrest hq1 hq2 hqne


private lemma false_of_extracted_sparse_stars (c t : ℕ) :
    ∃ (L M : ℕ), ∀ {V : Type*} {G : SimpleGraph V},
      AvoidsBellObstructions G c t →
      ∀ (vs : Fin L → V) (W : Fin L → Finset V) (τ : Bool),
        Function.Injective vs →
        (∀ i j, i ≠ j → ¬G.Adj (vs i) (vs j)) →
        (∀ i, M ≤ (W i).card) →
        (∀ i, IsHomogeneous G (W i) τ) →
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
        (∀ i j, vs i ∉ W j) →
        (∀ i, ∀ w ∈ W i, G.Adj (vs i) w) →
        (∀ i j, i < j → ∀ w ∈ W j, ¬G.Adj (vs i) w) →
        False := by
  let m := max t c
  obtain ⟨L, hL⟩ := exists_ordered_pair_ramsey (C := 4) (by decide) m
  let allPairs : List (ℕ × ℕ) :=
    (List.range L).flatMap fun i ↦ ((List.range L).filter (fun j ↦ i < j)).map fun j ↦ (i, j)
  let M : ℕ := 2 ^ L * iterBipStep allPairs.length t
  refine ⟨L, M, fun {V} {G} hav vs W τ hvs_inj hvs_ind hWcard hWhom hWdisj hvsW hcomp hanti ↦ ?_⟩
  classical
  have hshrink1 : ∀ i : Fin L, ∃ W₁ ⊆ W i, iterBipStep allPairs.length t ≤ W₁.card ∧
      ∀ j : Fin L, ∃ b : Bool, ∀ w ∈ W₁, G.Adj (vs j) w ↔ b = true := fun i ↦
    exists_pure_subset_against_finset G L (iterBipStep allPairs.length t) vs (W i) (hWcard i)
  choose W₁ hW₁sub hW₁card hW₁pure using hshrink1
  obtain ⟨W₂, hW₂sub, hW₂card, hW₂pure⟩ :=
    exists_pairwise_pure_subsets G allPairs L t W₁ hW₁card
  have hW₂subW : ∀ i, W₂ i ⊆ W i := fun i ↦ (hW₂sub i).trans (hW₁sub i)
  have hpair_mem : ∀ i j : Fin L, i < j → (i.1, j.1) ∈ allPairs := fun i j hij ↦ by
    simp only [allPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨i.1, i.2, j.1, ⟨j.2, hij⟩, rfl⟩
  let α : Fin L → Fin L → Bool := fun i j ↦ Classical.choose (hW₁pure i j)
  have hα : ∀ i j : Fin L, ∀ w ∈ W₂ i, G.Adj (vs j) w ↔ α i j = true := fun i j w hw ↦
    Classical.choose_spec (hW₁pure i j) w (hW₂sub i hw)
  let β : Fin L → Fin L → Bool := fun i j ↦
    if hij : i < j then
      Classical.choose (hW₂pure (i.1, j.1) (hpair_mem i j hij) i.2 j.2 (ne_of_lt hij))
    else false
  have hβ : ∀ i j : Fin L, i < j → ∀ x ∈ W₂ i, ∀ y ∈ W₂ j, G.Adj x y ↔ β i j = true := by
    intro i j hij x hx y hy
    simp only [β, hij, ↓reduceDIte]
    exact Classical.choose_spec (hW₂pure (i.1, j.1) (hpair_mem i j hij) i.2 j.2 (ne_of_lt hij))
      x hx y hy
  let col : Fin L → Fin L → Fin 4 := fun i j ↦
    ⟨(if α i j then 2 else 0) + (if β i j then 1 else 0), by
      cases α i j <;> cases β i j <;> decide⟩
  obtain ⟨code, e, he⟩ := hL L le_rfl col
  obtain ⟨α₀, β₀, hcode⟩ : ∃ α₀ β₀ : Bool,
      ∀ i j : Fin m, i < j → α (e i) (e j) = α₀ ∧ β (e i) (e j) = β₀ := by
    refine ⟨decide (2 ≤ code.1), decide (code.1 % 2 = 1), fun i j hij ↦ ?_⟩
    have hv := congrArg Fin.val (he i j hij)
    dsimp only [col] at hv
    cases h1 : α (e i) (e j) <;> cases h2 : β (e i) (e j) <;>
      simp [h1, h2] at hv <;> simp [← hv]
  cases hα₀ : α₀
  · -- `α₀ = false`: `vs (e i)` is complete to `W₂ (e i)` and anti-complete to `W₂ (e j)` (`i ≠ j`)
    have htm : t ≤ m := le_max_left t c
    have hlt_cast : ∀ {a b : Fin t}, a < b → Fin.castLE htm a < Fin.castLE htm b := fun h ↦ h
    have hex_embW : ∀ i : Fin t, ∃ f : Fin t ↪ V, ∀ r, f r ∈ W₂ (e (Fin.castLE htm i)) := by
      intro i
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hW₂card (e (Fin.castLE htm i)))
      let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      exact ⟨⟨fun r ↦ (eS r).1, Subtype.val_injective.comp eS.injective⟩,
        fun r ↦ hSsub (eS r).2⟩
    choose fW hfW using hex_embW
    have hfW_W : ∀ i r, fW i r ∈ W (e (Fin.castLE htm i)) := fun i r ↦ hW₂subW _ (hfW i r)
    have hfW_inj : Function.Injective (fun p : Fin t × Fin t ↦ fW p.1 p.2) := by
      rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
      by_cases hi : i₁ = i₂
      · subst hi; exact Prod.ext rfl ((fW i₁).injective heq)
      · exfalso
        have hdisj := hWdisj (e (Fin.castLE htm i₁)) (e (Fin.castLE htm i₂))
          (e.injective.ne ((Fin.castLE_injective htm).ne hi))
        have hmem2 : fW i₁ r₁ ∈ W (e (Fin.castLE htm i₂)) := by
          dsimp only at heq; rw [heq]; exact hfW_W i₂ r₂
        exact Finset.disjoint_left.mp hdisj (hfW_W i₁ r₁) hmem2
    have hcrossW : ∀ i j : Fin t, i ≠ j → ∀ r s : Fin t,
        G.Adj (fW i r) (fW j s) ↔ β₀ = true := by
      intro i j hij r s
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have he_lt : e (Fin.castLE htm i) < e (Fin.castLE htm j) := e.strictMono (hlt_cast hlt)
        rw [hβ _ _ he_lt _ (hfW i r) _ (hfW j s), (hcode _ _ (hlt_cast hlt)).2]
      · rw [G.adj_comm]
        have he_lt : e (Fin.castLE htm j) < e (Fin.castLE htm i) := e.strictMono (hlt_cast hgt)
        rw [hβ _ _ he_lt _ (hfW j s) _ (hfW i r), (hcode _ _ (hlt_cast hgt)).2]
    cases hτ : τ <;> cases hβ₀ : β₀
    · -- `(τ = false, β₀ = false)`: `bipartiteStarsGraph false false false t`!
      refine (hav.2.2.2 false false false).false
        { toFun := Sum.elim (fun i ↦ vs (e (Fin.castLE htm i))) (fun p ↦ fW p.1 p.2)
          inj' := by
            rintro (i | p) (j | q) h
            · exact congrArg Sum.inl ((Fin.castLE_injective htm) (e.injective (hvs_inj h)))
            · dsimp only [Sum.elim] at h
              exact (hvsW (e (Fin.castLE htm i)) (e (Fin.castLE htm q.1))
                (by rw [h]; exact hfW_W q.1 q.2)).elim
            · dsimp only [Sum.elim] at h
              exact (hvsW (e (Fin.castLE htm j)) (e (Fin.castLE htm p.1))
                (by rw [← h]; exact hfW_W p.1 p.2)).elim
            · exact congrArg Sum.inr (hfW_inj h)
          map_rel_iff' := by
            rintro (i | ⟨i, r⟩) (j | ⟨j, s⟩)
            · by_cases hij : i = j
              · subst hij; simp
              · change G.Adj (vs (e (Fin.castLE htm i))) (vs (e (Fin.castLE htm j))) ↔
                  i ≠ j ∧ false = true
                simp [hvs_ind _ _ (e.injective.ne ((Fin.castLE_injective htm).ne hij))]
            · change G.Adj (vs (e (Fin.castLE htm i))) (fW j s) ↔ i = j
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · simp [ne_of_lt hlt, hanti _ _ (e.strictMono (hlt_cast hlt)) _ (hfW_W j s)]
              · simp [hcomp _ _ (hfW_W i s)]
              · have h1 := hα (e (Fin.castLE htm j)) (e (Fin.castLE htm i)) (fW j s) (hfW j s)
                rw [(hcode _ _ (hlt_cast hgt)).1, hα₀] at h1
                simp [ne_of_gt hgt, h1]
            · rw [G.adj_comm]
              change G.Adj (vs (e (Fin.castLE htm j))) (fW i r) ↔ j = i
              rcases lt_trichotomy j i with hlt | rfl | hgt
              · simp [ne_of_lt hlt, hanti _ _ (e.strictMono (hlt_cast hlt)) _ (hfW_W i r)]
              · simp [hcomp _ _ (hfW_W j r)]
              · have h1 := hα (e (Fin.castLE htm i)) (e (Fin.castLE htm j)) (fW i r) (hfW i r)
                rw [(hcode _ _ (hlt_cast hgt)).1, hα₀] at h1
                simp [ne_of_gt hgt, h1]
            · change G.Adj (fW i r) (fW j s) ↔ (i, r) ≠ (j, s) ∧ false = true
              by_cases hi : i = j
              · subst hi
                by_cases hr : r = s
                · subst hr; simp
                · have hne : fW i r ≠ fW i s := (fW i).injective.ne hr
                  have h1 := hWhom _ _ (hfW_W i r) _ (hfW_W i s) hne
                  simp [hτ, h1]
              · simp [hcrossW i j hi r s, hβ₀] }
    · -- `(τ = false, β₀ = true)`: `(disjointCliquesGraph t)ᶜ`!
      refine hav.2.2.1.false
        { toFun := fun p ↦ fW p.1 p.2
          inj' := hfW_inj
          map_rel_iff' := by
            rintro ⟨i, r⟩ ⟨j, s⟩
            rw [SimpleGraph.compl_adj]
            by_cases hi : i = j
            · subst hi
              by_cases hr : r = s
              · subst hr; simp
              · have hne : fW i r ≠ fW i s := (fW i).injective.ne hr
                have h1 := hWhom _ _ (hfW_W i r) _ (hfW_W i s) hne
                simp [hτ, h1, hr]
            · have hne : (i, r) ≠ (j, s) := fun h ↦ hi (congrArg Prod.fst h)
              simp [disjointCliquesGraph_adj_iff, hi, hne, hcrossW i j hi r s, hβ₀] }
    · -- `(τ = true, β₀ = false)`: `disjointCliquesGraph t`!
      refine hav.2.1.false
        { toFun := fun p ↦ fW p.1 p.2
          inj' := hfW_inj
          map_rel_iff' := by
            rintro ⟨i, r⟩ ⟨j, s⟩
            by_cases hi : i = j
            · subst hi
              by_cases hr : r = s
              · subst hr; simp
              · have hne : fW i r ≠ fW i s := (fW i).injective.ne hr
                have h1 := hWhom _ _ (hfW_W i r) _ (hfW_W i s) hne
                simp [hτ, h1, hr]
            · simp [disjointCliquesGraph_adj_iff, hi, hcrossW i j hi r s, hβ₀] }
    · -- `(τ = true, β₀ = true)`: `bipartiteStarsGraph false true false t`!
      refine (hav.2.2.2 false true false).false
        { toFun := Sum.elim (fun i ↦ vs (e (Fin.castLE htm i))) (fun p ↦ fW p.1 p.2)
          inj' := by
            rintro (i | p) (j | q) h
            · exact congrArg Sum.inl ((Fin.castLE_injective htm) (e.injective (hvs_inj h)))
            · dsimp only [Sum.elim] at h
              exact (hvsW (e (Fin.castLE htm i)) (e (Fin.castLE htm q.1))
                (by rw [h]; exact hfW_W q.1 q.2)).elim
            · dsimp only [Sum.elim] at h
              exact (hvsW (e (Fin.castLE htm j)) (e (Fin.castLE htm p.1))
                (by rw [← h]; exact hfW_W p.1 p.2)).elim
            · exact congrArg Sum.inr (hfW_inj h)
          map_rel_iff' := by
            rintro (i | ⟨i, r⟩) (j | ⟨j, s⟩)
            · by_cases hij : i = j
              · subst hij; simp
              · change G.Adj (vs (e (Fin.castLE htm i))) (vs (e (Fin.castLE htm j))) ↔
                  i ≠ j ∧ false = true
                simp [hvs_ind _ _ (e.injective.ne ((Fin.castLE_injective htm).ne hij))]
            · change G.Adj (vs (e (Fin.castLE htm i))) (fW j s) ↔ i = j
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · simp [ne_of_lt hlt, hanti _ _ (e.strictMono (hlt_cast hlt)) _ (hfW_W j s)]
              · simp [hcomp _ _ (hfW_W i s)]
              · have h1 := hα (e (Fin.castLE htm j)) (e (Fin.castLE htm i)) (fW j s) (hfW j s)
                rw [(hcode _ _ (hlt_cast hgt)).1, hα₀] at h1
                simp [ne_of_gt hgt, h1]
            · rw [G.adj_comm]
              change G.Adj (vs (e (Fin.castLE htm j))) (fW i r) ↔ j = i
              rcases lt_trichotomy j i with hlt | rfl | hgt
              · simp [ne_of_lt hlt, hanti _ _ (e.strictMono (hlt_cast hlt)) _ (hfW_W i r)]
              · simp [hcomp _ _ (hfW_W j r)]
              · have h1 := hα (e (Fin.castLE htm i)) (e (Fin.castLE htm j)) (fW i r) (hfW i r)
                rw [(hcode _ _ (hlt_cast hgt)).1, hα₀] at h1
                simp [ne_of_gt hgt, h1]
            · change G.Adj (fW i r) (fW j s) ↔ (i, r) ≠ (j, s) ∧ true = true
              by_cases hi : i = j
              · subst hi
                by_cases hr : r = s
                · subst hr; simp
                · have hne : fW i r ≠ fW i s := (fW i).injective.ne hr
                  have h1 := hWhom _ _ (hfW_W i r) _ (hfW_W i s) hne
                  simp [hτ, h1, hr]
              · have hne : (i, r) ≠ (j, s) := fun h ↦ hi (congrArg Prod.fst h)
                simp [hcrossW i j hi r s, hβ₀, hne] }
  · -- `α₀ = true`: chain of length `c`!
    by_cases ht0 : t = 0
    · subst ht0
      refine (hav.2.1).false
        { toFun := fun p ↦ p.1.elim0
          inj' := fun p ↦ p.1.elim0
          map_rel_iff' := fun {p} ↦ p.1.elim0 }
    · have hcm : c ≤ m := le_max_right t c
      have hlt_cast : ∀ {a b : Fin c}, a < b → Fin.castLE hcm a < Fin.castLE hcm b := fun h ↦ h
      have hWne : ∀ i : Fin c, (W₂ (e (Fin.castLE hcm i))).Nonempty := fun i ↦
        Finset.card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero ht0) (hW₂card _))
      choose w hw using hWne
      have hw_inj : Function.Injective w := fun i j hij ↦ by
        by_contra hne
        have hdisj := hWdisj (e (Fin.castLE hcm i)) (e (Fin.castLE hcm j))
          (e.injective.ne ((Fin.castLE_injective hcm).ne hne))
        have hmem2 : w i ∈ W (e (Fin.castLE hcm j)) := by rw [hij]; exact hW₂subW _ (hw j)
        exact Finset.disjoint_left.mp hdisj (hW₂subW _ (hw i)) hmem2
      let aEmb : Fin c ↪ V := ⟨w, hw_inj⟩
      let bEmb : Fin c ↪ V :=
        ⟨fun j ↦ vs (e (Fin.castLE hcm j)),
          hvs_inj.comp (e.injective.comp (Fin.castLE_injective hcm))⟩
      refine hav.1 ⟨aEmb, bEmb, ?_, fun i j ↦ ?_⟩
      · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
        dsimp only [aEmb, bEmb, Function.Embedding.coeFn_mk] at heq
        exact hvsW (e (Fin.castLE hcm j)) (e (Fin.castLE hcm i))
          (by rw [heq]; exact hW₂subW _ (hw i))
      · change G.Adj (w i) (vs (e (Fin.castLE hcm j))) ↔ i ≤ j
        rw [G.adj_comm]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have h1 := hα (e (Fin.castLE hcm i)) (e (Fin.castLE hcm j)) (w i) (hw i)
          rw [(hcode _ _ (hlt_cast hlt)).1, hα₀] at h1
          simp [h1, le_of_lt hlt]
        · simp [hcomp _ _ (hW₂subW _ (hw i))]
        · simp [hanti _ _ (e.strictMono (hlt_cast hgt)) _ (hW₂subW _ (hw i)), not_le_of_gt hgt]

/-- Sparse greedy extraction lemma: if every vertex in `S` has its neighborhood covered by `≤ K`
homogeneous sets and `G` avoids the Bell obstructions, then `S` itself is covered by a bounded
number of homogeneous sets (uniformly across all `G`). -/
private lemma exists_hom_cover_of_sparse (c t K : ℕ) :
    ∃ K' : ℕ, 0 < K' ∧ ∀ {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj],
      AvoidsBellObstructions G c t → ∀ S : Finset V,
        (∀ v ∈ S, ∃ (col : V → Fin K) (τ : Fin K → Bool),
          ∀ a : Fin K, IsHomogeneous G ((S.filter fun w ↦ G.Adj v w).filter fun w ↦ col w = a)
            (τ a)) →
        ∃ (col : V → Fin K') (τ : Fin K' → Bool),
          ∀ a : Fin K', IsHomogeneous G (S.filter fun w ↦ col w = a) (τ a) := by
  obtain ⟨L, M, hcontra⟩ := false_of_extracted_sparse_stars c t
  let L₂ := 2 * L
  let D := K * M + 1
  refine ⟨L₂ * (K + 1) + (D + 1), by omega, fun {V} {G} _ hav S hScov ↦ ?_⟩
  classical
  -- Auxiliary greedy loop extracting up to `r` pairs `(v_i, W_i)` from `S`
  have hloop : ∀ (r : ℕ) (S : Finset V),
      (∀ v ∈ S, ∃ (col : V → Fin K) (τ : Fin K → Bool),
        ∀ a : Fin K, IsHomogeneous G ((S.filter fun w ↦ G.Adj v w).filter fun w ↦ col w = a)
          (τ a)) →
      (∃ (vs : Fin r → V) (W : Fin r → Finset V) (τs : Fin r → Bool),
        (∀ i, vs i ∈ S) ∧ (∀ i, W i ⊆ S) ∧ Function.Injective vs ∧
        (∀ i j, i ≠ j → ¬G.Adj (vs i) (vs j)) ∧
        (∀ i, M ≤ (W i).card) ∧ (∀ i, IsHomogeneous G (W i) (τs i)) ∧
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ (∀ i j, vs i ∉ W j) ∧
        (∀ i, ∀ w ∈ W i, G.Adj (vs i) w) ∧
        (∀ i j, i < j → ∀ w ∈ W j, ¬G.Adj (vs i) w)) ∨
      (∃ (col : V → Fin (r * (K + 1) + (D + 1))) (τ : Fin (r * (K + 1) + (D + 1)) → Bool),
        ∀ a, IsHomogeneous G (S.filter fun w ↦ col w = a) (τ a)) := by
    intro r
    induction r with
    | zero =>
      intro _ _
      exact Or.inl ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ r ih =>
      intro S hScov
      by_cases hhigh : ∃ v ∈ S, D ≤ (S.filter fun w ↦ G.Adj v w).card
      · obtain ⟨v₀, hv₀S, hv₀deg⟩ := hhigh
        let N₀ := S.filter fun w ↦ G.Adj v₀ w
        obtain ⟨colN, τN, hNhom⟩ := hScov v₀ hv₀S
        have hex_big : ∃ a₀ : Fin K, M ≤ (N₀.filter fun w ↦ colN w = a₀).card := by
          have hN0_ge : K * M + 1 ≤ N₀.card := hv₀deg
          by_cases hK0 : K = 0
          · exfalso
            have hne : N₀.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨w, _⟩ := hne
            exact (hK0 ▸ colN w).elim0
          · by_contra hall
            push Not at hall
            have hsum : (∑ a : Fin K, (N₀.filter fun w ↦ colN w = a).card) = N₀.card := by
              rw [← Finset.card_eq_sum_card_fiberwise (f := colN) (t := Finset.univ)
                (fun _ _ ↦ Finset.mem_univ _)]
            have hle : (∑ a : Fin K, (N₀.filter fun w ↦ colN w = a).card) ≤
                ∑ _a : Fin K, M := Finset.sum_le_sum fun a _ ↦ le_of_lt (hall a)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
            omega
        obtain ⟨a₀, ha₀⟩ := hex_big
        let W₀ := N₀.filter fun w ↦ colN w = a₀
        let S' := (S.erase v₀).filter fun w ↦ ¬G.Adj v₀ w
        have hS'sub : S' ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        have hS'cov : ∀ v ∈ S', ∃ (col : V → Fin K) (τ : Fin K → Bool),
            ∀ a : Fin K, IsHomogeneous G ((S'.filter fun w ↦ G.Adj v w).filter fun w ↦ col w = a)
              (τ a) := by
          intro v hv
          obtain ⟨col, τ, hhom⟩ := hScov v (hS'sub hv)
          exact ⟨col, τ, fun a x hx y hy hxy ↦
            hhom a x (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ hS'sub) hx)
              y (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ hS'sub) hy) hxy⟩
        rcases ih S' hS'cov with
          ⟨vs, W, τs, hvsS', hWS', hvs_inj, hvs_ind, hWcard, hWhom, hWdisj, hvsW, hcomp, hanti⟩ |
          ⟨col', τ', hhom'⟩
        · refine Or.inl ⟨Fin.cons v₀ vs, Fin.cons W₀ W, Fin.cons (τN a₀) τs,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i; exact Fin.cases hv₀S (fun j ↦ hS'sub (hvsS' j)) i
          · intro i
            exact Fin.cases ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
              (fun j ↦ (hWS' j).trans hS'sub) i
          · intro i j hij
            refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun k hk ↦ ?_) j)
              (fun i' ↦ Fin.cases (fun hk ↦ ?_)
                (fun j' hk ↦ congrArg Fin.succ (hvs_inj hk)) j) i hij
            · exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp (hvsS' k)).1 hk.symm).elim
            · exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp (hvsS' i')).1 hk).elim
          · intro i j hij
            refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun k _ ↦ ?_) j)
              (fun i' ↦ Fin.cases (fun _ ↦ ?_)
                (fun j' h ↦ hvs_ind i' j' (fun e ↦ h (congrArg Fin.succ e))) j) i hij
            · exact (Finset.mem_filter.mp (hvsS' k)).2
            · exact fun hadj ↦ (Finset.mem_filter.mp (hvsS' i')).2 hadj.symm
          · intro i; exact Fin.cases ha₀ hWcard i
          · intro i; exact Fin.cases (hNhom a₀) hWhom i
          · intro i j hij
            refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun k _ ↦ ?_) j)
              (fun i' ↦ Fin.cases (fun _ ↦ ?_)
                (fun j' h ↦ hWdisj i' j' (fun e ↦ h (congrArg Fin.succ e))) j) i hij
            · rw [Finset.disjoint_left]; intro x hx0 hxk
              exact (Finset.mem_filter.mp (hWS' k hxk)).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
            · rw [Finset.disjoint_left]; intro x hxk hx0
              exact (Finset.mem_filter.mp (hWS' i' hxk)).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
          · intro i j
            refine Fin.cases (Fin.cases ?_ (fun k ↦ ?_) j)
              (fun i' ↦ Fin.cases ?_ (fun j' ↦ hvsW i' j') j) i
            · intro h; exact G.loopless.irrefl v₀
                (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
            · intro h; exact Finset.notMem_erase v₀ S (Finset.mem_filter.mp (hWS' k h)).1
            · intro h; exact (Finset.mem_filter.mp (hvsS' i')).2
                (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          · intro i
            refine Fin.cases (fun w hw ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2)
              hcomp i
          · intro i j hij
            refine Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun k _ w hw ↦ ?_) j)
              (fun i' ↦ Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _))
                (fun j' h ↦ hanti i' j' (Fin.succ_lt_succ_iff.mp h)) j) i hij
            exact (Finset.mem_filter.mp (hWS' k hw)).2
        · -- Combine cover of `S'` (`r*(K+1) + (D+1)` colors) with `{v₀}` (1) and `N₀` (`K`)
          let tot := (r + 1) * (K + 1) + (D + 1)
          let prev := r * (K + 1) + (D + 1)
          have htot : prev + K + 1 = tot := by dsimp [tot, prev]; ring
          let col : V → Fin tot := fun w ↦
            if w = v₀ then ⟨prev + K, by omega⟩
            else if G.Adj v₀ w then ⟨prev + (colN w).1, by have := (colN w).2; omega⟩
            else ⟨(col' w).1, by have := (col' w).2; omega⟩
          let τ : Fin tot → Bool := fun a ↦
            if ha : a.1 < prev then τ' ⟨a.1, ha⟩
            else if ha2 : a.1 < prev + K then τN ⟨a.1 - prev, by omega⟩
            else false
          refine Or.inr ⟨col, τ, fun a u hu v hv huv ↦ ?_⟩
          have huS := (Finset.mem_filter.mp hu).1
          have hvS := (Finset.mem_filter.mp hv).1
          have hcu := (Finset.mem_filter.mp hu).2
          have hcv := (Finset.mem_filter.mp hv).2
          by_cases ha1 : a.1 < prev
          · have hτa : τ a = τ' ⟨a.1, ha1⟩ := by simp [τ, ha1]
            have hu' : u ∈ S' ∧ col' u = ⟨a.1, ha1⟩ := by
              dsimp only [col] at hcu
              split_ifs at hcu with h1 h2
              · have hval := congrArg Fin.val hcu; dsimp only at hval; omega
              · have hval := congrArg Fin.val hcu; dsimp only at hval; omega
              · have hval := congrArg Fin.val hcu; dsimp only at hval
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, huS⟩, h2⟩, Fin.ext hval⟩
            have hv' : v ∈ S' ∧ col' v = ⟨a.1, ha1⟩ := by
              dsimp only [col] at hcv
              split_ifs at hcv with h1 h2
              · have hval := congrArg Fin.val hcv; dsimp only at hval; omega
              · have hval := congrArg Fin.val hcv; dsimp only at hval; omega
              · have hval := congrArg Fin.val hcv; dsimp only at hval
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, hvS⟩, h2⟩, Fin.ext hval⟩
            rw [hτa]
            exact hhom' ⟨a.1, ha1⟩ u (Finset.mem_filter.mpr hu') v (Finset.mem_filter.mpr hv') huv
          · by_cases ha2 : a.1 < prev + K
            · have hτa : τ a = τN ⟨a.1 - prev, by omega⟩ := by simp [τ, ha1, ha2]
              have hu' : u ∈ N₀ ∧ colN u = ⟨a.1 - prev, by omega⟩ := by
                dsimp only [col] at hcu
                split_ifs at hcu with h1 h2
                · have hval := congrArg Fin.val hcu; dsimp only at hval; omega
                · have hval := congrArg Fin.val hcu; dsimp only at hval
                  exact ⟨Finset.mem_filter.mpr ⟨huS, h2⟩, Fin.ext (by dsimp only; omega)⟩
                · have hval := congrArg Fin.val hcu; dsimp only at hval
                  have := (col' u).2; omega
              have hv' : v ∈ N₀ ∧ colN v = ⟨a.1 - prev, by omega⟩ := by
                dsimp only [col] at hcv
                split_ifs at hcv with h1 h2
                · have hval := congrArg Fin.val hcv; dsimp only at hval; omega
                · have hval := congrArg Fin.val hcv; dsimp only at hval
                  exact ⟨Finset.mem_filter.mpr ⟨hvS, h2⟩, Fin.ext (by dsimp only; omega)⟩
                · have hval := congrArg Fin.val hcv; dsimp only at hval
                  have := (col' v).2; omega
              rw [hτa]
              exact hNhom ⟨a.1 - prev, by omega⟩ u (Finset.mem_filter.mpr hu')
                v (Finset.mem_filter.mpr hv') huv
            · exfalso
              have hu_eq : u = v₀ := by
                dsimp only [col] at hcu
                split_ifs at hcu with h1 h2
                · exact h1
                · have hval := congrArg Fin.val hcu; dsimp only at hval; have := (colN u).2; omega
                · have hval := congrArg Fin.val hcu; dsimp only at hval; have := (col' u).2; omega
              have hv_eq : v = v₀ := by
                dsimp only [col] at hcv
                split_ifs at hcv with h1 h2
                · exact h1
                · have hval := congrArg Fin.val hcv; dsimp only at hval; have := (colN v).2; omega
                · have hval := congrArg Fin.val hcv; dsimp only at hval; have := (col' v).2; omega
              exact huv (hu_eq.trans hv_eq.symm)
      · -- Every vertex in `S` has degree `< D`: greedy `(D + 1)`-coloring into independent sets
        push Not at hhigh
        obtain ⟨colD, hcolD⟩ := exists_greedy_coloring G D S hhigh
        refine Or.inr ⟨fun w ↦ ⟨(colD w).1, by have := (colD w).2; omega⟩, fun _ ↦ false,
          fun a u hu v hv _ ↦ ?_⟩
        simp only [Bool.false_eq_true, iff_false]
        have heq : colD u = colD v :=
          Fin.ext ((congrArg Fin.val (Finset.mem_filter.mp hu).2).trans
            (congrArg Fin.val (Finset.mem_filter.mp hv).2).symm)
        exact hcolD u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 heq
  rcases hloop L₂ S (by convert hScov) with
    ⟨vs, W, τs, _, _, hvs_inj, hvs_ind, hWcard, hWhom, hWdisj, hvsW, hcomp, hanti⟩ | hres
  · exfalso
    let It := Finset.univ.filter fun i : Fin L₂ ↦ τs i = true
    let If := Finset.univ.filter fun i : Fin L₂ ↦ τs i = false
    have hsum : It.card + If.card = L₂ := by
      rw [← Finset.card_union_of_disjoint]
      · have heq : It ∪ If = Finset.univ := by
          ext i; simp only [It, If, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases τs i <;> simp
        rw [heq, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
    have hex : ∃ (τ₀ : Bool) (J : Finset (Fin L₂)), J.card = L ∧ ∀ i ∈ J, τs i = τ₀ := by
      by_cases h : L ≤ It.card
      · obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h
        exact ⟨true, J, hJcard, fun i hi ↦ (Finset.mem_filter.mp (hJsub hi)).2⟩
      · obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (by omega : L ≤ If.card)
        exact ⟨false, J, hJcard, fun i hi ↦ (Finset.mem_filter.mp (hJsub hi)).2⟩
    obtain ⟨τ₀, J, hJcard, hJτ⟩ := hex
    let eJ := J.orderEmbOfFin hJcard
    exact hcontra hav (fun i ↦ vs (eJ i)) (fun i ↦ W (eJ i)) τ₀
      (hvs_inj.comp eJ.injective) (fun i j hij ↦ hvs_ind _ _ (eJ.injective.ne hij))
      (fun i ↦ hWcard (eJ i))
      (fun i ↦ (hJτ (eJ i) (J.orderEmbOfFin_mem hJcard i)) ▸ hWhom (eJ i))
      (fun i j hij ↦ hWdisj _ _ (eJ.injective.ne hij))
      (fun i j ↦ hvsW _ _) (fun i ↦ hcomp (eJ i))
      (fun i j hij ↦ hanti _ _ (eJ.strictMono hij))
  · exact hres

/-- Unipartite Shelah-Rank Cochromatic Lemma: if `G` avoids Bell obstructions and `U` has no
simple splitting tree of height `r`, then `U` can be partitioned into a bounded number of
homogeneous sets (depending only on `c, t, r`). -/
private lemma exists_hom_cover_of_not_hasSimpleSplitTree :
    ∀ (r c t : ℕ), ∃ K : ℕ, 0 < K ∧ ∀ {V : Type*} (G : SimpleGraph V) (U : Finset V),
      AvoidsBellObstructions G c t → ¬HasSimpleSplitTree G U r →
      ∃ (col : V → Fin K) (τ : Fin K → Bool),
        ∀ a : Fin K, IsHomogeneous G (U.filter fun w ↦ col w = a) (τ a)
  | 0, _, _ => ⟨1, by decide, fun G U _ hnot ↦ ⟨fun _ ↦ 0, fun _ ↦ false, fun _ u hu ↦
      False.elim (hnot ⟨u, (Finset.mem_filter.mp hu).1⟩)⟩⟩
  | 1, _, _ => ⟨1, by decide, fun G U _ hnot ↦ by
      classical
      have htrich : (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∨
          (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬G.Adj u v) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨u₁, hu₁, v₁, hv₁, hne1, hnadj1⟩, ⟨u₂, hu₂, v₂, hv₂, hne2, hadj2⟩⟩ := hboth
        have hall : ∀ y ∈ U, (∀ x ∈ U, ¬G.Adj x y) ∨ (∀ x ∈ U, x ≠ y → G.Adj x y) := by
          intro y hy
          by_contra hsplit
          push Not at hsplit
          obtain ⟨⟨x₁, hx₁, hadj⟩, ⟨x₂, hx₂, hx₂ne, hnadj⟩⟩ := hsplit
          exact hnot ⟨y, hy, ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, hadj⟩⟩,
            ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx₂ne, hx₂⟩, hnadj⟩⟩⟩
        rcases hall u₁ hu₁ with h1 | h1
        · rcases hall u₂ hu₂ with h2 | h2
          · exact h2 v₂ hv₂ hadj2.symm
          · exact h1 u₂ hu₂ (h2 u₁ hu₁ (fun h ↦ h1 v₂ hv₂ (h ▸ hadj2.symm))).symm
        · exact hnadj1 (h1 v₁ hv₁ hne1.symm).symm
      rcases htrich with hcl | hind
      · exact ⟨fun _ ↦ 0, fun _ ↦ true, fun _ u hu v hv huv ↦ by
          simp [hcl u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv]⟩
      · exact ⟨fun _ ↦ 0, fun _ ↦ false, fun _ u hu v hv huv ↦ by
          simp [hind u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv]⟩⟩
  | r + 2, c, t => by
    obtain ⟨K₁, _, hK₁⟩ := exists_hom_cover_of_not_hasSimpleSplitTree (r + 1) c t
    obtain ⟨K₂, _, hK₂⟩ := exists_hom_cover_of_not_hasSimpleSplitTree (r + 1) (c + 1) t
    obtain ⟨K_sp, hKsp_pos, hKsp⟩ := exists_hom_cover_of_sparse c t K₁
    obtain ⟨K_dn, hKdn_pos, hKdn⟩ := exists_hom_cover_of_sparse (c + 1) t K₂
    refine ⟨K_sp + K_dn, by omega, fun {V} G U hav hnot ↦ ?_⟩
    classical
    let U_sp := U.filter fun y ↦ ¬HasSimpleSplitTree G (U.filter fun x ↦ G.Adj x y) (r + 1)
    let U_dn := U \ U_sp
    have hsp_cov : ∀ v ∈ U_sp, ∃ (col : V → Fin K₁) (τ : Fin K₁ → Bool),
        ∀ a : Fin K₁, IsHomogeneous G ((U_sp.filter fun w ↦ G.Adj v w).filter fun w ↦ col w = a)
          (τ a) := by
      intro v hv
      have hv_not : ¬HasSimpleSplitTree G (U.filter fun x ↦ G.Adj x v) (r + 1) :=
        (Finset.mem_filter.mp hv).2
      have hsub : (U_sp.filter fun w ↦ G.Adj v w) ⊆ (U.filter fun x ↦ G.Adj x v) := by
        intro w hw
        have hw' := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw'.1).1, hw'.2.symm⟩
      exact hK₁ G _ hav (fun ht ↦ hv_not (HasSimpleSplitTree.mono hsub ht))
    obtain ⟨col1, τ1, hhom1⟩ := hKsp hav U_sp hsp_cov
    have hdn_cov : ∀ v ∈ U_dn, ∃ (col : V → Fin K₂) (τ : Fin K₂ → Bool),
        ∀ a : Fin K₂, IsHomogeneous Gᶜ ((U_dn.filter fun w ↦ Gᶜ.Adj v w).filter fun w ↦ col w = a)
          (τ a) := by
      intro v hv
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
      have hv_not_sp : HasSimpleSplitTree G (U.filter fun x ↦ G.Adj x v) (r + 1) := by
        by_contra h
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvU, h⟩)
      have hv_not_dn : ¬HasSimpleSplitTree G ((U.erase v).filter fun x ↦ ¬G.Adj x v) (r + 1) :=
        fun hdn ↦ hnot ⟨v, hvU, hv_not_sp, hdn⟩
      -- Transfer `HasSimpleSplitTree Gᶜ` back to `HasSimpleSplitTree G`
      have hcompl_tree : ∀ (h : ℕ) (W : Finset V),
          HasSimpleSplitTree Gᶜ W h → HasSimpleSplitTree G W h := by
        intro h
        induction h with
        | zero => intro W hW; exact hW
        | succ h ih =>
          intro W ⟨y, hy, hT, hF⟩
          have hT' : HasSimpleSplitTree Gᶜ ((W.erase y).filter fun x ↦ ¬G.Adj x y) h := by
            convert hT using 1
            ext x; simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]; tauto
          have hF' : HasSimpleSplitTree Gᶜ (W.filter fun x ↦ G.Adj x y) h := by
            convert hF using 1
            ext x; simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
            constructor
            · rintro ⟨hxW, hadj⟩; exact ⟨⟨hadj.ne, hxW⟩, fun h ↦ h.2 hadj⟩
            · rintro ⟨⟨_, hxW⟩, hnotc⟩; exact ⟨hxW, by tauto⟩
          exact ⟨y, hy, ih _ hF', ih _ hT'⟩
      have hsub : (U_dn.filter fun w ↦ Gᶜ.Adj v w) ⊆ (U.erase v).filter fun x ↦ ¬G.Adj x v := by
        intro w hw
        have hw' := Finset.mem_filter.mp hw
        have hvw : v ≠ w ∧ ¬G.Adj v w := by simpa [SimpleGraph.compl_adj] using hw'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw.1.symm,
          (Finset.mem_sdiff.mp hw'.1).1⟩,
          fun h ↦ hvw.2 h.symm⟩
      exact hK₂ Gᶜ _ (avoidsBellObstructions_compl hav)
        (fun ht ↦ hv_not_dn (HasSimpleSplitTree.mono hsub (hcompl_tree _ _ ht)))
    obtain ⟨col2, τ2, hhom2⟩ := hKdn (avoidsBellObstructions_compl hav) U_dn (fun v hv ↦ by
      obtain ⟨col, τ, hh⟩ := hdn_cov v hv
      exact ⟨col, τ, fun a ↦ by convert hh a⟩)
    let col : V → Fin (K_sp + K_dn) := fun w ↦
      if w ∈ U_sp then ⟨(col1 w).1, by have := (col1 w).2; omega⟩
      else ⟨K_sp + (col2 w).1, by have := (col2 w).2; omega⟩
    let τ : Fin (K_sp + K_dn) → Bool := fun a ↦
      if ha : a.1 < K_sp then τ1 ⟨a.1, ha⟩ else !(τ2 ⟨a.1 - K_sp, by have := a.2; omega⟩)
    refine ⟨col, τ, fun a u hu v hv huv ↦ ?_⟩
    have huU := (Finset.mem_filter.mp hu).1
    have hvU := (Finset.mem_filter.mp hv).1
    have hcu := (Finset.mem_filter.mp hu).2
    have hcv := (Finset.mem_filter.mp hv).2
    by_cases ha : a.1 < K_sp
    · have hτa : τ a = τ1 ⟨a.1, ha⟩ := by simp [τ, ha]
      have hu' : u ∈ U_sp ∧ col1 u = ⟨a.1, ha⟩ := by
        dsimp only [col] at hcu; split_ifs at hcu with h
        · have hval := congrArg Fin.val hcu; dsimp only at hval; exact ⟨h, Fin.ext hval⟩
        · have hval := congrArg Fin.val hcu; dsimp only at hval; omega
      have hv' : v ∈ U_sp ∧ col1 v = ⟨a.1, ha⟩ := by
        dsimp only [col] at hcv; split_ifs at hcv with h
        · have hval := congrArg Fin.val hcv; dsimp only at hval; exact ⟨h, Fin.ext hval⟩
        · have hval := congrArg Fin.val hcv; dsimp only at hval; omega
      rw [hτa]
      exact hhom1 ⟨a.1, ha⟩ u (Finset.mem_filter.mpr hu') v (Finset.mem_filter.mpr hv') huv
    · have hτa : τ a = !(τ2 ⟨a.1 - K_sp, by have := a.2; omega⟩) := by simp [τ, ha]
      have hu' : u ∈ U_dn ∧ col2 u = ⟨a.1 - K_sp, by have := a.2; omega⟩ := by
        dsimp only [col] at hcu; split_ifs at hcu with h
        · have hval := congrArg Fin.val hcu; dsimp only at hval; have := (col1 u).2; omega
        · have hval := congrArg Fin.val hcu; dsimp only at hval
          exact ⟨Finset.mem_sdiff.mpr ⟨huU, h⟩, Fin.ext (by dsimp only; omega)⟩
      have hv' : v ∈ U_dn ∧ col2 v = ⟨a.1 - K_sp, by have := a.2; omega⟩ := by
        dsimp only [col] at hcv; split_ifs at hcv with h
        · have hval := congrArg Fin.val hcv; dsimp only at hval; have := (col1 v).2; omega
        · have hval := congrArg Fin.val hcv; dsimp only at hval
          exact ⟨Finset.mem_sdiff.mpr ⟨hvU, h⟩, Fin.ext (by dsimp only; omega)⟩
      have h2 := hhom2 ⟨a.1 - K_sp, by have := a.2; omega⟩ u (Finset.mem_filter.mpr hu')
        v (Finset.mem_filter.mpr hv') huv
      rw [SimpleGraph.compl_adj] at h2
      rw [hτa]
      cases hτ2 : τ2 ⟨a.1 - K_sp, by have := a.2; omega⟩ <;> simp_all

/-- Bipartite star-extraction contradiction: given two disjoint homogeneous sets `A` (parity `τA`)
and `B` (parity `τB`), extracting `L` centers `ys` in `B` and disjoint `M`-subsets `W i ⊆ A` with
`ys i` complete to `W i` and anti-complete to `W j` (`i < j`) contradicts
`AvoidsBellObstructions`. -/
theorem false_of_extracted_bip_stars (c t : ℕ) :
    ∃ (L M : ℕ), ∀ {V : Type*} {G : SimpleGraph V},
      AvoidsBellObstructions G c t →
      ∀ (A B : Finset V) (τA τB : Bool) (ys : Fin L → V) (W : Fin L → Finset V),
        Disjoint A B → IsHomogeneous G A τA → IsHomogeneous G B τB →
        Function.Injective ys → (∀ i, ys i ∈ B) →
        (∀ i, W i ⊆ A) → (∀ i, M ≤ (W i).card) →
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
        (∀ i, ∀ w ∈ W i, G.Adj (ys i) w) →
        (∀ i j, i < j → ∀ w ∈ W j, ¬G.Adj (ys i) w) →
        False := by
  let m := max t c
  obtain ⟨L, hL⟩ := exists_ordered_pair_ramsey (C := 2) (by decide) m
  let M : ℕ := 2 ^ L * t
  refine ⟨L, M, ?_⟩
  intro V G hav A B τA τB ys W hdisjAB hAhom hBhom hys_inj hysB hWA hWcard
    hWdisj hcomp hanti
  classical
  have hshrink : ∀ i : Fin L, ∃ W' ⊆ W i, t ≤ W'.card ∧
      ∀ j : Fin L, ∃ b : Bool, ∀ w ∈ W', G.Adj (ys j) w ↔ b = true := fun i ↦
    exists_pure_subset_against_finset G L t ys (W i) (hWcard i)
  choose W' hW'sub hW'card hW'pure using hshrink
  let α : Fin L → Fin L → Bool := fun i j ↦ Classical.choose (hW'pure i j)
  have hα : ∀ i j : Fin L, ∀ w ∈ W' i, G.Adj (ys j) w ↔ α i j = true := fun i j w hw ↦
    Classical.choose_spec (hW'pure i j) w hw
  let col : Fin L → Fin L → Fin 2 := fun i j ↦ if α i j then 1 else 0
  obtain ⟨code, e, he⟩ := hL L le_rfl col
  obtain ⟨α₀, hcode⟩ : ∃ α₀ : Bool, ∀ i j : Fin m, i < j → α (e i) (e j) = α₀ := by
    refine ⟨decide (code = 1), fun i j hij ↦ ?_⟩
    have h1 := he i j hij
    dsimp only [col] at h1
    cases hαv : α (e i) (e j) <;> simp [hαv] at h1 <;> simp [← h1]
  cases hα₀ : α₀
  · have htm : t ≤ m := le_max_left t c
    have hlt_cast : ∀ {a b : Fin t}, a < b → Fin.castLE htm a < Fin.castLE htm b := fun h ↦ h
    have hex_f : ∀ i : Fin t, ∃ f : Fin t ↪ V, ∀ r, f r ∈ W' (e (Fin.castLE htm i)) := by
      intro i
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hW'card (e (Fin.castLE htm i)))
      let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      exact ⟨⟨fun r ↦ (eS r).1, Subtype.val_injective.comp eS.injective⟩, fun r ↦ hSsub (eS r).2⟩
    choose fW hfW using hex_f
    have hfW_W : ∀ i r, fW i r ∈ W (e (Fin.castLE htm i)) := fun i r ↦ hW'sub _ (hfW i r)
    have hfW_A : ∀ i r, fW i r ∈ A := fun i r ↦ hWA _ (hfW_W i r)
    have hfW_inj : Function.Injective (fun p : Fin t × Fin t ↦ fW p.1 p.2) := by
      rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
      by_cases hi : i₁ = i₂
      · subst hi; exact Prod.ext rfl ((fW i₁).injective heq)
      · exfalso
        have hdisj := hWdisj (e (Fin.castLE htm i₁)) (e (Fin.castLE htm i₂))
          (e.injective.ne ((Fin.castLE_injective htm).ne hi))
        have hmem2 : fW i₁ r₁ ∈ W (e (Fin.castLE htm i₂)) := by
          dsimp only at heq; rw [heq]; exact hfW_W i₂ r₂
        exact Finset.disjoint_left.mp hdisj (hfW_W i₁ r₁) hmem2
    refine (hav.2.2.2 τB τA false).false
      { toFun := Sum.elim (fun i ↦ ys (e (Fin.castLE htm i))) (fun p ↦ fW p.1 p.2)
        inj' := by
          rintro (i | p) (j | q) h
          · exact congrArg Sum.inl ((Fin.castLE_injective htm) (e.injective (hys_inj h)))
          · dsimp only [Sum.elim] at h
            exact (Finset.disjoint_left.mp hdisjAB (hfW_A q.1 q.2)
              (by rw [← h]; exact hysB _)).elim
          · dsimp only [Sum.elim] at h
            exact (Finset.disjoint_left.mp hdisjAB (hfW_A p.1 p.2)
              (by rw [h]; exact hysB _)).elim
          · exact congrArg Sum.inr (hfW_inj h)
        map_rel_iff' := by
          rintro (i | ⟨i, r⟩) (j | ⟨j, s⟩)
          · by_cases hij : i = j
            · subst hij; simp
            · change G.Adj (ys (e (Fin.castLE htm i))) (ys (e (Fin.castLE htm j))) ↔
                i ≠ j ∧ τB = true
              have hne : ys (e (Fin.castLE htm i)) ≠ ys (e (Fin.castLE htm j)) :=
                hys_inj.ne (e.injective.ne ((Fin.castLE_injective htm).ne hij))
              rw [hBhom _ (hysB _) _ (hysB _) hne]; simp [hij]
          · change G.Adj (ys (e (Fin.castLE htm i))) (fW j s) ↔ i = j
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp [ne_of_lt hlt, hanti _ _ (e.strictMono (hlt_cast hlt)) _ (hfW_W j s)]
            · simp [hcomp _ _ (hfW_W i s)]
            · have h1 := hα (e (Fin.castLE htm j)) (e (Fin.castLE htm i)) (fW j s) (hfW j s)
              rw [hcode _ _ (hlt_cast hgt), hα₀] at h1
              simp [ne_of_gt hgt, h1]
          · rw [G.adj_comm]
            change G.Adj (ys (e (Fin.castLE htm j))) (fW i r) ↔ j = i
            rcases lt_trichotomy j i with hlt | rfl | hgt
            · simp [ne_of_lt hlt, hanti _ _ (e.strictMono (hlt_cast hlt)) _ (hfW_W i r)]
            · simp [hcomp _ _ (hfW_W j r)]
            · have h1 := hα (e (Fin.castLE htm i)) (e (Fin.castLE htm j)) (fW i r) (hfW i r)
              rw [hcode _ _ (hlt_cast hgt), hα₀] at h1
              simp [ne_of_gt hgt, h1]
          · change G.Adj (fW i r) (fW j s) ↔ (i, r) ≠ (j, s) ∧ τA = true
            by_cases heq : (i, r) = (j, s)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp
            · rw [hAhom _ (hfW_A i r) _ (hfW_A j s) (hfW_inj.ne heq)]; simp [heq] }
  · by_cases ht0 : t = 0
    · subst ht0
      refine (hav.2.1).false
        { toFun := fun p ↦ p.1.elim0, inj' := fun p ↦ p.1.elim0,
          map_rel_iff' := fun {p} ↦ p.1.elim0 }
    · have hcm : c ≤ m := le_max_right t c
      have hlt_cast : ∀ {a b : Fin c}, a < b → Fin.castLE hcm a < Fin.castLE hcm b := fun h ↦ h
      have hWne : ∀ i : Fin c, (W' (e (Fin.castLE hcm i))).Nonempty := fun i ↦
        Finset.card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero ht0) (hW'card _))
      choose w hw using hWne
      have hw_inj : Function.Injective w := fun i j hij ↦ by
        by_contra hne
        have hdisj := hWdisj (e (Fin.castLE hcm i)) (e (Fin.castLE hcm j))
          (e.injective.ne ((Fin.castLE_injective hcm).ne hne))
        have hmem2 : w i ∈ W (e (Fin.castLE hcm j)) := by rw [hij]; exact hW'sub _ (hw j)
        exact Finset.disjoint_left.mp hdisj (hW'sub _ (hw i)) hmem2
      let bEmb : Fin c ↪ V :=
        ⟨fun j ↦ ys (e (Fin.castLE hcm j)),
          fun _ _ h ↦ Fin.castLE_injective hcm (e.injective (hys_inj h))⟩
      refine hav.1 ⟨⟨w, hw_inj⟩, bEmb, ?_, fun i j ↦ ?_⟩
      · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
        dsimp only [bEmb, Function.Embedding.coeFn_mk] at heq
        exact Finset.disjoint_left.mp hdisjAB (hWA _ (hW'sub _ (hw i)))
          (by rw [← heq]; exact hysB _)
      · change G.Adj (w i) (ys (e (Fin.castLE hcm j))) ↔ i ≤ j
        rw [G.adj_comm]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have h1 := hα (e (Fin.castLE hcm i)) (e (Fin.castLE hcm j)) (w i) (hw i)
          rw [hcode _ _ (hlt_cast hlt), hα₀] at h1
          simp [h1, le_of_lt hlt]
        · simp [hcomp _ _ (hW'sub _ (hw i))]
        · simp [hanti _ _ (e.strictMono (hlt_cast hgt)) _ (hW'sub _ (hw i)), not_le_of_gt hgt]


/-- Unipartite cochromatic decomposition: for every `c, t : ℕ`, there exists `K ≥ 1` such that
every finite simple graph `G` satisfying `AvoidsBellObstructions G c t` can be partitioned into
at most `K` homogeneous sets (cliques or independent sets). -/
theorem exists_hom_cover_of_avoiding_bell_obstructions (c t : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      AvoidsBellObstructions G c t →
      ∃ (col : V → Fin K) (τ : Fin K → Bool),
        ∀ a : Fin K, IsHomogeneous G (Finset.univ.filter fun w ↦ col w = a) (τ a) := by
  obtain ⟨K, hKpos, hK⟩ :=
    exists_hom_cover_of_not_hasSimpleSplitTree (shelahHeight (3 * c) (3 * c + 1)) c t
  exact ⟨K, hKpos, fun G hav ↦ by
    classical
    obtain ⟨col, τ, hhom⟩ := hK G Finset.univ hav fun hst ↦
      hav.1 (hasChainOfLength_of_hasSimpleSplitTree hst)
    exact ⟨col, τ, fun a ↦ by convert hhom a⟩⟩

end PaperLib.SimpleGraph
