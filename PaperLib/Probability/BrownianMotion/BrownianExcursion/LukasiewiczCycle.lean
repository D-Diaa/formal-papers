module

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import PaperLib.Probability.BrownianExcursion.Defs
public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.BinaryTrajectory

import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Preorder Łukasiewicz Walks, Inorder Depth Pairs, and the Cycle Lemma Bijection

This module develops the combinatorial bridge between Catalan planar binary trees
`BinaryTree.treesOfNumNodesEq n`, preorder Łukasiewicz Dyck words, and nearest-neighbor bridges
of length `2 * n + 1` ending at `-1` under standard Lean axioms:

1. **Preorder Łukasiewicz words, inorder depth pairs, and height/mirror decomposition**:
   every `t : BinaryTree Unit` with `n` internal nodes encodes a `±1` step word
   `lukasiewiczWord t ht` of length `2 * n + 1` staying nonnegative through step `2 * n` and
   terminating at `-1`. For every inorder vertex index `k < 2 * n + 1` with left-branch depth
   `dL` and right-branch depth `dR`, `t.inorderHeights.getD k 0 = dL + dR`, while the shifted
   preorder index `p_k = k + dL + (if isInt then 1 else 0) ≤ 2 * n` satisfies
   `TauCeti.Probability.binaryWalkPos 0 (lukasiewiczWord t ht) p_k = dL`. Moreover,
   `maxInorderHeight t ≤ t.numNodes`, `maxInorderHeight t` determines
   `‖t.normalizedInorderExcursion‖`, and mirror symmetry (`BinaryTree.mirror`) gives
   `maxInorderHeight t ≤ maxLeftDepth t + maxLeftDepth t.mirror`.
2. **Raney–Kemperman–Vervaat cycle lemma bijection**:
   cyclic rotation gives an explicit bijection
   `{w // w ∈ lukasiewiczWords n} × Fin (2 * n + 1) ≃ {ε // ε ∈ bridgeWords n}` with inverse
   rotating to the leftmost minimum of the bridge. Consequently
   `(lukasiewiczWords n).card = catalan n`, and `lukasiewiczWord` yields a bijection
   `{t // t ∈ BinaryTree.treesOfNumNodesEq n} ≃ {w // w ∈ lukasiewiczWords n}`.

Downstream sub-Gaussian height tails, uniform supremum-norm moment bounds, and left–right depth
balance are established in
`PaperLib.Probability.BrownianMotion.BrownianExcursion.CatalanTailBounds`.

## Main definitions

* `PaperLib.BrownianExcursion.lukasiewiczSteps`, `PaperLib.BrownianExcursion.listWalkSum`,
  `PaperLib.BrownianExcursion.lukasiewiczWord`, `PaperLib.BrownianExcursion.inorderDepthPairs`,
  `PaperLib.BrownianExcursion.maxInorderHeight`, `PaperLib.BrownianExcursion.maxLeftDepth`,
  `PaperLib.BrownianExcursion.maxDepthImbalance`.
* `PaperLib.BrownianExcursion.bridgeWords`, `PaperLib.BrownianExcursion.lukasiewiczWords`,
  `PaperLib.BrownianExcursion.cyclicShiftWord`, `PaperLib.BrownianExcursion.leftmostMinIndex`,
  `PaperLib.BrownianExcursion.lukasiewiczCycleEquiv`,
  `PaperLib.BrownianExcursion.treeLukasiewiczEquiv`.

## Main results

* `PaperLib.BrownianExcursion.lukasiewiczSteps_injective`,
  `PaperLib.BrownianExcursion.listWalkSum_lukasiewiczSteps_total`,
  `PaperLib.BrownianExcursion.listWalkSum_lukasiewiczSteps_nonneg`,
  `PaperLib.BrownianExcursion.inorderDepthPairs_mirror`,
  `PaperLib.BrownianExcursion.inorderDepthPairs_spec`,
  `PaperLib.BrownianExcursion.maxInorderHeight_le_numNodes`,
  `PaperLib.BrownianExcursion.norm_normalizedInorderExcursion_eq_maxHeight`,
  `PaperLib.BrownianExcursion.maxInorderHeight_le_add_mirror`,
  `PaperLib.BrownianExcursion.exists_binaryWalkPos_ge_maxLeftDepth`,
  `PaperLib.BrownianExcursion.exists_mem_inorderDepthPairs_eq_maxDepthImbalance`.
* `PaperLib.BrownianExcursion.card_bridgeWords`,
  `PaperLib.BrownianExcursion.card_lukasiewiczWords`.

## References

* J.-F. Marckert and A. Mokkadem, *The depth first processes of Galton–Watson trees converge to
  the same Brownian excursion*, Ann. Probab. 31 (2003), 1655–1678, DOI:10.1214/aop/1055425793.
* L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23 (1991),
  557–585, DOI:10.1017/s0001867800023739.
* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143–149, DOI:10.1214/aop/1176995155.

## Tags

Catalan tree, Łukasiewicz walk, inorder depth pair, cycle lemma, Vervaat transform
-/

public section

noncomputable section

open BinaryTree Finset
open scoped BinaryTree

/-! ### 1. Preorder Łukasiewicz Walks and Inorder Depth Pairs -/

namespace PaperLib.BrownianExcursion

/-- Preorder Łukasiewicz step list of a binary tree `t : BinaryTree Unit`:
`[false]` (`-1`) on `.nil`, and `true :: (lukasiewiczSteps l ++ lukasiewiczSteps r)` (`+1`) on
`.node () l r`. -/
def lukasiewiczSteps : BinaryTree Unit → List Bool
  | .nil => [false]
  | .node _ l r => true :: (lukasiewiczSteps l ++ lukasiewiczSteps r)

@[simp, grind =]
theorem lukasiewiczSteps_nil : lukasiewiczSteps (.nil : BinaryTree Unit) = [false] := by rfl

@[simp, grind =]
theorem lukasiewiczSteps_node (l r : BinaryTree Unit) :
    lukasiewiczSteps (l △ r) = true :: (lukasiewiczSteps l ++ lukasiewiczSteps r) := by rfl

/-- Exact length of `lukasiewiczSteps t`: `2 * t.numNodes + 1`. -/
@[simp, grind =]
theorem length_lukasiewiczSteps (t : BinaryTree Unit) :
    (lukasiewiczSteps t).length = 2 * t.numNodes + 1 := by
  induction t with
  | nil => simp [lukasiewiczSteps_nil]
  | node u l r ihl ihr =>
    cases u
    simp only [lukasiewiczSteps_node, List.length_cons, List.length_append, numNodes, ihl, ihr]
    omega

/-- Prefix-free injectivity of `lukasiewiczSteps`. -/
theorem lukasiewiczSteps_append_inj :
    ∀ {t₁ t₂ : BinaryTree Unit} {xs ys : List Bool},
      lukasiewiczSteps t₁ ++ xs = lukasiewiczSteps t₂ ++ ys → t₁ = t₂ ∧ xs = ys
  | .nil, .nil, xs, ys, h => by
    simp only [lukasiewiczSteps_nil, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at h
    exact ⟨rfl, h⟩
  | .nil, .node () _ _, _, _, h => by
    simp [lukasiewiczSteps_nil, lukasiewiczSteps_node] at h
  | .node () _ _, .nil, _, _, h => by
    simp [lukasiewiczSteps_nil, lukasiewiczSteps_node] at h
  | .node () l₁ r₁, .node () l₂ r₂, xs, ys, h => by
    simp only [lukasiewiczSteps_node, List.cons_append, List.cons.injEq, true_and,
      List.append_assoc] at h
    obtain ⟨hl, hrest⟩ := lukasiewiczSteps_append_inj h
    obtain ⟨hr, htail⟩ := lukasiewiczSteps_append_inj hrest
    exact ⟨by rw [hl, hr], htail⟩

/-- Injectivity of `lukasiewiczSteps`. -/
theorem lukasiewiczSteps_injective : Function.Injective lukasiewiczSteps := fun _ _ h ↦
  (lukasiewiczSteps_append_inj (xs := []) (ys := []) (by simpa using h)).left

/-- Prefix sum of `TauCeti.Probability.binaryStep` over the first `k` entries of a boolean
list `xs`. -/
def listWalkSum (xs : List Bool) (k : ℕ) : ℤ :=
  ((xs.take k).map TauCeti.Probability.binaryStep).sum

/-- Definitional expansion of `listWalkSum`. -/
theorem listWalkSum_def (xs : List Bool) (k : ℕ) :
    listWalkSum xs k = ((xs.take k).map TauCeti.Probability.binaryStep).sum := by rfl

@[simp, grind =]
theorem listWalkSum_zero (xs : List Bool) : listWalkSum xs 0 = 0 := by
  simp [listWalkSum]

@[simp]
theorem listWalkSum_nil (k : ℕ) : listWalkSum [] k = 0 := by
  simp [listWalkSum]

theorem listWalkSum_cons_succ (b : Bool) (xs : List Bool) (k : ℕ) :
    listWalkSum (b :: xs) (k + 1) = TauCeti.Probability.binaryStep b + listWalkSum xs k := by
  simp [listWalkSum]

theorem listWalkSum_append_of_le (xs ys : List Bool) {k : ℕ} (hk : k ≤ xs.length) :
    listWalkSum (xs ++ ys) k = listWalkSum xs k := by
  simp [listWalkSum, List.take_append_of_le_length hk]

theorem listWalkSum_append_of_ge (xs ys : List Bool) {k : ℕ} (hk : xs.length ≤ k) :
    listWalkSum (xs ++ ys) k = listWalkSum xs xs.length + listWalkSum ys (k - xs.length) := by
  simp [listWalkSum, List.take_append, List.take_of_length_le hk]

/-- Total Łukasiewicz step sum of any binary tree is `-1`. -/
@[grind =]
theorem listWalkSum_lukasiewiczSteps_total (t : BinaryTree Unit) :
    listWalkSum (lukasiewiczSteps t) (lukasiewiczSteps t).length = -1 := by
  induction t with
  | nil => simp [lukasiewiczSteps_nil, listWalkSum]
  | node u l r ihl ihr =>
    cases u
    rw [lukasiewiczSteps_node, List.length_cons, listWalkSum_cons_succ,
      TauCeti.Probability.binaryStep_true, List.length_append,
      listWalkSum_append_of_ge _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ihl, ihr]
    omega

/-- Nonnegativity of all proper prefixes `k < (lukasiewiczSteps t).length` of
`lukasiewiczSteps t`. -/
theorem listWalkSum_lukasiewiczSteps_nonneg (t : BinaryTree Unit) :
    ∀ {k : ℕ}, k < (lukasiewiczSteps t).length → 0 ≤ listWalkSum (lukasiewiczSteps t) k := by
  induction t with
  | nil =>
    intro k hk
    simp only [lukasiewiczSteps_nil, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | node u l r ihl ihr =>
    cases u
    intro k hk
    rcases k with _ | k
    · simp
    · rw [lukasiewiczSteps_node, listWalkSum_cons_succ, TauCeti.Probability.binaryStep_true]
      simp only [lukasiewiczSteps_node, List.length_cons, List.length_append] at hk
      by_cases hkl : k < (lukasiewiczSteps l).length
      · rw [listWalkSum_append_of_le _ _ hkl.le]
        have := ihl hkl
        omega
      · have hge : (lukasiewiczSteps l).length ≤ k := Nat.le_of_not_lt hkl
        rw [listWalkSum_append_of_ge _ _ hge, listWalkSum_lukasiewiczSteps_total]
        have := ihr (k := k - (lukasiewiczSteps l).length) (by omega)
        omega

/-- Preorder Łukasiewicz step word `Fin (2 * n + 1) → Bool` of a tree `t` with `t.numNodes = n`. -/
def lukasiewiczWord {n : ℕ} (t : BinaryTree Unit) (ht : t.numNodes = n) :
    Fin (2 * n + 1) → Bool :=
  fun i ↦ (lukasiewiczSteps t).get ⟨i.val, by rw [length_lukasiewiczSteps, ht]; exact i.isLt⟩

theorem binaryWalkPos_lukasiewiczWord {n : ℕ} (t : BinaryTree Unit) (ht : t.numNodes = n)
    (k : ℕ) :
    TauCeti.Probability.binaryWalkPos 0 (lukasiewiczWord t ht) k =
      listWalkSum (lukasiewiczSteps t) k := by
  have hlen : (lukasiewiczSteps t).length = 2 * n + 1 := by rw [length_lukasiewiczSteps, ht]
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < 2 * n + 1
    · rw [TauCeti.Probability.binaryWalkPos_succ_of_lt 0 (lukasiewiczWord t ht) hk, ih]
      have htake : (lukasiewiczSteps t).take (k + 1) =
          (lukasiewiczSteps t).take k ++ [(lukasiewiczSteps t).get ⟨k, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp
      simp only [listWalkSum, htake, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, lukasiewiczWord]
    · have hge : 2 * n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [TauCeti.Probability.binaryWalkPos_of_ge 0 (lukasiewiczWord t ht) (by omega)]
      rw [TauCeti.Probability.binaryWalkPos_of_ge 0 (lukasiewiczWord t ht) hge] at ih
      have ht1 : (lukasiewiczSteps t).take (k + 1) = lukasiewiczSteps t :=
        List.take_of_length_le (by omega)
      have ht2 : (lukasiewiczSteps t).take k = lukasiewiczSteps t :=
        List.take_of_length_le (by omega)
      simp only [listWalkSum] at ih ⊢
      rw [ht1, ← ht2]
      exact ih

/-- Inorder list of `(dL, dR, isInternal)` triples for every vertex (leaves and internal nodes) of
`t : BinaryTree Unit`. -/
def inorderDepthPairs : BinaryTree Unit → List (ℕ × ℕ × Bool)
  | .nil => [(0, 0, false)]
  | .node _ l r =>
      ((inorderDepthPairs l).map fun p ↦ (p.fst + 1, p.snd.fst, p.snd.snd)) ++
        [(0, 0, true)] ++
        ((inorderDepthPairs r).map fun p ↦ (p.fst, p.snd.fst + 1, p.snd.snd))

@[simp, grind =]
theorem inorderDepthPairs_nil :
    inorderDepthPairs (.nil : BinaryTree Unit) = [(0, 0, false)] := by rfl

@[simp, grind =]
theorem inorderDepthPairs_node (l r : BinaryTree Unit) :
    inorderDepthPairs (l △ r) =
      ((inorderDepthPairs l).map fun p ↦ (p.fst + 1, p.snd.fst, p.snd.snd)) ++
        [(0, 0, true)] ++
        ((inorderDepthPairs r).map fun p ↦ (p.fst, p.snd.fst + 1, p.snd.snd)) := by rfl

@[simp, grind =]
theorem length_inorderDepthPairs (t : BinaryTree Unit) :
    (inorderDepthPairs t).length = 2 * t.numNodes + 1 := by
  induction t with
  | nil => simp [inorderDepthPairs_nil]
  | node u l r ihl ihr =>
    cases u
    simp only [inorderDepthPairs_node, List.length_append, List.length_map, List.length_singleton,
      numNodes, ihl, ihr]
    omega

/-- Mapping `(dL, dR, _) ↦ dL + dR` over `inorderDepthPairs t` recovers `t.inorderHeights`. -/
theorem map_sum_inorderDepthPairs (t : BinaryTree Unit) :
    (inorderDepthPairs t).map (fun p ↦ p.fst + p.snd.fst) = t.inorderHeights := by
  induction t with
  | nil => simp [inorderDepthPairs_nil, inorderHeights_nil]
  | node u l r ihl ihr =>
    cases u
    simp only [inorderDepthPairs_node, inorderHeights_node, List.map_append, List.map_map,
      List.map_cons, List.map_nil]
    congr 1
    · congr 1
      · rw [← ihl, List.map_map]
        refine List.map_congr_left fun p _ ↦ ?_
        dsimp only [Function.comp_apply]
        omega
    · rw [← ihr, List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      dsimp only [Function.comp_apply]
      omega

/-- Exact mirror symmetry of `inorderDepthPairs`: reversing `inorderDepthPairs t` and swapping
`dL ↔ dR` yields `inorderDepthPairs t.mirror`. -/
theorem inorderDepthPairs_mirror (t : BinaryTree Unit) :
    inorderDepthPairs t.mirror =
      (inorderDepthPairs t).reverse.map (fun p ↦ (p.snd.fst, p.fst, p.snd.snd)) := by
  induction t with
  | nil => simp [mirror_nil, inorderDepthPairs_nil]
  | node u l r ihl ihr =>
    cases u
    simp only [mirror_node, inorderDepthPairs_node, List.append_assoc, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.map_reverse, ihl, ihr, List.map_map]
    rfl

private lemma list_getD_of_lt {α : Type*} (xs : List α) (k : ℕ) (d : α) (hk : k < xs.length) :
    xs.getD k d = xs[k] := by
  simp [List.getD, hk]

private lemma list_getD_of_ge {α : Type*} (xs : List α) (k : ℕ) (d : α) (hk : xs.length ≤ k) :
    xs.getD k d = d := by
  simp [List.getD, Nat.not_lt.mpr hk]

/-- **Exact inorder-to-preorder Łukasiewicz shift identity**: for every `k < 2 * t.numNodes + 1`,
letting `(dL, dR, isInt) = (inorderDepthPairs t).getD k (0, 0, false)`, we have:
1. `t.inorderHeights.getD k 0 = dL + dR`,
2. the shifted index `p = k + dL + (if isInt then 1 else 0)` satisfies `p ≤ 2 * t.numNodes`, and
3. `listWalkSum (lukasiewiczSteps t) p = (dL : ℤ)`. -/
theorem inorderDepthPairs_spec (t : BinaryTree Unit) :
    ∀ {k : ℕ}, k < 2 * t.numNodes + 1 →
      let p := (inorderDepthPairs t).getD k (0, 0, false)
      t.inorderHeights.getD k 0 = p.fst + p.snd.fst ∧
        k + p.fst + (if p.snd.snd then 1 else 0) ≤ 2 * t.numNodes ∧
        listWalkSum (lukasiewiczSteps t)
          (k + p.fst + (if p.snd.snd then 1 else 0)) = (p.fst : ℤ) := by
  induction t with
  | nil =>
    intro k hk
    simp only [numNodes, mul_zero, zero_add] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [inorderDepthPairs_nil, inorderHeights_nil]
  | node u l r ihl ihr =>
    cases u
    intro k hk
    have hl_len : (inorderDepthPairs l).length = 2 * l.numNodes + 1 := length_inorderDepthPairs l
    have hr_len : (inorderDepthPairs r).length = 2 * r.numNodes + 1 := length_inorderDepthPairs r
    have hsum_h :
        (l △ r).inorderHeights.getD k 0 =
          ((inorderDepthPairs (l △ r)).getD k (0, 0, false)).fst +
            ((inorderDepthPairs (l △ r)).getD k (0, 0, false)).snd.fst := by
      have hm := map_sum_inorderDepthPairs (l △ r)
      have hk' : k < (inorderDepthPairs (l △ r)).length := by
        rw [length_inorderDepthPairs]; exact hk
      have hk_map : k < ((inorderDepthPairs (l △ r)).map fun p ↦ p.fst + p.snd.fst).length := by
        rw [List.length_map]; exact hk'
      rw [← hm, list_getD_of_lt _ _ _ hk_map, list_getD_of_lt _ _ _ hk', List.getElem_map]
    refine ⟨hsum_h, ?_⟩
    by_cases h1 : k < 2 * l.numNodes + 1
    · -- Left subtree case
      have hget : (inorderDepthPairs (l △ r)).getD k (0, 0, false) =
          let q := (inorderDepthPairs l).getD k (0, 0, false)
          (q.fst + 1, q.snd.fst, q.snd.snd) := by
        rw [inorderDepthPairs_node, List.append_assoc,
          list_getD_of_lt _ _ _ (by simp [hl_len, hr_len]; omega),
          List.getElem_append_left (by simp [hl_len]; omega),
          List.getElem_map, list_getD_of_lt _ _ _ (by omega)]
      obtain ⟨_, hpk_le, hwalk⟩ := ihl h1
      set q := (inorderDepthPairs l).getD k (0, 0, false)
      rw [hget]
      dsimp only
      have hidx : k + (q.fst + 1) + (if q.snd.snd then 1 else 0) =
          (k + q.fst + (if q.snd.snd then 1 else 0)) + 1 := by omega
      refine ⟨by simp only [numNodes]; omega, ?_⟩
      rw [hidx, lukasiewiczSteps_node, listWalkSum_cons_succ,
        TauCeti.Probability.binaryStep_true,
        listWalkSum_append_of_le _ _ (by rw [length_lukasiewiczSteps]; omega), hwalk]
      push_cast; ring
    · by_cases h2 : k = 2 * l.numNodes + 1
      · -- Root node case
        subst h2
        have hget : (inorderDepthPairs (l △ r)).getD (2 * l.numNodes + 1) (0, 0, false) =
            (0, 0, true) := by
          rw [inorderDepthPairs_node, List.append_assoc,
            list_getD_of_lt _ _ _ (by simp [hl_len, hr_len]),
            List.getElem_append_right (by simp [hl_len])]
          simp [hl_len]
        rw [hget]
        simp only [ite_true, Nat.cast_zero]
        refine ⟨by simp only [numNodes]; omega, ?_⟩
        have hidx : 2 * l.numNodes + 1 + 0 + 1 = (2 * l.numNodes + 1) + 1 := by omega
        rw [hidx, lukasiewiczSteps_node, listWalkSum_cons_succ,
          TauCeti.Probability.binaryStep_true,
          listWalkSum_append_of_ge _ _ (by rw [length_lukasiewiczSteps]),
          listWalkSum_lukasiewiczSteps_total]
        simp [length_lukasiewiczSteps]
      · -- Right subtree case
        have hk_gt : 2 * l.numNodes + 1 < k := by omega
        set j := k - (2 * l.numNodes + 2)
        have hj_lt : j < 2 * r.numNodes + 1 := by simp only [numNodes] at hk; omega
        have hget : (inorderDepthPairs (l △ r)).getD k (0, 0, false) =
            let q := (inorderDepthPairs r).getD j (0, 0, false)
            (q.fst, q.snd.fst + 1, q.snd.snd) := by
          rw [inorderDepthPairs_node,
            list_getD_of_lt _ _ _ (by simp [hl_len, hr_len]; omega),
            List.getElem_append_right (by simp [hl_len]; omega),
            List.getElem_map, list_getD_of_lt _ _ _ (by omega)]
          simp only [List.length_append, List.length_map, List.length_singleton, hl_len]
          have hsub' : k - (2 * l.numNodes + 1 + 1) = j := by omega
          simp only [hsub']
        obtain ⟨_, hpj_le, hwalk⟩ := ihr hj_lt
        set q := (inorderDepthPairs r).getD j (0, 0, false)
        rw [hget]
        dsimp only
        refine ⟨by simp only [numNodes]; omega, ?_⟩
        have hidx : k + q.fst + (if q.snd.snd then 1 else 0) =
            ((2 * l.numNodes + 1) + (j + q.fst + (if q.snd.snd then 1 else 0))) + 1 := by omega
        rw [hidx, lukasiewiczSteps_node, listWalkSum_cons_succ,
          TauCeti.Probability.binaryStep_true,
          listWalkSum_append_of_ge _ _ (by rw [length_lukasiewiczSteps]; omega),
          listWalkSum_lukasiewiczSteps_total]
        rw [length_lukasiewiczSteps, Nat.add_sub_cancel_left, hwalk]
        omega

/-- Maximum inorder height `H(t) = max_{k < 2 * t.numNodes + 1} t.inorderHeights[k]` of a binary
tree `t`. -/
def maxInorderHeight (t : BinaryTree Unit) : ℕ :=
  t.inorderHeights.foldl max 0

/-- Definitional expansion of `maxInorderHeight`. -/
theorem maxInorderHeight_def (t : BinaryTree Unit) :
    maxInorderHeight t = t.inorderHeights.foldl max 0 := by rfl

/-- Maximum left-branch depth `max_v dL(v)` over all vertices of `t`. -/
def maxLeftDepth (t : BinaryTree Unit) : ℕ :=
  ((inorderDepthPairs t).map Prod.fst).foldl max 0

/-- Definitional expansion of `maxLeftDepth`. -/
theorem maxLeftDepth_def (t : BinaryTree Unit) :
    maxLeftDepth t = ((inorderDepthPairs t).map Prod.fst).foldl max 0 := by rfl

/-- Maximum left–right depth imbalance `max_v |dL(v) - dR(v)|` over all vertices of `t`. -/
def maxDepthImbalance (t : BinaryTree Unit) : ℕ :=
  ((inorderDepthPairs t).map fun p ↦ Int.natAbs ((p.fst : ℤ) - (p.snd.fst : ℤ))).foldl max 0

/-- Definitional expansion of `maxDepthImbalance`. -/
theorem maxDepthImbalance_def (t : BinaryTree Unit) :
    maxDepthImbalance t =
      ((inorderDepthPairs t).map fun p ↦
        Int.natAbs ((p.fst : ℤ) - (p.snd.fst : ℤ))).foldl max 0 := by rfl

private lemma foldl_max_le_iff (xs : List ℕ) (a m : ℕ) :
    xs.foldl max a ≤ m ↔ a ≤ m ∧ ∀ x ∈ xs, x ≤ m := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma le_foldl_max_of_mem {xs : List ℕ} {a x : ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldl max a :=
  ((foldl_max_le_iff xs a (xs.foldl max a)).mp le_rfl).right x hx

private lemma exists_mem_eq_foldl_max (xs : List ℕ) (a : ℕ) :
    xs.foldl max a = a ∨ ∃ h ∈ xs, h = xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max a x) with heq | ⟨h, hh, hEq⟩
    · rcases max_choice a x with hm | hm
      · exact Or.inl (heq.trans hm)
      · exact Or.inr ⟨x, List.mem_cons_self, (heq.trans hm).symm⟩
    · exact Or.inr ⟨h, List.mem_cons_of_mem _ hh, hEq⟩

private lemma getD_le_maxInorderHeight (t : BinaryTree Unit) (k : ℕ) :
    t.inorderHeights.getD k 0 ≤ maxInorderHeight t := by
  by_cases hk : k < t.inorderHeights.length
  · rw [list_getD_of_lt _ _ _ hk]
    exact le_foldl_max_of_mem (List.getElem_mem hk)
  · rw [list_getD_of_ge _ _ _ (Nat.le_of_not_lt hk)]
    exact Nat.zero_le _

/-- Every height appearing in `t.inorderHeights` is at most `maxInorderHeight t`. -/
theorem le_maxInorderHeight_of_mem {t : BinaryTree Unit} {h : ℕ} (hh : h ∈ t.inorderHeights) :
    h ≤ maxInorderHeight t :=
  le_foldl_max_of_mem hh

/-- Every depth imbalance appearing in `inorderDepthPairs t` is at most
`maxDepthImbalance t`. -/
theorem le_maxDepthImbalance_of_mem {t : BinaryTree Unit} {p : ℕ × ℕ × Bool}
    (hp : p ∈ inorderDepthPairs t) :
    Int.natAbs ((p.fst : ℤ) - (p.snd.fst : ℤ)) ≤ maxDepthImbalance t :=
  le_foldl_max_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- Every inorder height of `t` is at most `t.numNodes`. -/
theorem maxInorderHeight_le_numNodes (t : BinaryTree Unit) :
    maxInorderHeight t ≤ t.numNodes := by
  rw [maxInorderHeight, foldl_max_le_iff]
  refine ⟨Nat.zero_le _, fun h hh ↦ ?_⟩
  have hgen : ∀ (u : BinaryTree Unit) (x : ℕ), x ∈ u.inorderHeights → x ≤ u.numNodes := by
    intro u
    induction u with
    | nil => intro x hx; simp [inorderHeights_nil] at hx; omega
    | node _ l r ihl ihr =>
      intro x hx
      simp only [inorderHeights_node, List.append_assoc, List.mem_append, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
      · have := ihl a ha; simp only [numNodes]; omega
      · exact Nat.zero_le _
      · have := ihr a ha; simp only [numNodes]; omega
  exact hgen t h hh

/-- Exact supremum norm of `t.normalizedInorderExcursion` in terms of `maxInorderHeight t`. -/
theorem norm_normalizedInorderExcursion_eq_maxHeight (t : BinaryTree Unit) :
    ‖t.normalizedInorderExcursion‖ =
      (maxInorderHeight t : ℝ) / (2 * Real.sqrt (2 * (t.numNodes : ℝ) + 1)) := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (t.normalizedInorderExcursion_nonneg s)]
    rcases eq_or_lt_of_le s.property.right with hs1 | hs1
    · have hs_eq : s = 1 := Subtype.ext hs1
      rw [hs_eq, normalizedInorderExcursion_apply_one]
      positivity
    · let M : ℕ := 2 * t.numNodes + 2
      have hM_pos : (0 : ℝ) < M := by positivity
      have hM_cast : (M : ℝ) = (2 * (t.numNodes : ℝ) + 2) := by dsimp [M]; push_cast; ring
      let j : ℕ := ⌊(M : ℝ) * (s : ℝ)⌋₊
      have hMs_nn : 0 ≤ (M : ℝ) * (s : ℝ) := mul_nonneg hM_pos.le s.property.left
      have hj_lt : j < 2 * t.numNodes + 2 := by
        change j < M
        rw [← Nat.cast_lt (α := ℝ)]
        exact (Nat.floor_le hMs_nn).trans_lt (by nlinarith)
      have hθ₀ : 0 ≤ (2 * (t.numNodes : ℝ) + 2) * (s : ℝ) - (j : ℝ) := by
        rw [← hM_cast]; linarith [Nat.floor_le hMs_nn]
      have hθ₁ : (2 * (t.numNodes : ℝ) + 2) * (s : ℝ) - (j : ℝ) ≤ 1 := by
        rw [← hM_cast]; linarith [Nat.lt_floor_add_one ((M : ℝ) * (s : ℝ))]
      have hs₁ : (j : ℝ) / (2 * (t.numNodes : ℝ) + 2) ≤ (s : ℝ) := by
        rw [← hM_cast]; exact (div_le_iff₀ hM_pos).mpr (by linarith [Nat.floor_le hMs_nn])
      have hs₂ : (s : ℝ) ≤ ((j : ℝ) + 1) / (2 * (t.numNodes : ℝ) + 2) := by
        rw [← hM_cast]
        exact (le_div_iff₀ hM_pos).mpr (by linarith [Nat.lt_floor_add_one ((M : ℝ) * (s : ℝ))])
      have hnode_le : ∀ r : ℕ,
          t.inorderExcursionNode r ≤
            (maxInorderHeight t : ℝ) / (2 * Real.sqrt (2 * (t.numNodes : ℝ) + 1)) := fun r ↦ by
        rw [inorderExcursionNode_def]
        split_ifs
        · positivity
        · have hle : (t.inorderHeights.getD (r - 1) 0 : ℝ) ≤ maxInorderHeight t := by
            exact_mod_cast getD_le_maxInorderHeight t (r - 1)
          exact div_le_div_of_nonneg_right hle (by positivity)
      rw [normalizedInorderExcursion_eq_affine_on_subinterval t hj_lt hs₁ hs₂]
      set θ : ℝ := (2 * (t.numNodes : ℝ) + 2) * (s : ℝ) - (j : ℝ)
      calc t.inorderExcursionNode j +
            θ * (t.inorderExcursionNode (j + 1) - t.inorderExcursionNode j)
          = (1 - θ) * t.inorderExcursionNode j + θ * t.inorderExcursionNode (j + 1) := by ring
        _ ≤ (1 - θ) * ((maxInorderHeight t : ℝ) / (2 * Real.sqrt (2 * (t.numNodes : ℝ) + 1))) +
              θ * ((maxInorderHeight t : ℝ) / (2 * Real.sqrt (2 * (t.numNodes : ℝ) + 1))) :=
            add_le_add (mul_le_mul_of_nonneg_left (hnode_le j) (sub_nonneg.mpr hθ₁))
              (mul_le_mul_of_nonneg_left (hnode_le (j + 1)) hθ₀)
        _ = (maxInorderHeight t : ℝ) / (2 * Real.sqrt (2 * (t.numNodes : ℝ) + 1)) := by ring
  · rcases Nat.eq_zero_or_pos (maxInorderHeight t) with h0 | hpos
    · rw [h0]; simp
    · have hex : ∃ h ∈ t.inorderHeights, h = maxInorderHeight t := by
        rcases exists_mem_eq_foldl_max t.inorderHeights 0 with heq | hex
        · exact absurd heq (Nat.ne_of_gt hpos)
        · exact hex
      obtain ⟨h, hh_mem, hh_eq⟩ := hex
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hh_mem
      have hk_lt : k < 2 * t.numNodes + 1 := by rwa [length_inorderHeights] at hk
      have hmem : ((k : ℝ) + 1) / (2 * (t.numNodes : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
        have : (k : ℝ) + 1 ≤ 2 * (t.numNodes : ℝ) + 1 := by exact_mod_cast hk_lt
        linarith
      let s₀ : unitInterval := ⟨((k : ℝ) + 1) / (2 * (t.numNodes : ℝ) + 2), hmem⟩
      have heval : t.normalizedInorderExcursion s₀ =
          (maxInorderHeight t : ℝ) / (2 * Real.sqrt (2 * (t.numNodes : ℝ) + 1)) := by
        rw [normalizedInorderExcursion_node_eval t hk_lt hmem,
          list_getD_of_lt _ _ _ hk, hk_eq, hh_eq]
      calc (maxInorderHeight t : ℝ) / (2 * Real.sqrt (2 * (t.numNodes : ℝ) + 1))
          = t.normalizedInorderExcursion s₀ := heval.symm
        _ ≤ |t.normalizedInorderExcursion s₀| := le_abs_self _
        _ ≤ ‖t.normalizedInorderExcursion‖ := t.normalizedInorderExcursion.norm_coe_le_norm s₀

/-- Height decomposition `maxInorderHeight t ≤ maxLeftDepth t + maxLeftDepth t.mirror`. -/
theorem maxInorderHeight_le_add_mirror (t : BinaryTree Unit) :
    maxInorderHeight t ≤ maxLeftDepth t + maxLeftDepth t.mirror := by
  rw [maxInorderHeight, foldl_max_le_iff]
  refine ⟨Nat.zero_le _, fun h hh ↦ ?_⟩
  rw [← map_sum_inorderDepthPairs] at hh
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hh
  have h1 : p.fst ≤ maxLeftDepth t :=
    le_foldl_max_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h2 : p.snd.fst ≤ maxLeftDepth t.mirror := by
    have hmir : (p.snd.fst, p.fst, p.snd.snd) ∈ inorderDepthPairs t.mirror := by
      rw [inorderDepthPairs_mirror]
      exact List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩
    exact le_foldl_max_of_mem (List.mem_map.mpr ⟨(p.snd.fst, p.fst, p.snd.snd), hmir, rfl⟩)
  omega

/-- Every left-depth entry is attained by the preorder Łukasiewicz walk on `{0, ..., 2 * n}`. -/
theorem exists_binaryWalkPos_ge_maxLeftDepth {n : ℕ} (t : BinaryTree Unit) (ht : t.numNodes = n) :
    ∃ k ≤ 2 * n,
      (maxLeftDepth t : ℤ) ≤ TauCeti.Probability.binaryWalkPos 0 (lukasiewiczWord t ht) k := by
  rcases Nat.eq_zero_or_pos (maxLeftDepth t) with h0 | hpos
  · exact ⟨0, Nat.zero_le _, by simp [h0]⟩
  · rcases exists_mem_eq_foldl_max ((inorderDepthPairs t).map Prod.fst) 0 with
      heq | ⟨d, hd_mem, hd_eq⟩
    · exact absurd heq (Nat.ne_of_gt hpos)
    · obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.mp hd_mem
      obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hp_mem
      have hk_lt : k < 2 * t.numNodes + 1 := by rwa [length_inorderDepthPairs] at hk
      obtain ⟨_, hpk_le, hwalk⟩ := inorderDepthPairs_spec t hk_lt
      have hget : (inorderDepthPairs t).getD k (0, 0, false) = p := by
        rw [list_getD_of_lt _ _ _ hk, hk_eq]
      rw [hget] at hpk_le hwalk
      refine ⟨k + p.fst + (if p.snd.snd then 1 else 0), by omega, ?_⟩
      rw [binaryWalkPos_lukasiewiczWord, hwalk, hp_fst, hd_eq]
      exact le_rfl

/-- Whenever `0 < maxDepthImbalance t`, some triple in `inorderDepthPairs t` attains it. -/
theorem exists_mem_inorderDepthPairs_eq_maxDepthImbalance (t : BinaryTree Unit)
    (hpos : 0 < maxDepthImbalance t) :
    ∃ p ∈ inorderDepthPairs t,
      Int.natAbs ((p.fst : ℤ) - (p.snd.fst : ℤ)) = maxDepthImbalance t := by
  rcases exists_mem_eq_foldl_max
      ((inorderDepthPairs t).map fun p ↦ Int.natAbs ((p.fst : ℤ) - (p.snd.fst : ℤ))) 0 with
      heq | ⟨v, hv_mem, hv_eq⟩
  · exact absurd heq (Nat.ne_of_gt hpos)
  · obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hv_mem
    exact ⟨p, hp_mem, hp_eq.trans hv_eq⟩

/-! ### 2. Cycle Lemma (Vervaat) Bijection -/

/-- Finite set of nearest-neighbor `±1` step words of length `2 * n + 1` terminating at `-1`. -/
def bridgeWords (n : ℕ) : Finset (Fin (2 * n + 1) → Bool) :=
  Finset.univ.filter fun ε ↦ TauCeti.Probability.binaryWalkPos 0 ε (2 * n + 1) = -1

/-- Finite set of Łukasiewicz Dyck words of length `2 * n + 1`: bridges staying `≥ 0` through
time `2 * n` and hitting `-1` at step `2 * n + 1`. -/
def lukasiewiczWords (n : ℕ) : Finset (Fin (2 * n + 1) → Bool) :=
  (bridgeWords n).filter fun w ↦ ∀ k ≤ 2 * n, 0 ≤ TauCeti.Probability.binaryWalkPos 0 w k

theorem mem_bridgeWords {n : ℕ} {ε : Fin (2 * n + 1) → Bool} :
    ε ∈ bridgeWords n ↔ TauCeti.Probability.binaryWalkPos 0 ε (2 * n + 1) = -1 := by
  simp [bridgeWords]

theorem mem_lukasiewiczWords {n : ℕ} {w : Fin (2 * n + 1) → Bool} :
    w ∈ lukasiewiczWords n ↔
      TauCeti.Probability.binaryWalkPos 0 w (2 * n + 1) = -1 ∧
        ∀ k ≤ 2 * n, 0 ≤ TauCeti.Probability.binaryWalkPos 0 w k := by
  simp [lukasiewiczWords, bridgeWords]

/-- Cardinality of binary words of length `N` ending at `y`: equals `N.choose u` when
`2 * u = N + y` and `0 ≤ u ≤ N`. -/
theorem card_filter_binaryWalkPos_end_eq (N u : ℕ) :
    (Finset.univ.filter fun ε : Fin N → Bool ↦
        TauCeti.Probability.binaryWalkPos 0 ε N = (2 * (u : ℤ) - (N : ℤ))).card =
      N.choose u := by
  have hiff : ∀ ε : Fin N → Bool,
      TauCeti.Probability.binaryWalkPos 0 ε N = (2 * (u : ℤ) - (N : ℤ)) ↔
        (Finset.univ.filter fun j : Fin N ↦ ε j = true).card = u := fun ε ↦ by
    rw [TauCeti.Probability.binaryWalkPos_end, zero_add]
    omega
  have hfilt : (Finset.univ.filter fun ε : Fin N → Bool ↦
      TauCeti.Probability.binaryWalkPos 0 ε N = (2 * (u : ℤ) - (N : ℤ))) =
      (Finset.univ.filter fun ε : Fin N → Bool ↦
        (Finset.univ.filter fun j : Fin N ↦ ε j = true).card = u) :=
    Finset.filter_congr fun ε _ ↦ hiff ε
  rw [hfilt]
  have hcard : (Finset.univ.filter fun ε : Fin N → Bool ↦
      (Finset.univ.filter fun j : Fin N ↦ ε j = true).card = u).card =
      ((Finset.univ : Finset (Fin N)).powersetCard u).card := by
    refine Finset.card_bij (fun ε _ ↦ Finset.univ.filter fun j : Fin N ↦ ε j = true) ?_ ?_ ?_
    · intro ε hε
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hε).right⟩
    · intro ε₁ _ ε₂ _ heq
      funext j
      have hmem : j ∈ Finset.univ.filter (fun i : Fin N ↦ ε₁ i = true) ↔
          j ∈ Finset.univ.filter (fun i : Fin N ↦ ε₂ i = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun j ↦ decide (j ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        convert hs.right using 2
        ext j; simp
      · ext j; simp
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of `bridgeWords n`: `(2 * n + 1).choose n`. -/
theorem card_bridgeWords (n : ℕ) : (bridgeWords n).card = (2 * n + 1).choose n := by
  have heq : (-1 : ℤ) = 2 * (n : ℤ) - ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  simpa only [bridgeWords, heq] using card_filter_binaryWalkPos_end_eq (2 * n + 1) n

/-- Cyclic shift of a word `w : Fin N → Bool` by `r : Fin N`. -/
def cyclicShiftWord {N : ℕ} (r : Fin N) (w : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ w ⟨(i.val + r.val) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos r).ne')⟩

/-- Coordinate evaluation of `cyclicShiftWord`. -/
theorem cyclicShiftWord_apply {N : ℕ} (r : Fin N) (w : Fin N → Bool) (i : Fin N) :
    cyclicShiftWord r w i = w ⟨(i.val + r.val) % N, Nat.mod_lt _ (Fin.pos r)⟩ := by rfl

theorem cyclicShiftWord_add {N : ℕ} (r₁ r₂ : Fin N) (w : Fin N → Bool) :
    cyclicShiftWord r₁ (cyclicShiftWord r₂ w) =
      cyclicShiftWord ⟨(r₁.val + r₂.val) % N, Nat.mod_lt _ (Fin.pos r₁)⟩ w := by
  funext i
  simp only [cyclicShiftWord]
  congr 1
  ext
  dsimp only
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem cyclicShiftWord_zero {N : ℕ} [NeZero N] (w : Fin N → Bool) :
    cyclicShiftWord (0 : Fin N) w = w := by
  funext i
  simp [cyclicShiftWord, Nat.mod_eq_of_lt i.isLt]

/-- Partial-sum formula for a cyclic shift of a `±1` word `w : Fin N → Bool`. -/
theorem binaryWalkPos_cyclicShiftWord {N : ℕ} (r : Fin N) (w : Fin N → Bool) {k : ℕ}
    (hk : k ≤ N) :
    TauCeti.Probability.binaryWalkPos 0 (cyclicShiftWord r w) k =
      if k + r.val ≤ N then
        TauCeti.Probability.binaryWalkPos 0 w (k + r.val) -
          TauCeti.Probability.binaryWalkPos 0 w r.val
      else
        TauCeti.Probability.binaryWalkPos 0 w N -
          TauCeti.Probability.binaryWalkPos 0 w r.val +
          TauCeti.Probability.binaryWalkPos 0 w (k + r.val - N) := by
  have hN_pos : 0 < N := Fin.pos r
  have hwalk_eq : ∀ (ε : Fin N → Bool) (m : ℕ),
      TauCeti.Probability.binaryWalkPos 0 ε m =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m),
          TauCeti.Probability.binaryStep (ε j) := fun ε m ↦ by
    simp [TauCeti.Probability.binaryWalkPos_def]
  split_ifs with hkr
  · rw [hwalk_eq, hwalk_eq, hwalk_eq]
    have hsplit : Finset.univ.filter (fun j : Fin N ↦ j.val < k + r.val) =
        Finset.univ.filter (fun j : Fin N ↦ j.val < r.val) ∪
          Finset.univ.filter (fun j : Fin N ↦ r.val ≤ j.val ∧ j.val < k + r.val) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N ↦ j.val < r.val))
        (Finset.univ.filter (fun j : Fin N ↦ r.val ≤ j.val ∧ j.val < k + r.val)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_bij
      (fun (i : Fin N) (hi : i ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k)) ↦
        (⟨i.val + r.val, by
          have := (Finset.mem_filter.mp hi).right; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj
      obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hj).right
      refine ⟨⟨j.val - r.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).right
      simp only [cyclicShiftWord]
      congr 2
      ext; exact Nat.mod_eq_of_lt (by omega)
  · rw [hwalk_eq, hwalk_eq, hwalk_eq, hwalk_eq]
    have hlt_N : ∀ j : Fin N, j.val < N := fun j ↦ j.isLt
    have hsplit1 : Finset.univ.filter (fun j : Fin N ↦ j.val < k) =
        Finset.univ.filter (fun j : Fin N ↦ j.val < N - r.val) ∪
          Finset.univ.filter (fun j : Fin N ↦ N - r.val ≤ j.val ∧ j.val < k) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin N ↦ j.val < N - r.val))
        (Finset.univ.filter (fun j : Fin N ↦ N - r.val ≤ j.val ∧ j.val < k)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
    rw [hsplit1, Finset.sum_union hdisj1]
    have hsplitN : Finset.univ.filter (fun j : Fin N ↦ j.val < N) =
        Finset.univ.filter (fun j : Fin N ↦ j.val < r.val) ∪
          Finset.univ.filter (fun j : Fin N ↦ r.val ≤ j.val) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hlt_N, true_iff]
      omega
    have hdisjN : Disjoint (Finset.univ.filter (fun j : Fin N ↦ j.val < r.val))
        (Finset.univ.filter (fun j : Fin N ↦ r.val ≤ j.val)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
    rw [hsplitN, Finset.sum_union hdisjN, add_sub_cancel_left]
    congr 1
    · refine Finset.sum_bij
        (fun (i : Fin N) (hi : i ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < N - r.val)) ↦
          (⟨i.val + r.val, by
            have := (Finset.mem_filter.mp hi).right; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        have hge := (Finset.mem_filter.mp hj).right
        refine ⟨⟨j.val - r.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).right
        simp only [cyclicShiftWord]
        congr 2
        ext; exact Nat.mod_eq_of_lt (by omega)
    · refine Finset.sum_bij
        (fun (i : Fin N) (hi : i ∈ Finset.univ.filter (fun j : Fin N ↦ N - r.val ≤ j.val ∧
            j.val < k)) ↦
          (⟨i.val + r.val - N, by
            have := (Finset.mem_filter.mp hi).right; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro i hi
        have := (Finset.mem_filter.mp hi).right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).right
        have h2 := (Finset.mem_filter.mp hi₂).right
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).right
        refine ⟨⟨j.val + N - r.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).right
        simp only [cyclicShiftWord]
        congr 2
        ext
        have hmod : (i.val + r.val) % N = i.val + r.val - N := by
          have hsub : N ≤ i.val + r.val := by omega
          have hlt2 : i.val + r.val - N < N := by omega
          rw [Nat.mod_eq_sub_mod hsub, Nat.mod_eq_of_lt hlt2]
        exact hmod

/-- Cyclic shifts preserve membership in `bridgeWords n`. -/
theorem cyclicShiftWord_mem_bridgeWords {n : ℕ} (r : Fin (2 * n + 1))
    {ε : Fin (2 * n + 1) → Bool} (hε : ε ∈ bridgeWords n) :
    cyclicShiftWord r ε ∈ bridgeWords n := by
  rw [mem_bridgeWords] at hε ⊢
  rw [binaryWalkPos_cyclicShiftWord r ε le_rfl]
  split_ifs with h
  · have hr0 : r.val = 0 := by omega
    simp [hr0, hε]
  · simp [hε]

/-- Leftmost index in `Fin (2 * n + 1)` attaining the minimum of
`TauCeti.Probability.binaryWalkPos 0 ε j` over `j : Fin (2 * n + 1)`. -/
def leftmostMinIndex {n : ℕ} (ε : Fin (2 * n + 1) → Bool) : Fin (2 * n + 1) :=
  let m : ℤ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (2 * n + 1) ↦
    TauCeti.Probability.binaryWalkPos 0 ε j.val)
  let S : Finset (Fin (2 * n + 1)) :=
    Finset.univ.filter fun j ↦ TauCeti.Probability.binaryWalkPos 0 ε j.val = m
  have hS : S.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (2 * n + 1) ↦ TauCeti.Probability.binaryWalkPos 0 ε j.val)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩
  S.min' hS

/-- Definitional expansion of `leftmostMinIndex`. -/
theorem leftmostMinIndex_def {n : ℕ} (ε : Fin (2 * n + 1) → Bool)
    (hS : (Finset.univ.filter fun j : Fin (2 * n + 1) ↦
      TauCeti.Probability.binaryWalkPos 0 ε j.val =
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (2 * n + 1) ↦
          TauCeti.Probability.binaryWalkPos 0 ε k.val)).Nonempty) :
    leftmostMinIndex ε =
      (Finset.univ.filter fun j : Fin (2 * n + 1) ↦
        TauCeti.Probability.binaryWalkPos 0 ε j.val =
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (2 * n + 1) ↦
            TauCeti.Probability.binaryWalkPos 0 ε k.val)).min' hS := by
  rfl

theorem binaryWalkPos_leftmostMinIndex_le {n : ℕ} (ε : Fin (2 * n + 1) → Bool)
    (j : Fin (2 * n + 1)) :
    TauCeti.Probability.binaryWalkPos 0 ε (leftmostMinIndex ε).val ≤
      TauCeti.Probability.binaryWalkPos 0 ε j.val := by
  dsimp only [leftmostMinIndex]
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i : Fin (2 * n + 1) ↦
      TauCeti.Probability.binaryWalkPos 0 ε i.val =
        Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin (2 * n + 1) ↦ TauCeti.Probability.binaryWalkPos 0 ε k.val))
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun k : Fin (2 * n + 1) ↦ TauCeti.Probability.binaryWalkPos 0 ε k.val)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩)
  rw [(Finset.mem_filter.mp hmem).right]
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem binaryWalkPos_leftmostMinIndex_lt {n : ℕ} (ε : Fin (2 * n + 1) → Bool)
    {j : Fin (2 * n + 1)} (hj : j < leftmostMinIndex ε) :
    TauCeti.Probability.binaryWalkPos 0 ε (leftmostMinIndex ε).val <
      TauCeti.Probability.binaryWalkPos 0 ε j.val := by
  refine lt_of_le_of_ne (binaryWalkPos_leftmostMinIndex_le ε j) fun heq ↦ ?_
  dsimp only [leftmostMinIndex] at hj heq ⊢
  set m := Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (2 * n + 1) ↦ TauCeti.Probability.binaryWalkPos 0 ε k.val)
  set S := Finset.univ.filter fun i : Fin (2 * n + 1) ↦
    TauCeti.Probability.binaryWalkPos 0 ε i.val = m
  have hS : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin (2 * n + 1) ↦ TauCeti.Probability.binaryWalkPos 0 ε k.val)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  have hmin_eq : TauCeti.Probability.binaryWalkPos 0 ε (S.min' hS).val = m :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).right
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hmin_eq⟩
  exact not_le_of_gt hj (Finset.min'_le S j hjS)

/-- Rotating any bridge `ε ∈ bridgeWords n` to its leftmost minimum yields a Łukasiewicz word. -/
theorem cyclicShiftWord_leftmostMinIndex_mem {n : ℕ} {ε : Fin (2 * n + 1) → Bool}
    (hε : ε ∈ bridgeWords n) :
    cyclicShiftWord (leftmostMinIndex ε) ε ∈ lukasiewiczWords n := by
  rw [mem_lukasiewiczWords]
  refine ⟨mem_bridgeWords.mp (cyclicShiftWord_mem_bridgeWords _ hε), fun k hk ↦ ?_⟩
  rw [binaryWalkPos_cyclicShiftWord _ ε (by omega)]
  split_ifs with hkr
  · by_cases hlt : k + (leftmostMinIndex ε).val < 2 * n + 1
    · have hle := binaryWalkPos_leftmostMinIndex_le ε ⟨k + (leftmostMinIndex ε).val, hlt⟩
      dsimp at hle; omega
    · have heq : k + (leftmostMinIndex ε).val = 2 * n + 1 := by omega
      have h0 : (leftmostMinIndex ε).val ≠ 0 := by omega
      have hlt0 := binaryWalkPos_leftmostMinIndex_lt ε (j := ⟨0, by omega⟩)
        (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero h0))
      rw [heq, mem_bridgeWords.mp hε]
      simp at hlt0; omega
  · have hlt : k + (leftmostMinIndex ε).val - (2 * n + 1) < (leftmostMinIndex ε).val := by omega
    have hstrict := binaryWalkPos_leftmostMinIndex_lt ε
      (j := ⟨k + (leftmostMinIndex ε).val - (2 * n + 1), by omega⟩) (Fin.mk_lt_mk.mpr hlt)
    rw [mem_bridgeWords.mp hε]
    dsimp at hstrict; omega

/-- Leftmost minimum of a cyclic shift `cyclicShiftWord r w` of a Łukasiewicz word `w`:
equals `0` when `r = 0`, and `2 * n + 1 - r` when `r > 0`. -/
theorem leftmostMinIndex_cyclicShiftWord_lukasiewicz {n : ℕ}
    {w : Fin (2 * n + 1) → Bool} (hw : w ∈ lukasiewiczWords n) (r : Fin (2 * n + 1)) :
    (leftmostMinIndex (cyclicShiftWord r w)).val =
      if r.val = 0 then 0 else 2 * n + 1 - r.val := by
  obtain ⟨hw_end, hw_nn⟩ := mem_lukasiewiczWords.mp hw
  set k₀ : Fin (2 * n + 1) :=
    ⟨if r.val = 0 then 0 else 2 * n + 1 - r.val, by split_ifs <;> omega⟩
  have hk₀_val : k₀.val = if r.val = 0 then 0 else 2 * n + 1 - r.val := rfl
  have hval_k0 : TauCeti.Probability.binaryWalkPos 0 (cyclicShiftWord r w) k₀.val =
      if r.val = 0 then 0 else -1 - TauCeti.Probability.binaryWalkPos 0 w r.val := by
    rw [binaryWalkPos_cyclicShiftWord r w (by omega)]
    by_cases hr0 : r.val = 0
    · have hk0 : k₀.val = 0 := by rw [hk₀_val]; simp [hr0]
      simp [hk0, hr0]
    · have hk0 : k₀.val = 2 * n + 1 - r.val := by rw [hk₀_val]; simp [hr0]
      have heq : k₀.val + r.val = 2 * n + 1 := by omega
      simp [hr0, heq, hw_end]
  have hge_all : ∀ j : Fin (2 * n + 1),
      TauCeti.Probability.binaryWalkPos 0 (cyclicShiftWord r w) k₀.val ≤
        TauCeti.Probability.binaryWalkPos 0 (cyclicShiftWord r w) j.val := fun j ↦ by
    rw [hval_k0, binaryWalkPos_cyclicShiftWord r w (by omega)]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ite_true, add_zero, j.isLt.le, TauCeti.Probability.binaryWalkPos_zero,
        sub_zero]
      exact hw_nn j.val (by omega)
    · simp only [hr0, ite_false]
      split_ifs with hsum
      · by_cases hlt : j.val + r.val < 2 * n + 1
        · have := hw_nn (j.val + r.val) (by omega); omega
        · have heq : j.val + r.val = 2 * n + 1 := by omega
          rw [heq, hw_end]
      · rw [hw_end]
        have := hw_nn (j.val + r.val - (2 * n + 1)) (by omega)
        omega
  have hgt_lt : ∀ j : Fin (2 * n + 1), j < k₀ →
      TauCeti.Probability.binaryWalkPos 0 (cyclicShiftWord r w) k₀.val <
        TauCeti.Probability.binaryWalkPos 0 (cyclicShiftWord r w) j.val := fun j hj ↦ by
    have hj_val : j.val < k₀.val := hj
    have hr0 : r.val ≠ 0 := by
      intro h
      rw [hk₀_val] at hj_val
      simp [h] at hj_val
    have hj_lt : j.val < 2 * n + 1 - r.val := by
      rw [hk₀_val] at hj_val
      simpa [hr0] using hj_val
    rw [hval_k0, binaryWalkPos_cyclicShiftWord r w (by omega)]
    have hsum : j.val + r.val ≤ 2 * n + 1 := by omega
    simp only [hr0, ite_false, hsum, ite_true]
    have := hw_nn (j.val + r.val) (by omega)
    omega
  have hle_min : leftmostMinIndex (cyclicShiftWord r w) ≤ k₀ := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    have hstrict := binaryWalkPos_leftmostMinIndex_lt (cyclicShiftWord r w) hlt
    exact not_le_of_gt hstrict (hge_all (leftmostMinIndex (cyclicShiftWord r w)))
  have hge_min : k₀ ≤ leftmostMinIndex (cyclicShiftWord r w) := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    have hstrict := hgt_lt (leftmostMinIndex (cyclicShiftWord r w)) hlt
    exact not_le_of_gt hstrict (binaryWalkPos_leftmostMinIndex_le (cyclicShiftWord r w) k₀)
  have heq : leftmostMinIndex (cyclicShiftWord r w) = k₀ := le_antisymm hle_min hge_min
  exact congrArg Fin.val heq

/-- **Raney–Kemperman–Vervaat Cycle Lemma Bijection**:
`lukasiewiczWords n × Fin (2 * n + 1) ≃ bridgeWords n`. -/
def lukasiewiczCycleEquiv (n : ℕ) :
    {w // w ∈ lukasiewiczWords n} × Fin (2 * n + 1) ≃ {ε // ε ∈ bridgeWords n} where
  toFun p := ⟨cyclicShiftWord p.snd p.fst.val,
    cyclicShiftWord_mem_bridgeWords p.snd (Finset.mem_filter.mp p.fst.property).left⟩
  invFun ε :=
    let k := leftmostMinIndex ε.val
    let r : Fin (2 * n + 1) := ⟨(2 * n + 1 - k.val) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩
    (⟨cyclicShiftWord k ε.val, cyclicShiftWord_leftmostMinIndex_mem ε.property⟩, r)
  left_inv p := by
    rcases p with ⟨⟨w, hw⟩, r⟩
    have hk := leftmostMinIndex_cyclicShiftWord_lukasiewicz hw r
    have hr_rec : (2 * n + 1 - (leftmostMinIndex (cyclicShiftWord r w)).val) % (2 * n + 1) =
        r.val := by
      rw [hk]
      split_ifs with hr0
      · simp [hr0]
      · have hsub : 2 * n + 1 - (2 * n + 1 - r.val) = r.val := by omega
        rw [hsub, Nat.mod_eq_of_lt r.isLt]
    have hsum_mod : ((leftmostMinIndex (cyclicShiftWord r w)).val + r.val) % (2 * n + 1) = 0 := by
      rw [hk]
      split_ifs with hr0
      · simp [hr0]
      · have : 2 * n + 1 - r.val + r.val = 2 * n + 1 := by omega
        rw [this, Nat.mod_self]
    refine Prod.ext (Subtype.ext ?_) (Fin.ext hr_rec)
    dsimp only
    rw [cyclicShiftWord_add]
    have h0 : (⟨((leftmostMinIndex (cyclicShiftWord r w)).val + r.val) % (2 * n + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * n + 1)) = 0 := Fin.ext hsum_mod
    rw [h0, cyclicShiftWord_zero]
  right_inv ε := by
    refine Subtype.ext ?_
    dsimp only
    rw [cyclicShiftWord_add]
    have hk := (leftmostMinIndex ε.val).isLt
    have hsum_mod :
        ((2 * n + 1 - (leftmostMinIndex ε.val).val) % (2 * n + 1) +
          (leftmostMinIndex ε.val).val) % (2 * n + 1) = 0 := by
      rw [Nat.mod_add_mod]
      have hsum : 2 * n + 1 - (leftmostMinIndex ε.val).val + (leftmostMinIndex ε.val).val =
          2 * n + 1 := by omega
      rw [hsum, Nat.mod_self]
    have h0 : (⟨((2 * n + 1 - (leftmostMinIndex ε.val).val) % (2 * n + 1) +
        (leftmostMinIndex ε.val).val) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * n + 1)) = 0 := Fin.ext hsum_mod
    rw [h0, cyclicShiftWord_zero]

@[simp]
theorem lukasiewiczCycleEquiv_apply_val {n : ℕ}
    (p : {w // w ∈ lukasiewiczWords n} × Fin (2 * n + 1)) :
    (lukasiewiczCycleEquiv n p).val = cyclicShiftWord p.snd p.fst.val := by
  simp [lukasiewiczCycleEquiv]

@[simp]
theorem lukasiewiczCycleEquiv_symm_apply_fst_val {n : ℕ}
    (ε : {ε // ε ∈ bridgeWords n}) :
    ((lukasiewiczCycleEquiv n).symm ε).fst.val =
      cyclicShiftWord (leftmostMinIndex ε.val) ε.val := by
  simp [lukasiewiczCycleEquiv]

/-- Exact cardinality of `lukasiewiczWords n`: `catalan n`. -/
theorem card_lukasiewiczWords (n : ℕ) : (lukasiewiczWords n).card = catalan n := by
  have hbij := Fintype.card_congr (lukasiewiczCycleEquiv n)
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, card_bridgeWords] at hbij
  have hcat : catalan n * (2 * n + 1) = (2 * n + 1).choose n := by
    have h1 := succ_mul_catalan_eq_centralBinom n
    have h2 : (n + 1) * (2 * n + 1).choose n = (2 * n + 1) * n.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have hchoose := Nat.add_one_mul_choose_eq (2 * n) n
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]
        congr 1; omega
      rw [hsym] at hchoose
      linarith
    have h3 : (n + 1) * (catalan n * (2 * n + 1)) = (n + 1) * (2 * n + 1).choose n := by
      calc (n + 1) * (catalan n * (2 * n + 1))
          = (2 * n + 1) * ((n + 1) * catalan n) := by ring
        _ = (2 * n + 1) * n.centralBinom := by rw [h1]
        _ = (n + 1) * (2 * n + 1).choose n := h2.symm
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h3
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n + 1) (hbij.trans hcat.symm)

theorem lukasiewiczWord_mem_lukasiewiczWords {n : ℕ} {t : BinaryTree Unit}
    (ht : t.numNodes = n) :
    lukasiewiczWord t ht ∈ lukasiewiczWords n := by
  rw [mem_lukasiewiczWords]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [binaryWalkPos_lukasiewiczWord]
    have hlen : (lukasiewiczSteps t).length = 2 * n + 1 := by
      rw [length_lukasiewiczSteps, ht]
    rw [← hlen]
    exact listWalkSum_lukasiewiczSteps_total t
  · rw [binaryWalkPos_lukasiewiczWord]
    exact listWalkSum_lukasiewiczSteps_nonneg t
      (by rw [length_lukasiewiczSteps, ht]; omega)

/-- Exact bijection between Catalan binary trees `BinaryTree.treesOfNumNodesEq n` and
`lukasiewiczWords n`. -/
def treeLukasiewiczEquiv (n : ℕ) :
    {t // t ∈ BinaryTree.treesOfNumNodesEq n} ≃ {w // w ∈ lukasiewiczWords n} :=
  Equiv.ofBijective
    (fun t ↦ ⟨lukasiewiczWord t.val (BinaryTree.mem_treesOfNumNodesEq.mp t.property),
      lukasiewiczWord_mem_lukasiewiczWords (BinaryTree.mem_treesOfNumNodesEq.mp t.property)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ h ↦ by
      have hw :
          lukasiewiczWord t₁.val (BinaryTree.mem_treesOfNumNodesEq.mp t₁.property) =
            lukasiewiczWord t₂.val
              (BinaryTree.mem_treesOfNumNodesEq.mp t₂.property) :=
        congrArg Subtype.val h
      have hsteps : lukasiewiczSteps t₁.val = lukasiewiczSteps t₂.val := by
        refine List.ext_get ?_ fun i hi₁ hi₂ ↦ ?_
        · rw [length_lukasiewiczSteps, length_lukasiewiczSteps,
            BinaryTree.mem_treesOfNumNodesEq.mp t₁.property,
            BinaryTree.mem_treesOfNumNodesEq.mp t₂.property]
        · have hi' : i < 2 * n + 1 := by
            rwa [length_lukasiewiczSteps,
              BinaryTree.mem_treesOfNumNodesEq.mp t₁.property] at hi₁
          exact congrFun hw ⟨i, hi'⟩
      exact Subtype.ext (lukasiewiczSteps_injective hsteps), by
      simp [BinaryTree.treesOfNumNodesEq_card_eq_catalan, card_lukasiewiczWords]⟩)

@[simp]
theorem treeLukasiewiczEquiv_apply_val {n : ℕ}
    (t : {t // t ∈ BinaryTree.treesOfNumNodesEq n}) :
    (treeLukasiewiczEquiv n t).val =
      lukasiewiczWord t.val (BinaryTree.mem_treesOfNumNodesEq.mp t.property) := by
  simp [treeLukasiewiczEquiv]

end PaperLib.BrownianExcursion
