module

public import PaperLib.InformationTheory.Coding.AlphabeticCode

/-!
# Binary Alphabetic Codes, Full Binary Leaf Trees, and Prefix Compression

Foundations of order-preserving prefix-free binary codes (`IsOrderPreservingCode`), alternating
index lifts (`altSumEquiv`, `altLt`, `altFrontier`), partially extended laws (`partialExtPMF`),
full binary leaf trees (`LeafBinaryTree.map`, `numLeaves`, `depth`), tree-code equivalence and
unary-prefix compression (`compressOfList`, `compressOfAlphabetic`), dummy-leaf pruning (`prune`,
`boundary_prune_saving`, `alternating_prune_saving`, `alternating_compress_and_prune`), and
concrete witnesses on `Fin 3`, all inside `namespace PaperLib.InformationTheory`.

## Main declarations

- `PaperLib.InformationTheory.IsOrderPreservingCode`, `altSumEquiv`, `altLt`, `altLinearOrder`,
  `altFrontier`, `partialExtPMF`, `pmfEntropyBase_partialExtPMF`,
  `expectedCodeLength_partialExtPMF`.
- `PaperLib.InformationTheory.LeafBinaryTree.map`, `numLeaves`, `depth`,
  `sum_one_div_pow_length_leaves_eq_one`, `isOrderPreservingCode_toCode_of_leaves_sort`,
  `isOrderPreservingCode_toCode_of_leaves_finRange`, `compressOfList`, `compressOfAlphabetic`,
  `length_toCode_compressOfAlphabetic_le`, `expectedCodeLength_compressOfAlphabetic_le`,
  `length_toCode_compressOfAlphabetic_eq_iff`, `prune`.
- `PaperLib.InformationTheory.leftBoundaryBonus`, `rightBoundaryBonus`, `boundary_prune_saving`,
  `alternating_prune_saving`, `alternating_compress_and_prune`,
  `exists_fin_three_orderPreservingCode_vs_non_orderPreserving`,
  `exists_fin_three_compressOfAlphabetic_strict`,
  `exists_fin_three_alternating_prune_strict`, `exists_fin_three_alternating_prune_eq`.

## References

- T. C. Hu and A. C. Tucker, *Optimal computer search trees and variable-length alphabetical
  codes*, SIAM J. Appl. Math. 21 (1971), 514–532 (DOI: 10.1137/0121057).
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006
  (ISBN 978-0-471-24195-9, DOI: 10.1002/047174882x).
- R. Bruno, R. De Prisco, A. De Santis, and U. Vaccaro, *Bounds and algorithms for alphabetic
  codes and binary search trees*, IEEE Trans. Inform. Theory (2024),
  DOI: 10.1109/tit.2024.3428699.
-/

noncomputable section
open scoped BigOperators ENNReal
public section
namespace PaperLib.InformationTheory
open _root_.InformationTheory

section AlphabeticCodes
variable {S : Type*}
/-- A binary alphabetic code `c : S → List Bool` is an injective prefix-free code preserving `<`
into lexicographic order on `List Bool` (`false < true`). -/
@[expose] def IsOrderPreservingCode [LT S] (c : S → List Bool) : Prop :=
  IsPrefixFreeCode c ∧ ∀ x y : S, x < y → List.Lex (· < ·) (c x) (c y)
lemma isOrderPreservingCode_def [LT S] (c : S → List Bool) : IsOrderPreservingCode c =
    (IsPrefixFreeCode c ∧ ∀ x y : S, x < y → List.Lex (· < ·) (c x) (c y)) := by rfl
@[grind =] lemma isOrderPreservingCode_iff [LT S] {c : S →
  List Bool} : IsOrderPreservingCode c ↔
    IsPrefixFreeCode c ∧ ∀ x y : S, x < y → List.Lex (· < ·) (c x) (c y) := by exact Iff.rfl
theorem isOrderPreservingCode_iff_forall_prefix_lex [LT S] {c : S →
    List Bool} : IsOrderPreservingCode c ↔
    (∀ x y : S, c x <+: c y → x = y) ∧ ∀ x y : S, x < y → List.Lex (· < ·) (c x) (c y) := by
  rw [isOrderPreservingCode_iff, isPrefixFreeCode_iff_forall_prefix]
lemma IsOrderPreservingCode.isPrefixFreeCode [LT S] {c : S →
    List Bool} (hc : IsOrderPreservingCode c) :
    IsPrefixFreeCode c := hc.1
lemma IsOrderPreservingCode.injective [LT S] {c : S → List Bool} (hc : IsOrderPreservingCode c) :
    Function.Injective c := hc.1.injective
lemma IsOrderPreservingCode.lex_lt [LT S] {c : S →
    List Bool} (hc : IsOrderPreservingCode c) {x y : S}
    (hxy : x < y) : List.Lex (· < ·) (c x) (c y) := hc.2 x y hxy
lemma IsOrderPreservingCode.ne_nil [Nontrivial S] [LT S] {c : S → List Bool}
    (hc : IsOrderPreservingCode c) (x : S) : c x ≠ [] := hc.1.ne_nil x
theorem IsOrderPreservingCode.sum_one_div_pow_length_le_one [Fintype S] [LT S] {c : S → List Bool}
    (hc : IsOrderPreservingCode c) : ∑ x : S, (1 / (2 : ℝ)) ^ (c x).length ≤ 1 := by
  simpa [Fintype.card_bool] using hc.isPrefixFreeCode.sum_one_div_card_pow_length_le_one
theorem IsOrderPreservingCode.pmfEntropyBase_le_expectedCodeLength [Fintype S] [LT S] (p : PMF S)
    {c : S → List Bool} (hc : IsOrderPreservingCode c) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun x ↦ (c x).length) := by
  simpa [Fintype.card_bool] using
    hc.isPrefixFreeCode.pmfEntropyBase_le_expectedCodeLength (by simp) p
lemma IsOrderPreservingCode.comp {S' : Type*} [LT S'] [LT S] {c : S → List Bool}
    (hc : IsOrderPreservingCode c) {f : S' → S} (hf_inj : Function.Injective f)
    (hf_lt : ∀ ⦃a b : S'⦄, a < b → f a < f b) : IsOrderPreservingCode (c ∘ f) := by
  rw [isOrderPreservingCode_iff_forall_prefix_lex]
  exact ⟨fun x y h ↦ hf_inj (isPrefixFreeCode_iff_forall_prefix.mp hc.1 (f x) (f y) h),
    fun _ _ h ↦ hc.lex_lt (hf_lt h)⟩
lemma IsOrderPreservingCode.comp_strictMono {S' S : Type*} [LinearOrder S'] [Preorder S]
    {c : S → List Bool} (hc : IsOrderPreservingCode c) {f : S' → S} (hf : StrictMono f) :
    IsOrderPreservingCode (c ∘ f) := hc.comp hf.injective fun _ _ h ↦ hf h
lemma IsOrderPreservingCode.comp_orderIso {S' S : Type*} [Preorder S'] [Preorder S]
    {c : S → List Bool} (hc : IsOrderPreservingCode c) (e : S' ≃o S) : IsOrderPreservingCode (c ∘ e)
      :=
  hc.comp e.injective fun _ _ h ↦ e.strictMono h
/-- Every canonical `IsAlphabeticCode` is an `IsOrderPreservingCode`. -/
lemma IsAlphabeticCode.isOrderPreservingCode [LinearOrder S] {c : S → List Bool}
    (hc : IsAlphabeticCode c) : IsOrderPreservingCode c :=
  ⟨hc.isPrefixFreeCode, fun _ _ hxy ↦ hc.strictMono hxy⟩
/-- On any nontrivial linearly ordered alphabet `S`, `IsOrderPreservingCode` coincides with
canonical `IsAlphabeticCode`. -/
theorem isOrderPreservingCode_iff_isAlphabeticCode [Nontrivial S] [LinearOrder S]
    {c : S → List Bool} : IsOrderPreservingCode c ↔ IsAlphabeticCode c :=
  ⟨fun hc ↦ isAlphabeticCode_iff.mpr ⟨hc.ne_nil, fun _ _ hxy ↦ hc.lex_lt hxy, hc.isPrefixFreeCode⟩,
    IsAlphabeticCode.isOrderPreservingCode⟩
end AlphabeticCodes

section AlternatingExtension
/-- Equivalence interleaving `Fin m` at `2 * i` and `Fin (m - 1)` at `2 * j + 1`. -/
@[expose] def altSumEquiv (m : ℕ) (hm : 0 < m) : Fin m ⊕ Fin (m - 1) ≃ Fin (2 * m - 1) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
  invFun k := if hk : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceDIte, Sum.inl.injEq]; ext; dsimp; omega
    · simp only [Sum.elim_inr, Nat.mul_add_mod_self_left, Nat.mod_succ, one_ne_zero, ↓reduceDIte,
        Sum.inr.injEq]; ext; dsimp; omega
  right_inv k := by
    by_cases hk : k.1 % 2 = 0 <;>
      [simp only [hk, ↓reduceDIte, Sum.elim_inl]; simp only [hk, ↓reduceDIte, Sum.elim_inr]] <;>
      · ext; dsimp; omega
@[simp, grind =] lemma altSumEquiv_inl (m : ℕ) (hm : 0 < m) (i : Fin m) :
    altSumEquiv m hm (Sum.inl i) = ⟨2 * i.1, by omega⟩ := rfl
@[simp, grind =] lemma altSumEquiv_inr (m : ℕ) (hm : 0 < m) (j : Fin (m - 1)) :
    altSumEquiv m hm (Sum.inr j) = ⟨2 * j.1 + 1, by omega⟩ := rfl
@[simp] lemma altSumEquiv_symm_even (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (altSumEquiv m hm).symm ⟨2 * i.1, by omega⟩ = Sum.inl i :=
  (altSumEquiv m hm).symm_apply_eq.mpr rfl
@[simp] lemma altSumEquiv_symm_odd (m : ℕ) (hm : 0 < m) (j : Fin (m - 1)) :
    (altSumEquiv m hm).symm ⟨2 * j.1 + 1, by omega⟩ = Sum.inr j :=
  (altSumEquiv m hm).symm_apply_eq.mpr rfl
/-- Alternating strict order on `Fin m ⊕ Fin (m - 1)`. -/
@[expose] def altLt {m : ℕ} (x y : Fin m ⊕ Fin (m - 1)) : Prop :=
  Sum.elim (fun i ↦ 2 * i.1) (fun j ↦ 2 * j.1 + 1) x <
    Sum.elim (fun i ↦ 2 * i.1) (fun j ↦ 2 * j.1 + 1) y
lemma altLt_def {m : ℕ} (x y : Fin m ⊕ Fin (m - 1)) :
    altLt x y = (Sum.elim (fun i ↦ 2 * i.1) (fun j ↦ 2 * j.1 + 1) x <
      Sum.elim (fun i ↦ 2 * i.1) (fun j ↦ 2 * j.1 + 1) y) := rfl
lemma altLt_iff_altSumEquiv {m : ℕ} (hm : 0 < m) (x y : Fin m ⊕ Fin (m - 1)) :
    altLt x y ↔ altSumEquiv m hm x < altSumEquiv m hm y := by
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp [altLt_def, Fin.val_fin_lt]
/-- Linear order on `Fin m ⊕ Fin (m - 1)` lifted along `altSumEquiv m hm`. -/
@[expose, instance_reducible] def altLinearOrder (m : ℕ) (hm : 0 < m) :
    LinearOrder (Fin m ⊕ Fin (m - 1)) :=
  LinearOrder.lift' (altSumEquiv m hm) (altSumEquiv m hm).injective
/-- Alternating leaf frontier `[inl 0, inr 0, inl 1, ..., inl (m - 1)]` in `Fin m ⊕ Fin (m - 1)`. -/
@[expose] def altFrontier (m : ℕ) : List (Fin m ⊕ Fin (m - 1)) :=
  if hm : 0 < m then (List.finRange (2 * m - 1)).map (altSumEquiv m hm).symm else []
@[simp] lemma altFrontier_zero : altFrontier 0 = [] := rfl
lemma altFrontier_pos {m : ℕ} (hm : 0 < m) :
    altFrontier m = (List.finRange (2 * m - 1)).map (altSumEquiv m hm).symm := by
  simp [altFrontier, hm]
@[simp, grind =] lemma length_altFrontier (m : ℕ) : (altFrontier m).length = 2 * m - 1 := by
  by_cases hm : 0 < m
  · simp [altFrontier_pos hm]
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm; simp
lemma nodup_altFrontier (m : ℕ) : (altFrontier m).Nodup := by
  by_cases hm : 0 < m
  · rw [altFrontier_pos hm]; exact (List.nodup_finRange _).map (altSumEquiv m hm).symm.injective
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm; simp
lemma mem_altFrontier {m : ℕ} (x : Fin m ⊕ Fin (m - 1)) : x ∈ altFrontier m := by
  have hm : 0 < m := by
    rcases x with i | j
    · exact Fin.pos i
    · have := Fin.pos j; omega
  rw [altFrontier_pos hm, List.mem_map]
  exact ⟨altSumEquiv m hm x, List.mem_finRange _, (altSumEquiv m hm).symm_apply_apply x⟩
lemma altFrontier_pairwise_altLt (m : ℕ) : (altFrontier m).Pairwise altLt := by
  by_cases hm : 0 < m
  · rw [altFrontier_pos hm, List.pairwise_map]
    refine ((List.pairwise_iff_getElem (R := (· < ·))).mpr fun i j hi hj hij ↦ by
      simpa [Fin.val_fin_lt] using hij).imp fun {a b} hab ↦ ?_
    rw [altLt_iff_altSumEquiv hm]; simpa using hab
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm; simp
lemma map_altSumEquiv_altFrontier {m : ℕ} (hm : 0 < m) :
    (altFrontier m).map (altSumEquiv m hm) = List.finRange (2 * m - 1) := by
  rw [altFrontier_pos hm, List.map_map]; simp
private lemma eq_finRange_of_pairwise_lt {m : ℕ} {L : List (Fin m)} (hnd : L.Nodup)
    (hpw : L.Pairwise (· < ·)) (hmem : ∀ i : Fin m, i ∈ L) : L = List.finRange m := by
  have h1 := (List.toFinset_sort (· ≤ ·) hnd).mpr (hpw.imp fun h ↦ le_of_lt h)
  have h2 := (List.toFinset_sort (· ≤ ·) (List.nodup_finRange m)).mpr
    ((List.pairwise_iff_getElem (R := (· ≤ ·))).mpr
      fun _ _ _ _ h ↦ by simpa [Fin.le_def] using h.le)
  have ht1 : L.toFinset = Finset.univ := by ext i; simp [hmem i]
  have ht2 : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [← h1, ht1, ← ht2, h2]
lemma filterMap_inl_altFrontier (m : ℕ) :
    (altFrontier m).filterMap (Sum.elim some fun _ ↦ none) = List.finRange m := by
  let f : Fin m ⊕ Fin (m - 1) → Option (Fin m) := Sum.elim some fun _ ↦ none
  have hnd : ((altFrontier m).filterMap f).Nodup :=
    (nodup_altFrontier m).filterMap fun a a' b ha hb ↦ by
      rcases a with i | j
      · rcases a' with i' | j'
        · cases ha; cases hb; rfl
        · cases hb
      · cases ha
  have hpw : ((altFrontier m).filterMap f).Pairwise (· < ·) := by
    rw [List.pairwise_filterMap]
    refine (altFrontier_pairwise_altLt m).imp fun {a a'} haa' b hb b' hb' ↦ ?_
    rcases a with i | j
    · rcases a' with i' | j'
      · cases hb; cases hb'; simpa [altLt_def, Fin.val_fin_lt] using haa'
      · cases hb'
    · cases hb
  exact eq_finRange_of_pairwise_lt hnd hpw
    fun i ↦ List.mem_filterMap.mpr ⟨Sum.inl i, mem_altFrontier _, rfl⟩
/-- Partially extended PMF on `Fin (2 * m - 1)` placing `φ i` at `2 * i` and `0` at `2 * j + 1`. -/
@[expose] def partialExtPMF {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m)) : PMF (Fin (2 * m - 1)) :=
  PMF.ofFintype (fun k ↦ Sum.elim φ (fun _ ↦ 0) ((altSumEquiv m hm).symm k)) <| by
    rw [Equiv.sum_comp (altSumEquiv m hm).symm (Sum.elim (⇑φ) (fun _ ↦ (0 : ℝ≥0∞))),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
    simpa [tsum_fintype] using φ.tsum_coe
lemma partialExtPMF_def {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m)) (k : Fin (2 * m - 1)) :
    partialExtPMF hm φ k = Sum.elim φ (fun _ ↦ 0) ((altSumEquiv m hm).symm k) := rfl
@[simp, grind =] lemma partialExtPMF_apply_altSumEquiv {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m))
    (x : Fin m ⊕ Fin (m - 1)) : partialExtPMF hm φ (altSumEquiv m hm x) =
      Sum.elim φ (fun _ ↦ 0) x := by simp [partialExtPMF_def]
@[simp] lemma partialExtPMF_even {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m)) (i : Fin m) :
    partialExtPMF hm φ ⟨2 * i.1, by omega⟩ = φ i := by simp [partialExtPMF_def]
@[simp] lemma partialExtPMF_odd {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m)) (j : Fin (m - 1)) :
    partialExtPMF hm φ ⟨2 * j.1 + 1, by omega⟩ = 0 := by simp [partialExtPMF_def]
theorem pmfEntropyBase_partialExtPMF {m : ℕ} (hm : 0 < m) (D : ℕ) (φ : PMF (Fin m)) :
    pmfEntropyBase D (partialExtPMF hm φ) = pmfEntropyBase D φ := by
  simp only [pmfEntropyBase_def]; congr 1; rw [← (altSumEquiv m hm).sum_comp, Fintype.sum_sum_type]
  simp
theorem expectedCodeLength_partialExtPMF {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m))
    (ℓ : Fin (2 * m - 1) → ℕ) : expectedCodeLength (partialExtPMF hm φ) ℓ =
      expectedCodeLength φ (fun i ↦ ℓ ⟨2 * i.1, by omega⟩) := by
  simp only [expectedCodeLength_def]; rw [← (altSumEquiv m hm).sum_comp, Fintype.sum_sum_type]; simp
end AlternatingExtension

/-! ### Full binary leaf trees and root-to-leaf path encodings -/
namespace LeafBinaryTree
open _root_.InformationTheory.LeafBinaryTree
section BasicTree
variable {α β : Type*}
/-- Relabel all leaves of a `LeafBinaryTree` by `f : α → β`. -/
@[expose] def map (f : α → β) : LeafBinaryTree α → LeafBinaryTree β
  | leaf a => leaf (f a)
  | node l r => node (map f l) (map f r)
@[simp, grind =] lemma map_leaf (f : α → β) (a : α) : map f (leaf a) = leaf (f a) := rfl
@[simp, grind =] lemma map_node (f : α → β) (l r : LeafBinaryTree α) :
    map f (node l r) = node (map f l) (map f r) := rfl
lemma length_leaves_pos (t : LeafBinaryTree α) : 0 < t.leaves.length :=
  t.zero_lt_leaves_length
@[simp, grind =] lemma leaves_map (f : α → β) (t : LeafBinaryTree α) :
    (map f t).leaves = t.leaves.map f := by
  induction t with
  | leaf _ => simp
  | node _ _ ihl ihr => simp [ihl, ihr]
/-- Total number of leaves in a `LeafBinaryTree`. -/
@[expose] def numLeaves : LeafBinaryTree α → ℕ
  | leaf _ => 1
  | node l r => numLeaves l + numLeaves r
@[simp, grind =] lemma numLeaves_leaf (a : α) : numLeaves (leaf a) = 1 := rfl
@[simp, grind =] lemma numLeaves_node (l r : LeafBinaryTree α) :
    numLeaves (node l r) = numLeaves l + numLeaves r := rfl
@[simp, grind =] lemma length_leaves (t : LeafBinaryTree α) : t.leaves.length = numLeaves t := by
  induction t <;> simp [*]
lemma numLeaves_pos (t : LeafBinaryTree α) : 0 < numLeaves t :=
  length_leaves t ▸ t.zero_lt_leaves_length
private def toCodeAux [DecidableEq α] : LeafBinaryTree α → α → Option (List Bool)
  | leaf b, a => if a = b then some [] else none
  | node l r, a => match toCodeAux l a with
      | some p => some (false :: p)
      | none => (toCodeAux r a).map (true :: ·)
private lemma toCodeAux_isSome_iff [DecidableEq α] (t : LeafBinaryTree α) (a : α) :
    (toCodeAux t a).isSome ↔ a ∈ t.leaves := by
  induction t with
  | leaf b => by_cases h : a = b <;> simp [toCodeAux, h]
  | node l r ihl ihr =>
    rw [toCodeAux, leaves_node, List.mem_append]
    cases hl : toCodeAux l a with
    | some p => dsimp only; simp [ihl.mp (by simp [hl])]
    | none =>
      dsimp only
      have hal : a ∉ l.leaves := fun h ↦ by simpa [hl] using ihl.mpr h
      simpa [hal] using ihr
private lemma toCodeAux_mem_codePairs [DecidableEq α] (t : LeafBinaryTree α) (a : α)
    (p : List Bool) (hp : toCodeAux t a = some p) : (a, p) ∈ t.codePairs := by
  induction t generalizing p with
  | leaf b =>
    simp only [toCodeAux] at hp
    split_ifs at hp with h
    subst h; simp only [Option.some.injEq] at hp; subst hp; simp
  | node l r ihl ihr =>
    simp only [toCodeAux] at hp
    cases hl : toCodeAux l a with
    | some q =>
      rw [hl] at hp; dsimp only at hp
      obtain rfl : false :: q = p := by simpa using hp
      rw [codePairs_node]; exact List.mem_append_left _ (List.mem_map.mpr ⟨(a, q), ihl q hl, rfl⟩)
    | none =>
      rw [hl] at hp; dsimp only at hp
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      rw [codePairs_node]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, q), ihr q hq, rfl⟩)
private lemma toCode_eq_toCodeAux [DecidableEq α] {t : LeafBinaryTree α}
    (ht : t.leaves.Nodup) (a : α) : t.toCode a = (toCodeAux t a).getD [] := by
  cases h : toCodeAux t a with
  | some p =>
    exact toCode_eq_of_mem_codePairs ht (toCodeAux_mem_codePairs t a p h)
  | none =>
    have ha : a ∉ t.leaves := by
      rw [← toCodeAux_isSome_iff, h]; simp
    rw [toCode_def]
    cases hfind : t.codePairs.find? (fun p ↦ p.1 == a) with
    | none => rfl
    | some q =>
      exfalso
      have hq_mem : q ∈ t.codePairs := List.mem_of_find?_eq_some hfind
      have hqa : q.1 = a := by simpa using List.find?_some hfind
      exact ha (hqa ▸ t.map_fst_codePairs ▸ List.mem_map_of_mem hq_mem)
@[simp, grind =] lemma toCode_leaf [DecidableEq α] (b a : α) : (leaf b).toCode a = [] := by
  by_cases h : b = a <;> simp [toCode_def, h]
lemma toCode_node_of_mem_left [DecidableEq α] {l r : LeafBinaryTree α}
    (hnodup : (node l r).leaves.Nodup) {a : α} (ha : a ∈ l.leaves) :
    (node l r).toCode a = false :: l.toCode a := by
  have hnd_l : l.leaves.Nodup := (List.nodup_append.mp (leaves_node l r ▸ hnodup)).1
  rw [toCode_eq_toCodeAux hnodup, toCode_eq_toCodeAux hnd_l]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((toCodeAux_isSome_iff l a).mpr ha)
  simp [toCodeAux, hp]
lemma toCode_node_of_mem_right [DecidableEq α] {l r : LeafBinaryTree α}
    (hnodup : (node l r).leaves.Nodup) {a : α} (ha : a ∈ r.leaves) :
    (node l r).toCode a = true :: r.toCode a := by
  have hnd := List.nodup_append.mp (leaves_node l r ▸ hnodup)
  rw [toCode_eq_toCodeAux hnodup, toCode_eq_toCodeAux hnd.2.1]
  have hnone : toCodeAux l a = none := by
    rw [← Option.not_isSome_iff_eq_none, toCodeAux_isSome_iff l]
    exact fun hal ↦ hnd.2.2 a hal a ha rfl
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((toCodeAux_isSome_iff r a).mpr ha)
  simp [toCodeAux, hnone, hp]
private lemma toCodeAux_map [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (t : LeafBinaryTree α) (a : α) :
    toCodeAux (map f t) (f a) = toCodeAux t a := by
  induction t with
  | leaf b => by_cases h : a = b <;> simp [toCodeAux, h, hf.eq_iff]
  | node l r ihl ihr => simp only [map_node, toCodeAux, ihl, ihr]
lemma toCode_map [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {t : LeafBinaryTree α} (ht : t.leaves.Nodup) (a : α) :
    (map f t).toCode (f a) = t.toCode a := by
  have ht_map : (map f t).leaves.Nodup := by rw [leaves_map]; exact ht.map hf
  rw [toCode_eq_toCodeAux ht_map, toCode_eq_toCodeAux ht, toCodeAux_map hf]
theorem toCode_prefix_imp_eq_on_leaves [DecidableEq α] {t : LeafBinaryTree α}
    (ht : t.leaves.Nodup) {x y : α} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (hpref : t.toCode x <+: t.toCode y) : x = y := by
  induction t with
  | leaf a => simp only [leaves_leaf, List.mem_singleton] at hx hy; exact hx.trans hy.symm
  | node l r ihl ihr =>
    have hnd := ht; rw [leaves_node, List.nodup_append] at hnd
    rw [leaves_node, List.mem_append] at hx hy
    rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
    · rw [toCode_node_of_mem_left ht hxl, toCode_node_of_mem_left ht hyl] at hpref
      exact ihl hnd.1 hxl hyl (List.cons_prefix_cons.mp hpref).2
    · rw [toCode_node_of_mem_left ht hxl, toCode_node_of_mem_right ht hyr] at hpref; simp at hpref
    · rw [toCode_node_of_mem_right ht hxr, toCode_node_of_mem_left ht hyl] at hpref; simp at hpref
    · rw [toCode_node_of_mem_right ht hxr, toCode_node_of_mem_right ht hyr] at hpref
      exact ihr hnd.2.1 hxr hyr (List.cons_prefix_cons.mp hpref).2
theorem toCode_injective_on_leaves [DecidableEq α] {t : LeafBinaryTree α}
    (ht : t.leaves.Nodup) {x y : α} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves)
    (heq : t.toCode x = t.toCode y) : x = y :=
  toCode_prefix_imp_eq_on_leaves ht hx hy (heq ▸ List.prefix_refl _)
theorem toCode_lex_of_lt_idx [DecidableEq α] {t : LeafBinaryTree α} (ht : t.leaves.Nodup)
    {i j : ℕ} (hi : i < t.leaves.length) (hj : j < t.leaves.length) (hij : i < j) :
    List.Lex (· < ·) (t.toCode t.leaves[i]) (t.toCode t.leaves[j]) := by
  induction t generalizing i j with
  | leaf a => simp only [leaves_leaf, List.length_singleton] at hi hj; omega
  | node l r ihl ihr =>
    have hnd := ht; rw [leaves_node, List.nodup_append] at hnd
    by_cases hjL : j < l.leaves.length
    · have hiL := hij.trans hjL
      simp only [leaves_node, List.getElem_append_left hiL, List.getElem_append_left hjL]
      rw [toCode_node_of_mem_left ht (List.getElem_mem hiL),
        toCode_node_of_mem_left ht (List.getElem_mem hjL)]
      exact List.Lex.cons (ihl hnd.1 hiL hjL hij)
    · have hjR : l.leaves.length ≤ j := Nat.le_of_not_lt hjL
      have hj' : j - l.leaves.length < r.leaves.length := by
        simp only [leaves_node, List.length_append] at hj; omega
      by_cases hiL : i < l.leaves.length
      · simp only [leaves_node, List.getElem_append_left hiL, List.getElem_append_right hjR]
        rw [toCode_node_of_mem_left ht (List.getElem_mem hiL),
          toCode_node_of_mem_right ht (List.getElem_mem hj')]
        exact List.Lex.rel Bool.false_lt_true
      · have hiR : l.leaves.length ≤ i := Nat.le_of_not_lt hiL
        have hi' : i - l.leaves.length < r.leaves.length := by
          simp only [leaves_node, List.length_append] at hi; omega
        simp only [leaves_node, List.getElem_append_right hiR, List.getElem_append_right hjR]
        rw [toCode_node_of_mem_right ht (List.getElem_mem hi'),
          toCode_node_of_mem_right ht (List.getElem_mem hj')]
        exact List.Lex.cons (ihr hnd.2.1 hi' hj' (by omega))
/-- Leaf depth `(t.toCode a).length` (`0` if absent). -/
@[expose] def depth [DecidableEq α] (t : LeafBinaryTree α) (a : α) : ℕ := (t.toCode a).length
lemma depth_def [DecidableEq α] (t : LeafBinaryTree α) (a : α) :
    depth t a = (t.toCode a).length := rfl
@[simp, grind =] lemma depth_leaf [DecidableEq α] (b a : α) : depth (leaf b) a = 0 := by
  simp [depth_def]
lemma depth_node_of_mem_left [DecidableEq α] {l r : LeafBinaryTree α}
    (hnodup : (node l r).leaves.Nodup) {a : α} (ha : a ∈ l.leaves) :
    depth (node l r) a = depth l a + 1 := by
  simp [depth_def, toCode_node_of_mem_left hnodup ha]
lemma depth_node_of_mem_right [DecidableEq α] {l r : LeafBinaryTree α}
    (hnodup : (node l r).leaves.Nodup) {a : α} (ha : a ∈ r.leaves) :
    depth (node l r) a = depth r a + 1 := by
  simp [depth_def, toCode_node_of_mem_right hnodup ha]
lemma depth_map [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {t : LeafBinaryTree α} (ht : t.leaves.Nodup) (a : α) :
    depth (map f t) (f a) = depth t a := by
  simp [depth_def, toCode_map hf ht]
theorem length_toCode_le_numLeaves_sub_one [DecidableEq α] {t : LeafBinaryTree α}
    {a : α} (ha : a ∈ t.leaves) : (t.toCode a).length ≤ numLeaves t - 1 := by
  rw [← length_leaves t]
  exact t.length_le_leaves_length_sub_one (t.toCode_mem_codePairs ha)
theorem sum_one_div_pow_length_leaves_eq_one [DecidableEq α] {t : LeafBinaryTree α}
    (ht : t.leaves.Nodup) :
    (t.leaves.map (fun x ↦ (1 / 2 : ℝ) ^ (t.toCode x).length)).sum = 1 := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    have hnd := ht; rw [leaves_node, List.nodup_append] at hnd
    have hL : l.leaves.map (fun x ↦ (1 / 2 : ℝ) ^ ((node l r).toCode x).length) =
        l.leaves.map (fun x ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (l.toCode x).length) :=
      List.map_congr_left fun x hx ↦ by
        rw [toCode_node_of_mem_left ht hx, List.length_cons, pow_succ']
    have hR : r.leaves.map (fun x ↦ (1 / 2 : ℝ) ^ ((node l r).toCode x).length) =
        r.leaves.map (fun x ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r.toCode x).length) :=
      List.map_congr_left fun x hx ↦ by
        rw [toCode_node_of_mem_right ht hx, List.length_cons, pow_succ']
    rw [leaves_node, List.map_append, List.sum_append, hL, hR, List.sum_map_mul_left,
      List.sum_map_mul_left, ihl hnd.1, ihr hnd.2.1]
    norm_num
end BasicTree
section TreeCodeEquiv
theorem isOrderPreservingCode_toCode_of_pairwise_lt {S : Type*} [LinearOrder S]
    {t : LeafBinaryTree S} (hpw : t.leaves.Pairwise (· < ·)) (hmem : ∀ s : S, s ∈ t.leaves) :
    IsOrderPreservingCode t.toCode := by
  have hnd := hpw.nodup; rw [isOrderPreservingCode_iff_forall_prefix_lex]
  refine ⟨fun x y h ↦ toCode_prefix_imp_eq_on_leaves hnd (hmem x) (hmem y) h, fun x y hxy ↦ ?_⟩
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp (hmem x)
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp (hmem y)
  have hij : i < j := by
    by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hji
    · exact hxy.ne (hix.symm.trans hjy)
    · exact hxy.asymm (by rw [← hjy, ← hix]; exact List.pairwise_iff_getElem.mp hpw j i hj hi hji)
  rw [← hix, ← hjy]; exact toCode_lex_of_lt_idx hnd hi hj hij
/-- **Tree-to-code equivalence**: sorted frontier yields `IsOrderPreservingCode`. -/
theorem isOrderPreservingCode_toCode_of_leaves_sort {S : Type*} [Fintype S] [LinearOrder S]
    {t : LeafBinaryTree S} (ht : t.leaves = Finset.univ.sort (· ≤ ·)) :
    IsOrderPreservingCode t.toCode :=
  isOrderPreservingCode_toCode_of_pairwise_lt
    (by rw [ht]; exact (Finset.univ.sortedLT_sort).pairwise)
    fun s ↦ by rw [ht, Finset.mem_sort]; exact Finset.mem_univ s
theorem length_toCode_le_card_sub_one {S : Type*} [Fintype S] [LinearOrder S]
    {t : LeafBinaryTree S} (ht : t.leaves = Finset.univ.sort (· ≤ ·)) (s : S) :
    (t.toCode s).length ≤ Fintype.card S - 1 := by
  have hle := length_toCode_le_numLeaves_sub_one
    (by rw [ht, Finset.mem_sort]; exact Finset.mem_univ s)
  rwa [show numLeaves t = Fintype.card S by
    rw [← length_leaves t, ht, Finset.length_sort, Finset.card_univ]] at hle
/-- **Kraft's equality for full binary leaf trees**: $\sum_{s \in S} 2^{-|c_t(s)|} = 1$. -/
theorem sum_one_div_pow_length_toCode_eq_one {S : Type*} [Fintype S] [LinearOrder S]
    {t : LeafBinaryTree S} (ht : t.leaves = Finset.univ.sort (· ≤ ·)) :
    ∑ s : S, (1 / (2 : ℝ)) ^ (t.toCode s).length = 1 := by
  have hnd : t.leaves.Nodup := by rw [ht]; exact Finset.sort_nodup _ _
  rw [← show t.leaves.toFinset = Finset.univ by rw [ht, Finset.sort_toFinset],
    List.sum_toFinset _ hnd]; exact sum_one_div_pow_length_leaves_eq_one hnd
end TreeCodeEquiv
end LeafBinaryTree
lemma finset_univ_sort_fin (m : ℕ) :
    (Finset.univ : Finset (Fin m)).sort (· ≤ ·) = List.finRange m := by
  have hto : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [← hto, List.toFinset_sort (· ≤ ·) (List.nodup_finRange m),
    List.pairwise_iff_getElem (R := (· ≤ ·))]
  intro i j hi hj hij; simpa [Fin.le_def] using hij.le
namespace LeafBinaryTree
open _root_.InformationTheory.LeafBinaryTree
private lemma toCode_congr_decidable {α : Type*} (d₁ d₂ : DecidableEq α)
    (t : LeafBinaryTree α) (a : α) : @toCode α d₁ t a = @toCode α d₂ t a := by
  cases Subsingleton.elim d₁ d₂; rfl
theorem isOrderPreservingCode_toCode_of_leaves_finRange {m : ℕ} {t : LeafBinaryTree (Fin m)}
    (ht : t.leaves = List.finRange m) : IsOrderPreservingCode t.toCode := by
  have hα := isOrderPreservingCode_toCode_of_leaves_sort (ht.trans (finset_univ_sort_fin m).symm)
  rwa [← show @toCode (Fin m) LinearOrder.toDecidableEq t = @toCode (Fin m) inferInstance t from
    funext fun i ↦ toCode_congr_decidable _ _ t i]
theorem length_toCode_le_sub_one_fin {m : ℕ} {t : LeafBinaryTree (Fin m)}
    (ht : t.leaves = List.finRange m) (i : Fin m) : (t.toCode i).length ≤ m - 1 :=
  t.length_toCode_le_pred ht i
theorem sum_one_div_pow_length_toCode_eq_one_fin {m : ℕ} {t : LeafBinaryTree (Fin m)}
    (ht : t.leaves = List.finRange m) : ∑ i : Fin m, (1 / (2 : ℝ)) ^ (t.toCode i).length = 1 := by
  have hsum := sum_one_div_pow_length_toCode_eq_one (ht.trans (finset_univ_sort_fin m).symm)
  have hfun : (fun i : Fin m ↦ (1 / (2 : ℝ)) ^ (@toCode (Fin m)
      LinearOrder.toDecidableEq t i).length) =
      fun i : Fin m ↦ (1 / (2 : ℝ)) ^ (t.toCode i).length :=
    funext fun i ↦ by rw [toCode_congr_decidable LinearOrder.toDecidableEq inferInstance t i]
  rwa [hfun] at hsum
end LeafBinaryTree
end PaperLib.InformationTheory
end
section PrivateCompressionHelpers
open _root_.InformationTheory PaperLib.InformationTheory
private def lcp : List Bool → List Bool → List Bool
  | a :: u, b :: v => if a = b then a :: lcp u v else [] | _, _ => []

private lemma eq_append_of_lex_of_not_prefix :
    ∀ {u v : List Bool}, List.Lex (· < ·) u v → ¬ u <+: v →
      ∃ u' v', u = lcp u v ++ false :: u' ∧ v = lcp u v ++ true :: v'
  | [], _, _, hnp => False.elim (hnp List.nil_prefix)
  | _ :: _, [], hlex, _ => by cases hlex
  | a :: u, b :: v, hlex, hnp => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨u', v', hu, hv⟩ := eq_append_of_lex_of_not_prefix (List.lex_cons_iff.mp hlex)
        fun h ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      have hl : lcp (a :: u) (a :: v) = a :: lcp u v := by simp [lcp]
      exact ⟨u', v', by rw [hl, List.cons_append, ← hu], by rw [hl, List.cons_append, ← hv]⟩
    · cases hlex with
      | rel hlt => cases a <;> cases b <;> [exact False.elim (hab rfl);
          exact ⟨u, v, by simp [lcp], by simp [lcp]⟩; cases hlt; exact False.elim (hab rfl)]
      | cons _ => exact False.elim (hab rfl)

private lemma lex_sandwich_mem_prefix :
    ∀ {p u' v' w : List Bool}, List.Lex (· < ·) (p ++ false :: u') w →
      List.Lex (· < ·) w (p ++ true :: v') → ∃ b w', w = p ++ b :: w'
  | [], _, _, w, h1, _ => by cases w with | nil => cases h1 | cons b w' => exact ⟨b, w', rfl⟩
  | a :: p', _, _, w, h1, h2 => by
    cases w with | nil => cases h1 | cons c₀ w₀ =>
      simp only [List.cons_append] at h1 h2
      have hac : c₀ = a := by cases h1 with | cons _ => rfl | rel h1 =>
        cases h2 with | cons _ => rfl | rel h2 => exact False.elim (lt_asymm h1 h2)
      subst hac; obtain ⟨b, w', hw⟩ := lex_sandwich_mem_prefix
        (List.lex_cons_iff.mp h1) (List.lex_cons_iff.mp h2)
      exact ⟨b, w', by simp [hw]⟩

private lemma lex_append_cancel_left {α : Type*} {r : α → α → Prop} [Std.Irrefl r] :
    ∀ p {u v : List α}, List.Lex r (p ++ u) (p ++ v) ↔ List.Lex r u v
  | [], _, _ => Iff.rfl
  | _ :: p, _, _ => by
    simp only [List.cons_append, List.lex_cons_iff]; exact lex_append_cancel_left p
private lemma filter_neg_append_filter_of_pairwise {S : Type*} {R : S → S → Prop} (f : S → Bool) :
    ∀ {L : List S}, L.Pairwise R → (∀ ⦃x y : S⦄, x ∈ L → y ∈ L → R x y → f x ≤ f y) →
      L.filter (fun x ↦ !f x) ++ L.filter f = L
  | [], _, _ => rfl
  | a :: L, hpw, hmono => by
    have hL := (List.pairwise_cons.mp hpw).2; have ha := (List.pairwise_cons.mp hpw).1
    have ih := filter_neg_append_filter_of_pairwise f hL
      fun _ _ hx hy hxy ↦ hmono (by simp [hx]) (by simp [hy]) hxy
    by_cases hfa : f a = false
    · simp only [List.filter_cons, hfa, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, ih]
    · have hfa_true : f a = true := Bool.eq_true_of_not_eq_false hfa
      have hfy_true : ∀ y ∈ L, f y = true := fun y hy ↦
        Bool.eq_true_of_true_le (hfa_true ▸ hmono (by simp) (by simp [hy]) (ha y hy))
      have hf_neg : (a :: L).filter (fun x ↦ !f x) = [] := List.filter_eq_nil_iff.mpr fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hyL
        · simp [hfa_true]
        · simp [hfy_true y hyL]
      have hf_pos : (a :: L).filter f = a :: L := List.filter_eq_self.mpr fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hyL
        · exact hfa_true
        · exact hfy_true y hyL
      rw [hf_neg, hf_pos, List.nil_append]
private lemma sub_code_valid {S : Type*} [LT S] {c : S → List Bool} {L Lsub : List S}
    {p : List Bool} {b : Bool} (hsub_mem : ∀ x ∈ Lsub, x ∈ L)
    (hsub_eq : ∀ x ∈ Lsub, c x = (p ++ [b]) ++ (c x).drop (p.length + 1))
    (hpf : ∀ x ∈ L, ∀ y ∈ L, c x <+: c y → x = y)
    (hlex : ∀ x ∈ L, ∀ y ∈ L, x < y → List.Lex (· < ·) (c x) (c y)) :
    (∀ x ∈ Lsub, ∀ y ∈ Lsub, (c x).drop (p.length + 1) <+: (c y).drop (p.length + 1) → x = y) ∧
    (∀ x ∈ Lsub, ∀ y ∈ Lsub, x < y →
      List.Lex (· < ·) ((c x).drop (p.length + 1)) ((c y).drop (p.length + 1))) :=
  ⟨fun x hx y hy hpre ↦ hpf x (hsub_mem x hx) y (hsub_mem y hy)
      (by rw [hsub_eq x hx, hsub_eq y hy]; exact (List.prefix_append_right_inj _).mpr hpre),
   fun x hx y hy hxy ↦ by
     have hl := hlex x (hsub_mem x hx) y (hsub_mem y hy) hxy
     rwa [hsub_eq x hx, hsub_eq y hy, lex_append_cancel_left] at hl⟩
private def compressAux {S : Type*} [LinearOrder S] (c : S → List Bool)
    (L : List S) (hne : L ≠ []) (hpw : L.Pairwise (· < ·))
    (hpf : ∀ x ∈ L, ∀ y ∈ L, c x <+: c y → x = y)
    (hlex : ∀ x ∈ L, ∀ y ∈ L, x < y → List.Lex (· < ·) (c x) (c y)) :
    { t : LeafBinaryTree S // t.leaves = L ∧ ∀ x ∈ L, LeafBinaryTree.depth t x ≤ (c x).length } :=
  match L, hne, hpw, hpf, hlex with
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [a], _, _, _, _ => ⟨.leaf a, by simp, fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx; simp⟩
  | a :: b :: rest, _, hpw, hpf, hlex =>
    let sm := (a :: b :: rest).getLast (by simp)
    have hsm : sm ∈ a :: b :: rest := List.getLast_mem (by simp)
    have hlt : a < sm := (List.pairwise_cons.mp hpw).1 sm (by
      have h : (b :: rest).getLast (by simp) = sm := by simp [sm, List.getLast_cons]
      exact h ▸ List.getLast_mem (by simp))
    let p := lcp (c a) (c sm)
    have hp : ∃ u' v', c a = p ++ false :: u' ∧ c sm = p ++ true :: v' :=
      eq_append_of_lex_of_not_prefix (hlex a (by simp) sm hsm hlt)
        fun h ↦ hlt.ne (hpf a (by simp) sm hsm h)
    have hcommon : ∀ x ∈ a :: b :: rest, ∃ bx wx, c x = p ++ bx :: wx := fun x hx ↦ by
      rcases hp with ⟨u', v', hu', hv'⟩
      by_cases hxa : x = a; · subst hxa; exact ⟨false, u', hu'⟩
      by_cases hxm : x = sm; · subst hxm; exact ⟨true, v', hv'⟩
      have hx_dl : x ∈ (a :: b :: rest).dropLast := by
        have hx' := hx
        rw [← List.dropLast_append_getLast (show a :: b :: rest ≠ [] by simp),
          List.mem_append, List.mem_singleton] at hx'
        exact hx'.resolve_right hxm
      exact lex_sandwich_mem_prefix
        (hu' ▸ hlex a (by simp) x hx ((List.pairwise_cons.mp hpw).1 x (by simpa [hxa] using hx)))
        (hv' ▸ hlex x hx sm hsm (hpw.rel_dropLast_getLast hx_dl))
    let bit : S → Bool := fun x ↦ ((c x).drop p.length).headD false
    let cSub : S → List Bool := fun x ↦ (c x).drop (p.length + 1)
    have hmono : ∀ ⦃x y : S⦄, x ∈ a :: b :: rest → y ∈ a :: b :: rest → x < y → bit x ≤ bit y :=
      fun x y hx hy hxy ↦ by
        obtain ⟨bx, _, hcx⟩ := hcommon x hx; obtain ⟨by', _, hcy⟩ := hcommon y hy
        have hl := hlex x hx y hy hxy; rw [hcx, hcy, lex_append_cancel_left] at hl
        rw [show bit x = bx by simp [bit, hcx], show bit y = by' by simp [bit, hcy]]
        cases hl with | cons _ => exact le_rfl | rel h => exact le_of_lt h
    let Ll := (a :: b :: rest).filter (fun x ↦ !bit x)
    let Lr := (a :: b :: rest).filter bit
    have hsp : Ll ++ Lr = a :: b :: rest := filter_neg_append_filter_of_pairwise bit hpw hmono
    have hneL : Ll ≠ [] := @List.ne_nil_of_mem _ a Ll
      (List.mem_filter.mpr ⟨List.Mem.head _, by obtain ⟨_, _, hu', _⟩ := hp; simp [bit, hu']⟩)
    have hneR : Lr ≠ [] := @List.ne_nil_of_mem _ sm Lr
      (List.mem_filter.mpr ⟨hsm, by obtain ⟨_, _, _, hv'⟩ := hp; simp [bit, hv']⟩)
    have hlen_sum : Ll.length + Lr.length = (a :: b :: rest).length := by
      rw [← List.length_append, hsp]
    have hl_lt : Ll.length < (a :: b :: rest).length :=
      have := List.length_pos_iff.mpr hneR; by omega
    have hr_lt : Lr.length < (a :: b :: rest).length :=
      have := List.length_pos_iff.mpr hneL; by omega
    have hc_eq : ∀ x ∈ a :: b :: rest, c x = (p ++ [bit x]) ++ cSub x := fun x hx ↦ by
      obtain ⟨bx, wx, hcx⟩ := hcommon x hx
      rw [show bit x = bx by simp [bit, hcx], show cSub x = wx by simp [cSub, hcx],
        hcx, List.append_assoc, List.singleton_append]
    have hvl := sub_code_valid (L := a :: b :: rest) (Lsub := Ll) (b := false)
      (fun x hx ↦ (List.mem_filter.mp hx).1) (fun x hx ↦ by
        have h := List.mem_filter.mp hx; have hb : bit x = false := by simpa using h.2
        simpa [hb] using hc_eq x h.1) hpf hlex
    have hvr := sub_code_valid (L := a :: b :: rest) (Lsub := Lr) (b := true)
      (fun x hx ↦ (List.mem_filter.mp hx).1)
      (fun x hx ↦ by have h := List.mem_filter.mp hx; simpa [h.2] using hc_eq x h.1) hpf hlex
    let rL := compressAux cSub Ll hneL (hpw.filter _) hvl.1 hvl.2
    let rR := compressAux cSub Lr hneR (hpw.filter _) hvr.1 hvr.2
    have hlv : (LeafBinaryTree.node rL.1 rR.1).leaves = a :: b :: rest := by
      rw [LeafBinaryTree.leaves_node, rL.2.1, rR.2.1, hsp]
    ⟨.node rL.1 rR.1, hlv, fun x hx ↦ by
      obtain ⟨_, wx, hcx⟩ := hcommon x hx
      have hsub : (cSub x).length + 1 ≤ (c x).length := by
        have hw : cSub x = wx := by simp [cSub, hcx]
        rw [hcx, hw, List.length_append, List.length_cons]; omega
      have hlr : x ∈ Ll ∨ x ∈ Lr := by have h := hx; rw [← hsp, List.mem_append] at h; exact h
      rcases hlr with h | h
      · rw [LeafBinaryTree.depth_node_of_mem_left (hlv ▸ hpw.nodup) (rL.2.1.symm ▸ h)]
        exact Nat.le_trans (Nat.add_le_add_right (rL.2.2 x h) 1) hsub
      · rw [LeafBinaryTree.depth_node_of_mem_right (hlv ▸ hpw.nodup) (rR.2.1.symm ▸ h)]
        exact Nat.le_trans (Nat.add_le_add_right (rR.2.2 x h) 1) hsub⟩
termination_by L.length
decreasing_by
  · exact hl_lt
  · exact hr_lt
end PrivateCompressionHelpers
public section
namespace PaperLib.InformationTheory
open _root_.InformationTheory
namespace LeafBinaryTree
open _root_.InformationTheory.LeafBinaryTree
/-- Unary-prefix compression of an alphabetic code `c` along any nonempty strictly increasing
list `L`, yielding `t` with `t.leaves = L` and `t.depth x ≤ (c x).length`. -/
def compressOfList {S : Type*} [LinearOrder S] (c : S → List Bool) (L : List S)
    (hL_ne : L ≠ []) (hL_sorted : L.Pairwise (· < ·))
    (hpf : ∀ x ∈ L, ∀ y ∈ L, c x <+: c y → x = y)
    (hlex : ∀ x ∈ L, ∀ y ∈ L, x < y → List.Lex (· < ·) (c x) (c y)) : LeafBinaryTree S :=
  (compressAux c L hL_ne hL_sorted hpf hlex).1
@[simp] lemma leaves_compressOfList {S : Type*} [LinearOrder S] (c : S → List Bool) (L : List S)
    (hL_ne : L ≠ []) (hL_sorted : L.Pairwise (· < ·))
    (hpf : ∀ x ∈ L, ∀ y ∈ L, c x <+: c y → x = y)
    (hlex : ∀ x ∈ L, ∀ y ∈ L, x < y → List.Lex (· < ·) (c x) (c y)) :
    (compressOfList c L hL_ne hL_sorted hpf hlex).leaves = L := by
  dsimp [compressOfList]; exact (compressAux c L hL_ne hL_sorted hpf hlex).2.1
theorem depth_compressOfList_le {S : Type*} [LinearOrder S] (c : S → List Bool) (L : List S)
    (hL_ne : L ≠ []) (hL_sorted : L.Pairwise (· < ·))
    (hpf : ∀ x ∈ L, ∀ y ∈ L, c x <+: c y → x = y)
    (hlex : ∀ x ∈ L, ∀ y ∈ L, x < y → List.Lex (· < ·) (c x) (c y)) {x : S} (hx : x ∈ L) :
    depth (compressOfList c L hL_ne hL_sorted hpf hlex) x ≤ (c x).length := by
  dsimp [compressOfList]; exact (compressAux c L hL_ne hL_sorted hpf hlex).2.2 x hx
/-- **Unary prefix compression of any binary alphabetic code**. -/
def compressOfAlphabetic {S : Type*} [Fintype S] [Nonempty S] [LinearOrder S]
    (c : S → List Bool) (hc : IsOrderPreservingCode c) : LeafBinaryTree S :=
  compressOfList c (Finset.univ.sort (· ≤ ·)) (by
      intro hnil; obtain ⟨s⟩ := ‹Nonempty S›
      have hs : s ∈ (Finset.univ : Finset S).sort (· ≤ ·) := by simp
      rw [hnil] at hs; simp at hs)
    (Finset.univ.sortedLT_sort).pairwise
    (fun x _ y _ hpref ↦ isPrefixFreeCode_iff_forall_prefix.mp hc.isPrefixFreeCode x y hpref)
    (fun x _ y _ hxy ↦ hc.lex_lt hxy)
end LeafBinaryTree
end PaperLib.InformationTheory
end
public section
namespace PaperLib.InformationTheory
open _root_.InformationTheory
namespace LeafBinaryTree
open _root_.InformationTheory.LeafBinaryTree
section PrefixCompressionAPIs
@[simp] lemma leaves_compressOfAlphabetic {S : Type*} [Fintype S] [Nonempty S] [LinearOrder S]
    (c : S → List Bool) (hc : IsOrderPreservingCode c) :
    (compressOfAlphabetic c hc).leaves = Finset.univ.sort (· ≤ ·) := by
  dsimp [compressOfAlphabetic]; exact leaves_compressOfList _ _ _ _ _ _
lemma leaves_compressOfAlphabetic_fin {m : ℕ} (hm : 0 < m) (c : Fin m → List Bool)
    (hc : IsOrderPreservingCode c) :
    (@compressOfAlphabetic (Fin m) _ (Fin.pos_iff_nonempty.mp hm) _ c hc).leaves =
      List.finRange m := by
  rw [@leaves_compressOfAlphabetic (Fin m) _ (Fin.pos_iff_nonempty.mp hm), finset_univ_sort_fin]
theorem isOrderPreservingCode_compressOfAlphabetic {S : Type*} [Fintype S] [Nonempty S]
    [LinearOrder S] (c : S → List Bool) (hc : IsOrderPreservingCode c) :
    IsOrderPreservingCode (compressOfAlphabetic c hc).toCode :=
  isOrderPreservingCode_toCode_of_leaves_sort (leaves_compressOfAlphabetic c hc)
theorem length_toCode_compressOfAlphabetic_le {S : Type*} [Fintype S] [Nonempty S]
    [LinearOrder S] (c : S → List Bool) (hc : IsOrderPreservingCode c) (s : S) :
    ((compressOfAlphabetic c hc).toCode s).length ≤ min (c s).length (Fintype.card S - 1) := by
  refine le_min ?_ (length_toCode_le_card_sub_one (leaves_compressOfAlphabetic c hc) s)
  dsimp [compressOfAlphabetic]; exact depth_compressOfList_le _ _ _ _ _ _ (by simp)
theorem expectedCodeLength_compressOfAlphabetic_le {S : Type*} [Fintype S] [Nonempty S]
    [LinearOrder S] (c : S → List Bool) (hc : IsOrderPreservingCode c) (φ : PMF S) :
    expectedCodeLength φ (fun s ↦ ((compressOfAlphabetic c hc).toCode s).length) ≤
      expectedCodeLength φ (fun s ↦ (c s).length) := by
  simp only [expectedCodeLength_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact_mod_cast (length_toCode_compressOfAlphabetic_le c hc s).trans (min_le_left _ _)
theorem length_toCode_compressOfAlphabetic_eq_iff {S : Type*} [Fintype S] [Nonempty S]
    [LinearOrder S] (c : S → List Bool) (hc : IsOrderPreservingCode c) :
    (∀ s : S, ((compressOfAlphabetic c hc).toCode s).length = (c s).length) ↔
      ∑ s : S, (1 / (2 : ℝ)) ^ (c s).length = 1 := by
  let t := compressOfAlphabetic c hc
  have hkt := sum_one_div_pow_length_toCode_eq_one (leaves_compressOfAlphabetic c hc)
  constructor
  · intro heq; exact (Finset.sum_congr rfl fun s _ ↦ by rw [heq s]).trans hkt
  · intro hkc s
    have hle : ∀ x : S, (1 / (2 : ℝ)) ^ (c x).length ≤ (1 / (2 : ℝ)) ^ (t.toCode x).length :=
      fun x ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((length_toCode_compressOfAlphabetic_le c hc x).trans (min_le_left _ _))
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun x _ ↦ sub_nonneg.mpr (hle x))).mp
      (by rw [Finset.sum_sub_distrib, hkc, hkt, sub_self]) s (Finset.mem_univ s)
    have hpe : (1 / (2 : ℝ)) ^ (c s).length = (1 / (2 : ℝ)) ^ (t.toCode s).length := by linarith
    have hl := (length_toCode_compressOfAlphabetic_le c hc s).trans (min_le_left _ _)
    by_contra hne
    have hlt := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (lt_of_le_of_ne hl hne)
    linarith
end PrefixCompressionAPIs
section Pruning
/-- Prune all `Sum.inr` dummy leaves from a `LeafBinaryTree (α ⊕ β)`, collapsing unary nodes. -/
@[expose] def prune {α β : Type*} : LeafBinaryTree (α ⊕ β) → Option (LeafBinaryTree α)
  | leaf (Sum.inl a) => some (leaf a) | leaf (Sum.inr _) => none
  | node l r => match prune l, prune r with
      | some l', some r' => some (node l' r') | some l', none => some l'
      | none, some r' => some r' | none, none => none
@[simp, grind =] lemma prune_leaf_inl {α β : Type*} (a : α) :
    prune (leaf (Sum.inl a : α ⊕ β)) = some (leaf a) := rfl
@[simp, grind =] lemma prune_leaf_inr {α β : Type*} (b : β) :
    prune (leaf (Sum.inr b : α ⊕ β)) = none := rfl
@[simp, grind =] lemma prune_node {α β : Type*} (l r : LeafBinaryTree (α ⊕ β)) :
    prune (node l r) = match prune l, prune r with
      | some l', some r' => some (node l' r') | some l', none => some l'
      | none, some r' => some r' | none, none => none := rfl
lemma isSome_prune_iff {α β : Type*} (t : LeafBinaryTree (α ⊕ β)) :
    (prune t).isSome ↔ ∃ a : α, Sum.inl a ∈ t.leaves := by
  induction t with
  | leaf x => rcases x with a | b <;> simp
  | node l r ihl ihr =>
    simp only [prune_node, leaves_node, List.mem_append]
    cases hl : prune l <;> cases hr : prune r
    · have hl' : ¬ ∃ a, Sum.inl a ∈ l.leaves := by rw [← ihl, hl]; simp
      have hr' : ¬ ∃ a, Sum.inl a ∈ r.leaves := by rw [← ihr, hr]; simp
      dsimp only; simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_or]
      exact fun a ↦ ⟨fun h ↦ hl' ⟨a, h⟩, fun h ↦ hr' ⟨a, h⟩⟩
    · obtain ⟨a, ha⟩ : ∃ a, Sum.inl a ∈ r.leaves := by rw [← ihr, hr]; simp
      simp only [Option.isSome_some, true_iff]; exact ⟨a, .inr ha⟩
    · obtain ⟨a, ha⟩ : ∃ a, Sum.inl a ∈ l.leaves := by rw [← ihl, hl]; simp
      simp only [Option.isSome_some, true_iff]; exact ⟨a, .inl ha⟩
    · obtain ⟨a, ha⟩ : ∃ a, Sum.inl a ∈ l.leaves := by rw [← ihl, hl]; simp
      simp only [Option.isSome_some, true_iff]; exact ⟨a, .inl ha⟩
lemma prune_eq_none_iff {α β : Type*} (t : LeafBinaryTree (α ⊕ β)) :
    prune t = none ↔ ∀ a : α, Sum.inl a ∉ t.leaves := by
  rw [← Option.not_isSome_iff_eq_none, isSome_prune_iff]; push Not; rfl
private lemma filterMap_eq_nil_of_prune_none {α β : Type*} {t : LeafBinaryTree (α ⊕ β)}
    (ht : prune t = none) : t.leaves.filterMap (Sum.elim some fun _ ↦ none) = [] :=
  List.filterMap_eq_nil_iff.mpr fun x hx ↦ by
    rcases x with a | b
    · exact False.elim (((prune_eq_none_iff t).mp ht) a hx)
    · rfl
lemma leaves_prune {α β : Type*} {t : LeafBinaryTree (α ⊕ β)} {t' : LeafBinaryTree α}
    (ht' : prune t = some t') : t'.leaves = t.leaves.filterMap (Sum.elim some fun _ ↦ none) := by
  induction t generalizing t' with
  | leaf x => rcases x with a | b <;> [simp only [prune_leaf_inl, Option.some.injEq] at ht';
      simp at ht']; subst ht'; simp
  | node l r ihl ihr =>
    simp only [prune_node] at ht'
    cases hl : prune l <;> cases hr : prune r <;> simp only [hl, hr, Option.some.injEq] at ht'
    · simp at ht'
    · subst ht'
      simp [leaves_node, List.filterMap_append, filterMap_eq_nil_of_prune_none hl, ihr hr]
    · subst ht'
      simp [leaves_node, List.filterMap_append, filterMap_eq_nil_of_prune_none hr, ihl hl]
    · subst ht'; simp [leaves_node, List.filterMap_append, ihl hl, ihr hr]
lemma leaves_prune_nodup {α β : Type*} {t : LeafBinaryTree (α ⊕ β)} {t' : LeafBinaryTree α}
    (ht : t.leaves.Nodup) (ht' : prune t = some t') : t'.leaves.Nodup := by
  rw [leaves_prune ht']; refine ht.filterMap fun x y a hx hy ↦ ?_
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Option.mem_def, Option.some.injEq, reduceCtorEq] at hx hy
  exact congrArg Sum.inl (hx.trans hy.symm)
theorem toCode_prune_length_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : LeafBinaryTree (α ⊕ β)} {t' : LeafBinaryTree α} (ht : t.leaves.Nodup)
    (ht' : prune t = some t') {a : α} (ha : Sum.inl a ∈ t.leaves) :
    (t'.toCode a).length ≤ (t.toCode (Sum.inl a)).length := by
  induction t generalizing t' with
  | leaf x => rcases x with b | b <;> [simp only [prune_leaf_inl, Option.some.injEq] at ht';
      simp at ht']; subst ht'; simp
  | node l r ihl ihr =>
    have hnd := ht; rw [leaves_node, List.nodup_append] at hnd
    have hnd' := leaves_prune_nodup ht ht'
    rw [leaves_node, List.mem_append] at ha; simp only [prune_node] at ht'
    rcases ha with hal | har
    · obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp ((isSome_prune_iff l).mpr ⟨a, hal⟩)
      have hal' : a ∈ l'.leaves := by rw [leaves_prune hl', List.mem_filterMap]; exact ⟨_, hal, rfl⟩
      rw [toCode_node_of_mem_left ht hal, List.length_cons]
      cases hr : prune r <;> simp only [hl', hr, Option.some.injEq] at ht' <;> subst ht'
      · exact Nat.le_trans (ihl hnd.1 hl' hal) (Nat.le_succ _)
      · rw [toCode_node_of_mem_left hnd' hal', List.length_cons]
        exact Nat.add_le_add_right (ihl hnd.1 hl' hal) 1
    · obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp ((isSome_prune_iff r).mpr ⟨a, har⟩)
      have har' : a ∈ r'.leaves := by rw [leaves_prune hr', List.mem_filterMap]; exact ⟨_, har, rfl⟩
      rw [toCode_node_of_mem_right ht har, List.length_cons]
      cases hl : prune l <;> simp only [hl, hr', Option.some.injEq] at ht' <;> subst ht'
      · exact Nat.le_trans (ihr hnd.2.1 hr' har) (Nat.le_succ _)
      · rw [toCode_node_of_mem_right hnd' har', List.length_cons]
        exact Nat.add_le_add_right (ihr hnd.2.1 hr' har) 1
theorem depth_prune_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : LeafBinaryTree (α ⊕ β)} {t' : LeafBinaryTree α} (ht : t.leaves.Nodup)
    (ht' : prune t = some t') {a : α} (ha : Sum.inl a ∈ t.leaves) :
    depth t' a ≤ depth t (Sum.inl a) := toCode_prune_length_le ht ht' ha
end Pruning
end LeafBinaryTree
section BoundaryAndAlternatingPruning
/-- Left dummy-boundary bonus $\beta_L(L)$: `φ (j + 1)` if `L` begins with `Sum.inr j`, else `0`. -/
@[expose] def leftBoundaryBonus {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ)
    (L : List (Fin m ⊕ Fin (m - 1))) : ℝ :=
  match L.head? with | some (Sum.inr j) => φ ⟨j.1 + 1, by omega⟩ | _ => 0
/-- Right dummy-boundary bonus $\beta_R(L)$: `φ j` if `L` ends with `Sum.inr j`, else `0`. -/
@[expose] def rightBoundaryBonus {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ)
    (L : List (Fin m ⊕ Fin (m - 1))) : ℝ :=
  match L.getLast? with | some (Sum.inr j) => φ ⟨j.1, by omega⟩ | _ => 0
private lemma getElem_altFrontier {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : k < 2 * m - 1) :
    (altFrontier m)[k]'(by rw [length_altFrontier]; exact hk) =
      (altSumEquiv m hm).symm ⟨k, hk⟩ := by simp [altFrontier_pos hm]
@[simp] lemma leftBoundaryBonus_altFrontier {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) :
    leftBoundaryBonus hm φ (altFrontier m) = 0 := by
  have h2m : 0 < (altFrontier m).length := by rw [length_altFrontier]; omega
  rw [leftBoundaryBonus, List.head?_eq_getElem?, List.getElem?_eq_getElem h2m,
    getElem_altFrontier hm 0 (by omega)]
  rw [show (⟨0, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * 0, by omega⟩ from rfl,
    altSumEquiv_symm_even m hm ⟨0, hm⟩]
@[simp] lemma rightBoundaryBonus_altFrontier {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) :
    rightBoundaryBonus hm φ (altFrontier m) = 0 := by
  have hlen : 2 * m - 2 < (altFrontier m).length := by rw [length_altFrontier]; omega
  rw [rightBoundaryBonus, List.getLast?_eq_getElem?,
    show (altFrontier m).length - 1 = 2 * m - 2 by rw [length_altFrontier]; omega,
    List.getElem?_eq_getElem hlen, getElem_altFrontier hm (2 * m - 2) (by omega),
    show (⟨2 * m - 2, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * (m - 1), by omega⟩ from
      Fin.ext (by dsimp; omega), altSumEquiv_symm_even m hm ⟨m - 1, by omega⟩]
private lemma getElem_slice {m : ℕ} (hm : 0 < m) {p q k : ℕ} (hk : p + k < q)
    (hq : q ≤ 2 * m - 1) : (((altFrontier m).take q).drop p)[k]'(by
      simp [length_altFrontier, Nat.min_eq_left hq]; omega) =
      (altSumEquiv m hm).symm ⟨p + k, by omega⟩ := by
  simp only [List.getElem_drop, List.getElem_take]; exact getElem_altFrontier hm (p + k) (by omega)
private lemma mem_slice_iff {m : ℕ} (hm : 0 < m) {p q : ℕ} (hq : q ≤ 2 * m - 1)
    (x : Fin m ⊕ Fin (m - 1)) : x ∈ ((altFrontier m).take q).drop p ↔
      p ≤ (altSumEquiv m hm x).1 ∧ (altSumEquiv m hm x).1 < q := by
  have hlen : (((altFrontier m).take q).drop p).length = q - p := by
    simp [length_altFrontier, Nat.min_eq_left hq]
  rw [List.mem_iff_getElem]; constructor
  · rintro ⟨idx, hidx, rfl⟩; have hidx' : idx < q - p := hlen ▸ hidx
    rw [getElem_slice hm (by omega) hq, Equiv.apply_symm_apply]; dsimp; omega
  · rintro ⟨h1, h2⟩; refine ⟨(altSumEquiv m hm x).1 - p, by rw [hlen]; omega, ?_⟩
    rw [getElem_slice hm (by omega) hq,
      show (⟨p + ((altSumEquiv m hm x).1 - p), by omega⟩ : Fin (2 * m - 1)) =
        altSumEquiv m hm x from Fin.ext (by dsimp; omega), (altSumEquiv m hm).symm_apply_apply]
private lemma mem_slice_inl {m : ℕ} (hm : 0 < m) {p q : ℕ} (hq : q ≤ 2 * m - 1)
    {L : List (Fin m ⊕ Fin (m - 1))} (hL : L = ((altFrontier m).take q).drop p)
    (i : Fin m) (h1 : p ≤ 2 * i.1) (h2 : 2 * i.1 < q) : Sum.inl i ∈ L := by
  rw [hL, mem_slice_iff hm hq]; simp only [altSumEquiv_inl, Fin.val_mk]; omega
private lemma leftBoundaryBonus_slice {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ 2 * m - 1) : leftBoundaryBonus hm φ (((altFrontier m).take q).drop p) =
      if p % 2 = 1 then φ ⟨(p + 1) / 2, by omega⟩ else 0 := by
  have hlen : 0 < (((altFrontier m).take q).drop p).length := by
    simp [length_altFrontier, Nat.min_eq_left hq]; omega
  rw [leftBoundaryBonus, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen,
    getElem_slice hm (by omega) hq]
  by_cases hp : p % 2 = 1
  · rw [show (⟨p + 0, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * (p / 2) + 1, by omega⟩ from
      Fin.ext (by dsimp; omega), altSumEquiv_symm_odd m hm ⟨p / 2, by omega⟩]
    simp only [hp, ↓reduceIte]; exact congrArg φ (Fin.ext (by dsimp; omega))
  · rw [show (⟨p + 0, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * (p / 2), by omega⟩ from
      Fin.ext (by dsimp; omega), altSumEquiv_symm_even m hm ⟨p / 2, by omega⟩]; simp [hp]
private lemma rightBoundaryBonus_slice {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ 2 * m - 1) : rightBoundaryBonus hm φ (((altFrontier m).take q).drop p) =
      if q % 2 = 0 then φ ⟨(q - 1) / 2, by omega⟩ else 0 := by
  have hlen : (((altFrontier m).take q).drop p).length = q - p := by
    simp [length_altFrontier, Nat.min_eq_left hq]
  rw [rightBoundaryBonus, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
    getElem_slice hm (by omega) hq]
  by_cases hq2 : q % 2 = 0
  · rw [show (⟨p + ((((altFrontier m).take q).drop p).length - 1), by omega⟩ : Fin (2 * m - 1)) =
      ⟨2 * ((q - 1) / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      altSumEquiv_symm_odd m hm ⟨(q - 1) / 2, by omega⟩]; simp [hq2]
  · rw [show (⟨p + ((((altFrontier m).take q).drop p).length - 1), by omega⟩ : Fin (2 * m - 1)) =
      ⟨2 * ((q - 1) / 2), by omega⟩ from Fin.ext (by dsimp; omega),
      altSumEquiv_symm_even m hm ⟨(q - 1) / 2, by omega⟩]; simp [hq2]
private lemma slice_finRange_append {m a k b : ℕ} (hak : a ≤ k + 1) (hkb : k + 1 ≤ b + 1) :
    ((List.finRange m).take (k + 1)).drop a ++ ((List.finRange m).take (b + 1)).drop (k + 1) =
      ((List.finRange m).take (b + 1)).drop a := by
  rw [← List.take_append_drop (k + 1 - a) (((List.finRange m).take (b + 1)).drop a),
    List.take_drop, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
    show a + (k + 1 - a) = k + 1 from by omega]
private lemma mem_finRange_slice_iff {m a b : ℕ} (hb : b < m) (i : Fin m) :
    i ∈ ((List.finRange m).take (b + 1)).drop a ↔ a ≤ i.1 ∧ i.1 ≤ b := by
  have hlen : (((List.finRange m).take (b + 1)).drop a).length = b + 1 - a := by
    simp [Nat.min_eq_left (by omega : b + 1 ≤ m)]
  rw [List.mem_iff_getElem]; constructor
  · rintro ⟨idx, hidx, rfl⟩; have hidx' : idx < b + 1 - a := hlen ▸ hidx
    simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
  · rintro ⟨h1, h2⟩; refine ⟨i.1 - a, by rw [hlen]; omega, ?_⟩
    ext
    simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
private lemma leaf_eq_inr_of_slice {m p mid : ℕ} (hm : 0 < m) (hp : p % 2 = 1) (hmid : mid = p + 1)
    (hmid_le : mid ≤ 2 * m - 1) (U : LeafBinaryTree (Fin m ⊕ Fin (m - 1)))
    (hU : U.leaves = ((altFrontier m).take mid).drop p) :
    U = .leaf (Sum.inr ⟨p / 2, by omega⟩) := by
  have hlen1 : U.leaves.length = 1 := by
    have h := congrArg List.length hU
    rw [List.length_drop, List.length_take, length_altFrontier, Nat.min_eq_left hmid_le, hmid] at h
    omega
  cases U with
  | leaf y =>
    have h0 := congrArg (fun l ↦ l[0]?) hU
    have hlen : 0 < (((altFrontier m).take mid).drop p).length := by
      simp [length_altFrontier, hmid]; omega
    rw [LeafBinaryTree.leaves_leaf, List.getElem?_cons_zero, List.getElem?_eq_getElem hlen,
      getElem_slice hm (by omega) hmid_le, show (⟨p + 0, by omega⟩ : Fin (2 * m - 1)) =
        ⟨2 * (p / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      altSumEquiv_symm_odd m hm ⟨p / 2, by omega⟩] at h0
    rw [Option.some.inj h0]
  | node ll lr =>
    have := LeafBinaryTree.length_leaves_pos ll; have := LeafBinaryTree.length_leaves_pos lr
    simp only [LeafBinaryTree.leaves_node, List.length_append] at hlen1; omega
private abbrev segSum {m : ℕ} (a b : ℕ) (f : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, if a ≤ i.1 ∧ i.1 ≤ b then f i else 0
private abbrev minSeg {m : ℕ} (a b : ℕ) (φ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin (m - 1), if a ≤ j.1 ∧ j.1 < b then
    min (φ ⟨j.1, by omega⟩) (φ ⟨j.1 + 1, by omega⟩) else 0
private lemma dummy_branch_saving {m : ℕ} (φ : Fin m → ℝ) (hφ : ∀ i, 0 ≤ φ i)
    (a b : ℕ) (k : Fin m) (hk : a ≤ k.1 ∧ k.1 ≤ b) (dU dS dP : Fin m → ℕ)
    (hd : ∀ i : Fin m, a ≤ i.1 → i.1 ≤ b → dU i = dS i + 1)
    (extra minSum other : ℝ) (hextra : extra = φ k)
    (hsub : minSum + other ≤ segSum a b (fun i ↦ φ i * ((dS i : ℝ) - (dP i : ℝ)))) :
    extra + minSum + other ≤ segSum a b (fun i ↦ φ i * ((dU i : ℝ) - (dP i : ℝ))) := by
  let g : Fin m → ℝ := fun i ↦ if a ≤ i.1 ∧ i.1 ≤ b then φ i else 0
  have hphi_le : φ k ≤ ∑ i : Fin m, g i := by
    rw [← show g k = φ k by simp [g, hk]]
    refine Finset.single_le_sum (f := g) (fun i _ ↦ ?_) (Finset.mem_univ k)
    dsimp [g]; split_ifs
    · exact hφ i
    · exact le_rfl
  have hsum : segSum a b (fun i ↦ φ i * ((dU i : ℝ) - (dP i : ℝ))) =
      (∑ i : Fin m, g i) + segSum a b (fun i ↦ φ i * ((dS i : ℝ) - (dP i : ℝ))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g]; split_ifs with hi
    · rw [hd i hi.1 hi.2]; push_cast; ring
    · ring
  rw [hextra, hsum]; linarith
private lemma min_sum_split {m a k b : ℕ} (hm : 0 < m) (hak : a ≤ k) (hkb : k < b)
    (hk_lt : k < m - 1) (φ : Fin m → ℝ) : minSeg a b φ =
      minSeg a k φ + min (φ ⟨k, by omega⟩) (φ ⟨k + 1, by omega⟩) + minSeg (k + 1) b φ := by
  let jk : Fin (m - 1) := ⟨k, hk_lt⟩
  have hadd := Finset.add_sum_erase Finset.univ
    (fun j : Fin (m - 1) ↦ if a ≤ j.1 ∧ j.1 < b then
      min (φ ⟨j.1, by omega⟩) (φ ⟨j.1 + 1, by omega⟩) else 0) (Finset.mem_univ jk)
  have hjk_val : (if a ≤ jk.1 ∧ jk.1 < b then
      min (φ ⟨jk.1, by omega⟩) (φ ⟨jk.1 + 1, by omega⟩) else 0) =
      min (φ ⟨k, by omega⟩) (φ ⟨k + 1, by omega⟩) := by simp [jk, hak, hkb]
  have hjk0 : (if a ≤ jk.1 ∧ jk.1 < k then
      min (φ ⟨jk.1, by omega⟩) (φ ⟨jk.1 + 1, by omega⟩) else 0) +
      (if k + 1 ≤ jk.1 ∧ jk.1 < b then
      min (φ ⟨jk.1, by omega⟩) (φ ⟨jk.1 + 1, by omega⟩) else 0) = 0 := by
    dsimp [jk]; split_ifs <;> first | omega | ring
  have hrest : (∑ j ∈ Finset.univ.erase jk, if a ≤ j.1 ∧ j.1 < b then
        min (φ ⟨j.1, by omega⟩) (φ ⟨j.1 + 1, by omega⟩) else 0) =
      minSeg a k φ + minSeg (k + 1) b φ := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk), hjk0,
      zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    split_ifs <;> first | omega | ring
  linarith
private lemma slice_depth_split {m a k b : ℕ} (hak : a ≤ k) (hkb : k < b) (φ : Fin m → ℝ)
    (dU dU' dL dR dL' dR' : Fin m → ℕ)
    (hL : ∀ i : Fin m, a ≤ i.1 → i.1 ≤ k → dU i = dL i + 1)
    (hR : ∀ i : Fin m, k + 1 ≤ i.1 → i.1 ≤ b → dU i = dR i + 1)
    (hL' : ∀ i : Fin m, a ≤ i.1 → i.1 ≤ k → dU' i = dL' i + 1)
    (hR' : ∀ i : Fin m, k + 1 ≤ i.1 → i.1 ≤ b → dU' i = dR' i + 1) :
    segSum a b (fun i ↦ φ i * ((dU i : ℝ) - (dU' i : ℝ))) =
      segSum a k (fun i ↦ φ i * ((dL i : ℝ) - (dL' i : ℝ))) +
      segSum (k + 1) b (fun i ↦ φ i * ((dR i : ℝ) - (dR' i : ℝ))) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [segSum]
  by_cases ha : a ≤ i.1 <;> by_cases hb : i.1 ≤ b <;> by_cases hk : i.1 ≤ k <;> try omega
  · have hnk : ¬ (k + 1 ≤ i.1) := by omega
    simp only [ha, hb, hk, hnk, and_true, ↓reduceIte, add_zero, hL i ha hk, hL' i ha hk]
    push_cast; ring
  · have hk1 : k + 1 ≤ i.1 := by omega
    simp only [ha, hb, hk, hk1, and_true, and_false, ↓reduceIte, hR i hk1 hb, hR' i hk1 hb]
    push_cast; ring
  · simp only [hb, hk, and_false, ↓reduceIte, add_zero]
  · simp only [ha, show ¬ (k + 1 ≤ i.1) from by omega, false_and, ↓reduceIte, add_zero]
private lemma boundary_prune_saving_slice {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ)
    (hφ : ∀ i, 0 ≤ φ i) :
    ∀ (U : LeafBinaryTree (Fin m ⊕ Fin (m - 1))) (p q : ℕ),
      p < q → q ≤ 2 * m - 1 → (p + 1) / 2 ≤ (q - 1) / 2 →
      U.leaves = ((altFrontier m).take q).drop p →
      ∃ U' : LeafBinaryTree (Fin m), LeafBinaryTree.prune U = some U' ∧
        U'.leaves = ((List.finRange m).take ((q - 1) / 2 + 1)).drop ((p + 1) / 2) ∧
        (∀ i : Fin m, (p + 1) / 2 ≤ i.1 → i.1 ≤ (q - 1) / 2 →
          LeafBinaryTree.depth U' i ≤ LeafBinaryTree.depth U (Sum.inl i)) ∧
        leftBoundaryBonus hm φ U.leaves + minSeg ((p + 1) / 2) ((q - 1) / 2) φ +
            rightBoundaryBonus hm φ U.leaves ≤
          segSum ((p + 1) / 2) ((q - 1) / 2)
            (fun i ↦ φ i * ((LeafBinaryTree.depth U (Sum.inl i) : ℝ) -
              (LeafBinaryTree.depth U' i : ℝ)))
  | .leaf x, p, q, hpq, hq, hreal, hU => by
    have hq1 : q = p + 1 := by
      have h := congrArg List.length hU
      rw [LeafBinaryTree.leaves_leaf, List.length_singleton, List.length_drop, List.length_take,
        length_altFrontier, Nat.min_eq_left hq] at h; omega
    have hx_eq : x = Sum.inl ⟨(p + 1) / 2, by omega⟩ := by
      have h0 := congrArg (fun l ↦ l[0]?) hU
      have hlen : 0 < (((altFrontier m).take q).drop p).length := by
        simp [length_altFrontier, Nat.min_eq_left hq]; omega
      rw [LeafBinaryTree.leaves_leaf, List.getElem?_cons_zero, List.getElem?_eq_getElem hlen,
        getElem_slice hm (by omega) hq, show (⟨p + 0, by omega⟩ : Fin (2 * m - 1)) =
          ⟨2 * ((p + 1) / 2), by omega⟩ from Fin.ext (by dsimp; omega),
        altSumEquiv_symm_even m hm ⟨(p + 1) / 2, by omega⟩] at h0
      exact Option.some.inj h0
    subst hx_eq; refine ⟨.leaf ⟨(p + 1) / 2, by omega⟩, rfl, ?_, fun _ _ _ ↦ by simp, ?_⟩
    · have h1 : (((List.finRange m).take ((q - 1) / 2 + 1)).drop ((p + 1) / 2)).length = 1 := by
        simp [Nat.min_eq_left (by omega : (q - 1) / 2 + 1 ≤ m)]; omega
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h1
      have hmem : y ∈ ((List.finRange m).take ((q - 1) / 2 + 1)).drop ((p + 1) / 2) := by
        rw [hy]; simp
      rw [mem_finRange_slice_iff (by omega)] at hmem; have := hmem.1; have := hmem.2
      rw [hy, show y = ⟨(p + 1) / 2, by omega⟩ from Fin.ext (by dsimp; omega),
        LeafBinaryTree.leaves_leaf]
    · rw [hU, leftBoundaryBonus_slice hm φ hpq hq, rightBoundaryBonus_slice hm φ hpq hq]
      simp only [show p % 2 ≠ 1 by omega, show q % 2 ≠ 0 by omega, ↓reduceIte, zero_add, add_zero]
      rw [show minSeg ((p + 1) / 2) ((q - 1) / 2) φ = 0 from
        Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> first | omega | rfl]
      exact le_of_eq (Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp).symm
  | .node L R, p, q, hpq, hq, hreal, hU => by
    let mid := p + L.leaves.length
    have hLlen : L.leaves.length + R.leaves.length = q - p := by
      have h := congrArg List.length hU
      rw [LeafBinaryTree.leaves_node, List.length_append, List.length_drop, List.length_take,
        length_altFrontier, Nat.min_eq_left hq] at h; omega
    have hLpos := LeafBinaryTree.length_leaves_pos L
    have hRpos := LeafBinaryTree.length_leaves_pos R
    have hpmid : p < mid := by omega
    have hmidq : mid < q := by omega
    have hmid_le : mid ≤ 2 * m - 1 := by omega
    have hLR : L.leaves ++ R.leaves = ((altFrontier m).take q).drop p := by simpa using hU
    have hL_slice : L.leaves = ((altFrontier m).take mid).drop p := by
      rw [show L.leaves = (L.leaves ++ R.leaves).take L.leaves.length by simp,
        hLR, List.take_drop, List.take_take, Nat.min_eq_left (by omega)]
    have hR_slice : R.leaves = ((altFrontier m).take q).drop mid := by
      rw [show R.leaves = (L.leaves ++ R.leaves).drop L.leaves.length by simp,
        hLR, List.drop_drop, show p + L.leaves.length = mid from rfl]
    have hU_nd : (LeafBinaryTree.node L R).leaves.Nodup := by
      rw [hU]; exact ((nodup_altFrontier m).take).drop
    by_cases hL_dummy : mid = p + 1 ∧ p % 2 = 1
    · have ha_eq : (mid + 1) / 2 = (p + 1) / 2 := by omega
      obtain ⟨R', hR_prune, hR_leaves, hR_depth, hR_save⟩ :=
        boundary_prune_saving_slice hm φ hφ R mid q hmidq hq (by omega) hR_slice
      rw [show leftBoundaryBonus hm φ R.leaves = 0 by
        rw [hR_slice, leftBoundaryBonus_slice hm φ hmidq hq]; simp [show mid % 2 = 0 by omega],
        zero_add, ha_eq] at hR_save
      refine ⟨R', by simp [LeafBinaryTree.prune_node,
          leaf_eq_inr_of_slice hm hL_dummy.2 hL_dummy.1 hmid_le L hL_slice, hR_prune],
        by rw [hR_leaves, ha_eq], fun i hi1 hi2 ↦ ?_, ?_⟩
      · rw [LeafBinaryTree.depth_node_of_mem_right hU_nd
          (mem_slice_inl hm hq hR_slice i (by omega) (by omega))]
        exact Nat.le_trans (hR_depth i (by omega) hi2) (Nat.le_succ _)
      · rw [show rightBoundaryBonus hm φ (LeafBinaryTree.node L R).leaves =
            rightBoundaryBonus hm φ R.leaves by
          rw [hU, hR_slice, rightBoundaryBonus_slice hm φ hpq hq,
            rightBoundaryBonus_slice hm φ hmidq hq]]
        exact dummy_branch_saving φ hφ ((p + 1) / 2) ((q - 1) / 2) ⟨(p + 1) / 2, by omega⟩
          ⟨le_rfl, hreal⟩ (fun i ↦ LeafBinaryTree.depth (LeafBinaryTree.node L R) (Sum.inl i))
          (fun i ↦ LeafBinaryTree.depth R (Sum.inl i)) (LeafBinaryTree.depth R')
          (fun i _ _ ↦ LeafBinaryTree.depth_node_of_mem_right
            hU_nd (mem_slice_inl hm hq hR_slice i (by omega) (by omega)))
          _ _ _ (by rw [hU, leftBoundaryBonus_slice hm φ hpq hq]; simp [hL_dummy.2]) hR_save
    · by_cases hR_dummy : q = mid + 1 ∧ mid % 2 = 1
      · have hb_eq : (mid - 1) / 2 = (q - 1) / 2 := by omega
        obtain ⟨L', hL_prune, hL_leaves, hL_depth, hL_save⟩ :=
          boundary_prune_saving_slice hm φ hφ L p mid hpmid hmid_le (by omega) hL_slice
        rw [show rightBoundaryBonus hm φ L.leaves = 0 by
            rw [hL_slice, rightBoundaryBonus_slice hm φ hpmid hmid_le]; simp [hR_dummy.2],
          add_zero, hb_eq, add_comm (leftBoundaryBonus hm φ L.leaves)] at hL_save
        refine ⟨L', by simp [LeafBinaryTree.prune_node, hL_prune,
            leaf_eq_inr_of_slice hm hR_dummy.2 hR_dummy.1 hq R hR_slice],
          by rw [hL_leaves, hb_eq], fun i hi1 hi2 ↦ ?_, ?_⟩
        · rw [LeafBinaryTree.depth_node_of_mem_left hU_nd
            (mem_slice_inl hm hmid_le hL_slice i (by omega) (by omega))]
          exact Nat.le_trans (hL_depth i hi1 (by omega)) (Nat.le_succ _)
        · rw [show leftBoundaryBonus hm φ (LeafBinaryTree.node L R).leaves =
              leftBoundaryBonus hm φ L.leaves by
            rw [hU, hL_slice, leftBoundaryBonus_slice hm φ hpq hq,
              leftBoundaryBonus_slice hm φ hpmid hmid_le]]
          have hRb : rightBoundaryBonus hm φ (LeafBinaryTree.node L R).leaves =
              φ ⟨(q - 1) / 2, by omega⟩ := by
            rw [hU, rightBoundaryBonus_slice hm φ hpq hq]; simp [show q % 2 = 0 by omega]
          have hre := dummy_branch_saving φ hφ ((p + 1) / 2) ((q - 1) / 2) ⟨(q - 1) / 2, by omega⟩
            ⟨hreal, le_rfl⟩ (fun i ↦ LeafBinaryTree.depth (LeafBinaryTree.node L R) (Sum.inl i))
            (fun i ↦ LeafBinaryTree.depth L (Sum.inl i)) (LeafBinaryTree.depth L')
            (fun i _ _ ↦ LeafBinaryTree.depth_node_of_mem_left hU_nd
              (mem_slice_inl hm hmid_le hL_slice i (by omega) (by omega))) _ _ _ hRb hL_save
          linarith
      · let k := (mid - 1) / 2
        have hk_def : k = (mid - 1) / 2 := rfl
        have hk_succ : (mid + 1) / 2 = k + 1 := by omega
        obtain ⟨L', hL_prune, hL_leaves, hL_depth, hL_save⟩ :=
          boundary_prune_saving_slice hm φ hφ L p mid hpmid hmid_le (by omega) hL_slice
        obtain ⟨R', hR_prune, hR_leaves, hR_depth, hR_save⟩ :=
          boundary_prune_saving_slice hm φ hφ R mid q hmidq hq (by omega) hR_slice
        have hU_prune : LeafBinaryTree.prune (LeafBinaryTree.node L R) = some (.node L' R') := by
          simp [LeafBinaryTree.prune_node, hL_prune, hR_prune]
        have hU'_nd := LeafBinaryTree.leaves_prune_nodup hU_nd hU_prune
        refine ⟨.node L' R', hU_prune, ?_, fun i hi1 hi2 ↦ ?_, ?_⟩
        · rw [LeafBinaryTree.leaves_node, hL_leaves, hR_leaves, hk_succ]
          exact slice_finRange_append (by omega) (by omega)
        · by_cases hik : i.1 ≤ k
          · have hiL := mem_slice_inl hm hmid_le hL_slice i (by omega) (by omega)
            have hiL' : i ∈ L'.leaves := by
              rw [hL_leaves, mem_finRange_slice_iff (by omega)]; exact ⟨hi1, hik⟩
            rw [LeafBinaryTree.depth_node_of_mem_left hU_nd hiL,
              LeafBinaryTree.depth_node_of_mem_left hU'_nd hiL']
            exact Nat.add_le_add_right (hL_depth i hi1 hik) 1
          · have hiR := mem_slice_inl hm hq hR_slice i (by omega) (by omega)
            have hiR' : i ∈ R'.leaves := by
              rw [hR_leaves, hk_succ, mem_finRange_slice_iff (by omega)]; exact ⟨by omega, hi2⟩
            rw [LeafBinaryTree.depth_node_of_mem_right hU_nd hiR,
              LeafBinaryTree.depth_node_of_mem_right hU'_nd hiR']
            exact Nat.add_le_add_right (hR_depth i (by omega) hi2) 1
        · have hmid_bonus : min (φ ⟨k, by omega⟩) (φ ⟨k + 1, by omega⟩) ≤
              rightBoundaryBonus hm φ L.leaves + leftBoundaryBonus hm φ R.leaves := by
            rw [hL_slice, hR_slice, rightBoundaryBonus_slice hm φ hpmid hmid_le,
              leftBoundaryBonus_slice hm φ hmidq hq]
            by_cases hmod : mid % 2 = 0
            · have hkfin : (⟨(mid - 1) / 2, by omega⟩ : Fin m) = ⟨k, by omega⟩ :=
                Fin.ext hk_def.symm
              calc min (φ ⟨k, by omega⟩) (φ ⟨k + 1, by omega⟩) ≤ φ ⟨k, by omega⟩ := min_le_left _ _
                _ = _ := by rw [hkfin]; simp [hmod]
            · have hodd : mid % 2 = 1 := by omega
              have hfin : (⟨(mid + 1) / 2, by omega⟩ : Fin m) = ⟨k + 1, by omega⟩ :=
                Fin.ext hk_succ
              calc min (φ ⟨k, by omega⟩) (φ ⟨k + 1, by omega⟩) ≤
                    φ ⟨k + 1, by omega⟩ := min_le_right _ _
                _ = _ := by simp [hodd, hfin]
          have hsum_depth := slice_depth_split (a := (p + 1) / 2) (k := k) (b := (q - 1) / 2)
            (by omega) (by omega) φ
            (fun i ↦ LeafBinaryTree.depth (LeafBinaryTree.node L R) (Sum.inl i))
            (fun i ↦ LeafBinaryTree.depth (LeafBinaryTree.node L' R') i)
            (fun i ↦ LeafBinaryTree.depth L (Sum.inl i))
            (fun i ↦ LeafBinaryTree.depth R (Sum.inl i))
            (LeafBinaryTree.depth L') (LeafBinaryTree.depth R')
            (fun i _ _ ↦ LeafBinaryTree.depth_node_of_mem_left hU_nd
              (mem_slice_inl hm hmid_le hL_slice i (by omega) (by omega)))
            (fun i _ _ ↦ LeafBinaryTree.depth_node_of_mem_right hU_nd
              (mem_slice_inl hm hq hR_slice i (by omega) (by omega)))
            (fun i hi1 hi2 ↦ LeafBinaryTree.depth_node_of_mem_left hU'_nd (by
              rw [hL_leaves, mem_finRange_slice_iff (by omega)]; exact ⟨hi1, hi2⟩))
            (fun i hi1 hi2 ↦ LeafBinaryTree.depth_node_of_mem_right hU'_nd (by
              rw [hR_leaves, hk_succ, mem_finRange_slice_iff (by omega)]; exact ⟨hi1, hi2⟩))
          rw [show leftBoundaryBonus hm φ (LeafBinaryTree.node L R).leaves =
              leftBoundaryBonus hm φ L.leaves by
              rw [hU, hL_slice, leftBoundaryBonus_slice hm φ hpq hq,
                leftBoundaryBonus_slice hm φ hpmid hmid_le],
            show rightBoundaryBonus hm φ (LeafBinaryTree.node L R).leaves =
              rightBoundaryBonus hm φ R.leaves by
              rw [hU, hR_slice, rightBoundaryBonus_slice hm φ hpq hq,
                rightBoundaryBonus_slice hm φ hmidq hq],
            hsum_depth, min_sum_split hm (a := (p + 1) / 2) (k := k) (b := (q - 1) / 2)
              (by omega) (by omega) (by omega) φ]
          rw [hk_succ] at hR_save; linarith
/-- **Boundary-weighted depth saving under dummy-leaf pruning**. -/
theorem boundary_prune_saving {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) (hφ : ∀ i, 0 ≤ φ i)
    {U : LeafBinaryTree (Fin m ⊕ Fin (m - 1))} (hU_infix : U.leaves <:+: altFrontier m)
    (hU_real : ∃ i : Fin m, Sum.inl i ∈ U.leaves) :
    ∃ (U' : LeafBinaryTree (Fin m)) (a b : Fin m),
      a ≤ b ∧ LeafBinaryTree.prune U = some U' ∧
      U'.leaves = ((List.finRange m).take (b.1 + 1)).drop a.1 ∧
      (∀ i : Fin m, a ≤ i → i ≤ b →
        LeafBinaryTree.depth U' i ≤ LeafBinaryTree.depth U (Sum.inl i)) ∧
      leftBoundaryBonus hm φ U.leaves +
          (∑ j : Fin (m - 1), if a.1 ≤ j.1 ∧ j.1 < b.1 then
            min (φ ⟨j.1, by omega⟩) (φ ⟨j.1 + 1, by omega⟩) else 0) +
          rightBoundaryBonus hm φ U.leaves ≤
        ∑ i : Fin m, if a ≤ i ∧ i ≤ b then
          φ i * ((LeafBinaryTree.depth U (Sum.inl i) : ℝ) -
            (LeafBinaryTree.depth U' i : ℝ)) else 0 := by
  rcases hU_infix with ⟨pref, suff, hsplit⟩
  let p := pref.length; let q := pref.length + U.leaves.length
  have hlen_all : p + U.leaves.length + suff.length = 2 * m - 1 := by
    have h := congrArg List.length hsplit
    rw [List.length_append, List.length_append, length_altFrontier] at h; exact h
  have hU_pos := LeafBinaryTree.length_leaves_pos U
  have hpq : p < q := by omega
  have hq : q ≤ 2 * m - 1 := by omega
  have hU_slice : U.leaves = ((altFrontier m).take q).drop p := by
    have htake : (altFrontier m).take q = pref ++ U.leaves := by
      rw [← hsplit, List.take_left' (by rw [List.length_append])]
    rw [htake, List.drop_left' rfl]
  have hreal_ab : (p + 1) / 2 ≤ (q - 1) / 2 := by
    obtain ⟨i0, hi0⟩ := hU_real; rw [hU_slice, mem_slice_iff hm hq] at hi0
    simp only [altSumEquiv_inl, Fin.val_mk] at hi0; omega
  obtain ⟨U', hprune, hleaves, hdepth, hsave⟩ :=
    boundary_prune_saving_slice hm φ hφ U p q hpq hq hreal_ab hU_slice
  exact ⟨U', ⟨(p + 1) / 2, by omega⟩, ⟨(q - 1) / 2, by omega⟩, hreal_ab, hprune,
    hleaves, hdepth, by simpa [Fin.le_def] using hsave⟩
/-- **Alternating-leaf pruning saving (Part 1)**. -/
theorem alternating_prune_saving {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m))
    (t : LeafBinaryTree (Fin m ⊕ Fin (m - 1))) (ht : t.leaves = altFrontier m) :
    ∃ t' : LeafBinaryTree (Fin m),
      LeafBinaryTree.prune t = some t' ∧ t'.leaves = List.finRange m ∧
      IsOrderPreservingCode t'.toCode ∧
      (∀ i : Fin m, (t'.toCode i).length ≤ min (t.toCode (Sum.inl i)).length (m - 1)) ∧
      expectedCodeLength φ (fun i ↦ (t'.toCode i).length) ≤
        expectedCodeLength (partialExtPMF hm φ)
          (fun x ↦ (t.toCode ((altSumEquiv m hm).symm x)).length) -
        ∑ j : Fin (m - 1), min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal := by
  obtain ⟨t', a, b, _, hprune, hleaves_filt, _, hsave⟩ :=
    boundary_prune_saving hm (fun i ↦ (φ i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      ⟨[], [], by rw [List.nil_append, List.append_nil]; exact ht⟩
      ⟨⟨0, hm⟩, by rw [ht]; exact mem_altFrontier _⟩
  have ht'_leaves : t'.leaves = List.finRange m := by
    rw [LeafBinaryTree.leaves_prune hprune, ht, filterMap_inl_altFrontier]
  have ha0 : a = ⟨0, hm⟩ := by
    have hmem : (⟨0, hm⟩ : Fin m) ∈ t'.leaves := by rw [ht'_leaves]; exact List.mem_finRange _
    rw [hleaves_filt, mem_finRange_slice_iff b.2] at hmem
    exact le_antisymm (Fin.le_def.mpr hmem.1) (Fin.le_def.mpr (Nat.zero_le _))
  have hbm : b = ⟨m - 1, by omega⟩ := by
    have hmem : (⟨m - 1, by omega⟩ : Fin m) ∈ t'.leaves := by
      rw [ht'_leaves]; exact List.mem_finRange _
    rw [hleaves_filt, mem_finRange_slice_iff b.2] at hmem
    exact le_antisymm (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr hmem.2)
  rw [ht, leftBoundaryBonus_altFrontier, rightBoundaryBonus_altFrontier, ha0, hbm] at hsave
  have hs1 : (∑ j : Fin (m - 1), if (0 : ℕ) ≤ j.1 ∧ j.1 < m - 1 then
      min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal else 0) =
      ∑ j : Fin (m - 1), min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  have hs2 : (∑ i : Fin m, if (⟨0, hm⟩ : Fin m) ≤ i ∧ i ≤ ⟨m - 1, by omega⟩ then
      (φ i).toReal * ((LeafBinaryTree.depth t (Sum.inl i) : ℝ) -
        (LeafBinaryTree.depth t' i : ℝ)) else 0) =
      ∑ i : Fin m, (φ i).toReal *
        ((LeafBinaryTree.depth t (Sum.inl i) : ℝ) - (LeafBinaryTree.depth t' i : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨Fin.le_def.mpr (Nat.zero_le _), Fin.le_def.mpr (by dsimp; omega)⟩
  rw [hs1, hs2, zero_add, add_zero] at hsave
  have hsum_diff : ∑ i : Fin m, (φ i).toReal *
      ((LeafBinaryTree.depth t (Sum.inl i) : ℝ) - (LeafBinaryTree.depth t' i : ℝ)) =
      expectedCodeLength (partialExtPMF hm φ)
          (fun x ↦ (t.toCode ((altSumEquiv m hm).symm x)).length) -
        expectedCodeLength φ (fun i ↦ (t'.toCode i).length) := by
    rw [expectedCodeLength_partialExtPMF, expectedCodeLength_def, expectedCodeLength_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LeafBinaryTree.depth_def, altSumEquiv_symm_even]; ring
  refine ⟨t', hprune, ht'_leaves,
    LeafBinaryTree.isOrderPreservingCode_toCode_of_leaves_finRange ht'_leaves,
    fun i ↦ le_min (LeafBinaryTree.toCode_prune_length_le (ht ▸ nodup_altFrontier m) hprune
        (ht ▸ mem_altFrontier _)) (LeafBinaryTree.length_toCode_le_sub_one_fin ht'_leaves i), ?_⟩
  linarith
/-- **Alternating-leaf pruning saving (Part 2)**. -/
theorem alternating_compress_and_prune {m : ℕ} (hm : 0 < m) (φ : PMF (Fin m))
    (c : Fin (2 * m - 1) → List Bool) (hc : IsOrderPreservingCode c) :
    ∃ t' : LeafBinaryTree (Fin m),
      t'.leaves = List.finRange m ∧ IsOrderPreservingCode t'.toCode ∧
      (∀ i : Fin m, (t'.toCode i).length ≤ min (c ⟨2 * i.1, by omega⟩).length (m - 1)) ∧
      expectedCodeLength φ (fun i ↦ (t'.toCode i).length) ≤
        (∑ i : Fin m, (φ i).toReal * ((c ⟨2 * i.1, by omega⟩).length : ℝ)) -
          ∑ j : Fin (m - 1), min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal := by
  have hm2 : 0 < 2 * m - 1 := by omega
  let _ : Nonempty (Fin (2 * m - 1)) := Fin.pos_iff_nonempty.mp hm2
  let t₀ := LeafBinaryTree.compressOfAlphabetic c hc
  let t : LeafBinaryTree (Fin m ⊕ Fin (m - 1)) := LeafBinaryTree.map (altSumEquiv m hm).symm t₀
  have ht_leaves : t.leaves = altFrontier m := by
    rw [LeafBinaryTree.leaves_map, LeafBinaryTree.leaves_compressOfAlphabetic_fin hm2 c hc,
      altFrontier_pos hm]
  obtain ⟨t', _, ht'_leaves, halph, hlen_t, hexp_t⟩ := alternating_prune_saving hm φ t ht_leaves
  have hpath_eq : ∀ i : Fin m, t.toCode (Sum.inl i) = t₀.toCode ⟨2 * i.1, by omega⟩ := fun i ↦ by
    have hmap := LeafBinaryTree.toCode_map (altSumEquiv m hm).symm.injective
      (LeafBinaryTree.leaves_compressOfAlphabetic_fin hm2 c hc ▸ List.nodup_finRange _) ⟨2 * i.1,
        by omega⟩
    rwa [altSumEquiv_symm_even] at hmap
  have hcomp_le : ∀ k : Fin (2 * m - 1), (t₀.toCode k).length ≤ (c k).length := fun k ↦
    (LeafBinaryTree.length_toCode_compressOfAlphabetic_le c hc k).trans (min_le_left _ _)
  refine ⟨t', ht'_leaves, halph, fun i ↦ ?_, ?_⟩
  · have h1 := hlen_t i; rw [hpath_eq i] at h1
    exact h1.trans (min_le_min_right _ (hcomp_le ⟨2 * i.1, by omega⟩))
  · have hsum_le : expectedCodeLength (partialExtPMF hm φ)
          (fun x ↦ (t.toCode ((altSumEquiv m hm).symm x)).length) ≤
        ∑ i : Fin m, (φ i).toReal * ((c ⟨2 * i.1, by omega⟩).length : ℝ) := by
      rw [expectedCodeLength_partialExtPMF, expectedCodeLength_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [altSumEquiv_symm_even, hpath_eq i]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcomp_le ⟨2 * i.1, by omega⟩))
        ENNReal.toReal_nonneg
    linarith
end BoundaryAndAlternatingPruning

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
private def witnessDyadicFin3 : PMF (Fin 3) :=
  PMF.ofFintype (![2⁻¹, 4⁻¹, 4⁻¹] : Fin 3 → ℝ≥0∞) <| by
    rw [Fin.sum_univ_three]
    have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← h22, add_assoc, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one,
      ENNReal.inv_two_add_inv_two]
private lemma witnessDyadicFin3_vals : (witnessDyadicFin3 0).toReal = 1 / 2 ∧
    (witnessDyadicFin3 1).toReal = 1 / 4 ∧ (witnessDyadicFin3 2).toReal = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [witnessDyadicFin3, PMF.ofFintype_apply, Matrix.cons_val_zero]; norm_num
  · change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  · change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
private lemma witnessDyadicFin3_exp (ℓ : Fin 3 → ℕ) :
    expectedCodeLength witnessDyadicFin3 ℓ = (ℓ 0 : ℝ) / 2 + (ℓ 1 : ℝ) / 4 + (ℓ 2 : ℝ) / 4 := by
  obtain ⟨h0, h1, h2⟩ := witnessDyadicFin3_vals
  rw [expectedCodeLength_def, Fin.sum_univ_three, h0, h1, h2]; ring
private lemma witnessDyadicFin3_min :
    ∑ j : Fin 2, min (witnessDyadicFin3 j.castSucc).toReal (witnessDyadicFin3 j.succ).toReal =
      1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := witnessDyadicFin3_vals; rw [Fin.sum_univ_two]
  change min (witnessDyadicFin3 0).toReal (witnessDyadicFin3 1).toReal +
    min (witnessDyadicFin3 1).toReal (witnessDyadicFin3 2).toReal = 1 / 2
  rw [h0, h1, h2]; norm_num
/-- Positive and separating alphabetic-code witness on `Fin 3`. -/
theorem exists_fin_three_orderPreservingCode_vs_non_orderPreserving :
    ∃ c₁ c₂ : Fin 3 → List Bool,
      IsOrderPreservingCode c₁ ∧ ∑ i : Fin 3, (1 / (2 : ℝ)) ^ (c₁ i).length = 1 ∧
      IsPrefixFreeCode c₂ ∧ ¬ IsOrderPreservingCode c₂ := by
  let c₁ : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  let c₂ : Fin 3 → List Bool := ![[true], [false, false], [false, true]]
  refine ⟨c₁, c₂, ?_, ?_, ?_, ?_⟩
  · rw [isOrderPreservingCode_iff_forall_prefix_lex]; constructor
    · intro i j ⟨t, ht⟩; fin_cases i <;> fin_cases j <;> simp [c₁] at ht ⊢
    · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · rw [Fin.sum_univ_three]; simp [c₁]; norm_num
  · exact isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
      fin_cases i <;> fin_cases j <;> simp [c₂] at ht ⊢
  · intro h; have hl := h.lex_lt (by decide : (0 : Fin 3) < 1)
    simp only [c₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hl
    cases hl with | rel h => cases h
/-- Strict unary-prefix compression witness on `Fin 3`. -/
theorem exists_fin_three_compressOfAlphabetic_strict :
    ∃ (c : Fin 3 → List Bool) (hc : IsOrderPreservingCode c) (φ : PMF (Fin 3)),
      let t := LeafBinaryTree.compressOfAlphabetic c hc
      (∀ i : Fin 3, (t.toCode i).length < (c i).length) ∧
      expectedCodeLength φ (fun i ↦ (t.toCode i).length) <
        expectedCodeLength φ (fun i ↦ (c i).length) := by
  let c : Fin 3 → List Bool := ![[false, false, false], [false, true, false], [false, true, true]]
  have hc : IsOrderPreservingCode c := by
    rw [isOrderPreservingCode_iff_forall_prefix_lex]; constructor
    · intro i j ⟨t, ht⟩; fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢
    · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  let w : Fin 3 → ℝ≥0∞ := fun _ ↦ 3⁻¹
  let φ : PMF (Fin 3) := PMF.ofFintype w (by
    rw [Fin.sum_univ_three]; simp only [w]
    rw [show (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ from by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  let t := LeafBinaryTree.compressOfAlphabetic c hc
  have hlen : ∀ i : Fin 3, (t.toCode i).length < (c i).length := fun i ↦ by
    have hle : (t.toCode i).length ≤ 2 :=
      (LeafBinaryTree.length_toCode_compressOfAlphabetic_le c hc i).trans (min_le_right _ _)
    have hci : (c i).length = 3 := by fin_cases i <;> rfl
    omega
  refine ⟨c, hc, φ, hlen, ?_⟩; simp only [expectedCodeLength_def]
  exact Finset.sum_lt_sum (fun i _ ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hlen i).le) ENNReal.toReal_nonneg)
    ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hlen 0)) (by simp [φ, w])⟩
private lemma fin3_alt_tree_ineq (t : LeafBinaryTree (Fin 3 ⊕ Fin 2)) (d2 : ℕ)
    (hd0 : (t.toCode (Sum.inl 0)).length = 1) (hd1 : (t.toCode (Sum.inl 1)).length = 3)
    (hd2 : (t.toCode (Sum.inl 2)).length = d2) :
    let t' : LeafBinaryTree (Fin 3) := .node (.leaf 0) (.node (.leaf 1) (.leaf 2))
    expectedCodeLength witnessDyadicFin3 (fun i ↦ (t'.toCode i).length) = 3 / 2 ∧
      expectedCodeLength (partialExtPMF (by omega : 0 < 3) witnessDyadicFin3)
          (fun x ↦ (t.toCode ((altSumEquiv 3 (by omega)).symm x)).length) -
        ∑ j : Fin 2, min (witnessDyadicFin3 j.castSucc).toReal (witnessDyadicFin3 j.succ).toReal =
        (d2 : ℝ) / 4 + 3 / 4 := by
  intro t'
  have hnd' : t'.leaves.Nodup := by simp [t']
  have h1' : (LeafBinaryTree.node (LeafBinaryTree.leaf (1 : Fin 3)) (.leaf 2)).leaves.Nodup := by
    simp
  rw [witnessDyadicFin3_exp, expectedCodeLength_partialExtPMF, witnessDyadicFin3_exp,
    witnessDyadicFin3_min]
  simp only [altSumEquiv_symm_even]
  rw [show (t'.toCode 0).length = 1 by
        rw [LeafBinaryTree.toCode_node_of_mem_left hnd' (by simp)]; simp,
      show (t'.toCode 1).length = 2 by
        rw [LeafBinaryTree.toCode_node_of_mem_right hnd' (by simp),
          LeafBinaryTree.toCode_node_of_mem_left h1' (by simp)]; simp,
      show (t'.toCode 2).length = 2 by
        rw [LeafBinaryTree.toCode_node_of_mem_right hnd' (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h1' (by simp)]; simp,
      hd0, hd1, hd2]
  constructor <;> ring
/-- Strict alternating-pruning witness on `Fin 3 ⊕ Fin 2` strictly beating `∑ min`. -/
theorem exists_fin_three_alternating_prune_strict :
    ∃ (φ : PMF (Fin 3)) (t : LeafBinaryTree (Fin 3 ⊕ Fin 2)) (t' : LeafBinaryTree (Fin 3)),
      t.leaves = altFrontier 3 ∧ LeafBinaryTree.prune t = some t' ∧
      expectedCodeLength φ (fun i ↦ (t'.toCode i).length) <
        expectedCodeLength (partialExtPMF (by omega : 0 < 3) φ)
          (fun x ↦ (t.toCode ((altSumEquiv 3 (by omega)).symm x)).length) -
        ∑ j : Fin 2, min (φ j.castSucc).toReal (φ j.succ).toReal := by
  let t : LeafBinaryTree (Fin 3 ⊕ Fin 2) := .node (.leaf (.inl 0)) (.node (.leaf (.inr 0))
    (.node (.leaf (.inl 1)) (.node (.leaf (.inr 1)) (.leaf (.inl 2)))))
  let t' : LeafBinaryTree (Fin 3) := .node (.leaf 0) (.node (.leaf 1) (.leaf 2))
  have ht_lv : t.leaves = altFrontier 3 := by
    rw [altFrontier_pos (by omega : 0 < 3)]
    simp only [t, LeafBinaryTree.leaves_node, LeafBinaryTree.leaves_leaf, List.cons_append,
      List.nil_append, List.finRange_succ, List.map_cons, Fin.isValue, Fin.reduceSucc,
      Fin.succ_zero_eq_one, List.cons.injEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnd : t.leaves.Nodup := ht_lv ▸ nodup_altFrontier 3
  have h1 : (LeafBinaryTree.node (LeafBinaryTree.leaf (Sum.inr (0 : Fin 2)))
      (.node (.leaf (Sum.inl (1 : Fin 3)))
        (.node (.leaf (Sum.inr 1)) (.leaf (Sum.inl 2))))).leaves.Nodup := by simp
  have h2 : (LeafBinaryTree.node (LeafBinaryTree.leaf (Sum.inl (1 : Fin 3)))
      (.node (.leaf (Sum.inr (1 : Fin 2))) (.leaf (Sum.inl 2)))).leaves.Nodup := by simp
  have h3 : (LeafBinaryTree.node (LeafBinaryTree.leaf (Sum.inr (1 : Fin 2)))
      (.leaf (Sum.inl (2 : Fin 3)))).leaves.Nodup := by simp
  obtain ⟨hL, hR⟩ := fin3_alt_tree_ineq t 4
    (by rw [LeafBinaryTree.toCode_node_of_mem_left hnd (by simp)]; simp)
    (by rw [LeafBinaryTree.toCode_node_of_mem_right hnd (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h1 (by simp),
          LeafBinaryTree.toCode_node_of_mem_left h2 (by simp)]; simp)
    (by rw [LeafBinaryTree.toCode_node_of_mem_right hnd (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h1 (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h2 (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h3 (by simp)]; simp)
  exact ⟨witnessDyadicFin3, t, t', ht_lv, by simp [t, t'], by linarith⟩
/-- Sharpness witness for `alternating_prune_saving` on `Fin 3 ⊕ Fin 2` attaining equality. -/
theorem exists_fin_three_alternating_prune_eq :
    ∃ (φ : PMF (Fin 3)) (t : LeafBinaryTree (Fin 3 ⊕ Fin 2)) (t' : LeafBinaryTree (Fin 3)),
      t.leaves = altFrontier 3 ∧ LeafBinaryTree.prune t = some t' ∧
      expectedCodeLength φ (fun i ↦ (t'.toCode i).length) =
        expectedCodeLength (partialExtPMF (by omega : 0 < 3) φ)
          (fun x ↦ (t.toCode ((altSumEquiv 3 (by omega)).symm x)).length) -
        ∑ j : Fin 2, min (φ j.castSucc).toReal (φ j.succ).toReal := by
  let t : LeafBinaryTree (Fin 3 ⊕ Fin 2) := .node (.leaf (.inl 0))
    (.node (.node (.leaf (.inr 0)) (.leaf (.inl 1))) (.node (.leaf (.inr 1)) (.leaf (.inl 2))))
  let t' : LeafBinaryTree (Fin 3) := .node (.leaf 0) (.node (.leaf 1) (.leaf 2))
  have ht_lv : t.leaves = altFrontier 3 := by
    rw [altFrontier_pos (by omega : 0 < 3)]
    simp only [t, LeafBinaryTree.leaves_node, LeafBinaryTree.leaves_leaf, List.cons_append,
      List.nil_append, List.finRange_succ, List.map_cons, Fin.isValue, Fin.reduceSucc,
      Fin.succ_zero_eq_one, List.cons.injEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnd : t.leaves.Nodup := ht_lv ▸ nodup_altFrontier 3
  have h1 : (LeafBinaryTree.node
      (.node (.leaf (Sum.inr (0 : Fin 2))) (.leaf (Sum.inl (1 : Fin 3))))
      (.node (.leaf (Sum.inr 1)) (.leaf (Sum.inl 2)))).leaves.Nodup := by simp
  have h2L : (LeafBinaryTree.node (LeafBinaryTree.leaf (Sum.inr (0 : Fin 2)))
      (.leaf (Sum.inl (1 : Fin 3)))).leaves.Nodup := by simp
  have h2R : (LeafBinaryTree.node (LeafBinaryTree.leaf (Sum.inr (1 : Fin 2)))
      (.leaf (Sum.inl (2 : Fin 3)))).leaves.Nodup := by simp
  obtain ⟨hL, hR⟩ := fin3_alt_tree_ineq t 3
    (by rw [LeafBinaryTree.toCode_node_of_mem_left hnd (by simp)]; simp)
    (by rw [LeafBinaryTree.toCode_node_of_mem_right hnd (by simp),
          LeafBinaryTree.toCode_node_of_mem_left h1 (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h2L (by simp)]; simp)
    (by rw [LeafBinaryTree.toCode_node_of_mem_right hnd (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h1 (by simp),
          LeafBinaryTree.toCode_node_of_mem_right h2R (by simp)]; simp)
  exact ⟨witnessDyadicFin3, t, t', ht_lv, by simp [t, t'], by linarith⟩
end Witnesses
end PaperLib.InformationTheory
end
end
