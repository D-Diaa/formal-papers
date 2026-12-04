module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Data.ZMod.Basic

/-!
# Full-Depth Decision Trees, Binary Decision Stumps, and Normalized Feature Tables

This module establishes the foundational data types and basic combinatorial APIs for fixed-depth
complete multiway decision trees, binary decision-stump dictionaries on $\mathbb{F}_2^n$, and
origin-normalized nonzero Boolean functions on $\mathbb{F}_2^k$:

1. **Uniform-depth decision trees** (`PaperLib.QueryComplexity.FullDTree`,
   `PaperLib.QueryComplexity.FullDTree.eval`, `PaperLib.QueryComplexity.card_fullDTree`,
   `PaperLib.QueryComplexity.card_fullDTree_bool`): complete $R$-level $A$-ary query decision trees
   with exact cardinality $|I|^{\sum_{j < R} |A|^j} |O|^{|A|^R}$ and binary specialization
   $|I|^{2^R - 1} |O|^{2^R}$.
2. **Depth-bounded tree padding** (`PaperLib.QueryComplexity.DTree.pad`,
   `PaperLib.QueryComplexity.DTree.eval_pad`): padding any adaptive decision tree of depth at most
   $R$ to a uniform-depth tree in `PaperLib.QueryComplexity.FullDTree` while preserving evaluation
   on all inputs.
3. **Binary decision-stump dictionaries** (`PaperLib.QueryComplexity.stumpDict`,
   `PaperLib.QueryComplexity.exists_dtree_depth_le_one_iff_mem_stumpDict`): the family
   $\mathcal{D}(S) = \{0, 1, c_1, \dots, c_n, 1 + c_1, \dots, 1 + c_n\}$ of restrictions to
   $S \subseteq \mathbb{F}_2^n$ and its exact equivalence with depth-at-most-$1$ decision trees.
4. **Origin-normalized Boolean features** (`PaperLib.QueryComplexity.NormZeroBoolFun`,
   `PaperLib.QueryComplexity.card_normZeroBoolFun`,
   `PaperLib.QueryComplexity.NormZeroBoolFun.proj`): nonzero functions
   $\phi : \mathbb{F}_2^k \to \mathbb{F}_2$ satisfying $\phi(0) = 0$, their exact cardinality
   $2^{2^k - 1} - 1$, and the $k$ embedded coordinate projections for $k \ge 1$.

## Main definitions

- `PaperLib.QueryComplexity.FullDTree`, `PaperLib.QueryComplexity.FullDTree.eval`,
  `PaperLib.QueryComplexity.DTree.pad`, `PaperLib.QueryComplexity.stumpDict`,
  `PaperLib.QueryComplexity.NormZeroBoolFun`, `PaperLib.QueryComplexity.NormZeroBoolFun.proj`:
  uniform-depth complete decision trees, evaluation, depth padding, binary decision-stump
  dictionaries, and origin-normalized nonzero Boolean features with coordinate projections.

## Main results

- `PaperLib.QueryComplexity.FullDTree.eval_leaf`, `PaperLib.QueryComplexity.FullDTree.eval_node`,
  `PaperLib.QueryComplexity.card_fullDTree`, `PaperLib.QueryComplexity.card_fullDTree_bool`:
  evaluation rules and exact cardinalities of uniform-depth multiway and binary decision trees.
- `PaperLib.QueryComplexity.DTree.eval_pad`: evaluation preservation under depth padding.
- `PaperLib.QueryComplexity.mem_stumpDict_iff`, `PaperLib.QueryComplexity.zero_mem_stumpDict`,
  `PaperLib.QueryComplexity.one_mem_stumpDict`, `PaperLib.QueryComplexity.coord_mem_stumpDict`,
  `PaperLib.QueryComplexity.one_add_mem_stumpDict`,
  `PaperLib.QueryComplexity.exists_dtree_depth_le_one_iff_mem_stumpDict`: membership API and
  equivalence of depth-at-most-$1$ decision trees with binary decision-stump dictionaries.
- `PaperLib.QueryComplexity.card_normZeroBoolFun`,
  `PaperLib.QueryComplexity.NormZeroBoolFun.proj_injective`: exact enumeration of
  origin-normalized nonzero Boolean functions and injectivity of coordinate projections.

## References

- H. Buhrman and R. de Wolf, *Complexity measures and decision tree complexity: a survey*,
  Theor. Comput. Sci. 288 (2002), no. 1, 21–43, `doi:10.1016/S0304-3975(01)00144-X`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  `doi:10.1017/CBO9781139814782`.
- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014, `doi:10.1017/CBO9781107298019`.
- J.-S. Leboeuf, F. LeBlanc, and M. Marchand, *Decision trees as partitioning machines to
  characterize their generalization properties*, arXiv:2010.07374 (2020),
  `doi:10.48550/arXiv.2010.07374`.
-/

public section

namespace PaperLib.QueryComplexity

open _root_.QueryComplexity (DTree)

section FullDTree

/-- Complete $R$-level decision tree querying coordinates in $I$, branching on answers in $A$,
and returning outputs in $O$. -/
inductive FullDTree (I A O : Type*) : ℕ → Type _ where
  /-- Leaf node at depth $0$ returning $o \in O$. -/
  | leaf (o : O) : FullDTree I A O 0
  /-- Internal node at height $R + 1$ querying $i \in I$ with subtrees
  $k : A \to \mathrm{FullDTree}\,I\,A\,O\,R$. -/
  | node {R : ℕ} (i : I) (k : A → FullDTree I A O R) : FullDTree I A O (R + 1)

variable {I A O : Type*}

/-- Evaluates a uniform-depth decision tree `FullDTree I A O R` on an oracle `x : I → A`. -/
@[expose] def FullDTree.eval : ∀ {R : ℕ}, FullDTree I A O R → (I → A) → O
  | 0, .leaf o, _ => o
  | _ + 1, .node i k, x => (k (x i)).eval x

/-- Definitional unfolding of `PaperLib.QueryComplexity.FullDTree.eval`. -/
lemma FullDTree.eval_def {R : ℕ} (t : FullDTree I A O R) (x : I → A) :
    t.eval x =
      match t with
      | .leaf o => o
      | .node i k => (k (x i)).eval x := by
  cases t <;> rfl

/-- Evaluating a leaf `FullDTree.leaf o` returns `o`. -/
@[simp, grind =]
lemma FullDTree.eval_leaf (o : O) (x : I → A) :
    (FullDTree.leaf o : FullDTree I A O 0).eval x = o := rfl

/-- Evaluating an internal node `FullDTree.node i k` follows branch `k (x i)`. -/
@[simp, grind =]
lemma FullDTree.eval_node {R : ℕ} (i : I) (k : A → FullDTree I A O R) (x : I → A) :
    (FullDTree.node i k).eval x = (k (x i)).eval x := rfl

/-- Equivalence between `FullDTree I A O 0` and `O`. -/
@[expose] def fullDTreeZeroEquiv (I A O : Type*) : FullDTree I A O 0 ≃ O where
  toFun | .leaf o => o
  invFun o := .leaf o
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PaperLib.QueryComplexity.fullDTreeZeroEquiv`. -/
lemma fullDTreeZeroEquiv_def (I A O : Type*) :
    fullDTreeZeroEquiv I A O =
      ⟨fun | .leaf o => o, FullDTree.leaf, fun t ↦ by cases t; rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `fullDTreeZeroEquiv` on a leaf extracts its label. -/
@[simp, grind =]
lemma fullDTreeZeroEquiv_apply (o : O) :
    fullDTreeZeroEquiv I A O (.leaf o) = o := rfl

/-- Evaluating `(fullDTreeZeroEquiv I A O).symm` wraps an output as a depth-$0$ leaf. -/
@[simp, grind =]
lemma fullDTreeZeroEquiv_symm_apply (o : O) :
    (fullDTreeZeroEquiv I A O).symm o = .leaf o := rfl

/-- Equivalence between `FullDTree I A O (R + 1)` and `I × (A → FullDTree I A O R)`. -/
@[expose] def fullDTreeSuccEquiv (I A O : Type*) (R : ℕ) :
    FullDTree I A O (R + 1) ≃ I × (A → FullDTree I A O R) where
  toFun | .node i k => (i, k)
  invFun p := .node p.1 p.2
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PaperLib.QueryComplexity.fullDTreeSuccEquiv`. -/
lemma fullDTreeSuccEquiv_def (I A O : Type*) (R : ℕ) :
    fullDTreeSuccEquiv I A O R =
      ⟨fun | .node i k => (i, k), fun p ↦ .node p.1 p.2,
        fun t ↦ by cases t; rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `fullDTreeSuccEquiv` on an internal node extracts its address and branches. -/
@[simp, grind =]
lemma fullDTreeSuccEquiv_apply {R : ℕ} (i : I) (k : A → FullDTree I A O R) :
    fullDTreeSuccEquiv I A O R (.node i k) = (i, k) := rfl

/-- Evaluating `(fullDTreeSuccEquiv I A O R).symm` constructs an internal node. -/
@[simp, grind =]
lemma fullDTreeSuccEquiv_symm_apply {R : ℕ} (p : I × (A → FullDTree I A O R)) :
    (fullDTreeSuccEquiv I A O R).symm p = .node p.1 p.2 := rfl

/-- Finite type instance for `FullDTree I A O R` over finite `I`, `A`, and `O`. -/
instance instFintypeFullDTree [Fintype I] [DecidableEq A] [Fintype A] [Fintype O] :
    ∀ R : ℕ, Fintype (FullDTree I A O R)
  | 0 => Fintype.ofEquiv O (fullDTreeZeroEquiv I A O).symm
  | R + 1 =>
      @Fintype.ofEquiv _ _
        (@instFintypeProd _ _ _ (@Pi.instFintype _ _ _ _ fun _ ↦ instFintypeFullDTree R))
        (fullDTreeSuccEquiv I A O R).symm

/-- Exact cardinality of `FullDTree I A O R`:
$|\mathrm{FullDTree}\,I\,A\,O\,R| = |I|^{\sum_{j < R} |A|^j} \cdot |O|^{|A|^R}$. -/
theorem card_fullDTree [Fintype I] [DecidableEq A] [Fintype A] [Fintype O] (R : ℕ) :
    Fintype.card (FullDTree I A O R) =
      Fintype.card I ^ (∑ j ∈ Finset.range R, Fintype.card A ^ j) *
        Fintype.card O ^ (Fintype.card A ^ R) := by
  induction R with
  | zero =>
      rw [Fintype.card_congr (fullDTreeZeroEquiv I A O)]
      simp
  | succ R ih =>
      rw [Fintype.card_congr (fullDTreeSuccEquiv I A O R), Fintype.card_prod,
        Fintype.card_fun, ih, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ]
      have hexp : (∑ j ∈ Finset.range R, Fintype.card A ^ j) * Fintype.card A + 1 =
          ∑ j ∈ Finset.range (R + 1), Fintype.card A ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul]
        simp [pow_succ]
      rw [← mul_assoc, mul_comm (Fintype.card I), ← pow_succ, hexp]

/-- Geometric-series identity $(q - 1) \sum_{j < R} q^j = q^R - 1$ in $\mathbb{N}$ for $q \ge 1$. -/
lemma sub_one_mul_sum_range_pow (q R : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (∑ j ∈ Finset.range R, q ^ j) = q ^ R - 1 := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, ← pow_succ']
      have h1 : 1 ≤ q ^ R := Nat.one_le_pow R q hq
      have h2 : q ^ R ≤ q ^ (R + 1) := Nat.pow_le_pow_right hq (Nat.le_succ R)
      omega

/-- Quotient form $\sum_{j < R} q^j = (q^R - 1) / (q - 1)$ in $\mathbb{N}$ for $q \ge 2$. -/
lemma sum_range_pow_eq_div (q R : ℕ) (hq : 2 ≤ q) :
    ∑ j ∈ Finset.range R, q ^ j = (q ^ R - 1) / (q - 1) := by
  have hpos : 0 < q - 1 := by omega
  have hmul : (∑ j ∈ Finset.range R, q ^ j) * (q - 1) = q ^ R - 1 := by
    rw [mul_comm]
    exact sub_one_mul_sum_range_pow q R (by omega)
  exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm

/-- Binary specialization of `PaperLib.QueryComplexity.card_fullDTree` ($A = \mathrm{Bool}$):
$|\mathrm{FullDTree}\,I\,\mathrm{Bool}\,O\,R| = |I|^{2^R - 1} \cdot |O|^{2^R}$. -/
theorem card_fullDTree_bool [Fintype I] [Fintype O] (R : ℕ) :
    Fintype.card (FullDTree I Bool O R) =
      Fintype.card I ^ (2 ^ R - 1) * Fintype.card O ^ (2 ^ R) := by
  rw [card_fullDTree, Fintype.card_bool, sum_range_pow_eq_div 2 R le_rfl]
  simp

/-- Pads any `DTree I A O` of depth at most $R$ to a uniform-depth tree in `FullDTree I A O R`
using a fallback coordinate `i₀ : I`. -/
@[expose] def DTree.pad [Fintype A] :
    ∀ (R : ℕ) (_i₀ : I) (T : DTree I A O), T.depth ≤ R → FullDTree I A O R
  | 0, _, .leaf o, _ => .leaf o
  | 0, _, .node _ _, hR => False.elim (by simp at hR)
  | R + 1, i₀, .leaf o, _ => .node i₀ fun _ ↦ DTree.pad R i₀ (.leaf o) (by simp)
  | R + 1, i₀, .node i k, hR =>
      .node i fun a ↦ DTree.pad R i₀ (k a) (by
        simp only [_root_.QueryComplexity.DTree.depth_node] at hR
        have hsup := Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ a)
        omega)

/-- Definitional unfolding of `PaperLib.QueryComplexity.DTree.pad` on a leaf at positive depth. -/
@[simp, grind =]
lemma DTree.pad_leaf_succ [Fintype A] (R : ℕ) (i₀ : I) (o : O)
    (hR : (DTree.leaf o : DTree I A O).depth ≤ R + 1) :
    DTree.pad (R + 1) i₀ (.leaf o) hR =
      .node i₀ fun _ ↦ DTree.pad R i₀ (.leaf o) (by simp) := rfl

/-- Evaluating a padded tree `DTree.pad R i₀ T hR` agrees with `T.eval` on every input oracle. -/
theorem DTree.eval_pad [Fintype A] :
    ∀ (R : ℕ) (i₀ : I) (T : DTree I A O) (hR : T.depth ≤ R) (x : I → A),
      (DTree.pad R i₀ T hR).eval x = T.eval x
  | 0, _, .leaf o, _, _ => rfl
  | 0, _, .node _ _, hR, _ => False.elim (by simp at hR)
  | R + 1, i₀, .leaf o, _, x => by
      simp [DTree.pad_leaf_succ, DTree.eval_pad R i₀ (.leaf o) (by simp) x]
  | R + 1, i₀, .node i k, hR, x => by
      change (DTree.pad R i₀ (k (x i)) _).eval x = (k (x i)).eval x
      exact DTree.eval_pad R i₀ (k (x i)) _ x

end FullDTree

section StumpDictionary

/-- Binary decision-stump dictionary $\mathcal{D}(S)$ on $S \subseteq \mathbb{F}_2^n$, consisting
of constant functions $0, 1$ and coordinate literals $c_i, 1 + c_i$ restricted to $S$. -/
@[expose] def stumpDict {n : ℕ} (S : Set (Fin n → ZMod 2)) : Set (S → ZMod 2) :=
  {f | (∃ c : ZMod 2, f = fun _ ↦ c) ∨ (∃ (i : Fin n) (c : ZMod 2), f = fun x ↦ x.1 i + c)}

/-- Definitional unfolding of `PaperLib.QueryComplexity.stumpDict`. -/
lemma stumpDict_def {n : ℕ} (S : Set (Fin n → ZMod 2)) :
    stumpDict S =
      {f | (∃ c : ZMod 2, f = fun _ ↦ c) ∨
        (∃ (i : Fin n) (c : ZMod 2), f = fun x ↦ x.1 i + c)} := rfl

/-- Membership characterization for `PaperLib.QueryComplexity.stumpDict`. -/
@[grind =]
lemma mem_stumpDict_iff {n : ℕ} (S : Set (Fin n → ZMod 2)) (f : S → ZMod 2) :
    f ∈ stumpDict S ↔
      (∃ c : ZMod 2, f = fun _ ↦ c) ∨ (∃ (i : Fin n) (c : ZMod 2), f = fun x ↦ x.1 i + c) :=
  Iff.rfl

/-- Constant functions on $S$ belong to `stumpDict S`. -/
lemma const_mem_stumpDict {n : ℕ} (S : Set (Fin n → ZMod 2)) (c : ZMod 2) :
    (fun _ : S ↦ c) ∈ stumpDict S :=
  Or.inl ⟨c, rfl⟩

/-- The zero function on $S$ belongs to `stumpDict S`. -/
lemma zero_mem_stumpDict {n : ℕ} (S : Set (Fin n → ZMod 2)) :
    (0 : S → ZMod 2) ∈ stumpDict S :=
  const_mem_stumpDict S 0

/-- The constant-one function on $S$ belongs to `stumpDict S`. -/
lemma one_mem_stumpDict {n : ℕ} (S : Set (Fin n → ZMod 2)) :
    (1 : S → ZMod 2) ∈ stumpDict S :=
  const_mem_stumpDict S 1

/-- Every coordinate projection $x \mapsto x_i$ restricted to $S$ belongs to `stumpDict S`. -/
lemma coord_mem_stumpDict {n : ℕ} (S : Set (Fin n → ZMod 2)) (i : Fin n) :
    (fun x : S ↦ x.1 i) ∈ stumpDict S :=
  Or.inr ⟨i, 0, by ext x; simp⟩

/-- Adding `1` (Boolean complement over $\mathbb{F}_2$) preserves `stumpDict S`. -/
lemma one_add_mem_stumpDict {n : ℕ} {S : Set (Fin n → ZMod 2)} {f : S → ZMod 2}
    (hf : f ∈ stumpDict S) : (fun x : S ↦ 1 + f x) ∈ stumpDict S := by
  rcases hf with ⟨c, rfl⟩ | ⟨i, c, rfl⟩
  · exact Or.inl ⟨1 + c, rfl⟩
  · exact Or.inr ⟨i, 1 + c, funext fun x ↦ add_left_comm 1 (x.1 i) c⟩

/-- Adding a constant $a \in \mathbb{F}_2$ preserves `stumpDict S`. -/
lemma const_add_mem_stumpDict {n : ℕ} {S : Set (Fin n → ZMod 2)} {f : S → ZMod 2}
    (hf : f ∈ stumpDict S) (a : ZMod 2) : (fun x : S ↦ a + f x) ∈ stumpDict S := by
  fin_cases a
  · change (fun x : S ↦ (0 : ZMod 2) + f x) ∈ stumpDict S
    simpa only [zero_add] using hf
  · exact one_add_mem_stumpDict hf

private lemma zmod2_fun_eq_affine (k : ZMod 2 → ZMod 2) :
    (∃ c : ZMod 2, ∀ b, k b = c) ∨ (∃ c : ZMod 2, ∀ b, k b = b + c) := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 (k 0) with h0 | h0 <;> rcases hz2 (k 1) with h1 | h1
  · exact Or.inl ⟨0, fun b ↦ by rcases hz2 b with rfl | rfl <;> [exact h0; exact h1]⟩
  · refine Or.inr ⟨0, fun b ↦ ?_⟩
    rcases hz2 b with rfl | rfl
    · rw [h0]; decide
    · rw [h1]; decide
  · refine Or.inr ⟨1, fun b ↦ ?_⟩
    rcases hz2 b with rfl | rfl
    · rw [h0]; decide
    · rw [h1]; decide
  · exact Or.inl ⟨1, fun b ↦ by rcases hz2 b with rfl | rfl <;> [exact h0; exact h1]⟩

/-- A function $f : S \to \mathbb{F}_2$ is computed on $S$ by a decision tree of depth at most $1$
if and only if $f \in \mathcal{D}(S)$. -/
theorem exists_dtree_depth_le_one_iff_mem_stumpDict {n : ℕ} (S : Set (Fin n → ZMod 2))
    (f : S → ZMod 2) :
    (∃ T : DTree (Fin n) (ZMod 2) (ZMod 2), T.depth ≤ 1 ∧ ∀ x : S, T.eval x.1 = f x) ↔
      f ∈ stumpDict S := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hdepth, heval⟩
    cases T with
    | leaf o =>
        exact Or.inl ⟨o, funext fun x ↦ (heval x).symm⟩
    | node i k =>
        have hk_leaf : ∀ b : ZMod 2, ∃ o : ZMod 2, k b = DTree.leaf o := by
          intro b
          have hb : (k b).depth ≤ 0 := by
            simp only [_root_.QueryComplexity.DTree.depth_node] at hdepth
            have hsup := Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ b)
            omega
          cases hkb : k b with
          | leaf o => exact ⟨o, rfl⟩
          | node j k' =>
              rw [hkb] at hb
              simp at hb
        choose out hout using hk_leaf
        rcases zmod2_fun_eq_affine out with ⟨c, hc⟩ | ⟨c, hc⟩
        · refine Or.inl ⟨c, funext fun x ↦ ?_⟩
          rw [← heval x, _root_.QueryComplexity.DTree.eval_node, hout (x.1 i),
            _root_.QueryComplexity.DTree.eval_leaf, hc]
        · refine Or.inr ⟨i, c, funext fun x ↦ ?_⟩
          rw [← heval x, _root_.QueryComplexity.DTree.eval_node, hout (x.1 i),
            _root_.QueryComplexity.DTree.eval_leaf, hc]
  · rintro (⟨c, rfl⟩ | ⟨i, c, rfl⟩)
    · exact ⟨DTree.leaf c, by simp, fun _ ↦ rfl⟩
    · exact ⟨DTree.node i fun b ↦ DTree.leaf (b + c), by simp, fun _ ↦ rfl⟩

end StumpDictionary

section NormZeroBoolFun

/-- Nonzero Boolean functions $\phi : \mathbb{F}_2^k \to \mathbb{F}_2$ satisfying $\phi(0) = 0$. -/
@[expose] def NormZeroBoolFun (k : ℕ) : Type :=
  {φ : (Fin k → ZMod 2) → ZMod 2 // φ 0 = 0 ∧ φ ≠ 0}

/-- Definitional unfolding of `PaperLib.QueryComplexity.NormZeroBoolFun`. -/
lemma normZeroBoolFun_def (k : ℕ) :
    NormZeroBoolFun k = {φ : (Fin k → ZMod 2) → ZMod 2 // φ 0 = 0 ∧ φ ≠ 0} := rfl

instance instDecidableEqNormZeroBoolFun (k : ℕ) : DecidableEq (NormZeroBoolFun k) :=
  inferInstanceAs (DecidableEq {φ : (Fin k → ZMod 2) → ZMod 2 // φ 0 = 0 ∧ φ ≠ 0})

instance instFintypeNormZeroBoolFun (k : ℕ) : Fintype (NormZeroBoolFun k) :=
  inferInstanceAs (Fintype {φ : (Fin k → ZMod 2) → ZMod 2 // φ 0 = 0 ∧ φ ≠ 0})

private def zeroAtZeroEquiv (k : ℕ) :
    {φ : (Fin k → ZMod 2) → ZMod 2 // φ 0 = 0} ≃
      ({u : Fin k → ZMod 2 // u ≠ 0} → ZMod 2) where
  toFun φ u := φ.1 u.1
  invFun ψ :=
    ⟨fun u ↦ if hu : u = 0 then 0 else ψ ⟨u, hu⟩, by simp⟩
  left_inv φ := by
    ext u
    by_cases hu : u = 0
    · simp [hu, φ.2]
    · simp [hu]
  right_inv ψ := by
    ext ⟨u, hu⟩
    simp [hu]

private def normZeroSplitEquiv (k : ℕ) :
    NormZeroBoolFun k ≃
      {φ : {φ : (Fin k → ZMod 2) → ZMod 2 // φ 0 = 0} // φ ≠ ⟨0, rfl⟩} where
  toFun φ := ⟨⟨φ.1, φ.2.1⟩, fun h ↦ φ.2.2 (congrArg Subtype.val h)⟩
  invFun ψ := ⟨ψ.1.1, ψ.1.2, fun h ↦ ψ.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact cardinality of `NormZeroBoolFun k`: there are $2^{2^k - 1} - 1$ nonzero functions
$\phi : \mathbb{F}_2^k \to \mathbb{F}_2$ with $\phi(0) = 0$. -/
theorem card_normZeroBoolFun (k : ℕ) :
    Fintype.card (NormZeroBoolFun k) = 2 ^ (2 ^ k - 1) - 1 := by
  have h0 : Fintype.card {φ : (Fin k → ZMod 2) → ZMod 2 // φ 0 = 0} = 2 ^ (2 ^ k - 1) := by
    rw [Fintype.card_congr (zeroAtZeroEquiv k), Fintype.card_fun, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  rw [Fintype.card_congr (normZeroSplitEquiv k), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, h0]

/-- The $j$-th coordinate projection embedded into `NormZeroBoolFun k`. -/
@[expose] def NormZeroBoolFun.proj {k : ℕ} (j : Fin k) : NormZeroBoolFun k :=
  ⟨fun z ↦ z j, rfl, fun h ↦ by
    have hz : (1 : ZMod 2) = 0 := by
      simpa using congrArg (fun f : (Fin k → ZMod 2) → ZMod 2 ↦ f (Pi.single j 1)) h
    exact one_ne_zero hz⟩

/-- Definitional unfolding of `PaperLib.QueryComplexity.NormZeroBoolFun.proj`. -/
lemma NormZeroBoolFun.proj_def {k : ℕ} (j : Fin k) :
    NormZeroBoolFun.proj j =
      ⟨fun z ↦ z j, rfl, fun h ↦ by
        have hz : (1 : ZMod 2) = 0 := by
          simpa using congrArg (fun f : (Fin k → ZMod 2) → ZMod 2 ↦ f (Pi.single j 1)) h
        exact one_ne_zero hz⟩ := rfl

/-- Pointwise evaluation of `NormZeroBoolFun.proj j`. -/
@[simp, grind =]
lemma NormZeroBoolFun.proj_apply {k : ℕ} (j : Fin k) (z : Fin k → ZMod 2) :
    (NormZeroBoolFun.proj j).1 z = z j := rfl

/-- The coordinate projection map `Fin k → NormZeroBoolFun k` is injective. -/
theorem NormZeroBoolFun.proj_injective (k : ℕ) :
    Function.Injective (NormZeroBoolFun.proj (k := k)) := by
  intro i j hij
  by_contra hne
  have h := congrArg (fun f : NormZeroBoolFun k ↦ f.1 (Pi.single i 1)) hij
  simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h

end NormZeroBoolFun

end PaperLib.QueryComplexity
