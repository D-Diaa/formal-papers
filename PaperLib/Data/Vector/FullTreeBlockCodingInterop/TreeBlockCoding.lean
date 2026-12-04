module

public import PaperLib.Data.Tree.FullTree
public import PaperLib.GroupTheory.GroupAction.RootedTree.BlockCoding

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Tree Subtree, Block-Coding, and Rooted-Tree Automorphism Bridge

This module bridges infinite full trees (`Data.FullTree`, `Data.Branch`) with prefix-block
coding and rooted-tree automorphisms (`TreeAut`, `TreeAut.blockEncodeWord`,
`TreeAut.blockEncodeInf`, `TreeAut.blockEncodeIntertwineSubgroup`) under standard Lean axioms:

1. **Branch, prefix, and prepend compatibility**:
   Identifies `Data.Branch.prefix` with `TreeAut.wordPrefix` and `Data.Branch.prepend` with
   `TreeAut.prependWord`, proves intertwining of `Data.Branch.prepend` with
   `TreeAut.blockEncodeInf`/`TreeAut.blockDecodeInf`, and establishes exact prefix formulas at
   multiples `m * (k + 1)` and offsets `m * (k + 1) + r` (`r < k + 1`).
2. **Euclidean word decomposition and full-tree coarsening**:
   Defines the finite carrier `PaperLib.Data.TreeAutSiloInterop.ShortWord`, constructs
   `PaperLib.Data.TreeAutSiloInterop.blockWordDecompEquiv`, defines
   `PaperLib.Data.TreeAutSiloInterop.blockPullbackTree`, `blockLiftTree`, and
   `blockCoarsenEquiv`, proves subtree equivariance (`fullTree_subtree_blockEncodeWord_simp`,
   `blockCoarsenEquiv_subtree`, `blockEncodeEquiv_liftsTo_fullTreeIso`), proves bidirectional
   regularity preservation (`blockCoarsenEquiv_isRegular_iff`), and builds canonical
   `(k + 1)`-step coarsening `levelCoarsenBlockEquiv` and `levelCoarsenFullTreeEquiv`.
3. **Büchi acceptance and `infOften` preservation**:
   Defines `PaperLib.Data.TreeAutSiloInterop.BuchiAccepted`, proves
   `PaperLib.Data.TreeAutSiloInterop.fullTree_infOften_blockCoding_iff`, and derives exact
   preservation for `blockLiftTree` and `blockCoarsenEquiv` and inclusion for
   `blockPullbackTree`.
4. **Rooted-tree automorphism action and intertwining**:
   Defines the left action `PaperLib.Data.TreeAutSiloInterop.treeAutActFullTree`, proves
   group-action laws, subtree equivariance, `infOften` and `BuchiAccepted` invariance, and
   intertwining along `TreeAut.blockEncodeIntertwineSubgroup`.
5. **Concrete binary-to-quaternary block bijection and internal witness**:
   Defines `PaperLib.Data.TreeAutSiloInterop.quaternaryToBinaryBlockEquiv` explicitly and
   internally verifies regularity, round-trip, subtree equivariance, Büchi acceptance
   separation, pullback strictness, and `ShortWord 2 1` non-triviality.

## Source correspondence

In the companion TeX fragment (`TreeBlockCoding.tex`,
`\label{sec:full-tree-block-coding-aut-bridge}`):
- `\label{prop:ftbcab-branch-prefix-prepend}`, `\label{lem:ftbcab-getelem-block}`,
  `\label{thm:ftbcab-block-prepend-prefix}`: branch prefix/prepend compatibility and block
  intertwining.
- `\label{def:ftbcab-short-word}`, `\label{def:ftbcab-word-decomp}`,
  `\label{prop:ftbcab-word-decomp-api}`: short words and Euclidean word-block decomposition.
- `\label{def:ftbcab-tree-coarsening}`, `\label{thm:ftbcab-subtree-iso}`,
  `\label{thm:ftbcab-regularity}`: pullback/lift/coarsening isomorphism, subtree equivariance, and
  regularity preservation.
- `\label{def:ftbcab-buchi}`, `\label{thm:ftbcab-buchi-block-coding}`: Büchi acceptance and
  infinitely-often label preservation.
- `\label{def:ftbcab-aut-act}`, `\label{thm:ftbcab-aut-intertwine}`: rooted-tree automorphism
  action and block-coding intertwining.
- `\label{def:ftbcab-quat-equiv}`, `\label{prop:ftbcab-quat-eval}`,
  `\label{rem:ftbcab-witness}`: binary-to-quaternary block equivalence and internal witness.
-/

universe u

public section

namespace PaperLib.Data.TreeAutSiloInterop

/-! ### 1. Branch, Prefix, and Prepend Bridge -/

section BranchBridge

variable {D B k : ℕ}

/-- `Data.Branch.prefix` coincides identically with `TreeAut.wordPrefix`. -/
theorem branch_prefix_eq_wordPrefix (π : Data.Branch D) (n : ℕ) :
    π.prefix n = TreeAut.wordPrefix π n := by
  rw [Data.Branch.prefix_def, TreeAut.wordPrefix_def]

/-- `Data.Branch.prepend` coincides identically with `TreeAut.prependWord`. -/
theorem branch_prepend_eq_prependWord (u : List (Fin D)) (π : Data.Branch D) :
    Data.Branch.prepend u π = TreeAut.prependWord u π := by
  funext n
  rcases lt_or_ge n u.length with hn | hn
  · rw [Data.Branch.prepend_apply_of_lt _ _ hn, TreeAut.prependWord_of_lt hn]
  · rw [Data.Branch.prepend_apply_of_le _ _ hn, TreeAut.prependWord_of_le hn]

/-- Coordinate access on a block-encoded finite word `TreeAut.blockEncodeWord e u` decodes via
Euclidean division by the block length `k + 1`. -/
theorem getElem_blockEncodeWord (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (u : List (Fin D))
    {n : ℕ} (hn : n < (TreeAut.blockEncodeWord e u).length) :
    (TreeAut.blockEncodeWord e u)[n] =
      (e (u[n / (k + 1)]'(by
        rw [TreeAut.length_blockEncodeWord] at hn
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))).get
        ⟨n % (k + 1), Nat.mod_lt n (Nat.succ_pos k)⟩ := by
  induction u generalizing n with
  | nil => simp at hn
  | cons x u ih =>
    simp only [TreeAut.blockEncodeWord_cons]
    rcases lt_or_ge n (k + 1) with hlt | hge
    · have hlen : n < (e x).toList.length := by simpa using hlt
      rw [List.getElem_append_left hlen]
      have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt hlt
      have hmod : n % (k + 1) = n := Nat.mod_eq_of_lt hlt
      have hget : (e x).get ⟨n % (k + 1), Nat.mod_lt n (Nat.succ_pos k)⟩ = (e x).toList[n] := by
        rw [List.Vector.get_eq_get_toList]; simp [hmod]
      rw [← hget]; congr 2; simp [hdiv]
    · have hlen : (e x).toList.length ≤ n := by simpa using hge
      rw [List.getElem_append_right hlen]
      set m : ℕ := n - (k + 1) with hm_def
      have hn_eq : n = m + (k + 1) := by omega
      have hsub : n - (e x).toList.length = m := by simp [hm_def]
      have hm_lt : m < (TreeAut.blockEncodeWord e u).length := by
        rw [TreeAut.length_blockEncodeWord] at hn ⊢
        rw [List.length_cons] at hn
        have hexp : (u.length + 1) * (k + 1) = u.length * (k + 1) + (k + 1) := by ring
        omega
      have hdiv : n / (k + 1) = m / (k + 1) + 1 := by
        rw [hn_eq, Nat.add_div_right _ (Nat.succ_pos k)]
      have hmod : n % (k + 1) = m % (k + 1) := by rw [hn_eq, Nat.add_mod_right]
      simpa [hsub, hdiv, hmod] using ih hm_lt

/-- Evaluating `TreeAut.blockEncodeWord e u` at block index `i` and sub-block offset `j < k + 1`
recovers the `j`-th coordinate of `e u[i]`. -/
theorem getElem_blockEncodeWord_mul_add (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (u : List (Fin D))
    {i j : ℕ} (hi : i < u.length) (hj : j < k + 1) :
    (TreeAut.blockEncodeWord e u)[i * (k + 1) + j]'(by
      rw [TreeAut.length_blockEncodeWord]
      have h1 : (i + 1) * (k + 1) ≤ u.length * (k + 1) := Nat.mul_le_mul_right _ hi
      linarith) = (e u[i]).get ⟨j, hj⟩ := by
  rw [getElem_blockEncodeWord]
  have hdiv : (i * (k + 1) + j) / (k + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * (k + 1) + j) % (k + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  congr 1
  · congr 1; simp [hdiv]
  · exact Fin.ext hmod

/-- Infinite block encoding intertwines `Data.Branch.prepend` with `TreeAut.blockEncodeWord`. -/
theorem blockEncodeInf_prepend (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (u : List (Fin D)) (π : Data.Branch D) :
    TreeAut.blockEncodeInf e (Data.Branch.prepend u π) =
      Data.Branch.prepend (TreeAut.blockEncodeWord e u) (TreeAut.blockEncodeInf e π) := by
  induction u with
  | nil => simp [Data.Branch.prepend_nil, TreeAut.blockEncodeWord_nil]
  | cons x u ih =>
    conv_rhs =>
      rw [TreeAut.blockEncodeWord_cons, branch_prepend_eq_prependWord, TreeAut.prependWord_append]
    rw [← branch_prepend_eq_prependWord (TreeAut.blockEncodeWord e u), ← ih]
    funext n
    rw [TreeAut.blockEncodeInf_def]
    dsimp only
    rcases lt_or_ge n (k + 1) with hlt | hge
    · have hlen : n < (e x).toList.length := by simpa using hlt
      rw [TreeAut.prependWord_of_lt hlen]
      have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt hlt
      have hmod : n % (k + 1) = n := Nat.mod_eq_of_lt hlt
      rw [hdiv, Data.Branch.prepend_apply_of_lt _ _ (by simp)]
      simp only [List.getElem_cons_zero, List.Vector.get_eq_get_toList]
      simp [hmod]
    · have hlen : (e x).toList.length ≤ n := by simpa using hge
      rw [TreeAut.prependWord_of_le hlen, TreeAut.blockEncodeInf_def]
      dsimp only
      set m : ℕ := n - (k + 1) with hm_def
      have hn_eq : n = m + (k + 1) := by omega
      have hsub : n - (e x).toList.length = m := by simp [hm_def]
      have hdiv : n / (k + 1) = m / (k + 1) + 1 := by
        rw [hn_eq, Nat.add_div_right _ (Nat.succ_pos k)]
      have hmod : n % (k + 1) = m % (k + 1) := by rw [hn_eq, Nat.add_mod_right]
      have hpre : Data.Branch.prepend (x :: u) π (m / (k + 1) + 1) =
          Data.Branch.prepend u π (m / (k + 1)) := by
        rw [branch_prepend_eq_prependWord, branch_prepend_eq_prependWord]; rfl
      rw [hsub, hdiv, hpre]
      congr 1; exact Fin.ext hmod

/-- Infinite block decoding intertwines prepending a block-encoded word with
`Data.Branch.prepend`. -/
theorem blockDecodeInf_prepend_blockEncodeWord (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (u : List (Fin D)) (w : Data.Branch B) :
    TreeAut.blockDecodeInf e (Data.Branch.prepend (TreeAut.blockEncodeWord e u) w) =
      Data.Branch.prepend u (TreeAut.blockDecodeInf e w) := by
  apply (TreeAut.blockEncodeInf_bijective e).1
  have hL : TreeAut.blockEncodeInf e
      (TreeAut.blockDecodeInf e (Data.Branch.prepend (TreeAut.blockEncodeWord e u) w)) =
      Data.Branch.prepend (TreeAut.blockEncodeWord e u) w := by
    simpa [TreeAut.blockEncodeEquiv_apply, TreeAut.blockEncodeEquiv_symm_apply] using
      (TreeAut.blockEncodeEquiv e).apply_symm_apply
        (Data.Branch.prepend (TreeAut.blockEncodeWord e u) w)
  have hR : TreeAut.blockEncodeInf e (Data.Branch.prepend u (TreeAut.blockDecodeInf e w)) =
      Data.Branch.prepend (TreeAut.blockEncodeWord e u) w := by
    rw [blockEncodeInf_prepend]
    congr 1
    simpa [TreeAut.blockEncodeEquiv_apply, TreeAut.blockEncodeEquiv_symm_apply] using
      (TreeAut.blockEncodeEquiv e).apply_symm_apply w
  exact hL.trans hR.symm

/-- Taking the length-`m * (k + 1)` prefix of `TreeAut.blockEncodeInf e π` yields the block
encoding of `π.prefix m`. -/
theorem branch_prefix_blockEncodeInf_mul (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (π : Data.Branch D) (m : ℕ) :
    Data.Branch.prefix (TreeAut.blockEncodeInf e π) (m * (k + 1)) =
      TreeAut.blockEncodeWord e (π.prefix m) := by
  rw [branch_prefix_eq_wordPrefix, branch_prefix_eq_wordPrefix,
    TreeAut.wordPrefix_blockEncodeInf_mul]

/-- Taking the length-`m * (k + 1) + r` prefix of `TreeAut.blockEncodeInf e π` for `r < k + 1`
appends the first `r` letters of `(e (π m)).toList` to `TreeAut.blockEncodeWord e (π.prefix m)`. -/
theorem branch_prefix_blockEncodeInf_add_lt (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (π : Data.Branch D) (m r : ℕ) (hr : r < k + 1) :
    Data.Branch.prefix (TreeAut.blockEncodeInf e π) (m * (k + 1) + r) =
      TreeAut.blockEncodeWord e (π.prefix m) ++ (e (π m)).toList.take r := by
  rw [branch_prefix_eq_wordPrefix, TreeAut.wordPrefix_add, ← branch_prefix_eq_wordPrefix,
    branch_prefix_blockEncodeInf_mul]
  congr 1
  have hlen :
      (TreeAut.wordPrefix (TreeAut.wordDrop (TreeAut.blockEncodeInf e π) (m * (k + 1))) r).length =
      ((e (π m)).toList.take r).length := by simp [Nat.le_of_lt hr]
  refine List.ext_getElem hlen fun i h₁ h₂ ↦ ?_
  have hi : i < r := by simpa using h₁
  have hik : i < k + 1 := Nat.lt_trans hi hr
  rw [TreeAut.getElem_wordPrefix, TreeAut.wordDrop_apply, TreeAut.blockEncodeInf_def,
    List.getElem_take]
  dsimp only
  have hdiv : (m * (k + 1) + i) / (k + 1) = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hik,
      Nat.zero_add]
  have hmod : (m * (k + 1) + i) % (k + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hik]
  rw [hdiv, List.Vector.get_eq_get_toList]; simp [hmod]

end BranchBridge

/-! ### 2. Short Words, Exact Euclidean Decomposition, and Covariant Full-Tree Coarsening -/

section WordDecompositionAndCoarsening

/-- A sub-block remainder word over `Fin B` of length strictly less than `k + 1`. -/
@[ext]
structure ShortWord (B k : ℕ) where
  /-- Underlying finite word over `Fin B`. -/
  val : List (Fin B)
  /-- Strict length bound below the block length `k + 1`. -/
  lt : val.length < k + 1

/-- Projection `val` of `ShortWord.mk`. -/
theorem ShortWord.val_mk {B k : ℕ} (val : List (Fin B)) (lt : val.length < k + 1) :
    (ShortWord.mk val lt).val = val := by rfl

/-- Eta expansion for `ShortWord`. -/
theorem ShortWord.mk_eta {B k : ℕ} (s : ShortWord B k) :
    ShortWord.mk s.val s.lt = s := by rfl

/-- The empty sub-block remainder word in `ShortWord B k`. -/
def shortWordNil (B k : ℕ) : ShortWord B k :=
  ⟨[], Nat.succ_pos k⟩

/-- Definitional unfolding of `shortWordNil`. -/
theorem shortWordNil_def (B k : ℕ) : shortWordNil B k = ⟨[], Nat.succ_pos k⟩ := by rfl

/-- The underlying list of `shortWordNil B k` is `[]`. -/
@[simp, grind =]
theorem shortWordNil_val (B k : ℕ) : (shortWordNil B k).val = [] := by rfl

/-- The length-`r` prefix of the block `(e x).toList`, packaged as a `ShortWord B k`. -/
def shortWordTake {D B k : ℕ} (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (x : Fin D) (r : Fin (k + 1)) : ShortWord B k :=
  ⟨(e x).toList.take r.1, by
    rw [List.length_take, (e x).toList_length]
    exact lt_of_le_of_lt (Nat.min_le_left _ _) r.2⟩

/-- Definitional unfolding of `shortWordTake`. -/
theorem shortWordTake_def {D B k : ℕ} (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (x : Fin D) (r : Fin (k + 1)) :
    shortWordTake e x r = ⟨(e x).toList.take r.1, by
      rw [List.length_take, (e x).toList_length]
      exact lt_of_le_of_lt (Nat.min_le_left _ _) r.2⟩ := by rfl

/-- The underlying list of `shortWordTake e x r` is `(e x).toList.take r.1`. -/
@[simp, grind =]
theorem shortWordTake_val {D B k : ℕ} (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (x : Fin D) (r : Fin (k + 1)) :
    (shortWordTake e x r).val = (e x).toList.take r.1 := by rfl

/-- Taking `0` letters from any block yields `shortWordNil B k`. -/
@[simp, grind =]
theorem shortWordTake_zero {D B k : ℕ} (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (x : Fin D) :
    shortWordTake e x 0 = shortWordNil B k := by
  ext; simp

/-- Equivalence identifying `ShortWord B k` with the finite dependent sum of length-`r` tuples
over `Fin B` for `r < k + 1`. -/
def shortWordEquivSigma (B k : ℕ) :
    ShortWord B k ≃ (r : Fin (k + 1)) × (Fin r.1 → Fin B) where
  toFun s := ⟨⟨s.val.length, s.lt⟩, fun i ↦ s.val[i.1]'i.2⟩
  invFun p := ⟨List.ofFn p.2, by simpa using p.1.2⟩
  left_inv s := by
    ext : 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp
  right_inv p := by
    rcases p with ⟨r, f⟩
    have hfin : (⟨(List.ofFn f).length, by simpa using r.2⟩ : Fin (k + 1)) = r :=
      Fin.ext List.length_ofFn
    refine Sigma.ext hfin ?_
    refine Function.hfunext (congrArg (fun x : Fin (k + 1) ↦ Fin x.1) hfin) fun i j hij ↦ ?_
    have hval : i.1 = j.1 := (Fin.heq_ext_iff List.length_ofFn).mp hij
    refine heq_of_eq ?_
    simp [hval]

/-- Forward evaluation of `shortWordEquivSigma`. -/
@[simp, grind =]
theorem shortWordEquivSigma_apply (B k : ℕ) (s : ShortWord B k) :
    shortWordEquivSigma B k s = ⟨⟨s.val.length, s.lt⟩, fun i ↦ s.val[i.1]'i.2⟩ := by rfl

/-- Inverse evaluation of `shortWordEquivSigma`. -/
@[simp, grind =]
theorem shortWordEquivSigma_symm_apply (B k : ℕ)
    (p : (r : Fin (k + 1)) × (Fin r.1 → Fin B)) :
    ((shortWordEquivSigma B k).symm p).val = List.ofFn p.2 := by rfl

/-- `ShortWord B k` is finite for all alphabet sizes `B` and block sizes `k + 1`. -/
instance instFiniteShortWord (B k : ℕ) : Finite (ShortWord B k) :=
  Finite.of_equiv _ (shortWordEquivSigma B k).symm

/-- Non-emptiness of `ShortWord B k`, witnessed by `shortWordNil B k`. -/
instance instInhabitedShortWord (B k : ℕ) : Inhabited (ShortWord B k) :=
  ⟨shortWordNil B k⟩

variable {D B k : ℕ} {β : Type u}

/-- Explicit Euclidean inverse decomposing `w : List (Fin B)` into complete `(k + 1)`-blocks
encoded in `List (Fin D)` and a strict remainder in `ShortWord B k`. -/
private def blockWordDecompInv (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (w : List (Fin B)) :
    List (Fin D) × ShortWord B k :=
  (List.ofFn fun i : Fin (w.length / (k + 1)) ↦
      e.symm (List.Vector.ofFn fun j : Fin (k + 1) ↦
        w[i.1 * (k + 1) + j.1]'(by
          have h1 : (i.1 + 1) * (k + 1) ≤ (w.length / (k + 1)) * (k + 1) :=
            Nat.mul_le_mul_right _ i.2
          have h2 : (w.length / (k + 1)) * (k + 1) ≤ w.length :=
            Nat.div_mul_le_self w.length (k + 1)
          linarith [j.2])),
    ⟨w.drop (w.length / (k + 1) * (k + 1)), by
      rw [List.length_drop]
      have hdiv : w.length / (k + 1) * (k + 1) + w.length % (k + 1) = w.length :=
        Nat.div_add_mod' w.length (k + 1)
      have hmod : w.length % (k + 1) < k + 1 := Nat.mod_lt w.length (Nat.succ_pos k)
      omega⟩)

/-- Exact Euclidean word-block decomposition bijection
`(List (Fin D) × ShortWord B k) ≃ List (Fin B)` sending `(u, s)` to
`TreeAut.blockEncodeWord e u ++ s.val`. -/
def blockWordDecompEquiv (e : Fin D ≃ List.Vector (Fin B) (k + 1)) :
    (List (Fin D) × ShortWord B k) ≃ List (Fin B) where
  toFun p := TreeAut.blockEncodeWord e p.1 ++ p.2.val
  invFun := blockWordDecompInv e
  left_inv p := by
    rcases p with ⟨u, s⟩
    have hlen : (TreeAut.blockEncodeWord e u ++ s.val).length =
        u.length * (k + 1) + s.val.length := by simp [TreeAut.length_blockEncodeWord]
    have hq : (TreeAut.blockEncodeWord e u ++ s.val).length / (k + 1) = u.length := by
      rw [hlen, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k),
        Nat.div_eq_of_lt s.lt, Nat.zero_add]
    refine Prod.ext ?_ ?_
    · refine List.ext_getElem (by dsimp only [blockWordDecompInv]; rw [List.length_ofFn, hq])
        fun i h₁ h₂ ↦ ?_
      simp only [blockWordDecompInv, List.getElem_ofFn]
      rw [Equiv.symm_apply_eq]
      apply List.Vector.ext
      intro j
      rw [List.Vector.get_ofFn]
      have hij : i * (k + 1) + j.1 < (TreeAut.blockEncodeWord e u).length := by
        rw [TreeAut.length_blockEncodeWord]
        have h1 : (i + 1) * (k + 1) ≤ u.length * (k + 1) := Nat.mul_le_mul_right _ h₂
        linarith [j.2]
      rw [List.getElem_append_left hij, getElem_blockEncodeWord_mul_add e u h₂ j.2]
    · ext : 1
      simp only [blockWordDecompInv, hq]
      rw [← TreeAut.length_blockEncodeWord e u, List.drop_left]
  right_inv w := by
    set m : ℕ := w.length / (k + 1) * (k + 1) with hm_def
    have hm_le : m ≤ w.length := Nat.div_mul_le_self w.length (k + 1)
    have htake : TreeAut.blockEncodeWord e (blockWordDecompInv e w).1 = w.take m := by
      have hlen : (TreeAut.blockEncodeWord e (blockWordDecompInv e w).1).length =
          (w.take m).length := by
        rw [TreeAut.length_blockEncodeWord, blockWordDecompInv, List.length_ofFn,
          List.length_take, Nat.min_eq_left hm_le, hm_def]
      refine List.ext_getElem hlen fun n h₁ h₂ ↦ ?_
      rw [getElem_blockEncodeWord, List.getElem_take]
      simp only [blockWordDecompInv, List.getElem_ofFn, Equiv.apply_symm_apply,
        List.Vector.get_ofFn]
      congr 1; exact Nat.div_add_mod' n (k + 1)
    calc
      TreeAut.blockEncodeWord e (blockWordDecompInv e w).1 ++ (blockWordDecompInv e w).2.val
          = w.take m ++ w.drop m := by rw [htake]; rfl
      _ = w := List.take_append_drop m w

/-- Forward evaluation of `blockWordDecompEquiv`. -/
@[simp, grind =]
theorem blockWordDecompEquiv_apply (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (p : List (Fin D) × ShortWord B k) :
    blockWordDecompEquiv e p = TreeAut.blockEncodeWord e p.1 ++ p.2.val := by rfl

/-- Applying `(blockWordDecompEquiv e).symm` to `TreeAut.blockEncodeWord e u ++ s.val` recovers
`(u, s)`. -/
@[simp, grind =]
theorem blockWordDecompEquiv_symm_apply_blockEncodeWord_append
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (u : List (Fin D)) (s : ShortWord B k) :
    (blockWordDecompEquiv e).symm (TreeAut.blockEncodeWord e u ++ s.val) = (u, s) :=
  (blockWordDecompEquiv e).symm_apply_apply (u, s)

/-- Applying `(blockWordDecompEquiv e).symm` to an exact block-encoded word
`TreeAut.blockEncodeWord e u` yields `(u, shortWordNil B k)`. -/
@[simp, grind =]
theorem blockWordDecompEquiv_symm_apply_blockEncodeWord
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (u : List (Fin D)) :
    (blockWordDecompEquiv e).symm (TreeAut.blockEncodeWord e u) = (u, shortWordNil B k) := by
  simpa using blockWordDecompEquiv_symm_apply_blockEncodeWord_append e u (shortWordNil B k)

/-- The block-quotient component of `(blockWordDecompEquiv e).symm w` has length
`w.length / (k + 1)`. -/
theorem blockWordDecompEquiv_symm_fst_length
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (w : List (Fin B)) :
    ((blockWordDecompEquiv e).symm w).1.length = w.length / (k + 1) := by
  have h := congrArg List.length ((blockWordDecompEquiv e).apply_symm_apply w)
  simp only [blockWordDecompEquiv_apply, List.length_append, TreeAut.length_blockEncodeWord] at h
  have hlt := ((blockWordDecompEquiv e).symm w).2.lt
  rw [← h, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hlt,
    Nat.zero_add]

/-- The remainder component of `(blockWordDecompEquiv e).symm w` has length `w.length % (k + 1)`. -/
theorem blockWordDecompEquiv_symm_snd_length
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (w : List (Fin B)) :
    ((blockWordDecompEquiv e).symm w).2.val.length = w.length % (k + 1) := by
  have h := congrArg List.length ((blockWordDecompEquiv e).apply_symm_apply w)
  simp only [blockWordDecompEquiv_apply, List.length_append, TreeAut.length_blockEncodeWord] at h
  have hlt := ((blockWordDecompEquiv e).symm w).2.lt
  rw [← h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Prepending a block-encoded word `TreeAut.blockEncodeWord e u` shifts the block-quotient
component of `(blockWordDecompEquiv e).symm` by `u` and preserves the remainder. -/
theorem blockWordDecompEquiv_symm_blockEncodeWord_append_any
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (u : List (Fin D)) (w : List (Fin B)) :
    (blockWordDecompEquiv e).symm (TreeAut.blockEncodeWord e u ++ w) =
      (u ++ ((blockWordDecompEquiv e).symm w).1, ((blockWordDecompEquiv e).symm w).2) := by
  apply (blockWordDecompEquiv e).injective
  rw [(blockWordDecompEquiv e).apply_symm_apply, blockWordDecompEquiv_apply,
    TreeAut.blockEncodeWord_append, List.append_assoc]
  congr 1; exact ((blockWordDecompEquiv e).apply_symm_apply w).symm

/-- Decomposing the length-`m * (k + 1) + r.1` prefix of `TreeAut.blockEncodeInf e π` yields
`(π.prefix m, shortWordTake e (π m) r)`. -/
@[simp, grind =]
theorem blockWordDecompEquiv_symm_prefix_blockEncodeInf
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (π : Data.Branch D) (m : ℕ) (r : Fin (k + 1)) :
    (blockWordDecompEquiv e).symm
        (Data.Branch.prefix (TreeAut.blockEncodeInf e π) (m * (k + 1) + r.1)) =
      (π.prefix m, shortWordTake e (π m) r) := by
  rw [branch_prefix_blockEncodeInf_add_lt e π m r.1 r.2, ← shortWordTake_val e (π m) r,
    blockWordDecompEquiv_symm_apply_blockEncodeWord_append]

/-- Pullback of a full `B`-ary tree `t` along `TreeAut.blockEncodeWord e` to a full `D`-ary
tree. -/
def blockPullbackTree (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) : Data.FullTree D β :=
  fun u ↦ t (TreeAut.blockEncodeWord e u)

/-- Definitional unfolding of `blockPullbackTree`. -/
theorem blockPullbackTree_def (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) :
    blockPullbackTree e t = fun u ↦ t (TreeAut.blockEncodeWord e u) := by rfl

/-- Evaluation of `blockPullbackTree e t` at `u` reads `t (TreeAut.blockEncodeWord e u)`. -/
@[simp, grind =]
theorem blockPullbackTree_apply (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) (u : List (Fin D)) :
    blockPullbackTree e t u = t (TreeAut.blockEncodeWord e u) := by rfl

/-- Lift of a full `D`-ary tree `T` to a full `B`-ary tree constant on each sub-block coset
`TreeAut.blockEncodeWord e u ++ s.val`. -/
def blockLiftTree (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D β) : Data.FullTree B β :=
  fun w ↦ T ((blockWordDecompEquiv e).symm w).1

/-- Definitional unfolding of `blockLiftTree`. -/
theorem blockLiftTree_def (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (T : Data.FullTree D β) :
    blockLiftTree e T = fun w ↦ T ((blockWordDecompEquiv e).symm w).1 := by rfl

/-- Evaluation of `blockLiftTree e T` at `w`. -/
@[simp, grind =]
theorem blockLiftTree_apply (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D β) (w : List (Fin B)) :
    blockLiftTree e T w = T ((blockWordDecompEquiv e).symm w).1 := by rfl

/-- Evaluating `blockLiftTree e T` at `TreeAut.blockEncodeWord e u ++ s.val` recovers `T u`. -/
theorem blockLiftTree_apply_blockEncodeWord_append (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D β) (u : List (Fin D)) (s : ShortWord B k) :
    blockLiftTree e T (TreeAut.blockEncodeWord e u ++ s.val) = T u := by
  simp [blockLiftTree_apply]

/-- Pulling back `blockLiftTree e T` recovers `T` identically. -/
@[simp, grind =]
theorem blockPullbackTree_blockLiftTree (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D β) :
    blockPullbackTree e (blockLiftTree e T) = T := by
  funext u; simp [blockPullbackTree_apply, blockLiftTree_apply]

/-- Taking a subtree at `TreeAut.blockEncodeWord e u` commutes with `blockLiftTree e`. -/
@[simp]
theorem blockLiftTree_subtree (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D β) (u : List (Fin D)) :
    (blockLiftTree e T).subtree (TreeAut.blockEncodeWord e u) = blockLiftTree e (T.subtree u) := by
  funext w
  simp [Data.FullTree.subtree_apply, blockLiftTree_apply,
    blockWordDecompEquiv_symm_blockEncodeWord_append_any]

/-- Covariant coarsening bijection `Data.FullTree B β ≃ Data.FullTree D (ShortWord B k → β)`
currying along `blockWordDecompEquiv e`. -/
def blockCoarsenEquiv (e : Fin D ≃ List.Vector (Fin B) (k + 1)) :
    Data.FullTree B β ≃ Data.FullTree D (ShortWord B k → β) :=
  (Equiv.arrowCongr (blockWordDecompEquiv e).symm (Equiv.refl β)).trans
    (Equiv.curry (List (Fin D)) (ShortWord B k) β)

/-- Forward evaluation of `blockCoarsenEquiv e`. -/
@[simp, grind =]
theorem blockCoarsenEquiv_apply (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) (u : List (Fin D)) (s : ShortWord B k) :
    blockCoarsenEquiv e t u s = t (TreeAut.blockEncodeWord e u ++ s.val) := by rfl

/-- Inverse evaluation of `blockCoarsenEquiv e`. -/
@[simp, grind =]
theorem blockCoarsenEquiv_symm_apply (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D (ShortWord B k → β)) (w : List (Fin B)) :
    (blockCoarsenEquiv e).symm T w =
      T ((blockWordDecompEquiv e).symm w).1 ((blockWordDecompEquiv e).symm w).2 := by rfl

/-- Evaluating `blockCoarsenEquiv e t u` at `shortWordNil B k` recovers `t` at the block-encoded
position `TreeAut.blockEncodeWord e u`. -/
theorem blockCoarsenEquiv_apply_nil (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) (u : List (Fin D)) :
    blockCoarsenEquiv e t u (shortWordNil B k) = t (TreeAut.blockEncodeWord e u) := by
  simp [blockCoarsenEquiv_apply]

/-- Inverse evaluation of `blockCoarsenEquiv e` on a decomposed word
`TreeAut.blockEncodeWord e u ++ s.val`. -/
theorem blockCoarsenEquiv_symm_apply_blockEncodeWord_append
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) (T : Data.FullTree D (ShortWord B k → β))
    (u : List (Fin D)) (s : ShortWord B k) :
    (blockCoarsenEquiv e).symm T (TreeAut.blockEncodeWord e u ++ s.val) = T u s := by
  simp [blockCoarsenEquiv_symm_apply]

/-- Subtree equivariance of `blockPullbackTree`: taking the subtree at `u` after pullback equals
pulling back the subtree at `TreeAut.blockEncodeWord e u`. -/
@[simp]
theorem fullTree_subtree_blockEncodeWord_simp (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) (u : List (Fin D)) :
    (blockPullbackTree e t).subtree u =
      blockPullbackTree e (t.subtree (TreeAut.blockEncodeWord e u)) := by
  funext v
  simp [Data.FullTree.subtree_apply, blockPullbackTree_apply, TreeAut.blockEncodeWord_append]

/-- Subtree equivariance of `blockCoarsenEquiv`: shifting a coarsened tree by `u` corresponds to
shifting the original tree by `TreeAut.blockEncodeWord e u`. -/
@[simp]
theorem blockCoarsenEquiv_subtree (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) (u : List (Fin D)) :
    (blockCoarsenEquiv e t).subtree u =
      blockCoarsenEquiv e (t.subtree (TreeAut.blockEncodeWord e u)) := by
  funext v s
  simp [Data.FullTree.subtree_apply, blockCoarsenEquiv_apply, TreeAut.blockEncodeWord_append,
    List.append_assoc]

/-- Inverse subtree equivariance of `blockCoarsenEquiv`. -/
theorem blockCoarsenEquiv_symm_subtree (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D (ShortWord B k → β)) (u : List (Fin D)) :
    ((blockCoarsenEquiv e).symm T).subtree (TreeAut.blockEncodeWord e u) =
      (blockCoarsenEquiv e).symm (T.subtree u) := by
  apply (blockCoarsenEquiv e).injective
  rw [← blockCoarsenEquiv_subtree, (blockCoarsenEquiv e).apply_symm_apply,
    (blockCoarsenEquiv e).apply_symm_apply]

/-- A fixed-length block equivalence `e : Fin D ≃ List.Vector (Fin B) (k + 1)` lifts to a
subtree-equivariant full-tree isomorphism `blockCoarsenEquiv e` recovering `t` at block-encoded
nodes via `shortWordNil B k`. -/
theorem blockEncodeEquiv_liftsTo_fullTreeIso (e : Fin D ≃ List.Vector (Fin B) (k + 1)) :
    Function.Bijective (blockCoarsenEquiv (β := β) e) ∧
    (∀ (t : Data.FullTree B β) (u : List (Fin D)),
      (blockCoarsenEquiv e t).subtree u =
        blockCoarsenEquiv e (t.subtree (TreeAut.blockEncodeWord e u))) ∧
    (∀ (t : Data.FullTree B β) (u : List (Fin D)),
      blockCoarsenEquiv e t u (shortWordNil B k) = t (TreeAut.blockEncodeWord e u)) :=
  ⟨(blockCoarsenEquiv e).bijective, blockCoarsenEquiv_subtree e, blockCoarsenEquiv_apply_nil e⟩

/-- Block coarsening preserves and reflects full-tree regularity. -/
theorem blockCoarsenEquiv_isRegular_iff (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) :
    (blockCoarsenEquiv e t).IsRegular ↔ t.IsRegular := by
  rw [Data.FullTree.isRegular_iff, Data.FullTree.isRegular_iff]
  constructor
  · intro hreg
    have hprod : (Set.range (blockCoarsenEquiv e t).subtree ×ˢ
        (Set.univ : Set (ShortWord B k))).Finite := hreg.prod Set.finite_univ
    let f : Data.FullTree D (ShortWord B k → β) × ShortWord B k → Data.FullTree B β :=
      fun p ↦ ((blockCoarsenEquiv e).symm p.1).subtree p.2.val
    refine (hprod.image f).subset ?_
    rintro _ ⟨w, rfl⟩
    set p := (blockWordDecompEquiv e).symm w with hp
    refine ⟨((blockCoarsenEquiv e t).subtree p.1, p.2), ⟨⟨p.1, rfl⟩, trivial⟩, ?_⟩
    dsimp only [f]
    rw [blockCoarsenEquiv_subtree, (blockCoarsenEquiv e).symm_apply_apply,
      Data.FullTree.subtree_append, ← blockWordDecompEquiv_apply, hp,
      (blockWordDecompEquiv e).apply_symm_apply]
  · intro hreg
    refine (hreg.image (blockCoarsenEquiv e)).subset ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨t.subtree (TreeAut.blockEncodeWord e u), ⟨TreeAut.blockEncodeWord e u, rfl⟩,
      (blockCoarsenEquiv_subtree e t u).symm⟩

/-- Pulling back a regular full tree along `TreeAut.blockEncodeWord e` yields a regular full
tree. -/
theorem blockPullbackTree_isRegular (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    {t : Data.FullTree B β} (ht : t.IsRegular) :
    (blockPullbackTree e t).IsRegular := by
  have hcoarsen : (blockCoarsenEquiv e t).IsRegular :=
    (blockCoarsenEquiv_isRegular_iff e t).mpr ht
  simpa [blockPullbackTree_def] using
    hcoarsen.comp (fun f : ShortWord B k → β ↦ f (shortWordNil B k))

/-- `blockLiftTree e T` is regular if and only if `T` is regular. -/
theorem blockLiftTree_isRegular_iff (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D β) :
    (blockLiftTree e T).IsRegular ↔ T.IsRegular := by
  constructor
  · intro h
    simpa [blockPullbackTree_blockLiftTree] using blockPullbackTree_isRegular e h
  · intro h
    rw [← blockCoarsenEquiv_isRegular_iff e]
    have hcomp : blockCoarsenEquiv e (blockLiftTree e T) =
        fun u ↦ (fun _ : ShortWord B k ↦ T u) := by
      funext u s; simp [blockCoarsenEquiv_apply, blockLiftTree_apply]
    rw [hcomp]
    exact h.comp (fun a _ ↦ a)

/-- Canonical bijection `Fin (B ^ (k + 1)) ≃ List.Vector (Fin B) (k + 1)` obtained by factoring
through length-`(k + 1)` tuples `Fin (k + 1) → Fin B`. -/
noncomputable def levelCoarsenBlockEquiv (B k : ℕ) :
    Fin (B ^ (k + 1)) ≃ List.Vector (Fin B) (k + 1) :=
  (Fintype.equivFinOfCardEq (α := Fin (k + 1) → Fin B) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).symm.trans
    { toFun := List.Vector.ofFn
      invFun := fun v i ↦ v.get i
      left_inv := fun f ↦ by funext i; exact List.Vector.get_ofFn f i
      right_inv := fun v ↦ by
        apply List.Vector.ext; intro i
        exact List.Vector.get_ofFn (fun j ↦ v.get j) i }

/-- Canonical `(k + 1)`-step level coarsening isomorphism on full `B`-ary trees. -/
noncomputable def levelCoarsenFullTreeEquiv (B k : ℕ) (β : Type u) :
    Data.FullTree B β ≃ Data.FullTree (B ^ (k + 1)) (ShortWord B k → β) :=
  blockCoarsenEquiv (levelCoarsenBlockEquiv B k)

/-- Definitional unfolding of `levelCoarsenFullTreeEquiv`. -/
theorem levelCoarsenFullTreeEquiv_def (B k : ℕ) (β : Type u) :
    levelCoarsenFullTreeEquiv B k β = blockCoarsenEquiv (levelCoarsenBlockEquiv B k) := by rfl

/-- Canonical `(k + 1)`-step level coarsening preserves and reflects regularity. -/
theorem levelCoarsenFullTreeEquiv_isRegular_iff (B k : ℕ) {β : Type u} (t : Data.FullTree B β) :
    (levelCoarsenFullTreeEquiv B k β t).IsRegular ↔ t.IsRegular :=
  blockCoarsenEquiv_isRegular_iff (levelCoarsenBlockEquiv B k) t

end WordDecompositionAndCoarsening

/-! ### 3. Büchi Acceptance and `infOften` Preservation -/

section BuchiAcceptance

variable {D B k : ℕ} {β : Type u}

/-- Büchi acceptance of a branch `π` in a full tree `t` with respect to an accepting label set
`F : Set β`: some label in `F` occurs infinitely often along `π`. -/
def BuchiAccepted (F : Set β) (t : Data.FullTree D β) (π : Data.Branch D) : Prop :=
  (t.infOften π ∩ F).Nonempty

/-- Definitional unfolding of `BuchiAccepted`. -/
theorem buchiAccepted_def (F : Set β) (t : Data.FullTree D β) (π : Data.Branch D) :
    BuchiAccepted F t π = (t.infOften π ∩ F).Nonempty := by rfl

/-- Characterisation of `BuchiAccepted F t π` via an accepting label occurring infinitely often
along `π`. -/
@[grind =]
theorem buchiAccepted_iff (F : Set β) (t : Data.FullTree D β) (π : Data.Branch D) :
    BuchiAccepted F t π ↔ ∃ a ∈ F, a ∈ t.infOften π := by
  simp only [BuchiAccepted, Set.Nonempty, Set.mem_inter_iff]
  exact ⟨fun ⟨a, ha, hF⟩ ↦ ⟨a, hF, ha⟩, fun ⟨a, hF, ha⟩ ↦ ⟨a, ha, hF⟩⟩

/-- Büchi acceptance on `t.subtree u` along `π` agrees with Büchi acceptance on `t` along
`Data.Branch.prepend u π`. -/
theorem buchiAccepted_subtree_iff (F : Set β) (t : Data.FullTree D β)
    (u : List (Fin D)) (π : Data.Branch D) :
    BuchiAccepted F (t.subtree u) π ↔ BuchiAccepted F t (Data.Branch.prepend u π) := by
  simp [BuchiAccepted, Data.FullTree.infOften_subtree]

/-- Exact characterization of labels occurring infinitely often along a block-encoded branch
`TreeAut.blockEncodeInf e π`: `a` appears infinitely often iff some fixed sub-block offset
`r : Fin (k + 1)` yields `a` at infinitely many block depths `m`. -/
theorem fullTree_infOften_blockCoding_iff (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) (π : Data.Branch D) (a : β) :
    a ∈ t.infOften (TreeAut.blockEncodeInf e π) ↔
      ∃ r : Fin (k + 1), ∀ M : ℕ, ∃ m ≥ M,
        blockCoarsenEquiv e t (π.prefix m) (shortWordTake e (π m) r) = a := by
  rw [Data.FullTree.mem_infOften_iff]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    choose M hM using hnot
    obtain ⟨N₀, hN₀⟩ := (Set.finite_range M).bddAbove
    obtain ⟨n, hn_ge, hn_eq⟩ := h (N₀ * (k + 1))
    set m : ℕ := n / (k + 1) with hm_def
    set r : Fin (k + 1) := ⟨n % (k + 1), Nat.mod_lt n (Nat.succ_pos k)⟩
    have hm_ge_N₀ : N₀ ≤ m := by
      rw [hm_def, Nat.le_div_iff_mul_le (Nat.succ_pos k)]; exact hn_ge
    have hm_ge : M r ≤ m := le_trans (hN₀ ⟨r, rfl⟩) hm_ge_N₀
    have hn_decomp : m * (k + 1) + r.1 = n := Nat.div_add_mod' n (k + 1)
    have hval : blockCoarsenEquiv e t (π.prefix m) (shortWordTake e (π m) r) = a := by
      rw [blockCoarsenEquiv_apply, shortWordTake_val,
        ← branch_prefix_blockEncodeInf_add_lt e π m r.1 r.2, hn_decomp]
      exact hn_eq
    exact hM r m hm_ge hval
  · rintro ⟨r, hr⟩ N
    obtain ⟨m, hm_ge, hm_eq⟩ := hr N
    refine ⟨m * (k + 1) + r.1, ?_, ?_⟩
    · have hmul : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
      omega
    · rw [branch_prefix_blockEncodeInf_add_lt e π m r.1 r.2, ← shortWordTake_val e (π m) r]
      exact (blockCoarsenEquiv_apply e t (π.prefix m) (shortWordTake e (π m) r)).symm.trans hm_eq

/-- Every label occurring infinitely often along `π` in `blockPullbackTree e t` also occurs
infinitely often along `TreeAut.blockEncodeInf e π` in `t`. -/
theorem blockPullbackTree_infOften_subset (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (t : Data.FullTree B β) (π : Data.Branch D) :
    (blockPullbackTree e t).infOften π ⊆ t.infOften (TreeAut.blockEncodeInf e π) := by
  intro a ha
  rw [fullTree_infOften_blockCoding_iff]
  refine ⟨0, fun M ↦ ?_⟩
  rw [Data.FullTree.mem_infOften_iff] at ha
  obtain ⟨m, hm, hEq⟩ := ha M
  exact ⟨m, hm, by simpa [shortWordTake_zero, blockCoarsenEquiv_apply_nil] using hEq⟩

/-- Büchi acceptance of `π` in `blockPullbackTree e t` implies Büchi acceptance of
`TreeAut.blockEncodeInf e π` in `t`. -/
theorem buchiAccepted_of_blockPullbackTree (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (F : Set β) (t : Data.FullTree B β) (π : Data.Branch D)
    (h : BuchiAccepted F (blockPullbackTree e t) π) :
    BuchiAccepted F t (TreeAut.blockEncodeInf e π) := by
  rw [buchiAccepted_iff] at h ⊢
  rcases h with ⟨a, hF, ha⟩
  exact ⟨a, hF, blockPullbackTree_infOften_subset e t π ha⟩

/-- Lifting `T : Data.FullTree D β` via `blockLiftTree e` preserves `infOften` identically along
block-encoded branches. -/
theorem blockLiftTree_infOften_blockEncodeInf (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (T : Data.FullTree D β) (π : Data.Branch D) :
    (blockLiftTree e T).infOften (TreeAut.blockEncodeInf e π) = T.infOften π := by
  ext a
  rw [fullTree_infOften_blockCoding_iff, Data.FullTree.mem_infOften_iff]
  constructor
  · rintro ⟨r, hr⟩ M
    obtain ⟨m, hm, hEq⟩ := hr M
    rw [blockCoarsenEquiv_apply, blockLiftTree_apply_blockEncodeWord_append] at hEq
    exact ⟨m, hm, hEq⟩
  · intro h
    refine ⟨0, fun M ↦ ?_⟩
    obtain ⟨m, hm, hEq⟩ := h M
    refine ⟨m, hm, ?_⟩
    rw [blockCoarsenEquiv_apply, blockLiftTree_apply_blockEncodeWord_append]
    exact hEq

/-- Büchi acceptance is preserved and reflected by `blockLiftTree e` along block-encoded
branches. -/
theorem buchiAccepted_blockLiftTree_iff (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (F : Set β) (T : Data.FullTree D β) (π : Data.Branch D) :
    BuchiAccepted F (blockLiftTree e T) (TreeAut.blockEncodeInf e π) ↔
      BuchiAccepted F T π := by
  simp [BuchiAccepted, blockLiftTree_infOften_blockEncodeInf]

/-- Exact Büchi acceptance equivalence for an arbitrary full tree `t : Data.FullTree B β` along
`TreeAut.blockEncodeInf e π` in terms of `blockCoarsenEquiv e t`. -/
theorem buchiAccepted_blockCoarsen_iff (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (F : Set β) (t : Data.FullTree B β) (π : Data.Branch D) :
    BuchiAccepted F t (TreeAut.blockEncodeInf e π) ↔
      ∃ r : Fin (k + 1), ∃ a ∈ F, ∀ M : ℕ, ∃ m ≥ M,
        blockCoarsenEquiv e t (π.prefix m) (shortWordTake e (π m) r) = a := by
  rw [buchiAccepted_iff]
  constructor
  · rintro ⟨a, hF, ha⟩
    rw [fullTree_infOften_blockCoding_iff] at ha
    rcases ha with ⟨r, hr⟩
    exact ⟨r, a, hF, hr⟩
  · rintro ⟨r, a, hF, hr⟩
    exact ⟨a, hF, (fullTree_infOften_blockCoding_iff e t π a).mpr ⟨r, hr⟩⟩

end BuchiAcceptance

/-! ### 4. Rooted-Tree Automorphism Action on Full Trees and Intertwining -/

section TreeAutAction

variable {D B k : ℕ} {β : Type u}

/-- Left action of a rooted-tree automorphism `g : TreeAut (Fin D)` on `Data.FullTree D β` by
precomposition with `g⁻¹`. -/
def treeAutActFullTree (g : TreeAut (Fin D)) (t : Data.FullTree D β) : Data.FullTree D β :=
  fun u ↦ t (g⁻¹ u)

/-- Definitional unfolding of `treeAutActFullTree`. -/
theorem treeAutActFullTree_def (g : TreeAut (Fin D)) (t : Data.FullTree D β) :
    treeAutActFullTree g t = fun u ↦ t (g⁻¹ u) := by rfl

/-- Evaluation of `treeAutActFullTree g t` at `u` equals `t (g⁻¹ u)`. -/
@[simp, grind =]
theorem treeAutActFullTree_apply (g : TreeAut (Fin D)) (t : Data.FullTree D β)
    (u : List (Fin D)) :
    treeAutActFullTree g t u = t (g⁻¹ u) := by rfl

/-- The identity rooted-tree automorphism acts trivially on `Data.FullTree D β`. -/
@[simp, grind =]
theorem treeAutActFullTree_one (t : Data.FullTree D β) :
    treeAutActFullTree (1 : TreeAut (Fin D)) t = t := by
  funext u; simp [treeAutActFullTree_apply]

/-- Compatibility of `treeAutActFullTree` with group multiplication in `TreeAut (Fin D)`. -/
@[simp, grind =]
theorem treeAutActFullTree_mul (g h : TreeAut (Fin D)) (t : Data.FullTree D β) :
    treeAutActFullTree (g * h) t = treeAutActFullTree g (treeAutActFullTree h t) := by
  funext u; simp [treeAutActFullTree_apply, mul_inv_rev, TreeAut.mul_apply]

/-- Left cancellation of `treeAutActFullTree g⁻¹` with `treeAutActFullTree g`. -/
@[simp]
theorem treeAutActFullTree_inv_self (g : TreeAut (Fin D)) (t : Data.FullTree D β) :
    treeAutActFullTree g⁻¹ (treeAutActFullTree g t) = t := by
  rw [← treeAutActFullTree_mul, inv_mul_cancel, treeAutActFullTree_one]

/-- Right cancellation of `treeAutActFullTree g` with `treeAutActFullTree g⁻¹`. -/
@[simp]
theorem treeAutActFullTree_self_inv (g : TreeAut (Fin D)) (t : Data.FullTree D β) :
    treeAutActFullTree g (treeAutActFullTree g⁻¹ t) = t := by
  rw [← treeAutActFullTree_mul, mul_inv_cancel, treeAutActFullTree_one]

/-- Subtree equivariance of `treeAutActFullTree` with respect to `TreeAut.restrict`. -/
theorem treeAutActFullTree_subtree (g : TreeAut (Fin D)) (t : Data.FullTree D β)
    (u : List (Fin D)) :
    (treeAutActFullTree g t).subtree u =
      treeAutActFullTree (g.restrict (g⁻¹ u)) (t.subtree (g⁻¹ u)) := by
  funext v
  simp [Data.FullTree.subtree_apply, treeAutActFullTree_apply, TreeAut.apply_append,
    TreeAut.restrict_inv]

/-- Simultaneous action of `g : TreeAut (Fin D)` on a full tree `t` and a branch `π` preserves
`infOften` identically. -/
@[simp]
theorem treeAutActFullTree_infOften_smul (g : TreeAut (Fin D)) (t : Data.FullTree D β)
    (π : Data.Branch D) :
    (treeAutActFullTree g t).infOften (g • π) = t.infOften π := by
  ext a
  rw [Data.FullTree.mem_infOften_iff, Data.FullTree.mem_infOften_iff]
  have hstep : ∀ n : ℕ,
      treeAutActFullTree g t (Data.Branch.prefix (g • π) n) = t (π.prefix n) := by
    intro n
    rw [treeAutActFullTree_apply, branch_prefix_eq_wordPrefix, TreeAut.wordPrefix_smul,
      TreeAut.inv_apply_self, ← branch_prefix_eq_wordPrefix]
  simp only [hstep]

/-- Simultaneous action of `g : TreeAut (Fin D)` on `t` and `π` preserves and reflects Büchi
acceptance. -/
theorem buchiAccepted_treeAutActFullTree_iff (g : TreeAut (Fin D)) (F : Set β)
    (t : Data.FullTree D β) (π : Data.Branch D) :
    BuchiAccepted F (treeAutActFullTree g t) (g • π) ↔ BuchiAccepted F t π := by
  simp [BuchiAccepted, treeAutActFullTree_infOften_smul]

/-- Elementwise intertwining of `blockPullbackTree e` with `treeAutActFullTree` for a pair of
automorphisms `(g, h)` intertwining `TreeAut.blockEncodeWord e`. -/
theorem blockPullbackTree_treeAutActFullTree_of_intertwine
    (e : Fin D ≃ List.Vector (Fin B) (k + 1)) {g : TreeAut (Fin D)} {h : TreeAut (Fin B)}
    (hint : ∀ u : List (Fin D), h (TreeAut.blockEncodeWord e u) = TreeAut.blockEncodeWord e (g u))
    (t : Data.FullTree B β) :
    blockPullbackTree e (treeAutActFullTree h t) =
      treeAutActFullTree g (blockPullbackTree e t) := by
  funext u
  have hinv : h⁻¹ (TreeAut.blockEncodeWord e u) = TreeAut.blockEncodeWord e (g⁻¹ u) := by
    rw [TreeAut.inv_apply_eq_iff, hint (g⁻¹ u), TreeAut.apply_inv_self]
  simp [blockPullbackTree_apply, treeAutActFullTree_apply, hinv]

/-- Intertwining of `blockPullbackTree e` with `treeAutActFullTree` for every element of
`TreeAut.blockEncodeIntertwineSubgroup e φ ψ`. -/
theorem blockPullbackTree_treeAutActFullTree_of_mem_intertwineSubgroup
    {G : Type*} [Group G] (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (φ : G →* TreeAut (Fin D)) (ψ : G →* TreeAut (Fin B))
    {a : G} (ha : a ∈ TreeAut.blockEncodeIntertwineSubgroup e φ ψ)
    (t : Data.FullTree B β) :
    blockPullbackTree e (treeAutActFullTree (ψ a) t) =
      treeAutActFullTree (φ a) (blockPullbackTree e t) :=
  blockPullbackTree_treeAutActFullTree_of_intertwine e
    ((TreeAut.mem_blockEncodeIntertwineSubgroup_iff e φ ψ).mp ha) t

/-- Intertwining of `blockLiftTree e` with `treeAutActFullTree` for every element of
`TreeAut.blockEncodeIntertwineSubgroup e φ ψ`. -/
theorem blockLiftTree_treeAutActFullTree_of_mem_intertwineSubgroup
    {G : Type*} [Group G] (e : Fin D ≃ List.Vector (Fin B) (k + 1))
    (φ : G →* TreeAut (Fin D)) (ψ : G →* TreeAut (Fin B))
    {a : G} (ha : a ∈ TreeAut.blockEncodeIntertwineSubgroup e φ ψ)
    (T : Data.FullTree D β) :
    treeAutActFullTree (ψ a) (blockLiftTree e T) =
      blockLiftTree e (treeAutActFullTree (φ a) T) := by
  have hint := (TreeAut.mem_blockEncodeIntertwineSubgroup_iff e φ ψ).mp ha
  have hinv : ∀ u : List (Fin D),
      (ψ a)⁻¹ (TreeAut.blockEncodeWord e u) = TreeAut.blockEncodeWord e ((φ a)⁻¹ u) := by
    intro u; rw [TreeAut.inv_apply_eq_iff, hint ((φ a)⁻¹ u), TreeAut.apply_inv_self]
  funext w
  set p := (blockWordDecompEquiv e).symm w with hp
  have hw : w = TreeAut.blockEncodeWord e p.1 ++ p.2.val := by
    rw [← blockWordDecompEquiv_apply, hp, (blockWordDecompEquiv e).apply_symm_apply]
  let s' : ShortWord B k :=
    ⟨(ψ a)⁻¹.restrict (TreeAut.blockEncodeWord e p.1) p.2.val, by
      rw [TreeAut.length_apply]; exact p.2.lt⟩
  rw [treeAutActFullTree_apply, blockLiftTree_apply, blockLiftTree_apply,
    treeAutActFullTree_apply]
  conv_lhs => rw [hw]
  rw [TreeAut.apply_append, hinv p.1]
  have hs' : ((ψ a)⁻¹.restrict (TreeAut.blockEncodeWord e p.1) p.2.val) = s'.val := rfl
  rw [hs', blockWordDecompEquiv_symm_apply_blockEncodeWord_append]

end TreeAutAction

/-! ### 5. Concrete Binary-to-Quaternary Non-Vacuity and Sharpness Witness -/

section ConcreteWitness

/-- Explicit binary-to-quaternary 2-bit block equivalence `Fin 4 ≃ List.Vector (Fin 2) 2`:
`0 ↦ [0, 0]`, `1 ↦ [0, 1]`, `2 ↦ [1, 0]`, `3 ↦ [1, 1]`. -/
def quaternaryToBinaryBlockEquiv : Fin 4 ≃ List.Vector (Fin 2) 2 where
  toFun
    | ⟨0, _⟩ => ⟨[0, 0], rfl⟩
    | ⟨1, _⟩ => ⟨[0, 1], rfl⟩
    | ⟨2, _⟩ => ⟨[1, 0], rfl⟩
    | ⟨3, _⟩ => ⟨[1, 1], rfl⟩
  invFun v := ⟨2 * (v.get 0).1 + (v.get 1).1, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv v := by
    rcases v with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hl
    fin_cases a <;> fin_cases b <;> rfl

/-- Evaluation of `quaternaryToBinaryBlockEquiv` at `0 : Fin 4`. -/
@[simp]
theorem quaternaryToBinaryBlockEquiv_zero :
    (quaternaryToBinaryBlockEquiv 0).toList = [0, 0] := by rfl

/-- Evaluation of `quaternaryToBinaryBlockEquiv` at `1 : Fin 4`. -/
@[simp]
theorem quaternaryToBinaryBlockEquiv_one :
    (quaternaryToBinaryBlockEquiv 1).toList = [0, 1] := by rfl

/-- Evaluation of `quaternaryToBinaryBlockEquiv` at `2 : Fin 4`. -/
@[simp]
theorem quaternaryToBinaryBlockEquiv_two :
    (quaternaryToBinaryBlockEquiv 2).toList = [1, 0] := by rfl

/-- Evaluation of `quaternaryToBinaryBlockEquiv` at `3 : Fin 4`. -/
@[simp]
theorem quaternaryToBinaryBlockEquiv_three :
    (quaternaryToBinaryBlockEquiv 3).toList = [1, 1] := by rfl

/-- Auxiliary non-constant binary full tree labeling a node `true` iff its path ends with `1`. -/
private def endsWithOneTree : Data.FullTree 2 Bool :=
  fun w ↦
    match w.reverse with
    | 1 :: _ => true
    | _ => false

private theorem endsWithOneTree_nil : endsWithOneTree [] = false := rfl

private theorem endsWithOneTree_append_singleton (u : List (Fin 2)) (b : Fin 2) :
    endsWithOneTree (u ++ [b]) = decide (b = 1) := by
  unfold endsWithOneTree
  rw [List.reverse_append]
  fin_cases b <;> rfl

private theorem endsWithOneTree_append_cons (u : List (Fin 2)) (x : Fin 2) (xs : List (Fin 2)) :
    endsWithOneTree (u ++ x :: xs) = endsWithOneTree (x :: xs) := by
  unfold endsWithOneTree
  rw [List.reverse_append]
  cases hr : (x :: xs).reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) (List.cons_ne_nil _ _)
  | cons y ys => fin_cases y <;> rfl

private theorem endsWithOneTree_isRegular : endsWithOneTree.IsRegular := by
  rw [Data.FullTree.isRegular_iff]
  have hsub : Set.range endsWithOneTree.subtree ⊆
      {endsWithOneTree.subtree [], endsWithOneTree.subtree [1]} := by
    rintro _ ⟨u, rfl⟩
    cases hu : u.reverse with
    | nil =>
      left
      funext v
      simp [List.reverse_eq_nil_iff.mp hu]
    | cons b r =>
      have hu' : u = r.reverse ++ [b] := by
        simpa [List.reverse_cons] using congrArg List.reverse hu
      fin_cases b
      · left
        funext v
        cases v with
        | nil =>
          simp [Data.FullTree.subtree_apply, hu', endsWithOneTree_append_singleton,
            endsWithOneTree_nil]
        | cons x xs =>
          simp [Data.FullTree.subtree_apply, endsWithOneTree_append_cons]
      · right
        funext v
        cases v with
        | nil =>
          simp only [Data.FullTree.subtree_apply, List.append_nil, hu',
            endsWithOneTree_append_singleton]
          rfl
        | cons x xs =>
          rw [Data.FullTree.subtree_apply, Data.FullTree.subtree_apply,
            endsWithOneTree_append_cons]
          exact (endsWithOneTree_append_cons [1] x xs).symm
  exact ((Set.finite_singleton _).union (Set.finite_singleton _)).subset hsub

private theorem blockEncodeInf_const_three :
    TreeAut.blockEncodeInf quaternaryToBinaryBlockEquiv (fun _ : ℕ ↦ (3 : Fin 4)) =
      fun _ : ℕ ↦ (1 : Fin 2) := by
  funext n
  rw [TreeAut.blockEncodeInf_def]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [quaternaryToBinaryBlockEquiv, h] <;> rfl

private theorem blockEncodeInf_const_zero :
    TreeAut.blockEncodeInf quaternaryToBinaryBlockEquiv (fun _ : ℕ ↦ (0 : Fin 4)) =
      fun _ : ℕ ↦ (0 : Fin 2) := by
  funext n
  rw [TreeAut.blockEncodeInf_def]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [quaternaryToBinaryBlockEquiv, h] <;> rfl

/-- Concrete binary-to-quaternary non-vacuity and sharpness witness exhibiting:
1. A non-constant regular binary full tree `t : Data.FullTree 2 Bool` with regular coarsening
   `blockCoarsenEquiv quaternaryToBinaryBlockEquiv t`, round-trip, and subtree equivariance;
2. Exact `blockEncodeInf_prepend` evaluation on prefix `[1, 2]`;
3. Büchi acceptance separation between quaternary branches `π₁` (accepted) and `π₂` (rejected);
4. Strictness of `blockPullbackTree_infOften_subset` along branch `π₃` (accepted in `t` at odd
   sub-block offset `r = 1`, rejected in `blockPullbackTree`);
5. Non-triviality of `ShortWord 2 1` via three distinct elements. -/
private theorem binaryToQuaternary_blockTree_witness :
    ∃ (t : Data.FullTree 2 Bool) (π₁ π₂ π₃ : Data.Branch 4),
      t [] ≠ t [1] ∧
      t.IsRegular ∧
      (blockCoarsenEquiv quaternaryToBinaryBlockEquiv t).IsRegular ∧
      (blockCoarsenEquiv quaternaryToBinaryBlockEquiv).symm
        (blockCoarsenEquiv quaternaryToBinaryBlockEquiv t) = t ∧
      (blockCoarsenEquiv quaternaryToBinaryBlockEquiv t).subtree [1, 2] =
        blockCoarsenEquiv quaternaryToBinaryBlockEquiv
          (t.subtree (TreeAut.blockEncodeWord quaternaryToBinaryBlockEquiv [1, 2])) ∧
      TreeAut.blockEncodeInf quaternaryToBinaryBlockEquiv (Data.Branch.prepend [1, 2] π₁) =
        Data.Branch.prepend [0, 1, 1, 0]
          (TreeAut.blockEncodeInf quaternaryToBinaryBlockEquiv π₁) ∧
      BuchiAccepted {true} t (TreeAut.blockEncodeInf quaternaryToBinaryBlockEquiv π₁) ∧
      ¬ BuchiAccepted {true} t (TreeAut.blockEncodeInf quaternaryToBinaryBlockEquiv π₂) ∧
      BuchiAccepted {true} t (TreeAut.blockEncodeInf quaternaryToBinaryBlockEquiv π₃) ∧
      ¬ BuchiAccepted {true} (blockPullbackTree quaternaryToBinaryBlockEquiv t) π₃ ∧
      ∃ (s₀ s₁ s₂ : ShortWord 2 1), s₀ ≠ s₁ ∧ s₀ ≠ s₂ ∧ s₁ ≠ s₂ := by
  refine ⟨endsWithOneTree, fun _ ↦ 3, fun _ ↦ 0, fun _ ↦ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · decide
  · exact endsWithOneTree_isRegular
  · exact (blockCoarsenEquiv_isRegular_iff quaternaryToBinaryBlockEquiv endsWithOneTree).mpr
      endsWithOneTree_isRegular
  · exact (blockCoarsenEquiv quaternaryToBinaryBlockEquiv).symm_apply_apply endsWithOneTree
  · exact blockCoarsenEquiv_subtree quaternaryToBinaryBlockEquiv endsWithOneTree [1, 2]
  · rw [blockEncodeInf_prepend]
    simp [TreeAut.blockEncodeWord_cons, TreeAut.blockEncodeWord_nil]
  · rw [buchiAccepted_iff]
    refine ⟨true, rfl, ?_⟩
    rw [blockEncodeInf_const_three, Data.FullTree.mem_infOften_iff]
    intro N
    refine ⟨N + 1, by omega, ?_⟩
    rw [Data.Branch.prefix_succ, endsWithOneTree_append_singleton]
    rfl
  · rw [buchiAccepted_iff]
    rintro ⟨a, ha, hinf⟩
    subst ha
    rw [blockEncodeInf_const_zero, Data.FullTree.mem_infOften_iff] at hinf
    obtain ⟨n, -, hn⟩ := hinf 0
    cases n with
    | zero => simp [Data.Branch.prefix_zero, endsWithOneTree_nil] at hn
    | succ n =>
      rw [Data.Branch.prefix_succ, endsWithOneTree_append_singleton] at hn
      simp at hn
  · rw [buchiAccepted_blockCoarsen_iff]
    refine ⟨⟨1, by omega⟩, true, rfl, fun M ↦ ⟨M, le_rfl, ?_⟩⟩
    rw [blockCoarsenEquiv_apply, shortWordTake_val]
    have htake : (quaternaryToBinaryBlockEquiv (2 : Fin 4)).toList.take 1 = [1] := by
      rw [quaternaryToBinaryBlockEquiv_two]
      rfl
    rw [htake, endsWithOneTree_append_singleton]
    rfl
  · rw [buchiAccepted_iff]
    rintro ⟨a, ha, hinf⟩
    subst ha
    rw [Data.FullTree.mem_infOften_iff] at hinf
    obtain ⟨m, -, hm⟩ := hinf 0
    cases m with
    | zero =>
      simp [blockPullbackTree_apply, Data.Branch.prefix_zero, TreeAut.blockEncodeWord_nil,
        endsWithOneTree_nil] at hm
    | succ m =>
      rw [blockPullbackTree_apply, Data.Branch.prefix_succ, TreeAut.blockEncodeWord_append] at hm
      have h2 : TreeAut.blockEncodeWord quaternaryToBinaryBlockEquiv [2] = [1, 0] := by
        simp [TreeAut.blockEncodeWord_cons, TreeAut.blockEncodeWord_nil]
      rw [h2] at hm
      have hsplit : TreeAut.blockEncodeWord quaternaryToBinaryBlockEquiv
          (Data.Branch.prefix (fun _ : ℕ ↦ (2 : Fin 4)) m) ++ [1, 0] =
          (TreeAut.blockEncodeWord quaternaryToBinaryBlockEquiv
            (Data.Branch.prefix (fun _ : ℕ ↦ (2 : Fin 4)) m) ++ [1]) ++ [0] := by
        simp [List.append_assoc]
      rw [hsplit, endsWithOneTree_append_singleton] at hm
      simp at hm
  · refine ⟨shortWordNil 2 1, ⟨[0], by decide⟩, ⟨[1], by decide⟩, ?_, ?_, ?_⟩
    · intro h; exact absurd (congrArg ShortWord.val h) (by decide)
    · intro h; exact absurd (congrArg ShortWord.val h) (by decide)
    · intro h; exact absurd (congrArg ShortWord.val h) (by decide)

end ConcreteWitness

end PaperLib.Data.TreeAutSiloInterop

end
