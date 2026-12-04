module

public import PaperLib.SetTheory.Descriptive.PrunedTreeDeterminacy

import PaperLib.SetTheory.Descriptive.PrunedTree
import PaperLib.SetTheory.FineStructureDeterminacy.BorelCovering
import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.SetTheory.Descriptive.Tree

/-!
# Direct Gale–Stewart Open and Closed Determinacy on Pruned Trees

Develops under standard Lean axioms direct Gale–Stewart determinacy on arbitrary pruned trees
(`Descriptive.PrunedTree`):
- subtree restriction (`subPrunedTree`),
- Moschovakis one-step and transfinite winning-position operators (`openWinStepTree`,
  `openWinPosTree`, `openWinPosTreeInf`),
- Hartogs stabilization at cardinality `≤ max ℵ₀ #T.Alpha` (`exists_openWinPosTree_stabilize_card`),
- entering ordinal game rank (`openWinRankTree`),
- direct open determinacy on pruned trees (`galeStewart_open_determinedIn_tree`), and
- first-move subtree decomposition (`isDeterminedIn_of_forall_firstMove_tree`) yielding direct
  closed determinacy on pruned trees (`galeStewart_closed_determinedIn_tree`).
-/

universe u v w

public section

open Order Cardinal Function PiNat Set TopologicalSpace Topology

namespace SetTheory.ErdosRadoBorelDeterm

private lemma seqPrefix_take_succ {A : Type*} (x : ℕ → A) (n : ℕ) :
    (Descriptive.seqPrefix x (n + 1)).take n = Descriptive.seqPrefix x n := by
  rw [Descriptive.take_seqPrefix, Nat.min_eq_left (Nat.le_succ n)]

private lemma seqPrefix_cons_tail {A : Type*} (x : ℕ → A) (n : ℕ) :
    Descriptive.seqPrefix x (n + 1) =
      x 0 :: Descriptive.seqPrefix (fun i ↦ x (1 + i)) n := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix]; rcases i with _ | i <;> simp [Nat.add_comm]

private noncomputable def strategyOneOfFn (T : Descriptive.PrunedTree)
    (f : List T.Alpha → T.Alpha)
    (hf : ∀ u ∈ T.tree, Even u.length → u ++ [f u] ∈ T.tree) :
    Descriptive.StrategyOne T where
  tree := ⟨{ u | u ∈ T.tree ∧
      ∀ j : ℕ, (hj : 2 * j < u.length) → u[2 * j] = f (u.take (2 * j)) },
    fun u _ ⟨huT, hs⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, fun j hj ↦ by
      have h1 := hs j (by simp; omega)
      rwa [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨T.nonempty, fun _ hj ↦ absurd hj (by simp)⟩
  even_unique := fun u hu he ↦ ⟨f u, ⟨hf u hu.1 he, fun j hj ↦ by
    rcases lt_or_eq_of_le (show 2 * j ≤ u.length by simp at hj; omega) with hlt | heq
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt
    · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]⟩,
    fun b hb ↦ by
      rcases he with ⟨r, hr⟩; have hstep := hb.2 r (by simp; omega)
      have hr2 : 2 * r = u.length := by omega
      rwa [List.getElem_append_right (by omega), List.getElem_singleton,
        hr2, List.take_left] at hstep⟩
  odd_all := fun u hu ho b hubT ↦ ⟨hubT, fun j hj ↦ by
    have hlt : 2 * j < u.length := by
      rcases ho with ⟨r, _⟩; simp only [List.length_append, List.length_singleton] at hj; omega
    rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt⟩

private noncomputable def strategyTwoOfFn (T : Descriptive.PrunedTree)
    (f : List T.Alpha → T.Alpha)
    (hf : ∀ u ∈ T.tree, Odd u.length → u ++ [f u] ∈ T.tree) :
    Descriptive.StrategyTwo T where
  tree := ⟨{ u | u ∈ T.tree ∧
      ∀ j : ℕ, (hj : 2 * j + 1 < u.length) → u[2 * j + 1] = f (u.take (2 * j + 1)) },
    fun u _ ⟨huT, hs⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, fun j hj ↦ by
      have h1 := hs j (by simp; omega)
      rwa [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨T.nonempty, fun _ hj ↦ absurd hj (by simp)⟩
  even_all := fun u hu he a huaT ↦ ⟨huaT, fun j hj ↦ by
    have hlt : 2 * j + 1 < u.length := by
      rcases he with ⟨r, _⟩
      simp only [List.length_append, List.length_singleton] at hj; omega
    rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt⟩
  odd_unique := fun u hu ho ↦ ⟨f u, ⟨hf u hu.1 ho, fun j hj ↦ by
    rcases lt_or_eq_of_le (show 2 * j + 1 ≤ u.length by simp at hj; omega) with hlt | heq
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]; exact hu.2 j hlt
    · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]⟩,
    fun b hb ↦ by
      rcases ho with ⟨r, hr⟩; have hstep := hb.2 r (by simp; omega)
      rwa [List.getElem_append_right (by omega), List.getElem_singleton,
        ← hr, List.take_left] at hstep⟩

private lemma body_strategyOneOfFn_two_mul {T : Descriptive.PrunedTree}
    (f : List T.Alpha → T.Alpha) (hf : ∀ u ∈ T.tree, Even u.length → u ++ [f u] ∈ T.tree)
    {x : ℕ → T.Alpha} (hx : x ∈ Descriptive.Tree.body (strategyOneOfFn T f hf).tree) (k : ℕ) :
    x (2 * k) = f (Descriptive.seqPrefix x (2 * k)) := by
  simpa [seqPrefix_take_succ] using (hx (2 * k + 1)).2 k (by simp)

private lemma body_strategyTwoOfFn_two_mul_add_one {T : Descriptive.PrunedTree}
    (f : List T.Alpha → T.Alpha) (hf : ∀ u ∈ T.tree, Odd u.length → u ++ [f u] ∈ T.tree)
    {x : ℕ → T.Alpha} (hx : x ∈ Descriptive.Tree.body (strategyTwoOfFn T f hf).tree) (k : ℕ) :
    x (2 * k + 1) = f (Descriptive.seqPrefix x (2 * k + 1)) := by
  simpa [seqPrefix_take_succ] using (hx (2 * k + 2)).2 k (by simp)

/-- Restrict a pruned tree `T` to the pruned subtree rooted at `s ∈ T.tree`. -/
@[expose]
def subPrunedTree (T : Descriptive.PrunedTree) (s : List T.Alpha) (hs : s ∈ T.tree) :
    Descriptive.PrunedTree where
  Alpha := T.Alpha
  tree := Descriptive.Tree.subAt T.tree s
  pruned := T.pruned.subAt s
  nonempty := by simpa using hs

lemma subPrunedTree_def (T : Descriptive.PrunedTree) (s : List T.Alpha) (hs : s ∈ T.tree) :
    subPrunedTree T s hs =
      { Alpha := T.Alpha, tree := Descriptive.Tree.subAt T.tree s,
        pruned := T.pruned.subAt s, nonempty := by simpa using hs } := rfl

@[simp, grind =]
lemma subPrunedTree_alpha (T : Descriptive.PrunedTree) (s : List T.Alpha) (hs : s ∈ T.tree) :
    (subPrunedTree T s hs).Alpha = T.Alpha := rfl

@[simp, grind =]
lemma subPrunedTree_tree (T : Descriptive.PrunedTree) (s : List T.Alpha) (hs : s ∈ T.tree) :
    (subPrunedTree T s hs).tree = Descriptive.Tree.subAt T.tree s := rfl

lemma body_subPrunedTree (T : Descriptive.PrunedTree) (s : List T.Alpha) (hs : s ∈ T.tree) :
    Descriptive.Tree.body (subPrunedTree T s hs).tree =
      prependWord s ⁻¹' Descriptive.Tree.body T.tree :=
  Descriptive.Tree.body_subAt T.tree s

private lemma isOpenIn_subPrunedTree {T : Descriptive.PrunedTree} {s : List T.Alpha}
    (hs : s ∈ T.tree) {U : Set (ℕ → T.Alpha)} (hU : Descriptive.IsOpenIn T U) :
    Descriptive.IsOpenIn (subPrunedTree T s hs) (prependWord s ⁻¹' U) := by
  intro (y : ℕ → T.Alpha) hy hyU
  rw [body_subPrunedTree] at hy
  obtain ⟨n, hn⟩ := hU (prependWord s y) hy hyU
  refine ⟨n, fun (y' : ℕ → T.Alpha) hy' hpref ↦ ?_⟩
  rw [body_subPrunedTree] at hy'
  refine hn (prependWord s y') hy' ?_
  have hlen : Descriptive.seqPrefix (prependWord s y') (s.length + n) =
      Descriptive.seqPrefix (prependWord s y) (s.length + n) := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
    have hi' : i < s.length + n := by simpa using hi
    rcases lt_or_ge i s.length with hil | hig
    · rw [prependWord_apply_of_lt hil, prependWord_apply_of_lt hil]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hig
      rw [prependWord_apply_length_add, prependWord_apply_length_add]
      have hj : j < n := by omega
      have hpref' : Descriptive.seqPrefix y' n = Descriptive.seqPrefix y n := hpref
      have h := congrArg (fun l ↦ l[j]?) hpref'
      rw [List.getElem?_eq_getElem (by simpa using hj), Descriptive.getElem_seqPrefix,
        List.getElem?_eq_getElem (by simpa using hj), Descriptive.getElem_seqPrefix] at h
      exact Option.some.inj h
  simpa [Descriptive.take_seqPrefix, Nat.min_eq_left (by omega : n ≤ s.length + n)] using
    congrArg (List.take n) hlen

/-- One-step Moschovakis predecessor operator restricted to legal nodes of `T`. -/
def openWinStepTree (T : Descriptive.PrunedTree) (W : Set (List T.Alpha)) :
    Set (List T.Alpha) :=
  (W ∩ T.tree) ∪
    { s : List T.Alpha | s ∈ T.tree ∧
      ((Even s.length ∧ ∃ a : T.Alpha, s ++ [a] ∈ T.tree ∧ s ++ [a] ∈ W) ∨
       (Odd s.length ∧ ∀ b : T.Alpha, s ++ [b] ∈ T.tree → s ++ [b] ∈ W)) }

lemma openWinStepTree_def (T : Descriptive.PrunedTree) (W : Set (List T.Alpha)) :
    openWinStepTree T W = (W ∩ T.tree) ∪
      { s : List T.Alpha | s ∈ T.tree ∧
        ((Even s.length ∧ ∃ a : T.Alpha, s ++ [a] ∈ T.tree ∧ s ++ [a] ∈ W) ∨
         (Odd s.length ∧ ∀ b : T.Alpha, s ++ [b] ∈ T.tree → s ++ [b] ∈ W)) } := by
  rfl

@[simp, grind =]
lemma mem_openWinStepTree_iff {T : Descriptive.PrunedTree} {W : Set (List T.Alpha)}
    {s : List T.Alpha} :
    s ∈ openWinStepTree T W ↔ (s ∈ W ∧ s ∈ T.tree) ∨
      (s ∈ T.tree ∧ ((Even s.length ∧ ∃ a : T.Alpha, s ++ [a] ∈ T.tree ∧ s ++ [a] ∈ W) ∨
        (Odd s.length ∧ ∀ b : T.Alpha, s ++ [b] ∈ T.tree → s ++ [b] ∈ W))) := by
  rfl

private lemma subset_openWinStepTree (T : Descriptive.PrunedTree) {W : Set (List T.Alpha)}
    (hWT : W ⊆ T.tree) : W ⊆ openWinStepTree T W :=
  fun _ hs ↦ mem_openWinStepTree_iff.mpr (Or.inl ⟨hs, hWT hs⟩)

private lemma mem_tree_of_mem_openWinStepTree {T : Descriptive.PrunedTree} {W : Set (List T.Alpha)}
    {s : List T.Alpha} (hs : s ∈ openWinStepTree T W) : s ∈ T.tree := by
  rcases mem_openWinStepTree_iff.mp hs with ⟨_, hsT⟩ | ⟨hsT, _⟩ <;> exact hsT

/-- Transfinite Moschovakis winning-position sequence `W_α(T, U)` for `U ⊆ (ℕ → T.Alpha)`. -/
noncomputable def openWinPosTree (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha))
    (α : Ordinal.{0}) : Set (List T.Alpha) :=
  Ordinal.limitRecOn α
    { s : List T.Alpha | s ∈ T.tree ∧ wordCylinder s ∩ Descriptive.Tree.body T.tree ⊆ U }
    (fun _ W ↦ openWinStepTree T W) (fun o _ f ↦ ⋃ β : Iio o, f β.1 β.2)

@[simp, grind =]
lemma openWinPosTree_zero (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha)) :
    openWinPosTree T U 0 =
      { s : List T.Alpha | s ∈ T.tree ∧ wordCylinder s ∩ Descriptive.Tree.body T.tree ⊆ U } := by
  exact Ordinal.limitRecOn_zero _ _ _

@[simp, grind =]
lemma openWinPosTree_add_one (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha))
    (α : Ordinal.{0}) :
    openWinPosTree T U (α + 1) = openWinStepTree T (openWinPosTree T U α) := by
  exact Ordinal.limitRecOn_add_one α _ _ _

lemma openWinPosTree_limit (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha))
    {o : Ordinal.{0}} (ho : IsSuccLimit o) :
    openWinPosTree T U o = ⋃ β < o, openWinPosTree T U β := by
  rw [openWinPosTree, Ordinal.limitRecOn_limit _ _ _ _ ho]
  ext s; simp only [mem_iUnion, Subtype.exists, mem_Iio, openWinPosTree]

private lemma subset_tree_openWinPosTree (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha))
    (α : Ordinal.{0}) : openWinPosTree T U α ⊆ T.tree := by
  induction α using Ordinal.limitRecOn with
  | zero => intro s hs; rw [openWinPosTree_zero] at hs; exact hs.1
  | add_one _ _ =>
    intro s hs; rw [openWinPosTree_add_one] at hs; exact mem_tree_of_mem_openWinStepTree hs
  | limit o ho ih =>
    intro s hs; rw [openWinPosTree_limit T U ho] at hs
    rcases mem_iUnion₂.mp hs with ⟨β, hβ, hsβ⟩; exact ih β hβ hsβ

/-- Monotonicity of `openWinPosTree T U` across ordinals `α ≤ β`. -/
theorem openWinPosTree_mono (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha))
    {α β : Ordinal.{0}} (h : α ≤ β) : openWinPosTree T U α ⊆ openWinPosTree T U β := by
  induction β using Ordinal.limitRecOn with
  | zero => obtain rfl : α = 0 := nonpos_iff_eq_zero.mp h; exact Subset.rfl
  | add_one γ ih =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (ih (Order.lt_succ_iff.mp hlt)).trans
        (by rw [openWinPosTree_add_one]
            exact subset_openWinStepTree T (subset_tree_openWinPosTree T U γ))
    · exact Subset.rfl
  | limit o ho _ =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · intro s hs; rw [openWinPosTree_limit T U ho]; exact mem_iUnion₂.mpr ⟨α, hlt, hs⟩
    · exact Subset.rfl

/-- Stabilized union `W_∞(T, U) = ⋃ α, W_α(T, U)` of Moschovakis positions on `T`. -/
def openWinPosTreeInf (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha)) :
    Set (List T.Alpha) :=
  { s : List T.Alpha | ∃ α : Ordinal.{0}, s ∈ openWinPosTree T U α }

lemma openWinPosTreeInf_def (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha)) :
    openWinPosTreeInf T U = { s : List T.Alpha | ∃ α : Ordinal.{0}, s ∈ openWinPosTree T U α } := by
  rfl

@[simp, grind =]
lemma mem_openWinPosTreeInf_iff {T : Descriptive.PrunedTree} {U : Set (ℕ → T.Alpha)}
    {s : List T.Alpha} :
    s ∈ openWinPosTreeInf T U ↔ ∃ α : Ordinal.{0}, s ∈ openWinPosTree T U α := by
  rfl

private lemma openWinPosTree_eq_of_stabilize {T : Descriptive.PrunedTree} {U : Set (ℕ → T.Alpha)}
    {α : Ordinal.{0}} (hst : openWinPosTree T U (α + 1) = openWinPosTree T U α)
    {β : Ordinal.{0}} (hαβ : α ≤ β) : openWinPosTree T U β = openWinPosTree T U α := by
  induction β using Ordinal.limitRecOn with
  | zero => obtain rfl : α = 0 := nonpos_iff_eq_zero.mp hαβ; rfl
  | add_one _ ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · rw [openWinPosTree_add_one, ih (Order.lt_succ_iff.mp hlt), ← openWinPosTree_add_one, hst]
    · rfl
  | limit _ ho ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · refine Subset.antisymm ?_ (openWinPosTree_mono T U hlt.le)
      rw [openWinPosTree_limit T U ho]; refine iUnion₂_subset fun δ hδ ↦ ?_
      rcases le_total α δ with hαδ | hδα
      · rw [ih δ hδ hαδ]
      · exact openWinPosTree_mono T U hδα
    · rfl

private lemma openWinPosTreeInf_eq_of_stabilize {T : Descriptive.PrunedTree} {U : Set (ℕ → T.Alpha)}
    {α : Ordinal.{0}} (hst : openWinPosTree T U (α + 1) = openWinPosTree T U α) :
    openWinPosTreeInf T U = openWinPosTree T U α := by
  refine Subset.antisymm (fun s hs ↦ ?_) (fun _ hs ↦ mem_openWinPosTreeInf_iff.mpr ⟨α, hs⟩)
  rcases mem_openWinPosTreeInf_iff.mp hs with ⟨β, hs⟩
  rcases le_total α β with hαβ | hβα
  · rwa [openWinPosTree_eq_of_stabilize hst hαβ] at hs
  · exact openWinPosTree_mono T U hβα hs

/-- **Hartogs stabilization on pruned trees**: `openWinPosTree T U` stabilizes at an ordinal
`α` with `α.card ≤ max ℵ₀ #T.Alpha`. -/
theorem exists_openWinPosTree_stabilize_card (T : Descriptive.PrunedTree)
    (U : Set (ℕ → T.Alpha)) :
    ∃ α : Ordinal.{0}, α.card ≤ max ℵ₀ #T.Alpha ∧
      openWinPosTree T U (α + 1) = openWinPosTree T U α ∧
      openWinPosTreeInf T U = openWinPosTree T U α := by
  classical
  let κ : Cardinal.{0} := max ℵ₀ #T.Alpha
  let Ω : Ordinal.{0} := (Order.succ κ).ord
  by_contra hno
  let val : Ω.ToType → Ordinal.{0} := fun x ↦ (Ordinal.ToType.mk.symm x).1
  have hstep (x : Ω.ToType) :
      (openWinPosTree T U (val x + 1) \ openWinPosTree T U (val x)).Nonempty := by
    have hle := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (Ordinal.ToType.mk.symm x).2)
    rw [nonempty_iff_ne_empty]; intro hemp
    have heq := Subset.antisymm (sdiff_eq_empty.mp hemp)
      (by rw [openWinPosTree_add_one]
          exact subset_openWinStepTree T (subset_tree_openWinPosTree T U (val x)))
    exact hno ⟨val x, hle, heq, openWinPosTreeInf_eq_of_stabilize heq⟩
  let g : Ω.ToType → List T.Alpha := fun x ↦ (hstep x).choose
  have hg_inj : Injective g := fun x₁ x₂ h ↦ by
    rcases lt_trichotomy (val x₁) (val x₂) with hlt | heq | hgt
    · have hmem : g x₁ ∈ openWinPosTree T U (val x₂) :=
        openWinPosTree_mono T U (Order.succ_le_iff.mpr hlt) (hstep x₁).choose_spec.1
      rw [h] at hmem
      exact False.elim ((hstep x₂).choose_spec.2 hmem)
    · exact Ordinal.ToType.mk.symm.injective (Subtype.ext heq)
    · have hmem : g x₂ ∈ openWinPosTree T U (val x₁) :=
        openWinPosTree_mono T U (Order.succ_le_iff.mpr hgt) (hstep x₂).choose_spec.1
      rw [← h] at hmem
      exact False.elim ((hstep x₁).choose_spec.2 hmem)
  have hcard : Order.succ κ ≤ #(List T.Alpha) := by
    simpa [Ω, Cardinal.mk_toType, Cardinal.card_ord] using Cardinal.mk_le_of_injective hg_inj
  exact not_lt_of_ge (hcard.trans (Cardinal.mk_list_le_max T.Alpha)) (Order.lt_succ κ)

/-- Fixed-point equation `openWinStepTree T (openWinPosTreeInf T U) = openWinPosTreeInf T U`. -/
theorem openWinStepTree_openWinPosTreeInf (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha)) :
    openWinStepTree T (openWinPosTreeInf T U) = openWinPosTreeInf T U := by
  obtain ⟨α, _, hst, hinf⟩ := exists_openWinPosTree_stabilize_card T U
  rw [hinf, ← openWinPosTree_add_one, hst]

/-- Entering ordinal rank `min {α | s ∈ openWinPosTree T U α}` of a position `s` on `T`. -/
noncomputable def openWinRankTree (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha))
    (s : List T.Alpha) : Ordinal.{0} :=
  sInf { α : Ordinal.{0} | s ∈ openWinPosTree T U α }

lemma openWinRankTree_def (T : Descriptive.PrunedTree) (U : Set (ℕ → T.Alpha))
    (s : List T.Alpha) :
    openWinRankTree T U s = sInf { α : Ordinal.{0} | s ∈ openWinPosTree T U α } := by
  rfl

private lemma openWinRankTree_step_lt {T : Descriptive.PrunedTree} {U : Set (ℕ → T.Alpha)}
    {s : List T.Alpha} (hs : s ∈ openWinPosTreeInf T U) (h0 : s ∉ openWinPosTree T U 0) :
    (Even s.length → ∃ a : T.Alpha, s ++ [a] ∈ T.tree ∧
      s ++ [a] ∈ openWinPosTreeInf T U ∧
      openWinRankTree T U (s ++ [a]) < openWinRankTree T U s) ∧
    (Odd s.length → ∀ b : T.Alpha, s ++ [b] ∈ T.tree →
      s ++ [b] ∈ openWinPosTreeInf T U ∧
      openWinRankTree T U (s ++ [b]) < openWinRankTree T U s) := by
  let η := openWinRankTree T U s
  have hmem : s ∈ openWinPosTree T U η := by
    dsimp only [η]; rw [openWinRankTree_def]
    exact csInf_mem (s := { α : Ordinal.{0} | s ∈ openWinPosTree T U α })
      (let ⟨α, hα⟩ := mem_openWinPosTreeInf_iff.mp hs; ⟨α, hα⟩)
  have hle {u : List T.Alpha} {β : Ordinal.{0}} (h : u ∈ openWinPosTree T U β) :
      openWinRankTree T U u ≤ β := by
    rw [openWinRankTree_def]; exact csInf_le' h
  have hnot {β : Ordinal.{0}} (hβ : β < η) : s ∉ openWinPosTree T U β :=
    fun h ↦ not_le_of_gt hβ (hle h)
  rcases Ordinal.zero_or_succ_or_isSuccLimit η with hzero | ⟨β, hsucc⟩ | hlim
  · exact False.elim (h0 (hzero ▸ hmem))
  · have hlt_η : β < η := by rw [← hsucc]; exact Order.lt_succ β
    rw [← hsucc, Order.succ_eq_add_one, openWinPosTree_add_one] at hmem
    rcases mem_openWinStepTree_iff.mp hmem with ⟨hsβ, _⟩ | ⟨_, ⟨hev, a, haT, ha⟩ | ⟨hodd, hb⟩⟩
    · exact False.elim (hnot hlt_η hsβ)
    · exact ⟨fun _ ↦ ⟨a, haT, mem_openWinPosTreeInf_iff.mpr ⟨β, ha⟩, (hle ha).trans_lt hlt_η⟩,
        fun ho ↦ False.elim ((Nat.not_even_iff_odd.mpr ho) hev)⟩
    · exact ⟨fun he ↦ False.elim ((Nat.not_even_iff_odd.mpr hodd) he),
        fun _ b hbT ↦
          ⟨mem_openWinPosTreeInf_iff.mpr ⟨β, hb b hbT⟩, (hle (hb b hbT)).trans_lt hlt_η⟩⟩
  · exfalso; rw [openWinPosTree_limit T U hlim] at hmem
    rcases mem_iUnion₂.mp hmem with ⟨β, hβη, hsβ⟩; exact hnot hβη hsβ

private lemma exists_winningOne_of_nil_mem_openWinPosTreeInf {T : Descriptive.PrunedTree}
    {U : Set (ℕ → T.Alpha)} (h0 : ([] : List T.Alpha) ∈ openWinPosTreeInf T U) :
    ∃ σ : Descriptive.StrategyOne T, Descriptive.Tree.body σ.tree ⊆ U := by
  classical
  let fallback : T.Alpha := (T.pruned T.nonempty).choose
  let f₁ : List T.Alpha → T.Alpha := fun u ↦
    if hu : u ∈ T.tree then
      if hwin : Even u.length ∧ u ∈ openWinPosTreeInf T U ∧ u ∉ openWinPosTree T U 0 then
        ((openWinRankTree_step_lt hwin.2.1 hwin.2.2).1 hwin.1).choose
      else (T.pruned hu).choose
    else fallback
  have hf₁ (u : List T.Alpha) (hu : u ∈ T.tree) (_ : Even u.length) : u ++ [f₁ u] ∈ T.tree := by
    dsimp only [f₁]; rw [dite_eq_left hu]; split_ifs with hwin
    · exact ((openWinRankTree_step_lt hwin.2.1 hwin.2.2).1 hwin.1).choose_spec.1
    · exact (T.pruned hu).choose_spec
  let σ : Descriptive.StrategyOne T := strategyOneOfFn T f₁ hf₁
  refine ⟨σ, fun x hx ↦ ?_⟩; by_contra hxU
  have hxT := Descriptive.Tree.body_mono σ.sub hx
  have hnot0 (n : ℕ) : Descriptive.seqPrefix x n ∉ openWinPosTree T U 0 := fun hn ↦
    hxU ((openWinPosTree_zero T U ▸ hn).2 ⟨Descriptive.self_mem_wordCylinder_seqPrefix x n, hxT⟩)
  have hstep (n : ℕ) : Descriptive.seqPrefix x n ∈ openWinPosTreeInf T U ∧
      (n > 0 → openWinRankTree T U (Descriptive.seqPrefix x n) <
        openWinRankTree T U (Descriptive.seqPrefix x (n - 1))) := by
    induction n with
    | zero => exact ⟨by simpa using h0, fun h ↦ absurd h (lt_irrefl 0)⟩
    | succ n ih =>
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hwin : Even (Descriptive.seqPrefix x (2 * k)).length ∧
            Descriptive.seqPrefix x (2 * k) ∈ openWinPosTreeInf T U ∧
            Descriptive.seqPrefix x (2 * k) ∉ openWinPosTree T U 0 :=
          ⟨Descriptive.even_length_seqPrefix_two_mul x k, ih.1, hnot0 (2 * k)⟩
        have hspec := ((openWinRankTree_step_lt hwin.2.1 hwin.2.2).1 hwin.1).choose_spec
        have hx2k : x (2 * k) =
            ((openWinRankTree_step_lt hwin.2.1 hwin.2.2).1 hwin.1).choose := by
          rw [body_strategyOneOfFn_two_mul f₁ hf₁ hx k]
          dsimp only [f₁]
          rw [dite_eq_left (hxT (2 * k)), dite_eq_left hwin]
        rw [Descriptive.seqPrefix_succ, hx2k]
        exact ⟨hspec.2.1, fun _ ↦ by simpa using hspec.2.2⟩
      · have hspec := (openWinRankTree_step_lt ih.1 (hnot0 (2 * k + 1))).2
          (Descriptive.odd_length_seqPrefix_two_mul_add_one x k) (x (2 * k + 1))
          (by rw [← Descriptive.seqPrefix_succ]; exact hxT (2 * k + 2))
        rw [← Descriptive.seqPrefix_succ] at hspec; exact ⟨hspec.1, fun _ ↦ by simpa using hspec.2⟩
  let r : ℕ → Ordinal.{0} := fun n ↦ openWinRankTree T U (Descriptive.seqPrefix x n)
  rcases (wellFounded_lt (α := Ordinal.{0})).min_mem (range r) ⟨r 0, 0, rfl⟩ with ⟨n, hn⟩
  exact (wellFounded_lt (α := Ordinal.{0})).not_lt_min (range r) ⟨n + 1, rfl⟩
    (hn ▸ by simpa [r] using (hstep (n + 1)).2 (Nat.succ_pos n))

private lemma exists_winningTwo_of_nil_notMem_openWinPosTreeInf {T : Descriptive.PrunedTree}
    {U : Set (ℕ → T.Alpha)} (hU : Descriptive.IsOpenIn T U)
    (h0 : ([] : List T.Alpha) ∉ openWinPosTreeInf T U) :
    ∃ τ : Descriptive.StrategyTwo T, Descriptive.Tree.body τ.tree ⊆ Uᶜ := by
  classical
  let fallback : T.Alpha := (T.pruned T.nonempty).choose
  have hex_avoid {u : List T.Alpha} (huT : u ∈ T.tree) (ho : Odd u.length)
      (hnot : u ∉ openWinPosTreeInf T U) :
      ∃ b : T.Alpha, u ++ [b] ∈ T.tree ∧ u ++ [b] ∉ openWinPosTreeInf T U := by
    by_contra hall; push Not at hall; apply hnot
    rw [← openWinStepTree_openWinPosTreeInf T U]
    exact mem_openWinStepTree_iff.mpr (Or.inr ⟨huT, Or.inr ⟨ho, hall⟩⟩)
  let f₂ : List T.Alpha → T.Alpha := fun u ↦
    if hu : u ∈ T.tree then
      if hcond : Odd u.length ∧ u ∉ openWinPosTreeInf T U then
        (hex_avoid hu hcond.1 hcond.2).choose
      else (T.pruned hu).choose
    else fallback
  have hf₂ (u : List T.Alpha) (hu : u ∈ T.tree) (_ : Odd u.length) : u ++ [f₂ u] ∈ T.tree := by
    dsimp only [f₂]; rw [dite_eq_left hu]; split_ifs with hcond
    · exact (hex_avoid hu hcond.1 hcond.2).choose_spec.1
    · exact (T.pruned hu).choose_spec
  let τ : Descriptive.StrategyTwo T := strategyTwoOfFn T f₂ hf₂
  refine ⟨τ, fun x hx hxU ↦ ?_⟩
  have hxT := Descriptive.Tree.body_mono τ.sub hx
  have havoid (n : ℕ) : Descriptive.seqPrefix x n ∉ openWinPosTreeInf T U := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Descriptive.seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · intro hmem; apply ih; rw [← openWinStepTree_openWinPosTreeInf T U]
        refine mem_openWinStepTree_iff.mpr
          (Or.inr ⟨hxT (2 * k), Or.inl ⟨Descriptive.even_length_seqPrefix_two_mul x k,
            x (2 * k), by rw [← Descriptive.seqPrefix_succ]; exact hxT (2 * k + 1), hmem⟩⟩)
      · have hcond : Odd (Descriptive.seqPrefix x (2 * k + 1)).length ∧
            Descriptive.seqPrefix x (2 * k + 1) ∉ openWinPosTreeInf T U :=
          ⟨Descriptive.odd_length_seqPrefix_two_mul_add_one x k, ih⟩
        have hx2k1 : x (2 * k + 1) = (hex_avoid (hxT (2 * k + 1)) hcond.1 hcond.2).choose := by
          rw [body_strategyTwoOfFn_two_mul_add_one f₂ hf₂ hx k]
          dsimp only [f₂]
          rw [dite_eq_left (hxT (2 * k + 1)), dite_eq_left hcond]
        rw [hx2k1]; exact (hex_avoid (hxT (2 * k + 1)) hcond.1 hcond.2).choose_spec.2
  obtain ⟨n, hn⟩ := hU x hxT hxU
  refine havoid n (mem_openWinPosTreeInf_iff.mpr ⟨0, ?_⟩); rw [openWinPosTree_zero]
  exact ⟨hxT n, fun y ⟨hyc, hyT⟩ ↦
    hn y hyT (by simpa using Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hyc)⟩

/-- **Gale–Stewart Open Determinacy on arbitrary pruned trees**: proved directly on `T` via
transfinite ordinal game-rank operators `openWinPosTree T U` and Hartogs stabilization. -/
theorem galeStewart_open_determinedIn_tree (T : Descriptive.PrunedTree) {U : Set (ℕ → T.Alpha)}
    (hU : Descriptive.IsOpenIn T U) : Descriptive.IsDeterminedIn T U := by
  by_cases h0 : ([] : List T.Alpha) ∈ openWinPosTreeInf T U
  · exact Or.inl (exists_winningOne_of_nil_mem_openWinPosTreeInf h0)
  · exact Or.inr (exists_winningTwo_of_nil_notMem_openWinPosTreeInf hU h0)

private noncomputable def prependMoveStrategyOne (T : Descriptive.PrunedTree) (a₀ : T.Alpha)
    (ha₀ : [a₀] ∈ T.tree) (τ : Descriptive.StrategyTwo (subPrunedTree T [a₀] ha₀)) :
    Descriptive.StrategyOne T where
  tree := ⟨{ u | u ∈ T.tree ∧ match u with | [] => True | a :: t => a = a₀ ∧ t ∈ τ.tree },
    fun u _ ⟨huT, hm⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, by
      cases u with
      | nil => trivial
      | cons _ _ => exact ⟨hm.1, Descriptive.Tree.mem_of_append hm.2⟩⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨T.nonempty, trivial⟩
  even_unique := fun u hu he ↦ by
    cases u with
    | nil => exact ⟨a₀, ⟨ha₀, rfl, τ.nonempty⟩, fun _ ⟨_, hba₀, _⟩ ↦ hba₀⟩
    | cons a t =>
      rcases hu.2 with ⟨rfl, htτ⟩
      have hot : Odd t.length := by
        rcases he with ⟨k, hk⟩; simp only [List.length_cons] at hk
        rcases k with _ | k <;> [omega; exact ⟨k, by omega⟩]
      obtain ⟨b, hbτ, huniq⟩ := τ.odd_unique htτ hot
      exact ⟨b, ⟨τ.sub hbτ, rfl, hbτ⟩, fun b' ⟨_, _, hb'τ⟩ ↦ huniq b' hb'τ⟩
  odd_all := fun u hu ho b hubT ↦ by
    cases u with
    | nil => exfalso; rcases ho with ⟨k, hk⟩; simp at hk
    | cons a t =>
      rcases hu.2 with ⟨rfl, htτ⟩
      have het : Even t.length := by
        rcases ho with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k, by omega⟩
      exact ⟨hubT, rfl, τ.even_all htτ het b hubT⟩

private noncomputable def joinFirstMoveStrategyTwo (T : Descriptive.PrunedTree)
    (F : ∀ a₀ : T.Alpha, (ha₀ : [a₀] ∈ T.tree) →
      Descriptive.StrategyOne (subPrunedTree T [a₀] ha₀)) :
    Descriptive.StrategyTwo T where
  tree := ⟨{ u | u ∈ T.tree ∧
      match u with | [] => True | a :: t => ∃ ha : [a] ∈ T.tree, t ∈ (F a ha).tree },
    fun u _ ⟨huT, hm⟩ ↦ ⟨Descriptive.Tree.mem_of_append huT, by
      cases u with
      | nil => trivial
      | cons _ _ => exact ⟨hm.1, Descriptive.Tree.mem_of_append hm.2⟩⟩⟩
  sub := fun _ hu ↦ hu.1
  nonempty := ⟨T.nonempty, trivial⟩
  even_all := fun u hu he b hubT ↦ by
    cases u with
    | nil =>
      have hbT : [b] ∈ T.tree := by simpa using hubT
      exact ⟨hubT, hbT, (F b hbT).nonempty⟩
    | cons a t =>
      rcases hu.2 with ⟨haT, htσ⟩
      have hot : Odd t.length := by
        rcases he with ⟨k, hk⟩; simp only [List.length_cons] at hk
        rcases k with _ | k <;> [omega; exact ⟨k, by omega⟩]
      exact ⟨hubT, haT, (F a haT).odd_all htσ hot b hubT⟩
  odd_unique := fun u hu ho ↦ by
    cases u with
    | nil => exfalso; rcases ho with ⟨k, hk⟩; simp at hk
    | cons a t =>
      rcases hu.2 with ⟨haT, htσ⟩
      have het : Even t.length := by
        rcases ho with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k, by omega⟩
      obtain ⟨b, hbσ, huniq⟩ := (F a haT).even_unique htσ het
      exact ⟨b, ⟨(F a haT).sub hbσ, haT, hbσ⟩, fun b' ⟨_, _, hb'σ⟩ ↦ huniq b' hb'σ⟩

/-- First-move subtree decomposition for determinacy on arbitrary pruned trees `T`. -/
lemma isDeterminedIn_of_forall_firstMove_tree (T : Descriptive.PrunedTree) {P : Set (ℕ → T.Alpha)}
    (h : ∀ a₀ (ha₀ : [a₀] ∈ T.tree),
      Descriptive.IsDeterminedIn (subPrunedTree T [a₀] ha₀) (prependWord [a₀] ⁻¹' Pᶜ)) :
    Descriptive.IsDeterminedIn T P := by
  classical
  have htail (a₀ : T.Alpha) {x : ℕ → T.Alpha} (hx0 : x 0 = a₀) :
      prependWord [a₀] (fun n ↦ x (1 + n)) = x :=
    prependWord_eq_self (w := [a₀]) (y := x) fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact hx0
  by_cases hex : ∃ (a₀ : T.Alpha) (ha₀ : [a₀] ∈ T.tree)
      (τ : Descriptive.StrategyTwo (subPrunedTree T [a₀] ha₀)),
      Descriptive.Tree.body τ.tree ⊆ (prependWord [a₀] ⁻¹' Pᶜ)ᶜ
  · rcases hex with ⟨a₀, ha₀, τ, hτ⟩
    refine Or.inl ⟨prependMoveStrategyOne T a₀ ha₀ τ, fun x hx ↦ ?_⟩
    have hx0 : x 0 = a₀ := by
      have hx1 := (hx 1).2; rw [Descriptive.seqPrefix_one] at hx1; exact hx1.1
    have hy : (fun n ↦ x (1 + n)) ∈ Descriptive.Tree.body τ.tree := fun n ↦ by
      have hxn := (hx (n + 1)).2; rw [seqPrefix_cons_tail] at hxn; exact hxn.2
    have hmem : ¬ ¬ prependWord [a₀] (fun n ↦ x (1 + n)) ∈ P := hτ hy
    exact not_not.mp (htail a₀ hx0 ▸ hmem)
  · have hall : ∀ a₀ (ha₀ : [a₀] ∈ T.tree),
        ∃ σ : Descriptive.StrategyOne (subPrunedTree T [a₀] ha₀),
          Descriptive.Tree.body σ.tree ⊆ prependWord [a₀] ⁻¹' Pᶜ :=
      fun a₀ ha₀ ↦ (h a₀ ha₀).resolve_right fun hτ ↦ hex ⟨a₀, ha₀, hτ⟩
    choose F hF using hall
    refine Or.inr ⟨joinFirstMoveStrategyTwo T F, fun x hx ↦ ?_⟩
    have ha₀ : [x 0] ∈ T.tree := by
      have hx1 := (hx 1).2; rw [Descriptive.seqPrefix_one] at hx1; exact hx1.1
    have hy : (fun n ↦ x (1 + n)) ∈ Descriptive.Tree.body (F (x 0) ha₀).tree := fun n ↦ by
      have hxn := (hx (n + 1)).2; rw [seqPrefix_cons_tail] at hxn; exact hxn.2
    have hmem : prependWord [x 0] (fun n ↦ x (1 + n)) ∉ P := hF (x 0) ha₀ hy
    exact htail (x 0) rfl ▸ hmem

/-- **Gale–Stewart Closed Determinacy on arbitrary pruned trees**: derived directly from
`galeStewart_open_determinedIn_tree` by first-move subtree decomposition. -/
theorem galeStewart_closed_determinedIn_tree (T : Descriptive.PrunedTree) {F : Set (ℕ → T.Alpha)}
    (hF : Descriptive.IsClosedIn T F) : Descriptive.IsDeterminedIn T F :=
  isDeterminedIn_of_forall_firstMove_tree T fun a₀ ha₀ ↦
    galeStewart_open_determinedIn_tree (subPrunedTree T [a₀] ha₀) (isOpenIn_subPrunedTree ha₀ hF)

end SetTheory.ErdosRadoBorelDeterm
