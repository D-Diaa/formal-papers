module

public import PaperLib.Order.Chain.SaturatedChain

import Mathlib.Data.List.Chain

/-!
# Edge Labelings, Chain-Edge Labelings, and Label Sequences

This module develops edge labelings and chain-edge labelings of partially ordered sets, label
sequences along saturated covering chains, ascending and descending label conditions, and strict
lexicographic comparison of label lists.

## Main declarations

- `Order.CovByEdge`, `Order.EdgeLabeling`, `Order.RootedCovByEdge`, `Order.ChainEdgeLabeling`,
  `Order.EdgeLabeling.toChainEdgeLabeling`: covering edges, rooted edges, and labelings.
- `Order.saturatedChainConcat_assoc`, `Order.saturatedChainConcat_pair_isSaturated`: chain
  concatenation associativity and single-edge root extension.
- `Order.EdgeLabeling.labelSeq`, `Order.ChainEdgeLabeling.rootedLabelSeq`,
  `Order.ChainEdgeLabeling.labelSeq`: label sequences along saturated covering chains.
- `Order.IsAscendingLabels`, `Order.IsDescendingLabels`, `Order.LexLabelLt`: ascending/descending
  label lists and strict lexicographic label comparison.
- `Order.bool2StandardEdgeLabeling`, `Order.witness_bool2_edgeLabelSeq`: standard edge labeling on
  `Finset (Fin 2)` and its label sequences on maximal chains.
-/

public section

namespace Order

/-! ### Covering Edges and Labelings -/

section Labelings

/-- A covering edge in a poset `P`, consisting of a pair `(x, y) : P × P` with `x ⋖ y`. -/
@[expose] def CovByEdge (P : Type*) [PartialOrder P] : Type _ :=
  {e : P × P // e.1 ⋖ e.2}

theorem covByEdge_def (P : Type*) [PartialOrder P] :
    CovByEdge P = {e : P × P // e.1 ⋖ e.2} := rfl

section CovByEdgeAPI

variable {P : Type*} [PartialOrder P]

/-- The lower endpoint of a covering edge `e`. -/
@[expose] def CovByEdge.bot (e : CovByEdge P) : P := e.1.1

/-- The upper endpoint of a covering edge `e`. -/
@[expose] def CovByEdge.top (e : CovByEdge P) : P := e.1.2

/-- The covering relation `e.bot ⋖ e.top` witnessed by a covering edge `e`. -/
theorem CovByEdge.covBy (e : CovByEdge P) : e.bot ⋖ e.top := e.2

/-- Two covering edges are equal if their lower and upper endpoints coincide. -/
@[ext]
theorem CovByEdge.ext {e₁ e₂ : CovByEdge P} (h₁ : e₁.bot = e₂.bot) (h₂ : e₁.top = e₂.top) :
    e₁ = e₂ :=
  Subtype.ext (Prod.ext h₁ h₂)

@[simp] theorem CovByEdge.bot_mk {x y : P} (h : x ⋖ y) : CovByEdge.bot ⟨(x, y), h⟩ = x := rfl

@[simp] theorem CovByEdge.top_mk {x y : P} (h : x ⋖ y) : CovByEdge.top ⟨(x, y), h⟩ = y := rfl

@[simp]
theorem CovByEdge.eta (e : CovByEdge P) : (⟨(e.bot, e.top), e.covBy⟩ : CovByEdge P) = e := rfl

theorem CovByEdge.lt (e : CovByEdge P) : e.bot < e.top := e.2.lt

theorem CovByEdge.le (e : CovByEdge P) : e.bot ≤ e.top := e.2.le

end CovByEdgeAPI

/-- An edge labeling of a poset `P` with values in `Λ` assigns a label to each covering edge. -/
@[expose] def EdgeLabeling (P Λ : Type*) [PartialOrder P] : Type _ := CovByEdge P → Λ

theorem edgeLabeling_def (P Λ : Type*) [PartialOrder P] :
    EdgeLabeling P Λ = (CovByEdge P → Λ) := rfl

/-- A rooted covering edge in a bounded poset `P`, pairing a covering edge `e` with a saturated
covering chain `root` from `⊥` to `e.bot`. -/
@[ext]
structure RootedCovByEdge (P : Type*) [PartialOrder P] [BoundedOrder P] where
  /-- The saturated covering chain from `⊥` to the lower endpoint of `edge`. -/
  root : List P
  /-- The covering edge being labeled. -/
  edge : CovByEdge P
  /-- Proof that `root` is a saturated covering chain from `⊥` to `edge.1.1`. -/
  isSaturatedChain_root : IsSaturatedChain (⊥ : P) edge.1.1 root

/-- A chain-edge labeling of a bounded poset `P` with values in `Λ` assigns a label to each
rooted covering edge. -/
@[expose] def ChainEdgeLabeling (P Λ : Type*) [PartialOrder P] [BoundedOrder P] : Type _ :=
  RootedCovByEdge P → Λ

theorem chainEdgeLabeling_def (P Λ : Type*) [PartialOrder P] [BoundedOrder P] :
    ChainEdgeLabeling P Λ = (RootedCovByEdge P → Λ) := rfl

section ToChainEdgeLabeling

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P]

/-- Every edge labeling induces a chain-edge labeling depending only on the covering edge. -/
@[expose] def EdgeLabeling.toChainEdgeLabeling (lam : EdgeLabeling P Λ) : ChainEdgeLabeling P Λ :=
  fun re ↦ lam re.edge

theorem EdgeLabeling.toChainEdgeLabeling_def (lam : EdgeLabeling P Λ) :
    lam.toChainEdgeLabeling = fun re ↦ lam re.edge := rfl

@[simp]
theorem EdgeLabeling.toChainEdgeLabeling_apply (lam : EdgeLabeling P Λ) (re : RootedCovByEdge P) :
    lam.toChainEdgeLabeling re = lam re.edge := rfl

end ToChainEdgeLabeling

end Labelings

/-! ### Label Sequences Along Saturated Chains -/

section LabelSequences

variable {P Λ : Type*} [PartialOrder P]

/-- The sequence of edge labels along a chain `c : List P` under an edge labeling `lam`, mapping
each consecutive covering step `(x, y)` to `lam ⟨(x, y), hxy⟩`. -/
@[expose] noncomputable def EdgeLabeling.labelSeq (lam : EdgeLabeling P Λ) : List P → List Λ
  | [] => []
  | [_] => []
  | x :: y :: l =>
    @dite _ (x ⋖ y) (Classical.propDecidable _)
      (fun hxy ↦ lam ⟨(x, y), hxy⟩ :: lam.labelSeq (y :: l)) (fun _ ↦ [])

@[simp]
theorem EdgeLabeling.labelSeq_nil (lam : EdgeLabeling P Λ) : lam.labelSeq [] = [] := rfl

@[simp]
theorem EdgeLabeling.labelSeq_singleton (lam : EdgeLabeling P Λ) (x : P) :
    lam.labelSeq [x] = [] := rfl

/-- Step equation for `EdgeLabeling.labelSeq` on a covering step `x ⋖ y`. -/
theorem EdgeLabeling.labelSeq_cons_cons (lam : EdgeLabeling P Λ) {x y : P} (l : List P)
    (hxy : x ⋖ y) :
    lam.labelSeq (x :: y :: l) = lam ⟨(x, y), hxy⟩ :: lam.labelSeq (y :: l) := by
  rw [labelSeq, dite_eq_left_of_eq_true (eq_true hxy)]

/-- For any covering chain `c`, the length of `lam.labelSeq c` equals `saturatedChainLength c`. -/
theorem EdgeLabeling.length_labelSeq (lam : EdgeLabeling P Λ) {c : List P}
    (hc : c.IsChain (· ⋖ ·)) : (lam.labelSeq c).length = saturatedChainLength c := by
  induction c with
  | nil => simp
  | cons x l ih =>
    rcases l with _ | ⟨y, ys⟩
    · simp
    · rw [List.isChain_cons_cons] at hc
      rw [lam.labelSeq_cons_cons ys hc.1, List.length_cons, ih hc.2,
        saturatedChainLength_cons_cons]

/-- Concatenation compatibility of `EdgeLabeling.labelSeq` on saturated chains. -/
theorem EdgeLabeling.labelSeq_concat (lam : EdgeLabeling P Λ) {a b d : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b d c₂) :
    lam.labelSeq (saturatedChainConcat c₁ c₂) = lam.labelSeq c₁ ++ lam.labelSeq c₂ := by
  induction c₁ generalizing a with
  | nil => exact (h₁.ne_nil rfl).elim
  | cons x xs ih =>
    obtain rfl : x = a := Option.some.inj h₁.2.1
    rcases xs with _ | ⟨y, ys⟩
    · obtain rfl : x = b := isSaturatedChain_singleton.mp h₁
      rcases c₂ with _ | ⟨u, us⟩
      · exact (h₂.ne_nil rfl).elim
      · obtain rfl : u = x := Option.some.inj h₂.2.1; simp
    · obtain ⟨hxy, hyb⟩ := isSaturatedChain_cons_cons.mp h₁
      have hcat : saturatedChainConcat (y :: ys) c₂ = y :: (ys ++ c₂.tail) := rfl
      rw [saturatedChainConcat_cons_left, hcat, lam.labelSeq_cons_cons _ hxy,
        lam.labelSeq_cons_cons _ hxy, List.cons_append, ← hcat, ih hyb]

omit [PartialOrder P] in
/-- Associativity of `saturatedChainConcat` when the middle chain is nonempty. -/
theorem saturatedChainConcat_assoc {l₁ l₂ l₃ : List P} (hl₂ : l₂ ≠ []) :
    saturatedChainConcat (saturatedChainConcat l₁ l₂) l₃ =
      saturatedChainConcat l₁ (saturatedChainConcat l₂ l₃) := by
  rcases l₂ with _ | ⟨u, us⟩
  · exact (hl₂ rfl).elim
  · simp [saturatedChainConcat_def, List.append_assoc]

section Rooted

variable [BoundedOrder P]

/-- Given a root `r` ending at `c.head?`, evaluates a chain-edge labeling `lam` on each edge
`(c[i], c[i + 1])` of `c` with root prefix `saturatedChainConcat r (c.take (i + 1))`. -/
@[expose] noncomputable def ChainEdgeLabeling.rootedLabelSeq (lam : ChainEdgeLabeling P Λ) :
    List P → List P → List Λ
  | _, [] => []
  | _, [_] => []
  | r, x :: y :: l =>
    @dite _ (IsSaturatedChain (⊥ : P) x r ∧ x ⋖ y) (Classical.propDecidable _)
      (fun h ↦ lam ⟨r, ⟨(x, y), h.2⟩, h.1⟩ ::
        lam.rootedLabelSeq (saturatedChainConcat r [x, y]) (y :: l))
      (fun _ ↦ [])

@[simp] theorem ChainEdgeLabeling.rootedLabelSeq_nil (lam : ChainEdgeLabeling P Λ)
    (r : List P) : lam.rootedLabelSeq r [] = [] := rfl

@[simp] theorem ChainEdgeLabeling.rootedLabelSeq_singleton (lam : ChainEdgeLabeling P Λ)
    (r : List P) (x : P) : lam.rootedLabelSeq r [x] = [] := rfl

/-- Step equation for `ChainEdgeLabeling.rootedLabelSeq` on a covering step `x ⋖ y` with valid
root `hr : IsSaturatedChain (⊥ : P) x r`. -/
theorem ChainEdgeLabeling.rootedLabelSeq_cons_cons (lam : ChainEdgeLabeling P Λ)
    {r : List P} {x y : P} (l : List P)
    (hr : IsSaturatedChain (⊥ : P) x r) (hxy : x ⋖ y) :
    lam.rootedLabelSeq r (x :: y :: l) =
      lam ⟨r, ⟨(x, y), hxy⟩, hr⟩ ::
        lam.rootedLabelSeq (saturatedChainConcat r [x, y]) (y :: l) := by
  rw [rootedLabelSeq, dite_eq_left_of_eq_true (eq_true ⟨hr, hxy⟩)]

/-- Appending a single covering edge `[x, y]` to a saturated root `r` ending at `x` yields a
saturated root ending at `y`. -/
theorem saturatedChainConcat_pair_isSaturated {x y : P} {r : List P}
    (hr : IsSaturatedChain (⊥ : P) x r) (hxy : x ⋖ y) :
    IsSaturatedChain (⊥ : P) y (saturatedChainConcat r [x, y]) :=
  hr.concat (isSaturatedChain_cons_cons.mpr ⟨hxy, isSaturatedChain_singleton.mpr rfl⟩)

/-- For saturated chains `r` from `⊥` to `x` and `c` from `x` to `y`, the rooted label sequence
`lam.rootedLabelSeq r c` has length `saturatedChainLength c`. -/
theorem ChainEdgeLabeling.length_rootedLabelSeq (lam : ChainEdgeLabeling P Λ)
    {x y : P} {r c : List P} (hr : IsSaturatedChain (⊥ : P) x r) (hc : IsSaturatedChain x y c) :
    (lam.rootedLabelSeq r c).length = saturatedChainLength c := by
  induction c generalizing x r with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us ih =>
    obtain rfl : u = x := Option.some.inj hc.2.1
    rcases us with _ | ⟨v, vs⟩
    · simp
    · obtain ⟨huv, hvy⟩ := isSaturatedChain_cons_cons.mp hc
      rw [lam.rootedLabelSeq_cons_cons vs hr huv, List.length_cons,
        ih (saturatedChainConcat_pair_isSaturated hr huv) hvy, saturatedChainLength_cons_cons]

/-- Concatenation compatibility of `ChainEdgeLabeling.rootedLabelSeq` on saturated chains. -/
theorem ChainEdgeLabeling.rootedLabelSeq_concat (lam : ChainEdgeLabeling P Λ)
    {x y z : P} {r c₁ c₂ : List P} (hr : IsSaturatedChain (⊥ : P) x r)
    (h₁ : IsSaturatedChain x y c₁) (h₂ : IsSaturatedChain y z c₂) :
    lam.rootedLabelSeq r (saturatedChainConcat c₁ c₂) =
      lam.rootedLabelSeq r c₁ ++ lam.rootedLabelSeq (saturatedChainConcat r c₁) c₂ := by
  induction c₁ generalizing x r with
  | nil => exact (h₁.ne_nil rfl).elim
  | cons u us ih =>
    obtain rfl : u = x := Option.some.inj h₁.2.1
    rcases us with _ | ⟨v, vs⟩
    · obtain rfl : u = y := isSaturatedChain_singleton.mp h₁
      rcases c₂ with _ | ⟨w, ws⟩
      · exact (h₂.ne_nil rfl).elim
      · obtain rfl : w = u := Option.some.inj h₂.2.1; simp
    · obtain ⟨huv, hvy⟩ := isSaturatedChain_cons_cons.mp h₁
      have hr' := saturatedChainConcat_pair_isSaturated hr huv
      have hcat : saturatedChainConcat (v :: vs) c₂ = v :: (vs ++ c₂.tail) := rfl
      have hroot : saturatedChainConcat (saturatedChainConcat r [u, v]) (v :: vs) =
          saturatedChainConcat r (u :: v :: vs) :=
        saturatedChainConcat_assoc (List.cons_ne_nil u [v])
      rw [saturatedChainConcat_cons_left, hcat, lam.rootedLabelSeq_cons_cons _ hr huv,
        lam.rootedLabelSeq_cons_cons _ hr huv, List.cons_append, ← hcat, ih hr' hvy, hroot]

/-- Entrywise prefix formula for `ChainEdgeLabeling.rootedLabelSeq`: the `i`-th entry evaluates
`lam` on `(c[i], c[i + 1])` with root prefix `saturatedChainConcat r (c.take (i + 1))`. -/
theorem ChainEdgeLabeling.rootedLabelSeq_getElem (lam : ChainEdgeLabeling P Λ)
    {x y : P} {r c : List P} (hr : IsSaturatedChain (⊥ : P) x r) (hc : IsSaturatedChain x y c)
    (i : ℕ) (hi : i < saturatedChainLength c) :
    ∃ (hc1 : i < c.length) (hc2 : i + 1 < c.length) (hcov : c[i]'hc1 ⋖ c[i + 1]'hc2)
      (hroot : IsSaturatedChain (⊥ : P) (c[i]'hc1) (saturatedChainConcat r (c.take (i + 1)))),
      (lam.rootedLabelSeq r c)[i]'(by rw [lam.length_rootedLabelSeq hr hc]; exact hi) =
        lam ⟨saturatedChainConcat r (c.take (i + 1)),
          ⟨(c[i]'hc1, c[i + 1]'hc2), hcov⟩, hroot⟩ := by
  induction c generalizing x r i with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us ih =>
    obtain rfl : u = x := Option.some.inj hc.2.1
    rcases us with _ | ⟨v, vs⟩
    · simp at hi
    · obtain ⟨huv, hvy⟩ := isSaturatedChain_cons_cons.mp hc
      rcases i with _ | k
      · refine ⟨by simp, by simp, huv, ?_, ?_⟩
        · simpa using hr
        · simp [lam.rootedLabelSeq_cons_cons vs hr huv]
      · rw [saturatedChainLength_cons_cons, Nat.succ_lt_succ_iff] at hi
        obtain ⟨hc1, hc2, hcov, hroot, hget⟩ :=
          ih (saturatedChainConcat_pair_isSaturated hr huv) hvy k hi
        have htake_concat : saturatedChainConcat [u, v] ((v :: vs).take (k + 1)) =
            (u :: v :: vs).take (k + 2) := by
          rcases vs with _ | ⟨w, ws⟩
          · simp at hi
          · simp [List.take_succ_cons]
        have hroot' : IsSaturatedChain (⊥ : P) ((u :: v :: vs)[k + 1]'(by simpa using hc1))
            (saturatedChainConcat r ((u :: v :: vs).take (k + 2))) := by
          rw [← htake_concat, ← saturatedChainConcat_assoc (List.cons_ne_nil u [v])]; exact hroot
        refine ⟨by simpa using hc1, by simpa using hc2, hcov, hroot', ?_⟩
        simp only [lam.rootedLabelSeq_cons_cons vs hr huv, List.getElem_cons_succ, hget]
        refine congrArg lam (RootedCovByEdge.ext ?_ rfl)
        dsimp only; rw [← htake_concat, saturatedChainConcat_assoc (List.cons_ne_nil u [v])]

/-- The label sequence of a chain `m` (rooted at `[⊥]`) under a chain-edge labeling `lam`. -/
@[expose] noncomputable def ChainEdgeLabeling.labelSeq (lam : ChainEdgeLabeling P Λ)
    (m : List P) : List Λ :=
  lam.rootedLabelSeq [⊥] m

theorem ChainEdgeLabeling.labelSeq_def (lam : ChainEdgeLabeling P Λ) (m : List P) :
    lam.labelSeq m = lam.rootedLabelSeq [⊥] m := rfl

@[simp] theorem ChainEdgeLabeling.labelSeq_nil (lam : ChainEdgeLabeling P Λ) :
    lam.labelSeq [] = [] := rfl

@[simp] theorem ChainEdgeLabeling.labelSeq_singleton (lam : ChainEdgeLabeling P Λ) (x : P) :
    lam.labelSeq [x] = [] := rfl

/-- For any saturated chain `m` starting at `⊥`, `(lam.labelSeq m).length` equals
`saturatedChainLength m`. -/
theorem ChainEdgeLabeling.length_labelSeq (lam : ChainEdgeLabeling P Λ)
    {b : P} {m : List P} (hm : IsSaturatedChain (⊥ : P) b m) :
    (lam.labelSeq m).length = saturatedChainLength m :=
  lam.length_rootedLabelSeq (isSaturatedChain_singleton.mpr rfl) hm

/-- On any saturated chain `c` from `x` to `y` with saturated root `r` from `⊥` to `x`,
`lam.toChainEdgeLabeling.rootedLabelSeq r c` agrees with `lam.labelSeq c`. -/
theorem EdgeLabeling.toChainEdgeLabeling_rootedLabelSeq (lam : EdgeLabeling P Λ)
    {x y : P} {r c : List P} (hr : IsSaturatedChain (⊥ : P) x r) (hc : IsSaturatedChain x y c) :
    lam.toChainEdgeLabeling.rootedLabelSeq r c = lam.labelSeq c := by
  induction c generalizing x r with
  | nil => exact (hc.ne_nil rfl).elim
  | cons u us ih =>
    obtain rfl : u = x := Option.some.inj hc.2.1
    rcases us with _ | ⟨v, vs⟩
    · simp
    · obtain ⟨huv, hvy⟩ := isSaturatedChain_cons_cons.mp hc
      rw [lam.toChainEdgeLabeling.rootedLabelSeq_cons_cons vs hr huv,
        lam.labelSeq_cons_cons vs huv, EdgeLabeling.toChainEdgeLabeling_apply,
        ih (saturatedChainConcat_pair_isSaturated hr huv) hvy]

/-- On any saturated chain `m` starting at `⊥`, `lam.toChainEdgeLabeling.labelSeq m` agrees
with `lam.labelSeq m`. -/
theorem EdgeLabeling.toChainEdgeLabeling_labelSeq (lam : EdgeLabeling P Λ)
    {b : P} {m : List P} (hm : IsSaturatedChain (⊥ : P) b m) :
    lam.toChainEdgeLabeling.labelSeq m = lam.labelSeq m :=
  lam.toChainEdgeLabeling_rootedLabelSeq (isSaturatedChain_singleton.mpr rfl) hm

/-- Either `(lam.rootedLabelSeq r c).length + 1 ≤ c.length` or `c = []`. -/
theorem ChainEdgeLabeling.length_rootedLabelSeq_add_one_le (lam : ChainEdgeLabeling P Λ)
    (r c : List P) : (lam.rootedLabelSeq r c).length + 1 ≤ c.length ∨ c = [] := by
  induction c generalizing r with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · simp
    · by_cases h : IsSaturatedChain (⊥ : P) x r ∧ x ⋖ y
      · rw [lam.rootedLabelSeq_cons_cons ys h.1 h.2, List.length_cons]
        rcases ih (saturatedChainConcat r [x, y]) with hle | hnil
        · simp only [List.length_cons] at hle ⊢; exact Or.inl (by omega)
        · exact absurd hnil (List.cons_ne_nil y ys)
      · rw [ChainEdgeLabeling.rootedLabelSeq, dite_eq_right_of_eq_false (eq_false h)]; simp

/-- Either `(lam.labelSeq m).length + 1 ≤ m.length` or `m = []`. -/
theorem ChainEdgeLabeling.length_labelSeq_add_one_le (lam : ChainEdgeLabeling P Λ)
    (m : List P) : (lam.labelSeq m).length + 1 ≤ m.length ∨ m = [] :=
  lam.length_rootedLabelSeq_add_one_le [⊥] m

end Rooted

end LabelSequences

/-! ### Ascending, Descending, and Lexicographically Ordered Label Lists -/

section LabelOrder

section AscDesc

variable {Λ : Type*} [PartialOrder Λ]

/-- A list of labels is ascending if consecutive entries satisfy `a ≤ b`. -/
@[expose] def IsAscendingLabels (w : List Λ) : Prop := w.IsChain (· ≤ ·)

theorem isAscendingLabels_def (w : List Λ) : IsAscendingLabels w ↔ w.IsChain (· ≤ ·) := Iff.rfl

theorem isAscendingLabels_iff {w : List Λ} :
    IsAscendingLabels w ↔ w.IsChain (· ≤ ·) := Iff.rfl

@[simp] theorem isAscendingLabels_nil : IsAscendingLabels ([] : List Λ) := List.IsChain.nil

@[simp] theorem isAscendingLabels_singleton (a : Λ) :
    IsAscendingLabels [a] := List.isChain_singleton a

@[simp] theorem isAscendingLabels_cons_cons {a b : Λ} {w : List Λ} :
    IsAscendingLabels (a :: b :: w) ↔ a ≤ b ∧ IsAscendingLabels (b :: w) :=
  List.isChain_cons_cons

/-- A list of labels is descending if no consecutive pair satisfies `a ≤ b`. -/
@[expose] def IsDescendingLabels (w : List Λ) : Prop := w.IsChain (fun a b ↦ ¬ a ≤ b)

theorem isDescendingLabels_def (w : List Λ) :
    IsDescendingLabels w ↔ w.IsChain (fun a b ↦ ¬ a ≤ b) := Iff.rfl

theorem isDescendingLabels_iff {w : List Λ} :
    IsDescendingLabels w ↔ w.IsChain (fun a b ↦ ¬ a ≤ b) := Iff.rfl

@[simp] theorem isDescendingLabels_nil : IsDescendingLabels ([] : List Λ) := List.IsChain.nil

@[simp] theorem isDescendingLabels_singleton (a : Λ) :
    IsDescendingLabels [a] := List.isChain_singleton a

@[simp] theorem isDescendingLabels_cons_cons {a b : Λ} {w : List Λ} :
    IsDescendingLabels (a :: b :: w) ↔ ¬ a ≤ b ∧ IsDescendingLabels (b :: w) :=
  List.isChain_cons_cons

end AscDesc

/-- Strict lexicographic comparison on lists of labels in a partially ordered set `Λ`. -/
inductive LexLabelLt {Λ : Type*} [PartialOrder Λ] : List Λ → List Λ → Prop
  | nil_cons (b : Λ) (v : List Λ) : LexLabelLt [] (b :: v)
  | head_lt {a b : Λ} (u v : List Λ) (hab : a < b) : LexLabelLt (a :: u) (b :: v)
  | tail_lt (a : Λ) {u v : List Λ} (huv : LexLabelLt u v) : LexLabelLt (a :: u) (a :: v)

section LexLabelLtAPI

variable {Λ : Type*} [PartialOrder Λ]

@[simp] theorem lexLabelLt_nil_cons (b : Λ) (v : List Λ) :
    LexLabelLt [] (b :: v) ↔ True := iff_true_intro (LexLabelLt.nil_cons b v)

@[simp] theorem lexLabelLt_nil_right (w : List Λ) :
    LexLabelLt w [] ↔ False := ⟨(fun h ↦ by cases h), False.elim⟩

@[simp] theorem lexLabelLt_cons_cons (a b : Λ) (u v : List Λ) :
    LexLabelLt (a :: u) (b :: v) ↔ a < b ∨ (a = b ∧ LexLabelLt u v) := by
  constructor
  · rintro (⟨_, _⟩ | ⟨_, _, hab⟩ | ⟨_, huv⟩)
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, huv⟩
  · rintro (hab | ⟨rfl, huv⟩)
    · exact LexLabelLt.head_lt u v hab
    · exact LexLabelLt.tail_lt a huv

/-- Strict lexicographic label comparison is irreflexive. -/
theorem LexLabelLt.irrefl (w : List Λ) : ¬ LexLabelLt w w := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [lexLabelLt_cons_cons]
    rintro (h | ⟨_, h⟩) <;> [exact lt_irrefl a h; exact ih h]

/-- Strict lexicographic label comparison is transitive. -/
theorem LexLabelLt.trans {w₁ w₂ w₃ : List Λ}
    (h₁₂ : LexLabelLt w₁ w₂) (h₂₃ : LexLabelLt w₂ w₃) : LexLabelLt w₁ w₃ := by
  induction h₁₂ generalizing w₃ with
  | nil_cons b v => cases h₂₃ <;> exact LexLabelLt.nil_cons _ _
  | head_lt u v hab =>
    cases h₂₃ with
    | head_lt _ w hbc => exact LexLabelLt.head_lt u w (hab.trans hbc)
    | tail_lt _ _ => exact LexLabelLt.head_lt u _ hab
  | tail_lt a _ ih =>
    cases h₂₃ with
    | head_lt _ w hac => exact LexLabelLt.head_lt _ w hac
    | tail_lt _ hvw => exact LexLabelLt.tail_lt a (ih hvw)

/-- Strict lexicographic label comparison is asymmetric. -/
theorem LexLabelLt.asymm {w₁ w₂ : List Λ}
    (h₁₂ : LexLabelLt w₁ w₂) (h₂₁ : LexLabelLt w₂ w₁) : False :=
  LexLabelLt.irrefl w₁ (h₁₂.trans h₂₁)

/-- Prepending a common prefix preserves strict lexicographic label comparison. -/
theorem LexLabelLt.append_left (p : List Λ) {u v : List Λ} (h : LexLabelLt u v) :
    LexLabelLt (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact LexLabelLt.tail_lt a ih

/-- If `u` is lexicographically less than `v` and is not a prefix of `v`, then any extensions of
`u` and `v` remain in the same lexicographic order. -/
theorem LexLabelLt.append_of_not_prefix {u v : List Λ} (h : LexLabelLt u v)
    (hpre : ¬ ∃ tail : List Λ, v = u ++ tail) (ext₁ ext₂ : List Λ) :
    LexLabelLt (u ++ ext₁) (v ++ ext₂) := by
  induction h with
  | nil_cons b v' => exact False.elim (hpre ⟨b :: v', rfl⟩)
  | head_lt u' v' hab => exact LexLabelLt.head_lt (u' ++ ext₁) (v' ++ ext₂) hab
  | tail_lt a _ ih =>
    exact LexLabelLt.tail_lt a (ih fun ⟨tail, ht⟩ ↦ hpre ⟨tail, by simp [ht]⟩)

end LexLabelLtAPI

end LabelOrder

/-! ### Standard Edge Labeling on `Finset (Fin 2)` -/

section DiamondWitness

/-- The standard edge labeling on the diamond lattice `Finset (Fin 2)`, assigning to each covering
edge `A ⋖ B` the unique element of `B \ A` (`0` if `0 ∈ B \ A`, and `1` otherwise). -/
@[expose] def bool2StandardEdgeLabeling : EdgeLabeling (Finset (Fin 2)) (Fin 2) :=
  fun e ↦ if (0 : Fin 2) ∈ e.1.2 \ e.1.1 then 0 else 1

theorem bool2StandardEdgeLabeling_def :
    bool2StandardEdgeLabeling =
      fun e : CovByEdge (Finset (Fin 2)) ↦ if (0 : Fin 2) ∈ e.1.2 \ e.1.1 then 0 else 1 := rfl

@[simp] theorem bool2StandardEdgeLabeling_apply (e : CovByEdge (Finset (Fin 2))) :
    bool2StandardEdgeLabeling e = if (0 : Fin 2) ∈ e.1.2 \ e.1.1 then 0 else 1 := rfl

/-- Characterization of covering relations in `Finset (Fin 2)`. -/
theorem bool2_covBy_iff {a b : Finset (Fin 2)} :
    a ⋖ b ↔ (a = ∅ ∧ b = {0}) ∨ (a = ∅ ∧ b = {1}) ∨
      (a = {0} ∧ b = {0, 1}) ∨ (a = {1} ∧ b = {0, 1}) := by
  constructor
  · intro hab
    have hc_lt : a.card < b.card := Finset.card_lt_card hab.lt
    have hc_le : b.card ≤ 2 := Finset.card_le_univ b
    have hcard_cases : (a.card = 0 ∧ b.card = 1) ∨ (a.card = 1 ∧ b.card = 2) := by
      by_contra hnot
      have ha_eq : a = ∅ := Finset.card_eq_zero.mp (by omega)
      have hb_eq : b = {0, 1} := by
        have hb2 : b.card = 2 := by omega
        clear a hab hc_lt hc_le hnot ha_eq; revert b hb2; decide
      subst ha_eq; subst hb_eq
      exact hab.2 (show (∅ : Finset (Fin 2)) < {0} by decide)
        (show ({0} : Finset (Fin 2)) < {0, 1} by decide)
    clear hab hc_lt hc_le; revert a b hcard_cases; decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    · refine ⟨by decide, fun w h1 h2 ↦ ?_⟩; revert w h1 h2; decide

/-- The covering relation `∅ ⋖ {0}` in `Finset (Fin 2)`. -/
theorem bool2_cov0 : (∅ : Finset (Fin 2)) ⋖ {0} := bool2_covBy_iff.mpr (Or.inl ⟨rfl, rfl⟩)

/-- The covering relation `∅ ⋖ {1}` in `Finset (Fin 2)`. -/
theorem bool2_cov1 : (∅ : Finset (Fin 2)) ⋖ {1} := bool2_covBy_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- The covering relation `{0} ⋖ {0, 1}` in `Finset (Fin 2)`. -/
theorem bool2_cov01 : ({0} : Finset (Fin 2)) ⋖ {0, 1} :=
  bool2_covBy_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- The covering relation `{1} ⋖ {0, 1}` in `Finset (Fin 2)`. -/
theorem bool2_cov10 : ({1} : Finset (Fin 2)) ⋖ {0, 1} :=
  bool2_covBy_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- Classification of saturated covering chains from `∅` to `{0, 1}` in `Finset (Fin 2)`. -/
theorem bool2_chain_empty_univ {c : List (Finset (Fin 2))}
    (hc : IsSaturatedChain (∅ : Finset (Fin 2)) {0, 1} c) :
    c = [∅, {0}, {0, 1}] ∨ c = [∅, {1}, {0, 1}] := by
  rcases c with _ | ⟨u, us⟩
  · exact (hc.ne_nil rfl).elim
  · obtain rfl : u = ∅ := Option.some.inj hc.2.1
    rcases us with _ | ⟨v, vs⟩
    · exact False.elim (by have := isSaturatedChain_singleton.mp hc; revert this; decide)
    · obtain ⟨huv, hvy⟩ := isSaturatedChain_cons_cons.mp hc
      have hv : v = {0} ∨ v = {1} := by
        rcases bool2_covBy_iff.mp huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (by revert h; decide)
      rcases vs with _ | ⟨w, ws⟩
      · obtain rfl : v = {0, 1} := isSaturatedChain_singleton.mp hvy
        rcases hv with h | h <;> exact False.elim (by revert h; decide)
      · obtain ⟨hvw, hwy⟩ := isSaturatedChain_cons_cons.mp hvy
        have hw : w = {0, 1} := by
          rcases hv with rfl | rfl <;>
            rcases bool2_covBy_iff.mp hvw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          all_goals first | rfl | exact False.elim (by revert h; decide)
        subst hw
        rcases ws with _ | ⟨q, qs⟩
        · rcases hv with rfl | rfl <;> simp
        · obtain ⟨hwq, _⟩ := isSaturatedChain_cons_cons.mp hwy
          rcases bool2_covBy_iff.mp hwq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            exact False.elim (by revert h; decide)

/-- Under `bool2StandardEdgeLabeling` on `Finset (Fin 2)`, `[∅, {0}, {0, 1}]` is a maximal chain
with ascending label sequence `[0, 1]`, `[∅, {1}, {0, 1}]` is a maximal chain with descending
label sequence `[1, 0]`, and `LexLabelLt [0, 1] [1, 0]`. -/
theorem witness_bool2_edgeLabelSeq :
    let c₀ : List (Finset (Fin 2)) := [∅, {0}, {0, 1}]
    let c₁ : List (Finset (Fin 2)) := [∅, {1}, {0, 1}]
    IsMaximalChain c₀ ∧ IsMaximalChain c₁ ∧
    bool2StandardEdgeLabeling.labelSeq c₀ = [(0 : Fin 2), 1] ∧
    IsAscendingLabels (bool2StandardEdgeLabeling.labelSeq c₀) ∧
    bool2StandardEdgeLabeling.labelSeq c₁ = [(1 : Fin 2), 0] ∧
    IsDescendingLabels (bool2StandardEdgeLabeling.labelSeq c₁) ∧
    LexLabelLt [(0 : Fin 2), 1] [(1 : Fin 2), 0] := by
  have htop : (⊤ : Finset (Fin 2)) = {0, 1} := by rw [Finset.top_eq_univ]; decide
  have mk_max {v : Finset (Fin 2)} (h1 : (∅ : Finset (Fin 2)) ⋖ v) (h2 : v ⋖ {0, 1}) :
      IsMaximalChain ([∅, v, {0, 1}] : List (Finset (Fin 2))) := by
    rw [isMaximalChain_def, Finset.bot_eq_empty, htop]
    exact isSaturatedChain_cons_cons.mpr
      ⟨h1, isSaturatedChain_cons_cons.mpr ⟨h2, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hw₀ : bool2StandardEdgeLabeling.labelSeq [∅, {0}, {0, 1}] = [(0 : Fin 2), 1] := by
    rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov0,
      bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov01]; rfl
  have hw₁ : bool2StandardEdgeLabeling.labelSeq [∅, {1}, {0, 1}] = [(1 : Fin 2), 0] := by
    rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov1,
      bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov10]; rfl
  refine ⟨mk_max bool2_cov0 bool2_cov01, mk_max bool2_cov1 bool2_cov10,
    hw₀, ?_, hw₁, ?_, LexLabelLt.head_lt [1] [0] (by decide)⟩
  · rw [hw₀, isAscendingLabels_cons_cons]; exact ⟨by decide, isAscendingLabels_singleton 1⟩
  · rw [hw₁, isDescendingLabels_cons_cons]; exact ⟨by decide, isDescendingLabels_singleton 0⟩

end DiamondWitness

end Order
