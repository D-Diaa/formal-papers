module

public import Mathlib.Basic.Real.Basic

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Metric Graphs, Free-Groupoid Walk Reduction, and Vertex Tree Metric

Defines `MetricGraph` (a directed graph with fixed-point-free dart reversal `rev` and strictly
positive edge lengths `len`), canonical free-groupoid reduction (`consReduce`, `reduce`), reduced
walks `ReducedWalk G v₀`, the exact vertex metric `vdist`, deck vertex action `deckVtx`, and the
conjugation translation-length bound `walkLen_le_reduce_conj`.

## Main declarations

* `TauCeti.RiemannSurface.MetricGraph`, `TauCeti.RiemannSurface.ReducedWalk`.
* `TauCeti.RiemannSurface.MetricGraph.walkLen_le_reduce_conj`.
* `TauCeti.RiemannSurface.ReducedWalk.vdist`,
  `TauCeti.RiemannSurface.ReducedWalk.vdist_edge_dichotomy`,
  `TauCeti.RiemannSurface.ReducedWalk.deckVtx`.
-/

noncomputable section

namespace TauCeti.RiemannSurface
/-! ### 1. Metric Graphs and Free-Groupoid Walk Reduction -/

/-- A directed graph with fixed-point-free dart reversal and strictly positive edge lengths. -/
public structure MetricGraph where
  /-- The type of vertices. -/
  V : Type
  /-- The type of oriented darts (half-edges). -/
  D : Type
  /-- Decidable equality on darts (used for canonical walk reduction). -/
  decEqD : DecidableEq D
  /-- Source vertex of a dart. -/
  src : D → V
  /-- Target vertex of a dart. -/
  tgt : D → V
  /-- Reversal involution on darts. -/
  rev : D → D
  /-- Length of a dart. -/
  len : D → ℝ
  /-- Reversal is involutive. -/
  rev_rev : ∀ d, rev (rev d) = d
  /-- Reversal has no fixed points. -/
  rev_ne : ∀ d, rev d ≠ d
  /-- Source of the reversed dart equals target of the original dart. -/
  src_rev : ∀ d, src (rev d) = tgt d
  /-- Target of the reversed dart equals source of the original dart. -/
  tgt_rev : ∀ d, tgt (rev d) = src d
  /-- Every dart has strictly positive length. -/
  len_pos : ∀ d, 0 < len d
  /-- Reversing a dart preserves its length. -/
  len_rev : ∀ d, len (rev d) = len d

attribute [instance] MetricGraph.decEqD

namespace MetricGraph

variable (G : MetricGraph)

/-- Target vertex reached by following a list of darts starting at `u`. -/
public def walkTgt (u : G.V) : List G.D → G.V
  | [] => u
  | d :: ds => walkTgt (G.tgt d) ds

/-- Predicate asserting that a list of darts forms a valid walk starting at `u`. -/
public def IsWalkFrom : G.V → List G.D → Prop
  | _, [] => True
  | u, d :: ds => G.src d = u ∧ IsWalkFrom (G.tgt d) ds

/-- Reversal of a list of darts. -/
public def revWalk (l : List G.D) : List G.D :=
  (l.map G.rev).reverse

/-- Total length of a list of darts. -/
public def walkLen (l : List G.D) : ℝ :=
  (l.map G.len).sum

/-- Predicate asserting that no two consecutive darts are mutual reverses. -/
public def IsReduced : List G.D → Prop
  | [] => True
  | [_] => True
  | d₁ :: d₂ :: ds => G.rev d₁ ≠ d₂ ∧ IsReduced (d₂ :: ds)

/-- Prepend a dart `d` to a reduced list, canceling an immediate backtrack `G.rev d`. -/
public def consReduce (d : G.D) : List G.D → List G.D
  | [] => [d]
  | d' :: ds => if G.rev d = d' then ds else d :: d' :: ds

/-- Canonical free reduction of a list of darts. -/
public def reduce : List G.D → List G.D
  | [] => []
  | d :: ds => G.consReduce d (reduce ds)

/-- Base case of `walkTgt`. -/
@[simp] public theorem walkTgt_nil (u : G.V) : G.walkTgt u [] = u := by rfl

/-- Step case of `walkTgt`. -/
@[simp] public theorem walkTgt_cons (u : G.V) (d : G.D) (ds : List G.D) :
    G.walkTgt u (d :: ds) = G.walkTgt (G.tgt d) ds := by rfl

/-- Concatenation formula for `walkTgt`. -/
public theorem walkTgt_append (u : G.V) (l₁ l₂ : List G.D) :
    G.walkTgt u (l₁ ++ l₂) = G.walkTgt (G.walkTgt u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons d ds ih => exact ih (G.tgt d)

/-- Empty walk is valid from any vertex. -/
@[simp] public theorem isWalkFrom_nil (u : G.V) : G.IsWalkFrom u [] := by trivial

/-- Cons characterization of `IsWalkFrom`. -/
@[simp] public theorem isWalkFrom_cons (u : G.V) (d : G.D) (ds : List G.D) :
    G.IsWalkFrom u (d :: ds) ↔ G.src d = u ∧ G.IsWalkFrom (G.tgt d) ds := by rfl

/-- Concatenation characterization of `IsWalkFrom`. -/
public theorem isWalkFrom_append {u : G.V} {l₁ l₂ : List G.D} :
    G.IsWalkFrom u (l₁ ++ l₂) ↔
      G.IsWalkFrom u l₁ ∧ G.IsWalkFrom (G.walkTgt u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, isWalkFrom_cons, walkTgt_cons, ih, and_assoc]

/-- Reversal of the empty walk. -/
@[simp] public theorem revWalk_nil : G.revWalk [] = [] := by rfl

/-- Reversal of a cons walk. -/
public theorem revWalk_cons (d : G.D) (ds : List G.D) :
    G.revWalk (d :: ds) = G.revWalk ds ++ [G.rev d] := by
  simp [revWalk]

/-- Reversal of a concatenated walk. -/
public theorem revWalk_append (l₁ l₂ : List G.D) :
    G.revWalk (l₁ ++ l₂) = G.revWalk l₂ ++ G.revWalk l₁ := by
  simp [revWalk]

/-- Reversal of a singleton walk. -/
@[simp] public theorem revWalk_singleton (d : G.D) : G.revWalk [d] = [G.rev d] := by
  simp [revWalk]

/-- Walk reversal is involutive. -/
public theorem revWalk_revWalk (l : List G.D) : G.revWalk (G.revWalk l) = l := by
  induction l with
  | nil => rfl
  | cons d ds ih => simp [revWalk_cons, revWalk_append, G.rev_rev, ih]

/-- Reversing a valid walk produces a valid walk back to the start vertex. -/
public theorem isWalkFrom_revWalk {u : G.V} {l : List G.D} (hw : G.IsWalkFrom u l) :
    G.IsWalkFrom (G.walkTgt u l) (G.revWalk l) ∧
      G.walkTgt (G.walkTgt u l) (G.revWalk l) = u := by
  induction l generalizing u with
  | nil => exact ⟨trivial, rfl⟩
  | cons d ds ih =>
    obtain ⟨hsrc, hds⟩ := hw
    obtain ⟨hrw, hrt⟩ := ih hds
    refine ⟨?_, ?_⟩
    · rw [walkTgt_cons, revWalk_cons, isWalkFrom_append]
      exact ⟨hrw, by rw [hrt]; exact ⟨G.src_rev d, trivial⟩⟩
    · rw [walkTgt_cons, revWalk_cons, walkTgt_append, hrt, walkTgt_cons, walkTgt_nil,
        G.tgt_rev, hsrc]

/-- Length of the empty walk. -/
@[simp] public theorem walkLen_nil : G.walkLen [] = 0 := by rfl

/-- Length of a cons walk. -/
@[simp] public theorem walkLen_cons (d : G.D) (ds : List G.D) :
    G.walkLen (d :: ds) = G.len d + G.walkLen ds := by rfl

/-- Additivity of `walkLen` under concatenation. -/
public theorem walkLen_append (l₁ l₂ : List G.D) :
    G.walkLen (l₁ ++ l₂) = G.walkLen l₁ + G.walkLen l₂ := by
  simp [walkLen]

/-- Walk reversal preserves length. -/
public theorem walkLen_revWalk (l : List G.D) : G.walkLen (G.revWalk l) = G.walkLen l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [revWalk_cons, walkLen_append, walkLen_cons, walkLen_nil, add_zero, G.len_rev,
      walkLen_cons, ih, add_comm]

/-- Every walk has nonnegative length. -/
public theorem walkLen_nonneg (l : List G.D) : 0 ≤ G.walkLen l := by
  induction l with
  | nil => exact le_rfl
  | cons d ds ih => rw [walkLen_cons]; linarith [G.len_pos d]

/-- Every nonempty walk has strictly positive length. -/
public theorem walkLen_pos_of_ne_nil {l : List G.D} (hl : l ≠ []) : 0 < G.walkLen l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d ds => rw [walkLen_cons]; linarith [G.len_pos d, G.walkLen_nonneg ds]

/-- A walk has zero length if and only if it is empty. -/
public theorem walkLen_eq_zero_iff {l : List G.D} : G.walkLen l = 0 ↔ l = [] := by
  constructor
  · intro h
    by_contra hne
    exact (G.walkLen_pos_of_ne_nil hne).ne' h
  · rintro rfl; rfl

/-- Empty list is reduced. -/
@[simp] public theorem isReduced_nil : G.IsReduced [] := by trivial

/-- Singleton list is reduced. -/
@[simp] public theorem isReduced_singleton (d : G.D) : G.IsReduced [d] := by trivial

/-- Two-step characterization of `IsReduced`. -/
public theorem isReduced_cons_cons {d₁ d₂ : G.D} {ds : List G.D} :
    G.IsReduced (d₁ :: d₂ :: ds) ↔ G.rev d₁ ≠ d₂ ∧ G.IsReduced (d₂ :: ds) := by rfl

/-- Tail of a reduced list is reduced. -/
public theorem isReduced_tail {d : G.D} {ds : List G.D} (h : G.IsReduced (d :: ds)) :
    G.IsReduced ds := by
  cases ds with
  | nil => trivial
  | cons d' ds' => exact h.2

/-- Characterization of `IsReduced` for concatenated lists. -/
public theorem isReduced_append_iff {l₁ l₂ : List G.D} :
    G.IsReduced (l₁ ++ l₂) ↔
      G.IsReduced l₁ ∧ G.IsReduced l₂ ∧
        ∀ d₁ d₂, l₁.getLast? = some d₁ → l₂.head? = some d₂ →
          G.rev d₁ ≠ d₂ := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b bs =>
        simp only [List.singleton_append, isReduced_cons_cons, isReduced_singleton, true_and,
          List.getLast?_singleton, List.head?_cons, Option.some.injEq]
        constructor
        · rintro ⟨hab, hb⟩
          exact ⟨hb, fun d₁ d₂ h1 h2 ↦ h1 ▸ h2 ▸ hab⟩
        · rintro ⟨hb, hadj⟩
          exact ⟨hadj a b rfl rfl, hb⟩
    | cons b bs =>
      simp only [List.cons_append, isReduced_cons_cons, List.getLast?_cons_cons]
      rw [← List.cons_append, ih]
      tauto

/-- Prefix of a reduced list is reduced. -/
public theorem isReduced_append_left {l₁ l₂ : List G.D} (h : G.IsReduced (l₁ ++ l₂)) :
    G.IsReduced l₁ := (G.isReduced_append_iff.mp h).1

/-- Suffix of a reduced list is reduced. -/
public theorem isReduced_append_right {l₁ l₂ : List G.D} (h : G.IsReduced (l₁ ++ l₂)) :
    G.IsReduced l₂ := (G.isReduced_append_iff.mp h).2.1

/-- `consReduce` preserves reducedness. -/
public theorem isReduced_consReduce (d : G.D) {l : List G.D} (hl : G.IsReduced l) :
    G.IsReduced (G.consReduce d l) := by
  cases l with
  | nil => trivial
  | cons d' ds =>
    simp only [consReduce]
    split_ifs with h
    · exact G.isReduced_tail hl
    · exact ⟨h, hl⟩

/-- `reduce` always outputs a reduced list. -/
public theorem isReduced_reduce (l : List G.D) : G.IsReduced (G.reduce l) := by
  induction l with
  | nil => trivial
  | cons d ds ih => exact G.isReduced_consReduce d ih

/-- `reduce` fixes any already reduced list. -/
public theorem reduce_of_isReduced {l : List G.D} (hl : G.IsReduced l) : G.reduce l = l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    have hds := G.isReduced_tail hl
    rw [reduce, ih hds]
    cases ds with
    | nil => rfl
    | cons d' ds' =>
      simp only [consReduce]
      split_ifs with h
      · exact absurd h hl.1
      · rfl

/-- `consReduce` preserves walk validity and target vertex. -/
public theorem isWalkFrom_consReduce {u : G.V} {d : G.D} {l : List G.D}
    (hsrc : G.src d = u) (hl : G.IsWalkFrom (G.tgt d) l) :
    G.IsWalkFrom u (G.consReduce d l) ∧
      G.walkTgt u (G.consReduce d l) = G.walkTgt (G.tgt d) l := by
  cases l with
  | nil => exact ⟨⟨hsrc, trivial⟩, rfl⟩
  | cons d' ds =>
    simp only [consReduce]
    split_ifs with h
    · subst h
      obtain ⟨_, hds⟩ := hl
      rw [G.tgt_rev, hsrc] at hds
      exact ⟨hds, by rw [walkTgt_cons, G.tgt_rev, hsrc]⟩
    · exact ⟨⟨hsrc, hl⟩, rfl⟩

/-- `reduce` preserves walk validity and target vertex. -/
public theorem isWalkFrom_reduce {u : G.V} {l : List G.D} (hl : G.IsWalkFrom u l) :
    G.IsWalkFrom u (G.reduce l) ∧ G.walkTgt u (G.reduce l) = G.walkTgt u l := by
  induction l generalizing u with
  | nil => exact ⟨trivial, rfl⟩
  | cons d ds ih =>
    obtain ⟨hsrc, hds⟩ := hl
    obtain ⟨hrw, hrt⟩ := ih hds
    obtain ⟨hw', ht'⟩ := G.isWalkFrom_consReduce hsrc hrw
    exact ⟨hw', ht'.trans hrt⟩

/-- Prepending `d` and `G.rev d` via `consReduce` cancels on any reduced list. -/
public theorem consReduce_cancel (d : G.D) {l : List G.D} (hl : G.IsReduced l) :
    G.consReduce d (G.consReduce (G.rev d) l) = l := by
  cases l with
  | nil => simp [consReduce]
  | cons d' ds =>
    simp only [consReduce, G.rev_rev]
    split_ifs with h
    · subst h
      cases ds with
      | nil => rfl
      | cons d'' ds' =>
        dsimp only
        split_ifs with h2
        · exact absurd h2 hl.1
        · rfl
    · simp only [↓reduceIte]

/-- Reduction absorbs right-factor reduction. -/
public theorem reduce_append_right (l₁ l₂ : List G.D) :
    G.reduce (l₁ ++ G.reduce l₂) = G.reduce (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact G.reduce_of_isReduced (G.isReduced_reduce l₂)
  | cons d ds ih => simp only [List.cons_append, reduce, ih]

/-- Reduction absorbs left-factor reduction. -/
public theorem reduce_append_left (l₁ l₂ : List G.D) :
    G.reduce (G.reduce l₁ ++ l₂) = G.reduce (l₁ ++ l₂) := by
  induction l₁ with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, reduce]
    rw [← ih]
    cases hr : G.reduce ds with
    | nil => rfl
    | cons d' rs =>
      simp only [consReduce]
      split_ifs with h
      · subst h
        simp only [List.cons_append, reduce]
        exact (G.consReduce_cancel d (G.isReduced_reduce (rs ++ l₂))).symm
      · rfl

/-- Left inverse cancellation under free reduction. -/
public theorem reduce_revWalk_cancel_left (l : List G.D) :
    G.reduce (G.revWalk l ++ l) = [] := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [revWalk_cons, List.append_assoc]
    calc G.reduce (G.revWalk ds ++ (G.rev d :: d :: ds))
        = G.reduce (G.revWalk ds ++ G.reduce (G.rev d :: d :: ds)) :=
          (G.reduce_append_right _ _).symm
      _ = G.reduce (G.revWalk ds ++ G.reduce ds) := by
          simp only [reduce]
          have hcan := G.consReduce_cancel (G.rev d) (G.isReduced_reduce ds)
          rw [G.rev_rev] at hcan
          rw [hcan]
      _ = G.reduce (G.revWalk ds ++ ds) := G.reduce_append_right _ _
      _ = [] := ih

/-- Right inverse cancellation under free reduction. -/
public theorem reduce_revWalk_cancel_right (l : List G.D) :
    G.reduce (l ++ G.revWalk l) = [] := by
  simpa only [G.revWalk_revWalk] using G.reduce_revWalk_cancel_left (G.revWalk l)

/-- Appending a single dart preserves reducedness iff the last dart is not `G.rev d`. -/
public theorem isReduced_append_singleton_iff {l : List G.D} {d : G.D} (hl : G.IsReduced l) :
    G.IsReduced (l ++ [d]) ↔ l.getLast? ≠ some (G.rev d) := by
  rw [G.isReduced_append_iff]
  simp only [hl, isReduced_singleton, true_and, List.head?_cons, Option.some.injEq]
  constructor
  · intro h hlast
    exact h (G.rev d) d hlast rfl (G.rev_rev d)
  · intro h d₁ d₂ hlast hd₂ hrev
    subst hd₂
    exact h (by rw [hlast, ← hrev, G.rev_rev])

/-- Reversing a reduced walk yields a reduced walk. -/
public theorem isReduced_revWalk {l : List G.D} (hl : G.IsReduced l) :
    G.IsReduced (G.revWalk l) := by
  induction l with
  | nil => trivial
  | cons d ds ih =>
    rw [revWalk_cons]
    have hred_ds := ih (G.isReduced_tail hl)
    rw [G.isReduced_append_singleton_iff hred_ds]
    cases ds with
    | nil => simp
    | cons d' ds' =>
      intro hlast
      rw [revWalk_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq, G.rev_rev] at hlast
      exact hl.1 (by rw [← hlast, G.rev_rev])

/-- Free reduction commutes with walk reversal. -/
public theorem reduce_revWalk (l : List G.D) :
    G.reduce (G.revWalk l) = G.revWalk (G.reduce l) := by
  have h1 : G.reduce (l ++ G.revWalk (G.reduce l)) = [] := by
    rw [← G.reduce_append_left, G.reduce_revWalk_cancel_right]
  calc G.reduce (G.revWalk l)
      = G.reduce (G.revWalk l ++ []) := by simp
    _ = G.reduce (G.revWalk l ++ G.reduce (l ++ G.revWalk (G.reduce l))) := by rw [h1]
    _ = G.reduce (G.revWalk l ++ (l ++ G.revWalk (G.reduce l))) := G.reduce_append_right _ _
    _ = G.reduce ((G.revWalk l ++ l) ++ G.revWalk (G.reduce l)) := by rw [List.append_assoc]
    _ = G.reduce (G.reduce (G.revWalk l ++ l) ++ G.revWalk (G.reduce l)) :=
        (G.reduce_append_left _ _).symm
    _ = G.reduce (G.revWalk (G.reduce l)) := by rw [G.reduce_revWalk_cancel_left]; rfl
    _ = G.revWalk (G.reduce l) := G.reduce_of_isReduced (G.isReduced_revWalk (G.isReduced_reduce l))

/-- Subadditivity of `walkLen` under `consReduce`. -/
public theorem walkLen_consReduce_le (d : G.D) (l : List G.D) :
    G.walkLen (G.consReduce d l) ≤ G.len d + G.walkLen l := by
  cases l with
  | nil => simp [consReduce]
  | cons d' ds =>
    simp only [consReduce]
    split_ifs with h
    · rw [walkLen_cons]; linarith [G.len_pos d, G.len_pos d']
    · simp only [walkLen_cons, le_refl]

/-- Subadditivity of `walkLen` under reduced concatenation. -/
public theorem walkLen_reduce_append_le (l₁ l₂ : List G.D) :
    G.walkLen (G.reduce (l₁ ++ l₂)) ≤ G.walkLen l₁ + G.walkLen l₂ := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, walkLen_nil, zero_add]
    induction l₂ with
    | nil => exact le_rfl
    | cons d ds ih =>
      exact (G.walkLen_consReduce_le d _).trans (by rw [walkLen_cons]; linarith)
  | cons d ds ih =>
    simp only [List.cons_append, reduce, walkLen_cons]
    exact (G.walkLen_consReduce_le d _).trans (by linarith)

/-- For any nonempty cyclically reduced loop `W` (`G.IsReduced (W ++ W)`), conjugating `W` by
any reduced walk `w` has reduced length at least `G.walkLen W`. -/
public theorem walkLen_le_reduce_conj {W : List G.D}
    (hW_ne : W ≠ []) (hW_cyc : G.IsReduced (W ++ W))
    {w : List G.D} (hw_red : G.IsReduced w) :
    G.walkLen W ≤ G.walkLen (G.reduce (G.revWalk w ++ W ++ w)) := by
  induction w generalizing W with
  | nil =>
    simp only [revWalk_nil, List.nil_append, List.append_nil]
    rw [G.reduce_of_isReduced (G.isReduced_append_left hW_cyc)]
  | cons d ds ih =>
    have hW_red : G.IsReduced W := G.isReduced_append_left hW_cyc
    have hds_red : G.IsReduced ds := G.isReduced_tail hw_red
    have hconj_eq : G.reduce (G.revWalk (d :: ds) ++ W ++ (d :: ds)) =
        G.reduce (G.revWalk ds ++ G.reduce ([G.rev d] ++ W ++ [d]) ++ ds) := by
      have h1 : G.revWalk (d :: ds) ++ W ++ (d :: ds) =
          G.revWalk ds ++ (([G.rev d] ++ W ++ [d]) ++ ds) := by
        simp [revWalk_cons, List.append_assoc]
      rw [h1, ← G.reduce_append_right (G.revWalk ds),
        ← G.reduce_append_left ([G.rev d] ++ W ++ [d]),
        G.reduce_append_right, ← List.append_assoc]
    cases hW : W with
    | nil => exact absurd hW hW_ne
    | cons a mid =>
      subst hW
      let b : G.D := (a :: mid).getLast (List.cons_ne_nil a mid)
      have hb_last : (a :: mid).getLast? = some b := List.getLast?_eq_some_getLast _
      have hba : G.rev b ≠ a := (G.isReduced_append_iff.mp hW_cyc).2.2 b a hb_last rfl
      by_cases hda : d = a
      · -- Case 1: `d = a`, cyclic rotation to `mid ++ [a]`.
        subst hda
        let W' : List G.D := mid ++ [d]
        have hW'_ne : W' ≠ [] := List.append_ne_nil_of_right_ne_nil mid (List.cons_ne_nil d [])
        have hWa_red : G.IsReduced ((d :: mid) ++ [d]) :=
          (G.isReduced_append_singleton_iff hW_red).mpr (by
            rw [hb_last]; intro h; exact hba (by
              have := Option.some.inj h; rw [this, G.rev_rev]))
        have hW'_cyc : G.IsReduced (W' ++ W') := by
          have hww : W' ++ W' = mid ++ ((d :: mid) ++ [d]) := by simp [W', List.append_assoc]
          rw [hww, G.isReduced_append_iff]
          refine ⟨G.isReduced_tail hW_red, hWa_red, fun d₁ d₂ hlast hhead ↦ ?_⟩
          have hd₂ : d₂ = d := Option.some.inj hhead.symm
          subst hd₂
          have hmid_ne : mid ≠ [] := by intro hm; simp [hm] at hlast
          have hb_mid : mid.getLast? = some b := by
            rw [← hb_last]; exact (List.getLast?_cons_of_ne_nil hmid_ne).symm
          have hd₁ : d₁ = b := Option.some.inj (hlast.symm.trans hb_mid)
          exact hd₁ ▸ hba
        have hred_mid : G.reduce ([G.rev d] ++ (d :: mid) ++ [d]) = W' := by
          have h1 : [G.rev d] ++ (d :: mid) ++ [d] = G.rev d :: ((d :: mid) ++ [d]) := rfl
          rw [h1, reduce, G.reduce_of_isReduced hWa_red]
          simp only [List.cons_append, consReduce, G.rev_rev, ↓reduceIte, W']
        rw [hconj_eq, hred_mid]
        have hlen : G.walkLen W' = G.walkLen (d :: mid) := by
          simp [W', walkLen_append, add_comm]
        rw [← hlen]
        exact ih hW'_ne hW'_cyc hds_red
      · by_cases hdb : G.rev d = b
        · -- Case 2: `G.rev d = b`, cyclic rotation to `b :: dropLast (a :: mid)`.
          let front : List G.D := (a :: mid).dropLast
          have hfb : front ++ [b] = a :: mid := List.dropLast_append_getLast _
          have hfront_red : G.IsReduced front :=
            G.isReduced_append_left (hfb.symm ▸ hW_red)
          let W' : List G.D := b :: front
          have hW'_ne : W' ≠ [] := List.cons_ne_nil b front
          have hbW_red : G.IsReduced (b :: (a :: mid)) := ⟨hba, hW_red⟩
          have hW'_red : G.IsReduced W' := by
            have h1 : b :: (a :: mid) = W' ++ [b] := by simp [W', ← hfb]
            exact G.isReduced_append_left (h1 ▸ hbW_red)
          have hW'_cyc : G.IsReduced (W' ++ W') := by
            have h1 : W' ++ W' = (b :: (a :: mid)) ++ front := by
              simp [W', ← hfb, List.append_assoc]
            rw [h1, G.isReduced_append_iff]
            refine ⟨hbW_red, hfront_red, fun d₁ d₂ h1 h2 ↦ ?_⟩
            have hd₁ : d₁ = b := by
              have hbl : (b :: (a :: mid)).getLast? = some b := by
                rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil a mid), hb_last]
              exact Option.some.inj (h1.symm.trans hbl)
            have hd₂ : d₂ = a := by
              cases hfr : front with
              | nil => simp [hfr] at h2
              | cons f fs =>
                rw [hfr] at h2 hfb
                have hf : f = a := List.head_eq_of_cons_eq hfb
                exact (Option.some.inj h2.symm).trans hf
            exact hd₁ ▸ hd₂ ▸ hba
          have hred_mid : G.reduce ([G.rev d] ++ (a :: mid) ++ [d]) = W' := by
            have hd_eq : d = G.rev b := by rw [← hdb, G.rev_rev]
            have h1 : [G.rev d] ++ (a :: mid) ++ [d] = W' ++ ([b] ++ [G.rev b]) := by
              rw [hdb, hd_eq, ← hfb]; simp [W', List.append_assoc]
            rw [h1, ← G.reduce_append_right]
            have hcan : G.reduce ([b] ++ [G.rev b]) = [] := by
              simpa [revWalk_singleton] using G.reduce_revWalk_cancel_right [b]
            rw [hcan, List.append_nil, G.reduce_of_isReduced hW'_red]
          rw [hconj_eq, hred_mid]
          have hlen : G.walkLen W' = G.walkLen (a :: mid) := by
            rw [← hfb]
            simp [W', walkLen_append, add_comm]
          rw [← hlen]
          exact ih hW'_ne hW'_cyc hds_red
        · -- Case 3: No cancellation at either end; full conjugate is already reduced.
          have hrev_last : (G.revWalk (d :: ds)).getLast? = some (G.rev d) := by
            rw [revWalk_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
          have hleft_red : G.IsReduced (G.revWalk (d :: ds) ++ (a :: mid)) := by
            rw [G.isReduced_append_iff]
            refine ⟨G.isReduced_revWalk hw_red, hW_red, fun d₁ d₂ h1 h2 ↦ ?_⟩
            have hd₁ : d₁ = G.rev d := Option.some.inj (h1.symm.trans hrev_last)
            have hd₂ : d₂ = a := Option.some.inj h2.symm
            rw [hd₁, hd₂, G.rev_rev]
            exact hda
          have hfull_red : G.IsReduced ((G.revWalk (d :: ds) ++ (a :: mid)) ++ (d :: ds)) := by
            rw [G.isReduced_append_iff]
            refine ⟨hleft_red, hw_red, fun d₁ d₂ h1 h2 ↦ ?_⟩
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a mid)] at h1
            have hd₁ : d₁ = b := Option.some.inj (h1.symm.trans hb_last)
            have hd₂ : d₂ = d := Option.some.inj h2.symm
            rw [hd₁, hd₂]
            intro heq
            exact hdb (by rw [← heq, G.rev_rev])
          rw [G.reduce_of_isReduced hfull_red, walkLen_append, walkLen_append]
          linarith [G.walkLen_nonneg (G.revWalk (d :: ds)), G.walkLen_nonneg (d :: ds)]

end MetricGraph

/-! ### 2. Reduced Walks and Vertex Metric `vdist` -/

/-- A reduced walk in `G` starting at a fixed basepoint `v₀`. -/
@[ext] public structure ReducedWalk (G : MetricGraph) (v₀ : G.V) where
  /-- The underlying list of darts. -/
  darts : List G.D
  /-- Validity as a walk starting at `v₀`. -/
  walk : G.IsWalkFrom v₀ darts
  /-- Reducedness of the walk. -/
  reduced : G.IsReduced darts

namespace ReducedWalk

variable {G : MetricGraph} {v₀ : G.V}

/-- The trivial empty walk at `v₀`. -/
public def nil (G : MetricGraph) (v₀ : G.V) : ReducedWalk G v₀ :=
  ⟨[], trivial, trivial⟩

/-- Target vertex of a reduced walk. -/
public def tgt (w : ReducedWalk G v₀) : G.V :=
  G.walkTgt v₀ w.darts

/-- Append a single dart `d` to a reduced walk when `w.darts ++ [d]` remains reduced. -/
public def snoc (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d])) : ReducedWalk G v₀ :=
  ⟨w.darts ++ [d], G.isWalkFrom_append.mpr ⟨w.walk, ⟨hsrc, trivial⟩⟩, hred⟩

/-- Metric distance between two vertices of the universal cover tree. -/
public def vdist (w₁ w₂ : ReducedWalk G v₀) : ℝ :=
  G.walkLen (G.reduce (G.revWalk w₁.darts ++ w₂.darts))

/-- `vdist` is nonnegative. -/
public theorem vdist_nonneg (w₁ w₂ : ReducedWalk G v₀) : 0 ≤ vdist w₁ w₂ :=
  G.walkLen_nonneg _

/-- Distance from a vertex to itself is zero. -/
@[simp] public theorem vdist_self (w : ReducedWalk G v₀) : vdist w w = 0 := by
  simp [vdist, G.reduce_revWalk_cancel_left]

/-- Distance between two vertices vanishes iff they are equal. -/
public theorem vdist_eq_zero_iff (w₁ w₂ : ReducedWalk G v₀) :
    vdist w₁ w₂ = 0 ↔ w₁ = w₂ := by
  constructor
  · intro h
    have hred0 : G.reduce (G.revWalk w₁.darts ++ w₂.darts) = [] := G.walkLen_eq_zero_iff.mp h
    apply ReducedWalk.ext
    calc w₁.darts
        = G.reduce w₁.darts := (G.reduce_of_isReduced w₁.reduced).symm
      _ = G.reduce (w₁.darts ++ []) := by simp
      _ = G.reduce (w₁.darts ++ G.reduce (G.revWalk w₁.darts ++ w₂.darts)) := by rw [hred0]
      _ = G.reduce (w₁.darts ++ (G.revWalk w₁.darts ++ w₂.darts)) := G.reduce_append_right _ _
      _ = G.reduce ((w₁.darts ++ G.revWalk w₁.darts) ++ w₂.darts) := by rw [List.append_assoc]
      _ = G.reduce (G.reduce (w₁.darts ++ G.revWalk w₁.darts) ++ w₂.darts) :=
          (G.reduce_append_left _ _).symm
      _ = G.reduce w₂.darts := by rw [G.reduce_revWalk_cancel_right]; rfl
      _ = w₂.darts := G.reduce_of_isReduced w₂.reduced
  · rintro rfl; exact vdist_self w₁

/-- Symmetry of `vdist`. -/
public theorem vdist_symm (w₁ w₂ : ReducedWalk G v₀) : vdist w₁ w₂ = vdist w₂ w₁ := by
  unfold vdist
  rw [← G.walkLen_revWalk, ← G.reduce_revWalk, G.revWalk_append, G.revWalk_revWalk]

/-- Triangle inequality for `vdist`. -/
public theorem vdist_triangle (w₁ w₂ w₃ : ReducedWalk G v₀) :
    vdist w₁ w₃ ≤ vdist w₁ w₂ + vdist w₂ w₃ := by
  unfold vdist
  have h1 : G.reduce (G.revWalk w₁.darts ++ w₃.darts) =
      G.reduce (G.reduce (G.revWalk w₁.darts ++ w₂.darts) ++
        G.reduce (G.revWalk w₂.darts ++ w₃.darts)) := by
    rw [G.reduce_append_left, G.reduce_append_right]
    calc G.reduce (G.revWalk w₁.darts ++ w₃.darts)
        = G.reduce (G.revWalk w₁.darts ++ ([] ++ w₃.darts)) := by simp
      _ = G.reduce (G.revWalk w₁.darts ++
            (G.reduce (w₂.darts ++ G.revWalk w₂.darts) ++ w₃.darts)) := by
          rw [G.reduce_revWalk_cancel_right]
      _ = G.reduce (G.revWalk w₁.darts ++
            G.reduce (G.reduce (w₂.darts ++ G.revWalk w₂.darts) ++ w₃.darts)) :=
          (G.reduce_append_right _ _).symm
      _ = G.reduce (G.revWalk w₁.darts ++
            G.reduce ((w₂.darts ++ G.revWalk w₂.darts) ++ w₃.darts)) := by
          rw [G.reduce_append_left]
      _ = G.reduce (G.revWalk w₁.darts ++ ((w₂.darts ++ G.revWalk w₂.darts) ++ w₃.darts)) :=
          G.reduce_append_right _ _
      _ = G.reduce ((G.revWalk w₁.darts ++ w₂.darts) ++
            (G.revWalk w₂.darts ++ w₃.darts)) := by
          simp [List.append_assoc]
  rw [h1]
  exact G.walkLen_reduce_append_le _ _

/-- Distance along a single edge equals the dart length. -/
public theorem vdist_snoc (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d])) :
    vdist w (w.snoc d hsrc hred) = G.len d := by
  unfold vdist snoc
  rw [← List.append_assoc, ← G.reduce_append_left, G.reduce_revWalk_cancel_left]
  simp [MetricGraph.reduce, MetricGraph.consReduce]

/-- Tree edge dichotomy: for any edge `(w, w.snoc d)` and any vertex `u`, the distances from `u`
to the two endpoints differ by exactly `G.len d`. -/
public theorem vdist_edge_dichotomy (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d])) (u : ReducedWalk G v₀) :
    vdist w u = G.len d + vdist (w.snoc d hsrc hred) u ∨
      vdist (w.snoc d hsrc hred) u = G.len d + vdist w u := by
  let r := G.reduce (G.revWalk w.darts ++ u.darts)
  have hr_eq : G.reduce (G.revWalk (w.snoc d hsrc hred).darts ++ u.darts) =
      G.consReduce (G.rev d) r := by
    simp only [snoc, G.revWalk_append, G.revWalk_singleton,
      List.cons_append, MetricGraph.reduce, r]
    rfl
  unfold vdist
  rw [hr_eq]
  change G.walkLen r = G.len d + G.walkLen (G.consReduce (G.rev d) r) ∨
    G.walkLen (G.consReduce (G.rev d) r) = G.len d + G.walkLen r
  cases r with
  | nil =>
    right
    simp [MetricGraph.consReduce, G.len_rev]
  | cons a as =>
    simp only [MetricGraph.consReduce, G.rev_rev]
    split_ifs with h
    · left; subst h; simp
    · right; simp [G.len_rev]

/-- Left action of a closed loop `g` at `v₀` on reduced walks. -/
public def deckVtx (g : List G.D) (hg_w : G.IsWalkFrom v₀ g) (hg_c : G.walkTgt v₀ g = v₀)
    (w : ReducedWalk G v₀) : ReducedWalk G v₀ :=
  ⟨G.reduce (g ++ w.darts),
    (G.isWalkFrom_reduce (G.isWalkFrom_append.mpr ⟨hg_w, hg_c.symm ▸ w.walk⟩)).1,
    G.isReduced_reduce _⟩

/-- `deckVtx` preserves target vertex in `G`. -/
public theorem tgt_deckVtx (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) :
    (w.deckVtx g hg_w hg_c).tgt = w.tgt := by
  unfold tgt deckVtx
  rw [(G.isWalkFrom_reduce (G.isWalkFrom_append.mpr ⟨hg_w, hg_c.symm ▸ w.walk⟩)).2,
    G.walkTgt_append, hg_c]

/-- `deckVtx` is an isometry of `vdist`. -/
public theorem vdist_deckVtx (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w₁ w₂ : ReducedWalk G v₀) :
    vdist (w₁.deckVtx g hg_w hg_c) (w₂.deckVtx g hg_w hg_c) = vdist w₁ w₂ := by
  unfold vdist deckVtx
  congr 1
  rw [← G.reduce_revWalk, G.reduce_append_left, G.reduce_append_right, G.revWalk_append]
  calc G.reduce ((G.revWalk w₁.darts ++ G.revWalk g) ++ (g ++ w₂.darts))
      = G.reduce (G.revWalk w₁.darts ++ ((G.revWalk g ++ g) ++ w₂.darts)) := by
        simp [List.append_assoc]
    _ = G.reduce (G.revWalk w₁.darts ++ G.reduce ((G.revWalk g ++ g) ++ w₂.darts)) :=
        (G.reduce_append_right _ _).symm
    _ = G.reduce (G.revWalk w₁.darts ++
          G.reduce (G.reduce (G.revWalk g ++ g) ++ w₂.darts)) := by
        rw [G.reduce_append_left]
    _ = G.reduce (G.revWalk w₁.darts ++ G.reduce w₂.darts) := by
        rw [G.reduce_revWalk_cancel_left]; rfl
    _ = G.reduce (G.revWalk w₁.darts ++ w₂.darts) := G.reduce_append_right _ _

/-- `deckVtx` by `G.revWalk g` is left inverse to `deckVtx` by `g`. -/
public theorem deckVtx_revWalk_cancel (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) :
    (w.deckVtx g hg_w hg_c).deckVtx (G.revWalk g)
      (hg_c ▸ (G.isWalkFrom_revWalk hg_w).1)
      (by simpa [hg_c] using (G.isWalkFrom_revWalk hg_w).2) = w := by
  apply ReducedWalk.ext
  simp only [deckVtx]
  rw [G.reduce_append_right, ← List.append_assoc, ← G.reduce_append_left,
    G.reduce_revWalk_cancel_left, List.nil_append, G.reduce_of_isReduced w.reduced]

/-- Darts of the empty reduced walk. -/
@[simp] public theorem nil_darts (G : MetricGraph) (v₀ : G.V) :
    (nil G v₀).darts = [] := by rfl

/-- Unfolding lemma for `ReducedWalk.tgt`. -/
public theorem tgt_def (w : ReducedWalk G v₀) : w.tgt = G.walkTgt v₀ w.darts := by rfl

/-- Darts of `ReducedWalk.snoc`. -/
@[simp] public theorem snoc_darts (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d])) :
    (w.snoc d hsrc hred).darts = w.darts ++ [d] := by rfl

/-- Target of `ReducedWalk.snoc`. -/
@[simp] public theorem snoc_tgt (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d])) :
    (w.snoc d hsrc hred).tgt = G.tgt d := by
  simp [tgt, snoc, G.walkTgt_append]

/-- Darts of `ReducedWalk.deckVtx`. -/
@[simp] public theorem deckVtx_darts (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) :
    (w.deckVtx g hg_w hg_c).darts = G.reduce (g ++ w.darts) := by rfl

/-- Unfolding lemma for `ReducedWalk.vdist`. -/
public theorem vdist_def (w₁ w₂ : ReducedWalk G v₀) :
    vdist w₁ w₂ = G.walkLen (G.reduce (G.revWalk w₁.darts ++ w₂.darts)) := by rfl

/-- Distinct reduced walks lie at distance at least any uniform lower bound on edge lengths. -/
public theorem le_vdist_of_ne {ℓ : ℝ} (hℓ : ∀ d : G.D, ℓ ≤ G.len d)
    {w₁ w₂ : ReducedWalk G v₀} (hne : w₁ ≠ w₂) : ℓ ≤ vdist w₁ w₂ := by
  have hred_ne : G.reduce (G.revWalk w₁.darts ++ w₂.darts) ≠ [] := by
    intro h0
    exact hne ((vdist_eq_zero_iff w₁ w₂).mp (by simp [vdist, h0]))
  cases hr : G.reduce (G.revWalk w₁.darts ++ w₂.darts) with
  | nil => exact absurd hr hred_ne
  | cons d₁ ds₁ =>
    rw [vdist_def, hr, MetricGraph.walkLen_cons]
    linarith [hℓ d₁, G.walkLen_nonneg ds₁]

end ReducedWalk

end TauCeti.RiemannSurface
