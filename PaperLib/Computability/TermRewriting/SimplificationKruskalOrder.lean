module

public import PaperLib.Computability.TermRewriting.ConfluenceCriticalPairs.NewmanKnuthBendixRpo

import PaperLib.Order.WellQuasiOrder.Basic
import PaperLib.Order.WellQuasiOrder.Higman
import PaperLib.Order.WellQuasiOrder.Kruskal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.WellFounded
import TauCeti.ModelTheory.Term.Substitution

/-!
# Simplification Orders, Kruskal Termination, LPO, and Knuth–Bendix Orders

Term-rewriting termination theory via rewrite orders, simplification orders, Kruskal's tree
theorem, Dershowitz's theorem, lexicographic path orders (LPO), and Knuth–Bendix orders (KBO)
under standard Lean axioms.

## Main definitions

* `PaperLib.TermRewriting.SimplificationOrder.IsRewriteOrder`,
  `IsGroundSimplificationOrder`, `IsSimplificationOrder`: strict rewrite orders and ground /
  open simplification orders on `L.Term V`.
* `PaperLib.TermRewriting.SimplificationOrder.TermHomeoEmbed`: homeomorphic term embedding on
  `L.Term V`.
* `PaperLib.TermRewriting.SimplificationOrder.varCount`, `termWeight`, `iterateUnary`,
  `IsAdmissibleWeight`, `Kbo`: variable multiplicity, structural term weight, admissible weight
  functions, and Knuth–Bendix orders on `L.Term V`.
* `PaperLib.TermRewriting.SimplificationOrder.AckermannFn`, `ackermannLang`, `ackermannPrec`,
  `ackermannRules`: Ackermann signature, precedence, and term rewriting system.

## Main results

* `PaperLib.TermRewriting.SimplificationOrder.exists_termHomeoEmbed_of_finite`: Kruskal's tree
  theorem for first-order terms over finite signatures and finite variables.
* `PaperLib.TermRewriting.SimplificationOrder.groundSimplificationOrder_finite_isWellFounded`,
  `simplificationOrder_finiteSig_isWellFounded`,
  `not_wellFounded_groundSimplification_infiniteVar`: Dershowitz's simplification-order
  well-foundedness theorem and sharpness without substitution stability.
* `PaperLib.TermRewriting.SimplificationOrder.lexPathOrder_isSimplificationOrder`,
  `lexPathOrder_ground_trichotomous`, `lexPathOrder_totalPrecedence_isSimplification`: LPO
  simplification-order and ground-totality theorems.
* `PaperLib.TermRewriting.SimplificationOrder.kbo_isSimplificationOrder`, `kbo_wellFounded`,
  `kbo_wellFounded_of_finite`, `knuthBendixOrder_admissibleWeight_groundTotal`: KBO
  simplification-order, well-foundedness, and ground-totality theorems.
* `PaperLib.TermRewriting.SimplificationOrder.ackermannRules_lpo_oriented`,
  `exists_nontrivial_kbo_admissible`, `not_groundTotal_of_incomparable_prec`: Ackermann LPO
  orientation and KBO admissibility / ground-totality sharpness results.

## References

* Joseph B. Kruskal, *Well-quasi-ordering, the tree theorem, and Vazsonyi's conjecture*,
  Transactions of the American Mathematical Society 95(2), 1960, pp. 210–225,
  DOI: 10.1090/s0002-9947-1960-0111704-1.
* C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*, Mathematical Proceedings of
  the Cambridge Philosophical Society 59(4), 1963, pp. 833–835,
  DOI: 10.1017/s0305004100003844.
* Donald E. Knuth and Peter B. Bendix, *Simple word problems in universal algebras*, in
  *Computational Problems in Abstract Algebra*, Pergamon Press, 1970, pp. 263–297.
* Nachum Dershowitz, *Orderings for term-rewriting systems*, Theoretical Computer Science 17(3),
  1982, pp. 279–301, DOI: 10.1016/0304-3975(82)90026-3.
* Franz Baader and Tobias Nipkow, *Term Rewriting and All That*, Cambridge University Press,
  1998, DOI: 10.1017/cbo9781139172752.
-/

public section

namespace PaperLib.TermRewriting.SimplificationOrder

open FirstOrder FirstOrder.Language
open Computability.RewritingLambda

universe u v w z

/-! ## Section 1: Rewrite Orders, Ground Simplification Orders, and Simplification Orders -/

section RewriteAndSimplificationOrders

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {lt : L.Term V → L.Term V → Prop}

private theorem context_fill_mono
    (hmono : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
      {s t : L.Term V}, lt s t →
        lt (.func f (Function.update args i s)) (.func f (Function.update args i t)))
    (C : TermContext L V) {s t : L.Term V} (hst : lt s t) : lt (C.fill s) (C.fill t) := by
  induction C with
  | hole => simpa only [TermContext.fill_hole] using hst
  | func f i args _ ih => simp only [TermContext.fill_func]; exact hmono f i args ih

/-- Strict rewrite order on `L.Term V`: strict partial order closed under contexts and
substitutions. -/
structure IsRewriteOrder (lt : L.Term V → L.Term V → Prop) : Prop where
  isStrictOrder : IsStrictOrder (L.Term V) lt
  context_mono : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
    {s t : L.Term V}, lt s t →
      lt (.func f (Function.update args i s)) (.func f (Function.update args i t))
  subst_mono : ∀ (σ : V → L.Term V) {s t : L.Term V}, lt s t → lt (s.subst σ) (t.subst σ)

/-- Characterization of `IsRewriteOrder`. -/
theorem isRewriteOrder_iff : IsRewriteOrder lt ↔ IsStrictOrder (L.Term V) lt ∧
    (∀ {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V) {s t : L.Term V},
      lt s t → lt (.func f (Function.update args i s)) (.func f (Function.update args i t))) ∧
    (∀ (σ : V → L.Term V) {s t : L.Term V}, lt s t → lt (s.subst σ) (t.subst σ)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Irreflexivity of a rewrite order. -/
theorem IsRewriteOrder.irrefl (h : IsRewriteOrder lt) (t : L.Term V) : ¬ lt t t :=
  h.isStrictOrder.toIrrefl.irrefl t

/-- Transitivity of a rewrite order. -/
theorem IsRewriteOrder.trans (h : IsRewriteOrder lt) {s t u : L.Term V} (hst : lt s t)
    (htu : lt t u) : lt s u := h.isStrictOrder.toIsTrans.trans s t u hst htu

/-- Asymmetry of a rewrite order. -/
theorem IsRewriteOrder.asymm (h : IsRewriteOrder lt) {s t : L.Term V} (hst : lt s t) :
    ¬ lt t s := fun hts ↦ h.irrefl s (h.trans hst hts)

/-- Closure of a rewrite order under one-hole contexts `TermContext.fill`. -/
theorem IsRewriteOrder.context (h : IsRewriteOrder lt) (C : TermContext L V) {s t : L.Term V}
    (hst : lt s t) : lt (C.fill s) (C.fill t) := context_fill_mono h.context_mono C hst

/-- Well-founded rewrite order orienting `R` implies strong normalization of `TermRewriteStep R`. -/
theorem IsRewriteOrder.isStrongNormalizing_of_wellFounded (h : IsRewriteOrder lt)
    (hwf : WellFounded lt) {R : L.Term V → L.Term V → Prop} (horient : ∀ l r, R l r → lt r l) :
    IsStrongNormalizing (TermRewriteStep R) := by
  rw [isStrongNormalizing_iff]; refine Subrelation.wf (r := lt) (fun hstep ↦ ?_) hwf
  induction hstep with
  | root σ hR => exact h.subst_mono σ (horient _ _ hR)
  | func f i args _ ih => simpa only [Function.update_eq_self] using h.context_mono f i args ih

/-- Ground simplification order on `L.Term V`: strict partial order with context monotonicity and
the immediate subterm property, without substitution stability. -/
structure IsGroundSimplificationOrder (lt : L.Term V → L.Term V → Prop) : Prop where
  isStrictOrder : IsStrictOrder (L.Term V) lt
  context_mono : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
    {s t : L.Term V}, lt s t →
      lt (.func f (Function.update args i s)) (.func f (Function.update args i t))
  subterm : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n),
    lt (ts i) (.func f ts)

/-- Characterization of `IsGroundSimplificationOrder`. -/
theorem isGroundSimplificationOrder_iff : IsGroundSimplificationOrder lt ↔
    IsStrictOrder (L.Term V) lt ∧
      (∀ {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V) {s t : L.Term V},
        lt s t → lt (.func f (Function.update args i s)) (.func f (Function.update args i t))) ∧
      (∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n),
        lt (ts i) (.func f ts)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Irreflexivity of a ground simplification order. -/
theorem IsGroundSimplificationOrder.irrefl (h : IsGroundSimplificationOrder lt) (t : L.Term V) :
    ¬ lt t t := h.isStrictOrder.toIrrefl.irrefl t

/-- Transitivity of a ground simplification order. -/
theorem IsGroundSimplificationOrder.trans (h : IsGroundSimplificationOrder lt) {s t u : L.Term V}
    (hst : lt s t) (htu : lt t u) : lt s u := h.isStrictOrder.toIsTrans.trans s t u hst htu

/-- Closure of a ground simplification order under one-hole contexts `TermContext.fill`. -/
theorem IsGroundSimplificationOrder.context (h : IsGroundSimplificationOrder lt)
    (C : TermContext L V) {s t : L.Term V} (hst : lt s t) : lt (C.fill s) (C.fill t) :=
  context_fill_mono h.context_mono C hst

/-- Weak subterm monotonicity along a one-hole context in a ground simplification order. -/
theorem IsGroundSimplificationOrder.subterm_le (h : IsGroundSimplificationOrder lt)
    (C : TermContext L V) (t : L.Term V) : t = C.fill t ∨ lt t (C.fill t) := by
  induction C with
  | hole => exact Or.inl (TermContext.fill_hole t).symm
  | func f i args ctx ih =>
    simp only [TermContext.fill_func]
    have hsub : lt (ctx.fill t) (.func f (Function.update args i (ctx.fill t))) := by
      simpa only [Function.update_self] using h.subterm f (Function.update args i (ctx.fill t)) i
    exact ih.elim (fun heq ↦ Or.inr (heq ▸ hsub)) fun hlt ↦ Or.inr (h.trans hlt hsub)

/-- Simplification order on `L.Term V` (Baader–Nipkow Def. 5.2.1): rewrite order with the
immediate subterm property. -/
structure IsSimplificationOrder (lt : L.Term V → L.Term V → Prop) : Prop where
  isStrictOrder : IsStrictOrder (L.Term V) lt
  context_mono : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
    {s t : L.Term V}, lt s t →
      lt (.func f (Function.update args i s)) (.func f (Function.update args i t))
  subst_mono : ∀ (σ : V → L.Term V) {s t : L.Term V}, lt s t → lt (s.subst σ) (t.subst σ)
  subterm : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n),
    lt (ts i) (.func f ts)

/-- Characterization of `IsSimplificationOrder`. -/
theorem isSimplificationOrder_iff : IsSimplificationOrder lt ↔ IsStrictOrder (L.Term V) lt ∧
    (∀ {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V) {s t : L.Term V},
      lt s t → lt (.func f (Function.update args i s)) (.func f (Function.update args i t))) ∧
    (∀ (σ : V → L.Term V) {s t : L.Term V}, lt s t → lt (s.subst σ) (t.subst σ)) ∧
    (∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n),
      lt (ts i) (.func f ts)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every simplification order is a rewrite order. -/
theorem IsSimplificationOrder.toIsRewriteOrder (h : IsSimplificationOrder lt) :
    IsRewriteOrder lt := ⟨h.1, h.2, h.3⟩

/-- Every simplification order is a ground simplification order. -/
theorem IsSimplificationOrder.toIsGroundSimplificationOrder (h : IsSimplificationOrder lt) :
    IsGroundSimplificationOrder lt := ⟨h.1, h.2, h.4⟩

/-- Irreflexivity of a simplification order. -/
theorem IsSimplificationOrder.irrefl (h : IsSimplificationOrder lt) (t : L.Term V) : ¬ lt t t :=
  h.toIsRewriteOrder.irrefl t

/-- Transitivity of a simplification order. -/
theorem IsSimplificationOrder.trans (h : IsSimplificationOrder lt) {s t u : L.Term V}
    (hst : lt s t) (htu : lt t u) : lt s u := h.toIsRewriteOrder.trans hst htu

/-- Closure of a simplification order under one-hole contexts `TermContext.fill`. -/
theorem IsSimplificationOrder.context (h : IsSimplificationOrder lt) (C : TermContext L V)
    {s t : L.Term V} (hst : lt s t) : lt (C.fill s) (C.fill t) :=
  h.toIsRewriteOrder.context C hst

/-- Weak subterm monotonicity along a one-hole context in a simplification order. -/
theorem IsSimplificationOrder.subterm_le (h : IsSimplificationOrder lt) (C : TermContext L V)
    (t : L.Term V) : t = C.fill t ∨ lt t (C.fill t) :=
  h.toIsGroundSimplificationOrder.subterm_le C t

end RewriteAndSimplificationOrders

/-! ## Section 2: Homeomorphic Term Embedding and Dershowitz's Theorem -/

section HomeomorphicEmbeddingAndDershowitz

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

/-- Native homeomorphic embedding relation on first-order terms `L.Term V`. -/
inductive TermHomeoEmbed : L.Term V → L.Term V → Prop
  | var (x : V) : TermHomeoEmbed (.var x) (.var x)
  | subterm {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) {s : L.Term V} :
      TermHomeoEmbed s (ts i) → TermHomeoEmbed s (.func f ts)
  | cong {n : ℕ} (f : L.Functions n) {ss ts : Fin n → L.Term V} :
      (∀ i : Fin n, TermHomeoEmbed (ss i) (ts i)) → TermHomeoEmbed (.func f ss) (.func f ts)

/-- Variable-to-variable homeomorphic embedding holds if and only if variables coincide. -/
@[simp] theorem termHomeoEmbed_var_var_iff {x y : V} :
    TermHomeoEmbed (L := L) (.var x) (.var y) ↔ x = y :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .var x⟩

/-- No function application homeomorphically embeds into a variable. -/
@[simp] theorem not_termHomeoEmbed_func_var {n : ℕ} (f : L.Functions n)
    (ss : Fin n → L.Term V) (x : V) : ¬ TermHomeoEmbed (.func f ss) (.var x) :=
  fun h ↦ by cases h

/-- One-step unfolding of homeomorphic embedding into a function-application term. -/
theorem termHomeoEmbed_func_right_iff {s : L.Term V} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term V} :
    TermHomeoEmbed s (.func f ts) ↔ (∃ i : Fin n, TermHomeoEmbed s (ts i)) ∨
      ∃ ss : Fin n → L.Term V, s = .func f ss ∧ ∀ i : Fin n, TermHomeoEmbed (ss i) (ts i) :=
  ⟨fun h ↦ by cases h with
    | subterm _ _ i hi => exact Or.inl ⟨i, hi⟩ | cong _ hss => exact Or.inr ⟨_, rfl, hss⟩,
   fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ .subterm f ts i hi) fun ⟨_, hss_eq, hss⟩ ↦ hss_eq ▸ .cong f hss⟩

/-- Reflexivity of `TermHomeoEmbed`. -/
theorem termHomeoEmbed_refl (t : L.Term V) : TermHomeoEmbed t t := by
  induction t with | var x => exact .var x | func f _ ih => exact .cong f ih

private theorem forall₂_ofFn_iff {α : Type*} {r : α → α → Prop} :
    ∀ {n : ℕ} {u v : Fin n → α},
      List.Forall₂ r (List.ofFn u) (List.ofFn v) ↔ ∀ i : Fin n, r (u i) (v i)
  | 0, _, _ => by simp
  | _ + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ, List.forall₂_cons,
      forall₂_ofFn_iff (u := fun i ↦ u i.succ) (v := fun i ↦ v i.succ), Fin.forall_fin_succ]

private theorem dominatedSubword_ofFn_iff {α : Type*} {r : α → α → Prop} {n : ℕ}
    {u v : Fin n → α} :
    Order.DominatedSubword r (List.ofFn u) (List.ofFn v) ↔ ∀ i : Fin n, r (u i) (v i) :=
  ⟨fun h ↦ forall₂_ofFn_iff.mp (h.forall₂_of_length_le (by simp)),
   fun h ↦ List.Forall₂.dominatedSubword (forall₂_ofFn_iff.mpr h)⟩

private def termToRoseTree : L.Term V → Order.RoseTree (V ⊕ Σ n, L.Functions n)
  | .var x => .node (.inl x) []
  | .func f ts => .node (.inr ⟨_, f⟩) (List.ofFn fun i ↦ termToRoseTree (ts i))

private theorem termHomeoEmbed_iff_treeEmbed {s t : L.Term V} :
    TermHomeoEmbed s t ↔ Order.TreeEmbed (· = ·) (termToRoseTree s) (termToRoseTree t) := by
  constructor
  · intro h; induction h with
    | var _ => exact Order.TreeEmbed.refl _
    | subterm _ _ i _ ih => exact Order.TreeEmbed.subtree (List.mem_ofFn.mpr ⟨i, rfl⟩) ih
    | cong _ _ ih => exact Order.TreeEmbed.branch rfl (dominatedSubword_ofFn_iff.mpr ih)
  · induction t generalizing s with
    | var y =>
      intro h; rw [termToRoseTree, Order.treeEmbed_node_nil_right_iff] at h
      cases s with
      | var _ => simp only [termToRoseTree, Order.RoseTree.label_node, Sum.inl.injEq] at h
                 rw [h.1]; exact .var y
      | func _ _ => simp only [termToRoseTree, Order.RoseTree.label_node] at h; cases h.1
    | @func n f ts ih =>
      intro h; rw [termToRoseTree, Order.treeEmbed_node_right_iff] at h
      rcases h with ⟨hlbl, hcs⟩ | ⟨c, hc, htc⟩
      · cases s with
        | var _ => simp only [termToRoseTree, Order.RoseTree.label_node] at hlbl; cases hlbl
        | @func m g ss =>
          simp only [termToRoseTree, Order.RoseTree.label_node, Order.RoseTree.children_node,
            Sum.inr.injEq] at hlbl hcs
          rcases Sigma.mk.inj_iff.mp hlbl with ⟨rfl, hgf⟩; rw [heq_eq_eq] at hgf; subst hgf
          exact .cong g fun i ↦ ih i (dominatedSubword_ofFn_iff.mp hcs i)
      · rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩; exact .subterm f ts i (ih i htc)

/-- Transitivity of `TermHomeoEmbed`. -/
theorem termHomeoEmbed_trans {s t u : L.Term V} (hst : TermHomeoEmbed s t)
    (htu : TermHomeoEmbed t u) : TermHomeoEmbed s u :=
  termHomeoEmbed_iff_treeEmbed.mpr (Order.TreeEmbed.trans
    (termHomeoEmbed_iff_treeEmbed.mp hst) (termHomeoEmbed_iff_treeEmbed.mp htu))

/-- Kruskal's tree theorem for first-order terms over finite signatures and finite variables. -/
theorem exists_termHomeoEmbed_of_finite [Finite (Σ n, L.Functions n)] [Finite V]
    (f : ℕ → L.Term V) : ∃ i j : ℕ, i < j ∧ TermHomeoEmbed (f i) (f j) := by
  have hsum : WellQuasiOrdered (· = · : (V ⊕ Σ n, L.Functions n) → _ → Prop) :=
    ((Finite.wellQuasiOrdered (· = · : V → V → Prop)).sumLiftRel
      (Finite.wellQuasiOrdered (· = · : (Σ n, L.Functions n) → _ → Prop))).mono
      (fun _ _ h ↦ by cases h <;> simp_all)
  exact (hsum.treeEmbed.onFun termToRoseTree fun _ _ h ↦ termHomeoEmbed_iff_treeEmbed.mpr h) f

private theorem func_eq_or_lt_of_forall {lt : L.Term V → L.Term V → Prop}
    (hord : IsGroundSimplificationOrder lt) {n : ℕ} (f : L.Functions n)
    {ss ts : Fin n → L.Term V} (h : ∀ i : Fin n, ss i = ts i ∨ lt (ss i) (ts i)) :
    Term.func f ss = Term.func f ts ∨ lt (Term.func f ss) (Term.func f ts) := by
  let seg (k : ℕ) : Fin n → L.Term V := fun j ↦ if j.val < k then ts j else ss j
  suffices hseg : ∀ k ≤ n, Term.func f ss = Term.func f (seg k) ∨
      lt (Term.func f ss) (Term.func f (seg k)) by
    simpa only [show seg n = ts from
      funext fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h] using hseg n le_rfl
  intro k hk; induction k with
  | zero => exact Or.inl (congrArg (Term.func f) (funext fun j ↦ by simp [seg]))
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have hmid : Function.update (seg k) i (ss i) = seg k :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj, seg, i]
    have hmn : Function.update (seg k) i (ts i) = seg (k + 1) := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [seg, i]
      · have : j.val ≠ k := fun heq ↦ hj (Fin.ext heq)
        simp [hj, seg, show (j.val < k + 1) ↔ (j.val < k) by omega]
    rcases ih (Nat.le_of_succ_le hk) with heq | hlt <;> rcases h i with hi_eq | hi_lt
    · exact Or.inl (heq.trans (congrArg (Term.func f) (by rw [← hmid, hi_eq, hmn])))
    · exact Or.inr (heq ▸ (by simpa only [hmid, hmn] using hord.context_mono f i (seg k) hi_lt))
    · exact Or.inr (by rw [← hmn, ← hi_eq, hmid]; exact hlt)
    · exact Or.inr (hord.trans hlt
        (by simpa only [hmid, hmn] using hord.context_mono f i (seg k) hi_lt))

/-- Any ground simplification order refines homeomorphic term embedding. -/
theorem IsGroundSimplificationOrder.eq_or_lt_of_termHomeoEmbed {lt : L.Term V → L.Term V → Prop}
    (hord : IsGroundSimplificationOrder lt) {s t : L.Term V} (h : TermHomeoEmbed s t) :
    s = t ∨ lt s t := by
  induction h with
  | var _ => exact Or.inl rfl
  | subterm f ts i _ ih =>
    exact ih.elim (fun heq ↦ Or.inr (heq ▸ hord.subterm f ts i))
      fun hlt ↦ Or.inr (hord.trans hlt (hord.subterm f ts i))
  | cong f _ ih => exact func_eq_or_lt_of_forall hord f ih

private theorem exists_descending_of_not_wellFounded {α : Sort*} {r : α → α → Prop}
    (hnwf : ¬ WellFounded r) : ∃ f : ℕ → α, ∀ k : ℕ, r (f (k + 1)) (f k) := by
  have hex₀ : ∃ a : α, ¬ Acc r a := by by_contra h; push Not at h; exact hnwf ⟨h⟩
  have hstep : ∀ a : {x : α // ¬ Acc r x}, ∃ b : {x : α // ¬ Acc r x}, r b.1 a.1 := fun ⟨a, ha⟩ ↦ by
    by_contra h; push Not at h; exact ha ⟨a, fun b hba ↦ by_contra fun hb ↦ h ⟨b, hb⟩ hba⟩
  let seq : ℕ → {x : α // ¬ Acc r x} :=
    Nat.rec ⟨Classical.choose hex₀, Classical.choose_spec hex₀⟩ fun _ c ↦ Classical.choose (hstep c)
  exact ⟨fun k ↦ (seq k).1, fun k ↦ Classical.choose_spec (hstep (seq k))⟩

private theorem not_descending_of_wellFounded {α : Sort*} {r : α → α → Prop}
    (hwf : WellFounded r) {f : ℕ → α} (hf : ∀ k : ℕ, r (f (k + 1)) (f k)) : False :=
  hwf.induction (C := fun x ↦ (∃ k : ℕ, f k = x) → False) (f 0)
    (fun _ ih ⟨k, hk⟩ ↦ ih (f (k + 1)) (hk ▸ hf k) ⟨k + 1, rfl⟩) ⟨0, rfl⟩

private theorem descending_lt_of_lt {α : Type*} {r : α → α → Prop} [IsTrans α r]
    {f : ℕ → α} (hf : ∀ k : ℕ, r (f (k + 1)) (f k)) {i j : ℕ} (hij : i < j) : r (f j) (f i) := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact IsTrans.trans (f (j + 1)) (f j) (f i) (hf j) (ih hlt)
    · exact hf i

/-- **Ground Simplification Order Termination**: over a finite signature and finite variable type,
every ground simplification order is well-founded. -/
theorem groundSimplificationOrder_finite_isWellFounded [Finite (Σ n, L.Functions n)] [Finite V]
    {lt : L.Term V → L.Term V → Prop} (hord : IsGroundSimplificationOrder lt) :
    WellFounded lt := by
  by_contra hnwf; rcases exists_descending_of_not_wellFounded hnwf with ⟨f, hf⟩
  obtain ⟨i, j, hij, hemb⟩ := exists_termHomeoEmbed_of_finite (L := L) (V := V) f
  have hdesc : lt (f j) (f i) :=
    let _ := hord.isStrictOrder.toIsTrans; descending_lt_of_lt hf hij
  rcases hord.eq_or_lt_of_termHomeoEmbed hemb with heq | hlt
  · rw [heq] at hdesc; exact hord.irrefl (f j) hdesc
  · exact hord.irrefl (f i) (hord.trans hlt hdesc)

/-- **Dershowitz's Simplification Order Theorem**: over any finite signature `Σ n, L.Functions n`
and arbitrary variable type `V`, every simplification order `lt` on `L.Term V` is well-founded. -/
theorem simplificationOrder_finiteSig_isWellFounded [Finite (Σ n, L.Functions n)]
    {V : Type w} {lt : L.Term V → L.Term V → Prop} (hord : IsSimplificationOrder lt) :
    WellFounded lt := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne; let g : Unit → V := fun _ ↦ v₀
    let lt₁ : L.Term Unit → L.Term Unit → Prop := fun a b ↦ lt (a.relabel g) (b.relabel g)
    have hord₁ : IsGroundSimplificationOrder lt₁ :=
      { isStrictOrder := { irrefl := fun _ ht ↦ hord.irrefl _ ht, trans := fun _ _ _ ↦ hord.trans }
        context_mono := fun f i args s t hst ↦ by
          have hupd : ∀ u : L.Term Unit, (fun j ↦ (Function.update args i u j).relabel g) =
              Function.update (fun j ↦ (args j).relabel g) i (u.relabel g) := fun u ↦
            funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
          dsimp only [lt₁]; simp only [Term.relabel]; rw [hupd s, hupd t]
          exact hord.context_mono f i (fun j ↦ (args j).relabel g) hst
        subterm := fun f ts i ↦ by
          dsimp only [lt₁]; simp only [Term.relabel]
          exact hord.subterm f (fun j ↦ (ts j).relabel g) i }
    have hwf₁ := groundSimplificationOrder_finite_isWellFounded hord₁
    by_contra hnwf; rcases exists_descending_of_not_wellFounded hnwf with ⟨f, hf⟩
    have hrel : ∀ t : L.Term V, ((t.relabel fun _ ↦ ()).relabel g) = t.subst fun _ ↦ .var v₀ :=
      fun t ↦ by rw [Term.relabel_eq_subst, Term.relabel_eq_subst, Term.subst_subst]; rfl
    exact not_descending_of_wellFounded hwf₁ (f := fun k ↦ (f k).relabel fun _ ↦ ()) fun k ↦ by
      dsimp only [lt₁]; rw [hrel, hrel]; exact hord.subst_mono (fun _ ↦ .var v₀) (hf k)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    exact groundSimplificationOrder_finite_isWellFounded hord.toIsGroundSimplificationOrder

/-- Every TRS over a finite signature oriented by a simplification order terminates. -/
theorem IsSimplificationOrder.isStrongNormalizing_of_finiteSig [Finite (Σ n, L.Functions n)]
    {lt : L.Term V → L.Term V → Prop} (hord : IsSimplificationOrder lt)
    {R : L.Term V → L.Term V → Prop} (horient : ∀ l r, R l r → lt r l) :
    IsStrongNormalizing (TermRewriteStep R) :=
  hord.toIsRewriteOrder.isStrongNormalizing_of_wellFounded
    (simplificationOrder_finiteSig_isWellFounded hord) horient

private inductive UnaryWitnessFn : ℕ → Type | succ : UnaryWitnessFn 1

private abbrev unaryWitnessLang : FirstOrder.Language.{0, 0} where
  Functions := UnaryWitnessFn; Relations _ := Empty

private def unaryWitnessSigEquiv : (Σ n, UnaryWitnessFn n) ≃ Unit where
  toFun _ := (); invFun _ := ⟨1, .succ⟩
  left_inv := fun ⟨_, .succ⟩ ↦ rfl; right_inv _ := rfl

/-- Sharpness witness for Dershowitz's theorem: without `subst_mono` or finiteness of `V`, a
ground simplification order over a nonempty finite signature and `V = ℕ` need not be well-founded.
-/
theorem not_wellFounded_groundSimplification_infiniteVar :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : Finite (Σ n, L.Functions n))
      (_ : Nonempty (Σ n, L.Functions n)) (lt : L.Term ℕ → L.Term ℕ → Prop),
      IsGroundSimplificationOrder lt ∧ ¬ WellFounded lt := by
  let rank : unaryWitnessLang.Term ℕ → ℤ :=
    Term.rec (motive := fun _ ↦ ℤ) (fun n ↦ -(n : ℤ)) (fun f _ ih ↦ by cases f; exact 1 + ih 0)
  let lt : unaryWitnessLang.Term ℕ → unaryWitnessLang.Term ℕ → Prop := fun s t ↦ rank s < rank t
  have hord : IsGroundSimplificationOrder lt :=
    { isStrictOrder := { irrefl := fun _ ht ↦ lt_irrefl _ ht, trans := fun _ _ _ ↦ lt_trans }
      context_mono := fun f i _ _ _ h ↦ by
        cases f; rw [Subsingleton.elim i 0]; exact Int.add_lt_add_left h 1
      subterm := fun f ts i ↦ by
        cases f; rw [Subsingleton.elim i 0]; change rank (ts 0) < 1 + rank (ts 0); omega }
  refine ⟨unaryWitnessLang, Finite.of_equiv Unit unaryWitnessSigEquiv.symm, ⟨⟨1, .succ⟩⟩, lt,
    hord, fun hwf ↦ not_descending_of_wellFounded hwf (f := fun k : ℕ ↦ .var k) fun k ↦ ?_⟩
  change -(↑(k + 1) : ℤ) < -(k : ℤ); omega

end HomeomorphicEmbeddingAndDershowitz

/-! ## Section 3: Lexicographic Path Orders (LPO) -/

section LexicographicPathOrder

variable {L : FirstOrder.Language.{u, v}} {V : Type w}
variable {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}

/-- `Lpo prec` is a simplification order on `L.Term V` for any strict partial precedence `prec`. -/
theorem lexPathOrder_isSimplificationOrder [Std.Irrefl prec] [IsTrans (Σ n, L.Functions n) prec] :
    IsSimplificationOrder (Lpo (L := L) (V := V) prec) where
  isStrictOrder := { irrefl := lpo_irrefl, trans := fun _ _ _ ↦ lpo_trans }
  context_mono f i args _ _ hst := lpo_func_update f i args hst
  subst_mono σ _ _ hst := lpo_subst σ hst
  subterm f ts i := lpo_subterm f ts i

private theorem exists_first_ne {α : Type*} {n : ℕ} (ss ts : Fin n → α) :
    (∀ i : Fin n, ss i = ts i) ∨
      ∃ i : Fin n, (∀ j : Fin n, j < i → ss j = ts j) ∧ ss i ≠ ts i := by
  classical
  by_cases h : ∃ k : ℕ, ∃ hk : k < n, ss ⟨k, hk⟩ ≠ ts ⟨k, hk⟩
  · right; let k₀ := Nat.find h; have hk₀ := Nat.find_spec h
    exact ⟨⟨k₀, hk₀.1⟩, fun j hj ↦ by_contra fun hne ↦ Nat.find_min h hj ⟨j.isLt, hne⟩, hk₀.2⟩
  · left; intro i; by_contra hne; exact h ⟨i.1, i.2, hne⟩

/-- On ground terms `L.Term Empty`, `Lpo prec` is trichotomous for any strict total precedence. -/
theorem lexPathOrder_ground_trichotomous [IsStrictTotalOrder (Σ n, L.Functions n) prec] :
    Std.Trichotomous (Lpo (L := L) (V := Empty) prec) := by
  suffices h : ∀ N : ℕ, ∀ s t : L.Term Empty, termSize s + termSize t = N →
      Lpo prec s t ∨ s = t ∨ Lpo prec t s from
    ⟨fun s t h1 h2 ↦ (h _ s t rfl).elim (fun a ↦ absurd a h1)
      (fun b ↦ b.elim id fun c ↦ absurd c h2)⟩
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro s t hN
  cases s with | var x => exact Empty.elim x | @func m f ss =>
  cases t with | var y => exact Empty.elim y | @func n g ts =>
  by_cases h₁ : ∀ i : Fin m, Lpo prec (ss i) (.func g ts)
  · by_cases h₂ : ∀ j : Fin n, Lpo prec (ts j) (.func f ss)
    · rcases trichotomous (r := prec) ⟨m, f⟩ ⟨n, g⟩ with hlt | heq | hgt
      · exact Or.inl (Lpo.prec_gt hlt h₁)
      · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hfg⟩; rw [heq_eq_eq] at hfg; subst hfg
        rcases exists_first_ne ss ts with hall | ⟨i, hpref, hne⟩
        · exact Or.inr (Or.inl (congrArg (Term.func f) (funext hall)))
        · have := termSize_lt_func f ss i; have := termSize_lt_func f ts i
          rcases ih _ (by omega) (ss i) (ts i) rfl with hlt_i | heq_i | hgt_i
          · exact Or.inl (Lpo.lex i hpref hlt_i h₁)
          · exact absurd heq_i hne
          · exact Or.inr (Or.inr (Lpo.lex i (fun j hj ↦ (hpref j hj).symm) hgt_i h₂))
      · exact Or.inr (Or.inr (Lpo.prec_gt hgt h₂))
    · push Not at h₂; rcases h₂ with ⟨j, hj⟩; have := termSize_lt_func g ts j
      rcases ih _ (by omega) (.func f ss) (ts j) rfl with hlt | heq | hgt <;>
        [exact Or.inl (Lpo.subterm_lt j hlt);
         exact Or.inl (Lpo.subterm_eq j heq); exact absurd hgt hj]
  · push Not at h₁; rcases h₁ with ⟨i, hi⟩; have := termSize_lt_func f ss i
    rcases ih _ (by omega) (ss i) (.func g ts) rfl with hlt | heq | hgt <;>
      [exact absurd hlt hi; exact Or.inr (Or.inr (Lpo.subterm_eq i heq.symm));
       exact Or.inr (Or.inr (Lpo.subterm_lt i hgt))]

/-- For any strict total precedence `prec`, `Lpo prec` is a simplification order on `L.Term V` and
is trichotomous on ground terms `L.Term Empty`. -/
theorem lexPathOrder_totalPrecedence_isSimplification
    [IsStrictTotalOrder (Σ n, L.Functions n) prec] :
    IsSimplificationOrder (Lpo (L := L) (V := V) prec) ∧
      Std.Trichotomous (Lpo (L := L) (V := Empty) prec) :=
  ⟨lexPathOrder_isSimplificationOrder, lexPathOrder_ground_trichotomous⟩

end LexicographicPathOrder

/-! ## Section 4: Knuth–Bendix Orders (KBO) -/

section KnuthBendixOrder

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type z}

/-- Number of occurrences of variable `x` in a first-order term `t`. -/
def varCount [DecidableEq V] (x : V) : L.Term V → ℕ
  | .var y => if x = y then 1 else 0 | .func _ ts => ∑ i, varCount x (ts i)

/-- Occurrence count of `x` in `.var y`. -/
@[simp] theorem varCount_var [DecidableEq V] (x y : V) :
    varCount (L := L) x (.var y) = if x = y then 1 else 0 := by rw [varCount]

/-- Occurrence count of `x` in `.var x` is `1`. -/
theorem varCount_var_self [DecidableEq V] (x : V) : varCount (L := L) x (.var x) = 1 := by simp

/-- Occurrence count of `x` in `.var y` for `x ≠ y` is `0`. -/
theorem varCount_var_of_ne [DecidableEq V] {x y : V} (h : x ≠ y) :
    varCount (L := L) x (.var y) = 0 := by simp [h]

/-- Occurrence count of `x` in a function application. -/
@[simp] theorem varCount_func [DecidableEq V] {n : ℕ} (x : V) (f : L.Functions n)
    (ts : Fin n → L.Term V) : varCount x (.func f ts) = ∑ i : Fin n, varCount x (ts i) := by
  rw [varCount]

private theorem varCount_le_iff_classical [h : DecidableEq V] {s t : L.Term V} :
    (∀ y, @varCount L V (Classical.decEq V) y s ≤ @varCount L V (Classical.decEq V) y t) ↔
      (∀ y, varCount y s ≤ varCount y t) := by
  have heq : Classical.decEq V = h := funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  subst heq; rfl

/-- A variable absent from `varFinset t` has occurrence count `0`. -/
theorem varCount_eq_zero_of_notMem_varFinset [DecidableEq V] {x : V} {t : L.Term V}
    (hx : x ∉ varFinset t) : varCount x t = 0 := by
  induction t with
  | var _ => simp only [varFinset_var, Finset.mem_singleton] at hx; exact varCount_var_of_ne hx
  | func _ _ ih =>
    rw [varFinset_func, Finset.mem_biUnion] at hx; push Not at hx
    simp only [varCount_func]; exact Finset.sum_eq_zero fun i _ ↦ ih i (hx i (Finset.mem_univ i))

private theorem sum_varCount_var_mul [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S)
    (g : V → ℕ) : (∑ x ∈ S, varCount (L := L) x (.var v) * g x) = g v := by
  rw [Finset.sum_eq_single v (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hv h)]; simp

/-- Variable occurrence count of a substituted term over any finite variable superset `S`. -/
theorem varCount_subst_eq_sum [DecidableEq V] [DecidableEq W] {S : Finset V} {t : L.Term V}
    (hS : varFinset t ⊆ S) (σ : V → L.Term W) (y : W) :
    varCount y (t.subst σ) = ∑ x ∈ S, varCount x t * varCount y (σ x) := by
  induction t with
  | var v =>
    have hv : v ∈ S := hS (by simp)
    simp only [Term.subst]; exact (sum_varCount_var_mul (L := L) hv fun x ↦ varCount y (σ x)).symm
  | func _ ts ih =>
    simp only [Term.subst, varCount_func]
    calc ∑ i, varCount y ((ts i).subst σ)
        = ∑ i, ∑ x ∈ S, varCount x (ts i) * varCount y (σ x) :=
          Finset.sum_congr rfl fun i _ ↦ ih i fun x hx ↦ hS (mem_varFinset_func_iff.mpr ⟨i, hx⟩)
      _ = ∑ x ∈ S, (∑ i, varCount x (ts i)) * varCount y (σ x) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm

/-- Monotonicity of variable occurrence counts under substitution. -/
theorem varCount_subst_mono [DecidableEq V] [DecidableEq W] {s t : L.Term V}
    (hvar : ∀ x, varCount x s ≤ varCount x t) (σ : V → L.Term W) (y : W) :
    varCount y (s.subst σ) ≤ varCount y (t.subst σ) := by
  rw [varCount_subst_eq_sum (S := varFinset s ∪ varFinset t) Finset.subset_union_left σ y,
    varCount_subst_eq_sum Finset.subset_union_right σ y]
  exact Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_right _ (hvar x)

/-- Weight of a first-order term under variable weight `w₀` and symbol weight function `w`. -/
def termWeight (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ) : L.Term V → ℕ
  | .var _ => w₀ | .func f ts => w ⟨_, f⟩ + ∑ i, termWeight w₀ w (ts i)

/-- Weight of a variable term is `w₀`. -/
@[simp] theorem termWeight_var (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ) (x : V) :
    termWeight w₀ w (.var x : L.Term V) = w₀ := by rw [termWeight]

/-- Weight of a function application term. -/
@[simp] theorem termWeight_func (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ) {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term V) :
    termWeight w₀ w (.func f ts) = w ⟨n, f⟩ + ∑ i, termWeight w₀ w (ts i) := by rw [termWeight]

/-- Weight identity for term substitution without subtraction. -/
theorem termWeight_subst_add [DecidableEq V] (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ)
    {S : Finset V} {t : L.Term V} (hS : varFinset t ⊆ S) (σ : V → L.Term W) :
    termWeight w₀ w (t.subst σ) + w₀ * ∑ x ∈ S, varCount x t =
      termWeight w₀ w t + ∑ x ∈ S, varCount x t * termWeight w₀ w (σ x) := by
  induction t with
  | var v =>
    have hv : v ∈ S := hS (by simp)
    have h1 : ∑ x ∈ S, varCount (L := L) x (.var v) = 1 := by
      simpa using sum_varCount_var_mul (L := L) hv fun _ ↦ 1
    have h2 := sum_varCount_var_mul (L := L) hv (fun x ↦ termWeight w₀ w (σ x))
    simp only [Term.subst, termWeight_var, h1, h2, mul_one]; exact Nat.add_comm _ _
  | func f ts ih =>
    simp only [Term.subst, termWeight_func, varCount_func]
    calc w ⟨_, f⟩ + (∑ i, termWeight w₀ w ((ts i).subst σ)) + w₀ * ∑ x ∈ S, ∑ i, varCount x (ts i)
        = w ⟨_, f⟩ + ∑ i, (termWeight w₀ w ((ts i).subst σ) + w₀ * ∑ x ∈ S, varCount x (ts i)) := by
          rw [Nat.add_assoc, Finset.sum_comm, Finset.mul_sum, Finset.sum_add_distrib]
      _ = w ⟨_, f⟩ + ∑ i, (termWeight w₀ w (ts i) +
            ∑ x ∈ S, varCount x (ts i) * termWeight w₀ w (σ x)) :=
          congrArg _ (Finset.sum_congr rfl fun i _ ↦
            ih i fun x hx ↦ hS (mem_varFinset_func_iff.mpr ⟨i, hx⟩))
      _ = w ⟨_, f⟩ + ∑ i, termWeight w₀ w (ts i) +
            ∑ x ∈ S, (∑ i, varCount x (ts i)) * termWeight w₀ w (σ x) := by
          rw [Finset.sum_add_distrib, ← Nat.add_assoc, Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm)

/-- Iterated application of a unary function symbol `f : L.Functions 1`. -/
@[expose] def iterateUnary (f : L.Functions 1) : ℕ → L.Term V → L.Term V
  | 0, t => t | k + 1, t => .func f fun _ ↦ iterateUnary f k t

/-- Zero-fold iteration of a unary symbol is the identity. -/
@[simp] theorem iterateUnary_zero (f : L.Functions 1) (t : L.Term V) :
    iterateUnary f 0 t = t := by rw [iterateUnary]

/-- Successor-fold iteration of a unary symbol. -/
@[simp] theorem iterateUnary_succ (f : L.Functions 1) (k : ℕ) (t : L.Term V) :
    iterateUnary f (k + 1) t = .func f (fun _ ↦ iterateUnary f k t) := by rw [iterateUnary]

/-- Substitution distributes through iterated unary applications. -/
@[simp] theorem iterateUnary_subst (f : L.Functions 1) (k : ℕ) (t : L.Term V)
    (σ : V → L.Term W) : (iterateUnary f k t).subst σ = iterateUnary f k (t.subst σ) := by
  induction k with | zero => rfl | succ k ih => simp [iterateUnary_succ, Term.subst, ih]

/-- Iterating a unary symbol preserves all variable occurrence counts. -/
@[simp] theorem iterateUnary_varCount [DecidableEq V] (f : L.Functions 1) (k : ℕ)
    (x : V) (t : L.Term V) : varCount x (iterateUnary f k t) = varCount x t := by
  induction k with | zero => rfl | succ k ih => simp [iterateUnary_succ, ih]

/-- Weight of an iterated unary application. -/
@[simp] theorem iterateUnary_termWeight (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ)
    (f : L.Functions 1) (k : ℕ) (t : L.Term V) :
    termWeight w₀ w (iterateUnary f k t) = k * w ⟨1, f⟩ + termWeight w₀ w t := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [iterateUnary_succ, termWeight_func, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ih, Nat.succ_mul]; omega

section KboCore

variable {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
variable {w₀ : ℕ} {w : (Σ n, L.Functions n) → ℕ}

/-- Admissibility of `(w₀, w)` with respect to `prec` (Baader–Nipkow Def. 5.4.1). -/
structure IsAdmissibleWeight (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
    (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ) : Prop where
  w₀_pos : 0 < w₀
  const_ge : ∀ c : L.Functions 0, w₀ ≤ w ⟨0, c⟩
  unary_zero_max : ∀ f : L.Functions 1, w ⟨1, f⟩ = 0 →
    ∀ (m : ℕ) (g : L.Functions m), (⟨m, g⟩ : Σ k, L.Functions k) ≠ ⟨1, f⟩ → prec ⟨m, g⟩ ⟨1, f⟩

/-- Characterization of `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_iff :
    IsAdmissibleWeight prec w₀ w ↔ 0 < w₀ ∧ (∀ c : L.Functions 0, w₀ ≤ w ⟨0, c⟩) ∧
      (∀ f : L.Functions 1, w ⟨1, f⟩ = 0 →
        ∀ (m : ℕ) (g : L.Functions m),
          (⟨m, g⟩ : Σ k, L.Functions k) ≠ ⟨1, f⟩ → prec ⟨m, g⟩ ⟨1, f⟩) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every term has weight at least `w₀` under an admissible weight function. -/
theorem IsAdmissibleWeight.w₀_le_termWeight
    (hAdm : IsAdmissibleWeight prec w₀ w) (t : L.Term V) : w₀ ≤ termWeight w₀ w t := by
  induction t with
  | var _ => exact le_rfl
  | @func n f ts ih =>
    rw [termWeight_func]; cases n with
    | zero => exact le_trans (hAdm.const_ge f) (Nat.le_add_right _ _)
    | succ _ =>
      exact le_trans (ih 0) (le_trans (Finset.single_le_sum (f := fun i ↦ termWeight w₀ w (ts i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)) (Nat.le_add_left _ _))

/-- Every term has strictly positive weight under an admissible weight function. -/
theorem IsAdmissibleWeight.termWeight_pos
    (hAdm : IsAdmissibleWeight prec w₀ w) (t : L.Term V) : 0 < termWeight w₀ w t :=
  lt_of_lt_of_le hAdm.w₀_pos (hAdm.w₀_le_termWeight t)

/-- Uniqueness of weight-0 unary symbols under a strict partial order precedence. -/
theorem IsAdmissibleWeight.unary_zero_unique [Std.Irrefl prec] [IsTrans (Σ n, L.Functions n) prec]
    (hAdm : IsAdmissibleWeight prec w₀ w) {f g : L.Functions 1}
    (hf : w ⟨1, f⟩ = 0) (hg : w ⟨1, g⟩ = 0) : f = g := by
  by_contra hne
  have hneq : (⟨1, f⟩ : Σ n, L.Functions n) ≠ ⟨1, g⟩ := fun h ↦ by
    rcases Sigma.mk.inj_iff.mp h with ⟨_, hfg⟩; rw [heq_eq_eq] at hfg; exact hne hfg
  exact Std.Irrefl.irrefl (⟨1, f⟩ : Σ n, L.Functions n)
    (IsTrans.trans _ _ _ (hAdm.unary_zero_max g hg 1 f hneq)
      (hAdm.unary_zero_max f hf 1 g hneq.symm))

/-- Exact substitution weight formula under an admissible weight function. -/
theorem IsAdmissibleWeight.termWeight_subst_eq [DecidableEq V]
    (hAdm : IsAdmissibleWeight prec w₀ w) {S : Finset V} {t : L.Term V}
    (hS : varFinset t ⊆ S) (σ : V → L.Term W) :
    termWeight w₀ w (t.subst σ) =
      termWeight w₀ w t + ∑ x ∈ S, varCount x t * (termWeight w₀ w (σ x) - w₀) := by
  have hadd := termWeight_subst_add w₀ w hS σ
  have hsplit : ∑ x ∈ S, varCount x t * termWeight w₀ w (σ x) =
      w₀ * (∑ x ∈ S, varCount x t) + ∑ x ∈ S, varCount x t * (termWeight w₀ w (σ x) - w₀) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Nat.mul_comm w₀, ← Nat.mul_add, Nat.add_sub_of_le (hAdm.w₀_le_termWeight (σ x))]
  rw [hsplit] at hadd; omega

private def kboAux
    (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
    (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ) : L.Term V → L.Term V → Prop
  | .var _, .var _ => False
  | .var x, .func f ts =>
    (∀ y, @varCount L V (Classical.decEq V) y (.var x) ≤
      @varCount L V (Classical.decEq V) y (.func f ts)) ∧
    (termWeight w₀ w (.var x) < termWeight w₀ w (.func f ts) ∨
      (termWeight w₀ w (.var x) = termWeight w₀ w (.func f ts) ∧
        ∃ (g : L.Functions 1) (k : ℕ), 1 ≤ k ∧ .func f ts = iterateUnary g k (.var x)))
  | .func _ _, .var _ => False
  | .func (l := m) g ss, .func (l := n) f ts =>
    (∀ y, @varCount L V (Classical.decEq V) y (.func g ss) ≤
      @varCount L V (Classical.decEq V) y (.func f ts)) ∧
    (termWeight w₀ w (.func g ss) < termWeight w₀ w (.func f ts) ∨
      (termWeight w₀ w (.func g ss) = termWeight w₀ w (.func f ts) ∧
        (prec ⟨m, g⟩ ⟨n, f⟩ ∨
          ∃ h : m = n, HEq g f ∧
            ∃ i : Fin m, (∀ j : Fin m, j < i → ss j = (h ▸ ts) j) ∧
              kboAux prec w₀ w (ss i) ((h ▸ ts) i))))
termination_by s _ => termSize s
decreasing_by exact termSize_lt_func g ss i

/-- Knuth–Bendix Order `Kbo prec w₀ w s t` (`s <_{KBO} t`, Baader–Nipkow Def. 5.4.2). -/
def Kbo (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
    (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ) : L.Term V → L.Term V → Prop :=
  kboAux prec w₀ w

/-- No term is KBO-smaller than a variable. -/
@[simp] theorem not_kbo_var (s : L.Term V) (x : V) : ¬ Kbo prec w₀ w s (.var x) := by
  cases s <;> (rw [Kbo, kboAux]; exact id)

/-- Characterization of `Kbo` from a variable to a function application. -/
theorem kbo_var_func_iff [DecidableEq V] {x : V} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term V} :
    Kbo prec w₀ w (.var x) (.func f ts) ↔
      (∀ y, varCount (L := L) y (.var x) ≤ varCount y (.func f ts)) ∧
      (termWeight w₀ w (.var x) < termWeight w₀ w (.func f ts) ∨
        (termWeight w₀ w (.var x) = termWeight w₀ w (.func f ts) ∧
          ∃ (g : L.Functions 1) (k : ℕ), 1 ≤ k ∧ .func f ts = iterateUnary g k (.var x))) := by
  rw [Kbo, kboAux, varCount_le_iff_classical]

/-- Characterization of `Kbo` between two function applications with the same head symbol. -/
theorem kbo_func_func_same_iff [DecidableEq V] {n : ℕ} {f : L.Functions n}
    {ss ts : Fin n → L.Term V} :
    Kbo prec w₀ w (.func f ss) (.func f ts) ↔
      (∀ y, varCount (L := L) y (.func f ss) ≤ varCount y (.func f ts)) ∧
      (termWeight w₀ w (.func f ss) < termWeight w₀ w (.func f ts) ∨
        (termWeight w₀ w (.func f ss) = termWeight w₀ w (.func f ts) ∧
          (prec ⟨n, f⟩ ⟨n, f⟩ ∨ Relation.TupleLex (Kbo prec w₀ w) ss ts))) := by
  rw [Kbo, kboAux, varCount_le_iff_classical]; constructor
  · rintro ⟨h1, h2 | ⟨h3, h4 | ⟨_, _, h5⟩⟩⟩ <;>
      [exact ⟨h1, Or.inl h2⟩; exact ⟨h1, Or.inr ⟨h3, Or.inl h4⟩⟩;
       exact ⟨h1, Or.inr ⟨h3, Or.inr (Relation.tupleLex_iff.mpr h5)⟩⟩]
  · rintro ⟨h1, h2 | ⟨h3, h4 | h5⟩⟩ <;>
      [exact ⟨h1, Or.inl h2⟩; exact ⟨h1, Or.inr ⟨h3, Or.inl h4⟩⟩;
       exact ⟨h1, Or.inr ⟨h3, Or.inr ⟨rfl, HEq.rfl, Relation.tupleLex_iff.mp h5⟩⟩⟩]

/-- Characterization of `Kbo` between two function applications with distinct head symbols. -/
theorem kbo_func_func_ne_iff [DecidableEq V] {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
    (hne : (⟨m, g⟩ : Σ k, L.Functions k) ≠ ⟨n, f⟩)
    {ss : Fin m → L.Term V} {ts : Fin n → L.Term V} :
    Kbo prec w₀ w (.func g ss) (.func f ts) ↔
      (∀ y, varCount (L := L) y (.func g ss) ≤ varCount y (.func f ts)) ∧
      (termWeight w₀ w (.func g ss) < termWeight w₀ w (.func f ts) ∨
        (termWeight w₀ w (.func g ss) = termWeight w₀ w (.func f ts) ∧ prec ⟨m, g⟩ ⟨n, f⟩)) := by
  rw [Kbo, kboAux, varCount_le_iff_classical]; constructor
  · rintro ⟨h1, h2 | ⟨h3, h4 | ⟨rfl, hgf, _⟩⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr ⟨h3, h4⟩⟩
    · rw [heq_eq_eq] at hgf; subst hgf; exact absurd rfl hne
  · rintro ⟨h1, h2 | ⟨h3, h4⟩⟩ <;> [exact ⟨h1, Or.inl h2⟩; exact ⟨h1, Or.inr ⟨h3, Or.inl h4⟩⟩]

private theorem kbo_of_termWeight_lt [DecidableEq V] {s : L.Term V} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term V} (hvar : ∀ y, varCount y s ≤ varCount y (.func f ts))
    (hwt : termWeight w₀ w s < termWeight w₀ w (.func f ts)) : Kbo prec w₀ w s (.func f ts) := by
  cases s with
  | var _ => exact kbo_var_func_iff.mpr ⟨hvar, Or.inl hwt⟩
  | func _ _ => rw [Kbo, kboAux, varCount_le_iff_classical]; exact ⟨hvar, Or.inl hwt⟩

/-- Any KBO-comparison satisfies variable-count domination. -/
theorem kbo_varCount_le [DecidableEq V] {s t : L.Term V}
    (h : Kbo prec w₀ w s t) (x : V) : varCount x s ≤ varCount x t := by
  cases t with
  | var y => exact absurd h (not_kbo_var s y)
  | func _ _ => cases s <;> (rw [Kbo, kboAux, varCount_le_iff_classical] at h; exact h.1 x)

/-- Any KBO-comparison satisfies non-strict weight monotonicity. -/
theorem kbo_termWeight_le {s t : L.Term V} (h : Kbo prec w₀ w s t) :
    termWeight w₀ w s ≤ termWeight w₀ w t := by
  cases t with
  | var y => exact absurd h (not_kbo_var s y)
  | func _ _ => cases s <;> (rw [Kbo, kboAux] at h; exact h.2.elim le_of_lt fun hw ↦ le_of_eq hw.1)

/-- Irreflexivity of `Kbo prec w₀ w` for every irreflexive precedence. -/
theorem kbo_irrefl [Std.Irrefl prec] (t : L.Term V) : ¬ Kbo prec w₀ w t t := by
  classical
  induction t with | var x => exact not_kbo_var (.var x) x | func _ _ ih =>
  intro h; rcases (kbo_func_func_same_iff.mp h).2 with hlt | ⟨_, hprec | hlex⟩
  · exact Nat.lt_irrefl _ hlt
  · exact Std.Irrefl.irrefl _ hprec
  · rcases Relation.tupleLex_iff.mp hlex with ⟨i, _, hi⟩; exact ih i hi

private theorem termWeight_subterm_lt_of_ne_one (hAdm : IsAdmissibleWeight prec w₀ w)
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) (hn : n ≠ 1) :
    termWeight w₀ w (ts i) < termWeight w₀ w (.func f ts) := by
  have hn2 : 2 ≤ n := by have := i.pos; omega
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, i.pos⟩
  have hji : j ≠ i := fun heq ↦ by
    have hval := congrArg Fin.val heq
    by_cases hi0 : i.val = 0 <;> simp [j, hi0] at hval; exact hi0 hval.symm
  have hpair : termWeight w₀ w (ts i) + termWeight w₀ w (ts j) ≤
      ∑ k : Fin n, termWeight w₀ w (ts k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact Nat.add_le_add_left (Finset.single_le_sum (f := fun k ↦ termWeight w₀ w (ts k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) _
  have := hAdm.termWeight_pos (ts j); rw [termWeight_func]; omega

private theorem eq_iterateUnary_of_termWeight_le_w₀ [DecidableEq V]
    [Std.Irrefl prec] [IsTrans (Σ n, L.Functions n) prec] (hAdm : IsAdmissibleWeight prec w₀ w)
    {x : V} {t : L.Term V} (hwt : termWeight w₀ w t ≤ w₀) (hvar : 1 ≤ varCount x t) :
    t = .var x ∨
      ∃ (g : L.Functions 1) (k : ℕ), 1 ≤ k ∧ w ⟨1, g⟩ = 0 ∧ t = iterateUnary g k (.var x) := by
  induction t with
  | var y =>
    by_cases hxy : x = y <;> [exact Or.inl (hxy ▸ rfl); rw [varCount_var_of_ne hxy] at hvar]
    omega
  | @func n f ts ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp at hvar
    · by_cases hn1 : n = 1
      · subst hn1; rw [termWeight_func] at hwt; have := hAdm.w₀_le_termWeight (ts 0)
        have hsum : ∑ i : Fin 1, termWeight w₀ w (ts i) = termWeight w₀ w (ts 0) := by simp
        rw [hsum] at hwt; have hwf : w ⟨1, f⟩ = 0 := by omega
        have hts : ts = fun _ : Fin 1 ↦ ts 0 := funext fun i ↦ congrArg ts (Subsingleton.elim i 0)
        rcases ih 0 (by omega) (by simpa [varCount_func] using hvar) with
          h0 | ⟨g, k, _, hwg, h0⟩
        · exact Or.inr ⟨f, 1, le_rfl, hwf, by rw [hts, h0]; rfl⟩
        · have hfg := hAdm.unary_zero_unique hwf hwg; subst hfg
          exact Or.inr ⟨f, k + 1, Nat.le_add_left 1 k, hwf, by rw [hts, h0]; rfl⟩
      · exfalso; have hi : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        have := hAdm.w₀_le_termWeight (ts hi)
        have := termWeight_subterm_lt_of_ne_one hAdm f ts hi hn1; omega

/-- Transitivity of `Kbo prec w₀ w` for any strict partial precedence and admissible weight. -/
theorem kbo_trans [Std.Irrefl prec] [IsTrans (Σ n, L.Functions n) prec]
    (hAdm : IsAdmissibleWeight prec w₀ w) {s t u : L.Term V}
    (hst : Kbo prec w₀ w s t) (htu : Kbo prec w₀ w t u) : Kbo prec w₀ w s u := by
  classical
  suffices h : ∀ N : ℕ, ∀ s t u : L.Term V, termSize s + termSize t + termSize u = N →
      Kbo prec w₀ w s t → Kbo prec w₀ w t u → Kbo prec w₀ w s u from h _ s t u rfl hst htu
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro s t u hN hst htu
  have hvar : ∀ y, varCount y s ≤ varCount y u :=
    fun y ↦ le_trans (kbo_varCount_le hst y) (kbo_varCount_le htu y)
  have hwt_st := kbo_termWeight_le hst; have hwt_tu := kbo_termWeight_le htu
  cases u with | var z => exact absurd htu (not_kbo_var t z) | @func p h us =>
  cases t with | var y => exact absurd hst (not_kbo_var s y) | @func n f ts =>
  rcases lt_or_eq_of_le (le_trans hwt_st hwt_tu) with hwt_lt | hwt_eq
  · exact kbo_of_termWeight_lt hvar hwt_lt
  · cases s with
    | var x =>
      have hwu : termWeight w₀ w (.func h us) ≤ w₀ := by
        simpa [termWeight_var] using le_of_eq hwt_eq.symm
      rcases eq_iterateUnary_of_termWeight_le_w₀ hAdm hwu (by simpa using hvar x) with
        heq | ⟨g, k, hk, _, heq⟩
      · cases heq
      · exact kbo_var_func_iff.mpr ⟨hvar, Or.inr ⟨hwt_eq, g, k, hk, heq⟩⟩
    | @func m g ss =>
      rw [Kbo, kboAux] at hst htu
      rcases hst.2 with hlt | ⟨_, hst_tie⟩; · exact absurd hlt (by omega)
      rcases htu.2 with hlt | ⟨_, htu_tie⟩; · exact absurd hlt (by omega)
      rw [Kbo, kboAux, varCount_le_iff_classical]; refine ⟨hvar, Or.inr ⟨hwt_eq, ?_⟩⟩
      rcases hst_tie with hp1 | ⟨rfl, hgf, i₁, hp₁, hi₁⟩ <;>
        rcases htu_tie with hp2 | ⟨rfl, hfh, i₂, hp₂, hi₂⟩
      · exact Or.inl (IsTrans.trans _ _ _ hp1 hp2)
      · rw [heq_eq_eq] at hfh; subst hfh; exact Or.inl hp1
      · rw [heq_eq_eq] at hgf; subst hgf; exact Or.inl hp2
      · rw [heq_eq_eq] at hgf hfh; subst hgf; subst hfh; refine Or.inr ⟨rfl, HEq.rfl, ?_⟩
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · exact ⟨i₁, fun j hj ↦ (hp₁ j hj).trans (hp₂ j (lt_trans hj hlt)),
            by rw [← hp₂ i₁ hlt]; exact hi₁⟩
        · have := termSize_lt_func g ss i₁; have := termSize_lt_func g ts i₁
          have := termSize_lt_func g us i₁
          exact ⟨i₁, fun j hj ↦ (hp₁ j hj).trans (hp₂ j hj),
            ih _ (by omega) (ss i₁) (ts i₁) (us i₁) rfl hi₁ hi₂⟩
        · exact ⟨i₂, fun j hj ↦ (hp₁ j (lt_trans hj hgt)).trans (hp₂ j hj),
            by rw [hp₁ i₂ hgt]; exact hi₂⟩

/-- Monotonicity of `Kbo` in a single argument of a function symbol. -/
theorem kbo_func_update {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
    {s t : L.Term V} (hst : Kbo prec w₀ w s t) :
    Kbo prec w₀ w (.func f (Function.update args i s)) (.func f (Function.update args i t)) := by
  classical
  refine kbo_func_func_same_iff.mpr ⟨fun y ↦ ?_, ?_⟩
  · simp only [varCount_func]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact kbo_varCount_le hst y
    · simp only [Function.update_of_ne hj, le_rfl]
  · have hsplit : ∀ u : L.Term V,
        ∑ j : Fin n, termWeight w₀ w (Function.update args i u j) =
          termWeight w₀ w u + ∑ j ∈ Finset.univ.erase i, termWeight w₀ w (args j) := fun u ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rcases lt_or_eq_of_le (kbo_termWeight_le hst) with hlt | heq
    · left; simp only [termWeight_func, hsplit]; omega
    · exact Or.inr ⟨by simp only [termWeight_func, hsplit, heq],
        Or.inr (Relation.tupleLex_single_coord i (by simpa using hst) fun j hj ↦ by simp [hj])⟩

/-- Closure of `Kbo prec w₀ w` under arbitrary one-hole contexts `TermContext.fill`. -/
theorem kbo_context (C : TermContext L V) {s t : L.Term V} (hst : Kbo prec w₀ w s t) :
    Kbo prec w₀ w (C.fill s) (C.fill t) := by
  induction C with
  | hole => simpa only [TermContext.fill_hole] using hst
  | func f i args _ ih => simp only [TermContext.fill_func]; exact kbo_func_update f i args ih

private theorem kbo_iterateUnary_of_pos (hAdm : IsAdmissibleWeight prec w₀ w)
    (f : L.Functions 1) {k : ℕ} (hk : 1 ≤ k) (t : L.Term V) :
    Kbo prec w₀ w t (iterateUnary f k t) := by
  classical
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  induction t with
  | var x =>
    rw [hk', iterateUnary_succ]; refine kbo_var_func_iff.mpr ⟨fun y ↦ ?_, ?_⟩
    · simp only [varCount_func, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        iterateUnary_varCount, le_rfl]
    · by_cases hw : w ⟨1, f⟩ = 0
      · exact Or.inr ⟨by simp [hw, iterateUnary_termWeight], f, (k - 1) + 1, Nat.succ_pos _, rfl⟩
      · left; have := Nat.mul_pos hk (Nat.pos_of_ne_zero hw)
        have hsum : termWeight w₀ w (.func f fun _ ↦ iterateUnary f (k - 1) (.var x)) =
            k * w ⟨1, f⟩ + termWeight w₀ w (.var x : L.Term V) := by
          rw [← iterateUnary_succ, ← hk', iterateUnary_termWeight]
        rw [hsum]; omega
  | @func m g ss ih =>
    have hvar : ∀ y, varCount y (.func g ss) ≤ varCount y (iterateUnary f k (.func g ss)) :=
      fun y ↦ by rw [iterateUnary_varCount]
    by_cases hw : w ⟨1, f⟩ = 0
    · by_cases hgf : (⟨m, g⟩ : Σ n, L.Functions n) = ⟨1, f⟩
      · rcases Sigma.mk.inj_iff.mp hgf with ⟨rfl, hgf'⟩; rw [heq_eq_eq] at hgf'; subst hgf'
        have hss : ss = fun _ : Fin 1 ↦ ss 0 := funext fun i ↦ congrArg ss (Subsingleton.elim i 0)
        have hiter : ∀ r : ℕ, 1 ≤ r →
            iterateUnary g r (.func g ss) = .func g (fun _ ↦ iterateUnary g r (ss 0)) := by
          intro r hr; induction r with | zero => omega | succ r ihr => cases r with
          | zero =>
            rw [iterateUnary_succ, iterateUnary_zero, iterateUnary_succ, iterateUnary_zero, ← hss]
          | succ r => rw [iterateUnary_succ, ihr (Nat.succ_pos r)]; rfl
        rw [hiter k hk]; refine kbo_func_func_same_iff.mpr
          ⟨fun y ↦ by rw [← hiter k hk]; exact hvar y, Or.inr ⟨?_, Or.inr ?_⟩⟩
        · rw [← hiter k hk, iterateUnary_termWeight, hw, Nat.mul_zero, Nat.zero_add]
        · exact Relation.tupleLex_single_coord 0 (ih 0) fun j hj ↦ absurd (Subsingleton.elim j 0) hj
      · rw [hk', iterateUnary_succ]; refine (kbo_func_func_ne_iff hgf).mpr
          ⟨fun y ↦ by rw [← iterateUnary_succ, ← hk']; exact hvar y,
           Or.inr ⟨by rw [← iterateUnary_succ, ← hk', iterateUnary_termWeight, hw, Nat.mul_zero,
             Nat.zero_add], hAdm.unary_zero_max f hw m g hgf⟩⟩
    · rw [hk', iterateUnary_succ]; have := Nat.mul_pos hk (Nat.pos_of_ne_zero hw)
      have hwt_lt : termWeight w₀ w (.func g ss) <
          termWeight w₀ w (.func f fun _ ↦ iterateUnary f (k - 1) (.func g ss)) := by
        rw [← iterateUnary_succ, ← hk', iterateUnary_termWeight]; omega
      exact kbo_of_termWeight_lt (fun y ↦ by rw [← iterateUnary_succ, ← hk']; exact hvar y) hwt_lt

/-- Immediate subterm property of `Kbo` under an admissible weight function. -/
theorem kbo_subterm (hAdm : IsAdmissibleWeight prec w₀ w)
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) :
    Kbo prec w₀ w (ts i) (.func f ts) := by
  classical
  have hvar : ∀ y, varCount y (ts i) ≤ varCount y (.func f ts) := fun y ↦ by
    rw [varCount_func]; exact Finset.single_le_sum (f := fun j ↦ varCount y (ts j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hle : termWeight w₀ w (ts i) ≤ termWeight w₀ w (.func f ts) := by
    rw [termWeight_func]; exact le_trans (Finset.single_le_sum (f := fun j ↦ termWeight w₀ w (ts j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _)
  rcases lt_or_eq_of_le hle with hwt_lt | hwt_eq
  · exact kbo_of_termWeight_lt hvar hwt_lt
  · have hn1 : n = 1 := by_contra fun hne ↦
      Nat.lt_irrefl _ (lt_of_lt_of_le (termWeight_subterm_lt_of_ne_one hAdm f ts i hne)
        (le_of_eq hwt_eq.symm))
    subst hn1; rw [Subsingleton.elim i 0]
    have hts : ts = fun _ : Fin 1 ↦ ts 0 := funext fun j ↦ congrArg ts (Subsingleton.elim j 0)
    have hfn : Term.func f ts = iterateUnary f 1 (ts 0) := by
      rw [iterateUnary_succ, iterateUnary_zero, ← hts]
    rw [hfn]; exact kbo_iterateUnary_of_pos hAdm f le_rfl (ts 0)

private theorem subst_termWeight_lt_and_le (hAdm : IsAdmissibleWeight prec w₀ w)
    {s t : L.Term V} (hkt : Kbo prec w₀ w s t) (σ : V → L.Term W) :
    (termWeight w₀ w s < termWeight w₀ w t →
      termWeight w₀ w (s.subst σ) < termWeight w₀ w (t.subst σ)) ∧
    (termWeight w₀ w s = termWeight w₀ w t →
      termWeight w₀ w (s.subst σ) ≤ termWeight w₀ w (t.subst σ)) := by
  classical
  let S : Finset V := varFinset s ∪ varFinset t
  have := hAdm.termWeight_subst_eq (S := S) Finset.subset_union_left σ
  have := hAdm.termWeight_subst_eq (S := S) Finset.subset_union_right σ
  have : ∑ z ∈ S, varCount z s * (termWeight w₀ w (σ z) - w₀) ≤
      ∑ z ∈ S, varCount z t * (termWeight w₀ w (σ z) - w₀) :=
    Finset.sum_le_sum fun z _ ↦ Nat.mul_le_mul_right _ (kbo_varCount_le hkt z)
  exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- Substitution stability of `Kbo` under an admissible weight function. -/
theorem kbo_subst (hAdm : IsAdmissibleWeight prec w₀ w) (σ : V → L.Term W)
    {s t : L.Term V} (hst : Kbo prec w₀ w s t) : Kbo prec w₀ w (s.subst σ) (t.subst σ) := by
  classical
  induction s generalizing t with
  | var x =>
    cases t with | var y => exact absurd hst (not_kbo_var (.var x) y) | func f ts =>
    rcases (kbo_var_func_iff.mp hst).2 with hwt_lt | ⟨_, g, k, hk, hiter⟩
    · exact kbo_of_termWeight_lt (varCount_subst_mono (kbo_varCount_le hst) σ)
        ((subst_termWeight_lt_and_le hAdm hst σ).1 hwt_lt)
    · rw [hiter, iterateUnary_subst]; exact kbo_iterateUnary_of_pos hAdm g hk (σ x)
  | @func m g ss ih =>
    cases t with | var y => exact absurd hst (not_kbo_var (.func g ss) y) | @func n f ts =>
    have hvar_sub := varCount_subst_mono (kbo_varCount_le hst) σ
    rcases subst_termWeight_lt_and_le hAdm hst σ with ⟨hwt_lt_fn, hwt_le_fn⟩
    rw [Kbo, kboAux] at hst; rcases hst.2 with hwt_lt | ⟨hwt_eq, htie⟩
    · exact kbo_of_termWeight_lt hvar_sub (hwt_lt_fn hwt_lt)
    · rcases lt_or_eq_of_le (hwt_le_fn hwt_eq) with hsub_lt | hsub_eq
      · exact kbo_of_termWeight_lt hvar_sub hsub_lt
      · simp only [Term.subst] at hvar_sub hsub_eq ⊢
        rw [Kbo, kboAux, varCount_le_iff_classical]; refine ⟨hvar_sub, Or.inr ⟨hsub_eq, ?_⟩⟩
        rcases htie with hprec | ⟨rfl, hgf, i, hp, hi⟩
        · exact Or.inl hprec
        · rw [heq_eq_eq] at hgf; subst hgf
          exact Or.inr ⟨rfl, HEq.rfl, i,
            fun j hj ↦ congrArg (fun u ↦ u.subst σ) (hp j hj), ih i hi⟩

/-- Under a strict partial order precedence and admissible weight, `Kbo prec w₀ w` is a
simplification order on `L.Term V`. -/
theorem kbo_isSimplificationOrder [Std.Irrefl prec] [IsTrans (Σ n, L.Functions n) prec]
    (hAdm : IsAdmissibleWeight prec w₀ w) :
    IsSimplificationOrder (Kbo (L := L) (V := V) prec w₀ w) where
  isStrictOrder := { irrefl := kbo_irrefl, trans := fun _ _ _ ↦ kbo_trans hAdm }
  context_mono f i args _ _ hst := kbo_func_update f i args hst
  subst_mono σ _ _ hst := kbo_subst hAdm σ hst
  subterm f ts i := kbo_subterm hAdm f ts i

private theorem var_mem_wfPart_kbo (x : V) :
    Term.var (L := L) x ∈ Relation.wellFoundedPart (Kbo prec w₀ w) :=
  Acc.intro _ fun s hs ↦ absurd hs (not_kbo_var s x)

private theorem acc_kbo_func_of_children_acc
    (hAdm : IsAdmissibleWeight prec w₀ w) (W : ℕ)
    (hacc_lt : ∀ s : L.Term V, termWeight w₀ w s < W →
      s ∈ Relation.wellFoundedPart (Kbo prec w₀ w))
    {n : ℕ} (f : L.Functions n)
    (hacc_prec : ∀ (m : ℕ) (g : L.Functions m) (ss : Fin m → L.Term V),
      prec ⟨m, g⟩ ⟨n, f⟩ → termWeight w₀ w (.func g ss) = W →
      Term.func g ss ∈ Relation.wellFoundedPart (Kbo prec w₀ w))
    (ts : Fin n → L.Term V) (hwt : termWeight w₀ w (.func f ts) = W)
    (hts : ∀ i : Fin n, ts i ∈ Relation.wellFoundedPart (Kbo prec w₀ w)) :
    Term.func f ts ∈ Relation.wellFoundedPart (Kbo prec w₀ w) := by
  refine Relation.tupleLex_induction_on_wellFoundedPart (r := Kbo prec w₀ w)
    (P := fun us ↦ termWeight w₀ w (.func f us) = W →
      Term.func f us ∈ Relation.wellFoundedPart (Kbo prec w₀ w))
    (fun us hus ihus hus_wt ↦ Acc.intro _ fun s hs ↦ by
      rcases lt_or_eq_of_le (kbo_termWeight_le hs) with hlt | heq
      · exact hacc_lt s (hus_wt ▸ hlt)
      · cases s with | var x => exact var_mem_wfPart_kbo x | @func m g ss =>
        rw [Kbo, kboAux] at hs
        rcases hs.2 with hlt | ⟨_, hprec | ⟨rfl, hgf, i₀, hp, hi₀⟩⟩
        · exact absurd hlt (by rw [heq]; exact Nat.lt_irrefl _)
        · exact hacc_prec m g ss hprec (heq.trans hus_wt)
        · rw [heq_eq_eq] at hgf; subst hgf
          have hss_wf : ∀ i : Fin m, ss i ∈ Relation.wellFoundedPart (Kbo prec w₀ w) := fun j ↦ by
            rcases lt_trichotomy j i₀ with hj_lt | rfl | hj_gt
            · rw [hp j hj_lt]; exact hus j
            · exact (hus j).inv hi₀
            · refine hacc_lt (ss j) ?_
              have hne : m ≠ 1 := fun hm1 ↦ by
                subst hm1; exact absurd (Subsingleton.elim j i₀) (ne_of_gt hj_gt)
              have hsub := termWeight_subterm_lt_of_ne_one hAdm g ss j hne
              rw [heq, hus_wt] at hsub; exact hsub
          exact ihus ss hss_wf (Relation.tupleLex_iff.mpr ⟨i₀, hp, hi₀⟩) (heq.trans hus_wt))
    ts hts hwt

/-- **Well-foundedness of KBO (from well-founded precedence)**: for any well-founded
precedence `prec` and admissible weight `(w₀, w)`, `Kbo prec w₀ w` is well-founded on `L.Term V`.
-/
theorem kbo_wellFounded (hwf : WellFounded prec)
    (hAdm : IsAdmissibleWeight prec w₀ w) :
    WellFounded (Kbo (L := L) (V := V) prec w₀ w) := by
  have hmain : ∀ W : ℕ, ∀ F : Σ n, L.Functions n, ∀ ts : Fin F.1 → L.Term V,
      termWeight w₀ w (.func F.2 ts) = W →
      Term.func F.2 ts ∈ Relation.wellFoundedPart (Kbo prec w₀ w) := by
    intro W; induction W using Nat.strong_induction_on with | ind W ihW =>
    intro F; refine hwf.induction (C := fun F ↦ ∀ ts : Fin F.1 → L.Term V,
      termWeight w₀ w (.func F.2 ts) = W →
      Term.func F.2 ts ∈ Relation.wellFoundedPart (Kbo prec w₀ w)) F fun ⟨n, f⟩ ihF ts hwt ↦ ?_
    dsimp only at hwt ⊢
    have hacc_lt : ∀ s : L.Term V, termWeight w₀ w s < W →
        s ∈ Relation.wellFoundedPart (Kbo prec w₀ w) := fun s hs ↦ by
      cases s with
      | var x => exact var_mem_wfPart_kbo x
      | @func m g ss => exact ihW _ hs ⟨m, g⟩ ss rfl
    have hacc_prec : ∀ (m : ℕ) (g : L.Functions m) (ss : Fin m → L.Term V),
        prec ⟨m, g⟩ ⟨n, f⟩ → termWeight w₀ w (.func g ss) = W →
        Term.func g ss ∈ Relation.wellFoundedPart (Kbo prec w₀ w) :=
      fun m g ss hprec hwt' ↦ ihF ⟨m, g⟩ hprec ss hwt'
    by_cases hcase : n = 1 ∧ w ⟨n, f⟩ = 0
    · rcases hcase with ⟨rfl, hwf0⟩
      suffices hsz : ∀ K : ℕ, ∀ us : Fin 1 → L.Term V, termSize (.func f us) ≤ K →
          termWeight w₀ w (.func f us) = W →
            Term.func f us ∈ Relation.wellFoundedPart (Kbo prec w₀ w)
          from hsz (termSize (.func f ts)) ts le_rfl hwt
      intro K; induction K with
      | zero => intro us h _; exact absurd (termSize_pos (.func f us)) (by omega)
      | succ K ihK =>
        intro us hus_sz hus_wt
        refine acc_kbo_func_of_children_acc hAdm W hacc_lt f hacc_prec us hus_wt fun i ↦ ?_
        rw [Subsingleton.elim i 0]
        have hwt0 : termWeight w₀ w (us 0) = W := by
          rw [termWeight_func, hwf0, Nat.zero_add] at hus_wt; simpa using hus_wt
        have hsz0 : termSize (us 0) ≤ K := by have := termSize_lt_func f us 0; omega
        cases hs0 : us 0 with
        | var x => exact var_mem_wfPart_kbo x
        | @func m₀ g₀ ss₀ =>
          by_cases h0 : (⟨m₀, g₀⟩ : Σ k, L.Functions k) = ⟨1, f⟩
          · rcases Sigma.mk.inj_iff.mp h0 with ⟨rfl, hg⟩; rw [heq_eq_eq] at hg; subst hg
            exact ihK ss₀ (hs0 ▸ hsz0) (hs0 ▸ hwt0)
          · exact ihF ⟨m₀, g₀⟩ (hAdm.unary_zero_max f hwf0 m₀ g₀ h0) ss₀ (hs0 ▸ hwt0)
    · refine acc_kbo_func_of_children_acc hAdm W hacc_lt f hacc_prec ts hwt
        fun i ↦ hacc_lt (ts i) ?_
      by_cases hn : n = 1
      · subst hn; have hwf0 : 0 < w ⟨1, f⟩ := Nat.pos_of_ne_zero fun hz ↦ hcase ⟨rfl, hz⟩
        have hle := Finset.single_le_sum (f := fun j ↦ termWeight w₀ w (ts j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [← hwt, termWeight_func]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hwf0) (Nat.add_le_add_left hle _)
      · rw [← hwt]; exact termWeight_subterm_lt_of_ne_one hAdm f ts i hn
  refine WellFounded.intro fun t ↦ ?_
  cases t with | var x => exact var_mem_wfPart_kbo x | @func n f ts => exact hmain _ ⟨n, f⟩ ts rfl

/-- **Well-foundedness of KBO (from finite signature via Dershowitz's theorem)**: over a finite
signature, `Kbo prec w₀ w` is well-founded for any strict partial precedence and admissible weight.
-/
theorem kbo_wellFounded_of_finite [Finite (Σ n, L.Functions n)]
    [Std.Irrefl prec] [IsTrans (Σ n, L.Functions n) prec]
    (hAdm : IsAdmissibleWeight prec w₀ w) : WellFounded (Kbo (L := L) (V := V) prec w₀ w) :=
  simplificationOrder_finiteSig_isWellFounded (kbo_isSimplificationOrder hAdm)

/-- Any TRS oriented by an admissible KBO with well-founded precedence terminates. -/
theorem isStrongNormalizing_termRewriteStep_of_kbo
    (hwf : WellFounded prec) (hAdm : IsAdmissibleWeight prec w₀ w)
    {R : L.Term V → L.Term V → Prop} (horient : ∀ l r, R l r → Kbo prec w₀ w r l) :
    IsStrongNormalizing (TermRewriteStep R) := by
  rw [isStrongNormalizing_iff]
  refine Subrelation.wf (r := Kbo prec w₀ w) (fun hstep ↦ ?_) (kbo_wellFounded hwf hAdm)
  induction hstep with
  | root σ hR => exact kbo_subst hAdm σ (horient _ _ hR)
  | func f i args _ ih =>
    simpa only [Function.update_eq_self] using kbo_func_update f i args ih

/-- On ground terms `L.Term Empty`, `Kbo prec w₀ w` is trichotomous for any strict total
precedence `prec`. -/
theorem kbo_ground_trichotomous [IsStrictTotalOrder (Σ n, L.Functions n) prec] :
    Std.Trichotomous (Kbo (L := L) (V := Empty) prec w₀ w) := by
  suffices h : ∀ s t : L.Term Empty, Kbo prec w₀ w s t ∨ s = t ∨ Kbo prec w₀ w t s from
    ⟨fun s t h1 h2 ↦ (h s t).elim (fun a ↦ absurd a h1) (fun b ↦ b.elim id fun c ↦ absurd c h2)⟩
  intro s; induction s with | var x => exact Empty.elim x | @func m g ss ih =>
  intro t; cases t with | var y => exact Empty.elim y | @func n f ts =>
  have hst : ∀ x : Empty, varCount x (.func g ss) ≤ varCount x (.func f ts) := fun x ↦ x.elim
  have hts : ∀ x : Empty, varCount x (.func f ts) ≤ varCount x (.func g ss) := fun x ↦ x.elim
  rcases lt_trichotomy (termWeight w₀ w (.func g ss)) (termWeight w₀ w (.func f ts)) with
    hwt_lt | hwt_eq | hwt_gt
  · exact Or.inl (kbo_of_termWeight_lt hst hwt_lt)
  · rcases trichotomous (r := prec) ⟨m, g⟩ ⟨n, f⟩ with hp | heq | hp'
    · exact Or.inl (by
        rw [Kbo, kboAux, varCount_le_iff_classical]; exact ⟨hst, Or.inr ⟨hwt_eq, Or.inl hp⟩⟩)
    · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hgf⟩; rw [heq_eq_eq] at hgf; subst hgf
      rcases exists_first_ne ss ts with hall | ⟨i, hpref, hne⟩
      · exact Or.inr (Or.inl (congrArg (Term.func g) (funext hall)))
      · rcases ih i (ts i) with h1 | heq_i | h2
        · exact Or.inl (kbo_func_func_same_iff.mpr ⟨hst, Or.inr ⟨hwt_eq,
            Or.inr (Relation.tupleLex_iff.mpr ⟨i, hpref, h1⟩)⟩⟩)
        · exact absurd heq_i hne
        · exact Or.inr (Or.inr (kbo_func_func_same_iff.mpr ⟨hts, Or.inr ⟨hwt_eq.symm,
            Or.inr (Relation.tupleLex_iff.mpr ⟨i, fun j hj ↦ (hpref j hj).symm, h2⟩)⟩⟩))
    · exact Or.inr (Or.inr (by
        rw [Kbo, kboAux, varCount_le_iff_classical]; exact ⟨hts, Or.inr ⟨hwt_eq.symm, Or.inl hp'⟩⟩))
  · exact Or.inr (Or.inr (kbo_of_termWeight_lt hts hwt_gt))

/-- **Main KBO Theorem**: for any strict total precedence `prec` and admissible weight `(w₀, w)`,
`Kbo prec w₀ w` is a simplification order on `L.Term V` and is trichotomous on `L.Term Empty`. -/
theorem knuthBendixOrder_admissibleWeight_groundTotal [IsStrictTotalOrder (Σ n, L.Functions n) prec]
    (hAdm : IsAdmissibleWeight prec w₀ w) :
    IsSimplificationOrder (Kbo (L := L) (V := V) prec w₀ w) ∧
      Std.Trichotomous (Kbo (L := L) (V := Empty) prec w₀ w) :=
  ⟨kbo_isSimplificationOrder hAdm, kbo_ground_trichotomous⟩

end KboCore

end KnuthBendixOrder

/-! ## Section 5: Ackermann Termination and KBO Witnesses -/

section AckermannAndWitnesses

/-- Function symbols for Ackermann's function: constant `0`, unary `S`, and binary `A`. -/
inductive AckermannFn : ℕ → Type
  | zero : AckermannFn 0
  | succ : AckermannFn 1
  | ack : AckermannFn 2

/-- First-order language for the Ackermann term rewriting system. -/
abbrev ackermannLang : FirstOrder.Language.{0, 0} where
  Functions := AckermannFn
  Relations _ := Empty

private def ackermannRank : (Σ n, AckermannFn n) → ℕ
  | ⟨0, .zero⟩ => 0 | ⟨1, .succ⟩ => 1 | ⟨2, .ack⟩ => 2

private theorem ackermannRank_injective : Function.Injective ackermannRank := by
  rintro ⟨_, f⟩ ⟨_, g⟩ h; cases f <;> cases g <;> simp [ackermannRank] at h ⊢

/-- Total precedence `zero < succ < ack` on the Ackermann signature. -/
def ackermannPrec (p q : Σ n, ackermannLang.Functions n) : Prop :=
  ackermannRank p < ackermannRank q

/-- Exact characterization of `ackermannPrec` (`zero < succ < ack`). -/
theorem ackermannPrec_iff (p q : Σ n, ackermannLang.Functions n) :
    ackermannPrec p q ↔
      (p = ⟨0, .zero⟩ ∧ (q = ⟨1, .succ⟩ ∨ q = ⟨2, .ack⟩)) ∨
      (p = ⟨1, .succ⟩ ∧ q = ⟨2, .ack⟩) := by
  rcases p with ⟨_, fp⟩; rcases q with ⟨_, fq⟩
  cases fp <;> cases fq <;> simp [ackermannPrec, ackermannRank]

/-- `ackermannPrec` is well-founded. -/
theorem wellFounded_ackermannPrec : WellFounded ackermannPrec :=
  InvImage.wf ackermannRank wellFounded_lt

/-- `ackermannPrec` is a strict total order on `Σ n, ackermannLang.Functions n`. -/
theorem ackermannPrec_isStrictTotalOrder :
    IsStrictTotalOrder (Σ n, ackermannLang.Functions n) ackermannPrec where
  irrefl _ h := Nat.lt_irrefl _ h
  trans _ _ _ h1 h2 := Nat.lt_trans h1 h2
  trichotomous p q h1 h2 := by
    rcases lt_trichotomy (ackermannRank p) (ackermannRank q) with h | h | h
    · exact absurd h h1
    · exact ackermannRank_injective h
    · exact absurd h h2

private def ackZero : ackermannLang.Term (Fin 2) := .func AckermannFn.zero Fin.elim0

private def ackSucc (t : ackermannLang.Term (Fin 2)) : ackermannLang.Term (Fin 2) :=
  .func AckermannFn.succ fun _ ↦ t

private def ackApp (s t : ackermannLang.Term (Fin 2)) : ackermannLang.Term (Fin 2) :=
  .func AckermannFn.ack ![s, t]

/-- The three Ackermann rewrite rules over two variables `x = .var 0` and `y = .var 1`. -/
def ackermannRules (l r : ackermannLang.Term (Fin 2)) : Prop :=
  (l = ackApp ackZero (.var 1) ∧ r = ackSucc (.var 1)) ∨
  (l = ackApp (ackSucc (.var 0)) ackZero ∧ r = ackApp (.var 0) (ackSucc ackZero)) ∨
  (l = ackApp (ackSucc (.var 0)) (ackSucc (.var 1)) ∧
    r = ackApp (.var 0) (ackApp (ackSucc (.var 0)) (.var 1)))

/-- Exact characterization of the three Ackermann rewrite rules. -/
theorem ackermannRules_iff (l r : ackermannLang.Term (Fin 2)) :
    ackermannRules l r ↔
      (l = .func AckermannFn.ack ![.func AckermannFn.zero Fin.elim0, .var 1] ∧
        r = .func AckermannFn.succ fun _ ↦ .var 1) ∨
      (l = .func AckermannFn.ack
          ![.func AckermannFn.succ fun _ ↦ .var 0, .func AckermannFn.zero Fin.elim0] ∧
        r = .func AckermannFn.ack
          ![.var 0, .func AckermannFn.succ fun _ ↦ .func AckermannFn.zero Fin.elim0]) ∨
      (l = .func AckermannFn.ack
          ![.func AckermannFn.succ fun _ ↦ .var 0, .func AckermannFn.succ fun _ ↦ .var 1] ∧
        r = .func AckermannFn.ack
          ![.var 0, (.func AckermannFn.ack
            ![.func AckermannFn.succ fun _ ↦ .var 0, .var 1])]) := Iff.rfl

/-- Every Ackermann rewrite rule is strictly oriented by `Lpo ackermannPrec`. -/
theorem ackermannRules_lpo_oriented :
    ∀ l r : ackermannLang.Term (Fin 2), ackermannRules l r → Lpo ackermannPrec r l := by
  have hsucc_lt_ack : ackermannPrec ⟨1, .succ⟩ ⟨2, .ack⟩ := by
    rw [ackermannPrec, ackermannRank, ackermannRank]; exact Nat.one_lt_two
  rintro l r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Lpo.prec_gt (m := 1) (n := 2) hsucc_lt_ack fun _ ↦ Lpo.subterm_eq (1 : Fin 2) rfl
  · have hsub0 : Lpo ackermannPrec (.var 0) (ackApp (ackSucc (.var 0)) ackZero) :=
      Lpo.subterm_lt (0 : Fin 2) (Lpo.subterm_eq (0 : Fin 1) rfl)
    have hsucc0 : Lpo ackermannPrec (ackSucc ackZero) (ackApp (ackSucc (.var 0)) ackZero) :=
      Lpo.prec_gt (m := 1) (n := 2) hsucc_lt_ack fun _ ↦ Lpo.subterm_eq (1 : Fin 2) rfl
    refine Lpo.lex (0 : Fin 2) (fun _ hj ↦ absurd hj (Fin.not_lt_zero _))
      (Lpo.subterm_eq (0 : Fin 1) rfl) fun j ↦ ?_
    rcases j with ⟨_ | _ | _, hj⟩ <;> [exact hsub0; exact hsucc0; omega]
  · have hsub0 : Lpo ackermannPrec (.var 0) (ackApp (ackSucc (.var 0)) (ackSucc (.var 1))) :=
      Lpo.subterm_lt (0 : Fin 2) (Lpo.subterm_eq (0 : Fin 1) rfl)
    have hinner : Lpo ackermannPrec (ackApp (ackSucc (.var 0)) (.var 1))
        (ackApp (ackSucc (.var 0)) (ackSucc (.var 1))) := by
      refine Lpo.lex (1 : Fin 2)
        (fun j hj ↦ by have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0; rfl)
        (Lpo.subterm_eq (0 : Fin 1) rfl) fun j ↦ ?_
      rcases j with ⟨_ | _ | _, hj⟩ <;> [exact Lpo.subterm_eq (0 : Fin 2) rfl;
        exact Lpo.subterm_lt (1 : Fin 2) (Lpo.subterm_eq (0 : Fin 1) rfl); omega]
    refine Lpo.lex (0 : Fin 2) (fun _ hj ↦ absurd hj (Fin.not_lt_zero _))
      (Lpo.subterm_eq (0 : Fin 1) rfl) fun j ↦ ?_
    rcases j with ⟨_ | _ | _, hj⟩ <;> [exact hsub0; exact hinner; omega]

private theorem ackermannRewrite_lpoTermination_witness :
    (∃ s t : ackermannLang.Term (Fin 2), TermRewriteStep ackermannRules s t) ∧
      IsStrongNormalizing (TermRewriteStep ackermannRules) :=
  ⟨⟨ackApp ackZero (.var 1), ackSucc (.var 1),
    by simpa only [Term.subst_var] using TermRewriteStep.root Term.var (Or.inl ⟨rfl, rfl⟩)⟩,
   isStrongNormalizing_termRewriteStep_of_lpo wellFounded_ackermannPrec ackermannRules_lpo_oriented⟩

private inductive KboWitnessFn : ℕ → Type | c : KboWitnessFn 0 | f : KboWitnessFn 1

private abbrev kboWitnessLang : FirstOrder.Language.{0, 0} where
  Functions := KboWitnessFn; Relations _ := Empty

private def kboWitnessPrec : (Σ n, KboWitnessFn n) → (Σ n, KboWitnessFn n) → Prop
  | ⟨0, .c⟩, ⟨1, .f⟩ => True | _, _ => False

private def kboWitnessWeight : (Σ n, KboWitnessFn n) → ℕ | ⟨0, .c⟩ => 1 | ⟨1, .f⟩ => 0

/-- Non-trivial KBO witness with a weight-0 unary symbol. -/
theorem exists_nontrivial_kbo_admissible :
    ∃ (L : FirstOrder.Language.{0, 0})
      (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
      (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ) (f : L.Functions 1),
      IsStrictTotalOrder (Σ n, L.Functions n) prec ∧ IsAdmissibleWeight prec w₀ w ∧
      w ⟨1, f⟩ = 0 ∧
      ∃ s t : L.Term ℕ, s ≠ t ∧ termWeight w₀ w s = termWeight w₀ w t ∧ Kbo prec w₀ w s t := by
  have hst : IsStrictTotalOrder (Σ n, kboWitnessLang.Functions n) kboWitnessPrec :=
    { irrefl := by rintro ⟨_, a⟩ h; cases a <;> exact h
      trans := by
        rintro ⟨_, a⟩ ⟨_, b⟩ ⟨_, z⟩ h1 h2
        cases a <;> cases b <;> cases z <;> simp [kboWitnessPrec] at h1 h2 ⊢
      trichotomous := by
        rintro ⟨_, a⟩ ⟨_, b⟩ h1 h2
        cases a <;> cases b <;> simp [kboWitnessPrec] at h1 h2 ⊢ }
  have hAdm : IsAdmissibleWeight (L := kboWitnessLang) kboWitnessPrec 1 kboWitnessWeight :=
    { w₀_pos := Nat.zero_lt_one, const_ge := fun a ↦ by cases a; exact le_rfl
      unary_zero_max := fun a _ m b hne ↦ by
        cases a; cases b <;> [exact trivial; exact absurd rfl hne] }
  let cT : kboWitnessLang.Term ℕ := .func KboWitnessFn.c Fin.elim0
  let fcT : kboWitnessLang.Term ℕ := .func KboWitnessFn.f fun _ ↦ cT
  exact ⟨kboWitnessLang, kboWitnessPrec, 1, kboWitnessWeight, KboWitnessFn.f, hst, hAdm, rfl,
    cT, fcT, (fun h ↦ by dsimp only [cT, fcT] at h; cases h), rfl,
    kbo_subterm hAdm KboWitnessFn.f (fun _ ↦ cT) 0⟩

private inductive NonTotalFn : ℕ → Type | c₀ : NonTotalFn 0 | c₁ : NonTotalFn 0

private abbrev nonTotalLang : FirstOrder.Language.{0, 0} where
  Functions := NonTotalFn; Relations _ := Empty

/-- Negative ground-totality witness: non-total strict partial precedences need not yield a
ground-total KBO. -/
theorem not_groundTotal_of_incomparable_prec :
    ∃ (L : FirstOrder.Language.{0, 0})
      (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
      (w₀ : ℕ) (w : (Σ n, L.Functions n) → ℕ),
      IsStrictOrder (Σ n, L.Functions n) prec ∧ IsAdmissibleWeight prec w₀ w ∧
      ¬ Std.Trichotomous (Kbo (L := L) (V := Empty) prec w₀ w) := by
  let prec : (Σ n, nonTotalLang.Functions n) → (Σ n, nonTotalLang.Functions n) → Prop :=
    fun _ _ ↦ False
  let w : (Σ n, nonTotalLang.Functions n) → ℕ := fun _ ↦ 1
  have hso : IsStrictOrder (Σ n, nonTotalLang.Functions n) prec :=
    { irrefl := fun _ h ↦ h, trans := fun _ _ _ h _ ↦ h }
  have hAdm : IsAdmissibleWeight (L := nonTotalLang) prec 1 w :=
    { w₀_pos := Nat.zero_lt_one, const_ge := fun _ ↦ le_rfl, unary_zero_max :=
      fun f _ ↦ by cases f }
  refine ⟨nonTotalLang, prec, 1, w, hso, hAdm, fun htri ↦ ?_⟩
  let s : nonTotalLang.Term Empty := .func NonTotalFn.c₀ Fin.elim0
  let t : nonTotalLang.Term Empty := .func NonTotalFn.c₁ Fin.elim0
  have hne : (⟨0, NonTotalFn.c₀⟩ : Σ n, nonTotalLang.Functions n) ≠ ⟨0, NonTotalFn.c₁⟩ :=
    fun h ↦ by cases h
  rcases let _ := htri; trichotomous (r := Kbo (L := nonTotalLang) (V := Empty) prec 1 w) s t with
      hst | heq | hts
  · rcases ((kbo_func_func_ne_iff hne).mp hst).2 with hlt | ⟨_, hp⟩ <;>
      [simp [w] at hlt; exact hp]
  · dsimp only [s, t] at heq; cases heq
  · rcases ((kbo_func_func_ne_iff hne.symm).mp hts).2 with hlt | ⟨_, hp⟩ <;>
      [simp [w] at hlt; exact hp]

end AckermannAndWitnesses

end PaperLib.TermRewriting.SimplificationOrder
