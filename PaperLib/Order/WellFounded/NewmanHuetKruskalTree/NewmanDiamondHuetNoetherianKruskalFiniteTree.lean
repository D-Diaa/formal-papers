module

public import PaperLib.Computability.TermRewriting.AbstractRewriting
public import PaperLib.Order.WellQuasiOrder.Kruskal

import PaperLib.SetTheory.Cardinal.PartitionCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Newman's Diamond Lemma, Geser–Doornbos Termination, Fibred Induction, and Kruskal's Tree
  Theorem

This module develops three foundational well-foundedness and well-quasi-ordering theories inside
`namespace PaperLib.Order.WellFounded` on universe-polymorphic carriers using standard Lean axioms,
reusing canonical abstract-rewriting relations (`Relation.IsTerminating`,
`Relation.IsLocallyConfluent`, `Relation.IsConfluent`, `Relation.IsChurchRosser`,
`Relation.Commutes`, `Relation.StronglyCommutes`), Mathlib's `Sigma.Lex` and `Prod.Lex`, and finite
labeled rose trees (`Order.RoseTree`, `Order.TreeEmbed`, `Order.RootTreeEmbed`):

1. **Newman's Diamond Lemma, Hindley–Rosen Commutation, and Geser–Doornbos Termination**:
   bundled Newman's Diamond Lemma via `Relation.isConfluent_of_isTerminating_of_isLocallyConfluent`
   (`PaperLib.Order.WellFounded.newmanLemma_wellFounded_localConfluence`), Hindley–Rosen commutation
   for `Relation.Commutes` and `Relation.StronglyCommutes`
   (`PaperLib.Order.WellFounded.hindleyRosen_commuting_union`,
   `PaperLib.Order.WellFounded.hindleyRosen_stronglyCommuting_union`), Geser–Doornbos termination
   of unions via quasi-commutation `r₁ ∘ r₂ ⊆ r₂⁺ ∘ (r₁ ∪ r₂)*` and postponement
   (`PaperLib.Order.WellFounded.geserDoornbos_union_terminating_of_quasiCommute`,
   `PaperLib.Order.WellFounded.geserDoornbos_union_terminating_of_postpone`,
   `PaperLib.Order.WellFounded.geserDoornbos_union_terminating_of_postpone_single`) and via infinite
   2-tuple Ramsey decomposition
   (`PaperLib.Order.WellFounded.geserDoornbos_ramsey_terminating_union`,
   `PaperLib.Order.WellFounded.geserDoornbos_ramsey_binary_union`), together with concrete
   separation counterexamples (`PaperLib.Order.WellFounded.exists_locallyConfluent_not_confluent`,
   `PaperLib.Order.WellFounded.exists_terminating_union_not_terminating`).
2. **Fibred Lexicographic Well-Foundedness and Induction**:
   the fibred lexicographic relation `PaperLib.Order.WellFounded.LexFibredRel` over an arbitrary
   projection `π : γ → α`, structural and order API, accessibility and well-foundedness
   (`PaperLib.Order.WellFounded.acc_lexFibredRel`,
   `PaperLib.Order.WellFounded.wellFounded_lexFibredRel`), fibred induction principles
   (`PaperLib.Order.WellFounded.lexicalFibredProduct_wellFounded_induction`,
   `PaperLib.Order.WellFounded.lexicalFibredProduct_wellFounded_induction_split`), bridges and
   specializations to Mathlib's `Sigma.Lex` and `Prod.Lex`, size-lexicographic orders, and
   non-vacuity / fiberwise-vs-global separation witnesses.
3. **Unordered Homeomorphic Tree Embeddings and Kruskal's Tree Theorem**:
   unordered homeomorphic tree embedding `PaperLib.Order.WellFounded.UnorderedTreeEmbed` and
   root-preserving unordered embedding `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed` on
   `Order.RoseTree α`, structural equivalences, size monotonicity, order instances, functoriality,
   embedding comparison (`PaperLib.Order.WellFounded.UnorderedTreeEmbed.of_treeEmbed`),
   Nash–Williams minimal-bad-sequence descent on finite rose trees, the bundled ordered and
   unordered Kruskal Tree Theorem
   (`PaperLib.Order.WellFounded.kruskalTreeTheorem_homeomorphicEmbed_wqo`) with
   `[WellQuasiOrderedLE α]` and `[Finite α]` specializations, and ordered-vs-unordered separation
   witnesses on `Order.RoseTree ℕ`.

## Main definitions

* `PaperLib.Order.WellFounded.LexFibredRel`: fibred lexicographic relation induced by `π : γ → α`,
  a base relation `r₁` on `α`, and a fiber relation `r₂` on `γ`.
* `PaperLib.Order.WellFounded.UnorderedTreeEmbed`: unordered homeomorphic tree embedding relation
  on `Order.RoseTree α`.
* `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed`: root-preserving unordered homeomorphic tree
  embedding relation on `Order.RoseTree α`.

## Main results

* `PaperLib.Order.WellFounded.newmanLemma_wellFounded_localConfluence`: bundled Newman's Diamond
  Lemma (confluence, Church–Rosser property, unique normal forms, and conversion via normal forms).
* `PaperLib.Order.WellFounded.hindleyRosen_commuting_union`,
  `PaperLib.Order.WellFounded.hindleyRosen_stronglyCommuting_union`: Hindley–Rosen commutation
  lemmas for unions of confluent relations.
* `PaperLib.Order.WellFounded.geserDoornbos_union_terminating_of_quasiCommute`,
  `PaperLib.Order.WellFounded.geserDoornbos_union_terminating_of_postpone`,
  `PaperLib.Order.WellFounded.geserDoornbos_union_terminating_of_postpone_single`,
  `PaperLib.Order.WellFounded.geserDoornbos_ramsey_terminating_union`,
  `PaperLib.Order.WellFounded.geserDoornbos_ramsey_binary_union`: Geser–Doornbos termination of
  unions via quasi-commutation, postponement, and infinite Ramsey decomposition.
* `PaperLib.Order.WellFounded.acc_lexFibredRel`,
  `PaperLib.Order.WellFounded.wellFounded_lexFibredRel`,
  `PaperLib.Order.WellFounded.lexicalFibredProduct_wellFounded_induction`,
  `PaperLib.Order.WellFounded.wellFounded_sigmaLex`,
  `PaperLib.Order.WellFounded.wellFounded_sizeLex`: fibred lexicographic well-foundedness,
  induction, and dependent-sum / measure specializations.
* `PaperLib.Order.WellFounded.UnorderedTreeEmbed.of_treeEmbed`,
  `PaperLib.Order.WellFounded.nashWilliams_minimalBadSeq_children_wqo`,
  `PaperLib.Order.WellFounded.kruskalTreeTheorem_homeomorphicEmbed_wqo`,
  `PaperLib.Order.WellFounded.kruskalTreeTheorem_wellQuasiOrderedLE`,
  `PaperLib.Order.WellFounded.kruskalTreeTheorem_finite_eq`: unordered homeomorphic tree embedding
  comparison, Nash–Williams children WQO lemma, and Kruskal's Tree Theorem.

## References

* M. H. A. Newman, *On theories with a combinatorial definition of "equivalence"* (1942), Annals of
  Mathematics 43(2), 223–243, Theorem 3.
* [G. Higman, *Ordering by divisibility in abstract algebras*][Higman52] (1952), Proceedings of the
  London Mathematical Society s3-2(1), 326–336, doi:10.1112/plms/s3-2.1.326.
* J. B. Kruskal, *Well-quasi-ordering, the Tree Theorem, and Vazsonyi's conjecture* (1960),
  Transactions of the American Mathematical Society 95(2), 210–225.
* [C. S. J. A. Nash-Williams, *On well-quasi-ordering finite trees*][Nash-Williams63] (1963),
  Mathematical Proceedings of the Cambridge Philosophical Society 59(4), 833–835,
  doi:10.1017/s0305004100003844.
* G. Huet, *Confluent reductions: abstract properties and applications to term rewriting systems*
  (1980), Journal of the ACM 27(4), 797–821, Lemma 2.4.
* A. Geser, *Relative Termination* (1990).
* F. Baader and T. Nipkow, *Term Rewriting and All That* (1998), Cambridge University Press, Ch.
  2.7.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, New York, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4, MR1902334.

## Tags

rewriting, Newman lemma, Hindley–Rosen, termination, lexicographic order, Kruskal tree theorem,
well-quasi-order
-/

public section

open Order (RoseTree TreeEmbed RootTreeEmbed InjectiveWordDom IsBadSeq
  wellQuasiOrdered_iff_not_exists_isBadSeq isBadSeq_iff treeEmbed_node_right_iff
  rootTreeEmbed_iff injectiveWordDom_iff injectiveWordDom_nil_left
  wellQuasiOrdered_treeEmbed_eq wellQuasiOrdered_rootTreeEmbed_eq)

namespace PaperLib.Order.WellFounded

/-!
## Part 1: Newman's Diamond Lemma, Hindley–Rosen Commutation, and Geser–Doornbos Termination
-/

section NewmanHuetGeser

variable {α : Type*}

/-- **Newman's Diamond Lemma**: a terminating, locally confluent abstract reduction relation is
confluent, Church–Rosser, assigns a unique normal form to every element, and identifies equivalence
closure with equality of normal forms. -/
theorem newmanLemma_wellFounded_localConfluence {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hloc : Relation.IsLocallyConfluent r) :
    Relation.IsConfluent r ∧
      Relation.IsChurchRosser r ∧
      (∀ a : α, ∃! b : α, Relation.HasNormalForm r a b) ∧
      (∀ a b : α, Relation.EqvGen r a b ↔ hterm.normalForm a = hterm.normalForm b) := by
  have hconf : Relation.IsConfluent r :=
    Relation.isConfluent_of_isTerminating_of_isLocallyConfluent hterm hloc
  refine ⟨hconf, hconf.isChurchRosser, fun a ↦ ?_, fun a b ↦ hterm.eqvGen_iff_normalForm_eq hconf⟩
  exact ⟨hterm.normalForm a, hterm.hasNormalForm_normalForm a, fun b hb ↦
    Relation.normalForm_unique_of_isConfluent hconf hb (hterm.hasNormalForm_normalForm a)⟩

/-- **Hindley–Rosen Commutation Lemma**: the union of two confluent, commuting reduction relations
is confluent. -/
theorem hindleyRosen_commuting_union {r₁ r₂ : α → α → Prop}
    (h₁ : Relation.IsConfluent r₁) (h₂ : Relation.IsConfluent r₂)
    (hcomm : Relation.Commutes r₁ r₂) :
    Relation.IsConfluent (fun a b ↦ r₁ a b ∨ r₂ a b) :=
  Relation.hindley_rosen h₁ h₂ hcomm

/-- **Hindley–Rosen Lemma under strong commutation**: if `r₁` and `r₂` are confluent and strongly
commute, their union is confluent. -/
theorem hindleyRosen_stronglyCommuting_union {r₁ r₂ : α → α → Prop}
    (h₁ : Relation.IsConfluent r₁) (h₂ : Relation.IsConfluent r₂)
    (hcomm : Relation.StronglyCommutes r₁ r₂) :
    Relation.IsConfluent (fun a b ↦ r₁ a b ∨ r₂ a b) :=
  hindleyRosen_commuting_union h₁ h₂ hcomm.commutes

private theorem acc_converse_of_reflTransGen {r : α → α → Prop} {a b : α}
    (ha : Acc (fun y x ↦ r x y) a) (hab : Relation.ReflTransGen r a b) :
    Acc (fun y x ↦ r x y) b :=
  hab.rec ha fun _ hbc ih ↦ ih.inv hbc

/-- **Geser–Doornbos–Bachmair–Dershowitz quasi-commutation termination**: if `r₁` and `r₂` are
terminating and `r₁ ∘ r₂ ⊆ r₂⁺ ∘ (r₁ ∪ r₂)*`, then `r₁ ∪ r₂` is terminating. -/
theorem geserDoornbos_union_terminating_of_quasiCommute {r₁ r₂ : α → α → Prop}
    (h₁ : Relation.IsTerminating r₁) (h₂ : Relation.IsTerminating r₂)
    (hpost : ∀ a b c, r₁ a b → r₂ b c →
      ∃ d, Relation.TransGen r₂ a d ∧ Relation.ReflTransGen (fun x y ↦ r₁ x y ∨ r₂ x y) d c) :
    Relation.IsTerminating (fun a b ↦ r₁ a b ∨ r₂ a b) := by
  let R : α → α → Prop := fun a b ↦ r₁ a b ∨ r₂ a b
  -- Step 1: Quasi-commutation propagates goodness (all `r₂⁺`-reducts `R⁻¹`-accessible) along `r₁`.
  have hstep : ∀ a b, (∀ d, Relation.TransGen r₂ a d → Acc (fun y x ↦ R x y) d) →
      r₁ a b → ∀ d, Relation.TransGen r₂ b d → Acc (fun y x ↦ R x y) d := by
    intro a b ha hab d hbd
    obtain ⟨c, hbc, hcd⟩ := Relation.TransGen.head'_iff.mp hbd
    obtain ⟨u, hau, huc⟩ := hpost a b c hab hbc
    have hAccC : Acc (fun y x ↦ R x y) c := acc_converse_of_reflTransGen (ha u hau) huc
    exact acc_converse_of_reflTransGen hAccC
      (Relation.ReflTransGen.mono (fun _ _ h ↦ Or.inr h) c d hcd)
  -- Step 2: By `r₁⁻¹`-induction, every good element is accessible for `R⁻¹`.
  have hgood : ∀ a, (∀ d, Relation.TransGen r₂ a d → Acc (fun y x ↦ R x y) d) →
      Acc (fun y x ↦ R x y) a := by
    intro a
    refine h₁.induction (C := fun a ↦
      (∀ d, Relation.TransGen r₂ a d → Acc (fun y x ↦ R x y) d) →
        Acc (fun y x ↦ R x y) a) a fun x ih hx ↦ Acc.intro x fun y hxy ↦ ?_
    rcases hxy with hxy₁ | hxy₂
    · exact ih y hxy₁ (hstep x y hx hxy₁)
    · exact hx y (.single hxy₂)
  -- Step 3: Outer `(r₂⁺)⁻¹`-induction discharges goodness for every element.
  refine ⟨fun a ↦ h₂.transGen.induction a fun x ih ↦ ?_⟩
  exact hgood x fun d hxd ↦ ih d (Relation.transGen_swap.mpr hxd)

/-- **Geser–Doornbos Termination of Unions (postponement form)**: if `r₁` and `r₂` are terminating
and satisfy `r₁ ∘ r₂ ⊆ r₂⁺ ∘ r₁*`, then `r₁ ∪ r₂` is terminating. -/
theorem geserDoornbos_union_terminating_of_postpone {r₁ r₂ : α → α → Prop}
    (h₁ : Relation.IsTerminating r₁) (h₂ : Relation.IsTerminating r₂)
    (hpost : ∀ a b c, r₁ a b → r₂ b c →
      ∃ d, Relation.TransGen r₂ a d ∧ Relation.ReflTransGen r₁ d c) :
    Relation.IsTerminating (fun a b ↦ r₁ a b ∨ r₂ a b) :=
  geserDoornbos_union_terminating_of_quasiCommute h₁ h₂ fun a b c hab hbc ↦ by
    obtain ⟨d, had, hdc⟩ := hpost a b c hab hbc
    exact ⟨d, had, Relation.ReflTransGen.mono (fun _ _ h ↦ Or.inl h) d c hdc⟩

/-- Specialized postponement corollary: if `r₁` and `r₂` are terminating and
`r₁ ∘ r₂ ⊆ r₂ ∘ r₁*`, then `r₁ ∪ r₂` is terminating. -/
theorem geserDoornbos_union_terminating_of_postpone_single {r₁ r₂ : α → α → Prop}
    (h₁ : Relation.IsTerminating r₁) (h₂ : Relation.IsTerminating r₂)
    (hpost : ∀ a b c, r₁ a b → r₂ b c → ∃ d, r₂ a d ∧ Relation.ReflTransGen r₁ d c) :
    Relation.IsTerminating (fun a b ↦ r₁ a b ∨ r₂ a b) :=
  geserDoornbos_union_terminating_of_postpone h₁ h₂ fun a b c hab hbc ↦ by
    obtain ⟨d, had, hdc⟩ := hpost a b c hab hbc
    exact ⟨d, .single had, hdc⟩

private theorem transGen_of_chain {r : α → α → Prop} {f : ℕ → α}
    (hf : ∀ n : ℕ, r (f n) (f (n + 1))) {i j : ℕ} (hij : i < j) :
    Relation.TransGen r (f i) (f j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  induction k with
  | zero => exact .single (hf i)
  | succ k ih =>
    have hstep := ih.tail (hf (i + k + 1))
    rw [← Nat.add_assoc i k 1]
    exact hstep

/-- **Geser–Doornbos Termination via Infinite Ramsey's Theorem**: if the transitive closure of `r`
is covered by finitely many terminating relations `s : Fin k → (α → α → Prop)`, then `r` is
terminating. -/
theorem geserDoornbos_ramsey_terminating_union {k : ℕ} {r : α → α → Prop}
    {s : Fin k → (α → α → Prop)}
    (hs : ∀ i : Fin k, Relation.IsTerminating (s i))
    (hcov : ∀ a b : α, Relation.TransGen r a b → ∃ i : Fin k, s i a b) :
    Relation.IsTerminating r := by
  classical
  rw [Relation.isTerminating_iff_forall_isStronglyNormalizing]
  intro a₀
  rw [Relation.isStronglyNormalizing_iff_no_infinite_seq]
  rintro ⟨f, _, hstep⟩
  -- Step 1: 2-color increasing index pairs `(v 0, v 1)` by a covering relation `s i`.
  obtain ⟨i₀, _⟩ := hcov (f 0) (f 1) (.single (hstep 0))
  let c : (Fin 2 → ℕ) → Fin k := fun v ↦
    if h : v 0 < v 1 then (hcov (f (v 0)) (f (v 1)) (transGen_of_chain hstep h)).choose else i₀
  -- Step 2: Infinite Ramsey extracts an infinite monochromatic `s i`-chain, refuting `hs i`.
  obtain ⟨i, g, hg, hmono⟩ := Set.exists_strictMono_tuple_color c
  have hinf : ∀ n : ℕ, s i (f (g n)) (f (g (n + 1))) := by
    intro n
    let v : Fin 2 → ℕ := ![n, n + 1]
    have hv : StrictMono v := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp [v] at hpq ⊢
    have hcv : c (g ∘ v) = i := hmono v hv
    have hlt : (g ∘ v) 0 < (g ∘ v) 1 := hg (by simp [v])
    have hspec := (hcov (f ((g ∘ v) 0)) (f ((g ∘ v) 1)) (transGen_of_chain hstep hlt)).choose_spec
    have heq : c (g ∘ v) =
        (hcov (f ((g ∘ v) 0)) (f ((g ∘ v) 1)) (transGen_of_chain hstep hlt)).choose := by
      dsimp only [c]
      split_ifs
      rfl
    rw [← heq, hcv] at hspec
    simpa [v] using hspec
  exact (wellFounded_iff_isEmpty_descending_chain.mp (hs i)).false ⟨fun n ↦ f (g n), hinf⟩

/-- Binary union corollary of Ramsey termination: if `(r₁ ∪ r₂)⁺ ⊆ s₁ ∪ s₂` with `s₁` and `s₂`
terminating, then `r₁ ∪ r₂` is terminating. -/
theorem geserDoornbos_ramsey_binary_union {r₁ r₂ s₁ s₂ : α → α → Prop}
    (hs₁ : Relation.IsTerminating s₁) (hs₂ : Relation.IsTerminating s₂)
    (hcov : ∀ a b : α, Relation.TransGen (fun x y ↦ r₁ x y ∨ r₂ x y) a b → s₁ a b ∨ s₂ a b) :
    Relation.IsTerminating (fun a b ↦ r₁ a b ∨ r₂ a b) := by
  let s : Fin 2 → (α → α → Prop) := ![s₁, s₂]
  refine geserDoornbos_ramsey_terminating_union (s := s) ?_ ?_
  · intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  · intro a b hab
    rcases hcov a b hab with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- Concrete 4-element counterexample showing that termination cannot be dropped from Newman's
Diamond Lemma: there exists a locally confluent, non-terminating, non-confluent relation on
`Fin 4`. -/
theorem exists_locallyConfluent_not_confluent :
    ∃ r : Fin 4 → Fin 4 → Prop,
      Relation.IsLocallyConfluent r ∧ ¬ Relation.IsTerminating r ∧ ¬ Relation.IsConfluent r := by
  let r : Fin 4 → Fin 4 → Prop := fun x y ↦
    (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 3)
  have hloc : Relation.IsLocallyConfluent r := by
    intro a b c hab hac
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hac with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    all_goals first
      | exact absurd h (by decide)
      | exact ⟨_, .refl, .refl⟩
      | exact ⟨0, .refl, .head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (.single (Or.inl ⟨rfl, rfl⟩))⟩
      | exact ⟨0, .head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (.single (Or.inl ⟨rfl, rfl⟩)), .refl⟩
      | exact ⟨3, .head (Or.inr (Or.inl ⟨rfl, rfl⟩))
          (.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), .refl⟩
      | exact ⟨3, .refl, .head (Or.inr (Or.inl ⟨rfl, rfl⟩))
          (.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  have hnc : ¬ Relation.IsConfluent r := by
    intro hconf
    have h10 : Relation.ReflTransGen r 1 0 := .single (Or.inl ⟨rfl, rfl⟩)
    have h13 : Relation.ReflTransGen r 1 3 :=
      .head (Or.inr (Or.inl ⟨rfl, rfl⟩)) (.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    obtain ⟨d, h0d, h3d⟩ := hconf 1 0 3 h10 h13
    have h0nf : Relation.IsNormalForm r 0 := fun _ hx ↦ by simp [r] at hx
    have h3nf : Relation.IsNormalForm r 3 := fun _ hx ↦ by simp [r] at hx
    have h0eq : (0 : Fin 4) = d := Relation.eq_of_isNormalForm_of_reflTransGen h0nf h0d
    have h3eq : (3 : Fin 4) = d := Relation.eq_of_isNormalForm_of_reflTransGen h3nf h3d
    exact absurd (h0eq.trans h3eq.symm) (by decide)
  exact ⟨r, hloc,
    fun hterm ↦ hnc (Relation.isConfluent_of_isTerminating_of_isLocallyConfluent hterm hloc), hnc⟩

/-- Concrete counterexample on `Bool` showing that two terminating relations can have a
non-terminating union when postponement fails. -/
theorem exists_terminating_union_not_terminating :
    ∃ r₁ r₂ : Bool → Bool → Prop,
      Relation.IsTerminating r₁ ∧ Relation.IsTerminating r₂ ∧
        ¬ Relation.IsTerminating (fun a b ↦ r₁ a b ∨ r₂ a b) := by
  let r₁ : Bool → Bool → Prop := fun a b ↦ a = false ∧ b = true
  let r₂ : Bool → Bool → Prop := fun a b ↦ a = true ∧ b = false
  refine ⟨r₁, r₂, ?_, ?_, ?_⟩
  · refine ⟨fun b ↦ ?_⟩
    cases b
    · refine Acc.intro false fun y hy ↦ ?_
      rcases hy with ⟨_, rfl⟩
      exact Acc.intro true fun z hz ↦ absurd hz.1 (by decide)
    · exact Acc.intro true fun y hy ↦ absurd hy.1 (by decide)
  · refine ⟨fun b ↦ ?_⟩
    cases b
    · exact Acc.intro false fun y hy ↦ absurd hy.1 (by decide)
    · refine Acc.intro true fun y hy ↦ ?_
      rcases hy with ⟨_, rfl⟩
      exact Acc.intro false fun z hz ↦ absurd hz.1 (by decide)
  · intro hterm
    refine (wellFounded_iff_isEmpty_descending_chain.mp hterm).false
      ⟨fun n ↦ decide (n % 2 = 1), fun n ↦ ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp [h0, h1, r₁, r₂, flip]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h0, h1, r₁, r₂, flip]

end NewmanHuetGeser

/-!
## Part 2: Fibred Lexicographic Well-Foundedness and Induction
-/

section FibredLex

variable {α : Type*} {γ : Type*}

/-- The fibred lexicographic relation induced by a projection `π : γ → α`, a base relation `r₁` on
`α`, and a fiber relation `r₂` on `γ`: `x` precedes `y` if `π x` precedes `π y` under `r₁`, or if
`π x = π y` and `r₂ x y`. -/
def LexFibredRel (π : γ → α) (r₁ : α → α → Prop) (r₂ : γ → γ → Prop) (x y : γ) : Prop :=
  r₁ (π x) (π y) ∨ (π x = π y ∧ r₂ x y)

/-- Logical characterization of `PaperLib.Order.WellFounded.LexFibredRel`. -/
theorem lexFibredRel_iff {π : γ → α} {r₁ : α → α → Prop} {r₂ : γ → γ → Prop} {x y : γ} :
    LexFibredRel π r₁ r₂ x y ↔ r₁ (π x) (π y) ∨ (π x = π y ∧ r₂ x y) :=
  Iff.rfl

instance instDecidableRelLexFibredRel {π : γ → α} {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    [DecidableEq α] [DecidableRel r₁] [DecidableRel r₂] :
    DecidableRel (LexFibredRel π r₁ r₂) := fun x y ↦
  decidable_of_iff (r₁ (π x) (π y) ∨ (π x = π y ∧ r₂ x y)) lexFibredRel_iff.symm

/-- Relation monotonicity for `PaperLib.Order.WellFounded.LexFibredRel`. -/
theorem LexFibredRel.mono {π : γ → α} {r₁ s₁ : α → α → Prop} {r₂ s₂ : γ → γ → Prop}
    (h₁ : ∀ ⦃a b⦄, r₁ a b → s₁ a b) (h₂ : ∀ ⦃x y⦄, r₂ x y → s₂ x y)
    {x y : γ} (h : LexFibredRel π r₁ r₂ x y) : LexFibredRel π s₁ s₂ x y := by
  rcases h with hb | ⟨heq, hf⟩
  · exact Or.inl (h₁ hb)
  · exact Or.inr ⟨heq, h₂ hf⟩

/-- `PaperLib.Order.WellFounded.LexFibredRel` is irreflexive whenever both component relations are
irreflexive. -/
instance instStdIrreflLexFibredRel {π : γ → α} {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    [Std.Irrefl r₁] [Std.Irrefl r₂] : Std.Irrefl (LexFibredRel π r₁ r₂) :=
  ⟨fun x h ↦ h.elim (irrefl (π x)) fun ⟨_, hx⟩ ↦ irrefl x hx⟩

/-- `PaperLib.Order.WellFounded.LexFibredRel` is transitive whenever both component relations are
transitive. -/
instance instIsTransLexFibredRel {π : γ → α} {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    [IsTrans α r₁] [IsTrans γ r₂] : IsTrans γ (LexFibredRel π r₁ r₂) :=
  ⟨fun x y z hxy hyz ↦ by
    rcases hxy with hxy₁ | ⟨heq₁, hxy₂⟩ <;> rcases hyz with hyz₁ | ⟨heq₂, hyz₂⟩
    · exact Or.inl (_root_.trans hxy₁ hyz₁)
    · rw [heq₂] at hxy₁; exact Or.inl hxy₁
    · rw [← heq₁] at hyz₁; exact Or.inl hyz₁
    · exact Or.inr ⟨heq₁.trans heq₂, _root_.trans hxy₂ hyz₂⟩⟩

/-- `PaperLib.Order.WellFounded.LexFibredRel` is a strict order whenever both component relations
are strict orders. -/
instance instIsStrictOrderLexFibredRel {π : γ → α} {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    [IsStrictOrder α r₁] [IsStrictOrder γ r₂] : IsStrictOrder γ (LexFibredRel π r₁ r₂) where

/-- Mathlib's `Sigma.Lex` is an instance of `PaperLib.Order.WellFounded.LexFibredRel` along
`Sigma.fst`. -/
theorem sigmaLex_iff_lexFibredRel {β : α → Type*} {r₁ : α → α → Prop}
    {r₂ : ∀ a : α, β a → β a → Prop} {x y : Σ a, β a} :
    Sigma.Lex r₁ r₂ x y ↔
      LexFibredRel Sigma.fst r₁ (fun u v ↦ ∃ h : u.1 = v.1, r₂ v.1 (h ▸ u.2) v.2) x y := by
  rw [Sigma.lex_iff, lexFibredRel_iff]
  constructor
  · rintro (h | ⟨h, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, h, h₂⟩
  · rintro (h | ⟨_, h, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, h₂⟩

/-- Pointwise accessibility for `PaperLib.Order.WellFounded.LexFibredRel`: if `π x` is
`r₁`-accessible and every fiber over an accessible base element is well-founded under `r₂`, then
`x` is accessible for `LexFibredRel π r₁ r₂`. -/
theorem acc_lexFibredRel {π : γ → α} {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    (h₂ : ∀ a : α, WellFounded (fun u v : {z : γ // π z = a} ↦ r₂ u.1 v.1))
    {x : γ} (hx : Acc r₁ (π x)) :
    Acc (LexFibredRel π r₁ r₂) x := by
  -- Generalize `π x = a` so outer induction runs on `Acc r₁ a` and inner induction on fiber `a`.
  have hgen : ∀ a : α, Acc r₁ a → ∀ z : γ, π z = a → Acc (LexFibredRel π r₁ r₂) z := by
    intro a ha
    induction ha with
    | intro a _ iha =>
      intro z hz
      have hsub : ∀ u : {w : γ // π w = a}, Acc (LexFibredRel π r₁ r₂) u.1 := by
        intro u
        refine (h₂ a).induction u fun v ihv ↦ Acc.intro v.1 fun w hvw ↦ ?_
        rcases lexFibredRel_iff.mp hvw with hbase | ⟨heq, hfib⟩
        · rw [v.2] at hbase
          exact iha (π w) hbase w rfl
        · exact ihv ⟨w, heq.trans v.2⟩ hfib
      exact hsub ⟨z, hz⟩
  exact hgen (π x) hx x rfl

/-- **Well-foundedness of the fibred lexicographic relation**: if `r₁` is well-founded on `α` and
`r₂` is well-founded on every fiber `{z : γ // π z = a}`, then `LexFibredRel π r₁ r₂` is
well-founded on `γ`. -/
theorem wellFounded_lexFibredRel {π : γ → α} {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    (h₁ : WellFounded r₁)
    (h₂ : ∀ a : α, WellFounded (fun x y : {z : γ // π z = a} ↦ r₂ x.1 y.1)) :
    WellFounded (LexFibredRel π r₁ r₂) :=
  ⟨fun x ↦ acc_lexFibredRel h₂ (h₁.apply (π x))⟩

/-- **Fibred lexicographic well-founded induction**: the induction principle associated with
`PaperLib.Order.WellFounded.wellFounded_lexFibredRel`. -/
theorem lexicalFibredProduct_wellFounded_induction {π : γ → α}
    {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    (h₁ : WellFounded r₁)
    (h₂ : ∀ a : α, WellFounded (fun x y : {z : γ // π z = a} ↦ r₂ x.1 y.1))
    {motive : γ → Prop}
    (hstep : ∀ y : γ, (∀ x : γ, LexFibredRel π r₁ r₂ x y → motive x) → motive y)
    (y : γ) : motive y :=
  (wellFounded_lexFibredRel h₁ h₂).induction y hstep

/-- Split-hypothesis form of fibred lexicographic well-founded induction, separating strictly
smaller base projections from strictly smaller same-fiber elements. -/
theorem lexicalFibredProduct_wellFounded_induction_split {π : γ → α}
    {r₁ : α → α → Prop} {r₂ : γ → γ → Prop}
    (h₁ : WellFounded r₁)
    (h₂ : ∀ a : α, WellFounded (fun x y : {z : γ // π z = a} ↦ r₂ x.1 y.1))
    {motive : γ → Prop}
    (hstep : ∀ y : γ,
      (∀ x : γ, r₁ (π x) (π y) → motive x) →
      (∀ x : γ, π x = π y → r₂ x y → motive x) →
      motive y)
    (y : γ) : motive y :=
  lexicalFibredProduct_wellFounded_induction h₁ h₂ (fun z ih ↦
    hstep z (fun x hx ↦ ih x (Or.inl hx)) (fun x hπ hx ↦ ih x (Or.inr ⟨hπ, hx⟩))) y

/-- Well-foundedness of `Sigma.Lex` derived as a specialization of
`PaperLib.Order.WellFounded.wellFounded_lexFibredRel`. -/
theorem wellFounded_sigmaLex {β : α → Type*} {r₁ : α → α → Prop}
    {r₂ : ∀ a : α, β a → β a → Prop}
    (h₁ : WellFounded r₁) (h₂ : ∀ a : α, WellFounded (r₂ a)) :
    WellFounded (Sigma.Lex r₁ r₂) := by
  have hwf : WellFounded (LexFibredRel Sigma.fst r₁
      (fun u v : Σ a, β a ↦ ∃ h : u.1 = v.1, r₂ v.1 (h ▸ u.2) v.2)) := by
    refine wellFounded_lexFibredRel h₁ fun a ↦ ?_
    refine Subrelation.wf (r := InvImage (r₂ a) (fun u : {z : Σ a, β a // z.1 = a} ↦ u.2 ▸ u.1.2))
      ?_ (InvImage.wf _ (h₂ a))
    rintro ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, ha₂⟩ ⟨h, hr⟩
    cases ha₂
    exact hr
  exact Subrelation.wf (fun h ↦ sigmaLex_iff_lexFibredRel.mp h) hwf

/-- `PaperLib.Order.WellFounded.LexFibredRel` on a product `α × β` coincides with `Prod.Lex`. -/
theorem lexFibredRel_prod_iff_prodLex {β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    {x y : α × β} :
    LexFibredRel Prod.fst r₁ (fun u v : α × β ↦ r₂ u.2 v.2) x y ↔ Prod.Lex r₁ r₂ x y := by
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact Prod.Lex.left b₁ b₂ h
    · exact Prod.Lex.right a₁ h
  · intro h
    cases h with
    | left _ _ h₁ => exact Or.inl h₁
    | right _ h₂ => exact Or.inr ⟨rfl, h₂⟩

/-- Size-lexicographic well-foundedness: ordering `γ` first by a measure `μ : γ → ℕ` and breaking
ties by any fiberwise well-founded relation `r₂` yields a well-founded relation. -/
theorem wellFounded_sizeLex (μ : γ → ℕ) {r₂ : γ → γ → Prop}
    (h₂ : ∀ n : ℕ, WellFounded (fun x y : {z : γ // μ z = n} ↦ r₂ x.1 y.1)) :
    WellFounded (LexFibredRel μ (· < ·) r₂) :=
  wellFounded_lexFibredRel Nat.lt_wfRel.wf h₂

/-- Length-lexicographic well-foundedness on `List α`: comparing lists first by `List.length` and
then by a fixed-length well-founded relation `r₂` on `List α` is well-founded. -/
theorem wellFounded_listLengthLex {r₂ : List α → List α → Prop}
    (h₂ : ∀ n : ℕ, WellFounded (fun x y : {u : List α // u.length = n} ↦ r₂ x.1 y.1)) :
    WellFounded (LexFibredRel List.length (· < ·) r₂) :=
  wellFounded_sizeLex List.length h₂

/-- Size-lexicographic well-foundedness on `Order.RoseTree α`: comparing finite rose trees first by
`Order.RoseTree.size` and then by a same-size well-founded relation `r₂` is well-founded. -/
theorem wellFounded_roseTreeSizeLex {r₂ : RoseTree α → RoseTree α → Prop}
    (h₂ : ∀ n : ℕ, WellFounded (fun x y : {t : RoseTree α // t.size = n} ↦ r₂ x.1 y.1)) :
    WellFounded (LexFibredRel RoseTree.size (· < ·) r₂) :=
  wellFounded_sizeLex RoseTree.size h₂

/-- Separation witness demonstrating the strict generality of fibred well-foundedness: there exist
a projection `π : ℕ × ℤ → ℕ` and relations `r₁, r₂` such that `LexFibredRel π r₁ r₂` is
well-founded (and nontrivial) even though `r₂` itself is not globally well-founded. -/
theorem exists_wellFounded_lexFibredRel_not_wellFounded_snd :
    ∃ (π : ℕ × ℤ → ℕ) (r₁ : ℕ → ℕ → Prop) (r₂ : ℕ × ℤ → ℕ × ℤ → Prop),
      WellFounded (LexFibredRel π r₁ r₂) ∧ ¬ WellFounded r₂ ∧
        LexFibredRel π r₁ r₂ (0, 0) (0, 1) := by
  let π : ℕ × ℤ → ℕ := Prod.fst
  let r₁ : ℕ → ℕ → Prop := (· < ·)
  let r₂ : ℕ × ℤ → ℕ × ℤ → Prop := fun x y ↦
    y.1 < x.1 ∨ (0 ≤ x.2 ∧ x.2 < y.2)
  refine ⟨π, r₁, r₂, ?_, ?_, ?_⟩
  · refine wellFounded_lexFibredRel Nat.lt_wfRel.wf fun a ↦ ?_
    refine Subrelation.wf
      (r := InvImage (· < ·) (fun z : {w : ℕ × ℤ // π w = a} ↦ z.1.2.toNat))
      ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
    rintro ⟨⟨a₁, b₁⟩, ha₁⟩ ⟨⟨a₂, b₂⟩, ha₂⟩ h
    simp only [π] at ha₁ ha₂
    subst ha₁
    subst ha₂
    dsimp only [r₂] at h
    rcases h with hlt | ⟨hb₁, hlt⟩
    · exact absurd hlt (Nat.lt_irrefl _)
    · dsimp only [InvImage]
      omega
  · intro hwf
    exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false
      ⟨fun n : ℕ ↦ (n, 0), fun n ↦ Or.inl (Nat.lt_succ_self n)⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨le_rfl, by omega⟩⟩

/-- Negative witness: fibred well-foundedness fails if even a single fiber is not well-founded. -/
theorem exists_not_wellFounded_lexFibredRel :
    ∃ (π : ℕ × ℕ → ℕ) (r₁ : ℕ → ℕ → Prop) (r₂ : ℕ × ℕ → ℕ × ℕ → Prop),
      WellFounded r₁ ∧ ¬ WellFounded (LexFibredRel π r₁ r₂) := by
  refine ⟨Prod.fst, (· < ·), fun x y ↦ y.2 < x.2, Nat.lt_wfRel.wf, fun hwf ↦ ?_⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false
    ⟨fun n : ℕ ↦ (0, n), fun n ↦ Or.inr ⟨rfl, Nat.lt_succ_self n⟩⟩

end FibredLex

/-!
## Part 3: Unordered Homeomorphic Tree Embeddings and Kruskal's Tree Theorem
-/

section UnorderedKruskal

variable {α : Type*} {β : Type*}

/-- Unordered homeomorphic tree embedding on finite labeled rose trees `Order.RoseTree α`:
either `t₁` embeds into an immediate child of `t₂` (`subtree`), or the root labels satisfy
`r a₁ a₂` and the children of `t₁` embed injectively (in arbitrary order) into the children of `t₂`
(`branch`). -/
inductive UnorderedTreeEmbed (r : α → α → Prop) : RoseTree α → RoseTree α → Prop
  | subtree {t₁ c : RoseTree α} {a₂ : α} {cs₂ : List (RoseTree α)}
      (hc : c ∈ cs₂) (h : UnorderedTreeEmbed r t₁ c) :
      UnorderedTreeEmbed r t₁ (.node a₂ cs₂)
  | branch {a₁ a₂ : α} {cs₁ cs₂ : List (RoseTree α)}
      (hr : r a₁ a₂)
      (e : Fin cs₁.length ↪ Fin cs₂.length)
      (h : ∀ i : Fin cs₁.length, UnorderedTreeEmbed r cs₁[i] cs₂[e i]) :
      UnorderedTreeEmbed r (.node a₁ cs₁) (.node a₂ cs₂)

/-- Root-preserving unordered homeomorphic tree embedding on `Order.RoseTree α`: the root labels
satisfy `r t₁.label t₂.label` and the children of `t₁` embed injectively into the children of `t₂`
under `PaperLib.Order.WellFounded.UnorderedTreeEmbed r`. -/
def UnorderedRootTreeEmbed (r : α → α → Prop) (t₁ t₂ : RoseTree α) : Prop :=
  r t₁.label t₂.label ∧
    ∃ e : Fin t₁.children.length ↪ Fin t₂.children.length,
      ∀ i : Fin t₁.children.length,
        UnorderedTreeEmbed r t₁.children[i] t₂.children[e i]

/-- Characterization of `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed`. -/
theorem unorderedRootTreeEmbed_iff {r : α → α → Prop} {t₁ t₂ : RoseTree α} :
    UnorderedRootTreeEmbed r t₁ t₂ ↔
      r t₁.label t₂.label ∧
        ∃ e : Fin t₁.children.length ↪ Fin t₂.children.length,
          ∀ i : Fin t₁.children.length,
            UnorderedTreeEmbed r t₁.children[i] t₂.children[e i] :=
  Iff.rfl

/-- `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed` agrees with
`Order.InjectiveWordDom (PaperLib.Order.WellFounded.UnorderedTreeEmbed r)` on child lists. -/
theorem unorderedRootTreeEmbed_iff_injectiveWordDom {r : α → α → Prop}
    {t₁ t₂ : RoseTree α} :
    UnorderedRootTreeEmbed r t₁ t₂ ↔
      r t₁.label t₂.label ∧
        InjectiveWordDom (UnorderedTreeEmbed r) t₁.children t₂.children := by
  simp only [unorderedRootTreeEmbed_iff, injectiveWordDom_iff, List.get_eq_getElem]
  rfl

/-- One-step unfolding of `PaperLib.Order.WellFounded.UnorderedTreeEmbed`. -/
theorem unorderedTreeEmbed_def (r : α → α → Prop) (t₁ t₂ : RoseTree α) :
    UnorderedTreeEmbed r t₁ t₂ ↔
      (∃ c ∈ t₂.children, UnorderedTreeEmbed r t₁ c) ∨
        (r t₁.label t₂.label ∧
          ∃ e : Fin t₁.children.length ↪ Fin t₂.children.length,
            ∀ i : Fin t₁.children.length,
              UnorderedTreeEmbed r t₁.children[i] t₂.children[e i]) := by
  constructor
  · intro h
    cases h with
    | subtree hc hsub => exact Or.inl ⟨_, hc, hsub⟩
    | branch hr e hch => exact Or.inr ⟨hr, e, hch⟩
  · rcases t₁ with ⟨a₁, cs₁⟩
    rcases t₂ with ⟨a₂, cs₂⟩
    rintro (⟨c, hc, hsub⟩ | ⟨hr, e, hch⟩)
    · exact .subtree hc hsub
    · exact .branch hr e hch

/-- Root-preserving unordered embeddings are unordered embeddings. -/
theorem UnorderedRootTreeEmbed.unorderedTreeEmbed {r : α → α → Prop}
    {t₁ t₂ : RoseTree α} (h : UnorderedRootTreeEmbed r t₁ t₂) :
    UnorderedTreeEmbed r t₁ t₂ :=
  (unorderedTreeEmbed_def r t₁ t₂).mpr (Or.inr h)

/-- Decomposition of `PaperLib.Order.WellFounded.UnorderedTreeEmbed` into root-preserving and
proper-subtree cases. -/
theorem unorderedTreeEmbed_iff {r : α → α → Prop} {t₁ t₂ : RoseTree α} :
    UnorderedTreeEmbed r t₁ t₂ ↔
      UnorderedRootTreeEmbed r t₁ t₂ ∨ ∃ c ∈ t₂.children, UnorderedTreeEmbed r t₁ c := by
  rw [unorderedTreeEmbed_def, unorderedRootTreeEmbed_iff, or_comm]

/-- Right-hand node characterization of `PaperLib.Order.WellFounded.UnorderedTreeEmbed`. -/
theorem unorderedTreeEmbed_node_right_iff {r : α → α → Prop} {t₁ : RoseTree α}
    {a₂ : α} {cs₂ : List (RoseTree α)} :
    UnorderedTreeEmbed r t₁ (.node a₂ cs₂) ↔
      (r t₁.label a₂ ∧
        ∃ e : Fin t₁.children.length ↪ Fin cs₂.length,
          ∀ i : Fin t₁.children.length, UnorderedTreeEmbed r t₁.children[i] cs₂[e i]) ∨
      ∃ c ∈ cs₂, UnorderedTreeEmbed r t₁ c := by
  rw [unorderedTreeEmbed_iff, unorderedRootTreeEmbed_iff]
  rfl

/-- Unordered embedding into a leaf `node a₂ []` holds iff `t₁` is a leaf with `r t₁.label a₂`. -/
@[grind =]
theorem unorderedTreeEmbed_node_nil_right_iff {r : α → α → Prop} {t₁ : RoseTree α}
    {a₂ : α} :
    UnorderedTreeEmbed r t₁ (.node a₂ []) ↔ r t₁.label a₂ ∧ t₁.children = [] := by
  rw [unorderedTreeEmbed_iff, unorderedRootTreeEmbed_iff_injectiveWordDom,
    RoseTree.label_node, RoseTree.children_node]
  simp only [List.not_mem_nil, false_and, exists_false, or_false]
  constructor
  · rintro ⟨hr, hdom⟩
    exact ⟨hr, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hdom.length_le)⟩
  · rintro ⟨hr, hnil⟩
    refine ⟨hr, ?_⟩
    rw [hnil]
    exact injectiveWordDom_nil_left _ []

/-- Root-preserving unordered embeddings do not decrease the number of immediate children. -/
theorem UnorderedRootTreeEmbed.children_length_le {r : α → α → Prop}
    {t₁ t₂ : RoseTree α} (h : UnorderedRootTreeEmbed r t₁ t₂) :
    t₁.children.length ≤ t₂.children.length := by
  obtain ⟨_, e, _⟩ := h
  simpa using Fintype.card_le_of_injective e e.injective

private theorem list_sum_map_eq_fin_sum {δ : Type*} (l : List δ) (f : δ → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  have hmap : l.map f = List.ofFn (fun i : Fin l.length ↦ f l[i]) := by
    apply List.ext_getElem <;> simp
  rw [hmap, List.sum_ofFn]

/-- Unordered homeomorphic tree embeddings are monotone with respect to `Order.RoseTree.size`. -/
theorem UnorderedTreeEmbed.size_le {r : α → α → Prop} {t₁ t₂ : RoseTree α}
    (h : UnorderedTreeEmbed r t₁ t₂) : t₁.size ≤ t₂.size := by
  induction h with
  | @subtree t₁ c a₂ cs₂ hc _ ih =>
    have hlt : c.size < (RoseTree.node a₂ cs₂).size :=
      RoseTree.size_lt_node_of_mem a₂ hc
    omega
  | @branch a₁ a₂ cs₁ cs₂ _ e _ ih =>
    rw [RoseTree.size_node, RoseTree.size_node,
      list_sum_map_eq_fin_sum cs₁ RoseTree.size,
      list_sum_map_eq_fin_sum cs₂ RoseTree.size]
    have h1 : ∑ i : Fin cs₁.length, cs₁[i].size ≤ ∑ i : Fin cs₁.length, cs₂[e i].size :=
      Finset.sum_le_sum fun i _ ↦ ih i
    have h2 : ∑ i : Fin cs₁.length, cs₂[e i].size =
        ∑ j ∈ (Finset.univ : Finset (Fin cs₁.length)).map e, cs₂[j].size := by
      rw [Finset.sum_map]
    have h3 : ∑ j ∈ (Finset.univ : Finset (Fin cs₁.length)).map e, cs₂[j].size ≤
        ∑ j : Fin cs₂.length, cs₂[j].size :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

/-- Root-preserving unordered tree embeddings are monotone with respect to `Order.RoseTree.size`. -/
theorem UnorderedRootTreeEmbed.size_le {r : α → α → Prop} {t₁ t₂ : RoseTree α}
    (h : UnorderedRootTreeEmbed r t₁ t₂) : t₁.size ≤ t₂.size :=
  h.unorderedTreeEmbed.size_le

/-- An unordered embedding between trees of equal (or reversed) size must be root-preserving. -/
theorem UnorderedTreeEmbed.unorderedRootTreeEmbed_of_size_le {r : α → α → Prop}
    {t₁ t₂ : RoseTree α} (h : UnorderedTreeEmbed r t₁ t₂) (hsz : t₂.size ≤ t₁.size) :
    UnorderedRootTreeEmbed r t₁ t₂ := by
  rcases unorderedTreeEmbed_iff.mp h with hroot | ⟨c, hc, hsub⟩
  · exact hroot
  · have h1 : t₁.size ≤ c.size := hsub.size_le
    have h2 : c.size < t₂.size := RoseTree.size_lt_of_mem_children hc
    omega

/-- Relation monotonicity for `PaperLib.Order.WellFounded.UnorderedTreeEmbed`. -/
theorem UnorderedTreeEmbed.mono {r s : α → α → Prop} {t₁ t₂ : RoseTree α}
    (hrs : ∀ ⦃a a' : α⦄, r a a' → s a a') (h : UnorderedTreeEmbed r t₁ t₂) :
    UnorderedTreeEmbed s t₁ t₂ := by
  induction h with
  | subtree hc _ ih => exact .subtree hc ih
  | branch hr e _ ih => exact .branch (hrs hr) e ih

/-- Relation monotonicity for `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed`. -/
theorem UnorderedRootTreeEmbed.mono {r s : α → α → Prop} {t₁ t₂ : RoseTree α}
    (hrs : ∀ ⦃a a' : α⦄, r a a' → s a a') (h : UnorderedRootTreeEmbed r t₁ t₂) :
    UnorderedRootTreeEmbed s t₁ t₂ := by
  obtain ⟨hr, e, hch⟩ := h
  exact ⟨hrs hr, e, fun i ↦ (hch i).mono hrs⟩

private def finCastEmb {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (e : Fin m₁ ↪ Fin n₁) : Fin m₂ ↪ Fin n₂ where
  toFun i := Fin.cast hn (e (Fin.cast hm.symm i))
  inj' _ _ hij :=
    Fin.cast_injective hm.symm (e.injective (Fin.cast_injective hn hij))

private theorem finCastEmb_apply {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (e : Fin m₁ ↪ Fin n₁) (i : Fin m₂) :
    finCastEmb hm hn e i = Fin.cast hn (e (Fin.cast hm.symm i)) :=
  rfl

/-- Functoriality of `PaperLib.Order.WellFounded.UnorderedTreeEmbed` under
`Order.RoseTree.map`. -/
theorem UnorderedTreeEmbed.map {r : α → α → Prop} {s : β → β → Prop} {φ : α → β}
    (hφ : ∀ ⦃a a' : α⦄, r a a' → s (φ a) (φ a')) {t₁ t₂ : RoseTree α}
    (h : UnorderedTreeEmbed r t₁ t₂) :
    UnorderedTreeEmbed s (t₁.map φ) (t₂.map φ) := by
  induction h with
  | @subtree t₁ c a₂ cs₂ hc _ ih =>
    rw [RoseTree.map_node]
    exact .subtree (List.mem_map.mpr ⟨c, hc, rfl⟩) ih
  | @branch a₁ a₂ cs₁ cs₂ hr e _ ih =>
    rw [RoseTree.map_node, RoseTree.map_node]
    refine .branch (hφ hr) (finCastEmb (List.length_map _).symm (List.length_map _).symm e)
      fun i ↦ ?_
    simpa [finCastEmb_apply] using ih (Fin.cast (List.length_map _) i)

/-- Functoriality of `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed` under
`Order.RoseTree.map`. -/
theorem UnorderedRootTreeEmbed.map {r : α → α → Prop} {s : β → β → Prop} {φ : α → β}
    (hφ : ∀ ⦃a a' : α⦄, r a a' → s (φ a) (φ a')) {t₁ t₂ : RoseTree α}
    (h : UnorderedRootTreeEmbed r t₁ t₂) :
    UnorderedRootTreeEmbed s (t₁.map φ) (t₂.map φ) := by
  rw [unorderedRootTreeEmbed_iff_injectiveWordDom] at h ⊢
  rw [RoseTree.label_map, RoseTree.label_map, RoseTree.children_map, RoseTree.children_map]
  exact ⟨hφ h.1, h.2.map fun _ _ hte ↦ hte.map hφ⟩

/-- Reflection of `PaperLib.Order.WellFounded.UnorderedTreeEmbed` along a relational embedding
`e : r ↪r s`. -/
@[grind =]
theorem unorderedTreeEmbed_map_iff {r : α → α → Prop} {s : β → β → Prop}
    (e : r ↪r s) {t₁ t₂ : RoseTree α} :
    UnorderedTreeEmbed s (t₁.map e) (t₂.map e) ↔ UnorderedTreeEmbed r t₁ t₂ := by
  refine ⟨?_, fun h ↦ h.map fun _ _ hr ↦ e.map_rel_iff.mpr hr⟩
  intro h
  induction t₂ using RoseTree.induction_on generalizing t₁ with
  | node a₂ cs₂ ih₂ =>
    rw [unorderedTreeEmbed_iff, unorderedRootTreeEmbed_iff_injectiveWordDom,
      RoseTree.label_map, RoseTree.label_map, RoseTree.children_map, RoseTree.children_map,
      RoseTree.label_node, RoseTree.children_node] at h
    rcases h with ⟨hr, hdom⟩ | ⟨c', hc', hsub⟩
    · rw [e.map_rel_iff] at hr
      obtain ⟨emb, hemb⟩ := injectiveWordDom_iff.mp hdom
      let emb' := finCastEmb (List.length_map _) (List.length_map _) emb
      refine unorderedTreeEmbed_iff.mpr (Or.inl ?_)
      rw [unorderedRootTreeEmbed_iff_injectiveWordDom, RoseTree.label_node, RoseTree.children_node]
      refine ⟨hr, injectiveWordDom_iff.mpr ⟨emb', fun i ↦ ?_⟩⟩
      have hci := hemb (Fin.cast (List.length_map _).symm i)
      simp only [List.get_eq_getElem, List.getElem_map] at hci
      exact ih₂ cs₂[(emb' i).val] (List.getElem_mem _) hci
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact .subtree hc (ih₂ c hc hsub)

/-- Reflection of `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed` along a relational embedding
`e : r ↪r s`. -/
@[grind =]
theorem unorderedRootTreeEmbed_map_iff {r : α → α → Prop} {s : β → β → Prop}
    (e : r ↪r s) {t₁ t₂ : RoseTree α} :
    UnorderedRootTreeEmbed s (t₁.map e) (t₂.map e) ↔ UnorderedRootTreeEmbed r t₁ t₂ := by
  refine ⟨?_, fun h ↦ h.map fun _ _ hr ↦ e.map_rel_iff.mpr hr⟩
  intro h
  rw [unorderedRootTreeEmbed_iff_injectiveWordDom] at h ⊢
  rw [RoseTree.label_map, RoseTree.label_map, RoseTree.children_map, RoseTree.children_map,
    e.map_rel_iff] at h
  obtain ⟨hr, hdom⟩ := h
  obtain ⟨emb, hemb⟩ := injectiveWordDom_iff.mp hdom
  let emb' := finCastEmb (List.length_map _) (List.length_map _) emb
  refine ⟨hr, injectiveWordDom_iff.mpr ⟨emb', fun i ↦ ?_⟩⟩
  have hci := hemb (Fin.cast (List.length_map _).symm i)
  simp only [List.get_eq_getElem, List.getElem_map] at hci
  exact (unorderedTreeEmbed_map_iff e).mp hci

/-- Reflexivity of `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed` for a reflexive label
relation. -/
theorem UnorderedRootTreeEmbed.refl {r : α → α → Prop} [Std.Refl r] (t : RoseTree α) :
    UnorderedRootTreeEmbed r t t := by
  induction t using RoseTree.induction_on with
  | node a cs ih =>
    refine ⟨refl_of r a, Function.Embedding.refl _, fun i ↦ ?_⟩
    exact (ih cs[i] (List.getElem_mem _)).unorderedTreeEmbed

/-- `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed r` is reflexive whenever `r` is reflexive. -/
instance instStdReflUnorderedRootTreeEmbed {r : α → α → Prop} [Std.Refl r] :
    Std.Refl (UnorderedRootTreeEmbed r) :=
  ⟨UnorderedRootTreeEmbed.refl⟩

/-- Reflexivity of `PaperLib.Order.WellFounded.UnorderedTreeEmbed` for a reflexive label relation.
-/
theorem UnorderedTreeEmbed.refl {r : α → α → Prop} [Std.Refl r] (t : RoseTree α) :
    UnorderedTreeEmbed r t t :=
  (UnorderedRootTreeEmbed.refl t).unorderedTreeEmbed

/-- `PaperLib.Order.WellFounded.UnorderedTreeEmbed r` is reflexive whenever `r` is reflexive. -/
instance instStdReflUnorderedTreeEmbed {r : α → α → Prop} [Std.Refl r] :
    Std.Refl (UnorderedTreeEmbed r) :=
  ⟨UnorderedTreeEmbed.refl⟩

/-- Transitivity of `PaperLib.Order.WellFounded.UnorderedTreeEmbed` for a transitive label
relation. -/
theorem UnorderedTreeEmbed.trans {r : α → α → Prop} [IsTrans α r]
    {t₁ t₂ t₃ : RoseTree α}
    (h₁₂ : UnorderedTreeEmbed r t₁ t₂) (h₂₃ : UnorderedTreeEmbed r t₂ t₃) :
    UnorderedTreeEmbed r t₁ t₃ := by
  induction h₂₃ generalizing t₁ with
  | subtree hc _ ih => exact .subtree hc (ih h₁₂)
  | @branch a₂ a₃ cs₂ cs₃ hr₂₃ e₂₃ _ ih =>
    cases h₁₂ with
    | @subtree _ c _ _ hc₁₂ h₁c =>
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc₁₂
      exact .subtree (List.getElem_mem (e₂₃ ⟨k, hk⟩).isLt) (ih ⟨k, hk⟩ h₁c)
    | @branch a₁ _ cs₁ _ hr₁₂ e₁₂ h₁₂' =>
      exact .branch (_root_.trans hr₁₂ hr₂₃) (e₁₂.trans e₂₃) fun i ↦ ih (e₁₂ i) (h₁₂' i)

/-- `PaperLib.Order.WellFounded.UnorderedTreeEmbed r` is transitive whenever `r` is transitive. -/
instance instIsTransUnorderedTreeEmbed {r : α → α → Prop} [IsTrans α r] :
    IsTrans (RoseTree α) (UnorderedTreeEmbed r) :=
  ⟨fun _ _ _ h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- `PaperLib.Order.WellFounded.UnorderedTreeEmbed r` is a preorder whenever `r` is a preorder. -/
instance instIsPreorderUnorderedTreeEmbed {r : α → α → Prop} [IsPreorder α r] :
    IsPreorder (RoseTree α) (UnorderedTreeEmbed r) where

/-- Transitivity of `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed` for a transitive label
relation. -/
theorem UnorderedRootTreeEmbed.trans {r : α → α → Prop} [IsTrans α r]
    {t₁ t₂ t₃ : RoseTree α}
    (h₁₂ : UnorderedRootTreeEmbed r t₁ t₂) (h₂₃ : UnorderedRootTreeEmbed r t₂ t₃) :
    UnorderedRootTreeEmbed r t₁ t₃ := by
  obtain ⟨hr₁₂, e₁₂, hch₁₂⟩ := h₁₂
  obtain ⟨hr₂₃, e₂₃, hch₂₃⟩ := h₂₃
  exact ⟨_root_.trans hr₁₂ hr₂₃, e₁₂.trans e₂₃, fun i ↦ (hch₁₂ i).trans (hch₂₃ (e₁₂ i))⟩

/-- `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed r` is transitive whenever `r` is
transitive. -/
instance instIsTransUnorderedRootTreeEmbed {r : α → α → Prop} [IsTrans α r] :
    IsTrans (RoseTree α) (UnorderedRootTreeEmbed r) :=
  ⟨fun _ _ _ h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed r` is a preorder whenever `r` is a
preorder. -/
instance instIsPreorderUnorderedRootTreeEmbed {r : α → α → Prop} [IsPreorder α r] :
    IsPreorder (RoseTree α) (UnorderedRootTreeEmbed r) where

/-- Every ordered homeomorphic tree embedding induces an unordered homeomorphic tree embedding. -/
theorem UnorderedTreeEmbed.of_treeEmbed {r : α → α → Prop} {t₁ t₂ : RoseTree α}
    (h : TreeEmbed r t₁ t₂) : UnorderedTreeEmbed r t₁ t₂ := by
  induction t₂ using RoseTree.induction_on generalizing t₁ with
  | node a₂ cs₂ ih =>
    rw [treeEmbed_node_right_iff] at h
    rcases h with ⟨hr, hdom⟩ | ⟨c, hc, hsub⟩
    · obtain ⟨e, he⟩ := injectiveWordDom_iff.mp hdom.injectiveWordDom
      rcases t₁ with ⟨a₁, cs₁⟩
      refine .branch hr e fun i ↦ ?_
      have hte : TreeEmbed r cs₁[i] cs₂[e i] := by
        simpa [List.get_eq_getElem] using he i
      exact ih cs₂[e i] (List.getElem_mem _) hte
    · exact .subtree hc (ih c hc hsub)

/-- Every ordered root-preserving tree embedding induces an unordered root-preserving tree
embedding. -/
theorem UnorderedRootTreeEmbed.of_rootTreeEmbed {r : α → α → Prop} {t₁ t₂ : RoseTree α}
    (h : RootTreeEmbed r t₁ t₂) : UnorderedRootTreeEmbed r t₁ t₂ := by
  obtain ⟨hr, hdom⟩ := rootTreeEmbed_iff.mp h
  have hdom' := hdom.mono fun _ _ hte ↦ UnorderedTreeEmbed.of_treeEmbed hte
  exact unorderedRootTreeEmbed_iff_injectiveWordDom.mpr ⟨hr, hdom'.injectiveWordDom⟩

/-- **Nash–Williams minimal-bad-sequence characterization on finite rose trees**: if `f` is a
size-minimal bad sequence for `PaperLib.Order.WellFounded.UnorderedTreeEmbed r`, then the
collection of all immediate children of trees in `f` is well-quasi-ordered under
`UnorderedTreeEmbed r`. -/
theorem nashWilliams_minimalBadSeq_children_wqo {r : α → α → Prop} {f : ℕ → RoseTree α}
    (hbad : IsBadSeq (UnorderedTreeEmbed r) f)
    (hmin : ∀ (n : ℕ) (h : ℕ → RoseTree α),
      (∀ k < n, h k = f k) → (h n).size < (f n).size → ¬ IsBadSeq (UnorderedTreeEmbed r) h) :
    WellQuasiOrdered (fun x y : {c : RoseTree α // ∃ n : ℕ, c ∈ (f n).children} ↦
      UnorderedTreeEmbed r x.1 y.1) := by
  rw [wellQuasiOrdered_iff_not_exists_isBadSeq]
  rintro ⟨g, hg⟩
  -- Step 1: Choose the earliest `n₀` for which some `g i₀` is a child of `f n₀`.
  have hidx : ∃ n : ℕ, (∃ i : ℕ, (g i).1 ∈ (f n).children) ∧
      ∀ m < n, ¬ ∃ i : ℕ, (g i).1 ∈ (f m).children := by
    classical
    let P : ℕ → Prop := fun n ↦ ∃ i : ℕ, (g i).1 ∈ (f n).children
    have hex : ∃ n, P n := by
      obtain ⟨n, hn⟩ := (g 0).2
      exact ⟨n, 0, hn⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  obtain ⟨n₀, ⟨i₀, hi₀⟩, hleast⟩ := hidx
  -- Step 2: Splice the tail `(g (i₀ + ·))` onto the prefix `f |_{< n₀}`, strictly reducing `size`.
  let h : ℕ → RoseTree α := fun k ↦ if k < n₀ then f k else (g (i₀ + (k - n₀))).1
  have hpref : ∀ k < n₀, h k = f k := fun k hk ↦ by simp [h, hk]
  have hsz : (h n₀).size < (f n₀).size := by
    have hidx0 : i₀ + (n₀ - n₀) = i₀ := by rw [Nat.sub_self, Nat.add_zero]
    have hhn₀ : h n₀ = (g i₀).1 := by simp only [h, lt_irrefl, ↓reduceIte, hidx0]
    rw [hhn₀]
    exact RoseTree.size_lt_of_mem_children hi₀
  -- Step 3: Minimality yields a good pair `p < q` in `h`, contradicting badness of `f` or `g`.
  refine hmin n₀ h hpref hsz ?_
  rw [isBadSeq_iff]
  intro p q hpq hembed
  by_cases hp : p < n₀
  · by_cases hq : q < n₀
    · simp only [h, hp, hq, ↓reduceIte] at hembed
      exact isBadSeq_iff.mp hbad hpq hembed
    · simp only [h, hp, hq, ↓reduceIte] at hembed
      obtain ⟨m, hm⟩ := (g (i₀ + (q - n₀))).2
      have hnm : n₀ ≤ m := by
        by_contra hlt
        exact hleast m (Nat.lt_of_not_ge hlt) ⟨i₀ + (q - n₀), hm⟩
      have hsub : UnorderedTreeEmbed r (f p) (f m) := by
        rw [← RoseTree.node_label_children (f m)]
        exact .subtree hm hembed
      exact isBadSeq_iff.mp hbad (by omega) hsub
  · have hq : ¬ q < n₀ := by omega
    simp only [h, hp, hq, ↓reduceIte] at hembed
    exact isBadSeq_iff.mp hg (by omega) hembed

/-- **Kruskal's Tree Theorem (bundled ordered and unordered homeomorphic embeddings)**: if `r` is
a well-quasi-order on `α`, then `Order.TreeEmbed r`, `Order.RootTreeEmbed r`,
`PaperLib.Order.WellFounded.UnorderedTreeEmbed r`, and
`PaperLib.Order.WellFounded.UnorderedRootTreeEmbed r` are all well-quasi-orders on
`Order.RoseTree α`. -/
theorem kruskalTreeTheorem_homeomorphicEmbed_wqo {r : α → α → Prop} (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (TreeEmbed r) ∧
      WellQuasiOrdered (RootTreeEmbed r) ∧
      WellQuasiOrdered (UnorderedTreeEmbed r) ∧
      WellQuasiOrdered (UnorderedRootTreeEmbed r) :=
  ⟨hr.treeEmbed, hr.rootTreeEmbed,
    hr.treeEmbed.mono fun _ _ h ↦ UnorderedTreeEmbed.of_treeEmbed h,
    hr.rootTreeEmbed.mono fun _ _ h ↦ UnorderedRootTreeEmbed.of_rootTreeEmbed h⟩

/-- Specialization of Kruskal's Tree Theorem to `[WellQuasiOrderedLE α]` types. -/
theorem kruskalTreeTheorem_wellQuasiOrderedLE [LE α] [WellQuasiOrderedLE α] :
    WellQuasiOrdered (TreeEmbed (· ≤ · : α → α → Prop)) ∧
      WellQuasiOrdered (RootTreeEmbed (· ≤ · : α → α → Prop)) ∧
      WellQuasiOrdered (UnorderedTreeEmbed (· ≤ · : α → α → Prop)) ∧
      WellQuasiOrdered (UnorderedRootTreeEmbed (· ≤ · : α → α → Prop)) :=
  kruskalTreeTheorem_homeomorphicEmbed_wqo WellQuasiOrderedLE.wqo

/-- Specialization of Kruskal's Tree Theorem to finite label alphabets under equality. -/
theorem kruskalTreeTheorem_finite_eq [Finite α] :
    WellQuasiOrdered (TreeEmbed (· = · : α → α → Prop)) ∧
      WellQuasiOrdered (RootTreeEmbed (· = · : α → α → Prop)) ∧
      WellQuasiOrdered (UnorderedTreeEmbed (· = · : α → α → Prop)) ∧
      WellQuasiOrdered (UnorderedRootTreeEmbed (· = · : α → α → Prop)) :=
  ⟨wellQuasiOrdered_treeEmbed_eq, wellQuasiOrdered_rootTreeEmbed_eq,
    wellQuasiOrdered_treeEmbed_eq.mono fun _ _ h ↦ UnorderedTreeEmbed.of_treeEmbed h,
    wellQuasiOrdered_rootTreeEmbed_eq.mono fun _ _ h ↦ UnorderedRootTreeEmbed.of_rootTreeEmbed h⟩

/-- Strict separation witness on `Order.RoseTree ℕ`: swapping two incomparable child leaves
preserves `PaperLib.Order.WellFounded.UnorderedRootTreeEmbed (· ≤ ·)` and
`PaperLib.Order.WellFounded.UnorderedTreeEmbed (· ≤ ·)`, whereas `Order.TreeEmbed (· ≤ ·)` fails. -/
theorem unorderedTreeEmbed_and_not_treeEmbed_nat :
    ∃ t₁ t₂ : RoseTree ℕ,
      UnorderedRootTreeEmbed (· ≤ ·) t₁ t₂ ∧
        UnorderedTreeEmbed (· ≤ ·) t₁ t₂ ∧
        ¬ TreeEmbed (· ≤ ·) t₁ t₂ := by
  let t₁ : RoseTree ℕ := .node 0 [.node 1 [], .node 0 []]
  let t₂ : RoseTree ℕ := .node 0 [.node 0 [], .node 1 []]
  have hroot : UnorderedRootTreeEmbed (· ≤ ·) t₁ t₂ := by
    refine ⟨le_rfl, (Equiv.swap (0 : Fin 2) 1).toEmbedding, fun i ↦ ?_⟩
    fin_cases i
    · exact .branch le_rfl (Function.Embedding.refl _) fun j ↦ Fin.elim0 j
    · exact .branch le_rfl (Function.Embedding.refl _) fun j ↦ Fin.elim0 j
  refine ⟨t₁, t₂, hroot, hroot.unorderedTreeEmbed, fun h ↦ ?_⟩
  rw [treeEmbed_node_right_iff] at h
  rcases h with ⟨_, hdom⟩ | ⟨c, hc, hsub⟩
  · have hf2 : List.Forall₂ (TreeEmbed (· ≤ ·)) t₁.children [.node 0 [], .node 1 []] :=
      hdom.forall₂_of_length_le (by simp [t₁])
    have h10 : TreeEmbed (· ≤ ·) (.node 1 []) (.node 0 []) := by
      simpa [t₁] using (List.forall₂_cons.mp hf2).1
    have hle : (1 : ℕ) ≤ 0 := (Order.treeEmbed_node_nil_right_iff.mp h10).1
    omega
  · have hsz₁ : t₁.size ≤ c.size := hsub.size_le
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [t₁, RoseTree.size_node] at hsz₁

/-- Strict separation between unordered embeddings and root-preserving unordered embeddings on
`Order.RoseTree ℕ`. -/
theorem unorderedTreeEmbed_and_not_unorderedRootTreeEmbed_nat :
    ∃ t₁ t₂ : RoseTree ℕ,
      UnorderedTreeEmbed (· ≤ ·) t₁ t₂ ∧ ¬ UnorderedRootTreeEmbed (· ≤ ·) t₁ t₂ := by
  refine ⟨.node 2 [], .node 0 [.node 2 []],
    .subtree (List.mem_cons_self ..) (UnorderedTreeEmbed.refl _), ?_⟩
  intro h
  have hle : (2 : ℕ) ≤ 0 := h.1
  omega

/-- Negative witness showing `PaperLib.Order.WellFounded.UnorderedTreeEmbed (· ≤ ·)` is
nontrivial and does not hold between arbitrary trees of `Order.RoseTree ℕ`. -/
theorem not_unorderedTreeEmbed_nat :
    ¬ UnorderedTreeEmbed (· ≤ · : ℕ → ℕ → Prop) (.node 1 [.node 0 []]) (.node 0 []) := by
  intro h
  have hsz := h.size_le
  simp [RoseTree.size_node] at hsz

end UnorderedKruskal

end PaperLib.Order.WellFounded
