module

public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.GroupTheory.Congruence.Defs

import Mathlib.Data.Finset.Max

/-!
# Algebraic Rewriting Theory for Associative-Commutative Monomials

Rewriting theory of associative-commutative (AC) monomials modeled as finite multisets
`Multiset C` over `C : Type u`, built on `PaperLib.Logic.ProofTheory.Rewriting`,
`Mathlib.Data.Multiset.DershowitzManna`, and `Mathlib.GroupTheory.Congruence.Defs` inside
`namespace TermRewriting`.

## Main declarations

* **Rules and congruences**: `TermRewriting.ACRule`, `TermRewriting.toEquations`,
  `TermRewriting.ACRewriteStep`, `TermRewriting.acCon`, `TermRewriting.acCon_eq_addConGen`,
  `TermRewriting.acRewriteStep_eqvGen_iff_congruence`.
* **Admissible orderings**: `TermRewriting.IsAdmissibleMonomialOrder`,
  `TermRewriting.IsConstantMinimalOrder`, `TermRewriting.IsOriented`,
  `TermRewriting.IsOriented.step_lt`, `TermRewriting.IsOriented.isTerminating`.
* **Concrete orderings**: `TermRewriting.pureLexLT`, `TermRewriting.pureLexLT_isAdmissible`,
  `TermRewriting.degLexLT`, `TermRewriting.degLexLT_isAdmissible`,
  `TermRewriting.degLexLT_isConstantMinimal`.
* **Critical pairs and interreduction**: `TermRewriting.acSuperposition`,
  `TermRewriting.acCriticalPair`, `TermRewriting.reduct_eq_add_acCriticalPair`,
  `TermRewriting.isLocallyConfluent_of_forall_acCriticalPair_joinable`,
  `TermRewriting.IsReducedACSystem`.
* **Witnesses**: `TermRewriting.exists_degLex_vs_pureLex_separation`,
  `TermRewriting.acCriticalPair_witness`, `TermRewriting.exists_isAdmissibleMonomialOrder_nat`,
  `TermRewriting.exists_isReducedACSystem_and_isTerminating`,
  `TermRewriting.exists_isReducedACSystem_and_not_isLocallyConfluent`.
-/

public section

namespace TermRewriting

universe u

section RulesAndRewriting

variable {C : Type u}

/-- An associative-commutative (AC) monomial rewrite rule `lhs ↦ rhs` over constants `C`. -/
@[ext] structure ACRule (C : Type u) where
  /-- Left-hand monomial of the AC rewrite rule. -/
  lhs : Multiset C
  /-- Right-hand monomial of the AC rewrite rule. -/
  rhs : Multiset C
  deriving DecidableEq

/-- Predicate asserting that both sides of an `ACRule` are nonempty multisets. -/
def ACRule.IsNonempty (r : ACRule C) : Prop := r.lhs ≠ 0 ∧ r.rhs ≠ 0

/-- Definitional expansion of `ACRule.IsNonempty`. -/
theorem ACRule.isNonempty_def (r : ACRule C) : r.IsNonempty = (r.lhs ≠ 0 ∧ r.rhs ≠ 0) := by rfl

/-- Characterization of `ACRule.IsNonempty`. -/
@[simp, grind =]
theorem ACRule.isNonempty_iff {r : ACRule C} : r.IsNonempty ↔ r.lhs ≠ 0 ∧ r.rhs ≠ 0 := by rfl

/-- View an AC rewrite rule `r` as an ordered pair `(r.lhs, r.rhs)` of monomials. -/
def ACRule.toPair (r : ACRule C) : Multiset C × Multiset C := (r.lhs, r.rhs)

/-- Definitional expansion of `ACRule.toPair`. -/
theorem ACRule.toPair_def : (ACRule.toPair (C := C)) = fun r ↦ (r.lhs, r.rhs) := by rfl

/-- Evaluation of `ACRule.toPair` on a rule `r`. -/
@[simp, grind =] theorem ACRule.toPair_apply (r : ACRule C) : r.toPair = (r.lhs, r.rhs) := by rfl

/-- First coordinate of `ACRule.toPair`. -/
theorem ACRule.toPair_fst (r : ACRule C) : r.toPair.1 = r.lhs := by rfl

/-- Second coordinate of `ACRule.toPair`. -/
theorem ACRule.toPair_snd (r : ACRule C) : r.toPair.2 = r.rhs := by rfl

/-- Injectivity of `ACRule.toPair`. -/
theorem ACRule.toPair_injective : Function.Injective (ACRule.toPair (C := C)) :=
  fun _ _ h ↦ ACRule.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The set of monomial equations `(r.lhs, r.rhs)` associated with a set `R` of AC rules. -/
def toEquations (R : Set (ACRule C)) : Set (Multiset C × Multiset C) := ACRule.toPair '' R

/-- Definitional expansion of `TermRewriting.toEquations`. -/
theorem toEquations_def : (toEquations (C := C)) = fun R ↦ ACRule.toPair '' R := by rfl

/-- Applied definitional expansion of `TermRewriting.toEquations`. -/
theorem toEquations_apply (R : Set (ACRule C)) : toEquations R = ACRule.toPair '' R := by rfl

/-- Membership characterization for `TermRewriting.toEquations`. -/
@[simp, grind =] theorem mem_toEquations_iff {R : Set (ACRule C)} {p : Multiset C × Multiset C} :
    p ∈ toEquations R ↔ ∃ r ∈ R, r.lhs = p.1 ∧ r.rhs = p.2 := by
  simp only [toEquations_apply, Set.mem_image, ACRule.toPair_apply]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Prod.ext_iff

/-- One-step AC monomial rewriting `m →_R n`: `m = k + r.lhs` and `n = k + r.rhs` for some
`r ∈ R` and context `k : Multiset C`. -/
def ACRewriteStep (R : Set (ACRule C)) (m n : Multiset C) : Prop :=
  ∃ r ∈ R, ∃ k : Multiset C, m = k + r.lhs ∧ n = k + r.rhs

/-- Definitional expansion of `TermRewriting.ACRewriteStep`. -/
theorem acRewriteStep_def (R : Set (ACRule C)) (m n : Multiset C) :
    ACRewriteStep R m n = (∃ r ∈ R, ∃ k : Multiset C, m = k + r.lhs ∧ n = k + r.rhs) := by rfl

/-- Characterization of `TermRewriting.ACRewriteStep`. -/
@[simp, grind =] theorem acRewriteStep_iff {R : Set (ACRule C)} {m n : Multiset C} :
    ACRewriteStep R m n ↔ ∃ r ∈ R, ∃ k : Multiset C, m = k + r.lhs ∧ n = k + r.rhs := by rfl

/-- Characterization of `ACRewriteStep` via multiset inclusion and subtraction. -/
theorem acRewriteStep_iff_sub [DecidableEq C] {R : Set (ACRule C)} {m n : Multiset C} :
    ACRewriteStep R m n ↔ ∃ r ∈ R, r.lhs ≤ m ∧ n = (m - r.lhs) + r.rhs := by
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, rfl, rfl⟩; exact ⟨Multiset.le_add_left _ _, by rw [Multiset.add_sub_cancel_right]⟩
  · rintro ⟨hle, rfl⟩; exact ⟨m - r.lhs, (Multiset.sub_add_cancel hle).symm, rfl⟩

/-- Applying a rule `r ∈ R` at the empty context yields `ACRewriteStep R r.lhs r.rhs`. -/
theorem ACRewriteStep.of_rule {R : Set (ACRule C)} {r : ACRule C} (hr : r ∈ R) :
    ACRewriteStep R r.lhs r.rhs :=
  ⟨r, hr, 0, (Multiset.zero_add _).symm, (Multiset.zero_add _).symm⟩

/-- Applying a rule `r ∈ R` matching `r.lhs ≤ m` rewrites `m` to `(m - r.lhs) + r.rhs`. -/
theorem ACRewriteStep.of_sub [DecidableEq C] {R : Set (ACRule C)} {r : ACRule C} (hr : r ∈ R)
    {m : Multiset C} (hle : r.lhs ≤ m) : ACRewriteStep R m ((m - r.lhs) + r.rhs) :=
  acRewriteStep_iff_sub.mpr ⟨r, hr, hle, rfl⟩

/-- Monotonicity of `ACRewriteStep` with respect to rule-set inclusion. -/
theorem ACRewriteStep.mono {R S : Set (ACRule C)} (hRS : R ⊆ S) {m n : Multiset C}
    (h : ACRewriteStep R m n) : ACRewriteStep S m n :=
  let ⟨r, hr, k, hm, hn⟩ := h; ⟨r, hRS hr, k, hm, hn⟩

/-- No one-step AC rewrites are possible under the empty rule set. -/
theorem acRewriteStep_empty (m n : Multiset C) :
    ¬ ACRewriteStep (∅ : Set (ACRule C)) m n := by rintro ⟨_, h, _⟩; exact h

/-- Union of rule sets yields the disjunction of one-step AC rewrite relations. -/
theorem acRewriteStep_union_iff (R S : Set (ACRule C)) (m n : Multiset C) :
    ACRewriteStep (R ∪ S) m n ↔ ACRewriteStep R m n ∨ ACRewriteStep S m n := by
  simp only [acRewriteStep_iff, Set.mem_union]
  exact ⟨fun ⟨r, hr, h⟩ ↦ hr.elim (fun h₁ ↦ .inl ⟨r, h₁, h⟩) (fun h₂ ↦ .inr ⟨r, h₂, h⟩),
    fun h ↦ h.elim (fun ⟨r, h₁, h⟩ ↦ ⟨r, .inl h₁, h⟩) (fun ⟨r, h₂, h⟩ ↦ ⟨r, .inr h₂, h⟩)⟩

/-- Right-context compatibility of one-step AC rewriting under multiset addition. -/
theorem ACRewriteStep.add_right {R : Set (ACRule C)} {m n k : Multiset C}
    (h : ACRewriteStep R m n) : ACRewriteStep R (m + k) (n + k) :=
  let ⟨r, hr, c, hm, hn⟩ := h
  ⟨r, hr, c + k, by rw [hm, add_right_comm], by rw [hn, add_right_comm]⟩

/-- Left-context compatibility of one-step AC rewriting under multiset addition. -/
theorem ACRewriteStep.add_left {R : Set (ACRule C)} {m n k : Multiset C}
    (h : ACRewriteStep R m n) : ACRewriteStep R (k + m) (k + n) := by
  rw [add_comm k m, add_comm k n]; exact h.add_right

/-- Right-context compatibility of multi-step AC rewriting (`Relation.ReflTransGen`). -/
theorem acRewriteStep_reflTransGen_add_right {R : Set (ACRule C)} {m n k : Multiset C}
    (h : Relation.ReflTransGen (ACRewriteStep R) m n) :
    Relation.ReflTransGen (ACRewriteStep R) (m + k) (n + k) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail hs.add_right

/-- Left-context compatibility of multi-step AC rewriting (`Relation.ReflTransGen`). -/
theorem acRewriteStep_reflTransGen_add_left {R : Set (ACRule C)} {m n k : Multiset C}
    (h : Relation.ReflTransGen (ACRewriteStep R) m n) :
    Relation.ReflTransGen (ACRewriteStep R) (k + m) (k + n) := by
  rw [add_comm k m, add_comm k n]; exact acRewriteStep_reflTransGen_add_right h

/-- Right-context compatibility of joinability (`Relation.Joinable`) under AC rewriting. -/
theorem acRewriteStep_joinable_add_right {R : Set (ACRule C)} {m n k : Multiset C}
    (h : Relation.Joinable (ACRewriteStep R) m n) :
    Relation.Joinable (ACRewriteStep R) (m + k) (n + k) :=
  let ⟨d, h₁, h₂⟩ := h
  ⟨d + k, acRewriteStep_reflTransGen_add_right h₁, acRewriteStep_reflTransGen_add_right h₂⟩

/-- Left-context compatibility of joinability (`Relation.Joinable`) under AC rewriting. -/
theorem acRewriteStep_joinable_add_left {R : Set (ACRule C)} {m n k : Multiset C}
    (h : Relation.Joinable (ACRewriteStep R) m n) :
    Relation.Joinable (ACRewriteStep R) (k + m) (k + n) :=
  let ⟨d, h₁, h₂⟩ := h
  ⟨k + d, acRewriteStep_reflTransGen_add_left h₁, acRewriteStep_reflTransGen_add_left h₂⟩

/-- Right-context compatibility of conversion (`Relation.EqvGen`) under AC rewriting. -/
theorem acRewriteStep_eqvGen_add_right {R : Set (ACRule C)} {m n k : Multiset C}
    (h : Relation.EqvGen (ACRewriteStep R) m n) :
    Relation.EqvGen (ACRewriteStep R) (m + k) (n + k) :=
  h.rec (fun _ _ hs ↦ .rel _ _ hs.add_right) (fun _ ↦ .refl _)
    (fun _ _ _ ih ↦ ih.symm _ _) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans _ _ _ ih₂)

/-- Left-context compatibility of conversion (`Relation.EqvGen`) under AC rewriting. -/
theorem acRewriteStep_eqvGen_add_left {R : Set (ACRule C)} {m n k : Multiset C}
    (h : Relation.EqvGen (ACRewriteStep R) m n) :
    Relation.EqvGen (ACRewriteStep R) (k + m) (k + n) := by
  rw [add_comm k m, add_comm k n]; exact acRewriteStep_eqvGen_add_right h

/-- Full additive compatibility of conversion (`Relation.EqvGen`) under AC rewriting. -/
theorem acRewriteStep_eqvGen_add {R : Set (ACRule C)} {m₁ n₁ m₂ n₂ : Multiset C}
    (h₁ : Relation.EqvGen (ACRewriteStep R) m₁ n₁)
    (h₂ : Relation.EqvGen (ACRewriteStep R) m₂ n₂) :
    Relation.EqvGen (ACRewriteStep R) (m₁ + m₂) (n₁ + n₂) :=
  (acRewriteStep_eqvGen_add_right h₁).trans _ _ _ (acRewriteStep_eqvGen_add_left h₂)

/-- The additive congruence on `Multiset C` induced by AC conversion. -/
def acCon (R : Set (ACRule C)) : AddCon (Multiset C) where
  r := Relation.EqvGen (ACRewriteStep R)
  iseqv := Relation.EqvGen.is_equivalence _
  add' := acRewriteStep_eqvGen_add

/-- Definitional identification of the underlying relation of `TermRewriting.acCon R`. -/
theorem acCon_def (R : Set (ACRule C)) :
    (acCon R : Multiset C → Multiset C → Prop) = Relation.EqvGen (ACRewriteStep R) := by rfl

/-- Characterization of `TermRewriting.acCon R m n` as AC conversion. -/
@[simp, grind =] theorem acCon_apply (R : Set (ACRule C)) (m n : Multiset C) :
    acCon R m n ↔ Relation.EqvGen (ACRewriteStep R) m n := by rfl

/-- `TermRewriting.acCon R` equals the smallest additive congruence `addConGen` generated by
`toEquations R`. -/
theorem acCon_eq_addConGen (R : Set (ACRule C)) :
    acCon R = addConGen fun m n ↦ (m, n) ∈ toEquations R := by
  refine AddCon.ext fun m n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hs => rcases hs with ⟨r, hr, k, rfl, rfl⟩
                    exact .add (.refl k) (.of _ _ (mem_toEquations_iff.mpr ⟨r, hr, rfl, rfl⟩))
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · induction h with
    | of _ _ h =>
      rcases mem_toEquations_iff.mp h with ⟨r, hr, rfl, rfl⟩; exact .rel _ _ (.of_rule hr)
    | refl x => exact .refl x
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    | add _ _ ih₁ ih₂ => exact acRewriteStep_eqvGen_add ih₁ ih₂

/-- AC conversion `Relation.EqvGen (ACRewriteStep R)` coincides with the smallest additive
congruence on `Multiset C` generated by `toEquations R`. -/
theorem acRewriteStep_eqvGen_iff_congruence {R : Set (ACRule C)} {m n : Multiset C} :
    Relation.EqvGen (ACRewriteStep R) m n ↔
      addConGen (fun a b ↦ (a, b) ∈ toEquations R) m n := by
  rw [← acCon_apply R m n, acCon_eq_addConGen]

end RulesAndRewriting

section AdmissibleOrders

variable {C : Type u}

/-- A binary relation `lt` on `Multiset C` is an *admissible monomial order* if it is a strict
total well-founded order containing proper submultiset inclusion (`a < b → lt a b`) and compatible
with multiset addition (`lt a b → lt (a + c) (b + c)`). -/
structure IsAdmissibleMonomialOrder (lt : Multiset C → Multiset C → Prop) : Prop where
  /-- Irreflexivity of the strict order `lt`. -/
  irrefl : ∀ m : Multiset C, ¬ lt m m
  /-- Transitivity of `lt`. -/
  trans : ∀ {a b c : Multiset C}, lt a b → lt b c → lt a c
  /-- Trichotomy (totality) of `lt`. -/
  trichotomous : ∀ a b : Multiset C, lt a b ∨ a = b ∨ lt b a
  /-- Well-foundedness of `lt`. -/
  wf : WellFounded lt
  /-- Submultiset compatibility: proper submultisets are strictly smaller under `lt`. -/
  submultiset_lt : ∀ {a b : Multiset C}, a < b → lt a b
  /-- Additive compatibility (monotonicity under multiset addition). -/
  add_lt_add_right : ∀ {a b : Multiset C} (c : Multiset C), lt a b → lt (a + c) (b + c)

/-- Asymmetry of an admissible monomial order. -/
theorem IsAdmissibleMonomialOrder.asymm {lt : Multiset C → Multiset C → Prop}
    (h : IsAdmissibleMonomialOrder lt) {a b : Multiset C} (hab : lt a b) : ¬ lt b a :=
  fun hba ↦ h.irrefl a (h.trans hab hba)

/-- Distinctness of comparable elements in an admissible monomial order. -/
theorem IsAdmissibleMonomialOrder.ne_of_lt {lt : Multiset C → Multiset C → Prop}
    (h : IsAdmissibleMonomialOrder lt) {a b : Multiset C} (hab : lt a b) : a ≠ b :=
  fun heq ↦ h.irrefl a (heq ▸ hab)

/-- Left additive compatibility of an admissible monomial order. -/
theorem IsAdmissibleMonomialOrder.add_lt_add_left {lt : Multiset C → Multiset C → Prop}
    (h : IsAdmissibleMonomialOrder lt) (c : Multiset C) {a b : Multiset C} (hab : lt a b) :
    lt (c + a) (c + b) := by rw [add_comm c a, add_comm c b]; exact h.add_lt_add_right c hab

/-- Joint additive compatibility of an admissible monomial order. -/
theorem IsAdmissibleMonomialOrder.add_lt_add {lt : Multiset C → Multiset C → Prop}
    (h : IsAdmissibleMonomialOrder lt) {a₁ b₁ a₂ b₂ : Multiset C}
    (h₁ : lt a₁ b₁) (h₂ : lt a₂ b₂) : lt (a₁ + a₂) (b₁ + b₂) :=
  h.trans (h.add_lt_add_right a₂ h₁) (h.add_lt_add_left b₁ h₂)

/-- Submultiset containment `a ≤ b` prevents `lt b a` under any admissible monomial order. -/
theorem IsAdmissibleMonomialOrder.not_lt_of_le {lt : Multiset C → Multiset C → Prop}
    (h : IsAdmissibleMonomialOrder lt) {a b : Multiset C} (hab : a ≤ b) : ¬ lt b a :=
  (eq_or_lt_of_le hab).elim (fun heq ↦ heq ▸ h.irrefl _) fun hlt ↦ h.asymm (h.submultiset_lt hlt)

/-- The empty multiset `0` is strictly below every nonempty multiset under `lt`. -/
theorem IsAdmissibleMonomialOrder.zero_lt {lt : Multiset C → Multiset C → Prop}
    (h : IsAdmissibleMonomialOrder lt) {m : Multiset C} (hm : m ≠ 0) : lt 0 m :=
  h.submultiset_lt (bot_lt_iff_ne_bot.mpr hm)

/-- No multiset is strictly below `0` under an admissible monomial order. -/
theorem IsAdmissibleMonomialOrder.not_lt_zero {lt : Multiset C → Multiset C → Prop}
    (h : IsAdmissibleMonomialOrder lt) (m : Multiset C) : ¬ lt m 0 :=
  h.not_lt_of_le (Multiset.zero_le m)

/-- A monomial ordering `lt` is *constant-minimal* if `{c} < m` whenever `1 < m.card`. -/
def IsConstantMinimalOrder (lt : Multiset C → Multiset C → Prop) : Prop :=
  ∀ (c : C) (m : Multiset C), 1 < m.card → lt {c} m

/-- Definitional expansion of `TermRewriting.IsConstantMinimalOrder`. -/
theorem isConstantMinimalOrder_def (lt : Multiset C → Multiset C → Prop) :
    IsConstantMinimalOrder lt = ∀ (c : C) (m : Multiset C), 1 < m.card → lt {c} m := by rfl

/-- Characterization of `TermRewriting.IsConstantMinimalOrder`. -/
@[simp, grind =] theorem isConstantMinimalOrder_iff {lt : Multiset C → Multiset C → Prop} :
    IsConstantMinimalOrder lt ↔ ∀ (c : C) (m : Multiset C), 1 < m.card → lt {c} m := by rfl

/-- A rule set `R` is *oriented* by `lt` if `lt r.rhs r.lhs` holds for every rule `r ∈ R`. -/
def IsOriented (lt : Multiset C → Multiset C → Prop) (R : Set (ACRule C)) : Prop :=
  ∀ r ∈ R, lt r.rhs r.lhs

/-- Definitional expansion of `TermRewriting.IsOriented`. -/
theorem isOriented_def (lt : Multiset C → Multiset C → Prop) (R : Set (ACRule C)) :
    IsOriented lt R = ∀ r ∈ R, lt r.rhs r.lhs := by rfl

/-- Characterization of `TermRewriting.IsOriented`. -/
@[simp, grind =] theorem isOriented_iff {lt : Multiset C → Multiset C → Prop}
    {R : Set (ACRule C)} : IsOriented lt R ↔ ∀ r ∈ R, lt r.rhs r.lhs := by rfl

/-- Orientation is antitonic in the rule set. -/
theorem IsOriented.mono {lt : Multiset C → Multiset C → Prop} {R S : Set (ACRule C)}
    (hSR : S ⊆ R) (hR : IsOriented lt R) : IsOriented lt S := fun r hr ↦ hR r (hSR hr)

/-- Every one-step rewrite in an oriented system strictly decreases the monomial under `lt`. -/
theorem IsOriented.step_lt {lt : Multiset C → Multiset C → Prop} {R : Set (ACRule C)}
    (hmo : IsAdmissibleMonomialOrder lt) (hR : IsOriented lt R) {m n : Multiset C}
    (hstep : ACRewriteStep R m n) : lt n m := by
  rcases hstep with ⟨r, hr, k, rfl, rfl⟩; exact hmo.add_lt_add_left k (hR r hr)

/-- Multi-step AC rewriting under an oriented system strictly decreases or preserves `m`. -/
theorem IsOriented.reflTransGen_lt_or_eq {lt : Multiset C → Multiset C → Prop}
    {R : Set (ACRule C)} (hmo : IsAdmissibleMonomialOrder lt) (hR : IsOriented lt R)
    {m n : Multiset C} (hsteps : Relation.ReflTransGen (ACRewriteStep R) m n) :
    lt n m ∨ n = m :=
  hsteps.rec (.inr rfl) fun _ hs ih ↦
    have h := hR.step_lt hmo hs; .inl (ih.elim (hmo.trans h) (· ▸ h))

/-- Every AC system oriented by an admissible monomial order is strongly normalizing. -/
theorem IsOriented.isTerminating {lt : Multiset C → Multiset C → Prop} {R : Set (ACRule C)}
    (hmo : IsAdmissibleMonomialOrder lt) (hR : IsOriented lt R) :
    Relation.IsTerminating (ACRewriteStep R) :=
  Subrelation.wf (fun {_ _} hstep ↦ hR.step_lt hmo hstep) hmo.wf

/-- Every rule in an oriented AC system has a nonempty left-hand side. -/
theorem IsOriented.nonempty_lhs_of_mem {lt : Multiset C → Multiset C → Prop} {R : Set (ACRule C)}
    (hmo : IsAdmissibleMonomialOrder lt) (hR : IsOriented lt R) {r : ACRule C} (hr : r ∈ R) :
    r.lhs ≠ 0 := fun hzero ↦ hmo.not_lt_zero r.rhs (hzero ▸ hR r hr)

/-- No monomial rewrites to itself in one step under an oriented AC system. -/
theorem IsOriented.not_refl_step {lt : Multiset C → Multiset C → Prop} {R : Set (ACRule C)}
    (hmo : IsAdmissibleMonomialOrder lt) (hR : IsOriented lt R) (m : Multiset C) :
    ¬ ACRewriteStep R m m := fun hstep ↦ hmo.irrefl m (hR.step_lt hmo hstep)

end AdmissibleOrders

section ConcreteOrders

variable {C : Type u} [LinearOrder C]

/-- Pure multiset lexicographic ordering `pureLexLT b a`: some `c ∈ a - b` exceeds all
`d ∈ b - a`. -/
def pureLexLT (b a : Multiset C) : Prop := ∃ c ∈ a - b, ∀ d ∈ b - a, d < c

/-- Definitional expansion of `TermRewriting.pureLexLT`. -/
theorem pureLexLT_def (b a : Multiset C) :
    pureLexLT b a = (∃ c ∈ a - b, ∀ d ∈ b - a, d < c) := by rfl

/-- Characterization of `TermRewriting.pureLexLT`. -/
@[simp, grind =] theorem pureLexLT_iff {b a : Multiset C} :
    pureLexLT b a ↔ ∃ c ∈ a - b, ∀ d ∈ b - a, d < c := by rfl

/-- Exact equivalence between `TermRewriting.pureLexLT` and Mathlib's Dershowitz–Manna
multiset order `Multiset.IsDershowitzMannaLT` over any `LinearOrder`. -/
theorem pureLexLT_iff_isDershowitzMannaLT (b a : Multiset C) :
    pureLexLT b a ↔ Multiset.IsDershowitzMannaLT b a := by
  constructor
  · rintro ⟨c, hc, hmax⟩
    exact ⟨a ∩ b, b - a, a - b, Multiset.ne_zero_iff_exists_mem.mpr ⟨c, hc⟩,
      by rw [add_comm, Multiset.inter_comm, Multiset.sub_add_inter],
      by rw [add_comm, Multiset.sub_add_inter], fun y hy ↦ ⟨c, hc, hmax y hy⟩⟩
  · rintro ⟨X, Y, Z, hZne, hb, ha, hYZ⟩
    have hZfin : Z.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hZne
    let c := Z.toFinset.max' hZfin
    have hcZ : c ∈ Z := Multiset.mem_toFinset.mp (Finset.max'_mem Z.toFinset hZfin)
    have hle : ∀ z ∈ Z, z ≤ c := fun z hz ↦ Finset.le_max' _ z (Multiset.mem_toFinset.mpr hz)
    have hcY : c ∉ Y := fun hm ↦
      let ⟨z, hz, hcz⟩ := hYZ c hm; absurd hcz (not_lt_of_ge (hle z hz))
    refine ⟨c, Multiset.mem_sub.mpr (by
      rw [ha, hb, Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero_of_notMem hcY,
        add_zero]; exact Nat.lt_add_of_pos_right (Multiset.count_pos.mpr hcZ)), fun d hd ↦ ?_⟩
    rw [Multiset.mem_sub, ha, hb, Multiset.count_add, Multiset.count_add] at hd
    obtain ⟨z, hz, hdz⟩ := hYZ d (Multiset.count_pos.mp (by omega))
    exact lt_of_lt_of_le hdz (hle z hz)

/-- Irreflexivity of `TermRewriting.pureLexLT`. -/
theorem pureLexLT_irrefl (m : Multiset C) : ¬ pureLexLT m m := by
  rintro ⟨c, hc, _⟩; rw [Multiset.mem_sub] at hc; exact Nat.lt_irrefl _ hc

/-- Transitivity of `TermRewriting.pureLexLT`. -/
theorem pureLexLT_trans {a b c : Multiset C} (hab : pureLexLT a b) (hbc : pureLexLT b c) :
    pureLexLT a c :=
  (pureLexLT_iff_isDershowitzMannaLT a c).mpr
    (((pureLexLT_iff_isDershowitzMannaLT a b).mp hab).trans
      ((pureLexLT_iff_isDershowitzMannaLT b c).mp hbc))

/-- Asymmetry of `TermRewriting.pureLexLT`. -/
theorem pureLexLT_asymm {a b : Multiset C} (hab : pureLexLT a b) : ¬ pureLexLT b a :=
  fun hba ↦ pureLexLT_irrefl a (pureLexLT_trans hab hba)

/-- Trichotomy (totality) of `TermRewriting.pureLexLT`. -/
theorem pureLexLT_trichotomous (a b : Multiset C) : pureLexLT a b ∨ a = b ∨ pureLexLT b a := by
  by_cases hab : a = b
  · exact .inr (.inl hab)
  · by_cases hne : (a - b).toFinset.Nonempty ∨ (b - a).toFinset.Nonempty
    · have hS : ((a - b).toFinset ∪ (b - a).toFinset).Nonempty :=
        hne.elim (·.mono Finset.subset_union_left) (·.mono Finset.subset_union_right)
      set m := ((a - b).toFinset ∪ (b - a).toFinset).max' hS
      have hm : m ∈ (a - b).toFinset ∪ (b - a).toFinset := Finset.max'_mem _ hS
      have hle : ∀ d ∈ (a - b).toFinset ∪ (b - a).toFinset, d ≤ m := fun d ↦ Finset.le_max' _ d
      simp only [Finset.mem_union, Multiset.mem_toFinset] at hm
      rcases hm with hma | hmb
      · refine .inr (.inr ⟨m, hma, fun d hd ↦ lt_of_le_of_ne
          (hle d (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hd))) ?_⟩)
        rintro rfl; rw [Multiset.mem_sub] at hma hd; omega
      · refine .inl ⟨m, hmb, fun d hd ↦ lt_of_le_of_ne
          (hle d (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hd))) ?_⟩
        rintro rfl; rw [Multiset.mem_sub] at hd hmb; omega
    · simp only [not_or, Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at hne
      exfalso; apply hab; ext x
      have h1 := congrArg (Multiset.count x) hne.1; have h2 := congrArg (Multiset.count x) hne.2
      simp only [Multiset.count_sub, Multiset.count_zero] at h1 h2; omega

/-- Submultiset inclusion implies `TermRewriting.pureLexLT`. -/
theorem pureLexLT_submultiset_lt {a b : Multiset C} (hab : a < b) : pureLexLT a b := by
  have hz : a - b = 0 := Multiset.ext.mpr fun x ↦ by
    rw [Multiset.count_sub, Multiset.count_zero, Nat.sub_eq_zero_iff_le]
    exact Multiset.count_le_of_le x hab.le
  have hne : b - a ≠ 0 := fun hb ↦ hab.ne (Multiset.ext.mpr fun x ↦ by
    have h1 := congrArg (Multiset.count x) hz; have h2 := congrArg (Multiset.count x) hb
    simp only [Multiset.count_sub, Multiset.count_zero] at h1 h2; omega)
  obtain ⟨c, hc⟩ := Multiset.ne_zero_iff_exists_mem.mp hne
  exact ⟨c, hc, fun d hd ↦ absurd (hz ▸ hd) (Multiset.notMem_zero d)⟩

private lemma multiset_add_sub_add_right (a b c : Multiset C) : (a + c) - (b + c) = a - b := by
  ext x; simp only [Multiset.count_sub, Multiset.count_add]; omega

/-- Right additive compatibility of `TermRewriting.pureLexLT`. -/
theorem pureLexLT_add_lt_add_right {a b : Multiset C} (c : Multiset C) (h : pureLexLT a b) :
    pureLexLT (a + c) (b + c) := by simpa only [pureLexLT_iff, multiset_add_sub_add_right] using h

/-- Cancellation equivalence for right multiset addition under `TermRewriting.pureLexLT`. -/
theorem pureLexLT_add_iff_right (a b c : Multiset C) :
    pureLexLT (a + c) (b + c) ↔ pureLexLT a b := by
  simp only [pureLexLT_iff, multiset_add_sub_add_right]

/-- Comparison of singleton multisets under `TermRewriting.pureLexLT`. -/
theorem pureLexLT_singleton_iff (c d : C) : pureLexLT {c} {d} ↔ c < d := by
  constructor
  · rintro ⟨x, hx, hlt⟩
    obtain rfl := Multiset.mem_singleton.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    have hne : x ≠ c := by rintro rfl; rw [Multiset.mem_sub] at hx; exact Nat.lt_irrefl _ hx
    exact hlt c (Multiset.mem_sub.mpr (by
      rw [Multiset.count_singleton_self, Multiset.count_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]; exact Nat.zero_lt_one))
  · intro hcd
    refine ⟨d, Multiset.mem_sub.mpr (by
      rw [Multiset.count_singleton_self, Multiset.count_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hcd).symm]; exact Nat.zero_lt_one), ?_⟩
    exact fun _ hx ↦
      (Multiset.mem_singleton.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)) ▸ hcd

/-- Well-foundedness of `TermRewriting.pureLexLT` when `C` is well-founded under `<`. -/
theorem pureLexLT_wf [WellFoundedLT C] : WellFounded (pureLexLT (C := C)) :=
  (funext fun b ↦ funext fun a ↦ propext (pureLexLT_iff_isDershowitzMannaLT b a) :
    (pureLexLT (C := C)) = Multiset.IsDershowitzMannaLT) ▸
      Multiset.wellFounded_isDershowitzMannaLT

/-- `TermRewriting.pureLexLT` is an admissible monomial order whenever `[WellFoundedLT C]`. -/
theorem pureLexLT_isAdmissible [WellFoundedLT C] :
    IsAdmissibleMonomialOrder (pureLexLT (C := C)) where
  irrefl := pureLexLT_irrefl; trans := pureLexLT_trans; trichotomous := pureLexLT_trichotomous
  wf := pureLexLT_wf; submultiset_lt := pureLexLT_submultiset_lt
  add_lt_add_right := pureLexLT_add_lt_add_right

/-- Degree-lexicographic monomial ordering `degLexLT b a`: `b.card < a.card`, or equal
cardinality with `pureLexLT b a`. -/
def degLexLT (b a : Multiset C) : Prop :=
  b.card < a.card ∨ (b.card = a.card ∧ pureLexLT b a)

/-- Definitional expansion of `TermRewriting.degLexLT`. -/
theorem degLexLT_def (b a : Multiset C) :
    degLexLT b a = (b.card < a.card ∨ (b.card = a.card ∧ pureLexLT b a)) := by rfl

/-- Characterization of `TermRewriting.degLexLT`. -/
@[simp, grind =] theorem degLexLT_iff {b a : Multiset C} :
    degLexLT b a ↔ b.card < a.card ∨ (b.card = a.card ∧ pureLexLT b a) := by rfl

/-- Irreflexivity of `TermRewriting.degLexLT`. -/
theorem degLexLT_irrefl (m : Multiset C) : ¬ degLexLT m m := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact pureLexLT_irrefl m h

/-- Transitivity of `TermRewriting.degLexLT`. -/
theorem degLexLT_trans {a b c : Multiset C} (hab : degLexLT a b) (hbc : degLexLT b c) :
    degLexLT a c := by
  rcases hab with h₁ | ⟨e₁, l₁⟩ <;> rcases hbc with h₂ | ⟨e₂, l₂⟩
  · exact Or.inl (lt_trans h₁ h₂)
  · exact Or.inl (e₂ ▸ h₁)
  · exact Or.inl (e₁ ▸ h₂)
  · exact Or.inr ⟨e₁.trans e₂, pureLexLT_trans l₁ l₂⟩

/-- Asymmetry of `TermRewriting.degLexLT`. -/
theorem degLexLT_asymm {a b : Multiset C} (hab : degLexLT a b) : ¬ degLexLT b a :=
  fun hba ↦ degLexLT_irrefl a (degLexLT_trans hab hba)

/-- Trichotomy (totality) of `TermRewriting.degLexLT`. -/
theorem degLexLT_trichotomous (a b : Multiset C) : degLexLT a b ∨ a = b ∨ degLexLT b a := by
  rcases lt_trichotomy a.card b.card with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases pureLexLT_trichotomous a b with hl | rfl | hr
    · exact Or.inl (Or.inr ⟨heq, hl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hr⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Submultiset inclusion implies `TermRewriting.degLexLT`. -/
theorem degLexLT_submultiset_lt {a b : Multiset C} (hab : a < b) : degLexLT a b :=
  Or.inl (Multiset.card_lt_card hab)

/-- Right additive compatibility of `TermRewriting.degLexLT`. -/
theorem degLexLT_add_lt_add_right {a b : Multiset C} (c : Multiset C) (h : degLexLT a b) :
    degLexLT (a + c) (b + c) := by
  rcases h with hlt | ⟨heq, hl⟩
  · exact Or.inl (by simpa only [Multiset.card_add] using Nat.add_lt_add_right hlt c.card)
  · exact Or.inr ⟨by simp only [Multiset.card_add, heq], pureLexLT_add_lt_add_right c hl⟩

/-- Cancellation equivalence for right multiset addition under `TermRewriting.degLexLT`. -/
theorem degLexLT_add_iff_right (a b c : Multiset C) :
    degLexLT (a + c) (b + c) ↔ degLexLT a b := by
  simp only [degLexLT_iff, Multiset.card_add, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
    pureLexLT_add_iff_right]

/-- Comparison of singleton multisets under `TermRewriting.degLexLT`. -/
theorem degLexLT_singleton_iff (c d : C) : degLexLT {c} {d} ↔ c < d := by
  simp only [degLexLT_iff, Multiset.card_singleton, Nat.lt_irrefl, true_and, false_or,
    pureLexLT_singleton_iff]

/-- Well-foundedness of `TermRewriting.degLexLT` when `C` is well-founded under `<`. -/
theorem degLexLT_wf [WellFoundedLT C] : WellFounded (degLexLT (C := C)) := by
  have hmain : ∀ n : ℕ, ∀ a : Multiset C, a.card = n → Acc (degLexLT (C := C)) a := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro a ha
      refine pureLexLT_wf.induction (C := fun x ↦ x.card = n → Acc (degLexLT (C := C)) x)
        a (fun x ih hx ↦ Acc.intro x fun b hb ↦ hb.elim
          (fun hc ↦ ihn b.card (hx ▸ hc) b rfl) (fun ⟨hc, hp⟩ ↦ ih b hp (hc.trans hx))) ha
  exact WellFounded.intro fun a ↦ hmain a.card a rfl

/-- `TermRewriting.degLexLT` is an admissible monomial order whenever `[WellFoundedLT C]`. -/
theorem degLexLT_isAdmissible [WellFoundedLT C] :
    IsAdmissibleMonomialOrder (degLexLT (C := C)) where
  irrefl := degLexLT_irrefl; trans := degLexLT_trans; trichotomous := degLexLT_trichotomous
  wf := degLexLT_wf; submultiset_lt := degLexLT_submultiset_lt
  add_lt_add_right := degLexLT_add_lt_add_right

/-- `TermRewriting.degLexLT` is constant-minimal over every `LinearOrder C`. -/
theorem degLexLT_isConstantMinimal : IsConstantMinimalOrder (degLexLT (C := C)) := by
  intro c m hm; exact Or.inl (by simpa only [Multiset.card_singleton] using hm)

end ConcreteOrders

section SuperpositionsAndCriticalPairs

variable {C : Type u}

/-- The AC superposition of two rules `r₁` and `r₂` is the union `r₁.lhs ∪ r₂.lhs`. -/
def acSuperposition [DecidableEq C] (r₁ r₂ : ACRule C) : Multiset C := r₁.lhs ∪ r₂.lhs

/-- Definitional expansion of `TermRewriting.acSuperposition`. -/
theorem acSuperposition_def [DecidableEq C] :
    (acSuperposition (C := C)) = fun r₁ r₂ ↦ r₁.lhs ∪ r₂.lhs := by rfl

/-- Evaluation of `TermRewriting.acSuperposition`. -/
@[simp, grind =] theorem acSuperposition_apply [DecidableEq C] (r₁ r₂ : ACRule C) :
    acSuperposition r₁ r₂ = r₁.lhs ∪ r₂.lhs := by rfl

/-- Commutativity of `TermRewriting.acSuperposition`. -/
theorem acSuperposition_comm [DecidableEq C] (r₁ r₂ : ACRule C) :
    acSuperposition r₁ r₂ = acSuperposition r₂ r₁ := Multiset.union_comm _ _

/-- Self-superposition equals the left-hand side of the rule. -/
theorem acSuperposition_self [DecidableEq C] (r : ACRule C) :
    acSuperposition r r = r.lhs := sup_idem _

/-- Inclusion-exclusion `acSuperposition r₁ r₂ = (r₁.lhs + r₂.lhs) - (r₁.lhs ∩ r₂.lhs)`. -/
theorem acSuperposition_eq_add_sub_inter [DecidableEq C] (r₁ r₂ : ACRule C) :
    acSuperposition r₁ r₂ = (r₁.lhs + r₂.lhs) - (r₁.lhs ∩ r₂.lhs) :=
  Multiset.eq_sub_of_add_eq (Multiset.union_add_inter r₁.lhs r₂.lhs)

/-- The first left-hand side is contained in the AC superposition. -/
theorem le_acSuperposition_left [DecidableEq C] (r₁ r₂ : ACRule C) :
    r₁.lhs ≤ acSuperposition r₁ r₂ := Multiset.le_union_left

/-- The second left-hand side is contained in the AC superposition. -/
theorem le_acSuperposition_right [DecidableEq C] (r₁ r₂ : ACRule C) :
    r₂.lhs ≤ acSuperposition r₁ r₂ := Multiset.le_union_right

/-- Universality of `TermRewriting.acSuperposition`. -/
theorem acSuperposition_le [DecidableEq C] {r₁ r₂ : ACRule C} {m : Multiset C}
    (h₁ : r₁.lhs ≤ m) (h₂ : r₂.lhs ≤ m) : acSuperposition r₁ r₂ ≤ m := Multiset.union_le h₁ h₂

/-- Difference of `acSuperposition r₁ r₂` and `r₁.lhs`. -/
theorem acSuperposition_sub_left [DecidableEq C] (r₁ r₂ : ACRule C) :
    acSuperposition r₁ r₂ - r₁.lhs = r₂.lhs - r₁.lhs := by
  ext x; simp only [acSuperposition_apply, Multiset.count_sub, Multiset.count_union]; omega

/-- Difference of `acSuperposition r₁ r₂` and `r₂.lhs`. -/
theorem acSuperposition_sub_right [DecidableEq C] (r₁ r₂ : ACRule C) :
    acSuperposition r₁ r₂ - r₂.lhs = r₁.lhs - r₂.lhs := by
  ext x; simp only [acSuperposition_apply, Multiset.count_sub, Multiset.count_union]; omega

/-- The AC critical pair associated with `r₁, r₂` obtained by rewriting `acSuperposition r₁ r₂`
by `r₁` and by `r₂`, respectively. -/
def acCriticalPair [DecidableEq C] (r₁ r₂ : ACRule C) : Multiset C × Multiset C :=
  ((acSuperposition r₁ r₂ - r₁.lhs) + r₁.rhs, (acSuperposition r₁ r₂ - r₂.lhs) + r₂.rhs)

/-- Definitional expansion of `TermRewriting.acCriticalPair`. -/
theorem acCriticalPair_def [DecidableEq C] : (acCriticalPair (C := C)) = fun r₁ r₂ ↦
    ((acSuperposition r₁ r₂ - r₁.lhs) + r₁.rhs,
      (acSuperposition r₁ r₂ - r₂.lhs) + r₂.rhs) := by rfl

/-- Applied expansion of `TermRewriting.acCriticalPair`. -/
theorem acCriticalPair_apply [DecidableEq C] (r₁ r₂ : ACRule C) : acCriticalPair r₁ r₂ =
    ((acSuperposition r₁ r₂ - r₁.lhs) + r₁.rhs,
      (acSuperposition r₁ r₂ - r₂.lhs) + r₂.rhs) := by rfl

/-- First component of `TermRewriting.acCriticalPair`. -/
theorem acCriticalPair_fst [DecidableEq C] (r₁ r₂ : ACRule C) :
    (acCriticalPair r₁ r₂).1 = (acSuperposition r₁ r₂ - r₁.lhs) + r₁.rhs := by rfl

/-- Second component of `TermRewriting.acCriticalPair`. -/
theorem acCriticalPair_snd [DecidableEq C] (r₁ r₂ : ACRule C) :
    (acCriticalPair r₁ r₂).2 = (acSuperposition r₁ r₂ - r₂.lhs) + r₂.rhs := by rfl

/-- Simplified first component of `TermRewriting.acCriticalPair`. -/
@[simp, grind =] theorem acCriticalPair_fst_eq_sub [DecidableEq C] (r₁ r₂ : ACRule C) :
    (acCriticalPair r₁ r₂).1 = (r₂.lhs - r₁.lhs) + r₁.rhs := by
  rw [acCriticalPair_fst, acSuperposition_sub_left]

/-- Simplified second component of `TermRewriting.acCriticalPair`. -/
@[simp, grind =] theorem acCriticalPair_snd_eq_sub [DecidableEq C] (r₁ r₂ : ACRule C) :
    (acCriticalPair r₁ r₂).2 = (r₁.lhs - r₂.lhs) + r₂.rhs := by
  rw [acCriticalPair_snd, acSuperposition_sub_right]

/-- Swapping arguments swaps the coordinates of `TermRewriting.acCriticalPair`. -/
theorem acCriticalPair_swap [DecidableEq C] (r₁ r₂ : ACRule C) :
    acCriticalPair r₂ r₁ = (acCriticalPair r₁ r₂).swap := by
  ext <;> simp only [acCriticalPair_fst_eq_sub, acCriticalPair_snd_eq_sub, Prod.fst_swap,
    Prod.snd_swap]

private lemma multiset_sub_self [DecidableEq C] (s : Multiset C) : s - s = 0 := by ext x; simp

/-- Self-critical pair of a rule `r` is `(r.rhs, r.rhs)`. -/
@[simp] theorem acCriticalPair_self [DecidableEq C] (r : ACRule C) :
    acCriticalPair r r = (r.rhs, r.rhs) := by
  ext <;> simp only [acCriticalPair_fst_eq_sub, acCriticalPair_snd_eq_sub, multiset_sub_self,
    Multiset.zero_add]

/-- Rewriting `acSuperposition r₁ r₂` by `r₁ ∈ R` yields `(acCriticalPair r₁ r₂).1`. -/
theorem acRewriteStep_acSuperposition_left [DecidableEq C] {R : Set (ACRule C)} {r₁ : ACRule C}
    (hr₁ : r₁ ∈ R) (r₂ : ACRule C) :
    ACRewriteStep R (acSuperposition r₁ r₂) (acCriticalPair r₁ r₂).1 :=
  ACRewriteStep.of_sub hr₁ (le_acSuperposition_left r₁ r₂)

/-- Rewriting `acSuperposition r₁ r₂` by `r₂ ∈ R` yields `(acCriticalPair r₁ r₂).2`. -/
theorem acRewriteStep_acSuperposition_right [DecidableEq C] {R : Set (ACRule C)} (r₁ : ACRule C)
    {r₂ : ACRule C} (hr₂ : r₂ ∈ R) :
    ACRewriteStep R (acSuperposition r₁ r₂) (acCriticalPair r₁ r₂).2 :=
  ACRewriteStep.of_sub hr₂ (le_acSuperposition_right r₁ r₂)

private lemma multiset_sub_add_sub_of_le_of_le [DecidableEq C] {a s m : Multiset C}
    (has : a ≤ s) (hsm : s ≤ m) : (m - s) + (s - a) = m - a := by
  ext x; have h1 := Multiset.count_le_of_le x has; have h2 := Multiset.count_le_of_le x hsm
  simp only [Multiset.count_add, Multiset.count_sub]; omega

/-- Left overlap decomposition for two rules applicable to a common monomial `m`. -/
theorem reduct_eq_add_acCriticalPair_left [DecidableEq C] {r₁ r₂ : ACRule C} {m : Multiset C}
    (h₁ : r₁.lhs ≤ m) (h₂ : r₂.lhs ≤ m) :
    (m - r₁.lhs) + r₁.rhs = (m - acSuperposition r₁ r₂) + (acCriticalPair r₁ r₂).1 := by
  rw [acCriticalPair_fst, ← add_assoc,
    multiset_sub_add_sub_of_le_of_le (le_acSuperposition_left r₁ r₂) (acSuperposition_le h₁ h₂)]

/-- Right overlap decomposition for two rules applicable to a common monomial `m`. -/
theorem reduct_eq_add_acCriticalPair_right [DecidableEq C] {r₁ r₂ : ACRule C} {m : Multiset C}
    (h₁ : r₁.lhs ≤ m) (h₂ : r₂.lhs ≤ m) :
    (m - r₂.lhs) + r₂.rhs = (m - acSuperposition r₁ r₂) + (acCriticalPair r₁ r₂).2 := by
  rw [acCriticalPair_snd, ← add_assoc,
    multiset_sub_add_sub_of_le_of_le (le_acSuperposition_right r₁ r₂) (acSuperposition_le h₁ h₂)]

/-- Joint overlap decomposition: if `r₁.lhs ≤ m` and `r₂.lhs ≤ m`, then both reducts decompose
via `d = m - acSuperposition r₁ r₂` and `acCriticalPair r₁ r₂`. -/
theorem reduct_eq_add_acCriticalPair [DecidableEq C] {r₁ r₂ : ACRule C} {m : Multiset C}
    (h₁ : r₁.lhs ≤ m) (h₂ : r₂.lhs ≤ m) :
    let d := m - acSuperposition r₁ r₂
    (m - r₁.lhs) + r₁.rhs = d + (acCriticalPair r₁ r₂).1 ∧
      (m - r₂.lhs) + r₂.rhs = d + (acCriticalPair r₁ r₂).2 :=
  ⟨reduct_eq_add_acCriticalPair_left h₁ h₂, reduct_eq_add_acCriticalPair_right h₁ h₂⟩

private lemma multiset_sub_of_disjoint [DecidableEq C] {s t : Multiset C} (h : Disjoint s t) :
    s - t = s := by
  ext x; rw [Multiset.count_sub]
  by_cases hx : x ∈ t
  · rw [Multiset.count_eq_zero_of_notMem (Multiset.disjoint_right.mp h hx), Nat.zero_sub]
  · rw [Multiset.count_eq_zero_of_notMem hx, Nat.sub_zero]

/-- Critical pairs of rules with disjoint left-hand sides are joinable in one step. -/
theorem acCriticalPair_joinable_of_disjoint [DecidableEq C] {r₁ r₂ : ACRule C}
    (hdisj : Disjoint r₁.lhs r₂.lhs) :
    Relation.Joinable (ACRewriteStep {r₁, r₂})
      (acCriticalPair r₁ r₂).1 (acCriticalPair r₁ r₂).2 := by
  rw [acCriticalPair_fst_eq_sub, acCriticalPair_snd_eq_sub,
    multiset_sub_of_disjoint hdisj.symm, multiset_sub_of_disjoint hdisj]
  refine ⟨r₁.rhs + r₂.rhs, ?_, .single (ACRewriteStep.of_rule (Set.mem_insert r₁ {r₂})).add_right⟩
  rw [add_comm r₁.rhs r₂.rhs]; exact .single
    (ACRewriteStep.of_rule (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂))).add_right

/-- **AC Critical Pair Theorem**: `R` is locally confluent if every critical pair
`acCriticalPair r₁ r₂` for `r₁, r₂ ∈ R` is joinable under `ACRewriteStep R`. -/
theorem isLocallyConfluent_of_forall_acCriticalPair_joinable [DecidableEq C] {R : Set (ACRule C)}
    (hcp : ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      Relation.Joinable (ACRewriteStep R) (acCriticalPair r₁ r₂).1 (acCriticalPair r₁ r₂).2) :
    Relation.IsLocallyConfluent (ACRewriteStep R) := by
  intro m n₁ n₂ h₁ h₂
  rcases acRewriteStep_iff_sub.mp h₁ with ⟨r₁, hr₁, hle₁, rfl⟩
  rcases acRewriteStep_iff_sub.mp h₂ with ⟨r₂, hr₂, hle₂, rfl⟩
  rcases reduct_eq_add_acCriticalPair hle₁ hle₂ with ⟨heq₁, heq₂⟩
  rw [heq₁, heq₂]; exact acRewriteStep_joinable_add_left (hcp r₁ hr₁ r₂ hr₂)

/-- An AC rewrite system `R` is locally confluent whenever every overlapping critical pair
(`¬ Disjoint r₁.lhs r₂.lhs`) for `r₁, r₂ ∈ R` is joinable under `ACRewriteStep R`. -/
theorem isLocallyConfluent_of_forall_overlap_acCriticalPair_joinable [DecidableEq C]
    {R : Set (ACRule C)}
    (hcp : ∀ r₁ ∈ R, ∀ r₂ ∈ R, ¬ Disjoint r₁.lhs r₂.lhs →
      Relation.Joinable (ACRewriteStep R) (acCriticalPair r₁ r₂).1 (acCriticalPair r₁ r₂).2) :
    Relation.IsLocallyConfluent (ACRewriteStep R) := by
  refine isLocallyConfluent_of_forall_acCriticalPair_joinable fun r₁ hr₁ r₂ hr₂ ↦ ?_
  by_cases hdisj : Disjoint r₁.lhs r₂.lhs
  · have hsub : ({r₁, r₂} : Set (ACRule C)) ⊆ R := Set.pair_subset hr₁ hr₂
    rcases acCriticalPair_joinable_of_disjoint hdisj with ⟨d, hd₁, hd₂⟩
    exact ⟨d, Relation.ReflTransGen.mono (fun _ _ h ↦ h.mono hsub) _ _ hd₁,
      Relation.ReflTransGen.mono (fun _ _ h ↦ h.mono hsub) _ _ hd₂⟩
  · exact hcp r₁ hr₁ r₂ hr₂ hdisj

/-- An AC rewrite system `R` is *reduced* if neither `r.lhs` nor `r.rhs` of any `r ∈ R` can be
rewritten by `R \ {r}`. -/
def IsReducedACSystem (R : Set (ACRule C)) : Prop :=
  ∀ r ∈ R, Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.lhs ∧
    Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.rhs

/-- Definitional expansion of `TermRewriting.IsReducedACSystem`. -/
theorem isReducedACSystem_def (R : Set (ACRule C)) : IsReducedACSystem R = ∀ r ∈ R,
    Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.lhs ∧
      Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.rhs := by rfl

/-- Characterization of `TermRewriting.IsReducedACSystem`. -/
@[simp, grind =] theorem isReducedACSystem_iff {R : Set (ACRule C)} : IsReducedACSystem R ↔
    ∀ r ∈ R, Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.lhs ∧
      Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.rhs := by rfl

/-- The left-hand side of every rule in a reduced AC system is irreducible by all other rules. -/
theorem IsReducedACSystem.isNormalForm_lhs {R : Set (ACRule C)} (hred : IsReducedACSystem R)
    {r : ACRule C} (hr : r ∈ R) : Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.lhs :=
  (hred r hr).1

/-- The right-hand side of every rule in a reduced AC system is irreducible by all other rules. -/
theorem IsReducedACSystem.isNormalForm_rhs_diff {R : Set (ACRule C)} (hred : IsReducedACSystem R)
    {r : ACRule C} (hr : r ∈ R) : Relation.IsNormalForm (ACRewriteStep (R \ {r})) r.rhs :=
  (hred r hr).2

/-- In an oriented reduced AC system, `r.rhs` is in normal form under `R` for every `r ∈ R`. -/
theorem IsReducedACSystem.isNormalForm_rhs {lt : Multiset C → Multiset C → Prop}
    {R : Set (ACRule C)} (hmo : IsAdmissibleMonomialOrder lt) (hR : IsOriented lt R)
    (hred : IsReducedACSystem R) {r : ACRule C} (hr : r ∈ R) :
    Relation.IsNormalForm (ACRewriteStep R) r.rhs := by
  intro n ⟨r', hr', k, hmk, hnk⟩
  by_cases heq : r' = r
  · subst heq; exact hmo.not_lt_of_le (hmk ▸ Multiset.le_add_left r'.lhs k) (hR r' hr)
  · exact hred.isNormalForm_rhs_diff hr n ⟨r', ⟨hr', heq⟩, k, hmk, hnk⟩

end SuperpositionsAndCriticalPairs

section Witnesses

variable {C : Type u}

/-- Separation witness between `degLexLT` and `pureLexLT` on `Fin 3`: `{0, 1} < {2}` in
`pureLexLT` yet `{2} < {0, 1}` in `degLexLT`, showing `pureLexLT` is not constant-minimal. -/
theorem exists_degLex_vs_pureLex_separation :
    ∃ b a : Multiset (Fin 3), pureLexLT b a ∧ ¬ degLexLT b a ∧ degLexLT a b ∧
      ¬ IsConstantMinimalOrder (pureLexLT (C := Fin 3)) := by
  let b : Multiset (Fin 3) := {0, 1}; let a : Multiset (Fin 3) := {2}
  have hpure : pureLexLT b a := ⟨2, by
    rw [Multiset.mem_sub]
    change ({0, 1} : Multiset (Fin 3)).count 2 < ({2} : Multiset (Fin 3)).count 2; decide,
    fun d hd ↦ by
      have hm : d ∈ ({0, 1} : Multiset (Fin 3)) :=
        Multiset.mem_of_le (Multiset.sub_le_self _ _) hd
      revert d hm; decide⟩
  have hdeg : degLexLT a b := Or.inl (by decide)
  exact ⟨b, a, hpure, degLexLT_asymm hdeg, hdeg,
    fun h ↦ pureLexLT_asymm hpure (h 2 b (by decide))⟩

/-- Left reduction `{a, a, b} ↦ {a, a}` under `{⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩}`. -/
theorem acCriticalPair_witness_step_left (a b : C) :
    ACRewriteStep {⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩} {a, a, b} {a, a} :=
  ACRewriteStep.of_rule (Set.mem_insert _ _)

/-- Right reduction `{a, b, b} ↦ {b, b}` under `{⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩}`. -/
theorem acCriticalPair_witness_step_right (a b : C) :
    ACRewriteStep {⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩} {a, b, b} {b, b} :=
  ACRewriteStep.of_rule (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma witness_nf_left {a b : C} (hab : a ≠ b) :
    Relation.IsNormalForm (ACRewriteStep {⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩}) {a, a} := by
  intro n ⟨r, hr, _, hmk, _⟩
  have hm : ∀ x ∈ r.lhs, x ∈ ({a, a} : Multiset C) :=
    fun x hx ↦ hmk ▸ Multiset.mem_add.mpr (Or.inr hx)
  rcases hr with rfl | rfl <;> exact absurd (hm b (by simp)) (by simp [hab.symm])

private lemma witness_nf_right {a b : C} (hab : a ≠ b) :
    Relation.IsNormalForm (ACRewriteStep {⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩}) {b, b} := by
  intro n ⟨r, hr, _, hmk, _⟩
  have hm : ∀ x ∈ r.lhs, x ∈ ({b, b} : Multiset C) :=
    fun x hx ↦ hmk ▸ Multiset.mem_add.mpr (Or.inr hx)
  rcases hr with rfl | rfl <;> exact absurd (hm a (by simp)) (by simp [hab])

private lemma count_pair [DecidableEq C] (x y w : C) :
    ({x, y} : Multiset C).count w = (if w = x then 1 else 0) + (if w = y then 1 else 0) := by
  rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm]

private lemma count_triple [DecidableEq C] (x y z w : C) :
    ({x, y, z} : Multiset C).count w =
      (if w = x then 1 else 0) + (if w = y then 1 else 0) + (if w = z then 1 else 0) := by
  rw [Multiset.insert_eq_cons, Multiset.count_cons, count_pair]; omega

private lemma witness_count_b_le [DecidableEq C] {a b : C} (hab : a ≠ b) {m : Multiset C}
    (h : Relation.ReflTransGen (ACRewriteStep {⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩})
      {a, a, b} m) : m.count b ≤ 1 := by
  induction h with
  | refl => rw [count_triple]; simp only [eq_false hab.symm, ↓reduceIte]; omega
  | @tail u v _ hs ih => rcases hs with ⟨r, hr, k, rfl, rfl⟩; rcases hr with rfl | rfl <;>
      simp only [Multiset.count_add, count_triple, count_pair, eq_false hab.symm,
        ↓reduceIte] at ih ⊢ <;> omega

private lemma witness_inv_right [DecidableEq C] {a b : C} (hab : a ≠ b) {m : Multiset C}
    (h : Relation.ReflTransGen (ACRewriteStep {⟨{a, a, b}, {a, a}⟩, ⟨{a, b, b}, {b, b}⟩})
      {a, b, b} m) : m.count a ≤ 1 ∧ 2 ≤ m.count b := by
  induction h with
  | refl =>
    rw [count_triple, count_triple]
    simp only [eq_false hab, eq_false hab.symm, ↓reduceIte]; omega
  | @tail u v _ hs ih => rcases hs with ⟨r, hr, k, rfl, rfl⟩; rcases hr with rfl | rfl <;>
      simp only [Multiset.count_add, count_triple, count_pair, eq_false hab, eq_false hab.symm,
        ↓reduceIte] at ih ⊢ <;> omega

/-- Concrete AC critical pair witness over any distinct `a ≠ b`: `r₁ = ({a, a, b} ↦ {a, a})`
and `r₂ = ({a, b, b} ↦ {b, b})` form a terminating reduced AC system with superposition
`{a, a, b, b}` and critical pair `({a, a, b}, {a, b, b})` reducing to distinct normal forms
`{a, a}` and `{b, b}`, hence not joinable. -/
theorem acCriticalPair_witness [DecidableEq C] {a b : C} (hab : a ≠ b) :
    let r₁ : ACRule C := ⟨{a, a, b}, {a, a}⟩; let r₂ : ACRule C := ⟨{a, b, b}, {b, b}⟩
    let R : Set (ACRule C) := {r₁, r₂}
    acSuperposition r₁ r₂ = {a, a, b, b} ∧ acCriticalPair r₁ r₂ = ({a, a, b}, {a, b, b}) ∧
      Relation.IsNormalForm (ACRewriteStep R) {a, a} ∧
      Relation.IsNormalForm (ACRewriteStep R) {b, b} ∧ IsReducedACSystem R ∧
      Relation.IsTerminating (ACRewriteStep R) ∧ ¬ Relation.Joinable (ACRewriteStep R)
        (acCriticalPair r₁ r₂).1 (acCriticalPair r₁ r₂).2 := by
  intro r₁ r₂ R
  have hsup : acSuperposition r₁ r₂ = {a, a, b, b} := by
    ext x; dsimp only [r₁, r₂]
    rw [acSuperposition_apply, Multiset.count_union, count_triple, count_triple,
      Multiset.insert_eq_cons, Multiset.count_cons, count_triple]
    rcases eq_or_ne x a with rfl | hxa <;> rcases eq_or_ne x b with rfl | hxb <;>
      [exact absurd rfl hab; simp [hab]; simp [hxa]; simp [hxa]]
  have hcp : acCriticalPair r₁ r₂ = ({a, a, b}, {a, b, b}) := by
    ext x <;> dsimp only [r₁, r₂] <;>
      simp only [acCriticalPair_fst_eq_sub, acCriticalPair_snd_eq_sub, Multiset.count_add,
        Multiset.count_sub, count_triple, count_pair] <;>
      rcases eq_or_ne x a with rfl | hxa <;> rcases eq_or_ne x b with rfl | hxb <;>
      [exact absurd rfl hab; simp [hab]; simp [hxa]; simp [hxa];
       exact absurd rfl hab; simp [hab]; simp [hxa]; simp [hxa]]
  have hred : IsReducedACSystem R := by
    intro r hr; rcases hr with rfl | rfl
    · refine ⟨fun n ⟨r', ⟨hr', hne⟩, k, hmk, _⟩ ↦ ?_, fun n ⟨r', ⟨hr', _⟩, k, hmk, hnk⟩ ↦
        witness_nf_left hab n ⟨r', hr', k, hmk, hnk⟩⟩
      rcases hr' with rfl | rfl
      · exact hne rfl
      · have hc := congrArg (Multiset.count b) hmk.symm; dsimp only [r₁, r₂] at hc
        simp only [Multiset.count_add, count_triple, eq_false hab.symm, ↓reduceIte] at hc; omega
    · refine ⟨fun n ⟨r', ⟨hr', hne⟩, k, hmk, _⟩ ↦ ?_, fun n ⟨r', ⟨hr', _⟩, k, hmk, hnk⟩ ↦
        witness_nf_right hab n ⟨r', hr', k, hmk, hnk⟩⟩
      rcases hr' with rfl | rfl
      · have hc := congrArg (Multiset.count a) hmk.symm; dsimp only [r₁, r₂] at hc
        simp only [Multiset.count_add, count_triple, eq_false hab, ↓reduceIte] at hc; omega
      · exact hne rfl
  have hterm : Relation.IsTerminating (ACRewriteStep R) :=
    Subrelation.wf (r := InvImage (· < ·) Multiset.card) (by
      rintro m n ⟨r, hr, k, rfl, rfl⟩
      rcases hr with rfl | rfl <;>
        (dsimp only [r₁, r₂]; simp only [InvImage, Multiset.card_add, Multiset.insert_eq_cons,
          Multiset.card_cons, Multiset.card_singleton]; omega))
      (InvImage.wf Multiset.card wellFounded_lt)
  have hnotj : ¬ Relation.Joinable (ACRewriteStep R)
      (acCriticalPair r₁ r₂).1 (acCriticalPair r₁ r₂).2 := by
    rw [hcp]; rintro ⟨d, hd₁, hd₂⟩
    have hle := witness_count_b_le hab hd₁; have hge := (witness_inv_right hab hd₂).2; omega
  exact ⟨hsup, hcp, witness_nf_left hab, witness_nf_right hab, hred, hterm, hnotj⟩

/-- Positive non-vacuity witness on `ℕ`: `degLexLT` is constant-minimal admissible and
`pureLexLT` is admissible but not constant-minimal. -/
theorem exists_isAdmissibleMonomialOrder_nat :
    ∃ lt₁ lt₂ : Multiset ℕ → Multiset ℕ → Prop,
      IsAdmissibleMonomialOrder lt₁ ∧ IsConstantMinimalOrder lt₁ ∧
        IsAdmissibleMonomialOrder lt₂ ∧ ¬ IsConstantMinimalOrder lt₂ := by
  refine ⟨degLexLT (C := ℕ), pureLexLT (C := ℕ), degLexLT_isAdmissible,
    degLexLT_isConstantMinimal, pureLexLT_isAdmissible, fun hcm ↦ ?_⟩
  rcases hcm 2 {0, 1} (by decide) with ⟨c, hc, hmax⟩
  have hlt := hmax 2 (Multiset.mem_sub.mpr (by
    rw [Multiset.count_singleton_self, Multiset.count_eq_zero.mpr (by decide)]
    exact Nat.zero_lt_one))
  rcases Multiset.mem_cons.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc) with rfl | h'
  · omega
  · rw [Multiset.mem_singleton.mp h'] at hlt; omega

/-- Positive non-vacuity witness on `Fin 2`: `{0, 0} ↦ {0}` is oriented, reduced, terminating,
and locally confluent. -/
theorem exists_isReducedACSystem_and_isTerminating :
    ∃ R : Set (ACRule (Fin 2)), R.Nonempty ∧ IsOriented (degLexLT (C := Fin 2)) R ∧
      IsReducedACSystem R ∧ Relation.IsTerminating (ACRewriteStep R) ∧
      Relation.IsLocallyConfluent (ACRewriteStep R) := by
  let r : ACRule (Fin 2) := ⟨{0, 0}, {0}⟩; let R : Set (ACRule (Fin 2)) := {r}
  have hori : IsOriented (degLexLT (C := Fin 2)) R :=
    fun r' hr' ↦ (Set.mem_singleton_iff.mp hr') ▸ Or.inl (by decide)
  have hred : IsReducedACSystem R := fun r' hr' ↦ by
    have hd : R \ {r'} = ∅ := by rw [Set.mem_singleton_iff.mp hr', sdiff_self, Set.bot_eq_empty]
    simp only [hd, Relation.isNormalForm_iff, acRewriteStep_empty, not_false_eq_true,
      implies_true, and_self]
  have hloc : Relation.IsLocallyConfluent (ACRewriteStep R) :=
    isLocallyConfluent_of_forall_acCriticalPair_joinable fun r₁ hr₁ r₂ hr₂ ↦ by
      rw [Set.mem_singleton_iff.mp hr₁, Set.mem_singleton_iff.mp hr₂, acCriticalPair_self]
      exact Relation.Joinable.refl _ _
  exact ⟨R, ⟨r, Set.mem_singleton r⟩, hori, hred, hori.isTerminating degLexLT_isAdmissible, hloc⟩

/-- Negative sharpness witness on `Fin 2`: there exists a finite oriented reduced terminating AC
rewrite system that fails to be locally confluent. -/
theorem exists_isReducedACSystem_and_not_isLocallyConfluent :
    ∃ R : Set (ACRule (Fin 2)), IsOriented (degLexLT (C := Fin 2)) R ∧ IsReducedACSystem R ∧
      Relation.IsTerminating (ACRewriteStep R) ∧
      ¬ Relation.IsLocallyConfluent (ACRewriteStep R) := by
  let r₁ : ACRule (Fin 2) := ⟨{0, 0, 1}, {0, 0}⟩; let r₂ : ACRule (Fin 2) := ⟨{0, 1, 1}, {1, 1}⟩
  let R : Set (ACRule (Fin 2)) := {r₁, r₂}
  obtain ⟨_, _, _, _, hred, hterm, hnotj⟩ :=
    acCriticalPair_witness (C := Fin 2) (by decide : (0 : Fin 2) ≠ 1)
  have hori : IsOriented (degLexLT (C := Fin 2)) R :=
    fun r hr ↦ by rcases hr with rfl | rfl <;> exact Or.inl (by decide)
  refine ⟨R, hori, hred, hterm, fun hloc ↦ hnotj (hloc (acSuperposition r₁ r₂) _ _ ?_ ?_)⟩
  · exact acRewriteStep_acSuperposition_left (Set.mem_insert r₁ {r₂}) r₂
  · exact acRewriteStep_acSuperposition_right r₁ (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂))

end Witnesses

end TermRewriting
