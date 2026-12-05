module

public import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
public import PaperLib.ModelTheory.Saturation.FullLanguage
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Order

/-!
# Quantifier Transfer, Order Transfer, and the Canonical Monster Extension

This module establishes quantifier-transfer, definability, preorder/partial-order/linear-order
transfer, and internal extremum principles over `FirstOrder.Language.fullOn α`, and constructs the
canonical $(2^{|\beta\alpha|})^+$-saturated monster extension `FirstOrder.Language.MonsterExt α`.

## Main declarations

- `FirstOrder.Language.fullOn.starPred_transfer_forall`,
  `FirstOrder.Language.fullOn.starRel_transfer_forall₁`,
  `FirstOrder.Language.fullOn.starRel_transfer_forall₂`,
  `FirstOrder.Language.fullOn.definable_starSet`,
  `FirstOrder.Language.fullOn.definable_starTupleSet`,
  `FirstOrder.Language.fullOn.definable_starRel₂`: quantifier transfer and `∅`-definability of star
  sets and relations.
- `FirstOrder.Language.fullOn.starRel_le_refl`, `FirstOrder.Language.fullOn.starRel_le_trans`,
  `FirstOrder.Language.fullOn.starRel_le_antisymm`, `FirstOrder.Language.fullOn.starRel_le_total`,
  `FirstOrder.Language.fullOn.starRel_lt_trichotomy`,
  `FirstOrder.Language.fullOn.exists_max_starPred_le`,
  `FirstOrder.Language.fullOn.exists_min_starPred`: order transfer and internal bounded extrema.
- `FirstOrder.Language.monsterKappa`, `FirstOrder.Language.MonsterExt`,
  `FirstOrder.Language.MonsterExt.emb`, `FirstOrder.Language.MonsterExt.isLambdaSaturated`,
  `FirstOrder.Language.MonsterExt.exists_notMem_range_of_infinite`: the canonical
  $(2^{|\beta\alpha|})^+$-saturated monster extension of `α`.
-/

@[expose] public section

universe u w

namespace FirstOrder.Language

namespace fullOn

section TransferHelpers

variable {α : Type u} {M : Type w} [(fullOn α).Structure M]

private abbrev fun2Sym (f : α → α → α) : (fullOn α).Functions 2 := fun v ↦ f (v 0) (v 1)

private abbrev rel1Sym (A : Set α) : (fullOn α).Relations 1 := fun v ↦ v 0 ∈ A

private abbrev rel2Sym (S : Set (α × α)) : (fullOn α).Relations 2 := fun v ↦ (v 0, v 1) ∈ S

private abbrev relKSym {k : ℕ} (S : Set (Fin k → α)) : (fullOn α).Relations k := fun v ↦ v ∈ S

private lemma forall_fin_transfer (e : α ↪ₑ[fullOn α] M) {k : ℕ}
    {φ : (fullOn α).BoundedFormula Empty k}
    (h : ∀ as : Fin k → α, φ.Realize Empty.elim as) :
    ∀ xs : Fin k → M, φ.Realize Empty.elim xs := by
  have hsent : α ⊨ φ.alls := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    simpa only [Subsingleton.elim default (Empty.elim : Empty → α)] using h
  have hM : M ⊨ φ.alls := (e.map_sentence φ.alls).mp hsent
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hM
  simpa only [Subsingleton.elim (default : Empty → M) Empty.elim] using hM

private lemma realize_bvar {α : Type u} {γ : Type*} [(fullOn α).Structure γ] {k : ℕ}
    (xs : Fin k → γ) (i : Fin k) :
    (&i : (fullOn α).Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i :=
  rfl

private lemma realize_fun2_vars (e : α ↪ₑ[fullOn α] M) {k : ℕ} (f : α → α → α) (xs : Fin k → M)
    (i j : Fin k) :
    ((fun2Sym f).apply₂ (&i) (&j)).realize (Sum.elim (Empty.elim : Empty → M) xs) =
      starFun₂ e f (xs i) (xs j) := by
  rw [Term.realize_functions_apply₂, realize_bvar, realize_bvar, starFun₂_def, starFun_def]

private lemma realize_rel2_vars (e : α ↪ₑ[fullOn α] M) {k : ℕ} (S : Set (α × α))
    (xs : Fin k → M) (i j : Fin k) :
    ((rel2Sym S).boundedFormula₂ (&i) (&j)).Realize Empty.elim xs ↔
      (xs i, xs j) ∈ starRel₂ e S := by
  rw [BoundedFormula.realize_rel₂, realize_bvar, realize_bvar, ← mem_starRel₂_iff_relMap]

end TransferHelpers

section QuantifierAndDefinabilityTransfer

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

/-- Evaluating `starPred` at `e a` recovers `P a`. -/
@[simp]
theorem starPred_const (P : α → Prop) (a : α) : starPred e P (e a) ↔ P a :=
  starSet_const e {b | P b} a

/-- Universal transfer for unary predicates: if `∀ a, P a`, then `∀ x, starPred e P x`. -/
theorem starPred_transfer_forall {P : α → Prop} (h : ∀ a : α, P a) (x : M) :
    starPred e P x := by
  have huniv : {a : α | P a} = Set.univ := Set.eq_univ_of_forall h
  rw [starPred_iff, huniv, starSet_univ]; trivial

/-- Implication transfer for unary predicates. -/
theorem starPred_imp_of_forall {P Q : α → Prop} (h : ∀ a : α, P a → Q a) {x : M}
    (hx : starPred e P x) : starPred e Q x :=
  starSet_mono e (fun a ha ↦ h a ha) hx

/-- Evaluating `starRel` at `(e a, e b)` recovers `R a b`. -/
@[simp]
theorem starRel_const (R : α → α → Prop) (a b : α) : starRel e R (e a) (e b) ↔ R a b :=
  starRel₂_const e {z | R z.1 z.2} a b

/-- Diagonal universal transfer for binary relations: if `∀ a, R a a`, then `∀ x, starRel e R x x`.
-/
theorem starRel_transfer_forall₁ {R : α → α → Prop} (h : ∀ a : α, R a a) (x : M) :
    starRel e R x x := by
  let φ : (fullOn α).BoundedFormula Empty 1 := (rel2Sym {z | R z.1 z.2}).boundedFormula₂ (&0) (&0)
  have hα : ∀ as : Fin 1 → α, φ.Realize Empty.elim as := fun as ↦ by
    simpa [φ, rel2Sym] using h (as 0)
  have hM := forall_fin_transfer e hα (fun _ ↦ x); rwa [realize_rel2_vars] at hM

/-- Full universal transfer for binary relations: if `∀ a b, R a b`, then
`∀ x y, starRel e R x y`. -/
theorem starRel_transfer_forall₂ {R : α → α → Prop} (h : ∀ a b : α, R a b) (x y : M) :
    starRel e R x y := by
  have huniv : {z : α × α | R z.1 z.2} = Set.univ := Set.eq_univ_of_forall fun z ↦ h z.1 z.2
  rw [starRel_iff, huniv, starRel₂_univ]; trivial

/-- Implication transfer for binary relations. -/
theorem starRel_imp_of_forall {R₁ R₂ : α → α → Prop} (h : ∀ a b : α, R₁ a b → R₂ a b)
    {x y : M} (hxy : starRel e R₁ x y) : starRel e R₂ x y :=
  starRel₂_mono e (fun z hz ↦ h z.1 z.2 hz) hxy

/-- Equivalence transfer for binary relations. -/
theorem starRel_iff_of_forall {R₁ R₂ : α → α → Prop} (h : ∀ a b : α, R₁ a b ↔ R₂ a b)
    (x y : M) : starRel e R₁ x y ↔ starRel e R₂ x y :=
  ⟨fun h1 ↦ starRel_imp_of_forall e (fun a b hab ↦ (h a b).mp hab) h1,
   fun h2 ↦ starRel_imp_of_forall e (fun a b hab ↦ (h a b).mpr hab) h2⟩

/-- Coordinate swap equivalence for `starRel`. -/
theorem starRel_swap (R : α → α → Prop) (x y : M) :
    starRel e R y x ↔ starRel e (fun a b ↦ R b a) x y :=
  starRel₂_swap e {p : α × α | R p.1 p.2} x y

/-- Left unary-function composition inside `starRel`. -/
theorem starRel_comp_left (R : α → α → Prop) (f : α → α) (x y : M) :
    starRel e R (starFun₁ e f x) y ↔ starRel e (fun a b ↦ R (f a) b) x y :=
  starRel₂_preimage_left e f {p | R p.1 p.2} x y

/-- Right unary-function composition inside `starRel`. -/
theorem starRel_comp_right (R : α → α → Prop) (g : α → α) (x y : M) :
    starRel e R x (starFun₁ e g y) ↔ starRel e (fun a b ↦ R a (g b)) x y :=
  starRel₂_preimage_right e g {p | R p.1 p.2} x y

/-- Two-sided unary-function composition inside `starRel`. -/
theorem starRel_comp (R : α → α → Prop) (f g : α → α) (x y : M) :
    starRel e R (starFun₁ e f x) (starFun₁ e g y) ↔ starRel e (fun a b ↦ R (f a) (g b)) x y :=
  starRel₂_preimage e f g {p | R p.1 p.2} x y

/-- Existential right-witness transfer into `*B`: if `∀ a ∈ A, ∃ b ∈ B, R a b`, then every
`x ∈ *A` admits `y ∈ *B` with `starRel e R x y`. -/
theorem exists_starSet_and_starRel_right_of_mem {A B : Set α} {R : α → α → Prop}
    (h : ∀ a ∈ A, ∃ b ∈ B, R a b) {x : M} (hx : x ∈ starSet e A) :
    ∃ y ∈ starSet e B, starRel e R x y := by
  obtain ⟨y, hy⟩ := exists_starRel₂_right_of_mem_fst e (S := {p : α × α | p.2 ∈ B ∧ R p.1 p.2})
    h hx
  have hsep : {p : α × α | p.2 ∈ B ∧ R p.1 p.2} = (Set.univ ×ˢ B) ∩ {p | R p.1 p.2} := by
    ext p; simp
  rw [hsep, starRel₂_inter, starRel₂_prod, starSet_univ] at hy; exact ⟨y, hy.1.2, hy.2⟩

/-- Transitivity-style three-variable transfer for binary relations. -/
theorem starRel_trans_of_forall {R₁ R₂ R₃ : α → α → Prop} {x y z : M}
    (hxy : starRel e R₁ x y) (hyz : starRel e R₂ y z)
    (h : ∀ a b c : α, R₁ a b → R₂ b c → R₃ a c) : starRel e R₃ x z := by
  let φ : (fullOn α).BoundedFormula Empty 3 :=
    ((rel2Sym {p | R₁ p.1 p.2}).boundedFormula₂ (&0) (&1)).imp
      (((rel2Sym {p | R₂ p.1 p.2}).boundedFormula₂ (&1) (&2)).imp
        ((rel2Sym {p | R₃ p.1 p.2}).boundedFormula₂ (&0) (&2)))
  have hα : ∀ as : Fin 3 → α, φ.Realize Empty.elim as := fun as h1 h2 ↦ by
    simp only [BoundedFormula.realize_rel₂, fullOn_relMap, rel2Sym, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_ofPred_eq] at h1 h2 ⊢
    exact h (as 0) (as 1) (as 2) h1 h2
  have hM := forall_fin_transfer e hα ![x, y, z]
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_rel2_vars,
    realize_rel2_vars, realize_rel2_vars] at hM
  exact hM hxy hyz

/-- Antisymmetry transfer for binary relations. -/
theorem starRel_antisymm_of_forall {R : α → α → Prop} {x y : M}
    (hxy : starRel e R x y) (hyx : starRel e R y x)
    (h : ∀ a b : α, R a b → R b a → a = b) : x = y := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((rel2Sym {p | R p.1 p.2}).boundedFormula₂ (&0) (&1)).imp
      (((rel2Sym {p | R p.1 p.2}).boundedFormula₂ (&1) (&0)).imp ((&0).bdEqual (&1)))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as h1 h2 ↦ by
    simp only [BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, fullOn_relMap,
      rel2Sym, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq] at h1 h2 ⊢
    exact h (as 0) (as 1) h1 h2
  have hM := forall_fin_transfer e hα ![x, y]
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, realize_rel2_vars,
    realize_rel2_vars, BoundedFormula.realize_bdEqual, realize_bvar, realize_bvar] at hM
  exact hM hxy hyx

/-- Disjunction transfer for two binary relations. -/
theorem starRel_disj_of_forall {R₁ R₂ : α → α → Prop} (h : ∀ a b : α, R₁ a b ∨ R₂ a b)
    (x y : M) : starRel e R₁ x y ∨ starRel e R₂ x y := by
  have huniv : {p : α × α | R₁ p.1 p.2} ∪ {p : α × α | R₂ p.1 p.2} = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ h p.1 p.2
  have hmem : (x, y) ∈ starRel₂ e {p | R₁ p.1 p.2} ∪ starRel₂ e {p | R₂ p.1 p.2} := by
    rw [← starRel₂_union, huniv, starRel₂_univ]; trivial
  exact hmem

/-- Negation-conjunction equivalence transfer for binary relations. -/
theorem starRel_iff_and_not_of_forall {R₁ R₂ R₃ : α → α → Prop}
    (h : ∀ a b : α, R₁ a b ↔ R₂ a b ∧ ¬ R₃ a b) (x y : M) :
    starRel e R₁ x y ↔ starRel e R₂ x y ∧ ¬ starRel e R₃ x y := by
  have heq : {p : α × α | R₁ p.1 p.2} = {p | R₂ p.1 p.2} \ {p | R₃ p.1 p.2} :=
    Set.ext fun p ↦ h p.1 p.2
  rw [starRel_iff, heq, starRel₂_sdiff]; rfl

/-- The star extension of equality on `α` coincides with equality on `M`. -/
@[simp]
theorem starRel_eq_iff (x y : M) : starRel e (· = ·) x y ↔ x = y :=
  ⟨fun h ↦ starRel_antisymm_of_forall e h
      ((starRel_swap e (· = ·) x y).mpr (starRel_imp_of_forall e (fun _ _ hab ↦ hab.symm) h))
      fun _ _ hab _ ↦ hab,
   fun h ↦ h ▸ starRel_transfer_forall₁ e (fun _ ↦ rfl) x⟩

/-- The star extension of inequality on `α` coincides with inequality on `M`. -/
@[simp]
theorem starRel_ne_iff (x y : M) : starRel e (· ≠ ·) x y ↔ x ≠ y := by
  rw [starRel_iff_and_not_of_forall e (fun a b ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩),
    starRel_eq_iff]
  exact and_iff_right (starRel_transfer_forall₂ e (fun _ _ ↦ trivial) x y)

/-- Transfer of `∀ a b, R a (op a b)` to `starRel e R x (starFun₂ e op x y)`. -/
theorem starRel_left_starFun₂ {R : α → α → Prop} {op : α → α → α}
    (h : ∀ a b : α, R a (op a b)) (x y : M) : starRel e R x (starFun₂ e op x y) := by
  let rSym := rel2Sym {p | R p.1 p.2}
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    rSym.boundedFormula₂ (&0) ((fun2Sym op).apply₂ (&0) (&1))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, rSym, rel2Sym, fun2Sym, h]
  have hM := forall_fin_transfer e hα ![x, y]
  rw [BoundedFormula.realize_rel₂, realize_bvar, realize_fun2_vars e] at hM
  rwa [starRel_iff, mem_starRel₂_iff_relMap]

/-- Transfer of `∀ a b, R b (op a b)` to `starRel e R y (starFun₂ e op x y)`. -/
theorem starRel_right_starFun₂ {R : α → α → Prop} {op : α → α → α}
    (h : ∀ a b : α, R b (op a b)) (x y : M) : starRel e R y (starFun₂ e op x y) := by
  let rSym := rel2Sym {p | R p.1 p.2}
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    rSym.boundedFormula₂ (&1) ((fun2Sym op).apply₂ (&0) (&1))
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as ↦ by
    simp [φ, rSym, rel2Sym, fun2Sym, h]
  have hM := forall_fin_transfer e hα ![x, y]
  rw [BoundedFormula.realize_rel₂, realize_bvar, realize_fun2_vars e] at hM
  rwa [starRel_iff, mem_starRel₂_iff_relMap]

/-- Existential right-witness transfer for binary relations: if `∀ a b, R₁ a b → ∃ c, R₂ a c`,
then `starRel e R₁ x y` implies `∃ m, starRel e R₂ x m`. -/
private lemma exists_starRel_right_of_forall {R₁ R₂ : α → α → Prop} {x y : M}
    (hxy : starRel e R₁ x y) (h : ∀ a b : α, R₁ a b → ∃ c : α, R₂ a c) :
    ∃ m : M, starRel e R₂ x m := by
  let φ : (fullOn α).BoundedFormula Empty 2 :=
    ((rel2Sym {p | R₁ p.1 p.2}).boundedFormula₂ (&0) (&1)).imp
      ((rel2Sym {p | R₂ p.1 p.2}).boundedFormula₂ (&0) (&2)).ex
  have hα : ∀ as : Fin 2 → α, φ.Realize Empty.elim as := fun as has ↦ by
    rw [BoundedFormula.realize_ex]
    simp only [BoundedFormula.realize_rel₂, fullOn_relMap, rel2Sym, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_ofPred_eq] at has ⊢
    exact h (as 0) (as 1) has
  have hM := forall_fin_transfer e hα ![x, y]
  rw [BoundedFormula.realize_imp, realize_rel2_vars, BoundedFormula.realize_ex] at hM
  obtain ⟨m, hm⟩ := hM hxy; rw [realize_rel2_vars e] at hm
  refine ⟨m, ?_⟩; rw [starRel_iff]; simpa using hm

/-- Every star set `*A ⊆ M` is `∅`-definable in `fullOn α`. -/
theorem definable_starSet (A : Set α) : (∅ : Set M).Definable₁ (fullOn α) (starSet e A) := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  refine ⟨(rel1Sym A).formula₁ (Term.var 0), Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Formula.realize_rel₁, Term.realize_var]
  rw [← mem_starSet_iff_relMap]

/-- Every star tuple set `*S ⊆ M^k` is `∅`-definable in `fullOn α`. -/
theorem definable_starTupleSet {k : ℕ} (S : Set (Fin k → α)) :
    (∅ : Set M).Definable (fullOn α) (starTupleSet e S) := by
  rw [Set.empty_definable_iff]; refine ⟨(relKSym S).formula Term.var, ?_⟩; ext v
  simp [mem_starTupleSet_iff]

/-- Every star relation `*S ⊆ M × M` is `∅`-definable (`Set.Definable₂`) in `fullOn α`. -/
theorem definable_starRel₂ (S : Set (α × α)) :
    (∅ : Set M).Definable₂ (fullOn α) (starRel₂ e S) := by
  rw [Set.Definable₂, Set.empty_definable_iff]
  refine ⟨(rel2Sym S).formula₂ (Term.var 0) (Term.var 1), ?_⟩; ext v; simp [mem_starRel₂_iff]

end QuantifierAndDefinabilityTransfer

section OrderAndExtremumTransfer

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

section Preorder

variable [Preorder α]

/-- Reflexivity of `starRel e (· ≤ ·)`. -/
theorem starRel_le_refl (x : M) : starRel e (· ≤ ·) x x :=
  starRel_transfer_forall₁ e le_refl x

/-- Transitivity of `starRel e (· ≤ ·)`. -/
theorem starRel_le_trans {x y z : M} (hxy : starRel e (· ≤ ·) x y)
    (hyz : starRel e (· ≤ ·) y z) : starRel e (· ≤ ·) x z :=
  starRel_trans_of_forall e hxy hyz fun _ _ _ ↦ le_trans

/-- Transfer of `a < b ↔ a ≤ b ∧ ¬ b ≤ a`. -/
theorem starRel_lt_iff_le_not_ge (x y : M) :
    starRel e (· < ·) x y ↔ starRel e (· ≤ ·) x y ∧ ¬ starRel e (· ≤ ·) y x := by
  rw [starRel_iff_and_not_of_forall e (fun a b ↦ lt_iff_le_not_ge), starRel_swap e (· ≤ ·) x y]

/-- Irreflexivity of `starRel e (· < ·)`. -/
theorem starRel_lt_irrefl (x : M) : ¬ starRel e (· < ·) x x :=
  fun h ↦ ((starRel_lt_iff_le_not_ge e x x).mp h).2 ((starRel_lt_iff_le_not_ge e x x).mp h).1

/-- Weak inequality from strict inequality in `starRel`. -/
theorem starRel_le_of_lt {x y : M} (hxy : starRel e (· < ·) x y) : starRel e (· ≤ ·) x y :=
  ((starRel_lt_iff_le_not_ge e x y).mp hxy).1

/-- Transitivity of `starRel e (· < ·)`. -/
theorem starRel_lt_trans {x y z : M} (hxy : starRel e (· < ·) x y)
    (hyz : starRel e (· < ·) y z) : starRel e (· < ·) x z :=
  starRel_trans_of_forall e hxy hyz fun _ _ _ ↦ lt_trans

/-- Mixed transitivity `x < y ≤ z → x < z` for `starRel`. -/
theorem starRel_lt_of_lt_of_le {x y z : M} (hxy : starRel e (· < ·) x y)
    (hyz : starRel e (· ≤ ·) y z) : starRel e (· < ·) x z :=
  starRel_trans_of_forall e hxy hyz fun _ _ _ ↦ lt_of_lt_of_le

/-- Mixed transitivity `x ≤ y < z → x < z` for `starRel`. -/
theorem starRel_lt_of_le_of_lt {x y z : M} (hxy : starRel e (· ≤ ·) x y)
    (hyz : starRel e (· < ·) y z) : starRel e (· < ·) x z :=
  starRel_trans_of_forall e hxy hyz fun _ _ _ ↦ lt_of_le_of_lt

/-- Monotone unary functions preserve `starRel e (· ≤ ·)`. -/
theorem starRel_le_starFun₁_of_le {f : α → α} (hf : Monotone f) {x y : M}
    (hxy : starRel e (· ≤ ·) x y) : starRel e (· ≤ ·) (starFun₁ e f x) (starFun₁ e f y) := by
  rw [starRel_comp]
  exact starRel_imp_of_forall e (fun _ _ h ↦ hf h) hxy

/-- Monotone binary operations preserve `starRel e (· ≤ ·)` in both arguments. -/
theorem starRel_le_starFun₂_of_le {op : α → α → α}
    (hop : ∀ a b c d : α, a ≤ c → b ≤ d → op a b ≤ op c d) {x₁ x₂ y₁ y₂ : M}
    (hx : starRel e (· ≤ ·) x₁ x₂) (hy : starRel e (· ≤ ·) y₁ y₂) :
    starRel e (· ≤ ·) (starFun₂ e op x₁ y₁) (starFun₂ e op x₂ y₂) := by
  let leR := rel2Sym {p : α × α | p.1 ≤ p.2}
  let φ : (fullOn α).BoundedFormula Empty 4 :=
    ((leR.boundedFormula₂ (&0) (&1)) ⊓ (leR.boundedFormula₂ (&2) (&3))).imp
      (leR.boundedFormula₂ ((fun2Sym op).apply₂ (&0) (&2)) ((fun2Sym op).apply₂ (&1) (&3)))
  have hα : ∀ as : Fin 4 → α, φ.Realize Empty.elim as := fun as ↦ by
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf]
    rintro ⟨h1, h2⟩
    simp only [BoundedFormula.realize_rel₂, fullOn_relMap, Term.realize_functions_apply₂,
      fullOn_funMap, leR, rel2Sym, fun2Sym, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_ofPred_eq] at h1 h2 ⊢
    exact hop (as 0) (as 2) (as 1) (as 3) h1 h2
  have hM := forall_fin_transfer e hα ![x₁, x₂, y₁, y₂]
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_rel2_vars,
    realize_rel2_vars, BoundedFormula.realize_rel₂, Term.realize_functions_apply₂,
    Term.realize_functions_apply₂, realize_bvar, realize_bvar, realize_bvar, realize_bvar] at hM
  have hres := hM ⟨hx, hy⟩
  change Structure.RelMap (L := fullOn α) leR ![starFun₂ e op x₁ y₁, starFun₂ e op x₂ y₂] at hres
  rwa [← mem_starRel₂_iff_relMap] at hres

end Preorder

section PartialOrder

variable [PartialOrder α]

/-- Antisymmetry of `starRel e (· ≤ ·)`. -/
theorem starRel_le_antisymm {x y : M} (hxy : starRel e (· ≤ ·) x y)
    (hyx : starRel e (· ≤ ·) y x) : x = y :=
  starRel_antisymm_of_forall e hxy hyx fun _ _ ↦ le_antisymm

end PartialOrder

section LinearOrder

variable [LinearOrder α]

/-- Totality of `starRel e (· ≤ ·)`. -/
theorem starRel_le_total (x y : M) : starRel e (· ≤ ·) x y ∨ starRel e (· ≤ ·) y x :=
  (starRel_disj_of_forall e (fun a b : α ↦ le_total a b) x y).imp id
    (starRel_swap e (· ≤ ·) x y).mpr

/-- Negation of `starRel e (· ≤ ·) x y` is equivalent to `starRel e (· < ·) y x`. -/
theorem starRel_not_le_iff_gt (x y : M) : ¬ starRel e (· ≤ ·) x y ↔ starRel e (· < ·) y x :=
  ⟨fun h ↦ (starRel_lt_iff_le_not_ge e y x).mpr ⟨(starRel_le_total e x y).resolve_left h, h⟩,
   fun h hle ↦ ((starRel_lt_iff_le_not_ge e y x).mp h).2 hle⟩

/-- Negation of `starRel e (· < ·) x y` is equivalent to `starRel e (· ≤ ·) y x`. -/
theorem starRel_not_lt_iff_ge (x y : M) : ¬ starRel e (· < ·) x y ↔ starRel e (· ≤ ·) y x := by
  rw [← not_iff_not, not_not, starRel_not_le_iff_gt]

/-- Dichotomy `x < y ∨ y ≤ x` for `starRel`. -/
theorem starRel_lt_or_ge (x y : M) : starRel e (· < ·) x y ∨ starRel e (· ≤ ·) y x := by
  rw [← starRel_not_lt_iff_ge]; exact em (starRel e (· < ·) x y)

/-- Trichotomy `x < y ∨ x = y ∨ y < x` for `starRel`. -/
theorem starRel_lt_trichotomy (x y : M) :
    starRel e (· < ·) x y ∨ x = y ∨ starRel e (· < ·) y x :=
  (starRel_lt_or_ge e x y).imp_right fun hge ↦ (starRel_lt_or_ge e y x).elim
    (Or.inr ·) fun hle ↦ Or.inl (starRel_le_antisymm e hle hge)

/-- **Internal Bounded Maximum Transfer**: in a linear order with locally finite lower intervals
(`LocallyFiniteOrderBot`), every bounded nonempty internal subset `starPred e P` has a maximum
element. -/
theorem exists_max_starPred_le [LocallyFiniteOrderBot α] (P : α → Prop) {b x₀ : M}
    (hx₀ : starPred e P x₀) (hle : starRel e (· ≤ ·) x₀ b) :
    ∃ m : M, starPred e P m ∧ starRel e (· ≤ ·) m b ∧
      ∀ z : M, starPred e P z → starRel e (· ≤ ·) z b → starRel e (· ≤ ·) z m := by
  classical
  let MaxW (b₀ m₀ : α) : Prop := P m₀ ∧ m₀ ≤ b₀ ∧ ∀ z₀ : α, P z₀ → z₀ ≤ b₀ → z₀ ≤ m₀
  have hmax : ∀ b₀ a₀ : α, (P a₀ ∧ a₀ ≤ b₀) → ∃ m₀ : α, MaxW b₀ m₀ := by
    intro b₀ a₀ ⟨ha₀P, ha₀le⟩
    let s : Finset α := (Finset.Iic b₀).filter P
    have ha₀s : a₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha₀le, ha₀P⟩
    let m₀ : α := s.max' ⟨a₀, ha₀s⟩
    have hm₀s : m₀ ∈ s := Finset.max'_mem s ⟨a₀, ha₀s⟩
    exact ⟨m₀, (Finset.mem_filter.mp hm₀s).2,
      Finset.mem_Iic.mp (Finset.mem_filter.mp hm₀s).1, fun z₀ hz₀P hz₀le ↦
        Finset.le_max' s z₀ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hz₀le, hz₀P⟩)⟩
  have hxy : starRel e (fun b₀ a₀ ↦ P a₀ ∧ a₀ ≤ b₀) b x₀ := by
    have heq : {p : α × α | P p.2 ∧ p.2 ≤ p.1} = (Set.univ ×ˢ {a | P a}) ∩ {p | p.2 ≤ p.1} := by
      ext p; simp
    rw [starRel_iff, heq, starRel₂_inter, starRel₂_prod, starSet_univ]
    exact ⟨⟨trivial, hx₀⟩, (starRel_swap e (· ≤ ·) b x₀).mp hle⟩
  obtain ⟨m, hmW⟩ := exists_starRel_right_of_forall e hxy hmax
  refine ⟨m, ?_, ?_, fun z hzP hzle ↦ ?_⟩
  · have hP : starRel e (fun _ m₀ ↦ P m₀) b m := starRel_imp_of_forall e (fun _ _ hw ↦ hw.1) hmW
    have hprod : {p : α × α | P p.2} = Set.univ ×ˢ {a | P a} := by ext p; simp
    rw [starRel_iff, hprod, starRel₂_prod, starSet_univ] at hP; exact hP.2
  · have hmle : starRel e (fun b₀ m₀ ↦ m₀ ≤ b₀) b m :=
      starRel_imp_of_forall e (fun _ _ hw ↦ hw.2.1) hmW
    exact (starRel_swap e (· ≤ ·) b m).mpr hmle
  · have hzW : starRel e (fun z₀ b₀ ↦ P z₀ ∧ z₀ ≤ b₀) z b := by
      have heq : {p : α × α | P p.1 ∧ p.1 ≤ p.2} = ({a | P a} ×ˢ Set.univ) ∩ {p | p.1 ≤ p.2} := by
        ext p; simp
      rw [starRel_iff, heq, starRel₂_inter, starRel₂_prod, starSet_univ]
      exact ⟨⟨hzP, trivial⟩, hzle⟩
    exact starRel_trans_of_forall e hzW hmW fun z₀ b₀ m₀ hzb hbm ↦ hbm.2.2 z₀ hzb.1 hzb.2

/-- **Internal Minimum Transfer**: in a well-founded linear order (`WellFoundedLT`), every
nonempty internal subset `starPred e P` has a minimum element. -/
theorem exists_min_starPred [WellFoundedLT α] (P : α → Prop) {x₀ : M} (hx₀ : starPred e P x₀) :
    ∃ m : M, starPred e P m ∧ ∀ z : M, starPred e P z → starRel e (· ≤ ·) m z := by
  classical
  let MinW (m₀ : α) : Prop := P m₀ ∧ ∀ z₀ : α, P z₀ → m₀ ≤ z₀
  have hmin : ∀ a₀ _ : α, P a₀ → ∃ m₀ : α, MinW m₀ := fun a₀ _ ha₀ ↦
    ⟨WellFoundedLT.min {a | P a} ⟨a₀, ha₀⟩,
      WellFounded.min_mem wellFounded_lt {a | P a} ⟨a₀, ha₀⟩, fun _ hz ↦ WellFoundedLT.min_le hz⟩
  have hxx : starRel e (fun a₀ _ ↦ P a₀) x₀ x₀ := by
    have hprod : {p : α × α | P p.1} = {a | P a} ×ˢ Set.univ := by ext p; simp
    rw [starRel_iff, hprod, starRel₂_prod, starSet_univ]; exact ⟨hx₀, trivial⟩
  obtain ⟨m, hm⟩ := exists_starRel_right_of_forall e (R₂ := fun _ m₀ ↦ MinW m₀) hxx hmin
  have hmW : starPred e MinW m := by
    have hprod : {p : α × α | MinW p.2} = Set.univ ×ˢ {a | MinW a} := by ext p; simp
    rw [starRel_iff, hprod, starRel₂_prod, starSet_univ] at hm; exact hm.2
  refine ⟨m, starPred_imp_of_forall e (fun (_ : α) hw ↦ hw.1) hmW, fun z hzP ↦ ?_⟩
  have hmz : starRel e (fun m₀ z₀ ↦ MinW m₀ ∧ P z₀) m z := by
    rw [starRel_iff, show {p : α × α | MinW p.1 ∧ P p.2} = {a | MinW a} ×ˢ {a | P a} from rfl,
      starRel₂_prod]
    exact ⟨hmW, hzP⟩
  exact starRel_imp_of_forall e (fun _ z₀ h ↦ h.1.2 z₀ h.2) hmz

end LinearOrder

end OrderAndExtremumTransfer

end fullOn

section MonsterModel

open Cardinal fullOn

/-- The saturation cardinal `(2 ^ #(Ultrafilter α))⁺` for the canonical monster extension of `α`.
-/
noncomputable def monsterKappa (α : Type u) : Cardinal.{u} := Order.succ (2 ^ #(Ultrafilter α))

/-- Definitional unfolding of `FirstOrder.Language.monsterKappa`. -/
lemma monsterKappa_def (α : Type u) :
    monsterKappa α = Order.succ (2 ^ #(Ultrafilter α)) := rfl

/-- Canonical `(2 ^ #(Ultrafilter α))⁺`-saturated monster extension `*(α)` over `fullOn α`. -/
def MonsterExt (α : Type u) : Type u := (fullOn α).KappaSaturatedExtension (monsterKappa α) α

/-- Canonical `(fullOn α).Structure` instance on `FirstOrder.Language.MonsterExt`. -/
noncomputable instance instStructureMonsterExt (α : Type u) :
    (fullOn α).Structure (MonsterExt α) :=
  (fullOn α).instStructureKappaSaturatedExtension (monsterKappa α) α

/-- Canonical elementary embedding `α ↪ₑ[fullOn α] MonsterExt α`. -/
noncomputable def MonsterExt.emb (α : Type u) : α ↪ₑ[fullOn α] MonsterExt α :=
  (fullOn α).kappaSaturatedEmbedding (monsterKappa α) α

/-- `FirstOrder.Language.MonsterExt α` is `monsterKappa α`-saturated over `fullOn α`. -/
theorem MonsterExt.isLambdaSaturated (α : Type u) :
    (fullOn α).IsLambdaSaturated (MonsterExt α) (monsterKappa α) :=
  (fullOn α).isLambdaSaturated_kappaSaturatedExtension (monsterKappa α) α

/-- The cardinality `#(Ultrafilter α)` is strictly less than `monsterKappa α`. -/
theorem MonsterExt.card_ultrafilter_lt_kappa (α : Type u) : #(Ultrafilter α) < monsterKappa α :=
  (Cardinal.cantor #(Ultrafilter α)).trans (Order.lt_succ _)

private lemma pure_ultrafilter_injective (α : Type u) :
    Function.Injective (pure : α → Ultrafilter α) := fun a b h ↦ by
  have hm : ({a} : Set α) ∈ (pure b : Ultrafilter α) := h ▸ Ultrafilter.mem_pure.mpr rfl
  exact (Ultrafilter.mem_pure.mp hm).symm

/-- For any infinite base type `α`, `ℵ₀ ≤ monsterKappa α`. -/
theorem MonsterExt.aleph0_le_kappa (α : Type u) [Infinite α] : ℵ₀ ≤ monsterKappa α :=
  (Cardinal.aleph0_le_mk α).trans ((Cardinal.mk_le_of_injective
    (pure_ultrafilter_injective α)).trans (MonsterExt.card_ultrafilter_lt_kappa α).le)

/-- For any infinite base type `α`, `FirstOrder.Language.MonsterExt α` is `ℵ₁`-saturated over
`fullOn α`. -/
theorem MonsterExt.isLambdaSaturated_aleph1 (α : Type u) [Infinite α] :
    (fullOn α).IsLambdaSaturated (MonsterExt α) ℵ₁ := by
  have hlt : ℵ₀ < 2 ^ #(Ultrafilter α) :=
    ((Cardinal.aleph0_le_mk α).trans
      (Cardinal.mk_le_of_injective (pure_ultrafilter_injective α))).trans_lt
      (Cardinal.cantor #(Ultrafilter α))
  exact (MonsterExt.isLambdaSaturated α).mono
    ((Cardinal.succ_aleph0 ▸ Order.succ_le_of_lt hlt).trans (Order.le_succ _))

/-- `FirstOrder.Language.MonsterExt α` inherits `Nonempty` from `α`. -/
theorem MonsterExt.nonempty (α : Type u) [Nonempty α] : Nonempty (MonsterExt α) :=
  (MonsterExt.emb α).nonempty_iff.mpr ‹Nonempty α›

/-- Global `Nonempty` instance on `FirstOrder.Language.MonsterExt`. -/
instance instNonemptyMonsterExt (α : Type u) [Nonempty α] : Nonempty (MonsterExt α) :=
  MonsterExt.nonempty α

/-- `FirstOrder.Language.MonsterExt α` inherits `Nontrivial` from `α`. -/
theorem MonsterExt.nontrivial (α : Type u) [Nontrivial α] : Nontrivial (MonsterExt α) :=
  (MonsterExt.emb α).injective.nontrivial

/-- Global `Nontrivial` instance on `FirstOrder.Language.MonsterExt`. -/
instance instNontrivialMonsterExt (α : Type u) [Nontrivial α] : Nontrivial (MonsterExt α) :=
  MonsterExt.nontrivial α

/-- `FirstOrder.Language.MonsterExt α` inherits `Infinite` from `α`. -/
theorem MonsterExt.infinite (α : Type u) [Infinite α] : Infinite (MonsterExt α) :=
  Infinite.of_injective _ (MonsterExt.emb α).injective

/-- Global `Infinite` instance on `FirstOrder.Language.MonsterExt`. -/
instance instInfiniteMonsterExt (α : Type u) [Infinite α] : Infinite (MonsterExt α) :=
  MonsterExt.infinite α

/-- Every infinite subset `A ⊆ α` gains a nonstandard element in `*A \ range(emb α)` inside
`FirstOrder.Language.MonsterExt α`. -/
theorem MonsterExt.exists_mem_starSet_notMem_range_of_infinite {α : Type u} {A : Set α}
    (hA : A.Infinite) :
    ∃ x : MonsterExt α, x ∈ starSet (MonsterExt.emb α) A ∧
      x ∉ Set.range (MonsterExt.emb α) := by
  let R : (fullOn α).Relations 1 := fun v ↦ v 0 ∈ A
  let φ : (fullOn α).Formula (Empty ⊕ Fin 1) := R.formula₁ (Term.var (Sum.inr 0))
  let XM : Set (Fin 1 → α) := {v | φ.Realize (Sum.elim Empty.elim v)}
  have hXM_iff : ∀ v : Fin 1 → α, v ∈ XM ↔ v 0 ∈ A := fun v ↦ by simp [XM, φ]; rfl
  have hbij : ↥XM ≃ ↥A :=
    { toFun := fun v ↦ ⟨v.1 0, (hXM_iff v.1).mp v.2⟩
      invFun := fun a ↦ ⟨fun _ ↦ a.1, (hXM_iff _).mpr a.2⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ congr_arg v.1 (Subsingleton.elim 0 i))
      right_inv := fun _ ↦ rfl }
  have _ : Infinite ↥A := hA.to_subtype
  have _ : Infinite ↥XM := (Equiv.infinite_iff hbij).mpr inferInstance
  have hinf : XM.Infinite := Set.infinite_coe_iff.mp inferInstance
  have hcardA : #A < monsterKappa α :=
    ((Cardinal.mk_set_le A).trans
      (Cardinal.mk_le_of_injective (pure_ultrafilter_injective α))).trans_lt
      (MonsterExt.card_ultrafilter_lt_kappa α)
  have hcard : Cardinal.lift.{u} #XM < Cardinal.lift.{u} (monsterKappa α) := by
    simpa only [Cardinal.lift_id, Cardinal.mk_congr hbij] using hcardA
  obtain ⟨y, hyφ, hynot⟩ := (MonsterExt.emb α).exists_notMem_image_of_infinite_definable
    (MonsterExt.isLambdaSaturated α) Empty.elim φ hinf hcard
  have hy_star : y 0 ∈ starSet (MonsterExt.emb α) A := by
    simp only [φ, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr] at hyφ
    rwa [mem_starSet_iff_relMap]
  refine ⟨y 0, hy_star, fun ⟨a, ha⟩ ↦ hynot ?_⟩
  refine ⟨fun _ ↦ a, ?_, funext fun i ↦ ha.trans (congr_arg y (Subsingleton.elim 0 i))⟩
  rw [Set.mem_ofPred_eq, Formula.realize_rel₁]
  exact (starSet_const (MonsterExt.emb α) A a).mp (ha ▸ hy_star)

/-- For any infinite base type `α`, `FirstOrder.Language.MonsterExt α` contains nonstandard elements
outside the range of the canonical elementary embedding. -/
theorem MonsterExt.exists_notMem_range_of_infinite (α : Type u) [Infinite α] :
    ∃ x : MonsterExt α, x ∉ Set.range (MonsterExt.emb α) := by
  obtain ⟨x, -, hx⟩ :=
    MonsterExt.exists_mem_starSet_notMem_range_of_infinite (α := α) (Set.infinite_univ (α := α))
  exact ⟨x, hx⟩

end MonsterModel

end FirstOrder.Language
