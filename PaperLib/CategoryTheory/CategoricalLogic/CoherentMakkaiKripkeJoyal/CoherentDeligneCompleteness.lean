module

public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Small.Defs
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Quotients
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases

/-!
# Coherent First-Order Logic and Countable Deligne / Joyal–Tierney Completeness

Coherent first-order syntax, Tarskian semantics, deductive sequent calculus `CoherentProvable`,
soundness in `Type*` structures, and Deligne / Joyal–Tierney completeness for countable coherent
theories `joyalTierney_countableCoherent_enoughModels`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentFormula`: first-order coherent formulas
  (`⊤`, `⊥`, `=`, atomic relations, `∧`, `∨`, `∃`).
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentSequent` and
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentTheory`: coherent sequents `φ ⊢ ψ` and theories.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentProvable`: deductive sequent calculus for
  coherent logic.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.CoherentProvable.soundness_type`: soundness of
  `CoherentProvable` in every classical `Type*` model.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.joyalTierney_countableCoherent_enoughModels`: Deligne /
  Joyal–Tierney completeness theorem for countable coherent theories.

## References

* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 2, Part D, Ch. D1,
  Oxford University Press, 2002.
* M. Makkai and G. E. Reyes, *First Order Categorical Logic*, Lecture Notes in Mathematics 611,
  Springer, 1977.
-/

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

open FirstOrder FirstOrder.Language

universe w v u v₁ u₁

/-! ### 1. Coherent Syntax, Semantics, and Deductive Calculus -/

/-- A coherent formula over `L` in `n` free variables (`Fin n`); in `ex φ`, the bound variable
is at `Fin.last n`. -/
inductive CoherentFormula (L : FirstOrder.Language.{u, v}) : ℕ → Type max u v
  | top {n : ℕ} : CoherentFormula L n | bot {n : ℕ} : CoherentFormula L n
  | eq {n : ℕ} (t₁ t₂ : L.Term (Fin n)) : CoherentFormula L n
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)) : CoherentFormula L n
  | and {n : ℕ} (φ ψ : CoherentFormula L n) : CoherentFormula L n
  | or {n : ℕ} (φ ψ : CoherentFormula L n) : CoherentFormula L n
  | ex {n : ℕ} (φ : CoherentFormula L (n + 1)) : CoherentFormula L n

namespace CoherentFormula
variable {L : FirstOrder.Language.{u, v}}

/-- Concatenates an `m`-tuple and an `n`-tuple into an `(m + n)`-tuple. -/
@[expose] def joinVec {α : Type*} {m n : ℕ} (v : Fin m → α) (w : Fin n → α) : Fin (m + n) → α :=
  Fin.addCases (m := m) (n := n) v w

@[simp] lemma joinVec_castAdd {α : Type*} {m n : ℕ} (v : Fin m → α) (w : Fin n → α)
    (i : Fin m) : joinVec v w (Fin.castAdd n i) = v i := Fin.addCases_left i

@[simp] lemma joinVec_natAdd {α : Type*} {m n : ℕ} (v : Fin m → α) (w : Fin n → α)
    (j : Fin n) : joinVec v w (Fin.natAdd m j) = w j := Fin.addCases_right j

lemma joinVec_lt {α : Type*} {m n : ℕ} (v : Fin m → α) (w : Fin n → α) (i : Fin (m + n))
    (h : (i : ℕ) < m) : joinVec v w i = v ⟨i, h⟩ := by simp [joinVec, Fin.addCases, h]; rfl

lemma joinVec_ge {α : Type*} {m n : ℕ} (v : Fin m → α) (w : Fin n → α) (i : Fin (m + n))
    (h : m ≤ (i : ℕ)) : joinVec v w i = w ⟨i - m, Nat.sub_lt_left_of_lt_add h i.isLt⟩ := by
  simp [joinVec, Fin.addCases, Nat.not_lt.mpr h]; rfl

lemma joinVec_ext {α : Type*} {m n : ℕ} {f g : Fin (m + n) → α}
    (hl : ∀ i, f (Fin.castAdd n i) = g (Fin.castAdd n i))
    (hr : ∀ j, f (Fin.natAdd m j) = g (Fin.natAdd m j)) : f = g :=
  funext fun x ↦ Fin.addCases (m := m) (n := n) hl hr x

/-- Lifts a parallel term substitution across one bound existential variable. -/
@[expose] def liftSubst {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    Fin (m + 1) → L.Term (Fin (n + 1)) :=
  Fin.snoc (fun i ↦ (σ i).relabel Fin.castSucc) (Term.var (Fin.last n))

@[simp] lemma liftSubst_castSucc {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (i : Fin m) :
    liftSubst σ i.castSucc = (σ i).relabel Fin.castSucc := Fin.snoc_castSucc _ _ _

@[simp] lemma liftSubst_last {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    liftSubst σ (Fin.last m) = Term.var (Fin.last n) := Fin.snoc_last _ _

/-- Capture-avoiding parallel term substitution. -/
@[expose] def subst : ∀ {m n : ℕ} (_σ : Fin m → L.Term (Fin n)),
    CoherentFormula L m → CoherentFormula L n
  | _, _, _, .top => .top | _, _, _, .bot => .bot
  | _, _, σ, .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .rel R ts => .rel R (fun i ↦ (ts i).subst σ)
  | _, _, σ, .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | _, _, σ, .or φ ψ => .or (subst σ φ) (subst σ ψ)
  | _, _, σ, .ex φ => .ex (subst (liftSubst σ) φ)

@[simp] lemma subst_top {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    subst σ (.top : CoherentFormula L m) = .top := rfl

@[simp] lemma subst_bot {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    subst σ (.bot : CoherentFormula L m) = .bot := rfl

@[simp] lemma subst_eq {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (t₁ t₂ : L.Term (Fin m)) :
    subst σ (.eq t₁ t₂) = .eq (t₁.subst σ) (t₂.subst σ) := rfl

@[simp] lemma subst_rel {m n l : ℕ} (σ : Fin m → L.Term (Fin n)) (R : L.Relations l)
    (ts : Fin l → L.Term (Fin m)) :
    subst σ (.rel R ts) = .rel R (fun i ↦ (ts i).subst σ) := rfl

@[simp] lemma subst_and {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (φ ψ : CoherentFormula L m) :
    subst σ (.and φ ψ) = .and (subst σ φ) (subst σ ψ) := rfl

@[simp] lemma subst_or {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (φ ψ : CoherentFormula L m) :
    subst σ (.or φ ψ) = .or (subst σ φ) (subst σ ψ) := rfl

@[simp] lemma subst_ex {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (φ : CoherentFormula L (m + 1)) :
    subst σ (.ex φ) = .ex (subst (liftSubst σ) φ) := rfl

/-- Relabels the free variables of a coherent formula along `ρ : Fin m → Fin n`. -/
@[expose] def relabel {m n : ℕ} (ρ : Fin m → Fin n) (φ : CoherentFormula L m) :
    CoherentFormula L n := subst (Term.var ∘ ρ) φ

lemma relabel_def {m n : ℕ} (ρ : Fin m → Fin n) (φ : CoherentFormula L m) :
    relabel ρ φ = subst (Term.var ∘ ρ) φ := rfl

/-- Weakens a coherent formula in `n` variables to `n + 1` variables by inserting a fresh last
variable. -/
@[expose] def weaken {n : ℕ} (φ : CoherentFormula L n) : CoherentFormula L (n + 1) :=
  relabel Fin.castSucc φ

lemma weaken_def {n : ℕ} (φ : CoherentFormula L n) : weaken φ = relabel Fin.castSucc φ := rfl

private lemma term_subst_var {α : Type*} (t : L.Term α) : t.subst Term.var = t := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private lemma term_relabel_eq_subst {α β : Type*} (ρ : α → β) (t : L.Term α) :
    t.relabel ρ = t.subst (Term.var ∘ ρ) := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private lemma term_subst_subst {α β γ : Type*} (σ : α → L.Term β) (τ : β → L.Term γ)
    (t : L.Term α) : (t.subst σ).subst τ = t.subst (fun i ↦ (σ i).subst τ) := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

private lemma term_subst_relabel {α β γ : Type*} (ρ : α → β) (σ : β → L.Term γ)
    (t : L.Term α) : (t.relabel ρ).subst σ = t.subst (σ ∘ ρ) := by
  rw [term_relabel_eq_subst, term_subst_subst]; rfl

private lemma term_relabel_subst {α β γ : Type*} (σ : α → L.Term β) (ρ : β → γ)
    (t : L.Term α) : (t.subst σ).relabel ρ = t.subst (fun i ↦ (σ i).relabel ρ) := by
  rw [term_relabel_eq_subst, term_subst_subst]; congr 1; funext i
  exact (term_relabel_eq_subst ρ (σ i)).symm

@[simp] lemma relabel_eq {m n : ℕ} (ρ : Fin m → Fin n) (t₁ t₂ : L.Term (Fin m)) :
    relabel ρ (.eq t₁ t₂) = .eq (t₁.relabel ρ) (t₂.relabel ρ) := by
  simp only [relabel, subst, term_relabel_eq_subst]

@[simp] lemma relabel_rel {m n l : ℕ} (ρ : Fin m → Fin n) (R : L.Relations l)
    (ts : Fin l → L.Term (Fin m)) :
    relabel ρ (.rel R ts) = .rel R (fun i ↦ (ts i).relabel ρ) := by
  simp only [relabel, subst, term_relabel_eq_subst]

@[simp] theorem subst_var {n : ℕ} (φ : CoherentFormula L n) : subst Term.var φ = φ := by
  induction φ with
  | @ex m _ ih =>
    have h : liftSubst (Term.var : Fin m → L.Term (Fin m)) = Term.var :=
      funext fun x ↦ Fin.lastCases (by simp [liftSubst]) (fun _ ↦ by simp [liftSubst]) x
    simp only [subst, h, ih]
  | _ => simp_all [subst, term_subst_var]

@[simp] theorem subst_subst {m n k : ℕ} (σ : Fin m → L.Term (Fin n)) (τ : Fin n → L.Term (Fin k))
    (φ : CoherentFormula L m) : subst τ (subst σ φ) = subst (fun i ↦ (σ i).subst τ) φ := by
  induction φ generalizing n k with
  | ex _ ih =>
    simp only [subst, ih]; congr 2; exact funext fun x ↦ Fin.lastCases (by simp [liftSubst])
      (fun _ ↦ by simp [liftSubst, term_subst_relabel, term_relabel_subst, Function.comp_def]) x
  | _ => simp_all [subst, term_subst_subst]

@[simp] theorem relabel_id {n : ℕ} (φ : CoherentFormula L n) : relabel id φ = φ := subst_var φ

@[simp] theorem relabel_relabel {m n k : ℕ} (ρ : Fin m → Fin n) (τ : Fin n → Fin k)
    (φ : CoherentFormula L m) : relabel τ (relabel ρ φ) = relabel (τ ∘ ρ) φ := by
  simp only [relabel, subst_subst]; rfl

@[simp] lemma relabel_ex {m n : ℕ} (ρ : Fin m → Fin n) (φ : CoherentFormula L (m + 1)) :
    relabel ρ (.ex φ) = .ex (relabel (Fin.snoc (Fin.castSucc ∘ ρ) (Fin.last n)) φ) := by
  simp only [relabel, subst]; congr 2
  exact funext fun x ↦ Fin.lastCases (by simp [liftSubst]) (fun _ ↦ by simp [liftSubst]) x

/-- Existentially quantifies the trailing `k` variables of a coherent formula in `m + k`
variables. -/
@[expose] def exMany {m : ℕ} : ∀ k : ℕ, CoherentFormula L (m + k) → CoherentFormula L m
  | 0, φ => φ | k + 1, φ => exMany k (.ex φ)

@[simp] lemma exMany_zero {m : ℕ} (φ : CoherentFormula L (m + 0)) : exMany 0 φ = φ := rfl

@[simp] lemma exMany_succ {m k : ℕ} (φ : CoherentFormula L (m + (k + 1))) :
    exMany (k + 1) φ = exMany k (.ex φ) := rfl

/-- Swaps the leading `m` indices with the trailing `n` indices in `Fin (m + n)`. -/
@[expose] def swapAdd (m n : ℕ) : Fin (m + n) → Fin (n + m) :=
  joinVec (Fin.natAdd n) (Fin.castAdd m)

@[simp] lemma swapAdd_castAdd (m n : ℕ) (i : Fin m) :
    swapAdd m n (Fin.castAdd n i) = Fin.natAdd n i :=
  joinVec_castAdd _ _ i

@[simp] lemma swapAdd_natAdd (m n : ℕ) (j : Fin n) :
    swapAdd m n (Fin.natAdd m j) = Fin.castAdd m j :=
  joinVec_natAdd _ _ j

/-- Existentially quantifies the leading `m` variables of a coherent formula in `m + n`
variables. -/
@[expose] def exManyLeft (m : ℕ) {n : ℕ} (φ : CoherentFormula L (m + n)) : CoherentFormula L n :=
  exMany m (relabel (swapAdd m n) φ)

lemma exManyLeft_eq_exMany (m : ℕ) {n : ℕ} (φ : CoherentFormula L (m + n)) :
    exManyLeft m φ = exMany m (relabel (swapAdd m n) φ) := rfl

/-- Finite conjunction of a `Fin k`-indexed family of coherent formulas. -/
@[expose] def bigAnd {m : ℕ} : ∀ {k : ℕ}, (Fin k → CoherentFormula L m) → CoherentFormula L m
  | 0, _ => .top | _ + 1, f => .and (bigAnd (f ∘ Fin.castSucc)) (f (Fin.last _))

@[simp] lemma bigAnd_zero {m : ℕ} (f : Fin 0 → CoherentFormula L m) : bigAnd f = .top := rfl

@[simp] lemma bigAnd_succ {m k : ℕ} (f : Fin (k + 1) → CoherentFormula L m) :
    bigAnd f = .and (bigAnd (f ∘ Fin.castSucc)) (f (Fin.last k)) := rfl

/-- Finite disjunction of a `Fin k`-indexed family of coherent formulas. -/
@[expose] def bigOr {m : ℕ} : ∀ {k : ℕ}, (Fin k → CoherentFormula L m) → CoherentFormula L m
  | 0, _ => .bot | _ + 1, f => .or (bigOr (f ∘ Fin.castSucc)) (f (Fin.last _))

@[simp] lemma bigOr_zero {m : ℕ} (f : Fin 0 → CoherentFormula L m) : bigOr f = .bot := rfl

@[simp] lemma bigOr_succ {m k : ℕ} (f : Fin (k + 1) → CoherentFormula L m) :
    bigOr f = .or (bigOr (f ∘ Fin.castSucc)) (f (Fin.last k)) := rfl

@[simp] lemma relabel_bigAnd {m n k : ℕ} (ρ : Fin m → Fin n) (f : Fin k → CoherentFormula L m) :
    relabel ρ (bigAnd f) = bigAnd (fun i ↦ relabel ρ (f i)) := by
  induction k with | zero => rfl | succ _ ih => exact congrArg₂ CoherentFormula.and (ih _) rfl

@[simp] lemma relabel_bigOr {m n k : ℕ} (ρ : Fin m → Fin n) (f : Fin k → CoherentFormula L m) :
    relabel ρ (bigOr f) = bigOr (fun i ↦ relabel ρ (f i)) := by
  induction k with | zero => rfl | succ _ ih => exact congrArg₂ CoherentFormula.or (ih _) rfl

@[simp] lemma subst_bigAnd {m n k : ℕ} (σ : Fin m → L.Term (Fin n))
    (f : Fin k → CoherentFormula L m) : subst σ (bigAnd f) = bigAnd (fun i ↦ subst σ (f i)) := by
  induction k with | zero => rfl | succ _ ih => simp [bigAnd, ih]; rfl

/-- Satisfaction of a coherent formula in an `L`-structure `M`. -/
@[expose] def Realize {M : Type w} [L.Structure M] :
    ∀ {n : ℕ}, CoherentFormula L n → (Fin n → M) → Prop
  | _, .top, _ => True | _, .bot, _ => False
  | _, .eq t₁ t₂, v => t₁.realize v = t₂.realize v
  | _, .rel R ts, v => Structure.RelMap R (fun i ↦ (ts i).realize v)
  | _, .and φ ψ, v => Realize φ v ∧ Realize ψ v | _, .or φ ψ, v => Realize φ v ∨ Realize ψ v
  | _, .ex φ, v => ∃ a : M, Realize φ (Fin.snoc v a)

@[simp] theorem realize_subst {M : Type w} [L.Structure M] {m n : ℕ} (σ : Fin m → L.Term (Fin n))
    (φ : CoherentFormula L m) (v : Fin n → M) :
    (subst σ φ).Realize v ↔ φ.Realize (fun i ↦ (σ i).realize v) := by
  induction φ generalizing n with
  | ex _ ih =>
    simp only [subst, Realize]; refine exists_congr fun a ↦ ?_; rw [ih]
    rw [show (fun i ↦ Term.realize (Fin.snoc v a) (liftSubst σ i)) =
        Fin.snoc (fun i ↦ Term.realize v (σ i)) a from
      funext fun x ↦ Fin.lastCases (by simp [liftSubst]) (fun _ ↦ by simp [liftSubst]) x]
  | _ => simp_all [subst, Realize, Term.realize_subst]

@[simp] theorem realize_relabel {M : Type w} [L.Structure M] {m n : ℕ} (ρ : Fin m → Fin n)
    (φ : CoherentFormula L m) (v : Fin n → M) :
    (relabel ρ φ).Realize v ↔ φ.Realize (v ∘ ρ) := by
  simpa only [relabel, Function.comp_def, Term.realize] using realize_subst (Term.var ∘ ρ) φ v

private lemma joinVec_snoc {α : Type*} {m k : ℕ} (v : Fin m → α) (w : Fin k → α) (a : α) :
    Fin.snoc (joinVec v w) a = joinVec v (Fin.snoc w a) := by
  refine joinVec_ext (m := m) (n := k + 1) (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [joinVec_castAdd,
      show (Fin.castAdd (k + 1) i : Fin (m + k + 1)) = (Fin.castAdd k i).castSucc from rfl,
      Fin.snoc_castSucc, joinVec_castAdd]
  · refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simp only [joinVec_natAdd, Fin.snoc_last]
      rw [show (Fin.natAdd m (Fin.last k) : Fin (m + k + 1)) = Fin.last (m + k) from
        Fin.ext (by simp)]
      simp [Fin.snoc]
    · rw [joinVec_natAdd, Fin.snoc_castSucc,
        show (Fin.natAdd m r.castSucc : Fin (m + k + 1)) = (Fin.natAdd m r).castSucc from
          Fin.ext (by simp), Fin.snoc_castSucc, joinVec_natAdd]

@[simp] theorem realize_exMany {M : Type w} [L.Structure M] {m k : ℕ}
    (φ : CoherentFormula L (m + k)) (v : Fin m → M) :
    (exMany k φ).Realize v ↔ ∃ w : Fin k → M, φ.Realize (joinVec v w) := by
  induction k with
  | zero => simp only [exMany]; exact ⟨fun h ↦ ⟨Fin.elim0, by
      convert h using 1; exact funext fun i ↦ joinVec_castAdd v _ i⟩,
    fun ⟨w, hw⟩ ↦ by convert hw using 1; exact funext fun i ↦ (joinVec_castAdd v w i).symm⟩
  | succ k ih =>
    simp only [exMany, ih, Realize]
    exact ⟨fun ⟨w, a, h⟩ ↦ ⟨Fin.snoc w a, joinVec_snoc v w a ▸ h⟩,
      fun ⟨w, h⟩ ↦ ⟨w ∘ Fin.castSucc, w (Fin.last k), by
        rw [joinVec_snoc]; convert h using 2
        exact funext fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x⟩⟩

@[simp] theorem realize_exManyLeft {M : Type w} [L.Structure M] {m n : ℕ}
    (φ : CoherentFormula L (m + n)) (w : Fin n → M) :
    (exManyLeft m φ).Realize w ↔ ∃ v : Fin m → M, φ.Realize (joinVec v w) := by
  rw [exManyLeft, realize_exMany]; refine exists_congr fun v ↦ ?_; rw [realize_relabel]
  rw [show joinVec w v ∘ swapAdd m n = joinVec v w from
    joinVec_ext (fun _ ↦ by simp [swapAdd]) (fun _ ↦ by simp [swapAdd])]

@[simp] theorem realize_bigAnd {M : Type w} [L.Structure M] {m k : ℕ}
    (f : Fin k → CoherentFormula L m) (v : Fin m → M) :
    (bigAnd f).Realize v ↔ ∀ i : Fin k, (f i).Realize v := by
  induction k with
  | zero => simp [bigAnd, Realize]
  | succ _ ih => simp only [bigAnd, Realize, ih, Function.comp_def]; exact
      ⟨fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i, fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last _)⟩⟩

@[simp] theorem realize_bigOr {M : Type w} [L.Structure M] {m k : ℕ}
    (f : Fin k → CoherentFormula L m) (v : Fin m → M) :
    (bigOr f).Realize v ↔ ∃ i : Fin k, (f i).Realize v := by
  induction k with
  | zero => simp [bigOr, Realize]
  | succ k ih =>
    simp only [bigOr, Realize, ih, Function.comp_def]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨_, hi⟩) fun h ↦ ⟨Fin.last k, h⟩,
      fun ⟨i, hi⟩ ↦ Fin.lastCases Or.inr (fun j h ↦ Or.inl ⟨j, h⟩) i hi⟩

private def depth : ∀ {n : ℕ}, CoherentFormula L n → ℕ
  | _, .top | _, .bot | _, .eq _ _ | _, .rel _ _ => 0
  | _, .and φ ψ | _, .or φ ψ => max (depth φ) (depth ψ) + 1 | _, .ex φ => depth φ + 1

private theorem countable_sigma [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L.Relations n)] : Countable (Σ n, CoherentFormula L n) := by
  have _ : ∀ k, Countable (L.Functions k) := fun k ↦ Function.Injective.countable
    (f := fun f ↦ (⟨k, f⟩ : Σ m, L.Functions m)) fun _ _ h ↦ by cases h; rfl
  have _ : ∀ n : ℕ, Countable (L.Term (Fin n)) := fun _ ↦ inferInstance
  have _ : ∀ l : ℕ, Countable (L.Relations l) := fun l ↦ Function.Injective.countable
    (f := fun R ↦ (⟨l, R⟩ : Σ m, L.Relations m)) fun _ _ h ↦ by cases h; rfl
  have _ : ∀ d : ℕ, Countable { p : Σ n, CoherentFormula L n // p.2.depth < d } := by
    intro d; induction d with
    | zero => exact ⟨⟨fun x ↦ (Nat.not_lt_zero _ x.2).elim, fun x ↦ (Nat.not_lt_zero _ x.2).elim⟩⟩
    | succ d ih =>
      let S := { p : Σ n, CoherentFormula L n // p.2.depth < d }
      let encS : { p : Σ n, CoherentFormula L n // p.2.depth < d + 1 } → ℕ ⊕ ℕ ⊕
          (Σ n, L.Term (Fin n) × L.Term (Fin n)) ⊕
          (Σ n l, L.Relations l × (Fin l → L.Term (Fin n))) ⊕ (S × S) ⊕ (S × S) ⊕ S
        | ⟨⟨n, .top⟩, _⟩ => .inl n | ⟨⟨n, .bot⟩, _⟩ => .inr (.inl n)
        | ⟨⟨n, .eq t₁ t₂⟩, _⟩ => .inr (.inr (.inl ⟨n, t₁, t₂⟩))
        | ⟨⟨n, .rel R ts⟩, _⟩ => .inr (.inr (.inr (.inl ⟨n, _, R, ts⟩)))
        | ⟨⟨n, .and φ ψ⟩, h⟩ => .inr (.inr (.inr (.inr (.inl
            (⟨⟨n, φ⟩, lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_lt_succ h)⟩,
             ⟨⟨n, ψ⟩, lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_lt_succ h)⟩)))))
        | ⟨⟨n, .or φ ψ⟩, h⟩ => .inr (.inr (.inr (.inr (.inr (.inl
            (⟨⟨n, φ⟩, lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_lt_succ h)⟩,
             ⟨⟨n, ψ⟩, lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_lt_succ h)⟩))))))
        | ⟨⟨n, .ex φ⟩, h⟩ => .inr (.inr (.inr (.inr (.inr (.inr
            ⟨⟨n + 1, φ⟩, Nat.lt_of_succ_lt_succ h⟩)))))
      refine Function.Injective.countable (f := encS) fun ⟨⟨_, φa⟩, _⟩ ⟨⟨_, φb⟩, _⟩ hab ↦ ?_
      cases φa <;> cases φb <;> simp only [encS, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq, Sigma.mk.injEq] at hab
      all_goals (try (subst hab; rfl))
      · rcases hab with ⟨rfl, rfl, rfl⟩; rfl
      · rcases hab with ⟨rfl, rfl, rfl, rfl⟩; rfl
      · rcases hab with ⟨h1, h2⟩; cases h1; cases h2; rfl
      · rcases hab with ⟨h1, h2⟩; cases h1; cases h2; rfl
      · cases hab; rfl
  exact Function.Injective.countable (f := fun p : Σ n, CoherentFormula L n ↦
    (⟨p.2.depth + 1, ⟨p, Nat.lt_succ_self _⟩⟩ :
      Σ d, { q : Σ n, CoherentFormula L n // q.2.depth < d }))
    fun _ _ h ↦ congrArg (fun x ↦ x.2.1) h
end CoherentFormula

/-- A coherent sequent `φ ⊢_{x₁,…,xₙ} ψ` in a first-order language `L`. -/
structure CoherentSequent (L : FirstOrder.Language.{u, v}) where
  /-- Number of free variables in the context of the sequent. -/
  arity : ℕ
  /-- Antecedent coherent formula `φ`. -/
  antecedent : CoherentFormula L arity
  /-- Consequent coherent formula `ψ`. -/
  consequent : CoherentFormula L arity

/-- A coherent theory over `L`: a set of coherent sequents. -/
abbrev CoherentTheory (L : FirstOrder.Language.{u, v}) : Type max u v := Set (CoherentSequent L)

namespace CoherentSequent
variable {L : FirstOrder.Language.{u, v}}
/-- Satisfaction of a coherent sequent in a classical `L`-structure `M`. -/
def Satisfies (s : CoherentSequent L) (M : Type w) [L.Structure M] : Prop :=
  ∀ v : Fin s.arity → M, s.antecedent.Realize v → s.consequent.Realize v

theorem satisfies_def (s : CoherentSequent L) (M : Type w) [L.Structure M] :
    s.Satisfies M ↔ ∀ v : Fin s.arity → M, s.antecedent.Realize v → s.consequent.Realize v :=
  Iff.rfl
end CoherentSequent

namespace CoherentTheory
variable {L : FirstOrder.Language.{u, v}}
/-- Predicate expressing that an `L`-structure `M` is a classical model of the coherent
theory `T`. -/
def Model (T : CoherentTheory L) (M : Type w) [L.Structure M] : Prop := ∀ s ∈ T, s.Satisfies M

theorem model_def (T : CoherentTheory L) (M : Type w) [L.Structure M] :
    T.Model M ↔ ∀ s ∈ T, s.Satisfies M := Iff.rfl
end CoherentTheory

/-- Coherent sequent calculus `φ ⊢_T ψ` for a coherent theory `T`. -/
inductive CoherentProvable {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L) :
    ∀ {n : ℕ}, CoherentFormula L n → CoherentFormula L n → Prop
  | refl {n : ℕ} (φ : CoherentFormula L n) : CoherentProvable T φ φ
  | trans {n : ℕ} {φ ψ χ : CoherentFormula L n} :
      CoherentProvable T φ ψ → CoherentProvable T ψ χ → CoherentProvable T φ χ
  | subst {m n : ℕ} {φ ψ : CoherentFormula L m} (σ : Fin m → L.Term (Fin n)) :
      CoherentProvable T φ ψ → CoherentProvable T (φ.subst σ) (ψ.subst σ)
  | axiom_mem {s : CoherentSequent L} : s ∈ T → CoherentProvable T s.antecedent s.consequent
  | top_intro {n : ℕ} (φ : CoherentFormula L n) : CoherentProvable T φ .top
  | bot_elim {n : ℕ} (φ : CoherentFormula L n) : CoherentProvable T .bot φ
  | and_intro {n : ℕ} {χ φ ψ : CoherentFormula L n} :
      CoherentProvable T χ φ → CoherentProvable T χ ψ → CoherentProvable T χ (.and φ ψ)
  | and_elim_left {n : ℕ} (φ ψ : CoherentFormula L n) : CoherentProvable T (.and φ ψ) φ
  | and_elim_right {n : ℕ} (φ ψ : CoherentFormula L n) : CoherentProvable T (.and φ ψ) ψ
  | or_intro_left {n : ℕ} (φ ψ : CoherentFormula L n) : CoherentProvable T φ (.or φ ψ)
  | or_intro_right {n : ℕ} (φ ψ : CoherentFormula L n) : CoherentProvable T ψ (.or φ ψ)
  | or_elim {n : ℕ} {φ ψ χ : CoherentFormula L n} :
      CoherentProvable T φ χ → CoherentProvable T ψ χ → CoherentProvable T (.or φ ψ) χ
  | distrib {n : ℕ} (φ ψ χ : CoherentFormula L n) :
      CoherentProvable T (.and φ (.or ψ χ)) (.or (.and φ ψ) (.and φ χ))
  | ex_intro {n : ℕ} (φ : CoherentFormula L (n + 1)) (t : L.Term (Fin n)) :
      CoherentProvable T (φ.subst (Fin.snoc Term.var t)) (.ex φ)
  | ex_elim {n : ℕ} {φ : CoherentFormula L (n + 1)} {ψ : CoherentFormula L n} :
      CoherentProvable T φ ψ.weaken → CoherentProvable T (.ex φ) ψ
  | frobenius {n : ℕ} (φ : CoherentFormula L (n + 1)) (ψ : CoherentFormula L n) :
      CoherentProvable T (.and (.ex φ) ψ) (.ex (.and φ ψ.weaken))
  | eq_refl {n : ℕ} (t : L.Term (Fin n)) : CoherentProvable T .top (.eq t t)
  | eq_subst {n : ℕ} (t₁ t₂ : L.Term (Fin n)) (φ : CoherentFormula L (n + 1)) :
      CoherentProvable T (.and (.eq t₁ t₂) (φ.subst (Fin.snoc Term.var t₁)))
        (φ.subst (Fin.snoc Term.var t₂))

namespace CoherentProvable
variable {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}

theorem relabel {m n : ℕ} (ρ : Fin m → Fin n) {φ ψ : CoherentFormula L m}
    (h : CoherentProvable T φ ψ) : CoherentProvable T (φ.relabel ρ) (ψ.relabel ρ) :=
  subst (Term.var ∘ ρ) h

theorem weaken {n : ℕ} {φ ψ : CoherentFormula L n} (h : CoherentProvable T φ ψ) :
    CoherentProvable T φ.weaken ψ.weaken := relabel Fin.castSucc h

theorem and_mono {n : ℕ} {φ₁ φ₂ ψ₁ ψ₂ : CoherentFormula L n} (h₁ : CoherentProvable T φ₁ φ₂)
    (h₂ : CoherentProvable T ψ₁ ψ₂) : CoherentProvable T (.and φ₁ ψ₁) (.and φ₂ ψ₂) :=
  and_intro (trans (and_elim_left _ _) h₁) (trans (and_elim_right _ _) h₂)

theorem and_comm {n : ℕ} (φ ψ : CoherentFormula L n) :
    CoherentProvable T (.and φ ψ) (.and ψ φ) := and_intro (and_elim_right _ _) (and_elim_left _ _)

theorem or_mono {n : ℕ} {φ₁ φ₂ ψ₁ ψ₂ : CoherentFormula L n} (h₁ : CoherentProvable T φ₁ φ₂)
    (h₂ : CoherentProvable T ψ₁ ψ₂) : CoherentProvable T (.or φ₁ ψ₁) (.or φ₂ ψ₂) :=
  or_elim (trans h₁ (or_intro_left _ _)) (trans h₂ (or_intro_right _ _))

theorem ex_weaken {n : ℕ} (φ : CoherentFormula L (n + 1)) :
    CoherentProvable T φ (CoherentFormula.ex φ).weaken := by
  let σ : Fin (n + 2) → L.Term (Fin (n + 1)) := Fin.snoc Term.var (Term.var (Fin.last n))
  have h := ex_intro (T := T) (φ.subst (CoherentFormula.liftSubst (Term.var ∘ Fin.castSucc)))
    (Term.var (Fin.last n))
  have hs : (fun i ↦ (CoherentFormula.liftSubst (Term.var ∘ Fin.castSucc) i).subst σ) =
      Term.var := funext fun x ↦ Fin.lastCases (by simp [CoherentFormula.liftSubst, σ])
    (fun _ ↦ by simp [CoherentFormula.liftSubst, σ]) x
  rwa [CoherentFormula.subst_subst, hs, CoherentFormula.subst_var] at h

theorem ex_mono {n : ℕ} {φ ψ : CoherentFormula L (n + 1)} (h : CoherentProvable T φ ψ) :
    CoherentProvable T (.ex φ) (.ex ψ) := ex_elim (trans h (ex_weaken ψ))

theorem frobenius_right {n : ℕ} (ψ : CoherentFormula L n) (φ : CoherentFormula L (n + 1)) :
    CoherentProvable T (.and ψ (.ex φ)) (.ex (.and ψ.weaken φ)) :=
  trans (and_comm _ _) (trans (frobenius φ ψ) (ex_mono (and_comm _ _)))

theorem eq_refl' {n : ℕ} (χ : CoherentFormula L n) (t : L.Term (Fin n)) :
    CoherentProvable T χ (.eq t t) := trans (top_intro χ) (eq_refl t)

private lemma snoc_var_castSucc {n : ℕ} (t : L.Term (Fin n)) :
    Fin.snoc (Term.var : Fin n → L.Term (Fin n)) t ∘ Fin.castSucc = Term.var :=
  funext fun i ↦ Fin.snoc_castSucc _ _ i

theorem eq_symm {n : ℕ} (t₁ t₂ : L.Term (Fin n)) : CoherentProvable T (.eq t₁ t₂) (.eq t₂ t₁) := by
  have he := eq_subst (T := T) t₁ t₂ (.eq (.var (Fin.last n)) (t₁.relabel Fin.castSucc))
  simp only [CoherentFormula.subst, Term.subst, Fin.snoc_last, CoherentFormula.term_subst_relabel,
    snoc_var_castSucc, CoherentFormula.term_subst_var] at he
  exact trans (and_intro (refl _) (eq_refl' _ t₁)) he

theorem eq_trans {n : ℕ} (t₁ t₂ t₃ : L.Term (Fin n)) :
    CoherentProvable T (.and (.eq t₁ t₂) (.eq t₂ t₃)) (.eq t₁ t₃) := by
  have he := eq_subst (T := T) t₂ t₃ (.eq (t₁.relabel Fin.castSucc) (.var (Fin.last n)))
  simp only [CoherentFormula.subst, Term.subst, Fin.snoc_last, CoherentFormula.term_subst_relabel,
    snoc_var_castSucc, CoherentFormula.term_subst_var] at he
  exact trans (and_intro (and_elim_right _ _) (and_elim_left _ _)) he

private def mixSubst {m n : ℕ} (σ₁ σ₂ : Fin m → L.Term (Fin n)) (k : ℕ) :
    Fin m → L.Term (Fin n) := fun i ↦ if i.val < k then σ₂ i else σ₁ i

theorem subst_congr {m n : ℕ} {χ : CoherentFormula L n} (σ₁ σ₂ : Fin m → L.Term (Fin n))
    (heq : ∀ i : Fin m, CoherentProvable T χ (.eq (σ₁ i) (σ₂ i))) (φ : CoherentFormula L m) :
    CoherentProvable T (.and χ (φ.subst σ₁)) (φ.subst σ₂) := by
  have hstep : ∀ k ≤ m, CoherentProvable T (.and χ (φ.subst σ₁)) (φ.subst (mixSubst σ₁ σ₂ k)) := by
    intro k hk; induction k with
    | zero => exact and_elim_right _ _
    | succ k ih =>
      let i₀ : Fin m := ⟨k, hk⟩
      let ψ : CoherentFormula L (n + 1) := φ.subst fun i ↦
        if i = i₀ then Term.var (Fin.last n) else (mixSubst σ₁ σ₂ k i).relabel Fin.castSucc
      have hψ₁ : ψ.subst (Fin.snoc Term.var (σ₁ i₀)) = φ.subst (mixSubst σ₁ σ₂ k) := by
        rw [CoherentFormula.subst_subst]; congr 1; funext i; by_cases hi : i = i₀
        · subst hi; simp [mixSubst, i₀]
        · simp [hi, CoherentFormula.term_subst_relabel, CoherentFormula.term_subst_var]
      have hψ₂ : ψ.subst (Fin.snoc Term.var (σ₂ i₀)) = φ.subst (mixSubst σ₁ σ₂ (k + 1)) := by
        rw [CoherentFormula.subst_subst]; congr 1; funext i; by_cases hi : i = i₀
        · subst hi; simp [mixSubst, i₀]
        · have hlt : (i.val < k + 1) ↔ (i.val < k) := by
            have : i.val ≠ k := fun h ↦ hi (Fin.ext h); omega
          simp [hi, mixSubst, hlt, CoherentFormula.term_subst_relabel,
            CoherentFormula.term_subst_var]
      have he := eq_subst (T := T) (σ₁ i₀) (σ₂ i₀) ψ; rw [hψ₁, hψ₂] at he
      exact trans (and_intro (trans (and_elim_left _ _) (heq i₀)) (ih (Nat.le_of_lt hk))) he
  have hm : σ₂ = mixSubst σ₁ σ₂ m := funext fun i ↦ by simp [mixSubst, i.isLt]
  rw [hm]; exact hstep m le_rfl

theorem exMany_mono {m k : ℕ} {φ ψ : CoherentFormula L (m + k)}
    (h : CoherentProvable T φ ψ) :
    CoherentProvable T (CoherentFormula.exMany k φ) (CoherentFormula.exMany k ψ) := by
  induction k with | zero => exact h | succ _ ih => exact ih (ex_mono h)

theorem exMany_elim {m k : ℕ} {φ : CoherentFormula L (m + k)} {ψ : CoherentFormula L m}
    (h : CoherentProvable T φ (ψ.relabel (Fin.castAdd k))) :
    CoherentProvable T (CoherentFormula.exMany k φ) ψ := by
  induction k with
  | zero =>
    rw [show (Fin.castAdd 0 : Fin m → Fin (m + 0)) = id from funext fun _ ↦ rfl,
      CoherentFormula.relabel_id] at h
    exact h
  | succ k ih =>
    refine ih (ex_elim ?_); rw [CoherentFormula.weaken, CoherentFormula.relabel_relabel]; exact h

theorem exMany_intro {m k : ℕ} (σ : Fin k → L.Term (Fin m)) (φ : CoherentFormula L (m + k)) :
    CoherentProvable T (φ.subst (CoherentFormula.joinVec Term.var σ))
      (CoherentFormula.exMany k φ) := by
  induction k with
  | zero =>
    have h0 : CoherentFormula.joinVec (Term.var : Fin m → L.Term (Fin m)) σ = Term.var :=
      funext fun i ↦ by simpa using CoherentFormula.joinVec_castAdd (m := m) (n := 0) _ σ i
    rw [h0, CoherentFormula.subst_var]; exact refl _
  | succ k ih =>
    let tlast : L.Term (Fin (m + k)) := (σ (Fin.last k)).relabel (Fin.castAdd k)
    have h3 := trans (subst (T := T) (CoherentFormula.joinVec Term.var (σ ∘ Fin.castSucc))
      (ex_intro φ tlast)) (ih (σ ∘ Fin.castSucc) (.ex φ))
    have heq : (φ.subst (Fin.snoc Term.var tlast)).subst
        (CoherentFormula.joinVec Term.var (σ ∘ Fin.castSucc)) =
        φ.subst (CoherentFormula.joinVec Term.var σ) := by
      rw [CoherentFormula.subst_subst]; congr 1
      refine CoherentFormula.joinVec_ext (m := m) (n := k + 1) (fun i ↦ ?_) (fun j ↦ ?_)
      · rw [CoherentFormula.joinVec_castAdd,
          show (Fin.castAdd (k + 1) i : Fin (m + k + 1)) = (Fin.castAdd k i).castSucc from rfl,
          Fin.snoc_castSucc]; simp [Term.subst]
      · refine Fin.lastCases ?_ (fun r ↦ ?_) j
        · rw [CoherentFormula.joinVec_natAdd,
            show (Fin.natAdd m (Fin.last k) : Fin (m + k + 1)) = Fin.last (m + k) from
              Fin.ext (by simp),
            Fin.snoc_last, CoherentFormula.term_subst_relabel,
            show CoherentFormula.joinVec (Term.var : Fin m → L.Term (Fin m)) (σ ∘ Fin.castSucc) ∘
              Fin.castAdd k = Term.var from funext fun i ↦ CoherentFormula.joinVec_castAdd _ _ i,
            CoherentFormula.term_subst_var]
        · rw [CoherentFormula.joinVec_natAdd,
            show (Fin.natAdd m r.castSucc : Fin (m + k + 1)) = (Fin.natAdd m r).castSucc from
              Fin.ext (by simp), Fin.snoc_castSucc]; simp [Term.subst]
    rwa [heq] at h3

theorem exMany_frobenius {m k : ℕ} (φ : CoherentFormula L (m + k)) (ψ : CoherentFormula L m) :
    CoherentProvable T (.and (CoherentFormula.exMany k φ) ψ)
      (CoherentFormula.exMany k (.and φ (ψ.relabel (Fin.castAdd k)))) := by
  induction k with
  | zero =>
    rw [show (Fin.castAdd 0 : Fin m → Fin (m + 0)) = id from funext fun _ ↦ rfl,
      CoherentFormula.relabel_id]
    exact refl _
  | succ k ih =>
    refine trans (ih (.ex φ)) (exMany_mono (trans (frobenius φ _) (ex_mono ?_)))
    rw [CoherentFormula.weaken, CoherentFormula.relabel_relabel]; exact refl _

theorem exMany_frobenius_right {m k : ℕ} (ψ : CoherentFormula L m)
    (φ : CoherentFormula L (m + k)) :
    CoherentProvable T (.and ψ (CoherentFormula.exMany k φ))
      (CoherentFormula.exMany k (.and (ψ.relabel (Fin.castAdd k)) φ)) :=
  trans (and_comm _ _) (trans (exMany_frobenius φ ψ) (exMany_mono (and_comm _ _)))

theorem bigAnd_intro {m k : ℕ} {χ : CoherentFormula L m} {f : Fin k → CoherentFormula L m}
    (h : ∀ i : Fin k, CoherentProvable T χ (f i)) :
    CoherentProvable T χ (CoherentFormula.bigAnd f) := by
  induction k with
  | zero => exact top_intro χ
  | succ _ ih => exact and_intro (ih (fun i ↦ h i.castSucc)) (h (Fin.last _))

theorem bigAnd_elim {m k : ℕ} (f : Fin k → CoherentFormula L m) (i : Fin k) :
    CoherentProvable T (CoherentFormula.bigAnd f) (f i) := by
  induction k with
  | zero => exact i.elim0
  | succ _ ih =>
    exact Fin.lastCases (motive := fun j ↦ CoherentProvable T (CoherentFormula.bigAnd f) (f j))
      (and_elim_right _ _) (fun j ↦ trans (and_elim_left _ _) (ih (f ∘ Fin.castSucc) j)) i

theorem bigOr_intro {m k : ℕ} (f : Fin k → CoherentFormula L m) (i : Fin k) :
    CoherentProvable T (f i) (CoherentFormula.bigOr f) := by
  induction k with
  | zero => exact i.elim0
  | succ _ ih =>
    exact Fin.lastCases (motive := fun j ↦ CoherentProvable T (f j) (CoherentFormula.bigOr f))
      (or_intro_right _ _) (fun j ↦ trans (ih (f ∘ Fin.castSucc) j) (or_intro_left _ _)) i

theorem bigOr_elim {m k : ℕ} {f : Fin k → CoherentFormula L m} {χ : CoherentFormula L m}
    (h : ∀ i : Fin k, CoherentProvable T (f i) χ) :
    CoherentProvable T (CoherentFormula.bigOr f) χ := by
  induction k with
  | zero => exact bot_elim χ
  | succ _ ih => exact or_elim (ih (fun i ↦ h i.castSucc)) (h (Fin.last _))

/-- Soundness of coherent derivability with respect to `Type*` structures. -/
theorem soundness_type {M : Type w} [L.Structure M] (hM : T.Model M) {n : ℕ}
    {φ ψ : CoherentFormula L n} (h : CoherentProvable T φ ψ) :
    ∀ v : Fin n → M, φ.Realize v → ψ.Realize v := by
  induction h with
  | refl => exact fun _ h ↦ h | trans _ _ ih₁ ih₂ => exact fun v h ↦ ih₂ v (ih₁ v h)
  | subst _ _ ih => intro v hφ; rw [CoherentFormula.realize_subst] at hφ ⊢; exact ih _ hφ
  | axiom_mem hs => exact hM _ hs | top_intro => exact fun _ _ ↦ trivial
  | bot_elim => exact fun _ h ↦ h.elim
  | and_intro _ _ ih₁ ih₂ => exact fun v h ↦ ⟨ih₁ v h, ih₂ v h⟩
  | and_elim_left => exact fun _ h ↦ h.1 | and_elim_right => exact fun _ h ↦ h.2
  | or_intro_left => exact fun _ h ↦ Or.inl h | or_intro_right => exact fun _ h ↦ Or.inr h
  | or_elim _ _ ih₁ ih₂ => exact fun v h ↦ h.elim (ih₁ v) (ih₂ v)
  | distrib => rintro v ⟨hφ, hψ | hχ⟩; exacts [Or.inl ⟨hφ, hψ⟩, Or.inr ⟨hφ, hχ⟩]
  | ex_intro _ t => intro v hφ; rw [CoherentFormula.realize_subst] at hφ; refine ⟨t.realize v, ?_⟩
                    convert hφ using 1
                    exact funext fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x
  | ex_elim _ ih => rintro v ⟨a, ha⟩; have hw := ih (Fin.snoc v a) ha
                    rw [CoherentFormula.weaken, CoherentFormula.realize_relabel] at hw
                    convert hw using 1; funext _; simp
  | frobenius => rintro v ⟨⟨a, ha⟩, hb⟩; refine ⟨a, ha, ?_⟩
                 rw [CoherentFormula.weaken, CoherentFormula.realize_relabel]
                 convert hb using 1; funext _; simp
  | eq_refl => exact fun _ _ ↦ rfl
  | eq_subst _ _ _ => rintro v ⟨heq, hφ⟩; simp only [CoherentFormula.Realize] at heq
                      rw [CoherentFormula.realize_subst] at hφ ⊢; convert hφ using 1
                      exact funext fun x ↦ Fin.lastCases (by simp [heq]) (fun _ ↦ by simp) x
end CoherentProvable

/-! ### 2. Deligne / Joyal–Tierney Completeness for Countable Coherent Theories -/

section DeligneCompleteness

private lemma empty_domain_model.{w₂, u₂, v₂} {L : FirstOrder.Language.{u₂, v₂}}
    {T : CoherentTheory L} {φ ψ : CoherentFormula L 0} (hnp : ¬ CoherentProvable T φ ψ)
    (hE : CoherentProvable T (.and φ (.ex (.eq (.var 0) (.var 0)))) ψ) :
    ∃ (_ : L.Structure PEmpty.{w₂ + 1}), T.Model PEmpty.{w₂ + 1} ∧
      φ.Realize (Fin.elim0 : Fin 0 → PEmpty.{w₂ + 1}) ∧
      ¬ ψ.Realize (Fin.elim0 : Fin 0 → PEmpty.{w₂ + 1}) := by
  have hnoC : IsEmpty (L.Functions 0) := ⟨fun c ↦ hnp (.trans (.and_intro (.refl φ)
    (.trans (.eq_refl' φ (.func c Fin.elim0))
      (.ex_intro (.eq (.var 0) (.var 0)) (.func c Fin.elim0)))) hE)⟩
  have hnoT : IsEmpty (L.Term (Fin 0)) := ⟨fun t ↦ by induction t with
    | var i => exact i.elim0
    | @func k f _ ih => cases k with | zero => exact hnoC.false f | succ _ => exact ih 0⟩
  let S : Set (Set (CoherentFormula L 0)) := { F | φ ∈ F ∧ ψ ∉ F ∧ .top ∈ F ∧
    (∀ {α β}, α ∈ F → CoherentProvable T α β → β ∈ F) ∧
    (∀ {α β}, α ∈ F → β ∈ F → .and α β ∈ F) }
  obtain ⟨F, -, hFmax⟩ := zorn_subset_nonempty S (fun c hc hch ⟨F₀, hF₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨⟨F₀, hF₀, (hc hF₀).1⟩, fun ⟨G, hGc, hψG⟩ ↦ (hc hGc).2.1 hψG,
      ⟨F₀, hF₀, (hc hF₀).2.2.1⟩, fun ⟨G, hGc, hα⟩ hαβ ↦ ⟨G, hGc, (hc hGc).2.2.2.1 hα hαβ⟩,
      fun ⟨G₁, hG₁, hα⟩ ⟨G₂, hG₂, hβ⟩ ↦ ?_⟩, fun G hG ↦ Set.subset_sUnion_of_mem hG⟩
    rcases hch.total hG₁ hG₂ with h | h
    · exact ⟨G₂, hG₂, (hc hG₂).2.2.2.2 (h hα) hβ⟩
    · exact ⟨G₁, hG₁, (hc hG₁).2.2.2.2 hα (h hβ)⟩)
    { α | CoherentProvable T φ α }
    ⟨.refl φ, hnp, .top_intro φ, fun h₁ h₂ ↦ .trans h₁ h₂, fun h₁ h₂ ↦ .and_intro h₁ h₂⟩
  have hFS : F ∈ S := hFmax.prop
  have hprime : ∀ {α β}, CoherentFormula.or α β ∈ F → α ∈ F ∨ β ∈ F := by
    intro α β hor; by_contra hno; push Not at hno
    have hcl : ∀ γ, γ ∉ F → ∃ δ ∈ F, CoherentProvable T (.and δ γ) ψ := by
      intro γ hγ; by_contra hno'; push Not at hno'
      let F' := { θ : CoherentFormula L 0 | ∃ δ ∈ F, CoherentProvable T (.and δ γ) θ }
      have hsub : F ⊆ F' := fun δ hδ ↦ ⟨δ, hδ, .and_elim_left _ _⟩
      have hF'S : F' ∈ S := ⟨hsub hFS.1, fun ⟨δ, hδ, h⟩ ↦ hno' δ hδ h, hsub hFS.2.2.1,
        fun ⟨δ, hδ, h₁⟩ h₂ ↦ ⟨δ, hδ, .trans h₁ h₂⟩,
        fun ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩ ↦ ⟨.and δ₁ δ₂, hFS.2.2.2.2 hδ₁ hδ₂,
          .and_intro (.trans (.and_mono (.and_elim_left _ _) (.refl _)) h₁)
            (.trans (.and_mono (.and_elim_right _ _) (.refl _)) h₂)⟩⟩
      exact hγ (hFmax.eq_of_subset hF'S hsub ▸ ⟨.top, hFS.2.2.1, .and_elim_right _ _⟩)
    obtain ⟨δ₁, hδ₁, h1⟩ := hcl α hno.1; obtain ⟨δ₂, hδ₂, h2⟩ := hcl β hno.2
    exact hFS.2.1 (hFS.2.2.2.1 (hFS.2.2.2.2 (hFS.2.2.2.2 hδ₁ hδ₂) hor)
      (.trans (.distrib _ _ _) (.or_elim (.trans (.and_mono (.and_elim_left _ _) (.refl _)) h1)
        (.trans (.and_mono (.and_elim_right _ _) (.refl _)) h2))))
  let inst : L.Structure PEmpty.{w₂ + 1} :=
    { funMap := fun {k} f v ↦ match k, f with
        | 0, f => (hnoC.false f).elim | _ + 1, _ => (v 0).elim
      RelMap := fun {l} R _ ↦ match l, R with
        | 0, R => CoherentFormula.rel R Fin.elim0 ∈ F | _ + 1, _ => False }
  have htruth0 : ∀ {m : ℕ} (α : CoherentFormula L m) (hm : m = 0),
      @CoherentFormula.Realize L PEmpty.{w₂ + 1} inst 0 (hm ▸ α) Fin.elim0 ↔ (hm ▸ α) ∈ F := by
    intro m α; induction α with
    | top => rintro rfl; exact ⟨fun _ ↦ hFS.2.2.1, fun _ ↦ trivial⟩
    | bot => rintro rfl; exact ⟨False.elim, fun h ↦ hFS.2.1 (hFS.2.2.2.1 h (.bot_elim ψ))⟩
    | eq t₁ _ => rintro rfl; exact (hnoT.false t₁).elim
    | @rel _ l R ts => rintro rfl; cases l with
      | zero => rw [show ts = Fin.elim0 from funext fun i ↦ i.elim0]; rfl
      | succ _ => exact (hnoT.false (ts 0)).elim
    | and _ _ ih₁ ih₂ => rintro rfl; exact
        ⟨fun ⟨h₁, h₂⟩ ↦ hFS.2.2.2.2 ((ih₁ rfl).mp h₁) ((ih₂ rfl).mp h₂), fun h ↦
          ⟨(ih₁ rfl).mpr (hFS.2.2.2.1 h (.and_elim_left _ _)),
           (ih₂ rfl).mpr (hFS.2.2.2.1 h (.and_elim_right _ _))⟩⟩
    | or _ _ ih₁ ih₂ => rintro rfl; exact
        ⟨fun h ↦ h.elim (fun h₁ ↦ hFS.2.2.2.1 ((ih₁ rfl).mp h₁) (.or_intro_left _ _))
            (fun h₂ ↦ hFS.2.2.2.1 ((ih₂ rfl).mp h₂) (.or_intro_right _ _)),
          fun h ↦ (hprime h).elim (fun h₁ ↦ Or.inl ((ih₁ rfl).mpr h₁))
            (fun h₂ ↦ Or.inr ((ih₂ rfl).mpr h₂))⟩
    | ex χ _ => rintro rfl; exact ⟨fun ⟨a, _⟩ ↦ a.elim, fun h ↦ (hFS.2.1 (hFS.2.2.2.1
        (hFS.2.2.2.2 hFS.1 (hFS.2.2.2.1 h (.ex_mono (.eq_refl' χ (.var 0))))) hE)).elim⟩
  refine ⟨inst, fun ⟨m, α, β⟩ hs v hsat ↦ ?_, (htruth0 φ rfl).mpr hFS.1,
    fun h ↦ hFS.2.1 ((htruth0 ψ rfl).mp h)⟩
  cases m with
  | zero => rw [show v = Fin.elim0 from funext fun i ↦ i.elim0] at hsat ⊢
            exact (htruth0 β rfl).mpr (hFS.2.2.2.1 ((htruth0 α rfl).mp hsat) (.axiom_mem hs))
  | succ _ => exact (v 0).elim

private lemma weaken_reflects {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}
    {m : ℕ} (hm : 0 < m) {α β : CoherentFormula L m}
    (h : CoherentProvable T α.weaken β.weaken) : CoherentProvable T α β := by
  have h' := CoherentProvable.subst (Fin.snoc Term.var (Term.var ⟨0, hm⟩)) h
  have hs : (fun i ↦ ((Term.var ∘ Fin.castSucc) i).subst
      (Fin.snoc (Term.var : Fin m → L.Term (Fin m)) (Term.var ⟨0, hm⟩))) = Term.var :=
    funext fun i ↦ by simp
  rwa [CoherentFormula.weaken, CoherentFormula.relabel, CoherentFormula.subst_subst,
    CoherentFormula.weaken, CoherentFormula.relabel, CoherentFormula.subst_subst, hs,
    CoherentFormula.subst_var, CoherentFormula.subst_var] at h'

private lemma transfer_model {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}
    {M : Type u₁} [L.Structure M] {N : Type v₁} (e : M ≃ N) {n : ℕ} {φ ψ : CoherentFormula L n}
    (hM : T.Model M) (v : Fin n → M) (hφ : φ.Realize v) (hψ : ¬ ψ.Realize v) :
    ∃ (_ : L.Structure N), T.Model N ∧ ∃ w : Fin n → N, φ.Realize w ∧ ¬ ψ.Realize w := by
  let instN : L.Structure N :=
    { funMap := fun fn vs ↦ e (Structure.funMap fn (e.symm ∘ vs))
      RelMap := fun R vs ↦ Structure.RelMap R (e.symm ∘ vs) }
  have ht : ∀ {k : ℕ} (t : L.Term (Fin k)) (u : Fin k → M),
      @Term.realize L N instN _ (e ∘ u) t = e (t.realize u) := fun t u ↦ by
    induction t with | var _ => rfl | func fn args ih =>
      change e (Structure.funMap fn
        (e.symm ∘ fun i ↦ @Term.realize L N instN _ (e ∘ u) (args i))) = _
      congr 2; funext i; simp [ih]
  have hr : ∀ {k : ℕ} (α : CoherentFormula L k) (u : Fin k → M),
      @CoherentFormula.Realize L N instN k α (e ∘ u) ↔ α.Realize u := by
    intro k α; induction α with
    | top | bot => intro _; rfl
    | eq _ _ => intro u; simp [CoherentFormula.Realize, ht]
    | rel R args =>
      intro u; change Structure.RelMap R
        (fun i ↦ e.symm (@Term.realize L N instN _ (e ∘ u) (args i))) ↔ _
      simp only [ht, Equiv.symm_apply_apply]; rfl
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => intro u; simp [CoherentFormula.Realize, ih₁, ih₂]
    | ex _ ih => intro u; simp only [CoherentFormula.Realize]; exact
        ⟨fun ⟨a, ha⟩ ↦ ⟨e.symm a, (ih _).mp (by
            convert ha using 1; exact funext fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x)⟩,
         fun ⟨a, ha⟩ ↦ ⟨e a, by
            convert (ih (Fin.snoc u a)).mpr ha using 1
            exact funext fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x⟩⟩
  refine ⟨instN, fun s hs u hu ↦ ?_, e ∘ v, (hr φ v).mpr hφ, fun h ↦ hψ ((hr ψ v).mp h)⟩
  rw [show u = e ∘ (e.symm ∘ u) from funext fun i ↦ (e.apply_symm_apply _).symm, hr] at hu ⊢
  exact hM s hs (e.symm ∘ u) hu

private def maxVar {L : FirstOrder.Language.{u, v}} : L.Term ℕ → ℕ
  | .var i => i + 1 | .func _ ts => Finset.univ.sup fun i ↦ maxVar (ts i)

private def clipTerm {L : FirstOrder.Language.{u, v}} :
    ∀ {m : ℕ} (t : L.Term ℕ), maxVar t ≤ m → L.Term (Fin m)
  | _, .var i, h => .var ⟨i, h⟩
  | _, .func f ts, h => .func f fun i ↦
      clipTerm (ts i) (le_trans (Finset.le_sup (f := fun j ↦ maxVar (ts j)) (Finset.mem_univ i)) h)

private lemma clipTerm_relabel {L : FirstOrder.Language.{u, v}} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (t : L.Term ℕ) (h : maxVar t ≤ m₁) :
    (clipTerm t h).relabel (Fin.castLE hle) = clipTerm t (le_trans h hle) := by
  induction t with | var _ => rfl | func _ _ ih => simp [clipTerm, ih]

private lemma clipTerm_subst {L : FirstOrder.Language.{u, v}} {l m : ℕ} (t : L.Term (Fin l))
    (ts : Fin l → L.Term ℕ) (h : ∀ i, maxVar (ts i) ≤ m) :
    ∃ h' : maxVar (t.subst ts) ≤ m,
      clipTerm (t.subst ts) h' = t.subst (fun i ↦ clipTerm (ts i) (h i)) := by
  induction t with
  | var i => exact ⟨h i, rfl⟩
  | func _ _ ih => exact ⟨Finset.sup_le fun i _ ↦ (ih i).1,
      by simp only [Term.subst, clipTerm]; congr 1; funext i; exact (ih i).2⟩

private lemma henkin_nonempty_model.{w₂, u₂, v₂} {L : FirstOrder.Language.{u₂, v₂}}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    {T : CoherentTheory L} {n : ℕ} {φ ψ : CoherentFormula L n}
    (hnp : ¬ CoherentProvable T φ ψ)
    (hE : ∀ (heq : n = 0),
      ¬ CoherentProvable T (.and (heq ▸ φ) (.ex (.eq (.var 0) (.var 0)))) (heq ▸ ψ)) :
    ∃ (M : Type w₂) (_ : L.Structure M), Nonempty M ∧ T.Model M ∧
      ∃ v : Fin n → M, φ.Realize v ∧ ¬ ψ.Realize v := by
  classical
  let m₀ := n + 1
  let ψAt : ∀ k, CoherentFormula L (m₀ + k) := fun k ↦ ψ.relabel (Fin.castLE (by omega))
  have hψAt_succ : ∀ k, ψAt (k + 1) = (ψAt k).weaken := fun k ↦ by
    simp only [ψAt, CoherentFormula.weaken, CoherentFormula.relabel_relabel]; rfl
  have _ : Countable (Σ m, CoherentFormula L m) := CoherentFormula.countable_sigma
  have _ : Nonempty (Σ m, CoherentFormula L m) := ⟨⟨0, .top⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Σ m, CoherentFormula L m)
  let step : ∀ k, CoherentFormula L (m₀ + k) → CoherentFormula L (m₀ + (k + 1)) := fun k cur ↦
    match enum (Nat.unpair k).1 with
    | ⟨m, α⟩ => if h : m ≤ m₀ + k then
        if CoherentProvable T cur (α.relabel (Fin.castLE h)) then
          match α with
          | .or β γ => if CoherentProvable T (.and cur (β.relabel (Fin.castLE h))) (ψAt k) then
              (CoherentFormula.and cur (γ.relabel (Fin.castLE h))).weaken
            else (CoherentFormula.and cur (β.relabel (Fin.castLE h))).weaken
          | .ex χ =>
              .and cur.weaken (χ.relabel (Fin.snoc (Fin.castSucc ∘ Fin.castLE h) (Fin.last _)))
          | _ => cur.weaken
        else cur.weaken
      else cur.weaken
  let Φ : ∀ k, CoherentFormula L (m₀ + k) := Nat.rec φ.weaken step
  have hΦ0 : ¬ CoherentProvable T (Φ 0) (ψAt 0) := by
    change ¬ CoherentProvable T φ.weaken ψ.weaken; cases n with
    | zero => intro hp; exact hE rfl (.trans (.frobenius_right φ _)
                (.ex_elim (.trans (.and_elim_left _ _) hp)))
    | succ k => exact fun hp ↦ hnp (weaken_reflects (Nat.succ_pos k) hp)
  have hΦmono : ∀ k, CoherentProvable T (Φ (k + 1)) (Φ k).weaken := fun k ↦ by
    change CoherentProvable T (step k (Φ k)) (Φ k).weaken; dsimp only [step]
    rcases enum (Nat.unpair k).1 with ⟨_, α⟩; split_ifs
    · cases α with
      | or _ _ => dsimp only; split_ifs <;> exact .weaken (.and_elim_left _ _)
      | ex _ => exact .and_elim_left _ _ | _ => exact .refl _
    · exact .refl _
    · exact .refl _
  have hΦle : ∀ {j k} (hjk : j ≤ k),
      CoherentProvable T (Φ k) ((Φ j).relabel (Fin.castLE (Nat.add_le_add_left hjk m₀))) := by
    intro j k hjk; induction hjk with
    | refl => rw [show Fin.castLE _ = id from rfl, CoherentFormula.relabel_id]; exact .refl _
    | step _ ih => refine .trans (hΦmono _) ?_; have hw := CoherentProvable.weaken ih
                   simp only [CoherentFormula.weaken,
                     CoherentFormula.relabel_relabel] at hw; exact hw
  have hΦnp : ∀ k, ¬ CoherentProvable T (Φ k) (ψAt k) := by
    intro k; induction k with
    | zero => exact hΦ0
    | succ k ih =>
      have hpos : 0 < m₀ + k := by omega
      change ¬ CoherentProvable T (step k (Φ k)) (ψAt (k + 1)); rw [hψAt_succ]; dsimp only [step]
      cases enum (Nat.unpair k).1 with
      | mk _ α =>
        dsimp only; split_ifs with h1 h2
        · cases α with
          | or β γ => dsimp only; split_ifs with h3
                      · exact fun hp ↦ ih (.trans (.and_intro (.refl _) h2)
                          (.trans (.distrib _ _ _) (.or_elim h3 (weaken_reflects hpos hp))))
                      · exact fun hp ↦ h3 (weaken_reflects hpos hp)
          | ex χ => intro hp
                    have h2' : CoherentProvable T (Φ k) (.ex (CoherentFormula.relabel
                        (Fin.snoc (Fin.castSucc ∘ Fin.castLE h1) (Fin.last _)) χ)) := by
                      simp only [CoherentFormula.relabel, CoherentFormula.subst,
                        CoherentFormula.liftSubst] at h2 ⊢
                      convert h2 using 3
                      exact funext fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x
                    exact ih (.trans (.and_intro (.refl _) h2') (.trans (.frobenius_right _ _)
                      (.ex_elim hp)))
          | _ => exact fun hp ↦ ih (weaken_reflects hpos hp)
        · exact fun hp ↦ ih (weaken_reflects hpos hp)
        · exact fun hp ↦ ih (weaken_reflects hpos hp)
  let Sat {l : ℕ} (α : CoherentFormula L l) (ts : Fin l → L.Term ℕ) : Prop :=
    ∃ k, ∃ h : ∀ i, maxVar (ts i) ≤ m₀ + k,
      CoherentProvable T (Φ k) (α.subst fun i ↦ clipTerm (ts i) (h i))
  have hSat_mono : ∀ {l} {α : CoherentFormula L l} {ts : Fin l → L.Term ℕ} {k₁ k₂} (hle : k₁ ≤ k₂)
      (h₁ : ∀ i, maxVar (ts i) ≤ m₀ + k₁),
      CoherentProvable T (Φ k₁) (α.subst fun i ↦ clipTerm (ts i) (h₁ i)) →
      CoherentProvable T (Φ k₂) (α.subst fun i ↦ clipTerm (ts i)
        (le_trans (h₁ i) (Nat.add_le_add_left hle m₀))) := fun {l} {α} {ts} {k₁} {k₂} hle h₁ hp ↦ by
    have h' := CoherentProvable.relabel (Fin.castLE (Nat.add_le_add_left hle m₀)) hp
    simp only [CoherentFormula.relabel, CoherentFormula.subst_subst] at h'
    have hsub : (fun i ↦ (clipTerm (ts i) (h₁ i)).subst
        (Term.var ∘ Fin.castLE (Nat.add_le_add_left hle m₀))) =
        fun i ↦ clipTerm (ts i) (le_trans (h₁ i) (Nat.add_le_add_left hle m₀)) :=
      funext fun i ↦ by rw [← CoherentFormula.term_relabel_eq_subst, clipTerm_relabel]
    rw [hsub] at h'; exact .trans (hΦle hle) h'
  have hSat_up : ∀ {l} {α β : CoherentFormula L l} {ts}, Sat α ts → CoherentProvable T α β →
      Sat β ts := fun ⟨k, h, hp⟩ hαβ ↦ ⟨k, h, .trans hp (.subst _ hαβ)⟩
  have hSat_and : ∀ {l} {α β : CoherentFormula L l} {ts}, Sat α ts → Sat β ts →
      Sat (.and α β) ts := fun ⟨k₁, h₁, hp₁⟩ ⟨k₂, h₂, hp₂⟩ ↦
    ⟨max k₁ k₂, fun i ↦ le_trans (h₁ i) (Nat.add_le_add_left (le_max_left _ _) m₀),
      .and_intro (hSat_mono (le_max_left _ _) h₁ hp₁) (hSat_mono (le_max_right _ _) h₂ hp₂)⟩
  have hSat_subst : ∀ {l r} {α : CoherentFormula L r} (σ : Fin r → L.Term (Fin l))
      (ts : Fin l → L.Term ℕ), Sat (α.subst σ) ts ↔ Sat α (fun i ↦ (σ i).subst ts) := by
    intro l r α σ ts; constructor
    · rintro ⟨k, hk, hp⟩; refine ⟨k, fun j ↦ (clipTerm_subst (σ j) ts hk).1, ?_⟩
      have hcs : (fun j ↦ clipTerm ((σ j).subst ts) (clipTerm_subst (σ j) ts hk).1) =
          fun j ↦ (σ j).subst (fun i ↦ clipTerm (ts i) (hk i)) :=
        funext fun j ↦ (clipTerm_subst (σ j) ts hk).2
      simpa only [CoherentFormula.subst_subst, hcs] using hp
    · rintro ⟨k, hk, hp⟩; let K := max k (Finset.univ.sup fun i ↦ maxVar (ts i))
      have hts : ∀ i, maxVar (ts i) ≤ m₀ + K := fun i ↦
        le_trans (Finset.le_sup (f := fun j ↦ maxVar (ts j)) (Finset.mem_univ i))
          (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
      have hcs : (fun j ↦ clipTerm ((σ j).subst ts)
          (le_trans (hk j) (Nat.add_le_add_left (le_max_left _ _) m₀))) =
          fun j ↦ (σ j).subst (fun i ↦ clipTerm (ts i) (hts i)) :=
        funext fun j ↦ (clipTerm_subst (σ j) ts hts).2
      refine ⟨K, hts, ?_⟩; simpa only [CoherentFormula.subst_subst, hcs] using
        hSat_mono (le_max_left k (Finset.univ.sup fun i ↦ maxVar (ts i))) hk hp
  have hSat_or : ∀ {l} {α β : CoherentFormula L l} {ts}, Sat (.or α β) ts →
      Sat α ts ∨ Sat β ts := by
    rintro l α β ts ⟨k₀, h₀, hk₀⟩
    let α' := α.subst fun i ↦ clipTerm (ts i) (h₀ i)
    let β' := β.subst fun i ↦ clipTerm (ts i) (h₀ i)
    obtain ⟨i, hi⟩ := henum ⟨m₀ + k₀, .or α' β'⟩
    let k := Nat.pair i k₀; have hk0 : k₀ ≤ k := Nat.right_le_pair i k₀
    have hk : CoherentProvable T (Φ k) ((CoherentFormula.or α' β').relabel
        (Fin.castLE (Nat.add_le_add_left hk0 m₀))) := .trans (hΦle hk0) (.relabel _ hk₀)
    have hstep : Φ (k + 1) = step k (Φ k) := rfl
    dsimp only [step] at hstep; rw [Nat.unpair_pair, hi] at hstep
    simp only [Nat.add_le_add_left hk0 m₀, ↓reduceDIte, hk, ↓reduceIte] at hstep
    have finish : ∀ {γ : CoherentFormula L l},
        CoherentProvable T (Φ (k + 1)) ((γ.subst fun i ↦ clipTerm (ts i) (h₀ i)).relabel
          (Fin.castLE (Nat.add_le_add_left hk0 m₀))).weaken → Sat γ ts := fun h1 ↦ by
      refine ⟨k + 1, fun j ↦ le_trans (h₀ j) (by omega), ?_⟩
      rw [CoherentFormula.weaken, CoherentFormula.relabel_relabel, CoherentFormula.relabel,
        CoherentFormula.subst_subst] at h1
      convert h1 using 2; funext j; rw [← CoherentFormula.term_relabel_eq_subst,
        show Fin.castSucc ∘ Fin.castLE (Nat.add_le_add_left hk0 m₀) = Fin.castLE (by omega)
          from rfl, clipTerm_relabel]
    split_ifs at hstep
    · exact Or.inr (finish (by rw [hstep]; exact .weaken (.and_elim_right _ _)))
    · exact Or.inl (finish (by rw [hstep]; exact .weaken (.and_elim_right _ _)))
  have hSat_ex : ∀ {l} {χ : CoherentFormula L (l + 1)} {ts : Fin l → L.Term ℕ},
      Sat (.ex χ) ts ↔ ∃ s : L.Term ℕ, Sat χ (Fin.snoc ts s) := by
    intro l χ ts; constructor
    · rintro ⟨k₀, h₀, hk₀⟩
      let χ' := χ.subst (CoherentFormula.liftSubst fun i ↦ clipTerm (ts i) (h₀ i))
      obtain ⟨i, hi⟩ := henum ⟨m₀ + k₀, .ex χ'⟩
      let k := Nat.pair i k₀; have hk0 : k₀ ≤ k := Nat.right_le_pair i k₀
      have hk : CoherentProvable T (Φ k) ((CoherentFormula.ex χ').relabel
          (Fin.castLE (Nat.add_le_add_left hk0 m₀))) := .trans (hΦle hk0) (.relabel _ hk₀)
      have hstep : Φ (k + 1) = step k (Φ k) := rfl
      dsimp only [step] at hstep; rw [Nat.unpair_pair, hi] at hstep
      simp only [Nat.add_le_add_left hk0 m₀, ↓reduceDIte, hk, ↓reduceIte] at hstep
      refine ⟨.var (m₀ + k), k + 1, Fin.lastCases (by simp [maxVar])
        (fun j ↦ by simp only [Fin.snoc_castSucc]; exact le_trans (h₀ j) (by omega)), ?_⟩
      have h1 : CoherentProvable T (Φ (k + 1)) (χ'.relabel (Fin.snoc
          (Fin.castSucc ∘ Fin.castLE (Nat.add_le_add_left hk0 m₀)) (Fin.last (m₀ + k)))) := by
        rw [hstep]; exact .and_elim_right _ _
      rw [CoherentFormula.relabel, CoherentFormula.subst_subst] at h1
      convert h1 using 2
      refine funext fun x ↦ Fin.lastCases (by simp [CoherentFormula.liftSubst, clipTerm]; rfl)
        (fun j ↦ by
          simp only [Fin.snoc_castSucc, CoherentFormula.liftSubst,
            ← CoherentFormula.term_relabel_eq_subst, Term.relabel_relabel]
          rw [show Fin.snoc (Fin.castSucc ∘ Fin.castLE (Nat.add_le_add_left hk0 m₀))
              (Fin.last (m₀ + k)) ∘ Fin.castSucc = Fin.castLE (by omega)
            from funext fun _ ↦ by simp, clipTerm_relabel]) x
    · rintro ⟨s, k, h, hk⟩; refine ⟨k, fun i ↦ by simpa using h i.castSucc, .trans hk ?_⟩
      have h1 := CoherentProvable.ex_intro (T := T)
        (χ.subst (CoherentFormula.liftSubst fun i ↦ clipTerm (ts i) (by simpa using h i.castSucc)))
        (clipTerm s (by simpa using h (Fin.last l)))
      convert h1 using 1
      · rw [CoherentFormula.subst_subst]; congr 1
        exact funext fun x ↦ Fin.lastCases (by simp [CoherentFormula.liftSubst]) (fun _ ↦ by
          simp [CoherentFormula.liftSubst, CoherentFormula.term_subst_relabel,
            CoherentFormula.term_subst_var]) x
      · rfl
  let eqv : Setoid (L.Term ℕ) :=
    { r := fun t₁ t₂ ↦ Sat (.eq (.var 0) (.var 1)) ![t₁, t₂]
      iseqv := ⟨fun t ↦ ⟨maxVar t, fun i ↦ by fin_cases i <;> dsimp <;> omega, .eq_refl' _ _⟩,
        fun ⟨k, h, hp⟩ ↦ ⟨k,
          Fin.cases (by simpa using h 1) (fun i ↦ by fin_cases i; simpa using h 0),
          .trans hp (.eq_symm _ _)⟩,
        by rintro t₁ t₂ t₃ ⟨k₁, h₁, hp₁⟩ ⟨k₂, h₂, hp₂⟩
           have q₁ := hSat_mono (le_max_left k₁ k₂) h₁ hp₁
           have q₂ := hSat_mono (le_max_right k₁ k₂) h₂ hp₂
           simp only [CoherentFormula.subst, Term.subst, Matrix.cons_val_zero,
             Matrix.cons_val_one] at q₁ q₂
           have hb : ∀ i : Fin 2, maxVar (![t₁, t₃] i) ≤ m₀ + max k₁ k₂ := fun i ↦ by
             fin_cases i
             · exact le_trans (by simpa using h₁ 0) (Nat.add_le_add_left (le_max_left _ _) m₀)
             · exact le_trans (by simpa using h₂ 1) (Nat.add_le_add_left (le_max_right _ _) m₀)
           refine ⟨max k₁ k₂, hb, ?_⟩; simpa only [CoherentFormula.subst, Term.subst,
             Matrix.cons_val_zero, Matrix.cons_val_one] using
             CoherentProvable.trans (.and_intro q₁ q₂) (.eq_trans _ _ _)⟩ }
  have hSat_congr : ∀ {l} (ts₁ ts₂ : Fin l → L.Term ℕ), (∀ i, eqv.r (ts₁ i) (ts₂ i)) →
      ∀ (α : CoherentFormula L l), Sat α ts₁ → Sat α ts₂ := by
    intro l ts₁ ts₂ heq α ⟨k₀, h₀, hα⟩; choose ks hs heqs using heq
    let K := max k₀ (Finset.univ.sup ks)
    have h1 : ∀ i, maxVar (ts₁ i) ≤ m₀ + K := fun i ↦
      le_trans (h₀ i) (Nat.add_le_add_left (le_max_left _ _) m₀)
    have h2 : ∀ i, maxVar (ts₂ i) ≤ m₀ + K := fun i ↦ le_trans (by simpa using hs i 1)
      (Nat.add_le_add_left (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)) m₀)
    exact ⟨K, h2, .trans (.and_intro (.refl _) (hSat_mono (le_max_left _ _) h₀ hα))
      (.subst_congr (fun i ↦ clipTerm (ts₁ i) (h1 i)) (fun i ↦ clipTerm (ts₂ i) (h2 i))
        (fun i ↦ hSat_mono (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
          (hs i) (heqs i)) α)⟩
  let ps : L.Prestructure eqv :=
    { toStructure :=
        { funMap := fun fn ts ↦ Term.func fn ts, RelMap := fun R ts ↦ Sat (.rel R Term.var) ts }
      fun_equiv := fun {l} fn ts₁ ts₂ h ↦ by
        choose ks hs heqs using h; let K := Finset.univ.sup ks
        have h1 : ∀ i, maxVar (ts₁ i) ≤ m₀ + K := fun i ↦ le_trans (by simpa using hs i 0)
          (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) m₀)
        have h2 : ∀ i, maxVar (ts₂ i) ≤ m₀ + K := fun i ↦ le_trans (by simpa using hs i 1)
          (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) m₀)
        have hb : ∀ i : Fin 2, maxVar (![Term.func fn ts₁, Term.func fn ts₂] i) ≤ m₀ + K := by
          intro i; fin_cases i
          · exact Finset.sup_le fun j _ ↦ h1 j
          · exact Finset.sup_le fun j _ ↦ h2 j
        refine ⟨K, hb, ?_⟩
        have hc' := CoherentProvable.subst_congr (T := T) (χ := Φ K)
          (CoherentFormula.joinVec (fun i ↦ clipTerm (ts₁ i) (h1 i))
            (fun i ↦ clipTerm (ts₁ i) (h1 i)))
          (CoherentFormula.joinVec (fun i ↦ clipTerm (ts₁ i) (h1 i))
            (fun i ↦ clipTerm (ts₂ i) (h2 i)))
          (Fin.addCases
            (fun i ↦ by simp only [CoherentFormula.joinVec_castAdd]; exact .eq_refl' _ _)
            (fun i ↦ by simp only [CoherentFormula.joinVec_natAdd]
                        exact hSat_mono (Finset.le_sup (Finset.mem_univ i)) (hs i) (heqs i)))
          (.eq (.func fn fun i ↦ .var (Fin.castAdd l i))
            (.func fn fun i ↦ .var (Fin.natAdd l i)))
        simp only [CoherentFormula.subst, Term.subst, CoherentFormula.joinVec_castAdd,
          CoherentFormula.joinVec_natAdd] at hc'
        simpa only [CoherentFormula.subst, Term.subst, clipTerm, Matrix.cons_val_zero,
          Matrix.cons_val_one] using
          CoherentProvable.trans (.and_intro (.refl _) (.eq_refl' _ _)) hc'
      rel_equiv := fun {l} R ts₁ ts₂ h ↦ propext ⟨hSat_congr ts₁ ts₂ h (.rel R Term.var),
        hSat_congr ts₂ ts₁ (fun i ↦ eqv.symm (h i)) (.rel R Term.var)⟩ }
  let Q := Quotient eqv
  have hQ_term : ∀ {l} (t : L.Term (Fin l)) (ts : Fin l → L.Term ℕ),
      t.realize (fun i ↦ (⟦ts i⟧ : Q)) = ⟦t.subst ts⟧ := fun t ts ↦ by
    rw [Term.realize_quotient_mk']; congr 1
    induction t with | var _ => rfl | func _ _ ih => change Term.func _ _ = _; simp [ih]
  have hQ_truth : ∀ {l} (α : CoherentFormula L l) (ts : Fin l → L.Term ℕ),
      α.Realize (fun i ↦ (⟦ts i⟧ : Q)) ↔ Sat α ts := by
    intro l α; induction α with
    | top => intro ts; exact ⟨fun _ ↦ ⟨Finset.univ.sup (fun i ↦ maxVar (ts i)), fun i ↦
        le_trans (Finset.le_sup (f := fun j ↦ maxVar (ts j)) (Finset.mem_univ i))
          (Nat.le_add_left _ _), .top_intro _⟩, fun _ ↦ trivial⟩
    | bot => intro _; exact ⟨False.elim, fun ⟨k, _, hk⟩ ↦ hΦnp k (.trans hk (.bot_elim _))⟩
    | eq t₁ t₂ =>
      intro ts; simp only [CoherentFormula.Realize, hQ_term, Quotient.eq]
      have hvec : ![t₁.subst ts, t₂.subst ts] = fun i ↦ (![t₁, t₂] i).subst ts :=
        funext fun i ↦ by fin_cases i <;> rfl
      change Sat (.eq (.var 0) (.var 1)) ![t₁.subst ts, t₂.subst ts] ↔ _
      rw [hvec, ← hSat_subst]; simp [CoherentFormula.subst, Term.subst]
    | rel R args => intro ts; simp only [CoherentFormula.Realize, hQ_term, relMap_quotient_mk']
                    exact (hSat_subst (α := .rel R Term.var) args ts).symm
    | and _ _ ih₁ ih₂ => intro ts; simp only [CoherentFormula.Realize, ih₁, ih₂]; exact
        ⟨fun ⟨h₁, h₂⟩ ↦ hSat_and h₁ h₂,
         fun h ↦ ⟨hSat_up h (.and_elim_left _ _), hSat_up h (.and_elim_right _ _)⟩⟩
    | or _ _ ih₁ ih₂ => intro ts; simp only [CoherentFormula.Realize, ih₁, ih₂]; exact
        ⟨fun h ↦ h.elim (fun h₁ ↦ hSat_up h₁ (.or_intro_left _ _))
          (fun h₂ ↦ hSat_up h₂ (.or_intro_right _ _)), hSat_or⟩
    | ex _ ih =>
      intro ts; simp only [CoherentFormula.Realize, hSat_ex]
      refine ⟨fun ⟨a, ha⟩ ↦ by
          obtain ⟨s, rfl⟩ := Quotient.exists_rep a
          exact ⟨s, (ih _).mp (by
            convert ha using 1
            exact funext fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x)⟩,
        fun ⟨s, hs⟩ ↦ ⟨⟦s⟧, by
          convert (ih (Fin.snoc ts s)).mpr hs using 1
          exact funext fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x⟩⟩
  have hQ_mod : T.Model Q := fun s hs v hsat ↦ by
    choose ts hts using fun i ↦ Quotient.exists_rep (v i)
    rw [show v = fun i ↦ ⟦ts i⟧ from funext fun i ↦ (hts i).symm, hQ_truth] at hsat ⊢
    exact hSat_up hsat (.axiom_mem hs)
  have hQ_φ : φ.Realize (fun i ↦ (⟦.var i.val⟧ : Q)) :=
    (hQ_truth φ _).mpr ⟨0, fun i ↦ by simp [maxVar]; omega, .refl _⟩
  have hQ_ψ : ¬ ψ.Realize (fun i ↦ (⟦.var i.val⟧ : Q)) := fun h ↦ by
    rcases (hQ_truth ψ _).mp h with ⟨k, _, hk⟩; exact hΦnp k hk
  have _ : Countable (L.Term ℕ) := by
    have _ : ∀ r, Countable (L.Functions r) := fun r ↦ Function.Injective.countable
      (f := fun f ↦ (⟨r, f⟩ : Σ m, L.Functions m)) fun _ _ h ↦ by cases h; rfl
    infer_instance
  have _ : Small.{0} Q := by
    have _ : Countable Q := Quotient.countable
    obtain ⟨f, hf⟩ := exists_injective_nat Q; exact ⟨Set.range f, ⟨Equiv.ofInjective f hf⟩⟩
  let e : Q ≃ ULift.{w₂} (Shrink.{0} Q) := (equivShrink Q).trans Equiv.ulift.symm
  obtain ⟨instM, hM, v, hφM, hψM⟩ := transfer_model e hQ_mod _ hQ_φ hQ_ψ
  exact ⟨ULift.{w₂} (Shrink.{0} Q), instM, ⟨e ⟦.var 0⟧⟩, hM, v, hφM, hψM⟩

/-- **Deligne / Joyal–Tierney conceptual completeness for countable coherent theories**:
a coherent sequent `φ ⊢ ψ` over a countable language `L` is provable from `T` if and only if
it holds in every `Type w` model of `T`. -/
theorem joyalTierney_countableCoherent_enoughModels {L : FirstOrder.Language.{u, v}}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    {T : CoherentTheory L} {n : ℕ} {φ ψ : CoherentFormula L n} :
    CoherentProvable T φ ψ ↔
      ∀ (M : Type w) [L.Structure M], T.Model M →
        ∀ v : Fin n → M, φ.Realize v → ψ.Realize v := by
  refine ⟨fun h M _ hM ↦ h.soundness_type hM, fun hsem ↦ ?_⟩; by_contra hnp
  by_cases hcase : ∃ heq : n = 0,
      CoherentProvable T (.and (heq ▸ φ) (.ex (.eq (.var 0) (.var 0)))) (heq ▸ ψ)
  · rcases hcase with ⟨rfl, hE⟩; obtain ⟨inst, hM, hφ, hψ⟩ := empty_domain_model.{w} hnp hE
    exact hψ (hsem PEmpty.{w + 1} hM Fin.elim0 hφ)
  · push Not at hcase; obtain ⟨M, inst, _, hM, v, hφ, hψ⟩ := henkin_nonempty_model.{w} hnp hcase
    exact hψ (hsem M hM v hφ)

end DeligneCompleteness

end PaperLib.Logic.KripkeJoyalGentzenBuchi
