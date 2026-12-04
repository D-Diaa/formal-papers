module

public import PaperLib.ModelTheory.Buchi.Language
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integer Büchi Arithmetic: Power Valuation, Language, and Standard Structures

Extends base-`p` Büchi arithmetic from `ℕ` to `ℤ`: defines `Int.powVal`, the first-order language
`FirstOrder.Language.intBuchi` of $(\mathbb{Z}, 0, +, V_p, \ge)$ with computable Gödel encoding,
ergonomic term and bounded-formula combinators in `FirstOrder.IntBuchi`, and the standard structures
`buchiStructureInt p` and complete theories `intBuchiTheory p` under standard Lean axioms.

## Main declarations

- `Int.powVal`, `Int.powVal_def`, `Int.powVal_zero`, `Int.powVal_natCast`, `Int.powVal_neg`,
  `Int.powVal_pos`, `Int.powVal_dvd_natAbs`, `Int.int_powVal_dvd`, `Int.powVal_eq_pow_iff`,
  `Int.powVal_eq_self_iff`, `Int.powVal_eq_natAbs_iff`, `Int.pow_dvd_iff_le_powVal`,
  `Int.powVal_two_neg_twelve`, `Int.powVal_three_neg_ten`: base-`p` power valuation on `ℤ`.
- `FirstOrder.intBuchiFunc`, `FirstOrder.intBuchiRel`, `FirstOrder.Language.intBuchi`,
  `FirstOrder.Language.intBuchi_def`, `FirstOrder.Language.instComputableLanguageIntBuchi`,
  `FirstOrder.Language.encodeFunc_intBuchi_zero`, `FirstOrder.Language.encodeFunc_intBuchi_add`,
  `FirstOrder.Language.encodeFunc_intBuchi_vp`, `FirstOrder.Language.encodeRel_intBuchi_ge`:
  language and computable signature of integer Büchi arithmetic.
- `FirstOrder.IntBuchi.zeroFunc`, `addFunc`, `vpFunc`, `geRel`, `zeroTerm`, `addTerm`, `vpTerm`,
  `nsmulTerm`, `geFormula`, `leFormula`, `ltFormula`, `gtFormula`, `conjFormula`, `disjFormula`,
  `exsN`, and their structural realization lemmas (`intBuchiZero`, `intBuchiAdd`, `intBuchiVp`,
  `intBuchiGe`, `realize_conjFormula`, `realize_disjFormula`, `realize_exsN`).
- `FirstOrder.Buchi.buchiStructureInt`, `FirstOrder.Buchi.intBuchiTheory`,
  `FirstOrder.Buchi.intBuchiTheory_isComplete`, `FirstOrder.Buchi.models_intBuchiTheory_int`,
  `FirstOrder.Buchi.realize_nsmulTerm_buchiStructureInt`,
  `FirstOrder.Buchi.realize_geFormula_buchiStructureInt`,
  `FirstOrder.Buchi.realize_leFormula_buchiStructureInt`,
  `FirstOrder.Buchi.realize_ltFormula_buchiStructureInt`,
  `FirstOrder.Buchi.realize_gtFormula_buchiStructureInt`.
-/

public section

/-! ### 1. Integer Power-Valuation Function `Int.powVal` -/

namespace Int

/-- For `p ≥ 2` and nonzero `n : ℤ`, `Int.powVal p n` is the largest power of `p` dividing
`|n|`, defined via `Nat.powVal p n.natAbs`; `Int.powVal p 0 = 0`. -/
def powVal (p : ℕ) (n : ℤ) : ℕ := Nat.powVal p n.natAbs

/-- Definitional unfolding of `Int.powVal`. -/
theorem powVal_def (p : ℕ) (n : ℤ) : powVal p n = Nat.powVal p n.natAbs := by rfl

/-- Evaluation of `Int.powVal` at `0`. -/
@[simp, grind =] theorem powVal_zero (p : ℕ) : powVal p 0 = 0 := by
  rw [powVal_def, Int.natAbs_zero, Nat.powVal_zero]

/-- On natural numbers cast to `ℤ`, `Int.powVal` agrees with `Nat.powVal`. -/
@[simp, grind =] theorem powVal_natCast (p n : ℕ) : powVal p (n : ℤ) = Nat.powVal p n := by
  rw [powVal_def, Int.natAbs_natCast]

/-- `Int.powVal` is invariant under integer negation. -/
@[simp, grind =] theorem powVal_neg (p : ℕ) (n : ℤ) : powVal p (-n) = powVal p n := by
  rw [powVal_def, powVal_def, Int.natAbs_neg]

/-- `Int.powVal p n` is strictly positive whenever `n ≠ 0`. -/
theorem powVal_pos (p : ℕ) {n : ℤ} (hn : n ≠ 0) : 0 < powVal p n :=
  Nat.powVal_pos p (Int.natAbs_pos.mpr hn)

/-- `Int.powVal p n` divides `n.natAbs` for all `p` and `n`. -/
theorem powVal_dvd_natAbs (p : ℕ) (n : ℤ) : powVal p n ∣ n.natAbs := Nat.powVal_dvd p n.natAbs

/-- `(Int.powVal p n : ℤ)` divides `n` for all `p` and `n`. -/
theorem int_powVal_dvd (p : ℕ) (n : ℤ) : (powVal p n : ℤ) ∣ n :=
  Int.natCast_dvd.mpr (powVal_dvd_natAbs p n)

private lemma natCast_pow_dvd_int_iff (p k : ℕ) (n : ℤ) :
    (p : ℤ) ^ k ∣ n ↔ p ^ k ∣ n.natAbs := by
  rw [← Nat.cast_pow p k, Int.natCast_dvd]

/-- For `p ≥ 2`, `Int.powVal p n = p ^ k` iff `(p : ℤ) ^ k ∣ n` and `¬ (p : ℤ) ^ (k + 1) ∣ n`. -/
theorem powVal_eq_pow_iff {p : ℕ} (hp : 2 ≤ p) (n : ℤ) (k : ℕ) :
    powVal p n = p ^ k ↔ (p : ℤ) ^ k ∣ n ∧ ¬ (p : ℤ) ^ (k + 1) ∣ n := by
  rw [powVal_def, Nat.powVal_eq_pow_iff hp n.natAbs k, natCast_pow_dvd_int_iff,
    natCast_pow_dvd_int_iff]

/-- For `p ≥ 2` and `n > 0`, `(Int.powVal p n : ℤ) = n` iff `n` is a nonnegative power of `p`. -/
theorem powVal_eq_self_iff {p : ℕ} (hp : 2 ≤ p) {n : ℤ} (hn : 0 < n) :
    (powVal p n : ℤ) = n ↔ ∃ k : ℕ, n = (p : ℤ) ^ k := by
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn.ne'
  have hn_eq : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn.le
  constructor
  · intro h; rw [powVal_def] at h
    obtain ⟨k, hk⟩ := (Nat.powVal_eq_self_iff hp hpos).mp (by omega : Nat.powVal p n.natAbs = _)
    exact ⟨k, by rw [← hn_eq, hk, Nat.cast_pow]⟩
  · rintro ⟨k, rfl⟩; rw [← Nat.cast_pow, powVal_natCast, Nat.powVal_pow hp]

/-- For `p ≥ 2` and `n ≠ 0`, `Int.powVal p n = n.natAbs` iff `n.natAbs` is a power of `p`. -/
theorem powVal_eq_natAbs_iff {p : ℕ} (hp : 2 ≤ p) {n : ℤ} (hn : n ≠ 0) :
    powVal p n = n.natAbs ↔ ∃ k : ℕ, n.natAbs = p ^ k := by
  rw [powVal_def]; exact Nat.powVal_eq_self_iff hp (Int.natAbs_pos.mpr hn)

/-- For `p ≥ 2` and `n ≠ 0`, `(p : ℤ) ^ k ∣ n` iff `p ^ k ≤ Int.powVal p n`. -/
theorem pow_dvd_iff_le_powVal {p : ℕ} (hp : 2 ≤ p) {n : ℤ} (hn : n ≠ 0) (k : ℕ) :
    (p : ℤ) ^ k ∣ n ↔ p ^ k ≤ powVal p n := by
  rw [natCast_pow_dvd_int_iff, powVal_def, Nat.pow_dvd_iff_le_powVal hp (Int.natAbs_pos.mpr hn)]

/-- Concrete positive witness: `Int.powVal 2 (-12) = 4`. -/
theorem powVal_two_neg_twelve : powVal 2 (-12) = 4 := by
  rw [show (-12 : ℤ) = -(12 : ℕ) by rfl, powVal_neg, powVal_natCast]
  exact Nat.powVal_two_twelve

/-- Concrete negative witness: `Int.powVal 3 (-10) = 1`. -/
theorem powVal_three_neg_ten : powVal 3 (-10) = 1 := by
  rw [show (-10 : ℤ) = -(10 : ℕ) by rfl, powVal_neg, powVal_natCast]
  exact Nat.powVal_three_ten

end Int

/-! ### 2. First-Order Language `Language.intBuchi` and Syntax Combinators -/

namespace FirstOrder

/-- Function symbols of integer Büchi arithmetic: `0`, `+`, and $p$-power valuation `V_p`. -/
inductive intBuchiFunc : ℕ → Type
  /-- The nullary constant symbol `0`. -/ | zero : intBuchiFunc 0
  /-- The binary addition symbol `+`. -/ | add : intBuchiFunc 2
  /-- The unary $p$-power valuation symbol `V_p`. -/ | vp : intBuchiFunc 1
  deriving DecidableEq

/-- Relation symbols of integer Büchi arithmetic: binary comparison `≥`. -/
inductive intBuchiRel : ℕ → Type
  /-- The binary `≥` comparison symbol. -/ | ge : intBuchiRel 2
  deriving DecidableEq

namespace Language

/-- The first-order language of integer Büchi arithmetic `(0, +, V_p, ≥)`. -/
@[expose] def intBuchi : Language := { Functions := intBuchiFunc, Relations := intBuchiRel }

/-- Definitional unfolding of `FirstOrder.Language.intBuchi`. -/
theorem intBuchi_def :
    Language.intBuchi = { Functions := intBuchiFunc, Relations := intBuchiRel } := rfl

private lemma computablePred_finiteRange (F : ℕ → Type) (enc : ∀ n, F n → ℕ)
    (l : List (Σ n, F n)) (hl : ∀ n (x : F n), ⟨n, x⟩ ∈ l) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F p.1, enc p.1 x = p.2 := by
  let pairs := l.map fun s ↦ (s.1, enc s.1 s.2)
  have hmem : Primrec fun p : ℕ × ℕ ↦ pairs.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const pairs) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      (l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true) ↔ p ∈ l' := by
    intro l' p; induction l' with | nil => simp | cons _ _ ih => simp [ih]
  refine ((Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (pairs.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff pairs)).of_eq fun p ↦ ?_
  rcases p with ⟨n, c⟩; simp only [pairs, List.mem_map, Prod.mk.injEq, Sigma.exists]
  exact ⟨fun ⟨_, x, _, h1, h2⟩ ↦ by subst h1; exact ⟨x, h2⟩,
    fun ⟨x, hx⟩ ↦ ⟨n, x, hl n x, rfl, hx⟩⟩

/-- `Language.intBuchi` is computable with codes `.zero ↦ 0`, `.add ↦ 1`, `.vp ↦ 2`, `.ge ↦ 0`. -/
@[no_expose]
instance instComputableLanguageIntBuchi : ComputableLanguage Language.intBuchi where
  encodeFunc {n} f := match f with | .zero => 0 | .add => 1 | .vp => 2
  encodeFunc_injective {n} f₁ f₂ _ := by cases f₁ <;> cases f₂ <;> rfl
  encodeRel {n} r := match r with | .ge => 0
  encodeRel_injective {n} r₁ r₂ _ := by cases r₁; cases r₂; rfl
  computablePred_funcRange := computablePred_finiteRange Language.intBuchi.Functions
    (fun _ f ↦ match f with | .zero => 0 | .add => 1 | .vp => 2)
    [⟨0, .zero⟩, ⟨2, .add⟩, ⟨1, .vp⟩] (fun _ f ↦ by cases f <;> simp)
  computablePred_relRange := computablePred_finiteRange Language.intBuchi.Relations
    (fun _ r ↦ match r with | .ge => 0) [⟨2, .ge⟩] (fun _ r ↦ by cases r; simp)

/-- Gödel code of `intBuchiFunc.zero` is `0`. -/
@[simp] theorem encodeFunc_intBuchi_zero :
    ComputableLanguage.encodeFunc (L := Language.intBuchi) intBuchiFunc.zero = 0 := by rfl

/-- Gödel code of `intBuchiFunc.add` is `1`. -/
@[simp] theorem encodeFunc_intBuchi_add :
    ComputableLanguage.encodeFunc (L := Language.intBuchi) intBuchiFunc.add = 1 := by rfl

/-- Gödel code of `intBuchiFunc.vp` is `2`. -/
@[simp] theorem encodeFunc_intBuchi_vp :
    ComputableLanguage.encodeFunc (L := Language.intBuchi) intBuchiFunc.vp = 2 := by rfl

/-- Gödel code of `intBuchiRel.ge` is `0`. -/
@[simp] theorem encodeRel_intBuchi_ge :
    ComputableLanguage.encodeRel (L := Language.intBuchi) intBuchiRel.ge = 0 := by rfl

end Language

namespace IntBuchi

open FirstOrder.Language BoundedFormula

/-- `intBuchiFunc.zero` typed in `Language.intBuchi.Functions 0`. -/
abbrev zeroFunc : Language.intBuchi.Functions 0 := intBuchiFunc.zero

/-- `intBuchiFunc.add` typed in `Language.intBuchi.Functions 2`. -/
abbrev addFunc : Language.intBuchi.Functions 2 := intBuchiFunc.add

/-- `intBuchiFunc.vp` typed in `Language.intBuchi.Functions 1`. -/
abbrev vpFunc : Language.intBuchi.Functions 1 := intBuchiFunc.vp

/-- `intBuchiRel.ge` typed in `Language.intBuchi.Relations 2`. -/
abbrev geRel : Language.intBuchi.Relations 2 := intBuchiRel.ge

section TermSyntax

variable {α β : Type*}

/-- Constant zero term in `Language.intBuchi.Term α`. -/
def zeroTerm : Language.intBuchi.Term α := Constants.term zeroFunc

/-- Definitional unfolding of `zeroTerm`. -/
theorem zeroTerm_def : (zeroTerm : Language.intBuchi.Term α) = Constants.term zeroFunc := by rfl

/-- Addition term `t₁ + t₂` in `Language.intBuchi.Term α`. -/
def addTerm (t₁ t₂ : Language.intBuchi.Term α) : Language.intBuchi.Term α :=
  addFunc.apply₂ t₁ t₂

/-- Definitional unfolding of `addTerm`. -/
theorem addTerm_def (t₁ t₂ : Language.intBuchi.Term α) :
    addTerm t₁ t₂ = addFunc.apply₂ t₁ t₂ := by rfl

/-- Power-valuation term `V_p(t)` in `Language.intBuchi.Term α`. -/
def vpTerm (t : Language.intBuchi.Term α) : Language.intBuchi.Term α := vpFunc.apply₁ t

/-- Definitional unfolding of `vpTerm`. -/
theorem vpTerm_def (t : Language.intBuchi.Term α) : vpTerm t = vpFunc.apply₁ t := by rfl

/-- Canonical `Zero` instance on `Language.intBuchi.Term α`. -/
instance instZeroIntBuchiTerm : Zero (Language.intBuchi.Term α) := ⟨zeroTerm⟩

/-- Definitional unfolding of `0 : Language.intBuchi.Term α`. -/
theorem zero_def : (0 : Language.intBuchi.Term α) = zeroTerm := by rfl

/-- Simplification rewriting `zeroTerm` to `0`. -/
@[simp, grind =] theorem zeroTerm_eq_zero : (zeroTerm : Language.intBuchi.Term α) = 0 := by rfl

/-- Canonical `Add` instance on `Language.intBuchi.Term α`. -/
instance instAddIntBuchiTerm : Add (Language.intBuchi.Term α) := ⟨addTerm⟩

/-- Definitional unfolding of `+` on `Language.intBuchi.Term α`. -/
theorem add_def (t₁ t₂ : Language.intBuchi.Term α) : t₁ + t₂ = addTerm t₁ t₂ := by rfl

/-- Simplification rewriting `addTerm t₁ t₂` to `t₁ + t₂`. -/
@[simp, grind =] theorem addTerm_eq_add (t₁ t₂ : Language.intBuchi.Term α) :
    addTerm t₁ t₂ = t₁ + t₂ := by rfl

/-- `n`-fold addition term `t + ⋯ + t` (`n` times) in `Language.intBuchi.Term α`. -/
def nsmulTerm : ℕ → Language.intBuchi.Term α → Language.intBuchi.Term α
  | 0, _ => 0 | n + 1, t => nsmulTerm n t + t

/-- Definitional unfolding of `nsmulTerm`. -/
theorem nsmulTerm_def (n : ℕ) (t : Language.intBuchi.Term α) :
    nsmulTerm n t = match n with | 0 => 0 | n + 1 => nsmulTerm n t + t := by cases n <;> rfl

/-- `nsmulTerm 0 t = 0`. -/
@[simp, grind =] theorem nsmulTerm_zero (t : Language.intBuchi.Term α) : nsmulTerm 0 t = 0 := by rfl

/-- `nsmulTerm (n + 1) t = nsmulTerm n t + t`. -/
@[simp, grind =] theorem nsmulTerm_succ (n : ℕ) (t : Language.intBuchi.Term α) :
    nsmulTerm (n + 1) t = nsmulTerm n t + t := by rfl

/-- Variable relabeling commutes with `0`. -/
@[simp, grind =] theorem relabel_zero (g : α → β) :
    (0 : Language.intBuchi.Term α).relabel g = 0 := by
  change Term.func zeroFunc _ = Term.func zeroFunc default; exact congr rfl (Subsingleton.elim _ _)

/-- Variable relabeling commutes with `+`. -/
@[simp, grind =] theorem relabel_add (g : α → β) (t₁ t₂ : Language.intBuchi.Term α) :
    (t₁ + t₂).relabel g = t₁.relabel g + t₂.relabel g := by
  change Term.func addFunc _ = Term.func addFunc ![t₁.relabel g, t₂.relabel g]
  exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

/-- Variable relabeling commutes with `vpTerm`. -/
@[simp, grind =] theorem relabel_vpTerm (g : α → β) (t : Language.intBuchi.Term α) :
    (vpTerm t).relabel g = vpTerm (t.relabel g) := by
  change Term.func vpFunc _ = Term.func vpFunc ![t.relabel g]
  exact congr rfl (funext fun i ↦ by fin_cases i; rfl)

/-- Variable relabeling commutes with `nsmulTerm`. -/
@[simp, grind =] theorem relabel_nsmulTerm (g : α → β) (n : ℕ) (t : Language.intBuchi.Term α) :
    (nsmulTerm n t).relabel g = nsmulTerm n (t.relabel g) := by
  induction n with | zero => simp | succ n ih => simp [ih]

end TermSyntax

section FormulaSyntax

variable {α : Type*} {k : ℕ}

/-- Atomic comparison formula `t₁ ≥ t₂` in `Language.intBuchi.BoundedFormula α k`. -/
def geFormula (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula α k := geRel.boundedFormula₂ t₁ t₂

/-- Definitional unfolding of `geFormula`. -/
theorem geFormula_def (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    geFormula t₁ t₂ = geRel.boundedFormula₂ t₁ t₂ := by rfl

/-- Comparison formula `t₁ ≤ t₂`, defined as `geFormula t₂ t₁`. -/
def leFormula (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula α k := geFormula t₂ t₁

/-- Definitional unfolding of `leFormula`. -/
theorem leFormula_def (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    leFormula t₁ t₂ = geFormula t₂ t₁ := by rfl

/-- Strict comparison formula `t₁ < t₂`, defined as `∼(geFormula t₁ t₂)`. -/
def ltFormula (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula α k := ∼(geFormula t₁ t₂)

/-- Definitional unfolding of `ltFormula`. -/
theorem ltFormula_def (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    ltFormula t₁ t₂ = ∼(geFormula t₁ t₂) := by rfl

/-- Strict comparison formula `t₁ > t₂`, defined as `∼(leFormula t₁ t₂)`. -/
def gtFormula (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula α k := ∼(leFormula t₁ t₂)

/-- Definitional unfolding of `gtFormula`. -/
theorem gtFormula_def (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    gtFormula t₁ t₂ = ∼(leFormula t₁ t₂) := by rfl

/-- Finite conjunction over a list of bounded formulas in `Language.intBuchi`. -/
def conjFormula (fs : List (Language.intBuchi.BoundedFormula α k)) :
    Language.intBuchi.BoundedFormula α k := fs.foldr (· ⊓ ·) ⊤

/-- Definitional unfolding of `conjFormula`. -/
theorem conjFormula_def (fs : List (Language.intBuchi.BoundedFormula α k)) :
    conjFormula fs = fs.foldr (· ⊓ ·) ⊤ := by rfl

/-- `conjFormula [] = ⊤`. -/
@[simp, grind =] theorem conjFormula_nil :
    conjFormula ([] : List (Language.intBuchi.BoundedFormula α k)) = ⊤ := by rfl

/-- `conjFormula (φ :: fs) = φ ⊓ conjFormula fs`. -/
@[simp, grind =] theorem conjFormula_cons (φ : Language.intBuchi.BoundedFormula α k)
    (fs : List (Language.intBuchi.BoundedFormula α k)) :
    conjFormula (φ :: fs) = φ ⊓ conjFormula fs := by rfl

/-- Finite disjunction over a list of bounded formulas in `Language.intBuchi`. -/
def disjFormula (fs : List (Language.intBuchi.BoundedFormula α k)) :
    Language.intBuchi.BoundedFormula α k := fs.foldr (· ⊔ ·) ⊥

/-- Definitional unfolding of `disjFormula`. -/
theorem disjFormula_def (fs : List (Language.intBuchi.BoundedFormula α k)) :
    disjFormula fs = fs.foldr (· ⊔ ·) ⊥ := by rfl

/-- `disjFormula [] = ⊥`. -/
@[simp, grind =] theorem disjFormula_nil :
    disjFormula ([] : List (Language.intBuchi.BoundedFormula α k)) = ⊥ := by rfl

/-- `disjFormula (φ :: fs) = φ ⊔ disjFormula fs`. -/
@[simp, grind =] theorem disjFormula_cons (φ : Language.intBuchi.BoundedFormula α k)
    (fs : List (Language.intBuchi.BoundedFormula α k)) :
    disjFormula (φ :: fs) = φ ⊔ disjFormula fs := by rfl

/-- Prefix of `m` nested existential quantifiers binding the highest `m` variables. -/
def exsN {k : ℕ} : (m : ℕ) →
    Language.intBuchi.BoundedFormula α (k + m) → Language.intBuchi.BoundedFormula α k
  | 0, φ => φ | m + 1, φ => exsN m φ.ex

/-- Definitional unfolding of `exsN`. -/
theorem exsN_def (m : ℕ) (φ : Language.intBuchi.BoundedFormula α (k + m)) :
    exsN m φ = match m with | 0 => φ | m + 1 => exsN m φ.ex := by cases m <;> rfl

/-- `exsN 0 φ = φ`. -/
@[simp, grind =] theorem exsN_zero (φ : Language.intBuchi.BoundedFormula α k) :
    exsN 0 φ = φ := by rfl

/-- `exsN (m + 1) φ = exsN m φ.ex`. -/
@[simp, grind =] theorem exsN_succ (m : ℕ) (φ : Language.intBuchi.BoundedFormula α (k + (m + 1))) :
    exsN (m + 1) φ = exsN m φ.ex := by rfl

end FormulaSyntax

end IntBuchi

end FirstOrder

/-! ### 3. Standard Integer Büchi Structure and Complete Theory -/

namespace FirstOrder

namespace IntBuchi

open FirstOrder.Language Structure BoundedFormula

section StructureOps

variable (M : Type*) [Language.intBuchi.Structure M]

/-- Interpretation of constant `0` in a `Language.intBuchi.Structure M`. -/
def intBuchiZero : M := funMap zeroFunc ![]

/-- Definitional unfolding of `intBuchiZero`. -/
theorem intBuchiZero_def : intBuchiZero M = funMap zeroFunc ![] := by rfl

/-- Interpretation of addition `+` in a `Language.intBuchi.Structure M`. -/
def intBuchiAdd (x y : M) : M := funMap addFunc ![x, y]

/-- Definitional unfolding of `intBuchiAdd`. -/
theorem intBuchiAdd_def (x y : M) : intBuchiAdd M x y = funMap addFunc ![x, y] := by rfl

/-- Interpretation of power valuation `V_p` in a `Language.intBuchi.Structure M`. -/
def intBuchiVp (x : M) : M := funMap vpFunc ![x]

/-- Definitional unfolding of `intBuchiVp`. -/
theorem intBuchiVp_def (x : M) : intBuchiVp M x = funMap vpFunc ![x] := by rfl

/-- Interpretation of relation `≥` in a `Language.intBuchi.Structure M`. -/
def intBuchiGe (x y : M) : Prop := RelMap geRel ![x, y]

/-- Definitional unfolding of `intBuchiGe`. -/
theorem intBuchiGe_def (x y : M) : intBuchiGe M x y = RelMap geRel ![x, y] := by rfl

variable {M}

/-- `funMap zeroFunc` evaluates to `intBuchiZero M`. -/
@[simp, grind =] theorem funMap_zero (x : Fin 0 → M) : funMap zeroFunc x = intBuchiZero M :=
  congr rfl (Subsingleton.elim x ![])

/-- `funMap addFunc` evaluates to `intBuchiAdd M`. -/
@[simp, grind =] theorem funMap_add (x : Fin 2 → M) :
    funMap addFunc x = intBuchiAdd M (x 0) (x 1) :=
  congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

/-- `funMap vpFunc` evaluates to `intBuchiVp M`. -/
@[simp, grind =] theorem funMap_vp (x : Fin 1 → M) : funMap vpFunc x = intBuchiVp M (x 0) :=
  congr rfl (funext fun i ↦ by fin_cases i; rfl)

/-- `RelMap geRel` reduces to `intBuchiGe M`. -/
@[simp, grind =] theorem relMap_ge (x : Fin 2 → M) :
    RelMap geRel x ↔ intBuchiGe M (x 0) (x 1) := by
  rw [intBuchiGe_def]; exact (congr rfl (funext fun i ↦ by fin_cases i <;> rfl)).to_iff

/-- Realization of `0 : Language.intBuchi.Term α`. -/
@[simp, grind =] theorem realize_zero {α : Type*} (v : α → M) :
    Term.realize v (0 : Language.intBuchi.Term α) = intBuchiZero M := by
  change Term.realize v (Constants.term zeroFunc) = intBuchiZero M
  rw [Constants.term, Term.realize_func, funMap_zero]

/-- Realization of `t₁ + t₂`. -/
@[simp, grind =] theorem realize_add {α : Type*} (v : α → M)
    (t₁ t₂ : Language.intBuchi.Term α) :
    Term.realize v (t₁ + t₂) = intBuchiAdd M (Term.realize v t₁) (Term.realize v t₂) := by
  change Term.realize v (addTerm t₁ t₂) = _
  rw [addTerm_def, Term.realize_functions_apply₂, funMap_add]; rfl

/-- Realization of `vpTerm t`. -/
@[simp, grind =] theorem realize_vpTerm {α : Type*} (v : α → M) (t : Language.intBuchi.Term α) :
    Term.realize v (vpTerm t) = intBuchiVp M (Term.realize v t) := by
  rw [vpTerm_def, Term.realize_functions_apply₁, funMap_vp, Matrix.cons_val_zero]

/-- Realization of `geFormula t₁ t₂` in any `Language.intBuchi.Structure M`. -/
theorem realize_geFormula {α : Type*} {k : ℕ} (v : α → M) (xs : Fin k → M)
    (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    (geFormula t₁ t₂).Realize v xs ↔
      intBuchiGe M (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [geFormula_def, realize_rel₂, relMap_ge, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Realization of `conjFormula fs`. -/
@[simp] theorem realize_conjFormula {α : Type*} {k : ℕ}
    (fs : List (Language.intBuchi.BoundedFormula α k)) (v : α → M) (xs : Fin k → M) :
    (conjFormula fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs :=
  BoundedFormula.realize_foldr_inf fs v xs

/-- Realization of `disjFormula fs`. -/
@[simp] theorem realize_disjFormula {α : Type*} {k : ℕ}
    (fs : List (Language.intBuchi.BoundedFormula α k)) (v : α → M) (xs : Fin k → M) :
    (disjFormula fs).Realize v xs ↔ ∃ φ ∈ fs, φ.Realize v xs :=
  BoundedFormula.realize_foldr_sup fs v xs

omit [Language.intBuchi.Structure M] in
private lemma snoc_append_eq {k m : ℕ} (xs : Fin k → M) (ys : Fin m → M) (y : M) :
    Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
  ext i; refine Fin.lastCases ?_ (Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)) i
  · rw [Fin.snoc_last, show (Fin.last (k.add m) : Fin (k.add m + 1)) =
      Fin.natAdd k (Fin.last m) by ext; rfl, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, show (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a by ext; rfl,
      Fin.append_left, Fin.append_left]
  · rw [Fin.snoc_castSucc, show (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc by ext; rfl,
      Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

/-- Realization of `exsN m φ` quantifies over `ys : Fin m → M` appended to `xs`. -/
@[simp] theorem realize_exsN {α : Type*} {k m : ℕ}
    (φ : Language.intBuchi.BoundedFormula α (k + m)) (v : α → M) (xs : Fin k → M) :
    (exsN m φ).Realize v xs ↔ ∃ ys : Fin m → M, φ.Realize v (Fin.append xs ys) := by
  induction m with
  | zero =>
    have happ (ys : Fin 0 → M) : Fin.append xs ys = xs := by
      ext i; simpa using Fin.append_left xs ys i
    rw [exsN_zero]; exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [happ]⟩, fun ⟨ys, h⟩ ↦ by rwa [happ] at h⟩
  | succ m ih =>
    rw [exsN_succ, ih φ.ex]; simp only [realize_ex]
    exact ⟨fun ⟨ys, y, hy⟩ ↦ ⟨Fin.snoc ys y, by rwa [← snoc_append_eq]⟩,
      fun ⟨zs, hzs⟩ ↦ ⟨Fin.init zs, zs (Fin.last m), by rwa [snoc_append_eq, Fin.snoc_init_self]⟩⟩

end StructureOps

end IntBuchi

namespace Buchi

open FirstOrder.Language BoundedFormula

/-- Standard base-`p` integer Büchi structure `(ℤ, 0, +, Int.powVal p, ≥)` on `ℤ`. -/
@[instance_reducible]
def buchiStructureInt (p : ℕ) : Language.intBuchi.Structure ℤ where
  funMap | .zero, _ => 0 | .add, x => x 0 + x 1 | .vp, x => (Int.powVal p (x 0) : ℤ)
  RelMap | .ge, x => x 1 ≤ x 0

/-- `intBuchiZero` in `buchiStructureInt p` is `0`. -/
@[simp] theorem intBuchiZero_buchiStructureInt (p : ℕ) :
    @IntBuchi.intBuchiZero ℤ (buchiStructureInt p) = 0 := by rfl

/-- `intBuchiAdd` in `buchiStructureInt p` is integer addition. -/
@[simp] theorem intBuchiAdd_buchiStructureInt (p : ℕ) (x y : ℤ) :
    @IntBuchi.intBuchiAdd ℤ (buchiStructureInt p) x y = x + y := by rfl

/-- `intBuchiVp` in `buchiStructureInt p` is `(Int.powVal p x : ℤ)`. -/
@[simp] theorem intBuchiVp_buchiStructureInt (p : ℕ) (x : ℤ) :
    @IntBuchi.intBuchiVp ℤ (buchiStructureInt p) x = (Int.powVal p x : ℤ) := by rfl

/-- `intBuchiGe` in `buchiStructureInt p` is `y ≤ x`. -/
@[simp] theorem intBuchiGe_buchiStructureInt (p : ℕ) (x y : ℤ) :
    @IntBuchi.intBuchiGe ℤ (buchiStructureInt p) x y ↔ y ≤ x := by exact Iff.rfl

/-- Realization of `IntBuchi.nsmulTerm n t` in `buchiStructureInt p`. -/
@[simp] theorem realize_nsmulTerm_buchiStructureInt {α : Type*} (p : ℕ) (v : α → ℤ)
    (n : ℕ) (t : Language.intBuchi.Term α) :
    @Term.realize Language.intBuchi ℤ (buchiStructureInt p) α v (IntBuchi.nsmulTerm n t) =
      (n : ℤ) * @Term.realize Language.intBuchi ℤ (buchiStructureInt p) α v t := by
  let _ := buchiStructureInt p
  induction n with
  | zero =>
    rw [IntBuchi.nsmulTerm_zero, IntBuchi.realize_zero, intBuchiZero_buchiStructureInt]; simp
  | succ n ih =>
    rw [IntBuchi.nsmulTerm_succ, IntBuchi.realize_add, intBuchiAdd_buchiStructureInt, ih]
    push_cast; ring

/-- Realization of `IntBuchi.geFormula t₁ t₂` in `buchiStructureInt p`. -/
@[simp] theorem realize_geFormula_buchiStructureInt {α : Type*} {k : ℕ} (p : ℕ)
    (v : α → ℤ) (xs : Fin k → ℤ) (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) α k
        (IntBuchi.geFormula t₁ t₂) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₂ ≤
        @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₁ := by
  rw [@IntBuchi.realize_geFormula ℤ (buchiStructureInt p), intBuchiGe_buchiStructureInt]

/-- Realization of `IntBuchi.leFormula t₁ t₂` in `buchiStructureInt p`. -/
@[simp] theorem realize_leFormula_buchiStructureInt {α : Type*} {k : ℕ} (p : ℕ)
    (v : α → ℤ) (xs : Fin k → ℤ) (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) α k
        (IntBuchi.leFormula t₁ t₂) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₁ ≤
        @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₂ := by
  rw [IntBuchi.leFormula_def]; exact realize_geFormula_buchiStructureInt p v xs t₂ t₁

/-- Realization of `IntBuchi.ltFormula t₁ t₂` in `buchiStructureInt p`. -/
@[simp] theorem realize_ltFormula_buchiStructureInt {α : Type*} {k : ℕ} (p : ℕ)
    (v : α → ℤ) (xs : Fin k → ℤ) (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) α k
        (IntBuchi.ltFormula t₁ t₂) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₁ <
        @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₂ := by
  let _ := buchiStructureInt p
  rw [IntBuchi.ltFormula_def, realize_not, realize_geFormula_buchiStructureInt, not_le]

/-- Realization of `IntBuchi.gtFormula t₁ t₂` in `buchiStructureInt p`. -/
@[simp] theorem realize_gtFormula_buchiStructureInt {α : Type*} {k : ℕ} (p : ℕ)
    (v : α → ℤ) (xs : Fin k → ℤ) (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) α k
        (IntBuchi.gtFormula t₁ t₂) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₂ <
        @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₁ := by
  rw [IntBuchi.gtFormula_def]; exact realize_ltFormula_buchiStructureInt p v xs t₂ t₁

/-- The complete first-order theory of `(ℤ, 0, +, Int.powVal p, ≥)`. -/
def intBuchiTheory (p : ℕ) : Language.intBuchi.Theory :=
  @Language.completeTheory Language.intBuchi ℤ (buchiStructureInt p)

/-- Definitional unfolding of `intBuchiTheory`. -/
theorem intBuchiTheory_def (p : ℕ) :
    intBuchiTheory p = @Language.completeTheory Language.intBuchi ℤ (buchiStructureInt p) := by
  rfl

/-- Membership in `intBuchiTheory p` coincides with realization in `buchiStructureInt p`. -/
@[simp, grind =] theorem mem_intBuchiTheory_iff (p : ℕ) (φ : Language.intBuchi.Sentence) :
    φ ∈ intBuchiTheory p ↔ @Sentence.Realize Language.intBuchi ℤ (buchiStructureInt p) φ := by
  exact Iff.rfl

/-- `intBuchiTheory p` is a complete first-order theory for every `p`. -/
theorem intBuchiTheory_isComplete (p : ℕ) : (intBuchiTheory p).IsComplete :=
  @Language.completeTheory.isComplete Language.intBuchi ℤ (buchiStructureInt p) inferInstance

/-- `ℤ` equipped with `buchiStructureInt p` models `intBuchiTheory p`. -/
theorem models_intBuchiTheory_int (p : ℕ) :
    @Theory.Model Language.intBuchi ℤ (buchiStructureInt p) (intBuchiTheory p) :=
  @Language.model_completeTheory Language.intBuchi ℤ (buchiStructureInt p)

end Buchi

end FirstOrder
