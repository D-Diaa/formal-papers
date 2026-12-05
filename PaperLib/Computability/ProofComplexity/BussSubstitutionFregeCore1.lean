module

public import Mathlib.Tactic
public import Mathlib.Data.List.Dedup

@[expose] public section

namespace PaperLib.Computability.ProofComplexity.BussSubstitutionFrege

/-!
# Substitution Frege and 0/1-Substitution Frege: Core Infrastructure

This module formalizes classical propositional formulas over `ℕ` variables with connectives
`⊥`, `→`, `¬`, `∧`, `∨`, together with three Hilbert-style propositional proof systems:
1. `FregeProof`: a standard Frege (Hilbert) system with Modus Ponens.
2. `SF01Proof`: `0/1`-Substitution Frege, extending Frege with simultaneous substitution
   restricted to truth constants `⊥` and `⊤` (leaving unmapped variables fixed).
3. `SFProof`: Substitution Frege, extending Frege with arbitrary simultaneous formula
   substitution.

We prove soundness for all three systems and the line- and size-preserving embeddings
`FregeProof.toSF01` and `SF01Proof.toSF`. We also develop tree-structured Hilbert derivations
(`HilbertDeriv`), the Deduction Theorem (`HilbertDeriv.deduct`) with node-count and formula-size
bounds, flattening to linear Frege derivations (`HilbertDeriv.toLines`), and congruence and
case-split derivations (`substCongDeriv`, `caseSplitDeriv`) together with explicit size bounds.
-/

/-! ## Section 1: Propositional Formulas, Semantics, Size, Variables, and Substitution -/

/-- Propositional formulas over `ℕ`-indexed variables with connectives `⊥`, `→`, `¬`, `∧`, `∨`. -/
inductive Formula : Type where
  | var : ℕ → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  deriving DecidableEq, Repr

/-- The truth constant `⊤`, defined as `¬⊥`. -/
def Formula.top : Formula := .neg .bot

/-- The biconditional `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def Formula.iff (φ ψ : Formula) : Formula := .and (.imp φ ψ) (.imp ψ φ)

/-- Truth-table evaluation of a propositional formula under a Boolean assignment `v`. -/
def Formula.eval (v : ℕ → Bool) : Formula → Bool
  | .var n => v n
  | .bot => false
  | .imp φ ψ => (!φ.eval v) || ψ.eval v
  | .neg φ => !φ.eval v
  | .and φ ψ => φ.eval v && ψ.eval v
  | .or φ ψ => φ.eval v || ψ.eval v

/-- A propositional formula is a tautology if it evaluates to `true` under every assignment. -/
def Formula.IsTautology (φ : Formula) : Prop :=
  ∀ v : ℕ → Bool, φ.eval v = true

/-- Symbol size (number of AST nodes) of a propositional formula. -/
def Formula.size : Formula → ℕ
  | .var _ => 1
  | .bot => 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- List of variable occurrences (in left-to-right traversal order) of a formula. -/
def Formula.vars : Formula → List ℕ
  | .var n => [n]
  | .bot => []
  | .imp φ ψ => φ.vars ++ ψ.vars
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ++ ψ.vars
  | .or φ ψ => φ.vars ++ ψ.vars

/-- Strict upper bound on all variable indices occurring in a formula. -/
def Formula.freshBound : Formula → ℕ
  | .var n => n + 1
  | .bot => 0
  | .imp φ ψ => max φ.freshBound ψ.freshBound
  | .neg φ => φ.freshBound
  | .and φ ψ => max φ.freshBound ψ.freshBound
  | .or φ ψ => max φ.freshBound ψ.freshBound

/-- Simultaneous substitution of formulas for variables throughout a formula. -/
def Formula.subst (σ : ℕ → Formula) : Formula → Formula
  | .var n => σ n
  | .bot => .bot
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)

/-- The single-variable substitution mapping `x ↦ E` and fixing all other variables. -/
def Formula.singleSubst (x : ℕ) (E : Formula) : ℕ → Formula :=
  fun y => if y = x then E else .var y

/-- Substitution of a single variable `x` by a formula `E` inside `φ`. -/
def Formula.substOne (φ : Formula) (x : ℕ) (E : Formula) : Formula :=
  φ.subst (Formula.singleSubst x E)

/-- A substitution is a `0/1`-substitution if every variable is either fixed or mapped to
`⊥` or `⊤`. -/
def IsSubst01 (σ : ℕ → Formula) : Prop :=
  ∀ x : ℕ, σ x = .var x ∨ σ x = .bot ∨ σ x = Formula.top

lemma Formula.size_pos (φ : Formula) : 1 ≤ φ.size := by
  cases φ <;> simp [Formula.size]

lemma Formula.size_top : Formula.top.size = 2 := rfl

lemma Formula.size_iff (φ ψ : Formula) :
    (φ.iff ψ).size = 2 * φ.size + 2 * ψ.size + 3 := by
  simp only [Formula.iff, Formula.size]
  omega

lemma Formula.eval_subst (v : ℕ → Bool) (σ : ℕ → Formula) (φ : Formula) :
    (φ.subst σ).eval v = φ.eval (fun x => (σ x).eval v) := by
  induction φ <;> simp [Formula.subst, Formula.eval, *]

lemma Formula.subst_id (φ : Formula) : φ.subst Formula.var = φ := by
  induction φ <;> simp [Formula.subst, *]

lemma Formula.subst_subst (φ : Formula) (σ τ : ℕ → Formula) :
    (φ.subst σ).subst τ = φ.subst (fun x => (σ x).subst τ) := by
  induction φ <;> simp only [Formula.subst, *]

lemma Formula.subst_congr {φ : Formula} {σ τ : ℕ → Formula}
    (h : ∀ x ∈ φ.vars, σ x = τ x) : φ.subst σ = φ.subst τ := by
  induction φ with
  | var n =>
    exact h n (List.mem_singleton_self n)
  | bot =>
    rfl
  | imp φ ψ ihφ ihψ =>
    simp only [Formula.subst]
    rw [ihφ (fun x hx => h x (List.mem_append_left _ hx)),
        ihψ (fun x hx => h x (List.mem_append_right _ hx))]
  | neg φ ihφ =>
    simp only [Formula.subst]
    rw [ihφ h]
  | and φ ψ ihφ ihψ =>
    simp only [Formula.subst]
    rw [ihφ (fun x hx => h x (List.mem_append_left _ hx)),
        ihψ (fun x hx => h x (List.mem_append_right _ hx))]
  | or φ ψ ihφ ihψ =>
    simp only [Formula.subst]
    rw [ihφ (fun x hx => h x (List.mem_append_left _ hx)),
        ihψ (fun x hx => h x (List.mem_append_right _ hx))]

lemma Formula.substOne_of_not_mem {φ : Formula} {x : ℕ} {E : Formula}
    (hx : x ∉ φ.vars) : φ.substOne x E = φ := by
  rw [Formula.substOne]
  trans φ.subst Formula.var
  · apply Formula.subst_congr
    intro y hy
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    simp [Formula.singleSubst, hne]
  · exact Formula.subst_id φ

lemma Formula.vars_length_le_size (φ : Formula) : φ.vars.length ≤ φ.size := by
  induction φ <;> simp [Formula.vars, Formula.size] <;> omega

lemma Formula.lt_freshBound_of_mem_vars {φ : Formula} {v : ℕ}
    (hv : v ∈ φ.vars) : v < φ.freshBound := by
  induction φ with
  | var n =>
    simp only [Formula.vars, List.mem_singleton] at hv
    subst hv
    simp [Formula.freshBound]
  | bot =>
    simp [Formula.vars] at hv
  | imp φ ψ ihφ ihψ =>
    simp only [Formula.vars, List.mem_append, Formula.freshBound] at hv ⊢
    rcases hv with h | h
    · exact lt_of_lt_of_le (ihφ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ihψ h) (le_max_right _ _)
  | neg φ ih =>
    exact ih hv
  | and φ ψ ihφ ihψ =>
    simp only [Formula.vars, List.mem_append, Formula.freshBound] at hv ⊢
    rcases hv with h | h
    · exact lt_of_lt_of_le (ihφ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ihψ h) (le_max_right _ _)
  | or φ ψ ihφ ihψ =>
    simp only [Formula.vars, List.mem_append, Formula.freshBound] at hv ⊢
    rcases hv with h | h
    · exact lt_of_lt_of_le (ihφ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ihψ h) (le_max_right _ _)

lemma Formula.mem_vars_subst {φ : Formula} {σ : ℕ → Formula} {x v : ℕ}
    (hx : x ∈ φ.vars) (hv : v ∈ (σ x).vars) : v ∈ (φ.subst σ).vars := by
  induction φ with
  | var n =>
    simp only [Formula.vars, List.mem_singleton] at hx
    subst hx
    simpa [Formula.subst] using hv
  | bot =>
    simp [Formula.vars] at hx
  | imp φ ψ ih₁ ih₂ =>
    simp only [Formula.vars, Formula.subst, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (ih₁ h)
    · exact Or.inr (ih₂ h)
  | neg φ ih =>
    simp only [Formula.vars, Formula.subst] at hx ⊢
    exact ih hx
  | and φ ψ ih₁ ih₂ =>
    simp only [Formula.vars, Formula.subst, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (ih₁ h)
    · exact Or.inr (ih₂ h)
  | or φ ψ ih₁ ih₂ =>
    simp only [Formula.vars, Formula.subst, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (ih₁ h)
    · exact Or.inr (ih₂ h)

lemma Formula.size_le_size_subst (φ : Formula) (σ : ℕ → Formula) :
    φ.size ≤ (φ.subst σ).size := by
  induction φ with
  | var n =>
    simp only [Formula.size, Formula.subst]
    exact Formula.size_pos (σ n)
  | bot =>
    simp only [Formula.size, Formula.subst, le_refl]
  | imp φ ψ ihφ ihψ =>
    simp only [Formula.size, Formula.subst]
    omega
  | neg φ ihφ =>
    simp only [Formula.size, Formula.subst]
    omega
  | and φ ψ ihφ ihψ =>
    simp only [Formula.size, Formula.subst]
    omega
  | or φ ψ ihφ ihψ =>
    simp only [Formula.size, Formula.subst]
    omega

lemma Formula.size_le_size_substOne_of_mem {φ : Formula} {x : ℕ} {E : Formula}
    (hx : x ∈ φ.vars) : E.size ≤ (φ.substOne x E).size := by
  induction φ with
  | var n =>
    simp only [Formula.vars, List.mem_singleton] at hx
    subst hx
    simp only [Formula.substOne, Formula.subst, Formula.singleSubst, ↓reduceIte, le_refl]
  | bot =>
    simp only [Formula.vars, List.not_mem_nil] at hx
  | imp a b iha ihb =>
    simp only [Formula.vars, List.mem_append] at hx
    simp only [Formula.substOne, Formula.subst, Formula.size] at iha ihb ⊢
    rcases hx with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | neg a iha =>
    simp only [Formula.vars] at hx
    simp only [Formula.substOne, Formula.subst, Formula.size] at iha ⊢
    have := iha hx
    omega
  | and a b iha ihb =>
    simp only [Formula.vars, List.mem_append] at hx
    simp only [Formula.substOne, Formula.subst, Formula.size] at iha ihb ⊢
    rcases hx with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | or a b iha ihb =>
    simp only [Formula.vars, List.mem_append] at hx
    simp only [Formula.substOne, Formula.subst, Formula.size] at iha ihb ⊢
    rcases hx with h | h
    · have := iha h; omega
    · have := ihb h; omega

lemma Formula.size_substOne_bot (φ : Formula) (x : ℕ) :
    (φ.substOne x .bot).size = φ.size := by
  induction φ with
  | var n =>
    simp only [Formula.substOne, Formula.subst, Formula.singleSubst]
    split <;> rfl
  | bot => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih₁ ih₂ ⊢
    omega
  | neg φ ih =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih ⊢
    omega
  | and φ ψ ih₁ ih₂ =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih₁ ih₂ ⊢
    omega
  | or φ ψ ih₁ ih₂ =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih₁ ih₂ ⊢
    omega

lemma Formula.size_substOne_top_le (φ : Formula) (x : ℕ) :
    (φ.substOne x Formula.top).size ≤ 2 * φ.size := by
  induction φ with
  | var y =>
    simp only [Formula.substOne, Formula.subst, Formula.singleSubst]
    split_ifs <;> simp [Formula.size, Formula.size_top]
  | bot =>
    simp [Formula.substOne, Formula.subst, Formula.size]
  | imp φ ψ ih1 ih2 =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih1 ih2 ⊢
    omega
  | neg φ ih =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih ⊢
    omega
  | and φ ψ ih1 ih2 =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih1 ih2 ⊢
    omega
  | or φ ψ ih1 ih2 =>
    simp only [Formula.substOne, Formula.subst, Formula.size] at ih1 ih2 ⊢
    omega

lemma isSubst01_id : IsSubst01 Formula.var :=
  fun _ => Or.inl rfl

lemma isSubst01_single_bot (x : ℕ) : IsSubst01 (Formula.singleSubst x .bot) := by
  intro y
  by_cases h : y = x
  · exact Or.inr (Or.inl (by simp [Formula.singleSubst, h]))
  · exact Or.inl (by simp [Formula.singleSubst, h])

lemma isSubst01_single_top (x : ℕ) : IsSubst01 (Formula.singleSubst x Formula.top) := by
  intro y
  by_cases h : y = x
  · exact Or.inr (Or.inr (by simp [Formula.singleSubst, h]))
  · exact Or.inl (by simp [Formula.singleSubst, h])

/-! ## Section 2: Frege, 0/1-Substitution Frege, and Substitution Frege Proof Systems -/

/-- Standard classical Hilbert/Frege axiom schemas for `{⊥, →, ¬, ∧, ∨}`. -/
inductive IsFregeAxiom : Formula → Prop where
  | impK (φ ψ : Formula) :
      IsFregeAxiom (φ.imp (ψ.imp φ))
  | impS (φ ψ χ : Formula) :
      IsFregeAxiom ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | efq (φ : Formula) :
      IsFregeAxiom (Formula.bot.imp φ)
  | negIntro (φ : Formula) :
      IsFregeAxiom ((φ.imp .bot).imp φ.neg)
  | negElim (φ : Formula) :
      IsFregeAxiom (φ.neg.imp (φ.imp .bot))
  | dne (φ : Formula) :
      IsFregeAxiom (φ.neg.neg.imp φ)
  | andIntro (φ ψ : Formula) :
      IsFregeAxiom (φ.imp (ψ.imp (φ.and ψ)))
  | andLeft (φ ψ : Formula) :
      IsFregeAxiom ((φ.and ψ).imp φ)
  | andRight (φ ψ : Formula) :
      IsFregeAxiom ((φ.and ψ).imp ψ)
  | orLeft (φ ψ : Formula) :
      IsFregeAxiom (φ.imp (φ.or ψ))
  | orRight (φ ψ : Formula) :
      IsFregeAxiom (ψ.imp (φ.or ψ))
  | orElim (φ ψ χ : Formula) :
      IsFregeAxiom ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))

/-- Parameter selecting the permitted substitution rule of a Frege-family proof system. -/
inductive SubstMode : Type where
  | none : SubstMode
  | const01 : SubstMode
  | general : SubstMode
  deriving DecidableEq, Repr

/-- Predicate specifying which substitutions are permitted under a given `SubstMode`. -/
def SubstAllowed : SubstMode → (ℕ → Formula) → Prop
  | .none, _ => False
  | .const01, σ => IsSubst01 σ
  | .general, _ => True

/-- Validity of deriving a formula `ψ` in one step from previously derived lines `prev`. -/
inductive ValidStep (mode : SubstMode) (prev : List Formula) : Formula → Prop where
  | ax {φ : Formula} : IsFregeAxiom φ → ValidStep mode prev φ
  | mp {φ ψ : Formula} : φ ∈ prev → (φ.imp ψ) ∈ prev → ValidStep mode prev ψ
  | subst {φ : Formula} {σ : ℕ → Formula} :
      φ ∈ prev → SubstAllowed mode σ → ValidStep mode prev (φ.subst σ)

/-- A sequence of formulas is a valid derivation if every line follows from earlier lines. -/
def IsValidDeriv (mode : SubstMode) (π : List Formula) : Prop :=
  ∀ (k : ℕ) (hk : k < π.length), ValidStep mode (π.take k) π[k]

/-- A list `ext` validly extends `base` if each line of `ext` follows from `base` and
preceding lines of `ext`. -/
def IsValidExtension (mode : SubstMode) (base ext : List Formula) : Prop :=
  ∀ (k : ℕ) (hk : k < ext.length), ValidStep mode (base ++ ext.take k) ext[k]

/-- Total symbol size of a sequence of proof lines. -/
def proofSize (π : List Formula) : ℕ :=
  (π.map Formula.size).sum

/-- A Frege (Hilbert) proof of a propositional formula `φ`. -/
structure FregeProof (φ : Formula) : Type where
  /-- The sequence of proof lines in the derivation. -/
  lines : List Formula
  valid : IsValidDeriv .none lines
  concludes : lines.getLast? = some φ

/-- A `0/1`-Substitution Frege proof of a propositional formula `φ`. -/
structure SF01Proof (φ : Formula) : Type where
  /-- The sequence of proof lines in the `0/1`-substitution derivation. -/
  lines : List Formula
  valid : IsValidDeriv .const01 lines
  concludes : lines.getLast? = some φ

/-- A Substitution Frege proof of a propositional formula `φ`. -/
structure SFProof (φ : Formula) : Type where
  /-- The sequence of proof lines in the general substitution derivation. -/
  lines : List Formula
  valid : IsValidDeriv .general lines
  concludes : lines.getLast? = some φ

/-- Number of lines in a Frege proof. -/
def FregeProof.numLines {φ : Formula} (π : FregeProof φ) : ℕ := π.lines.length

/-- Total symbol size of a Frege proof. -/
def FregeProof.size {φ : Formula} (π : FregeProof φ) : ℕ := proofSize π.lines

/-- Number of lines in a `0/1`-Substitution Frege proof. -/
def SF01Proof.numLines {φ : Formula} (π : SF01Proof φ) : ℕ := π.lines.length

/-- Total symbol size of a `0/1`-Substitution Frege proof. -/
def SF01Proof.size {φ : Formula} (π : SF01Proof φ) : ℕ := proofSize π.lines

/-- Number of lines in a Substitution Frege proof. -/
def SFProof.numLines {φ : Formula} (π : SFProof φ) : ℕ := π.lines.length

/-- Total symbol size of a Substitution Frege proof. -/
def SFProof.size {φ : Formula} (π : SFProof φ) : ℕ := proofSize π.lines

lemma isFregeAxiom_sound {φ : Formula} (h : IsFregeAxiom φ) : φ.IsTautology := by
  intro v
  cases h with
  | efq _ => simp only [Formula.eval]; rfl
  | negIntro φ | negElim φ | dne φ =>
    simp only [Formula.eval]; cases φ.eval v <;> rfl
  | impK φ ψ | andIntro φ ψ | andLeft φ ψ | andRight φ ψ | orLeft φ ψ | orRight φ ψ =>
    simp only [Formula.eval]; cases φ.eval v <;> cases ψ.eval v <;> rfl
  | impS φ ψ χ | orElim φ ψ χ =>
    simp only [Formula.eval]; cases φ.eval v <;> cases ψ.eval v <;> cases χ.eval v <;> rfl

lemma validStep_sound {mode : SubstMode} {prev : List Formula} {ψ : Formula}
    (hprev : ∀ φ ∈ prev, φ.IsTautology) (hstep : ValidStep mode prev ψ) :
    ψ.IsTautology := by
  cases hstep with
  | ax hax => exact isFregeAxiom_sound hax
  | mp hφ hφψ =>
    intro v
    have h1 := hprev _ hφ v
    have h2 := hprev _ hφψ v
    simp only [Formula.eval, h1, Bool.not_true, Bool.false_or] at h2
    exact h2
  | subst hφ _ =>
    intro v
    rw [Formula.eval_subst]
    exact hprev _ hφ _

lemma isValidDeriv_sound {mode : SubstMode} {π : List Formula}
    (h : IsValidDeriv mode π) : ∀ φ ∈ π, φ.IsTautology := by
  have hget : ∀ (k : ℕ) (hk : k < π.length), π[k].IsTautology := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      apply validStep_sound _ (h k hk)
      intro ψ hψ
      rw [List.mem_iff_getElem] at hψ
      rcases hψ with ⟨j, hj, rfl⟩
      have hj' : j < k ∧ j < π.length := by
        simpa [List.length_take] using hj
      rw [List.getElem_take]
      exact ih j hj'.1 hj'.2
  intro φ hφ
  rw [List.mem_iff_getElem] at hφ
  rcases hφ with ⟨k, hk, rfl⟩
  exact hget k hk

/-- Soundness of the Frege proof system: every Frege-provable formula is a tautology. -/
theorem fregeProof_sound {φ : Formula} (π : FregeProof φ) : φ.IsTautology :=
  isValidDeriv_sound π.valid φ (List.mem_of_getLast? π.concludes)

/-- Soundness of `0/1`-Substitution Frege: every `SF01`-provable formula is a tautology. -/
theorem sf01Proof_sound {φ : Formula} (π : SF01Proof φ) : φ.IsTautology :=
  isValidDeriv_sound π.valid φ (List.mem_of_getLast? π.concludes)

/-- Soundness of Substitution Frege: every `SF`-provable formula is a tautology. -/
theorem sfProof_sound {φ : Formula} (π : SFProof φ) : φ.IsTautology :=
  isValidDeriv_sound π.valid φ (List.mem_of_getLast? π.concludes)

lemma validStep_mono_mode {m₁ m₂ : SubstMode} {prev : List Formula} {ψ : Formula}
    (hm : ∀ σ, SubstAllowed m₁ σ → SubstAllowed m₂ σ)
    (h : ValidStep m₁ prev ψ) : ValidStep m₂ prev ψ := by
  cases h with
  | ax ha => exact .ax ha
  | mp h1 h2 => exact .mp h1 h2
  | subst h1 hs => exact .subst h1 (hm _ hs)

lemma isValidDeriv_mono_mode {m₁ m₂ : SubstMode} {π : List Formula}
    (hm : ∀ σ, SubstAllowed m₁ σ → SubstAllowed m₂ σ)
    (h : IsValidDeriv m₁ π) : IsValidDeriv m₂ π :=
  fun k hk => validStep_mono_mode hm (h k hk)

/-- Every Frege proof is a `0/1`-Substitution Frege proof with the same lines. -/
def FregeProof.toSF01 {φ : Formula} (π : FregeProof φ) : SF01Proof φ where
  lines := π.lines
  valid := isValidDeriv_mono_mode (m₁ := .none) (fun _ h => False.elim h) π.valid
  concludes := π.concludes

/-- Every `0/1`-Substitution Frege proof is a Substitution Frege proof with the same lines. -/
def SF01Proof.toSF {φ : Formula} (π : SF01Proof φ) : SFProof φ where
  lines := π.lines
  valid := isValidDeriv_mono_mode (m₁ := .const01) (fun _ _ => trivial) π.valid
  concludes := π.concludes

/-- Embedding `SF01Proof` into `SFProof` preserves the number of lines. -/
theorem sf01_to_sf_numLines {φ : Formula} (π : SF01Proof φ) :
    π.toSF.numLines = π.numLines := rfl

/-- Embedding `SF01Proof` into `SFProof` preserves total symbol size. -/
theorem sf01_to_sf_size {φ : Formula} (π : SF01Proof φ) :
    π.toSF.size = π.size := rfl

lemma validStep_mono_prev {mode : SubstMode} {prev₁ prev₂ : List Formula} {ψ : Formula}
    (hsub : ∀ φ ∈ prev₁, φ ∈ prev₂) (h : ValidStep mode prev₁ ψ) :
    ValidStep mode prev₂ ψ := by
  cases h with
  | ax ha => exact .ax ha
  | mp h1 h2 => exact .mp (hsub _ h1) (hsub _ h2)
  | subst h1 hs => exact .subst (hsub _ h1) hs

lemma isValidDeriv_nil (mode : SubstMode) : IsValidDeriv mode [] :=
  fun _ hk => (Nat.not_lt_zero _ hk).elim

lemma isValidExtension_nil (mode : SubstMode) (base : List Formula) :
    IsValidExtension mode base [] :=
  fun _ hk => (Nat.not_lt_zero _ hk).elim

lemma isValidDeriv_append_ext {mode : SubstMode} {base ext : List Formula}
    (hb : IsValidDeriv mode base) (he : IsValidExtension mode base ext) :
    IsValidDeriv mode (base ++ ext) := by
  intro k hk
  by_cases h : k < base.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt h), List.getElem_append_left h]
    exact hb k h
  · have hle : base.length ≤ k := Nat.le_of_not_lt h
    have hk' : k - base.length < ext.length := by
      simp only [List.length_append] at hk
      omega
    rw [List.take_append, List.take_of_length_le hle, List.getElem_append_right hle]
    exact he (k - base.length) hk'

lemma isValidExtension_of_isValidDeriv {mode : SubstMode} {base ext : List Formula}
    (he : IsValidDeriv mode ext) : IsValidExtension mode base ext
        := fun k hk => validStep_mono_prev (fun _ h => List.mem_append_right base h) (he k hk)

lemma isValidExtension_append {mode : SubstMode} {base ext₁ ext₂ : List Formula}
    (h1 : IsValidExtension mode base ext₁)
    (h2 : IsValidExtension mode (base ++ ext₁) ext₂) :
    IsValidExtension mode base (ext₁ ++ ext₂) := by
  intro k hk
  by_cases hlt : k < ext₁.length
  · have htake : (ext₁ ++ ext₂).take k = ext₁.take k :=
      List.take_append_of_le_length (Nat.le_of_lt hlt)
    have hget : (ext₁ ++ ext₂)[k] = ext₁[k] :=
      List.getElem_append_left hlt
    rw [htake, hget]
    exact h1 k hlt
  · have hle : ext₁.length ≤ k := Nat.le_of_not_lt hlt
    have hk2 : k - ext₁.length < ext₂.length := by
      rw [List.length_append] at hk
      omega
    have htake : base ++ (ext₁ ++ ext₂).take k = (base ++ ext₁) ++ ext₂.take (k - ext₁.length) := by
      rw [List.take_append, List.take_of_length_le hle, List.append_assoc]
    have hget : (ext₁ ++ ext₂)[k] = ext₂[k - ext₁.length] :=
      List.getElem_append_right hle
    rw [htake, hget]
    exact h2 (k - ext₁.length) hk2

lemma isValidExtension_singleton {mode : SubstMode} {base : List Formula} {ψ : Formula}
    (h : ValidStep mode base ψ) : IsValidExtension mode base [ψ] := by
  intro k hk
  simp only [List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
  exact h

lemma proofSize_nil : proofSize [] = 0 := rfl

lemma proofSize_singleton (φ : Formula) : proofSize [φ] = φ.size := by
  simp [proofSize]

lemma proofSize_append (π₁ π₂ : List Formula) :
    proofSize (π₁ ++ π₂) = proofSize π₁ + proofSize π₂ := by
  simp [proofSize]

lemma proofSize_le_length_mul_max {π : List Formula} {M : ℕ}
    (h : ∀ φ ∈ π, φ.size ≤ M) : proofSize π ≤ π.length * M := by
  induction π with
  | nil => simp [proofSize]
  | cons φ π ih =>
    simp only [proofSize, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hφ : φ.size ≤ M := h φ List.mem_cons_self
    have hπ : proofSize π ≤ π.length * M := ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))
    simp only [proofSize] at hπ
    omega

/-! ## Section 3: Tree-Structured Hilbert Derivations and the Deduction Theorem -/

/-- Tree-structured Hilbert derivation of `φ` from a context `Γ` of assumptions. -/
inductive HilbertDeriv (Γ : List Formula) : Formula → Type where
  | hyp {φ : Formula} : φ ∈ Γ → HilbertDeriv Γ φ
  | ax {φ : Formula} : IsFregeAxiom φ → HilbertDeriv Γ φ
  | mp {φ ψ : Formula} :
      HilbertDeriv Γ (φ.imp ψ) → HilbertDeriv Γ φ → HilbertDeriv Γ ψ

/-- Cast the conclusion of a `HilbertDeriv` along an equality of formulas. -/
def HilbertDeriv.castFormula {Γ : List Formula} {φ ψ : Formula} (h : φ = ψ)
    (d : HilbertDeriv Γ φ) : HilbertDeriv Γ ψ :=
  h ▸ d

/-- Number of proof nodes (equivalently, flattened proof lines) in a `HilbertDeriv`. -/
def HilbertDeriv.nodeCount {Γ : List Formula} {φ : Formula} : HilbertDeriv Γ φ → ℕ
  | .hyp _ => 1
  | .ax _ => 1
  | .mp d1 d2 => d1.nodeCount + d2.nodeCount + 1

/-- Maximum size of any formula occurring in a `HilbertDeriv`. -/
def HilbertDeriv.maxFormulaSize {Γ : List Formula} {φ : Formula} : HilbertDeriv Γ φ → ℕ
  | .hyp (φ := φ) _ => φ.size
  | .ax (φ := φ) _ => φ.size
  | .mp (ψ := ψ) d1 d2 => max d1.maxFormulaSize (max d2.maxFormulaSize ψ.size)

@[simp]
lemma HilbertDeriv.castFormula_nodeCount {Γ : List Formula} {φ ψ : Formula} (h : φ = ψ)
    (d : HilbertDeriv Γ φ) : (d.castFormula h).nodeCount = d.nodeCount := by
  subst h; rfl

@[simp]
lemma HilbertDeriv.castFormula_maxFormulaSize {Γ : List Formula} {φ ψ : Formula} (h : φ = ψ)
    (d : HilbertDeriv Γ φ) : (d.castFormula h).maxFormulaSize = d.maxFormulaSize := by
  subst h; rfl

lemma HilbertDeriv.conclusion_size_le_maxFormulaSize {Γ : List Formula} {φ : Formula}
    (d : HilbertDeriv Γ φ) : φ.size ≤ d.maxFormulaSize := by
  cases d <;> simp [HilbertDeriv.maxFormulaSize]

/-- Standard 5-node Hilbert derivation of `φ → φ`. -/
def HilbertDeriv.idDeriv {Γ : List Formula} (φ : Formula) : HilbertDeriv Γ (φ.imp φ) :=
  .mp (.mp (.ax (.impS φ (φ.imp φ) φ)) (.ax (.impK φ (φ.imp φ)))) (.ax (.impK φ φ))

lemma HilbertDeriv.idDeriv_nodeCount {Γ : List Formula} (φ : Formula) :
    (HilbertDeriv.idDeriv (Γ := Γ) φ).nodeCount = 5 := rfl

lemma HilbertDeriv.idDeriv_maxFormulaSize {Γ : List Formula} (φ : Formula) :
    (HilbertDeriv.idDeriv (Γ := Γ) φ).maxFormulaSize ≤ 9 * φ.size + 8 := by
  simp only [HilbertDeriv.idDeriv, HilbertDeriv.maxFormulaSize, Formula.size]
  omega

/-- The Hilbert Deduction Theorem: discharging the head hypothesis `φ` from `φ :: Γ`. -/
def HilbertDeriv.deduct {Γ : List Formula} {φ ψ : Formula} :
    HilbertDeriv (φ :: Γ) ψ → HilbertDeriv Γ (φ.imp ψ)
  | .hyp (φ := ψ) h =>
      if hEq : ψ = φ then
        (HilbertDeriv.idDeriv φ).castFormula (by rw [hEq])
      else
        .mp (.ax (.impK ψ φ)) (.hyp ((List.mem_cons.mp h).resolve_left hEq))
  | .ax (φ := ψ) ha =>
      .mp (.ax (.impK ψ φ)) (.ax ha)
  | .mp (φ := α) (ψ := ψ) d1 d2 =>
      .mp (.mp (.ax (.impS φ α ψ)) d1.deduct) d2.deduct

lemma HilbertDeriv.deduct_nodeCount_le {Γ : List Formula} {φ ψ : Formula}
    (d : HilbertDeriv (φ :: Γ) ψ) : d.deduct.nodeCount ≤ 5 * d.nodeCount := by
  induction d with
  | hyp h =>
    simp only [HilbertDeriv.deduct, HilbertDeriv.nodeCount]
    split_ifs
    · simp [HilbertDeriv.idDeriv_nodeCount]
    · simp [HilbertDeriv.nodeCount]
  | ax ha =>
    simp [HilbertDeriv.deduct, HilbertDeriv.nodeCount]
  | mp d1 d2 ih1 ih2 =>
    simp only [HilbertDeriv.deduct, HilbertDeriv.nodeCount]
    omega

lemma HilbertDeriv.deduct_maxFormulaSize_le {Γ : List Formula} {φ ψ : Formula}
    (d : HilbertDeriv (φ :: Γ) ψ) :
    d.deduct.maxFormulaSize ≤ 9 * φ.size + 2 * d.maxFormulaSize + 8 := by
  induction d with
  | @hyp ψ h =>
    simp only [HilbertDeriv.deduct]
    split_ifs with hEq
    · rw [HilbertDeriv.castFormula_maxFormulaSize]
      have h1 := HilbertDeriv.idDeriv_maxFormulaSize (Γ := Γ) φ
      omega
    · simp only [HilbertDeriv.maxFormulaSize, Formula.size]
      omega
  | @ax ψ ha =>
    simp only [HilbertDeriv.deduct, HilbertDeriv.maxFormulaSize, Formula.size]
    omega
  | @mp α ψ d1 d2 ih1 ih2 =>
    simp only [HilbertDeriv.deduct, HilbertDeriv.maxFormulaSize, Formula.size]
    have h1 := d1.conclusion_size_le_maxFormulaSize
    have h2 := d2.conclusion_size_le_maxFormulaSize
    simp only [Formula.size] at h1
    omega

/-- Flattening a closed `HilbertDeriv [] φ` into a linear sequence of Frege proof lines. -/
def HilbertDeriv.toLines {φ : Formula} : HilbertDeriv [] φ → List Formula
  | .hyp h => False.elim (List.not_mem_nil h)
  | .ax (φ := φ) _ => [φ]
  | .mp (ψ := ψ) d1 d2 => d1.toLines ++ d2.toLines ++ [ψ]

lemma HilbertDeriv.toLines_length {φ : Formula} (d : HilbertDeriv [] φ) :
    d.toLines.length = d.nodeCount := by
  induction d with
  | hyp h => exact False.elim (List.not_mem_nil h)
  | ax _ => rfl
  | mp _ _ ih1 ih2 =>
    simp [HilbertDeriv.toLines, HilbertDeriv.nodeCount, ih1, ih2]
    omega

lemma HilbertDeriv.toLines_size_le {φ : Formula} (d : HilbertDeriv [] φ) :
    ∀ ψ ∈ d.toLines, ψ.size ≤ d.maxFormulaSize := by
  induction d with
  | hyp h => exact False.elim (List.not_mem_nil h)
  | ax _ => simp [HilbertDeriv.toLines, HilbertDeriv.maxFormulaSize]
  | mp d1 d2 ih1 ih2 =>
    intro χ hχ
    simp only [HilbertDeriv.toLines, HilbertDeriv.maxFormulaSize,
      List.mem_append, List.mem_singleton] at hχ ⊢
    rcases hχ with (h1 | h2) | rfl
    · exact le_trans (ih1 χ h1) (le_max_left _ _)
    · exact le_trans (ih2 χ h2) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma HilbertDeriv.toLines_getLast? {φ : Formula} (d : HilbertDeriv [] φ) :
    d.toLines.getLast? = some φ := by
  cases d with
  | hyp h => exact False.elim (List.not_mem_nil h)
  | ax _ => rfl
  | mp d1 d2 => simp [HilbertDeriv.toLines]

lemma HilbertDeriv.mem_toLines_conclusion {φ : Formula} (d : HilbertDeriv [] φ) :
    φ ∈ d.toLines :=
  List.mem_of_getLast? d.toLines_getLast?

lemma HilbertDeriv.toLines_isValidDeriv {φ : Formula} (d : HilbertDeriv [] φ) :
    IsValidDeriv .none d.toLines := by
  induction d with
  | hyp h => exact False.elim (List.not_mem_nil h)
  | ax ha =>
    exact isValidDeriv_append_ext (isValidDeriv_nil .none)
      (isValidExtension_singleton (.ax ha))
  | mp d1 d2 ih1 ih2 =>
    simp only [HilbertDeriv.toLines]
    have h12 : IsValidDeriv .none (d1.toLines ++ d2.toLines) :=
      isValidDeriv_append_ext ih1 (isValidExtension_of_isValidDeriv ih2)
    refine isValidDeriv_append_ext h12 (isValidExtension_singleton ?_)
    exact .mp (List.mem_append_right _ d2.mem_toLines_conclusion)
      (List.mem_append_left _ d1.mem_toLines_conclusion)

/-! ## Section 4: Congruence and Case-Split Frege Derivations -/

/-- Closed Hilbert derivation of `A ↔ A`. -/
def iffReflDeriv (A : Formula) : HilbertDeriv [] (A.iff A) :=
  .mp (.mp (.ax (.andIntro (A.imp A) (A.imp A))) (.idDeriv A)) (.idDeriv A)

/-- Closed Hilbert derivation of `(A₁ ↔ A₂) → (¬A₁ ↔ ¬A₂)`. -/
def congNegDeriv (A₁ A₂ : Formula) :
    HilbertDeriv [] ((A₁.iff A₂).imp (A₁.neg.iff A₂.neg)) :=
  let fwd : HilbertDeriv [A₁.iff A₂] (A₁.neg.imp A₂.neg) :=
    let hA : HilbertDeriv [A₂, A₁.neg, A₁.iff A₂] (A₁.iff A₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let hN : HilbertDeriv [A₂, A₁.neg, A₁.iff A₂] A₁.neg :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    let h2 : HilbertDeriv [A₂, A₁.neg, A₁.iff A₂] A₂ :=
      .hyp (List.mem_cons_self ..)
    let a1 : HilbertDeriv [A₂, A₁.neg, A₁.iff A₂] A₁ :=
      .mp (.mp (.ax (.andRight (A₁.imp A₂) (A₂.imp A₁))) hA) h2
    let hbot : HilbertDeriv [A₂, A₁.neg, A₁.iff A₂] .bot :=
      .mp (.mp (.ax (.negElim A₁)) hN) a1
    (HilbertDeriv.mp (.ax (.negIntro A₂)) hbot.deduct).deduct
  let bwd : HilbertDeriv [A₁.iff A₂] (A₂.neg.imp A₁.neg) :=
    let hA : HilbertDeriv [A₁, A₂.neg, A₁.iff A₂] (A₁.iff A₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let hN : HilbertDeriv [A₁, A₂.neg, A₁.iff A₂] A₂.neg :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    let h1 : HilbertDeriv [A₁, A₂.neg, A₁.iff A₂] A₁ :=
      .hyp (List.mem_cons_self ..)
    let a2 : HilbertDeriv [A₁, A₂.neg, A₁.iff A₂] A₂ :=
      .mp (.mp (.ax (.andLeft (A₁.imp A₂) (A₂.imp A₁))) hA) h1
    let hbot : HilbertDeriv [A₁, A₂.neg, A₁.iff A₂] .bot :=
      .mp (.mp (.ax (.negElim A₂)) hN) a2
    (HilbertDeriv.mp (.ax (.negIntro A₁)) hbot.deduct).deduct
  (HilbertDeriv.mp
    (HilbertDeriv.mp (.ax (.andIntro (A₁.neg.imp A₂.neg) (A₂.neg.imp A₁.neg))) fwd) bwd).deduct

/-- Closed Hilbert derivation of `(A₁ ↔ A₂) → (B₁ ↔ B₂) → ((A₁ → B₁) ↔ (A₂ → B₂))`. -/
def congImpDeriv (A₁ A₂ B₁ B₂ : Formula) :
    HilbertDeriv [] ((A₁.iff A₂).imp ((B₁.iff B₂).imp ((A₁.imp B₁).iff (A₂.imp B₂)))) :=
  let fwd : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] ((A₁.imp B₁).imp (A₂.imp B₂)) :=
    let Γ := [A₂, A₁.imp B₁, B₁.iff B₂, A₁.iff A₂]
    let hA : HilbertDeriv Γ (A₁.iff A₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    let hB : HilbertDeriv Γ (B₁.iff B₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let hF : HilbertDeriv Γ (A₁.imp B₁) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    let h2 : HilbertDeriv Γ A₂ := .hyp (List.mem_cons_self ..)
    let a1 : HilbertDeriv Γ A₁ :=
      .mp (.mp (.ax (.andRight (A₁.imp A₂) (A₂.imp A₁))) hA) h2
    let b1 : HilbertDeriv Γ B₁ := .mp hF a1
    let b2 : HilbertDeriv Γ B₂ :=
      .mp (.mp (.ax (.andLeft (B₁.imp B₂) (B₂.imp B₁))) hB) b1
    b2.deduct.deduct
  let bwd : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] ((A₂.imp B₂).imp (A₁.imp B₁)) :=
    let Γ := [A₁, A₂.imp B₂, B₁.iff B₂, A₁.iff A₂]
    let hA : HilbertDeriv Γ (A₁.iff A₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    let hB : HilbertDeriv Γ (B₁.iff B₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let hF : HilbertDeriv Γ (A₂.imp B₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    let h1 : HilbertDeriv Γ A₁ := .hyp (List.mem_cons_self ..)
    let a2 : HilbertDeriv Γ A₂ :=
      .mp (.mp (.ax (.andLeft (A₁.imp A₂) (A₂.imp A₁))) hA) h1
    let b2 : HilbertDeriv Γ B₂ := .mp hF a2
    let b1 : HilbertDeriv Γ B₁ :=
      .mp (.mp (.ax (.andRight (B₁.imp B₂) (B₂.imp B₁))) hB) b2
    b1.deduct.deduct
  (HilbertDeriv.mp (HilbertDeriv.mp (.ax (.andIntro _ _)) fwd) bwd).deduct.deduct

/-- Closed Hilbert derivation of `(A₁ ↔ A₂) → (B₁ ↔ B₂) → ((A₁ ∧ B₁) ↔ (A₂ ∧ B₂))`. -/
def congAndDeriv (A₁ A₂ B₁ B₂ : Formula) :
    HilbertDeriv [] ((A₁.iff A₂).imp ((B₁.iff B₂).imp ((A₁.and B₁).iff (A₂.and B₂)))) :=
  let fwd : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] ((A₁.and B₁).imp (A₂.and B₂)) :=
    let Γ := [A₁.and B₁, B₁.iff B₂, A₁.iff A₂]
    let hA : HilbertDeriv Γ (A₁.iff A₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let hB : HilbertDeriv Γ (B₁.iff B₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    let hAB : HilbertDeriv Γ (A₁.and B₁) := .hyp (List.mem_cons_self ..)
    let a2 : HilbertDeriv Γ A₂ :=
      .mp (.mp (.ax (.andLeft (A₁.imp A₂) (A₂.imp A₁))) hA)
        (.mp (.ax (.andLeft A₁ B₁)) hAB)
    let b2 : HilbertDeriv Γ B₂ :=
      .mp (.mp (.ax (.andLeft (B₁.imp B₂) (B₂.imp B₁))) hB)
        (.mp (.ax (.andRight A₁ B₁)) hAB)
    (HilbertDeriv.mp (HilbertDeriv.mp (.ax (.andIntro A₂ B₂)) a2) b2).deduct
  let bwd : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] ((A₂.and B₂).imp (A₁.and B₁)) :=
    let Γ := [A₂.and B₂, B₁.iff B₂, A₁.iff A₂]
    let hA : HilbertDeriv Γ (A₁.iff A₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    let hB : HilbertDeriv Γ (B₁.iff B₂) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    let hAB : HilbertDeriv Γ (A₂.and B₂) := .hyp (List.mem_cons_self ..)
    let a1 : HilbertDeriv Γ A₁ :=
      .mp (.mp (.ax (.andRight (A₁.imp A₂) (A₂.imp A₁))) hA)
        (.mp (.ax (.andLeft A₂ B₂)) hAB)
    let b1 : HilbertDeriv Γ B₁ :=
      .mp (.mp (.ax (.andRight (B₁.imp B₂) (B₂.imp B₁))) hB)
        (.mp (.ax (.andRight A₂ B₂)) hAB)
    (HilbertDeriv.mp (HilbertDeriv.mp (.ax (.andIntro A₁ B₁)) a1) b1).deduct
  (HilbertDeriv.mp (HilbertDeriv.mp (.ax (.andIntro _ _)) fwd) bwd).deduct.deduct

/-- Closed Hilbert derivation of `(A₁ ↔ A₂) → (B₁ ↔ B₂) → ((A₁ ∨ B₁) ↔ (A₂ ∨ B₂))`. -/
def congOrDeriv (A₁ A₂ B₁ B₂ : Formula) :
    HilbertDeriv [] ((A₁.iff A₂).imp ((B₁.iff B₂).imp ((A₁.or B₁).iff (A₂.or B₂)))) :=
  let fwd : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] ((A₁.or B₁).imp (A₂.or B₂)) :=
    let fA : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] (A₁.imp (A₂.or B₂)) :=
      let hA : HilbertDeriv [A₁, B₁.iff B₂, A₁.iff A₂] (A₁.iff A₂) :=
        .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      let a2 : HilbertDeriv [A₁, B₁.iff B₂, A₁.iff A₂] A₂ :=
        .mp (.mp (.ax (.andLeft (A₁.imp A₂) (A₂.imp A₁))) hA) (.hyp (List.mem_cons_self ..))
      (HilbertDeriv.mp (.ax (.orLeft A₂ B₂)) a2).deduct
    let fB : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] (B₁.imp (A₂.or B₂)) :=
      let hB : HilbertDeriv [B₁, B₁.iff B₂, A₁.iff A₂] (B₁.iff B₂) :=
        .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      let b2 : HilbertDeriv [B₁, B₁.iff B₂, A₁.iff A₂] B₂ :=
        .mp (.mp (.ax (.andLeft (B₁.imp B₂) (B₂.imp B₁))) hB) (.hyp (List.mem_cons_self ..))
      (HilbertDeriv.mp (.ax (.orRight A₂ B₂)) b2).deduct
    .mp (.mp (.ax (.orElim A₁ B₁ (A₂.or B₂))) fA) fB
  let bwd : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] ((A₂.or B₂).imp (A₁.or B₁)) :=
    let fA : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] (A₂.imp (A₁.or B₁)) :=
      let hA : HilbertDeriv [A₂, B₁.iff B₂, A₁.iff A₂] (A₁.iff A₂) :=
        .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      let a1 : HilbertDeriv [A₂, B₁.iff B₂, A₁.iff A₂] A₁ :=
        .mp (.mp (.ax (.andRight (A₁.imp A₂) (A₂.imp A₁))) hA) (.hyp (List.mem_cons_self ..))
      (HilbertDeriv.mp (.ax (.orLeft A₁ B₁)) a1).deduct
    let fB : HilbertDeriv [B₁.iff B₂, A₁.iff A₂] (B₂.imp (A₁.or B₁)) :=
      let hB : HilbertDeriv [B₂, B₁.iff B₂, A₁.iff A₂] (B₁.iff B₂) :=
        .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      let b1 : HilbertDeriv [B₂, B₁.iff B₂, A₁.iff A₂] B₁ :=
        .mp (.mp (.ax (.andRight (B₁.imp B₂) (B₂.imp B₁))) hB) (.hyp (List.mem_cons_self ..))
      (HilbertDeriv.mp (.ax (.orRight A₁ B₁)) b1).deduct
    .mp (.mp (.ax (.orElim A₂ B₂ (A₁.or B₁))) fA) fB
  (HilbertDeriv.mp (HilbertDeriv.mp (.ax (.andIntro _ _)) fwd) bwd).deduct.deduct

/-- Closed Hilbert derivation witnessing classical case analysis over `D ∈ {⊥, ⊤}`:
`X₀ → X₁ → ((⊥ ↔ D) → (X₀ ↔ Y)) → ((⊤ ↔ D) → (X₁ ↔ Y)) → Y`. -/
def caseSplitDeriv (D X₀ X₁ Y : Formula) :
    HilbertDeriv []
      (X₀.imp (X₁.imp (((Formula.bot.iff D).imp (X₀.iff Y)).imp
        (((Formula.top.iff D).imp (X₁.iff Y)).imp Y)))) :=
  let cBot := (Formula.bot.iff D).imp (X₀.iff Y)
  let cTop := (Formula.top.iff D).imp (X₁.iff Y)
  let Γ₀ := [cTop, cBot, X₁, X₀]
  let Γ₁ := Y.neg :: Γ₀
  let Γ₂ := D :: Γ₁
  -- Derive `⊥` under `Γ₂ = [D, ¬Y, cTop, cBot, X₁, X₀]`
  let hD : HilbertDeriv Γ₂ D := .hyp (List.mem_cons_self ..)
  let hNY₂ : HilbertDeriv Γ₂ Y.neg := .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let hCTop : HilbertDeriv Γ₂ cTop :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  let hX1 : HilbertDeriv Γ₂ X₁ :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  let dTop : HilbertDeriv Γ₂ Formula.top :=
    .mp (.ax (.negIntro .bot)) (.idDeriv .bot)
  let dTopImpD : HilbertDeriv Γ₂ (Formula.top.imp D) :=
    .mp (.ax (.impK D Formula.top)) hD
  let dDImpTop : HilbertDeriv Γ₂ (D.imp Formula.top) :=
    .mp (.ax (.impK Formula.top D)) dTop
  let dTopIffD : HilbertDeriv Γ₂ (Formula.top.iff D) :=
    .mp (.mp (.ax (.andIntro (Formula.top.imp D) (D.imp Formula.top))) dTopImpD) dDImpTop
  let dY₂ : HilbertDeriv Γ₂ Y :=
    .mp (.mp (.ax (.andLeft (X₁.imp Y) (Y.imp X₁))) (.mp hCTop dTopIffD)) hX1
  let dBot₂ : HilbertDeriv Γ₂ .bot :=
    .mp (.mp (.ax (.negElim Y)) hNY₂) dY₂
  -- Now derive `⊥` under `Γ₁ = [¬Y, cTop, cBot, X₁, X₀]`
  let dDImpBot : HilbertDeriv Γ₁ (D.imp .bot) := dBot₂.deduct
  let dBotIffD : HilbertDeriv Γ₁ (Formula.bot.iff D) :=
    .mp (.mp (.ax (.andIntro (Formula.bot.imp D) (D.imp .bot))) (.ax (.efq D))) dDImpBot
  let hNY₁ : HilbertDeriv Γ₁ Y.neg := .hyp (List.mem_cons_self ..)
  let hCBot : HilbertDeriv Γ₁ cBot :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  let hX0 : HilbertDeriv Γ₁ X₀ :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  let dY₁ : HilbertDeriv Γ₁ Y :=
    .mp (.mp (.ax (.andLeft (X₀.imp Y) (Y.imp X₀))) (.mp hCBot dBotIffD)) hX0
  let dBot₁ : HilbertDeriv Γ₁ .bot :=
    .mp (.mp (.ax (.negElim Y)) hNY₁) dY₁
  -- Conclude `Y` under `Γ₀` via double negation elimination, then discharge `Γ₀`
  let dY₀ : HilbertDeriv Γ₀ Y :=
    .mp (.ax (.dne Y)) (.mp (.ax (.negIntro Y.neg)) dBot₁.deduct)
  dY₀.deduct.deduct.deduct.deduct

/-- Lift a unary implication `A → B` across an antecedent `P`. -/
def liftUnary {P A B : Formula}
    (dCong : HilbertDeriv [] (A.imp B)) (dA : HilbertDeriv [] (P.imp A)) :
    HilbertDeriv [] (P.imp B) :=
  .mp (.mp (.ax (.impS P A B)) (.mp (.ax (.impK (A.imp B) P)) dCong)) dA

/-- Lift a binary implication `A → B → R` across an antecedent `P`. -/
def liftBinary {P A B R : Formula}
    (dCong : HilbertDeriv [] (A.imp (B.imp R)))
    (dA : HilbertDeriv [] (P.imp A)) (dB : HilbertDeriv [] (P.imp B)) :
    HilbertDeriv [] (P.imp R) :=
  .mp (.mp (.ax (.impS P B R)) (liftUnary dCong dA)) dB

/-- Structural Frege derivation of substitution congruence:
`(E₁ ↔ E₂) → (C[x ↦ E₁] ↔ C[x ↦ E₂])`. -/
def substCongDeriv (C : Formula) (x : ℕ) (E₁ E₂ : Formula) :
    HilbertDeriv [] ((E₁.iff E₂).imp ((C.substOne x E₁).iff (C.substOne x E₂))) :=
  match C with
  | .var y =>
      if h : y = x then
        (HilbertDeriv.idDeriv (E₁.iff E₂)).castFormula (by simp [Formula.substOne, Formula.subst,
          Formula.singleSubst, h])
      else
        (HilbertDeriv.mp (.ax (.impK ((Formula.var y).iff (Formula.var y)) (E₁.iff E₂)))
          (iffReflDeriv (.var y))).castFormula
            (by simp [Formula.substOne, Formula.subst, Formula.singleSubst, h])
  | .bot =>
      .mp (.ax (.impK (Formula.bot.iff .bot) (E₁.iff E₂))) (iffReflDeriv .bot)
  | .neg C₁ =>
      liftUnary (congNegDeriv (C₁.substOne x E₁) (C₁.substOne x E₂))
        (substCongDeriv C₁ x E₁ E₂)
  | .imp C₁ C₂ =>
      liftBinary
        (congImpDeriv (C₁.substOne x E₁) (C₁.substOne x E₂)
          (C₂.substOne x E₁) (C₂.substOne x E₂))
        (substCongDeriv C₁ x E₁ E₂)
        (substCongDeriv C₂ x E₁ E₂)
  | .and C₁ C₂ =>
      liftBinary
        (congAndDeriv (C₁.substOne x E₁) (C₁.substOne x E₂)
          (C₂.substOne x E₁) (C₂.substOne x E₂))
        (substCongDeriv C₁ x E₁ E₂)
        (substCongDeriv C₂ x E₁ E₂)
  | .or C₁ C₂ =>
      liftBinary
        (congOrDeriv (C₁.substOne x E₁) (C₁.substOne x E₂)
          (C₂.substOne x E₁) (C₂.substOne x E₂))
        (substCongDeriv C₁ x E₁ E₂)
        (substCongDeriv C₂ x E₁ E₂)

private lemma deduct_mp_ax_deduct_nodeCount {Γ : List Formula} {φ ψ χ α : Formula}
    (hax : IsFregeAxiom ((ψ.imp χ).imp α)) (d : HilbertDeriv (ψ :: φ :: Γ) χ) :
    ((HilbertDeriv.ax hax).mp d.deduct).deduct.nodeCount ≤ 25 * d.nodeCount + 10 := by
  have h1 := HilbertDeriv.deduct_nodeCount_le ((HilbertDeriv.ax hax).mp d.deduct)
  have h2 := HilbertDeriv.deduct_nodeCount_le d
  simp only [HilbertDeriv.nodeCount] at h1
  omega

private lemma deduct_mp_ax_deduct_maxFormulaSize {Γ : List Formula} {φ ψ χ α : Formula}
    (hax : IsFregeAxiom ((ψ.imp χ).imp α)) (d : HilbertDeriv (ψ :: φ :: Γ) χ) :
    ((HilbertDeriv.ax hax).mp d.deduct).deduct.maxFormulaSize ≤
      9 * φ.size + 2 * max ((ψ.imp χ).imp α).size (max (9 * ψ.size + 2 * d.maxFormulaSize
          + 8) α.size) + 8 := by
  have h1 := HilbertDeriv.deduct_maxFormulaSize_le ((HilbertDeriv.ax hax).mp d.deduct)
  have h2 := HilbertDeriv.deduct_maxFormulaSize_le d
  simp only [HilbertDeriv.maxFormulaSize] at h1
  omega

lemma congNegDeriv_bounds (A₁ A₂ : Formula) :
    (congNegDeriv A₁ A₂).nodeCount ≤ 2500 ∧
      (congNegDeriv A₁ A₂).maxFormulaSize ≤ 300 * (A₁.size + A₂.size) := by
  have h1 := A₁.size_pos
  have h2 := A₂.size_pos
  unfold congNegDeriv
  dsimp only
  constructor
  · refine le_trans (HilbertDeriv.deduct_nodeCount_le _) ?_
    simp only [HilbertDeriv.nodeCount]
    refine le_trans (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_left (deduct_mp_ax_deduct_nodeCount _ _) _) _)
      (deduct_mp_ax_deduct_nodeCount _ _)) _)) ?_
    simp only [HilbertDeriv.nodeCount]
    omega
  · refine le_trans (HilbertDeriv.deduct_maxFormulaSize_le _) ?_
    simp only [HilbertDeriv.maxFormulaSize]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (max_le_max
        (max_le_max_left _ (max_le_max_right _ (deduct_mp_ax_deduct_maxFormulaSize _ _)))
        (max_le_max_right _ (deduct_mp_ax_deduct_maxFormulaSize _ _)))) _) _) ?_
    simp only [HilbertDeriv.maxFormulaSize, Formula.iff, Formula.size]
    omega

lemma congImpDeriv_bounds (A₁ A₂ B₁ B₂ : Formula) :
    (congImpDeriv A₁ A₂ B₁ B₂).nodeCount ≤ 14000 ∧
      (congImpDeriv A₁ A₂ B₁ B₂).maxFormulaSize ≤
        1000 * (A₁.size + A₂.size + B₁.size + B₂.size) := by
  have hA1 := A₁.size_pos
  have hA2 := A₂.size_pos
  have hB1 := B₁.size_pos
  have hB2 := B₂.size_pos
  have hnc_ded : ∀ {Γ φ ψ} {d : HilbertDeriv (φ :: Γ) ψ} {N : ℕ},
      d.nodeCount ≤ N → d.deduct.nodeCount ≤ 5 * N :=
    fun {_ _ _ d _} h => le_trans d.deduct_nodeCount_le (by omega)
  have hnc_mp : ∀ {Γ φ ψ} {d1 : HilbertDeriv Γ (φ.imp ψ)} {d2 : HilbertDeriv Γ φ} {N1 N2 : ℕ},
      d1.nodeCount ≤ N1 → d2.nodeCount ≤ N2 → (d1.mp d2).nodeCount ≤ N1 + N2 + 1 :=
    fun {_ _ _ _ _ _ _} h1 h2 => by change _ + _ + 1 ≤ _; omega
  have hm_ded : ∀ {Γ φ ψ} {d : HilbertDeriv (φ :: Γ) ψ} {M : ℕ},
      d.maxFormulaSize ≤ M → d.deduct.maxFormulaSize ≤ 9 * φ.size + 2 * M + 8 :=
    fun {_ _ _ d _} h => le_trans d.deduct_maxFormulaSize_le (by omega)
  have hm_mp : ∀ {Γ φ ψ} {d1 : HilbertDeriv Γ (φ.imp ψ)} {d2 : HilbertDeriv Γ φ} {M : ℕ},
      d1.maxFormulaSize ≤ M → d2.maxFormulaSize ≤ M → ψ.size ≤ M →
      (d1.mp d2).maxFormulaSize ≤ M :=
    fun {_ _ _ _ _ _} h1 h2 h3 => max_le h1 (max_le h2 h3)
  let S := A₁.size + A₂.size + B₁.size + B₂.size
  constructor
  · unfold congImpDeriv
    refine le_trans (hnc_ded (hnc_ded (hnc_mp (hnc_mp (le_refl _)
      (hnc_ded (hnc_ded (le_refl _))))
      (hnc_ded (hnc_ded (le_refl _)))))) ?_
    norm_num [HilbertDeriv.nodeCount]
  · unfold congImpDeriv
    refine le_trans (hm_ded (hm_ded (hm_mp (M := 150 * S)
      (hm_mp (M := 150 * S) ?_ ?_ ?_) ?_ ?_))) ?_
    · change Formula.size _ ≤ 150 * S
      simp only [Formula.size, S]; omega
    · refine le_trans (hm_ded (hm_ded (M := 15 * S) ?_)) ?_
      · repeat' apply hm_mp
        all_goals
          try (change Formula.size _ ≤ 15 * S)
          simp only [Formula.size, S]; omega
      · simp only [Formula.size, S]; omega
    · simp only [Formula.size, S]; omega
    · refine le_trans (hm_ded (hm_ded (M := 15 * S) ?_)) ?_
      · repeat' apply hm_mp
        all_goals
          try (change Formula.size _ ≤ 15 * S)
          simp only [Formula.size, S]; omega
      · simp only [Formula.size, S]; omega
    · simp only [Formula.size, S]; omega
    · simp only [Formula.iff, Formula.size, S]; omega

lemma congAndDeriv_bounds (A₁ A₂ B₁ B₂ : Formula) :
    (congAndDeriv A₁ A₂ B₁ B₂).nodeCount ≤ 5000 ∧
      (congAndDeriv A₁ A₂ B₁ B₂).maxFormulaSize ≤
        1000 * (A₁.size + A₂.size + B₁.size + B₂.size) := by
  unfold congAndDeriv
  dsimp only
  have hA1 := Formula.size_pos A₁
  have hA2 := Formula.size_pos A₂
  have hB1 := Formula.size_pos B₁
  have hB2 := Formula.size_pos B₂
  have hmul_max : ∀ a b c : ℕ, a * max b c = max (a * b) (a * c) := fun a b c => by
    rcases le_total b c with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left a h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left a h)]
  constructor
  · refine le_trans (HilbertDeriv.deduct_nodeCount_le _) ?_
    grw [HilbertDeriv.deduct_nodeCount_le]
    simp only [HilbertDeriv.nodeCount]
    grw [HilbertDeriv.deduct_nodeCount_le]
    grw [HilbertDeriv.deduct_nodeCount_le]
    simp only [HilbertDeriv.nodeCount]
    omega
  · refine le_trans (HilbertDeriv.deduct_maxFormulaSize_le _) ?_
    grw [HilbertDeriv.deduct_maxFormulaSize_le]
    simp only [HilbertDeriv.maxFormulaSize]
    grw [HilbertDeriv.deduct_maxFormulaSize_le]
    grw [HilbertDeriv.deduct_maxFormulaSize_le]
    simp only [HilbertDeriv.maxFormulaSize, Formula.iff, Formula.size,
      add_max, max_add, hmul_max, max_le_iff]
    repeat' constructor <;> omega

lemma congOrDeriv_bounds (A₁ A₂ B₁ B₂ : Formula) :
    (congOrDeriv A₁ A₂ B₁ B₂).nodeCount ≤ 5000 ∧
      (congOrDeriv A₁ A₂ B₁ B₂).maxFormulaSize ≤
        1000 * (A₁.size + A₂.size + B₁.size + B₂.size) := by
  have hA₁ := Formula.size_pos A₁
  have hA₂ := Formula.size_pos A₂
  have hB₁ := Formula.size_pos B₁
  have hB₂ := Formula.size_pos B₂
  unfold congOrDeriv
  dsimp only
  constructor
  · refine le_trans (HilbertDeriv.deduct_nodeCount_le _) ?_
    refine le_trans (Nat.mul_le_mul_left 5 (HilbertDeriv.deduct_nodeCount_le _)) ?_
    simp only [HilbertDeriv.nodeCount]
    calc _ ≤ 5 * (5 * (1 + (1 + 5 * _ + 1 + 5 * _ + 1) + 1 + (1 + 5 * _ + 1 + 5 * _ + 1) + 1)) := by
          gcongr <;> exact HilbertDeriv.deduct_nodeCount_le _
      _ ≤ 5000 := by
          simp only [HilbertDeriv.nodeCount]
          omega
  · set S := A₁.size + A₂.size + B₁.size + B₂.size
    have hded : ∀ {Γ φ ψ} (d : HilbertDeriv (φ :: Γ) ψ) (M : ℕ),
        d.maxFormulaSize ≤ M → d.deduct.maxFormulaSize ≤ 9 * φ.size + 2 * M + 8 := fun d M hM =>
      le_trans (HilbertDeriv.deduct_maxFormulaSize_le d) (by omega)
    refine le_trans (hded _ (9 * (B₁.iff B₂).size + 2 * (200 * S) + 8) (hded _ (200 * S) ?_)) ?_
    · simp only [HilbertDeriv.maxFormulaSize, max_le_iff]
      repeat' constructor
      all_goals
        first
        | (simp only [Formula.iff, Formula.size]; omega)
        | (refine le_trans (hded _ (80 * S) ?_) (by omega)
           simp only [HilbertDeriv.maxFormulaSize, Formula.size, max_le_iff]
           repeat' constructor <;> omega)
    · simp only [Formula.iff, Formula.size]
      omega

lemma caseSplitDeriv_bounds (D X₀ X₁ Y : Formula) :
    (caseSplitDeriv D X₀ X₁ Y).nodeCount ≤ 450000 ∧
      (caseSplitDeriv D X₀ X₁ Y).maxFormulaSize ≤
        4000 * (D.size + X₀.size + X₁.size + Y.size) := by
  have hD := Formula.size_pos D
  have hX0 := Formula.size_pos X₀
  have hX1 := Formula.size_pos X₁
  have hY := Formula.size_pos Y
  unfold caseSplitDeriv
  extract_lets cBot cTop Γ₀ Γ₁ Γ₂ hD' hNY₂ hCTop hX1' dTop dTopImpD dDImpTop dTopIffD dY₂ dBot₂
    dDImpBot dBotIffD hNY₁ hCBot hX0' dY₁ dBot₁ dY₀
  constructor
  · have hBot2 : dBot₂.nodeCount = 25 := by
      simp only [dBot₂, dY₂, dTopIffD, dDImpTop, dTopImpD, dTop, hD', hNY₂, hCTop, hX1',
        HilbertDeriv.nodeCount, HilbertDeriv.idDeriv_nodeCount]
    clear_value dBot₂
    have h1 := HilbertDeriv.deduct_nodeCount_le dBot₂
    have hBot1 : dBot₁.nodeCount = 14 + dBot₂.deduct.nodeCount := by
      simp only [dBot₁, dY₁, dBotIffD, dDImpBot, hNY₁, hCBot, hX0',
        HilbertDeriv.nodeCount]
      omega
    clear_value dBot₁
    have h2 := HilbertDeriv.deduct_nodeCount_le dBot₁
    have hY0 : dY₀.nodeCount = 4 + dBot₁.deduct.nodeCount := by
      simp only [dY₀, HilbertDeriv.nodeCount]
      omega
    clear_value dY₀
    have h3 := HilbertDeriv.deduct_nodeCount_le dY₀
    have h4 := HilbertDeriv.deduct_nodeCount_le dY₀.deduct
    have h5 := HilbertDeriv.deduct_nodeCount_le dY₀.deduct.deduct
    have h6 := HilbertDeriv.deduct_nodeCount_le dY₀.deduct.deduct.deduct
    omega
  · set S := D.size + X₀.size + X₁.size + Y.size
    have hcBot : cBot.size = 2 * D.size + 2 * X₀.size + 2 * Y.size + 9 := by
      simp only [cBot, Formula.iff, Formula.size]; omega
    have hcTop : cTop.size = 2 * D.size + 2 * X₁.size + 2 * Y.size + 11 := by
      simp only [cTop, Formula.iff, Formula.top, Formula.size]; omega
    have hBot2 : dBot₂.maxFormulaSize ≤ 10 * S := by
      have hId := HilbertDeriv.idDeriv_maxFormulaSize (Γ := Γ₂) .bot
      simp only [Formula.size] at hId
      simp only [dBot₂, dY₂, dTopIffD, dDImpTop, dTopImpD, dTop, hD', hNY₂, hCTop, hX1', cTop,
        HilbertDeriv.maxFormulaSize, Formula.iff, Formula.top, Formula.size, max_le_iff]
      repeat (first | apply And.intro | omega)
    clear_value dBot₂
    have h1 := HilbertDeriv.deduct_maxFormulaSize_le dBot₂
    have hBot1 : dBot₁.maxFormulaSize ≤ max (10 * S) dBot₂.deduct.maxFormulaSize := by
      simp only [dBot₁, dY₁, dBotIffD, dDImpBot, hNY₁, hCBot, hX0', cBot,
        HilbertDeriv.maxFormulaSize, Formula.iff, Formula.size, max_le_iff]
      repeat (first | apply And.intro | omega)
    clear_value dBot₁
    have h2 := HilbertDeriv.deduct_maxFormulaSize_le dBot₁
    simp only [Formula.size] at h2
    have hY0 : dY₀.maxFormulaSize ≤ max (10 * S) dBot₁.deduct.maxFormulaSize := by
      simp only [dY₀, HilbertDeriv.maxFormulaSize, Formula.size, max_le_iff]
      repeat (first | apply And.intro | omega)
    clear_value dY₀
    have h3 := HilbertDeriv.deduct_maxFormulaSize_le dY₀
    have h4 := HilbertDeriv.deduct_maxFormulaSize_le dY₀.deduct
    have h5 := HilbertDeriv.deduct_maxFormulaSize_le dY₀.deduct.deduct
    have h6 := HilbertDeriv.deduct_maxFormulaSize_le dY₀.deduct.deduct.deduct
    omega

lemma substCongDeriv_nodeCount_le (C : Formula) (x : ℕ) (E₁ E₂ : Formula) :
    (substCongDeriv C x E₁ E₂).nodeCount ≤ 15000 * C.size := by
  have hcast : ∀ {φ ψ : Formula} (d : HilbertDeriv [] φ) (h : φ = ψ),
      (d.castFormula h).nodeCount = d.nodeCount := by
    rintro _ _ d rfl
    rfl
  have hUnary : ∀ {P A B : Formula} {n m : ℕ} (dCong : HilbertDeriv [] (A.imp B))
      (dA : HilbertDeriv [] (P.imp A)),
      dCong.nodeCount ≤ n → dA.nodeCount ≤ m →
      (liftUnary dCong dA).nodeCount ≤ n + m + 5 := by
    intro P A B n m dCong dA h1 h2
    simp only [liftUnary, HilbertDeriv.nodeCount]
    omega
  have hBinary : ∀ {P A B R : Formula} {n m k : ℕ}
      (dCong : HilbertDeriv [] (A.imp (B.imp R)))
      (dA : HilbertDeriv [] (P.imp A)) (dB : HilbertDeriv [] (P.imp B)),
      dCong.nodeCount ≤ n → dA.nodeCount ≤ m → dB.nodeCount ≤ k →
      (liftBinary dCong dA dB).nodeCount ≤ n + m + k + 8 := by
    intro P A B R n m k dCong dA dB h1 h2 h3
    simp only [liftBinary, liftUnary, HilbertDeriv.nodeCount]
    omega
  induction C with
  | var y =>
    simp only [substCongDeriv, Formula.size]
    split_ifs with h
    · rw [hcast]
      simp [HilbertDeriv.idDeriv, HilbertDeriv.nodeCount]
    · rw [hcast]
      simp [iffReflDeriv, HilbertDeriv.idDeriv, HilbertDeriv.nodeCount]
  | bot =>
    simp [substCongDeriv, iffReflDeriv, HilbertDeriv.idDeriv, HilbertDeriv.nodeCount, Formula.size]
  | neg C₁ ih =>
    simp only [substCongDeriv, Formula.size]
    exact le_trans
      (hUnary _ _ (congNegDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)).1 ih)
      (by omega)
  | imp C₁ C₂ ih₁ ih₂ =>
    simp only [substCongDeriv, Formula.size]
    exact le_trans
      (hBinary _ _ _
        (congImpDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)
          (C₂.substOne x E₁) (C₂.substOne x E₂)).1
        ih₁ ih₂)
      (by omega)
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [substCongDeriv, Formula.size]
    exact le_trans
      (hBinary _ _ _
        (congAndDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)
          (C₂.substOne x E₁) (C₂.substOne x E₂)).1
        ih₁ ih₂)
      (by omega)
  | or C₁ C₂ ih₁ ih₂ =>
    simp only [substCongDeriv, Formula.size]
    exact le_trans
      (hBinary _ _ _
        (congOrDeriv_bounds (C₁.substOne x E₁) (C₁.substOne x E₂)
          (C₂.substOne x E₁) (C₂.substOne x E₂)).1
        ih₁ ih₂)
      (by omega)

end PaperLib.Computability.ProofComplexity.BussSubstitutionFrege
