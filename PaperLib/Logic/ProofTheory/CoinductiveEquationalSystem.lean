module

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

/-!
# Abstract Equational Proof Calculi, Rule Admissibility, and Soundness

Abstract proof-theoretic infrastructure for Hilbert-style equation-based proof calculi over an
arbitrary carrier `E : Type u`, schematic `n`-premise inference rules `Rule E n`, explicit
derivation trees `DerivTree`, derivability from assumptions (`DerivFrom`, `Derivable`), subsystem
and theorem-equivalence relations (`IsSubsystem`, `IsThmSubsumedBy`, `ThmEquiv`), rule derivability,
correctness, and admissibility (`IsRuleDerivable`, `IsRuleCorrect`, `IsRuleAdmissible`),
inductive soundness (`IsSoundFor`), and rule-elimination theorems proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProofTheory.EquationalSystem.Rule`,
  `PaperLib.ProofTheory.EquationalSystem.EquationalCalculus`:
  schematic `n`-premise equational inference rules `(Fin n → E × E) → E × E → Prop` and
  equation-based proof calculi with axioms and arity-indexed inference rules.
- `PaperLib.ProofTheory.EquationalSystem.EquationalCalculus.addAxioms`,
  `PaperLib.ProofTheory.EquationalSystem.EquationalCalculus.addRule`,
  `PaperLib.ProofTheory.EquationalSystem.EquationalCalculus.addRules`:
  axiom and rule extensions of an equational proof calculus.
- `PaperLib.ProofTheory.EquationalSystem.DerivTree`,
  `PaperLib.ProofTheory.EquationalSystem.DerivTree.subst`,
  `PaperLib.ProofTheory.EquationalSystem.DerivTree.mono`,
  `PaperLib.ProofTheory.EquationalSystem.DerivTree.lift`:
  inductive derivation trees with assumption substitution, weakening, and calculus lifting.
- `PaperLib.ProofTheory.EquationalSystem.DerivFrom`,
  `PaperLib.ProofTheory.EquationalSystem.Derivable`,
  `PaperLib.ProofTheory.EquationalSystem.IsSubsystem`,
  `PaperLib.ProofTheory.EquationalSystem.IsThmSubsumedBy`,
  `PaperLib.ProofTheory.EquationalSystem.ThmEquiv`,
  `PaperLib.ProofTheory.EquationalSystem.IsRuleDerivable`,
  `PaperLib.ProofTheory.EquationalSystem.IsRuleCorrect`,
  `PaperLib.ProofTheory.EquationalSystem.IsRuleAdmissible`,
  `PaperLib.ProofTheory.EquationalSystem.IsSoundFor`:
  derivability, theorem subsumption/equivalence, rule properties, and soundness.
- `PaperLib.ProofTheory.EquationalSystem.reflAxioms`,
  `PaperLib.ProofTheory.EquationalSystem.reflSystem`:
  purely reflexive equational calculus.

## Main results

- `PaperLib.ProofTheory.EquationalSystem.isRuleAdmissible_iff_isRuleCorrect`,
  `PaperLib.ProofTheory.EquationalSystem.IsRuleDerivable.isRuleCorrect`,
  `PaperLib.ProofTheory.EquationalSystem.IsRuleDerivable.isRuleAdmissible`,
  `PaperLib.ProofTheory.EquationalSystem.addRule_thmEquiv_of_admissible`,
  `PaperLib.ProofTheory.EquationalSystem.thmEquiv_of_mutual_derivable`:
  equivalence of rule admissibility and rule correctness via top-down elimination, rule
  derivability consequences, and mutual derivability theorem equivalence.
- `PaperLib.ProofTheory.EquationalSystem.isSoundFor_of_axioms_rules`,
  `PaperLib.ProofTheory.EquationalSystem.isThmSubsumedBy_of_axioms_derivable_of_rules_correct`,
  `PaperLib.ProofTheory.EquationalSystem.isThmSubsumedBy_of_rules_correct`:
  inductive soundness and subsumption criteria.
- `PaperLib.ProofTheory.EquationalSystem.exists_admissible_not_derivable`,
  `PaperLib.ProofTheory.EquationalSystem.exists_admissible_not_derivable_of_nontrivial`:
  separation witness showing that an admissible and correct unary rule need not be derivable
  whenever the carrier has two distinct elements.

## References

* Clemens Grabmayer, *Milner's Proof System for Regular Expressions Modulo Bisimilarity is Complete
  (Crystallization: Near-Collapsing Process Graph Interpretations of Regular Expressions)*,
  Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS '22), ACM,
  2022, DOI `10.1145/3531130.3532430`.
* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Herbert B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press / Elsevier,
  2001, ISBN `9780122384523`, DOI `10.1016/c2009-0-22107-6`.
-/

public section

universe u

namespace PaperLib.ProofTheory.EquationalSystem

section CalculiAndDerivations

/-- A schematic `n`-premise equational inference rule over carrier `E`, relating `n` premise pairs
`Fin n → E × E` to a conclusion pair `E × E`. -/
abbrev Rule (E : Type u) (n : ℕ) : Type u :=
  (Fin n → E × E) → E × E → Prop

/-- A Hilbert-style equation-based proof calculus over carrier `E`, specified by a set of
equational axioms and a set of arity-indexed inference rules. -/
@[ext]
structure EquationalCalculus (E : Type u) : Type u where
  /-- Equational axioms of the proof calculus. -/
  axioms : Set (E × E)
  /-- Arity-indexed inference rules of the proof calculus. -/
  rules : Set ((n : ℕ) × Rule E n)

variable {E : Type u}

/-- Extending an equational proof calculus `S` with additional axioms `Γ`. -/
@[expose] def EquationalCalculus.addAxioms (S : EquationalCalculus E) (Γ : Set (E × E)) :
    EquationalCalculus E where
  axioms := S.axioms ∪ Γ
  rules := S.rules

lemma EquationalCalculus.addAxioms_def (S : EquationalCalculus E) (Γ : Set (E × E)) :
    S.addAxioms Γ = ⟨S.axioms ∪ Γ, S.rules⟩ := by rfl

@[simp] lemma EquationalCalculus.addAxioms_axioms (S : EquationalCalculus E) (Γ : Set (E × E)) :
    (S.addAxioms Γ).axioms = S.axioms ∪ Γ := by rfl

@[simp] lemma EquationalCalculus.addAxioms_rules (S : EquationalCalculus E) (Γ : Set (E × E)) :
    (S.addAxioms Γ).rules = S.rules := by rfl

/-- Extending an equational proof calculus `S` with a single `n`-premise rule `R`. -/
@[expose] def EquationalCalculus.addRule (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) :
    EquationalCalculus E where
  axioms := S.axioms
  rules := insert ⟨n, R⟩ S.rules

lemma EquationalCalculus.addRule_def (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) :
    S.addRule R = ⟨S.axioms, insert ⟨n, R⟩ S.rules⟩ := by rfl

@[simp] lemma EquationalCalculus.addRule_axioms (S : EquationalCalculus E)
    {n : ℕ} (R : Rule E n) :
    (S.addRule R).axioms = S.axioms := by rfl

@[simp] lemma EquationalCalculus.addRule_rules (S : EquationalCalculus E)
    {n : ℕ} (R : Rule E n) :
    (S.addRule R).rules = insert ⟨n, R⟩ S.rules := by rfl

lemma EquationalCalculus.addRule_comm (S : EquationalCalculus E) {n₁ n₂ : ℕ}
    (R₁ : Rule E n₁) (R₂ : Rule E n₂) :
    (S.addRule R₁).addRule R₂ = (S.addRule R₂).addRule R₁ := by
  ext <;> simp [Set.insert_comm]

/-- Extending an equational proof calculus `S` with a set of inference rules `Rs`. -/
@[expose] def EquationalCalculus.addRules (S : EquationalCalculus E)
    (Rs : Set ((n : ℕ) × Rule E n)) : EquationalCalculus E where
  axioms := S.axioms
  rules := S.rules ∪ Rs

lemma EquationalCalculus.addRules_def (S : EquationalCalculus E)
    (Rs : Set ((n : ℕ) × Rule E n)) :
    S.addRules Rs = ⟨S.axioms, S.rules ∪ Rs⟩ := by rfl

@[simp] lemma EquationalCalculus.addRules_axioms (S : EquationalCalculus E)
    (Rs : Set ((n : ℕ) × Rule E n)) :
    (S.addRules Rs).axioms = S.axioms := by rfl

@[simp] lemma EquationalCalculus.addRules_rules (S : EquationalCalculus E)
    (Rs : Set ((n : ℕ) × Rule E n)) :
    (S.addRules Rs).rules = S.rules ∪ Rs := by rfl

/-- Explicit Hilbert-style derivation trees in `S` from assumptions in `Γ`. -/
inductive DerivTree (S : EquationalCalculus E) (Γ : Set (E × E)) : E × E → Type u where
  /-- Leaf using an assumption from `Γ`. -/
  | asm {φ : E × E} (h : φ ∈ Γ) : DerivTree S Γ φ
  /-- Leaf using an axiom from `S.axioms`. -/
  | ax {φ : E × E} (h : φ ∈ S.axioms) : DerivTree S Γ φ
  /-- Inference step applying an `n`-premise rule `R` of `S` to `n` subderivations. -/
  | rule {n : ℕ} {R : Rule E n} (hR : ⟨n, R⟩ ∈ S.rules)
      {prems : Fin n → E × E} {concl : E × E} (hr : R prems concl)
      (sub : ∀ i : Fin n, DerivTree S Γ (prems i)) : DerivTree S Γ concl

/-- Grafting derivations of all assumptions in `Γ'` into a derivation tree over `Γ'`. -/
@[expose] def DerivTree.subst {S : EquationalCalculus E} {Γ Γ' : Set (E × E)}
    (f : ∀ ψ : E × E, ψ ∈ Γ' → DerivTree S Γ ψ) :
    ∀ {φ : E × E}, DerivTree S Γ' φ → DerivTree S Γ φ
  | _, .asm h => f _ h
  | _, .ax h => .ax h
  | _, .rule hR hr sub => .rule hR hr (fun i ↦ (sub i).subst f)

@[simp] lemma DerivTree.subst_asm {S : EquationalCalculus E} {Γ Γ' : Set (E × E)}
    (f : ∀ ψ : E × E, ψ ∈ Γ' → DerivTree S Γ ψ) {φ : E × E} (h : φ ∈ Γ') :
    (DerivTree.asm h).subst f = f φ h := by rfl

@[simp] lemma DerivTree.subst_ax {S : EquationalCalculus E} {Γ Γ' : Set (E × E)}
    (f : ∀ ψ : E × E, ψ ∈ Γ' → DerivTree S Γ ψ) {φ : E × E} (h : φ ∈ S.axioms) :
    (DerivTree.ax h).subst f = DerivTree.ax h := by rfl

@[simp] lemma DerivTree.subst_rule {S : EquationalCalculus E} {Γ Γ' : Set (E × E)}
    (f : ∀ ψ : E × E, ψ ∈ Γ' → DerivTree S Γ ψ) {n : ℕ} {R : Rule E n}
    (hR : ⟨n, R⟩ ∈ S.rules) {prems : Fin n → E × E} {concl : E × E}
    (hr : R prems concl) (sub : ∀ i : Fin n, DerivTree S Γ' (prems i)) :
    (DerivTree.rule hR hr sub).subst f =
      DerivTree.rule hR hr (fun i ↦ (sub i).subst f) := by rfl

/-- Weakening the assumption set of a derivation tree along `Γ₁ ⊆ Γ₂`. -/
@[expose] def DerivTree.mono {S : EquationalCalculus E} {Γ₁ Γ₂ : Set (E × E)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : E × E} (d : DerivTree S Γ₁ φ) : DerivTree S Γ₂ φ :=
  d.subst (fun _ h ↦ .asm (hsub h))

lemma DerivTree.mono_def {S : EquationalCalculus E} {Γ₁ Γ₂ : Set (E × E)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : E × E} (d : DerivTree S Γ₁ φ) :
    d.mono hsub = d.subst (fun _ h ↦ .asm (hsub h)) := by rfl

@[simp] lemma DerivTree.mono_asm {S : EquationalCalculus E} {Γ₁ Γ₂ : Set (E × E)}
    (hsub : Γ₁ ⊆ Γ₂) {φ : E × E} (h : φ ∈ Γ₁) :
    (DerivTree.asm h : DerivTree S Γ₁ φ).mono hsub = DerivTree.asm (hsub h) := by rfl

@[simp] lemma DerivTree.mono_ax {S : EquationalCalculus E} {Γ₁ Γ₂ : Set (E × E)}
    (hsub : Γ₁ ⊆ Γ₂) {φ : E × E} (h : φ ∈ S.axioms) :
    (DerivTree.ax h : DerivTree S Γ₁ φ).mono hsub = DerivTree.ax h := by rfl

@[simp] lemma DerivTree.mono_rule {S : EquationalCalculus E} {Γ₁ Γ₂ : Set (E × E)}
    (hsub : Γ₁ ⊆ Γ₂) {n : ℕ} {R : Rule E n} (hR : ⟨n, R⟩ ∈ S.rules)
    {prems : Fin n → E × E} {concl : E × E} (hr : R prems concl)
    (sub : ∀ i : Fin n, DerivTree S Γ₁ (prems i)) :
    (DerivTree.rule hR hr sub).mono hsub =
      DerivTree.rule hR hr (fun i ↦ (sub i).mono hsub) := by rfl

/-- Lifting a derivation tree into an extending calculus `S₂` with `S₁.axioms ⊆ S₂.axioms` and
`S₁.rules ⊆ S₂.rules`. -/
@[expose] def DerivTree.lift {S₁ S₂ : EquationalCalculus E}
    (ha : S₁.axioms ⊆ S₂.axioms) (hr : S₁.rules ⊆ S₂.rules)
    {Γ : Set (E × E)} : ∀ {φ : E × E}, DerivTree S₁ Γ φ → DerivTree S₂ Γ φ
  | _, .asm h => .asm h
  | _, .ax h => .ax (ha h)
  | _, .rule hR hrule sub => .rule (hr hR) hrule (fun i ↦ (sub i).lift ha hr)

@[simp] lemma DerivTree.lift_asm {S₁ S₂ : EquationalCalculus E}
    (ha : S₁.axioms ⊆ S₂.axioms) (hr : S₁.rules ⊆ S₂.rules)
    {Γ : Set (E × E)} {φ : E × E} (h : φ ∈ Γ) :
    (DerivTree.asm h : DerivTree S₁ Γ φ).lift ha hr = DerivTree.asm h := by rfl

@[simp] lemma DerivTree.lift_ax {S₁ S₂ : EquationalCalculus E}
    (ha : S₁.axioms ⊆ S₂.axioms) (hr : S₁.rules ⊆ S₂.rules)
    {Γ : Set (E × E)} {φ : E × E} (h : φ ∈ S₁.axioms) :
    (DerivTree.ax h : DerivTree S₁ Γ φ).lift ha hr = DerivTree.ax (ha h) := by rfl

@[simp] lemma DerivTree.lift_rule {S₁ S₂ : EquationalCalculus E}
    (ha : S₁.axioms ⊆ S₂.axioms) (hr : S₁.rules ⊆ S₂.rules)
    {Γ : Set (E × E)} {n : ℕ} {R : Rule E n} (hR : ⟨n, R⟩ ∈ S₁.rules)
    {prems : Fin n → E × E} {concl : E × E} (hrule : R prems concl)
    (sub : ∀ i : Fin n, DerivTree S₁ Γ (prems i)) :
    (DerivTree.rule hR hrule sub).lift ha hr =
      DerivTree.rule (hr hR) hrule (fun i ↦ (sub i).lift ha hr) := by rfl

/-- Existence of a derivation tree for `(e₁, e₂)` in `S` from assumptions in `Γ`. -/
def DerivFrom (S : EquationalCalculus E) (Γ : Set (E × E)) (e₁ e₂ : E) : Prop :=
  Nonempty (DerivTree S Γ (e₁, e₂))

lemma derivFrom_def (S : EquationalCalculus E) (Γ : Set (E × E)) (e₁ e₂ : E) :
    DerivFrom S Γ e₁ e₂ = Nonempty (DerivTree S Γ (e₁, e₂)) := by rfl

/-- `(e₁, e₂)` is derivable in `S` from assumptions `Γ` if and only if `DerivTree S Γ (e₁, e₂)`
is nonempty. -/
lemma derivFrom_iff {S : EquationalCalculus E} {Γ : Set (E × E)} {e₁ e₂ : E} :
    DerivFrom S Γ e₁ e₂ ↔ Nonempty (DerivTree S Γ (e₁, e₂)) := by rfl

/-- Derivability of `(e₁, e₂)` in `S` without assumptions. -/
def Derivable (S : EquationalCalculus E) (e₁ e₂ : E) : Prop :=
  DerivFrom S ∅ e₁ e₂

lemma derivable_def (S : EquationalCalculus E) (e₁ e₂ : E) :
    Derivable S e₁ e₂ = DerivFrom S ∅ e₁ e₂ := by rfl

/-- `(e₁, e₂)` is derivable in `S` without assumptions if and only if `DerivTree S ∅ (e₁, e₂)` is
nonempty. -/
lemma derivable_iff {S : EquationalCalculus E} {e₁ e₂ : E} :
    Derivable S e₁ e₂ ↔ Nonempty (DerivTree S ∅ (e₁, e₂)) := by rfl

lemma DerivFrom.asm {S : EquationalCalculus E} {Γ : Set (E × E)} {e₁ e₂ : E}
    (h : (e₁, e₂) ∈ Γ) : DerivFrom S Γ e₁ e₂ :=
  ⟨DerivTree.asm h⟩

lemma DerivFrom.ax {S : EquationalCalculus E} {Γ : Set (E × E)} {e₁ e₂ : E}
    (h : (e₁, e₂) ∈ S.axioms) : DerivFrom S Γ e₁ e₂ :=
  ⟨DerivTree.ax h⟩

lemma DerivFrom.rule {S : EquationalCalculus E} {Γ : Set (E × E)}
    {n : ℕ} {R : Rule E n} (hR : ⟨n, R⟩ ∈ S.rules)
    {prems : Fin n → E × E} {e₁ e₂ : E} (hr : R prems (e₁, e₂))
    (hsub : ∀ i : Fin n, DerivFrom S Γ (prems i).1 (prems i).2) :
    DerivFrom S Γ e₁ e₂ :=
  ⟨DerivTree.rule hR hr (fun i ↦ (hsub i).some)⟩

lemma DerivFrom.mono {S : EquationalCalculus E} {Γ₁ Γ₂ : Set (E × E)}
    (hsub : Γ₁ ⊆ Γ₂) {e₁ e₂ : E} (h : DerivFrom S Γ₁ e₁ e₂) :
    DerivFrom S Γ₂ e₁ e₂ :=
  ⟨h.some.mono hsub⟩

lemma DerivFrom.subst {S : EquationalCalculus E} {Γ Γ' : Set (E × E)}
    (hf : ∀ ψ : E × E, ψ ∈ Γ' → DerivFrom S Γ ψ.1 ψ.2)
    {e₁ e₂ : E} (h : DerivFrom S Γ' e₁ e₂) :
    DerivFrom S Γ e₁ e₂ :=
  ⟨h.some.subst (fun ψ hψ ↦ (hf ψ hψ).some)⟩

lemma DerivFrom.lift {S₁ S₂ : EquationalCalculus E}
    (ha : S₁.axioms ⊆ S₂.axioms) (hr : S₁.rules ⊆ S₂.rules)
    {Γ : Set (E × E)} {e₁ e₂ : E} (h : DerivFrom S₁ Γ e₁ e₂) :
    DerivFrom S₂ Γ e₁ e₂ :=
  ⟨h.some.lift ha hr⟩

lemma Derivable.ax {S : EquationalCalculus E} {e₁ e₂ : E}
    (h : (e₁, e₂) ∈ S.axioms) : Derivable S e₁ e₂ :=
  DerivFrom.ax h

lemma Derivable.rule {S : EquationalCalculus E}
    {n : ℕ} {R : Rule E n} (hR : ⟨n, R⟩ ∈ S.rules)
    {prems : Fin n → E × E} {e₁ e₂ : E} (hr : R prems (e₁, e₂))
    (hsub : ∀ i : Fin n, Derivable S (prems i).1 (prems i).2) :
    Derivable S e₁ e₂ :=
  DerivFrom.rule hR hr hsub

lemma Derivable.lift {S₁ S₂ : EquationalCalculus E}
    (ha : S₁.axioms ⊆ S₂.axioms) (hr : S₁.rules ⊆ S₂.rules)
    {e₁ e₂ : E} (h : Derivable S₁ e₁ e₂) : Derivable S₂ e₁ e₂ :=
  DerivFrom.lift ha hr h

end CalculiAndDerivations

section RelationsAndRuleProperties

variable {E : Type u}

/-- Syntactic subsystem relation `S₁ ⊑ S₂`: every axiom and rule of `S₁` belongs to `S₂`. -/
def IsSubsystem (S₁ S₂ : EquationalCalculus E) : Prop :=
  S₁.axioms ⊆ S₂.axioms ∧ S₁.rules ⊆ S₂.rules

lemma isSubsystem_def (S₁ S₂ : EquationalCalculus E) :
    IsSubsystem S₁ S₂ = (S₁.axioms ⊆ S₂.axioms ∧ S₁.rules ⊆ S₂.rules) := by rfl

lemma isSubsystem_iff {S₁ S₂ : EquationalCalculus E} :
    IsSubsystem S₁ S₂ ↔ S₁.axioms ⊆ S₂.axioms ∧ S₁.rules ⊆ S₂.rules := by rfl

@[simp] lemma isSubsystem_refl (S : EquationalCalculus E) : IsSubsystem S S :=
  ⟨Set.Subset.rfl, Set.Subset.rfl⟩

lemma isSubsystem_trans {S₁ S₂ S₃ : EquationalCalculus E}
    (h₁ : IsSubsystem S₁ S₂) (h₂ : IsSubsystem S₂ S₃) : IsSubsystem S₁ S₃ :=
  ⟨Set.Subset.trans h₁.1 h₂.1, Set.Subset.trans h₁.2 h₂.2⟩

lemma isSubsystem_addRule (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) :
    IsSubsystem S (S.addRule R) :=
  ⟨Set.Subset.rfl, Set.subset_insert _ _⟩

lemma isSubsystem_addRules (S : EquationalCalculus E) (Rs : Set ((n : ℕ) × Rule E n)) :
    IsSubsystem S (S.addRules Rs) :=
  ⟨Set.Subset.rfl, Set.subset_union_left⟩

lemma isSubsystem_addAxioms (S : EquationalCalculus E) (Γ : Set (E × E)) :
    IsSubsystem S (S.addAxioms Γ) :=
  ⟨Set.subset_union_left, Set.Subset.rfl⟩

lemma DerivFrom.lift_subsystem {S₁ S₂ : EquationalCalculus E} (hsub : IsSubsystem S₁ S₂)
    {Γ : Set (E × E)} {e₁ e₂ : E} (h : DerivFrom S₁ Γ e₁ e₂) :
    DerivFrom S₂ Γ e₁ e₂ :=
  h.lift hsub.1 hsub.2

lemma Derivable.lift_subsystem {S₁ S₂ : EquationalCalculus E} (hsub : IsSubsystem S₁ S₂)
    {e₁ e₂ : E} (h : Derivable S₁ e₁ e₂) : Derivable S₂ e₁ e₂ :=
  h.lift hsub.1 hsub.2

/-- Theorem subsumption: every theorem of `S₁` is a theorem of `S₂`. -/
def IsThmSubsumedBy (S₁ S₂ : EquationalCalculus E) : Prop :=
  ∀ e₁ e₂ : E, Derivable S₁ e₁ e₂ → Derivable S₂ e₁ e₂

lemma isThmSubsumedBy_def (S₁ S₂ : EquationalCalculus E) :
    IsThmSubsumedBy S₁ S₂ = ∀ e₁ e₂ : E, Derivable S₁ e₁ e₂ → Derivable S₂ e₁ e₂ := by rfl

lemma isThmSubsumedBy_iff {S₁ S₂ : EquationalCalculus E} :
    IsThmSubsumedBy S₁ S₂ ↔ ∀ e₁ e₂ : E, Derivable S₁ e₁ e₂ → Derivable S₂ e₁ e₂ := by rfl

@[simp] lemma isThmSubsumedBy_refl (S : EquationalCalculus E) : IsThmSubsumedBy S S :=
  fun _ _ h ↦ h

lemma isThmSubsumedBy_trans {S₁ S₂ S₃ : EquationalCalculus E}
    (h₁ : IsThmSubsumedBy S₁ S₂) (h₂ : IsThmSubsumedBy S₂ S₃) :
    IsThmSubsumedBy S₁ S₃ :=
  fun e₁ e₂ h ↦ h₂ e₁ e₂ (h₁ e₁ e₂ h)

lemma IsSubsystem.isThmSubsumedBy {S₁ S₂ : EquationalCalculus E} (hsub : IsSubsystem S₁ S₂) :
    IsThmSubsumedBy S₁ S₂ :=
  fun _ _ h ↦ h.lift_subsystem hsub

/-- Theorem equivalence: `S₁` and `S₂` derive the exact same theorems. -/
def ThmEquiv (S₁ S₂ : EquationalCalculus E) : Prop :=
  IsThmSubsumedBy S₁ S₂ ∧ IsThmSubsumedBy S₂ S₁

lemma thmEquiv_def (S₁ S₂ : EquationalCalculus E) :
    ThmEquiv S₁ S₂ = (IsThmSubsumedBy S₁ S₂ ∧ IsThmSubsumedBy S₂ S₁) := by rfl

lemma thmEquiv_iff {S₁ S₂ : EquationalCalculus E} :
    ThmEquiv S₁ S₂ ↔ IsThmSubsumedBy S₁ S₂ ∧ IsThmSubsumedBy S₂ S₁ := by rfl

@[simp] lemma thmEquiv_refl (S : EquationalCalculus E) : ThmEquiv S S :=
  ⟨isThmSubsumedBy_refl S, isThmSubsumedBy_refl S⟩

lemma thmEquiv_symm {S₁ S₂ : EquationalCalculus E} (h : ThmEquiv S₁ S₂) : ThmEquiv S₂ S₁ :=
  ⟨h.2, h.1⟩

lemma thmEquiv_trans {S₁ S₂ S₃ : EquationalCalculus E}
    (h₁ : ThmEquiv S₁ S₂) (h₂ : ThmEquiv S₂ S₃) : ThmEquiv S₁ S₃ :=
  ⟨isThmSubsumedBy_trans h₁.1 h₂.1, isThmSubsumedBy_trans h₂.2 h₁.2⟩

/-- A rule `R` is derivable in `S` if every instance `(prems, concl)` of `R` has a derivation in
`S` from assumptions contained in `Set.range prems`. -/
def IsRuleDerivable (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) : Prop :=
  ∀ prems concl, R prems concl → DerivFrom S (Set.range prems) concl.1 concl.2

lemma isRuleDerivable_def (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) :
    IsRuleDerivable S R =
      ∀ prems concl, R prems concl → DerivFrom S (Set.range prems) concl.1 concl.2 := by rfl

lemma isRuleDerivable_iff {S : EquationalCalculus E} {n : ℕ} {R : Rule E n} :
    IsRuleDerivable S R ↔
      ∀ prems concl, R prems concl → DerivFrom S (Set.range prems) concl.1 concl.2 := by rfl

/-- A rule `R` is correct for `S` if whenever all premises of an instance of `R` are theorems of
`S`, its conclusion is also a theorem of `S`. -/
def IsRuleCorrect (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) : Prop :=
  ∀ prems concl, R prems concl →
    (∀ i : Fin n, Derivable S (prems i).1 (prems i).2) → Derivable S concl.1 concl.2

lemma isRuleCorrect_def (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) :
    IsRuleCorrect S R =
      ∀ prems concl, R prems concl →
        (∀ i : Fin n, Derivable S (prems i).1 (prems i).2) → Derivable S concl.1 concl.2 := by rfl

lemma isRuleCorrect_iff {S : EquationalCalculus E} {n : ℕ} {R : Rule E n} :
    IsRuleCorrect S R ↔
      ∀ prems concl, R prems concl →
        (∀ i : Fin n, Derivable S (prems i).1 (prems i).2) → Derivable S concl.1 concl.2 := by rfl

/-- A rule `R` is admissible in `S` if adjoining `R` to `S` yields a theorem-equivalent
calculus. -/
def IsRuleAdmissible (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) : Prop :=
  ThmEquiv (S.addRule R) S

lemma isRuleAdmissible_def (S : EquationalCalculus E) {n : ℕ} (R : Rule E n) :
    IsRuleAdmissible S R = ThmEquiv (S.addRule R) S := by rfl

lemma isRuleAdmissible_iff {S : EquationalCalculus E} {n : ℕ} {R : Rule E n} :
    IsRuleAdmissible S R ↔ ThmEquiv (S.addRule R) S := by rfl

/-- Soundness of proof calculus `S` with respect to binary relation `Q` on `E`: every theorem of
`S` satisfies `Q`. -/
def IsSoundFor (S : EquationalCalculus E) (Q : E → E → Prop) : Prop :=
  ∀ e₁ e₂ : E, Derivable S e₁ e₂ → Q e₁ e₂

lemma isSoundFor_def (S : EquationalCalculus E) (Q : E → E → Prop) :
    IsSoundFor S Q = ∀ e₁ e₂ : E, Derivable S e₁ e₂ → Q e₁ e₂ := by rfl

lemma isSoundFor_iff {S : EquationalCalculus E} {Q : E → E → Prop} :
    IsSoundFor S Q ↔ ∀ e₁ e₂ : E, Derivable S e₁ e₂ → Q e₁ e₂ := by rfl

end RelationsAndRuleProperties

section MetaTheorems

variable {E : Type u}

private theorem derivTree_addRule_elim {S : EquationalCalculus E} {n : ℕ} {R : Rule E n}
    (hcorr : IsRuleCorrect S R) {φ : E × E} (d : DerivTree (S.addRule R) ∅ φ) :
    Derivable S φ.1 φ.2 := by
  induction d with
  | asm h => exact False.elim h
  | ax h => exact Derivable.ax h
  | @rule m R' hR prems concl hr _ ih =>
    simp only [EquationalCalculus.addRule_rules, Set.mem_insert_iff] at hR
    rcases hR with hEq | hmem
    · cases hEq
      exact hcorr prems concl hr ih
    · exact Derivable.rule hmem hr ih

/-- A rule `R` is admissible in `S` if and only if `R` is correct for `S`. Forward implication
eliminates single bottommost `R`-applications via theorem equivalence; backward implication
eliminates all `R`-applications top-down by structural induction on derivation trees. -/
theorem isRuleAdmissible_iff_isRuleCorrect {S : EquationalCalculus E} {n : ℕ} {R : Rule E n} :
    IsRuleAdmissible S R ↔ IsRuleCorrect S R := by
  constructor
  · intro hadm prems concl hr hprems
    apply hadm.1
    refine Derivable.rule (Set.mem_insert ⟨n, R⟩ S.rules) hr (fun i ↦ ?_)
    exact (hprems i).lift_subsystem (isSubsystem_addRule S R)
  · intro hcorr
    refine ⟨fun e₁ e₂ ⟨d⟩ ↦ derivTree_addRule_elim hcorr d, ?_⟩
    exact (isSubsystem_addRule S R).isThmSubsumedBy

/-- Every rule derivable in `S` is correct for `S`, obtained by grafting subderivations of the
premises into the derivation mimicking the rule instance. -/
theorem IsRuleDerivable.isRuleCorrect {S : EquationalCalculus E} {n : ℕ} {R : Rule E n}
    (hder : IsRuleDerivable S R) : IsRuleCorrect S R := by
  intro prems concl hr hprems
  obtain ⟨d⟩ := hder prems concl hr
  refine ⟨d.subst (fun ψ hψ ↦ ?_)⟩
  exact Classical.choose_spec hψ ▸ (hprems (Classical.choose hψ)).some

/-- Every rule derivable in `S` is admissible in `S`. -/
theorem IsRuleDerivable.isRuleAdmissible {S : EquationalCalculus E} {n : ℕ} {R : Rule E n}
    (hder : IsRuleDerivable S R) : IsRuleAdmissible S R :=
  isRuleAdmissible_iff_isRuleCorrect.mpr hder.isRuleCorrect

/-- Adjoining an admissible rule yields a theorem-equivalent proof calculus. -/
theorem addRule_thmEquiv_of_admissible {S : EquationalCalculus E} {n : ℕ} {R : Rule E n}
    (hadm : IsRuleAdmissible S R) : ThmEquiv (S.addRule R) S :=
  hadm

/-- Adjoining a rule that is correct for `S` yields a theorem-equivalent proof calculus. -/
theorem addRule_thmEquiv_of_correct {S : EquationalCalculus E} {n : ℕ} {R : Rule E n}
    (hcorr : IsRuleCorrect S R) : ThmEquiv (S.addRule R) S :=
  isRuleAdmissible_iff_isRuleCorrect.mpr hcorr

/-- Adjoining a rule that is derivable in `S` yields a theorem-equivalent proof calculus. -/
theorem addRule_thmEquiv_of_derivable {S : EquationalCalculus E} {n : ℕ} {R : Rule E n}
    (hder : IsRuleDerivable S R) : ThmEquiv (S.addRule R) S :=
  hder.isRuleAdmissible

/-- If `R₂` is derivable in `S + R₁` and `R₁` is derivable in `S + R₂`, then `S + R₁` and
`S + R₂` are theorem-equivalent. -/
theorem thmEquiv_of_mutual_derivable {S : EquationalCalculus E} {n₁ n₂ : ℕ}
    {R₁ : Rule E n₁} {R₂ : Rule E n₂}
    (h₁₂ : IsRuleDerivable (S.addRule R₁) R₂)
    (h₂₁ : IsRuleDerivable (S.addRule R₂) R₁) :
    ThmEquiv (S.addRule R₁) (S.addRule R₂) := by
  have hA : ThmEquiv ((S.addRule R₁).addRule R₂) (S.addRule R₁) :=
    addRule_thmEquiv_of_admissible h₁₂.isRuleAdmissible
  have hB : ThmEquiv ((S.addRule R₂).addRule R₁) (S.addRule R₂) :=
    addRule_thmEquiv_of_admissible h₂₁.isRuleAdmissible
  rw [EquationalCalculus.addRule_comm S R₁ R₂] at hA
  exact thmEquiv_trans (thmEquiv_symm hA) hB

private theorem derivTree_sound {S : EquationalCalculus E} {Q : E → E → Prop}
    (hax : ∀ φ ∈ S.axioms, Q φ.1 φ.2)
    (hrules : ∀ r ∈ S.rules, ∀ prems concl, r.2 prems concl →
      (∀ i : Fin r.1, Q (prems i).1 (prems i).2) → Q concl.1 concl.2)
    {φ : E × E} (d : DerivTree S ∅ φ) : Q φ.1 φ.2 := by
  induction d with
  | asm h => exact False.elim h
  | ax h => exact hax _ h
  | rule hR hr _ ih => exact hrules ⟨_, _⟩ hR _ _ hr ih

/-- Inductive soundness criterion: if `Q` holds on all axioms of `S` and is preserved by every
inference rule of `S`, then `S` is sound for `Q`. -/
theorem isSoundFor_of_axioms_rules {S : EquationalCalculus E} {Q : E → E → Prop}
    (hax : ∀ φ ∈ S.axioms, Q φ.1 φ.2)
    (hrules : ∀ r ∈ S.rules, ∀ prems concl, r.2 prems concl →
      (∀ i : Fin r.1, Q (prems i).1 (prems i).2) → Q concl.1 concl.2) :
    IsSoundFor S Q :=
  fun _ _ ⟨d⟩ ↦ derivTree_sound hax hrules d

/-- Soundness is preserved under adjoining a rule that is correct for `S`. -/
theorem isSoundFor_addRule_of_correct {S : EquationalCalculus E} {Q : E → E → Prop}
    {n : ℕ} {R : Rule E n} (hS : IsSoundFor S Q) (hcorr : IsRuleCorrect S R) :
    IsSoundFor (S.addRule R) Q :=
  fun e₁ e₂ h ↦ hS e₁ e₂ ((isRuleAdmissible_iff_isRuleCorrect.mpr hcorr).1 e₁ e₂ h)

/-- Theorem subsumption criterion when all axioms of `S₁` are derivable in `S₂` and every rule of
`S₁` is correct for `S₂`. -/
theorem isThmSubsumedBy_of_axioms_derivable_of_rules_correct {S₁ S₂ : EquationalCalculus E}
    (hax : ∀ φ ∈ S₁.axioms, Derivable S₂ φ.1 φ.2)
    (hrules : ∀ r ∈ S₁.rules, IsRuleCorrect S₂ r.2) :
    IsThmSubsumedBy S₁ S₂ :=
  isSoundFor_of_axioms_rules (Q := Derivable S₂) hax (fun r hr ↦ hrules r hr)

/-- Theorem subsumption criterion when `S₁.axioms ⊆ S₂.axioms` and every rule of `S₁` is correct
for `S₂`. -/
theorem isThmSubsumedBy_of_rules_correct {S₁ S₂ : EquationalCalculus E}
    (hax : S₁.axioms ⊆ S₂.axioms)
    (hrules : ∀ r ∈ S₁.rules, IsRuleCorrect S₂ r.2) :
    IsThmSubsumedBy S₁ S₂ :=
  isThmSubsumedBy_of_axioms_derivable_of_rules_correct (fun _ h ↦ Derivable.ax (hax h)) hrules

/-- Theorem subsumption criterion when `S₁.axioms ⊆ S₂.axioms` and every rule of `S₁` is
derivable in `S₂`. -/
theorem isThmSubsumedBy_of_rules_derivable {S₁ S₂ : EquationalCalculus E}
    (hax : S₁.axioms ⊆ S₂.axioms)
    (hrules : ∀ r ∈ S₁.rules, IsRuleDerivable S₂ r.2) :
    IsThmSubsumedBy S₁ S₂ :=
  isThmSubsumedBy_of_rules_correct hax (fun r hr ↦ (hrules r hr).isRuleCorrect)

end MetaTheorems

section SeparationWitness

/-- Diagonal reflexivity axioms `{(e, e) | e : E}` over carrier `E`. -/
def reflAxioms (E : Type u) : Set (E × E) :=
  { φ | ∃ e : E, φ = (e, e) }

lemma reflAxioms_def (E : Type u) :
    reflAxioms E = { φ | ∃ e : E, φ = (e, e) } := by rfl

lemma mem_reflAxioms_iff {E : Type u} (φ : E × E) :
    φ ∈ reflAxioms E ↔ ∃ e : E, φ = (e, e) := by rfl

/-- Purely reflexive equational proof calculus over `E`, with axioms `{(e, e) | e : E}` and no
inference rules. -/
def reflSystem (E : Type u) : EquationalCalculus E where
  axioms := reflAxioms E
  rules := ∅

lemma reflSystem_def (E : Type u) :
    reflSystem E = ⟨reflAxioms E, ∅⟩ := by rfl

@[simp] lemma reflSystem_axioms (E : Type u) :
    (reflSystem E).axioms = reflAxioms E := by rfl

@[simp] lemma reflSystem_rules (E : Type u) :
    (reflSystem E).rules = ∅ := by rfl

/-- Characterization of derivability in `reflSystem E`: `(e₁, e₂)` is a theorem of `reflSystem E`
if and only if `e₁ = e₂`. -/
theorem derivable_reflSystem_iff {E : Type u} (e₁ e₂ : E) :
    Derivable (reflSystem E) e₁ e₂ ↔ e₁ = e₂ := by
  constructor
  · intro h
    refine isSoundFor_of_axioms_rules (S := reflSystem E) (Q := (· = ·)) ?_ ?_ e₁ e₂ h
    · intro φ hφ
      obtain ⟨e, rfl⟩ := hφ
      rfl
    · intro r hr
      exact False.elim hr
  · rintro rfl
    exact Derivable.ax ⟨e₁, rfl⟩

private lemma derivTree_reflSystem_single_asm {E : Type u} (a b : E)
    {φ : E × E} (d : DerivTree (reflSystem E) {(a, b)} φ) :
    φ = (a, b) ∨ φ.1 = φ.2 := by
  induction d with
  | asm h => exact Or.inl h
  | ax h =>
    obtain ⟨e, rfl⟩ := h
    exact Or.inr rfl
  | rule hR => exact False.elim hR

/-- Separation between rule admissibility/correctness and rule derivability: whenever `E` has two
distinct elements `a ≠ b`, there exists a unary inference rule over `E` that is both admissible in
and correct for `reflSystem E`, yet not derivable in `reflSystem E`. -/
theorem exists_admissible_not_derivable {E : Type u} {a b : E} (hab : a ≠ b) :
    ∃ R : Rule E 1,
      IsRuleAdmissible (reflSystem E) R ∧
      IsRuleCorrect (reflSystem E) R ∧
      ¬ IsRuleDerivable (reflSystem E) R := by
  let R : Rule E 1 := fun prems concl ↦ prems 0 = (a, b) ∧ concl = (b, a)
  have hcorr : IsRuleCorrect (reflSystem E) R := by
    intro prems concl ⟨hp0, _⟩ hprems
    have h0 := hprems 0
    rw [hp0, derivable_reflSystem_iff] at h0
    exact False.elim (hab h0)
  refine ⟨R, isRuleAdmissible_iff_isRuleCorrect.mpr hcorr, hcorr, ?_⟩
  intro hder
  obtain ⟨d⟩ := hder (fun _ ↦ (a, b)) (b, a) ⟨rfl, rfl⟩
  have hsub : Set.range (fun _ : Fin 1 ↦ (a, b)) ⊆ {(a, b)} := by
    rintro _ ⟨_, rfl⟩
    rfl
  rcases derivTree_reflSystem_single_asm a b (d.mono hsub) with hEq | hDiag
  · exact hab (congrArg Prod.fst hEq).symm
  · exact hab hDiag.symm

/-- Separation between rule admissibility/correctness and rule derivability over any nontrivial
carrier `E`. -/
theorem exists_admissible_not_derivable_of_nontrivial (E : Type u) [Nontrivial E] :
    ∃ R : Rule E 1,
      IsRuleAdmissible (reflSystem E) R ∧
      IsRuleCorrect (reflSystem E) R ∧
      ¬ IsRuleDerivable (reflSystem E) R := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact exists_admissible_not_derivable hab

end SeparationWitness

end PaperLib.ProofTheory.EquationalSystem
