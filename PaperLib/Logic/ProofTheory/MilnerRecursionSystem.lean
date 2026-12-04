module

public import PaperLib.Logic.ProofTheory.CoinductiveEquationalSystem
public import PaperLib.Logic.Bisimulation.RecursionCongruence

/-!
# Milner's Equational System for Regular Recursion Expressions

Formalizes Milner's equational proof system `milnerRecSystem` and its fixed-point-free subsystem
`milnerRecMinSystem` over `PaperLib.RecursionExpr.RecExpr A` inside the abstract equational
calculus framework of `PaperLib.ProofTheory.EquationalSystem`, proves soundness with respect to
open and closed strong bisimilarity (and generated finite charts), establishes derived laws, and
proves unguarded variable elimination into guarded normal forms.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProofTheory.EquationalSystem.recReflRule`,
  `PaperLib.ProofTheory.EquationalSystem.recSymmRule`,
  `PaperLib.ProofTheory.EquationalSystem.recTransRule`,
  `PaperLib.ProofTheory.EquationalSystem.recCxtRule`,
  `PaperLib.ProofTheory.EquationalSystem.recEqLogicRules`: equational-logic inference rules over
  `RecExpr A`.
- `PaperLib.ProofTheory.EquationalSystem.milnerRecAxioms`,
  `PaperLib.ProofTheory.EquationalSystem.milnerRecMinSystem`: ACI+0, unfolding, and unguarded
  loop elimination axioms and base equational calculus.
- `PaperLib.ProofTheory.EquationalSystem.recUniqueFixRule`,
  `PaperLib.ProofTheory.EquationalSystem.milnerRecSystem`: guarded unique fixed-point rule and
  Milner's full equational system for `RecExpr A`.

## Main results

- `PaperLib.ProofTheory.EquationalSystem.milnerRecMinSystem_isSoundFor_openBisim`,
  `PaperLib.ProofTheory.EquationalSystem.milnerRecSystem_isSoundFor_openBisim`,
  `PaperLib.ProofTheory.EquationalSystem.closedBisim_of_derivable_milnerRecSystem`,
  `PaperLib.ProofTheory.EquationalSystem.chartOf_labeledBisimilar_of_derivable_milnerRecSystem`:
  soundness for open and closed strong bisimilarity and chart bisimilarity.
- `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecMinSystem_nil_sum`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecMinSystem_mu_var_zero`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecSystem_usp1`: derived laws.
- `PaperLib.ProofTheory.EquationalSystem.exists_isGuarded_derivable_milnerRecMinSystem`,
  `PaperLib.ProofTheory.EquationalSystem.exists_isGuarded_derivable_milnerRecSystem`:
  elimination of unguarded recursion into guarded normal forms.

## References

* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Robin Milner, *Communication and Concurrency*, Prentice Hall, 1989, ISBN `978-0-13-115007-2`.
-/

public section

namespace PaperLib

universe u

namespace ProofTheory.EquationalSystem

open RecursionExpr

section RulesAndSystems

/-- The `0`-premise reflexivity rule of equational logic over `RecExpr A`. -/
def recReflRule (A : Type u) : Rule (RecExpr A) 0 :=
  fun _ concl ↦ ∃ e : RecExpr A, concl = (e, e)

lemma recReflRule_def (A : Type u) :
    recReflRule A = fun _ concl ↦ ∃ e : RecExpr A, concl = (e, e) := by rfl

lemma recReflRule_iff {A : Type u}
    (prems : Fin 0 → RecExpr A × RecExpr A) (concl : RecExpr A × RecExpr A) :
    recReflRule A prems concl ↔ ∃ e : RecExpr A, concl = (e, e) := by rfl

/-- The `1`-premise symmetry rule of equational logic over `RecExpr A`. -/
def recSymmRule (A : Type u) : Rule (RecExpr A) 1 :=
  fun prems concl ↦ ∃ e₁ e₂ : RecExpr A, prems 0 = (e₁, e₂) ∧ concl = (e₂, e₁)

lemma recSymmRule_def (A : Type u) :
    recSymmRule A =
      fun prems concl ↦ ∃ e₁ e₂ : RecExpr A, prems 0 = (e₁, e₂) ∧ concl = (e₂, e₁) := by rfl

lemma recSymmRule_iff {A : Type u}
    (prems : Fin 1 → RecExpr A × RecExpr A) (concl : RecExpr A × RecExpr A) :
    recSymmRule A prems concl ↔
      ∃ e₁ e₂ : RecExpr A, prems 0 = (e₁, e₂) ∧ concl = (e₂, e₁) := by rfl

/-- The `2`-premise transitivity rule of equational logic over `RecExpr A`. -/
def recTransRule (A : Type u) : Rule (RecExpr A) 2 :=
  fun prems concl ↦
    ∃ e₁ e₂ e₃ : RecExpr A,
      prems 0 = (e₁, e₂) ∧ prems 1 = (e₂, e₃) ∧ concl = (e₁, e₃)

lemma recTransRule_def (A : Type u) :
    recTransRule A =
      fun prems concl ↦
        ∃ e₁ e₂ e₃ : RecExpr A,
          prems 0 = (e₁, e₂) ∧ prems 1 = (e₂, e₃) ∧ concl = (e₁, e₃) := by rfl

lemma recTransRule_iff {A : Type u}
    (prems : Fin 2 → RecExpr A × RecExpr A) (concl : RecExpr A × RecExpr A) :
    recTransRule A prems concl ↔
      ∃ e₁ e₂ e₃ : RecExpr A,
        prems 0 = (e₁, e₂) ∧ prems 1 = (e₂, e₃) ∧ concl = (e₁, e₃) := by rfl

/-- The `1`-premise context congruence rule of equational logic over `RecExpr A`. -/
def recCxtRule (A : Type u) : Rule (RecExpr A) 1 :=
  fun prems concl ↦
    ∃ (c : RecContext A) (e₁ e₂ : RecExpr A),
      prems 0 = (e₁, e₂) ∧ concl = (c.plug e₁, c.plug e₂)

lemma recCxtRule_def (A : Type u) :
    recCxtRule A =
      fun prems concl ↦
        ∃ (c : RecContext A) (e₁ e₂ : RecExpr A),
          prems 0 = (e₁, e₂) ∧ concl = (c.plug e₁, c.plug e₂) := by rfl

lemma recCxtRule_iff {A : Type u}
    (prems : Fin 1 → RecExpr A × RecExpr A) (concl : RecExpr A × RecExpr A) :
    recCxtRule A prems concl ↔
      ∃ (c : RecContext A) (e₁ e₂ : RecExpr A),
        prems 0 = (e₁, e₂) ∧ concl = (c.plug e₁, c.plug e₂) := by rfl

/-- The standard equational-logic inference rules (reflexivity, symmetry, transitivity, and
context congruence) over `RecExpr A`. -/
def recEqLogicRules (A : Type u) : Set ((n : ℕ) × Rule (RecExpr A) n) :=
  { ⟨0, recReflRule A⟩, ⟨1, recSymmRule A⟩, ⟨2, recTransRule A⟩, ⟨1, recCxtRule A⟩ }

lemma recEqLogicRules_def (A : Type u) :
    recEqLogicRules A =
      { ⟨0, recReflRule A⟩, ⟨1, recSymmRule A⟩, ⟨2, recTransRule A⟩, ⟨1, recCxtRule A⟩ } := by rfl

@[simp] lemma mem_recEqLogicRules_iff {A : Type u}
    (r : (n : ℕ) × Rule (RecExpr A) n) :
    r ∈ recEqLogicRules A ↔
      r = ⟨0, recReflRule A⟩ ∨ r = ⟨1, recSymmRule A⟩ ∨
      r = ⟨2, recTransRule A⟩ ∨ r = ⟨1, recCxtRule A⟩ := by
  simp [recEqLogicRules_def]

/-- Milner's six equational axiom schemes for regular recursion process expressions:
associativity, commutativity, idempotence, zero identity, `μ`-unfolding, and unguarded loop
elimination. -/
def milnerRecAxioms (A : Type u) : Set (RecExpr A × RecExpr A) :=
  { φ |
    (∃ e₁ e₂ e₃ : RecExpr A, φ = (.sum (.sum e₁ e₂) e₃, .sum e₁ (.sum e₂ e₃))) ∨
    (∃ e₁ e₂ : RecExpr A, φ = (.sum e₁ e₂, .sum e₂ e₁)) ∨
    (∃ e : RecExpr A, φ = (.sum e e, e)) ∨
    (∃ e : RecExpr A, φ = (.sum e .nil, e)) ∨
    (∃ e : RecExpr A, φ = (.mu e, e.subst0 (.mu e))) ∨
    (∃ e : RecExpr A, φ = (.mu (.sum (.var 0) e), .mu e)) }

lemma milnerRecAxioms_def (A : Type u) :
    milnerRecAxioms A =
      { φ |
        (∃ e₁ e₂ e₃ : RecExpr A, φ = (.sum (.sum e₁ e₂) e₃, .sum e₁ (.sum e₂ e₃))) ∨
        (∃ e₁ e₂ : RecExpr A, φ = (.sum e₁ e₂, .sum e₂ e₁)) ∨
        (∃ e : RecExpr A, φ = (.sum e e, e)) ∨
        (∃ e : RecExpr A, φ = (.sum e .nil, e)) ∨
        (∃ e : RecExpr A, φ = (.mu e, e.subst0 (.mu e))) ∨
        (∃ e : RecExpr A, φ = (.mu (.sum (.var 0) e), .mu e)) } := by rfl

lemma mem_milnerRecAxioms_iff {A : Type u} (φ : RecExpr A × RecExpr A) :
    φ ∈ milnerRecAxioms A ↔
      (∃ e₁ e₂ e₃ : RecExpr A, φ = (.sum (.sum e₁ e₂) e₃, .sum e₁ (.sum e₂ e₃))) ∨
      (∃ e₁ e₂ : RecExpr A, φ = (.sum e₁ e₂, .sum e₂ e₁)) ∨
      (∃ e : RecExpr A, φ = (.sum e e, e)) ∨
      (∃ e : RecExpr A, φ = (.sum e .nil, e)) ∨
      (∃ e : RecExpr A, φ = (.mu e, e.subst0 (.mu e))) ∨
      (∃ e : RecExpr A, φ = (.mu (.sum (.var 0) e), .mu e)) := by rfl

/-- The `1`-premise guarded unique fixed-point rule `recUniqueFixRule`: from `F = E[F / X₀]`
with `E.IsGuardedAt 0`, conclude `F = μ. E`. -/
def recUniqueFixRule (A : Type u) : Rule (RecExpr A) 1 :=
  fun prems concl ↦
    ∃ E F : RecExpr A, E.IsGuardedAt 0 ∧ prems 0 = (F, E.subst0 F) ∧ concl = (F, .mu E)

lemma recUniqueFixRule_def (A : Type u) :
    recUniqueFixRule A =
      fun prems concl ↦
        ∃ E F : RecExpr A, E.IsGuardedAt 0 ∧ prems 0 = (F, E.subst0 F) ∧ concl = (F, .mu E) := by
  rfl

lemma recUniqueFixRule_iff {A : Type u}
    (prems : Fin 1 → RecExpr A × RecExpr A) (concl : RecExpr A × RecExpr A) :
    recUniqueFixRule A prems concl ↔
      ∃ E F : RecExpr A, E.IsGuardedAt 0 ∧ prems 0 = (F, E.subst0 F) ∧ concl = (F, .mu E) := by
  rfl

/-- Milner's base equational proof system for regular recursion expressions (without the guarded
unique fixed-point rule). -/
def milnerRecMinSystem (A : Type u) : EquationalCalculus (RecExpr A) where
  axioms := milnerRecAxioms A
  rules := recEqLogicRules A

lemma milnerRecMinSystem_def (A : Type u) :
    milnerRecMinSystem A = ⟨milnerRecAxioms A, recEqLogicRules A⟩ := by rfl

@[simp] lemma milnerRecMinSystem_axioms (A : Type u) :
    (milnerRecMinSystem A).axioms = milnerRecAxioms A := by rfl

@[simp] lemma milnerRecMinSystem_rules (A : Type u) :
    (milnerRecMinSystem A).rules = recEqLogicRules A := by rfl

/-- Milner's full equational proof system for regular recursion expressions, adjoining the guarded
unique fixed-point rule `recUniqueFixRule`. -/
def milnerRecSystem (A : Type u) : EquationalCalculus (RecExpr A) :=
  (milnerRecMinSystem A).addRule (recUniqueFixRule A)

lemma milnerRecSystem_def (A : Type u) :
    milnerRecSystem A = (milnerRecMinSystem A).addRule (recUniqueFixRule A) := by rfl

@[simp] lemma milnerRecSystem_axioms (A : Type u) :
    (milnerRecSystem A).axioms = milnerRecAxioms A := by rfl

@[simp] lemma milnerRecSystem_rules (A : Type u) :
    (milnerRecSystem A).rules = insert ⟨1, recUniqueFixRule A⟩ (recEqLogicRules A) := by rfl

theorem milnerRecMinSystem_isSubsystem_milnerRecSystem (A : Type u) :
    IsSubsystem (milnerRecMinSystem A) (milnerRecSystem A) :=
  isSubsystem_addRule (milnerRecMinSystem A) (recUniqueFixRule A)

end RulesAndSystems

section Soundness

theorem milnerRecMinSystem_isSoundFor_openBisim (A : Type u) :
    IsSoundFor (milnerRecMinSystem A) OpenBisim := by
  refine isSoundFor_of_axioms_rules ?_ ?_
  · rintro ⟨p, q⟩ hp
    change (p, q) ∈ milnerRecAxioms A at hp
    rw [mem_milnerRecAxioms_iff] at hp
    rcases hp with
      ⟨e₁, e₂, e₃, hEq⟩ | ⟨e₁, e₂, hEq⟩ | ⟨e, hEq⟩ | ⟨e, hEq⟩ | ⟨e, hEq⟩ | ⟨e, hEq⟩
    · injection hEq with hp hq; rw [hp, hq]; exact openBisim_sum_assoc e₁ e₂ e₃
    · injection hEq with hp hq; rw [hp, hq]; exact openBisim_sum_comm e₁ e₂
    · injection hEq with hp hq; rw [hp, hq]; exact openBisim_sum_idem e
    · injection hEq with hp hq; rw [hp, hq]; exact openBisim_sum_nil e
    · injection hEq with hp hq; rw [hp, hq]; exact openBisim_mu_unfold e
    · injection hEq with hp hq; rw [hp, hq]; exact openBisim_mu_sum_var_zero e
  · rintro ⟨n, R⟩ hr prems ⟨p, q⟩ hrule hprems
    change ⟨n, R⟩ ∈ recEqLogicRules A at hr
    rw [mem_recEqLogicRules_iff] at hr
    rcases hr with hr | hr | hr | hr
    · cases hr
      rcases (recReflRule_iff prems (p, q)).mp hrule with ⟨e, hEq⟩
      injection hEq with hp hq; rw [hp, hq]
    · cases hr
      rcases (recSymmRule_iff prems (p, q)).mp hrule with ⟨e₁, e₂, h0, hEq⟩
      have hbis : OpenBisim e₁ e₂ := by simpa [h0] using hprems 0
      injection hEq with hp hq; rw [hp, hq]
      exact hbis.symm
    · cases hr
      rcases (recTransRule_iff prems (p, q)).mp hrule with ⟨e₁, e₂, e₃, h0, h1, hEq⟩
      have h12 : OpenBisim e₁ e₂ := by simpa [h0] using hprems 0
      have h23 : OpenBisim e₂ e₃ := by simpa [h1] using hprems 1
      injection hEq with hp hq; rw [hp, hq]
      exact h12.trans h23
    · cases hr
      rcases (recCxtRule_iff prems (p, q)).mp hrule with ⟨c, e₁, e₂, h0, hEq⟩
      have hbis : OpenBisim e₁ e₂ := by simpa [h0] using hprems 0
      injection hEq with hp hq; rw [hp, hq]
      exact OpenBisim.plug c hbis

theorem milnerRecSystem_isSoundFor_openBisim (A : Type u) :
    IsSoundFor (milnerRecSystem A) OpenBisim := by
  refine isSoundFor_of_axioms_rules ?_ ?_
  · intro φ hφ
    exact isSoundFor_iff.mp (milnerRecMinSystem_isSoundFor_openBisim A) φ.1 φ.2 (Derivable.ax hφ)
  · rintro ⟨n, R⟩ hr prems ⟨p, q⟩ hrule hprems
    change ⟨n, R⟩ ∈ insert ⟨1, recUniqueFixRule A⟩ (recEqLogicRules A) at hr
    rw [Set.mem_insert_iff] at hr
    rcases hr with hr | hr
    · cases hr
      rcases (recUniqueFixRule_iff prems (p, q)).mp hrule with ⟨E, F, hE, h0, hEq⟩
      have hF : OpenBisim F (E.subst0 F) := by simpa [h0] using hprems 0
      injection hEq with hp hq; rw [hp, hq]
      exact openBisim_unique_fix_of_isGuardedAt hE hF
    · rw [mem_recEqLogicRules_iff] at hr
      rcases hr with hr | hr | hr | hr
      · cases hr
        rcases (recReflRule_iff prems (p, q)).mp hrule with ⟨e, hEq⟩
        injection hEq with hp hq; rw [hp, hq]
      · cases hr
        rcases (recSymmRule_iff prems (p, q)).mp hrule with ⟨e₁, e₂, h0, hEq⟩
        have hbis : OpenBisim e₁ e₂ := by simpa [h0] using hprems 0
        injection hEq with hp hq; rw [hp, hq]
        exact hbis.symm
      · cases hr
        rcases (recTransRule_iff prems (p, q)).mp hrule with ⟨e₁, e₂, e₃, h0, h1, hEq⟩
        have h12 : OpenBisim e₁ e₂ := by simpa [h0] using hprems 0
        have h23 : OpenBisim e₂ e₃ := by simpa [h1] using hprems 1
        injection hEq with hp hq; rw [hp, hq]
        exact h12.trans h23
      · cases hr
        rcases (recCxtRule_iff prems (p, q)).mp hrule with ⟨c, e₁, e₂, h0, hEq⟩
        have hbis : OpenBisim e₁ e₂ := by simpa [h0] using hprems 0
        injection hEq with hp hq; rw [hp, hq]
        exact OpenBisim.plug c hbis

theorem closedBisim_of_derivable_milnerRecSystem {A : Type u} {e₁ e₂ : RecExpr A}
    (h₁ : e₁.IsClosed) (h₂ : e₂.IsClosed) (hder : Derivable (milnerRecSystem A) e₁ e₂) :
    ClosedBisim e₁ e₂ :=
  (openBisim_iff_closedBisim_of_isClosed h₁ h₂).mp
    (isSoundFor_iff.mp (milnerRecSystem_isSoundFor_openBisim A) e₁ e₂ hder)

theorem chartOf_labeledBisimilar_of_derivable_milnerRecSystem {A : Type u} {e₁ e₂ : RecExpr A}
    (h₁ : e₁.IsClosed) (h₂ : e₂.IsClosed) (hder : Derivable (milnerRecSystem A) e₁ e₂) :
    SetRel.LabeledBisimilar (chartOf e₁).trans (chartOf e₁).start
      (chartOf e₂).trans (chartOf e₂).start :=
  closedBisim_iff_chartOf_labeledBisimilar.mp
    (closedBisim_of_derivable_milnerRecSystem h₁ h₂ hder)

end Soundness

section DerivedLaws

private lemma deriv_min_refl {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) e e :=
  Derivable.rule (R := recReflRule A) (prems := Fin.elim0) (by simp) ⟨e, rfl⟩
    (fun i ↦ Fin.elim0 i)

private lemma deriv_min_symm {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) :
    Derivable (milnerRecMinSystem A) e₂ e₁ :=
  Derivable.rule (R := recSymmRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ⟨e₁, e₂, rfl, rfl⟩ (fun _ ↦ h)

private lemma deriv_min_trans {A : Type u} {e₁ e₂ e₃ : RecExpr A}
    (h₁ : Derivable (milnerRecMinSystem A) e₁ e₂)
    (h₂ : Derivable (milnerRecMinSystem A) e₂ e₃) :
    Derivable (milnerRecMinSystem A) e₁ e₃ :=
  Derivable.rule (R := recTransRule A) (by simp)
    (prems := fun i ↦ match i with | ⟨0, _⟩ => (e₁, e₂) | ⟨1, _⟩ => (e₂, e₃))
    ⟨e₁, e₂, e₃, rfl, rfl, rfl⟩
    (fun i ↦ match i with | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂)

private lemma deriv_min_cxt {A : Type u} (c : RecContext A) {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) :
    Derivable (milnerRecMinSystem A) (c.plug e₁) (c.plug e₂) :=
  Derivable.rule (R := recCxtRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ⟨c, e₁, e₂, rfl, rfl⟩ (fun _ ↦ h)

private lemma deriv_min_sum_assoc {A : Type u} (e₁ e₂ e₃ : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum (.sum e₁ e₂) e₃) (.sum e₁ (.sum e₂ e₃)) :=
  Derivable.ax (Or.inl ⟨e₁, e₂, e₃, rfl⟩)

private lemma deriv_min_sum_comm {A : Type u} (e₁ e₂ : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum e₁ e₂) (.sum e₂ e₁) :=
  Derivable.ax (Or.inr (Or.inl ⟨e₁, e₂, rfl⟩))

private lemma deriv_min_sum_idem {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum e e) e :=
  Derivable.ax (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))

private lemma deriv_min_sum_nil {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum e .nil) e :=
  Derivable.ax (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))))

private lemma deriv_min_mu_unfold {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.mu e) (e.subst0 (.mu e)) :=
  Derivable.ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))))

private lemma deriv_min_mu_sum_var_zero {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.mu (.sum (.var 0) e)) (.mu e) :=
  Derivable.ax (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))))

private lemma deriv_min_sum_congr {A : Type u} {e₁ e₂ f₁ f₂ : RecExpr A}
    (he : Derivable (milnerRecMinSystem A) e₁ e₂)
    (hf : Derivable (milnerRecMinSystem A) f₁ f₂) :
    Derivable (milnerRecMinSystem A) (.sum e₁ f₁) (.sum e₂ f₂) :=
  deriv_min_trans (deriv_min_cxt (.sumL .hole f₁) he) (deriv_min_cxt (.sumR e₂ .hole) hf)

theorem derivable_milnerRecMinSystem_nil_sum {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum .nil e) e :=
  deriv_min_trans (deriv_min_sum_comm .nil e) (deriv_min_sum_nil e)

theorem derivable_milnerRecMinSystem_mu_var_zero {A : Type u} :
    Derivable (milnerRecMinSystem A) (RecExpr.mu (.var 0) : RecExpr A) .nil := by
  have h1 : Derivable (milnerRecMinSystem A) (RecExpr.mu (.var 0) : RecExpr A)
      (.mu (.sum (.var 0) .nil)) :=
    deriv_min_cxt (.mu .hole) (deriv_min_symm (deriv_min_sum_nil (.var 0)))
  have h2 : Derivable (milnerRecMinSystem A) (RecExpr.mu (.sum (.var 0) .nil) : RecExpr A)
      (.mu .nil) :=
    deriv_min_mu_sum_var_zero .nil
  have h3 : Derivable (milnerRecMinSystem A) (RecExpr.mu (.nil : RecExpr A)) .nil := by
    simpa [RecExpr.subst0_nil] using deriv_min_mu_unfold (RecExpr.nil : RecExpr A)
  exact deriv_min_trans h1 (deriv_min_trans h2 h3)

theorem derivable_milnerRecSystem_usp1 {A : Type u} {E F₁ F₂ : RecExpr A}
    (hE : E.IsGuardedAt 0)
    (h₁ : Derivable (milnerRecSystem A) F₁ (E.subst0 F₁))
    (h₂ : Derivable (milnerRecSystem A) F₂ (E.subst0 F₂)) :
    Derivable (milnerRecSystem A) F₁ F₂ := by
  have hf₁ : Derivable (milnerRecSystem A) F₁ (.mu E) :=
    Derivable.rule (R := recUniqueFixRule A) (prems := fun _ ↦ (F₁, E.subst0 F₁))
      (by simp) ⟨E, F₁, hE, rfl, rfl⟩ (fun _ ↦ h₁)
  have hf₂ : Derivable (milnerRecSystem A) F₂ (.mu E) :=
    Derivable.rule (R := recUniqueFixRule A) (prems := fun _ ↦ (F₂, E.subst0 F₂))
      (by simp) ⟨E, F₂, hE, rfl, rfl⟩ (fun _ ↦ h₂)
  have hf₂symm : Derivable (milnerRecSystem A) (.mu E) F₂ :=
    Derivable.rule (R := recSymmRule A) (prems := fun _ ↦ (F₂, .mu E))
      (by simp) ⟨F₂, .mu E, rfl, rfl⟩ (fun _ ↦ hf₂)
  exact Derivable.rule (R := recTransRule A) (by simp)
    (prems := fun i ↦ match i with | ⟨0, _⟩ => (F₁, .mu E) | ⟨1, _⟩ => (.mu E, F₂))
    ⟨F₁, .mu E, F₂, rfl, rfl, rfl⟩
    (fun i ↦ match i with | ⟨0, _⟩ => hf₁ | ⟨1, _⟩ => hf₂symm)

end DerivedLaws

section GuardedNormalForm

private lemma deriv_min_sum_left_absorb {A : Type u} (a b : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum a (.sum a b)) (.sum a b) :=
  deriv_min_trans (deriv_min_symm (deriv_min_sum_assoc a a b))
    (deriv_min_cxt (.sumL .hole b) (deriv_min_sum_idem a))

private lemma deriv_min_sum_right_absorb {A : Type u} (a b : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.sum (.sum a b) a) (.sum a b) := by
  have h1 := deriv_min_sum_assoc a b a
  have h2 := deriv_min_cxt (.sumR a .hole) (deriv_min_sum_comm b a)
  have h3 := deriv_min_symm (deriv_min_sum_assoc a a b)
  have h4 := deriv_min_cxt (.sumL .hole b) (deriv_min_sum_idem a)
  exact deriv_min_trans h1 (deriv_min_trans h2 (deriv_min_trans h3 h4))

private lemma deriv_min_sum_var0_pair {A : Type u} (a b : RecExpr A) :
    Derivable (milnerRecMinSystem A)
      (.sum (.sum (.var 0) a) (.sum (.var 0) b)) (.sum (.var 0) (.sum a b)) := by
  have h1 := deriv_min_sum_assoc (.var 0) a (.sum (.var 0) b)
  have h2 := deriv_min_cxt (.sumR (.var 0) .hole)
    (deriv_min_symm (deriv_min_sum_assoc a (.var 0) b))
  have h3 := deriv_min_cxt (.sumR (.var 0) .hole)
    (deriv_min_cxt (.sumL .hole b) (deriv_min_sum_comm a (.var 0)))
  have h4 := deriv_min_cxt (.sumR (.var 0) .hole) (deriv_min_sum_assoc (.var 0) a b)
  have h5 := deriv_min_symm (deriv_min_sum_assoc (.var 0) (.var 0) (.sum a b))
  have h6 := deriv_min_cxt (.sumL .hole (.sum a b)) (deriv_min_sum_idem (.var 0))
  exact deriv_min_trans h1 (deriv_min_trans h2
    (deriv_min_trans h3 (deriv_min_trans h4 (deriv_min_trans h5 h6))))

private def GuardedDecomp {A : Type u} (e : RecExpr A) : Prop :=
  (∃ e' : RecExpr A, e'.IsGuarded ∧ e'.IsGuardedAt 0 ∧ Derivable (milnerRecMinSystem A) e e') ∨
  (∃ e' : RecExpr A,
    e'.IsGuarded ∧ e'.IsGuardedAt 0 ∧ Derivable (milnerRecMinSystem A) e (.sum (.var 0) e')) ∨
  Derivable (milnerRecMinSystem A) e (.var 0)

private lemma guardedDecomp_sum {A : Type u} {e₁ e₂ : RecExpr A}
    (h₁ : GuardedDecomp e₁) (h₂ : GuardedDecomp e₂) : GuardedDecomp (.sum e₁ e₂) := by
  rcases h₁ with ⟨g₁, hg₁, hg₁0, hd₁⟩ | ⟨g₁, hg₁, hg₁0, hd₁⟩ | hd₁
  · rcases h₂ with ⟨g₂, hg₂, hg₂0, hd₂⟩ | ⟨g₂, hg₂, hg₂0, hd₂⟩ | hd₂
    · refine Or.inl ⟨.sum g₁ g₂, ⟨hg₁, hg₂⟩, ⟨hg₁0, hg₂0⟩, deriv_min_sum_congr hd₁ hd₂⟩
    · refine Or.inr (Or.inl ⟨.sum g₁ g₂, ⟨hg₁, hg₂⟩, ⟨hg₁0, hg₂0⟩, ?_⟩)
      have hc := deriv_min_sum_congr hd₁ hd₂
      have hs1 := deriv_min_symm (deriv_min_sum_assoc g₁ (.var 0) g₂)
      have hs2 := deriv_min_cxt (.sumL .hole g₂) (deriv_min_sum_comm g₁ (.var 0))
      have hs3 := deriv_min_sum_assoc (.var 0) g₁ g₂
      exact deriv_min_trans hc (deriv_min_trans hs1 (deriv_min_trans hs2 hs3))
    · refine Or.inr (Or.inl ⟨g₁, hg₁, hg₁0, ?_⟩)
      exact deriv_min_trans (deriv_min_sum_congr hd₁ hd₂) (deriv_min_sum_comm g₁ (.var 0))
  · rcases h₂ with ⟨g₂, hg₂, hg₂0, hd₂⟩ | ⟨g₂, hg₂, hg₂0, hd₂⟩ | hd₂
    · refine Or.inr (Or.inl ⟨.sum g₁ g₂, ⟨hg₁, hg₂⟩, ⟨hg₁0, hg₂0⟩, ?_⟩)
      exact deriv_min_trans (deriv_min_sum_congr hd₁ hd₂) (deriv_min_sum_assoc (.var 0) g₁ g₂)
    · refine Or.inr (Or.inl ⟨.sum g₁ g₂, ⟨hg₁, hg₂⟩, ⟨hg₁0, hg₂0⟩, ?_⟩)
      exact deriv_min_trans (deriv_min_sum_congr hd₁ hd₂) (deriv_min_sum_var0_pair g₁ g₂)
    · refine Or.inr (Or.inl ⟨g₁, hg₁, hg₁0, ?_⟩)
      exact deriv_min_trans (deriv_min_sum_congr hd₁ hd₂) (deriv_min_sum_right_absorb (.var 0) g₁)
  · rcases h₂ with ⟨g₂, hg₂, hg₂0, hd₂⟩ | ⟨g₂, hg₂, hg₂0, hd₂⟩ | hd₂
    · refine Or.inr (Or.inl ⟨g₂, hg₂, hg₂0, deriv_min_sum_congr hd₁ hd₂⟩)
    · refine Or.inr (Or.inl ⟨g₂, hg₂, hg₂0, ?_⟩)
      exact deriv_min_trans (deriv_min_sum_congr hd₁ hd₂) (deriv_min_sum_left_absorb (.var 0) g₂)
    · refine Or.inr (Or.inr ?_)
      exact deriv_min_trans (deriv_min_sum_congr hd₁ hd₂) (deriv_min_sum_idem (.var 0))

private lemma prod_lex_of_le_lt {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) := by
  rcases Nat.lt_or_eq_of_le ha with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hb

private theorem guardedDecomp_of_isGuarded {A : Type u} :
    ∀ e : RecExpr A, e.IsGuarded → GuardedDecomp e
  | .nil, _ => Or.inl ⟨.nil, trivial, trivial, deriv_min_refl .nil⟩
  | .var 0, _ => Or.inr (Or.inr (deriv_min_refl (.var 0)))
  | .var (k + 1), _ =>
    Or.inl ⟨.var (k + 1), trivial, Nat.succ_ne_zero k, deriv_min_refl (.var (k + 1))⟩
  | .pre a body, h =>
    Or.inl ⟨.pre a body, h, trivial, deriv_min_refl (.pre a body)⟩
  | .sum e₁ e₂, ⟨h₁, h₂⟩ =>
    guardedDecomp_sum (guardedDecomp_of_isGuarded e₁ h₁) (guardedDecomp_of_isGuarded e₂ h₂)
  | .mu body, ⟨hbody0, hbodyG⟩ => by
    let U := body.subst0 (.mu body)
    have hUG : U.IsGuarded :=
      RecExpr.isGuarded_subst0 ((RecExpr.isGuarded_mu body).mpr ⟨hbody0, hbodyG⟩) hbodyG
    have hlt : U.headHeight < (RecExpr.mu body).headHeight :=
      RecExpr.headHeight_subst0_mu_lt hbody0
    have hdecomp : GuardedDecomp U := guardedDecomp_of_isGuarded U hUG
    have hunfold := deriv_min_mu_unfold body
    rcases hdecomp with ⟨g, hg, hg0, hd⟩ | ⟨g, hg, hg0, hd⟩ | hd
    · exact Or.inl ⟨g, hg, hg0, deriv_min_trans hunfold hd⟩
    · exact Or.inr (Or.inl ⟨g, hg, hg0, deriv_min_trans hunfold hd⟩)
    · exact Or.inr (Or.inr (deriv_min_trans hunfold hd))
termination_by e _ => (e.headHeight, e.size)
decreasing_by
  · exact prod_lex_of_le_lt (by rw [RecExpr.headHeight_sum]; exact Nat.le_max_left _ _)
      (by rw [RecExpr.size_sum]; omega)
  · exact prod_lex_of_le_lt (by rw [RecExpr.headHeight_sum]; exact Nat.le_max_right _ _)
      (by rw [RecExpr.size_sum]; omega)
  · exact Prod.Lex.left _ _ hlt

theorem exists_isGuarded_derivable_milnerRecMinSystem {A : Type u} (e : RecExpr A) :
    ∃ g : RecExpr A, g.IsGuarded ∧ Derivable (milnerRecMinSystem A) e g := by
  induction e with
  | nil => exact ⟨.nil, trivial, deriv_min_refl .nil⟩
  | var k => exact ⟨.var k, trivial, deriv_min_refl (.var k)⟩
  | pre a body ih =>
    obtain ⟨g, hg, hd⟩ := ih
    exact ⟨.pre a g, hg, deriv_min_cxt (.pre a .hole) hd⟩
  | sum e₁ e₂ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, hd₁⟩ := ih₁
    obtain ⟨g₂, hg₂, hd₂⟩ := ih₂
    exact ⟨.sum g₁ g₂, ⟨hg₁, hg₂⟩, deriv_min_sum_congr hd₁ hd₂⟩
  | mu body ih =>
    obtain ⟨g₁, hg₁, hd₁⟩ := ih
    have hmu₁ : Derivable (milnerRecMinSystem A) (.mu body) (.mu g₁) :=
      deriv_min_cxt (.mu .hole) hd₁
    rcases guardedDecomp_of_isGuarded g₁ hg₁ with
      ⟨g', hg', hg'0, hd'⟩ | ⟨g', hg', hg'0, hd'⟩ | hd'
    · refine ⟨.mu g', ⟨hg'0, hg'⟩, ?_⟩
      exact deriv_min_trans hmu₁ (deriv_min_cxt (.mu .hole) hd')
    · refine ⟨.mu g', ⟨hg'0, hg'⟩, ?_⟩
      have h2 := deriv_min_cxt (.mu .hole) hd'
      have h3 := deriv_min_mu_sum_var_zero g'
      exact deriv_min_trans hmu₁ (deriv_min_trans h2 h3)
    · refine ⟨.nil, trivial, ?_⟩
      have h2 := deriv_min_cxt (.mu .hole) hd'
      exact deriv_min_trans hmu₁ (deriv_min_trans h2 derivable_milnerRecMinSystem_mu_var_zero)

theorem exists_isGuarded_derivable_milnerRecSystem {A : Type u} (e : RecExpr A) :
    ∃ g : RecExpr A, g.IsGuarded ∧ Derivable (milnerRecSystem A) e g := by
  obtain ⟨g, hg, hd⟩ := exists_isGuarded_derivable_milnerRecMinSystem e
  exact ⟨g, hg, hd.lift_subsystem (milnerRecMinSystem_isSubsystem_milnerRecSystem A)⟩

end GuardedNormalForm

section Witnesses

private theorem exists_nontrivial_milnerRecSystem_derivable_and_nonderivable :
    ∃ (e₁ e₂ e₃ : RecExpr Bool),
      e₁ ≠ e₂ ∧
      Derivable (milnerRecSystem Bool) e₁ e₂ ∧
      ¬ Derivable (milnerRecSystem Bool) e₃ e₂ := by
  refine ⟨.mu (.var 0), .nil, .sum (.pre true .nil) (.pre false .nil), ?_, ?_, ?_⟩
  · intro h; cases h
  · exact derivable_milnerRecMinSystem_mu_var_zero.lift_subsystem
      (milnerRecMinSystem_isSubsystem_milnerRecSystem Bool)
  · intro h
    have hbis : ClosedBisim (.sum (.pre true (.nil : RecExpr Bool)) (.pre false .nil)) .nil :=
      closedBisim_of_derivable_milnerRecSystem ⟨trivial, trivial⟩ trivial h
    obtain ⟨e', he', _⟩ := hbis.step (Step.sumL (Step.pre true .nil))
    exact not_step_nil true e' he'

end Witnesses

end ProofTheory.EquationalSystem

end PaperLib
