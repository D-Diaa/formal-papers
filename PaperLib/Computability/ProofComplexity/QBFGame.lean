module

public import PaperLib.Computability.ProofComplexity.QBF
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

/-!
# Prenex QBF Game Semantics, Winning Strategies, and Binary Encoding

This module formalizes the two-player evaluation game semantics for prenex quantified Boolean
formulas (`PaperLib.ProofComplexity.QCNF.IsTrue`, `PaperLib.ProofComplexity.QCNF.IsFalse`,
`ProofComplexity.FQBF`), universal (`Herbrand`) and existential (`Skolem`) winning strategies
(`ProofComplexity.IsForallStrategy`, `ProofComplexity.IsExistentialStrategy`), the game-theoretic
duality characterization `PaperLib.ProofComplexity.QCNF.isFalse_iff_exists_forallStrategy`, the set
`ProofComplexity.UNSAT` of unsatisfiable propositional CNFs, and an injective canonical binary
encoding `ProofComplexity.encodeQCNF : QCNF → List Bool`, under standard Lean axioms.

## Main declarations

- `PaperLib.ProofComplexity.QCNF.evalFrom`: semantic evaluation of a `QCNF` relative to a total
  Boolean assignment `σ : Fin Φ.numVars → Bool` starting from quantifier block index `b : ℕ`.
- `PaperLib.ProofComplexity.QCNF.IsTrue`, `PaperLib.ProofComplexity.QCNF.IsFalse`,
  `ProofComplexity.FQBF`: truth, falsity, and the language of false prenex QCNFs.
- `ProofComplexity.IsForallStrategy`, `ProofComplexity.IsExistentialStrategy`: Herbrand and Skolem
  winning strategies following the quantifier prefix block-by-block.
- `PaperLib.ProofComplexity.QCNF.isTrue_of_exists_existentialStrategy`,
  `PaperLib.ProofComplexity.QCNF.isFalse_iff_exists_forallStrategy`: strategy characterizations of
  true and false prenex QCNFs.
- `ProofComplexity.UNSAT`: the language of unsatisfiable propositional CNFs `(n : ℕ) × CNF n`.
- `ProofComplexity.encodeQCNF`, `ProofComplexity.encodeQCNF_injective`: injective binary list
  encoding of prenex QCNFs via `Computability.encodeBinaryNatList`.
-/

public section

open BooleanFunction PaperLib.ProofComplexity

/-! ### 1. Quantifier-Block Game Semantics (`QCNF.IsTrue`, `QCNF.IsFalse`, `FQBF`) -/

namespace PaperLib.ProofComplexity

namespace QCNF

/-- Semantic evaluation of `Φ.matrix` relative to total assignment `σ` starting from block `b`:
existential blocks choose a Boolean assignment to variables of block `b`, and universal blocks
quantify over all Boolean assignments to variables of block `b`. -/
@[expose] noncomputable def evalFrom (Φ : QCNF) (σ : Fin Φ.numVars → Bool) (b : ℕ) : Prop :=
  if hb : b < Φ.qprefix.numBlocks then
    match Φ.qprefix.blockQuant ⟨b, hb⟩ with
    | .exists => ∃ τ : Fin Φ.numVars → Bool,
        evalFrom Φ (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ v) (b + 1)
    | .forall => ∀ τ : Fin Φ.numVars → Bool,
        evalFrom Φ (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ v) (b + 1)
  else
    Φ.matrix.Satisfies σ
termination_by Φ.qprefix.numBlocks - b
decreasing_by
  all_goals omega

/-- Definitional unfolding of `PaperLib.ProofComplexity.QCNF.evalFrom`. -/
theorem evalFrom_def (Φ : QCNF) (σ : Fin Φ.numVars → Bool) (b : ℕ) :
    Φ.evalFrom σ b =
      (if hb : b < Φ.qprefix.numBlocks then
        match Φ.qprefix.blockQuant ⟨b, hb⟩ with
        | .exists => ∃ τ : Fin Φ.numVars → Bool,
            evalFrom Φ (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ v) (b + 1)
        | .forall => ∀ τ : Fin Φ.numVars → Bool,
            evalFrom Φ (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ v) (b + 1)
      else
        Φ.matrix.Satisfies σ) := by
  conv_lhs => unfold evalFrom

/-- Base case: `evalFrom` at or past `Φ.qprefix.numBlocks` reduces to matrix satisfaction. -/
@[simp, grind =] theorem evalFrom_ge (Φ : QCNF) (σ : Fin Φ.numVars → Bool) {b : ℕ}
    (hb : Φ.qprefix.numBlocks ≤ b) :
    Φ.evalFrom σ b ↔ Φ.matrix.Satisfies σ := by
  rw [evalFrom_def]
  split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.mpr hb)
  · exact Iff.rfl

/-- Step case at an existential quantifier block. -/
theorem evalFrom_exists (Φ : QCNF) (σ : Fin Φ.numVars → Bool) {b : ℕ}
    (hb : b < Φ.qprefix.numBlocks) (hq : Φ.qprefix.blockQuant ⟨b, hb⟩ = .exists) :
    Φ.evalFrom σ b ↔ ∃ τ : Fin Φ.numVars → Bool,
      Φ.evalFrom (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ v) (b + 1) := by
  rw [evalFrom_def]
  split_ifs
  rw [hq]

/-- Step case at a universal quantifier block. -/
theorem evalFrom_forall (Φ : QCNF) (σ : Fin Φ.numVars → Bool) {b : ℕ}
    (hb : b < Φ.qprefix.numBlocks) (hq : Φ.qprefix.blockQuant ⟨b, hb⟩ = .forall) :
    Φ.evalFrom σ b ↔ ∀ τ : Fin Φ.numVars → Bool,
      Φ.evalFrom (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ v) (b + 1) := by
  rw [evalFrom_def]
  split_ifs
  rw [hq]

/-- `evalFrom` at block `b` depends only on coordinates with `blockOf v < b`. -/
theorem evalFrom_congr_lt (Φ : QCNF) {b : ℕ} {σ₁ σ₂ : Fin Φ.numVars → Bool}
    (hσ : ∀ v : Fin Φ.numVars, (Φ.qprefix.blockOf v).1 < b → σ₁ v = σ₂ v) :
    Φ.evalFrom σ₁ b ↔ Φ.evalFrom σ₂ b := by
  have key : ∀ k (b : ℕ), k = Φ.qprefix.numBlocks - b →
      ∀ {σ₁ σ₂ : Fin Φ.numVars → Bool},
        (∀ v : Fin Φ.numVars, (Φ.qprefix.blockOf v).1 < b → σ₁ v = σ₂ v) →
        (Φ.evalFrom σ₁ b ↔ Φ.evalFrom σ₂ b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hk σ₁ σ₂ hσ
      by_cases hb : b < Φ.qprefix.numBlocks
      · have ih_next : ∀ τ : Fin Φ.numVars → Bool,
            Φ.evalFrom (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ₁ v) (b + 1) ↔
            Φ.evalFrom (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σ₂ v) (b + 1) := by
          intro τ
          refine ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl fun v hv ↦ ?_
          split_ifs with hbv
          · rfl
          · exact hσ v (by omega)
        cases hq : Φ.qprefix.blockQuant ⟨b, hb⟩
        · rw [evalFrom_exists Φ σ₁ hb hq, evalFrom_exists Φ σ₂ hb hq]
          exact exists_congr ih_next
        · rw [evalFrom_forall Φ σ₁ hb hq, evalFrom_forall Φ σ₂ hb hq]
          exact forall_congr' ih_next
      · have hge : Φ.qprefix.numBlocks ≤ b := Nat.not_lt.mp hb
        rw [evalFrom_ge Φ σ₁ hge, evalFrom_ge Φ σ₂ hge]
        have heq : σ₁ = σ₂ := funext fun v ↦ hσ v ((Φ.qprefix.blockOf v).2.trans_le hge)
        rw [heq]
  exact key (Φ.qprefix.numBlocks - b) b rfl hσ

/-- A prenex QCNF `Φ` is true (`Φ.IsTrue`) iff `evalFrom Φ (fun _ ↦ false) 0` holds. -/
@[expose] noncomputable def IsTrue (Φ : QCNF) : Prop :=
  Φ.evalFrom (fun _ ↦ false) 0

/-- Definitional unfolding of `PaperLib.ProofComplexity.QCNF.IsTrue`. -/
theorem isTrue_def (Φ : QCNF) : Φ.IsTrue = Φ.evalFrom (fun _ ↦ false) 0 := rfl

/-- `evalFrom` at block `0` is independent of the dummy initial assignment. -/
theorem evalFrom_zero_iff_isTrue (Φ : QCNF) (σ : Fin Φ.numVars → Bool) :
    Φ.evalFrom σ 0 ↔ Φ.IsTrue :=
  Φ.evalFrom_congr_lt fun _ hv ↦ absurd hv (Nat.not_lt_zero _)

/-- A prenex QCNF `Φ` is false (`Φ.IsFalse`) iff `¬ Φ.IsTrue`. -/
@[expose] def IsFalse (Φ : QCNF) : Prop := ¬ Φ.IsTrue

/-- Definitional unfolding of `PaperLib.ProofComplexity.QCNF.IsFalse`. -/
theorem isFalse_def (Φ : QCNF) : Φ.IsFalse = ¬ Φ.IsTrue := rfl

/-- Logical equivalence for `PaperLib.ProofComplexity.QCNF.IsFalse`. -/
@[simp, grind =] theorem isFalse_iff {Φ : QCNF} : Φ.IsFalse ↔ ¬ Φ.IsTrue := Iff.rfl

/-- For a purely existential QCNF, `Φ.IsTrue` coincides with propositional satisfiability of its
matrix. -/
theorem isTrue_ofPropCNF_iff {n : ℕ} (φ : CNF n)
    (hnt : ∀ C ∈ φ, ¬ C.IsTautological) :
    (QCNF.ofPropCNF n φ).IsTrue ↔ φ.IsSatisfiable := by
  have hmat : (QCNF.ofPropCNF n φ).matrix = φ := by
    change φ.filter (fun C ↦ ¬ C.IsTautological) = φ
    ext C
    rw [Finset.mem_filter]
    exact ⟨And.left, fun hC ↦ ⟨hC, hnt C hC⟩⟩
  cases n with
  | zero =>
    have hnb : (QCNF.ofPropCNF 0 φ).qprefix.numBlocks = 0 := rfl
    rw [isTrue_def, evalFrom_ge _ _ (by rw [hnb])]
    change (QCNF.ofPropCNF 0 φ).matrix.Satisfies (fun _ : Fin 0 ↦ false) ↔ _
    rw [hmat]
    refine ⟨fun h ↦ ⟨fun _ ↦ false, h⟩, fun ⟨σ, hσ⟩ ↦ ?_⟩
    have heq : σ = fun _ : Fin 0 ↦ false := funext fun v ↦ Fin.elim0 v
    rwa [← heq]
  | succ m =>
    have hnb : (QCNF.ofPropCNF (m + 1) φ).qprefix.numBlocks = 1 := rfl
    have hq0 : (QCNF.ofPropCNF (m + 1) φ).qprefix.blockQuant ⟨0, by rw [hnb]; omega⟩ =
        .exists := rfl
    rw [isTrue_def, evalFrom_exists _ _ (by rw [hnb]; omega) hq0]
    refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ, ?_⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ, ?_⟩⟩
    · rw [evalFrom_ge _ _ (by rw [hnb])] at hτ
      change (QCNF.ofPropCNF (m + 1) φ).matrix.Satisfies _ at hτ
      rw [hmat] at hτ
      have heq : τ = fun v ↦ if ((QCNF.ofPropCNF (m + 1) φ).qprefix.blockOf v).1 = 0 then
          τ v else false := funext fun v ↦ by
        have hv0 : ((QCNF.ofPropCNF (m + 1) φ).qprefix.blockOf v).1 = 0 := rfl
        change τ v = if ((QCNF.ofPropCNF (m + 1) φ).qprefix.blockOf v).1 = 0 then τ v else false
        rw [hv0]; simp
      rwa [heq]
    · rw [evalFrom_ge _ _ (by rw [hnb]), hmat]
      have heq : (fun v ↦ if ((QCNF.ofPropCNF (m + 1) φ).qprefix.blockOf v).1 = 0 then
          τ v else false) = τ := funext fun v ↦ by
        have hv0 : ((QCNF.ofPropCNF (m + 1) φ).qprefix.blockOf v).1 = 0 := rfl
        change (if ((QCNF.ofPropCNF (m + 1) φ).qprefix.blockOf v).1 = 0 then τ v else false) = τ v
        rw [hv0]; simp
      rwa [heq]

end QCNF

end PaperLib.ProofComplexity

namespace ProofComplexity

/-- The language `FQBF` of all false prenex QCNFs. -/
@[expose] def FQBF : Set QCNF := { Φ : QCNF | Φ.IsFalse }

/-- Definitional unfolding of `ProofComplexity.FQBF`. -/
theorem fqbf_def : FQBF = { Φ : QCNF | Φ.IsFalse } := rfl

/-- Membership characterization of `ProofComplexity.FQBF`. -/
@[simp, grind =] theorem mem_fqbf_iff {Φ : QCNF} : Φ ∈ FQBF ↔ Φ.IsFalse := Iff.rfl

/-- The language `UNSAT` of unsatisfiable propositional CNFs `(n, φ)`. -/
@[expose] def UNSAT : Set ((n : ℕ) × CNF n) := { p | p.2.IsUnsatisfiable }

/-- Definitional unfolding of `ProofComplexity.UNSAT`. -/
theorem unsat_def : UNSAT = { p : (n : ℕ) × CNF n | p.2.IsUnsatisfiable } := rfl

/-- Membership characterization of `ProofComplexity.UNSAT`. -/
@[simp, grind =] theorem mem_unsat_iff {p : (n : ℕ) × CNF n} :
    p ∈ UNSAT ↔ p.2.IsUnsatisfiable := Iff.rfl

/-! ### 2. Skolem and Herbrand Winning Strategies -/

/-- A universal (`∀`-player) strategy for `Φ` assigns, for each universal block `b`, Boolean
values to variables in block `b` depending only on earlier variables. A strategy wins against
every existential play when all consistent total plays falsify `Φ.matrix`. -/
@[expose] def IsForallStrategy (Φ : QCNF)
    (strat : (b : Fin Φ.qprefix.numBlocks) →
      (Fin Φ.numVars → Bool) → (Fin Φ.numVars → Bool)) : Prop :=
  (∀ (b : Fin Φ.qprefix.numBlocks) (σ₁ σ₂ : Fin Φ.numVars → Bool),
    (∀ v : Fin Φ.numVars, (Φ.qprefix.blockOf v).1 < b.1 → σ₁ v = σ₂ v) →
    ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → strat b σ₁ v = strat b σ₂ v) ∧
  (∀ σ : Fin Φ.numVars → Bool,
    (∀ (b : Fin Φ.qprefix.numBlocks), Φ.qprefix.blockQuant b = .forall →
      ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → σ v = strat b σ v) →
    ¬ Φ.matrix.Satisfies σ)

/-- Definitional unfolding of `ProofComplexity.IsForallStrategy`. -/
theorem isForallStrategy_def (Φ : QCNF)
    (strat : (b : Fin Φ.qprefix.numBlocks) →
      (Fin Φ.numVars → Bool) → (Fin Φ.numVars → Bool)) :
    IsForallStrategy Φ strat =
      ((∀ (b : Fin Φ.qprefix.numBlocks) (σ₁ σ₂ : Fin Φ.numVars → Bool),
        (∀ v : Fin Φ.numVars, (Φ.qprefix.blockOf v).1 < b.1 → σ₁ v = σ₂ v) →
        ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → strat b σ₁ v = strat b σ₂ v) ∧
      (∀ σ : Fin Φ.numVars → Bool,
        (∀ (b : Fin Φ.qprefix.numBlocks), Φ.qprefix.blockQuant b = .forall →
          ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → σ v = strat b σ v) →
        ¬ Φ.matrix.Satisfies σ)) := rfl

/-- An existential (`∃`-player) strategy for `Φ` assigns, at each existential block `b`, Boolean
values depending only on variables in blocks strictly before `b`, winning against every universal
play when all consistent total plays satisfy `Φ.matrix`. -/
@[expose] def IsExistentialStrategy (Φ : QCNF)
    (strat : (b : Fin Φ.qprefix.numBlocks) →
      (Fin Φ.numVars → Bool) → (Fin Φ.numVars → Bool)) : Prop :=
  (∀ (b : Fin Φ.qprefix.numBlocks) (σ₁ σ₂ : Fin Φ.numVars → Bool),
    (∀ v : Fin Φ.numVars, (Φ.qprefix.blockOf v).1 < b.1 → σ₁ v = σ₂ v) →
    ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → strat b σ₁ v = strat b σ₂ v) ∧
  (∀ σ : Fin Φ.numVars → Bool,
    (∀ (b : Fin Φ.qprefix.numBlocks), Φ.qprefix.blockQuant b = .exists →
      ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → σ v = strat b σ v) →
    Φ.matrix.Satisfies σ)

/-- Definitional unfolding of `ProofComplexity.IsExistentialStrategy`. -/
theorem isExistentialStrategy_def (Φ : QCNF)
    (strat : (b : Fin Φ.qprefix.numBlocks) →
      (Fin Φ.numVars → Bool) → (Fin Φ.numVars → Bool)) :
    IsExistentialStrategy Φ strat =
      ((∀ (b : Fin Φ.qprefix.numBlocks) (σ₁ σ₂ : Fin Φ.numVars → Bool),
        (∀ v : Fin Φ.numVars, (Φ.qprefix.blockOf v).1 < b.1 → σ₁ v = σ₂ v) →
        ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → strat b σ₁ v = strat b σ₂ v) ∧
      (∀ σ : Fin Φ.numVars → Bool,
        (∀ (b : Fin Φ.qprefix.numBlocks), Φ.qprefix.blockQuant b = .exists →
          ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b → σ v = strat b σ v) →
        Φ.matrix.Satisfies σ)) := rfl

end ProofComplexity

namespace PaperLib.ProofComplexity

section

open _root_.ProofComplexity

/-- Every existential winning strategy witnesses `Φ.IsTrue`. -/
theorem QCNF.isTrue_of_exists_existentialStrategy {Φ : QCNF}
    (h : ∃ strat, IsExistentialStrategy Φ strat) : Φ.IsTrue := by
  rcases h with ⟨strat, hdep, hwin⟩
  suffices key : ∀ k (b : ℕ), k = Φ.qprefix.numBlocks - b →
      ∀ σ : Fin Φ.numVars → Bool,
        (∀ (b' : Fin Φ.qprefix.numBlocks), b'.1 < b → Φ.qprefix.blockQuant b' = .exists →
          ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b' → σ v = strat b' σ v) →
        Φ.evalFrom σ b by
    exact key Φ.qprefix.numBlocks 0 rfl (fun _ ↦ false) (fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro b hk σ hagree
    by_cases hb : b < Φ.qprefix.numBlocks
    · let bf : Fin Φ.qprefix.numBlocks := ⟨b, hb⟩
      cases hq : Φ.qprefix.blockQuant bf
      · rw [QCNF.evalFrom_exists Φ σ hb hq]
        refine ⟨strat bf σ, ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl _ ?_⟩
        intro b' hb' hqb' v hv
        by_cases hbb' : b'.1 = b
        · have hb'eq : b' = bf := Fin.ext hbb'
          subst hb'eq
          have hv' : (Φ.qprefix.blockOf v).1 = b := by rw [hv]
          simp only [hv', ↓reduceIte]
          exact hdep bf σ _ (fun w hw ↦ by
            have hne : (Φ.qprefix.blockOf w).1 ≠ b := ne_of_lt hw
            simp [hne]) v hv
        · have hlt : b'.1 < b := by omega
          have hne : (Φ.qprefix.blockOf v).1 ≠ b := by rw [hv]; exact hbb'
          simp only [hne, ↓reduceIte]
          calc σ v = strat b' σ v := hagree b' hlt hqb' v hv
            _ = strat b' (fun w ↦ if (Φ.qprefix.blockOf w).1 = b then strat bf σ w else σ w) v := by
              refine hdep b' σ _ (fun w hw ↦ ?_) v hv
              have hwne : (Φ.qprefix.blockOf w).1 ≠ b := by omega
              simp [hwne]
      · rw [QCNF.evalFrom_forall Φ σ hb hq]
        intro τ
        refine ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl _ ?_
        intro b' hb' hqb' v hv
        have hbb' : b'.1 ≠ b := by
          intro hcon
          have hb'eq : b' = bf := Fin.ext hcon
          subst hb'eq; rw [hq] at hqb'; cases hqb'
        have hlt : b'.1 < b := by omega
        have hne : (Φ.qprefix.blockOf v).1 ≠ b := by rw [hv]; exact hbb'
        simp only [hne, ↓reduceIte]
        calc σ v = strat b' σ v := hagree b' hlt hqb' v hv
          _ = strat b' (fun w ↦ if (Φ.qprefix.blockOf w).1 = b then τ w else σ w) v := by
            refine hdep b' σ _ (fun w hw ↦ ?_) v hv
            have hwne : (Φ.qprefix.blockOf w).1 ≠ b := by omega
            simp [hwne]
    · have hge : Φ.qprefix.numBlocks ≤ b := Nat.not_lt.mp hb
      rw [QCNF.evalFrom_ge Φ σ hge]
      exact hwin σ fun b' hqb' v hv ↦ hagree b' (b'.2.trans_le hge) hqb' v hv

/-- Game-theoretic characterization of false QCNFs: `Φ` is false iff the universal player has a
winning strategy (`IsForallStrategy`). -/
theorem QCNF.isFalse_iff_exists_forallStrategy (Φ : QCNF) :
    Φ.IsFalse ↔ ∃ strat, IsForallStrategy Φ strat := by
  constructor
  · intro hfalse
    classical
    let step : (b : Fin Φ.qprefix.numBlocks) →
        (Fin Φ.numVars → Bool) → (Fin Φ.numVars → Bool) :=
      fun b σ ↦
        let σnorm : Fin Φ.numVars → Bool :=
          fun v ↦ if (Φ.qprefix.blockOf v).1 < b.1 then σ v else false
        if h : Φ.qprefix.blockQuant b = .forall ∧ ¬ Φ.evalFrom σnorm b.1 then
          Classical.choose (by
            have hn := h.2
            rw [QCNF.evalFrom_forall Φ σnorm b.2 h.1] at hn
            push Not at hn
            exact hn)
        else
          fun _ ↦ false
    refine ⟨step, ?_, ?_⟩
    · intro b σ₁ σ₂ hσ v _
      have hnorm : (fun w ↦ if (Φ.qprefix.blockOf w).1 < b.1 then σ₁ w else false) =
          (fun w ↦ if (Φ.qprefix.blockOf w).1 < b.1 then σ₂ w else false) := by
        funext w
        split_ifs with hw
        · exact hσ w hw
        · rfl
      have hcongr : ∀ a b_fn : Fin Φ.numVars → Bool, a = b_fn →
          (if h : Φ.qprefix.blockQuant b = .forall ∧ ¬ Φ.evalFrom a b.1 then
            Classical.choose (by
              have hn := h.2
              rw [QCNF.evalFrom_forall Φ a b.2 h.1] at hn
              push Not at hn
              exact hn)
          else fun _ ↦ false) v =
          (if h : Φ.qprefix.blockQuant b = .forall ∧ ¬ Φ.evalFrom b_fn b.1 then
            Classical.choose (by
              have hn := h.2
              rw [QCNF.evalFrom_forall Φ b_fn b.2 h.1] at hn
              push Not at hn
              exact hn)
          else fun _ ↦ false) v := by
        rintro a _ rfl; rfl
      exact hcongr _ _ hnorm
    · suffices key : ∀ k (b : ℕ), k = Φ.qprefix.numBlocks - b →
          ∀ σ : Fin Φ.numVars → Bool,
            ¬ Φ.evalFrom σ b →
            (∀ (b' : Fin Φ.qprefix.numBlocks), b ≤ b'.1 → Φ.qprefix.blockQuant b' = .forall →
              ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b' → σ v = step b' σ v) →
            ¬ Φ.matrix.Satisfies σ by
        intro σ hagree
        have hfalse0 : ¬ Φ.evalFrom σ 0 := fun h ↦ hfalse ((Φ.evalFrom_zero_iff_isTrue σ).mp h)
        exact key Φ.qprefix.numBlocks 0 rfl σ hfalse0 (fun b' _ ↦ hagree b')
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro b hk σ hnot hagree
        by_cases hb : b < Φ.qprefix.numBlocks
        · let bf : Fin Φ.qprefix.numBlocks := ⟨b, hb⟩
          cases hq : Φ.qprefix.blockQuant bf
          · have hnot' : ¬ Φ.evalFrom σ (b + 1) := by
              rw [QCNF.evalFrom_exists Φ σ hb hq] at hnot
              push Not at hnot
              have hσ1 := hnot σ
              refine fun h ↦ hσ1 ((Φ.evalFrom_congr_lt fun v hv ↦ ?_).mpr h)
              split_ifs <;> rfl
            exact ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl σ hnot'
              (fun b' hb' ↦ hagree b' (by omega))
          · let σnorm : Fin Φ.numVars → Bool :=
              fun v ↦ if (Φ.qprefix.blockOf v).1 < b then σ v else false
            have hnot_norm : ¬ Φ.evalFrom σnorm b := by
              intro hev
              exact hnot ((Φ.evalFrom_congr_lt fun v hv ↦ by
                dsimp only [σnorm]; simp [hv]).mpr hev)
            have hex_neg : ∃ τ : Fin Φ.numVars → Bool, ¬ Φ.evalFrom
                (fun v ↦ if (Φ.qprefix.blockOf v).1 = b then τ v else σnorm v) (b + 1) := by
              have hn := hnot_norm
              rw [QCNF.evalFrom_forall Φ σnorm hb hq] at hn
              push Not at hn
              exact hn
            have hspec := Classical.choose_spec hex_neg
            have hstep_eq : step bf σ = Classical.choose hex_neg := by
              dsimp only [step]
              split_ifs with hs
              · rfl
              · exact absurd ⟨hq, hnot_norm⟩ hs
            have hnot' : ¬ Φ.evalFrom σ (b + 1) := by
              refine fun hev ↦ hspec ((Φ.evalFrom_congr_lt fun v hv ↦ ?_).mpr hev)
              by_cases hvb : (Φ.qprefix.blockOf v).1 = b
              · have hst := hagree bf (le_refl b) hq v (Fin.ext hvb)
                rw [hstep_eq] at hst
                simp [hvb, hst]
              · have hvlt : (Φ.qprefix.blockOf v).1 < b := by omega
                dsimp only [σnorm]
                simp [hvb, hvlt]
            exact ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl σ hnot'
              (fun b' hb' ↦ hagree b' (by omega))
        · have hge : Φ.qprefix.numBlocks ≤ b := Nat.not_lt.mp hb
          rw [QCNF.evalFrom_ge Φ σ hge] at hnot
          exact hnot
  · rintro ⟨strat, hdep, hwin⟩
    rw [QCNF.isFalse_iff, QCNF.isTrue_def]
    suffices key : ∀ k (b : ℕ), k = Φ.qprefix.numBlocks - b →
        ∀ σ : Fin Φ.numVars → Bool,
          (∀ (b' : Fin Φ.qprefix.numBlocks), b'.1 < b → Φ.qprefix.blockQuant b' = .forall →
            ∀ v : Fin Φ.numVars, Φ.qprefix.blockOf v = b' → σ v = strat b' σ v) →
          ¬ Φ.evalFrom σ b by
      exact key Φ.qprefix.numBlocks 0 rfl (fun _ ↦ false)
        (fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _))
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hk σ hagree hev
      by_cases hb : b < Φ.qprefix.numBlocks
      · let bf : Fin Φ.qprefix.numBlocks := ⟨b, hb⟩
        cases hq : Φ.qprefix.blockQuant bf
        · rw [QCNF.evalFrom_exists Φ σ hb hq] at hev
          rcases hev with ⟨τ, hτ⟩
          refine ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl _ ?_ hτ
          intro b' hb' hqb' v hv
          have hbb' : b'.1 ≠ b := by
            intro hcon
            have hb'eq : b' = bf := Fin.ext hcon
            subst hb'eq; rw [hq] at hqb'; cases hqb'
          have hlt : b'.1 < b := by omega
          have hne : (Φ.qprefix.blockOf v).1 ≠ b := by rw [hv]; exact hbb'
          simp only [hne, ↓reduceIte]
          calc σ v = strat b' σ v := hagree b' hlt hqb' v hv
            _ = strat b' (fun w ↦ if (Φ.qprefix.blockOf w).1 = b then τ w else σ w) v := by
              refine hdep b' σ _ (fun w hw ↦ ?_) v hv
              have hwne : (Φ.qprefix.blockOf w).1 ≠ b := by omega
              simp [hwne]
        · rw [QCNF.evalFrom_forall Φ σ hb hq] at hev
          refine ih (Φ.qprefix.numBlocks - (b + 1)) (by omega) (b + 1) rfl _ ?_ (hev (strat bf σ))
          intro b' hb' hqb' v hv
          by_cases hbb' : b'.1 = b
          · have hb'eq : b' = bf := Fin.ext hbb'
            subst hb'eq
            have hv' : (Φ.qprefix.blockOf v).1 = b := by rw [hv]
            simp only [hv', ↓reduceIte]
            exact hdep bf σ _ (fun w hw ↦ by
              have hne : (Φ.qprefix.blockOf w).1 ≠ b := ne_of_lt hw
              simp [hne]) v hv
          · have hlt : b'.1 < b := by omega
            have hne : (Φ.qprefix.blockOf v).1 ≠ b := by rw [hv]; exact hbb'
            simp only [hne, ↓reduceIte]
            calc σ v = strat b' σ v := hagree b' hlt hqb' v hv
              _ = strat b' (fun w ↦ if (Φ.qprefix.blockOf w).1 = b then strat bf σ w else σ w) v :=
                by
                refine hdep b' σ _ (fun w hw ↦ ?_) v hv
                have hwne : (Φ.qprefix.blockOf w).1 ≠ b := by omega
                simp [hwne]
      · have hge : Φ.qprefix.numBlocks ≤ b := Nat.not_lt.mp hb
        rw [QCNF.evalFrom_ge Φ σ hge] at hev
        exact hwin σ (fun b' hqb' v hv ↦ hagree b' (b'.2.trans_le hge) hqb' v hv) hev

end

end PaperLib.ProofComplexity

namespace ProofComplexity

/-- Witness separating `IsTrue` and `IsFalse`: the tautology-free single-clause QCNF `∃ x · (x)`
is true and `∃ x · (x) ∧ (¬x)` is false. -/
theorem exists_qcnf_isTrue_and_isFalse :
    (∃ Φ : QCNF, Φ.IsTrue) ∧ (∃ Φ : QCNF, Φ.IsFalse) := by
  have h1 : ∀ C ∈ ({ {Literal.mk (0 : Fin 1) true} } : CNF 1), ¬ C.IsTautological := by
    intro C hC; simp only [Finset.mem_singleton] at hC; subst hC
    exact Clause.not_isTautological_singleton _
  have h2 : ∀ C ∈ ({ {Literal.mk (0 : Fin 1) true},
      {Literal.mk (0 : Fin 1) false} } : CNF 1), ¬ C.IsTautological := by
    intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> exact Clause.not_isTautological_singleton _
  refine ⟨⟨QCNF.ofPropCNF 1 { {Literal.mk (0 : Fin 1) true} }, ?_⟩,
      ⟨QCNF.ofPropCNF 1 { {Literal.mk (0 : Fin 1) true}, {Literal.mk (0 : Fin 1) false} }, ?_⟩⟩
  · rw [QCNF.isTrue_ofPropCNF_iff _ h1]
    refine ⟨fun _ ↦ true, fun C hC ↦ ?_⟩
    simp only [Finset.mem_singleton] at hC; subst hC
    simp [BooleanFunction.evalClause_apply]
  · rw [QCNF.isFalse_iff, QCNF.isTrue_ofPropCNF_iff _ h2]
    rintro ⟨σ, hσ⟩
    have ht := hσ {Literal.mk (0 : Fin 1) true} (by simp)
    have hf := hσ {Literal.mk (0 : Fin 1) false} (by simp)
    simp only [BooleanFunction.evalClause_apply, decide_eq_true_eq, Finset.mem_singleton,
      exists_eq_left] at ht hf
    cases h0 : σ 0 <;> simp_all

/-! ### 3. Canonical Binary Encoding of Prenex QCNFs -/

/-- Lexicographic key `(var, polarity)` encoded as an integer `2 * l.var + bit` for canonical
sorting of literals inside a clause. -/
@[expose] def literalCode {n : ℕ} (l : Literal n) : ℕ :=
  2 * l.var.1 + if l.polarity then 1 else 0

/-- Definitional unfolding of `ProofComplexity.literalCode`. -/
theorem literalCode_def {n : ℕ} (l : Literal n) :
    literalCode l = 2 * l.var.1 + if l.polarity then 1 else 0 := rfl

/-- `literalCode` is injective on `Literal n`. -/
theorem literalCode_injective {n : ℕ} : Function.Injective (literalCode (n := n)) := by
  intro a b h
  rcases a with ⟨va, pa⟩; rcases b with ⟨vb, pb⟩
  simp only [literalCode_def] at h
  cases pa <;> cases pb
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    exact congrArg (Literal.mk · false) (Fin.ext (by omega))
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    omega
  · simp only [↓reduceIte] at h
    exact congrArg (Literal.mk · true) (Fin.ext (by omega))

/-- Canonical sorted list of literal codes `[C.card, c_1, ..., c_k]` representing a clause `C`. -/
@[expose] noncomputable def encodeClauseNats {n : ℕ} (C : Clause n) : List ℕ :=
  C.card :: (C.image literalCode).sort (· ≤ ·)

/-- Definitional unfolding of `ProofComplexity.encodeClauseNats`. -/
theorem encodeClauseNats_def {n : ℕ} (C : Clause n) :
    encodeClauseNats C = C.card :: (C.image literalCode).sort (· ≤ ·) := rfl

private lemma encodeClauseNats_injective {n : ℕ} :
    Function.Injective (encodeClauseNats (n := n)) := by
  intro C₁ C₂ h
  simp only [encodeClauseNats_def] at h
  have hLs := (List.cons.inj h).2
  have himg : C₁.image literalCode = C₂.image literalCode := by
    ext k
    rw [← Finset.mem_sort (· ≤ ·) (s := C₁.image literalCode),
        ← Finset.mem_sort (· ≤ ·) (s := C₂.image literalCode), hLs]
  exact Finset.image_injective literalCode_injective himg

/-- Canonical binary encoding `QCNF → List Bool` using `Computability.encodeBinaryNatList`. -/
@[expose] noncomputable def encodeQCNF (Φ : QCNF) : List Bool :=
  let blockQuants := (List.finRange Φ.qprefix.numBlocks).map fun i ↦
    match Φ.qprefix.blockQuant i with | .exists => 1 | .forall => 0
  let blockAssign := (List.finRange Φ.numVars).map fun v ↦ (Φ.qprefix.blockOf v).1
  let cs := (Φ.matrix.image encodeClauseNats).sort (· ≤ ·)
  Computability.encodeBinaryNatList
    ([Φ.numVars, Φ.qprefix.numBlocks, Φ.matrix.card] ++ blockQuants ++ blockAssign ++
      cs.flatMap id)

/-- Definitional unfolding of `ProofComplexity.encodeQCNF`. -/
theorem encodeQCNF_def (Φ : QCNF) :
    encodeQCNF Φ =
      let blockQuants := (List.finRange Φ.qprefix.numBlocks).map fun i ↦
        match Φ.qprefix.blockQuant i with | .exists => 1 | .forall => 0
      let blockAssign := (List.finRange Φ.numVars).map fun v ↦ (Φ.qprefix.blockOf v).1
      let cs := (Φ.matrix.image encodeClauseNats).sort (· ≤ ·)
      Computability.encodeBinaryNatList
        ([Φ.numVars, Φ.qprefix.numBlocks, Φ.matrix.card] ++ blockQuants ++ blockAssign ++
          cs.flatMap id) := rfl

/-- Canonical binary encoding `encodeQCNF` is injective on `QCNF`. -/
theorem encodeQCNF_injective : Function.Injective encodeQCNF := by
  classical
  intro Φ₁ Φ₂ h
  have hnat := Computability.encodeBinaryNatList_injective h
  change [Φ₁.numVars, Φ₁.qprefix.numBlocks, Φ₁.matrix.card] ++
      ((List.finRange Φ₁.qprefix.numBlocks).map fun i ↦
        match Φ₁.qprefix.blockQuant i with | .exists => 1 | .forall => 0) ++
      ((List.finRange Φ₁.numVars).map fun v ↦ (Φ₁.qprefix.blockOf v).1) ++
      ((Φ₁.matrix.image encodeClauseNats).sort (· ≤ ·)).flatMap id =
      [Φ₂.numVars, Φ₂.qprefix.numBlocks, Φ₂.matrix.card] ++
      ((List.finRange Φ₂.qprefix.numBlocks).map fun i ↦
        match Φ₂.qprefix.blockQuant i with | .exists => 1 | .forall => 0) ++
      ((List.finRange Φ₂.numVars).map fun v ↦ (Φ₂.qprefix.blockOf v).1) ++
      ((Φ₂.matrix.image encodeClauseNats).sort (· ≤ ·)).flatMap id at hnat
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at hnat
  obtain ⟨hnv, hnb, hmcard, hrest⟩ := hnat
  have hbq_len1 : ((List.finRange Φ₁.qprefix.numBlocks).map fun i ↦
      match Φ₁.qprefix.blockQuant i with | .exists => 1 | .forall => 0).length =
      Φ₁.qprefix.numBlocks := by simp
  have hbq_len2 : ((List.finRange Φ₂.qprefix.numBlocks).map fun i ↦
      match Φ₂.qprefix.blockQuant i with | .exists => 1 | .forall => 0).length =
      Φ₂.qprefix.numBlocks := by simp
  obtain ⟨hbq, hrest2⟩ := List.append_inj hrest (by rw [hbq_len1, hbq_len2, hnb])
  have hba_len1 : ((List.finRange Φ₁.numVars).map fun v ↦ (Φ₁.qprefix.blockOf v).1).length =
      Φ₁.numVars := by simp
  have hba_len2 : ((List.finRange Φ₂.numVars).map fun v ↦ (Φ₂.qprefix.blockOf v).1).length =
      Φ₂.numVars := by simp
  obtain ⟨hba, hcs⟩ := List.append_inj hrest2 (by rw [hba_len1, hba_len2, hnv])
  rcases Φ₁ with ⟨n₁, Q₁, M₁, hM₁⟩
  rcases Φ₂ with ⟨n₂, Q₂, M₂, hM₂⟩
  dsimp only at hnv hnb hmcard hbq hba hcs
  subst hnv
  have hQ : Q₁ = Q₂ := by
    rcases Q₁ with ⟨nb₁, bq₁, alt₁, bo₁, bne₁⟩
    rcases Q₂ with ⟨nb₂, bq₂, alt₂, bo₂, bne₂⟩
    dsimp only at hnb hbq hba
    subst hnb
    have hbq_fn : bq₁ = bq₂ := by
      funext i
      have hi := congrArg (fun L : List ℕ ↦ L[i.1]?) hbq
      have hi1 : i.1 < (List.finRange nb₁).length := by simp
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi1,
        List.getElem_finRange] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      cases h1 : bq₁ i <;> cases h2 : bq₂ i <;> simp_all
    have hbo_fn : bo₁ = bo₂ := by
      funext v
      have hv := congrArg (fun L : List ℕ ↦ L[v.1]?) hba
      have hv1 : v.1 < (List.finRange n₁).length := by simp
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hv1,
        List.getElem_finRange] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      exact Fin.ext hv
    subst hbq_fn hbo_fn
    rfl
  subst hQ
  have hM : M₁ = M₂ := by
    set S₁ := (M₁.image encodeClauseNats).sort (· ≤ ·)
    set S₂ := (M₂.image encodeClauseNats).sort (· ≤ ·)
    have hmem_len : ∀ M : CNF n₁, ∀ cs ∈ (M.image encodeClauseNats).sort (· ≤ ·),
        ∃ C : Clause n₁, encodeClauseNats C = cs ∧ cs.length = 1 + C.card := by
      intro M cs hcs_mem
      rw [Finset.mem_sort, Finset.mem_image] at hcs_mem
      rcases hcs_mem with ⟨C, _, rfl⟩
      refine ⟨C, rfl, ?_⟩
      simp only [encodeClauseNats_def, List.length_cons, Finset.length_sort,
        Finset.card_image_of_injective C literalCode_injective]
      omega
    have hS : S₁ = S₂ := by
      have key : ∀ L₁ L₂ : List (List ℕ),
          (∀ cs ∈ L₁, ∃ k : ℕ, cs.head? = some k ∧ cs.length = 1 + k) →
          (∀ cs ∈ L₂, ∃ k : ℕ, cs.head? = some k ∧ cs.length = 1 + k) →
          L₁.flatMap id = L₂.flatMap id → L₁ = L₂ := by
        intro L₁
        induction L₁ with
        | nil =>
          intro L₂ _ h2 hflat
          cases L₂ with
          | nil => rfl
          | cons y ys =>
            obtain ⟨k, hy_head, _⟩ := h2 y (by simp)
            cases y with
            | nil => simp at hy_head
            | cons a as => simp at hflat
        | cons x xs ih =>
          intro L₂ h1 h2 hflat
          cases L₂ with
          | nil =>
            obtain ⟨k, hx_head, _⟩ := h1 x (by simp)
            cases x with
            | nil => simp at hx_head
            | cons a as => simp at hflat
          | cons y ys =>
            obtain ⟨kx, hx_head, hx_len⟩ := h1 x (by simp)
            obtain ⟨ky, hy_head, hy_len⟩ := h2 y (by simp)
            cases x with
            | nil => simp at hx_head
            | cons ax as =>
              cases y with
              | nil => simp at hy_head
              | cons ay bs =>
                simp only [List.flatMap_cons, id_eq, List.cons_append, List.cons.injEq] at hflat
                obtain ⟨hax, htail⟩ := hflat
                simp only [List.head?_cons, Option.some.injEq] at hx_head hy_head
                have hlen_xy : as.length = bs.length := by
                  simp only [List.length_cons] at hx_len hy_len
                  rw [← hx_head, hax, hy_head] at hx_len
                  omega
                obtain ⟨has, hrest_ys⟩ := List.append_inj htail hlen_xy
                rw [hax, has, ih ys (fun c hc ↦ h1 c (by simp [hc]))
                  (fun c hc ↦ h2 c (by simp [hc])) hrest_ys]
      refine key S₁ S₂ (fun cs hcs ↦ ?_) (fun cs hcs ↦ ?_) hcs
      · obtain ⟨C, rfl, hlen⟩ := hmem_len M₁ cs hcs
        exact ⟨C.card, rfl, hlen⟩
      · obtain ⟨C, rfl, hlen⟩ := hmem_len M₂ cs hcs
        exact ⟨C.card, rfl, hlen⟩
    have himgM : M₁.image encodeClauseNats = M₂.image encodeClauseNats := by
      ext cs
      have h1 : cs ∈ (M₁.image encodeClauseNats).sort (· ≤ ·) ↔ cs ∈ S₁ := Iff.rfl
      have h2 : cs ∈ (M₂.image encodeClauseNats).sort (· ≤ ·) ↔ cs ∈ S₂ := Iff.rfl
      rw [← Finset.mem_sort (· ≤ ·) (s := M₁.image encodeClauseNats),
          ← Finset.mem_sort (· ≤ ·) (s := M₂.image encodeClauseNats), h1, h2, hS]
    exact Finset.image_injective encodeClauseNats_injective himgM
  subst hM
  rfl

end ProofComplexity
