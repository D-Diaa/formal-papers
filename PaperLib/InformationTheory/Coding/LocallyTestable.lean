module

public import PaperLib.InformationTheory.Coding.CSSCode
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.QuantumCode.CSS
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Locally Testable Classical and Quantum CSS Codes

This module formalizes locally testable codes (LTCs) and locally testable quantum CSS codes on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, strictly under standard Lean axioms:

1. **Deterministic query rules and randomized local testers**:
   * `InformationTheory.LocalQueryRule`: a non-adaptive $q$-query rule on $\alpha^\iota$ specified
     by $q$ query positions `queries : Fin q → ι` and a local Boolean decision predicate
     `decideView : (Fin q → α) → Bool`, with evaluation `InformationTheory.LocalQueryRule.accepts`.
   * `InformationTheory.LocalTester`: a randomized $q$-query local tester modeled as a probability
     mass function `dist : PMF (LocalQueryRule α ι q)`, with acceptance and rejection probabilities
     `InformationTheory.LocalTester.acceptProb` and `InformationTheory.LocalTester.rejectProb`
     summing to $1$.
2. **Locally testable codes and quantum CSS LTCs**:
   * `InformationTheory.IsLocallyTestableCode`: a code $C \subseteq \alpha^\iota$ is a $q$-query
     locally testable code with soundness parameter $\rho$ if there exists a randomized $q$-query
     local tester that accepts every codeword $w \in C$ with probability $1$ (completeness) and
     rejects every non-codeword $w \notin C$ with probability at least
     $\rho \cdot \Delta(w, C) / |\iota|$ (soundness).
   * `InformationTheory.IsLocallyTestableCSSCode`: a quantum CSS code
     $Q : \mathrm{TauCeti.CSSCode}\ F\ \iota\ \rho_X\ \rho_Z$ whose classical codes
     $Q.\mathrm{codeX}$ and $Q.\mathrm{codeZ}$ are both $q$-query locally testable with soundness
     $\rho$.
   * Structural monotonicity in the query budget `IsLocallyTestableCode.mono_queries` and
     antitonicity in the soundness parameter `IsLocallyTestableCode.anti_soundness`.
3. **Concrete realizations and sharpness witnesses**:
   * `InformationTheory.isLocallyTestableCode_univ`: the full ambient space is $0$-query locally
     testable for any soundness parameter.
   * `InformationTheory.isLocallyTestableCode_singleParityCheckCode_fin_three_zmod_two` and
     `InformationTheory.not_isLocallyTestableCode_singleParityCheckCode_fin_three_zmod_two_two`:
     the binary $[3, 2, 2]$ single-parity-check code is a $3$-query LTC with soundness $1$ (and
     hence $1/4$) but is not a $2$-query LTC for any positive soundness $\rho > 0$.
   * `InformationTheory.steaneTauCetiCSSCode`,
     `InformationTheory.logicalQubits_steaneTauCetiCSSCode`,
     `InformationTheory.distX_steaneTauCetiCSSCode`,
     `InformationTheory.distZ_steaneTauCetiCSSCode`,
     `InformationTheory.minDist_steaneTauCetiCSSCode`,
     `InformationTheory.isLocallyTestableCode_steaneCode`, and
     `InformationTheory.isLocallyTestableCSSCode_steaneTauCetiCSSCode`: the Steane
     $\llbracket 7, 1, 3 \rrbracket$ binary CSS code is a non-degenerate $4$-query quantum LTC
     with soundness $1/4$ (and nontrivial proper check code $C_X \ne \top$).

## Main declarations

* `InformationTheory.LocalQueryRule`, `InformationTheory.LocalQueryRule.accepts`,
  `InformationTheory.LocalTester`, `InformationTheory.LocalTester.acceptProb`,
  `InformationTheory.LocalTester.rejectProb`,
  `InformationTheory.LocalTester.acceptProb_add_rejectProb`,
  `InformationTheory.LocalTester.acceptProb_eq_one_iff`.
* `InformationTheory.IsLocallyTestableCode`, `InformationTheory.isLocallyTestableCode_def`,
  `InformationTheory.isLocallyTestableCode_iff`,
  `InformationTheory.IsLocallyTestableCode.mono_queries`,
  `InformationTheory.IsLocallyTestableCode.anti_soundness`,
  `InformationTheory.IsLocallyTestableCSSCode`, `InformationTheory.isLocallyTestableCSSCode_def`,
  `InformationTheory.isLocallyTestableCSSCode_iff`,
  `InformationTheory.IsLocallyTestableCSSCode.dual`.
* `InformationTheory.isLocallyTestableCode_univ`,
  `InformationTheory.isLocallyTestableCode_singleParityCheckCode_fin_three_zmod_two`,
  `InformationTheory.not_isLocallyTestableCode_singleParityCheckCode_fin_three_zmod_two_two`,
  `InformationTheory.steaneTauCetiCSSCode`,
  `InformationTheory.logicalQubits_steaneTauCetiCSSCode`,
  `InformationTheory.distX_steaneTauCetiCSSCode`,
  `InformationTheory.distZ_steaneTauCetiCSSCode`,
  `InformationTheory.minDist_steaneTauCetiCSSCode`,
  `InformationTheory.isLocallyTestableCode_steaneCode`,
  `InformationTheory.isLocallyTestableCSSCode_steaneTauCetiCSSCode`.
-/

public section

noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### 1. Deterministic Query Rules and Randomized Local Testers -/

section LocalTesters

universe u v

/-- A deterministic non-adaptive $q$-query local rule on words `w : ι → α`: specifies $q$ query
positions `queries : Fin q → ι` and a Boolean acceptance decision
`decideView : (Fin q → α) → Bool` on the queried symbols. -/
@[ext]
structure LocalQueryRule (α : Type u) (ι : Type v) (q : ℕ) where
  /-- The $q$ coordinate positions queried by the rule. -/
  queries : Fin q → ι
  /-- Acceptance decision on the $q$-symbol local view. -/
  decideView : (Fin q → α) → Bool

/-- Whether a deterministic query rule `R` accepts the word `w : ι → α`. -/
def LocalQueryRule.accepts {α : Type u} {ι : Type v} {q : ℕ}
    (R : LocalQueryRule α ι q) (w : ι → α) : Bool :=
  R.decideView (w ∘ R.queries)

/-- Evaluation lemma for `LocalQueryRule.accepts`. -/
@[simp]
theorem LocalQueryRule.accepts_apply {α : Type u} {ι : Type v} {q : ℕ}
    (R : LocalQueryRule α ι q) (w : ι → α) :
    R.accepts w = R.decideView (w ∘ R.queries) := by rfl

/-- A randomized non-adaptive $q$-query local tester on `ι → α`, modeled as a probability mass
function over deterministic $q$-query rules `LocalQueryRule α ι q`. -/
@[ext]
structure LocalTester (α : Type u) (ι : Type v) (q : ℕ) where
  /-- Probability distribution over deterministic $q$-query rules. -/
  dist : PMF (LocalQueryRule α ι q)

/-- The acceptance probability $\mathbb{P}[T(w) = \mathrm{accept}] \in \mathbb{R}$ of the local
tester `T` on input word `w : ι → α`. -/
def LocalTester.acceptProb {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) : ℝ :=
  ((T.dist.map (fun R ↦ R.accepts w)) true).toReal

/-- The rejection probability $\mathbb{P}[T(w) = \mathrm{reject}] \in \mathbb{R}$ of the local
tester `T` on input word `w : ι → α`. -/
def LocalTester.rejectProb {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) : ℝ :=
  ((T.dist.map (fun R ↦ R.accepts w)) false).toReal

/-- Definitional expansion of `LocalTester.acceptProb`. -/
theorem LocalTester.acceptProb_def {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) :
    T.acceptProb w = ((T.dist.map (fun R ↦ R.accepts w)) true).toReal := by rfl

/-- Definitional expansion of `LocalTester.rejectProb`. -/
theorem LocalTester.rejectProb_def {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) :
    T.rejectProb w = ((T.dist.map (fun R ↦ R.accepts w)) false).toReal := by rfl

/-- Acceptance probability is nonnegative. -/
theorem LocalTester.acceptProb_nonneg {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) : 0 ≤ T.acceptProb w :=
  ENNReal.toReal_nonneg

/-- Rejection probability is nonnegative. -/
theorem LocalTester.rejectProb_nonneg {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) : 0 ≤ T.rejectProb w :=
  ENNReal.toReal_nonneg

/-- Acceptance and rejection probabilities of a local tester sum to `1`. -/
theorem LocalTester.acceptProb_add_rejectProb {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) :
    T.acceptProb w + T.rejectProb w = 1 := by
  let p : PMF Bool := T.dist.map (fun R ↦ R.accepts w)
  have hsum : p true + p false = 1 := by
    have htsum : ∑' b : Bool, p b = 1 := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at htsum
    exact htsum
  have htrue : p true ≠ ⊤ := PMF.apply_ne_top p true
  have hfalse : p false ≠ ⊤ := PMF.apply_ne_top p false
  rw [LocalTester.acceptProb_def, LocalTester.rejectProb_def]
  change (p true).toReal + (p false).toReal = 1
  rw [← ENNReal.toReal_add htrue hfalse, hsum, ENNReal.toReal_one]

/-- Rejection probability equals `1 - T.acceptProb w`. -/
theorem LocalTester.rejectProb_eq_one_sub_acceptProb {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) :
    T.rejectProb w = 1 - T.acceptProb w := by
  have h := T.acceptProb_add_rejectProb w
  linarith

/-- Acceptance probability is at most `1`. -/
theorem LocalTester.acceptProb_le_one {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) : T.acceptProb w ≤ 1 := by
  have h := T.acceptProb_add_rejectProb w
  have hr := T.rejectProb_nonneg w
  linarith

/-- Rejection probability is at most `1`. -/
theorem LocalTester.rejectProb_le_one {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) : T.rejectProb w ≤ 1 := by
  have h := T.acceptProb_add_rejectProb w
  have ha := T.acceptProb_nonneg w
  linarith

/-- A local tester accepts `w` with probability `1` if and only if every rule in its support
accepts `w`. -/
theorem LocalTester.acceptProb_eq_one_iff {α : Type u} {ι : Type v} {q : ℕ}
    (T : LocalTester α ι q) (w : ι → α) :
    T.acceptProb w = 1 ↔ ∀ R ∈ T.dist.support, R.accepts w = true := by
  let p : PMF Bool := T.dist.map (fun R ↦ R.accepts w)
  have htrue_ne_top : p true ≠ ⊤ := PMF.apply_ne_top p true
  rw [LocalTester.acceptProb_def]
  change (p true).toReal = 1 ↔ ∀ R ∈ T.dist.support, R.accepts w = true
  rw [← ENNReal.toReal_one, ENNReal.toReal_eq_toReal_iff' htrue_ne_top ENNReal.one_ne_top,
    PMF.apply_eq_one_iff, PMF.support_map]
  constructor
  · intro hsupp R hR
    have hmem : R.accepts w ∈ ({true} : Set Bool) := hsupp ▸ ⟨R, hR, rfl⟩
    exact Set.mem_singleton_iff.mp hmem
  · intro hall
    ext b
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact hall R hR
    · rintro rfl
      obtain ⟨R, hR⟩ := T.dist.support_nonempty
      exact ⟨R, hR, hall R hR⟩

/-- Acceptance probability of a deterministic (`PMF.pure`) local tester. -/
@[simp]
theorem LocalTester.acceptProb_pure {α : Type u} {ι : Type v} {q : ℕ}
    (R : LocalQueryRule α ι q) (w : ι → α) :
    (⟨PMF.pure R⟩ : LocalTester α ι q).acceptProb w = if R.accepts w = true then 1 else 0 := by
  rw [LocalTester.acceptProb_def, PMF.pure_map]
  cases h : R.accepts w <;> simp

/-- Rejection probability of a deterministic (`PMF.pure`) local tester. -/
@[simp]
theorem LocalTester.rejectProb_pure {α : Type u} {ι : Type v} {q : ℕ}
    (R : LocalQueryRule α ι q) (w : ι → α) :
    (⟨PMF.pure R⟩ : LocalTester α ι q).rejectProb w = if R.accepts w = false then 1 else 0 := by
  rw [LocalTester.rejectProb_def, PMF.pure_map]
  cases h : R.accepts w <;> simp

end LocalTesters

/-! ### 2. Locally Testable Classical Codes and Quantum CSS Codes -/

section LocallyTestableCodes

universe u v w₁ w₂

/-- A code $C \subseteq \alpha^\iota$ is a *$q$-query locally testable code* with soundness
parameter $\rho \in \mathbb{R}$ if there exists a randomized $q$-query local tester
`T : LocalTester α ι q` satisfying:
1. **Completeness**: if $w \in C$ then `T.acceptProb w = 1`, and
2. **Soundness**: if $w \notin C$ then
   `ρ * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) ≤ T.rejectProb w`. -/
def IsLocallyTestableCode {α : Type u} {ι : Type v} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (q : ℕ) (ρ : ℝ) : Prop :=
  ∃ T : LocalTester α ι q,
    (∀ w ∈ C, T.acceptProb w = 1) ∧
    (∀ w ∉ C, ρ * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) ≤ T.rejectProb w)

/-- Definitional expansion of `IsLocallyTestableCode`. -/
theorem isLocallyTestableCode_def {α : Type u} {ι : Type v} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (q : ℕ) (ρ : ℝ) :
    IsLocallyTestableCode C q ρ =
      (∃ T : LocalTester α ι q,
        (∀ w ∈ C, T.acceptProb w = 1) ∧
        (∀ w ∉ C,
          ρ * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) ≤ T.rejectProb w)) := by
  rfl

/-- Characterization of `IsLocallyTestableCode`. -/
@[grind =]
theorem isLocallyTestableCode_iff {α : Type u} {ι : Type v} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (q : ℕ) (ρ : ℝ) :
    IsLocallyTestableCode C q ρ ↔
      ∃ T : LocalTester α ι q,
        (∀ w ∈ C, T.acceptProb w = 1) ∧
        (∀ w ∉ C,
          ρ * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) ≤ T.rejectProb w) := by
  exact Iff.rfl

/-- Local testability is antitone in the soundness parameter: decreasing $\rho$ preserves
`IsLocallyTestableCode`. -/
theorem IsLocallyTestableCode.anti_soundness {α : Type u} {ι : Type v} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {q : ℕ} {ρ ρ' : ℝ}
    (h : IsLocallyTestableCode C q ρ) (hρ : ρ' ≤ ρ) :
    IsLocallyTestableCode C q ρ' := by
  obtain ⟨T, hcomp, hsound⟩ := h
  refine ⟨T, hcomp, fun w hw ↦ ?_⟩
  have hnonneg : 0 ≤ (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) := by positivity
  calc ρ' * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ)
    _ = ρ' * ((TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ)) := mul_div_assoc _ _ _
    _ ≤ ρ * ((TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ)) :=
        mul_le_mul_of_nonneg_right hρ hnonneg
    _ = ρ * (TauCeti.hammingDistInf w C : ℝ) / (Fintype.card ι : ℝ) := (mul_div_assoc _ _ _).symm
    _ ≤ T.rejectProb w := hsound w hw

/-- Local testability on a nonempty coordinate set is monotone in the query budget `q`. -/
theorem IsLocallyTestableCode.mono_queries {α : Type u} {ι : Type v} [Fintype ι] [Nonempty ι]
    [DecidableEq α] {C : Set (ι → α)} {q q' : ℕ} {ρ : ℝ}
    (h : IsLocallyTestableCode C q ρ) (hq : q ≤ q') :
    IsLocallyTestableCode C q' ρ := by
  obtain ⟨T, hcomp, hsound⟩ := h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let pad : LocalQueryRule α ι q → LocalQueryRule α ι q' := fun R ↦
    { queries := fun j ↦ if hj : j.1 < q then R.queries ⟨j.1, hj⟩ else i₀
      decideView := fun v ↦ R.decideView (fun j : Fin q ↦ v ⟨j.1, lt_of_lt_of_le j.2 hq⟩) }
  have hpad : ∀ (R : LocalQueryRule α ι q) (w : ι → α), (pad R).accepts w = R.accepts w := by
    intro R w
    simp only [LocalQueryRule.accepts_apply, pad]
    congr 1
    ext j
    simp [j.2]
  let T' : LocalTester α ι q' := ⟨T.dist.map pad⟩
  have hmap : ∀ w : ι → α,
      T'.dist.map (fun R ↦ R.accepts w) = T.dist.map (fun R ↦ R.accepts w) := by
    intro w
    change (T.dist.map pad).map (fun R ↦ R.accepts w) = _
    rw [PMF.map_comp]
    congr 1
    ext R
    exact hpad R w
  refine ⟨T', fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [LocalTester.acceptProb_def, hmap w]
    exact hcomp w hw
  · rw [LocalTester.rejectProb_def, hmap w]
    exact hsound w hw

/-- A quantum CSS code `Q : TauCeti.CSSCode F ι ρX ρZ` is a *$q$-query locally testable quantum CSS
code* with soundness $\rho$ if both of its classical component codes `Q.codeX` and `Q.codeZ` are
$q$-query locally testable with soundness $\rho$. -/
def IsLocallyTestableCSSCode {F : Type u} {ι : Type v} {ρX : Type w₁} {ρZ : Type w₂}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode F ι ρX ρZ) (q : ℕ) (ρ : ℝ) : Prop :=
  IsLocallyTestableCode (Q.codeX : Set (ι → F)) q ρ ∧
  IsLocallyTestableCode (Q.codeZ : Set (ι → F)) q ρ

/-- Definitional expansion of `IsLocallyTestableCSSCode`. -/
theorem isLocallyTestableCSSCode_def {F : Type u} {ι : Type v} {ρX : Type w₁} {ρZ : Type w₂}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode F ι ρX ρZ) (q : ℕ) (ρ : ℝ) :
    IsLocallyTestableCSSCode Q q ρ =
      (IsLocallyTestableCode (Q.codeX : Set (ι → F)) q ρ ∧
       IsLocallyTestableCode (Q.codeZ : Set (ι → F)) q ρ) := by
  rfl

/-- Characterization of `IsLocallyTestableCSSCode`. -/
@[grind =]
theorem isLocallyTestableCSSCode_iff {F : Type u} {ι : Type v} {ρX : Type w₁} {ρZ : Type w₂}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode F ι ρX ρZ) (q : ℕ) (ρ : ℝ) :
    IsLocallyTestableCSSCode Q q ρ ↔
      IsLocallyTestableCode (Q.codeX : Set (ι → F)) q ρ ∧
      IsLocallyTestableCode (Q.codeZ : Set (ι → F)) q ρ := by
  exact Iff.rfl

/-- Local testability of a CSS code is preserved under $X$/$Z$ duality. -/
theorem IsLocallyTestableCSSCode.dual {F : Type u} {ι : Type v} {ρX : Type w₁} {ρZ : Type w₂}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {Q : TauCeti.CSSCode F ι ρX ρZ} {q : ℕ} {ρ : ℝ}
    (h : IsLocallyTestableCSSCode Q q ρ) :
    IsLocallyTestableCSSCode Q.dual q ρ :=
  ⟨h.2, h.1⟩

/-- Antitonicity of `IsLocallyTestableCSSCode` in the soundness parameter. -/
theorem IsLocallyTestableCSSCode.anti_soundness
    {F : Type u} {ι : Type v} {ρX : Type w₁} {ρZ : Type w₂}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {Q : TauCeti.CSSCode F ι ρX ρZ} {q : ℕ} {ρ ρ' : ℝ}
    (h : IsLocallyTestableCSSCode Q q ρ) (hρ : ρ' ≤ ρ) :
    IsLocallyTestableCSSCode Q q ρ' :=
  ⟨h.1.anti_soundness hρ, h.2.anti_soundness hρ⟩

end LocallyTestableCodes

/-! ### 3. Concrete Witnesses and Query-Complexity Sharpness -/

section ConcreteWitnesses

universe u v

/-- The full ambient space `Set.univ : Set (ι → α)` is $0$-query locally testable for every
soundness parameter $\rho \in \mathbb{R}$. -/
@[simp]
theorem isLocallyTestableCode_univ {α : Type u} {ι : Type v} [Fintype ι] [DecidableEq α]
    (ρ : ℝ) :
    IsLocallyTestableCode (Set.univ : Set (ι → α)) 0 ρ := by
  let R₀ : LocalQueryRule α ι 0 := ⟨Fin.elim0, fun _ ↦ true⟩
  refine ⟨⟨PMF.pure R₀⟩, fun w _ ↦ ?_, fun w hw ↦ (hw (Set.mem_univ w)).elim⟩
  simp [R₀]

/-- The binary $[3, 2, 2]$ single-parity-check code is a $3$-query locally testable code with
soundness $1$ (and hence with soundness $1/4$). -/
theorem isLocallyTestableCode_singleParityCheckCode_fin_three_zmod_two :
    IsLocallyTestableCode
      ((TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) : Set (Fin 3 → ZMod 2)) 3 1 := by
  let R : LocalQueryRule (ZMod 2) (Fin 3) 3 :=
    ⟨id, fun v ↦ decide (∑ i : Fin 3, v i = 0)⟩
  refine ⟨⟨PMF.pure R⟩, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hsum : ∑ i : Fin 3, w i = 0 := by
      simpa [TauCeti.mem_singleParityCheckCode] using hw
    simp [R, hsum]
  · have hsum : ∑ i : Fin 3, w i ≠ 0 := by
      simpa [TauCeti.mem_singleParityCheckCode] using hw
    have hrej : (⟨PMF.pure R⟩ : LocalTester (ZMod 2) (Fin 3) 3).rejectProb w = 1 := by
      simp [R, hsum]
    rw [hrej, Fintype.card_fin]
    have hdist_le : TauCeti.hammingDistInf w
        ((TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
          TauCeti.LinearCode (ZMod 2) (Fin 3)) : Set (Fin 3 → ZMod 2)) ≤ 3 := by
      calc TauCeti.hammingDistInf w _
        _ ≤ hammingDist w 0 := TauCeti.hammingDistInf_le (Submodule.zero_mem _)
        _ ≤ Fintype.card (Fin 3) := by
          rw [hammingDist_zero_right]
          exact hammingNorm_le_card_fintype
        _ = 3 := Fintype.card_fin 3
    have hdist_real : (TauCeti.hammingDistInf w
        ((TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
          TauCeti.LinearCode (ZMod 2) (Fin 3)) : Set (Fin 3 → ZMod 2)) : ℝ) ≤ 3 := by
      exact_mod_cast hdist_le
    linarith

/-- Sharpness of query complexity: for every positive soundness parameter $\rho > 0$, the binary
$[3, 2, 2]$ single-parity-check code is *not* $2$-query locally testable. -/
theorem not_isLocallyTestableCode_singleParityCheckCode_fin_three_zmod_two_two
    {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsLocallyTestableCode
      ((TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) : Set (Fin 3 → ZMod 2)) 2 ρ := by
  let C : Set (Fin 3 → ZMod 2) :=
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : TauCeti.LinearCode (ZMod 2) (Fin 3))
  rintro ⟨T, hcomp, hsound⟩
  -- Any 2-query rule that accepts every codeword in `C` must accept every word `w`, because any 2
  -- coordinates of `w` extend to a codeword of `C`.
  have hacc_all : ∀ w : Fin 3 → ZMod 2, T.acceptProb w = 1 := by
    intro w
    rw [LocalTester.acceptProb_eq_one_iff]
    intro R hR
    have hex_j : ∃ j : Fin 3, j ≠ R.queries 0 ∧ j ≠ R.queries 1 := by
      by_contra! hall
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ {R.queries 0, R.queries 1} := by
        intro x _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h0 : x = R.queries 0
        · exact Or.inl h0
        · exact Or.inr (hall x h0)
      have hc : (Finset.univ : Finset (Fin 3)).card ≤
          ({R.queries 0, R.queries 1} : Finset (Fin 3)).card :=
        Finset.card_le_card hsub
      have hle : ({R.queries 0, R.queries 1} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
      simp at hc
      omega
    obtain ⟨j, hj0, hj1⟩ := hex_j
    let c : Fin 3 → ZMod 2 := fun i ↦ if i = j then w i + ∑ k : Fin 3, w k else w i
    have hc_mem : c ∈ C := by
      change c ∈ TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
      rw [TauCeti.mem_singleParityCheckCode]
      have hsum : ∑ i : Fin 3, c i = (∑ i : Fin 3, w i) + (∑ k : Fin 3, w k) := by
        conv_lhs => rw [← Finset.add_sum_erase _ c (Finset.mem_univ j)]
        have herase : ∑ i ∈ Finset.univ.erase j, c i = ∑ i ∈ Finset.univ.erase j, w i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [c, (Finset.mem_erase.mp hi).1]
        rw [herase]
        simp only [c, ↓reduceIte]
        rw [add_assoc, add_comm (∑ k : Fin 3, w k), ← add_assoc,
          Finset.add_sum_erase _ w (Finset.mem_univ j)]
      rw [hsum]
      exact CharTwo.add_self_eq_zero _
    have hcomp_c : R.accepts c = true := (T.acceptProb_eq_one_iff c).mp (hcomp c hc_mem) R hR
    have hcomp_eq : w ∘ R.queries = c ∘ R.queries := by
      ext k
      fin_cases k
      · simp [c, hj0.symm]
      · simp [c, hj1.symm]
    rw [LocalQueryRule.accepts_apply, hcomp_eq]
    exact hcomp_c
  let w₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
  have hw₀ : w₀ ∉ C := by
    change w₀ ∉ TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
    rw [TauCeti.mem_singleParityCheckCode]
    decide
  have hrej0 : T.rejectProb w₀ = 0 := by
    rw [T.rejectProb_eq_one_sub_acceptProb, hacc_all w₀, sub_self]
  have hdist_pos : 0 < TauCeti.hammingDistInf w₀ C := by
    have hne : ((hammingDist w₀) '' C).Nonempty :=
      ⟨hammingDist w₀ 0, ⟨0, Submodule.zero_mem _, rfl⟩⟩
    obtain ⟨c, hc, hEq⟩ := Nat.sInf_mem hne
    rw [TauCeti.hammingDistInf_def, ← hEq]
    have hne_cw : w₀ ≠ c := fun h ↦ hw₀ (h ▸ hc)
    exact hammingDist_pos.mpr hne_cw
  have hsound_w₀ := hsound w₀ hw₀
  rw [hrej0, Fintype.card_fin] at hsound_w₀
  have hpos_lhs : (0 : ℝ) < ρ * (TauCeti.hammingDistInf w₀ C : ℝ) / (3 : ℝ) := by
    have hd : (0 : ℝ) < (TauCeti.hammingDistInf w₀ C : ℝ) := Nat.cast_pos.mpr hdist_pos
    positivity
  linarith

/-- The Steane $\llbracket 7, 1, 3 \rrbracket$ binary CSS code presented as a `TauCeti.CSSCode`,
using the `[7, 4, 3]` Hamming parity-check matrix `InformationTheory.steaneParityCheck`. -/
def steaneTauCetiCSSCode : TauCeti.CSSCode (ZMod 2) (Fin 7) (Fin 3) (Fin 3) where
  checkX := steaneParityCheck
  checkZ := steaneParityCheck
  comm := steaneCSSCode.comm

/-- The Steane `TauCeti.CSSCode` has `1` logical qubit. -/
theorem logicalQubits_steaneTauCetiCSSCode : steaneTauCetiCSSCode.logicalQubits = 1 := by
  have h := logicalDim_steaneCSSCode
  rw [CSSCode.logicalDim_eq_card_sub_rank] at h
  rw [TauCeti.CSSCode.logicalQubits_def]
  exact h

/-- The Steane `TauCeti.CSSCode` has $X$-distance `3`. -/
theorem distX_steaneTauCetiCSSCode : steaneTauCetiCSSCode.distX = 3 := by
  have hmin := minDistance_steaneCSSCode
  have hset : {d : ℕ | ∃ x ∈ steaneTauCetiCSSCode.codeX,
        x ∉ steaneTauCetiCSSCode.stabX ∧ hammingNorm x = d} =
      hammingNorm '' steaneCSSCode.nontrivialLogicalSet := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_image, CSSCode.mem_nontrivialLogicalSet_iff,
      CSSCode.mem_nontrivialXLogicalSet_iff, CSSCode.mem_nontrivialZLogicalSet_iff]
    refine exists_congr fun x ↦ ?_
    have hX : steaneTauCetiCSSCode.codeX = steaneParityCheck.checkedBy := rfl
    have hS : steaneTauCetiCSSCode.stabX = steaneParityCheck.generatedBy := rfl
    have hZ : steaneCSSCode.zCode = steaneParityCheck.checkedBy := rfl
    have hX' : steaneCSSCode.xCode = steaneParityCheck.checkedBy := rfl
    have hSX : steaneCSSCode.xStabilizer = steaneParityCheck.generatedBy := rfl
    have hSZ : steaneCSSCode.zStabilizer = steaneParityCheck.generatedBy := rfl
    rw [hX, hS, hZ, hX', hSX, hSZ]
    tauto
  rw [TauCeti.CSSCode.distX_def, hset]
  exact hmin

/-- The Steane `TauCeti.CSSCode` has $Z$-distance `3`. -/
theorem distZ_steaneTauCetiCSSCode : steaneTauCetiCSSCode.distZ = 3 :=
  distX_steaneTauCetiCSSCode

/-- The Steane `TauCeti.CSSCode` has quantum minimum distance `3`. -/
theorem minDist_steaneTauCetiCSSCode : steaneTauCetiCSSCode.minDist = 3 := by
  rw [TauCeti.CSSCode.minDist_def, distX_steaneTauCetiCSSCode, distZ_steaneTauCetiCSSCode,
    min_self]

/-- The $X$- and $Z$-component codes of `steaneTauCetiCSSCode` coincide. -/
theorem steaneTauCetiCSSCode_codeX_eq_codeZ :
    steaneTauCetiCSSCode.codeX = steaneTauCetiCSSCode.codeZ := by rfl

/-- The classical `[7, 4, 3]` Hamming code underlying `steaneTauCetiCSSCode` is a proper subspace
of `(ZMod 2)^7`. -/
theorem steaneTauCetiCSSCode_codeX_ne_top : steaneTauCetiCSSCode.codeX ≠ ⊤ := by
  intro htop
  have hmem : (![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) ∈ steaneTauCetiCSSCode.codeX := by
    rw [htop]
    exact Submodule.mem_top
  rw [TauCeti.CSSCode.mem_codeX_iff] at hmem
  have h0 : (steaneParityCheck *ᵥ (![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2)) 0 = 0 :=
    congrFun hmem 0
  revert h0
  decide

/-- The nonzero linear combination vector in `(ZMod 2)^3` indexed by `a : Fin 7` (encoding `a + 1`
in binary). -/
private def steaneCoeff (a : Fin 7) : Fin 3 → ZMod 2 :=
  fun i ↦ if (a.1 + 1).testBit i.1 then 1 else 0

/-- The 4-element support of the dual codeword `(steaneCoeff a) ᵥ* steaneParityCheck` in the
`[7, 3, 4]` binary simplex code. -/
private def steaneCheckPositions (a : Fin 7) : Fin 4 → Fin 7 :=
  match a with
  | ⟨0, _⟩ => ![0, 2, 4, 6]
  | ⟨1, _⟩ => ![1, 2, 5, 6]
  | ⟨2, _⟩ => ![0, 1, 4, 5]
  | ⟨3, _⟩ => ![3, 4, 5, 6]
  | ⟨4, _⟩ => ![0, 2, 3, 5]
  | ⟨5, _⟩ => ![1, 2, 3, 4]
  | ⟨6, _⟩ => ![0, 1, 3, 6]

/-- The 4-query local rule checking the `a`-th nonzero dual codeword of the `[7, 4, 3]` binary
Hamming code. -/
private def steaneCheckRule (a : Fin 7) : LocalQueryRule (ZMod 2) (Fin 7) 4 where
  queries := steaneCheckPositions a
  decideView v := decide (∑ k : Fin 4, v k = 0)

/-- The uniform probability mass function over `Fin 7`. -/
private def uniformFin7PMF : PMF (Fin 7) :=
  PMF.ofFintype (fun _ ↦ (7 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- The indicator of `steaneCheckPositions a` matches the dual codeword
`(steaneCoeff a) ᵥ* steaneParityCheck`. -/
private theorem steaneCoeff_vecMul_eq_indicator (a j : Fin 7) :
    (steaneCoeff a ᵥ* steaneParityCheck) j =
      ∑ k : Fin 4, if steaneCheckPositions a k = j then (1 : ZMod 2) else 0 := by
  revert a j
  decide

/-- Summing `w` over `steaneCheckPositions a` equals
`steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w)`. -/
private theorem sum_steaneCheckPositions_eq_dotProduct (a : Fin 7) (w : Fin 7 → ZMod 2) :
    ∑ k : Fin 4, w (steaneCheckPositions a k) = steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec]
  change ∑ k : Fin 4, w (steaneCheckPositions a k) =
    ∑ j : Fin 7, (steaneCoeff a ᵥ* steaneParityCheck) j * w j
  have h1 : ∀ j : Fin 7, (steaneCoeff a ᵥ* steaneParityCheck) j * w j =
      ∑ k : Fin 4, if steaneCheckPositions a k = j then w j else 0 := by
    intro j
    rw [steaneCoeff_vecMul_eq_indicator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Every nonzero syndrome `s : Fin 3 → ZMod 2` has nonzero dot product with exactly `4` of the
`7` nonzero vectors `steaneCoeff a`. -/
private theorem card_filter_steaneCoeff_dotProduct_ne_zero
    {s : Fin 3 → ZMod 2} (hs : s ≠ 0) :
    (Finset.univ.filter fun a : Fin 7 ↦ steaneCoeff a ⬝ᵥ s ≠ 0).card = 4 := by
  revert s hs
  decide

/-- The `[7, 4, 3]` binary Hamming code `steaneTauCetiCSSCode.codeX` is a $4$-query locally
testable code with soundness $1/4$ (witnessed by sampling uniformly from the $7$ nonzero weight-$4$
dual parity checks of the `[7, 3, 4]` simplex code). -/
theorem isLocallyTestableCode_steaneCode :
    IsLocallyTestableCode (steaneTauCetiCSSCode.codeX : Set (Fin 7 → ZMod 2)) 4 (1 / 4) := by
  let T : LocalTester (ZMod 2) (Fin 7) 4 := ⟨uniformFin7PMF.map steaneCheckRule⟩
  refine ⟨T, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [LocalTester.acceptProb_eq_one_iff]
    intro R hR
    rw [PMF.support_map] at hR
    obtain ⟨a, _, rfl⟩ := hR
    have hmul : steaneParityCheck *ᵥ w = 0 := (TauCeti.CSSCode.mem_codeX_iff _).mp hw
    simp only [LocalQueryRule.accepts_apply, steaneCheckRule, Function.comp_apply,
      sum_steaneCheckPositions_eq_dotProduct, hmul, dotProduct_zero, decide_true]
  · have hmul_ne : steaneParityCheck *ᵥ w ≠ 0 := by
      intro h0
      exact hw ((TauCeti.CSSCode.mem_codeX_iff _).mpr h0)
    have hrej : T.rejectProb w = (4 : ℝ) / 7 := by
      rw [LocalTester.rejectProb_def]
      have hcomp : T.dist.map (fun R ↦ R.accepts w) =
          uniformFin7PMF.map
            (fun a ↦ decide (steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w) = 0)) := by
        change (uniformFin7PMF.map steaneCheckRule).map (fun R ↦ R.accepts w) = _
        rw [PMF.map_comp]
        congr 1
        ext a
        simp only [Function.comp_apply, LocalQueryRule.accepts_apply, steaneCheckRule,
          sum_steaneCheckPositions_eq_dotProduct]
      rw [hcomp, PMF.map_apply, tsum_fintype]
      have hsum : (∑ a : Fin 7,
            if false = decide (steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w) = 0)
            then uniformFin7PMF a else 0) =
          ((Finset.univ.filter fun a : Fin 7 ↦
            steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w) ≠ 0).card : ℝ≥0∞) * (7 : ℝ≥0∞)⁻¹ := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun a : Fin 7 ↦
              false = decide (steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w) = 0)) =
            (Finset.univ.filter fun a : Fin 7 ↦
              steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w) ≠ 0) := by
          ext a
          simp [eq_comm]
        rw [hfilt]
        have hconst : ∀ a : Fin 7, uniformFin7PMF a = (7 : ℝ≥0∞)⁻¹ := fun a ↦
          PMF.ofFintype_apply _ a
        simp [hconst, Finset.sum_const, nsmul_eq_mul]
      have hsum' : (∑ b : Fin 7,
            @ite ℝ≥0∞ (false = decide (steaneCoeff b ⬝ᵥ (steaneParityCheck *ᵥ w) = 0))
              (Classical.propDecidable _) (uniformFin7PMF b) 0) =
          (4 : ℝ≥0∞) * (7 : ℝ≥0∞)⁻¹ := by
        trans (∑ a : Fin 7,
          if false = decide (steaneCoeff a ⬝ᵥ (steaneParityCheck *ᵥ w) = 0)
          then uniformFin7PMF a else 0)
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hb : false = decide (steaneCoeff b ⬝ᵥ (steaneParityCheck *ᵥ w) = 0) <;>
            simp [hb]
        · rw [hsum, card_filter_steaneCoeff_dotProduct_ne_zero hmul_ne]
          norm_num
      rw [hsum', ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofNat, div_eq_mul_inv]
    rw [hrej, Fintype.card_fin]
    have hdist_le : TauCeti.hammingDistInf w
        (steaneTauCetiCSSCode.codeX : Set (Fin 7 → ZMod 2)) ≤ 7 := by
      calc TauCeti.hammingDistInf w _
        _ ≤ hammingDist w 0 := TauCeti.hammingDistInf_le (Submodule.zero_mem _)
        _ ≤ Fintype.card (Fin 7) := by
          rw [hammingDist_zero_right]
          exact hammingNorm_le_card_fintype
        _ = 7 := Fintype.card_fin 7
    have hdist_real : (TauCeti.hammingDistInf w
        (steaneTauCetiCSSCode.codeX : Set (Fin 7 → ZMod 2)) : ℝ) ≤ 7 := by
      exact_mod_cast hdist_le
    linarith

/-- The Steane $\llbracket 7, 1, 3 \rrbracket$ binary CSS code is a $4$-query locally testable
quantum CSS code with soundness $1/4$. -/
theorem isLocallyTestableCSSCode_steaneTauCetiCSSCode :
    IsLocallyTestableCSSCode steaneTauCetiCSSCode 4 (1 / 4) :=
  ⟨isLocallyTestableCode_steaneCode, isLocallyTestableCode_steaneCode⟩

end ConcreteWitnesses

end InformationTheory
