module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.ProbabilisticPolynomial.OrthogonalVectorsReduction
public import PaperLib.Computability.ProbabilisticPolynomial.StreamingDriver
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.StreamingController
import Mathlib.Analysis.Complex.Exponential

/-!
# Fine-Grained Time-Bounded Complexity, SETH, and Subquadratic Closest-Pair Refutations

This module develops instance-wise deterministic multi-stack Turing machine step bounds
(`Computability.DecidesWithinStepsOn`) restricted to domain subsets, formalizes both the width-$k$
Strong Exponential Time Hypothesis (`Computability.SETHFor`,
`Computability.StrongExponentialTimeHypothesis`) and the linear-clause CNF Strong Exponential Time
Hypothesis (`Computability.LinearClauseSETHFor`, `Computability.LinearClauseSETH`), establishes
unconditional `Turing.FinTM2` boundary phase transitions at $\delta = 0$, and proves that genuinely
subquadratic deterministic Bichromatic Hamming Closest Pair algorithms refute `LinearClauseSETH` on
$O(\log N)$-dimensional point sets and refute `StrongExponentialTimeHypothesis` under polynomial
dimension overhead.

## Main declarations

- `Computability.DecidesWithinStepsOn`: deterministic `Turing.FinTM2` decision predicate on a domain
  subset `S` within an instance-wise step bound `B : α → ℕ`, together with
  `Computability.decidesWithinStepsOn_univ_iff_inDTIME`.
- `Computability.SETHFor`, `Computability.StrongExponentialTimeHypothesis`: width-$k$ $k$-SAT
  exponential-time lower-bound hypothesis at exponent $\delta$ and universal $\delta < 1$ form.
- `Computability.LinearClauseSETHFor`, `Computability.LinearClauseSETH`: linear-clause ($m \le c n$)
  CNF-SAT exponential-time lower-bound hypothesis at exponent $\delta$ and universal $\delta < 1$
  form.
- `Computability.sethFor_of_nonpos`, `Computability.not_sethFor_zero`,
  `Computability.linearClauseSETHFor_of_nonpos`, `Computability.not_linearClauseSETHFor_zero`:
  sharp unconditional `Turing.FinTM2` boundary theorems at $\delta \le 0$ versus $\delta > 0$.
- `Computability.clauses_length_le_of_mem_kSATSet`: duplicate-free $k$-SAT clause-count bound
  `Φ.clauses.length ≤ (2 * Φ.numVars + 1) ^ k`.
- `Computability.not_linearClauseSETH_of_subquadratic_hammingClosestPair`,
  `Computability.not_strongExponentialTimeHypothesis_of_polyDim_hammingClosestPair`: conditional
  fine-grained refutations of `LinearClauseSETH` (under $2^{o(d)} \cdot N^{2 - \varepsilon}$ time on
  $d \le c_0 (\lfloor \log_2 N \rfloor + 1)$) and `StrongExponentialTimeHypothesis` (under
  $\mathrm{poly}(d) \cdot N^{2 - \varepsilon}$ time).
-/

public section

namespace Computability

open Turing StateTransition PaperLib.Computability
open scoped Nat

/-! ### 1. Instance-Wise Time-Bounded Decision on Domain Subsets -/

/-- Deterministic `Turing.FinTM2` decision of `L : Set α` restricted to a domain subset `S : Set α`
within an instance-wise step bound `B : α → ℕ` under input encoding `ea : α → List αΓ`. -/
def DecidesWithinStepsOn {α αΓ : Type} (ea : α → List αΓ) (S L : Set α) (B : α → ℕ) : Prop :=
  ∃ M : TM2ComputableAux αΓ Bool, ∀ x ∈ S, ∃ b : Bool,
    (x ∈ L ↔ b = true) ∧
      Nonempty (TM2OutputsInTime M.tm ((ea x).map M.inputAlphabet.invFun)
        (some ((encodeBool b).map M.outputAlphabet.invFun)) (B x))

/-- Definitional unfolding of `Computability.DecidesWithinStepsOn`. -/
lemma decidesWithinStepsOn_def {α αΓ : Type} (ea : α → List αΓ) (S L : Set α) (B : α → ℕ) :
    DecidesWithinStepsOn ea S L B =
      (∃ M : TM2ComputableAux αΓ Bool, ∀ x ∈ S, ∃ b : Bool,
        (x ∈ L ↔ b = true) ∧
          Nonempty (TM2OutputsInTime M.tm ((ea x).map M.inputAlphabet.invFun)
            (some ((encodeBool b).map M.outputAlphabet.invFun)) (B x))) := by rfl

/-- Equivalence characterization of `Computability.DecidesWithinStepsOn`. -/
@[simp, grind =]
lemma decidesWithinStepsOn_iff {α αΓ : Type} {ea : α → List αΓ} {S L : Set α} {B : α → ℕ} :
    DecidesWithinStepsOn ea S L B ↔
      ∃ M : TM2ComputableAux αΓ Bool, ∀ x ∈ S, ∃ b : Bool,
        (x ∈ L ↔ b = true) ∧
          Nonempty (TM2OutputsInTime M.tm ((ea x).map M.inputAlphabet.invFun)
            (some ((encodeBool b).map M.outputAlphabet.invFun)) (B x)) := by rfl

/-- Pointwise relaxation of the step bound on `S` preserves `DecidesWithinStepsOn`. -/
theorem DecidesWithinStepsOn.mono {α αΓ : Type} {ea : α → List αΓ} {S L : Set α}
    {B₁ B₂ : α → ℕ} (h : DecidesWithinStepsOn ea S L B₁) (hle : ∀ x ∈ S, B₁ x ≤ B₂ x) :
    DecidesWithinStepsOn ea S L B₂ := by
  rcases h with ⟨M, hM⟩
  refine ⟨M, fun x hx ↦ ?_⟩
  rcases hM x hx with ⟨b, hb, ⟨hout⟩⟩
  exact ⟨b, hb, ⟨hout.mono (hle x hx)⟩⟩

/-- Restricting the domain subset preserves `DecidesWithinStepsOn`. -/
theorem DecidesWithinStepsOn.anti_set {α αΓ : Type} {ea : α → List αΓ} {S₁ S₂ L : Set α}
    {B : α → ℕ} (h : DecidesWithinStepsOn ea S₂ L B) (hsub : S₁ ⊆ S₂) :
    DecidesWithinStepsOn ea S₁ L B := by
  rcases h with ⟨M, hM⟩
  exact ⟨M, fun x hx ↦ hM x (hsub hx)⟩

/-- On `Set.univ` with a length-indexed time function `x ↦ T (ea x).length`,
`DecidesWithinStepsOn` coincides with `Computability.InDTIME`. -/
theorem decidesWithinStepsOn_univ_iff_inDTIME {α αΓ : Type} (ea : α → List αΓ) (T : ℕ → ℕ)
    (L : Set α) :
    DecidesWithinStepsOn ea Set.univ L (fun x ↦ T (ea x).length) ↔ InDTIME ea T L := by
  rw [decidesWithinStepsOn_iff, inDTIME_def]
  constructor
  · rintro ⟨M, hM⟩
    classical
    refine ⟨fun x ↦ decide (x ∈ L), fun x ↦ decide_eq_true_iff.symm, ?_⟩
    rw [computableInTime_iff]
    refine ⟨{ toTM2ComputableAux := M
              time := T
              outputsFun := fun x ↦ ?_ }, fun _ ↦ le_rfl⟩
    have hMx := hM x (Set.mem_univ x)
    have hb := (Classical.choose_spec hMx).1
    have hout := Classical.choice (Classical.choose_spec hMx).2
    have hdb : decide (x ∈ L) = Classical.choose hMx := by
      rcases hbv : Classical.choose hMx with _ | _
      · rw [hbv] at hb
        exact decide_eq_false (fun hx ↦ Bool.noConfusion (hb.mp hx))
      · rw [hbv] at hb
        exact decide_eq_true (hb.mpr rfl)
    simpa only [hdb] using hout
  · rintro ⟨d, hd, hComp⟩
    rw [computableInTime_iff] at hComp
    rcases hComp with ⟨M, hT⟩
    refine ⟨M.toTM2ComputableAux, fun x _ ↦ ⟨d x, hd x, ⟨(M.outputsFun x).mono (hT _)⟩⟩⟩

/-! ### 2. Width-$k$ and Linear-Clause SETH and Unconditional Boundary Theorems -/

/-- Parameterized Strong Exponential Time Hypothesis for width-$k$ CNF formulas at exponent `δ`:
no deterministic `Turing.FinTM2` decides `cnfSATLanguage` on `kSATSet k` within
`C * ⌈2 ^ (δ * n)⌉₊` steps for any constant `C : ℕ`. -/
def SETHFor (k : ℕ) (δ : ℝ) : Prop :=
  ∀ C : ℕ, ¬ DecidesWithinStepsOn encodeBoundedCNF (kSATSet k) cnfSATLanguage
    (fun Φ ↦ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊)

/-- Definitional unfolding of `Computability.SETHFor`. -/
lemma sethFor_def (k : ℕ) (δ : ℝ) :
    SETHFor k δ =
      (∀ C : ℕ, ¬ DecidesWithinStepsOn encodeBoundedCNF (kSATSet k) cnfSATLanguage
        (fun Φ ↦ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊)) := by rfl

/-- Equivalence characterization of `Computability.SETHFor`. -/
@[simp, grind =]
lemma sethFor_iff {k : ℕ} {δ : ℝ} :
    SETHFor k δ ↔
      ∀ C : ℕ, ¬ DecidesWithinStepsOn encodeBoundedCNF (kSATSet k) cnfSATLanguage
        (fun Φ ↦ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊) := Iff.rfl

/-- The Strong Exponential Time Hypothesis (SETH): for every real exponent `δ < 1`, there exists a
clause width `k : ℕ` for which `k`-SAT cannot be decided in deterministic $O(2^{\delta n})$
steps. -/
def StrongExponentialTimeHypothesis : Prop :=
  ∀ δ : ℝ, δ < 1 → ∃ k : ℕ, SETHFor k δ

/-- Definitional unfolding of `Computability.StrongExponentialTimeHypothesis`. -/
lemma strongExponentialTimeHypothesis_def :
    StrongExponentialTimeHypothesis = (∀ δ : ℝ, δ < 1 → ∃ k : ℕ, SETHFor k δ) := by rfl

/-- Equivalence characterization of `Computability.StrongExponentialTimeHypothesis`. -/
@[simp, grind =]
lemma strongExponentialTimeHypothesis_iff :
    StrongExponentialTimeHypothesis ↔ ∀ δ : ℝ, δ < 1 → ∃ k : ℕ, SETHFor k δ := by rfl

/-- Parameterized Linear-Clause Strong Exponential Time Hypothesis for `c * n`-clause CNF formulas
at exponent `δ`: no deterministic `Turing.FinTM2` decides `cnfSATLanguage` on
`linearClauseCNFSet c` within `C * ⌈2 ^ (δ * n)⌉₊` steps for any constant `C : ℕ`. -/
def LinearClauseSETHFor (c : ℕ) (δ : ℝ) : Prop :=
  ∀ C : ℕ, ¬ DecidesWithinStepsOn encodeBoundedCNF (linearClauseCNFSet c) cnfSATLanguage
    (fun Φ ↦ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊)

/-- Definitional unfolding of `Computability.LinearClauseSETHFor`. -/
lemma linearClauseSETHFor_def (c : ℕ) (δ : ℝ) :
    LinearClauseSETHFor c δ =
      (∀ C : ℕ, ¬ DecidesWithinStepsOn encodeBoundedCNF (linearClauseCNFSet c)
        cnfSATLanguage (fun Φ ↦ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊)) := by rfl

/-- Equivalence characterization of `Computability.LinearClauseSETHFor`. -/
@[simp, grind =]
lemma linearClauseSETHFor_iff {c : ℕ} {δ : ℝ} :
    LinearClauseSETHFor c δ ↔
      ∀ C : ℕ, ¬ DecidesWithinStepsOn encodeBoundedCNF (linearClauseCNFSet c)
        cnfSATLanguage (fun Φ ↦ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊) := Iff.rfl

/-- The Linear-Clause Strong Exponential Time Hypothesis (CNF-SETH / Sparse SETH): for every real
exponent `δ < 1`, there exists `c : ℕ` such that CNF-SAT on formulas with at most `c * n` clauses
cannot be decided in deterministic $O(2^{\delta n})$ steps. -/
def LinearClauseSETH : Prop :=
  ∀ δ : ℝ, δ < 1 → ∃ c : ℕ, LinearClauseSETHFor c δ

/-- Definitional unfolding of `Computability.LinearClauseSETH`. -/
lemma linearClauseSETH_def :
    LinearClauseSETH = (∀ δ : ℝ, δ < 1 → ∃ c : ℕ, LinearClauseSETHFor c δ) := by rfl

/-- Equivalence characterization of `Computability.LinearClauseSETH`. -/
@[simp, grind =]
lemma linearClauseSETH_iff :
    LinearClauseSETH ↔ ∀ δ : ℝ, δ < 1 → ∃ c : ℕ, LinearClauseSETHFor c δ := by rfl

/-- `SETHFor` is monotone in the clause width `k`. -/
theorem SETHFor.mono_width {k₁ k₂ : ℕ} {δ : ℝ} (hk : k₁ ≤ k₂) (h : SETHFor k₁ δ) :
    SETHFor k₂ δ := by
  intro C hdec
  refine h C (hdec.anti_set fun Φ hΦ ↦ ?_)
  rw [mem_kSATSet_iff] at hΦ ⊢
  exact ⟨hΦ.1, fun c hc ↦ (hΦ.2 c hc).trans hk⟩

/-- `SETHFor` is antitone in the time exponent `δ`. -/
theorem SETHFor.anti_exp {k : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (h : SETHFor k δ₂) :
    SETHFor k δ₁ := by
  intro C hdec
  refine h C (hdec.mono fun Φ _ ↦ Nat.mul_le_mul_left C (Nat.ceil_mono ?_))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))

/-- `LinearClauseSETHFor` is monotone in the linear clause-density parameter `c`. -/
theorem LinearClauseSETHFor.mono_clauses {c₁ c₂ : ℕ} {δ : ℝ} (hc : c₁ ≤ c₂)
    (h : LinearClauseSETHFor c₁ δ) : LinearClauseSETHFor c₂ δ := by
  intro C hdec
  refine h C (hdec.anti_set fun Φ hΦ ↦ ?_)
  rw [mem_linearClauseCNFSet_iff] at hΦ ⊢
  exact hΦ.trans (Nat.mul_le_mul_right _ hc)

/-- `LinearClauseSETHFor` is antitone in the time exponent `δ`. -/
theorem LinearClauseSETHFor.anti_exp {c : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (h : LinearClauseSETHFor c δ₂) : LinearClauseSETHFor c δ₁ := by
  intro C hdec
  refine h C (hdec.mono fun Φ _ ↦ Nat.mul_le_mul_left C (Nat.ceil_mono ?_))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))

/-! #### Syntactic Pop-Bound & Exponential-vs-Polynomial Helpers -/

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private def stmtPopBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .pop _ _ q => stmtPopBound q + 1
  | .push _ _ q | .peek _ _ q | .load _ q => stmtPopBound q
  | .branch _ q₁ q₂ => max (stmtPopBound q₁) (stmtPopBound q₂)
  | .goto _ | .halt => 0

private lemma length_stk_le_stepAux_add_popBound {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    (S k).length ≤ ((TM2.stepAux s v S).stk k).length + stmtPopBound s := by
  induction s generalizing v S with
  | push k' f q ih =>
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [TM2.stepAux, stmtPopBound, Function.update_self, List.length_cons] at h ⊢
      omega
    · simpa only [TM2.stepAux, stmtPopBound, Function.update_of_ne hk] using h
  | peek k' f q ih =>
    simpa only [TM2.stepAux, stmtPopBound] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [TM2.stepAux, stmtPopBound, Function.update_self, List.length_tail] at h ⊢
      omega
    · simp only [TM2.stepAux, stmtPopBound, Function.update_of_ne hk] at h ⊢; omega
  | load a q ih =>
    simpa only [TM2.stepAux, stmtPopBound] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPopBound]
    cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux, stmtPopBound]

private def stepPopBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ stmtPopBound (tm.m l)

private lemma length_stk_le_iterate_step_add_popBound (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * stepPopBound tm := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] none = some c' at h
      rw [iterate_bind_none] at h; cases h
    · have hstep : tm.step ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) := rfl
      rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := length_stk_le_stepAux_add_popBound (tm.m l) v S k
      have hsup : stmtPopBound (tm.m l) ≤ stepPopBound tm := by
        let _ := tm.ΛFin
        exact Finset.le_sup (f := fun l' ↦ stmtPopBound (tm.m l')) (Finset.mem_univ l)
      have h₂ := ih h
      have hmul : (t + 1) * stepPopBound tm = t * stepPopBound tm + stepPopBound tm := by ring
      dsimp only
      rw [hmul]
      omega

private lemma length_dite_rw_le {K : Type*} (hdec : DecidableEq K) (Γ : K → Type*)
    (k k₁ : K) (s : List (Γ k₁)) :
    (@dite (List (Γ k)) (k = k₁) (hdec k k₁) (fun h ↦ by rw [h]; exact s) fun _ ↦ []).length ≤
      s.length := by
  let _ := hdec
  by_cases hk : k = k₁
  · subst hk; simp
  · simp [hk]

private lemma input_length_le_of_outputsInTime (tm : FinTM2) (L : List (tm.Γ tm.k₀))
    (out : List (tm.Γ tm.k₁)) (m : ℕ) (hout : TM2OutputsInTime tm L (some out) m) :
    L.length ≤ out.length + m * stepPopBound tm := by
  have hlen := length_stk_le_iterate_step_add_popBound tm hout.steps hout.evals_in_steps tm.k₀
  have hinit : ((initList tm L : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₀).length = L.length := by
    simp [initList]
  have hhalt : ((haltList tm out : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₀).length ≤ out.length := by
    dsimp only [haltList]
    exact length_dite_rw_le tm.kDecidableEq tm.Γ tm.k₀ tm.k₁ out
  have hm : hout.steps * stepPopBound tm ≤ m * stepPopBound tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  omega

/-- For any nonpositive exponent `δ ≤ 0`, `SETHFor k δ` holds unconditionally for every `k : ℕ`,
because no `FinTM2` can drain an `Ω(n)`-symbol input encoding in `O(1)` steps. -/
theorem sethFor_of_nonpos (k : ℕ) {δ : ℝ} (hδ : δ ≤ 0) : SETHFor k δ := by
  rintro C ⟨M, hM⟩
  let n := C * stepPopBound M.tm + 2
  let Φ₀ : BoundedCNFInstance := ⟨n, []⟩
  have hmem : Φ₀ ∈ kSATSet k := by
    rw [mem_kSATSet_iff]
    exact ⟨List.nodup_nil, fun _ hc ↦ False.elim (List.not_mem_nil hc)⟩
  rcases hM Φ₀ hmem with ⟨b, _, ⟨hout⟩⟩
  have hceil : ⌈(2 : ℝ) ^ (δ * (Φ₀.numVars : ℝ))⌉₊ = 1 := by
    have hpos : 0 < (2 : ℝ) ^ (δ * (Φ₀.numVars : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hle1 : (2 : ℝ) ^ (δ * (Φ₀.numVars : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg hδ (Nat.cast_nonneg _))
    exact le_antisymm (Nat.ceil_le.mpr (by simpa using hle1)) (Nat.ceil_pos.mpr hpos)
  dsimp only at hout
  rw [hceil, mul_one] at hout
  have hlen := input_length_le_of_outputsInTime M.tm _ _ C hout
  have hin : ((encodeBoundedCNF Φ₀).map M.inputAlphabet.invFun).length = n + 2 := by
    rw [List.length_map, length_encodeBoundedCNF]
    simp [Φ₀]
  have hout_l : ((encodeBool b).map M.outputAlphabet.invFun).length = 1 := by
    cases b <;> rfl
  rw [hin, hout_l] at hlen
  omega

/-- For any nonpositive exponent `δ ≤ 0`, `LinearClauseSETHFor c δ` holds unconditionally for every
`c : ℕ`. -/
theorem linearClauseSETHFor_of_nonpos (c : ℕ) {δ : ℝ} (hδ : δ ≤ 0) :
    LinearClauseSETHFor c δ := by
  rintro C ⟨M, hM⟩
  let n := C * stepPopBound M.tm + 2
  let Φ₀ : BoundedCNFInstance := ⟨n, []⟩
  have hmem : Φ₀ ∈ linearClauseCNFSet c := by simp [Φ₀]
  rcases hM Φ₀ hmem with ⟨b, _, ⟨hout⟩⟩
  have hceil : ⌈(2 : ℝ) ^ (δ * (Φ₀.numVars : ℝ))⌉₊ = 1 := by
    have hpos : 0 < (2 : ℝ) ^ (δ * (Φ₀.numVars : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hle1 : (2 : ℝ) ^ (δ * (Φ₀.numVars : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg hδ (Nat.cast_nonneg _))
    exact le_antisymm (Nat.ceil_le.mpr (by simpa using hle1)) (Nat.ceil_pos.mpr hpos)
  dsimp only at hout
  rw [hceil, mul_one] at hout
  have hlen := input_length_le_of_outputsInTime M.tm _ _ C hout
  have hin : ((encodeBoundedCNF Φ₀).map M.inputAlphabet.invFun).length = n + 2 := by
    rw [List.length_map, length_encodeBoundedCNF]
    simp [Φ₀]
  have hout_l : ((encodeBool b).map M.outputAlphabet.invFun).length = 1 := by
    cases b <;> rfl
  rw [hin, hout_l] at hlen
  omega

private lemma exists_const_pow_le_two_rpow (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) ^ d) ≤ (C : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
  let α : ℝ := Real.log 2 * δ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 < α := mul_pos hlog2 hδ
  have hαd : 0 < α ^ d := pow_pos hα d
  let K : ℕ := max 1 ⌈(d ! : ℝ) / α ^ d⌉₊
  refine ⟨K, le_max_left _ _, fun n ↦ ?_⟩
  have hxn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg n)
  have hexp := Real.pow_div_factorial_le_exp (x := α * (n : ℝ)) hxn d
  have hrpow : Real.exp (α * (n : ℝ)) = (2 : ℝ) ^ (δ * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [α]; ring
  rw [hrpow, mul_pow] at hexp
  have hnd : (n : ℝ) ^ d ≤ ((d ! : ℝ) / α ^ d) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
    have h1 : α ^ d * (n : ℝ) ^ d ≤ (2 : ℝ) ^ (δ * (n : ℝ)) * (d ! : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hαd]
    linarith
  have hK : (d ! : ℝ) / α ^ d ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(d ! : ℝ) / α ^ d⌉₊)
  exact hnd.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (by norm_num) _))

private lemma poly_mul_two_rpow_le (p : Polynomial ℕ) {α β : ℝ} (hlt : α < β) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      ((p.eval n : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) ≤ (C : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    rcases hr with ⟨C₁, hC₁, hr_le⟩
    rcases hs with ⟨C₂, hC₂, hs_le⟩
    refine ⟨C₁ + C₂, by omega, fun n ↦ ?_⟩
    rw [Polynomial.eval_add, Nat.cast_add]
    calc (((r.eval n : ℕ) : ℝ) + ((s.eval n : ℕ) : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ))
        = ((r.eval n : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) +
            ((s.eval n : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) := add_mul _ _ _
      _ ≤ (C₁ : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) + (C₂ : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) :=
            add_le_add (hr_le n) (hs_le n)
      _ = ((C₁ + C₂ : ℕ) : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) := by push_cast; ring
  | monomial d c =>
    rcases exists_const_pow_le_two_rpow d (sub_pos.mpr hlt) with ⟨K, hK, hpow⟩
    refine ⟨max 1 (c * K), le_max_left _ _, fun n ↦ ?_⟩
    simp only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow]
    have hmul := mul_le_mul_of_nonneg_right (hpow n)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (α * (n : ℝ)))
    have hexp_eq : (2 : ℝ) ^ ((β - α) * (n : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ)) =
        (2 : ℝ) ^ (β * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc (c : ℝ) * (n : ℝ) ^ d * (2 : ℝ) ^ (α * (n : ℝ))
        = (c : ℝ) * ((n : ℝ) ^ d * (2 : ℝ) ^ (α * (n : ℝ))) := by ring
      _ ≤ (c : ℝ) * ((K : ℝ) * (2 : ℝ) ^ ((β - α) * (n : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg c)
      _ = ((c * K : ℕ) : ℝ) * ((2 : ℝ) ^ ((β - α) * (n : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ))) := by
          push_cast; ring
      _ = ((c * K : ℕ) : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) := by rw [hexp_eq]
      _ ≤ ((max 1 (c * K) : ℕ) : ℝ) * (2 : ℝ) ^ (β * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 (c * K))
            (Real.rpow_nonneg (by norm_num) _)

private lemma exists_nat_mul_ceil_two_rpow_ge (p : Polynomial ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, p.eval n ≤ C * ⌈(2 : ℝ) ^ (δ * (n : ℝ))⌉₊ := by
  rcases poly_mul_two_rpow_le p (α := 0) (β := δ) hδ with ⟨C, hC, hle⟩
  refine ⟨C, hC, fun n ↦ ?_⟩
  have h1 := hle n
  simp only [zero_mul, Real.rpow_zero, mul_one] at h1
  have h2 : ((p.eval n : ℕ) : ℝ) ≤ ((C * ⌈(2 : ℝ) ^ (δ * (n : ℝ))⌉₊ : ℕ) : ℝ) := by
    push_cast
    exact h1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg C))
  exact_mod_cast h2

/-- For every positive exponent `δ > 0`, `LinearClauseSETHFor 0 δ` is false because `0`-clause CNF
formulas are unconditionally satisfiable and decidable in linear `O(n)` steps. -/
theorem not_linearClauseSETHFor_zero {δ : ℝ} (hδ : 0 < δ) : ¬ LinearClauseSETHFor 0 δ := by
  rw [linearClauseSETHFor_iff, not_forall]
  let M₀ := constComputableInPolyTime (id : List Bool → List Bool) encodeBool true
  let qPoly : Polynomial ℕ := M₀.time.comp (Polynomial.X + Polynomial.C 2)
  rcases exists_nat_mul_ceil_two_rpow_ge qPoly hδ with ⟨C, _, hC⟩
  refine ⟨C, fun hnot ↦ hnot ⟨M₀.toTM2ComputableAux, fun Φ hΦ ↦ ?_⟩⟩
  rw [mem_linearClauseCNFSet_iff, Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hΦ
  have hsat : Φ ∈ cnfSATLanguage := by
    rw [mem_cnfSATLanguage_iff, BoundedCNFInstance.isSatisfiable_iff]
    exact ⟨fun _ ↦ false, fun _ hc ↦ False.elim (List.not_mem_nil (hΦ ▸ hc))⟩
  have hlen : (encodeBoundedCNF Φ).length = Φ.numVars + 2 := by
    simp [length_encodeBoundedCNF, hΦ]
  have hout := M₀.outputsFun (encodeBoundedCNF Φ)
  have htime : M₀.time.eval (encodeBoundedCNF Φ).length ≤
      C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊ := by
    calc M₀.time.eval (encodeBoundedCNF Φ).length
        = M₀.time.eval (Φ.numVars + 2) := by rw [hlen]
      _ = qPoly.eval Φ.numVars := by simp [qPoly, Polynomial.eval_comp]
      _ ≤ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊ := hC Φ.numVars
  exact ⟨true, ⟨fun _ ↦ rfl, fun _ ↦ hsat⟩, ⟨by simpa using hout.mono htime⟩⟩

/-- For every positive exponent `δ > 0`, `SETHFor 0 δ` is false: every duplicate-free width-`0`
formula `Φ ∈ kSATSet 0` has at most one clause and is satisfiable if and only if its clause count
token is `0`, which is decidable in polynomial (hence $O(2^{\delta n})$) deterministic steps. -/
theorem not_sethFor_zero {δ : ℝ} (hδ : 0 < δ) : ¬ SETHFor 0 δ := by
  rw [sethFor_iff, not_forall]
  have hTok1 : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun w : List Bool ↦ nthUnaryToken w 1) :=
    ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk
      (computableInPolyTime_const (id : List Bool → List Bool) unaryUnit 1)).comp
      computableInPolyTime_nthUnaryToken
  have hZero : ComputableInPolyTime unaryUnit encodeBool (fun u : ℕ ↦ decide (u = 0)) :=
    ((computableInPolyTime_id unaryUnit).prodMk
      (computableInPolyTime_const unaryUnit unaryUnit 0)).comp computableInPolyTime_eq_unary
  have hComp0 := hTok1.comp hZero
  rw [computableInPolyTime_iff] at hComp0
  rcases hComp0 with ⟨M₀⟩
  let qPoly : Polynomial ℕ :=
    M₀.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 3)
  rcases exists_nat_mul_ceil_two_rpow_ge qPoly hδ with ⟨C, _, hC⟩
  refine ⟨C, fun hnot ↦ hnot ⟨M₀.toTM2ComputableAux, fun Φ hΦ ↦ ?_⟩⟩
  have hm_le : Φ.clauses.length ≤ 1 := clauses_length_le_one_of_mem_kSATSet_zero hΦ
  have hsat_iff : Φ ∈ cnfSATLanguage ↔ decide (Φ.clauses.length = 0) = true := by
    rw [mem_cnfSATLanguage_iff, BoundedCNFInstance.isSatisfiable_iff, decide_eq_true_eq]
    rcases hcs : Φ.clauses with _ | ⟨c, rest⟩
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun _ ↦ false, ?_⟩⟩
      rw [BoundedCNFInstance.satisfies_iff, hcs]
      intro c hc; cases hc
    · simp only [List.length_cons, Nat.succ_ne_zero, iff_false, not_exists]
      intro x hall
      rw [BoundedCNFInstance.satisfies_iff, hcs] at hall
      have hsat := hall c (List.mem_cons_self ..)
      rw [BoundedCNFInstance.clauseSatisfies_iff] at hsat
      rw [mem_kSATSet_iff] at hΦ
      have hw0 : clauseWidth c ≤ 0 := hΦ.2 c (hcs ▸ List.mem_cons_self ..)
      rw [clauseWidth_def, Nat.le_zero, Nat.add_eq_zero_iff, Finset.card_eq_zero,
        Finset.card_eq_zero] at hw0
      rcases hsat with ⟨v, hpos | hneg⟩
      · exact Finset.notMem_empty v
          (hw0.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos.2⟩)
      · exact Finset.notMem_empty v
          (hw0.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hneg.2⟩)
  have htok_eq : nthUnaryToken (encodeBoundedCNF Φ) 1 = Φ.clauses.length := by
    rw [encodeBoundedCNF_def, List.append_assoc, nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_encodeUnaryNat_append]
  have hlen_le : (encodeBoundedCNF Φ).length ≤ 3 * Φ.numVars + 3 := by
    rw [length_encodeBoundedCNF]
    nlinarith
  have hout := M₀.outputsFun (encodeBoundedCNF Φ)
  have htime : M₀.time.eval (encodeBoundedCNF Φ).length ≤
      C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊ := by
    calc M₀.time.eval (encodeBoundedCNF Φ).length
        ≤ M₀.time.eval (3 * Φ.numVars + 3) := M₀.time.monotone_eval_nat hlen_le
      _ = qPoly.eval Φ.numVars := by simp [qPoly, Polynomial.eval_comp]
      _ ≤ C * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊ := hC Φ.numVars
  refine ⟨decide (Φ.clauses.length = 0), hsat_iff, ?_⟩
  exact ⟨by simpa only [Function.comp_apply, id_eq, htok_eq] using hout.mono htime⟩

/-- Every duplicate-free width-`k` CNF formula `Φ ∈ kSATSet k` on `n = Φ.numVars` variables has at
most `(2 * n + 1) ^ k` clauses. -/
theorem clauses_length_le_of_mem_kSATSet {k : ℕ} {Φ : BoundedCNFInstance}
    (hΦ : Φ ∈ kSATSet k) : Φ.clauses.length ≤ (2 * Φ.numVars + 1) ^ k := by
  rw [mem_kSATSet_iff] at hΦ
  rcases hΦ with ⟨hnodup, hwidth⟩
  let n := Φ.numVars
  let fPos : Fin n ↪ Fin n × Bool := ⟨fun v ↦ (v, true), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let fNeg : Fin n ↪ Fin n × Bool := ⟨fun v ↦ (v, false), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let litSet (c : Fin n → Bool × Bool) : Finset (Fin n × Bool) :=
    (Finset.univ.filter fun v ↦ (c v).1).map fPos ∪
      (Finset.univ.filter fun v ↦ (c v).2).map fNeg
  have hlit_inj : Function.Injective litSet := fun c₁ c₂ heq ↦ by
    funext v
    have hp : (c₁ v).1 = (c₂ v).1 := by
      have hmem := Finset.ext_iff.mp heq (v, true)
      dsimp only [litSet, fPos, fNeg] at hmem
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      refine Bool.eq_iff_iff.mpr ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rcases hmem.mp (Or.inl ⟨v, h1, rfl⟩) with ⟨w, hw, he⟩ | ⟨w, _, he⟩
        · exact (Prod.mk.inj he).1 ▸ hw
        · exact Bool.noConfusion (Prod.mk.inj he).2
      · rcases hmem.mpr (Or.inl ⟨v, h2, rfl⟩) with ⟨w, hw, he⟩ | ⟨w, _, he⟩
        · exact (Prod.mk.inj he).1 ▸ hw
        · exact Bool.noConfusion (Prod.mk.inj he).2
    have hn : (c₁ v).2 = (c₂ v).2 := by
      have hmem := Finset.ext_iff.mp heq (v, false)
      dsimp only [litSet, fPos, fNeg] at hmem
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      refine Bool.eq_iff_iff.mpr ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rcases hmem.mp (Or.inr ⟨v, h1, rfl⟩) with ⟨w, _, he⟩ | ⟨w, hw, he⟩
        · exact Bool.noConfusion (Prod.mk.inj he).2
        · exact (Prod.mk.inj he).1 ▸ hw
      · rcases hmem.mpr (Or.inr ⟨v, h2, rfl⟩) with ⟨w, _, he⟩ | ⟨w, hw, he⟩
        · exact Bool.noConfusion (Prod.mk.inj he).2
        · exact (Prod.mk.inj he).1 ▸ hw
    exact Prod.ext hp hn
  let decode (t : Fin k → Option (Fin n × Bool)) : Finset (Fin n × Bool) :=
    Finset.univ.biUnion fun i ↦ (t i).toFinset
  have hsub : Φ.clauses.toFinset.image litSet ⊆ Finset.univ.image decode := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨c, hc_mem, rfl⟩
    have hcard : (litSet c).card ≤ k := by
      have hw := hwidth c (List.mem_toFinset.mp hc_mem)
      rw [clauseWidth_def] at hw
      exact (Finset.card_union_le _ _).trans (by simpa [litSet] using hw)
    let e := (litSet c).equivFin.symm
    let t : Fin k → Option (Fin n × Bool) := fun i ↦
      if hi : i.val < (litSet c).card then some (e ⟨i.val, hi⟩).val else none
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
    ext x
    simp only [decode, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def, t]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < (litSet c).card
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hi
        exact hi ▸ (e ⟨i.val, hlt⟩).2
      · simp [hlt] at hi
    · intro hx
      let j := (litSet c).equivFin ⟨x, hx⟩
      refine ⟨⟨j.val, j.isLt.trans_le hcard⟩, ?_⟩
      simp only [j.isLt, ↓reduceDIte, Option.some.injEq, e]
      have hj : (litSet c).equivFin.symm j = ⟨x, hx⟩ := (litSet c).equivFin.symm_apply_apply _
      exact congrArg Subtype.val hj
  have hcard1 : Φ.clauses.length = (Φ.clauses.toFinset.image litSet).card := by
    rw [Finset.card_image_of_injective _ hlit_inj, List.toFinset_card_of_nodup hnodup]
  have hcard2 : (Finset.univ.image decode).card ≤ (2 * n + 1) ^ k := by
    calc (Finset.univ.image decode).card
        ≤ (Finset.univ : Finset (Fin k → Option (Fin n × Bool))).card := Finset.card_image_le
      _ = Fintype.card (Fin k → Option (Fin n × Bool)) := Finset.card_univ
      _ = (2 * n + 1) ^ k := by simp [Nat.mul_comm]
  exact hcard1 ▸ (Finset.card_le_card hsub).trans hcard2

/-! ### 4. Subquadratic Bichromatic Hamming Closest Pair Refutes SETH -/

private lemma two_pow_cnfSplitLeftLen_le_real (n : ℕ) :
    ((2 ^ cnfSplitLeftLen n : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
  have h2le : (cnfSplitLeftLen n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) + 1 := by
    rw [cnfSplitLeftLen_def]
    have hdiv : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
    have hcast : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  calc ((2 ^ cnfSplitLeftLen n : ℕ) : ℝ)
      = (2 : ℝ) ^ (cnfSplitLeftLen n : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2le
    _ = 2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring

private lemma step_bound_of_ctrl_envelopes {n m R C_cost K_call M2 Q R1 PC C₁ C₂ : ℕ}
    {α δ : ℝ} (h4M2 : 4 ≤ M2) (h1R1 : 1 ≤ R1) (hmQ : m ≤ Q)
    (hm2 : (m + 2) ^ 2 ≤ M2)
    (hR : R ≤ (m + 2) ^ 2 * (3 * 2 ^ cnfSplitLeftLen n + 2) + 1)
    (hC : C_cost ≤ (m + 2) ^ 2 * (24 * (m + 2) * 2 ^ cnfSplitLeftLen n + K_call))
    (hK : (K_call : ℝ) ≤ (PC : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) + 1)
    (hC₁ : ((2 + M2 * 20 * R1 + 96 * M2 * (Q + 2) : ℕ) : ℝ) *
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) ≤ (C₁ : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)))
    (hC₂ : ((2 * M2 * PC : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) ≤
      (C₂ : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ))) :
    1 + R * R1 + 2 * C_cost ≤ (C₁ + C₂ + 1) * ⌈(2 : ℝ) ^ (δ * (n : ℝ))⌉₊ := by
  have hN_pos : 1 ≤ 2 ^ cnfSplitLeftLen n := Nat.one_le_pow (cnfSplitLeftLen n) 2 (by norm_num)
  have h3N2 : 3 * 2 ^ cnfSplitLeftLen n + 2 ≤ 5 * 2 ^ cnfSplitLeftLen n := by omega
  have hR_prod : R * R1 ≤ M2 * 5 * R1 * 2 ^ cnfSplitLeftLen n + R1 := by
    have h1 : R ≤ M2 * (5 * 2 ^ cnfSplitLeftLen n) + 1 :=
      hR.trans (Nat.add_le_add_right (Nat.mul_le_mul hm2 h3N2) 1)
    calc R * R1 ≤ (M2 * (5 * 2 ^ cnfSplitLeftLen n) + 1) * R1 := Nat.mul_le_mul_right R1 h1
      _ = M2 * 5 * R1 * 2 ^ cnfSplitLeftLen n + R1 := by ring
  have hC_prod : 2 * C_cost ≤ 48 * M2 * (Q + 2) * 2 ^ cnfSplitLeftLen n + 2 * M2 * K_call := by
    have hmq : m + 2 ≤ Q + 2 := by omega
    have h1 : C_cost ≤ M2 * (24 * (Q + 2) * 2 ^ cnfSplitLeftLen n + K_call) :=
      hC.trans (Nat.mul_le_mul hm2
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 hmq)) K_call))
    calc 2 * C_cost ≤ 2 * (M2 * (24 * (Q + 2) * 2 ^ cnfSplitLeftLen n + K_call)) :=
          Nat.mul_le_mul_left 2 h1
      _ = 48 * M2 * (Q + 2) * 2 ^ cnfSplitLeftLen n + 2 * M2 * K_call := by ring
  have hstep_nat : 1 + R * R1 + 2 * C_cost ≤
      (1 + R1) + (M2 * 5 * R1 + 48 * M2 * (Q + 2)) * 2 ^ cnfSplitLeftLen n + 2 * M2 * K_call := by
    have hdist : M2 * 5 * R1 * 2 ^ cnfSplitLeftLen n + 48 * M2 * (Q + 2) * 2 ^ cnfSplitLeftLen n =
        (M2 * 5 * R1 + 48 * M2 * (Q + 2)) * 2 ^ cnfSplitLeftLen n := by ring
    linarith
  have hpowB := two_pow_cnfSplitLeftLen_le_real n
  have hrpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
  have hstep_cast : ((1 + R * R1 + 2 * C_cost : ℕ) : ℝ) ≤
      ((2 + M2 * 20 * R1 + 96 * M2 * (Q + 2) : ℕ) : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) +
        ((2 * M2 * PC : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) := by
    calc ((1 + R * R1 + 2 * C_cost : ℕ) : ℝ)
        ≤ (1 + (R1 : ℝ)) +
            ((M2 : ℝ) * 5 * (R1 : ℝ) + 48 * (M2 : ℝ) * ((Q : ℝ) + 2)) *
              ((2 ^ cnfSplitLeftLen n : ℕ) : ℝ) +
            2 * (M2 : ℝ) * (K_call : ℝ) := by exact_mod_cast hstep_nat
      _ ≤ (1 + (R1 : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) +
            ((M2 : ℝ) * 10 * (R1 : ℝ) + 96 * (M2 : ℝ) * ((Q : ℝ) + 2)) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) +
            2 * (M2 : ℝ) * ((PC : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) + 1) := by
          have h1R : 1 + (R1 : ℝ) ≤ (1 + (R1 : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hrpow_ge1
          have hnonnegA : 0 ≤ (M2 : ℝ) * 5 * (R1 : ℝ) + 48 * (M2 : ℝ) * ((Q : ℝ) + 2) := by
            positivity
          nlinarith
      _ ≤ ((2 + M2 * 20 * R1 + 96 * M2 * (Q + 2) : ℕ) : ℝ) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) +
            ((2 * M2 * PC : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) := by
          push_cast
          have hM2c : (4 : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast h4M2
          have hR1c : (1 : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast h1R1
          have hpM2_one : 2 * (M2 : ℝ) ≤ 2 * (M2 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hrpow_ge1
          have h10MR : (1 + (R1 : ℝ)) + 2 * (M2 : ℝ) ≤ (M2 : ℝ) * 10 * (R1 : ℝ) := by nlinarith
          have h10MR_pow := mul_le_mul_of_nonneg_right h10MR
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 / 2 : ℝ) * (n : ℝ)))
          linarith
  have hceil_ge : (2 : ℝ) ^ (δ * (n : ℝ)) ≤ ⌈(2 : ℝ) ^ (δ * (n : ℝ))⌉₊ := Nat.le_ceil _
  have htot_real : ((1 + R * R1 + 2 * C_cost : ℕ) : ℝ) ≤
      ((C₁ + C₂ + 1 : ℕ) : ℝ) * ⌈(2 : ℝ) ^ (δ * (n : ℝ))⌉₊ := by
    calc ((1 + R * R1 + 2 * C_cost : ℕ) : ℝ)
        ≤ (C₁ : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) + (C₂ : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) :=
          hstep_cast.trans (add_le_add hC₁ hC₂)
      _ = ((C₁ + C₂ : ℕ) : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by push_cast; ring
      _ ≤ ((C₁ + C₂ + 1 : ℕ) : ℝ) * ⌈(2 : ℝ) ^ (δ * (n : ℝ))⌉₊ := by
          push_cast
          nlinarith [ (Nat.cast_nonneg C₁ : (0 : ℝ) ≤ C₁),
                      (Nat.cast_nonneg C₂ : (0 : ℝ) ≤ C₂),
                      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (δ * (n : ℝ))) ]
  exact_mod_cast htot_real

private lemma reduce_cnf_family_via_closestPair (S_fam : Set BoundedCNFInstance)
    (qClauses : Polynomial ℕ) (hqC : ∀ Φ ∈ S_fam, Φ.clauses.length ≤ qClauses.eval Φ.numVars)
    {S_cp : Set BichromaticHammingInstance}
    (hSub_mem : ∀ Φ ∈ S_fam, ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      cnfTaggedBucketInstance Φ I J ∈ S_cp)
    {B_cp : BichromaticHammingInstance → ℕ}
    (hDecCP : DecidesWithinStepsOn encodeBichromaticHamming S_cp
      bichromaticClosestPairLanguage B_cp)
    {α δ : ℝ} (h0δ : 1 / 2 < δ) (hαδ : α < δ) (pCall : Polynomial ℕ)
    (hK_le : ∀ Φ ∈ S_fam, ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      (B_cp (cnfTaggedBucketInstance Φ I J) : ℝ) ≤
        ((pCall.eval Φ.numVars : ℕ) : ℝ) * (2 : ℝ) ^ (α * (Φ.numVars : ℝ))) :
    ∃ C_tot : ℕ, DecidesWithinStepsOn encodeBoundedCNF S_fam cnfSATLanguage
      (fun Φ ↦ C_tot * ⌈(2 : ℝ) ^ (δ * (Φ.numVars : ℝ))⌉₊) := by
  rcases hDecCP with ⟨M_sub, hM_sub⟩
  rcases exists_streaming_tm2 computableInPolyTime_ctrlCNFToCP [false, false, false, false] M_sub
    with ⟨M_tot, pRound, hDriver⟩
  -- Polynomial envelopes in `n = Φ.numVars`:
  let pLen : Polynomial ℕ :=
    Polynomial.X + qClauses + Polynomial.C 2 +
      qClauses * (Polynomial.C 2 * Polynomial.X)
  let pLmax : Polynomial ℕ := Polynomial.C 3 * pLen + Polynomial.C 10
  let pM2 : Polynomial ℕ := (qClauses + Polynomial.C 2) ^ 2
  -- Envelope for controller rounds + query-streaming steps:
  let pR1 : Polynomial ℕ := pRound.comp pLmax + Polynomial.C 1
  let pHalf : Polynomial ℕ :=
    Polynomial.C 2 +
      pM2 * Polynomial.C 20 * pR1 +
      Polynomial.C 96 * pM2 * (qClauses + Polynomial.C 2)
  let pOracle : Polynomial ℕ := Polynomial.C 2 * pM2 * pCall
  rcases poly_mul_two_rpow_le pHalf h0δ with ⟨C₁, _, hC₁⟩
  rcases poly_mul_two_rpow_le pOracle hαδ with ⟨C₂, _, hC₂⟩
  refine ⟨C₁ + C₂ + 1, M_tot, fun Φ hΦ ↦ ?_⟩
  classical
  let n := Φ.numVars
  let m := Φ.clauses.length
  have hm_le : m ≤ qClauses.eval n := hqC Φ hΦ
  -- Define `oracle` and `callCost` across query bitstrings:
  let oracle : List Bool → Bool := fun q ↦
    if hq : ∃ inst ∈ S_cp, q = encodeBichromaticHamming inst then
      decide (Classical.choose hq ∈ bichromaticClosestPairLanguage)
    else false
  let callCost : List Bool → ℕ := fun q ↦
    if hq : ∃ inst ∈ S_cp, q = encodeBichromaticHamming inst then
      B_cp (Classical.choose hq)
    else 0
  have hSubValid : ∀ q, IsBucketQueryOf Φ q →
      Nonempty (TM2OutputsInTime M_sub.tm (q.map M_sub.inputAlphabet.invFun)
        (some ((encodeBool (oracle q)).map M_sub.outputAlphabet.invFun)) (callCost q)) := by
    rintro q ⟨I, J, hIJ, rfl⟩
    let inst := cnfTaggedBucketInstance Φ I J
    have hmem : inst ∈ S_cp := hSub_mem Φ hΦ I J hIJ
    have hex : ∃ inst' ∈ S_cp, encodeBichromaticHamming inst = encodeBichromaticHamming inst' :=
      ⟨inst, hmem, rfl⟩
    have heq_inst : Classical.choose hex = inst :=
      encodeBichromaticHamming_injective (Classical.choose_spec hex).2.symm
    rcases hM_sub inst hmem with ⟨b, hb_iff, ⟨hout⟩⟩
    have hb_eq : b = decide (inst ∈ bichromaticClosestPairLanguage) := by
      cases b with
      | true => exact (decide_eq_true (hb_iff.mpr rfl)).symm
      | false =>
        exact (decide_eq_false (fun hx ↦ Bool.noConfusion (hb_iff.mp hx))).symm
    have hor_q : oracle (encodeBichromaticHamming inst) = b := by
      dsimp only [oracle]
      rw [dite_eq_left_of_eq_true (eq_true hex), heq_inst, ← hb_eq]
    have hcc_q : callCost (encodeBichromaticHamming inst) = B_cp inst := by
      dsimp only [callCost]
      rw [dite_eq_left_of_eq_true (eq_true hex), heq_inst]
    dsimp only [inst] at hor_q hcc_q
    rw [hor_q, hcc_q]
    exact ⟨hout⟩
  let K_call : ℕ := ⌈((pCall.eval n : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ))⌉₊
  have hOracleEq : ∀ I J : ℕ, I + J ≤ m →
      oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) =
        decide (cnfTaggedBucketInstance Φ I J).HasClosePair := by
    intro I J hIJ
    let inst := cnfTaggedBucketInstance Φ I J
    have hmem : inst ∈ S_cp := hSub_mem Φ hΦ I J hIJ
    have hex : ∃ inst' ∈ S_cp, encodeBichromaticHamming inst = encodeBichromaticHamming inst' :=
      ⟨inst, hmem, rfl⟩
    have heq_inst : Classical.choose hex = inst :=
      encodeBichromaticHamming_injective (Classical.choose_spec hex).2.symm
    dsimp only [oracle]
    rw [dite_eq_left_of_eq_true (eq_true hex), heq_inst]
    simp [inst]
  have hCostLe : ∀ I J : ℕ, I + J ≤ m →
      callCost (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) ≤ K_call := by
    intro I J hIJ
    let inst := cnfTaggedBucketInstance Φ I J
    have hmem : inst ∈ S_cp := hSub_mem Φ hΦ I J hIJ
    have hex : ∃ inst' ∈ S_cp, encodeBichromaticHamming inst = encodeBichromaticHamming inst' :=
      ⟨inst, hmem, rfl⟩
    have heq_inst : Classical.choose hex = inst :=
      encodeBichromaticHamming_injective (Classical.choose_spec hex).2.symm
    have hcc_q : callCost (encodeBichromaticHamming inst) = B_cp inst := by
      dsimp only [callCost]
      rw [dite_eq_left_of_eq_true (eq_true hex), heq_inst]
    rw [hcc_q]
    have hreal : (B_cp inst : ℝ) ≤ (K_call : ℝ) :=
      (hK_le Φ hΦ I J hIJ).trans (Nat.le_ceil _)
    exact_mod_cast hreal
  rcases ctrlExec_encodeBoundedCNF Φ hOracleEq hCostLe with ⟨R, C_cost, hR, hC, hexec⟩
  rcases hDriver hSubValid hexec with ⟨hout_tot⟩
  -- Bound total step count `1 + R * pRound.eval L_max + 2 * C_cost`:
  have hw_le : (encodeBoundedCNF Φ).length ≤ pLen.eval n := by
    rw [length_encodeBoundedCNF]
    simp only [pLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, n]
    nlinarith
  have hLmax_le : 3 * (encodeBoundedCNF Φ).length + 10 ≤ pLmax.eval n := by
    simp only [pLmax, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  have hpR_le : pRound.eval (3 * (encodeBoundedCNF Φ).length + 10) ≤ pR1.eval n := by
    simp only [pR1, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C]
    exact (pRound.monotone_eval_nat hLmax_le).trans (Nat.le_succ _)
  have hm2_le : (m + 2) ^ 2 ≤ pM2.eval n := by
    simp only [pM2, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.pow_le_pow_left (by omega) 2
  have hK_real : (K_call : ℝ) ≤ ((pCall.eval n : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) + 1 := by
    have hnn : 0 ≤ ((pCall.eval n : ℕ) : ℝ) * (2 : ℝ) ^ (α * (n : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    exact (Nat.ceil_lt_add_one hnn).le
  have h4M2 : 4 ≤ pM2.eval n := by simp [pM2]; nlinarith
  have h1R1 : 1 ≤ pR1.eval n := by simp [pR1]
  have hHalf_eq : pHalf.eval n =
      2 + pM2.eval n * 20 * pR1.eval n + 96 * pM2.eval n * (qClauses.eval n + 2) := by
    simp [pHalf]
  have hOr_eq : pOracle.eval n = 2 * pM2.eval n * pCall.eval n := by simp [pOracle]
  have htot_r1 := step_bound_of_ctrl_envelopes h4M2 h1R1 hm_le hm2_le hR hC hK_real
    (by simpa only [← hHalf_eq] using hC₁ n) (by simpa only [← hOr_eq] using hC₂ n)
  have htot_nat : 1 + R * pRound.eval (3 * (encodeBoundedCNF Φ).length + 10) + 2 * C_cost ≤
      (C₁ + C₂ + 1) * ⌈(2 : ℝ) ^ (δ * (n : ℝ))⌉₊ :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left R hpR_le) 1) _).trans htot_r1
  exact ⟨decide Φ.IsSatisfiable,
    by rw [mem_cnfSATLanguage_iff, decide_eq_true_eq],
    ⟨hout_tot.mono htot_nat⟩⟩

/-- **Subquadratic Bichromatic Hamming Closest Pair in $O(\log N)$ Dimensions Refutes
`LinearClauseSETH`**: if there exists `ε > 0` such that for every dimension-ratio constant
`c₀ : ℕ` and every `η > 0`, Bichromatic Hamming Closest Pair on instances satisfying
`inst.dim ≤ c₀ * (Nat.log 2 inst.numPoints + 1)` is deterministically decided in
$O(2^{\eta d} \cdot N^{2 - \varepsilon})$ steps, then `LinearClauseSETH` is false. -/
theorem not_linearClauseSETH_of_subquadratic_hammingClosestPair {ε : ℝ} (hε : 0 < ε)
    (hCP : ∀ (c₀ : ℕ) {η : ℝ}, 0 < η → ∃ C_cp : ℕ,
      DecidesWithinStepsOn encodeBichromaticHamming
        {inst | inst.dim ≤ c₀ * (Nat.log 2 inst.numPoints + 1)}
        bichromaticClosestPairLanguage
        (fun inst ↦ C_cp * ⌈(2 : ℝ) ^ (η * (inst.dim : ℝ)) *
          (inst.numPoints : ℝ) ^ (2 - ε)⌉₊)) :
    ¬ LinearClauseSETH := by
  rw [linearClauseSETH_iff, not_forall]
  let ε' : ℝ := min 1 ε
  have hε'_pos : 0 < ε' := lt_min zero_lt_one hε
  have hε'_le1 : ε' ≤ 1 := min_le_left 1 ε
  have hε'_leε : ε' ≤ ε := min_le_right 1 ε
  let δ : ℝ := 1 - ε' / 4
  refine ⟨δ, not_imp.mpr ⟨by dsimp only [δ]; linarith, ?_⟩⟩
  rw [not_exists]
  intro c
  rw [linearClauseSETHFor_iff, not_forall]
  let c₀ : ℕ := 6 * c + 2
  let η : ℝ := ε' / (24 * ((c : ℝ) + 1))
  have hη : 0 < η := div_pos hε'_pos (by positivity)
  rcases hCP c₀ hη with ⟨C_cp, hDec⟩
  let qClauses : Polynomial ℕ := Polynomial.C c * Polynomial.X
  let α : ℝ := 1 - 3 * ε' / 8
  have h0δ : 1 / 2 < δ := by dsimp only [δ]; linarith
  have hαδ : α < δ := by dsimp only [α, δ]; linarith
  let pCall : Polynomial ℕ := Polynomial.C (8 * (C_cp + 1))
  have hSubMem : ∀ Φ ∈ linearClauseCNFSet c, ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      cnfTaggedBucketInstance Φ I J ∈
        {inst : BichromaticHammingInstance | inst.dim ≤ c₀ * (Nat.log 2 inst.numPoints + 1)} := by
    intro Φ hΦ I J _
    rw [mem_linearClauseCNFSet_iff] at hΦ
    change (cnfTaggedBucketInstance Φ I J).dim ≤
      c₀ * (Nat.log 2 (cnfTaggedBucketInstance Φ I J).numPoints + 1)
    rw [cnfTaggedBucketInstance_dim, cnfTaggedBucketInstance_numPoints,
      Nat.log_pow (by norm_num : 1 < 2), cnfSplitLeftLen_def]
    have hdiv : Φ.numVars ≤ 2 * ((Φ.numVars + 1) / 2 + 1) := by omega
    have hmul : 3 * Φ.clauses.length ≤ 6 * c * ((Φ.numVars + 1) / 2 + 1) :=
      calc 3 * Φ.clauses.length
          ≤ 3 * (c * Φ.numVars) := Nat.mul_le_mul_left 3 hΦ
        _ ≤ 3 * (c * (2 * ((Φ.numVars + 1) / 2 + 1))) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left c hdiv)
        _ = 6 * c * ((Φ.numVars + 1) / 2 + 1) := by ring
    dsimp only [c₀]
    have hge1 : 1 ≤ (Φ.numVars + 1) / 2 + 1 := Nat.succ_pos _
    nlinarith
  have hKBound : ∀ Φ ∈ linearClauseCNFSet c, ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      ((C_cp * ⌈(2 : ℝ) ^ (η * ((cnfTaggedBucketInstance Φ I J).dim : ℝ)) *
        ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε)⌉₊ : ℕ) : ℝ) ≤
        ((pCall.eval Φ.numVars : ℕ) : ℝ) * (2 : ℝ) ^ (α * (Φ.numVars : ℝ)) := by
    intro Φ hΦ I J _
    rw [mem_linearClauseCNFSet_iff] at hΦ
    let n := Φ.numVars
    let B := cnfSplitLeftLen n
    have hm_le : (Φ.clauses.length : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hΦ
    have hdim_exp : η * ((cnfTaggedBucketInstance Φ I J).dim : ℝ) ≤
        (ε' / 8) * (n : ℝ) + ε' := by
      rw [cnfTaggedBucketInstance_dim]
      push_cast
      dsimp only [η]
      have h1 : 3 * (Φ.clauses.length : ℝ) + 2 ≤
          3 * ((c : ℝ) + 1) * (n : ℝ) + 24 * ((c : ℝ) + 1) := by
        nlinarith [ (Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg c : (0 : ℝ) ≤ c) ]
      calc (ε' / (24 * ((c : ℝ) + 1))) * (3 * (Φ.clauses.length : ℝ) + 2)
          ≤ (ε' / (24 * ((c : ℝ) + 1))) *
              (3 * ((c : ℝ) + 1) * (n : ℝ) + 24 * ((c : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 hη.le
        _ = (ε' / 8) * (n : ℝ) + ε' := by
            have hc1 : ((c : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hc1]; ring
    have hpts_le : ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε) ≤
        (2 : ℝ) ^ ((1 - ε' / 2) * (n : ℝ) + 1) := by
      rw [cnfTaggedBucketInstance_numPoints]
      have h1le : (1 : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by
        exact_mod_cast (Nat.one_le_pow B 2 (by norm_num))
      have hB_le : (B : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
        dsimp only [B]; rw [cnfSplitLeftLen_def]
        have hdiv : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
        have hcast : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hdiv
        linarith
      calc ((2 ^ B : ℕ) : ℝ) ^ (2 - ε)
          ≤ ((2 ^ B : ℕ) : ℝ) ^ (2 - ε') :=
            Real.rpow_le_rpow_of_exponent_le h1le (by linarith)
        _ = ((2 : ℝ) ^ (B : ℝ)) ^ (2 - ε') := by rw [Real.rpow_natCast]; norm_cast
        _ = (2 : ℝ) ^ ((B : ℝ) * (2 - ε')) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (((n : ℝ) + 1) / 2 * (2 - ε')) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hB_le (by linarith))
        _ ≤ (2 : ℝ) ^ ((1 - ε' / 2) * (n : ℝ) + 1) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            linarith
    have hprod_le : (2 : ℝ) ^ (η * ((cnfTaggedBucketInstance Φ I J).dim : ℝ)) *
        ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε) ≤
        4 * (2 : ℝ) ^ (α * (n : ℝ)) := by
      have hd_rpow : (2 : ℝ) ^ (η * ((cnfTaggedBucketInstance Φ I J).dim : ℝ)) ≤
          (2 : ℝ) ^ ((ε' / 8) * (n : ℝ) + ε') :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hdim_exp
      calc (2 : ℝ) ^ (η * ((cnfTaggedBucketInstance Φ I J).dim : ℝ)) *
            ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε)
          ≤ (2 : ℝ) ^ ((ε' / 8) * (n : ℝ) + ε') *
              (2 : ℝ) ^ ((1 - ε' / 2) * (n : ℝ) + 1) :=
            mul_le_mul hd_rpow hpts_le (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (α * (n : ℝ) + (1 + ε')) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; dsimp only [α]; ring
        _ ≤ (2 : ℝ) ^ (α * (n : ℝ) + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 * (2 : ℝ) ^ (α * (n : ℝ)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
    have hceil_le : (⌈(2 : ℝ) ^ (η * ((cnfTaggedBucketInstance Φ I J).dim : ℝ)) *
        ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε)⌉₊ : ℝ) ≤
        8 * (2 : ℝ) ^ (α * (n : ℝ)) := by
      have hpos : 0 ≤ (2 : ℝ) ^ (η * ((cnfTaggedBucketInstance Φ I J).dim : ℝ)) *
          ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε) := by positivity
      have h1le_rpow : (1 : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num)
          (mul_nonneg (by dsimp only [α]; linarith) (Nat.cast_nonneg n))
      linarith [(Nat.ceil_lt_add_one hpos).le]
    simp only [pCall, Polynomial.eval_C, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith [ (Nat.cast_nonneg C_cp : (0 : ℝ) ≤ C_cp),
                (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (α * (n : ℝ))) ]
  rcases reduce_cnf_family_via_closestPair (linearClauseCNFSet c) qClauses
    (fun Φ hΦ ↦ by simpa [qClauses] using hΦ) hSubMem hDec h0δ hαδ pCall hKBound with
    ⟨C_tot, hTot⟩
  exact ⟨C_tot, not_not.mpr hTot⟩

/-- **Polynomial-Dimension Subquadratic Bichromatic Hamming Closest Pair Refutes Width-$k$ SETH**:
if there exist `ε > 0` and constants `a C_cp : ℕ` deciding `bichromaticClosestPairLanguage` on
`Set.univ` within `C_cp * (inst.dim + 1) ^ a * ⌈(inst.numPoints : ℝ) ^ (2 - ε)⌉₊` deterministic
steps, then `StrongExponentialTimeHypothesis` is false. -/
theorem not_strongExponentialTimeHypothesis_of_polyDim_hammingClosestPair {ε : ℝ} (hε : 0 < ε)
    {a C_cp : ℕ}
    (hCP : DecidesWithinStepsOn encodeBichromaticHamming Set.univ bichromaticClosestPairLanguage
      (fun inst ↦ C_cp * (inst.dim + 1) ^ a * ⌈(inst.numPoints : ℝ) ^ (2 - ε)⌉₊)) :
    ¬ StrongExponentialTimeHypothesis := by
  rw [strongExponentialTimeHypothesis_iff, not_forall]
  let ε' : ℝ := min 1 ε
  have hε'_pos : 0 < ε' := lt_min zero_lt_one hε
  have hε'_le1 : ε' ≤ 1 := min_le_left 1 ε
  have hε'_leε : ε' ≤ ε := min_le_right 1 ε
  let δ : ℝ := 1 - ε' / 4
  refine ⟨δ, not_imp.mpr ⟨by dsimp only [δ]; linarith, ?_⟩⟩
  rw [not_exists]
  intro k
  rw [sethFor_iff, not_forall]
  let qClauses : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ^ k
  let α : ℝ := 1 - ε' / 2
  have h0δ : 1 / 2 < δ := by dsimp only [δ]; linarith
  have hαδ : α < δ := by dsimp only [α, δ]; linarith
  let rPoly : Polynomial ℕ := (Polynomial.C 3 * qClauses + Polynomial.C 3) ^ a
  let pCall : Polynomial ℕ := Polynomial.C (4 * (C_cp + 1)) * rPoly
  have hKBound : ∀ Φ ∈ kSATSet k, ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      ((C_cp * ((cnfTaggedBucketInstance Φ I J).dim + 1) ^ a *
        ⌈((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε)⌉₊ : ℕ) : ℝ) ≤
        ((pCall.eval Φ.numVars : ℕ) : ℝ) * (2 : ℝ) ^ (α * (Φ.numVars : ℝ)) := by
    intro Φ hΦ I J _
    let n := Φ.numVars
    let B := cnfSplitLeftLen n
    have hm_le : Φ.clauses.length ≤ qClauses.eval n := by
      simpa [qClauses, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, n] using clauses_length_le_of_mem_kSATSet hΦ
    have hdim_le : ((cnfTaggedBucketInstance Φ I J).dim + 1) ^ a ≤ rPoly.eval n := by
      rw [cnfTaggedBucketInstance_dim]
      simp only [rPoly, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C]
      exact Nat.pow_le_pow_left (by omega) a
    have hpts_le : ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε) ≤
        2 * (2 : ℝ) ^ (α * (n : ℝ)) := by
      rw [cnfTaggedBucketInstance_numPoints]
      have h1le : (1 : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by
        exact_mod_cast (Nat.one_le_pow B 2 (by norm_num))
      have hB_le : (B : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
        dsimp only [B]; rw [cnfSplitLeftLen_def]
        have hdiv : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
        have hcast : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hdiv
        linarith
      calc ((2 ^ B : ℕ) : ℝ) ^ (2 - ε)
          ≤ ((2 ^ B : ℕ) : ℝ) ^ (2 - ε') :=
            Real.rpow_le_rpow_of_exponent_le h1le (by linarith)
        _ = ((2 : ℝ) ^ (B : ℝ)) ^ (2 - ε') := by rw [Real.rpow_natCast]; norm_cast
        _ = (2 : ℝ) ^ ((B : ℝ) * (2 - ε')) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (((n : ℝ) + 1) / 2 * (2 - ε')) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hB_le (by linarith))
        _ ≤ (2 : ℝ) ^ (α * (n : ℝ) + 1) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            dsimp only [α]; linarith
        _ = 2 * (2 : ℝ) ^ (α * (n : ℝ)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
    have hceil_le : (⌈((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε)⌉₊ : ℝ) ≤
        4 * (2 : ℝ) ^ (α * (n : ℝ)) := by
      have hpos : 0 ≤ ((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε) := by positivity
      have h1le_rpow : (1 : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num)
          (mul_nonneg (by dsimp only [α]; linarith) (Nat.cast_nonneg n))
      linarith [(Nat.ceil_lt_add_one hpos).le]
    have hpCall_eval : ((pCall.eval n : ℕ) : ℝ) =
        4 * ((C_cp : ℝ) + 1) * ((rPoly.eval n : ℕ) : ℝ) := by
      simp only [pCall, Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
    rw [hpCall_eval]
    have hd_cast : (((cnfTaggedBucketInstance Φ I J).dim + 1 : ℝ) ^ a) ≤
        ((rPoly.eval n : ℕ) : ℝ) := by
      exact_mod_cast hdim_le
    push_cast
    have hmul1 : (C_cp : ℝ) * (((cnfTaggedBucketInstance Φ I J).dim + 1 : ℝ) ^ a) ≤
        ((C_cp : ℝ) + 1) * ((rPoly.eval n : ℕ) : ℝ) := by
      calc (C_cp : ℝ) * (((cnfTaggedBucketInstance Φ I J).dim + 1 : ℝ) ^ a)
          ≤ ((C_cp : ℝ) + 1) * (((cnfTaggedBucketInstance Φ I J).dim + 1 : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ((C_cp : ℝ) + 1) * ((rPoly.eval n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hd_cast (by positivity)
    calc (C_cp : ℝ) * ((cnfTaggedBucketInstance Φ I J).dim + 1 : ℝ) ^ a *
          (⌈((cnfTaggedBucketInstance Φ I J).numPoints : ℝ) ^ (2 - ε)⌉₊ : ℝ)
        ≤ (((C_cp : ℝ) + 1) * ((rPoly.eval n : ℕ) : ℝ)) *
            (4 * (2 : ℝ) ^ (α * (n : ℝ))) :=
          mul_le_mul hmul1 hceil_le (by positivity) (by positivity)
      _ = 4 * ((C_cp : ℝ) + 1) * ((rPoly.eval n : ℕ) : ℝ) *
            (2 : ℝ) ^ (α * (n : ℝ)) := by ring
  rcases reduce_cnf_family_via_closestPair (kSATSet k) qClauses
    (fun Φ hΦ ↦ by
      simpa [qClauses, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C] using clauses_length_le_of_mem_kSATSet hΦ)
    (S_cp := Set.univ) (fun _ _ _ _ _ ↦ Set.mem_univ _) hCP h0δ hαδ pCall hKBound with
    ⟨C_tot, hTot⟩
  exact ⟨C_tot, not_not.mpr hTot⟩

end Computability
