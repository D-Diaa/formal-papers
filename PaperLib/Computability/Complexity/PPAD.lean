module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Total Search Problems, $\mathrm{TFNP}$, `EndOfTheLine`, and the Class $\mathrm{PPAD}$

Formalizes total polynomial-time search problems (`Computability.TotalSearchProblem`),
$\mathrm{TFNP}$ (`Computability.InTFNP`), $\mathrm{FP}$ (`Computability.InFP`), polynomial-time
search reductions (`Computability.PolyTimeSearchReducible`), multi-output De Morgan circuits
(`Computability.MultiCircuit`), Papadimitriou's directed-path parity problem
$\textsc{End-Of-The-Line}$ (`Computability.EndOfTheLineInstance`,
`Computability.endOfTheLineProblem`), $\mathrm{PPAD}$ (`Computability.InPPAD`), completeness
(`Computability.IsPPADHard`, `Computability.IsPPADComplete`), and $\mathrm{PPAD} = \mathrm{FP}$
(`Computability.PPADEqFP`) under standard Lean axioms.

## Main declarations

- `Computability.TotalSearchProblem`, `Computability.InTFNP`, `Computability.InFP`,
  `Computability.PolyTimeSearchReducible`, `Computability.InFP.of_searchReducible`.
- `Computability.MultiCircuit`, `Computability.EndOfTheLineInstance`,
  `Computability.IsEndOfTheLineSolution`, `Computability.endOfTheLineProblem`,
  `Computability.encodeEndOfTheLine`, `Computability.parseEndOfTheLine`,
  `Computability.endOfTheLineProblem_inTFNP`.
- `Computability.InPPAD`, `Computability.IsPPADHard`, `Computability.IsPPADComplete`,
  `Computability.endOfTheLineProblem_isPPADComplete`, `Computability.PPADEqFP`,
  `Computability.ppadEqFP_iff_endOfTheLine_inFP`, `Computability.IsPPADComplete.inFP_iff_ppadEqFP`,
  `Computability.twoBitPathInstance`, `Computability.isEndOfTheLineSolution_twoBitPathInstance_iff`.
-/

@[expose] public section

namespace Computability
open Turing

/-! ### Section 1: Total Search Problems, `InTFNP`, `InFP`, and Search Reductions -/

/-- A total search problem from instance carrier `α` to witness carrier `β`: a binary search
relation `rel : α → β → Prop` such that every instance `x : α` admits at least one valid witness
`y : β`. -/
structure TotalSearchProblem (α β : Type) where
  /-- Search relation specifying when `y : β` is a valid solution for instance `x : α`. -/
  rel : α → β → Prop
  /-- Totality guarantee: every instance `x : α` admits at least one valid witness `y : β`. -/
  total : ∀ x : α, ∃ y : β, rel x y

/-- Extensionality for `TotalSearchProblem`. -/
@[ext] theorem TotalSearchProblem.ext {α β : Type} {P₁ P₂ : TotalSearchProblem α β}
    (h : ∀ x y, P₁.rel x y ↔ P₂.rel x y) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]; ext x y; exact h x y

@[simp] lemma TotalSearchProblem.mk_rel {α β : Type} (r : α → β → Prop) (ht : ∀ x, ∃ y, r x y) :
    (TotalSearchProblem.mk r ht).rel = r := rfl

/-- Total polynomial-time nondeterministic search class ($\mathrm{TFNP}_{e_\alpha, e_\beta}$):
`P.rel` is decided by a polynomial-time Boolean verifier `V : α × β → Bool` and some polynomial `q`
bounds the encoded length of at least one valid witness per instance. -/
def InTFNP {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × β → Bool),
    ComputableInPolyTime (encodeProdList ea eb) encodeBool V ∧
      (∀ x y, V (x, y) = true ↔ P.rel x y) ∧
      ∀ x, ∃ y, (eb y).length ≤ q.eval (ea x).length ∧ P.rel x y
lemma inTFNP_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : InTFNP ea eb P =
      (∃ (q : Polynomial ℕ) (V : α × β → Bool),
        ComputableInPolyTime (encodeProdList ea eb) encodeBool V ∧
          (∀ x y, V (x, y) = true ↔ P.rel x y) ∧
          ∀ x, ∃ y, (eb y).length ≤ q.eval (ea x).length ∧ P.rel x y) := rfl
@[simp, grind =] lemma inTFNP_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {P : TotalSearchProblem α β} : InTFNP ea eb P ↔
      ∃ (q : Polynomial ℕ) (V : α × β → Bool),
        ComputableInPolyTime (encodeProdList ea eb) encodeBool V ∧
          (∀ x y, V (x, y) = true ↔ P.rel x y) ∧
          ∀ x, ∃ y, (eb y).length ≤ q.eval (ea x).length ∧ P.rel x y := Iff.rfl

/-- Deterministic polynomial-time search class ($\mathrm{FP}_{e_\alpha, e_\beta}$): some
polynomial-time computable function `f : α → β` selects a valid witness for every instance. -/
def InFP {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, P.rel x (f x)
lemma inFP_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) :
    InFP ea eb P = (∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, P.rel x (f x)) := rfl
@[simp, grind =] lemma inFP_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {P : TotalSearchProblem α β} :
    InFP ea eb P ↔ ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, P.rel x (f x) := Iff.rfl

/-- Polynomial-time many-one search reducibility between total search problems via forward map
`f : α₁ → α₂` and witness map `g : α₁ × β₂ → β₁`. -/
def PolyTimeSearchReducible {α₁ β₁ α₂ β₂ α₁Γ β₁Γ α₂Γ β₂Γ : Type}
    (ea₁ : α₁ → List α₁Γ) (eb₁ : β₁ → List β₁Γ) (ea₂ : α₂ → List α₂Γ) (eb₂ : β₂ → List β₂Γ)
    (P₁ : TotalSearchProblem α₁ β₁) (P₂ : TotalSearchProblem α₂ β₂) : Prop :=
  ∃ (f : α₁ → α₂) (g : α₁ × β₂ → β₁), ComputableInPolyTime ea₁ ea₂ f ∧
    ComputableInPolyTime (encodeProdList ea₁ eb₂) eb₁ g ∧
    ∀ x y, P₂.rel (f x) y → P₁.rel x (g (x, y))
lemma polyTimeSearchReducible_def {α₁ β₁ α₂ β₂ α₁Γ β₁Γ α₂Γ β₂Γ : Type}
    (ea₁ : α₁ → List α₁Γ) (eb₁ : β₁ → List β₁Γ) (ea₂ : α₂ → List α₂Γ) (eb₂ : β₂ → List β₂Γ)
    (P₁ : TotalSearchProblem α₁ β₁) (P₂ : TotalSearchProblem α₂ β₂) :
    PolyTimeSearchReducible ea₁ eb₁ ea₂ eb₂ P₁ P₂ = (∃ (f : α₁ → α₂) (g : α₁ × β₂ → β₁),
      ComputableInPolyTime ea₁ ea₂ f ∧ ComputableInPolyTime (encodeProdList ea₁ eb₂) eb₁ g ∧
        ∀ x y, P₂.rel (f x) y → P₁.rel x (g (x, y))) := rfl
@[simp, grind =] lemma polyTimeSearchReducible_iff {α₁ β₁ α₂ β₂ α₁Γ β₁Γ α₂Γ β₂Γ : Type}
    {ea₁ : α₁ → List α₁Γ} {eb₁ : β₁ → List β₁Γ} {ea₂ : α₂ → List α₂Γ} {eb₂ : β₂ → List β₂Γ}
    {P₁ : TotalSearchProblem α₁ β₁} {P₂ : TotalSearchProblem α₂ β₂} :
    PolyTimeSearchReducible ea₁ eb₁ ea₂ eb₂ P₁ P₂ ↔ ∃ (f : α₁ → α₂) (g : α₁ × β₂ → β₁),
      ComputableInPolyTime ea₁ ea₂ f ∧ ComputableInPolyTime (encodeProdList ea₁ eb₂) eb₁ g ∧
        ∀ x y, P₂.rel (f x) y → P₁.rel x (g (x, y)) := Iff.rfl

/-- Reflexivity of polynomial-time search reducibility over finite alphabets. -/
theorem PolyTimeSearchReducible.refl {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (P : TotalSearchProblem α β) :
    PolyTimeSearchReducible ea eb ea eb P P :=
  ⟨id, Prod.snd, computableInPolyTime_id ea, computableInPolyTime_snd ea eb, fun _ _ h ↦ h⟩

/-- Transitivity of polynomial-time search reducibility. -/
theorem PolyTimeSearchReducible.trans {α₁ β₁ α₂ β₂ α₃ β₃ α₁Γ β₁Γ α₂Γ β₂Γ α₃Γ β₃Γ : Type}
    {ea₁ : α₁ → List α₁Γ} {eb₁ : β₁ → List β₁Γ} {ea₂ : α₂ → List α₂Γ} {eb₂ : β₂ → List β₂Γ}
    {ea₃ : α₃ → List α₃Γ} {eb₃ : β₃ → List β₃Γ} {P₁ : TotalSearchProblem α₁ β₁}
    {P₂ : TotalSearchProblem α₂ β₂} {P₃ : TotalSearchProblem α₃ β₃}
    (h₁₂ : PolyTimeSearchReducible ea₁ eb₁ ea₂ eb₂ P₁ P₂)
    (h₂₃ : PolyTimeSearchReducible ea₂ eb₂ ea₃ eb₃ P₂ P₃) :
    PolyTimeSearchReducible ea₁ eb₁ ea₃ eb₃ P₁ P₃ := by
  rcases h₁₂ with ⟨f₁, g₁, hf₁, hg₁, hrel₁⟩; rcases h₂₃ with ⟨f₂, g₂, hf₂, hg₂, hrel₂⟩
  rcases computableInPolyTime_iff.mp hf₁ with ⟨Mf₁⟩
  rcases computableInPolyTime_iff.mp hf₂ with ⟨Mf₂⟩
  rcases computableInPolyTime_iff.mp hg₁ with ⟨Mg₁⟩
  rcases computableInPolyTime_iff.mp hg₂ with ⟨Mg₂⟩
  let _ := Mf₁.tm.Γk₀Fin; let _ : Fintype α₁Γ := Fintype.ofEquiv _ Mf₁.inputAlphabet
  let _ := Mf₂.tm.Γk₀Fin; let _ : Fintype α₂Γ := Fintype.ofEquiv _ Mf₂.inputAlphabet
  let _ := Mg₁.tm.Γk₀Fin; let _ : Fintype (α₁Γ ⊕ β₂Γ) := Fintype.ofEquiv _ Mg₁.inputAlphabet
  let _ : Fintype β₂Γ := Fintype.ofInjective (Sum.inr : β₂Γ → α₁Γ ⊕ β₂Γ) Sum.inr_injective
  let _ := Mg₂.tm.Γk₀Fin; let _ : Fintype (α₂Γ ⊕ β₃Γ) := Fintype.ofEquiv _ Mg₂.inputAlphabet
  let _ : Fintype β₃Γ := Fintype.ofInjective (Sum.inr : β₃Γ → α₂Γ ⊕ β₃Γ) Sum.inr_injective
  have hfst := computableInPolyTime_fst ea₁ eb₃; have hsnd := computableInPolyTime_snd ea₁ eb₃
  exact ⟨f₂ ∘ f₁, fun p ↦ g₁ (p.1, g₂ (f₁ p.1, p.2)), hf₁.comp hf₂,
    (hfst.prodMk (((hfst.comp hf₁).prodMk hsnd).comp hg₂)).comp hg₁,
    fun x z hz ↦ hrel₁ x (g₂ (f₁ x, z)) (hrel₂ (f₁ x) z hz)⟩

/-- Downward closure of `InFP` under polynomial-time search reductions. -/
theorem InFP.of_searchReducible {α₁ β₁ α₂ β₂ α₁Γ β₁Γ α₂Γ β₂Γ : Type}
    {ea₁ : α₁ → List α₁Γ} {eb₁ : β₁ → List β₁Γ} {ea₂ : α₂ → List α₂Γ} {eb₂ : β₂ → List β₂Γ}
    {P₁ : TotalSearchProblem α₁ β₁} {P₂ : TotalSearchProblem α₂ β₂}
    (hred : PolyTimeSearchReducible ea₁ eb₁ ea₂ eb₂ P₁ P₂) (h₂ : InFP ea₂ eb₂ P₂) :
    InFP ea₁ eb₁ P₁ := by
  rcases hred with ⟨f, g, hf, hg, hrel⟩; rcases h₂ with ⟨s, hs, hs_rel⟩
  rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩; rcases computableInPolyTime_iff.mp hg with ⟨Mg⟩
  let _ := Mf.tm.Γk₀Fin; let _ : Fintype α₁Γ := Fintype.ofEquiv _ Mf.inputAlphabet
  let _ := Mg.tm.Γk₀Fin; let _ : Fintype (α₁Γ ⊕ β₂Γ) := Fintype.ofEquiv _ Mg.inputAlphabet
  let _ : Fintype β₂Γ := Fintype.ofInjective (Sum.inr : β₂Γ → α₁Γ ⊕ β₂Γ) Sum.inr_injective
  exact ⟨fun x ↦ g (x, s (f x)), ((computableInPolyTime_id ea₁).prodMk (hf.comp hs)).comp hg,
    fun x ↦ hrel x (s (f x)) (hs_rel (f x))⟩

/-- Pulling back a `TotalSearchProblem α₂ β` in `InTFNP ea₂ eb` along a polynomial-time instance
map `f : α₁ → α₂` preserves `InTFNP`. -/
theorem InTFNP.pullback {α₁ α₂ β α₁Γ α₂Γ βΓ : Type}
    {ea₁ : α₁ → List α₁Γ} {ea₂ : α₂ → List α₂Γ} {eb : β → List βΓ}
    {P : TotalSearchProblem α₂ β} (hP : InTFNP ea₂ eb P)
    {f : α₁ → α₂} (hf : ComputableInPolyTime ea₁ ea₂ f) :
    InTFNP ea₁ eb ⟨fun x y ↦ P.rel (f x) y, fun x ↦ P.total (f x)⟩ := by
  rcases hP with ⟨q, V, hVP, hVrel, hq⟩
  rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩; rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let _ := Mf.tm.Γk₀Fin; let _ : Fintype α₁Γ := Fintype.ofEquiv _ Mf.inputAlphabet
  let _ := MV.tm.Γk₀Fin; let _ : Fintype (α₂Γ ⊕ βΓ) := Fintype.ofEquiv _ MV.inputAlphabet
  let _ : Fintype α₂Γ := Fintype.ofInjective (Sum.inl : α₂Γ → α₂Γ ⊕ βΓ) Sum.inl_injective
  let _ : Fintype βΓ := Fintype.ofInjective (Sum.inr : βΓ → α₂Γ ⊕ βΓ) Sum.inr_injective
  have hmap := ((computableInPolyTime_fst ea₁ eb).comp hf).prodMk (computableInPolyTime_snd ea₁ eb)
  refine ⟨q.comp Mf.outputBoundPoly, fun p ↦ V (f p.1, p.2), hmap.comp hVP,
    fun x y ↦ hVrel (f x) y, fun x ↦ ?_⟩
  rcases hq (f x) with ⟨y, hylen, hyrel⟩
  exact ⟨y, hylen.trans ((q.monotone_eval_nat (Mf.length_output_le x)).trans
    (by rw [Polynomial.eval_comp])), hyrel⟩

/-! ### Section 2: Multi-Output Straight-Line Circuits and `EndOfTheLine` -/

/-- A multi-output straight-line De Morgan Boolean circuit with `n` input wires and `m` output
wires: a shared acyclic gate list `gates` of length `size` over `Fin n` together with `m` terminal
stage-`size` wires `outputs : Fin m → BooleanCircuit.Wire (Fin n) size`. -/
structure MultiCircuit (n m : ℕ) where
  /-- Number of internal De Morgan gates in the circuit. -/
  size : ℕ
  /-- Topologically ordered sequence of internal De Morgan gates over `Fin n`. -/
  gates : (k : Fin size) → BooleanCircuit.Gate (Fin n) k.val
  /-- Output wires indexed by `Fin m`, drawn from constants, inputs, or internal gates. -/
  outputs : Fin m → BooleanCircuit.Wire (Fin n) size

/-- Extensionality for `MultiCircuit`. -/
@[ext] theorem MultiCircuit.ext {n m : ℕ} {C₁ C₂ : MultiCircuit n m}
    (hs : C₁.size = C₂.size) (hg : HEq C₁.gates C₂.gates) (ho : HEq C₁.outputs C₂.outputs) :
    C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hs hg ho; subst hs; cases hg; cases ho; rfl

namespace MultiCircuit

@[simp] lemma mk_size {n m : ℕ} (s : ℕ) (g : (k : Fin s) → BooleanCircuit.Gate (Fin n) k.val)
    (o : Fin m → BooleanCircuit.Wire (Fin n) s) : (MultiCircuit.mk s g o).size = s := rfl
@[simp] lemma mk_gates {n m : ℕ} (s : ℕ) (g : (k : Fin s) → BooleanCircuit.Gate (Fin n) k.val)
    (o : Fin m → BooleanCircuit.Wire (Fin n) s) : (MultiCircuit.mk s g o).gates = g := rfl
@[simp] lemma mk_outputs {n m : ℕ} (s : ℕ) (g : (k : Fin s) → BooleanCircuit.Gate (Fin n) k.val)
    (o : Fin m → BooleanCircuit.Wire (Fin n) s) : (MultiCircuit.mk s g o).outputs = o := rfl

/-- Single-output `BooleanCircuit.Circuit (Fin n)` obtained by selecting output wire `i : Fin m`. -/
def toCircuit {n m : ℕ} (C : MultiCircuit n m) (i : Fin m) : BooleanCircuit.Circuit (Fin n) :=
  ⟨C.size, C.gates, C.outputs i⟩
lemma toCircuit_def {n m : ℕ} (C : MultiCircuit n m) (i : Fin m) :
    C.toCircuit i = ⟨C.size, C.gates, C.outputs i⟩ := rfl

/-- Value computed at internal gate `k : Fin C.size` of `C` under input `v : Fin n → Bool`. -/
def gateVal {n m : ℕ} (C : MultiCircuit n m) (v : Fin n → Bool) (k : Fin C.size) : Bool :=
  (BooleanCircuit.Circuit.mk C.size C.gates (.const false)).gateVal v k

/-- Recursive gate-evaluation equation for `MultiCircuit.gateVal`. -/
lemma gateVal_eq {n m : ℕ} (C : MultiCircuit n m) (v : Fin n → Bool) (k : Fin C.size) :
    C.gateVal v k = (C.gates k).evalVal v
      (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  BooleanCircuit.Circuit.gateVal_eq ⟨C.size, C.gates, .const false⟩ v k

/-- Evaluates `C : MultiCircuit n m` at input `v : Fin n → Bool` into `Fin m → Bool`. -/
def eval {n m : ℕ} (C : MultiCircuit n m) (v : Fin n → Bool) : Fin m → Bool :=
  fun i ↦ (C.outputs i).evalVal v (fun j : Fin C.size ↦ C.gateVal v j)
lemma eval_def {n m : ℕ} (C : MultiCircuit n m) (v : Fin n → Bool) :
    C.eval v = fun i ↦ (C.outputs i).evalVal v (fun j : Fin C.size ↦ C.gateVal v j) := rfl
@[simp, grind =] lemma eval_apply {n m : ℕ} (C : MultiCircuit n m) (v : Fin n → Bool) (i : Fin m) :
    C.eval v i = (C.outputs i).evalVal v (fun j : Fin C.size ↦ C.gateVal v j) := rfl

/-- Coordinate `i` of `C.eval v` agrees with evaluating `C.toCircuit i`. -/
@[simp, grind =] lemma toCircuit_eval {n m : ℕ} (C : MultiCircuit n m) (v : Fin n → Bool)
    (i : Fin m) : (C.toCircuit i).eval v = C.eval v i := by
  rw [BooleanCircuit.Circuit.eval_def, BooleanCircuit.Circuit.wireVal_def, eval_apply,
    toCircuit_def]; congr 1; ext j; dsimp only [gateVal]
  exact BooleanCircuit.Circuit.gateVal_congr_prefix
    (C₁ := ⟨C.size, C.gates, C.outputs i⟩) (C₂ := ⟨C.size, C.gates, .const false⟩)
    le_rfl le_rfl (fun _ _ ↦ rfl) v j.val j.isLt

end MultiCircuit

/-- An instance of Papadimitriou's canonical $\mathrm{PPAD}$-complete problem
$\textsc{End-Of-The-Line}$: dimension parameter `dimMinusOne : ℕ` (giving vertex dimension
`dim = dimMinusOne + 1 ≥ 1`) together with candidate successor and predecessor `MultiCircuit`s. -/
structure EndOfTheLineInstance where
  /-- Dimension minus one, so vertices have positive bit-length `dimMinusOne + 1`. -/
  dimMinusOne : ℕ
  /-- Candidate successor circuit `{0, 1}^(dimMinusOne + 1) → {0, 1}^(dimMinusOne + 1)`. -/
  succCircuit : MultiCircuit (dimMinusOne + 1) (dimMinusOne + 1)
  /-- Candidate predecessor circuit `{0, 1}^(dimMinusOne + 1) → {0, 1}^(dimMinusOne + 1)`. -/
  predCircuit : MultiCircuit (dimMinusOne + 1) (dimMinusOne + 1)

/-- Extensionality for `EndOfTheLineInstance`. -/
@[ext] theorem EndOfTheLineInstance.ext {I₁ I₂ : EndOfTheLineInstance}
    (hd : I₁.dimMinusOne = I₂.dimMinusOne) (hs : HEq I₁.succCircuit I₂.succCircuit)
    (hp : HEq I₁.predCircuit I₂.predCircuit) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hd hs hp; subst hd; cases hs; cases hp; rfl

namespace EndOfTheLineInstance
/-- Positive hypercube dimension `dim := dimMinusOne + 1` of an `EndOfTheLineInstance`. -/
abbrev dim (I : EndOfTheLineInstance) : ℕ := I.dimMinusOne + 1
lemma dim_def (I : EndOfTheLineInstance) : I.dim = I.dimMinusOne + 1 := rfl
/-- Every `EndOfTheLineInstance` has positive vertex dimension `0 < I.dim`. -/
lemma dim_pos (I : EndOfTheLineInstance) : 0 < I.dim := Nat.succ_pos I.dimMinusOne
/-- Every `EndOfTheLineInstance` has vertex dimension at least `1`. -/
lemma one_le_dim (I : EndOfTheLineInstance) : 1 ≤ I.dim := Nat.succ_le_succ (Nat.zero_le _)
end EndOfTheLineInstance

/-- Distinguished all-zero (`false`) vertex `0^n` of the Boolean hypercube `Fin n → Bool`. -/
def zeroVertex {n : ℕ} : Fin n → Bool := fun _ ↦ false
lemma zeroVertex_def {n : ℕ} : (zeroVertex : Fin n → Bool) = fun _ ↦ false := rfl
@[simp, grind =] lemma zeroVertex_apply {n : ℕ} (i : Fin n) :
    (zeroVertex : Fin n → Bool) i = false := rfl

/-- Validated outgoing neighbor of `u` in `I`: returns `some v` for `v := I.succCircuit.eval u`
when `v ≠ u` and `I.predCircuit.eval v = u`, and `none` otherwise. -/
def outNeighbor? (I : EndOfTheLineInstance) (u : Fin I.dim → Bool) : Option (Fin I.dim → Bool) :=
  let v := I.succCircuit.eval u; if v ≠ u ∧ I.predCircuit.eval v = u then some v else none
lemma outNeighbor?_def (I : EndOfTheLineInstance) (u : Fin I.dim → Bool) :
    outNeighbor? I u = (let v := I.succCircuit.eval u
      if v ≠ u ∧ I.predCircuit.eval v = u then some v else none) := rfl

/-- Validated incoming neighbor of `v` in `I`: returns `some u` for `u := I.predCircuit.eval v`
when `u ≠ v` and `I.succCircuit.eval u = v`, and `none` otherwise. -/
def inNeighbor? (I : EndOfTheLineInstance) (v : Fin I.dim → Bool) : Option (Fin I.dim → Bool) :=
  let u := I.predCircuit.eval v; if u ≠ v ∧ I.succCircuit.eval u = v then some u else none
lemma inNeighbor?_def (I : EndOfTheLineInstance) (v : Fin I.dim → Bool) :
    inNeighbor? I v = (let u := I.predCircuit.eval v
      if u ≠ v ∧ I.succCircuit.eval u = v then some u else none) := rfl

/-- Mutual-consistency reciprocity: `u` has outgoing neighbor `v` iff `v` has incoming neighbor
`u`. -/
theorem outNeighbor?_eq_some_iff_inNeighbor?_eq_some (I : EndOfTheLineInstance)
    (u v : Fin I.dim → Bool) : outNeighbor? I u = some v ↔ inNeighbor? I v = some u := by
  rw [outNeighbor?_def, inNeighbor?_def]; dsimp only; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (split_ifs at h with hc; obtain rfl := Option.some.inj h; rw [hc.2];
      exact ite_eq_left ⟨hc.1.symm, rfl⟩)

@[simp, grind =] lemma isSome_outNeighbor?_iff (I : EndOfTheLineInstance) (u : Fin I.dim → Bool) :
    (outNeighbor? I u).isSome = true ↔
      I.succCircuit.eval u ≠ u ∧ I.predCircuit.eval (I.succCircuit.eval u) = u := by
  rw [outNeighbor?_def]; dsimp only; split_ifs with h <;> simp [h]
@[simp, grind =] lemma isSome_inNeighbor?_iff (I : EndOfTheLineInstance) (v : Fin I.dim → Bool) :
    (inNeighbor? I v).isSome = true ↔
      I.predCircuit.eval v ≠ v ∧ I.succCircuit.eval (I.predCircuit.eval v) = v := by
  rw [inNeighbor?_def]; dsimp only; split_ifs with h <;> simp [h]

/-- Solution predicate for `EndOfTheLineInstance`: a bit-string `w` of length `I.dim` whose vertex
`v` either witnesses that `0^n` fails to be a standard degree-`(0, 1)` source, or is an imbalanced
vertex `v ≠ zeroVertex` with `(outNeighbor? I v).isSome ≠ (inNeighbor? I v).isSome`. -/
def IsEndOfTheLineSolution (I : EndOfTheLineInstance) (w : List Bool) : Prop :=
  w.length = I.dim ∧
    let v : Fin I.dim → Bool := fun i ↦ w.getD i.1 false
    (v = zeroVertex ∧ ¬ ((outNeighbor? I zeroVertex).isSome ∧ (inNeighbor? I zeroVertex).isNone)) ∨
      (v ≠ zeroVertex ∧ (outNeighbor? I v).isSome ≠ (inNeighbor? I v).isSome)
lemma isEndOfTheLineSolution_def (I : EndOfTheLineInstance) (w : List Bool) :
    IsEndOfTheLineSolution I w = (w.length = I.dim ∧ let v := fun i : Fin I.dim ↦ w.getD i.1 false
      (v = zeroVertex ∧
        ¬ ((outNeighbor? I zeroVertex).isSome ∧ (inNeighbor? I zeroVertex).isNone)) ∨
        (v ≠ zeroVertex ∧ (outNeighbor? I v).isSome ≠ (inNeighbor? I v).isSome)) := rfl
@[simp, grind =] lemma isEndOfTheLineSolution_iff {I : EndOfTheLineInstance} {w : List Bool} :
    IsEndOfTheLineSolution I w ↔ w.length = I.dim ∧ let v := fun i : Fin I.dim ↦ w.getD i.1 false
      (v = zeroVertex ∧
        ¬ ((outNeighbor? I zeroVertex).isSome ∧ (inNeighbor? I zeroVertex).isNone)) ∨
        (v ≠ zeroVertex ∧ (outNeighbor? I v).isSome ≠ (inNeighbor? I v).isSome) := Iff.rfl

/-- Unconditional totality of $\textsc{End-Of-The-Line}$: every `EndOfTheLineInstance` admits at
least one valid solution bit-string `w : List Bool`. -/
theorem exists_isEndOfTheLineSolution (I : EndOfTheLineInstance) :
    ∃ w : List Bool, IsEndOfTheLineSolution I w := by
  by_cases h0 : (outNeighbor? I zeroVertex).isSome ∧ (inNeighbor? I zeroVertex).isNone
  · let A : Finset (Fin I.dim → Bool) := Finset.univ.filter fun u ↦ (outNeighbor? I u).isSome
    let B : Finset (Fin I.dim → Bool) := Finset.univ.filter fun v ↦ (inNeighbor? I v).isSome
    have hcard : A.card = B.card := by
      refine Finset.card_bij (fun u hu ↦ (outNeighbor? I u).get (Finset.mem_filter.mp hu).2)
        (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun v hv ↦ ?_)
      · have hs := (Option.some_get (Finset.mem_filter.mp hu).2).symm
        have hin := (outNeighbor?_eq_some_iff_inNeighbor?_eq_some I u _).mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hin]; rfl⟩
      · have hs₁ := (Option.some_get (Finset.mem_filter.mp hu₁).2).symm
        have hs₂ : outNeighbor? I u₂ =
            some ((outNeighbor? I u₁).get (Finset.mem_filter.mp hu₁).2) := by
          rw [heq]; exact (Option.some_get _).symm
        have hi₁ := (outNeighbor?_eq_some_iff_inNeighbor?_eq_some I u₁ _).mp hs₁
        exact Option.some.inj (hi₁.symm.trans
          ((outNeighbor?_eq_some_iff_inNeighbor?_eq_some I u₂ _).mp hs₂))
      · have hin := (Option.some_get (Finset.mem_filter.mp hv).2).symm
        have hout := (outNeighbor?_eq_some_iff_inNeighbor?_eq_some I _ v).mpr hin
        exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hout]; rfl⟩,
          Option.some.inj ((Option.some_get _).trans hout)⟩
    have hzA : (zeroVertex : Fin I.dim → Bool) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.1⟩
    have hzB : (zeroVertex : Fin I.dim → Bool) ∉ B := fun hm ↦ by
      have his := (Finset.mem_filter.mp hm).2
      rw [Option.isNone_iff_eq_none.mp h0.2] at his; cases his
    have hex : ∃ v : Fin I.dim → Bool,
        v ≠ zeroVertex ∧ (outNeighbor? I v).isSome ≠ (inNeighbor? I v).isSome := by
      by_contra hall; push Not at hall
      have hsub : B ⊆ A := fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hall v fun h ↦ hzB (h ▸ hv)).trans (Finset.mem_filter.mp hv).2⟩
      exact hzB (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard) ▸ hzA)
    rcases hex with ⟨v, hvne, hvim⟩; refine ⟨(List.finRange I.dim).map v, by simp, ?_⟩
    have hv_eq : (fun i : Fin I.dim ↦ ((List.finRange I.dim).map v).getD i.1 false) = v := by
      ext i; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [i.isLt])]; simp
    dsimp only; rw [hv_eq]; exact Or.inr ⟨hvne, hvim⟩
  · refine ⟨List.replicate I.dim false, List.length_replicate, ?_⟩
    have hz_eq : (fun i : Fin I.dim ↦ (List.replicate I.dim false).getD i.1 false) =
        zeroVertex := by
      ext i; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [i.isLt, zeroVertex]
    dsimp only; rw [hz_eq]; exact Or.inl ⟨rfl, h0⟩

/-- Canonical $\mathrm{PPAD}$ total search problem $\textsc{End-Of-The-Line}$. -/
def endOfTheLineProblem : TotalSearchProblem EndOfTheLineInstance (List Bool) :=
  ⟨IsEndOfTheLineSolution, exists_isEndOfTheLineSolution⟩
lemma endOfTheLineProblem_def :
    endOfTheLineProblem = ⟨IsEndOfTheLineSolution, exists_isEndOfTheLineSolution⟩ := rfl
@[simp, grind =] lemma endOfTheLineProblem_rel (I : EndOfTheLineInstance) (w : List Bool) :
    endOfTheLineProblem.rel I w ↔ IsEndOfTheLineSolution I w := Iff.rfl

/-! ### Section 3: Prefix-Free Unary Encoding, Retraction, and `InTFNP` Membership -/

/-- Encodes a stage-`k` circuit wire over `Fin n` as a natural number strictly below `2 + n + k`. -/
def encodeWireNat {n k : ℕ} : BooleanCircuit.Wire (Fin n) k → ℕ
  | .const false => 0 | .const true => 1 | .input i => 2 + i.val | .gate j => 2 + n + j.val
lemma encodeWireNat_def {n k : ℕ} (w : BooleanCircuit.Wire (Fin n) k) :
    encodeWireNat w = match w with
      | .const false => 0 | .const true => 1
      | .input i => 2 + i.val | .gate j => 2 + n + j.val := rfl
@[simp, grind =] lemma encodeWireNat_const_false {n k : ℕ} :
    encodeWireNat (.const false : BooleanCircuit.Wire (Fin n) k) = 0 := rfl
@[simp, grind =] lemma encodeWireNat_const_true {n k : ℕ} :
    encodeWireNat (.const true : BooleanCircuit.Wire (Fin n) k) = 1 := rfl
@[simp, grind =] lemma encodeWireNat_input {n k : ℕ} (i : Fin n) :
    encodeWireNat (.input i : BooleanCircuit.Wire (Fin n) k) = 2 + i.val := rfl
@[simp, grind =] lemma encodeWireNat_gate {n k : ℕ} (j : Fin k) :
    encodeWireNat (.gate j : BooleanCircuit.Wire (Fin n) k) = 2 + n + j.val := rfl

/-- Every encoded stage-`k` wire index over `Fin n` is strictly below `2 + n + k`. -/
lemma encodeWireNat_lt {n k : ℕ} (w : BooleanCircuit.Wire (Fin n) k) :
    encodeWireNat w < 2 + n + k := by
  cases w with
  | const b => cases b <;> (simp only [encodeWireNat_const_false, encodeWireNat_const_true]; omega)
  | input i => have := i.isLt; simp only [encodeWireNat_input]; omega
  | gate j => have := j.isLt; simp only [encodeWireNat_gate]; omega

/-- Canonical prefix-free unary bit-string body of a `MultiCircuit n m`. -/
def encodeMultiCircuitBody {n m : ℕ} (C : MultiCircuit n m) : List Bool :=
  ((List.finRange C.size).flatMap fun k ↦ match C.gates k with
    | .compl w => encodeUnaryNat 0 ++ encodeUnaryNat (encodeWireNat w) ++ encodeUnaryNat 0
    | .inf w₁ w₂ =>
      encodeUnaryNat 1 ++ encodeUnaryNat (encodeWireNat w₁) ++ encodeUnaryNat (encodeWireNat w₂)
    | .sup w₁ w₂ =>
      encodeUnaryNat 2 ++ encodeUnaryNat (encodeWireNat w₁) ++ encodeUnaryNat (encodeWireNat w₂)) ++
  ((List.finRange m).flatMap fun i ↦ encodeUnaryNat (encodeWireNat (C.outputs i)))
lemma encodeMultiCircuitBody_def {n m : ℕ} (C : MultiCircuit n m) :
    encodeMultiCircuitBody C = ((List.finRange C.size).flatMap fun k ↦ match C.gates k with
      | .compl w => encodeUnaryNat 0 ++ encodeUnaryNat (encodeWireNat w) ++ encodeUnaryNat 0
      | .inf w₁ w₂ =>
        encodeUnaryNat 1 ++ encodeUnaryNat (encodeWireNat w₁) ++ encodeUnaryNat (encodeWireNat w₂)
      | .sup w₁ w₂ =>
        encodeUnaryNat 2 ++ encodeUnaryNat (encodeWireNat w₁) ++
          encodeUnaryNat (encodeWireNat w₂)) ++
    ((List.finRange m).flatMap fun i ↦ encodeUnaryNat (encodeWireNat (C.outputs i))) := rfl

/-- Canonical prefix-free unary bit-string encoding of `I : EndOfTheLineInstance`. -/
def encodeEndOfTheLine (I : EndOfTheLineInstance) : List Bool :=
  encodeUnaryNat I.dimMinusOne ++ encodeUnaryNat I.succCircuit.size ++
    encodeUnaryNat I.predCircuit.size ++
    encodeMultiCircuitBody I.succCircuit ++ encodeMultiCircuitBody I.predCircuit
lemma encodeEndOfTheLine_def (I : EndOfTheLineInstance) :
    encodeEndOfTheLine I = encodeUnaryNat I.dimMinusOne ++ encodeUnaryNat I.succCircuit.size ++
      encodeUnaryNat I.predCircuit.size ++
      encodeMultiCircuitBody I.succCircuit ++ encodeMultiCircuitBody I.predCircuit := rfl

/-- The vertex dimension `I.dim` is bounded by `(encodeEndOfTheLine I).length`. -/
theorem dim_le_length_encodeEndOfTheLine (I : EndOfTheLineInstance) :
    I.dim ≤ (encodeEndOfTheLine I).length := by
  rw [encodeEndOfTheLine_def, EndOfTheLineInstance.dim_def]
  simp only [List.length_append, length_encodeUnaryNat]; omega
/-- The gate count `I.succCircuit.size` is bounded by `(encodeEndOfTheLine I).length`. -/
theorem succSize_le_length_encodeEndOfTheLine (I : EndOfTheLineInstance) :
    I.succCircuit.size ≤ (encodeEndOfTheLine I).length := by
  rw [encodeEndOfTheLine_def]; simp only [List.length_append, length_encodeUnaryNat]; omega
/-- The gate count `I.predCircuit.size` is bounded by `(encodeEndOfTheLine I).length`. -/
theorem predSize_le_length_encodeEndOfTheLine (I : EndOfTheLineInstance) :
    I.predCircuit.size ≤ (encodeEndOfTheLine I).length := by
  rw [encodeEndOfTheLine_def]; simp only [List.length_append, length_encodeUnaryNat]; omega
end Computability
end

public section
namespace Computability
open Turing

private def decodeWireNat (n k t : ℕ) (ht : t < 2 + n + k) : BooleanCircuit.Wire (Fin n) k :=
  if h0 : t = 0 then .const false else if h1 : t = 1 then .const true
  else if h2 : t < 2 + n then .input ⟨t - 2, by omega⟩ else .gate ⟨t - (2 + n), by omega⟩
private lemma decodeWireNat_encodeWireNat {n k : ℕ} (w : BooleanCircuit.Wire (Fin n) k)
    (ht : encodeWireNat w < 2 + n + k) : decodeWireNat n k (encodeWireNat w) ht = w := by
  cases w with
  | const b => cases b <;> rfl
  | input i =>
    have := i.isLt; dsimp only [encodeWireNat, decodeWireNat]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg BooleanCircuit.Wire.input (Fin.ext (by dsimp only; omega))
  | gate j =>
    have := j.isLt; dsimp only [encodeWireNat, decodeWireNat]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg BooleanCircuit.Wire.gate (Fin.ext (by dsimp only; omega))
private lemma encodeWireNat_decodeWireNat (n k t : ℕ) (ht : t < 2 + n + k) :
    encodeWireNat (decodeWireNat n k t ht) = t := by
  unfold decodeWireNat; split_ifs with h0 h1 h2 <;> simp [*] <;> omega

private def gateRow {n k : ℕ} : BooleanCircuit.Gate (Fin n) k → List ℕ
  | .compl w => [0, encodeWireNat w, 0]
  | .inf w₁ w₂ => [1, encodeWireNat w₁, encodeWireNat w₂]
  | .sup w₁ w₂ => [2, encodeWireNat w₁, encodeWireNat w₂]
private lemma length_gateRow {n k : ℕ} (g : BooleanCircuit.Gate (Fin n) k) :
    (gateRow g).length = 3 := by cases g <;> rfl
private def validGateBool (n k op a b : ℕ) : Bool :=
  decide (op < 3) && decide (a < 2 + n + k) &&
    if decide (op = 0) then decide (b = 0) else decide (b < 2 + n + k)
private lemma validGateBool_gateRow {n k : ℕ} (g : BooleanCircuit.Gate (Fin n) k) :
    validGateBool n k ((gateRow g).getD 0 0) ((gateRow g).getD 1 0) ((gateRow g).getD 2 0) =
      true := by cases g <;> simp [gateRow, validGateBool, encodeWireNat_lt]

private def decodeGateTriple (n k op a b : ℕ) (h : validGateBool n k op a b = true) :
    BooleanCircuit.Gate (Fin n) k :=
  have ha : a < 2 + n + k := by
    simp only [validGateBool, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  if hop0 : op = 0 then .compl (decodeWireNat n k a ha) else
    have hb : b < 2 + n + k := by
      simp only [validGateBool, hop0, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    if op = 1 then .inf (decodeWireNat n k a ha) (decodeWireNat n k b hb)
    else .sup (decodeWireNat n k a ha) (decodeWireNat n k b hb)
private lemma decodeGateTriple_gateRow {n k : ℕ} (g : BooleanCircuit.Gate (Fin n) k)
    (h : validGateBool n k ((gateRow g).getD 0 0) ((gateRow g).getD 1 0)
      ((gateRow g).getD 2 0) = true) : decodeGateTriple n k ((gateRow g).getD 0 0)
      ((gateRow g).getD 1 0) ((gateRow g).getD 2 0) h = g := by
  cases g <;> simp [gateRow, decodeGateTriple, decodeWireNat_encodeWireNat]
private lemma gateRow_decodeGateTriple (n k op a b : ℕ) (h : validGateBool n k op a b = true) :
    gateRow (decodeGateTriple n k op a b h) = [op, a, b] := by
  have h' := h; simp only [validGateBool, Bool.and_eq_true, decide_eq_true_eq] at h'
  rcases h' with ⟨⟨hop3, _⟩, hb_cond⟩; unfold decodeGateTriple
  by_cases hop0 : op = 0
  · subst hop0; simp only [↓reduceDIte, gateRow, encodeWireNat_decodeWireNat]
    simp only [↓reduceIte, decide_eq_true_eq] at hb_cond; rw [hb_cond]
  · simp only [hop0, ↓reduceDIte]; by_cases hop1 : op = 1
    · subst hop1; simp [gateRow, encodeWireNat_decodeWireNat]
    · obtain rfl : op = 2 := by omega
      simp [gateRow, encodeWireNat_decodeWireNat]
private def circuitTokens {n m : ℕ} (C : MultiCircuit n m) : List ℕ :=
  ((List.finRange C.size).flatMap fun k ↦ gateRow (C.gates k)) ++
    ((List.finRange m).map fun i ↦ encodeWireNat (C.outputs i))
private lemma length_gateFlatMap {n m : ℕ} (C : MultiCircuit n m) :
    ((List.finRange C.size).flatMap fun k ↦ gateRow (C.gates k)).length = 3 * C.size := by
  have hlen : ((List.finRange C.size).map fun k ↦ (gateRow (C.gates k)).length) =
      List.replicate C.size 3 := List.ext_getElem (by simp) fun k hk _ ↦ by
    simp only [List.length_map, List.length_finRange] at hk; simp [length_gateRow]
  rw [List.length_flatMap, hlen, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
private lemma length_circuitTokens {n m : ℕ} (C : MultiCircuit n m) :
    (circuitTokens C).length = 3 * C.size + m := by
  rw [circuitTokens, List.length_append, length_gateFlatMap, List.length_map, List.length_finRange]
private lemma encodeMultiCircuitBody_eq_flatMap {n m : ℕ} (C : MultiCircuit n m) :
    encodeMultiCircuitBody C = (circuitTokens C).flatMap encodeUnaryNat := by
  rw [encodeMultiCircuitBody_def, circuitTokens, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_map]; congr 1; refine List.flatMap_congr fun k _ ↦ ?_
  cases C.gates k <;> simp [gateRow, List.append_assoc]
private def eolTokens (I : EndOfTheLineInstance) : List ℕ :=
  I.dimMinusOne :: I.succCircuit.size :: I.predCircuit.size ::
    (circuitTokens I.succCircuit ++ circuitTokens I.predCircuit)
private lemma encodeEndOfTheLine_eq_flatMap_tokens (I : EndOfTheLineInstance) :
    encodeEndOfTheLine I = (eolTokens I).flatMap encodeUnaryNat := by
  rw [encodeEndOfTheLine_def, encodeMultiCircuitBody_eq_flatMap, encodeMultiCircuitBody_eq_flatMap,
    eolTokens]; simp [List.append_assoc]
private lemma length_eolTokens (I : EndOfTheLineInstance) : (eolTokens I).length =
    3 + (3 * I.succCircuit.size + I.dim) + (3 * I.predCircuit.size + I.dim) := by
  simp only [eolTokens, List.length_cons, List.length_append, length_circuitTokens,
    EndOfTheLineInstance.dim_def]; omega
private lemma flatMap_three_getD {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 3)
    (L : List α) (j r : ℕ) (hj : j < L.length) (hr : r < 3) :
    (L.flatMap f).getD (3 * j + r) 0 = (f (L[j]'hj)).getD r 0 := by
  induction L generalizing j with
  | nil => cases hj
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]; cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 3 * (j' + 1) + r - (f a).length = 3 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j' (Nat.lt_of_succ_lt_succ hj)]; rfl
private lemma circuitTokens_getD_gate {n m : ℕ} (C : MultiCircuit n m) (k : Fin C.size)
    {r : ℕ} (hr : r < 3) :
    (circuitTokens C).getD (3 * k.val + r) 0 = (gateRow (C.gates k)).getD r 0 := by
  have hlt : 3 * k.val + r <
      ((List.finRange C.size).flatMap fun j ↦ gateRow (C.gates j)).length := by
    rw [length_gateFlatMap]; have := k.isLt; omega
  rw [circuitTokens, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    ← List.getD_eq_getElem?_getD]
  have hfg := flatMap_three_getD (fun j : Fin C.size ↦ gateRow (C.gates j))
    (fun j ↦ length_gateRow (C.gates j)) (List.finRange C.size) k.val r
    (by simp only [List.length_finRange]; exact k.isLt) hr
  rw [List.getElem_finRange] at hfg; exact hfg
private lemma circuitTokens_getD_output {n m : ℕ} (C : MultiCircuit n m) (i : Fin m) :
    (circuitTokens C).getD (3 * C.size + i.val) 0 = encodeWireNat (C.outputs i) := by
  have hG := length_gateFlatMap C
  rw [circuitTokens, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hG]; omega),
    show 3 * C.size + i.val - ((List.finRange C.size).flatMap fun j ↦ gateRow (C.gates j)).length =
      i.val by rw [hG]; omega, List.getElem?_map,
    List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact i.isLt)]
  simp only [Option.map_some, List.getElem_finRange, Option.getD_some]; rfl

private lemma getD_append_offset {pre mid post : List ℕ} (idx : ℕ) (hidx : idx < mid.length) :
    (pre ++ (mid ++ post)).getD (pre.length + idx) 0 = mid.getD idx 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hidx, ← List.getD_eq_getElem?_getD]
private lemma nthUnaryToken_encodeEndOfTheLine (I : EndOfTheLineInstance) (idx : ℕ) :
    nthUnaryToken (encodeEndOfTheLine I) idx = (eolTokens I).getD idx 0 := by
  rw [encodeEndOfTheLine_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]
private lemma nthUnaryToken_succ_circuit (I : EndOfTheLineInstance) (idx : ℕ)
    (hidx : idx < 3 * I.succCircuit.size + I.dim) :
    nthUnaryToken (encodeEndOfTheLine I) (3 + idx) = (circuitTokens I.succCircuit).getD idx 0 := by
  rw [nthUnaryToken_encodeEndOfTheLine]
  exact getD_append_offset (pre := [I.dimMinusOne, I.succCircuit.size, I.predCircuit.size])
    (mid := circuitTokens I.succCircuit) (post := circuitTokens I.predCircuit)
    idx (by rw [length_circuitTokens]; exact hidx)
private lemma nthUnaryToken_pred_circuit (I : EndOfTheLineInstance) (idx : ℕ)
    (hidx : idx < 3 * I.predCircuit.size + I.dim) :
    nthUnaryToken (encodeEndOfTheLine I) (3 + (3 * I.succCircuit.size + I.dim) + idx) =
      (circuitTokens I.predCircuit).getD idx 0 := by
  rw [nthUnaryToken_encodeEndOfTheLine]
  let pre := [I.dimMinusOne, I.succCircuit.size, I.predCircuit.size] ++ circuitTokens I.succCircuit
  have hpre : pre.length = 3 + (3 * I.succCircuit.size + I.dim) := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil, length_circuitTokens]
  have heq : eolTokens I = pre ++ (circuitTokens I.predCircuit ++ []) := by simp [eolTokens, pre]
  rw [heq, ← hpre]
  exact getD_append_offset (pre := pre) (mid := circuitTokens I.predCircuit) (post := [])
    idx (by rw [length_circuitTokens]; exact hidx)

private def numFalseBits (L : List Bool) : ℕ :=
  (L.filterMap fun b ↦ if b then none else some ()).length
private lemma list_unit_eq_unaryUnit (u : List Unit) : u = unaryUnit u.length := by
  induction u with
  | nil => simp [unaryUnit_zero]
  | cons x xs ih => cases x; rw [List.length_cons, unaryUnit_succ]; exact congrArg (List.cons ()) ih
private lemma numFalseBits_flatMap_encodeUnaryNat (ts : List ℕ) :
    numFalseBits (ts.flatMap encodeUnaryNat) = ts.length := by
  unfold numFalseBits; induction ts with
  | nil => rfl
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep]
    simp [ih]

private def endsWithFalse (L : List Bool) : Bool :=
  decide (0 < L.length) && !(L.reverse.headD false)
private lemma rev_headD_flatMap_encodeUnaryNat :
    ∀ {ts : List ℕ}, ts ≠ [] → ((ts.flatMap encodeUnaryNat).reverse).headD false = false
  | [], h => (h rfl).elim
  | [k], _ => by simp [encodeUnaryNat_def]
  | k :: k' :: ts, _ => by
    have ih := rev_headD_flatMap_encodeUnaryNat (ts := k' :: ts) (by simp)
    have hne : ((k' :: ts).flatMap encodeUnaryNat).reverse ≠ [] := fun he ↦ by
      have := congrArg List.length he; simp [length_encodeUnaryNat] at this
    rw [List.flatMap_cons, List.reverse_append]
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne; rw [hc] at ih ⊢; exact ih
private lemma endsWithFalse_flatMap_encodeUnaryNat {ts : List ℕ} (hne : ts ≠ []) :
    endsWithFalse (ts.flatMap encodeUnaryNat) = true := by
  have hrev := rev_headD_flatMap_encodeUnaryNat hne
  obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hlen : 0 < ((k :: ks).flatMap encodeUnaryNat).length := by
    simp only [List.flatMap_cons, List.length_append, length_encodeUnaryNat]; omega
  unfold endsWithFalse; rw [hrev, decide_eq_true hlen]; rfl
private lemma split_first_unary_of_rev_headD_false :
    ∀ (L : List Bool), L ≠ [] → L.reverse.headD false = false →
      ∃ k rest, L = encodeUnaryNat k ++ rest ∧ (rest = [] ∨ rest.reverse.headD false = false)
  | [], hne, _ => (hne rfl).elim
  | false :: rest, _, hrev => by
    refine ⟨0, rest, by simp [encodeUnaryNat_def], ?_⟩; by_cases hr : rest = []; · exact Or.inl hr
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hr)
    rw [List.reverse_cons] at hrev; rw [hc] at hrev ⊢; exact Or.inr hrev
  | true :: rest, _, hrev => by
    have hr : rest ≠ [] := fun hnil ↦ by subst hnil; simp at hrev
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hr)
    have hrev_rest : rest.reverse.headD false = false := by
      rw [List.reverse_cons, hc] at hrev; rw [hc]; exact hrev
    rcases split_first_unary_of_rev_headD_false rest hr hrev_rest with ⟨k, rest', heq, hrest'⟩
    refine ⟨k + 1, rest', ?_, hrest'⟩
    rw [heq, encodeUnaryNat_def, encodeUnaryNat_def, List.replicate_succ]; simp [List.append_assoc]
private lemma exists_flatMap_encodeUnaryNat_of_rev (L : List Bool)
    (h : L = [] ∨ L.reverse.headD false = false) :
    ∃ ts : List ℕ, L = ts.flatMap encodeUnaryNat := by
  induction hn : L.length using Nat.strongRecOn generalizing L with
  | ind m ih =>
    subst hn; by_cases hnil : L = []; · exact ⟨[], hnil⟩
    rcases split_first_unary_of_rev_headD_false L hnil (h.resolve_left hnil) with
      ⟨k, rest, rfl, hrest⟩
    have hlt : rest.length < (encodeUnaryNat k ++ rest).length := by
      simp only [List.length_append, length_encodeUnaryNat]; omega
    rcases ih rest.length hlt rest hrest rfl with ⟨ts, rfl⟩; exact ⟨k :: ts, rfl⟩
private lemma eq_flatMap_nthUnaryToken_of_endsWithFalse {L : List Bool}
    (h : endsWithFalse L = true) :
    L = ((List.range (numFalseBits L)).map (nthUnaryToken L)).flatMap encodeUnaryNat := by
  simp only [endsWithFalse, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases exists_flatMap_encodeUnaryNat_of_rev L (Or.inr h.2) with ⟨ts, rfl⟩
  congr 1; rw [numFalseBits_flatMap_encodeUnaryNat]
  refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  simp [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr]

private def validCircuitAt (L : List Bool) (n s base : ℕ) : Bool :=
  ((List.range s).all fun k ↦
    validGateBool n k (nthUnaryToken L (base + (3 * k + 0)))
      (nthUnaryToken L (base + (3 * k + 1))) (nthUnaryToken L (base + (3 * k + 2)))) &&
  ((List.range n).all fun i ↦ decide (nthUnaryToken L (base + (3 * s + i)) < 2 + n + s))
private def parseCircuitAt (L : List Bool) (n s base : ℕ)
    (h : validCircuitAt L n s base = true) : MultiCircuit n n where
  size := s
  gates k := decodeGateTriple n k.val (nthUnaryToken L (base + (3 * k.val + 0)))
    (nthUnaryToken L (base + (3 * k.val + 1))) (nthUnaryToken L (base + (3 * k.val + 2)))
    ((List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).1) k.val (List.mem_range.mpr k.isLt))
  outputs i := decodeWireNat n s (nthUnaryToken L (base + (3 * s + i.val)))
    (of_decide_eq_true
      ((List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2) i.val (List.mem_range.mpr i.isLt)))
private lemma validCircuitAt_of_tokens {L : List Bool} {n base : ℕ} (C : MultiCircuit n n)
    (htok : ∀ idx < 3 * C.size + n, nthUnaryToken L (base + idx) = (circuitTokens C).getD idx 0) :
    validCircuitAt L n C.size base = true := by
  simp only [validCircuitAt, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk ↦ ?_, fun i hi ↦ ?_⟩
  · rw [htok (3 * k + 0) (by omega), htok (3 * k + 1) (by omega), htok (3 * k + 2) (by omega),
      circuitTokens_getD_gate C ⟨k, hk⟩ (by omega), circuitTokens_getD_gate C ⟨k, hk⟩ (by omega),
      circuitTokens_getD_gate C ⟨k, hk⟩ (by omega)]
    exact validGateBool_gateRow (C.gates ⟨k, hk⟩)
  · rw [htok (3 * C.size + i) (by omega), circuitTokens_getD_output C ⟨i, hi⟩]
    exact decide_eq_true (encodeWireNat_lt (C.outputs ⟨i, hi⟩))
private lemma parseCircuitAt_of_tokens {L : List Bool} {n base : ℕ} (C : MultiCircuit n n)
    (htok : ∀ idx < 3 * C.size + n, nthUnaryToken L (base + idx) = (circuitTokens C).getD idx 0)
    (h : validCircuitAt L n C.size base = true) : parseCircuitAt L n C.size base h = C := by
  have hg_eq : (parseCircuitAt L n C.size base h).gates = C.gates := funext fun k ↦ by
    have hk : k.val < C.size := k.isLt; dsimp only [parseCircuitAt]
    have h0 := (htok (3 * k.val + 0) (by omega)).trans (circuitTokens_getD_gate C k (by omega))
    have h1 := (htok (3 * k.val + 1) (by omega)).trans (circuitTokens_getD_gate C k (by omega))
    have h2 := (htok (3 * k.val + 2) (by omega)).trans (circuitTokens_getD_gate C k (by omega))
    have hg : ∀ (op a b : ℕ) (hv : validGateBool n k.val op a b = true),
        op = (gateRow (C.gates k)).getD 0 0 → a = (gateRow (C.gates k)).getD 1 0 →
        b = (gateRow (C.gates k)).getD 2 0 → decodeGateTriple n k.val op a b hv = C.gates k := by
      rintro _ _ _ hv rfl rfl rfl; exact decodeGateTriple_gateRow (C.gates k) hv
    exact hg _ _ _ _ h0 h1 h2
  have ho_eq : (parseCircuitAt L n C.size base h).outputs = C.outputs := funext fun i ↦ by
    dsimp only [parseCircuitAt]
    have ho := (htok (3 * C.size + i.val) (by have := i.isLt; omega)).trans
      (circuitTokens_getD_output C i)
    have hw : ∀ (t : ℕ) (ht : t < 2 + n + C.size),
        t = encodeWireNat (C.outputs i) → decodeWireNat n C.size t ht = C.outputs i := by
      rintro _ ht rfl; exact decodeWireNat_encodeWireNat (C.outputs i) ht
    exact hw _ _ ho
  exact MultiCircuit.ext rfl (heq_of_eq hg_eq) (heq_of_eq ho_eq)
private lemma circuitTokens_parseCircuitAt (L : List Bool) (n s base : ℕ)
    (h : validCircuitAt L n s base = true) : circuitTokens (parseCircuitAt L n s base h) =
      (List.range (3 * s + n)).map (fun idx ↦ nthUnaryToken L (base + idx)) := by
  have hlen : (circuitTokens (parseCircuitAt L n s base h)).length = 3 * s + n :=
    length_circuitTokens (parseCircuitAt L n s base h)
  refine List.ext_getElem (by simp [hlen]) fun idx h1 _ ↦ ?_
  rw [← List.getD_eq_getElem _ 0 h1]; rw [hlen] at h1
  simp only [List.getElem_map, List.getElem_range]
  by_cases hlt : idx < 3 * s
  · let k : Fin s := ⟨idx / 3, by omega⟩; let r : ℕ := idx % 3
    have hidx : idx = 3 * k.val + r := by dsimp [k, r]; omega
    rw [hidx, circuitTokens_getD_gate (parseCircuitAt L n s base h) k (r := r) (by omega)]
    dsimp only [parseCircuitAt]; rw [gateRow_decodeGateTriple]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;> (rw [hr]; rfl)
  · let i : Fin n := ⟨idx - 3 * s, by omega⟩
    have hidx : idx = 3 * s + i.val := by dsimp [i]; omega
    have hco := circuitTokens_getD_output (parseCircuitAt L n s base h) i
    change (circuitTokens (parseCircuitAt L n s base h)).getD (3 * s + i.val) 0 = _ at hco
    rw [hidx, hco]; dsimp only [parseCircuitAt]; rw [encodeWireNat_decodeWireNat]
private def isValidEndOfTheLineEncoding (L : List Bool) : Bool :=
  let n := nthUnaryToken L 0 + 1; let s₁ := nthUnaryToken L 1; let s₂ := nthUnaryToken L 2
  endsWithFalse L && decide (numFalseBits L = 3 + (3 * s₁ + n) + (3 * s₂ + n)) &&
    validCircuitAt L n s₁ 3 && validCircuitAt L n s₂ (3 + (3 * s₁ + n))
private def defaultEndOfTheLine : EndOfTheLineInstance :=
  ⟨0, ⟨0, fun k ↦ Fin.elim0 k, fun _ ↦ .const false⟩,
    ⟨0, fun k ↦ Fin.elim0 k, fun _ ↦ .const false⟩⟩
/-- Canonical polynomial-time retraction from `List Bool` onto `EndOfTheLineInstance`. -/
def parseEndOfTheLine (L : List Bool) : EndOfTheLineInstance :=
  if h : isValidEndOfTheLineEncoding L = true then
    let d := nthUnaryToken L 0; let n := d + 1
    let s₁ := nthUnaryToken L 1; let s₂ := nthUnaryToken L 2
    ⟨d, parseCircuitAt L n s₁ 3 (((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2),
      parseCircuitAt L n s₂ (3 + (3 * s₁ + n)) (((Bool.and_eq_true _ _).mp h).2)⟩
  else defaultEndOfTheLine

private lemma eol_hdr0 (I : EndOfTheLineInstance) :
    nthUnaryToken (encodeEndOfTheLine I) 0 = I.dimMinusOne := by
  rw [nthUnaryToken_encodeEndOfTheLine]; rfl
private lemma eol_hdr1 (I : EndOfTheLineInstance) :
    nthUnaryToken (encodeEndOfTheLine I) 1 = I.succCircuit.size := by
  rw [nthUnaryToken_encodeEndOfTheLine]; rfl
private lemma eol_hdr2 (I : EndOfTheLineInstance) :
    nthUnaryToken (encodeEndOfTheLine I) 2 = I.predCircuit.size := by
  rw [nthUnaryToken_encodeEndOfTheLine]; rfl

private lemma isValidEndOfTheLineEncoding_encodeEndOfTheLine (I : EndOfTheLineInstance) :
    isValidEndOfTheLineEncoding (encodeEndOfTheLine I) = true := by
  have hends : endsWithFalse (encodeEndOfTheLine I) = true := by
    rw [encodeEndOfTheLine_eq_flatMap_tokens]
    exact endsWithFalse_flatMap_encodeUnaryNat (by simp [eolTokens])
  have hnf : numFalseBits (encodeEndOfTheLine I) =
      3 + (3 * I.succCircuit.size + I.dim) + (3 * I.predCircuit.size + I.dim) := by
    rw [encodeEndOfTheLine_eq_flatMap_tokens, numFalseBits_flatMap_encodeUnaryNat, length_eolTokens]
  have hv₁ := validCircuitAt_of_tokens I.succCircuit (nthUnaryToken_succ_circuit I)
  have hv₂ := validCircuitAt_of_tokens I.predCircuit (nthUnaryToken_pred_circuit I)
  unfold isValidEndOfTheLineEncoding; dsimp only
  rw [eol_hdr0, eol_hdr1, eol_hdr2]; simp [hends, hnf, hv₁, hv₂]

/-- Left-inverse round-trip: `parseEndOfTheLine` recovers `I` from `encodeEndOfTheLine I`. -/
@[simp, grind =] theorem parseEndOfTheLine_encodeEndOfTheLine (I : EndOfTheLineInstance) :
    parseEndOfTheLine (encodeEndOfTheLine I) = I := by
  have hv := isValidEndOfTheLineEncoding_encodeEndOfTheLine I
  unfold parseEndOfTheLine; rw [dite_eq_left hv]; dsimp only
  refine EndOfTheLineInstance.ext (eol_hdr0 I) ?_ ?_
  · dsimp only
    have hcast : ∀ (d' s₁' : ℕ) (h1 : validCircuitAt (encodeEndOfTheLine I) (d' + 1) s₁' 3 = true),
        d' = I.dimMinusOne → s₁' = I.succCircuit.size →
        HEq (parseCircuitAt (encodeEndOfTheLine I) (d' + 1) s₁' 3 h1) I.succCircuit := by
      rintro _ _ h1 rfl rfl
      exact heq_of_eq (parseCircuitAt_of_tokens I.succCircuit (nthUnaryToken_succ_circuit I) h1)
    exact hcast _ _ _ (eol_hdr0 I) (eol_hdr1 I)
  · dsimp only
    have hcast : ∀ (d' s₁' s₂' : ℕ)
        (h2 : validCircuitAt (encodeEndOfTheLine I) (d' + 1) s₂' (3 + (3 * s₁' + (d' + 1))) = true),
        d' = I.dimMinusOne → s₁' = I.succCircuit.size → s₂' = I.predCircuit.size →
        HEq (parseCircuitAt (encodeEndOfTheLine I) (d' + 1) s₂' (3 + (3 * s₁' + (d' + 1))) h2)
          I.predCircuit := by
      rintro _ _ _ h2 rfl rfl rfl
      exact heq_of_eq (parseCircuitAt_of_tokens I.predCircuit (nthUnaryToken_pred_circuit I) h2)
    exact hcast _ _ _ _ (eol_hdr0 I) (eol_hdr1 I) (eol_hdr2 I)

/-- The canonical unary bit-string encoding `encodeEndOfTheLine` is injective. -/
theorem encodeEndOfTheLine_injective : Function.Injective encodeEndOfTheLine :=
  Function.LeftInverse.injective parseEndOfTheLine_encodeEndOfTheLine

private lemma encodeEndOfTheLine_parseEndOfTheLine (L : List Bool) :
    encodeEndOfTheLine (parseEndOfTheLine L) =
      if isValidEndOfTheLineEncoding L then L else encodeEndOfTheLine defaultEndOfTheLine := by
  by_cases hv : isValidEndOfTheLineEncoding L = true
  · rw [ite_eq_left hv]; have hv' := hv; unfold isValidEndOfTheLineEncoding at hv'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'; rcases hv' with ⟨⟨⟨hends, hnf⟩, _⟩, _⟩
    have hL := eq_flatMap_nthUnaryToken_of_endsWithFalse hends
    rw [encodeEndOfTheLine_eq_flatMap_tokens]; unfold parseEndOfTheLine; rw [dite_eq_left hv]
    dsimp only [eolTokens]; rw [circuitTokens_parseCircuitAt, circuitTokens_parseCircuitAt]
    conv_rhs => rw [hL]
    congr 1; rw [hnf]; refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]; rcases idx with _ | _ | _ | idx <;> try rfl
    simp only [List.getElem_cons_succ]; let n := nthUnaryToken L 0 + 1; let s₁ := nthUnaryToken L 1
    by_cases hlt1 : idx < 3 * s₁ + n
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hlt1)]
      simp only [List.getElem_map, List.getElem_range]; congr 1; omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 1; omega
  · have hvf : isValidEndOfTheLineEncoding L = false := Bool.eq_false_iff.mpr hv
    unfold parseEndOfTheLine; rw [dite_eq_right hv, hvf]; rfl

/-! #### Polynomial-Time Combinators for Retraction and Circuit Evaluation -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma ptok {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryToken
private lemma plistEq [Finite αΓ] {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) := by
  have hfl := hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hgl := hg.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hall := hfl.forall_lt
    ((pgetD (pfst.comp hf) psnd).beq_bool (pgetD (pfst.comp hg) psnd))
  refine ((peq hfl hgl).and hall).of_eq fun x ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Function.comp_apply, id_eq]
  refine ⟨fun ⟨hlen, hget⟩ ↦ List.ext_getElem hlen fun i hi1 hi2 ↦ ?_,
    fun heq ↦ ⟨by rw [heq], fun i _ ↦ by rw [heq]⟩⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2] using hget i hi1
end LocalCombinators

private lemma computableInPolyTime_numFalseBits :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit numFalseBits :=
  (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).of_encode_eq
    fun _ ↦ (list_unit_eq_unaryUnit _).symm
private lemma computableInPolyTime_endsWithFalse :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool endsWithFalse :=
  (plt (pconst 0) (computableInPolyTime_length (id : List Bool → List Bool))).and
    (computableInPolyTime_list_reverse.comp computableInPolyTime_list_headD).not

private lemma computableInPolyTime_validCircuitAt {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fL : α → List Bool} {fn fs fbase : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hn : ComputableInPolyTime ea unaryUnit fn) (hs : ComputableInPolyTime ea unaryUnit fs)
    (hbase : ComputableInPolyTime ea unaryUnit fbase) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ validCircuitAt (fL x) (fn x) (fs x) (fbase x)) := by
  let encK := encodeProdList ea unaryUnit
  have hLK : ComputableInPolyTime encK (id : List Bool → List Bool) (fun q : α × ℕ ↦ fL q.1) :=
    pfst.comp hL
  have hnK : ComputableInPolyTime encK unaryUnit (fun q : α × ℕ ↦ fn q.1) := pfst.comp hn
  have hsK : ComputableInPolyTime encK unaryUnit (fun q : α × ℕ ↦ fs q.1) := pfst.comp hs
  have hbK : ComputableInPolyTime encK unaryUnit (fun q : α × ℕ ↦ fbase q.1) := pfst.comp hbase
  have h3k := pmul (pconst (ea := encK) 3) psnd
  have hop := ptok hLK (padd hbK (padd h3k (pconst 0)))
  have ha := ptok hLK (padd hbK (padd h3k (pconst 1)))
  have hb := ptok hLK (padd hbK (padd h3k (pconst 2)))
  have hlim := padd (padd (pconst (ea := encK) 2) hnK) psnd
  have hgOK := ((plt hop (pconst 3)).and (plt ha hlim)).and
    (ComputableInPolyTime.ite (peq hop (pconst 0)) (peq hb (pconst 0)) (plt hb hlim))
  have hoTok := ptok hLK (padd hbK (padd (pmul (pconst 3) hsK) psnd))
  exact (hs.forall_lt hgOK).and (hn.forall_lt (plt hoTok (padd (padd (pconst 2) hnK) hsK)))
private lemma computableInPolyTime_isValidEndOfTheLineEncoding :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isValidEndOfTheLineEncoding := by
  let eid := (id : List Bool → List Bool); have hL := computableInPolyTime_id eid
  have hn := padd (ptok hL (pconst 0)) (pconst 1)
  have hs₁ := ptok hL (pconst 1); have hs₂ := ptok hL (pconst 2)
  have hpBase := padd (pconst 3) (padd (pmul (pconst 3) hs₁) hn)
  have htot := padd hpBase (padd (pmul (pconst 3) hs₂) hn)
  exact ((computableInPolyTime_endsWithFalse.and (peq computableInPolyTime_numFalseBits htot)).and
    (computableInPolyTime_validCircuitAt hL hn hs₁ (pconst 3))).and
    (computableInPolyTime_validCircuitAt hL hn hs₂ hpBase)

/-- `parseEndOfTheLine` is computable in polynomial time under `(id, encodeEndOfTheLine)`. -/
theorem computableInPolyTime_parseEndOfTheLine :
    ComputableInPolyTime (id : List Bool → List Bool) encodeEndOfTheLine parseEndOfTheLine :=
  let eid := (id : List Bool → List Bool)
  (ComputableInPolyTime.ite computableInPolyTime_isValidEndOfTheLineEncoding
    (computableInPolyTime_id eid)
    (pconst (eb := eid) (encodeEndOfTheLine defaultEndOfTheLine))).of_encode_eq
    encodeEndOfTheLine_parseEndOfTheLine
/-- Viewing `encodeEndOfTheLine I` directly as a bit-string is computable in polynomial time. -/
theorem computableInPolyTime_encodeEndOfTheLine_id :
    ComputableInPolyTime encodeEndOfTheLine (id : List Bool → List Bool) encodeEndOfTheLine :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_eol_dim :
    ComputableInPolyTime encodeEndOfTheLine unaryUnit EndOfTheLineInstance.dim :=
  (padd (ptok computableInPolyTime_encodeEndOfTheLine_id (pconst 0)) (pconst 1)).of_eq fun I ↦ by
    rw [nthUnaryToken_encodeEndOfTheLine]; rfl
private lemma computableInPolyTime_eol_succSize :
    ComputableInPolyTime encodeEndOfTheLine unaryUnit (fun I ↦ I.succCircuit.size) :=
  (ptok computableInPolyTime_encodeEndOfTheLine_id (pconst 1)).of_eq fun I ↦ by
    rw [nthUnaryToken_encodeEndOfTheLine]; rfl
private lemma computableInPolyTime_eol_predSize :
    ComputableInPolyTime encodeEndOfTheLine unaryUnit (fun I ↦ I.predCircuit.size) :=
  (ptok computableInPolyTime_encodeEndOfTheLine_id (pconst 2)).of_eq fun I ↦ by
    rw [nthUnaryToken_encodeEndOfTheLine]; rfl

private def evalGateCode (buf : List Bool) (op a b : ℕ) : Bool :=
  let va := buf.getD a false; let vb := buf.getD b false
  if decide (op = 0) then !va else if decide (op = 1) then va && vb else va || vb
private lemma wire_buf_getD {n k : ℕ} (v : Fin n → Bool) (prev : Fin k → Bool)
    (w : BooleanCircuit.Wire (Fin n) k) :
    ([false, true] ++ (List.finRange n).map v ++ (List.finRange k).map prev).getD
      (encodeWireNat w) false = w.evalVal v prev := by
  let pre := [false, true] ++ (List.finRange n).map v
  have hpre_len : pre.length = 2 + n := by simp [pre]; omega
  cases w with
  | const b => cases b <;> rfl
  | input i =>
    have := i.isLt; rw [encodeWireNat_input, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hpre_len]; omega),
      List.getElem?_append_right (by simp), List.getElem?_map,
      List.getElem?_eq_getElem (by simp [i.isLt])]; simp
  | gate j =>
    have := j.isLt; rw [encodeWireNat_gate, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hpre_len]; omega),
      show 2 + n + j.val - pre.length = j.val by rw [hpre_len]; omega,
      List.getElem?_map, List.getElem?_eq_getElem (by simp [j.isLt])]; simp
private lemma evalGateCode_gateRow {n k : ℕ} (v : Fin n → Bool) (prev : Fin k → Bool)
    (g : BooleanCircuit.Gate (Fin n) k) :
    evalGateCode ([false, true] ++ (List.finRange n).map v ++ (List.finRange k).map prev)
      ((gateRow g).getD 0 0) ((gateRow g).getD 1 0) ((gateRow g).getD 2 0) =
      g.evalVal v prev := by
  cases g with
  | compl w =>
    simp only [gateRow, List.getD_cons_zero, List.getD_cons_succ, evalGateCode, decide_true,
      ↓reduceIte, wire_buf_getD, BooleanCircuit.Gate.evalVal_compl]
    cases w.evalVal v prev <;> rfl
  | inf w₁ w₂ =>
    simp only [gateRow, List.getD_cons_zero, List.getD_cons_succ, evalGateCode,
      show decide ((1 : ℕ) = 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, decide_true,
      wire_buf_getD, BooleanCircuit.Gate.evalVal_inf]
    cases w₁.evalVal v prev <;> cases w₂.evalVal v prev <;> rfl
  | sup w₁ w₂ =>
    simp only [gateRow, List.getD_cons_zero, List.getD_cons_succ, evalGateCode,
      show decide ((2 : ℕ) = 0) = false from rfl, show decide ((2 : ℕ) = 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, wire_buf_getD, BooleanCircuit.Gate.evalVal_sup]
    cases w₁.evalVal v prev <;> cases w₂.evalVal v prev <;> rfl

private lemma computableInPolyTime_evalEncodedCircuit
    (sizeFn baseFn : EndOfTheLineInstance → ℕ)
    (circFn : (I : EndOfTheLineInstance) → MultiCircuit I.dim I.dim)
    (hsize : ComputableInPolyTime encodeEndOfTheLine unaryUnit sizeFn)
    (hbase : ComputableInPolyTime encodeEndOfTheLine unaryUnit baseFn)
    (hsize_eq : ∀ I, sizeFn I = (circFn I).size)
    (hsize_le : ∀ I, sizeFn I ≤ (encodeEndOfTheLine I).length)
    (htok : ∀ (I : EndOfTheLineInstance) (idx : ℕ), idx < 3 * (circFn I).size + I.dim →
      nthUnaryToken (encodeEndOfTheLine I) (baseFn I + idx) =
        (circuitTokens (circFn I)).getD idx 0) :
    ComputableInPolyTime (encodeProdList encodeEndOfTheLine (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ (List.finRange p.1.dim).map ((circFn p.1).eval fun i ↦ p.2.getD i.val false)) := by
  let encP := encodeProdList encodeEndOfTheLine (id : List Bool → List Bool)
  let init : EndOfTheLineInstance × List Bool → List Bool := fun p ↦
    [false, true] ++ (List.range p.1.dim).map (fun i ↦ p.2.getD i false)
  let step : ((EndOfTheLineInstance × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let L := encodeEndOfTheLine q.1.1.1; let b0 := baseFn q.1.1.1; let k := q.1.2
    q.2 ++ [evalGateCode q.2 (nthUnaryToken L (b0 + (3 * k + 0)))
      (nthUnaryToken L (b0 + (3 * k + 1))) (nthUnaryToken L (b0 + (3 * k + 2)))]
  have hinitP : ComputableInPolyTime encP (id : List Bool → List Bool) init :=
    papp (pconst [false, true]) ((pfst.comp computableInPolyTime_eol_dim).build_bool_list
      (pgetD (pfst.comp psnd) psnd))
  let encQ := encodeProdList (encodeProdList encP unaryUnit) (id : List Bool → List Bool)
  have hIQ : ComputableInPolyTime encQ encodeEndOfTheLine (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hkQ : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hLQ := hIQ.comp computableInPolyTime_encodeEndOfTheLine_id; have hbQ := hIQ.comp hbase
  have h3k := pmul (pconst (ea := encQ) 3) hkQ
  have hopQ := ptok hLQ (padd hbQ (padd h3k (pconst 0)))
  have hvaQ := pgetD psnd (ptok hLQ (padd hbQ (padd h3k (pconst 1))))
  have hvbQ := pgetD psnd (ptok hLQ (padd hbQ (padd h3k (pconst 2))))
  have hvalQ := ComputableInPolyTime.ite (peq hopQ (pconst 0)) hvaQ.not
    (ComputableInPolyTime.ite (peq hopQ (pconst 1)) (hvaQ.and hvbQ) (hvaQ.or hvbQ))
  have hstepP : ComputableInPolyTime encQ (id : List Bool → List Bool) step :=
    papp psnd (hvalQ.comp computableInPolyTime_list_encodeBool_to_list)
  have hlen_inv : ∀ p j, (iterUnary step init p j).length = 2 + p.1.dim + j := fun p j ↦ by
    induction j with
    | zero =>
      simp only [iterUnary_zero, init, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]; omega
    | succ j ih => rw [iterUnary_succ]; simp only [step, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  have hbufP := (pfst.comp hsize).iterate_unary hinitP hstepP
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) fun ⟨I, u⟩ j hj ↦ by
      rw [hlen_inv (I, u) j]; simp only [length_encodeProdList, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := dim_le_length_encodeEndOfTheLine I; have := hsize_le I
      dsimp only [Function.comp_apply] at hj; omega
  have hval_inv : ∀ (I : EndOfTheLineInstance) (u : List Bool) (j : ℕ) (hj : j ≤ (circFn I).size),
      let v : Fin I.dim → Bool := fun i ↦ u.getD i.val false
      iterUnary step init (I, u) j =
        [false, true] ++ (List.finRange I.dim).map v ++ ((List.finRange j).map fun t ↦
          (circFn I).gateVal v ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) := by
    intro I u j; induction j with
    | zero =>
      intro _; dsimp only; simp only [iterUnary_zero, init, List.finRange_zero, List.map_nil,
        List.append_nil]; congr 1; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
    | succ j ih =>
      intro hj1; dsimp only at ih ⊢; rw [iterUnary_succ, ih (Nat.le_of_succ_le hj1)]
      dsimp only [step]
      have h0 := (htok I (3 * j + 0) (by omega)).trans
        (circuitTokens_getD_gate (circFn I) ⟨j, hj1⟩ (by omega))
      have h1 := (htok I (3 * j + 1) (by omega)).trans
        (circuitTokens_getD_gate (circFn I) ⟨j, hj1⟩ (by omega))
      have h2 := (htok I (3 * j + 2) (by omega)).trans
        (circuitTokens_getD_gate (circFn I) ⟨j, hj1⟩ (by omega))
      rw [h0, h1, h2, evalGateCode_gateRow,
        ← MultiCircuit.gateVal_eq (circFn I) (fun i ↦ u.getD i.val false) ⟨j, hj1⟩,
        List.append_assoc]
      congr 1; refine List.ext_getElem (by simp) fun t _ ht2 ↦ ?_
      simp only [List.length_map, List.length_finRange] at ht2
      by_cases htj : t < j
      · rw [List.getElem_append_left (by simp [htj])]
        simp [List.getElem_map, List.getElem_finRange]
      · obtain rfl : t = j := by omega
        rw [List.getElem_append_right (by simp)]; simp
  let encOut := encodeProdList encP unaryUnit
  have hIO : ComputableInPolyTime encOut encodeEndOfTheLine (fun r ↦ r.1.1) := pfst.comp pfst
  have houtIdx := padd (hIO.comp hbase) (padd (pmul (pconst 3) (hIO.comp hsize)) psnd)
  have houtBit := pgetD (pfst.comp hbufP)
    (ptok (hIO.comp computableInPolyTime_encodeEndOfTheLine_id) houtIdx)
  refine ((pfst.comp computableInPolyTime_eol_dim).build_bool_list houtBit).of_eq fun ⟨I, u⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply,
    hsize_eq I]
  rw [hval_inv I u (circFn I).size le_rfl,
    htok I (3 * (circFn I).size + i) (Nat.add_lt_add_left hi1 _),
    circuitTokens_getD_output (circFn I) ⟨i, hi1⟩, wire_buf_getD, MultiCircuit.eval_apply]; rfl
private def evalSuccList (I : EndOfTheLineInstance) (u : List Bool) : List Bool :=
  (List.finRange I.dim).map (I.succCircuit.eval fun i ↦ u.getD i.val false)
private def evalPredList (I : EndOfTheLineInstance) (u : List Bool) : List Bool :=
  (List.finRange I.dim).map (I.predCircuit.eval fun i ↦ u.getD i.val false)
private lemma computableInPolyTime_evalSuccList :
    ComputableInPolyTime (encodeProdList encodeEndOfTheLine (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ evalSuccList p.1 p.2) :=
  computableInPolyTime_evalEncodedCircuit (fun I ↦ I.succCircuit.size) (fun _ ↦ 3)
    (fun I ↦ I.succCircuit) computableInPolyTime_eol_succSize (pconst 3) (fun _ ↦ rfl)
    succSize_le_length_encodeEndOfTheLine nthUnaryToken_succ_circuit
private lemma computableInPolyTime_evalPredList :
    ComputableInPolyTime (encodeProdList encodeEndOfTheLine (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ evalPredList p.1 p.2) :=
  computableInPolyTime_evalEncodedCircuit (fun I ↦ I.predCircuit.size)
    (fun I ↦ 3 + (3 * I.succCircuit.size + I.dim)) (fun I ↦ I.predCircuit)
    computableInPolyTime_eol_predSize
    (padd (pconst 3) (padd (pmul (pconst 3) computableInPolyTime_eol_succSize)
      computableInPolyTime_eol_dim))
    (fun _ ↦ rfl) predSize_le_length_encodeEndOfTheLine nthUnaryToken_pred_circuit
private lemma vec_eq_iff_finRange_map_eq {n : ℕ} (f g : Fin n → Bool) :
    f = g ↔ (List.finRange n).map f = (List.finRange n).map g :=
  ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, i.isLt] using
      congrArg (fun L ↦ L.getD i.val false) h⟩
private lemma getD_finRange_map {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    ((List.finRange n).map f).getD i.val false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp [i.isLt]
private lemma map_finRange_getD {n : ℕ} {u : List Bool} (hu : u.length = n) :
    (List.finRange n).map (fun i : Fin n ↦ u.getD i.val false) = u :=
  List.ext_getElem (by simp [hu]) fun i _ hi2 ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
private def hasOutNeighborList (I : EndOfTheLineInstance) (u : List Bool) : Bool :=
  let v := evalSuccList I u; !(decide (v = u)) && decide (evalPredList I v = u)
private def hasInNeighborList (I : EndOfTheLineInstance) (v : List Bool) : Bool :=
  let u := evalPredList I v; !(decide (u = v)) && decide (evalSuccList I u = v)
private lemma hasConsistentList_iff {n : ℕ} (C₁ C₂ : MultiCircuit n n) {u : List Bool}
    (hu : u.length = n) :
    let uVec : Fin n → Bool := fun i ↦ u.getD i.val false
    let v := (List.finRange n).map (C₁.eval uVec)
    ((!(decide (v = u)) &&
        decide ((List.finRange n).map (C₂.eval fun i ↦ v.getD i.val false) = u)) = true) ↔
      (C₁.eval uVec ≠ uVec ∧ C₂.eval (C₁.eval uVec) = uVec) := by
  dsimp only; let uVec : Fin n → Bool := fun i ↦ u.getD i.val false
  have hv : (fun i : Fin n ↦ ((List.finRange n).map (C₁.eval uVec)).getD i.val false) =
      C₁.eval uVec := funext fun i ↦ getD_finRange_map _ i
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rw [ne_eq, vec_eq_iff_finRange_map_eq (C₁.eval uVec) uVec,
    vec_eq_iff_finRange_map_eq (C₂.eval (C₁.eval uVec)) uVec, hv, map_finRange_getD hu]
private lemma hasOutNeighborList_eq_isSome {I : EndOfTheLineInstance} {u : List Bool}
    (hu : u.length = I.dim) :
    hasOutNeighborList I u = (outNeighbor? I (fun i ↦ u.getD i.val false)).isSome :=
  Bool.eq_iff_iff.mpr ((hasConsistentList_iff I.succCircuit I.predCircuit hu).trans
    (isSome_outNeighbor?_iff I _).symm)
private lemma hasInNeighborList_eq_isSome {I : EndOfTheLineInstance} {v : List Bool}
    (hv : v.length = I.dim) :
    hasInNeighborList I v = (inNeighbor? I (fun i ↦ v.getD i.val false)).isSome :=
  Bool.eq_iff_iff.mpr ((hasConsistentList_iff I.predCircuit I.succCircuit hv).trans
    (isSome_inNeighbor?_iff I _).symm)

private def checkEndOfTheLineSolution (p : EndOfTheLineInstance × List Bool) : Bool :=
  let z := List.replicate p.1.dim false
  decide (p.2.length = p.1.dim) &&
    if decide (p.2 = z) then !(hasOutNeighborList p.1 z && !(hasInNeighborList p.1 z))
    else !(hasOutNeighborList p.1 p.2 == hasInNeighborList p.1 p.2)
private lemma checkEndOfTheLineSolution_eq_true_iff (I : EndOfTheLineInstance) (w : List Bool) :
    checkEndOfTheLineSolution (I, w) = true ↔ IsEndOfTheLineSolution I w := by
  unfold checkEndOfTheLineSolution; dsimp only
  let z := List.replicate I.dim false; let v : Fin I.dim → Bool := fun i ↦ w.getD i.val false
  have hz_len : z.length = I.dim := List.length_replicate
  have hz_vec : (fun i : Fin I.dim ↦ z.getD i.val false) = zeroVertex := by
    ext i; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [i.isLt, zeroVertex]
  have hw_iff : w.length = I.dim → (w = z ↔ v = zeroVertex) := fun hwlen ↦ by
    rw [vec_eq_iff_finRange_map_eq, map_finRange_getD hwlen, ← hz_vec, map_finRange_getD hz_len]
  rw [Bool.and_eq_true, decide_eq_true_eq, isEndOfTheLineSolution_iff]
  refine ⟨fun ⟨hwlen, hbr⟩ ↦ ⟨hwlen, ?_⟩, fun ⟨hwlen, hdisj⟩ ↦ ⟨hwlen, ?_⟩⟩
  · by_cases hwz : w = z
    · rw [ite_eq_left (decide_eq_true hwz), hasOutNeighborList_eq_isSome hz_len,
        hasInNeighborList_eq_isSome hz_len, hz_vec] at hbr
      refine Or.inl ⟨(hw_iff hwlen).mp hwz, fun ⟨ho, hni⟩ ↦ ?_⟩
      have his : (inNeighbor? I zeroVertex).isSome = false := by
        rw [Option.isNone_iff_eq_none.mp hni]; rfl
      rw [ho, his] at hbr; cases hbr
    · have hwz' : decide (w = List.replicate I.dim false) = false := decide_eq_false hwz
      simp only [hwz', Bool.false_eq_true, ↓reduceIte, hasOutNeighborList_eq_isSome hwlen,
        hasInNeighborList_eq_isSome hwlen, Bool.not_eq_true', beq_eq_false_iff_ne] at hbr
      exact Or.inr ⟨fun hvz ↦ hwz ((hw_iff hwlen).mpr hvz), hbr⟩
  · rcases hdisj with ⟨hvz, hndeg⟩ | ⟨hvne, himb⟩
    · rw [ite_eq_left (decide_eq_true ((hw_iff hwlen).mpr hvz)),
        hasOutNeighborList_eq_isSome hz_len, hasInNeighborList_eq_isSome hz_len, hz_vec]
      cases ho : (outNeighbor? I zeroVertex).isSome; · rfl
      cases hi : (inNeighbor? I zeroVertex).isSome
      · exfalso; apply hndeg ⟨ho, ?_⟩
        cases hopt : inNeighbor? I zeroVertex; · rfl
        rw [hopt] at hi; cases hi
      · rfl
    · have hwz' : decide (w = List.replicate I.dim false) = false :=
        decide_eq_false fun h ↦ hvne ((hw_iff hwlen).mp h)
      simpa only [hwz', Bool.false_eq_true, ↓reduceIte, hasOutNeighborList_eq_isSome hwlen,
        hasInNeighborList_eq_isSome hwlen, Bool.not_eq_true', beq_eq_false_iff_ne] using himb

/-- Unconditional $\mathrm{TFNP}$ membership of $\textsc{End-Of-The-Line}$. -/
theorem endOfTheLineProblem_inTFNP :
    InTFNP encodeEndOfTheLine (id : List Bool → List Bool) endOfTheLineProblem := by
  let enc := encodeProdList encodeEndOfTheLine (id : List Bool → List Bool)
  have hOut : ComputableInPolyTime enc encodeBool (fun p ↦ hasOutNeighborList p.1 p.2) :=
    (plistEq computableInPolyTime_evalSuccList psnd).not.and
      (plistEq ((pfst.prodMk computableInPolyTime_evalSuccList).comp
        computableInPolyTime_evalPredList) psnd)
  have hIn : ComputableInPolyTime enc encodeBool (fun p ↦ hasInNeighborList p.1 p.2) :=
    (plistEq computableInPolyTime_evalPredList psnd).not.and
      (plistEq ((pfst.prodMk computableInPolyTime_evalPredList).comp
        computableInPolyTime_evalSuccList) psnd)
  have hz : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ List.replicate p.1.dim false) :=
    ((pfst.comp computableInPolyTime_eol_dim).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate
  have hIz := pfst.prodMk hz
  have hlenOK := peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
    (pfst.comp computableInPolyTime_eol_dim)
  have hV : ComputableInPolyTime enc encodeBool checkEndOfTheLineSolution :=
    hlenOK.and (ComputableInPolyTime.ite (plistEq psnd hz)
      ((hIz.comp hOut).and (hIz.comp hIn).not).not (hOut.beq_bool hIn).not)
  refine ⟨Polynomial.X, checkEndOfTheLineSolution, hV, checkEndOfTheLineSolution_eq_true_iff,
    fun I ↦ ?_⟩
  rcases exists_isEndOfTheLineSolution I with ⟨w, hw⟩
  exact ⟨w, by simp only [id_eq, Polynomial.eval_X, hw.1]; exact dim_le_length_encodeEndOfTheLine I,
    hw⟩
end Computability
end

@[expose] public section
namespace Computability

/-! ### Section 4: Complexity Class `PPAD`, Completeness, and `PPADEqFP` Collapse -/

/-- Polynomial Parity Argument on Directed graphs ($\mathrm{PPAD}_{e_\alpha, e_\beta}$): membership
in `InTFNP ea eb` together with a polynomial-time search reduction to `endOfTheLineProblem`. -/
def InPPAD {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : Prop :=
  InTFNP ea eb P ∧ PolyTimeSearchReducible ea eb encodeEndOfTheLine (id : List Bool → List Bool) P
    endOfTheLineProblem
lemma inPPAD_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : InPPAD ea eb P = (InTFNP ea eb P ∧
      PolyTimeSearchReducible ea eb encodeEndOfTheLine (id : List Bool → List Bool) P
        endOfTheLineProblem) := rfl
@[simp, grind =] lemma inPPAD_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {P : TotalSearchProblem α β} : InPPAD ea eb P ↔ InTFNP ea eb P ∧
      PolyTimeSearchReducible ea eb encodeEndOfTheLine (id : List Bool → List Bool) P
        endOfTheLineProblem := Iff.rfl

/-- $\mathrm{PPAD}$-hardness: `endOfTheLineProblem` polynomial-time search reduces to `P`. -/
def IsPPADHard {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : Prop :=
  PolyTimeSearchReducible encodeEndOfTheLine (id : List Bool → List Bool) ea eb
    endOfTheLineProblem P
lemma isPPADHard_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : IsPPADHard ea eb P =
      PolyTimeSearchReducible encodeEndOfTheLine (id : List Bool → List Bool) ea eb
        endOfTheLineProblem P := rfl
@[simp, grind =] lemma isPPADHard_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {P : TotalSearchProblem α β} : IsPPADHard ea eb P ↔
      PolyTimeSearchReducible encodeEndOfTheLine (id : List Bool → List Bool) ea eb
        endOfTheLineProblem P := Iff.rfl

/-- $\mathrm{PPAD}$-completeness: membership in `InPPAD ea eb` together with `IsPPADHard ea eb`. -/
def IsPPADComplete {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) : Prop := InPPAD ea eb P ∧ IsPPADHard ea eb P
lemma isPPADComplete_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (P : TotalSearchProblem α β) :
    IsPPADComplete ea eb P = (InPPAD ea eb P ∧ IsPPADHard ea eb P) := rfl
@[simp, grind =] lemma isPPADComplete_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {P : TotalSearchProblem α β} :
    IsPPADComplete ea eb P ↔ InPPAD ea eb P ∧ IsPPADHard ea eb P := Iff.rfl

/-- `endOfTheLineProblem` belongs to `InPPAD`. -/
theorem endOfTheLineProblem_inPPAD :
    InPPAD encodeEndOfTheLine (id : List Bool → List Bool) endOfTheLineProblem :=
  ⟨endOfTheLineProblem_inTFNP, PolyTimeSearchReducible.refl encodeEndOfTheLine
    (id : List Bool → List Bool) endOfTheLineProblem⟩
/-- `endOfTheLineProblem` is $\mathrm{PPAD}$-hard. -/
theorem endOfTheLineProblem_isPPADHard :
    IsPPADHard encodeEndOfTheLine (id : List Bool → List Bool) endOfTheLineProblem :=
  PolyTimeSearchReducible.refl encodeEndOfTheLine (id : List Bool → List Bool) endOfTheLineProblem
/-- `endOfTheLineProblem` is $\mathrm{PPAD}$-complete. -/
theorem endOfTheLineProblem_isPPADComplete :
    IsPPADComplete encodeEndOfTheLine (id : List Bool → List Bool) endOfTheLineProblem :=
  ⟨endOfTheLineProblem_inPPAD, endOfTheLineProblem_isPPADHard⟩

/-- Downward closure of `InPPAD` inside `InTFNP` under polynomial-time search reductions. -/
theorem InPPAD.of_searchReducible {α₁ β₁ α₂ β₂ α₁Γ β₁Γ α₂Γ β₂Γ : Type}
    {ea₁ : α₁ → List α₁Γ} {eb₁ : β₁ → List β₁Γ} {ea₂ : α₂ → List α₂Γ} {eb₂ : β₂ → List β₂Γ}
    {P₁ : TotalSearchProblem α₁ β₁} {P₂ : TotalSearchProblem α₂ β₂}
    (hTFNP : InTFNP ea₁ eb₁ P₁) (hRed : PolyTimeSearchReducible ea₁ eb₁ ea₂ eb₂ P₁ P₂)
    (h₂ : InPPAD ea₂ eb₂ P₂) : InPPAD ea₁ eb₁ P₁ := ⟨hTFNP, hRed.trans h₂.2⟩
/-- Upward transfer of `IsPPADHard` along polynomial-time search reductions. -/
theorem IsPPADHard.of_searchReducible {α₁ β₁ α₂ β₂ α₁Γ β₁Γ α₂Γ β₂Γ : Type}
    {ea₁ : α₁ → List α₁Γ} {eb₁ : β₁ → List β₁Γ} {ea₂ : α₂ → List α₂Γ} {eb₂ : β₂ → List β₂Γ}
    {P₁ : TotalSearchProblem α₁ β₁} {P₂ : TotalSearchProblem α₂ β₂}
    (hHard : IsPPADHard ea₁ eb₁ P₁) (hRed : PolyTimeSearchReducible ea₁ eb₁ ea₂ eb₂ P₁ P₂) :
    IsPPADHard ea₂ eb₂ P₂ := hHard.trans hRed
/-- Upward transfer of `IsPPADComplete` inside `InPPAD` along polynomial-time search reductions. -/
theorem IsPPADComplete.of_searchReducible {α₁ β₁ α₂ β₂ α₁Γ β₁Γ α₂Γ β₂Γ : Type}
    {ea₁ : α₁ → List α₁Γ} {eb₁ : β₁ → List β₁Γ} {ea₂ : α₂ → List α₂Γ} {eb₂ : β₂ → List β₂Γ}
    {P₁ : TotalSearchProblem α₁ β₁} {P₂ : TotalSearchProblem α₂ β₂}
    (h₁ : IsPPADComplete ea₁ eb₁ P₁) (h₂ : InPPAD ea₂ eb₂ P₂)
    (hRed : PolyTimeSearchReducible ea₁ eb₁ ea₂ eb₂ P₁ P₂) :
    IsPPADComplete ea₂ eb₂ P₂ := ⟨h₂, h₁.2.of_searchReducible hRed⟩

/-- Universal property of $\mathrm{PPAD}$-hardness: `P` is $\mathrm{PPAD}$-hard iff every total
search problem `P'` in `InPPAD` polynomial-time search reduces to `P`. -/
theorem isPPADHard_iff_forall_inPPAD {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {P : TotalSearchProblem α β} :
    IsPPADHard ea eb P ↔ ∀ (α' β' α'Γ β'Γ : Type) (ea' : α' → List α'Γ) (eb' : β' → List β'Γ)
      (P' : TotalSearchProblem α' β'),
      InPPAD ea' eb' P' → PolyTimeSearchReducible ea' eb' ea eb P' P :=
  ⟨fun hHard _ _ _ _ _ _ _ hP' ↦ hP'.2.trans hHard,
    fun hall ↦ hall EndOfTheLineInstance (List Bool) Bool Bool
      encodeEndOfTheLine (id : List Bool → List Bool) endOfTheLineProblem
      endOfTheLineProblem_inPPAD⟩

/-- Complexity-theoretic collapse assertion $\mathrm{PPAD} = \mathrm{FP}$ over bit-strings. -/
def PPADEqFP : Prop := ∀ P : TotalSearchProblem (List Bool) (List Bool),
  InPPAD (id : List Bool → List Bool) (id : List Bool → List Bool) P →
    InFP (id : List Bool → List Bool) (id : List Bool → List Bool) P
lemma ppadEqFP_def : PPADEqFP = (∀ P : TotalSearchProblem (List Bool) (List Bool),
  InPPAD (id : List Bool → List Bool) (id : List Bool → List Bool) P →
    InFP (id : List Bool → List Bool) (id : List Bool → List Bool) P) := rfl

/-- `PPADEqFP` holds if and only if `endOfTheLineProblem` belongs to `InFP`. -/
theorem ppadEqFP_iff_endOfTheLine_inFP :
    PPADEqFP ↔ InFP encodeEndOfTheLine (id : List Bool → List Bool) endOfTheLineProblem := by
  refine ⟨fun hCollapse ↦ ?_, fun hEOL _ hP ↦ InFP.of_searchReducible hP.2 hEOL⟩
  let eid := (id : List Bool → List Bool)
  let P₀ : TotalSearchProblem (List Bool) (List Bool) :=
    ⟨fun s w ↦ IsEndOfTheLineSolution (parseEndOfTheLine s) w,
     fun s ↦ exists_isEndOfTheLineSolution (parseEndOfTheLine s)⟩
  have hFP₀ : InFP eid eid P₀ := hCollapse P₀
    ⟨endOfTheLineProblem_inTFNP.pullback computableInPolyTime_parseEndOfTheLine,
     ⟨parseEndOfTheLine, Prod.snd, computableInPolyTime_parseEndOfTheLine,
      computableInPolyTime_snd eid eid, fun _ _ h ↦ h⟩⟩
  exact InFP.of_searchReducible
    ⟨encodeEndOfTheLine, Prod.snd, computableInPolyTime_encodeEndOfTheLine_id,
      computableInPolyTime_snd encodeEndOfTheLine eid,
      fun I w h ↦ by simpa [P₀, parseEndOfTheLine_encodeEndOfTheLine] using h⟩ hFP₀

/-- `PPADEqFP` holds iff every total search problem in `InPPAD` across all encodings lies in
`InFP`. -/
theorem ppadEqFP_iff_forall_inPPAD_inFP :
    PPADEqFP ↔ ∀ (α β αΓ βΓ : Type) (ea : α → List αΓ) (eb : β → List βΓ)
      (P : TotalSearchProblem α β), InPPAD ea eb P → InFP ea eb P :=
  ⟨fun h _ _ _ _ _ _ _ hP ↦ InFP.of_searchReducible hP.2 (ppadEqFP_iff_endOfTheLine_inFP.mp h),
   fun hall P hP ↦ hall (List Bool) (List Bool) Bool Bool
     (id : List Bool → List Bool) (id : List Bool → List Bool) P hP⟩

/-- Any `IsPPADComplete` problem belongs to `InFP` if and only if `PPADEqFP` holds. -/
theorem IsPPADComplete.inFP_iff_ppadEqFP {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {P : TotalSearchProblem α β}
    (hP : IsPPADComplete ea eb P) : InFP ea eb P ↔ PPADEqFP :=
  ⟨fun hFP ↦ ppadEqFP_iff_endOfTheLine_inFP.mpr (InFP.of_searchReducible hP.2 hFP),
   fun hCollapse ↦ ppadEqFP_iff_forall_inPPAD_inFP.mp hCollapse _ _ _ _ ea eb P hP.1⟩

/-! ### Section 5: Concrete Two-Bit Directed Path Witness (`00 → 01 → 10`) -/

/-- Explicit 2-dimensional `EndOfTheLineInstance` realizing the two-edge directed path
`00 → 01 → 10` with `11` isolated: `00` is a proper standard source, `01` is a balanced internal
vertex, `11` is isolated, and `10` (`[true, false]`) is the unique solution. -/
def twoBitPathInstance : EndOfTheLineInstance where
  dimMinusOne := 1
  succCircuit :=
    { size := 4
      gates := fun k ↦ if hk0 : k.val = 0 then .sup (.input 0) (.input 1)
        else if hk1 : k.val = 1 then .compl (.gate ⟨0, by omega⟩)
        else if hk2 : k.val = 2 then .inf (.input 0) (.input 1)
        else .sup (.gate ⟨1, by omega⟩) (.gate ⟨2, by omega⟩)
      outputs := fun i ↦ if i.val = 0 then .gate ⟨0, by omega⟩ else .gate ⟨3, by omega⟩ }
  predCircuit :=
    { size := 1, gates := fun _ ↦ .inf (.input 0) (.input 1)
      outputs := fun i ↦ if i.val = 0 then .gate ⟨0, by omega⟩ else .input 0 }

private lemma twoBitPathInstance_succ_eval (v : Fin twoBitPathInstance.dim → Bool) :
    twoBitPathInstance.succCircuit.eval v =
      fun i ↦ if i.val = 0 then v 0 || v 1 else (!(v 0 || v 1)) || (v 0 && v 1) := by
  let S := twoBitPathInstance.succCircuit
  have hg0 : S.gateVal v ⟨0, by decide⟩ = (v 0 || v 1) := by
    rw [MultiCircuit.gateVal_eq]
    change (BooleanCircuit.Gate.sup (.input 0) (.input 1)).evalVal v _ = _
    rw [BooleanCircuit.Gate.evalVal_sup, BooleanCircuit.Wire.evalVal_input,
      BooleanCircuit.Wire.evalVal_input]; cases v 0 <;> cases v 1 <;> rfl
  have hg1 : S.gateVal v ⟨1, by decide⟩ = !(v 0 || v 1) := by
    rw [MultiCircuit.gateVal_eq]
    change (BooleanCircuit.Gate.compl (.gate ⟨0, by decide⟩)).evalVal v _ = _
    rw [BooleanCircuit.Gate.evalVal_compl, BooleanCircuit.Wire.evalVal_gate]
    change (S.gateVal v ⟨0, by decide⟩)ᶜ = _; rw [hg0]; cases v 0 <;> cases v 1 <;> rfl
  have hg2 : S.gateVal v ⟨2, by decide⟩ = (v 0 && v 1) := by
    rw [MultiCircuit.gateVal_eq]
    change (BooleanCircuit.Gate.inf (.input 0) (.input 1)).evalVal v _ = _
    rw [BooleanCircuit.Gate.evalVal_inf, BooleanCircuit.Wire.evalVal_input,
      BooleanCircuit.Wire.evalVal_input]; cases v 0 <;> cases v 1 <;> rfl
  have hg3 : S.gateVal v ⟨3, by decide⟩ = ((!(v 0 || v 1)) || (v 0 && v 1)) := by
    rw [MultiCircuit.gateVal_eq]
    change (BooleanCircuit.Gate.sup (.gate ⟨1, by decide⟩) (.gate ⟨2, by decide⟩)).evalVal v _ = _
    rw [BooleanCircuit.Gate.evalVal_sup, BooleanCircuit.Wire.evalVal_gate,
      BooleanCircuit.Wire.evalVal_gate]
    change S.gateVal v ⟨1, by decide⟩ ⊔ S.gateVal v ⟨2, by decide⟩ = _
    rw [hg1, hg2]; cases v 0 <;> cases v 1 <;> rfl
  ext i; fin_cases i <;> rw [MultiCircuit.eval_apply]
  · change (BooleanCircuit.Wire.gate ⟨0, by decide⟩).evalVal v _ = _
    rw [BooleanCircuit.Wire.evalVal_gate]; exact hg0
  · change (BooleanCircuit.Wire.gate ⟨3, by decide⟩).evalVal v _ = _
    rw [BooleanCircuit.Wire.evalVal_gate]; exact hg3
private lemma twoBitPathInstance_pred_eval (v : Fin twoBitPathInstance.dim → Bool) :
    twoBitPathInstance.predCircuit.eval v = fun i ↦ if i.val = 0 then v 0 && v 1 else v 0 := by
  let P := twoBitPathInstance.predCircuit
  have hg0 : P.gateVal v ⟨0, by decide⟩ = (v 0 && v 1) := by
    rw [MultiCircuit.gateVal_eq]
    change (BooleanCircuit.Gate.inf (.input 0) (.input 1)).evalVal v _ = _
    rw [BooleanCircuit.Gate.evalVal_inf, BooleanCircuit.Wire.evalVal_input,
      BooleanCircuit.Wire.evalVal_input]; cases v 0 <;> cases v 1 <;> rfl
  ext i; fin_cases i <;> rw [MultiCircuit.eval_apply]
  · change (BooleanCircuit.Wire.gate ⟨0, by decide⟩).evalVal v _ = _
    rw [BooleanCircuit.Wire.evalVal_gate]; exact hg0
  · change (BooleanCircuit.Wire.input 0).evalVal v _ = _
    rw [BooleanCircuit.Wire.evalVal_input]; rfl

private def vec2 (b₀ b₁ : Bool) : Fin twoBitPathInstance.dim → Bool :=
  fun i ↦ if i.val = 0 then b₀ else b₁
private lemma vec2_inj {a₀ a₁ b₀ b₁ : Bool} : vec2 a₀ a₁ = vec2 b₀ b₁ ↔ a₀ = b₀ ∧ a₁ = b₁ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by subst h0 h1; rfl⟩
private lemma outNeighbor?_twoBitPathInstance_isSome (b₀ b₁ : Bool) :
    (outNeighbor? twoBitPathInstance (vec2 b₀ b₁)).isSome = (!b₀) := by
  apply Bool.eq_iff_iff.mpr; rw [isSome_outNeighbor?_iff]
  have hs' : twoBitPathInstance.succCircuit.eval (vec2 b₀ b₁) =
      vec2 (b₀ || b₁) ((!(b₀ || b₁)) || (b₀ && b₁)) := twoBitPathInstance_succ_eval _
  rw [hs']
  have hp' : twoBitPathInstance.predCircuit.eval (vec2 (b₀ || b₁) ((!(b₀ || b₁)) || (b₀ && b₁))) =
      vec2 ((b₀ || b₁) && ((!(b₀ || b₁)) || (b₀ && b₁))) (b₀ || b₁) :=
    twoBitPathInstance_pred_eval _
  rw [hp', ne_eq, vec2_inj, vec2_inj]; cases b₀ <;> cases b₁ <;> decide
private lemma inNeighbor?_twoBitPathInstance_isSome (b₀ b₁ : Bool) :
    (inNeighbor? twoBitPathInstance (vec2 b₀ b₁)).isSome = (b₀ != b₁) := by
  apply Bool.eq_iff_iff.mpr; rw [isSome_inNeighbor?_iff]
  have hp' : twoBitPathInstance.predCircuit.eval (vec2 b₀ b₁) = vec2 (b₀ && b₁) b₀ :=
    twoBitPathInstance_pred_eval _
  rw [hp']
  have hs' : twoBitPathInstance.succCircuit.eval (vec2 (b₀ && b₁) b₀) =
      vec2 ((b₀ && b₁) || b₀) ((!((b₀ && b₁) || b₀)) || ((b₀ && b₁) && b₀)) :=
    twoBitPathInstance_succ_eval _
  rw [hs', ne_eq, vec2_inj, vec2_inj]; cases b₀ <;> cases b₁ <;> decide

/-- Exact characterization of solutions to `twoBitPathInstance`: `[true, false]` (`10`, the unique
end of the directed path `00 → 01 → 10`) is the unique solution bit-string. -/
theorem isEndOfTheLineSolution_twoBitPathInstance_iff (w : List Bool) :
    IsEndOfTheLineSolution twoBitPathInstance w ↔ w = [true, false] := by
  have hz : (zeroVertex : Fin twoBitPathInstance.dim → Bool) = vec2 false false := by
    ext i; fin_cases i <;> rfl
  have hz_out : (outNeighbor? twoBitPathInstance zeroVertex).isSome = true := by
    rw [hz, outNeighbor?_twoBitPathInstance_isSome]; rfl
  have hz_in_none : (inNeighbor? twoBitPathInstance zeroVertex).isNone = true := by
    have hf : (inNeighbor? twoBitPathInstance zeroVertex).isSome = false := by
      rw [hz, inNeighbor?_twoBitPathInstance_isSome]; rfl
    cases h : inNeighbor? twoBitPathInstance zeroVertex; · rfl
    rw [h] at hf; cases hf
  rw [isEndOfTheLineSolution_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hwlen, hdisj⟩; change w.length = 2 at hwlen
    rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩ <;> try (simp at hwlen; done)
    have hv : (fun i : Fin twoBitPathInstance.dim ↦ [b₀, b₁].getD i.val false) = vec2 b₀ b₁ := by
      ext i; fin_cases i <;> rfl
    dsimp only at hdisj; rw [hv] at hdisj
    rcases hdisj with ⟨_, hndeg⟩ | ⟨hvne, himb⟩
    · exact (hndeg ⟨hz_out, hz_in_none⟩).elim
    · rw [hz, ne_eq, vec2_inj] at hvne
      rw [outNeighbor?_twoBitPathInstance_isSome, inNeighbor?_twoBitPathInstance_isSome] at himb
      cases b₀ <;> cases b₁
      · exact (hvne ⟨rfl, rfl⟩).elim
      · exact (himb rfl).elim
      · rfl
      · exact (himb rfl).elim
  · rintro rfl; refine ⟨rfl, Or.inr ?_⟩
    have hv : (fun i : Fin twoBitPathInstance.dim ↦ [true, false].getD i.val false) =
        vec2 true false := by ext i; fin_cases i <;> rfl
    rw [hv, hz, ne_eq, vec2_inj, outNeighbor?_twoBitPathInstance_isSome,
      inNeighbor?_twoBitPathInstance_isSome]; decide

/-- `[true, false]` is a valid solution of `twoBitPathInstance`. -/
theorem isEndOfTheLineSolution_twoBitPathInstance :
    IsEndOfTheLineSolution twoBitPathInstance [true, false] :=
  (isEndOfTheLineSolution_twoBitPathInstance_iff [true, false]).mpr rfl
/-- The source vertex `[false, false]` (`00`) is not a solution of `twoBitPathInstance`. -/
theorem not_isEndOfTheLineSolution_twoBitPathInstance_zero :
    ¬ IsEndOfTheLineSolution twoBitPathInstance [false, false] := by
  rw [isEndOfTheLineSolution_twoBitPathInstance_iff]; decide
end Computability
