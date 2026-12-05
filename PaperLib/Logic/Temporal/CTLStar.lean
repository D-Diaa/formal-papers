module

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.Temporal.Syntax
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.Partition

/-!
# Propositional `CTL` and `CTL*`: Kripke Semantics, Linear Prefix Encodings, and Embedding

This module develops propositional Computation Tree Logic (`CTL`) and Full Computation Tree
Logic (`CTL*`) over total Kripke structures (`CTL.KripkeStructure`) built on Mathlib's `SetRel`
and infinite traces with `LTL.suffix`:
- **Part 1 (`CTL`)**: total Kripke structures (`CTL.KripkeStructure`), infinite paths (`IsPath`,
  `IsPathFrom`, `exists_pathFrom`), inductive `CTL.Formula` syntax with `EX`/`AX`/`EU`/`AU`/
  `ER`/`AR`, Tarskian satisfaction (`CTL.Formula.Satisfies`), satisfiability (`CTLSat`), and
  linear-size prefix-token binary encoding (`CTL.encodeCTL`) with injective prefix decoder
  (`CTL.parseTokens`).
- **Part 2 (`CTL*`)**: mutual inductive state and path formulas (`CTLStar.StateFormula`,
  `CTLStar.PathFormula`), derived operators (`or`, `forallPath`, `release`, `always`,
  `eventually`), mutual Kripke satisfaction (`StateSatisfies`, `PathSatisfies`,
  `StateFormula.Satisfies`, `PathFormula.Satisfies`), satisfiability (`CTLStarSat`), and
  linear-size prefix-token binary encoding (`CTLStar.encodeCTLStar`) with mutual injective prefix
  decoders (`CTLStar.parseStateTokens`, `CTLStar.parsePathTokens`).
- **Part 3 (Standard-Axiom Embedding & Witnesses)**: the canonical embedding
  `CTL.Formula.toCTLStar`, exact semantic preservation (`CTL.Formula.satisfies_toCTLStar_iff`,
  `CTL.Formula.satisfiable_toCTLStar_iff`), nontrivial satisfiability/unsatisfiability witnesses
  (`CTL.exists_ex_top_satisfiable`), and a totality-sharpness counterexample on `(Unit, ∅)`
  (`CTL.exists_nonTotal_deadEnd_fails_ex_top`, `CTL.not_satisfiable_ax_bot`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `CTL.KripkeStructure`, `CTL.KripkeStructure.val`, `CTL.KripkeStructure.IsPath`,
  `CTL.KripkeStructure.IsPathFrom`, `CTL.KripkeStructure.exists_pathFrom`.
- `CTL.Formula`, `CTL.Formula.Satisfies`, `CTL.Formula.Satisfiable`, `CTL.CTLSat`,
  `CTL.toTokens`, `CTL.encodeCTL`, `CTL.parseTokens`, `CTL.encodeCTL_injective`.
- `CTLStar.StateFormula`, `CTLStar.PathFormula`, `CTLStar.StateSatisfies`,
  `CTLStar.PathSatisfies`, `CTLStar.StateFormula.Satisfies`, `CTLStar.PathFormula.Satisfies`,
  `CTLStar.StateFormula.Satisfiable`, `CTLStar.CTLStarSat`, `CTLStar.toStateTokens`,
  `CTLStar.toPathTokens`, `CTLStar.encodeCTLStar`, `CTLStar.parseStateTokens`,
  `CTLStar.parsePathTokens`, `CTLStar.encodeCTLStar_injective`.
- `CTL.Formula.toCTLStar`, `CTL.Formula.satisfies_toCTLStar_iff`,
  `CTL.Formula.satisfiable_toCTLStar_iff`, `CTL.exists_ex_top_satisfiable`,
  `CTL.exists_nonTotal_deadEnd_fails_ex_top`, `CTL.not_satisfiable_ax_bot`.
-/

public section

universe u w

private def decodeBinaryNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeBinaryNat bs

private lemma decodeBinaryNat_encodeBinaryNat (n : ℕ) :
    decodeBinaryNat (Computability.encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [decodeBinaryNat]
    · have henc : Computability.encodeBinaryNat n =
          decide (n % 2 = 1) :: Computability.encodeBinaryNat (n / 2) := by
        rw [Computability.encodeBinaryNat_def, Computability.encodeBinaryNat_def]
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
            Nat.bit0_bits k (by omega)]
          rfl
        · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
            Nat.bit1_bits k]
          rfl
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      rw [henc, decodeBinaryNat, ih (n / 2) hlt]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

/-! ### Part 1: Kripke Structures and Propositional `CTL` -/

namespace CTL

/-- Total Kripke structure over world carrier `W` and atomic proposition type `AP`. -/
structure KripkeStructure (AP : Type u) (W : Type w) where
  /-- Accessibility transition relation on worlds. -/
  rel : SetRel W W
  /-- Totality (seriality): every world has at least one accessible successor. -/
  total : ∀ w : W, ∃ v : W, (w, v) ∈ rel
  /-- Atomic proposition valuation set at each world. -/
  valSet : W → Set AP

/-- Atomic proposition valuation predicate `M.val w p` asserting `p ∈ M.valSet w`. -/
@[expose] def KripkeStructure.val {AP : Type u} {W : Type w} (M : KripkeStructure AP W)
    (w : W) (p : AP) : Prop :=
  p ∈ M.valSet w

/-- Extensionality for `CTL.KripkeStructure`. -/
@[ext]
theorem KripkeStructure.ext {AP : Type u} {W : Type w} {M₁ M₂ : KripkeStructure AP W}
    (hrel : M₁.rel = M₂.rel) (hval : M₁.val = M₂.val) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hrel
  have hvs : _ = _ := funext fun w ↦ Set.ext fun p ↦ iff_of_eq (congr_fun (congr_fun hval w) p)
  cases hvs
  rfl

namespace KripkeStructure

variable {AP : Type u} {W : Type w}

/-- Predicate stating that `π : ℕ → W` is an infinite transition path in `M`. -/
def IsPath (M : KripkeStructure AP W) (π : ℕ → W) : Prop :=
  ∀ n : ℕ, (π n, π (n + 1)) ∈ M.rel

/-- Definitional expansion of `CTL.KripkeStructure.IsPath`. -/
lemma isPath_def (M : KripkeStructure AP W) (π : ℕ → W) :
    M.IsPath π = ∀ n : ℕ, (π n, π (n + 1)) ∈ M.rel := by rfl

/-- Characterization of `CTL.KripkeStructure.IsPath`. -/
@[simp, grind =]
theorem isPath_iff {M : KripkeStructure AP W} {π : ℕ → W} :
    M.IsPath π ↔ ∀ n : ℕ, (π n, π (n + 1)) ∈ M.rel := Iff.rfl

/-- Predicate stating that `π : ℕ → W` is an infinite transition path in `M` starting at `w`. -/
def IsPathFrom (M : KripkeStructure AP W) (w : W) (π : ℕ → W) : Prop :=
  π 0 = w ∧ M.IsPath π

/-- Definitional expansion of `CTL.KripkeStructure.IsPathFrom`. -/
lemma isPathFrom_def (M : KripkeStructure AP W) (w : W) (π : ℕ → W) :
    M.IsPathFrom w π = (π 0 = w ∧ M.IsPath π) := by rfl

/-- Characterization of `CTL.KripkeStructure.IsPathFrom`. -/
@[simp, grind =]
theorem isPathFrom_iff {M : KripkeStructure AP W} {w : W} {π : ℕ → W} :
    M.IsPathFrom w π ↔ π 0 = w ∧ M.IsPath π := Iff.rfl

/-- Shifting an infinite path `π` by `k` steps preserves `KripkeStructure.IsPath`. -/
theorem IsPath.suffix {M : KripkeStructure AP W} {π : ℕ → W} (hπ : M.IsPath π) (k : ℕ) :
    M.IsPath (LTL.suffix π k) := by
  intro n
  simpa [LTL.suffix_apply, Nat.add_right_comm] using hπ (n + k)

/-- Shifting an infinite path `π` by `k` yields an infinite path starting at `π k`. -/
theorem isPathFrom_suffix {M : KripkeStructure AP W} {π : ℕ → W} (hπ : M.IsPath π) (k : ℕ) :
    M.IsPathFrom (π k) (LTL.suffix π k) :=
  ⟨by simp [LTL.suffix_apply], hπ.suffix k⟩

/-- Prepending a world `w` with `(w, π 0) ∈ M.rel` to an infinite path `π` yields a path from
`w`. -/
theorem isPathFrom_concat_cons {M : KripkeStructure AP W} {w : W} {π : ℕ → W}
    (hw : (w, π 0) ∈ M.rel) (hπ : M.IsPath π) :
    M.IsPathFrom w (LTL.concat [w] π) := by
  refine ⟨by simp, fun n ↦ ?_⟩
  cases n with
  | zero =>
    simpa [LTL.concat_cons_zero, LTL.concat_cons_succ, LTL.concat_nil] using hw
  | succ k =>
    simpa [LTL.concat_cons_succ, LTL.concat_nil] using hπ k

/-- Every world `w` in a total `KripkeStructure` is the origin of at least one infinite path. -/
theorem exists_pathFrom (M : KripkeStructure AP W) (w : W) : ∃ π, M.IsPathFrom w π := by
  let π : ℕ → W := Nat.rec w (fun _ cur ↦ Classical.choose (M.total cur))
  refine ⟨π, rfl, fun n ↦ ?_⟩
  exact Classical.choose_spec (M.total (π n))

end KripkeStructure

/-- Propositional Computation Tree Logic (`CTL`) formulas over atomic propositions `AP`. -/
inductive Formula (AP : Type u) : Type u where
  /-- Logical truth (`⊤`). -/
  | top : Formula AP
  /-- Logical falsehood (`⊥`). -/
  | bot : Formula AP
  /-- Atomic proposition (`p`). -/
  | atom (p : AP) : Formula AP
  /-- Classical negation (`¬ φ`). -/
  | neg (φ : Formula AP) : Formula AP
  /-- Conjunction (`φ ∧ ψ`). -/
  | and (φ ψ : Formula AP) : Formula AP
  /-- Disjunction (`φ ∨ ψ`). -/
  | or (φ ψ : Formula AP) : Formula AP
  /-- Existential next (`EX φ`). -/
  | ex (φ : Formula AP) : Formula AP
  /-- Universal next (`AX φ`). -/
  | ax (φ : Formula AP) : Formula AP
  /-- Existential until (`E[φ U ψ]`). -/
  | eu (φ ψ : Formula AP) : Formula AP
  /-- Universal until (`A[φ U ψ]`). -/
  | au (φ ψ : Formula AP) : Formula AP
  /-- Existential release (`E[φ R ψ]`). -/
  | er (φ ψ : Formula AP) : Formula AP
  /-- Universal release (`A[φ R ψ]`). -/
  | ar (φ ψ : Formula AP) : Formula AP
  deriving DecidableEq, Repr

namespace Formula

/-- Default `CTL.Formula` (`⊤`). -/
instance instInhabited (AP : Type u) : Inhabited (Formula AP) := ⟨.top⟩

/-- `CTL.Formula AP` is nontrivial (`⊤ ≠ ⊥`). -/
instance instNontrivial (AP : Type u) : Nontrivial (Formula AP) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {AP : Type u} {W : Type w}

/-- Tarskian satisfaction relation `M, w ⊨ φ` for `CTL.Formula`. -/
def Satisfies (M : KripkeStructure AP W) : W → Formula AP → Prop
  | _, .top => True
  | _, .bot => False
  | w, .atom p => M.val w p
  | w, .neg φ => ¬ Satisfies M w φ
  | w, .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | w, .or φ ψ => Satisfies M w φ ∨ Satisfies M w ψ
  | w, .ex φ => ∃ v, (w, v) ∈ M.rel ∧ Satisfies M v φ
  | w, .ax φ => ∀ v, (w, v) ∈ M.rel → Satisfies M v φ
  | w, .eu φ ψ =>
      ∃ π, M.IsPathFrom w π ∧ ∃ i : ℕ, Satisfies M (π i) ψ ∧ ∀ j < i, Satisfies M (π j) φ
  | w, .au φ ψ =>
      ∀ π, M.IsPathFrom w π → ∃ i : ℕ, Satisfies M (π i) ψ ∧ ∀ j < i, Satisfies M (π j) φ
  | w, .er φ ψ =>
      ∃ π, M.IsPathFrom w π ∧
        ((∀ i : ℕ, Satisfies M (π i) ψ) ∨
          ∃ i : ℕ, Satisfies M (π i) φ ∧ ∀ j ≤ i, Satisfies M (π j) ψ)
  | w, .ar φ ψ =>
      ∀ π, M.IsPathFrom w π →
        (∀ i : ℕ, Satisfies M (π i) ψ) ∨
          ∃ i : ℕ, Satisfies M (π i) φ ∧ ∀ j ≤ i, Satisfies M (π j) ψ

/-- Definitional expansion of `CTL.Formula.Satisfies`. -/
lemma satisfies_def (M : KripkeStructure AP W) (w : W) (φ : Formula AP) :
    φ.Satisfies M w = match φ with
      | .top => True
      | .bot => False
      | .atom p => M.val w p
      | .neg ψ => ¬ ψ.Satisfies M w
      | .and ψ χ => ψ.Satisfies M w ∧ χ.Satisfies M w
      | .or ψ χ => ψ.Satisfies M w ∨ χ.Satisfies M w
      | .ex ψ => ∃ v, (w, v) ∈ M.rel ∧ ψ.Satisfies M v
      | .ax ψ => ∀ v, (w, v) ∈ M.rel → ψ.Satisfies M v
      | .eu ψ χ =>
          ∃ π, M.IsPathFrom w π ∧ ∃ i : ℕ, χ.Satisfies M (π i) ∧ ∀ j < i, ψ.Satisfies M (π j)
      | .au ψ χ =>
          ∀ π, M.IsPathFrom w π → ∃ i : ℕ, χ.Satisfies M (π i) ∧ ∀ j < i, ψ.Satisfies M (π j)
      | .er ψ χ =>
          ∃ π, M.IsPathFrom w π ∧
            ((∀ i : ℕ, χ.Satisfies M (π i)) ∨
              ∃ i : ℕ, ψ.Satisfies M (π i) ∧ ∀ j ≤ i, χ.Satisfies M (π j))
      | .ar ψ χ =>
          ∀ π, M.IsPathFrom w π →
            (∀ i : ℕ, χ.Satisfies M (π i)) ∨
              ∃ i : ℕ, ψ.Satisfies M (π i) ∧ ∀ j ≤ i, χ.Satisfies M (π j) := by
  cases φ <;> rfl

/-- Satisfaction clause for `⊤`. -/
@[simp, grind =]
theorem satisfies_top (M : KripkeStructure AP W) (w : W) :
    (Formula.top : Formula AP).Satisfies M w ↔ True := Iff.rfl

/-- Satisfaction clause for `⊥`. -/
@[simp, grind =]
theorem satisfies_bot (M : KripkeStructure AP W) (w : W) :
    (Formula.bot : Formula AP).Satisfies M w ↔ False := Iff.rfl

/-- Satisfaction clause for atomic propositions. -/
@[simp, grind =]
theorem satisfies_atom (M : KripkeStructure AP W) (w : W) (p : AP) :
    (Formula.atom p).Satisfies M w ↔ M.val w p := Iff.rfl

/-- Satisfaction clause for negation. -/
@[simp, grind =]
theorem satisfies_neg (M : KripkeStructure AP W) (w : W) (φ : Formula AP) :
    φ.neg.Satisfies M w ↔ ¬ φ.Satisfies M w := Iff.rfl

/-- Satisfaction clause for conjunction. -/
@[simp, grind =]
theorem satisfies_and (M : KripkeStructure AP W) (w : W) (φ ψ : Formula AP) :
    (φ.and ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := Iff.rfl

/-- Satisfaction clause for disjunction. -/
@[simp, grind =]
theorem satisfies_or (M : KripkeStructure AP W) (w : W) (φ ψ : Formula AP) :
    (φ.or ψ).Satisfies M w ↔ φ.Satisfies M w ∨ ψ.Satisfies M w := Iff.rfl

/-- Satisfaction clause for `EX`. -/
@[simp, grind =]
theorem satisfies_ex (M : KripkeStructure AP W) (w : W) (φ : Formula AP) :
    φ.ex.Satisfies M w ↔ ∃ v, (w, v) ∈ M.rel ∧ φ.Satisfies M v := Iff.rfl

/-- Satisfaction clause for `AX`. -/
@[simp, grind =]
theorem satisfies_ax (M : KripkeStructure AP W) (w : W) (φ : Formula AP) :
    φ.ax.Satisfies M w ↔ ∀ v, (w, v) ∈ M.rel → φ.Satisfies M v := Iff.rfl

/-- Satisfaction clause for `EU`. -/
@[simp, grind =]
theorem satisfies_eu (M : KripkeStructure AP W) (w : W) (φ ψ : Formula AP) :
    (φ.eu ψ).Satisfies M w ↔
      ∃ π, M.IsPathFrom w π ∧ ∃ i : ℕ, ψ.Satisfies M (π i) ∧ ∀ j < i, φ.Satisfies M (π j) :=
  Iff.rfl

/-- Satisfaction clause for `AU`. -/
@[simp, grind =]
theorem satisfies_au (M : KripkeStructure AP W) (w : W) (φ ψ : Formula AP) :
    (φ.au ψ).Satisfies M w ↔
      ∀ π, M.IsPathFrom w π → ∃ i : ℕ, ψ.Satisfies M (π i) ∧ ∀ j < i, φ.Satisfies M (π j) :=
  Iff.rfl

/-- Satisfaction clause for `ER`. -/
@[simp, grind =]
theorem satisfies_er (M : KripkeStructure AP W) (w : W) (φ ψ : Formula AP) :
    (φ.er ψ).Satisfies M w ↔
      ∃ π, M.IsPathFrom w π ∧
        ((∀ i : ℕ, ψ.Satisfies M (π i)) ∨
          ∃ i : ℕ, φ.Satisfies M (π i) ∧ ∀ j ≤ i, ψ.Satisfies M (π j)) :=
  Iff.rfl

/-- Satisfaction clause for `AR`. -/
@[simp, grind =]
theorem satisfies_ar (M : KripkeStructure AP W) (w : W) (φ ψ : Formula AP) :
    (φ.ar ψ).Satisfies M w ↔
      ∀ π, M.IsPathFrom w π →
        (∀ i : ℕ, ψ.Satisfies M (π i)) ∨
          ∃ i : ℕ, φ.Satisfies M (π i) ∧ ∀ j ≤ i, ψ.Satisfies M (π j) :=
  Iff.rfl

/-- Satisfiability of a `CTL.Formula`: existence of a pointed total Kripke structure satisfying
`φ`. -/
def Satisfiable (φ : Formula AP) : Prop :=
  ∃ (W : Type u) (M : KripkeStructure AP W) (w : W), φ.Satisfies M w

/-- Definitional expansion of `CTL.Formula.Satisfiable`. -/
lemma satisfiable_def (φ : Formula AP) :
    φ.Satisfiable = ∃ (W : Type u) (M : KripkeStructure AP W) (w : W), φ.Satisfies M w := by rfl

/-- Equivalence characterization of `CTL.Formula.Satisfiable`. -/
@[simp, grind =]
theorem satisfiable_iff {φ : Formula AP} :
    φ.Satisfiable ↔ ∃ (W : Type u) (M : KripkeStructure AP W) (w : W), φ.Satisfies M w := Iff.rfl

end Formula

/-- Canonical `CTL` satisfiability decision language over `Formula ℕ`. -/
def CTLSat : Set (Formula ℕ) := {φ | φ.Satisfiable}

/-- Definitional expansion of `CTL.CTLSat`. -/
lemma ctlSat_def : CTLSat = {φ : Formula ℕ | φ.Satisfiable} := by rfl

/-- Membership characterization for `CTL.CTLSat`. -/
@[simp, grind =]
theorem mem_ctlSat_iff {φ : Formula ℕ} : φ ∈ CTLSat ↔ φ.Satisfiable := Iff.rfl

/-! #### Linear-Size Prefix Binary Encoding for `CTL.Formula ℕ` -/

private def ctlTokTop : List Bool := [false, false, false, false, false]

private def ctlTokBot : List Bool := [false, false, false, false, true]

private def ctlTokNeg : List Bool := [false, false, false, true, false]

private def ctlTokAnd : List Bool := [false, false, false, true, true]

private def ctlTokOr : List Bool := [false, false, true, false, false]

private def ctlTokEx : List Bool := [false, false, true, false, true]

private def ctlTokAx : List Bool := [false, false, true, true, false]

private def ctlTokEu : List Bool := [false, false, true, true, true]

private def ctlTokAu : List Bool := [false, true, false, false, false]

private def ctlTokEr : List Bool := [false, true, false, false, true]

private def ctlTokAr : List Bool := [false, true, false, true, false]

/-- Flat prefix-order token sequence representing a `CTL.Formula ℕ`. Each operator emits a
distinct 5-bit token starting with `false`, and `atom i` emits
`[true :: encodeBinaryNat i]`. -/
def toTokens : Formula ℕ → List (List Bool)
  | .top => [ctlTokTop]
  | .bot => [ctlTokBot]
  | .atom i => [true :: Computability.encodeBinaryNat i]
  | .neg φ => ctlTokNeg :: toTokens φ
  | .and φ ψ => ctlTokAnd :: (toTokens φ ++ toTokens ψ)
  | .or φ ψ => ctlTokOr :: (toTokens φ ++ toTokens ψ)
  | .ex φ => ctlTokEx :: toTokens φ
  | .ax φ => ctlTokAx :: toTokens φ
  | .eu φ ψ => ctlTokEu :: (toTokens φ ++ toTokens ψ)
  | .au φ ψ => ctlTokAu :: (toTokens φ ++ toTokens ψ)
  | .er φ ψ => ctlTokEr :: (toTokens φ ++ toTokens ψ)
  | .ar φ ψ => ctlTokAr :: (toTokens φ ++ toTokens ψ)

/-- Definitional expansion of `CTL.toTokens`. -/
lemma toTokens_def (φ : Formula ℕ) :
    toTokens φ = match φ with
      | .top => [[false, false, false, false, false]]
      | .bot => [[false, false, false, false, true]]
      | .atom i => [true :: Computability.encodeBinaryNat i]
      | .neg ψ => [false, false, false, true, false] :: toTokens ψ
      | .and ψ χ => [false, false, false, true, true] :: (toTokens ψ ++ toTokens χ)
      | .or ψ χ => [false, false, true, false, false] :: (toTokens ψ ++ toTokens χ)
      | .ex ψ => [false, false, true, false, true] :: toTokens ψ
      | .ax ψ => [false, false, true, true, false] :: toTokens ψ
      | .eu ψ χ => [false, false, true, true, true] :: (toTokens ψ ++ toTokens χ)
      | .au ψ χ => [false, true, false, false, false] :: (toTokens ψ ++ toTokens χ)
      | .er ψ χ => [false, true, false, false, true] :: (toTokens ψ ++ toTokens χ)
      | .ar ψ χ => [false, true, false, true, false] :: (toTokens ψ ++ toTokens χ) := by
  cases φ <;> rfl

/-- Token sequence for `Formula.top`. -/
@[simp, grind =] theorem toTokens_top :
    toTokens Formula.top = [[false, false, false, false, false]] := by rfl

/-- Token sequence for `Formula.bot`. -/
@[simp, grind =] theorem toTokens_bot :
    toTokens Formula.bot = [[false, false, false, false, true]] := by rfl

/-- Token sequence for `Formula.atom`. -/
@[simp, grind =] theorem toTokens_atom (i : ℕ) :
    toTokens (Formula.atom i) = [true :: Computability.encodeBinaryNat i] := by rfl

/-- Token sequence for `Formula.neg`. -/
@[simp, grind =] theorem toTokens_neg (φ : Formula ℕ) :
    toTokens φ.neg = [false, false, false, true, false] :: toTokens φ := by rfl

/-- Token sequence for `Formula.and`. -/
@[simp, grind =] theorem toTokens_and (φ ψ : Formula ℕ) :
    toTokens (φ.and ψ) =
      [false, false, false, true, true] :: (toTokens φ ++ toTokens ψ) := by rfl

/-- Token sequence for `Formula.or`. -/
@[simp, grind =] theorem toTokens_or (φ ψ : Formula ℕ) :
    toTokens (φ.or ψ) =
      [false, false, true, false, false] :: (toTokens φ ++ toTokens ψ) := by rfl

/-- Token sequence for `Formula.ex`. -/
@[simp, grind =] theorem toTokens_ex (φ : Formula ℕ) :
    toTokens φ.ex = [false, false, true, false, true] :: toTokens φ := by rfl

/-- Token sequence for `Formula.ax`. -/
@[simp, grind =] theorem toTokens_ax (φ : Formula ℕ) :
    toTokens φ.ax = [false, false, true, true, false] :: toTokens φ := by rfl

/-- Token sequence for `Formula.eu`. -/
@[simp, grind =] theorem toTokens_eu (φ ψ : Formula ℕ) :
    toTokens (φ.eu ψ) =
      [false, false, true, true, true] :: (toTokens φ ++ toTokens ψ) := by rfl

/-- Token sequence for `Formula.au`. -/
@[simp, grind =] theorem toTokens_au (φ ψ : Formula ℕ) :
    toTokens (φ.au ψ) =
      [false, true, false, false, false] :: (toTokens φ ++ toTokens ψ) := by rfl

/-- Token sequence for `Formula.er`. -/
@[simp, grind =] theorem toTokens_er (φ ψ : Formula ℕ) :
    toTokens (φ.er ψ) =
      [false, true, false, false, true] :: (toTokens φ ++ toTokens ψ) := by rfl

/-- Token sequence for `Formula.ar`. -/
@[simp, grind =] theorem toTokens_ar (φ ψ : Formula ℕ) :
    toTokens (φ.ar ψ) =
      [false, true, false, true, false] :: (toTokens φ ++ toTokens ψ) := by rfl

private def parseTokensAux : ℕ → List (List Bool) → Option (Formula ℕ × List (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, tok :: rest =>
    match tok with
    | true :: bs => some (.atom (decodeBinaryNat bs), rest)
    | [false, false, false, false, false] => some (.top, rest)
    | [false, false, false, false, true] => some (.bot, rest)
    | [false, false, false, true, false] =>
      (parseTokensAux n rest).map fun (φ, r) ↦ (.neg φ, r)
    | [false, false, false, true, true] =>
      (parseTokensAux n rest).bind fun (φ, r₁) ↦
        (parseTokensAux n r₁).map fun (ψ, r₂) ↦ (.and φ ψ, r₂)
    | [false, false, true, false, false] =>
      (parseTokensAux n rest).bind fun (φ, r₁) ↦
        (parseTokensAux n r₁).map fun (ψ, r₂) ↦ (.or φ ψ, r₂)
    | [false, false, true, false, true] =>
      (parseTokensAux n rest).map fun (φ, r) ↦ (.ex φ, r)
    | [false, false, true, true, false] =>
      (parseTokensAux n rest).map fun (φ, r) ↦ (.ax φ, r)
    | [false, false, true, true, true] =>
      (parseTokensAux n rest).bind fun (φ, r₁) ↦
        (parseTokensAux n r₁).map fun (ψ, r₂) ↦ (.eu φ ψ, r₂)
    | [false, true, false, false, false] =>
      (parseTokensAux n rest).bind fun (φ, r₁) ↦
        (parseTokensAux n r₁).map fun (ψ, r₂) ↦ (.au φ ψ, r₂)
    | [false, true, false, false, true] =>
      (parseTokensAux n rest).bind fun (φ, r₁) ↦
        (parseTokensAux n r₁).map fun (ψ, r₂) ↦ (.er φ ψ, r₂)
    | [false, true, false, true, false] =>
      (parseTokensAux n rest).bind fun (φ, r₁) ↦
        (parseTokensAux n r₁).map fun (ψ, r₂) ↦ (.ar φ ψ, r₂)
    | _ => none

/-- Prefix decoder for `CTL.toTokens`: parses a prefix `toTokens φ` from `toks` and returns
`(φ, rest)`. -/
def parseTokens (toks : List (List Bool)) : Option (Formula ℕ × List (List Bool)) :=
  parseTokensAux toks.length toks

private lemma parseTokensAux_toTokens_append (φ : Formula ℕ) :
    ∀ (n : ℕ) (rest : List (List Bool)), (toTokens φ).length ≤ n →
      parseTokensAux n (toTokens φ ++ rest) = some (φ, rest) := by
  induction φ with
  | top =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k => simp [parseTokensAux]
  | bot =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k => simp [parseTokensAux]
  | atom i =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k => simp [parseTokensAux, decodeBinaryNat_encodeBinaryNat]
  | neg φ ih =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_neg, List.length_cons] at hn
      simp [parseTokensAux, ih k rest (by omega)]
  | ex φ ih =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_ex, List.length_cons] at hn
      simp [parseTokensAux, ih k rest (by omega)]
  | ax φ ih =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_ax, List.length_cons] at hn
      simp [parseTokensAux, ih k rest (by omega)]
  | and φ ψ ih₁ ih₂ =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_and, List.length_cons, List.length_append] at hn
      simp only [toTokens_and, List.cons_append, List.append_assoc, parseTokensAux]
      rw [ih₁ k (toTokens ψ ++ rest) (by omega), Option.bind_some, ih₂ k rest (by omega)]
      rfl
  | or φ ψ ih₁ ih₂ =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_or, List.length_cons, List.length_append] at hn
      simp only [toTokens_or, List.cons_append, List.append_assoc, parseTokensAux]
      rw [ih₁ k (toTokens ψ ++ rest) (by omega), Option.bind_some, ih₂ k rest (by omega)]
      rfl
  | eu φ ψ ih₁ ih₂ =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_eu, List.length_cons, List.length_append] at hn
      simp only [toTokens_eu, List.cons_append, List.append_assoc, parseTokensAux]
      rw [ih₁ k (toTokens ψ ++ rest) (by omega), Option.bind_some, ih₂ k rest (by omega)]
      rfl
  | au φ ψ ih₁ ih₂ =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_au, List.length_cons, List.length_append] at hn
      simp only [toTokens_au, List.cons_append, List.append_assoc, parseTokensAux]
      rw [ih₁ k (toTokens ψ ++ rest) (by omega), Option.bind_some, ih₂ k rest (by omega)]
      rfl
  | er φ ψ ih₁ ih₂ =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_er, List.length_cons, List.length_append] at hn
      simp only [toTokens_er, List.cons_append, List.append_assoc, parseTokensAux]
      rw [ih₁ k (toTokens ψ ++ rest) (by omega), Option.bind_some, ih₂ k rest (by omega)]
      rfl
  | ar φ ψ ih₁ ih₂ =>
    intro n rest hn
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [toTokens_ar, List.length_cons, List.length_append] at hn
      simp only [toTokens_ar, List.cons_append, List.append_assoc, parseTokensAux]
      rw [ih₁ k (toTokens ψ ++ rest) (by omega), Option.bind_some, ih₂ k rest (by omega)]
      rfl

/-- Prefix-decoding correctness for `CTL.parseTokens` on `CTL.toTokens`. -/
@[simp]
theorem parseTokens_toTokens_append (φ : Formula ℕ) (rest : List (List Bool)) :
    parseTokens (toTokens φ ++ rest) = some (φ, rest) :=
  parseTokensAux_toTokens_append φ (toTokens φ ++ rest).length rest (by simp)

/-- Full decoding of `CTL.parseTokens` on `CTL.toTokens φ`. -/
@[simp]
theorem parseTokens_toTokens (φ : Formula ℕ) : parseTokens (toTokens φ) = some (φ, []) := by
  simpa using parseTokens_toTokens_append φ []

/-- Injectivity of the flat prefix token encoding `CTL.toTokens`. -/
theorem toTokens_injective : Function.Injective toTokens := by
  intro φ₁ φ₂ h
  have hdec := congrArg parseTokens h
  simpa using hdec

/-- Linear-size prefix-free binary encoding of `CTL.Formula ℕ` via a single outer
`Computability.encodeBitChunks` applied to `CTL.toTokens`. -/
def encodeCTL (φ : Formula ℕ) : List Bool :=
  Computability.encodeBitChunks (toTokens φ)

/-- Definitional expansion of `CTL.encodeCTL`. -/
lemma encodeCTL_def :
    encodeCTL = fun φ : Formula ℕ ↦ Computability.encodeBitChunks (toTokens φ) := by rfl

/-- Applied evaluation formula for `CTL.encodeCTL`. -/
@[simp, grind =]
theorem encodeCTL_apply (φ : Formula ℕ) :
    encodeCTL φ = Computability.encodeBitChunks (toTokens φ) := by rfl

/-- Injectivity of the linear-size binary `CTL` encoding `CTL.encodeCTL`. -/
theorem encodeCTL_injective : Function.Injective encodeCTL := by
  intro _ _ h
  exact toTokens_injective (Computability.encodeBitChunks_injective h)

end CTL

/-! ### Part 2: Propositional `CTL*` -/

namespace CTLStar

mutual
  /-- State formulas of propositional `CTL*` over atomic propositions `AP`. -/
  inductive StateFormula (AP : Type u) : Type u where
    /-- Logical truth (`⊤`). -/
    | top : StateFormula AP
    /-- Logical falsehood (`⊥`). -/
    | bot : StateFormula AP
    /-- Atomic proposition (`p`). -/
    | atom (p : AP) : StateFormula AP
    /-- Classical state negation (`¬ φ`). -/
    | neg (φ : StateFormula AP) : StateFormula AP
    /-- State conjunction (`φ ∧ ψ`). -/
    | and (φ ψ : StateFormula AP) : StateFormula AP
    /-- Existential path quantifier (`E ψ`). -/
    | existsPath (ψ : PathFormula AP) : StateFormula AP

  /-- Path formulas of propositional `CTL*` over atomic propositions `AP`. -/
  inductive PathFormula (AP : Type u) : Type u where
    /-- Embedded state formula (`φ`) evaluated at the initial state of a path. -/
    | state (φ : StateFormula AP) : PathFormula AP
    /-- Path negation (`¬ ψ`). -/
    | neg (ψ : PathFormula AP) : PathFormula AP
    /-- Path conjunction (`ψ₁ ∧ ψ₂`). -/
    | and (ψ₁ ψ₂ : PathFormula AP) : PathFormula AP
    /-- Next-time (`X ψ`). -/
    | next (ψ : PathFormula AP) : PathFormula AP
    /-- Until (`ψ₁ U ψ₂`). -/
    | untilOp (ψ₁ ψ₂ : PathFormula AP) : PathFormula AP
end

/-- Default `CTLStar.StateFormula` (`⊤`). -/
instance StateFormula.instInhabited (AP : Type u) : Inhabited (StateFormula AP) := ⟨.top⟩

/-- `CTLStar.StateFormula AP` is nontrivial (`⊤ ≠ ⊥`). -/
instance StateFormula.instNontrivial (AP : Type u) : Nontrivial (StateFormula AP) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

/-- Default `CTLStar.PathFormula` (`.state .top`). -/
instance PathFormula.instInhabited (AP : Type u) : Inhabited (PathFormula AP) := ⟨.state .top⟩

/-- `CTLStar.PathFormula AP` is nontrivial (`.state .top ≠ .state .bot`). -/
instance PathFormula.instNontrivial (AP : Type u) : Nontrivial (PathFormula AP) :=
  ⟨⟨.state .top, .state .bot, by rintro ⟨⟩⟩⟩

namespace StateFormula

/-- Derived state disjunction `φ₁ ∨ φ₂`, defined as `¬ (¬ φ₁ ∧ ¬ φ₂)`. -/
def or {AP : Type u} (φ₁ φ₂ : StateFormula AP) : StateFormula AP :=
  .neg (.and (.neg φ₁) (.neg φ₂))

/-- Definitional expansion of `CTLStar.StateFormula.or`. -/
lemma or_def {AP : Type u} (φ₁ φ₂ : StateFormula AP) :
    φ₁.or φ₂ = .neg (.and (.neg φ₁) (.neg φ₂)) := by rfl

/-- Derived universal path quantifier `A ψ`, defined as `¬ E (¬ ψ)`. -/
def forallPath {AP : Type u} (ψ : PathFormula AP) : StateFormula AP :=
  .neg (.existsPath (.neg ψ))

/-- Definitional expansion of `CTLStar.StateFormula.forallPath`. -/
lemma forallPath_def {AP : Type u} (ψ : PathFormula AP) :
    forallPath ψ = .neg (.existsPath (.neg ψ)) := by rfl

end StateFormula

namespace PathFormula

/-- Derived path disjunction `ψ₁ ∨ ψ₂`, defined as `¬ (¬ ψ₁ ∧ ¬ ψ₂)`. -/
def or {AP : Type u} (ψ₁ ψ₂ : PathFormula AP) : PathFormula AP :=
  .neg (.and (.neg ψ₁) (.neg ψ₂))

/-- Definitional expansion of `CTLStar.PathFormula.or`. -/
lemma or_def {AP : Type u} (ψ₁ ψ₂ : PathFormula AP) :
    ψ₁.or ψ₂ = .neg (.and (.neg ψ₁) (.neg ψ₂)) := by rfl

/-- Derived path release `ψ₁ R ψ₂`, defined as `¬ ((¬ ψ₁) U (¬ ψ₂))`. -/
def release {AP : Type u} (ψ₁ ψ₂ : PathFormula AP) : PathFormula AP :=
  .neg (.untilOp (.neg ψ₁) (.neg ψ₂))

/-- Definitional expansion of `CTLStar.PathFormula.release`. -/
lemma release_def {AP : Type u} (ψ₁ ψ₂ : PathFormula AP) :
    ψ₁.release ψ₂ = .neg (.untilOp (.neg ψ₁) (.neg ψ₂)) := by rfl

/-- Derived always operator `G ψ`, defined as `(state ⊥) R ψ`. -/
def always {AP : Type u} (ψ : PathFormula AP) : PathFormula AP :=
  (PathFormula.state .bot).release ψ

/-- Definitional expansion of `CTLStar.PathFormula.always`. -/
lemma always_def {AP : Type u} (ψ : PathFormula AP) :
    ψ.always = (PathFormula.state .bot).release ψ := by rfl

/-- Derived eventually operator `F ψ`, defined as `(state ⊤) U ψ`. -/
def eventually {AP : Type u} (ψ : PathFormula AP) : PathFormula AP :=
  (PathFormula.state .top).untilOp ψ

/-- Definitional expansion of `CTLStar.PathFormula.eventually`. -/
lemma eventually_def {AP : Type u} (ψ : PathFormula AP) :
    ψ.eventually = (PathFormula.state .top).untilOp ψ := by rfl

end PathFormula

mutual
  /-- Mutual state-formula satisfaction relation `M, w ⊨ φ` for `CTL*`. -/
  def StateSatisfies {AP : Type u} {W : Type w} (M : CTL.KripkeStructure AP W) :
      W → StateFormula AP → Prop
    | _, .top => True
    | _, .bot => False
    | w, .atom p => M.val w p
    | w, .neg φ => ¬ StateSatisfies M w φ
    | w, .and φ ψ => StateSatisfies M w φ ∧ StateSatisfies M w ψ
    | w, .existsPath ψ => ∃ π, M.IsPathFrom w π ∧ PathSatisfies M π ψ

  /-- Mutual path-formula satisfaction relation `M, π ⊨ ψ` for `CTL*`. -/
  def PathSatisfies {AP : Type u} {W : Type w} (M : CTL.KripkeStructure AP W) :
      (ℕ → W) → PathFormula AP → Prop
    | π, .state φ => StateSatisfies M (π 0) φ
    | π, .neg ψ => ¬ PathSatisfies M π ψ
    | π, .and ψ₁ ψ₂ => PathSatisfies M π ψ₁ ∧ PathSatisfies M π ψ₂
    | π, .next ψ => PathSatisfies M (LTL.suffix π 1) ψ
    | π, .untilOp ψ₁ ψ₂ =>
        ∃ i : ℕ, PathSatisfies M (LTL.suffix π i) ψ₂ ∧
          ∀ j < i, PathSatisfies M (LTL.suffix π j) ψ₁
end

/-- Dot-notation state satisfaction `φ.Satisfies M w` for `CTLStar.StateFormula`. -/
def StateFormula.Satisfies {AP : Type u} {W : Type w} (M : CTL.KripkeStructure AP W) (w : W)
    (φ : StateFormula AP) : Prop :=
  StateSatisfies M w φ

/-- Definitional expansion of `CTLStar.StateFormula.Satisfies`. -/
lemma StateFormula.satisfies_def {AP : Type u} {W : Type w} (M : CTL.KripkeStructure AP W) (w : W)
    (φ : StateFormula AP) :
    φ.Satisfies M w = StateSatisfies M w φ := by rfl

/-- Dot-notation path satisfaction `ψ.Satisfies M π` for `CTLStar.PathFormula`. -/
def PathFormula.Satisfies {AP : Type u} {W : Type w} (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ : PathFormula AP) : Prop :=
  PathSatisfies M π ψ

/-- Definitional expansion of `CTLStar.PathFormula.Satisfies`. -/
lemma PathFormula.satisfies_def {AP : Type u} {W : Type w} (M : CTL.KripkeStructure AP W)
    (π : ℕ → W) (ψ : PathFormula AP) :
    ψ.Satisfies M π = PathSatisfies M π ψ := by rfl

section CTLStarSemanticsLemmas

variable {AP : Type u} {W : Type w}

/-- `StateSatisfies` clause for `⊤`. -/
@[simp, grind =]
theorem stateSatisfies_top (M : CTL.KripkeStructure AP W) (w : W) :
    StateSatisfies M w .top ↔ True := Iff.rfl

/-- `StateSatisfies` clause for `⊥`. -/
@[simp, grind =]
theorem stateSatisfies_bot (M : CTL.KripkeStructure AP W) (w : W) :
    StateSatisfies M w .bot ↔ False := Iff.rfl

/-- `StateSatisfies` clause for atomic propositions. -/
@[simp, grind =]
theorem stateSatisfies_atom (M : CTL.KripkeStructure AP W) (w : W) (p : AP) :
    StateSatisfies M w (.atom p) ↔ M.val w p := Iff.rfl

/-- `StateSatisfies` clause for state negation. -/
@[simp, grind =]
theorem stateSatisfies_neg (M : CTL.KripkeStructure AP W) (w : W) (φ : StateFormula AP) :
    StateSatisfies M w φ.neg ↔ ¬ StateSatisfies M w φ := Iff.rfl

/-- `StateSatisfies` clause for state conjunction. -/
@[simp, grind =]
theorem stateSatisfies_and (M : CTL.KripkeStructure AP W) (w : W) (φ ψ : StateFormula AP) :
    StateSatisfies M w (φ.and ψ) ↔ StateSatisfies M w φ ∧ StateSatisfies M w ψ := Iff.rfl

/-- `StateSatisfies` clause for existential path quantification `E ψ`. -/
@[simp, grind =]
theorem stateSatisfies_existsPath (M : CTL.KripkeStructure AP W) (w : W) (ψ : PathFormula AP) :
    StateSatisfies M w (.existsPath ψ) ↔ ∃ π, M.IsPathFrom w π ∧ PathSatisfies M π ψ := Iff.rfl

/-- `PathSatisfies` clause for embedded state formulas. -/
@[simp, grind =]
theorem pathSatisfies_state (M : CTL.KripkeStructure AP W) (π : ℕ → W) (φ : StateFormula AP) :
    PathSatisfies M π (.state φ) ↔ StateSatisfies M (π 0) φ := Iff.rfl

/-- `PathSatisfies` clause for path negation. -/
@[simp, grind =]
theorem pathSatisfies_neg (M : CTL.KripkeStructure AP W) (π : ℕ → W) (ψ : PathFormula AP) :
    PathSatisfies M π ψ.neg ↔ ¬ PathSatisfies M π ψ := Iff.rfl

/-- `PathSatisfies` clause for path conjunction. -/
@[simp, grind =]
theorem pathSatisfies_and (M : CTL.KripkeStructure AP W) (π : ℕ → W) (ψ₁ ψ₂ : PathFormula AP) :
    PathSatisfies M π (ψ₁.and ψ₂) ↔ PathSatisfies M π ψ₁ ∧ PathSatisfies M π ψ₂ := Iff.rfl

/-- `PathSatisfies` clause for next-time `X ψ`. -/
@[simp, grind =]
theorem pathSatisfies_next (M : CTL.KripkeStructure AP W) (π : ℕ → W) (ψ : PathFormula AP) :
    PathSatisfies M π ψ.next ↔ PathSatisfies M (LTL.suffix π 1) ψ := Iff.rfl

/-- `PathSatisfies` clause for until `ψ₁ U ψ₂`. -/
@[simp, grind =]
theorem pathSatisfies_untilOp (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ₁ ψ₂ : PathFormula AP) :
    PathSatisfies M π (ψ₁.untilOp ψ₂) ↔
      ∃ i : ℕ, PathSatisfies M (LTL.suffix π i) ψ₂ ∧
        ∀ j < i, PathSatisfies M (LTL.suffix π j) ψ₁ := Iff.rfl

/-- Satisfaction clause for `StateFormula.top`. -/
@[simp, grind =]
theorem StateFormula.satisfies_top (M : CTL.KripkeStructure AP W) (w : W) :
    (StateFormula.top : StateFormula AP).Satisfies M w ↔ True := Iff.rfl

/-- Satisfaction clause for `StateFormula.bot`. -/
@[simp, grind =]
theorem StateFormula.satisfies_bot (M : CTL.KripkeStructure AP W) (w : W) :
    (StateFormula.bot : StateFormula AP).Satisfies M w ↔ False := Iff.rfl

/-- Satisfaction clause for `StateFormula.atom`. -/
@[simp, grind =]
theorem StateFormula.satisfies_atom (M : CTL.KripkeStructure AP W) (w : W) (p : AP) :
    (StateFormula.atom p).Satisfies M w ↔ M.val w p := Iff.rfl

/-- Satisfaction clause for `StateFormula.neg`. -/
@[simp, grind =]
theorem StateFormula.satisfies_neg (M : CTL.KripkeStructure AP W) (w : W) (φ : StateFormula AP) :
    φ.neg.Satisfies M w ↔ ¬ φ.Satisfies M w := Iff.rfl

/-- Satisfaction clause for `StateFormula.and`. -/
@[simp, grind =]
theorem StateFormula.satisfies_and (M : CTL.KripkeStructure AP W) (w : W)
    (φ ψ : StateFormula AP) :
    (φ.and ψ).Satisfies M w ↔ φ.Satisfies M w ∧ ψ.Satisfies M w := Iff.rfl

/-- Satisfaction clause for `StateFormula.existsPath`. -/
@[simp, grind =]
theorem StateFormula.satisfies_existsPath (M : CTL.KripkeStructure AP W) (w : W)
    (ψ : PathFormula AP) :
    (StateFormula.existsPath ψ).Satisfies M w ↔ ∃ π, M.IsPathFrom w π ∧ ψ.Satisfies M π :=
  Iff.rfl

/-- Satisfaction clause for `PathFormula.state`. -/
@[simp, grind =]
theorem PathFormula.satisfies_state (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (φ : StateFormula AP) :
    (PathFormula.state φ).Satisfies M π ↔ φ.Satisfies M (π 0) := Iff.rfl

/-- Satisfaction clause for `PathFormula.neg`. -/
@[simp, grind =]
theorem PathFormula.satisfies_neg (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ : PathFormula AP) :
    ψ.neg.Satisfies M π ↔ ¬ ψ.Satisfies M π := Iff.rfl

/-- Satisfaction clause for `PathFormula.and`. -/
@[simp, grind =]
theorem PathFormula.satisfies_and (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ₁ ψ₂ : PathFormula AP) :
    (ψ₁.and ψ₂).Satisfies M π ↔ ψ₁.Satisfies M π ∧ ψ₂.Satisfies M π := Iff.rfl

/-- Satisfaction clause for `PathFormula.next`. -/
@[simp, grind =]
theorem PathFormula.satisfies_next (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ : PathFormula AP) :
    ψ.next.Satisfies M π ↔ ψ.Satisfies M (LTL.suffix π 1) := Iff.rfl

/-- Satisfaction clause for `PathFormula.untilOp`. -/
@[simp, grind =]
theorem PathFormula.satisfies_untilOp (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ₁ ψ₂ : PathFormula AP) :
    (ψ₁.untilOp ψ₂).Satisfies M π ↔
      ∃ i : ℕ, ψ₂.Satisfies M (LTL.suffix π i) ∧ ∀ j < i, ψ₁.Satisfies M (LTL.suffix π j) :=
  Iff.rfl

/-- Satisfaction equivalence for derived state disjunction `StateFormula.or`. -/
@[simp, grind =]
theorem StateFormula.satisfies_or (M : CTL.KripkeStructure AP W) (w : W)
    (φ₁ φ₂ : StateFormula AP) :
    (φ₁.or φ₂).Satisfies M w ↔ φ₁.Satisfies M w ∨ φ₂.Satisfies M w := by
  simp only [or, StateFormula.Satisfies, stateSatisfies_neg, stateSatisfies_and]
  tauto

/-- Satisfaction equivalence for universal path quantification `StateFormula.forallPath`. -/
@[simp, grind =]
theorem StateFormula.satisfies_forallPath (M : CTL.KripkeStructure AP W) (w : W)
    (ψ : PathFormula AP) :
    (StateFormula.forallPath ψ).Satisfies M w ↔ ∀ π, M.IsPathFrom w π → ψ.Satisfies M π := by
  simp only [forallPath, StateFormula.Satisfies, PathFormula.Satisfies, stateSatisfies_neg,
    stateSatisfies_existsPath, pathSatisfies_neg, not_exists, not_and, not_not]

/-- Satisfaction equivalence for derived path disjunction `PathFormula.or`. -/
@[simp, grind =]
theorem PathFormula.satisfies_or (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ₁ ψ₂ : PathFormula AP) :
    (ψ₁.or ψ₂).Satisfies M π ↔ ψ₁.Satisfies M π ∨ ψ₂.Satisfies M π := by
  simp only [or, PathFormula.Satisfies, pathSatisfies_neg, pathSatisfies_and]
  tauto

/-- Satisfaction equivalence for the dual path release operator `PathFormula.release`. -/
@[simp, grind =]
theorem PathFormula.satisfies_release (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ₁ ψ₂ : PathFormula AP) :
    (ψ₁.release ψ₂).Satisfies M π ↔
      (∀ i : ℕ, ψ₂.Satisfies M (LTL.suffix π i)) ∨
        ∃ i : ℕ, ψ₁.Satisfies M (LTL.suffix π i) ∧
          ∀ j ≤ i, ψ₂.Satisfies M (LTL.suffix π j) := by
  simp only [release, PathFormula.Satisfies, pathSatisfies_neg, pathSatisfies_untilOp,
    not_exists, not_and, not_forall, not_not]
  constructor
  · intro h
    by_cases hall : ∀ i, PathSatisfies M (LTL.suffix π i) ψ₂
    · exact Or.inl hall
    · right
      classical
      have hex : ∃ i, ¬ PathSatisfies M (LTL.suffix π i) ψ₂ := by
        push Not at hall
        exact hall
      let m := Nat.find hex
      have hm : ¬ PathSatisfies M (LTL.suffix π m) ψ₂ := Nat.find_spec hex
      have hmin : ∀ j < m, PathSatisfies M (LTL.suffix π j) ψ₂ := fun j hj ↦
        by_contra fun hnj ↦ Nat.find_min hex hj hnj
      obtain ⟨k, hk, hψ₁k⟩ := h m hm
      exact ⟨k, hψ₁k, fun j hj ↦ hmin j (lt_of_le_of_lt hj hk)⟩
  · rintro (hall | ⟨k, hψ₁k, hψ₂⟩) i hi
    · exact False.elim (hi (hall i))
    · by_cases hlt : k < i
      · exact ⟨k, hlt, hψ₁k⟩
      · exact False.elim (hi (hψ₂ i (Nat.le_of_not_lt hlt)))

/-- Satisfaction equivalence for the globally operator `PathFormula.always`. -/
@[simp, grind =]
theorem PathFormula.satisfies_always (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ : PathFormula AP) :
    ψ.always.Satisfies M π ↔ ∀ i : ℕ, ψ.Satisfies M (LTL.suffix π i) := by
  rw [always, satisfies_release]
  simp [PathFormula.Satisfies]

/-- Satisfaction equivalence for the eventually operator `PathFormula.eventually`. -/
@[simp, grind =]
theorem PathFormula.satisfies_eventually (M : CTL.KripkeStructure AP W) (π : ℕ → W)
    (ψ : PathFormula AP) :
    ψ.eventually.Satisfies M π ↔ ∃ i : ℕ, ψ.Satisfies M (LTL.suffix π i) := by
  simp [eventually, PathFormula.Satisfies]

end CTLStarSemanticsLemmas

/-- Satisfiability of a `CTLStar.StateFormula`: existence of a pointed total Kripke structure
satisfying `φ`. -/
def StateFormula.Satisfiable {AP : Type u} (φ : StateFormula AP) : Prop :=
  ∃ (W : Type u) (M : CTL.KripkeStructure AP W) (w : W), φ.Satisfies M w

/-- Definitional expansion of `CTLStar.StateFormula.Satisfiable`. -/
lemma StateFormula.satisfiable_def {AP : Type u} (φ : StateFormula AP) :
    φ.Satisfiable =
      ∃ (W : Type u) (M : CTL.KripkeStructure AP W) (w : W), φ.Satisfies M w := by rfl

/-- Equivalence characterization of `CTLStar.StateFormula.Satisfiable`. -/
@[simp, grind =]
theorem StateFormula.satisfiable_iff {AP : Type u} {φ : StateFormula AP} :
    φ.Satisfiable ↔ ∃ (W : Type u) (M : CTL.KripkeStructure AP W) (w : W), φ.Satisfies M w :=
  Iff.rfl

/-- Canonical `CTL*` satisfiability decision language over `StateFormula ℕ`. -/
def CTLStarSat : Set (StateFormula ℕ) := {φ | φ.Satisfiable}

/-- Definitional expansion of `CTLStar.CTLStarSat`. -/
lemma ctlStarSat_def : CTLStarSat = {φ : StateFormula ℕ | φ.Satisfiable} := by rfl

/-- Membership characterization for `CTLStar.CTLStarSat`. -/
@[simp, grind =]
theorem mem_ctlStarSat_iff {φ : StateFormula ℕ} : φ ∈ CTLStarSat ↔ φ.Satisfiable := Iff.rfl

/-! #### Linear-Size Prefix Binary Encoding for `CTLStar.StateFormula ℕ` -/

private def stTokTop : List Bool := [false, false, false, false, false]

private def stTokBot : List Bool := [false, false, false, false, true]

private def stTokNeg : List Bool := [false, false, false, true, false]

private def stTokAnd : List Bool := [false, false, false, true, true]

private def stTokExistsPath : List Bool := [false, false, true, false, false]

private def pfTokState : List Bool := [false, false, true, false, true]

private def pfTokNeg : List Bool := [false, false, true, true, false]

private def pfTokAnd : List Bool := [false, false, true, true, true]

private def pfTokNext : List Bool := [false, true, false, false, false]

private def pfTokUntil : List Bool := [false, true, false, false, true]

mutual
  /-- Flat prefix-order token sequence representing a `CTLStar.StateFormula ℕ`. Each operator
  emits a distinct 5-bit `[false, ...]` token, and `atom i` emits
  `[true :: encodeBinaryNat i]`. -/
  def toStateTokens : StateFormula ℕ → List (List Bool)
    | .top => [stTokTop]
    | .bot => [stTokBot]
    | .atom i => [true :: Computability.encodeBinaryNat i]
    | .neg φ => stTokNeg :: toStateTokens φ
    | .and φ ψ => stTokAnd :: (toStateTokens φ ++ toStateTokens ψ)
    | .existsPath ψ => stTokExistsPath :: toPathTokens ψ

  /-- Flat prefix-order token sequence representing a `CTLStar.PathFormula ℕ`. -/
  def toPathTokens : PathFormula ℕ → List (List Bool)
    | .state φ => pfTokState :: toStateTokens φ
    | .neg ψ => pfTokNeg :: toPathTokens ψ
    | .and ψ₁ ψ₂ => pfTokAnd :: (toPathTokens ψ₁ ++ toPathTokens ψ₂)
    | .next ψ => pfTokNext :: toPathTokens ψ
    | .untilOp ψ₁ ψ₂ => pfTokUntil :: (toPathTokens ψ₁ ++ toPathTokens ψ₂)
end

/-- Token sequence for `StateFormula.top`. -/
@[simp, grind =] theorem toStateTokens_top :
    toStateTokens StateFormula.top = [[false, false, false, false, false]] := by rfl

/-- Token sequence for `StateFormula.bot`. -/
@[simp, grind =] theorem toStateTokens_bot :
    toStateTokens StateFormula.bot = [[false, false, false, false, true]] := by rfl

/-- Token sequence for `StateFormula.atom`. -/
@[simp, grind =] theorem toStateTokens_atom (i : ℕ) :
    toStateTokens (StateFormula.atom i) = [true :: Computability.encodeBinaryNat i] := by rfl

/-- Token sequence for `StateFormula.neg`. -/
@[simp, grind =] theorem toStateTokens_neg (φ : StateFormula ℕ) :
    toStateTokens φ.neg = [false, false, false, true, false] :: toStateTokens φ := by rfl

/-- Token sequence for `StateFormula.and`. -/
@[simp, grind =] theorem toStateTokens_and (φ ψ : StateFormula ℕ) :
    toStateTokens (φ.and ψ) =
      [false, false, false, true, true] :: (toStateTokens φ ++ toStateTokens ψ) := by rfl

/-- Token sequence for `StateFormula.existsPath`. -/
@[simp, grind =] theorem toStateTokens_existsPath (ψ : PathFormula ℕ) :
    toStateTokens (.existsPath ψ) =
      [false, false, true, false, false] :: toPathTokens ψ := by rfl

/-- Token sequence for `PathFormula.state`. -/
@[simp, grind =] theorem toPathTokens_state (φ : StateFormula ℕ) :
    toPathTokens (.state φ) =
      [false, false, true, false, true] :: toStateTokens φ := by rfl

/-- Token sequence for `PathFormula.neg`. -/
@[simp, grind =] theorem toPathTokens_neg (ψ : PathFormula ℕ) :
    toPathTokens ψ.neg = [false, false, true, true, false] :: toPathTokens ψ := by rfl

/-- Token sequence for `PathFormula.and`. -/
@[simp, grind =] theorem toPathTokens_and (ψ₁ ψ₂ : PathFormula ℕ) :
    toPathTokens (ψ₁.and ψ₂) =
      [false, false, true, true, true] :: (toPathTokens ψ₁ ++ toPathTokens ψ₂) := by rfl

/-- Token sequence for `PathFormula.next`. -/
@[simp, grind =] theorem toPathTokens_next (ψ : PathFormula ℕ) :
    toPathTokens ψ.next = [false, true, false, false, false] :: toPathTokens ψ := by rfl

/-- Token sequence for `PathFormula.untilOp`. -/
@[simp, grind =] theorem toPathTokens_untilOp (ψ₁ ψ₂ : PathFormula ℕ) :
    toPathTokens (ψ₁.untilOp ψ₂) =
      [false, true, false, false, true] :: (toPathTokens ψ₁ ++ toPathTokens ψ₂) := by rfl

mutual
  private def parseStateTokensAux :
      ℕ → List (List Bool) → Option (StateFormula ℕ × List (List Bool))
    | 0, _ => none
    | _ + 1, [] => none
    | n + 1, tok :: rest =>
      match tok with
      | true :: bs => some (.atom (decodeBinaryNat bs), rest)
      | [false, false, false, false, false] => some (.top, rest)
      | [false, false, false, false, true] => some (.bot, rest)
      | [false, false, false, true, false] =>
        (parseStateTokensAux n rest).map fun (φ, r) ↦ (.neg φ, r)
      | [false, false, false, true, true] =>
        (parseStateTokensAux n rest).bind fun (φ, r₁) ↦
          (parseStateTokensAux n r₁).map fun (ψ, r₂) ↦ (.and φ ψ, r₂)
      | [false, false, true, false, false] =>
        (parsePathTokensAux n rest).map fun (ψ, r) ↦ (.existsPath ψ, r)
      | _ => none

  private def parsePathTokensAux :
      ℕ → List (List Bool) → Option (PathFormula ℕ × List (List Bool))
    | 0, _ => none
    | _ + 1, [] => none
    | n + 1, tok :: rest =>
      match tok with
      | [false, false, true, false, true] =>
        (parseStateTokensAux n rest).map fun (φ, r) ↦ (.state φ, r)
      | [false, false, true, true, false] =>
        (parsePathTokensAux n rest).map fun (ψ, r) ↦ (.neg ψ, r)
      | [false, false, true, true, true] =>
        (parsePathTokensAux n rest).bind fun (ψ₁, r₁) ↦
          (parsePathTokensAux n r₁).map fun (ψ₂, r₂) ↦ (.and ψ₁ ψ₂, r₂)
      | [false, true, false, false, false] =>
        (parsePathTokensAux n rest).map fun (ψ, r) ↦ (.next ψ, r)
      | [false, true, false, false, true] =>
        (parsePathTokensAux n rest).bind fun (ψ₁, r₁) ↦
          (parsePathTokensAux n r₁).map fun (ψ₂, r₂) ↦ (.untilOp ψ₁ ψ₂, r₂)
      | _ => none
end

/-- Prefix decoder for `CTLStar.toStateTokens`. -/
def parseStateTokens (toks : List (List Bool)) : Option (StateFormula ℕ × List (List Bool)) :=
  parseStateTokensAux toks.length toks

/-- Prefix decoder for `CTLStar.toPathTokens`. -/
def parsePathTokens (toks : List (List Bool)) : Option (PathFormula ℕ × List (List Bool)) :=
  parsePathTokensAux toks.length toks

private lemma parseTokensAux_toTokens_append_mutual :
    (∀ (φ : StateFormula ℕ) (n : ℕ) (rest : List (List Bool)),
      (toStateTokens φ).length ≤ n →
        parseStateTokensAux n (toStateTokens φ ++ rest) = some (φ, rest)) ∧
    (∀ (ψ : PathFormula ℕ) (n : ℕ) (rest : List (List Bool)),
      (toPathTokens ψ).length ≤ n →
        parsePathTokensAux n (toPathTokens ψ ++ rest) = some (ψ, rest)) := by
  have hmut : ∀ (n : ℕ),
      (∀ (φ : StateFormula ℕ) (rest : List (List Bool)), (toStateTokens φ).length ≤ n →
        parseStateTokensAux n (toStateTokens φ ++ rest) = some (φ, rest)) ∧
      (∀ (ψ : PathFormula ℕ) (rest : List (List Bool)), (toPathTokens ψ).length ≤ n →
        parsePathTokensAux n (toPathTokens ψ ++ rest) = some (ψ, rest)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun φ _ hn ↦ ?_, fun ψ _ hn ↦ ?_⟩
      · cases φ <;> simp at hn
      · cases ψ <;> simp at hn
    | succ k ih =>
      obtain ⟨ihS, ihP⟩ := ih
      refine ⟨fun φ rest hn ↦ ?_, fun ψ rest hn ↦ ?_⟩
      · cases φ with
        | top => simp [parseStateTokensAux]
        | bot => simp [parseStateTokensAux]
        | atom i => simp [parseStateTokensAux, decodeBinaryNat_encodeBinaryNat]
        | neg φ =>
          simp only [toStateTokens_neg, List.length_cons] at hn
          simp [parseStateTokensAux, ihS φ rest (by omega)]
        | and φ ψ =>
          simp only [toStateTokens_and, List.length_cons, List.length_append] at hn
          simp only [toStateTokens_and, List.cons_append, List.append_assoc, parseStateTokensAux]
          rw [ihS φ (toStateTokens ψ ++ rest) (by omega), Option.bind_some,
            ihS ψ rest (by omega)]
          rfl
        | existsPath ψ =>
          simp only [toStateTokens_existsPath, List.length_cons] at hn
          simp [parseStateTokensAux, ihP ψ rest (by omega)]
      · cases ψ with
        | state φ =>
          simp only [toPathTokens_state, List.length_cons] at hn
          simp [parsePathTokensAux, ihS φ rest (by omega)]
        | neg ψ =>
          simp only [toPathTokens_neg, List.length_cons] at hn
          simp [parsePathTokensAux, ihP ψ rest (by omega)]
        | and ψ₁ ψ₂ =>
          simp only [toPathTokens_and, List.length_cons, List.length_append] at hn
          simp only [toPathTokens_and, List.cons_append, List.append_assoc, parsePathTokensAux]
          rw [ihP ψ₁ (toPathTokens ψ₂ ++ rest) (by omega), Option.bind_some,
            ihP ψ₂ rest (by omega)]
          rfl
        | next ψ =>
          simp only [toPathTokens_next, List.length_cons] at hn
          simp [parsePathTokensAux, ihP ψ rest (by omega)]
        | untilOp ψ₁ ψ₂ =>
          simp only [toPathTokens_untilOp, List.length_cons, List.length_append] at hn
          simp only [toPathTokens_untilOp, List.cons_append, List.append_assoc,
            parsePathTokensAux]
          rw [ihP ψ₁ (toPathTokens ψ₂ ++ rest) (by omega), Option.bind_some,
            ihP ψ₂ rest (by omega)]
          rfl
  exact ⟨fun φ n rest hn ↦ (hmut n).1 φ rest hn, fun ψ n rest hn ↦ (hmut n).2 ψ rest hn⟩

/-- Prefix-decoding correctness for `CTLStar.parseStateTokens` on `CTLStar.toStateTokens`. -/
@[simp]
theorem parseStateTokens_toStateTokens_append (φ : StateFormula ℕ) (rest : List (List Bool)) :
    parseStateTokens (toStateTokens φ ++ rest) = some (φ, rest) :=
  parseTokensAux_toTokens_append_mutual.1 φ _ rest (by simp)

/-- Prefix-decoding correctness for `CTLStar.parsePathTokens` on `CTLStar.toPathTokens`. -/
@[simp]
theorem parsePathTokens_toPathTokens_append (ψ : PathFormula ℕ) (rest : List (List Bool)) :
    parsePathTokens (toPathTokens ψ ++ rest) = some (ψ, rest) :=
  parseTokensAux_toTokens_append_mutual.2 ψ _ rest (by simp)

/-- Full decoding of `CTLStar.parseStateTokens` on `CTLStar.toStateTokens φ`. -/
@[simp]
theorem parseStateTokens_toStateTokens (φ : StateFormula ℕ) :
    parseStateTokens (toStateTokens φ) = some (φ, []) := by
  simpa using parseStateTokens_toStateTokens_append φ []

/-- Full decoding of `CTLStar.parsePathTokens` on `CTLStar.toPathTokens ψ`. -/
@[simp]
theorem parsePathTokens_toPathTokens (ψ : PathFormula ℕ) :
    parsePathTokens (toPathTokens ψ) = some (ψ, []) := by
  simpa using parsePathTokens_toPathTokens_append ψ []

/-- Injectivity of `CTLStar.toStateTokens`. -/
theorem toStateTokens_injective : Function.Injective toStateTokens := by
  intro φ₁ φ₂ h
  have hdec := congrArg parseStateTokens h
  simpa using hdec

/-- Injectivity of `CTLStar.toPathTokens`. -/
theorem toPathTokens_injective : Function.Injective toPathTokens := by
  intro ψ₁ ψ₂ h
  have hdec := congrArg parsePathTokens h
  simpa using hdec

/-- Linear-size prefix-free binary encoding of `CTLStar.StateFormula ℕ` via a single outer
`Computability.encodeBitChunks` applied to `CTLStar.toStateTokens`. -/
def encodeCTLStar (φ : StateFormula ℕ) : List Bool :=
  Computability.encodeBitChunks (toStateTokens φ)

/-- Definitional expansion of `CTLStar.encodeCTLStar`. -/
lemma encodeCTLStar_def :
    encodeCTLStar = fun φ : StateFormula ℕ ↦ Computability.encodeBitChunks (toStateTokens φ) := by
  rfl

/-- Applied evaluation formula for `CTLStar.encodeCTLStar`. -/
@[simp, grind =]
theorem encodeCTLStar_apply (φ : StateFormula ℕ) :
    encodeCTLStar φ = Computability.encodeBitChunks (toStateTokens φ) := by rfl

/-- Injectivity of the linear-size binary `CTL*` encoding `CTLStar.encodeCTLStar`. -/
theorem encodeCTLStar_injective : Function.Injective encodeCTLStar := by
  intro _ _ h
  exact toStateTokens_injective (Computability.encodeBitChunks_injective h)

end CTLStar

/-! ### Part 3: Canonical `CTL → CTL*` Embedding, Base Satisfiability, and Totality Sharpness -/

namespace CTL

namespace Formula

variable {AP : Type u} {W : Type w}

/-- Canonical syntactic embedding of `CTL.Formula AP` into `CTLStar.StateFormula AP`. -/
def toCTLStar : Formula AP → CTLStar.StateFormula AP
  | .top => .top
  | .bot => .bot
  | .atom p => .atom p
  | .neg φ => .neg φ.toCTLStar
  | .and φ ψ => .and φ.toCTLStar ψ.toCTLStar
  | .or φ ψ => φ.toCTLStar.or ψ.toCTLStar
  | .ex φ => .existsPath (.next (.state φ.toCTLStar))
  | .ax φ => .forallPath (.next (.state φ.toCTLStar))
  | .eu φ ψ => .existsPath (.untilOp (.state φ.toCTLStar) (.state ψ.toCTLStar))
  | .au φ ψ => .forallPath (.untilOp (.state φ.toCTLStar) (.state ψ.toCTLStar))
  | .er φ ψ => .existsPath (.release (.state φ.toCTLStar) (.state ψ.toCTLStar))
  | .ar φ ψ => .forallPath (.release (.state φ.toCTLStar) (.state ψ.toCTLStar))

/-- Definitional expansion of `CTL.Formula.toCTLStar`. -/
lemma toCTLStar_def (φ : Formula AP) :
    φ.toCTLStar = match φ with
      | .top => .top
      | .bot => .bot
      | .atom p => .atom p
      | .neg ψ => .neg ψ.toCTLStar
      | .and ψ χ => .and ψ.toCTLStar χ.toCTLStar
      | .or ψ χ => ψ.toCTLStar.or χ.toCTLStar
      | .ex ψ => .existsPath (.next (.state ψ.toCTLStar))
      | .ax ψ => .forallPath (.next (.state ψ.toCTLStar))
      | .eu ψ χ => .existsPath (.untilOp (.state ψ.toCTLStar) (.state χ.toCTLStar))
      | .au ψ χ => .forallPath (.untilOp (.state ψ.toCTLStar) (.state χ.toCTLStar))
      | .er ψ χ => .existsPath (.release (.state ψ.toCTLStar) (.state χ.toCTLStar))
      | .ar ψ χ => .forallPath (.release (.state ψ.toCTLStar) (.state χ.toCTLStar)) := by
  cases φ <;> rfl

/-- Embedding clause for `Formula.top`. -/
@[simp, grind =] theorem toCTLStar_top : (Formula.top : Formula AP).toCTLStar = .top := by rfl

/-- Embedding clause for `Formula.bot`. -/
@[simp, grind =] theorem toCTLStar_bot : (Formula.bot : Formula AP).toCTLStar = .bot := by rfl

/-- Embedding clause for `Formula.atom`. -/
@[simp, grind =] theorem toCTLStar_atom (p : AP) :
    (Formula.atom p).toCTLStar = .atom p := by rfl

/-- Embedding clause for `Formula.neg`. -/
@[simp, grind =] theorem toCTLStar_neg (φ : Formula AP) :
    φ.neg.toCTLStar = .neg φ.toCTLStar := by rfl

/-- Embedding clause for `Formula.and`. -/
@[simp, grind =] theorem toCTLStar_and (φ ψ : Formula AP) :
    (φ.and ψ).toCTLStar = .and φ.toCTLStar ψ.toCTLStar := by rfl

/-- Embedding clause for `Formula.or`. -/
@[simp, grind =] theorem toCTLStar_or (φ ψ : Formula AP) :
    (φ.or ψ).toCTLStar = φ.toCTLStar.or ψ.toCTLStar := by rfl

/-- Embedding clause for `Formula.ex`. -/
@[simp, grind =] theorem toCTLStar_ex (φ : Formula AP) :
    φ.ex.toCTLStar = .existsPath (.next (.state φ.toCTLStar)) := by rfl

/-- Embedding clause for `Formula.ax`. -/
@[simp, grind =] theorem toCTLStar_ax (φ : Formula AP) :
    φ.ax.toCTLStar = .forallPath (.next (.state φ.toCTLStar)) := by rfl

/-- Embedding clause for `Formula.eu`. -/
@[simp, grind =] theorem toCTLStar_eu (φ ψ : Formula AP) :
    (φ.eu ψ).toCTLStar =
      .existsPath (.untilOp (.state φ.toCTLStar) (.state ψ.toCTLStar)) := by rfl

/-- Embedding clause for `Formula.au`. -/
@[simp, grind =] theorem toCTLStar_au (φ ψ : Formula AP) :
    (φ.au ψ).toCTLStar =
      .forallPath (.untilOp (.state φ.toCTLStar) (.state ψ.toCTLStar)) := by rfl

/-- Embedding clause for `Formula.er`. -/
@[simp, grind =] theorem toCTLStar_er (φ ψ : Formula AP) :
    (φ.er ψ).toCTLStar =
      .existsPath (.release (.state φ.toCTLStar) (.state ψ.toCTLStar)) := by rfl

/-- Embedding clause for `Formula.ar`. -/
@[simp, grind =] theorem toCTLStar_ar (φ ψ : Formula AP) :
    (φ.ar ψ).toCTLStar =
      .forallPath (.release (.state φ.toCTLStar) (.state ψ.toCTLStar)) := by rfl

/-- Exact semantic preservation of the canonical `CTL → CTL*` embedding over every total
Kripke structure. -/
theorem satisfies_toCTLStar_iff (M : KripkeStructure AP W) (w : W) (φ : Formula AP) :
    φ.toCTLStar.Satisfies M w ↔ φ.Satisfies M w := by
  induction φ generalizing w with
  | top => simp
  | bot => simp
  | atom p => simp
  | neg φ ih => simp [ih w]
  | and φ ψ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | or φ ψ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | ex φ ih =>
    simp only [toCTLStar_ex, CTLStar.StateFormula.satisfies_existsPath,
      CTLStar.PathFormula.satisfies_next, CTLStar.PathFormula.satisfies_state,
      LTL.suffix_apply, Nat.zero_add, satisfies_ex]
    constructor
    · rintro ⟨π, ⟨h0, hpath⟩, hsat⟩
      refine ⟨π 1, ?_, (ih (π 1)).mp hsat⟩
      simpa [h0] using hpath 0
    · rintro ⟨v, hv, hsat⟩
      obtain ⟨π', hπ'⟩ := M.exists_pathFrom v
      refine ⟨LTL.concat [w] π', M.isPathFrom_concat_cons (by simpa [hπ'.1] using hv) hπ'.2, ?_⟩
      simpa [LTL.concat_cons_succ, LTL.concat_nil, hπ'.1] using (ih v).mpr hsat
  | ax φ ih =>
    simp only [toCTLStar_ax, CTLStar.StateFormula.satisfies_forallPath,
      CTLStar.PathFormula.satisfies_next, CTLStar.PathFormula.satisfies_state,
      LTL.suffix_apply, Nat.zero_add, satisfies_ax]
    constructor
    · intro h v hv
      obtain ⟨π', hπ'⟩ := M.exists_pathFrom v
      have hsat := h (LTL.concat [w] π')
        (M.isPathFrom_concat_cons (by simpa [hπ'.1] using hv) hπ'.2)
      simp only [LTL.concat_cons_succ, LTL.concat_nil, hπ'.1] at hsat
      exact (ih v).mp hsat
    · intro h π ⟨h0, hpath⟩
      have hrel : (w, π 1) ∈ M.rel := by simpa [h0] using hpath 0
      exact (ih (π 1)).mpr (h (π 1) hrel)
  | eu φ ψ ih₁ ih₂ =>
    simp only [toCTLStar_eu, CTLStar.StateFormula.satisfies_existsPath,
      CTLStar.PathFormula.satisfies_untilOp, CTLStar.PathFormula.satisfies_state,
      LTL.suffix_apply, Nat.zero_add, satisfies_eu]
    refine exists_congr fun π ↦ and_congr_right fun _ ↦
      exists_congr fun i ↦ and_congr (ih₂ (π i)) (forall₂_congr fun j _ ↦ ih₁ (π j))
  | au φ ψ ih₁ ih₂ =>
    simp only [toCTLStar_au, CTLStar.StateFormula.satisfies_forallPath,
      CTLStar.PathFormula.satisfies_untilOp, CTLStar.PathFormula.satisfies_state,
      LTL.suffix_apply, Nat.zero_add, satisfies_au]
    refine forall₂_congr fun π _ ↦
      exists_congr fun i ↦ and_congr (ih₂ (π i)) (forall₂_congr fun j _ ↦ ih₁ (π j))
  | er φ ψ ih₁ ih₂ =>
    simp only [toCTLStar_er, CTLStar.StateFormula.satisfies_existsPath,
      CTLStar.PathFormula.satisfies_release, CTLStar.PathFormula.satisfies_state,
      LTL.suffix_apply, Nat.zero_add, satisfies_er]
    refine exists_congr fun π ↦ and_congr_right fun _ ↦ or_congr
      (forall_congr' fun i ↦ ih₂ (π i))
      (exists_congr fun i ↦ and_congr (ih₁ (π i)) (forall₂_congr fun j _ ↦ ih₂ (π j)))
  | ar φ ψ ih₁ ih₂ =>
    simp only [toCTLStar_ar, CTLStar.StateFormula.satisfies_forallPath,
      CTLStar.PathFormula.satisfies_release, CTLStar.PathFormula.satisfies_state,
      LTL.suffix_apply, Nat.zero_add, satisfies_ar]
    refine forall₂_congr fun π _ ↦ or_congr
      (forall_congr' fun i ↦ ih₂ (π i))
      (exists_congr fun i ↦ and_congr (ih₁ (π i)) (forall₂_congr fun j _ ↦ ih₂ (π j)))

/-- Exact satisfiability preservation along `CTL.Formula.toCTLStar`. -/
theorem satisfiable_toCTLStar_iff (φ : Formula AP) : φ.toCTLStar.Satisfiable ↔ φ.Satisfiable := by
  simp only [CTLStar.StateFormula.satisfiable_iff, satisfiable_iff, satisfies_toCTLStar_iff]

end Formula

/-- Unmarked base satisfiability and unsatisfiability witnesses for `CTL`: `EX ⊤` is satisfiable,
whereas `p₀ ∧ ¬ p₀` is unsatisfiable. -/
theorem exists_ex_top_satisfiable :
    (Formula.ex (.top : Formula ℕ)).Satisfiable ∧
      ¬ (Formula.and (.atom 0) (.neg (.atom 0))).Satisfiable := by
  refine ⟨?_, ?_⟩
  · let M : KripkeStructure ℕ Unit := ⟨Set.univ, fun _ ↦ ⟨(), Set.mem_univ _⟩, fun _ ↦ Set.univ⟩
    exact ⟨Unit, M, (), (), Set.mem_univ _, trivial⟩
  · rintro ⟨W, M, w, h1, h2⟩
    exact h2 h1

/-- Unmarked totality-sharpness witness on the 1-world dead-end frame `(Unit, ∅)`: no infinite
transition path exists, no successor witnesses `EX ⊤`, and `AX ⊥` holds vacuously even though `⊥`
fails. -/
theorem exists_nonTotal_deadEnd_fails_ex_top :
    let R : SetRel Unit Unit := ∅
    (¬ ∃ π : ℕ → Unit, ∀ n : ℕ, (π n, π (n + 1)) ∈ R) ∧
      (¬ ∃ v : Unit, ((), v) ∈ R) ∧
      (∀ v : Unit, ((), v) ∈ R → False) :=
  ⟨fun ⟨_, hπ⟩ ↦ hπ 0, fun ⟨_, hv⟩ ↦ hv, fun _ hv ↦ hv⟩

/-- In contrast to dead-end non-total frames, `AX ⊥` is unsatisfiable over every total
`KripkeStructure`. -/
theorem not_satisfiable_ax_bot : ¬ (Formula.ax (.bot : Formula ℕ)).Satisfiable := by
  rintro ⟨W, M, w, hax⟩
  obtain ⟨v, hv⟩ := M.total w
  exact (Formula.satisfies_bot M v).mp (hax v hv)

end CTL
