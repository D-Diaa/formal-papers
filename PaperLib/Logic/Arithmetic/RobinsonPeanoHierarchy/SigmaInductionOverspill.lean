module

public import Mathlib.Data.Set.Defs

import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Robinson's `Q`, the Bounded Arithmetic Hierarchy, Induction–Collection, and Overspill

Foundational model theory and proof-theoretic hierarchy of first-order arithmetic in
`{0, 1, +, *, ≤}` (with successor `S x = x + 1`) under standard Lean axioms:
- Syntax (`ArithTerm`, `ArithFormula`) and Kleene–Mostowski ranks (`sigmaRank`, `piRank`,
  `arithHierarchyRank`, `IsDelta0`, `IsSigma`, `IsPi`).
- Robinson's `Q` (`IsRobinsonQ`), `PA⁻` (`IsOrderedArithmetic`) over canonical
  `[Zero M] [One M] [Add M] [Mul M] [LE M]` carriers, initial end-extension `numeral : ℕ → M`,
  `Δ₀`/`Σ₁`/`Π₁` absoluteness, and `Σ₁`-completeness of `Q`.
- `IΣₙ`, `IΠₙ`, `LΣₙ`, `BΣₙ` (`SatisfiesISigma`, `SatisfiesIPi`, `SatisfiesLSigma`,
  `SatisfiesBSigma`), `IΣₙ ↔ IΠₙ ↔ LΣₙ`, and Parsons–Paris–Kirby `IΣ_{n+1} ⇒ BΣ_{n+1} ⇒ IΣₙ`.
- Proper cuts (`IsProperCut`, `standardCut`), Robinson's overspill and underspill
  (`robinsonOverspill_nonstandardCut`, `robinsonUnderspill_nonstandardCut`).
- Hyperfilter ultrapower `NonstandardNat`, Łoś's theorem (`los_theorem_nonstandardNat`),
  elementary equivalence with `ℕ`, full `IΣₙ`/`BΣₙ`, proper standard cut (`nonstandardOmega`),
  and concrete non-vacuity witnesses.
-/

universe u v

namespace Logic.ArithmeticCodingDenumerable

public section

/-! ## Section 1: First-Order Arithmetic Syntax and Hierarchy Ranks -/

/-- First-order terms in `{0, S, +, *}` with de Bruijn `ℕ`-indexed variables. -/
inductive ArithTerm : Type where
  /-- Variable of de Bruijn index `n`. -/
  | var : ℕ → ArithTerm
  /-- Constant `0`. -/
  | zero : ArithTerm
  /-- Successor `S`. -/
  | succ : ArithTerm → ArithTerm
  /-- Addition `+`. -/
  | add : ArithTerm → ArithTerm → ArithTerm
  /-- Multiplication `*`. -/
  | mul : ArithTerm → ArithTerm → ArithTerm

/-- First-order formulas in `{0, S, +, *, ≤}` with de Bruijn variables and bounded
quantifiers `bAll` (`∀ v₀ ≤ t, φ`) and `bEx` (`∃ v₀ ≤ t, φ`). -/
inductive ArithFormula : Type where
  /-- Equality `t₁ = t₂`. -/
  | eq : ArithTerm → ArithTerm → ArithFormula
  /-- Inequality `t₁ ≤ t₂`. -/
  | le : ArithTerm → ArithTerm → ArithFormula
  /-- Negation `¬ φ`. -/
  | neg : ArithFormula → ArithFormula
  /-- Conjunction `φ ∧ ψ`. -/
  | conj : ArithFormula → ArithFormula → ArithFormula
  /-- Disjunction `φ ∨ ψ`. -/
  | disj : ArithFormula → ArithFormula → ArithFormula
  /-- Implication `φ → ψ`. -/
  | imp : ArithFormula → ArithFormula → ArithFormula
  /-- Bounded universal quantifier `∀ v₀ ≤ t, φ`. -/
  | bAll : ArithTerm → ArithFormula → ArithFormula
  /-- Bounded existential quantifier `∃ v₀ ≤ t, φ`. -/
  | bEx : ArithTerm → ArithFormula → ArithFormula
  /-- Unbounded universal quantifier `∀ v₀, φ`. -/
  | all : ArithFormula → ArithFormula
  /-- Unbounded existential quantifier `∃ v₀, φ`. -/
  | ex : ArithFormula → ArithFormula

private def rankPair : ArithFormula → ℕ × ℕ
  | .eq _ _ | .le _ _ => (0, 0)
  | .neg φ => let (s, p) := rankPair φ; (p, s)
  | .conj φ ψ | .disj φ ψ =>
      let (s₁, p₁) := rankPair φ; let (s₂, p₂) := rankPair ψ; (max s₁ s₂, max p₁ p₂)
  | .imp φ ψ =>
      let (s₁, p₁) := rankPair φ; let (s₂, p₂) := rankPair ψ; (max p₁ s₂, max s₁ p₂)
  | .bEx _ φ => let (s, _) := rankPair φ; (s, if s = 0 then 0 else s + 1)
  | .bAll _ φ => let (_, p) := rankPair φ; (if p = 0 then 0 else p + 1, p)
  | .ex φ => let (s, _) := rankPair φ; (max 1 s, max 1 s + 1)
  | .all φ => let (_, p) := rankPair φ; (max 1 p + 1, max 1 p)

/-- Syntactic `Σ`-rank in the Kleene–Mostowski bounded-quantifier hierarchy. -/
def sigmaRank (φ : ArithFormula) : ℕ := (rankPair φ).1
/-- Syntactic `Π`-rank in the Kleene–Mostowski bounded-quantifier hierarchy. -/
def piRank (φ : ArithFormula) : ℕ := (rankPair φ).2
/-- Arithmetic hierarchy rank `min (sigmaRank φ) (piRank φ)`. -/
def arithHierarchyRank (φ : ArithFormula) : ℕ := min (sigmaRank φ) (piRank φ)
/-- A formula is `Δ₀` (bounded) if `sigmaRank φ = 0`. -/
def IsDelta0 (φ : ArithFormula) : Prop := sigmaRank φ = 0
/-- A formula is syntactically `Σₙ` if `sigmaRank φ ≤ n`. -/
def IsSigma (n : ℕ) (φ : ArithFormula) : Prop := sigmaRank φ ≤ n
/-- A formula is syntactically `Πₙ` if `piRank φ ≤ n`. -/
def IsPi (n : ℕ) (φ : ArithFormula) : Prop := piRank φ ≤ n

section RankSimp
variable (φ ψ : ArithFormula) (t s : ArithTerm)
theorem arithHierarchyRank_def : arithHierarchyRank φ = min (sigmaRank φ) (piRank φ) := by rfl
@[simp] theorem isDelta0_iff : IsDelta0 φ ↔ sigmaRank φ = 0 := Iff.rfl
@[simp] theorem isSigma_iff (n : ℕ) : IsSigma n φ ↔ sigmaRank φ ≤ n := Iff.rfl
@[simp] theorem isPi_iff (n : ℕ) : IsPi n φ ↔ piRank φ ≤ n := Iff.rfl
@[simp] theorem sigmaRank_eq : sigmaRank (.eq t s) = 0 := by rfl
@[simp] theorem piRank_eq : piRank (.eq t s) = 0 := by rfl
@[simp] theorem sigmaRank_le : sigmaRank (.le t s) = 0 := by rfl
@[simp] theorem piRank_le : piRank (.le t s) = 0 := by rfl
@[simp] theorem sigmaRank_neg : sigmaRank (.neg φ) = piRank φ := by rfl
@[simp] theorem piRank_neg : piRank (.neg φ) = sigmaRank φ := by rfl
@[simp] theorem sigmaRank_conj : sigmaRank (.conj φ ψ) = max (sigmaRank φ) (sigmaRank ψ) := by rfl
@[simp] theorem piRank_conj : piRank (.conj φ ψ) = max (piRank φ) (piRank ψ) := by rfl
@[simp] theorem sigmaRank_disj : sigmaRank (.disj φ ψ) = max (sigmaRank φ) (sigmaRank ψ) := by rfl
@[simp] theorem piRank_disj : piRank (.disj φ ψ) = max (piRank φ) (piRank ψ) := by rfl
@[simp] theorem sigmaRank_imp : sigmaRank (.imp φ ψ) = max (piRank φ) (sigmaRank ψ) := by rfl
@[simp] theorem piRank_imp : piRank (.imp φ ψ) = max (sigmaRank φ) (piRank ψ) := by rfl
@[simp] theorem sigmaRank_bEx : sigmaRank (.bEx t φ) = sigmaRank φ := by rfl
@[simp] theorem piRank_bEx : piRank (.bEx t φ) = if sigmaRank φ = 0 then 0 else sigmaRank φ + 1 :=
  by rfl
@[simp] theorem sigmaRank_bAll : sigmaRank (.bAll t φ) = if piRank φ = 0 then 0 else piRank φ + 1 :=
  by rfl
@[simp] theorem piRank_bAll : piRank (.bAll t φ) = piRank φ := by rfl
@[simp] theorem sigmaRank_ex : sigmaRank (.ex φ) = max 1 (sigmaRank φ) := by rfl
@[simp] theorem piRank_ex : piRank (.ex φ) = max 1 (sigmaRank φ) + 1 := by rfl
@[simp] theorem sigmaRank_all : sigmaRank (.all φ) = max 1 (piRank φ) + 1 := by rfl
@[simp] theorem piRank_all : piRank (.all φ) = max 1 (piRank φ) := by rfl
private theorem rankPair_bounds : sigmaRank φ ≤ piRank φ + 1 ∧ piRank φ ≤ sigmaRank φ + 1 := by
  induction φ with
  | eq _ _ | le _ _ => simp | neg _ ih => exact ⟨ih.2, ih.1⟩
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp; omega
  | bEx _ _ _ | bAll _ _ _ => simp; split_ifs <;> omega
  | ex _ _ | all _ _ => simp; omega
/-- Syntactic `Σ`-rank is bounded by `Π`-rank plus one. -/
theorem sigmaRank_le_piRank_succ : sigmaRank φ ≤ piRank φ + 1 := (rankPair_bounds φ).1
/-- Syntactic `Π`-rank is bounded by `Σ`-rank plus one. -/
theorem piRank_le_sigmaRank_succ : piRank φ ≤ sigmaRank φ + 1 := (rankPair_bounds φ).2
/-- A formula has `Σ`-rank `0` iff it has `Π`-rank `0`. -/
theorem sigmaRank_eq_zero_iff_piRank_eq_zero : sigmaRank φ = 0 ↔ piRank φ = 0 := by
  induction φ with
  | eq _ _ | le _ _ | bEx _ _ _ | bAll _ _ _ | ex _ _ | all _ _ => simp
  | neg _ ih => exact ih.symm
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- A formula is `Δ₀` iff its `Π`-rank is `0`. -/
theorem isDelta0_iff_piRank_zero : IsDelta0 φ ↔ piRank φ = 0 :=
  sigmaRank_eq_zero_iff_piRank_eq_zero φ
/-- A formula is `Δ₀` iff its overall arithmetic hierarchy rank is `0`. -/
theorem isDelta0_iff_arithHierarchyRank_zero : IsDelta0 φ ↔ arithHierarchyRank φ = 0 := by
  rw [arithHierarchyRank_def, isDelta0_iff, Nat.min_eq_zero_iff,
    sigmaRank_eq_zero_iff_piRank_eq_zero]; exact ⟨Or.inl, fun h => h.elim id id⟩
end RankSimp
/-- Monotonicity of `IsSigma` in the hierarchy level. -/
theorem isSigma_mono {m n : ℕ} (hmn : m ≤ n) {φ : ArithFormula} (h : IsSigma m φ) : IsSigma n φ :=
  Nat.le_trans h hmn
/-- Monotonicity of `IsPi` in the hierarchy level. -/
theorem isPi_mono {m n : ℕ} (hmn : m ≤ n) {φ : ArithFormula} (h : IsPi m φ) : IsPi n φ :=
  Nat.le_trans h hmn
/-- Every `Πₙ` formula is `Σ_{n+1}`. -/
theorem isSigma_of_isPi {n : ℕ} {φ : ArithFormula} (h : IsPi n φ) : IsSigma (n + 1) φ :=
  Nat.le_trans (rankPair_bounds φ).1 (Nat.succ_le_succ h)
/-- Every `Σₙ` formula is `Π_{n+1}`. -/
theorem isPi_of_isSigma {n : ℕ} {φ : ArithFormula} (h : IsSigma n φ) : IsPi (n + 1) φ :=
  Nat.le_trans (rankPair_bounds φ).2 (Nat.succ_le_succ h)
/-- Existential quantification of a `Πₙ` formula is `Σ_{n+1}`. -/
theorem isSigma_ex_of_isPi {n : ℕ} {φ : ArithFormula} (h : IsPi n φ) :
    IsSigma (n + 1) (.ex φ) := by
  have hs := isSigma_of_isPi h; simp only [isSigma_iff, sigmaRank_ex] at hs ⊢; omega
/-- Universal quantification of a `Σₙ` formula is `Π_{n+1}`. -/
theorem isPi_all_of_isSigma {n : ℕ} {φ : ArithFormula} (h : IsSigma n φ) :
    IsPi (n + 1) (.all φ) := by
  have hp := isPi_of_isSigma h; simp only [isPi_iff, piRank_all] at hp ⊢; omega
/-! ## Section 2: Robinson's `Q` and `PA⁻` (`IsOrderedArithmetic`) -/
/-- A model of Robinson's arithmetic `Q` in `{0, 1, +, *, ≤}` (with `S x = x + 1`)
satisfying all 8 axioms of `Q`. -/
class IsRobinsonQ (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] : Prop where
  /-- Q1: Zero is not a successor. -/
  q1_succ_ne_zero : ∀ x : M, x + 1 ≠ 0
  /-- Q2: Successor is injective. -/
  q2_succ_inj : ∀ ⦃x y : M⦄, x + 1 = y + 1 → x = y
  /-- Q3: Every nonzero element is a successor. -/
  q3_zero_or_succ : ∀ x : M, x = 0 ∨ ∃ y : M, x = y + 1
  /-- Q4: `x + 0 = x`. -/
  q4_add_zero : ∀ x : M, x + 0 = x
  /-- Q5: `x + (y + 1) = (x + y) + 1`. -/
  q5_add_succ : ∀ x y : M, x + (y + 1) = (x + y) + 1
  /-- Q6: `x * 0 = 0`. -/
  q6_mul_zero : ∀ x : M, x * 0 = 0
  /-- Q7: `x * (y + 1) = x * y + x`. -/
  q7_mul_succ : ∀ x y : M, x * (y + 1) = x * y + x
  /-- Q8: `x ≤ y ↔ ∃ z, x + z = y`. -/
  q8_le_iff : ∀ x y : M, x ≤ y ↔ ∃ z : M, x + z = y
/-- A model of `PA⁻` (discrete linearly ordered commutative semiring extending `Q`). -/
class IsOrderedArithmetic (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] : Prop
    extends IsRobinsonQ M where
  /-- Commutativity of addition. -/
  add_comm : ∀ x y : M, x + y = y + x
  /-- Associativity of addition. -/
  add_assoc : ∀ x y z : M, (x + y) + z = x + (y + z)
  /-- Left cancellation for addition. -/
  add_left_cancel : ∀ ⦃x y z : M⦄, x + y = x + z → y = z
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ x y : M, x * y = y * x
  /-- Associativity of multiplication. -/
  mul_assoc : ∀ x y z : M, (x * y) * z = x * (y * z)
  /-- Left distributivity of multiplication over addition. -/
  left_distrib : ∀ x y z : M, x * (y + z) = x * y + x * z
  /-- Totality of `≤`. -/
  le_total : ∀ x y : M, x ≤ y ∨ y ≤ x
  /-- Antisymmetry of `≤`. -/
  le_antisymm : ∀ ⦃x y : M⦄, x ≤ y → y ≤ x → x = y
/-- Strict order `x < y` on an `IsRobinsonQ` carrier. -/
def arithLt {M : Type u} [LE M] (x y : M) : Prop := x ≤ y ∧ x ≠ y
theorem arithLt_iff {M : Type u} [LE M] (x y : M) : arithLt x y ↔ x ≤ y ∧ x ≠ y := Iff.rfl
/-- Canonical numeral embedding `ℕ → M` into any `[Zero M] [One M] [Add M]` carrier. -/
def numeral (M : Type u) [Zero M] [One M] [Add M] : ℕ → M | 0 => 0 | n + 1 => numeral M n + 1
@[simp] theorem numeral_zero {M : Type u} [Zero M] [One M] [Add M] : numeral M 0 = 0 := by rfl
@[simp] theorem numeral_succ {M : Type u} [Zero M] [One M] [Add M] (n : ℕ) :
    numeral M (n + 1) = numeral M n + 1 := by rfl
section PureQ
open IsRobinsonQ
variable {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M] [IsRobinsonQ M]
/-- Reflexivity of `≤` in pure Robinson `Q`. -/
theorem q_le_refl (x : M) : x ≤ x := (q8_le_iff x x).mpr ⟨0, q4_add_zero x⟩
/-- In pure Robinson `Q`, `y ≤ 0 ↔ y = 0`. -/
theorem q_le_zero_iff (y : M) : y ≤ 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact q_le_refl 0⟩
  obtain ⟨z, hz⟩ := (q8_le_iff y 0).mp h; rcases q3_zero_or_succ z with rfl | ⟨w, rfl⟩
  · rwa [q4_add_zero] at hz
  · rw [q5_add_succ] at hz; exact False.elim (q1_succ_ne_zero _ hz)
/-- In pure Robinson `Q`, `y ≤ x + 1 ↔ y ≤ x ∨ y = x + 1`. -/
theorem q_le_succ_iff (y x : M) : y ≤ x + 1 ↔ y ≤ x ∨ y = x + 1 := by
  refine ⟨fun h => ?_, fun h => h.elim (fun hle => ?_) (fun he => he ▸ q_le_refl (x + 1))⟩
  · obtain ⟨z, hz⟩ := (q8_le_iff y (x + 1)).mp h; rcases q3_zero_or_succ z with rfl | ⟨w, rfl⟩
    · rw [q4_add_zero] at hz; exact Or.inr hz
    · rw [q5_add_succ] at hz; exact Or.inl ((q8_le_iff y x).mpr ⟨w, q2_succ_inj hz⟩)
  · obtain ⟨w, hw⟩ := (q8_le_iff y x).mp hle
    exact (q8_le_iff y (x + 1)).mpr ⟨w + 1, by rw [q5_add_succ, hw]⟩
/-- Numeral embedding preserves addition in pure Robinson `Q`. -/
theorem numeral_add (m n : ℕ) : numeral M m + numeral M n = numeral M (m + n) := by
  induction n with
  | zero => exact q4_add_zero _ | succ _ ih => rw [numeral_succ, q5_add_succ, ih]; rfl
/-- Numeral embedding preserves multiplication in pure Robinson `Q`. -/
theorem numeral_mul (m n : ℕ) : numeral M m * numeral M n = numeral M (m * n) := by
  induction n with
  | zero => exact q6_mul_zero _ | succ _ ih => rw [numeral_succ, q7_mul_succ, ih, numeral_add]; rfl
/-- Numeral embedding is injective in pure Robinson `Q`. -/
theorem numeral_injective : ∀ ⦃m n : ℕ⦄, numeral M m = numeral M n → m = n := by
  intro m; induction m with
  | zero => intro n hn; cases n with
    | zero => rfl | succ _ => exact False.elim (q1_succ_ne_zero _ hn.symm)
  | succ _ ih => intro n hn; cases n with
    | zero => exact False.elim (q1_succ_ne_zero _ hn)
    | succ _ => exact congrArg Nat.succ (ih (q2_succ_inj hn))
/-- Numeral embedding reflects and preserves `≤` in pure Robinson `Q`. -/
theorem numeral_le_iff (m n : ℕ) : numeral M m ≤ numeral M n ↔ m ≤ n := by
  induction n with
  | zero => rw [numeral_zero, q_le_zero_iff]; exact ⟨fun h => Nat.le_of_eq (numeral_injective h),
      fun h => by rw [Nat.eq_zero_of_le_zero h, numeral_zero]⟩
  | succ _ ih =>
      rw [numeral_succ, q_le_succ_iff, ih]
      exact ⟨fun h => h.elim Nat.le_succ_of_le (fun he => Nat.le_of_eq (numeral_injective he)),
        fun h => (Nat.of_le_succ h).elim Or.inl (fun he => Or.inr (he ▸ rfl))⟩
/-- Downward closure of numerals in pure Robinson `Q`. -/
theorem le_numeral_exists {y : M} {n : ℕ} (h : y ≤ numeral M n) :
    ∃ m : ℕ, m ≤ n ∧ y = numeral M m := by
  induction n with
  | zero => rw [numeral_zero, q_le_zero_iff] at h; exact ⟨0, Nat.le_refl 0, h⟩
  | succ n ih =>
      rw [numeral_succ, q_le_succ_iff] at h
      exact h.elim (fun h' => let ⟨m, hm, hy⟩ := ih h'; ⟨m, Nat.le_succ_of_le hm, hy⟩)
        (fun he => ⟨n + 1, Nat.le_refl _, he⟩)
end PureQ

section OrderedArith
open IsRobinsonQ
variable {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M] [IsOrderedArithmetic M]
private theorem oa_zero_add (x : M) : 0 + x = x := by rw [IsOrderedArithmetic.add_comm, q4_add_zero]
private theorem oa_zero_le (x : M) : 0 ≤ x := (q8_le_iff _ _).mpr ⟨x, oa_zero_add x⟩
private theorem oa_le_trans {x y z : M} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  obtain ⟨a, rfl⟩ := (q8_le_iff _ _).mp hxy; obtain ⟨b, rfl⟩ := (q8_le_iff _ _).mp hyz
  exact (q8_le_iff _ _).mpr ⟨a + b, (IsOrderedArithmetic.add_assoc x a b).symm⟩
private theorem oa_succ_add (x y : M) : (x + 1) + y = (x + y) + 1 := by
  rw [IsOrderedArithmetic.add_comm (x + 1), q5_add_succ, IsOrderedArithmetic.add_comm y x]
private theorem oa_le_succ (x : M) : x ≤ x + 1 := (q_le_succ_iff x x).mpr (Or.inl (q_le_refl x))
private theorem oa_add_eq_left_iff {a y : M} : a + y = a ↔ y = 0 :=
  ⟨fun h => IsOrderedArithmetic.add_left_cancel (h.trans (q4_add_zero a).symm), (· ▸ q4_add_zero a)⟩
private theorem oa_not_succ_le_self (x : M) : ¬ (x + 1 ≤ x) := fun h => by
  obtain ⟨w, hw⟩ := (q8_le_iff _ _).mp h
  rw [oa_succ_add, ← q5_add_succ] at hw; exact q1_succ_ne_zero w (oa_add_eq_left_iff.mp hw)
private theorem oa_arithLt_succ_iff {y x : M} : arithLt y (x + 1) ↔ y ≤ x := by
  rw [arithLt_iff, q_le_succ_iff]
  exact ⟨fun ⟨h, hne⟩ => h.elim id (fun he => False.elim (hne he)),
    fun h => ⟨Or.inl h, fun he => oa_not_succ_le_self x (he ▸ h)⟩⟩
private theorem oa_not_arithLt_zero (y : M) : ¬ arithLt y 0 :=
  fun ⟨hle, hne⟩ => hne ((q_le_zero_iff y).mp hle)
private theorem oa_exists_upper_bound (x y : M) : ∃ w : M, x ≤ w ∧ y ≤ w :=
  (IsOrderedArithmetic.le_total x y).elim (⟨y, ·, q_le_refl y⟩) (⟨x, q_le_refl x, ·⟩)
private theorem oa_le_add_left (x y : M) : y ≤ x + y := by
  rw [IsOrderedArithmetic.add_comm]; exact (q8_le_iff _ _).mpr ⟨x, rfl⟩
end OrderedArith
/-! ## Section 3: Semantics, Renaming, End-Extensions, and Absoluteness -/
/-- Prepend a value `x` at de Bruijn index `0` in an assignment `ρ`. -/
def envCons {M : Type u} (x : M) (ρ : ℕ → M) : ℕ → M | 0 => x | n + 1 => ρ n
@[simp] theorem envCons_zero {M : Type u} (x : M) (ρ : ℕ → M) : envCons x ρ 0 = x := by rfl
@[simp] theorem envCons_succ {M : Type u} (x : M) (ρ : ℕ → M) (n : ℕ) :
    envCons x ρ (n + 1) = ρ n := by rfl
/-- Evaluation of an arithmetic term in a `[Zero M] [One M] [Add M] [Mul M]` carrier. -/
def evalTerm {M : Type u} [Zero M] [One M] [Add M] [Mul M] : ArithTerm → (ℕ → M) → M
  | .var n, ρ => ρ n | .zero, _ => 0 | .succ t, ρ => evalTerm t ρ + 1
  | .add t₁ t₂, ρ => evalTerm t₁ ρ + evalTerm t₂ ρ
  | .mul t₁ t₂, ρ => evalTerm t₁ ρ * evalTerm t₂ ρ
/-- Tarskian satisfaction of an arithmetic formula in a `[Zero M] [One M] [Add M] [Mul M] [LE M]`
carrier. -/
def evalFormula {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M] :
    ArithFormula → (ℕ → M) → Prop
  | .eq t₁ t₂, ρ => evalTerm t₁ ρ = evalTerm t₂ ρ
  | .le t₁ t₂, ρ => evalTerm t₁ ρ ≤ evalTerm t₂ ρ
  | .neg φ, ρ => ¬ evalFormula φ ρ
  | .conj φ ψ, ρ => evalFormula φ ρ ∧ evalFormula ψ ρ
  | .disj φ ψ, ρ => evalFormula φ ρ ∨ evalFormula ψ ρ
  | .imp φ ψ, ρ => evalFormula φ ρ → evalFormula ψ ρ
  | .bAll t φ, ρ => ∀ x : M, x ≤ evalTerm t ρ → evalFormula φ (envCons x ρ)
  | .bEx t φ, ρ => ∃ x : M, x ≤ evalTerm t ρ ∧ evalFormula φ (envCons x ρ)
  | .all φ, ρ => ∀ x : M, evalFormula φ (envCons x ρ)
  | .ex φ, ρ => ∃ x : M, evalFormula φ (envCons x ρ)
section EvalSimp
variable {M : Type u} [Zero M] [One M] [Add M] [Mul M]
variable (t s : ArithTerm) (φ ψ : ArithFormula) (ρ : ℕ → M)
@[simp] theorem evalTerm_var (n : ℕ) : evalTerm (.var n) ρ = ρ n := by rfl
@[simp] theorem evalTerm_zero : evalTerm .zero ρ = 0 := by rfl
@[simp] theorem evalTerm_succ : evalTerm (.succ t) ρ = evalTerm t ρ + 1 := by rfl
@[simp] theorem evalTerm_add : evalTerm (.add t s) ρ = evalTerm t ρ + evalTerm s ρ := by rfl
@[simp] theorem evalTerm_mul : evalTerm (.mul t s) ρ = evalTerm t ρ * evalTerm s ρ := by rfl
variable [LE M]
@[simp] theorem evalFormula_eq : evalFormula (.eq t s) ρ ↔ evalTerm t ρ = evalTerm s ρ := Iff.rfl
@[simp] theorem evalFormula_le : evalFormula (.le t s) ρ ↔ evalTerm t ρ ≤ evalTerm s ρ := Iff.rfl
@[simp] theorem evalFormula_neg : evalFormula (.neg φ) ρ ↔ ¬ evalFormula φ ρ := Iff.rfl
@[simp] theorem evalFormula_conj :
    evalFormula (.conj φ ψ) ρ ↔ evalFormula φ ρ ∧ evalFormula ψ ρ := Iff.rfl
@[simp] theorem evalFormula_disj :
    evalFormula (.disj φ ψ) ρ ↔ evalFormula φ ρ ∨ evalFormula ψ ρ := Iff.rfl
@[simp] theorem evalFormula_imp :
    evalFormula (.imp φ ψ) ρ ↔ (evalFormula φ ρ → evalFormula ψ ρ) := Iff.rfl
@[simp] theorem evalFormula_bAll :
    evalFormula (.bAll t φ) ρ ↔ ∀ x, x ≤ evalTerm t ρ → evalFormula φ (envCons x ρ) := Iff.rfl
@[simp] theorem evalFormula_bEx :
    evalFormula (.bEx t φ) ρ ↔ ∃ x, x ≤ evalTerm t ρ ∧ evalFormula φ (envCons x ρ) := Iff.rfl
@[simp] theorem evalFormula_all : evalFormula (.all φ) ρ ↔ ∀ x, evalFormula φ (envCons x ρ) :=
  Iff.rfl
@[simp] theorem evalFormula_ex : evalFormula (.ex φ) ρ ↔ ∃ x, evalFormula φ (envCons x ρ) :=
  Iff.rfl
end EvalSimp

private def liftRen (σ : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => σ n + 1
private def swap01 : ℕ → ℕ | 0 => 1 | 1 => 0 | n + 2 => n + 2
private def renameTerm (σ : ℕ → ℕ) : ArithTerm → ArithTerm
  | .var n => .var (σ n) | .zero => .zero | .succ t => .succ (renameTerm σ t)
  | .add t s => .add (renameTerm σ t) (renameTerm σ s)
  | .mul t s => .mul (renameTerm σ t) (renameTerm σ s)
private def renameFormula (σ : ℕ → ℕ) : ArithFormula → ArithFormula
  | .eq t s => .eq (renameTerm σ t) (renameTerm σ s)
  | .le t s => .le (renameTerm σ t) (renameTerm σ s)
  | .neg φ => .neg (renameFormula σ φ)
  | .conj φ ψ => .conj (renameFormula σ φ) (renameFormula σ ψ)
  | .disj φ ψ => .disj (renameFormula σ φ) (renameFormula σ ψ)
  | .imp φ ψ => .imp (renameFormula σ φ) (renameFormula σ ψ)
  | .bAll t φ => .bAll (renameTerm σ t) (renameFormula (liftRen σ) φ)
  | .bEx t φ => .bEx (renameTerm σ t) (renameFormula (liftRen σ) φ)
  | .all φ => .all (renameFormula (liftRen σ) φ) | .ex φ => .ex (renameFormula (liftRen σ) φ)
private theorem envCons_comp_liftRen {M : Type u} (x : M) (ρ : ℕ → M) (σ : ℕ → ℕ) :
    (fun n => envCons x ρ (liftRen σ n)) = envCons x (fun n => ρ (σ n)) := by
  funext n; cases n <;> rfl
private theorem envCons_comp_swap01 {M : Type u} (x y : M) (ρ : ℕ → M) :
    (fun n => envCons x (envCons y ρ) (swap01 n)) = envCons y (envCons x ρ) := by
  funext n; rcases n with _ | _ | n <;> rfl
private theorem evalTerm_rename {M : Type u} [Zero M] [One M] [Add M] [Mul M] (σ : ℕ → ℕ)
    (t : ArithTerm) (ρ : ℕ → M) : evalTerm (renameTerm σ t) ρ = evalTerm t (fun n => ρ (σ n)) := by
  induction t with
  | var _ | zero => rfl | succ _ ih => simp [renameTerm, ih]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [renameTerm, ih₁, ih₂]
private theorem evalFormula_rename {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M]
    (σ : ℕ → ℕ) (φ : ArithFormula) (ρ : ℕ → M) :
    evalFormula (renameFormula σ φ) ρ ↔ evalFormula φ (fun n => ρ (σ n)) := by
  induction φ generalizing σ ρ with
  | eq _ _ | le _ _ => simp [renameFormula, evalTerm_rename]
  | neg _ ih => simp [renameFormula, ih]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [renameFormula, ih₁, ih₂]
  | bAll _ _ ih | bEx _ _ ih =>
      simp only [renameFormula, evalFormula_bAll, evalFormula_bEx, evalTerm_rename]
      constructor <;> intro h <;> simpa only [ih, envCons_comp_liftRen] using h
  | all _ ih | ex _ ih =>
      simp only [renameFormula, evalFormula_all, evalFormula_ex]
      constructor <;> intro h <;> simpa only [ih, envCons_comp_liftRen] using h
private theorem rankPair_rename (σ : ℕ → ℕ) (φ : ArithFormula) :
    rankPair (renameFormula σ φ) = rankPair φ := by
  induction φ generalizing σ with
  | eq _ _ | le _ _ => rfl
  | neg _ ih | bAll _ _ ih | bEx _ _ ih | all _ ih | ex _ ih => simp [renameFormula, rankPair, ih]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp [renameFormula, rankPair, ih₁, ih₂]
private theorem sigmaRank_rename (σ : ℕ → ℕ) (φ : ArithFormula) :
    sigmaRank (renameFormula σ φ) = sigmaRank φ := congrArg Prod.fst (rankPair_rename σ φ)
private theorem piRank_rename (σ : ℕ → ℕ) (φ : ArithFormula) :
    piRank (renameFormula σ φ) = piRank φ := congrArg Prod.snd (rankPair_rename σ φ)

/-- An end-extension `M ⊆_e N` between models of Robinson's `Q`. -/
structure IsEndExtension {M : Type u} {N : Type v}
    [Zero M] [One M] [Add M] [Mul M] [LE M] [Zero N] [One N] [Add N] [Mul N] [LE N]
    (f : M → N) : Prop where
  /-- Injectivity. -/
  injective : ∀ ⦃x y : M⦄, f x = f y → x = y
  /-- Preservation of `0`. -/
  map_zero : f 0 = 0
  /-- Preservation of successor `x + 1`. -/
  map_succ : ∀ x : M, f (x + 1) = f x + 1
  /-- Preservation of addition. -/
  map_add : ∀ x y : M, f (x + y) = f x + f y
  /-- Preservation of multiplication. -/
  map_mul : ∀ x y : M, f (x * y) = f x * f y
  /-- Order reflection and preservation. -/
  map_le_iff : ∀ x y : M, f x ≤ f y ↔ x ≤ y
  /-- Downward closure of the image of `M` in `N`. -/
  downward_closed : ∀ (x : M) (y : N), y ≤ f x → ∃ x' : M, f x' = y

/-- Standard `IsRobinsonQ` instance on `ℕ`. -/
instance instIsRobinsonQNat : IsRobinsonQ ℕ where
  q1_succ_ne_zero := Nat.succ_ne_zero; q2_succ_inj := fun _ _ h => Nat.succ.inj h
  q3_zero_or_succ :=
    fun x => by cases x with | zero => exact Or.inl rfl | succ y => exact Or.inr ⟨y, rfl⟩
  q4_add_zero := Nat.add_zero; q5_add_succ := Nat.add_succ
  q6_mul_zero := Nat.mul_zero; q7_mul_succ := Nat.mul_succ
  q8_le_iff := fun x y =>
    ⟨fun h => ⟨y - x, Nat.add_sub_of_le h⟩, fun ⟨z, hz⟩ => hz ▸ Nat.le_add_right x z⟩
/-- Standard `IsOrderedArithmetic` (`PA⁻`) instance on `ℕ`. -/
instance instIsOrderedArithmeticNat : IsOrderedArithmetic ℕ where
  add_comm := Nat.add_comm; add_assoc := Nat.add_assoc
  add_left_cancel := fun _ _ _ h => Nat.add_left_cancel h
  mul_comm := Nat.mul_comm; mul_assoc := Nat.mul_assoc; left_distrib := Nat.mul_add
  le_total := Nat.le_total; le_antisymm := fun _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂
/-- Every `IsRobinsonQ` carrier receives an initial end-extension `numeral M : ℕ ↪_e M`. -/
theorem numeral_isEndExtension (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M]
    [IsRobinsonQ M] : IsEndExtension (numeral M) where
  injective := numeral_injective; map_zero := numeral_zero; map_succ := numeral_succ
  map_add := fun m n => (numeral_add m n).symm; map_mul := fun m n => (numeral_mul m n).symm
  map_le_iff := numeral_le_iff
  downward_closed := fun _ _ hy => let ⟨m, _, hm⟩ := le_numeral_exists hy; ⟨m, hm.symm⟩
/-- `numeral M : ℕ → M` is the unique end-extension from `ℕ` into `M`. -/
theorem numeral_unique_endExtension {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M]
    {f : ℕ → M} (hf : IsEndExtension f) : f = numeral M := by
  funext n; induction n with
  | zero => exact hf.map_zero
  | succ n ih => rw [hf.map_succ n, ih, numeral_succ]

private theorem envCons_map {M : Type u} {N : Type v} (f : M → N) (x : M) (ρ : ℕ → M) :
    envCons (f x) (fun n => f (ρ n)) = fun n => f (envCons x ρ n) := by funext n; cases n <;> rfl

section EndExt
variable {M : Type u} {N : Type v}
variable [Zero M] [One M] [Add M] [Mul M] [LE M] [Zero N] [One N] [Add N] [Mul N] [LE N]
variable {f : M → N}
private theorem evalTerm_map_endExtension (hf : IsEndExtension f) (t : ArithTerm) (ρ : ℕ → M) :
    evalTerm t (fun n => f (ρ n)) = f (evalTerm t ρ) := by
  induction t with
  | var _ => rfl | zero => exact hf.map_zero.symm | succ _ ih => simp [ih, hf.map_succ]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂, hf.map_add] | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂, hf.map_mul]
/-- `Δ₀` formulas are absolute along any end-extension `M ⊆_e N`. -/
theorem delta0_absolute_endExtension (hf : IsEndExtension f)
    {φ : ArithFormula} (hφ : IsDelta0 φ) (ρ : ℕ → M) :
    evalFormula φ (fun n => f (ρ n)) ↔ evalFormula φ ρ := by
  induction φ generalizing ρ with
  | eq _ _ =>
      simp only [evalFormula_eq, evalTerm_map_endExtension hf]
      exact ⟨fun h => hf.injective h, congrArg f⟩
  | le _ _ => simp only [evalFormula_le, evalTerm_map_endExtension hf]; exact hf.map_le_iff _ _
  | neg ψ ih => simp [ih ((isDelta0_iff_piRank_zero ψ).mpr hφ)]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ =>
      simp only [isDelta0_iff, sigmaRank_conj, sigmaRank_disj, Nat.max_eq_zero_iff] at hφ
      simp [ih₁ hφ.1, ih₂ hφ.2]
  | imp φ₁ _ ih₁ ih₂ =>
      simp only [isDelta0_iff, sigmaRank_imp, Nat.max_eq_zero_iff] at hφ
      simp [ih₁ ((isDelta0_iff_piRank_zero φ₁).mpr hφ.1), ih₂ hφ.2]
  | bAll t ψ ih =>
      simp only [isDelta0_iff, sigmaRank_bAll] at hφ
      have hψ : IsDelta0 ψ := (isDelta0_iff_piRank_zero ψ).mpr (by by_contra h; simp [h] at hφ)
      simp only [evalFormula_bAll, evalTerm_map_endExtension hf]
      exact ⟨fun h x hx => (ih hψ _).mp (envCons_map f x ρ ▸ h (f x) ((hf.map_le_iff _ _).mpr hx)),
        fun h y hy => let ⟨x, hx⟩ := hf.downward_closed (evalTerm t ρ) y hy
          hx ▸ by rw [envCons_map, ih hψ]; exact h x ((hf.map_le_iff _ _).mp (hx.symm ▸ hy))⟩
  | bEx t ψ ih =>
      simp only [evalFormula_bEx, evalTerm_map_endExtension hf]
      exact ⟨fun ⟨y, hy, hs⟩ => let ⟨x, hx⟩ := hf.downward_closed (evalTerm t ρ) y hy
          ⟨x, (hf.map_le_iff _ _).mp (hx ▸ hy), by rw [← hx, envCons_map, ih hφ] at hs; exact hs⟩,
        fun ⟨x, hx, hs⟩ => ⟨f x, (hf.map_le_iff _ _).mpr hx, by rwa [envCons_map, ih hφ]⟩⟩
  | all _ _ | ex _ _ => simp [isDelta0_iff] at hφ

private theorem sigmaOne_piOne_absolute_endExtension (hf : IsEndExtension f) (φ : ArithFormula) :
    (IsSigma 1 φ → ∀ ρ : ℕ → M, evalFormula φ ρ → evalFormula φ (fun n => f (ρ n))) ∧
    (IsPi 1 φ → ∀ ρ : ℕ → M, evalFormula φ (fun n => f (ρ n)) → evalFormula φ ρ) := by
  induction φ with
  | eq _ _ | le _ _ => exact ⟨fun _ ρ h => (delta0_absolute_endExtension hf (by simp) ρ).mpr h,
      fun _ ρ h => (delta0_absolute_endExtension hf (by simp) ρ).mp h⟩
  | neg _ ih => exact ⟨fun h ρ hs hs' => hs (ih.2 h ρ hs'), fun h ρ hs hs' => hs (ih.1 h ρ hs')⟩
  | conj _ _ ih₁ ih₂ => exact ⟨fun h ρ ⟨h₁, h₂⟩ => by
        simp only [isSigma_iff, sigmaRank_conj, Nat.max_le] at h; exact ⟨ih₁.1 h.1 ρ h₁,
          ih₂.1 h.2 ρ h₂⟩,
      fun h ρ ⟨h₁, h₂⟩ => by
        simp only [isPi_iff, piRank_conj, Nat.max_le] at h; exact ⟨ih₁.2 h.1 ρ h₁, ih₂.2 h.2 ρ h₂⟩⟩
  | disj _ _ ih₁ ih₂ => exact ⟨fun h ρ hs => by
        simp only [isSigma_iff, sigmaRank_disj, Nat.max_le] at h
        exact hs.elim (fun h₁ => Or.inl (ih₁.1 h.1 ρ h₁)) (fun h₂ => Or.inr (ih₂.1 h.2 ρ h₂)),
      fun h ρ hs => by
        simp only [isPi_iff, piRank_disj, Nat.max_le] at h
        exact hs.elim (fun h₁ => Or.inl (ih₁.2 h.1 ρ h₁)) (fun h₂ => Or.inr (ih₂.2 h.2 ρ h₂))⟩
  | imp _ _ ih₁ ih₂ => exact ⟨fun h ρ hi h₁ => by
        simp only [isSigma_iff, sigmaRank_imp,
          Nat.max_le] at h; exact ih₂.1 h.2 ρ (hi (ih₁.2 h.1 ρ h₁)),
      fun h ρ hi h₁ => by
        simp only [isPi_iff, piRank_imp, Nat.max_le] at h; exact ih₂.2 h.2 ρ (hi (ih₁.1 h.1 ρ h₁))⟩
  | bEx _ ψ ih => refine ⟨fun h ρ ⟨x, hx, hs⟩ => by
        simp only [evalFormula_bEx, evalTerm_map_endExtension hf]
        exact ⟨f x, (hf.map_le_iff _ _).mpr hx, envCons_map f x ρ ▸ ih.1 h (envCons x ρ) hs⟩,
      fun h ρ hs => by
        simp only [isPi_iff, piRank_bEx] at h
        have h0 : sigmaRank ψ = 0 := by by_contra hne; simp [hne] at h
        exact (delta0_absolute_endExtension hf (by simp [isDelta0_iff, h0]) ρ).mp hs⟩
  | bAll _ ψ ih => refine ⟨fun h ρ hs => by
        simp only [isSigma_iff, sigmaRank_bAll] at h
        have h0 : piRank ψ = 0 := by by_contra hne; simp [hne] at h
        exact (delta0_absolute_endExtension hf (by simp [isDelta0_iff, h0]) ρ).mpr hs,
      fun h ρ hs x hx => by
        simp only [evalFormula_bAll, evalTerm_map_endExtension hf] at hs
        exact ih.2 h (envCons x ρ) (envCons_map f x ρ ▸ hs (f x) ((hf.map_le_iff _ _).mpr hx))⟩
  | ex _ ih => refine ⟨fun h ρ ⟨x, hs⟩ => by
        simp only [isSigma_iff, sigmaRank_ex, Nat.max_le] at h
        exact ⟨f x, envCons_map f x ρ ▸ ih.1 h.2 (envCons x ρ) hs⟩,
      fun h _ _ => by simp only [isPi_iff, piRank_ex] at h; omega⟩
  | all _ ih => refine ⟨fun h _ _ => by simp only [isSigma_iff, sigmaRank_all] at h; omega,
      fun h ρ hs x => by
        simp only [isPi_iff, piRank_all, Nat.max_le] at h
        exact ih.2 h.2 (envCons x ρ) (envCons_map f x ρ ▸ hs (f x))⟩

/-- `Σ₁` formulas are upward absolute along any end-extension `M ⊆_e N`. -/
theorem sigmaOne_upwardAbsolute_endExtension (hf : IsEndExtension f)
    {φ : ArithFormula} (hφ : IsSigma 1 φ) (ρ : ℕ → M) (h : evalFormula φ ρ) :
    evalFormula φ (fun n => f (ρ n)) := (sigmaOne_piOne_absolute_endExtension hf φ).1 hφ ρ h
/-- `Π₁` formulas are downward absolute along any end-extension `M ⊆_e N`. -/
theorem piOne_downwardAbsolute_endExtension (hf : IsEndExtension f)
    {φ : ArithFormula} (hφ : IsPi 1 φ) (ρ : ℕ → M) (h : evalFormula φ (fun n => f (ρ n))) :
    evalFormula φ ρ := (sigmaOne_piOne_absolute_endExtension hf φ).2 hφ ρ h
end EndExt

/-- `Σ₁`-completeness of Robinson's `Q`. -/
theorem sigmaOne_complete_robinsonQ {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M]
    [IsRobinsonQ M] {φ : ArithFormula} (hφ : IsSigma 1 φ) (ρ : ℕ → ℕ)
    (h : evalFormula (M := ℕ) φ ρ) :
    evalFormula (M := M) φ (fun n => numeral M (ρ n)) :=
  sigmaOne_upwardAbsolute_endExtension (numeral_isEndExtension M) hφ ρ h

/-! ## Section 4: Induction, Least-Number Principle, and Bounded Collection -/

private theorem envCons_lift2 {M : Type u} {x u a : M} {ρ : ℕ → M} :
    (fun k => envCons x (envCons u (envCons a ρ)) (liftRen (fun m => m + 2) k)) = envCons x ρ := by
  funext k; cases k <;> rfl
private theorem envCons_lift22 {M : Type u} {y x b a : M} {ρ : ℕ → M} :
    (fun m => envCons y (envCons x (envCons b (envCons a ρ)))
      (liftRen (liftRen (fun r => r + 2)) m)) = envCons y (envCons x ρ) := by
  funext m; rcases m with _ | _ | m <;> rfl
private theorem envCons_lift33 {M : Type u} {w y x b u a : M} {ρ : ℕ → M} :
    (fun k => envCons w (envCons y (envCons x (envCons b (envCons u (envCons a ρ)))))
      (liftRen (liftRen (liftRen (fun r => r + 3))) k)) =
      envCons w (envCons y (envCons x ρ)) := by
  funext k; rcases k with _ | _ | _ | k <;> rfl
private def HasBoundedClosure (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] (n : ℕ) : Prop :=
  (∀ t φ, IsSigma n φ → ∃ ψ, IsSigma n ψ ∧
    ∀ ρ : ℕ → M, evalFormula (.bAll t φ) ρ ↔ evalFormula ψ ρ) ∧
  (∀ t φ, IsPi n φ → ∃ ψ, IsPi n ψ ∧ ∀ ρ : ℕ → M, evalFormula (.bEx t φ) ρ ↔ evalFormula ψ ρ)
private theorem hasBoundedClosure_zero (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] :
    HasBoundedClosure M 0 :=
  ⟨fun t φ hφ => ⟨.bAll t φ, by
      have hp := (sigmaRank_eq_zero_iff_piRank_eq_zero φ).mp (Nat.eq_zero_of_le_zero hφ)
      simp [isSigma_iff, hp], fun _ => Iff.rfl⟩,
   fun t φ hφ => ⟨.bEx t φ, by
      have hs := (sigmaRank_eq_zero_iff_piRank_eq_zero φ).mpr (Nat.eq_zero_of_le_zero hφ)
      simp [isPi_iff, hs], fun _ => Iff.rfl⟩⟩

section Schemas
open IsRobinsonQ
/-- The induction schema `IΣₙ` (with arbitrary parameters) in a model `M`. -/
def SatisfiesISigma (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] (n : ℕ) : Prop :=
  ∀ φ, IsSigma n φ → ∀ ρ : ℕ → M, evalFormula φ (envCons 0 ρ) →
    (∀ x, evalFormula φ (envCons x ρ) → evalFormula φ (envCons (x + 1) ρ)) →
    ∀ x, evalFormula φ (envCons x ρ)
/-- The induction schema `IΠₙ` (with arbitrary parameters) in a model `M`. -/
def SatisfiesIPi (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] (n : ℕ) : Prop :=
  ∀ φ, IsPi n φ → ∀ ρ : ℕ → M, evalFormula φ (envCons 0 ρ) →
    (∀ x, evalFormula φ (envCons x ρ) → evalFormula φ (envCons (x + 1) ρ)) →
    ∀ x, evalFormula φ (envCons x ρ)
/-- The least-number principle `LΣₙ` (with arbitrary parameters) in a model `M`. -/
def SatisfiesLSigma (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] (n : ℕ) : Prop :=
  ∀ φ, IsSigma n φ → ∀ ρ : ℕ → M, (∃ x, evalFormula φ (envCons x ρ)) →
    ∃ m, evalFormula φ (envCons m ρ) ∧ ∀ y, arithLt y m → ¬ evalFormula φ (envCons y ρ)
/-- The bounded collection schema `BΣₙ` (with arbitrary parameters) in a model `M`. -/
def SatisfiesBSigma (M : Type u) [Zero M] [One M] [Add M] [Mul M] [LE M] (n : ℕ) : Prop :=
  ∀ φ, IsSigma n φ → ∀ (ρ : ℕ → M) (a : M),
    (∀ x, x ≤ a → ∃ y, evalFormula φ (envCons y (envCons x ρ))) →
    ∃ b, ∀ x, x ≤ a → ∃ y, y ≤ b ∧ evalFormula φ (envCons y (envCons x ρ))
variable {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M]
theorem satisfiesISigma_def (n : ℕ) :
    SatisfiesISigma M n ↔ ∀ φ, IsSigma n φ → ∀ ρ : ℕ → M, evalFormula φ (envCons 0 ρ) →
      (∀ x, evalFormula φ (envCons x ρ) → evalFormula φ (envCons (x + 1) ρ)) →
      ∀ x, evalFormula φ (envCons x ρ) := Iff.rfl
theorem satisfiesIPi_def (n : ℕ) :
    SatisfiesIPi M n ↔ ∀ φ, IsPi n φ → ∀ ρ : ℕ → M, evalFormula φ (envCons 0 ρ) →
      (∀ x, evalFormula φ (envCons x ρ) → evalFormula φ (envCons (x + 1) ρ)) →
      ∀ x, evalFormula φ (envCons x ρ) := Iff.rfl
theorem satisfiesLSigma_def (n : ℕ) :
    SatisfiesLSigma M n ↔ ∀ φ, IsSigma n φ → ∀ ρ : ℕ → M, (∃ x, evalFormula φ (envCons x ρ)) →
      ∃ m, evalFormula φ (envCons m ρ) ∧ ∀ y, arithLt y m → ¬ evalFormula φ (envCons y ρ) := Iff.rfl
theorem satisfiesBSigma_def (n : ℕ) :
    SatisfiesBSigma M n ↔ ∀ φ, IsSigma n φ → ∀ (ρ : ℕ → M) (a : M),
      (∀ x, x ≤ a → ∃ y, evalFormula φ (envCons y (envCons x ρ))) →
      ∃ b, ∀ x, x ≤ a → ∃ y, y ≤ b ∧ evalFormula φ (envCons y (envCons x ρ)) := Iff.rfl
/-- Monotonicity of `SatisfiesISigma` in the hierarchy level. -/
theorem satisfiesISigma_mono {m n : ℕ} (hmn : m ≤ n)
    (h : SatisfiesISigma M n) : SatisfiesISigma M m := fun φ hφ => h φ (isSigma_mono hmn hφ)
/-- Monotonicity of `SatisfiesBSigma` in the hierarchy level. -/
theorem satisfiesBSigma_mono {m n : ℕ} (hmn : m ≤ n)
    (h : SatisfiesBSigma M n) : SatisfiesBSigma M m := fun φ hφ => h φ (isSigma_mono hmn hφ)
private def EquivIn (φ ψ : ArithFormula) : Prop := ∀ ρ : ℕ → M, evalFormula φ ρ ↔ evalFormula ψ ρ
private theorem triv_ex {n : ℕ} {φ : ArithFormula} (h : IsPi n φ) :
    ∃ ψ, IsPi n ψ ∧ EquivIn (M := M) φ (.ex ψ) :=
  ⟨renameFormula Nat.succ φ, by simpa [isPi_iff, piRank_rename] using h, fun ρ => by
    simp only [evalFormula_ex, evalFormula_rename]; exact ⟨fun hs => ⟨0, hs⟩, fun ⟨_, hs⟩ => hs⟩⟩
private theorem triv_all {n : ℕ} {φ : ArithFormula} (h : IsSigma n φ) :
    ∃ ψ, IsSigma n ψ ∧ EquivIn (M := M) φ (.all ψ) :=
  ⟨renameFormula Nat.succ φ, by simpa [isSigma_iff, sigmaRank_rename] using h, fun ρ => by
    simp only [evalFormula_all, evalFormula_rename]; exact ⟨fun hs _ => hs, fun hs => hs 0⟩⟩
private theorem bEx_shift_pi {n : ℕ} (hBC : HasBoundedClosure M n) {ψ : ArithFormula}
    (hψ : IsPi n ψ) : ∃ χ, IsPi n χ ∧ ∀ (w : M) (ρ : ℕ → M),
      evalFormula χ (envCons w ρ) ↔ ∃ y, y ≤ w ∧ evalFormula ψ (envCons y ρ) := by
  obtain ⟨χ, hχ, hce⟩ := hBC.2 (.var 0) (renameFormula (liftRen Nat.succ) ψ)
    (by simpa [isPi_iff, piRank_rename] using hψ)
  exact ⟨χ, hχ, fun w ρ => by rw [← hce]; simp only [evalFormula_bEx, evalTerm_var, envCons_zero,
    evalFormula_rename, envCons_comp_liftRen]; rfl⟩
private theorem bAll_shift_sigma {n : ℕ} (hBC : HasBoundedClosure M n) {ψ : ArithFormula}
    (hψ : IsSigma n ψ) : ∃ χ, IsSigma n χ ∧ ∀ (w : M) (ρ : ℕ → M),
      evalFormula χ (envCons w ρ) ↔ ∀ y, y ≤ w → evalFormula ψ (envCons y ρ) := by
  obtain ⟨χ, hχ, hce⟩ := hBC.1 (.var 0) (renameFormula (liftRen Nat.succ) ψ)
    (by simpa [isSigma_iff, sigmaRank_rename] using hψ)
  exact ⟨χ, hχ, fun w ρ => by rw [← hce]; simp only [evalFormula_bAll, evalTerm_var, envCons_zero,
    evalFormula_rename, envCons_comp_liftRen]; rfl⟩
private theorem nf_disj_ex {n : ℕ} {φ₁ φ₂ ψ₁ ψ₂ : ArithFormula} (hψ₁ : IsPi n ψ₁) (hψ₂ : IsPi n ψ₂)
    (heq₁ : EquivIn (M := M) φ₁ (.ex ψ₁)) (heq₂ : EquivIn (M := M) φ₂ (.ex ψ₂)) :
    ∃ ψ, IsPi n ψ ∧ EquivIn (M := M) (.disj φ₁ φ₂) (.ex ψ) :=
  ⟨.disj ψ₁ ψ₂, by simp only [isPi_iff, piRank_disj, Nat.max_le]; exact ⟨hψ₁, hψ₂⟩, fun ρ => by
    rw [evalFormula_disj, heq₁ ρ, heq₂ ρ]; simp only [evalFormula_ex, evalFormula_disj]
    exact ⟨fun h => h.elim (fun ⟨w, hw⟩ => ⟨w, Or.inl hw⟩) (fun ⟨w, hw⟩ => ⟨w, Or.inr hw⟩),
      fun ⟨w, hw⟩ => hw.elim (fun h₁ => Or.inl ⟨w, h₁⟩) (fun h₂ => Or.inr ⟨w, h₂⟩)⟩⟩

variable [IsOrderedArithmetic M]

/-- Equivalence of `IΣₙ` and `IΠₙ` over any `IsOrderedArithmetic` (`PA⁻`) model. -/
theorem iSigma_iff_iPi (n : ℕ) : SatisfiesISigma M n ↔ SatisfiesIPi M n := by
  constructor
  · intro hIS φ hφ ρ h0 hs a; by_contra ha
    let θ := ArithFormula.bEx (.var 1) (.conj (.eq (.add (.var 1) (.var 0)) (.var 2))
      (.neg (renameFormula (liftRen (fun k => k + 2)) φ)))
    have hθ_sig : IsSigma n θ := by simp only [θ, isSigma_iff, sigmaRank_bEx, sigmaRank_conj,
      sigmaRank_eq, sigmaRank_neg, piRank_rename, Nat.zero_max]; exact hφ
    have hθ_eval : ∀ u, evalFormula θ (envCons u (envCons a ρ)) ↔
        ∃ y, y ≤ a ∧ u + y = a ∧ ¬ evalFormula φ (envCons y ρ) := fun u => by
      simp only [θ, evalFormula_bEx, evalFormula_conj, evalFormula_eq, evalFormula_neg,
        evalTerm_var, evalTerm_add, envCons_zero, envCons_succ, evalFormula_rename, envCons_lift2]
    have hθs : ∀ u, evalFormula θ (envCons u (envCons a ρ)) →
        evalFormula θ (envCons (u + 1) (envCons a ρ)) := fun u hu => by
      obtain ⟨y, hya, huy, hny⟩ := (hθ_eval u).mp hu
      rcases q3_zero_or_succ y with rfl | ⟨y', rfl⟩
      · exact False.elim (hny h0)
      · exact (hθ_eval _).mpr ⟨y', oa_le_trans (oa_le_succ y') hya,
          by rw [oa_succ_add, ← q5_add_succ, huy], fun hy' => hny (hs y' hy')⟩
    obtain ⟨y, _, hay, hny⟩ := (hθ_eval a).mp (hIS θ hθ_sig (envCons a ρ)
      ((hθ_eval 0).mpr ⟨a, q_le_refl a, oa_zero_add a, ha⟩) hθs a)
    rw [oa_add_eq_left_iff.mp hay] at hny; exact hny h0
  · intro hIP φ hφ ρ h0 hs a; by_contra ha
    let θ := ArithFormula.bAll (.var 1) (.imp (.eq (.add (.var 1) (.var 0)) (.var 2))
      (.neg (renameFormula (liftRen (fun k => k + 2)) φ)))
    have hθ_pi : IsPi n θ := by simp only [θ, isPi_iff, piRank_bAll, piRank_imp, sigmaRank_eq,
      piRank_neg, sigmaRank_rename, Nat.zero_max]; exact hφ
    have hθ_eval : ∀ u, evalFormula θ (envCons u (envCons a ρ)) ↔
        ∀ y, y ≤ a → u + y = a → ¬ evalFormula φ (envCons y ρ) := fun u => by
      simp only [θ, evalFormula_bAll, evalFormula_imp, evalFormula_eq, evalFormula_neg,
        evalTerm_var, evalTerm_add, envCons_zero, envCons_succ, evalFormula_rename, envCons_lift2]
    have hθs : ∀ u, evalFormula θ (envCons u (envCons a ρ)) →
        evalFormula θ (envCons (u + 1) (envCons a ρ)) := fun u hu =>
      (hθ_eval _).mpr fun y _ hy hφy => by
        rw [oa_succ_add, ← q5_add_succ] at hy
        exact (hθ_eval u).mp hu _ (hy ▸ oa_le_add_left u _) hy (hs y hφy)
    exact (hθ_eval a).mp (hIP θ hθ_pi (envCons a ρ)
      ((hθ_eval 0).mpr fun y _ hy => by rw [oa_zero_add] at hy; rwa [hy]) hθs a)
      0 (oa_zero_le a) (q4_add_zero a) h0

/-- Equivalence of `IΣₙ` and `LΣₙ` over any `IsOrderedArithmetic` (`PA⁻`) model. -/
theorem iSigma_iff_lSigma (n : ℕ) : SatisfiesISigma M n ↔ SatisfiesLSigma M n := by
  rw [iSigma_iff_iPi n]; constructor
  · intro hIP φ hφ ρ ⟨a, ha⟩; by_contra hno
    let ψ := ArithFormula.bAll (.var 0) (.neg (renameFormula (liftRen Nat.succ) φ))
    have hψ_pi : IsPi n ψ := by
      simp only [ψ, isPi_iff, piRank_bAll, piRank_neg, sigmaRank_rename]; exact hφ
    have hψ_eval : ∀ u, evalFormula ψ (envCons u ρ) ↔
        ∀ x, x ≤ u → ¬ evalFormula φ (envCons x ρ) := fun u => by
      simp only [ψ, evalFormula_bAll, evalFormula_neg, evalTerm_var, envCons_zero,
        evalFormula_rename, envCons_comp_liftRen]; rfl
    have hψ0 := (hψ_eval 0).mpr fun x hx hφx => by
      rw [(q_le_zero_iff x).mp hx] at hφx
      exact hno ⟨0, hφx, fun y hy => False.elim (oa_not_arithLt_zero y hy)⟩
    have hψs : ∀ u, evalFormula ψ (envCons u ρ) → evalFormula ψ (envCons (u + 1) ρ) :=
      fun u hu => (hψ_eval _).mpr fun x hx hφx =>
        ((q_le_succ_iff x u).mp hx).elim (fun hxu => (hψ_eval u).mp hu x hxu hφx)
          (fun he => hno ⟨u + 1, he ▸ hφx,
            fun y hy => (hψ_eval u).mp hu y (oa_arithLt_succ_iff.mp hy)⟩)
    exact (hψ_eval a).mp (hIP ψ hψ_pi ρ hψ0 hψs a) a (q_le_refl a) ha
  · intro hLS φ hφ ρ h0 hs a; by_contra ha
    obtain ⟨m, hm, hmin⟩ := hLS (.neg φ) hφ ρ ⟨a, ha⟩
    rcases q3_zero_or_succ m with rfl | ⟨k, rfl⟩
    · exact hm h0
    · exact hm (hs k (by by_contra hnk; exact hmin k (oa_arithLt_succ_iff.mpr (q_le_refl k)) hnk))

/-! ### Bounded-Quantifier Closure, Normal Forms, and Parsons–Paris–Kirby -/
private theorem nf_disj_all {n : ℕ} (hBC : HasBoundedClosure M n) {φ₁ φ₂ ψ₁ ψ₂ : ArithFormula}
    (hψ₁ : IsSigma n ψ₁) (hψ₂ : IsSigma n ψ₂)
    (heq₁ : EquivIn (M := M) φ₁ (.all ψ₁)) (heq₂ : EquivIn (M := M) φ₂ (.all ψ₂)) :
    ∃ ψ, IsSigma n ψ ∧ EquivIn (M := M) (.disj φ₁ φ₂) (.all ψ) := by
  obtain ⟨χ₁, hχ₁, hce₁⟩ := bAll_shift_sigma hBC hψ₁; obtain ⟨χ₂, hχ₂, hce₂⟩ :=
    bAll_shift_sigma hBC hψ₂
  refine ⟨.disj χ₁ χ₂, by simp only [isSigma_iff, sigmaRank_disj, Nat.max_le]; exact ⟨hχ₁, hχ₂⟩,
    fun ρ => ?_⟩
  rw [evalFormula_disj, heq₁ ρ, heq₂ ρ, evalFormula_all]
  refine ⟨fun h w => h.elim (fun h₁ => Or.inl ((hce₁ w ρ).mpr fun w₁ _ => h₁ w₁))
    (fun h₂ => Or.inr ((hce₂ w ρ).mpr fun w₂ _ => h₂ w₂)), fun h => ?_⟩
  by_contra hnot; push Not at hnot; obtain ⟨h₁, h₂⟩ := hnot
  simp only [evalFormula_all, Classical.not_forall] at h₁ h₂
  obtain ⟨w₁, hw₁⟩ := h₁; obtain ⟨w₂, hw₂⟩ := h₂; obtain ⟨w, hle₁, hle₂⟩ :=
    oa_exists_upper_bound w₁ w₂
  exact (h w).elim (fun hc => hw₁ ((hce₁ w ρ).mp hc w₁ hle₁))
    (fun hc => hw₂ ((hce₂ w ρ).mp hc w₂ hle₂))

private theorem normalForm_of_hasBoundedClosure {n : ℕ} (hBC : HasBoundedClosure M n)
    (φ : ArithFormula) :
    (IsSigma (n + 1) φ → ∃ ψ, IsPi n ψ ∧ EquivIn (M := M) φ (.ex ψ)) ∧
    (IsPi (n + 1) φ → ∃ ψ, IsSigma n ψ ∧ EquivIn (M := M) φ (.all ψ)) := by
  induction φ with
  | eq _ _ | le _ _ => exact ⟨fun _ => triv_ex (Nat.zero_le _), fun _ => triv_all (Nat.zero_le _)⟩
  | neg _ ih =>
      exact ⟨fun h => let ⟨ψ, hψ, heq⟩ := ih.2 h; ⟨.neg ψ, hψ, fun ρ => by
          rw [evalFormula_neg, heq ρ, evalFormula_all,
            evalFormula_ex]; simp [Classical.not_forall]⟩,
        fun h => let ⟨ψ, hψ, heq⟩ := ih.1 h; ⟨.neg ψ, hψ, fun ρ => by
          rw [evalFormula_neg, heq ρ, evalFormula_ex, evalFormula_all]; simp⟩⟩
  | conj _ _ ih₁ ih₂ =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [isSigma_iff, sigmaRank_conj, Nat.max_le] at h
        obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁.1 h.1; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂.1 h.2
        obtain ⟨χ₁, hχ₁, hce₁⟩ := bEx_shift_pi hBC hψ₁; obtain ⟨χ₂, hχ₂, hce₂⟩ :=
          bEx_shift_pi hBC hψ₂
        refine ⟨.conj χ₁ χ₂, by simp only [isPi_iff, piRank_conj, Nat.max_le]; exact ⟨hχ₁, hχ₂⟩,
          fun ρ => ?_⟩
        rw [evalFormula_conj, heq₁ ρ, heq₂ ρ, evalFormula_ex]
        exact ⟨fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ =>
            let ⟨w, h₁, h₂⟩ := oa_exists_upper_bound w₁ w₂
            ⟨w, (hce₁ w ρ).mpr ⟨w₁, h₁, hw₁⟩, (hce₂ w ρ).mpr ⟨w₂, h₂, hw₂⟩⟩,
          fun ⟨w, h₁, h₂⟩ =>
            let ⟨w₁, _, hw₁⟩ := (hce₁ w ρ).mp h₁
            let ⟨w₂, _, hw₂⟩ := (hce₂ w ρ).mp h₂
            ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩⟩
      · simp only [isPi_iff, piRank_conj, Nat.max_le] at h
        obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁.2 h.1; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂.2 h.2
        exact ⟨.conj ψ₁ ψ₂,
          by simp only [isSigma_iff, sigmaRank_conj, Nat.max_le]; exact ⟨hψ₁, hψ₂⟩,
          fun ρ => by
            rw [evalFormula_conj, heq₁ ρ, heq₂ ρ]; simp only [evalFormula_all, evalFormula_conj]
            exact ⟨fun ⟨h₁, h₂⟩ w => ⟨h₁ w, h₂ w⟩, fun h => ⟨fun w => (h w).1, fun w => (h w).2⟩⟩⟩
  | disj _ _ ih₁ ih₂ =>
      exact ⟨fun h => by
        simp only [isSigma_iff, sigmaRank_disj, Nat.max_le] at h
        obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁.1 h.1; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂.1 h.2
        exact nf_disj_ex hψ₁ hψ₂ heq₁ heq₂, fun h => by
        simp only [isPi_iff, piRank_disj, Nat.max_le] at h
        obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁.2 h.1; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂.2 h.2
        exact nf_disj_all hBC hψ₁ hψ₂ heq₁ heq₂⟩
  | imp φ₁ _ ih₁ ih₂ =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [isSigma_iff, sigmaRank_imp, Nat.max_le] at h
        obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁.2 h.1; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂.1 h.2
        obtain ⟨ψ, hψ, hd⟩ := nf_disj_ex (φ₁ := .neg φ₁) (ψ₁ := .neg ψ₁) hψ₁ hψ₂ (fun ρ => by
          rw [evalFormula_neg, heq₁ ρ, evalFormula_all, evalFormula_ex]
          simp [Classical.not_forall]) heq₂
        exact ⟨ψ, hψ, fun ρ => by rw [evalFormula_imp, imp_iff_not_or]; exact hd ρ⟩
      · simp only [isPi_iff, piRank_imp, Nat.max_le] at h
        obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁.1 h.1; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂.2 h.2
        obtain ⟨ψ, hψ, hd⟩ := nf_disj_all hBC (φ₁ := .neg φ₁) (ψ₁ := .neg ψ₁) hψ₁ hψ₂ (fun ρ => by
          rw [evalFormula_neg, heq₁ ρ, evalFormula_ex, evalFormula_all]; simp) heq₂
        exact ⟨ψ, hψ, fun ρ => by rw [evalFormula_imp, imp_iff_not_or]; exact hd ρ⟩
  | bEx t _ ih =>
      refine ⟨fun h => ?_, fun h => triv_all (by
        simp only [isPi_iff, piRank_bEx] at h; simp only [isSigma_iff, sigmaRank_bEx]
        split_ifs at h <;> omega)⟩
      obtain ⟨ψ, hψ, heq⟩ := ih.1 h
      obtain ⟨χ, hχ, hce⟩ := hBC.2 (renameTerm Nat.succ t) (renameFormula swap01 ψ)
        (by simpa [isPi_iff, piRank_rename] using hψ)
      refine ⟨χ, hχ, fun ρ => ?_⟩; simp only [evalFormula_bEx, evalFormula_ex]
      exact ⟨fun ⟨x, hx, hφx⟩ => let ⟨w, hw⟩ := (heq (envCons x ρ)).mp hφx
        ⟨w, (hce _).mp ⟨x, by simpa [evalTerm_rename] using hx,
          by rwa [evalFormula_rename, envCons_comp_swap01]⟩⟩,
        fun ⟨w, hw⟩ => let ⟨x, hx, hs⟩ := (hce _).mpr hw
        ⟨x, by rwa [evalTerm_rename] at hx,
          (heq (envCons x ρ)).mpr ⟨w, by rwa [evalFormula_rename, envCons_comp_swap01] at hs⟩⟩⟩
  | bAll t _ ih =>
      refine ⟨fun h => triv_ex (by
        simp only [isSigma_iff, sigmaRank_bAll] at h; simp only [isPi_iff, piRank_bAll]
        split_ifs at h <;> omega), fun h => ?_⟩
      obtain ⟨ψ, hψ, heq⟩ := ih.2 h
      obtain ⟨χ, hχ, hce⟩ := hBC.1 (renameTerm Nat.succ t) (renameFormula swap01 ψ)
        (by simpa [isSigma_iff, sigmaRank_rename] using hψ)
      refine ⟨χ, hχ, fun ρ => ?_⟩; simp only [evalFormula_bAll, evalFormula_all]
      exact ⟨fun hall w => (hce _).mp fun x hx => by
          rw [evalTerm_rename] at hx; rw [evalFormula_rename, envCons_comp_swap01]
          exact (heq (envCons x ρ)).mp (hall x hx) w,
        fun hall x hx => (heq _).mpr fun w => by
          have hs := (hce _).mpr (hall w) x (by simpa [evalTerm_rename] using hx)
          rwa [evalFormula_rename, envCons_comp_swap01] at hs⟩
  | ex _ ih =>
      refine ⟨fun h => ?_, fun h => triv_all (by
        simp only [isPi_iff, piRank_ex] at h; simp only [isSigma_iff, sigmaRank_ex]; omega)⟩
      simp only [isSigma_iff, sigmaRank_ex, Nat.max_le] at h; obtain ⟨ψ, hψ, heq⟩ := ih.1 h.2
      obtain ⟨χ₁, hχ₁, hce₁⟩ := hBC.2 (.var 1) (renameFormula (liftRen (liftRen Nat.succ)) ψ)
        (by simpa [isPi_iff, piRank_rename] using hψ)
      obtain ⟨χ₂, hχ₂, hce₂⟩ := hBC.2 (.var 0) χ₁ hχ₁
      refine ⟨χ₂, hχ₂, fun ρ => ?_⟩; simp only [evalFormula_ex]
      exact ⟨fun ⟨x, hφx⟩ => let ⟨w, hw⟩ := (heq (envCons x ρ)).mp hφx
          let ⟨u, hxu, hwu⟩ := oa_exists_upper_bound x w
          ⟨u, (hce₂ _).mp ⟨x, hxu, (hce₁ _).mp ⟨w, hwu, by
            rw [evalFormula_rename]; simpa [envCons_comp_liftRen] using hw⟩⟩⟩,
        fun ⟨u, hu⟩ => let ⟨x, _, hx⟩ := (hce₂ _).mpr hu; let ⟨w, _, hw⟩ := (hce₁ _).mpr hx
          ⟨x, (heq (envCons x ρ)).mpr ⟨w, by
            rw [evalFormula_rename] at hw; simpa [envCons_comp_liftRen] using hw⟩⟩⟩
  | all _ ih =>
      refine ⟨fun h => triv_ex (by
        simp only [isSigma_iff, sigmaRank_all] at h; simp only [isPi_iff, piRank_all]; omega),
        fun h => ?_⟩
      simp only [isPi_iff, piRank_all, Nat.max_le] at h; obtain ⟨ψ, hψ, heq⟩ := ih.2 h.2
      obtain ⟨χ₁, hχ₁, hce₁⟩ := hBC.1 (.var 1) (renameFormula (liftRen (liftRen Nat.succ)) ψ)
        (by simpa [isSigma_iff, sigmaRank_rename] using hψ)
      obtain ⟨χ₂, hχ₂, hce₂⟩ := hBC.1 (.var 0) χ₁ hχ₁
      refine ⟨χ₂, hχ₂, fun ρ => ?_⟩; simp only [evalFormula_all]
      exact ⟨fun hall u => (hce₂ _).mp fun x _ => (hce₁ _).mp fun w _ => by
          rw [evalFormula_rename]
          simpa [envCons_comp_liftRen] using (heq (envCons x ρ)).mp (hall x) w,
        fun hall x => (heq _).mpr fun w => by
          obtain ⟨u, hxu, hwu⟩ := oa_exists_upper_bound x w
          have hs := (hce₁ _).mpr ((hce₂ _).mpr (hall u) x hxu) w hwu
          rw [evalFormula_rename] at hs; simpa [envCons_comp_liftRen] using hs⟩

private theorem hasBoundedClosure_succ {n : ℕ} (hBC : HasBoundedClosure M n)
    (hB : SatisfiesBSigma M (n + 1)) : HasBoundedClosure M (n + 1) := by
  have hAll : ∀ t φ, IsSigma (n + 1) φ → ∃ ψ, IsSigma (n + 1) ψ ∧
      ∀ ρ : ℕ → M, evalFormula (.bAll t φ) ρ ↔ evalFormula ψ ρ := by
    intro t φ hφ; obtain ⟨θ, hθ, heq⟩ := (normalForm_of_hasBoundedClosure hBC φ).1 hφ
    obtain ⟨χ, hχ, hce⟩ := hBC.2 (.var 1) (renameFormula (liftRen (liftRen Nat.succ)) θ)
      (by simpa [isPi_iff, piRank_rename] using hθ)
    refine ⟨.ex (.bAll (renameTerm Nat.succ t) χ),
      isSigma_ex_of_isPi (by simpa [isPi_iff] using hχ), fun ρ => ?_⟩
    simp only [evalFormula_bAll, evalFormula_ex]
    exact ⟨fun hall =>
        let ⟨b, hb⟩ := hB θ (isSigma_of_isPi hθ) ρ (evalTerm t ρ)
          (fun x hx => (heq (envCons x ρ)).mp (hall x hx))
        ⟨b, fun x hx => by
          rw [evalTerm_rename] at hx; obtain ⟨y, hyb, hs⟩ := hb x hx
          exact (hce _).mp ⟨y, hyb, by
            rw [evalFormula_rename]; simpa [envCons_comp_liftRen] using hs⟩⟩,
      fun ⟨b, hb⟩ x hx =>
        let ⟨y, _, hs⟩ := (hce _).mpr (hb x (by simpa [evalTerm_rename] using hx))
        (heq (envCons x ρ)).mpr ⟨y, by
          rw [evalFormula_rename] at hs; simpa [envCons_comp_liftRen] using hs⟩⟩
  refine ⟨hAll, fun t φ hφ => let ⟨ψ, hψ, heq⟩ := hAll t (.neg φ) hφ; ⟨.neg ψ, hψ, fun ρ => by
    rw [evalFormula_neg, ← heq ρ, evalFormula_bAll, evalFormula_bEx]; simp only [evalFormula_neg]
    push Not; rfl⟩⟩

private theorem hasBoundedClosure_of_satisfiesBSigma :
    ∀ n : ℕ, SatisfiesBSigma M n → HasBoundedClosure M n
  | 0, _ => hasBoundedClosure_zero M
  | n + 1, hB => hasBoundedClosure_succ
      (hasBoundedClosure_of_satisfiesBSigma n (satisfiesBSigma_mono (Nat.le_succ n) hB)) hB

private theorem sigmaN_ind_implies_bColl_aux (n : ℕ) (hIS : SatisfiesISigma M (n + 1))
    (hBC : HasBoundedClosure M n) : SatisfiesBSigma M (n + 1) := by
  intro φ hφ ρ a hall; obtain ⟨ψ, hψ, heq⟩ := (normalForm_of_hasBoundedClosure hBC φ).1 hφ
  obtain ⟨χ₁, hχ₁, hce₁⟩ := hBC.2 (.var 2)
    (renameFormula (liftRen (liftRen (liftRen (fun k => k + 3)))) ψ)
    (by simpa [isPi_iff, piRank_rename] using hψ)
  obtain ⟨χ₂, hχ₂, hce₂⟩ := hBC.2 (.var 1) χ₁ hχ₁
  let body := ArithFormula.ex (.bAll (.var 1) (.imp (.le (.var 0) (.var 3)) χ₂))
  have hbody_sig : IsSigma (n + 1) body := isSigma_ex_of_isPi
    (by simp only [isPi_iff, piRank_bAll, piRank_imp, sigmaRank_le, Nat.zero_max]; exact hχ₂)
  have hbody_eval : ∀ u, evalFormula body (envCons u (envCons a ρ)) ↔
      ∃ b, ∀ x, x ≤ u → x ≤ a → ∃ y, y ≤ b ∧ ∃ w, w ≤ b ∧
        evalFormula ψ (envCons w (envCons y (envCons x ρ))) := fun u => by
    simp only [body, evalFormula_ex, evalFormula_bAll, evalFormula_imp, evalFormula_le,
      evalTerm_var, envCons_zero, envCons_succ]
    refine exists_congr fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
    rw [← hce₂]; simp only [evalFormula_bEx, evalTerm_var, envCons_zero, envCons_succ]
    refine exists_congr fun _ => and_congr_right fun _ => ?_
    rw [← hce₁]; simp only [evalFormula_bEx, evalTerm_var, envCons_zero, envCons_succ,
      evalFormula_rename, envCons_lift33]
  have h0 : evalFormula body (envCons 0 (envCons a ρ)) := by
    obtain ⟨y₀, hy₀⟩ := hall 0 (oa_zero_le a); obtain ⟨w₀, hw₀⟩ := (heq _).mp hy₀
    obtain ⟨b₀, hyb, hwb⟩ := oa_exists_upper_bound y₀ w₀
    exact (hbody_eval _).mpr ⟨b₀, fun x hx _ => (q_le_zero_iff x).mp hx ▸ ⟨y₀, hyb, w₀, hwb, hw₀⟩⟩
  have hs : ∀ u, evalFormula body (envCons u (envCons a ρ)) →
      evalFormula body (envCons (u + 1) (envCons a ρ)) := fun u hu => by
    obtain ⟨b₁, hb₁⟩ := (hbody_eval u).mp hu
    by_cases hsu : u + 1 ≤ a
    · obtain ⟨y₂, hy₂⟩ := hall (u + 1) hsu; obtain ⟨w₂, hw₂⟩ := (heq _).mp hy₂
      obtain ⟨b₂, hy₂b, hw₂b⟩ := oa_exists_upper_bound y₂ w₂
      obtain ⟨b, hb1, hb2⟩ := oa_exists_upper_bound b₁ b₂
      refine (hbody_eval _).mpr ⟨b, fun x hxu hxa => ((q_le_succ_iff x u).mp hxu).elim
        (fun hle => let ⟨y, hy, w, hw, hs⟩ := hb₁ x hle hxa
          ⟨y, oa_le_trans hy hb1, w, oa_le_trans hw hb1, hs⟩)
        (fun he => he ▸ ⟨y₂, oa_le_trans hy₂b hb2, w₂, oa_le_trans hw₂b hb2, hw₂⟩)⟩
    · exact (hbody_eval _).mpr ⟨b₁, fun x hxu hxa => ((q_le_succ_iff x u).mp hxu).elim
        (fun hle => hb₁ x hle hxa) (fun he => False.elim (hsu (he ▸ hxa)))⟩
  obtain ⟨b, hb⟩ := (hbody_eval a).mp (hIS body hbody_sig (envCons a ρ) h0 hs a)
  exact ⟨b, fun x hxa => let ⟨y, hyb, w, _, hs⟩ := hb x hxa hxa; ⟨y, hyb, (heq _).mpr ⟨w, hs⟩⟩⟩

/-- First half of the Parsons–Paris–Kirby hierarchy: `IΣ_{n+1} ⇒ BΣ_{n+1}` over `PA⁻`. -/
theorem sigmaN_induction_implies_boundedCollection :
    ∀ n : ℕ, SatisfiesISigma M (n + 1) → SatisfiesBSigma M (n + 1)
  | 0, hIS => sigmaN_ind_implies_bColl_aux 0 hIS (hasBoundedClosure_zero M)
  | k + 1, hIS => sigmaN_ind_implies_bColl_aux (k + 1) hIS
      (hasBoundedClosure_of_satisfiesBSigma (k + 1)
        (sigmaN_induction_implies_boundedCollection k (satisfiesISigma_mono (Nat.le_succ _) hIS)))

/-- Second half of the Parsons–Paris–Kirby hierarchy: `IΔ₀ + BΣ_{n+1} ⇒ IΣₙ` over `PA⁻`. -/
theorem boundedCollection_implies_sigmaN_induction :
    ∀ n : ℕ, SatisfiesISigma M 0 → SatisfiesBSigma M (n + 1) → SatisfiesISigma M n
  | 0, hI0, _ => hI0
  | k + 1, hI0, hB => by
      have hIPk := (iSigma_iff_iPi k).mp (boundedCollection_implies_sigmaN_induction k hI0
        (satisfiesBSigma_mono (Nat.le_succ (k + 1)) hB))
      have hBCk := hasBoundedClosure_of_satisfiesBSigma k
        (satisfiesBSigma_mono (Nat.le_trans (Nat.le_succ k) (Nat.le_succ (k + 1))) hB)
      intro φ hφ ρ h0 hs a; obtain ⟨ψ, hψ, heq⟩ := (normalForm_of_hasBoundedClosure hBCk φ).1 hφ
      have hcoll_sig : IsSigma (k + 2) (.imp (renameFormula Nat.succ φ) ψ) := by
        simp only [isSigma_iff, sigmaRank_imp, piRank_rename, Nat.max_le]
        exact ⟨isPi_of_isSigma hφ, Nat.le_trans (isSigma_of_isPi hψ) (Nat.le_succ (k + 1))⟩
      obtain ⟨b, hb⟩ := hB (.imp (renameFormula Nat.succ φ) ψ) hcoll_sig ρ a fun x _ =>
        (Classical.em (evalFormula φ (envCons x ρ))).elim
          (fun hx => let ⟨y, hy⟩ := (heq _).mp hx; ⟨y, fun _ => hy⟩)
          (fun hx => ⟨0, fun hs => False.elim (hx (by rwa [evalFormula_rename] at hs))⟩)
      have hbound : ∀ x, x ≤ a → (evalFormula φ (envCons x ρ) ↔
          ∃ y, y ≤ b ∧ evalFormula ψ (envCons y (envCons x ρ))) := fun x hxa =>
        ⟨fun hx => let ⟨y, hyb, hi⟩ := hb x hxa; ⟨y, hyb, hi (by rwa [evalFormula_rename])⟩,
         fun ⟨y, _, hy⟩ => (heq _).mpr ⟨y, hy⟩⟩
      obtain ⟨ψ₁, hψ₁, hce⟩ :=
        hBCk.2 (.var 1) (renameFormula (liftRen (liftRen (fun m => m + 2))) ψ)
        (by simpa [isPi_iff, piRank_rename] using hψ)
      let indForm := ArithFormula.imp (.le (.var 0) (.var 2)) ψ₁
      have hind_pi : IsPi k indForm := by
        simp only [indForm, isPi_iff, piRank_imp, sigmaRank_le, Nat.zero_max]; exact hψ₁
      have hind_eval : ∀ x, evalFormula indForm (envCons x (envCons b (envCons a ρ))) ↔
          (x ≤ a → ∃ y, y ≤ b ∧ evalFormula ψ (envCons y (envCons x ρ))) := fun x => by
        simp only [indForm, evalFormula_imp, evalFormula_le, evalTerm_var, envCons_zero,
          envCons_succ]
        refine imp_congr_right fun _ => ?_
        rw [← hce]; simp only [evalFormula_bEx, evalTerm_var, envCons_zero, envCons_succ,
          evalFormula_rename, envCons_lift22]
      have hinds : ∀ x, evalFormula indForm (envCons x (envCons b (envCons a ρ))) →
          evalFormula indForm (envCons (x + 1) (envCons b (envCons a ρ))) := fun x hx =>
        (hind_eval _).mpr fun hsxa => let hxa := oa_le_trans (oa_le_succ x) hsxa
          (hbound _ hsxa).mp (hs x ((hbound x hxa).mpr ((hind_eval x).mp hx hxa)))
      exact (hbound a (q_le_refl a)).mpr ((hind_eval a).mp (hIPk indForm hind_pi
        (envCons b (envCons a ρ)) ((hind_eval 0).mpr fun h0a => (hbound _ h0a).mp h0) hinds a)
        (q_le_refl a))
end Schemas

/-! ## Section 5: Proper Cuts and Robinson's Overspill and Underspill -/

/-- A proper cut `I ⊂ M` in an `IsOrderedArithmetic` carrier. -/
structure IsProperCut {M : Type u} [Zero M] [One M] [Add M] [LE M] (I : Set M) : Prop where
  /-- `0 ∈ I`. -/
  zero_mem : (0 : M) ∈ I
  /-- `I` is closed under successor `x + 1`. -/
  succ_mem : ∀ ⦃x : M⦄, x ∈ I → x + 1 ∈ I
  /-- `I` is downward closed under `≤`. -/
  downward_closed : ∀ ⦃x y : M⦄, y ∈ I → x ≤ y → x ∈ I
  /-- `I` is a proper subset of `M`. -/
  proper : ∃ a : M, a ∉ I
/-- The standard cut `{numeral M n | n : ℕ}` inside any `[Zero M] [One M] [Add M]` carrier. -/
def standardCut (M : Type u) [Zero M] [One M] [Add M] : Set M := Set.range (numeral M)
@[simp] theorem mem_standardCut_iff {M : Type u} [Zero M] [One M] [Add M] (x : M) :
    x ∈ standardCut M ↔ ∃ n : ℕ, numeral M n = x := Iff.rfl

section Cuts
open IsRobinsonQ
variable {M : Type u} [Zero M] [One M] [Add M] [Mul M] [LE M] [IsOrderedArithmetic M]
/-- If a `PA⁻` model has a nonstandard element, its standard cut is a proper cut. -/
theorem standardCut_isProperCut_of_exists_nonstandard (h : ∃ a : M, a ∉ standardCut M) :
    IsProperCut (standardCut M) where
  zero_mem := ⟨0, rfl⟩; succ_mem := fun _ ⟨n, hn⟩ => ⟨n + 1, hn ▸ rfl⟩
  downward_closed := fun _ _ ⟨_, hn⟩ hxy =>
    let ⟨m, _, hm⟩ := le_numeral_exists (hn ▸ hxy); ⟨m, hm.symm⟩
  proper := h
private theorem hasBoundedClosure_of_iSigma : ∀ {n : ℕ}, SatisfiesISigma M n → HasBoundedClosure M n
  | 0, _ => hasBoundedClosure_zero M
  | k + 1, hIS => hasBoundedClosure_of_satisfiesBSigma (k + 1)
      (sigmaN_induction_implies_boundedCollection k hIS)
omit [IsOrderedArithmetic M] in
private theorem overspill_of_ind {I : Set M} (hI : IsProperCut I) {φ ψ : ArithFormula} (ρ : ℕ → M)
    (hind : evalFormula ψ (envCons 0 ρ) →
      (∀ u, evalFormula ψ (envCons u ρ) → evalFormula ψ (envCons (u + 1) ρ)) →
      ∀ u, evalFormula ψ (envCons u ρ))
    (hψ_eval : ∀ u, evalFormula ψ (envCons u ρ) ↔ ∀ x, x ≤ u → evalFormula φ (envCons x ρ))
    (hall : ∀ x, x ∈ I → evalFormula φ (envCons x ρ)) :
    ∃ a, a ∉ I ∧ ∀ x, x ≤ a → evalFormula φ (envCons x ρ) := by
  by_contra hno
  have honly : ∀ u, evalFormula ψ (envCons u ρ) → u ∈ I := fun u hu => by
    by_contra huI; exact hno ⟨u, huI, (hψ_eval u).mp hu⟩
  obtain ⟨c, hcI⟩ := hI.proper
  exact hcI (honly c (hind
    ((hψ_eval 0).mpr fun x hx => hall x (hI.downward_closed hI.zero_mem hx))
    (fun u hu => (hψ_eval _).mpr fun x hx =>
      hall x (hI.downward_closed (hI.succ_mem (honly u hu)) hx)) c))
/-- Robinson's nonstandard overspill principle for `Σₙ` and `Πₙ` formulas over `IΣₙ`. -/
theorem robinsonOverspill_nonstandardCut {n : ℕ} (hIS : SatisfiesISigma M n)
    {I : Set M} (hI : IsProperCut I) {φ : ArithFormula} (hφ : IsSigma n φ ∨ IsPi n φ) (ρ : ℕ → M)
    (hall : ∀ x, x ∈ I → evalFormula φ (envCons x ρ)) :
    ∃ a, a ∉ I ∧ ∀ x, x ≤ a → evalFormula φ (envCons x ρ) := by
  rcases hφ with hsig | hpi
  · obtain ⟨ψ, hψ, hce⟩ := bAll_shift_sigma (hasBoundedClosure_of_iSigma hIS) hsig
    exact overspill_of_ind hI ρ (hIS ψ hψ ρ) (fun u => hce u ρ) hall
  · let ψ : ArithFormula := .bAll (.var 0) (renameFormula (liftRen Nat.succ) φ)
    have hψ : IsPi n ψ := by simpa [ψ, isPi_iff, piRank_bAll, piRank_rename] using hpi
    exact overspill_of_ind hI ρ (((iSigma_iff_iPi n).mp hIS) ψ hψ ρ) (fun u => by
      simp only [ψ, evalFormula_bAll, evalTerm_var, envCons_zero, evalFormula_rename,
        envCons_comp_liftRen]; rfl) hall
/-- Robinson's nonstandard underspill principle for `Σₙ` and `Πₙ` formulas over `IΣₙ`. -/
theorem robinsonUnderspill_nonstandardCut {n : ℕ} (hIS : SatisfiesISigma M n)
    {I : Set M} (hI : IsProperCut I) {φ : ArithFormula} (hφ : IsSigma n φ ∨ IsPi n φ) (ρ : ℕ → M)
    {b : M} (hb : b ∉ I) (hall : ∀ a, a ∉ I → a ≤ b → evalFormula φ (envCons a ρ)) :
    ∃ m, m ∈ I ∧ m ≤ b ∧ ∀ x, m ≤ x → x ≤ b → evalFormula φ (envCons x ρ) := by
  have hle_b : ∀ m, m ∈ I → m ≤ b := fun m hm =>
    (IsOrderedArithmetic.le_total m b).elim id
      (fun hbm => False.elim (hb (hI.downward_closed hm hbm)))
  by_contra hno
  let raw := ArithFormula.bEx (.var 1) (.conj (.le (.var 1) (.var 0))
    (.neg (renameFormula (liftRen (fun k => k + 2)) φ)))
  have hraw_eval : ∀ m, evalFormula raw (envCons m (envCons b ρ)) ↔
      ∃ x, x ≤ b ∧ m ≤ x ∧ ¬ evalFormula φ (envCons x ρ) := fun m => by
    simp only [raw, evalFormula_bEx, evalFormula_conj, evalFormula_le, evalFormula_neg,
      evalTerm_var, envCons_zero, envCons_succ, evalFormula_rename, envCons_lift2]
  have hcut : ∀ m, m ∈ I → evalFormula raw (envCons m (envCons b ρ)) := fun m hm =>
    (hraw_eval m).mpr <| by
      by_contra hnone; exact hno ⟨m, hm, hle_b m hm, fun x hmx hxb => by
        by_contra hnx; exact hnone ⟨x, hxb, hmx, hnx⟩⟩
  have hraw_ov : ∃ a, a ∉ I ∧ evalFormula raw (envCons a (envCons b ρ)) := by
    rcases hφ with hsig | hpi
    · have hbp : IsPi n (.conj (.le (.var 1) (.var 0))
          (.neg (renameFormula (liftRen (fun k => k + 2)) φ))) := by
        simp only [isPi_iff, piRank_conj, piRank_le, piRank_neg, sigmaRank_rename,
          Nat.zero_max]; exact hsig
      obtain ⟨ψ, hψ, hce⟩ := (hasBoundedClosure_of_iSigma hIS).2 (.var 1) _ hbp
      obtain ⟨a, haI, ha⟩ := robinsonOverspill_nonstandardCut hIS hI (Or.inr hψ) (envCons b ρ)
        (fun m hm => (hce _).mp (hcut m hm))
      exact ⟨a, haI, (hce _).mpr (ha a (q_le_refl a))⟩
    · have hrs : IsSigma n raw := by simp only [raw, isSigma_iff, sigmaRank_bEx, sigmaRank_conj,
        sigmaRank_le, sigmaRank_neg, piRank_rename, Nat.zero_max]; exact hpi
      obtain ⟨a, haI, ha⟩ := robinsonOverspill_nonstandardCut hIS hI (Or.inl hrs) (envCons b ρ) hcut
      exact ⟨a, haI, ha a (q_le_refl a)⟩
  obtain ⟨a, haI, hsat⟩ := hraw_ov; obtain ⟨x, hxb, hax, hnx⟩ := (hraw_eval a).mp hsat
  exact hnx (hall x (fun hx => haI (hI.downward_closed hx hax)) hxb)
end Cuts
/-! ## Section 6: Proper Nonstandard Model via Hyperfilter Ultrapower -/
/-- The nonstandard ultrapower model `Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ`. -/
def NonstandardNat : Type := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ
/-- Canonical quotient map `(ℕ → ℕ) → NonstandardNat`. -/
noncomputable def nonstandardOfFun (f : ℕ → ℕ) : NonstandardNat := Filter.Germ.ofFun f
/-- Membership in the nonprincipal hyperfilter on `ℕ`. -/
def hyperfilterMem (S : Set ℕ) : Prop := S ∈ (Filter.hyperfilter ℕ : Filter ℕ)
/-- The canonical infinite nonstandard element `ω := [id]` in `NonstandardNat`. -/
noncomputable def nonstandardOmega : NonstandardNat := nonstandardOfFun id
/-- Pointwise zero on `NonstandardNat`. -/
noncomputable def nonstandardZero : NonstandardNat := Filter.Germ.const 0
/-- Pointwise one on `NonstandardNat`. -/
noncomputable def nonstandardOne : NonstandardNat := Filter.Germ.const 1
/-- Pointwise addition on `NonstandardNat`. -/
noncomputable def nonstandardAdd : NonstandardNat → NonstandardNat → NonstandardNat :=
  Filter.Germ.map₂ Nat.add
/-- Pointwise multiplication on `NonstandardNat`. -/
noncomputable def nonstandardMul : NonstandardNat → NonstandardNat → NonstandardNat :=
  Filter.Germ.map₂ Nat.mul
/-- Pointwise order `≤` on `NonstandardNat`. -/
def nonstandardLe : NonstandardNat → NonstandardNat → Prop := Filter.Germ.LiftRel (· ≤ ·)
/-- Canonical `Zero` instance on `NonstandardNat`. -/
noncomputable instance instZeroNonstandardNat : Zero NonstandardNat := ⟨nonstandardZero⟩
/-- Canonical `One` instance on `NonstandardNat`. -/
noncomputable instance instOneNonstandardNat : One NonstandardNat := ⟨nonstandardOne⟩
/-- Canonical `Add` instance on `NonstandardNat`. -/
noncomputable instance instAddNonstandardNat : Add NonstandardNat := ⟨nonstandardAdd⟩
/-- Canonical `Mul` instance on `NonstandardNat`. -/
noncomputable instance instMulNonstandardNat : Mul NonstandardNat := ⟨nonstandardMul⟩
/-- Canonical `LE` instance on `NonstandardNat`. -/
instance instLENonstandardNat : LE NonstandardNat := ⟨nonstandardLe⟩
/-- Every element of `NonstandardNat` is represented by a sequence `ℕ → ℕ`. -/
theorem nonstandardOfFun_surjective (x : NonstandardNat) : ∃ f, nonstandardOfFun f = x :=
  Quotient.inductionOn x fun f => ⟨f, rfl⟩
/-- Two sequences define the same germ in `NonstandardNat` iff they agree on a hyperfilter set. -/
theorem nonstandardOfFun_eq_iff (f g : ℕ → ℕ) :
    nonstandardOfFun f = nonstandardOfFun g ↔ hyperfilterMem {k : ℕ | f k = g k} :=
  Filter.Germ.coe_eq
/-- Complement characterization for membership in the nonprincipal hyperfilter on `ℕ`. -/
theorem hyperfilterMem_compl_iff (S : Set ℕ) :
    hyperfilterMem {k : ℕ | k ∉ S} ↔ ¬ hyperfilterMem S :=
  Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ) (p := (· ∈ S))
/-- Every cofinite tail `{k | N ≤ k}` belongs to the nonprincipal hyperfilter on `ℕ`. -/
theorem hyperfilterMem_of_forall_ge {S : Set ℕ} {N : ℕ} (h : ∀ k : ℕ, N ≤ k → k ∈ S) :
    hyperfilterMem S :=
  Filter.mem_of_superset (Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop N)) h
@[simp] theorem nonstandard_zero_eq : (0 : NonstandardNat) = nonstandardOfFun fun _ => 0 := by rfl
@[simp] theorem nonstandard_one_eq : (1 : NonstandardNat) = nonstandardOfFun fun _ => 1 := by rfl
@[simp] theorem nonstandard_add_ofFun (f g : ℕ → ℕ) :
    nonstandardOfFun f + nonstandardOfFun g = nonstandardOfFun fun k => f k + g k := by rfl
@[simp] theorem nonstandard_mul_ofFun (f g : ℕ → ℕ) :
    nonstandardOfFun f * nonstandardOfFun g = nonstandardOfFun fun k => f k * g k := by rfl
@[simp] theorem nonstandard_le_ofFun_iff (f g : ℕ → ℕ) :
    nonstandardOfFun f ≤ nonstandardOfFun g ↔ hyperfilterMem {k : ℕ | f k ≤ g k} :=
  Filter.Germ.liftRel_coe
private theorem hf_of_forall {P : ℕ → Prop} (h : ∀ k, P k) : hyperfilterMem {k | P k} :=
  Filter.Eventually.of_forall h
private theorem hf_mono {P Q : ℕ → Prop} (h : hyperfilterMem {k | P k}) (hi : ∀ k, P k → Q k) :
    hyperfilterMem {k | Q k} := Filter.mem_of_superset h hi
private theorem hf_and {P Q : ℕ → Prop} (h₁ : hyperfilterMem {k | P k})
    (h₂ : hyperfilterMem {k | Q k}) : hyperfilterMem {k | P k ∧ Q k} := Filter.inter_mem h₁ h₂
private theorem hf_not_iff {P : ℕ → Prop} :
    hyperfilterMem {k | ¬ P k} ↔ ¬ hyperfilterMem {k | P k} :=
  Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)
private theorem hf_or_iff {P Q : ℕ → Prop} :
    hyperfilterMem {k | P k ∨ Q k} ↔ hyperfilterMem {k | P k} ∨ hyperfilterMem {k | Q k} :=
  Ultrafilter.eventually_or (f := Filter.hyperfilter ℕ)
private theorem hf_contradict {P : ℕ → Prop} (h : hyperfilterMem {k | P k}) (hf : ∀ k, ¬ P k) :
    False := (Filter.hyperfilter ℕ).empty_notMem (Filter.mem_of_superset h hf)
private theorem hf_choose {P : ℕ → ℕ → Prop} (h : hyperfilterMem {k | ∃ y, P k y}) :
    ∃ g : ℕ → ℕ, hyperfilterMem {k | P k (g k)} := by
  classical
  refine ⟨fun k => if hk : ∃ y, P k y then Classical.choose hk else 0, hf_mono h fun _ hk => ?_⟩
  simp only [hk, ↓reduceDIte]; exact Classical.choose_spec hk
private theorem hf_forall_iff {P : ℕ → ℕ → Prop} :
    (∀ g : ℕ → ℕ, hyperfilterMem {k | P k (g k)}) ↔ hyperfilterMem {k | ∀ y, P k y} := by
  refine ⟨fun h => ?_, fun h g => hf_mono h fun k hk => hk (g k)⟩
  by_contra hnot
  obtain ⟨g, hg⟩ := hf_choose (P := fun k y => ¬ P k y)
    (hf_mono (hf_not_iff.mpr hnot) fun _ hk => by push Not at hk; exact hk)
  exact hf_contradict (hf_and (h g) hg) fun _ ⟨h1, h2⟩ => h2 h1
private theorem hf_exists_iff {P : ℕ → ℕ → Prop} :
    (∃ g : ℕ → ℕ, hyperfilterMem {k | P k (g k)}) ↔ hyperfilterMem {k | ∃ y, P k y} :=
  ⟨fun ⟨g, hg⟩ => hf_mono hg fun k hk => ⟨g k, hk⟩, hf_choose⟩
private theorem ns_ind₁ {P : NonstandardNat → Prop}
    (h : ∀ f, P (nonstandardOfFun f)) (x : NonstandardNat) : P x :=
  let ⟨f, hf⟩ := nonstandardOfFun_surjective x; hf ▸ h f
private theorem ns_ind₂ {P : NonstandardNat → NonstandardNat → Prop}
    (h : ∀ f g, P (nonstandardOfFun f) (nonstandardOfFun g)) (x y : NonstandardNat) : P x y := by
  obtain ⟨f, rfl⟩ := nonstandardOfFun_surjective x; obtain ⟨g, rfl⟩ := nonstandardOfFun_surjective y
  exact h f g
private theorem ns_ind₃ {P : NonstandardNat → NonstandardNat → NonstandardNat → Prop}
    (h : ∀ f g w, P (nonstandardOfFun f) (nonstandardOfFun g) (nonstandardOfFun w))
    (x y z : NonstandardNat) : P x y z := by
  obtain ⟨f, rfl⟩ := nonstandardOfFun_surjective x; obtain ⟨g, rfl⟩ := nonstandardOfFun_surjective y
  obtain ⟨w, rfl⟩ := nonstandardOfFun_surjective z; exact h f g w
private theorem ns_eq_of_forall {f g : ℕ → ℕ} (h : ∀ k, f k = g k) :
    nonstandardOfFun f = nonstandardOfFun g := (nonstandardOfFun_eq_iff f g).mpr (hf_of_forall h)
/-- `IsRobinsonQ` instance on `NonstandardNat`. -/
instance instIsRobinsonQNonstandardNat : IsRobinsonQ NonstandardNat where
  q1_succ_ne_zero := ns_ind₁ fun f h => by
    simp only [nonstandard_one_eq, nonstandard_add_ofFun, nonstandard_zero_eq,
      nonstandardOfFun_eq_iff] at h
    exact hf_contradict h fun k => Nat.succ_ne_zero (f k)
  q2_succ_inj := fun x y => by
    refine ns_ind₂ (P := fun a b => a + 1 = b + 1 → a = b) (fun f g h => ?_) x y
    simp only [nonstandard_one_eq, nonstandard_add_ofFun, nonstandardOfFun_eq_iff] at h
    exact (nonstandardOfFun_eq_iff f g).mpr (hf_mono h fun _ => Nat.succ.inj)
  q3_zero_or_succ := ns_ind₁ fun f =>
    (Classical.em (hyperfilterMem {k : ℕ | f k = 0})).elim
      (fun h0 => Or.inl (by rw [nonstandard_zero_eq, nonstandardOfFun_eq_iff]; exact h0))
      fun h0 => by
        obtain ⟨g, hg⟩ := hf_choose (P := fun k y => f k = y + 1)
          (hf_mono (hf_not_iff.mpr h0) fun k hk => by
            cases hfk : f k with | zero => exact False.elim (hk hfk) | succ y => exact ⟨y, rfl⟩)
        exact Or.inr ⟨nonstandardOfFun g, by
          rw [nonstandard_one_eq, nonstandard_add_ofFun, nonstandardOfFun_eq_iff]; exact hg⟩
  q4_add_zero := ns_ind₁ fun _ => ns_eq_of_forall fun _ => Nat.add_zero _
  q5_add_succ := ns_ind₂ fun _ _ => ns_eq_of_forall fun _ => Nat.add_succ _ _
  q6_mul_zero := ns_ind₁ fun _ => ns_eq_of_forall fun _ => Nat.mul_zero _
  q7_mul_succ := ns_ind₂ fun _ _ => ns_eq_of_forall fun _ => Nat.mul_succ _ _
  q8_le_iff := ns_ind₂ fun f g => (nonstandard_le_ofFun_iff f g).trans ⟨fun hle => by
      obtain ⟨h, hh⟩ := hf_choose (P := fun k z => f k + z = g k)
        (hf_mono hle fun k hk => ⟨g k - f k, Nat.add_sub_of_le hk⟩)
      exact ⟨nonstandardOfFun h, (nonstandardOfFun_eq_iff _ _).mpr hh⟩,
    fun ⟨z, hz⟩ => by
      obtain ⟨h, rfl⟩ := nonstandardOfFun_surjective z
      rw [nonstandard_add_ofFun, nonstandardOfFun_eq_iff] at hz
      exact hf_mono hz fun _ hk => hk ▸ Nat.le_add_right _ _⟩
/-- `IsOrderedArithmetic` (`PA⁻`) instance on `NonstandardNat`. -/
instance instIsOrderedArithmeticNonstandardNat : IsOrderedArithmetic NonstandardNat where
  add_comm := ns_ind₂ fun _ _ => ns_eq_of_forall fun _ => Nat.add_comm _ _
  add_assoc := ns_ind₃ fun _ _ _ => ns_eq_of_forall fun _ => Nat.add_assoc _ _ _
  add_left_cancel := fun x y z =>
    ns_ind₃ (P := fun a b c => a + b = a + c → b = c) (fun _ g w h => by
      simp only [nonstandard_add_ofFun, nonstandardOfFun_eq_iff] at h
      exact (nonstandardOfFun_eq_iff g w).mpr (hf_mono h fun _ => Nat.add_left_cancel)) x y z
  mul_comm := ns_ind₂ fun _ _ => ns_eq_of_forall fun _ => Nat.mul_comm _ _
  mul_assoc := ns_ind₃ fun _ _ _ => ns_eq_of_forall fun _ => Nat.mul_assoc _ _ _
  left_distrib := ns_ind₃ fun _ _ _ => ns_eq_of_forall fun _ => Nat.mul_add _ _ _
  le_total := ns_ind₂ fun f g => by
    simp only [nonstandard_le_ofFun_iff]
    exact hf_or_iff.mp (hf_of_forall fun k => Nat.le_total (f k) (g k))
  le_antisymm := fun x y =>
    ns_ind₂ (P := fun a b => a ≤ b → b ≤ a → a = b) (fun f g h₁ h₂ =>
      (nonstandardOfFun_eq_iff f g).mpr (hf_mono
        (hf_and ((nonstandard_le_ofFun_iff f g).mp h₁) ((nonstandard_le_ofFun_iff g f).mp h₂))
        fun _ ⟨a, b⟩ => Nat.le_antisymm a b)) x y
/-- Coordinatewise evaluation of arithmetic terms in `NonstandardNat`. -/
theorem evalTerm_nonstandardNat (t : ArithTerm) (ρ : ℕ → ℕ → ℕ) :
    evalTerm (M := NonstandardNat) t (fun v => nonstandardOfFun (ρ v)) =
      nonstandardOfFun (fun k => evalTerm (M := ℕ) t (fun v => ρ v k)) := by
  induction t with
  | var _ | zero => simp | succ _ ih => simp [ih]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]
private theorem envCons_nonstandardOfFun (f : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ) :
    envCons (nonstandardOfFun f) (fun v => nonstandardOfFun (ρ v)) =
      fun v => nonstandardOfFun (envCons f ρ v) := by funext v; cases v <;> rfl
private theorem envCons_eval_nat (f : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ) (k : ℕ) :
    (fun v => envCons f ρ v k) = envCons (f k) (fun v => ρ v k) := by funext v; cases v <;> rfl
/-- Łoś's theorem for `ArithFormula` in the hyperfilter ultrapower `NonstandardNat`. -/
theorem los_theorem_nonstandardNat (φ : ArithFormula) (ρ : ℕ → ℕ → ℕ) :
    evalFormula (M := NonstandardNat) φ (fun v => nonstandardOfFun (ρ v)) ↔
      hyperfilterMem {k : ℕ | evalFormula (M := ℕ) φ (fun v => ρ v k)} := by
  induction φ generalizing ρ with
  | eq _ _ => simp only [evalFormula_eq, evalTerm_nonstandardNat, nonstandardOfFun_eq_iff]
  | le _ _ => simp only [evalFormula_le, evalTerm_nonstandardNat, nonstandard_le_ofFun_iff]
  | neg _ ih => simp only [evalFormula_neg, ih ρ]; exact hf_not_iff.symm
  | conj _ _ ih₁ ih₂ =>
      simp only [evalFormula_conj, ih₁ ρ, ih₂ ρ]
      exact ⟨fun ⟨h₁, h₂⟩ => hf_and h₁ h₂,
        fun h => ⟨hf_mono h fun _ hk => hk.1, hf_mono h fun _ hk => hk.2⟩⟩
  | disj _ _ ih₁ ih₂ => simp only [evalFormula_disj, ih₁ ρ, ih₂ ρ]; exact hf_or_iff.symm
  | imp _ _ ih₁ ih₂ =>
      simp only [evalFormula_imp, ih₁ ρ, ih₂ ρ]; rw [imp_iff_not_or, ← hf_not_iff, ← hf_or_iff]
      exact ⟨fun h => hf_mono h fun _ => imp_iff_not_or.mpr,
        fun h => hf_mono h fun _ => imp_iff_not_or.mp⟩
  | bAll t ψ ih =>
      simp only [evalFormula_bAll, evalTerm_nonstandardNat]; rw [← hf_forall_iff]
      refine ⟨fun hall g => ?_, fun hall => ns_ind₁ fun g hx => ?_⟩
      · by_cases hle : hyperfilterMem {k | g k ≤ evalTerm (M := ℕ) t (fun v => ρ v k)}
        · refine hf_mono ((ih (envCons g ρ)).mp (envCons_nonstandardOfFun g ρ ▸
            hall _ ((nonstandard_le_ofFun_iff _ _).mpr hle)))
            fun _ hk _ => by rwa [envCons_eval_nat] at hk
        · exact hf_mono (hf_not_iff.mpr hle) fun _ hnk h => False.elim (hnk h)
      · rw [envCons_nonstandardOfFun, ih]
        exact hf_mono (hf_and (hall g) ((nonstandard_le_ofFun_iff _ _).mp hx))
          fun _ ⟨hk, h⟩ => by rw [envCons_eval_nat]; exact hk h
  | bEx t ψ ih =>
      simp only [evalFormula_bEx, evalTerm_nonstandardNat]; rw [← hf_exists_iff]
      exact ⟨fun ⟨x, hx, hs⟩ => let ⟨g, hg⟩ := nonstandardOfFun_surjective x
          ⟨g, hf_mono (hf_and ((nonstandard_le_ofFun_iff _ _).mp (hg ▸ hx))
            ((ih (envCons g ρ)).mp (envCons_nonstandardOfFun g ρ ▸ hg ▸ hs)))
            fun _ ⟨h, hk⟩ => ⟨h, by rwa [envCons_eval_nat] at hk⟩⟩,
        fun ⟨g, hg⟩ => ⟨nonstandardOfFun g,
          (nonstandard_le_ofFun_iff _ _).mpr (hf_mono hg fun _ hk => hk.1),
          by rw [envCons_nonstandardOfFun, ih]
             exact hf_mono hg fun _ hk => by rw [envCons_eval_nat]; exact hk.2⟩⟩
  | all ψ ih =>
      simp only [evalFormula_all]; rw [← hf_forall_iff]
      exact ⟨fun hall g => hf_mono ((ih (envCons g ρ)).mp (envCons_nonstandardOfFun g ρ ▸ hall _))
          fun _ hk => by rwa [envCons_eval_nat] at hk,
        fun hall => ns_ind₁ fun g => by
          rw [envCons_nonstandardOfFun, ih]
          exact hf_mono (hall g) fun _ hk => by rw [envCons_eval_nat]; exact hk⟩
  | ex ψ ih =>
      simp only [evalFormula_ex]; rw [← hf_exists_iff]
      exact ⟨fun ⟨x, hs⟩ => let ⟨g, hg⟩ := nonstandardOfFun_surjective x
          ⟨g, hf_mono ((ih (envCons g ρ)).mp (envCons_nonstandardOfFun g ρ ▸ hg ▸ hs))
            fun _ hk => by rwa [envCons_eval_nat] at hk⟩,
        fun ⟨g, hg⟩ => ⟨nonstandardOfFun g, by
          rw [envCons_nonstandardOfFun, ih]
          exact hf_mono hg fun _ hk => by rw [envCons_eval_nat]; exact hk⟩⟩
/-- Standard numerals in `NonstandardNat` are represented by constant sequences. -/
theorem numeral_nonstandardNat (n : ℕ) :
    numeral NonstandardNat n = nonstandardOfFun (fun _ => n) := by
  induction n with | zero => simp | succ _ ih => rw [numeral_succ, ih, nonstandard_one_eq]; rfl
/-- Elementary equivalence on standard parameters between `NonstandardNat` and `ℕ`. -/
theorem nonstandardNat_elementary_equiv_nat (φ : ArithFormula) (ρ : ℕ → ℕ) :
    evalFormula (M := NonstandardNat) φ (fun v => numeral NonstandardNat (ρ v)) ↔
      evalFormula (M := ℕ) φ ρ := by
  have hconst : (fun v => numeral NonstandardNat (ρ v)) =
      fun v => nonstandardOfFun (fun _ => ρ v) := funext fun v => numeral_nonstandardNat (ρ v)
  rw [hconst, los_theorem_nonstandardNat]
  exact ⟨fun h => by by_contra hnot; exact hf_contradict h fun _ hs => hnot hs,
    fun h => hf_of_forall fun _ => h⟩
/-- Every standard numeral is strictly less than `nonstandardOmega`. -/
theorem numeral_lt_nonstandardOmega (n : ℕ) :
    arithLt (numeral NonstandardNat n) nonstandardOmega := by
  rw [arithLt_iff, numeral_nonstandardNat, nonstandardOmega, nonstandard_le_ofFun_iff]
  refine ⟨hyperfilterMem_of_forall_ge (N := n) fun _ hk => hk, fun heq => ?_⟩
  exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)
    (Filter.mem_of_superset ((nonstandardOfFun_eq_iff _ _).mp heq) fun _ hk => hk.symm)
/-- `nonstandardOmega` lies outside the standard cut of `NonstandardNat`. -/
theorem nonstandardOmega_notMem_standardCut : nonstandardOmega ∉ standardCut NonstandardNat :=
  fun ⟨n, hn⟩ => (numeral_lt_nonstandardOmega n).2 hn
/-- The standard cut of `NonstandardNat` is a proper cut. -/
theorem standardCut_isProperCut_nonstandardNat : IsProperCut (standardCut NonstandardNat) :=
  standardCut_isProperCut_of_exists_nonstandard
    ⟨nonstandardOmega, nonstandardOmega_notMem_standardCut⟩
private theorem nat_exists_failure_step {P : ℕ → Prop} (h0 : P 0) {m : ℕ} (hm : ¬ P m) :
    ∃ k : ℕ, P k ∧ ¬ P (k + 1) := by
  induction m with
  | zero => exact False.elim (hm h0)
  | succ m ih => exact (Classical.em (P m)).elim (fun hPm => ⟨m, hPm, hm⟩) ih
/-- `ℕ` satisfies `IΣₙ` for every `n : ℕ`. -/
theorem nat_satisfiesISigma (n : ℕ) : SatisfiesISigma ℕ n := fun _ _ _ h0 hs x => Nat.rec h0 hs x
/-- `ℕ` satisfies `BΣₙ` for every `n : ℕ`. -/
theorem nat_satisfiesBSigma (n : ℕ) : SatisfiesBSigma ℕ n :=
  satisfiesBSigma_mono (Nat.le_succ n)
    (sigmaN_induction_implies_boundedCollection n (nat_satisfiesISigma (n + 1)))
/-- `NonstandardNat` satisfies `IΣₙ` for every `n : ℕ`. -/
theorem nonstandardNat_satisfiesISigma (n : ℕ) : SatisfiesISigma NonstandardNat n := by
  classical
  intro φ _ ρ h0 hs a
  let ρf : ℕ → ℕ → ℕ := fun v => Classical.choose (nonstandardOfFun_surjective (ρ v))
  have hρf : ρ = fun v => nonstandardOfFun (ρf v) :=
    funext fun v => (Classical.choose_spec (nonstandardOfFun_surjective (ρ v))).symm
  obtain ⟨fa, rfl⟩ := nonstandardOfFun_surjective a; by_contra hna
  rw [hρf, nonstandard_zero_eq, envCons_nonstandardOfFun, los_theorem_nonstandardNat] at h0
  rw [hρf, envCons_nonstandardOfFun, los_theorem_nonstandardNat] at hna
  obtain ⟨g, hg⟩ := hf_choose (P := fun k m =>
      evalFormula (M := ℕ) φ (envCons m (fun v => ρf v k)) ∧
        ¬ evalFormula (M := ℕ) φ (envCons (m + 1) (fun v => ρf v k)))
    (hf_mono (hf_and h0 (hf_not_iff.mpr hna)) fun k ⟨hk0, hka⟩ => by
      rw [envCons_eval_nat] at hk0 hka; exact nat_exists_failure_step hk0 hka)
  have hgs := hs (nonstandardOfFun g) (by
    rw [hρf, envCons_nonstandardOfFun, los_theorem_nonstandardNat]
    exact hf_mono hg fun k hk => by rw [envCons_eval_nat]; exact hk.1)
  rw [nonstandard_one_eq, nonstandard_add_ofFun, hρf, envCons_nonstandardOfFun,
    los_theorem_nonstandardNat] at hgs
  exact hf_contradict (hf_and hgs hg) fun k ⟨h1, _, h2⟩ => by
    rw [envCons_eval_nat] at h1; exact h2 h1
/-- `NonstandardNat` satisfies `IΠₙ` for every `n : ℕ`. -/
theorem nonstandardNat_satisfiesIPi (n : ℕ) : SatisfiesIPi NonstandardNat n :=
  (iSigma_iff_iPi n).mp (nonstandardNat_satisfiesISigma n)
/-- `NonstandardNat` satisfies `LΣₙ` for every `n : ℕ`. -/
theorem nonstandardNat_satisfiesLSigma (n : ℕ) : SatisfiesLSigma NonstandardNat n :=
  (iSigma_iff_lSigma n).mp (nonstandardNat_satisfiesISigma n)
/-- `NonstandardNat` satisfies `BΣₙ` for every `n : ℕ`. -/
theorem nonstandardNat_satisfiesBSigma (n : ℕ) : SatisfiesBSigma NonstandardNat n :=
  satisfiesBSigma_mono (Nat.le_succ n)
    (sigmaN_induction_implies_boundedCollection n (nonstandardNat_satisfiesISigma (n + 1)))
/-! ## Section 7: Concrete Non-Vacuity Witnesses -/
/-- Non-vacuity witness for `NonstandardNat`, `IsOrderedArithmetic`, `IsEndExtension`,
`SatisfiesISigma`/`IPi`/`LSigma`/`BSigma`, `IsProperCut`, and `nonstandardOmega`. -/
theorem nonstandardNat_nonvacuity_witness (n : ℕ) :
    IsOrderedArithmetic NonstandardNat ∧ IsEndExtension (numeral NonstandardNat) ∧
    SatisfiesISigma NonstandardNat n ∧ SatisfiesIPi NonstandardNat n ∧
    SatisfiesLSigma NonstandardNat n ∧ SatisfiesBSigma NonstandardNat n ∧
    IsProperCut (standardCut NonstandardNat) ∧
    (∀ k : ℕ, arithLt (numeral NonstandardNat k) nonstandardOmega) :=
  ⟨instIsOrderedArithmeticNonstandardNat, numeral_isEndExtension NonstandardNat,
   nonstandardNat_satisfiesISigma n, nonstandardNat_satisfiesIPi n,
   nonstandardNat_satisfiesLSigma n, nonstandardNat_satisfiesBSigma n,
   standardCut_isProperCut_nonstandardNat, numeral_lt_nonstandardOmega⟩
/-- Non-vacuity witness for `ℕ` and the arithmetic hierarchy predicates `Δ₀`, `Σ₁`, `Π₁`. -/
theorem nat_hierarchy_nonvacuity_witness :
    IsOrderedArithmetic ℕ ∧ IsDelta0 (.eq (.var 0) (.var 0)) ∧
    (IsSigma 1 (.ex (.eq (.var 0) (.var 1))) ∧ ¬ IsDelta0 (.ex (.eq (.var 0) (.var 1)))) ∧
    (IsPi 1 (.all (.le .zero (.var 0))) ∧ ¬ IsDelta0 (.all (.le .zero (.var 0)))) ∧
    (∀ n : ℕ, SatisfiesISigma ℕ n ∧ SatisfiesBSigma ℕ n) :=
  ⟨instIsOrderedArithmeticNat, by simp, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
    fun n => ⟨nat_satisfiesISigma n, nat_satisfiesBSigma n⟩⟩
end
end Logic.ArithmeticCodingDenumerable
